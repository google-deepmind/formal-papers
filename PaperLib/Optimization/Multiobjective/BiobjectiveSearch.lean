module

public import PaperLib.Optimization.Multiobjective.LowerConvexBoundary

/-!
# Biobjective Dichotomic Search Algorithm and Completeness

Formalization of the biobjective dichotomic search (Aneja--Nair) algorithm on planar image sets
`Y := J '' S ⊆ Fin 2 → ℝ`, covering lexicographic boundary minima (`IsLexMinLeft`,
`IsLexMinRight`), the collinear-corner filter (`dichotomicCornerFilter`), queue transition
predicates (`IsDichotomicInit`, `IsDichotomicStep`, `IsDichotomicRun`), correctness and complexity
bounds (`dichotomicSearch_correctness_of_convexHull`, `dichotomicSearch_correctness`,
`exists_dichotomicRun`), and a worked 5-point witness
(`dichotomicSearch_fourPoint_midpoint_witness`).

## Main declarations

- `Multiobjective.IsLexMinLeft`, `Multiobjective.IsLexMinRight`,
  `Multiobjective.exists_isLexMinLeft_of_isCompact`,
  `Multiobjective.exists_isLexMinRight_of_isCompact`.
- `Multiobjective.dichotomicCornerFilter`, `Multiobjective.dichotomicCornerFilter_eq_esn`.
- `Multiobjective.IsDichotomicInit`, `Multiobjective.IsDichotomicStep`,
  `Multiobjective.IsDichotomicRun`.
- `Multiobjective.dichotomicSearch_correctness_of_convexHull`,
  `Multiobjective.dichotomicSearch_correctness`, `Multiobjective.exists_dichotomicRun`,
  `Multiobjective.exists_dichotomicRun_from_init`,
  `Multiobjective.dichotomicSearch_fourPoint_midpoint_witness`.

## References

* Fabian Chlumsky-Harttmann, Marie Schmidt, Anita Schöbel, *Approaches for Biobjective Integer
  Linear Robust Optimization*, arXiv:2311.01883 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Multiobjective

open scoped Pointwise

/-! ### Lexicographic boundary minima -/

section LexicographicMinima

/-- `(0, 1)`-lexicographic minimum on `Y : Set (Fin 2 → ℝ)`. -/
def IsLexMinLeft (Y : Set (Fin 2 → ℝ)) (y : Fin 2 → ℝ) : Prop :=
  y ∈ Y ∧ (∀ z ∈ Y, y 0 ≤ z 0) ∧ (∀ z ∈ Y, z 0 ≤ y 0 → y 1 ≤ z 1)

/-- Definitional equality for `Multiobjective.IsLexMinLeft`. -/
theorem isLexMinLeft_def (Y : Set (Fin 2 → ℝ)) (y : Fin 2 → ℝ) : IsLexMinLeft Y y =
    (y ∈ Y ∧ (∀ z ∈ Y, y 0 ≤ z 0) ∧ (∀ z ∈ Y, z 0 ≤ y 0 → y 1 ≤ z 1)) := (rfl)

/-- Logical characterization of `Multiobjective.IsLexMinLeft`. -/
@[simp, grind =]
theorem isLexMinLeft_iff {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ} : IsLexMinLeft Y y ↔
    y ∈ Y ∧ (∀ z ∈ Y, y 0 ≤ z 0) ∧ (∀ z ∈ Y, z 0 ≤ y 0 → y 1 ≤ z 1) := (Iff.rfl)

/-- Membership projection for `IsLexMinLeft`. -/
theorem IsLexMinLeft.mem {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ}
    (h : IsLexMinLeft Y y) : y ∈ Y := h.1

/-- First-coordinate minimality for `IsLexMinLeft`. -/
theorem IsLexMinLeft.fst_le {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ} (h : IsLexMinLeft Y y)
    {z : Fin 2 → ℝ} (hz : z ∈ Y) : y 0 ≤ z 0 := h.2.1 z hz

/-- Second-coordinate minimality on the `0`-minimal slice for `IsLexMinLeft`. -/
theorem IsLexMinLeft.snd_le_of_fst_le {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ}
    (h : IsLexMinLeft Y y) {z : Fin 2 → ℝ} (hz : z ∈ Y) (hz0 : z 0 ≤ y 0) : y 1 ≤ z 1 :=
  h.2.2 z hz hz0

/-- Uniqueness of the `(0, 1)`-lexicographic minimum. -/
theorem IsLexMinLeft.eq {Y : Set (Fin 2 → ℝ)} {y₁ y₂ : Fin 2 → ℝ}
    (h₁ : IsLexMinLeft Y y₁) (h₂ : IsLexMinLeft Y y₂) : y₁ = y₂ := by
  ext i; fin_cases i
  · exact le_antisymm (h₁.fst_le h₂.mem) (h₂.fst_le h₁.mem)
  · exact le_antisymm (h₁.snd_le_of_fst_le h₂.mem (h₂.fst_le h₁.mem))
      (h₂.snd_le_of_fst_le h₁.mem (h₁.fst_le h₂.mem))

/-- Any `(0, 1)`-lexicographic minimum minimizes the `![1, 0]`-weighted sum over `Y`. -/
theorem IsLexMinLeft.isMinOn_weighted {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ}
    (h : IsLexMinLeft Y y) : IsMinOn (fun z ↦ ∑ i, (![(1 : ℝ), 0] : Fin 2 → ℝ) i * z i) Y y :=
  fun z hz ↦ by simpa [Fin.sum_univ_two] using h.fst_le hz

/-- `(1, 0)`-lexicographic minimum on `Y : Set (Fin 2 → ℝ)`. -/
def IsLexMinRight (Y : Set (Fin 2 → ℝ)) (y : Fin 2 → ℝ) : Prop :=
  y ∈ Y ∧ (∀ z ∈ Y, y 1 ≤ z 1) ∧ (∀ z ∈ Y, z 1 ≤ y 1 → y 0 ≤ z 0)

/-- Definitional equality for `Multiobjective.IsLexMinRight`. -/
theorem isLexMinRight_def (Y : Set (Fin 2 → ℝ)) (y : Fin 2 → ℝ) : IsLexMinRight Y y =
    (y ∈ Y ∧ (∀ z ∈ Y, y 1 ≤ z 1) ∧ (∀ z ∈ Y, z 1 ≤ y 1 → y 0 ≤ z 0)) := (rfl)

/-- Logical characterization of `Multiobjective.IsLexMinRight`. -/
@[simp, grind =]
theorem isLexMinRight_iff {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ} : IsLexMinRight Y y ↔
    y ∈ Y ∧ (∀ z ∈ Y, y 1 ≤ z 1) ∧ (∀ z ∈ Y, z 1 ≤ y 1 → y 0 ≤ z 0) := (Iff.rfl)

/-- Membership projection for `IsLexMinRight`. -/
theorem IsLexMinRight.mem {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ}
    (h : IsLexMinRight Y y) : y ∈ Y := h.1

/-- Second-coordinate minimality for `IsLexMinRight`. -/
theorem IsLexMinRight.snd_le {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ} (h : IsLexMinRight Y y)
    {z : Fin 2 → ℝ} (hz : z ∈ Y) : y 1 ≤ z 1 := h.2.1 z hz

/-- First-coordinate minimality on the `1`-minimal slice for `IsLexMinRight`. -/
theorem IsLexMinRight.fst_le_of_snd_le {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ}
    (h : IsLexMinRight Y y) {z : Fin 2 → ℝ} (hz : z ∈ Y) (hz1 : z 1 ≤ y 1) : y 0 ≤ z 0 :=
  h.2.2 z hz hz1

/-- Uniqueness of the `(1, 0)`-lexicographic minimum. -/
theorem IsLexMinRight.eq {Y : Set (Fin 2 → ℝ)} {y₁ y₂ : Fin 2 → ℝ}
    (h₁ : IsLexMinRight Y y₁) (h₂ : IsLexMinRight Y y₂) : y₁ = y₂ := by
  ext i; fin_cases i
  · exact le_antisymm (h₁.fst_le_of_snd_le h₂.mem (h₂.snd_le h₁.mem))
      (h₂.fst_le_of_snd_le h₁.mem (h₁.snd_le h₂.mem))
  · exact le_antisymm (h₁.snd_le h₂.mem) (h₂.snd_le h₁.mem)

/-- Any `(1, 0)`-lexicographic minimum minimizes the `![0, 1]`-weighted sum over `Y`. -/
theorem IsLexMinRight.isMinOn_weighted {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ}
    (h : IsLexMinRight Y y) : IsMinOn (fun z ↦ ∑ i, (![(0 : ℝ), 1] : Fin 2 → ℝ) i * z i) Y y :=
  fun z hz ↦ by simpa [Fin.sum_univ_two] using h.snd_le hz

private lemma lexMin_mem_pareto {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ} {i₀ i₁ : Fin 2}
    (hne : i₀ ≠ i₁) (hy : y ∈ Y) (h0 : ∀ z ∈ Y, y i₀ ≤ z i₀)
    (h1 : ∀ z ∈ Y, z i₀ ≤ y i₀ → y i₁ ≤ z i₁) : y ∈ paretoFrontSet Y := by
  refine ⟨hy, fun z hz hlt ↦ hlt.not_ge fun i ↦ ?_⟩
  rcases eq_or_ne i i₀ with rfl | hi0
  · exact h0 z hz
  · have hi1 : i = i₁ := by fin_cases i <;> fin_cases i₀ <;> fin_cases i₁ <;> simp_all
    exact hi1 ▸ h1 z hz (hlt.le i₀)

private lemma lexMin_mem_esn {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ} {i₀ i₁ : Fin 2}
    (hne : i₀ ≠ i₁) (hy : y ∈ Y) (h0 : ∀ z ∈ Y, y i₀ ≤ z i₀)
    (h1 : ∀ z ∈ Y, z i₀ ≤ y i₀ → y i₁ ≤ z i₁) : y ∈ extremeSupportedNondominatedSet Y := by
  refine ⟨lexMin_mem_pareto hne hy h0 h1, fun u hu hle ↦ ?_⟩
  rw [mem_convexHull_iff_exists_fintype] at hu; obtain ⟨κ, _, w, z, hw₀, hw₁, hz, rfl⟩ := hu
  have hex : ∃ k₀ : κ, 0 < w k₀ := by
    by_contra hnot; push Not at hnot
    have hwz : ∀ k : κ, w k = 0 := fun k ↦ le_antisymm (hnot k) (hw₀ k); simp [hwz] at hw₁
  have hsum : ∀ j : Fin 2, (∑ m : κ, w m • z m) j = ∑ m : κ, w m * z m j := fun j ↦ by
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hz0 : ∀ k : κ, 0 < w k → z k i₀ ≤ y i₀ := fun k hwk ↦ by
    by_contra hlt; push Not at hlt
    have hlt_s : y i₀ < (∑ m : κ, w m • z m) i₀ := by
      rw [hsum, ← one_mul (y i₀), ← hw₁, Finset.sum_mul]
      exact Finset.sum_lt_sum (fun m _ ↦ mul_le_mul_of_nonneg_left (h0 _ (hz m).1.1) (hw₀ m))
        ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left hlt hwk⟩
    exact hlt_s.not_ge (hle i₀)
  have hz1 : ∀ k : κ, 0 < w k → y i₁ < z k i₁ := fun k hwk ↦
    lt_of_le_of_ne (h1 _ (hz k).1.1 (hz0 k hwk)) fun heq ↦ (hz k).2 <| by
      ext i; rcases eq_or_ne i i₀ with rfl | hi0
      · exact le_antisymm (hz0 k hwk) (h0 _ (hz k).1.1)
      · have hi1 : i = i₁ := by fin_cases i <;> fin_cases i₀ <;> fin_cases i₁ <;> simp_all
        exact hi1 ▸ heq.symm
  obtain ⟨k₀, hk₀⟩ := hex
  have hlt1 : y i₁ < (∑ m : κ, w m • z m) i₁ := by
    rw [hsum, ← one_mul (y i₁), ← hw₁, Finset.sum_mul]
    exact Finset.sum_lt_sum (fun m _ ↦ by
      rcases eq_or_lt_of_le (hw₀ m) with hm0 | hmp
      · rw [← hm0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hz1 m hmp).le (hw₀ m))
      ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left (hz1 k₀ hk₀) hk₀⟩
  exact hlt1.not_ge (hle i₁)

/-- Every `(0, 1)`-lexicographic minimum belongs to `paretoFrontSet Y`. -/
theorem IsLexMinLeft.mem_paretoFrontSet {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ}
    (h : IsLexMinLeft Y y) : y ∈ paretoFrontSet Y :=
  lexMin_mem_pareto Fin.zero_ne_one h.1 h.2.1 h.2.2

/-- Every `(0, 1)`-lexicographic minimum belongs to `extremeSupportedNondominatedSet Y`. -/
theorem IsLexMinLeft.mem_extremeSupportedNondominatedSet {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ}
    (h : IsLexMinLeft Y y) : y ∈ extremeSupportedNondominatedSet Y :=
  lexMin_mem_esn Fin.zero_ne_one h.1 h.2.1 h.2.2

/-- Every `(1, 0)`-lexicographic minimum belongs to `paretoFrontSet Y`. -/
theorem IsLexMinRight.mem_paretoFrontSet {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ}
    (h : IsLexMinRight Y y) : y ∈ paretoFrontSet Y :=
  lexMin_mem_pareto Fin.zero_ne_one.symm h.1 h.2.1 h.2.2

/-- Every `(1, 0)`-lexicographic minimum belongs to `extremeSupportedNondominatedSet Y`. -/
theorem IsLexMinRight.mem_extremeSupportedNondominatedSet {Y : Set (Fin 2 → ℝ)} {y : Fin 2 → ℝ}
    (h : IsLexMinRight Y y) : y ∈ extremeSupportedNondominatedSet Y :=
  lexMin_mem_esn Fin.zero_ne_one.symm h.1 h.2.1 h.2.2

private lemma exists_lexMin_coord_of_isCompact {Y : Set (Fin 2 → ℝ)} (hY_ne : Y.Nonempty)
    (hY_comp : IsCompact Y) (i₀ i₁ : Fin 2) :
    ∃ y ∈ Y, (∀ z ∈ Y, y i₀ ≤ z i₀) ∧ (∀ z ∈ Y, z i₀ ≤ y i₀ → y i₁ ≤ z i₁) := by
  obtain ⟨y₀, hy₀, hmin₀⟩ := hY_comp.exists_isMinOn hY_ne (continuous_apply i₀).continuousOn
  have hK : IsCompact (Y ∩ {z | z i₀ = y₀ i₀}) :=
    hY_comp.inter_right (isClosed_eq (continuous_apply i₀) continuous_const)
  obtain ⟨y, ⟨hyY, hy0⟩, hmin₁⟩ :=
    hK.exists_isMinOn ⟨y₀, hy₀, rfl⟩ (continuous_apply i₁).continuousOn
  exact ⟨y, hyY, fun z hz ↦ hy0 ▸ hmin₀ hz,
    fun z hz hz0 ↦ hmin₁ ⟨hz, le_antisymm (hy0 ▸ hz0) (hmin₀ hz)⟩⟩

/-- Existence of a `(0, 1)`-lexicographic minimum on any nonempty compact `Y : Set (Fin 2 → ℝ)`. -/
theorem exists_isLexMinLeft_of_isCompact {Y : Set (Fin 2 → ℝ)}
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) : ∃ y, IsLexMinLeft Y y :=
  exists_lexMin_coord_of_isCompact hY_ne hY_comp 0 1

/-- Existence of a `(1, 0)`-lexicographic minimum on any nonempty compact `Y : Set (Fin 2 → ℝ)`. -/
theorem exists_isLexMinRight_of_isCompact {Y : Set (Fin 2 → ℝ)}
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) : ∃ y, IsLexMinRight Y y :=
  exists_lexMin_coord_of_isCompact hY_ne hY_comp 1 0

private lemma isLexMinLeft_of_sorted {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 0 < r)
    {e : Fin r → Fin 2 → ℝ} (he_range : Set.range e = extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0))
    (hHull : Y ⊆ convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : Fin 2 → ℝ | 0 ≤ d}) :
    IsLexMinLeft Y (e ⟨0, hr⟩) :=
  let h := isLexMinLeft_e_zero hr he_range he_mono hHull
  ⟨h.1, h.2.1, fun z hz hz0 ↦ (h.2.2 z hz hz0).1⟩

private lemma isLexMinRight_of_sorted {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 0 < r)
    {e : Fin r → Fin 2 → ℝ} (he_range : Set.range e = extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0))
    (hHull : Y ⊆ convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : Fin 2 → ℝ | 0 ≤ d}) :
    IsLexMinRight Y (e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) :=
  let h := isLexMinRight_e_last hr he_range he_mono hHull
  ⟨h.1, h.2.1, fun z hz hz1 ↦ (h.2.2 z hz hz1).1⟩

end LexicographicMinima

/-! ### Collinear-corner filter -/

section CornerFilter

/-- Collinear-corner filter removing interior edge points from `S : Finset (Fin 2 → ℝ)`. -/
noncomputable def dichotomicCornerFilter (S : Finset (Fin 2 → ℝ)) : Finset (Fin 2 → ℝ) := by
  classical
  exact S.filter fun y ↦ ¬ ∃ yl ∈ S, ∃ yr ∈ S, yl 0 < y 0 ∧ y 0 < yr 0 ∧
    (yl 1 - y 1) * (yr 0 - y 0) ≤ (y 1 - yr 1) * (y 0 - yl 0)

/-- Definitional equality for `Multiobjective.dichotomicCornerFilter`. -/
theorem dichotomicCornerFilter_def (S : Finset (Fin 2 → ℝ)) : dichotomicCornerFilter S = (by
    classical
    exact S.filter fun y ↦ ¬ ∃ yl ∈ S, ∃ yr ∈ S, yl 0 < y 0 ∧ y 0 < yr 0 ∧
      (yl 1 - y 1) * (yr 0 - y 0) ≤ (y 1 - yr 1) * (y 0 - yl 0)) := (rfl)

/-- Membership characterization for `Multiobjective.dichotomicCornerFilter`. -/
@[simp, grind =]
theorem mem_dichotomicCornerFilter_iff {S : Finset (Fin 2 → ℝ)} {y : Fin 2 → ℝ} :
    y ∈ dichotomicCornerFilter S ↔ y ∈ S ∧ ¬ ∃ yl ∈ S, ∃ yr ∈ S, yl 0 < y 0 ∧ y 0 < yr 0 ∧
      (yl 1 - y 1) * (yr 0 - y 0) ≤ (y 1 - yr 1) * (y 0 - yl 0) := by
  rw [dichotomicCornerFilter_def, Finset.mem_filter]

/-- `dichotomicCornerFilter S` is always a subset of `S`. -/
theorem dichotomicCornerFilter_subset (S : Finset (Fin 2 → ℝ)) : dichotomicCornerFilter S ⊆ S := by
  rw [dichotomicCornerFilter_def]; exact Finset.filter_subset _ S

private lemma edgeSlope_lt_around_corner {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 2 ≤ r)
    {e : Fin r → Fin 2 → ℝ} (he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) {yl yr : Fin 2 → ℝ}
    (hyl : yl ∈ lowerBoundarySet e) (hyr : yr ∈ lowerBoundarySet e) {k : Fin r}
    (h0l : yl 0 < e k 0) (h0r : e k 0 < yr 0) : edgeSlope (e k) yr < edgeSlope yl (e k) := by
  have h0b := (fst_bounds_of_mem_lowerBoundarySet (by omega) he_mono hyl).1
  have hrb := (fst_bounds_of_mem_lowerBoundarySet (by omega) he_mono hyr).2
  have hk0 : 0 < k.val := by
    by_contra hk; push Not at hk; rw [show k = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega)] at h0l
    linarith
  have hkr : k.val + 1 < r := by
    by_contra hk; push Not at hk
    rw [show k = ⟨r - 1, by omega⟩ from Fin.ext (by dsimp; omega)] at h0r; linarith
  let j : ℕ := k.val - 1; have hj2 : j + 2 < r := by omega
  rw [show k = ⟨j + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega)] at h0l h0r ⊢
  have hsL : edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, by omega⟩) ≤
      edgeSlope yl (e ⟨j + 1, by omega⟩) := by
    by_cases h : yl 0 < e ⟨j, by omega⟩ 0
    · exact (edgeSlope_gt_of_mem_lowerBoundarySet_left hr he_sub he_mono (by omega) hyl
        (mem_lowerBoundarySet_self e _) h0l h le_rfl).le
    · exact (edgeSlope_eq_of_mem_lowerBoundarySet_segment hr he_mono (by omega) hyl
        (mem_lowerBoundarySet_self e _) h0l (le_of_not_gt h) le_rfl).2.2.symm.le
  have hsR : edgeSlope (e ⟨j + 1, by omega⟩) yr ≤
      edgeSlope (e ⟨j + 1, by omega⟩) (e ⟨j + 2, hj2⟩) := by
    by_cases h : e ⟨j + 2, hj2⟩ 0 < yr 0
    · exact (edgeSlope_lt_of_mem_lowerBoundarySet_right hr he_sub he_mono hj2
        (mem_lowerBoundarySet_self e _) hyr h0r le_rfl h).le
    · exact (edgeSlope_eq_of_mem_lowerBoundarySet_segment hr he_mono hj2
        (mem_lowerBoundarySet_self e _) hyr h0r le_rfl (le_of_not_gt h)).2.2.le
  exact lt_of_le_of_lt hsR (lt_of_lt_of_le (edgeSlope_step_lt he_sub he_mono hj2) hsL)

/-- Exact recovery of `extremeSupportedNondominatedSet Y` via `dichotomicCornerFilter` whenever
`extremeSupportedNondominatedSet Y ⊆ Y* ⊆ lowerBoundarySet e` for a sorted enumeration `e`. -/
theorem dichotomicCornerFilter_eq_esn {Y : Set (Fin 2 → ℝ)} {r : ℕ} {e : Fin r → Fin 2 → ℝ}
    (he_range : Set.range e = extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) {YStar : Finset (Fin 2 → ℝ)}
    (hESN_sub : extremeSupportedNondominatedSet Y ⊆ (YStar : Set (Fin 2 → ℝ)))
    (hYStar_sub : (YStar : Set (Fin 2 → ℝ)) ⊆ lowerBoundarySet e) :
    (dichotomicCornerFilter YStar : Set (Fin 2 → ℝ)) = extremeSupportedNondominatedSet Y := by
  have he_sub := he_range.subset
  by_cases hr0 : r = 0
  · subst hr0; have hESN_e : extremeSupportedNondominatedSet Y = ∅ := by
      rw [← he_range, Set.range_eq_empty_iff]; exact Fin.isEmpty
    have hLB_e : lowerBoundarySet e = ∅ := by ext z; simp [lowerBoundarySet_def]
    have hYe : YStar = ∅ := Finset.coe_eq_empty.mp (Set.eq_empty_of_subset (hLB_e ▸ hYStar_sub) rfl)
    subst hYe; ext y; simp [hESN_e]
  · by_cases hr1 : r = 1
    · subst hr1; have hESN1 : extremeSupportedNondominatedSet Y = {e 0} := by
        rw [← he_range]; ext z; simp [Set.mem_range, eq_comm]
      have hY1 : (YStar : Set (Fin 2 → ℝ)) = {e 0} :=
        Set.Subset.antisymm (lowerBoundarySet_one e ▸ hYStar_sub) (hESN1 ▸ hESN_sub)
      ext y; simp only [Finset.mem_coe, mem_dichotomicCornerFilter_iff]
      rw [← Finset.mem_coe, hY1, Set.mem_singleton_iff, hESN1, Set.mem_singleton_iff]
      refine ⟨And.left, ?_⟩; rintro rfl; refine ⟨rfl, fun ⟨yl, hyl, _, _, hlt, _⟩ ↦ ?_⟩
      rw [← Finset.mem_coe, hY1, Set.mem_singleton_iff] at hyl; subst hyl; exact lt_irrefl _ hlt
    · have hr2 : 2 ≤ r := by omega
      ext y; simp only [Finset.mem_coe, mem_dichotomicCornerFilter_iff]; constructor
      · rintro ⟨hy_mem, hy_filt⟩; have hy_lb := hYStar_sub hy_mem; by_contra hy_not_esn
        rw [lowerBoundarySet_eq_range_union_openSegment hr2 e] at hy_lb
        rcases hy_lb with hy_rng | hy_seg
        · exact hy_not_esn (he_range ▸ hy_rng)
        · rw [Set.mem_iUnion] at hy_seg; obtain ⟨j, hy_open⟩ := hy_seg
          have hj : j.val + 1 < r := by omega
          obtain ⟨h0l, h0r⟩ := fst_bounds_of_mem_openSegment he_mono hj hy_open
          have hyl_s := (edgeSlope_eq_of_mem_lowerBoundarySet_segment hr2 he_mono hj
            (mem_lowerBoundarySet_self e _) (hYStar_sub hy_mem) h0l le_rfl h0r.le).2.2
          have hyr_s := (edgeSlope_eq_of_mem_lowerBoundarySet_segment hr2 he_mono hj
            (hYStar_sub hy_mem) (mem_lowerBoundarySet_self e _) h0r h0l.le le_rfl).2.2
          have hslope_eq := hyl_s.trans hyr_s.symm
          rw [edgeSlope_apply, edgeSlope_apply,
            div_eq_div_iff (sub_pos.mpr h0l).ne' (sub_pos.mpr h0r).ne'] at hslope_eq
          exact hy_filt ⟨e ⟨j.val, by omega⟩, hESN_sub (he_sub ⟨_, rfl⟩),
            e ⟨j.val + 1, hj⟩, hESN_sub (he_sub ⟨_, rfl⟩), h0l, h0r, by linarith⟩
      · intro hy_esn; obtain ⟨k, rfl⟩ := he_range.symm ▸ hy_esn
        refine ⟨hESN_sub hy_esn, fun ⟨yl, hyl_Y, yr, hyr_Y, h0l, h0r, hle⟩ ↦ ?_⟩
        have hs_lt := edgeSlope_lt_around_corner hr2 he_sub he_mono
          (hYStar_sub hyl_Y) (hYStar_sub hyr_Y) h0l h0r
        rw [edgeSlope_apply, edgeSlope_apply,
          div_lt_div_iff₀ (sub_pos.mpr h0r) (sub_pos.mpr h0l)] at hs_lt; linarith

end CornerFilter

/-! ### Dichotomic search sequence predicates -/

section AlgorithmPredicates

/-- Initialization predicate for biobjective dichotomic search starting from `(0, 1)`- and
`(1, 0)`-lexicographic minimizers `xL, xR ∈ S`. -/
def IsDichotomicInit {U : Type*} (S : Set U) (J : U → Fin 2 → ℝ) (xL xR : U)
    (L : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (Y : Finset (Fin 2 → ℝ)) (X : Finset U) : Prop :=
  xL ∈ S ∧ xR ∈ S ∧ IsLexMinLeft (J '' S) (J xL) ∧ IsLexMinRight (J '' S) (J xR) ∧
    (J xL = J xR → L = [] ∧ (X : Set U) = {xL}) ∧
    (J xL ≠ J xR → L = [(J xL, J xR)] ∧ (X : Set U) = {xL, xR}) ∧
    (Y : Set (Fin 2 → ℝ)) = {J xL, J xR}

/-- Definitional equality for `Multiobjective.IsDichotomicInit`. -/
theorem isDichotomicInit_def {U : Type*} (S : Set U) (J : U → Fin 2 → ℝ) (xL xR : U)
    (L : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (Y : Finset (Fin 2 → ℝ)) (X : Finset U) :
    IsDichotomicInit S J xL xR L Y X = (xL ∈ S ∧ xR ∈ S ∧ IsLexMinLeft (J '' S) (J xL) ∧
      IsLexMinRight (J '' S) (J xR) ∧ (J xL = J xR → L = [] ∧ (X : Set U) = {xL}) ∧
      (J xL ≠ J xR → L = [(J xL, J xR)] ∧ (X : Set U) = {xL, xR}) ∧
      (Y : Set (Fin 2 → ℝ)) = {J xL, J xR}) := (rfl)

/-- Logical characterization of `Multiobjective.IsDichotomicInit`. -/
@[simp, grind =]
theorem isDichotomicInit_iff {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ} {xL xR : U}
    {L : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Y : Finset (Fin 2 → ℝ)} {X : Finset U} :
    IsDichotomicInit S J xL xR L Y X ↔ xL ∈ S ∧ xR ∈ S ∧ IsLexMinLeft (J '' S) (J xL) ∧
      IsLexMinRight (J '' S) (J xR) ∧ (J xL = J xR → L = [] ∧ (X : Set U) = {xL}) ∧
      (J xL ≠ J xR → L = [(J xL, J xR)] ∧ (X : Set U) = {xL, xR}) ∧
      (Y : Set (Fin 2 → ℝ)) = {J xL, J xR} := (Iff.rfl)

/-- Single queue-step transition of biobjective dichotomic search. -/
def IsDichotomicStep {U : Type*} (S : Set U) (J : U → Fin 2 → ℝ)
    (L₁ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (Y₁ : Finset (Fin 2 → ℝ)) (X₁ : Finset U)
    (L₂ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (Y₂ : Finset (Fin 2 → ℝ)) (X₂ : Finset U) : Prop :=
  ∃ (yl yr : Fin 2 → ℝ) (L_rest : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (xStar : U),
    L₁ = (yl, yr) :: L_rest ∧ xStar ∈ S ∧
    IsMinOn (fun x ↦ ∑ i, chordNormal yl yr i * J x i) S xStar ∧
    (∑ i, chordNormal yl yr i * J xStar i < ∑ i, chordNormal yl yr i * yl i →
      L₂ = L_rest ++ [(yl, J xStar), (J xStar, yr)] ∧
      (Y₂ : Set (Fin 2 → ℝ)) = insert (J xStar) (Y₁ : Set (Fin 2 → ℝ)) ∧
      (X₂ : Set U) = insert xStar (X₁ : Set U)) ∧
    (¬ ∑ i, chordNormal yl yr i * J xStar i < ∑ i, chordNormal yl yr i * yl i →
      L₂ = L_rest ∧ Y₂ = Y₁ ∧ X₂ = X₁)

/-- Definitional equality for `Multiobjective.IsDichotomicStep`. -/
theorem isDichotomicStep_def {U : Type*} (S : Set U) (J : U → Fin 2 → ℝ)
    (L₁ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (Y₁ : Finset (Fin 2 → ℝ)) (X₁ : Finset U)
    (L₂ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (Y₂ : Finset (Fin 2 → ℝ)) (X₂ : Finset U) :
    IsDichotomicStep S J L₁ Y₁ X₁ L₂ Y₂ X₂ = ∃ (yl yr : Fin 2 → ℝ)
      (L_rest : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (xStar : U), L₁ = (yl, yr) :: L_rest ∧
        xStar ∈ S ∧ IsMinOn (fun x ↦ ∑ i, chordNormal yl yr i * J x i) S xStar ∧
        (∑ i, chordNormal yl yr i * J xStar i < ∑ i, chordNormal yl yr i * yl i →
          L₂ = L_rest ++ [(yl, J xStar), (J xStar, yr)] ∧
          (Y₂ : Set (Fin 2 → ℝ)) = insert (J xStar) (Y₁ : Set (Fin 2 → ℝ)) ∧
          (X₂ : Set U) = insert xStar (X₁ : Set U)) ∧
        (¬ ∑ i, chordNormal yl yr i * J xStar i < ∑ i, chordNormal yl yr i * yl i →
          L₂ = L_rest ∧ Y₂ = Y₁ ∧ X₂ = X₁) := (rfl)

/-- Logical characterization of `Multiobjective.IsDichotomicStep`. -/
@[simp, grind =]
theorem isDichotomicStep_iff {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    {L₁ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Y₁ : Finset (Fin 2 → ℝ)} {X₁ : Finset U}
    {L₂ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Y₂ : Finset (Fin 2 → ℝ)} {X₂ : Finset U} :
    IsDichotomicStep S J L₁ Y₁ X₁ L₂ Y₂ X₂ ↔ ∃ (yl yr : Fin 2 → ℝ)
      (L_rest : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (xStar : U), L₁ = (yl, yr) :: L_rest ∧
        xStar ∈ S ∧ IsMinOn (fun x ↦ ∑ i, chordNormal yl yr i * J x i) S xStar ∧
        (∑ i, chordNormal yl yr i * J xStar i < ∑ i, chordNormal yl yr i * yl i →
          L₂ = L_rest ++ [(yl, J xStar), (J xStar, yr)] ∧
          (Y₂ : Set (Fin 2 → ℝ)) = insert (J xStar) (Y₁ : Set (Fin 2 → ℝ)) ∧
          (X₂ : Set U) = insert xStar (X₁ : Set U)) ∧
        (¬ ∑ i, chordNormal yl yr i * J xStar i < ∑ i, chordNormal yl yr i * yl i →
          L₂ = L_rest ∧ Y₂ = Y₁ ∧ X₂ = X₁) := (Iff.rfl)

/-- Finite run of biobjective dichotomic search terminating at step `T` with `Lseq T = []`. -/
def IsDichotomicRun {U : Type*} (S : Set U) (J : U → Fin 2 → ℝ)
    (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (Yseq : ℕ → Finset (Fin 2 → ℝ))
    (Xseq : ℕ → Finset U) (T : ℕ) : Prop :=
  (∃ xL xR, IsDichotomicInit S J xL xR (Lseq 0) (Yseq 0) (Xseq 0)) ∧
    (∀ t < T, IsDichotomicStep S J (Lseq t) (Yseq t) (Xseq t)
      (Lseq (t + 1)) (Yseq (t + 1)) (Xseq (t + 1))) ∧ Lseq T = []

/-- Definitional equality for `Multiobjective.IsDichotomicRun`. -/
theorem isDichotomicRun_def {U : Type*} (S : Set U) (J : U → Fin 2 → ℝ)
    (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (Yseq : ℕ → Finset (Fin 2 → ℝ))
    (Xseq : ℕ → Finset U) (T : ℕ) : IsDichotomicRun S J Lseq Yseq Xseq T =
    ((∃ xL xR, IsDichotomicInit S J xL xR (Lseq 0) (Yseq 0) (Xseq 0)) ∧
      (∀ t < T, IsDichotomicStep S J (Lseq t) (Yseq t) (Xseq t)
        (Lseq (t + 1)) (Yseq (t + 1)) (Xseq (t + 1))) ∧ Lseq T = []) := (rfl)

/-- Logical characterization of `Multiobjective.IsDichotomicRun`. -/
@[simp, grind =]
theorem isDichotomicRun_iff {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Yseq : ℕ → Finset (Fin 2 → ℝ)}
    {Xseq : ℕ → Finset U} {T : ℕ} : IsDichotomicRun S J Lseq Yseq Xseq T ↔
    (∃ xL xR, IsDichotomicInit S J xL xR (Lseq 0) (Yseq 0) (Xseq 0)) ∧
      (∀ t < T, IsDichotomicStep S J (Lseq t) (Yseq t) (Xseq t)
        (Lseq (t + 1)) (Yseq (t + 1)) (Xseq (t + 1))) ∧ Lseq T = [] := (Iff.rfl)

end AlgorithmPredicates

/-! ### Correctness, termination, and cardinality bounds -/

section CorrectnessAndExistence

private lemma chordNormal_pos_of_mem_lowerBoundarySet {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 2 ≤ r)
    {e : Fin r → Fin 2 → ℝ} (he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) {yl yr : Fin 2 → ℝ}
    (hyl : yl ∈ lowerBoundarySet e) (hyr : yr ∈ lowerBoundarySet e) (h0 : yl 0 < yr 0) :
    yr 1 < yl 1 ∧ ∀ i, 0 < chordNormal yl yr i := by
  have he_anti := strictAnti_snd_of_strictMono_fst
    (fun k ↦ extremeSupportedNondominatedSet_subset_paretoFrontSet Y (he_sub ⟨k, rfl⟩)) he_mono
  let j := r - 2; have hj : j + 1 < r := by omega
  have hyr_le : yr 0 ≤ e ⟨j + 1, hj⟩ 0 := by
    simpa [j, show j + 1 = r - 1 by omega] using
      (fst_bounds_of_mem_lowerBoundarySet (by omega) he_mono hyr).2
  have hs_le : edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) ≤ edgeSlope yl yr := by
    by_cases h : yl 0 < e ⟨j, by omega⟩ 0
    · exact (edgeSlope_gt_of_mem_lowerBoundarySet_left hr he_sub he_mono hj hyl hyr h0 h hyr_le).le
    · exact (edgeSlope_eq_of_mem_lowerBoundarySet_segment hr he_mono hj hyl hyr h0
        (le_of_not_gt h) hyr_le).2.2.symm.le
  have hs_pos := edgeSlope_pos (he_mono (show (⟨j, by omega⟩ : Fin r) < ⟨j + 1, hj⟩ from
    Nat.lt_succ_self j)) (he_anti (show (⟨j, by omega⟩ : Fin r) < ⟨j + 1, hj⟩ from
    Nat.lt_succ_self j))
  have hy_pos : 0 < (yl 1 - yr 1) / (yr 0 - yl 0) :=
    edgeSlope_apply yl yr ▸ lt_of_lt_of_le hs_pos hs_le
  have h1 : yr 1 < yl 1 := by linarith [(div_pos_iff_of_pos_right (sub_pos.mpr h0)).mp hy_pos]
  exact ⟨h1, chordNormal_pos h0 h1⟩

private lemma mem_lowerBoundarySet_of_isMinOn_chordNormal {Y : Set (Fin 2 → ℝ)} {r : ℕ}
    (hr : 2 ≤ r) {e : Fin r → Fin 2 → ℝ}
    (he_range : Set.range e = extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0))
    (hHull : Y ⊆ convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : Fin 2 → ℝ | 0 ≤ d})
    {lam : Fin 2 → ℝ} (hlam : ∀ i, 0 < lam i) {yStar : Fin 2 → ℝ} (hyStar : yStar ∈ Y)
    (hmin : IsMinOn (fun z ↦ ∑ i, lam i * z i) Y yStar) : yStar ∈ lowerBoundarySet e := by
  have hclass := weighted_sum_minimizer_classification (by omega) he_range he_mono hHull hlam
  by_cases hneq : ∀ (j : ℕ) (hj : j + 1 < r),
      lam 0 / lam 1 ≠ edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩)
  · obtain ⟨kStar, _, huniq⟩ := hclass.2.1 hneq
    rw [huniq yStar hyStar (hmin (extremeSupportedNondominatedSet_subset Y (he_range.subset
      ⟨kStar, rfl⟩)))]; exact mem_lowerBoundarySet_self e kStar
  · push Not at hneq; obtain ⟨j, hj, heq⟩ := hneq
    exact (mem_lowerBoundarySet_iff_of_two_le hr).mpr ⟨j, hj, (hclass.2.2 j hj heq).2.2 yStar
      hyStar (hmin (extremeSupportedNondominatedSet_subset Y (he_range.subset
        ⟨⟨j, by omega⟩, rfl⟩)))⟩

private lemma chordNormal_dot_lt_of_mem_range_between {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 2 ≤ r)
    {e : Fin r → Fin 2 → ℝ} (he_sub : Set.range e ⊆ extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) {yl yr : Fin 2 → ℝ}
    (hyl : yl ∈ lowerBoundarySet e) (hyr : yr ∈ lowerBoundarySet e) {k : Fin r}
    (h0l : yl 0 < e k 0) (h0r : e k 0 < yr 0) :
    ∑ i, chordNormal yl yr i * e k i < ∑ i, chordNormal yl yr i * yl i := by
  have hs_lt := edgeSlope_lt_around_corner hr he_sub he_mono hyl hyr h0l h0r
  rw [edgeSlope_apply, edgeSlope_apply, div_lt_div_iff₀ (sub_pos.mpr h0r) (sub_pos.mpr h0l)]
    at hs_lt
  have hid : ∑ i, chordNormal yl yr i * e k i - ∑ i, chordNormal yl yr i * yl i =
      (e k 1 - yr 1) * (e k 0 - yl 0) - (yl 1 - e k 1) * (yr 0 - e k 0) := by
    simp only [Fin.sum_univ_two, chordNormal_zero, chordNormal_one]; ring
  linarith

private lemma not_exists_mem_openSegment_of_step {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 2 ≤ r)
    {e : Fin r → Fin 2 → ℝ} (he_range : Set.range e = extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) {yl yr yStar : Fin 2 → ℝ} {Y₁ : Finset (Fin 2 → ℝ)}
    (hyl : yl ∈ lowerBoundarySet e) (hyr : yr ∈ lowerBoundarySet e) (h0 : yl 0 < yr 0)
    (hno_between : ∀ y ∈ Y₁, ¬ (yl 0 < y 0 ∧ y 0 < yr 0)) {j : ℕ} (hj : j + 1 < r)
    (hyStar_seg : yStar ∈ openSegment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩))
    (hyStar_min : IsMinOn (fun z ↦ ∑ i, chordNormal yl yr i * z i) Y yStar)
    (hstrict : ∑ i, chordNormal yl yr i * yStar i < ∑ i, chordNormal yl yr i * yl i) :
    ∀ w ∈ Y₁, w ∉ openSegment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) := by
  have he_sub := he_range.subset; let φ : (Fin 2 → ℝ) → ℝ := fun z ↦ ∑ i, chordNormal yl yr i * z i
  have hφ_comb : ∀ θ : ℝ, φ ((1 - θ) • e ⟨j, by omega⟩ + θ • e ⟨j + 1, hj⟩) =
      (1 - θ) * φ (e ⟨j, by omega⟩) + θ * φ (e ⟨j + 1, hj⟩) := fun θ ↦ by
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
  rw [openSegment_eq_image] at hyStar_seg; obtain ⟨t, ht, rfl⟩ := hyStar_seg
  have hle_j : φ _ ≤ φ (e ⟨j, by omega⟩) :=
    hyStar_min (extremeSupportedNondominatedSet_subset Y (he_sub ⟨⟨j, by omega⟩, rfl⟩))
  have hle_j1 : φ _ ≤ φ (e ⟨j + 1, hj⟩) :=
    hyStar_min (extremeSupportedNondominatedSet_subset Y (he_sub ⟨⟨j + 1, hj⟩, rfl⟩))
  have hφ_eq : φ (e ⟨j, by omega⟩) = φ (e ⟨j + 1, hj⟩) := by
    rw [hφ_comb t] at hle_j hle_j1; nlinarith [ht.1, ht.2]
  have hs_eq := (edgeSlope_eq_iff_chordNormal_dot_eq h0 (he_mono (show (⟨j, by omega⟩ : Fin r) <
    ⟨j + 1, hj⟩ from Nat.lt_succ_self j))).mpr hφ_eq
  have hyl_lt : yl 0 < e ⟨j, by omega⟩ 0 := by
    by_contra hnot; push Not at hnot
    by_cases hyr_le : yr 0 ≤ e ⟨j + 1, hj⟩ 0
    · obtain ⟨hyl_seg, _, _⟩ :=
        edgeSlope_eq_of_mem_lowerBoundarySet_segment hr he_mono hj hyl hyr h0 hnot hyr_le
      rw [segment_eq_image] at hyl_seg; obtain ⟨tl, -, hyl_eq⟩ := hyl_seg
      have hφ_yl : φ yl = φ (e ⟨j, by omega⟩) := by
        rw [← hyl_eq]; dsimp only; rw [hφ_comb tl, ← hφ_eq]; ring
      change φ ((1 - t) • e ⟨j, by omega⟩ + t • e ⟨j + 1, hj⟩) < φ yl at hstrict
      rw [hφ_comb t, ← hφ_eq, hφ_yl] at hstrict; linarith
    · exact absurd hs_eq (edgeSlope_lt_of_mem_lowerBoundarySet_right hr he_sub he_mono hj hyl hyr
        h0 hnot (lt_of_not_ge hyr_le)).ne'
  have hyr_gt : e ⟨j + 1, hj⟩ 0 < yr 0 := by
    by_contra hnot; exact absurd hs_eq (edgeSlope_gt_of_mem_lowerBoundarySet_left hr he_sub he_mono
      hj hyl hyr h0 hyl_lt (le_of_not_gt hnot)).ne
  intro w hwY hw_open; obtain ⟨hw0, hw1⟩ := fst_bounds_of_mem_openSegment he_mono hj hw_open
  exact hno_between w hwY ⟨hyl_lt.trans hw0, hw1.trans hyr_gt⟩

private lemma card_le_of_subset_lowerBoundarySet {r : ℕ} (hr : 2 ≤ r) {e : Fin r → Fin 2 → ℝ}
    (S_fin : Finset (Fin 2 → ℝ)) (hsub : (S_fin : Set (Fin 2 → ℝ)) ⊆ lowerBoundarySet e)
    (huniq : ∀ j : Fin (r - 1), ∀ {u v}, u ∈ S_fin → v ∈ S_fin →
      u ∈ openSegment ℝ (e ⟨j.val, by omega⟩) (e ⟨j.val + 1, by omega⟩) →
      v ∈ openSegment ℝ (e ⟨j.val, by omega⟩) (e ⟨j.val + 1, by omega⟩) → u = v) :
    S_fin.card ≤ 2 * r - 1 := by
  classical
  have hmem : ∀ y : S_fin, y.val ∈ Set.range e ∨ ∃ j : Fin (r - 1),
      y.val ∈ openSegment ℝ (e ⟨j.val, by omega⟩) (e ⟨j.val + 1, by omega⟩) := fun y ↦ by
    have hy := hsub y.property
    rwa [lowerBoundarySet_eq_range_union_openSegment hr e, Set.mem_union, Set.mem_iUnion] at hy
  let f : S_fin → Fin r ⊕ Fin (r - 1) := fun y ↦
    if hrng : y.val ∈ Set.range e then Sum.inl (Classical.choose hrng)
    else Sum.inr (Classical.choose ((hmem y).resolve_left hrng))
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    dsimp [f] at hab; by_cases ha : a.val ∈ Set.range e <;> by_cases hb : b.val ∈ Set.range e
    · simp only [ha, hb, ↓reduceDIte, Sum.inl.injEq] at hab
      exact Subtype.ext (by rw [← Classical.choose_spec ha, ← Classical.choose_spec hb, hab])
    · simp [ha, hb] at hab
    · simp [ha, hb] at hab
    · simp only [ha, hb, ↓reduceDIte, Sum.inr.injEq] at hab
      exact Subtype.ext (huniq _ a.property b.property (hab ▸ Classical.choose_spec
          ((hmem a).resolve_left ha))
        (Classical.choose_spec ((hmem b).resolve_left hb)))
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle; omega

private lemma dichotomic_invariants_of_steps {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    {r : ℕ} (hr : 2 ≤ r) {e : Fin r → Fin 2 → ℝ}
    (he_range : Set.range e = extremeSupportedNondominatedSet (J '' S))
    (he_mono : StrictMono (fun k ↦ e k 0))
    (hHull : J '' S ⊆ convexHull ℝ (extremeSupportedNondominatedSet (J '' S)) +
      {d : Fin 2 → ℝ | 0 ≤ d}) {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Yseq : ℕ → Finset (Fin 2 → ℝ)} {Xseq : ℕ → Finset U} {N : ℕ}
    (hInit : ∃ xL xR, IsDichotomicInit S J xL xR (Lseq 0) (Yseq 0) (Xseq 0))
    (hSteps : ∀ t < N, IsDichotomicStep S J (Lseq t) (Yseq t) (Xseq t)
      (Lseq (t + 1)) (Yseq (t + 1)) (Xseq (t + 1))) :
    ∀ t ≤ N, ((Xseq t : Set U) ⊆ S ∧ J '' (Xseq t : Set U) = (Yseq t : Set (Fin 2 → ℝ))) ∧
      (e ⟨0, by omega⟩ ∈ Yseq t ∧ e ⟨r - 1, by omega⟩ ∈ Yseq t) ∧
      (∀ y ∈ Yseq t, y ∈ supportedNondominatedSet (J '' S) ∧ y ∈ lowerBoundarySet e ∧
        ∃ μ : Fin 2 → ℝ, (∀ i, 0 ≤ μ i) ∧ μ ≠ 0 ∧
          IsMinOn (fun z ↦ ∑ i, μ i * z i) (J '' S) y) ∧
      (2 * (Yseq t).card = (Lseq t).length + t + 3) ∧
      (∀ p ∈ Lseq t, p.1 ∈ Yseq t ∧ p.2 ∈ Yseq t ∧ p.1 0 < p.2 0 ∧
        ∀ y ∈ Yseq t, ¬ (p.1 0 < y 0 ∧ y 0 < p.2 0)) ∧
      (∀ k : Fin r, e k ∉ Yseq t → ∃ p ∈ Lseq t, p.1 0 < e k 0 ∧ e k 0 < p.2 0) ∧
      (∀ j : Fin (r - 1), ∀ {u v}, u ∈ Yseq t → v ∈ Yseq t →
        u ∈ openSegment ℝ (e ⟨j.val, by omega⟩) (e ⟨j.val + 1, by omega⟩) →
        v ∈ openSegment ℝ (e ⟨j.val, by omega⟩) (e ⟨j.val + 1, by omega⟩) → u = v) ∧
      (Lseq t).Nodup := by
  have he_sub := he_range.subset; intro t; induction t with
  | zero =>
    intro _; obtain ⟨xL, xR, hxL_S, hxR_S, hxL_lex, hxR_lex, _, hne, hY0⟩ := hInit
    have he0_eq := hxL_lex.eq (isLexMinLeft_of_sorted (by omega) he_range he_mono hHull)
    have heR_eq := hxR_lex.eq (isLexMinRight_of_sorted (by omega) he_range he_mono hHull)
    have h0R : J xL 0 < J xR 0 := by
      rw [he0_eq, heR_eq]; exact he_mono (Fin.mk_lt_mk.mpr (by omega))
    have hne_LR : J xL ≠ J xR := fun h ↦ h0R.ne (congrFun h 0)
    obtain ⟨hL0, hX0⟩ := hne hne_LR
    have hcard0 : (Yseq 0).card = 2 := by rw [← Set.ncard_coe_finset, hY0, Set.ncard_pair hne_LR]
    refine ⟨⟨by rw [hX0]; rintro x (rfl | rfl) <;> assumption, by rw [hX0, hY0, Set.image_pair]⟩,
      ⟨by rw [← he0_eq, ← Finset.mem_coe, hY0]; exact Set.mem_insert _ _,
        by rw [← heR_eq, ← Finset.mem_coe, hY0]; exact Set.mem_insert_of_mem _ rfl⟩,
      ?_, by rw [hL0, hcard0]; norm_num, ?_, ?_, ?_, by rw [hL0]; simp⟩
    · intro y hy; rw [← Finset.mem_coe, hY0, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨extremeSupportedNondominatedSet_subset_supportedNondominatedSet _
            hxL_lex.mem_extremeSupportedNondominatedSet, he0_eq ▸ mem_lowerBoundarySet_self e _,
          ![1, 0], fun i ↦ by fin_cases i <;> norm_num,
          fun h ↦ by have := congrFun h 0; norm_num at this, hxL_lex.isMinOn_weighted⟩
      · exact ⟨extremeSupportedNondominatedSet_subset_supportedNondominatedSet _
            hxR_lex.mem_extremeSupportedNondominatedSet, heR_eq ▸ mem_lowerBoundarySet_self e _,
          ![0, 1], fun i ↦ by fin_cases i <;> norm_num,
          fun h ↦ by have := congrFun h 1; norm_num at this, hxR_lex.isMinOn_weighted⟩
    · rw [hL0]; rintro p hp; rw [List.mem_singleton] at hp; subst hp
      refine ⟨by rw [← Finset.mem_coe, hY0]; exact Set.mem_insert _ _,
        by rw [← Finset.mem_coe, hY0]; exact Set.mem_insert_of_mem _ rfl, h0R, fun y hy ⟨_, _⟩ ↦ ?_⟩
      rw [← Finset.mem_coe, hY0, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> linarith
    · intro k hk; rw [hL0]
      have hk0 : k ≠ ⟨0, by omega⟩ := fun h ↦ hk (by
        rw [← Finset.mem_coe, hY0, h, ← he0_eq]; exact Set.mem_insert _ _)
      have hkR : k ≠ ⟨r - 1, by omega⟩ := fun h ↦ hk (by
        rw [← Finset.mem_coe, hY0, h, ← heR_eq]; exact Set.mem_insert_of_mem _ rfl)
      exact ⟨(J xL, J xR), List.mem_singleton_self _,
        he0_eq ▸ he_mono (lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le k.val)) hk0.symm),
        heR_eq ▸ he_mono (lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt k.isLt)) hkR)⟩
    · intro j u v hu _ hu_seg _
      rw [← Finset.mem_coe, hY0, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      exfalso; rcases hu with rfl | rfl
      · exact Set.disjoint_left.mp (disjoint_range_openSegment he_mono (by omega))
          (he0_eq ▸ ⟨⟨0, by omega⟩, rfl⟩) hu_seg
      · exact Set.disjoint_left.mp (disjoint_range_openSegment he_mono (by omega))
          (heR_eq ▸ ⟨⟨r - 1, by omega⟩, rfl⟩) hu_seg
  | succ t ih =>
    intro htN
    obtain ⟨⟨hX_S, hJX⟩, ⟨he0_mem, heR_mem⟩, hY_inv, hcard_eq, hL_inv, hESN_cov, hseg_uniq,
      hL_nodup⟩ := ih (Nat.le_of_succ_le htN)
    obtain ⟨yl, yr, L_rest, xStar, hLt, hxStar_S, hxStar_min, hsplit, hnosplit⟩ := hSteps t htN
    obtain ⟨hyl_Y, hyr_Y, h0lr, hno_between⟩ := hL_inv (yl, yr) (hLt ▸ List.mem_cons_self)
    obtain ⟨hyl_sn, hyl_lb, μl, hμl0, hμl_ne, hμl_min⟩ := hY_inv yl hyl_Y
    obtain ⟨hyr_sn, hyr_lb, μr, hμr0, hμr_ne, hμr_min⟩ := hY_inv yr hyr_Y
    obtain ⟨h1lr, hcn_pos⟩ :=
      chordNormal_pos_of_mem_lowerBoundarySet hr he_sub he_mono hyl_lb hyr_lb h0lr
    have hmin_Y : IsMinOn (fun z ↦ ∑ i, chordNormal yl yr i * z i) (J '' S) (J xStar) := by
      rintro _ ⟨x, hx, rfl⟩; exact hxStar_min hx
    by_cases himp : ∑ i, chordNormal yl yr i * J xStar i < ∑ i, chordNormal yl yr i * yl i
    · obtain ⟨hL_succ, hY_succ, hX_succ⟩ := hsplit himp
      obtain ⟨hyStar_sn, ⟨hl_fst, hr_fst⟩, _⟩ := strict_split_between_of_isMinOn
        hyl_sn.mem_paretoFrontSet hyr_sn.mem_paretoFrontSet h0lr h1lr
        hμl0 hμl_ne hμl_min hμr0 hμr_ne hμr_min ⟨xStar, hxStar_S, rfl⟩ hmin_Y himp
      have hyStar_lb := mem_lowerBoundarySet_of_isMinOn_chordNormal hr he_range he_mono hHull
        hcn_pos ⟨xStar, hxStar_S, rfl⟩ hmin_Y
      have hyStar_not_Y : J xStar ∉ Yseq t := fun hm ↦ hno_between _ hm ⟨hl_fst, hr_fst⟩
      have hY_sub : Yseq t ⊆ Yseq (t + 1) := fun y hy ↦ by
        rw [← Finset.mem_coe, hY_succ]; exact Set.mem_insert_of_mem _ hy
      have hyStar_Y1 : J xStar ∈ Yseq (t + 1) := by
        rw [← Finset.mem_coe, hY_succ]; exact Set.mem_insert _ _
      have hcard_succ : (Yseq (t + 1)).card = (Yseq t).card + 1 := by
        rw [← Set.ncard_coe_finset (Yseq (t + 1)), hY_succ,
          Set.ncard_insert_of_notMem (by simpa using hyStar_not_Y), Set.ncard_coe_finset]
      have hL_nodup_t := List.nodup_cons.mp (hLt ▸ hL_nodup)
      refine ⟨⟨by rw [hX_succ]; exact Set.insert_subset hxStar_S hX_S,
          by rw [hX_succ, hY_succ, Set.image_insert_eq, hJX]⟩,
        ⟨hY_sub he0_mem, hY_sub heR_mem⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy; rw [← Finset.mem_coe, hY_succ, Set.mem_insert_iff] at hy
        rcases hy with rfl | hy
        · exact ⟨hyStar_sn, hyStar_lb, chordNormal yl yr, fun i ↦ (hcn_pos i).le,
            fun h ↦ (hcn_pos 0).ne' (congrFun h 0), hmin_Y⟩
        · exact hY_inv y hy
      · rw [hL_succ, List.length_append, hcard_succ]; rw [hLt, List.length_cons] at hcard_eq
        simp only [List.length_cons, List.length_nil]; omega
      · intro p hp; rw [hL_succ, List.mem_append, List.mem_cons, List.mem_singleton] at hp
        rcases hp with hp_rest | rfl | rfl
        · obtain ⟨hp1, hp2, hp0, hp_no⟩ := hL_inv p (hLt ▸ List.mem_cons_of_mem _ hp_rest)
          refine ⟨hY_sub hp1, hY_sub hp2, hp0, fun y hy ↦ ?_⟩
          rw [← Finset.mem_coe, hY_succ, Set.mem_insert_iff] at hy; rcases hy with rfl | hy
          · rintro ⟨hpy1, hpy2⟩
            have hyl_le : yl 0 ≤ p.1 0 := by
              by_contra hlt; push Not at hlt
              rcases not_and_or.mp (hp_no yl hyl_Y) with h | h <;> [exact h hlt; linarith]
            have hyr_ge : p.2 0 ≤ yr 0 := by
              by_contra hlt; push Not at hlt
              rcases not_and_or.mp (hp_no yr hyr_Y) with h | h <;> [linarith; exact h hlt]
            have hp1_0 : p.1 0 = yl 0 := by
              by_contra hne0
              exact hno_between p.1 hp1 ⟨lt_of_le_of_ne hyl_le (Ne.symm hne0), hp0.trans_le hyr_ge⟩
            have hp2_0 : p.2 0 = yr 0 := by
              by_contra hne0
              exact hno_between p.2 hp2 ⟨hyl_le.trans_lt hp0, lt_of_le_of_ne hyr_ge hne0⟩
            have hp_eq : p = (yl, yr) := Prod.ext
              (lowerBoundarySet_fst_inj (by omega) he_mono (hY_inv p.1 hp1).2.1 hyl_lb hp1_0)
              (lowerBoundarySet_fst_inj (by omega) he_mono (hY_inv p.2 hp2).2.1 hyr_lb hp2_0)
            exact hL_nodup_t.1 (hp_eq ▸ hp_rest)
          · exact hp_no y hy
        · refine ⟨hY_sub hyl_Y, hyStar_Y1, hl_fst, fun y hy ↦ ?_⟩
          rw [← Finset.mem_coe, hY_succ, Set.mem_insert_iff] at hy; rcases hy with rfl | hy
          · exact fun ⟨_, h⟩ ↦ lt_irrefl _ h
          · exact fun ⟨h1, h2⟩ ↦ hno_between y hy ⟨h1, h2.trans hr_fst⟩
        · refine ⟨hyStar_Y1, hY_sub hyr_Y, hr_fst, fun y hy ↦ ?_⟩
          rw [← Finset.mem_coe, hY_succ, Set.mem_insert_iff] at hy; rcases hy with rfl | hy
          · exact fun ⟨h, _⟩ ↦ lt_irrefl _ h
          · exact fun ⟨h1, h2⟩ ↦ hno_between y hy ⟨hl_fst.trans h1, h2⟩
      · intro k hk; obtain ⟨p, hp, hp0, hp1⟩ := hESN_cov k (fun hm ↦ hk (hY_sub hm))
        rw [hLt, List.mem_cons] at hp; rcases hp with rfl | hp_rest
        · have hne0 : e k 0 ≠ J xStar 0 := fun h0 ↦ hk (lowerBoundarySet_fst_inj (by omega)
            he_mono (mem_lowerBoundarySet_self e k) hyStar_lb h0 ▸ hyStar_Y1)
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · exact ⟨(yl, J xStar), by rw [hL_succ]; simp, hp0, hlt⟩
          · exact ⟨(J xStar, yr), by rw [hL_succ]; simp, hgt, hp1⟩
        · exact ⟨p, by rw [hL_succ]; exact List.mem_append_left _ hp_rest, hp0, hp1⟩
      · intro j u v hu hv hu_seg hv_seg
        rw [← Finset.mem_coe, hY_succ, Set.mem_insert_iff] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · rfl
        · exact absurd hv_seg (not_exists_mem_openSegment_of_step hr he_range he_mono hyl_lb hyr_lb
            h0lr hno_between (by omega) hu_seg hmin_Y himp v hv)
        · exact absurd hu_seg (not_exists_mem_openSegment_of_step hr he_range he_mono hyl_lb hyr_lb
            h0lr hno_between (by omega) hv_seg hmin_Y himp u hu)
        · exact hseg_uniq j hu hv hu_seg hv_seg
      · rw [hL_succ, List.nodup_append]; refine ⟨hL_nodup_t.2, ?_, ?_⟩
        · rw [List.nodup_cons, List.mem_singleton]
          exact ⟨fun heq ↦ hl_fst.ne (congrFun (congrArg Prod.fst heq) 0), by simp⟩
        · intro a ha b hb; rw [List.mem_cons, List.mem_singleton] at hb
          have ha_inv := hL_inv a (hLt ▸ List.mem_cons_of_mem _ ha)
          rcases hb with rfl | rfl <;> intro heq
          · have h2 : a.2 = J xStar := congrArg Prod.snd heq; exact hyStar_not_Y (h2 ▸ ha_inv.2.1)
          · have h1 : a.1 = J xStar := congrArg Prod.fst heq; exact hyStar_not_Y (h1 ▸ ha_inv.1)
    · obtain ⟨hL_succ, hY_succ, hX_succ⟩ := hnosplit himp
      refine ⟨⟨hX_succ ▸ hX_S, hX_succ ▸ hY_succ ▸ hJX⟩,
        ⟨hY_succ ▸ he0_mem, hY_succ ▸ heR_mem⟩, hY_succ ▸ hY_inv, ?_, ?_, ?_,
        fun j u v ↦ by rw [hY_succ]; exact @hseg_uniq j u v,
        by rw [hL_succ]; exact (hLt ▸ hL_nodup).of_cons⟩
      · rw [hL_succ, hY_succ]; rw [hLt, List.length_cons] at hcard_eq; omega
      · intro p hp; rw [hL_succ] at hp; rw [hY_succ]
        exact hL_inv p (hLt ▸ List.mem_cons_of_mem _ hp)
      · intro k hk; rw [hY_succ] at hk
        obtain ⟨p, hp, hp0, hp1⟩ := hESN_cov k hk; rw [hLt, List.mem_cons] at hp
        rcases hp with rfl | hp_rest
        · exact absurd
            ((hmin_Y (extremeSupportedNondominatedSet_subset _ (he_sub ⟨k, rfl⟩))).trans_lt
              (chordNormal_dot_lt_of_mem_range_between hr he_sub he_mono hyl_lb hyr_lb hp0 hp1))
            himp
        · exact ⟨p, hL_succ ▸ hp_rest, hp0, hp1⟩

private lemma esnRep_of_filter_eq {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ} {XT : Finset U}
    {YT : Finset (Fin 2 → ℝ)} (hXT_S : (XT : Set U) ⊆ S)
    (hJXT : J '' (XT : Set U) = (YT : Set (Fin 2 → ℝ)))
    (hESN_sub : extremeSupportedNondominatedSet (J '' S) ⊆ (YT : Set (Fin 2 → ℝ)))
    (hFilter : (dichotomicCornerFilter YT : Set (Fin 2 → ℝ)) =
      extremeSupportedNondominatedSet (J '' S)) :
    IsExtremeSupportedRepresentativeSet S J
      {x ∈ (XT : Set U) | J x ∈ dichotomicCornerFilter YT} := by
  rw [isExtremeSupportedRepresentativeSet_iff]; refine ⟨fun x hx ↦ hXT_S hx.1, ?_⟩
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe]; constructor
  · rintro ⟨x, ⟨_, hxF⟩, rfl⟩; rwa [← Finset.mem_coe, hFilter] at hxF
  · intro hy; have hy_Y := hESN_sub hy; rw [← hJXT] at hy_Y; obtain ⟨x, hxX, rfl⟩ := hy_Y
    exact ⟨x, ⟨hxX, by rwa [← Finset.mem_coe, hFilter]⟩, rfl⟩

/-- **Correctness and complexity of biobjective dichotomic search** under the convex-hull lower
boundary assumption `J '' S ⊆ convexHull ℝ (extremeSupportedNondominatedSet (J '' S)) +
{d | 0 ≤ d}` and finiteness of `extremeSupportedNondominatedSet (J '' S)`. -/
theorem dichotomicSearch_correctness_of_convexHull {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    (hESN_fin : (extremeSupportedNondominatedSet (J '' S)).Finite)
    (hHull : J '' S ⊆ convexHull ℝ (extremeSupportedNondominatedSet (J '' S)) +
      {d : Fin 2 → ℝ | 0 ≤ d}) {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Yseq : ℕ → Finset (Fin 2 → ℝ)} {Xseq : ℕ → Finset U} {T : ℕ}
    (hRun : IsDichotomicRun S J Lseq Yseq Xseq T) :
    let Y := J '' S
    ((Xseq T : Set U) ⊆ S ∧ J '' (Xseq T : Set U) = (Yseq T : Set (Fin 2 → ℝ))) ∧
    (extremeSupportedNondominatedSet Y ⊆ (Yseq T : Set (Fin 2 → ℝ)) ∧
      (Yseq T : Set (Fin 2 → ℝ)) ⊆ supportedNondominatedSet Y) ∧
    ((dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) = extremeSupportedNondominatedSet Y) ∧
    IsExtremeSupportedRepresentativeSet S J
      {x ∈ (Xseq T : Set U) | J x ∈ dichotomicCornerFilter (Yseq T)} ∧
    (((Yseq T).card = 1 ∧ T = 0) ∨ (2 ≤ (Yseq T).card ∧ T = 2 * (Yseq T).card - 3)) ∧
    ((Yseq T).card ≤ 2 * (extremeSupportedNondominatedSet Y).ncard - 1 ∧
      (2 ≤ (Yseq T).card → T ≤ 4 * (extremeSupportedNondominatedSet Y).ncard - 5)) := by
  classical
  dsimp only
  obtain ⟨⟨xL, xR, hxL_S, hxR_S, hxL_lex, hxR_lex, heq_LR, hne_LR, hY0⟩, hSteps, hTerm⟩ := hRun
  have hESN_ne : (extremeSupportedNondominatedSet (J '' S)).Nonempty :=
    ⟨J xL, hxL_lex.mem_extremeSupportedNondominatedSet⟩
  let r := (extremeSupportedNondominatedSet (J '' S)).ncard
  have hr : 0 < r := (Set.ncard_pos hESN_fin).mpr hESN_ne
  let e := sortedESN (J '' S)
  have he_range := sortedESN_range hESN_fin; have he_mono := sortedESN_strictMono_fst hESN_fin
  by_cases hr1 : r = 1
  · have he0_eq := hxL_lex.eq (isLexMinLeft_of_sorted hr he_range he_mono hHull)
    have heR_eq := hxR_lex.eq (isLexMinRight_of_sorted hr he_range he_mono hHull)
    have hLR_eq : J xL = J xR := by rw [he0_eq, heR_eq]; congr 1; exact Fin.ext (by omega)
    obtain ⟨hL0, hX0⟩ := heq_LR hLR_eq
    have hT0 : T = 0 := by
      by_contra hT_ne; obtain ⟨_, _, _, _, hL_cons, _⟩ := hSteps 0 (Nat.pos_of_ne_zero hT_ne)
      rw [hL0] at hL_cons; cases hL_cons
    subst hT0
    have hY0_sing : (Yseq 0 : Set (Fin 2 → ℝ)) = {e ⟨0, hr⟩} := by
      rw [hY0, ← hLR_eq, he0_eq, Set.pair_eq_singleton]
    have hESN_sub_Y : extremeSupportedNondominatedSet (J '' S) ⊆ (Yseq 0 : Set (Fin 2 → ℝ)) := by
      intro z hz; rw [← he_range] at hz; obtain ⟨k, rfl⟩ := hz
      rw [hY0_sing, Set.mem_singleton_iff]; congr 1; exact Fin.ext (by omega)
    have hY0_sub_ESN : (Yseq 0 : Set (Fin 2 → ℝ)) ⊆ extremeSupportedNondominatedSet (J '' S) := by
      intro z hz; rw [hY0_sing, Set.mem_singleton_iff] at hz
      exact hz ▸ he_range.subset ⟨⟨0, hr⟩, rfl⟩
    have hFilter := dichotomicCornerFilter_eq_esn he_range he_mono hESN_sub_Y
      (by rw [hY0_sing]; exact Set.singleton_subset_iff.mpr (mem_lowerBoundarySet_self e _))
    have hcard0 : (Yseq 0).card = 1 := by rw [← Set.ncard_coe_finset, hY0_sing, Set.ncard_singleton]
    have hXT_S : (Xseq 0 : Set U) ⊆ S := by rw [hX0]; exact Set.singleton_subset_iff.mpr hxL_S
    have hJXT : J '' (Xseq 0 : Set U) = (Yseq 0 : Set (Fin 2 → ℝ)) := by
      rw [hX0, hY0_sing, Set.image_singleton, he0_eq]
    exact ⟨⟨hXT_S, hJXT⟩, ⟨hESN_sub_Y, hY0_sub_ESN.trans
        (extremeSupportedNondominatedSet_subset_supportedNondominatedSet _)⟩, hFilter,
      esnRep_of_filter_eq hXT_S hJXT hESN_sub_Y hFilter, Or.inl ⟨hcard0, rfl⟩,
      by rw [hcard0]; change 1 ≤ 2 * r - 1; omega, fun h2 ↦ by omega⟩
  · have hr2 : 2 ≤ r := by omega
    obtain ⟨⟨hXT_S, hJXT⟩, _, hY_inv, hcard_eq, _, hESN_cov, hseg_uniq, _⟩ :=
      dichotomic_invariants_of_steps hr2 he_range he_mono hHull ⟨xL, xR, hxL_S, hxR_S,
        hxL_lex, hxR_lex, heq_LR, hne_LR, hY0⟩ hSteps T le_rfl
    have hESN_sub_Y : extremeSupportedNondominatedSet (J '' S) ⊆ (Yseq T : Set (Fin 2 → ℝ)) := by
      intro y hy; rw [← he_range] at hy; obtain ⟨k, rfl⟩ := hy
      by_contra hk_not; obtain ⟨p, hp, _⟩ := hESN_cov k hk_not; rw [hTerm] at hp; cases hp
    have hY_sub_lb : (Yseq T : Set (Fin 2 → ℝ)) ⊆ lowerBoundarySet e :=
      fun y hy ↦ (hY_inv y hy).2.1
    have hFilter := dichotomicCornerFilter_eq_esn he_range he_mono hESN_sub_Y hY_sub_lb
    have hY_le := card_le_of_subset_lowerBoundarySet hr2 (Yseq T) hY_sub_lb hseg_uniq
    have hY_ge : 2 ≤ (Yseq T).card := by
      rw [← Set.ncard_coe_finset]
      have hne0R : e ⟨0, hr⟩ ≠ e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := fun heq ↦
        (he_mono (Fin.mk_lt_mk.mpr (by omega))).ne (congrFun heq 0)
      calc 2 = ({e ⟨0, hr⟩, e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩} : Set (Fin 2 → ℝ)).ncard :=
            (Set.ncard_pair hne0R).symm
        _ ≤ (Yseq T : Set (Fin 2 → ℝ)).ncard := Set.ncard_le_ncard
            (Set.pair_subset (hESN_sub_Y (he_range.subset ⟨_, rfl⟩))
              (hESN_sub_Y (he_range.subset ⟨_, rfl⟩))) (Finset.finite_toSet _)
    have hT_eq : T = 2 * (Yseq T).card - 3 := by
      rw [hTerm, List.length_nil, zero_add] at hcard_eq; omega
    exact ⟨⟨hXT_S, hJXT⟩, ⟨hESN_sub_Y, fun y hy ↦ (hY_inv y hy).1⟩, hFilter,
      esnRep_of_filter_eq hXT_S hJXT hESN_sub_Y hFilter, Or.inr ⟨hY_ge, hT_eq⟩, hY_le,
      fun _ ↦ by omega⟩

/-- **Correctness and complexity of biobjective dichotomic search** for any compact planar image
`J '' S` with finitely many extreme supported nondominated points. -/
theorem dichotomicSearch_correctness {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    (hY_comp : IsCompact (J '' S)) (hESN_fin : (extremeSupportedNondominatedSet (J '' S)).Finite)
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Yseq : ℕ → Finset (Fin 2 → ℝ)} {Xseq : ℕ → Finset U} {T : ℕ}
    (hRun : IsDichotomicRun S J Lseq Yseq Xseq T) :
    let Y := J '' S
    ((Xseq T : Set U) ⊆ S ∧ J '' (Xseq T : Set U) = (Yseq T : Set (Fin 2 → ℝ))) ∧
    (extremeSupportedNondominatedSet Y ⊆ (Yseq T : Set (Fin 2 → ℝ)) ∧
      (Yseq T : Set (Fin 2 → ℝ)) ⊆ supportedNondominatedSet Y) ∧
    ((dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) = extremeSupportedNondominatedSet Y) ∧
    IsExtremeSupportedRepresentativeSet S J
      {x ∈ (Xseq T : Set U) | J x ∈ dichotomicCornerFilter (Yseq T)} ∧
    (((Yseq T).card = 1 ∧ T = 0) ∨ (2 ≤ (Yseq T).card ∧ T = 2 * (Yseq T).card - 3)) ∧
    ((Yseq T).card ≤ 2 * (extremeSupportedNondominatedSet Y).ncard - 1 ∧
      (2 ≤ (Yseq T).card → T ≤ 4 * (extremeSupportedNondominatedSet Y).ncard - 5)) := by
  obtain ⟨xL, _, hxL_S, _⟩ := hRun.1
  have hY_ne : (J '' S).Nonempty := ⟨J xL, xL, hxL_S, rfl⟩
  have hESN_ne := exists_mem_extremeSupportedNondominatedSet_of_isCompact hY_ne hY_comp
  exact dichotomicSearch_correctness_of_convexHull hESN_fin
    (subset_convexHull_extremeSupportedNondominatedSet_add_orthant hY_comp hESN_fin hESN_ne) hRun

/-- **Existence and finite termination of biobjective dichotomic search**: whenever `J '' S` is
nonempty, compact, and has finitely many extreme supported nondominated points, there exist `T`,
`Lseq`, `Yseq`, `Xseq` satisfying `IsDichotomicRun S J Lseq Yseq Xseq T`. -/
theorem exists_dichotomicRun {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    (hY_ne : (J '' S).Nonempty) (hY_comp : IsCompact (J '' S))
    (hESN_fin : (extremeSupportedNondominatedSet (J '' S)).Finite) :
    ∃ (T : ℕ) (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset U),
      IsDichotomicRun S J Lseq Yseq Xseq T := by
  classical
  have hESN_ne := exists_mem_extremeSupportedNondominatedSet_of_isCompact hY_ne hY_comp
  have hHull :=
    subset_convexHull_extremeSupportedNondominatedSet_add_orthant hY_comp hESN_fin hESN_ne
  let r := (extremeSupportedNondominatedSet (J '' S)).ncard
  have hr : 0 < r := (Set.ncard_pos hESN_fin).mpr hESN_ne
  let e := sortedESN (J '' S)
  have he_range := sortedESN_range hESN_fin; have he_mono := sortedESN_strictMono_fst hESN_fin
  have hxL_ex : ∃ xL ∈ S, J xL = e ⟨0, hr⟩ :=
    extremeSupportedNondominatedSet_subset _ (he_range.subset ⟨_, rfl⟩)
  have hxR_ex : ∃ xR ∈ S, J xR = e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ :=
    extremeSupportedNondominatedSet_subset _ (he_range.subset ⟨_, rfl⟩)
  let xL := Classical.choose hxL_ex; let xR := Classical.choose hxR_ex
  have hxL_spec := Classical.choose_spec hxL_ex; have hxR_spec := Classical.choose_spec hxR_ex
  have hInit0 : IsDichotomicInit S J xL xR (if J xL = J xR then [] else [(J xL, J xR)])
      {J xL, J xR} (if J xL = J xR then {xL} else {xL, xR}) :=
    ⟨hxL_spec.1, hxR_spec.1, hxL_spec.2 ▸ isLexMinLeft_of_sorted hr he_range he_mono hHull,
      hxR_spec.2 ▸ isLexMinRight_of_sorted hr he_range he_mono hHull,
      fun h ↦ by simp [h], fun h ↦ by simp [h], by simp⟩
  have hmin_ex : ∀ yl yr : Fin 2 → ℝ,
      ∃ xStar ∈ S, IsMinOn (fun x ↦ ∑ i, chordNormal yl yr i * J x i) S xStar := fun yl yr ↦ by
    have hcont : Continuous (fun z : Fin 2 → ℝ ↦ ∑ i, chordNormal yl yr i * z i) := by fun_prop
    obtain ⟨_, ⟨xStar, hxStar, rfl⟩, hyStar⟩ := hY_comp.exists_isMinOn hY_ne hcont.continuousOn
    exact ⟨xStar, hxStar, fun x hx ↦ hyStar ⟨x, hx, rfl⟩⟩
  let next : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × Finset (Fin 2 → ℝ) × Finset U →
      List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × Finset (Fin 2 → ℝ) × Finset U := fun st ↦
    match st.1 with
    | [] => st
    | (yl, yr) :: L_rest =>
      let xStar := Classical.choose (hmin_ex yl yr)
      if ∑ i, chordNormal yl yr i * J xStar i < ∑ i, chordNormal yl yr i * yl i then
        (L_rest ++ [(yl, J xStar), (J xStar, yr)], insert (J xStar) st.2.1, insert xStar st.2.2)
      else (L_rest, st.2.1, st.2.2)
  let initSt : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × Finset (Fin 2 → ℝ) × Finset U :=
    (if J xL = J xR then [] else [(J xL, J xR)], {J xL, J xR},
      if J xL = J xR then {xL} else {xL, xR})
  let seq : ℕ → _ := fun t ↦ Nat.iterate next t initSt
  let Lseq : ℕ → _ := fun t ↦ (seq t).1; let Yseq : ℕ → _ := fun t ↦ (seq t).2.1
  let Xseq : ℕ → _ := fun t ↦ (seq t).2.2
  have hstep_of_ne : ∀ t, Lseq t ≠ [] →
      IsDichotomicStep S J (Lseq t) (Yseq t) (Xseq t)
        (Lseq (t + 1)) (Yseq (t + 1)) (Xseq (t + 1)) := by
    intro t hne
    have hseq_succ : seq (t + 1) = next (seq t) := Function.iterate_succ_apply' next t initSt
    cases hL : Lseq t with
    | nil => exact absurd hL hne
    | cons hd L_rest =>
      rcases hd with ⟨yl, yr⟩
      let xStar := Classical.choose (hmin_ex yl yr)
      have hxStar := Classical.choose_spec (hmin_ex yl yr)
      have hseq_eq : seq t = ((yl, yr) :: L_rest, Yseq t, Xseq t) := Prod.ext hL rfl
      refine ⟨yl, yr, L_rest, xStar, rfl, hxStar.1, hxStar.2, fun himp ↦ ?_, fun himp ↦ ?_⟩
      · have hnxt : seq (t + 1) = (L_rest ++ [(yl, J xStar), (J xStar, yr)],
            insert (J xStar) (Yseq t), insert xStar (Xseq t)) := by
          rw [hseq_succ, hseq_eq]; dsimp [next]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd himp h)]
        exact ⟨by simp [Lseq, hnxt], by simp [Yseq, hnxt], by simp [Xseq, hnxt]⟩
      · have hnxt : seq (t + 1) = (L_rest, Yseq t, Xseq t) := by
          rw [hseq_succ, hseq_eq]; dsimp [next]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h himp)]
        exact ⟨by simp [Lseq, hnxt], by simp [Yseq, hnxt], by simp [Xseq, hnxt]⟩
  have hterm_ex : ∃ t, Lseq t = [] := by
    by_contra hnot; push Not at hnot
    by_cases hr1 : r = 1
    · have hLR : J xL = J xR := by
        rw [hxL_spec.2, hxR_spec.2]; congr 1; exact Fin.ext (by omega)
      exact hnot 0 (by dsimp [Lseq, seq, initSt]; simp [hLR])
    · have hr2 : 2 ≤ r := by omega
      obtain ⟨_, _, hY_inv, hcard_eq, _, _, hseg_uniq, _⟩ := dichotomic_invariants_of_steps hr2
        he_range he_mono hHull ⟨xL, xR, hInit0⟩ (fun t _ ↦ hstep_of_ne t (hnot t)) (4 * r) le_rfl
      have hY_le := card_le_of_subset_lowerBoundarySet hr2 (Yseq (4 * r))
        (fun y hy ↦ (hY_inv y hy).2.1) hseg_uniq
      omega
  exact ⟨Nat.find hterm_ex, Lseq, Yseq, Xseq, ⟨xL, xR, hInit0⟩,
    fun t ht ↦ hstep_of_ne t (Nat.find_min hterm_ex ht), Nat.find_spec hterm_ex⟩

/-- **Parameterized existence and finite termination of biobjective dichotomic search**:
starting from any valid `IsDichotomicInit` state `(xL, xR, L₀, Y₀, X₀)` and any state-threaded
weighted-sum subproblem solver `stepChoice`, iterating the dichotomic queue transitions produces a
terminating `IsDichotomicRun` at some finite step `T`. -/
theorem exists_dichotomicRun_from_init {U σ : Type*} [DecidableEq U] {S : Set U} {J : U → Fin 2 → ℝ}
    (hY_ne : (J '' S).Nonempty) (hY_comp : IsCompact (J '' S))
    (hESN_fin : (extremeSupportedNondominatedSet (J '' S)).Finite)
    {xL xR : U} {L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Y₀ : Finset (Fin 2 → ℝ)} {X₀ : Finset U}
    (hInit : IsDichotomicInit S J xL xR L₀ Y₀ X₀) (s₀ : σ)
    (stepChoice : ∀ (_s : σ) (yl yr : Fin 2 → ℝ), yl 0 < yr 0 → yr 1 < yl 1 →
      ∃ (xStar : U) (_s' : σ),
        xStar ∈ S ∧ IsMinOn (fun x ↦ ∑ i, chordNormal yl yr i * J x i) S xStar) :
    ∃ (T : ℕ) (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset U) (sSeq : ℕ → σ),
      Lseq 0 = L₀ ∧ Yseq 0 = Y₀ ∧ Xseq 0 = X₀ ∧ sSeq 0 = s₀ ∧
      (∀ t < T, ∃ (yl yr : Fin 2 → ℝ) (rest : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
        (hlt0 : yl 0 < yr 0) (hlt1 : yr 1 < yl 1),
        Lseq t = (yl, yr) :: rest ∧
        let xStar := (stepChoice (sSeq t) yl yr hlt0 hlt1).choose
        sSeq (t + 1) = (stepChoice (sSeq t) yl yr hlt0 hlt1).choose_spec.choose ∧
        (∑ i, chordNormal yl yr i * J xStar i < ∑ i, chordNormal yl yr i * yl i →
          Lseq (t + 1) = rest ++ [(yl, J xStar), (J xStar, yr)] ∧
          Yseq (t + 1) = insert (J xStar) (Yseq t) ∧
          Xseq (t + 1) = insert xStar (Xseq t)) ∧
        (¬ ∑ i, chordNormal yl yr i * J xStar i < ∑ i, chordNormal yl yr i * yl i →
          Lseq (t + 1) = rest ∧ Yseq (t + 1) = Yseq t ∧ Xseq (t + 1) = Xseq t)) ∧
      Lseq T = [] := by
  classical
  have hESN_ne := exists_mem_extremeSupportedNondominatedSet_of_isCompact hY_ne hY_comp
  have hHull :=
    subset_convexHull_extremeSupportedNondominatedSet_add_orthant hY_comp hESN_fin hESN_ne
  let r := (extremeSupportedNondominatedSet (J '' S)).ncard
  have hr : 0 < r := (Set.ncard_pos hESN_fin).mpr hESN_ne
  let e := sortedESN (J '' S)
  have he_range := sortedESN_range hESN_fin; have he_mono := sortedESN_strictMono_fst hESN_fin
  let next : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × Finset (Fin 2 → ℝ) × Finset U × σ →
      List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × Finset (Fin 2 → ℝ) × Finset U × σ := fun st ↦
    match st.1 with
    | [] => st
    | (yl, yr) :: L_rest =>
      if h : yl 0 < yr 0 ∧ yr 1 < yl 1 then
        let xStar := (stepChoice st.2.2.2 yl yr h.1 h.2).choose
        let s' := (stepChoice st.2.2.2 yl yr h.1 h.2).choose_spec.choose
        if ∑ i, chordNormal yl yr i * J xStar i < ∑ i, chordNormal yl yr i * yl i then
          (L_rest ++ [(yl, J xStar), (J xStar, yr)], insert (J xStar) st.2.1,
            insert xStar st.2.2.1, s')
        else (L_rest, st.2.1, st.2.2.1, s')
      else (L_rest, st.2.1, st.2.2.1, st.2.2.2)
  let initSt : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × Finset (Fin 2 → ℝ) × Finset U × σ :=
    (L₀, Y₀, X₀, s₀)
  let seq : ℕ → _ := fun t ↦ Nat.iterate next t initSt
  let Lseq : ℕ → _ := fun t ↦ (seq t).1; let Yseq : ℕ → _ := fun t ↦ (seq t).2.1
  let Xseq : ℕ → _ := fun t ↦ (seq t).2.2.1; let sSeq : ℕ → _ := fun t ↦ (seq t).2.2.2
  have hstep_from_bounds : ∀ t (yl yr : Fin 2 → ℝ) (rest : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (hlt0 : yl 0 < yr 0) (hlt1 : yr 1 < yl 1),
      Lseq t = (yl, yr) :: rest →
      let xStar := (stepChoice (sSeq t) yl yr hlt0 hlt1).choose
      sSeq (t + 1) = (stepChoice (sSeq t) yl yr hlt0 hlt1).choose_spec.choose ∧
      (∑ i, chordNormal yl yr i * J xStar i < ∑ i, chordNormal yl yr i * yl i →
        Lseq (t + 1) = rest ++ [(yl, J xStar), (J xStar, yr)] ∧
        Yseq (t + 1) = insert (J xStar) (Yseq t) ∧
        Xseq (t + 1) = insert xStar (Xseq t)) ∧
      (¬ ∑ i, chordNormal yl yr i * J xStar i < ∑ i, chordNormal yl yr i * yl i →
        Lseq (t + 1) = rest ∧ Yseq (t + 1) = Yseq t ∧ Xseq (t + 1) = Xseq t) := by
    intro t yl yr rest hlt0 hlt1 hL
    have hseq_succ : seq (t + 1) = next (seq t) := Function.iterate_succ_apply' next t initSt
    have hseq_eq : seq t = ((yl, yr) :: rest, Yseq t, Xseq t, sSeq t) :=
      Prod.ext hL (Prod.ext rfl (Prod.ext rfl rfl))
    have hnext_d : next (seq t) =
        if ∑ i, chordNormal yl yr i * J (stepChoice (sSeq t) yl yr hlt0 hlt1).choose i <
            ∑ i, chordNormal yl yr i * yl i then
          (rest ++ [(yl, J (stepChoice (sSeq t) yl yr hlt0 hlt1).choose),
            (J (stepChoice (sSeq t) yl yr hlt0 hlt1).choose, yr)],
           insert (J (stepChoice (sSeq t) yl yr hlt0 hlt1).choose) (Yseq t),
           insert (stepChoice (sSeq t) yl yr hlt0 hlt1).choose (Xseq t),
           (stepChoice (sSeq t) yl yr hlt0 hlt1).choose_spec.choose)
        else (rest, Yseq t, Xseq t,
          (stepChoice (sSeq t) yl yr hlt0 hlt1).choose_spec.choose) := by
      rw [hseq_eq]; dsimp [next]
      split_ifs with h
      · rfl
      · rfl
      · exact False.elim (h ⟨hlt0, hlt1⟩)
      · exact False.elim (h ⟨hlt0, hlt1⟩)
    refine ⟨?_, fun himp ↦ ?_, fun himp ↦ ?_⟩
    · rw [show sSeq (t + 1) = (seq (t + 1)).2.2.2 from rfl, hseq_succ, hnext_d]
      split_ifs <;> rfl
    · have hnxt : seq (t + 1) =
          (rest ++ [(yl, J (stepChoice (sSeq t) yl yr hlt0 hlt1).choose),
            (J (stepChoice (sSeq t) yl yr hlt0 hlt1).choose, yr)],
           insert (J (stepChoice (sSeq t) yl yr hlt0 hlt1).choose) (Yseq t),
           insert (stepChoice (sSeq t) yl yr hlt0 hlt1).choose (Xseq t),
           (stepChoice (sSeq t) yl yr hlt0 hlt1).choose_spec.choose) := by
        rw [hseq_succ, hnext_d]; exact ite_eq_left_iff.mpr fun h ↦ absurd himp h
      exact ⟨by simp [Lseq, hnxt], by simp [Yseq, hnxt], by simp [Xseq, hnxt]⟩
    · have hnxt : seq (t + 1) = (rest, Yseq t, Xseq t,
          (stepChoice (sSeq t) yl yr hlt0 hlt1).choose_spec.choose) := by
        rw [hseq_succ, hnext_d]; exact ite_eq_right_iff.mpr fun h ↦ absurd h himp
      exact ⟨by simp [Lseq, hnxt], by simp [Yseq, hnxt], by simp [Xseq, hnxt]⟩
  have hsteps_of_hr2 : ∀ (hr2 : 2 ≤ r) (N : ℕ), (∀ t < N, Lseq t ≠ []) →
      (∀ t < N, IsDichotomicStep S J (Lseq t) (Yseq t) (Xseq t)
        (Lseq (t + 1)) (Yseq (t + 1)) (Xseq (t + 1))) ∧
      (∀ t < N, ∃ (yl yr : Fin 2 → ℝ) (rest : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
        (hlt0 : yl 0 < yr 0) (hlt1 : yr 1 < yl 1), Lseq t = (yl, yr) :: rest) := by
    intro hr2 N
    induction N with
    | zero => intro _; exact ⟨fun t ht ↦ absurd ht (Nat.not_lt_zero t),
        fun t ht ↦ absurd ht (Nat.not_lt_zero t)⟩
    | succ N ih =>
      intro hne
      obtain ⟨hSteps_N, hEx_N⟩ := ih fun s hs ↦ hne s (Nat.lt_succ_of_lt hs)
      obtain ⟨_, _, hY_inv, _, hL_inv, _, _, _⟩ := dichotomic_invariants_of_steps hr2
        he_range he_mono hHull ⟨xL, xR, hInit⟩ hSteps_N N le_rfl
      cases hLN : Lseq N with
      | nil => exact absurd hLN (hne N (Nat.lt_succ_self N))
      | cons hd rest =>
        rcases hd with ⟨yl, yr⟩
        obtain ⟨hyl_Y, hyr_Y, h0lr, _⟩ := hL_inv (yl, yr) (hLN ▸ List.mem_cons_self ..)
        obtain ⟨_, hyl_lb, _⟩ := hY_inv yl hyl_Y
        obtain ⟨_, hyr_lb, _⟩ := hY_inv yr hyr_Y
        obtain ⟨h1lr, _⟩ :=
          chordNormal_pos_of_mem_lowerBoundarySet hr2 he_range.subset he_mono hyl_lb hyr_lb h0lr
        have hxStar := (stepChoice (sSeq N) yl yr h0lr h1lr).choose_spec.choose_spec
        have hfb := hstep_from_bounds N yl yr rest h0lr h1lr hLN
        have hstepN : IsDichotomicStep S J (Lseq N) (Yseq N) (Xseq N)
            (Lseq (N + 1)) (Yseq (N + 1)) (Xseq (N + 1)) :=
          ⟨yl, yr, rest, (stepChoice (sSeq N) yl yr h0lr h1lr).choose, hLN,
            hxStar.1, hxStar.2,
            fun himp ↦ ⟨(hfb.2.1 himp).1, by simp [(hfb.2.1 himp).2.1],
              by simp [(hfb.2.1 himp).2.2]⟩,
            hfb.2.2⟩
        refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact hSteps_N t hlt
          · exact hstepN
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact hEx_N t hlt
          · exact ⟨yl, yr, rest, h0lr, h1lr, hLN⟩
  have hterm_ex : ∃ t, Lseq t = [] := by
    by_contra hnot; push Not at hnot
    by_cases hr1 : r = 1
    · have hLR : J xL = J xR := by
        have hL_mem : J xL ∈ Set.range e :=
          he_range.symm ▸ hInit.2.2.1.mem_extremeSupportedNondominatedSet
        have hR_mem : J xR ∈ Set.range e :=
          he_range.symm ▸ hInit.2.2.2.1.mem_extremeSupportedNondominatedSet
        obtain ⟨kL, hkL⟩ := hL_mem; obtain ⟨kR, hkR⟩ := hR_mem
        rw [← hkL, ← hkR]; congr 1; exact Fin.ext (by omega)
      exact hnot 0 ((hInit.2.2.2.2.1 hLR).1)
    · have hr2 : 2 ≤ r := by omega
      obtain ⟨hSteps, _⟩ := hsteps_of_hr2 hr2 (4 * r) fun t _ ↦ hnot t
      obtain ⟨_, _, hY_inv, hcard_eq, _, _, hseg_uniq, _⟩ := dichotomic_invariants_of_steps hr2
        he_range he_mono hHull ⟨xL, xR, hInit⟩ hSteps (4 * r) le_rfl
      have hY_le := card_le_of_subset_lowerBoundarySet hr2 (Yseq (4 * r))
        (fun y hy ↦ (hY_inv y hy).2.1) hseg_uniq
      omega
  let T := Nat.find hterm_ex
  have hne_T : ∀ t < T, Lseq t ≠ [] := fun t ht ↦ Nat.find_min hterm_ex ht
  have hr2_of_pos : 0 < T → 2 ≤ r := by
    intro hTpos
    by_contra hlt2
    have hr1 : r = 1 := by omega
    have hLR : J xL = J xR := by
      have hL_mem : J xL ∈ Set.range e :=
        he_range.symm ▸ hInit.2.2.1.mem_extremeSupportedNondominatedSet
      have hR_mem : J xR ∈ Set.range e :=
        he_range.symm ▸ hInit.2.2.2.1.mem_extremeSupportedNondominatedSet
      obtain ⟨kL, hkL⟩ := hL_mem; obtain ⟨kR, hkR⟩ := hR_mem
      rw [← hkL, ← hkR]; congr 1; exact Fin.ext (by omega)
    exact hne_T 0 hTpos ((hInit.2.2.2.2.1 hLR).1)
  refine ⟨T, Lseq, Yseq, Xseq, sSeq, rfl, rfl, rfl, rfl, fun t ht ↦ ?_, Nat.find_spec hterm_ex⟩
  obtain ⟨_, hEx_T⟩ := hsteps_of_hr2 (hr2_of_pos (Nat.zero_lt_of_lt ht)) T hne_T
  obtain ⟨yl, yr, rest, hlt0, hlt1, hLt⟩ := hEx_T t ht
  exact ⟨yl, yr, rest, hlt0, hlt1, hLt, hstep_from_bounds t yl yr rest hlt0 hlt1 hLt⟩

end CorrectnessAndExistence

/-! ### Worked concrete witness -/

section Witness

/-- Worked concrete witness on `S := esnFourPointSet ∪ {![3 / 2, 3 / 2]}` with `J := id`: exhibits
a valid `IsDichotomicRun` of length `T = 7` discovering the non-extreme supported point
`![3 / 2, 3 / 2]` at step `1`, yielding `|Yseq 7| = 5`, `7 = 2 * |Yseq 7| - 3`, and recovering
`dichotomicCornerFilter (Yseq 7) = esnFourPointSet`. -/
theorem dichotomicSearch_fourPoint_midpoint_witness :
    let pm : Fin 2 → ℝ := ![3 / 2, 3 / 2]
    let S : Set (Fin 2 → ℝ) := esnFourPointSet ∪ {pm}
    ∃ (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (Yseq : ℕ → Finset (Fin 2 → ℝ)),
      IsDichotomicRun S id Lseq Yseq Yseq 7 ∧ pm ∈ Yseq 7 ∧
        pm ∉ extremeSupportedNondominatedSet S ∧ (Yseq 7).card = 5 ∧
        7 = 2 * (Yseq 7).card - 3 ∧
        (dichotomicCornerFilter (Yseq 7) : Set (Fin 2 → ℝ)) = esnFourPointSet := by
  classical
  intro pm S
  let p₀ : Fin 2 → ℝ := ![0, 4]; let p₁ : Fin 2 → ℝ := ![1, 2]
  let p₂ : Fin 2 → ℝ := ![2, 1]; let p₃ : Fin 2 → ℝ := ![4, 0]
  let Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))
    | 0 => [(p₀, p₃)] | 1 => [(p₀, pm), (pm, p₃)] | 2 => [(pm, p₃), (p₀, p₁), (p₁, pm)]
    | 3 => [(p₀, p₁), (p₁, pm), (pm, p₂), (p₂, p₃)] | 4 => [(p₁, pm), (pm, p₂), (p₂, p₃)]
    | 5 => [(pm, p₂), (p₂, p₃)] | 6 => [(p₂, p₃)] | _ => []
  let Yseq : ℕ → Finset (Fin 2 → ℝ)
    | 0 => {p₀, p₃} | 1 => {p₀, pm, p₃} | 2 => {p₀, p₁, pm, p₃} | _ => {p₀, p₁, pm, p₂, p₃}
  have hmem_S : ∀ z, z ∈ S ↔ z = p₀ ∨ z = p₁ ∨ z = pm ∨ z = p₂ ∨ z = p₃ := fun z ↦ by
    simp only [S, Set.mem_union, mem_esnFourPointSet_iff, Set.mem_singleton_iff]; tauto
  have hp₀_S : p₀ ∈ S := (hmem_S p₀).mpr (Or.inl rfl)
  have hp₁_S : p₁ ∈ S := (hmem_S p₁).mpr (Or.inr (Or.inl rfl))
  have hpm_S : pm ∈ S := (hmem_S pm).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hp₂_S : p₂ ∈ S := (hmem_S p₂).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hp₃_S : p₃ ∈ S := (hmem_S p₃).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hS_all : ∀ P : (Fin 2 → ℝ) → Prop, P p₀ → P p₁ → P pm → P p₂ → P p₃ → ∀ z ∈ S, P z :=
    fun P h0 h1 hm h2 h3 z hz ↦ by
      rcases (hmem_S z).mp hz with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hmin_check : ∀ (yl yr xStar : Fin 2 → ℝ),
      (∀ z ∈ S, ∑ i, chordNormal yl yr i * xStar i ≤ ∑ i, chordNormal yl yr i * z i) →
      IsMinOn (fun x : Fin 2 → ℝ ↦ ∑ i, chordNormal yl yr i * id x i) S xStar :=
    fun _ _ _ h x hx ↦ h x hx
  have hInit : IsDichotomicInit S id p₀ p₃ (Lseq 0) (Yseq 0) (Yseq 0) := by
    have hlexL : IsLexMinLeft (id '' S) p₀ := by
      rw [Set.image_id]; refine ⟨hp₀_S, hS_all _ ?_ ?_ ?_ ?_ ?_, fun z hz hz0 ↦ ?_⟩
      all_goals norm_num [p₀, p₁, pm, p₂, p₃]
      exact (hS_all (fun z ↦ z 0 ≤ p₀ 0 → p₀ 1 ≤ z 1) (fun _ ↦ le_rfl)
        (fun h ↦ by norm_num [p₀, p₁] at h) (fun h ↦ by norm_num [p₀, pm] at h)
        (fun h ↦ by norm_num [p₀, p₂] at h) (fun h ↦ by norm_num [p₀, p₃] at h)) z hz hz0
    have hlexR : IsLexMinRight (id '' S) p₃ := by
      rw [Set.image_id]; refine ⟨hp₃_S, hS_all _ ?_ ?_ ?_ ?_ ?_, fun z hz hz1 ↦ ?_⟩
      all_goals norm_num [p₀, p₁, pm, p₂, p₃]
      exact (hS_all (fun z ↦ z 1 ≤ p₃ 1 → p₃ 0 ≤ z 0) (fun h ↦ by norm_num [p₀, p₃] at h)
        (fun h ↦ by norm_num [p₁, p₃] at h) (fun h ↦ by norm_num [pm, p₃] at h)
        (fun h ↦ by norm_num [p₂, p₃] at h) (fun _ ↦ le_rfl)) z hz hz1
    exact ⟨hp₀_S, hp₃_S, hlexL, hlexR, fun h ↦ absurd (congrFun h 0) (by norm_num [p₀, p₃]),
      fun _ ↦ ⟨rfl, by simp [Yseq]⟩, by simp [Yseq]⟩
  have hRun : IsDichotomicRun S id Lseq Yseq Yseq 7 := by
    refine ⟨⟨p₀, p₃, hInit⟩, fun t ht ↦ ?_, rfl⟩
    interval_cases t
    · refine ⟨p₀, p₃, [], pm, rfl, hpm_S, hmin_check p₀ p₃ pm (hS_all _ ?_ ?_ ?_ ?_ ?_),
        fun _ ↦ ⟨rfl, by ext y; simp [Yseq]; tauto, by ext y; simp [Yseq]; tauto⟩,
        fun h ↦ by exfalso; norm_num [Fin.sum_univ_two, p₀, pm, p₃] at h⟩ <;>
        norm_num [Fin.sum_univ_two, p₀, p₁, pm, p₂, p₃]
    · refine ⟨p₀, pm, [(pm, p₃)], p₁, rfl, hp₁_S, hmin_check p₀ pm p₁ (hS_all _ ?_ ?_ ?_ ?_ ?_),
        fun _ ↦ ⟨rfl, by ext y; simp [Yseq]; tauto, by ext y; simp [Yseq]; tauto⟩,
        fun h ↦ by exfalso; norm_num [Fin.sum_univ_two, p₀, p₁, pm] at h⟩ <;>
        norm_num [Fin.sum_univ_two, p₀, p₁, pm, p₂, p₃]
    · refine ⟨pm, p₃, [(p₀, p₁), (p₁, pm)], p₂, rfl, hp₂_S,
        hmin_check pm p₃ p₂ (hS_all _ ?_ ?_ ?_ ?_ ?_),
        fun _ ↦ ⟨rfl, by ext y; simp [Yseq]; tauto, by ext y; simp [Yseq]; tauto⟩,
        fun h ↦ by exfalso; norm_num [Fin.sum_univ_two, pm, p₂, p₃] at h⟩ <;>
        norm_num [Fin.sum_univ_two, p₀, p₁, pm, p₂, p₃]
    · refine ⟨p₀, p₁, [(p₁, pm), (pm, p₂), (p₂, p₃)], p₀, rfl, hp₀_S,
        hmin_check p₀ p₁ p₀ (hS_all _ ?_ ?_ ?_ ?_ ?_), fun h ↦ absurd h (lt_irrefl _),
        fun _ ↦ ⟨rfl, rfl, rfl⟩⟩ <;> norm_num [Fin.sum_univ_two, p₀, p₁, pm, p₂, p₃]
    · refine ⟨p₁, pm, [(pm, p₂), (p₂, p₃)], p₁, rfl, hp₁_S,
        hmin_check p₁ pm p₁ (hS_all _ ?_ ?_ ?_ ?_ ?_), fun h ↦ absurd h (lt_irrefl _),
        fun _ ↦ ⟨rfl, rfl, rfl⟩⟩ <;> norm_num [Fin.sum_univ_two, p₀, p₁, pm, p₂, p₃]
    · refine ⟨pm, p₂, [(p₂, p₃)], pm, rfl, hpm_S,
        hmin_check pm p₂ pm (hS_all _ ?_ ?_ ?_ ?_ ?_), fun h ↦ absurd h (lt_irrefl _),
        fun _ ↦ ⟨rfl, rfl, rfl⟩⟩ <;> norm_num [Fin.sum_univ_two, p₀, p₁, pm, p₂, p₃]
    · refine ⟨p₂, p₃, [], p₂, rfl, hp₂_S,
        hmin_check p₂ p₃ p₂ (hS_all _ ?_ ?_ ?_ ?_ ?_), fun h ↦ absurd h (lt_irrefl _),
        fun _ ↦ ⟨rfl, rfl, rfl⟩⟩ <;> norm_num [Fin.sum_univ_two, p₀, p₁, pm, p₂, p₃]
  have hnotlt : ∀ a b : Fin 2 → ℝ, b 0 < a 0 ∨ b 1 < a 1 → ¬ (a < b) := fun a b h hlt ↦
    h.elim (fun h0 ↦ h0.not_ge (hlt.le 0)) (fun h1 ↦ h1.not_ge (hlt.le 1))
  have hESN_eq : extremeSupportedNondominatedSet S = esnFourPointSet := by
    ext y; rw [mem_esnFourPointSet_iff]; change _ ↔ y = p₀ ∨ y = p₁ ∨ y = p₂ ∨ y = p₃
    constructor
    · intro hy; rcases (hmem_S y).mp (extremeSupportedNondominatedSet_subset S hy) with
        rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exfalso
        have hpf1 : p₁ ∈ paretoFrontSet S := ⟨hp₁_S, hS_all _
          (hnotlt _ _ (Or.inr (by norm_num [p₀, p₁]))) (lt_irrefl _)
          (hnotlt _ _ (Or.inl (by norm_num [pm, p₁])))
          (hnotlt _ _ (Or.inl (by norm_num [p₂, p₁])))
          (hnotlt _ _ (Or.inl (by norm_num [p₃, p₁])))⟩
        have hpf2 : p₂ ∈ paretoFrontSet S := ⟨hp₂_S, hS_all _
          (hnotlt _ _ (Or.inr (by norm_num [p₀, p₂])))
          (hnotlt _ _ (Or.inr (by norm_num [p₁, p₂])))
          (hnotlt _ _ (Or.inr (by norm_num [pm, p₂]))) (lt_irrefl _)
          (hnotlt _ _ (Or.inl (by norm_num [p₃, p₂])))⟩
        have hconv : pm ∈ convexHull ℝ (paretoFrontSet S \ {pm}) := by
          refine segment_subset_convexHull (s := paretoFrontSet S \ {pm})
            ⟨hpf1, fun h ↦ by have := congrFun h 0; norm_num [p₁, pm] at this⟩
            ⟨hpf2, fun h ↦ by have := congrFun h 0; norm_num [p₂, pm] at this⟩ ?_
          rw [segment_eq_image]; refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
          ext i; fin_cases i <;> norm_num [p₁, p₂, pm]
        exact hy.2 pm hconv le_rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · have hstrict : ∀ (q w : Fin 2 → ℝ), q ∈ S → (∀ i, 0 < w i) →
          (∀ z ∈ S, z ≠ q → ∑ i, w i * q i < ∑ i, w i * z i) →
          q ∈ extremeSupportedNondominatedSet S := fun q w hq hw hlt ↦
        isExtremeSupportedNondominated_of_strictMinOn_weighted hq hw hlt
      rintro (rfl | rfl | rfl | rfl) <;> [
        refine hstrict p₀ ![3, 1] hp₀_S (fun i ↦ by fin_cases i <;> norm_num) ?_;
        refine hstrict p₁ ![3, 2] hp₁_S (fun i ↦ by fin_cases i <;> norm_num) ?_;
        refine hstrict p₂ ![2, 3] hp₂_S (fun i ↦ by fin_cases i <;> norm_num) ?_;
        refine hstrict p₃ ![1, 3] hp₃_S (fun i ↦ by fin_cases i <;> norm_num) ?_] <;>
        exact fun z hz hne ↦ by
          rcases (hmem_S z).mp hz with rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hne | norm_num [Fin.sum_univ_two, p₀, p₁, pm, p₂, p₃]
  have hY7_card : (Yseq 7).card = 5 := by
    have hc : ∀ (x : Fin 2 → ℝ) (s : Finset (Fin 2 → ℝ)), (∀ y ∈ s, x 0 ≠ y 0) → x ∉ s :=
      fun x s h hm ↦ h x hm rfl
    change ({p₀, p₁, pm, p₂, p₃} : Finset (Fin 2 → ℝ)).card = 5
    rw [Finset.card_insert_of_notMem (hc _ _ <| by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl | rfl | rfl | rfl) <;>
            norm_num [p₀, p₁, pm, p₂, p₃]),
      Finset.card_insert_of_notMem (hc _ _ <| by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl | rfl | rfl) <;>
            norm_num [p₀, p₁, pm, p₂, p₃]),
      Finset.card_insert_of_notMem (hc _ _ <| by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl | rfl) <;>
            norm_num [p₀, p₁, pm, p₂, p₃]),
      Finset.card_insert_of_notMem (hc _ _ <| by
          simp only [Finset.mem_singleton]; rintro y rfl; norm_num [p₂, p₃]),
      Finset.card_singleton]
  have hS_comp : IsCompact S := ((Set.toFinite ({p₀, p₁, pm, p₂, p₃} : Set _)).subset fun z hz ↦
    by rcases (hmem_S z).mp hz with rfl | rfl | rfl | rfl | rfl <;> simp).isCompact
  have hESN_fin : (extremeSupportedNondominatedSet (id '' S)).Finite := by
    rw [Set.image_id, hESN_eq]
    exact (Set.toFinite ({p₀, p₁, p₂, p₃} : Set _)).subset fun z hz ↦ by
      rw [mem_esnFourPointSet_iff] at hz; change z = p₀ ∨ z = p₁ ∨ z = p₂ ∨ z = p₃ at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp
  have hcorr := dichotomicSearch_correctness (by simpa [Set.image_id] using hS_comp) hESN_fin hRun
  have hFilter_eq : (dichotomicCornerFilter (Yseq 7) : Set (Fin 2 → ℝ)) = esnFourPointSet := by
    simpa [Set.image_id, hESN_eq] using hcorr.2.2.1
  have hpm_not : pm ∉ extremeSupportedNondominatedSet S := by
    rw [hESN_eq, mem_esnFourPointSet_iff]
    rintro (h | h | h | h) <;> have := congrFun h 0 <;> norm_num [p₀, p₁, pm, p₂, p₃] at this
  exact ⟨Lseq, Yseq, hRun, by simp [Yseq], hpm_not, hY7_card, by omega, hFilter_eq⟩

end Witness

end Multiobjective
