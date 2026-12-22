module

public import PaperLib.Probability.Copula.Symmetry

/-!
# Non-Exchangeability, Radial Asymmetry, and Pointwise Maximal Asymmetry of Bivariate Copulas

This module develops the uniform-norm non-exchangeability measure `μ_T(C)`
(`Copula.nonExchangeability`) and radial asymmetry measure `μ_R(C)` (`Copula.radialAsymmetry`) of
bivariate copulas, establishing their `2`-Lipschitz continuity with respect to the uniform norm on
`C(unitInterval × unitInterval, ℝ)`, unsigned and signed attainment on
`unitInterval × unitInterval`,
vanishing characterizations, and dihedral `D₄` transformation laws (including both cosets of the
Klein four-subgroup), together with the Klement–Mesiar and Nelsen closed-form pointwise maximal
asymmetry functions `d_T(u, v)` (`maxNonExchangeabilityFun`) and `d_R(u, v)`
(`maxRadialAsymmetryFun`), explicit evaluations at `Copula.ordinalMW (1 / 3)` and its horizontal
reflection, and full-range attainment `Set.Icc 0 (1 / 3)` for both `μ_T` and `μ_R`.

## Main declarations

* `ProbabilityTheory.Copula.nonExchangeability`, `ProbabilityTheory.Copula.radialAsymmetry`,
  `ProbabilityTheory.Copula.abs_nonExchangeability_sub_le`,
  `ProbabilityTheory.Copula.abs_radialAsymmetry_sub_le`: uniform non-exchangeability and radial
  asymmetry measures and their `2`-Lipschitz continuity under `‖·‖_∞`.
* `ProbabilityTheory.Copula.isGreatest_nonExchangeability`,
  `ProbabilityTheory.Copula.isGreatest_sub_swap_nonExchangeability`,
  `ProbabilityTheory.Copula.exists_sub_swap_eq_nonExchangeability`,
  `ProbabilityTheory.Copula.isGreatest_radialAsymmetry`,
  `ProbabilityTheory.Copula.isGreatest_sub_survival_radialAsymmetry`,
  `ProbabilityTheory.Copula.exists_sub_survival_eq_radialAsymmetry`,
  `ProbabilityTheory.Copula.nonExchangeability_smul_dihedral`,
  `ProbabilityTheory.Copula.nonExchangeability_smul_dihedral_of_not_commute`,
  `ProbabilityTheory.Copula.radialAsymmetry_smul_dihedral`: unsigned and signed maxima, vanishing
  iff symmetry, and `DihedralGroup 4` transformation laws.
* `ProbabilityTheory.maxNonExchangeabilityFun`, `ProbabilityTheory.maxRadialAsymmetryFun`,
  `ProbabilityTheory.maxNonExchangeabilityFun_eq`,
  `ProbabilityTheory.isGreatest_maxNonExchangeabilityFun`,
  `ProbabilityTheory.maxRadialAsymmetryFun_eq`,
  `ProbabilityTheory.isGreatest_maxRadialAsymmetryFun`: exact closed forms and copula attainment
  for the pointwise maximal asymmetry envelopes.
* `ProbabilityTheory.Copula.nonExchangeability_le_one_third`,
  `ProbabilityTheory.Copula.radialAsymmetry_le_one_third`,
  `ProbabilityTheory.Copula.radialAsymmetry_ordinalMW_one_third`,
  `ProbabilityTheory.Copula.nonExchangeability_ordinalMW_one_third`,
  `ProbabilityTheory.Copula.nonExchangeability_reflectFst_ordinalMW_one_third`,
  `ProbabilityTheory.Copula.radialAsymmetry_reflectFst_ordinalMW_one_third`,
  `ProbabilityTheory.Copula.range_nonExchangeability`,
  `ProbabilityTheory.Copula.range_radialAsymmetry`: sharp global `1 / 3` bounds, canonical ordinal
  witnesses, and exact `[0, 1 / 3]` ranges.

## References

* Damjana Kokol Bukovšek, Tomaž Košir, Blaž Mojškerc, Matjaž Omladič, *The relation between
  non-exchangeability and radial asymmetry of copulas*, arXiv:2610.16631 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Function Set Topology

namespace ProbabilityTheory

namespace Copula

/-! ### 1. Non-Exchangeability `μ_T(C)` and Radial Asymmetry `μ_R(C)` -/

private lemma isGreatest_sSup_range {f : unitInterval × unitInterval → ℝ} (hf : Continuous f) :
    IsGreatest (Set.range f) (sSup (Set.range f)) :=
  ⟨(isCompact_range hf).sSup_mem (Set.range_nonempty f),
    fun _ hx ↦ le_csSup (isCompact_range hf).bddAbove hx⟩

private lemma zmod4_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- The **measure of non-exchangeability** `μ_T(C) = sup_{u, v ∈ [0, 1]} |C(u, v) - C(v, u)|` of a
bivariate copula `C`. -/
def nonExchangeability (C : Copula) : ℝ :=
  sSup (Set.range fun p : unitInterval × unitInterval ↦ |C p.1 p.2 - C p.2 p.1|)

/-- The **measure of radial asymmetry** `μ_R(C) = sup_{u, v ∈ [0, 1]} |C(u, v) - Ĉ(u, v)|` of a
bivariate copula `C`. -/
def radialAsymmetry (C : Copula) : ℝ :=
  sSup (Set.range fun p : unitInterval × unitInterval ↦ |C p.1 p.2 - C.survival p.1 p.2|)

/-- Definitional unfolding of `Copula.nonExchangeability`. -/
theorem nonExchangeability_def (C : Copula) :
    C.nonExchangeability =
      sSup (Set.range fun p : unitInterval × unitInterval ↦ |C p.1 p.2 - C p.2 p.1|) := (rfl)

/-- Definitional unfolding of `Copula.radialAsymmetry`. -/
theorem radialAsymmetry_def (C : Copula) :
    C.radialAsymmetry =
      sSup (Set.range fun p : unitInterval × unitInterval ↦ |C p.1 p.2 - C.survival p.1 p.2|) :=
  (rfl)

/-- `C.nonExchangeability` is attained as the greatest element of
`{|C(u, v) - C(v, u)| : (u, v) ∈ [0, 1]²}`. -/
theorem isGreatest_nonExchangeability (C : Copula) :
    IsGreatest (Set.range fun p : unitInterval × unitInterval ↦ |C p.1 p.2 - C p.2 p.1|)
      C.nonExchangeability :=
  isGreatest_sSup_range ((C.continuous_uncurry.sub (C.continuous_uncurry.comp continuous_swap)).abs)

/-- Pointwise bound `|C(u, v) - C(v, u)| ≤ C.nonExchangeability`. -/
theorem abs_sub_swap_le_nonExchangeability (C : Copula) (u v : unitInterval) :
    |C u v - C v u| ≤ C.nonExchangeability :=
  C.isGreatest_nonExchangeability.2 ⟨(u, v), rfl⟩

/-- Signed pointwise bound `C(u, v) - C(v, u) ≤ C.nonExchangeability`. -/
theorem sub_swap_le_nonExchangeability (C : Copula) (u v : unitInterval) :
    C u v - C v u ≤ C.nonExchangeability :=
  (le_abs_self _).trans (C.abs_sub_swap_le_nonExchangeability u v)

/-- Attainment of `C.nonExchangeability` at a point `(u, v) ∈ [0, 1]²`. -/
theorem exists_abs_sub_swap_eq_nonExchangeability (C : Copula) :
    ∃ u v : unitInterval, |C u v - C v u| = C.nonExchangeability :=
  let ⟨⟨u, v⟩, huv⟩ := C.isGreatest_nonExchangeability.1; ⟨u, v, huv⟩

/-- Signed attainment of `C.nonExchangeability`: there exist `u, v ∈ [0, 1]` such that
`C(u, v) - C(v, u) = C.nonExchangeability`. -/
theorem exists_sub_swap_eq_nonExchangeability (C : Copula) :
    ∃ u v : unitInterval, C u v - C v u = C.nonExchangeability := by
  obtain ⟨u, v, huv⟩ := C.exists_abs_sub_swap_eq_nonExchangeability
  rcases le_total 0 (C u v - C v u) with h | h
  · exact ⟨u, v, by rwa [abs_of_nonneg h] at huv⟩
  · exact ⟨v, u, by rw [abs_of_nonpos h] at huv; linarith⟩

/-- `C.nonExchangeability` coincides with the greatest signed difference `C(u, v) - C(v, u)` on
`unitInterval × unitInterval`. -/
theorem isGreatest_sub_swap_nonExchangeability (C : Copula) :
    IsGreatest (Set.range fun p : unitInterval × unitInterval ↦ C p.1 p.2 - C p.2 p.1)
      C.nonExchangeability :=
  ⟨let ⟨u, v, huv⟩ := C.exists_sub_swap_eq_nonExchangeability; ⟨(u, v), huv⟩,
    by rintro _ ⟨⟨u, v⟩, rfl⟩; exact C.sub_swap_le_nonExchangeability u v⟩

/-- Universal upper-bound characterization of `C.nonExchangeability` via `|C(u, v) - C(v, u)|`. -/
theorem nonExchangeability_le_iff {C : Copula} {M : ℝ} :
    C.nonExchangeability ≤ M ↔ ∀ u v : unitInterval, |C u v - C v u| ≤ M := by
  refine ⟨fun h u v ↦ (C.abs_sub_swap_le_nonExchangeability u v).trans h, fun h ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := C.exists_abs_sub_swap_eq_nonExchangeability
  exact huv ▸ h u v

/-- Signed universal upper-bound characterization of `C.nonExchangeability`:
`C.nonExchangeability ≤ M ↔ ∀ u v, C(u, v) - C(v, u) ≤ M` for every `M : ℝ`. -/
theorem nonExchangeability_le_iff_sub {C : Copula} {M : ℝ} :
    C.nonExchangeability ≤ M ↔ ∀ u v : unitInterval, C u v - C v u ≤ M :=
  ⟨fun h u v ↦ (C.sub_swap_le_nonExchangeability u v).trans h,
    fun h ↦ nonExchangeability_le_iff.mpr fun u v ↦ abs_sub_le_iff.mpr ⟨h u v, h v u⟩⟩

/-- `C.nonExchangeability` equals `dist C.toContinuousMap C.swap.toContinuousMap`. -/
theorem nonExchangeability_eq_dist_toContinuousMap (C : Copula) :
    C.nonExchangeability = dist C.toContinuousMap C.swap.toContinuousMap := by
  refine le_antisymm (nonExchangeability_le_iff.mpr fun u v ↦ ?_)
    (ContinuousMap.dist_le_iff_of_nonempty.mpr fun ⟨u, v⟩ ↦ ?_)
  · simpa only [Real.dist_eq, toContinuousMap_apply, swap_apply] using
      ContinuousMap.dist_apply_le_dist (f := C.toContinuousMap) (g := C.swap.toContinuousMap) (u, v)
  · simpa only [Real.dist_eq, toContinuousMap_apply, swap_apply] using
      C.abs_sub_swap_le_nonExchangeability u v

/-- `Copula.nonExchangeability` is `2`-Lipschitz with respect to the uniform norm on
`C(unitInterval × unitInterval, ℝ)`. -/
theorem abs_nonExchangeability_sub_le (C₁ C₂ : Copula) :
    |C₁.nonExchangeability - C₂.nonExchangeability| ≤
      2 * dist C₁.toContinuousMap C₂.toContinuousMap := by
  have hdir (A B : Copula) :
      A.nonExchangeability - B.nonExchangeability ≤
        2 * dist A.toContinuousMap B.toContinuousMap := by
    rw [nonExchangeability_eq_dist_toContinuousMap, nonExchangeability_eq_dist_toContinuousMap]
    have h1 := dist_triangle A.toContinuousMap B.toContinuousMap A.swap.toContinuousMap
    have h2 := dist_triangle B.toContinuousMap B.swap.toContinuousMap A.swap.toContinuousMap
    rw [dist_comm B.swap.toContinuousMap, dist_toContinuousMap_swap] at h2
    linarith
  exact abs_sub_le_iff.mpr
    ⟨hdir C₁ C₂, dist_comm C₂.toContinuousMap C₁.toContinuousMap ▸ hdir C₂ C₁⟩

/-- `C.radialAsymmetry` is attained as the greatest element of
`{|C(u, v) - Ĉ(u, v)| : (u, v) ∈ [0, 1]²}`. -/
theorem isGreatest_radialAsymmetry (C : Copula) :
    IsGreatest (Set.range fun p : unitInterval × unitInterval ↦ |C p.1 p.2 - C.survival p.1 p.2|)
      C.radialAsymmetry :=
  isGreatest_sSup_range ((C.continuous_uncurry.sub C.survival.continuous_uncurry).abs)

/-- Pointwise bound `|C(u, v) - Ĉ(u, v)| ≤ C.radialAsymmetry`. -/
theorem abs_sub_survival_le_radialAsymmetry (C : Copula) (u v : unitInterval) :
    |C u v - C.survival u v| ≤ C.radialAsymmetry :=
  C.isGreatest_radialAsymmetry.2 ⟨(u, v), rfl⟩

/-- Signed pointwise bound `C(u, v) - Ĉ(u, v) ≤ C.radialAsymmetry`. -/
theorem sub_survival_le_radialAsymmetry (C : Copula) (u v : unitInterval) :
    C u v - C.survival u v ≤ C.radialAsymmetry :=
  (le_abs_self _).trans (C.abs_sub_survival_le_radialAsymmetry u v)

/-- Attainment of `C.radialAsymmetry` at a point `(u, v) ∈ [0, 1]²`. -/
theorem exists_abs_sub_survival_eq_radialAsymmetry (C : Copula) :
    ∃ u v : unitInterval, |C u v - C.survival u v| = C.radialAsymmetry :=
  let ⟨⟨u, v⟩, huv⟩ := C.isGreatest_radialAsymmetry.1; ⟨u, v, huv⟩

/-- Signed attainment of `C.radialAsymmetry`: there exist `u, v ∈ [0, 1]` such that
`C(u, v) - Ĉ(u, v) = C.radialAsymmetry`. -/
theorem exists_sub_survival_eq_radialAsymmetry (C : Copula) :
    ∃ u v : unitInterval, C u v - C.survival u v = C.radialAsymmetry := by
  obtain ⟨u, v, huv⟩ := C.exists_abs_sub_survival_eq_radialAsymmetry
  rcases le_total 0 (C u v - C.survival u v) with h | h
  · exact ⟨u, v, by rwa [abs_of_nonneg h] at huv⟩
  · refine ⟨unitInterval.symm u, unitInterval.symm v, ?_⟩
    rw [abs_of_nonpos h] at huv
    simp only [survival_apply, unitInterval.coe_symm_eq, unitInterval.symm_symm] at huv ⊢
    linarith

/-- `C.radialAsymmetry` coincides with the greatest signed difference `C(u, v) - Ĉ(u, v)` on
`unitInterval × unitInterval`. -/
theorem isGreatest_sub_survival_radialAsymmetry (C : Copula) :
    IsGreatest (Set.range fun p : unitInterval × unitInterval ↦ C p.1 p.2 - C.survival p.1 p.2)
      C.radialAsymmetry :=
  ⟨let ⟨u, v, huv⟩ := C.exists_sub_survival_eq_radialAsymmetry; ⟨(u, v), huv⟩,
    by rintro _ ⟨⟨u, v⟩, rfl⟩; exact C.sub_survival_le_radialAsymmetry u v⟩

/-- Universal upper-bound characterization of `C.radialAsymmetry` via `|C(u, v) - Ĉ(u, v)|`. -/
theorem radialAsymmetry_le_iff {C : Copula} {M : ℝ} :
    C.radialAsymmetry ≤ M ↔ ∀ u v : unitInterval, |C u v - C.survival u v| ≤ M := by
  refine ⟨fun h u v ↦ (C.abs_sub_survival_le_radialAsymmetry u v).trans h, fun h ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := C.exists_abs_sub_survival_eq_radialAsymmetry
  exact huv ▸ h u v

/-- Signed universal upper-bound characterization of `C.radialAsymmetry`:
`C.radialAsymmetry ≤ M ↔ ∀ u v, C(u, v) - Ĉ(u, v) ≤ M` for every `M : ℝ`. -/
theorem radialAsymmetry_le_iff_sub {C : Copula} {M : ℝ} :
    C.radialAsymmetry ≤ M ↔ ∀ u v : unitInterval, C u v - C.survival u v ≤ M :=
  ⟨fun h u v ↦ (C.sub_survival_le_radialAsymmetry u v).trans h, fun h ↦ by
    obtain ⟨u, v, huv⟩ := C.exists_sub_survival_eq_radialAsymmetry
    exact huv ▸ h u v⟩

/-- `C.radialAsymmetry` equals `dist C.toContinuousMap C.survival.toContinuousMap`. -/
theorem radialAsymmetry_eq_dist_toContinuousMap (C : Copula) :
    C.radialAsymmetry = dist C.toContinuousMap C.survival.toContinuousMap := by
  refine le_antisymm (radialAsymmetry_le_iff.mpr fun u v ↦ ?_)
    (ContinuousMap.dist_le_iff_of_nonempty.mpr fun ⟨u, v⟩ ↦ ?_)
  · simpa only [Real.dist_eq, toContinuousMap_apply] using
      ContinuousMap.dist_apply_le_dist (f := C.toContinuousMap)
        (g := C.survival.toContinuousMap) (u, v)
  · simpa only [Real.dist_eq, toContinuousMap_apply] using
      C.abs_sub_survival_le_radialAsymmetry u v

/-- `Copula.radialAsymmetry` is `2`-Lipschitz with respect to the uniform norm on
`C(unitInterval × unitInterval, ℝ)`. -/
theorem abs_radialAsymmetry_sub_le (C₁ C₂ : Copula) :
    |C₁.radialAsymmetry - C₂.radialAsymmetry| ≤
      2 * dist C₁.toContinuousMap C₂.toContinuousMap := by
  have hdir (A B : Copula) :
      A.radialAsymmetry - B.radialAsymmetry ≤
        2 * dist A.toContinuousMap B.toContinuousMap := by
    rw [radialAsymmetry_eq_dist_toContinuousMap, radialAsymmetry_eq_dist_toContinuousMap]
    have h1 := dist_triangle A.toContinuousMap B.toContinuousMap A.survival.toContinuousMap
    have h2 :=
      dist_triangle B.toContinuousMap B.survival.toContinuousMap A.survival.toContinuousMap
    rw [dist_comm B.survival.toContinuousMap, dist_toContinuousMap_survival] at h2
    linarith
  exact abs_sub_le_iff.mpr
    ⟨hdir C₁ C₂, dist_comm C₂.toContinuousMap C₁.toContinuousMap ▸ hdir C₂ C₁⟩

/-- Non-exchangeability of any bivariate copula is nonnegative. -/
theorem nonExchangeability_nonneg (C : Copula) : 0 ≤ C.nonExchangeability :=
  (abs_nonneg _).trans (C.abs_sub_swap_le_nonExchangeability 0 0)

/-- A bivariate copula has zero non-exchangeability if and only if it is exchangeable. -/
@[simp] theorem nonExchangeability_eq_zero_iff {C : Copula} :
    C.nonExchangeability = 0 ↔ C.IsExchangeable := by
  refine ⟨fun h ↦ isExchangeable_iff_forall.mpr fun u v ↦ ?_, fun h ↦ ?_⟩
  · have hle : |C u v - C v u| ≤ 0 := h ▸ C.abs_sub_swap_le_nonExchangeability u v
    linarith [le_abs_self (C u v - C v u), neg_le_abs (C u v - C v u)]
  · refine le_antisymm (nonExchangeability_le_iff.mpr fun u v ↦ ?_) C.nonExchangeability_nonneg
    rw [isExchangeable_iff_forall.mp h u v, sub_self, abs_zero]

/-- Radial asymmetry of any bivariate copula is nonnegative. -/
theorem radialAsymmetry_nonneg (C : Copula) : 0 ≤ C.radialAsymmetry :=
  (abs_nonneg _).trans (C.abs_sub_survival_le_radialAsymmetry 0 0)

/-- A bivariate copula has zero radial asymmetry if and only if it is radially symmetric. -/
@[simp] theorem radialAsymmetry_eq_zero_iff {C : Copula} :
    C.radialAsymmetry = 0 ↔ C.IsRadiallySymmetric := by
  refine ⟨fun h ↦ isRadiallySymmetric_iff_forall.mpr fun u v ↦ ?_, fun h ↦ ?_⟩
  · have hle : |C u v - C.survival u v| ≤ 0 := h ▸ C.abs_sub_survival_le_radialAsymmetry u v
    linarith [le_abs_self (C u v - C.survival u v), neg_le_abs (C u v - C.survival u v)]
  · refine le_antisymm (radialAsymmetry_le_iff.mpr fun u v ↦ ?_) C.radialAsymmetry_nonneg
    rw [isRadiallySymmetric_iff_forall.mp h u v, sub_self, abs_zero]

private lemma abs_sub_survival_reflectFst (C : Copula) (u v : unitInterval) :
    |C.reflectFst u v - C.reflectFst.survival u v| =
      |C (unitInterval.symm u) v - C.survival (unitInterval.symm u) v| := by
  rw [survival_reflectFst]
  simp only [reflectFst_apply, reflectSnd_apply, survival_apply, unitInterval.coe_symm_eq,
    unitInterval.symm_symm]
  rw [← abs_neg]; congr 1; ring

private lemma abs_sub_survival_reflectSnd (C : Copula) (u v : unitInterval) :
    |C.reflectSnd u v - C.reflectSnd.survival u v| =
      |C u (unitInterval.symm v) - C.survival u (unitInterval.symm v)| := by
  rw [survival_reflectSnd]
  simp only [reflectSnd_apply, reflectFst_apply, survival_apply, unitInterval.coe_symm_eq,
    unitInterval.symm_symm]
  rw [← abs_neg]; congr 1; ring

/-- Coordinate transposition preserves `Copula.nonExchangeability`. -/
@[simp] theorem nonExchangeability_swap (C : Copula) :
    C.swap.nonExchangeability = C.nonExchangeability := by
  refine le_antisymm (nonExchangeability_le_iff.mpr fun u v ↦ ?_)
    (nonExchangeability_le_iff.mpr fun u v ↦ ?_)
  · simpa only [swap_apply, abs_sub_comm] using C.abs_sub_swap_le_nonExchangeability u v
  · simpa only [swap_apply, abs_sub_comm] using C.swap.abs_sub_swap_le_nonExchangeability u v

/-- Survival duality preserves `Copula.nonExchangeability`. -/
@[simp] theorem nonExchangeability_survival (C : Copula) :
    C.survival.nonExchangeability = C.nonExchangeability := by
  have hpt : ∀ D : Copula, ∀ u v : unitInterval, |D.survival u v - D.survival v u| =
      |D (unitInterval.symm u) (unitInterval.symm v) -
        D (unitInterval.symm v) (unitInterval.symm u)| := fun D u v ↦ by
    simp only [survival_apply]; congr 1; ring
  refine le_antisymm (nonExchangeability_le_iff.mpr fun u v ↦ ?_)
    (nonExchangeability_le_iff.mpr fun u v ↦ ?_)
  · rw [hpt]; exact C.abs_sub_swap_le_nonExchangeability _ _
  · have h := C.survival.abs_sub_swap_le_nonExchangeability
      (unitInterval.symm u) (unitInterval.symm v)
    rwa [hpt, unitInterval.symm_symm, unitInterval.symm_symm] at h

/-- Under horizontal reflection, `C.reflectFst.nonExchangeability` equals the uniform
anti-diagonal asymmetry `sup_{u, v} |C(u, v) - Ĉ(v, u)|`. -/
theorem nonExchangeability_reflectFst (C : Copula) :
    C.reflectFst.nonExchangeability =
      sSup (Set.range fun p : unitInterval × unitInterval ↦ |C p.1 p.2 - C.survival p.2 p.1|) := by
  have hcont : Continuous (fun p : unitInterval × unitInterval ↦
      |C p.1 p.2 - C.survival p.2 p.1|) :=
    (C.continuous_uncurry.sub (C.survival.continuous_uncurry.comp continuous_swap)).abs
  have hpt : ∀ u v : unitInterval, |C.reflectFst u v - C.reflectFst v u| =
      |C (unitInterval.symm v) u - C.survival u (unitInterval.symm v)| := fun u v ↦ by
    simp only [reflectFst_apply, survival_apply, unitInterval.coe_symm_eq, unitInterval.symm_symm]
    congr 1; ring
  refine le_antisymm (nonExchangeability_le_iff.mpr fun u v ↦ ?_) ?_
  · rw [hpt]; exact (isGreatest_sSup_range hcont).2 ⟨(unitInterval.symm v, u), rfl⟩
  · obtain ⟨⟨u, v⟩, huv⟩ := (isGreatest_sSup_range hcont).1
    have h := C.reflectFst.abs_sub_swap_le_nonExchangeability v (unitInterval.symm u)
    simpa only [← huv, hpt, unitInterval.symm_symm] using h

/-- Vertical and horizontal reflections have identical non-exchangeability. -/
theorem nonExchangeability_reflectSnd (C : Copula) :
    C.reflectSnd.nonExchangeability = C.reflectFst.nonExchangeability := by
  rw [← survival_reflectFst, nonExchangeability_survival]

/-- Every element `g : DihedralGroup 4` commuting with `.sr 0` (`g ∈ {r 0, r 2, sr 0, sr 2}`)
preserves `Copula.nonExchangeability`. -/
theorem nonExchangeability_smul_dihedral {g : DihedralGroup 4} (hg : Commute g (.sr 0))
    (C : Copula) : (g • C).nonExchangeability = C.nonExchangeability := by
  have heq : g * .sr 0 = .sr 0 * g := hg.eq
  rcases g with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · simp
  · exact absurd heq (by decide)
  · simp
  · exact absurd heq (by decide)
  · simp
  · exact absurd heq (by decide)
  · simp
  · exact absurd heq (by decide)

/-- Every element `g : DihedralGroup 4` not commuting with `.sr 0` (`g ∈ {r 1, r 3, sr 1, sr 3}`)
maps `Copula.nonExchangeability` to the anti-diagonal asymmetry `sup_{u, v} |C(u, v) - Ĉ(v, u)|`. -/
theorem nonExchangeability_smul_dihedral_of_not_commute {g : DihedralGroup 4}
    (hg : ¬ Commute g (.sr 0)) (C : Copula) :
    (g • C).nonExchangeability =
      sSup (Set.range fun p : unitInterval × unitInterval ↦ |C p.1 p.2 - C.survival p.2 p.1|) := by
  rw [← nonExchangeability_reflectFst]
  have hne : g * .sr 0 ≠ .sr 0 * g := fun h ↦ hg h
  rcases g with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · exact absurd (by decide) hne
  · rw [smul_r_one, ← swap_reflectFst, nonExchangeability_swap]
  · exact absurd (by decide) hne
  · rw [smul_r_three, ← swap_reflectSnd, nonExchangeability_swap, nonExchangeability_reflectSnd]
  · exact absurd (by decide) hne
  · rw [smul_sr_one]
  · exact absurd (by decide) hne
  · rw [smul_sr_three, nonExchangeability_reflectSnd]

/-- Coordinate transposition preserves `Copula.radialAsymmetry`. -/
@[simp] theorem radialAsymmetry_swap (C : Copula) :
    C.swap.radialAsymmetry = C.radialAsymmetry := by
  have hpt : ∀ D : Copula, ∀ u v : unitInterval,
      |D.swap u v - D.swap.survival u v| = |D v u - D.survival v u| := fun D u v ↦ by
    rw [← swap_survival, swap_apply, swap_apply]
  refine le_antisymm (radialAsymmetry_le_iff.mpr fun u v ↦ ?_)
    (radialAsymmetry_le_iff.mpr fun u v ↦ ?_)
  · rw [hpt]; exact C.abs_sub_survival_le_radialAsymmetry v u
  · simpa only [hpt] using C.swap.abs_sub_survival_le_radialAsymmetry v u

/-- Survival duality preserves `Copula.radialAsymmetry`. -/
@[simp] theorem radialAsymmetry_survival (C : Copula) :
    C.survival.radialAsymmetry = C.radialAsymmetry := by
  refine le_antisymm (radialAsymmetry_le_iff.mpr fun u v ↦ ?_)
    (radialAsymmetry_le_iff.mpr fun u v ↦ ?_)
  · simpa only [survival_survival, abs_sub_comm] using C.abs_sub_survival_le_radialAsymmetry u v
  · simpa only [survival_survival, abs_sub_comm] using
      C.survival.abs_sub_survival_le_radialAsymmetry u v

/-- Horizontal reflection preserves `Copula.radialAsymmetry`. -/
@[simp] theorem radialAsymmetry_reflectFst (C : Copula) :
    C.reflectFst.radialAsymmetry = C.radialAsymmetry := by
  refine le_antisymm (radialAsymmetry_le_iff.mpr fun u v ↦ ?_)
    (radialAsymmetry_le_iff.mpr fun u v ↦ ?_)
  · rw [abs_sub_survival_reflectFst]; exact C.abs_sub_survival_le_radialAsymmetry _ _
  · have h := C.reflectFst.abs_sub_survival_le_radialAsymmetry (unitInterval.symm u) v
    rwa [abs_sub_survival_reflectFst, unitInterval.symm_symm] at h

/-- Vertical reflection preserves `Copula.radialAsymmetry`. -/
@[simp] theorem radialAsymmetry_reflectSnd (C : Copula) :
    C.reflectSnd.radialAsymmetry = C.radialAsymmetry := by
  rw [← survival_reflectFst, radialAsymmetry_survival, radialAsymmetry_reflectFst]

/-- Radial asymmetry `μ_R` is invariant under the entire `DihedralGroup 4` action on `Copula`. -/
@[simp] theorem radialAsymmetry_smul_dihedral (g : DihedralGroup 4) (C : Copula) :
    (g • C).radialAsymmetry = C.radialAsymmetry := by
  rcases g with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> simp

private lemma nonExchangeability_mix_indep (t : unitInterval) (C : Copula) :
    (Copula.mix t Copula.indep C).nonExchangeability = (t : ℝ) * C.nonExchangeability := by
  have hpt (u v : unitInterval) :
      |Copula.mix t Copula.indep C u v - Copula.mix t Copula.indep C v u| =
        (t : ℝ) * |C u v - C v u| := by
    simp only [mix_apply, indep_apply]
    rw [show (1 - (t : ℝ)) * ((u : ℝ) * v) + (t : ℝ) * C u v -
        ((1 - (t : ℝ)) * ((v : ℝ) * u) + (t : ℝ) * C v u) = (t : ℝ) * (C u v - C v u) by ring,
      abs_mul, abs_of_nonneg (unitInterval.nonneg t)]
  refine le_antisymm (nonExchangeability_le_iff.mpr fun u v ↦ ?_) ?_
  · rw [hpt]
    exact mul_le_mul_of_nonneg_left (C.abs_sub_swap_le_nonExchangeability u v)
      (unitInterval.nonneg t)
  · obtain ⟨u, v, huv⟩ := C.exists_abs_sub_swap_eq_nonExchangeability
    rw [← huv, ← hpt]
    exact (Copula.mix t Copula.indep C).abs_sub_swap_le_nonExchangeability u v

private lemma radialAsymmetry_mix_indep (t : unitInterval) (C : Copula) :
    (Copula.mix t Copula.indep C).radialAsymmetry = (t : ℝ) * C.radialAsymmetry := by
  have hpt (u v : unitInterval) :
      |Copula.mix t Copula.indep C u v - (Copula.mix t Copula.indep C).survival u v| =
        (t : ℝ) * |C u v - C.survival u v| := by
    simp only [survival_apply, mix_apply, indep_apply, unitInterval.coe_symm_eq]
    rw [show (1 - (t : ℝ)) * ((u : ℝ) * v) + (t : ℝ) * C u v -
        ((u : ℝ) + v - 1 + ((1 - (t : ℝ)) * ((1 - u) * (1 - v)) +
          (t : ℝ) * C (unitInterval.symm u) (unitInterval.symm v))) =
        (t : ℝ) * (C u v - ((u : ℝ) + v - 1 + C (unitInterval.symm u) (unitInterval.symm v)))
        by ring, abs_mul, abs_of_nonneg (unitInterval.nonneg t)]
  refine le_antisymm (radialAsymmetry_le_iff.mpr fun u v ↦ ?_) ?_
  · rw [hpt]
    exact mul_le_mul_of_nonneg_left (C.abs_sub_survival_le_radialAsymmetry u v)
      (unitInterval.nonneg t)
  · obtain ⟨u, v, huv⟩ := C.exists_abs_sub_survival_eq_radialAsymmetry
    rw [← huv, ← hpt]
    exact (Copula.mix t Copula.indep C).abs_sub_survival_le_radialAsymmetry u v

end Copula

/-! ### 2. Maximal Asymmetry Functions `d_T, d_R` and Sharp `[0, 1 / 3]` Ranges -/

/-- The **maximal non-exchangeability function**
`d_T(u, v) = sup_{C : Copula} |C(u, v) - C(v, u)|` on `unitInterval × unitInterval`. -/
def maxNonExchangeabilityFun (u v : unitInterval) : ℝ :=
  sSup (Set.range fun C : Copula ↦ |C u v - C v u|)

/-- The **maximal radial asymmetry function**
`d_R(u, v) = sup_{C : Copula} |C(u, v) - Ĉ(u, v)|` on `unitInterval × unitInterval`. -/
def maxRadialAsymmetryFun (u v : unitInterval) : ℝ :=
  sSup (Set.range fun C : Copula ↦ |C u v - C.survival u v|)

/-- Definitional unfolding of `ProbabilityTheory.maxNonExchangeabilityFun`. -/
theorem maxNonExchangeabilityFun_def (u v : unitInterval) :
    maxNonExchangeabilityFun u v = sSup (Set.range fun C : Copula ↦ |C u v - C v u|) := (rfl)

/-- Definitional unfolding of `ProbabilityTheory.maxRadialAsymmetryFun`. -/
theorem maxRadialAsymmetryFun_def (u v : unitInterval) :
    maxRadialAsymmetryFun u v = sSup (Set.range fun C : Copula ↦ |C u v - C.survival u v|) := (rfl)

private lemma abs_copula_sub_le_frechetWidth (C D : Copula) (u v : unitInterval) :
    |C u v - D u v| ≤ min (min (u : ℝ) v) (min (1 - (u : ℝ)) (1 - v)) := by
  have hCu := C.le_left u v; have hCv := C.le_right u v
  have hC0 := C.nonneg u v; have hCW : (u : ℝ) + v - 1 ≤ C u v :=
    (le_max_left _ _).trans (C.frechetLower_le u v)
  have hDu := D.le_left u v; have hDv := D.le_right u v
  have hD0 := D.nonneg u v; have hDW : (u : ℝ) + v - 1 ≤ D u v :=
    (le_max_left _ _).trans (D.frechetLower_le u v)
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> rw [abs_le] <;> constructor <;> linarith

private lemma abs_sub_swap_le_closed (C : Copula) (u v : unitInterval) :
    |C u v - C v u| ≤ min (min (min (u : ℝ) v) (min (1 - (u : ℝ)) (1 - v))) |(u : ℝ) - v| := by
  refine le_min (by simpa only [Copula.swap_apply] using
    abs_copula_sub_le_frechetWidth C C.swap u v) ?_
  have hdir : ∀ a b : unitInterval, C a b - C b a ≤ |(a : ℝ) - b| := fun a b ↦ by
    rcases le_total a b with hab | hab
    · have h1 := C.abs_sub_right a a b
      rw [abs_of_nonneg (sub_nonneg.mpr (C.mono_right a hab)),
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab))] at h1
      have habs : |(a : ℝ) - b| = (b : ℝ) - a := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab))]
      linarith [C.mono_left hab a]
    · have habs : |(a : ℝ) - b| = (a : ℝ) - b :=
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab))
      linarith [C.sub_le_left hab b, C.mono_right b hab]
  exact abs_sub_le_iff.mpr ⟨hdir u v, abs_sub_comm (v : ℝ) u ▸ hdir v u⟩

private lemma exists_attain_nonExch_of_le_of_add_le_one {u v : unitInterval} (huv : u ≤ v)
    (hsum : (u : ℝ) + v ≤ 1) :
    ∃ C : Copula, C u v - C v u = min (u : ℝ) ((v : ℝ) - u) := by
  refine ⟨(Copula.ordinalMW u).reflectFst, ?_⟩
  have huv' : (u : ℝ) ≤ v := huv
  have hu0 := unitInterval.nonneg u
  have h1 : (Copula.ordinalMW u).reflectFst u v = (v : ℝ) - max (u : ℝ) ((v : ℝ) - u) := by
    rw [Copula.reflectFst_apply, Copula.ordinalMW_apply, unitInterval.coe_symm_eq,
      min_eq_right (by linarith : (v : ℝ) ≤ 1 - u),
      show 1 - (u : ℝ) + v - 1 = v - u by ring,
      min_eq_right (max_le huv' (by linarith))]
  have h2 : (Copula.ordinalMW u).reflectFst v u = 0 := by
    rw [Copula.reflectFst_apply, Copula.ordinalMW_apply, unitInterval.coe_symm_eq,
      min_eq_right (by linarith : (u : ℝ) ≤ 1 - v),
      max_eq_left (by linarith : 1 - (v : ℝ) + u - 1 ≤ u), min_self, sub_self]
  rw [h1, h2, sub_zero]
  rcases le_total (u : ℝ) ((v : ℝ) - u) with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]

private lemma exists_attain_nonExch_of_le {u v : unitInterval} (huv : u ≤ v) :
    ∃ C : Copula, C u v - C v u = min (u : ℝ) (min (1 - (v : ℝ)) ((v : ℝ) - u)) := by
  rcases le_total ((u : ℝ) + v) 1 with hsum | hsum
  · obtain ⟨C, hC⟩ := exists_attain_nonExch_of_le_of_add_le_one huv hsum
    exact ⟨C, by rw [← min_assoc, min_eq_left (by linarith : (u : ℝ) ≤ 1 - v), hC]⟩
  · have hsum' : ((unitInterval.symm v : unitInterval) : ℝ) + unitInterval.symm u ≤ 1 := by
      simp only [unitInterval.coe_symm_eq]; linarith
    obtain ⟨D, hD⟩ := exists_attain_nonExch_of_le_of_add_le_one
      (unitInterval.symm_le_symm.mpr huv) hsum'
    refine ⟨D.survival.swap, ?_⟩
    simp only [unitInterval.coe_symm_eq] at hD
    rw [show 1 - (u : ℝ) - (1 - v) = v - u by ring] at hD
    rw [← min_assoc, min_eq_right (by linarith : 1 - (v : ℝ) ≤ u)]
    simp only [Copula.swap_apply, Copula.survival_apply]
    linarith

private lemma exists_attain_nonExch (u v : unitInterval) :
    ∃ C : Copula, |C u v - C v u| =
      min (min (min (u : ℝ) v) (min (1 - (u : ℝ)) (1 - v))) |(u : ℝ) - v| := by
  rcases le_total u v with huv | hvu
  · obtain ⟨C, hC⟩ := exists_attain_nonExch_of_le huv
    have huv' : (u : ℝ) ≤ v := huv
    have habs : |(u : ℝ) - v| = (v : ℝ) - u := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv')]
    have hrhs : min (min (min (u : ℝ) v) (min (1 - (u : ℝ)) (1 - v))) |(u : ℝ) - v| =
        min (u : ℝ) (min (1 - (v : ℝ)) ((v : ℝ) - u)) := by
      rw [min_eq_left huv', min_eq_right (show 1 - (v : ℝ) ≤ 1 - u by linarith), habs, min_assoc]
    exact ⟨C, by rw [hrhs, hC, abs_of_nonneg (le_min (unitInterval.nonneg u)
      (le_min (unitInterval.one_sub_nonneg v) (sub_nonneg.mpr huv')))]⟩
  · obtain ⟨C, hC⟩ := exists_attain_nonExch_of_le hvu
    have hvu' : (v : ℝ) ≤ u := hvu
    have habs : |(u : ℝ) - v| = (u : ℝ) - v := abs_of_nonneg (sub_nonneg.mpr hvu')
    have hrhs : min (min (min (u : ℝ) v) (min (1 - (u : ℝ)) (1 - v))) |(u : ℝ) - v| =
        min (v : ℝ) (min (1 - (u : ℝ)) ((u : ℝ) - v)) := by
      rw [min_eq_right hvu', min_eq_left (show 1 - (u : ℝ) ≤ 1 - v by linarith), habs, min_assoc]
    exact ⟨C, by rw [abs_sub_comm, hrhs, hC, abs_of_nonneg (le_min (unitInterval.nonneg v)
      (le_min (unitInterval.one_sub_nonneg u) (sub_nonneg.mpr hvu')))]⟩

/-- **Klement–Mesiar / Nelsen closed-form formula for maximal non-exchangeability**:
`d_T(u, v) = min(u, v, 1 - u, 1 - v, |u - v|)`. -/
theorem maxNonExchangeabilityFun_eq (u v : unitInterval) :
    maxNonExchangeabilityFun u v =
      min (min (min (u : ℝ) v) (min (1 - (u : ℝ)) (1 - v))) |(u : ℝ) - v| := by
  obtain ⟨C₀, hC₀⟩ := exists_attain_nonExch u v
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨|Copula.indep u v - Copula.indep v u|, ⟨Copula.indep, rfl⟩⟩ ?_
    rintro _ ⟨C, rfl⟩; exact abs_sub_swap_le_closed C u v
  · rw [← hC₀]
    exact le_csSup ⟨1, by rintro _ ⟨C, rfl⟩; exact
      (abs_sub_swap_le_closed C u v).trans ((min_le_left _ _).trans
        ((min_le_left _ _).trans ((min_le_left _ _).trans (unitInterval.le_one u))))⟩ ⟨C₀, rfl⟩

/-- Attainment of `maxNonExchangeabilityFun u v` over `Copula`. -/
theorem isGreatest_maxNonExchangeabilityFun (u v : unitInterval) :
    IsGreatest (Set.range fun C : Copula ↦ |C u v - C v u|) (maxNonExchangeabilityFun u v) := by
  rw [maxNonExchangeabilityFun_eq]
  obtain ⟨C₀, hC₀⟩ := exists_attain_nonExch u v
  exact ⟨⟨C₀, hC₀⟩, by rintro _ ⟨C, rfl⟩; exact abs_sub_swap_le_closed C u v⟩

/-- Pointwise bound `|C(u, v) - C(v, u)| ≤ maxNonExchangeabilityFun u v`. -/
theorem abs_sub_swap_le_maxNonExchangeabilityFun (C : Copula) (u v : unitInterval) :
    |C u v - C v u| ≤ maxNonExchangeabilityFun u v :=
  (isGreatest_maxNonExchangeabilityFun u v).2 ⟨C, rfl⟩

/-- Nonnegativity of `maxNonExchangeabilityFun` on `unitInterval × unitInterval`. -/
theorem maxNonExchangeabilityFun_nonneg (u v : unitInterval) : 0 ≤ maxNonExchangeabilityFun u v :=
  (abs_nonneg _).trans (abs_sub_swap_le_maxNonExchangeabilityFun Copula.indep u v)

/-- Evaluation `d_T(1 / 3, 2 / 3) = 1 / 3` at an extremal point of `maxNonExchangeabilityFun`. -/
theorem maxNonExchangeabilityFun_one_third_two_thirds :
    maxNonExchangeabilityFun ⟨1 / 3, by norm_num, by norm_num⟩
      ⟨2 / 3, by norm_num, by norm_num⟩ = 1 / 3 := by
  rw [maxNonExchangeabilityFun_eq]; norm_num

private def radialClosedFun (u v : unitInterval) : ℝ :=
  min (min (min (u : ℝ) v) (min (1 - (u : ℝ)) (1 - v))) (max |(u : ℝ) - v| |(u : ℝ) + v - 1|)

private lemma radialClosedFun_symm_right (u v : unitInterval) :
    radialClosedFun u (unitInterval.symm v) = radialClosedFun u v := by
  simp only [radialClosedFun, unitInterval.coe_symm_eq]
  have h1 : 1 - (1 - (v : ℝ)) = v := by ring
  have h2 : |(u : ℝ) - (1 - v)| = |(u : ℝ) + v - 1| := by congr 1; ring
  have h3 : |(u : ℝ) + (1 - v) - 1| = |(u : ℝ) - v| := by congr 1; ring
  have hw : min (min (u : ℝ) (1 - v)) (min (1 - (u : ℝ)) v) =
      min (min (u : ℝ) v) (min (1 - (u : ℝ)) (1 - v)) := by
    rw [min_comm (1 - (u : ℝ)) v, min_min_min_comm, min_comm (1 - (v : ℝ)) (1 - u)]
  rw [h1, h2, h3, max_comm, hw]

private lemma radialClosedFun_symm_left (u v : unitInterval) :
    radialClosedFun (unitInterval.symm u) v = radialClosedFun u v := by
  simp only [radialClosedFun, unitInterval.coe_symm_eq]
  have h1 : 1 - (1 - (u : ℝ)) = u := by ring
  have h2 : |1 - (u : ℝ) - v| = |(u : ℝ) + v - 1| := by rw [← abs_neg]; congr 1; ring
  have h3 : |1 - (u : ℝ) + v - 1| = |(u : ℝ) - v| := by rw [← abs_neg]; congr 1; ring
  have hw : min (min (1 - (u : ℝ)) v) (min (u : ℝ) (1 - v)) =
      min (min (u : ℝ) v) (min (1 - (u : ℝ)) (1 - v)) := by
    rw [min_comm (min (1 - (u : ℝ)) v) (min (u : ℝ) (1 - v)), min_comm (1 - (u : ℝ)) v,
      min_min_min_comm, min_comm (1 - (v : ℝ)) (1 - u)]
  rw [h1, h2, h3, max_comm, hw]

private lemma radialClosedFun_eq_of_le_half {u v : unitInterval}
    (hu : (u : ℝ) ≤ 1 / 2) (hv : (v : ℝ) ≤ 1 / 2) :
    radialClosedFun u v = min (min (u : ℝ) v) (1 - (u : ℝ) - v) := by
  simp only [radialClosedFun]
  have hw : min (min (u : ℝ) v) (min (1 - (u : ℝ)) (1 - v)) = min (u : ℝ) v :=
    min_eq_left (min_le_min (by linarith) (by linarith))
  have hsum : |(u : ℝ) + v - 1| = 1 - (u : ℝ) - v := by
    rw [← abs_neg, show -((u : ℝ) + v - 1) = 1 - u - v by ring, abs_of_nonneg (by linarith)]
  rw [hw, hsum, max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]

private lemma abs_sub_survival_le_of_le_half (C : Copula) {u v : unitInterval}
    (hu : (u : ℝ) ≤ 1 / 2) (hv : (v : ℝ) ≤ 1 / 2) :
    |C u v - C.survival u v| ≤ radialClosedFun u v := by
  rw [radialClosedFun_eq_of_le_half hu hv]
  refine le_min ((abs_copula_sub_le_frechetWidth C C.survival u v).trans (min_le_left _ _)) ?_
  have hu' : u ≤ unitInterval.symm u :=
    Subtype.coe_le_coe.mp (by simp only [unitInterval.coe_symm_eq]; linarith)
  have hv' : v ≤ unitInterval.symm v :=
    Subtype.coe_le_coe.mp (by simp only [unitInterval.coe_symm_eq]; linarith)
  have hmono : C u v ≤ C (unitInterval.symm u) (unitInterval.symm v) := C.mono hu' hv'
  have hlip := C.abs_sub_le u (unitInterval.symm u) v (unitInterval.symm v)
  rw [abs_of_nonneg (sub_nonneg.mpr hmono)] at hlip
  simp only [unitInterval.coe_symm_eq] at hlip
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hlip
  rw [Copula.survival_apply, abs_le]
  constructor <;> linarith

private lemma le_half_or_symm_le_half (a : unitInterval) :
    (a : ℝ) ≤ 1 / 2 ∨ ((unitInterval.symm a : unitInterval) : ℝ) ≤ 1 / 2 := by
  rcases le_total (a : ℝ) (1 / 2) with h | h
  · exact Or.inl h
  · exact Or.inr (by simp only [unitInterval.coe_symm_eq]; linarith)

private lemma abs_sub_survival_le_closed (C : Copula) (u v : unitInterval) :
    |C u v - C.survival u v| ≤ radialClosedFun u v := by
  rcases le_half_or_symm_le_half u with hu | hu <;> rcases le_half_or_symm_le_half v with hv | hv
  · exact abs_sub_survival_le_of_le_half C hu hv
  · have h := abs_sub_survival_le_of_le_half C.reflectSnd hu hv
    rwa [Copula.abs_sub_survival_reflectSnd, unitInterval.symm_symm, radialClosedFun_symm_right]
      at h
  · have h := abs_sub_survival_le_of_le_half C.reflectFst hu hv
    rwa [Copula.abs_sub_survival_reflectFst, unitInterval.symm_symm, radialClosedFun_symm_left]
      at h
  · have h := abs_sub_survival_le_of_le_half C.reflectFst.reflectSnd hu hv
    rwa [Copula.abs_sub_survival_reflectSnd, Copula.abs_sub_survival_reflectFst,
      unitInterval.symm_symm, unitInterval.symm_symm, radialClosedFun_symm_right,
      radialClosedFun_symm_left] at h

private lemma exists_attain_radial_of_le_half {u v : unitInterval}
    (hu : (u : ℝ) ≤ 1 / 2) (hv : (v : ℝ) ≤ 1 / 2) :
    ∃ C : Copula, |C u v - C.survival u v| = radialClosedFun u v := by
  let δval : ℝ := min (min (u : ℝ) v) (1 - (u : ℝ) - v)
  have hδ0 : 0 ≤ δval := le_min (le_min (unitInterval.nonneg u) (unitInterval.nonneg v))
    (by linarith)
  have hδ1 : δval ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (unitInterval.le_one u))
  let δ : unitInterval := ⟨δval, hδ0, hδ1⟩
  refine ⟨Copula.ordinalMW δ, ?_⟩
  rw [radialClosedFun_eq_of_le_half hu hv]
  have hδ_le_uv : (δ : ℝ) ≤ min (u : ℝ) v := min_le_left _ _
  have hδ_le_1uv : (δ : ℝ) ≤ 1 - (u : ℝ) - v := min_le_right _ _
  have hCuv : Copula.ordinalMW δ u v = δval := by
    rw [Copula.ordinalMW_apply, max_eq_left (by change (u : ℝ) + v - 1 ≤ δval; linarith),
      min_eq_right hδ_le_uv]
  have hCsym : Copula.ordinalMW δ (unitInterval.symm u) (unitInterval.symm v) =
      1 - (u : ℝ) - v := by
    rw [Copula.ordinalMW_apply]
    simp only [unitInterval.coe_symm_eq]
    have hsum : (1 - (u : ℝ)) + (1 - v) - 1 = 1 - u - v := by ring
    rw [hsum, max_eq_right hδ_le_1uv]
    exact min_eq_right (le_min (by linarith [unitInterval.nonneg v])
      (by linarith [unitInterval.nonneg u]))
  have hsurv : (Copula.ordinalMW δ).survival u v = 0 := by
    rw [Copula.survival_apply, hCsym]; ring
  rw [hCuv, hsurv, sub_zero, abs_of_nonneg hδ0]

private lemma exists_attain_radial (u v : unitInterval) :
    ∃ C : Copula, |C u v - C.survival u v| = radialClosedFun u v := by
  rcases le_half_or_symm_le_half u with hu | hu <;> rcases le_half_or_symm_le_half v with hv | hv
  · exact exists_attain_radial_of_le_half hu hv
  · obtain ⟨D, hD⟩ := exists_attain_radial_of_le_half hu hv
    exact ⟨D.reflectSnd,
      by rw [Copula.abs_sub_survival_reflectSnd, hD, radialClosedFun_symm_right]⟩
  · obtain ⟨D, hD⟩ := exists_attain_radial_of_le_half hu hv
    exact ⟨D.reflectFst,
      by rw [Copula.abs_sub_survival_reflectFst, hD, radialClosedFun_symm_left]⟩
  · obtain ⟨D, hD⟩ := exists_attain_radial_of_le_half hu hv
    refine ⟨D.reflectFst.reflectSnd, ?_⟩
    rw [Copula.abs_sub_survival_reflectSnd, Copula.abs_sub_survival_reflectFst, hD,
      radialClosedFun_symm_left, radialClosedFun_symm_right]

/-- **Nelsen closed-form formula for maximal radial asymmetry**:
`d_R(u, v) = min(u, v, 1 - u, 1 - v, max(|u - v|, |u + v - 1|))`. -/
theorem maxRadialAsymmetryFun_eq (u v : unitInterval) :
    maxRadialAsymmetryFun u v =
      min (min (min (u : ℝ) v) (min (1 - (u : ℝ)) (1 - v)))
        (max |(u : ℝ) - v| |(u : ℝ) + v - 1|) := by
  obtain ⟨C₀, hC₀⟩ := exists_attain_radial u v
  change maxRadialAsymmetryFun u v = radialClosedFun u v
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨|Copula.indep u v - Copula.indep.survival u v|, ⟨Copula.indep, rfl⟩⟩ ?_
    rintro _ ⟨C, rfl⟩; exact abs_sub_survival_le_closed C u v
  · rw [← hC₀]
    exact le_csSup ⟨1, by rintro _ ⟨C, rfl⟩; exact
      (abs_sub_survival_le_closed C u v).trans ((min_le_left _ _).trans
        ((min_le_left _ _).trans ((min_le_left _ _).trans (unitInterval.le_one u))))⟩ ⟨C₀, rfl⟩

/-- Attainment of `maxRadialAsymmetryFun u v` over `Copula`. -/
theorem isGreatest_maxRadialAsymmetryFun (u v : unitInterval) :
    IsGreatest (Set.range fun C : Copula ↦ |C u v - C.survival u v|)
      (maxRadialAsymmetryFun u v) := by
  rw [maxRadialAsymmetryFun_eq]
  obtain ⟨C₀, hC₀⟩ := exists_attain_radial u v
  exact ⟨⟨C₀, hC₀⟩, by rintro _ ⟨C, rfl⟩; exact abs_sub_survival_le_closed C u v⟩

/-- Pointwise bound `|C(u, v) - Ĉ(u, v)| ≤ maxRadialAsymmetryFun u v`. -/
theorem abs_sub_survival_le_maxRadialAsymmetryFun (C : Copula) (u v : unitInterval) :
    |C u v - C.survival u v| ≤ maxRadialAsymmetryFun u v :=
  (isGreatest_maxRadialAsymmetryFun u v).2 ⟨C, rfl⟩

/-- Nonnegativity of `maxRadialAsymmetryFun` on `unitInterval × unitInterval`. -/
theorem maxRadialAsymmetryFun_nonneg (u v : unitInterval) : 0 ≤ maxRadialAsymmetryFun u v :=
  (abs_nonneg _).trans (abs_sub_survival_le_maxRadialAsymmetryFun Copula.indep u v)

/-- Evaluation `d_R(1 / 3, 1 / 3) = 1 / 3` at an extremal point of `maxRadialAsymmetryFun`. -/
theorem maxRadialAsymmetryFun_one_third_self :
    maxRadialAsymmetryFun ⟨1 / 3, by norm_num, by norm_num⟩
      ⟨1 / 3, by norm_num, by norm_num⟩ = 1 / 3 := by
  rw [maxRadialAsymmetryFun_eq]; norm_num

/-- Pointwise comparison `d_T(u, v) ≤ d_R(u, v)` on `unitInterval × unitInterval`. -/
theorem maxNonExchangeabilityFun_le_maxRadialAsymmetryFun (u v : unitInterval) :
    maxNonExchangeabilityFun u v ≤ maxRadialAsymmetryFun u v := by
  rw [maxNonExchangeabilityFun_eq, maxRadialAsymmetryFun_eq]
  exact min_le_min_left _ (le_max_left _ _)

/-- Sharp global upper bound `d_R(u, v) ≤ 1 / 3` for the maximal radial asymmetry function. -/
theorem maxRadialAsymmetryFun_le_one_third (u v : unitInterval) :
    maxRadialAsymmetryFun u v ≤ 1 / 3 := by
  rw [maxRadialAsymmetryFun_eq]
  change radialClosedFun u v ≤ 1 / 3
  have hle : ∀ a b : unitInterval, (a : ℝ) ≤ 1 / 2 → (b : ℝ) ≤ 1 / 2 →
      radialClosedFun a b ≤ 1 / 3 := fun a b ha hb ↦ by
    rw [radialClosedFun_eq_of_le_half ha hb]
    linarith [(min_le_left (min (a : ℝ) b) (1 - (a : ℝ) - b)).trans (min_le_left _ _),
      (min_le_left (min (a : ℝ) b) (1 - (a : ℝ) - b)).trans (min_le_right _ _),
      min_le_right (min (a : ℝ) b) (1 - (a : ℝ) - b)]
  rcases le_half_or_symm_le_half u with hu | hu <;> rcases le_half_or_symm_le_half v with hv | hv
  · exact hle u v hu hv
  · rw [← radialClosedFun_symm_right]; exact hle u (unitInterval.symm v) hu hv
  · rw [← radialClosedFun_symm_left]; exact hle (unitInterval.symm u) v hu hv
  · rw [← radialClosedFun_symm_left, ← radialClosedFun_symm_right]
    exact hle (unitInterval.symm u) (unitInterval.symm v) hu hv

/-- Sharp global upper bound `d_T(u, v) ≤ 1 / 3` for the maximal non-exchangeability function. -/
theorem maxNonExchangeabilityFun_le_one_third (u v : unitInterval) :
    maxNonExchangeabilityFun u v ≤ 1 / 3 :=
  (maxNonExchangeabilityFun_le_maxRadialAsymmetryFun u v).trans
    (maxRadialAsymmetryFun_le_one_third u v)

/-- **Klement–Mesiar / Nelsen `1 / 3` bound for non-exchangeability**: every bivariate copula
satisfies `μ_T(C) ≤ 1 / 3`. -/
theorem Copula.nonExchangeability_le_one_third (C : Copula) : C.nonExchangeability ≤ 1 / 3 :=
  C.nonExchangeability_le_iff.mpr fun u v ↦
    (abs_sub_swap_le_maxNonExchangeabilityFun C u v).trans
      (maxNonExchangeabilityFun_le_one_third u v)

/-- The non-exchangeability of any bivariate copula lies in `[0, 1 / 3]`. -/
theorem Copula.nonExchangeability_mem_Icc (C : Copula) :
    C.nonExchangeability ∈ Set.Icc 0 (1 / 3) :=
  ⟨C.nonExchangeability_nonneg, C.nonExchangeability_le_one_third⟩

/-- **Nelsen `1 / 3` bound for radial asymmetry**: every bivariate copula satisfies
`μ_R(C) ≤ 1 / 3`. -/
theorem Copula.radialAsymmetry_le_one_third (C : Copula) : C.radialAsymmetry ≤ 1 / 3 :=
  C.radialAsymmetry_le_iff.mpr fun u v ↦
    (abs_sub_survival_le_maxRadialAsymmetryFun C u v).trans
      (maxRadialAsymmetryFun_le_one_third u v)

/-- The radial asymmetry of any bivariate copula lies in `[0, 1 / 3]`. -/
theorem Copula.radialAsymmetry_mem_Icc (C : Copula) :
    C.radialAsymmetry ∈ Set.Icc 0 (1 / 3) :=
  ⟨C.radialAsymmetry_nonneg, C.radialAsymmetry_le_one_third⟩

/-- The ordinal-sum copula `C_{(1/3)}` attains maximal radial asymmetry `1 / 3`. -/
theorem Copula.radialAsymmetry_ordinalMW_one_third :
    (Copula.ordinalMW ⟨1 / 3, by norm_num, by norm_num⟩).radialAsymmetry = 1 / 3 := by
  let a : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  refine le_antisymm (Copula.ordinalMW a).radialAsymmetry_le_one_third ?_
  have hpt : Copula.ordinalMW a a a - (Copula.ordinalMW a).survival a a = 1 / 3 := by
    simp only [Copula.survival_apply, Copula.ordinalMW_apply, unitInterval.coe_symm_eq, a]
    norm_num
  exact hpt.symm.trans_le ((Copula.ordinalMW a).sub_survival_le_radialAsymmetry a a)

/-- The ordinal-sum copula `C_{(1/3)}` is exchangeable (`μ_T(C_{(1/3)}) = 0`). -/
theorem Copula.nonExchangeability_ordinalMW_one_third :
    (Copula.ordinalMW ⟨1 / 3, by norm_num, by norm_num⟩).nonExchangeability = 0 :=
  Copula.nonExchangeability_eq_zero_iff.mpr (Copula.isExchangeable_ordinalMW _)

/-- The horizontally reflected ordinal-sum copula `C_{(1/3)}^{σ₁}` attains maximal
non-exchangeability `1 / 3`. -/
theorem Copula.nonExchangeability_reflectFst_ordinalMW_one_third :
    (Copula.ordinalMW ⟨1 / 3, by norm_num, by norm_num⟩).reflectFst.nonExchangeability = 1 / 3 := by
  let a : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  refine le_antisymm (Copula.ordinalMW a).reflectFst.nonExchangeability_le_one_third ?_
  have hpt :
      (Copula.ordinalMW a).reflectFst a b - (Copula.ordinalMW a).reflectFst b a = 1 / 3 := by
    simp only [Copula.reflectFst_apply, Copula.ordinalMW_apply, unitInterval.coe_symm_eq, a, b]
    norm_num
  exact hpt.symm.trans_le ((Copula.ordinalMW a).reflectFst.sub_swap_le_nonExchangeability a b)

/-- The horizontally reflected ordinal-sum copula `C_{(1/3)}^{σ₁}` also attains maximal radial
asymmetry `1 / 3`. -/
theorem Copula.radialAsymmetry_reflectFst_ordinalMW_one_third :
    (Copula.ordinalMW ⟨1 / 3, by norm_num, by norm_num⟩).reflectFst.radialAsymmetry = 1 / 3 := by
  rw [Copula.radialAsymmetry_reflectFst, Copula.radialAsymmetry_ordinalMW_one_third]

/-- Sharpness of the global `1 / 3` bound for `Copula.nonExchangeability`: there exists a bivariate
copula `C` with `μ_T(C) = 1 / 3`. -/
theorem exists_copula_nonExchangeability_eq_one_third :
    ∃ C : Copula, C.nonExchangeability = 1 / 3 :=
  ⟨_, Copula.nonExchangeability_reflectFst_ordinalMW_one_third⟩

/-- Sharpness of the global `1 / 3` bound for `Copula.radialAsymmetry`: there exists a bivariate
copula `C` with `μ_R(C) = 1 / 3`. -/
theorem exists_copula_radialAsymmetry_eq_one_third :
    ∃ C : Copula, C.radialAsymmetry = 1 / 3 :=
  ⟨_, Copula.radialAsymmetry_ordinalMW_one_third⟩

/-- Horizontal reflection need not preserve `Copula.nonExchangeability`: the exchangeable
ordinal-sum copula at `1 / 3` satisfies `C.nonExchangeability = 0` while
`C.reflectFst.nonExchangeability = 1 / 3`. -/
theorem Copula.exists_nonExchangeability_reflectFst_ne :
    ∃ C : Copula, C.reflectFst.nonExchangeability ≠ C.nonExchangeability := by
  refine ⟨Copula.ordinalMW ⟨1 / 3, by norm_num, by norm_num⟩, ?_⟩
  rw [Copula.nonExchangeability_reflectFst_ordinalMW_one_third,
    Copula.nonExchangeability_ordinalMW_one_third]
  norm_num

/-- The exact range of `Copula.nonExchangeability` across all bivariate copulas is `[0, 1 / 3]`. -/
theorem Copula.range_nonExchangeability :
    Set.range Copula.nonExchangeability = Set.Icc 0 (1 / 3) := by
  refine Set.Subset.antisymm (by rintro _ ⟨C, rfl⟩; exact C.nonExchangeability_mem_Icc) ?_
  intro r ⟨hr0, hr1⟩
  let t : unitInterval := ⟨3 * r, by linarith, by linarith⟩
  refine ⟨Copula.mix t Copula.indep
    (Copula.ordinalMW ⟨1 / 3, by norm_num, by norm_num⟩).reflectFst, ?_⟩
  rw [Copula.nonExchangeability_mix_indep,
    Copula.nonExchangeability_reflectFst_ordinalMW_one_third]
  change (3 * r) * (1 / 3) = r
  ring

/-- The exact range of `Copula.radialAsymmetry` across all bivariate copulas is `[0, 1 / 3]`. -/
theorem Copula.range_radialAsymmetry :
    Set.range Copula.radialAsymmetry = Set.Icc 0 (1 / 3) := by
  refine Set.Subset.antisymm (by rintro _ ⟨C, rfl⟩; exact C.radialAsymmetry_mem_Icc) ?_
  intro r ⟨hr0, hr1⟩
  let t : unitInterval := ⟨3 * r, by linarith, by linarith⟩
  let C₁ : Copula := Copula.ordinalMW ⟨1 / 3, by norm_num, by norm_num⟩
  refine ⟨Copula.mix t Copula.indep C₁, ?_⟩
  rw [Copula.radialAsymmetry_mix_indep, Copula.radialAsymmetry_ordinalMW_one_third]
  change (3 * r) * (1 / 3) = r
  ring

end ProbabilityTheory
