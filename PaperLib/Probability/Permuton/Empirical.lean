module

public import PaperLib.Combinatorics.PermutationPattern.Defs
public import PaperLib.Probability.Copula.Checkerboard
public import PaperLib.Probability.Permuton.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Real

/-!
# Empirical Permutons, Random Pattern Sampling, and Pattern Densities

This module embeds finite permutations `σ : Equiv.Perm (Fin n)` (`n ≥ 1`) into `Permuton` via the
piecewise constant **empirical permuton** `empiricalPermuton σ`, identifies it with the canonical
measure of the permutation checkerboard copula `Copula.checkerboardPerm σ`, establishes the
almost-sure **sampled `k`-point permutation law** `Permuton.sampledPermLaw μ k hk` on
`PatternPerm`, and develops normalized pattern densities `PatternPerm.patternDensity`.

## Main declarations

* `ProbabilityTheory.empiricalCell`, `ProbabilityTheory.empiricalPermutonMeasure`,
  `ProbabilityTheory.empiricalPermuton`: `n × n` grid cells and the empirical permuton of
  `σ : Equiv.Perm (Fin n)` (`n ≥ 1`).
* `ProbabilityTheory.empiricalPermutonMeasure_eq_measure_checkerboardPerm`,
  `ProbabilityTheory.empiricalPermuton_eq_ofCopula_checkerboardPerm`,
  `ProbabilityTheory.empiricalPermuton_cell_mass`, `ProbabilityTheory.empiricalPermuton_injective`,
  `ProbabilityTheory.swap_empiricalPermuton`, `ProbabilityTheory.reflectFst_empiricalPermuton`,
  `ProbabilityTheory.reflectSnd_empiricalPermuton`: checkerboard identification, cell masses,
  injectivity, and dihedral equivariance.
* `ProbabilityTheory.IsDistinctCoords`, `ProbabilityTheory.inducedPatternPerm`,
  `ProbabilityTheory.ae_isDistinctCoords`, `ProbabilityTheory.Permuton.sampledPermLaw`,
  `ProbabilityTheory.Permuton.sampledPermLaw_id`,
  `ProbabilityTheory.Permuton.sampledPermLaw_antiId`: sampled `k`-point permutation laws of any
  permuton and evaluations on `Permuton.id` and `Permuton.antiId`.
* `PatternPerm.patternDensity`, `PatternPerm.sum_patternDensity_permsOfSize`: normalized pattern
  density `E(π, σ) / C(|σ|, |π|)` with `[0, 1]` bounds, dihedral invariance, and partition of unity
  over `permsOfSize k`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Empirical Permutons of Finite Permutations -/

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

/-- The `(i, j)` closed grid square `[i / n, (i + 1) / n] × [j / n, (j + 1) / n]` in `ℝ × ℝ`. -/
def empiricalCell (n : ℕ) (i j : Fin n) : Set (ℝ × ℝ) :=
  Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ×ˢ Set.Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n)

/-- Definitional unfolding of `empiricalCell`. -/
theorem empiricalCell_def (n : ℕ) (i j : Fin n) :
    empiricalCell n i j =
      Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ×ˢ Set.Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n) :=
  by rfl

/-- Every empirical grid cell is Borel measurable. -/
theorem measurableSet_empiricalCell (n : ℕ) (i j : Fin n) : MeasurableSet (empiricalCell n i j) :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma volume_Icc_grid (n : ℕ) [NeZero n] (i : Fin n) :
    volume (Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) = ENNReal.ofReal (n : ℝ)⁻¹ := by
  have hm : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Real.volume_Icc]
  congr 1
  field_simp [hm]; ring

/-- Lebesgue area of `empiricalCell n i j` for `n ≥ 1`. -/
theorem volume_empiricalCell (n : ℕ) [NeZero n] (i j : Fin n) :
    volume (empiricalCell n i j) = ENNReal.ofReal (n : ℝ)⁻¹ * ENNReal.ofReal (n : ℝ)⁻¹ := by
  rw [empiricalCell_def, Measure.volume_eq_prod, Measure.prod_prod, volume_Icc_grid,
    volume_Icc_grid]

/-- The **empirical permuton measure** associated with `σ : Equiv.Perm (Fin n)` (`n ≥ 1`), placing
uniform Lebesgue density `n` on each cell `empiricalCell n i (σ i)`. -/
def empiricalPermutonMeasure {n : ℕ} (σ : Equiv.Perm (Fin n)) : Measure (ℝ × ℝ) :=
  ∑ i : Fin n, ENNReal.ofReal (n : ℝ) • volume.restrict (empiricalCell n i (σ i))

/-- Definitional unfolding of `empiricalPermutonMeasure`. -/
theorem empiricalPermutonMeasure_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    empiricalPermutonMeasure σ =
      ∑ i : Fin n, ENNReal.ofReal (n : ℝ) • volume.restrict (empiricalCell n i (σ i)) := by rfl

private lemma isProbabilityMeasure_empiricalPermutonMeasure {n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin n)) : IsProbabilityMeasure (empiricalPermutonMeasure σ) where
  measure_univ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    rw [empiricalPermutonMeasure_def, finset_sum_measure_apply]
    have hterm : ∀ i : Fin n,
        (ENNReal.ofReal (n : ℝ) • volume.restrict (empiricalCell n i (σ i))) Set.univ =
          ENNReal.ofReal (n : ℝ)⁻¹ := fun i ↦ by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        volume_empiricalCell, ← mul_assoc, ← ENNReal.ofReal_mul hn_pos.le,
        mul_inv_cancel₀ hn_pos.ne', ENNReal.ofReal_one, one_mul]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hn_pos.le, mul_inv_cancel₀ hn_pos.ne',
      ENNReal.ofReal_one]

private lemma volume_real_Icc_grid_inter_Iic (n : ℕ) [NeZero n] (i : Fin n) (x : ℝ) :
    volume.real (Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ∩ Set.Iic x) =
      (n : ℝ)⁻¹ * (cellCoverage n i (Set.projIcc 0 1 zero_le_one x) : ℝ) := by
  have hm_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hm_ne : (n : ℝ) ≠ 0 := hm_pos.ne'
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hm_pos.le
  have hi_le_succ : (i : ℝ) / n ≤ ((i : ℝ) + 1) / n :=
    div_le_div_of_nonneg_right (by linarith) hm_pos.le
  have hi1_le : ((i : ℝ) + 1) / n ≤ 1 := by
    rw [div_le_one hm_pos]
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hinter : Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ∩ Set.Iic x =
      Set.Icc ((i : ℝ) / n) (min (((i : ℝ) + 1) / n) x) := by
    ext t; simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]; tauto
  rw [hinter, measureReal_def, Real.volume_Icc, coe_cellCoverage]
  rcases le_total x ((i : ℝ) / n) with hxi | hxi
  · have hmin : min (((i : ℝ) + 1) / n) x = x := min_eq_right (hxi.trans hi_le_succ)
    rw [hmin, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hxi), ENNReal.toReal_zero]
    have hu_le : (Set.projIcc 0 1 zero_le_one x : ℝ) ≤ (i : ℝ) / n := by
      rw [Set.coe_projIcc]
      exact max_le hi_nonneg ((min_le_right 1 x).trans hxi)
    have harg : (n : ℝ) * (Set.projIcc 0 1 zero_le_one x : ℝ) - i ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hu_le hm_pos.le
      rw [mul_div_cancel₀ _ hm_ne] at this; linarith
    rw [Set.projIcc_of_le_left zero_le_one harg]; simp
  · rcases le_or_gt x (((i : ℝ) + 1) / n) with hxi' | hxi'
    · have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hi_nonneg.trans hxi, hxi'.trans hi1_le⟩
      have hmin : min (((i : ℝ) + 1) / n) x = x := min_eq_right hxi'
      rw [hmin, ENNReal.toReal_ofReal (sub_nonneg.mpr hxi), Set.projIcc_of_mem zero_le_one hx_mem]
      have hlo : 0 ≤ (n : ℝ) * x - i := by
        have := mul_le_mul_of_nonneg_left hxi hm_pos.le
        rw [mul_div_cancel₀ _ hm_ne] at this; linarith
      have hhi : (n : ℝ) * x - i ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hxi' hm_pos.le
        rw [mul_div_cancel₀ _ hm_ne] at this; linarith
      rw [Set.projIcc_of_mem zero_le_one ⟨hlo, hhi⟩]
      field_simp [hm_ne]
    · have hmin : min (((i : ℝ) + 1) / n) x = ((i : ℝ) + 1) / n := min_eq_left hxi'.le
      have hu_ge : ((i : ℝ) + 1) / n ≤ (Set.projIcc 0 1 zero_le_one x : ℝ) := by
        rw [Set.coe_projIcc]
        exact le_max_of_le_right (le_min hi1_le hxi'.le)
      have harg : 1 ≤ (n : ℝ) * (Set.projIcc 0 1 zero_le_one x : ℝ) - i := by
        have := mul_le_mul_of_nonneg_left hu_ge hm_pos.le
        rw [mul_div_cancel₀ _ hm_ne] at this; linarith
      rw [hmin, Set.projIcc_of_right_le zero_le_one harg,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hi_le_succ)]
      simp only [mul_one]
      field_simp [hm_ne]; ring

/-- Identification of the empirical permuton measure with the canonical measure of the permutation
checkerboard copula `Copula.checkerboardPerm σ`. -/
theorem empiricalPermutonMeasure_eq_measure_checkerboardPerm {n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin n)) :
    empiricalPermutonMeasure σ = (Copula.checkerboardPerm σ).measure := by
  have hprob : IsProbabilityMeasure (empiricalPermutonMeasure σ) :=
    isProbabilityMeasure_empiricalPermutonMeasure σ
  rw [@Copula.eq_measure_iff_jointCdf _ hprob]
  intro x y
  have hm_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hm_ne : (n : ℝ) ≠ 0 := hm_pos.ne'
  rw [jointCdf_def, measureReal_def, empiricalPermutonMeasure_def, finset_sum_measure_apply]
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (ENNReal.ofReal (n : ℝ) • volume.restrict (empiricalCell n i (σ i)))
        (Set.Iic x ×ˢ Set.Iic y) ≠ ⊤ := fun i _ ↦ by
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_Iic.prod measurableSet_Iic)]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((measure_mono inter_subset_right).trans_lt ?_).ne
    rw [volume_empiricalCell]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [ENNReal.toReal_sum hfin, Copula.cdf_def, Copula.checkerboardPerm_apply]
  have hterm : ∀ i : Fin n,
      ((ENNReal.ofReal (n : ℝ) • volume.restrict (empiricalCell n i (σ i)))
        (Set.Iic x ×ˢ Set.Iic y)).toReal =
        (n : ℝ)⁻¹ * ((cellCoverage n i (Set.projIcc 0 1 zero_le_one x) : ℝ) *
          (cellCoverage n (σ i) (Set.projIcc 0 1 zero_le_one y) : ℝ)) := fun i ↦ by
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_Iic.prod measurableSet_Iic), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hm_pos.le, empiricalCell_def, Set.prod_inter_prod,
      Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, inter_comm (Set.Iic x), inter_comm (Set.Iic y),
      volume_real_Icc_grid_inter_Iic, volume_real_Icc_grid_inter_Iic]
    field_simp [hm_ne]
  simp_rw [hterm, ← Finset.mul_sum]

/-- The **empirical permuton** `empiricalPermuton σ : Permuton` of a finite permutation
`σ : Equiv.Perm (Fin n)` (`n ≥ 1`). -/
def empiricalPermuton {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) : Permuton where
  toMeasure := empiricalPermutonMeasure σ
  isPermuton' := isPermuton_def.mpr ((empiricalPermutonMeasure_eq_measure_checkerboardPerm σ).symm ▸
    (Copula.checkerboardPerm σ).isCoupling_measure)

/-- Definitional unfolding of `empiricalPermuton`. -/
@[simp, grind =]
theorem toMeasure_empiricalPermuton {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    (empiricalPermuton σ).toMeasure = empiricalPermutonMeasure σ := by rfl

/-- Exact correspondence between empirical permutons and permutation checkerboard copulas. -/
theorem empiricalPermuton_eq_ofCopula_checkerboardPerm {n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin n)) :
    empiricalPermuton σ = Permuton.ofCopula (Copula.checkerboardPerm σ) :=
  Permuton.ext ((empiricalPermutonMeasure_eq_measure_checkerboardPerm σ).trans
    (Permuton.ofCopula_apply_toMeasure _).symm)

private lemma volume_Icc_grid_inter_eq_zero {n : ℕ} [NeZero n] {a b : Fin n} (hab : a ≠ b) :
    volume (Set.Icc ((a : ℝ) / n) (((a : ℝ) + 1) / n) ∩
      Set.Icc ((b : ℝ) / n) (((b : ℝ) + 1) / n)) = 0 := by
  have hm_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [Set.Icc_inter_Icc, Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · have hle : ((a : ℝ) + 1) / n ≤ (b : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) hm_pos.le
    exact (min_le_left _ _).trans (hle.trans (le_max_right _ _))
  · have hle : ((b : ℝ) + 1) / n ≤ (a : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) hm_pos.le
    exact (min_le_right _ _).trans (hle.trans (le_max_left _ _))

/-- Cell mass of `empiricalPermutonMeasure σ` on any `n × n` grid square `empiricalCell n i j`. -/
@[simp]
theorem empiricalPermutonMeasure_cell_mass {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    empiricalPermutonMeasure σ (empiricalCell n i j) =
      if σ i = j then ENNReal.ofReal (n : ℝ)⁻¹ else 0 := by
  have hm_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [empiricalPermutonMeasure_def, finset_sum_measure_apply]
  have hterm : ∀ k : Fin n,
      (ENNReal.ofReal (n : ℝ) • volume.restrict (empiricalCell n k (σ k))) (empiricalCell n i j) =
        if k = i ∧ σ i = j then ENNReal.ofReal (n : ℝ)⁻¹ else 0 := fun k ↦ by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_empiricalCell n i j)]
    by_cases hki : k = i
    · subst hki
      by_cases hσ : σ k = j
      · subst hσ
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), inter_self, volume_empiricalCell,
          ← mul_assoc, ← ENNReal.ofReal_mul hm_pos.le, mul_inv_cancel₀ hm_pos.ne',
          ENNReal.ofReal_one, one_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hσ), empiricalCell_def, empiricalCell_def,
          Set.prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod,
          volume_Icc_grid_inter_eq_zero (Ne.symm hσ), mul_zero, mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hki), empiricalCell_def, empiricalCell_def,
        Set.prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod,
        volume_Icc_grid_inter_eq_zero (Ne.symm hki), zero_mul, mul_zero]
  simp_rw [hterm]
  by_cases hσ : σ i = j
  · simp [hσ]
  · simp [hσ]

/-- Cell mass of `empiricalPermuton σ` on any `n × n` grid square `empiricalCell n i j`. -/
theorem empiricalPermuton_cell_mass {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (empiricalPermuton σ).toMeasure (empiricalCell n i j) =
      if σ i = j then ENNReal.ofReal (n : ℝ)⁻¹ else 0 := by
  rw [toMeasure_empiricalPermuton, empiricalPermutonMeasure_cell_mass]

/-- Real-valued cell mass of `empiricalPermutonMeasure σ` on `empiricalCell n i j`. -/
@[simp]
theorem empiricalPermutonMeasure_measureReal_cell {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    (empiricalPermutonMeasure σ).real (empiricalCell n i j) =
      if σ i = j then (n : ℝ)⁻¹ else 0 := by
  rw [measureReal_def, empiricalPermutonMeasure_cell_mass]
  split_ifs
  · exact ENNReal.toReal_ofReal (by positivity)
  · simp

/-- Real-valued cell mass of `empiricalPermuton σ` on `empiricalCell n i j`. -/
theorem empiricalPermuton_measureReal_cell {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    (empiricalPermuton σ).toMeasure.real (empiricalCell n i j) =
      if σ i = j then (n : ℝ)⁻¹ else 0 := by
  rw [toMeasure_empiricalPermuton, empiricalPermutonMeasure_measureReal_cell]

/-- The empirical permuton map `σ ↦ empiricalPermuton σ` is injective on `Equiv.Perm (Fin n)`. -/
theorem empiricalPermuton_injective {n : ℕ} [NeZero n] :
    Function.Injective (@empiricalPermuton n _) := by
  intro σ τ h
  refine Equiv.ext fun i ↦ ?_
  have hm_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hmass := congrArg (fun μ : Permuton ↦ μ.toMeasure.real (empiricalCell n i (σ i))) h
  simp only [empiricalPermuton_measureReal_cell, ↓reduceIte] at hmass
  by_contra hne
  rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne] at hmass
  exact hm_pos.ne' (inv_eq_zero.mp hmass)

/-- The unique permutation of size `1` embeds as the independence permuton `Permuton.indep`. -/
@[simp]
theorem empiricalPermuton_one (σ : Equiv.Perm (Fin 1)) :
    empiricalPermuton σ = Permuton.indep := by
  have hσ : σ = 1 := Subsingleton.elim _ _
  subst hσ
  have hmat : permWeightMatrix (1 : Equiv.Perm (Fin 1)) = uniformWeightMatrix 1 := by
    ext i j; fin_cases i; fin_cases j; simp [permWeightMatrix_apply, uniformWeightMatrix_apply]
  rw [empiricalPermuton_eq_ofCopula_checkerboardPerm, ← Permuton.ofCopula_indep]
  congr 1
  rw [Copula.checkerboardPerm_def]
  simp [hmat]

/-- Transposing an empirical permuton corresponds to inverting the permutation. -/
@[simp]
theorem swap_empiricalPermuton {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    (empiricalPermuton σ).swap = empiricalPermuton σ.symm := by
  rw [empiricalPermuton_eq_ofCopula_checkerboardPerm,
    empiricalPermuton_eq_ofCopula_checkerboardPerm, ← Permuton.ofCopula_swap,
    Copula.swap_checkerboardPerm]

/-- Horizontal reflection of an empirical permuton reverses the permutation:
`(empiricalPermuton σ).reflectFst = empiricalPermuton (σ * Fin.revPerm)`. -/
@[simp]
theorem reflectFst_empiricalPermuton {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    (empiricalPermuton σ).reflectFst = empiricalPermuton (σ * Fin.revPerm) := by
  refine Permuton.ext (eq_of_jointCdf_eq fun x y ↦ ?_)
  have hm : Measurable (fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) := by fun_prop
  let μ := (empiricalPermuton σ).toMeasure
  have hprob : IsProbabilityMeasure μ := (empiricalPermuton σ).isPermuton.isProbabilityMeasure
  have hpre : (fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) =
      Set.Ici (1 - x) ×ˢ Set.Iic y := by
    ext ⟨a, b⟩; simp only [mem_preimage, mem_prod, mem_Iic, mem_Ici]; constructor <;>
      intro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  have hnull_line : μ ({1 - x} ×ˢ Set.univ) = 0 := by
    have hpre1 : Prod.fst ⁻¹' {1 - x} = ({1 - x} ×ˢ Set.univ : Set (ℝ × ℝ)) := by ext ⟨a, b⟩; simp
    rw [← hpre1, ← Measure.map_apply measurable_fst (measurableSet_singleton _)]
    change μ.fst {1 - x} = 0
    rw [(empiricalPermuton σ).isPermuton.fst_eq, measure_singleton]
  have hae_compl : ({1 - x} ×ˢ Set.univ : Set (ℝ × ℝ))ᶜ ∈ ae μ := by
    rw [mem_ae_iff, compl_compl]; exact hnull_line
  have hae_part : (Set.Ici (1 - x) ×ˢ Set.Iic y : Set (ℝ × ℝ)) =ᵐ[μ]
      (Set.univ ×ˢ Set.Iic y) \ (Set.Iic (1 - x) ×ˢ Set.Iic y) := by
    filter_upwards [hae_compl] with ⟨a, b⟩ hab
    simp only [mem_prod, mem_Ici, Set.mem_sdiff, mem_univ, true_and, mem_Iic, mem_compl_iff,
      mem_singleton_iff, not_and] at hab ⊢
    have hne : a ≠ 1 - x := fun h ↦ hab h (mem_univ b)
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun h3 _ ↦ hne (le_antisymm h3 h1)⟩
    · rintro ⟨h2, hnot⟩
      refine ⟨?_, h2⟩
      by_contra hlt
      exact hnot (not_le.mp hlt).le h2
  have hsub : Set.Iic (1 - x) ×ˢ Set.Iic y ⊆ Set.univ ×ˢ Set.Iic y :=
    Set.prod_mono (subset_univ _) le_rfl
  have hsnd_y : μ.real (Set.univ ×ˢ Set.Iic y) = (Set.projIcc 0 1 zero_le_one y : ℝ) := by
    have hpre2 : Prod.snd ⁻¹' Set.Iic y = (Set.univ ×ˢ Set.Iic y : Set (ℝ × ℝ)) := by
      ext ⟨a, b⟩; simp
    rw [← hpre2, ← map_measureReal_apply measurable_snd measurableSet_Iic]
    change μ.snd.real (Set.Iic y) = _
    rw [(empiricalPermuton σ).isPermuton.snd_eq, measureReal_Iic_unitUniformMeasure,
      Set.coe_projIcc, min_comm]
  rw [Permuton.toMeasure_reflectFst, jointCdf_def,
    map_measureReal_apply hm (measurableSet_Iic.prod measurableSet_Iic), hpre,
    measureReal_congr hae_part,
    measureReal_sdiff hsub (measurableSet_Iic.prod measurableSet_Iic), hsnd_y, ← jointCdf_def]
  dsimp only [μ]
  rw [toMeasure_empiricalPermuton, empiricalPermutonMeasure_eq_measure_checkerboardPerm,
    Copula.jointCdf_measure, Copula.cdf_def, Copula.checkerboardPerm_apply,
    toMeasure_empiricalPermuton, empiricalPermutonMeasure_eq_measure_checkerboardPerm,
    Copula.jointCdf_measure, Copula.cdf_def, Copula.checkerboardPerm_apply]
  let u := Set.projIcc 0 1 zero_le_one x
  let v := Set.projIcc 0 1 zero_le_one y
  have hsymm_u : Set.projIcc 0 1 zero_le_one (1 - x) = unitInterval.symm u :=
    (unitInterval.symm_projIcc x).symm
  rw [hsymm_u]
  have hm_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hcov_symm : ∀ i : Fin n,
      (cellCoverage n i (unitInterval.symm u) : ℝ) =
        1 - (cellCoverage n i.rev u : ℝ) := fun i ↦ by
    rw [cellCoverage_symm, unitInterval.coe_symm_eq]
  simp_rw [hcov_symm, sub_mul, Finset.sum_sub_distrib, one_mul, mul_sub]
  have hsum_v : (∑ i : Fin n, (cellCoverage n (σ i) v : ℝ)) = (n : ℝ) * (v : ℝ) := by
    rw [Equiv.sum_comp σ (fun j : Fin n ↦ (cellCoverage n j v : ℝ))]
    exact sum_cellCoverage n v
  rw [hsum_v, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul, sub_sub_cancel]
  congr 1
  dsimp only [u, v]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Equiv.sum_comp Fin.revPerm _)
  simp [Fin.revPerm_apply, Equiv.Perm.mul_apply]

/-- Vertical reflection of an empirical permuton complements the permutation:
`(empiricalPermuton σ).reflectSnd = empiricalPermuton (Fin.revPerm * σ)`. -/
@[simp]
theorem reflectSnd_empiricalPermuton {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    (empiricalPermuton σ).reflectSnd = empiricalPermuton (Fin.revPerm * σ) := by
  have h1 := congrArg Permuton.swap (Permuton.swap_reflectSnd (empiricalPermuton σ))
  rw [Permuton.swap_swap] at h1
  have hperm : (σ.symm * Fin.revPerm).symm = Fin.revPerm * σ := by
    change (σ⁻¹ * Fin.revPerm)⁻¹ = Fin.revPerm * σ
    rw [mul_inv_rev, inv_inv]
    rfl
  calc (empiricalPermuton σ).reflectSnd
      = (empiricalPermuton σ).swap.reflectFst.swap := h1
    _ = empiricalPermuton ((σ.symm * Fin.revPerm).symm) := by
        rw [swap_empiricalPermuton, reflectFst_empiricalPermuton, swap_empiricalPermuton]
    _ = empiricalPermuton (Fin.revPerm * σ) := by rw [hperm]

end ProbabilityTheory

/-! ### 2. Measurability of `PatternPerm`, Random Pattern Sampling, and Pattern Densities -/

namespace PatternPerm

/-- `PatternPerm` is countable, via injective embedding into `Σ n : ℕ, Equiv.Perm (Fin n)`. -/
instance instCountable : Countable PatternPerm :=
  Function.Injective.countable
    (f := fun π : PatternPerm ↦ (⟨π.size, π.perm⟩ : Σ n : ℕ, Equiv.Perm (Fin n)))
    fun σ π h ↦ by
      cases σ; cases π; dsimp at h
      obtain ⟨rfl, h2⟩ := Sigma.ext_iff.mp h
      cases eq_of_heq h2; rfl

/-- Discrete Borel σ-algebra on `PatternPerm`. -/
instance instMeasurableSpace : MeasurableSpace PatternPerm := ⊤

/-- Singletons are measurable in `PatternPerm`. -/
instance instMeasurableSingletonClass : MeasurableSingletonClass PatternPerm :=
  ⟨fun _ ↦ trivial⟩

end PatternPerm

namespace ProbabilityTheory

/-- Predicate asserting that a `k`-tuple of planar points `x : Fin k → ℝ × ℝ` has pairwise distinct
first coordinates and pairwise distinct second coordinates. -/
def IsDistinctCoords {k : ℕ} (x : Fin k → ℝ × ℝ) : Prop :=
  Function.Injective (fun i ↦ (x i).1) ∧ Function.Injective (fun i ↦ (x i).2)

/-- Definitional unfolding of `IsDistinctCoords`. -/
theorem isDistinctCoords_def {k : ℕ} (x : Fin k → ℝ × ℝ) :
    IsDistinctCoords x ↔
      Function.Injective (fun i ↦ (x i).1) ∧ Function.Injective (fun i ↦ (x i).2) :=
  Iff.rfl

/-- First coordinates of a distinct-coordinate tuple are injective. -/
theorem IsDistinctCoords.fst {k : ℕ} {x : Fin k → ℝ × ℝ} (hx : IsDistinctCoords x) :
    Function.Injective (fun i ↦ (x i).1) := hx.1

/-- Second coordinates of a distinct-coordinate tuple are injective. -/
theorem IsDistinctCoords.snd {k : ℕ} {x : Fin k → ℝ × ℝ} (hx : IsDistinctCoords x) :
    Function.Injective (fun i ↦ (x i).2) := hx.2

/-- Noncomputable decidability of `IsDistinctCoords x` (inherited from `ℝ`). -/
instance instDecidableIsDistinctCoords {k : ℕ} (x : Fin k → ℝ × ℝ) :
    Decidable (IsDistinctCoords x) :=
  decidable_of_iff
    ((∀ i j : Fin k, (x i).1 = (x j).1 → i = j) ∧ (∀ i j : Fin k, (x i).2 = (x j).2 → i = j))
    ⟨fun ⟨h1, h2⟩ ↦ (isDistinctCoords_def x).mpr ⟨@h1, @h2⟩,
     fun h ↦ let ⟨h1, h2⟩ := (isDistinctCoords_def x).mp h; ⟨fun _ _ ↦ @h1 _ _, fun _ _ ↦ @h2 _ _⟩⟩

private theorem measurableSet_isDistinctCoords (k : ℕ) :
    MeasurableSet {x : Fin k → ℝ × ℝ | IsDistinctCoords x} := by
  have hset : {x : Fin k → ℝ × ℝ | IsDistinctCoords x} =
      (⋂ i : Fin k, ⋂ j : Fin k,
        if i = j then Set.univ else {x : Fin k → ℝ × ℝ | (x i).1 ≠ (x j).1}) ∩
      (⋂ i : Fin k, ⋂ j : Fin k,
        if i = j then Set.univ else {x : Fin k → ℝ × ℝ | (x i).2 ≠ (x j).2}) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [isDistinctCoords_def]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> split_ifs with hij
      · trivial
      · exact fun heq ↦ hij (h1 heq)
      · trivial
      · exact fun heq ↦ hij (h2 heq)
    · rintro ⟨h1, h2⟩
      refine ⟨fun i j heq ↦ ?_, fun i j heq ↦ ?_⟩
      · by_contra hij
        have h := h1 i j; simp only [hij, ↓reduceIte] at h; exact h heq
      · by_contra hij
        have h := h2 i j; simp only [hij, ↓reduceIte] at h; exact h heq
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ by
      split_ifs
      · exact MeasurableSet.univ
      · exact (measurableSet_eq_fun
          (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin k ↦ ℝ × ℝ) i))
          (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin k ↦ ℝ × ℝ) j))).compl
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ by
      split_ifs
      · exact MeasurableSet.univ
      · exact (measurableSet_eq_fun
          (measurable_snd.comp (measurable_pi_apply (X := fun _ : Fin k ↦ ℝ × ℝ) i))
          (measurable_snd.comp (measurable_pi_apply (X := fun _ : Fin k ↦ ℝ × ℝ) j))).compl

/-- Almost every `k`-point i.i.d. sample from a permuton `μ` has pairwise distinct first
coordinates and pairwise distinct second coordinates. -/
theorem ae_isDistinctCoords (μ : Permuton) (k : ℕ) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin k ↦ μ.toMeasure)), IsDistinctCoords x := by
  let μpi := Measure.pi (fun _ : Fin k ↦ μ.toMeasure)
  have : IsProbabilityMeasure μ.toMeasure := μ.isPermuton.isProbabilityMeasure
  have hdiag : (unitUniformMeasure.prod unitUniformMeasure) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hzero : ∀ a : ℝ, unitUniformMeasure (Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      intro a
      have hset : Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {a} := by
        ext b; simp [eq_comm]
      rw [hset, measure_singleton]
    simp_rw [hzero]; simp
  have hpair : ∀ (i j : Fin k) (hij : i ≠ j),
      (∀ᵐ x ∂μpi, (x i).1 ≠ (x j).1) ∧ (∀ᵐ x ∂μpi, (x i).2 ≠ (x j).2) := fun i j hij ↦ by
    have hind1 := (iIndepFun_pi (μ := fun _ : Fin k ↦ μ.toMeasure)
      (fun _ ↦ measurable_fst.aemeasurable)).indepFun hij
    have hind2 := (iIndepFun_pi (μ := fun _ : Fin k ↦ μ.toMeasure)
      (fun _ ↦ measurable_snd.aemeasurable)).indepFun hij
    have hm_eval1 : ∀ r : Fin k, μpi.map (fun x ↦ (x r).1) = unitUniformMeasure := fun r ↦ by
      change μpi.map (Prod.fst ∘ Function.eval r) = unitUniformMeasure
      rw [← Measure.map_map measurable_fst (measurable_pi_apply r),
        (measurePreserving_eval _ r).map_eq]
      exact μ.isPermuton.fst_eq
    have hm_eval2 : ∀ r : Fin k, μpi.map (fun x ↦ (x r).2) = unitUniformMeasure := fun r ↦ by
      change μpi.map (Prod.snd ∘ Function.eval r) = unitUniformMeasure
      rw [← Measure.map_map measurable_snd (measurable_pi_apply r),
        (measurePreserving_eval _ r).map_eq]
      exact μ.isPermuton.snd_eq
    have hm_fst : ∀ r : Fin k,
        Measurable (fun x : Fin k → ℝ × ℝ ↦ (x r).1) := fun r ↦
      measurable_fst.comp (measurable_pi_apply r)
    have hm_snd : ∀ r : Fin k,
        Measurable (fun x : Fin k → ℝ × ℝ ↦ (x r).2) := fun r ↦
      measurable_snd.comp (measurable_pi_apply r)
    have hmap1 : μpi.map (fun x ↦ ((x i).1, (x j).1)) =
        unitUniformMeasure.prod unitUniformMeasure := by
      have h1 := hind1.map_prod_eq_prod_map_map (hm_fst i).aemeasurable (hm_fst j).aemeasurable
      change μpi.map (fun x ↦ ((x i).1, (x j).1)) =
        (μpi.map fun x ↦ (x i).1).prod (μpi.map fun x ↦ (x j).1) at h1
      rw [h1, hm_eval1 i, hm_eval1 j]
    have hmap2 : μpi.map (fun x ↦ ((x i).2, (x j).2)) =
        unitUniformMeasure.prod unitUniformMeasure := by
      have h2 := hind2.map_prod_eq_prod_map_map (hm_snd i).aemeasurable (hm_snd j).aemeasurable
      change μpi.map (fun x ↦ ((x i).2, (x j).2)) =
        (μpi.map fun x ↦ (x i).2).prod (μpi.map fun x ↦ (x j).2) at h2
      rw [h2, hm_eval2 i, hm_eval2 j]
    refine ⟨?_, ?_⟩
    · rw [ae_iff]; simp only [ne_eq, not_not]
      have hm : Measurable (fun x : Fin k → ℝ × ℝ ↦ ((x i).1, (x j).1)) :=
        (hm_fst i).prodMk (hm_fst j)
      change μpi ((fun x ↦ ((x i).1, (x j).1)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
      rw [← Measure.map_apply hm (measurableSet_eq_fun measurable_fst measurable_snd), hmap1, hdiag]
    · rw [ae_iff]; simp only [ne_eq, not_not]
      have hm : Measurable (fun x : Fin k → ℝ × ℝ ↦ ((x i).2, (x j).2)) :=
        (hm_snd i).prodMk (hm_snd j)
      change μpi ((fun x ↦ ((x i).2, (x j).2)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
      rw [← Measure.map_apply hm (measurableSet_eq_fun measurable_fst measurable_snd), hmap2, hdiag]
  have hall1 : ∀ᵐ x ∂μpi, ∀ i j : Fin k, i ≠ j → (x i).1 ≠ (x j).1 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      if hij : i = j then Eventually.of_forall fun _ h ↦ absurd hij h
      else (hpair i j hij).1.mono fun _ hx _ ↦ hx
  have hall2 : ∀ᵐ x ∂μpi, ∀ i j : Fin k, i ≠ j → (x i).2 ≠ (x j).2 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      if hij : i = j then Eventually.of_forall fun _ h ↦ absurd hij h
      else (hpair i j hij).2.mono fun _ hx _ ↦ hx
  filter_upwards [hall1, hall2] with x h1 h2
  exact (isDistinctCoords_def x).mpr
    ⟨fun i j heq ↦ by_contra fun hij ↦ h1 i j hij heq,
     fun i j heq ↦ by_contra fun hij ↦ h2 i j hij heq⟩

private lemma strictMono_sizeEquiv_ofTuple {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ × ℝ)
    (hx : IsDistinctCoords x) :
    StrictMono (fun i ↦
      (x ((PatternPerm.sizeEquiv k hk
        ⟨PatternPerm.ofTuple hk (fun r ↦ (x r).1) hx.fst,
          PatternPerm.size_ofTuple hk _ _⟩).symm i)).1) := by
  let p := PatternPerm.sizeEquiv k hk
    ⟨PatternPerm.ofTuple hk (fun r ↦ (x r).1) hx.fst, PatternPerm.size_ofTuple hk _ _⟩
  let τ := p.symm
  have hcast : ∀ i : Fin k,
      (PatternPerm.ofTuple hk (fun r ↦ (x r).1) hx.fst).perm (τ i) = i := fun i ↦ by
    have hp : p (τ i) = i := p.apply_symm_apply i
    exact Fin.ext (congrArg Fin.val hp)
  intro i j hij
  have hiso := PatternPerm.isOrderIsomorphic_ofTuple hk (fun r ↦ (x r).1) hx.fst (τ i) (τ j)
  change (PatternPerm.ofTuple hk (fun r ↦ (x r).1) hx.fst).perm (τ i) <
      (PatternPerm.ofTuple hk (fun r ↦ (x r).1) hx.fst).perm (τ j) ↔
    (x (τ i)).1 < (x (τ j)).1 at hiso
  rw [hcast i, hcast j] at hiso
  exact hiso.mp hij

/-- The finite permutation `inducedPatternPerm hk x : PatternPerm` of size `k > 0` induced by a
`k`-tuple `x : Fin k → ℝ × ℝ` after sorting by first coordinates (defaulting to
`PatternPerm.increasingPerm k hk` on the null locus of coordinate ties). -/
def inducedPatternPerm {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ × ℝ) : PatternPerm :=
  if h : IsDistinctCoords x then
    let τ := (PatternPerm.sizeEquiv k hk
      ⟨PatternPerm.ofTuple hk (fun i ↦ (x i).1) h.fst,
        PatternPerm.size_ofTuple hk _ _⟩).symm
    PatternPerm.ofTuple hk (fun i ↦ (x (τ i)).2) (h.snd.comp τ.injective)
  else
    PatternPerm.increasingPerm k hk

/-- Definitional unfolding of `inducedPatternPerm`. -/
theorem inducedPatternPerm_def {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ × ℝ) :
    inducedPatternPerm hk x =
      if h : IsDistinctCoords x then
        let τ := (PatternPerm.sizeEquiv k hk
          ⟨PatternPerm.ofTuple hk (fun i ↦ (x i).1) h.fst,
            PatternPerm.size_ofTuple hk _ _⟩).symm
        PatternPerm.ofTuple hk (fun i ↦ (x (τ i)).2) (h.snd.comp τ.injective)
      else
        PatternPerm.increasingPerm k hk := by rfl

/-- Every induced permutation `inducedPatternPerm hk x` has size `k`. -/
@[simp, grind =]
theorem size_inducedPatternPerm {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ × ℝ) :
    (inducedPatternPerm hk x).size = k := by
  rw [inducedPatternPerm_def]
  split_ifs <;> simp

/-- Characterization of `inducedPatternPerm hk x = π` on the distinct-coordinate locus via the
unique `x`-reordering permutation `τ : Equiv.Perm (Fin k)`. -/
theorem inducedPatternPerm_eq_iff_of_isDistinctCoords {k : ℕ} (hk : 0 < k) {x : Fin k → ℝ × ℝ}
    (hx : IsDistinctCoords x) {π : PatternPerm} (hsz : π.size = k) :
    inducedPatternPerm hk x = π ↔
      ∃ τ : Equiv.Perm (Fin k),
        StrictMono (fun i ↦ (x (τ i)).1) ∧
          IsOrderIsomorphic (fun i : Fin k ↦ π.perm (i.cast hsz.symm)) (fun i ↦ (x (τ i)).2) := by
  let τ₀ : Equiv.Perm (Fin k) :=
    (PatternPerm.sizeEquiv k hk
      ⟨PatternPerm.ofTuple hk (fun i ↦ (x i).1) hx.fst,
        PatternPerm.size_ofTuple hk _ _⟩).symm
  have hτ₀_mono : StrictMono (fun i ↦ (x (τ₀ i)).1) := strictMono_sizeEquiv_ofTuple hk x hx
  have hval : inducedPatternPerm hk x =
      PatternPerm.ofTuple hk (fun i ↦ (x (τ₀ i)).2) (hx.snd.comp τ₀.injective) := by
    rw [inducedPatternPerm_def]
    split_ifs
    rfl
  constructor
  · intro heq
    refine ⟨τ₀, hτ₀_mono, ?_⟩
    rw [hval] at heq
    subst heq
    intro i j
    change (PatternPerm.ofTuple hk (fun r ↦ (x (τ₀ r)).2) (hx.snd.comp τ₀.injective)).perm i <
        (PatternPerm.ofTuple hk (fun r ↦ (x (τ₀ r)).2) (hx.snd.comp τ₀.injective)).perm j ↔
      (x (τ₀ i)).2 < (x (τ₀ j)).2
    exact PatternPerm.isOrderIsomorphic_ofTuple hk (fun r ↦ (x (τ₀ r)).2)
      (hx.snd.comp τ₀.injective) i j
  · rintro ⟨τ, hτ_mono, hiso⟩
    have hsm : StrictMono (fun i : Fin k ↦ τ₀.symm (τ i)) := fun i j hij ↦ by
      rw [← hτ₀_mono.lt_iff_lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hτ_mono hij
    have hτ_eq : τ = τ₀ := by
      refine Equiv.ext fun i ↦ ?_
      have hi : τ₀.symm (τ i) = i := congrFun hsm.eq_id i
      exact (congrArg τ₀ hi).symm.trans (τ₀.apply_symm_apply (τ i)) |>.symm
    subst hτ_eq
    rw [hval]
    exact (PatternPerm.ofTuple_eq_of_isOrderIsomorphic hk (hx.snd.comp τ₀.injective) hsz hiso).symm

/-- The induced-permutation map `inducedPatternPerm hk : (Fin k → ℝ × ℝ) → PatternPerm` is Borel
measurable. -/
theorem measurable_inducedPatternPerm {k : ℕ} (hk : 0 < k) :
    Measurable (inducedPatternPerm hk) := by
  have hsingle : ∀ π : PatternPerm, MeasurableSet (inducedPatternPerm hk ⁻¹' {π}) := by
    intro π
    have hsplit : inducedPatternPerm hk ⁻¹' {π} =
        ({x : Fin k → ℝ × ℝ | IsDistinctCoords x} ∩
          {x : Fin k → ℝ × ℝ | IsDistinctCoords x ∧ inducedPatternPerm hk x = π}) ∪
        ({x : Fin k → ℝ × ℝ | IsDistinctCoords x}ᶜ ∩
          {x : Fin k → ℝ × ℝ | PatternPerm.increasingPerm k hk = π}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
        Set.mem_ofPred_eq]
      by_cases hx : IsDistinctCoords x
      · simp [hx]
      · simp [hx, inducedPatternPerm_def]
    rw [hsplit]
    refine MeasurableSet.union ?_ ?_
    · by_cases hsz : π.size = k
      · have hset : {x : Fin k → ℝ × ℝ | IsDistinctCoords x ∧ inducedPatternPerm hk x = π} =
            {x | IsDistinctCoords x} ∩ ⋃ τ : Equiv.Perm (Fin k),
              ((⋂ i : Fin k, ⋂ j : Fin k, if i < j then
                {x : Fin k → ℝ × ℝ | (x (τ i)).1 < (x (τ j)).1} else Set.univ) ∩
              (⋂ i : Fin k, ⋂ j : Fin k,
                if π.perm (i.cast hsz.symm) < π.perm (j.cast hsz.symm) then
                  {x : Fin k → ℝ × ℝ | (x (τ i)).2 < (x (τ j)).2}
                else {x : Fin k → ℝ × ℝ | ¬ (x (τ i)).2 < (x (τ j)).2})) := by
          ext x
          simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter]
          constructor
          · rintro ⟨hx, heq⟩
            refine ⟨hx, ?_⟩
            obtain ⟨τ, hmono, hiso⟩ :=
              (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hx hsz).mp heq
            refine ⟨τ, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
            · split_ifs with hij
              · exact hmono hij
              · trivial
            · split_ifs with hp
              · exact (hiso i j).mp hp
              · exact fun hlt ↦ hp ((hiso i j).mpr hlt)
          · rintro ⟨hx, τ, h1, h2⟩
            refine ⟨hx, (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hx hsz).mpr ⟨τ, ?_, ?_⟩⟩
            · intro i j hij
              have := h1 i j; simp only [hij, ↓reduceIte] at this; exact this
            · intro i j
              have := h2 i j
              split_ifs at this with hp
              · exact ⟨fun _ ↦ this, fun _ ↦ hp⟩
              · exact ⟨fun h ↦ absurd h hp, fun h ↦ absurd h this⟩
        rw [hset]
        refine (measurableSet_isDistinctCoords k).inter
          ((measurableSet_isDistinctCoords k).inter (MeasurableSet.iUnion fun τ ↦ ?_))
        refine MeasurableSet.inter ?_ ?_
        · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ by
            split_ifs
            · exact measurableSet_lt
                (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin k ↦ ℝ × ℝ) (τ i)))
                (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin k ↦ ℝ × ℝ) (τ j)))
            · exact MeasurableSet.univ
        · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ by
            split_ifs
            · exact measurableSet_lt
                (measurable_snd.comp (measurable_pi_apply (X := fun _ : Fin k ↦ ℝ × ℝ) (τ i)))
                (measurable_snd.comp (measurable_pi_apply (X := fun _ : Fin k ↦ ℝ × ℝ) (τ j)))
            · exact (measurableSet_lt
                (measurable_snd.comp (measurable_pi_apply (X := fun _ : Fin k ↦ ℝ × ℝ) (τ i)))
                (measurable_snd.comp
                  (measurable_pi_apply (X := fun _ : Fin k ↦ ℝ × ℝ) (τ j)))).compl
      · have hemp : {x : Fin k → ℝ × ℝ | IsDistinctCoords x ∧ inducedPatternPerm hk x = π} = ∅ :=
          Set.eq_empty_of_forall_notMem fun x ⟨_, heq⟩ ↦
            hsz (heq ▸ size_inducedPatternPerm hk x)
        rw [hemp, inter_empty]; exact MeasurableSet.empty
    · by_cases hp : PatternPerm.increasingPerm k hk = π
      · have heq : {x : Fin k → ℝ × ℝ | PatternPerm.increasingPerm k hk = π} = Set.univ :=
          Set.eq_univ_of_forall fun _ ↦ hp
        rw [heq, inter_univ]; exact (measurableSet_isDistinctCoords k).compl
      · have hemp : {x : Fin k → ℝ × ℝ | PatternPerm.increasingPerm k hk = π} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h ↦ hp h
        rw [hemp, inter_empty]; exact MeasurableSet.empty
  intro s _
  have hpre : inducedPatternPerm hk ⁻¹' s = ⋃ π ∈ s, inducedPatternPerm hk ⁻¹' {π} := by
    ext x; simp
  rw [hpre]
  exact MeasurableSet.biUnion s.to_countable fun π _ ↦ hsingle π

namespace Permuton

/-- The **sampled `k`-point permutation law** `μ.sampledPermLaw k hk` (`k > 0`) obtained by
sampling `k` independent points from `μ` and taking their induced permutation. -/
def sampledPermLaw (μ : Permuton) (k : ℕ) (hk : 0 < k) : Measure PatternPerm :=
  (Measure.pi (fun _ : Fin k ↦ μ.toMeasure)).map (inducedPatternPerm hk)

/-- Definitional unfolding of `Permuton.sampledPermLaw`. -/
theorem sampledPermLaw_def (μ : Permuton) (k : ℕ) (hk : 0 < k) :
    μ.sampledPermLaw k hk =
      (Measure.pi (fun _ : Fin k ↦ μ.toMeasure)).map (inducedPatternPerm hk) := by rfl

/-- For every permuton `μ` and `k > 0`, `μ.sampledPermLaw k hk` is a probability measure. -/
instance instIsProbabilityMeasureSampledPermLaw (μ : Permuton) (k : ℕ) (hk : 0 < k) :
    IsProbabilityMeasure (μ.sampledPermLaw k hk) := by
  have : IsProbabilityMeasure μ.toMeasure := μ.isPermuton.isProbabilityMeasure
  rw [sampledPermLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_inducedPatternPerm hk).aemeasurable).mpr
    inferInstance

/-- `μ.sampledPermLaw k hk` is concentrated on `PatternPerm.permsOfSize k`. -/
theorem sampledPermLaw_mem_permsOfSize (μ : Permuton) (k : ℕ) (hk : 0 < k) :
    (μ.sampledPermLaw k hk) (PatternPerm.permsOfSize k : Set PatternPerm)ᶜ = 0 := by
  rw [sampledPermLaw_def, Measure.map_apply (measurable_inducedPatternPerm hk)
    ((Finset.measurableSet _).compl)]
  have hemp : inducedPatternPerm hk ⁻¹' (PatternPerm.permsOfSize k : Set PatternPerm)ᶜ = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ by simp at hx
  rw [hemp, measure_empty]

private lemma ae_pi_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (k : ℕ) {p : α → Prop} (hp : ∀ᵐ a ∂μ, p a) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin k ↦ μ)), ∀ i : Fin k, p (x i) :=
  ae_all_iff.mpr fun _ ↦ Measure.tendsto_eval_ae_ae.eventually hp

/-- Sampling `k` points from `Permuton.id` yields the increasing permutation deterministically. -/
@[simp]
theorem sampledPermLaw_id (k : ℕ) (hk : 0 < k) :
    Permuton.id.sampledPermLaw k hk = Measure.dirac (PatternPerm.increasingPerm k hk) := by
  let μpi := Measure.pi (fun _ : Fin k ↦ Permuton.id.toMeasure)
  have : IsProbabilityMeasure Permuton.id.toMeasure :=
    Permuton.id.isPermuton.isProbabilityMeasure
  have hae_diag : ∀ᵐ p ∂Permuton.id.toMeasure, p.1 = p.2 := by
    rw [Permuton.id_def]
    refine (ae_map_iff (measurable_id.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst measurable_snd)).mpr (Eventually.of_forall fun _ ↦ rfl)
  have hae_eq : inducedPatternPerm hk =ᵐ[μpi] fun _ ↦ PatternPerm.increasingPerm k hk := by
    filter_upwards [ae_isDistinctCoords Permuton.id k, ae_pi_of_ae k hae_diag] with x hx hdiag
    refine (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hx
      (PatternPerm.size_increasingPerm k hk)).mpr ?_
    let τ := (PatternPerm.sizeEquiv k hk
      ⟨PatternPerm.ofTuple hk (fun i ↦ (x i).1) hx.fst,
        PatternPerm.size_ofTuple hk _ _⟩).symm
    have hmono : StrictMono (fun i ↦ (x (τ i)).1) := strictMono_sizeEquiv_ofTuple hk x hx
    refine ⟨τ, hmono, fun i j ↦ ?_⟩
    change i < j ↔ (x (τ i)).2 < (x (τ j)).2
    rw [← hdiag (τ i), ← hdiag (τ j)]
    exact hmono.lt_iff_lt.symm
  rw [sampledPermLaw_def, Measure.map_congr hae_eq, Measure.map_const, measure_univ, one_smul]

/-- Sampling `k` points from `Permuton.antiId` yields the decreasing permutation
deterministically. -/
@[simp]
theorem sampledPermLaw_antiId (k : ℕ) (hk : 0 < k) :
    Permuton.antiId.sampledPermLaw k hk = Measure.dirac (PatternPerm.decreasingPerm k hk) := by
  let μpi := Measure.pi (fun _ : Fin k ↦ Permuton.antiId.toMeasure)
  have : IsProbabilityMeasure Permuton.antiId.toMeasure :=
    Permuton.antiId.isPermuton.isProbabilityMeasure
  have hae_anti : ∀ᵐ p ∂Permuton.antiId.toMeasure, p.2 = 1 - p.1 := by
    rw [Permuton.antiId_def]
    have hm : Measurable (fun u : ℝ ↦ (u, 1 - u)) := by fun_prop
    refine (ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun measurable_snd (measurable_const.sub measurable_fst))).mpr
      (Eventually.of_forall fun _ ↦ rfl)
  have hae_eq : inducedPatternPerm hk =ᵐ[μpi] fun _ ↦ PatternPerm.decreasingPerm k hk := by
    filter_upwards [ae_isDistinctCoords Permuton.antiId k, ae_pi_of_ae k hae_anti] with x hx hanti
    refine (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hx
      (PatternPerm.size_decreasingPerm k hk)).mpr ?_
    let τ := (PatternPerm.sizeEquiv k hk
      ⟨PatternPerm.ofTuple hk (fun i ↦ (x i).1) hx.fst,
        PatternPerm.size_ofTuple hk _ _⟩).symm
    have hmono : StrictMono (fun i ↦ (x (τ i)).1) := strictMono_sizeEquiv_ofTuple hk x hx
    refine ⟨τ, hmono, fun i j ↦ ?_⟩
    change i.rev < j.rev ↔ (x (τ i)).2 < (x (τ j)).2
    rw [Fin.rev_lt_rev, hanti (τ i), hanti (τ j), sub_lt_sub_iff_left]
    exact hmono.lt_iff_lt.symm
  rw [sampledPermLaw_def, Measure.map_congr hae_eq, Measure.map_const, measure_univ, one_smul]

end Permuton

end ProbabilityTheory

namespace PatternPerm

/-- The **normalized pattern density** `patternDensity π σ = E(π, σ) / C(|σ|, |π|)` (and `0`
when `|σ| < |π|`). -/
def patternDensity (π σ : PatternPerm) : ℝ :=
  if π.size ≤ σ.size then (embeddingCount π σ : ℝ) / (σ.size.choose π.size : ℝ) else 0

/-- Definitional unfolding of `PatternPerm.patternDensity`. -/
theorem patternDensity_def (π σ : PatternPerm) :
    patternDensity π σ =
      if π.size ≤ σ.size then (embeddingCount π σ : ℝ) / (σ.size.choose π.size : ℝ) else 0 :=
  by rfl

/-- When `|σ| < |π|`, the normalized pattern density vanishes. -/
theorem patternDensity_of_size_lt {π σ : PatternPerm} (h : σ.size < π.size) :
    patternDensity π σ = 0 := by
  rw [patternDensity_def, ite_eq_right_iff.mpr fun hle ↦ absurd (hle.trans_lt h) (lt_irrefl _)]

/-- Normalized pattern densities are nonnegative. -/
theorem patternDensity_nonneg (π σ : PatternPerm) : 0 ≤ patternDensity π σ := by
  rw [patternDensity_def]
  split_ifs <;> positivity

/-- Normalized pattern densities are at most `1`. -/
theorem patternDensity_le_one (π σ : PatternPerm) : patternDensity π σ ≤ 1 := by
  rw [patternDensity_def]
  split_ifs with hle
  · have hpos : (0 : ℝ) < σ.size.choose π.size := by exact_mod_cast Nat.choose_pos hle
    exact (div_le_one hpos).mpr (by exact_mod_cast embeddingCount_le_choose π σ)
  · exact zero_le_one

/-- Every normalized pattern density lies in `[0, 1]`. -/
theorem patternDensity_mem_Icc (π σ : PatternPerm) : patternDensity π σ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨patternDensity_nonneg π σ, patternDensity_le_one π σ⟩

/-- Self-density of any permutation is `1`. -/
@[simp, grind =]
theorem patternDensity_self (π : PatternPerm) : patternDensity π π = 1 := by
  rw [patternDensity_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
    embeddingCount_self, Nat.choose_self]
  norm_num

/-- Non-containment implies zero normalized pattern density. -/
theorem patternDensity_eq_zero_of_not_le {π σ : PatternPerm} (h : ¬ π ≤ σ) :
    patternDensity π σ = 0 := by
  rw [patternDensity_def]
  split_ifs
  · simp [embeddingCount_eq_zero_of_not_le h]
  · rfl

/-- Normalized pattern density is strictly positive iff `π ≤ σ`. -/
theorem patternDensity_pos_iff {π σ : PatternPerm} : 0 < patternDensity π σ ↔ π ≤ σ := by
  constructor
  · intro hpos
    by_contra hnot
    rw [patternDensity_eq_zero_of_not_le hnot] at hpos
    exact lt_irrefl 0 hpos
  · intro hle
    rw [patternDensity_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd (size_le_of_le hle) h)]
    have hcnt : (0 : ℝ) < embeddingCount π σ := by
      exact_mod_cast embeddingCount_pos_iff.mpr hle
    have hch : (0 : ℝ) < σ.size.choose π.size := by
      exact_mod_cast Nat.choose_pos (size_le_of_le hle)
    exact div_pos hcnt hch

/-- Reversal preserves normalized pattern densities. -/
@[simp, grind =]
theorem patternDensity_reverse (π σ : PatternPerm) :
    patternDensity π.reverse σ.reverse = patternDensity π σ := by
  simp [patternDensity_def]

/-- Complement preserves normalized pattern densities. -/
@[simp, grind =]
theorem patternDensity_complement (π σ : PatternPerm) :
    patternDensity π.complement σ.complement = patternDensity π σ := by
  simp [patternDensity_def]

/-- Reverse-complement preserves normalized pattern densities. -/
@[simp, grind =]
theorem patternDensity_revComplement (π σ : PatternPerm) :
    patternDensity π.revComplement σ.revComplement = patternDensity π σ := by
  simp [patternDensity_def]

/-- Inversion preserves normalized pattern densities. -/
@[simp, grind =]
theorem patternDensity_inv (π σ : PatternPerm) :
    patternDensity π.inv σ.inv = patternDensity π σ := by
  simp [patternDensity_def]

/-- Partition of unity: for every `1 ≤ k ≤ |σ|`, the normalized pattern densities of size-`k`
patterns in `σ` sum to `1`. -/
theorem sum_patternDensity_permsOfSize {k : ℕ} (hk : 0 < k) {σ : PatternPerm} (hσ : k ≤ σ.size) :
    ∑ π ∈ permsOfSize k, patternDensity π σ = 1 := by
  let e :
      {S : Finset (Fin σ.size) //
        S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin σ.size))} ≃
      Σ π : {π : PatternPerm // π ∈ permsOfSize k}, PatternEmbedding π.val σ :=
    { toFun := fun ⟨S, hS⟩ ↦
        let hcard := (Finset.mem_powersetCard.mp hS).2
        let hSne : S.Nonempty := Finset.card_pos.mp (hcard ▸ hk)
        ⟨⟨σ.subperm S hSne, mem_permsOfSize.mpr (by simp [hcard])⟩, σ.subpermEmbedding S hSne⟩
      invFun := fun ⟨⟨π, hπ⟩, f⟩ ↦
        ⟨f.img, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [f.card_img, mem_permsOfSize.mp hπ]⟩⟩
      left_inv := fun ⟨S, hS⟩ ↦ Subtype.ext (σ.img_subpermEmbedding S _)
      right_inv := fun ⟨⟨π, hπ⟩, f⟩ ↦ by
        have aux : ∀ (τ : PatternPerm) (hτ : τ ∈ permsOfSize k) (g : PatternEmbedding τ σ),
            τ = π → g.img = f.img →
              (⟨⟨τ, hτ⟩, g⟩ :
                Σ ρ : {ρ : PatternPerm // ρ ∈ permsOfSize k}, PatternEmbedding ρ.val σ) =
              ⟨⟨π, hπ⟩, f⟩ := by
          rintro _ _ g rfl hg
          exact congrArg (Sigma.mk _) (PatternEmbedding.eq_of_img_eq hg)
        exact aux _ _ _ (subperm_img_eq f) (σ.img_subpermEmbedding f.img f.img_nonempty) }
  have hcard : (Finset.powersetCard k (Finset.univ : Finset (Fin σ.size))).card =
      ∑ π ∈ permsOfSize k, embeddingCount π σ := by
    have h1 := Fintype.card_congr e
    rw [Fintype.card_coe, Fintype.card_sigma, Finset.sum_coe_sort (permsOfSize k)
      (fun π ↦ Fintype.card (PatternEmbedding π σ))] at h1
    simpa [embeddingCount_eq_card] using h1
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard
  have hch_pos : (0 : ℝ) < σ.size.choose k := by exact_mod_cast Nat.choose_pos hσ
  have hterm : ∀ π ∈ permsOfSize k,
      patternDensity π σ = (embeddingCount π σ : ℝ) / (σ.size.choose k : ℝ) := fun π hπ ↦ by
    have hsz : π.size = k := mem_permsOfSize.mp hπ
    rw [patternDensity_def, hsz, ite_eq_left_iff.mpr fun h ↦ absurd hσ h]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, ← hcard,
    div_self hch_pos.ne']

end PatternPerm
