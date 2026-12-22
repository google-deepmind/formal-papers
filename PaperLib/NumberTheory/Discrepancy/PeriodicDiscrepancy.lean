module

public import PaperLib.NumberTheory.Discrepancy.Sequence

import PaperLib.NumberTheory.Analytic.ErdosTuran
import PaperLib.NumberTheory.Analytic.VaalerApproximation

/-!
# The Multidimensional Erdős–Turán–Koksma Inequality

Multidimensional periodic $L_\infty$ discrepancy, Erdős–Turán–Koksma frequency weights, Cochrane's
tensor-product Vaaler proof of the multidimensional Erdős–Turán–Koksma–Szüsz inequality with sharp
exponential constant $(3 / 2)^d$ and the classical bound $C_{\mathrm{ETK}}(d) = (d + 1) 2^d$ for
star, extreme, and periodic $L_\infty$ discrepancies, quantitative box-hitting and multidimensional
Weyl equidistribution corollaries, and sharpness / 1D grid / Korobov benchmarks.

## Main declarations

* `NumberTheory.Discrepancy.linfPeriodicDiscrepancy`,
  `NumberTheory.Discrepancy.seqPeriodicDiscrepancy`,
  `NumberTheory.Discrepancy.linfExtremeDiscrepancy_le_linfPeriodicDiscrepancy`,
  `NumberTheory.Discrepancy.seqExtremeDiscrepancy_le_periodic`:
  unnormalized and normalized periodic $L_\infty$ discrepancies and domination over extreme and
  star discrepancies.
* `NumberTheory.Discrepancy.erdosTuranWeight`,
  `NumberTheory.Discrepancy.erdosTuranFreqFinset`,
  `NumberTheory.Discrepancy.erdosTuranConst`:
  product frequency weights $R(\mathbf{h}) = \prod_{i=1}^d \max(1, |h_i|)$, truncated nonzero
  frequency box $\Lambda_d(N)$, and dimensional constant $C_{\mathrm{ETK}}(d) = (d + 1) 2^d$.
* `NumberTheory.Discrepancy.abs_localDiscrepancy_fract_axisBox_le_cochrane`,
  `NumberTheory.Discrepancy.linfPeriodicDiscrepancy_fract_le_cochrane`,
  `NumberTheory.Discrepancy.linfExtremeDiscrepancy_fract_le_cochrane`,
  `NumberTheory.Discrepancy.linfStarDiscrepancy_fract_le_cochrane`,
  `NumberTheory.Discrepancy.linfExtremeDiscrepancy_fract_div_le_cochrane`,
  `NumberTheory.Discrepancy.linfStarDiscrepancy_fract_div_le_cochrane`:
  Cochrane's $(3 / 2)^d$ multidimensional Erdős–Turán–Koksma–Szüsz bounds.
* `NumberTheory.Discrepancy.linfStarDiscrepancy_fract_le_erdos_turan_koksma`,
  `NumberTheory.Discrepancy.linfPeriodicDiscrepancy_fract_le_erdos_turan_koksma`,
  `NumberTheory.Discrepancy.linfExtremeDiscrepancy_fract_le_erdos_turan_koksma`,
  `NumberTheory.Discrepancy.seqPeriodicDiscrepancy_fract_le_erdos_turan_koksma`,
  `NumberTheory.Discrepancy.seqExtremeDiscrepancy_fract_le_erdos_turan_koksma`,
  `NumberTheory.Discrepancy.seqStarDiscrepancy_fract_le_erdos_turan_koksma`:
  unnormalized and normalized multidimensional Erdős–Turán–Koksma inequalities.
* `NumberTheory.Discrepancy.exists_mem_Icc_fract_mem_axisBox_of_seqExtremeDiscrepancy_lt`,
  `NumberTheory.Discrepancy.exists_mem_Icc_fract_mem_axisBox_of_erdos_turan_koksma_lt`,
  `NumberTheory.Discrepancy.exists_mem_Icc_fract_mem_periodicBox_of_seqPeriodicDiscrepancy_lt`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_fract_of_tendsto_stdExp`:
  quantitative box-hitting principles and multidimensional Weyl sufficiency criterion.
* `NumberTheory.Discrepancy.seqStarDiscrepancy_const_zero_finOne`,
  `NumberTheory.Discrepancy.seqExtremeDiscrepancy_const_zero_finOne`,
  `NumberTheory.Discrepancy.not_seqExtremeDiscrepancy_const_zero_le_const_div`,
  `NumberTheory.Discrepancy.seqPeriodicDiscrepancy_fract_div_natCast_le`,
  `NumberTheory.Discrepancy.seqExtremeDiscrepancy_fract_div_natCast_le`,
  `NumberTheory.Discrepancy.seqPeriodicDiscrepancy_korobovLattice_le`,
  `NumberTheory.Discrepancy.seqExtremeDiscrepancy_korobovLattice_le`:
  sharpness, 1D grid, and arbitrary-dimension Korobov lattice benchmarks.

## References

* David Conlon, Jakob Führer, *Non-spherical sets versus lines in Euclidean Ramsey theory*,
  arXiv:2406.07718 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators

namespace NumberTheory.Discrepancy

/-! ### 1. Periodic $L_\infty$ Discrepancy and Erdős–Turán–Koksma Weights -/

/-- Unnormalized periodic $L_\infty$ discrepancy
$D_N^{\mathrm{per}}(\mathcal{P}) = \sup_{x, y \in [0, 1)^d} |\Delta(\mathcal{P}, I(x, y))|$. -/
@[expose] noncomputable def linfPeriodicDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ unitCube d, ∃ y ∈ unitCube d,
    r = |localDiscrepancy P (periodicBox x y)|}

theorem linfPeriodicDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    linfPeriodicDiscrepancy P =
      sSup {r : ℝ | ∃ x ∈ unitCube d, ∃ y ∈ unitCube d,
        r = |localDiscrepancy P (periodicBox x y)|} := rfl

private lemma abs_localDiscrepancy_periodicBox_le_card {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    |localDiscrepancy P (periodicBox x y)| ≤ (N : ℝ) := by
  refine abs_localDiscrepancy_le P ?_
  rw [volume_real_periodicBox hx hy]
  refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · have hxi := mem_unitCube.mp hx i
    have hyi := mem_unitCube.mp hy i
    split_ifs <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
  · have hxi := mem_unitCube.mp hx i
    have hyi := mem_unitCube.mp hy i
    split_ifs <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]

/-- Boundedness above of the supremum set defining `linfPeriodicDiscrepancy`. -/
theorem bddAbove_abs_localDiscrepancy_periodic {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    BddAbove {r : ℝ | ∃ x ∈ unitCube d, ∃ y ∈ unitCube d,
      r = |localDiscrepancy P (periodicBox x y)|} := by
  refine ⟨(N : ℝ), ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact abs_localDiscrepancy_periodicBox_le_card P hx hy

/-- Pointwise bound on `|localDiscrepancy P (periodicBox x y)|` by `linfPeriodicDiscrepancy P`. -/
theorem abs_localDiscrepancy_le_linfPeriodicDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    |localDiscrepancy P (periodicBox x y)| ≤ linfPeriodicDiscrepancy P :=
  le_csSup (bddAbove_abs_localDiscrepancy_periodic P) ⟨x, hx, y, hy, rfl⟩

/-- Nonnegativity of `linfPeriodicDiscrepancy`. -/
theorem linfPeriodicDiscrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ linfPeriodicDiscrepancy P :=
  (abs_nonneg _).trans
    (abs_localDiscrepancy_le_linfPeriodicDiscrepancy P (zero_mem_unitCube d) (zero_mem_unitCube d))

/-- Unnormalized periodic $L_\infty$ discrepancy never exceeds the number of points $N$. -/
theorem linfPeriodicDiscrepancy_le_card {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    linfPeriodicDiscrepancy P ≤ (N : ℝ) := by
  rw [linfPeriodicDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (periodicBox 0 0)|, 0, zero_mem_unitCube d, 0,
    zero_mem_unitCube d, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact abs_localDiscrepancy_periodicBox_le_card P hx hy

/-- Permutation invariance of `linfPeriodicDiscrepancy`. -/
theorem linfPeriodicDiscrepancy_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ)
    (e : Fin M ≃ Fin N) : linfPeriodicDiscrepancy (P ∘ e) = linfPeriodicDiscrepancy P := by
  simp_rw [linfPeriodicDiscrepancy_def, localDiscrepancy_comp_equiv]

/-- Domination $D_N(\mathcal{P}) \le D_N^{\mathrm{per}}(\mathcal{P})$ of extreme $L_\infty$
discrepancy by periodic $L_\infty$ discrepancy. -/
theorem linfExtremeDiscrepancy_le_linfPeriodicDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    linfExtremeDiscrepancy P ≤ linfPeriodicDiscrepancy P := by
  rw [linfExtremeDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  by_cases hlt : ∀ i, x i < y i
  · let y' : Fin d → ℝ := fun i ↦ if y i < 1 then y i else 0
    have hx_mem : x ∈ unitCube d :=
      mem_unitCube.mpr fun i ↦ ⟨hx.1 i, (hlt i).trans_le (hy.2 i)⟩
    have hy'_mem : y' ∈ unitCube d := mem_unitCube.mpr fun i ↦ by
      dsimp only [y']
      split_ifs with h1
      · exact ⟨(hx.1 i).trans (hlt i).le, h1⟩
      · exact ⟨le_rfl, zero_lt_one⟩
    have hbox : axisBox x y = periodicBox x y' := by
      ext z
      simp only [mem_axisBox, mem_periodicBox]
      refine forall_congr' fun i ↦ ?_
      dsimp only [y']
      by_cases h1 : y i < 1
      · simp [h1, periodicIco_def, hlt i]
      · have hy1 : y i = 1 := le_antisymm (hy.2 i) (not_lt.mp h1)
        have hnx0 : ¬ (x i < 0) := not_lt.mpr (hx.1 i)
        simp [hy1, periodicIco_def, hnx0]
    rw [hbox]
    exact abs_localDiscrepancy_le_linfPeriodicDiscrepancy P hx_mem hy'_mem
  · push Not at hlt
    obtain ⟨i₀, hi₀⟩ := hlt
    have hempty : axisBox x y = ∅ := by
      ext z
      simp only [mem_axisBox, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
      intro hz
      linarith [(hz i₀).1, (hz i₀).2, hi₀]
    rw [hempty, localDiscrepancy_empty, abs_zero]
    exact linfPeriodicDiscrepancy_nonneg P

/-- Normalized periodic $L_\infty$ discrepancy
$D_N^{\mathrm{per}}(\omega) = N^{-1} D_N^{\mathrm{per}}(\omega_1, \dots, \omega_N)$. -/
@[expose] noncomputable def seqPeriodicDiscrepancy {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) : ℝ :=
  linfPeriodicDiscrepancy (seqPrefix ω N) / (N : ℝ)

theorem seqPeriodicDiscrepancy_def {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqPeriodicDiscrepancy ω N = linfPeriodicDiscrepancy (seqPrefix ω N) / (N : ℝ) := rfl

@[simp, grind =] theorem seqPeriodicDiscrepancy_zero {d : ℕ} (ω : ℕ → Fin d → ℝ) :
    seqPeriodicDiscrepancy ω 0 = 0 := by simp [seqPeriodicDiscrepancy_def]

/-- Nonnegativity of `seqPeriodicDiscrepancy`. -/
theorem seqPeriodicDiscrepancy_nonneg {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    0 ≤ seqPeriodicDiscrepancy ω N :=
  div_nonneg (linfPeriodicDiscrepancy_nonneg _) (Nat.cast_nonneg N)

/-- Upper bound `seqPeriodicDiscrepancy ω N ≤ 1`. -/
theorem seqPeriodicDiscrepancy_le_one {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqPeriodicDiscrepancy ω N ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · exact (div_le_one (by positivity)).mpr (linfPeriodicDiscrepancy_le_card _)

/-- Extreme sequence discrepancy never exceeds periodic sequence discrepancy. -/
theorem seqExtremeDiscrepancy_le_periodic {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqExtremeDiscrepancy ω N ≤ seqPeriodicDiscrepancy ω N :=
  div_le_div_of_nonneg_right
    (linfExtremeDiscrepancy_le_linfPeriodicDiscrepancy _) (Nat.cast_nonneg N)

/-- Pointwise periodic-box frequency error is bounded by `seqPeriodicDiscrepancy ω N` for
$N \ge 1$. -/
theorem abs_div_card_filter_periodicBox_sub_volume_le_seqPeriodicDiscrepancy {d : ℕ}
    (ω : ℕ → Fin d → ℝ) {N : ℕ} (hN : 1 ≤ N) {x y : Fin d → ℝ}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d)
    [DecidablePred fun j : ℕ ↦ ω j ∈ periodicBox x y] :
    |(((Finset.Icc 1 N).filter fun j ↦ ω j ∈ periodicBox x y).card : ℝ) / (N : ℝ) -
        volume.real (periodicBox x y)| ≤ seqPeriodicDiscrepancy ω N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [← pointCount_seqPrefix_eq_card_Icc, seqPeriodicDiscrepancy_def,
    show (pointCount (seqPrefix ω N) (periodicBox x y) : ℝ) / (N : ℝ) -
        volume.real (periodicBox x y) =
      localDiscrepancy (seqPrefix ω N) (periodicBox x y) / (N : ℝ) by
      rw [localDiscrepancy_def]; field_simp [hNpos.ne'], abs_div, abs_of_pos hNpos]
  exact div_le_div_of_nonneg_right
    (abs_localDiscrepancy_le_linfPeriodicDiscrepancy _ hx hy) hNpos.le

/-- Multidimensional Erdős–Turán–Koksma product frequency weight
$R(\mathbf{h}) = \prod_{i=1}^d \max(1, |h_i|)$. -/
@[expose] def erdosTuranWeight {d : ℕ} (h : Fin d → ℤ) : ℕ :=
  ∏ i : Fin d, max 1 (h i).natAbs

theorem erdosTuranWeight_def {d : ℕ} (h : Fin d → ℤ) :
    erdosTuranWeight h = ∏ i : Fin d, max 1 (h i).natAbs := rfl

@[simp, grind =] theorem erdosTuranWeight_zero (d : ℕ) :
    erdosTuranWeight (0 : Fin d → ℤ) = 1 := by simp [erdosTuranWeight_def]

@[simp, grind =] theorem erdosTuranWeight_neg {d : ℕ} (h : Fin d → ℤ) :
    erdosTuranWeight (-h) = erdosTuranWeight h := by simp [erdosTuranWeight_def]

/-- Every Erdős–Turán–Koksma frequency weight is at least $1$. -/
theorem one_le_erdosTuranWeight {d : ℕ} (h : Fin d → ℤ) : 1 ≤ erdosTuranWeight h :=
  Finset.one_le_prod fun _ _ ↦ le_max_left 1 _

/-- Strict positivity of `erdosTuranWeight`. -/
theorem erdosTuranWeight_pos {d : ℕ} (h : Fin d → ℤ) : 0 < erdosTuranWeight h :=
  lt_of_lt_of_le zero_lt_one (one_le_erdosTuranWeight h)

/-- Real cast of `erdosTuranWeight` as $\prod_{i=1}^d \max(1, |h_i|)$. -/
theorem cast_erdosTuranWeight_eq_prod_max {d : ℕ} (h : Fin d → ℤ) :
    (erdosTuranWeight h : ℝ) = ∏ i : Fin d, max (1 : ℝ) |(h i : ℝ)| := by
  rw [erdosTuranWeight_def, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_max, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]

/-- In dimension $d = 1$, $R(h) = \max(1, |h_0|)$. -/
theorem erdosTuranWeight_finOne (h : Fin 1 → ℤ) :
    erdosTuranWeight h = max 1 (h 0).natAbs := by
  simp [erdosTuranWeight_def]

/-- On the support $\{i : h_i \neq 0\}$, $(R(\mathbf{h}) : \mathbb{R}) = \prod_{h_i \neq 0}
|h_i|$. -/
theorem cast_erdosTuranWeight_eq_prod_filter_ne_zero {d : ℕ} (h : Fin d → ℤ) :
    (erdosTuranWeight h : ℝ) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ h i ≠ 0), |(h i : ℝ)| := by
  rw [cast_erdosTuranWeight_eq_prod_max,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ h i ≠ 0)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ h i ≠ 0), max (1 : ℝ) |(h i : ℝ)| =
      ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ h i ≠ 0), |(h i : ℝ)| :=
    Finset.prod_congr rfl fun i hi ↦ max_eq_right (by
      have hne : h i ≠ 0 := (Finset.mem_filter.mp hi).2
      exact_mod_cast Int.one_le_abs hne)
  have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ h i ≠ 0),
      max (1 : ℝ) |(h i : ℝ)| = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hz : h i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
      simp [hz]
  rw [h1, h2, mul_one]

/-- Truncated nonzero integer frequency box
$\Lambda_d(N) = ([-N, N] \cap \mathbb{Z})^d \setminus \{0\}$. -/
@[expose] def erdosTuranFreqFinset (d N : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N).erase 0

theorem erdosTuranFreqFinset_def (d N : ℕ) :
    erdosTuranFreqFinset d N =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N).erase 0 := rfl

@[grind =] theorem mem_erdosTuranFreqFinset {d N : ℕ} {h : Fin d → ℤ} :
    h ∈ erdosTuranFreqFinset d N ↔ h ≠ 0 ∧ ∀ i : Fin d, |h i| ≤ (N : ℤ) := by
  rw [erdosTuranFreqFinset_def, Finset.mem_erase, Fintype.mem_piFinset]
  simp_rw [Finset.mem_Icc, ← abs_le]

@[simp, grind =] theorem erdosTuranFreqFinset_zero_right (d : ℕ) :
    erdosTuranFreqFinset d 0 = ∅ := by
  ext h
  simp only [mem_erdosTuranFreqFinset, Nat.cast_zero, abs_nonpos_iff, Finset.notMem_empty,
    iff_false, not_and]
  intro hne hall
  exact hne (funext hall)

@[simp, grind =] theorem erdosTuranFreqFinset_zero_left (N : ℕ) :
    erdosTuranFreqFinset 0 N = ∅ := by
  ext h
  simp [mem_erdosTuranFreqFinset, Subsingleton.elim h 0]

/-- Cardinality $|\Lambda_d(N)| = (2N + 1)^d - 1$ for all $d, N \in \mathbb{N}$. -/
theorem card_erdosTuranFreqFinset (d N : ℕ) :
    (erdosTuranFreqFinset d N).card = (2 * N + 1) ^ d - 1 := by
  have h0 : (0 : Fin d → ℤ) ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N := by
    simp [Fintype.mem_piFinset]
  rw [erdosTuranFreqFinset_def, Finset.card_erase_of_mem h0, Fintype.card_piFinset,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 2
  omega

/-- Dimensional constant $C_{\mathrm{ETK}}(d) = (d + 1) 2^d$ in the Erdős–Turán–Koksma
inequality. -/
@[expose] noncomputable def erdosTuranConst (d : ℕ) : ℝ :=
  ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d

theorem erdosTuranConst_def (d : ℕ) :
    erdosTuranConst d = ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d := rfl

/-- Strict positivity of `erdosTuranConst d` for all $d \in \mathbb{N}$. -/
theorem erdosTuranConst_pos (d : ℕ) : 0 < erdosTuranConst d := by
  rw [erdosTuranConst_def]; positivity

@[simp, grind =] theorem erdosTuranConst_zero : erdosTuranConst 0 = 1 := by
  simp [erdosTuranConst_def]

@[simp, grind =] theorem erdosTuranConst_one : erdosTuranConst 1 = 4 := by
  norm_num [erdosTuranConst_def]

/-! ### 2. Cochrane–Vaaler Tensor-Product Proof and Erdős–Turán–Koksma Inequalities -/

private lemma eval_distInt_eq_of_even_intCast {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hper : ∀ x (m : ℤ), f (x + m) = f x) (y : ℝ) : f (Real.distInt y) = f y := by
  rw [Real.distInt_def]
  rcases le_or_gt 0 (y - round y) with h | h
  · rw [abs_of_nonneg h,
      show y - (round y : ℝ) = y + ((-round y : ℤ) : ℝ) by push_cast; ring, hper]
  · rw [abs_of_neg h, heven,
      show y - (round y : ℝ) = y + ((-round y : ℤ) : ℝ) by push_cast; ring, hper]

private lemma abs_fract_indicator_Ico_sub_vaaler_le (K : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (y : ℝ) :
    |(Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract y) -
        (2 * ((b - a) / 2) - CircleMethod.vaalerSawtoothDiff K ((b - a) / 2) (y - (a + b) / 2))| ≤
      CircleMethod.vaalerErrorSum K ((b - a) / 2) (y - (a + b) / 2) := by
  let c : ℝ := (a + b) / 2
  let δ : ℝ := (b - a) / 2
  let u : ℝ := y - c
  let w : ℝ := (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract y)
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ₁ : δ ≤ 1 / 2 := by dsimp [δ]; linarith
  have hw₀ : 0 ≤ w := by by_cases hm : Int.fract y ∈ Set.Ico a b <;> simp [w, hm]
  have hw₁ : w ≤ 1 := by by_cases hm : Int.fract y ∈ Set.Ico a b <;> simp [w, hm]
  change |w - (2 * δ - CircleMethod.vaalerSawtoothDiff K δ u)| ≤ CircleMethod.vaalerErrorSum K δ u
  rcases lt_trichotomy (Real.distInt u) δ with hu_lt | hu_eq | hu_gt
  · have hmem : Int.fract y ∈ Set.Ico a b :=
      Set.Ioo_subset_Ico_self ((Real.fract_mem_Ioo_iff_distInt_lt ha hb y).mpr hu_lt)
    have hw_eq : w = 1 := by simp [w, hmem]
    rw [hw_eq]
    simpa [hu_lt.le] using CircleMethod.abs_indicator_distInt_sub_vaaler_le K hδ₀ hδ₁ u
  · rw [← eval_distInt_eq_of_even_intCast (CircleMethod.vaalerSawtoothDiff_neg_right K δ)
        (CircleMethod.vaalerSawtoothDiff_add_intCast_right K δ) u,
      ← eval_distInt_eq_of_even_intCast (CircleMethod.vaalerErrorSum_neg_right K δ)
        (CircleMethod.vaalerErrorSum_add_intCast_right K δ) u, hu_eq]
    rcases eq_or_lt_of_le hδ₀ with hδ0 | hδ_pos
    · rw [← hδ0, CircleMethod.vaalerSawtoothDiff_zero_mid, CircleMethod.vaalerErrorSum_def]
      simp only [mul_zero, sub_zero, neg_zero, CircleMethod.vaalerError_zero_right]
      rw [abs_of_nonneg hw₀]; linarith
    rcases eq_or_lt_of_le hδ₁ with hδ_half | hδ_lt
    · rw [hδ_half, CircleMethod.vaalerSawtoothDiff_def, CircleMethod.vaalerErrorSum_def]
      simp only [sub_self, CircleMethod.vaalerSawtooth_zero_right,
        CircleMethod.vaalerError_zero_right]
      rw [show (-(1 / 2 : ℝ) - 1 / 2) = ((-1 : ℤ) : ℝ) by norm_num,
        CircleMethod.vaalerSawtooth_intCast, CircleMethod.vaalerError_intCast,
        show w - (2 * (1 / 2 : ℝ) - (0 - 0)) = -(1 - w) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
      linarith
    have hvaal := CircleMethod.abs_vaalerSawtooth_sub_periodicBernoulli_le K (2 * δ)
    rw [Asymptotics.periodicBernoulli_one_eq,
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hvaal
    have hdiff : CircleMethod.vaalerSawtoothDiff K δ δ = CircleMethod.vaalerSawtooth K (2 * δ) := by
      rw [CircleMethod.vaalerSawtoothDiff_def, sub_self, CircleMethod.vaalerSawtooth_zero_right,
        show -δ - δ = -(2 * δ) by ring, CircleMethod.vaalerSawtooth_neg]; ring
    have herr : CircleMethod.vaalerErrorSum K δ δ = 1 / 2 + CircleMethod.vaalerError K (2 * δ) := by
      rw [CircleMethod.vaalerErrorSum_def, sub_self, CircleMethod.vaalerError_zero_right,
        show -δ - δ = -(2 * δ) by ring, CircleMethod.vaalerError_neg]
    rw [hdiff, herr, show w - (2 * δ - CircleMethod.vaalerSawtooth K (2 * δ)) =
      (w - 1 / 2) + (CircleMethod.vaalerSawtooth K (2 * δ) - (2 * δ - 1 / 2)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) hvaal)
  · have hnmem : Int.fract y ∉ Set.Ico a b := fun ⟨hlo, hhi⟩ ↦ by
      have hshift : Real.distInt u = Real.distInt (Int.fract y - c) := by
        rw [show u = (Int.fract y - c) + (⌊y⌋ : ℤ) by
          dsimp [u]; linarith [Int.fract_add_floor y], Real.distInt_add_intCast]
      have hle : Real.distInt u ≤ δ := by
        rw [hshift]
        refine (Real.distInt_le_abs_sub_int _ 0).trans ?_
        rw [Int.cast_zero, sub_zero, abs_le]
        exact ⟨by dsimp [c, δ]; linarith, by dsimp [c, δ]; linarith⟩
      linarith
    have hw_eq : w = 0 := by simp [w, hnmem]
    rw [hw_eq]
    simpa [not_le.mpr hu_gt] using CircleMethod.abs_indicator_distInt_sub_vaaler_le K hδ₀ hδ₁ u

private lemma norm_vaalerErrorSumCoeff_le_inv_four_mul_abs (K : ℕ) (δ : ℝ) {h : ℤ} (hh : h ≠ 0) :
    ‖CircleMethod.vaalerErrorSumCoeff K δ h‖ ≤ 1 / (4 * |(h : ℝ)|) := by
  by_cases hlt : (K : ℤ) < |h|
  · rw [CircleMethod.vaalerErrorSumCoeff_def, CircleMethod.vaalerErrorCoeff_of_lt_abs hlt,
      zero_mul, norm_zero]
    positivity
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have habs_pos : (0 : ℝ) < |(h : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hh)
  have hle : |(h : ℝ)| ≤ (K : ℝ) := by exact_mod_cast not_lt.mp hlt
  let u : ℝ := |(h : ℝ)| / ((K : ℝ) + 1)
  have hu_le : u ≤ 1 := (div_le_one hK1).mpr (by linarith)
  have herr : ‖CircleMethod.vaalerErrorCoeff K h‖ = (1 / (2 * ((K : ℝ) + 1))) * (1 - u) := by
    rw [CircleMethod.vaalerErrorCoeff_def]
    simp only [hlt, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu_le))
  have h2 : ‖CircleMethod.stdExp ((h : ℝ) * δ) + CircleMethod.stdExp (-((h : ℝ) * δ))‖ ≤ 2 :=
    (norm_add_le _ _).trans_eq (by simp [CircleMethod.norm_stdExp]; norm_num)
  have hprod : ‖CircleMethod.vaalerErrorSumCoeff K δ h‖ ≤ (1 / |(h : ℝ)|) * (u * (1 - u)) := by
    rw [CircleMethod.vaalerErrorSumCoeff_def, norm_mul, herr]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    dsimp [u]
    field_simp [hK1.ne', habs_pos.ne']
  have hquad : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  exact hprod.trans ((mul_le_mul_of_nonneg_left hquad (by positivity)).trans_eq (by ring))

private lemma abs_prod_sub_prod_le_prod_one_add_sub_one {ι : Type*} (s : Finset ι)
    (w f h : ι → ℝ) (hw : ∀ i ∈ s, |w i| ≤ 1) (hh : ∀ i ∈ s, 0 ≤ h i)
    (hwf : ∀ i ∈ s, |w i - f i| ≤ h i) :
    |(∏ i ∈ s, w i) - ∏ i ∈ s, f i| ≤ (∏ i ∈ s, (1 + h i)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hw_t : ∀ i ∈ t, |w i| ≤ 1 := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hh_t : ∀ i ∈ t, 0 ≤ h i := fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)
    have hwf_t : ∀ i ∈ t, |w i - f i| ≤ h i := fun i hi ↦ hwf i (Finset.mem_insert_of_mem hi)
    have ih' := ih hw_t hh_t hwf_t
    let Pw : ℝ := ∏ i ∈ t, w i
    let Pf : ℝ := ∏ i ∈ t, f i
    let Q : ℝ := ∏ i ∈ t, (1 + h i)
    have hPf : |Pf| ≤ Q := by
      dsimp [Pf, Q]
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦ ?_
      calc |f i| = |(f i - w i) + w i| := by ring_nf
        _ ≤ |f i - w i| + |w i| := abs_add_le _ _
        _ = |w i - f i| + |w i| := by rw [abs_sub_comm]
        _ ≤ h i + 1 := add_le_add (hwf_t i hi) (hw_t i hi)
        _ = 1 + h i := add_comm _ _
    have hwa : |w a| ≤ 1 := hw a (Finset.mem_insert_self a t)
    have hha : 0 ≤ h a := hh a (Finset.mem_insert_self a t)
    have hwfa : |w a - f a| ≤ h a := hwf a (Finset.mem_insert_self a t)
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.prod_insert hat]
    change |w a * Pw - f a * Pf| ≤ (1 + h a) * Q - 1
    rw [show w a * Pw - f a * Pf = w a * (Pw - Pf) + (w a - f a) * Pf by ring]
    calc |w a * (Pw - Pf) + (w a - f a) * Pf|
        ≤ |w a * (Pw - Pf)| + |(w a - f a) * Pf| := abs_add_le _ _
      _ = |w a| * |Pw - Pf| + |w a - f a| * |Pf| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (Q - 1) + h a * Q :=
          add_le_add (mul_le_mul hwa ih' (abs_nonneg _) zero_le_one)
            (mul_le_mul hwfa hPf (abs_nonneg _) hha)
      _ = (1 + h a) * Q - 1 := by ring

private lemma prod_stdExp_eq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ s, CircleMethod.stdExp (g i) = CircleMethod.stdExp (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, CircleMethod.stdExp_add, ih]

private lemma prod_sum_piFinset_stdExp {d : ℕ} (K : ℕ) (γ : Fin d → ℤ → ℂ) (x : Fin d → ℝ) :
    (∏ i : Fin d, ∑ h ∈ Finset.Icc (-(K : ℤ)) K, γ i h * CircleMethod.stdExp ((h : ℝ) * x i)) =
      (∏ i : Fin d, γ i 0) +
        ∑ k ∈ erdosTuranFreqFinset d K,
          (∏ i : Fin d, γ i (k i)) * CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * x i) := by
  have h0 : (0 : Fin d → ℤ) ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(K : ℤ)) K := by
    simp [Fintype.mem_piFinset]
  rw [Finset.prod_univ_sum]
  have hcongr : ∀ k : Fin d → ℤ,
      (∏ i : Fin d, γ i (k i) * CircleMethod.stdExp ((k i : ℝ) * x i)) =
        (∏ i : Fin d, γ i (k i)) * CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * x i) := fun k ↦ by
    rw [Finset.prod_mul_distrib, prod_stdExp_eq]
  simp_rw [hcongr]
  rw [← Finset.add_sum_erase _ _ h0, ← erdosTuranFreqFinset_def]
  simp

private lemma norm_sum_sub_zero_freq_le {d N : ℕ} (K : ℕ) (γ : Fin d → ℤ → ℂ)
    (X : Fin N → Fin d → ℝ) :
    ‖(∑ n : Fin N, ∏ i : Fin d,
        ∑ h ∈ Finset.Icc (-(K : ℤ)) K, γ i h * CircleMethod.stdExp ((h : ℝ) * X n i)) -
      (N : ℂ) * ∏ i : Fin d, γ i 0‖ ≤
      ∑ k ∈ erdosTuranFreqFinset d K,
        (∏ i : Fin d, ‖γ i (k i)‖) *
          ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖ := by
  simp_rw [prod_sum_piFinset_stdExp]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_sub_cancel_left, Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← Finset.mul_sum, norm_mul, norm_prod]

private lemma prod_le_pow_div_erdosTuranWeight {d : ℕ} (k : Fin d → ℤ) (u : Fin d → ℝ)
    {c₀ c₁ : ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hc₁ : 0 ≤ c₁)
    (hu₀ : ∀ i, k i = 0 → u i ≤ c₀) (hu₁ : ∀ i, k i ≠ 0 → u i ≤ c₁ / |(k i : ℝ)|) :
    ∏ i : Fin d, u i ≤
      c₀ ^ (d - (Finset.univ.filter fun i : Fin d ↦ k i ≠ 0).card) *
        c₁ ^ (Finset.univ.filter fun i : Fin d ↦ k i ≠ 0).card / (erdosTuranWeight k : ℝ) := by
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ k i ≠ 0
  let Sc : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ ¬ k i ≠ 0
  have hcard_compl : Sc.card = d - S.card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (p := fun i : Fin d ↦ k i ≠ 0)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    dsimp [S, Sc] at hsum ⊢
    omega
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ k i ≠ 0)]
  change (∏ i ∈ S, u i) * (∏ i ∈ Sc, u i) ≤
    c₀ ^ (d - S.card) * c₁ ^ S.card / (erdosTuranWeight k : ℝ)
  have hS : ∏ i ∈ S, u i ≤ c₁ ^ S.card / (erdosTuranWeight k : ℝ) := by
    refine (Finset.prod_le_prod₀ (fun i _ ↦ hu_nn i) fun i hi ↦
      hu₁ i (Finset.mem_filter.mp hi).2).trans_eq ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, cast_erdosTuranWeight_eq_prod_filter_ne_zero]
  have hSc : ∏ i ∈ Sc, u i ≤ c₀ ^ (d - S.card) := by
    refine (Finset.prod_le_prod₀ (fun i _ ↦ hu_nn i) fun i hi ↦
      hu₀ i (not_not.mp (Finset.mem_filter.mp hi).2)).trans_eq ?_
    rw [Finset.prod_const, hcard_compl]
  calc (∏ i ∈ S, u i) * (∏ i ∈ Sc, u i)
      ≤ (c₁ ^ S.card / (erdosTuranWeight k : ℝ)) * c₀ ^ (d - S.card) :=
        mul_le_mul hS hSc (Finset.prod_nonneg fun i _ ↦ hu_nn i)
          (div_nonneg (pow_nonneg hc₁ _) (Nat.cast_nonneg _))
    _ = c₀ ^ (d - S.card) * c₁ ^ S.card / (erdosTuranWeight k : ℝ) := by ring

private lemma one_add_pow_sub_one_le (d : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    (1 + t) ^ d - 1 ≤ (3 / 2 : ℝ) ^ d * (2 * t) := by
  suffices hstrong : (1 + t) ^ d - 1 ≤ 2 * t * ((3 / 2 : ℝ) ^ d - 1) by linarith
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hpow_ge : 0 ≤ (1 + t) ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have hstep1 : (1 + t) * ((1 + t) ^ d - 1) ≤ (3 / 2 : ℝ) * ((1 + t) ^ d - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hpow_ge
    have hstep2 : (3 / 2 : ℝ) * ((1 + t) ^ d - 1) ≤
        (3 / 2 : ℝ) * (2 * t * ((3 / 2 : ℝ) ^ d - 1)) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    calc (1 + t) ^ (d + 1) - 1
        = (1 + t) * ((1 + t) ^ d - 1) + t := by ring
      _ ≤ (3 / 2 : ℝ) * (2 * t * ((3 / 2 : ℝ) ^ d - 1)) + t := by linarith
      _ = 2 * t * ((3 / 2 : ℝ) ^ (d + 1) - 1) := by ring

private lemma inv_pi_pow_add_three_halves_pow_le {d m : ℕ} (hm₁ : 1 ≤ m) (hmd : m ≤ d) :
    (1 / Real.pi) ^ m + (3 / 2 : ℝ) ^ (d - m) * (1 / 4 : ℝ) ^ m ≤ (3 / 2 : ℝ) ^ d := by
  have hpi_inv : 1 / Real.pi ≤ 1 / 2 := one_div_le_one_div_of_le two_pos Real.two_le_pi
  have h1 : (1 / Real.pi) ^ m ≤ 1 / 2 :=
    (pow_le_pow_left₀ (by positivity) hpi_inv m).trans
      ((pow_le_pow_of_le_one (by positivity) (by norm_num) hm₁).trans_eq (pow_one _))
  have h2 : (1 / 4 : ℝ) ^ m ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hm₁).trans_eq (pow_one _)
  have h3 : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ m :=
    (pow_one (3 / 2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hm₁)
  have h4 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (d - m) := one_le_pow₀ (by norm_num)
  calc (1 / Real.pi) ^ m + (3 / 2 : ℝ) ^ (d - m) * (1 / 4 : ℝ) ^ m
      ≤ (3 / 2 : ℝ) ^ (d - m) * (1 / Real.pi) ^ m + (3 / 2 : ℝ) ^ (d - m) * (1 / 4 : ℝ) ^ m :=
        add_le_add (le_mul_of_one_le_left (by positivity) h4) le_rfl
    _ = (3 / 2 : ℝ) ^ (d - m) * ((1 / Real.pi) ^ m + (1 / 4 : ℝ) ^ m) := by ring
    _ ≤ (3 / 2 : ℝ) ^ (d - m) * (3 / 2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (3 / 2 : ℝ) ^ d := by rw [← pow_add, Nat.sub_add_cancel hmd]

/-- **Local Multidimensional Erdős–Turán–Koksma–Szüsz Inequality** (Cochrane; Drmota–Tichy): for
every $d, N, K \in \mathbb{N}$, every $N$-point configuration $X$ in $\mathbb{R}^d$, and every
axis-aligned box $[a, b) \subseteq [0, 1)^d$ ($a, b \in [0, 1]^d$, $a \le b$), the unnormalized
local discrepancy of the fractional-part configuration $\{X\}$ satisfies
$|\Delta(\{X\}, [a, b))| \le (3/2)^d \bigl(2 N / (K + 1) +
\sum_{h \in \Lambda_d(K)} R(h)^{-1} |\sum_{n=0}^{N-1} \mathrm{e}(h \cdot X_n)|\bigr)$. -/
theorem abs_localDiscrepancy_fract_axisBox_le_cochrane {d N : ℕ} (X : Fin N → Fin d → ℝ)
    {a b : Fin d → ℝ} (ha : a ∈ Set.Icc (0 : Fin d → ℝ) 1) (hb : b ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hab : ∀ i, a i ≤ b i) (K : ℕ) :
    |localDiscrepancy (fun n i ↦ Int.fract (X n i)) (axisBox a b)| ≤
      (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ erdosTuranFreqFinset d K, (1 / (erdosTuranWeight k : ℝ)) *
          ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) := by
  let P : Fin N → Fin d → ℝ := fun n i ↦ Int.fract (X n i)
  rcases eq_or_ne K 0 with rfl | hK_ne
  · rw [erdosTuranFreqFinset_zero_right, Finset.sum_empty, add_zero, Nat.cast_zero, zero_add,
      div_one]
    have hvol : volume.real (axisBox a b) ≤ 1 := by
      rw [volume_real_axisBox hab]
      exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hab i)) fun i _ ↦ by
        have ha0 : 0 ≤ a i := ha.1 i
        have hb1 : b i ≤ 1 := hb.2 i
        linarith
    have hloc : |localDiscrepancy P (axisBox a b)| ≤ (N : ℝ) := abs_localDiscrepancy_le P hvol
    have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK_ne
  let c : Fin d → ℝ := fun i ↦ (a i + b i) / 2
  let δ : Fin d → ℝ := fun i ↦ (b i - a i) / 2
  have hδ₀ (i : Fin d) : 0 ≤ δ i := by dsimp [δ]; linarith [hab i]
  have h2δ_le (i : Fin d) : 2 * δ i ≤ 1 := by
    have ha0 : 0 ≤ a i := ha.1 i
    have hb1 : b i ≤ 1 := hb.2 i
    dsimp [δ]; linarith
  let w : Fin d → ℝ → ℝ := fun i y ↦ (Set.Ico (a i) (b i)).indicator (1 : ℝ → ℝ) (Int.fract y)
  let f : Fin d → ℝ → ℝ := fun i y ↦
    2 * δ i - CircleMethod.vaalerSawtoothDiff K (δ i) (y - c i)
  let h : Fin d → ℝ → ℝ := fun i y ↦ CircleMethod.vaalerErrorSum K (δ i) (y - c i)
  have htel (n : Fin N) :
      |(∏ i : Fin d, w i (X n i)) - ∏ i : Fin d, f i (X n i)| ≤
        (∏ i : Fin d, (1 + h i (X n i))) - 1 :=
    abs_prod_sub_prod_le_prod_one_add_sub_one Finset.univ (fun i ↦ w i (X n i))
      (fun i ↦ f i (X n i)) (fun i ↦ h i (X n i))
      (fun i _ ↦ by dsimp [w]; by_cases hm : Int.fract (X n i) ∈ Set.Ico (a i) (b i) <;> simp [hm])
      (fun i _ ↦ CircleMethod.vaalerErrorSum_nonneg K (δ i) (X n i - c i))
      (fun i _ ↦ abs_fract_indicator_Ico_sub_vaaler_le K (ha.1 i) (hab i) (hb.2 i) (X n i))
  have hcnt : (pointCount P (axisBox a b) : ℝ) = ∑ n : Fin N, ∏ i : Fin d, w i (X n i) := by
    rw [cast_pointCount_eq_sum_indicator, axisBox_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hm : P n ∈ Set.pi Set.univ (fun i ↦ Set.Ico (a i) (b i))
    · rw [Set.indicator_of_mem hm, Pi.one_apply]
      exact (Finset.prod_eq_one fun i _ ↦ by
        dsimp [w]; rw [Set.indicator_of_mem (hm i (Set.mem_univ i)), Pi.one_apply]).symm
    · rw [Set.indicator_of_notMem hm]
      obtain ⟨i, hi⟩ : ∃ i, P n i ∉ Set.Ico (a i) (b i) := by simpa [Set.mem_pi] using hm
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm
  have hvol : volume.real (axisBox a b) = ∏ i : Fin d, (2 * δ i) := by
    rw [volume_real_axisBox hab]
    exact Finset.prod_congr rfl fun i _ ↦ by dsimp [δ]; ring
  have hdecomp : |localDiscrepancy P (axisBox a b)| ≤
      |(∑ n : Fin N, ∏ i : Fin d, f i (X n i)) - (N : ℝ) * ∏ i : Fin d, (2 * δ i)| +
        ∑ n : Fin N, ((∏ i : Fin d, (1 + h i (X n i))) - 1) := by
    rw [localDiscrepancy_def, hcnt, hvol,
      show (∑ n : Fin N, ∏ i : Fin d, w i (X n i)) - (N : ℝ) * ∏ i : Fin d, (2 * δ i) =
        ((∑ n : Fin N, ∏ i : Fin d, f i (X n i)) - (N : ℝ) * ∏ i : Fin d, (2 * δ i)) +
          ∑ n : Fin N, ((∏ i : Fin d, w i (X n i)) - ∏ i : Fin d, f i (X n i)) by
        rw [Finset.sum_sub_distrib]; ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ htel n)))
  let α : Fin d → ℤ → ℂ := fun i m ↦
    if m = 0 then ((2 * δ i : ℝ) : ℂ)
    else -CircleMethod.vaalerDiffCoeff K (δ i) m * CircleMethod.stdExp (-((m : ℝ) * c i))
  let β : Fin d → ℤ → ℂ := fun i m ↦
    if m = 0 then ((1 + 1 / ((K : ℝ) + 1) : ℝ) : ℂ)
    else CircleMethod.vaalerErrorSumCoeff K (δ i) m * CircleMethod.stdExp (-((m : ℝ) * c i))
  have hα_exp (i : Fin d) (y : ℝ) : (f i y : ℂ) =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K, α i m * CircleMethod.stdExp ((m : ℝ) * y) := by
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0_mem]
    dsimp only [f]
    rw [Complex.ofReal_sub, CircleMethod.vaalerSawtoothDiff_eq_sum_stdExp, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · simp [α]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : m ≠ 0 := (Finset.mem_erase.mp hm).1
      simp only [α, hne, ↓reduceIte]
      rw [show (m : ℝ) * (y - c i) = -((m : ℝ) * c i) + (m : ℝ) * y by ring,
        CircleMethod.stdExp_add]
      ring
  have hβ_exp (i : Fin d) (y : ℝ) : ((1 + h i y : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K, β i m * CircleMethod.stdExp ((m : ℝ) * y) := by
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0_mem]
    dsimp only [h]
    rw [Complex.ofReal_add, Complex.ofReal_one, CircleMethod.vaalerErrorSum_eq_sum_stdExp,
      ← Finset.add_sum_erase (Finset.Icc (-(K : ℤ)) K) _ h0_mem, ← add_assoc]
    congr 1
    · simp [β]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : m ≠ 0 := (Finset.mem_erase.mp hm).1
      simp only [β, hne, ↓reduceIte]
      rw [show (m : ℝ) * (y - c i) = -((m : ℝ) * c i) + (m : ℝ) * y by ring,
        CircleMethod.stdExp_add]
      ring
  have hF_bound :
      |(∑ n : Fin N, ∏ i : Fin d, f i (X n i)) - (N : ℝ) * ∏ i : Fin d, (2 * δ i)| ≤
        ∑ k ∈ erdosTuranFreqFinset d K, (∏ i : Fin d, ‖α i (k i)‖) *
          ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖ := by
    have hnorm : |(∑ n : Fin N, ∏ i : Fin d, f i (X n i)) - (N : ℝ) * ∏ i : Fin d, (2 * δ i)| =
        ‖(∑ n : Fin N, ∏ i : Fin d,
            ∑ m ∈ Finset.Icc (-(K : ℤ)) K, α i m * CircleMethod.stdExp ((m : ℝ) * X n i)) -
          (N : ℂ) * ∏ i : Fin d, α i 0‖ := by
      simp_rw [← hα_exp, ← Complex.ofReal_prod, ← Complex.ofReal_sum]
      have h0 : ∏ i : Fin d, α i 0 = ((∏ i : Fin d, (2 * δ i) : ℝ) : ℂ) := by simp [α]
      rw [h0, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact norm_sum_sub_zero_freq_le K α X
  have hH_bound :
      ∑ n : Fin N, ((∏ i : Fin d, (1 + h i (X n i))) - 1) ≤
        (N : ℝ) * ((1 + 1 / ((K : ℝ) + 1)) ^ d - 1) +
          ∑ k ∈ erdosTuranFreqFinset d K, (∏ i : Fin d, ‖β i (k i)‖) *
            ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖ := by
    have hsplit : ∑ n : Fin N, ((∏ i : Fin d, (1 + h i (X n i))) - 1) =
        (N : ℝ) * ((1 + 1 / ((K : ℝ) + 1)) ^ d - 1) +
          ((∑ n : Fin N, ∏ i : Fin d, (1 + h i (X n i))) -
            (N : ℝ) * (1 + 1 / ((K : ℝ) + 1)) ^ d) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [hsplit]
    refine add_le_add le_rfl ((le_abs_self _).trans ?_)
    have hnorm : |(∑ n : Fin N, ∏ i : Fin d, (1 + h i (X n i))) -
          (N : ℝ) * (1 + 1 / ((K : ℝ) + 1)) ^ d| =
        ‖(∑ n : Fin N, ∏ i : Fin d,
            ∑ m ∈ Finset.Icc (-(K : ℤ)) K, β i m * CircleMethod.stdExp ((m : ℝ) * X n i)) -
          (N : ℂ) * ∏ i : Fin d, β i 0‖ := by
      simp_rw [← hβ_exp, ← Complex.ofReal_prod, ← Complex.ofReal_sum]
      have h0 : ∏ i : Fin d, β i 0 = (((1 + 1 / ((K : ℝ) + 1)) ^ d : ℝ) : ℂ) := by
        simp [β, Complex.ofReal_pow]
      rw [h0, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact norm_sum_sub_zero_freq_le K β X
  have ht_half : 1 / ((K : ℝ) + 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK1])
  have hzero_term :
      (N : ℝ) * ((1 + 1 / ((K : ℝ) + 1)) ^ d - 1) ≤
        (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1)) := by
    have hpow := one_add_pow_sub_one_le d (by positivity) ht_half
    exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg N)).trans_eq (by ring)
  have hfreq_term (k : Fin d → ℤ) (hk : k ∈ erdosTuranFreqFinset d K) :
      ∏ i : Fin d, ‖α i (k i)‖ + ∏ i : Fin d, ‖β i (k i)‖ ≤
        (3 / 2 : ℝ) ^ d * (1 / (erdosTuranWeight k : ℝ)) := by
    let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ k i ≠ 0
    have hm_pos : 1 ≤ S.card := by
      obtain ⟨hne, _⟩ := mem_erdosTuranFreqFinset.mp hk
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hm_le : S.card ≤ d := by simpa using Finset.card_le_univ S
    have hα_prod :
        ∏ i : Fin d, ‖α i (k i)‖ ≤ (1 / Real.pi) ^ S.card / (erdosTuranWeight k : ℝ) := by
      have hp := prod_le_pow_div_erdosTuranWeight k (fun i ↦ ‖α i (k i)‖) (c₀ := 1)
        (c₁ := 1 / Real.pi) (fun _ ↦ norm_nonneg _) (by positivity)
        (fun i hz ↦ by
          simp only [α, hz, ↓reduceIte]
          rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg zero_le_two (hδ₀ i))]
          exact h2δ_le i)
        (fun i hne ↦ by
          simp only [α, hne, ↓reduceIte, norm_mul, norm_neg, CircleMethod.norm_stdExp, mul_one]
          exact (CircleMethod.norm_vaalerDiffCoeff_le K (hδ₀ i) hne).trans
            ((min_le_right _ _).trans_eq (by ring)))
      simpa [S] using hp
    have hβ_prod : ∏ i : Fin d, ‖β i (k i)‖ ≤
        (3 / 2 : ℝ) ^ (d - S.card) * (1 / 4 : ℝ) ^ S.card / (erdosTuranWeight k : ℝ) :=
      prod_le_pow_div_erdosTuranWeight k (fun i ↦ ‖β i (k i)‖) (c₀ := 3 / 2) (c₁ := 1 / 4)
        (fun _ ↦ norm_nonneg _) (by positivity)
        (fun i hz ↦ by
          simp only [β, hz, ↓reduceIte]
          rw [Complex.norm_real,
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 1 / ((K : ℝ) + 1))]
          linarith)
        (fun i hne ↦ by
          simp only [β, hne, ↓reduceIte, norm_mul, CircleMethod.norm_stdExp, mul_one]
          exact (norm_vaalerErrorSumCoeff_le_inv_four_mul_abs K (δ i) hne).trans_eq (by ring))
    have hwt_nn : (0 : ℝ) ≤ (erdosTuranWeight k : ℝ) := Nat.cast_nonneg _
    calc ∏ i : Fin d, ‖α i (k i)‖ + ∏ i : Fin d, ‖β i (k i)‖
        ≤ ((1 / Real.pi) ^ S.card + (3 / 2 : ℝ) ^ (d - S.card) * (1 / 4 : ℝ) ^ S.card) /
            (erdosTuranWeight k : ℝ) := by
          rw [add_div]
          exact add_le_add hα_prod hβ_prod
      _ ≤ (3 / 2 : ℝ) ^ d / (erdosTuranWeight k : ℝ) :=
          div_le_div_of_nonneg_right (inv_pi_pow_add_three_halves_pow_le hm_pos hm_le) hwt_nn
      _ = (3 / 2 : ℝ) ^ d * (1 / (erdosTuranWeight k : ℝ)) := by ring
  calc |localDiscrepancy P (axisBox a b)|
      ≤ (N : ℝ) * ((1 + 1 / ((K : ℝ) + 1)) ^ d - 1) +
          ∑ k ∈ erdosTuranFreqFinset d K, (∏ i : Fin d, ‖α i (k i)‖ + ∏ i : Fin d, ‖β i (k i)‖) *
            ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖ := by
        refine hdecomp.trans ((add_le_add hF_bound hH_bound).trans_eq ?_)
        rw [add_left_comm, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1)) +
          ∑ k ∈ erdosTuranFreqFinset d K,
            ((3 / 2 : ℝ) ^ d * (1 / (erdosTuranWeight k : ℝ))) *
              ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖ :=
        add_le_add hzero_term (Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_right (hfreq_term k hk) (norm_nonneg _))
    _ = (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1) +
          ∑ k ∈ erdosTuranFreqFinset d K, (1 / (erdosTuranWeight k : ℝ)) *
            ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma fract_sub_mem_Ico_iff_fract_mem_periodicIco {x y : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) (u : ℝ) :
    Int.fract (u - x) ∈ Set.Ico (0 : ℝ) (if x < y then y - x else 1 - (x - y)) ↔
      Int.fract u ∈ periodicIco x y := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  set p : ℝ := Int.fract u
  have hp0 : 0 ≤ p := Int.fract_nonneg u
  have hp1 : p < 1 := Int.fract_lt_one u
  have hfr : Int.fract (u - x) = Int.fract (p - x) := by
    rw [show u - x = (p - x) + (⌊u⌋ : ℤ) by linarith [Int.fract_add_floor u],
      Int.fract_add_intCast]
  rw [hfr]
  by_cases hxp : x ≤ p
  · have hpx : Int.fract (p - x) = p - x :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hpx, periodicIco_def]
    split_ifs with hxy
    · simp only [Set.mem_Ico]
      exact ⟨fun h ↦ ⟨hxp, by linarith [h.2]⟩, fun h ↦ ⟨by linarith, by linarith [h.2]⟩⟩
    · simp only [Set.mem_Ico, Set.mem_union]
      exact ⟨fun _ ↦ Or.inl ⟨hxp, hp1⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  · push Not at hxp
    have hpx : Int.fract (p - x) = p - x + 1 := by
      rw [← Int.fract_add_one]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hpx, periodicIco_def]
    split_ifs with hxy
    · simp only [Set.mem_Ico]
      exact ⟨fun h ↦ False.elim (by linarith [h.2]), fun h ↦ False.elim (by linarith [h.1])⟩
    · simp only [Set.mem_Ico, Set.mem_union]
      exact ⟨fun h ↦ Or.inr ⟨hp0, by linarith [h.2]⟩,
        fun h ↦ h.elim (fun h1 ↦ False.elim (by linarith [h1.1]))
          (fun h2 ↦ ⟨by linarith, by linarith [h2.2]⟩)⟩

/-- **Unnormalized Multidimensional Erdős–Turán–Koksma–Szüsz Inequality (Periodic Discrepancy)**
with Cochrane's constant $(3/2)^d$. -/
theorem linfPeriodicDiscrepancy_fract_le_cochrane {d N : ℕ} (X : Fin N → Fin d → ℝ) (K : ℕ) :
    linfPeriodicDiscrepancy (fun n i ↦ Int.fract (X n i)) ≤
      (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ erdosTuranFreqFinset d K, (1 / (erdosTuranWeight k : ℝ)) *
          ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) := by
  let P : Fin N → Fin d → ℝ := fun n i ↦ Int.fract (X n i)
  rw [linfPeriodicDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (periodicBox 0 0)|, 0, zero_mem_unitCube d, 0,
    zero_mem_unitCube d, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  let X' : Fin N → Fin d → ℝ := fun n i ↦ X n i - x i
  let P' : Fin N → Fin d → ℝ := fun n i ↦ Int.fract (X' n i)
  let t : Fin d → ℝ := fun i ↦ if x i < y i then y i - x i else 1 - (x i - y i)
  have ht_mem : t ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    · have hxi := mem_unitCube.mp hx i
      have hyi := mem_unitCube.mp hy i
      simp only [Pi.zero_apply, Pi.one_apply, t]
      split_ifs <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
  have hcnt : pointCount P (periodicBox x y) = pointCount P' (axisBox 0 t) := by
    apply Nat.cast_injective (R := ℝ)
    rw [cast_pointCount_eq_sum_indicator, cast_pointCount_eq_sum_indicator]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hiff : P' n ∈ axisBox 0 t ↔ P n ∈ periodicBox x y := by
      simp only [mem_axisBox, mem_periodicBox, Pi.zero_apply, P', P, X', t]
      exact forall_congr' fun i ↦
        fract_sub_mem_Ico_iff_fract_mem_periodicIco
          (mem_unitCube.mp hx i) (mem_unitCube.mp hy i) (X n i)
    by_cases hn : P n ∈ periodicBox x y
    · rw [Set.indicator_of_mem hn, Set.indicator_of_mem (hiff.mpr hn), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem (hiff.not.mpr hn)]
  have hvol : volume.real (periodicBox x y) = volume.real (axisBox 0 t) := by
    rw [volume_real_periodicBox hx hy, volume_real_axisBox_zero fun i ↦ ht_mem.1 i]
  have hloc : localDiscrepancy P (periodicBox x y) = localDiscrepancy P' (axisBox 0 t) := by
    rw [localDiscrepancy_def, localDiscrepancy_def, hcnt, hvol]
  have hnorm_shift (k : Fin d → ℤ) :
      ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X' n i)‖ =
        ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖ := by
    have hfac :
        (∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X' n i)) =
          CircleMethod.stdExp (-∑ i : Fin d, (k i : ℝ) * x i) *
            ∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← CircleMethod.stdExp_add]
      congr 1
      dsimp only [X']
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hfac, norm_mul, CircleMethod.norm_stdExp, one_mul]
  rw [hloc]
  simpa only [P', hnorm_shift] using abs_localDiscrepancy_fract_axisBox_le_cochrane X'
    ⟨le_rfl, fun _ ↦ zero_le_one⟩ ht_mem ht_mem.1 K

/-- **Multidimensional Erdős–Turán–Koksma–Szüsz Inequality** (unnormalized extreme $L_\infty$
discrepancy; Cochrane, Drmota–Tichy). -/
theorem linfExtremeDiscrepancy_fract_le_cochrane {d N : ℕ} (X : Fin N → Fin d → ℝ) (K : ℕ) :
    linfExtremeDiscrepancy (fun n i ↦ Int.fract (X n i)) ≤
      (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ erdosTuranFreqFinset d K, (1 / (erdosTuranWeight k : ℝ)) *
          ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) :=
  (linfExtremeDiscrepancy_le_linfPeriodicDiscrepancy _).trans
    (linfPeriodicDiscrepancy_fract_le_cochrane X K)

/-- Unnormalized $L_\infty$ star discrepancy specialization of the multidimensional
Erdős–Turán–Koksma–Szüsz inequality with Cochrane's constant $(3/2)^d$. -/
theorem linfStarDiscrepancy_fract_le_cochrane {d N : ℕ} (X : Fin N → Fin d → ℝ) (K : ℕ) :
    linfStarDiscrepancy (fun n i ↦ Int.fract (X n i)) ≤
      (3 / 2 : ℝ) ^ d * (2 * (N : ℝ) / ((K : ℝ) + 1) +
        ∑ k ∈ erdosTuranFreqFinset d K, (1 / (erdosTuranWeight k : ℝ)) *
          ‖∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) :=
  (linfStarDiscrepancy_le_extreme _).trans (linfExtremeDiscrepancy_fract_le_cochrane X K)

/-- **Normalized Multidimensional Erdős–Turán–Koksma–Szüsz Inequality** (Cochrane, Drmota–Tichy):
for $N \ge 1$, dividing by $N$ bounds $D_N(\{X\}) / N$. -/
theorem linfExtremeDiscrepancy_fract_div_le_cochrane {d N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Fin d → ℝ) (K : ℕ) :
    linfExtremeDiscrepancy (fun n i ↦ Int.fract (X n i)) / (N : ℝ) ≤
      (3 / 2 : ℝ) ^ d * (2 / ((K : ℝ) + 1) +
        ∑ k ∈ erdosTuranFreqFinset d K, (1 / (erdosTuranWeight k : ℝ)) *
          ‖(1 / (N : ℂ)) *
            ∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (div_le_iff₀ hN_pos).mpr ((linfExtremeDiscrepancy_fract_le_cochrane X K).trans_eq ?_)
  rw [mul_assoc ((3 / 2 : ℝ) ^ d)]
  congr 1
  rw [add_mul, Finset.sum_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    field_simp [hN_pos.ne']

/-- Normalized $L_\infty$ star discrepancy specialization of the multidimensional
Erdős–Turán–Koksma–Szüsz inequality for $N \ge 1$. -/
theorem linfStarDiscrepancy_fract_div_le_cochrane {d N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Fin d → ℝ) (K : ℕ) :
    linfStarDiscrepancy (fun n i ↦ Int.fract (X n i)) / (N : ℝ) ≤
      (3 / 2 : ℝ) ^ d * (2 / ((K : ℝ) + 1) +
        ∑ k ∈ erdosTuranFreqFinset d K, (1 / (erdosTuranWeight k : ℝ)) *
          ‖(1 / (N : ℂ)) *
            ∑ n : Fin N, CircleMethod.stdExp (∑ i : Fin d, (k i : ℝ) * X n i)‖) :=
  (div_le_div_of_nonneg_right (linfStarDiscrepancy_le_extreme _) (Nat.cast_nonneg N)).trans
    (linfExtremeDiscrepancy_fract_div_le_cochrane hN X K)

/-- **Unnormalized Multidimensional Erdős–Turán–Koksma Inequality (Periodic Discrepancy)**:
for every $d, m \in \mathbb{N}$, $N \ge 1$, and $z : \mathrm{Fin}\,m \to \mathrm{Fin}\,d \to
\mathbb{R}$, the periodic $L_\infty$ discrepancy $D_m^{\mathrm{per}}(\{\mathcal{Z}\})$ obeys the
Erdős–Turán–Koksma bound with constant `erdosTuranConst d`. -/
theorem linfPeriodicDiscrepancy_fract_le_erdos_turan_koksma {d m N : ℕ} (hN : 1 ≤ N)
    (z : Fin m → Fin d → ℝ) :
    linfPeriodicDiscrepancy (fun j : Fin m ↦ fun i : Fin d ↦ Int.fract (z j i)) ≤
      erdosTuranConst d * ((m : ℝ) / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) := by
  cases d with
  | zero =>
    let P : Fin m → Fin 0 → ℝ := fun j i ↦ Int.fract (z j i)
    have hzero : linfPeriodicDiscrepancy P = 0 := by
      refine le_antisymm ?_ (linfPeriodicDiscrepancy_nonneg P)
      rw [linfPeriodicDiscrepancy_def]
      refine csSup_le ⟨|localDiscrepancy P (periodicBox 0 0)|, 0, zero_mem_unitCube 0, 0,
        zero_mem_unitCube 0, rfl⟩ ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hbox : periodicBox x y = Set.univ := by ext u; simp [mem_periodicBox]
      have hcnt : pointCount P (periodicBox x y) = m := by
        rw [hbox, pointCount_eq_card_filter]; simp
      have hvol : volume.real (periodicBox x y) = 1 := by
        rw [volume_real_periodicBox hx hy]; simp
      rw [localDiscrepancy_def, hcnt, hvol, mul_one, sub_self, abs_zero]
    rw [hzero]
    exact mul_nonneg (erdosTuranConst_pos 0).le (add_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity))
  | succ d =>
    have hcoch := linfPeriodicDiscrepancy_fract_le_cochrane z N
    set S : ℝ := ∑ h ∈ erdosTuranFreqFinset (d + 1) N, (1 / (erdosTuranWeight h : ℝ)) *
      ‖∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin (d + 1), (h i : ℝ) * z j i)‖
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hpow : (3 / 2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (d + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (d + 1)
    have hd2 : (2 : ℝ) ≤ ((d + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 d
    have hd1 : (1 : ℝ) ≤ ((d + 1 + 1 : ℕ) : ℝ) := by linarith
    have hc_le : (3 / 2 : ℝ) ^ (d + 1) ≤ erdosTuranConst (d + 1) := by
      rw [erdosTuranConst_def]
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (d + 1)]
    have hc2_le : (3 / 2 : ℝ) ^ (d + 1) * 2 ≤ erdosTuranConst (d + 1) := by
      rw [erdosTuranConst_def]
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (d + 1)]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hm_le : (m : ℝ) / ((N : ℝ) + 1) ≤ (m : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg m) hN_pos (by linarith)
    refine hcoch.trans ?_
    calc (3 / 2 : ℝ) ^ (d + 1) * (2 * (m : ℝ) / ((N : ℝ) + 1) + S)
        = ((3 / 2 : ℝ) ^ (d + 1) * 2) * ((m : ℝ) / ((N : ℝ) + 1)) +
            (3 / 2 : ℝ) ^ (d + 1) * S := by ring
      _ ≤ erdosTuranConst (d + 1) * ((m : ℝ) / (N : ℝ)) + erdosTuranConst (d + 1) * S :=
          add_le_add (mul_le_mul hc2_le hm_le (by positivity) (erdosTuranConst_pos (d + 1)).le)
            (mul_le_mul_of_nonneg_right hc_le hS_nn)
      _ = erdosTuranConst (d + 1) * ((m : ℝ) / (N : ℝ) + S) := by ring

/-- **Unnormalized Multidimensional Erdős–Turán–Koksma Inequality (Extreme Discrepancy)**:
for every $d, m \in \mathbb{N}$, $N \ge 1$, and $z : \mathrm{Fin}\,m \to \mathrm{Fin}\,d \to
\mathbb{R}$, the extreme discrepancy $D_m(\{\mathcal{Z}\})$ obeys the Erdős–Turán–Koksma bound
with constant `erdosTuranConst d`. -/
theorem linfExtremeDiscrepancy_fract_le_erdos_turan_koksma {d m N : ℕ} (hN : 1 ≤ N)
    (z : Fin m → Fin d → ℝ) :
    linfExtremeDiscrepancy (fun j : Fin m ↦ fun i : Fin d ↦ Int.fract (z j i)) ≤
      erdosTuranConst d * ((m : ℝ) / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) :=
  (linfExtremeDiscrepancy_le_linfPeriodicDiscrepancy _).trans
    (linfPeriodicDiscrepancy_fract_le_erdos_turan_koksma hN z)

/-- **Unnormalized Multidimensional Erdős–Turán–Koksma Inequality (Star Discrepancy)**:
for every $d, m \in \mathbb{N}$, $N \ge 1$, and $z : \mathrm{Fin}\,m \to \mathrm{Fin}\,d \to
\mathbb{R}$, the unnormalized $L_\infty$ star discrepancy satisfies the Erdős–Turán–Koksma bound
with constant `erdosTuranConst d`. -/
theorem linfStarDiscrepancy_fract_le_erdos_turan_koksma {d m N : ℕ} (hN : 1 ≤ N)
    (z : Fin m → Fin d → ℝ) :
    linfStarDiscrepancy (fun j : Fin m ↦ fun i : Fin d ↦ Int.fract (z j i)) ≤
      erdosTuranConst d * ((m : ℝ) / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) :=
  (linfStarDiscrepancy_le_extreme _).trans
    (linfExtremeDiscrepancy_fract_le_erdos_turan_koksma hN z)

private lemma sum_fin_eq_sum_Icc_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∑ k : Fin m, f (k.val + 1)) = ∑ j ∈ Finset.Icc 1 m, f j := by
  refine Finset.sum_bij (fun (k : Fin m) _ ↦ k.val + 1)
    (fun k _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ?_)
    (fun _ _ ↦ rfl)
  rw [Finset.mem_Icc] at hj
  exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

/-- **Normalized Multidimensional Erdős–Turán–Koksma Inequality (Periodic Sequence Discrepancy)**:
for $m \ge 1$, $N \ge 1$, and any sequence $z : \mathbb{N} \to \mathrm{Fin}\,d \to \mathbb{R}$. -/
theorem seqPeriodicDiscrepancy_fract_le_erdos_turan_koksma {d m N : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (z : ℕ → Fin d → ℝ) :
    seqPeriodicDiscrepancy (fun j i ↦ Int.fract (z j i)) m ≤
      erdosTuranConst d * (1 / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖(1 / (m : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 m,
                CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [seqPeriodicDiscrepancy_def]
  have hunnorm := linfPeriodicDiscrepancy_fract_le_erdos_turan_koksma hN
    (fun k : Fin m ↦ z (k.val + 1))
  have hdiv := div_le_div_of_nonneg_right hunnorm hm_pos.le
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, add_div, div_right_comm, div_self hm_pos.ne', Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [sum_fin_eq_sum_Icc_succ m (fun n ↦ CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z n i)),
    norm_mul, Complex.norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg hm_pos.le]
  ring

/-- **Normalized Multidimensional Erdős–Turán–Koksma Inequality (Extreme Sequence Discrepancy)**:
for $m \ge 1$, $N \ge 1$, and any sequence $z : \mathbb{N} \to \mathrm{Fin}\,d \to \mathbb{R}$. -/
theorem seqExtremeDiscrepancy_fract_le_erdos_turan_koksma {d m N : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (z : ℕ → Fin d → ℝ) :
    seqExtremeDiscrepancy (fun j i ↦ Int.fract (z j i)) m ≤
      erdosTuranConst d * (1 / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖(1 / (m : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 m,
                CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) :=
  (seqExtremeDiscrepancy_le_periodic _ m).trans
    (seqPeriodicDiscrepancy_fract_le_erdos_turan_koksma hm hN z)

/-- **Normalized Multidimensional Erdős–Turán–Koksma Inequality (Star Sequence Discrepancy)**:
for $m \ge 1$, $N \ge 1$, and any sequence $z : \mathbb{N} \to \mathrm{Fin}\,d \to \mathbb{R}$. -/
theorem seqStarDiscrepancy_fract_le_erdos_turan_koksma {d m N : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (z : ℕ → Fin d → ℝ) :
    seqStarDiscrepancy (fun j i ↦ Int.fract (z j i)) m ≤
      erdosTuranConst d * (1 / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖(1 / (m : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 m,
                CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) :=
  (seqStarDiscrepancy_le_extreme _ m).trans
    (seqExtremeDiscrepancy_fract_le_erdos_turan_koksma hm hN z)

/-! ### 3. Box-Hitting Corollaries, Multidimensional Weyl Sufficiency, and Witnesses -/

/-- Quantitative box-hitting principle for arbitrary sequences: if $m \ge 1$, $x, y \in [0, 1]^d$
satisfy $x_i \le y_i$ for all $i$, and `seqExtremeDiscrepancy ω m` is strictly smaller than the box
volume $\prod_{i=1}^d (y_i - x_i)$, then some term $\omega_j$ ($1 \le j \le m$) lies in
`axisBox x y`. -/
theorem exists_mem_Icc_mem_axisBox_of_seqExtremeDiscrepancy_lt {d m : ℕ} (hm : 1 ≤ m)
    (ω : ℕ → Fin d → ℝ) {x y : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) (hy : ∀ i, y i ≤ 1)
    (hlt : seqExtremeDiscrepancy ω m < ∏ i : Fin d, (y i - x i)) :
    ∃ j ∈ Finset.Icc 1 m, ω j ∈ axisBox x y := by
  classical
  by_contra h
  push Not at h
  have hx_mem : x ∈ Set.Icc (0 : Fin d → ℝ) 1 := ⟨hx, fun i ↦ (hxy i).trans (hy i)⟩
  have hy_mem : y ∈ Set.Icc (0 : Fin d → ℝ) 1 := ⟨fun i ↦ (hx i).trans (hxy i), hy⟩
  have hfilt : ((Finset.Icc 1 m).filter fun j ↦ ω j ∈ axisBox x y) = ∅ :=
    Finset.filter_eq_empty_iff.mpr h
  have hle := abs_div_card_filter_axisBox_sub_volume_le_seqExtremeDiscrepancy ω hm hx_mem hy_mem hxy
  rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div, zero_sub, abs_neg,
    volume_real_axisBox hxy,
    abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hxy i))] at hle
  exact not_lt_of_ge hle hlt

/-- Quantitative box-hitting principle for fractional-part sequences from
`seqExtremeDiscrepancy`. -/
theorem exists_mem_Icc_fract_mem_axisBox_of_seqExtremeDiscrepancy_lt {d m : ℕ} (hm : 1 ≤ m)
    (z : ℕ → Fin d → ℝ) {x y : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) (hy : ∀ i, y i ≤ 1)
    (hlt : seqExtremeDiscrepancy (fun j i ↦ Int.fract (z j i)) m < ∏ i : Fin d, (y i - x i)) :
    ∃ j ∈ Finset.Icc 1 m, (fun i ↦ Int.fract (z j i)) ∈ axisBox x y :=
  exists_mem_Icc_mem_axisBox_of_seqExtremeDiscrepancy_lt hm (fun j i ↦ Int.fract (z j i))
    hx hxy hy hlt

/-- Direct Erdős–Turán–Koksma box-hitting corollary: if the normalized Erdős–Turán–Koksma upper
bound for $m \ge 1$ and $N \ge 1$ is strictly smaller than $\prod_{i=1}^d (y_i - x_i)$, then some
$j \in \{1, \dots, m\}$ satisfies $\{z_j\} \in [x, y)$. -/
theorem exists_mem_Icc_fract_mem_axisBox_of_erdos_turan_koksma_lt {d m N : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (z : ℕ → Fin d → ℝ) {x y : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) (hy : ∀ i, y i ≤ 1)
    (hlt : erdosTuranConst d * (1 / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖(1 / (m : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 m,
                CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) <
      ∏ i : Fin d, (y i - x i)) :
    ∃ j ∈ Finset.Icc 1 m, (fun i ↦ Int.fract (z j i)) ∈ axisBox x y :=
  exists_mem_Icc_fract_mem_axisBox_of_seqExtremeDiscrepancy_lt hm z hx hxy hy
    ((seqExtremeDiscrepancy_fract_le_erdos_turan_koksma hm hN z).trans_lt hlt)

/-- Quantitative periodic-box hitting principle for fractional-part sequences from
`seqPeriodicDiscrepancy`. -/
theorem exists_mem_Icc_fract_mem_periodicBox_of_seqPeriodicDiscrepancy_lt {d m : ℕ} (hm : 1 ≤ m)
    (z : ℕ → Fin d → ℝ) {x y : Fin d → ℝ} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d)
    (hlt : seqPeriodicDiscrepancy (fun j i ↦ Int.fract (z j i)) m <
      volume.real (periodicBox x y)) :
    ∃ j ∈ Finset.Icc 1 m, (fun i ↦ Int.fract (z j i)) ∈ periodicBox x y := by
  classical
  by_contra h
  push Not at h
  let ω : ℕ → Fin d → ℝ := fun j i ↦ Int.fract (z j i)
  have hfilt : ((Finset.Icc 1 m).filter fun j ↦ ω j ∈ periodicBox x y) = ∅ :=
    Finset.filter_eq_empty_iff.mpr h
  have hle := abs_div_card_filter_periodicBox_sub_volume_le_seqPeriodicDiscrepancy ω hm hx hy
  rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div, zero_sub, abs_neg,
    abs_of_nonneg measureReal_nonneg] at hle
  exact not_lt_of_ge hle hlt

/-- **Multidimensional Weyl Sufficiency Criterion**: if for every nonzero integer frequency vector
$\mathbf{h} \in \mathbb{Z}^d \setminus \{0\}$, the normalized Weyl exponential sums
$m^{-1} \sum_{j=1}^m e(\mathbf{h} \cdot \mathbf{z}_j)$ converge to $0$ as $m \to \infty$, then the
fractional-part sequence $j \mapsto \{z_j\}$ is uniformly distributed in $[0, 1]^d$. -/
theorem isUniformlyDistributedCube_fract_of_tendsto_stdExp {d : ℕ} (z : ℕ → Fin d → ℝ)
    (hw : ∀ h : Fin d → ℤ, h ≠ 0 →
      Filter.Tendsto
        (fun m : ℕ ↦ (1 / (m : ℝ) : ℂ) *
          ∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i))
        Filter.atTop (nhds 0)) :
    IsUniformlyDistributedCube (fun j i ↦ Int.fract (z j i)) := by
  let ω : ℕ → Fin d → ℝ := fun j i ↦ Int.fract (z j i)
  rw [isUniformlyDistributedCube_iff_tendsto_seqExtremeDiscrepancy, Metric.tendsto_atTop]
  intro ε hε
  have hC : 0 < erdosTuranConst d := erdosTuranConst_pos d
  let δ : ℝ := ε / (2 * erdosTuranConst d)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN1 : 1 ≤ N := by
    by_contra h0
    obtain rfl : N = 0 := by omega
    linarith [show (0 : ℝ) < 1 / δ by positivity]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hinvN : 1 / (N : ℝ) < δ :=
    (div_lt_iff₀ hNpos).mpr ((div_lt_iff₀ hδ).mp hN_gt |>.trans_eq (mul_comm _ _))
  have hsum_tendsto :
      Filter.Tendsto
        (fun m : ℕ ↦ ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖(1 / (m : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖)
        Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _h ∈ erdosTuranFreqFinset d N, (0 : ℝ) by simp]
    refine tendsto_finsetSum (erdosTuranFreqFinset d N) fun h hh ↦ ?_
    have hne : h ≠ 0 := (mem_erdosTuranFreqFinset.mp hh).1
    simpa using ((hw h hne).norm).const_mul (1 / (erdosTuranWeight h : ℝ))
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hsum_tendsto δ hδ
  refine ⟨max M₀ 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_right M₀ 1).trans hm
  have hm_sum := hM₀ m ((le_max_left M₀ 1).trans hm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (norm_nonneg _))] at hm_sum
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqExtremeDiscrepancy_nonneg ω m)]
  calc seqExtremeDiscrepancy ω m
      ≤ erdosTuranConst d * (1 / (N : ℝ) +
          ∑ h ∈ erdosTuranFreqFinset d N,
            (1 / (erdosTuranWeight h : ℝ)) *
              ‖(1 / (m : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) :=
        seqExtremeDiscrepancy_fract_le_erdos_turan_koksma hm1 hN1 z
    _ < erdosTuranConst d * (δ + δ) :=
        mul_lt_mul_of_pos_left (add_lt_add hinvN hm_sum) hC
    _ = ε := by
        dsimp only [δ]
        field_simp [hC.ne']
        ring

/-- Sharpness witness: for the constant zero sequence in dimension $d = 1$ and every prefix length
$m \ge 1$, the normalized star discrepancy equals $1$. -/
theorem seqStarDiscrepancy_const_zero_finOne {m : ℕ} (hm : 1 ≤ m) :
    seqStarDiscrepancy (fun _ (_ : Fin 1) ↦ (0 : ℝ)) m = 1 := by
  classical
  let ω : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  refine le_antisymm (seqStarDiscrepancy_le_one ω m) ?_
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (1 - seqStarDiscrepancy ω m) / 2
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hε1 : ε ≤ 1 := by
    have hnn := seqStarDiscrepancy_nonneg ω m
    dsimp [ε]; linarith
  let t : Fin 1 → ℝ := fun _ ↦ ε
  have ht : t ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := ⟨fun _ ↦ hε0.le, fun _ ↦ hε1⟩
  have hle := abs_div_card_filter_axisBox_zero_sub_volume_le_seqStarDiscrepancy ω hm ht
  have hmem (j : ℕ) : ω j ∈ axisBox 0 t :=
    mem_axisBox.mpr fun _ ↦ ⟨le_rfl, hε0⟩
  have hcard : ((Finset.Icc 1 m).filter fun j ↦ ω j ∈ axisBox 0 t).card = m := by
    rw [Finset.filter_true_of_mem fun j _ ↦ hmem j, Nat.card_Icc]; omega
  have hvol : volume.real (axisBox 0 t) = ε := by
    rw [volume_real_axisBox_zero fun _ ↦ hε0.le]; simp
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [hcard, div_self hm_ne, hvol, abs_of_nonneg (by linarith)] at hle
  dsimp [ε] at hle
  linarith

/-- Sharpness witness: for the constant zero sequence in dimension $d = 1$ and every $m \ge 1$,
`seqExtremeDiscrepancy` equals $1$. -/
theorem seqExtremeDiscrepancy_const_zero_finOne {m : ℕ} (hm : 1 ≤ m) :
    seqExtremeDiscrepancy (fun _ (_ : Fin 1) ↦ (0 : ℝ)) m = 1 :=
  le_antisymm (seqExtremeDiscrepancy_le_one _ m)
    ((seqStarDiscrepancy_const_zero_finOne hm).symm.trans_le (seqStarDiscrepancy_le_extreme _ m))

/-- Sharpness witness: for the constant zero sequence in dimension $d = 1$ and every $m \ge 1$,
`seqPeriodicDiscrepancy` equals $1$. -/
theorem seqPeriodicDiscrepancy_const_zero_finOne {m : ℕ} (hm : 1 ≤ m) :
    seqPeriodicDiscrepancy (fun _ (_ : Fin 1) ↦ (0 : ℝ)) m = 1 :=
  le_antisymm (seqPeriodicDiscrepancy_le_one _ m)
    ((seqExtremeDiscrepancy_const_zero_finOne hm).symm.trans_le
      (seqExtremeDiscrepancy_le_periodic _ m))

/-- Necessity of the exponential-sum term in Erdős–Turán–Koksma: at $d = 1, m = 1$, for every
cutoff $N \ge 5$, dropping the exponential-sum contribution strictly violates the discrepancy
inequality for $z \equiv 0$ since `erdosTuranConst 1 * (1 / N) = 4 / N < 1`. -/
theorem not_seqExtremeDiscrepancy_const_zero_le_const_div {N : ℕ} (hN : 5 ≤ N) :
    ¬ (seqExtremeDiscrepancy (fun _ (_ : Fin 1) ↦ Int.fract (0 : ℝ)) 1 ≤
        erdosTuranConst 1 * (1 / (N : ℝ))) := by
  rw [Int.fract_zero, seqExtremeDiscrepancy_const_zero_finOne le_rfl, erdosTuranConst_one]
  have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlt : (4 : ℝ) * (1 / (N : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  exact not_le_of_gt hlt

private lemma not_dvd_of_mem_erdosTuranFreqFinset_one_pred {p : ℕ} {h : Fin 1 → ℤ}
    (hh : h ∈ erdosTuranFreqFinset 1 (p - 1)) : ¬ ((p : ℤ) ∣ h 0) := by
  obtain ⟨hne, habs⟩ := mem_erdosTuranFreqFinset.mp hh
  have ha_ne : h 0 ≠ 0 :=
    fun h0 ↦ hne (funext fun i ↦ by rw [Subsingleton.elim i 0, h0, Pi.zero_apply])
  have ha_abs : (h 0).natAbs ≤ p - 1 := by
    have h1 : ((h 0).natAbs : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; exact habs 0
    exact_mod_cast h1
  exact fun hdvd ↦ by
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha_ne) (Int.natAbs_dvd_natAbs.mpr hdvd)
    omega

/-- Positive 1D benchmark: for every $p \ge 2$, the uniform $p$-grid sequence $z_j = (j / p)$ has
vanishing exponential sums for $1 \le |h| \le p - 1$, so Erdős–Turán–Koksma at $N = p - 1$ bounds
its normalized periodic discrepancy by `erdosTuranConst 1 / (p - 1) = 4 / (p - 1)`. -/
theorem seqPeriodicDiscrepancy_fract_div_natCast_le {p : ℕ} (hp : 2 ≤ p) :
    seqPeriodicDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) / (p : ℝ))) p ≤
      erdosTuranConst 1 / ((p - 1 : ℕ) : ℝ) := by
  have hp1 : 1 ≤ p := by omega
  have hetk := seqPeriodicDiscrepancy_fract_le_erdos_turan_koksma hp1 (by omega : 1 ≤ p - 1)
    (fun j (_ : Fin 1) ↦ (j : ℝ) / (p : ℝ))
  have hsum_zero :
      ∑ h ∈ erdosTuranFreqFinset 1 (p - 1),
        (1 / (erdosTuranWeight h : ℝ)) *
          ‖(1 / (p : ℝ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 p,
              CircleMethod.stdExp (∑ i : Fin 1, (h i : ℝ) * ((j : ℝ) / (p : ℝ)))‖ = 0 := by
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    have hexp :
        (∑ j ∈ Finset.Icc 1 p,
            CircleMethod.stdExp (∑ i : Fin 1, (h i : ℝ) * ((j : ℝ) / (p : ℝ)))) = 0 := by
      rw [show (∑ j ∈ Finset.Icc 1 p,
            CircleMethod.stdExp (∑ i : Fin 1, (h i : ℝ) * ((j : ℝ) / (p : ℝ)))) =
          ∑ j ∈ Finset.Icc 1 p, CircleMethod.stdExp (((j : ℝ) * (h 0 : ℝ)) / (p : ℝ)) from
        Finset.sum_congr rfl fun j _ ↦ congrArg CircleMethod.stdExp (by simp; ring)]
      simp only [CircleMethod.sum_Icc_stdExp_int_mul_div,
        not_dvd_of_mem_erdosTuranFreqFinset_one_pred hh, ↓reduceIte]
    rw [hexp, mul_zero, norm_zero, mul_zero]
  rw [hsum_zero, add_zero, mul_one_div] at hetk
  exact hetk

/-- Positive 1D benchmark for extreme discrepancy of the uniform $p$-grid ($p \ge 2$). -/
theorem seqExtremeDiscrepancy_fract_div_natCast_le {p : ℕ} (hp : 2 ≤ p) :
    seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) / (p : ℝ))) p ≤
      erdosTuranConst 1 / ((p - 1 : ℕ) : ℝ) :=
  (seqExtremeDiscrepancy_le_periodic _ p).trans (seqPeriodicDiscrepancy_fract_div_natCast_le hp)

/-- Positive 1D `Fin p` configuration benchmark: for $p \ge 2$, the $p$-point grid
$z_j = (j / p)_{j \in \mathrm{Fin}\,p}$ has normalized periodic $L_\infty$ discrepancy at most
`erdosTuranConst 1 / (p - 1)`. -/
theorem linfPeriodicDiscrepancy_fin_div_natCast_le {p : ℕ} (hp : 2 ≤ p) :
    linfPeriodicDiscrepancy
        (fun (j : Fin p) (_ : Fin 1) ↦ Int.fract ((j.val : ℝ) / (p : ℝ))) / (p : ℝ) ≤
      erdosTuranConst 1 / ((p - 1 : ℕ) : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hetk := linfPeriodicDiscrepancy_fract_le_erdos_turan_koksma (N := p - 1) (by omega)
    (fun (j : Fin p) (_ : Fin 1) ↦ (j.val : ℝ) / (p : ℝ))
  have hsum_zero :
      ∑ h ∈ erdosTuranFreqFinset 1 (p - 1),
        (1 / (erdosTuranWeight h : ℝ)) *
          ‖∑ j : Fin p,
            CircleMethod.stdExp (∑ i : Fin 1, (h i : ℝ) * ((j.val : ℝ) / (p : ℝ)))‖ = 0 := by
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    have hexp :
        (∑ j : Fin p,
            CircleMethod.stdExp (∑ i : Fin 1, (h i : ℝ) * ((j.val : ℝ) / (p : ℝ)))) = 0 := by
      rw [Fin.sum_univ_eq_sum_range
        (fun j : ℕ ↦ CircleMethod.stdExp (∑ i : Fin 1, (h i : ℝ) * ((j : ℝ) / (p : ℝ)))),
        show (∑ j ∈ Finset.range p,
            CircleMethod.stdExp (∑ i : Fin 1, (h i : ℝ) * ((j : ℝ) / (p : ℝ)))) =
          ∑ j ∈ Finset.range p, CircleMethod.stdExp (((j : ℝ) * (h 0 : ℝ)) / (p : ℝ)) from
        Finset.sum_congr rfl fun j _ ↦ congrArg CircleMethod.stdExp (by simp; ring)]
      simp only [CircleMethod.sum_range_stdExp_int_mul_div,
        not_dvd_of_mem_erdosTuranFreqFinset_one_pred hh, ↓reduceIte]
    rw [hexp, norm_zero, mul_zero]
  rw [hsum_zero, add_zero] at hetk
  exact (div_le_div_of_nonneg_right hetk hp_pos.le).trans_eq
    (by field_simp [hp_pos.ne'])

private lemma two_mul_abs_korobov_dot_le :
    ∀ (d N : ℕ) (h : Fin d → ℤ),
      (∀ i : Fin d, |h i| ≤ (N : ℤ)) →
      2 * |∑ i : Fin d, h i * ((2 * N + 1 : ℕ) : ℤ) ^ i.val| ≤
        ((2 * N + 1 : ℕ) : ℤ) ^ d - 1
  | 0, _, _, _ => by simp
  | d + 1, N, h, hh => by
    let B : ℤ := ((2 * N + 1 : ℕ) : ℤ)
    have hB_pos : 0 ≤ B := by dsimp [B]; positivity
    have hsplit : (∑ i : Fin (d + 1), h i * B ^ i.val) =
        h 0 + B * ∑ i : Fin d, h i.succ * B ^ i.val := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ']; ring
    have hih := two_mul_abs_korobov_dot_le d N (fun i ↦ h i.succ) (fun i ↦ hh i.succ)
    have htri : |h 0 + B * ∑ i : Fin d, h i.succ * B ^ i.val| ≤
        |h 0| + B * |∑ i : Fin d, h i.succ * B ^ i.val| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hB_pos])
    have hh0 : 2 * |h 0| ≤ B - 1 := by
      have := hh 0
      dsimp [B]; omega
    change 2 * |∑ i : Fin (d + 1), h i * B ^ i.val| ≤ B ^ (d + 1) - 1
    rw [hsplit, pow_succ']
    change 2 * |∑ i : Fin d, h i.succ * B ^ i.val| ≤ B ^ d - 1 at hih
    nlinarith

private lemma korobov_dot_ne_zero :
    ∀ (d N : ℕ) (h : Fin d → ℤ),
      h ≠ 0 → (∀ i : Fin d, |h i| ≤ (N : ℤ)) →
      ∑ i : Fin d, h i * ((2 * N + 1 : ℕ) : ℤ) ^ i.val ≠ 0
  | 0, _, h, hne, _ => (hne (Subsingleton.elim h 0)).elim
  | d + 1, N, h, hne, hh => by
    let B : ℤ := ((2 * N + 1 : ℕ) : ℤ)
    let A' : ℤ := ∑ i : Fin d, h i.succ * B ^ i.val
    have hsplit : (∑ i : Fin (d + 1), h i * B ^ i.val) = h 0 + B * A' := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ']; ring
    change ∑ i : Fin (d + 1), h i * B ^ i.val ≠ 0
    rw [hsplit]
    by_cases htail : (fun i : Fin d ↦ h i.succ) = 0
    · have hA'0 : A' = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hi : h i.succ = 0 := congrFun htail i
        rw [hi, zero_mul]
      rw [hA'0, mul_zero, add_zero]
      intro hh0
      apply hne
      ext i
      refine Fin.cases hh0 (fun j ↦ congrFun htail j) i
    · have hA'_ne : A' ≠ 0 := korobov_dot_ne_zero d N (fun i ↦ h i.succ) htail (fun i ↦ hh i.succ)
      have hA'_abs : 1 ≤ |A'| := Int.one_le_abs hA'_ne
      have hB_pos : 0 < B := by dsimp [B]; positivity
      have hBA' : B ≤ |B * A'| := by
        rw [abs_mul, abs_of_pos hB_pos]
        exact le_mul_of_one_le_right hB_pos.le hA'_abs
      have hh0 : |h 0| < B := by
        have := hh 0
        dsimp [B]; omega
      intro hsum0
      have heq : B * A' = -h 0 := by linarith
      rw [heq, abs_neg] at hBA'
      linarith

/-- Multidimensional benchmark in arbitrary dimension $d \in \mathbb{N}$: for every $N \ge 1$, the
rank-$1$ Korobov lattice $z_{j, i} = j (2N + 1)^i / (2N + 1)^d$ of size $m = (2N + 1)^d$ has
identically vanishing exponential sums on `erdosTuranFreqFinset d N`, achieving normalized periodic
discrepancy at most `erdosTuranConst d / N`. -/
theorem seqPeriodicDiscrepancy_korobovLattice_le (d : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    let B : ℕ := 2 * N + 1
    seqPeriodicDiscrepancy
      (fun j (i : Fin d) ↦ Int.fract (((j : ℝ) * ((B ^ i.val : ℕ) : ℝ)) / ((B ^ d : ℕ) : ℝ)))
      (B ^ d) ≤ erdosTuranConst d / (N : ℝ) := by
  intro B
  have hm1 : 1 ≤ B ^ d := Nat.one_le_pow d B (by dsimp [B]; omega)
  let z : ℕ → Fin d → ℝ :=
    fun j i ↦ ((j : ℝ) * ((B ^ i.val : ℕ) : ℝ)) / ((B ^ d : ℕ) : ℝ)
  have hetk := seqPeriodicDiscrepancy_fract_le_erdos_turan_koksma hm1 hN z
  have hsum_zero :
      ∑ h ∈ erdosTuranFreqFinset d N,
        (1 / (erdosTuranWeight h : ℝ)) *
          ‖(1 / ((B ^ d : ℕ) : ℝ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (B ^ d),
              CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖ = 0 := by
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    obtain ⟨hne, habs⟩ := mem_erdosTuranFreqFinset.mp hh
    let A : ℤ := ∑ i : Fin d, h i * (B : ℤ) ^ i.val
    have hA_ne : A ≠ 0 := korobov_dot_ne_zero d N h hne habs
    have hA_ub : 2 * |A| ≤ (B : ℤ) ^ d - 1 := two_mul_abs_korobov_dot_le d N h habs
    have hA_lt : A.natAbs < B ^ d := by
      have h1 : (A.natAbs : ℤ) < ((B ^ d : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs, Nat.cast_pow]
        have := abs_nonneg A
        linarith
      exact_mod_cast h1
    have hndvd : ¬ (((B ^ d : ℕ) : ℤ) ∣ A) := fun hdvd ↦ by
      have hle : B ^ d ≤ A.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hA_ne) (Int.natAbs_dvd_natAbs.mpr hdvd)
      omega
    have hexp :
        (∑ j ∈ Finset.Icc 1 (B ^ d),
            CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)) = 0 := by
      have hrew :
          (∑ j ∈ Finset.Icc 1 (B ^ d),
              CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)) =
            ∑ j ∈ Finset.Icc 1 (B ^ d),
              CircleMethod.stdExp (((j : ℝ) * (A : ℝ)) / ((B ^ d : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ congrArg CircleMethod.stdExp ?_
        dsimp only [z, A]
        rw [show (∑ i : Fin d,
              (h i : ℝ) * (((j : ℝ) * ((B ^ i.val : ℕ) : ℝ)) / ((B ^ d : ℕ) : ℝ))) =
            ∑ i : Fin d, (((h i : ℝ) * ((j : ℝ) * ((B ^ i.val : ℕ) : ℝ))) / ((B ^ d : ℕ) : ℝ)) from
          Finset.sum_congr rfl fun _ _ ↦ (mul_div_assoc _ _ _).symm, ← Finset.sum_div]
        congr 1
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew]
      simp only [CircleMethod.sum_Icc_stdExp_int_mul_div, hndvd, ↓reduceIte]
    rw [hexp, mul_zero, norm_zero, mul_zero]
  rw [hsum_zero, add_zero, mul_one_div] at hetk
  exact hetk

/-- Multidimensional benchmark in arbitrary dimension $d \in \mathbb{N}$ for normalized extreme
discrepancy of the rank-$1$ Korobov lattice of size $(2N + 1)^d$ ($N \ge 1$). -/
theorem seqExtremeDiscrepancy_korobovLattice_le (d : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    let B : ℕ := 2 * N + 1
    seqExtremeDiscrepancy
      (fun j (i : Fin d) ↦ Int.fract (((j : ℝ) * ((B ^ i.val : ℕ) : ℝ)) / ((B ^ d : ℕ) : ℝ)))
      (B ^ d) ≤ erdosTuranConst d / (N : ℝ) := by
  intro B
  exact (seqExtremeDiscrepancy_le_periodic _ (B ^ d)).trans
    (seqPeriodicDiscrepancy_korobovLattice_le d hN)

end NumberTheory.Discrepancy
