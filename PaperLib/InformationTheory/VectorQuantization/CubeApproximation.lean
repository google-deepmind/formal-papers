module

public import PaperLib.InformationTheory.VectorQuantization.Defs
public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Cube Partitions, Cube-Average Convergence, and Localized Step-Function Lower Bounds

Subcube partition and cube-averaging infrastructure on $\mathbb{R}^d$ for arbitrary origin $x_0$
and side $L > 0$: boxes (`box`, `boxClosed`, `symmBox`), $k^d$-subcube partitions (`boxCell`),
cube averages (`cubeAverage`) with $L^1$-contractivity and $L^1$-convergence, quasi-norm
$L^p$ ($0 < p \le 1$) convergence, discrete reverse Hölder, and the localized lower bound for
cube step densities in terms of `hypercubeConstantENNReal`.

## Main declarations
- `InformationTheory.symmBox`, `InformationTheory.box`, `InformationTheory.boxClosed`,
  `InformationTheory.boxCell`
- `InformationTheory.cubeAverage`, `InformationTheory.integral_cubeAverage_eq`,
  `InformationTheory.integral_abs_cubeAverage_le`,
  `InformationTheory.tendsto_integral_abs_sub_cubeAverage`
- `InformationTheory.abs_rpow_sub_rpow_le_rpow_abs_sub`,
  `InformationTheory.tendsto_integral_cubeAverage_rpow`
- `InformationTheory.finset_sum_rpow_le_reverse_holder`,
  `InformationTheory.localized_cube_step_lower_bound`

## References
- P. L. Zador, *Asymptotic quantization error of continuous signals and the quantization dimension*,
  IEEE Trans. Inform. Theory **28** (1982), 139–149.
- S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*,
  Lecture Notes in Math. **1730**, Springer, 2000.
* Guillaume Boutoille, Gilles Pagès, *Zador Theorem for optimal quantization with respect to
  Bregman divergences*, arXiv:2604.02354 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology
noncomputable section
namespace InformationTheory

/-! ### 1. Boxes, Symmetric Hypercubes, and Subcube Partitions -/
section CubePartitions

/-- The closed symmetric hypercube `[-R, R]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def symmBox (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (-R) R}

/-- Definitional expansion of `InformationTheory.symmBox`. -/
theorem symmBox_def (d : ℕ) (R : ℝ) :
    symmBox d R = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (-R) R} := rfl

@[simp, grind =] theorem mem_symmBox_iff {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ symmBox d R ↔ ∀ i, x i ∈ Set.Icc (-R) R := Iff.rfl

/-- Half-open hypercube `∏ i, [x0 i, x0 i + L)` with origin `x0` and side `L`. -/
def box {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∀ i, ξ i ∈ Set.Ico (x0 i) (x0 i + L)}

/-- Definitional expansion of `InformationTheory.box`. -/
theorem box_def {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    box x0 L = {ξ | ∀ i, ξ i ∈ Set.Ico (x0 i) (x0 i + L)} := rfl

@[simp, grind =] theorem mem_box_iff {d : ℕ} {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ box x0 L ↔ ∀ i, ξ i ∈ Set.Ico (x0 i) (x0 i + L) := Iff.rfl

/-- Closed hypercube `∏ i, [x0 i, x0 i + L]` with origin `x0` and side `L`. -/
def boxClosed {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∀ i, ξ i ∈ Set.Icc (x0 i) (x0 i + L)}

/-- Definitional expansion of `InformationTheory.boxClosed`. -/
theorem boxClosed_def {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    boxClosed x0 L = {ξ | ∀ i, ξ i ∈ Set.Icc (x0 i) (x0 i + L)} := rfl

@[simp, grind =] theorem mem_boxClosed_iff {d : ℕ} {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ boxClosed x0 L ↔ ∀ i, ξ i ∈ Set.Icc (x0 i) (x0 i + L) := Iff.rfl

/-- `symmBox d R` equals `boxClosed` with origin `(-R, ..., -R)` and side `2 * R`. -/
theorem symmBox_eq_boxClosed (d : ℕ) (R : ℝ) :
    symmBox d R = boxClosed (WithLp.toLp 2 (fun _ : Fin d ↦ -R)) (2 * R) := by
  ext x; change (∀ i, x i ∈ Set.Icc (-R) R) ↔ (∀ i, x i ∈ Set.Icc (-R) (-R + 2 * R))
  simp [show -R + 2 * R = R by ring]

/-- Half-open `j`-th subcube of side `L / k` inside `box x0 L`. -/
def boxCell {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : ℕ) (j : Fin d → Fin k) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∀ i, ξ i ∈ Set.Ico
    (x0 i + ((j i : ℕ) : ℝ) * (L / k)) (x0 i + (((j i : ℕ) + 1 : ℕ) : ℝ) * (L / k))}

/-- Definitional expansion of `InformationTheory.boxCell`. -/
theorem boxCell_def {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : ℕ)
    (j : Fin d → Fin k) : boxCell x0 L k j = {ξ | ∀ i, ξ i ∈ Set.Ico
      (x0 i + ((j i : ℕ) : ℝ) * (L / k)) (x0 i + (((j i : ℕ) + 1 : ℕ) : ℝ) * (L / k))} := rfl

@[simp, grind =] theorem mem_boxCell_iff {d : ℕ} {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ} {k : ℕ}
    {j : Fin d → Fin k} {ξ : EuclideanSpace ℝ (Fin d)} : ξ ∈ boxCell x0 L k j ↔ ∀ i, ξ i ∈
      Set.Ico (x0 i + ((j i : ℕ) : ℝ) * (L / k))
        (x0 i + (((j i : ℕ) + 1 : ℕ) : ℝ) * (L / k)) := Iff.rfl

private def boxCellIoo {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : ℕ)
    (j : Fin d → Fin k) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∀ i, ξ i ∈ Set.Ioo
    (x0 i + ((j i : ℕ) : ℝ) * (L / k)) (x0 i + (((j i : ℕ) + 1 : ℕ) : ℝ) * (L / k))}

private lemma mem_boxCellIoo_iff {d : ℕ} {x0 : EuclideanSpace ℝ (Fin d)} {L : ℝ} {k : ℕ}
    {j : Fin d → Fin k} {ξ : EuclideanSpace ℝ (Fin d)} : ξ ∈ boxCellIoo x0 L k j ↔ ∀ i, ξ i ∈
      Set.Ioo (x0 i + ((j i : ℕ) : ℝ) * (L / k))
        (x0 i + (((j i : ℕ) + 1 : ℕ) : ℝ) * (L / k)) := Iff.rfl

theorem box_subset_boxClosed {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    box x0 L ⊆ boxClosed x0 L := fun _ hξ i ↦ Set.Ico_subset_Icc_self (hξ i)

theorem boxCell_subset_box {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L)
    {k : ℕ} (hk : 1 ≤ k) (j : Fin d → Fin k) : boxCell x0 L k j ⊆ box x0 L := fun _ hξ i ↦ by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hη : 0 ≤ L / k := div_nonneg hL hk_pos.le
  have hlo : x0 i ≤ x0 i + ((j i : ℕ) : ℝ) * (L / k) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (j i)]
  have hle_k : (((j i : ℕ) + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (j i).isLt
  have hhi : x0 i + (((j i : ℕ) + 1 : ℕ) : ℝ) * (L / k) ≤ x0 i + L :=
    (add_le_add_right (mul_le_mul_of_nonneg_right hle_k hη) (x0 i)).trans_eq
      (by rw [mul_div_cancel₀ L hk_pos.ne'])
  exact ⟨hlo.trans (hξ i).1, (hξ i).2.trans_le hhi⟩

theorem boxCell_subset_boxClosed {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L)
    {k : ℕ} (hk : 1 ≤ k) (j : Fin d → Fin k) : boxCell x0 L k j ⊆ boxClosed x0 L :=
  (boxCell_subset_box x0 hL hk j).trans (box_subset_boxClosed x0 L)

private lemma measurableSet_piBox {d : ℕ} (I : Fin d → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I i} := by
  rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I i} =
      ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹' I i by ext x; simp]
  exact MeasurableSet.iInter fun i ↦ (hI i).preimage (EuclideanSpace.proj i).continuous.measurable

theorem isCompact_boxClosed {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    IsCompact (boxClosed x0 L) := by
  rw [show boxClosed x0 L = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.univ.pi fun i : Fin d ↦ Set.Icc (x0 i) (x0 i + L)) by
    ext x; simp [Set.mem_Icc, Pi.le_def, forall_and]]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

theorem convex_boxClosed {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    Convex ℝ (boxClosed x0 L) := fun x hx y hy a b ha hb hab i ↦ by
  have hxi := hx i; have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc] at hxi hyi ⊢
  have := mul_le_mul_of_nonneg_left hxi.1 ha; have := mul_le_mul_of_nonneg_left hyi.1 hb
  have := mul_le_mul_of_nonneg_left hxi.2 ha; have := mul_le_mul_of_nonneg_left hyi.2 hb
  have : (a + b) * x0 i = x0 i := by rw [hab, one_mul]
  have : (a + b) * (x0 i + L) = x0 i + L := by rw [hab, one_mul]
  exact ⟨by linarith, by linarith⟩

theorem measurableSet_boxClosed {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    MeasurableSet (boxClosed x0 L) := measurableSet_piBox _ fun _ ↦ measurableSet_Icc

theorem measurableSet_box {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    MeasurableSet (box x0 L) := measurableSet_piBox _ fun _ ↦ measurableSet_Ico

theorem measurableSet_boxCell {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : ℕ)
    (j : Fin d → Fin k) : MeasurableSet (boxCell x0 L k j) :=
  measurableSet_piBox _ fun _ ↦ measurableSet_Ico

/-- The half-open subcubes `boxCell x0 L k j` are pairwise disjoint. -/
theorem pairwiseDisjoint_boxCell {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin d → Fin k)) (boxCell x0 L k) := by
  intro j₁ _ j₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2; apply hne; ext i
  have h1i := h1 i; have h2i := h2 i; by_contra hij
  by_cases hL : L ≤ 0
  · have hη : L / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hL (Nat.cast_nonneg k)
    have : x0 i + (((j₁ i : ℕ) + 1 : ℕ) : ℝ) * (L / k) ≤
        x0 i + ((j₁ i : ℕ) : ℝ) * (L / k) := by push_cast; nlinarith
    linarith [h1i.1, h1i.2]
  · have hk_pos : (0 : ℝ) < k := by exact_mod_cast (j₁ i).pos
    have hη : 0 < L / k := div_pos (lt_of_not_ge hL) hk_pos
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have : (((j₁ i : ℕ) + 1 : ℕ) : ℝ) * (L / k) ≤ ((j₂ i : ℕ) : ℝ) * (L / k) := by
        gcongr; exact_mod_cast (hlt : (j₁ i : ℕ) + 1 ≤ j₂ i)
      linarith [h1i.2, h2i.1]
    · have : (((j₂ i : ℕ) + 1 : ℕ) : ℝ) * (L / k) ≤ ((j₁ i : ℕ) : ℝ) * (L / k) := by
        gcongr; exact_mod_cast (hlt : (j₂ i : ℕ) + 1 ≤ j₁ i)
      linarith [h2i.2, h1i.1]

private lemma pairwiseDisjoint_boxCellIoo {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin d → Fin k)) (boxCellIoo x0 L k) :=
  fun _ hj₁ _ hj₂ hne ↦ Disjoint.mono (by intro ξ h i; exact Set.Ioo_subset_Ico_self (h i))
    (by intro ξ h i; exact Set.Ioo_subset_Ico_self (h i))
    (pairwiseDisjoint_boxCell x0 L k hj₁ hj₂ hne)

/-- The subcubes `boxCell x0 L k j` partition `box x0 L` when `1 ≤ k` and `0 < L`. -/
theorem iUnion_boxCell_eq {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    {k : ℕ} (hk : 1 ≤ k) : (⋃ j : Fin d → Fin k, boxCell x0 L k j) = box x0 L := by
  ext ξ; simp only [Set.mem_iUnion, mem_boxCell_iff, mem_box_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ boxCell_subset_box x0 hL.le hk j hj, fun hξ ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hη : 0 < L / k := div_pos hL hk_pos
  have hcoord : ∀ i : Fin d, ∃ j : Fin k, ξ i ∈ Set.Ico (x0 i + ((j : ℕ) : ℝ) * (L / k))
      (x0 i + (((j : ℕ) + 1 : ℕ) : ℝ) * (L / k)) := fun i ↦ by
    have hdiv_lt : (ξ i - x0 i) / (L / k) < k := by
      rw [div_lt_iff₀ hη, show (k : ℝ) * (L / k) = L from mul_div_cancel₀ L hk_pos.ne']
      linarith [(hξ i).2]
    have hz0 : 0 ≤ ⌊(ξ i - x0 i) / (L / k)⌋ :=
      Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr (hξ i).1) hη.le)
    have hz_lt : ⌊(ξ i - x0 i) / (L / k)⌋ < k := Int.floor_lt.mpr (by exact_mod_cast hdiv_lt)
    let n0 : ℕ := ⌊(ξ i - x0 i) / (L / k)⌋.toNat
    have hn0_eq : (n0 : ℤ) = ⌊(ξ i - x0 i) / (L / k)⌋ := Int.toNat_of_nonneg hz0
    refine ⟨⟨n0, by omega⟩, ?_, ?_⟩
    · have hle : (n0 : ℝ) ≤ (ξ i - x0 i) / (L / k) := by
        exact_mod_cast (hn0_eq ▸ Int.floor_le ((ξ i - x0 i) / (L / k)))
      linarith [(le_div_iff₀ hη).mp hle]
    · have hlt : (ξ i - x0 i) / (L / k) < (n0 : ℝ) + 1 := by
        exact_mod_cast (hn0_eq ▸ Int.lt_floor_add_one ((ξ i - x0 i) / (L / k)))
      push_cast; linarith [(div_lt_iff₀ hη).mp hlt]
  choose c hc using hcoord; exact ⟨c, hc⟩

private lemma volume_piBox_eq {d : ℕ} (I : Fin d → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    {s : ℝ} (hs : 0 ≤ s) (hvol : ∀ i, volume (I i) = ENNReal.ofReal s) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {x | ∀ i, x i ∈ I i} =
      ENNReal.ofReal (s ^ d) := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I i} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.univ.pi I) := by ext x; simp
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi hI).nullMeasurableSet, volume_pi_pi]
  simp only [hvol, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hs]

theorem volume_box {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (box x0 L) = ENNReal.ofReal (L ^ d) :=
  volume_piBox_eq _ (fun _ ↦ measurableSet_Ico) hL fun _ ↦ by simp [Real.volume_Ico]

theorem volume_boxClosed {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (boxClosed x0 L) = ENNReal.ofReal (L ^ d) :=
  volume_piBox_eq _ (fun _ ↦ measurableSet_Icc) hL fun _ ↦ by simp [Real.volume_Icc]

theorem volume_symmBox (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (symmBox d R) = ENNReal.ofReal ((2 * R) ^ d) := by
  rw [symmBox_eq_boxClosed]; exact volume_boxClosed _ (by positivity)

theorem volume_boxCell {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L) (k : ℕ)
    (j : Fin d → Fin k) : (volume : Measure (EuclideanSpace ℝ (Fin d))) (boxCell x0 L k j) =
      ENNReal.ofReal ((L / k) ^ d) :=
  volume_piBox_eq _ (fun _ ↦ measurableSet_Ico) (div_nonneg hL (Nat.cast_nonneg k)) fun _ ↦ by
    rw [Real.volume_Ico]; congr 1; push_cast; ring

theorem volume_real_box {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (box x0 L) = L ^ d := by
  rw [measureReal_def, volume_box x0 hL, ENNReal.toReal_ofReal (pow_nonneg hL d)]

theorem volume_real_boxCell {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L)
    (k : ℕ) (j : Fin d → Fin k) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (boxCell x0 L k j) = (L / k) ^ d := by
  rw [measureReal_def, volume_boxCell x0 hL k j,
    ENNReal.toReal_ofReal (pow_nonneg (div_nonneg hL (Nat.cast_nonneg k)) d)]

theorem box_ae_eq_boxClosed {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    box x0 L =ᵐ[volume] boxClosed x0 L := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let A : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Set.Ico (x0 i) (x0 i + L)
  let B : Set (Fin d → ℝ) := Set.Icc (fun i ↦ x0 i) (fun i ↦ x0 i + L)
  have hae : A =ᵐ[volume] B :=
    Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
  rw [ae_eq_set] at hae ⊢
  rw [show box x0 L = e ⁻¹' A from by ext x; simp [A, e], show boxClosed x0 L = e ⁻¹' B from by
    ext x; simp [B, e, Set.mem_Icc, Pi.le_def, forall_and], ← Set.preimage_sdiff,
    ← Set.preimage_sdiff,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet.diff
        measurableSet_Icc.nullMeasurableSet),
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (measurableSet_Icc.nullMeasurableSet.diff
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet)]
  exact hae

end CubePartitions

/-! ### 2. Cube-Averaging Operator and `L¹`-Convergence -/

section CubeAverage

/-- Cube-averaged step function of `h` on the `k^d`-subcube partition of `box x0 L`. -/
def cubeAverage {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (L : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun ξ ↦ ∑ j : Fin d → Fin k,
    (boxCell x0 L k j).indicator (fun _ ↦ ((L / k) ^ d)⁻¹ * ∫ y in boxCell x0 L k j, h y) ξ

/-- Definitional expansion of `InformationTheory.cubeAverage`. -/
theorem cubeAverage_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    cubeAverage h x0 L k ξ = ∑ j : Fin d → Fin k, (boxCell x0 L k j).indicator
      (fun _ ↦ ((L / k) ^ d)⁻¹ * ∫ y in boxCell x0 L k j, h y) ξ := rfl

private lemma volume_boxCell_ne_top {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : ℕ)
    (j : Fin d → Fin k) : (volume : Measure (EuclideanSpace ℝ (Fin d))) (boxCell x0 L k j) ≠ ⊤ := by
  by_cases hL : 0 ≤ L
  · rw [volume_boxCell x0 hL k j]; exact ENNReal.ofReal_ne_top
  · have hempty : boxCell x0 L k j ⊆ boxClosed x0 L := fun x hx i ↦ by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (j i).pos
      have hη : L / k < 0 := div_neg_of_neg_of_pos (lt_of_not_ge hL) hk_pos
      have hxi := hx i; push_cast at hxi
      exact ⟨by nlinarith [hxi.1, hxi.2], by nlinarith [hxi.1, hxi.2]⟩
    exact ((measure_mono hempty).trans_lt (isCompact_boxClosed x0 L).measure_lt_top).ne

private lemma map_sum_indicator_boxCell {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : ℕ)
    (c : (Fin d → Fin k) → ℝ) (ϕ : ℝ → ℝ) (hϕ0 : ϕ 0 = 0) (ξ : EuclideanSpace ℝ (Fin d)) :
    ϕ (∑ j : Fin d → Fin k, (boxCell x0 L k j).indicator (fun _ ↦ c j) ξ) =
      ∑ j : Fin d → Fin k, (boxCell x0 L k j).indicator (fun _ ↦ ϕ (c j)) ξ := by
  by_cases hex : ∃ j, ξ ∈ boxCell x0 L k j
  · obtain ⟨j, hj⟩ := hex
    have hsum : ∀ v : (Fin d → Fin k) → ℝ,
        (∑ j' : Fin d → Fin k, (boxCell x0 L k j').indicator (fun _ ↦ v j') ξ) = v j := fun v ↦
      (Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Set.disjoint_left.mp
        (pairwiseDisjoint_boxCell x0 L k (Set.mem_univ j) (Set.mem_univ j') hj'.symm) hj])
        (fun h ↦ absurd (Finset.mem_univ j) h)).trans (by simp [hj])
    rw [hsum c, hsum (fun j' ↦ ϕ (c j'))]
  · have hzero : ∀ v : (Fin d → Fin k) → ℝ,
        (∑ j' : Fin d → Fin k, (boxCell x0 L k j').indicator (fun _ ↦ v j') ξ) = 0 := fun v ↦
      Finset.sum_eq_zero fun j' _ ↦ by simp [show ξ ∉ boxCell x0 L k j' from fun h ↦ hex ⟨j', h⟩]
    rw [hzero c, hzero (fun j' ↦ ϕ (c j')), hϕ0]

private lemma integrable_sum_indicator_boxCell {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d))
    (L : ℝ) (k : ℕ) (c : (Fin d → Fin k) → ℝ) : Integrable (fun ξ ↦
      ∑ j : Fin d → Fin k, (boxCell x0 L k j).indicator (fun _ ↦ c j) ξ) volume :=
  integrable_finsetSum Finset.univ fun j _ ↦ (integrable_indicator_iff
    (measurableSet_boxCell x0 L k j)).mpr
    (integrableOn_const (C := c j) (volume_boxCell_ne_top x0 L k j))

private lemma integral_sum_indicator_boxCell {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d))
    {L : ℝ} (hL : 0 ≤ L) (k : ℕ) (c : (Fin d → Fin k) → ℝ) :
    ∫ ξ, (∑ j : Fin d → Fin k, (boxCell x0 L k j).indicator (fun _ ↦ c j) ξ) =
      ∑ j : Fin d → Fin k, c j * (L / k) ^ d := by
  rw [integral_finsetSum Finset.univ fun j _ ↦ (integrable_indicator_iff
    (measurableSet_boxCell x0 L k j)).mpr
    (integrableOn_const (C := c j) (volume_boxCell_ne_top x0 L k j))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_indicator (measurableSet_boxCell x0 L k j), setIntegral_const,
      volume_real_boxCell x0 hL k j, smul_eq_mul, mul_comm]

theorem cubeAverage_eq_of_mem_boxCell {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : ℕ) {j : Fin d → Fin k}
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ boxCell x0 L k j) :
    cubeAverage h x0 L k ξ = ((L / k) ^ d)⁻¹ * ∫ y in boxCell x0 L k j, h y :=
  (Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Set.disjoint_left.mp
    (pairwiseDisjoint_boxCell x0 L k (Set.mem_univ j) (Set.mem_univ j') hj'.symm) hξ])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans (by simp [hξ])

theorem cubeAverage_eq_zero_of_notMem_box {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∉ box x0 L) : cubeAverage h x0 L k ξ = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    simp [show ξ ∉ boxCell x0 L k j from fun hm ↦ hξ (boxCell_subset_box x0 hL.le hk j hm)]

theorem cubeAverage_nonneg {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ∀ x, 0 ≤ h x)
    (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cubeAverage h x0 L k ξ := by
  by_cases hL : 0 ≤ L
  · exact Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ mul_nonneg
      (inv_nonneg.mpr (pow_nonneg (div_nonneg hL (Nat.cast_nonneg k)) d))
      (setIntegral_nonneg (measurableSet_boxCell x0 L k j) fun y _ ↦ hh y)) _
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ by
        simp only [pow_zero, inv_one, one_mul]
        exact setIntegral_nonneg (measurableSet_boxCell x0 L k j) fun y _ ↦ hh y) _
    · exact Finset.sum_nonneg fun j _ ↦ by
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (j ⟨0, hd⟩).pos
        have hη : L / k < 0 := div_neg_of_neg_of_pos (lt_of_not_ge hL) hk_pos
        simp [show ξ ∉ boxCell x0 L k j from fun hm ↦ by
          have h0 := hm ⟨0, hd⟩; push_cast at h0; nlinarith [h0.1, h0.2]]

theorem cubeAverage_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : 1 ≤ k)
    (hf : IntegrableOn f (box x0 L) volume) (hg : IntegrableOn g (box x0 L) volume) :
    cubeAverage (f - g) x0 L k = cubeAverage f x0 L k - cubeAverage g x0 L k := by
  ext ξ; simp only [cubeAverage_def, Pi.sub_apply]; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub := boxCell_subset_box x0 hL hk j
  rw [integral_sub (hf.mono_set hsub) (hg.mono_set hsub), mul_sub]
  by_cases hξ : ξ ∈ boxCell x0 L k j <;> simp [hξ]

theorem measurable_cubeAverage {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : ℕ) : Measurable (cubeAverage h x0 L k) :=
  Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.indicator (measurableSet_boxCell x0 L k j)

theorem integrable_cubeAverage {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : ℕ) :
    Integrable (cubeAverage h x0 L k) volume := integrable_sum_indicator_boxCell x0 L k _

theorem integral_cubeAverage_eq {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k)
    (hh : IntegrableOn h (box x0 L) volume) :
    ∫ ξ, cubeAverage h x0 L k ξ = ∫ ξ in box x0 L, h ξ := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hvol_ne : (L / k) ^ d ≠ 0 := (pow_pos (div_pos hL hk_pos) d).ne'
  simp_rw [cubeAverage_def, integral_sum_indicator_boxCell x0 hL.le k,
    show ∀ j : Fin d → Fin k, (((L / k) ^ d)⁻¹ * ∫ y in boxCell x0 L k j, h y) *
      (L / k) ^ d = ∫ y in boxCell x0 L k j, h y from fun j ↦ by
      rw [mul_assoc, mul_comm (∫ y in boxCell x0 L k j, h y), ← mul_assoc,
        inv_mul_cancel₀ hvol_ne, one_mul]]
  rw [← integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_boxCell x0 L k j)
    (fun j₁ _ j₂ _ hne ↦ pairwiseDisjoint_boxCell x0 L k (Set.mem_univ j₁) (Set.mem_univ j₂) hne)
    (fun j _ ↦ hh.mono_set (boxCell_subset_box x0 hL.le hk j)),
    show (⋃ j ∈ (Finset.univ : Finset (Fin d → Fin k)), boxCell x0 L k j) = box x0 L from by
      simpa only [Finset.mem_univ, Set.iUnion_true] using (iUnion_boxCell_eq x0 hL hk)]

/-- `L¹`-contractivity of `cubeAverage`:
`∫ ξ, |cubeAverage f x0 L k ξ| ≤ ∫ ξ in box x0 L, |f ξ|`. -/
theorem integral_abs_cubeAverage_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k)
    (hf : IntegrableOn f (box x0 L) volume) :
    ∫ ξ, |cubeAverage f x0 L k ξ| ≤ ∫ ξ in box x0 L, |f ξ| := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hvol_pos : 0 < (L / k) ^ d := pow_pos (div_pos hL hk_pos) d
  rw [show (fun ξ ↦ |cubeAverage f x0 L k ξ|) = fun ξ ↦ ∑ j : Fin d → Fin k,
    (boxCell x0 L k j).indicator (fun _ ↦ |((L / k) ^ d)⁻¹ * ∫ y in boxCell x0 L k j, f y|) ξ from
      funext fun ξ ↦ map_sum_indicator_boxCell x0 L k _ abs abs_zero ξ,
    integral_sum_indicator_boxCell x0 hL.le k]
  calc ∑ j : Fin d → Fin k, |((L / k) ^ d)⁻¹ * ∫ y in boxCell x0 L k j, f y| * (L / k) ^ d
    _ ≤ ∑ j : Fin d → Fin k, ∫ y in boxCell x0 L k j, |f y| := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hvol_pos.le), mul_assoc,
          mul_comm |∫ y in boxCell x0 L k j, f y|, ← mul_assoc, inv_mul_cancel₀ hvol_pos.ne',
          one_mul]
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun y ↦ f y) (μ := volume.restrict (boxCell x0 L k j)))
    _ = ∫ y in (⋃ j ∈ (Finset.univ : Finset (Fin d → Fin k)), boxCell x0 L k j), |f y| := by
        rw [integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_boxCell x0 L k j)
          (fun j₁ _ j₂ _ hne ↦ pairwiseDisjoint_boxCell x0 L k
            (Set.mem_univ j₁) (Set.mem_univ j₂) hne)
          (fun j _ ↦ (hf.mono_set (boxCell_subset_box x0 hL.le hk j)).abs)]
    _ = ∫ y in box x0 L, |f y| := by
        rw [show (⋃ j ∈ (Finset.univ : Finset (Fin d → Fin k)), boxCell x0 L k j) = box x0 L from by
          simpa only [Finset.mem_univ, Set.iUnion_true] using (iUnion_boxCell_eq x0 hL hk)]

theorem setIntegral_boxClosed_cubeAverage_rpow_eq_sum {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (x0 : EuclideanSpace ℝ (Fin d))
    {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p) :
    ∫ ξ in boxClosed x0 L, (cubeAverage h x0 L k ξ) ^ p =
      ∑ j : Fin d → Fin k, (((L / k) ^ d)⁻¹ * ∫ y in boxCell x0 L k j, h y) ^ p * (L / k) ^ d := by
  have hrpow : ∫ ξ, (cubeAverage h x0 L k ξ) ^ p = ∑ j : Fin d → Fin k,
      (((L / k) ^ d)⁻¹ * ∫ y in boxCell x0 L k j, h y) ^ p * (L / k) ^ d := by
    rw [show (fun ξ ↦ (cubeAverage h x0 L k ξ) ^ p) = fun ξ ↦ ∑ j : Fin d → Fin k,
      (boxCell x0 L k j).indicator (fun _ ↦ (((L / k) ^ d)⁻¹ * ∫ y in boxCell x0 L k j, h y) ^ p)
        ξ from funext fun ξ ↦ map_sum_indicator_boxCell x0 L k _ (fun t : ℝ ↦ t ^ p)
          (Real.zero_rpow hp.ne') ξ, integral_sum_indicator_boxCell x0 hL.le k]
  rw [← hrpow, ← setIntegral_congr_set (box_ae_eq_boxClosed x0 L),
    ← integral_indicator (measurableSet_box x0 L)]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
    by_cases hξ : ξ ∈ box x0 L <;>
      simp [hξ, cubeAverage_eq_zero_of_notMem_box h x0 hL hk, Real.zero_rpow hp.ne'])

private lemma dist_le_of_mem_boxCell {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L)
    {k : ℕ} (hk : 1 ≤ k) {j : Fin d → Fin k} {y ξ : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ boxCell x0 L k j) (hξ : ξ ∈ boxCell x0 L k j) :
    dist y ξ ≤ Real.sqrt d * (L / k) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq_coord : ∑ i : Fin d, ‖(y - ξ) i‖ ^ 2 ≤ ∑ _i : Fin d, (L / k) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      have hyi := hy i; have hξi := hξ i
      have habs : |(y - ξ) i| ≤ L / k := by
        simp only [PiLp.sub_apply]; push_cast at hyi hξi; rw [abs_le]
        constructor <;> linarith [hyi.1, hyi.2, hξi.1, hξi.2]
      simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg ((y - ξ) i)]) habs
  have hsq_le : ∑ i : Fin d, ‖(y - ξ) i‖ ^ 2 ≤ (d : ℝ) * (L / k) ^ 2 :=
    hsq_coord.trans_eq (by simp)
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (div_nonneg hL hk_pos.le)])

/-- `L¹`-convergence of cube averages on `boxClosed x0 L`:
`∫ ξ in boxClosed x0 L, |cubeAverage h x0 L k ξ - h ξ| → 0` as `k → ∞`. -/
theorem tendsto_integral_abs_sub_cubeAverage {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (hh : IntegrableOn h (boxClosed x0 L) volume) :
    Tendsto (fun k : ℕ ↦ ∫ ξ in boxClosed x0 L, |cubeAverage h x0 L k ξ - h ξ|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let h₀ : EuclideanSpace ℝ (Fin d) → ℝ := (box x0 L).indicator h
  have hh_box : IntegrableOn h (box x0 L) volume := hh.mono_set (box_subset_boxClosed x0 L)
  have hh₀ : Integrable h₀ volume := (integrable_indicator_iff (measurableSet_box x0 L)).mpr hh_box
  obtain ⟨g, _, hg_sub, hg_cont, hg_int⟩ :=
    hh₀.exists_hasCompactSupport_integral_sub_le (show (0 : ℝ) < ε / 3 by positivity)
  have hLd_pos : 0 < L ^ d := pow_pos hL d; let η₀ : ℝ := (ε / 4) / (L ^ d)
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_boxClosed x0 L).uniformContinuousOn_of_continuous hg_cont.continuousOn)
    η₀ (div_pos (by positivity) hLd_pos)
  obtain ⟨K, hK_gt⟩ := exists_nat_gt ((Real.sqrt d * L) / δ)
  refine ⟨max 1 K, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 K).trans hk; have hkK : K ≤ k := (le_max_right 1 K).trans hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hdist_lt : Real.sqrt d * (L / k) < δ :=
    (show Real.sqrt d * (L / k) = (Real.sqrt d * L) / k by ring).trans_lt
      ((div_lt_comm₀ hk_pos hδ).mpr (hK_gt.trans_le (Nat.cast_le.mpr hkK)))
  have h_hg_box : ∫ ξ in box x0 L, |h ξ - g ξ| ≤ ε / 3 :=
    (setIntegral_congr_fun (measurableSet_box x0 L) fun ξ hξ ↦ by simp [h₀, hξ]).trans_le
      ((setIntegral_le_integral (hh₀.sub hg_int).abs (ae_of_all _ fun _ ↦ abs_nonneg _)).trans
        (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hg_sub))
  have h_avg_diff : ∫ ξ in box x0 L, |cubeAverage h x0 L k ξ - cubeAverage g x0 L k ξ| ≤ ε / 3 :=
    (setIntegral_congr_fun (measurableSet_box x0 L) fun ξ _ ↦ by
      simpa [Pi.sub_apply] using congrArg abs
        (congrFun (cubeAverage_sub x0 hL.le hk1 hh_box hg_int.integrableOn).symm ξ)).trans_le
      ((setIntegral_le_integral (integrable_cubeAverage (h - g) x0 L k).abs
        (ae_of_all _ fun _ ↦ abs_nonneg _)).trans ((integral_abs_cubeAverage_le x0 hL hk1
          (hh_box.sub hg_int.integrableOn)).trans h_hg_box))
  have h_g_pt : ∀ ξ ∈ box x0 L, |cubeAverage g x0 L k ξ - g ξ| ≤ η₀ := fun ξ hξ ↦ by
    rw [← iUnion_boxCell_eq x0 hL hk1, Set.mem_iUnion] at hξ; obtain ⟨j, hj⟩ := hξ
    rw [cubeAverage_eq_of_mem_boxCell g x0 L k hj]
    have hvol_pos : 0 < (L / k) ^ d := pow_pos (div_pos hL hk_pos) d
    have hfin_cell := volume_boxCell_ne_top x0 L k j
    rw [← show ((L / k) ^ d)⁻¹ * ∫ y in boxCell x0 L k j, (g y - g ξ) =
        ((L / k) ^ d)⁻¹ * (∫ y in boxCell x0 L k j, g y) - g ξ by
      rw [integral_sub hg_int.integrableOn (integrableOn_const (C := g ξ) hfin_cell), mul_sub,
        setIntegral_const, volume_real_boxCell x0 hL.le k j, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hvol_pos.ne', one_mul], abs_mul, abs_of_nonneg (inv_nonneg.mpr hvol_pos.le)]
    have hy_bound : ∫ y in boxCell x0 L k j, |g y - g ξ| ≤ ∫ _y in boxCell x0 L k j, η₀ :=
      setIntegral_mono_on (hg_int.integrableOn.sub (integrableOn_const (C := g ξ) hfin_cell)).abs
        (integrableOn_const (C := η₀) hfin_cell) (measurableSet_boxCell x0 L k j) fun y hy ↦
        (hδ_unif y (boxCell_subset_boxClosed x0 hL.le hk1 j hy) ξ
          (boxCell_subset_boxClosed x0 hL.le hk1 j hj)
          ((dist_le_of_mem_boxCell x0 hL.le hk1 hy hj).trans_lt hdist_lt)).le
    have hnorm := norm_integral_le_integral_norm (fun y ↦ g y - g ξ)
      (μ := volume.restrict (boxCell x0 L k j)); simp only [Real.norm_eq_abs] at hnorm
    exact (mul_le_mul_of_nonneg_left (hnorm.trans (hy_bound.trans_eq (by
      rw [setIntegral_const, volume_real_boxCell x0 hL.le k j, smul_eq_mul])))
      (inv_nonneg.mpr hvol_pos.le)).trans_eq (by
        rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul])
  have h_g_avg : ∫ ξ in box x0 L, |cubeAverage g x0 L k ξ - g ξ| ≤ ε / 4 :=
    (setIntegral_mono_on ((integrable_cubeAverage g x0 L k).integrableOn.sub
      hg_int.integrableOn).abs (integrableOn_const (C := η₀)
        (by rw [volume_box x0 hL.le]; exact ENNReal.ofReal_ne_top))
      (measurableSet_box x0 L) h_g_pt).trans_eq (by
        rw [setIntegral_const, volume_real_box x0 hL.le, smul_eq_mul,
          show η₀ = (ε / 4) / (L ^ d) from rfl, mul_div_cancel₀ _ hLd_pos.ne'])
  have hi1 : IntegrableOn (fun ξ ↦ |cubeAverage h x0 L k ξ - cubeAverage g x0 L k ξ|) (box x0 L)
      volume := ((integrable_cubeAverage h x0 L k).integrableOn.sub
        (integrable_cubeAverage g x0 L k).integrableOn).abs
  have hi2 : IntegrableOn (fun ξ ↦ |cubeAverage g x0 L k ξ - g ξ|) (box x0 L) volume :=
    ((integrable_cubeAverage g x0 L k).integrableOn.sub hg_int.integrableOn).abs
  have hi3 : IntegrableOn (fun ξ ↦ |h ξ - g ξ|) (box x0 L) volume :=
    (hh_box.sub hg_int.integrableOn).abs
  have hadd1 := integral_add hi1 (hi2.add hi3); have hadd2 := integral_add hi2 hi3
  dsimp only [Pi.add_apply] at hadd1 hadd2
  have h_tri : ∫ ξ in box x0 L, |cubeAverage h x0 L k ξ - h ξ| ≤
      (∫ ξ in box x0 L, |cubeAverage h x0 L k ξ - cubeAverage g x0 L k ξ|) +
        ((∫ ξ in box x0 L, |cubeAverage g x0 L k ξ - g ξ|) + (∫ ξ in box x0 L, |h ξ - g ξ|)) := by
    rw [← hadd2, ← hadd1]
    exact setIntegral_mono_on ((integrable_cubeAverage h x0 L k).integrableOn.sub hh_box).abs
      (hi1.add (hi2.add hi3)) (measurableSet_box x0 L) fun ξ _ ↦ by
        have h1 := abs_sub_le (cubeAverage h x0 L k ξ) (cubeAverage g x0 L k ξ) (g ξ)
        have h2 := abs_sub_le (cubeAverage h x0 L k ξ) (g ξ) (h ξ)
        rw [abs_sub_comm (g ξ) (h ξ)] at h2; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (measurableSet_boxClosed x0 L)
    fun _ _ ↦ abs_nonneg _), setIntegral_congr_set (box_ae_eq_boxClosed x0 L).symm]
  linarith [h_tri, h_avg_diff, h_g_avg, h_hg_box]

end CubeAverage

/-! ### 3. Quasi-Norm `L^p` (`0 < p < 1`) Convergence -/

section QuasiNormLp

/-- For `0 ≤ p ≤ 1` and `0 ≤ a, b`, `|a ^ p - b ^ p| ≤ |a - b| ^ p`. -/
theorem abs_rpow_sub_rpow_le_rpow_abs_sub {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |a ^ p - b ^ p| ≤ |a - b| ^ p := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm (a ^ p) (b ^ p), abs_sub_comm a b]; exact this hb ha (le_of_not_ge hba)
  have hsub : 0 ≤ a - b := sub_nonneg.mpr hba
  have hrpow_add : a ^ p ≤ b ^ p + (a - b) ^ p := by
    conv_lhs => rw [show a = b + (a - b) by ring]
    exact Real.rpow_add_le_add_rpow hb hsub hp0 hp1
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hp0)), abs_of_nonneg hsub]; linarith

private lemma lintegral_enorm_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : α → ℝ} (hf : Integrable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤ (∫⁻ x, ‖f x‖ₑ ∂μ) ^ p * (μ Set.univ) ^ (1 - p) := by
  have hh := ENNReal.lintegral_mul_norm_pow_le hf.aestronglyMeasurable.eNorm
    (aemeasurable_const : AEMeasurable (fun _ : α ↦ (1 : ℝ≥0∞)) μ) hp0 (sub_nonneg.mpr hp1)
    (add_sub_cancel p 1)
  rwa [show (fun x : α ↦ ‖f x‖ₑ ^ p * (1 : ℝ≥0∞) ^ (1 - p)) = fun x ↦ ‖f x‖ₑ ^ p by
    ext x; simp, lintegral_one] at hh

theorem integrable_rpow_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : α → ℝ}
    (hf : Integrable f μ) (hnn : ∀ x, 0 ≤ f x) : Integrable (fun x ↦ (f x) ^ p) μ := by
  refine ⟨(hf.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [show ∀ x, ‖(f x) ^ p‖ₑ = ‖f x‖ₑ ^ p from fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (hnn x) p),
      ← ENNReal.ofReal_rpow_of_nonneg (hnn x) hp0, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn x)]]
  exact (lintegral_enorm_rpow_le hp0 hp1 hf).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hp0 hf.hasFiniteIntegral.ne)
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hp1) (measure_ne_top μ Set.univ)))

theorem integral_rpow_le_rpow_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : α → ℝ}
    (hf : Integrable f μ) (hnn : ∀ x, 0 ≤ f x) :
    ∫ x, (f x) ^ p ∂μ ≤ (∫ x, f x ∂μ) ^ p * (μ.real Set.univ) ^ (1 - p) := by
  have hlin1 : ENNReal.ofReal (∫ x, (f x) ^ p ∂μ) = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_rpow_of_integrable hp0 hp1 hf hnn)
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (hnn x) p)]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn x),
        ENNReal.ofReal_rpow_of_nonneg (hnn x) hp0]
  have hlin2 : ENNReal.ofReal (∫ x, f x ∂μ) = ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hnn)]
    exact lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn x)]
  have hh := lintegral_enorm_rpow_le hp0 hp1 hf; rw [← hlin1, ← hlin2] at hh
  have h_nn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hnn
  have h_meas : μ Set.univ ^ (1 - p) = ENNReal.ofReal ((μ.real Set.univ) ^ (1 - p)) := by
    rw [measureReal_def, ← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hp1)]
    simp [ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
  rw [ENNReal.ofReal_rpow_of_nonneg h_nn hp0, h_meas,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h_nn p)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg h_nn p)
    (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - p)))).mp hh

theorem tendsto_integral_abs_rpow_sub_rpow_of_tendsto_l1 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f : ℕ → α → ℝ} {f₀ : α → ℝ} (hf_nn : ∀ k x, 0 ≤ f k x) (hf₀_nn : ∀ x, 0 ≤ f₀ x)
    (hf₀ : Integrable f₀ μ) (hf : ∀ᶠ k in atTop, Integrable (f k) μ)
    (htend : Tendsto (fun k ↦ ∫ x, |f k x - f₀ x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, |(f k x) ^ p - (f₀ x) ^ p| ∂μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa only [zero_mul] using (htend.rpow_const_nhds_zero hp0).mul_const
        ((μ.real Set.univ) ^ (1 - p)))
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [hf] with k hfk
  exact (integral_mono ((integrable_rpow_of_integrable hp0.le hp1 hfk (hf_nn k)).sub
      (integrable_rpow_of_integrable hp0.le hp1 hf₀ hf₀_nn)).abs
    (integrable_rpow_of_integrable hp0.le hp1 (hfk.sub hf₀).abs fun _ ↦ abs_nonneg _)
    fun x ↦ abs_rpow_sub_rpow_le_rpow_abs_sub hp0.le hp1 (hf_nn k x) (hf₀_nn x)).trans
    (integral_rpow_le_rpow_integral hp0.le hp1 (hfk.sub hf₀).abs fun _ ↦ abs_nonneg _)

theorem tendsto_integral_rpow_of_tendsto_l1 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f : ℕ → α → ℝ} {f₀ : α → ℝ} (hf_nn : ∀ k x, 0 ≤ f k x) (hf₀_nn : ∀ x, 0 ≤ f₀ x)
    (hf₀ : Integrable f₀ μ) (hf : ∀ᶠ k in atTop, Integrable (f k) μ)
    (htend : Tendsto (fun k ↦ ∫ x, |f k x - f₀ x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, (f k x) ^ p ∂μ) atTop (𝓝 (∫ x, (f₀ x) ^ p ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_integral_abs_rpow_sub_rpow_of_tendsto_l1 hp0 hp1 hf_nn hf₀_nn hf₀ hf htend)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hf] with k hfk
  rw [← integral_sub (integrable_rpow_of_integrable hp0.le hp1 hfk (hf_nn k))
    (integrable_rpow_of_integrable hp0.le hp1 hf₀ hf₀_nn)]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm fun x ↦ (f k x) ^ p - (f₀ x) ^ p)

/-- `L^{d/(d+r)}` convergence of cube averages on `boxClosed x0 L` (`1 ≤ d`, `0 < r`). -/
theorem tendsto_integral_cubeAverage_rpow {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (x0 : EuclideanSpace ℝ (Fin d))
    {L : ℝ} (hL : 0 < L) (hh_nn : ∀ x, 0 ≤ h x)
    (hh : IntegrableOn h (boxClosed x0 L) volume) : Tendsto (fun k : ℕ ↦
      ∫ ξ in boxClosed x0 L, (cubeAverage h x0 L k ξ) ^ ((d : ℝ) / ((d : ℝ) + r)))
      atTop (𝓝 (∫ ξ in boxClosed x0 L, (h ξ) ^ ((d : ℝ) / ((d : ℝ) + r)))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hfin : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (boxClosed x0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_boxClosed x0 hL.le]; exact ENNReal.ofReal_lt_top⟩
  exact tendsto_integral_rpow_of_tendsto_l1 (by positivity) ((div_le_one (by positivity)).mpr
    (by linarith)) (fun k ξ ↦ cubeAverage_nonneg hh_nn x0 L k ξ) hh_nn hh
    (Eventually.of_forall fun k ↦ (integrable_cubeAverage h x0 L k).integrableOn)
    (tendsto_integral_abs_sub_cubeAverage x0 hL hh)

end QuasiNormLp

/-! ### 4. Discrete Reverse Hölder and Localized Cube Step Lower Bound -/

section StepLowerBound

/-- Discrete reverse Hölder inequality for finite sums: for `a i ≥ 0`, `b i > 0`, `d, r > 0`,
`(∑ i ∈ s, a i ^ (d / (d + r))) ^ ((d + r) / d) ≤
  (∑ i ∈ s, a i * b i ^ (-r / d)) * (∑ i ∈ s, b i) ^ (r / d)`. -/
theorem finset_sum_rpow_le_reverse_holder {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i) {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    (∑ i ∈ s, a i ^ (d / (d + r))) ^ ((d + r) / d) ≤
      (∑ i ∈ s, a i * b i ^ (-r / d)) * (∑ i ∈ s, b i) ^ (r / d) := by
  let p : ℝ := (d + r) / d; let q : ℝ := (d + r) / r
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨(one_lt_div hd).mpr (by linarith),
    by simp only [p, q, inv_div, ← add_div]; exact div_self (by positivity)⟩
  let u : ι → ℝ := fun i ↦ (a i * b i ^ (-r / d)) ^ (d / (d + r))
  let v : ι → ℝ := fun i ↦ b i ^ (r / (d + r))
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := u) (g := v) hpq
    (fun i hi ↦ Real.rpow_nonneg (mul_nonneg (ha i hi) (Real.rpow_nonneg (hb i hi).le _)) _)
    (fun i hi ↦ Real.rpow_nonneg (hb i hi).le _)
  have hsum_uv : ∑ i ∈ s, u i * v i = ∑ i ∈ s, a i ^ (d / (d + r)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp only [u, v]
      rw [Real.mul_rpow (ha i hi) (Real.rpow_nonneg (hb i hi).le _),
        ← Real.rpow_mul (hb i hi).le, mul_assoc, ← Real.rpow_add (hb i hi), show (-r / d) *
          (d / (d + r)) + r / (d + r) = 0 by field_simp [hd.ne', (add_pos hd hr).ne']; ring,
        Real.rpow_zero, mul_one]
  have hsum_u : ∑ i ∈ s, u i ^ p = ∑ i ∈ s, a i * b i ^ (-r / d) :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp only [u, p]; rw [← Real.rpow_mul (mul_nonneg (ha i hi)
        (Real.rpow_nonneg (hb i hi).le _)), show (d / (d + r)) * ((d + r) / d) = 1 by
          field_simp [hd.ne', (add_pos hd hr).ne'], Real.rpow_one]
  have hsum_v : ∑ i ∈ s, v i ^ q = ∑ i ∈ s, b i := Finset.sum_congr rfl fun i hi ↦ by
    simp only [v, q]; rw [← Real.rpow_mul (hb i hi).le, show (r / (d + r)) * ((d + r) / r) = 1 by
      field_simp [hr.ne', (add_pos hd hr).ne'], Real.rpow_one]
  rw [hsum_uv, hsum_u, hsum_v] at hholder
  have hp_pos : 0 < p := by positivity
  have hrpow := Real.rpow_le_rpow (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _)
    hholder hp_pos.le
  have hA_nn : 0 ≤ ∑ i ∈ s, a i * b i ^ (-r / d) :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha i hi) (Real.rpow_nonneg (hb i hi).le _)
  have hB_nn : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg fun i hi ↦ (hb i hi).le
  rwa [Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _), ← Real.rpow_mul hA_nn,
    ← Real.rpow_mul hB_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one, show (1 / q) * p = r / d
      by simp only [p, q]; field_simp [hd.ne', hr.ne', (add_pos hd hr).ne']] at hrpow

theorem ofReal_hypercubeConstant {d : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (hypercubeConstant d N r) = hypercubeConstantENNReal d N r := by
  rw [hypercubeConstant_def, ENNReal.ofReal_toReal (hypercubeConstantENNReal_lt_top N hr).ne]

private lemma finset_inf'_ofReal_eq {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    s.inf' hs (fun a ↦ ENNReal.ofReal (f a)) = ENNReal.ofReal (s.inf' hs f) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t _ ht ih => rw [Finset.inf'_cons ht, ih, Finset.inf'_cons ht, ENNReal.ofReal_min]

private lemma finset_inf'_const_mul {α : Type*} {s : Finset α} (hs : s.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) (f : α → ℝ) : s.inf' hs (fun a ↦ c * f a) = c * s.inf' hs f := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t _ ht ih => rw [Finset.inf'_cons ht, ih, Finset.inf'_cons ht, mul_min_of_nonneg _ _ hc]

private lemma boxClosed_lintegral_seminormDist_ge {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r)
    (y0 : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s)
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (hΓ : Γ.Nonempty) {β : ℕ} (hcard : Γ.card ≤ β) :
    ENNReal.ofReal (s ^ ((d : ℝ) + r)) * unitCubeOptDistortion d N r β ≤
      ∫⁻ ξ in boxClosed y0 s, (Γ.inf' hΓ fun a ↦ seminormDist N ξ a) ^ r ∂volume := by
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦ y0 + s • u
  have hT_mp : MeasurePreserving T
      (ENNReal.ofReal (s ^ d) • (volume : Measure (EuclideanSpace ℝ (Fin d)))) volume := by
    refine (MeasureTheory.measurePreserving_add_left volume y0).comp
      ⟨(continuous_const_smul s).measurable, ?_⟩
    rw [Measure.map_smul _ (continuous_const_smul s).aemeasurable,
      Measure.map_addHaar_smul volume hs.ne', finrank_euclideanSpace_fin, abs_inv,
      abs_of_nonneg (pow_nonneg hs.le d), smul_smul, ← ENNReal.ofReal_mul (pow_nonneg hs.le d),
      mul_inv_cancel₀ (pow_ne_zero d hs.ne'), ENNReal.ofReal_one, one_smul]
  have hT_img : T '' unitCube d = boxClosed y0 s := by
    ext ξ; simp only [Set.mem_image, mem_unitCube_iff, mem_boxClosed_iff, Set.mem_Icc]
    refine ⟨fun ⟨u, hu, hEq⟩ i ↦ ?_, fun hξ ↦ ⟨s⁻¹ • (ξ - y0), fun i ↦ ?_, by
      ext i; simp only [T, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, add_sub_cancel]⟩⟩
    · subst hEq; simp only [T, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [(hu i).1], by nlinarith [(hu i).2]⟩
    · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      exact ⟨mul_nonneg (inv_nonneg.mpr hs.le) (by linarith [(hξ i).1]),
        by rw [← div_eq_inv_mul, div_le_one hs]; linarith [(hξ i).2]⟩
  let Γ' : Finset (EuclideanSpace ℝ (Fin d)) := Γ.image fun a ↦ s⁻¹ • (a - y0)
  have hΓ' : Γ'.Nonempty := hΓ.image _
  have hdist_eq : ∀ u : EuclideanSpace ℝ (Fin d), (Γ.inf' hΓ fun a ↦ seminormDist N (T u) a) ^ r =
      ENNReal.ofReal (s ^ r) * ENNReal.ofReal ((Γ'.inf' hΓ' fun b ↦ N (u - b)) ^ r) := fun u ↦ by
    have hsc : ∀ a, N (T u - a) = s * N (u - s⁻¹ • (a - y0)) := fun a ↦ by
      rw [show T u - a = s • (u - s⁻¹ • (a - y0)) by
        ext i; simp only [T, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hs.ne']; ring, map_smul_eq_mul, Real.norm_of_nonneg hs.le]
    have hnn' : 0 ≤ Γ'.inf' hΓ' fun b ↦ N (u - b) := by
      obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' hΓ' fun b ↦ N (u - b)
      rw [hb]; exact apply_nonneg N _
    simp only [seminormDist_apply, finset_inf'_ofReal_eq hΓ _]
    rw [show (Γ.inf' hΓ fun a ↦ N (T u - a)) = s * (Γ'.inf' hΓ' fun b ↦ N (u - b)) by
      simp_rw [hsc]; rw [Finset.inf'_image hΓ' _]; exact finset_inf'_const_mul hΓ hs.le _,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hs.le hnn') hr.le, Real.mul_rpow hs.le hnn',
      ENNReal.ofReal_mul (Real.rpow_nonneg hs.le r)]
  rw [← hT_img, ← hT_mp.setLIntegral_comp_emb ((Homeomorph.addLeft y0).measurableEmbedding.comp
    (measurableEmbedding_const_smul₀ hs.ne')) _ (unitCube d), Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul]
  simp_rw [hdist_eq]
  have hmeas : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((Γ'.inf' hΓ' fun b ↦ N (u - b)) ^ r) :=
    (continuous_finset_inf'_seminorm N Γ' hΓ').measurable.pow_const r |>.ennreal_ofReal
  rw [lintegral_const_mul _ hmeas, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs.le d),
    ← Real.rpow_natCast s d, ← Real.rpow_add hs]
  exact mul_le_mul_right (unitCubeOptDistortion_le d N r hΓ' ((Finset.card_image_le).trans hcard)) _

private lemma boxClosed_grid_approx {d : ℕ} (y0 : EuclideanSpace ℝ (Fin d)) {side : ℝ}
    (hside : 0 < side) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ G : Finset (EuclideanSpace ℝ (Fin d)), G.Nonempty ∧ G.card ≤ ℓ ^ d ∧
      ∀ ξ ∈ boxClosed y0 side, ∃ g ∈ G, ‖ξ - g‖ ≤ Real.sqrt d * (side / (2 * (ℓ : ℝ))) := by
  let gridPt : (Fin d → Fin ℓ) → EuclideanSpace ℝ (Fin d) := fun m ↦
    WithLp.toLp 2 (fun i ↦ y0 i + ((2 * ((m i : ℕ) : ℝ) + 1) / (2 * (ℓ : ℝ))) * side)
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  refine ⟨Finset.univ.image gridPt, ⟨gridPt (fun _ ↦ ⟨0, hℓ⟩),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    Finset.card_image_le.trans_eq (by simp [Fintype.card_pi, Fintype.card_fin]), fun ξ hξ ↦ ?_⟩
  have hcoord : ∀ i : Fin d, ∃ mi : Fin ℓ,
      |ξ i - (y0 i + ((2 * ((mi : ℕ) : ℝ) + 1) / (2 * (ℓ : ℝ))) * side)| ≤
        side / (2 * (ℓ : ℝ)) := fun i ↦ by
    have hξi := hξ i; simp only [Set.mem_Icc] at hξi
    let u : ℝ := (ξ i - y0 i) / side
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hξi.1) hside.le
    have hu1 : u ≤ 1 := (div_le_one hside).mpr (by linarith [hξi.2])
    let n0 : ℕ := min (ℓ - 1) (Nat.floor (u * (ℓ : ℝ)))
    refine ⟨⟨n0, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hℓ zero_lt_one)⟩, ?_⟩
    rw [show ξ i - (y0 i + ((2 * ((n0 : ℕ) : ℝ) + 1) / (2 * (ℓ : ℝ))) * side) =
        side * (u - (2 * (n0 : ℝ) + 1) / (2 * (ℓ : ℝ))) by
      simp only [u]; field_simp [hside.ne']; ring, abs_mul, abs_of_nonneg hside.le]
    have habs_u : |u - (2 * (n0 : ℝ) + 1) / (2 * (ℓ : ℝ))| ≤ 1 / (2 * (ℓ : ℝ)) := by
      by_cases hfl : Nat.floor (u * (ℓ : ℝ)) ≤ ℓ - 1
      · have hn0_eq : n0 = Nat.floor (u * (ℓ : ℝ)) := min_eq_right hfl
        have hlo : (n0 : ℝ) ≤ u * (ℓ : ℝ) := hn0_eq ▸ Nat.floor_le (mul_nonneg hu0 hℓ_pos.le)
        have hhi : u * (ℓ : ℝ) < (n0 : ℝ) + 1 := hn0_eq ▸ Nat.lt_floor_add_one (u * (ℓ : ℝ))
        rw [abs_le]; constructor
        · have := (div_le_iff₀ hℓ_pos).mpr hlo
          have : (2 * (n0 : ℝ) + 1) / (2 * (ℓ : ℝ)) - 1 / (2 * (ℓ : ℝ)) = (n0 : ℝ) / (ℓ : ℝ) := by
            ring
          linarith
        · have := (lt_div_iff₀ hℓ_pos).mpr hhi
          have : (2 * (n0 : ℝ) + 1) / (2 * (ℓ : ℝ)) + 1 / (2 * (ℓ : ℝ)) =
              ((n0 : ℝ) + 1) / (ℓ : ℝ) := by ring
          linarith
      · have hn0_eq : n0 = ℓ - 1 := min_eq_left (le_of_not_ge hfl)
        have hu_eq : u = 1 := le_antisymm hu1 (by
          simpa [div_self hℓ_pos.ne'] using (div_le_iff₀ hℓ_pos).mpr
            ((Nat.cast_le (α := ℝ).mpr (by omega : ℓ ≤ Nat.floor (u * (ℓ : ℝ)))).trans
              (Nat.floor_le (mul_nonneg hu0 hℓ_pos.le))))
        rw [hu_eq, show (n0 : ℝ) = (ℓ : ℝ) - 1 by rw [hn0_eq, Nat.cast_sub hℓ, Nat.cast_one],
          show 1 - (2 * ((ℓ : ℝ) - 1) + 1) / (2 * (ℓ : ℝ)) = 1 / (2 * (ℓ : ℝ)) by
            field_simp [hℓ_pos.ne']; ring, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left habs_u hside.le).trans_eq (by ring)
  choose m hm using hcoord; refine ⟨gridPt m, Finset.mem_image_of_mem _ (Finset.mem_univ m), ?_⟩
  rw [EuclideanSpace.norm_eq]
  have hsq_coord : ∑ i : Fin d, ‖(ξ - gridPt m) i‖ ^ 2 ≤
      ∑ _i : Fin d, (side / (2 * (ℓ : ℝ))) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    have hi : |(ξ - gridPt m) i| ≤ side / (2 * (ℓ : ℝ)) := by
      simpa [gridPt, PiLp.sub_apply] using hm i
    simpa only [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg ((ξ - gridPt m) i)]) hi
  have hsq : ∑ i : Fin d, ‖(ξ - gridPt m) i‖ ^ 2 ≤ (d : ℝ) * (side / (2 * (ℓ : ℝ))) ^ 2 :=
    hsq_coord.trans_eq (by simp)
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)])

/-- **Localized Lower Bound for Cube Step Functions**:
for `1 ≤ d`, positive-definite seminorm `N`, and `θ ∈ (0, 1/2)`, there exists `M ≥ 1`
(depending only on `d`, `N`, `θ`) bounding any cube step density's quantization distortion
from below in terms of `hypercubeConstantENNReal d N r` and the $L^{d/(d+r)}$-quasi-norm. -/
theorem localized_cube_step_lower_bound {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ {r : ℝ} (_ : 0 < r) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (_ : 0 < L)
        {k : ℕ} (_ : 1 ≤ k) (c : (Fin d → Fin k) → ℝ) (_ : ∀ j, 0 ≤ c j)
        (N_pts : ℕ) (Γ : Finset (EuclideanSpace ℝ (Fin d))) (hΓ : Γ.Nonempty)
        (_ : Γ.card ≤ N_pts),
        ENNReal.ofReal ((1 - 2 * θ) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r *
          ENNReal.ofReal (((N_pts : ℝ) + (k ^ d : ℝ) * (M : ℝ)) ^ (-r / (d : ℝ))) *
          ENNReal.ofReal ((∑ j, c j ^ ((d : ℝ) / ((d : ℝ) + r)) * (L / k) ^ d) ^
            (((d : ℝ) + r) / (d : ℝ))) ≤
          ∑ j, ENNReal.ofReal (c j) *
            ∫⁻ ξ in boxCell x0 L k j, (Γ.inf' hΓ fun a ↦ seminormDist N ξ a) ^ r ∂volume := by
  classical
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hequiv⟩ := seminorm_equiv_norm N hN
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hθ_pos : 0 < θ := hθ.1; have h12θ : 0 < 1 - 2 * θ := by linarith [hθ.2]
  let ℓ : ℕ := max 1 (Nat.ceil (c₂ * Real.sqrt d / (2 * c₁ * θ)))
  have hℓ1 : 1 ≤ ℓ := le_max_left 1 _
  have hℓ_bound : c₂ * Real.sqrt d / (2 * (ℓ : ℝ)) ≤ c₁ * θ := by
    have h1 : c₂ * Real.sqrt d ≤ (ℓ : ℝ) * (2 * c₁ * θ) :=
      (div_le_iff₀ (by positivity)).mp ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
    rw [div_le_iff₀ (by positivity)]; linarith
  let M : ℕ := ℓ ^ d; have hM1 : 1 ≤ M := Nat.one_le_pow d ℓ hℓ1
  refine ⟨M, hM1, fun {r} hr x0 {L} hL {k} hk c hc N_pts Γ hΓ hcard ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let η : ℝ := L / k; have hη : 0 < η := div_pos hL hk_pos
  let side : ℝ := (1 - 2 * θ) * η; have hside : 0 < side := mul_pos h12θ hη
  let orig : (Fin d → Fin k) → EuclideanSpace ℝ (Fin d) := fun j ↦
    WithLp.toLp 2 (fun i ↦ x0 i + (((j i : ℕ) : ℝ) + θ) * η)
  let D : (Fin d → Fin k) → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦ boxClosed (orig j) side
  have hD_sub_Ioo : ∀ j, D j ⊆ boxCellIoo x0 L k j := fun j ξ hξ i ↦ by
    have hξi := hξ i; simp only [Set.mem_Icc] at hξi
    rw [show orig j i = x0 i + (((j i : ℕ) : ℝ) + θ) * η from rfl] at hξi
    simp only [Set.mem_Ioo]; push_cast
    exact ⟨by nlinarith [hξi.1, mul_pos hθ_pos hη], by nlinarith [hξi.2, mul_pos hθ_pos hη]⟩
  have hD_out_dist : ∀ j, ∀ ξ ∈ D j, ∀ a ∉ boxCellIoo x0 L k j, c₁ * θ * η ≤ N (ξ - a) :=
    fun j ξ hξ a ha ↦ by
      simp only [mem_boxCellIoo_iff, Set.mem_Ioo, not_forall, not_and_or, not_lt] at ha
      obtain ⟨i, hi⟩ := ha; have hξi := hξ i; simp only [Set.mem_Icc] at hξi
      rw [show orig j i = x0 i + (((j i : ℕ) : ℝ) + θ) * η from rfl] at hξi
      have habs : θ * η ≤ |(ξ - a) i| := by
        simp only [PiLp.sub_apply]; rcases hi with hle | hle
        · exact (by nlinarith [hξi.1, hle] : θ * η ≤ ξ i - a i).trans (le_abs_self _)
        · rw [abs_sub_comm]; push_cast at hle
          exact (by nlinarith [hξi.2, hle] : θ * η ≤ a i - ξ i).trans (le_abs_self _)
      exact (mul_le_mul_of_nonneg_left (habs.trans (by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ - a) i)) hc₁.le).trans_eq'
          (mul_assoc _ _ _).symm |>.trans (hequiv (ξ - a)).1
  have hG_ex : ∀ j, ∃ G : Finset (EuclideanSpace ℝ (Fin d)), G.Nonempty ∧ G.card ≤ M ∧
      ∀ ξ ∈ D j, ∃ g ∈ G, N (ξ - g) ≤ c₁ * θ * η := fun j ↦ by
    obtain ⟨G, hGne, hGcard, hGnet⟩ := boxClosed_grid_approx (orig j) hside hℓ1
    refine ⟨G, hGne, hGcard, fun ξ hξ ↦ ?_⟩; obtain ⟨g, hg, hgn⟩ := hGnet ξ hξ
    have hside_le : side / (2 * (ℓ : ℝ)) ≤ η / (2 * (ℓ : ℝ)) := by
      simp only [side]; gcongr; nlinarith [hη]
    exact ⟨g, hg, (hequiv (ξ - g)).2.trans <| by
      calc c₂ * ‖ξ - g‖ ≤ c₂ * (Real.sqrt d * (side / (2 * (ℓ : ℝ)))) :=
            mul_le_mul_of_nonneg_left hgn hc₂.le
        _ ≤ c₂ * (Real.sqrt d * (η / (2 * (ℓ : ℝ)))) := by gcongr
        _ = (c₂ * Real.sqrt d / (2 * (ℓ : ℝ))) * η := by ring
        _ ≤ (c₁ * θ) * η := mul_le_mul_of_nonneg_right hℓ_bound hη.le⟩
  choose G hG_ne hG_card hG_net using hG_ex
  let Γ_j := fun j ↦ (Γ.filter (· ∈ boxCellIoo x0 L k j)) ∪ G j
  have hΓ_j_ne : ∀ j, (Γ_j j).Nonempty := fun j ↦ (hG_ne j).mono Finset.subset_union_right
  let β_j := fun j ↦ (Γ.filter (· ∈ boxCellIoo x0 L k j)).card + M
  have hβ_j_pos : ∀ j, 1 ≤ β_j j := fun j ↦ le_trans hM1 (Nat.le_add_left M _)
  have hsum_filter_le : ∑ j : Fin d → Fin k, (Γ.filter (· ∈ boxCellIoo x0 L k j)).card ≤ N_pts := by
    rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro a ha1 ha2
      simp only [Finset.mem_filter] at ha1 ha2
      exact Set.disjoint_left.mp (pairwiseDisjoint_boxCellIoo x0 L k
        (Set.mem_univ j₁) (Set.mem_univ j₂) hne) ha1.2 ha2.2)]
    exact (Finset.card_le_card fun a ha ↦ by
      rw [Finset.mem_biUnion] at ha; rcases ha with ⟨j, _, ha⟩
      exact (Finset.mem_filter.mp ha).1).trans hcard
  have hsum_β_le : ∑ j : Fin d → Fin k, (β_j j : ℝ) ≤ (N_pts : ℝ) + (k ^ d : ℝ) * (M : ℝ) := by
    exact_mod_cast (Finset.sum_add_distrib (s := Finset.univ)
      (f := fun j ↦ (Γ.filter (· ∈ boxCellIoo x0 L k j)).card) (g := fun _ ↦ M)).trans_le <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.add_le_add_right hsum_filter_le _
  have hinf_le : ∀ j, ∀ ξ ∈ D j, (Γ_j j).inf' (hΓ_j_ne j) (fun b ↦ seminormDist N ξ b) ≤
      Γ.inf' hΓ (fun a ↦ seminormDist N ξ a) := fun j ξ hξ ↦ by
    obtain ⟨a, ha, ha_min⟩ := Finset.exists_mem_eq_inf' hΓ fun a ↦ seminormDist N ξ a
    rw [ha_min]; by_cases ha_in : a ∈ boxCellIoo x0 L k j
    · exact Finset.inf'_le _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, ha_in⟩))
    · obtain ⟨g, hg, hg_le⟩ := hG_net j ξ hξ
      exact (Finset.inf'_le _ (Finset.mem_union_right _ hg)).trans <| by
        simp only [seminormDist_apply]
        exact ENNReal.ofReal_le_ofReal (hg_le.trans (hD_out_dist j ξ hξ a ha_in))
  have hcell_bound : ∀ j : Fin d → Fin k,
      ENNReal.ofReal ((1 - 2 * θ) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r *
        ENNReal.ofReal (η ^ ((d : ℝ) + r) * (β_j j : ℝ) ^ (-r / (d : ℝ))) ≤
        ∫⁻ ξ in boxCell x0 L k j, (Γ.inf' hΓ fun a ↦ seminormDist N ξ a) ^ r ∂volume := fun j ↦ by
    have hβ_pos : (0 : ℝ) < β_j j := by exact_mod_cast hβ_j_pos j
    have hopt_ge : ENNReal.ofReal ((β_j j : ℝ) ^ (-r / (d : ℝ))) * hypercubeConstantENNReal d N r ≤
        unitCubeOptDistortion d N r (β_j j) := by
      have hm := mul_le_mul_right (iInf₂_le (β_j j) (hβ_j_pos j) : hypercubeConstantENNReal d N r ≤
        ENNReal.ofReal ((β_j j : ℝ) ^ (r / (d : ℝ))) * unitCubeOptDistortion d N r (β_j j))
        (ENNReal.ofReal ((β_j j : ℝ) ^ (-r / (d : ℝ))))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hβ_pos.le _), ← Real.rpow_add hβ_pos,
        neg_div, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hm
      rwa [neg_div]
    calc ENNReal.ofReal ((1 - 2 * θ) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r *
          ENNReal.ofReal (η ^ ((d : ℝ) + r) * (β_j j : ℝ) ^ (-r / (d : ℝ)))
      _ = ENNReal.ofReal (side ^ ((d : ℝ) + r)) *
            (ENNReal.ofReal ((β_j j : ℝ) ^ (-r / (d : ℝ))) * hypercubeConstantENNReal d N r) := by
          rw [show side ^ ((d : ℝ) + r) = (1 - 2 * θ) ^ ((d : ℝ) + r) * η ^ ((d : ℝ) + r) from
            Real.mul_rpow h12θ.le hη.le, ENNReal.ofReal_mul (Real.rpow_nonneg h12θ.le _),
            ENNReal.ofReal_mul (Real.rpow_nonneg hη.le _)]; ring
      _ ≤ ENNReal.ofReal (side ^ ((d : ℝ) + r)) * unitCubeOptDistortion d N r (β_j j) :=
          mul_le_mul_right hopt_ge _
      _ ≤ ∫⁻ ξ in D j, ((Γ_j j).inf' (hΓ_j_ne j) fun b ↦ seminormDist N ξ b) ^ r ∂volume :=
          boxClosed_lintegral_seminormDist_ge N hr (orig j) hside (Γ_j j) (hΓ_j_ne j)
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (hG_card j) _))
      _ ≤ ∫⁻ ξ in boxCell x0 L k j, (Γ.inf' hΓ fun a ↦ seminormDist N ξ a) ^ r ∂volume :=
          (setLIntegral_mono' (measurableSet_boxClosed (orig j) side) fun ξ hξ ↦
            ENNReal.rpow_le_rpow (hinf_le j ξ hξ) hr.le).trans
            (lintegral_mono_set ((hD_sub_Ioo j).trans fun _ hξ i ↦ Set.Ioo_subset_Ico_self (hξ i)))
  let a : (Fin d → Fin k) → ℝ := fun j ↦ c j * η ^ ((d : ℝ) + r)
  let b : (Fin d → Fin k) → ℝ := fun j ↦ (β_j j : ℝ)
  have ha_nn : ∀ j ∈ (Finset.univ : Finset (Fin d → Fin k)), 0 ≤ a j :=
    fun j _ ↦ mul_nonneg (hc j) (Real.rpow_nonneg hη.le _)
  have hb_pos : ∀ j ∈ (Finset.univ : Finset (Fin d → Fin k)), 0 < b j :=
    fun j _ ↦ Nat.cast_pos.mpr (hβ_j_pos j)
  have hrev := finset_sum_rpow_le_reverse_holder Finset.univ ha_nn hb_pos hd_pos hr
  simp_rw [show ∀ j : Fin d → Fin k, a j ^ ((d : ℝ) / ((d : ℝ) + r)) =
      c j ^ ((d : ℝ) / ((d : ℝ) + r)) * (L / k) ^ d from fun j ↦ by
    simp only [a, η]; rw [Real.mul_rpow (hc j) (Real.rpow_nonneg hη.le _), ← Real.rpow_mul hη.le,
      mul_div_cancel₀ (d : ℝ) (by positivity), Real.rpow_natCast]] at hrev
  have hB_pos : 0 < (N_pts : ℝ) + (k ^ d : ℝ) * (M : ℝ) := by
    have h1 : (1 : ℝ) ≤ (k ^ d : ℝ) * (M : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.one_le_pow d k hk) hM1
    linarith [Nat.cast_nonneg (α := ℝ) N_pts]
  have hrev2 : ((N_pts : ℝ) + (k ^ d : ℝ) * (M : ℝ)) ^ (-r / (d : ℝ)) *
      (∑ j : Fin d → Fin k, c j ^ ((d : ℝ) / ((d : ℝ) + r)) * (L / k) ^ d) ^
        (((d : ℝ) + r) / (d : ℝ)) ≤ ∑ j : Fin d → Fin k, a j * b j ^ (-r / (d : ℝ)) := by
    have h2 := mul_le_mul_of_nonneg_left (hrev.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Finset.sum_nonneg fun j hj ↦ (hb_pos j hj).le) hsum_β_le (div_nonneg hr.le hd_pos.le))
      (Finset.sum_nonneg fun j hj ↦ mul_nonneg (ha_nn j hj) (Real.rpow_nonneg (hb_pos j hj).le _))))
      (Real.rpow_nonneg hB_pos.le (-r / (d : ℝ)))
    rwa [mul_left_comm, show ((N_pts : ℝ) + (k ^ d : ℝ) * (M : ℝ)) ^ (-r / (d : ℝ)) *
      ((N_pts : ℝ) + (k ^ d : ℝ) * (M : ℝ)) ^ (r / (d : ℝ)) = 1 by
        rw [← Real.rpow_add hB_pos, neg_div, neg_add_cancel, Real.rpow_zero], mul_one] at h2
  have hsum_ofReal : ENNReal.ofReal (∑ j : Fin d → Fin k, a j * b j ^ (-r / (d : ℝ))) =
      ∑ j : Fin d → Fin k, ENNReal.ofReal (c j) * ENNReal.ofReal
        (η ^ ((d : ℝ) + r) * (β_j j : ℝ) ^ (-r / (d : ℝ))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j hj ↦ mul_nonneg (ha_nn j hj)
      (Real.rpow_nonneg (hb_pos j hj).le _)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [a, b]; rw [mul_assoc, ENNReal.ofReal_mul (hc j)]
  calc ENNReal.ofReal ((1 - 2 * θ) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r *
        ENNReal.ofReal (((N_pts : ℝ) + (k ^ d : ℝ) * (M : ℝ)) ^ (-r / (d : ℝ))) * ENNReal.ofReal
          ((∑ j, c j ^ ((d : ℝ) / ((d : ℝ) + r)) * (L / k) ^ d) ^ (((d : ℝ) + r) / (d : ℝ)))
    _ ≤ (ENNReal.ofReal ((1 - 2 * θ) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r) *
          ENNReal.ofReal (∑ j : Fin d → Fin k, a j * b j ^ (-r / (d : ℝ))) := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB_pos.le _)]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hrev2) _
    _ = ∑ j : Fin d → Fin k, ENNReal.ofReal (c j) * (ENNReal.ofReal ((1 - 2 * θ) ^ ((d : ℝ) + r))
          * hypercubeConstantENNReal d N r * ENNReal.ofReal
            (η ^ ((d : ℝ) + r) * (β_j j : ℝ) ^ (-r / (d : ℝ)))) := by
        rw [hsum_ofReal, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j : Fin d → Fin k, ENNReal.ofReal (c j) *
          ∫⁻ ξ in boxCell x0 L k j, (Γ.inf' hΓ fun a ↦ seminormDist N ξ a) ^ r ∂volume :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_right (hcell_bound j) _

end StepLowerBound
end InformationTheory
end
