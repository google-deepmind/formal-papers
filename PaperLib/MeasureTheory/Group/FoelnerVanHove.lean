module

public import PaperLib.MeasureTheory.Group.SubexponentialGrowth
public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import TauCeti.MeasureTheory.Group.ModularCharacter

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Compact Følner Sequences, Temperedness, Asymptotic Density, and van Hove Sequences

Reusable Layer 3 infrastructure for compact left, right, and two-sided Følner sequences on locally
compact topological groups, Lindenstrauss tempered subsequences, upper and lower asymptotic density,
Tempelman's criterion and smoothing for van Hove sequences, and the uniform-lattice van Hove
sandwich.

## Main declarations

- **Compact Følner sequences & bridges**: `MeasureTheory.IsCompactLeftFolnerSeq`,
  `MeasureTheory.IsCompactRightFolnerSeq`, `MeasureTheory.IsTwoSidedFolnerSeq` (with `_def`,
  `_iff`, `.isCompact`, `.measure_pos`, `.measure_ne_top`, `.measure_toReal_pos`,
  `.tendsto_symmDiff_div`, `.comp_tendsto`, `.isFoelner`, `.isRightFolnerFamily`,
  `.modularCharacter_eq_one`, `.isMulRightInvariant`).
- **Tempered subsequences (Lindenstrauss)**: `MeasureTheory.IsTemperedSeq` (`_def`, `_iff`,
  `isTemperedSeq_count_finset_iff`), `MeasureTheory.IsCompactLeftFolnerSeq.exists_tempered_subseq`.
- **Upper and lower asymptotic density**: `MeasureTheory.upperAsympDensity` (`_def`, `_nonneg`,
  `_le_one`, `_mono`, `_union_le`, `_empty`, `_univ`, `_congr_symmDiff_zero`, `_comp_le`,
  `_count_finset`), `MeasureTheory.lowerAsympDensity` (`_def`, `_nonneg`, `_le_one`, `_empty`,
  `_mono`, `_le_upperAsympDensity`, `_count_finset`), and
  `MeasureTheory.sub_le_upperAsympDensity_inter_of_le_lowerAsympDensity`.
- **van Hove sequences, Tempelman criterion, smoothing, and uniform-lattice sandwich**:
  `MeasureTheory.folnerBoundary` (`_def`, `_mono_left`), `MeasureTheory.IsVanHoveSeq` (`_def`,
  `_iff`, `.isCompactLeftFolnerSeq`, `.comp_tendsto`),
  `MeasureTheory.isVanHoveSeq_iff_isCompactLeftFolnerSeq_and_exists_nhds`,
  `MeasureTheory.IsCompactLeftFolnerSeq.isVanHoveSeq_of_discreteTopology`,
  `MeasureTheory.IsCompactLeftFolnerSeq.isVanHoveSeq_mul_left`,
  `MeasureTheory.IsCompactLeftFolnerSeq.upperAsympDensity_mul_left_eq`,
  `MeasureTheory.IsVanHoveSeq.exists_uniformLattice_sandwich`.

## References

* Trevor Camper, Mishko Mitkovski, *A Semi-Classical Szegő-type Limit Theorem for Toeplitz
  Operators*, arXiv:2411.19298 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal NNReal Pointwise Topology symmDiff
open Filter MeasureTheory Set

namespace MeasureTheory

private lemma measure_image_mul_left {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] (g : G) (s : Set G) :
    μ ((g * ·) '' s) = μ s := by
  have h : (g * ·) '' s = (g⁻¹ * ·) ⁻¹' s := by
    ext y; exact ⟨fun ⟨z, hz, hzy⟩ ↦ by subst hzy; simpa using hz, fun hy ↦ ⟨g⁻¹ * y, hy, by simp⟩⟩
  rw [h, measure_preimage_mul]

private lemma toReal_measure_le_add_sdiff {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {s t : Set G} (hs : μ s ≠ ⊤) (ht : μ t ≠ ⊤) :
    (μ s).toReal ≤ (μ t).toReal + (μ (s \ t)).toReal := by
  have hsd : μ (s \ t) ≠ ⊤ := ne_top_of_le_ne_top hs (measure_mono sdiff_subset)
  rw [← ENNReal.toReal_add ht hsd]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht, hsd⟩)
    ((measure_mono fun x hx ↦ by by_cases hxt : x ∈ t <;> simp [hx, hxt]).trans
      (measure_union_le _ _))

/-! ### 1. Compact left, right, and two-sided Følner sequences -/

section CompactFolnerDef

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  (μ : Measure G) (F : ℕ → Set G)

/-- A sequence `F : ℕ → Set G` is a **compact left Følner sequence** with respect to `μ` if every
`F n` is compact of strictly positive measure and for every nonempty compact `K ⊆ G`,
$\mu((K \cdot F_n) \triangle F_n) / \mu(F_n) \to 0$ as $n \to \infty$. -/
def IsCompactLeftFolnerSeq : Prop :=
  (∀ n, IsCompact (F n)) ∧ (∀ n, 0 < μ (F n)) ∧
    ∀ K : Set G, IsCompact K → K.Nonempty →
      Tendsto (fun n ↦ (μ (symmDiff (K * F n) (F n))).toReal / (μ (F n)).toReal) atTop (𝓝 0)

/-- Definitional characterization of `MeasureTheory.IsCompactLeftFolnerSeq`. -/
theorem isCompactLeftFolnerSeq_def : IsCompactLeftFolnerSeq μ F ↔
    (∀ n, IsCompact (F n)) ∧ (∀ n, 0 < μ (F n)) ∧
      ∀ K : Set G, IsCompact K → K.Nonempty →
        Tendsto (fun n ↦ (μ (symmDiff (K * F n) (F n))).toReal / (μ (F n)).toReal)
          atTop (𝓝 0) := Iff.rfl

/-- Logical characterization of `MeasureTheory.IsCompactLeftFolnerSeq`. -/
@[simp, grind =]
theorem isCompactLeftFolnerSeq_iff : IsCompactLeftFolnerSeq μ F ↔
    (∀ n, IsCompact (F n)) ∧ (∀ n, 0 < μ (F n)) ∧
      ∀ K : Set G, IsCompact K → K.Nonempty →
        Tendsto (fun n ↦ (μ (symmDiff (K * F n) (F n))).toReal / (μ (F n)).toReal)
          atTop (𝓝 0) := Iff.rfl

/-- A sequence `F : ℕ → Set G` is a **compact right Følner sequence** with respect to `μ` if every
`F n` is compact of strictly positive measure and for every nonempty compact `K ⊆ G`,
$\mu((F_n \cdot K) \triangle F_n) / \mu(F_n) \to 0$ as $n \to \infty$. -/
def IsCompactRightFolnerSeq : Prop :=
  (∀ n, IsCompact (F n)) ∧ (∀ n, 0 < μ (F n)) ∧
    ∀ K : Set G, IsCompact K → K.Nonempty →
      Tendsto (fun n ↦ (μ (symmDiff (F n * K) (F n))).toReal / (μ (F n)).toReal) atTop (𝓝 0)

/-- Definitional characterization of `MeasureTheory.IsCompactRightFolnerSeq`. -/
theorem isCompactRightFolnerSeq_def : IsCompactRightFolnerSeq μ F ↔
    (∀ n, IsCompact (F n)) ∧ (∀ n, 0 < μ (F n)) ∧
      ∀ K : Set G, IsCompact K → K.Nonempty →
        Tendsto (fun n ↦ (μ (symmDiff (F n * K) (F n))).toReal / (μ (F n)).toReal)
          atTop (𝓝 0) := Iff.rfl

/-- Logical characterization of `MeasureTheory.IsCompactRightFolnerSeq`. -/
@[simp, grind =]
theorem isCompactRightFolnerSeq_iff : IsCompactRightFolnerSeq μ F ↔
    (∀ n, IsCompact (F n)) ∧ (∀ n, 0 < μ (F n)) ∧
      ∀ K : Set G, IsCompact K → K.Nonempty →
        Tendsto (fun n ↦ (μ (symmDiff (F n * K) (F n))).toReal / (μ (F n)).toReal)
          atTop (𝓝 0) := Iff.rfl

/-- A sequence `F : ℕ → Set G` is a **two-sided compact Følner sequence** with respect to `μ` if
it is simultaneously a compact left Følner sequence and a compact right Følner sequence. -/
def IsTwoSidedFolnerSeq : Prop :=
  IsCompactLeftFolnerSeq μ F ∧ IsCompactRightFolnerSeq μ F

/-- Definitional characterization of `MeasureTheory.IsTwoSidedFolnerSeq`. -/
theorem isTwoSidedFolnerSeq_def : IsTwoSidedFolnerSeq μ F ↔
    IsCompactLeftFolnerSeq μ F ∧ IsCompactRightFolnerSeq μ F := Iff.rfl

/-- Logical characterization of `MeasureTheory.IsTwoSidedFolnerSeq`. -/
@[simp, grind =]
theorem isTwoSidedFolnerSeq_iff : IsTwoSidedFolnerSeq μ F ↔
    IsCompactLeftFolnerSeq μ F ∧ IsCompactRightFolnerSeq μ F := Iff.rfl

end CompactFolnerDef

section CompactFolnerBasic

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {μ : Measure G} {F : ℕ → Set G}

namespace IsCompactLeftFolnerSeq

/-- Every member of a compact left Følner sequence is compact. -/
theorem isCompact (hF : IsCompactLeftFolnerSeq μ F) (n : ℕ) : IsCompact (F n) := hF.1 n

/-- Every member of a compact left Følner sequence has strictly positive measure. -/
theorem measure_pos (hF : IsCompactLeftFolnerSeq μ F) (n : ℕ) : 0 < μ (F n) := hF.2.1 n

/-- Every member of a compact left Følner sequence has finite measure. -/
theorem measure_ne_top [IsFiniteMeasureOnCompacts μ] (hF : IsCompactLeftFolnerSeq μ F) (n : ℕ) :
    μ (F n) ≠ ⊤ := (hF.isCompact n).measure_lt_top.ne

/-- Every member of a compact left Følner sequence has strictly positive finite real measure. -/
theorem measure_toReal_pos [IsFiniteMeasureOnCompacts μ] (hF : IsCompactLeftFolnerSeq μ F)
    (n : ℕ) : 0 < (μ (F n)).toReal :=
  ENNReal.toReal_pos (hF.measure_pos n).ne' (hF.measure_ne_top n)

/-- Relative left-product symmetric-difference decay for every nonempty compact set `K`. -/
theorem tendsto_symmDiff_div (hF : IsCompactLeftFolnerSeq μ F) {K : Set G} (hK : IsCompact K)
    (hKne : K.Nonempty) :
    Tendsto (fun n ↦ (μ (symmDiff (K * F n) (F n))).toReal / (μ (F n)).toReal) atTop (𝓝 0) :=
  hF.2.2 K hK hKne

/-- Pointwise left-translate symmetric-difference decay for every `g : G`. -/
theorem tendsto_smul_symmDiff_div (hF : IsCompactLeftFolnerSeq μ F) (g : G) :
    Tendsto (fun n ↦ (μ (symmDiff (g • F n) (F n))).toReal / (μ (F n)).toReal) atTop (𝓝 0) :=
  (hF.tendsto_symmDiff_div (isCompact_singleton (x := g)) (singleton_nonempty g)).congr fun _ ↦ by
    rw [singleton_mul]; rfl

/-- Permanence under reindexing by a map tending to infinity. -/
theorem comp_tendsto (hF : IsCompactLeftFolnerSeq μ F) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : IsCompactLeftFolnerSeq μ (F ∘ φ) :=
  ⟨fun n ↦ hF.isCompact (φ n), fun n ↦ hF.measure_pos (φ n),
    fun _ hK hKne ↦ (hF.tendsto_symmDiff_div hK hKne).comp hφ⟩

/-- Bridge to Mathlib's `IsFoelner`: on a Hausdorff Borel group with a locally finite measure,
every compact left Følner sequence satisfies `IsFoelner G μ atTop F`. -/
theorem isFoelner [T2Space G] [BorelSpace G] [IsFiniteMeasureOnCompacts μ] [ContinuousMul G]
    (hF : IsCompactLeftFolnerSeq μ F) : IsFoelner G μ atTop F where
  eventually_measurableSet := Eventually.of_forall fun n ↦ (hF.isCompact n).isClosed.measurableSet
  eventually_meas_ne_zero := Eventually.of_forall fun n ↦ (hF.measure_pos n).ne'
  eventually_meas_ne_top := Eventually.of_forall fun n ↦ hF.measure_ne_top n
  tendsto_meas_smul_symmDiff g := by
    have hof := ENNReal.tendsto_ofReal (hF.tendsto_smul_symmDiff_div g)
    rw [ENNReal.ofReal_zero] at hof
    refine hof.congr fun n ↦ ?_
    have hsymm_ne : μ (symmDiff (g • F n) (F n)) ≠ ⊤ :=
      measure_symmDiff_ne_top
        (((hF.isCompact n).image (continuous_const_mul g)).measure_lt_top.ne) (hF.measure_ne_top n)
    rw [ENNReal.ofReal_div_of_pos (hF.measure_toReal_pos n), ENNReal.ofReal_toReal hsymm_ne,
      ENNReal.ofReal_toReal (hF.measure_ne_top n)]

/-- For a compact left Følner sequence, $\mu((K \cdot F_n) \setminus F_n) / \mu(F_n) \to 0$
for every compact `K` (including `K = ∅`). -/
theorem tendsto_diff_div [IsFiniteMeasureOnCompacts μ] [ContinuousMul G]
    (hF : IsCompactLeftFolnerSeq μ F) {K : Set G} (hK : IsCompact K) :
    Tendsto (fun n ↦ (μ ((K * F n) \ F n)).toReal / (μ (F n)).toReal) atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · refine squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun n ↦ div_le_div_of_nonneg_right (ENNReal.toReal_mono
        (measure_symmDiff_ne_top (hK.mul (hF.isCompact n)).measure_lt_top.ne (hF.measure_ne_top n))
        (measure_mono subset_union_left)) ENNReal.toReal_nonneg)
      (hF.tendsto_symmDiff_div hK hKne)

/-- For a compact left Følner sequence and a compact set `K` containing `1`,
$\mu(K \cdot F_n) / \mu(F_n) \to 1$. -/
theorem tendsto_mul_div_one [IsFiniteMeasureOnCompacts μ] [ContinuousMul G]
    (hF : IsCompactLeftFolnerSeq μ F) {K : Set G} (hK : IsCompact K) (h1K : (1 : G) ∈ K) :
    Tendsto (fun n ↦ (μ (K * F n)).toReal / (μ (F n)).toReal) atTop (𝓝 1) := by
  have hup : Tendsto (fun n ↦ 1 + (μ ((K * F n) \ F n)).toReal / (μ (F n)).toReal)
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.add (hF.tendsto_diff_div hK)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [one_le_div (hF.measure_toReal_pos n)]
    exact ENNReal.toReal_mono (hK.mul (hF.isCompact n)).measure_lt_top.ne
      (measure_mono fun x hx ↦ Set.mem_mul.mpr ⟨1, h1K, x, hx, one_mul x⟩)
  · have hpos := hF.measure_toReal_pos n
    calc (μ (K * F n)).toReal / (μ (F n)).toReal
        ≤ ((μ (F n)).toReal + (μ ((K * F n) \ F n)).toReal) / (μ (F n)).toReal :=
          div_le_div_of_nonneg_right
            (toReal_measure_le_add_sdiff (hK.mul (hF.isCompact n)).measure_lt_top.ne
              (hF.measure_ne_top n)) hpos.le
      _ = 1 + (μ ((K * F n) \ F n)).toReal / (μ (F n)).toReal := by
          rw [add_div, div_self hpos.ne']

end IsCompactLeftFolnerSeq

namespace IsCompactRightFolnerSeq

/-- Every member of a compact right Følner sequence is compact. -/
theorem isCompact (hF : IsCompactRightFolnerSeq μ F) (n : ℕ) : IsCompact (F n) := hF.1 n

/-- Every member of a compact right Følner sequence has strictly positive measure. -/
theorem measure_pos (hF : IsCompactRightFolnerSeq μ F) (n : ℕ) : 0 < μ (F n) := hF.2.1 n

/-- Every member of a compact right Følner sequence has finite measure. -/
theorem measure_ne_top [IsFiniteMeasureOnCompacts μ] (hF : IsCompactRightFolnerSeq μ F) (n : ℕ) :
    μ (F n) ≠ ⊤ := (hF.isCompact n).measure_lt_top.ne

/-- Every member of a compact right Følner sequence has strictly positive finite real measure. -/
theorem measure_toReal_pos [IsFiniteMeasureOnCompacts μ] (hF : IsCompactRightFolnerSeq μ F)
    (n : ℕ) : 0 < (μ (F n)).toReal :=
  ENNReal.toReal_pos (hF.measure_pos n).ne' (hF.measure_ne_top n)

/-- Relative right-product symmetric-difference decay for every nonempty compact set `K`. -/
theorem tendsto_symmDiff_div (hF : IsCompactRightFolnerSeq μ F) {K : Set G} (hK : IsCompact K)
    (hKne : K.Nonempty) :
    Tendsto (fun n ↦ (μ (symmDiff (F n * K) (F n))).toReal / (μ (F n)).toReal) atTop (𝓝 0) :=
  hF.2.2 K hK hKne

/-- Pointwise right-translate symmetric-difference decay for every `g : G`. -/
theorem tendsto_mul_right_symmDiff_div (hF : IsCompactRightFolnerSeq μ F) (g : G) :
    Tendsto (fun n ↦ (μ (symmDiff (F n) ((· * g) '' F n))).toReal / (μ (F n)).toReal)
      atTop (𝓝 0) :=
  (hF.tendsto_symmDiff_div (isCompact_singleton (x := g)) (singleton_nonempty g)).congr fun _ ↦ by
    rw [mul_singleton, symmDiff_comm]

/-- Permanence under reindexing by a map tending to infinity. -/
theorem comp_tendsto (hF : IsCompactRightFolnerSeq μ F) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : IsCompactRightFolnerSeq μ (F ∘ φ) :=
  ⟨fun n ↦ hF.isCompact (φ n), fun n ↦ hF.measure_pos (φ n),
    fun _ hK hKne ↦ (hF.tendsto_symmDiff_div hK hKne).comp hφ⟩

/-- Bridge to `PaperLib.MeasureTheory.IsRightFolnerFamily`: a compact right Følner sequence whose
terms have nonempty interior is a right Følner family along `atTop` when `μ` is finite on
compacts. -/
theorem isRightFolnerFamily [IsFiniteMeasureOnCompacts μ] (hF : IsCompactRightFolnerSeq μ F)
    (hint : ∀ n, (interior (F n)).Nonempty) :
    PaperLib.MeasureTheory.IsRightFolnerFamily μ F atTop :=
  ⟨hF.isCompact, hint, hF.measure_pos, hF.measure_ne_top,
    fun g ↦ hF.tendsto_mul_right_symmDiff_div g⟩

/-- For a regular left Haar measure `μ`, the existence of a compact right Følner sequence forces
the modular character to be identically `1`. -/
theorem modularCharacter_eq_one [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]
    [μ.IsHaarMeasure] [μ.Regular] (hF : IsCompactRightFolnerSeq μ F) (g : G) :
    Measure.modularCharacter g = 1 := by
  have hmeas_right : ∀ n, μ ((· * g⁻¹) '' F n) = (Measure.modularCharacter g : ℝ≥0∞) * μ (F n) := by
    intro n
    have hpre : (· * g⁻¹) '' F n = (· * g) ⁻¹' F n := by
      ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa [mul_assoc] using hy,
        fun hx ↦ ⟨x * g, hx, by simp [mul_assoc]⟩⟩
    have hmap := (MeasurableEquiv.mulRight g).map_apply (μ := μ) (F n)
    rw [MeasurableEquiv.coe_mulRight] at hmap
    rw [hpre, ← hmap, congrArg (fun ν : Measure G ↦ ν (F n))
        (Measure.map_right_mul_eq_modularCharacter_smul_of_regular μ g),
      smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hdiff_le : ∀ n, |(Measure.modularCharacter g : ℝ) - 1| ≤
      (μ (symmDiff (F n) ((· * g⁻¹) '' F n))).toReal / (μ (F n)).toReal := fun n ↦ by
    have hpos := hF.measure_toReal_pos n
    have hFg_ne : μ ((· * g⁻¹) '' F n) ≠ ⊤ :=
      ((hF.isCompact n).image (continuous_mul_const g⁻¹)).measure_lt_top.ne
    have hsymm_ne := measure_symmDiff_ne_top (hF.measure_ne_top n) hFg_ne
    have h1 := toReal_measure_le_add_sdiff hFg_ne (hF.measure_ne_top n)
    have h2 := toReal_measure_le_add_sdiff (hF.measure_ne_top n) hFg_ne
    have hsd1 : (μ (((· * g⁻¹) '' F n) \ F n)).toReal ≤
        (μ (symmDiff (F n) ((· * g⁻¹) '' F n))).toReal :=
      ENNReal.toReal_mono hsymm_ne (measure_mono subset_union_right)
    have hsd2 : (μ (F n \ ((· * g⁻¹) '' F n))).toReal ≤
        (μ (symmDiff (F n) ((· * g⁻¹) '' F n))).toReal :=
      ENNReal.toReal_mono hsymm_ne (measure_mono subset_union_left)
    rw [hmeas_right n, ENNReal.toReal_mul, ENNReal.coe_toReal] at h1 h2
    rw [abs_le]
    exact ⟨by rw [neg_le, le_div_iff₀ hpos]; linarith, by rw [le_div_iff₀ hpos]; linarith⟩
  have heq : (Measure.modularCharacter g : ℝ) = 1 :=
    sub_eq_zero.mp (abs_nonpos_iff.mp
      (ge_of_tendsto' (hF.tendsto_mul_right_symmDiff_div g⁻¹) hdiff_le))
  exact_mod_cast heq

/-- Any regular left Haar measure admitting a compact right Følner sequence is right-invariant
(unimodular). -/
theorem isMulRightInvariant [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]
    [μ.IsHaarMeasure] [μ.Regular] (hF : IsCompactRightFolnerSeq μ F) :
    μ.IsMulRightInvariant :=
  ⟨fun g ↦ by
    rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular μ g,
      hF.modularCharacter_eq_one g, one_smul]⟩

end IsCompactRightFolnerSeq

namespace IsTwoSidedFolnerSeq

/-- A two-sided compact Følner sequence is a compact left Følner sequence. -/
theorem toLeft (hF : IsTwoSidedFolnerSeq μ F) : IsCompactLeftFolnerSeq μ F := hF.1

/-- A two-sided compact Følner sequence is a compact right Følner sequence. -/
theorem toRight (hF : IsTwoSidedFolnerSeq μ F) : IsCompactRightFolnerSeq μ F := hF.2

/-- Permanence under reindexing by a map tending to infinity. -/
theorem comp_tendsto (hF : IsTwoSidedFolnerSeq μ F) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : IsTwoSidedFolnerSeq μ (F ∘ φ) :=
  ⟨hF.1.comp_tendsto hφ, hF.2.comp_tendsto hφ⟩

/-- A locally compact group admitting a two-sided compact Følner sequence for a regular left Haar
measure is unimodular (`modularCharacter g = 1`). -/
theorem modularCharacter_eq_one [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]
    [μ.IsHaarMeasure] [μ.Regular] (hF : IsTwoSidedFolnerSeq μ F) (g : G) :
    Measure.modularCharacter g = 1 := hF.2.modularCharacter_eq_one g

/-- A regular left Haar measure admitting a two-sided compact Følner sequence is right-invariant. -/
theorem isMulRightInvariant [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]
    [μ.IsHaarMeasure] [μ.Regular] (hF : IsTwoSidedFolnerSeq μ F) : μ.IsMulRightInvariant :=
  hF.2.isMulRightInvariant

end IsTwoSidedFolnerSeq

end CompactFolnerBasic

/-! ### 2. Tempered sequences and Lindenstrauss's tempered subsequence theorem -/

section Tempered

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- A sequence `F : ℕ → Set G` is **tempered** (Shulman's condition) with respect to `μ` if there
exists $C > 0$ such that for every $n \in \mathbb{N}$,
$\mu\bigl(\bigcup_{k < n} F_k^{-1} F_n\bigr) \le C \, \mu(F_n)$ (in `ℝ≥0∞`, avoiding division by
zero or `⊤`). -/
def IsTemperedSeq (μ : Measure G) (F : ℕ → Set G) : Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∀ n : ℕ, μ (⋃ k < n, (F k)⁻¹ * F n) ≤ (C : ℝ≥0∞) * μ (F n)

/-- Definitional characterization of `MeasureTheory.IsTemperedSeq`. -/
theorem isTemperedSeq_def (μ : Measure G) (F : ℕ → Set G) : IsTemperedSeq μ F ↔
    ∃ C : ℝ≥0, 0 < C ∧ ∀ n : ℕ, μ (⋃ k < n, (F k)⁻¹ * F n) ≤ (C : ℝ≥0∞) * μ (F n) := Iff.rfl

/-- Logical characterization of `MeasureTheory.IsTemperedSeq`. -/
@[simp, grind =]
theorem isTemperedSeq_iff (μ : Measure G) (F : ℕ → Set G) : IsTemperedSeq μ F ↔
    ∃ C : ℝ≥0, 0 < C ∧ ∀ n : ℕ, μ (⋃ k < n, (F k)⁻¹ * F n) ≤ (C : ℝ≥0∞) * μ (F n) := Iff.rfl

/-- Characterization of temperedness for a sequence of finite subsets `F : ℕ → Finset G` with
respect to counting measure. -/
theorem isTemperedSeq_count_finset_iff [MeasurableSingletonClass G] [DecidableEq G]
    (F : ℕ → Finset G) :
    IsTemperedSeq Measure.count (fun n ↦ (F n : Set G)) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        (((Finset.range n).biUnion fun k ↦ (F k)⁻¹ * F n).card : ℝ) ≤ C * ((F n).card : ℝ) := by
  have hbi : ∀ n, (⋃ k < n, ((F k : Set G)⁻¹ * (F n : Set G))) =
      (((Finset.range n).biUnion fun k ↦ (F k)⁻¹ * F n : Finset G) : Set G) := fun n ↦ by
    ext x
    simp only [mem_iUnion, Set.mem_mul, Set.mem_inv, Finset.mem_coe, Finset.coe_biUnion,
      Finset.mem_range, Finset.mem_mul, Finset.mem_inv]
    constructor
    · rintro ⟨k, hk, a, ha, b, hb, rfl⟩
      exact ⟨k, hk, a, ⟨a⁻¹, ha, inv_inv a⟩, b, hb, rfl⟩
    · rintro ⟨k, hk, a, ⟨y, hy, rfl⟩, b, hb, rfl⟩
      exact ⟨k, hk, y⁻¹, by simpa using hy, b, hb, rfl⟩
  constructor
  · rintro ⟨C, hCpos, hC⟩
    refine ⟨(C : ℝ), hCpos, fun n ↦ ?_⟩
    have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp [Measure.count_apply_finset])) (hC n)
    rw [hbi n, Measure.count_apply_finset, Measure.count_apply_finset, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hle
    exact hle
  · rintro ⟨C, hCpos, hC⟩
    let c : ℝ≥0 := ⟨C, hCpos.le⟩
    refine ⟨c, hCpos, fun n ↦ ?_⟩
    rw [hbi n, Measure.count_apply_finset, Measure.count_apply_finset]
    have hn := hC n
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul hCpos.le,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_eq_coe_nnreal hCpos.le] at hn
    exact hn

/-- **Lindenstrauss's tempered subsequence lemma**: every compact left Følner sequence on a
locally finite topological group admits a strictly increasing subsequence that is tempered (with
constant `2`). -/
theorem IsCompactLeftFolnerSeq.exists_tempered_subseq [TopologicalSpace G] [IsTopologicalGroup G]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {F : ℕ → Set G}
    (hF : IsCompactLeftFolnerSeq μ F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsTemperedSeq μ (F ∘ φ) := by
  classical
  have hstep : ∀ L : List ℕ,
      ∃ m > L.foldr max 0,
        μ ((⋃ k ∈ L, (F k)⁻¹) * F m) ≤ (2 : ℝ≥0∞) * μ (F m) := fun L ↦ by
    let K : Set G := ⋃ k ∈ L, (F k)⁻¹
    have hK : IsCompact K := L.finite_toSet.isCompact_biUnion fun k _ ↦ (hF.isCompact k).inv
    have hlim := hF.tendsto_diff_div hK
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
    let m := max M (L.foldr max 0 + 1)
    refine ⟨m, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _), ?_⟩
    have hm := hM m (le_max_left _ _)
    have hm_le : (μ ((K * F m) \ F m)).toReal ≤ (μ (F m)).toReal :=
      (div_lt_one (hF.measure_toReal_pos m)).mp hm |>.le
    have hdiff_fin : μ ((K * F m) \ F m) ≠ ⊤ :=
      ne_top_of_le_ne_top (hK.mul (hF.isCompact m)).measure_lt_top.ne (measure_mono sdiff_subset)
    have hdiff_le : μ ((K * F m) \ F m) ≤ μ (F m) :=
      (ENNReal.toReal_le_toReal hdiff_fin (hF.measure_ne_top m)).mp hm_le
    calc μ (K * F m)
        ≤ μ (F m) + μ ((K * F m) \ F m) :=
          (measure_mono fun x hx ↦ by by_cases hxF : x ∈ F m <;> simp [hx, hxF]).trans
            (measure_union_le _ _)
      _ ≤ μ (F m) + μ (F m) := add_le_add le_rfl hdiff_le
      _ = (2 : ℝ≥0∞) * μ (F m) := (two_mul (μ (F m))).symm
  let next (L : List ℕ) : ℕ := Classical.choose (hstep L)
  let hist : ℕ → List ℕ := Nat.rec [] fun _ L ↦ next L :: L
  let φ : ℕ → ℕ := fun n ↦ next (hist n)
  have hnext_gt : ∀ L, L.foldr max 0 < next L := fun L ↦ (Classical.choose_spec (hstep L)).1
  have hnext_meas : ∀ L, μ ((⋃ k ∈ L, (F k)⁻¹) * F (next L)) ≤ (2 : ℝ≥0∞) * μ (F (next L)) :=
    fun L ↦ (Classical.choose_spec (hstep L)).2
  have hlt_succ : ∀ n, φ n < φ (n + 1) := fun n ↦
    lt_of_le_of_lt (le_max_left _ _) (hnext_gt (hist (n + 1)))
  have hmem_hist : ∀ {k n : ℕ}, k < n → φ k ∈ hist n := by
    intro k n hkn
    induction n with
    | zero => exact (Nat.not_lt_zero k hkn).elim
    | succ n ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with hk | rfl
        · exact List.mem_cons_of_mem _ (ih hk)
        · exact List.mem_cons_self
  refine ⟨φ, strictMono_nat_of_lt_succ hlt_succ, 2, two_pos, fun n ↦ ?_⟩
  refine (measure_mono fun x hx ↦ ?_).trans (hnext_meas (hist n))
  obtain ⟨k, hk, hx'⟩ := mem_iUnion₂.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx'
  exact Set.mem_mul.mpr ⟨a, mem_iUnion₂.mpr ⟨φ k, hmem_hist hk, ha⟩, b, hb, rfl⟩

end Tempered

/-! ### 3. Upper and lower asymptotic density -/

section AsympDensity

variable {G : Type*} [MeasurableSpace G]

private noncomputable def densityRatio (μ : Measure G) (F : ℕ → Set G) (E : Set G) (n : ℕ) : ℝ :=
  if μ (F n) = 0 ∨ μ (F n) = ⊤ then 0 else (μ (E ∩ F n)).toReal / (μ (F n)).toReal

private lemma densityRatio_nonneg (μ : Measure G) (F : ℕ → Set G) (E : Set G) (n : ℕ) :
    0 ≤ densityRatio μ F E n := by
  dsimp only [densityRatio]
  split_ifs
  · exact le_rfl
  · exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma densityRatio_le_one (μ : Measure G) (F : ℕ → Set G) (E : Set G) (n : ℕ) :
    densityRatio μ F E n ≤ 1 := by
  dsimp only [densityRatio]
  split_ifs with h
  · exact zero_le_one
  · push Not at h
    exact (div_le_one (ENNReal.toReal_pos h.1 h.2)).mpr
      (ENNReal.toReal_mono h.2 (measure_mono inter_subset_right))

private lemma densityRatio_isBoundedUnder (μ : Measure G) (F : ℕ → Set G) (E : Set G) :
    IsBoundedUnder (· ≤ ·) atTop (densityRatio μ F E) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ densityRatio_le_one μ F E n)⟩

private lemma densityRatio_isBoundedUnder_ge (μ : Measure G) (F : ℕ → Set G) (E : Set G) :
    IsBoundedUnder (· ≥ ·) atTop (densityRatio μ F E) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ densityRatio_nonneg μ F E n)⟩

private lemma densityRatio_isCoboundedUnder (μ : Measure G) (F : ℕ → Set G) (E : Set G) :
    IsCoboundedUnder (· ≤ ·) atTop (densityRatio μ F E) :=
  isCoboundedUnder_le_of_le atTop fun n ↦ densityRatio_nonneg μ F E n

private lemma densityRatio_isCoboundedUnder_ge (μ : Measure G) (F : ℕ → Set G) (E : Set G) :
    IsCoboundedUnder (· ≥ ·) atTop (densityRatio μ F E) :=
  isCoboundedUnder_ge_of_le atTop fun n ↦ densityRatio_le_one μ F E n

/-- The **upper asymptotic density** of a subset `E ⊆ G` along a sequence of sets `F : ℕ → Set G`
with respect to a measure `μ : Measure G`, guarded against `μ (F n) = 0 ∨ μ (F n) = ⊤`:
$\overline{d}_F(E) = \limsup_{n \to \infty} \mu(E \cap F_n) / \mu(F_n)$. -/
noncomputable def upperAsympDensity (μ : Measure G) (F : ℕ → Set G) (E : Set G) : ℝ :=
  Filter.limsup (fun n ↦ if μ (F n) = 0 ∨ μ (F n) = ⊤ then (0 : ℝ)
    else (μ (E ∩ F n)).toReal / (μ (F n)).toReal) atTop

/-- Definitional equation for `MeasureTheory.upperAsympDensity`. -/
theorem upperAsympDensity_def (μ : Measure G) (F : ℕ → Set G) (E : Set G) :
    upperAsympDensity μ F E =
      Filter.limsup (fun n ↦ if μ (F n) = 0 ∨ μ (F n) = ⊤ then (0 : ℝ)
        else (μ (E ∩ F n)).toReal / (μ (F n)).toReal) atTop := rfl

/-- The **lower asymptotic density** of a subset `E ⊆ G` along a sequence of sets `F : ℕ → Set G`
with respect to a measure `μ : Measure G`, guarded against `μ (F n) = 0 ∨ μ (F n) = ⊤`:
$\underline{d}_F(E) = \liminf_{n \to \infty} \mu(E \cap F_n) / \mu(F_n)$. -/
noncomputable def lowerAsympDensity (μ : Measure G) (F : ℕ → Set G) (E : Set G) : ℝ :=
  Filter.liminf (fun n ↦ if μ (F n) = 0 ∨ μ (F n) = ⊤ then (0 : ℝ)
    else (μ (E ∩ F n)).toReal / (μ (F n)).toReal) atTop

/-- Definitional equation for `MeasureTheory.lowerAsympDensity`. -/
theorem lowerAsympDensity_def (μ : Measure G) (F : ℕ → Set G) (E : Set G) :
    lowerAsympDensity μ F E =
      Filter.liminf (fun n ↦ if μ (F n) = 0 ∨ μ (F n) = ⊤ then (0 : ℝ)
        else (μ (E ∩ F n)).toReal / (μ (F n)).toReal) atTop := rfl

private lemma upperAsympDensity_eq (μ : Measure G) (F : ℕ → Set G) (E : Set G) :
    upperAsympDensity μ F E = Filter.limsup (densityRatio μ F E) atTop := rfl

private lemma lowerAsympDensity_eq (μ : Measure G) (F : ℕ → Set G) (E : Set G) :
    lowerAsympDensity μ F E = Filter.liminf (densityRatio μ F E) atTop := rfl

/-- Upper asymptotic density is always nonnegative. -/
theorem upperAsympDensity_nonneg (μ : Measure G) (F : ℕ → Set G) (E : Set G) :
    0 ≤ upperAsympDensity μ F E := by
  rw [upperAsympDensity_eq]
  exact le_limsup_of_le (densityRatio_isBoundedUnder μ F E) fun _ hb ↦ by
    obtain ⟨n, hn⟩ := hb.exists; exact (densityRatio_nonneg μ F E n).trans hn

/-- Upper asymptotic density is always at most `1`. -/
theorem upperAsympDensity_le_one (μ : Measure G) (F : ℕ → Set G) (E : Set G) :
    upperAsympDensity μ F E ≤ 1 := by
  rw [upperAsympDensity_eq]
  exact limsup_le_of_le (densityRatio_isCoboundedUnder μ F E)
    (Eventually.of_forall fun n ↦ densityRatio_le_one μ F E n)

/-- Lower asymptotic density is always nonnegative. -/
theorem lowerAsympDensity_nonneg (μ : Measure G) (F : ℕ → Set G) (E : Set G) :
    0 ≤ lowerAsympDensity μ F E := by
  rw [lowerAsympDensity_eq]
  exact le_liminf_of_le (densityRatio_isCoboundedUnder_ge μ F E)
    (Eventually.of_forall fun n ↦ densityRatio_nonneg μ F E n)

/-- Lower asymptotic density is always at most `1`. -/
theorem lowerAsympDensity_le_one (μ : Measure G) (F : ℕ → Set G) (E : Set G) :
    lowerAsympDensity μ F E ≤ 1 := by
  rw [lowerAsympDensity_eq]
  exact liminf_le_of_le (densityRatio_isBoundedUnder_ge μ F E) fun _ hb ↦ by
    obtain ⟨n, hn⟩ := hb.exists; exact hn.trans (densityRatio_le_one μ F E n)

/-- Lower asymptotic density is at most upper asymptotic density. -/
theorem lowerAsympDensity_le_upperAsympDensity (μ : Measure G) (F : ℕ → Set G) (E : Set G) :
    lowerAsympDensity μ F E ≤ upperAsympDensity μ F E := by
  rw [lowerAsympDensity_eq, upperAsympDensity_eq]
  exact liminf_le_limsup (densityRatio_isBoundedUnder μ F E) (densityRatio_isBoundedUnder_ge μ F E)

/-- The upper asymptotic density of the empty set is `0`. -/
@[simp]
theorem upperAsympDensity_empty (μ : Measure G) (F : ℕ → Set G) :
    upperAsympDensity μ F ∅ = 0 := by simp [upperAsympDensity_def]

/-- The lower asymptotic density of the empty set is `0`. -/
@[simp]
theorem lowerAsympDensity_empty (μ : Measure G) (F : ℕ → Set G) :
    lowerAsympDensity μ F ∅ = 0 := by simp [lowerAsympDensity_def]

/-- The upper asymptotic density of `Set.univ` is `1` whenever `0 < μ (F n) < ⊤` eventually. -/
theorem upperAsympDensity_univ (μ : Measure G) (F : ℕ → Set G)
    (hF : ∀ᶠ n in atTop, 0 < μ (F n) ∧ μ (F n) < ⊤) :
    upperAsympDensity μ F Set.univ = 1 := by
  have heq : densityRatio μ F Set.univ =ᶠ[atTop] fun _ ↦ (1 : ℝ) :=
    hF.mono fun n ⟨hpos, hlt⟩ ↦ by
      simp [densityRatio, hpos.ne', hlt.ne, div_self (ENNReal.toReal_pos hpos.ne' hlt.ne).ne']
  rw [upperAsympDensity_eq, limsup_congr heq, limsup_const]

/-- Monotonicity of upper asymptotic density with respect to set inclusion. -/
theorem upperAsympDensity_mono (μ : Measure G) (F : ℕ → Set G) {E₁ E₂ : Set G} (h : E₁ ⊆ E₂) :
    upperAsympDensity μ F E₁ ≤ upperAsympDensity μ F E₂ := by
  rw [upperAsympDensity_eq, upperAsympDensity_eq]
  exact limsup_le_limsup (Eventually.of_forall fun n ↦ by
    dsimp only [densityRatio]
    split_ifs with h0
    · exact le_rfl
    · push Not at h0
      exact div_le_div_of_nonneg_right
        (ENNReal.toReal_mono (ne_top_of_le_ne_top h0.2 (measure_mono inter_subset_right))
          (measure_mono (inter_subset_inter_left (F n) h)))
        ENNReal.toReal_nonneg)
    (densityRatio_isCoboundedUnder μ F E₁) (densityRatio_isBoundedUnder μ F E₂)

/-- Monotonicity of lower asymptotic density with respect to set inclusion. -/
theorem lowerAsympDensity_mono (μ : Measure G) (F : ℕ → Set G) {E₁ E₂ : Set G} (h : E₁ ⊆ E₂) :
    lowerAsympDensity μ F E₁ ≤ lowerAsympDensity μ F E₂ := by
  rw [lowerAsympDensity_eq, lowerAsympDensity_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n ↦ by
    dsimp only [densityRatio]
    split_ifs with h0
    · exact le_rfl
    · push Not at h0
      exact div_le_div_of_nonneg_right
        (ENNReal.toReal_mono (ne_top_of_le_ne_top h0.2 (measure_mono inter_subset_right))
          (measure_mono (inter_subset_inter_left (F n) h)))
        ENNReal.toReal_nonneg)
    (densityRatio_isBoundedUnder_ge μ F E₁) (densityRatio_isCoboundedUnder_ge μ F E₂)

/-- Finite subadditivity of upper asymptotic density. -/
theorem upperAsympDensity_union_le (μ : Measure G) (F : ℕ → Set G) (E₁ E₂ : Set G) :
    upperAsympDensity μ F (E₁ ∪ E₂) ≤
      upperAsympDensity μ F E₁ + upperAsympDensity μ F E₂ := by
  have hle : ∀ n, densityRatio μ F (E₁ ∪ E₂) n ≤
      densityRatio μ F E₁ n + densityRatio μ F E₂ n := fun n ↦ by
    dsimp only [densityRatio]
    split_ifs with h0
    · norm_num
    · push Not at h0
      have h1 : μ (E₁ ∩ F n) ≠ ⊤ := ne_top_of_le_ne_top h0.2 (measure_mono inter_subset_right)
      have h2 : μ (E₂ ∩ F n) ≠ ⊤ := ne_top_of_le_ne_top h0.2 (measure_mono inter_subset_right)
      rw [← add_div, union_inter_distrib_right]
      refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
      rw [← ENNReal.toReal_add h1 h2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (measure_union_le _ _)
  calc upperAsympDensity μ F (E₁ ∪ E₂)
      ≤ Filter.limsup (fun n ↦ densityRatio μ F E₁ n + densityRatio μ F E₂ n) atTop := by
        rw [upperAsympDensity_eq]
        exact limsup_le_limsup (Eventually.of_forall hle)
          (densityRatio_isCoboundedUnder μ F (E₁ ∪ E₂))
          ⟨2, eventually_map.mpr (Eventually.of_forall fun n ↦ by
            linarith [densityRatio_le_one μ F E₁ n, densityRatio_le_one μ F E₂ n])⟩
    _ ≤ upperAsympDensity μ F E₁ + upperAsympDensity μ F E₂ := by
        rw [upperAsympDensity_eq, upperAsympDensity_eq]
        exact limsup_add_le (densityRatio_isBoundedUnder_ge μ F E₁)
          (densityRatio_isBoundedUnder μ F E₁)
          (densityRatio_isCoboundedUnder μ F E₂) (densityRatio_isBoundedUnder μ F E₂)

/-- Passing to a subsequence can only decrease upper asymptotic density. -/
theorem upperAsympDensity_comp_le (μ : Measure G) (F : ℕ → Set G) (E : Set G)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    upperAsympDensity μ (F ∘ φ) E ≤ upperAsympDensity μ F E := by
  rw [upperAsympDensity_eq, upperAsympDensity_eq]
  exact limsup_le_limsup_of_le hφ (densityRatio_isCoboundedUnder μ (F ∘ φ) E)
    (densityRatio_isBoundedUnder μ F E)

/-- Two sets whose symmetric difference has zero upper asymptotic density have the same upper
asymptotic density. -/
theorem upperAsympDensity_congr_symmDiff_zero (μ : Measure G) (F : ℕ → Set G) {E₁ E₂ : Set G}
    (hdiff : upperAsympDensity μ F (symmDiff E₁ E₂) = 0) :
    upperAsympDensity μ F E₁ = upperAsympDensity μ F E₂ := by
  have hle : ∀ {A B : Set G}, upperAsympDensity μ F (symmDiff A B) = 0 →
      upperAsympDensity μ F A ≤ upperAsympDensity μ F B := fun {A B} hd ↦ by
    have hsub : A ⊆ B ∪ symmDiff A B := fun x hx ↦ by
      by_cases hB : x ∈ B
      · exact Or.inl hB
      · exact Or.inr (Or.inl ⟨hx, hB⟩)
    calc upperAsympDensity μ F A
        ≤ upperAsympDensity μ F (B ∪ symmDiff A B) := upperAsympDensity_mono μ F hsub
      _ ≤ upperAsympDensity μ F B + upperAsympDensity μ F (symmDiff A B) :=
          upperAsympDensity_union_le μ F _ _
      _ = upperAsympDensity μ F B := by rw [hd, add_zero]
  exact le_antisymm (hle hdiff) (hle (by rwa [symmDiff_comm]))

/-- Evaluation of `upperAsympDensity` for counting measure along a sequence of finite sets
`F : ℕ → Finset G`. -/
theorem upperAsympDensity_count_finset [MeasurableSingletonClass G] (F : ℕ → Finset G) (E : Set G) :
    upperAsympDensity Measure.count (fun n ↦ (F n : Set G)) E =
      Filter.limsup (fun n ↦ ((E ∩ (F n : Set G)).ncard : ℝ) / ((F n).card : ℝ)) atTop := by
  rw [upperAsympDensity_eq]
  congr 1; funext n
  dsimp only [densityRatio]
  by_cases hcard : (F n).card = 0
  · simp [Measure.count_apply_finset, hcard]
  · have hsub : (E ∩ (F n : Set G)).Finite := (F n).finite_toSet.subset inter_subset_right
    rw [Measure.count_apply_finite _ hsub, Measure.count_apply_finset,
      Set.ncard_eq_toFinset_card _ hsub]
    simp [hcard]

/-- Evaluation of `lowerAsympDensity` for counting measure along a sequence of finite sets
`F : ℕ → Finset G`. -/
theorem lowerAsympDensity_count_finset [MeasurableSingletonClass G] (F : ℕ → Finset G) (E : Set G) :
    lowerAsympDensity Measure.count (fun n ↦ (F n : Set G)) E =
      Filter.liminf (fun n ↦ ((E ∩ (F n : Set G)).ncard : ℝ) / ((F n).card : ℝ)) atTop := by
  rw [lowerAsympDensity_eq]
  congr 1; funext n
  dsimp only [densityRatio]
  by_cases hcard : (F n).card = 0
  · simp [Measure.count_apply_finset, hcard]
  · have hsub : (E ∩ (F n : Set G)).Finite := (F n).finite_toSet.subset inter_subset_right
    rw [Measure.count_apply_finite _ hsub, Measure.count_apply_finset,
      Set.ncard_eq_toFinset_card _ hsub]
    simp [hcard]

/-- Pigeonhole intersection bound for densities: if `d ≤ lowerAsympDensity μ F J` and
`1 - ν ≤ upperAsympDensity μ F B` for a measurable set `B` along a sequence with `0 < μ (F n) < ⊤`
eventually, then `d - ν ≤ upperAsympDensity μ F (J ∩ B)`. -/
theorem sub_le_upperAsympDensity_inter_of_le_lowerAsympDensity (μ : Measure G) (F : ℕ → Set G)
    {J B : Set G} {d ν : ℝ} (hB : MeasurableSet B)
    (hF : ∀ᶠ n in atTop, 0 < μ (F n) ∧ μ (F n) < ⊤)
    (hd : d ≤ lowerAsympDensity μ F J) (hBν : 1 - ν ≤ upperAsympDensity μ F B) :
    d - ν ≤ upperAsympDensity μ F (J ∩ B) := by
  have hev : ∀ᶠ n in atTop,
      densityRatio μ F B n + densityRatio μ F J n - 1 ≤ densityRatio μ F (J ∩ B) n := by
    filter_upwards [hF] with n ⟨hpos, hlt⟩
    have h0 : ¬ (μ (F n) = 0 ∨ μ (F n) = ⊤) := not_or.mpr ⟨hpos.ne', hlt.ne⟩
    simp only [densityRatio, h0, ↓reduceIte]
    have hposR : 0 < (μ (F n)).toReal := ENNReal.toReal_pos hpos.ne' hlt.ne
    have hsplit : μ (F n ∩ B) + μ (F n \ B) = μ (F n) := measure_inter_add_sdiff (F n) hB
    have hFB_ne : μ (F n ∩ B) ≠ ⊤ := ne_top_of_le_ne_top hlt.ne (measure_mono inter_subset_left)
    have hFs_ne : μ (F n \ B) ≠ ⊤ := ne_top_of_le_ne_top hlt.ne (measure_mono sdiff_subset)
    have hreal_split : (μ (B ∩ F n)).toReal + (μ (F n \ B)).toReal = (μ (F n)).toReal := by
      rw [inter_comm B (F n), ← ENNReal.toReal_add hFB_ne hFs_ne, hsplit]
    have hcov : μ (J ∩ F n) ≤ μ ((J ∩ B) ∩ F n) + μ (F n \ B) := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      rintro x ⟨hxJ, hxF⟩
      by_cases hxB : x ∈ B
      · exact Or.inl ⟨⟨hxJ, hxB⟩, hxF⟩
      · exact Or.inr ⟨hxF, hxB⟩
    have hJB_ne : μ ((J ∩ B) ∩ F n) ≠ ⊤ :=
      ne_top_of_le_ne_top hlt.ne (measure_mono inter_subset_right)
    have hreal_cov : (μ (J ∩ F n)).toReal ≤ (μ ((J ∩ B) ∩ F n)).toReal + (μ (F n \ B)).toReal := by
      rw [← ENNReal.toReal_add hJB_ne hFs_ne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hJB_ne, hFs_ne⟩) hcov
    rw [sub_le_iff_le_add, ← div_self hposR.ne', ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hposR.le
  have hsum : upperAsympDensity μ F B + lowerAsympDensity μ F J ≤
      Filter.limsup (fun n ↦ densityRatio μ F B n + densityRatio μ F J n) atTop := by
    rw [upperAsympDensity_eq, lowerAsympDensity_eq]
    exact le_limsup_add (densityRatio_isBoundedUnder μ F B) (densityRatio_isCoboundedUnder μ F B)
      (densityRatio_isBoundedUnder μ F J) (densityRatio_isBoundedUnder_ge μ F J)
  have hsum_sub : Filter.limsup (fun n ↦ densityRatio μ F B n + densityRatio μ F J n) atTop - 1 =
      Filter.limsup (fun n ↦ densityRatio μ F B n + densityRatio μ F J n - 1) atTop := by
    simpa [sub_eq_add_neg] using
      (limsup_add_const atTop (fun n ↦ densityRatio μ F B n + densityRatio μ F J n) (-1)
        ⟨2, eventually_map.mpr (Eventually.of_forall fun n ↦ by
          linarith [densityRatio_le_one μ F B n, densityRatio_le_one μ F J n])⟩
        (isCoboundedUnder_le_of_le atTop fun n ↦
          add_nonneg (densityRatio_nonneg μ F B n) (densityRatio_nonneg μ F J n))).symm
  calc d - ν = (1 - ν) + d - 1 := by ring
    _ ≤ upperAsympDensity μ F B + lowerAsympDensity μ F J - 1 := by linarith
    _ ≤ Filter.limsup (fun n ↦ densityRatio μ F B n + densityRatio μ F J n) atTop - 1 := by
        linarith
    _ = Filter.limsup (fun n ↦ densityRatio μ F B n + densityRatio μ F J n - 1) atTop := hsum_sub
    _ ≤ upperAsympDensity μ F (J ∩ B) := by
        rw [upperAsympDensity_eq]
        exact limsup_le_limsup hev
          (isCoboundedUnder_le_of_le atTop fun n ↦ by
            change (-1 : ℝ) ≤ densityRatio μ F B n + densityRatio μ F J n - 1
            linarith [densityRatio_nonneg μ F B n, densityRatio_nonneg μ F J n])
          (densityRatio_isBoundedUnder μ F (J ∩ B))

end AsympDensity

/-! ### 4. van Hove sequences, Tempelman's criterion, and Følner smoothing -/

section VanHove

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The **$K$-boundary** of a subset `A ⊆ G`:
$\partial_K A := (K \cdot A) \setminus \mathrm{int}\bigl(\bigcap_{g \in K} g \cdot A\bigr)$. -/
def folnerBoundary (K A : Set G) : Set G :=
  (K * A) \ interior (⋂ g ∈ K, (g * ·) '' A)

/-- Definitional equation for `MeasureTheory.folnerBoundary`. -/
theorem folnerBoundary_def (K A : Set G) :
    folnerBoundary K A = (K * A) \ interior (⋂ g ∈ K, (g * ·) '' A) := rfl

/-- The `K`-boundary is monotone in the thickening set `K`. -/
theorem folnerBoundary_mono_left {K₁ K₂ : Set G} (h : K₁ ⊆ K₂) (A : Set G) :
    folnerBoundary K₁ A ⊆ folnerBoundary K₂ A :=
  sdiff_subset_sdiff (mul_subset_mul_right h)
    (interior_mono fun _ hx ↦ mem_iInter₂.mpr fun g hg ↦ mem_iInter₂.mp hx g (h hg))

/-- When `1 ∈ K`, the symmetric difference `(K * A) ∆ A` is contained in `folnerBoundary K A`. -/
theorem symmDiff_mul_subset_folnerBoundary {K A : Set G} (h1K : (1 : G) ∈ K) :
    symmDiff (K * A) A ⊆ folnerBoundary K A := by
  rintro x (⟨hxKA, hxA⟩ | ⟨hxA, hxKA⟩)
  · exact ⟨hxKA, fun hxi ↦ hxA (by simpa using mem_iInter₂.mp (interior_subset hxi) 1 h1K)⟩
  · exact (hxKA (Set.mem_mul.mpr ⟨1, h1K, x, hxA, one_mul x⟩)).elim

/-- In a discrete space, `folnerBoundary K A = (K * A) \ (⋂ g ∈ K, (g * ·) '' A)`. -/
theorem folnerBoundary_eq_of_discreteTopology [DiscreteTopology G] (K A : Set G) :
    folnerBoundary K A = (K * A) \ (⋂ g ∈ K, (g * ·) '' A) := by
  rw [folnerBoundary_def, (isOpen_discrete _).interior_eq]

/-- A sequence `A : ℕ → Set G` is a **van Hove sequence** with respect to `μ` if every `A n` is
compact of strictly positive measure and for every compact `K ⊆ G` with `1 ∈ K`,
$\mu(\partial_K A_n) / \mu(A_n) \to 0$ as $n \to \infty$. -/
def IsVanHoveSeq [MeasurableSpace G] (μ : Measure G) (A : ℕ → Set G) : Prop :=
  (∀ n, IsCompact (A n)) ∧ (∀ n, 0 < μ (A n)) ∧
    ∀ K : Set G, IsCompact K → (1 : G) ∈ K →
      Tendsto (fun n ↦ (μ (folnerBoundary K (A n))).toReal / (μ (A n)).toReal) atTop (𝓝 0)

/-- Definitional characterization of `MeasureTheory.IsVanHoveSeq`. -/
theorem isVanHoveSeq_def [MeasurableSpace G] (μ : Measure G) (A : ℕ → Set G) :
    IsVanHoveSeq μ A ↔
      (∀ n, IsCompact (A n)) ∧ (∀ n, 0 < μ (A n)) ∧
        ∀ K : Set G, IsCompact K → (1 : G) ∈ K →
          Tendsto (fun n ↦ (μ (folnerBoundary K (A n))).toReal / (μ (A n)).toReal)
            atTop (𝓝 0) := Iff.rfl

/-- Logical characterization of `MeasureTheory.IsVanHoveSeq`. -/
@[simp, grind =]
theorem isVanHoveSeq_iff [MeasurableSpace G] (μ : Measure G) (A : ℕ → Set G) :
    IsVanHoveSeq μ A ↔
      (∀ n, IsCompact (A n)) ∧ (∀ n, 0 < μ (A n)) ∧
        ∀ K : Set G, IsCompact K → (1 : G) ∈ K →
          Tendsto (fun n ↦ (μ (folnerBoundary K (A n))).toReal / (μ (A n)).toReal)
            atTop (𝓝 0) := Iff.rfl

namespace IsVanHoveSeq

variable [MeasurableSpace G] {μ : Measure G} {A : ℕ → Set G}

/-- Every member of a van Hove sequence is compact. -/
theorem isCompact (hA : IsVanHoveSeq μ A) (n : ℕ) : IsCompact (A n) := hA.1 n

/-- Every member of a van Hove sequence has strictly positive measure. -/
theorem measure_pos (hA : IsVanHoveSeq μ A) (n : ℕ) : 0 < μ (A n) := hA.2.1 n

/-- Every member of a van Hove sequence has finite measure. -/
theorem measure_ne_top [IsFiniteMeasureOnCompacts μ] (hA : IsVanHoveSeq μ A) (n : ℕ) :
    μ (A n) ≠ ⊤ := (hA.isCompact n).measure_lt_top.ne

/-- Every member of a van Hove sequence has strictly positive finite real measure. -/
theorem measure_toReal_pos [IsFiniteMeasureOnCompacts μ] (hA : IsVanHoveSeq μ A) (n : ℕ) :
    0 < (μ (A n)).toReal :=
  ENNReal.toReal_pos (hA.measure_pos n).ne' (hA.measure_ne_top n)

/-- Relative `K`-boundary decay for every compact `K` with `1 ∈ K`. -/
theorem tendsto_folnerBoundary_div (hA : IsVanHoveSeq μ A) {K : Set G} (hK : IsCompact K)
    (h1K : (1 : G) ∈ K) :
    Tendsto (fun n ↦ (μ (folnerBoundary K (A n))).toReal / (μ (A n)).toReal) atTop (𝓝 0) :=
  hA.2.2 K hK h1K

/-- Permanence of van Hove sequences under reindexing tending to infinity. -/
theorem comp_tendsto (hA : IsVanHoveSeq μ A) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsVanHoveSeq μ (A ∘ φ) :=
  ⟨fun n ↦ hA.isCompact (φ n), fun n ↦ hA.measure_pos (φ n),
    fun _ hK h1K ↦ (hA.tendsto_folnerBoundary_div hK h1K).comp hφ⟩

/-- Every van Hove sequence is a compact left Følner sequence. -/
theorem isCompactLeftFolnerSeq [IsTopologicalGroup G] [BorelSpace G] [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] (hA : IsVanHoveSeq μ A) : IsCompactLeftFolnerSeq μ A := by
  refine ⟨hA.isCompact, hA.measure_pos, fun K hK ⟨g₀, hg₀⟩ ↦ ?_⟩
  let K' : Set G := insert (1 : G) (K ∪ {g₀⁻¹})
  have hK' : IsCompact K' := (hK.union isCompact_singleton).insert 1
  have h1K' : (1 : G) ∈ K' := mem_insert 1 _
  have hsub : ∀ n, symmDiff (K * A n) (A n) ⊆
      folnerBoundary K' (A n) ∪ (g₀ * ·) '' (folnerBoundary K' (A n)) := fun n x hx ↦ by
    rcases hx with ⟨hxKA, hxA⟩ | ⟨hxA, hxKA⟩
    · obtain ⟨k, hk, a, ha, rfl⟩ := Set.mem_mul.mp hxKA
      exact Or.inl ⟨Set.mem_mul.mpr ⟨k, mem_insert_of_mem 1 (Or.inl hk), a, ha, rfl⟩,
        fun hxi ↦ hxA (by simpa using mem_iInter₂.mp (interior_subset hxi) 1 h1K')⟩
    · refine Or.inr ⟨g₀⁻¹ * x,
        ⟨Set.mem_mul.mpr ⟨g₀⁻¹, mem_insert_of_mem 1 (Or.inr rfl), x, hxA, rfl⟩,
        fun hxi ↦ hxKA (Set.mem_mul.mpr ⟨g₀, hg₀, g₀⁻¹ * x,
          by simpa using mem_iInter₂.mp (interior_subset hxi) 1 h1K', by simp⟩)⟩, by simp⟩
  refine squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (fun n ↦ ?_)
    (by simpa using (hA.tendsto_folnerBoundary_div hK' h1K').const_mul 2)
  have hb_ne : μ (folnerBoundary K' (A n)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hK'.mul (hA.isCompact n)).measure_lt_top.ne (measure_mono sdiff_subset)
  have hreal : (μ (symmDiff (K * A n) (A n))).toReal ≤
      2 * (μ (folnerBoundary K' (A n))).toReal := by
    have hmeas : μ (symmDiff (K * A n) (A n)) ≤
        μ (folnerBoundary K' (A n)) + μ (folnerBoundary K' (A n)) :=
      ((measure_mono (hsub n)).trans (measure_union_le _ _)).trans_eq
        (by rw [measure_image_mul_left])
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb_ne, hb_ne⟩) hmeas
    rwa [ENNReal.toReal_add hb_ne hb_ne, ← two_mul] at this
  rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hreal ENNReal.toReal_nonneg

end IsVanHoveSeq

private lemma folnerBoundary_subset_union_of_nhds [IsTopologicalGroup G] {K U : Set G}
    (hK : IsCompact K) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ S : Finset G, (∀ g ∈ S, g ∈ K) ∧ ∀ A : Set G,
      folnerBoundary K A ⊆
        ((K * A) \ A) ∪ (⋃ g ∈ S, (g * ·) '' folnerBoundary U A) ∪
          (⋃ g ∈ S, A \ ((g * ·) '' A)) := by
  classical
  obtain ⟨W, hW_sub, hW_open, h1W⟩ := mem_nhds_iff.mp hU
  let V : Set G := W ∩ W⁻¹
  obtain ⟨S, hSK, hS_fin, hS_cov⟩ := hK.elim_finite_subcover_image
    (fun g _ ↦ (Homeomorph.mulLeft g).isOpenMap V (hW_open.inter hW_open.inv))
    (fun k hk ↦ mem_iUnion₂.mpr ⟨k, hk, 1, ⟨h1W, by simpa using h1W⟩, mul_one k⟩)
  refine ⟨hS_fin.toFinset, fun g hg ↦ hSK (hS_fin.mem_toFinset.mp hg),
    fun A x ⟨hxKA, hxnotint⟩ ↦ ?_⟩
  by_cases hxA : x ∈ A
  · by_cases hall : ∀ g ∈ hS_fin.toFinset, x ∈ (g * ·) '' interior (⋂ u ∈ U, (u * ·) '' A)
    · exfalso; apply hxnotint
      refine (interior_maximal (fun y hy ↦ mem_iInter₂.mpr fun k hk ↦ ?_)
        (isOpen_biInter_finset fun g _ ↦ (Homeomorph.mulLeft g).isOpenMap _ isOpen_interior))
        (mem_iInter₂.mpr hall)
      obtain ⟨g, hgS, v, hvV, rfl⟩ := mem_iUnion₂.mp (hS_cov hk)
      obtain ⟨z, hzint, rfl⟩ := mem_iInter₂.mp hy g (hS_fin.mem_toFinset.mpr hgS)
      obtain ⟨a, haA, rfl⟩ := mem_iInter₂.mp (interior_subset hzint) v (hW_sub hvV.1)
      exact ⟨a, haA, by simp [mul_assoc]⟩
    · push Not at hall; obtain ⟨g, hgS, hgx⟩ := hall
      by_cases hx_gA : x ∈ (g * ·) '' A
      · obtain ⟨a, haA, hga⟩ := hx_gA
        exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨g, hgS, g⁻¹ * x,
          ⟨Set.mem_mul.mpr ⟨1, hW_sub h1W, a, haA, by rw [one_mul, ← hga, inv_mul_cancel_left]⟩,
           fun hgi ↦ hgx ⟨g⁻¹ * x, hgi, by simp⟩⟩, by simp⟩))
      · exact Or.inr (mem_iUnion₂.mpr ⟨g, hgS, hxA, hx_gA⟩)
  · exact Or.inl (Or.inl ⟨hxKA, hxA⟩)

/-- **Tempelman's criterion for van Hove sequences** (Tempelman 1992, Appendix 3.K): on a locally
compact Borel topological group with a locally finite left-invariant measure, a sequence
`A : ℕ → Set G` is a van Hove sequence if and only if it is a compact left Følner sequence and
there exists an open neighborhood `U` of `1` whose `ENNReal` relative boundary
$\mu(\partial_U A_n) / \mu(A_n) \to 0$. Using `ℝ≥0∞` guards against `ENNReal.toReal ⊤ = 0` for
non-precompact neighborhoods. -/
theorem isVanHoveSeq_iff_isCompactLeftFolnerSeq_and_exists_nhds [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {A : ℕ → Set G} :
    IsVanHoveSeq μ A ↔ IsCompactLeftFolnerSeq μ A ∧
      ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
        Tendsto (fun n ↦ μ (folnerBoundary U (A n)) / μ (A n)) atTop (𝓝 0) := by
  refine ⟨fun hA ↦ ⟨hA.isCompactLeftFolnerSeq, ?_⟩, fun ⟨hF, U, hU_open, h1U, hU_lim⟩ ↦ ?_⟩
  · obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
    refine ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hK_nhds, ?_⟩
    have hlimK : Tendsto (fun n ↦ μ (folnerBoundary K (A n)) / μ (A n)) atTop (𝓝 0) := by
      have hof := ENNReal.tendsto_ofReal
        (hA.tendsto_folnerBoundary_div hK_comp (mem_of_mem_nhds hK_nhds))
      rw [ENNReal.ofReal_zero] at hof
      refine hof.congr fun n ↦ ?_
      have hK_ne : μ (folnerBoundary K (A n)) ≠ ⊤ :=
        ne_top_of_le_ne_top (hK_comp.mul (hA.isCompact n)).measure_lt_top.ne
          (measure_mono sdiff_subset)
      rw [ENNReal.ofReal_div_of_pos (hA.measure_toReal_pos n), ENNReal.ofReal_toReal hK_ne,
        ENNReal.ofReal_toReal (hA.measure_ne_top n)]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimK (fun _ ↦ zero_le)
      fun n ↦ ENNReal.div_le_div_right (measure_mono (folnerBoundary_mono_left interior_subset _)) _
  · refine ⟨hF.isCompact, hF.measure_pos, fun K hK _ ↦ ?_⟩
    obtain ⟨S, -, hsub⟩ := folnerBoundary_subset_union_of_nhds hK (hU_open.mem_nhds h1U)
    have hU_real : Tendsto (fun n ↦ (μ (folnerBoundary U (A n))).toReal / (μ (A n)).toReal)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hU_lim
    have hU_ev_fin : ∀ᶠ n in atTop, μ (folnerBoundary U (A n)) ≠ ⊤ := by
      filter_upwards [hU_lim.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))] with n hn htop
      rw [htop, ENNReal.top_div_of_ne_top (hF.measure_ne_top n)] at hn
      exact not_lt_of_ge le_top hn
    have hsum_lim : Tendsto (fun n ↦
        (μ ((K * A n) \ A n)).toReal / (μ (A n)).toReal +
        (S.card : ℝ) * ((μ (folnerBoundary U (A n))).toReal / (μ (A n)).toReal) +
        ∑ g ∈ S, (μ (symmDiff (g • A n) (A n))).toReal / (μ (A n)).toReal) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n ↦
          ∑ g ∈ S, (μ (symmDiff (g • A n) (A n))).toReal / (μ (A n)).toReal) atTop (𝓝 0) := by
        classical
        clear hsub
        induction S using Finset.induction_on with
        | empty => simp
        | insert g T hg ih =>
            simpa [Finset.sum_insert hg] using (hF.tendsto_smul_symmDiff_div g).add ih
      simpa using ((hF.tendsto_diff_div hK).add (hU_real.const_mul (S.card : ℝ))).add h3
    refine squeeze_zero' (Eventually.of_forall fun _ ↦
        div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_ hsum_lim
    filter_upwards [hU_ev_fin] with n hU_ne
    have hKA_ne : μ ((K * A n) \ A n) ≠ ⊤ :=
      ne_top_of_le_ne_top (hK.mul (hF.isCompact n)).measure_lt_top.ne (measure_mono sdiff_subset)
    have hbi_U_le : μ (⋃ g ∈ S, (g * ·) '' folnerBoundary U (A n)) ≤
        (S.card : ℝ≥0∞) * μ (folnerBoundary U (A n)) := by
      calc μ (⋃ g ∈ S, (g * ·) '' folnerBoundary U (A n))
          ≤ ∑ g ∈ S, μ ((g * ·) '' folnerBoundary U (A n)) := measure_biUnion_finset_le S _
        _ = (S.card : ℝ≥0∞) * μ (folnerBoundary U (A n)) := by
            rw [Finset.sum_congr rfl fun g _ ↦ measure_image_mul_left g _,
              Finset.sum_const, nsmul_eq_mul]
    have hbi_g_le : μ (⋃ g ∈ S, A n \ ((g * ·) '' A n)) ≤
        ∑ g ∈ S, μ (symmDiff (g • A n) (A n)) :=
      (measure_biUnion_finset_le S _).trans (Finset.sum_le_sum fun _ _ ↦
        measure_mono fun _ hx ↦ Or.inr hx)
    have hsymm_ne : ∀ g ∈ S, μ (symmDiff (g • A n) (A n)) ≠ ⊤ := fun g _ ↦
      measure_symmDiff_ne_top
        (((hF.isCompact n).image (continuous_const_mul g)).measure_lt_top.ne) (hF.measure_ne_top n)
    have hmeas_le : μ (folnerBoundary K (A n)) ≤
        μ ((K * A n) \ A n) + (S.card : ℝ≥0∞) * μ (folnerBoundary U (A n)) +
          ∑ g ∈ S, μ (symmDiff (g • A n) (A n)) :=
      (measure_mono (hsub (A n))).trans <|
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans
          (add_le_add (add_le_add le_rfl hbi_U_le) hbi_g_le)
    have h12_ne : μ ((K * A n) \ A n) + (S.card : ℝ≥0∞) * μ (folnerBoundary U (A n)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hKA_ne, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hU_ne⟩
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨h12_ne, ENNReal.sum_ne_top.mpr hsymm_ne⟩) hmeas_le
    rw [ENNReal.toReal_add h12_ne (ENNReal.sum_ne_top.mpr hsymm_ne),
        ENNReal.toReal_add hKA_ne (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hU_ne),
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum hsymm_ne] at hreal
    rw [← Finset.sum_div, ← mul_div_assoc, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hreal ENNReal.toReal_nonneg

/-- Real-valued form of Tempelman's criterion using a precompact open neighborhood `U` of `1`
(contained in a compact set `C`), guaranteeing $\mu(\partial_U A_n) < \infty$. -/
theorem isVanHoveSeq_iff_isCompactLeftFolnerSeq_and_exists_precompact_nhds [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {A : ℕ → Set G} :
    IsVanHoveSeq μ A ↔ IsCompactLeftFolnerSeq μ A ∧
      ∃ U C : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ IsCompact C ∧ U ⊆ C ∧
        Tendsto (fun n ↦ (μ (folnerBoundary U (A n))).toReal / (μ (A n)).toReal) atTop (𝓝 0) := by
  refine ⟨fun hA ↦ ⟨hA.isCompactLeftFolnerSeq, ?_⟩,
      fun ⟨hF, U, C, hU_open, h1U, hC_comp, hUC, hU_lim⟩ ↦ ?_⟩
  · obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds (1 : G)
    refine ⟨interior C, C, isOpen_interior, mem_interior_iff_mem_nhds.mpr hC_nhds,
      hC_comp, interior_subset,
      squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (fun n ↦
        div_le_div_of_nonneg_right (ENNReal.toReal_mono
          (ne_top_of_le_ne_top (hC_comp.mul (hA.isCompact n)).measure_lt_top.ne
            (measure_mono sdiff_subset))
          (measure_mono (folnerBoundary_mono_left interior_subset (A n)))) ENNReal.toReal_nonneg)
        (hA.tendsto_folnerBoundary_div hC_comp (mem_of_mem_nhds hC_nhds))⟩
  · rw [isVanHoveSeq_iff_isCompactLeftFolnerSeq_and_exists_nhds]
    refine ⟨hF, U, hU_open, h1U, ?_⟩
    have hof := ENNReal.tendsto_ofReal hU_lim; rw [ENNReal.ofReal_zero] at hof
    refine hof.congr fun n ↦ ?_
    have hU_ne : μ (folnerBoundary U (A n)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hC_comp.mul (hF.isCompact n)).measure_lt_top.ne
        (measure_mono (sdiff_subset.trans (mul_subset_mul_right hUC)))
    rw [ENNReal.ofReal_div_of_pos (hF.measure_toReal_pos n), ENNReal.ofReal_toReal hU_ne,
      ENNReal.ofReal_toReal (hF.measure_ne_top n)]

/-- **Discrete remark**: on a discrete Borel topological group, every compact left Følner sequence
is automatically a van Hove sequence. -/
theorem IsCompactLeftFolnerSeq.isVanHoveSeq_of_discreteTopology [IsTopologicalGroup G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {F : ℕ → Set G}
    (hF : IsCompactLeftFolnerSeq μ F) : IsVanHoveSeq μ F := by
  rw [isVanHoveSeq_iff_isCompactLeftFolnerSeq_and_exists_nhds]
  refine ⟨hF, {(1 : G)}, isOpen_discrete _, mem_singleton 1, ?_⟩
  have hempty : ∀ n, folnerBoundary ({(1 : G)} : Set G) (F n) = ∅ := fun n ↦ by
    rw [folnerBoundary_eq_of_discreteTopology]; ext x; simp
  simp [hempty]

/-- **Følner-to-van-Hove smoothing**: if `F` is a compact left Følner sequence and `B` is a compact
neighborhood of `1`, then `A n := B * F n` is a van Hove sequence. -/
theorem IsCompactLeftFolnerSeq.isVanHoveSeq_mul_left [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {F : ℕ → Set G}
    (hF : IsCompactLeftFolnerSeq μ F) {B : Set G} (hB_comp : IsCompact B)
    (hB_nhds : B ∈ 𝓝 (1 : G)) : IsVanHoveSeq μ (fun n ↦ B * F n) := by
  have h1B : (1 : G) ∈ B := mem_of_mem_nhds hB_nhds
  have hA_comp : ∀ n, IsCompact (B * F n) := fun n ↦ hB_comp.mul (hF.isCompact n)
  have hF_sub_A : ∀ n, F n ⊆ B * F n := fun n x hx ↦ Set.mem_mul.mpr ⟨1, h1B, x, hx, one_mul x⟩
  have hA_pos : ∀ n, 0 < μ (B * F n) := fun n ↦
    (hF.measure_pos n).trans_le (measure_mono (hF_sub_A n))
  have hmem : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' B ∈ 𝓝 ((1 : G), (1 : G)) :=
    (continuous_fst.inv.mul continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hB_nhds)
  rw [nhds_prod_eq] at hmem
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_prod⟩ := Filter.mem_prod_iff.mp hmem
  obtain ⟨V₁, hV₁_sub, hV₁_open, h1V₁⟩ := mem_nhds_iff.mp hU₁
  obtain ⟨V₂, hV₂_sub, hV₂_open, h1V₂⟩ := mem_nhds_iff.mp hU₂
  let U' : Set G := (V₁ ∩ V₂) ∩ interior B
  have hU'_open : IsOpen U' := (hV₁_open.inter hV₂_open).inter isOpen_interior
  have h1U' : (1 : G) ∈ U' := ⟨⟨h1V₁, h1V₂⟩, mem_interior_iff_mem_nhds.mpr hB_nhds⟩
  have hU'_sub_B : U' ⊆ B := inter_subset_right.trans interior_subset
  have hBF_folner : IsCompactLeftFolnerSeq μ (fun n ↦ B * F n) := by
    refine ⟨hA_comp, hA_pos, fun L hL ⟨g₀, hg₀⟩ ↦ ?_⟩
    have hsub : ∀ n, symmDiff (L * (B * F n)) (B * F n) ⊆
        symmDiff ((L * B) * F n) (F n) ∪ ((B * F n) \ F n) := fun n x hx ↦ by
      rw [← mul_assoc] at hx
      rcases hx with ⟨hxLBF, hxBF⟩ | ⟨hxBF, hxLBF⟩
      · exact Or.inl (Or.inl ⟨hxLBF, fun hxF ↦ hxBF (hF_sub_A n hxF)⟩)
      · by_cases hxF : x ∈ F n
        · exact Or.inl (Or.inr ⟨hxF, hxLBF⟩)
        · exact Or.inr ⟨hxBF, hxF⟩
    refine squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun n ↦ ?_) (by simpa using (hF.tendsto_symmDiff_div (hL.mul hB_comp)
        ⟨g₀ * 1, Set.mem_mul.mpr ⟨g₀, hg₀, 1, h1B, rfl⟩⟩).add (hF.tendsto_diff_div hB_comp))
    have h1_ne := measure_symmDiff_ne_top
      ((hL.mul hB_comp).mul (hF.isCompact n)).measure_lt_top.ne (hF.measure_ne_top n)
    have h2_ne : μ ((B * F n) \ F n) ≠ ⊤ :=
      ne_top_of_le_ne_top (hA_comp n).measure_lt_top.ne (measure_mono sdiff_subset)
    have hreal : (μ (symmDiff (L * (B * F n)) (B * F n))).toReal ≤
        (μ (symmDiff ((L * B) * F n) (F n))).toReal + (μ ((B * F n) \ F n)).toReal := by
      rw [← ENNReal.toReal_add h1_ne h2_ne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1_ne, h2_ne⟩)
        ((measure_mono (hsub n)).trans (measure_union_le _ _))
    rw [← add_div]
    exact (div_le_div_of_nonneg_right hreal ENNReal.toReal_nonneg).trans
      (div_le_div_of_nonneg_left (by positivity) (hF.measure_toReal_pos n)
        (ENNReal.toReal_mono (hA_comp n).measure_lt_top.ne (measure_mono (hF_sub_A n))))
  rw [isVanHoveSeq_iff_isCompactLeftFolnerSeq_and_exists_precompact_nhds]
  refine ⟨hBF_folner, U', B, hU'_open, h1U', hB_comp, hU'_sub_B, ?_⟩
  have hbd_sub : ∀ n, folnerBoundary U' (B * F n) ⊆ ((B * B) * F n) \ F n := fun n x hx ↦ by
    refine ⟨mul_subset_mul_right (mul_subset_mul_right hU'_sub_B) (by simpa [mul_assoc] using hx.1),
      fun hxF ↦ hx.2 ?_⟩
    have hopen : IsOpen (U' * F n) := by
      have : U' * F n = ⋃ f ∈ F n, (· * f) '' U' := by
        ext y; simp only [Set.mem_mul, mem_iUnion, mem_image]
        exact ⟨fun ⟨u, hu, f, hf, h⟩ ↦ ⟨f, hf, u, hu, h⟩, fun ⟨f, hf, u, hu, h⟩ ↦ ⟨u, hu, f, hf, h⟩⟩
      rw [this]; exact isOpen_biUnion fun f _ ↦ (Homeomorph.mulRight f).isOpenMap U' hU'_open
    refine (interior_maximal (fun y hy ↦ ?_) hopen) (Set.mem_mul.mpr ⟨1, h1U', x, hxF, one_mul x⟩)
    obtain ⟨v, hvU', f, hfF, rfl⟩ := Set.mem_mul.mp hy
    refine mem_iInter₂.mpr fun u huU' ↦
      ⟨(u⁻¹ * v) * f, Set.mem_mul.mpr ⟨u⁻¹ * v,
        hU_prod (Set.mk_mem_prod (hV₁_sub huU'.1.1) (hV₂_sub hvU'.1.2)), f, hfF, rfl⟩,
        by simp [mul_assoc]⟩
  refine squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun n ↦ (div_le_div_of_nonneg_right (ENNReal.toReal_mono
      (ne_top_of_le_ne_top (((hB_comp.mul hB_comp).mul (hF.isCompact n)).measure_lt_top.ne)
        (measure_mono sdiff_subset)) (measure_mono (hbd_sub n))) ENNReal.toReal_nonneg).trans
      (div_le_div_of_nonneg_left ENNReal.toReal_nonneg (hF.measure_toReal_pos n)
        (ENNReal.toReal_mono (hA_comp n).measure_lt_top.ne (measure_mono (hF_sub_A n)))))
    (hF.tendsto_diff_div (hB_comp.mul hB_comp))

/-- **Density invariance under Følner-to-van-Hove smoothing**: for a compact left Følner sequence
`F` and any compact set `B` with `1 ∈ B`, the smoothed sequence `A n := B * F n` has the exact same
upper asymptotic density as `F` on every subset `E ⊆ G`. -/
theorem IsCompactLeftFolnerSeq.upperAsympDensity_mul_left_eq [IsTopologicalGroup G]
    [MeasurableSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq μ F) {B : Set G}
    (hB_comp : IsCompact B) (h1B : (1 : G) ∈ B) (E : Set G) :
    upperAsympDensity μ (fun n ↦ B * F n) E = upperAsympDensity μ F E := by
  have hF_sub_A : ∀ n, F n ⊆ B * F n := fun n x hx ↦ Set.mem_mul.mpr ⟨1, h1B, x, hx, one_mul x⟩
  have hA_pos : ∀ n, 0 < μ (B * F n) := fun n ↦
    (hF.measure_pos n).trans_le (measure_mono (hF_sub_A n))
  have hA_fin : ∀ n, μ (B * F n) ≠ ⊤ := fun n ↦ (hB_comp.mul (hF.isCompact n)).measure_lt_top.ne
  set rA : ℕ → ℝ := densityRatio μ (fun n ↦ B * F n) E
  set rF : ℕ → ℝ := densityRatio μ F E
  have hrA_eq : ∀ n, rA n = (μ (E ∩ (B * F n))).toReal / (μ (B * F n)).toReal := fun n ↦ by
    have h0 : ¬ (μ (B * F n) = 0 ∨ μ (B * F n) = ⊤) :=
      not_or.mpr ⟨(hA_pos n).ne', hA_fin n⟩
    simp only [rA, densityRatio, h0, ↓reduceIte]
  have hrF_eq : ∀ n, rF n = (μ (E ∩ F n)).toReal / (μ (F n)).toReal := fun n ↦ by
    have h0 : ¬ (μ (F n) = 0 ∨ μ (F n) = ⊤) :=
      not_or.mpr ⟨(hF.measure_pos n).ne', hF.measure_ne_top n⟩
    simp only [rF, densityRatio, h0, ↓reduceIte]
  have hdiff_tendsto : Tendsto (fun n ↦ |rA n - rF n|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (by simpa using (hF.tendsto_diff_div hB_comp).const_mul 2)
    rw [hrA_eq n, hrF_eq n]
    have hposF := hF.measure_toReal_pos n
    have hposA : 0 < (μ (B * F n)).toReal :=
      ENNReal.toReal_pos (hA_pos n).ne' (hA_fin n)
    have hF_le_A : (μ (F n)).toReal ≤ (μ (B * F n)).toReal :=
      ENNReal.toReal_mono (hA_fin n) (measure_mono (hF_sub_A n))
    have hA_le_add := toReal_measure_le_add_sdiff (hA_fin n) (hF.measure_ne_top n)
    have hEF_le_EA : (μ (E ∩ F n)).toReal ≤ (μ (E ∩ (B * F n))).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top (hA_fin n) (measure_mono inter_subset_right))
        (measure_mono (inter_subset_inter_right E (hF_sub_A n)))
    have hEA_le_add : (μ (E ∩ (B * F n))).toReal ≤
        (μ (E ∩ F n)).toReal + (μ ((B * F n) \ F n)).toReal := by
      have h1 := toReal_measure_le_add_sdiff (s := E ∩ (B * F n)) (t := E ∩ F n)
        (ne_top_of_le_ne_top (hA_fin n) (measure_mono inter_subset_right))
        (ne_top_of_le_ne_top (hF.measure_ne_top n) (measure_mono inter_subset_right))
      have h2 : (μ ((E ∩ (B * F n)) \ (E ∩ F n))).toReal ≤ (μ ((B * F n) \ F n)).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top (hA_fin n) (measure_mono sdiff_subset))
          (measure_mono fun x hx ↦ ⟨hx.1.2, fun hxF ↦ hx.2 ⟨hx.1.1, hxF⟩⟩)
      linarith
    have hEF_le_A : (μ (E ∩ F n)).toReal ≤ (μ (B * F n)).toReal :=
      (ENNReal.toReal_mono (hF.measure_ne_top n) (measure_mono inter_subset_right)).trans hF_le_A
    have h1 : (μ (E ∩ (B * F n))).toReal / (μ (B * F n)).toReal -
        (μ (E ∩ F n)).toReal / (μ (F n)).toReal ≤
        (μ ((B * F n) \ F n)).toReal / (μ (F n)).toReal := by
      have := (div_le_div_of_nonneg_left ENNReal.toReal_nonneg hposF hF_le_A).trans
        (div_le_div_of_nonneg_right hEA_le_add hposF.le)
      rw [add_div] at this; linarith
    have h2 : (μ (E ∩ F n)).toReal / (μ (F n)).toReal -
        (μ (E ∩ (B * F n))).toReal / (μ (B * F n)).toReal ≤
        (μ ((B * F n) \ F n)).toReal / (μ (F n)).toReal := by
      have hstep : (μ (E ∩ F n)).toReal / (μ (B * F n)).toReal ≤
          (μ (E ∩ (B * F n))).toReal / (μ (B * F n)).toReal :=
        div_le_div_of_nonneg_right hEF_le_EA hposA.le
      have hprod : (μ (E ∩ F n)).toReal * ((μ (B * F n)).toReal - (μ (F n)).toReal) ≤
          (μ (B * F n)).toReal * (μ ((B * F n) \ F n)).toReal :=
        mul_le_mul hEF_le_A (by linarith) (sub_nonneg.mpr hF_le_A) hposA.le
      have hstep2 : (μ (E ∩ F n)).toReal / (μ (F n)).toReal -
          (μ (E ∩ F n)).toReal / (μ (B * F n)).toReal ≤
          (μ ((B * F n) \ F n)).toReal / (μ (F n)).toReal := by
        rw [show (μ (E ∩ F n)).toReal / (μ (F n)).toReal -
              (μ (E ∩ F n)).toReal / (μ (B * F n)).toReal =
            (μ (E ∩ F n)).toReal * ((μ (B * F n)).toReal - (μ (F n)).toReal) /
              ((μ (F n)).toReal * (μ (B * F n)).toReal) by
          field_simp [hposF.ne', hposA.ne']]
        rw [div_le_div_iff₀ (mul_pos hposF hposA) hposF]; nlinarith
      linarith
    have hnn : 0 ≤ (μ ((B * F n) \ F n)).toReal / (μ (F n)).toReal :=
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hle : ∀ (u v : ℕ → ℝ),
      IsCoboundedUnder (· ≤ ·) atTop u → IsBoundedUnder (· ≥ ·) atTop v →
      IsBoundedUnder (· ≤ ·) atTop v → Tendsto (fun n ↦ |u n - v n|) atTop (𝓝 0) →
      Filter.limsup u atTop ≤ Filter.limsup v atTop := fun u v huc hvg hvb hlim ↦ by
    have heq := limsup_add_le hvg hvb
      (isCoboundedUnder_le_of_le atTop fun _ ↦ abs_nonneg _) hlim.isBoundedUnder_le
    rw [hlim.limsup_eq, add_zero] at heq
    obtain ⟨M, hM⟩ := hvb; obtain ⟨N, hN⟩ := hlim.isBoundedUnder_le
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦ by
        dsimp only [Pi.add_apply]; linarith [le_abs_self (u n - v n)])
      huc ⟨M + N, eventually_map.mpr ?_⟩).trans heq
    filter_upwards [eventually_map.mp hM, eventually_map.mp hN] with n hnM hnN
    dsimp only [Pi.add_apply]; linarith
  rw [upperAsympDensity_eq, upperAsympDensity_eq]
  exact le_antisymm
    (hle rA rF (densityRatio_isCoboundedUnder μ _ E) (densityRatio_isBoundedUnder_ge μ F E)
      (densityRatio_isBoundedUnder μ F E) hdiff_tendsto)
    (hle rF rA (densityRatio_isCoboundedUnder μ F E) (densityRatio_isBoundedUnder_ge μ _ E)
      (densityRatio_isBoundedUnder μ _ E) (by simpa [abs_sub_comm] using hdiff_tendsto))

/-- **Uniform-lattice van Hove sandwich**: let `L ≤ G` be a discrete subgroup (e.g. a uniform
lattice) with a precompact measurable right-translate fundamental domain `C ⊆ G`
(`(⋃ γ : L, (· * (γ : G)) '' C) = Set.univ`, pairwise disjoint, `0 < μ C`, `C ⊆ K₀` compact).
For any van Hove sequence `A : ℕ → Set G` with respect to a locally finite left- and
right-invariant measure `μ`, the inner and outer lattice approximations
`F' n = {h : L | (· * (h : G)) '' C ⊆ A n}` and
`F'' n = {h : L | ((· * (h : G)) '' C ∩ A n).Nonempty}` are finite (`Finset L`), satisfy
`C * F' n ⊆ A n ⊆ C * F'' n`, have ratio `#(F' n) / #(F'' n) → 1`, and are eventually nonempty
counting-measure left Følner sequences in `L`. -/
theorem IsVanHoveSeq.exists_uniformLattice_sandwich [IsTopologicalGroup G] [T1Space G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (L : Subgroup G) [DiscreteTopology L] {C K₀ : Set G} (hC_meas : MeasurableSet C)
    (hK₀_comp : IsCompact K₀) (hCK₀ : C ⊆ K₀) (hC_pos : 0 < μ C)
    (hC_disj : Pairwise (fun γ₁ γ₂ : L ↦ Disjoint ((· * (γ₁ : G)) '' C) ((· * (γ₂ : G)) '' C)))
    (hC_cover : (⋃ γ : L, (· * (γ : G)) '' C) = Set.univ)
    {A : ℕ → Set G} (hA : IsVanHoveSeq μ A) :
    ∃ (F' F'' : ℕ → Finset L),
      (∀ n (h : L), h ∈ F' n ↔ (· * (h : G)) '' C ⊆ A n) ∧
      (∀ n (h : L), h ∈ F'' n ↔ ((· * (h : G)) '' C ∩ A n).Nonempty) ∧
      (∀ n, C * ((Subtype.val '' (F' n : Set L)) : Set G) ⊆ A n) ∧
      (∀ n, A n ⊆ C * ((Subtype.val '' (F'' n : Set L)) : Set G)) ∧
      Tendsto (fun n ↦ ((F' n).card : ℝ) / ((F'' n).card : ℝ)) atTop (𝓝 1) ∧
      (∀ᶠ n in atTop, (F' n).Nonempty) ∧
      (∀ᶠ n in atTop, (F'' n).Nonempty) ∧
      (let _ : MeasurableSpace L := ⊤;
        IsFoelner L Measure.count atTop (fun n ↦ (F' n : Set L))) ∧
      (let _ : MeasurableSpace L := ⊤;
        IsFoelner L Measure.count atTop (fun n ↦ (F'' n : Set L))) := by
  classical
  have hC_ne_top : μ C ≠ ⊤ := ne_top_of_le_ne_top hK₀_comp.measure_lt_top.ne (measure_mono hCK₀)
  obtain ⟨c₀, hc₀⟩ := nonempty_of_measure_ne_zero hC_pos.ne'
  have hF''_fin : ∀ n, {h : L | ((· * (h : G)) '' C ∩ A n).Nonempty}.Finite := fun n ↦
    ((Subgroup.isClosed_of_discreteTopology (U := L)).isClosedEmbedding_subtypeVal
      |>.isCompact_preimage (hK₀_comp.inv.mul (hA.isCompact n))).finite_of_discrete.subset
      fun h ⟨x, ⟨c, hcC, hcx⟩, hxa⟩ ↦ by
        rw [← hcx] at hxa
        exact Set.mem_mul.mpr
          ⟨c⁻¹, Set.mem_inv.mpr (by simpa using hCK₀ hcC), c * (h : G), hxa, by simp⟩
  have hF'_fin : ∀ n, {h : L | (· * (h : G)) '' C ⊆ A n}.Finite := fun n ↦
    (hF''_fin n).subset fun h hh ↦ ⟨c₀ * (h : G), ⟨c₀, hc₀, rfl⟩, hh ⟨c₀, hc₀, rfl⟩⟩
  let F' : ℕ → Finset L := fun n ↦ (hF'_fin n).toFinset
  let F'' : ℕ → Finset L := fun n ↦ (hF''_fin n).toFinset
  have hF'_mem : ∀ n (h : L), h ∈ F' n ↔ (· * (h : G)) '' C ⊆ A n := fun _ _ ↦
    Set.Finite.mem_toFinset _
  have hF''_mem : ∀ n (h : L), h ∈ F'' n ↔ ((· * (h : G)) '' C ∩ A n).Nonempty := fun _ _ ↦
    Set.Finite.mem_toFinset _
  have hF'_sub_F'' : ∀ n, F' n ⊆ F'' n := fun n h hh ↦
    (hF''_mem n h).mpr ⟨c₀ * (h : G), ⟨c₀, hc₀, rfl⟩, (hF'_mem n h).mp hh ⟨c₀, hc₀, rfl⟩⟩
  have hsand1 : ∀ n, C * ((Subtype.val '' (F' n : Set L)) : Set G) ⊆ A n := by
    rintro n _ ⟨c, hcC, _, ⟨h, hhF', rfl⟩, rfl⟩; exact (hF'_mem n h).mp hhF' ⟨c, hcC, rfl⟩
  have hsand2 : ∀ n, A n ⊆ C * ((Subtype.val '' (F'' n : Set L)) : Set G) := fun n x hxA ↦ by
    obtain ⟨h, c, hcC, rfl⟩ := mem_iUnion.mp (hC_cover ▸ mem_univ x)
    exact Set.mem_mul.mpr ⟨c, hcC, (h : G),
      ⟨h, (hF''_mem n h).mpr ⟨c * (h : G), ⟨c, hcC, rfl⟩, hxA⟩, rfl⟩, rfl⟩
  have hmeas_tile : ∀ (S : Finset L),
      μ (⋃ h ∈ S, (· * (h : G)) '' C) = (S.card : ℝ≥0∞) * μ C := fun S ↦ by
    rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ hC_disj hne)
        (fun h _ ↦ (MeasurableEquiv.mulRight (h : G)).measurableSet_image.mpr hC_meas)]
    have heq : ∀ h : L, μ ((· * (h : G)) '' C) = μ C := fun h ↦ by
      have hpre : (· * (h : G)) '' C = (· * (h : G)⁻¹) ⁻¹' C := by
        ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa [mul_assoc] using hy,
          fun hx ↦ ⟨x * (h : G)⁻¹, hx, by simp [mul_assoc]⟩⟩
      rw [hpre, measure_preimage_mul_right]
    simp_rw [heq]; simp
  have hC_mul_eq : ∀ (S : Finset L),
      C * ((Subtype.val '' (S : Set L)) : Set G) = ⋃ h ∈ S, (· * (h : G)) '' C := fun S ↦ by
    ext x; simp only [Set.mem_mul, mem_image, Finset.mem_coe, mem_iUnion]
    exact ⟨fun ⟨c, hc, _, ⟨h, hhS, rfl⟩, hcx⟩ ↦ ⟨h, hhS, c, hc, hcx⟩,
      fun ⟨h, hhS, c, hc, hcx⟩ ↦ ⟨c, hc, (h : G), ⟨h, hhS, rfl⟩, hcx⟩⟩
  let K : Set G := insert (1 : G) (K₀ * K₀⁻¹)
  have hK_comp : IsCompact K := (hK₀_comp.mul hK₀_comp.inv).insert 1
  have h1K : (1 : G) ∈ K := mem_insert 1 _
  have hA_le_card : ∀ n, (μ (A n)).toReal ≤ ((F'' n).card : ℝ) * (μ C).toReal := fun n ↦ by
    have h1 : μ (A n) ≤ ((F'' n).card : ℝ≥0∞) * μ C := by
      rw [← hmeas_tile, ← hC_mul_eq]; exact measure_mono (hsand2 n)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hC_ne_top) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2
  have hF''_ne_all : ∀ n, (F'' n).Nonempty := fun n ↦ by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 := hA_le_card n; rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul] at h0
    linarith [hA.measure_toReal_pos n]
  have htile_div_le : ∀ {n : ℕ} {S : Finset L} {T : Set G},
      μ T ≠ ⊤ → (⋃ h ∈ S, (· * (h : G)) '' C) ⊆ T →
      (S.card : ℝ) / ((F'' n).card : ℝ) ≤ (μ T).toReal / (μ (A n)).toReal :=
    fun {n S T} hT hsub ↦ by
      have hle : (S.card : ℝ≥0∞) * μ C ≤ μ T := by rw [← hmeas_tile]; exact measure_mono hsub
      have hreal := ENNReal.toReal_mono hT hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hF''_ne_all n).card_pos) (hA.measure_toReal_pos n)]
      have := mul_le_mul_of_nonneg_left (hA_le_card n) (Nat.cast_nonneg S.card)
      nlinarith
  have hdiff_bound : ∀ n,
      (((F'' n).card : ℝ) - ((F' n).card : ℝ)) / ((F'' n).card : ℝ) ≤
        (μ (folnerBoundary K (A n))).toReal / (μ (A n)).toReal := fun n ↦ by
    have hsub : (⋃ h ∈ F'' n \ F' n, (· * (h : G)) '' C) ⊆ folnerBoundary K (A n) := by
      intro x hx; obtain ⟨h, hh, c, hcC, rfl⟩ := mem_iUnion₂.mp hx
      rw [Finset.mem_sdiff, hF''_mem, hF'_mem] at hh
      obtain ⟨⟨_, ⟨c₁, hc₁C, rfl⟩, hyA⟩, hnot_sub⟩ := hh
      refine ⟨Set.mem_mul.mpr ⟨c * c₁⁻¹, mem_insert_of_mem 1
          (Set.mem_mul.mpr ⟨c, hCK₀ hcC, c₁⁻¹, Set.mem_inv.mpr (by simpa using hCK₀ hc₁C), rfl⟩),
          c₁ * (h : G), hyA, by group⟩, fun hxi ↦ ?_⟩
      have hnot : ¬ ∀ z ∈ (· * (h : G)) '' C, z ∈ A n := hnot_sub; push Not at hnot
      obtain ⟨_, ⟨c₂, hc₂C, rfl⟩, hc₂h⟩ := hnot
      obtain ⟨a, haA, haeq⟩ := mem_iInter₂.mp (interior_subset hxi) (c * c₂⁻¹) (mem_insert_of_mem 1
        (Set.mem_mul.mpr ⟨c, hCK₀ hcC, c₂⁻¹, Set.mem_inv.mpr (by simpa using hCK₀ hc₂C), rfl⟩))
      dsimp only at haeq
      have ha_eq : a = c₂ * (h : G) := by
        calc a = (c * c₂⁻¹)⁻¹ * ((c * c₂⁻¹) * a) := by group
          _ = (c * c₂⁻¹)⁻¹ * (c * (h : G)) := by rw [haeq]
          _ = c₂ * (h : G) := by group
      exact hc₂h (by simpa [ha_eq] using haA)
    have hcard : ((F'' n \ F' n).card : ℝ) = ((F'' n).card : ℝ) - ((F' n).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset (hF'_sub_F'' n),
        Nat.cast_sub (Finset.card_le_card (hF'_sub_F'' n))]
    rw [← hcard]
    exact htile_div_le (ne_top_of_le_ne_top (hK_comp.mul (hA.isCompact n)).measure_lt_top.ne
      (measure_mono sdiff_subset)) hsub
  have hratio_tendsto : Tendsto (fun n ↦ ((F' n).card : ℝ) / ((F'' n).card : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (hA.tendsto_folnerBoundary_div hK_comp h1K))
      tendsto_const_nhds (fun n ↦ ?_)
      (fun n ↦ (div_le_one (Nat.cast_pos.mpr (hF''_ne_all n).card_pos)).mpr
        (Nat.cast_le.mpr (Finset.card_le_card (hF'_sub_F'' n))))
    have heq : 1 - ((F' n).card : ℝ) / ((F'' n).card : ℝ) =
        (((F'' n).card : ℝ) - ((F' n).card : ℝ)) / ((F'' n).card : ℝ) := by
      rw [sub_div, div_self (Nat.cast_pos.mpr (hF''_ne_all n).card_pos).ne']
    linarith [hdiff_bound n]
  have hF'_ev_ne : ∀ᶠ n in atTop, (F' n).Nonempty := by
    filter_upwards [hratio_tendsto.eventually (lt_mem_nhds (zero_lt_one' ℝ))] with n hn
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hn
  have hF''_sdiff_bound : ∀ (g : L) (n : ℕ),
      (((g • F'' n) \ F'' n).card : ℝ) / ((F'' n).card : ℝ) ≤
        (μ (((K₀ * {(g : G)} * K₀⁻¹) * A n) \ A n)).toReal / (μ (A n)).toReal := fun g n ↦ by
    let Kg : Set G := K₀ * {(g : G)} * K₀⁻¹
    have hKg_fin : μ (Kg * A n) ≠ ⊤ :=
      (((hK₀_comp.mul isCompact_singleton).mul hK₀_comp.inv).mul (hA.isCompact n)).measure_lt_top.ne
    refine htile_div_le (ne_top_of_le_ne_top hKg_fin (measure_mono sdiff_subset)) fun x hx ↦ ?_
    obtain ⟨h, hh, c, hcC, rfl⟩ := mem_iUnion₂.mp hx
    rw [Finset.mem_sdiff, Finset.mem_smul_finset] at hh
    obtain ⟨⟨h', hh'F'', rfl⟩, hh_not⟩ := hh
    obtain ⟨_, ⟨c₁, hc₁C, rfl⟩, hc₁A⟩ := (hF''_mem n h').mp hh'F''
    exact ⟨Set.mem_mul.mpr ⟨c * (g : G) * c₁⁻¹, Set.mem_mul.mpr ⟨c * (g : G),
        Set.mem_mul.mpr ⟨c, hCK₀ hcC, (g : G), mem_singleton _, rfl⟩,
        c₁⁻¹, Set.mem_inv.mpr (by simpa using hCK₀ hc₁C), rfl⟩,
        c₁ * (h' : G), hc₁A, by simp only [smul_eq_mul, Subgroup.coe_mul]; group⟩,
      fun hcghA ↦ hh_not ((hF''_mem n (g * h')).mpr ⟨c * ((g * h' : L) : G), ⟨c, hcC, rfl⟩, hcghA⟩)⟩
  have hcard_smul : ∀ (a : L) (S : Finset L), (a • S).card = S.card := fun a S ↦ by
    rw [Finset.smul_finset_def]
    exact Finset.card_image_of_injective S (MulAction.injective a)
  have hF''_symm_tendsto : ∀ g : L,
      Tendsto (fun n ↦ ((((g • F'' n) ∆ F'' n).card : ℝ) / ((F'' n).card : ℝ)))
        atTop (𝓝 0) := fun g ↦ by
    have h1 := hA.isCompactLeftFolnerSeq.tendsto_diff_div
      ((hK₀_comp.mul (isCompact_singleton (x := (g : G)))).mul hK₀_comp.inv)
    have h2 := hA.isCompactLeftFolnerSeq.tendsto_diff_div
      ((hK₀_comp.mul (isCompact_singleton (x := ((g⁻¹ : L) : G)))).mul hK₀_comp.inv)
    have h12 := h1.add h2; rw [add_zero] at h12
    refine squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun n ↦ ?_) h12
    have hsub_card : (F'' n \ (g • F'' n)).card = (g⁻¹ • F'' n \ F'' n).card := by
      have himg : (g⁻¹ • (F'' n \ (g • F'' n))) = g⁻¹ • F'' n \ F'' n := by
        ext x; simp only [Finset.mem_smul_finset, Finset.mem_sdiff, smul_eq_mul]
        exact ⟨fun ⟨y, ⟨hy, hynot⟩, hx⟩ ↦
            hx ▸ ⟨⟨y, hy, rfl⟩, fun hm ↦ hynot ⟨g⁻¹ * y, hm, by simp⟩⟩,
          fun ⟨⟨y, hy, hx⟩, hnot⟩ ↦ ⟨y, ⟨hy, fun ⟨z, hz, hzg⟩ ↦ hnot (by
            have : z = g⁻¹ * y := by rw [← hzg, inv_mul_cancel_left]
            exact hx ▸ this ▸ hz)⟩, hx⟩⟩
      rw [← himg, hcard_smul]
    have hcard_symm : (((g • F'' n) ∆ F'' n).card : ℝ) ≤
        (((g • F'' n) \ F'' n).card : ℝ) + (((g⁻¹ • F'' n) \ F'' n).card : ℝ) := by
      have hle := Finset.card_union_le ((g • F'' n) \ F'' n) (F'' n \ (g • F'' n))
      rw [hsub_card] at hle; exact_mod_cast hle
    exact ((div_le_div_of_nonneg_right hcard_symm (Nat.cast_nonneg _)).trans_eq
      (add_div _ _ _)).trans (add_le_add (hF''_sdiff_bound g n) (hF''_sdiff_bound g⁻¹ n))
  have hF'_symm_tendsto : ∀ g : L,
      Tendsto (fun n ↦ ((((g • F' n) ∆ F' n).card : ℝ) / ((F' n).card : ℝ)))
        atTop (𝓝 0) := fun g ↦ by
    have hdiff_zero : Tendsto
        (fun n ↦ (((F'' n).card : ℝ) - ((F' n).card : ℝ)) / ((F'' n).card : ℝ)) atTop (𝓝 0) := by
      have h : Tendsto (fun n ↦ (1 : ℝ) - ((F' n).card : ℝ) / ((F'' n).card : ℝ)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio_tendsto
      exact h.congr fun n ↦ by
        rw [sub_div, div_self (Nat.cast_pos.mpr (hF''_ne_all n).card_pos).ne']
    have hup := ((hF''_symm_tendsto g).add (hdiff_zero.const_mul 2)).div hratio_tendsto one_ne_zero
    rw [mul_zero, add_zero, zero_div] at hup
    refine squeeze_zero' (Eventually.of_forall fun _ ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ (hup.congr fun _ ↦ rfl)
    filter_upwards [hF'_ev_ne] with n hF'ne
    have hposF' : (0 : ℝ) < ((F' n).card : ℝ) := Nat.cast_pos.mpr hF'ne.card_pos
    have hposF'' : (0 : ℝ) < ((F'' n).card : ℝ) := Nat.cast_pos.mpr (hF''_ne_all n).card_pos
    have htri : ((g • F' n) ∆ F' n).card ≤
        ((g • F'' n) ∆ F'' n).card + 2 * (F'' n \ F' n).card := by
      have hsub : (g • F' n) ∆ F' n ⊆
          ((g • F'' n) ∆ F'' n) ∪ (g • (F'' n \ F' n)) ∪ (F'' n \ F' n) := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_sdiff,
          Finset.mem_smul_finset, smul_eq_mul] at hx ⊢
        rcases hx with ⟨⟨y, hyF', rfl⟩, hxnotF'⟩ | ⟨hxF', hxnotgF'⟩
        · exact if hgy : g * y ∈ F'' n then Or.inr ⟨hgy, hxnotF'⟩
            else Or.inl (Or.inl (Or.inl ⟨⟨y, hF'_sub_F'' n hyF', rfl⟩, hgy⟩))
        · by_cases hxg : x ∈ g • F'' n
          · obtain ⟨y, hyF'', rfl⟩ := Finset.mem_smul_finset.mp hxg
            exact Or.inl (Or.inr ⟨y, ⟨hyF'', fun hyF' ↦ hxnotgF' ⟨y, hyF', rfl⟩⟩, rfl⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨hF'_sub_F'' n hxF',
              fun h ↦ hxg (Finset.mem_smul_finset.mpr h)⟩))
      calc ((g • F' n) ∆ F' n).card
          ≤ (((g • F'' n) ∆ F'' n) ∪ (g • (F'' n \ F' n)) ∪ (F'' n \ F' n)).card :=
            Finset.card_le_card hsub
        _ ≤ ((g • F'' n) ∆ F'' n).card + (g • (F'' n \ F' n)).card + (F'' n \ F' n).card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        _ = ((g • F'' n) ∆ F'' n).card + 2 * (F'' n \ F' n).card := by
            rw [hcard_smul]; omega
    have htri_real : (((g • F' n) ∆ F' n).card : ℝ) ≤
        (((g • F'' n) ∆ F'' n).card : ℝ) + 2 * (((F'' n).card : ℝ) - ((F' n).card : ℝ)) := by
      have hc : ((F'' n \ F' n).card : ℝ) = ((F'' n).card : ℝ) - ((F' n).card : ℝ) := by
        rw [Finset.card_sdiff_of_subset (hF'_sub_F'' n),
          Nat.cast_sub (Finset.card_le_card (hF'_sub_F'' n))]
      rw [← hc]; exact_mod_cast htri
    dsimp only [Pi.div_apply]
    rw [show ((((g • F'' n) ∆ F'' n).card : ℝ) / ((F'' n).card : ℝ) +
          2 * ((((F'' n).card : ℝ) - ((F' n).card : ℝ)) / ((F'' n).card : ℝ))) /
          (((F' n).card : ℝ) / ((F'' n).card : ℝ)) =
        ((((g • F'' n) ∆ F'' n).card : ℝ) +
          2 * (((F'' n).card : ℝ) - ((F' n).card : ℝ))) / ((F' n).card : ℝ) by
      field_simp [hposF'.ne', hposF''.ne']]
    exact div_le_div_of_nonneg_right htri_real hposF'.le
  have mk_isFoelner : ∀ (S : ℕ → Finset L), (∀ᶠ n in atTop, (S n).Nonempty) →
      (∀ g : L, Tendsto (fun n ↦ ((((g • S n) ∆ S n).card : ℝ) / ((S n).card : ℝ))) atTop (𝓝 0)) →
      let _ : MeasurableSpace L := ⊤;
      IsFoelner L Measure.count atTop (fun n ↦ (S n : Set L)) := fun S hne hlim ↦ by
    let : MeasurableSpace L := ⊤
    refine ⟨Eventually.of_forall fun _ ↦ trivial, hne.mono fun _ hn ↦ by simp [hn.ne_empty],
      Eventually.of_forall fun _ ↦ by simp, fun g ↦ ?_⟩
    have hof := ENNReal.tendsto_ofReal (hlim g); rw [ENNReal.ofReal_zero] at hof
    refine hof.congr' (hne.mono fun n hn ↦ ?_); dsimp only
    rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Measure.count_apply_finset,
      Measure.count_apply_finset, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn.card_pos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact ⟨F', F'', hF'_mem, hF''_mem, hsand1, hsand2, hratio_tendsto, hF'_ev_ne,
    Eventually.of_forall hF''_ne_all, mk_isFoelner F' hF'_ev_ne hF'_symm_tendsto,
    mk_isFoelner F'' (Eventually.of_forall hF''_ne_all) hF''_symm_tendsto⟩

end VanHove

end MeasureTheory
