module

public import PaperLib.SetTheory.Descriptive.TotallyImperfect
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Strong Measure Zero Spaces and Sets

This module develops Borel's strong measure zero subsets of pseudometric spaces
(`Descriptive.IsStrongMeasureZeroSet`), strong measure zero pseudometric spaces
(`Descriptive.IsStrongMeasureZeroMetric`), and strong measure zero subsets of $\mathbb{R}$
(`Descriptive.IsStrongMeasureZeroReal`), establishing their extended-diameter, subspace,
open/closed-interval, and open-ball characterizations, $\sigma$-ideal closure, invariance under
uniformly continuous, Lipschitz, isometric, and affine maps, vanishing Hausdorff measure, Hausdorff
dimension, and Lebesgue outer measure, and total imperfection in complete metric spaces.

## Main declarations

- `Descriptive.IsStrongMeasureZeroMetric`, `Descriptive.IsStrongMeasureZeroSet`,
  `Descriptive.IsStrongMeasureZeroReal`, `Descriptive.isStrongMeasureZeroSet_iff_ediam`,
  `Descriptive.isStrongMeasureZeroSet_iff_isStrongMeasureZeroMetric_subtype`,
  `Descriptive.isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal`: Borel's strong measure zero
  predicates and their metric, subspace, and real interval/ball characterizations.
- `Descriptive.isStrongMeasureZeroSet_empty`, `Descriptive.isStrongMeasureZeroSet_singleton`,
  `Descriptive.IsStrongMeasureZeroSet.mono`, `Descriptive.IsStrongMeasureZeroSet.iUnion`,
  `Set.Countable.isStrongMeasureZeroSet`,
  `Descriptive.IsStrongMeasureZeroSet.image_of_uniformContinuousOn`,
  `LipschitzOnWith.isStrongMeasureZeroSet_image`,
  `Descriptive.IsStrongMeasureZeroReal.image_linear`: $\sigma$-ideal closure and
  uniform/Lipschitz/isometric/affine invariance.
- `Descriptive.IsStrongMeasureZeroSet.hausdorffMeasure_eq_zero`,
  `Descriptive.IsStrongMeasureZeroSet.dimH_eq_zero`,
  `Descriptive.IsStrongMeasureZeroSet.volume_eq_zero`,
  `Descriptive.IsStrongMeasureZeroReal.volume_eq_zero`,
  `Descriptive.IsStrongMeasureZeroReal.nullMeasurableSet`, `Perfect.not_isStrongMeasureZeroSet`,
  `Descriptive.IsStrongMeasureZeroSet.isTotallyImperfect`: vanishing Hausdorff and Lebesgue
  measures, zero Hausdorff dimension, and total imperfection.
-/

@[expose] public section

namespace Descriptive

section StrongMeasureZeroPseudometric

open Set Metric
open scoped ENNReal

/-- A pseudometric space $X$ has **strong measure zero** (`IsStrongMeasureZeroMetric X`) if for
every $\varepsilon : \mathbb{N} \to (0, \infty)$, $X$ is covered by bounded subsets
$U_n \subseteq X$ with $\mathrm{diam}(U_n) < \varepsilon_n$. -/
def IsStrongMeasureZeroMetric (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
    ∃ U : ℕ → Set X, (⋃ n, U n) = Set.univ ∧
      ∀ n, Bornology.IsBounded (U n) ∧ Metric.diam (U n) < ε n

/-- Definitional equality unfolding `IsStrongMeasureZeroMetric`. -/
lemma isStrongMeasureZeroMetric_def (X : Type*) [PseudoMetricSpace X] :
    IsStrongMeasureZeroMetric X =
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
        ∃ U : ℕ → Set X, (⋃ n, U n) = Set.univ ∧
          ∀ n, Bornology.IsBounded (U n) ∧ Metric.diam (U n) < ε n := rfl

/-- A subset $s$ of a pseudometric space $X$ has **strong measure zero**
(`IsStrongMeasureZeroSet s`) if for every $\varepsilon : \mathbb{N} \to (0, \infty)$, $s$ is a
countable union of bounded subsets $U_n \subseteq s$ with $\mathrm{diam}(U_n) < \varepsilon_n$. -/
def IsStrongMeasureZeroSet {X : Type*} [PseudoMetricSpace X] (s : Set X) : Prop :=
  ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
    ∃ U : ℕ → Set X, (∀ n, U n ⊆ s) ∧ (⋃ n, U n) = s ∧
      ∀ n, Bornology.IsBounded (U n) ∧ Metric.diam (U n) < ε n

/-- Definitional equality unfolding `IsStrongMeasureZeroSet`. -/
lemma isStrongMeasureZeroSet_def {X : Type*} [PseudoMetricSpace X] (s : Set X) :
    IsStrongMeasureZeroSet s =
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
        ∃ U : ℕ → Set X, (∀ n, U n ⊆ s) ∧ (⋃ n, U n) = s ∧
          ∀ n, Bornology.IsBounded (U n) ∧ Metric.diam (U n) < ε n := rfl

variable {X : Type*} [PseudoMetricSpace X]

/-- Defining equivalence for `IsStrongMeasureZeroSet`. -/
@[simp, grind =]
theorem isStrongMeasureZeroSet_iff {s : Set X} :
    IsStrongMeasureZeroSet s ↔
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
        ∃ U : ℕ → Set X, (∀ n, U n ⊆ s) ∧ (⋃ n, U n) = s ∧
          ∀ n, Bornology.IsBounded (U n) ∧ Metric.diam (U n) < ε n :=
  Iff.rfl

/-- Defining equivalence for `IsStrongMeasureZeroMetric`. -/
@[simp, grind =]
theorem isStrongMeasureZeroMetric_iff :
    IsStrongMeasureZeroMetric X ↔
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
        ∃ U : ℕ → Set X, (⋃ n, U n) = Set.univ ∧
          ∀ n, Bornology.IsBounded (U n) ∧ Metric.diam (U n) < ε n :=
  Iff.rfl

/-- Extended-diameter characterization of `IsStrongMeasureZeroSet`. -/
theorem isStrongMeasureZeroSet_iff_ediam {s : Set X} :
    IsStrongMeasureZeroSet s ↔
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
        ∃ U : ℕ → Set X, s ⊆ ⋃ n, U n ∧ ∀ n, ediam (U n) < ENNReal.ofReal (ε n) := by
  refine ⟨fun hs ε hε ↦ ?_, fun hs ε hε ↦ ?_⟩
  · obtain ⟨U, _, hUs, hU⟩ := hs ε hε
    refine ⟨U, hUs.symm.subset, fun n ↦ ?_⟩
    have hne : ediam (U n) ≠ ⊤ := Metric.isBounded_iff_ediam_ne_top.mp (hU n).1
    rw [← ENNReal.ofReal_toReal hne, ← Metric.diam]
    exact (ENNReal.ofReal_lt_ofReal_iff (hε n)).mpr (hU n).2
  · obtain ⟨U, hUs, hU⟩ := hs ε hε
    refine ⟨fun n ↦ U n ∩ s, fun n ↦ inter_subset_right,
      Subset.antisymm (iUnion_subset fun n ↦ inter_subset_right)
        (fun x hx ↦ let ⟨n, hxn⟩ := mem_iUnion.mp (hUs hx); mem_iUnion.mpr ⟨n, hxn, hx⟩),
      fun n ↦ ?_⟩
    have hed : ediam (U n ∩ s) < ENNReal.ofReal (ε n) :=
      (ediam_mono inter_subset_left).trans_lt (hU n)
    have hne : ediam (U n ∩ s) ≠ ⊤ := (hed.trans_le le_top).ne
    refine ⟨Metric.isBounded_iff_ediam_ne_top.mpr hne, ?_⟩
    rwa [Metric.diam, ← ENNReal.ofReal_lt_ofReal_iff (hε n), ENNReal.ofReal_toReal hne]

/-- Whole-space characterization of `IsStrongMeasureZeroMetric` via `IsStrongMeasureZeroSet`. -/
theorem isStrongMeasureZeroMetric_iff_isStrongMeasureZeroSet_univ :
    IsStrongMeasureZeroMetric X ↔ IsStrongMeasureZeroSet (Set.univ : Set X) :=
  ⟨fun h ε hε ↦ let ⟨U, hU_cov, hU⟩ := h ε hε; ⟨U, fun _ ↦ subset_univ _, hU_cov, hU⟩,
   fun h ε hε ↦ let ⟨U, _, hU_cov, hU⟩ := h ε hε; ⟨U, hU_cov, hU⟩⟩

/-- Extended-diameter characterization of `IsStrongMeasureZeroMetric`. -/
theorem isStrongMeasureZeroMetric_iff_ediam :
    IsStrongMeasureZeroMetric X ↔
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
        ∃ U : ℕ → Set X, (⋃ n, U n) = Set.univ ∧ ∀ n, ediam (U n) < ENNReal.ofReal (ε n) := by
  rw [isStrongMeasureZeroMetric_iff_isStrongMeasureZeroSet_univ, isStrongMeasureZeroSet_iff_ediam]
  simp [univ_subset_iff]

/-- Subspace characterization of `IsStrongMeasureZeroSet`. -/
theorem isStrongMeasureZeroSet_iff_isStrongMeasureZeroMetric_subtype {s : Set X} :
    IsStrongMeasureZeroSet s ↔ IsStrongMeasureZeroMetric s := by
  rw [isStrongMeasureZeroSet_iff_ediam, isStrongMeasureZeroMetric_iff_ediam]
  refine ⟨fun hs ε hε ↦ ?_, fun hs ε hε ↦ ?_⟩
  · obtain ⟨U, hUs, hU⟩ := hs ε hε
    refine ⟨fun n ↦ Subtype.val ⁻¹' (U n), by
      ext ⟨x, hx⟩
      simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      exact mem_iUnion.mp (hUs hx), fun n ↦ ?_⟩
    refine (?_ : ediam (Subtype.val ⁻¹' (U n) : Set s) ≤ ediam (U n)).trans_lt (hU n)
    rw [← Isometry.ediam_image isometry_subtypeVal]
    exact ediam_mono (image_preimage_subset _ _)
  · obtain ⟨V, hV_cov, hV⟩ := hs ε hε
    refine ⟨fun n ↦ Subtype.val '' (V n), fun x hx ↦ ?_, fun n ↦ ?_⟩
    · have hx' : (⟨x, hx⟩ : s) ∈ ⋃ n, V n := by rw [hV_cov]; trivial
      obtain ⟨n, hxn⟩ := mem_iUnion.mp hx'
      exact mem_iUnion.mpr ⟨n, ⟨x, hx⟩, hxn, rfl⟩
    · rw [Isometry.ediam_image isometry_subtypeVal]
      exact hV n

/-- The empty subset of a pseudometric space has strong measure zero. -/
@[grind .]
theorem isStrongMeasureZeroSet_empty : IsStrongMeasureZeroSet (∅ : Set X) :=
  isStrongMeasureZeroSet_iff_ediam.mpr fun ε hε ↦
    ⟨fun _ ↦ ∅, empty_subset _, fun n ↦ by simp [ENNReal.ofReal_pos.mpr (hε n)]⟩

/-- Every singleton subset of a pseudometric space has strong measure zero. -/
@[grind .]
theorem isStrongMeasureZeroSet_singleton (x : X) : IsStrongMeasureZeroSet ({x} : Set X) :=
  isStrongMeasureZeroSet_iff_ediam.mpr fun ε hε ↦
    ⟨fun _ ↦ {x}, subset_iUnion (fun _ : ℕ ↦ ({x} : Set X)) 0,
      fun n ↦ by simp [ENNReal.ofReal_pos.mpr (hε n)]⟩

/-- Downward monotonicity of `IsStrongMeasureZeroSet`. -/
theorem IsStrongMeasureZeroSet.mono {s t : Set X} (ht : IsStrongMeasureZeroSet t) (hst : s ⊆ t) :
    IsStrongMeasureZeroSet s := by
  rw [isStrongMeasureZeroSet_iff_ediam] at ht ⊢
  exact fun ε hε ↦ let ⟨U, hUt, hU⟩ := ht ε hε; ⟨U, hst.trans hUt, hU⟩

/-- Closure of `IsStrongMeasureZeroSet` under set differences. -/
theorem IsStrongMeasureZeroSet.sdiff {s t : Set X} (hs : IsStrongMeasureZeroSet s) :
    IsStrongMeasureZeroSet (s \ t) :=
  hs.mono sdiff_subset

/-- Countable union closure of `IsStrongMeasureZeroSet`. -/
theorem IsStrongMeasureZeroSet.iUnion {s : ℕ → Set X}
    (hs : ∀ n, IsStrongMeasureZeroSet (s n)) : IsStrongMeasureZeroSet (⋃ n, s n) := by
  rw [isStrongMeasureZeroSet_iff_ediam]
  intro ε hε
  let e := Nat.pairEquiv
  choose U hUs hU using fun k ↦ isStrongMeasureZeroSet_iff_ediam.mp (hs k)
    (fun m ↦ ε (e (k, m))) (fun m ↦ hε (e (k, m)))
  refine ⟨fun n ↦ U (e.symm n).1 (e.symm n).2, iUnion_subset fun k x hx ↦ ?_,
    fun n ↦ by simpa using hU (e.symm n).1 (e.symm n).2⟩
  obtain ⟨m, hxm⟩ := mem_iUnion.mp (hUs k hx)
  exact mem_iUnion.mpr ⟨e (k, m), by simpa using hxm⟩

/-- Binary union closure of `IsStrongMeasureZeroSet`. -/
theorem IsStrongMeasureZeroSet.union {s t : Set X} (hs : IsStrongMeasureZeroSet s)
    (ht : IsStrongMeasureZeroSet t) : IsStrongMeasureZeroSet (s ∪ t) :=
  (IsStrongMeasureZeroSet.iUnion (s := fun n ↦ if n = 0 then s else t) fun n ↦ by
    split_ifs; exacts [hs, ht]).mono <|
    union_subset (subset_iUnion_of_subset 0 (by simp)) (subset_iUnion_of_subset 1 (by simp))

/-- Every countable subset of a pseudometric space has strong measure zero. -/
theorem _root_.Set.Countable.isStrongMeasureZeroSet {s : Set X} (hs : s.Countable) :
    IsStrongMeasureZeroSet s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact isStrongMeasureZeroSet_empty
  · obtain ⟨f, rfl⟩ := hs.exists_eq_range hne
    have h_eq : range f = ⋃ n, {f n} := by ext x; simp [eq_comm]
    exact h_eq ▸ IsStrongMeasureZeroSet.iUnion fun n ↦ isStrongMeasureZeroSet_singleton (f n)

/-- Every countable pseudometric space has strong measure zero. -/
theorem IsStrongMeasureZeroMetric.of_countable [Countable X] :
    IsStrongMeasureZeroMetric X :=
  isStrongMeasureZeroMetric_iff_isStrongMeasureZeroSet_univ.mpr
    Set.countable_univ.isStrongMeasureZeroSet

end StrongMeasureZeroPseudometric

section StrongMeasureZeroImages

open Set Metric
open scoped NNReal

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The image of a strong measure zero subset under a map uniformly continuous on that subset has
strong measure zero. -/
theorem IsStrongMeasureZeroSet.image_of_uniformContinuousOn {s : Set X}
    (hs : IsStrongMeasureZeroSet s) {f : X → Y} (hf : UniformContinuousOn f s) :
    IsStrongMeasureZeroSet (f '' s) := by
  rw [isStrongMeasureZeroSet_iff_ediam]
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at hf
  choose δ hδ_pos hδ_spec using fun n ↦ hf (ε n / 2) (half_pos (hε n))
  obtain ⟨U, hU_sub, hU_cov, hU⟩ := isStrongMeasureZeroSet_iff.mp hs δ hδ_pos
  refine ⟨fun n ↦ f '' (U n), by rw [← image_iUnion, hU_cov], fun n ↦ ?_⟩
  refine (ediam_le fun u hu v hv ↦ ?_).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (hε n)).mpr (half_lt_self (hε n)))
  rcases hu with ⟨x, hx, rfl⟩
  rcases hv with ⟨y, hy, rfl⟩
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal
    (hδ_spec n x (hU_sub n hx) y (hU_sub n hy)
      ((dist_le_diam_of_mem (hU n).1 hx hy).trans_lt (hU n).2)).le

/-- The image of a strong measure zero subset under a globally uniformly continuous map has strong
measure zero. -/
theorem IsStrongMeasureZeroSet.image_of_uniformContinuous {s : Set X}
    (hs : IsStrongMeasureZeroSet s) {f : X → Y} (hf : UniformContinuous f) :
    IsStrongMeasureZeroSet (f '' s) :=
  hs.image_of_uniformContinuousOn hf.uniformContinuousOn

/-- The image of a strong measure zero subset under a map Lipschitz on the subset has strong
measure zero. -/
theorem _root_.LipschitzOnWith.isStrongMeasureZeroSet_image {K : ℝ≥0} {s : Set X} {f : X → Y}
    (hf : LipschitzOnWith K f s) (hs : IsStrongMeasureZeroSet s) :
    IsStrongMeasureZeroSet (f '' s) :=
  hs.image_of_uniformContinuousOn hf.uniformContinuousOn

/-- The image of a strong measure zero subset under a globally Lipschitz map has strong measure
zero. -/
theorem _root_.LipschitzWith.isStrongMeasureZeroSet_image {K : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith K f) {s : Set X} (hs : IsStrongMeasureZeroSet s) :
    IsStrongMeasureZeroSet (f '' s) :=
  hs.image_of_uniformContinuous hf.uniformContinuous

/-- An isometry preserves and reflects strong measure zero subsets under direct image. -/
@[grind =]
theorem _root_.Isometry.isStrongMeasureZeroSet_image_iff {f : X → Y} (hf : Isometry f) {s : Set X} :
    IsStrongMeasureZeroSet (f '' s) ↔ IsStrongMeasureZeroSet s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_of_uniformContinuous hf.uniformContinuous⟩
  rw [isStrongMeasureZeroSet_iff_ediam] at h ⊢
  intro ε hε
  obtain ⟨U, hU_cov, hU⟩ := h ε hε
  refine ⟨fun n ↦ f ⁻¹' (U n), fun x hx ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨n, hxn⟩ := mem_iUnion.mp (hU_cov (mem_image_of_mem f hx))
    exact mem_iUnion.mpr ⟨n, hxn⟩
  · rw [← hf.ediam_image]
    exact (ediam_mono (image_preimage_subset f (U n))).trans_lt (hU n)

end StrongMeasureZeroImages

section HausdorffAndPerfectObstruction

open Set MeasureTheory Measure Metric
open scoped ENNReal NNReal

private lemma tsum_ofReal_half_mul_inv_two_pow (δ : ℝ≥0) :
    (∑' n : ℕ, ENNReal.ofReal (((δ : ℝ) / 2) * (2⁻¹ : ℝ) ^ n)) = δ := by
  have hc : 0 ≤ (δ : ℝ) / 2 := by positivity
  have hfun : (fun n : ℕ ↦ ENNReal.ofReal (((δ : ℝ) / 2) * (2⁻¹ : ℝ) ^ n)) =
      fun n : ℕ ↦ ENNReal.ofReal ((δ : ℝ) / 2) * (2⁻¹ : ℝ≥0∞) ^ n := by
    ext n
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [hfun, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul hc, div_mul_cancel₀ _ two_ne_zero, ENNReal.ofReal_coe_nnreal]

/-- Every strong measure zero subset $s$ of a metric space $Z$ equipped with its Borel
$\sigma$-algebra has $d$-dimensional Hausdorff measure zero for every $d > 0$. -/
theorem IsStrongMeasureZeroSet.hausdorffMeasure_eq_zero {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {s : Set Z} (hs : IsStrongMeasureZeroSet s)
    {d : ℝ} (hd : 0 < d) : μH[d] s = 0 := by
  rw [← nonpos_iff_eq_zero, hausdorffMeasure_apply]
  refine iSup₂_le fun r hr ↦ ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [zero_add]
  have hr1_pos : 0 < (min r 1).toReal :=
    ENNReal.toReal_pos (lt_min hr zero_lt_one).ne'
      ((min_le_right r 1).trans_lt ENNReal.one_lt_top).ne
  let c : ℝ := (δ : ℝ) / 2
  have hc : 0 < c := half_pos (by exact_mod_cast hδ)
  let ε : ℕ → ℝ := fun n ↦ min (min r 1).toReal ((c * (2⁻¹ : ℝ) ^ n) ^ d⁻¹)
  obtain ⟨U, hUs, hU⟩ := isStrongMeasureZeroSet_iff_ediam.mp hs ε fun n ↦
    lt_min hr1_pos (Real.rpow_pos_of_pos (mul_pos hc (pow_pos (by norm_num) n)) _)
  refine iInf₂_le_of_le U hUs <| iInf_le_of_le (fun n ↦ (hU n).le.trans ?_) ?_
  · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
      ((ENNReal.ofReal_toReal ((min_le_right r 1).trans_lt ENNReal.one_lt_top).ne).trans_le
        (min_le_left r 1))
  · refine (tsum_le_tsum fun n ↦ iSup_le fun _ ↦ ?_).trans_eq
      (tsum_ofReal_half_mul_inv_two_pow δ)
    have h1 : ediam (U n) ≤ ENNReal.ofReal ((c * (2⁻¹ : ℝ) ^ n) ^ d⁻¹) :=
      (hU n).le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    refine (ENNReal.rpow_le_rpow h1 hd.le).trans (le_of_eq ?_)
    have hpos : 0 ≤ c * (2⁻¹ : ℝ) ^ n := mul_nonneg hc.le (pow_nonneg (by norm_num) n)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hpos _) hd.le,
      ← Real.rpow_mul hpos, inv_mul_cancel₀ hd.ne', Real.rpow_one]

/-- Every strong measure zero subset $s$ of a metric space $Z$ has Hausdorff dimension zero. -/
theorem IsStrongMeasureZeroSet.dimH_eq_zero {Z : Type*} [MetricSpace Z] {s : Set Z}
    (hs : IsStrongMeasureZeroSet s) : dimH s = 0 := by
  borelize Z
  rw [← nonpos_iff_eq_zero]
  refine dimH_le fun d' hd' ↦ ?_
  rcases eq_or_ne d' 0 with rfl | hne
  · simp
  · exact (ENNReal.zero_ne_top ((hs.hausdorffMeasure_eq_zero
      (by exact_mod_cast pos_iff_ne_zero.mpr hne)).symm.trans hd')).elim

/-- In any complete metric space $Z$, no nonempty perfect subset satisfies
`IsStrongMeasureZeroSet`. -/
theorem _root_.Perfect.not_isStrongMeasureZeroSet {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    {P : Set Z} (hP : Perfect P) (hne : P.Nonempty) : ¬ IsStrongMeasureZeroSet P := by
  intro hsmz
  obtain ⟨ε, hε_pos, h_avoid⟩ := hP.exists_pos_forall_not_subset_iUnion_of_diam_lt hne
  obtain ⟨U, _, hU_cov, hU⟩ := isStrongMeasureZeroSet_iff.mp hsmz ε hε_pos
  exact h_avoid U hU hU_cov.symm.subset

/-- In any complete metric space $Z$, every strong measure zero subset is totally imperfect. -/
theorem IsStrongMeasureZeroSet.isTotallyImperfect {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    {s : Set Z} (hs : IsStrongMeasureZeroSet s) : IsTotallyImperfect s :=
  isTotallyImperfect_iff.mpr fun _ hP hne hPs ↦ hP.not_isStrongMeasureZeroSet hne (hs.mono hPs)

end HausdorffAndPerfectObstruction

section StrongMeasureZeroReal

open Set MeasureTheory Metric
open scoped ENNReal NNReal

/-- A subset $s \subseteq \mathbb{R}$ has **strong measure zero** (`IsStrongMeasureZeroReal s`) if
for every $\varepsilon : \mathbb{N} \to (0, \infty)$, there exist sequences
$a, b : \mathbb{N} \to \mathbb{R}$ with $a_n \le b_n$ and $b_n - a_n < \varepsilon_n$ covering $s$
by $\bigcup_n (a_n, b_n)$. -/
def IsStrongMeasureZeroReal (s : Set ℝ) : Prop :=
  ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
    ∃ a b : ℕ → ℝ, (∀ n, a n ≤ b n) ∧ (∀ n, b n - a n < ε n) ∧ s ⊆ ⋃ n, Set.Ioo (a n) (b n)

/-- Definitional equality unfolding `IsStrongMeasureZeroReal`. -/
lemma isStrongMeasureZeroReal_def (s : Set ℝ) :
    IsStrongMeasureZeroReal s =
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
        ∃ a b : ℕ → ℝ, (∀ n, a n ≤ b n) ∧ (∀ n, b n - a n < ε n) ∧
          s ⊆ ⋃ n, Set.Ioo (a n) (b n) := rfl

/-- Defining equivalence for `IsStrongMeasureZeroReal`. -/
@[simp, grind =]
theorem isStrongMeasureZeroReal_iff {s : Set ℝ} :
    IsStrongMeasureZeroReal s ↔
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
        ∃ a b : ℕ → ℝ, (∀ n, a n ≤ b n) ∧ (∀ n, b n - a n < ε n) ∧
          s ⊆ ⋃ n, Set.Ioo (a n) (b n) :=
  Iff.rfl

/-- Open-interval characterization of `IsStrongMeasureZeroReal` without $a_n \le b_n$. -/
theorem isStrongMeasureZeroReal_iff_Ioo {X : Set ℝ} :
    IsStrongMeasureZeroReal X ↔
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
        ∃ a b : ℕ → ℝ, (∀ n, b n - a n < ε n) ∧ X ⊆ ⋃ n, Set.Ioo (a n) (b n) := by
  refine ⟨fun hX ε hε ↦ let ⟨a, b, _, hlen, hcov⟩ := hX ε hε; ⟨a, b, hlen, hcov⟩,
    fun hX ε hε ↦ ?_⟩
  obtain ⟨a, b, hlen, hcov⟩ := hX ε hε
  exact ⟨fun n ↦ if a n ≤ b n then a n else 0,
    fun n ↦ if a n ≤ b n then b n else ε n / 2,
    fun n ↦ by dsimp only; split_ifs with h; exacts [h, (half_pos (hε n)).le],
    fun n ↦ by dsimp only; split_ifs with h; exacts [hlen n, by linarith [hε n]],
    hcov.trans (iUnion_mono fun n x hx ↦ by simpa [(hx.1.trans hx.2).le] using hx)⟩

/-- Closed-interval characterization of `IsStrongMeasureZeroReal`. -/
theorem isStrongMeasureZeroReal_iff_Icc {X : Set ℝ} :
    IsStrongMeasureZeroReal X ↔
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
        ∃ a b : ℕ → ℝ, (∀ n, a n ≤ b n) ∧ (∀ n, b n - a n < ε n) ∧
          X ⊆ ⋃ n, Set.Icc (a n) (b n) := by
  refine ⟨fun hX ε hε ↦ ?_, fun hX ε hε ↦ ?_⟩
  · obtain ⟨a, b, hab, hlen, hcov⟩ := hX ε hε
    exact ⟨a, b, hab, hlen, hcov.trans (iUnion_mono fun n ↦ Ioo_subset_Icc_self)⟩
  · obtain ⟨a, b, hab, hlen, hcov⟩ := hX (fun n ↦ ε n / 3) (fun n ↦ by linarith [hε n])
    exact ⟨fun n ↦ a n - ε n / 3, fun n ↦ b n + ε n / 3,
      fun n ↦ by dsimp only; linarith [hab n, hε n], fun n ↦ by dsimp only; linarith [hlen n],
      hcov.trans (iUnion_mono fun n x hx ↦
        ⟨by dsimp only; linarith [hx.1, hε n], by dsimp only; linarith [hx.2, hε n]⟩)⟩

/-- Open-ball characterization of `IsStrongMeasureZeroReal`. -/
theorem isStrongMeasureZeroReal_iff_ball {X : Set ℝ} :
    IsStrongMeasureZeroReal X ↔
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
        ∃ c r : ℕ → ℝ, (∀ n, 0 < r n) ∧ (∀ n, 2 * r n < ε n) ∧
          X ⊆ ⋃ n, Metric.ball (c n) (r n) := by
  refine ⟨fun hX ε hε ↦ ?_, fun hX ε hε ↦ ?_⟩
  · obtain ⟨a, b, hab, hlen, hcov⟩ := hX (fun n ↦ ε n / 2) (fun n ↦ half_pos (hε n))
    let c : ℕ → ℝ := fun n ↦ (a n + b n) / 2
    let r : ℕ → ℝ := fun n ↦ (b n - a n) / 2 + ε n / 8
    refine ⟨c, r, fun n ↦ by dsimp only [r]; linarith [hab n, hε n],
      fun n ↦ by dsimp only [r]; linarith [hlen n, hε n],
      hcov.trans (iUnion_mono fun n x hx ↦ ?_)⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by dsimp [c, r]; linarith [hx.1, hε n], by dsimp [c, r]; linarith [hx.2, hε n]⟩
  · obtain ⟨c, r, hr_pos, hr_len, hcov⟩ := hX ε hε
    exact ⟨fun n ↦ c n - r n, fun n ↦ c n + r n,
      fun n ↦ by dsimp only; linarith [hr_pos n], fun n ↦ by dsimp only; linarith [hr_len n],
      hcov.trans (iUnion_mono fun n x hx ↦ by rwa [Real.ball_eq_Ioo] at hx)⟩

/-- Agreement of `IsStrongMeasureZeroSet` and `IsStrongMeasureZeroReal` on $\mathbb{R}$. -/
theorem isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal {s : Set ℝ} :
    IsStrongMeasureZeroSet s ↔ IsStrongMeasureZeroReal s := by
  rw [isStrongMeasureZeroSet_iff_ediam, isStrongMeasureZeroReal_iff]
  refine ⟨fun hs ε hε ↦ ?_, fun hs ε hε ↦ ?_⟩
  · obtain ⟨U, hUs, hU⟩ := hs (fun n ↦ ε n / 3) (fun n ↦ by linarith [hε n])
    classical
    let c : ℕ → ℝ := fun n ↦ if h : (U n).Nonempty then h.some else 0
    refine ⟨fun n ↦ c n - ε n / 3, fun n ↦ c n + ε n / 3,
      fun n ↦ by dsimp only; linarith [hε n], fun n ↦ by dsimp only; linarith [hε n],
      fun x hx ↦ ?_⟩
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hUs hx)
    have hne : (U n).Nonempty := ⟨x, hxn⟩
    have hed : edist x (c n) < ENNReal.ofReal (ε n / 3) :=
      (edist_le_ediam_of_mem hxn (by simp [c, hne, hne.some_mem])).trans_lt (hU n)
    have hdist : dist x (c n) < ε n / 3 := by
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by linarith [hε n])] at hed
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    exact mem_iUnion.mpr ⟨n, by dsimp only; linarith [hdist.2], by dsimp only; linarith [hdist.1]⟩
  · obtain ⟨a, b, _, hlen, hcov⟩ := hs ε hε
    exact ⟨fun n ↦ Set.Ioo (a n) (b n), hcov, fun n ↦ by
      rw [Real.ediam_Ioo]; exact (ENNReal.ofReal_lt_ofReal_iff (hε n)).mpr (hlen n)⟩

/-- The empty subset of $\mathbb{R}$ has strong measure zero. -/
@[grind .]
theorem isStrongMeasureZeroReal_empty : IsStrongMeasureZeroReal ∅ :=
  fun ε hε ↦ ⟨fun _ ↦ 0, fun n ↦ ε n / 2, fun n ↦ (half_pos (hε n)).le,
    fun n ↦ by simpa using half_lt_self (hε n), empty_subset _⟩

/-- Every singleton in $\mathbb{R}$ has strong measure zero. -/
@[grind .]
theorem isStrongMeasureZeroReal_singleton (x : ℝ) : IsStrongMeasureZeroReal {x} :=
  isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal.mp (isStrongMeasureZeroSet_singleton x)

/-- Downward monotonicity of `IsStrongMeasureZeroReal`. -/
theorem IsStrongMeasureZeroReal.mono {s t : Set ℝ} (ht : IsStrongMeasureZeroReal t)
    (hst : s ⊆ t) : IsStrongMeasureZeroReal s :=
  isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal.mp
    ((isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal.mpr ht).mono hst)

/-- Countable union closure of `IsStrongMeasureZeroReal`. -/
theorem IsStrongMeasureZeroReal.iUnion {s : ℕ → Set ℝ}
    (hs : ∀ n, IsStrongMeasureZeroReal (s n)) : IsStrongMeasureZeroReal (⋃ n, s n) :=
  isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal.mp
    (IsStrongMeasureZeroSet.iUnion fun n ↦
      isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal.mpr (hs n))

/-- Binary union closure of `IsStrongMeasureZeroReal`. -/
theorem IsStrongMeasureZeroReal.union {s t : Set ℝ} (hs : IsStrongMeasureZeroReal s)
    (ht : IsStrongMeasureZeroReal t) : IsStrongMeasureZeroReal (s ∪ t) :=
  isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal.mp
    ((isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal.mpr hs).union
      (isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal.mpr ht))

/-- Every countable subset of $\mathbb{R}$ has strong measure zero. -/
theorem _root_.Set.Countable.isStrongMeasureZeroReal {s : Set ℝ} (hs : s.Countable) :
    IsStrongMeasureZeroReal s :=
  isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal.mp hs.isStrongMeasureZeroSet

/-- Invariance of `IsStrongMeasureZeroReal` under affine maps $x \mapsto c x + t$. -/
theorem IsStrongMeasureZeroReal.image_linear {s : Set ℝ} (hs : IsStrongMeasureZeroReal s)
    (c t : ℝ) : IsStrongMeasureZeroReal ((fun x ↦ c * x + t) '' s) := by
  rw [← isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal] at hs ⊢
  refine hs.image_of_uniformContinuous (Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_)
  refine ⟨ε / (|c| + 1), div_pos hε (by positivity), fun x y hxy ↦ ?_⟩
  rw [Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
  calc |c| * |x - y| ≤ (|c| + 1) * |x - y| := by gcongr; linarith
    _ < (|c| + 1) * (ε / (|c| + 1)) := by gcongr; exact hxy
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Every strong measure zero subset of $\mathbb{R}$ has Lebesgue outer measure zero. -/
theorem IsStrongMeasureZeroReal.volume_eq_zero {s : Set ℝ} (hs : IsStrongMeasureZeroReal s) :
    volume s = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [zero_add]
  have hc : 0 < (δ : ℝ) / 2 := half_pos (by exact_mod_cast hδ)
  let ε : ℕ → ℝ := fun n ↦ ((δ : ℝ) / 2) * (2⁻¹ : ℝ) ^ n
  obtain ⟨a, b, _, hlen, hcov⟩ := isStrongMeasureZeroReal_iff.mp hs ε
    fun n ↦ mul_pos hc (pow_pos (by norm_num) n)
  calc
    volume s ≤ ∑' n, volume (Set.Ioo (a n) (b n)) := (measure_mono hcov).trans (measure_iUnion_le _)
    _ ≤ ∑' n, ENNReal.ofReal (ε n) :=
      tsum_le_tsum fun n ↦ Real.volume_Ioo.trans_le (ENNReal.ofReal_le_ofReal (hlen n).le)
    _ = ↑δ := tsum_ofReal_half_mul_inv_two_pow δ

/-- Every strong measure zero subset of $\mathbb{R}$ is Lebesgue null-measurable. -/
theorem IsStrongMeasureZeroReal.nullMeasurableSet {s : Set ℝ} (hs : IsStrongMeasureZeroReal s) :
    NullMeasurableSet s volume :=
  NullMeasurableSet.of_null hs.volume_eq_zero

/-- Metric-space formulation: every strong measure zero subset of $\mathbb{R}$ has Lebesgue outer
measure zero. -/
theorem IsStrongMeasureZeroSet.volume_eq_zero {s : Set ℝ} (hs : IsStrongMeasureZeroSet s) :
    volume s = 0 :=
  (isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal.mp hs).volume_eq_zero

/-- Metric-space formulation: every strong measure zero subset of $\mathbb{R}$ is Lebesgue
null-measurable. -/
theorem IsStrongMeasureZeroSet.nullMeasurableSet {s : Set ℝ} (hs : IsStrongMeasureZeroSet s) :
    NullMeasurableSet s volume :=
  NullMeasurableSet.of_null hs.volume_eq_zero

/-- For $a < b$, the closed interval $[a, b] \subseteq \mathbb{R}$ does not satisfy
`IsStrongMeasureZeroReal`. -/
theorem not_isStrongMeasureZeroReal_Icc {a b : ℝ} (hab : a < b) :
    ¬ IsStrongMeasureZeroReal (Set.Icc a b) := by
  intro h
  have hvol := h.volume_eq_zero
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol
  linarith

/-- For $a < b$, the closed interval $[a, b] \subseteq \mathbb{R}$ does not satisfy
`IsStrongMeasureZeroSet`. -/
theorem not_isStrongMeasureZeroSet_Icc {a b : ℝ} (hab : a < b) :
    ¬ IsStrongMeasureZeroSet (Set.Icc a b) :=
  fun h ↦ not_isStrongMeasureZeroReal_Icc hab
    (isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal.mp h)

/-- The full real line $\mathbb{R}$ does not satisfy `IsStrongMeasureZeroReal`. -/
@[grind .]
theorem not_isStrongMeasureZeroReal_univ : ¬ IsStrongMeasureZeroReal (Set.univ : Set ℝ) :=
  fun h ↦ not_isStrongMeasureZeroReal_Icc zero_lt_one (h.mono (subset_univ _))

/-- The full real line $\mathbb{R}$ does not satisfy `IsStrongMeasureZeroSet`. -/
@[grind .]
theorem not_isStrongMeasureZeroSet_univ_real : ¬ IsStrongMeasureZeroSet (Set.univ : Set ℝ) :=
  fun h ↦ not_isStrongMeasureZeroReal_univ
    (isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal.mp h)

/-- The metric space $\mathbb{R}$ does not have strong measure zero. -/
@[grind .]
theorem not_isStrongMeasureZeroMetric_real : ¬ IsStrongMeasureZeroMetric ℝ := by
  rw [isStrongMeasureZeroMetric_iff_isStrongMeasureZeroSet_univ,
    isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal]
  exact not_isStrongMeasureZeroReal_univ

/-- Non-vacuity witness for `IsStrongMeasureZeroMetric` on a nontrivial pseudometric space. -/
lemma exists_nontrivial_isStrongMeasureZeroMetric :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : Nontrivial X), IsStrongMeasureZeroMetric X :=
  ⟨ℚ, inferInstance, inferInstance, IsStrongMeasureZeroMetric.of_countable⟩

/-- Non-tautology witness for `IsStrongMeasureZeroMetric` on a nontrivial pseudometric space. -/
lemma exists_nontrivial_not_isStrongMeasureZeroMetric :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : Nontrivial X), ¬ IsStrongMeasureZeroMetric X :=
  ⟨ℝ, inferInstance, inferInstance, not_isStrongMeasureZeroMetric_real⟩

/-- Non-vacuity witness for `IsStrongMeasureZeroSet` on a nontrivial pseudometric space. -/
lemma exists_nontrivial_isStrongMeasureZeroSet :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : Nontrivial X) (s : Set X),
      IsStrongMeasureZeroSet s :=
  ⟨ℝ, inferInstance, inferInstance, range ((↑) : ℚ → ℝ),
    (countable_range ((↑) : ℚ → ℝ)).isStrongMeasureZeroSet⟩

/-- Non-tautology witness for `IsStrongMeasureZeroSet` on a nontrivial pseudometric space. -/
lemma exists_nontrivial_not_isStrongMeasureZeroSet :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : Nontrivial X) (s : Set X),
      ¬ IsStrongMeasureZeroSet s :=
  ⟨ℝ, inferInstance, inferInstance, Set.Icc 0 1, not_isStrongMeasureZeroSet_Icc zero_lt_one⟩

/-- Non-vacuity witness for `IsStrongMeasureZeroReal` on a nontrivial subset of $\mathbb{R}$. -/
lemma exists_nontrivial_isStrongMeasureZeroReal :
    ∃ (s : Set ℝ) (_ : Nontrivial s), IsStrongMeasureZeroReal s :=
  ⟨{0, 1}, ⟨⟨0, mem_insert 0 {1}⟩, ⟨1, mem_insert_of_mem 0 rfl⟩, by simp⟩,
    (isStrongMeasureZeroReal_singleton 0).union (isStrongMeasureZeroReal_singleton 1)⟩

/-- Non-tautology witness for `IsStrongMeasureZeroReal`. -/
lemma exists_nontrivial_not_isStrongMeasureZeroReal :
    ∃ s : Set ℝ, ¬ IsStrongMeasureZeroReal s :=
  ⟨Set.Icc 0 1, not_isStrongMeasureZeroReal_Icc zero_lt_one⟩

end StrongMeasureZeroReal

end Descriptive
