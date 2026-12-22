module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.MeasureTheory.Function.Lp.Adjoint
public import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.WeakType
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Analysis.Normed.Group.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import TauCeti.Data.ENNReal.Inv

/-!
# Parabolic Calderón–Zygmund Theory on `ℝⁿ × ℝ`

This module develops the parabolic Calderón–Zygmund decomposition, weak-type `(1, 1)` estimate,
and strong-type `(p, p)` (`1 < p < ∞`) theorem on space-time `ℝⁿ × ℝ` equipped with the parabolic
metric `d_P((x, t), (y, s)) = max(‖x - y‖_∞, √(|t - s| / 2))` and Lebesgue product measure.

With this normalization, the parabolic dyadic box
`Q(k, m, n) = (∏ᵢ [mᵢ 2ᵏ, (mᵢ + 1) 2ᵏ)) × [n 4ᵏ, (n + 1) 4ᵏ)`
has closure equal to the exact parabolic closed ball of radius `2ᵏ / 2` around its center,
measure `2^{(n+2)k}`, and doubling constant `2^{n+2}`. Because `TauCeti`'s
`setLIntegral_compl_closedBall_enorm_le_of_hormander`, Marcinkiewicz interpolation
(`ContinuousLinearMap.eLpNorm_le_of_rpow_mul_meas_lt_le`), duality
(`ContinuousLinearMap.eLpNorm_le_of_eLpNorm_adjoint_le`), and `strongTypeExtension` are all
polymorphic over general metric/measure spaces, the full uniform strong-type `(p, p)` parabolic
singular integral theorem follows cleanly.

## Main declarations

* `TauCeti.PDE.ParabolicPoint`: space-time `(ι → ℝ) × ℝ` equipped with the parabolic metric.
* `TauCeti.PDE.parabolicDyadicBox`: parabolic dyadic boxes `Q(k, m, n)`.
* `TauCeti.PDE.parabolicCalderonZygmundGood`, `TauCeti.PDE.parabolicCalderonZygmundBad`:
  the parabolic Calderón–Zygmund decomposition.
* `TauCeti.PDE.parabolic_mul_volume_lt_enorm_le_of_hormander`: parabolic weak type `(1, 1)`.
* `TauCeti.PDE.exists_parabolic_eLpNorm_le_of_hormander`: uniform parabolic strong type `(p, p)`
  for `1 < p < ∞` with constant depending only on `dim`, `p`, `‖T‖`, and the Hörmander constants.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### Parabolic metric space `(ι → ℝ) × ℝ` -/

/-- Space-time `(ι → ℝ) × ℝ` equipped with the parabolic metric
`d_P((x, t), (y, s)) = max (dist x y) (√(|t - s| / 2))`. -/
structure ParabolicPoint (ι : Type*) where
  /-- Spatial coordinate in `ι → ℝ` (sup norm). -/
  space : ι → ℝ
  /-- Time coordinate in `ℝ`. -/
  time : ℝ

namespace ParabolicPoint

variable {ι : Type*}

/-- Equivalence between `ParabolicPoint ι` and `(ι → ℝ) × ℝ`. -/
@[expose] def toProdEquiv (ι : Type*) : ParabolicPoint ι ≃ (ι → ℝ) × ℝ where
  toFun z := (z.space, z.time)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[ext]
theorem ext {z w : ParabolicPoint ι} (hs : z.space = w.space) (ht : z.time = w.time) : z = w := by
  cases z; cases w; simp only [mk.injEq]; exact ⟨hs, ht⟩

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

private lemma sqrt_half_abs_sub_triangle (a b c : ℝ) :
    Real.sqrt (|a - c| / 2) ≤ Real.sqrt (|a - b| / 2) + Real.sqrt (|b - c| / 2) := by
  have h1 : |a - c| / 2 ≤ |a - b| / 2 + |b - c| / 2 := by
    have := abs_sub_le a b c
    linarith
  exact (Real.sqrt_le_sqrt h1).trans (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity))

/-- Parabolic metric on `ParabolicPoint ι`:
`max (dist z.space w.space) (√(|z.time - w.time| / 2))`. -/
instance instLsuU1 [Fintype ι] : MetricSpace (ParabolicPoint ι) where
  dist z w := max (dist z.space w.space) (Real.sqrt (|z.time - w.time| / 2))
  dist_self z := by simp
  dist_comm z w := by simp [dist_comm, abs_sub_comm]
  dist_triangle z₁ z₂ z₃ := by
    refine max_le ?_ ?_
    · exact (dist_triangle z₁.space z₂.space z₃.space).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (sqrt_half_abs_sub_triangle z₁.time z₂.time z₃.time).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _))
  eq_of_dist_eq_zero {z w} h := by
    have h1 : dist z.space w.space ≤ 0 := (le_max_left _ _).trans h.le
    have h2 : Real.sqrt (|z.time - w.time| / 2) ≤ 0 := (le_max_right _ _).trans h.le
    have hs : z.space = w.space := dist_le_zero.mp h1
    have ht0 : |z.time - w.time| / 2 = 0 := by
      have hsq : Real.sqrt (|z.time - w.time| / 2) = 0 :=
        le_antisymm h2 (Real.sqrt_nonneg _)
      exact (Real.sqrt_eq_zero (by positivity)).mp hsq
    have ht : z.time = w.time := sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
    exact ext hs ht

theorem dist_eq [Fintype ι] (z w : ParabolicPoint ι) :
    dist z w = max (dist z.space w.space) (Real.sqrt (|z.time - w.time| / 2)) := rfl

theorem mem_closedBall_iff [Fintype ι] {z w : ParabolicPoint ι} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ closedBall w r ↔
      z.space ∈ closedBall w.space r ∧
        z.time ∈ Icc (w.time - 2 * r ^ 2) (w.time + 2 * r ^ 2) := by
  simp only [mem_closedBall, dist_eq, max_le_iff, mem_Icc]
  refine and_congr_right fun _ => ?_
  rw [Real.sqrt_le_iff]
  constructor
  · rintro ⟨_, h⟩
    have habs : |z.time - w.time| ≤ 2 * r ^ 2 := by linarith
    rw [abs_sub_le_iff] at habs
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨hr, ?_⟩
    have habs : |z.time - w.time| ≤ 2 * r ^ 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith

theorem mem_ball_iff [Fintype ι] {z w : ParabolicPoint ι} {r : ℝ} (hr : 0 < r) :
    z ∈ ball w r ↔
      z.space ∈ ball w.space r ∧
        z.time ∈ Ioo (w.time - 2 * r ^ 2) (w.time + 2 * r ^ 2) := by
  simp only [mem_ball, dist_eq, max_lt_iff, mem_Ioo]
  refine and_congr_right fun _ => ?_
  rw [Real.sqrt_lt' hr]
  constructor
  · intro h
    have habs : |z.time - w.time| < 2 * r ^ 2 := by linarith
    rw [abs_sub_lt_iff] at habs
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have habs : |z.time - w.time| < 2 * r ^ 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    linarith

/-- Homeomorphism between `ParabolicPoint ι` and `(ι → ℝ) × ℝ`. -/
def toProdHomeomorph (ι : Type*) [Fintype ι] : ParabolicPoint ι ≃ₜ (ι → ℝ) × ℝ where
  toEquiv := toProdEquiv ι
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro z ε hε
    let δ : ℝ := min ε (Real.sqrt (ε / 2))
    have hδ : 0 < δ := lt_min hε (Real.sqrt_pos.mpr (by positivity))
    refine ⟨δ, hδ, fun w hw => ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    rw [dist_eq, max_lt_iff] at hw
    refine ⟨hw.1.trans_le (min_le_left _ _), ?_⟩
    have h2 : Real.sqrt (|w.time - z.time| / 2) < Real.sqrt (ε / 2) :=
      hw.2.trans_le (min_le_right _ _)
    have h3 : |w.time - z.time| / 2 < ε / 2 := by
      have := Real.lt_sq_of_sqrt_lt h2
      nlinarith [Real.sq_sqrt (show 0 ≤ ε / 2 by positivity)]
    change dist w.time z.time < ε
    rw [Real.dist_eq]
    linarith
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro p ε hε
    let δ : ℝ := min ε (2 * ε ^ 2)
    have hδ : 0 < δ := lt_min hε (by positivity)
    refine ⟨δ, hδ, fun q hq => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hq
    change dist (⟨q.1, q.2⟩ : ParabolicPoint ι) ⟨p.1, p.2⟩ < ε
    rw [dist_eq, max_lt_iff]
    refine ⟨hq.1.trans_le (min_le_left _ _), ?_⟩
    rw [Real.sqrt_lt' hε]
    have h2 : |q.2 - p.2| < 2 * ε ^ 2 := by
      simpa [Real.dist_eq] using hq.2.trans_le (min_le_right _ _)
    linarith

instance instLsuU2 [Fintype ι] : ProperSpace (ParabolicPoint ι) where
  isCompact_closedBall z r := by
    by_cases hr : 0 ≤ r
    · have hpre : closedBall z r = (toProdHomeomorph ι) ⁻¹'
          (closedBall z.space r ×ˢ Icc (z.time - 2 * r ^ 2) (z.time + 2 * r ^ 2)) := by
        ext w
        exact mem_closedBall_iff hr
      rw [hpre]
      exact (toProdHomeomorph ι).isClosedEmbedding.isCompact_preimage
        ((isCompact_closedBall z.space r).prod isCompact_Icc)
    · rw [closedBall_eq_empty.mpr (lt_of_not_ge hr)]
      exact isCompact_empty

/-- Measurable space on `ParabolicPoint ι`, induced from `(ι → ℝ) × ℝ`. -/
instance instLsuU3 : MeasurableSpace (ParabolicPoint ι) :=
  MeasurableSpace.comap (toProdEquiv ι) inferInstance

/-- Measurable equivalence between `ParabolicPoint ι` and `(ι → ℝ) × ℝ`. -/
@[expose] def toProdMeasurableEquiv (ι : Type*) : ParabolicPoint ι ≃ᵐ (ι → ℝ) × ℝ where
  toEquiv := toProdEquiv ι
  measurable_toFun := measurable_iff_comap_le.mpr le_rfl
  measurable_invFun := by
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    simpa [Set.preimage_preimage, toProdEquiv] using ht

instance instLsuU4 [Fintype ι] : BorelSpace (ParabolicPoint ι) where
  measurable_eq := by
    change MeasurableSpace.comap (toProdHomeomorph ι) inferInstance = borel (ParabolicPoint ι)
    rw [BorelSpace.measurable_eq (α := (ι → ℝ) × ℝ), borel, borel,
      MeasurableSpace.comap_generateFrom]
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨s, hs, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (hs.preimage (toProdHomeomorph ι).continuous)
    · intro u hu
      refine MeasurableSpace.measurableSet_generateFrom ⟨(toProdHomeomorph ι).symm ⁻¹' u,
        hu.preimage (toProdHomeomorph ι).symm.continuous, ?_⟩
      ext z
      simp

/-- Lebesgue product measure on `ParabolicPoint ι`, pulled back from `(ι → ℝ) × ℝ`. -/
instance instLsuU5 [Fintype ι] : MeasureSpace (ParabolicPoint ι) where
  volume := (volume : Measure ((ι → ℝ) × ℝ)).comap (toProdEquiv ι)

theorem measurePreserving_toProd [Fintype ι] :
    MeasurePreserving (toProdMeasurableEquiv ι) volume (volume : Measure ((ι → ℝ) × ℝ)) := by
  refine ⟨(toProdMeasurableEquiv ι).measurable, ?_⟩
  change Measure.map (toProdMeasurableEquiv ι)
    ((volume : Measure ((ι → ℝ) × ℝ)).comap (toProdEquiv ι)) = volume
  ext s hs
  rw [Measure.map_apply (toProdMeasurableEquiv ι).measurable hs,
    Measure.comap_apply (toProdEquiv ι) (toProdEquiv ι).injective
      (fun t ht => (toProdMeasurableEquiv ι).measurableSet_image.mpr ht) _
      ((toProdMeasurableEquiv ι).measurable hs)]
  change volume ((toProdEquiv ι) '' ((toProdEquiv ι) ⁻¹' s)) = volume s
  rw [Set.image_preimage_eq _ (toProdEquiv ι).surjective]

theorem measurePreserving_symm_toProd [Fintype ι] :
    MeasurePreserving (toProdMeasurableEquiv ι).symm (volume : Measure ((ι → ℝ) × ℝ)) volume :=
  (measurePreserving_toProd).symm (toProdMeasurableEquiv ι)

instance instLsuU6 [Fintype ι] : SigmaFinite (volume : Measure (ParabolicPoint ι)) := by
  have hmp := measurePreserving_symm_toProd (ι := ι)
  rw [← hmp.map_eq]
  exact (toProdMeasurableEquiv ι).symm.sigmaFinite_map

instance instLsuU7 [Fintype ι] : SFinite (volume : Measure (ParabolicPoint ι)) := inferInstance

theorem volume_preimage_toProd [Fintype ι] (s : Set ((ι → ℝ) × ℝ)) :
    volume ((toProdEquiv ι) ⁻¹' s) = volume s := by
  have h := (measurePreserving_symm_toProd (ι := ι)).measure_preimage_emb
    (toProdMeasurableEquiv ι).symm.measurableEmbedding ((toProdEquiv ι) ⁻¹' s)
  have heq : (toProdMeasurableEquiv ι).symm ⁻¹' ((toProdEquiv ι) ⁻¹' s) = s := by
    ext p; rfl
  rw [heq] at h
  exact h.symm

theorem volume_closedBall [Fintype ι] (z : ParabolicPoint ι) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall z r) = ENNReal.ofReal ((2 * r) ^ Fintype.card ι * (4 * r ^ 2)) := by
  have hpre : closedBall z r = (toProdEquiv ι) ⁻¹'
      (closedBall z.space r ×ˢ Icc (z.time - 2 * r ^ 2) (z.time + 2 * r ^ 2)) := by
    ext w
    exact mem_closedBall_iff hr
  rw [hpre, volume_preimage_toProd, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_pi_closedBall _ hr, Real.volume_Icc]
  have hlen : z.time + 2 * r ^ 2 - (z.time - 2 * r ^ 2) = 4 * r ^ 2 := by ring
  rw [hlen, ← ENNReal.ofReal_mul (by positivity)]

instance instLsuU8 [Fintype ι] : IsLocallyFiniteMeasure (volume : Measure (ParabolicPoint ι)) := by
  refine ⟨fun z => ⟨closedBall z 1, closedBall_mem_nhds z one_pos, ?_⟩⟩
  rw [volume_closedBall z zero_le_one]
  exact ENNReal.ofReal_lt_top

instance instLsuU9 [Fintype ι] :
    IsUnifLocDoublingMeasure (volume : Measure (ParabolicPoint ι)) where
  exists_measure_closedBall_le_mul'' := by
    refine ⟨(2 : ℝ≥0) ^ (Fintype.card ι + 2), eventually_nhdsWithin_of_forall fun r hr z => ?_⟩
    have hr0 : 0 ≤ r := le_of_lt (mem_Ioi.mp hr)
    rw [volume_closedBall z (by positivity), volume_closedBall z hr0]
    have hcalc : (2 * (2 * r)) ^ Fintype.card ι * (4 * (2 * r) ^ 2) =
        (2 : ℝ) ^ (Fintype.card ι + 2) * ((2 * r) ^ Fintype.card ι * (4 * r ^ 2)) := by
      rw [show 2 * (2 * r) = 2 * (2 * r) from rfl, mul_pow, pow_add]
      ring
    rw [hcalc, ENNReal.ofReal_mul (by positivity)]
    have hcoe : ENNReal.ofReal ((2 : ℝ) ^ (Fintype.card ι + 2)) =
        (((2 : ℝ≥0) ^ (Fintype.card ι + 2) : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      simp
    rw [hcoe]

end ParabolicPoint

/-! ### Parabolic dyadic boxes -/

section ParabolicDyadicBox

variable {ι : Type*}

/-- Position of the parabolic dyadic box of level `k` containing `z`:
spatial index `⌊z.space i / 2ᵏ⌋` and time index `⌊z.time / 4ᵏ⌋`. -/
def parabolicDyadicIndex (k : ℤ) (z : ParabolicPoint ι) : (ι → ℤ) × ℤ :=
  (dyadicIndex k z.space, ⌊z.time / (4 : ℝ) ^ k⌋)

@[simp]
theorem parabolicDyadicIndex_fst (k : ℤ) (z : ParabolicPoint ι) :
    (parabolicDyadicIndex k z).1 = dyadicIndex k z.space := by rfl

@[simp]
theorem parabolicDyadicIndex_snd (k : ℤ) (z : ParabolicPoint ι) :
    (parabolicDyadicIndex k z).2 = ⌊z.time / (4 : ℝ) ^ k⌋ := by rfl

/-- The parabolic dyadic box of level `k` and index `(m, n)`:
`(∏ᵢ [mᵢ 2ᵏ, (mᵢ + 1) 2ᵏ)) × [n 4ᵏ, (n + 1) 4ᵏ)`. -/
def parabolicDyadicBox (k : ℤ) (mn : (ι → ℤ) × ℤ) : Set (ParabolicPoint ι) :=
  {z | parabolicDyadicIndex k z = mn}

variable {j k : ℤ} {mn mn' : (ι → ℤ) × ℤ} {z w : ParabolicPoint ι}

@[simp]
theorem mem_parabolicDyadicBox :
    z ∈ parabolicDyadicBox k mn ↔ parabolicDyadicIndex k z = mn := Iff.rfl

theorem mem_parabolicDyadicBox_index (k : ℤ) (z : ParabolicPoint ι) :
    z ∈ parabolicDyadicBox k (parabolicDyadicIndex k z) := by rfl

theorem parabolicDyadicBox_eq_preimage (k : ℤ) (mn : (ι → ℤ) × ℤ) :
    parabolicDyadicBox k mn =
      (ParabolicPoint.toProdEquiv ι) ⁻¹'
        (dyadicCube k mn.1 ×ˢ Ico ((mn.2 : ℝ) * (4 : ℝ) ^ k) ((mn.2 + 1 : ℝ) * (4 : ℝ) ^ k)) := by
  have h4 : (0 : ℝ) < (4 : ℝ) ^ k := zpow_pos (by norm_num) k
  ext z
  simp only [mem_parabolicDyadicBox, parabolicDyadicIndex, Prod.ext_iff, mem_preimage,
    ParabolicPoint.toProdEquiv, Equiv.coe_fn_mk, mem_prod, mem_dyadicCube, mem_Ico,
    Int.floor_eq_iff, le_div_iff₀ h4, div_lt_iff₀ h4]

theorem measurableSet_parabolicDyadicBox [Countable ι] (k : ℤ) (mn : (ι → ℤ) × ℤ) :
    MeasurableSet (parabolicDyadicBox k mn) := by
  rw [parabolicDyadicBox_eq_preimage]
  exact ((measurableSet_dyadicCube k mn.1).prod measurableSet_Ico).preimage
    (ParabolicPoint.toProdMeasurableEquiv ι).measurable

theorem parabolicDyadicIndex_add_one (k : ℤ) (z : ParabolicPoint ι) :
    parabolicDyadicIndex (k + 1) z =
      (fun i => (parabolicDyadicIndex k z).1 i / 2, (parabolicDyadicIndex k z).2 / 4) := by
  ext
  · exact congrFun (dyadicIndex_add_one k z.space) _
  · simp only [parabolicDyadicIndex_snd]
    rw [zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0), ← div_div]
    exact_mod_cast Int.floor_div_natCast (z.time / (4 : ℝ) ^ k) 4

theorem parabolicDyadicIndex_eq_of_le (hjk : j ≤ k)
    (h : parabolicDyadicIndex j z = parabolicDyadicIndex j w) :
    parabolicDyadicIndex k z = parabolicDyadicIndex k w := by
  induction k, hjk using Int.leInduction with
  | base => exact h
  | succ k _ ih =>
      rw [parabolicDyadicIndex_add_one, parabolicDyadicIndex_add_one, ih]

theorem parabolicDyadicBox_subset_parabolicDyadicBox (hjk : j ≤ k)
    (hz : z ∈ parabolicDyadicBox j mn) :
    parabolicDyadicBox j mn ⊆ parabolicDyadicBox k (parabolicDyadicIndex k z) :=
  fun _ hw => parabolicDyadicIndex_eq_of_le hjk (hw.trans hz.symm)

/-- Center of the parabolic dyadic box of level `k` and index `(m, n)`. -/
def parabolicDyadicCenter (k : ℤ) (mn : (ι → ℤ) × ℤ) : ParabolicPoint ι :=
  ⟨fun i => ((mn.1 i : ℝ) + 2⁻¹) * 2 ^ k, ((mn.2 : ℝ) + 2⁻¹) * (4 : ℝ) ^ k⟩

theorem center_mem_parabolicDyadicBox (k : ℤ) (mn : (ι → ℤ) × ℤ) :
    parabolicDyadicCenter k mn ∈ parabolicDyadicBox k mn := by
  rw [parabolicDyadicBox_eq_preimage]
  refine ⟨centre_mem_dyadicCube k mn.1, ?_⟩
  have h4 : (0 : ℝ) < (4 : ℝ) ^ k := zpow_pos (by norm_num) k
  simp only [parabolicDyadicCenter, ParabolicPoint.toProdEquiv, Equiv.coe_fn_mk, mem_Ico]
  constructor <;> nlinarith

theorem parabolicDyadicBox_nonempty (k : ℤ) (mn : (ι → ℤ) × ℤ) :
    (parabolicDyadicBox k mn).Nonempty :=
  ⟨parabolicDyadicCenter k mn, center_mem_parabolicDyadicBox k mn⟩

theorem disjoint_parabolicDyadicBox :
    Disjoint (parabolicDyadicBox k mn) (parabolicDyadicBox k mn') ↔ mn ≠ mn' := by
  refine ⟨fun h hm => ?_, fun h => Set.disjoint_left.2 fun _ hz hz' => h (hz.symm.trans hz')⟩
  subst hm
  exact (parabolicDyadicBox_nonempty k mn).ne_empty (disjoint_self.1 h)

theorem parabolicDyadicBox_subset_or_disjoint (hjk : j ≤ k) (mn mn' : (ι → ℤ) × ℤ) :
    parabolicDyadicBox j mn ⊆ parabolicDyadicBox k mn' ∨
      Disjoint (parabolicDyadicBox j mn) (parabolicDyadicBox k mn') := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨z, hzj, hzk⟩
  rw [← mem_parabolicDyadicBox.1 hzk]
  exact parabolicDyadicBox_subset_parabolicDyadicBox hjk hzj

section FintypeBox

variable [Fintype ι]

private theorem two_mul_half_two_zpow_sq (k : ℤ) :
    2 * ((2 : ℝ) ^ k / 2) ^ 2 = (4 : ℝ) ^ k / 2 := by
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast]
  rw [h4]; ring

theorem closedBall_parabolicDyadicCenter (k : ℤ) (mn : (ι → ℤ) × ℤ) :
    closedBall (parabolicDyadicCenter k mn) ((2 : ℝ) ^ k / 2) =
      (ParabolicPoint.toProdEquiv ι) ⁻¹'
        (closedBall (fun i => ((mn.1 i : ℝ) + 2⁻¹) * 2 ^ k) ((2 : ℝ) ^ k / 2) ×ˢ
          Icc ((mn.2 : ℝ) * (4 : ℝ) ^ k) ((mn.2 + 1 : ℝ) * (4 : ℝ) ^ k)) := by
  ext z
  rw [ParabolicPoint.mem_closedBall_iff (by positivity)]
  simp only [parabolicDyadicCenter, mem_preimage, ParabolicPoint.toProdEquiv, Equiv.coe_fn_mk,
    mem_prod, two_mul_half_two_zpow_sq]
  refine and_congr_right fun _ => ?_
  have h1 : ((mn.2 : ℝ) + 2⁻¹) * (4 : ℝ) ^ k - (4 : ℝ) ^ k / 2 = (mn.2 : ℝ) * (4 : ℝ) ^ k := by ring
  have h2 : ((mn.2 : ℝ) + 2⁻¹) * (4 : ℝ) ^ k + (4 : ℝ) ^ k / 2 = (mn.2 + 1 : ℝ) * (4 : ℝ) ^ k := by
    ring
  rw [h1, h2]

theorem parabolicDyadicBox_subset_closedBall (k : ℤ) (mn : (ι → ℤ) × ℤ) :
    parabolicDyadicBox k mn ⊆ closedBall (parabolicDyadicCenter k mn) ((2 : ℝ) ^ k / 2) := by
  rw [parabolicDyadicBox_eq_preimage, closedBall_parabolicDyadicCenter]
  exact preimage_mono (prod_mono (dyadicCube_subset_closedBall k mn.1) Ico_subset_Icc_self)

theorem parabolicDyadicBox_ae_eq_closedBall (k : ℤ) (mn : (ι → ℤ) × ℤ) :
    parabolicDyadicBox k mn =ᵐ[volume]
      closedBall (parabolicDyadicCenter k mn) ((2 : ℝ) ^ k / 2) := by
  rw [parabolicDyadicBox_eq_preimage, closedBall_parabolicDyadicCenter]
  set A₁ := dyadicCube k mn.1
  set B₁ := closedBall (fun i => ((mn.1 i : ℝ) + 2⁻¹) * 2 ^ k) ((2 : ℝ) ^ k / 2)
  set A₂ := Ico ((mn.2 : ℝ) * (4 : ℝ) ^ k) ((mn.2 + 1 : ℝ) * (4 : ℝ) ^ k)
  set B₂ := Icc ((mn.2 : ℝ) * (4 : ℝ) ^ k) ((mn.2 + 1 : ℝ) * (4 : ℝ) ^ k)
  have hsub : A₁ ×ˢ A₂ ⊆ B₁ ×ˢ B₂ :=
    prod_mono (dyadicCube_subset_closedBall k mn.1) Ico_subset_Icc_self
  have hdiff_sub : (B₁ ×ˢ B₂) \ (A₁ ×ˢ A₂) ⊆ ((B₁ \ A₁) ×ˢ B₂) ∪ (B₁ ×ˢ (B₂ \ A₂)) := by
    rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hnot⟩
    by_cases hxA : x ∈ A₁
    · exact Or.inr ⟨hx, ht, fun htA => hnot ⟨hxA, htA⟩⟩
    · exact Or.inl ⟨⟨hx, hxA⟩, ht⟩
  have hμ1 : volume (B₁ \ A₁) = 0 :=
    (ae_eq_set.mp (dyadicCube_ae_eq_closedBall k mn.1)).2
  have hμ2 : volume (B₂ \ A₂) = 0 :=
    (ae_eq_set.mp Ico_ae_eq_Icc).2
  have hnull : (volume : Measure ((ι → ℝ) × ℝ)) ((B₁ ×ˢ B₂) \ (A₁ ×ˢ A₂)) = 0 := by
    refine measure_mono_null hdiff_sub ?_
    rw [Measure.volume_eq_prod]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, hμ1, zero_mul]
    · rw [Measure.prod_prod, hμ2, mul_zero]
  have hprod : A₁ ×ˢ A₂ =ᵐ[volume] B₁ ×ˢ B₂ :=
    ae_eq_set.mpr ⟨measure_mono_null (sdiff_eq_empty.mpr hsub).subset measure_empty, hnull⟩
  exact (ParabolicPoint.measurePreserving_toProd).quasiMeasurePreserving.preimage_ae_eq hprod

theorem volume_parabolicDyadicBox (k : ℤ) (mn : (ι → ℤ) × ℤ) :
    volume (parabolicDyadicBox k mn) =
      ENNReal.ofReal ((2 : ℝ) ^ k) ^ (Fintype.card ι + 2) := by
  rw [parabolicDyadicBox_eq_preimage, ParabolicPoint.volume_preimage_toProd,
    Measure.volume_eq_prod, Measure.prod_prod, volume_dyadicCube, Real.volume_Ico]
  have h4 : (mn.2 + 1 : ℝ) * (4 : ℝ) ^ k - (mn.2 : ℝ) * (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    have h4' : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul,
        mul_comm, zpow_mul, zpow_natCast]
    rw [h4']; ring
  rw [h4, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ← pow_add]

theorem volume_parabolicDyadicBox_pos (k : ℤ) (mn : (ι → ℤ) × ℤ) :
    0 < volume (parabolicDyadicBox k mn) := by
  rw [volume_parabolicDyadicBox]
  exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) _

theorem volume_parabolicDyadicBox_ne_top (k : ℤ) (mn : (ι → ℤ) × ℤ) :
    volume (parabolicDyadicBox k mn) ≠ ∞ := by
  rw [volume_parabolicDyadicBox]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

theorem volume_parabolicDyadicBox_add_one (k : ℤ) (mn mn' : (ι → ℤ) × ℤ) :
    volume (parabolicDyadicBox (k + 1) mn') =
      2 ^ (Fintype.card ι + 2) * volume (parabolicDyadicBox k mn) := by
  rw [volume_parabolicDyadicBox, volume_parabolicDyadicBox, zpow_add_one₀ two_ne_zero,
    ENNReal.ofReal_mul (by positivity), mul_pow, ENNReal.ofReal_ofNat, mul_comm]

theorem volume_closedBall_parabolicDyadicBox_le (c : ℝ) (k : ℤ) (mn : (ι → ℤ) × ℤ) :
    volume (closedBall (parabolicDyadicCenter k mn) (c * ((2 : ℝ) ^ k / 2))) ≤
      ENNReal.ofReal c ^ (Fintype.card ι + 2) * volume (parabolicDyadicBox k mn) := by
  rcases lt_or_ge c 0 with hc | hc
  · rw [closedBall_eq_empty.2 (mul_neg_of_neg_of_pos hc (by positivity)), measure_empty]
    exact zero_le
  · rw [ParabolicPoint.volume_closedBall _ (by positivity), volume_parabolicDyadicBox]
    have hcalc : (2 * (c * ((2 : ℝ) ^ k / 2))) ^ Fintype.card ι *
        (4 * (c * ((2 : ℝ) ^ k / 2)) ^ 2) =
        c ^ (Fintype.card ι + 2) * ((2 : ℝ) ^ k) ^ (Fintype.card ι + 2) := by
      have h1 : 2 * (c * ((2 : ℝ) ^ k / 2)) = c * (2 : ℝ) ^ k := by ring
      have h2 : 4 * (c * ((2 : ℝ) ^ k / 2)) ^ 2 = c ^ 2 * ((2 : ℝ) ^ k) ^ 2 := by ring
      rw [h1, h2, mul_pow, pow_add, pow_add]
      ring
    rw [hcalc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hc,
      ENNReal.ofReal_pow (by positivity)]

theorem tendsto_volume_parabolicDyadicBox_atTop (mn : ℤ → (ι → ℤ) × ℤ) :
    Tendsto (fun k => volume (parabolicDyadicBox k (mn k))) atTop (𝓝 ∞) := by
  simp_rw [volume_parabolicDyadicBox, ← ENNReal.ofReal_pow (zpow_nonneg zero_le_two _)]
  refine ENNReal.tendsto_ofReal_atTop.comp <|
    (tendsto_pow_atTop (by omega : Fintype.card ι + 2 ≠ 0)).comp <|
      tendsto_atTop_atTop_of_monotone (fun _ _ h => zpow_le_zpow_right₀ one_le_two h) fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt b
  exact ⟨n, hn.le.trans <| by exact_mod_cast (Nat.lt_two_pow_self).le⟩

/-- **Parabolic Lebesgue differentiation theorem** along parabolic dyadic boxes. -/
theorem ae_tendsto_setLAverage_parabolicDyadicBox {g : ParabolicPoint ι → ℝ≥0∞}
    (hg : AEMeasurable g) (hg' : ∫⁻ z, g z ≠ ∞) :
    ∀ᵐ z, Tendsto
      (fun k => ⨍⁻ w in parabolicDyadicBox k (parabolicDyadicIndex k z), g w ∂volume)
      atBot (𝓝 (g z)) := by
  have hv := (IsUnifLocDoublingMeasure.vitaliFamily
    (volume : Measure (ParabolicPoint ι)) 1).ae_tendsto_lintegral_div hg hg'
  filter_upwards [hv] with z hz
  have hδ : Tendsto (fun k : ℤ => (2 : ℝ) ^ k / 2) atBot (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => mem_Ioi.2 (by positivity)⟩
    have htwo : Tendsto (fun k : ℤ => (2 : ℝ) ^ k) atBot (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, Real.rpow_intCast] using
        (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
          ((tendsto_intCast_atBot_iff (R := ℝ)).2 tendsto_id)
    simpa using htwo.div_const 2
  have hball := IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt
    (volume : Measure (ParabolicPoint ι))
    (fun k => parabolicDyadicCenter k (parabolicDyadicIndex k z)) _ hδ
    (Eventually.of_forall fun k => by
      rw [one_mul]
      exact parabolicDyadicBox_subset_closedBall k _ (mem_parabolicDyadicBox_index k z))
  refine (hz.comp hball).congr fun k => ?_
  simp only [Function.comp_apply, setLAverage_eq]
  rw [setLIntegral_congr (parabolicDyadicBox_ae_eq_closedBall k (parabolicDyadicIndex k z)),
    measure_congr (parabolicDyadicBox_ae_eq_closedBall k (parabolicDyadicIndex k z))]

end FintypeBox

end ParabolicDyadicBox

/-! ### Parabolic Calderón–Zygmund decomposition -/

section ParabolicCZDecomposition

variable {ι : Type*} [Fintype ι]

/-- Maximal parabolic dyadic boxes on which the average of `g` exceeds `t`. -/
def parabolicCZBoxes (g : ParabolicPoint ι → ℝ≥0∞) (t : ℝ≥0∞) : Set (ℤ × ((ι → ℤ) × ℤ)) :=
  {q | t < ⨍⁻ z in parabolicDyadicBox q.1 q.2, g z ∂volume ∧
    ∀ j mn, q.1 < j → parabolicDyadicBox q.1 q.2 ⊆ parabolicDyadicBox j mn →
      ⨍⁻ z in parabolicDyadicBox j mn, g z ∂volume ≤ t}

theorem mul_volume_lt_setLIntegral_of_mem_parabolicCZBoxes {g : ParabolicPoint ι → ℝ≥0∞}
    {t : ℝ≥0∞} {q : ℤ × ((ι → ℤ) × ℤ)} (hq : q ∈ parabolicCZBoxes g t) :
    t * volume (parabolicDyadicBox q.1 q.2) < ∫⁻ z in parabolicDyadicBox q.1 q.2, g z := by
  have h := hq.1
  rwa [setLAverage_eq, ENNReal.lt_div_iff_mul_lt (.inl (volume_parabolicDyadicBox_pos _ _).ne')
    (.inl (volume_parabolicDyadicBox_ne_top _ _))] at h

theorem setLAverage_le_of_mem_parabolicCZBoxes {g : ParabolicPoint ι → ℝ≥0∞}
    {t : ℝ≥0∞} {q : ℤ × ((ι → ℤ) × ℤ)} (hq : q ∈ parabolicCZBoxes g t) :
    ⨍⁻ z in parabolicDyadicBox q.1 q.2, g z ∂volume ≤ 2 ^ (Fintype.card ι + 2) * t := by
  obtain ⟨z, hz⟩ := parabolicDyadicBox_nonempty q.1 q.2
  have hsub := parabolicDyadicBox_subset_parabolicDyadicBox (lt_add_one q.1).le hz
  have hparent := hq.2 _ _ (lt_add_one q.1) hsub
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ w in parabolicDyadicBox q.1 q.2, g w
      ≤ ∫⁻ w in parabolicDyadicBox (q.1 + 1) (parabolicDyadicIndex (q.1 + 1) z), g w :=
        lintegral_mono_set hsub
    _ = volume (parabolicDyadicBox (q.1 + 1) (parabolicDyadicIndex (q.1 + 1) z)) *
          ⨍⁻ w in parabolicDyadicBox (q.1 + 1) (parabolicDyadicIndex (q.1 + 1) z), g w ∂volume :=
        (measure_mul_setLAverage _ (volume_parabolicDyadicBox_ne_top _ _)).symm
    _ ≤ volume (parabolicDyadicBox (q.1 + 1) (parabolicDyadicIndex (q.1 + 1) z)) * t := by gcongr
    _ = 2 ^ (Fintype.card ι + 2) * t * volume (parabolicDyadicBox q.1 q.2) := by
        rw [volume_parabolicDyadicBox_add_one q.1 q.2]; ring

theorem pairwiseDisjoint_parabolicCZBoxes {g : ParabolicPoint ι → ℝ≥0∞} {t : ℝ≥0∞} :
    (parabolicCZBoxes g t).PairwiseDisjoint fun q => parabolicDyadicBox q.1 q.2 := by
  have key : ∀ q ∈ parabolicCZBoxes g t, ∀ q' ∈ parabolicCZBoxes g t, q.1 ≤ q'.1 → q ≠ q' →
      Disjoint (parabolicDyadicBox q.1 q.2) (parabolicDyadicBox q'.1 q'.2) := by
    intro q hq q' hq' hle hne
    refine (parabolicDyadicBox_subset_or_disjoint hle q.2 q'.2).resolve_left fun hsub => ?_
    rcases hle.lt_or_eq with hlt | heq
    · exact (hq'.1.trans_le (hq.2 _ _ hlt hsub)).false
    · obtain ⟨z, hz⟩ := parabolicDyadicBox_nonempty q.1 q.2
      have hz' := mem_parabolicDyadicBox.1 (hsub hz)
      rw [← heq, mem_parabolicDyadicBox.1 hz] at hz'
      exact hne (Prod.ext heq hz')
  intro q hq q' hq' hne
  rcases le_total q.1 q'.1 with h | h
  · exact key q hq q' hq' h hne
  · exact (key q' hq' q hq h hne.symm).symm

theorem exists_mem_parabolicCZBoxes_of_lt_setLAverage {g : ParabolicPoint ι → ℝ≥0∞} {t : ℝ≥0∞}
    (hg : ∫⁻ z, g z ≠ ∞) (ht : t ≠ 0) {k : ℤ} {mn : (ι → ℤ) × ℤ}
    (h : t < ⨍⁻ z in parabolicDyadicBox k mn, g z ∂volume) :
    ∃ q ∈ parabolicCZBoxes g t, k ≤ q.1 ∧ parabolicDyadicBox k mn ⊆ parabolicDyadicBox q.1 q.2 := by
  obtain ⟨z, hz⟩ := parabolicDyadicBox_nonempty k mn
  let A : ℤ → ℝ≥0∞ := fun j => ⨍⁻ w in parabolicDyadicBox j (parabolicDyadicIndex j z), g w ∂volume
  have hsmall : ∀ᶠ j in atTop, A j < t := by
    have hlim : Tendsto
        (fun j => (∫⁻ w, g w) / volume (parabolicDyadicBox j (parabolicDyadicIndex j z)))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div (tendsto_volume_parabolicDyadicBox_atTop _) (.inr hg)
    filter_upwards [(tendsto_order.1 hlim).2 t (pos_iff_ne_zero.2 ht)] with j hj
    refine lt_of_le_of_lt ?_ hj
    simp only [A, setLAverage_eq]
    exact ENNReal.div_le_div_right (setLIntegral_le_lintegral _ _) _
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  obtain ⟨j₀, ⟨hkj₀, hj₀⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := fun j => k ≤ j ∧ t < A j)
    ⟨N, fun j hj => le_of_not_gt fun hNj => (hN j hNj.le).not_gt hj.2⟩
    ⟨k, le_rfl, by simpa [A, mem_parabolicDyadicBox.1 hz] using h⟩
  refine ⟨(j₀, parabolicDyadicIndex j₀ z), ⟨hj₀, fun j mn' hj hsub => ?_⟩, hkj₀,
    parabolicDyadicBox_subset_parabolicDyadicBox hkj₀ hz⟩
  have hmn' : parabolicDyadicIndex j z = mn' :=
    mem_parabolicDyadicBox.1 (hsub (mem_parabolicDyadicBox_index j₀ z))
  subst hmn'
  exact le_of_not_gt fun hlt => (hmax j ⟨hkj₀.trans hj.le, hlt⟩).not_gt hj

theorem ae_le_of_forall_notMem_parabolicCZBoxes {g : ParabolicPoint ι → ℝ≥0∞} {t : ℝ≥0∞}
    (hg : AEMeasurable g) (hg' : ∫⁻ z, g z ≠ ∞) (ht : t ≠ 0) :
    ∀ᵐ z, (∀ q ∈ parabolicCZBoxes g t, z ∉ parabolicDyadicBox q.1 q.2) → g z ≤ t := by
  filter_upwards [ae_tendsto_setLAverage_parabolicDyadicBox hg hg'] with z hz hnot
  refine le_of_tendsto hz (Eventually.of_forall fun k => le_of_not_gt fun hlt => ?_)
  obtain ⟨q, hq, -, hsub⟩ := exists_mem_parabolicCZBoxes_of_lt_setLAverage hg' ht hlt
  exact hnot q hq (hsub (mem_parabolicDyadicBox_index k z))

theorem measurableSet_biUnion_parabolicCZBoxes (g : ParabolicPoint ι → ℝ≥0∞) (t : ℝ≥0∞) :
    MeasurableSet (⋃ q ∈ parabolicCZBoxes g t, parabolicDyadicBox q.1 q.2) :=
  MeasurableSet.biUnion (to_countable _) fun q _ => measurableSet_parabolicDyadicBox q.1 q.2

theorem mul_volume_biUnion_parabolicCZBoxes_le {g : ParabolicPoint ι → ℝ≥0∞} {t : ℝ≥0∞} :
    t * volume (⋃ q ∈ parabolicCZBoxes g t, parabolicDyadicBox q.1 q.2) ≤
      ∫⁻ z in ⋃ q ∈ parabolicCZBoxes g t, parabolicDyadicBox q.1 q.2, g z := by
  rw [measure_biUnion (to_countable _) pairwiseDisjoint_parabolicCZBoxes
      fun q _ => measurableSet_parabolicDyadicBox _ _,
    lintegral_biUnion (to_countable _) (fun q _ => measurableSet_parabolicDyadicBox _ _)
      pairwiseDisjoint_parabolicCZBoxes,
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun q => (mul_volume_lt_setLIntegral_of_mem_parabolicCZBoxes q.property).le

private theorem mul_volume_biUnion_parabolicClosedBall_le (c : ℝ)
    (g : ParabolicPoint ι → ℝ≥0∞) (t : ℝ≥0∞) :
    t * volume (⋃ q ∈ parabolicCZBoxes g t,
        closedBall (parabolicDyadicCenter q.1 q.2) (c * ((2 : ℝ) ^ q.1 / 2))) ≤
      ENNReal.ofReal c ^ (Fintype.card ι + 2) * ∫⁻ z, g z := by
  calc _ ≤ t * ∑' q : parabolicCZBoxes g t, volume
        (closedBall (parabolicDyadicCenter q.val.1 q.val.2) (c * ((2 : ℝ) ^ q.val.1 / 2))) :=
        mul_le_mul_right (measure_biUnion_le _ (to_countable _) _) _
    _ ≤ t * ∑' q : parabolicCZBoxes g t,
          ENNReal.ofReal c ^ (Fintype.card ι + 2) * volume (parabolicDyadicBox q.val.1 q.val.2) :=
        mul_le_mul_right (tsum_le_tsum fun q => volume_closedBall_parabolicDyadicBox_le c _ _) _
    _ = ENNReal.ofReal c ^ (Fintype.card ι + 2) *
          (t * volume (⋃ q ∈ parabolicCZBoxes g t, parabolicDyadicBox q.1 q.2)) := by
        rw [ENNReal.tsum_mul_left, measure_biUnion (to_countable _)
          pairwiseDisjoint_parabolicCZBoxes fun q _ => measurableSet_parabolicDyadicBox q.1 q.2]
        ring
    _ ≤ ENNReal.ofReal c ^ (Fintype.card ι + 2) * ∫⁻ z, g z :=
        mul_le_mul_right (mul_volume_biUnion_parabolicCZBoxes_le.trans
          (setLIntegral_le_lintegral _ _)) _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bad part of `f` on a parabolic dyadic box `q`. -/
def parabolicCalderonZygmundBad (f : ParabolicPoint ι → E) (q : ℤ × ((ι → ℤ) × ℤ)) :
    ParabolicPoint ι → E :=
  (parabolicDyadicBox q.1 q.2).indicator fun z =>
    f z - ⨍ w in parabolicDyadicBox q.1 q.2, f w ∂volume

/-- Good part of the parabolic Calderón–Zygmund decomposition of `f` at height `t`. -/
def parabolicCalderonZygmundGood (f : ParabolicPoint ι → E) (t : ℝ≥0∞) :
    ParabolicPoint ι → E :=
  fun z => f z - ∑' q : parabolicCZBoxes (‖f ·‖ₑ) t, parabolicCalderonZygmundBad f q z

theorem parabolicCalderonZygmundBad_of_mem {f : ParabolicPoint ι → E}
    {q : ℤ × ((ι → ℤ) × ℤ)} {z : ParabolicPoint ι} (hz : z ∈ parabolicDyadicBox q.1 q.2) :
    parabolicCalderonZygmundBad f q z = f z - ⨍ w in parabolicDyadicBox q.1 q.2, f w ∂volume :=
  indicator_of_mem hz _

theorem parabolicCalderonZygmundBad_of_notMem {f : ParabolicPoint ι → E}
    {q : ℤ × ((ι → ℤ) × ℤ)} {z : ParabolicPoint ι} (hz : z ∉ parabolicDyadicBox q.1 q.2) :
    parabolicCalderonZygmundBad f q z = 0 :=
  indicator_of_notMem hz _

theorem parabolicCalderonZygmundGood_of_mem {f : ParabolicPoint ι → E} {t : ℝ≥0∞}
    {q : ℤ × ((ι → ℤ) × ℤ)} {z : ParabolicPoint ι}
    (hq : q ∈ parabolicCZBoxes (‖f ·‖ₑ) t) (hz : z ∈ parabolicDyadicBox q.1 q.2) :
    parabolicCalderonZygmundGood f t z = ⨍ w in parabolicDyadicBox q.1 q.2, f w ∂volume := by
  have hsum : ∑' q' : parabolicCZBoxes (‖f ·‖ₑ) t, parabolicCalderonZygmundBad f q' z =
      parabolicCalderonZygmundBad f q z := by
    refine tsum_eq_single (f := fun q' : parabolicCZBoxes (‖f ·‖ₑ) t =>
      parabolicCalderonZygmundBad f q' z) ⟨q, hq⟩ fun q' hne =>
        parabolicCalderonZygmundBad_of_notMem fun hz' => ?_
    exact Set.disjoint_left.1 (pairwiseDisjoint_parabolicCZBoxes q'.property hq
      fun h => hne (Subtype.ext h)) hz' hz
  rw [parabolicCalderonZygmundGood, hsum, parabolicCalderonZygmundBad_of_mem hz, sub_sub_cancel]

theorem parabolicCalderonZygmundGood_of_forall_notMem {f : ParabolicPoint ι → E} {t : ℝ≥0∞}
    {z : ParabolicPoint ι}
    (hz : ∀ q ∈ parabolicCZBoxes (‖f ·‖ₑ) t, z ∉ parabolicDyadicBox q.1 q.2) :
    parabolicCalderonZygmundGood f t z = f z := by
  simp [parabolicCalderonZygmundGood, parabolicCalderonZygmundBad_of_notMem (hz _ (Subtype.prop _))]

theorem integral_parabolicCalderonZygmundBad [CompleteSpace E] (f : ParabolicPoint ι → E)
    (q : ℤ × ((ι → ℤ) × ℤ)) :
    ∫ z, parabolicCalderonZygmundBad f q z = 0 := by
  rw [parabolicCalderonZygmundBad, integral_indicator (measurableSet_parabolicDyadicBox q.1 q.2)]
  exact setAverage_sub_setAverage (volume_parabolicDyadicBox_ne_top q.1 q.2) f

theorem lintegral_enorm_parabolicCalderonZygmundBad_le (f : ParabolicPoint ι → E)
    (q : ℤ × ((ι → ℤ) × ℤ)) :
    ∫⁻ z, ‖parabolicCalderonZygmundBad f q z‖ₑ ≤
      2 * ∫⁻ z in parabolicDyadicBox q.1 q.2, ‖f z‖ₑ := by
  simp_rw [parabolicCalderonZygmundBad, eNorm_indicator_eq_indicator_eNorm]
  rw [lintegral_indicator (measurableSet_parabolicDyadicBox q.1 q.2), two_mul]
  calc ∫⁻ z in parabolicDyadicBox q.1 q.2,
        ‖f z - ⨍ w in parabolicDyadicBox q.1 q.2, f w ∂volume‖ₑ
      ≤ ∫⁻ z in parabolicDyadicBox q.1 q.2,
          (‖f z‖ₑ + ‖⨍ w in parabolicDyadicBox q.1 q.2, f w ∂volume‖ₑ) :=
        lintegral_mono fun _ => eNorm_sub_le
    _ = (∫⁻ z in parabolicDyadicBox q.1 q.2, ‖f z‖ₑ) +
          ∫⁻ _ in parabolicDyadicBox q.1 q.2, ‖⨍ w in parabolicDyadicBox q.1 q.2, f w ∂volume‖ₑ :=
        lintegral_add_right _ measurable_const
    _ ≤ _ := by
        rw [setLIntegral_const, mul_comm]
        gcongr
        exact measure_mul_enorm_setAverage_le _ _ _

theorem ae_enorm_parabolicCalderonZygmundGood_le {f : ParabolicPoint ι → E} {t : ℝ≥0∞}
    (hf : Integrable f) (ht : t ≠ 0) :
    ∀ᵐ z, ‖parabolicCalderonZygmundGood f t z‖ₑ ≤ 2 ^ (Fintype.card ι + 2) * t := by
  filter_upwards [ae_le_of_forall_notMem_parabolicCZBoxes hf.1.eNorm hf.2.ne ht] with z hz
  by_cases hmem : ∃ q ∈ parabolicCZBoxes (‖f ·‖ₑ) t, z ∈ parabolicDyadicBox q.1 q.2
  · obtain ⟨q, hq, hzq⟩ := hmem
    rw [parabolicCalderonZygmundGood_of_mem hq hzq]
    exact (enorm_setAverage_le_setLAverage _ _ _).trans
      (setLAverage_le_of_mem_parabolicCZBoxes hq)
  · push Not at hmem
    rw [parabolicCalderonZygmundGood_of_forall_notMem hmem]
    exact (hz hmem).trans (le_mul_of_one_le_left' (one_le_pow₀ one_le_two))

theorem lintegral_enorm_parabolicCalderonZygmundGood_le (f : ParabolicPoint ι → E) (t : ℝ≥0∞) :
    ∫⁻ z, ‖parabolicCalderonZygmundGood f t z‖ₑ ≤ ∫⁻ z, ‖f z‖ₑ := by
  set Ω := ⋃ q ∈ parabolicCZBoxes (‖f ·‖ₑ) t, parabolicDyadicBox q.1 q.2
  have hΩ : MeasurableSet Ω := measurableSet_biUnion_parabolicCZBoxes _ _
  rw [← lintegral_add_compl _ hΩ, ← lintegral_add_compl (fun z => ‖f z‖ₑ) hΩ]
  gcongr ?_ + ?_
  · simp only [Ω]
    rw [lintegral_biUnion (to_countable _) (fun q _ => measurableSet_parabolicDyadicBox _ _)
        pairwiseDisjoint_parabolicCZBoxes,
      lintegral_biUnion (to_countable _) (fun q _ => measurableSet_parabolicDyadicBox _ _)
        pairwiseDisjoint_parabolicCZBoxes]
    refine tsum_le_tsum fun q => ?_
    rw [setLIntegral_congr_fun (measurableSet_parabolicDyadicBox _ _)
      fun z hz => by rw [parabolicCalderonZygmundGood_of_mem q.property hz], setLIntegral_const,
        mul_comm]
    exact measure_mul_enorm_setAverage_le _ _ _
  · refine (setLIntegral_congr_fun hΩ.compl fun z hz => ?_).le
    rw [parabolicCalderonZygmundGood_of_forall_notMem fun q hq hzq => hz (mem_biUnion hq hzq)]

theorem aestronglyMeasurable_parabolicCalderonZygmundGood {f : ParabolicPoint ι → E}
    (hf : AEStronglyMeasurable f) (t : ℝ≥0∞) :
    AEStronglyMeasurable (parabolicCalderonZygmundGood f t) := by
  set Ω := ⋃ q ∈ parabolicCZBoxes (‖f ·‖ₑ) t, parabolicDyadicBox q.1 q.2
  have hΩ : MeasurableSet Ω := measurableSet_biUnion_parabolicCZBoxes _ _
  rw [← Measure.restrict_univ (μ := volume), ← union_compl_self Ω, aestronglyMeasurable_union_iff]
  refine ⟨?_, ?_⟩
  · simp only [Ω, biUnion_eq_iUnion, aestronglyMeasurable_iUnion_iff]
    refine fun q =>
      (aestronglyMeasurable_const (b :=
        ⨍ w in parabolicDyadicBox q.val.1 q.val.2, f w ∂volume)).congr
        ?_
    filter_upwards [ae_restrict_mem (measurableSet_parabolicDyadicBox q.val.1 q.val.2)] with z hz
    rw [parabolicCalderonZygmundGood_of_mem q.property hz]
  · refine hf.restrict.congr ?_
    filter_upwards [ae_restrict_mem hΩ.compl] with z hz
    rw [parabolicCalderonZygmundGood_of_forall_notMem fun q hq hzq => hz (mem_biUnion hq hzq)]

theorem memLp_parabolicCalderonZygmundBad {f : ParabolicPoint ι → E} {p : ℝ≥0∞}
    (hf : MemLp f p) (q : ℤ × ((ι → ℤ) × ℤ)) :
    MemLp (parabolicCalderonZygmundBad f q) p := by
  have : IsFiniteMeasure (volume.restrict (parabolicDyadicBox q.1 q.2)) :=
    isFiniteMeasure_restrict.2 (volume_parabolicDyadicBox_ne_top q.1 q.2)
  rw [parabolicCalderonZygmundBad,
    memLp_indicator_iff_restrict (measurableSet_parabolicDyadicBox q.1 q.2).nullMeasurableSet]
  exact hf.restrict _ |>.sub (memLp_const _)

theorem sq_eLpNorm_parabolicCalderonZygmundGood_le {f : ParabolicPoint ι → E} {t : ℝ≥0∞}
    (hf : Integrable f) (ht : t ≠ 0) :
    eLpNorm (parabolicCalderonZygmundGood f t) 2 volume ^ 2 ≤
      2 ^ (Fintype.card ι + 2) * t * ∫⁻ z, ‖f z‖ₑ := by
  have hg := aestronglyMeasurable_parabolicCalderonZygmundGood hf.1 t
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hg
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at h
  rw [h]
  calc ∫⁻ z, ‖parabolicCalderonZygmundGood f t z‖ₑ ^ 2
      ≤ ∫⁻ z, 2 ^ (Fintype.card ι + 2) * t * ‖parabolicCalderonZygmundGood f t z‖ₑ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_enorm_parabolicCalderonZygmundGood_le hf ht] with z hz
        rw [sq]
        gcongr
    _ = 2 ^ (Fintype.card ι + 2) * t * ∫⁻ z, ‖parabolicCalderonZygmundGood f t z‖ₑ :=
        lintegral_const_mul'' _ hg.eNorm
    _ ≤ 2 ^ (Fintype.card ι + 2) * t * ∫⁻ z, ‖f z‖ₑ :=
        mul_le_mul_right (lintegral_enorm_parabolicCalderonZygmundGood_le f t) _

theorem memLp_two_parabolicCalderonZygmundGood {f : ParabolicPoint ι → E} {t : ℝ≥0∞}
    (hf : Integrable f) (ht : t ≠ 0) (ht' : t ≠ ∞) :
    MemLp (parabolicCalderonZygmundGood f t) 2 := by
  have h := (sq_eLpNorm_parabolicCalderonZygmundGood_le hf ht).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ht'.lt_top) hf.2
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((WithTop.pow_lt_top_iff.1 h).resolve_right two_ne_zero)

private theorem subsingleton_support_parabolicCalderonZygmundBad (f : ParabolicPoint ι → E)
    (t : ℝ≥0∞) (z : ParabolicPoint ι) :
    (Function.support fun q : parabolicCZBoxes (‖f ·‖ₑ) t =>
      parabolicCalderonZygmundBad f q z).Subsingleton := by
  have hmem {q : ℤ × ((ι → ℤ) × ℤ)} (h : parabolicCalderonZygmundBad f q z ≠ 0) :
      z ∈ parabolicDyadicBox q.1 q.2 :=
    by_contra fun hz => h (parabolicCalderonZygmundBad_of_notMem hz)
  intro q hq q' hq'
  by_contra hne
  exact Set.disjoint_left.1 (pairwiseDisjoint_parabolicCZBoxes q.property q'.property
    fun h => hne (Subtype.ext h)) (hmem hq) (hmem hq')

theorem hasSum_toLp_parabolicCalderonZygmundBad {f : ParabolicPoint ι → E} {t : ℝ≥0∞}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hf : MemLp f p)
    (hg : MemLp (parabolicCalderonZygmundGood f t) p) :
    HasSum
      (fun q : parabolicCZBoxes (‖f ·‖ₑ) t => (memLp_parabolicCalderonZygmundBad hf q.val).toLp _)
      ((hf.sub hg).toLp (f - parabolicCalderonZygmundGood f t)) := by
  set 𝒬 := parabolicCZBoxes (‖f ·‖ₑ) t
  set F : Finset 𝒬 → ParabolicPoint ι → E := fun s z => ∑ q ∈ s, parabolicCalderonZygmundBad f q z
  have hsum (z : ParabolicPoint ι) :
      (f - parabolicCalderonZygmundGood f t) z = ∑' q : 𝒬, parabolicCalderonZygmundBad f q z := by
    rw [Pi.sub_apply, parabolicCalderonZygmundGood, sub_sub_cancel]
  have hpt (z : ParabolicPoint ι) := subsingleton_support_parabolicCalderonZygmundBad f t z
  have hconv (z : ParabolicPoint ι) :
      HasSum (fun q : 𝒬 => parabolicCalderonZygmundBad f q z)
        (∑' q : 𝒬, parabolicCalderonZygmundBad f q z) :=
    (summable_of_hasFiniteSupport (hpt z).finite).hasSum
  simp only [HasSum, SummationFilter.unconditional_filter]
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_sub_of_ae_tendsto (f := F) (g := f - parabolicCalderonZygmundGood f t)
    (C := 1) hp (.of_forall fun s => Finset.aestronglyMeasurable_fun_sum s fun q _ =>
      (memLp_parabolicCalderonZygmundBad hf q.val).aestronglyMeasurable)
    (hf.sub hg)
    (.of_forall fun s => .of_forall fun z => by
      simpa [F, hsum z] using (hpt z).enorm_sum_sub_tsum_le s)
    (.of_forall fun z => by
      simpa [F, hsum z, HasSum, SummationFilter.unconditional_filter] using hconv z)).congr
    fun s => eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_finsetSum s fun q : 𝒬 =>
      (memLp_parabolicCalderonZygmundBad hf q.val).toLp _,
    ae_all_iff.2 fun q : 𝒬 => (memLp_parabolicCalderonZygmundBad hf q.val).coeFn_toLp,
    (hf.sub hg).coeFn_toLp] with z hz hq hfg
  simp only [Pi.sub_apply, F, hz, Finset.sum_apply, hq, hfg]

end ParabolicCZDecomposition

/-! ### Parabolic weak-type `(1, 1)` and strong-type `(p, p)` theorems -/

section ParabolicStrongType

variable {ι : Type*} [Fintype ι] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [CompleteSpace E] in
private theorem parabolic_mul_volume_lt_enorm_good_le
    (T : Lp E 2 (volume : Measure (ParabolicPoint ι)) →L[ℝ]
      Lp F 2 (volume : Measure (ParabolicPoint ι)))
    {f : ParabolicPoint ι → E} (hf : Integrable f) {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ∞) :
    t * volume {z | t / 2 < ‖T ((memLp_two_parabolicCalderonZygmundGood hf ht ht').toLp _) z‖ₑ} ≤
      4 * 2 ^ (Fintype.card ι + 2) * ‖T‖ₑ ^ 2 * ∫⁻ z, ‖f z‖ₑ := by
  set u := T ((memLp_two_parabolicCalderonZygmundGood hf ht ht').toLp _)
  set V := volume {z | t / 2 < ‖u z‖ₑ}
  have hs : t / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨ht, ENNReal.ofNat_ne_top⟩
  have hs' : t / 2 ≠ ∞ := ENNReal.div_ne_top ht' two_ne_zero
  have hcheb : (t / 2) ^ 2 * V ≤ eLpNorm u 2 volume ^ 2 := by
    have h := mul_meas_ge_le_pow_eLpNorm' (μ := volume) two_ne_zero ENNReal.ofNat_ne_top
      (f := u) (t / 2)
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
    have hV : V ≤ volume {z | t / 2 ≤ ‖u z‖ₑ} :=
      measure_mono (ofPred_subset_ofPred.2 fun _ hz => hz.le)
    exact (mul_le_mul_right hV _).trans h
  have hu : eLpNorm u 2 volume ^ 2 ≤
      ‖T‖ₑ ^ 2 * (2 ^ (Fintype.card ι + 2) * t * ∫⁻ z, ‖f z‖ₑ) := by
    rw [← MeasureTheory.Lp.eNorm_def]
    calc ‖u‖ₑ ^ 2 ≤ (‖T‖ₑ * ‖(memLp_two_parabolicCalderonZygmundGood hf ht ht').toLp _‖ₑ) ^ 2 :=
          pow_le_pow_left₀ zero_le (T.le_opENorm _) 2
      _ = ‖T‖ₑ ^ 2 * eLpNorm (parabolicCalderonZygmundGood f t) 2 volume ^ 2 := by
          rw [mul_pow, MeasureTheory.Lp.eNorm_toLp]
      _ ≤ _ := mul_le_mul_right (sq_eLpNorm_parabolicCalderonZygmundGood_le hf ht) _
  have ht2 : t = 2 * (t / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
  rw [← ENNReal.mul_le_mul_iff_right hs hs']
  calc t / 2 * (t * V) = 2 * ((t / 2) ^ 2 * V) := by
        nth_rewrite 2 [ht2]; ring
    _ ≤ 2 * (‖T‖ₑ ^ 2 * (2 ^ (Fintype.card ι + 2) * t * ∫⁻ z, ‖f z‖ₑ)) :=
        mul_le_mul_right (hcheb.trans hu) _
    _ = t / 2 * (4 * 2 ^ (Fintype.card ι + 2) * ‖T‖ₑ ^ 2 * ∫⁻ z, ‖f z‖ₑ) := by
        nth_rewrite 1 [ht2]; ring

private theorem parabolic_setLIntegral_compl_enorm_bad_le
    (T : Lp E 2 (volume : Measure (ParabolicPoint ι)) →L[ℝ]
      Lp F 2 (volume : Measure (ParabolicPoint ι)))
    {B : ℝ≥0∞} {c : ℝ}
    (hT : ∀ (b : Lp E 2 (volume : Measure (ParabolicPoint ι))) (y : ParabolicPoint ι) (r : ℝ),
      (∀ᵐ z, z ∉ closedBall y r → b z = 0) → ∫ z, b z = 0 →
        ∫⁻ z in (closedBall y (c * r))ᶜ, ‖T b z‖ₑ ≤ B * ∫⁻ z, ‖b z‖ₑ)
    (f : Lp E 2 (volume : Measure (ParabolicPoint ι))) (hf : Integrable f)
    {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ∞) :
    ∫⁻ z in (⋃ q ∈ parabolicCZBoxes (‖f ·‖ₑ) t,
        closedBall (parabolicDyadicCenter q.1 q.2) (c * ((2 : ℝ) ^ q.1 / 2)))ᶜ,
        ‖T (((Lp.memLp f).sub (memLp_two_parabolicCalderonZygmundGood hf ht ht')).toLp _) z‖ₑ ≤
      2 * B * ∫⁻ z, ‖f z‖ₑ := by
  set 𝒬 := parabolicCZBoxes (‖f ·‖ₑ) t
  set Ω := ⋃ q ∈ 𝒬, closedBall (parabolicDyadicCenter q.1 q.2) (c * ((2 : ℝ) ^ q.1 / 2))
  set b : 𝒬 → Lp E 2 (volume : Measure (ParabolicPoint ι)) := fun q =>
    (memLp_parabolicCalderonZygmundBad (Lp.memLp f) q.val).toLp _
  have hsum := Lp.ae_enorm_le_tsum_enorm_of_hasSum <| T.hasSum <|
    hasSum_toLp_parabolicCalderonZygmundBad ENNReal.ofNat_ne_top (Lp.memLp f)
      (memLp_two_parabolicCalderonZygmundGood hf ht ht')
  have hb (q : 𝒬) : ∫⁻ z in (closedBall (parabolicDyadicCenter q.val.1 q.val.2)
      (c * ((2 : ℝ) ^ q.val.1 / 2)))ᶜ, ‖T (b q) z‖ₑ ≤
        B * (2 * ∫⁻ z in parabolicDyadicBox q.val.1 q.val.2, ‖f z‖ₑ) := by
    have hcoe := (memLp_parabolicCalderonZygmundBad (Lp.memLp f) q.val).coeFn_toLp
    refine (hT (b q) _ _ ?_ ?_).trans (mul_le_mul_right ?_ _)
    · filter_upwards [hcoe] with z hz hzb
      rw [hz]
      exact parabolicCalderonZygmundBad_of_notMem fun hzc =>
        hzb (parabolicDyadicBox_subset_closedBall _ _ hzc)
    · rw [integral_congr_ae hcoe, integral_parabolicCalderonZygmundBad]
    · rw [lintegral_congr_ae (hcoe.mono fun z hz => congrArg eNorm hz)]
      exact lintegral_enorm_parabolicCalderonZygmundBad_le _ _
  calc ∫⁻ z in Ωᶜ,
        ‖T (((Lp.memLp f).sub (memLp_two_parabolicCalderonZygmundGood hf ht ht')).toLp _) z‖ₑ
      ≤ ∫⁻ z in Ωᶜ, ∑' q : 𝒬, ‖T (b q) z‖ₑ := lintegral_mono_ae (ae_restrict_of_ae hsum)
    _ = ∑' q : 𝒬, ∫⁻ z in Ωᶜ, ‖T (b q) z‖ₑ :=
        lintegral_tsum fun q => (Lp.aestronglyMeasurable _).eNorm.restrict
    _ ≤ ∑' q : 𝒬, B * (2 * ∫⁻ z in parabolicDyadicBox q.val.1 q.val.2, ‖f z‖ₑ) :=
        tsum_le_tsum fun q => (lintegral_mono_set
          (compl_subset_compl.2 (subset_biUnion_of_mem (u := fun q : ℤ × ((ι → ℤ) × ℤ) =>
            closedBall (parabolicDyadicCenter q.1 q.2)
              (c * ((2 : ℝ) ^ q.1 / 2))) q.property))).trans
          (hb q)
    _ = 2 * B * ∫⁻ z in ⋃ q ∈ 𝒬, parabolicDyadicBox q.1 q.2, ‖f z‖ₑ := by
        rw [lintegral_biUnion (to_countable _) (fun q _ => measurableSet_parabolicDyadicBox q.1 q.2)
          pairwiseDisjoint_parabolicCZBoxes, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun q => by ring
    _ ≤ 2 * B * ∫⁻ z, ‖f z‖ₑ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- **Parabolic weak-type `(1, 1)` estimate** under a cancellation condition on parabolic balls. -/
theorem parabolic_mul_volume_lt_enorm_le_of_cancellation
    (T : Lp E 2 (volume : Measure (ParabolicPoint ι)) →L[ℝ]
      Lp F 2 (volume : Measure (ParabolicPoint ι)))
    {B : ℝ≥0∞} {c : ℝ}
    (hT : ∀ (b : Lp E 2 (volume : Measure (ParabolicPoint ι))) (y : ParabolicPoint ι) (r : ℝ),
      (∀ᵐ z, z ∉ closedBall y r → b z = 0) → ∫ z, b z = 0 →
        ∫⁻ z in (closedBall y (c * r))ᶜ, ‖T b z‖ₑ ≤ B * ∫⁻ z, ‖b z‖ₑ)
    (f : Lp E 2 (volume : Measure (ParabolicPoint ι))) (t : ℝ≥0∞) :
    t * volume {z | t < ‖T f z‖ₑ} ≤
      (2 ^ (Fintype.card ι + 2) * (4 * ‖T‖ₑ ^ 2) +
        ENNReal.ofReal c ^ (Fintype.card ι + 2) + 4 * B) * ∫⁻ z, ‖f z‖ₑ := by
  rcases eq_or_ne T 0 with rfl | hT0
  · have h0 : volume {z | t < ‖((0 : Lp F 2 (volume : Measure (ParabolicPoint ι))) :
        ParabolicPoint ι → F) z‖ₑ} = 0 := by
      refine measure_mono_null ?_
        (ae_iff.mp (Lp.coeFn_zero F 2 (volume : Measure (ParabolicPoint ι))))
      intro z hz h
      simp only [mem_ofPred_eq] at hz
      rw [h, Pi.zero_apply, eNorm_zero] at hz
      exact not_lt_of_ge zero_le hz
    simp only [zero_apply]
    rw [h0, mul_zero]
    exact zero_le
  rcases eq_or_ne (∫⁻ z, ‖f z‖ₑ) ∞ with hI | hI
  · have hT0' : ‖T‖ₑ ≠ 0 := by simpa [eNorm_eq_nnNorm] using hT0
    rw [hI, ENNReal.mul_top (by simp [hT0'])]
    exact le_top
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne t ∞ with rfl | ht'
  · simp
  have hf : Integrable f := ⟨Lp.aestronglyMeasurable f, hasFiniteIntegral_iff_eNorm.2 hI.lt_top⟩
  have hg := memLp_two_parabolicCalderonZygmundGood hf ht ht'
  set g := hg.toLp _
  set b := ((Lp.memLp f).sub hg).toLp _
  set Ω := ⋃ q ∈ parabolicCZBoxes (‖f ·‖ₑ) t,
    closedBall (parabolicDyadicCenter q.1 q.2) (c * ((2 : ℝ) ^ q.1 / 2))
  have hΩ : MeasurableSet Ω :=
    .biUnion (to_countable _) fun q _ => isClosed_closedBall.measurableSet
  have hfgb : f = g + b := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add g b, hg.coeFn_toLp, ((Lp.memLp f).sub hg).coeFn_toLp]
      with z hz hgz hbz
    rw [hz, Pi.add_apply, hgz, hbz, Pi.sub_apply, add_sub_cancel]
  have hsub : {z | t < ‖T f z‖ₑ} ≤ᵐ[volume]
      {z | t / 2 < ‖T g z‖ₑ} ∪ Ω ∪ ({z | t / 2 < ‖T b z‖ₑ} ∩ Ωᶜ) := by
    filter_upwards [Lp.coeFn_add (T g) (T b)] with z hz hzt
    by_contra hnot
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, not_or, not_and,
      not_not, not_lt] at hnot hzt
    obtain ⟨⟨hgz, hzΩ⟩, hbz⟩ := hnot
    refine (hzt.trans_le ?_).false
    rw [hfgb, map_add, hz, Pi.add_apply, ← ENNReal.add_halves t]
    exact (eNorm_add_le _ _).trans (add_le_add hgz (not_lt.1 fun h => hzΩ (hbz h)))
  have hbad : t * volume ({z | t / 2 < ‖T b z‖ₑ} ∩ Ωᶜ) ≤ 4 * B * ∫⁻ z, ‖f z‖ₑ := by
    have ht2 : t = 2 * (t / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    rw [← Measure.restrict_apply' hΩ.compl]
    nth_rewrite 1 [ht2]
    rw [mul_assoc]
    calc 2 * (t / 2 * volume.restrict Ωᶜ {z | t / 2 < ‖T b z‖ₑ})
        ≤ 2 * ∫⁻ z in Ωᶜ, ‖T b z‖ₑ := mul_le_mul_right ((mul_le_mul_right
          (measure_mono (ofPred_subset_ofPred.2 fun _ hz => hz.le)) _).trans
            (mul_meas_ge_le_lintegral₀ (Lp.aestronglyMeasurable _).eNorm.restrict _)) _
      _ ≤ 2 * (2 * B * ∫⁻ z, ‖f z‖ₑ) := mul_le_mul_right
          (parabolic_setLIntegral_compl_enorm_bad_le T hT f hf ht ht') _
      _ = 4 * B * ∫⁻ z, ‖f z‖ₑ := by ring
  calc t * volume {z | t < ‖T f z‖ₑ}
      ≤ t * volume {z | t / 2 < ‖T g z‖ₑ} + t * volume Ω +
          t * volume ({z | t / 2 < ‖T b z‖ₑ} ∩ Ωᶜ) := by
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_right ((measure_mono_ae hsub).trans <| (measure_union_le _ _).trans <|
          add_le_add_left (measure_union_le _ _) _) _
    _ ≤ 4 * 2 ^ (Fintype.card ι + 2) * ‖T‖ₑ ^ 2 * (∫⁻ z, ‖f z‖ₑ) +
          ENNReal.ofReal c ^ (Fintype.card ι + 2) * (∫⁻ z, ‖f z‖ₑ) + 4 * B * ∫⁻ z, ‖f z‖ₑ :=
        add_le_add (add_le_add (parabolic_mul_volume_lt_enorm_good_le T hf ht ht')
          (mul_volume_biUnion_parabolicClosedBall_le c (fun z => ‖f z‖ₑ) t)) hbad
    _ = (2 ^ (Fintype.card ι + 2) * (4 * ‖T‖ₑ ^ 2) +
          ENNReal.ofReal c ^ (Fintype.card ι + 2) + 4 * B) * ∫⁻ z, ‖f z‖ₑ := by ring

/-- Parabolic Hörmander kernel condition implies the parabolic cancellation condition. -/
theorem parabolic_cancellation_of_hormander [CompleteSpace F]
    (T : Lp E 2 (volume : Measure (ParabolicPoint ι)) →L[ℝ]
      Lp F 2 (volume : Measure (ParabolicPoint ι)))
    {K : ParabolicPoint ι → ParabolicPoint ι → E →L[ℝ] F}
    (hK : StronglyMeasurable (Function.uncurry K))
    {B : ℝ≥0∞}
    (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K x y - K x y'‖ₑ ≤ B)
    (hrep : ∀ (b : Lp E 2 (volume : Measure (ParabolicPoint ι))) (y : ParabolicPoint ι) (r : ℝ),
      (∀ᵐ z, z ∉ closedBall y r → b z = 0) →
        ∀ᵐ z, z ∉ closedBall y r → T b z = ∫ w, K z w (b w))
    (b : Lp E 2 (volume : Measure (ParabolicPoint ι))) (y : ParabolicPoint ι) (r : ℝ)
    (hsupp : ∀ᵐ z, z ∉ closedBall y r → b z = 0) (hmean : ∫ z, b z = 0) :
    ∫⁻ z in (closedBall y (2 * r))ᶜ, ‖T b z‖ₑ ≤ B * ∫⁻ z, ‖b z‖ₑ := by
  have : IsFiniteMeasure (volume.restrict (closedBall y r)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hb : Integrable b := IntegrableOn.integrable_of_ae_notMem_eq_zero
    (((Lp.memLp b).restrict _).integrable one_le_two) hsupp
  exact setLIntegral_compl_closedBall_enorm_le_of_hormander hK hB hb hsupp hmean
    (hrep b y r hsupp)

/-- **Parabolic strong-type `(p, p)` estimate** for `1 < p < 2`. -/
theorem parabolic_eLpNorm_le_of_cancellation
    (T : Lp E 2 (volume : Measure (ParabolicPoint ι)) →L[ℝ]
      Lp F 2 (volume : Measure (ParabolicPoint ι)))
    {B : ℝ≥0∞} {c : ℝ} {p : ℝ≥0∞}
    (hT : ∀ (b : Lp E 2 (volume : Measure (ParabolicPoint ι))) (y : ParabolicPoint ι) (r : ℝ),
      (∀ᵐ z, z ∉ closedBall y r → b z = 0) → ∫ z, b z = 0 →
        ∫⁻ z in (closedBall y (c * r))ᶜ, ‖T b z‖ₑ ≤ B * ∫⁻ z, ‖b z‖ₑ)
    (hp : 1 < p) (hp₂ : p < 2) (f : Lp E 2 (volume : Measure (ParabolicPoint ι))) :
    eLpNorm (T f) p volume ≤
      (ENNReal.ofReal (p.toReal / (p.toReal - 1)) *
          (2 * (2 ^ (Fintype.card ι + 2) * (4 * ‖T‖ₑ ^ 2) +
            ENNReal.ofReal c ^ (Fintype.card ι + 2) + 4 * B)) +
        ENNReal.ofReal (p.toReal / (2 - p.toReal)) * (4 * ‖T‖ₑ ^ 2)) ^ (1 / p.toReal) *
        eLpNorm f p volume := by
  have h := ContinuousLinearMap.eLpNorm_le_of_rpow_mul_meas_lt_le T zero_lt_one hp hp₂
    ENNReal.ofNat_ne_top
    (fun g s => by simpa using parabolic_mul_volume_lt_enorm_le_of_cancellation T hT g s) f
  convert h using 6 <;> norm_num

/-- **Uniform parabolic Calderón–Zygmund theorem** on `Lᵖ` for `1 < p < ∞`: if `T` on `L²`
satisfies `‖T‖ ≤ M` and both `T` and `T†` satisfy the parabolic cancellation condition with
constants `B, B' < ∞` (e.g., from parabolic Hörmander kernels), then `‖T f‖_p ≤ C ‖f‖_p` with
a constant `C` depending ONLY on `ι`, `p`, `c`, `M`, `B`, `B'` (uniform across families of
operators). -/
theorem exists_parabolic_eLpNorm_le_of_cancellation
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (c : ℝ) {M B B' p : ℝ≥0∞}
    (hM : M ≠ ∞) (hB : B ≠ ∞) (hB' : B' ≠ ∞) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0,
      ∀ T : Lp H 2 (volume : Measure (ParabolicPoint ι)) →L[ℝ]
          Lp K 2 (volume : Measure (ParabolicPoint ι)),
        ‖T‖ₑ ≤ M →
        (∀ (b : Lp H 2 (volume : Measure (ParabolicPoint ι))) (y : ParabolicPoint ι) (r : ℝ),
          (∀ᵐ z, z ∉ closedBall y r → b z = 0) → ∫ z, b z = 0 →
            ∫⁻ z in (closedBall y (c * r))ᶜ, ‖T b z‖ₑ ≤ B * ∫⁻ z, ‖b z‖ₑ) →
        (∀ (b : Lp K 2 (volume : Measure (ParabolicPoint ι))) (y : ParabolicPoint ι) (r : ℝ),
          (∀ᵐ z, z ∉ closedBall y r → b z = 0) → ∫ z, b z = 0 →
            ∫⁻ z in (closedBall y (c * r))ᶜ, ‖ContinuousLinearMap.adjoint T b z‖ₑ ≤
              B' * ∫⁻ z, ‖b z‖ₑ) →
        ∀ f : Lp H 2 (volume : Measure (ParabolicPoint ι)),
          eLpNorm (T f) p volume ≤ C * eLpNorm f p volume := by
  suffices ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ T : Lp H 2 (volume : Measure (ParabolicPoint ι)) →L[ℝ]
          Lp K 2 (volume : Measure (ParabolicPoint ι)),
        ‖T‖ₑ ≤ M →
        (∀ (b : Lp H 2 (volume : Measure (ParabolicPoint ι))) (y : ParabolicPoint ι) (r : ℝ),
          (∀ᵐ z, z ∉ closedBall y r → b z = 0) → ∫ z, b z = 0 →
            ∫⁻ z in (closedBall y (c * r))ᶜ, ‖T b z‖ₑ ≤ B * ∫⁻ z, ‖b z‖ₑ) →
        (∀ (b : Lp K 2 (volume : Measure (ParabolicPoint ι))) (y : ParabolicPoint ι) (r : ℝ),
          (∀ᵐ z, z ∉ closedBall y r → b z = 0) → ∫ z, b z = 0 →
            ∫⁻ z in (closedBall y (c * r))ᶜ, ‖ContinuousLinearMap.adjoint T b z‖ₑ ≤
              B' * ∫⁻ z, ‖b z‖ₑ) →
        ∀ f : Lp H 2 (volume : Measure (ParabolicPoint ι)),
          eLpNorm (T f) p volume ≤ C * eLpNorm f p volume by
    obtain ⟨C, hC_ne, hC⟩ := this
    exact ⟨C.toNNReal, by simpa [ENNReal.coe_toNNReal hC_ne] using hC⟩
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · refine ⟨(ENNReal.ofReal (p.toReal / (p.toReal - 1)) *
        (2 * (2 ^ (Fintype.card ι + 2) * (4 * M ^ 2) +
          ENNReal.ofReal c ^ (Fintype.card ι + 2) + 4 * B)) +
      ENNReal.ofReal (p.toReal / (2 - p.toReal)) * (4 * M ^ 2)) ^ (1 / p.toReal),
      by finiteness, fun T hTM hT _ f => ?_⟩
    exact (parabolic_eLpNorm_le_of_cancellation T hT hp hp2 f).trans (by gcongr)
  · refine ⟨M, hM, fun T hTM _ _ f => ?_⟩
    rw [← MeasureTheory.Lp.eNorm_def, ← MeasureTheory.Lp.eNorm_def]
    exact (T.le_opENorm f).trans (by gcongr)
  · set P := p.toReal
    have hP : 2 < P := by simpa using (ENNReal.toReal_lt_toReal (by norm_num) hp_top).2 hp2
    set P' := P / (P - 1)
    have hP'1 : 1 < P' := by rw [lt_div_iff₀ (by linarith)]; linarith
    have hP'2 : P' < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have : p.HolderConjugate (ENNReal.ofReal P') := by
      refine ENNReal.HolderConjugate.of_toReal ?_
      rw [ENNReal.toReal_ofReal (by positivity)]
      exact Real.HolderConjugate.conjExponent (by linarith)
    set C₀ : ℝ≥0∞ :=
      (ENNReal.ofReal (P' / (P' - 1)) *
          (2 * (2 ^ (Fintype.card ι + 2) * (4 * M ^ 2) +
            ENNReal.ofReal c ^ (Fintype.card ι + 2) + 4 * B')) +
        ENNReal.ofReal (P' / (2 - P')) * (4 * M ^ 2)) ^ (1 / P')
    refine ⟨C₀, by finiteness, fun T hTM _ hT' f => ?_⟩
    refine ContinuousLinearMap.eLpNorm_le_of_eLpNorm_adjoint_le T (p := p) (p' := ENNReal.ofReal P')
      (q := p) (q' := ENNReal.ofReal P') (fun g => ?_) f
    have hadj : ‖ContinuousLinearMap.adjoint T‖ₑ ≤ M := by
      rwa [LinearIsometryEquiv.eNorm_map]
    have h1 := parabolic_eLpNorm_le_of_cancellation (ContinuousLinearMap.adjoint T) hT'
      (ENNReal.one_lt_ofReal.2 hP'1)
      ((ENNReal.ofReal_lt_ofReal_iff two_pos).2 hP'2 |>.trans_eq (ENNReal.ofReal_ofNat 2)) g
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1.trans (by dsimp only [C₀]; gcongr)

/-- **Uniform parabolic Calderón–Zygmund theorem from Hörmander kernels** on `Lᵖ` (`1 < p < ∞`),
giving both the `L² ∩ Lᵖ` estimate and the bounded `strongTypeExtension` on all of `Lᵖ`. -/
theorem exists_parabolic_strongTypeExtension_of_hormander
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {M B B' p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hM : M ≠ ∞) (hB : B ≠ ∞) (hB' : B' ≠ ∞) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0,
      ∀ (T : Lp H 2 (volume : Measure (ParabolicPoint ι)) →L[ℝ]
            Lp K 2 (volume : Measure (ParabolicPoint ι)))
        (ker : ParabolicPoint ι → ParabolicPoint ι → H →L[ℝ] K)
        (ker' : ParabolicPoint ι → ParabolicPoint ι → K →L[ℝ] H),
        ‖T‖ₑ ≤ M →
        StronglyMeasurable (Function.uncurry ker) →
        (∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖ker x y - ker x y'‖ₑ ≤ B) →
        (∀ (b : Lp H 2 (volume : Measure (ParabolicPoint ι))) (y : ParabolicPoint ι) (r : ℝ),
          (∀ᵐ z, z ∉ closedBall y r → b z = 0) →
            ∀ᵐ z, z ∉ closedBall y r → T b z = ∫ w, ker z w (b w)) →
        StronglyMeasurable (Function.uncurry ker') →
        (∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖ker' x y - ker' x y'‖ₑ ≤ B') →
        (∀ (b : Lp K 2 (volume : Measure (ParabolicPoint ι))) (y : ParabolicPoint ι) (r : ℝ),
          (∀ᵐ z, z ∉ closedBall y r → b z = 0) →
            ∀ᵐ z, z ∉ closedBall y r →
              ContinuousLinearMap.adjoint T b z = ∫ w, ker' z w (b w)) →
        ∃ S : Lp H p (volume : Measure (ParabolicPoint ι)) →L[ℝ]
            Lp K p (volume : Measure (ParabolicPoint ι)),
          ‖S‖ ≤ C ∧
          ∀ (f : Lp H 2 (volume : Measure (ParabolicPoint ι))) (hf : MemLp f p volume),
            (S (hf.toLp f) : ParabolicPoint ι → K) =ᵐ[volume] T f := by
  obtain ⟨C, hC⟩ := exists_parabolic_eLpNorm_le_of_cancellation (ι := ι) (H := H) (K := K)
    2 hM hB hB' hp hp_top
  refine ⟨C, fun T ker ker' hTM hker hBker hrep hker' hBker' hrep' => ?_⟩
  have hTp : ∀ f : Lp H 2 (volume : Measure (ParabolicPoint ι)), MemLp f p volume →
      eLpNorm (T f) p volume ≤ C * eLpNorm f p volume := fun f _ =>
    hC T hTM
      (parabolic_cancellation_of_hormander T hker hBker hrep)
      (parabolic_cancellation_of_hormander (ContinuousLinearMap.adjoint T) hker' hBker' hrep') f
  exact ⟨LinearMap.strongTypeExtension T.toLinearMap C hTp,
    LinearMap.norm_strongTypeExtension_le T.toLinearMap C hTp,
    fun f hf => LinearMap.strongTypeExtension_apply_of_memLp T.toLinearMap C hTp hp_top f hf⟩

end ParabolicStrongType

end TauCeti.PDE
