module

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovGrid

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Sequences

/-!
# Fréchet–Kolmogorov Compactness and Pointwise Limsup Extraction

Extracts a strongly $L^1_{\mathrm{loc}}$-convergent subsequence via coarse-grid cell-averaging
and Cantor diagonalization, and constructs the Borel-measurable pointwise limit `seqLimsup` for
geometrically $L^1_{\mathrm{loc}}$-Cauchy sequences.

## Main declarations

- `measurableSet_gridCell`, `volume_gridCell_toReal`, `volume_gridCell_lt_top`,
  `gridIndex_mem_gridBox_of_closedBall`: measurability, Lebesgue volume, and ball-containment
  properties of Euclidean lattice cells.
- `exists_diag_subseq_l1_cauchy`: Fréchet–Kolmogorov coarse-grid cell-averaging and Cantor
  diagonal extraction for uniformly bounded families with uniform $L^1$ space-time moduli.
- `seqLimsup`, `seqLimsup_of_neg`, `seqLimsup_l1_limit`: Borel-measurable pointwise `limsup`
  extraction and quantitative $L^1$ convergence for geometrically $L^1_{\mathrm{loc}}$-Cauchy
  sequences.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

section GridCellCoarseAverage

variable {d : ℕ}

/-- Every Euclidean lattice cell `gridCell δ j` is Borel measurable. -/
lemma measurableSet_gridCell (δ : ℝ) (j : Fin d → ℤ) :
    MeasurableSet (gridCell δ j) := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hpre : gridCell δ j = e.symm ⁻¹' gridCellPi δ j := by
    ext x
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by simpa [e] using hy,
      fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩
  rw [hpre]
  exact (measurableSet_gridCellPi δ j).preimage e.symm.measurable

private lemma volume_gridCell_eq (δ : ℝ) (j : Fin d → ℤ) :
    volume (gridCell δ j) = volume (gridCellPi δ j) := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  rw [← hmp.measure_preimage (measurableSet_gridCell δ j).nullMeasurableSet]
  congr 1
  exact e.injective.preimage_image (gridCellPi δ j)

/-- The Lebesgue measure of a lattice cell `gridCell δ j` with $\delta > 0$ equals $\delta^d$. -/
lemma volume_gridCell_toReal {δ : ℝ} (hδ : 0 < δ) (j : Fin d → ℤ) :
    (volume (gridCell δ j)).toReal = δ ^ d := by
  rw [volume_gridCell_eq, volume_gridCellPi_toReal hδ]

/-- Every Euclidean lattice cell `gridCell δ j` has finite Lebesgue measure. -/
lemma volume_gridCell_lt_top (δ : ℝ) (j : Fin d → ℤ) :
    volume (gridCell δ j) < (∞ : ℝ≥0∞) := by
  rw [volume_gridCell_eq]
  exact volume_gridCellPi_lt_top δ j

/-- Any point in $\overline{B}(0, R)$ has $\delta$-grid index in `gridBox (⌈R / δ⌉₊ + 1)` for
$\delta > 0$. -/
lemma gridIndex_mem_gridBox_of_closedBall {R δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 R) :
    gridIndex δ x ∈ gridBox (⌈R / δ⌉₊ + 1) := by
  refine mem_gridBox_abs.mpr fun i ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hxi : |x i| ≤ R :=
    (show |x i| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans hx
  have hdiv : |x i / δ| ≤ R / δ := by
    rw [abs_div, abs_of_pos hδ]; exact div_le_div_of_nonneg_right hxi hδ.le
  have hceil : R / δ ≤ (⌈R / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hfl1 : (gridIndex δ x i : ℝ) ≤ x i / δ := Int.floor_le _
  have hfl2 : x i / δ - 1 < (gridIndex δ x i : ℝ) := by
    have hlt := Int.lt_floor_add_one (x i / δ)
    change x i / δ < (gridIndex δ x i : ℝ) + 1 at hlt
    linarith
  have habs : (|(gridIndex δ x i : ℝ)|) ≤ ((⌈R / δ⌉₊ + 1 : ℕ) : ℝ) := by
    rw [abs_le]
    push_cast
    exact ⟨by linarith [(abs_le.mp hdiv).1], by linarith [(abs_le.mp hdiv).2]⟩
  have habs' : ((|gridIndex δ x i| : ℤ) : ℝ) ≤ ((⌈R / δ⌉₊ + 1 : ℕ) : ℝ) := by
    simpa [Int.cast_abs] using habs
  exact_mod_cast habs'

/-- Cell average of a function on the lattice cell `gridCell δ j`. -/
private noncomputable def coarseAvg (δ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (j : Fin d → ℤ) : ℝ :=
  (δ ^ d)⁻¹ * ∫ x in gridCell δ j, f x

private lemma abs_coarseAvg_le {δ B : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ B)
    (j : Fin d → ℤ) :
    |coarseAvg δ f j| ≤ B := by
  have hint_abs : IntegrableOn (fun x ↦ |f x|) (gridCell δ j) volume :=
    Integrable.mono' (integrableOn_const (C := B) (volume_gridCell_lt_top δ j).ne)
      (continuous_abs.measurable.comp hf_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hf_bdd x)
  have h1 : |∫ x in gridCell δ j, f x| ≤ ∫ x in gridCell δ j, |f x| :=
    abs_integral_le_integral_abs
  have h2 : ∫ x in gridCell δ j, |f x| ≤ ∫ _ in gridCell δ j, B :=
    setIntegral_mono hint_abs (integrableOn_const (volume_gridCell_lt_top δ j).ne) hf_bdd
  have h3 : ∫ _ in gridCell δ j, B = δ ^ d * B := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_gridCell_toReal hδ]
  have hd_pos : 0 < δ ^ d := pow_pos hδ d
  rw [coarseAvg, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
  calc
    (δ ^ d)⁻¹ * |∫ x in gridCell δ j, f x|
        ≤ (δ ^ d)⁻¹ * (δ ^ d * B) :=
      mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq h3)) (inv_nonneg.mpr hd_pos.le)
    _ = B := by field_simp [hd_pos.ne']

/-- Coarse-grid cell-averaging $L^1$ approximation bound on any closed ball. -/
private lemma coarseAvg_l1_error {δ B C₁ R : ℝ} (hδ : 0 < δ) (hC₁ : 0 ≤ C₁)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ B)
    (hf_int : Integrable f volume)
    (hf_shift : ∀ y : EuclideanSpace ℝ (Fin d), ∫ x, |f (x + y) - f x| ≤ C₁ * ∑ i : Fin d, |y i|) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        |f x - coarseAvg δ f (gridIndex δ x)| ≤
      2 ^ d * C₁ * (d : ℝ) * δ := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  let Qpi : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (-δ) δ
  let Q : Set (EuclideanSpace ℝ (Fin d)) := e '' Qpi
  have hQ_meas : MeasurableSet Q := by
    have hpre : Q = e.symm ⁻¹' Qpi := by
      ext z
      exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by simpa [e] using hy,
        fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
    rw [hpre]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage e.symm.measurable
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hQ_vol_eq : volume Q = volume Qpi := by
    rw [← hmp.measure_preimage hQ_meas.nullMeasurableSet, e.injective.preimage_image Qpi]
  have hQ_eq_prod : volume Q = ∏ _ : Fin d, ENNReal.ofReal (2 * δ) := by
    rw [hQ_vol_eq]
    change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) Qpi = _
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun _ _ ↦ ?_
    rw [Real.volume_Icc, show δ - -δ = 2 * δ by ring]
  have hQ_lt : volume Q < (∞ : ℝ≥0∞) := by
    rw [hQ_eq_prod]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have hQ_vol : (volume Q).toReal = (2 * δ) ^ d := by
    rw [hQ_eq_prod, ENNReal.toReal_prod]
    simp only [ENNReal.toReal_ofReal (show 0 ≤ 2 * δ by linarith), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      |f x - coarseAvg δ f (gridIndex δ x)| ≤ (δ ^ d)⁻¹ * ∫ z in Q, |f (x + z) - f x| := by
    intro x
    let j := gridIndex δ x
    have hx_mem : x ∈ gridCell δ j := (mem_gridCell_iff hδ j x).mpr rfl
    have hvol : (volume (gridCell δ j)).toReal = δ ^ d := volume_gridCell_toReal hδ j
    have hint_f : IntegrableOn f (gridCell δ j) volume :=
      Integrable.mono' (integrableOn_const (C := B) (volume_gridCell_lt_top δ j).ne)
        hf_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hf_bdd y)
    have hsub_eq : f x - coarseAvg δ f j = (δ ^ d)⁻¹ * ∫ y in gridCell δ j, (f x - f y) := by
      rw [integral_sub (integrableOn_const (volume_gridCell_lt_top δ j).ne) hint_f,
        setIntegral_const, smul_eq_mul, Measure.real, hvol, coarseAvg, mul_sub]
      have hd_ne : δ ^ d ≠ 0 := (pow_pos hδ d).ne'
      field_simp [hd_ne]
    rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hδ d))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hδ.le d))
    have h1 : |∫ y in gridCell δ j, (f x - f y)| ≤ ∫ y in gridCell δ j, |f y - f x| := by
      simpa only [abs_sub_comm (f x)] using
        (abs_integral_le_integral_abs (f := fun y ↦ f x - f y)
          (μ := volume.restrict (gridCell δ j)))
    have h2 : ∫ y in gridCell δ j, |f y - f x| =
        ∫ z, (gridCell δ j).indicator (fun y ↦ |f y - f x|) (x + z) := by
      rw [← integral_indicator (measurableSet_gridCell δ j),
        ← integral_add_left_eq_self
          (fun y ↦ (gridCell δ j).indicator (fun w ↦ |f w - f x|) y) x]
    have h3 : ∫ z, (gridCell δ j).indicator (fun y ↦ |f y - f x|) (x + z) ≤
        ∫ z in Q, |f (x + z) - f x| := by
      rw [← integral_indicator hQ_meas]
      have hint_L : Integrable (fun z ↦ (gridCell δ j).indicator (fun y ↦ |f y - f x|) (x + z))
          volume := by
        have hbase_on : IntegrableOn (fun y ↦ |f y - f x|) (gridCell δ j) volume :=
          Integrable.mono' (integrableOn_const (C := 2 * B) (volume_gridCell_lt_top δ j).ne)
            (continuous_abs.measurable.comp (hf_meas.sub measurable_const)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              exact (abs_sub _ _).trans (by linarith [hf_bdd y, hf_bdd x]))
        have hbase : Integrable (fun y ↦ (gridCell δ j).indicator (fun w ↦ |f w - f x|) y)
            volume := (integrable_indicator_iff (measurableSet_gridCell δ j)).mpr hbase_on
        exact hbase.comp_add_left x
      have hint_R : Integrable (Q.indicator fun z ↦ |f (x + z) - f x|) volume := by
        have hR_on : IntegrableOn (fun z ↦ |f (x + z) - f x|) Q volume :=
          Integrable.mono' (integrableOn_const (C := 2 * B) hQ_lt.ne)
            (continuous_abs.measurable.comp
              ((hf_meas.comp (measurable_const.add measurable_id)).sub
                measurable_const)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun z ↦ by
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              exact (abs_sub _ _).trans (by linarith [hf_bdd (x + z), hf_bdd x]))
        exact (integrable_indicator_iff hQ_meas).mpr hR_on
      refine integral_mono hint_L hint_R fun z ↦ ?_
      by_cases hxz : x + z ∈ gridCell δ j
      · have hzQ : z ∈ Q := by
          rcases hx_mem with ⟨ux, hux, hux_eq⟩
          rcases hxz with ⟨uy, huy, huy_eq⟩
          refine ⟨WithLp.ofLp z, fun i _ ↦ ?_, rfl⟩
          have hxi : x i = ux i := by rw [← hux_eq]
          have hxyi : x i + z i = uy i := by
            have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) huy_eq
            simpa [PiLp.add_apply] using this.symm
          have h1 := hux i trivial
          have h2 := huy i trivial
          exact ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
        rw [Set.indicator_of_mem hxz, Set.indicator_of_mem hzQ]
      · rw [Set.indicator_of_notMem hxz]
        exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) z
    exact h1.trans (h2.le.trans h3)
  have hS_lt : volume S < (∞ : ℝ≥0∞) := ProperSpace.isCompact_closedBall (0 : _) R |>.measure_lt_top
  have hprod_int : Integrable (Function.uncurry fun x z : EuclideanSpace ℝ (Fin d) ↦
      |f (x + z) - f x|) ((volume.restrict S).prod (volume.restrict Q)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hSQ_lt : volume (S ×ˢ Q) < (∞ : ℝ≥0∞) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top hS_lt hQ_lt
    have hmeas : Measurable (Function.uncurry fun x z : EuclideanSpace ℝ (Fin d) ↦
        |f (x + z) - f x|) :=
      continuous_abs.measurable.comp
        ((hf_meas.comp (measurable_fst.add measurable_snd)).sub (hf_meas.comp measurable_fst))
    refine Integrable.mono' (integrableOn_const (C := 2 * B) hSQ_lt.ne) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (by linarith [hf_bdd (p.1 + p.2), hf_bdd p.1])
  have hint_lhs : IntegrableOn (fun x ↦ |f x - coarseAvg δ f (gridIndex δ x)|) S volume := by
    have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ coarseAvg δ f (gridIndex δ x)) :=
      (measurable_of_countable (f := coarseAvg δ f)).comp (measurable_gridIndex δ)
    refine Integrable.mono' (integrableOn_const (C := 2 * B) hS_lt.ne)
      (continuous_abs.measurable.comp (hf_meas.sub hm1)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hca := abs_coarseAvg_le hδ hf_meas hf_bdd (gridIndex δ x)
    exact (abs_sub _ _).trans (by linarith [hf_bdd x, hca])
  have hint_rhs : IntegrableOn (fun x ↦ (δ ^ d)⁻¹ * ∫ z in Q, |f (x + z) - f x|) S volume :=
    hprod_int.integral_prod_left.const_mul (δ ^ d)⁻¹
  have hswap : ∫ x in S, ∫ z in Q, |f (x + z) - f x| = ∫ z in Q, ∫ x in S, |f (x + z) - f x| :=
    integral_integral_swap hprod_int
  have hinner : ∀ z ∈ Q, ∫ x in S, |f (x + z) - f x| ≤ C₁ * ((d : ℝ) * δ) := fun z hz ↦ by
    have hint_z : Integrable (fun x ↦ |f (x + z) - f x|) volume :=
      ((hf_int.comp_add_right z).sub hf_int).abs
    have h1 : ∫ x in S, |f (x + z) - f x| ≤ ∫ x, |f (x + z) - f x| :=
      setIntegral_le_integral hint_z (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    have h2 : ∑ i : Fin d, |z i| ≤ (d : ℝ) * δ := by
      rcases hz with ⟨u, hu, rfl⟩
      calc
        ∑ i : Fin d, |(e u) i| ≤ ∑ _i : Fin d, δ :=
          Finset.sum_le_sum fun i _ ↦ by
            change |u i| ≤ δ
            exact abs_le.mpr (hu i trivial)
        _ = (d : ℝ) * δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact h1.trans ((hf_shift z).trans (mul_le_mul_of_nonneg_left h2 hC₁))
  calc
    ∫ x in S, |f x - coarseAvg δ f (gridIndex δ x)|
        ≤ ∫ x in S, (δ ^ d)⁻¹ * ∫ z in Q, |f (x + z) - f x| :=
      setIntegral_mono hint_lhs hint_rhs hpt
    _ = (δ ^ d)⁻¹ * ∫ x in S, ∫ z in Q, |f (x + z) - f x| := integral_const_mul _ _
    _ = (δ ^ d)⁻¹ * ∫ z in Q, ∫ x in S, |f (x + z) - f x| := by rw [hswap]
    _ ≤ (δ ^ d)⁻¹ * ∫ _ in Q, C₁ * ((d : ℝ) * δ) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hδ.le d))
      exact setIntegral_mono_on hprod_int.integral_prod_right
        (integrableOn_const hQ_lt.ne) hQ_meas hinner
    _ = (δ ^ d)⁻¹ * ((2 * δ) ^ d * (C₁ * ((d : ℝ) * δ))) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hQ_vol]
    _ = 2 ^ d * C₁ * (d : ℝ) * δ := by
      rw [mul_pow]
      have hd_ne : δ ^ d ≠ 0 := (pow_pos hδ d).ne'
      field_simp [hd_ne]

end GridCellCoarseAverage

section CompactnessAndLimsup

variable {d : ℕ}

/-- Stage compactness extraction: any sequence of uniformly bounded functions with uniform $L^1$
spatial-translation and time-continuity moduli admits a subsequence that is uniformly
$\varepsilon$-Cauchy in $L^1(\overline{B}(0, K_R))$ for all $t \in [0, K_T]$. -/
private lemma exists_subseq_l1_cauchy_on {B C₁ C₂ K_R K_T ε : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hε : 0 < ε)
    {hseq : ℕ → ℝ} (hh_pos : ∀ n, 0 < hseq n)
    (hh_lim : Filter.Tendsto hseq Filter.atTop (nhds 0))
    {useq : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : ∀ n t, Measurable (useq n t))
    (hu_bdd : ∀ n t x, |useq n t x| ≤ B)
    (hu_int : ∀ n t, Integrable (useq n t) volume)
    (hu_shift : ∀ n t y, ∫ x, |useq n t (x + y) - useq n t x| ≤ C₁ * ∑ i : Fin d, |y i|)
    (hu_time : ∀ n t s, 0 ≤ t → 0 ≤ s →
      ∫ x, |useq n t x - useq n s x| ≤ C₂ * (|t - s| + hseq n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ p q : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) K_T,
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K_R,
          |useq (φ p) t x - useq (φ q) t x| ≤ ε := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 K_R
  have hS_lt : volume S < (∞ : ℝ≥0∞) :=
    (ProperSpace.isCompact_closedBall (0 : _) K_R).measure_lt_top
  let V : ℝ := (volume S).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  let δ : ℝ := ε / (8 * (2 : ℝ) ^ d * (C₁ + 1) * ((d : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  let Δt : ℝ := ε / (8 * (C₂ + 1))
  have hΔt : 0 < Δt := by positivity
  let N_x : ℕ := ⌈K_R / δ⌉₊ + 1
  let N_t : ℕ := ⌈K_T / Δt⌉₊ + 1
  let I := Fin (N_t + 1) × {j : Fin d → ℤ // j ∈ gridBox (d := d) N_x}
  let a : ℕ → (I → ℝ) := fun n idx ↦ coarseAvg δ (useq n ((idx.1 : ℕ) * Δt)) idx.2.val
  let Kbox : Set (I → ℝ) := Set.univ.pi fun _ : I ↦ Set.Icc (-B) B
  have hKbox_cpct : IsCompact Kbox := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have ha_mem : ∀ n, a n ∈ Kbox := fun n idx _ ↦
    abs_le.mp (abs_coarseAvg_le hδ (hu_meas n _) (hu_bdd n _) idx.2.val)
  obtain ⟨Lpt, _, ψ, hψ_mono, hψ_lim⟩ := hKbox_cpct.tendsto_subseq ha_mem
  let η : ℝ := ε / (8 * (V + 1))
  have hη : 0 < η := by positivity
  have hcoord_ev : ∀ idx : I, ∀ᶠ n in Filter.atTop, |a (ψ n) idx - Lpt idx| < η := fun idx ↦ by
    have h1 := (continuous_apply idx).continuousAt.tendsto.comp hψ_lim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h1 η hη
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
  have hall_ev : ∀ᶠ n in Filter.atTop, ∀ idx : I, |a (ψ n) idx - Lpt idx| < η :=
    Filter.eventually_all.mpr hcoord_ev
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hall_ev
  have hh_ψ : Filter.Tendsto (fun n ↦ hseq (ψ n)) Filter.atTop (nhds 0) :=
    hh_lim.comp hψ_mono.tendsto_atTop
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hh_ψ (ε / (8 * (C₂ + 1))) (by positivity)
  let N₀ := max N₁ N₂
  refine ⟨fun n ↦ ψ (n + N₀), hψ_mono.comp (strictMono_id.add_const N₀), fun p q t ht ↦ ?_⟩
  let r_nat : ℕ := ⌊t / Δt⌋₊
  have hr_le : r_nat ≤ N_t := by
    have h1 : (r_nat : ℝ) ≤ t / Δt := Nat.floor_le (div_nonneg ht.1 hΔt.le)
    have h2 : t / Δt ≤ K_T / Δt := div_le_div_of_nonneg_right ht.2 hΔt.le
    have h3 : K_T / Δt ≤ (N_t : ℝ) := by
      dsimp only [N_t]; push_cast; linarith [Nat.le_ceil (K_T / Δt)]
    exact_mod_cast (h1.trans (h2.trans h3))
  let r : Fin (N_t + 1) := ⟨r_nat, Nat.lt_succ_of_le hr_le⟩
  let t_r : ℝ := (r_nat : ℝ) * Δt
  have htr_nn : 0 ≤ t_r := by positivity
  have htr_dist : |t - t_r| ≤ Δt := by
    have h1 : (r_nat : ℝ) * Δt ≤ t := (le_div_iff₀ hΔt).mp (Nat.floor_le (div_nonneg ht.1 hΔt.le))
    have h2 : t < ((r_nat : ℝ) + 1) * Δt := (div_lt_iff₀ hΔt).mp (Nat.lt_floor_add_one (t / Δt))
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  let fp := useq (ψ (p + N₀))
  let fq := useq (ψ (q + N₀))
  have hint_S : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → (∀ x, |g x| ≤ B) →
      IntegrableOn g S volume := fun g hgm hgb ↦
    Integrable.mono' (integrableOn_const (C := B) hS_lt.ne) hgm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hgb x)
  have havg_meas : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable fun x ↦ coarseAvg δ g (gridIndex δ x) := fun g ↦
    (measurable_of_countable (f := coarseAvg δ g)).comp (measurable_gridIndex δ)
  have hint_fp_t : IntegrableOn (fp t) S volume := hint_S (fp t) (hu_meas _ _) (hu_bdd _ _)
  have hint_fq_t : IntegrableOn (fq t) S volume := hint_S (fq t) (hu_meas _ _) (hu_bdd _ _)
  have hint_fp_r : IntegrableOn (fp t_r) S volume := hint_S (fp t_r) (hu_meas _ _) (hu_bdd _ _)
  have hint_fq_r : IntegrableOn (fq t_r) S volume := hint_S (fq t_r) (hu_meas _ _) (hu_bdd _ _)
  have hint_Pp : IntegrableOn (fun x ↦ coarseAvg δ (fp t_r) (gridIndex δ x)) S volume :=
    hint_S _ (havg_meas _) fun x ↦ abs_coarseAvg_le hδ (hu_meas _ _) (hu_bdd _ _) _
  have hint_Pq : IntegrableOn (fun x ↦ coarseAvg δ (fq t_r) (gridIndex δ x)) S volume :=
    hint_S _ (havg_meas _) fun x ↦ abs_coarseAvg_le hδ (hu_meas _ _) (hu_bdd _ _) _
  have htri : ∫ x in S, |fp t x - fq t x| ≤
      (∫ x in S, |fp t x - fp t_r x|) +
      (∫ x in S, |fp t_r x - coarseAvg δ (fp t_r) (gridIndex δ x)|)
      + (∫ x in S, |coarseAvg δ (fp t_r) (gridIndex δ x) - coarseAvg δ (fq t_r) (gridIndex δ x)|)
      + (∫ x in S, |fq t_r x - coarseAvg δ (fq t_r) (gridIndex δ x)|)
      + (∫ x in S, |fq t x - fq t_r x|) := by
    have h1 := (hint_fp_t.sub hint_fp_r).abs
    have h2 := (hint_fp_r.sub hint_Pp).abs
    have h3 := (hint_Pp.sub hint_Pq).abs
    have h4 := (hint_fq_r.sub hint_Pq).abs
    have h5 := (hint_fq_t.sub hint_fq_r).abs
    have hmono := setIntegral_mono (hint_fp_t.sub hint_fq_t).abs
      ((((h1.add h2).add h3).add h4).add h5) fun x ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply]
        have ha := abs_sub_le (fp t x) (fp t_r x) (fq t x)
        have hb := abs_sub_le (fp t_r x) (coarseAvg δ (fp t_r) (gridIndex δ x)) (fq t x)
        have hc := abs_sub_le (coarseAvg δ (fp t_r) (gridIndex δ x))
          (coarseAvg δ (fq t_r) (gridIndex δ x)) (fq t x)
        have hd := abs_sub_le (coarseAvg δ (fq t_r) (gridIndex δ x)) (fq t_r x) (fq t x)
        rw [abs_sub_comm (coarseAvg δ (fq t_r) (gridIndex δ x)) (fq t_r x),
          abs_sub_comm (fq t_r x) (fq t x)] at hd
        linarith
    rw [integral_add' (((h1.add h2).add h3).add h4) h5,
      integral_add' ((h1.add h2).add h3) h4,
      integral_add' (h1.add h2) h3,
      integral_add' h1 h2] at hmono
    exact hmono
  have hb_time : ∀ m, ∫ x in S, |useq (ψ (m + N₀)) t x - useq (ψ (m + N₀)) t_r x| ≤ ε / 4 := by
    intro m
    have hfull : Integrable (fun x ↦ |useq (ψ (m + N₀)) t x - useq (ψ (m + N₀)) t_r x|) volume :=
      ((hu_int _ t).sub (hu_int _ t_r)).abs
    have h1 := setIntegral_le_integral (s := S) hfull
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    have h2 := hu_time (ψ (m + N₀)) t t_r ht.1 htr_nn
    have hh_lt : hseq (ψ (m + N₀)) < ε / (8 * (C₂ + 1)) := by
      have hm2 := hN₂ (m + N₀) (le_trans (le_max_right N₁ N₂) (Nat.le_add_left _ _))
      rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos _)] at hm2
      exact hm2
    have hsum_le : |t - t_r| + hseq (ψ (m + N₀)) ≤ ε / (4 * (C₂ + 1)) := by
      have hne : C₂ + 1 ≠ 0 := by positivity
      have : Δt + ε / (8 * (C₂ + 1)) = ε / (4 * (C₂ + 1)) := by
        dsimp only [Δt]; field_simp [hne]; ring
      linarith
    have hC2_le : C₂ * (ε / (4 * (C₂ + 1))) ≤ ε / 4 := by
      have hpos : 0 < 4 * (C₂ + 1) := by positivity
      rw [mul_div_assoc', div_le_iff₀ hpos]
      nlinarith
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hsum_le hC₂).trans hC2_le))
  have hb_avg : ∀ m, ∫ x in S, |useq (ψ (m + N₀)) t_r x -
      coarseAvg δ (useq (ψ (m + N₀)) t_r) (gridIndex δ x)| ≤ ε / 8 := fun m ↦ by
    have h1 := coarseAvg_l1_error (R := K_R) hδ hC₁
      (hu_meas (ψ (m + N₀)) t_r) (hu_bdd (ψ (m + N₀)) t_r)
      (hu_int (ψ (m + N₀)) t_r) (hu_shift (ψ (m + N₀)) t_r)
    refine h1.trans ?_
    have hcoeff : 2 ^ d * C₁ * (d : ℝ) ≤ 2 ^ d * (C₁ + 1) * ((d : ℝ) + 1) := by
      have h1' : 2 ^ d * C₁ ≤ 2 ^ d * (C₁ + 1) := by nlinarith [pow_nonneg (zero_le_two (α := ℝ)) d]
      exact mul_le_mul h1' (by linarith) (Nat.cast_nonneg d) (by positivity)
    calc
      2 ^ d * C₁ * (d : ℝ) * δ ≤ (2 ^ d * (C₁ + 1) * ((d : ℝ) + 1)) * δ :=
        mul_le_mul_of_nonneg_right hcoeff hδ.le
      _ = ε / 8 := by
        have hne1 : (2 : ℝ) ^ d ≠ 0 := by positivity
        have hne2 : C₁ + 1 ≠ 0 := by positivity
        have hne3 : (d : ℝ) + 1 ≠ 0 := by positivity
        dsimp only [δ]; field_simp [hne1, hne2, hne3]
  have hb_P : ∫ x in S, |coarseAvg δ (fp t_r) (gridIndex δ x) -
      coarseAvg δ (fq t_r) (gridIndex δ x)| ≤ ε / 4 := by
    have hpt_P : ∀ x ∈ S, |coarseAvg δ (fp t_r) (gridIndex δ x) -
        coarseAvg δ (fq t_r) (gridIndex δ x)| ≤ 2 * η := fun x hx ↦ by
      let idx : I := ⟨r, ⟨gridIndex δ x, gridIndex_mem_gridBox_of_closedBall hδ hx⟩⟩
      have hp1 := hN₁ (p + N₀) (le_trans (le_max_left N₁ N₂) (Nat.le_add_left _ _)) idx
      have hq1 := hN₁ (q + N₀) (le_trans (le_max_left N₁ N₂) (Nat.le_add_left _ _)) idx
      dsimp only [a, idx, r, fp, fq, t_r] at hp1 hq1 ⊢
      have := abs_sub_le (coarseAvg δ (useq (ψ (p + N₀)) ((r_nat : ℝ) * Δt)) (gridIndex δ x))
        (Lpt idx) (coarseAvg δ (useq (ψ (q + N₀)) ((r_nat : ℝ) * Δt)) (gridIndex δ x))
      rw [abs_sub_comm (Lpt idx)] at this
      linarith
    have h1 := setIntegral_mono_on (hint_Pp.sub hint_Pq).abs
      (integrableOn_const (C := 2 * η) hS_lt.ne)
      measurableSet_closedBall hpt_P
    rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
    refine h1.trans ?_
    change V * (2 * η) ≤ ε / 4
    have hpos : 0 < 8 * (V + 1) := by positivity
    dsimp only [η]
    rw [show V * (2 * (ε / (8 * (V + 1)))) = (2 * V * ε) / (8 * (V + 1)) by ring, div_le_iff₀ hpos]
    nlinarith
  linarith [hb_time p, hb_time q, hb_avg p, hb_avg q, hb_P]

/-- Cantor diagonal extraction producing a single subsequence with dyadic-exponential $L^1$
Cauchy bounds on every compact space-time cylinder $[0, m + 1] \times \overline{B}(0, m + 1)$. -/
theorem exists_diag_subseq_l1_cauchy {B C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {hseq : ℕ → ℝ} (hh_pos : ∀ n, 0 < hseq n)
    (hh_lim : Filter.Tendsto hseq Filter.atTop (nhds 0))
    {useq : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : ∀ n t, Measurable (useq n t))
    (hu_bdd : ∀ n t x, |useq n t x| ≤ B)
    (hu_int : ∀ n t, Integrable (useq n t) volume)
    (hu_shift : ∀ n t y, ∫ x, |useq n t (x + y) - useq n t x| ≤ C₁ * ∑ i : Fin d, |y i|)
    (hu_time : ∀ n t s, 0 ≤ t → 0 ≤ s →
      ∫ x, |useq n t x - useq n s x| ≤ C₂ * (|t - s| + hseq n)) :
    ∃ diag : ℕ → ℕ, StrictMono diag ∧ ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m + 1 : ℝ),
          |useq (diag (m + 1)) t x - useq (diag m) t x| ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  let Inc := {f : ℕ → ℕ // StrictMono f}
  let step : (k : ℕ) → (f : Inc) → {ψ : ℕ → ℕ // StrictMono ψ ∧
      ∀ p q : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (k + 1 : ℝ),
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (k + 1 : ℝ),
            |useq (f.val (ψ p)) t x - useq (f.val (ψ q)) t x| ≤ (2 : ℝ) ^ (-(k : ℤ))} := fun k f ↦
    let hex := exists_subseq_l1_cauchy_on hC₁ hC₂
      (zpow_pos zero_lt_two (-(k : ℤ))) (fun n ↦ hh_pos (f.val n))
      (hh_lim.comp f.property.tendsto_atTop) (fun n t ↦ hu_meas (f.val n) t) (fun n t x ↦ hu_bdd
          (f.val n) t x)
      (fun n t ↦ hu_int (f.val n) t) (fun n t y ↦ hu_shift (f.val n) t y)
      (fun n t s ht hs ↦ hu_time (f.val n) t s ht hs)
    ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let seq : ℕ → Inc := Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
    ⟨prev.val ∘ (step k prev).val, prev.property.comp (step k prev).property.1⟩
  let diag : ℕ → ℕ := fun m ↦ (seq (m + 1)).val m
  have hmono : StrictMono diag := strictMono_nat_of_lt_succ fun m ↦ by
    change (seq (m + 1)).val m < (seq (m + 1)).val ((step (m + 1) (seq (m + 1))).val (m + 1))
    exact (seq (m + 1)).property (lt_of_lt_of_le (Nat.lt_succ_self m)
      ((step (m + 1) (seq (m + 1))).property.1.id_le (m + 1)))
  refine ⟨diag, hmono, fun m t ht ↦ ?_⟩
  have h1 : diag (m + 1) =
      (seq m).val ((step m (seq m)).val ((step (m + 1) (seq (m + 1))).val (m + 1))) :=
    rfl
  have h2 : diag m = (seq m).val ((step m (seq m)).val m) := rfl
  rw [h1, h2]
  exact (step m (seq m)).property.2 _ m t ht

/-- Borel-measurable pointwise `limsup` extraction for sequences bounded in $[-B, B]$ on
$[0, \infty) \times \mathbb{R}^d$, extended by $0$ for $t < 0$. -/
noncomputable def seqLimsup (B : ℝ) (w : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 ≤ t then (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (w (i + n) t x + B)).toReal - B else 0

/-- The pointwise limit-superior extraction `seqLimsup` vanishes for $t < 0$. -/
@[simp]
lemma seqLimsup_of_neg (B : ℝ) (w : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    {t : ℝ} (ht : t < 0) (x : EuclideanSpace ℝ (Fin d)) :
    seqLimsup B w t x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

private lemma toReal_iInf_iSup_ofReal_eq_of_tendsto {a : ℕ → ℝ} {y : ℝ}
    (hy : 0 ≤ y) (hlim : Filter.Tendsto a Filter.atTop (nhds y)) :
    (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (a (i + n))).toReal = y := by
  have hle : ∀ ε > 0, (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (a (i + n))).toReal ≤ y + ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    have hsup : ⨆ i : ℕ, ENNReal.ofReal (a (i + N)) ≤ ENNReal.ofReal (y + ε) :=
      iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (by
        have h := hN (i + N) (Nat.le_add_left N i)
        rw [Real.dist_eq, abs_lt] at h; linarith)
    have hinf : (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (a (i + n))) ≤ ENNReal.ofReal (y + ε) :=
      (iInf_le _ N).trans hsup
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hinf).trans_eq
      (ENNReal.toReal_ofReal (by linarith))
  have hlt_top : (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (a (i + n))) ≠ ∞ := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    have hsup : ⨆ i : ℕ, ENNReal.ofReal (a (i + N)) ≤ ENNReal.ofReal (y + 1) :=
      iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (by
        have h := hN (i + N) (Nat.le_add_left N i)
        rw [Real.dist_eq, abs_lt] at h; linarith)
    exact ((iInf_le _ N).trans hsup |>.trans_lt ENNReal.ofReal_lt_top).ne
  have hge : ∀ ε > 0, y - ε ≤ (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (a (i + n))).toReal := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    have hinf : ENNReal.ofReal (y - ε) ≤ ⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (a (i + n)) :=
      le_iInf fun n ↦ le_trans (ENNReal.ofReal_le_ofReal (by
          have h := hN (N + n) (Nat.le_add_right N n)
          rw [Real.dist_eq, abs_lt] at h; linarith))
        (le_iSup (fun i : ℕ ↦ ENNReal.ofReal (a (i + n))) N)
    by_cases hneg : 0 ≤ y - ε
    · exact (ENNReal.toReal_ofReal hneg).symm.trans_le (ENNReal.toReal_mono hlt_top hinf)
    · exact (le_of_not_ge hneg).trans ENNReal.toReal_nonneg
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ hle ε hε
  · refine le_of_forall_pos_le_add fun ε hε ↦ by linarith [hge ε hε]

/-- Measurability, uniform $L^\infty$ bound, a.e. pointwise convergence, and quantitative $L^1$
convergence on closed balls for `seqLimsup` applied to a geometrically Cauchy sequence. -/
theorem seqLimsup_l1_limit {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    {w : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : ∀ m, Measurable (Function.uncurry (w m)))
    (hw_bdd : ∀ m t x, 0 ≤ t → |w m t x| ≤ B)
    (hw_cauchy : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m + 1 : ℝ),
          |w (m + 1) t x - w m t x| ≤ C * (2 : ℝ) ^ (-(m : ℤ))) :
    let u := seqLimsup B w
    Measurable (Function.uncurry u) ∧
      (∀ t ≥ 0, ∀ x, |u t x| ≤ B) ∧
      (∀ t ≥ 0, ∀ᵐ x ∂volume, Filter.Tendsto (fun m ↦ w m t x) Filter.atTop (nhds (u t x))) ∧
      (∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m + 1 : ℝ),
            |w m t x - u t x| ≤ 2 * C * (2 : ℝ) ^ (-(m : ℤ))) := by
  intro u
  have hu_meas : Measurable (Function.uncurry u) := by
    have hbody : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (w (i + n) p.1 p.2 + B)).toReal - B) :=
      (ENNReal.measurable_toReal.comp
        (Measurable.iInf fun n ↦ Measurable.iSup fun i ↦
          ENNReal.measurable_ofReal.comp ((hw_meas (i + n)).add_const B))).sub_const B
    exact Measurable.ite (measurableSet_Ici.preimage measurable_fst) hbody measurable_const
  have hu_bdd : ∀ t ≥ 0, ∀ x, |u t x| ≤ B := fun t ht x ↦ by
    simp only [u, seqLimsup, ht, ↓reduceIte]
    have hle : (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (w (i + n) t x + B)) ≤ ENNReal.ofReal (2 * B) :=
      (iInf_le _ 0).trans (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (by
        linarith [(abs_le.mp (hw_bdd (i + 0) t x ht)).2]))
    have htr : (⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (w (i + n) t x + B)).toReal ≤ 2 * B :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal (by linarith))
    rw [abs_le]
    have hnn := ENNReal.toReal_nonneg (a := ⨅ n : ℕ, ⨆ i : ℕ, ENNReal.ofReal (w (i + n) t x + B))
    exact ⟨by linarith, by linarith⟩
  have hw_slice_meas : ∀ m t, Measurable (w m t) := fun m t ↦
    (hw_meas m).comp (measurable_const.prodMk measurable_id)
  have hu_slice_meas : ∀ t, Measurable (u t) := fun t ↦
    hu_meas.comp (measurable_const.prodMk measurable_id)
  have hae_ball : ∀ (K : ℕ) (t : ℝ), 0 ≤ t → t ≤ (K + 1 : ℝ) →
      ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ)),
        Filter.Tendsto (fun m ↦ w m t x) Filter.atTop (nhds (u t x)) := fun K t ht htK ↦ by
    let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (K + 1 : ℝ)
    have hS_lt : volume S < (∞ : ℝ≥0∞) :=
      (ProperSpace.isCompact_closedBall (0 : _) (K + 1 : ℝ)).measure_lt_top
    have hsum_fin : ∫⁻ x in S, ∑' r : ℕ,
        ENNReal.ofReal |w (K + r + 1) t x - w (K + r) t x| < ∞ := by
      rw [lintegral_tsum (f := fun r x ↦ ENNReal.ofReal |w (K + r + 1) t x - w (K + r) t x|)
        fun r ↦ (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          ((hw_slice_meas (K + r + 1) t).sub (hw_slice_meas (K + r) t)))).aemeasurable]
      have hterm : ∀ r : ℕ,
          ∫⁻ x in S, ENNReal.ofReal |w (K + r + 1) t x - w (K + r) t x| ≤
            ENNReal.ofReal (C * (2 : ℝ) ^ (-((K + r) : ℤ))) := fun r ↦ by
        have hint_r : IntegrableOn (fun x ↦ w (K + r + 1) t x - w (K + r) t x) S volume :=
          Integrable.mono' (integrableOn_const (C := 2 * B) hS_lt.ne)
            ((hw_slice_meas (K + r + 1) t).sub (hw_slice_meas (K + r) t)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs]
              have h1 := hw_bdd (K + r + 1) t x ht
              have h2 := hw_bdd (K + r) t x ht
              exact (abs_sub _ _).trans (by linarith))
        have heq : ∫⁻ x in S, ENNReal.ofReal |w (K + r + 1) t x - w (K + r) t x| =
            ENNReal.ofReal (∫ x in S, |w (K + r + 1) t x - w (K + r) t x|) := by
          simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using
            (ofReal_integral_norm_eq_lintegral_eNorm hint_r).symm
        rw [heq]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((K + r : ℕ) + 1 : ℝ) :=
          Metric.closedBall_subset_closedBall (by push_cast; linarith)
        have hint_big : IntegrableOn (fun x ↦ |w (K + r + 1) t x - w (K + r) t x|)
            (Metric.closedBall 0 ((K + r : ℕ) + 1 : ℝ)) volume :=
          Integrable.mono' (integrableOn_const (C := 2 * B)
            (ProperSpace.isCompact_closedBall (0 : _) _).measure_lt_top.ne)
            (continuous_abs.measurable.comp
              ((hw_slice_meas (K + r + 1) t).sub (hw_slice_meas (K + r) t))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              have h1 := hw_bdd (K + r + 1) t x ht
              have h2 := hw_bdd (K + r) t x ht
              exact (abs_sub _ _).trans (by linarith))
        exact (setIntegral_mono_set hint_big (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall hsub)).trans (hw_cauchy (K + r) t
            ⟨ht, htK.trans (by push_cast; linarith)⟩)
      have hgeom : Summable fun r : ℕ ↦ C * (2 : ℝ) ^ (-((K + r) : ℤ)) := by
        have heq : (fun r : ℕ ↦ C * (2 : ℝ) ^ (-((K + r) : ℤ))) =
            fun r : ℕ ↦ (C * (2 : ℝ) ^ (-(K : ℤ))) * ((1 : ℝ) / 2) ^ r := funext fun r ↦ by
          simp only [neg_add, zpow_add₀ (two_ne_zero (α := ℝ)), zpow_neg, zpow_natCast,
            one_div, inv_pow, mul_assoc]
        rw [heq]
        exact summable_geometric_two.mul_left _
      calc
        ∑' r : ℕ, ∫⁻ x in S, ENNReal.ofReal |w (K + r + 1) t x - w (K + r) t x|
            ≤ ∑' r : ℕ, ENNReal.ofReal (C * (2 : ℝ) ^ (-((K + r) : ℤ))) :=
          tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' r : ℕ, C * (2 : ℝ) ^ (-((K + r) : ℤ))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun r ↦ by positivity) hgeom).symm
        _ < ∞ := ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ x ∂volume.restrict S,
        ∑' r : ℕ, ENNReal.ofReal |w (K + r + 1) t x - w (K + r) t x| < ∞ :=
      ae_lt_top (Measurable.tsum fun r ↦ ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          ((hw_slice_meas (K + r + 1) t).sub (hw_slice_meas (K + r) t)))) hsum_fin.ne
    filter_upwards [hae_fin] with x hx
    have hsumm : Summable fun r : ℕ ↦ ‖w (K + r + 1) t x - w (K + r) t x‖ := by
      have hne : ∑' r : ℕ, ENNReal.ofReal ‖w (K + r + 1) t x - w (K + r) t x‖ ≠ ∞ := by
        simpa [Real.norm_eq_abs] using hx.ne
      refine summable_of_sum_le (c := (∑' r : ℕ,
        ENNReal.ofReal ‖w (K + r + 1) t x - w (K + r) t x‖).toReal)
        (fun _ ↦ norm_nonneg _) fun s ↦ ?_
      rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
      exact ENNReal.toReal_mono hne (sum_le_tsum s)
    have hshift_cauchy : CauchySeq fun r : ℕ ↦ w (K + r) t x :=
      cauchySeq_of_summable_dist (by
        simpa only [dist_eq_norm, norm_sub_rev, Nat.add_succ] using hsumm)
    obtain ⟨L, hL_shift⟩ := cauchySeq_tendsto_of_complete hshift_cauchy
    have hL : Filter.Tendsto (fun m ↦ w m t x) Filter.atTop (nhds L) :=
      (Filter.tendsto_add_atTop_iff_nat K).mp (by simpa only [add_comm K] using hL_shift)
    have hL_ge : 0 ≤ L + B := by
      have hnn : ∀ m, 0 ≤ w m t x + B := fun m ↦ by linarith [(abs_le.mp (hw_bdd m t x ht)).1]
      exact ge_of_tendsto (hL.add tendsto_const_nhds) (Filter.Eventually.of_forall hnn)
    have hu_eq : u t x = L := by
      simp only [u, seqLimsup, ht, ↓reduceIte]
      rw [toReal_iInf_iSup_ofReal_eq_of_tendsto hL_ge (hL.add tendsto_const_nhds)]
      ring
    rwa [hu_eq]
  have hae_all : ∀ t ≥ 0, ∀ᵐ x ∂volume,
      Filter.Tendsto (fun m ↦ w m t x) Filter.atTop (nhds (u t x)) := by
    intro t ht
    have hball : ∀ K : ℕ, ⌈t⌉₊ ≤ K →
        ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ) →
          Filter.Tendsto (fun m ↦ w m t x) Filter.atTop (nhds (u t x)) := fun K hK ↦
      (ae_restrict_iff' measurableSet_closedBall).mp
        (hae_ball K t ht ((Nat.le_ceil t).trans (by exact_mod_cast (Nat.le_succ_of_le hK))))
    have hall : ∀ᵐ x ∂volume, ∀ K : ℕ, ⌈t⌉₊ ≤ K →
        x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ) →
          Filter.Tendsto (fun m ↦ w m t x) Filter.atTop (nhds (u t x)) :=
      ae_all_iff.mpr fun K ↦ by
        by_cases hK : ⌈t⌉₊ ≤ K
        · filter_upwards [hball K hK] with x hx _; exact hx
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hK
    filter_upwards [hall] with x hx
    let K := max ⌈t⌉₊ ⌈‖x‖⌉₊
    refine hx K (le_max_left _ _) ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈‖x‖⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right ⌈t⌉₊ ⌈‖x‖⌉₊
    linarith
  have hl1 : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m + 1 : ℝ),
          |w m t x - u t x| ≤ 2 * C * (2 : ℝ) ^ (-(m : ℤ)) := by
    intro m t ht
    let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (m + 1 : ℝ)
    have hS_lt : volume S < (∞ : ℝ≥0∞) :=
      (ProperSpace.isCompact_closedBall (0 : _) (m + 1 : ℝ)).measure_lt_top
    have hint_diff : ∀ k : ℕ, IntegrableOn (fun x ↦ |w m t x - w (m + k) t x|) S volume := fun k ↦
      Integrable.mono' (integrableOn_const (C := 2 * B) hS_lt.ne)
        (continuous_abs.measurable.comp
          ((hw_slice_meas m t).sub (hw_slice_meas (m + k) t))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact (abs_sub _ _).trans (by linarith [hw_bdd m t x ht.1, hw_bdd (m + k) t x ht.1]))
    have hfin_k : ∀ k : ℕ, ∫ x in S, |w m t x - w (m + k) t x| ≤
        (∑ r ∈ Finset.range k, ((1 : ℝ) / 2) ^ r) * (C * (2 : ℝ) ^ (-(m : ℤ))) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hint_step : IntegrableOn (fun x ↦ |w (m + k + 1) t x - w (m + k) t x|) S volume :=
          Integrable.mono' (integrableOn_const (C := 2 * B) hS_lt.ne)
            (continuous_abs.measurable.comp
              ((hw_slice_meas (m + k + 1) t).sub (hw_slice_meas (m + k) t))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              have h1 := hw_bdd (m + k + 1) t x ht.1
              have h2 := hw_bdd (m + k) t x ht.1
              exact (abs_sub _ _).trans (by linarith))
        have hstep_le : ∫ x in S, |w (m + k + 1) t x - w (m + k) t x| ≤
            ((1 : ℝ) / 2) ^ k * (C * (2 : ℝ) ^ (-(m : ℤ))) := by
          have hsub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + k : ℕ) + 1 : ℝ) :=
            Metric.closedBall_subset_closedBall (by push_cast; linarith)
          have hint_big : IntegrableOn (fun x ↦ |w (m + k + 1) t x - w (m + k) t x|)
              (Metric.closedBall 0 ((m + k : ℕ) + 1 : ℝ)) volume :=
            Integrable.mono' (integrableOn_const (C := 2 * B)
              (ProperSpace.isCompact_closedBall (0 : _) _).measure_lt_top.ne)
              (continuous_abs.measurable.comp
                ((hw_slice_meas (m + k + 1) t).sub (hw_slice_meas (m + k) t))).aestronglyMeasurable
              (Filter.Eventually.of_forall fun x ↦ by
                rw [Real.norm_of_nonneg (abs_nonneg _)]
                have h1 := hw_bdd (m + k + 1) t x ht.1
                have h2 := hw_bdd (m + k) t x ht.1
                exact (abs_sub _ _).trans (by linarith))
          refine (setIntegral_mono_set hint_big (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall hsub)).trans ?_
          refine (hw_cauchy (m + k) t ⟨ht.1, ht.2.trans (by push_cast; linarith)⟩).trans_eq ?_
          simp only [Nat.cast_add, neg_add, zpow_add₀ (two_ne_zero (α := ℝ)), zpow_neg,
            zpow_natCast, one_div, inv_pow]
          ring
        have htri := setIntegral_mono (hint_diff (k + 1)) ((hint_diff k).add hint_step) fun x ↦ by
          dsimp only [Pi.add_apply]
          have h := abs_sub_le (w m t x) (w (m + k) t x) (w (m + (k + 1)) t x)
          rw [abs_sub_comm (w (m + k) t x) (w (m + (k + 1)) t x), ← Nat.add_assoc] at h
          exact h
        rw [integral_add' (hint_diff k) hint_step] at htri
        rw [Finset.sum_range_succ, add_mul]
        linarith
    have hbound_k : ∀ k : ℕ, ∫ x in S, |w m t x - w (m + k) t x| ≤ 2 * C * (2 : ℝ) ^ (-(m : ℤ)) :=
      fun k ↦ by
        have hgeom : ∑ r ∈ Finset.range k, ((1 : ℝ) / 2) ^ r ≤ 2 :=
          (summable_geometric_two.sum_le_tsum (Finset.range k) fun _ _ ↦ by positivity).trans_eq
            tsum_geometric_two
        exact (hfin_k k).trans (by
          have := mul_le_mul_of_nonneg_right hgeom (show 0 ≤ C * (2 : ℝ) ^ (-(m : ℤ)) by positivity)
          linarith)
    have hdom : Filter.Tendsto (fun k ↦ ∫ x in S, |w m t x - w (m + k) t x|) Filter.atTop
        (nhds (∫ x in S, |w m t x - u t x|)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * B)
        (fun k ↦ (continuous_abs.measurable.comp
          ((hw_slice_meas m t).sub (hw_slice_meas (m + k) t))).aestronglyMeasurable)
        (integrableOn_const hS_lt.ne) (fun k ↦ Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact (abs_sub _ _).trans (by linarith [hw_bdd m t x ht.1, hw_bdd (m + k) t x ht.1])) ?_
      filter_upwards [hae_ball m t ht.1 ht.2] with x hx
      have hshift : Filter.Tendsto (fun k ↦ w (m + k) t x) Filter.atTop (nhds (u t x)) := by
        simpa only [add_comm m] using (Filter.tendsto_add_atTop_iff_nat m).mpr hx
      exact (tendsto_const_nhds.sub hshift).abs
    exact le_of_tendsto hdom (Filter.Eventually.of_forall hbound_k)
  exact ⟨hu_meas, hu_bdd, hae_all, hl1⟩

end CompactnessAndLimsup

end MeasureTheory
