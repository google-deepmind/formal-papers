/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.LoomisWhitney
public import PaperLib.Analysis.Sobolev.AnisotropicW1p.Basic
public import PaperLib.Analysis.MetricMeasure.MaximalFunction

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Integral.Average

/-!
# Iterated Strong Maximal Operator and Strong Differentiation in $L^p(\mathbb{R}^N)$

This module establishes the Jessen–Marcinkiewicz–Zygmund strong differentiation theorem in
$L^p(\mathbb{R}^N)$ ($1 < p < \infty$) for axis-aligned open boxes `MeasureTheory.openBox` with
independently shrinking positive half-sidelengths:

1. **Iterated coordinatewise maximal operator (`MeasureTheory.strongMaximalIter`)**:
   Defined by recursively applying the one-dimensional centered Hardy–Littlewood maximal operator
   along each coordinate direction of `EuclideanSpace ℝ (Fin N)`. We prove joint parametric
   measurability via rational-radius reduction (`TauCeti.maximalFunction_eq_iSup_rat`) and
   Tonelli's theorem, together with centered and uncentered open-box lower-average domination.
2. **Strong-type $(p, p)$ maximal inequality
   (`MeasureTheory.lintegral_rpow_strongMaximalIter_le`)**:
   Iterating the one-dimensional strong-type $(p, p)$ Hardy–Littlewood bound on $\mathbb{R}$
   (`MeasureTheory.isDoublingMeasureWith_two_volume_real`) via Fubini–Tonelli yields an explicit
   constant `MeasureTheory.strongMaximalConst N p` for all $1 < p < \infty$.
3. **Strong Lebesgue differentiation in $L^p(\mathbb{R}^N)$
   (`MeasureTheory.ae_isStrongLebesguePoint_of_memLp`)**:
   Combining density of bounded continuous functions in $L^p(\mathbb{R}^N)$ with the strong-type
   $(p, p)$ bound for `MeasureTheory.strongMaximalIter` shows that almost every point is a strong
   Lebesgue point (`MeasureTheory.IsStrongLebesguePoint`), along with vanishing-average
   corollaries (`MeasureTheory.ae_eq_zero_of_tendsto_setAverage_openBox_zero`,
   `MeasureTheory.ae_le_zero_of_tendsto_setAverage_openBox_zero`).

All results in this module hold under standard Lean axioms.

## Main declarations

* `MeasureTheory.strongMaximalIter`, `MeasureTheory.strongMaximalIter_zero`,
  `MeasureTheory.strongMaximalIter_one`, `MeasureTheory.strongMaximalIter_succ`,
  `MeasureTheory.strongMaximalIter_mono`, `MeasureTheory.measurable_strongMaximalIter`: iterated
  coordinatewise maximal operator and its measurability and monotonicity.
* `MeasureTheory.setLAverage_openBox_le_strongMaximalIter`,
  `MeasureTheory.setLAverage_openBox_le_two_pow_mul_strongMaximalIter`: domination of centered and
  uncentered open-box lower averages by `MeasureTheory.strongMaximalIter`.
* `MeasureTheory.strongMaximalConst`, `MeasureTheory.strongMaximalConst_def`,
  `MeasureTheory.strongMaximalConst_zero`, `MeasureTheory.strongMaximalConst_lt_top`,
  `MeasureTheory.strongMaximalConst_pos`, `MeasureTheory.lintegral_rpow_strongMaximalIter_le`:
  iterated strong-type $(p, p)$ maximal inequality for $1 < p < \infty$.
* `MeasureTheory.IsStrongLebesguePoint`, `MeasureTheory.isStrongLebesguePoint_def`,
  `MeasureTheory.isStrongLebesguePoint_iff`,
  `MeasureTheory.IsStrongLebesguePoint.tendsto_setAverage`,
  `MeasureTheory.Continuous.isStrongLebesguePoint`, `MeasureTheory.ae_isStrongLebesguePoint_congr`,
  `MeasureTheory.ae_isStrongLebesguePoint_of_memLp`,
  `MeasureTheory.ae_eq_zero_of_tendsto_setAverage_openBox_zero`,
  `MeasureTheory.ae_le_zero_of_tendsto_setAverage_openBox_zero`: strong Lebesgue points and the
  Jessen–Marcinkiewicz–Zygmund differentiation theorem in $L^p(\mathbb{R}^N)$ ($1 < p < \infty$).

## Source correspondence

* B. Jessen, J. Marcinkiewicz, and A. Zygmund, *Note on differentiability of multiple integrals*,
  Fundamenta Mathematicae **25** (1935), 217–234.
* M. de Guzmán, *Differentiation of Integrals in $\mathbb{R}^n$*, Lecture Notes in Mathematics,
  vol. 541, Springer, 1976, Chapter II, Section 3.

## References

* Mariia O. Savchenko, Igor I. Skrypnik, Yevgeniia A. Yevgenieva, *On the continuity of
  solutions to the anisotropic $N$-Laplacian with $L^1$ lower order term*, arXiv:2505.03381
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Iterated Coordinatewise Maximal Operator and Measurability -/

/-- Iterated coordinatewise Hardy–Littlewood maximal operator on `EuclideanSpace ℝ (Fin N)`,
obtained by applying the one-dimensional centered Hardy–Littlewood maximal operator successively
along each coordinate axis. -/
def strongMaximalIter :
    ∀ {N : ℕ}, (EuclideanSpace ℝ (Fin N) → ℝ≥0∞) → EuclideanSpace ℝ (Fin N) → ℝ≥0∞
  | 0, g, x => g x
  | 1, g, x =>
    TauCeti.maximalFunction (volume : Measure ℝ)
      (fun s : ℝ ↦ g (WithLp.toLp 2 fun _ : Fin 1 ↦ s)) (x 0)
  | n + 2, g, x =>
    strongMaximalIter (N := n + 1)
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        TauCeti.maximalFunction (volume : Measure ℝ)
          (fun s : ℝ ↦ g (loomisInsert 0 (y, s))) (x 0))
      (loomisProj 0 x)

/-- Base-case `N = 0` identity for `MeasureTheory.strongMaximalIter`. -/
@[simp, grind =]
theorem strongMaximalIter_zero (g : EuclideanSpace ℝ (Fin 0) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin 0)) :
    strongMaximalIter g x = g x := by rfl

/-- Base-case `N = 1` reduction of `MeasureTheory.strongMaximalIter` to the one-dimensional
centered Hardy–Littlewood maximal operator. -/
@[simp, grind =]
theorem strongMaximalIter_one (g : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin 1)) :
    strongMaximalIter g x =
      TauCeti.maximalFunction (volume : Measure ℝ)
        (fun s : ℝ ↦ g (WithLp.toLp 2 fun _ : Fin 1 ↦ s)) (x 0) := by rfl

/-- Recursive unfolding of `MeasureTheory.strongMaximalIter` in dimension `n + 2` via
`MeasureTheory.loomisInsert` and `MeasureTheory.loomisProj`. -/
@[simp, grind =]
theorem strongMaximalIter_succ {n : ℕ} (g : EuclideanSpace ℝ (Fin (n + 2)) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    strongMaximalIter g x =
      strongMaximalIter (N := n + 1)
        (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
          TauCeti.maximalFunction (volume : Measure ℝ)
            (fun s : ℝ ↦ g (loomisInsert 0 (y, s))) (x 0))
        (loomisProj 0 x) := by rfl

/-- Pointwise monotonicity of `MeasureTheory.strongMaximalIter`. -/
theorem strongMaximalIter_mono :
    ∀ {N : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞},
      (∀ x, g₁ x ≤ g₂ x) → ∀ x : EuclideanSpace ℝ (Fin N),
        strongMaximalIter g₁ x ≤ strongMaximalIter g₂ x
  | 0, _, _, h, x => h x
  | 1, _, _, h, x => by
    rw [strongMaximalIter_one, strongMaximalIter_one,
      TauCeti.maximalFunction_eq_iSup_rat, TauCeti.maximalFunction_eq_iSup_rat]
    refine iSup₂_mono fun q _ ↦ setLAverage_mono_ae _ (.of_forall fun s ↦ ?_)
    simpa only [eNorm_eq_self] using h (WithLp.toLp 2 fun _ : Fin 1 ↦ s)
  | n + 2, _, _, h, x => by
    rw [strongMaximalIter_succ, strongMaximalIter_succ]
    refine strongMaximalIter_mono (fun y ↦ ?_) (loomisProj 0 x)
    rw [TauCeti.maximalFunction_eq_iSup_rat, TauCeti.maximalFunction_eq_iSup_rat]
    refine iSup₂_mono fun q _ ↦ setLAverage_mono_ae _ (.of_forall fun s ↦ ?_)
    simpa only [eNorm_eq_self] using h (loomisInsert 0 (y, s))

/-- Parametric one-dimensional centered Hardy–Littlewood maximal operator is measurable on any
measurable parameter space `β`. -/
private lemma measurable_parametric_maximalFunction_real {β : Type*} [MeasurableSpace β]
    {H : β × ℝ → ℝ≥0∞} (hH : Measurable H) {τ : β → ℝ} (hτ : Measurable τ) :
    Measurable fun b ↦
      TauCeti.maximalFunction (volume : Measure ℝ) (fun s : ℝ ↦ H (b, s)) (τ b) := by
  have hrat : (fun b ↦
      TauCeti.maximalFunction (volume : Measure ℝ) (fun s : ℝ ↦ H (b, s)) (τ b)) =
      fun b ↦ ⨆ (q : ℚ) (_ : 0 < q),
        (∫⁻ s in Metric.ball (τ b) (q : ℝ), H (b, s) ∂(volume : Measure ℝ)) /
          ENNReal.ofReal (2 * (q : ℝ)) := by
    ext b
    rw [TauCeti.maximalFunction_eq_iSup_rat]
    simp_rw [setLAverage_eq, Real.volume_ball, eNorm_eq_self]
  rw [hrat]
  refine Measurable.iSup fun q ↦ Measurable.iSup fun _ ↦ ?_
  let S : Set (β × ℝ) := {w | |w.2 - τ w.1| < (q : ℝ)}
  have hS : MeasurableSet S :=
    measurableSet_Iio.preimage (continuous_abs.measurable.comp (measurable_snd.sub
      (hτ.comp measurable_fst)))
  have hind : ∀ b : β,
      ∫⁻ s in Metric.ball (τ b) (q : ℝ), H (b, s) ∂(volume : Measure ℝ) =
        ∫⁻ s : ℝ, S.indicator H (b, s) ∂(volume : Measure ℝ) := by
    intro b
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Metric.ball (τ b) (q : ℝ)
    · have hw : (b, s) ∈ S := by simpa [S, Metric.mem_ball, Real.dist_eq] using hs
      rw [indicator_of_mem hs, indicator_of_mem hw]
    · have hw : (b, s) ∉ S := by simpa [S, Metric.mem_ball, Real.dist_eq] using hs
      rw [indicator_of_notMem hs, indicator_of_notMem hw]
  simp_rw [hind]
  have hF : Measurable (Function.uncurry fun b s ↦ S.indicator H (b, s)) := hH.indicator hS
  exact hF.lintegral_prod_right.div_const _

/-- Joint measurability of `MeasureTheory.strongMaximalIter` with an arbitrary measurable parameter
space `α`. -/
private lemma measurable_parametric_strongMaximalIter :
    ∀ {N : ℕ} {α : Type*} [MeasurableSpace α] {G : α × EuclideanSpace ℝ (Fin N) → ℝ≥0∞},
      Measurable G →
      Measurable fun p : α × EuclideanSpace ℝ (Fin N) ↦
        strongMaximalIter (fun y ↦ G (p.1, y)) p.2
  | 0, _, _, _, hG => hG
  | 1, α, _, G, hG => by
    have hH : Measurable fun w : (α × EuclideanSpace ℝ (Fin 1)) × ℝ ↦
        G (w.1.1, WithLp.toLp 2 fun _ : Fin 1 ↦ w.2) :=
      hG.comp ((measurable_fst.comp measurable_fst).prodMk
        ((PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.mpr fun _ ↦ measurable_snd)))
    have hτ : Measurable fun b : α × EuclideanSpace ℝ (Fin 1) ↦ b.2 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp measurable_snd
    exact measurable_parametric_maximalFunction_real hH hτ
  | n + 2, α, _, G, hG => by
    have hH : Measurable fun w : ((α × ℝ) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦
        G (w.1.1.1, loomisInsert 0 (w.1.2, w.2)) :=
      hG.comp (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurePreserving_loomisInsert 0).measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
    have hτ : Measurable fun b : (α × ℝ) × EuclideanSpace ℝ (Fin (n + 1)) ↦ b.1.2 :=
      measurable_snd.comp measurable_fst
    have hG' : Measurable fun b : (α × ℝ) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        TauCeti.maximalFunction (volume : Measure ℝ)
          (fun s : ℝ ↦ G (b.1.1, loomisInsert 0 (b.2, s))) b.1.2 :=
      measurable_parametric_maximalFunction_real hH hτ
    have hstep := measurable_parametric_strongMaximalIter hG'
    have hmap : Measurable fun p : α × EuclideanSpace ℝ (Fin (n + 2)) ↦
        ((p.1, p.2 0), loomisProj 0 p.2) :=
      (measurable_fst.prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin (n + 2) ↦ ℝ) 0).measurable.comp
          measurable_snd)).prodMk
        ((measurable_loomisProj 0).comp measurable_snd)
    exact hstep.comp hmap

/-- Measurability of `MeasureTheory.strongMaximalIter g` for any measurable `g`. -/
theorem measurable_strongMaximalIter {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hg : Measurable g) :
    Measurable (strongMaximalIter g) := by
  have h := measurable_parametric_strongMaximalIter (α := Unit) (G := fun p ↦ g p.2)
    (hg.comp measurable_snd)
  exact h.comp ((measurable_const : Measurable fun _ ↦ ()).prodMk measurable_id)

/-! ### 2. Open-Box Domination by the Iterated Maximal Operator -/

/-- Preimage of an open axis-aligned box under `loomisInsert 0` splits as a product of a
`(d + 1)`-dimensional open box and a one-dimensional open ball. -/
private lemma preimage_loomisInsert_zero_openBox {d : ℕ} (c r : Fin (d + 2) → ℝ) :
    loomisInsert 0 ⁻¹' (openBox c r : Set (EuclideanSpace ℝ (Fin (d + 2)))) =
      (openBox (c ∘ Fin.succ) (r ∘ Fin.succ) : Set (EuclideanSpace ℝ (Fin (d + 1)))) ×ˢ
        Metric.ball (c 0) (r 0) := by
  ext ⟨y, s⟩
  simp only [mem_preimage, SetLike.mem_coe, mem_openBox_iff, mem_prod, Metric.mem_ball,
    Real.dist_eq, Function.comp_apply]
  rw [Fin.forall_fin_succ, and_comm]
  refine and_congr ?_ ?_
  · have hy : ∀ j : Fin (d + 1), (loomisInsert 0 (y, s)).ofLp j.succ = y.ofLp j := fun j ↦ by
      have hproj := congr_arg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z.ofLp j)
        (loomisProj_loomisInsert (d := d) 0 (y, s))
      simpa [loomisProj_def] using hproj
    exact forall_congr' fun j ↦ by rw [hy j]
  · simp

/-- Centered open-box lower average is bounded pointwise by `MeasureTheory.strongMaximalIter`. -/
theorem setLAverage_openBox_le_strongMaximalIter :
    ∀ {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}, Measurable g →
      ∀ (x : EuclideanSpace ℝ (Fin N)) {r : Fin N → ℝ}, (∀ i, 0 < r i) →
        ⨍⁻ y in (openBox x.ofLp r : Set (EuclideanSpace ℝ (Fin N))), g y ∂volume ≤
          strongMaximalIter g x
  | 0, g, _, x, r, hr => by
    rw [strongMaximalIter_zero, setLAverage_eq]
    have hvol : volume (openBox x.ofLp r : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [volume_openBox x.ofLp r hr]
      simp
    have hconst : g = fun _ ↦ g x := funext fun y ↦ congrArg g (Subsingleton.elim y x)
    conv_lhs => rw [hconst]
    rw [setLIntegral_const, hvol, mul_one, div_one]
  | 1, g, hg, x, r, hr => by
    let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ s
    have hmp1 : MeasurePreserving φ volume volume :=
      (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
    let B : Set (EuclideanSpace ℝ (Fin 1)) := openBox x.ofLp r
    let I : Set ℝ := Metric.ball (x 0) (r 0)
    have hB_meas : MeasurableSet B := (openBox x.ofLp r).isOpen.measurableSet
    have hpre : φ ⁻¹' B = I := by
      ext s
      simp [φ, B, I, mem_openBox_iff, Metric.mem_ball, Real.dist_eq, Fin.forall_fin_one]
    have hvol : volume B = volume I := by
      rw [← hmp1.measure_preimage hB_meas.nullMeasurableSet, hpre]
    have hint : ∫⁻ y in B, g y ∂volume = ∫⁻ s in I, g (φ s) ∂volume := by
      calc ∫⁻ y in B, g y ∂volume
          = ∫⁻ y, B.indicator g y ∂volume := (lintegral_indicator hB_meas _).symm
        _ = ∫⁻ s, B.indicator g (φ s) ∂volume :=
            (hmp1.lintegral_comp (hg.indicator hB_meas)).symm
        _ = ∫⁻ s, I.indicator (g ∘ φ) s ∂volume := by
            congr 1; ext s
            by_cases hs : s ∈ I
            · have hs' : φ s ∈ B := by rwa [← mem_preimage, hpre]
              rw [indicator_of_mem hs', indicator_of_mem hs, Function.comp_apply]
            · have hs' : φ s ∉ B := by rwa [← mem_preimage, hpre]
              rw [indicator_of_notMem hs', indicator_of_notMem hs]
        _ = ∫⁻ s in I, g (φ s) ∂volume := lintegral_indicator measurableSet_ball _
    rw [strongMaximalIter_one, setLAverage_eq, hint, hvol, ← setLAverage_eq]
    simpa only [φ, I, eNorm_eq_self] using
      TauCeti.setLAverage_le_maximalFunction (volume : Measure ℝ) (fun s : ℝ ↦ g (φ s)) (x 0)
        (hr 0)
  | n + 2, g, hg, x, r, hr => by
    let x' : EuclideanSpace ℝ (Fin (n + 1)) := loomisProj 0 x
    let r' : Fin (n + 1) → ℝ := r ∘ Fin.succ
    have hr' : ∀ j : Fin (n + 1), 0 < r' j := fun j ↦ hr j.succ
    let B : Set (EuclideanSpace ℝ (Fin (n + 2))) := openBox x.ofLp r
    let B' : Set (EuclideanSpace ℝ (Fin (n + 1))) := openBox x'.ofLp r'
    let I : Set ℝ := Metric.ball (x 0) (r 0)
    have hB_meas : MeasurableSet B := (openBox x.ofLp r).isOpen.measurableSet
    have hB'_meas : MeasurableSet B' := (openBox x'.ofLp r').isOpen.measurableSet
    have hx'_eq : x.ofLp ∘ Fin.succ = x'.ofLp := by
      ext j
      simp [x', loomisProj_def]
    have hpre : loomisInsert 0 ⁻¹' B = B' ×ˢ I := by
      simpa [B, B', I, r', hx'_eq] using preimage_loomisInsert_zero_openBox x.ofLp r
    have hmp := measurePreserving_loomisInsert (d := n) 0
    have hvol_B : volume B = volume B' * volume I := by
      rw [← hmp.measure_preimage hB_meas.nullMeasurableSet, hpre, Measure.prod_prod]
    have hint_B : ∫⁻ z in B, g z ∂volume =
        ∫⁻ y' in B', (∫⁻ s in I, g (loomisInsert 0 (y', s)) ∂volume) ∂volume := by
      have hcomp_meas : Measurable (g ∘ loomisInsert 0) := hg.comp hmp.measurable
      calc ∫⁻ z in B, g z ∂volume
          = ∫⁻ z, B.indicator g z ∂volume := (lintegral_indicator hB_meas _).symm
        _ = ∫⁻ p, B.indicator g (loomisInsert 0 p) ∂(volume.prod volume) :=
            (hmp.lintegral_comp (hg.indicator hB_meas)).symm
        _ = ∫⁻ p, (B' ×ˢ I).indicator (g ∘ loomisInsert 0) p ∂(volume.prod volume) := by
            congr 1
            ext p
            by_cases hp : p ∈ B' ×ˢ I
            · have hp' : loomisInsert 0 p ∈ B := by rwa [← mem_preimage, hpre]
              rw [indicator_of_mem hp', indicator_of_mem hp, Function.comp_apply]
            · have hp' : loomisInsert 0 p ∉ B := by rwa [← mem_preimage, hpre]
              rw [indicator_of_notMem hp', indicator_of_notMem hp]
        _ = ∫⁻ p in B' ×ˢ I, g (loomisInsert 0 p) ∂(volume.prod volume) :=
            lintegral_indicator (hB'_meas.prod measurableSet_ball) _
        _ = ∫⁻ y' in B', (∫⁻ s in I, g (loomisInsert 0 (y', s)) ∂volume) ∂volume :=
            setLIntegral_prod _ hcomp_meas.aemeasurable
    have hB'0 : volume B' ≠ 0 := (volume_openBox_pos hr').ne'
    have hB'top : volume B' ≠ ⊤ := (volume_openBox_lt_top x'.ofLp r').ne
    have hslice_meas : Measurable fun y' : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ∫⁻ s in I, g (loomisInsert 0 (y', s)) ∂volume := by
      have hF : Measurable
          (Function.uncurry fun (y' : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) ↦
            I.indicator (fun t ↦ g (loomisInsert 0 (y', t))) s) := by
        have hS : MeasurableSet ((univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ I) :=
          MeasurableSet.univ.prod measurableSet_ball
        have heq :
            (Function.uncurry fun (y' : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) ↦
              I.indicator (fun t ↦ g (loomisInsert 0 (y', t))) s) =
            ((univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ×ˢ I).indicator
              (g ∘ loomisInsert 0) := by
          ext ⟨y', s⟩
          by_cases hs : s ∈ I <;> simp [hs]
        rw [heq]
        exact (hg.comp hmp.measurable).indicator hS
      have hind_eq : (fun y' : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∫⁻ s in I, g (loomisInsert 0 (y', s)) ∂volume) =
          fun y' ↦ ∫⁻ s, I.indicator (fun t ↦ g (loomisInsert 0 (y', t))) s ∂volume := by
        ext y'
        exact (lintegral_indicator measurableSet_ball _).symm
      rw [hind_eq]
      exact hF.lintegral_prod_right
    have hsplit : ⨍⁻ z in B, g z ∂volume =
        ⨍⁻ y' in B', (⨍⁻ s in I, g (loomisInsert 0 (y', s)) ∂volume) ∂volume := by
      simp_rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
      rw [hint_B, hvol_B, ENNReal.mul_inv (.inl hB'0) (.inl hB'top),
        mul_assoc, ← lintegral_const_mul _ hslice_meas]
    let g₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun y' ↦
      TauCeti.maximalFunction (volume : Measure ℝ)
        (fun s : ℝ ↦ g (loomisInsert 0 (y', s))) (x 0)
    have hg₁_meas : Measurable g₁ :=
      measurable_parametric_maximalFunction_real (hg.comp hmp.measurable) measurable_const
    rw [hsplit, strongMaximalIter_succ]
    refine (setLAverage_mono_ae B' (.of_forall fun y' ↦ ?_)).trans
      (setLAverage_openBox_le_strongMaximalIter hg₁_meas x' hr')
    simpa only [g₁, I, eNorm_eq_self] using
      TauCeti.setLAverage_le_maximalFunction (volume : Measure ℝ)
        (fun s : ℝ ↦ g (loomisInsert 0 (y', s))) (x 0) (hr 0)

/-- Uncentered open-box lower average at any point `x ∈ openBox c r` is bounded by
`2 ^ N * MeasureTheory.strongMaximalIter g x`. -/
theorem setLAverage_openBox_le_two_pow_mul_strongMaximalIter {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (hg : Measurable g)
    {c r : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ openBox c r) :
    ⨍⁻ y in (openBox c r : Set (EuclideanSpace ℝ (Fin N))), g y ∂volume ≤
      (2 : ℝ≥0∞) ^ N * strongMaximalIter g x := by
  have hr : ∀ i : Fin N, 0 < r i := openBox_nonempty_iff.mp ⟨x, hx⟩
  let r2 : Fin N → ℝ := fun i ↦ 2 * r i
  have hr2 : ∀ i : Fin N, 0 < r2 i := fun i ↦ by dsimp [r2]; linarith [hr i]
  have hsub : (openBox c r : Set (EuclideanSpace ℝ (Fin N))) ⊆
      (openBox x.ofLp r2 : Set (EuclideanSpace ℝ (Fin N))) := by
    intro y hy
    rw [SetLike.mem_coe, mem_openBox_iff] at hy ⊢
    intro i
    have hyi := hy i
    have hxi := mem_openBox_iff.mp hx i
    calc |y.ofLp i - x.ofLp i|
        = |(y.ofLp i - c i) - (x.ofLp i - c i)| := by ring_nf
      _ ≤ |y.ofLp i - c i| + |x.ofLp i - c i| := abs_sub _ _
      _ < r i + r i := add_lt_add hyi hxi
      _ = r2 i := (two_mul (r i)).symm
  have hvol_eq : volume (openBox x.ofLp r2 : Set (EuclideanSpace ℝ (Fin N))) =
      (2 : ℝ≥0∞) ^ N * volume (openBox c r : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [volume_openBox x.ofLp r2 hr2, volume_openBox c r hr]
    have hprod : (∏ i : Fin N, 2 * r2 i) = (2 : ℝ) ^ N * ∏ i : Fin N, 2 * r i := by
      have hfac : ∀ i : Fin N, 2 * r2 i = 2 * (2 * r i) := fun _ ↦ rfl
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
  have h2_0 : (2 : ℝ≥0∞) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
  have h2_top : (2 : ℝ≥0∞) ^ N ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc ⨍⁻ y in (openBox c r : Set (EuclideanSpace ℝ (Fin N))), g y ∂volume
      = (∫⁻ y in (openBox c r : Set (EuclideanSpace ℝ (Fin N))), g y ∂volume) /
          volume (openBox c r : Set (EuclideanSpace ℝ (Fin N))) :=
        setLAverage_eq _ _ _
    _ ≤ (∫⁻ y in (openBox x.ofLp r2 : Set (EuclideanSpace ℝ (Fin N))), g y ∂volume) /
          volume (openBox c r : Set (EuclideanSpace ℝ (Fin N))) :=
        ENNReal.div_le_div_right (lintegral_mono_set hsub) _
    _ = (2 : ℝ≥0∞) ^ N *
          ⨍⁻ y in (openBox x.ofLp r2 : Set (EuclideanSpace ℝ (Fin N))), g y ∂volume := by
        rw [setLAverage_eq, hvol_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (.inl h2_0) (.inl h2_top), ← mul_assoc, ← mul_assoc,
          ENNReal.mul_inv_cancel h2_0 h2_top, one_mul]
    _ ≤ (2 : ℝ≥0∞) ^ N * strongMaximalIter g x :=
        mul_le_mul_right (setLAverage_openBox_le_strongMaximalIter hg x hr2) _

/-! ### 3. Strong-Type $(p, p)$ Inequality for the Iterated Maximal Operator -/

/-- Explicit strong-type $(p, p)$ constant for `MeasureTheory.strongMaximalIter` on $\mathbb{R}^N$,
obtained as the $N$-th power of the one-dimensional Hardy–Littlewood constant on $\mathbb{R}$. -/
def strongMaximalConst (N : ℕ) (p : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (2 : ℝ≥0∞) ^ 3) ^ N

/-- Definitional formula for `MeasureTheory.strongMaximalConst`. -/
theorem strongMaximalConst_def (N : ℕ) (p : ℝ) :
    strongMaximalConst N p =
      (ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (2 : ℝ≥0∞) ^ 3) ^ N := by rfl

/-- Zero-dimensional normalization `strongMaximalConst 0 p = 1`. -/
@[simp, grind =]
theorem strongMaximalConst_zero (p : ℝ) : strongMaximalConst 0 p = 1 :=
  pow_zero _

/-- Finiteness of `MeasureTheory.strongMaximalConst N p`. -/
theorem strongMaximalConst_lt_top (N : ℕ) (p : ℝ) : strongMaximalConst N p < ⊤ :=
  ENNReal.pow_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.pow_lt_top ENNReal.ofNat_lt_top))

/-- Positivity of `MeasureTheory.strongMaximalConst N p` for `1 < p`. -/
theorem strongMaximalConst_pos (N : ℕ) {p : ℝ} (hp : 1 < p) :
    0 < strongMaximalConst N p := by
  rw [strongMaximalConst_def]
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hbase : 0 < ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (2 : ℝ≥0∞) ^ 3 :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (pow_ne_zero 3 two_ne_zero)
  exact ENNReal.pow_pos hbase N

/-- Iterated strong-type $(p, p)$ maximal inequality ($1 < p < \infty$) for
`MeasureTheory.strongMaximalIter` on `EuclideanSpace ℝ (Fin N)`. -/
theorem lintegral_rpow_strongMaximalIter_le :
    ∀ {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}, Measurable g → {p : ℝ} → 1 < p →
      ∫⁻ x, strongMaximalIter g x ^ p ∂volume ≤
        strongMaximalConst N p * ∫⁻ x, g x ^ p ∂volume
  | 0, _, _, _, _ => by
    simp [strongMaximalConst_zero]
  | 1, g, hg, p, hp => by
    let C₁ : ℝ≥0∞ := ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (2 : ℝ≥0∞) ^ 3
    let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ s
    have hmp1 : MeasurePreserving φ volume volume :=
      (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
    have hSM_meas : Measurable fun x ↦ strongMaximalIter g x ^ p :=
      (measurable_strongMaximalIter hg).pow_const p
    have hy_meas : Measurable fun s : ℝ ↦ g (φ s) := hg.comp hmp1.measurable
    calc ∫⁻ x, strongMaximalIter g x ^ p ∂volume
        = ∫⁻ t : ℝ, strongMaximalIter g (φ t) ^ p ∂volume :=
          (hmp1.lintegral_comp hSM_meas).symm
      _ = ∫⁻ t : ℝ, TauCeti.maximalFunction (volume : Measure ℝ)
            (fun s : ℝ ↦ g (φ s)) t ^ p ∂volume := by
          refine lintegral_congr fun t ↦ ?_
          simp [strongMaximalIter_one, φ]
      _ ≤ C₁ * ∫⁻ s : ℝ, g (φ s) ^ p ∂volume := by
          simpa [C₁] using
            isDoublingMeasureWith_two_volume_real.lintegral_rpow_maximalFunction_ennreal_le
              hy_meas.aemeasurable hp
      _ = strongMaximalConst 1 p * ∫⁻ x, g x ^ p ∂volume := by
          rw [hmp1.lintegral_comp (hg.pow_const p), strongMaximalConst_def, pow_one]
  | n + 2, g, hg, p, hp => by
    let C₁ : ℝ≥0∞ := ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (2 : ℝ≥0∞) ^ 3
    have hmp := measurePreserving_loomisInsert (d := n) 0
    let G₁ : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → ℝ≥0∞ := fun z ↦
      TauCeti.maximalFunction (volume : Measure ℝ)
        (fun s : ℝ ↦ g (loomisInsert 0 (z.1, s))) z.2
    have hG₁_meas : Measurable G₁ :=
      measurable_parametric_maximalFunction_real
        (hg.comp (hmp.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
        measurable_snd
    have hSM_meas : Measurable fun x ↦ strongMaximalIter g x ^ p :=
      (measurable_strongMaximalIter hg).pow_const p
    have hslice_meas : ∀ t : ℝ, Measurable fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ G₁ (y, t) :=
      fun t ↦ hG₁_meas.comp (measurable_id.prodMk measurable_const)
    have hinner_meas : Measurable fun t : ℝ ↦
        ∫⁻ y : EuclideanSpace ℝ (Fin (n + 1)), G₁ (y, t) ^ p ∂volume :=
      (hG₁_meas.pow_const p).lintegral_prod_left'
    have houter_meas : Measurable fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ∫⁻ s : ℝ, g (loomisInsert 0 (y, s)) ^ p ∂volume :=
      ((hg.comp hmp.measurable).pow_const p).lintegral_prod_right'
    have hswap_ae : AEMeasurable
        (Function.uncurry fun (t : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) ↦ G₁ (y, t) ^ p)
        (volume.prod volume) := by
      have hswap_m : Measurable
          (Function.uncurry fun (t : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) ↦ G₁ (y, t) ^ p) :=
        (hG₁_meas.pow_const p).comp measurable_swap
      exact hswap_m.aemeasurable
    calc ∫⁻ x, strongMaximalIter g x ^ p ∂volume
        = ∫⁻ z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ,
            strongMaximalIter g (loomisInsert 0 z) ^ p ∂(volume.prod volume) :=
          (hmp.lintegral_comp hSM_meas).symm
      _ = ∫⁻ t : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin (n + 1)),
            strongMaximalIter g (loomisInsert 0 (y, t)) ^ p ∂volume ∂volume :=
          lintegral_prod_symm _ (hSM_meas.comp hmp.measurable).aemeasurable
      _ = ∫⁻ t : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin (n + 1)),
            strongMaximalIter (fun y' ↦ G₁ (y', t)) y ^ p ∂volume ∂volume := by
          refine lintegral_congr fun t ↦ lintegral_congr fun y ↦ ?_
          simp [strongMaximalIter_succ, G₁]
      _ ≤ ∫⁻ t : ℝ, strongMaximalConst (n + 1) p *
            ∫⁻ y : EuclideanSpace ℝ (Fin (n + 1)), G₁ (y, t) ^ p ∂volume ∂volume :=
          lintegral_mono fun t ↦ lintegral_rpow_strongMaximalIter_le (hslice_meas t) hp
      _ = strongMaximalConst (n + 1) p *
            ∫⁻ t : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin (n + 1)), G₁ (y, t) ^ p ∂volume ∂volume :=
          lintegral_const_mul _ hinner_meas
      _ = strongMaximalConst (n + 1) p *
            ∫⁻ y : EuclideanSpace ℝ (Fin (n + 1)), ∫⁻ t : ℝ, G₁ (y, t) ^ p ∂volume ∂volume := by
          rw [lintegral_lintegral_swap hswap_ae]
      _ ≤ strongMaximalConst (n + 1) p *
            ∫⁻ y : EuclideanSpace ℝ (Fin (n + 1)),
              C₁ * ∫⁻ s : ℝ, g (loomisInsert 0 (y, s)) ^ p ∂volume ∂volume := by
          refine mul_le_mul_right (lintegral_mono fun y ↦ ?_) _
          have hy_meas : Measurable fun s : ℝ ↦ g (loomisInsert 0 (y, s)) :=
            hg.comp (hmp.measurable.comp (measurable_const.prodMk measurable_id))
          simpa [G₁, C₁] using
            isDoublingMeasureWith_two_volume_real.lintegral_rpow_maximalFunction_ennreal_le
              hy_meas.aemeasurable hp
      _ = strongMaximalConst (n + 2) p * ∫⁻ x, g x ^ p ∂volume := by
          have hprod_eq : (∫⁻ y : EuclideanSpace ℝ (Fin (n + 1)),
              ∫⁻ s : ℝ, g (loomisInsert 0 (y, s)) ^ p ∂volume ∂volume) =
              ∫⁻ z : EuclideanSpace ℝ (Fin (n + 1)) × ℝ,
                g (loomisInsert 0 z) ^ p ∂(volume.prod volume) :=
            (lintegral_prod (fun z ↦ g (loomisInsert 0 z) ^ p)
              ((hg.comp hmp.measurable).pow_const p).aemeasurable).symm
          rw [lintegral_const_mul _ houter_meas, ← mul_assoc, hprod_eq,
            hmp.lintegral_comp (hg.pow_const p), strongMaximalConst_def, strongMaximalConst_def]
          dsimp only [C₁]
          rw [← pow_succ]

/-! ### 4. Strong Lebesgue Differentiation Theorem in $L^p(\mathbb{R}^N)$ ($1 < p < \infty$) -/

/-- Strong (Jessen–Marcinkiewicz–Zygmund) Lebesgue point criterion at
`x : EuclideanSpace ℝ (Fin N)`: along every sequence of positive half-sidelength vectors
`r : ℕ → Fin N → ℝ` tending to `0` in each coordinate, `f` is integrable on every box
`openBox x.ofLp (r j)` and its mean oscillation about `f x` over `openBox x.ofLp (r j)` tends to
`0`. -/
def IsStrongLebesguePoint {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ r : ℕ → Fin N → ℝ, (∀ j i, 0 < r j i) →
    (∀ i, Tendsto (fun j ↦ r j i) atTop (𝓝 0)) →
    (∀ j, IntegrableOn f (openBox x.ofLp (r j) : Set (EuclideanSpace ℝ (Fin N))) volume) ∧
      Tendsto
        (fun j ↦ ⨍ y in (openBox x.ofLp (r j) : Set (EuclideanSpace ℝ (Fin N))),
          |f y - f x| ∂volume)
        atTop (𝓝 0)

/-- Definitional formula for `MeasureTheory.IsStrongLebesguePoint`. -/
theorem isStrongLebesguePoint_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    IsStrongLebesguePoint f x =
      (∀ r : ℕ → Fin N → ℝ, (∀ j i, 0 < r j i) →
        (∀ i, Tendsto (fun j ↦ r j i) atTop (𝓝 0)) →
        (∀ j, IntegrableOn f (openBox x.ofLp (r j) : Set (EuclideanSpace ℝ (Fin N))) volume) ∧
          Tendsto
            (fun j ↦ ⨍ y in (openBox x.ofLp (r j) : Set (EuclideanSpace ℝ (Fin N))),
              |f y - f x| ∂volume)
            atTop (𝓝 0)) := by rfl

/-- Characterization of `MeasureTheory.IsStrongLebesguePoint` via box integrability and vanishing
mean oscillation. -/
@[simp, grind =]
theorem isStrongLebesguePoint_iff {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} :
    IsStrongLebesguePoint f x ↔
      ∀ r : ℕ → Fin N → ℝ, (∀ j i, 0 < r j i) →
        (∀ i, Tendsto (fun j ↦ r j i) atTop (𝓝 0)) →
        (∀ j, IntegrableOn f (openBox x.ofLp (r j) : Set (EuclideanSpace ℝ (Fin N))) volume) ∧
          Tendsto
            (fun j ↦ ⨍ y in (openBox x.ofLp (r j) : Set (EuclideanSpace ℝ (Fin N))),
              |f y - f x| ∂volume)
            atTop (𝓝 0) := by rfl

private lemma setAverage_abs_nonneg {N : ℕ} (s : Set (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N) → ℝ) :
    0 ≤ ⨍ y in s, |g y| ∂volume := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ ↦ abs_nonneg _)

/-- At a strong Lebesgue point `x`, open-box averages along any shrinking sequence of positive
half-sidelengths converge to `f x`. -/
theorem IsStrongLebesguePoint.tendsto_setAverage {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : IsStrongLebesguePoint f x) {r : ℕ → Fin N → ℝ}
    (hr_pos : ∀ j i, 0 < r j i) (hr_zero : ∀ i, Tendsto (fun j ↦ r j i) atTop (𝓝 0)) :
    Tendsto
      (fun j ↦ ⨍ y in (openBox x.ofLp (r j) : Set (EuclideanSpace ℝ (Fin N))), f y ∂volume)
      atTop (𝓝 (f x)) := by
  obtain ⟨hint, hosc⟩ := isStrongLebesguePoint_iff.mp hx r hr_pos hr_zero
  rw [Metric.tendsto_nhds] at hosc ⊢
  intro ε hε
  filter_upwards [hosc ε hε] with j hj
  let B : Set (EuclideanSpace ℝ (Fin N)) := openBox x.ofLp (r j)
  have hintB : IntegrableOn f B volume := hint j
  have hvol0 : volume B ≠ 0 := (volume_openBox_pos (hr_pos j)).ne'
  have hvol_top : volume B ≠ ⊤ := (volume_openBox_lt_top x.ofLp (r j)).ne
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ f x) B volume :=
    integrableOn_const hvol_top
  have hsub_eq : (⨍ y in B, f y ∂volume) - f x = ⨍ y in B, (f y - f x) ∂volume := by
    rw [setAverage_fun_sub hintB hconst, setAverage_const hvol0 hvol_top (f x)]
  have hle : |(⨍ y in B, f y ∂volume) - f x| ≤ ⨍ y in B, |f y - f x| ∂volume := by
    rw [hsub_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ f y - f x))
      (inv_nonneg.mpr measureReal_nonneg)
  rw [Real.dist_eq]
  change dist (⨍ y in B, |f y - f x| ∂volume) 0 < ε at hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setAverage_abs_nonneg B (fun y ↦ f y - f x))] at hj
  exact hle.trans_lt hj

/-- Every continuous function `φ : EuclideanSpace ℝ (Fin N) → ℝ` has every point as a strong
Lebesgue point. -/
theorem Continuous.isStrongLebesguePoint {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : Continuous φ) (x : EuclideanSpace ℝ (Fin N)) :
    IsStrongLebesguePoint φ x := by
  rw [isStrongLebesguePoint_iff]
  intro r hr_pos hr_zero
  refine ⟨fun j ↦ ?_, ?_⟩
  · exact (hφ.continuousOn.integrableOn_compact
      (isBounded_openBox x.ofLp (r j)).isCompact_closure).mono_set subset_closure
  · rcases N with _ | n
    · have hzero : (fun j ↦ ⨍ y in (openBox x.ofLp (r j) : Set (EuclideanSpace ℝ (Fin 0))),
          |φ y - φ x| ∂volume) = fun _ ↦ 0 := by
        ext j
        have hsub : ∀ y : EuclideanSpace ℝ (Fin 0), |φ y - φ x| = 0 := fun y ↦ by
          rw [Subsingleton.elim y x, sub_self, abs_zero]
        simp [hsub]
      rw [hzero]
      exact tendsto_const_nhds
    · have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hφ x (ε / 2) (half_pos hε)
      let δ' : ℝ := δ / (Real.sqrt (n + 1 : ℝ) + 1)
      have hδ'_pos : 0 < δ' := by
        have : 0 < Real.sqrt (n + 1 : ℝ) + 1 := by positivity
        exact div_pos hδ_pos this
      have hev : ∀ᶠ j in atTop, ∀ i : Fin (n + 1), r j i < δ' :=
        Filter.eventually_all.mpr fun i ↦ (hr_zero i).eventually (gt_mem_nhds hδ'_pos)
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hev
      refine ⟨J, fun j hj ↦ ?_⟩
      let B : Set (EuclideanSpace ℝ (Fin (n + 1))) := openBox x.ofLp (r j)
      have hvol0 : volume B ≠ 0 := (volume_openBox_pos (hr_pos j)).ne'
      have hvol_top : volume B ≠ ⊤ := (volume_openBox_lt_top x.ofLp (r j)).ne
      have hsub_ball : B ⊆ Metric.ball x δ := by
        refine (openBox_subset_ball (fun i ↦ (hJ j hj i).le)).trans ?_
        rw [WithLp.toLp_ofLp]
        refine Metric.ball_subset_ball ?_
        have h1 : 0 < Real.sqrt (n + 1 : ℝ) + 1 := by positivity
        have hlt : Real.sqrt (n + 1 : ℝ) < Real.sqrt (n + 1 : ℝ) + 1 := lt_add_one _
        calc Real.sqrt ↑(n + 1) * δ'
            = δ * (Real.sqrt (n + 1 : ℝ) / (Real.sqrt (n + 1 : ℝ) + 1)) := by
              simp [δ', mul_div_left_comm]
          _ ≤ δ * 1 := by
              gcongr
              exact (div_lt_one h1).mpr hlt |>.le
          _ = δ := mul_one δ
      have hint_osc : IntegrableOn (fun y ↦ |φ y - φ x|) B volume :=
        (((hφ.sub continuous_const).abs).continuousOn.integrableOn_compact
          (isBounded_openBox x.ofLp (r j)).isCompact_closure).mono_set subset_closure
      have hle : ⨍ y in B, |φ y - φ x| ∂volume ≤ ε / 2 := by
        calc ⨍ y in B, |φ y - φ x| ∂volume
            = (volume.real B)⁻¹ * ∫ y in B, |φ y - φ x| ∂volume := by
              rw [setAverage_eq, smul_eq_mul]
          _ ≤ (volume.real B)⁻¹ * ∫ _ in B, (ε / 2) ∂volume := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
              refine setIntegral_mono_on hint_osc (integrableOn_const hvol_top)
                (openBox x.ofLp (r j)).isOpen.measurableSet fun y hy ↦ ?_
              exact (Real.dist_eq (φ y) (φ x) ▸ hδ y (hsub_ball hy)).le
          _ = ⨍ _ in B, (ε / 2) ∂volume := by rw [setAverage_eq, smul_eq_mul]
          _ = ε / 2 := setAverage_const hvol0 hvol_top (ε / 2)
      change dist (⨍ y in B, |φ y - φ x| ∂volume) 0 < ε
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (setAverage_abs_nonneg B (fun y ↦ φ y - φ x))]
      exact hle.trans_lt (half_lt_self hε)

/-- Almost-everywhere invariance of `MeasureTheory.IsStrongLebesguePoint` under Lebesgue
almost-everywhere equality. -/
theorem ae_isStrongLebesguePoint_congr {N : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : f₁ =ᵐ[volume] f₂) :
    (∀ᵐ x ∂volume, IsStrongLebesguePoint f₁ x) ↔
      (∀ᵐ x ∂volume, IsStrongLebesguePoint f₂ x) := by
  have imp : ∀ {u v : EuclideanSpace ℝ (Fin N) → ℝ}, u =ᵐ[volume] v →
      (∀ᵐ x ∂volume, IsStrongLebesguePoint u x) →
      (∀ᵐ x ∂volume, IsStrongLebesguePoint v x) := by
    intro u v huv hu
    filter_upwards [hu, huv] with x hx hxeq
    rw [isStrongLebesguePoint_iff] at hx ⊢
    intro r hr_pos hr_zero
    obtain ⟨hint, hosc⟩ := hx r hr_pos hr_zero
    refine ⟨fun j ↦ (hint j).congr (ae_restrict_of_ae huv), ?_⟩
    have heq : (fun j ↦ ⨍ y in (openBox x.ofLp (r j) : Set (EuclideanSpace ℝ (Fin N))),
        |v y - v x| ∂volume) =
        fun j ↦ ⨍ y in (openBox x.ofLp (r j) : Set (EuclideanSpace ℝ (Fin N))),
          |u y - u x| ∂volume := by
      ext j
      refine setAverage_congr_fun (openBox x.ofLp (r j)).isOpen.measurableSet ?_
      filter_upwards [huv] with y hy _
      rw [hy, hxeq]
    rwa [heq]
  exact ⟨imp h, imp h.symm⟩

/-- **Jessen–Marcinkiewicz–Zygmund Strong Differentiation Theorem in $L^p(\mathbb{R}^N)$**
($1 < p < \infty$): for every $f \in L^p(\mathbb{R}^N)$, Lebesgue-almost every point
$x \in \mathbb{R}^N$ is a strong Lebesgue point of $f$. -/
theorem ae_isStrongLebesguePoint_of_memLp {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {p : ℝ} (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∀ᵐ x ∂volume, IsStrongLebesguePoint f x := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_one_lt : 1 < q := ENNReal.one_lt_ofReal.mpr hp
  have hq_one_le : 1 ≤ q := hq_one_lt.le
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq_one_lt).ne'
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  let f₀ : EuclideanSpace ℝ (Fin N) → ℝ := hf.aestronglyMeasurable.mk f
  have hf_eq : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  rw [ae_isStrongLebesguePoint_congr hf_eq]
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_lp : MemLp f₀ q volume := hf.ae_eq hf_eq
  have hex : ∀ m : ℕ, ∃ φ : EuclideanSpace ℝ (Fin N) →ᵇ ℝ,
      eLpNorm (f₀ - (φ : EuclideanSpace ℝ (Fin N) → ℝ)) q volume ≤ ((2 : ℝ≥0∞) ^ m)⁻¹ ∧
      MemLp (φ : EuclideanSpace ℝ (Fin N) → ℝ) q volume := fun m ↦
    hf₀_lp.exists_boundedContinuous_eLpNorm_sub_le hq_top
      (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
  choose φ hφ_err _ using hex
  let g : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun m y ↦ ‖f₀ y - φ m y‖ₑ
  have hg_meas : ∀ m : ℕ, Measurable (g m) := fun m ↦
    (hf₀_meas.sub (φ m).continuous.measurable).eNorm
  have hg_lint : ∀ m : ℕ, ∫⁻ x, g m x ^ p ∂volume ≤ (((2 : ℝ≥0∞) ^ m)⁻¹) ^ p := by
    intro m
    have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := volume) hq0 hq_top
      (hf₀_meas.sub (φ m).continuous.measurable).aestronglyMeasurable
    have htoReal : q.toReal = p := ENNReal.toReal_ofReal hp_pos.le
    rw [htoReal] at heq
    have hpow := ENNReal.rpow_le_rpow (hφ_err m) hp_pos.le
    rwa [heq, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one] at hpow
  have hae_small : ∀ k : ℕ, ∀ᵐ x ∂volume,
      ∃ m : ℕ, strongMaximalIter (g m) x ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ∧
        g m x ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k
    let δ : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
    have hδ0 : δ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (k + 1))
    have hδ_top : δ ≠ ⊤ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    have hδp0 : δ ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hδ0) hδ_top).ne'
    rw [ae_iff]
    let Bad : Set (EuclideanSpace ℝ (Fin N)) :=
      {x | ¬ ∃ m : ℕ, strongMaximalIter (g m) x ≤ δ ∧ g m x ≤ δ}
    change volume Bad = 0
    have hbound : ∀ m : ℕ,
        δ ^ p * volume Bad ≤
          (strongMaximalConst N p + 1) * (((2 : ℝ≥0∞) ^ m)⁻¹) ^ p := by
      intro m
      have hsub : Bad ⊆ {x | δ ≤ strongMaximalIter (g m) x} ∪ {x | δ ≤ g m x} := by
        intro x hx
        simp only [Bad, Set.mem_ofPred_eq, not_exists, not_and_or, not_le] at hx
        exact (hx m).imp le_of_lt le_of_lt
      have hSM_markov : δ ^ p * volume {x | δ ≤ strongMaximalIter (g m) x} ≤
          strongMaximalConst N p * ∫⁻ x, g m x ^ p ∂volume := by
        have hset : {x | δ ≤ strongMaximalIter (g m) x} ⊆
            {x | δ ^ p ≤ strongMaximalIter (g m) x ^ p} := fun x hx ↦
          ENNReal.rpow_le_rpow hx hp_pos.le
        exact (mul_le_mul_right (measure_mono hset) _).trans
          ((mul_meas_ge_le_lintegral₀
            ((measurable_strongMaximalIter (hg_meas m)).pow_const p).aemeasurable
            (δ ^ p)).trans (lintegral_rpow_strongMaximalIter_le (hg_meas m) hp))
      have hg_markov : δ ^ p * volume {x | δ ≤ g m x} ≤ ∫⁻ x, g m x ^ p ∂volume := by
        have hset : {x | δ ≤ g m x} ⊆ {x | δ ^ p ≤ g m x ^ p} := fun x hx ↦
          ENNReal.rpow_le_rpow hx hp_pos.le
        exact (mul_le_mul_right (measure_mono hset) _).trans
          (mul_meas_ge_le_lintegral₀ ((hg_meas m).pow_const p).aemeasurable (δ ^ p))
      calc δ ^ p * volume Bad
          ≤ δ ^ p * (volume {x | δ ≤ strongMaximalIter (g m) x} + volume {x | δ ≤ g m x}) :=
            mul_le_mul_right ((measure_mono hsub).trans (measure_union_le _ _)) _
        _ = δ ^ p * volume {x | δ ≤ strongMaximalIter (g m) x} +
              δ ^ p * volume {x | δ ≤ g m x} := mul_add _ _ _
        _ ≤ strongMaximalConst N p * ∫⁻ x, g m x ^ p ∂volume + ∫⁻ x, g m x ^ p ∂volume :=
            add_le_add hSM_markov hg_markov
        _ = (strongMaximalConst N p + 1) * ∫⁻ x, g m x ^ p ∂volume := by rw [add_mul, one_mul]
        _ ≤ (strongMaximalConst N p + 1) * (((2 : ℝ≥0∞) ^ m)⁻¹) ^ p :=
            mul_le_mul_right (hg_lint m) _
    have htend : Tendsto (fun m : ℕ ↦
        (strongMaximalConst N p + 1) * (((2 : ℝ≥0∞) ^ m)⁻¹) ^ p) atTop (𝓝 0) := by
      have hbase_lt : ((2 : ℝ≥0∞)⁻¹) ^ p < 1 := by
        have hlt : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
        simpa using ENNReal.rpow_lt_rpow hlt hp_pos
      have heq_pow : ∀ m : ℕ, (((2 : ℝ≥0∞) ^ m)⁻¹) ^ p = (((2 : ℝ≥0∞)⁻¹) ^ p) ^ m := fun m ↦ by
        rw [ENNReal.inv_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          mul_comm (m : ℝ) p, ENNReal.rpow_mul, ENNReal.rpow_natCast]
      simp_rw [heq_pow]
      rw [← mul_zero (strongMaximalConst N p + 1)]
      exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hbase_lt)
        (.inr (ENNReal.add_ne_top.mpr ⟨(strongMaximalConst_lt_top N p).ne, ENNReal.one_ne_top⟩))
    have hprod_zero : δ ^ p * volume Bad = 0 :=
      le_antisymm (ge_of_tendsto' htend hbound) zero_le
    exact (mul_eq_zero.mp hprod_zero).resolve_left hδp0
  filter_upwards [ae_all_iff.mpr hae_small] with x hx
  rw [isStrongLebesguePoint_iff]
  intro r hr_pos hr_zero
  have hint_f₀ : ∀ j : ℕ,
      IntegrableOn f₀ (openBox x.ofLp (r j) : Set (EuclideanSpace ℝ (Fin N))) volume := by
    intro j
    have : IsFiniteMeasure
        (volume.restrict (openBox x.ofLp (r j) : Set (EuclideanSpace ℝ (Fin N)))) :=
      isFiniteMeasure_restrict.mpr (volume_openBox_lt_top x.ofLp (r j)).ne
    exact (hf₀_lp.restrict _).integrable hq_one_le
  refine ⟨hint_f₀, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
  have hk_lt : ((k + 1 : ℕ) : ℝ)⁻¹ < ε / 3 := by
    have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [inv_lt_comm₀ hk_pos (by positivity), show (ε / 3)⁻¹ = 3 / ε by field_simp]
    exact hk.trans (by push_cast; linarith)
  obtain ⟨m, hM_le, hpt_le⟩ := hx k
  have hk_enn : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  have hpt_real : |f₀ x - φ m x| ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
    have h1 : ENNReal.ofReal |f₀ x - φ m x| ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) := by
      simpa only [g, Real.eNorm_eq_ofReal_abs, hk_enn] using hpt_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  obtain ⟨hφ_int, hφ_osc⟩ :=
    isStrongLebesguePoint_iff.mp ((φ m).continuous.isStrongLebesguePoint x) r hr_pos hr_zero
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hφ_osc) (ε / 3) (by positivity)
  refine ⟨J, fun j hj ↦ ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin N)) := openBox x.ofLp (r j)
  have hvol0 : volume B ≠ 0 := (volume_openBox_pos (hr_pos j)).ne'
  have hvol_top : volume B ≠ ⊤ := (volume_openBox_lt_top x.ofLp (r j)).ne
  have hdiff_int : IntegrableOn (fun y ↦ f₀ y - φ m y) B volume := (hint_f₀ j).sub (hφ_int j)
  have havg_err : ⨍ y in B, |f₀ y - φ m y| ∂volume ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
    have henn : ENNReal.ofReal (⨍ y in B, |f₀ y - φ m y| ∂volume) ≤
        ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) := by
      have hconv := (TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hdiff_int).symm
      simp only [Real.norm_eq_abs] at hconv
      calc ENNReal.ofReal (⨍ y in B, |f₀ y - φ m y| ∂volume)
          = ⨍⁻ y in B, g m y ∂volume := hconv
        _ ≤ strongMaximalIter (g m) x :=
            setLAverage_openBox_le_strongMaximalIter (hg_meas m) x (hr_pos j)
        _ ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) := by rwa [← hk_enn]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn
  have hj' := hJ j hj
  change dist (⨍ y in B, |φ m y - φ m x| ∂volume) 0 < ε / 3 at hj'
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setAverage_abs_nonneg B (fun y ↦ φ m y - φ m x))] at hj'
  have htri_int : ⨍ y in B, |f₀ y - f₀ x| ∂volume ≤
      (⨍ y in B, |f₀ y - φ m y| ∂volume) + (⨍ y in B, |φ m y - φ m x| ∂volume) +
        |f₀ x - φ m x| := by
    let u₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ |f₀ z - φ m z|
    let u₂ : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ |φ m z - φ m x|
    let u₃ : EuclideanSpace ℝ (Fin N) → ℝ := fun _ ↦ |f₀ x - φ m x|
    have hi1 : IntegrableOn u₁ B volume := hdiff_int.norm
    have hi2 : IntegrableOn u₂ B volume :=
      ((hφ_int j).sub (integrableOn_const hvol_top)).norm
    have hi3 : IntegrableOn u₃ B volume := integrableOn_const hvol_top
    have hi_lhs : IntegrableOn (fun y ↦ |f₀ y - f₀ x|) B volume :=
      ((hint_f₀ j).sub (integrableOn_const hvol_top)).norm
    calc ⨍ y in B, |f₀ y - f₀ x| ∂volume
        = (volume.real B)⁻¹ * ∫ y in B, |f₀ y - f₀ x| ∂volume := by
          rw [setAverage_eq, smul_eq_mul]
      _ ≤ (volume.real B)⁻¹ * ∫ y in B, (u₁ + u₂ + u₃) y ∂volume := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
          refine setIntegral_mono_on hi_lhs ((hi1.add hi2).add hi3)
            (openBox x.ofLp (r j)).isOpen.measurableSet fun y _ ↦ ?_
          simp only [Pi.add_apply, u₁, u₂, u₃]
          have htri1 := abs_add_le (f₀ y - φ m y) (φ m y - f₀ x)
          have htri2 := abs_add_le (φ m y - φ m x) (φ m x - f₀ x)
          rw [show f₀ y - φ m y + (φ m y - f₀ x) = f₀ y - f₀ x by ring] at htri1
          rw [show φ m y - φ m x + (φ m x - f₀ x) = φ m y - f₀ x by ring,
            abs_sub_comm (φ m x) (f₀ x)] at htri2
          linarith
      _ = (⨍ y in B, u₁ y ∂volume) + (⨍ y in B, u₂ y ∂volume) +
            (⨍ y in B, u₃ y ∂volume) := by
          rw [← smul_eq_mul, ← setAverage_eq, setAverage_add (hi1.add hi2) hi3,
            setAverage_add hi1 hi2]
      _ = (⨍ y in B, |f₀ y - φ m y| ∂volume) + (⨍ y in B, |φ m y - φ m x| ∂volume) +
            |f₀ x - φ m x| := by
          simp only [u₁, u₂, u₃, setAverage_const hvol0 hvol_top]
  change dist (⨍ y in B, |f₀ y - f₀ x| ∂volume) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setAverage_abs_nonneg B (fun y ↦ f₀ y - f₀ x))]
  linarith

/-- If $g \in L^p(\mathbb{R}^N)$ ($1 < p < \infty$) and at every point $x \in S$ there exists a
sequence of shrinking open boxes centered at $x$ along which the box averages of $g$ tend to $0$,
then $g = 0$ almost everywhere on $S$. -/
theorem ae_eq_zero_of_tendsto_setAverage_openBox_zero {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {p : ℝ} (hp : 1 < p)
    (hg : MemLp g (ENNReal.ofReal p) volume) {S : Set (EuclideanSpace ℝ (Fin N))}
    (havg : ∀ x ∈ S, ∃ r : ℕ → Fin N → ℝ, (∀ j i, 0 < r j i) ∧
      (∀ i, Tendsto (fun j ↦ r j i) atTop (𝓝 0)) ∧
      Tendsto (fun j ↦ ⨍ y in (openBox x.ofLp (r j) : Set (EuclideanSpace ℝ (Fin N))),
        g y ∂volume) atTop (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict S, g x = 0 := by
  let g₀ : EuclideanSpace ℝ (Fin N) → ℝ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ x ∂volume, g x = g₀ x ∧ IsStrongLebesguePoint g x :=
    hg.aestronglyMeasurable.ae_eq_mk.and (ae_isStrongLebesguePoint_of_memLp hp hg)
  obtain ⟨Z, hZ_sub, hZ_meas, hZ_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  let T : Set (EuclideanSpace ℝ (Fin N)) := {x | g₀ x ≠ 0} ∪ Z
  have hT_meas : MeasurableSet T :=
    (hg₀_meas (isOpen_ne.measurableSet)).union hZ_meas
  have hsub : {x | g x ≠ 0} ⊆ T := by
    intro x hx
    by_cases hxZ : x ∈ Z
    · exact Or.inr hxZ
    · left
      have hx_good : g x = g₀ x ∧ IsStrongLebesguePoint g x :=
        by_contra fun hnot ↦ hxZ (hZ_sub hnot)
      rw [Set.mem_ofPred_eq, ← hx_good.1]
      exact hx
  have hTS : T ∩ S ⊆ Z := by
    rintro x ⟨hxT, hxS⟩
    rcases hxT with hx0 | hxZ
    · by_contra hxZ
      have hx_good : g x = g₀ x ∧ IsStrongLebesguePoint g x :=
        by_contra fun hnot ↦ hxZ (hZ_sub hnot)
      obtain ⟨r, hr_pos, hr_zero, htend0⟩ := havg x hxS
      have htendg := hx_good.2.tendsto_setAverage hr_pos hr_zero
      have hgx : g x = 0 := tendsto_nhds_unique htendg htend0
      exact hx0 (hx_good.1 ▸ hgx)
    · exact hxZ
  rw [ae_iff]
  exact measure_mono_null hsub <| by
    rw [Measure.restrict_apply hT_meas]
    exact measure_mono_null hTS hZ_zero

/-- If $g \in L^p(\mathbb{R}^N)$ ($1 < p < \infty$) and at every point $x \in S$ there exists a
sequence of shrinking open boxes centered at $x$ along which the box averages of $g$ tend to $0$,
then $g \le 0$ almost everywhere on $S$. -/
theorem ae_le_zero_of_tendsto_setAverage_openBox_zero {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {p : ℝ} (hp : 1 < p)
    (hg : MemLp g (ENNReal.ofReal p) volume) {S : Set (EuclideanSpace ℝ (Fin N))}
    (havg : ∀ x ∈ S, ∃ r : ℕ → Fin N → ℝ, (∀ j i, 0 < r j i) ∧
      (∀ i, Tendsto (fun j ↦ r j i) atTop (𝓝 0)) ∧
      Tendsto (fun j ↦ ⨍ y in (openBox x.ofLp (r j) : Set (EuclideanSpace ℝ (Fin N))),
        g y ∂volume) atTop (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict S, g x ≤ 0 :=
  (ae_eq_zero_of_tendsto_setAverage_openBox_zero hp hg havg).mono fun _ hx ↦ hx.le

end MeasureTheory
