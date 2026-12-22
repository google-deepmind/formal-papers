module

public import PaperLib.Geometry.SubRiemannian.CarnotDrift
public import PaperLib.Geometry.SubRiemannian.CarnotHom

import PaperLib.Geometry.SubRiemannian.CarnotHaarMeasure
import PaperLib.Geometry.SubRiemannian.CarnotNilpotency
import PaperLib.Geometry.SubRiemannian.CurvePansuRademacher
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lusin

/-!
# Pansu's Rademacher Differentiation Theorem on Carnot Groups

This module proves Pansu's Rademacher differentiation theorem for arbitrary Lipschitz maps between
stratified Carnot groups (`CarnotGroup`), together with Carnot-homomorphism and Euclidean
differentiability recovery witnesses, under standard Lean axioms.

## Main declarations

- `CarnotGroup.ae_pansuDifferentiableWithinAt_of_lipschitzWith`: Haar-almost-everywhere Pansu
  differentiability of Lipschitz maps `f : G₁ → G₂` between arbitrary Carnot groups.
- `CarnotGroup.pansuDifferentiableWithinAt_carnotHom`, `CarnotGroup.carnotHomOfCLM`,
  `CarnotGroup.hasPansuDerivWithinAt_euclidean_iff_hasFDerivAt`: base recovery witnesses on Carnot
  homomorphisms and Euclidean spaces.

## References

* Gareth Speight, Scott Zimmerman, *Directional Pliability, Whitney Extension, and Lusin
  Approximation for Curves in Carnot Groups*, arXiv:2505.14678 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace

namespace CarnotGroup

section PansuRademacherMain

section PansuProof

variable {G₁ G₂ : Type*}
  [Group G₁] [MetricSpace G₁] [IsTopologicalGroup G₁]
  [MeasurableSpace G₁] [BorelSpace G₁] [CarnotGroup G₁]
  [Group G₂] [MetricSpace G₂] [IsTopologicalGroup G₂]
  [MeasurableSpace G₂] [BorelSpace G₂] [CarnotGroup G₂]

/-- Discrete horizontal difference quotient along `v` at scale `(n + 1)⁻¹`. -/
private noncomputable def dirSlope (f : G₁ → G₂) (v : EuclideanSpace ℝ (Fin (horDim G₁)))
    (n : ℕ) (y : G₁) : EuclideanSpace ℝ (Fin (horDim G₂)) :=
  ((n : ℝ) + 1) • (piOne (f (y * horizontalEmbed (((n : ℝ) + 1)⁻¹ • v))) - piOne (f y))

/-- Pointwise limit of `dirSlope f v n y` as `n → ∞` via `limUnder`. -/
private noncomputable def dirLim (f : G₁ → G₂) (v : EuclideanSpace ℝ (Fin (horDim G₁)))
    (y : G₁) : EuclideanSpace ℝ (Fin (horDim G₂)) :=
  limUnder atTop (fun n ↦ dirSlope f v n y)

private theorem measurable_dirLim {f : G₁ → G₂} (hf : Continuous f)
    (v : EuclideanSpace ℝ (Fin (horDim G₁))) : Measurable (dirLim f v) := by
  have hsm : ∀ n : ℕ, StronglyMeasurable (dirSlope f v n) := fun n ↦ by
    have hc : Continuous (dirSlope f v n) :=
      (continuous_const_smul ((n : ℝ) + 1)).comp
        (continuous_sub.comp ((continuous_piOne.comp (hf.comp (continuous_mul_const _))).prodMk
          (continuous_piOne.comp hf)))
    exact hc.stronglyMeasurable
  exact (StronglyMeasurable.limUnder hsm).measurable

/-- Set of points `y : G₁` where `τ ↦ f (y * horizontalEmbed (τ • v))` has two-sided curve Pansu
derivative `dirLim f v y` at `τ = 0`. -/
private def dirGoodSet (f : G₁ → G₂) (v : EuclideanSpace ℝ (Fin (horDim G₁))) : Set G₁ :=
  {y | HasCurvePansuDerivWithinAt (fun τ ↦ f (y * horizontalEmbed (τ • v)))
    (dirLim f v y) Set.univ 0}

private theorem measurableSet_dirGoodSet {f : G₁ → G₂} (hf : Continuous f)
    (v : EuclideanSpace ℝ (Fin (horDim G₁))) : MeasurableSet (dirGoodSet f v) := by
  let rem : ℝ → G₁ → ℝ := fun τ y ↦
    dist ((f y)⁻¹ * f (y * horizontalEmbed (τ • v)))
      (horizontalEmbed (τ • dirLim f v y)) / |τ|
  have hrem_meas : ∀ τ : ℝ, Measurable (rem τ) := fun τ ↦ by
    refine Measurable.div ?_ measurable_const
    exact (((continuous_inv.comp hf).mul (hf.comp (continuous_mul_const _))).measurable).dist
      (continuous_horizontalEmbed.measurable.comp
        ((measurable_dirLim hf v).const_smul τ))
  let S : Set G₁ := ⋂ m : ℕ, ⋃ N : ℕ, ⋂ q : {q : ℚ // q ≠ 0},
    ⋂ (_ : |(q.val : ℝ)| < ((N : ℝ) + 1)⁻¹), {y | rem (q.val : ℝ) y ≤ ((m : ℝ) + 1)⁻¹}
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (hrem_meas (q.val : ℝ)) measurable_const
  suffices h_eq : dirGoodSet f v = S by rwa [h_eq]
  ext y
  simp only [dirGoodSet, S, mem_ofPred_eq, hasCurvePansuDerivWithinAt_def, Metric.tendsto_nhds,
    sub_zero, Real.dist_eq, zero_smul, horizontalEmbed_zero, mul_one, mem_iInter, mem_iUnion]
  constructor
  · intro hy m
    have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := eventually_nhdsWithin_iff.mp (hy (((m : ℝ) + 1)⁻¹) hm_pos) |>
      Metric.eventually_nhds_iff.mp
    obtain ⟨N, hN_gt⟩ := exists_nat_gt δ⁻¹
    have hN_le : ((N : ℝ) + 1)⁻¹ ≤ δ := by
      rw [inv_le_comm₀ (by positivity) hδ_pos]
      linarith
    refine ⟨N, fun q hq ↦ ?_⟩
    have hq_ne : (q.val : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr q.property
    have hlt := hδ (y := (q.val : ℝ))
      (by rw [Real.dist_eq, sub_zero]; exact hq.trans_le hN_le) ⟨trivial, hq_ne⟩
    have hnn : 0 ≤ rem (q.val : ℝ) y := div_nonneg dist_nonneg (abs_nonneg _)
    dsimp only [rem]
    rw [abs_of_nonneg hnn] at hlt
    exact hlt.le
  · intro hy ε hε
    obtain ⟨m, hm_gt⟩ := exists_nat_gt ε⁻¹
    have hm_lt : ((m : ℝ) + 1)⁻¹ < ε := by
      rw [inv_lt_comm₀ (by positivity) hε]
      linarith
    obtain ⟨N, hN⟩ := hy m
    let δ : ℝ := ((N : ℝ) + 1)⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun {τ} hτ_dist ⟨_, hτ_ne⟩ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hτ_dist
    have hnn : 0 ≤ rem τ y := div_nonneg dist_nonneg (abs_nonneg _)
    change |rem τ y| < ε
    rw [abs_of_nonneg hnn]
    suffices hle : rem τ y ≤ ((m : ℝ) + 1)⁻¹ from hle.trans_lt hm_lt
    have hψ_cont : ContinuousAt (fun s ↦ rem s y) τ := by
      refine ContinuousAt.div ?_ (continuous_abs.continuousAt) (abs_ne_zero.mpr hτ_ne)
      exact ((continuous_const.mul (hf.comp (continuous_const.mul
        (continuous_horizontalEmbed.comp (continuous_id.smul continuous_const))))).dist
        (continuous_horizontalEmbed.comp (continuous_id.smul continuous_const))).continuousAt
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hψ_cont η hη
    rcases lt_or_gt_of_ne hτ_ne with hneg | hpos
    · have hτ_gt : -δ < τ := by rw [abs_of_neg hneg] at hτ_dist; linarith
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show max (-δ) (τ - δ₁) < min 0 (τ + δ₁) by
        exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
      have hq_neg : (q : ℝ) < 0 := hq_hi.trans_le (min_le_left _ _)
      have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_neg
      have hq_abs : |(q : ℝ)| < δ := by
        rw [abs_of_neg hq_neg]
        have := lt_of_le_of_lt (le_max_left _ _) hq_lo; linarith
      have hq_close : dist (q : ℝ) τ < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hq_lo],
          by linarith [hq_hi.trans_le (min_le_right _ _)]⟩
      have hclose := hδ₁ hq_close
      rw [Real.dist_eq] at hclose
      have hq_bd := hN ⟨q, hq_ne⟩ hq_abs
      linarith [(abs_lt.mp hclose).1]
    · have hτ_lt : τ < δ := by rw [abs_of_pos hpos] at hτ_dist; exact hτ_dist
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show max 0 (τ - δ₁) < min δ (τ + δ₁) by
        exact max_lt (lt_min hδ_pos (by linarith)) (lt_min (by linarith) (by linarith)))
      have hq_pos : 0 < (q : ℝ) := (le_max_left 0 (τ - δ₁)).trans_lt hq_lo
      have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_pos
      have hq_abs : |(q : ℝ)| < δ := by
        rw [abs_of_pos hq_pos]
        exact hq_hi.trans_le (min_le_left _ _)
      have hq_close : dist (q : ℝ) τ < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hq_lo],
          by linarith [hq_hi.trans_le (min_le_right _ _)]⟩
      have hclose := hδ₁ hq_close
      rw [Real.dist_eq] at hclose
      have hq_bd := hN ⟨q, hq_ne⟩ hq_abs
      linarith [(abs_lt.mp hclose).1]

private theorem ae_mem_dirGoodSet {K : ℝ≥0} {f : G₁ → G₂} (hf : LipschitzWith K f)
    (v : EuclideanSpace ℝ (Fin (horDim G₁))) :
    ∀ᵐ y ∂(HomogeneousGroup.haarMeasure G₁), y ∈ dirGoodSet f v := by
  let μ := HomogeneousGroup.haarMeasure G₁
  have hgood_meas : MeasurableSet (dirGoodSet f v) := measurableSet_dirGoodSet hf.continuous v
  have hfib : ∀ x : G₁, ∀ᵐ t ∂(volume : Measure ℝ),
      x * horizontalEmbed (t • v) ∈ dirGoodSet f v := fun x ↦ by
    let φ : ℝ → G₂ := fun τ ↦ f (x * horizontalEmbed (τ • v))
    have hray_lip : LipschitzWith ‖v‖₊ (fun τ : ℝ ↦ x * horizontalEmbed (τ • v)) :=
      LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
        rw [dist_mul_left, dist_eq_homNorm, ← horizontalEmbed_neg, ← neg_smul,
          ← horizontalEmbed_add_smul, homNorm_horizontalEmbed, norm_smul, Real.norm_eq_abs,
          Real.dist_eq, show -t₁ + t₂ = -(t₁ - t₂) by ring, abs_neg, mul_comm, coe_nnNorm]
    have hφ_lip : LipschitzWith (K * ‖v‖₊) φ := hf.comp hray_lip
    filter_upwards [ae_hasCurvePansuDerivAt_of_lipschitzWith hφ_lip] with t ht
    let y : G₁ := x * horizontalEmbed (t • v)
    let w := deriv (piOne ∘ φ) t
    have hshift : HasCurvePansuDerivWithinAt (fun s ↦ f (y * horizontalEmbed (s • v)))
        w Set.univ 0 := by
      rw [hasCurvePansuDerivWithinAt_def] at ht ⊢
      have hmap : Tendsto (fun s : ℝ ↦ t + s) (𝓝[Set.univ \ {0}] 0) (𝓝[Set.univ \ {t}] t) := by
        rw [tendsto_nhdsWithin_iff]
        have htend : Tendsto (fun s : ℝ ↦ t + s) (𝓝 0) (𝓝 t) := by
          simpa only [add_zero] using (continuous_const_add t).tendsto (0 : ℝ)
        refine ⟨htend.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s ⟨_, hs⟩
        exact ⟨trivial, fun h ↦ hs (add_left_cancel (h.trans (add_zero t).symm))⟩
      refine (ht.comp hmap).congr fun s ↦ ?_
      dsimp only [Function.comp_apply, y]
      have h0 : x * horizontalEmbed (t • v) * horizontalEmbed ((0 : ℝ) • v) =
          x * horizontalEmbed (t • v) := by
        simp
      have h1 : x * horizontalEmbed (t • v) * horizontalEmbed (s • v) =
          x * horizontalEmbed ((t + s) • v) := by
        rw [mul_assoc, ← horizontalEmbed_add_smul]
      have h2 : t + s - t = s - 0 := by ring
      change dist ((φ t)⁻¹ * φ (t + s)) (horizontalEmbed ((t + s - t) • w)) / |t + s - t| =
        dist ((f (x * horizontalEmbed (t • v) * horizontalEmbed ((0 : ℝ) • v)))⁻¹ *
          f (x * horizontalEmbed (t • v) * horizontalEmbed (s • v)))
          (horizontalEmbed ((s - 0) • w)) / |s - 0|
      dsimp only [φ]
      rw [h0, h1, h2]
    have hpi_d := hshift.hasDerivWithinAt_piOne
    have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[Set.univ \ {0}] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        Eventually.of_forall fun n ↦ ⟨trivial, inv_ne_zero (by positivity)⟩⟩
    have hsl : Tendsto (fun n ↦ dirSlope f v n y) atTop (𝓝 w) := by
      refine ((hasDerivWithinAt_iff_tendsto_slope.mp hpi_d).comp hseq).congr fun n ↦ ?_
      simp [slope_def_module, dirSlope]
    have hlim_eq : dirLim f v y = w := hsl.limUnder_eq
    change HasCurvePansuDerivWithinAt (fun τ ↦ f (y * horizontalEmbed (τ • v)))
      (dirLim f v y) Set.univ 0
    rwa [hlim_eq]
  have hp_meas : MeasurableSet {p : G₁ × ℝ | p.1 * horizontalEmbed (p.2 • v) ∈ dirGoodSet f v} :=
    hgood_meas.preimage ((continuous_fst.mul (continuous_horizontalEmbed.comp
      (continuous_snd.smul continuous_const))).measurable)
  have hswap : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂μ,
      x * horizontalEmbed (t • v) ∈ dirGoodSet f v :=
    (Measure.ae_ae_comm hp_meas).mp (Eventually.of_forall hfib)
  obtain ⟨t₀, ht₀⟩ := hswap.exists
  rw [ae_iff] at ht₀ ⊢
  have hmp := measurePreserving_mul_right μ (horizontalEmbed (t₀ • v))
  have hpre := hmp.measure_preimage hgood_meas.compl.nullMeasurableSet
  exact hpre.symm.trans ht₀

private theorem norm_dirLim_le_of_mem_dirGoodSet {K : ℝ≥0} {f : G₁ → G₂} (hf : LipschitzWith K f)
    {v : EuclideanSpace ℝ (Fin (horDim G₁))} {y : G₁} (hy : y ∈ dirGoodSet f v) :
    ‖dirLim f v y‖ ≤ (K : ℝ) * ‖v‖ := by
  have hy' : HasCurvePansuDerivWithinAt (fun τ ↦ f (y * horizontalEmbed (τ • v)))
      (dirLim f v y) Set.univ 0 := hy
  have hpi_d := hy'.hasDerivWithinAt_piOne
  have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[Set.univ \ {0}] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall fun n ↦ ⟨trivial, inv_ne_zero (by positivity)⟩⟩
  have hsl : Tendsto (fun n ↦ dirSlope f v n y) atTop (𝓝 (dirLim f v y)) := by
    refine ((hasDerivWithinAt_iff_tendsto_slope.mp hpi_d).comp hseq).congr fun n ↦ ?_
    simp [slope_def_module, dirSlope]
  refine le_of_tendsto (continuous_norm.tendsto _ |>.comp hsl) (Eventually.of_forall fun n ↦ ?_)
  dsimp [dirSlope]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [norm_smul, Real.norm_of_nonneg hpos.le, ← dist_eq_norm]
  calc ((n : ℝ) + 1) * dist (piOne (f (y * horizontalEmbed (((n : ℝ) + 1)⁻¹ • v)))) (piOne (f y))
    _ ≤ ((n : ℝ) + 1) * ((K : ℝ) * dist (y * horizontalEmbed (((n : ℝ) + 1)⁻¹ • v)) y) := by
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        exact (lipschitzWith_piOne.dist_le_mul _ _).trans (by
          rw [NNReal.coe_one, one_mul]; exact hf.dist_le_mul _ _)
    _ = (K : ℝ) * ‖v‖ := by
        rw [show dist (y * horizontalEmbed (((n : ℝ) + 1)⁻¹ • v)) y =
          dist (y * horizontalEmbed (((n : ℝ) + 1)⁻¹ • v)) (y * 1) by rw [mul_one],
          dist_mul_left, dist_one_right, homNorm_horizontalEmbed, norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr hpos).le]
        field_simp [hpos.ne']

private theorem tendsto_pansuBlowup_pos_neg_of_mem_dirGoodSet {f : G₁ → G₂}
    {v : EuclideanSpace ℝ (Fin (horDim G₁))} {y : G₁} (hy : y ∈ dirGoodSet f v) :
    Tendsto (fun ρ ↦ pansuBlowup f y ρ (horizontalEmbed v)) (𝓝[>] 0)
        (𝓝 (horizontalEmbed (dirLim f v y))) ∧
      Tendsto (fun ρ ↦ pansuBlowup f y ρ (horizontalEmbed (-v))) (𝓝[>] 0)
        (𝓝 (horizontalEmbed (-dirLim f v y))) := by
  have hy' : HasCurvePansuDerivWithinAt (fun τ ↦ f (y * horizontalEmbed (τ • v)))
      (dirLim f v y) Set.univ 0 := hy
  constructor
  · have hlim := hy'.tendsto_dilation_Ioi
    have heq_nhds : 𝓝[Set.univ ∩ Ioi (0 : ℝ)] (0 : ℝ) = 𝓝[>] 0 := by simp
    rw [heq_nhds] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    rw [pansuBlowup_def, zero_smul, horizontalEmbed_zero, mul_one, sub_zero,
      horizontalEmbed_smul hρ.le]
  · have hneg_c : HasCurvePansuDerivWithinAt (fun τ ↦ f (y * horizontalEmbed (τ • (-v))))
        (-dirLim f v y) Set.univ 0 := by
      rw [hasCurvePansuDerivWithinAt_def] at hy' ⊢
      have hmap : Tendsto (fun τ : ℝ ↦ -τ) (𝓝[Set.univ \ {0}] 0) (𝓝[Set.univ \ {0}] 0) := by
        rw [tendsto_nhdsWithin_iff]
        have htend : Tendsto (fun τ : ℝ ↦ -τ) (𝓝 0) (𝓝 0) := by
          simpa using continuous_neg.tendsto (0 : ℝ)
        refine ⟨htend.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with τ ⟨_, hτ⟩
        exact ⟨trivial, neg_ne_zero.mpr hτ⟩
      refine (hy'.comp hmap).congr fun τ ↦ ?_
      dsimp [Function.comp_apply]
      simp only [sub_zero, zero_smul, neg_zero, abs_neg, smul_neg, neg_smul]
    have hlim := hneg_c.tendsto_dilation_Ioi
    have heq_nhds : 𝓝[Set.univ ∩ Ioi (0 : ℝ)] (0 : ℝ) = 𝓝[>] 0 := by simp
    rw [heq_nhds] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    rw [pansuBlowup_def, sub_zero, zero_smul, horizontalEmbed_zero, mul_one,
      ← horizontalEmbed_smul hρ.le, smul_neg]

/-- Single-step perturbation estimate comparing `pansuBlowup` at `g` and a nearby point `y`. -/
private theorem dist_pansuBlowup_step_le {K : ℝ≥0} {f : G₁ → G₂} (hf : LipschitzWith K f)
    {C_s C₁ C₂ : ℝ} (_hCs : 0 < C_s)
    (hC₁ : ∀ x ∈ closedBall (1 : G₁) (max C_s 1), ∀ z ∈ closedBall (1 : G₁) (max C_s 1),
      homNorm (z⁻¹ * x * z) ≤ C₁ * homNorm x ^ (1 / (step G₁ : ℝ)))
    (hC₂ : ∀ x ∈ closedBall (1 : G₂) (max ((K : ℝ) * C_s) (K : ℝ)),
      ∀ z ∈ closedBall (1 : G₂) (max ((K : ℝ) * C_s) (K : ℝ)),
      homNorm (z⁻¹ * x * z) ≤ C₂ * homNorm x ^ (1 / (step G₂ : ℝ)))
    (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂)
    {r δ : ℝ} (hr : 0 < r) (_hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {g y : G₁} (hyg : dist y g ≤ δ * r)
    {v : EuclideanSpace ℝ (Fin (horDim G₁))} (hv : ‖v‖ = 1)
    {w : EuclideanSpace ℝ (Fin (horDim G₂))}
    {s : ℝ} (hs : |s| ≤ C_s) :
    dist (pansuBlowup f g r (signedHorizontalStep s v)) (signedHorizontalStep s w) ≤
      (K : ℝ) * C₁ * δ ^ (1 / (step G₁ : ℝ)) +
        C₂ * ((K : ℝ) * δ) ^ (1 / (step G₂ : ℝ)) +
        dist (pansuBlowup f y r (signedHorizontalStep s v)) (signedHorizontalStep s w) := by
  let h : G₁ := signedHorizontalStep s v
  let A : G₂ := pansuBlowup f g r h
  let B : G₂ := pansuBlowup f y r h
  let a : G₂ := HomogeneousGroup.dilation r⁻¹ ((f g)⁻¹ * f y)
  let b : G₂ := HomogeneousGroup.dilation r⁻¹
    ((f (y * HomogeneousGroup.dilation r h))⁻¹ * f (g * HomogeneousGroup.dilation r h))
  have hAB : A = a * B * b := by
    dsimp [A, B, a, b]
    rw [pansuBlowup_def, pansuBlowup_def, ← HomogeneousGroup.dilation_mul (inv_pos.mpr hr),
      ← HomogeneousGroup.dilation_mul (inv_pos.mpr hr)]
    congr 1; group
  have ha_norm : homNorm a ≤ (K : ℝ) * δ := by
    dsimp [a]
    rw [homNorm_dilation (inv_pos.mpr hr).le, ← dist_eq_homNorm, dist_comm, inv_mul_le_iff₀ hr]
    calc dist (f y) (f g) ≤ (K : ℝ) * dist y g := hf.dist_le_mul y g
      _ ≤ (K : ℝ) * (δ * r) := mul_le_mul_of_nonneg_left hyg K.coe_nonneg
      _ = r * ((K : ℝ) * δ) := by ring
  have hB_norm : homNorm B ≤ (K : ℝ) * C_s := by
    refine (homNorm_pansuBlowup_le hf y hr h).trans ?_
    rw [homNorm_signedHorizontalStep, hv, mul_one]
    exact mul_le_mul_of_nonneg_left hs K.coe_nonneg
  let z : G₁ := HomogeneousGroup.dilation r⁻¹ (y⁻¹ * g)
  have hz_norm : homNorm z ≤ δ := by
    dsimp [z]
    rw [homNorm_dilation (inv_pos.mpr hr).le, ← dist_eq_homNorm, inv_mul_le_iff₀ hr, mul_comm]
    exact hyg
  have hb_norm : homNorm b ≤ (K : ℝ) * C₁ * δ ^ (1 / (step G₁ : ℝ)) := by
    dsimp [b]
    rw [homNorm_dilation (inv_pos.mpr hr).le, ← dist_eq_homNorm, inv_mul_le_iff₀ hr]
    have hrel : (y * HomogeneousGroup.dilation r h)⁻¹ * (g * HomogeneousGroup.dilation r h) =
        HomogeneousGroup.dilation r (h⁻¹ * z * h) := by
      dsimp [z]
      rw [HomogeneousGroup.dilation_mul hr, HomogeneousGroup.dilation_mul hr,
        HomogeneousGroup.dilation_inv hr, HomogeneousGroup.dilation_dilation_inv hr]
      group
    calc dist (f (y * HomogeneousGroup.dilation r h)) (f (g * HomogeneousGroup.dilation r h))
      _ ≤ (K : ℝ) * dist (y * HomogeneousGroup.dilation r h)
            (g * HomogeneousGroup.dilation r h) := hf.dist_le_mul _ _
      _ = (K : ℝ) * (r * homNorm (h⁻¹ * z * h)) := by
          rw [dist_eq_homNorm, hrel, homNorm_dilation hr.le]
      _ ≤ (K : ℝ) * (r * (C₁ * homNorm z ^ (1 / (step G₁ : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hr.le) K.coe_nonneg
          refine hC₁ z ?_ h ?_
          · rw [mem_closedBall, dist_one_right]; exact hz_norm.trans (hδ1.trans (le_max_right _ _))
          · rw [mem_closedBall, dist_one_right, homNorm_signedHorizontalStep, hv, mul_one]
            exact hs.trans (le_max_left _ _)
      _ ≤ r * ((K : ℝ) * C₁ * δ ^ (1 / (step G₁ : ℝ))) := by
          have hs1_pos : 0 ≤ 1 / (step G₁ : ℝ) :=
            one_div_nonneg.mpr (Nat.cast_nonneg _)
          have hpow := Real.rpow_le_rpow (homNorm_nonneg z) hz_norm hs1_pos
          have := mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (mul_nonneg hr.le K.coe_nonneg) hC₁_nn)
          linarith
  have hconj_B : homNorm (B⁻¹ * a * B) ≤ C₂ * ((K : ℝ) * δ) ^ (1 / (step G₂ : ℝ)) := by
    have h1 := hC₂ a (by
      rw [mem_closedBall, dist_one_right]
      exact (ha_norm.trans (mul_le_of_le_one_right K.coe_nonneg hδ1)).trans (le_max_right _ _)) B
      (by rw [mem_closedBall, dist_one_right]; exact hB_norm.trans (le_max_left _ _))
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC₂_nn)
    exact Real.rpow_le_rpow (homNorm_nonneg a) ha_norm (one_div_nonneg.mpr (Nat.cast_nonneg _))
  have hdAB : dist A B ≤ homNorm b + homNorm (B⁻¹ * a * B) := by
    rw [hAB]
    calc dist (a * B * b) B
      _ ≤ dist (a * B * b) (a * B) + dist (a * B) B := dist_triangle _ _ _
      _ = homNorm b + homNorm (B⁻¹ * a * B) := by
          congr 1
          · rw [show dist (a * B * b) (a * B) = dist (a * B * b) (a * B * 1) by rw [mul_one],
              dist_mul_left, dist_one_right]
          · rw [dist_comm, dist_eq_homNorm, mul_assoc]
  calc dist A (signedHorizontalStep s w)
    _ ≤ dist A B + dist B (signedHorizontalStep s w) := dist_triangle _ _ _
    _ ≤ (K : ℝ) * C₁ * δ ^ (1 / (step G₁ : ℝ)) +
          C₂ * ((K : ℝ) * δ) ^ (1 / (step G₂ : ℝ)) +
          dist B (signedHorizontalStep s w) := by linarith

/-- Scaling a two-sided unit-vector blow-up bound to `signedHorizontalStep s v` (`|s| ≤ C_s`). -/
private theorem dist_pansuBlowup_signedHorizontalStep_le (f : G₁ → G₂) (y : G₁)
    {r C_s ε₀ : ℝ} (hr : 0 < r) (hCs : 0 < C_s) (hε₀ : 0 ≤ ε₀)
    {v : EuclideanSpace ℝ (Fin (horDim G₁))} {w : EuclideanSpace ℝ (Fin (horDim G₂))}
    (hbd : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ C_s * r →
      dist (pansuBlowup f y ρ (horizontalEmbed v)) (horizontalEmbed w) ≤ ε₀ ∧
      dist (pansuBlowup f y ρ (horizontalEmbed (-v))) (horizontalEmbed (-w)) ≤ ε₀)
    {s : ℝ} (hs : |s| ≤ C_s) :
    dist (pansuBlowup f y r (signedHorizontalStep s v)) (signedHorizontalStep s w) ≤
      C_s * ε₀ := by
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · let t : ℝ := -s
    have ht_pos : 0 < t := neg_pos.mpr hneg
    have ht_le : t ≤ C_s := by dsimp [t]; rw [← abs_of_neg hneg]; exact hs
    have h1 : signedHorizontalStep s v = HomogeneousGroup.dilation t (horizontalEmbed (-v)) := by
      rw [signedHorizontalStep_def, show s • v = t • (-v) by dsimp [t]; simp,
        horizontalEmbed_smul ht_pos.le]
    have h2 : signedHorizontalStep s w = HomogeneousGroup.dilation t (horizontalEmbed (-w)) := by
      rw [signedHorizontalStep_def, show s • w = t • (-w) by dsimp [t]; simp,
        horizontalEmbed_smul ht_pos.le]
    rw [h1, h2, pansuBlowup_dilation f y hr ht_pos, dist_dilation ht_pos.le]
    exact mul_le_mul ht_le (hbd (mul_pos ht_pos hr)
      (mul_le_mul_of_nonneg_right ht_le hr.le)).2 dist_nonneg hCs.le
  · simp [mul_nonneg hCs.le hε₀]
  · have hs_le : s ≤ C_s := (le_abs_self s).trans hs
    rw [signedHorizontalStep_def, signedHorizontalStep_def, horizontalEmbed_smul hpos.le,
      horizontalEmbed_smul hpos.le, pansuBlowup_dilation f y hr hpos, dist_dilation hpos.le]
    exact mul_le_mul hs_le (hbd (mul_pos hpos hr)
      (mul_le_mul_of_nonneg_right hs_le hr.le)).1 dist_nonneg hCs.le

/-- Uniform multi-center density lemma: at any density-one point `x` of `F`, for small `r > 0`,
every point `x * δ_r p` (`homNorm p ≤ R_p`) lies within `< δ * r` of `F`. -/
private theorem exists_mem_of_density_one {F : Set G₁} {x : G₁}
    (hdens : Tendsto (fun r ↦ HomogeneousGroup.haarMeasure G₁ (F ∩ closedBall x r) /
      HomogeneousGroup.haarMeasure G₁ (closedBall x r)) (𝓝[>] 0) (𝓝 1))
    {R_p δ : ℝ} (hRp : 0 ≤ R_p) (hδ : 0 < δ) :
    ∃ r_d > 0, ∀ {r : ℝ}, 0 < r → r < r_d → ∀ p : G₁, homNorm p ≤ R_p →
      ∃ y ∈ F, dist y (x * HomogeneousGroup.dilation r p) < δ * r := by
  let μ := HomogeneousGroup.haarMeasure G₁
  let R_tot : ℝ := R_p + δ
  have hRtot_pos : 0 < R_tot := by linarith
  let Q : ℝ := HomogeneousGroup.homDim G₁
  have hQ_nn : 0 ≤ Q := HomogeneousGroup.homDim_nonneg (G := G₁)
  let q_vol : ℝ := (δ / (2 * R_tot)) ^ Q
  have hq_pos : 0 < q_vol := Real.rpow_pos_of_pos (by positivity) Q
  have hq_le1 : q_vol ≤ 1 := by
    have hfrac : δ / (2 * R_tot) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (Real.rpow_le_rpow (by positivity) hfrac hQ_nn).trans_eq (Real.one_rpow Q)
  have hlt1 : ENNReal.ofReal (1 - q_vol / 2) < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
  have hscale : Tendsto (fun r : ℝ ↦ R_tot * r) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    have htend : Tendsto (fun r : ℝ ↦ R_tot * r) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using (continuous_const_mul R_tot).tendsto (0 : ℝ)
    refine ⟨htend.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mul_pos hRtot_pos hr
  have hev := (hdens.comp hscale).eventually (Ioi_mem_nhds hlt1)
  obtain ⟨r_d, hr_d, hbd⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  have hc1_pos : 0 < μ (closedBall (1 : G₁) 1) :=
    (isOpen_ball.measure_pos μ ⟨1, mem_ball_self zero_lt_one⟩).trans_le
      (measure_mono ball_subset_closedBall)
  have hc1_lt : μ (closedBall (1 : G₁) 1) < ⊤ := (isCompact_closedBall (1 : G₁) 1).measure_lt_top
  refine ⟨r_d, hr_d, fun {r} hr hr_lt p hp ↦ ?_⟩
  have hdiv_gt : ENNReal.ofReal (1 - q_vol / 2) <
      μ (F ∩ closedBall x (R_tot * r)) / μ (closedBall x (R_tot * r)) :=
    hbd (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hr_lt) hr
  let g : G₁ := x * HomogeneousGroup.dilation r p
  let B_sub : Set G₁ := closedBall g (δ / 2 * r)
  let B_big : Set G₁ := closedBall x (R_tot * r)
  have hsub : B_sub ⊆ B_big := fun y hy ↦ by
    rw [mem_closedBall] at hy ⊢
    calc dist y x ≤ dist y g + dist g x := dist_triangle y g x
      _ ≤ δ / 2 * r + r * homNorm p := by
          refine add_le_add hy ?_
          rw [show dist g x = dist (x * HomogeneousGroup.dilation r p) (x * 1) by simp [g],
            dist_mul_left, dist_one_right, homNorm_dilation hr.le]
      _ ≤ R_tot * r := by dsimp [R_tot]; nlinarith
  have hne : (F ∩ B_sub).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (F ∩ B_big) B_sub :=
      Set.disjoint_iff_inter_eq_empty.mpr (by
        ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro ⟨hyF, _⟩ hyB; exact Set.eq_empty_iff_forall_notMem.mp hemp y ⟨hyF, hyB⟩)
    have hunion_le : μ (F ∩ B_big) + μ B_sub ≤ μ B_big := by
      rw [← measure_union hdisj isClosed_closedBall.measurableSet]
      exact measure_mono (union_subset inter_subset_right hsub)
    have hBbig_eq : μ B_big = ENNReal.ofReal ((R_tot * r) ^ Q) * μ (closedBall (1 : G₁) 1) :=
      haarMeasure_closedBall x (mul_pos hRtot_pos hr)
    have hBbig_pos : 0 < μ B_big := by
      rw [hBbig_eq]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos (mul_pos hRtot_pos hr) Q)).ne' hc1_pos.ne'
    have hBbig_lt : μ B_big < ⊤ := by
      rw [hBbig_eq]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc1_lt
    have hBsub_eq : μ B_sub = ENNReal.ofReal q_vol * μ B_big := by
      rw [hBbig_eq, haarMeasure_closedBall g (mul_pos (half_pos hδ) hr), ← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) Q),
        ← Real.mul_rpow (by positivity) (mul_pos hRtot_pos hr).le]
      congr 2; field_simp [hRtot_pos.ne']
    have hF_gt : ENNReal.ofReal (1 - q_vol / 2) * μ B_big < μ (F ∩ B_big) :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl hBbig_pos.ne') (Or.inl hBbig_lt.ne)).mp hdiv_gt
    have hsum_gt : (ENNReal.ofReal (1 - q_vol / 2) + ENNReal.ofReal q_vol) * μ B_big <
        μ (F ∩ B_big) + μ B_sub := by
      rw [add_mul, ← hBsub_eq]
      exact ENNReal.add_lt_add_right (hBbig_lt.trans_le' (measure_mono hsub)).ne hF_gt
    have h1_lt : ENNReal.ofReal (1 + q_vol / 2) * μ B_big < 1 * μ B_big := by
      have hof : ENNReal.ofReal (1 - q_vol / 2) + ENNReal.ofReal q_vol =
          ENNReal.ofReal (1 + q_vol / 2) := by
        rw [← ENNReal.ofReal_add (by linarith) hq_pos.le]; congr 1; ring
      rw [one_mul, ← hof]
      exact hsum_gt.trans_le hunion_le
    have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + q_vol / 2) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    exact not_lt_of_ge (mul_le_mul' hge1 le_rfl) h1_lt
  obtain ⟨y, hyF, hyB⟩ := hne
  refine ⟨y, hyF, (mem_closedBall.mp hyB).trans_lt ?_⟩
  nlinarith

/-- Countably-indexed rational-scale supremum error for Egorov uniformization. -/
private noncomputable def supBlowupEdist (f : G₁ → G₂)
    (D_map : G₁ → Fin (horDim G₁) → EuclideanSpace ℝ (Fin (horDim G₂)))
    (k : ℕ) (y : G₁) : ℝ≥0∞ :=
  ⨆ (j : Fin (horDim G₁)) (q : {q : ℚ // 0 < q ∧ (q : ℝ) < ((k : ℝ) + 1)⁻¹}),
    max (edist (pansuBlowup f y (q.val : ℝ) (horizontalEmbed (EuclideanSpace.single j 1)))
          (horizontalEmbed (D_map y j)))
      (edist (pansuBlowup f y (q.val : ℝ) (horizontalEmbed (-EuclideanSpace.single j 1)))
          (horizontalEmbed (-D_map y j)))

private theorem measurable_toReal_supBlowupEdist {f : G₁ → G₂} (hf : Continuous f)
    {D_map : G₁ → Fin (horDim G₁) → EuclideanSpace ℝ (Fin (horDim G₂))}
    (hD : Measurable D_map) (k : ℕ) :
    Measurable (fun y ↦ (supBlowupEdist f D_map k y).toReal) := by
  refine (Measurable.iSup fun j ↦ Measurable.iSup fun q ↦ ?_).ennreal_toReal
  have hD_j : Measurable (fun y ↦ D_map y j) := (measurable_pi_apply j).comp hD
  exact (((continuous_pansuBlowup_left hf (q.val : ℝ) _).measurable).edist
    (continuous_horizontalEmbed.measurable.comp hD_j)).max
    (((continuous_pansuBlowup_left hf (q.val : ℝ) _).measurable).edist
      (continuous_horizontalEmbed.measurable.comp hD_j.neg))

private theorem supBlowupEdist_le_two_mul {K : ℝ≥0} {f : G₁ → G₂} (hf : LipschitzWith K f)
    {D_map : G₁ → Fin (horDim G₁) → EuclideanSpace ℝ (Fin (horDim G₂))}
    (hD_bd : ∀ y j, ‖D_map y j‖ ≤ K) (k : ℕ) (y : G₁) :
    supBlowupEdist f D_map k y ≤ ENNReal.ofReal (2 * (K : ℝ)) := by
  refine iSup_le fun j ↦ iSup_le fun q ↦ max_le ?_ ?_
  · have hq_pos : 0 < (q.val : ℝ) := Rat.cast_pos.mpr q.property.1
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    calc dist (pansuBlowup f y (q.val : ℝ) (horizontalEmbed (EuclideanSpace.single j 1)))
          (horizontalEmbed (D_map y j))
      _ ≤ homNorm (pansuBlowup f y (q.val : ℝ) (horizontalEmbed (EuclideanSpace.single j 1))) +
            homNorm (horizontalEmbed (D_map y j)) := by
          rw [homNorm_def, homNorm_def, dist_comm 1]; exact dist_triangle _ 1 _
      _ ≤ (K : ℝ) * 1 + (K : ℝ) := by
          refine add_le_add ?_ (by rw [homNorm_horizontalEmbed]; exact hD_bd y j)
          refine (homNorm_pansuBlowup_le hf y hq_pos _).trans ?_
          rw [homNorm_horizontalEmbed, PiLp.norm_single, Real.norm_eq_abs, abs_one]
      _ = 2 * (K : ℝ) := by ring
  · have hq_pos : 0 < (q.val : ℝ) := Rat.cast_pos.mpr q.property.1
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    calc dist (pansuBlowup f y (q.val : ℝ) (horizontalEmbed (-EuclideanSpace.single j 1)))
          (horizontalEmbed (-D_map y j))
      _ ≤ homNorm (pansuBlowup f y (q.val : ℝ) (horizontalEmbed (-EuclideanSpace.single j 1))) +
            homNorm (horizontalEmbed (-D_map y j)) := by
          rw [homNorm_def, homNorm_def, dist_comm 1]; exact dist_triangle _ 1 _
      _ ≤ (K : ℝ) * 1 + (K : ℝ) := by
          refine add_le_add ?_ (by rw [homNorm_horizontalEmbed, norm_neg]; exact hD_bd y j)
          refine (homNorm_pansuBlowup_le hf y hq_pos _).trans ?_
          rw [homNorm_horizontalEmbed, norm_neg, PiLp.norm_single, Real.norm_eq_abs, abs_one]
      _ = 2 * (K : ℝ) := by ring

private theorem tendsto_toReal_supBlowupEdist_zero {K : ℝ≥0} {f : G₁ → G₂} (hf : LipschitzWith K f)
    {D_map : G₁ → Fin (horDim G₁) → EuclideanSpace ℝ (Fin (horDim G₂))}
    (hD_bd : ∀ y j, ‖D_map y j‖ ≤ K) {y : G₁}
    (hy_good : ∀ j : Fin (horDim G₁), y ∈ dirGoodSet f (EuclideanSpace.single j 1) ∧
      D_map y j = dirLim f (EuclideanSpace.single j 1) y) :
    Tendsto (fun k ↦ (supBlowupEdist f D_map k y).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hj_ev : ∀ j : Fin (horDim G₁), ∃ δ > 0, ∀ {ρ : ℝ}, 0 < ρ → ρ < δ →
      dist (pansuBlowup f y ρ (horizontalEmbed (EuclideanSpace.single j 1)))
        (horizontalEmbed (D_map y j)) ≤ ε / 2 ∧
      dist (pansuBlowup f y ρ (horizontalEmbed (-EuclideanSpace.single j 1)))
        (horizontalEmbed (-D_map y j)) ≤ ε / 2 := fun j ↦ by
    obtain ⟨hj_mem, hj_eq⟩ := hy_good j
    obtain ⟨ht1, ht2⟩ := tendsto_pansuBlowup_pos_neg_of_mem_dirGoodSet hj_mem
    rw [← hj_eq] at ht1 ht2
    obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp ht1 (ε / 2) (half_pos hε)))
    obtain ⟨δ₂, hδ₂, hb2⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp ht2 (ε / 2) (half_pos hε)))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {ρ} hρ hρ_lt ↦ ⟨?_, ?_⟩⟩
    · exact (hb1 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hρ]; exact hρ_lt.trans_le (min_le_left _ _)) hρ).le
    · exact (hb2 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hρ]; exact hρ_lt.trans_le (min_le_right _ _))
        hρ).le
  choose δ_j hδ_pos hδ_bd using hj_ev
  let j₀ : Fin (horDim G₁) := ⟨0, horDim_pos (G := G₁)⟩
  let δ := Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ δ_j
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_pos j
  obtain ⟨N, hN_gt⟩ := exists_nat_gt δ⁻¹
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_le : ((k : ℝ) + 1)⁻¹ ≤ δ := by
    rw [inv_le_comm₀ (by positivity) hδ]
    have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  have hsup_le : supBlowupEdist f D_map k y ≤ ENNReal.ofReal (ε / 2) := by
    refine iSup_le fun j ↦ iSup_le fun q ↦ max_le ?_ ?_
    · have hq_pos : 0 < (q.val : ℝ) := Rat.cast_pos.mpr q.property.1
      have hq_lt : (q.val : ℝ) < δ_j j :=
        (q.property.2.trans_le hk_le).trans_le (Finset.inf'_le _ (Finset.mem_univ j))
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hδ_bd j hq_pos hq_lt).1
    · have hq_pos : 0 < (q.val : ℝ) := Rat.cast_pos.mpr q.property.1
      have hq_lt : (q.val : ℝ) < δ_j j :=
        (q.property.2.trans_le hk_le).trans_le (Finset.inf'_le _ (Finset.mem_univ j))
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hδ_bd j hq_pos hq_lt).2
  have hfin : supBlowupEdist f D_map k y ≠ ⊤ :=
    ((supBlowupEdist_le_two_mul hf hD_bd k y).trans_lt ENNReal.ofReal_lt_top).ne
  have htr_le : (supBlowupEdist f D_map k y).toReal ≤ ε / 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact htr_le.trans_lt (half_lt_self hε)

private theorem dist_blowup_le_toReal_supBlowupEdist {K : ℝ≥0} {f : G₁ → G₂}
    (hf : LipschitzWith K f)
    {D_map : G₁ → Fin (horDim G₁) → EuclideanSpace ℝ (Fin (horDim G₂))}
    (hD_bd : ∀ y j, ‖D_map y j‖ ≤ K) (k : ℕ) (y : G₁) (j : Fin (horDim G₁))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < ((k : ℝ) + 1)⁻¹) :
    dist (pansuBlowup f y ρ (horizontalEmbed (EuclideanSpace.single j 1)))
        (horizontalEmbed (D_map y j)) ≤ (supBlowupEdist f D_map k y).toReal ∧
      dist (pansuBlowup f y ρ (horizontalEmbed (-EuclideanSpace.single j 1)))
        (horizontalEmbed (-D_map y j)) ≤ (supBlowupEdist f D_map k y).toReal := by
  have hfin : supBlowupEdist f D_map k y ≠ ⊤ :=
    ((supBlowupEdist_le_two_mul hf hD_bd k y).trans_lt ENNReal.ofReal_lt_top).ne
  have hrat : ∀ q : {q : ℚ // 0 < q ∧ (q : ℝ) < ((k : ℝ) + 1)⁻¹},
      dist (pansuBlowup f y (q.val : ℝ) (horizontalEmbed (EuclideanSpace.single j 1)))
        (horizontalEmbed (D_map y j)) ≤ (supBlowupEdist f D_map k y).toReal ∧
      dist (pansuBlowup f y (q.val : ℝ) (horizontalEmbed (-EuclideanSpace.single j 1)))
        (horizontalEmbed (-D_map y j)) ≤ (supBlowupEdist f D_map k y).toReal := fun q ↦ by
    have hle_j : max
        (edist (pansuBlowup f y (q.val : ℝ) (horizontalEmbed (EuclideanSpace.single j 1)))
          (horizontalEmbed (D_map y j)))
        (edist (pansuBlowup f y (q.val : ℝ) (horizontalEmbed (-EuclideanSpace.single j 1)))
          (horizontalEmbed (-D_map y j))) ≤ supBlowupEdist f D_map k y :=
      le_iSup₂ (f := fun (j' : Fin (horDim G₁))
        (q' : {q : ℚ // 0 < q ∧ (q : ℝ) < ((k : ℝ) + 1)⁻¹}) ↦
          max (edist (pansuBlowup f y (q'.val : ℝ) (horizontalEmbed (EuclideanSpace.single j' 1)))
              (horizontalEmbed (D_map y j')))
            (edist (pansuBlowup f y (q'.val : ℝ) (horizontalEmbed (-EuclideanSpace.single j' 1)))
              (horizontalEmbed (-D_map y j')))) j q
    constructor
    · have h1 := (le_max_left _ _).trans hle_j
      rw [edist_dist] at h1
      exact (ENNReal.toReal_ofReal dist_nonneg).symm.trans_le (ENNReal.toReal_mono hfin h1)
    · have h2 := (le_max_right _ _).trans hle_j
      rw [edist_dist] at h2
      exact (ENNReal.toReal_ofReal dist_nonneg).symm.trans_le (ENNReal.toReal_mono hfin h2)
  have hcont_pos : ContinuousAt (fun r ↦
      dist (pansuBlowup f y r (horizontalEmbed (EuclideanSpace.single j 1)))
        (horizontalEmbed (D_map y j))) ρ :=
    ((continuousOn_pansuBlowup_scale hf.continuous y _).continuousAt
      (isOpen_Ioi.mem_nhds hρ_pos)).dist continuousAt_const
  have hcont_neg : ContinuousAt (fun r ↦
      dist (pansuBlowup f y r (horizontalEmbed (-EuclideanSpace.single j 1)))
        (horizontalEmbed (-D_map y j))) ρ :=
    ((continuousOn_pansuBlowup_scale hf.continuous y _).continuousAt
      (isOpen_Ioi.mem_nhds hρ_pos)).dist continuousAt_const
  constructor
  · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨δ₁, hδ₁, hb⟩ := Metric.continuousAt_iff.mp hcont_pos η hη
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
      (show max 0 (ρ - δ₁) < min (((k : ℝ) + 1)⁻¹) (ρ + δ₁)
        from max_lt (lt_min (inv_pos.mpr (by positivity)) (by linarith))
          (lt_min (by linarith) (by linarith)))
    have hq0 : 0 < q := Rat.cast_pos.mp ((le_max_left 0 (ρ - δ₁)).trans_lt hq_lo)
    have hqk : (q : ℝ) < ((k : ℝ) + 1)⁻¹ := hq_hi.trans_le (min_le_left _ _)
    have hclose := hb (x := (q : ℝ)) (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hq_lo],
        by linarith [hq_hi.trans_le (min_le_right (((k : ℝ) + 1)⁻¹) (ρ + δ₁))]⟩)
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).1, (hrat ⟨q, hq0, hqk⟩).1]
  · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨δ₁, hδ₁, hb⟩ := Metric.continuousAt_iff.mp hcont_neg η hη
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
      (show max 0 (ρ - δ₁) < min (((k : ℝ) + 1)⁻¹) (ρ + δ₁)
        from max_lt (lt_min (inv_pos.mpr (by positivity)) (by linarith))
          (lt_min (by linarith) (by linarith)))
    have hq0 : 0 < q := Rat.cast_pos.mp ((le_max_left 0 (ρ - δ₁)).trans_lt hq_lo)
    have hqk : (q : ℝ) < ((k : ℝ) + 1)⁻¹ := hq_hi.trans_le (min_le_left _ _)
    have hclose := hb (x := (q : ℝ)) (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hq_lo],
        by linarith [hq_hi.trans_le (min_le_right (((k : ℝ) + 1)⁻¹) (ρ + δ₁))]⟩)
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).1, (hrat ⟨q, hq0, hqk⟩).2]

/-- Inductive uniform word blow-up approximation at a Lusin--Egorov density point `x ∈ F`. -/
private theorem exists_radius_blowup_horizontalWord_lt {K : ℝ≥0} {f : G₁ → G₂}
    (hf : LipschitzWith K f)
    {D_map : G₁ → Fin (horDim G₁) → EuclideanSpace ℝ (Fin (horDim G₂))}
    (hD_bd : ∀ y j, ‖D_map y j‖ ≤ K) {F : Set G₁} {x : G₁} (hxF : x ∈ F)
    (hD_cont : ContinuousOn D_map F)
    (hegorov : TendstoUniformlyOn (fun k y ↦ (supBlowupEdist f D_map k y).toReal) 0 atTop F)
    (hdens : Tendsto (fun r ↦ HomogeneousGroup.haarMeasure G₁ (F ∩ closedBall x r) /
      HomogeneousGroup.haarMeasure G₁ (closedBall x r)) (𝓝[>] 0) (𝓝 1)) :
    ∀ (m : ℕ) (idx : Fin m → Fin (horDim G₁)) {R_p C_s ε : ℝ},
      0 ≤ R_p → 0 < C_s → 0 < ε →
      ∃ r₀ > 0, ∀ {r : ℝ}, 0 < r → r < r₀ → ∀ p : G₁, homNorm p ≤ R_p →
        ∀ s : Fin m → ℝ, (∀ l, |s l| ≤ C_s) →
          dist (pansuBlowup f (x * HomogeneousGroup.dilation r p) r
              (horizontalWord (fun l ↦ EuclideanSpace.single (idx l) 1) s))
            (horizontalWord (fun l ↦ D_map x (idx l)) s) < ε := by
  intro m
  induction m with
  | zero =>
    intro idx R_p C_s ε _ _ hε
    refine ⟨1, zero_lt_one, fun {r} _ _ p _ s _ ↦ ?_⟩
    simp [hε]
  | succ m ih =>
    intro idx R_p C_s ε hRp hCs hε
    let R_box : ℝ := max (((m : ℝ) + 1) * ((K : ℝ) * C_s + 1)) (2 * ((K : ℝ) * C_s + 1))
    obtain ⟨C_prod, hCp_pos, hCp⟩ := exists_conj_homNorm_holder_on_closedBall (G := G₂) R_box
    have hs₂_pos : (0 : ℝ) < step G₂ := by exact_mod_cast step_pos (G := G₂)
    have hs₁_pos : (0 : ℝ) < step G₁ := by exact_mod_cast step_pos (G := G₁)
    let g_pow : ℝ → ℝ := fun t ↦ C_prod * |t| ^ (1 / (step G₂ : ℝ))
    have hg_pow : Continuous g_pow :=
      continuous_const.mul ((Real.continuous_rpow_const
        (one_div_nonneg.mpr hs₂_pos.le)).comp continuous_abs)
    have hg_pow_zero : g_pow 0 = 0 := by
      dsimp [g_pow]
      rw [abs_zero, Real.zero_rpow (one_div_pos.mpr hs₂_pos).ne', mul_zero]
    obtain ⟨η_raw, hη_raw, hη_pow⟩ := Metric.eventually_nhds_iff.mp
      ((hg_pow.tendsto 0).eventually (Iio_mem_nhds (by rw [hg_pow_zero]; exact half_pos hε)))
    let η₀ : ℝ := min (η_raw / 2) ((K : ℝ) * C_s + 1)
    have hη₀_pos : 0 < η₀ := lt_min (half_pos hη_raw) (by positivity)
    have hCp_η₀ : C_prod * η₀ ^ (1 / (step G₂ : ℝ)) < ε / 2 := by
      have hlt : g_pow η₀ < ε / 2 := hη_pow (y := η₀) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hη₀_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hη_raw))
      dsimp [g_pow] at hlt
      rwa [abs_of_pos hη₀_pos] at hlt
    obtain ⟨r_tail, hr_tail, htail⟩ := ih (fun l ↦ idx l.succ) (R_p := R_p + C_s) (C_s := C_s)
      (ε := ε / 2) (by linarith) hCs (half_pos hε)
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_conj_homNorm_holder_on_closedBall (G := G₁) (max C_s 1)
    obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
      exists_conj_homNorm_holder_on_closedBall (G := G₂) (max ((K : ℝ) * C_s) (K : ℝ))
    have hpert_tend : Tendsto (fun d : ℝ ↦
        (K : ℝ) * C₁ * |d| ^ (1 / (step G₁ : ℝ)) +
          C₂ * ((K : ℝ) * |d|) ^ (1 / (step G₂ : ℝ))) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun d : ℝ ↦
          (K : ℝ) * C₁ * |d| ^ (1 / (step G₁ : ℝ)) +
            C₂ * ((K : ℝ) * |d|) ^ (1 / (step G₂ : ℝ))) :=
        (continuous_const.mul ((Real.continuous_rpow_const
          (one_div_nonneg.mpr hs₁_pos.le)).comp continuous_abs)).add
          (continuous_const.mul ((Real.continuous_rpow_const
            (one_div_nonneg.mpr hs₂_pos.le)).comp (continuous_const.mul continuous_abs)))
      convert hc.tendsto 0 using 2
      rw [abs_zero, mul_zero, Real.zero_rpow (one_div_pos.mpr hs₁_pos).ne',
        Real.zero_rpow (one_div_pos.mpr hs₂_pos).ne', mul_zero, mul_zero, add_zero]
    obtain ⟨δ_raw, hδ_raw, hδ_pert⟩ := Metric.eventually_nhds_iff.mp
      (hpert_tend.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η₀ / 3)))
    let δ : ℝ := min (δ_raw / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hδ_raw) zero_lt_one
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hpert_lt : (K : ℝ) * C₁ * δ ^ (1 / (step G₁ : ℝ)) +
        C₂ * ((K : ℝ) * δ) ^ (1 / (step G₂ : ℝ)) < η₀ / 3 := by
      have h1 := hδ_pert (y := δ) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_raw))
      rwa [abs_of_pos hδ_pos] at h1
    have hunif_emb : UniformContinuousOn (horizontalEmbed (G := G₂))
        (closedBall (0 : EuclideanSpace ℝ (Fin (horDim G₂))) (C_s * (K : ℝ) + 1)) :=
      (isCompact_closedBall 0 (C_s * (K : ℝ) + 1)).uniformContinuousOn_of_continuous
        continuous_horizontalEmbed.continuousOn
    obtain ⟨δ_emb, hδ_emb, hemb_bd⟩ := Metric.uniformContinuousOn_iff.mp hunif_emb (η₀ / 3)
      (by linarith)
    obtain ⟨δ_D, hδ_D, hD_close⟩ := Metric.continuousWithinAt_iff.mp (hD_cont x hxF)
      (δ_emb / (C_s + 1)) (div_pos hδ_emb (by positivity))
    have heg_ev := (Metric.tendstoUniformlyOn_iff.mp hegorov)
      ((η₀ / 3) / (C_s + 1)) (div_pos (by linarith) (by positivity))
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp heg_ev
    obtain ⟨r_dens, hr_dens, hdens_y⟩ := exists_mem_of_density_one hdens hRp hδ_pos
    let r₀ : ℝ := min r_tail (min r_dens
      (min (δ_D / (R_p + δ + 1)) ((((k₀ : ℝ) + 1)⁻¹) / (C_s + 1))))
    have hr₀_pos : 0 < r₀ := lt_min hr_tail (lt_min hr_dens
      (lt_min (div_pos hδ_D (by positivity)) (div_pos (inv_pos.mpr (by positivity))
        (by positivity))))
    refine ⟨r₀, hr₀_pos, fun {r} hr hr_lt p hp s hs ↦ ?_⟩
    have hr_lt_tail : r < r_tail := hr_lt.trans_le (min_le_left _ _)
    have hr_lt_dens : r < r_dens := hr_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hr_lt_D : r < δ_D / (R_p + δ + 1) :=
      hr_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hr_lt_k : r < (((k₀ : ℝ) + 1)⁻¹) / (C_s + 1) :=
      hr_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    let e₀ := EuclideanSpace.single (idx 0) (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by
      dsimp [e₀]; rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
    let step₀ : G₁ := signedHorizontalStep (s 0) e₀
    let w_tail : G₁ := horizontalWord (fun l ↦ EuclideanSpace.single (idx l.succ) 1)
      (fun l ↦ s l.succ)
    let g := x * HomogeneousGroup.dilation r p
    have hg_step : g * HomogeneousGroup.dilation r step₀ =
        x * HomogeneousGroup.dilation r (p * step₀) := by
      dsimp [g]; rw [HomogeneousGroup.dilation_mul hr, mul_assoc]
    rw [horizontalWord_succ, horizontalWord_succ, pansuBlowup_mul f g hr step₀ w_tail, hg_step]
    let A₀ := pansuBlowup f g r step₀
    let A_tail := pansuBlowup f (x * HomogeneousGroup.dilation r (p * step₀)) r w_tail
    let H₀ := signedHorizontalStep (s 0) (D_map x (idx 0))
    let H_tail := horizontalWord (fun l ↦ D_map x (idx l.succ)) (fun l ↦ s l.succ)
    have hp_step_le : homNorm (p * step₀) ≤ R_p + C_s := by
      calc homNorm (p * step₀) ≤ homNorm p + homNorm step₀ := homNorm_mul_le _ _
        _ ≤ R_p + C_s := by
            refine add_le_add hp ?_
            dsimp [step₀]; rw [homNorm_signedHorizontalStep, he₀_norm, mul_one]; exact hs 0
    have htail_dist : dist A_tail H_tail < ε / 2 :=
      htail hr hr_lt_tail (p * step₀) hp_step_le (fun l ↦ s l.succ) (fun l ↦ hs l.succ)
    obtain ⟨y, hyF, hyg_lt⟩ := hdens_y hr hr_lt_dens p hp
    have hyx_lt : dist y x < δ_D := by
      calc dist y x ≤ dist y g + dist g x := dist_triangle y g x
        _ < δ * r + r * R_p := by
            refine add_lt_add_of_lt_of_le hyg_lt ?_
            rw [show dist g x = dist (x * HomogeneousGroup.dilation r p) (x * 1) by simp [g],
              dist_mul_left, dist_one_right, homNorm_dilation hr.le]
            exact mul_le_mul_of_nonneg_left hp hr.le
        _ < (R_p + δ + 1) * r := by nlinarith
        _ < δ_D := (lt_div_iff₀' (by positivity)).mp hr_lt_D
    have hD_yx : ‖D_map y (idx 0) - D_map x (idx 0)‖ < δ_emb / (C_s + 1) := by
      have hd := hD_close hyF hyx_lt
      exact (norm_le_pi_norm (D_map y - D_map x) (idx 0)).trans_lt (by rwa [dist_eq_norm] at hd)
    have hCs_r_lt : C_s * r < ((k₀ : ℝ) + 1)⁻¹ := by
      have h1 : (C_s + 1) * r < ((k₀ : ℝ) + 1)⁻¹ := (lt_div_iff₀' (by positivity)).mp hr_lt_k
      exact (mul_lt_mul_of_pos_right (lt_add_one C_s) hr).trans h1
    have hsup_y : (supBlowupEdist f D_map k₀ y).toReal < (η₀ / 3) / (C_s + 1) := by
      have h1 := hk₀ k₀ le_rfl y hyF
      rwa [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg ENNReal.toReal_nonneg] at h1
    have hy_step_bd : dist (pansuBlowup f y r step₀)
        (signedHorizontalStep (s 0) (D_map y (idx 0))) < η₀ / 3 := by
      have hle := dist_pansuBlowup_signedHorizontalStep_le f y hr hCs ENNReal.toReal_nonneg
        (v := e₀) (w := D_map y (idx 0)) (fun {ρ} hρ0 hρ_le ↦
          dist_blowup_le_toReal_supBlowupEdist hf hD_bd k₀ y (idx 0) hρ0
            (hρ_le.trans_lt hCs_r_lt)) (hs 0)
      calc dist (pansuBlowup f y r step₀) (signedHorizontalStep (s 0) (D_map y (idx 0)))
        _ ≤ C_s * (supBlowupEdist f D_map k₀ y).toReal := hle
        _ ≤ (C_s + 1) * (supBlowupEdist f D_map k₀ y).toReal :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
              ENNReal.toReal_nonneg
        _ < (C_s + 1) * ((η₀ / 3) / (C_s + 1)) :=
            mul_lt_mul_of_pos_left hsup_y (by positivity)
        _ = η₀ / 3 := mul_div_cancel₀ _ (by positivity)
    have hH_yx : dist (signedHorizontalStep (s 0) (D_map y (idx 0))) H₀ < η₀ / 3 := by
      dsimp [H₀]; rw [signedHorizontalStep_def, signedHorizontalStep_def]
      refine hemb_bd _ ?_ _ ?_ ?_
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
        have := mul_le_mul (hs 0) (hD_bd y (idx 0)) (norm_nonneg _) hCs.le
        linarith
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
        have := mul_le_mul (hs 0) (hD_bd x (idx 0)) (norm_nonneg _) hCs.le
        linarith
      · rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
        calc |s 0| * ‖D_map y (idx 0) - D_map x (idx 0)‖
          _ ≤ C_s * ‖D_map y (idx 0) - D_map x (idx 0)‖ :=
              mul_le_mul_of_nonneg_right (hs 0) (norm_nonneg _)
          _ ≤ (C_s + 1) * ‖D_map y (idx 0) - D_map x (idx 0)‖ :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
          _ < (C_s + 1) * (δ_emb / (C_s + 1)) :=
              mul_lt_mul_of_pos_left hD_yx (by positivity)
          _ = δ_emb := mul_div_cancel₀ _ (by positivity)
    have hA₀_H₀ : dist A₀ H₀ < η₀ := by
      have hpert := dist_pansuBlowup_step_le hf hCs hC₁ hC₂ hC₁_pos.le hC₂_pos.le hr hδ_pos
        hδ_le1 hyg_lt.le he₀_norm (w := D_map y (idx 0)) (hs 0)
      calc dist A₀ H₀
        _ ≤ dist A₀ (signedHorizontalStep (s 0) (D_map y (idx 0))) +
              dist (signedHorizontalStep (s 0) (D_map y (idx 0))) H₀ := dist_triangle _ _ _
        _ < (η₀ / 3 + η₀ / 3) + η₀ / 3 := by linarith
        _ = η₀ := by ring
    have hHtail_box : H_tail ∈ closedBall (1 : G₂) R_box := by
      rw [mem_closedBall, dist_one_right]
      have hle := homNorm_horizontalWord_le (fun l : Fin m ↦ D_map x (idx l.succ))
        (fun l ↦ s l.succ)
      have hsum : ∑ l : Fin m, |s l.succ| * ‖D_map x (idx l.succ)‖ ≤
          ∑ _l : Fin m, C_s * (K : ℝ) :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul (hs l.succ) (hD_bd x _) (norm_nonneg _) hCs.le
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine (hle.trans hsum).trans ((?_) : (m : ℝ) * (C_s * (K : ℝ)) ≤ R_box)
      refine (?_ : (m : ℝ) * (C_s * (K : ℝ)) ≤ ((m : ℝ) + 1) * ((K : ℝ) * C_s + 1)).trans
        (le_max_left _ _)
      calc (m : ℝ) * (C_s * (K : ℝ)) = (m : ℝ) * ((K : ℝ) * C_s) := by ring
        _ ≤ ((m : ℝ) + 1) * ((K : ℝ) * C_s + 1) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one)
              (le_add_of_nonneg_right zero_le_one) (mul_nonneg K.coe_nonneg hCs.le) (by positivity)
    have hrel₀_box : A₀⁻¹ * H₀ ∈ closedBall (1 : G₂) R_box := by
      rw [mem_closedBall, dist_one_right, ← dist_eq_homNorm]
      exact (hA₀_H₀.le.trans (min_le_right _ _)).trans
        ((le_mul_of_one_le_left
            (add_nonneg (mul_nonneg K.coe_nonneg hCs.le) zero_le_one) one_le_two).trans
          (le_max_right _ _))
    have hconj_tail : homNorm (H_tail⁻¹ * (A₀⁻¹ * H₀) * H_tail) ≤
        C_prod * (dist A₀ H₀) ^ (1 / (step G₂ : ℝ)) := by
      have hc := hCp (A₀⁻¹ * H₀) hrel₀_box H_tail hHtail_box
      rwa [← dist_eq_homNorm] at hc
    have hconj_lt : homNorm (H_tail⁻¹ * (A₀⁻¹ * H₀) * H_tail) < ε / 2 := by
      refine hconj_tail.trans_lt (lt_of_le_of_lt ?_ hCp_η₀)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hA₀_H₀.le (one_div_nonneg.mpr hs₂_pos.le)) hCp_pos.le
    calc dist (A₀ * A_tail) (H₀ * H_tail)
      _ ≤ dist (A₀ * A_tail) (A₀ * H_tail) + dist (A₀ * H_tail) (H₀ * H_tail) :=
          dist_triangle _ _ _
      _ = dist A_tail H_tail + homNorm (H_tail⁻¹ * (A₀⁻¹ * H₀) * H_tail) := by
          congr 1
          · exact dist_mul_left A₀ A_tail H_tail
          · rw [dist_eq_homNorm, mul_inv_rev]; congr 1; group
      _ < ε / 2 + ε / 2 := add_lt_add htail_dist hconj_lt
      _ = ε := add_halves ε

/-- Pointwise Pansu differentiability at any Lusin--Egorov density point `x ∈ F`. -/
private theorem pansuDifferentiableWithinAt_of_lusin_egorov_density {K : ℝ≥0} {f : G₁ → G₂}
    (hf : LipschitzWith K f)
    {D_map : G₁ → Fin (horDim G₁) → EuclideanSpace ℝ (Fin (horDim G₂))}
    (hD_bd : ∀ y j, ‖D_map y j‖ ≤ K) {F : Set G₁} {x : G₁} (hxF : x ∈ F)
    (hD_cont : ContinuousOn D_map F)
    (hegorov : TendstoUniformlyOn (fun k y ↦ (supBlowupEdist f D_map k y).toReal) 0 atTop F)
    (hdens : Tendsto (fun r ↦ HomogeneousGroup.haarMeasure G₁ (F ∩ closedBall x r) /
      HomogeneousGroup.haarMeasure G₁ (closedBall x r)) (𝓝[>] 0) (𝓝 1)) :
    PansuDifferentiableWithinAt f Set.univ x := by
  obtain ⟨M, idx, C, _, hC_pos, hword⟩ := exists_bounded_horizontalWord_of_carnotGroup (G := G₁)
  choose s_of hs_eq hs_bd using hword
  let L₀ : G₁ → G₂ := fun u ↦ horizontalWord (fun l ↦ D_map x (idx l)) (s_of u)
  have hunif₀ : ∀ ε > 0, ∃ r₀ > 0, ∀ {r : ℝ}, 0 < r → r < r₀ →
      ∀ u ∈ closedBall (1 : G₁) 1, dist (pansuBlowup f x r u) (L₀ u) < ε := fun ε hε ↦ by
    obtain ⟨r₀, hr₀, hbd⟩ := exists_radius_blowup_horizontalWord_lt hf hD_bd hxF hD_cont hegorov
      hdens M idx (R_p := 0) (C_s := C) le_rfl hC_pos hε
    refine ⟨r₀, hr₀, fun {r} hr hr_lt u hu ↦ ?_⟩
    have hu_le : homNorm u ≤ 1 := by rwa [mem_closedBall, dist_one_right] at hu
    have hs_u : ∀ l : Fin M, |s_of u l| ≤ C := fun l ↦
      (hs_bd u l).trans (mul_le_of_le_one_right hC_pos.le hu_le)
    have h1 := hbd hr hr_lt 1 (by simp) (s_of u) hs_u
    simpa [← hs_eq u, L₀] using h1
  have hunif₁ : ∀ ε > 0, ∃ r₀ > 0, ∀ {r : ℝ}, 0 < r → r < r₀ →
      ∀ p ∈ closedBall (1 : G₁) 1, ∀ v ∈ closedBall (1 : G₁) 1,
        dist (pansuBlowup f (x * HomogeneousGroup.dilation r p) r v) (L₀ v) < ε := fun ε hε ↦ by
    obtain ⟨r₀, hr₀, hbd⟩ := exists_radius_blowup_horizontalWord_lt hf hD_bd hxF hD_cont hegorov
      hdens M idx (R_p := 1) (C_s := C) zero_le_one hC_pos hε
    refine ⟨r₀, hr₀, fun {r} hr hr_lt p hp v hv ↦ ?_⟩
    have hp_le : homNorm p ≤ 1 := by rwa [mem_closedBall, dist_one_right] at hp
    have hv_le : homNorm v ≤ 1 := by rwa [mem_closedBall, dist_one_right] at hv
    have hs_v : ∀ l : Fin M, |s_of v l| ≤ C := fun l ↦
      (hs_bd v l).trans (mul_le_of_le_one_right hC_pos.le hv_le)
    have h1 := hbd hr hr_lt p hp_le (s_of v) hs_v
    simpa [← hs_eq v, L₀] using h1
  have hseq_unif : TendstoUniformlyOn (fun n : ℕ ↦ pansuBlowup f x (((n : ℝ) + 1)⁻¹)) L₀
      atTop (closedBall (1 : G₁) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨r₀, hr₀, hbd⟩ := hunif₀ ε hε
    obtain ⟨N, hN_gt⟩ := exists_nat_gt r₀⁻¹
    rw [eventually_atTop]
    refine ⟨N, fun n hn u hu ↦ ?_⟩
    have hr_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hr_lt : ((n : ℝ) + 1)⁻¹ < r₀ := by
      rw [inv_lt_comm₀ (by positivity) hr₀]
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    rw [dist_comm]; exact hbd hr_pos hr_lt u hu
  have hL₀_cont : ContinuousOn L₀ (closedBall (1 : G₁) 1) :=
    hseq_unif.continuousOn (Eventually.of_forall fun n : ℕ ↦
      (lipschitzWith_pansuBlowup hf x
        (inv_pos.mpr (by positivity))).continuous.continuousOn).frequently
  have hpt_lim : ∀ {u : G₁}, u ∈ closedBall (1 : G₁) 1 →
      Tendsto (fun r ↦ pansuBlowup f x r u) (𝓝[>] 0) (𝓝 (L₀ u)) := fun {u} hu ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨r₀, hr₀, hbd⟩ := hunif₀ ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r₀, hr₀, fun {r} hr_dist hr_pos ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
    exact hbd hr_pos hr_dist u hu
  have hL₀_one : L₀ 1 = 1 :=
    tendsto_nhds_unique (hpt_lim (mem_closedBall_self zero_le_one))
      (tendsto_const_nhds.congr fun r ↦ (pansuBlowup_one f x r).symm)
  have hL₀_dil : ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ u ∈ closedBall (1 : G₁) 1,
      L₀ (HomogeneousGroup.dilation θ u) = HomogeneousGroup.dilation θ (L₀ u) :=
    fun {θ} hθ hθ1 u hu ↦ by
      have hdu : HomogeneousGroup.dilation θ u ∈ closedBall (1 : G₁) 1 := by
        rw [mem_closedBall, dist_one_right, homNorm_dilation hθ.le]
        have hu1 : homNorm u ≤ 1 := by rwa [mem_closedBall, dist_one_right] at hu
        exact (mul_le_mul hθ1 hu1 (homNorm_nonneg u) zero_le_one).trans_eq (one_mul 1)
      have hlhs := hpt_lim hdu
      have hscale : Tendsto (fun r : ℝ ↦ θ * r) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        have htend : Tendsto (fun r : ℝ ↦ θ * r) (𝓝 0) (𝓝 0) := by
          simpa only [mul_zero] using (continuous_const_mul θ).tendsto (0 : ℝ)
        refine ⟨htend.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact mul_pos hθ hr
      have hrhs : Tendsto (fun r ↦ HomogeneousGroup.dilation θ (pansuBlowup f x (θ * r) u))
          (𝓝[>] 0) (𝓝 (HomogeneousGroup.dilation θ (L₀ u))) :=
        ((HomogeneousGroup.continuous_dilation θ).tendsto _).comp ((hpt_lim hu).comp hscale)
      refine tendsto_nhds_unique hlhs (hrhs.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact (pansuBlowup_dilation f x hr hθ u).symm
  have hL₀_mul : ∀ u ∈ closedBall (1 : G₁) 1, ∀ v ∈ closedBall (1 : G₁) 1,
      u * v ∈ closedBall (1 : G₁) 1 → L₀ (u * v) = L₀ u * L₀ v := fun u hu v hv huv ↦ by
    have hlhs := hpt_lim huv
    have hv_sh : Tendsto (fun r ↦ pansuBlowup f (x * HomogeneousGroup.dilation r u) r v)
        (𝓝[>] 0) (𝓝 (L₀ v)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨r₀, hr₀, hbd⟩ := hunif₁ ε hε
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨r₀, hr₀, fun {r} hr_dist hr_pos ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
      exact hbd hr_pos hr_dist u hu v hv
    have hrhs := (hpt_lim hu).mul hv_sh
    refine tendsto_nhds_unique hlhs (hrhs.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (pansuBlowup_mul f x hr u v).symm
  obtain ⟨L, hL_eq⟩ := exists_carnotHom_of_unitBall_laws hL₀_cont hL₀_one hL₀_dil hL₀_mul
  refine ⟨L, hasPansuDerivWithinAt_of_blowup_unif fun ε hε ↦ ?_⟩
  obtain ⟨r₀, hr₀, hbd⟩ := hunif₀ ε hε
  exact ⟨r₀, hr₀, fun {r} hr hr_lt u hu ↦ (hL_eq u hu).symm ▸ hbd hr hr_lt u hu⟩

end PansuProof

/-- **Pansu's Rademacher Theorem** (Pansu, 1989): every Lipschitz map `f : G₁ → G₂` between
arbitrary stratified Carnot groups is Pansu differentiable almost everywhere with respect to the
Haar measure of `G₁`. -/
theorem ae_pansuDifferentiableWithinAt_of_lipschitzWith
    {G₁ G₂ : Type*}
    [Group G₁] [MetricSpace G₁] [IsTopologicalGroup G₁]
    [MeasurableSpace G₁] [BorelSpace G₁] [CarnotGroup G₁]
    [Group G₂] [MetricSpace G₂] [IsTopologicalGroup G₂]
    [MeasurableSpace G₂] [BorelSpace G₂] [CarnotGroup G₂]
    {K : ℝ≥0} {f : G₁ → G₂} (hf : LipschitzWith K f) :
    ∀ᵐ x ∂(HomogeneousGroup.haarMeasure G₁), PansuDifferentiableWithinAt f Set.univ x := by
  let μ := HomogeneousGroup.haarMeasure G₁
  let G_good : Set G₁ := ⋂ j : Fin (horDim G₁), dirGoodSet f (EuclideanSpace.single j 1)
  have hG_good_meas : MeasurableSet G_good :=
    MeasurableSet.iInter fun j ↦ measurableSet_dirGoodSet hf.continuous (EuclideanSpace.single j 1)
  have hG_good_ae : ∀ᵐ y ∂μ, y ∈ G_good := by
    rw [eventually_iff_exists_mem]
    have hall : ∀ j : Fin (horDim G₁), ∀ᵐ y ∂μ, y ∈ dirGoodSet f (EuclideanSpace.single j 1) :=
      fun j ↦ ae_mem_dirGoodSet hf (EuclideanSpace.single j 1)
    exact ⟨G_good, (ae_all_iff.mpr hall).mono fun _ ↦ mem_iInter.mpr, fun _ hy ↦ hy⟩
  classical
  let D_map : G₁ → Fin (horDim G₁) → EuclideanSpace ℝ (Fin (horDim G₂)) :=
    G_good.piecewise (fun y j ↦ dirLim f (EuclideanSpace.single j 1) y) 0
  have hD_meas : Measurable D_map :=
    Measurable.piecewise hG_good_meas
      (measurable_pi_iff.mpr fun j ↦ measurable_dirLim hf.continuous _) measurable_const
  have hD_bd : ∀ y j, ‖D_map y j‖ ≤ K := fun y j ↦ by
    dsimp [D_map, Set.piecewise]
    split_ifs with hy
    · have hj := mem_iInter.mp hy j
      have h1 := norm_dirLim_le_of_mem_dirGoodSet hf hj
      rwa [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] at h1
    · simp
  have hball_ae : ∀ N : ℕ, ∀ᵐ x ∂μ,
      x ∈ closedBall (1 : G₁) (N + 1 : ℝ) → PansuDifferentiableWithinAt f Set.univ x := fun N ↦ by
    let B : Set G₁ := closedBall (1 : G₁) (N + 1 : ℝ)
    have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
    have hB_lt : μ B < ⊤ := (isCompact_closedBall (1 : G₁) (N + 1 : ℝ)).measure_lt_top
    let B_good : Set G₁ := B ∩ G_good
    have hBg_meas : MeasurableSet B_good := hB_meas.inter hG_good_meas
    have hBg_ne_top : μ B_good ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hB_lt).ne
    have hBg_sdiff : μ (B \ B_good) = 0 := by
      have hsub : B \ B_good ⊆ G_goodᶜ := fun y ⟨hyB, hy_not⟩ hyG ↦ hy_not ⟨hyB, hyG⟩
      exact measure_mono_null hsub (ae_iff.mp hG_good_ae)
    have hstep_m : ∀ m : ℕ, ∃ F ⊆ B_good, IsClosed F ∧
        μ (B \ F) ≤ ((m : ℝ≥0∞) + 1)⁻¹ ∧
        (∀ᵐ x ∂μ, x ∈ F → PansuDifferentiableWithinAt f Set.univ x) := fun m ↦ by
      let ε_m : ℝ≥0∞ := ((m : ℝ≥0∞) + 1)⁻¹ / 2
      have hε_pos : 0 < ε_m := ENNReal.div_pos (ENNReal.inv_ne_zero.mpr (by simp)) (by norm_num)
      have heg_meas : ∀ k : ℕ, Measurable (fun y ↦
          edist ((supBlowupEdist f D_map k y).toReal) ((0 : G₁ → ℝ) y)) := fun k ↦
        (measurable_toReal_supBlowupEdist hf.continuous hD_meas k).edist measurable_const
      have heg_ae : ∀ᵐ y ∂μ, y ∈ B_good →
          Tendsto (fun k ↦ (supBlowupEdist f D_map k y).toReal) atTop (𝓝 ((0 : G₁ → ℝ) y)) := by
        refine Eventually.of_forall fun y ⟨_, hyG⟩ ↦ ?_
        exact tendsto_toReal_supBlowupEdist_zero hf hD_bd fun j ↦
          ⟨mem_iInter.mp hyG j, by dsimp [D_map]; rw [Set.piecewise_eq_of_mem _ _ _ hyG]⟩
      obtain ⟨t_eg, ht_sub, ht_meas, ht_le, ht_unif⟩ :=
        MeasureTheory.tendstoUniformlyOn_of_ae_tendsto_of_measurable_edist heg_meas hBg_meas
          hBg_ne_top heg_ae hε_pos
      let S₁ : Set G₁ := B_good \ t_eg
      have hS₁_meas : MeasurableSet S₁ := hBg_meas.diff ht_meas
      have hS₁_ne_top : μ S₁ ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt
        (lt_top_iff_ne_top.mpr hBg_ne_top)).ne
      obtain ⟨F, hF_S₁, hF_closed, hF_sdiff, hF_cont⟩ :=
        hD_meas.exists_isClosed_measure_sdiff_lt_continuousOn
          hS₁_meas.nullMeasurableSet hS₁_ne_top hε_pos.ne'
      have hB_F_sub : B \ F ⊆ (B \ B_good) ∪ t_eg ∪ (S₁ \ F) := fun y ⟨hyB, hyF⟩ ↦ by
        by_cases hyBg : y ∈ B_good
        · by_cases hyt : y ∈ t_eg
          · exact Or.inl (Or.inr hyt)
          · exact Or.inr ⟨⟨hyBg, hyt⟩, hyF⟩
        · exact Or.inl (Or.inl ⟨hyB, hyBg⟩)
      have hBF_le : μ (B \ F) ≤ ((m : ℝ≥0∞) + 1)⁻¹ := by
        calc μ (B \ F)
          _ ≤ μ ((B \ B_good) ∪ t_eg ∪ (S₁ \ F)) := measure_mono hB_F_sub
          _ ≤ μ ((B \ B_good) ∪ t_eg) + μ (S₁ \ F) := measure_union_le _ _
          _ ≤ μ (B \ B_good) + μ t_eg + μ (S₁ \ F) :=
              add_le_add_left (measure_union_le _ _) _
          _ ≤ 0 + ε_m + ε_m := by
              rw [hBg_sdiff]
              exact add_le_add (add_le_add le_rfl ht_le) hF_sdiff.le
          _ = ((m : ℝ≥0∞) + 1)⁻¹ := by simp [ε_m, ENNReal.add_halves]
      have hdens_F : ∀ᵐ x ∂μ, x ∈ F →
          Tendsto (fun r ↦ μ (F ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1) := by
        have hd := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := μ) F 1
        rw [ae_restrict_iff' hF_closed.measurableSet] at hd
        filter_upwards [hd] with x hx hxF
        exact hx hxF (fun _ ↦ x) id tendsto_id
          (by filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
              rw [mem_closedBall, dist_self]; exact mul_nonneg zero_le_one hr.le)
      refine ⟨F, hF_S₁.trans sdiff_subset, hF_closed, hBF_le, ?_⟩
      filter_upwards [hdens_F] with x hx hxF
      exact pansuDifferentiableWithinAt_of_lusin_egorov_density hf hD_bd hxF hF_cont
        (ht_unif.mono hF_S₁) (hx hxF)
    choose F_seq hF_sub _ hF_le hF_diff using hstep_m
    have hunion_null : μ (B \ ⋃ m : ℕ, F_seq m) = 0 := by
      have htend : Tendsto (fun m : ℕ ↦ ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) :=
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
          simp [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      refine le_antisymm
        (le_of_tendsto_of_tendsto tendsto_const_nhds htend
          (Eventually.of_forall fun m ↦
            (measure_mono (Set.sdiff_subset_sdiff_right (subset_iUnion F_seq m))).trans (hF_le m)))
        zero_le
    have hmem_union : ∀ᵐ x ∂μ, x ∈ B → x ∈ ⋃ m : ℕ, F_seq m := by
      rw [ae_iff]
      have heq : {x | ¬(x ∈ B → x ∈ ⋃ m : ℕ, F_seq m)} = B \ ⋃ m : ℕ, F_seq m := by
        ext x; simp [not_imp]
      rw [heq]; exact hunion_null
    filter_upwards [hmem_union, ae_all_iff.mpr hF_diff] with x hx_un hx_d hxB
    obtain ⟨m, hxm⟩ := mem_iUnion.mp (hx_un hxB)
    exact hx_d m hxm
  filter_upwards [ae_all_iff.mpr hball_ae] with x hx
  obtain ⟨N, hN⟩ := exists_nat_gt (dist x 1)
  exact hx N (mem_closedBall.mpr (by linarith))

end PansuRademacherMain

/-! ### 5. Base Recovery and Lipschitz-Sharpness Witnesses -/

section Witnesses

/-- Base Witness 1a: every Carnot homomorphism `L : CarnotHom G₁ G₂` is Pansu differentiable
everywhere on every domain `s`. -/
theorem pansuDifferentiableWithinAt_carnotHom
    {G₁ G₂ : Type*}
    [Group G₁] [MetricSpace G₁] [IsTopologicalGroup G₁]
    [MeasurableSpace G₁] [BorelSpace G₁] [CarnotGroup G₁]
    [Group G₂] [MetricSpace G₂] [IsTopologicalGroup G₂]
    [MeasurableSpace G₂] [BorelSpace G₂] [CarnotGroup G₂]
    (L : CarnotHom G₁ G₂) (s : Set G₁) (x₀ : G₁) :
    PansuDifferentiableWithinAt L s x₀ :=
  ⟨L, L.hasPansuDerivWithinAt s x₀⟩

/-- Canonical `CarnotHom` induced by a continuous linear map between Euclidean Carnot groups. -/
noncomputable def carnotHomOfCLM {n₁ n₂ : ℕ} [Fact (1 ≤ n₁)] [Fact (1 ≤ n₂)]
    (A : EuclideanSpace ℝ (Fin n₁) →L[ℝ] EuclideanSpace ℝ (Fin n₂)) :
    CarnotHom (Multiplicative (EuclideanSpace ℝ (Fin n₁)))
      (Multiplicative (EuclideanSpace ℝ (Fin n₂))) where
  toFun x := Multiplicative.ofAdd (A (Multiplicative.toAdd x))
  map_one' := by simp
  map_mul' x y := by simp
  map_dilation' {r} _ x := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_dilation_euclidean, map_smul]
  continuous_toFun := A.continuous

/-- Base Witness 1b: Euclidean specialization of Pansu differentiability recovers classical
Fréchet differentiability on `EuclideanSpace ℝ (Fin n)`. -/
theorem hasPansuDerivWithinAt_euclidean_iff_hasFDerivAt {n₁ n₂ : ℕ}
    [Fact (1 ≤ n₁)] [Fact (1 ≤ n₂)]
    {f : Multiplicative (EuclideanSpace ℝ (Fin n₁)) → Multiplicative (EuclideanSpace ℝ (Fin n₂))}
    {A : EuclideanSpace ℝ (Fin n₁) →L[ℝ] EuclideanSpace ℝ (Fin n₂)}
    {x₀ : Multiplicative (EuclideanSpace ℝ (Fin n₁))} :
    HasPansuDerivWithinAt f (carnotHomOfCLM A) Set.univ x₀ ↔
      HasFDerivAt (fun v ↦ Multiplicative.toAdd (f (Multiplicative.ofAdd v)))
        A (Multiplicative.toAdd x₀) := by
  rw [hasPansuDerivWithinAt_def, hasFDerivAt_iff_tendsto]
  let φ : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₂) :=
    fun v ↦ Multiplicative.toAdd (f (Multiplicative.ofAdd v))
  have hiff : Tendsto (fun x : Multiplicative (EuclideanSpace ℝ (Fin n₁)) ↦
        dist (f x) (f x₀ * carnotHomOfCLM A (x₀⁻¹ * x)) / dist x x₀)
      (𝓝[Set.univ \ {x₀}] x₀) (𝓝 0) ↔
      Tendsto (fun v : EuclideanSpace ℝ (Fin n₁) ↦
        ‖φ v - φ (Multiplicative.toAdd x₀) - A (v - Multiplicative.toAdd x₀)‖ /
          ‖v - Multiplicative.toAdd x₀‖)
      (𝓝[≠] (Multiplicative.toAdd x₀)) (𝓝 0) := by
    let e : Multiplicative (EuclideanSpace ℝ (Fin n₁)) ≃ₜ EuclideanSpace ℝ (Fin n₁) :=
      { toFun := Multiplicative.toAdd
        invFun := Multiplicative.ofAdd
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_id
        continuous_invFun := continuous_id }
    have heq_f : (fun x : Multiplicative (EuclideanSpace ℝ (Fin n₁)) ↦
          dist (f x) (f x₀ * carnotHomOfCLM A (x₀⁻¹ * x)) / dist x x₀) =
        (fun v : EuclideanSpace ℝ (Fin n₁) ↦
          ‖φ v - φ (Multiplicative.toAdd x₀) - A (v - Multiplicative.toAdd x₀)‖ /
            ‖v - Multiplicative.toAdd x₀‖) ∘ e := by
      ext x
      have h1 : dist (f x) (f x₀ * carnotHomOfCLM A (x₀⁻¹ * x)) =
          ‖φ (e x) - φ (Multiplicative.toAdd x₀) - A (e x - Multiplicative.toAdd x₀)‖ := by
        have hx1 : Multiplicative.toAdd (f x) = φ (e x) := rfl
        have hx2 : Multiplicative.toAdd (f x₀ * carnotHomOfCLM A (x₀⁻¹ * x)) =
            φ (Multiplicative.toAdd x₀) + A (e x - Multiplicative.toAdd x₀) := by
          have hhom : Multiplicative.toAdd (carnotHomOfCLM A (x₀⁻¹ * x)) =
              A (e x - Multiplicative.toAdd x₀) := by
            change A (Multiplicative.toAdd (x₀⁻¹ * x)) = _
            have hadd : Multiplicative.toAdd (x₀⁻¹ * x) = e x - Multiplicative.toAdd x₀ := by
              rw [toAdd_mul, toAdd_inv, sub_eq_add_neg, add_comm]; rfl
            rw [hadd]
          rw [toAdd_mul, hhom]; rfl
        change dist (Multiplicative.toAdd (f x))
          (Multiplicative.toAdd (f x₀ * carnotHomOfCLM A (x₀⁻¹ * x))) = _
        rw [hx1, hx2, dist_eq_norm, sub_add_eq_sub_sub]
      have h2 : dist x x₀ = ‖e x - Multiplicative.toAdd x₀‖ := by
        change dist (Multiplicative.toAdd x) (Multiplicative.toAdd x₀) = _
        rw [dist_eq_norm]; rfl
      simp only [Function.comp_apply, h1, h2]
    have heq_nhds : Filter.map e (𝓝[Set.univ \ {x₀}] x₀) =
        𝓝[≠] (Multiplicative.toAdd x₀) := by
      have hm := e.isInducing.map_nhdsWithin_eq (Set.univ \ {x₀}) x₀
      have himg : e '' (Set.univ \ {x₀}) = {Multiplicative.toAdd x₀}ᶜ := by
        ext v
        exact ⟨by rintro ⟨x, hx, rfl⟩ h; apply hx.2; exact h,
          fun hv ↦ ⟨Multiplicative.ofAdd v,
            ⟨trivial, fun h ↦ hv (congrArg Multiplicative.toAdd h)⟩, rfl⟩⟩
      rwa [himg] at hm
    rw [heq_f, ← tendsto_map'_iff, heq_nhds]
  rw [hiff]
  constructor
  · intro hlim
    have hlim' : Tendsto (fun v : EuclideanSpace ℝ (Fin n₁) ↦
        ‖v - Multiplicative.toAdd x₀‖⁻¹ *
          ‖φ v - φ (Multiplicative.toAdd x₀) - A (v - Multiplicative.toAdd x₀)‖)
        (𝓝 (Multiplicative.toAdd x₀)) (𝓝 0) := by
      rw [Metric.tendsto_nhds] at hlim ⊢
      intro ε hε
      filter_upwards [eventually_nhdsWithin_iff.mp (hlim ε hε)] with v hv
      by_cases hveq : v = Multiplicative.toAdd x₀
      · rw [hveq, sub_self, norm_zero, inv_zero, zero_mul, dist_self]; exact hε
      · simpa [div_eq_inv_mul, mul_comm] using hv hveq
    exact hlim'
  · intro hlim
    have hlim' := hlim.mono_left (nhdsWithin_le_nhds (s := {Multiplicative.toAdd x₀}ᶜ))
    change Tendsto (fun v ↦ ‖φ v - φ (Multiplicative.toAdd x₀) - A (v - Multiplicative.toAdd x₀)‖ /
        ‖v - Multiplicative.toAdd x₀‖) (𝓝[≠] Multiplicative.toAdd x₀) (𝓝 0)
    exact hlim'.congr (fun v ↦ by
      rw [div_eq_inv_mul, mul_comm, map_sub])


end Witnesses

end CarnotGroup
