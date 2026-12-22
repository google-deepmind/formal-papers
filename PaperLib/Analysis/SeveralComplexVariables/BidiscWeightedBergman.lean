/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Weighted Bergman Spaces $A^p_\alpha(\mathbb{D}^2)$ on the Bidisc

Constructs the normalized area measure and weighted Bergman area measure
$\mathrm{d}V_\alpha(z_1, z_2) = (1 - |z_1|^2)^\alpha (1 - |z_2|^2)^\alpha\,\mathrm{d}A(z_1)\,
\mathrm{d}A(z_2)$ on the open unit bidisc $\mathbb{D}^2 \subset \mathbb{C}^2$, together with
the weighted Bergman spaces `Complex.BidiscWeightedBergmanSpace p α` ($1 \le p < \infty$,
$\alpha > -1$).

## Main declarations

* `Complex.bidisc`, `Complex.distinguishedBoundary`:
  the open unit bidisc $\mathbb{D}^2$ and its distinguished boundary $\mathbb{T}^2$.
* `Complex.bidiscAreaMeasure`, `Complex.weightedBidiscMeasure`,
  `Complex.weightedBidiscMeasure_eq_prod`,
  `Complex.measurePreserving_rot_weightedDiskAreaMeasure`,
  `Complex.measurePreserving_rot_weightedBidiscMeasure`:
  normalized product area measure, weighted bidisc measure, product decomposition, and
  torus rotation invariance.
* `Complex.norm_rpow_le_ball_average_of_differentiableOn`,
  `Complex.norm_rpow_le_bidisc_average_of_differentiableOn`:
  one- and two-dimensional subharmonic area mean-value inequalities for holomorphic functions.
* `Complex.BidiscWeightedBergmanSpace`,
  `Complex.BidiscWeightedBergmanSpace.mkOfDifferentiableOn`,
  `Complex.BidiscWeightedBergmanSpace.toLp`,
  `Complex.BidiscWeightedBergmanSpace.prodFun`,
  `Complex.BidiscWeightedBergmanSpace.norm_prodFun`,
  `Complex.BidiscWeightedBergmanSpace.monomial`,
  `Complex.BidiscWeightedBergmanSpace.exists_norm_eval_le_on_compact`,
  `Complex.BidiscWeightedBergmanSpace.instCompleteSpace`:
  Banach space structure, `Lp` linear isometry, tensor products of one-dimensional Bergman
  functions, interior point-evaluation bounds, and completeness.

## References

* Athanasios Beslikas, *Composition Operators and Rational Inner Functions II: Boundedness
  between two different Bergman Spaces*, arXiv:2509.04366 (2025) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

/-! ### Bidisc Geometry and Weighted Bidisc Measure -/

section BidiscMeasure

/-- The open unit bidisc $\mathbb{D}^2 = B(0, 1) \times B(0, 1) \subset \mathbb{C}^2$. -/
def bidisc : Set (ℂ × ℂ) :=
  ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1

/-- Definitional expansion of `Complex.bidisc`. -/
theorem bidisc_def : bidisc = ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := by rfl

/-- Membership characterization for `Complex.bidisc`. -/
@[simp, grind =]
theorem mem_bidisc_iff {z : ℂ × ℂ} : z ∈ bidisc ↔ ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 := by
  simp [bidisc, Metric.mem_ball, dist_zero_right]

/-- `Complex.bidisc` is open in `ℂ × ℂ`. -/
theorem isOpen_bidisc : IsOpen bidisc :=
  isOpen_ball.prod isOpen_ball

/-- `Complex.bidisc` is measurable. -/
theorem measurableSet_bidisc : MeasurableSet bidisc :=
  isOpen_bidisc.measurableSet

/-- Closure of `Complex.bidisc` in `ℂ × ℂ`. -/
theorem closure_bidisc : closure bidisc = closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := by
  rw [bidisc_def, closure_prod_eq, closure_ball (0 : ℂ) one_ne_zero]

/-- Membership characterization for `closure Complex.bidisc`. -/
@[simp, grind =]
theorem mem_closure_bidisc_iff {z : ℂ × ℂ} :
    z ∈ closure bidisc ↔ ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 := by
  rw [closure_bidisc]
  simp [Metric.mem_closedBall, dist_zero_right]

/-- `Complex.bidisc` is connected. -/
theorem isConnected_bidisc : IsConnected bidisc :=
  (convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr zero_lt_one) |>.prod
    ((convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr zero_lt_one))

/-- The distinguished boundary $\mathbb{T}^2 = S(0, 1) \times S(0, 1) \subset \mathbb{C}^2$. -/
def distinguishedBoundary : Set (ℂ × ℂ) :=
  sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1

/-- Definitional expansion of `Complex.distinguishedBoundary`. -/
theorem distinguishedBoundary_def :
    distinguishedBoundary = sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 := by rfl

/-- Membership characterization for `Complex.distinguishedBoundary`. -/
@[simp, grind =]
theorem mem_distinguishedBoundary_iff {ζ : ℂ × ℂ} :
    ζ ∈ distinguishedBoundary ↔ ‖ζ.1‖ = 1 ∧ ‖ζ.2‖ = 1 := by
  simp [distinguishedBoundary]

/-- The distinguished boundary is a subset of the topological boundary `frontier Complex.bidisc`. -/
theorem distinguishedBoundary_subset_frontier_bidisc :
    distinguishedBoundary ⊆ frontier bidisc := by
  intro ζ hζ
  rw [mem_distinguishedBoundary_iff] at hζ
  rw [frontier, isOpen_bidisc.interior_eq]
  refine ⟨mem_closure_bidisc_iff.mpr ⟨hζ.1.le, hζ.2.le⟩, ?_⟩
  rw [mem_bidisc_iff]
  intro h
  linarith [h.1, hζ.1]

/-- Normalized product area probability measure
$\mathrm{d}A(z_1)\,\mathrm{d}A(z_2)$ on the open unit bidisc. -/
def bidiscAreaMeasure : Measure (ℂ × ℂ) :=
  diskAreaMeasure.prod diskAreaMeasure

/-- Definitional expansion of `Complex.bidiscAreaMeasure`. -/
theorem bidiscAreaMeasure_def : bidiscAreaMeasure = diskAreaMeasure.prod diskAreaMeasure := by rfl

/-- `Complex.bidiscAreaMeasure` is a probability measure on `ℂ × ℂ`. -/
instance instIsProbabilityMeasureBidiscAreaMeasure :
    IsProbabilityMeasure bidiscAreaMeasure := by
  rw [bidiscAreaMeasure_def]
  infer_instance

/-- Explicit scaling formula for `Complex.bidiscAreaMeasure` in terms of Lebesgue measure. -/
theorem bidiscAreaMeasure_eq_smul_volume :
    bidiscAreaMeasure = ENNReal.ofReal (Real.pi⁻¹ * Real.pi⁻¹) • volume.restrict bidisc := by
  rw [bidiscAreaMeasure_def, diskAreaMeasure_def, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), bidisc_def,
    Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- `Complex.bidiscAreaMeasure` is concentrated on `Complex.bidisc`. -/
theorem ae_mem_bidisc_bidiscAreaMeasure : ∀ᵐ z ∂bidiscAreaMeasure, z ∈ bidisc := by
  rw [bidiscAreaMeasure_def, bidisc_def]
  have h1 : ∀ᵐ z : ℂ × ℂ ∂diskAreaMeasure.prod diskAreaMeasure, z.1 ∈ ball (0 : ℂ) 1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst ae_mem_ball_diskAreaMeasure
  have h2 : ∀ᵐ z : ℂ × ℂ ∂diskAreaMeasure.prod diskAreaMeasure, z.2 ∈ ball (0 : ℂ) 1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ae_mem_ball_diskAreaMeasure
  filter_upwards [h1, h2] with z hz1 hz2 using ⟨hz1, hz2⟩

private lemma measurable_bidisc_weight (α : ℝ) :
    Measurable (fun z : ℂ × ℂ ↦ ENNReal.ofReal ((1 - ‖z.1‖ ^ 2) ^ α * (1 - ‖z.2‖ ^ 2) ^ α)) := by
  have h1 : Measurable (fun z : ℂ × ℂ ↦ (1 - ‖z.1‖ ^ 2) ^ α) :=
    ((continuous_const.sub (continuous_norm.comp continuous_fst |>.pow 2)).measurable).pow_const α
  have h2 : Measurable (fun z : ℂ × ℂ ↦ (1 - ‖z.2‖ ^ 2) ^ α) :=
    ((continuous_const.sub (continuous_norm.comp continuous_snd |>.pow 2)).measurable).pow_const α
  exact ENNReal.measurable_ofReal.comp (h1.mul h2)

/-- The weighted Bergman area measure
$\mathrm{d}V_\alpha(z_1, z_2) = (1 - |z_1|^2)^\alpha (1 - |z_2|^2)^\alpha\,
\mathrm{d}A(z_1)\,\mathrm{d}A(z_2)$ on the open unit bidisc. -/
def weightedBidiscMeasure (α : ℝ) : Measure (ℂ × ℂ) :=
  bidiscAreaMeasure.withDensity
    (fun z ↦ ENNReal.ofReal ((1 - ‖z.1‖ ^ 2) ^ α * (1 - ‖z.2‖ ^ 2) ^ α))

/-- Definitional expansion of `Complex.weightedBidiscMeasure`. -/
theorem weightedBidiscMeasure_def (α : ℝ) :
    weightedBidiscMeasure α =
      bidiscAreaMeasure.withDensity
        (fun z ↦ ENNReal.ofReal ((1 - ‖z.1‖ ^ 2) ^ α * (1 - ‖z.2‖ ^ 2) ^ α)) := by
  rfl

/-- At weight `α = 0`, `Complex.weightedBidiscMeasure 0` agrees with `Complex.bidiscAreaMeasure`. -/
@[simp]
theorem weightedBidiscMeasure_zero : weightedBidiscMeasure 0 = bidiscAreaMeasure := by
  rw [weightedBidiscMeasure_def]
  have h1 : (fun z : ℂ × ℂ ↦
      ENNReal.ofReal ((1 - ‖z.1‖ ^ 2) ^ (0 : ℝ) * (1 - ‖z.2‖ ^ 2) ^ (0 : ℝ))) = 1 := by
    funext z; simp
  rw [h1, withDensity_one]

/-- `Complex.weightedBidiscMeasure α` is concentrated on `Complex.bidisc`. -/
theorem ae_mem_bidisc_weightedBidiscMeasure (α : ℝ) :
    ∀ᵐ z ∂weightedBidiscMeasure α, z ∈ bidisc :=
  (withDensity_absolutelyContinuous _ _).ae_le ae_mem_bidisc_bidiscAreaMeasure

/-- Restricting `Complex.weightedBidiscMeasure α` to `Complex.bidisc` leaves it unchanged. -/
theorem weightedBidiscMeasure_restrict_bidisc (α : ℝ) :
    (weightedBidiscMeasure α).restrict bidisc = weightedBidiscMeasure α :=
  Measure.restrict_eq_self_of_ae_mem (ae_mem_bidisc_weightedBidiscMeasure α)

private lemma weightedBidiscMeasure_prod_set (α : ℝ) {s t : Set ℂ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    weightedBidiscMeasure α (s ×ˢ t) =
      weightedDiskAreaMeasure α s * weightedDiskAreaMeasure α t := by
  rw [weightedBidiscMeasure_def, withDensity_apply _ (hs.prod ht), bidiscAreaMeasure_def,
    setLIntegral_prod _ (measurable_bidisc_weight α).aemeasurable]
  have hw1 : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α)
  have hinner : ∀ z₁ : ℂ,
      ∫⁻ z₂ in t, ENNReal.ofReal ((1 - ‖z₁‖ ^ 2) ^ α * (1 - ‖z₂‖ ^ 2) ^ α) ∂diskAreaMeasure =
        ENNReal.ofReal ((1 - ‖z₁‖ ^ 2) ^ α) * weightedDiskAreaMeasure α t := fun z₁ ↦ by
    have hae : (fun z₂ : ℂ ↦ ENNReal.ofReal ((1 - ‖z₁‖ ^ 2) ^ α * (1 - ‖z₂‖ ^ 2) ^ α)) =ᵐ[
        diskAreaMeasure.restrict t]
        (fun z₂ : ℂ ↦
          ENNReal.ofReal ((1 - ‖z₁‖ ^ 2) ^ α) * ENNReal.ofReal ((1 - ‖z₂‖ ^ 2) ^ α)) := by
      filter_upwards [ae_restrict_of_ae ae_mem_ball_diskAreaMeasure] with z₂ hz₂
      rw [Metric.mem_ball, dist_zero_right] at hz₂
      have hp2 : 0 ≤ (1 - ‖z₂‖ ^ 2) ^ α := Real.rpow_nonneg (by nlinarith [norm_nonneg z₂]) _
      rw [mul_comm, ENNReal.ofReal_mul hp2, mul_comm]
    rw [lintegral_congr_ae hae, lintegral_const_mul _ hw1, weightedDiskAreaMeasure_def,
      withDensity_apply _ ht]
  simp_rw [hinner]
  rw [lintegral_mul_const _ hw1, weightedDiskAreaMeasure_def, withDensity_apply _ hs]

/-- Total mass of `Complex.weightedBidiscMeasure α` for `-1 < α`:
`weightedBidiscMeasure α univ = ENNReal.ofReal (1 / (α + 1) ^ 2)`. -/
theorem weightedBidiscMeasure_univ (α : ℝ) [Fact (-1 < α)] :
    weightedBidiscMeasure α univ = ENNReal.ofReal (1 / (α + 1) ^ 2) := by
  have hα : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  rw [← univ_prod_univ, weightedBidiscMeasure_prod_set α MeasurableSet.univ MeasurableSet.univ,
    weightedDiskAreaMeasure_univ α, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

/-- For `-1 < α`, `Complex.weightedBidiscMeasure α` is a finite measure. -/
instance instIsFiniteMeasureWeightedBidiscMeasure (α : ℝ) [Fact (-1 < α)] :
    IsFiniteMeasure (weightedBidiscMeasure α) :=
  ⟨by rw [weightedBidiscMeasure_univ α]; exact ENNReal.ofReal_lt_top⟩

/-- Product factorization of `Complex.weightedBidiscMeasure α` for `-1 < α`:
`weightedBidiscMeasure α = (weightedDiskAreaMeasure α).prod (weightedDiskAreaMeasure α)`. -/
theorem weightedBidiscMeasure_eq_prod (α : ℝ) [Fact (-1 < α)] :
    weightedBidiscMeasure α = (weightedDiskAreaMeasure α).prod (weightedDiskAreaMeasure α) := by
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [weightedBidiscMeasure_prod_set α hs ht, Measure.prod_prod]

/-- Real total mass of `Complex.weightedBidiscMeasure α` for `-1 < α`. -/
theorem weightedBidiscMeasure_real_univ (α : ℝ) [Fact (-1 < α)] :
    (weightedBidiscMeasure α).real univ = 1 / (α + 1) ^ 2 := by
  have hα : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  rw [Measure.real, weightedBidiscMeasure_univ α, ENNReal.toReal_ofReal (by positivity)]

/-- Integral against `Complex.weightedBidiscMeasure α` expressed via `Complex.bidiscAreaMeasure`. -/
theorem integral_weightedBidiscMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (g : ℂ × ℂ → E) :
    ∫ z, g z ∂weightedBidiscMeasure α =
      ∫ z, ((1 - ‖z.1‖ ^ 2) ^ α * (1 - ‖z.2‖ ^ 2) ^ α) • g z ∂bidiscAreaMeasure := by
  rw [weightedBidiscMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_bidisc_weight α)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_mem_bidisc_bidiscAreaMeasure.mono fun z hz ↦ ?_)
  dsimp only
  rw [mem_bidisc_iff] at hz
  have hp1 : 0 ≤ (1 - ‖z.1‖ ^ 2) ^ α := Real.rpow_nonneg (by nlinarith [norm_nonneg z.1]) _
  have hp2 : 0 ≤ (1 - ‖z.2‖ ^ 2) ^ α := Real.rpow_nonneg (by nlinarith [norm_nonneg z.2]) _
  rw [ENNReal.toReal_ofReal (mul_nonneg hp1 hp2)]

/-- Rotation `z ↦ u * z` (`‖u‖ = 1`) preserves `Complex.diskAreaMeasure`. -/
theorem measurePreserving_rot_diskAreaMeasure {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z : ℂ ↦ u * z) diskAreaMeasure diskAreaMeasure := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  let L : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toLinearEquiv :=
        { toFun := fun z ↦ u * z
          map_add' := mul_add u
          map_smul' := fun r z ↦ by
            simp only [Complex.real_smul, RingHom.id_apply]
            ring
          invFun := fun z ↦ u⁻¹ * z
          left_inv := fun z ↦ by simp [hu0]
          right_inv := fun z ↦ by simp [hu0] }
      norm_map' := fun z ↦ by
        change ‖u * z‖ = ‖z‖
        rw [norm_mul, hu, one_mul] }
  have hvol : MeasurePreserving (fun z : ℂ ↦ u * z) volume volume := L.measurePreserving
  have hpre : (fun z : ℂ ↦ u * z) ⁻¹' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    ext z; simp [Metric.mem_ball, dist_zero_right, hu]
  have hemb : MeasurableEmbedding (fun z : ℂ ↦ u * z) :=
    (Homeomorph.mulLeft₀ u hu0).measurableEmbedding
  have hrest : MeasurePreserving (fun z : ℂ ↦ u * z)
      (volume.restrict (ball (0 : ℂ) 1)) (volume.restrict (ball (0 : ℂ) 1)) := by
    have h := hvol.restrict_preimage_emb hemb (ball (0 : ℂ) 1)
    rwa [hpre] at h
  rw [diskAreaMeasure_def]
  exact hrest.smul_measure _

/-- Rotation `z ↦ u * z` (`‖u‖ = 1`) preserves `Complex.weightedDiskAreaMeasure α`. -/
theorem measurePreserving_rot_weightedDiskAreaMeasure (α : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z : ℂ ↦ u * z)
      (weightedDiskAreaMeasure α) (weightedDiskAreaMeasure α) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hbase := measurePreserving_rot_diskAreaMeasure hu
  refine ⟨hbase.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hbase.measurable hs, weightedDiskAreaMeasure_def,
    withDensity_apply _ (hbase.measurable hs), withDensity_apply _ hs]
  have hemb : MeasurableEmbedding (fun z : ℂ ↦ u * z) :=
    (Homeomorph.mulLeft₀ u hu0).measurableEmbedding
  rw [← hbase.setLIntegral_comp_preimage_emb hemb
    (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) s]
  refine setLIntegral_congr_fun (hbase.measurable hs) fun z _ ↦ ?_
  rw [norm_mul, hu, one_mul]

/-- Bi-rotation `(z₁, z₂) ↦ (u₁ * z₁, u₂ * z₂)` (`‖u₁‖ = ‖u₂‖ = 1`) preserves
`Complex.weightedBidiscMeasure α` for `-1 < α`. -/
theorem measurePreserving_rot_weightedBidiscMeasure (α : ℝ) [Fact (-1 < α)]
    {u₁ u₂ : ℂ} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    MeasurePreserving (fun z : ℂ × ℂ ↦ (u₁ * z.1, u₂ * z.2))
      (weightedBidiscMeasure α) (weightedBidiscMeasure α) := by
  rw [weightedBidiscMeasure_eq_prod α]
  exact (measurePreserving_rot_weightedDiskAreaMeasure α hu₁).prod
    (measurePreserving_rot_weightedDiskAreaMeasure α hu₂)

end BidiscMeasure

/-! ### One- and Two-Dimensional Subharmonic Area Mean-Value Inequalities -/

section SubharmonicMeanValue

private lemma setIntegral_ball_affine {f : ℂ → ℝ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r) :
    ∫ ζ in ball (0 : ℂ) 1, f (z₀ + (r : ℂ) * ζ) =
      (r ^ 2)⁻¹ * ∫ w in ball z₀ r, f w := by
  have hsmul : ∀ ζ : ℂ, z₀ + (r : ℂ) * ζ = z₀ + r • ζ := fun ζ ↦ by
    rw [Complex.real_smul]
  simp_rw [hsmul]
  rw [← integral_indicator isOpen_ball.measurableSet,
    ← integral_indicator isOpen_ball.measurableSet]
  have hrewrite : (fun ζ : ℂ ↦ (ball (0 : ℂ) 1).indicator (fun ζ ↦ f (z₀ + r • ζ)) ζ) =
      fun ζ : ℂ ↦ (ball (0 : ℂ) r).indicator (fun u ↦ f (z₀ + u)) (r • ζ) := by
    funext ζ
    by_cases hζ : ζ ∈ ball (0 : ℂ) 1
    · have hrζ : r • ζ ∈ ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right] at hζ ⊢
        rw [norm_smul, Real.norm_of_nonneg hr.le]; nlinarith
      rw [indicator_of_mem hζ, indicator_of_mem hrζ]
    · have hrζ : r • ζ ∉ ball (0 : ℂ) r := by
        intro h
        apply hζ
        rw [Metric.mem_ball, dist_zero_right] at h ⊢
        rw [norm_smul, Real.norm_of_nonneg hr.le] at h
        nlinarith
      rw [indicator_of_notMem hζ, indicator_of_notMem hrζ]
  rw [hrewrite, Measure.integral_comp_smul volume
    (fun u : ℂ ↦ (ball (0 : ℂ) r).indicator (fun u ↦ f (z₀ + u)) u) r,
    Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr)), smul_eq_mul]
  congr 1
  have htrans : (fun u : ℂ ↦ (ball (0 : ℂ) r).indicator (fun u ↦ f (z₀ + u)) u) =
      fun u : ℂ ↦ (ball z₀ r).indicator f (z₀ + u) := by
    funext u
    have hiff : u ∈ ball (0 : ℂ) r ↔ z₀ + u ∈ ball z₀ r := by
      simp [Metric.mem_ball, dist_eq_norm]
    by_cases hu : u ∈ ball (0 : ℂ) r
    · rw [indicator_of_mem hu, indicator_of_mem (hiff.mp hu)]
    · rw [indicator_of_notMem hu, indicator_of_notMem (mt hiff.mpr hu)]
  rw [htrans, integral_add_left_eq_self ((ball z₀ r).indicator f) z₀]

private lemma integrableOn_ball_affine {f : ℂ → ℝ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (ball z₀ r) volume) :
    IntegrableOn (fun ζ ↦ f (z₀ + (r : ℂ) * ζ)) (ball (0 : ℂ) 1) volume := by
  have hsmul : (fun ζ : ℂ ↦ f (z₀ + (r : ℂ) * ζ)) = fun ζ ↦ f (z₀ + r • ζ) := by
    funext ζ; rw [Complex.real_smul]
  rw [hsmul, ← integrable_indicator_iff isOpen_ball.measurableSet]
  have hf' : Integrable ((ball z₀ r).indicator f) volume :=
    (integrable_indicator_iff isOpen_ball.measurableSet).mpr hf
  have hrewrite : (ball (0 : ℂ) 1).indicator (fun ζ : ℂ ↦ f (z₀ + r • ζ)) =
      fun ζ : ℂ ↦ (ball z₀ r).indicator f (z₀ + r • ζ) := by
    funext ζ
    have hiff : ζ ∈ ball (0 : ℂ) 1 ↔ z₀ + r • ζ ∈ ball z₀ r := by
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hr.le]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    by_cases hζ : ζ ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hζ, indicator_of_mem (hiff.mp hζ)]
    · rw [indicator_of_notMem hζ, indicator_of_notMem (mt hiff.mpr hζ)]
  rw [hrewrite]
  have h1 : Integrable (fun u : ℂ ↦ (ball z₀ r).indicator f (z₀ + u)) volume :=
    hf'.comp_add_left z₀
  exact h1.comp_smul hr.ne'

/-- One-dimensional subharmonic area mean-value inequality: if `g : ℂ → ℂ` is holomorphic on
`Metric.ball z₀ r` (`r > 0`) and `w ↦ ‖g w‖ ^ p` (`1 ≤ p`) is integrable on `Metric.ball z₀ r`,
then `‖g z₀‖ ^ p ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ p`. -/
theorem norm_rpow_le_ball_average_of_differentiableOn {p : ℝ} (hp : 1 ≤ p)
    {g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball z₀ r))
    (hint : IntegrableOn (fun w ↦ ‖g w‖ ^ p) (ball z₀ r) volume) :
    ‖g z₀‖ ^ p ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in ball z₀ r, ‖g w‖ ^ p := by
  have _ : Fact (1 ≤ p) := ⟨hp⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hα0 : Fact ((-1 : ℝ) < 0) := ⟨by norm_num⟩
  let h : ℂ → ℂ := fun ζ ↦ g (z₀ + (r : ℂ) * ζ)
  have hmaps : MapsTo (fun ζ : ℂ ↦ z₀ + (r : ℂ) * ζ) (ball (0 : ℂ) 1) (ball z₀ r) := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_of_nonneg hr.le]
    nlinarith
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    hg.comp ((differentiableOn_const z₀).add ((differentiableOn_const (r : ℂ)).mul
      differentiableOn_id)) hmaps
  have hh_int_vol : IntegrableOn (fun ζ ↦ ‖h ζ‖ ^ p) (ball (0 : ℂ) 1) volume :=
    integrableOn_ball_affine hr hint
  have hh_memLp : MemLp h (ENNReal.ofReal p) (weightedDiskAreaMeasure 0) := by
    rw [weightedDiskAreaMeasure_zero]
    have hmeas : AEStronglyMeasurable h diskAreaMeasure := by
      rw [diskAreaMeasure_def]
      exact (hh_diff.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet).smul_measure _
    refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hp0.le, diskAreaMeasure_def]
    exact hh_int_vol.smul_measure ENNReal.ofReal_ne_top
  let F : DiskWeightedBergmanSpace p 0 :=
    DiskWeightedBergmanSpace.mkOfDifferentiableOn p 0 h hh_diff hh_memLp
  have h0 : F 0 = g z₀ := by
    rw [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p 0 h hh_diff hh_memLp
      (Metric.mem_ball_self zero_lt_one)]
    simp [h]
  have hnorm := DiskWeightedBergmanSpace.norm_apply_zero_le F
  rw [h0, zero_add, Real.one_rpow, one_mul] at hnorm
  have hpow : ‖g z₀‖ ^ p ≤ ‖F‖ ^ p := Real.rpow_le_rpow (norm_nonneg _) hnorm hp0.le
  rw [DiskWeightedBergmanSpace.norm_rpow_eq_setIntegral_ball] at hpow
  have hcongr : ∫ ζ in ball (0 : ℂ) 1, ‖F ζ‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ (0 : ℝ) =
      ∫ ζ in ball (0 : ℂ) 1, ‖g (z₀ + (r : ℂ) * ζ)‖ ^ p := by
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun ζ hζ ↦ ?_
    rw [Real.rpow_zero, mul_one,
      DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p 0 h hh_diff hh_memLp hζ]
  rw [hcongr, setIntegral_ball_affine (f := fun w ↦ ‖g w‖ ^ p) hr, ← mul_assoc, ← mul_inv] at hpow
  exact hpow

/-- Two-dimensional subharmonic area mean-value inequality on a product of discs: if
`f : ℂ × ℂ → ℂ` is holomorphic on `ball z₁ r₁ ×ˢ ball z₂ r₂` (`r₁, r₂ > 0`) and
`w ↦ ‖f w‖ ^ p` (`1 ≤ p`) is integrable on `ball z₁ r₁ ×ˢ ball z₂ r₂`, then
`‖f (z₁, z₂)‖ ^ p ≤ (Real.pi * r₁ ^ 2 * (Real.pi * r₂ ^ 2))⁻¹ *
∫ w in ball z₁ r₁ ×ˢ ball z₂ r₂, ‖f w‖ ^ p`. -/
theorem norm_rpow_le_bidisc_average_of_differentiableOn {p : ℝ} (hp : 1 ≤ p)
    {f : ℂ × ℂ → ℂ} {z₁ z₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : DifferentiableOn ℂ f (ball z₁ r₁ ×ˢ ball z₂ r₂))
    (hint : IntegrableOn (fun w ↦ ‖f w‖ ^ p) (ball z₁ r₁ ×ˢ ball z₂ r₂) volume) :
    ‖f (z₁, z₂)‖ ^ p ≤
      (Real.pi * r₁ ^ 2 * (Real.pi * r₂ ^ 2))⁻¹ *
        ∫ w in ball z₁ r₁ ×ˢ ball z₂ r₂, ‖f w‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hint_prod : Integrable (fun w : ℂ × ℂ ↦ ‖f w‖ ^ p)
      ((volume.restrict (ball z₁ r₁)).prod (volume.restrict (ball z₂ r₂))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have h1 : ∀ w₁ ∈ ball z₁ r₁, IntegrableOn (fun w₂ ↦ ‖f (w₁, w₂)‖ ^ p) (ball z₂ r₂) volume →
      ‖f (w₁, z₂)‖ ^ p ≤ (Real.pi * r₂ ^ 2)⁻¹ * ∫ w₂ in ball z₂ r₂, ‖f (w₁, w₂)‖ ^ p := by
    intro w₁ hw₁ hw₁_int
    have hslice : DifferentiableOn ℂ (fun w₂ ↦ f (w₁, w₂)) (ball z₂ r₂) :=
      hf.comp ((differentiableOn_const w₁).prodMk differentiableOn_id)
        (fun w₂ hw₂ ↦ ⟨hw₁, hw₂⟩)
    exact norm_rpow_le_ball_average_of_differentiableOn hp hr₂ hslice hw₁_int
  have hslice_ae : ∀ᵐ w₁ ∂volume.restrict (ball z₁ r₁),
      IntegrableOn (fun w₂ ↦ ‖f (w₁, w₂)‖ ^ p) (ball z₂ r₂) volume :=
    hint_prod.prod_right_ae
  have havg_int : IntegrableOn (fun w₁ ↦ ∫ w₂ in ball z₂ r₂, ‖f (w₁, w₂)‖ ^ p)
      (ball z₁ r₁) volume := hint_prod.integral_prod_left
  have hz2_slice_diff : DifferentiableOn ℂ (fun w₁ ↦ f (w₁, z₂)) (ball z₁ r₁) :=
    hf.comp (differentiableOn_id.prodMk (differentiableOn_const z₂))
      (fun w₁ hw₁ ↦ ⟨hw₁, Metric.mem_ball_self hr₂⟩)
  have hz2_slice_int : IntegrableOn (fun w₁ ↦ ‖f (w₁, z₂)‖ ^ p) (ball z₁ r₁) volume := by
    refine Integrable.mono' (havg_int.const_mul (Real.pi * r₂ ^ 2)⁻¹) ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable
        (hz2_slice_diff.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
        isOpen_ball.measurableSet
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hslice_ae] with w₁ hw₁ hw₁_int
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact h1 w₁ hw₁ hw₁_int
  have hstep1 : ‖f (z₁, z₂)‖ ^ p ≤
      (Real.pi * r₁ ^ 2)⁻¹ * ∫ w₁ in ball z₁ r₁, ‖f (w₁, z₂)‖ ^ p :=
    norm_rpow_le_ball_average_of_differentiableOn hp hr₁ hz2_slice_diff hz2_slice_int
  have hstep2 : ∫ w₁ in ball z₁ r₁, ‖f (w₁, z₂)‖ ^ p ≤
      (Real.pi * r₂ ^ 2)⁻¹ * ∫ w₁ in ball z₁ r₁, ∫ w₂ in ball z₂ r₂, ‖f (w₁, w₂)‖ ^ p := by
    rw [← integral_const_mul]
    refine integral_mono_ae hz2_slice_int (havg_int.const_mul (Real.pi * r₂ ^ 2)⁻¹) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hslice_ae] with w₁ hw₁ hw₁_int
    exact h1 w₁ hw₁ hw₁_int
  have hfub : ∫ w₁ in ball z₁ r₁, ∫ w₂ in ball z₂ r₂, ‖f (w₁, w₂)‖ ^ p =
      ∫ w in ball z₁ r₁ ×ˢ ball z₂ r₂, ‖f w‖ ^ p := by
    rw [← integral_prod (fun w : ℂ × ℂ ↦ ‖f w‖ ^ p) hint_prod,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  calc ‖f (z₁, z₂)‖ ^ p
      ≤ (Real.pi * r₁ ^ 2)⁻¹ * ∫ w₁ in ball z₁ r₁, ‖f (w₁, z₂)‖ ^ p := hstep1
    _ ≤ (Real.pi * r₁ ^ 2)⁻¹ *
          ((Real.pi * r₂ ^ 2)⁻¹ * ∫ w₁ in ball z₁ r₁, ∫ w₂ in ball z₂ r₂, ‖f (w₁, w₂)‖ ^ p) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = (Real.pi * r₁ ^ 2 * (Real.pi * r₂ ^ 2))⁻¹ *
          ∫ w in ball z₁ r₁ ×ˢ ball z₂ r₂, ‖f w‖ ^ p := by
        rw [hfub, ← mul_assoc, ← mul_inv]

end SubharmonicMeanValue

/-! ### The Weighted Bergman Space `BidiscWeightedBergmanSpace p α` -/

/-- The weighted Bergman space $A^p_\alpha(\mathbb{D}^2)$ of holomorphic functions on
`Complex.bidisc` (normalized to `0` outside `Complex.bidisc`) belonging to
$L^p(\mathbb{D}^2, \mathrm{d}V_\alpha)$. -/
structure BidiscWeightedBergmanSpace (p α : ℝ) where
  /-- The underlying function `ℂ × ℂ → ℂ`, normalized to vanish outside `Complex.bidisc`. -/
  toFun : ℂ × ℂ → ℂ
  /-- Holomorphicity on the open unit bidisc `Complex.bidisc`. -/
  differentiableOn' : DifferentiableOn ℂ toFun bidisc
  /-- `L^p` integrability with respect to `Complex.weightedBidiscMeasure α`. -/
  memLp' : MemLp toFun (ENNReal.ofReal p) (weightedBidiscMeasure α)
  /-- Normalization to `0` outside `Complex.bidisc`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ × ℂ⦄, z ∉ bidisc → toFun z = 0

namespace BidiscWeightedBergmanSpace

section BasicAPI

variable {p α : ℝ}

/-- `FunLike` instance viewing an element of `BidiscWeightedBergmanSpace p α` as a function
`ℂ × ℂ → ℂ`. -/
instance instFunLike : FunLike (BidiscWeightedBergmanSpace p α) (ℂ × ℂ) ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- Evaluation of a `BidiscWeightedBergmanSpace` constructor. -/
@[simp, grind =]
theorem coe_mk (f : ℂ × ℂ → ℂ) (hf : DifferentiableOn ℂ f bidisc)
    (hm : MemLp f (ENNReal.ofReal p) (weightedBidiscMeasure α))
    (h0 : ∀ ⦃z : ℂ × ℂ⦄, z ∉ bidisc → f z = 0) (z : ℂ × ℂ) :
    (⟨f, hf, hm, h0⟩ : BidiscWeightedBergmanSpace p α) z = f z := by rfl

/-- Every element of `BidiscWeightedBergmanSpace p α` is holomorphic on `Complex.bidisc`. -/
theorem differentiableOn (f : BidiscWeightedBergmanSpace p α) :
    DifferentiableOn ℂ f bidisc :=
  f.differentiableOn'

/-- Every element of `BidiscWeightedBergmanSpace p α` is continuous on `Complex.bidisc`. -/
theorem continuousOn (f : BidiscWeightedBergmanSpace p α) : ContinuousOn f bidisc :=
  f.differentiableOn.continuousOn

/-- Every element of `BidiscWeightedBergmanSpace p α` belongs to
`MemLp _ (ENNReal.ofReal p) (weightedBidiscMeasure α)`. -/
theorem memLp (f : BidiscWeightedBergmanSpace p α) :
    MemLp f (ENNReal.ofReal p) (weightedBidiscMeasure α) :=
  f.memLp'

/-- Every element of `BidiscWeightedBergmanSpace p α` vanishes outside `Complex.bidisc`. -/
@[simp, grind =]
theorem eq_zero_of_notMem (f : BidiscWeightedBergmanSpace p α) {z : ℂ × ℂ} (hz : z ∉ bidisc) :
    f z = 0 :=
  f.eq_zero_of_notMem' hz

/-- Two elements of `BidiscWeightedBergmanSpace p α` are equal iff they agree on
`Complex.bidisc`. -/
@[ext]
theorem ext {f g : BidiscWeightedBergmanSpace p α} (h : ∀ z ∈ bidisc, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ bidisc
  · exact h z hz
  · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- Construct an element of `BidiscWeightedBergmanSpace p α` from any holomorphic `L^p` function
on `Complex.bidisc` by extending it by `0` outside `Complex.bidisc`. -/
def mkOfDifferentiableOn (p α : ℝ) (f : ℂ × ℂ → ℂ) (hf : DifferentiableOn ℂ f bidisc)
    (hm : MemLp f (ENNReal.ofReal p) (weightedBidiscMeasure α)) :
    BidiscWeightedBergmanSpace p α where
  toFun := bidisc.indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  memLp' := hm.ae_eq <|
    (ae_mem_bidisc_weightedBidiscMeasure α).mono fun _ hz ↦ (indicator_of_mem hz f).symm
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

/-- Definitional expansion of `BidiscWeightedBergmanSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (p α : ℝ) (f : ℂ × ℂ → ℂ) (hf : DifferentiableOn ℂ f bidisc)
    (hm : MemLp f (ENNReal.ofReal p) (weightedBidiscMeasure α)) (z : ℂ × ℂ) :
    mkOfDifferentiableOn p α f hf hm z = bidisc.indicator f z := by rfl

/-- Evaluation of `BidiscWeightedBergmanSpace.mkOfDifferentiableOn` inside `Complex.bidisc`. -/
@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (p α : ℝ) (f : ℂ × ℂ → ℂ)
    (hf : DifferentiableOn ℂ f bidisc)
    (hm : MemLp f (ENNReal.ofReal p) (weightedBidiscMeasure α))
    {z : ℂ × ℂ} (hz : z ∈ bidisc) :
    mkOfDifferentiableOn p α f hf hm z = f z := by
  rw [mkOfDifferentiableOn_def, indicator_of_mem hz]

/-- Evaluation of `BidiscWeightedBergmanSpace.mkOfDifferentiableOn` outside `Complex.bidisc`. -/
theorem mkOfDifferentiableOn_apply_of_notMem (p α : ℝ) (f : ℂ × ℂ → ℂ)
    (hf : DifferentiableOn ℂ f bidisc)
    (hm : MemLp f (ENNReal.ofReal p) (weightedBidiscMeasure α))
    {z : ℂ × ℂ} (hz : z ∉ bidisc) :
    mkOfDifferentiableOn p α f hf hm z = 0 := by
  rw [mkOfDifferentiableOn_def, indicator_of_notMem hz]

/-- Zero element of `BidiscWeightedBergmanSpace p α`. -/
instance instZero : Zero (BidiscWeightedBergmanSpace p α) :=
  ⟨⟨0, differentiableOn_const 0, MemLp.zero, fun _ _ ↦ rfl⟩⟩

/-- Addition on `BidiscWeightedBergmanSpace p α`. -/
instance instAdd : Add (BidiscWeightedBergmanSpace p α) :=
  ⟨fun f g ↦ ⟨fun z ↦ f z + g z, f.differentiableOn.add g.differentiableOn,
    f.memLp.add g.memLp, fun z hz ↦ by rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz,
      add_zero]⟩⟩

/-- Negation on `BidiscWeightedBergmanSpace p α`. -/
instance instNeg : Neg (BidiscWeightedBergmanSpace p α) :=
  ⟨fun f ↦ ⟨fun z ↦ -f z, f.differentiableOn.neg, f.memLp.neg,
    fun z hz ↦ by rw [f.eq_zero_of_notMem hz, neg_zero]⟩⟩

/-- Subtraction on `BidiscWeightedBergmanSpace p α`. -/
instance instSub : Sub (BidiscWeightedBergmanSpace p α) :=
  ⟨fun f g ↦ ⟨fun z ↦ f z - g z, f.differentiableOn.sub g.differentiableOn,
    f.memLp.sub g.memLp, fun z hz ↦ by rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz,
      sub_zero]⟩⟩

/-- Complex scalar multiplication on `BidiscWeightedBergmanSpace p α`. -/
instance instSMulComplex : SMul ℂ (BidiscWeightedBergmanSpace p α) :=
  ⟨fun c f ↦ ⟨fun z ↦ c * f z, (differentiableOn_const c).mul f.differentiableOn,
    f.memLp.const_smul c, fun z hz ↦ by rw [f.eq_zero_of_notMem hz, mul_zero]⟩⟩

/-- Real scalar multiplication on `BidiscWeightedBergmanSpace p α`. -/
instance instSMulReal : SMul ℝ (BidiscWeightedBergmanSpace p α) :=
  ⟨fun r f ↦ (r : ℂ) • f⟩

@[simp, grind =]
theorem zero_apply (z : ℂ × ℂ) : (0 : BidiscWeightedBergmanSpace p α) z = 0 := by rfl

@[simp, grind =]
theorem add_apply (f g : BidiscWeightedBergmanSpace p α) (z : ℂ × ℂ) :
    (f + g) z = f z + g z := by rfl

@[simp, grind =]
theorem neg_apply (f : BidiscWeightedBergmanSpace p α) (z : ℂ × ℂ) : (-f) z = -f z := by rfl

@[simp, grind =]
theorem sub_apply (f g : BidiscWeightedBergmanSpace p α) (z : ℂ × ℂ) :
    (f - g) z = f z - g z := by rfl

@[simp, grind =]
theorem smul_apply (c : ℂ) (f : BidiscWeightedBergmanSpace p α) (z : ℂ × ℂ) :
    (c • f) z = c * f z := by rfl

@[simp, grind =]
theorem real_smul_apply (r : ℝ) (f : BidiscWeightedBergmanSpace p α) (z : ℂ × ℂ) :
    (r • f) z = (r : ℂ) * f z := by rfl

/-- `AddCommGroup` structure on `BidiscWeightedBergmanSpace p α`. -/
instance instAddCommGroup : AddCommGroup (BidiscWeightedBergmanSpace p α) where
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ _ ↦ sub_eq_add_neg _ _

/-- Complex `Module` structure on `BidiscWeightedBergmanSpace p α`. -/
instance instModuleComplex : Module ℂ (BidiscWeightedBergmanSpace p α) where
  one_smul _ := ext fun _ _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ _ ↦ zero_mul _

/-- Real `Module` structure on `BidiscWeightedBergmanSpace p α`. -/
instance instModuleReal : Module ℝ (BidiscWeightedBergmanSpace p α) where
  one_smul _ := ext fun _ _ ↦ by simp
  mul_smul _ _ _ := ext fun _ _ ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ _ ↦ by simp
  smul_add _ _ _ := ext fun _ _ ↦ by simp
  add_smul _ _ _ := ext fun _ _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ _ ↦ by simp

/-- Scalar tower `ℝ → ℂ → BidiscWeightedBergmanSpace p α`. -/
instance instIsScalarTowerRealComplex :
    IsScalarTower ℝ ℂ (BidiscWeightedBergmanSpace p α) where
  smul_assoc r c f := ext fun z _ ↦ by simp [Complex.real_smul, mul_assoc]

/-- The canonical `ℂ`-linear embedding of `BidiscWeightedBergmanSpace p α` into
`Lp ℂ (ENNReal.ofReal p) (weightedBidiscMeasure α)`. -/
def toLpLinearMap (p α : ℝ) :
    BidiscWeightedBergmanSpace p α →ₗ[ℂ]
      Lp ℂ (ENNReal.ofReal p) (weightedBidiscMeasure α) where
  toFun f := f.memLp.toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (f + g).memLp,
      Lp.coeFn_add (f.memLp.toLp f) (g.memLp.toLp g),
      MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]; rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (c • f).memLp,
      Lp.coeFn_smul c (f.memLp.toLp f), MemLp.coeFn_toLp f.memLp] with z hcf hsmul hf
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]; rfl

/-- The canonical embedding `toLpLinearMap p α` is injective. -/
theorem toLpLinearMap_injective (p α : ℝ) : Function.Injective (toLpLinearMap p α) := by
  intro f g hfg
  have hcoe : ((f.memLp.toLp f : Lp ℂ (ENNReal.ofReal p) (weightedBidiscMeasure α)) : ℂ × ℂ → ℂ) =
      ((g.memLp.toLp g : Lp ℂ (ENNReal.ofReal p) (weightedBidiscMeasure α)) : ℂ × ℂ → ℂ) := by
    change ((toLpLinearMap p α f :
        Lp ℂ (ENNReal.ofReal p) (weightedBidiscMeasure α)) : ℂ × ℂ → ℂ) =
      ((toLpLinearMap p α g :
        Lp ℂ (ENNReal.ofReal p) (weightedBidiscMeasure α)) : ℂ × ℂ → ℂ)
    rw [hfg]
  have hae : (f : ℂ × ℂ → ℂ) =ᵐ[weightedBidiscMeasure α] (g : ℂ × ℂ → ℂ) := by
    filter_upwards [MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z hf hg
    rw [← hf, ← hg, hcoe]
  have hae_area : (f : ℂ × ℂ → ℂ) =ᵐ[bidiscAreaMeasure] (g : ℂ × ℂ → ℂ) := by
    rw [weightedBidiscMeasure_def] at hae
    filter_upwards [(ae_withDensity_iff (measurable_bidisc_weight α)).mp hae,
      ae_mem_bidisc_bidiscAreaMeasure] with z hz hzB
    rw [mem_bidisc_iff] at hzB
    have hpos : 0 < (1 - ‖z.1‖ ^ 2) ^ α * (1 - ‖z.2‖ ^ 2) ^ α :=
      mul_pos (Real.rpow_pos_of_pos (by nlinarith [norm_nonneg z.1]) α)
        (Real.rpow_pos_of_pos (by nlinarith [norm_nonneg z.2]) α)
    exact hz (ENNReal.ofReal_pos.mpr hpos).ne'
  rw [bidiscAreaMeasure_eq_smul_volume] at hae_area
  have hne : ENNReal.ofReal (Real.pi⁻¹ * Real.pi⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr Real.pi_pos) (inv_pos.mpr Real.pi_pos))).ne'
  exact ext (Measure.eqOn_open_of_ae_eq (Measure.absolutelyContinuous_smul hne hae_area)
    isOpen_bidisc f.continuousOn g.continuousOn)

end BasicAPI

/-! ### Monomials -/

section Monomials

variable (p α : ℝ) [Fact (-1 < α)]

/-- The bivariate analytic monomial $(z_1, z_2) \mapsto z_1^m z_2^n$ in
`BidiscWeightedBergmanSpace p α` for `-1 < α`. -/
def monomial (m n : ℕ) : BidiscWeightedBergmanSpace p α :=
  mkOfDifferentiableOn p α (fun z ↦ z.1 ^ m * z.2 ^ n)
    ((differentiableOn_fst.pow m).mul (differentiableOn_snd.pow n)) <|
    MemLp.of_bound
      ((continuous_fst.pow m).mul (continuous_snd.pow n)).aestronglyMeasurable 1 <|
      (ae_mem_bidisc_weightedBidiscMeasure α).mono fun z hz ↦ by
        rw [mem_bidisc_iff] at hz
        rw [norm_mul, norm_pow, norm_pow]
        have h1 : ‖z.1‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.1.le
        have h2 : ‖z.2‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.2.le
        nlinarith [pow_nonneg (norm_nonneg z.1) m, pow_nonneg (norm_nonneg z.2) n]

/-- Definitional expansion of `BidiscWeightedBergmanSpace.monomial`. -/
theorem monomial_def (m n : ℕ) (z : ℂ × ℂ) :
    monomial p α m n z = bidisc.indicator (fun w : ℂ × ℂ ↦ w.1 ^ m * w.2 ^ n) z := by rfl

/-- Evaluation of `BidiscWeightedBergmanSpace.monomial` inside `Complex.bidisc`. -/
@[simp, grind =]
theorem monomial_apply_of_mem (m n : ℕ) {z : ℂ × ℂ} (hz : z ∈ bidisc) :
    monomial p α m n z = z.1 ^ m * z.2 ^ n :=
  mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz

/-- Evaluation of `BidiscWeightedBergmanSpace.monomial` outside `Complex.bidisc`. -/
theorem monomial_apply_of_notMem (m n : ℕ) {z : ℂ × ℂ} (hz : z ∉ bidisc) :
    monomial p α m n z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem p α _ _ _ hz

/-- `BidiscWeightedBergmanSpace p α` is nontrivial for `-1 < α`. -/
instance instNontrivial : Nontrivial (BidiscWeightedBergmanSpace p α) :=
  ⟨⟨monomial p α 0 0, 0, fun h ↦ by
    have h0 := congr_arg (fun f : BidiscWeightedBergmanSpace p α ↦ f (0, 0)) h
    have hmem : ((0 : ℂ), (0 : ℂ)) ∈ bidisc := by simp [mem_bidisc_iff]
    rw [monomial_apply_of_mem p α 0 0 hmem, zero_apply] at h0
    norm_num at h0⟩⟩

end Monomials

/-! ### Normed and Banach Space Structure -/

section NormedStructure

variable (p α : ℝ) [Fact (1 ≤ p)]

private lemma p_pos : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

private lemma ofReal_p_ne_zero : ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (p_pos p)).ne'

/-- `NormedAddCommGroup` structure on `BidiscWeightedBergmanSpace p α` induced by its embedding
into `Lp ℂ (ENNReal.ofReal p) (weightedBidiscMeasure α)`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (BidiscWeightedBergmanSpace p α) :=
  NormedAddCommGroup.induced (BidiscWeightedBergmanSpace p α)
    (Lp ℂ (ENNReal.ofReal p) (weightedBidiscMeasure α))
    (toLpLinearMap p α).toAddMonoidHom (toLpLinearMap_injective p α)

/-- Complex `NormedSpace` structure on `BidiscWeightedBergmanSpace p α`. -/
instance instNormedSpace : NormedSpace ℂ (BidiscWeightedBergmanSpace p α) :=
  NormedSpace.induced ℂ (BidiscWeightedBergmanSpace p α)
    (Lp ℂ (ENNReal.ofReal p) (weightedBidiscMeasure α))
    (toLpLinearMap p α)

/-- Real `NormedSpace` structure on `BidiscWeightedBergmanSpace p α`. -/
instance instNormedSpaceReal : NormedSpace ℝ (BidiscWeightedBergmanSpace p α) :=
  NormedSpace.restrictScalars ℝ ℂ (BidiscWeightedBergmanSpace p α)

/-- The canonical linear isometry
`BidiscWeightedBergmanSpace p α →ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal p) (weightedBidiscMeasure α)`. -/
def toLp :
    BidiscWeightedBergmanSpace p α →ₗᵢ[ℂ]
      Lp ℂ (ENNReal.ofReal p) (weightedBidiscMeasure α) where
  toLinearMap := toLpLinearMap p α
  norm_map' _ := rfl

end NormedStructure

section NormedLemmas

/-- Definitional expansion of `BidiscWeightedBergmanSpace.toLp`. -/
theorem toLp_def {p α : ℝ} (f : BidiscWeightedBergmanSpace p α) [Fact (1 ≤ p)] :
    toLp p α f = f.memLp.toLp f := by rfl

/-- `toLp p α f` agrees almost everywhere with `f` under `Complex.weightedBidiscMeasure α`. -/
theorem toLp_coeFn_ae {p α : ℝ} (f : BidiscWeightedBergmanSpace p α) [Fact (1 ≤ p)] :
    (toLp p α f : ℂ × ℂ → ℂ) =ᵐ[weightedBidiscMeasure α] f :=
  f.memLp.coeFn_toLp

/-- The norm of `f : BidiscWeightedBergmanSpace p α` equals its `eLpNorm`. -/
theorem norm_eq_eLpNorm {p α : ℝ} (f : BidiscWeightedBergmanSpace p α) [Fact (1 ≤ p)] :
    ‖f‖ = (eLpNorm (f : ℂ × ℂ → ℂ) (ENNReal.ofReal p) (weightedBidiscMeasure α)).toReal := by
  change ‖f.memLp.toLp f‖ = _
  exact Lp.norm_toLp f f.memLp

/-- For `f : BidiscWeightedBergmanSpace p α`, `z ↦ ‖f z‖ ^ p` is integrable against
`Complex.weightedBidiscMeasure α`. -/
theorem integrable_norm_rpow {p α : ℝ} (f : BidiscWeightedBergmanSpace p α) [Fact (1 ≤ p)] :
    Integrable (fun z ↦ ‖f z‖ ^ p) (weightedBidiscMeasure α) := by
  simpa [ENNReal.toReal_ofReal (p_pos p).le] using
    f.memLp.integrable_norm_rpow (ofReal_p_ne_zero p) ENNReal.ofReal_ne_top

/-- The `p`-th power of the weighted bidisc Bergman norm equals the integral of `‖f z‖ ^ p`
against `Complex.weightedBidiscMeasure α`. -/
theorem norm_rpow_eq_integral {p α : ℝ} (f : BidiscWeightedBergmanSpace p α) [Fact (1 ≤ p)] :
    ‖f‖ ^ p = ∫ z, ‖f z‖ ^ p ∂weightedBidiscMeasure α := by
  have hp0 : 0 < p := p_pos p
  rw [norm_eq_eLpNorm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ofReal_p_ne_zero p) ENNReal.ofReal_ne_top
      f.memLp.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) f.integrable_norm_rpow.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]

/-- Explicit `bidiscAreaMeasure` integral formula for `‖f‖ ^ p`. -/
theorem norm_rpow_eq_integral_bidiscAreaMeasure {p α : ℝ}
    (f : BidiscWeightedBergmanSpace p α) [Fact (1 ≤ p)] :
    ‖f‖ ^ p =
      ∫ z, ‖f z‖ ^ p * ((1 - ‖z.1‖ ^ 2) ^ α * (1 - ‖z.2‖ ^ 2) ^ α) ∂bidiscAreaMeasure := by
  rw [norm_rpow_eq_integral, integral_weightedBidiscMeasure_eq]
  refine integral_congr_ae (ae_mem_bidisc_bidiscAreaMeasure.mono fun z _ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- Explicit Lebesgue set integral over `Complex.bidisc` for `‖f‖ ^ p`. -/
theorem norm_rpow_eq_setIntegral_bidisc {p α : ℝ}
    (f : BidiscWeightedBergmanSpace p α) [Fact (1 ≤ p)] :
    ‖f‖ ^ p =
      (Real.pi⁻¹ * Real.pi⁻¹) *
        ∫ z in bidisc, ‖f z‖ ^ p * ((1 - ‖z.1‖ ^ 2) ^ α * (1 - ‖z.2‖ ^ 2) ^ α) := by
  rw [norm_rpow_eq_integral_bidiscAreaMeasure, bidiscAreaMeasure_eq_smul_volume,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- Tensor product `(z₁, z₂) ↦ f z₁ * g z₂` of two one-dimensional weighted Bergman functions
in `BidiscWeightedBergmanSpace p α` (for `-1 < α`). -/
def prodFun {p α : ℝ} (f g : DiskWeightedBergmanSpace p α) [Fact (1 ≤ p)] [Fact (-1 < α)] :
    BidiscWeightedBergmanSpace p α :=
  mkOfDifferentiableOn p α (fun z ↦ f z.1 * g z.2)
    ((f.differentiableOn.comp differentiableOn_fst fun z hz ↦ by
        rw [bidisc_def] at hz; exact hz.1).mul
      (g.differentiableOn.comp differentiableOn_snd fun z hz ↦ by
        rw [bidisc_def] at hz; exact hz.2)) <| by
    have hp0 : 0 < p := p_pos p
    have hcont : ContinuousOn (fun z : ℂ × ℂ ↦ f z.1 * g z.2) bidisc :=
      (f.continuousOn.comp continuousOn_fst fun z hz ↦ by
          rw [bidisc_def] at hz; exact hz.1).mul
        (g.continuousOn.comp continuousOn_snd fun z hz ↦ by
          rw [bidisc_def] at hz; exact hz.2)
    have hmeas : AEStronglyMeasurable (fun z : ℂ × ℂ ↦ f z.1 * g z.2)
        (weightedBidiscMeasure α) := by
      rw [← weightedBidiscMeasure_restrict_bidisc α]
      exact hcont.aestronglyMeasurable measurableSet_bidisc
    refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hp0.le, weightedBidiscMeasure_eq_prod α]
    have hmul : (fun z : ℂ × ℂ ↦ ‖f z.1 * g z.2‖ ^ p) =
        fun z : ℂ × ℂ ↦ ‖f z.1‖ ^ p * ‖g z.2‖ ^ p := by
      funext z
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    rw [hmul]
    exact f.integrable_norm_rpow.mul_prod g.integrable_norm_rpow

/-- Definitional expansion of `BidiscWeightedBergmanSpace.prodFun`. -/
theorem prodFun_def {p α : ℝ} (f g : DiskWeightedBergmanSpace p α) [Fact (1 ≤ p)]
    [Fact (-1 < α)] (z : ℂ × ℂ) :
    prodFun f g z = bidisc.indicator (fun w : ℂ × ℂ ↦ f w.1 * g w.2) z := by rfl

/-- Evaluation of `BidiscWeightedBergmanSpace.prodFun` inside `Complex.bidisc`. -/
@[simp, grind =]
theorem prodFun_apply_of_mem {p α : ℝ} (f g : DiskWeightedBergmanSpace p α) [Fact (1 ≤ p)]
    [Fact (-1 < α)] {z : ℂ × ℂ} (hz : z ∈ bidisc) :
    prodFun f g z = f z.1 * g z.2 :=
  mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz

/-- Evaluation of `BidiscWeightedBergmanSpace.prodFun` outside `Complex.bidisc`. -/
theorem prodFun_apply_of_notMem {p α : ℝ} (f g : DiskWeightedBergmanSpace p α) [Fact (1 ≤ p)]
    [Fact (-1 < α)] {z : ℂ × ℂ} (hz : z ∉ bidisc) :
    prodFun f g z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem p α _ _ _ hz

/-- Multiplicativity of the norm on tensor products: `‖prodFun f g‖ = ‖f‖ * ‖g‖`. -/
theorem norm_prodFun {p α : ℝ} (f g : DiskWeightedBergmanSpace p α) [Fact (1 ≤ p)]
    [Fact (-1 < α)] :
    ‖prodFun f g‖ = ‖f‖ * ‖g‖ := by
  have hp0 : 0 < p := p_pos p
  have hpow : ‖prodFun f g‖ ^ p = (‖f‖ * ‖g‖) ^ p := by
    rw [norm_rpow_eq_integral, Real.mul_rpow (norm_nonneg f) (norm_nonneg g),
      f.norm_rpow_eq_integral, g.norm_rpow_eq_integral, weightedBidiscMeasure_eq_prod α,
      ← integral_prod_mul]
    refine integral_congr_ae ?_
    have hae := ae_mem_bidisc_weightedBidiscMeasure α
    rw [weightedBidiscMeasure_eq_prod α] at hae
    filter_upwards [hae] with z hz
    rw [prodFun_apply_of_mem f g hz, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact (Real.rpow_left_inj (norm_nonneg _) (mul_nonneg (norm_nonneg f) (norm_nonneg g))
    hp0.ne').mp hpow

end NormedLemmas

/-! ### Point-Evaluation Bounds and Completeness -/

section PointEvaluationAndCompleteness

variable (p α : ℝ) [Fact (1 ≤ p)]

/-- Uniform pointwise bound on any compact subset of `Complex.bidisc`. -/
theorem exists_norm_eval_le_on_compact {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKsub : K ⊆ bidisc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : BidiscWeightedBergmanSpace p α, ∀ z ∈ K, ‖f z‖ ≤ C * ‖f‖ := by
  have hp0 : 0 < p := p_pos p
  by_cases hne : K.Nonempty
  · have hcont_r : Continuous (fun z : ℂ × ℂ ↦ max ‖z.1‖ ‖z.2‖) :=
      (continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)
    obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne hcont_r.continuousOn
    let R : ℝ := max ‖z₀.1‖ ‖z₀.2‖
    have hR_lt : R < 1 := by
      have hz₀B := mem_bidisc_iff.mp (hKsub hz₀)
      exact max_lt hz₀B.1 hz₀B.2
    have hR_nn : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
    let r : ℝ := (1 - R) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    let m : ℝ := min ((1 - (R + r) ^ 2) ^ α) 1
    have hRr_lt : R + r < 1 := by dsimp only [r]; linarith
    have hRr_pos : 0 < 1 - (R + r) ^ 2 := by nlinarith
    have hm_pos : 0 < m := lt_min (Real.rpow_pos_of_pos hRr_pos α) zero_lt_one
    let C : ℝ :=
      ((Real.pi * r ^ 2 * (Real.pi * r ^ 2))⁻¹ * (Real.pi * Real.pi / m ^ 2)) ^ (1 / p)
    have hC_nn : 0 ≤ C := Real.rpow_nonneg (by positivity) _
    refine ⟨C, hC_nn, fun f z hz ↦ ?_⟩
    have hz_le : max ‖z.1‖ ‖z.2‖ ≤ R := hmax hz
    have hsub : ball z.1 r ×ˢ ball z.2 r ⊆ bidisc := by
      intro w hw
      rw [mem_bidisc_iff]
      have hw1 : ‖w.1‖ < R + r := by
        have h1 : ‖w.1 - z.1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw.1
        have h2 : ‖z.1‖ ≤ R := (le_max_left _ _).trans hz_le
        calc ‖w.1‖ = ‖(w.1 - z.1) + z.1‖ := by ring_nf
          _ ≤ ‖w.1 - z.1‖ + ‖z.1‖ := norm_add_le _ _
          _ < R + r := by linarith
      have hw2 : ‖w.2‖ < R + r := by
        have h1 : ‖w.2 - z.2‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw.2
        have h2 : ‖z.2‖ ≤ R := (le_max_right _ _).trans hz_le
        calc ‖w.2‖ = ‖(w.2 - z.2) + z.2‖ := by ring_nf
          _ ≤ ‖w.2 - z.2‖ + ‖z.2‖ := norm_add_le _ _
          _ < R + r := by linarith
      exact ⟨hw1.trans hRr_lt, hw2.trans hRr_lt⟩
    have hw_lb : ∀ w ∈ ball z.1 r ×ˢ ball z.2 r,
        m ^ 2 ≤ (1 - ‖w.1‖ ^ 2) ^ α * (1 - ‖w.2‖ ^ 2) ^ α := by
      intro w hw
      have hw1 : ‖w.1‖ < R + r := by
        have h1 : ‖w.1 - z.1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw.1
        have h2 : ‖z.1‖ ≤ R := (le_max_left _ _).trans hz_le
        calc ‖w.1‖ = ‖(w.1 - z.1) + z.1‖ := by ring_nf
          _ ≤ ‖w.1 - z.1‖ + ‖z.1‖ := norm_add_le _ _
          _ < R + r := by linarith
      have hw2 : ‖w.2‖ < R + r := by
        have h1 : ‖w.2 - z.2‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw.2
        have h2 : ‖z.2‖ ≤ R := (le_max_right _ _).trans hz_le
        calc ‖w.2‖ = ‖(w.2 - z.2) + z.2‖ := by ring_nf
          _ ≤ ‖w.2 - z.2‖ + ‖z.2‖ := norm_add_le _ _
          _ < R + r := by linarith
      have h1_lo : 1 - (R + r) ^ 2 ≤ 1 - ‖w.1‖ ^ 2 := by nlinarith [norm_nonneg w.1]
      have h1_hi : 1 - ‖w.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w.1]
      have h2_lo : 1 - (R + r) ^ 2 ≤ 1 - ‖w.2‖ ^ 2 := by nlinarith [norm_nonneg w.2]
      have h2_hi : 1 - ‖w.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w.2]
      have hm1 : m ≤ (1 - ‖w.1‖ ^ 2) ^ α := by
        by_cases hα : 0 ≤ α
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow hRr_pos.le h1_lo hα)
        · push Not at hα
          have h1 : (1 : ℝ) ≤ (1 - ‖w.1‖ ^ 2) ^ α := by
            simpa using Real.rpow_le_rpow_of_nonpos (by linarith) h1_hi hα.le
          exact (min_le_right _ _).trans h1
      have hm2 : m ≤ (1 - ‖w.2‖ ^ 2) ^ α := by
        by_cases hα : 0 ≤ α
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow hRr_pos.le h2_lo hα)
        · push Not at hα
          have h2 : (1 : ℝ) ≤ (1 - ‖w.2‖ ^ 2) ^ α := by
            simpa using Real.rpow_le_rpow_of_nonpos (by linarith) h2_hi hα.le
          exact (min_le_right _ _).trans h2
      rw [sq]
      exact mul_le_mul hm1 hm2 hm_pos.le (hm_pos.le.trans hm1)
    have hint_weighted : IntegrableOn
        (fun w : ℂ × ℂ ↦ ‖f w‖ ^ p * ((1 - ‖w.1‖ ^ 2) ^ α * (1 - ‖w.2‖ ^ 2) ^ α))
        bidisc volume := by
      have hi := f.integrable_norm_rpow
      rw [weightedBidiscMeasure_def] at hi
      have hi2 : Integrable
          (fun w : ℂ × ℂ ↦ ((1 - ‖w.1‖ ^ 2) ^ α * (1 - ‖w.2‖ ^ 2) ^ α) • (‖f w‖ ^ p))
          bidiscAreaMeasure := by
        have h := (integrable_withDensity_iff_integrable_smul₀'
          (measurable_bidisc_weight α).aemeasurable
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hi
        refine h.congr (ae_mem_bidisc_bidiscAreaMeasure.mono fun w hw ↦ ?_)
        rw [mem_bidisc_iff] at hw
        have hp1 : 0 ≤ (1 - ‖w.1‖ ^ 2) ^ α := Real.rpow_nonneg (by nlinarith [norm_nonneg w.1]) _
        have hp2 : 0 ≤ (1 - ‖w.2‖ ^ 2) ^ α := Real.rpow_nonneg (by nlinarith [norm_nonneg w.2]) _
        simp [ENNReal.toReal_ofReal (mul_nonneg hp1 hp2)]
      rw [bidiscAreaMeasure_eq_smul_volume] at hi2
      have hne : ENNReal.ofReal (Real.pi⁻¹ * Real.pi⁻¹) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hi3 := (integrable_smul_measure hne ENNReal.ofReal_ne_top).mp hi2
      exact hi3.congr (Eventually.of_forall fun w ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
    have hpt_le : ∀ w ∈ ball z.1 r ×ˢ ball z.2 r,
        ‖f w‖ ^ p ≤ (m ^ 2)⁻¹ * (‖f w‖ ^ p * ((1 - ‖w.1‖ ^ 2) ^ α * (1 - ‖w.2‖ ^ 2) ^ α)) := by
      intro w hw
      have hle := mul_le_mul_of_nonneg_left (hw_lb w hw) (Real.rpow_nonneg (norm_nonneg (f w)) p)
      have hinv := mul_le_mul_of_nonneg_left hle (inv_pos.mpr (sq_pos_of_pos hm_pos)).le
      have hlhs : (m ^ 2)⁻¹ * (‖f w‖ ^ p * m ^ 2) = ‖f w‖ ^ p := by
        rw [mul_left_comm, inv_mul_cancel₀ (sq_pos_of_pos hm_pos).ne', mul_one]
      rwa [hlhs] at hinv
    have hint_ball :
        IntegrableOn (fun w : ℂ × ℂ ↦ ‖f w‖ ^ p) (ball z.1 r ×ˢ ball z.2 r) volume := by
      refine Integrable.mono' ((hint_weighted.mono_set hsub).const_mul (m ^ 2)⁻¹) ?_ ?_
      · exact ContinuousOn.aestronglyMeasurable
          ((f.continuousOn.mono hsub).norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
          (isOpen_ball.prod isOpen_ball).measurableSet
      · filter_upwards [ae_restrict_mem (isOpen_ball.prod isOpen_ball).measurableSet] with w hw
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hpt_le w hw
    have hmvp := norm_rpow_le_bidisc_average_of_differentiableOn (Fact.out : 1 ≤ p) hr_pos hr_pos
      (f.differentiableOn.mono hsub) hint_ball
    have hint_le : ∫ w in ball z.1 r ×ˢ ball z.2 r, ‖f w‖ ^ p ≤
        (Real.pi * Real.pi / m ^ 2) * ‖f‖ ^ p := by
      have h1 : ∫ w in ball z.1 r ×ˢ ball z.2 r, ‖f w‖ ^ p ≤
          (m ^ 2)⁻¹ * ∫ w in ball z.1 r ×ˢ ball z.2 r,
            ‖f w‖ ^ p * ((1 - ‖w.1‖ ^ 2) ^ α * (1 - ‖w.2‖ ^ 2) ^ α) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hint_ball ((hint_weighted.mono_set hsub).const_mul (m ^ 2)⁻¹)
          (isOpen_ball.prod isOpen_ball).measurableSet fun w hw ↦ hpt_le w hw
      have h2 : ∫ w in ball z.1 r ×ˢ ball z.2 r,
            ‖f w‖ ^ p * ((1 - ‖w.1‖ ^ 2) ^ α * (1 - ‖w.2‖ ^ 2) ^ α) ≤
          ∫ w in bidisc, ‖f w‖ ^ p * ((1 - ‖w.1‖ ^ 2) ^ α * (1 - ‖w.2‖ ^ 2) ^ α) := by
        refine setIntegral_mono_set hint_weighted ?_ (ae_of_all _ fun _ hw ↦ hsub hw)
        filter_upwards [ae_restrict_mem measurableSet_bidisc] with w hw
        rw [mem_bidisc_iff] at hw
        exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (mul_nonneg (Real.rpow_nonneg (by nlinarith [norm_nonneg w.1]) _)
            (Real.rpow_nonneg (by nlinarith [norm_nonneg w.2]) _))
      have h3 : ∫ w in bidisc, ‖f w‖ ^ p * ((1 - ‖w.1‖ ^ 2) ^ α * (1 - ‖w.2‖ ^ 2) ^ α) =
          (Real.pi * Real.pi) * ‖f‖ ^ p := by
        rw [f.norm_rpow_eq_setIntegral_bidisc]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi]
      calc ∫ w in ball z.1 r ×ˢ ball z.2 r, ‖f w‖ ^ p
          ≤ (m ^ 2)⁻¹ * ∫ w in ball z.1 r ×ˢ ball z.2 r,
              ‖f w‖ ^ p * ((1 - ‖w.1‖ ^ 2) ^ α * (1 - ‖w.2‖ ^ 2) ^ α) := h1
        _ ≤ (m ^ 2)⁻¹ * ∫ w in bidisc,
              ‖f w‖ ^ p * ((1 - ‖w.1‖ ^ 2) ^ α * (1 - ‖w.2‖ ^ 2) ^ α) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (Real.pi * Real.pi / m ^ 2) * ‖f‖ ^ p := by rw [h3]; ring
    have hpow : ‖f z‖ ^ p ≤ (C * ‖f‖) ^ p := by
      rw [Real.mul_rpow hC_nn (norm_nonneg f)]
      have hCp : C ^ p = (Real.pi * r ^ 2 * (Real.pi * r ^ 2))⁻¹ * (Real.pi * Real.pi / m ^ 2) := by
        dsimp only [C]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
      rw [hCp, mul_assoc]
      exact hmvp.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg f)) hp0).mp hpow
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun _ _ hz ↦ (hne ▸ hz).elim⟩

/-- `BidiscWeightedBergmanSpace p α` ($1 \le p < \infty$, $\alpha > -1$) is a complete normed
space (Banach space). -/
instance instCompleteSpace : CompleteSpace (BidiscWeightedBergmanSpace p α) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    ((toLp p α).isometry.uniformContinuous.comp_cauchySeq hf)
  have hunif : ∀ K : Set (ℂ × ℂ), K ⊆ bidisc → IsCompact K →
      UniformCauchySeqOn (fun n z ↦ f n z) atTop K := fun K hKsub hK ↦ by
    obtain ⟨C, _, hC⟩ := exists_norm_eval_le_on_compact p α hK hKsub
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / (C + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hbound := hC (f m - f n) z hz; rw [sub_apply, ← dist_eq_norm] at hbound
    calc dist (f m z) (f n z) ≤ C * ‖f m - f n‖ := hbound
      _ ≤ (C + 1) * dist (f m) (f n) := by
        rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let g : ℂ × ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hpoint : ∀ z ∈ bidisc, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := fun z hz ↦
    ((hunif {z} (singleton_subset_iff.mpr hz) isCompact_singleton).cauchySeq
      (mem_singleton z)).tendsto_limUnder
  have hg_diff : DifferentiableOn ℂ g bidisc := by
    intro z hz
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_bidisc z hz
    have hcl_sub : closedBall z (r / 2) ⊆ bidisc :=
      (closedBall_subset_ball (by linarith)).trans hr_sub
    have hunif_cl : TendstoUniformlyOn (fun n z ↦ f n z) g atTop (closedBall z (r / 2)) :=
      (hunif (closedBall z (r / 2)) hcl_sub (isCompact_closedBall z (r / 2)))
        |>.tendstoUniformlyOn_of_tendsto fun w hw ↦ hpoint w (hcl_sub hw)
    have hunif_ball : TendstoUniformlyOn (fun n z ↦ f n z) g atTop (ball z (r / 2)) :=
      hunif_cl.mono ball_subset_closedBall
    have hdiff_ball : DifferentiableOn ℂ g (ball z (r / 2)) :=
      hunif_ball.differentiableOn
        (Eventually.of_forall fun n ↦ (f n).differentiableOn.mono
          (ball_subset_closedBall.trans hcl_sub)) isOpen_ball
    exact (hdiff_ball.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith))))
      |>.differentiableWithinAt
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hu_ae : (u : ℂ × ℂ → ℂ) =ᵐ[weightedBidiscMeasure α] g := by
    filter_upwards [hns_lim, ae_all_iff.mpr fun n ↦ (f n).toLp_coeFn_ae,
      ae_mem_bidisc_weightedBidiscMeasure α] with z hz hzf hzB
    exact tendsto_nhds_unique hz
      (((hpoint z hzB).comp hns.tendsto_atTop).congr fun n ↦ (hzf (ns n)).symm)
  let F : BidiscWeightedBergmanSpace p α :=
    mkOfDifferentiableOn p α g hg_diff ((Lp.memLp u).ae_eq hu_ae)
  have hF_toLp : toLp p α F = u := by
    apply Lp.ext
    filter_upwards [F.toLp_coeFn_ae, hu_ae, ae_mem_bidisc_weightedBidiscMeasure α] with z h1 h2 hzB
    rw [h1, mkOfDifferentiableOn_apply_of_mem p α _ _ _ hzB, ← h2]
  refine ⟨F, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn
  rw [← (toLp p α).isometry.dist_eq, hF_toLp]; exact hn

end PointEvaluationAndCompleteness

end BidiscWeightedBergmanSpace

end Complex
