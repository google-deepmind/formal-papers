module

public import PaperLib.Analysis.BochnerCompactness.GaugedCone
public import PaperLib.Analysis.BochnerCompactness.KolmogorovRiesz

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cone-Valued Bochner `Lᵖ` Compactness and Chen–Jüngel–Liu Criterion

This module develops cone-valued Bochner `Lᵖ` membership (`MeasureTheory.MemLpCone`) and the
associated `Lᵖ` gauge norm (`MeasureTheory.lpGaugeNorm`), proves the compactness criterion for
families bounded in a compactly gauged cone (`MeasureTheory.totallyBounded_of_memLpCone`),
deduces the Chen–Jüngel–Liu compactness theorem for compatibly embedded spaces
(`MeasureTheory.totallyBounded_range_of_memLpCone_of_equicontinuous_compatible`) and its
continuous-embedding corollary
(`MeasureTheory.totallyBounded_of_memLpCone_of_equicontinuous_compLp`), and provides an
infinite-dimensional Sobolev witness on `W^{1,2}_0(0, 1) ↪ L²(0, 1)`.

## Main declarations

* `MeasureTheory.MemLpCone`, `MeasureTheory.memLpCone_def`, `MeasureTheory.memLpCone_zero`,
  `MeasureTheory.MemLpCone.congr_ae`, `MeasureTheory.MemLpCone.memLp`,
  `MeasureTheory.MemLpCone.of_ae_mem_ofLinearMap`: cone-valued `Lᵖ` membership, a.e.-invariance,
  ambient `Lᵖ` membership for compactly gauged cones, and the linear-operator bridge.
* `MeasureTheory.lpGaugeNorm`, `MeasureTheory.lpGaugeNorm_def`, `MeasureTheory.lpGaugeNorm_zero`,
  `MeasureTheory.lpGaugeNorm_nonneg`, `MeasureTheory.lpGaugeNorm_congr_ae`,
  `MeasureTheory.lpGaugeNorm_smul`, `MeasureTheory.lpGaugeNorm_comp_add_right`,
  `MeasureTheory.lpGaugeNorm_eq_rpow_integral`,
  `MeasureTheory.MemLpCone.lpGaugeNorm_eq_eLpNorm_toReal`,
  `MeasureTheory.MemLpCone.eLpNorm_le_mul_lpGaugeNorm`: `Lᵖ` gauge norm and its homogeneity,
  translation-invariance, integral, and domination identities.
* `MeasureTheory.totallyBounded_of_memLpCone`: cone-valued Bochner `Lᵖ` compactness criterion on
  finite-dimensional real normed spaces with additive Haar measure (`1 ≤ p < ∞`).
* `MeasureTheory.totallyBounded_range_of_memLpCone_of_equicontinuous_compatible` and
  `MeasureTheory.totallyBounded_of_memLpCone_of_equicontinuous_compLp`: Chen–Jüngel–Liu
  compactness theorems reducing `Lᵖ(E; B)`-equicontinuity to `Lᵖ(E; Y)`-equicontinuity under
  sequential zero-limit compatibility or an injective continuous linear embedding.
* `MeasureTheory.sobolevConeTrajectories`,
  `MeasureTheory.exists_nonzero_mem_sobolevConeTrajectories`,
  `MeasureTheory.totallyBounded_sobolevConeTrajectories`: concrete infinite-dimensional witness
  instantiating `totallyBounded_of_memLpCone` on `GaugedCone.w1p0Ioo` for a nontrivial family of
  compactly supported `W^{1,2}_0(0, 1)`-valued trajectories in `L²(ℝ; L²(0, 1))`.

## References

* Harald Hanche-Olsen, Helge Holden, *The Aubin-Lions-Dubinskii theorems on compactness in
  Bochner spaces*, arXiv:2402.07308 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### 1. Cone-Valued `Lᵖ` Membership and Gauge Norm -/

section MemLpCone

variable {α B : Type*} [MeasurableSpace α] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A function `f : α → B` belongs to the cone-valued Bochner space `Lᵖ(α, μ; X)` if `f` is
`μ`-a.e. strongly measurable into `B`, takes values in `X` `μ`-almost everywhere, and its
composed gauge `x ↦ X.gauge (f x)` belongs to `Lᵖ(α, μ; ℝ)`. -/
def MemLpCone (X : GaugedCone B) (f : α → B) (p : ℝ≥0∞) (μ : Measure α) : Prop :=
  AEStronglyMeasurable f μ ∧ (∀ᵐ x ∂μ, f x ∈ X) ∧ MemLp (fun x ↦ X.gauge (f x)) p μ

/-- Definitional unfolding of `MeasureTheory.MemLpCone`. -/
theorem memLpCone_def (X : GaugedCone B) (f : α → B) (p : ℝ≥0∞) (μ : Measure α) :
    MemLpCone X f p μ ↔
      AEStronglyMeasurable f μ ∧ (∀ᵐ x ∂μ, f x ∈ X) ∧ MemLp (fun x ↦ X.gauge (f x)) p μ :=
  Iff.rfl

/-- The zero function belongs to `Lᵖ(α, μ; X)` for every gauged cone `X`. -/
@[simp]
theorem memLpCone_zero (X : GaugedCone B) (p : ℝ≥0∞) (μ : Measure α) :
    MemLpCone X (0 : α → B) p μ :=
  ⟨aestronglyMeasurable_zero, ae_of_all _ fun _ ↦ X.zero_mem, by
    simpa only [Pi.zero_apply, GaugedCone.gauge_zero] using
      (MemLp.zero' : MemLp (fun _ : α ↦ (0 : ℝ)) p μ)⟩

/-- A function in `Lᵖ(α, μ; X)` is `μ`-a.e. strongly measurable into `B`. -/
theorem MemLpCone.aestronglyMeasurable {X : GaugedCone B} {f : α → B} {p : ℝ≥0∞} {μ : Measure α}
    (hf : MemLpCone X f p μ) : AEStronglyMeasurable f μ :=
  hf.1

/-- A function in `Lᵖ(α, μ; X)` takes values in `X` almost everywhere. -/
theorem MemLpCone.ae_mem {X : GaugedCone B} {f : α → B} {p : ℝ≥0∞} {μ : Measure α}
    (hf : MemLpCone X f p μ) : ∀ᵐ x ∂μ, f x ∈ X :=
  hf.2.1

/-- The composed gauge `x ↦ X.gauge (f x)` of a function in `Lᵖ(α, μ; X)` belongs to `Lᵖ`. -/
theorem MemLpCone.memLp_gauge {X : GaugedCone B} {f : α → B} {p : ℝ≥0∞} {μ : Measure α}
    (hf : MemLpCone X f p μ) : MemLp (fun x ↦ X.gauge (f x)) p μ :=
  hf.2.2

/-- Membership in `Lᵖ(α, μ; X)` is invariant under almost-everywhere equality. -/
theorem MemLpCone.congr_ae {X : GaugedCone B} {f g : α → B} {p : ℝ≥0∞} {μ : Measure α}
    (hfg : f =ᵐ[μ] g) : MemLpCone X f p μ ↔ MemLpCone X g p μ := by
  refine ⟨fun hf ↦ ⟨hf.1.congr hfg, ?_, hf.2.2.ae_eq (hfg.fun_comp X.gauge)⟩,
    fun hg ↦ ⟨hg.1.congr hfg.symm, ?_, hg.2.2.ae_eq (hfg.symm.fun_comp X.gauge)⟩⟩
  · filter_upwards [hf.2.1, hfg] with x hx hxeq; rwa [← hxeq]
  · filter_upwards [hg.2.1, hfg] with x hx hxeq; rwa [hxeq]

/-- Every function in `Lᵖ(α, μ; X)` for a compactly gauged cone `X` belongs to the ambient space
`Lᵖ(α, μ; B)`. -/
theorem MemLpCone.memLp {X : GaugedCone B} (hX : X.IsCompactlyGauged) {f : α → B} {p : ℝ≥0∞}
    {μ : Measure α} (hf : MemLpCone X f p μ) : MemLp f p μ := by
  obtain ⟨C, _, hdom⟩ := hX.exists_norm_le_mul_gauge
  refine (hf.memLp_gauge.const_mul C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [hf.ae_mem] with x hx
  exact hdom (f x) hx

/-- The `Lᵖ` gauge norm of `f : α → B` relative to a gauged cone `X`, defined as
`(eLpNorm (fun x ↦ X.gauge (f x)) p μ).toReal`. -/
def lpGaugeNorm (X : GaugedCone B) (f : α → B) (p : ℝ≥0∞) (μ : Measure α) : ℝ :=
  (eLpNorm (fun x ↦ X.gauge (f x)) p μ).toReal

/-- Definitional unfolding of `MeasureTheory.lpGaugeNorm`. -/
theorem lpGaugeNorm_def (X : GaugedCone B) (f : α → B) (p : ℝ≥0∞) (μ : Measure α) :
    lpGaugeNorm X f p μ = (eLpNorm (fun x ↦ X.gauge (f x)) p μ).toReal :=
  (rfl)

/-- The `Lᵖ` gauge norm of the zero function is `0`. -/
@[simp, grind =]
theorem lpGaugeNorm_zero (X : GaugedCone B) (p : ℝ≥0∞) (μ : Measure α) :
    lpGaugeNorm X (0 : α → B) p μ = 0 := by
  rw [lpGaugeNorm_def]
  simp only [Pi.zero_apply, GaugedCone.gauge_zero, eLpNorm_fun_zero, ENNReal.toReal_zero]

/-- The `Lᵖ` gauge norm is always nonnegative. -/
theorem lpGaugeNorm_nonneg (X : GaugedCone B) (f : α → B) (p : ℝ≥0∞) (μ : Measure α) :
    0 ≤ lpGaugeNorm X f p μ :=
  ENNReal.toReal_nonneg

/-- The `Lᵖ` gauge norm is invariant under almost-everywhere equality. -/
theorem lpGaugeNorm_congr_ae {X : GaugedCone B} {f g : α → B} {p : ℝ≥0∞} {μ : Measure α}
    (hfg : f =ᵐ[μ] g) : lpGaugeNorm X f p μ = lpGaugeNorm X g p μ := by
  rw [lpGaugeNorm_def, lpGaugeNorm_def,
    eLpNorm_congr_ae (hfg.mono fun _ hx ↦ congrArg X.gauge hx)]

/-- Positive homogeneity of `lpGaugeNorm` for functions taking values in `X` almost everywhere. -/
theorem lpGaugeNorm_smul {X : GaugedCone B} {f : α → B} {p : ℝ≥0∞} {μ : Measure α}
    {a : ℝ} (ha : 0 ≤ a) (hf : ∀ᵐ x ∂μ, f x ∈ X) :
    lpGaugeNorm X (a • f) p μ = a * lpGaugeNorm X f p μ := by
  rw [lpGaugeNorm_def, lpGaugeNorm_def]
  have hae : (fun x ↦ X.gauge ((a • f) x)) =ᵐ[μ] (a • fun x ↦ X.gauge (f x)) :=
    hf.mono fun x hx ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; exact X.gauge_smul ha hx
  rw [eLpNorm_congr_ae hae, eLpNorm_const_smul, Real.eNorm_eq_ofReal ha, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha]

/-- Right-translation invariance of `lpGaugeNorm` for an additive right-invariant measure. -/
theorem lpGaugeNorm_comp_add_right {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {ν : Measure G} [ν.IsAddRightInvariant] {X : GaugedCone B} {f : G → B} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable (fun x ↦ X.gauge (f x)) ν) (h : G) :
    lpGaugeNorm X (fun x ↦ f (x + h)) p ν = lpGaugeNorm X f p ν := by
  rw [lpGaugeNorm_def, lpGaugeNorm_def]
  exact congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving hf (measurePreserving_add_right ν h))

/-- For `1 ≤ p < ∞` and `f ∈ Lᵖ(α, μ; X)`, the `Lᵖ` gauge norm equals
`(∫ x, X.gauge (f x) ^ p.toReal ∂μ) ^ (1 / p.toReal)`. -/
theorem lpGaugeNorm_eq_rpow_integral {X : GaugedCone B} {f : α → B} {p : ℝ≥0∞} {μ : Measure α}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (hf : MemLpCone X f p μ) :
    lpGaugeNorm X f p μ = (∫ x, X.gauge (f x) ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [lpGaugeNorm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hp0 hp hf.memLp_gauge.aestronglyMeasurable, one_div]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [Real.norm_of_nonneg (X.gauge_nonneg (f x))])

/-- For `f ∈ Lᵖ(α, μ; X)`, `lpGaugeNorm X f p μ` equals
`(eLpNorm (fun x ↦ X.gauge (f x)) p μ).toReal`. -/
theorem MemLpCone.lpGaugeNorm_eq_eLpNorm_toReal {X : GaugedCone B} {f : α → B} {p : ℝ≥0∞}
    {μ : Measure α} (hf : MemLpCone X f p μ) :
    lpGaugeNorm X f p μ = (eLpNorm (fun x ↦ X.gauge (f x)) p μ).toReal :=
  let _ := hf.memLp_gauge
  lpGaugeNorm_def X f p μ

/-- For a compactly gauged cone `X`, there exists a nonnegative constant `C` such that every
`f ∈ Lᵖ(α, μ; X)` satisfies `(eLpNorm f p μ).toReal ≤ C * lpGaugeNorm X f p μ`. -/
theorem MemLpCone.eLpNorm_le_mul_lpGaugeNorm {X : GaugedCone B} (hX : X.IsCompactlyGauged)
    {p : ℝ≥0∞} {μ : Measure α} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : α → B, MemLpCone X f p μ →
      (eLpNorm f p μ).toReal ≤ C * lpGaugeNorm X f p μ := by
  obtain ⟨C, hC, hdom⟩ := hX.exists_norm_le_mul_gauge
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have hle : eLpNorm f p μ ≤ ENNReal.ofReal C * eLpNorm (fun x ↦ X.gauge (f x)) p μ := by
    have hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(C • fun y ↦ X.gauge (f y)) x‖ := by
      filter_upwards [hf.ae_mem] with x hx
      dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [Real.norm_of_nonneg (mul_nonneg hC (X.gauge_nonneg (f x)))]
      exact hdom (f x) hx
    calc eLpNorm f p μ
        ≤ eLpNorm (C • fun y ↦ X.gauge (f y)) p μ :=
          eLpNorm_mono_ae hf.aestronglyMeasurable hae
      _ = ENNReal.ofReal C * eLpNorm (fun x ↦ X.gauge (f x)) p μ := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC]
  calc (eLpNorm f p μ).toReal
      ≤ (ENNReal.ofReal C * eLpNorm (fun x ↦ X.gauge (f x)) p μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.memLp_gauge.eLpNorm_ne_top)
          hle
    _ = C * lpGaugeNorm X f p μ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, lpGaugeNorm_def]

/-- Convenience bridge for the gauged cone `GaugedCone.ofLinearMap ι hι` of an injective linear
map `ι : F →ₗ[ℝ] B`: if `u ∈ Lᵖ(α, μ; F)` and `f =ᵐ[μ] ι ∘ u` with `f` a.e. strongly measurable,
then `MemLpCone (GaugedCone.ofLinearMap ι hι) f p μ`. -/
theorem MemLpCone.of_ae_mem_ofLinearMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : F →ₗ[ℝ] B) (hι : Function.Injective ι) {f : α → B} {u : α → F} {p : ℝ≥0∞}
    {μ : Measure α} (hf : AEStronglyMeasurable f μ) (hu : MemLp u p μ)
    (hfu : ∀ᵐ x ∂μ, f x = ι (u x)) :
    MemLpCone (GaugedCone.ofLinearMap ι hι) f p μ := by
  refine ⟨hf, hfu.mono fun x hx ↦ ⟨u x, hx.symm⟩, ?_⟩
  refine hu.norm.ae_eq ?_
  filter_upwards [hfu] with x hx
  rw [hx, GaugedCone.gauge_ofLinearMap_apply]

/-- **Chebyshev–Markov tail measure bound for the gauge.** If `f ∈ Lᵖ(α, μ; X)` with `1 ≤ p < ∞`
and `lpGaugeNorm X f p μ ≤ M`, then for every `r > 0`, the set `{x | r < X.gauge (f x)}` has
measure at most `ENNReal.ofReal ((max M 0 / r) ^ p.toReal)`. -/
private lemma measure_gauge_gt_le {X : GaugedCone B} {f : α → B} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure α} (hp : p ≠ ∞) (hf : MemLpCone X f p μ) {M r : ℝ}
    (hM : lpGaugeNorm X f p μ ≤ M) (hr : 0 < r) :
    μ {x : α | r < X.gauge (f x)} ≤ ENNReal.ofReal ((max M 0 / r) ^ p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hsub : {x : α | r < X.gauge (f x)} ⊆ {x : α | ENNReal.ofReal r ≤ ‖X.gauge (f x)‖ₑ} := by
    intro x hx
    rw [mem_ofPred_eq] at hx ⊢
    rw [Real.eNorm_eq_ofReal (X.gauge_nonneg (f x))]
    exact ENNReal.ofReal_le_ofReal hx.le
  have hcm := meas_ge_le_mul_pow_eLpNorm_eNorm μ hp0 hp (f := fun x ↦ X.gauge (f x))
    (ε := ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr).ne'
    (fun h ↦ absurd h ENNReal.ofReal_ne_top)
  have hge_le : eLpNorm (fun x ↦ X.gauge (f x)) p μ ≤ ENNReal.ofReal (max M 0) := by
    rw [← ENNReal.ofReal_toReal hf.memLp_gauge.eLpNorm_ne_top, ← lpGaugeNorm_def]
    exact ENNReal.ofReal_le_ofReal (hM.trans (le_max_left M 0))
  calc μ {x : α | r < X.gauge (f x)}
      ≤ μ {x : α | ENNReal.ofReal r ≤ ‖X.gauge (f x)‖ₑ} := measure_mono hsub
    _ ≤ (ENNReal.ofReal r)⁻¹ ^ p.toReal * eLpNorm (fun x ↦ X.gauge (f x)) p μ ^ p.toReal := hcm
    _ ≤ (ENNReal.ofReal r)⁻¹ ^ p.toReal * ENNReal.ofReal (max M 0) ^ p.toReal :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hge_le hr0.le) _
    _ = ENNReal.ofReal ((max M 0 / r) ^ p.toReal) := by
        rw [← ENNReal.ofReal_inv_of_pos hr,
          ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hr.le) hr0.le,
          ENNReal.ofReal_rpow_of_nonneg hM0 hr0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _),
          ← Real.mul_rpow (inv_nonneg.mpr hr.le) hM0, mul_comm, ← div_eq_mul_inv]

end MemLpCone

/-! ### 2. Compactness for Cone-Valued Bochner Families -/

section ConeCompactness

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Cone-valued Bochner `Lᵖ` compactness criterion.** Let `X` be a compactly gauged cone in a
real Banach space `B`, and let `F ⊆ Lp B p μ` (`1 ≤ p < ∞`) on a finite-dimensional real normed
space `E` with additive Haar measure `μ`. If every `f ∈ F` belongs to `Lᵖ(E, μ; X)` with uniformly
bounded `Lᵖ` gauge norm, and `F` is `Lᵖ`-equivanishing and `Lᵖ`-equicontinuous, then `F` is
totally bounded in `Lp B p μ`. -/
theorem totallyBounded_of_memLpCone (hp : p ≠ ∞) {X : GaugedCone B} (hX : X.IsCompactlyGauged)
    {F : Set (Lp B p μ)}
    (hmem : ∀ f ∈ F, MemLpCone X (f : E → B) p μ)
    (hbdd : ∃ M : ℝ, ∀ f ∈ F, lpGaugeNorm X (f : E → B) p μ ≤ M)
    (hev : IsLpEquivanishing F) (hec : IsLpEquicontinuous F) :
    TotallyBounded F := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨C, hC, hCdom⟩ := MemLpCone.eLpNorm_le_mul_lpGaugeNorm (α := E) (p := p) (μ := μ) hX
  have hF_bdd : Bornology.IsBounded F := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Lp B p μ)]
    refine ⟨C * max M 0, fun f hf ↦ ?_⟩
    rw [mem_closedBall_zero_iff, Lp.norm_def]
    exact (hCdom (f : E → B) (hmem f hf)).trans
      (mul_le_mul_of_nonneg_left ((hM f hf).trans (le_max_left M 0)) hC)
  have hF_ui : IsUniformlyLpIntegrable F :=
    IsUniformlyLpIntegrable.of_isBounded_of_equivanishing_of_equicontinuous hp hF_bdd hev hec
  refine (totallyBounded_Lp_iff hp F).mpr
    ⟨hev, hec, (isTotallyBoundedInMean_def F).mpr fun s hs hms ↦ ?_⟩
  by_cases hμs0 : μ s = 0
  · refine (totallyBounded_singleton (0 : B)).subset ?_
    rintro _ ⟨f, _, rfl⟩
    dsimp only
    rw [mem_singleton_iff, Measure.restrict_eq_zero.mpr hμs0, integral_zero_measure]
  have hμs_lt : μ s < ∞ := hs.measure_lt_top
  have hμs_ne_top : μ s ≠ ∞ := hμs_lt.ne
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hμs_ne_top
  set A : ℝ := ((μ.restrict s) Set.univ ^ (1 - 1 / p.toReal)).toReal
  have hA_nonneg : 0 ≤ A := ENNReal.toReal_nonneg
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set η : ℝ := ε / (2 * (A + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδF⟩ := hF_ui.exists_setIntegral_norm_rpow_lt hp (η ^ p.toReal) (by positivity)
  set r : ℝ := (max M 0 + 1) / (δ / 2) ^ p.toReal⁻¹
  have hr_pos : 0 < r := by positivity
  have hMr_lt : (max M 0 / r) ^ p.toReal < δ := by
    have hlt1 : max M 0 / r < (δ / 2) ^ p.toReal⁻¹ := by
      dsimp only [r]
      rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity : 0 < max M 0 + 1)]
      nlinarith [Real.rpow_pos_of_pos (half_pos hδ) p.toReal⁻¹, le_max_right M 0]
    calc (max M 0 / r) ^ p.toReal
        < ((δ / 2) ^ p.toReal⁻¹) ^ p.toReal :=
          Real.rpow_lt_rpow (div_nonneg (le_max_right M 0) hr_pos.le) hlt1 hr0
      _ = δ / 2 := Real.rpow_inv_rpow (half_pos hδ).le hr0.ne'
      _ < δ := half_lt_self hδ
  set K : Set B := μ.real s • closure (convexHull ℝ (X.sublevel r))
  have hK_compact : IsCompact K := by
    have htb_ch : TotallyBounded (convexHull ℝ (X.sublevel r)) :=
      (hX.totallyBounded_sublevel r).convexHull
    exact (htb_ch.closure.isCompact_of_isClosed isClosed_closure).smul (μ.real s)
  obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp hK_compact.totallyBounded (ε / 2)
    (half_pos hε)
  refine ⟨t, htfin, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hfc : MemLpCone X (f : E → B) p μ := hmem f hf
  set D : Set E := {x : E | r < X.gauge (f x)}
  set D₀ : Set E := toMeasurable μ D
  have hD₀_meas : MeasurableSet D₀ := measurableSet_toMeasurable μ D
  have hD_sub : D ⊆ D₀ := subset_toMeasurable μ D
  have hD₀_μ : μ D₀ < ENNReal.ofReal δ := by
    rw [measure_toMeasurable]
    exact (measure_gauge_gt_le hp hfc (hM f hf) hr_pos).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hMr_lt)
  let ftilde : E → B := D₀ᶜ.indicator (f : E → B)
  have hftilde_mem : MemLp ftilde p μ := (Lp.memLp f).indicator hD₀_meas.compl.nullMeasurableSet
  have hftilde_sub : ∀ᵐ x ∂μ.restrict s, ftilde x ∈ closure (convexHull ℝ (X.sublevel r)) := by
    filter_upwards [ae_restrict_of_ae hfc.ae_mem] with x hx
    refine subset_closure (subset_convexHull ℝ (X.sublevel r) ?_)
    dsimp only [ftilde]
    by_cases hxD : x ∈ D₀ᶜ
    · rw [Set.indicator_of_mem hxD]
      exact ⟨hx, not_lt.mp fun hgt ↦ hxD (hD_sub hgt)⟩
    · rw [Set.indicator_of_notMem hxD]
      exact X.zero_mem_sublevel hr_pos.le
  have havg_mem : (⨍ x in s, ftilde x ∂μ) ∈ closure (convexHull ℝ (X.sublevel r)) :=
    (convex_convexHull ℝ (X.sublevel r)).closure.set_average_mem isClosed_closure hμs0 hμs_ne_top
      hftilde_sub ((hftilde_mem.restrict s).integrable hp1)
  have hint_mem : (∫ x in s, ftilde x ∂μ) ∈ K :=
    ⟨⨍ x in s, ftilde x ∂μ, havg_mem, measure_smul_setAverage ftilde hμs_ne_top⟩
  have hdiff_lt : ‖(∫ x in s, f x ∂μ) - (∫ x in s, ftilde x ∂μ)‖ < ε / 2 := by
    have hsub_eq : (∫ x in s, f x ∂μ) - (∫ x in s, ftilde x ∂μ) =
        ∫ x in s, D₀.indicator (f : E → B) x ∂μ := by
      rw [← integral_sub (((Lp.memLp f).restrict s).integrable hp1)
        ((hftilde_mem.restrict s).integrable hp1)]
      refine setIntegral_congr_fun hms fun x _ ↦ ?_
      by_cases hxD : x ∈ D₀ <;> simp [ftilde, hxD]
    have hD₀_mem : MemLp (D₀.indicator (f : E → B)) p (μ.restrict s) :=
      ((Lp.memLp f).indicator hD₀_meas.nullMeasurableSet).restrict s
    have heLp_lt : (eLpNorm (D₀.indicator (f : E → B)) p (μ.restrict s)).toReal < η := by
      refine (Real.rpow_lt_rpow_iff ENNReal.toReal_nonneg hη.le hr0).mp ?_
      have heLp_le : (eLpNorm (D₀.indicator (f : E → B)) p (μ.restrict s)).toReal ≤
          (eLpNorm (D₀.indicator (f : E → B)) p μ).toReal :=
        ENNReal.toReal_mono
          (((Lp.memLp f).indicator hD₀_meas.nullMeasurableSet).eLpNorm_ne_top)
          (eLpNorm_mono_measure _ Measure.restrict_le_self)
      have heLp_eq : (eLpNorm (D₀.indicator (f : E → B)) p μ).toReal ^ p.toReal =
          ∫ x in D₀, ‖f x‖ ^ p.toReal ∂μ := by
        rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hp0 hp
            ((Lp.aestronglyMeasurable f).indicator hD₀_meas),
          ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          inv_mul_cancel₀ hr0.ne', Real.rpow_one, ← integral_indicator hD₀_meas]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ D₀ <;> simp [hx, Real.zero_rpow hr0.ne'])
      calc (eLpNorm (D₀.indicator (f : E → B)) p (μ.restrict s)).toReal ^ p.toReal
          ≤ (eLpNorm (D₀.indicator (f : E → B)) p μ).toReal ^ p.toReal :=
            Real.rpow_le_rpow ENNReal.toReal_nonneg heLp_le hr0.le
        _ = ∫ x in D₀, ‖f x‖ ^ p.toReal ∂μ := heLp_eq
        _ < η ^ p.toReal := hδF D₀ hD₀_meas hD₀_μ f hf
    calc ‖(∫ x in s, f x ∂μ) - (∫ x in s, ftilde x ∂μ)‖
        = ‖∫ x in s, D₀.indicator (f : E → B) x ∂μ‖ := by rw [hsub_eq]
      _ ≤ ∫ x in s, ‖D₀.indicator (f : E → B) x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ A * (eLpNorm (D₀.indicator (f : E → B)) p (μ.restrict s)).toReal :=
          hD₀_mem.integral_norm_le_mul_eLpNorm hp1
      _ ≤ (A + 1) * (eLpNorm (D₀.indicator (f : E → B)) p (μ.restrict s)).toReal := by
          gcongr; linarith
      _ < (A + 1) * η := mul_lt_mul_of_pos_left heLp_lt (by positivity)
      _ = ε / 2 := by dsimp only [η]; field_simp [(by positivity : (0 : ℝ) < A + 1).ne']
  obtain ⟨y, hyt, hy_ball⟩ := mem_iUnion₂.mp (htcov hint_mem)
  refine mem_iUnion₂.mpr ⟨y, hyt, ?_⟩
  rw [mem_ball, dist_eq_norm] at hy_ball ⊢
  calc ‖(∫ x in s, f x ∂μ) - y‖
      ≤ ‖(∫ x in s, f x ∂μ) - (∫ x in s, ftilde x ∂μ)‖ +
          ‖(∫ x in s, ftilde x ∂μ) - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff_lt hy_ball
    _ = ε := add_halves ε

end ConeCompactness

/-! ### 3. Chen–Jüngel–Liu Compactness on Finite-Dimensional Normed Spaces -/

section ChenJungelLiu

variable {E V B Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Chen–Jüngel–Liu compactness theorem (indexed compatible-embedding form).** Let `X` be a
compactly gauged cone in a real Banach space `B`, and let `ιB : B →ₗ[ℝ] V` and `ιY : Y →ₗ[ℝ] V`
be linear maps into a common `ℝ`-vector space `V` satisfying sequential zero-limit compatibility.
Given families `fB : ι → Lp B p μ` and `fY : ι → Lp Y p μ` (`1 ≤ p < ∞`) agreeing almost
everywhere in `V`, if `fB` lies in `Lᵖ(E, μ; X)` with uniformly bounded `Lᵖ` gauge norm,
`Set.range fB` is `Lᵖ`-equivanishing, and `Set.range fY` is `Lᵖ`-equicontinuous, then
`Set.range fB` is totally bounded in `Lp B p μ`. -/
theorem totallyBounded_range_of_memLpCone_of_equicontinuous_compatible
    (hp : p ≠ ∞) {X : GaugedCone B} (hX : X.IsCompactlyGauged)
    (ιB : B →ₗ[ℝ] V) (ιY : Y →ₗ[ℝ] V)
    (hcompat : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, ιB (wB n) = ιY (wY n)) →
      Tendsto wY atTop (𝓝 0) →
      Tendsto wB atTop (𝓝 w) → w = 0)
    {ι : Type*} {fB : ι → Lp B p μ} {fY : ι → Lp Y p μ}
    (hcompat_fn : ∀ i, ∀ᵐ x ∂μ, ιB (fB i x) = ιY (fY i x))
    (hmem : ∀ i, MemLpCone X (fB i : E → B) p μ)
    (hbdd : ∃ M : ℝ, ∀ i, lpGaugeNorm X (fB i : E → B) p μ ≤ M)
    (hev : IsLpEquivanishing (Set.range fB))
    (hec : IsLpEquicontinuous (Set.range fY)) :
    TotallyBounded (Set.range fB) := by
  obtain ⟨M, hM⟩ := hbdd
  have hM_nonneg : 0 ≤ max M 0 := le_max_right M 0
  have hec_B : IsLpEquicontinuous (Set.range fB) := by
    rw [isLpEquicontinuous_def] at hec ⊢
    intro ε hε
    set η : ℝ := ε / (4 * (max M 0 + 1))
    have hη : 0 < η := by positivity
    obtain ⟨c, hc, hEhrling⟩ := hX.exists_norm_sub_le_mul_add_mul_norm ιB ιY hcompat hη
    obtain ⟨δ, hδ, hδY⟩ := hec (ε / (2 * c)) (by positivity)
    refine ⟨δ, hδ, ?_⟩
    rintro h hh _ ⟨i, rfl⟩
    have hg_mem : MemLp (fun x ↦ X.gauge (fB i x)) p μ := (hmem i).memLp_gauge
    let gLp : Lp ℝ p μ := hg_mem.toLp (fun x ↦ X.gauge (fB i x))
    let gTr : Lp ℝ p μ := μ.translateLp p h gLp
    have hg_norm : ‖gLp‖ = lpGaugeNorm X (fB i : E → B) p μ := by
      rw [Lp.norm_toLp, lpGaugeNorm_def]
    have hgTr_norm : ‖gTr‖ = lpGaugeNorm X (fB i : E → B) p μ := by
      rw [LinearIsometryEquiv.norm_map, hg_norm]
    have hae_bound : ∀ᵐ x ∂μ,
        ‖(μ.translateLp p h (fB i) - fB i) x‖ ≤
          η * ‖(gTr + gLp) x‖ + c * ‖(μ.translateLp p h (fY i) - fY i) x‖ := by
      have hmp := (measurePreserving_add_right μ h).quasiMeasurePreserving
      filter_upwards [Lp.coeFn_sub (μ.translateLp p h (fB i)) (fB i),
        Measure.coeFn_translateLp h (fB i), Lp.coeFn_sub (μ.translateLp p h (fY i)) (fY i),
        Measure.coeFn_translateLp h (fY i), Lp.coeFn_add gTr gLp, hg_mem.coeFn_toLp,
        hg_mem.coeFn_translateLp_toLp h, (hmem i).ae_mem,
        hmp.tendsto_ae.eventually (hmem i).ae_mem, hcompat_fn i,
        hmp.tendsto_ae.eventually (hcompat_fn i)] with
          x hsubB htrB hsubY htrY haddG hgG hgTr hxB hxBh hxy hxyh
      simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply] at hsubB htrB hsubY htrY haddG
      rw [hsubB, htrB, hsubY, htrY, haddG, hgTr, hgG,
        Real.norm_of_nonneg (add_nonneg (X.gauge_nonneg _) (X.gauge_nonneg _))]
      exact hEhrling (fB i (x + h)) hxBh (fB i x) hxB (fY i (x + h) - fY i x)
        (by rw [map_sub, map_sub, hxyh, hxy])
    have hnorm_le : ‖μ.translateLp p h (fB i) - fB i‖ ≤
        η * ‖gTr + gLp‖ + c * ‖μ.translateLp p h (fY i) - fY i‖ :=
      Lp.norm_le_add_of_ae_norm_le hη.le hc.le hae_bound
    have hsum_le : ‖gTr + gLp‖ ≤ 2 * max M 0 := by
      have hiM : lpGaugeNorm X (fB i : E → B) p μ ≤ max M 0 := (hM i).trans (le_max_left M 0)
      linarith [norm_add_le gTr gLp]
    have hterm1 : η * ‖gTr + gLp‖ < ε / 2 := by
      calc η * ‖gTr + gLp‖ ≤ η * (2 * max M 0) := mul_le_mul_of_nonneg_left hsum_le hη.le
        _ < η * (2 * (max M 0 + 1)) := mul_lt_mul_of_pos_left (by linarith) hη
        _ = ε / 2 := by
            dsimp only [η]; field_simp [(by positivity : (0 : ℝ) < max M 0 + 1).ne']; ring
    have hterm2 : c * ‖μ.translateLp p h (fY i) - fY i‖ < ε / 2 :=
      (mul_lt_mul_of_pos_left (hδY h hh (fY i) ⟨i, rfl⟩) hc).trans_eq (by field_simp [hc.ne'])
    linarith
  exact totallyBounded_of_memLpCone hp hX (by rintro _ ⟨i, rfl⟩; exact hmem i)
    ⟨M, by rintro _ ⟨i, rfl⟩; exact hM i⟩ hev hec_B

/-- **Chen–Jüngel–Liu compactness theorem (continuous linear embedding corollary).** Let `X` be a
compactly gauged cone in a real Banach space `B`, and let `j : B →L[ℝ] Y` be an injective
continuous linear map into a real normed space `Y`. If `F ⊆ Lp B p μ` (`1 ≤ p < ∞`) lies in
`Lᵖ(E, μ; X)` with uniformly bounded `Lᵖ` gauge norm, is `Lᵖ`-equivanishing in `Lp B p μ`, and
`j.compLp '' F` is `Lᵖ`-equicontinuous in `Lp Y p μ`, then `F` is totally bounded in `Lp B p μ`.
-/
theorem totallyBounded_of_memLpCone_of_equicontinuous_compLp
    (hp : p ≠ ∞) {X : GaugedCone B} (hX : X.IsCompactlyGauged)
    (j : B →L[ℝ] Y) (hj : Function.Injective j) {F : Set (Lp B p μ)}
    (hmem : ∀ f ∈ F, MemLpCone X (f : E → B) p μ)
    (hbdd : ∃ M : ℝ, ∀ f ∈ F, lpGaugeNorm X (f : E → B) p μ ≤ M)
    (hev : IsLpEquivanishing F)
    (hec : IsLpEquicontinuous (j.compLp '' F)) :
    TotallyBounded F := by
  have hcompat : ∀ (wB : ℕ → B) (wY : ℕ → Y) (w : B),
      (∀ n, j.toLinearMap (wB n) = (LinearMap.id : Y →ₗ[ℝ] Y) (wY n)) →
      Tendsto wY atTop (𝓝 0) → Tendsto wB atTop (𝓝 w) → w = 0 := by
    intro wB wY w heq hwY hwB
    have hjw : Tendsto (fun n ↦ j (wB n)) atTop (𝓝 (j w)) := (j.continuous.tendsto w).comp hwB
    have hjw0 : Tendsto (fun n ↦ j (wB n)) atTop (𝓝 0) := by
      simpa only [show (fun n ↦ j (wB n)) = wY from funext heq] using hwY
    exact hj ((tendsto_nhds_unique hjw hjw0).trans (map_zero j).symm)
  let fB : F → Lp B p μ := Subtype.val
  let fY : F → Lp Y p μ := fun f ↦ j.compLp f.val
  have hrangeB : Set.range fB = F := Subtype.range_coe
  have hrangeY : Set.range fY = j.compLp '' F := by
    ext g
    simp only [Set.mem_range, Set.mem_image, Subtype.exists, exists_prop, fY]
  have htb := totallyBounded_range_of_memLpCone_of_equicontinuous_compatible
    hp hX j.toLinearMap (LinearMap.id : Y →ₗ[ℝ] Y) hcompat (fB := fB) (fY := fY)
    (fun f ↦ (j.coeFn_compLp f.val).mono fun x hx ↦ hx.symm) (fun f ↦ hmem f.val f.property)
    (let ⟨M, hM⟩ := hbdd; ⟨M, fun f ↦ hM f.val f.property⟩) (by rwa [hrangeB]) (by rwa [hrangeY])
  rwa [hrangeB] at htb

end ChenJungelLiu

/-! ### 4. Infinite-Dimensional Sobolev Cone Witness -/

section Witness

/-- The family of trajectories `t ↦ 1_{(0, 1)}(t) • u` in `L²(ℝ; L²(0, 1))` indexed by the unit
ball of `W^{1,2}_0(0, 1)`, witnessing `totallyBounded_of_memLpCone` on the infinite-dimensional
compactly gauged Sobolev cone `GaugedCone.w1p0Ioo`. -/
def sobolevConeTrajectories :
    Set (Lp (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) 2
      (volume : Measure ℝ)) :=
  (fun w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ↦
    indicatorConstLp 2 (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (TauCeti.W1p0.valueL w)) ''
    Metric.closedBall 0 1

/-- Definitional characterization of membership in `sobolevConeTrajectories`. -/
theorem mem_sobolevConeTrajectories_iff
    {f : Lp (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) 2
      (volume : Measure ℝ)} :
    f ∈ sobolevConeTrajectories ↔
      ∃ w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        ‖w‖ ≤ 1 ∧
        indicatorConstLp 2 (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (TauCeti.W1p0.valueL w) = f := by
  simp only [sobolevConeTrajectories, Set.mem_image, Metric.mem_closedBall, dist_zero_right]

/-- The Sobolev-cone trajectory family `sobolevConeTrajectories` is non-degenerate: it contains a
nonzero element of `L²(ℝ; L²(0, 1))`. -/
theorem exists_nonzero_mem_sobolevConeTrajectories :
    ∃ f ∈ sobolevConeTrajectories, f ≠ 0 := by
  obtain ⟨u, hu, hu0⟩ := GaugedCone.exists_nonzero_mem_w1p0Ioo
  obtain ⟨w, rfl⟩ := (GaugedCone.mem_w1p0Ioo_iff u).mp hu
  have hw0 : w ≠ 0 := fun h ↦ hu0 (by rw [h, map_zero])
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let w₁ : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := ‖w‖⁻¹ • w
  have hw₁_norm : ‖w₁‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwnorm.le), inv_mul_cancel₀ hwnorm.ne']
  have hval_ne : TauCeti.W1p0.valueL w₁ ≠ 0 :=
    by rw [map_smul]; exact smul_ne_zero (inv_ne_zero hwnorm.ne') hu0
  have hvol_ne : volume (Set.Ioo (0 : ℝ) 1) ≠ ∞ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  refine ⟨indicatorConstLp 2 (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)) hvol_ne
      (TauCeti.W1p0.valueL w₁),
    mem_sobolevConeTrajectories_iff.mpr ⟨w₁, hw₁_norm, rfl⟩, fun hzero ↦ hval_ne ?_⟩
  have hnorm0 := congrArg norm hzero
  rw [norm_zero, norm_indicatorConstLp (by norm_num) (by norm_num),
    show volume.real (Set.Ioo (0 : ℝ) 1) ^ (1 / (2 : ℝ≥0∞).toReal) = 1 by
      simp [measureReal_def, Real.volume_Ioo], mul_one, norm_eq_zero] at hnorm0
  exact hnorm0

/-- **Infinite-dimensional witness of `totallyBounded_of_memLpCone`.** The trajectory family
`sobolevConeTrajectories` in `L²(ℝ; L²(0, 1))` is totally bounded, deduced directly from
`totallyBounded_of_memLpCone` on the Rellich–Kondrachov gauged cone `GaugedCone.w1p0Ioo`. -/
theorem totallyBounded_sobolevConeTrajectories :
    TotallyBounded sobolevConeTrajectories := by
  let L2Ioo := Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))
  have hvol_ne : volume (Set.Ioo (0 : ℝ) 1) ≠ ∞ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hIoo_meas : MeasurableSet (Set.Ioo (0 : ℝ) 1) := measurableSet_Ioo
  have hgauge_ae (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
      (fun t : ℝ ↦ GaugedCone.w1p0Ioo.gauge
        ((indicatorConstLp 2 hIoo_meas hvol_ne (TauCeti.W1p0.valueL w) : ℝ → L2Ioo) t)) =ᵐ[
        (volume : Measure ℝ)]
        (Set.Ioo (0 : ℝ) 1).indicator fun _ : ℝ ↦ ‖w‖ := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hIoo_meas)
      (hμs := hvol_ne) (c := TauCeti.W1p0.valueL w)] with t ht
    rw [ht]
    by_cases hI : t ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hI, Set.indicator_of_mem hI, GaugedCone.gauge_w1p0Ioo_apply]
    · rw [Set.indicator_of_notMem hI, Set.indicator_of_notMem hI, GaugedCone.gauge_zero]
  have hmem : ∀ f ∈ sobolevConeTrajectories,
      MemLpCone GaugedCone.w1p0Ioo (f : ℝ → L2Ioo) 2 (volume : Measure ℝ) := by
    intro f hf
    obtain ⟨w, _, rfl⟩ := mem_sobolevConeTrajectories_iff.mp hf
    refine ⟨Lp.aestronglyMeasurable _, ?_,
      (memLp_indicator_const 2 hIoo_meas.nullMeasurableSet ‖w‖ (Or.inr hvol_ne)).ae_eq
        (hgauge_ae w).symm⟩
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hIoo_meas)
      (hμs := hvol_ne) (c := TauCeti.W1p0.valueL w)] with t ht
    rw [ht]
    by_cases hI : t ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hI]; exact (GaugedCone.mem_w1p0Ioo_iff _).mpr ⟨w, rfl⟩
    · rw [Set.indicator_of_notMem hI]; exact GaugedCone.zero_mem _
  have hbdd : ∃ M : ℝ, ∀ f ∈ sobolevConeTrajectories,
      lpGaugeNorm GaugedCone.w1p0Ioo (f : ℝ → L2Ioo) 2 (volume : Measure ℝ) ≤ M := by
    refine ⟨1, fun f hf ↦ ?_⟩
    obtain ⟨w, hw_le, rfl⟩ := mem_sobolevConeTrajectories_iff.mp hf
    rw [lpGaugeNorm_def, eLpNorm_congr_ae (hgauge_ae w),
      eLpNorm_indicator_const hIoo_meas.nullMeasurableSet (by norm_num) (by norm_num),
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one,
      Real.eNorm_eq_ofReal (norm_nonneg w), ENNReal.toReal_ofReal (norm_nonneg w)]
    exact hw_le
  have hev : IsLpEquivanishing sobolevConeTrajectories := by
    rw [isLpEquivanishing_def]
    refine fun ε hε ↦ ⟨1, fun r hr f hf ↦ ?_⟩
    obtain ⟨w, _, rfl⟩ := mem_sobolevConeTrajectories_iff.mp hf
    have hzero : ∫ x in {x : ℝ | r < ‖x‖},
        ‖(indicatorConstLp 2 hIoo_meas hvol_ne (TauCeti.W1p0.valueL w) : ℝ → L2Ioo) x‖ ^
          (2 : ℝ≥0∞).toReal ∂volume = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2) (hs := hIoo_meas)
          (hμs := hvol_ne) (c := TauCeti.W1p0.valueL w)),
        ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet] with x hx hxr
      dsimp only [Pi.zero_apply]
      have hxr' : r < |x| := by simpa only [mem_ofPred_eq, Real.norm_eq_abs] using hxr
      have hnotI : x ∉ Set.Ioo (0 : ℝ) 1 := fun hI ↦
        by linarith [abs_lt.mpr ⟨by linarith [hI.1], hI.2⟩]
      rw [hx, Set.indicator_of_notMem hnotI, norm_zero, ENNReal.toReal_ofNat,
        Real.zero_rpow two_ne_zero]
    rwa [hzero]
  have hec : IsLpEquicontinuous sobolevConeTrajectories := by
    obtain ⟨C, hC, hCdom⟩ := GaugedCone.isCompactlyGauged_w1p0Ioo.exists_norm_le_mul_gauge
    let χ : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 hIoo_meas hvol_ne (1 : ℝ)
    have hχ_ec : IsLpEquicontinuous ({χ} : Set (Lp ℝ 2 (volume : Measure ℝ))) :=
      isLpEquicontinuous_singleton (by norm_num) χ
    rw [isLpEquicontinuous_def] at hχ_ec ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδχ⟩ := hχ_ec (ε / (C + 1)) (by positivity)
    refine ⟨δ, hδ, fun h hh f hf ↦ ?_⟩
    obtain ⟨w, hw_le, rfl⟩ := mem_sobolevConeTrajectories_iff.mp hf
    have hu_le : ‖TauCeti.W1p0.valueL w‖ ≤ C :=
      (hCdom (TauCeti.W1p0.valueL w) ((GaugedCone.mem_w1p0Ioo_iff _).mpr ⟨w, rfl⟩)).trans <| by
        rw [GaugedCone.gauge_w1p0Ioo_apply]
        exact (mul_le_mul_of_nonneg_left hw_le hC).trans_eq (mul_one C)
    set g := indicatorConstLp 2 hIoo_meas hvol_ne (TauCeti.W1p0.valueL w)
    have hae_le : ∀ᵐ x ∂(volume : Measure ℝ),
        ‖((volume : Measure ℝ).translateLp 2 h g - g) x‖ ≤
          C * ‖((volume : Measure ℝ).translateLp 2 h χ - χ) x‖ := by
      have hmp := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving
      have hg_coe := indicatorConstLp_coeFn (p := 2) (hs := hIoo_meas) (hμs := hvol_ne)
        (c := TauCeti.W1p0.valueL w)
      have hχ_coe := indicatorConstLp_coeFn (p := 2) (hs := hIoo_meas) (hμs := hvol_ne)
        (c := (1 : ℝ))
      filter_upwards [Lp.coeFn_sub ((volume : Measure ℝ).translateLp 2 h g) g,
        Measure.coeFn_translateLp h g, Lp.coeFn_sub ((volume : Measure ℝ).translateLp 2 h χ) χ,
        Measure.coeFn_translateLp h χ, hg_coe, hmp.ae_eq_comp hg_coe, hχ_coe,
        hmp.ae_eq_comp hχ_coe] with x hsubg htrg hsubχ htrχ hgx hgxh hχx hχxh
      simp only [Function.comp_apply, Pi.sub_apply] at hsubg htrg hsubχ htrχ hgxh hχxh
      rw [hsubg, htrg, hsubχ, htrχ, hgx, hgxh, hχx, hχxh]
      by_cases h1 : x + h ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases h2 : x ∈ Set.Ioo (0 : ℝ) 1 <;>
        simp [h1, h2, hu_le]
    have hnorm_le : ‖(volume : Measure ℝ).translateLp 2 h g - g‖ ≤
        C * ‖(volume : Measure ℝ).translateLp 2 h χ - χ‖ := by
      simpa only [zero_mul, add_zero] using Lp.norm_le_add_of_ae_norm_le hC le_rfl
        (f := (volume : Measure ℝ).translateLp 2 h g - g)
        (g := (volume : Measure ℝ).translateLp 2 h χ - χ)
        (h := (0 : Lp ℝ 2 (volume : Measure ℝ)))
        (hae_le.mono fun x hx ↦ by
          linarith [norm_nonneg ((0 : Lp ℝ 2 (volume : Measure ℝ)) x)])
    calc ‖(volume : Measure ℝ).translateLp 2 h g - g‖
        ≤ C * ‖(volume : Measure ℝ).translateLp 2 h χ - χ‖ := hnorm_le
      _ ≤ (C + 1) * ‖(volume : Measure ℝ).translateLp 2 h χ - χ‖ := by gcongr; linarith
      _ < (C + 1) * (ε / (C + 1)) :=
          mul_lt_mul_of_pos_left (hδχ h hh χ (mem_singleton χ)) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact totallyBounded_of_memLpCone (by norm_num) GaugedCone.isCompactlyGauged_w1p0Ioo
    hmem hbdd hev hec

end Witness

end MeasureTheory
