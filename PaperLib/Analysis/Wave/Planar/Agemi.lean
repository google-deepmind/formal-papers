/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.Planar.Duhamel

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Agemi's Spherical Mean Lower Bound and Characteristic Coordinates

In two spatial dimensions `EuclideanSpace ℝ (Fin 2)`, taking the origin-centered spherical mean
`TauCeti.sphericalMean` of the planar wave Duhamel operator `PlanarWave.waveDuhamel2D v · t` over a
circle of radius `r` yields a radial-time lower bound over the characteristic triangle
`PlanarWave.agemiCharDomain k r t`:

`(2 * Real.pi * Real.sqrt r)⁻¹ * ∫ p in agemiCharDomain k r t,`
`  Real.sqrt p.1 * sphericalMean (fun y ↦ v y p.2) p.1 0`
`≤ sphericalMean (fun y ↦ waveDuhamel2D v y t) r 0`.

Combined with the Cauchy--Schwarz inequality for spherical means
(`PlanarWave.sphericalMean_sq_le`) and the characteristic null-coordinate change of variables
`α = τ + λ`, `β = τ - λ` (`PlanarWave.setIntegral_agemiCharDomain`), this inequality provides the
monotone iteration frame for blow-up of semilinear planar wave equations.

## Main declarations

* `PlanarWave.agemiCharDomain`, `PlanarWave.agemiCharDomain_def`, `PlanarWave.mem_agemiCharDomain`,
  `PlanarWave.measurableSet_agemiCharDomain`, `PlanarWave.agemiCharDomain_subset_prod_Icc`,
  `PlanarWave.isBounded_agemiCharDomain`: definition, measurability, and boundedness of the
  characteristic triangle `T_{r,t}(k)`.
* `PlanarWave.sphericalMean_sq_le`: Cauchy--Schwarz inequality `(M_u(r, x)) ^ 2 ≤ M_{u ^ 2}(r, x)`
  for continuous functions on any nontrivial finite-dimensional real inner product space.
* `PlanarWave.setIntegral_agemiCharDomain`, `PlanarWave.setIntegral_agemiCharDomain_of_continuous`:
  characteristic null-coordinate integral formula over `agemiCharDomain k r t`.
* `PlanarWave.sphericalMean_waveDuhamel2D_ge`: Agemi's spherical mean lower bound for
  `waveDuhamel2D` with nonnegative continuous sources on `ℝ² × [0, t]`.

## References

* Masakazu Kato, Hiroyuki Takamura, Kyouhei Wakasa, *A revisit via slicing method on a quadratic
  semilinear wave equation in two space dimensions*, arXiv:2605.07290 (2026) (source licensed
  under CC BY 4.0).
-/

noncomputable section

namespace PlanarWave

open TauCeti
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Real

/-! ### Characteristic triangle and spherical mean Cauchy--Schwarz -/

section CharacteristicTriangle

/-- The **Agemi characteristic triangle** `T_{r,t}(k)` in radial-time `(λ, τ)` coordinates:
`{(λ, τ) ∈ (0, ∞)² : t - r ≤ λ, τ + λ ≤ t + r, k ≤ τ - λ ≤ t - r}`. -/
public def agemiCharDomain (k r t : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ t - r ≤ p.1 ∧ p.2 + p.1 ≤ t + r ∧
    k ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ t - r}

/-- Definitional unfolding of `PlanarWave.agemiCharDomain`. -/
public theorem agemiCharDomain_def (k r t : ℝ) :
    agemiCharDomain k r t =
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ t - r ≤ p.1 ∧ p.2 + p.1 ≤ t + r ∧
        k ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ t - r} := by
  rfl

/-- Membership characterization for `PlanarWave.agemiCharDomain`. -/
@[simp, grind =]
public theorem mem_agemiCharDomain (k r t : ℝ) (p : ℝ × ℝ) :
    p ∈ agemiCharDomain k r t ↔
      0 < p.1 ∧ 0 < p.2 ∧ t - r ≤ p.1 ∧ p.2 + p.1 ≤ t + r ∧
        k ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ t - r := by
  rfl

/-- `PlanarWave.agemiCharDomain k r t` is Borel measurable for all `k, r, t : ℝ`. -/
public theorem measurableSet_agemiCharDomain (k r t : ℝ) :
    MeasurableSet (agemiCharDomain k r t) := by
  rw [agemiCharDomain_def]
  simp only [Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le (measurable_snd.add measurable_fst) measurable_const).inter
          ((measurableSet_le measurable_const (measurable_snd.sub measurable_fst)).inter
            (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const)))))

/-- Every point `(λ, τ)` of `PlanarWave.agemiCharDomain k r t` lies in `[0, t + r] × [0, t]`. -/
public theorem agemiCharDomain_subset_prod_Icc {k r t : ℝ} :
    agemiCharDomain k r t ⊆ Set.Icc 0 (t + r) ×ˢ Set.Icc 0 t := by
  rintro ⟨lam, tau⟩ h
  rw [mem_agemiCharDomain] at h
  exact ⟨⟨h.1.le, by linarith [h.2.1, h.2.2.2.1]⟩,
    ⟨h.2.1.le, by linarith [h.2.2.2.1, h.2.2.2.2.2]⟩⟩

/-- `PlanarWave.agemiCharDomain k r t` is a bounded subset of `ℝ × ℝ`. -/
public theorem isBounded_agemiCharDomain (k r t : ℝ) :
    Bornology.IsBounded (agemiCharDomain k r t) :=
  ((isCompact_Icc.prod isCompact_Icc).isBounded).subset agemiCharDomain_subset_prod_Icc

end CharacteristicTriangle

section SphericalMeanCauchySchwarz

/-- **Cauchy--Schwarz inequality for spherical means**: for any continuous function `u : E → ℝ` on
a nontrivial finite-dimensional real inner product space, `(M_u(r, x)) ^ 2 ≤ M_{u ^ 2}(r, x)`. -/
public theorem sphericalMean_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {u : E → ℝ} (hu : Continuous u) (r : ℝ) (x : E) :
    sphericalMean u r x ^ 2 ≤ sphericalMean (fun y ↦ u y ^ 2) r x := by
  let μ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have : NeZero μ := ⟨(volume : Measure E).toSphere_ne_zero⟩
  let f : sphere (0 : E) 1 → ℝ := fun θ ↦ u (x + r • (θ : E))
  have hf_cont : Continuous f :=
    hu.comp (continuous_const.add ((continuous_const_smul r).comp continuous_subtypeVal))
  have hf_int : Integrable f μ := hf_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf2_int : Integrable (fun θ ↦ f θ ^ 2) μ :=
    (hf_cont.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  set m : ℝ := sphericalMean u r x
  have hm : ⨍ θ, f θ ∂μ = m := (sphericalMean_def u r x).symm
  have hm2 : ⨍ θ, f θ ^ 2 ∂μ = sphericalMean (fun y ↦ u y ^ 2) r x :=
    (sphericalMean_def (fun y ↦ u y ^ 2) r x).symm
  have hsq_nonneg : 0 ≤ ⨍ θ, (f θ ^ 2 - 2 * m * f θ + m ^ 2) ∂μ :=
    average_nonneg fun θ ↦ by
      have hsq : f θ ^ 2 - 2 * m * f θ + m ^ 2 = (f θ - m) ^ 2 := by ring
      rw [hsq]
      exact sq_nonneg _
  have h1 : Integrable (fun θ : sphere (0 : E) 1 ↦ 2 * m * f θ) μ := hf_int.const_mul (2 * m)
  have h2 : Integrable (fun θ : sphere (0 : E) 1 ↦ f θ ^ 2 - 2 * m * f θ) μ := hf2_int.sub h1
  rw [average_fun_add h2 (integrable_const _), average_fun_sub hf2_int h1,
    average_const_mul, average_const, hm, hm2] at hsq_nonneg
  linarith

end SphericalMeanCauchySchwarz

/-! ### Characteristic null-coordinate change of variables -/

section CharacteristicCoordinates

/-- **Characteristic null-coordinate integral formula** over `PlanarWave.agemiCharDomain k r t`:
for `k ≥ 0`, `0 < t - r`, `k ≤ t - r`, `t - r ≤ r`, and `Φ` continuous on `[0, t + r] × [0, t]`,
substituting `α = τ + λ`, `β = τ - λ` gives the iterated characteristic integral. -/
public theorem setIntegral_agemiCharDomain {k r t : ℝ} (hk : 0 ≤ k) (htr_pos : 0 < t - r)
    (hktr : k ≤ t - r) (htr : t - r ≤ r) {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContinuousOn Φ (Set.Icc 0 (t + r) ×ˢ Set.Icc 0 t)) :
    ∫ p in agemiCharDomain k r t, Real.sqrt p.1 * Φ p =
      (2 * Real.sqrt 2)⁻¹ * ∫ β in k..(t - r), ∫ α in (2 * (t - r) + β)..(t + r),
        Real.sqrt (α - β) * Φ ((α - β) / 2, (α + β) / 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]]
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) M).toContinuousLinearMap
  have hL_apply : ∀ q : ℝ × ℝ, L q = ((q.2 - q.1) / 2, (q.2 + q.1) / 2) := fun ⟨β, α⟩ ↦ by
    change Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) M (β, α) = _
    rw [Matrix.toLin_finTwoProd_apply]
    dsimp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ext <;> dsimp <;> ring
  have hL_det : |L.det| = 1 / 2 := by
    have hdet : L.det = (-1 / 2 : ℝ) := by
      dsimp only [L]
      rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin]
      dsimp only [M]
      rw [Matrix.det_fin_two_of]
      ring
    rw [hdet]
    norm_num
  have hL_inj : Function.Injective L := fun q₁ q₂ hq ↦ by
    rw [hL_apply, hL_apply] at hq
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    ext <;> linarith
  let S : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | k ≤ q.1 ∧ q.1 ≤ t - r ∧ 2 * (t - r) + q.1 ≤ q.2 ∧ q.2 ≤ t + r}
  have hS_meas : MeasurableSet S := by
    dsimp only [S]
    simp only [Set.ofPred_and]
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_le (measurable_const.add measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const)))
  have hS_closed : IsClosed S := by
    dsimp only [S]
    simp only [Set.ofPred_and]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le (continuous_const.add continuous_fst) continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  have hL_image : L '' S = agemiCharDomain k r t := by
    ext ⟨lam, tau⟩
    simp only [mem_image, mem_agemiCharDomain, Prod.exists]
    constructor
    · rintro ⟨β, α, ⟨hβ1, hβ2, hα1, hα2⟩, hEq⟩
      rw [hL_apply] at hEq
      have hlam : (α - β) / 2 = lam := congrArg Prod.fst hEq
      have htau : (α + β) / 2 = tau := congrArg Prod.snd hEq
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨tau - lam, tau + lam, ⟨h5, h6, by linarith, by linarith⟩, ?_⟩
      rw [hL_apply]
      ext <;> ring
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hS_meas
    (fun q _ ↦ L.hasFDerivAt.hasFDerivWithinAt) hL_inj.injOn
    (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * Φ p)
  rw [hL_image] at hcov
  simp_rw [hL_det, smul_eq_mul, hL_apply] at hcov
  let g : ℝ × ℝ → ℝ := fun q ↦ Real.sqrt (q.2 - q.1) * Φ ((q.2 - q.1) / 2, (q.2 + q.1) / 2)
  have hS_congr : (∫ q in S, (1 / 2 : ℝ) *
        (Real.sqrt ((q.2 - q.1) / 2) * Φ ((q.2 - q.1) / 2, (q.2 + q.1) / 2))) =
      (2 * Real.sqrt 2)⁻¹ * ∫ q in S, g q := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hS_meas fun ⟨β, α⟩ hq ↦ ?_
    have hsub_nonneg : 0 ≤ α - β := by linarith [hq.2.2.1]
    have hsqrt : Real.sqrt ((α - β) / 2) = Real.sqrt (α - β) / Real.sqrt 2 :=
      Real.sqrt_div hsub_nonneg 2
    dsimp only [g]
    rw [hsqrt]
    ring
  let B : Set (ℝ × ℝ) := Icc k (t - r) ×ˢ Icc (2 * (t - r) + k) (t + r)
  have hSB : S ⊆ B := fun ⟨β, α⟩ hq ↦
    ⟨⟨hq.1, hq.2.1⟩, ⟨by linarith [hq.1, hq.2.2.1], hq.2.2.2⟩⟩
  have hS_compact : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hS_closed hSB
  have hg_cont : ContinuousOn g S := by
    have hmaps : MapsTo L S (Icc 0 (t + r) ×ˢ Icc 0 t) := fun q hq ↦
      agemiCharDomain_subset_prod_Icc (hL_image ▸ mem_image_of_mem L hq)
    have hL_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ((q.2 - q.1) / 2, (q.2 + q.1) / 2)) S :=
      (((continuous_snd.sub continuous_fst).div_const 2).prodMk
        ((continuous_snd.add continuous_fst).div_const 2)).continuousOn
    refine (Real.continuous_sqrt.comp (continuous_snd.sub continuous_fst)).continuousOn.mul
      (hΦ.comp hL_cont ?_)
    intro q hq
    simpa only [hL_apply] using hmaps hq
  have hg_int_S : IntegrableOn g S := hg_cont.integrableOn_compact hS_compact
  have hind_prod : IntegrableOn (S.indicator g) (Icc k (t - r) ×ˢ Icc (2 * (t - r) + k) (t + r))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hg_int_S.integrable_indicator hS_meas).integrableOn
  have hfub : ∫ q in S, g q = ∫ β in Icc k (t - r),
      ∫ α in (2 * (t - r) + β)..(t + r), g (β, α) := by
    calc ∫ q in S, g q
        = ∫ q in B ∩ S, g q := by rw [inter_eq_right.mpr hSB]
      _ = ∫ q in B, S.indicator g q := (setIntegral_indicator hS_meas).symm
      _ = ∫ β in Icc k (t - r), ∫ α in Icc (2 * (t - r) + k) (t + r), S.indicator g (β, α) := by
          rw [Measure.volume_eq_prod]
          exact setIntegral_prod (S.indicator g) hind_prod
      _ = ∫ β in Icc k (t - r), ∫ α in (2 * (t - r) + β)..(t + r), g (β, α) := by
          refine setIntegral_congr_fun measurableSet_Icc fun β hβ ↦ ?_
          have hslice : (fun α ↦ S.indicator g (β, α)) =
              (Icc (2 * (t - r) + β) (t + r)).indicator (fun α ↦ g (β, α)) := by
            ext α
            by_cases hα : α ∈ Icc (2 * (t - r) + β) (t + r)
            · have hmem : (β, α) ∈ S := ⟨hβ.1, hβ.2, hα.1, hα.2⟩
              simp [hα, hmem]
            · have hnmem : (β, α) ∉ S := fun hmem ↦ hα ⟨hmem.2.2.1, hmem.2.2.2⟩
              simp [hα, hnmem]
          have hinter : Icc (2 * (t - r) + k) (t + r) ∩ Icc (2 * (t - r) + β) (t + r) =
              Icc (2 * (t - r) + β) (t + r) :=
            inter_eq_right.mpr (Icc_subset_Icc_left (by linarith [hβ.1]))
          rw [hslice, setIntegral_indicator measurableSet_Icc, hinter,
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hβ.2])]
  rw [hcov, hS_congr, hfub, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hktr]

/-- Characteristic null-coordinate integral formula for globally continuous `Φ : ℝ × ℝ → ℝ`. -/
public theorem setIntegral_agemiCharDomain_of_continuous {k r t : ℝ} (hk : 0 ≤ k)
    (htr_pos : 0 < t - r) (hktr : k ≤ t - r) (htr : t - r ≤ r) {Φ : ℝ × ℝ → ℝ}
    (hΦ : Continuous Φ) :
    ∫ p in agemiCharDomain k r t, Real.sqrt p.1 * Φ p =
      (2 * Real.sqrt 2)⁻¹ * ∫ β in k..(t - r), ∫ α in (2 * (t - r) + β)..(t + r),
        Real.sqrt (α - β) * Φ ((α - β) / 2, (α + β) / 2) :=
  setIntegral_agemiCharDomain hk htr_pos hktr htr hΦ.continuousOn

end CharacteristicCoordinates

/-! ### Agemi's spherical mean lower bound -/

section AgemiEstimate

private lemma integral_toSphere_complex_eq_intervalIntegral
    {h : sphere (0 : ℂ) 1 → ℝ} (hh : Continuous h) :
    ∫ ω : sphere (0 : ℂ) 1, h ω ∂(volume : Measure ℂ).toSphere =
      ∫ θ in (-Real.pi)..Real.pi, h ⟨circleMap 0 1 θ, by simp⟩ := by
  let e₀ : sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  let S : Set ℂ := {z : ℂ | 1 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 2}
  let u : ℂ → sphere (0 : ℂ) 1 := fun z ↦
    if hz : z = 0 then e₀
    else ⟨‖z‖⁻¹ • z, by simp [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩
  let G : ℂ → ℝ := fun z ↦ h (u z)
  have hu_cont : ContinuousOn u S := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    have hcoe : (Subtype.val ∘ S.domRestrict u) = fun z : S ↦ ‖(z : ℂ)‖⁻¹ • (z : ℂ) := by
      ext z
      have hz1 : (1 : ℝ) ≤ ‖(z : ℂ)‖ := by simpa [S] using z.property.1
      have hz0 : (z : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      change (u z : ℂ) = ‖(z : ℂ)‖⁻¹ • (z : ℂ)
      dsimp only [u]
      split_ifs with hz
      · exact absurd hz hz0
      · rfl
    rw [hcoe]
    refine (Continuous.inv₀ (continuous_norm.comp continuous_subtypeVal) fun z ↦ ?_).smul
      continuous_subtypeVal
    have hz1 : (1 : ℝ) ≤ ‖(z : ℂ)‖ := by simpa [S] using z.property.1
    change ‖(z : ℂ)‖ ≠ 0
    linarith
  have hG_cont : ContinuousOn G S := hh.comp_continuousOn hu_cont
  have hS_closed : IsClosed S := by
    have hn : Continuous (fun z : ℂ ↦ ‖z - 0‖) :=
      continuous_norm.comp (continuous_id.sub continuous_const)
    exact (isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)
  have hS_sub : S ⊆ closedBall (0 : ℂ) 2 := fun z hz ↦ by
    simpa [S, mem_closedBall, dist_eq_norm] using hz.2
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset hS_closed hS_sub
  let g : ℂ → ℝ := S.indicator G
  have hg_int : Integrable g volume :=
    (hG_cont.integrableOn_compact hS_compact).integrable_indicator hS_closed.measurableSet
  have hway1 : ∫ z : ℂ, g z =
      (3 / 2 : ℝ) * ∫ θ in (-Real.pi)..Real.pi, h ⟨circleMap 0 1 θ, by simp⟩ := by
    rw [integral_indicator hS_closed.measurableSet,
      TauCeti.integral_annulus_eq_integral_circleMap (a := 1) (b := 2) zero_le_one
        (by norm_num) (hG_cont.integrableOn_compact hS_compact)]
    have hcongr : Set.EqOn (fun r ↦ r • ∫ θ in (-Real.pi)..Real.pi, G (circleMap 0 r θ))
        (fun r ↦ r * ∫ θ in (-Real.pi)..Real.pi, h ⟨circleMap 0 1 θ, by simp⟩)
        (Set.uIcc 1 2) := by
      intro r hr
      dsimp only
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hr
      have hr_pos : 0 < r := zero_lt_one.trans_le hr.1
      rw [smul_eq_mul]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hc0 : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr_pos.ne'
      have hu_eq : u (circleMap 0 r θ) = ⟨circleMap 0 1 θ, by simp⟩ := by
        apply Subtype.ext
        dsimp only [u]
        split_ifs with h0
        · exact absurd h0 hc0
        · change ‖circleMap 0 r θ‖⁻¹ • circleMap 0 r θ = circleMap 0 1 θ
          rw [norm_circleMap_zero, abs_of_pos hr_pos, circleMap_zero, circleMap_zero,
            Complex.real_smul]
          simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']
      simp only [G, hu_eq]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const]
    have hr_eval : ∫ r in (1 : ℝ)..2, r = 3 / 2 := by
      rw [integral_id]
      norm_num
    rw [hr_eval]
  have hway2 : ∫ z : ℂ, g z =
      (3 / 2 : ℝ) * ∫ ω : sphere (0 : ℂ) 1, h ω ∂(volume : Measure ℂ).toSphere := by
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere g hg_int, Complex.finrank_real_complex]
    simp only [Nat.reduceSub, pow_one, smul_eq_mul]
    have hinner : ∀ r ∈ Ioi (0 : ℝ),
        r * ∫ ω : sphere (0 : ℂ) 1, g (r • (ω : ℂ)) ∂(volume : Measure ℂ).toSphere =
          (Icc (1 : ℝ) 2).indicator
            (fun r ↦ r * ∫ ω : sphere (0 : ℂ) 1, h ω ∂(volume : Measure ℂ).toSphere) r := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ∀ ω : sphere (0 : ℂ) 1, ‖r • (ω : ℂ)‖ = r := fun ω ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr_pos.le]
      by_cases hr12 : r ∈ Icc (1 : ℝ) 2
      · rw [indicator_of_mem hr12]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        have hmemS : r • (ω : ℂ) ∈ S := by
          change 1 ≤ ‖r • (ω : ℂ) - 0‖ ∧ ‖r • (ω : ℂ) - 0‖ ≤ 2
          rw [sub_zero, hnorm ω]
          exact hr12
        have hne0 : r • (ω : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm ω]; exact hr_pos.ne')
        have hu_eq : u (r • (ω : ℂ)) = ω := by
          apply Subtype.ext
          dsimp only [u]
          split_ifs with h0
          · exact absurd h0 hne0
          · change ‖r • (ω : ℂ)‖⁻¹ • (r • (ω : ℂ)) = ω
            rw [hnorm ω, inv_smul_smul₀ hr_pos.ne']
        change S.indicator G (r • (ω : ℂ)) = h ω
        rw [indicator_of_mem hmemS]
        simp only [G, hu_eq]
      · rw [indicator_of_notMem hr12]
        have hzero : ∀ ω : sphere (0 : ℂ) 1, g (r • (ω : ℂ)) = 0 := fun ω ↦ by
          have hnmemS : r • (ω : ℂ) ∉ S := fun hmem ↦ by
            have h12 : 1 ≤ ‖r • (ω : ℂ) - 0‖ ∧ ‖r • (ω : ℂ) - 0‖ ≤ 2 := hmem
            rw [sub_zero, hnorm ω] at h12
            exact hr12 h12
          exact indicator_of_notMem hnmemS G
        have hzero' : ∫ ω : sphere (0 : ℂ) 1, g (r • (ω : ℂ)) ∂(volume : Measure ℂ).toSphere = 0 :=
          integral_eq_zero_of_ae (ae_of_all _ hzero)
        change r * ∫ ω : sphere (0 : ℂ) 1, g (r • (ω : ℂ)) ∂(volume : Measure ℂ).toSphere = 0
        rw [hzero', mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (fun (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 2) ↦ zero_lt_one.trans_le hx.1),
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      intervalIntegral.integral_mul_const]
    have hr_eval : ∫ r in (1 : ℝ)..2, r = 3 / 2 := by
      rw [integral_id]
      norm_num
    rw [hr_eval]
  exact mul_left_cancel₀ (by norm_num : (3 / 2 : ℝ) ≠ 0) (hway2.symm.trans hway1)

private lemma toSphere_real_univ_complex :
    (volume : Measure ℂ).toSphere.real univ = 2 * Real.pi := by
  have h := integral_toSphere_complex_eq_intervalIntegral (h := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const,
    sub_neg_eq_add] at h
  linarith

private lemma sphericalMean_euclideanFinTwo_eq_circleMap
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (r : ℝ)
    (hf : ContinuousOn f (closedBall 0 |r|)) :
    sphericalMean f r 0 = (2 * Real.pi)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        f (Complex.orthonormalBasisOneI.repr (circleMap 0 r θ)) := by
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hcomp : sphericalMean f r 0 = sphericalMean (f ∘ e) r 0 := by
    simpa only [map_zero] using (sphericalMean_comp_linearIsometryEquiv e f r 0).symm
  rw [hcomp, sphericalMean_eq_integral, toSphere_real_univ_complex, smul_eq_mul]
  congr 1
  have hcont : Continuous (fun θ : sphere (0 : ℂ) 1 ↦ (f ∘ e) (0 + r • (θ : ℂ))) := by
    refine hf.comp_continuous (by fun_prop) fun θ ↦ ?_
    rw [zero_add, mem_closedBall_zero_iff, e.norm_map, norm_smul, norm_eq_of_mem_sphere θ,
      mul_one, Real.norm_eq_abs]
  rw [integral_toSphere_complex_eq_intervalIntegral hcont]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  change f (e (0 + r • (circleMap 0 1 θ))) = f (e (circleMap 0 r θ))
  rw [zero_add, circleMap_zero, circleMap_zero, Complex.real_smul]
  simp

private lemma lintegral_Ioo_neg_pi_pi_sub {f : ℝ → ℝ≥0∞}
    (hf : Function.Periodic f (2 * Real.pi)) {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, f (θ - φ) = ∫⁻ ψ in Ioo (-Real.pi) Real.pi, f ψ := by
  have hshift : ∀ a b c : ℝ,
      ∫⁻ θ in Ioo a b, f (θ + c) = ∫⁻ ψ in Ioo (a + c) (b + c), f ψ := fun a b c ↦ by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) c
    have hpre : (fun θ : ℝ ↦ θ + c) ⁻¹' Ioo (a + c) (b + c) = Ioo a b := by
      ext θ
      simp
    rw [← hpre]
    exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight c) f
      (Ioo (a + c) (b + c))
  have hsplit : ∀ c ∈ Ioo (-Real.pi) Real.pi, ∀ g : ℝ → ℝ≥0∞,
      ∫⁻ x in Ioo (-Real.pi) Real.pi, g x =
        (∫⁻ x in Ioo (-Real.pi) c, g x) + ∫⁻ x in Ioo c Real.pi, g x := fun c hc g ↦ by
    have hdisj : Disjoint (Ioo (-Real.pi) c) (Ioo c Real.pi) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1
    have hae : (Ioo (-Real.pi) c ∪ Ioo c Real.pi : Set ℝ) =ᵐ[volume] Ioo (-Real.pi) Real.pi := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · refine measure_mono_null (fun x hx ↦ ?_) (measure_empty (μ := volume))
        exfalso
        rcases hx.1 with h | h
        · exact hx.2 ⟨h.1, h.2.trans hc.2⟩
        · exact hx.2 ⟨hc.1.trans h.1, h.2⟩
      · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton c)
        simp only [Set.mem_sdiff, mem_union, mem_Ioo, not_or, not_and, not_lt] at hx
        rcases lt_trichotomy x c with hlt | heq | hgt
        · exact absurd hlt (not_lt.mpr (hx.2.1 hx.1.1))
        · exact heq
        · exact absurd hx.1.2 (not_lt.mpr (hx.2.2 hgt))
    rw [← setLIntegral_congr hae, lintegral_union measurableSet_Ioo hdisj]
  by_cases hφ0 : 0 ≤ φ
  · rcases eq_or_lt_of_le hφ0 with rfl | hpos
    · simp
    · have hc₁ : -Real.pi + φ ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith [hφ.2]⟩
      have hc₂ : Real.pi - φ ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [hφ.2], by linarith⟩
      rw [hsplit (-Real.pi + φ) hc₁ (fun θ ↦ f (θ - φ)),
        hsplit (Real.pi - φ) hc₂ f]
      have h1 : ∫⁻ θ in Ioo (-Real.pi) (-Real.pi + φ), f (θ - φ) =
          ∫⁻ ψ in Ioo (Real.pi - φ) Real.pi, f ψ := by
        have hper : (fun θ : ℝ ↦ f (θ - φ)) = fun θ ↦ f (θ + (2 * Real.pi - φ)) := funext fun θ ↦ by
          rw [show θ + (2 * Real.pi - φ) = (θ - φ) + 2 * Real.pi by ring, hf]
        rw [hper, hshift (-Real.pi) (-Real.pi + φ) (2 * Real.pi - φ)]
        ring_nf
      have h2 : ∫⁻ θ in Ioo (-Real.pi + φ) Real.pi, f (θ - φ) =
          ∫⁻ ψ in Ioo (-Real.pi) (Real.pi - φ), f ψ := by
        have hsub : (fun θ : ℝ ↦ f (θ - φ)) = fun θ ↦ f (θ + (-φ)) := funext fun θ ↦ by ring_nf
        rw [hsub, hshift (-Real.pi + φ) Real.pi (-φ)]
        ring_nf
      rw [h1, h2, add_comm]
  · push Not at hφ0
    have hc₁ : Real.pi + φ ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [hφ.1], by linarith⟩
    have hc₂ : -Real.pi - φ ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith [hφ.1]⟩
    rw [hsplit (Real.pi + φ) hc₁ (fun θ ↦ f (θ - φ)),
      hsplit (-Real.pi - φ) hc₂ f]
    have h1 : ∫⁻ θ in Ioo (-Real.pi) (Real.pi + φ), f (θ - φ) =
        ∫⁻ ψ in Ioo (-Real.pi - φ) Real.pi, f ψ := by
      have hsub : (fun θ : ℝ ↦ f (θ - φ)) = fun θ ↦ f (θ + (-φ)) := funext fun θ ↦ by ring_nf
      rw [hsub, hshift (-Real.pi) (Real.pi + φ) (-φ)]
      ring_nf
    have h2 : ∫⁻ θ in Ioo (Real.pi + φ) Real.pi, f (θ - φ) =
        ∫⁻ ψ in Ioo (-Real.pi) (-Real.pi - φ), f ψ := by
      have hper : (fun θ : ℝ ↦ f (θ - φ)) = fun θ ↦ f (θ + (-φ - 2 * Real.pi)) := funext fun θ ↦ by
        rw [show θ - φ = (θ + (-φ - 2 * Real.pi)) + 2 * Real.pi by ring, hf]
      rw [hper, hshift (Real.pi + φ) Real.pi (-φ - 2 * Real.pi)]
      ring_nf
    rw [h1, h2, add_comm]

private lemma lintegral_Ioo_neg_pi_pi_even {g : ℝ → ℝ≥0∞} (hg : ∀ ψ : ℝ, g (-ψ) = g ψ) :
    ∫⁻ ψ in Ioo (-Real.pi) Real.pi, g ψ = 2 * ∫⁻ ψ in Ioo 0 Real.pi, g ψ := by
  have hdisj : Disjoint (Ioo (-Real.pi) 0) (Ioo 0 Real.pi) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1
  have hae : (Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi : Set ℝ) =ᵐ[volume] Ioo (-Real.pi) Real.pi := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · refine measure_mono_null (fun x hx ↦ ?_) (measure_empty (μ := volume))
      exfalso
      rcases hx.1 with h | h
      · exact hx.2 ⟨h.1, h.2.trans Real.pi_pos⟩
      · exact hx.2 ⟨(neg_lt_zero.mpr Real.pi_pos).trans h.1, h.2⟩
    · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton 0)
      simp only [Set.mem_sdiff, mem_union, mem_Ioo, not_or, not_and, not_lt] at hx
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exact absurd hlt (not_lt.mpr (hx.2.1 hx.1.1))
      · rfl
      · exact absurd hx.1.2 (not_lt.mpr (hx.2.2 hgt))
  have hneg : ∫⁻ ψ in Ioo (-Real.pi) 0, g ψ = ∫⁻ ψ in Ioo 0 Real.pi, g ψ := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo 0 Real.pi = Ioo (-Real.pi) 0 := by
      ext ψ
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    have heq : ∫⁻ ψ in (Neg.neg : ℝ → ℝ) ⁻¹' Ioo 0 Real.pi, g (-ψ) =
        ∫⁻ ψ in Ioo 0 Real.pi, g ψ :=
      hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding g
        (Ioo 0 Real.pi)
    rw [hpre] at heq
    simpa only [hg] using heq
  rw [← setLIntegral_congr hae, lintegral_union measurableSet_Ioo hdisj, hneg, two_mul]

private def agemiKernel (r t lam tau ψ : ℝ) : ℝ :=
  (Real.sqrt ((t - tau) ^ 2 - (r ^ 2 + lam ^ 2 - 2 * r * lam * Real.cos ψ)))⁻¹

private lemma agemiKernel_eq_sin_half (r t lam tau ψ : ℝ) :
    (t - tau) ^ 2 - (r ^ 2 + lam ^ 2 - 2 * r * lam * Real.cos ψ) =
      ((t - tau) ^ 2 - (r - lam) ^ 2) - 4 * r * lam * Real.sin (ψ / 2) ^ 2 := by
  have hcos : Real.cos ψ = 1 - 2 * Real.sin (ψ / 2) ^ 2 := by
    have h := Real.cos_two_mul (ψ / 2)
    rw [show 2 * (ψ / 2) = ψ by ring, Real.cos_sq'] at h
    linarith
  rw [hcos]
  ring

private lemma lintegral_agemiKernel_ge {r t lam tau : ℝ} (htr_pos : 0 < t - r)
    (hr_pos : 0 < r) (hp_lam : t - r ≤ lam) (hp_tau_pos : 0 < tau)
    (hp_sum : tau + lam < t + r) (hp_diff_hi : tau - lam < t - r) :
    ENNReal.ofReal (Real.pi / Real.sqrt (r * lam)) ≤
      ∫⁻ ψ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (agemiKernel r t lam tau ψ) := by
  have hlam_pos : 0 < lam := htr_pos.trans_le hp_lam
  have htau_lt : tau < t := by linarith
  set A : ℝ := (t - tau) ^ 2 - (r - lam) ^ 2
  have hA_pos : 0 < A := by
    have hfac : A = ((t - r) - (tau - lam)) * ((t + r) - (tau + lam)) := by
      dsimp only [A]
      ring
    rw [hfac]
    exact mul_pos (by linarith) (by linarith)
  have h4rl_pos : 0 < 4 * r * lam := by positivity
  have hA_lt : A < 4 * r * lam := by
    have hfac : 4 * r * lam - A = ((lam - (t - r)) + tau) * (r + lam + (t - tau)) := by
      dsimp only [A]
      ring
    have hdiff_pos : 0 < 4 * r * lam - A := by
      rw [hfac]
      exact mul_pos (by linarith) (by linarith)
    linarith
  set α : ℝ := Real.sqrt (A / (4 * r * lam))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hA_pos h4rl_pos)
  have hα_lt_one : α < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (div_pos hA_pos h4rl_pos).le ((div_lt_one h4rl_pos).mpr hA_lt)
  have hα_sq : α ^ 2 = A / (4 * r * lam) := Real.sq_sqrt (div_pos hA_pos h4rl_pos).le
  set ψ₀ : ℝ := 2 * Real.arcsin α
  have h_arcsin_pos : 0 < Real.arcsin α := Real.arcsin_pos.mpr hα_pos
  have h_arcsin_lt : Real.arcsin α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hα_lt_one
  have hψ₀_pos : 0 < ψ₀ := by positivity
  have hψ₀_lt : ψ₀ < Real.pi := by dsimp only [ψ₀]; linarith
  let F : ℝ → ℝ := fun ψ ↦ 2 * Real.arcsin (Real.sin (ψ / 2) / α)
  let F' : ℝ → ℝ := fun ψ ↦ Real.cos (ψ / 2) / Real.sqrt (α ^ 2 - Real.sin (ψ / 2) ^ 2)
  have hF_cont : ContinuousOn F (Icc 0 ψ₀) := by
    refine (continuous_const.mul (Real.continuous_arcsin.comp
      ((Real.continuous_sin.comp (continuous_id.div_const 2)).div_const α))).continuousOn
  have hF_deriv : ∀ ψ ∈ Ioo 0 ψ₀, HasDerivAt F (F' ψ) ψ := fun ψ hψ ↦ by
    have hhalf_pos : 0 < ψ / 2 := by linarith [hψ.1]
    have hhalf_lt : ψ / 2 < Real.arcsin α := by dsimp only [ψ₀] at hψ; linarith [hψ.2]
    have hhalf_lt_pi2 : ψ / 2 < Real.pi / 2 := hhalf_lt.trans h_arcsin_lt
    have hsin_pos : 0 < Real.sin (ψ / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf_pos
      (hhalf_lt_pi2.trans (by linarith [Real.pi_pos]))
    have hsin_lt_α : Real.sin (ψ / 2) < α := by
      have hs : Real.sin (ψ / 2) < Real.sin (Real.arcsin α) :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hhalf_lt_pi2.le⟩
          ⟨by linarith [Real.pi_pos, h_arcsin_pos], h_arcsin_lt.le⟩ hhalf_lt
      rwa [Real.sin_arcsin (by linarith) hα_lt_one.le] at hs
    have hratio_pos : 0 < Real.sin (ψ / 2) / α := div_pos hsin_pos hα_pos
    have hratio_lt : Real.sin (ψ / 2) / α < 1 := (div_lt_one hα_pos).mpr hsin_lt_α
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.sin (x / 2) / α)
        ((Real.cos (ψ / 2) * (1 / 2)) / α) ψ := by
      have hhalf : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) ψ := (hasDerivAt_id' ψ).div_const 2
      exact ((Real.hasDerivAt_sin (ψ / 2)).comp ψ hhalf).div_const α
    have h2 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (Real.sin (ψ / 2) / α) ^ 2))
        (Real.sin (ψ / 2) / α) :=
      Real.hasDerivAt_arcsin (by linarith) (by linarith)
    have h3 := (h2.comp ψ h1).const_mul 2
    have hsqrt_eq : α * Real.sqrt (1 - (Real.sin (ψ / 2) / α) ^ 2) =
        Real.sqrt (α ^ 2 - Real.sin (ψ / 2) ^ 2) := by
      calc α * Real.sqrt (1 - (Real.sin (ψ / 2) / α) ^ 2)
          = Real.sqrt (α ^ 2) * Real.sqrt (1 - (Real.sin (ψ / 2) / α) ^ 2) := by
              rw [Real.sqrt_sq hα_pos.le]
        _ = Real.sqrt (α ^ 2 * (1 - (Real.sin (ψ / 2) / α) ^ 2)) :=
              (Real.sqrt_mul (sq_nonneg α) _).symm
        _ = Real.sqrt (α ^ 2 - Real.sin (ψ / 2) ^ 2) := by
              congr 1; field_simp [hα_pos.ne']
    have hdenom_pos : 0 < Real.sqrt (α ^ 2 - Real.sin (ψ / 2) ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      nlinarith
    refine h3.congr_deriv ?_
    dsimp only [F']
    rw [← hsqrt_eq]
    field_simp [hα_pos.ne', hdenom_pos.ne']
  have hF'_nonneg : ∀ ψ ∈ Ioo 0 ψ₀, 0 ≤ F' ψ := fun ψ hψ ↦ by
    have hhalf_mem : ψ / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      dsimp only [ψ₀] at hψ
      exact ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2, h_arcsin_lt]⟩
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc hhalf_mem) (Real.sqrt_nonneg _)
  have hF'_int : IntegrableOn F' (Ioc 0 ψ₀) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hF_deriv hF'_nonneg
  have hF'_eval : ∫ ψ in Ioc 0 ψ₀, F' ψ = Real.pi := by
    have hint : IntervalIntegrable F' volume 0 ψ₀ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hψ₀_pos.le).mpr hF'_int
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hψ₀_pos.le hF_cont
      hF_deriv hint
    rw [intervalIntegral.integral_of_le hψ₀_pos.le] at hftc
    have hF0 : F 0 = 0 := by simp [F]
    have hFψ₀ : F ψ₀ = Real.pi := by
      dsimp only [F, ψ₀]
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) hα_lt_one.le,
        div_self hα_pos.ne', Real.arcsin_one]
      ring
    linarith
  have hF'_le : ∀ ψ ∈ Ioo 0 ψ₀,
      F' ψ ≤ 2 * Real.sqrt (r * lam) * agemiKernel r t lam tau ψ := fun ψ hψ ↦ by
    have hhalf_pos : 0 < ψ / 2 := by linarith [hψ.1]
    have hhalf_lt : ψ / 2 < Real.arcsin α := by dsimp only [ψ₀] at hψ; linarith [hψ.2]
    have hhalf_lt_pi2 : ψ / 2 < Real.pi / 2 := hhalf_lt.trans h_arcsin_lt
    have hsin_pos : 0 < Real.sin (ψ / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf_pos
      (hhalf_lt_pi2.trans (by linarith [Real.pi_pos]))
    have hsin_lt_α : Real.sin (ψ / 2) < α := by
      have hs : Real.sin (ψ / 2) < Real.sin (Real.arcsin α) :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hhalf_lt_pi2.le⟩
          ⟨by linarith [Real.pi_pos, h_arcsin_pos], h_arcsin_lt.le⟩ hhalf_lt
      rwa [Real.sin_arcsin (by linarith) hα_lt_one.le] at hs
    have hsub_pos : 0 < α ^ 2 - Real.sin (ψ / 2) ^ 2 := by nlinarith
    have hker_eq : 2 * Real.sqrt (r * lam) * agemiKernel r t lam tau ψ =
        (Real.sqrt (α ^ 2 - Real.sin (ψ / 2) ^ 2))⁻¹ := by
      dsimp only [agemiKernel]
      rw [agemiKernel_eq_sin_half]
      have harg : A - 4 * r * lam * Real.sin (ψ / 2) ^ 2 =
          (4 * r * lam) * (α ^ 2 - Real.sin (ψ / 2) ^ 2) := by
        rw [hα_sq]
        field_simp [h4rl_pos.ne']
      rw [show (t - tau) ^ 2 - (r - lam) ^ 2 = A from rfl, harg, Real.sqrt_mul h4rl_pos.le,
        show Real.sqrt (4 * r * lam) = 2 * Real.sqrt (r * lam) by
          rw [show 4 * r * lam = 2 ^ 2 * (r * lam) by ring, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity)]]
      have hrls : 0 < Real.sqrt (r * lam) := Real.sqrt_pos.mpr (mul_pos hr_pos hlam_pos)
      have hds : 0 < Real.sqrt (α ^ 2 - Real.sin (ψ / 2) ^ 2) := Real.sqrt_pos.mpr hsub_pos
      rw [mul_inv]
      field_simp [hrls.ne', hds.ne']
    rw [hker_eq, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.cos_le_one _)
  have hpi_le : ENNReal.ofReal Real.pi ≤
      ∫⁻ ψ in Ioo 0 Real.pi,
        ENNReal.ofReal (2 * Real.sqrt (r * lam) * agemiKernel r t lam tau ψ) := by
    have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc 0 ψ₀)] F' := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ψ hψ
      exact hF'_nonneg ψ hψ
    calc ENNReal.ofReal Real.pi
        = ENNReal.ofReal (∫ ψ in Ioc 0 ψ₀, F' ψ) := by rw [hF'_eval]
      _ = ∫⁻ ψ in Ioc 0 ψ₀, ENNReal.ofReal (F' ψ) := ofReal_integral_eq_lintegral_ofReal hF'_int hnn
      _ = ∫⁻ ψ in Ioo 0 ψ₀, ENNReal.ofReal (F' ψ) := setLIntegral_congr Ioo_ae_eq_Ioc.symm
      _ ≤ ∫⁻ ψ in Ioo 0 ψ₀,
            ENNReal.ofReal (2 * Real.sqrt (r * lam) * agemiKernel r t lam tau ψ) :=
          setLIntegral_mono' measurableSet_Ioo fun ψ hψ ↦ ENNReal.ofReal_le_ofReal (hF'_le ψ hψ)
      _ ≤ ∫⁻ ψ in Ioo 0 Real.pi,
            ENNReal.ofReal (2 * Real.sqrt (r * lam) * agemiKernel r t lam tau ψ) :=
          lintegral_mono_set (Ioo_subset_Ioo_right hψ₀_lt.le)
  have heven : ∫⁻ ψ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (agemiKernel r t lam tau ψ) =
      2 * ∫⁻ ψ in Ioo 0 Real.pi, ENNReal.ofReal (agemiKernel r t lam tau ψ) :=
    lintegral_Ioo_neg_pi_pi_even fun ψ ↦ by simp [agemiKernel, Real.cos_neg]
  have hpull : ∫⁻ ψ in Ioo 0 Real.pi,
        ENNReal.ofReal (2 * Real.sqrt (r * lam) * agemiKernel r t lam tau ψ) =
      ENNReal.ofReal (2 * Real.sqrt (r * lam)) *
        ∫⁻ ψ in Ioo 0 Real.pi, ENNReal.ofReal (agemiKernel r t lam tau ψ) := by
    have hmul : ∀ ψ : ℝ, ENNReal.ofReal (2 * Real.sqrt (r * lam) * agemiKernel r t lam tau ψ) =
        ENNReal.ofReal (2 * Real.sqrt (r * lam)) * ENNReal.ofReal (agemiKernel r t lam tau ψ) :=
      fun ψ ↦ ENNReal.ofReal_mul (by positivity)
    simp_rw [hmul]
    exact lintegral_const_mul' (ENNReal.ofReal (2 * Real.sqrt (r * lam))) _ ENNReal.ofReal_ne_top
  rw [hpull] at hpi_le
  have hrl_pos : 0 < Real.sqrt (r * lam) := Real.sqrt_pos.mpr (mul_pos hr_pos hlam_pos)
  calc ENNReal.ofReal (Real.pi / Real.sqrt (r * lam))
      = ENNReal.ofReal ((Real.sqrt (r * lam))⁻¹) * ENNReal.ofReal Real.pi := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hrl_pos.le), inv_mul_eq_div]
    _ ≤ ENNReal.ofReal ((Real.sqrt (r * lam))⁻¹) *
          (ENNReal.ofReal (2 * Real.sqrt (r * lam)) *
            ∫⁻ ψ in Ioo 0 Real.pi, ENNReal.ofReal (agemiKernel r t lam tau ψ)) := by gcongr
    _ = 2 * ∫⁻ ψ in Ioo 0 Real.pi, ENNReal.ofReal (agemiKernel r t lam tau ψ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hrl_pos.le)]
        congr 1
        rw [show (Real.sqrt (r * lam))⁻¹ * (2 * Real.sqrt (r * lam)) = 2 by
          field_simp [hrl_pos.ne']]
        simp
    _ = ∫⁻ ψ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (agemiKernel r t lam tau ψ) := heven.symm

private lemma volume_add_eq_zero (c : ℝ) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 + p.1 = c} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 + p.1 = c} :=
    (isClosed_eq (continuous_snd.add continuous_fst) continuous_const).measurableSet
  rw [Measure.volume_eq_prod]
  refine (Measure.measure_prod_null hmeas).mpr (ae_of_all _ fun x ↦ ?_)
  have hslice : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 + p.1 = c} = {c - x} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  dsimp only
  rw [hslice, measure_singleton]
  rfl

private lemma volume_sub_eq_zero (c : ℝ) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 - p.1 = c} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 = c} :=
    (isClosed_eq (continuous_snd.sub continuous_fst) continuous_const).measurableSet
  rw [Measure.volume_eq_prod]
  refine (Measure.measure_prod_null hmeas).mpr (ae_of_all _ fun x ↦ ?_)
  have hslice : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 - p.1 = c} = {c + x} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  dsimp only
  rw [hslice, measure_singleton]
  rfl

private lemma norm_circleMap_sub_circleMap_sq (r lam θ φ : ℝ) :
    ‖circleMap 0 r θ - circleMap 0 lam φ‖ ^ 2 =
      r ^ 2 + lam ^ 2 - 2 * r * lam * Real.cos (θ - φ) := by
  rw [Complex.sq_norm]
  have hdecomp : circleMap 0 r θ - circleMap 0 lam φ =
      ((r * Real.cos θ - lam * Real.cos φ : ℝ) : ℂ) +
        ((r * Real.sin θ - lam * Real.sin φ : ℝ) : ℂ) * Complex.I := by
    simp only [circleMap_zero, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  rw [hdecomp, Complex.normSq_add_mul_I]
  calc (r * Real.cos θ - lam * Real.cos φ) ^ 2 + (r * Real.sin θ - lam * Real.sin φ) ^ 2
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + lam ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) -
          2 * r * lam * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) := by ring
    _ = r ^ 2 + lam ^ 2 - 2 * r * lam * Real.cos (θ - φ) := by
        rw [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq φ, ← Real.cos_sub θ φ]
        ring

private lemma continuousOn_waveDuhamel2D_slice_var {t : ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 t))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun s : ℝ ↦ (t - s) * ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ * v (y + (t - s) • ξ) s) (Icc 0 t) := by
  have hv_c : ContinuousOn (Function.uncurry v) (closedBall y t ×ˢ Icc 0 t) :=
    hv.mono (prod_mono (subset_univ _) Subset.rfl)
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall y t).prod isCompact_Icc).exists_bound_of_continuousOn hv_c
  refine (continuous_const.sub continuous_id).continuousOn.mul
    (continuousOn_of_dominated
      (bound := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ M * (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹) ?_ ?_
      (integrableOn_ball_inv_sqrt_one_sub_norm_sq.const_mul M) ?_)
  · intro s hs
    have hsub : ContinuousOn (fun ξ ↦ v (y + (t - s) • ξ) s) (closedBall 0 1) :=
      hv.comp ((continuous_const.add (continuous_const_smul (t - s))).prodMk
        continuous_const).continuousOn fun ξ _ ↦ ⟨mem_univ _, hs⟩
    simpa only [smul_eq_mul] using
      (integrableOn_ball_inv_sqrt_smul_of_continuousOn hsub).aestronglyMeasurable
  · intro s hs
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
    have hmem : y + (t - s) • ξ ∈ closedBall y t := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hs.2) (mem_ball_zero_iff.mp hξ).le).trans
        (by linarith [hs.1])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM (y + (t - s) • ξ, s) ⟨hmem, hs⟩)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · filter_upwards [ae_restrict_mem measurableSet_ball] with ξ _
    have hmap : ContinuousOn (fun s : ℝ ↦ (y + (t - s) • ξ, s)) (Icc 0 t) :=
      (continuous_const.add ((continuous_const.sub continuous_id).smul
        continuous_const)).prodMk continuous_id |>.continuousOn
    exact continuousOn_const.mul (hv.comp hmap fun s hs ↦ ⟨mem_univ _, hs⟩)

private lemma continuousOn_waveDuhamel2D_closedBall {r t : ℝ} (ht : 0 < t)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 t)) :
    ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ waveDuhamel2D v y t) (closedBall 0 r) := by
  have hv_c : ContinuousOn (Function.uncurry v)
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r + t) ×ˢ Icc 0 t) :=
    hv.mono (prod_mono (subset_univ _) Subset.rfl)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r + t)).prod
    isCompact_Icc).exists_bound_of_continuousOn hv_c
  have hdom_ball : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, ∀ s ∈ Ioc (0 : ℝ) t,
      ∀ᵐ ξ ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        ‖(Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ * v (y + (t - s) • ξ) s‖ ≤
          M * (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ := fun y hy s hs ↦ by
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
    have hmem : y + (t - s) • ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r + t) := by
      rw [mem_closedBall_zero_iff]
      have h1 := norm_add_le y ((t - s) • ξ)
      have h2 : ‖y‖ ≤ r := mem_closedBall_zero_iff.mp hy
      have h3 : ‖(t - s) • ξ‖ ≤ t := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
        exact (mul_le_of_le_one_right (sub_nonneg.mpr hs.2)
          (mem_ball_zero_iff.mp hξ).le).trans (by linarith [hs.1])
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hM (y + (t - s) • ξ, s) ⟨hmem, Ioc_subset_Icc_self hs⟩)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun y s ↦
    (t - s) * ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ * v (y + (t - s) • ξ) s
  have hint_cont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∫ s in Ioc (0 : ℝ) t, F y s) (closedBall 0 r) := by
    refine continuousOn_of_dominated (F := F) (bound := fun _ ↦ t * (2 * Real.pi * M))
      ?_ ?_ (integrableOn_const measure_Ioc_lt_top.ne) ?_
    · intro y _
      exact ((continuousOn_waveDuhamel2D_slice_var hv y).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hle := norm_integral_le_of_norm_le
        (integrableOn_ball_inv_sqrt_one_sub_norm_sq.const_mul M) (hdom_ball y hy s hs)
      rw [integral_const_mul, integral_ball_inv_sqrt_one_sub_norm_sq, mul_comm M] at hle
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact (mul_le_mul (by linarith [hs.1]) hle (norm_nonneg _) ht.le).trans_eq (by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hinner_y : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ * v (y + (t - s) • ξ) s) (closedBall 0 r) := by
        refine continuousOn_of_dominated
          (bound := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ M * (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹)
          ?_ (fun y hy ↦ hdom_ball y hy s hs)
          (integrableOn_ball_inv_sqrt_one_sub_norm_sq.const_mul M) ?_
        · intro y _
          have hsub : ContinuousOn (fun ξ ↦ v (y + (t - s) • ξ) s) (closedBall 0 1) :=
            hv.comp ((continuous_const.add (continuous_const_smul (t - s))).prodMk
              continuous_const).continuousOn fun ξ _ ↦ ⟨mem_univ _, Ioc_subset_Icc_self hs⟩
          simpa only [smul_eq_mul] using
            (integrableOn_ball_inv_sqrt_smul_of_continuousOn hsub).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_ball] with ξ _
          have hmap : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
              (y + (t - s) • ξ, s)) (closedBall 0 r) :=
            (continuous_id.add continuous_const).prodMk continuous_const |>.continuousOn
          exact continuousOn_const.mul (hv.comp hmap fun _ _ ↦ ⟨mem_univ _, Ioc_subset_Icc_self hs⟩)
      exact continuousOn_const.mul hinner_y
  have hfull : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (2 * Real.pi)⁻¹ * ∫ s in Ioc (0 : ℝ) t, F y s) (closedBall 0 r) :=
    continuousOn_const.mul hint_cont
  refine hfull.congr fun y _ ↦ ?_
  rw [waveDuhamel2D_def, smul_eq_mul, intervalIntegral.integral_of_le ht.le]
  dsimp only [F]
  simp_rw [smul_eq_mul]

/-- **Agemi's spherical mean lower bound** for the planar Duhamel operator: for `k ≥ 0`,
`0 < t - r`, `k ≤ t - r`, `t - r ≤ r`, and any `v` continuous and nonnegative on `ℝ² × [0, t]`,
`(2π√r)⁻¹ * ∫ p in agemiCharDomain k r t, √p.1 * M_{v(·, p.2)}(p.1, 0) ≤ M_{L(v)(·, t)}(r, 0)`.
-/
public theorem sphericalMean_waveDuhamel2D_ge {k r t : ℝ} (_hk : 0 ≤ k) (htr_pos : 0 < t - r)
    (_hktr : k ≤ t - r) (htr : t - r ≤ r)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 t))
    (hv_nonneg : ∀ y, ∀ s ∈ Set.Icc 0 t, 0 ≤ v y s) :
    (2 * Real.pi * Real.sqrt r)⁻¹ *
        ∫ p in agemiCharDomain k r t, Real.sqrt p.1 * sphericalMean (fun y ↦ v y p.2) p.1 0 ≤
      sphericalMean (fun y ↦ waveDuhamel2D v y t) r 0 := by
  have hr_pos : 0 < r := htr_pos.trans_le htr
  have ht_pos : 0 < t := by linarith
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let vtilde : ℂ → ℝ → ℝ := fun w tau ↦ v (e w) (max 0 (min tau t))
  have hvtilde_cont : Continuous (Function.uncurry vtilde) :=
    hv.comp_continuous ((e.continuous.comp continuous_fst).prodMk
      (continuous_const.max (continuous_snd.min continuous_const))) fun (p : ℂ × ℝ) ↦
        ⟨mem_univ _, le_max_left _ _, max_le ht_pos.le (min_le_right p.2 t)⟩
  have hvtilde_nn : ∀ w tau, 0 ≤ vtilde w tau := fun w tau ↦
    hv_nonneg (e w) _ ⟨le_max_left _ _, max_le ht_pos.le (min_le_right tau t)⟩
  have hvtilde_eq : ∀ w, ∀ tau ∈ Icc 0 t, vtilde w tau = v (e w) tau := fun w tau htau ↦ by
    dsimp only [vtilde]
    rw [min_eq_left htau.2, max_eq_right htau.1]
  have hduhamel_cont := continuousOn_waveDuhamel2D_closedBall (r := r) ht_pos hv
  have hrhs_nn : 0 ≤ sphericalMean (fun y ↦ waveDuhamel2D v y t) r 0 := by
    rw [sphericalMean_def]
    exact average_nonneg fun θ ↦ waveDuhamel2D_nonneg ht_pos.le fun z _ s hs ↦ hv_nonneg z s hs
  have hrhs_eq : sphericalMean (fun y ↦ waveDuhamel2D v y t) r 0 =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, waveDuhamel2D v (e (circleMap 0 r θ)) t :=
    sphericalMean_euclideanFinTwo_eq_circleMap r (by simpa [abs_of_pos hr_pos] using hduhamel_cont)
  have hθ_cont : Continuous (fun θ : ℝ ↦ e (circleMap 0 r θ)) := by
    simp only [circleMap_zero]
    exact e.continuous.comp (by fun_prop)
  have hθ_int : IntervalIntegrable
      (fun θ : ℝ ↦ waveDuhamel2D v (e (circleMap 0 r θ)) t) volume (-Real.pi) Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hduhamel_cont.comp hθ_cont.continuousOn fun θ _ ↦ ?_
    rw [mem_closedBall_zero_iff, e.norm_map, norm_circleMap_zero, abs_of_pos hr_pos]
  have hθ_nn : ∀ θ : ℝ, 0 ≤ waveDuhamel2D v (e (circleMap 0 r θ)) t := fun θ ↦
    waveDuhamel2D_nonneg ht_pos.le fun z _ s hs ↦ hv_nonneg z s hs
  have hofReal_rhs : ENNReal.ofReal (sphericalMean (fun y ↦ waveDuhamel2D v y t) r 0) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ tau in Ioo 0 t, ∫⁻ w : ℂ,
          ENNReal.ofReal ((Real.sqrt ((t - tau) ^ 2 - ‖circleMap 0 r θ - w‖ ^ 2))⁻¹ *
            vtilde w tau) := by
    have he_emb : MeasurableEmbedding (e : ℂ → EuclideanSpace ℝ (Fin 2)) :=
      e.coe_toHomeomorph ▸ e.toHomeomorph.measurableEmbedding
    rw [hrhs_eq, ENNReal.ofReal_mul (by positivity)]
    have h1 : ENNReal.ofReal (∫ θ in (-Real.pi)..Real.pi,
          waveDuhamel2D v (e (circleMap 0 r θ)) t) =
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (waveDuhamel2D v (e (circleMap 0 r θ)) t) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp hθ_int)
        (ae_of_all _ fun θ ↦ hθ_nn θ),
        setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    rw [h1]
    have hinner_eq : ∀ θ : ℝ,
        ENNReal.ofReal (waveDuhamel2D v (e (circleMap 0 r θ)) t) =
          ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ tau in Ioo 0 t, ∫⁻ w : ℂ,
              ENNReal.ofReal ((Real.sqrt ((t - tau) ^ 2 - ‖circleMap 0 r θ - w‖ ^ 2))⁻¹ *
                vtilde w tau) := fun θ ↦ by
      rw [waveDuhamel2D_eq_closedBall v (e (circleMap 0 r θ)) ht_pos.le, smul_eq_mul,
        ENNReal.ofReal_mul (by positivity)]
      congr 1
      let φ : ℝ → ℝ := fun tau ↦
        (t - tau) * ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ * v (e (circleMap 0 r θ) + (t - tau) • ξ) tau
      let ψ : ℝ → ℝ := fun tau ↦
        ∫ y in closedBall (e (circleMap 0 r θ)) (t - tau),
          (Real.sqrt ((t - tau) ^ 2 - ‖e (circleMap 0 r θ) - y‖ ^ 2))⁻¹ * v y tau
      have hφ_cont : ContinuousOn φ (Icc 0 t) :=
        continuousOn_waveDuhamel2D_slice_var hv (e (circleMap 0 r θ))
      have hψ_ae : ∀ᵐ tau ∂volume.restrict (Ioc 0 t), ψ tau = φ tau := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with tau htau
        dsimp only [ψ, φ]
        have hpo := wavePoisson2D_zero_eq_integral_closedBall (fun y ↦ v y tau)
          (sub_pos.mpr htau.2) (e (circleMap 0 r θ))
        rw [wavePoisson2D_def] at hpo
        have hl : ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ •
              ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) (e (circleMap 0 r θ) + (t - tau) • ξ) +
                (t - tau) • fderiv ℝ (0 : EuclideanSpace ℝ (Fin 2) → ℝ)
                  (e (circleMap 0 r θ) + (t - tau) • ξ) ξ +
                (t - tau) • v (e (circleMap 0 r θ) + (t - tau) • ξ) tau) =
            (t - tau) * ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
              (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ * v (e (circleMap 0 r θ) + (t - tau) • ξ) tau := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ ?_
          rw [show (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ (0 : ℝ) from rfl]
          simp only [fderiv_const_apply, zero_apply, zero_add, smul_eq_mul]
          ring
        rw [hl, smul_eq_mul, smul_eq_mul] at hpo
        exact (mul_left_cancel₀ (by positivity : (2 * Real.pi)⁻¹ ≠ 0) hpo).symm
      have hψ_int : IntegrableOn ψ (Ioc 0 t) :=
        (hφ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr (ae_eq_symm hψ_ae)
      have hψ_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc 0 t)] ψ := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with tau htau
        refine setIntegral_nonneg measurableSet_closedBall fun y _ ↦ ?_
        exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (hv_nonneg y tau (Ioo_subset_Icc_self htau))
      have htau_lint : ∀ tau ∈ Ioo 0 t,
          ENNReal.ofReal (ψ tau) = ∫⁻ w : ℂ,
            ENNReal.ofReal ((Real.sqrt ((t - tau) ^ 2 - ‖circleMap 0 r θ - w‖ ^ 2))⁻¹ *
              vtilde w tau) := fun tau htau ↦ by
        have hτ_icc : tau ∈ Icc 0 t := Ioo_subset_Icc_self htau
        let fC : ℂ → ℝ := fun w ↦
          (Real.sqrt ((t - tau) ^ 2 - ‖circleMap 0 r θ - w‖ ^ 2))⁻¹ * vtilde w tau
        have hpre : e ⁻¹' closedBall (e (circleMap 0 r θ)) (t - tau) =
            closedBall (circleMap 0 r θ) (t - tau) := by
          ext w
          simp [mem_closedBall]
        have hfC_int_ball : IntegrableOn fC (closedBall (circleMap 0 r θ) (t - tau)) := by
          have hv_y : ContinuousOn (fun y ↦ v y tau) (closedBall (e (circleMap 0 r θ)) (t - tau)) :=
            hv.comp (continuous_id.prodMk continuous_const).continuousOn
              fun y _ ↦ ⟨mem_univ _, hτ_icc⟩
          have hintE := integrableOn_closedBall_inv_sqrt_smul (F := ℝ) (sub_pos.mpr htau.2)
            (x := e (circleMap 0 r θ)) hv_y
          have hintC :=
            (e.measurePreserving.integrableOn_comp_preimage he_emb).mpr hintE
          rw [hpre] at hintC
          refine hintC.congr_fun (fun w _ ↦ ?_) measurableSet_closedBall
          dsimp only [fC, Function.comp_def]
          rw [smul_eq_mul, hvtilde_eq w tau hτ_icc, ← map_sub, e.norm_map]
        have hfC_zero : ∀ w ∉ closedBall (circleMap 0 r θ) (t - tau), fC w = 0 := fun w hw ↦ by
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hw
          have hle : (t - tau) ^ 2 - ‖circleMap 0 r θ - w‖ ^ 2 ≤ 0 := by nlinarith [htau.2]
          simp [fC, Real.sqrt_eq_zero_of_nonpos hle]
        have hfC_int : Integrable fC volume :=
          (hfC_int_ball.integrable_indicator measurableSet_closedBall).congr
            (ae_of_all _ fun w ↦ by
              by_cases hw : w ∈ closedBall (circleMap 0 r θ) (t - tau)
              · simp [hw]
              · simp [hw, hfC_zero w hw])
        have hfC_nn : 0 ≤ᵐ[volume] fC :=
          ae_of_all _ fun w ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hvtilde_nn w tau)
        have hψ_eq : ψ tau = ∫ w : ℂ, fC w := by
          dsimp only [ψ]
          rw [← e.measurePreserving.setIntegral_preimage_emb he_emb _ _, hpre]
          have heq1 : ∫ w in closedBall (circleMap 0 r θ) (t - tau),
              (Real.sqrt ((t - tau) ^ 2 - ‖e (circleMap 0 r θ) - e w‖ ^ 2))⁻¹ * v (e w) tau =
              ∫ w in closedBall (circleMap 0 r θ) (t - tau), fC w := by
            refine setIntegral_congr_fun measurableSet_closedBall fun w _ ↦ ?_
            dsimp only [fC]
            rw [← map_sub, e.norm_map, hvtilde_eq w tau hτ_icc]
          rw [heq1, setIntegral_eq_integral_of_forall_compl_eq_zero hfC_zero]
        rw [hψ_eq, ofReal_integral_eq_lintegral_ofReal hfC_int hfC_nn]
      simp_rw [smul_eq_mul]
      rw [intervalIntegral.integral_of_le ht_pos.le,
        ofReal_integral_eq_lintegral_ofReal hψ_int hψ_nn, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
      exact setLIntegral_congr_fun measurableSet_Ioo fun tau htau ↦ htau_lint tau htau
    simp_rw [hinner_eq,
      lintegral_const_mul' (ENNReal.ofReal (2 * Real.pi)⁻¹) _ ENNReal.ofReal_ne_top]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), sq]
  let H : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞ := fun θ tau lam φ ↦
    ENNReal.ofReal lam *
      (ENNReal.ofReal (agemiKernel r t lam tau (θ - φ)) *
        ENNReal.ofReal (vtilde (circleMap 0 lam φ) tau))
  have hcm_joint : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦ circleMap 0 q.1.2 q.2) := by
    simp only [circleMap_zero]
    exact Continuous.measurable (by fun_prop)
  have hH_meas : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦ H q.1.1.1 q.1.1.2 q.1.2 q.2) := by
    have hm_lam : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦ ENNReal.ofReal q.1.2) :=
      (continuous_snd.comp continuous_fst).measurable.ennreal_ofReal
    have hm_ker : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
        ENNReal.ofReal (agemiKernel r t q.1.2 q.1.1.2 (q.1.1.1 - q.2))) := by
      have harg : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
          (t - q.1.1.2) ^ 2 - (r ^ 2 + q.1.2 ^ 2 -
            2 * r * q.1.2 * Real.cos (q.1.1.1 - q.2))) := by
        fun_prop
      exact (Real.continuous_sqrt.comp harg).measurable.inv.ennreal_ofReal
    have hm_vt : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦
        ENNReal.ofReal (vtilde (circleMap 0 q.1.2 q.2) q.1.1.2)) :=
      (hvtilde_cont.measurable.comp (hcm_joint.prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_fst)).measurable)).ennreal_ofReal
    exact hm_lam.mul (hm_ker.mul hm_vt)
  have hpolar : ∀ θ tau : ℝ, tau ∈ Ioo 0 t →
      (∫⁻ w : ℂ, ENNReal.ofReal ((Real.sqrt ((t - tau) ^ 2 - ‖circleMap 0 r θ - w‖ ^ 2))⁻¹ *
        vtilde w tau)) =
      ∫⁻ lam in Ioi 0, ∫⁻ φ in Ioo (-Real.pi) Real.pi, H θ tau lam φ := fun θ tau _ ↦ by
    rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
    simp_rw [smul_eq_mul]
    have hmeas_p : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 * ENNReal.ofReal ((Real.sqrt ((t - tau) ^ 2 -
          ‖circleMap 0 r θ - Complex.polarCoord.symm p‖ ^ 2))⁻¹ *
          vtilde (Complex.polarCoord.symm p) tau)) := by
      refine (continuous_fst.measurable.ennreal_ofReal).mul ?_
      have hc : Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
        simp only [Complex.polarCoord_symm_apply]
        fun_prop
      have harg : Continuous (fun p : ℝ × ℝ ↦
          (t - tau) ^ 2 - ‖circleMap 0 r θ - Complex.polarCoord.symm p‖ ^ 2) :=
        continuous_const.sub ((continuous_norm.comp (continuous_const.sub hc)).pow 2)
      have hvt : Continuous (fun p : ℝ × ℝ ↦ vtilde (Complex.polarCoord.symm p) tau) := by
        have hvt' : Continuous (fun p : ℝ × ℝ ↦
            Function.uncurry vtilde (Complex.polarCoord.symm p, tau)) :=
          hvtilde_cont.comp (hc.prodMk continuous_const)
        dsimp only [Function.uncurry] at hvt'
        exact hvt'
      exact ((Real.continuous_sqrt.comp harg).measurable.inv.mul hvt.measurable).ennreal_ofReal
    rw [setLIntegral_prod _ hmeas_p.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
    have hsymm : Complex.polarCoord.symm (lam, φ) = circleMap 0 lam φ := by
      simp [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
    dsimp only [H]
    rw [hsymm, norm_circleMap_sub_circleMap_sq,
      ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    rfl
  have h1_eq : (∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ tau in Ioo 0 t, ∫⁻ w : ℂ,
        ENNReal.ofReal ((Real.sqrt ((t - tau) ^ 2 - ‖circleMap 0 r θ - w‖ ^ 2))⁻¹ *
          vtilde w tau)) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ tau in Ioo 0 t,
        ∫⁻ lam in Ioi 0, ∫⁻ φ in Ioo (-Real.pi) Real.pi, H θ tau lam φ := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    exact setLIntegral_congr_fun measurableSet_Ioo fun tau htau ↦ hpolar θ tau htau
  have h_meas_θtau_lam : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      ∫⁻ φ in Ioo (-Real.pi) Real.pi, H p.1.1 p.1.2 p.2 φ) :=
    hH_meas.lintegral_prod_right'
  have h_meas_θtau : Measurable (fun p : ℝ × ℝ ↦
      ∫⁻ lam in Ioi 0, ∫⁻ φ in Ioo (-Real.pi) Real.pi, H p.1 p.2 lam φ) :=
    h_meas_θtau_lam.lintegral_prod_right'
  have hswap1 : (∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ tau in Ioo 0 t,
        ∫⁻ lam in Ioi 0, ∫⁻ φ in Ioo (-Real.pi) Real.pi, H θ tau lam φ) =
      ∫⁻ tau in Ioo 0 t, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ lam in Ioi 0, ∫⁻ φ in Ioo (-Real.pi) Real.pi, H θ tau lam φ :=
    lintegral_lintegral_swap h_meas_θtau.aemeasurable
  have hswap2 : (∫⁻ tau in Ioo 0 t, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ lam in Ioi 0, ∫⁻ φ in Ioo (-Real.pi) Real.pi, H θ tau lam φ) =
      ∫⁻ tau in Ioo 0 t, ∫⁻ lam in Ioi 0, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ φ in Ioo (-Real.pi) Real.pi, H θ tau lam φ := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun tau _ ↦ ?_
    have hm : Measurable (fun p : ℝ × ℝ ↦ ∫⁻ φ in Ioo (-Real.pi) Real.pi, H p.1 tau p.2 φ) :=
      h_meas_θtau_lam.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    exact lintegral_lintegral_swap hm.aemeasurable
  have hswap3 : (∫⁻ tau in Ioo 0 t, ∫⁻ lam in Ioi 0, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ φ in Ioo (-Real.pi) Real.pi, H θ tau lam φ) =
      ∫⁻ tau in Ioo 0 t, ∫⁻ lam in Ioi 0, ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, H θ tau lam φ := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun tau _ ↦ ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
    have hm : Measurable (fun p : ℝ × ℝ ↦ H p.1 tau lam p.2) :=
      hH_meas.comp (((measurable_fst.prodMk measurable_const).prodMk measurable_const).prodMk
        measurable_snd)
    exact lintegral_lintegral_swap hm.aemeasurable
  let K_fun : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal p.1 *
      ((∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (vtilde (circleMap 0 p.1 φ) p.2)) *
        (∫⁻ ψ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (agemiKernel r t p.1 p.2 ψ)))
  have hper_step : (∫⁻ tau in Ioo 0 t, ∫⁻ lam in Ioi 0, ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, H θ tau lam φ) =
      ∫⁻ tau in Ioo 0 t, ∫⁻ lam in Ioi 0, K_fun (lam, tau) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun tau _ ↦ ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
    have hpull_θ : ∀ φ ∈ Ioo (-Real.pi) Real.pi,
        (∫⁻ θ in Ioo (-Real.pi) Real.pi, H θ tau lam φ) =
          (ENNReal.ofReal lam * ENNReal.ofReal (vtilde (circleMap 0 lam φ) tau)) *
            (∫⁻ ψ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (agemiKernel r t lam tau ψ)) := by
      intro φ hφ
      have hre : (fun θ : ℝ ↦ H θ tau lam φ) = fun θ ↦
          (ENNReal.ofReal lam * ENNReal.ofReal (vtilde (circleMap 0 lam φ) tau)) *
            ENNReal.ofReal (agemiKernel r t lam tau (θ - φ)) := funext fun θ ↦ by
        dsimp only [H]
        ring
      rw [hre, lintegral_const_mul' _ _
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      congr 1
      refine lintegral_Ioo_neg_pi_pi_sub
        (f := fun ψ ↦ ENNReal.ofReal (agemiKernel r t lam tau ψ)) ?_ hφ
      intro ψ
      simp [agemiKernel, Real.cos_add_two_pi]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpull_θ]
    have hm_φ : Measurable (fun φ : ℝ ↦
        ENNReal.ofReal lam * ENNReal.ofReal (vtilde (circleMap 0 lam φ) tau)) := by
      refine Measurable.const_mul ?_ _
      have hcm_φ : Continuous (fun φ : ℝ ↦ circleMap 0 lam φ) := by
        simp only [circleMap_zero]
        fun_prop
      exact (hvtilde_cont.comp (hcm_φ.prodMk continuous_const)).measurable.ennreal_ofReal
    rw [lintegral_mul_const _ hm_φ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  have hK_meas : Measurable K_fun := by
    refine continuous_fst.measurable.ennreal_ofReal.mul (Measurable.mul ?_ ?_)
    · have hcm_k : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ circleMap 0 q.1.1 q.2) := by
        simp only [circleMap_zero]
        fun_prop
      exact (hvtilde_cont.comp (hcm_k.prodMk
        (continuous_snd.comp continuous_fst))).measurable.ennreal_ofReal.lintegral_prod_right'
    · have harg_k : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
          (t - q.1.2) ^ 2 - (r ^ 2 + q.1.1 ^ 2 - 2 * r * q.1.1 * Real.cos q.2)) := by
        fun_prop
      exact (Real.continuous_sqrt.comp harg_k).measurable.inv.ennreal_ofReal.lintegral_prod_right'
  have hswap4 : (∫⁻ tau in Ioo 0 t, ∫⁻ lam in Ioi 0, K_fun (lam, tau)) =
      ∫⁻ p in Ioi 0 ×ˢ Ioo 0 t, K_fun p := by
    rw [Measure.volume_eq_prod]
    exact (setLIntegral_prod_symm K_fun hK_meas.aemeasurable).symm
  let T₀ : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ t - r ≤ p.1 ∧ p.2 + p.1 < t + r ∧
      k ≤ p.2 - p.1 ∧ p.2 - p.1 < t - r}
  have hT₀_meas : MeasurableSet T₀ := by
    dsimp only [T₀]
    simp only [Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_le measurable_const measurable_fst).inter
          ((measurableSet_lt (measurable_snd.add measurable_fst) measurable_const).inter
            ((measurableSet_le measurable_const (measurable_snd.sub measurable_fst)).inter
              (measurableSet_lt (measurable_snd.sub measurable_fst) measurable_const)))))
  have hT₀_sub : T₀ ⊆ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) t := fun ⟨lam, tau⟩ hp ↦
    ⟨hp.1, hp.2.1, by linarith [hp.2.2.2.1, hp.2.2.2.2.2]⟩
  have hT₀_ae : T₀ =ᵐ[volume] agemiCharDomain k r t := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · refine measure_mono_null (fun ⟨lam, tau⟩ h ↦ ?_) (measure_empty (μ := volume))
      exfalso
      exact h.2 ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1.le, h.1.2.2.2.2.1, h.1.2.2.2.2.2.le⟩
    · have hsub : agemiCharDomain k r t \ T₀ ⊆
          {p : ℝ × ℝ | p.2 + p.1 = t + r} ∪ {p : ℝ × ℝ | p.2 - p.1 = t - r} := by
        rintro ⟨lam, tau⟩ ⟨h1, h2⟩
        simp only [mem_agemiCharDomain] at h1
        simp only [T₀, mem_ofPred_eq, not_and, not_lt] at h2
        by_cases hsum : tau + lam < t + r
        · right
          exact le_antisymm h1.2.2.2.2.2 (h2 h1.1 h1.2.1 h1.2.2.1 hsum h1.2.2.2.2.1)
        · left
          exact le_antisymm h1.2.2.2.1 (not_lt.mp hsum)
      exact measure_mono_null hsub
        (measure_union_null (volume_add_eq_zero (t + r)) (volume_sub_eq_zero (t - r)))
  have hpt_ge : ∀ p ∈ T₀,
      ENNReal.ofReal ((2 * Real.sqrt r)⁻¹ *
        (Real.sqrt p.1 * sphericalMean (fun y ↦ v y p.2) p.1 0)) ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) * K_fun p := by
    rintro ⟨lam, tau⟩ hp
    have hlam_pos : 0 < lam := hp.1
    have htau_icc : tau ∈ Icc 0 t := ⟨hp.2.1.le, by linarith [hp.2.2.2.1, hp.2.2.2.2.2]⟩
    have hv_slice : ContinuousOn (fun y ↦ v y tau) (closedBall 0 |lam|) :=
      hv.comp (continuous_id.prodMk continuous_const).continuousOn fun y _ ↦ ⟨mem_univ _, htau_icc⟩
    have hsm_eq : sphericalMean (fun y ↦ v y tau) lam 0 =
        (2 * Real.pi)⁻¹ * ∫ φ in (-Real.pi)..Real.pi, v (e (circleMap 0 lam φ)) tau :=
      sphericalMean_euclideanFinTwo_eq_circleMap lam hv_slice
    have hsm_nn : 0 ≤ sphericalMean (fun y ↦ v y tau) lam 0 := by
      rw [sphericalMean_def]
      exact average_nonneg fun θ ↦ hv_nonneg _ tau htau_icc
    have hφ_cont : Continuous (fun φ : ℝ ↦ v (e (circleMap 0 lam φ)) tau) := by
      have hcm_φ : Continuous (fun φ : ℝ ↦ circleMap 0 lam φ) := by
        simp only [circleMap_zero]
        fun_prop
      exact hv.comp_continuous ((e.continuous.comp hcm_φ).prodMk continuous_const)
        fun _ ↦ ⟨mem_univ _, htau_icc⟩
    have hφ_lint : ENNReal.ofReal (2 * Real.pi * sphericalMean (fun y ↦ v y tau) lam 0) =
        ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (vtilde (circleMap 0 lam φ) tau) := by
      have h2pi : 2 * Real.pi * sphericalMean (fun y ↦ v y tau) lam 0 =
          ∫ φ in (-Real.pi)..Real.pi, v (e (circleMap 0 lam φ)) tau := by
        rw [hsm_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      rw [h2pi, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ofReal_integral_eq_lintegral_ofReal
          (hφ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun φ ↦ hv_nonneg _ tau htau_icc),
        setLIntegral_congr Ioo_ae_eq_Ioc.symm]
      refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
      rw [hvtilde_eq _ tau htau_icc]
    have hker_ge := lintegral_agemiKernel_ge htr_pos hr_pos hp.2.2.1 hp.2.1
      hp.2.2.2.1 hp.2.2.2.2.2
    have hprod_le : ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
          (ENNReal.ofReal lam *
            (ENNReal.ofReal (2 * Real.pi * sphericalMean (fun y ↦ v y tau) lam 0) *
              ENNReal.ofReal (Real.pi / Real.sqrt (r * lam)))) ≤
        ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) * K_fun (lam, tau) := by
      dsimp only [K_fun]
      rw [hφ_lint]
      gcongr
    have hid : (2 * Real.sqrt r)⁻¹ *
          (Real.sqrt lam * sphericalMean (fun y ↦ v y tau) lam 0) =
        (2 * Real.pi)⁻¹ ^ 2 * (lam * ((2 * Real.pi * sphericalMean (fun y ↦ v y tau) lam 0) *
          (Real.pi / Real.sqrt (r * lam)))) := by
      rw [Real.sqrt_mul hr_pos.le lam]
      have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
      have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
      calc (2 * Real.sqrt r)⁻¹ * (Real.sqrt lam * sphericalMean (fun y ↦ v y tau) lam 0)
          = (2 * Real.pi)⁻¹ ^ 2 * ((Real.sqrt lam * Real.sqrt lam) *
              ((2 * Real.pi * sphericalMean (fun y ↦ v y tau) lam 0) *
                (Real.pi / (Real.sqrt r * Real.sqrt lam)))) := by
            field_simp [Real.pi_ne_zero, hsr.ne', hsl.ne']
        _ = (2 * Real.pi)⁻¹ ^ 2 * (lam * ((2 * Real.pi * sphericalMean (fun y ↦ v y tau) lam 0) *
              (Real.pi / (Real.sqrt r * Real.sqrt lam)))) := by
            rw [Real.mul_self_sqrt hlam_pos.le]
    refine le_trans ?_ hprod_le
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), hid]
  have hint_lhs : IntegrableOn
      (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * sphericalMean (fun y ↦ v y p.2) p.1 0)
      (agemiCharDomain k r t) := by
    let S₀ : Set (ℝ × ℝ) := Icc 0 (t + r) ×ˢ Icc 0 t
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (t + r)).prod
      isCompact_Icc).exists_bound_of_continuousOn (hv.mono (prod_mono (subset_univ _) Subset.rfl))
    let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
    have hsm_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          v (0 + p.1 • (θ : EuclideanSpace ℝ (Fin 2))) p.2 ∂μ) S₀ := by
      refine continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
      · intro p hp
        exact (hv.comp_continuous ((continuous_const.add
          ((continuous_const_smul p.1).comp continuous_subtypeVal)).prodMk continuous_const)
          fun θ ↦ ⟨mem_univ _, hp.2⟩).aestronglyMeasurable
      · intro p hp
        filter_upwards with θ
        have hmem : 0 + p.1 • (θ : EuclideanSpace ℝ (Fin 2)) ∈
            closedBall (0 : EuclideanSpace ℝ (Fin 2)) (t + r) := by
          rw [zero_add, mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
            Real.norm_of_nonneg hp.1.1]
          exact hp.1.2
        exact hC (0 + p.1 • (θ : EuclideanSpace ℝ (Fin 2)), p.2) ⟨hmem, hp.2⟩
      · filter_upwards with θ
        exact hv.comp ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk
          continuous_snd).continuousOn fun p hp ↦ ⟨mem_univ _, hp.2⟩
    have hconst_sm : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * ((μ.real univ)⁻¹ *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          v (0 + p.1 • (θ : EuclideanSpace ℝ (Fin 2))) p.2 ∂μ)) S₀ :=
      (Real.continuous_sqrt.comp continuous_fst).continuousOn.mul (continuousOn_const.mul hsm_cont)
    have hfull_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * sphericalMean (fun y ↦ v y p.2) p.1 0) S₀ :=
      hconst_sm.congr fun p _ ↦ by dsimp only; rw [sphericalMean_eq_integral, smul_eq_mul]
    exact (hfull_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      agemiCharDomain_subset_prod_Icc
  have hlhs_nn : (0 : ℝ × ℝ → ℝ) ≤ᵐ[volume.restrict (agemiCharDomain k r t)]
      fun p ↦ Real.sqrt p.1 * sphericalMean (fun y ↦ v y p.2) p.1 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_agemiCharDomain k r t)] with p hp
    refine mul_nonneg (Real.sqrt_nonneg _) ?_
    rw [sphericalMean_def]
    exact average_nonneg fun θ ↦ hv_nonneg _ p.2 (agemiCharDomain_subset_prod_Icc hp).2
  have hlhs_lint : ENNReal.ofReal ((2 * Real.sqrt r)⁻¹ *
        ∫ p in agemiCharDomain k r t,
          Real.sqrt p.1 * sphericalMean (fun y ↦ v y p.2) p.1 0) ≤
      ENNReal.ofReal (sphericalMean (fun y ↦ waveDuhamel2D v y t) r 0) := by
    calc ENNReal.ofReal ((2 * Real.sqrt r)⁻¹ *
          ∫ p in agemiCharDomain k r t,
            Real.sqrt p.1 * sphericalMean (fun y ↦ v y p.2) p.1 0)
        = ENNReal.ofReal (∫ p in agemiCharDomain k r t,
            (2 * Real.sqrt r)⁻¹ *
              (Real.sqrt p.1 * sphericalMean (fun y ↦ v y p.2) p.1 0)) := by
          rw [integral_const_mul]
      _ = ∫⁻ p in agemiCharDomain k r t, ENNReal.ofReal ((2 * Real.sqrt r)⁻¹ *
            (Real.sqrt p.1 * sphericalMean (fun y ↦ v y p.2) p.1 0)) :=
          ofReal_integral_eq_lintegral_ofReal (hint_lhs.const_mul _)
            (hlhs_nn.mono fun _ h ↦ mul_nonneg (by positivity) h)
      _ = ∫⁻ p in T₀, ENNReal.ofReal ((2 * Real.sqrt r)⁻¹ *
            (Real.sqrt p.1 * sphericalMean (fun y ↦ v y p.2) p.1 0)) :=
          setLIntegral_congr hT₀_ae.symm
      _ ≤ ∫⁻ p in T₀, ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) * K_fun p :=
          setLIntegral_mono' hT₀_meas hpt_ge
      _ ≤ ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) t,
            ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) * K_fun p :=
          lintegral_mono_set hT₀_sub
      _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
            ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) t, K_fun p :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (sphericalMean (fun y ↦ waveDuhamel2D v y t) r 0) := by
          rw [← hswap4, ← hper_step, ← hswap3, ← hswap2, ← hswap1, ← h1_eq, ← hofReal_rhs]
  have hle_sqrt : (2 * Real.sqrt r)⁻¹ *
        ∫ p in agemiCharDomain k r t,
          Real.sqrt p.1 * sphericalMean (fun y ↦ v y p.2) p.1 0 ≤
      sphericalMean (fun y ↦ waveDuhamel2D v y t) r 0 :=
    (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hlhs_lint
  have hconst_le : (2 * Real.pi * Real.sqrt r)⁻¹ ≤ (2 * Real.sqrt r)⁻¹ := by
    gcongr
    nlinarith [Real.two_le_pi, Real.sqrt_pos.mpr hr_pos]
  exact (mul_le_mul_of_nonneg_right hconst_le (integral_nonneg_of_ae hlhs_nn)).trans hle_sqrt

end AgemiEstimate

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma integrableOn_sqrt_prod_Icc {a b c d : ℝ} :
    IntegrableOn (fun p : ℝ × ℝ ↦ Real.sqrt p.1) (Icc a b ×ˢ Icc c d) :=
  (Real.continuous_sqrt.comp continuous_fst).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

private lemma integrableOn_const_prod_Icc {a b c d v : ℝ} :
    IntegrableOn (fun _ : ℝ × ℝ ↦ v) (Icc a b ×ˢ Icc c d) :=
  integrableOn_const (by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne)

/-- **Non-vacuity witness** for `PlanarWave.sphericalMean_waveDuhamel2D_ge`: for the constant
source `v = 1` with `k = 0`, `r = 1`, `t = 2`, the characteristic lower-bound integral is strictly
positive and bounded above by `sphericalMean (fun y ↦ waveDuhamel2D (fun _ _ ↦ 1) y 2) 1 0 = 2`. -/
theorem sphericalMean_waveDuhamel2D_witness_const_one :
    0 < (2 * Real.pi * Real.sqrt 1)⁻¹ *
      ∫ p in agemiCharDomain 0 1 2,
        Real.sqrt p.1 * sphericalMean (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) p.1 0 ∧
      (2 * Real.pi * Real.sqrt 1)⁻¹ *
        ∫ p in agemiCharDomain 0 1 2,
          Real.sqrt p.1 * sphericalMean (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) p.1 0 ≤
        sphericalMean (fun y ↦ waveDuhamel2D (fun _ _ ↦ (1 : ℝ)) y 2) 1 0 ∧
      sphericalMean (fun y ↦ waveDuhamel2D (fun _ _ ↦ (1 : ℝ)) y 2) 1 0 = 2 := by
  have hge := sphericalMean_waveDuhamel2D_ge (k := 0) (r := 1) (t := 2) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (v := fun _ _ ↦ (1 : ℝ)) continuousOn_const
    (fun _ _ _ ↦ zero_le_one)
  have hrhs : sphericalMean (fun y ↦ waveDuhamel2D (fun _ _ ↦ (1 : ℝ)) y 2) 1 0 = 2 := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        waveDuhamel2D (fun _ _ ↦ (1 : ℝ)) y 2) = fun _ ↦ (2 : ℝ) := funext fun y ↦ by
      rw [(waveDuhamel2D_witness_const_one y 2).1]
      norm_num
    rw [hfun, sphericalMean_const]
  let B : Set (ℝ × ℝ) := Icc (11 / 10 : ℝ) (13 / 10) ×ˢ Icc (14 / 10 : ℝ) (16 / 10)
  have hBT : B ⊆ agemiCharDomain 0 1 2 := by
    rintro ⟨lam, tau⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rw [mem_agemiCharDomain]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hT_int : IntegrableOn (fun p : ℝ × ℝ ↦ Real.sqrt p.1) (agemiCharDomain 0 1 2) :=
    integrableOn_sqrt_prod_Icc.mono_set agemiCharDomain_subset_prod_Icc
  have hB_pos : (0 : ℝ) < ∫ p in B, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.volume_eq_prod, Measure.real_def,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul]
    norm_num [ENNReal.toReal_ofReal]
  have hB_le : ∫ p in B, (1 : ℝ) ≤ ∫ p in B, Real.sqrt p.1 :=
    setIntegral_mono_on integrableOn_const_prod_Icc (hT_int.mono_set hBT)
      (measurableSet_Icc.prod measurableSet_Icc) fun ⟨lam, tau⟩ h ↦
      Real.one_le_sqrt.mpr (by linarith [h.1.1])
  have hT_ge : ∫ p in B, Real.sqrt p.1 ≤ ∫ p in agemiCharDomain 0 1 2, Real.sqrt p.1 :=
    setIntegral_mono_set hT_int (ae_of_all _ fun p ↦ Real.sqrt_nonneg _) (Eventually.of_forall hBT)
  have hpos : 0 < (2 * Real.pi * Real.sqrt 1)⁻¹ *
      ∫ p in agemiCharDomain 0 1 2,
        Real.sqrt p.1 * sphericalMean (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) p.1 0 := by
    simp only [sphericalMean_const, mul_one]
    exact mul_pos (inv_pos.mpr (by positivity)) (hB_pos.trans_le (hB_le.trans hT_ge))
  exact ⟨hpos, hge, hrhs⟩

/-- **Sign-sharpness witness** for `PlanarWave.sphericalMean_waveDuhamel2D_ge`: dropping the
nonnegativity hypothesis on `v` falsifies the inequality, as shown by the constant negative source
`v = -1` with `k = 0`, `r = 1`, `t = 2`. -/
theorem sphericalMean_waveDuhamel2D_sharpness_neg :
    sphericalMean (fun y ↦ waveDuhamel2D (fun _ _ ↦ (-1 : ℝ)) y 2) 1 0 <
      (2 * Real.pi * Real.sqrt 1)⁻¹ *
        ∫ p in agemiCharDomain 0 1 2,
          Real.sqrt p.1 * sphericalMean (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ)) p.1 0 := by
  have hrhs : sphericalMean (fun y ↦ waveDuhamel2D (fun _ _ ↦ (-1 : ℝ)) y 2) 1 0 = -2 := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        waveDuhamel2D (fun _ _ ↦ (-1 : ℝ)) y 2) = fun _ ↦ (-2 : ℝ) := funext fun y ↦ by
      have hneg : (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦ (-1 : ℝ)) =
          -(fun _ _ ↦ (1 : ℝ)) := rfl
      rw [hneg, waveDuhamel2D_neg, (waveDuhamel2D_witness_const_one y 2).1]
      norm_num
    rw [hfun, sphericalMean_const]
  let B₀ : Set (ℝ × ℝ) := Icc (1 : ℝ) (3 / 2) ×ˢ Icc (1 : ℝ) 2
  have hTB₀ : agemiCharDomain 0 1 2 ⊆ B₀ := by
    rintro ⟨lam, tau⟩ h
    rw [mem_agemiCharDomain] at h
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hT_le : ∫ p in agemiCharDomain 0 1 2, Real.sqrt p.1 ≤ ∫ p in B₀, (2 : ℝ) := by
    refine le_trans (setIntegral_mono_set integrableOn_sqrt_prod_Icc
      (ae_of_all _ fun p ↦ Real.sqrt_nonneg _) (Eventually.of_forall hTB₀)) ?_
    refine setIntegral_mono_on integrableOn_sqrt_prod_Icc integrableOn_const_prod_Icc
      (measurableSet_Icc.prod measurableSet_Icc) fun ⟨lam, tau⟩ h ↦ ?_
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [h.1.2]⟩
  have hB₀_eval : ∫ p in B₀, (2 : ℝ) = 1 := by
    rw [setIntegral_const, smul_eq_mul, Measure.volume_eq_prod, Measure.real_def,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul]
    norm_num [ENNReal.toReal_ofReal]
  have hlhs_eq : (2 * Real.pi * Real.sqrt 1)⁻¹ *
        ∫ p in agemiCharDomain 0 1 2,
          Real.sqrt p.1 * sphericalMean (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ)) p.1 0 =
      -((2 * Real.pi)⁻¹ * ∫ p in agemiCharDomain 0 1 2, Real.sqrt p.1) := by
    simp only [sphericalMean_const, mul_neg, mul_one, integral_neg, Real.sqrt_one]
  have hupper : (2 * Real.pi)⁻¹ * ∫ p in agemiCharDomain 0 1 2, Real.sqrt p.1 ≤ 1 / 4 := by
    have h1 : (2 * Real.pi)⁻¹ * ∫ p in agemiCharDomain 0 1 2, Real.sqrt p.1 ≤
        (2 * Real.pi)⁻¹ * 1 := by
      gcongr
      exact hT_le.trans_eq hB₀_eval
    have h2 : (2 * Real.pi)⁻¹ * 1 ≤ 1 / 4 := by
      rw [mul_one, ← one_div]
      gcongr
      linarith [Real.two_le_pi]
    exact h1.trans h2
  rw [hrhs, hlhs_eq]
  linarith

end Witnesses

end PlanarWave

end
