/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic

/-!
# Planar Logarithmic Potentials

Logarithmic potentials $G^\mu(z) = \int_{\mathbb{C}} \log \|z - y\|\, d\mu(y)$ of Borel measures
on $\mathbb{C}$: definition and algebraic identities, integrability and harmonicity off compact
support, logarithmic growth asymptotics at infinity along `Filter.cocompact ℂ`, uniform small-ball
logarithmic integrability and global continuity under ball upper regularity or Ahlfors regularity
of dimension $s > 0$, uniform normalized logarithmic kernel bounds on Ahlfors-regular balls, and
continuity/discontinuity witnesses.

## Main declarations

* `MeasureTheory.planarLogPotential`, `MeasureTheory.planarLogPotential_def`,
  `MeasureTheory.planarLogPotential_zero`, `MeasureTheory.planarLogPotential_dirac`,
  `MeasureTheory.planarLogPotential_smul`, `MeasureTheory.planarLogPotential_add`:
  definition and algebraic API.
* `MeasureTheory.integrable_log_norm_sub_of_notMem`,
  `MeasureTheory.harmonicOnNhd_planarLogPotential`,
  `MeasureTheory.continuousOn_planarLogPotential_compl`:
  integrability, harmonicity, and continuity off compact support.
* `MeasureTheory.abs_planarLogPotential_sub_mul_log_norm_le`,
  `MeasureTheory.tendsto_planarLogPotential_sub_cocompact`,
  `MeasureTheory.tendsto_planarLogPotential_atTop_cocompact`:
  asymptotic behavior at infinity along `Filter.cocompact ℂ`.
* `MeasureTheory.integrable_log_norm_sub_of_ball_upper`,
  `MeasureTheory.exists_integral_closedBall_abs_log_lt_of_ball_upper`,
  `MeasureTheory.continuous_planarLogPotential_of_ball_upper`,
  `MeasureTheory.ball_upper_of_isAhlforsRegularUpTo`,
  `MeasureTheory.continuous_planarLogPotential_of_isAhlforsRegularUpTo`,
  `MeasureTheory.exists_integral_log_div_norm_le_of_isAhlforsRegularUpTo`:
  uniform small-ball logarithmic integrability, global continuity, and normalized ball bounds.
* `MeasureTheory.continuous_planarLogPotential_volume_closedBall`,
  `MeasureTheory.not_continuousAt_planarLogPotential_dirac`:
  positive and sharpness witnesses.

## References

* Yingying Cai, Cole Jeznach, Xavier Tolsa, *Failure of dimension drop for harmonic measure on
  Ahlfors regular flat boundaries*, arXiv:2610.15805 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Definition and Algebraic API -/

section AlgebraicAPI

/-- The planar logarithmic potential $G^\mu(z) = \int_{\mathbb{C}} \log \|z - y\|\, d\mu(y)$
of a Borel measure `μ` on `ℂ`. -/
noncomputable def planarLogPotential (μ : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ y, Real.log ‖z - y‖ ∂μ

/-- Definitional unfolding of `MeasureTheory.planarLogPotential`. -/
theorem planarLogPotential_def (μ : Measure ℂ) (z : ℂ) :
    planarLogPotential μ z = ∫ y, Real.log ‖z - y‖ ∂μ := rfl

/-- The logarithmic potential of the zero measure vanishes identically. -/
@[simp, grind =]
theorem planarLogPotential_zero (z : ℂ) : planarLogPotential 0 z = 0 := by
  simp [planarLogPotential_def]

/-- The logarithmic potential of a Dirac mass $\delta_a$ is $\log \|z - a\|$. -/
@[simp, grind =]
theorem planarLogPotential_dirac (a z : ℂ) :
    planarLogPotential (Measure.dirac a) z = Real.log ‖z - a‖ := by
  simp [planarLogPotential_def]

/-- Scaling a measure by `c : ℝ≥0∞` scales its logarithmic potential by `c.toReal`. -/
@[simp, grind =]
theorem planarLogPotential_smul (c : ℝ≥0∞) (μ : Measure ℂ) (z : ℂ) :
    planarLogPotential (c • μ) z = c.toReal * planarLogPotential μ z := by
  simp [planarLogPotential_def]

/-- Additivity of the planar logarithmic potential under measure addition when both integrands are
integrable. -/
theorem planarLogPotential_add {μ ν : Measure ℂ} {z : ℂ}
    (hμ : Integrable (fun y ↦ Real.log ‖z - y‖) μ)
    (hν : Integrable (fun y ↦ Real.log ‖z - y‖) ν) :
    planarLogPotential (μ + ν) z = planarLogPotential μ z + planarLogPotential ν z := by
  simp only [planarLogPotential_def]
  exact integral_add_measure hμ hν

end AlgebraicAPI

/-! ### Integrability, Harmonicity, and Continuity off Compact Support -/

section OffCompactSupport

/-- If `μ` is a finite measure supported on a compact set `K ⊆ ℂ`, then `y ↦ Real.log ‖z - y‖`
is `μ`-integrable for every `z ∉ K`. -/
theorem integrable_log_norm_sub_of_notMem {μ : Measure ℂ} [IsFiniteMeasure μ] {K : Set ℂ}
    (hK : IsCompact K) (hμ : μ Kᶜ = 0) {z : ℂ} (hz : z ∉ K) :
    Integrable (fun y ↦ Real.log ‖z - y‖) μ := by
  have hcont : ContinuousOn (fun y ↦ Real.log ‖z - y‖) K := fun y hy ↦ by
    have hne : z - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (h ▸ hy)
    exact ((ContinuousAt.norm (by fun_prop) :
      ContinuousAt (fun w : ℂ ↦ ‖z - w‖) y).log (norm_ne_zero_iff.mpr hne)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine Integrable.of_bound
    (by fun_prop : Measurable fun y ↦ Real.log ‖z - y‖).aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.mpr hμ] with y hy
  exact hC y hy

/-- If `μ` is a finite measure supported on a compact set `K ⊆ ℂ`, then `planarLogPotential μ`
is harmonic on `Kᶜ`. -/
theorem harmonicOnNhd_planarLogPotential {μ : Measure ℂ} [IsFiniteMeasure μ] {K : Set ℂ}
    (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    HarmonicOnNhd (planarLogPotential μ) Kᶜ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μK : Measure K := μ.comap Subtype.val
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hfin : IsFiniteMeasure μK := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtypeVal hK_meas).measurableSet_image.mpr hs)
      _ MeasurableSet.univ, Subtype.coe_image_univ]
    exact measure_lt_top μ K⟩
  let W : Set (ℂ × ℂ) := {p : ℂ × ℂ | p.1 ≠ p.2}
  have hW : IsOpen W := isOpen_ne_fun continuous_fst continuous_snd
  let F : ℂ × ℂ → ℝ := fun p ↦ Real.log ‖p.1 - p.2‖
  have hF : ContDiffOn ℝ 2 F W := fun p hp ↦ by
    have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
    have hnorm : ContDiffAt ℝ 2 (fun q : ℂ × ℂ ↦ ‖q.1 - q.2‖) p :=
      (contDiffAt_fst.sub contDiffAt_snd).norm ℝ hne
    exact (hnorm.log (norm_ne_zero_iff.mpr hne)).contDiffWithinAt
  have hharm : ∀ y : K, HarmonicOnNhd (fun x ↦ F (x, (y : ℂ))) Kᶜ := fun y ↦ by
    have heq : (fun x : ℂ ↦ F (x, (y : ℂ))) =
        (-(2 * Real.pi)) • fun x : ℂ ↦ TauCeti.planarNewtonianKernel (x - (y : ℂ)) := by
      ext x
      simp only [F, Pi.smul_apply, smul_eq_mul, TauCeti.planarNewtonianKernel_def]
      field_simp [Real.pi_ne_zero]
    rw [heq]
    exact ((TauCeti.harmonicOnNhd_planarNewtonianKernel_sub (y : ℂ)).mono
      fun x (hx : x ∈ Kᶜ) (hxy : x = (y : ℂ)) ↦ hx (hxy ▸ y.property)).const_smul
  have hparam := TauCeti.harmonicOnNhd_integral_smul_of_contDiffOn (μ := μK)
    (integrable_const (1 : ℝ)) continuous_subtypeVal hW hF hK.isClosed.isOpen_compl
    (fun x hx y (hxy : x = (y : ℂ)) ↦ hx (hxy ▸ y.property)) hharm
  have hpot_eq : (fun x ↦ ∫ y : K, (1 : ℝ) • F (x, (y : ℂ)) ∂μK) = planarLogPotential μ := by
    ext x
    simp only [one_smul, F, planarLogPotential_def]
    rw [integral_subtype_comap hK_meas (fun y ↦ Real.log ‖x - y‖),
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hμ)]
  exact hpot_eq ▸ hparam

/-- If `μ` is a finite measure supported on a compact set `K ⊆ ℂ`, then `planarLogPotential μ`
is continuous on `Kᶜ`. -/
theorem continuousOn_planarLogPotential_compl {μ : Measure ℂ} [IsFiniteMeasure μ] {K : Set ℂ}
    (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    ContinuousOn (planarLogPotential μ) Kᶜ :=
  (harmonicOnNhd_planarLogPotential hK hμ).continuousOn

end OffCompactSupport

/-! ### Asymptotics at Infinity -/

section CocompactAsymptotics

/-- Quantitative far-field estimate: if `μ` is a finite measure supported in `closedBall 0 R`
with `R > 0`, then for `2 * R ≤ ‖z‖`,
`|planarLogPotential μ z - μ.real univ * log ‖z‖| ≤ μ.real univ * (2 * R / ‖z‖)`. -/
theorem abs_planarLogPotential_sub_mul_log_norm_le {μ : Measure ℂ} [IsFiniteMeasure μ] {R : ℝ}
    (hR : 0 < R) (hμ : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) {z : ℂ} (hz : 2 * R ≤ ‖z‖) :
    |planarLogPotential μ z - μ.real Set.univ * Real.log ‖z‖| ≤
      μ.real Set.univ * (2 * R / ‖z‖) := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_notMem : z ∉ Metric.closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, not_le]; linarith
  have hint : Integrable (fun y ↦ Real.log ‖z - y‖) μ :=
    integrable_log_norm_sub_of_notMem (isCompact_closedBall (0 : ℂ) R) hμ hz_notMem
  have hconst : Integrable (fun _ : ℂ ↦ Real.log ‖z‖) μ := integrable_const _
  have hsub : planarLogPotential μ z - μ.real Set.univ * Real.log ‖z‖ =
      ∫ y, (Real.log ‖z - y‖ - Real.log ‖z‖) ∂μ := by
    rw [planarLogPotential_def, ← smul_eq_mul, ← integral_const (Real.log ‖z‖),
      ← integral_sub hint hconst]
  rw [hsub]
  have hle : ∀ᵐ y ∂μ, ‖Real.log ‖z - y‖ - Real.log ‖z‖‖ ≤ 2 * R / ‖z‖ := by
    filter_upwards [mem_ae_iff.mpr hμ] with y hy
    rw [mem_closedBall_zero_iff] at hy
    have hk := TauCeti.abs_planarNewtonianKernel_sub_sub_le hy hz hz_pos
    rw [TauCeti.planarNewtonianKernel_def, TauCeti.planarNewtonianKernel_def, ← mul_sub,
      abs_mul, abs_neg, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hk
    rw [Real.norm_eq_abs]
    calc |Real.log ‖z - y‖ - Real.log ‖z‖|
        = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * |Real.log ‖z - y‖ - Real.log ‖z‖|) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ (2 * Real.pi) * (Real.pi⁻¹ * (R / ‖z‖)) := by gcongr
      _ = 2 * R / ‖z‖ := by field_simp [Real.pi_ne_zero]
  calc |∫ y, (Real.log ‖z - y‖ - Real.log ‖z‖) ∂μ|
      = ‖∫ y, (Real.log ‖z - y‖ - Real.log ‖z‖) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ _, (2 * R / ‖z‖) ∂μ := norm_integral_le_of_norm_le (integrable_const _) hle
    _ = μ.real Set.univ * (2 * R / ‖z‖) := by rw [integral_const, smul_eq_mul]

/-- For a finite measure `μ` supported on a compact set `K ⊆ ℂ`,
`planarLogPotential μ z - μ.real univ * log ‖z‖ → 0` as `z → cocompact ℂ`. -/
theorem tendsto_planarLogPotential_sub_cocompact {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    Tendsto (fun z ↦ planarLogPotential μ z - μ.real Set.univ * Real.log ‖z‖)
      (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hμR : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (hR₀.trans (closedBall_subset_closedBall
      (le_max_left _ _)))) hμ
  have hlim : Tendsto (fun z : ℂ ↦ μ.real Set.univ * (2 * R / ‖z‖)) (cocompact ℂ) (𝓝 0) := by
    have hinv : Tendsto (fun z : ℂ ↦ ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
    simpa [div_eq_mul_inv] using (hinv.const_mul (2 * R)).const_mul (μ.real Set.univ)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (2 * R)] with z hz
  rw [Real.norm_eq_abs]
  exact abs_planarLogPotential_sub_mul_log_norm_le hR hμR hz

/-- If `μ` is a nonzero finite measure supported on a compact set `K ⊆ ℂ`, then
`planarLogPotential μ z → +∞` as `z → cocompact ℂ`. -/
theorem tendsto_planarLogPotential_atTop_cocompact {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) (hpos : 0 < μ.real Set.univ) :
    Tendsto (planarLogPotential μ) (cocompact ℂ) atTop := by
  have h1 := tendsto_planarLogPotential_sub_cocompact hK hμ
  have h2 : Tendsto (fun z : ℂ ↦ μ.real Set.univ * Real.log ‖z‖) (cocompact ℂ) atTop :=
    (Real.tendsto_log_atTop.comp tendsto_norm_cocompact_atTop).const_mul_atTop hpos
  refine (h1.add_atTop h2).congr fun z ↦ ?_
  ring

end CocompactAsymptotics

/-! ### Dyadic Shell Machinery, Ball Upper Regularity, and Ahlfors Regularity -/

section BallUpperAndAhlfors

private lemma abs_log_sub_log_le {x y δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / δ := by
  have hle {u v : ℝ} (hu : δ ≤ u) (huv : u ≤ v) : Real.log v - Real.log u ≤ (v - u) / δ := by
    have hup : 0 < u := hδ.trans_le hu
    have hvp : 0 < v := hup.trans_le huv
    calc Real.log v - Real.log u = Real.log (v / u) := (Real.log_div hvp.ne' hup.ne').symm
      _ ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hvp hup)
      _ = (v - u) / u := by field_simp [hup.ne']
      _ ≤ (v - u) / δ := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hδ hu
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (hδ.trans_le hx) hxy)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact hle hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hδ.trans_le hy) hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle hy hyx

private lemma summable_dyadic_rpow {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ s) ^ k) :=
  summable_geometric_of_lt_one (Real.rpow_pos_of_pos (by positivity) s).le
    (Real.rpow_lt_one (by positivity) (by norm_num) hs)

private lemma summable_nat_add_one_mul_dyadic_rpow {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ s) ^ k) := by
  have hq_pos : 0 < (2 : ℝ)⁻¹ ^ s := Real.rpow_pos_of_pos (by positivity) s
  have hq_lt : (2 : ℝ)⁻¹ ^ s < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hs
  have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * ((2 : ℝ)⁻¹ ^ s) ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_eq_abs, abs_of_pos hq_pos])
  simpa [add_mul, one_mul] using h1.add (summable_dyadic_rpow hs)

private lemma lintegral_enorm_log_div_closedBall_le {ν : Measure ℂ} {z : ℂ}
    {δ α A s : ℝ} (hδ : 0 < δ) (hδα : δ ≤ α) (hA : 0 ≤ A) (hs : 0 < s)
    (hbound : ∀ k : ℕ,
      ν (Metric.closedBall z (δ * (2 : ℝ)⁻¹ ^ k)) ≤
        ENNReal.ofReal (A * ((2 : ℝ)⁻¹ ^ s) ^ k)) :
    ∫⁻ y in Metric.closedBall z δ, ‖Real.log (α / ‖z - y‖)‖ₑ ∂ν ≤
      ENNReal.ofReal (A * (Real.log (α / δ) * (∑' k : ℕ, ((2 : ℝ)⁻¹ ^ s) ^ k) +
        Real.log 2 * (∑' k : ℕ, ((k : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ s) ^ k))) := by
  let q : ℝ := (2 : ℝ)⁻¹ ^ s
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by positivity) s
  have hq_lt : q < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hs
  have hS₁ : Summable (fun k : ℕ ↦ q ^ k) := summable_dyadic_rpow hs
  have hS₂ : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * q ^ k) :=
    summable_nat_add_one_mul_dyadic_rpow hs
  have hz_zero : ν {z} = 0 := by
    have hconst : Tendsto (fun _ : ℕ ↦ ν {z}) atTop (𝓝 (ν {z})) := tendsto_const_nhds
    have hg : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (A * q ^ k)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).const_mul A)
    refine le_antisymm (le_of_tendsto_of_tendsto' hconst hg fun k ↦ ?_) zero_le
    exact (measure_mono (singleton_subset_iff.mpr (mem_closedBall_self (by positivity)))).trans
      (hbound k)
  let shell : ℕ → Set ℂ := fun k ↦
    Metric.closedBall z (δ * (2 : ℝ)⁻¹ ^ k) \ Metric.closedBall z (δ * (2 : ℝ)⁻¹ ^ (k + 1))
  have hshell_meas : ∀ k, MeasurableSet (shell k) := fun _ ↦
    measurableSet_closedBall.diff measurableSet_closedBall
  have hshell_disj : Pairwise (fun i j ↦ Disjoint (shell i) (shell j)) := by
    have hlt : ∀ {i j : ℕ}, i < j → Disjoint (shell i) (shell j) := fun {i j} hij ↦ by
      rw [disjoint_left]
      intro y hyi hyj
      have hpow : (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ)⁻¹ ^ (i + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hij
      exact hyi.2 (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left hpow hδ.le) hyj.1)
    intro i j hij
    rcases hij.lt_or_gt with h | h
    · exact hlt h
    · exact (hlt h).symm
  have hshell_union : (⋃ k : ℕ, shell k) = Metric.closedBall z δ \ {z} := by
    ext y
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hy⟩
      refine ⟨closedBall_subset_closedBall ?_ hy.1, fun h ↦ hy.2 ?_⟩
      · exact mul_le_of_le_one_right hδ.le (pow_le_one₀ (by positivity) (by norm_num))
      · rw [h]; exact mem_closedBall_self (by positivity)
    · rintro ⟨hy_ball, hy_ne⟩
      have hpos : 0 < dist y z := dist_pos.mpr hy_ne
      have hlim : Tendsto (fun n : ℕ ↦ δ * (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)).const_mul δ)
      have hex : ∃ n : ℕ, δ * (2 : ℝ)⁻¹ ^ (n + 1) < dist y z :=
        ((tendsto_order.mp hlim).2 (dist y z) hpos).exists
      classical
      refine mem_iUnion.mpr ⟨Nat.find hex, ?_, not_le.mpr (Nat.find_spec hex)⟩
      rw [mem_closedBall]
      cases hk : Nat.find hex with
      | zero => simpa using mem_closedBall.mp hy_ball
      | succ m => exact not_lt.mp (Nat.find_min hex (hk ▸ Nat.lt_succ_self m))
  have hae : (Metric.closedBall z δ \ {z} : Set ℂ) =ᵐ[ν] Metric.closedBall z δ := by
    have hae_ne : ∀ᵐ y ∂ν, y ≠ z := ae_iff.mpr (by simpa using hz_zero)
    filter_upwards [hae_ne] with y hy
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩
  rw [Measure.restrict_congr_set hae.symm, ← hshell_union, lintegral_iUnion hshell_meas hshell_disj]
  have hlog_ad_nn : 0 ≤ Real.log (α / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδα)
  have hshell_le : ∀ k : ℕ, ∫⁻ y in shell k, ‖Real.log (α / ‖z - y‖)‖ₑ ∂ν ≤
      ENNReal.ofReal (A * (Real.log (α / δ) * q ^ k +
        Real.log 2 * (((k : ℝ) + 1) * q ^ k))) := fun k ↦ by
    let B : ℝ := Real.log (α / δ) + ((k : ℝ) + 1) * Real.log 2
    have hB_nn : 0 ≤ B :=
      add_nonneg hlog_ad_nn (mul_nonneg (by positivity) (Real.log_nonneg one_le_two))
    have hpt : ∀ y ∈ shell k, ‖Real.log (α / ‖z - y‖)‖ₑ ≤ ENNReal.ofReal B := fun y hy ↦ by
      have hlo : δ * (2 : ℝ)⁻¹ ^ (k + 1) < ‖z - y‖ := by
        simpa [dist_eq_norm, norm_sub_rev] using not_le.mp (mt mem_closedBall.mpr hy.2)
      have hhi : ‖z - y‖ ≤ δ * (2 : ℝ)⁻¹ ^ k := by
        simpa [dist_eq_norm, norm_sub_rev] using mem_closedBall.mp hy.1
      have hzy_pos : 0 < ‖z - y‖ := lt_trans (by positivity) hlo
      have hzy_le_α : ‖z - y‖ ≤ α :=
        hhi.trans ((mul_le_of_le_one_right hδ.le
          (pow_le_one₀ (by positivity) (by norm_num))).trans hδα)
      have hdiv_ge1 : 1 ≤ α / ‖z - y‖ := (one_le_div hzy_pos).mpr hzy_le_α
      have hdiv_le : α / ‖z - y‖ ≤ (α / δ) * (2 : ℝ) ^ (k + 1) := by
        calc α / ‖z - y‖ ≤ α / (δ * (2 : ℝ)⁻¹ ^ (k + 1)) :=
              div_le_div_of_nonneg_left (hδ.trans_le hδα).le (by positivity) hlo.le
          _ = (α / δ) * (2 : ℝ) ^ (k + 1) := by rw [inv_pow, div_mul_eq_div_div, div_inv_eq_mul]
      have hlog_nn : 0 ≤ Real.log (α / ‖z - y‖) := Real.log_nonneg hdiv_ge1
      have hlog_le : Real.log (α / ‖z - y‖) ≤ B := by
        calc Real.log (α / ‖z - y‖)
            ≤ Real.log ((α / δ) * (2 : ℝ) ^ (k + 1)) :=
              Real.log_le_log (by positivity) hdiv_le
          _ = Real.log (α / δ) + Real.log ((2 : ℝ) ^ (k + 1)) :=
              Real.log_mul (div_pos (hδ.trans_le hδα) hδ).ne' (by positivity)
          _ = B := by rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hlog_nn]
      exact ENNReal.ofReal_le_ofReal hlog_le
    calc ∫⁻ y in shell k, ‖Real.log (α / ‖z - y‖)‖ₑ ∂ν
        ≤ ∫⁻ _ in shell k, ENNReal.ofReal B ∂ν := by
          refine setLIntegral_mono' (hshell_meas k) fun y hy ↦ hpt y hy
      _ = ENNReal.ofReal B * ν (shell k) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (A * q ^ k) :=
          mul_le_mul_of_nonneg_left ((measure_mono sdiff_subset).trans (hbound k)) zero_le
      _ = ENNReal.ofReal (A * (Real.log (α / δ) * q ^ k +
            Real.log 2 * (((k : ℝ) + 1) * q ^ k))) := by
          rw [← ENNReal.ofReal_mul hB_nn]
          congr 1
          dsimp [B]
          ring
  refine (tsum_le_tsum hshell_le).trans_eq ?_
  have hterm_nn : ∀ k : ℕ, 0 ≤ A * (Real.log (α / δ) * q ^ k +
      Real.log 2 * (((k : ℝ) + 1) * q ^ k)) := fun k ↦
    mul_nonneg hA (add_nonneg (mul_nonneg hlog_ad_nn (pow_nonneg hq_pos.le _))
      (mul_nonneg (Real.log_nonneg one_le_two)
        (mul_nonneg (by positivity) (pow_nonneg hq_pos.le _))))
  have hS₁m : Summable fun k : ℕ ↦ Real.log (α / δ) * q ^ k := hS₁.mul_left _
  have hS₂m : Summable fun k : ℕ ↦ Real.log 2 * (((k : ℝ) + 1) * q ^ k) := hS₂.mul_left _
  have hsum : Summable fun k : ℕ ↦
      A * (Real.log (α / δ) * q ^ k + Real.log 2 * (((k : ℝ) + 1) * q ^ k)) :=
    (hS₁m.add hS₂m).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum]
  congr 1
  rw [(hS₁m.add hS₂m).tsum_mul_left A, hS₁m.tsum_add hS₂m, hS₁.tsum_mul_left _,
    hS₂.tsum_mul_left _]

private lemma integrableOn_log_div_closedBall_and_integral_le {ν : Measure ℂ} {z : ℂ}
    {δ α A s : ℝ} (hδ : 0 < δ) (hδα : δ ≤ α) (hA : 0 ≤ A) (hs : 0 < s)
    (hbound : ∀ k : ℕ,
      ν (Metric.closedBall z (δ * (2 : ℝ)⁻¹ ^ k)) ≤
        ENNReal.ofReal (A * ((2 : ℝ)⁻¹ ^ s) ^ k)) :
    IntegrableOn (fun y ↦ Real.log (α / ‖z - y‖)) (Metric.closedBall z δ) ν ∧
      ∫ y in Metric.closedBall z δ, |Real.log (α / ‖z - y‖)| ∂ν ≤
        A * (Real.log (α / δ) * (∑' k : ℕ, ((2 : ℝ)⁻¹ ^ s) ^ k) +
          Real.log 2 * (∑' k : ℕ, ((k : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ s) ^ k)) := by
  have hlin := lintegral_enorm_log_div_closedBall_le hδ hδα hA hs hbound
  have hint : IntegrableOn (fun y ↦ Real.log (α / ‖z - y‖)) (Metric.closedBall z δ) ν :=
    ⟨(by fun_prop : Measurable fun y ↦ Real.log (α / ‖z - y‖)).aestronglyMeasurable,
      hlin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have hlog_ad_nn : 0 ≤ Real.log (α / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδα)
  have hR_nn : 0 ≤ A * (Real.log (α / δ) * (∑' k : ℕ, ((2 : ℝ)⁻¹ ^ s) ^ k) +
      Real.log 2 * (∑' k : ℕ, ((k : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ s) ^ k)) :=
    mul_nonneg hA (add_nonneg (mul_nonneg hlog_ad_nn (tsum_nonneg fun _ ↦ by positivity))
      (mul_nonneg (Real.log_nonneg one_le_two) (tsum_nonneg fun _ ↦ by positivity)))
  have hof : ENNReal.ofReal (∫ y in Metric.closedBall z δ, |Real.log (α / ‖z - y‖)| ∂ν) =
      ∫⁻ y in Metric.closedBall z δ, ‖Real.log (α / ‖z - y‖)‖ₑ ∂ν := by
    simpa only [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_eNorm hint
  exact (ENNReal.ofReal_le_ofReal_iff hR_nn).mp (hof ▸ hlin)

private lemma dyadic_ball_upper_of_ball_upper {μ : Measure ℂ} {C s r₀ : ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hδr₀ : δ < r₀)
    (hball : ∀ z : ℂ, ∀ r : ℝ, 0 < r → r < r₀ →
      μ (Metric.closedBall z r) ≤ ENNReal.ofReal (C * r ^ s))
    (z : ℂ) (k : ℕ) :
    μ (Metric.closedBall z (δ * (2 : ℝ)⁻¹ ^ k)) ≤
      ENNReal.ofReal ((C * δ ^ s) * ((2 : ℝ)⁻¹ ^ s) ^ k) := by
  have hr_pos : 0 < δ * (2 : ℝ)⁻¹ ^ k := by positivity
  have hr_lt : δ * (2 : ℝ)⁻¹ ^ k < r₀ :=
    (mul_le_of_le_one_right hδ.le (pow_le_one₀ (by positivity) (by norm_num))).trans_lt hδr₀
  refine (hball z _ hr_pos hr_lt).trans_eq (congrArg ENNReal.ofReal ?_)
  rw [Real.mul_rpow hδ.le (by positivity), ← Real.rpow_natCast (2 : ℝ)⁻¹ k,
    ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) s, Real.rpow_mul (by positivity),
    Real.rpow_natCast, mul_assoc]

/-- If `μ` is a finite measure supported in `closedBall 0 R₀` satisfying a uniform small-ball
upper bound `μ (closedBall z r) ≤ C * r ^ s` with `s > 0`, then `y ↦ log ‖z - y‖` is
`μ`-integrable for every `z : ℂ`. -/
theorem integrable_log_norm_sub_of_ball_upper {μ : Measure ℂ} [IsFiniteMeasure μ]
    {R₀ C s r₀ : ℝ} (hμ : μ (Metric.closedBall (0 : ℂ) R₀)ᶜ = 0)
    (hC : 0 < C) (hs : 0 < s) (hr₀ : 0 < r₀)
    (hball : ∀ z : ℂ, ∀ r : ℝ, 0 < r → r < r₀ →
      μ (Metric.closedBall z r) ≤ ENNReal.ofReal (C * r ^ s))
    (z : ℂ) :
    Integrable (fun y ↦ Real.log ‖z - y‖) μ := by
  let δ : ℝ := min (r₀ / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hr₀) zero_lt_one
  have hδr₀ : δ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hint_in : IntegrableOn (fun y ↦ Real.log ‖z - y‖) (Metric.closedBall z δ) μ := by
    have hdiv := (integrableOn_log_div_closedBall_and_integral_le hδ hδ1
      (mul_nonneg hC.le (Real.rpow_nonneg hδ.le s)) hs
      (dyadic_ball_upper_of_ball_upper hδ hδr₀ hball z)).1
    have heq : (fun y ↦ Real.log ‖z - y‖) = -(fun y ↦ Real.log (1 / ‖z - y‖)) := by
      ext y; simp
    rw [heq]
    exact hdiv.neg
  have hint_out : IntegrableOn (fun y ↦ Real.log ‖z - y‖) (Metric.closedBall z δ)ᶜ μ := by
    let M : ℝ := max |Real.log δ| |Real.log (‖z‖ + max R₀ 1)|
    refine Integrable.of_bound
      (by fun_prop : Measurable fun y ↦ Real.log ‖z - y‖).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl,
      ae_mono Measure.restrict_le_self (mem_ae_iff.mpr hμ)] with y hy_out hy_ball
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy_out
    rw [mem_closedBall_zero_iff] at hy_ball
    have hhi : ‖z - y‖ ≤ ‖z‖ + max R₀ 1 :=
      (norm_sub_le z y).trans (by linarith [le_max_left R₀ 1])
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [Real.log_le_log hδ hy_out.le, neg_abs_le (Real.log δ),
        le_max_left |Real.log δ| |Real.log (‖z‖ + max R₀ 1)|],
      by linarith [Real.log_le_log (hδ.trans hy_out) hhi,
        le_abs_self (Real.log (‖z‖ + max R₀ 1)),
        le_max_right |Real.log δ| |Real.log (‖z‖ + max R₀ 1)|]⟩
  rw [← integrableOn_univ, ← union_compl_self (Metric.closedBall z δ)]
  exact hint_in.union hint_out

/-- Under a uniform small-ball upper bound `μ (closedBall z r) ≤ C * r ^ s` with `s > 0`, the
local logarithmic integral `∫ y in closedBall z δ, |log ‖z - y‖| ∂μ` vanishes uniformly in `z` as
`δ → 0⁺`. -/
theorem exists_integral_closedBall_abs_log_lt_of_ball_upper {μ : Measure ℂ} {C s r₀ : ℝ}
    (hC : 0 < C) (hs : 0 < s) (hr₀ : 0 < r₀)
    (hball : ∀ z : ℂ, ∀ r : ℝ, 0 < r → r < r₀ →
      μ (Metric.closedBall z r) ≤ ENNReal.ofReal (C * r ^ s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℂ, ∫ y in Metric.closedBall z δ, |Real.log ‖z - y‖| ∂μ < ε := by
  let S₁ : ℝ := ∑' k : ℕ, ((2 : ℝ)⁻¹ ^ s) ^ k
  let S₂ : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ s) ^ k
  let δ₀ : ℝ := min (r₀ / 2) (1 / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hr₀) (by norm_num)
  have hlim_log : Tendsto (fun δ : ℝ ↦ Real.log δ * δ ^ s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero hs
  have hlim_pow : Tendsto (fun δ : ℝ ↦ δ ^ s) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun δ : ℝ ↦ δ ^ s) 0 :=
      continuousAt_id.rpow_const (Or.inr hs.le)
    simpa [Real.zero_rpow hs.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun δ : ℝ ↦ C * (-S₁ * (Real.log δ * δ ^ s) + Real.log 2 * S₂ * δ ^ s))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum_lim := (hlim_log.const_mul (-S₁)).add (hlim_pow.const_mul (Real.log 2 * S₂))
    simpa using hsum_lim.const_mul C
  have hIoc : ∀ᶠ δ in 𝓝[>] 0, δ ∈ Set.Ioc 0 δ₀ := Ioc_mem_nhdsGT hδ₀
  have hev := hIoc.and ((tendsto_order.mp hlim).2 ε hε)
  obtain ⟨δ, ⟨hδ_pos, hδ_le⟩, hδ_lt⟩ := hev.exists
  have hδr₀ : δ < r₀ := hδ_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))
  have hδ1 : δ ≤ 1 := hδ_le.trans ((min_le_right _ _).trans (by norm_num))
  refine ⟨δ, hδ_pos, fun z ↦ ?_⟩
  have hbd := (integrableOn_log_div_closedBall_and_integral_le hδ_pos hδ1
    (mul_nonneg hC.le (Real.rpow_nonneg hδ_pos.le s)) hs
    (dyadic_ball_upper_of_ball_upper hδ_pos hδr₀ hball z)).2
  simp only [abs_neg, one_div, Real.log_inv] at hbd
  refine hbd.trans_lt (lt_of_eq_of_lt ?_ hδ_lt)
  dsimp only [S₁, S₂]
  ring

/-- If `μ` is a finite measure supported in `closedBall 0 R₀` satisfying a uniform small-ball
upper bound `μ (closedBall z r) ≤ C * r ^ s` with `s > 0`, then `planarLogPotential μ` is
globally continuous on `ℂ`. -/
theorem continuous_planarLogPotential_of_ball_upper {μ : Measure ℂ} [IsFiniteMeasure μ]
    {R₀ C s r₀ : ℝ} (hμ : μ (Metric.closedBall (0 : ℂ) R₀)ᶜ = 0)
    (hC : 0 < C) (hs : 0 < s) (hr₀ : 0 < r₀)
    (hball : ∀ z : ℂ, ∀ r : ℝ, 0 < r → r < r₀ →
      μ (Metric.closedBall z r) ≤ ENNReal.ofReal (C * r ^ s)) :
    Continuous (planarLogPotential μ) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := exists_integral_closedBall_abs_log_lt_of_ball_upper hC hs hr₀ hball
    (by positivity : 0 < ε / 3)
  let S : Set ℂ := Metric.closedBall z₀ (δ / 2)
  have hS_meas : MeasurableSet S := measurableSet_closedBall
  let η : ℝ := min (δ / 4) ((ε / 3) * (δ / 4) / (μ.real Set.univ + 1))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨η, hη, fun {z} hz ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hz
  have hz_d4 : ‖z - z₀‖ < δ / 4 := hz.trans_le (min_le_left _ _)
  have hz_d2 : ‖z - z₀‖ ≤ δ / 2 := hz_d4.le.trans (by linarith)
  have hint0 : Integrable (fun y ↦ Real.log ‖z₀ - y‖) μ :=
    integrable_log_norm_sub_of_ball_upper hμ hC hs hr₀ hball z₀
  have hintz : Integrable (fun y ↦ Real.log ‖z - y‖) μ :=
    integrable_log_norm_sub_of_ball_upper hμ hC hs hr₀ hball z
  have hsplit0 : planarLogPotential μ z₀ =
      ∫ y in S, Real.log ‖z₀ - y‖ ∂μ + ∫ y in Sᶜ, Real.log ‖z₀ - y‖ ∂μ := by
    rw [planarLogPotential_def, ← integral_add_compl hS_meas hint0]
  have hsplitz : planarLogPotential μ z =
      ∫ y in S, Real.log ‖z - y‖ ∂μ + ∫ y in Sᶜ, Real.log ‖z - y‖ ∂μ := by
    rw [planarLogPotential_def, ← integral_add_compl hS_meas hintz]
  have h_in_lt : ∀ w : ℂ, S ⊆ Metric.closedBall w δ →
      Integrable (fun y ↦ Real.log ‖w - y‖) μ →
      |∫ y in S, Real.log ‖w - y‖ ∂μ| < ε / 3 := fun w hsub hintw ↦ by
    have h1 : |∫ y in S, Real.log ‖w - y‖ ∂μ| ≤ ∫ y in S, |Real.log ‖w - y‖| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := μ.restrict S) (f := fun y ↦ Real.log ‖w - y‖)
    have h2 : ∫ y in S, |Real.log ‖w - y‖| ∂μ ≤
        ∫ y in Metric.closedBall w δ, |Real.log ‖w - y‖| ∂μ :=
      setIntegral_mono_set hintw.integrableOn.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall hsub)
    exact (h1.trans h2).trans_lt (hsmall w)
  have h_in0 : |∫ y in S, Real.log ‖z₀ - y‖ ∂μ| < ε / 3 :=
    h_in_lt z₀ (closedBall_subset_closedBall (by linarith)) hint0
  have h_inz : |∫ y in S, Real.log ‖z - y‖ ∂μ| < ε / 3 := by
    refine h_in_lt z (fun y hy ↦ ?_) hintz
    rw [mem_closedBall] at hy ⊢
    have htri := dist_triangle y z₀ z
    rw [dist_comm z₀ z, dist_eq_norm z z₀] at htri
    linarith
  have h_out : |∫ y in Sᶜ, Real.log ‖z - y‖ ∂μ - ∫ y in Sᶜ, Real.log ‖z₀ - y‖ ∂μ| < ε / 3 := by
    rw [← integral_sub hintz.integrableOn hint0.integrableOn]
    have hpt : ∀ᵐ y ∂(μ.restrict Sᶜ), ‖Real.log ‖z - y‖ - Real.log ‖z₀ - y‖‖ ≤
        ‖z - z₀‖ / (δ / 4) := by
      filter_upwards [ae_restrict_mem hS_meas.compl] with y hy
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
      have hlo0 : δ / 4 ≤ ‖z₀ - y‖ := by linarith
      have hloz : δ / 4 ≤ ‖z - y‖ := by
        have htri := norm_add_le (z - y) (z₀ - z)
        rw [sub_add_sub_cancel', norm_sub_rev z₀ z] at htri
        linarith
      have hdiff : |‖z - y‖ - ‖z₀ - y‖| ≤ ‖z - z₀‖ := by
        simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z - y) (z₀ - y)
      rw [Real.norm_eq_abs]
      exact (abs_log_sub_log_le (by positivity) hloz hlo0).trans
        (div_le_div_of_nonneg_right hdiff (by positivity))
    have hbound : |∫ y in Sᶜ, (Real.log ‖z - y‖ - Real.log ‖z₀ - y‖) ∂μ| ≤
        (‖z - z₀‖ / (δ / 4)) * μ.real Set.univ := by
      have hnorm : ‖∫ y in Sᶜ, (Real.log ‖z - y‖ - Real.log ‖z₀ - y‖) ∂μ‖ ≤
          ∫ _ in Sᶜ, (‖z - z₀‖ / (δ / 4)) ∂μ :=
        norm_integral_le_of_norm_le (integrable_const _) hpt
      rw [Real.norm_eq_abs, integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
        mul_comm] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _))
        (by positivity))
    refine hbound.trans_lt ?_
    have hz_eta : ‖z - z₀‖ ≤ (ε / 3) * (δ / 4) / (μ.real Set.univ + 1) :=
      hz.le.trans (min_le_right _ _)
    have hdiv : ‖z - z₀‖ / (δ / 4) ≤ (ε / 3) / (μ.real Set.univ + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc ‖z - z₀‖ * (μ.real Set.univ + 1)
          ≤ ((ε / 3) * (δ / 4) / (μ.real Set.univ + 1)) * (μ.real Set.univ + 1) :=
            mul_le_mul_of_nonneg_right hz_eta (by positivity)
        _ = (ε / 3) * (δ / 4) := div_mul_cancel₀ _ (by positivity)
    calc (‖z - z₀‖ / (δ / 4)) * μ.real Set.univ
        ≤ ((ε / 3) / (μ.real Set.univ + 1)) * μ.real Set.univ :=
          mul_le_mul_of_nonneg_right hdiv ENNReal.toReal_nonneg
      _ < ((ε / 3) / (μ.real Set.univ + 1)) * (μ.real Set.univ + 1) := by
          gcongr; linarith
      _ = ε / 3 := div_mul_cancel₀ _ (by positivity)
  rw [hsplitz, hsplit0]
  calc |(∫ y in S, Real.log ‖z - y‖ ∂μ + ∫ y in Sᶜ, Real.log ‖z - y‖ ∂μ) -
        (∫ y in S, Real.log ‖z₀ - y‖ ∂μ + ∫ y in Sᶜ, Real.log ‖z₀ - y‖ ∂μ)|
      = |∫ y in S, Real.log ‖z - y‖ ∂μ - ∫ y in S, Real.log ‖z₀ - y‖ ∂μ +
          (∫ y in Sᶜ, Real.log ‖z - y‖ ∂μ - ∫ y in Sᶜ, Real.log ‖z₀ - y‖ ∂μ)| := by
          congr 1; ring
    _ ≤ |∫ y in S, Real.log ‖z - y‖ ∂μ| + |∫ y in S, Real.log ‖z₀ - y‖ ∂μ| +
          |∫ y in Sᶜ, Real.log ‖z - y‖ ∂μ - ∫ y in Sᶜ, Real.log ‖z₀ - y‖ ∂μ| := by
          linarith [abs_add_le (∫ y in S, Real.log ‖z - y‖ ∂μ - ∫ y in S, Real.log ‖z₀ - y‖ ∂μ)
            (∫ y in Sᶜ, Real.log ‖z - y‖ ∂μ - ∫ y in Sᶜ, Real.log ‖z₀ - y‖ ∂μ),
            abs_sub (∫ y in S, Real.log ‖z - y‖ ∂μ) (∫ y in S, Real.log ‖z₀ - y‖ ∂μ)]
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h_inz h_in0) h_out
    _ = ε := by ring

/-- An Ahlfors-regular measure `μ` on `K ⊆ ℂ` supported on `K` satisfies an ambient ball upper
bound `μ (closedBall z r) ≤ c₂ * 2 ^ s * r ^ s` for all `z : ℂ` and `0 < r` with `2 * r < R₀`. -/
theorem ball_upper_of_isAhlforsRegularUpTo {μ : Measure ℂ} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    {K : Set ℂ} (hμ : μ Kᶜ = 0) (hreg : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ K) (z : ℂ)
    {r : ℝ} (hr : 0 < r) (hrR₀ : ENNReal.ofReal (2 * r) < R₀) :
    μ (Metric.closedBall z r) ≤ ENNReal.ofReal (c₂ * 2 ^ s * r ^ s) := by
  have hsub : Metric.closedBall z r ⊆ (K ∩ Metric.closedBall z r) ∪ Kᶜ := fun y hy ↦ by
    by_cases hyK : y ∈ K
    · exact Or.inl ⟨hyK, hy⟩
    · exact Or.inr hyK
  have hmeas_eq : μ (Metric.closedBall z r) = μ (K ∩ Metric.closedBall z r) :=
    le_antisymm
      ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hμ, add_zero])))
      (measure_mono inter_subset_right)
  rw [hmeas_eq]
  rcases (K ∩ Metric.closedBall z r).eq_empty_or_nonempty with hemp | ⟨w, hwK, hwz⟩
  · simp [hemp]
  have hsub : K ∩ Metric.closedBall z r ⊆ K ∩ Metric.closedBall w (2 * r) := fun y ⟨hyK, hyz⟩ ↦
    ⟨hyK, mem_closedBall.mpr (by
      rw [mem_closedBall] at hwz hyz
      have htri := dist_triangle y z w
      rw [dist_comm z w] at htri
      linarith)⟩
  have hup := hreg.measure_inter_closedBall_le hwK (by positivity) hrR₀
  have halg : c₂ * (2 * r) ^ s = c₂ * 2 ^ s * r ^ s := by
    rw [Real.mul_rpow zero_le_two hr.le, mul_assoc]
  exact (measure_mono hsub).trans (halg ▸ hup)

/-- If `μ` is a finite measure supported on a compact set `K ⊆ ℂ` and is Ahlfors
`(s, c₁, c₂)`-regular on `K` up to scale `R₀` with `s > 0`, then `planarLogPotential μ` is
globally continuous on `ℂ`. -/
theorem continuous_planarLogPotential_of_isAhlforsRegularUpTo {μ : Measure ℂ} [IsFiniteMeasure μ]
    {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {K : Set ℂ} (hs : 0 < s) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hreg : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ K) :
    Continuous (planarLogPotential μ) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hμR : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hR) hμ
  obtain ⟨ρ, -, hρ_pos, hρ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hreg.R₀_pos
  have hr₀_pos : 0 < (ρ / 2) := half_pos (ENNReal.ofReal_pos.mp hρ_pos)
  exact continuous_planarLogPotential_of_ball_upper hμR
    (mul_pos hreg.c₂_pos (Real.rpow_pos_of_pos zero_lt_two s)) hs hr₀_pos fun z r hr hrlt ↦
      ball_upper_of_isAhlforsRegularUpTo hμ hreg z hr
        ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hρ_lt)

private lemma dyadic_norm_ball_upper_of_isAhlforsRegularUpTo {μ : Measure ℂ} {K : Set ℂ}
    {s c₁ c₂ r : ℝ} {R₀ : ℝ≥0∞} (hc₁ : 0 < c₁) (hμ : μ Kᶜ = 0)
    (hreg : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ K) {ξ : ℂ} (hξ : ξ ∈ K) (hr : 0 < r)
    (hrR₀ : ENNReal.ofReal (4 * r) < R₀) (z : ℂ) :
    let E := K ∩ Metric.closedBall ξ r
    let ν := (μ E)⁻¹ • μ
    ν E = 1 ∧ ∀ k : ℕ,
      ν (Metric.closedBall z ((2 * r) * (2 : ℝ)⁻¹ ^ k)) ≤
        ENNReal.ofReal ((c₂ * 4 ^ s / c₁) * ((2 : ℝ)⁻¹ ^ s) ^ k) := by
  intro E ν
  have hr_lt : ENNReal.ofReal r < R₀ :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hrR₀
  have hm_lo : ENNReal.ofReal (c₁ * r ^ s) ≤ μ E := hreg.le_measure_inter_closedBall hξ hr hr_lt
  have hm_hi : μ E ≤ ENNReal.ofReal (c₂ * r ^ s) := hreg.measure_inter_closedBall_le hξ hr hr_lt
  have hc₁r_pos : 0 < c₁ * r ^ s := mul_pos hc₁ (Real.rpow_pos_of_pos hr s)
  have hm_pos : 0 < μ E := (ENNReal.ofReal_pos.mpr hc₁r_pos).trans_le hm_lo
  have hm_ne_top : μ E ≠ ⊤ := (hm_hi.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨by
    simp only [ν, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hm_pos.ne' hm_ne_top, fun k ↦ ?_⟩
  have hm_inv_le : (μ E)⁻¹ ≤ ENNReal.ofReal (c₁ * r ^ s)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hc₁r_pos]
    exact ENNReal.inv_le_inv.mpr hm_lo
  let ρ : ℝ := (2 * r) * (2 : ℝ)⁻¹ ^ k
  have h2ρ_le : 2 * ρ ≤ 4 * r := by
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    calc 2 * ((2 * r) * (2 : ℝ)⁻¹ ^ k) = (4 * r) * (2 : ℝ)⁻¹ ^ k := by ring
      _ ≤ (4 * r) * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 4 * r := mul_one _
  have hμ_ball := ball_upper_of_isAhlforsRegularUpTo hμ hreg z (by positivity : 0 < ρ)
    ((ENNReal.ofReal_le_ofReal h2ρ_le).trans_lt hrR₀)
  have hmul := mul_le_mul' hm_inv_le hμ_ball
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁r_pos.le)] at hmul
  refine hmul.trans_eq (congrArg ENNReal.ofReal ?_)
  have h4 : (2 : ℝ) ^ s * (2 : ℝ) ^ s = (4 : ℝ) ^ s := by
    rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
  have hρ_rpow : ρ ^ s = (2 ^ s * r ^ s) * ((2 : ℝ)⁻¹ ^ s) ^ k := by
    dsimp [ρ]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow zero_le_two hr.le,
      ← Real.rpow_natCast (2 : ℝ)⁻¹ k, ← Real.rpow_mul (by positivity),
      mul_comm (k : ℝ) s, Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [hρ_rpow]
  have hrs_ne := (Real.rpow_pos_of_pos hr s).ne'
  calc (c₁ * r ^ s)⁻¹ * (c₂ * 2 ^ s * ((2 ^ s * r ^ s) * ((2 : ℝ)⁻¹ ^ s) ^ k))
      = (c₂ * (2 ^ s * 2 ^ s) / c₁) * (r ^ s / r ^ s) * ((2 : ℝ)⁻¹ ^ s) ^ k := by ring
    _ = (c₂ * 4 ^ s / c₁) * ((2 : ℝ)⁻¹ ^ s) ^ k := by rw [h4, div_self hrs_ne, mul_one]

/-- Scale-invariant normalized logarithmic kernel bound on Ahlfors-regular balls: given `s > 0`,
`c₁ > 0`, `c₂ > 0`, there exists `M₀ > 0` depending only on `(s, c₁, c₂)` such that for every
compact `K ⊆ ℂ`, every measure `μ` supported on `K` that is Ahlfors `(s, c₁, c₂)`-regular on `K`
up to scale `R₀`, every `ξ ∈ K`, every `0 < r` with `4 * r < R₀`, and every `z : ℂ`,
`∫ y in K ∩ closedBall ξ r, log (4 * r / ‖z - y‖) ∂((μ (K ∩ closedBall ξ r))⁻¹ • μ) ≤ M₀`. -/
theorem exists_integral_log_div_norm_le_of_isAhlforsRegularUpTo {s c₁ c₂ : ℝ}
    (hs : 0 < s) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ M₀ > 0, ∀ {μ : Measure ℂ} {K : Set ℂ} {R₀ : ℝ≥0∞},
      IsCompact K → μ Kᶜ = 0 → IsAhlforsRegularUpTo μ s c₁ c₂ R₀ K →
      ∀ ξ ∈ K, ∀ {r : ℝ}, 0 < r → ENNReal.ofReal (4 * r) < R₀ → ∀ z : ℂ,
      ∫ y in K ∩ Metric.closedBall ξ r, Real.log (4 * r / ‖z - y‖)
        ∂((μ (K ∩ Metric.closedBall ξ r))⁻¹ • μ) ≤ M₀ := by
  let S₁ : ℝ := ∑' k : ℕ, ((2 : ℝ)⁻¹ ^ s) ^ k
  let S₂ : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ s) ^ k
  let M₀ : ℝ := (c₂ * 4 ^ s / c₁) * Real.log 2 * (S₁ + S₂) + Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM₀_pos : 0 < M₀ := by
    have h1 : 0 ≤ (c₂ * 4 ^ s / c₁) * Real.log 2 * (S₁ + S₂) :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hc₂.le (Real.rpow_nonneg (by norm_num) s))
        hc₁.le) hlog2_pos.le) (add_nonneg (tsum_nonneg fun _ ↦ by positivity)
        (tsum_nonneg fun _ ↦ by positivity))
    linarith
  refine ⟨M₀, hM₀_pos, fun {μ K R₀} hK hμ hreg ξ hξ {r} hr hrR₀ z ↦ ?_⟩
  let E : Set ℂ := K ∩ Metric.closedBall ξ r
  let ν : Measure ℂ := (μ E)⁻¹ • μ
  obtain ⟨hν_E, hν_dyadic⟩ :=
    dyadic_norm_ball_upper_of_isAhlforsRegularUpTo hc₁ hμ hreg hξ hr hrR₀ z
  have hν_E_real : ν.real E = 1 := by
    change ((μ E)⁻¹ • μ).real E = 1
    rw [Measure.real, hν_E, ENNReal.toReal_one]
  have hA_nn : 0 ≤ c₂ * 4 ^ s / c₁ :=
    div_nonneg (mul_nonneg hc₂.le (Real.rpow_nonneg (by norm_num) s)) hc₁.le
  obtain ⟨hint_in_ball, hint_in_le⟩ := integrableOn_log_div_closedBall_and_integral_le
    (δ := 2 * r) (α := 4 * r) (by positivity) (by linarith) hA_nn hs hν_dyadic
  have hint_in : IntegrableOn (fun y ↦ Real.log (4 * r / ‖z - y‖))
      (E ∩ Metric.closedBall z (2 * r)) ν :=
    hint_in_ball.mono_set inter_subset_right
  have h_out_ae : ∀ᵐ y ∂(ν.restrict (E \ Metric.closedBall z (2 * r))),
      Real.log (4 * r / (‖z - ξ‖ + r)) ≤ Real.log (4 * r / ‖z - y‖) ∧
        Real.log (4 * r / ‖z - y‖) ≤ Real.log 2 := by
    filter_upwards [ae_restrict_mem ((hK.isClosed.measurableSet.inter
      measurableSet_closedBall).diff measurableSet_closedBall)] with y ⟨hyE, hy_out⟩
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy_out
    have hyξ : ‖ξ - y‖ ≤ r := by simpa [dist_eq_norm, norm_sub_rev] using mem_closedBall.mp hyE.2
    have hhi : ‖z - y‖ ≤ ‖z - ξ‖ + r := by
      have htri := norm_add_le (z - ξ) (ξ - y)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hzy_pos : 0 < ‖z - y‖ := lt_trans (by positivity) hy_out
    refine ⟨Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hzy_pos hhi),
      Real.log_le_log (div_pos (by positivity) hzy_pos) ?_⟩
    calc 4 * r / ‖z - y‖ ≤ 4 * r / (2 * r) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hy_out.le
      _ = 2 := by field_simp [hr.ne']; norm_num
  have hint_out : IntegrableOn (fun y ↦ Real.log (4 * r / ‖z - y‖))
      (E \ Metric.closedBall z (2 * r)) ν := by
    let M_out : ℝ := max |Real.log (4 * r / (‖z - ξ‖ + r))| (Real.log 2)
    have hν_fin : IsFiniteMeasure (ν.restrict (E \ Metric.closedBall z (2 * r))) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono sdiff_subset).trans_lt (hν_E ▸ ENNReal.one_lt_top)⟩
    refine Integrable.of_bound
      (by fun_prop : Measurable fun y ↦ Real.log (4 * r / ‖z - y‖)).aestronglyMeasurable M_out ?_
    filter_upwards [h_out_ae] with y ⟨hlo, hhi⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log (4 * r / (‖z - ξ‖ + r))),
        le_max_left |Real.log (4 * r / (‖z - ξ‖ + r))| (Real.log 2)],
      by linarith [le_max_right |Real.log (4 * r / (‖z - ξ‖ + r))| (Real.log 2)]⟩
  have hint_E : IntegrableOn (fun y ↦ Real.log (4 * r / ‖z - y‖)) E ν := by
    rw [← inter_union_sdiff E (Metric.closedBall z (2 * r))]
    exact hint_in.union hint_out
  have h_in_bound : ∫ y in E ∩ Metric.closedBall z (2 * r), Real.log (4 * r / ‖z - y‖) ∂ν ≤
      (c₂ * 4 ^ s / c₁) * Real.log 2 * (S₁ + S₂) := by
    have h1 : ∫ y in E ∩ Metric.closedBall z (2 * r), Real.log (4 * r / ‖z - y‖) ∂ν ≤
        ∫ y in E ∩ Metric.closedBall z (2 * r), |Real.log (4 * r / ‖z - y‖)| ∂ν :=
      setIntegral_mono_ae hint_in hint_in.norm (Eventually.of_forall fun _ ↦ le_abs_self _)
    have h2 : ∫ y in E ∩ Metric.closedBall z (2 * r), |Real.log (4 * r / ‖z - y‖)| ∂ν ≤
        ∫ y in Metric.closedBall z (2 * r), |Real.log (4 * r / ‖z - y‖)| ∂ν :=
      setIntegral_mono_set hint_in_ball.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall inter_subset_right)
    refine (h1.trans h2).trans (hint_in_le.trans_eq ?_)
    have h42 : 4 * r / (2 * r) = 2 := by field_simp [hr.ne']; norm_num
    rw [h42]
    dsimp only [S₁, S₂]
    ring
  have h_out_bound : ∫ y in E \ Metric.closedBall z (2 * r), Real.log (4 * r / ‖z - y‖) ∂ν ≤
      Real.log 2 := by
    have hν_out_fin : ν (E \ Metric.closedBall z (2 * r)) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt (hν_E ▸ ENNReal.one_lt_top)
    refine (setIntegral_mono_ae_restrict hint_out (integrableOn_const hν_out_fin.ne)
      (h_out_ae.mono fun _ h ↦ h.2)).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    calc ν.real (E \ Metric.closedBall z (2 * r)) * Real.log 2
        ≤ ν.real E * Real.log 2 :=
          mul_le_mul_of_nonneg_right (measureReal_mono sdiff_subset (hν_E ▸ ENNReal.one_lt_top).ne)
            hlog2_pos.le
      _ = Real.log 2 := by rw [hν_E_real, one_mul]
  rw [← integral_inter_add_sdiff measurableSet_closedBall hint_E]
  exact add_le_add h_in_bound h_out_bound

end BallUpperAndAhlfors

/-! ### Witnesses -/

section Witnesses

/-- Positive witness: the planar logarithmic potential of Lebesgue measure restricted to the closed
unit disk `closedBall (0 : ℂ) 1` is globally continuous on `ℂ`. -/
theorem continuous_planarLogPotential_volume_closedBall :
    Continuous (planarLogPotential (volume.restrict (Metric.closedBall (0 : ℂ) 1))) := by
  let μ : Measure ℂ := volume.restrict (Metric.closedBall (0 : ℂ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by
    simpa [μ] using (isCompact_closedBall (0 : ℂ) 1).measure_lt_top⟩
  have hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_closedBall.compl, compl_inter_self, measure_empty]
  let C : ℝ := volume.real (Metric.closedBall (0 : ℂ) 1)
  have hlt : volume (Metric.closedBall (0 : ℂ) 1) < ⊤ :=
    (isCompact_closedBall (0 : ℂ) 1).measure_lt_top
  have hC : 0 < C :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : ℂ) one_pos).ne' hlt.ne
  refine continuous_planarLogPotential_of_ball_upper hμ hC (by norm_num : (0 : ℝ) < 2) one_pos
    fun z r hr _ ↦ ?_
  have hvol : volume (Metric.closedBall z r) = ENNReal.ofReal (C * r ^ (2 : ℝ)) := by
    rw [Measure.addHaar_closedBall' volume z hr.le, Complex.finrank_real_complex,
      ← Real.rpow_natCast r 2, Nat.cast_ofNat, mul_comm, ENNReal.ofReal_mul hC.le]
    congr 1
    exact (ENNReal.ofReal_toReal hlt.ne).symm
  exact (Measure.restrict_apply_le _ _).trans_eq hvol

/-- Sharpness witness: the planar logarithmic potential of the Dirac mass `Measure.dirac (0 : ℂ)`
(which is Ahlfors `0`-regular) is discontinuous at `0`, showing that `s > 0` cannot be relaxed to
`s = 0`. -/
theorem not_continuousAt_planarLogPotential_dirac :
    ¬ ContinuousAt (planarLogPotential (Measure.dirac (0 : ℂ))) 0 := by
  intro hcont
  have hlim : Tendsto (fun n : ℕ ↦ ((Real.exp (-(n : ℝ) - 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have hre : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) - 1)) atTop (𝓝 (0 : ℝ)) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_add tendsto_const_nhds)
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hre
  have hval := hcont.tendsto.comp hlim
  simp only [Function.comp_def, planarLogPotential_dirac, sub_zero, norm_zero, Real.log_zero,
    Complex.norm_real, Real.norm_eq_abs] at hval
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hval) (1 / 2) (by norm_num)).exists
  have h_eq : Real.log |Real.exp (-(n : ℝ) - 1)| = -(n : ℝ) - 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
  rw [h_eq, Real.dist_eq, sub_zero, abs_of_neg (by linarith)] at hn
  linarith

end Witnesses

end MeasureTheory
