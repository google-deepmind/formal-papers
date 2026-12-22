module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.PositiveDefinite.AddGroup
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Group.Convolution.Support
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.OpenSubgroup
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.MeasureTheory.Integral.PeakFunction
import TauCeti.Topology.Algebra.Group.OpenSubgroup.SigmaCompact

/-!
# Convolution on locally compact abelian groups

Pointwise and `Lᵖ` group convolution on Hausdorff locally compact abelian groups equipped with a
regular Haar measure, without assuming σ-finiteness or second countability:
`(f₁ ∗ f₂)(x) = ∫ g, f₁ g * f₂ (g⁻¹ * x) ∂μ` and `f̃(x) = star (f x⁻¹)`.

## Main declarations

* `MeasureTheory.groupConvolution`, `MeasureTheory.groupInvolution`: pointwise group convolution and
  involution.
* `MeasureTheory.continuous_groupConvolution_of_hasCompactSupport`,
  `MeasureTheory.hasCompactSupport_groupConvolution`, `MeasureTheory.groupConvolution_comm`,
  `MeasureTheory.groupConvolution_comm_of_hasCompactSupport`,
  `MeasureTheory.groupConvolution_assoc_of_hasCompactSupport`: compactly supported continuous
  convolution.
* `MeasureTheory.Lp.convolutionL_comm`: commutativity of `Lp.convolutionL` on `L¹`.
* `MeasureTheory.Integrable.ae_integrable_groupConvolution`,
  `MeasureTheory.Integrable.groupConvolution`,
  `MeasureTheory.Integrable.convolutionL_toL1_ae_eq_groupConvolution`,
  `MeasureTheory.Integrable.integral_norm_groupConvolution_le`,
  `MeasureTheory.Integrable.groupConvolution_comm_ae`,
  `MeasureTheory.Integrable.groupConvolution_assoc_ae`: almost-everywhere pointwise `L¹`
  convolution theory via σ-compact open subgroup reduction.
* `MeasureTheory.L1ConvAlgebra`: the commutative Banach algebra `L¹(G, μ; ℂ)` under convolution.
* `MeasureTheory.MemLp.groupConvolutionC0`, `MeasureTheory.Lp.groupConvolutionC0`:
  `L² * L² ⊆ C₀(G, ℂ)` with `‖f₁ ∗ f₂‖_u ≤ ‖f₁‖₂ * ‖f₂‖₂`.
* `MeasureTheory.MemLp.groupConvolution_groupInvolution_eq_inner`,
  `MeasureTheory.MemLp.groupConvolution_groupInvolution_one`,
  `MeasureTheory.MemLp.isPositiveDefiniteSub_groupConvolution_groupInvolution`: inner-product
  realization and positive-definiteness of `f ∗ f̃`.
* `MeasureTheory.exists_groupConvolution_hasCompactSupport_norm_sub_lt`: uniform density of
  `C_c ∗ C_c` in `C₀(G, ℂ)`.

## Source correspondence

General foundation module for convolution on Hausdorff locally compact abelian groups.
-/

public section

noncomputable section

open ComplexConjugate Filter Function MeasureTheory Set Topology
open scoped CompactlySupported ComplexOrder ENNReal InnerProductSpace Pointwise ZeroAtInfty

namespace MeasureTheory

/-! ### Pointwise group convolution -/

section PointwiseGroupConv

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- Pointwise group convolution `(f₁ ∗ f₂)(x) = ∫ g, f₁ g * f₂ (g⁻¹ * x) ∂μ` of complex-valued
functions on a measurable group `(G, μ)`. -/
def groupConvolution (μ : Measure G) (f₁ f₂ : G → ℂ) (x : G) : ℂ :=
  ∫ g, f₁ g * f₂ (g⁻¹ * x) ∂μ

/-- Definitional formula for `groupConvolution`. -/
theorem groupConvolution_def (μ : Measure G) (f₁ f₂ : G → ℂ) :
    groupConvolution μ f₁ f₂ = fun x ↦ ∫ g, f₁ g * f₂ (g⁻¹ * x) ∂μ := (rfl)

@[simp, grind =]
theorem groupConvolution_apply (μ : Measure G) (f₁ f₂ : G → ℂ) (x : G) :
    groupConvolution μ f₁ f₂ x = ∫ g, f₁ g * f₂ (g⁻¹ * x) ∂μ := (rfl)

@[simp]
theorem groupConvolution_zero_left (μ : Measure G) (f₂ : G → ℂ) : groupConvolution μ 0 f₂ = 0 := by
  funext x; simp

@[simp]
theorem groupConvolution_zero_right (μ : Measure G) (f₁ : G → ℂ) : groupConvolution μ f₁ 0 = 0 := by
  funext x; simp

@[simp]
theorem groupConvolution_smul_left (μ : Measure G) (c : ℂ) (f₁ f₂ : G → ℂ) :
    groupConvolution μ (c • f₁) f₂ = c • groupConvolution μ f₁ f₂ := by
  funext x
  simp only [groupConvolution_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

@[simp]
theorem groupConvolution_smul_right (μ : Measure G) (c : ℂ) (f₁ f₂ : G → ℂ) :
    groupConvolution μ f₁ (c • f₂) = c • groupConvolution μ f₁ f₂ := by
  funext x
  simp only [groupConvolution_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    integral_const_mul]

/-- Pointwise group convolution is additive in the first argument wherever both integrands are
integrable. -/
theorem groupConvolution_add_left {μ : Measure G} {f₁ f₁' f₂ : G → ℂ} {x : G}
    (h₁ : Integrable (fun g ↦ f₁ g * f₂ (g⁻¹ * x)) μ)
    (h₁' : Integrable (fun g ↦ f₁' g * f₂ (g⁻¹ * x)) μ) :
    groupConvolution μ (f₁ + f₁') f₂ x =
      groupConvolution μ f₁ f₂ x + groupConvolution μ f₁' f₂ x := by
  simp only [groupConvolution_apply, Pi.add_apply, add_mul]; exact integral_add h₁ h₁'

/-- Pointwise group convolution is additive in the second argument wherever both integrands are
integrable. -/
theorem groupConvolution_add_right {μ : Measure G} {f₁ f₂ f₂' : G → ℂ} {x : G}
    (h₂ : Integrable (fun g ↦ f₁ g * f₂ (g⁻¹ * x)) μ)
    (h₂' : Integrable (fun g ↦ f₁ g * f₂' (g⁻¹ * x)) μ) :
    groupConvolution μ f₁ (f₂ + f₂') x =
      groupConvolution μ f₁ f₂ x + groupConvolution μ f₁ f₂' x := by
  simp only [groupConvolution_apply, Pi.add_apply, mul_add]; exact integral_add h₂ h₂'

/-- Pointwise group convolution is invariant under replacing either factor by an almost-everywhere
equal function, at every point `x : G`, for a regular Haar measure `μ`. -/
theorem groupConvolution_congr_ae [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f₁ g₁ f₂ g₂ : G → ℂ} (h₁ : f₁ =ᵐ[μ] g₁) (h₂ : f₂ =ᵐ[μ] g₂) (x : G) :
    groupConvolution μ f₁ f₂ x = groupConvolution μ g₁ g₂ x := by
  simp only [groupConvolution_apply]
  refine integral_congr_ae ?_
  filter_upwards [h₁, (Measure.quasiMeasurePreserving_inv_mul_of_regular μ x).ae_eq_comp h₂]
    with g hg₁ hg₂
  simp only [Function.comp_apply] at hg₂
  rw [hg₁, hg₂]

end PointwiseGroupConv

section GroupConvComm

variable {G : Type*} [CommGroup G] [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]

/-- On a commutative group with a left-invariant and inversion-invariant measure, pointwise group
convolution is commutative everywhere. -/
theorem groupConvolution_comm {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (f₁ f₂ : G → ℂ) : groupConvolution μ f₁ f₂ = groupConvolution μ f₂ f₁ := by
  funext x
  simp only [groupConvolution_apply]
  calc ∫ g, f₁ g * f₂ (g⁻¹ * x) ∂μ
      = ∫ g, f₁ (x * g) * f₂ ((x * g)⁻¹ * x) ∂μ := (integral_mul_left_eq_self _ x).symm
    _ = ∫ g, f₁ (x * g) * f₂ g⁻¹ ∂μ := by congr 1 with g; simp [mul_inv_rev, mul_comm]
    _ = ∫ g, f₁ (x * g⁻¹) * f₂ (g⁻¹)⁻¹ ∂μ := (integral_inv_eq_self _ μ).symm
    _ = ∫ g, f₂ g * f₁ (g⁻¹ * x) ∂μ := by
        congr 1 with g; rw [inv_inv, mul_comm x g⁻¹, mul_comm (f₁ _)]

end GroupConvComm

/-! ### Pointwise group involution -/

section PointwiseGroupInvolution

variable {G : Type*}

/-- Pointwise group involution `f̃(x) = star (f x⁻¹)` of a complex-valued function on `G`. -/
def groupInvolution [Inv G] (f : G → ℂ) (x : G) : ℂ := star (f x⁻¹)

/-- Definitional formula for `groupInvolution`. -/
theorem groupInvolution_def [Inv G] (f : G → ℂ) :
    groupInvolution f = fun x ↦ star (f x⁻¹) := (rfl)

@[simp, grind =]
theorem groupInvolution_apply [Inv G] (f : G → ℂ) (x : G) :
    groupInvolution f x = star (f x⁻¹) := (rfl)

@[simp]
theorem groupInvolution_involutive [InvolutiveInv G] (f : G → ℂ) :
    groupInvolution (groupInvolution f) = f := by
  funext x; simp

/-- `groupInvolution` preserves continuity when inversion on `G` is continuous. -/
theorem Continuous.groupInvolution [Inv G] [TopologicalSpace G] [ContinuousInv G]
    {f : G → ℂ} (hf : Continuous f) : Continuous (groupInvolution f) :=
  continuous_star.comp (hf.comp continuous_inv)

/-- `groupInvolution` preserves compact support when inversion on `G` is a homeomorphism. -/
theorem HasCompactSupport.groupInvolution [InvolutiveInv G] [TopologicalSpace G] [ContinuousInv G]
    {f : G → ℂ} (hf : HasCompactSupport f) : HasCompactSupport (groupInvolution f) :=
  (hf.comp_homeomorph (Homeomorph.inv G)).comp_left (star_zero ℂ)

/-- For an inversion-invariant measure, `groupInvolution` preserves every `Lᵖ` seminorm. -/
theorem eLpNorm_groupInvolution [InvolutiveInv G] [MeasurableSpace G] [MeasurableInv G]
    {μ : Measure G} [μ.IsInvInvariant] (f : G → ℂ) (p : ℝ≥0∞) :
    eLpNorm (groupInvolution f) p μ = eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · have hinv : AEStronglyMeasurable (f ∘ Inv.inv) μ :=
      hf.comp_quasiMeasurePreserving (Measure.measurePreserving_inv μ).quasiMeasurePreserving
    have hstar : AEStronglyMeasurable (groupInvolution f) μ :=
      continuous_star.comp_aestronglyMeasurable hinv
    rw [eLpNorm_congr_norm_ae hstar hinv (.of_forall fun x ↦ by simp)]
    exact eLpNorm_comp_measurePreserving hf (Measure.measurePreserving_inv μ)
  · have hnot : ¬ AEStronglyMeasurable (groupInvolution f) μ := fun h ↦ hf <| by
      have h1 := continuous_star.comp_aestronglyMeasurable
        (h.comp_quasiMeasurePreserving (Measure.measurePreserving_inv μ).quasiMeasurePreserving)
      simpa only [Function.comp_def, groupInvolution_apply, inv_inv, star_star] using h1
    rw [eLpNorm_of_not_aestronglyMeasurable hnot, eLpNorm_of_not_aestronglyMeasurable hf]

/-- For an inversion-invariant measure, `groupInvolution` preserves membership in `Lᵖ`. -/
theorem MemLp.groupInvolution [InvolutiveInv G] [MeasurableSpace G] [MeasurableInv G]
    {μ : Measure G} [μ.IsInvInvariant] {f : G → ℂ} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    MemLp (MeasureTheory.groupInvolution f) p μ :=
  (hf.comp_measurePreserving (Measure.measurePreserving_inv μ)).star

/-- For an inversion-invariant measure, `groupInvolution` preserves integrability. -/
theorem Integrable.groupInvolution [InvolutiveInv G] [MeasurableSpace G] [MeasurableInv G]
    {μ : Measure G} [μ.IsInvInvariant] {f : G → ℂ} (hf : Integrable f μ) :
    Integrable (MeasureTheory.groupInvolution f) μ :=
  memLp_one_iff_integrable.mp (memLp_one_iff_integrable.mpr hf).groupInvolution

end PointwiseGroupInvolution

section PointwiseGroupConvInvolution

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- Pointwise integral formula for `(f ∗ f̃)(1)` in terms of `‖f g‖²`. -/
theorem groupConvolution_groupInvolution_one_eq_integral (μ : Measure G) (f : G → ℂ) :
    groupConvolution μ f (groupInvolution f) 1 = ∫ g, ((‖f g‖ ^ 2 : ℝ) : ℂ) ∂μ := by
  simp only [groupConvolution_apply, groupInvolution_apply, mul_one, inv_inv, RCLike.star_def,
    Complex.mul_conj', Complex.ofReal_pow]

end PointwiseGroupConvInvolution

/-! ### Compactly supported continuous convolution -/

section CompactlySupportedConv

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {μ : Measure G}

/-- The convolution of a compactly supported continuous function with a continuous function is
continuous against any measure finite on compact sets. -/
theorem continuous_groupConvolution_of_hasCompactSupport [OpensMeasurableSpace G]
    [IsFiniteMeasureOnCompacts μ] {f₁ f₂ : G → ℂ} (hf₁c : Continuous f₁)
    (hf₁s : HasCompactSupport f₁) (hf₂c : Continuous f₂) :
    Continuous (groupConvolution μ f₁ f₂) := by
  refine TauCeti.continuous_integral_of_compact_support μ hf₁s ?_ fun x g hne ↦
    subset_tsupport _ (left_ne_zero_of_mul hne)
  exact (hf₁c.comp continuous_snd).mul (hf₂c.comp (continuous_snd.inv.mul continuous_fst))

/-- The convolution of two compactly supported functions has compact support. -/
theorem hasCompactSupport_groupConvolution {f₁ f₂ : G → ℂ} (hf₁s : HasCompactSupport f₁)
    (hf₂s : HasCompactSupport f₂) : HasCompactSupport (groupConvolution μ f₁ f₂) :=
  TauCeti.hasCompactSupport_integral_of_inv_mul_mem μ hf₁s hf₂s fun _ _ hne ↦
    ⟨subset_tsupport _ (left_ne_zero_of_mul hne), subset_tsupport _ (right_ne_zero_of_mul hne)⟩

private theorem integral_complex_eq_smul_haar [LocallyCompactSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    {h : G → ℂ} (hhc : Continuous h) (hhs : HasCompactSupport h) :
    ∫ g, h g ∂μ = (Measure.haarScalarFactor μ Measure.haar : ℝ) • ∫ g, h g ∂Measure.haar := by
  have hiμ : Integrable h μ := hhc.integrable_of_hasCompactSupport hhs
  have hiH : Integrable h Measure.haar := hhc.integrable_of_hasCompactSupport hhs
  apply Complex.ext
  · have hre := Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ Measure.haar
      (Complex.continuous_re.comp hhc) (hhs.comp_left Complex.zero_re)
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at hre
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← RCLike.re_eq_complex_re, ← integral_re hiμ, ← integral_re hiH]
    exact hre
  · have him := Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ Measure.haar
      (Complex.continuous_im.comp hhc) (hhs.comp_left Complex.zero_im)
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at him
    rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      ← RCLike.im_eq_complex_im, ← integral_im hiμ, ← integral_im hiH]
    exact him

/-- Convolution of compactly supported continuous functions is associative with respect to any
left-invariant measure finite on compact sets. -/
theorem groupConvolution_assoc_of_hasCompactSupport [OpensMeasurableSpace G] [MeasurableMul G]
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {f₁ f₂ f₃ : G → ℂ}
    (hf₁c : Continuous f₁) (hf₁s : HasCompactSupport f₁) (hf₂c : Continuous f₂)
    (hf₂s : HasCompactSupport f₂) (hf₃c : Continuous f₃) :
    groupConvolution μ (groupConvolution μ f₁ f₂) f₃ =
      groupConvolution μ f₁ (groupConvolution μ f₂ f₃) := by
  funext x
  simp only [groupConvolution_apply]
  calc ∫ t, (∫ g, f₁ g * f₂ (g⁻¹ * t) ∂μ) * f₃ (t⁻¹ * x) ∂μ
      = ∫ t, ∫ g, f₁ g * f₂ (g⁻¹ * t) * f₃ (t⁻¹ * x) ∂μ ∂μ := by
          congr 1 with t; exact (integral_mul_const _ _).symm
    _ = ∫ g, ∫ t, f₁ g * f₂ (g⁻¹ * t) * f₃ (t⁻¹ * x) ∂μ ∂μ := by
          refine integral_integral_swap_of_hasCompactSupport ?_
            (TauCeti.hasCompactSupport_uncurry_of_inv_mul_mem hf₁s hf₂s fun t g htg ↦
              ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul htg)),
                subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul htg))⟩)
          exact ((hf₁c.comp continuous_snd).mul
            (hf₂c.comp (continuous_snd.inv.mul continuous_fst))).mul
            (hf₃c.comp (continuous_fst.inv.mul continuous_const))
    _ = ∫ g, f₁ g * ∫ t, f₂ (g⁻¹ * t) * f₃ (t⁻¹ * x) ∂μ ∂μ := by
          congr 1 with g; simp_rw [mul_assoc, integral_const_mul]
    _ = ∫ g, f₁ g * ∫ u, f₂ u * f₃ (u⁻¹ * (g⁻¹ * x)) ∂μ ∂μ := by
          congr 1 with g; congr 1
          rw [← integral_mul_left_eq_self (fun t ↦ f₂ (g⁻¹ * t) * f₃ (t⁻¹ * x)) g]
          congr 1 with u; simp [mul_inv_rev, mul_assoc]

end CompactlySupportedConv

section CompactlySupportedConvComm

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- For compactly supported continuous functions on a locally compact abelian group, convolution
with respect to any left-invariant measure finite on compact sets is commutative. -/
theorem groupConvolution_comm_of_hasCompactSupport {f₁ f₂ : G → ℂ} (hf₁c : Continuous f₁)
    (hf₁s : HasCompactSupport f₁) (hf₂c : Continuous f₂) (hf₂s : HasCompactSupport f₂) :
    groupConvolution μ f₁ f₂ = groupConvolution μ f₂ f₁ := by
  funext x
  simp only [groupConvolution_apply]
  rw [integral_complex_eq_smul_haar μ (h := fun g ↦ f₁ g * f₂ (g⁻¹ * x))
      (hf₁c.mul (hf₂c.comp (continuous_inv.mul continuous_const))) hf₁s.mul_right,
    integral_complex_eq_smul_haar μ (h := fun g ↦ f₂ g * f₁ (g⁻¹ * x))
      (hf₂c.mul (hf₁c.comp (continuous_inv.mul continuous_const))) hf₂s.mul_right]
  exact congrArg _ (congrFun (groupConvolution_comm (μ := Measure.haar) f₁ f₂) x)

end CompactlySupportedConvComm

/-! ### Commutativity of `Lp.convolutionL` on abelian LCA groups -/

section LpConvolutionComm

variable {G 𝕜 : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] [RCLike 𝕜]

/-- On a locally compact abelian group with a regular Haar measure, `L¹` convolution
`Lp.convolutionL` is commutative. -/
theorem Lp.convolutionL_comm (f₁ f₂ : Lp 𝕜 1 μ) :
    Lp.convolutionL μ 1 ENNReal.one_ne_top f₁ f₂ =
      Lp.convolutionL μ 1 ENNReal.one_ne_top f₂ f₁ := by
  have hconv := (Lp.convolutionL (𝕜 := 𝕜) (E := 𝕜) μ 1 ENNReal.one_ne_top).continuous₂
  have hD := Lp.dense_setOf_continuous_hasCompactSupport (E := 𝕜) (μ := μ) ENNReal.one_ne_top
  refine congrFun (Continuous.ext_on (hD.prod hD) hconv (hconv.comp continuous_swap) ?_) (f₁, f₂)
  rintro ⟨u, v⟩ ⟨⟨h, hhc, hhs, hu⟩, ⟨k, hkc, hks, hv⟩⟩
  obtain rfl : u = (hhc.integrable_of_hasCompactSupport (μ := μ) hhs).toL1 h :=
    Lp.ext (hu.trans (hhc.integrable_of_hasCompactSupport (μ := μ) hhs).coeFn_toL1.symm)
  obtain rfl : v = (hkc.integrable_of_hasCompactSupport (μ := μ) hks).toL1 k :=
    Lp.ext (hv.trans (hkc.integrable_of_hasCompactSupport (μ := μ) hks).coeFn_toL1.symm)
  refine Lp.ext ?_
  filter_upwards [Lp.convolutionL_toL1_ae_eq (μ := μ) hhc hhs hkc hks,
    Lp.convolutionL_toL1_ae_eq (μ := μ) hkc hks hhc hhs] with x hx₁ hx₂
  simp only [uncurry_apply_pair, Function.comp_apply, Prod.swap_prod_mk]
  rw [hx₁, hx₂]
  simp only [smul_eq_mul]
  calc ∫ g, h g * k (g⁻¹ * x) ∂μ
      = ∫ g, h (x * g) * k ((x * g)⁻¹ * x) ∂μ := (integral_mul_left_eq_self _ x).symm
    _ = ∫ g, h (x * g) * k g⁻¹ ∂μ := by congr 1 with g; simp [mul_inv_rev, mul_comm]
    _ = ∫ g, h (x * g⁻¹) * k (g⁻¹)⁻¹ ∂μ := (integral_inv_eq_self _ μ).symm
    _ = ∫ g, k g * h (g⁻¹ * x) ∂μ := by
        congr 1 with g; rw [inv_inv, mul_comm x g⁻¹, mul_comm (h _)]

end LpConvolutionComm

/-! ### Pointwise a.e. convolution for arbitrary `L¹` functions -/

section L1PointwiseHelpers

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

private def cauchyLim {α : Type*} (φ : ℕ → α → ℂ) (x : α) : ℂ := by
  classical
  exact if CauchySeq (fun n ↦ φ n x) then limUnder atTop (fun n ↦ φ n x) else 0

private theorem cauchyLim_of_tendsto {α : Type*} {φ : ℕ → α → ℂ} {x : α} {y : ℂ}
    (h : Tendsto (fun n ↦ φ n x) atTop (𝓝 y)) : cauchyLim φ x = y := by
  classical
  simp [cauchyLim, h.cauchySeq, h.limUnder_eq]

private theorem exists_seq_hasCompactSupport_tendsto_ae {μ : Measure G} [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ) :
    ∃ φ : ℕ → G → ℂ, (∀ n, Continuous (φ n)) ∧ (∀ n, HasCompactSupport (φ n)) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ φ n x) atTop (𝓝 (f x))) := by
  have hex : ∀ n : ℕ, ∃ g : G → ℂ, HasCompactSupport g ∧
      eLpNorm (f - g) 1 μ ≤ (2 : ℝ≥0∞)⁻¹ ^ n ∧ Continuous g ∧ MemLp g 1 μ := fun n ↦
    (memLp_one_iff_integrable.mpr hf).exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
      ENNReal.one_ne_top (pow_ne_zero n (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
  choose φ hφs hφn hφc hφm using hex
  refine ⟨φ, hφc, hφs, ?_⟩
  have hmeas : ∀ n, AEMeasurable (fun x ↦ ‖f x - φ n x‖ₑ) μ := fun n ↦
    (hf.aestronglyMeasurable.sub (hφm n).aestronglyMeasurable).eNorm
  have hsum_lt : ∫⁻ x, ∑' n, ‖f x - φ n x‖ₑ ∂μ < ∞ := by
    rw [lintegral_tsum hmeas]
    refine lt_of_le_of_lt (tsum_le_tsum (g := fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ n) fun n ↦ ?_) ?_
    · have h := hφn n
      rwa [eLpNorm_one_eq_lintegral_eNorm
        (hf.aestronglyMeasurable.sub (hφm n).aestronglyMeasurable)] at h
    · rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
      exact tsub_pos_of_lt (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
  filter_upwards [(ae_lt_top' (AEMeasurable.tsum hmeas) hsum_lt.ne).mono fun _ h ↦ h.ne] with x hx
  have h0' := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_eNorm, norm_sub_rev] using h0'

private theorem stronglyMeasurable_comp_inv_mul_of_hasCompactSupport {H : OpenSubgroup G}
    (hH : IsSigmaCompact (H : Set G)) {ψ : G → ℂ} (hψc : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hψH : tsupport ψ ⊆ (H : Set G)) :
    StronglyMeasurable (fun p : H × H ↦ ψ ((p.1 : G)⁻¹ * (p.2 : G))) := by
  have : SigmaCompactSpace H := isSigmaCompact_iff_sigmaCompactSpace.1 hH
  have hψH_comp : HasCompactSupport (fun z : H ↦ ψ (z : G)) :=
    (IsInducing.subtypeVal.isCompact_preimage' hψs (by simpa [Subtype.range_coe_subtype] using hψH))
      |>.closure_of_subset fun z hz ↦ subset_tsupport ψ hz
  have hu : ∀ r : ℕ, ∃ u : C(H, ℝ), EqOn u 1 (compactCovering H r) ∧ HasCompactSupport u := by
    intro r
    obtain ⟨u, hu1, hus, -, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_compactCovering H r) isOpen_univ (subset_univ _)
    exact ⟨u, hu1, hus⟩
  choose u hu1 hus using hu
  have hsm : ∀ r : ℕ, StronglyMeasurable
      (fun p : H × H ↦ (u r p.1 : ℂ) * ψ ((p.1 : G)⁻¹ * (p.2 : G))) := fun r ↦ by
    have hcont : Continuous fun p : H × H ↦ (u r p.1 : ℂ) * ψ ((p.1 : G)⁻¹ * (p.2 : G)) :=
      (Complex.continuous_ofReal.comp ((u r).continuous.comp continuous_fst)).mul
        (hψc.comp ((continuous_subtypeVal.comp continuous_fst).inv.mul
          (continuous_subtypeVal.comp continuous_snd)))
    have hsupp_swap : HasCompactSupport
        (uncurry fun x y : H ↦ (u r y : ℂ) * ψ ((y : G)⁻¹ * (x : G))) :=
      TauCeti.hasCompactSupport_uncurry_of_inv_mul_mem (hus r) hψH_comp fun x y hxy ↦
        ⟨subset_tsupport _ fun hy0 ↦ hxy (by simp [hy0]),
          subset_tsupport _ fun hxy0 ↦ by
            simp only [MulMemClass.coe_mul, InvMemClass.coe_inv] at hxy0
            exact hxy (by simp [hxy0])⟩
    exact (hsupp_swap.comp_homeomorph (Homeomorph.prodComm H H)).stronglyMeasurable_of_prod hcont
  refine stronglyMeasurable_of_tendsto atTop hsm (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨R, hR⟩ := exists_mem_compactCovering p.1
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨R, fun r hr ↦ ?_⟩)
  have h1 : u r p.1 = 1 := hu1 r (compactCovering_subset H hr hR)
  simp [h1]

private theorem stronglyMeasurable_cauchyLim {α : Type*} [MeasurableSpace α]
    {ψ : ℕ → α → ℂ} (hψ : ∀ n, StronglyMeasurable (ψ n)) :
    StronglyMeasurable (cauchyLim ψ) := by
  let C : Set α := {a | CauchySeq fun n ↦ ψ n a}
  have hC_eq : C = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N,
      {a | dist (ψ m a) (ψ n a) < ((k : ℝ) + 1)⁻¹} := by
    ext a
    simp only [C, mem_ofPred_eq, Metric.cauchySeq_iff, mem_iInter, mem_iUnion]
    refine ⟨fun h k ↦ h ((k : ℝ) + 1)⁻¹ (inv_pos.2 (by positivity)), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans (by simpa [one_div] using hk)⟩
  have hC : MeasurableSet C := by
    rw [hC_eq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt ((hψ m).measurable.dist (hψ n).measurable) measurable_const
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ (hψ n).indicator hC)
    (tendsto_pi_nhds.2 fun a ↦ ?_)
  by_cases ha : a ∈ C
  · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete ha
    simpa [ha, cauchyLim_of_tendsto hy] using hy
  · classical
    have h0 : (fun n ↦ C.indicator (ψ n) a) = fun _ ↦ 0 := funext fun n ↦ indicator_of_notMem ha _
    have hc : cauchyLim ψ a = 0 := by simp [cauchyLim, show ¬ CauchySeq (fun n ↦ ψ n a) from ha]
    rw [h0, hc]
    exact tendsto_const_nhds

end L1PointwiseHelpers

section L1PointwiseConv

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

private theorem groupConvolution_prod_summary {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) :
    (∀ᵐ x ∂μ, Integrable (fun g ↦ f₁ g * f₂ (g⁻¹ * x)) μ) ∧
      Integrable (groupConvolution μ f₁ f₂) μ ∧
      ∫ x, ‖groupConvolution μ f₁ f₂ x‖ ∂μ ≤ (∫ x, ‖f₁ x‖ ∂μ) * (∫ x, ‖f₂ x‖ ∂μ) := by
  obtain ⟨φ, hφc, hφs, hφae⟩ := exists_seq_hasCompactSupport_tendsto_ae hf₁
  obtain ⟨ψ, hψc, hψs, hψae⟩ := exists_seq_hasCompactSupport_tendsto_ae hf₂
  let g₁ : G → ℂ := cauchyLim φ
  let g₂ : G → ℂ := cauchyLim ψ
  have hg₁_ae : g₁ =ᵐ[μ] f₁ := hφae.mono fun _ hx ↦ cauchyLim_of_tendsto hx
  have hg₂_ae : g₂ =ᵐ[μ] f₂ := hψae.mono fun _ hx ↦ cauchyLim_of_tendsto hx
  obtain ⟨H, hSH, hH⟩ := (isSigmaCompact_iUnion_of_isCompact _ fun n ↦
    (hφs n).union (hψs n)).exists_openSubgroup
  have hφH : ∀ n, tsupport (φ n) ⊆ (H : Set G) := fun n ↦
    subset_union_left.trans ((subset_iUnion (fun k ↦ tsupport (φ k) ∪ tsupport (ψ k)) n).trans hSH)
  have hψH : ∀ n, tsupport (ψ n) ⊆ (H : Set G) := fun n ↦
    subset_union_right.trans ((subset_iUnion (fun k ↦ tsupport (φ k) ∪ tsupport (ψ k)) n).trans hSH)
  have hg_compl : ∀ {χ : ℕ → G → ℂ}, (∀ n, tsupport (χ n) ⊆ (H : Set G)) →
      cauchyLim χ =ᵐ[μ.restrict (H : Set G)ᶜ] 0 := fun {χ} hχH ↦
    (ae_restrict_iff' H.isOpen.measurableSet.compl).2 <| .of_forall fun x hx ↦
      cauchyLim_of_tendsto <| by
        have h0 : (fun n ↦ χ n x) = fun _ ↦ 0 := funext fun n ↦
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hχH n hmem)
        rw [h0]; exact tendsto_const_nhds
  have hg₁_compl : g₁ =ᵐ[μ.restrict (H : Set G)ᶜ] 0 := hg_compl hφH
  have hg₂_compl : g₂ =ᵐ[μ.restrict (H : Set G)ᶜ] 0 := hg_compl hψH
  set ν : Measure H := μ.comap ((↑) : H → G)
  have : SigmaFinite ν := hH.sigmaFinite_comap (μ := μ)
  have hg₁_int : Integrable (fun y : H ↦ g₁ y) ν :=
    (integrable_iff_comap_subtypeVal_of_ae_eq_zero H.isOpen.measurableSet hg₁_compl).mp
      (hf₁.congr hg₁_ae.symm)
  have hg₂_int : Integrable (fun y : H ↦ g₂ y) ν :=
    (integrable_iff_comap_subtypeVal_of_ae_eq_zero H.isOpen.measurableSet hg₂_compl).mp
      (hf₂.congr hg₂_ae.symm)
  have hsm : StronglyMeasurable fun p : H × H ↦ g₁ p.1 * g₂ ((p.1 : G)⁻¹ * (p.2 : G)) :=
    ((stronglyMeasurable_cauchyLim fun n ↦
      ((hφc n).comp continuous_subtypeVal).stronglyMeasurable).comp_measurable measurable_fst).mul
      (stronglyMeasurable_cauchyLim fun n ↦
        stronglyMeasurable_comp_inv_mul_of_hasCompactSupport hH (hψc n) (hψs n) (hψH n))
  have hprod : Integrable (fun p : H × H ↦ g₁ p.1 * g₂ ((p.1 : G)⁻¹ * (p.2 : G))) (ν.prod ν) := by
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hsm.eNorm.aemeasurable]
    have heq : (∫⁻ y : H, ∫⁻ x : H, ‖g₁ y * g₂ ((y : G)⁻¹ * (x : G))‖ₑ ∂ν ∂ν) =
        (∫⁻ y : H, ‖g₁ y‖ₑ ∂ν) * ∫⁻ x : H, ‖g₂ x‖ₑ ∂ν := by
      calc _ = ∫⁻ y : H, ‖g₁ y‖ₑ * ∫⁻ x : H, ‖g₂ ((y⁻¹ * x : H) : G)‖ₑ ∂ν ∂ν := by
              congr 1 with y; simp_rw [eNorm_mul]; exact lintegral_const_mul' _ _ eNorm_ne_top
        _ = ∫⁻ y : H, ‖g₁ y‖ₑ * ∫⁻ x : H, ‖g₂ x‖ₑ ∂ν ∂ν := by
              congr 1 with y; congr 1
              exact lintegral_mul_left_eq_self (fun x : H ↦ ‖g₂ x‖ₑ) y⁻¹
        _ = (∫⁻ y : H, ‖g₁ y‖ₑ ∂ν) * ∫⁻ x : H, ‖g₂ x‖ₑ ∂ν :=
              lintegral_mul_const' _ _ hg₂_int.hasFiniteIntegral.ne
    rw [heq]; exact ENNReal.mul_lt_top hg₁_int.hasFiniteIntegral hg₂_int.hasFiniteIntegral
  have hEq : groupConvolution μ f₁ f₂ = groupConvolution μ g₁ g₂ :=
    funext fun x ↦ groupConvolution_congr_ae hg₁_ae.symm hg₂_ae.symm x
  have hcompl : groupConvolution μ g₁ g₂ =ᵐ[μ.restrict (H : Set G)ᶜ] 0 :=
    H.ae_restrict_compl_integral_smul_inv_mul_eq_zero hg₁_compl hg₂_compl
  have hconv_sub : (fun x : H ↦ groupConvolution μ g₁ g₂ (x : G)) =
      fun x : H ↦ ∫ y : H, g₁ y * g₂ ((y : G)⁻¹ * (x : G)) ∂ν := funext fun x ↦
    H.integral_smul_inv_mul_eq_comap hg₁_compl g₂ (x : G)
  have hconv_int : Integrable (groupConvolution μ f₁ f₂) μ := by
    rw [hEq, integrable_iff_comap_subtypeVal_of_ae_eq_zero H.isOpen.measurableSet hcompl]
    change Integrable (fun x : H ↦ groupConvolution μ g₁ g₂ (x : G)) ν
    rw [hconv_sub]; exact hprod.integral_prod_right
  refine ⟨?_, hconv_int, ?_⟩
  · have hae_H : ∀ᵐ x ∂μ.restrict (H : Set G), Integrable (fun y ↦ g₁ y * g₂ (y⁻¹ * x)) μ := by
      rw [ae_restrict_iff_subtype H.isOpen.measurableSet]
      filter_upwards [hprod.prod_left_ae] with x hx
      exact (integrable_iff_comap_subtypeVal_of_ae_eq_zero H.isOpen.measurableSet
        (hg₁_compl.mono fun y hy ↦ by simp [hy])).mpr hx
    have hae_compl : ∀ᵐ x ∂μ.restrict (H : Set G)ᶜ, Integrable (fun y ↦ g₁ y * g₂ (y⁻¹ * x)) μ :=
      (ae_restrict_iff' H.isOpen.measurableSet.compl).2 <| .of_forall fun x hx ↦
        (integrable_zero G ℂ μ).congr
          (H.ae_smul_inv_mul_eq_zero_of_notMem hg₁_compl hg₂_compl hx).symm
    filter_upwards [ae_of_ae_restrict_of_ae_restrict_compl (H : Set G) hae_H hae_compl] with x hx
    refine hx.congr ?_
    filter_upwards [hg₁_ae,
      (Measure.quasiMeasurePreserving_inv_mul_of_regular μ x).ae_eq_comp hg₂_ae] with y hy₁ hy₂
    simp only [Function.comp_apply] at hy₂
    rw [hy₁, hy₂]
  · have hnorm_compl : (fun x ↦ ‖groupConvolution μ g₁ g₂ x‖) =ᵐ[μ.restrict (H : Set G)ᶜ] 0 :=
      hcompl.mono fun _ hx ↦ by dsimp only; rw [hx, Pi.zero_apply, norm_zero]; rfl
    have hg₁_ncompl : (fun x ↦ ‖g₁ x‖) =ᵐ[μ.restrict (H : Set G)ᶜ] 0 :=
      hg₁_compl.mono fun _ hx ↦ by dsimp only; rw [hx, Pi.zero_apply, norm_zero]; rfl
    have hg₂_ncompl : (fun x ↦ ‖g₂ x‖) =ᵐ[μ.restrict (H : Set G)ᶜ] 0 :=
      hg₂_compl.mono fun _ hx ↦ by dsimp only; rw [hx, Pi.zero_apply, norm_zero]; rfl
    rw [hEq, H.integral_eq_comap hnorm_compl,
      integral_congr_ae (hg₁_ae.symm.mono fun _ h ↦ congrArg norm h),
      integral_congr_ae (hg₂_ae.symm.mono fun _ h ↦ congrArg norm h),
      H.integral_eq_comap hg₁_ncompl, H.integral_eq_comap hg₂_ncompl]
    calc ∫ x : H, ‖groupConvolution μ g₁ g₂ (x : G)‖ ∂ν
        ≤ ∫ x : H, ∫ y : H, ‖g₁ y * g₂ ((y : G)⁻¹ * (x : G))‖ ∂ν ∂ν := by
            refine integral_mono ?_ hprod.norm.integral_prod_right fun x ↦ ?_
            · exact (integrable_iff_comap_subtypeVal_of_ae_eq_zero H.isOpen.measurableSet
                hnorm_compl).mp (hEq ▸ hconv_int.norm)
            · rw [congrFun hconv_sub x]
              exact norm_integral_le_integral_norm _
      _ = ∫ y : H, ∫ x : H, ‖g₁ y * g₂ ((y : G)⁻¹ * (x : G))‖ ∂ν ∂ν :=
            (integral_integral_swap hprod.norm).symm
      _ = ∫ y : H, ‖g₁ y‖ * ∫ x : H, ‖g₂ x‖ ∂ν ∂ν := by
            congr 1 with y; simp_rw [norm_mul, integral_const_mul]; congr 1
            exact integral_mul_left_eq_self (fun x : H ↦ ‖g₂ x‖) y⁻¹
      _ = (∫ y : H, ‖g₁ y‖ ∂ν) * ∫ x : H, ‖g₂ x‖ ∂ν := integral_mul_const _ _

/-- For any two integrable functions `f₁, f₂` on a locally compact Hausdorff abelian group with a
regular Haar measure, the convolution integrand `g ↦ f₁ g * f₂ (g⁻¹ * x)` is integrable for almost
every `x`. -/
theorem Integrable.ae_integrable_groupConvolution {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) :
    ∀ᵐ x ∂μ, Integrable (fun g ↦ f₁ g * f₂ (g⁻¹ * x)) μ :=
  (groupConvolution_prod_summary hf₁ hf₂).1

/-- The pointwise convolution of two integrable functions on a locally compact Hausdorff abelian
group with a regular Haar measure is integrable. -/
theorem Integrable.groupConvolution {f₁ f₂ : G → ℂ} (hf₁ : Integrable f₁ μ)
    (hf₂ : Integrable f₂ μ) :
    Integrable (MeasureTheory.groupConvolution μ f₁ f₂) μ :=
  (groupConvolution_prod_summary hf₁ hf₂).2.1

/-- Young's `L¹` inequality for pointwise group convolution:
`∫ ‖f₁ ∗ f₂‖ ≤ (∫ ‖f₁‖) * (∫ ‖f₂‖)`. -/
theorem Integrable.integral_norm_groupConvolution_le {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) :
    ∫ x, ‖MeasureTheory.groupConvolution μ f₁ f₂ x‖ ∂μ ≤ (∫ x, ‖f₁ x‖ ∂μ) * (∫ x, ‖f₂ x‖ ∂μ) :=
  (groupConvolution_prod_summary hf₁ hf₂).2.2

variable (μ) in
/-- Continuous bilinear realization of pointwise `groupConvolution` on `Lp ℂ 1 μ`. -/
private def pointwiseConvL :
    Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun u v ↦ ((L1.integrable_coeFn u).groupConvolution (L1.integrable_coeFn v)).toL1
        (groupConvolution μ u v))
      (fun u₁ u₂ v ↦ Lp.ext <| by
        let w₁ := ((L1.integrable_coeFn u₁).groupConvolution (L1.integrable_coeFn v)).toL1
          (groupConvolution μ u₁ v)
        let w₂ := ((L1.integrable_coeFn u₂).groupConvolution (L1.integrable_coeFn v)).toL1
          (groupConvolution μ u₂ v)
        filter_upwards [((L1.integrable_coeFn (u₁ + u₂)).groupConvolution
            (L1.integrable_coeFn v)).coeFn_toL1,
          Lp.coeFn_add w₁ w₂,
          ((L1.integrable_coeFn u₁).groupConvolution (L1.integrable_coeFn v)).coeFn_toL1,
          ((L1.integrable_coeFn u₂).groupConvolution (L1.integrable_coeFn v)).coeFn_toL1,
          (L1.integrable_coeFn u₁).ae_integrable_groupConvolution (L1.integrable_coeFn v),
          (L1.integrable_coeFn u₂).ae_integrable_groupConvolution (L1.integrable_coeFn v)]
          with x h0 ha h1 h2 hi1 hi2
        rw [h0, ha, Pi.add_apply, h1, h2,
          groupConvolution_congr_ae (Lp.coeFn_add u₁ u₂) EventuallyEq.rfl x,
          groupConvolution_add_left hi1 hi2])
      (fun c u v ↦ Lp.ext <| by
        let w := ((L1.integrable_coeFn u).groupConvolution (L1.integrable_coeFn v)).toL1
          (groupConvolution μ u v)
        filter_upwards [((L1.integrable_coeFn (c • u)).groupConvolution
            (L1.integrable_coeFn v)).coeFn_toL1,
          Lp.coeFn_smul c w,
          ((L1.integrable_coeFn u).groupConvolution (L1.integrable_coeFn v)).coeFn_toL1]
          with x h0 hs h1
        rw [h0, hs, Pi.smul_apply, h1,
          groupConvolution_congr_ae (Lp.coeFn_smul c u) EventuallyEq.rfl x,
          groupConvolution_smul_left, Pi.smul_apply])
      (fun u v₁ v₂ ↦ Lp.ext <| by
        let w₁ := ((L1.integrable_coeFn u).groupConvolution (L1.integrable_coeFn v₁)).toL1
          (groupConvolution μ u v₁)
        let w₂ := ((L1.integrable_coeFn u).groupConvolution (L1.integrable_coeFn v₂)).toL1
          (groupConvolution μ u v₂)
        filter_upwards [((L1.integrable_coeFn u).groupConvolution
            (L1.integrable_coeFn (v₁ + v₂))).coeFn_toL1,
          Lp.coeFn_add w₁ w₂,
          ((L1.integrable_coeFn u).groupConvolution (L1.integrable_coeFn v₁)).coeFn_toL1,
          ((L1.integrable_coeFn u).groupConvolution (L1.integrable_coeFn v₂)).coeFn_toL1,
          (L1.integrable_coeFn u).ae_integrable_groupConvolution (L1.integrable_coeFn v₁),
          (L1.integrable_coeFn u).ae_integrable_groupConvolution (L1.integrable_coeFn v₂)]
          with x h0 ha h1 h2 hi1 hi2
        rw [h0, ha, Pi.add_apply, h1, h2,
          groupConvolution_congr_ae EventuallyEq.rfl (Lp.coeFn_add v₁ v₂) x,
          groupConvolution_add_right hi1 hi2])
      (fun c u v ↦ Lp.ext <| by
        let w := ((L1.integrable_coeFn u).groupConvolution (L1.integrable_coeFn v)).toL1
          (groupConvolution μ u v)
        filter_upwards [((L1.integrable_coeFn u).groupConvolution
            (L1.integrable_coeFn (c • v))).coeFn_toL1,
          Lp.coeFn_smul c w,
          ((L1.integrable_coeFn u).groupConvolution (L1.integrable_coeFn v)).coeFn_toL1]
          with x h0 hs h1
        rw [h0, hs, Pi.smul_apply, h1,
          groupConvolution_congr_ae EventuallyEq.rfl (Lp.coeFn_smul c v) x,
          groupConvolution_smul_right, Pi.smul_apply]))
    1 fun u v ↦ by
      simp only [LinearMap.mk₂_apply, one_mul]
      rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm,
        integral_congr_ae (((L1.integrable_coeFn u).groupConvolution
          (L1.integrable_coeFn v)).coeFn_toL1.mono fun _ h ↦ congrArg norm h)]
      exact (L1.integrable_coeFn u).integral_norm_groupConvolution_le (L1.integrable_coeFn v)

private theorem pointwiseConvL_apply (u v : Lp ℂ 1 μ) :
    pointwiseConvL μ u v =
      ((L1.integrable_coeFn u).groupConvolution (L1.integrable_coeFn v)).toL1
        (groupConvolution μ u v) := rfl

/-- For arbitrary integrable functions `f₁, f₂`, the `L¹` operator convolution `Lp.convolutionL`
agrees almost everywhere with the pointwise convolution `groupConvolution μ f₁ f₂`. -/
theorem Integrable.convolutionL_toL1_ae_eq_groupConvolution {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) :
    ⇑(Lp.convolutionL μ 1 ENNReal.one_ne_top (hf₁.toL1 f₁) (hf₂.toL1 f₂)) =ᵐ[μ]
      MeasureTheory.groupConvolution μ f₁ f₂ := by
  have hD := Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ) ENNReal.one_ne_top
  have hEq : Lp.convolutionL μ 1 ENNReal.one_ne_top (hf₁.toL1 f₁) (hf₂.toL1 f₂) =
      pointwiseConvL μ (hf₁.toL1 f₁) (hf₂.toL1 f₂) := by
    refine congrFun (Continuous.ext_on (hD.prod hD)
      (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top).continuous₂
      (pointwiseConvL μ).continuous₂ ?_) (hf₁.toL1 f₁, hf₂.toL1 f₂)
    rintro ⟨u, v⟩ ⟨⟨h, hhc, hhs, hu⟩, ⟨k, hkc, hks, hv⟩⟩
    obtain rfl : u = (hhc.integrable_of_hasCompactSupport (μ := μ) hhs).toL1 h :=
      Lp.ext (hu.trans (hhc.integrable_of_hasCompactSupport (μ := μ) hhs).coeFn_toL1.symm)
    obtain rfl : v = (hkc.integrable_of_hasCompactSupport (μ := μ) hks).toL1 k :=
      Lp.ext (hv.trans (hkc.integrable_of_hasCompactSupport (μ := μ) hks).coeFn_toL1.symm)
    refine Lp.ext ?_
    simp only [uncurry_apply_pair, pointwiseConvL_apply]
    have hh_int := hhc.integrable_of_hasCompactSupport (μ := μ) hhs
    have hk_int := hkc.integrable_of_hasCompactSupport (μ := μ) hks
    filter_upwards [Lp.convolutionL_toL1_ae_eq (μ := μ) hhc hhs hkc hks,
      ((L1.integrable_coeFn (hh_int.toL1 h)).groupConvolution
        (L1.integrable_coeFn (hk_int.toL1 k))).coeFn_toL1] with x hx₁ hx₂
    rw [hx₁, hx₂, groupConvolution_congr_ae hh_int.coeFn_toL1 hk_int.coeFn_toL1 x]
    simp [groupConvolution_apply]
  rw [hEq, pointwiseConvL_apply]
  filter_upwards [((L1.integrable_coeFn (hf₁.toL1 f₁)).groupConvolution
    (L1.integrable_coeFn (hf₂.toL1 f₂))).coeFn_toL1] with x hx
  exact hx.trans (groupConvolution_congr_ae hf₁.coeFn_toL1 hf₂.coeFn_toL1 x)

/-- Pointwise convolution of integrable functions on a locally compact Hausdorff abelian group is
commutative almost everywhere. -/
theorem Integrable.groupConvolution_comm_ae {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) :
    MeasureTheory.groupConvolution μ f₁ f₂ =ᵐ[μ] MeasureTheory.groupConvolution μ f₂ f₁ := by
  have h1 := hf₁.convolutionL_toL1_ae_eq_groupConvolution hf₂
  rw [Lp.convolutionL_comm] at h1
  exact h1.symm.trans (hf₂.convolutionL_toL1_ae_eq_groupConvolution hf₁)

/-- Pointwise convolution of integrable functions on a locally compact Hausdorff abelian group is
associative almost everywhere. -/
theorem Integrable.groupConvolution_assoc_ae {f₁ f₂ f₃ : G → ℂ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) (hf₃ : Integrable f₃ μ) :
    MeasureTheory.groupConvolution μ (MeasureTheory.groupConvolution μ f₁ f₂) f₃ =ᵐ[μ]
      MeasureTheory.groupConvolution μ f₁ (MeasureTheory.groupConvolution μ f₂ f₃) := by
  have h₁₂ : Integrable (MeasureTheory.groupConvolution μ f₁ f₂) μ := hf₁.groupConvolution hf₂
  have h₂₃ : Integrable (MeasureTheory.groupConvolution μ f₂ f₃) μ := hf₂.groupConvolution hf₃
  have hu₁₂ : Lp.convolutionL μ 1 ENNReal.one_ne_top (hf₁.toL1 f₁) (hf₂.toL1 f₂) =
      h₁₂.toL1 (MeasureTheory.groupConvolution μ f₁ f₂) :=
    Lp.ext ((hf₁.convolutionL_toL1_ae_eq_groupConvolution hf₂).trans h₁₂.coeFn_toL1.symm)
  have hu₂₃ : Lp.convolutionL μ 1 ENNReal.one_ne_top (hf₂.toL1 f₂) (hf₃.toL1 f₃) =
      h₂₃.toL1 (MeasureTheory.groupConvolution μ f₂ f₃) :=
    Lp.ext ((hf₂.convolutionL_toL1_ae_eq_groupConvolution hf₃).trans h₂₃.coeFn_toL1.symm)
  have hl := h₁₂.convolutionL_toL1_ae_eq_groupConvolution hf₃
  rw [← hu₁₂, Lp.convolutionL_assoc, hu₂₃] at hl
  exact hl.symm.trans (hf₁.convolutionL_toL1_ae_eq_groupConvolution h₂₃)

end L1PointwiseConv

/-! ### The `L¹` convolution Banach algebra -/

/-- Wrapper around `Lp ℂ 1 μ` equipping `L¹(G, μ; ℂ)` with the convolution product rather than
pointwise multiplication. -/
structure L1ConvAlgebra (G : Type*) [MeasurableSpace G] (μ : Measure G) where
  /-- Regard an `L¹` equivalence class as an element of the convolution algebra. -/
  toL1Conv ::
  /-- The underlying `L¹` equivalence class. -/
  ofL1Conv : Lp ℂ 1 μ

namespace L1ConvAlgebra

section Basic

variable {G : Type*} [MeasurableSpace G] {μ : Measure G}

@[simp]
theorem ofL1Conv_toL1Conv (u : Lp ℂ 1 μ) : (toL1Conv u : L1ConvAlgebra G μ).ofL1Conv = u := (rfl)

@[simp]
theorem toL1Conv_ofL1Conv (x : L1ConvAlgebra G μ) : toL1Conv x.ofL1Conv = x := (rfl)

/-- `ofL1Conv` is injective. -/
theorem ofL1Conv_injective : Function.Injective (ofL1Conv : L1ConvAlgebra G μ → Lp ℂ 1 μ) :=
  fun x y h ↦ by rw [← toL1Conv_ofL1Conv x, h, toL1Conv_ofL1Conv]

/-- `toL1Conv` is injective. -/
theorem toL1Conv_injective : Function.Injective (toL1Conv : Lp ℂ 1 μ → L1ConvAlgebra G μ) :=
  fun u v h ↦ by rw [← ofL1Conv_toL1Conv (G := G) (μ := μ) u, h, ofL1Conv_toL1Conv]

/-- Extensionality for `L1ConvAlgebra`. -/
@[ext]
theorem ext {x y : L1ConvAlgebra G μ} (h : x.ofL1Conv = y.ofL1Conv) : x = y :=
  ofL1Conv_injective h

variable (G μ) in
/-- Equivalence between `L1ConvAlgebra G μ` and `Lp ℂ 1 μ`. -/
@[expose] def equiv : L1ConvAlgebra G μ ≃ Lp ℂ 1 μ where
  toFun := ofL1Conv
  invFun := toL1Conv
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply (x : L1ConvAlgebra G μ) : equiv G μ x = x.ofL1Conv := (rfl)

@[simp, grind =]
theorem equiv_symm_apply (u : Lp ℂ 1 μ) : (equiv G μ).symm u = toL1Conv u := (rfl)

/-- Additive group structure transported from `Lp ℂ 1 μ`. -/
instance instAddCommGroup : AddCommGroup (L1ConvAlgebra G μ) := (equiv G μ).addCommGroup

variable (G μ) in
/-- Additive equivalence between `L1ConvAlgebra G μ` and `Lp ℂ 1 μ`. -/
@[expose] def addEquiv : L1ConvAlgebra G μ ≃+ Lp ℂ 1 μ where
  __ := equiv G μ
  map_add' _ _ := rfl

/-- Complex module structure transported from `Lp ℂ 1 μ`. -/
instance instModule : Module ℂ (L1ConvAlgebra G μ) := (addEquiv G μ).module ℂ

@[simp, grind =] theorem ofL1Conv_zero : (0 : L1ConvAlgebra G μ).ofL1Conv = 0 := (rfl)

@[simp, grind =] theorem ofL1Conv_add (x y : L1ConvAlgebra G μ) :
    (x + y).ofL1Conv = x.ofL1Conv + y.ofL1Conv := (rfl)

@[simp, grind =] theorem ofL1Conv_neg (x : L1ConvAlgebra G μ) : (-x).ofL1Conv = -x.ofL1Conv := (rfl)

@[simp, grind =] theorem ofL1Conv_sub (x y : L1ConvAlgebra G μ) :
    (x - y).ofL1Conv = x.ofL1Conv - y.ofL1Conv := (rfl)

@[simp, grind =] theorem ofL1Conv_smul (c : ℂ) (x : L1ConvAlgebra G μ) :
    (c • x).ofL1Conv = c • x.ofL1Conv := (rfl)

/-- Normed additive group structure induced from `Lp ℂ 1 μ`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (L1ConvAlgebra G μ) :=
  NormedAddCommGroup.induced _ _ (addEquiv G μ).toAddMonoidHom ofL1Conv_injective

/-- Complex normed space structure induced from `Lp ℂ 1 μ`. -/
instance instNormedSpace : NormedSpace ℂ (L1ConvAlgebra G μ) where
  __ : Module ℂ (L1ConvAlgebra G μ) := inferInstance
  norm_smul_le c x := norm_smul_le c x.ofL1Conv

@[simp, grind =]
theorem norm_eq_ofL1Conv (x : L1ConvAlgebra G μ) : ‖x‖ = ‖x.ofL1Conv‖ := (rfl)

variable (G μ) in
/-- Isometric complex linear equivalence between `L1ConvAlgebra G μ` and `Lp ℂ 1 μ`. -/
@[expose] def linearIsometryEquiv : L1ConvAlgebra G μ ≃ₗᵢ[ℂ] Lp ℂ 1 μ where
  __ := equiv G μ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =]
theorem linearIsometryEquiv_apply (x : L1ConvAlgebra G μ) :
    linearIsometryEquiv G μ x = x.ofL1Conv := (rfl)

@[simp, grind =]
theorem linearIsometryEquiv_symm_apply (u : Lp ℂ 1 μ) :
    (linearIsometryEquiv G μ).symm u = toL1Conv u := (rfl)

/-- `L1ConvAlgebra G μ` is complete, as it is isometrically isomorphic to `Lp ℂ 1 μ`. -/
instance instCompleteSpace : CompleteSpace (L1ConvAlgebra G μ) :=
  (completeSpace_iff_isComplete_range
    (linearIsometryEquiv G μ).isometry.isUniformInducing).mpr <| by
    rw [(linearIsometryEquiv G μ).surjective.range_eq]
    exact isComplete_univ

end Basic

section Mul

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

/-- Convolution multiplication on `L1ConvAlgebra G μ`, given by `Lp.convolutionL`. -/
instance instMul : Mul (L1ConvAlgebra G μ) where
  mul x y := toL1Conv (Lp.convolutionL μ 1 ENNReal.one_ne_top x.ofL1Conv y.ofL1Conv)

@[simp, grind =]
theorem ofL1Conv_mul (x y : L1ConvAlgebra G μ) :
    (x * y).ofL1Conv = Lp.convolutionL μ 1 ENNReal.one_ne_top x.ofL1Conv y.ofL1Conv := (rfl)

/-- Left scalar multiplication associates with convolution in `L1ConvAlgebra G μ`. -/
instance instIsScalarTower : IsScalarTower ℂ (L1ConvAlgebra G μ) (L1ConvAlgebra G μ) where
  smul_assoc c x y := ext (by simp [map_smul])

/-- Right scalar multiplication commutes with convolution in `L1ConvAlgebra G μ`. -/
instance instSMulCommClass : SMulCommClass ℂ (L1ConvAlgebra G μ) (L1ConvAlgebra G μ) where
  smul_comm c x y := ext (by simp [map_smul])

/-- Convolution makes `L1ConvAlgebra G μ` a commutative non-unital ring. -/
instance instNonUnitalCommRing : NonUnitalCommRing (L1ConvAlgebra G μ) where
  __ : AddCommGroup (L1ConvAlgebra G μ) := inferInstance
  left_distrib x y z := ext (by simp [map_add])
  right_distrib x y z := ext (by simp [map_add])
  zero_mul x := ext (by simp)
  mul_zero x := ext (by simp)
  mul_assoc x y z := ext (Lp.convolutionL_assoc x.ofL1Conv y.ofL1Conv z.ofL1Conv)
  mul_comm x y := ext (Lp.convolutionL_comm x.ofL1Conv y.ofL1Conv)

/-- Convolution makes `L1ConvAlgebra G μ` a commutative non-unital normed ring. -/
instance instNonUnitalNormedCommRing : NonUnitalNormedCommRing (L1ConvAlgebra G μ) where
  __ : NormedAddCommGroup (L1ConvAlgebra G μ) := inferInstance
  __ : NonUnitalCommRing (L1ConvAlgebra G μ) := inferInstance
  norm_mul_le x y := Lp.norm_convolutionL_apply_le x.ofL1Conv y.ofL1Conv

end Mul

end L1ConvAlgebra

/-! ### `L² * L² ⊆ C₀(G)` and positive-definite autocorrelations -/

section L2Inner

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

private theorem ae_eq_inner_leftTranslation {f₁ f₂ : G → ℂ}
    (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) (x : G) :
    (fun g ↦ ⟪Lp.leftTranslation μ 2 ℂ x
        (hf₂.groupInvolution.toLp (groupInvolution f₂)) g, hf₁.toLp f₁ g⟫_ℂ) =ᵐ[μ]
      fun g ↦ f₁ g * f₂ (g⁻¹ * x) := by
  have h2 := (Lp.coeFn_leftTranslation (𝕜 := ℂ) x
    (hf₂.groupInvolution.toLp (groupInvolution f₂))).trans
    ((measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving.ae_eq_comp
      hf₂.groupInvolution.coeFn_toLp)
  filter_upwards [hf₁.coeFn_toLp, h2] with g hg₁ hg₂
  simp only [Function.comp_apply, groupInvolution_apply, mul_inv_rev, inv_inv] at hg₂
  rw [hg₁, hg₂, RCLike.inner_apply', RCLike.star_def, starRingEnd_self_apply, mul_comm]

private theorem groupConvolution_eq_inner_leftTranslation {f₁ f₂ : G → ℂ}
    (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) (x : G) :
    groupConvolution μ f₁ f₂ x =
      ⟪Lp.leftTranslation μ 2 ℂ x (hf₂.groupInvolution.toLp (groupInvolution f₂)),
        hf₁.toLp f₁⟫_ℂ := by
  rw [L2.inner_def, groupConvolution_apply]
  exact (integral_congr_ae (ae_eq_inner_leftTranslation hf₁ hf₂ x)).symm

/-- For `f₁, f₂ ∈ L²(G, μ)` and every `x : G`, the convolution integrand `g ↦ f₁ g * f₂ (g⁻¹ * x)`
is integrable. -/
theorem MemLp.integrable_mul_inv_mul {f₁ f₂ : G → ℂ}
    (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) (x : G) :
    Integrable (fun g ↦ f₁ g * f₂ (g⁻¹ * x)) μ :=
  (L2.integrable_inner (𝕜 := ℂ)
    (Lp.leftTranslation μ 2 ℂ x
      (hf₂.groupInvolution.toLp (MeasureTheory.groupInvolution f₂)))
    (hf₁.toLp f₁)).congr (ae_eq_inner_leftTranslation hf₁ hf₂ x)

/-- Pointwise Cauchy–Schwarz bound for `L² * L²` convolution:
`‖(f₁ ∗ f₂)(x)‖ ≤ ‖f₁‖₂ * ‖f₂‖₂`. -/
theorem MemLp.norm_groupConvolution_le {f₁ f₂ : G → ℂ}
    (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) (x : G) :
    ‖groupConvolution μ f₁ f₂ x‖ ≤ ‖hf₁.toLp f₁‖ * ‖hf₂.toLp f₂‖ := by
  rw [groupConvolution_eq_inner_leftTranslation hf₁ hf₂ x]
  have hnorm : ‖hf₂.groupInvolution.toLp (MeasureTheory.groupInvolution f₂)‖ = ‖hf₂.toLp f₂‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_groupInvolution]
  calc _ ≤ ‖Lp.leftTranslation μ 2 ℂ x
            (hf₂.groupInvolution.toLp (MeasureTheory.groupInvolution f₂))‖ * ‖hf₁.toLp f₁‖ :=
              norm_inner_le_norm _ _
    _ = ‖hf₁.toLp f₁‖ * ‖hf₂.toLp f₂‖ := by rw [LinearIsometryEquiv.norm_map, hnorm, mul_comm]

/-- The convolution of two `L²` functions on a locally compact abelian group is continuous. -/
theorem MemLp.continuous_groupConvolution {f₁ f₂ : G → ℂ}
    (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) :
    Continuous (groupConvolution μ f₁ f₂) := by
  have hfun : groupConvolution μ f₁ f₂ = fun x ↦
      ⟪Lp.leftTranslation μ 2 ℂ x (hf₂.groupInvolution.toLp (MeasureTheory.groupInvolution f₂)),
        hf₁.toLp f₁⟫_ℂ := funext (groupConvolution_eq_inner_leftTranslation hf₁ hf₂)
  rw [hfun]
  exact (Lp.continuous_leftTranslation_apply (𝕜 := ℂ) (p := 2) ENNReal.ofNat_ne_top _).inner
    continuous_const

/-- For `f ∈ L²(G, μ)`, the autocorrelation `f ∗ f̃` at `x` equals the `L²` inner product
`⟪L_x f, f⟫_ℂ`. -/
theorem MemLp.groupConvolution_groupInvolution_eq_inner {f : G → ℂ} (hf : MemLp f 2 μ) (x : G) :
    groupConvolution μ f (MeasureTheory.groupInvolution f) x =
      ⟪Lp.leftTranslation μ 2 ℂ x (hf.toLp f), hf.toLp f⟫_ℂ := by
  have h := groupConvolution_eq_inner_leftTranslation hf hf.groupInvolution x
  have heq : hf.groupInvolution.groupInvolution.toLp
      (MeasureTheory.groupInvolution (MeasureTheory.groupInvolution f)) = hf.toLp f :=
    Lp.ext (hf.groupInvolution.groupInvolution.coeFn_toLp.trans
      ((EventuallyEq.of_eq (groupInvolution_involutive f)).trans hf.coeFn_toLp.symm))
  rwa [heq] at h

/-- At the identity, `(f ∗ f̃)(1) = ‖f‖₂²` for every `f ∈ L²(G, μ)`. -/
theorem MemLp.groupConvolution_groupInvolution_one {f : G → ℂ} (hf : MemLp f 2 μ) :
    groupConvolution μ f (MeasureTheory.groupInvolution f) 1 = ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) := by
  rw [hf.groupConvolution_groupInvolution_eq_inner 1, map_one, LinearIsometryEquiv.coe_one, id_eq,
    inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow _ 2).symm

/-- For `f ∈ L²(G, μ)`, `‖hf.toLp f‖²` equals `∫ g, ‖f g‖² ∂μ` (in `ℂ`). -/
theorem MemLp.ofReal_norm_toLp_sq_eq_integral {f : G → ℂ} (hf : MemLp f 2 μ) :
    ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) = ∫ g, ((‖f g‖ ^ 2 : ℝ) : ℂ) ∂μ := by
  rw [← hf.groupConvolution_groupInvolution_one, groupConvolution_groupInvolution_one_eq_integral]

/-- For every `f ∈ L²(G, μ)`, the autocorrelation `f ∗ f̃` is positive definite on `Additive G`. -/
theorem MemLp.isPositiveDefiniteSub_groupConvolution_groupInvolution {f : G → ℂ}
    (hf : MemLp f 2 μ) :
    TauCeti.IsPositiveDefiniteSub
      (fun x : Additive G ↦ groupConvolution μ f (MeasureTheory.groupInvolution f) x.toMul) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  set u : Lp ℂ 2 μ := hf.toLp f
  set w : Lp ℂ 2 μ := ∑ i : Fin n, c i • Lp.leftTranslation μ 2 ℂ (v i).toMul⁻¹ u
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
      c i * conj (c j) * groupConvolution μ f (MeasureTheory.groupInvolution f) (v i - v j).toMul =
      ⟪w, w⟫_ℂ := by
    calc _ = ∑ i : Fin n, ∑ j : Fin n,
              c i * conj (c j) * ⟪Lp.leftTranslation μ 2 ℂ (v j).toMul⁻¹ u,
                Lp.leftTranslation μ 2 ℂ (v i).toMul⁻¹ u⟫_ℂ := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              congr 1
              rw [hf.groupConvolution_groupInvolution_eq_inner,
                ← (Lp.leftTranslation μ 2 ℂ (v i).toMul⁻¹).inner_map_map]
              congr 1
              have hmul := congrArg (fun T : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ ↦ T u)
                ((Lp.leftTranslation μ 2 ℂ).map_mul (v i).toMul⁻¹ (v i - v j).toMul)
              simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at hmul
              rw [← hmul]
              congr 2
              simp [toMul_sub, div_eq_mul_inv]
      _ = ⟪w, w⟫_ℂ := by
            simp only [w, inner_sum, sum_inner, inner_smul_left, inner_smul_right, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  exact Complex.zero_le_real.2 (sq_nonneg ‖w‖)

end L2Inner

section L2C0

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

/-- The convolution of two `L²` functions on a locally compact abelian group vanishes at
infinity. -/
theorem MemLp.tendsto_cocompact_groupConvolution {f₁ f₂ : G → ℂ}
    (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) :
    Tendsto (groupConvolution μ f₁ f₂) (cocompact G) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M₂ : ℝ := ‖hf₂.toLp f₂‖ + 1
  have hM₂ : 0 < M₂ := by positivity
  obtain ⟨g₁, hg₁s, hg₁_dist, -, hg₁m⟩ :=
    hf₁.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.2 (div_pos hε (by positivity : (0 : ℝ) < 3 * M₂))).ne'
  set M₁ : ℝ := ‖hg₁m.toLp g₁‖ + 1
  have hM₁ : 0 < M₁ := by positivity
  obtain ⟨g₂, hg₂s, hg₂_dist, -, hg₂m⟩ :=
    hf₂.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.2 (div_pos hε (by positivity : (0 : ℝ) < 3 * M₁))).ne'
  have hnorm₁ : ‖(hf₁.sub hg₁m).toLp (f₁ - g₁)‖ ≤ ε / (3 * M₂) := by
    rw [Lp.norm_toLp]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hg₁_dist
  have hnorm₂ : ‖(hf₂.sub hg₂m).toLp (f₂ - g₂)‖ ≤ ε / (3 * M₁) := by
    rw [Lp.norm_toLp]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hg₂_dist
  refine Filter.mem_of_superset
    (mem_cocompact.2 ⟨tsupport (groupConvolution μ g₁ g₂),
      hasCompactSupport_groupConvolution hg₁s hg₂s, Subset.rfl⟩)
    fun x hx ↦ ?_
  have hg0 : groupConvolution μ g₁ g₂ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hsplit : groupConvolution μ f₁ f₂ x =
      groupConvolution μ (f₁ - g₁) f₂ x + groupConvolution μ g₁ (f₂ - g₂) x := by
    have hs₁ : groupConvolution μ (f₁ - g₁) f₂ x =
        groupConvolution μ f₁ f₂ x - groupConvolution μ g₁ f₂ x := by
      simp only [groupConvolution_apply, Pi.sub_apply, sub_mul]
      exact integral_sub (hf₁.integrable_mul_inv_mul hf₂ x) (hg₁m.integrable_mul_inv_mul hf₂ x)
    have hs₂ : groupConvolution μ g₁ (f₂ - g₂) x =
        groupConvolution μ g₁ f₂ x - groupConvolution μ g₁ g₂ x := by
      simp only [groupConvolution_apply, Pi.sub_apply, mul_sub]
      exact integral_sub (hg₁m.integrable_mul_inv_mul hf₂ x) (hg₁m.integrable_mul_inv_mul hg₂m x)
    rw [hs₁, hs₂, hg0, sub_zero, sub_add_cancel]
  dsimp only [mem_ofPred_eq]
  rw [dist_zero_right, hsplit]
  calc _ ≤ ‖(hf₁.sub hg₁m).toLp (f₁ - g₁)‖ * ‖hf₂.toLp f₂‖ +
          ‖hg₁m.toLp g₁‖ * ‖(hf₂.sub hg₂m).toLp (f₂ - g₂)‖ :=
            (norm_add_le _ _).trans (add_le_add ((hf₁.sub hg₁m).norm_groupConvolution_le hf₂ x)
              (hg₁m.norm_groupConvolution_le (hf₂.sub hg₂m) x))
    _ ≤ (ε / (3 * M₂)) * M₂ + M₁ * (ε / (3 * M₁)) := by gcongr <;> linarith
    _ = 2 * ε / 3 := by field_simp; ring
    _ < ε := by linarith

/-- The convolution of two `L²` functions bundled as an element of `C₀(G, ℂ)`. -/
def MemLp.groupConvolutionC0 {f₁ f₂ : G → ℂ} (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) :
    C₀(G, ℂ) where
  toFun := groupConvolution μ f₁ f₂
  continuous_toFun := hf₁.continuous_groupConvolution hf₂
  zero_at_infty' := hf₁.tendsto_cocompact_groupConvolution hf₂

@[simp, grind =]
theorem MemLp.groupConvolutionC0_apply {f₁ f₂ : G → ℂ} (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ)
    (x : G) : hf₁.groupConvolutionC0 hf₂ x = groupConvolution μ f₁ f₂ x := (rfl)

/-- Uniform-norm bound for `MemLp.groupConvolutionC0`: `‖f₁ ∗ f₂‖_u ≤ ‖f₁‖₂ * ‖f₂‖₂`. -/
theorem MemLp.norm_groupConvolutionC0_le {f₁ f₂ : G → ℂ} (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) :
    ‖hf₁.groupConvolutionC0 hf₂‖ ≤ ‖hf₁.toLp f₁‖ * ‖hf₂.toLp f₂‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦
    hf₁.norm_groupConvolution_le hf₂ x

variable (μ) in
/-- Convolution of two `L²` equivalence classes bundled as an element of `C₀(G, ℂ)`. -/
def Lp.groupConvolutionC0 (u₁ u₂ : Lp ℂ 2 μ) : C₀(G, ℂ) :=
  (Lp.memLp u₁).groupConvolutionC0 (Lp.memLp u₂)

@[simp, grind =]
theorem Lp.groupConvolutionC0_apply (u₁ u₂ : Lp ℂ 2 μ) (x : G) :
    Lp.groupConvolutionC0 μ u₁ u₂ x = groupConvolution μ u₁ u₂ x := (rfl)

/-- Uniform-norm bound for `Lp.groupConvolutionC0`: `‖u₁ ∗ u₂‖_u ≤ ‖u₁‖₂ * ‖u₂‖₂`. -/
theorem Lp.norm_groupConvolutionC0_le (u₁ u₂ : Lp ℂ 2 μ) :
    ‖Lp.groupConvolutionC0 μ u₁ u₂‖ ≤ ‖u₁‖ * ‖u₂‖ := by
  simpa only [Lp.groupConvolutionC0, Lp.toLp_coeFn] using
    (Lp.memLp u₁).norm_groupConvolutionC0_le (Lp.memLp u₂)

end L2C0

section UniformDensity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]

/-- **Uniform density of `C_c ∗ C_c` in `C₀(G, ℂ)`**: every continuous function vanishing at
infinity on a locally compact topological group with a measure finite on compact sets and positive
on nonempty open sets is uniformly approximable by convolutions `k ∗ f` of compactly supported
continuous functions. -/
theorem exists_groupConvolution_hasCompactSupport_norm_sub_lt (F : C₀(G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k f : G → ℂ, Continuous k ∧ HasCompactSupport k ∧ Continuous f ∧ HasCompactSupport f ∧
      ∀ x : G, ‖groupConvolution μ k f x - F x‖ < ε := by
  have hF0 : ∀ᶠ x in cocompact G, ‖F x‖ < ε / 2 := by
    simpa only [dist_zero_right] using
      (Metric.tendsto_nhds.1 (zero_at_infty F)) (ε / 2) (half_pos hε)
  obtain ⟨K, hK, hKF⟩ := mem_cocompact.1 hF0
  obtain ⟨χ, hχ1, hχs, -, hχ01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  let f : G → ℂ := fun x ↦ (χ x : ℂ) * F x
  have hfc : Continuous f := (Complex.continuous_ofReal.comp χ.continuous).mul F.continuous
  have hχs' : HasCompactSupport χ := hχs
  have hfs : HasCompactSupport f := (hχs'.comp_left Complex.ofReal_zero).mul_right
  have hfF : ∀ x : G, ‖f x - F x‖ < ε / 2 := fun x ↦ by
    by_cases hx : x ∈ K
    · simp [f, hχ1 hx, half_pos hε]
    · have hsub : f x - F x = ((χ x - 1 : ℝ) : ℂ) * F x := by simp [f, sub_mul]
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |χ x - 1| ≤ 1 :=
        abs_sub_le_iff.2 ⟨by linarith [(hχ01 x).2], by linarith [(hχ01 x).1]⟩
      exact (mul_le_of_le_one_left (norm_nonneg _) habs).trans_lt (hKF hx)
  obtain ⟨W, hWc, hW1⟩ := exists_compact_mem_nhds (1 : G)
  set K₁ : Set G := W * tsupport f
  let Φ : G × G → ℝ := fun p ↦ ‖f (p.1⁻¹ * p.2) - f p.2‖
  have hopen : IsOpen {p : G × G | Φ p < ε / 3} :=
    isOpen_lt (((hfc.comp (continuous_fst.inv.mul continuous_snd)).sub
      (hfc.comp continuous_snd)).norm) continuous_const
  obtain ⟨U₁, U₂, hU₁o, -, h1U₁, hK₁U₂, hU₁₂⟩ :=
    generalized_tube_lemma (s := ({1} : Set G)) isCompact_singleton (hWc.mul hfs) hopen
      fun p hp ↦ by
        have h1 : p.1 = 1 := mem_singleton_iff.1 hp.1
        change Φ p < ε / 3
        simp [Φ, h1, div_pos hε three_pos]
  set U : Set G := U₁ ∩ W
  have hU_bound : ∀ y ∈ U, ∀ x : G, ‖f (y⁻¹ * x) - f x‖ ≤ ε / 3 := fun y hy x ↦ by
    by_cases hx : x ∈ K₁
    · exact (show Φ (y, x) < ε / 3 from hU₁₂ ⟨hy.1, hK₁U₂ hx⟩).le
    · have hx0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx ⟨1, mem_of_mem_nhds hW1, x, hmem, one_mul x⟩
      have hyx0 : f (y⁻¹ * x) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx ⟨y, hy.2, y⁻¹ * x, hmem, mul_inv_cancel_left y x⟩
      simp [hx0, hyx0, div_nonneg hε.le three_pos.le]
  obtain ⟨φ, hφ0, hφU, hφ1⟩ := TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ
    (inter_mem (hU₁o.mem_nhds (h1U₁ (mem_singleton 1))) hW1)
  let k : G → ℂ := fun y ↦ (φ y : ℂ)
  have hkc : Continuous k := Complex.continuous_ofReal.comp φ.continuous
  have hks : HasCompactSupport k := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨k, f, hkc, hks, hfc, hfs, fun x ↦ ?_⟩
  have hkf : ‖groupConvolution μ k f x - f x‖ ≤ ε / 3 := by
    have hdiff : groupConvolution μ k f x - f x = ∫ y, k y * (f (y⁻¹ * x) - f x) ∂μ := by
      have hint_k : ∫ y, k y ∂μ = 1 := by
        change ∫ y, (RCLike.ofReal (φ y) : ℂ) ∂μ = 1
        rw [integral_ofReal, hφ1, RCLike.ofReal_one]
      rw [groupConvolution_apply]
      have hkf_int : Integrable (fun y ↦ k y * f (y⁻¹ * x)) μ :=
        (hkc.mul (hfc.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
          hks.mul_right
      calc (∫ y, k y * f (y⁻¹ * x) ∂μ) - f x
          = (∫ y, k y * f (y⁻¹ * x) ∂μ) - ∫ y, k y * f x ∂μ := by
              rw [integral_mul_const, hint_k, one_mul]
        _ = ∫ y, (k y * f (y⁻¹ * x) - k y * f x) ∂μ :=
              (integral_sub hkf_int
                ((hkc.integrable_of_hasCompactSupport hks).mul_const (f x))).symm
        _ = ∫ y, k y * (f (y⁻¹ * x) - f x) ∂μ := by congr 1 with y; ring
    rw [hdiff]
    calc ‖∫ y, k y * (f (y⁻¹ * x) - f x) ∂μ‖
        ≤ ∫ y, φ y * (ε / 3) ∂μ := by
            refine norm_integral_le_of_norm_le
              ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).mul_const _)
              (.of_forall fun y ↦ ?_)
            have hφy : 0 ≤ φ y := hφ0 y
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hφy]
            by_cases hy : y ∈ U
            · exact mul_le_mul_of_nonneg_left (hU_bound y hy x) hφy
            · have hy0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (hφU hmem)
              simp [hy0]
      _ = (∫ y, φ y ∂μ) * (ε / 3) := integral_mul_const _ _
      _ = ε / 3 := by rw [hφ1, one_mul]
  calc ‖groupConvolution μ k f x - F x‖
      ≤ ‖groupConvolution μ k f x - f x‖ + ‖f x - F x‖ := by
          simpa only [sub_add_sub_cancel] using
            norm_add_le (groupConvolution μ k f x - f x) (f x - F x)
    _ < ε / 3 + ε / 2 := add_lt_add_of_le_of_lt hkf (hfF x)
    _ < ε := by linarith

end UniformDensity

end MeasureTheory
