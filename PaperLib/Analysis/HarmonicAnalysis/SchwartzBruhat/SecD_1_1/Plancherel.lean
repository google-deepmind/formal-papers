module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.Convolution
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.DualMap
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.FourierTransform
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.PlancherelMeasure
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.LeftTranslation

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.CompactlySupported
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Plancherel Theorem, $L^1$ Fourier Injectivity, and Fourier Inversion on LCA Groups

This file establishes the full Plancherel unitary isomorphism, $L^1$ Fourier injectivity, full
Fourier inversion, and pointwise $L^1$ convolution theorem for an arbitrary Hausdorff locally
compact abelian group $G$ equipped with a regular Haar measure $\mu$ (with no second-countability
or $\sigma$-finiteness hypotheses):

1. **Pointwise $L^1$ convolution theorem**: `Integrable.fourierTransform_groupConvolution` and
   `Integrable.fourierTransformC0_groupConvolution` lift `Lp.fourierTransformCLM_convolutionL` to
   pointwise group convolution of arbitrary integrable functions.
2. **Plancherel isometry and $L^1 \cap L^2$ agreement**: extends the $L^2$-isometric Fourier
   transform from the dense space $C_c(G, \mathbb{C})$ to a linear isometry
   `MeasureTheory.plancherelIsometry μ : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (plancherelMeasure μ)` and proves
   that it agrees almost everywhere with `fourierTransform μ f` on all of $L^1(\mu) \cap L^2(\mu)$.
3. **Surjectivity, unitary equivalence, and intertwining laws**: proves surjectivity of
   `plancherelIsometry μ` via orthogonal complements, $C_0$ density of $\mathcal{F}_G(C_c(G))$,
   and local vanishing against $C_c(\widehat{G})$, bundling the unitary isomorphism
   `MeasureTheory.Lp.plancherelEquiv μ : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (plancherelMeasure μ)`, its
   uniqueness, translation–modulation intertwining (`Lp.mulChar`), and the $L^2$-product Fourier
   formula.
4. **$L^1$ Fourier injectivity**: proves `MeasureTheory.Lp.fourierTransformCLM_injective`,
   `Integrable.ae_eq_zero_of_fourierTransform_eq_zero`, and
   `Integrable.ae_eq_of_fourierTransform_eq` via convolution with compactly supported approximate
   identities and the $L^1 \cap L^2$ Plancherel identity.
5. **Full Fourier inversion theorem**: proves `Integrable.fourierInversion_ae`,
   `Integrable.fourierInversion_inv_ae`, `Integrable.fourierInversion_of_continuous`, and
   `Integrable.fourierInversion_inv_of_continuous` for every $f \in L^1(G, \mu)$ with
   $\hat{f} \in L^1(\widehat{G}, \hat{\mu})$.

## Main declarations

* `MeasureTheory.Integrable.fourierTransform_groupConvolution`,
  `MeasureTheory.Integrable.fourierTransformC0_groupConvolution`: pointwise $L^1$ convolution
  theorem.
* `MeasureTheory.eLpNorm_fourierTransform_two_of_hasCompactSupport`,
  `MeasureTheory.norm_toLp_fourierTransform_of_hasCompactSupport`,
  `MeasureTheory.plancherelIsometry`, `MeasureTheory.plancherelIsometry_toLp_of_hasCompactSupport`,
  `MeasureTheory.Integrable.coeFn_plancherelIsometry_toLp`,
  `MeasureTheory.Integrable.memLp_fourierTransform_two`,
  `MeasureTheory.Integrable.eLpNorm_fourierTransform_two`,
  `MeasureTheory.Integrable.norm_fourierTransform_two`,
  `MeasureTheory.Integrable.integral_norm_sq_fourierTransform`: Plancherel isometry and
  $L^1 \cap L^2$ agreement.
* `MeasureTheory.plancherelIsometry_surjective`, `MeasureTheory.Lp.plancherelEquiv`,
  `MeasureTheory.Lp.plancherelEquiv_eq_plancherelIsometry`,
  `MeasureTheory.Integrable.coeFn_plancherelEquiv_toLp`,
  `MeasureTheory.Integrable.plancherelEquiv_toLp_eq`, `MeasureTheory.Lp.plancherelEquiv_inner`,
  `MeasureTheory.Lp.eq_plancherelEquiv_of_continuousLinearMap`,
  `MeasureTheory.Lp.existsUnique_plancherelCLM`, `MeasureTheory.Lp.existsUnique_plancherelEquiv`:
  unitary Plancherel isomorphism and uniqueness.
* `MeasureTheory.Lp.mulChar`, `MeasureTheory.Lp.coeFn_mulChar`,
  `MeasureTheory.Lp.plancherelEquiv_leftTranslation_eq_mulChar`,
  `MeasureTheory.Lp.plancherelEquiv_leftTranslation`,
  `MeasureTheory.Lp.plancherelEquiv_mulChar`,
  `MeasureTheory.Lp.fourierTransform_mul_star_eq_inner`,
  `MeasureTheory.Lp.fourierTransform_mul_star_eq_groupConvolution`: modulation operator,
  intertwining, and $L^2$-product Fourier formulas.
* `MeasureTheory.Lp.fourierTransformCLM_injective`,
  `MeasureTheory.Integrable.ae_eq_zero_of_fourierTransform_eq_zero`,
  `MeasureTheory.Integrable.ae_eq_of_fourierTransform_eq`: $L^1$ Fourier injectivity.
* `MeasureTheory.Integrable.continuous_fourierTransform_eval`,
  `MeasureTheory.Integrable.continuous_fourierTransform_eval_inv`,
  `MeasureTheory.Integrable.fourierInversion_ae`,
  `MeasureTheory.Integrable.fourierInversion_inv_ae`,
  `MeasureTheory.Integrable.fourierInversion_of_continuous`,
  `MeasureTheory.Integrable.fourierInversion_inv_of_continuous`: Fourier inversion theorem.

## Source correspondence

Plancherel theorem, $L^1$ Fourier injectivity, Fourier inversion, and pointwise $L^1$ convolution
theorem on Hausdorff locally compact abelian groups.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace Pointwise ZeroAtInfty

namespace MeasureTheory

/-! ### Section 1: Pointwise $L^1$ convolution theorem -/

section PointwiseConvolution

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Pointwise $L^1$ convolution theorem**: for arbitrary integrable functions `f₁, f₂ : G → ℂ`
on a Hausdorff LCA group with regular Haar measure `μ`, the Fourier transform of their pointwise
group convolution equals the pointwise product of their Fourier transforms. -/
theorem Integrable.fourierTransform_groupConvolution {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f₁ f₂ : G → ℂ} (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) (χ : PontryaginDual G) :
    fourierTransform μ (MeasureTheory.groupConvolution μ f₁ f₂) χ =
      fourierTransform μ f₁ χ * fourierTransform μ f₂ χ := by
  have h := DFunLike.congr_fun
    (Lp.fourierTransformCLM_convolutionL μ (hf₁.toL1 f₁) (hf₂.toL1 f₂)) χ
  change Lp.fourierTransformCLM μ
    (Lp.convolutionL μ 1 ENNReal.one_ne_top (hf₁.toL1 f₁) (hf₂.toL1 f₂)) χ =
    Lp.fourierTransformCLM μ (hf₁.toL1 f₁) χ * Lp.fourierTransformCLM μ (hf₂.toL1 f₂) χ at h
  rw [Lp.fourierTransformCLM_apply,
    fourierTransform_congr_ae (hf₁.convolutionL_toL1_ae_eq_groupConvolution hf₂) χ,
    Lp.fourierTransformCLM_toL1, Lp.fourierTransformCLM_toL1,
    Integrable.fourierTransformC0_apply, Integrable.fourierTransformC0_apply] at h
  exact h

/-- **$C_0$-bundled $L^1$ convolution theorem**: the $C_0$ Fourier transform of
`groupConvolution μ f₁ f₂` equals the product of the $C_0$ Fourier transforms of `f₁` and `f₂`. -/
theorem Integrable.fourierTransformC0_groupConvolution {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f₁ f₂ : G → ℂ} (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) :
    (hf₁.groupConvolution hf₂).fourierTransformC0 =
      hf₁.fourierTransformC0 * hf₂.fourierTransformC0 := by
  ext χ
  exact hf₁.fourierTransform_groupConvolution hf₂ χ

end PointwiseConvolution

/-! ### Section 2: Plancherel linear isometry and $L^1 \cap L^2$ agreement -/

section Helpers

private lemma eLpNorm_two_eq_ofReal_integral_norm_sq_rpow {X : Type*} [MeasurableSpace X]
    {m : Measure X} {g : X → ℂ} (hg : MemLp g 2 m) :
    eLpNorm g 2 m = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂m) ^ (1 / 2 : ℝ) := by
  have hsq : Integrable (fun x ↦ ‖g x‖ ^ 2) m :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hg.aestronglyMeasurable, ENNReal.toReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal hsq (.of_forall fun _ ↦ sq_nonneg _)]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.rpow_two, ← Real.eNorm_eq_ofReal (sq_nonneg _), eNorm_pow, eNorm_norm]

private lemma integral_norm_sq_eq_eLpNorm_toReal_sq {X : Type*} [MeasurableSpace X]
    {m : Measure X} {g : X → ℂ} (hg : MemLp g 2 m) :
    ∫ x, ‖g x‖ ^ 2 ∂m = (eLpNorm g 2 m).toReal ^ 2 := by
  rw [eLpNorm_two_eq_ofReal_integral_norm_sq_rpow hg, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

private lemma eq_zero_of_norm_le_mul_pos {z : ℂ} {I : ℝ} (hI : 0 ≤ I)
    (h : ∀ ε > 0, ‖z‖ ≤ ε * I) : z = 0 := by
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (norm_nonneg z))
  have hpos : 0 < I + 1 := by linarith
  have h1 := h (δ / (I + 1)) (div_pos hδ hpos)
  have h2 : δ / (I + 1) * I ≤ δ := by rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; nlinarith
  linarith

private lemma exists_bound_of_hasCompactSupport {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hfs.exists_bound_of_continuousOn hfc.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left C 0)
  · simp [image_eq_zero_of_notMem_tsupport hx]

end Helpers

section CompactSupportToL2

variable {G : Type*} [TopologicalSpace G] [R1Space G] [WeaklyLocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

private def compactSupportToL2 (μ : Measure G) [IsFiniteMeasureOnCompacts μ] :
    C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := ((map_continuous f).memLp_of_hasCompactSupport f.hasCompactSupport).toLp f
  map_add' f₁ f₂ := Lp.ext <| by
    filter_upwards [((map_continuous (f₁ + f₂)).memLp_of_hasCompactSupport
        (f₁ + f₂).hasCompactSupport).coeFn_toLp,
      Lp.coeFn_add (((map_continuous f₁).memLp_of_hasCompactSupport f₁.hasCompactSupport).toLp f₁)
        (((map_continuous f₂).memLp_of_hasCompactSupport f₂.hasCompactSupport).toLp f₂),
      ((map_continuous f₁).memLp_of_hasCompactSupport f₁.hasCompactSupport).coeFn_toLp,
      ((map_continuous f₂).memLp_of_hasCompactSupport f₂.hasCompactSupport).coeFn_toLp]
      with g h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
  map_smul' c f := Lp.ext <| by
    filter_upwards [((map_continuous (c • f)).memLp_of_hasCompactSupport
        (c • f).hasCompactSupport).coeFn_toLp,
      Lp.coeFn_smul c (((map_continuous f).memLp_of_hasCompactSupport f.hasCompactSupport).toLp f),
      ((map_continuous f).memLp_of_hasCompactSupport f.hasCompactSupport).coeFn_toLp]
      with g hcf hsm hf
    rw [hcf, RingHom.id_apply, hsm, Pi.smul_apply, hf]; rfl

private theorem denseRange_compactSupportToL2 (μ : Measure G) [μ.Regular] :
    DenseRange (compactSupportToL2 μ) := by
  refine (Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ) (p := 2)
    ENNReal.ofNat_ne_top).mono ?_
  rintro u ⟨f, hfc, hfs, hu⟩
  exact ⟨⟨⟨f, hfc⟩, hfs⟩, Lp.ext ((hfc.memLp_of_hasCompactSupport hfs).coeFn_toLp.trans hu.symm)⟩

end CompactSupportToL2

section PlancherelIsometry

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- **Plancherel `eLpNorm` identity on `C_c(G, ℂ)`**: the `L²` seminorm of `fourierTransform μ f`
with respect to `plancherelMeasure μ` equals the `L²` seminorm of `f` with respect to `μ`. -/
theorem eLpNorm_fourierTransform_two_of_hasCompactSupport
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    eLpNorm (fourierTransform μ f) 2 (plancherelMeasure μ) = eLpNorm f 2 μ := by
  rw [eLpNorm_two_eq_ofReal_integral_norm_sq_rpow
        (memLp_fourierTransform_two_of_hasCompactSupport μ hfc hfs),
    eLpNorm_two_eq_ofReal_integral_norm_sq_rpow (hfc.memLp_of_hasCompactSupport hfs),
    integral_norm_sq_fourierTransform_of_hasCompactSupport μ hfc hfs]

/-- **Plancherel norm identity on `C_c(G, ℂ)`** in `Lp ℂ 2`. -/
theorem norm_toLp_fourierTransform_of_hasCompactSupport
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ‖(memLp_fourierTransform_two_of_hasCompactSupport μ hfc hfs).toLp (fourierTransform μ f)‖ =
      ‖(hfc.memLp_of_hasCompactSupport (p := 2) (μ := μ) hfs).toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_fourierTransform_two_of_hasCompactSupport μ hfc hfs]

private def compactSupportFourierToL2 (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 2 (plancherelMeasure μ) where
  toFun f :=
    (memLp_fourierTransform_two_of_hasCompactSupport μ (map_continuous f) f.hasCompactSupport).toLp
      (fourierTransform μ f)
  map_add' f₁ f₂ := Lp.ext <| by
    filter_upwards [(memLp_fourierTransform_two_of_hasCompactSupport μ (map_continuous (f₁ + f₂))
        (f₁ + f₂).hasCompactSupport).coeFn_toLp,
      Lp.coeFn_add ((memLp_fourierTransform_two_of_hasCompactSupport μ (map_continuous f₁)
          f₁.hasCompactSupport).toLp (fourierTransform μ f₁))
        ((memLp_fourierTransform_two_of_hasCompactSupport μ (map_continuous f₂)
          f₂.hasCompactSupport).toLp (fourierTransform μ f₂)),
      (memLp_fourierTransform_two_of_hasCompactSupport μ (map_continuous f₁)
        f₁.hasCompactSupport).coeFn_toLp,
      (memLp_fourierTransform_two_of_hasCompactSupport μ (map_continuous f₂)
        f₂.hasCompactSupport).coeFn_toLp] with χ h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]
    exact fourierTransform_add
      ((map_continuous f₁).integrable_of_hasCompactSupport f₁.hasCompactSupport)
      ((map_continuous f₂).integrable_of_hasCompactSupport f₂.hasCompactSupport) χ
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_fourierTransform_two_of_hasCompactSupport μ (map_continuous (c • f))
        (c • f).hasCompactSupport).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_fourierTransform_two_of_hasCompactSupport μ (map_continuous f)
        f.hasCompactSupport).toLp (fourierTransform μ f)),
      (memLp_fourierTransform_two_of_hasCompactSupport μ (map_continuous f)
        f.hasCompactSupport).coeFn_toLp] with χ hcf hsm hf
    rw [hcf, RingHom.id_apply, hsm, Pi.smul_apply, hf, smul_eq_mul]
    exact fourierTransform_smul μ c f χ

/-- **Plancherel linear isometry** `Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (plancherelMeasure μ)`, obtained by
extending the Fourier transform continuously from the dense subspace `C_c(G, ℂ)`. -/
def plancherelIsometry (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (plancherelMeasure μ) :=
  (compactSupportFourierToL2 μ).extendOfIsometry (denseRange_compactSupportToL2 μ)
    fun f ↦ norm_toLp_fourierTransform_of_hasCompactSupport μ (map_continuous f) f.hasCompactSupport

/-- On continuous compactly supported functions `f : G → ℂ`, `plancherelIsometry μ` coincides with
the $L^1$ Fourier transform `fourierTransform μ f`. -/
theorem plancherelIsometry_toLp_of_hasCompactSupport (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    plancherelIsometry μ ((hfc.memLp_of_hasCompactSupport (μ := μ) hfs).toLp f) =
      (memLp_fourierTransform_two_of_hasCompactSupport μ hfc hfs).toLp (fourierTransform μ f) :=
  LinearMap.extendOfIsometry_eq _ _ _ (⟨⟨f, hfc⟩, hfs⟩ : C_c(G, ℂ))

/-- **Agreement of `plancherelIsometry μ` with `fourierTransform μ` on `L¹(μ) ∩ L²(μ)`**: for
every `f ∈ L¹(G, μ) ∩ L²(G, μ)`, `plancherelIsometry μ (hf₂.toLp f)` equals `fourierTransform μ f`
almost everywhere with respect to `plancherelMeasure μ`. -/
theorem Integrable.coeFn_plancherelIsometry_toLp {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ) :
    plancherelIsometry μ (hf₂.toLp f) =ᵐ[plancherelMeasure μ] fourierTransform μ f := by
  have hex : ∀ n : ℕ, ∃ g : G → ℂ, Continuous g ∧ HasCompactSupport g ∧
      (∫ x, ‖f x - g x‖ ∂μ < (2 : ℝ)⁻¹ ^ n) ∧
      eLpNorm (f - g) 2 μ < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := fun n ↦
    exists_continuous_hasCompactSupport_norm_sub_lt_l1_l2 hf₁ hf₂ (by positivity)
  choose g hgc hgs hgl1 hgl2 using hex
  set U : Lp ℂ 2 (plancherelMeasure μ) := plancherelIsometry μ (hf₂.toLp f)
  let Un : ℕ → Lp ℂ 2 (plancherelMeasure μ) := fun n ↦
    plancherelIsometry μ (((hgc n).memLp_of_hasCompactSupport (μ := μ) (hgs n)).toLp (g n))
  have hUn_ae : ∀ n, (Un n : PontryaginDual G → ℂ) =ᵐ[plancherelMeasure μ]
      fourierTransform μ (g n) := fun n ↦ by
    dsimp only [Un]
    rw [plancherelIsometry_toLp_of_hasCompactSupport μ (hgc n) (hgs n)]
    exact (memLp_fourierTransform_two_of_hasCompactSupport μ (hgc n) (hgs n)).coeFn_toLp
  have hpt : ∀ χ : PontryaginDual G,
      Tendsto (fun n ↦ fourierTransform μ (g n) χ) atTop (𝓝 (fourierTransform μ f χ)) := by
    intro χ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
    rw [norm_sub_rev,
      ← fourierTransform_sub hf₁ ((hgc n).integrable_of_hasCompactSupport (hgs n)) χ]
    exact (norm_fourierTransform_le μ (fun x ↦ f x - g n x) χ).trans (hgl1 n).le
  have hmeas : ∀ n, AEMeasurable (fun χ ↦ ‖U χ - fourierTransform μ (g n) χ‖ₑ ^ 2)
      (plancherelMeasure μ) := fun n ↦
    ((Lp.aestronglyMeasurable U).sub
      (continuous_fourierTransform
        ((hgc n).integrable_of_hasCompactSupport (hgs n))).aestronglyMeasurable).eNorm.pow_const 2
  have hsum_lt :
      ∫⁻ χ, ∑' n, ‖U χ - fourierTransform μ (g n) χ‖ₑ ^ 2 ∂(plancherelMeasure μ) < ∞ := by
    rw [lintegral_tsum hmeas]
    refine lt_of_le_of_lt (tsum_le_tsum (g := fun n ↦ (4 : ℝ≥0∞)⁻¹ ^ n) fun n ↦ ?_) ?_
    · have hdiff_ae : (U - Un n : Lp ℂ 2 (plancherelMeasure μ)) =ᵐ[plancherelMeasure μ]
          fun χ ↦ U χ - fourierTransform μ (g n) χ := by
        filter_upwards [Lp.coeFn_sub U (Un n), hUn_ae n] with χ hsub hn
        rw [hsub, Pi.sub_apply, hn]
      have hlint : ∫⁻ χ, ‖U χ - fourierTransform μ (g n) χ‖ₑ ^ 2 ∂(plancherelMeasure μ) =
          eLpNorm (U - Un n) 2 (plancherelMeasure μ) ^ 2 := by
        rw [← ENNReal.rpow_two, eLpNorm_congr_ae hdiff_ae,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            ((Lp.aestronglyMeasurable (U - Un n)).congr hdiff_ae),
          ENNReal.toReal_ofNat, one_div, ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)]
        exact lintegral_congr fun χ ↦ (ENNReal.rpow_two _).symm
      have heLp : eLpNorm (U - Un n) 2 (plancherelMeasure μ) = eLpNorm (f - g n) 2 μ := by
        have hfg : hf₂.toLp f - ((hgc n).memLp_of_hasCompactSupport (μ := μ) (hgs n)).toLp (g n) =
            (hf₂.sub ((hgc n).memLp_of_hasCompactSupport (μ := μ) (hgs n))).toLp (f - g n) :=
          Lp.ext <| by
            filter_upwards [Lp.coeFn_sub (hf₂.toLp f)
                (((hgc n).memLp_of_hasCompactSupport (μ := μ) (hgs n)).toLp (g n)),
              hf₂.coeFn_toLp,
              ((hgc n).memLp_of_hasCompactSupport (μ := μ) (hgs n)).coeFn_toLp,
              (hf₂.sub ((hgc n).memLp_of_hasCompactSupport (μ := μ) (hgs n))).coeFn_toLp]
              with x hsub hf' hg' hfg'
            rw [hsub, Pi.sub_apply, hf', hg', hfg']; rfl
        rw [← Lp.eNorm_def, show U - Un n = plancherelIsometry μ
              (hf₂.toLp f - ((hgc n).memLp_of_hasCompactSupport (μ := μ) (hgs n)).toLp (g n))
            from (map_sub _ _ _).symm,
          (plancherelIsometry μ).eNorm_map, hfg, Lp.eNorm_toLp]
      have hpow : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) ^ 2 = (4 : ℝ≥0∞)⁻¹ ^ n := by
        rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm n 2, pow_mul,
          ENNReal.ofReal_pow (by positivity)]
        congr 1
        norm_num
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]
        simp
      dsimp only
      rw [hlint, heLp, ← hpow]
      exact pow_le_pow_left (hgl2 n).le 2
    · rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
      exact tsub_pos_of_lt (ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 4))
  filter_upwards [(ae_lt_top' (AEMeasurable.tsum hmeas) hsum_lt.ne).mono fun _ h ↦ h.ne] with χ hχ
  have hsq0 : Tendsto (fun n ↦ ‖U χ - fourierTransform μ (g n) χ‖ ^ 2) atTop (𝓝 0) := by
    have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hχ)
    simpa only [Function.comp_def, ENNReal.toReal_zero, ENNReal.toReal_pow, toReal_eNorm] using h0
  have hnorm0 : Tendsto (fun n ↦ ‖fourierTransform μ (g n) χ - U χ‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero,
      norm_sub_rev] using hsqrt
  exact tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0) (hpt χ)

/-- Every function `f ∈ L¹(G, μ) ∩ L²(G, μ)` has `fourierTransform μ f ∈ L²(plancherelMeasure μ)`.
-/
theorem Integrable.memLp_fourierTransform_two {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ) :
    MemLp (fourierTransform μ f) 2 (plancherelMeasure μ) :=
  (Lp.memLp (plancherelIsometry μ (hf₂.toLp f))).ae_eq (hf₁.coeFn_plancherelIsometry_toLp hf₂)

/-- **Plancherel `eLpNorm` identity on `L¹(μ) ∩ L²(μ)`**:
`eLpNorm (fourierTransform μ f) 2 (plancherelMeasure μ) = eLpNorm f 2 μ`. -/
theorem Integrable.eLpNorm_fourierTransform_two {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ) :
    eLpNorm (fourierTransform μ f) 2 (plancherelMeasure μ) = eLpNorm f 2 μ := by
  rw [← eLpNorm_congr_ae (hf₁.coeFn_plancherelIsometry_toLp hf₂), ← Lp.eNorm_def,
    (plancherelIsometry μ).eNorm_map, Lp.eNorm_toLp]

/-- **Plancherel `L²` norm identity on `L¹(μ) ∩ L²(μ)`**:
`‖(hf₁.memLp_fourierTransform_two hf₂).toLp (fourierTransform μ f)‖ = ‖hf₂.toLp f‖`. -/
theorem Integrable.norm_fourierTransform_two {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ) :
    ‖(hf₁.memLp_fourierTransform_two hf₂).toLp (fourierTransform μ f)‖ = ‖hf₂.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp, hf₁.eLpNorm_fourierTransform_two hf₂]

/-- **Plancherel integral identity on `L¹(μ) ∩ L²(μ)`**:
`∫ χ, ‖fourierTransform μ f χ‖ ^ 2 ∂(plancherelMeasure μ) = ∫ g, ‖f g‖ ^ 2 ∂μ`. -/
theorem Integrable.integral_norm_sq_fourierTransform {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ) :
    ∫ χ, ‖fourierTransform μ f χ‖ ^ 2 ∂(plancherelMeasure μ) = ∫ g, ‖f g‖ ^ 2 ∂μ := by
  rw [integral_norm_sq_eq_eLpNorm_toReal_sq (hf₁.memLp_fourierTransform_two hf₂),
    integral_norm_sq_eq_eLpNorm_toReal_sq hf₂, hf₁.eLpNorm_fourierTransform_two hf₂]

end PlancherelIsometry

/-! ### Section 3: Surjectivity, unitary equivalence `Lp.plancherelEquiv`, and uniqueness -/

section DualCoverHelper

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

private theorem exists_fin_fourierTransform_sum_norm_sq_pos
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {K : Set (PontryaginDual G)} (hK : IsCompact K) :
    ∃ (n : ℕ) (f : Fin n → G → ℂ), (∀ i, Continuous (f i)) ∧ (∀ i, HasCompactSupport (f i)) ∧
      ∀ χ ∈ K, 0 < ∑ i : Fin n, ‖fourierTransform μ (f i) χ‖ ^ 2 := by
  have hpt : ∀ χ : PontryaginDual G, ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
      0 < ‖fourierTransform μ f χ‖ ^ 2 := fun χ ↦ by
    obtain ⟨φ, -, -, hφ1⟩ := TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ
      (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
    let f : G → ℂ := fun g ↦ (φ g : ℂ) * star (χ g : ℂ)
    have hfc : Continuous f := (Complex.continuous_ofReal.comp φ.continuous).mul
      (continuous_star.comp (continuous_subtypeVal.comp (map_continuous χ)))
    have hfs : HasCompactSupport f :=
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun g hg ↦
        subset_tsupport (φ : G → ℝ) fun h0 ↦ hg (by simp [f, h0])
    have h1 : fourierTransform μ f χ = 1 := by
      rw [fourierTransform_def]
      have hint : (fun g ↦ f g * (χ g : ℂ)) = fun g ↦ (φ g : ℂ) := funext fun g ↦ by
        dsimp only [f]
        have hu : star (χ g : ℂ) * (χ g : ℂ) = 1 := by
          rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Circle.norm_coe]
          norm_num
        rw [mul_assoc, hu, mul_one]
      have hreal : (∫ g, (φ g : ℂ) ∂μ) = ((∫ g, φ g ∂μ : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm
          (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
      rw [hint, hreal, hφ1, Complex.ofReal_one]
    exact ⟨f, hfc, hfs, by rw [h1]; norm_num⟩
  choose f hfc hfs hfpos using hpt
  let U : PontryaginDual G → Set (PontryaginDual G) :=
    fun γ ↦ {χ | 0 < ‖fourierTransform μ (f γ) χ‖ ^ 2}
  have hU_open : ∀ γ, IsOpen (U γ) := fun γ ↦
    isOpen_lt continuous_const
      ((continuous_fourierTransform ((hfc γ).integrable_of_hasCompactSupport (hfs γ))).norm.pow 2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open fun χ _ ↦ Set.mem_iUnion.mpr ⟨χ, hfpos χ⟩
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  refine ⟨t.card, fun i ↦ f (e i).val, fun i ↦ hfc (e i).val, fun i ↦ hfs (e i).val, fun χ hχ ↦ ?_⟩
  obtain ⟨γ, hγt, hχU⟩ := Set.mem_iUnion₂.mp (ht hχ)
  let i₀ : Fin t.card := e.symm ⟨γ, hγt⟩
  have hpos₀ : 0 < ‖fourierTransform μ (f (e i₀).val) χ‖ ^ 2 := by
    rwa [show (e i₀).val = γ from congrArg Subtype.val (e.apply_symm_apply ⟨γ, hγt⟩)]
  exact lt_of_lt_of_le hpos₀ <| Finset.single_le_sum (f := fun i : Fin t.card ↦
    ‖fourierTransform μ (f (e i).val) χ‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)

end DualCoverHelper

section PlancherelUnitary

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

private lemma ae_eq_zero_star_fourierTransform_mul_of_orthogonal
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {v : Lp ℂ 2 (plancherelMeasure μ)} (hv : ∀ u : Lp ℂ 2 μ, ⟪plancherelIsometry μ u, v⟫_ℂ = 0)
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    (fun χ ↦ star (fourierTransform μ f χ) * v χ) =ᵐ[plancherelMeasure μ] 0 := by
  let w : PontryaginDual G → ℂ := fun χ ↦ star (fourierTransform μ f χ) * v χ
  have hw_int : Integrable w (plancherelMeasure μ) := by
    have hf2 := memLp_fourierTransform_two_of_hasCompactSupport μ hfc hfs
    refine (L2.integrable_inner (𝕜 := ℂ) (hf2.toLp (fourierTransform μ f)) v).congr ?_
    filter_upwards [hf2.coeFn_toLp] with χ hχ
    rw [RCLike.inner_apply', ← RCLike.star_def, hχ]
  have hw_orth_ft : ∀ (g : G → ℂ), Continuous g → HasCompactSupport g →
      ∫ χ, fourierTransform μ g χ * w χ ∂(plancherelMeasure μ) = 0 := by
    intro g hgc hgs
    let g' : G → ℂ := groupInvolution g
    have hg'c : Continuous g' := hgc.groupInvolution
    have hg's : HasCompactSupport g' := hgs.groupInvolution
    have hfgc : Continuous (groupConvolution μ f g') :=
      continuous_groupConvolution_of_hasCompactSupport hfc hfs hg'c
    have hfgs : HasCompactSupport (groupConvolution μ f g') :=
      hasCompactSupport_groupConvolution hfs hg's
    have h0 := hv ((hfgc.memLp_of_hasCompactSupport (μ := μ) hfgs).toLp (groupConvolution μ f g'))
    rw [plancherelIsometry_toLp_of_hasCompactSupport μ hfgc hfgs, L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_fourierTransform_two_of_hasCompactSupport μ hfgc hfgs).coeFn_toLp]
      with χ hχ
    have hg'ft : fourierTransform μ g' χ = star (fourierTransform μ g χ) := by
      dsimp only [g']; rw [groupInvolution_def]; exact fourierTransform_conj_inv μ g χ
    rw [hχ, RCLike.inner_apply', ← RCLike.star_def,
      fourierTransform_groupConvolution_of_hasCompactSupport μ hfc hfs hg'c hg's χ,
      star_mul', hg'ft, star_star]
    dsimp only [w]
    ring
  refine ae_eq_zero_of_forall_integral_mul_eq_zero_of_regular hw_int fun ψ hψc hψs ↦ ?_
  have hψ0 : Tendsto ψ (cocompact (PontryaginDual G)) (𝓝 0) :=
    tendsto_nhds_of_eventually_eq <|
      Filter.mem_of_superset (Filter.mem_cocompact.mpr ⟨tsupport ψ, hψs, Subset.rfl⟩)
        fun χ hχ ↦ image_eq_zero_of_notMem_tsupport hχ
  let Ψ : C₀(PontryaginDual G, ℂ) := ⟨⟨ψ, hψc⟩, hψ0⟩
  change ∫ χ, ψ χ * w χ ∂(plancherelMeasure μ) = 0
  refine eq_zero_of_norm_le_mul_pos (I := ∫ χ, ‖w χ‖ ∂(plancherelMeasure μ))
    (integral_nonneg fun _ ↦ norm_nonneg _) fun ε hε ↦ ?_
  obtain ⟨F, hFball, g, hgc, hgs, hFg⟩ :=
    Metric.dense_iff.mp (dense_fourierTransformC0_compactSupport μ) Ψ ε hε
  have hdist : ∀ χ, ‖ψ χ - fourierTransform μ g χ‖ ≤ ε := fun χ ↦ by
    have h1 := BoundedContinuousFunction.norm_coe_le_norm (Ψ - F).toBCF χ
    rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, ← dist_eq_norm, dist_comm] at h1
    have h2 : (Ψ - F).toBCF χ = ψ χ - fourierTransform μ g χ := by
      change ψ χ - F χ = ψ χ - fourierTransform μ g χ; rw [hFg χ]
    rw [h2] at h1
    exact h1.trans (Metric.mem_ball.mp hFball).le
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_hasCompactSupport hψc hψs
  have hψw_int : Integrable (fun χ ↦ ψ χ * w χ) (plancherelMeasure μ) :=
    (hw_int.norm.const_mul C).mono' (hψc.aestronglyMeasurable.mul hw_int.aestronglyMeasurable)
      (.of_forall fun χ ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC χ) (norm_nonneg _))
  have hgw_int : Integrable (fun χ ↦ fourierTransform μ g χ * w χ) (plancherelMeasure μ) :=
    (hw_int.norm.const_mul (∫ x, ‖g x‖ ∂μ)).mono'
      ((continuous_fourierTransform
        (hgc.integrable_of_hasCompactSupport (μ := μ) hgs)).aestronglyMeasurable.mul
        hw_int.aestronglyMeasurable)
      (.of_forall fun χ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_fourierTransform_le μ g χ) (norm_nonneg _))
  have hsub : ∫ χ, ψ χ * w χ ∂(plancherelMeasure μ) =
      ∫ χ, (ψ χ - fourierTransform μ g χ) * w χ ∂(plancherelMeasure μ) := by
    rw [← sub_zero (∫ χ, ψ χ * w χ ∂(plancherelMeasure μ)), ← hw_orth_ft g hgc hgs,
      ← integral_sub hψw_int hgw_int]
    exact integral_congr_ae (.of_forall fun χ ↦ by dsimp only; ring)
  rw [hsub]
  calc ‖∫ χ, (ψ χ - fourierTransform μ g χ) * w χ ∂(plancherelMeasure μ)‖
      ≤ ∫ χ, ε * ‖w χ‖ ∂(plancherelMeasure μ) :=
        norm_integral_le_of_norm_le (hw_int.norm.const_mul ε) (.of_forall fun χ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hdist χ) (norm_nonneg _))
    _ = ε * ∫ χ, ‖w χ‖ ∂(plancherelMeasure μ) := integral_const_mul ε _

/-- **Surjectivity of `plancherelIsometry μ`**: the Plancherel linear isometry maps `Lp ℂ 2 μ`
onto `Lp ℂ 2 (plancherelMeasure μ)`. -/
theorem plancherelIsometry_surjective (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    Function.Surjective (plancherelIsometry μ) := by
  let M : Submodule ℂ (Lp ℂ 2 (plancherelMeasure μ)) :=
    LinearMap.range (plancherelIsometry μ).toLinearMap
  have hM_complete : IsComplete (M : Set (Lp ℂ 2 (plancherelMeasure μ))) := by
    have hrange : (M : Set (Lp ℂ 2 (plancherelMeasure μ))) = plancherelIsometry μ '' Set.univ := by
      ext x; simp [M]
    rw [hrange, LinearIsometry.isComplete_image_iff]
    exact isComplete_univ
  have _ : CompleteSpace M := hM_complete.completeSpace_coe
  have hM_top : M = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro v hv_orth
    have hv : ∀ u : Lp ℂ 2 μ, ⟪plancherelIsometry μ u, v⟫_ℂ = 0 := fun u ↦
      (Submodule.mem_orthogonal M v).mp hv_orth _ ⟨u, rfl⟩
    have hv_cc : ∀ (ψ : PontryaginDual G → ℂ) (hψc : Continuous ψ) (hψs : HasCompactSupport ψ),
        ⟪(hψc.memLp_of_hasCompactSupport (μ := plancherelMeasure μ) hψs).toLp ψ, v⟫_ℂ = 0 :=
      fun ψ hψc hψs ↦ by
        obtain ⟨n, f, hfc, hfs, hpos⟩ := exists_fin_fourierTransform_sum_norm_sq_pos μ hψs
        have hall : ∀ᵐ χ ∂plancherelMeasure μ,
            ∀ i : Fin n, star (fourierTransform μ (f i) χ) * v χ = 0 :=
          ae_all_iff.mpr fun i ↦
            ae_eq_zero_star_fourierTransform_mul_of_orthogonal μ hv (hfc i) (hfs i)
        rw [L2.inner_def]
        have hzero_ae : (fun χ ↦ ⟪((hψc.memLp_of_hasCompactSupport (p := 2)
              (μ := plancherelMeasure μ) hψs).toLp ψ) χ, v χ⟫_ℂ) =ᵐ[plancherelMeasure μ] 0 := by
          filter_upwards [(hψc.memLp_of_hasCompactSupport (p := 2)
              (μ := plancherelMeasure μ) hψs).coeFn_toLp, hall] with χ hψχ hχ
          rw [hψχ, RCLike.inner_apply', ← RCLike.star_def, Pi.zero_apply]
          by_cases hmem : χ ∈ tsupport ψ
          · have hsum0 : ((∑ i : Fin n, ‖fourierTransform μ (f i) χ‖ ^ 2 : ℝ) : ℂ) * v χ = 0 := by
              push_cast
              rw [Finset.sum_mul]
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              have hsq : ((‖fourierTransform μ (f i) χ‖ ^ 2 : ℝ) : ℂ) =
                  fourierTransform μ (f i) χ * star (fourierTransform μ (f i) χ) := by
                rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
              rw [← Complex.ofReal_pow, hsq, mul_assoc, hχ i, mul_zero]
            have hne : ((∑ i : Fin n, ‖fourierTransform μ (f i) χ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (hpos χ hmem).ne'
            rw [(mul_eq_zero.mp hsum0).resolve_left hne, mul_zero]
          · rw [image_eq_zero_of_notMem_tsupport hmem, star_zero, zero_mul]
        rw [integral_congr_ae hzero_ae]
        simp only [Pi.zero_apply, integral_zero]
    have hv_all : ∀ u : Lp ℂ 2 (plancherelMeasure μ), ⟪u, v⟫_ℂ = 0 := by
      have hD := Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ)
        (μ := plancherelMeasure μ) (p := 2) ENNReal.ofNat_ne_top
      refine congrFun (Continuous.ext_on hD
        (continuous_id.inner continuous_const) continuous_const ?_)
      rintro u ⟨ψ, hψc, hψs, hu⟩
      rw [show u = (hψc.memLp_of_hasCompactSupport (μ := plancherelMeasure μ) hψs).toLp ψ from
        Lp.ext (hu.trans (hψc.memLp_of_hasCompactSupport hψs).coeFn_toLp.symm)]
      exact hv_cc ψ hψc hψs
    exact inner_self_eq_zero.mp (hv_all v)
  exact fun v ↦ (show v ∈ M from hM_top.symm ▸ trivial)

/-- **Plancherel unitary isomorphism** `Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (plancherelMeasure μ)` on an
arbitrary Hausdorff locally compact abelian group with regular Haar measure `μ`. -/
def Lp.plancherelEquiv (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (plancherelMeasure μ) :=
  LinearIsometryEquiv.ofSurjective (plancherelIsometry μ) (plancherelIsometry_surjective μ)

/-- Underlying action of `Lp.plancherelEquiv μ` equals `plancherelIsometry μ`. -/
@[simp]
theorem Lp.plancherelEquiv_eq_plancherelIsometry (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (u : Lp ℂ 2 μ) :
    Lp.plancherelEquiv μ u = plancherelIsometry μ u :=
  congrFun (LinearIsometryEquiv.coe_ofSurjective (plancherelIsometry μ)
    (plancherelIsometry_surjective μ)) u

/-- Agreement of `Lp.plancherelEquiv μ` with `fourierTransform μ` on `L¹(μ) ∩ L²(μ)` almost
everywhere. -/
theorem Integrable.coeFn_plancherelEquiv_toLp {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ) :
    Lp.plancherelEquiv μ (hf₂.toLp f) =ᵐ[plancherelMeasure μ] fourierTransform μ f := by
  rw [Lp.plancherelEquiv_eq_plancherelIsometry]
  exact hf₁.coeFn_plancherelIsometry_toLp hf₂

/-- On `L¹(μ) ∩ L²(μ)`, `Lp.plancherelEquiv μ (hf₂.toLp f)` equals the `L²` class of
`fourierTransform μ f`. -/
theorem Integrable.plancherelEquiv_toLp_eq {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ) :
    Lp.plancherelEquiv μ (hf₂.toLp f) =
      (hf₁.memLp_fourierTransform_two hf₂).toLp (fourierTransform μ f) :=
  Lp.ext ((hf₁.coeFn_plancherelEquiv_toLp hf₂).trans
    (hf₁.memLp_fourierTransform_two hf₂).coeFn_toLp.symm)

/-- **Parseval identity**: `Lp.plancherelEquiv μ` preserves the `L²` inner product. -/
theorem Lp.plancherelEquiv_inner (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (u v : Lp ℂ 2 μ) :
    ⟪Lp.plancherelEquiv μ u, Lp.plancherelEquiv μ v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (Lp.plancherelEquiv μ).inner_map_map u v

/-- Any continuous `ℂ`-linear map `Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (plancherelMeasure μ)` agreeing with
`fourierTransform μ` on `L¹(μ) ∩ L²(μ)` equals
`(Lp.plancherelEquiv μ).toLinearIsometry.toContinuousLinearMap`. -/
theorem Lp.eq_plancherelEquiv_of_continuousLinearMap
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (plancherelMeasure μ))
    (hT : ∀ (f : G → ℂ) (_ : Integrable f μ) (hf₂ : MemLp f 2 μ),
      T (hf₂.toLp f) =ᵐ[plancherelMeasure μ] fourierTransform μ f) :
    T = (Lp.plancherelEquiv μ).toLinearIsometry.toContinuousLinearMap := by
  have hD := Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ) (p := 2)
    ENNReal.ofNat_ne_top
  refine ContinuousLinearMap.ext (congrFun (Continuous.ext_on hD T.continuous
    (Lp.plancherelEquiv μ).continuous ?_))
  rintro u ⟨f, hfc, hfs, hu⟩
  have hf₁ : Integrable f μ := hfc.integrable_of_hasCompactSupport hfs
  have hf₂ : MemLp f 2 μ := hfc.memLp_of_hasCompactSupport hfs
  rw [show u = hf₂.toLp f from Lp.ext (hu.trans hf₂.coeFn_toLp.symm)]
  exact Lp.ext ((hT f hf₁ hf₂).trans (hf₁.coeFn_plancherelEquiv_toLp hf₂).symm)

/-- **Uniqueness of the Plancherel extension as a continuous linear map**: there is a unique
continuous `ℂ`-linear operator `Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (plancherelMeasure μ)` agreeing with
`fourierTransform μ` on `L¹(μ) ∩ L²(μ)`. -/
theorem Lp.existsUnique_plancherelCLM (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    ∃! T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (plancherelMeasure μ),
      ∀ (f : G → ℂ) (_ : Integrable f μ) (hf₂ : MemLp f 2 μ),
        T (hf₂.toLp f) =ᵐ[plancherelMeasure μ] fourierTransform μ f :=
  ⟨(Lp.plancherelEquiv μ).toLinearIsometry.toContinuousLinearMap,
    fun _ hf₁ hf₂ ↦ hf₁.coeFn_plancherelEquiv_toLp hf₂,
    fun T hT ↦ Lp.eq_plancherelEquiv_of_continuousLinearMap μ T hT⟩

/-- **Uniqueness of the Plancherel unitary equivalence**: there is a unique linear isometry
equivalence `Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (plancherelMeasure μ)` agreeing with `fourierTransform μ` on
`L¹(μ) ∩ L²(μ)`. -/
theorem Lp.existsUnique_plancherelEquiv (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    ∃! U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (plancherelMeasure μ),
      ∀ (f : G → ℂ) (_ : Integrable f μ) (hf₂ : MemLp f 2 μ),
        U (hf₂.toLp f) =ᵐ[plancherelMeasure μ] fourierTransform μ f :=
  ⟨Lp.plancherelEquiv μ, fun _ hf₁ hf₂ ↦ hf₁.coeFn_plancherelEquiv_toLp hf₂, fun U hU ↦ by
    have hclm :=
      Lp.eq_plancherelEquiv_of_continuousLinearMap μ U.toLinearIsometry.toContinuousLinearMap hU
    exact LinearIsometryEquiv.ext fun u ↦
      congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (plancherelMeasure μ) ↦ T u) hclm⟩

end PlancherelUnitary

/-! ### Section 4: Character modulation, intertwining, and $L^2$-product Fourier formulas -/

section MulChar

variable {G : Type*} [Monoid G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma memLp_mulChar (μ : Measure G) (ψ : PontryaginDual G) (u : Lp ℂ 2 μ) :
    MemLp (fun g ↦ (ψ g : ℂ) * u g) 2 μ := by
  have hcont : Continuous (fun g : G ↦ (ψ g : ℂ)) :=
    continuous_subtypeVal.comp (map_continuous ψ)
  refine (Lp.memLp u).of_le (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (.of_forall fun g ↦ ?_)
  rw [norm_mul, Circle.norm_coe, one_mul]

private lemma eLpNorm_mulChar (μ : Measure G) (ψ : PontryaginDual G) (u : Lp ℂ 2 μ) :
    eLpNorm (fun g ↦ (ψ g : ℂ) * u g) 2 μ = eLpNorm u 2 μ :=
  eLpNorm_congr_norm_ae (memLp_mulChar μ ψ u).aestronglyMeasurable (Lp.aestronglyMeasurable u)
    (.of_forall fun g ↦ by rw [norm_mul, Circle.norm_coe, one_mul])

/-- Pointwise multiplication by a continuous character `ψ : PontryaginDual G` as a unitary operator
`Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ`. -/
def Lp.mulChar (μ : Measure G) (ψ : PontryaginDual G) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun u := (memLp_mulChar μ ψ u).toLp (fun g ↦ (ψ g : ℂ) * u g)
  invFun u := (memLp_mulChar μ ψ⁻¹ u).toLp (fun g ↦ (ψ⁻¹ g : ℂ) * u g)
  left_inv u := Lp.ext <| by
    filter_upwards [(memLp_mulChar μ ψ⁻¹ _).coeFn_toLp, (memLp_mulChar μ ψ u).coeFn_toLp]
      with g h1 h2
    rw [h1, h2, ← mul_assoc]
    change (((ψ g)⁻¹ : Circle) : ℂ) * (ψ g : ℂ) * u g = u g
    rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  right_inv u := Lp.ext <| by
    filter_upwards [(memLp_mulChar μ ψ _).coeFn_toLp, (memLp_mulChar μ ψ⁻¹ u).coeFn_toLp]
      with g h1 h2
    rw [h1, h2, ← mul_assoc]
    change (ψ g : ℂ) * (((ψ g)⁻¹ : Circle) : ℂ) * u g = u g
    rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  map_add' u v := Lp.ext <| by
    filter_upwards [(memLp_mulChar μ ψ (u + v)).coeFn_toLp,
      Lp.coeFn_add ((memLp_mulChar μ ψ u).toLp _) ((memLp_mulChar μ ψ v).toLp _),
      (memLp_mulChar μ ψ u).coeFn_toLp, (memLp_mulChar μ ψ v).coeFn_toLp,
      Lp.coeFn_add u v] with g huv hadd hu hv huv'
    rw [huv, hadd, Pi.add_apply, hu, hv, huv', Pi.add_apply, mul_add]
  map_smul' c u := Lp.ext <| by
    filter_upwards [(memLp_mulChar μ ψ (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_mulChar μ ψ u).toLp _),
      (memLp_mulChar μ ψ u).coeFn_toLp, Lp.coeFn_smul c u] with g hcu hsm hu hcu'
    rw [hcu, RingHom.id_apply, hsm, Pi.smul_apply, hu, hcu', Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring
  norm_map' u := by
    change ‖(memLp_mulChar μ ψ u).toLp (fun g ↦ (ψ g : ℂ) * u g)‖ = ‖u‖
    rw [Lp.norm_toLp, eLpNorm_mulChar, Lp.norm_def]

/-- Almost-everywhere representative of `Lp.mulChar μ ψ u`. -/
theorem Lp.coeFn_mulChar (μ : Measure G) (ψ : PontryaginDual G) (u : Lp ℂ 2 μ) :
    (Lp.mulChar μ ψ u : G → ℂ) =ᵐ[μ] fun g ↦ (ψ g : ℂ) * u g :=
  (memLp_mulChar μ ψ u).coeFn_toLp

/-- The inverse of `Lp.mulChar μ ψ` is `Lp.mulChar μ ψ⁻¹`. -/
@[simp]
theorem Lp.mulChar_symm (μ : Measure G) (ψ : PontryaginDual G) :
    (Lp.mulChar μ ψ).symm = Lp.mulChar μ ψ⁻¹ :=
  LinearIsometryEquiv.ext fun u ↦ Lp.ext <| by
    filter_upwards [(memLp_mulChar μ ψ⁻¹ u).coeFn_toLp, Lp.coeFn_mulChar μ ψ⁻¹ u] with g h1 h2
    exact h1.trans h2.symm

/-- Multiplication by the trivial character is the identity on `Lp ℂ 2 μ`. -/
@[simp]
theorem Lp.mulChar_one (μ : Measure G) (u : Lp ℂ 2 μ) :
    Lp.mulChar μ 1 u = u :=
  Lp.ext <| by
    filter_upwards [Lp.coeFn_mulChar μ 1 u] with g hg
    simpa using hg

/-- Multiplicativity of `Lp.mulChar` in the character argument. -/
theorem Lp.mulChar_mul (μ : Measure G) (ψ₁ ψ₂ : PontryaginDual G) (u : Lp ℂ 2 μ) :
    Lp.mulChar μ (ψ₁ * ψ₂) u = Lp.mulChar μ ψ₁ (Lp.mulChar μ ψ₂ u) :=
  Lp.ext <| by
    filter_upwards [Lp.coeFn_mulChar μ (ψ₁ * ψ₂) u, Lp.coeFn_mulChar μ ψ₁ (Lp.mulChar μ ψ₂ u),
      Lp.coeFn_mulChar μ ψ₂ u] with g h12 h1 h2
    rw [h12, h1, h2, ← mul_assoc]
    change ((ψ₁ g * ψ₂ g : Circle) : ℂ) * u g = (ψ₁ g : ℂ) * (ψ₂ g : ℂ) * u g
    rw [Circle.coe_mul]

end MulChar

section Intertwining

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- **Translation-to-modulation intertwining** (operator form): `Lp.plancherelEquiv μ` intertwines
left translation by `y : G` with modulation by `PontryaginDual.eval G y`. -/
theorem Lp.plancherelEquiv_leftTranslation_eq_mulChar
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (y : G) (u : Lp ℂ 2 μ) :
    Lp.plancherelEquiv μ (Lp.leftTranslation μ 2 ℂ y u) =
      Lp.mulChar (plancherelMeasure μ) (PontryaginDual.eval G y) (Lp.plancherelEquiv μ u) := by
  have hD := Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ) (p := 2)
    ENNReal.ofNat_ne_top
  refine congrFun (Continuous.ext_on hD
    ((Lp.plancherelEquiv μ).continuous.comp (Lp.leftTranslation μ 2 ℂ y).continuous)
    ((Lp.mulChar (plancherelMeasure μ) (PontryaginDual.eval G y)).continuous.comp
      (Lp.plancherelEquiv μ).continuous) ?_) u
  rintro w ⟨f, hfc, hfs, hw⟩
  have hf₁ : Integrable f μ := hfc.integrable_of_hasCompactSupport hfs
  have hf₂ : MemLp f 2 μ := hfc.memLp_of_hasCompactSupport hfs
  have hw_eq : w = hf₂.toLp f := Lp.ext (hw.trans hf₂.coeFn_toLp.symm)
  let fy : G → ℂ := fun g ↦ f (y⁻¹ * g)
  have hfyc : Continuous fy := hfc.comp (continuous_const_mul y⁻¹)
  have hfys : HasCompactSupport fy := hfs.comp_homeomorph (Homeomorph.mulLeft y⁻¹)
  have hfy₁ : Integrable fy μ := hfyc.integrable_of_hasCompactSupport hfys
  have hfy₂ : MemLp fy 2 μ := hfyc.memLp_of_hasCompactSupport hfys
  have hL : Lp.leftTranslation μ 2 ℂ y w = hfy₂.toLp fy := Lp.ext <| by
    rw [hw_eq]
    filter_upwards [Lp.coeFn_leftTranslation (𝕜 := ℂ) y (hf₂.toLp f),
      (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae_eq_comp hf₂.coeFn_toLp,
      hfy₂.coeFn_toLp] with g h1 h2 h3
    exact (h1.trans h2).trans h3.symm
  change Lp.plancherelEquiv μ (Lp.leftTranslation μ 2 ℂ y w) =
    Lp.mulChar (plancherelMeasure μ) (PontryaginDual.eval G y) (Lp.plancherelEquiv μ w)
  rw [hL, hw_eq]
  refine Lp.ext ?_
  filter_upwards [hfy₁.coeFn_plancherelEquiv_toLp hfy₂,
    Lp.coeFn_mulChar (plancherelMeasure μ) (PontryaginDual.eval G y)
      (Lp.plancherelEquiv μ (hf₂.toLp f)),
    hf₁.coeFn_plancherelEquiv_toLp hf₂] with χ h1 h2 h3
  rw [h1, h2, h3, PontryaginDual.eval_apply_apply]
  exact fourierTransform_mul_left μ f y χ

/-- **Translation-to-modulation intertwining** (a.e. form): `Lp.plancherelEquiv μ` maps left
translation by `y : G` to pointwise multiplication by `χ ↦ (χ y : ℂ)`. -/
theorem Lp.plancherelEquiv_leftTranslation
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (y : G) (u : Lp ℂ 2 μ) :
    Lp.plancherelEquiv μ (Lp.leftTranslation μ 2 ℂ y u) =ᵐ[plancherelMeasure μ]
      fun χ ↦ (χ y : ℂ) * Lp.plancherelEquiv μ u χ := by
  rw [Lp.plancherelEquiv_leftTranslation_eq_mulChar]
  exact Lp.coeFn_mulChar (plancherelMeasure μ) (PontryaginDual.eval G y) (Lp.plancherelEquiv μ u)

/-- **Modulation-to-translation intertwining**: `Lp.plancherelEquiv μ` intertwines modulation by
`ψ : PontryaginDual G` with left translation by `ψ⁻¹` on `Lp ℂ 2 (plancherelMeasure μ)`. -/
theorem Lp.plancherelEquiv_mulChar
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (ψ : PontryaginDual G) (u : Lp ℂ 2 μ) :
    Lp.plancherelEquiv μ (Lp.mulChar μ ψ u) =
      Lp.leftTranslation (plancherelMeasure μ) 2 ℂ ψ⁻¹ (Lp.plancherelEquiv μ u) := by
  have hD := Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ) (p := 2)
    ENNReal.ofNat_ne_top
  refine congrFun (Continuous.ext_on hD
    ((Lp.plancherelEquiv μ).continuous.comp (Lp.mulChar μ ψ).continuous)
    ((Lp.leftTranslation (plancherelMeasure μ) 2 ℂ ψ⁻¹).continuous.comp
      (Lp.plancherelEquiv μ).continuous) ?_) u
  rintro w ⟨f, hfc, hfs, hw⟩
  have hf₁ : Integrable f μ := hfc.integrable_of_hasCompactSupport hfs
  have hf₂ : MemLp f 2 μ := hfc.memLp_of_hasCompactSupport hfs
  have hw_eq : w = hf₂.toLp f := Lp.ext (hw.trans hf₂.coeFn_toLp.symm)
  let fψ : G → ℂ := fun g ↦ f g * (ψ g : ℂ)
  have hfψc : Continuous fψ := hfc.mul (continuous_subtypeVal.comp (map_continuous ψ))
  have hfψs : HasCompactSupport fψ := hfs.mul_right
  have hfψ₁ : Integrable fψ μ := hfψc.integrable_of_hasCompactSupport hfψs
  have hfψ₂ : MemLp fψ 2 μ := hfψc.memLp_of_hasCompactSupport hfψs
  have hM : Lp.mulChar μ ψ w = hfψ₂.toLp fψ := Lp.ext <| by
    rw [hw_eq]
    filter_upwards [Lp.coeFn_mulChar μ ψ (hf₂.toLp f), hf₂.coeFn_toLp, hfψ₂.coeFn_toLp]
      with g h1 h2 h3
    rw [h1, h2, h3, mul_comm]
  change Lp.plancherelEquiv μ (Lp.mulChar μ ψ w) =
    Lp.leftTranslation (plancherelMeasure μ) 2 ℂ ψ⁻¹ (Lp.plancherelEquiv μ w)
  rw [hM, hw_eq]
  refine Lp.ext ?_
  filter_upwards [hfψ₁.coeFn_plancherelEquiv_toLp hfψ₂,
    Lp.coeFn_leftTranslation (𝕜 := ℂ) ψ⁻¹ (Lp.plancherelEquiv μ (hf₂.toLp f)),
    (measurePreserving_mul_left (plancherelMeasure μ) (ψ⁻¹)⁻¹).quasiMeasurePreserving.ae_eq_comp
      (hf₁.coeFn_plancherelEquiv_toLp hf₂)] with χ h1 h2 h3
  simp only [Function.comp_apply, inv_inv] at h2 h3
  rw [h1, h2, h3, fourierTransform_mul_char, mul_comm]

/-- **$L^2$-product Fourier formula (inner-product form)**: for `u, v : Lp ℂ 2 μ` and
`ψ : PontryaginDual G`, the Fourier transform of `g ↦ u g * star (v g)` at `ψ` equals
`⟪Lp.plancherelEquiv μ v, Lp.leftTranslation (plancherelMeasure μ) 2 ℂ ψ⁻¹
(Lp.plancherelEquiv μ u)⟫_ℂ`. -/
theorem Lp.fourierTransform_mul_star_eq_inner
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (u v : Lp ℂ 2 μ) (ψ : PontryaginDual G) :
    fourierTransform μ (fun g ↦ u g * star (v g)) ψ =
      ⟪Lp.plancherelEquiv μ v,
        Lp.leftTranslation (plancherelMeasure μ) 2 ℂ ψ⁻¹ (Lp.plancherelEquiv μ u)⟫_ℂ := by
  rw [← Lp.plancherelEquiv_mulChar, Lp.plancherelEquiv_inner, L2.inner_def, fourierTransform_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_mulChar μ ψ u] with g hg
  rw [hg, RCLike.inner_apply', ← RCLike.star_def]
  ring

/-- **$L^2$-product Fourier formula (convolution form)**: for `u, v : Lp ℂ 2 μ` and
`ψ : PontryaginDual G`, the Fourier transform of `g ↦ u g * star (v g)` at `ψ` equals the dual
convolution `groupConvolution (plancherelMeasure μ) (Lp.plancherelEquiv μ u)
(groupInvolution (Lp.plancherelEquiv μ v)) ψ`. -/
theorem Lp.fourierTransform_mul_star_eq_groupConvolution
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (u v : Lp ℂ 2 μ) (ψ : PontryaginDual G) :
    fourierTransform μ (fun g ↦ u g * star (v g)) ψ =
      groupConvolution (plancherelMeasure μ) (Lp.plancherelEquiv μ u)
        (groupInvolution (Lp.plancherelEquiv μ v)) ψ := by
  rw [Lp.fourierTransform_mul_star_eq_inner, L2.inner_def, groupConvolution_apply]
  have h1 : ∫ χ, ⟪Lp.plancherelEquiv μ v χ,
      (Lp.leftTranslation (plancherelMeasure μ) 2 ℂ ψ⁻¹ (Lp.plancherelEquiv μ u)) χ⟫_ℂ
      ∂(plancherelMeasure μ) =
      ∫ χ, star (Lp.plancherelEquiv μ v χ) * Lp.plancherelEquiv μ u (ψ * χ)
        ∂(plancherelMeasure μ) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_leftTranslation (𝕜 := ℂ) ψ⁻¹ (Lp.plancherelEquiv μ u)] with χ hχ
    rw [hχ, inv_inv, RCLike.inner_apply', ← RCLike.star_def]
  rw [h1, ← integral_mul_left_eq_self
    (fun χ ↦ star (Lp.plancherelEquiv μ v χ) * Lp.plancherelEquiv μ u (ψ * χ)) ψ⁻¹]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_)
  simp only [groupInvolution_apply, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  rw [mul_comm]

end Intertwining

/-! ### Section 5: $L^1$ Fourier transform injectivity -/

section L1Injectivity

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **$L^1$ Fourier transform injectivity**: the bounded linear map
`Lp.fourierTransformCLM μ : Lp ℂ 1 μ →L[ℂ] C₀(PontryaginDual G, ℂ)` is injective. -/
theorem Lp.fourierTransformCLM_injective (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    Function.Injective (Lp.fourierTransformCLM μ) := by
  let _ : MeasurableSpace (PontryaginDual G) := borel (PontryaginDual G)
  have _ : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hconv_zero : ∀ (h : G → ℂ) (hhc : Continuous h) (hhs : HasCompactSupport h),
      Lp.convolutionL μ 1 ENNReal.one_ne_top
        ((hhc.integrable_of_hasCompactSupport (μ := μ) hhs).toL1 h) u = 0 := by
    intro h hhc hhs
    have hhi : Integrable h μ := hhc.integrable_of_hasCompactSupport hhs
    have hui : Integrable u μ := L1.integrable_coeFn u
    let w : G → ℂ := groupConvolution μ u h
    have hw₁ : Integrable w μ := hui.groupConvolution hhi
    obtain ⟨C, hC0, hh_le⟩ := exists_bound_of_hasCompactSupport hhc hhs
    let M : ℝ := C * ∫ g, ‖u g‖ ∂μ
    have hw_le : ∀ x, ‖w x‖ ≤ M := fun x ↦ by
      calc ‖w x‖ = ‖∫ g, u g * h (g⁻¹ * x) ∂μ‖ := by dsimp only [w]; rw [groupConvolution_apply]
        _ ≤ ∫ g, C * ‖u g‖ ∂μ :=
            norm_integral_le_of_norm_le (hui.norm.const_mul C) (.of_forall fun g ↦ by
              rw [norm_mul, mul_comm C]
              exact mul_le_mul_of_nonneg_left (hh_le _) (norm_nonneg _))
        _ = M := integral_const_mul C _
    have hw₂ : MemLp w 2 μ := by
      refine (memLp_two_iff_integrable_sq_norm hw₁.aestronglyMeasurable).mpr ?_
      refine (hw₁.norm.const_mul M).mono' (hw₁.aestronglyMeasurable.norm.pow 2)
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (hw_le x) (norm_nonneg _)
    have hw_ft0 : ∀ χ : PontryaginDual G, fourierTransform μ w χ = 0 := fun χ ↦ by
      rw [hui.fourierTransform_groupConvolution hhi χ]
      have huχ : fourierTransform μ u χ = 0 := by
        simpa [Lp.fourierTransformCLM_apply] using DFunLike.congr_fun hu χ
      rw [huχ, zero_mul]
    have hint_sq0 : ∫ g, ‖w g‖ ^ 2 ∂μ = 0 := by
      rw [← hw₁.integral_norm_sq_fourierTransform hw₂]
      simp_rw [hw_ft0]
      simp
    have hw_ae0 : w =ᵐ[μ] 0 := by
      have hsq_ae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        ((memLp_two_iff_integrable_sq_norm hw₁.aestronglyMeasurable).mp hw₂)).mp hint_sq0
      filter_upwards [hsq_ae] with x hx
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    rw [Lp.convolutionL_comm]
    refine Lp.ext ?_
    have hae := hui.convolutionL_toL1_ae_eq_groupConvolution hhi
    rw [hui.toL1_coeFn u] at hae
    exact hae.trans (hw_ae0.trans (Lp.coeFn_zero ℂ 1 μ).symm)
  have hnorm_le : ∀ ε > 0, ‖u‖ ≤ ε := by
    intro ε hε
    have hcont : Continuous (fun y : G ↦ ‖Lp.leftTranslation μ 1 ℂ y u - u‖) :=
      ((Lp.continuous_leftTranslation_apply (𝕜 := ℂ) (E := ℂ) ENNReal.one_ne_top u).sub
        continuous_const).norm
    let U : Set G := {y : G | ‖Lp.leftTranslation μ 1 ℂ y u - u‖ < ε}
    have hU : U ∈ 𝓝 (1 : G) :=
      (isOpen_lt hcont continuous_const).mem_nhds (by simpa [U] using hε)
    obtain ⟨φ, hφ0, hφU, hφ1⟩ := TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ hU
    let h : G → ℂ := fun y ↦ (φ y : ℂ)
    have hhc : Continuous h := Complex.continuous_ofReal.comp φ.continuous
    have hhs : HasCompactSupport h := φ.hasCompactSupport.comp_left Complex.ofReal_zero
    have hhi : Integrable h μ := hhc.integrable_of_hasCompactSupport hhs
    have hφi : Integrable (φ : G → ℝ) μ :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have hint_h : ∫ y, h y ∂μ = 1 := by
      have hreal : (∫ y, h y ∂μ) = ((∫ y, φ y ∂μ : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hφi
      rw [hreal, hφ1, Complex.ofReal_one]
    have hdiff : Lp.convolutionL μ 1 ENNReal.one_ne_top (hhi.toL1 h) u - u =
        ∫ y, h y • (Lp.leftTranslation μ 1 ℂ y u - u) ∂μ := by
      rw [Lp.convolutionL_toL1 hhi u]
      have hu_int : u = ∫ y, h y • u ∂μ := by rw [integral_smul_const, hint_h, one_smul]
      conv_lhs => rhs; rw [hu_int]
      rw [← integral_sub (Lp.integrable_smul_leftTranslation ENNReal.one_ne_top hhi u)
        (hhi.smul_const u)]
      exact integral_congr_ae (.of_forall fun y ↦ (smul_sub (h y) _ _).symm)
    calc ‖u‖ = ‖Lp.convolutionL μ 1 ENNReal.one_ne_top (hhi.toL1 h) u - u‖ := by
          rw [hconv_zero h hhc hhs, zero_sub, norm_neg]
      _ = ‖∫ y, h y • (Lp.leftTranslation μ 1 ℂ y u - u) ∂μ‖ := by rw [hdiff]
      _ ≤ ∫ y, φ y * ε ∂μ :=
          norm_integral_le_of_norm_le (hφi.mul_const ε) (.of_forall fun y ↦ by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hφ0 y)]
            by_cases hy : y ∈ U
            · exact mul_le_mul_of_nonneg_left (le_of_lt hy) (hφ0 y)
            · have hy0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hφU hm)
              simp [hy0])
      _ = (∫ y, φ y ∂μ) * ε := integral_mul_const ε _
      _ = ε := by rw [hφ1, one_mul]
  exact norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
    linarith [hnorm_le ε hε]) (norm_nonneg u))

/-- If `f ∈ L¹(G, μ)` has identically zero Fourier transform, then `f =ᵐ[μ] 0`. -/
theorem Integrable.ae_eq_zero_of_fourierTransform_eq_zero
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ) (h : ∀ χ : PontryaginDual G, fourierTransform μ f χ = 0) :
    f =ᵐ[μ] 0 := by
  have hclm : Lp.fourierTransformCLM μ (hf.toL1 f) = 0 := by
    ext χ
    rw [Lp.fourierTransformCLM_toL1, Integrable.fourierTransformC0_apply]
    exact h χ
  have h0 : hf.toL1 f = 0 := Lp.fourierTransformCLM_injective μ (hclm.trans (map_zero _).symm)
  exact hf.coeFn_toL1.symm.trans (h0 ▸ Lp.coeFn_zero ℂ 1 μ)

/-- Two integrable functions on `G` with the same Fourier transform are equal `μ`-almost
everywhere. -/
theorem Integrable.ae_eq_of_fourierTransform_eq
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f₁ f₂ : G → ℂ} (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ)
    (h : ∀ χ : PontryaginDual G, fourierTransform μ f₁ χ = fourierTransform μ f₂ χ) :
    f₁ =ᵐ[μ] f₂ := by
  have hsub : (f₁ - f₂) =ᵐ[μ] 0 :=
    (hf₁.sub hf₂).ae_eq_zero_of_fourierTransform_eq_zero fun χ ↦ by
      change fourierTransform μ (fun g ↦ f₁ g - f₂ g) χ = 0
      rw [fourierTransform_sub hf₁ hf₂ χ, h χ, sub_self]
  filter_upwards [hsub] with g hg
  exact sub_eq_zero.mp hg

end L1Injectivity

/-! ### Section 6: Full Fourier inversion theorem -/

section FourierInversionContinuity

variable {G : Type*} [Monoid G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- For any integrable function `k` on `PontryaginDual G` with respect to a regular measure `ν`,
the dual Fourier transform evaluated along `PontryaginDual.eval G` is continuous on `G`. -/
theorem Integrable.continuous_fourierTransform_eval {ν : Measure (PontryaginDual G)} [ν.Regular]
    {k : PontryaginDual G → ℂ} (hk : Integrable k ν) :
    Continuous (fun x : G ↦ fourierTransform ν k (PontryaginDual.eval G x)) :=
  (continuous_fourierTransform hk).comp (map_continuous (PontryaginDual.eval G))

end FourierInversionContinuity

section FourierInversionContinuityInv

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
  [WeaklyLocallyCompactSpace G] [MeasurableSpace (PontryaginDual G)]
  [BorelSpace (PontryaginDual G)]

/-- For any integrable function `k` on `PontryaginDual G` with respect to a regular measure `ν`,
the dual Fourier transform evaluated at `PontryaginDual.eval G x⁻¹` is continuous in `x : G`. -/
theorem Integrable.continuous_fourierTransform_eval_inv {ν : Measure (PontryaginDual G)}
    [ν.Regular] {k : PontryaginDual G → ℂ} (hk : Integrable k ν) :
    Continuous (fun x : G ↦ fourierTransform ν k (PontryaginDual.eval G x⁻¹)) :=
  hk.continuous_fourierTransform_eval.comp continuous_inv

end FourierInversionContinuityInv

section PeakApprox

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]

private theorem exists_peak_groupConvolution_norm_sub_le (μ : Measure G) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {ψ : G → ℂ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ)
    {W : Set G} (hWc : IsCompact W) (hW1 : W ∈ 𝓝 (1 : G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₁ : G → ℂ, Continuous h₁ ∧ HasCompactSupport h₁ ∧ tsupport h₁ ⊆ W ∧
      ∀ y : G, ‖groupConvolution μ h₁ ψ y - ψ y‖ ≤ ε := by
  set K₁ : Set G := W * tsupport ψ
  let Φ : G × G → ℝ := fun p ↦ ‖ψ (p.1⁻¹ * p.2) - ψ p.2‖
  have hopen : IsOpen {p : G × G | Φ p < ε} :=
    isOpen_lt (((hψc.comp (continuous_fst.inv.mul continuous_snd)).sub
      (hψc.comp continuous_snd)).norm) continuous_const
  obtain ⟨U₁, U₂, hU₁o, -, h1U₁, hK₁U₂, hU₁₂⟩ :=
    generalized_tube_lemma (s := ({1} : Set G)) isCompact_singleton (hWc.mul hψs) hopen
      fun p hp ↦ by
        have h1 : p.1 = 1 := mem_singleton_iff.mp hp.1
        change Φ p < ε; simp [Φ, h1, hε]
  set U : Set G := U₁ ∩ W
  have hU_bound : ∀ t ∈ U, ∀ y : G, ‖ψ (t⁻¹ * y) - ψ y‖ ≤ ε := fun t ht y ↦ by
    by_cases hy : y ∈ K₁
    · exact (show Φ (t, y) < ε from hU₁₂ ⟨ht.1, hK₁U₂ hy⟩).le
    · have hy0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        hy ⟨1, mem_of_mem_nhds hW1, y, hm, one_mul y⟩
      have hty0 : ψ (t⁻¹ * y) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        hy ⟨t, ht.2, t⁻¹ * y, hm, mul_inv_cancel_left t y⟩
      simp [hy0, hty0, hε.le]
  obtain ⟨α, hα0, hαU, hα1⟩ := TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ
    (inter_mem (hU₁o.mem_nhds (h1U₁ (mem_singleton 1))) hW1)
  let h₁ : G → ℂ := fun t ↦ (α t : ℂ)
  have hh₁c : Continuous h₁ := Complex.continuous_ofReal.comp α.continuous
  have hh₁s : HasCompactSupport h₁ := α.hasCompactSupport.comp_left Complex.ofReal_zero
  have hh₁W : tsupport h₁ ⊆ W :=
    (tsupport_comp_subset Complex.ofReal_zero (α : G → ℝ)).trans (hαU.trans Set.inter_subset_right)
  refine ⟨h₁, hh₁c, hh₁s, hh₁W, fun y ↦ ?_⟩
  have hαi : Integrable (α : G → ℝ) μ :=
    α.continuous.integrable_of_hasCompactSupport α.hasCompactSupport
  have hint_h₁ : ∫ t, h₁ t ∂μ = 1 := by
    have hreal : (∫ t, h₁ t ∂μ) = ((∫ t, α t ∂μ : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hαi
    rw [hreal, hα1, Complex.ofReal_one]
  have hdiff : groupConvolution μ h₁ ψ y - ψ y = ∫ t, h₁ t * (ψ (t⁻¹ * y) - ψ y) ∂μ := by
    have hconv_i : Integrable (fun t ↦ h₁ t * ψ (t⁻¹ * y)) μ :=
      (hh₁c.mul (hψc.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        hh₁s.mul_right
    rw [groupConvolution_apply]
    calc (∫ t, h₁ t * ψ (t⁻¹ * y) ∂μ) - ψ y
        = (∫ t, h₁ t * ψ (t⁻¹ * y) ∂μ) - ∫ t, h₁ t * ψ y ∂μ := by
          rw [integral_mul_const, hint_h₁, one_mul]
      _ = ∫ t, (h₁ t * ψ (t⁻¹ * y) - h₁ t * ψ y) ∂μ :=
          (integral_sub hconv_i ((hh₁c.integrable_of_hasCompactSupport hh₁s).mul_const (ψ y))).symm
      _ = ∫ t, h₁ t * (ψ (t⁻¹ * y) - ψ y) ∂μ := by congr 1 with t; ring
  rw [hdiff]
  calc ‖∫ t, h₁ t * (ψ (t⁻¹ * y) - ψ y) ∂μ‖
      ≤ ∫ t, α t * ε ∂μ :=
        norm_integral_le_of_norm_le (hαi.mul_const ε) (.of_forall fun t ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα0 t)]
          by_cases ht : t ∈ U
          · exact mul_le_mul_of_nonneg_left (hU_bound t ht y) (hα0 t)
          · have ht0 : α t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hαU hm)
            simp [ht0])
    _ = (∫ t, α t ∂μ) * ε := integral_mul_const ε _
    _ = ε := by rw [hα1, one_mul]

end PeakApprox

section FourierInversion

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

private lemma integral_mul_sub_fourierInversion_eq_zero
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ)
    (hf_hat : Integrable (fourierTransform μ f) (plancherelMeasure μ))
    {φ : G → ℂ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    ∫ x, φ x * (f x -
      fourierTransform (plancherelMeasure μ) (fourierTransform μ f) (PontryaginDual.eval G x⁻¹))
      ∂μ = 0 := by
  let g : G → ℂ := fun x ↦
    fourierTransform (plancherelMeasure μ) (fourierTransform μ f) (PontryaginDual.eval G x⁻¹)
  have hg_cont : Continuous g := hf_hat.continuous_fourierTransform_eval_inv
  have hfg_loc : LocallyIntegrable (fun x ↦ f x - g x) μ :=
    hf.locallyIntegrable.sub hg_cont.locallyIntegrable
  have hconv_orth : ∀ (h₁ h₂ : G → ℂ), Continuous h₁ → HasCompactSupport h₁ →
      Continuous h₂ → HasCompactSupport h₂ →
      ∫ x, groupConvolution μ h₁ h₂ x⁻¹ * (f x - g x) ∂μ = 0 := by
    intro h₁ h₂ hh₁c hh₁s hh₂c hh₂s
    let k : G → ℂ := groupConvolution μ h₁ h₂
    have hkc : Continuous k := continuous_groupConvolution_of_hasCompactSupport hh₁c hh₁s hh₂c
    have hks : HasCompactSupport k := hasCompactSupport_groupConvolution hh₁s hh₂s
    have hkinvc : Continuous (fun x ↦ k x⁻¹) := hkc.comp continuous_inv
    have hkinvs : HasCompactSupport (fun x ↦ k x⁻¹) := hks.comp_homeomorph (Homeomorph.inv G)
    have hkinvi : Integrable (fun x ↦ k x⁻¹) μ := hkinvc.integrable_of_hasCompactSupport hkinvs
    have hk_hat : Integrable (fourierTransform μ k) (plancherelMeasure μ) :=
      integrable_fourierTransform_groupConvolution μ hh₁c hh₁s hh₂c hh₂s
    have hk_inv_eq : ∀ x : G,
        k x⁻¹ = ∫ χ, fourierTransform μ k χ * (χ x : ℂ) ∂(plancherelMeasure μ) := fun x ↦ by
      dsimp only [k]
      rw [groupConvolution_eq_integral_plancherel μ hh₁c hh₁s hh₂c hh₂s x⁻¹]
      exact integral_congr_ae (.of_forall fun χ ↦ by simp [mul_comm])
    have hf_pair : ∫ x, k x⁻¹ * f x ∂μ =
        ∫ χ, fourierTransform μ k χ * fourierTransform μ f χ ∂(plancherelMeasure μ) := by
      rw [integral_fourierTransform_mul_eq_integral_mul_fourierTransform hf hk_hat]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [← hk_inv_eq x, mul_comm])
    have hg_pair : ∫ x, k x⁻¹ * g x ∂μ =
        ∫ χ, fourierTransform μ k χ * fourierTransform μ f χ ∂(plancherelMeasure μ) := by
      have hswap := integral_fourierTransform_mul_eq_integral_mul_fourierTransform_inv hkinvi hf_hat
      have hlhs : ∫ χ, fourierTransform μ f χ * fourierTransform μ (fun x ↦ k x⁻¹) χ⁻¹
            ∂(plancherelMeasure μ) =
          ∫ χ, fourierTransform μ k χ * fourierTransform μ f χ ∂(plancherelMeasure μ) :=
        integral_congr_ae (.of_forall fun χ ↦ by
          dsimp only; rw [fourierTransform_inv μ k χ⁻¹, inv_inv, mul_comm])
      rw [← hlhs, hswap]; rfl
    have hkf_int : Integrable (fun x ↦ k x⁻¹ * f x) μ := by
      simpa only [smul_eq_mul] using
        hf.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hkinvc hkinvs
    have hkg_int : Integrable (fun x ↦ k x⁻¹ * g x) μ :=
      (hkinvc.mul hg_cont).integrable_of_hasCompactSupport hkinvs.mul_right
    have hrew : (fun x ↦ k x⁻¹ * (f x - g x)) = fun x ↦ k x⁻¹ * f x - k x⁻¹ * g x :=
      funext fun x ↦ mul_sub _ _ _
    change ∫ x, k x⁻¹ * (f x - g x) ∂μ = 0
    rw [hrew, integral_sub hkf_int hkg_int, hf_pair, hg_pair, sub_self]
  let ψ : G → ℂ := fun y ↦ φ y⁻¹
  have hψc : Continuous ψ := hφc.comp continuous_inv
  have hψs : HasCompactSupport ψ := hφs.comp_homeomorph (Homeomorph.inv G)
  obtain ⟨W, hWc, hW1⟩ := exists_compact_mem_nhds (1 : G)
  set K₀ : Set G := (W * tsupport ψ)⁻¹
  have hK₀c : IsCompact K₀ := (hWc.mul hψs).inv
  have hφK₀ : tsupport φ ⊆ K₀ := fun x hx ↦ by
    have hx' : x⁻¹ ∈ tsupport ψ :=
      (tsupport_comp_eq_preimage φ (Homeomorph.inv G)).symm.subset (by simpa using hx)
    exact Set.mem_inv.mpr ⟨1, mem_of_mem_nhds hW1, x⁻¹, hx', one_mul x⁻¹⟩
  have hfg_K₀ : IntegrableOn (fun x ↦ f x - g x) K₀ μ := hfg_loc.integrableOn_isCompact hK₀c
  change ∫ x, φ x * (f x - g x) ∂μ = 0
  refine eq_zero_of_norm_le_mul_pos (I := ∫ x in K₀, ‖f x - g x‖ ∂μ)
    (integral_nonneg fun _ ↦ norm_nonneg _) fun ε hε ↦ ?_
  obtain ⟨h₁, hh₁c, hh₁s, hh₁W, hbound⟩ :=
    exists_peak_groupConvolution_norm_sub_le μ hψc hψs hWc hW1 hε
  let k : G → ℂ := groupConvolution μ h₁ ψ
  have hkc : Continuous k := continuous_groupConvolution_of_hasCompactSupport hh₁c hh₁s hψc
  have hks : HasCompactSupport k := hasCompactSupport_groupConvolution hh₁s hψs
  have hkinvc : Continuous (fun x ↦ k x⁻¹) := hkc.comp continuous_inv
  have hkinvs : HasCompactSupport (fun x ↦ k x⁻¹) := hks.comp_homeomorph (Homeomorph.inv G)
  have hφ_int : Integrable (fun x ↦ φ x * (f x - g x)) μ := by
    simpa only [smul_eq_mul] using hfg_loc.integrable_smul_left_of_hasCompactSupport hφc hφs
  have hk_int : Integrable (fun x ↦ k x⁻¹ * (f x - g x)) μ := by
    simpa only [smul_eq_mul] using
      hfg_loc.integrable_smul_left_of_hasCompactSupport hkinvc hkinvs
  have hsub : ∫ x, φ x * (f x - g x) ∂μ = ∫ x, (φ x - k x⁻¹) * (f x - g x) ∂μ := by
    rw [← sub_zero (∫ x, φ x * (f x - g x) ∂μ), ← hconv_orth h₁ ψ hh₁c hh₁s hψc hψs,
      ← integral_sub hφ_int hk_int]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  have hcompl : ∀ x ∉ K₀, (φ x - k x⁻¹) * (f x - g x) = 0 := fun x hx ↦ by
    have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφK₀ hm)
    have hk0 : k x⁻¹ = 0 := by
      dsimp only [k]
      rw [groupConvolution_apply]
      have h0 : ∀ t, h₁ t * ψ (t⁻¹ * x⁻¹) = 0 := fun t ↦ by
        by_cases ht : t ∈ tsupport h₁
        · have htx : t⁻¹ * x⁻¹ ∉ tsupport ψ := fun hm ↦
            hx (Set.mem_inv.mpr ⟨t, hh₁W ht, t⁻¹ * x⁻¹, hm, mul_inv_cancel_left t x⁻¹⟩)
          rw [image_eq_zero_of_notMem_tsupport htx, mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
      simp [h0]
    simp [hφ0, hk0]
  rw [hsub, ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  calc ‖∫ x in K₀, (φ x - k x⁻¹) * (f x - g x) ∂μ‖
      ≤ ∫ x in K₀, ε * ‖f x - g x‖ ∂μ :=
        norm_integral_le_of_norm_le (hfg_K₀.norm.const_mul ε) (.of_forall fun x ↦ by
          rw [norm_mul]
          have hεx : ‖φ x - k x⁻¹‖ ≤ ε := by
            have hψx : ψ x⁻¹ = φ x := by simp [ψ]
            rw [norm_sub_rev, ← hψx]
            exact hbound x⁻¹
          exact mul_le_mul_of_nonneg_right hεx (norm_nonneg _))
    _ = ε * ∫ x in K₀, ‖f x - g x‖ ∂μ := integral_const_mul ε _

/-- **Full Fourier inversion theorem (a.e. form)**: for `f ∈ L¹(G, μ)` whose Fourier transform is
integrable with respect to `plancherelMeasure μ`, `f` agrees `μ`-almost everywhere with the inverse
Fourier transform `x ↦ fourierTransform (plancherelMeasure μ) (fourierTransform μ f)
(PontryaginDual.eval G x⁻¹)`. -/
theorem Integrable.fourierInversion_ae {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ)
    (hf_hat : Integrable (fourierTransform μ f) (plancherelMeasure μ)) :
    f =ᵐ[μ] fun x ↦
      fourierTransform (plancherelMeasure μ) (fourierTransform μ f)
        (PontryaginDual.eval G x⁻¹) := by
  let g : G → ℂ := fun x ↦
    fourierTransform (plancherelMeasure μ) (fourierTransform μ f) (PontryaginDual.eval G x⁻¹)
  have hg_cont : Continuous g := hf_hat.continuous_fourierTransform_eval_inv
  have hfg_loc : LocallyIntegrable (fun x ↦ f x - g x) μ :=
    hf.locallyIntegrable.sub hg_cont.locallyIntegrable
  have hcc_orth : ∀ φ : G → ℂ, Continuous φ → HasCompactSupport φ →
      ∫ x, φ x * (f x - g x) ∂μ = 0 := fun _ hφc hφs ↦
    integral_mul_sub_fourierInversion_eq_zero hf hf_hat hφc hφs
  obtain ⟨H, hH_sigma, hfH⟩ := hf.exists_openSubgroup_isSigmaCompact_ae_eq_zero
  have hgH : ∀ x ∈ (H : Set G)ᶜ, g x = 0 := by
    intro x hx
    obtain ⟨K, hK_nhds, hK_sub, hKc⟩ :=
      local_compact_nhds (H.isClosed.isOpen_compl.mem_nhds hx)
    have hfg_K : (fun y ↦ f y - g y) =ᵐ[μ.restrict K] 0 :=
      ae_restrict_eq_zero_of_forall_integral_mul_eq_zero hfg_loc hcc_orth hKc
    have hf_K : f =ᵐ[μ.restrict K] 0 := ae_restrict_of_ae_restrict_of_subset hK_sub hfH
    have hg_K : g =ᵐ[μ.restrict K] 0 := by
      filter_upwards [hfg_K, hf_K] with y h1 h2
      have h1' : f y - g y = 0 := h1
      have h2' : f y = 0 := h2
      simpa [h2'] using h1'
    have hg_intK : g =ᵐ[μ.restrict (interior K)] 0 :=
      ae_restrict_of_ae_restrict_of_subset interior_subset hg_K
    by_contra hgx
    have hU_open : IsOpen (interior K ∩ {y | g y ≠ 0}) :=
      isOpen_interior.inter (isOpen_ne_fun hg_cont continuous_const)
    have hU_ne : (interior K ∩ {y | g y ≠ 0}).Nonempty :=
      ⟨x, mem_interior_iff_mem_nhds.mpr hK_nhds, hgx⟩
    have hU_pos : μ (interior K ∩ {y | g y ≠ 0}) ≠ 0 := hU_open.measure_ne_zero μ hU_ne
    have hU_zero : μ (interior K ∩ {y | g y ≠ 0}) = 0 := by
      have h1 : μ.restrict (interior K) {y | g y ≠ 0} = 0 := by
        rw [EventuallyEq, ae_iff] at hg_intK
        exact hg_intK
      rwa [Measure.restrict_apply' isOpen_interior.measurableSet, Set.inter_comm] at h1
    exact hU_pos hU_zero
  have hfg_compl : (fun x ↦ f x - g x) =ᵐ[μ.restrict (H : Set G)ᶜ] 0 := by
    have hg_compl : g =ᵐ[μ.restrict (H : Set G)ᶜ] 0 :=
      (ae_restrict_iff' H.isClosed.isOpen_compl.measurableSet).mpr (.of_forall hgH)
    filter_upwards [hfH, hg_compl] with x hfx hgx
    simp [hfx, hgx]
  have hdiff : (fun x ↦ f x - g x) =ᵐ[μ] 0 :=
    ae_eq_zero_of_forall_integral_mul_eq_zero_of_isSigmaCompact_support hfg_loc hH_sigma hfg_compl
      hcc_orth
  filter_upwards [hdiff] with x hx
  exact sub_eq_zero.mp hx

/-- **Full Fourier inversion theorem (inverted a.e. form)**: for `f ∈ L¹(G, μ)` with integrable
Fourier transform, `x ↦ f x⁻¹` agrees `μ`-almost everywhere with
`x ↦ fourierTransform (plancherelMeasure μ) (fourierTransform μ f) (PontryaginDual.eval G x)`. -/
theorem Integrable.fourierInversion_inv_ae {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ)
    (hf_hat : Integrable (fourierTransform μ f) (plancherelMeasure μ)) :
    (fun x ↦ f x⁻¹) =ᵐ[μ] fun x ↦
      fourierTransform (plancherelMeasure μ) (fourierTransform μ f) (PontryaginDual.eval G x) := by
  filter_upwards [(Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp
    (hf.fourierInversion_ae hf_hat)] with x hx
  simpa using hx

/-- **Pointwise Fourier inversion theorem for continuous functions**: if `f : G → ℂ` is continuous
and integrable with integrable Fourier transform, then `f x = fourierTransform (plancherelMeasure μ)
(fourierTransform μ f) (PontryaginDual.eval G x⁻¹)` for every `x : G`. -/
theorem Integrable.fourierInversion_of_continuous {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ)
    (hf_hat : Integrable (fourierTransform μ f) (plancherelMeasure μ))
    (hfc : Continuous f) (x : G) :
    f x =
      fourierTransform (plancherelMeasure μ) (fourierTransform μ f)
        (PontryaginDual.eval G x⁻¹) := by
  have heq := (hfc.ae_eq_iff_eq μ hf_hat.continuous_fourierTransform_eval_inv).mp
    (hf.fourierInversion_ae hf_hat)
  exact congrFun heq x

/-- **Pointwise Fourier inversion theorem for continuous functions (inverted form)**: if
`f : G → ℂ` is continuous and integrable with integrable Fourier transform, then
`f x⁻¹ = fourierTransform (plancherelMeasure μ) (fourierTransform μ f) (PontryaginDual.eval G x)`
for every `x : G`. -/
theorem Integrable.fourierInversion_inv_of_continuous {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ)
    (hf_hat : Integrable (fourierTransform μ f) (plancherelMeasure μ))
    (hfc : Continuous f) (x : G) :
    f x⁻¹ =
      fourierTransform (plancherelMeasure μ) (fourierTransform μ f)
        (PontryaginDual.eval G x) := by
  simpa using hf.fourierInversion_of_continuous hf_hat hfc x⁻¹

end FourierInversion

end MeasureTheory
