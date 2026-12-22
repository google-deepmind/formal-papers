module

public import PaperLib.Analysis.Fourier.PontryaginTopology
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
public import TauCeti.MeasureTheory.Function.Lp.LeftTranslation

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Equicontinuity
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Group.Convolution.Support
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# The $L^1$ Fourier Transform on Locally Compact Abelian Groups

This file develops the $L^1$ Fourier transform on an arbitrary Hausdorff locally compact abelian
group $G$ equipped with a regular Haar measure $\mu$ (with no second-countability or
$\sigma$-finiteness hypotheses):

1. Pointwise $L^1$ Fourier transform `MeasureTheory.fourierTransform` using the positive character
   convention $\hat{f}(\chi) = \int_G f(g)\,\chi(g)\,\mathrm{d}\mu(g)$, together with its
   linearity, $L^1$ norm bound, continuity on `PontryaginDual G`, and translation, modulation,
   inversion, and involution identities.
2. Compactness of polar neighborhoods `PontryaginDual.isCompact_polar` via Arzelà–Ascoli, the
   Riemann–Lebesgue lemma `MeasureTheory.Integrable.tendsto_cocompact_fourierTransform`, and the
   contractive $C_0$-valued Fourier transform `MeasureTheory.Lp.fourierTransformCLM`.
3. The convolution theorem `MeasureTheory.Lp.fourierTransformCLM_convolutionL` on `Lp ℂ 1 μ`.
4. The locally compact $C_0$ Stone–Weierstrass theorem
   `ZeroAtInftyContinuousMap.dense_of_starSubalgebra` and density of the Fourier image of
   $C_c(G, \mathbb{C})$ in $C_0(\widehat{G}, \mathbb{C})$
   (`MeasureTheory.dense_fourierTransformC0_compactSupport`).
5. Non-second-countable product measurability lemmas for continuous integrands on locally compact
   Hausdorff products (`MeasureTheory.aestronglyMeasurable_prod_of_continuous_of_sigmaCompact`,
   `MeasureTheory.aestronglyMeasurable_prod_of_continuous_of_isFiniteMeasure`, and
   `MeasureTheory.aestronglyMeasurable_prod_of_continuous_of_sigmaCompact_isFinite`).

## Main declarations

* `MeasureTheory.fourierTransform`: pointwise $L^1$ Fourier transform
  $\int_G f(g)\,\chi(g)\,\mathrm{d}\mu(g)$.
* `MeasureTheory.fourierTransform_eq_l1FourierTransform_inv`,
  `MeasureTheory.continuous_fourierTransform`, `MeasureTheory.fourierTransform_mul_left`,
  `MeasureTheory.fourierTransform_mul_char`, `MeasureTheory.fourierTransform_inv`,
  `MeasureTheory.fourierTransform_conj_inv`.
* `PontryaginDual.isCompact_polar`: compactness of polar sets in the Pontryagin dual.
* `MeasureTheory.Integrable.tendsto_cocompact_fourierTransform`,
  `MeasureTheory.Integrable.fourierTransformC0`, `MeasureTheory.Lp.fourierTransformCLM`:
  Riemann–Lebesgue lemma and the bounded linear map $L^1(G,\mu) \to C_0(\widehat{G}, \mathbb{C})$.
* `MeasureTheory.Lp.fourierTransformCLM_convolutionL`: the $L^1$ convolution theorem.
* `ZeroAtInftyContinuousMap.dense_of_starSubalgebra`,
  `MeasureTheory.dense_fourierTransformC0_compactSupport`: $C_0$ Stone–Weierstrass and density of
  the Fourier image of $C_c(G, \mathbb{C})$.
* `MeasureTheory.aestronglyMeasurable_prod_of_continuous_of_sigmaCompact`,
  `MeasureTheory.aestronglyMeasurable_prod_of_continuous_of_isFiniteMeasure`,
  `MeasureTheory.aestronglyMeasurable_prod_of_continuous_of_sigmaCompact_isFinite`: product
  measurability helpers for Fubini without second countability.

## Source correspondence

Foundation for harmonic analysis on Hausdorff locally compact abelian groups.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped Pointwise ENNReal ZeroAtInfty

/-! ### Section 1: Pointwise $L^1$ Fourier transform -/

namespace MeasureTheory

section PointwiseBasic

variable {G : Type*} [Monoid G] [TopologicalSpace G] [MeasurableSpace G]

/-- The $L^1(G, \mu)$ Fourier transform of `f : G → ℂ` evaluated at `χ : PontryaginDual G`,
defined with the positive character convention $\int_G f(g)\,\chi(g)\,\mathrm{d}\mu(g)$. -/
def fourierTransform (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) : ℂ :=
  ∫ g, f g * (χ g : ℂ) ∂μ

/-- Definitional unfolding of `MeasureTheory.fourierTransform`. -/
theorem fourierTransform_def (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) :
    fourierTransform μ f χ = ∫ g, f g * (χ g : ℂ) ∂μ :=
  rfl

/-- Evaluation formula for `MeasureTheory.fourierTransform`. -/
@[simp, grind =]
theorem fourierTransform_apply (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) :
    fourierTransform μ f χ = ∫ g, f g * (χ g : ℂ) ∂μ :=
  rfl

/-- Multiplication of an integrable function by a continuous character remains integrable. -/
theorem Integrable.mul_char [BorelSpace G] {μ : Measure G} {f : G → ℂ} (hf : Integrable f μ)
    (χ : PontryaginDual G) :
    Integrable (fun g ↦ f g * (χ g : ℂ)) μ := by
  have hcont : Continuous (fun g : G ↦ (χ g : ℂ)) :=
    continuous_subtypeVal.comp (map_continuous χ)
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
  filter_upwards with g
  rw [norm_mul, Circle.norm_coe, mul_one]

/-- The Fourier transform of `0` vanishes identically. -/
theorem fourierTransform_zero (μ : Measure G) (χ : PontryaginDual G) :
    fourierTransform μ 0 χ = 0 := by
  simp

/-- Additivity of the pointwise Fourier transform for integrable functions. -/
theorem fourierTransform_add [BorelSpace G] {μ : Measure G} {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) (χ : PontryaginDual G) :
    fourierTransform μ (fun g ↦ f₁ g + f₂ g) χ =
      fourierTransform μ f₁ χ + fourierTransform μ f₂ χ := by
  rw [fourierTransform_def, fourierTransform_def, fourierTransform_def,
    ← integral_add (hf₁.mul_char χ) (hf₂.mul_char χ)]
  exact integral_congr_ae (.of_forall fun g ↦ by ring)

/-- Subtractivity of the pointwise Fourier transform for integrable functions. -/
theorem fourierTransform_sub [BorelSpace G] {μ : Measure G} {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) (χ : PontryaginDual G) :
    fourierTransform μ (fun g ↦ f₁ g - f₂ g) χ =
      fourierTransform μ f₁ χ - fourierTransform μ f₂ χ := by
  rw [fourierTransform_def, fourierTransform_def, fourierTransform_def,
    ← integral_sub (hf₁.mul_char χ) (hf₂.mul_char χ)]
  exact integral_congr_ae (.of_forall fun g ↦ by ring)

/-- Scalar homogeneity of the pointwise Fourier transform. -/
theorem fourierTransform_smul (μ : Measure G) (c : ℂ) (f : G → ℂ) (χ : PontryaginDual G) :
    fourierTransform μ (fun g ↦ c * f g) χ = c * fourierTransform μ f χ := by
  rw [fourierTransform_def, fourierTransform_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun g ↦ by ring)

/-- Functions equal almost everywhere have identical Fourier transforms. -/
theorem fourierTransform_congr_ae {μ : Measure G} {f₁ f₂ : G → ℂ} (h : f₁ =ᵐ[μ] f₂)
    (χ : PontryaginDual G) :
    fourierTransform μ f₁ χ = fourierTransform μ f₂ χ :=
  integral_congr_ae (h.mono fun g hg ↦ congrArg (· * (χ g : ℂ)) hg)

/-- The $L^1$ norm bound `‖fourierTransform μ f χ‖ ≤ ∫ g, ‖f g‖ ∂μ`. -/
theorem norm_fourierTransform_le (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) :
    ‖fourierTransform μ f χ‖ ≤ ∫ g, ‖f g‖ ∂μ := by
  calc
    ‖fourierTransform μ f χ‖ = ‖∫ g, f g * (χ g : ℂ) ∂μ‖ := rfl
    _ ≤ ∫ g, ‖f g * (χ g : ℂ)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ g, ‖f g‖ ∂μ := by
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      dsimp only
      rw [norm_mul, Circle.norm_coe, mul_one]

/-- Comparison with `PontryaginDual.l1FourierTransform`: the `+χ` convention equals the
`star χ` convention evaluated at `χ⁻¹`. -/
theorem fourierTransform_eq_l1FourierTransform_inv (μ : Measure G) (f : G → ℂ)
    (χ : PontryaginDual G) :
    fourierTransform μ f χ = PontryaginDual.l1FourierTransform μ f χ⁻¹ := by
  rw [fourierTransform_def, PontryaginDual.l1FourierTransform_def]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  have hinv : star ((χ⁻¹ g : Circle) : ℂ) = (χ g : ℂ) := by
    change star (((χ g)⁻¹ : Circle) : ℂ) = (χ g : ℂ)
    rw [Circle.coe_inv_eq_conj, RCLike.star_def, RCLike.conj_conj]
  rw [hinv]

/-- Continuity of `fourierTransform μ f` on `PontryaginDual G` when `G` is Hausdorff and `μ` is
regular. -/
theorem continuous_fourierTransform [T2Space G] [BorelSpace G] {μ : Measure G} [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ) :
    Continuous (fourierTransform μ f) := by
  have heq : fourierTransform μ f = fun χ ↦ PontryaginDual.l1FourierTransform μ f χ⁻¹ :=
    funext (fourierTransform_eq_l1FourierTransform_inv μ f)
  rw [heq]
  exact (PontryaginDual.continuous_l1FourierTransform hf).comp continuous_inv

/-- Modulation of `f` by a character `ψ` translates its Fourier transform by `ψ`. -/
theorem fourierTransform_mul_char (μ : Measure G) (f : G → ℂ) (ψ χ : PontryaginDual G) :
    fourierTransform μ (fun g ↦ f g * (ψ g : ℂ)) χ = fourierTransform μ f (χ * ψ) := by
  rw [fourierTransform_def, fourierTransform_def]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  change f g * (ψ g : ℂ) * (χ g : ℂ) = f g * ((χ g * ψ g : Circle) : ℂ)
  rw [Circle.coe_mul]
  ring

end PointwiseBasic

section PointwiseGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Left translation `g ↦ f (y⁻¹ * g)` multiplies the Fourier transform by `χ y`. -/
theorem fourierTransform_mul_left (μ : Measure G) [μ.IsMulLeftInvariant]
    (f : G → ℂ) (y : G) (χ : PontryaginDual G) :
    fourierTransform μ (fun g ↦ f (y⁻¹ * g)) χ = (χ y : ℂ) * fourierTransform μ f χ := by
  rw [fourierTransform_def, fourierTransform_def, ← integral_const_mul]
  have hchange := MeasureTheory.integral_mul_left_eq_self
    (fun g : G ↦ f (y⁻¹ * g) * (χ g : ℂ)) y (μ := μ)
  rw [← hchange]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  rw [inv_mul_cancel_left, _root_.map_mul, Circle.coe_mul]
  ring

/-- Inversion of the argument inverts the dual character for an inversion-invariant measure. -/
theorem fourierTransform_inv (μ : Measure G) [μ.IsInvInvariant]
    (f : G → ℂ) (χ : PontryaginDual G) :
    fourierTransform μ (fun g ↦ f g⁻¹) χ = fourierTransform μ f χ⁻¹ := by
  rw [fourierTransform_def, fourierTransform_def]
  have hchange := MeasureTheory.integral_inv_eq_self
    (fun g : G ↦ f g⁻¹ * (χ g : ℂ)) μ
  rw [← hchange]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  rw [inv_inv, map_inv]
  rfl

/-- The $L^1$ involution `g ↦ star (f g⁻¹)` corresponds to complex conjugation on the Fourier
transform for an inversion-invariant measure. -/
theorem fourierTransform_conj_inv (μ : Measure G) [μ.IsInvInvariant]
    (f : G → ℂ) (χ : PontryaginDual G) :
    fourierTransform μ (fun g ↦ star (f g⁻¹)) χ = star (fourierTransform μ f χ) := by
  rw [fourierTransform_def, fourierTransform_def]
  have hchange := MeasureTheory.integral_inv_eq_self
    (fun g : G ↦ star (f g⁻¹) * (χ g : ℂ)) μ
  rw [← hchange, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  rw [inv_inv, map_inv, Circle.coe_inv_eq_conj, ← map_mul]

end PointwiseGroup

end MeasureTheory

/-! ### Section 2: Compact polar sets and Riemann–Lebesgue lemma -/

namespace PontryaginDual

section Polar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Auxiliary lemma: every `z : Circle` with `‖(z : ℂ) - 1‖ ≤ 1 / 2` lies in
`Circle.centeredArc (π / 2)`. -/
private theorem mem_centeredArc_pi_div_two_of_norm_sub_one_le {z : Circle}
    (hz : ‖(z : ℂ) - 1‖ ≤ 1 / 2) :
    z ∈ Circle.centeredArc (Real.pi / 2) := by
  rw [Circle.mem_centeredArc (by linarith [Real.pi_pos]), Complex.abs_arg_lt_pi_div_two_iff]
  left
  have hre : |(z : ℂ).re - 1| ≤ 1 / 2 := by
    calc
      |(z : ℂ).re - 1| = |((z : ℂ) - 1).re| := by simp
      _ ≤ ‖(z : ℂ) - 1‖ := Complex.abs_re_le_norm _
      _ ≤ 1 / 2 := hz
  linarith [(abs_le.mp hre).1]

/-- **Compactness of polar sets in `PontryaginDual G`**: for any neighborhood `U ∈ 𝓝 (1 : G)`,
the polar set `{χ : PontryaginDual G | ∀ x ∈ U, ‖(χ x : ℂ) - 1‖ ≤ 1 / 2}` is compact. -/
theorem isCompact_polar {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    IsCompact {χ : PontryaginDual G | ∀ x ∈ U, ‖(χ x : ℂ) - 1‖ ≤ 1 / 2} := by
  let W : Set Circle := {z : Circle | ‖(z : ℂ) - 1‖ ≤ 1 / 2}
  have hW_closed : IsClosed W :=
    isClosed_le (continuous_subtypeVal.sub continuous_const).norm continuous_const
  let V : ℕ → Set Circle := fun n ↦ Circle.centeredArc (Real.pi / 2 ^ (n + 1))
  have hV_iff : ∀ n (z : Circle), z ∈ V n ↔ |Complex.arg z| < Real.pi / 2 ^ (n + 1) :=
    fun n z ↦ Circle.mem_centeredArc (z := z)
      (div_le_self Real.pi_nonneg (one_le_pow₀ one_le_two))
  have hV_step : ∀ {n : ℕ} {z : Circle}, z ∈ V n → z * z ∈ V n → z ∈ V (n + 1) := by
    intro n z h1 h2
    rw [hV_iff] at h1 h2 ⊢
    rwa [Circle.coe_mul, Complex.arg_mul z.coe_ne_zero z.coe_ne_zero,
      ← two_mul, abs_mul, abs_two, ← lt_div_iff₀' two_pos, div_div, ← pow_succ] at h2
    apply Set.Ioo_subset_Ioc_self
    rw [← two_mul, Set.mem_Ioo, ← abs_lt, abs_mul, abs_two, ← lt_div_iff₀' two_pos]
    refine h1.trans_le ?_
    gcongr
    exact le_self_pow₀ one_le_two n.succ_ne_zero
  have hV_basis : (𝓝 (1 : Circle)).HasBasis (fun _ ↦ True) V := by
    simpa [V] using Circle.hasBasis_centeredArc_div_two_pow
  let Un_aux : ℕ → {S : Set G | S ∈ 𝓝 (1 : G)} :=
    Nat.rec ⟨U, hU⟩ fun _ S ↦
      let h := exists_closed_nhds_one_inv_eq_mul_subset S.property
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  let Un : ℕ → Set G := fun n ↦ (Un_aux n).val
  have hUn1 : ∀ n, Un n ∈ 𝓝 (1 : G) := fun n ↦ (Un_aux n).property
  have hUn2 : ∀ n, Un (n + 1) * Un (n + 1) ⊆ Un n :=
    fun n ↦ (Classical.choose_spec (exists_closed_nhds_one_inv_eq_mul_subset
        (Un_aux n).property)).2.2.2
  have hUn3 : ∀ n, Un (n + 1) ⊆ Un n :=
    fun n x hx ↦ hUn2 n (mul_one x ▸ Set.mul_mem_mul hx (mem_of_mem_nhds (hUn1 (n + 1))))
  have hUn4 : ∀ f : G →* Circle, Set.MapsTo f U W → ∀ n, Set.MapsTo f (Un n) (V n) := by
    intro f hf n
    induction n with
    | zero =>
      intro x hx
      simpa [V] using mem_centeredArc_pi_div_two_of_norm_sub_one_le (hf hx)
    | succ n ih =>
      exact fun x hx ↦ hV_step (ih (hUn3 n hx))
        (_root_.map_mul f x x ▸ ih (hUn2 n (Set.mul_mem_mul hx hx)))
  let S1 : Set (G →* Circle) := {f | Set.MapsTo f U W}
  let S2 : Set (PontryaginDual G) := {χ | ∀ x ∈ U, ‖(χ x : ℂ) - 1‖ ≤ 1 / 2}
  let S3 : Set C(G, Circle) := ContinuousMonoidHom.toContinuousMap '' S2
  let S4 : Set (G → Circle) := (fun f : C(G, Circle) ↦ (f : G → Circle)) '' S3
  have hequi1 : EquicontinuousAt (fun f : S1 ↦ (f.val : G → Circle)) 1 := by
    rw [hV_basis.uniformity_of_nhds_one.equicontinuousAt_iff_right]
    refine fun n _ ↦ Filter.eventually_iff_exists_mem.mpr ⟨Un n, hUn1 n, fun x hx ⟨f, hf⟩ ↦ ?_⟩
    change f x / f 1 ∈ V n
    rw [_root_.map_one, div_one]
    exact hUn4 f hf n hx
  have hequi_all : Equicontinuous (fun f : S1 ↦ (f.val : G → Circle)) :=
    equicontinuous_of_equicontinuousAt_one _ hequi1
  have hS4_eq : S4 = (fun f : G →* Circle ↦ (f : G → Circle)) '' S1 := by
    ext g
    constructor
    · rintro ⟨-, ⟨χ, hχ, rfl⟩, rfl⟩
      exact ⟨χ.toMonoidHom, hχ, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      let χ : PontryaginDual G := ⟨f, hequi_all.continuous ⟨f, hf⟩⟩
      exact ⟨χ.toContinuousMap, ⟨χ, hf, rfl⟩, rfl⟩
  have hequi3 : Equicontinuous (fun f : S3 ↦ (f.val : G → Circle)) := by
    rw [equicontinuous_iff_range, ← Set.image_eq_range] at hequi_all ⊢
    rwa [← hS4_eq] at hequi_all
  have hS4_pi : S4 = Set.pi U (fun _ ↦ W) ∩ Set.range (fun f : G →* Circle ↦ (f : G → Circle)) := by
    rw [hS4_eq]
    ext g
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_pi, Set.mem_range, S1, Set.mem_ofPred_eq]
    exact ⟨fun ⟨f, hf, hfg⟩ ↦ hfg ▸ ⟨hf, f, rfl⟩, fun ⟨hg, f, hfg⟩ ↦ ⟨f, hfg ▸ hg, hfg⟩⟩
  have hS4_closed : IsClosed S4 :=
    hS4_pi ▸ (isClosed_set_pi fun _ _ ↦ hW_closed).inter (MonoidHom.isClosed_range_coe G Circle)
  have hS3_compact : IsCompact S3 :=
    ArzelaAscoli.isCompact_of_equicontinuous S3 hS4_closed.isCompact hequi3
  exact (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).isCompact_iff.mpr hS3_compact

end Polar

end PontryaginDual

namespace MeasureTheory

section RiemannLebesgue

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- **Riemann–Lebesgue Lemma**: for an integrable function `f : G → ℂ` on a locally compact abelian
group with regular Haar measure `μ`, its Fourier transform vanishes at infinity on
`PontryaginDual G`. -/
theorem Integrable.tendsto_cocompact_fourierTransform {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] {f : G → ℂ} (hf : Integrable f μ) :
    Tendsto (fourierTransform μ f) (cocompact (PontryaginDual G)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : Continuous (fun y : G ↦ Lp.leftTranslation μ 1 ℂ y (hf.toL1 f)) :=
    Lp.continuous_leftTranslation_apply (E := ℂ) ENNReal.one_ne_top (hf.toL1 f)
  have hnhds : {y : G | ‖Lp.leftTranslation μ 1 ℂ y (hf.toL1 f) - hf.toL1 f‖ < ε / 2} ∈
      𝓝 (1 : G) := by
    have hcont' : Continuous (fun y : G ↦ ‖Lp.leftTranslation μ 1 ℂ y (hf.toL1 f) - hf.toL1 f‖) :=
      (hcont.sub continuous_const).norm
    have h1 : ‖Lp.leftTranslation μ 1 ℂ (1 : G) (hf.toL1 f) - hf.toL1 f‖ < ε / 2 := by
      simp [half_pos hε]
    exact hcont'.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds h1)
  let K : Set (PontryaginDual G) :=
    {χ : PontryaginDual G |
      ∀ y ∈ {y : G | ‖Lp.leftTranslation μ 1 ℂ y (hf.toL1 f) - hf.toL1 f‖ < ε / 2},
        ‖(χ y : ℂ) - 1‖ ≤ 1 / 2}
  have hK_comp : IsCompact K := PontryaginDual.isCompact_polar hnhds
  refine Filter.mem_of_superset (Filter.mem_cocompact.mpr ⟨K, hK_comp, Subset.rfl⟩) ?_
  intro χ hχK
  change dist (fourierTransform μ f χ) 0 < ε
  rw [dist_zero_right]
  by_contra hge
  push Not at hge
  apply hχK
  intro y hy
  have hnorm_eq : ‖Lp.leftTranslation μ 1 ℂ y (hf.toL1 f) - hf.toL1 f‖ =
      ∫ g, ‖f (y⁻¹ * g) - f g‖ ∂μ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Lp.leftTranslation μ 1 ℂ y (hf.toL1 f)) (hf.toL1 f),
      Lp.coeFn_leftTranslation (𝕜 := ℂ) y (hf.toL1 f),
      (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae hf.coeFn_toL1,
      hf.coeFn_toL1] with g hsub hL hfy hfg
    rw [hsub, Pi.sub_apply, hL, hfy, hfg]
  have htrans_int : Integrable (fun g ↦ f (y⁻¹ * g)) μ := by
    refine (L1.integrable_coeFn (Lp.leftTranslation μ 1 ℂ y (hf.toL1 f))).congr ?_
    filter_upwards [Lp.coeFn_leftTranslation (𝕜 := ℂ) y (hf.toL1 f),
      (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae hf.coeFn_toL1] with g hL hfy
    exact hL.trans hfy
  have hmul_eq : ((χ y : ℂ) - 1) * fourierTransform μ f χ =
      fourierTransform μ (fun g ↦ f (y⁻¹ * g) - f g) χ := by
    rw [fourierTransform_sub htrans_int hf, fourierTransform_mul_left]
    ring
  have hprod : ‖(χ y : ℂ) - 1‖ * ‖fourierTransform μ f χ‖ < ε / 2 := by
    calc
      ‖(χ y : ℂ) - 1‖ * ‖fourierTransform μ f χ‖
          = ‖fourierTransform μ (fun g ↦ f (y⁻¹ * g) - f g) χ‖ := by rw [← norm_mul, hmul_eq]
      _ ≤ ∫ g, ‖f (y⁻¹ * g) - f g‖ ∂μ := norm_fourierTransform_le μ _ χ
      _ = ‖Lp.leftTranslation μ 1 ℂ y (hf.toL1 f) - hf.toL1 f‖ := hnorm_eq.symm
      _ < ε / 2 := hy
  have h1 : ‖(χ y : ℂ) - 1‖ * ε < ε / 2 :=
    (mul_le_mul_of_nonneg_left hge (norm_nonneg _)).trans_lt hprod
  nlinarith

/-- The $L^1$ Fourier transform of an integrable function `f : G → ℂ`, bundled as an element of
`C₀(PontryaginDual G, ℂ)`. -/
def Integrable.fourierTransformC0 {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ) : C₀(PontryaginDual G, ℂ) where
  toFun := fourierTransform μ f
  continuous_toFun := continuous_fourierTransform hf
  zero_at_infty' := hf.tendsto_cocompact_fourierTransform

/-- Evaluation formula for `Integrable.fourierTransformC0`. -/
@[simp, grind =]
theorem Integrable.fourierTransformC0_apply {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ) (χ : PontryaginDual G) :
    hf.fourierTransformC0 χ = fourierTransform μ f χ :=
  rfl

/-- The supremum norm of `hf.fourierTransformC0` is bounded by `∫ g, ‖f g‖ ∂μ`. -/
theorem Integrable.norm_fourierTransformC0_le {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ) :
    ‖hf.fourierTransformC0‖ ≤ ∫ g, ‖f g‖ ∂μ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (integral_nonneg fun _ ↦ norm_nonneg _)]
  intro χ
  exact norm_fourierTransform_le μ f χ

/-- The $L^1$ Fourier transform as a contractive continuous `ℂ`-linear map
`Lp ℂ 1 μ →L[ℂ] C₀(PontryaginDual G, ℂ)`. -/
def Lp.fourierTransformCLM (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    Lp ℂ 1 μ →L[ℂ] C₀(PontryaginDual G, ℂ) :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ (L1.integrable_coeFn u).fourierTransformC0
       map_add' := fun u v ↦ by
         ext χ
         change fourierTransform μ (u + v : Lp ℂ 1 μ) χ =
           fourierTransform μ u χ + fourierTransform μ v χ
         rw [fourierTransform_congr_ae (Lp.coeFn_add u v)]
         exact fourierTransform_add (L1.integrable_coeFn u) (L1.integrable_coeFn v) χ
       map_smul' := fun c u ↦ by
         ext χ
         change fourierTransform μ (c • u : Lp ℂ 1 μ) χ = c * fourierTransform μ u χ
         rw [fourierTransform_congr_ae (Lp.coeFn_smul c u)]
         exact fourierTransform_smul μ c u χ } : Lp ℂ 1 μ →ₗ[ℂ] C₀(PontryaginDual G, ℂ))
    1 fun u ↦ by
      rw [one_mul, L1.norm_eq_integral_norm]
      exact (L1.integrable_coeFn u).norm_fourierTransformC0_le

/-- Evaluation formula for `Lp.fourierTransformCLM`. -/
@[simp, grind =]
theorem Lp.fourierTransformCLM_apply (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (u : Lp ℂ 1 μ) (χ : PontryaginDual G) :
    Lp.fourierTransformCLM μ u χ = fourierTransform μ u χ :=
  rfl

/-- Compatibility of `Lp.fourierTransformCLM` with `Integrable.toL1`. -/
theorem Lp.fourierTransformCLM_toL1 {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ) :
    Lp.fourierTransformCLM μ (hf.toL1 f) = hf.fourierTransformC0 := by
  ext χ
  exact fourierTransform_congr_ae hf.coeFn_toL1 χ

/-- Norm contraction bound for `Lp.fourierTransformCLM` on elements of `Lp ℂ 1 μ`. -/
theorem Lp.norm_fourierTransformCLM_apply_le (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (u : Lp ℂ 1 μ) :
    ‖Lp.fourierTransformCLM μ u‖ ≤ ‖u‖ := by
  rw [L1.norm_eq_integral_norm]
  exact (L1.integrable_coeFn u).norm_fourierTransformC0_le

/-- The operator norm of `Lp.fourierTransformCLM μ` is at most `1`. -/
theorem Lp.norm_fourierTransformCLM_le (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    ‖Lp.fourierTransformCLM μ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa using Lp.norm_fourierTransformCLM_apply_le μ u

/-- Left translation in `Lp ℂ 1 μ` multiplies `Lp.fourierTransformCLM` by `χ y`. -/
theorem Lp.fourierTransformCLM_leftTranslation (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (y : G) (u : Lp ℂ 1 μ) (χ : PontryaginDual G) :
    Lp.fourierTransformCLM μ (Lp.leftTranslation μ 1 ℂ y u) χ =
      (χ y : ℂ) * Lp.fourierTransformCLM μ u χ := by
  rw [Lp.fourierTransformCLM_apply, Lp.fourierTransformCLM_apply,
    fourierTransform_congr_ae (Lp.coeFn_leftTranslation (𝕜 := ℂ) y u),
    fourierTransform_mul_left]

/-! ### Section 3: Convolution theorem on `Lp ℂ 1 μ` -/

/-- **Convolution Theorem on `Lp ℂ 1 μ`**: the Fourier transform maps `L¹` convolution to pointwise
multiplication in `C₀(PontryaginDual G, ℂ)`. -/
theorem Lp.fourierTransformCLM_convolutionL (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (f₁ f₂ : Lp ℂ 1 μ) :
    Lp.fourierTransformCLM μ (Lp.convolutionL μ 1 ENNReal.one_ne_top f₁ f₂) =
      Lp.fourierTransformCLM μ f₁ * Lp.fourierTransformCLM μ f₂ := by
  ext χ
  let evalχ : C₀(PontryaginDual G, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun F ↦ F χ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun F ↦ by
        rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm F.toBCF χ
  let T : Lp ℂ 1 μ →L[ℂ] ℂ := evalχ.comp (Lp.fourierTransformCLM μ)
  have hT (u : Lp ℂ 1 μ) : T u = Lp.fourierTransformCLM μ u χ := rfl
  have hint := Lp.integrable_smul_leftTranslation (μ := μ) (𝕜 := ℂ) (E := ℂ)
    ENNReal.one_ne_top (L1.integrable_coeFn f₁) f₂
  change T (Lp.convolutionL μ 1 ENNReal.one_ne_top f₁ f₂) =
    Lp.fourierTransformCLM μ f₁ χ * Lp.fourierTransformCLM μ f₂ χ
  rw [Lp.convolutionL_apply, ← T.integral_comp_comm hint]
  simp_rw [map_smul, hT, Lp.fourierTransformCLM_leftTranslation, smul_eq_mul, ← mul_assoc,
    integral_mul_const]
  rfl

end RiemannLebesgue

end MeasureTheory

/-! ### Section 4: $C_0$ Stone–Weierstrass and density of $\mathcal{F}_G(C_c(G))$ -/

namespace ZeroAtInftyContinuousMap

section StoneWeierstrass

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- **Locally compact $C_0$ Stone–Weierstrass theorem**: a `ℂ`-subspace `S` of `C₀(X, ℂ)` closed
under multiplication and `star` that separates points of `X` and vanishes nowhere on `X` is dense
in `C₀(X, ℂ)`. -/
theorem dense_of_starSubalgebra {S : Set C₀(X, ℂ)}
    (hzero : (0 : C₀(X, ℂ)) ∈ S)
    (hadd : ∀ f ∈ S, ∀ g ∈ S, f + g ∈ S)
    (hsmul : ∀ (c : ℂ), ∀ f ∈ S, c • f ∈ S)
    (hmul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (hstar : ∀ f ∈ S, star f ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ S, f x ≠ f y)
    (hnv : ∀ x : X, ∃ f ∈ S, f x ≠ 0) :
    Dense S := by
  let A : StarSubalgebra ℂ C(OnePoint X, ℂ) :=
    { carrier := {g : C(OnePoint X, ℂ) | ∃ (c : ℂ) (f : C₀(X, ℂ)), f ∈ S ∧
        g = ContinuousMap.const (OnePoint X) c + f.toOnePoint}
      mul_mem' := by
        rintro _ _ ⟨c₁, f₁, hf₁, rfl⟩ ⟨c₂, f₂, hf₂, rfl⟩
        refine ⟨c₁ * c₂, c₁ • f₂ + c₂ • f₁ + f₁ * f₂,
          hadd _ (hadd _ (hsmul c₁ f₂ hf₂) _ (hsmul c₂ f₁ hf₁)) _ (hmul f₁ hf₁ f₂ hf₂), ?_⟩
        ext p
        induction p using OnePoint.rec <;> simp
        ring
      add_mem' := by
        rintro _ _ ⟨c₁, f₁, hf₁, rfl⟩ ⟨c₂, f₂, hf₂, rfl⟩
        refine ⟨c₁ + c₂, f₁ + f₂, hadd f₁ hf₁ f₂ hf₂, ?_⟩
        ext p
        induction p using OnePoint.rec <;> simp
        ring
      algebraMap_mem' := fun c ↦ by
        refine ⟨c, 0, hzero, ?_⟩
        ext p
        induction p using OnePoint.rec <;> simp [Algebra.algebraMap_eq_smul_one]
      star_mem' := by
        rintro _ ⟨c, f, hf, rfl⟩
        refine ⟨star c, star f, hstar f hf, ?_⟩
        ext p
        induction p using OnePoint.rec <;> simp }
  have hA_sep : A.SeparatesPoints := by
    intro p q hpq
    induction p using OnePoint.rec with
    | infty =>
      induction q using OnePoint.rec with
      | infty => exact (hpq rfl).elim
      | coe y =>
        obtain ⟨f, hfS, hfy⟩ := hnv y
        refine ⟨f.toOnePoint, ⟨f.toOnePoint, ⟨0, f, hfS, by simp⟩, rfl⟩, ?_⟩
        simpa using hfy.symm
    | coe x =>
      induction q using OnePoint.rec with
      | infty =>
        obtain ⟨f, hfS, hfx⟩ := hnv x
        refine ⟨f.toOnePoint, ⟨f.toOnePoint, ⟨0, f, hfS, by simp⟩, rfl⟩, ?_⟩
        simpa using hfx
      | coe y =>
        have hxy : x ≠ y := fun h ↦ hpq (congrArg OnePoint.some h)
        obtain ⟨f, hfS, hfxy⟩ := hsep x y hxy
        exact ⟨f.toOnePoint, ⟨f.toOnePoint, ⟨0, f, hfS, by simp⟩, rfl⟩, by simpa using hfxy⟩
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  rw [Metric.dense_iff]
  intro F ε hε
  have hF_mem : F.toOnePoint ∈ A.topologicalClosure := by
    rw [hA_dense]
    trivial
  have hF_cl : F.toOnePoint ∈ closure (A : Set C(OnePoint X, ℂ)) := hF_mem
  obtain ⟨g, hgA, hgdist⟩ := Metric.mem_closure_iff.mp hF_cl (ε / 2) (half_pos hε)
  rcases hgA with ⟨c, f, hfS, rfl⟩
  refine ⟨f, ?_, hfS⟩
  rw [Metric.mem_ball, dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  have hinfty : ‖c‖ < ε / 2 := by
    have h1 := ContinuousMap.norm_coe_le_norm (F.toOnePoint -
      (ContinuousMap.const (OnePoint X) c + f.toOnePoint)) (OnePoint.infty : OnePoint X)
    rw [← dist_eq_norm] at h1
    have h2 : ‖(F.toOnePoint - (ContinuousMap.const (OnePoint X) c + f.toOnePoint))
        OnePoint.infty‖ = ‖c‖ := by
      simp
    linarith
  have hle : ‖(f - F).toBCF‖ ≤ ε / 2 + ‖c‖ := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro x
    have hx := ContinuousMap.norm_coe_le_norm
      (F.toOnePoint - (ContinuousMap.const (OnePoint X) c + f.toOnePoint)) (x : OnePoint X)
    rw [← dist_eq_norm] at hx
    have hval : (f - F) x =
        -((F.toOnePoint - (ContinuousMap.const (OnePoint X) c + f.toOnePoint)) x) - c := by
      simp
      ring
    calc
      ‖(f - F).toBCF x‖ = ‖-((F.toOnePoint -
            (ContinuousMap.const (OnePoint X) c + f.toOnePoint)) x) - c‖ := by
          simpa using congrArg norm hval
      _ ≤ ‖-((F.toOnePoint - (ContinuousMap.const (OnePoint X) c + f.toOnePoint)) x)‖ + ‖c‖ :=
          norm_sub_le _ _
      _ = ‖(F.toOnePoint - (ContinuousMap.const (OnePoint X) c + f.toOnePoint)) x‖ + ‖c‖ := by
          rw [norm_neg]
      _ ≤ dist F.toOnePoint (ContinuousMap.const (OnePoint X) c + f.toOnePoint) + ‖c‖ := by
          gcongr
      _ ≤ ε / 2 + ‖c‖ := by linarith
  linarith

end StoneWeierstrass

end ZeroAtInftyContinuousMap

namespace MeasureTheory

section Density

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- Auxiliary lemma: given two distinct characters `χ₁ ≠ χ₂`, there exists a continuous compactly
supported function whose Fourier transform takes distinct values at `χ₁` and `χ₂`. -/
private theorem exists_continuous_hasCompactSupport_fourierTransform_ne
    (μ : Measure G) [μ.IsHaarMeasure] {χ₁ χ₂ : PontryaginDual G} (hne : χ₁ ≠ χ₂) :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
      fourierTransform μ f χ₁ ≠ fourierTransform μ f χ₂ := by
  have hpoint : ∃ g₀ : G, χ₁ g₀ ≠ χ₂ g₀ := by
    by_contra hall
    push Not at hall
    exact hne (PontryaginDual.ext hall)
  obtain ⟨g₀, hg₀⟩ := hpoint
  have hne_c : (χ₁ g₀ : ℂ) ≠ (χ₂ g₀ : ℂ) := fun h ↦ hg₀ (Subtype.ext h)
  let δ : ℝ := ‖(χ₁ g₀ : ℂ) - (χ₂ g₀ : ℂ)‖ / 4
  have hδ : 0 < δ := by
    have : 0 < ‖(χ₁ g₀ : ℂ) - (χ₂ g₀ : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_c)
    positivity
  have hcont : Continuous (fun g : G ↦ ‖((χ₁ g : ℂ) - (χ₂ g : ℂ)) -
      ((χ₁ g₀ : ℂ) - (χ₂ g₀ : ℂ))‖) :=
    ((((continuous_subtypeVal.comp (map_continuous χ₁)).sub
      (continuous_subtypeVal.comp (map_continuous χ₂))).sub continuous_const)).norm
  let U : Set G :=
    {g : G | ‖((χ₁ g : ℂ) - (χ₂ g : ℂ)) - ((χ₁ g₀ : ℂ) - (χ₂ g₀ : ℂ))‖ < δ}
  have hU_nhds : U ∈ 𝓝 g₀ :=
    (isOpen_lt hcont continuous_const).mem_nhds (by simpa [U] using hδ)
  obtain ⟨φ, hφ_nonneg, hφ_supp, hφ_int1⟩ :=
    TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ hU_nhds
  let f : G → ℂ := fun g ↦ (φ g : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp φ.continuous
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport ?_
    intro g hg
    apply subset_tsupport (φ : G → ℝ)
    simpa [f] using hg
  have hf_int : Integrable f μ := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hφ_int : Integrable (φ : G → ℝ) μ :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  refine ⟨f, hf_cont, hf_supp, ?_⟩
  have hconst : ∫ g, f g * ((χ₁ g₀ : ℂ) - (χ₂ g₀ : ℂ)) ∂μ = (χ₁ g₀ : ℂ) - (χ₂ g₀ : ℂ) := by
    rw [integral_mul_const]
    have hreal : (∫ g, f g ∂μ) = ((∫ g, φ g ∂μ : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hφ_int
    rw [hreal, hφ_int1]
    simp
  have h12 : Integrable (fun g ↦ f g * (χ₁ g : ℂ) - f g * (χ₂ g : ℂ)) μ :=
    (hf_int.mul_char χ₁).sub (hf_int.mul_char χ₂)
  have hdiff : (fourierTransform μ f χ₁ - fourierTransform μ f χ₂) -
      ((χ₁ g₀ : ℂ) - (χ₂ g₀ : ℂ)) =
      ∫ g, f g * (((χ₁ g : ℂ) - (χ₂ g : ℂ)) - ((χ₁ g₀ : ℂ) - (χ₂ g₀ : ℂ))) ∂μ := by
    conv_lhs => rw [← hconst]
    rw [fourierTransform_def, fourierTransform_def,
      ← integral_sub (hf_int.mul_char χ₁) (hf_int.mul_char χ₂),
      ← integral_sub h12 (hf_int.mul_const _)]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    ring
  have hbound : ‖(fourierTransform μ f χ₁ - fourierTransform μ f χ₂) -
      ((χ₁ g₀ : ℂ) - (χ₂ g₀ : ℂ))‖ ≤ δ := by
    rw [hdiff]
    have hpt : ∀ g, ‖f g * (((χ₁ g : ℂ) - (χ₂ g : ℂ)) - ((χ₁ g₀ : ℂ) - (χ₂ g₀ : ℂ)))‖ ≤
        δ * φ g := by
      intro g
      by_cases hg : g ∈ tsupport (φ : G → ℝ)
      · have hgU : g ∈ U := hφ_supp hg
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ_nonneg g), mul_comm]
        exact mul_le_mul_of_nonneg_right (le_of_lt hgU) (hφ_nonneg g)
      · have h0 : φ g = 0 := image_eq_zero_of_notMem_tsupport hg
        simp [f, h0]
    have hint_lhs : Integrable (fun g ↦ ‖f g *
        (((χ₁ g : ℂ) - (χ₂ g : ℂ)) - ((χ₁ g₀ : ℂ) - (χ₂ g₀ : ℂ)))‖) μ := by
      have h1 := h12.sub (hf_int.mul_const ((χ₁ g₀ : ℂ) - (χ₂ g₀ : ℂ)))
      refine h1.norm.congr (.of_forall fun g ↦ ?_)
      dsimp only [Pi.sub_apply]
      congr 1
      ring
    calc
      ‖∫ g, f g * (((χ₁ g : ℂ) - (χ₂ g : ℂ)) - ((χ₁ g₀ : ℂ) - (χ₂ g₀ : ℂ))) ∂μ‖
          ≤ ∫ g, ‖f g * (((χ₁ g : ℂ) - (χ₂ g : ℂ)) - ((χ₁ g₀ : ℂ) - (χ₂ g₀ : ℂ)))‖ ∂μ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ g, δ * φ g ∂μ := integral_mono hint_lhs (hφ_int.const_mul δ) hpt
      _ = δ * ∫ g, φ g ∂μ := integral_const_mul δ _
      _ = δ := by rw [hφ_int1, mul_one]
  intro heq
  rw [heq, sub_self, zero_sub, norm_neg] at hbound
  dsimp [δ] at hbound
  linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hne_c)]

/-- **Density of the Fourier image of $C_c(G, \mathbb{C})$ in $C_0(\widehat{G}, \mathbb{C})$**:
on a Hausdorff LCA group `G` with regular Haar measure `μ`, the Fourier transforms of continuous
compactly supported functions form a dense subset of `C₀(PontryaginDual G, ℂ)`. -/
theorem dense_fourierTransformC0_compactSupport (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    Dense {F : C₀(PontryaginDual G, ℂ) |
      ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ ∀ χ, F χ = fourierTransform μ f χ} := by
  let S : Set C₀(PontryaginDual G, ℂ) :=
    {F | ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ ∀ χ, F χ = fourierTransform μ f χ}
  refine ZeroAtInftyContinuousMap.dense_of_starSubalgebra (S := S) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨0, continuous_const, HasCompactSupport.zero, fun χ ↦ ?_⟩
    simp
  · rintro F₁ ⟨f₁, hc₁, hs₁, hF₁⟩ F₂ ⟨f₂, hc₂, hs₂, hF₂⟩
    refine ⟨fun g ↦ f₁ g + f₂ g, hc₁.add hc₂, hs₁.add hs₂, fun χ ↦ ?_⟩
    change F₁ χ + F₂ χ = _
    rw [hF₁, hF₂, fourierTransform_add (hc₁.integrable_of_hasCompactSupport hs₁)
      (hc₂.integrable_of_hasCompactSupport hs₂)]
  · rintro c F ⟨f, hc, hs, hF⟩
    refine ⟨fun g ↦ c * f g, continuous_const.mul hc, hs.mul_left, fun χ ↦ ?_⟩
    change c * F χ = _
    rw [hF, fourierTransform_smul]
  · rintro F₁ ⟨f₁, hc₁, hs₁, hF₁⟩ F₂ ⟨f₂, hc₂, hs₂, hF₂⟩
    have hi₁ : Integrable f₁ μ := hc₁.integrable_of_hasCompactSupport hs₁
    have hi₂ : Integrable f₂ μ := hc₂.integrable_of_hasCompactSupport hs₂
    set K : G → G → ℂ := fun x y ↦ f₁ y * f₂ (y⁻¹ * x)
    have hKc : Continuous (Function.uncurry K) :=
      (hc₁.comp continuous_snd).mul (hc₂.comp (continuous_snd.inv.mul continuous_fst))
    have hKsupp (x y : G) (hxy : K x y ≠ 0) : y ∈ tsupport f₁ ∧ y⁻¹ * x ∈ tsupport f₂ :=
      ⟨subset_tsupport _ (left_ne_zero_of_mul hxy),
        subset_tsupport _ (right_ne_zero_of_mul hxy)⟩
    let conv : G → ℂ := fun x ↦ ∫ y, K x y ∂μ
    have hconv_c : Continuous conv :=
      TauCeti.continuous_integral_of_compact_support μ hs₁ hKc fun x y hxy ↦ (hKsupp x y hxy).1
    have hconv_s : HasCompactSupport conv :=
      TauCeti.hasCompactSupport_integral_of_inv_mul_mem μ hs₁ hs₂ hKsupp
    have hae : Lp.convolutionL μ 1 ENNReal.one_ne_top (hi₁.toL1 f₁) (hi₂.toL1 f₂) =ᵐ[μ] conv := by
      simpa [conv, K, smul_eq_mul] using Lp.convolutionL_toL1_ae_eq (μ := μ) hc₁ hs₁ hc₂ hs₂
    refine ⟨conv, hconv_c, hconv_s, fun χ ↦ ?_⟩
    change F₁ χ * F₂ χ = fourierTransform μ conv χ
    have h1 : Lp.fourierTransformCLM μ (hi₁.toL1 f₁) = F₁ := by
      ext ψ
      rw [Lp.fourierTransformCLM_toL1, Integrable.fourierTransformC0_apply, hF₁]
    have h2 : Lp.fourierTransformCLM μ (hi₂.toL1 f₂) = F₂ := by
      ext ψ
      rw [Lp.fourierTransformCLM_toL1, Integrable.fourierTransformC0_apply, hF₂]
    have hconv_eq := DFunLike.congr_fun
      (Lp.fourierTransformCLM_convolutionL μ (hi₁.toL1 f₁) (hi₂.toL1 f₂)) χ
    rw [h1, h2] at hconv_eq
    change Lp.fourierTransformCLM μ
      (Lp.convolutionL μ 1 ENNReal.one_ne_top (hi₁.toL1 f₁) (hi₂.toL1 f₂)) χ = F₁ χ * F₂ χ
      at hconv_eq
    rw [← hconv_eq, Lp.fourierTransformCLM_apply]
    exact fourierTransform_congr_ae hae χ
  · rintro F ⟨f, hc, hs, hF⟩
    refine ⟨fun g ↦ star (f g⁻¹), continuous_star.comp (hc.comp continuous_inv), ?_, fun χ ↦ ?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact (hs.image continuous_inv) fun g hg ↦
        ⟨g⁻¹, subset_tsupport f fun h0 ↦ hg (by simp [h0]), inv_inv g⟩
    · change star (F χ) = _
      rw [hF, fourierTransform_conj_inv]
  · intro χ₁ χ₂ hne
    obtain ⟨f, hc, hs, hft⟩ := exists_continuous_hasCompactSupport_fourierTransform_ne μ hne
    have hf := hc.integrable_of_hasCompactSupport (μ := μ) hs
    exact ⟨hf.fourierTransformC0, ⟨f, hc, hs, fun _ ↦ rfl⟩, hft⟩
  · intro χ
    obtain ⟨φ, -, -, hφ_int1⟩ := TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ
      (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
    let f : G → ℂ := fun g ↦ (φ g : ℂ) * star (χ g : ℂ)
    have hf_c : Continuous f :=
      (Complex.continuous_ofReal.comp φ.continuous).mul
        (continuous_star.comp (continuous_subtypeVal.comp (map_continuous χ)))
    have hf_s : HasCompactSupport f :=
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun g hg ↦
        subset_tsupport (φ : G → ℝ) fun h0 ↦ hg (by simp [f, h0])
    have hf_i : Integrable f μ := hf_c.integrable_of_hasCompactSupport hf_s
    refine ⟨hf_i.fourierTransformC0, ⟨f, hf_c, hf_s, fun _ ↦ rfl⟩, ?_⟩
    rw [Integrable.fourierTransformC0_apply, fourierTransform_def]
    have hintegrand : (fun g ↦ f g * (χ g : ℂ)) = fun g ↦ (φ g : ℂ) := by
      ext g
      dsimp only [f]
      have hunit : star (χ g : ℂ) * (χ g : ℂ) = 1 := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Circle.norm_coe]
        norm_num
      rw [mul_assoc, hunit, mul_one]
    have hreal : (∫ g, (φ g : ℂ) ∂μ) = ((∫ g, φ g ∂μ : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm
        (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    rw [hintegrand, hreal, hφ_int1]
    simp

end Density

/-! ### Section 5: Non-second-countable product measurability helpers -/

section ProductMeasurability

variable {X Y : Type*}
  [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Auxiliary lemma: if `K n ×ˢ L n` exhausts `X × Y` almost everywhere with respect to `μ.prod ν`,
with `K n` and `L n` compact and monotone, then every continuous `F : X × Y → ℂ` is
`AEStronglyMeasurable F (μ.prod ν)`. -/
private theorem aestronglyMeasurable_prod_of_continuous_of_ae_iUnion
    {μ : Measure X} {ν : Measure Y} {F : X × Y → ℂ} (hF : Continuous F)
    {K : ℕ → Set X} {L : ℕ → Set Y}
    (hKc : ∀ n, IsCompact (K n)) (hLc : ∀ n, IsCompact (L n))
    (hKm : Monotone K) (hLm : Monotone L)
    (hae : ∀ᵐ p ∂μ.prod ν, p ∈ ⋃ n, K n ×ˢ L n) :
    AEStronglyMeasurable F (μ.prod ν) := by
  have hcut : ∀ n, ∃ φ : C(X × Y, ℝ), EqOn φ 1 (K n ×ˢ L n) ∧ HasCompactSupport φ := fun n ↦ by
    obtain ⟨φ, hφ1, -, hφs, -⟩ :=
      exists_continuous_one_zero_of_isCompact ((hKc n).prod (hLc n)) isClosed_empty
        (disjoint_empty _)
    exact ⟨φ, hφ1, hφs⟩
  choose φ hφ1 hφs using hcut
  let Fn : ℕ → X × Y → ℂ := fun n p ↦ (φ n p : ℂ) * F p
  have hFn_sm : ∀ n, StronglyMeasurable (Fn n) := fun n ↦ by
    have hc : Continuous (Fn n) := (Complex.continuous_ofReal.comp (φ n).continuous).mul hF
    have hs : HasCompactSupport (Fn n) :=
      HasCompactSupport.of_support_subset_isCompact (hφs n) fun p hp ↦
        subset_tsupport (φ n) fun h0 ↦ hp (by simp [Fn, h0])
    exact hs.stronglyMeasurable_of_prod hc
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hFn_sm n).aestronglyMeasurable) ?_
  filter_upwards [hae] with p hp
  obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hp
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hval : φ n p = 1 := hφ1 n ⟨hKm hn hN.1, hLm hn hN.2⟩
  simp [Fn, hval]

/-- Every continuous function `F : X × Y → ℂ` on a product of $\sigma$-compact locally compact
Hausdorff spaces is a.e. strongly measurable for any product measure `μ.prod ν`, without second
countability. -/
theorem aestronglyMeasurable_prod_of_continuous_of_sigmaCompact
    [SigmaCompactSpace X] [SigmaCompactSpace Y]
    (μ : Measure X) (ν : Measure Y) {F : X × Y → ℂ} (hF : Continuous F) :
    AEStronglyMeasurable F (μ.prod ν) := by
  refine aestronglyMeasurable_prod_of_continuous_of_ae_iUnion hF
    (isCompact_compactCovering X) (isCompact_compactCovering Y)
    (compactCovering_subset X) (compactCovering_subset Y) (.of_forall fun p ↦ ?_)
  obtain ⟨n₁, hn₁⟩ := exists_mem_compactCovering p.1
  obtain ⟨n₂, hn₂⟩ := exists_mem_compactCovering p.2
  exact Set.mem_iUnion.mpr ⟨max n₁ n₂,
    compactCovering_subset X (le_max_left _ _) hn₁,
    compactCovering_subset Y (le_max_right _ _) hn₂⟩

/-- Auxiliary lemma: for a finite inner-regular measure `μ` on a Hausdorff Borel space, there is a
monotone sequence of compact sets whose union has null complement. -/
private theorem exists_monotone_isCompact_compl_null
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] [μ.InnerRegular] :
    ∃ K : ℕ → Set Z, (∀ n, IsCompact (K n)) ∧ Monotone K ∧ μ (⋃ n, K n)ᶜ = 0 := by
  have hraw : ∀ n : ℕ, ∃ C : Set Z, IsCompact C ∧ μ (Set.univ \ C) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro n
    have hε : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := by simp
    obtain ⟨C, -, hCc, hCdiff⟩ :=
      MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top μ Set.univ) hε
    exact ⟨C, hCc, hCdiff⟩
  choose C hCc hCdiff using hraw
  let K : ℕ → Set Z := Set.accumulate C
  have hKc : ∀ n, IsCompact (K n) := fun n ↦
    (Set.finite_le_nat n).isCompact_biUnion fun k _ ↦ hCc k
  have hKm : Monotone K := Set.monotone_accumulate
  have hnull : μ (⋃ n, K n)ᶜ = 0 := by
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n ↦ ?_)
    have hsub : (⋃ m, K m)ᶜ ⊆ Set.univ \ C n := by
      intro z hz
      refine ⟨Set.mem_univ z, fun hmem ↦ hz ?_⟩
      exact Set.mem_iUnion.mpr ⟨n, Set.subset_accumulate hmem⟩
    calc
      μ (⋃ m, K m)ᶜ ≤ μ (Set.univ \ C n) := measure_mono hsub
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := (hCdiff n).le
      _ ≤ (n : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)
  exact ⟨K, hKc, hKm, hnull⟩

/-- Every continuous function `F : X × Y → ℂ` on a product of locally compact Hausdorff spaces is
a.e. strongly measurable with respect to `μ.prod ν` whenever `μ` and `ν` are finite inner-regular
measures. -/
theorem aestronglyMeasurable_prod_of_continuous_of_isFiniteMeasure
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular]
    (ν : Measure Y) [IsFiniteMeasure ν] [ν.InnerRegular]
    {F : X × Y → ℂ} (hF : Continuous F) :
    AEStronglyMeasurable F (μ.prod ν) := by
  obtain ⟨K, hKc, hKm, hKnull⟩ := exists_monotone_isCompact_compl_null μ
  obtain ⟨L, hLc, hLm, hLnull⟩ := exists_monotone_isCompact_compl_null ν
  have hprod_ae : ∀ᵐ p ∂μ.prod ν, p ∈ (⋃ n, K n) ×ˢ (⋃ n, L n) := by
    rw [ae_iff]
    have hsub : {p : X × Y | p ∉ (⋃ n, K n) ×ˢ (⋃ n, L n)} ⊆
        ((⋃ n, K n)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (⋃ n, L n)ᶜ) := by
      intro p hp
      by_cases h1 : p.1 ∈ ⋃ n, K n
      · exact Or.inr ⟨Set.mem_univ _, fun h2 ↦ hp ⟨h1, h2⟩⟩
      · exact Or.inl ⟨h1, Set.mem_univ _⟩
    have hzero : μ.prod ν (((⋃ n, K n)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (⋃ n, L n)ᶜ)) = 0 := by
      refine nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans ?_)
      rw [Measure.prod_prod, Measure.prod_prod, hKnull, hLnull]
      simp
    exact measure_mono_null hsub hzero
  refine aestronglyMeasurable_prod_of_continuous_of_ae_iUnion hF hKc hLc hKm hLm ?_
  filter_upwards [hprod_ae] with p ⟨hp1, hp2⟩
  obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp hp1
  obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp hp2
  exact Set.mem_iUnion.mpr ⟨max n₁ n₂, hKm (le_max_left _ _) hn₁, hLm (le_max_right _ _) hn₂⟩

/-- Every continuous function `F : X × Y → ℂ` on a product of locally compact Hausdorff spaces is
a.e. strongly measurable with respect to `μ.prod ν` whenever `X` is $\sigma$-compact (for arbitrary
`μ`) and `ν` is a finite inner-regular measure. -/
theorem aestronglyMeasurable_prod_of_continuous_of_sigmaCompact_isFinite
    [SigmaCompactSpace X] (μ : Measure X)
    (ν : Measure Y) [IsFiniteMeasure ν] [ν.InnerRegular]
    {F : X × Y → ℂ} (hF : Continuous F) :
    AEStronglyMeasurable F (μ.prod ν) := by
  obtain ⟨L, hLc, hLm, hLnull⟩ := exists_monotone_isCompact_compl_null ν
  have hLU_meas : MeasurableSet (⋃ n, L n) :=
    MeasurableSet.iUnion fun n ↦ (hLc n).isClosed.measurableSet
  have hprod_ae : ∀ᵐ p ∂μ.prod ν, p.2 ∈ ⋃ n, L n := by
    rw [ae_iff]
    have hset : {p : X × Y | ¬ p.2 ∈ ⋃ n, L n} = Set.univ ×ˢ (⋃ n, L n)ᶜ := by
      ext p
      simp
    rw [hset]
    have hle := Measure.prod_apply_le (μ := μ) (ν := ν) (MeasurableSet.univ.prod hLU_meas.compl)
    have hzero : ∫⁻ x, ν (Prod.mk x ⁻¹' (Set.univ ×ˢ (⋃ n, L n)ᶜ)) ∂μ = 0 := by
      have hpre : ∀ x : X, Prod.mk x ⁻¹' (Set.univ ×ˢ (⋃ n, L n)ᶜ) = (⋃ n, L n)ᶜ := fun _ ↦ by
        ext y; simp
      simp_rw [hpre, hLnull, lintegral_zero]
    exact nonpos_iff_eq_zero.mp (hle.trans_eq hzero)
  refine aestronglyMeasurable_prod_of_continuous_of_ae_iUnion hF
    (isCompact_compactCovering X) hLc (compactCovering_subset X) hLm ?_
  filter_upwards [hprod_ae] with p hp2
  obtain ⟨n₁, hn₁⟩ := exists_mem_compactCovering p.1
  obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp hp2
  exact Set.mem_iUnion.mpr ⟨max n₁ n₂,
    compactCovering_subset X (le_max_left _ _) hn₁, hLm (le_max_right _ _) hn₂⟩

end ProductMeasurability

end MeasureTheory
