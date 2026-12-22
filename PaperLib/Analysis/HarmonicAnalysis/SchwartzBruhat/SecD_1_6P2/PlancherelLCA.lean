module

public import PaperLib.Analysis.Fourier.PontryaginTopology
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Bochner.LocallyCompactGroup
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Plancherel and Fourier Inversion Theorems on Locally Compact Abelian Groups

For any Hausdorff locally compact abelian group $G$ equipped with its Borel $\sigma$-algebra and a
regular Haar measure $\mu$ (with no second-countability, metrizability, or $\sigma$-finiteness
assumptions), this module constructs the canonical dual Haar measure `PontryaginDual.dualMeasure μ`
on `PontryaginDual G`, proves the Riemann–Lebesgue lemma and Stone–Weierstrass density of
$C_c(G, \mathbb{C})$ Fourier transforms in $C_0(\widehat{G}, \mathbb{C})$, and establishes the
Fourier inversion formula and the Plancherel unitary equivalence
`PontryaginDual.plancherelEquiv μ : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (dualMeasure μ)`.

The development is non-circular with respect to Pontryagin duality: it relies only on Bochner's
theorem (`TauCeti.IsPositiveDefiniteSub`), Riesz–Markov–Kakutani (`RealRMK.rieszMeasure`), and
Stone–Weierstrass on `OnePoint (PontryaginDual G)`.

## Main declarations

* `PontryaginDual.involutionCc`, `PontryaginDual.convCc`,
  `PontryaginDual.l1FourierTransform_involutionCc`, `PontryaginDual.l1FourierTransform_convCc`.
* `PontryaginDual.fourierTransformC₀`, `PontryaginDual.dense_fourierTransformC₀`.
* `PontryaginDual.dualMeasure`, `PontryaginDual.regular_dualMeasure`,
  `PontryaginDual.isMulLeftInvariant_dualMeasure`, `PontryaginDual.isOpenPosMeasure_dualMeasure`,
  `PontryaginDual.isHaarMeasure_dualMeasure`.
* `PontryaginDual.plancherel_norm_sq_eq`, `PontryaginDual.memLp_l1FourierTransform`,
  `PontryaginDual.plancherel_inner_eq`, `PontryaginDual.fourier_inversion_convCc`.
* `PontryaginDual.plancherelEquiv`, `PontryaginDual.plancherelEquiv_coe_cc`,
  `PontryaginDual.exists_plancherelEquiv_circle`.

## Source correspondence

* Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., §§4.2–4.3;
  Rudin, *Fourier Analysis on Groups*, §§1.5–1.6.

## References

* Ritika Singhal, N. Shravan Kumar, *Characterization of vector-valued $L^1$-$L^p$ multipliers
  for Weyl transform*, arXiv:2410.09462 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open ComplexConjugate CompactlySupportedContinuousMap Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace Pointwise ZeroAtInfty

namespace PontryaginDual

/-! ### Section 1: Convolution and Involution on `C_c(G, ℂ)` -/

section ConvolutionInvolution

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The involution `f^*(x) = conj (f x⁻¹)` on `C_c(G, ℂ)`. -/
def involutionCc (f : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun x := star (f x⁻¹)
  continuous_toFun := continuous_star.comp (f.continuous.comp continuous_inv)
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport.inv
    fun x hx ↦ Set.mem_inv.mpr (subset_tsupport f (by simpa using hx))

/-- Definitional unfolding of `involutionCc`. -/
theorem involutionCc_def (f : C_c(G, ℂ)) (x : G) : involutionCc f x = star (f x⁻¹) := by rfl

/-- Evaluation formula for `involutionCc`. -/
@[simp, grind =] theorem involutionCc_apply (f : C_c(G, ℂ)) (x : G) :
    involutionCc f x = star (f x⁻¹) := by rfl

/-- The involution `involutionCc` is involutive. -/
@[simp] theorem involutionCc_involutionCc (f : C_c(G, ℂ)) : involutionCc (involutionCc f) = f := by
  ext x; simp

omit [IsTopologicalGroup G] in
/-- Multiplication by a character `χ : PontryaginDual G` on `C_c(G, ℂ)`. -/
def mulCharCc (χ : PontryaginDual G) (f : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun x := (χ x : ℂ) * f x
  continuous_toFun := (continuous_subtypeVal.comp (map_continuous χ)).mul f.continuous
  hasCompactSupport' := HasCompactSupport.mul_left f.hasCompactSupport

omit [IsTopologicalGroup G] in
/-- Evaluation formula for `mulCharCc`. -/
@[simp, grind =] theorem mulCharCc_apply (χ : PontryaginDual G) (f : C_c(G, ℂ)) (x : G) :
    mulCharCc χ f x = (χ x : ℂ) * f x := by rfl

/-- The convolution `(f * g)(x) = ∫ y, f y * g (y⁻¹ * x) ∂μ` on `C_c(G, ℂ)`. -/
def convCc [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (f g : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun x := ∫ y, f y * g (y⁻¹ * x) ∂μ
  continuous_toFun := continuousOn_univ.mp <|
    continuousOn_integral_of_compact_support f.hasCompactSupport
      ((f.continuous.comp continuous_snd).mul
        (g.continuous.comp (continuous_snd.inv.mul continuous_fst))).continuousOn
      fun _ y _ hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
    (f.hasCompactSupport.mul g.hasCompactSupport) fun x hx ↦ by
      by_contra hxnot; apply hx
      have hzero : ∀ y : G, f y * g (y⁻¹ * x) = 0 := fun y ↦ by
        by_cases hy : y ∈ tsupport f
        · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦
            hxnot ⟨y, hy, y⁻¹ * x, hmem, mul_inv_cancel_left y x⟩]
        · simp [image_eq_zero_of_notMem_tsupport hy]
      simp [hzero]

/-- Definitional unfolding of `convCc`. -/
theorem convCc_def [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] (f g : C_c(G, ℂ)) (x : G) :
    convCc μ f g x = ∫ y, f y * g (y⁻¹ * x) ∂μ := by rfl

/-- Evaluation formula for `convCc`. -/
@[simp, grind =] theorem convCc_apply [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] (f g : C_c(G, ℂ)) (x : G) :
    convCc μ f g x = ∫ y, f y * g (y⁻¹ * x) ∂μ := by rfl

omit [IsTopologicalGroup G] in
/-- Multiplying `f` by a character `χ` translates its Fourier transform by `χ⁻¹`. -/
theorem l1FourierTransform_mulCharCc [MeasurableSpace G] (μ : Measure G)
    (χ : PontryaginDual G) (f : C_c(G, ℂ)) (γ : PontryaginDual G) :
    l1FourierTransform μ (mulCharCc χ f) γ = l1FourierTransform μ f (χ⁻¹ * γ) := by
  rw [l1FourierTransform_def, l1FourierTransform_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [mulCharCc_apply, show (((χ⁻¹ * γ) x : Circle) : ℂ) = star (χ x : ℂ) * (γ x : ℂ) by
    rw [show (χ⁻¹ * γ) x = (χ x)⁻¹ * γ x from rfl, Circle.coe_mul, Circle.coe_inv_eq_conj,
      RCLike.star_def], star_mul', star_star]; ring

section HaarConv

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- Evaluation at the identity of `f * f^*` equals the squared $L^2$ norm `∫ ‖f x‖^2 ∂μ`. -/
theorem convCc_involutionCc_one (f : C_c(G, ℂ)) :
    convCc μ f (involutionCc f) 1 = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [convCc_apply, show (fun y : G ↦ f y * (involutionCc f) (y⁻¹ * 1)) =
      fun y : G ↦ (((‖f y‖ ^ 2 : ℝ) : ℂ)) from funext fun y ↦ by
    rw [mul_one, involutionCc_apply, inv_inv, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]]
  exact Complex.ofRealCLM.integral_comp_comm <|
    (f.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun y hy ↦
        subset_tsupport f (by simpa [sq_eq_zero_iff] using hy))

/-- The $L^1$ Fourier transform turns `convCc` into pointwise multiplication. -/
theorem l1FourierTransform_convCc (f g : C_c(G, ℂ)) (γ : PontryaginDual G) :
    l1FourierTransform μ (convCc μ f g) γ =
      l1FourierTransform μ f γ * l1FourierTransform μ g γ := by
  rw [l1FourierTransform_def]
  have hpush : ∫ x, convCc μ f g x * star (γ x : ℂ) ∂μ =
      ∫ x, (∫ y, f y * g (y⁻¹ * x) * star (γ x : ℂ) ∂μ) ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [convCc_apply, integral_mul_const])
  rw [hpush]
  have hcont : Continuous (Function.uncurry fun x y : G ↦ f y * g (y⁻¹ * x) * star (γ x : ℂ)) :=
    ((f.continuous.comp continuous_snd).mul
      (g.continuous.comp (continuous_snd.inv.mul continuous_fst))).mul
      (continuous_star.comp (continuous_subtypeVal.comp ((map_continuous γ).comp continuous_fst)))
  have hsupp : HasCompactSupport
      (Function.uncurry fun x y : G ↦ f y * g (y⁻¹ * x) * star (γ x : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((f.hasCompactSupport.mul g.hasCompactSupport).prod f.hasCompactSupport) fun ⟨x, y⟩ hxy ↦ ?_
    simp only [Function.mem_support, Function.uncurry_apply_pair, ne_eq] at hxy
    have hfy : f y ≠ 0 := fun h0 ↦ hxy (by simp [h0])
    have hgy : g (y⁻¹ * x) ≠ 0 := fun h0 ↦ hxy (by simp [h0])
    exact ⟨⟨y, subset_tsupport f hfy, y⁻¹ * x, subset_tsupport g hgy, mul_inv_cancel_left y x⟩,
      subset_tsupport f hfy⟩
  rw [integral_integral_swap_of_hasCompactSupport hcont hsupp]
  have hinner : ∀ y : G, (∫ x, f y * g (y⁻¹ * x) * star (γ x : ℂ) ∂μ) =
      f y * star (γ y : ℂ) * l1FourierTransform μ g γ := fun y ↦ by
    rw [← MeasureTheory.integral_mul_left_eq_self
      (fun x : G ↦ f y * g (y⁻¹ * x) * star (γ x : ℂ)) y (μ := μ)]
    simp_rw [show ∀ x : G, f y * g (y⁻¹ * (y * x)) * star (γ (y * x) : ℂ) =
      (f y * star (γ y : ℂ)) * (g x * star (γ x : ℂ)) from fun x ↦ by
        rw [inv_mul_cancel_left, _root_.map_mul, Circle.coe_mul, star_mul']; ring,
      integral_const_mul, l1FourierTransform_def]
  simp_rw [hinner, integral_mul_const, l1FourierTransform_def]

variable [LocallyCompactSpace G]

/-- Convolution on `C_c(G, ℂ)` is commutative for a regular Haar measure on a locally compact
abelian group. -/
theorem convCc_comm [μ.Regular] (f g : C_c(G, ℂ)) : convCc μ f g = convCc μ g f := by
  ext x; simp only [convCc_apply]
  rw [← MeasureTheory.integral_div_left_eq_self (fun y : G ↦ f y * g (y⁻¹ * x)) μ x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [inv_div, div_mul_cancel, div_eq_mul_inv, mul_comm x y⁻¹, mul_comm]

/-- The $L^1$ Fourier transform turns `involutionCc` into pointwise complex conjugation. -/
theorem l1FourierTransform_involutionCc [μ.Regular] (f : C_c(G, ℂ)) (γ : PontryaginDual G) :
    l1FourierTransform μ (involutionCc f) γ = star (l1FourierTransform μ f γ) := by
  rw [l1FourierTransform_def, l1FourierTransform_def, RCLike.star_def, ← integral_conj]
  have hlhs : ∫ x, (involutionCc f) x * star (γ x : ℂ) ∂μ =
      ∫ x, star (f x⁻¹) * star (γ x⁻¹⁻¹ : ℂ) ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [involutionCc_apply, inv_inv])
  change ∫ x, (involutionCc f) x * star (γ x : ℂ) ∂μ = _
  rw [hlhs, MeasureTheory.integral_inv_eq_self (fun x : G ↦ star (f x) * star (γ x⁻¹ : ℂ)) μ]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [map_inv, Circle.coe_inv_eq_conj, RCLike.star_def, ← RCLike.star_def,
      star_mul', star_star, mul_comm, RCLike.star_def])

end HaarConv

end ConvolutionInvolution

/-! ### Section 2: Riemann–Lebesgue Lemma and Stone–Weierstrass Density -/

section RiemannLebesgueAndDensity

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem isCompact_polar_one {U : Set G} (hU_nhds : U ∈ 𝓝 (1 : G)) :
    IsCompact {γ : PontryaginDual G | ∀ x ∈ U, ‖(γ x : ℂ) - 1‖ ≤ 1} := by
  let V : ℕ → Set Circle := fun n ↦ Circle.centeredArc (Real.pi / 2 ^ (n + 1))
  have hV_mem : ∀ n (z : Circle), z ∈ V n ↔ |Complex.arg z| < Real.pi / 2 ^ (n + 1) :=
    fun n z ↦ Circle.mem_centeredArc (div_le_self Real.pi_nonneg (one_le_pow₀ one_le_two))
  have hV_half : ∀ {n : ℕ} {z : Circle}, z ∈ V n → z * z ∈ V n → z ∈ V (n + 1) := by
    intro n z h1 h2; rw [hV_mem] at h1 h2 ⊢
    rwa [Circle.coe_mul, Complex.arg_mul z.coe_ne_zero z.coe_ne_zero,
      ← two_mul, abs_mul, abs_two, ← lt_div_iff₀' two_pos, div_div, ← pow_succ] at h2
    apply Set.Ioo_subset_Ioc_self
    rw [← two_mul, Set.mem_Ioo, ← abs_lt, abs_mul, abs_two, ← lt_div_iff₀' two_pos]
    exact h1.trans_le (by gcongr; exact le_self_pow₀ one_le_two n.succ_ne_zero)
  let W : Set Circle := {z : Circle | ‖(z : ℂ) - 1‖ ≤ 1}
  have hW_sub : W ⊆ V 0 := fun z hz ↦ by
    rw [hV_mem, pow_one, Complex.abs_arg_lt_pi_div_two_iff]; left
    have hle : ‖(z : ℂ) - 1‖ ≤ 1 := hz
    have hsq : ‖(z : ℂ) - 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((z : ℂ) - 1)]
    have hexp : ‖(z : ℂ) - 1‖ ^ 2 = 2 - 2 * (z : ℂ).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Circle.norm_coe, Complex.normSq_one]; simp; ring
    linarith
  let U_aux : ℕ → {S : Set G | S ∈ 𝓝 (1 : G)} := Nat.rec ⟨U, hU_nhds⟩ fun _ S ↦
    let h := exists_closed_nhds_one_inv_eq_mul_subset S.property
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  let Un : ℕ → Set G := fun n ↦ (U_aux n).val
  have hUn_mul : ∀ n, Un (n + 1) * Un (n + 1) ⊆ Un n :=
    fun n ↦ (Classical.choose_spec (exists_closed_nhds_one_inv_eq_mul_subset
        (U_aux n).property)).2.2.2
  have hUn_maps : ∀ (f : G →* Circle), Set.MapsTo f (Un 0) (V 0) → ∀ n,
      Set.MapsTo f (Un n) (V n) := by
    intro f hf n; induction n with
    | zero => exact hf
    | succ n ih =>
      intro x hx
      exact hV_half
        (ih (hUn_mul n (mul_one x ▸ Set.mul_mem_mul hx (mem_of_mem_nhds (U_aux (n + 1)).property))))
        (_root_.map_mul f x x ▸ ih (hUn_mul n (Set.mul_mem_mul hx hx)))
  let S1 : Set (G →* Circle) := {f | Set.MapsTo f U W}
  have hequi : Equicontinuous (fun f : S1 ↦ (f : G → Circle)) :=
    equicontinuous_of_equicontinuousAt_one _ <| by
      rw [(show Filter.HasBasis (𝓝 (1 : Circle)) (fun _ ↦ True) V by
        simpa [V] using Circle.hasBasis_centeredArc_div_two_pow).uniformity_of_nhds_one
          |>.equicontinuousAt_iff_right]
      refine fun n _ ↦ Filter.eventually_iff_exists_mem.mpr
        ⟨Un n, (U_aux n).property, fun x hx ⟨f, hf⟩ ↦ ?_⟩
      change f x / f 1 ∈ V n; rw [_root_.map_one, div_one]
      exact hUn_maps f (hf.mono_right hW_sub) n hx
  let S2 : Set (ContinuousMonoidHom G Circle) := {γ | Set.MapsTo γ U W}
  let S3 : Set C(G, Circle) :=
    (ContinuousMonoidHom.toContinuousMap : ContinuousMonoidHom G Circle → C(G, Circle)) '' S2
  let S4 : Set (G → Circle) := (⇑) '' S3
  have hS4_eq : S4 = (⇑) '' S1 := by
    ext f; constructor
    · rintro ⟨-, ⟨γ, hγ, rfl⟩, rfl⟩; exact ⟨γ.toMonoidHom, hγ, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨(⟨g, hequi.continuous ⟨g, hg⟩⟩ : ContinuousMonoidHom G Circle).toContinuousMap,
        ⟨⟨g, hequi.continuous ⟨g, hg⟩⟩, hg, rfl⟩, rfl⟩
  have hequi3 : Equicontinuous (fun f : S3 ↦ (f : G → Circle)) := by
    rw [equicontinuous_iff_range] at hequi ⊢
    rw [show Set.range (fun f : S1 ↦ (f : G → Circle)) = S4 by rw [hS4_eq]; ext g; simp,
      ← show Set.range (fun f : S3 ↦ (f : G → Circle)) = S4 by ext g; simp [S4]] at hequi
    exact hequi
  have hS4_closed : IsClosed S4 := by
    rw [show S4 = Set.pi U (fun _ ↦ W) ∩ Set.range ((⇑) : (G →* Circle) → (G → Circle)) by
      rw [hS4_eq]; ext f
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_pi, Set.mem_range, S1,
        Set.mem_ofPred_eq, Set.MapsTo]
      exact ⟨fun ⟨g, hg, hf⟩ ↦ hf ▸ ⟨hg, g, rfl⟩, fun ⟨hg, g, hf⟩ ↦ ⟨g, hf ▸ hg, hf⟩⟩]
    exact (isClosed_set_pi fun _ _ ↦
      isClosed_le (continuous_subtypeVal.sub continuous_const).norm continuous_const).inter
      (MonoidHom.isClosed_range_coe G Circle)
  exact (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).isCompact_iff.mpr
    (ArzelaAscoli.isCompact_of_equicontinuous S3 hS4_closed.isCompact hequi3)

variable [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Riemann–Lebesgue Lemma**: `l1FourierTransform μ f` vanishes at infinity for every
`f : C_c(G, ℂ)`. -/
theorem tendsto_l1FourierTransform_cocompact (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    Tendsto (l1FourierTransform μ f) (cocompact (PontryaginDual G)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨U₀, hU₀_comp, hU₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  set K : Set G := (fun p : G × G ↦ p.1⁻¹ * p.2) '' (U₀ ×ˢ tsupport f)
  have hK_S : IsCompact K :=
    (hU₀_comp.prod f.hasCompactSupport).image (continuous_fst.inv.mul continuous_snd)
  set M : ℝ := μ.real K + 1; have hM : 0 < M := by positivity
  set η : ℝ := ε / (2 * M); have hη : 0 < η := by positivity
  have hnear : ∀ᶠ y in 𝓝 (1 : G), ∀ x ∈ K, ‖f (y * x) - f x‖ < η :=
    hK_S.eventually_forall_of_forall_eventually fun x _ ↦
      ((f.continuous.comp continuous_mul).sub (f.continuous.comp continuous_snd)).norm.continuousAt
        |>.eventually (isOpen_Iio.mem_nhds (by simpa using hη))
  obtain ⟨U, hU_nhds, hU_sub⟩ :=
    Filter.eventually_iff_exists_mem.mp (Filter.Eventually.and hU₀_nhds hnear)
  refine Filter.mem_of_superset (isCompact_polar_one hU_nhds).compl_mem_cocompact fun γ hγ ↦ ?_
  change dist (l1FourierTransform μ f γ) 0 < ε; rw [dist_zero_right]
  have hnot : ¬ ∀ y ∈ U, ‖(γ y : ℂ) - 1‖ ≤ 1 := hγ
  push Not at hnot; obtain ⟨y, hyU, hygt⟩ := hnot
  have hy1 : y ∈ U₀ ∧ ∀ x ∈ K, ‖f (y * x) - f x‖ < η := hU_sub y hyU
  have hf1 : Integrable (fun x ↦ f (y * x)) μ :=
    (f.continuous.comp (continuous_const_mul y)).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft y))
  have hmul : ((γ y : ℂ) - 1) * l1FourierTransform μ f γ =
      l1FourierTransform μ (fun x ↦ f (y * x) - f x) γ := by
    rw [sub_mul, one_mul, ← l1FourierTransform_mul_left μ f y γ, l1FourierTransform_def,
      l1FourierTransform_def, l1FourierTransform_def,
      ← integral_sub (integrable_mul_star_char hf1 γ) (integrable_mul_star_char f.integrable γ)]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hpt : ∀ x, ‖f (y * x) - f x‖ ≤ K.indicator (fun _ ↦ η) x := fun x ↦ by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]; exact (hy1.2 x hx).le
    · have h1 : f (y * x) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx ⟨(y, y * x), ⟨hy1.1, hmem⟩, by simp⟩
      have h2 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx ⟨(1, x), ⟨mem_of_mem_nhds hU₀_nhds, hmem⟩, by simp⟩
      rw [Set.indicator_of_notMem hx, h1, h2, sub_self, norm_zero]
  calc ‖l1FourierTransform μ f γ‖
      ≤ ‖(γ y : ℂ) - 1‖ * ‖l1FourierTransform μ f γ‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hygt.le
    _ = ‖l1FourierTransform μ (fun x ↦ f (y * x) - f x) γ‖ := by rw [← norm_mul, hmul]
    _ ≤ ∫ x, ‖f (y * x) - f x‖ ∂μ := norm_l1FourierTransform_le μ _ γ
    _ ≤ ∫ x, K.indicator (fun _ ↦ η) x ∂μ := integral_mono (hf1.sub f.integrable).norm
        ((integrableOn_const hK_S.measure_lt_top.ne).integrable_indicator
          hK_S.isClosed.measurableSet) hpt
    _ = η * μ.real K := by
        rw [integral_indicator_const _ hK_S.isClosed.measurableSet, smul_eq_mul, mul_comm]
    _ < η * M := mul_lt_mul_of_pos_left (lt_add_one (μ.real K)) hη
    _ = ε / 2 := by dsimp [η]; field_simp [hM.ne']
    _ < ε := half_lt_self hε

/-- The Riemann–Lebesgue Fourier transform sending `f : C_c(G, ℂ)` to `C₀(PontryaginDual G, ℂ)`. -/
def fourierTransformC₀ (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (f : C_c(G, ℂ)) :
    C₀(PontryaginDual G, ℂ) where
  toFun := l1FourierTransform μ f
  continuous_toFun := continuous_l1FourierTransform f.integrable
  zero_at_infty' := tendsto_l1FourierTransform_cocompact μ f

/-- Definitional unfolding of `fourierTransformC₀`. -/
theorem fourierTransformC₀_def (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (f : C_c(G, ℂ)) (γ : PontryaginDual G) :
    fourierTransformC₀ μ f γ = l1FourierTransform μ f γ := by rfl

/-- Evaluation formula for `fourierTransformC₀`. -/
@[simp, grind =]
theorem fourierTransformC₀_apply (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (f : C_c(G, ℂ)) (γ : PontryaginDual G) :
    fourierTransformC₀ μ f γ = l1FourierTransform μ f γ := by rfl

omit [T2Space G] in
/-- For any character `γ₀`, there exists `f : C_c(G, ℂ)` with `l1FourierTransform μ f γ₀ ≠ 0`. -/
theorem exists_cc_l1FourierTransform_ne_zero (μ : Measure G) [μ.IsHaarMeasure]
    (γ₀ : PontryaginDual G) : ∃ f : C_c(G, ℂ), l1FourierTransform μ f γ₀ ≠ 0 := by
  obtain ⟨g, hg_one, _, hg_supp, hg_range⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : G)))
      isClosed_empty (disjoint_empty _)
  let gC : C_c(G, ℂ) := ⟨⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩,
    HasCompactSupport.of_support_subset_isCompact hg_supp fun x hx ↦
      subset_tsupport g (by simpa using hx)⟩
  refine ⟨mulCharCc γ₀ gC, ?_⟩
  have hval : l1FourierTransform μ (mulCharCc γ₀ gC) γ₀ = ((∫ x, g x ∂μ : ℝ) : ℂ) := by
    rw [l1FourierTransform_def]
    have hpt : (fun x : G ↦ mulCharCc γ₀ gC x * star (γ₀ x : ℂ)) = fun x : G ↦ (g x : ℂ) :=
      funext fun x ↦ by
        rw [mulCharCc_apply, mul_comm (γ₀ x : ℂ), mul_assoc, RCLike.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num; rfl
    rw [hpt]
    exact Complex.ofRealCLM.integral_comp_comm
      (g.continuous.integrable_of_hasCompactSupport hg_supp)
  rw [hval]
  exact Complex.ofReal_ne_zero.mpr
    (g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg_supp
      (fun x ↦ (hg_range x).1) (x := 1) (by simp [hg_one (Set.mem_singleton 1)])).ne'

omit [T2Space G] in
private theorem exists_cc_l1FourierTransform_ne (μ : Measure G) [μ.IsHaarMeasure]
    {γ₁ γ₂ : PontryaginDual G} (hne : γ₁ ≠ γ₂) :
    ∃ f : C_c(G, ℂ), l1FourierTransform μ f γ₁ ≠ l1FourierTransform μ f γ₂ := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hne
  obtain ⟨f, hf⟩ := exists_cc_l1FourierTransform_ne_zero μ γ₁
  by_cases hsame : l1FourierTransform μ f γ₁ = l1FourierTransform μ f γ₂
  · let fy : C_c(G, ℂ) :=
      { toFun x := f (y * x)
        continuous_toFun := f.continuous.comp (continuous_const_mul y)
        hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft y) }
    refine ⟨fy, ?_⟩
    rw [show l1FourierTransform μ fy γ₁ = (γ₁ y : ℂ) * l1FourierTransform μ f γ₁ from
        l1FourierTransform_mul_left μ f y γ₁,
      show l1FourierTransform μ fy γ₂ = (γ₂ y : ℂ) * l1FourierTransform μ f γ₂ from
        l1FourierTransform_mul_left μ f y γ₂, ← hsame]
    exact fun heq ↦ hy (Subtype.ext (mul_right_cancel₀ hf heq))
  · exact ⟨f, hsame⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private theorem l1FourierTransform_add_cc (μ : Measure G) [μ.IsHaarMeasure]
    (f g : C_c(G, ℂ)) (γ : PontryaginDual G) :
    l1FourierTransform μ (f + g : C_c(G, ℂ)) γ =
      l1FourierTransform μ f γ + l1FourierTransform μ g γ := by
  rw [l1FourierTransform_def, l1FourierTransform_def, l1FourierTransform_def,
    ← integral_add (integrable_mul_star_char (f.integrable (μ := μ)) γ)
      (integrable_mul_star_char (g.integrable (μ := μ)) γ)]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; simp [add_mul])

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] in
private theorem l1FourierTransform_smul_cc (μ : Measure G)
    (c : ℂ) (f : C_c(G, ℂ)) (γ : PontryaginDual G) :
    l1FourierTransform μ (c • f : C_c(G, ℂ)) γ = c * l1FourierTransform μ f γ := by
  rw [l1FourierTransform_def, l1FourierTransform_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; simp [mul_assoc])

/-- **Stone–Weierstrass Density in `C₀(PontryaginDual G, ℂ)`**: the Fourier transforms of
compactly supported continuous functions on `G` are uniformly dense in `C₀(PontryaginDual G, ℂ)`. -/
theorem dense_fourierTransformC₀ (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (φ : C₀(PontryaginDual G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C_c(G, ℂ), ∀ γ : PontryaginDual G, ‖l1FourierTransform μ f γ - φ γ‖ < ε := by
  let A : StarSubalgebra ℂ C(OnePoint (PontryaginDual G), ℂ) :=
    { carrier := {h | ∃ (c : ℂ) (f : C_c(G, ℂ)),
        h = ContinuousMap.const (OnePoint (PontryaginDual G)) c +
          (fourierTransformC₀ μ f).toOnePoint}
      mul_mem' := by
        rintro _ _ ⟨c₁, f₁, rfl⟩ ⟨c₂, f₂, rfl⟩
        refine ⟨c₁ * c₂, c₁ • f₂ + c₂ • f₁ + convCc μ f₁ f₂, ?_⟩
        ext x; induction x using OnePoint.rec with
        | infty => simp
        | coe γ =>
          simp only [_root_.mul_apply, _root_.add_apply, ContinuousMap.const_apply,
            ZeroAtInftyContinuousMap.toOnePoint_coe, fourierTransformC₀_apply]
          rw [l1FourierTransform_add_cc μ, l1FourierTransform_add_cc μ,
            l1FourierTransform_smul_cc μ, l1FourierTransform_smul_cc μ,
            l1FourierTransform_convCc μ]; ring
      one_mem' := ⟨1, 0, by ext x; induction x using OnePoint.rec <;> simp⟩
      add_mem' := by
        rintro _ _ ⟨c₁, f₁, rfl⟩ ⟨c₂, f₂, rfl⟩
        refine ⟨c₁ + c₂, f₁ + f₂, ?_⟩
        ext x; induction x using OnePoint.rec with
        | infty => simp
        | coe γ =>
          simp only [_root_.add_apply, ContinuousMap.const_apply,
            ZeroAtInftyContinuousMap.toOnePoint_coe, fourierTransformC₀_apply]
          rw [l1FourierTransform_add_cc μ]; ring
      zero_mem' := ⟨0, 0, by ext x; induction x using OnePoint.rec <;> simp⟩
      algebraMap_mem' := fun c ↦ ⟨c, 0, by ext x; induction x using OnePoint.rec <;> simp⟩
      star_mem' := by
        rintro _ ⟨c, f, rfl⟩
        refine ⟨star c, involutionCc f, ?_⟩
        ext x; induction x using OnePoint.rec with
        | infty => simp
        | coe γ =>
          simp only [ContinuousMap.star_apply, _root_.add_apply, ContinuousMap.const_apply,
            ZeroAtInftyContinuousMap.toOnePoint_coe, fourierTransformC₀_apply, star_add]
          rw [l1FourierTransform_involutionCc μ f γ] }
  have hsep : A.SeparatesPoints := by
    have hmemA : ∀ f : C_c(G, ℂ), (fourierTransformC₀ μ f).toOnePoint ∈ A := fun f ↦
      ⟨0, f, by ext z; simp⟩
    intro x y hxy; induction x using OnePoint.rec with
    | infty => induction y using OnePoint.rec with
      | infty => exact (hxy rfl).elim
      | coe γ =>
        obtain ⟨f, hf⟩ := exists_cc_l1FourierTransform_ne_zero μ γ
        exact ⟨_, ⟨_, hmemA f, rfl⟩, by simpa using hf.symm⟩
    | coe γ₁ => induction y using OnePoint.rec with
      | infty =>
        obtain ⟨f, hf⟩ := exists_cc_l1FourierTransform_ne_zero μ γ₁
        exact ⟨_, ⟨_, hmemA f, rfl⟩, by simpa using hf⟩
      | coe γ₂ =>
        obtain ⟨f, hf⟩ := exists_cc_l1FourierTransform_ne μ fun h ↦ hxy (congrArg OnePoint.some h)
        exact ⟨_, ⟨_, hmemA f, rfl⟩, by simpa using hf⟩
  have hmem : φ.toOnePoint ∈ A.topologicalClosure :=
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep) ▸
      Set.mem_univ _
  obtain ⟨h, hdist, ⟨c, f, rfl⟩⟩ :=
    (Metric.nhds_basis_ball.frequently_iff.mp (mem_closure_iff_frequently.mp hmem))
      (ε / 2) (half_pos hε)
  rw [Metric.mem_ball, dist_eq_norm, ContinuousMap.norm_lt_iff _ (half_pos hε)] at hdist
  have hc_lt : ‖c‖ < ε / 2 := by simpa using hdist (OnePoint.infty : OnePoint (PontryaginDual G))
  refine ⟨f, fun γ ↦ ?_⟩
  have hγ_lt : ‖c + l1FourierTransform μ f γ - φ γ‖ < ε / 2 := by simpa using hdist γ
  rw [show l1FourierTransform μ f γ - φ γ = (c + l1FourierTransform μ f γ - φ γ) - c by ring]
  exact (norm_sub_le _ _).trans_lt (by linarith)

end RiemannLebesgueAndDensity

/-! ### Section 3: Bochner Measures and the Dual Haar Measure -/

section DualMeasure

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

private def mulAddToHom (H : Type*) [CommGroup H] [TopologicalSpace H] :
    Multiplicative (Additive H) →ₜ* H where
  toFun x := x.toAdd.toMul; map_one' := rfl; map_mul' _ _ := rfl; continuous_toFun := continuous_id

private def mulAddOfHom (H : Type*) [CommGroup H] [TopologicalSpace H] :
    H →ₜ* Multiplicative (Additive H) where
  toFun x := Multiplicative.ofAdd (Additive.ofMul x)
  map_one' := rfl; map_mul' _ _ := rfl; continuous_toFun := continuous_id

omit [LocallyCompactSpace G] [T2Space G] in
private theorem isPositiveDefiniteSub_convCc_involutionCc (μ : Measure G) [μ.IsHaarMeasure]
    (f : C_c(G, ℂ)) :
    TauCeti.IsPositiveDefiniteSub (fun a : Additive G ↦ convCc μ f (involutionCc f) a.toMul) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]; intro n c v
  have hterm : ∀ i j : Fin n,
      c i * conj (c j) * convCc μ f (involutionCc f) (v i - v j).toMul =
        ∫ y, (c i * f ((v i).toMul * y)) * conj (c j * f ((v j).toMul * y)) ∂μ := fun i j ↦ by
    rw [convCc_apply, ← integral_const_mul, ← MeasureTheory.integral_mul_left_eq_self
      (fun y : G ↦ c i * conj (c j) * (f y * (involutionCc f) (y⁻¹ * (v i - v j).toMul)))
      (v i).toMul (μ := μ)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [involutionCc_apply, RCLike.star_def, _root_.map_mul (starRingEnd ℂ)]
    have harg : (((v i).toMul * y)⁻¹ * (v i - v j).toMul)⁻¹ = (v j).toMul * y := by
      rw [show (v i - v j).toMul = (v i).toMul * ((v j).toMul)⁻¹ by
        simp [sub_eq_add_neg, toMul_add, toMul_neg]]; group
    rw [harg]; ring
  simp_rw [hterm]
  have hint_ij : ∀ i j : Fin n, Integrable (fun y : G ↦
      (c i * f ((v i).toMul * y)) * conj (c j * f ((v j).toMul * y))) μ := fun i j ↦
    ((continuous_const.mul (f.continuous.comp (continuous_const_mul _))).mul
      (Complex.continuous_conj.comp (continuous_const.mul
        (f.continuous.comp (continuous_const_mul _))))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right
        ((f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft (v i).toMul)).mul_left))
  have hsum_eq : (∑ i : Fin n, ∑ j : Fin n,
      ∫ y, (c i * f ((v i).toMul * y)) * conj (c j * f ((v j).toMul * y)) ∂μ) =
      ∫ y, Complex.ofRealCLM (‖∑ i : Fin n, c i * f ((v i).toMul * y)‖ ^ 2) ∂μ := by
    simp_rw [show ∀ i : Fin n,
      (∑ j : Fin n, ∫ y, (c i * f ((v i).toMul * y)) * conj (c j * f ((v j).toMul * y)) ∂μ) =
        ∫ y, ∑ j : Fin n, (c i * f ((v i).toMul * y)) * conj (c j * f ((v j).toMul * y)) ∂μ from
      fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j).symm]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [show (∑ i : Fin n, ∑ j : Fin n,
          (c i * f ((v i).toMul * y)) * conj (c j * f ((v j).toMul * y))) =
        (∑ i : Fin n, c i * f ((v i).toMul * y)) *
          conj (∑ j : Fin n, c j * f ((v j).toMul * y)) from by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofRealCLM_apply]
  have hint_sq : Integrable (fun y : G ↦ ‖∑ i : Fin n, c i * f ((v i).toMul * y)‖ ^ 2) μ := by
    refine ((continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (f.continuous.comp (continuous_const_mul _))).norm.pow
        2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (Finset.isCompact_biUnion Finset.univ fun i _ ↦
          f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft (v i).toMul)) fun y hy ↦ ?_)
    simp only [Function.mem_support, ne_eq] at hy
    by_contra hnot; apply hy
    have hsum0 : ∑ i : Fin n, c i * f ((v i).toMul * y) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      simp [image_eq_zero_of_notMem_tsupport (f := fun z ↦ f ((v i).toMul * z)) fun hmem ↦
        hnot (Set.mem_biUnion (Finset.mem_univ i) hmem)]
    simp [hsum0]
  rw [hsum_eq, Complex.ofRealCLM.integral_comp_comm hint_sq, Complex.ofRealCLM_apply]
  exact Complex.zero_le_real.mpr (integral_nonneg fun _ ↦ sq_nonneg _)

omit [T2Space G] in
private theorem exists_bochnerMeasure_convCc [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    ∃ ν : FiniteMeasure (PontryaginDual G),
      ν.toMeasure.InnerRegular ∧
      ∀ x : G, convCc μ f (involutionCc f) x = ∫ γ, (γ x : ℂ) ∂ν.toMeasure := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative (Additive G))) :=
    borel (PontryaginDual (Multiplicative (Additive G)))
  have hborel : BorelSpace (PontryaginDual (Multiplicative (Additive G))) := ⟨rfl⟩
  obtain ⟨ν₀, hν₀_reg, hν₀_eq⟩ := (isPositiveDefiniteSub_convCc_involutionCc μ f)
    |>.exists_pontryaginMeasureTransform_eq_of_continuousAt
      ((convCc μ f (involutionCc f)).continuous.comp continuous_toMul).continuousAt
  let mapDual : PontryaginDual (Multiplicative (Additive G)) →ₜ* PontryaginDual G :=
    PontryaginDual.map (mulAddOfHom G)
  refine ⟨ν₀.map mapDual,
    by rw [FiniteMeasure.toMeasure_map]; exact .map_of_continuous (map_continuous mapDual),
    fun x ↦ ?_⟩
  rw [FiniteMeasure.toMeasure_map,
    integral_map (map_continuous mapDual).measurable.aemeasurable
      (TauCeti.PontryaginDual.continuous_coe_eval_const x).aestronglyMeasurable]
  change convCc μ f (involutionCc f) x =
    ∫ χ, (χ (Multiplicative.ofAdd (Additive.ofMul x)) : ℂ) ∂ν₀.toMeasure
  rw [← FiniteMeasure.pontryaginMeasureTransform_apply, hν₀_eq]; rfl

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem ext_finiteMeasure_of_forall_integral_char_eq [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] {ν₁ ν₂ : FiniteMeasure (PontryaginDual G)}
    [ν₁.toMeasure.InnerRegular] [ν₂.toMeasure.InnerRegular]
    (h : ∀ x : G, (∫ γ, (γ x : ℂ) ∂ν₁.toMeasure) = ∫ γ, (γ x : ℂ) ∂ν₂.toMeasure) :
    ν₁ = ν₂ := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative (Additive G))) :=
    borel (PontryaginDual (Multiplicative (Additive G)))
  have hborel : BorelSpace (PontryaginDual (Multiplicative (Additive G))) := ⟨rfl⟩
  let toAddDual : PontryaginDual G →ₜ* PontryaginDual (Multiplicative (Additive G)) :=
    PontryaginDual.map (mulAddToHom G)
  let fromAddDual : PontryaginDual (Multiplicative (Additive G)) →ₜ* PontryaginDual G :=
    PontryaginDual.map (mulAddOfHom G)
  have hμ₁_reg : (ν₁.map toAddDual).toMeasure.InnerRegular := by
    rw [FiniteMeasure.toMeasure_map]; exact .map_of_continuous (map_continuous toAddDual)
  have hμ₂_reg : (ν₂.map toAddDual).toMeasure.InnerRegular := by
    rw [FiniteMeasure.toMeasure_map]; exact .map_of_continuous (map_continuous toAddDual)
  have heq_add : ν₁.map toAddDual = ν₂.map toAddDual := by
    refine FiniteMeasure.ext_of_forall_pontryaginMeasureTransform_eq_of_innerRegular fun a ↦ ?_
    rw [FiniteMeasure.pontryaginMeasureTransform_apply,
      FiniteMeasure.pontryaginMeasureTransform_apply, FiniteMeasure.toMeasure_map,
      FiniteMeasure.toMeasure_map,
      integral_map (map_continuous toAddDual).measurable.aemeasurable
        (TauCeti.PontryaginDual.continuous_coe_eval_const _).aestronglyMeasurable,
      integral_map (map_continuous toAddDual).measurable.aemeasurable
        (TauCeti.PontryaginDual.continuous_coe_eval_const _).aestronglyMeasurable]
    exact h a.toMul
  apply FiniteMeasure.toMeasure_injective
  have hrec : ∀ ν : FiniteMeasure (PontryaginDual G),
      ((ν.map toAddDual).map fromAddDual).toMeasure = ν.toMeasure := fun ν ↦ by
    rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map,
      Measure.map_map (map_continuous fromAddDual).measurable (map_continuous toAddDual).measurable]
    exact Measure.map_id
  rw [← hrec ν₁, ← hrec ν₂]; exact congrArg (fun ρ ↦ (ρ.map fromAddDual).toMeasure) heq_add

private theorem aestronglyMeasurable_prod_of_continuous {X Y : Type*}
    [TopologicalSpace X] [RegularSpace X] [LocallyCompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [RegularSpace Y] [LocallyCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ρ₁ : Measure X} {ρ₂ : Measure Y}
    [IsFiniteMeasure ρ₁] [ρ₁.InnerRegular] [IsFiniteMeasure ρ₂] [ρ₂.InnerRegular]
    {F : X × Y → ℂ} (hF : Continuous F) : AEStronglyMeasurable F (ρ₁.prod ρ₂) := by
  choose K₀ _ hK₀_comp _ hK₀_lt using fun n : ℕ ↦
    MeasurableSet.univ.exists_isCompact_isClosed_sdiff_lt (μ := ρ₁)
      (measure_ne_top ρ₁ Set.univ) (ε := (n + 1 : ℝ≥0∞)⁻¹) (by simp)
  choose L₀ _ hL₀_comp _ hL₀_lt using fun n : ℕ ↦
    MeasurableSet.univ.exists_isCompact_isClosed_sdiff_lt (μ := ρ₂)
      (measure_ne_top ρ₂ Set.univ) (ε := (n + 1 : ℝ≥0∞)⁻¹) (by simp)
  let K : ℕ → Set X := fun n ↦ ⋃ i ≤ n, K₀ i; let L : ℕ → Set Y := fun n ↦ ⋃ i ≤ n, L₀ i
  choose χ hχ1 _ hχs _ using fun n : ℕ ↦ exists_continuous_one_zero_of_isCompact
    (((Set.finite_le_nat n).isCompact_biUnion fun i _ ↦ hK₀_comp i).prod
      ((Set.finite_le_nat n).isCompact_biUnion fun i _ ↦ hL₀_comp i))
    isClosed_empty (disjoint_empty _)
  have hsm : ∀ n, AEStronglyMeasurable (fun p : X × Y ↦ (χ n p : ℂ) * F p) (ρ₁.prod ρ₂) := fun n ↦
    (((hχs n).comp_left Complex.ofReal_zero).mul_right.stronglyMeasurable_of_prod
      ((Complex.continuous_ofReal.comp (χ n).continuous).mul hF)).aestronglyMeasurable
  have htend : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ρ₂ Set.univ + ρ₁ Set.univ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      atTop (𝓝 0) := by
    have h0 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa using (ENNReal.Tendsto.mul_const h0 (Or.inr (measure_ne_top ρ₂ Set.univ))).add
      (ENNReal.Tendsto.const_mul h0 (Or.inr (measure_ne_top ρ₁ Set.univ)))
  have hSc : (ρ₁.prod ρ₂) (⋃ n, K n ×ˢ L n)ᶜ = 0 := by
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto' htend fun n ↦ ?_)
    have hsub : (⋃ n, K n ×ˢ L n)ᶜ ⊆
        (Set.univ \ K₀ n) ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.univ \ L₀ n) := fun p hp ↦ by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_prod, not_and_or] at hp
      rcases hp n with hx | hy
      · exact Or.inl ⟨⟨trivial, fun h ↦ hx (Set.mem_iUnion₂.mpr ⟨n, le_rfl, h⟩)⟩, trivial⟩
      · exact Or.inr ⟨trivial, ⟨trivial, fun h ↦ hy (Set.mem_iUnion₂.mpr ⟨n, le_rfl, h⟩)⟩⟩
    calc (ρ₁.prod ρ₂) (⋃ n, K n ×ˢ L n)ᶜ
        ≤ (ρ₁.prod ρ₂) ((Set.univ \ K₀ n) ×ˢ Set.univ) +
            (ρ₁.prod ρ₂) (Set.univ ×ˢ (Set.univ \ L₀ n)) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = ρ₁ (Set.univ \ K₀ n) * ρ₂ Set.univ + ρ₁ Set.univ * ρ₂ (Set.univ \ L₀ n) := by
          rw [Measure.prod_prod, Measure.prod_prod]
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ρ₂ Set.univ + ρ₁ Set.univ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr
          · simpa [Nat.cast_add, Nat.cast_one] using (hK₀_lt n).le
          · simpa [Nat.cast_add, Nat.cast_one] using (hL₀_lt n).le
  refine aestronglyMeasurable_of_tendsto_ae atTop hsm <|
    (show ∀ᵐ p ∂(ρ₁.prod ρ₂), p ∈ ⋃ n, K n ×ˢ L n by rw [ae_iff]; simpa [Set.compl_def] using hSc)
      |>.mono fun p hp ↦ ?_
  rcases Set.mem_iUnion.mp hp with ⟨N, hNx, hNy⟩
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  have hmem : p ∈ K k ×ˢ L k :=
    ⟨let ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hNx; Set.mem_iUnion₂.mpr ⟨i, hi.trans hk, hxi⟩,
     let ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hNy; Set.mem_iUnion₂.mpr ⟨i, hi.trans hk, hyi⟩⟩
  have h1 : χ k p = 1 := hχ1 k (by simpa [K, L] using hmem)
  dsimp only; rw [h1, Complex.ofReal_one, one_mul]

private def bochnerMeasure [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) : FiniteMeasure (PontryaginDual G) :=
  (exists_bochnerMeasure_convCc μ f).choose

omit [T2Space G] in
private theorem bochnerMeasure_innerRegular [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    (bochnerMeasure μ f).toMeasure.InnerRegular :=
  (exists_bochnerMeasure_convCc μ f).choose_spec.1

omit [T2Space G] in
private theorem bochnerMeasure_transform [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) (x : G) :
    convCc μ f (involutionCc f) x = ∫ γ, (γ x : ℂ) ∂(bochnerMeasure μ f).toMeasure :=
  (exists_bochnerMeasure_convCc μ f).choose_spec.2 x

private theorem bochnerMeasure_withDensity_eq [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (f g : C_c(G, ℂ)) :
    (bochnerMeasure μ f).toMeasure.withDensity
        (fun γ ↦ ENNReal.ofReal (‖l1FourierTransform μ g γ‖ ^ 2)) =
      (bochnerMeasure μ g).toMeasure.withDensity
        (fun γ ↦ ENNReal.ofReal (‖l1FourierTransform μ f γ‖ ^ 2)) := by
  have hmake : ∀ (a b : C_c(G, ℂ)), ∃ (M : FiniteMeasure (PontryaginDual G)),
      M.toMeasure = (bochnerMeasure μ a).toMeasure.withDensity
        (fun γ ↦ ENNReal.ofReal (‖l1FourierTransform μ b γ‖ ^ 2)) ∧
      M.toMeasure.InnerRegular ∧
      ∀ x : G, (∫ γ, (γ x : ℂ) ∂M.toMeasure) =
        convCc μ (convCc μ b (involutionCc b)) (convCc μ a (involutionCc a)) x := fun a b ↦ by
    let w : PontryaginDual G → ℝ := fun γ ↦ ‖l1FourierTransform μ b γ‖ ^ 2
    have hw_cont : Continuous w := (continuous_l1FourierTransform b.integrable).norm.pow 2
    let m : Measure (PontryaginDual G) :=
      (bochnerMeasure μ a).toMeasure.withDensity (fun γ ↦ ENNReal.ofReal (w γ))
    have hm_fin : IsFiniteMeasure m := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      refine lt_of_le_of_lt (lintegral_mono fun γ ↦ ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (norm_l1FourierTransform_le μ b γ) 2)) ?_
      rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hreg_a : (bochnerMeasure μ a).toMeasure.InnerRegular := bochnerMeasure_innerRegular μ a
    refine ⟨⟨m, hm_fin⟩, rfl, (withDensity_absolutelyContinuous _ _).innerRegular, fun x ↦ ?_⟩
    change ∫ γ, (γ x : ℂ) ∂m = _
    rw [integral_withDensity_eq_integral_toReal_smul hw_cont.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    let h : C_c(G, ℂ) := convCc μ b (involutionCc b)
    rw [show (fun γ : PontryaginDual G ↦ (ENNReal.ofReal (w γ)).toReal • (γ x : ℂ)) =
        fun γ : PontryaginDual G ↦ ∫ y, h y * (γ (y⁻¹ * x) : ℂ) ∂μ from funext fun γ ↦ by
      rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul,
        show ((w γ : ℝ) : ℂ) = l1FourierTransform μ h γ by
          rw [l1FourierTransform_convCc μ, l1FourierTransform_involutionCc μ,
            RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
        l1FourierTransform_def, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [_root_.map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, RCLike.star_def]; ring]
    let K : Set G := tsupport h; have hfinK : Fact (μ K < ∞) := ⟨h.hasCompactSupport.measure_lt_top⟩
    simp_rw [show ∀ γ : PontryaginDual G,
        (∫ y, h y * (γ (y⁻¹ * x) : ℂ) ∂μ) = ∫ y in K, h y * (γ (y⁻¹ * x) : ℂ) ∂μ from fun γ ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport hy]).symm]
    have hjoint_cont : Continuous (fun p : PontryaginDual G × G ↦ h p.2 * (p.1 (p.2⁻¹ * x) : ℂ)) :=
      (h.continuous.comp continuous_snd).mul
        (continuous_subtypeVal.comp ((continuous_eval (F := G →ₜ* Circle)).comp
          (continuous_fst.prodMk (continuous_snd.inv.mul continuous_const))))
    have hjoint_int : Integrable (fun p : PontryaginDual G × G ↦ h p.2 * (p.1 (p.2⁻¹ * x) : ℂ))
        ((bochnerMeasure μ a).toMeasure.prod (μ.restrict K)) := by
      obtain ⟨B, hB⟩ := h.continuous.bounded_above_of_compact_support h.hasCompactSupport
      exact Integrable.of_bound (aestronglyMeasurable_prod_of_continuous hjoint_cont) B
        (.of_forall fun p ↦ by rw [norm_mul, Circle.norm_coe, mul_one]; exact hB p.2)
    rw [integral_integral_swap hjoint_int,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport hy], convCc_apply]
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [integral_const_mul, ← bochnerMeasure_transform μ a (y⁻¹ * x)])
  obtain ⟨M₁, hM₁_eq, hM₁_reg, hM₁_tr⟩ := hmake f g
  obtain ⟨M₂, hM₂_eq, hM₂_reg, hM₂_tr⟩ := hmake g f
  have hM_eq : M₁ = M₂ := ext_finiteMeasure_of_forall_integral_char_eq fun x ↦ by
    rw [hM₁_tr x, hM₂_tr x, convCc_comm μ]
  rw [← hM₁_eq, ← hM₂_eq, hM_eq]

omit [T2Space G] in
private theorem bochnerMeasure_mulCharCc [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure]
    (χ : PontryaginDual G) (f : C_c(G, ℂ)) :
    (bochnerMeasure μ (mulCharCc χ f)).toMeasure =
      (bochnerMeasure μ f).toMeasure.map (fun γ : PontryaginDual G ↦ χ * γ) := by
  let M : FiniteMeasure (PontryaginDual G) :=
    (bochnerMeasure μ f).map (fun γ : PontryaginDual G ↦ χ * γ)
  have hreg_f : (bochnerMeasure μ f).toMeasure.InnerRegular := bochnerMeasure_innerRegular μ f
  have hreg_cf : (bochnerMeasure μ (mulCharCc χ f)).toMeasure.InnerRegular :=
    bochnerMeasure_innerRegular μ (mulCharCc χ f)
  have hM_reg : M.toMeasure.InnerRegular := by
    rw [FiniteMeasure.toMeasure_map]; exact .map_of_continuous (continuous_const_mul χ)
  have heq : bochnerMeasure μ (mulCharCc χ f) = M := by
    refine ext_finiteMeasure_of_forall_integral_char_eq fun x ↦ ?_
    rw [← bochnerMeasure_transform μ (mulCharCc χ f) x, FiniteMeasure.toMeasure_map,
      integral_map (continuous_const_mul χ).measurable.aemeasurable
        (TauCeti.PontryaginDual.continuous_coe_eval_const x).aestronglyMeasurable]
    change _ = ∫ γ, (χ x : ℂ) * (γ x : ℂ) ∂(bochnerMeasure μ f).toMeasure
    rw [integral_const_mul, ← bochnerMeasure_transform μ f x, convCc_apply, convCc_apply,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [involutionCc_apply, involutionCc_apply, mulCharCc_apply, mulCharCc_apply,
      star_mul']
    have hχarg : star ((χ (y⁻¹ * x)⁻¹ : Circle) : ℂ) = (χ x : ℂ) * star (χ y : ℂ) := by
      rw [show (y⁻¹ * x)⁻¹ = x⁻¹ * y by group, _root_.map_mul, map_inv, Circle.coe_mul,
        Circle.coe_inv_eq_conj, star_mul', ← RCLike.star_def, star_star, mul_comm]
    have hunit : (χ y : ℂ) * star (χ y : ℂ) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
    rw [hχarg]; calc (χ y : ℂ) * f y * ((χ x : ℂ) * star (χ y : ℂ) * star (f (y⁻¹ * x)⁻¹))
        = ((χ y : ℂ) * star (χ y : ℂ)) * ((χ x : ℂ) * (f y * star (f (y⁻¹ * x)⁻¹))) := by ring
      _ = (χ x : ℂ) * (f y * star (f (y⁻¹ * x)⁻¹)) := by rw [hunit, one_mul]
  rw [heq, FiniteMeasure.toMeasure_map]

private theorem exists_fin_cc_sum_norm_sq_pos (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {K : Set (PontryaginDual G)} (hK : IsCompact K) :
    ∃ (n : ℕ) (f : Fin n → C_c(G, ℂ)),
      ∀ γ ∈ K, 0 < ∑ i : Fin n, ‖l1FourierTransform μ (f i) γ‖ ^ 2 := by
  classical
  have hcov : ∀ γ ∈ K, ∃ f : C_c(G, ℂ), 0 < ‖l1FourierTransform μ f γ‖ ^ 2 := fun γ _ ↦ by
    obtain ⟨f, hf⟩ := exists_cc_l1FourierTransform_ne_zero μ γ
    exact ⟨f, pow_pos (norm_pos_iff.mpr hf) 2⟩
  choose g hg using hcov
  let U : ∀ γ, γ ∈ K → Set (PontryaginDual G) := fun γ hγ ↦
    {χ | 0 < ‖l1FourierTransform μ (g γ hγ) χ‖ ^ 2}
  have hU_open : ∀ γ (hγ : γ ∈ K), IsOpen (U γ hγ) := fun γ hγ ↦
    isOpen_lt continuous_const ((continuous_l1FourierTransform (g γ hγ).integrable).norm.pow 2)
  obtain ⟨t, htK, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (c := fun γ ↦ if hγ : γ ∈ K then U γ hγ else ∅)
    (fun γ hγ ↦ by simpa [hγ] using hU_open γ hγ)
    (fun γ hγ ↦ Set.mem_iUnion₂.mpr ⟨γ, hγ, by rw [dite_eq_left hγ]; exact hg γ hγ⟩)
  let s : Finset (PontryaginDual G) := ht_fin.toFinset; let e : Fin s.card ≃ s := (s.equivFin).symm
  let F : Fin s.card → C_c(G, ℂ) :=
      fun i ↦ g (e i).val (htK (ht_fin.mem_toFinset.mp (e i).property))
  refine ⟨s.card, F, fun γ hγK ↦ ?_⟩
  obtain ⟨χ, hχt, hγU⟩ := Set.mem_iUnion₂.mp (ht_cov hγK)
  have hχK : χ ∈ K := htK hχt; rw [dite_eq_left hχK] at hγU
  let i₀ : Fin s.card := e.symm ⟨χ, ht_fin.mem_toFinset.mpr hχt⟩
  exact lt_of_lt_of_le ((show F i₀ = g χ hχK by dsimp [F, i₀]; congr 1; simp) ▸ hγU)
    (Finset.single_le_sum (f := fun i : Fin s.card ↦ ‖l1FourierTransform μ (F i) γ‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
private theorem continuous_div_sum_norm_sq (ψ : C_c(PontryaginDual G, ℝ))
    {D : PontryaginDual G → ℝ} (hD_cont : Continuous D) (hD_pos : ∀ γ ∈ tsupport ψ, 0 < D γ) :
    Continuous (fun γ ↦ ψ γ / D γ) := by
  rw [continuous_iff_continuousAt]; intro γ
  by_cases hγ : γ ∈ tsupport ψ
  · exact ψ.continuous.continuousAt.div hD_cont.continuousAt (hD_pos γ hγ).ne'
  · exact (continuousAt_const (y := (0 : ℝ))).congr <| Filter.EventuallyEq.symm <|
      Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hγ) fun χ hχ ↦ by
        simp [image_eq_zero_of_notMem_tsupport hχ]

private theorem bochnerMeasure_swap_integral [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (a b : C_c(G, ℂ)) (Q : PontryaginDual G → ℝ) :
    (∫ γ, Q γ * ‖l1FourierTransform μ b γ‖ ^ 2 ∂(bochnerMeasure μ a).toMeasure) =
      ∫ γ, Q γ * ‖l1FourierTransform μ a γ‖ ^ 2 ∂(bochnerMeasure μ b).toMeasure := by
  have hm : ∀ c : C_c(G, ℂ),
      Measurable (fun γ ↦ ENNReal.ofReal (‖l1FourierTransform μ c γ‖ ^ 2)) := fun c ↦
    ((continuous_l1FourierTransform (c.integrable (μ := μ))).norm.pow 2).measurable.ennreal_ofReal
  have h3 := congrArg (fun ρ ↦ ∫ γ, Q γ ∂ρ) (bochnerMeasure_withDensity_eq μ a b)
  rw [integral_withDensity_eq_integral_toReal_smul (hm b)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (hm a)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h3
  convert h3 using 1 <;> exact integral_congr_ae (.of_forall fun γ ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _), mul_comm])

private theorem sum_integral_div_bochnerMeasure_eq [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ψ : C_c(PontryaginDual G, ℝ)) {n m : ℕ} (f : Fin n → C_c(G, ℂ)) (g : Fin m → C_c(G, ℂ))
    (hf : ∀ γ ∈ tsupport ψ, 0 < ∑ i : Fin n, ‖l1FourierTransform μ (f i) γ‖ ^ 2)
    (hg : ∀ γ ∈ tsupport ψ, 0 < ∑ j : Fin m, ‖l1FourierTransform μ (g j) γ‖ ^ 2) :
    (∑ i : Fin n, ∫ γ, (ψ γ / ∑ k : Fin n, ‖l1FourierTransform μ (f k) γ‖ ^ 2)
        ∂(bochnerMeasure μ (f i)).toMeasure) =
      ∑ j : Fin m, ∫ γ, (ψ γ / ∑ l : Fin m, ‖l1FourierTransform μ (g l) γ‖ ^ 2)
        ∂(bochnerMeasure μ (g j)).toMeasure := by
  let Df : PontryaginDual G → ℝ := fun γ ↦ ∑ k : Fin n, ‖l1FourierTransform μ (f k) γ‖ ^ 2
  let Dg : PontryaginDual G → ℝ := fun γ ↦ ∑ l : Fin m, ‖l1FourierTransform μ (g l) γ‖ ^ 2
  have hcf : ∀ k : Fin n, Continuous (fun γ ↦ ‖l1FourierTransform μ (f k) γ‖ ^ 2) := fun k ↦
    (continuous_l1FourierTransform ((f k).integrable (μ := μ))).norm.pow 2
  have hcg : ∀ l : Fin m, Continuous (fun γ ↦ ‖l1FourierTransform μ (g l) γ‖ ^ 2) := fun l ↦
    (continuous_l1FourierTransform ((g l).integrable (μ := μ))).norm.pow 2
  let Q : PontryaginDual G → ℝ := fun γ ↦ ψ γ / (Df γ * Dg γ)
  have hQ_supp : HasCompactSupport Q := HasCompactSupport.of_support_subset_isCompact
    ψ.hasCompactSupport fun γ hγ ↦ subset_tsupport ψ fun h0 ↦ hγ (by simp [Q, h0])
  have hQ_cont : Continuous Q := continuous_div_sum_norm_sq ψ
    ((continuous_finsetSum Finset.univ fun k _ ↦ hcf k).mul
      (continuous_finsetSum Finset.univ fun l _ ↦ hcg l)) fun γ hγ ↦ mul_pos (hf γ hγ) (hg γ hγ)
  calc (∑ i : Fin n, ∫ γ, (ψ γ / Df γ) ∂(bochnerMeasure μ (f i)).toMeasure)
      = ∑ i : Fin n, ∫ γ, (∑ j : Fin m, Q γ * ‖l1FourierTransform μ (g j) γ‖ ^ 2)
          ∂(bochnerMeasure μ (f i)).toMeasure :=
        Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (.of_forall fun γ ↦ by
          dsimp only; rw [← Finset.mul_sum]
          by_cases hγ : γ ∈ tsupport ψ
          · change ψ γ / Df γ = ψ γ / (Df γ * Dg γ) * Dg γ
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (hg γ hγ).ne']
          · simp [Q, image_eq_zero_of_notMem_tsupport hγ])
    _ = ∑ i : Fin n, ∑ j : Fin m,
          ∫ γ, Q γ * ‖l1FourierTransform μ (g j) γ‖ ^ 2 ∂(bochnerMeasure μ (f i)).toMeasure :=
        Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦
          (hQ_cont.mul (hcg j)).integrable_of_hasCompactSupport
            (HasCompactSupport.mul_right hQ_supp)
    _ = ∑ j : Fin m, ∑ i : Fin n,
          ∫ γ, Q γ * ‖l1FourierTransform μ (f i) γ‖ ^ 2 ∂(bochnerMeasure μ (g j)).toMeasure := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
          bochnerMeasure_swap_integral μ (f i) (g j) Q
    _ = ∑ j : Fin m, ∫ γ, (∑ i : Fin n, Q γ * ‖l1FourierTransform μ (f i) γ‖ ^ 2)
          ∂(bochnerMeasure μ (g j)).toMeasure :=
        Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum Finset.univ fun i _ ↦
          (hQ_cont.mul (hcf i)).integrable_of_hasCompactSupport
            (HasCompactSupport.mul_right hQ_supp)).symm
    _ = ∑ j : Fin m, ∫ γ, (ψ γ / Dg γ) ∂(bochnerMeasure μ (g j)).toMeasure :=
        Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (.of_forall fun γ ↦ by
          dsimp only; rw [← Finset.mul_sum]
          by_cases hγ : γ ∈ tsupport ψ
          · change ψ γ / (Df γ * Dg γ) * Df γ = ψ γ / Dg γ
            rw [mul_comm (Df γ) (Dg γ), div_mul_eq_mul_div, mul_div_mul_right _ _ (hf γ hγ).ne']
          · simp [Q, image_eq_zero_of_notMem_tsupport hγ])

private def dualFunctionalAux [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ψ : C_c(PontryaginDual G, ℝ)) : ℝ :=
  let h := exists_fin_cc_sum_norm_sq_pos μ ψ.hasCompactSupport
  let n := h.choose; let f := h.choose_spec.choose
  ∑ i : Fin n, ∫ γ, (ψ γ / ∑ k : Fin n, ‖l1FourierTransform μ (f k) γ‖ ^ 2)
    ∂(bochnerMeasure μ (f i)).toMeasure

private theorem dualFunctionalAux_eq [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ψ : C_c(PontryaginDual G, ℝ)) {n : ℕ} (f : Fin n → C_c(G, ℂ))
    (hf : ∀ γ ∈ tsupport ψ, 0 < ∑ i : Fin n, ‖l1FourierTransform μ (f i) γ‖ ^ 2) :
    dualFunctionalAux μ ψ =
      ∑ i : Fin n, ∫ γ, (ψ γ / ∑ k : Fin n, ‖l1FourierTransform μ (f k) γ‖ ^ 2)
        ∂(bochnerMeasure μ (f i)).toMeasure :=
  sum_integral_div_bochnerMeasure_eq μ ψ _ f
    (exists_fin_cc_sum_norm_sq_pos μ ψ.hasCompactSupport).choose_spec.choose_spec hf

private def dualPositiveLinearMap [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    C_c(PontryaginDual G, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := dualFunctionalAux μ
      map_add' := fun ψ₁ ψ₂ ↦ by
        obtain ⟨n, f, hf⟩ := exists_fin_cc_sum_norm_sq_pos μ
          (ψ₁.hasCompactSupport.union ψ₂.hasCompactSupport)
        rw [dualFunctionalAux_eq μ (ψ₁ + ψ₂) f
            (fun γ hγ ↦ hf γ (tsupport_add (f := ⇑ψ₁) (g := ⇑ψ₂) hγ)),
          dualFunctionalAux_eq μ ψ₁ f (fun γ hγ ↦ hf γ (Or.inl hγ)),
          dualFunctionalAux_eq μ ψ₂ f (fun γ hγ ↦ hf γ (Or.inr hγ)), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        let D : PontryaginDual G → ℝ := fun γ ↦ ∑ k : Fin n, ‖l1FourierTransform μ (f k) γ‖ ^ 2
        have hD_cont : Continuous D := continuous_finsetSum Finset.univ fun k _ ↦
          (continuous_l1FourierTransform (f k).integrable).norm.pow 2
        have hint : ∀ (ψ : C_c(PontryaginDual G, ℝ)), tsupport ψ ⊆ tsupport ψ₁ ∪ tsupport ψ₂ →
            Integrable (fun γ ↦ ψ γ / D γ) (bochnerMeasure μ (f i)).toMeasure := fun ψ hψK ↦
          (continuous_div_sum_norm_sq ψ hD_cont fun γ hγ ↦ hf γ (hψK hγ))
            |>.integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun γ hγ ↦
                subset_tsupport ψ fun h0 ↦ hγ (by simp [h0]))
        rw [← integral_add (hint ψ₁ Set.subset_union_left) (hint ψ₂ Set.subset_union_right)]
        exact integral_congr_ae (.of_forall fun γ ↦ by dsimp only [D]; simp [add_div])
      map_smul' := fun c ψ ↦ by
        obtain ⟨n, f, hf⟩ := exists_fin_cc_sum_norm_sq_pos μ ψ.hasCompactSupport
        rw [dualFunctionalAux_eq μ (c • ψ) f
            (fun γ hγ ↦ hf γ (tsupport_smul_subset_right (fun _ : PontryaginDual G ↦ c) ⇑ψ hγ)),
          dualFunctionalAux_eq μ ψ f hf, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun γ ↦ by dsimp only; simp [mul_div_assoc]) }
    fun ψ hψ ↦ by
      obtain ⟨n, f, hf⟩ := exists_fin_cc_sum_norm_sq_pos μ ψ.hasCompactSupport
      rw [LinearMap.coe_mk, AddHom.coe_mk, dualFunctionalAux_eq μ ψ f hf]
      exact Finset.sum_nonneg fun i _ ↦
        integral_nonneg fun γ ↦ div_nonneg (hψ γ) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

private theorem dualPositiveLinearMap_translate [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (χ : PontryaginDual G) (ψ : C_c(PontryaginDual G, ℝ)) :
    dualPositiveLinearMap μ
        ⟨⟨fun γ ↦ ψ (χ * γ), ψ.continuous.comp (continuous_const_mul χ)⟩,
          ψ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft χ)⟩ =
      dualPositiveLinearMap μ ψ := by
  let ψχ : C_c(PontryaginDual G, ℝ) :=
    ⟨⟨fun γ ↦ ψ (χ * γ), ψ.continuous.comp (continuous_const_mul χ)⟩,
      ψ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft χ)⟩
  change dualFunctionalAux μ ψχ = dualFunctionalAux μ ψ
  obtain ⟨n, f, hf⟩ := exists_fin_cc_sum_norm_sq_pos μ ψ.hasCompactSupport
  let g : Fin n → C_c(G, ℂ) := fun i ↦ mulCharCc χ⁻¹ (f i)
  have hg_tr : ∀ i γ, l1FourierTransform μ (g i) γ = l1FourierTransform μ (f i) (χ * γ) :=
    fun i γ ↦ by simpa only [inv_inv] using l1FourierTransform_mulCharCc μ χ⁻¹ (f i) γ
  have htsupp_eq : tsupport ψχ = (fun γ : PontryaginDual G ↦ χ * γ) ⁻¹' tsupport ψ :=
    tsupport_comp_eq_preimage (⇑ψ) (Homeomorph.mulLeft χ)
  have hg_pos : ∀ γ ∈ tsupport ψχ, 0 < ∑ i : Fin n, ‖l1FourierTransform μ (g i) γ‖ ^ 2 := by
    intro γ hγ; simp_rw [hg_tr]; exact hf (χ * γ) (by rwa [htsupp_eq, Set.mem_preimage] at hγ)
  rw [dualFunctionalAux_eq μ ψχ g hg_pos, dualFunctionalAux_eq μ ψ f hf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bochnerMeasure_mulCharCc μ χ⁻¹ (f i)]
  have hqχ_cont : Continuous (fun γ ↦ ψχ γ / ∑ k : Fin n, ‖l1FourierTransform μ (g k) γ‖ ^ 2) := by
    rw [show (fun γ ↦ ψχ γ / ∑ k : Fin n, ‖l1FourierTransform μ (g k) γ‖ ^ 2) =
      fun γ ↦ ψ (χ * γ) / ∑ k : Fin n, ‖l1FourierTransform μ (f k) (χ * γ)‖ ^ 2 from
        funext fun γ ↦ by simp only [hg_tr]; rfl]
    exact (continuous_div_sum_norm_sq ψ (continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_l1FourierTransform (f k).integrable).norm.pow 2) hf).comp (continuous_const_mul χ)
  rw [integral_map (continuous_const_mul χ⁻¹).measurable.aemeasurable hqχ_cont.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun γ ↦ ?_)
  change ψ (χ * (χ⁻¹ * γ)) / ∑ k : Fin n, ‖l1FourierTransform μ (g k) (χ⁻¹ * γ)‖ ^ 2 = _
  rw [mul_inv_cancel_left]; simp_rw [hg_tr, mul_inv_cancel_left]

/-- The canonical dual Haar measure on `PontryaginDual G` associated to a regular Haar measure `μ`
on `G`, constructed via Bochner's theorem and the Riesz–Markov–Kakutani representation theorem. -/
def dualMeasure [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] : Measure (PontryaginDual G) :=
  RealRMK.rieszMeasure (dualPositiveLinearMap μ)

/-- `dualMeasure μ` is a regular Borel measure on `PontryaginDual G`. -/
instance regular_dualMeasure [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] : (dualMeasure μ).Regular :=
  RealRMK.regular_rieszMeasure (dualPositiveLinearMap μ)

/-- `dualMeasure μ` is left translation-invariant on `PontryaginDual G`. -/
instance isMulLeftInvariant_dualMeasure [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    (dualMeasure μ).IsMulLeftInvariant := ⟨fun χ ↦ by
  have hreg_map : ((dualMeasure μ).map (χ * ·)).Regular :=
    (regular_dualMeasure μ).map (Homeomorph.mulLeft χ)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun ψ ↦ ?_
  rw [integral_map (μ := dualMeasure μ) (continuous_const_mul χ).measurable.aemeasurable
    (f := fun γ : PontryaginDual G ↦ ψ γ) ψ.continuous.aestronglyMeasurable]
  let ψχ : C_c(PontryaginDual G, ℝ) :=
    ⟨⟨fun γ ↦ ψ (χ * γ), ψ.continuous.comp (continuous_const_mul χ)⟩,
      ψ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft χ)⟩
  change ∫ γ, ψχ γ ∂(dualMeasure μ) = ∫ γ, ψ γ ∂(dualMeasure μ)
  rw [dualMeasure, RealRMK.integral_rieszMeasure, RealRMK.integral_rieszMeasure]
  exact dualPositiveLinearMap_translate μ χ ψ⟩

private theorem integral_mul_norm_sq_dualMeasure_eq_bochner [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (f : C_c(G, ℂ)) (ψ : C_c(PontryaginDual G, ℝ)) :
    (∫ γ, ψ γ * ‖l1FourierTransform μ f γ‖ ^ 2 ∂(dualMeasure μ)) =
      ∫ γ, ψ γ ∂(bochnerMeasure μ f).toMeasure := by
  let ψf : C_c(PontryaginDual G, ℝ) :=
    ⟨⟨fun γ ↦ ψ γ * ‖l1FourierTransform μ f γ‖ ^ 2,
      ψ.continuous.mul ((continuous_l1FourierTransform f.integrable).norm.pow 2)⟩,
      HasCompactSupport.mul_right ψ.hasCompactSupport⟩
  change ∫ γ, ψf γ ∂(dualMeasure μ) = _
  rw [dualMeasure, RealRMK.integral_rieszMeasure]; change dualFunctionalAux μ ψf = _
  obtain ⟨n, g, hg⟩ := exists_fin_cc_sum_norm_sq_pos μ ψ.hasCompactSupport
  rw [dualFunctionalAux_eq μ ψf g (fun γ hγ ↦ hg γ (tsupport_mul_subset_left hγ))]
  let D : PontryaginDual G → ℝ := fun γ ↦ ∑ k : Fin n, ‖l1FourierTransform μ (g k) γ‖ ^ 2
  have hcont_g : ∀ k : Fin n, Continuous (fun γ ↦ ‖l1FourierTransform μ (g k) γ‖ ^ 2) := fun k ↦
    (continuous_l1FourierTransform ((g k).integrable (μ := μ))).norm.pow 2
  let Q : PontryaginDual G → ℝ := fun γ ↦ ψ γ / D γ
  have hQ_supp : HasCompactSupport Q :=
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun γ hγ ↦
      subset_tsupport ψ fun h0 ↦ hγ (by simp [Q, h0])
  have hQ_cont : Continuous Q :=
    continuous_div_sum_norm_sq ψ (continuous_finsetSum Finset.univ fun k _ ↦ hcont_g k) hg
  have hsum_eq : (∑ i : Fin n, ∫ γ, ψf γ / D γ ∂(bochnerMeasure μ (g i)).toMeasure) =
      ∑ i : Fin n, ∫ γ, Q γ * ‖l1FourierTransform μ (g i) γ‖ ^ 2
        ∂(bochnerMeasure μ f).toMeasure := Finset.sum_congr rfl fun i _ ↦ by
    rw [← bochnerMeasure_swap_integral μ (g i) f Q]
    refine integral_congr_ae (.of_forall fun γ ↦ ?_)
    change ψ γ * ‖l1FourierTransform μ f γ‖ ^ 2 / D γ = ψ γ / D γ * ‖l1FourierTransform μ f γ‖ ^ 2
    ring
  have hint_sum := integral_finsetSum Finset.univ (μ := (bochnerMeasure μ f).toMeasure)
    (f := fun i : Fin n ↦ fun γ ↦ Q γ * ‖l1FourierTransform μ (g i) γ‖ ^ 2)
    fun i _ ↦ (hQ_cont.mul (hcont_g i)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right hQ_supp)
  rw [hsum_eq, ← hint_sum]
  refine integral_congr_ae (.of_forall fun γ ↦ ?_)
  dsimp only [Q]; rw [← Finset.mul_sum]
  by_cases hγ : γ ∈ tsupport ψ
  · exact div_mul_cancel₀ _ (hg γ hγ).ne'
  · rw [image_eq_zero_of_notMem_tsupport hγ, zero_div, zero_mul]

private theorem dualMeasure_withDensity_norm_sq_eq_bochner [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (f : C_c(G, ℂ)) :
    (dualMeasure μ).withDensity (fun γ ↦ ENNReal.ofReal (‖l1FourierTransform μ f γ‖ ^ 2)) =
      (bochnerMeasure μ f).toMeasure := by
  let w : PontryaginDual G → ℝ := fun γ ↦ ‖l1FourierTransform μ f γ‖ ^ 2
  have hw_cont : Continuous w := (continuous_l1FourierTransform f.integrable).norm.pow 2
  let ν₁ : Measure (PontryaginDual G) :=
    (dualMeasure μ).withDensity (fun γ ↦ ENNReal.ofReal (w γ))
  let ν₂ : Measure (PontryaginDual G) := (bochnerMeasure μ f).toMeasure
  have hν₂_reg_inner : ν₂.InnerRegular := bochnerMeasure_innerRegular μ f
  have hfin_ν₁ : IsFiniteMeasureOnCompacts ν₁ := ⟨fun L hL ↦ by
    rw [withDensity_apply _ hL.isClosed.measurableSet]
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hw_cont.continuousOn
    refine lt_of_le_of_lt (setLIntegral_mono' hL.isClosed.measurableSet fun γ hγ ↦
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC γ hγ))) ?_
    rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL.measure_lt_top⟩
  have hint_eq : ∀ ψ : C_c(PontryaginDual G, ℝ), ∫ γ, ψ γ ∂ν₁ = ∫ γ, ψ γ ∂ν₂ := fun ψ ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul hw_cont.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    rw [show (fun γ ↦ (ENNReal.ofReal (w γ)).toReal • ψ γ) =
        fun γ ↦ ψ γ * ‖l1FourierTransform μ f γ‖ ^ 2 from funext fun γ ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _), mul_comm]]
    exact integral_mul_norm_sq_dualMeasure_eq_bochner μ f ψ
  let Kn : ℕ → Set (PontryaginDual G) := fun n ↦ {γ | (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ w γ}
  have hK_comp : ∀ n, IsCompact (Kn n) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨C, hC_comp, hC_sub⟩ := Filter.mem_cocompact.mp
      ((Metric.tendsto_nhds.mp (tendsto_l1FourierTransform_cocompact μ f))
        (Real.sqrt (1 / ((n + 1 : ℕ) : ℝ))) (Real.sqrt_pos.mpr hpos))
    refine hC_comp.of_isClosed_subset (isClosed_le continuous_const hw_cont) fun γ hγ ↦ ?_
    by_contra hnotC
    have hlt : ‖l1FourierTransform μ f γ‖ < Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) := by
      simpa [dist_zero_right] using hC_sub hnotC
    have h1 := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    rw [Real.sq_sqrt hpos.le] at h1
    have hge : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ w γ := hγ; linarith
  have hKn_meas : ∀ n, MeasurableSet (Kn n) := fun n ↦ (hK_comp n).isClosed.measurableSet
  have hKn_mono : Monotone Kn := fun m n hmn γ hγ ↦
    (one_div_le_one_div_of_le (by positivity)
      (Nat.cast_le (α := ℝ).mpr (Nat.add_le_add_right hmn 1))).trans hγ
  have hnull : ν₁ (⋃ n, Kn n)ᶜ = 0 := by
    rw [withDensity_apply _ (MeasurableSet.iUnion hKn_meas).compl,
      setLIntegral_eq_zero_iff (MeasurableSet.iUnion hKn_meas).compl
        hw_cont.measurable.ennreal_ofReal]
    refine .of_forall fun γ hγ ↦ ?_
    have hw0 : w γ = 0 := by
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne))
      exact hγ (Set.mem_iUnion.mpr ⟨n, show (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ w γ from by
        rw [Nat.cast_add, Nat.cast_one]; exact hn.le⟩)
    simp [hw0]
  have hU_sup : ∀ U : Set (PontryaginDual G), MeasurableSet U → ν₁ U = ⨆ n, ν₁ (U ∩ Kn n) := by
    intro U hU
    have hsub : U \ ⋃ n, Kn n ⊆ (⋃ n, Kn n)ᶜ := fun _ hx ↦ hx.2
    have hdiff : ν₁ (U \ ⋃ n, Kn n) = 0 := le_antisymm ((measure_mono hsub).trans hnull.le) bot_le
    have h1 : ν₁ U = ν₁ (U ∩ ⋃ n, Kn n) := by
      calc ν₁ U = ν₁ ((U ∩ ⋃ n, Kn n) ∪ (U \ ⋃ n, Kn n)) := by rw [Set.inter_union_sdiff]
        _ = ν₁ (U ∩ ⋃ n, Kn n) + ν₁ (U \ ⋃ n, Kn n) :=
          measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
            (hU.diff (MeasurableSet.iUnion hKn_meas))
        _ = ν₁ (U ∩ ⋃ n, Kn n) := by rw [hdiff, add_zero]
    rw [h1, Set.inter_iUnion,
      Monotone.measure_iUnion (fun m n hmn ↦ Set.inter_subset_inter_right U (hKn_mono hmn))]
  have hfin_ν₁_all : IsFiniteMeasure ν₁ := ⟨by
    rw [hU_sup Set.univ MeasurableSet.univ]
    exact (iSup_le fun n ↦ by
      rw [Set.univ_inter]
      exact (RealRMK.measure_le_of_isCompact_of_integral (fun ψ ↦ (hint_eq ψ).le) (hK_comp n))
        |>.trans (measure_mono (Set.subset_univ _))).trans_lt (measure_lt_top ν₂ Set.univ)⟩
  have hinner : ν₁.InnerRegularCompactLTTop := ⟨fun U ⟨hU, _⟩ r hr ↦ by
    rw [hU_sup U hU] at hr; obtain ⟨n, hn⟩ := lt_iSup_iff.mp hr
    have hfin_d : IsFiniteMeasure ((dualMeasure μ).restrict (Kn n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hK_comp n).measure_lt_top⟩
    have hreg_n : (ν₁.restrict (Kn n)).Regular :=
      (show ν₁.restrict (Kn n) ≪ (dualMeasure μ).restrict (Kn n) by
        rw [restrict_withDensity (hKn_meas n)]; exact withDensity_absolutelyContinuous _ _).regular
    rw [← Measure.restrict_apply hU] at hn
    obtain ⟨K, hKU, hK, hrK⟩ := hU.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hn
    exact ⟨K ∩ Kn n, Set.inter_subset_left.trans hKU, hK.inter (hK_comp n), by
      rwa [Measure.restrict_apply hK.isClosed.measurableSet] at hrK⟩⟩
  have hν₁_reg : ν₁.Regular := inferInstance; have hν₂_reg : ν₂.Regular := inferInstance
  exact Measure.ext_of_integral_eq_on_compactlySupported hint_eq

/-- `dualMeasure μ` gives positive measure to every nonempty open set of `PontryaginDual G`. -/
instance isOpenPosMeasure_dualMeasure [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    (dualMeasure μ).IsOpenPosMeasure := by
  have hne : NeZero (dualMeasure μ) := ⟨fun hzero ↦ by
    obtain ⟨f, hf⟩ := exists_cc_l1FourierTransform_ne_zero μ 1
    have hbm := dualMeasure_withDensity_norm_sq_eq_bochner μ f
    rw [hzero, withDensity_zero_left] at hbm
    have htr := bochnerMeasure_transform μ f 1
    rw [← hbm, integral_zero_measure, convCc_involutionCc_one μ f] at htr
    have hint_eq : ∫ x, ‖f x‖ ^ 2 ∂μ = 0 := by exact_mod_cast htr
    have hf0 : ∀ x, f x = 0 := fun x ↦ by
      by_contra hfx
      have hpos : 0 < ∫ y, ‖f y‖ ^ 2 ∂μ :=
        (f.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
          (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun y hy ↦
            subset_tsupport f (by simpa [sq_eq_zero_iff] using hy))
          (fun _ ↦ sq_nonneg _) (x := x) (by positivity)
      linarith
    apply hf; rw [l1FourierTransform_def]; simp [hf0]⟩
  exact MeasureTheory.isOpenPosMeasure_of_mulLeftInvariant_of_regular

/-- `dualMeasure μ` is a Haar measure on `PontryaginDual G`. -/
instance isHaarMeasure_dualMeasure [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    (dualMeasure μ).IsHaarMeasure where

end DualMeasure

/-! ### Section 4: Plancherel Identity, Fourier Inversion, and Unitary Equivalence -/

section PlancherelAndInversion

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- **Plancherel Norm Identity on `C_c(G, ℂ)`**: the `L²` norm of `l1FourierTransform μ f` with
respect to `dualMeasure μ` equals the `L²` norm of `f` with respect to `μ`. -/
theorem plancherel_norm_sq_eq (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (f : C_c(G, ℂ)) :
    (∫ γ, ‖l1FourierTransform μ f γ‖ ^ 2 ∂(dualMeasure μ)) = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hlin : (∫⁻ γ, ENNReal.ofReal (‖l1FourierTransform μ f γ‖ ^ 2) ∂(dualMeasure μ)) =
      (bochnerMeasure μ f).toMeasure Set.univ := by
    have h := congrArg (fun ρ : Measure (PontryaginDual G) ↦ ρ Set.univ)
      (dualMeasure_withDensity_norm_sq_eq_bochner μ f)
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
  have hreal_eq : ∫ x, ‖f x‖ ^ 2 ∂μ = (bochnerMeasure μ f).toMeasure.real Set.univ := by
    have htr : ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) =
        (((bochnerMeasure μ f).toMeasure.real Set.univ : ℝ) : ℂ) := by
      rw [← convCc_involutionCc_one μ f, bochnerMeasure_transform μ f 1]
      simp [integral_const, measureReal_def]
    exact_mod_cast htr
  have hint : Integrable (fun γ ↦ ‖l1FourierTransform μ f γ‖ ^ 2) (dualMeasure μ) :=
    ⟨((continuous_l1FourierTransform f.integrable).norm.pow 2).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun γ ↦ ‖‖l1FourierTransform μ f γ‖ ^ 2‖ₑ) =
        fun γ ↦ ENNReal.ofReal (‖l1FourierTransform μ f γ‖ ^ 2) from
          funext fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _), hlin]; exact measure_lt_top _ _⟩
  have htoReal := congrArg ENNReal.toReal
    (hlin ▸ ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _))
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at htoReal
  exact htoReal.trans hreal_eq.symm

/-- For every `f : C_c(G, ℂ)`, `l1FourierTransform μ f` lies in
`L²(PontryaginDual G, dualMeasure μ)`. -/
theorem memLp_l1FourierTransform (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (f : C_c(G, ℂ)) :
    MemLp (l1FourierTransform μ f) 2 (dualMeasure μ) :=
  (memLp_two_iff_integrable_sq_norm
    (continuous_l1FourierTransform f.integrable).aestronglyMeasurable).mpr
    ⟨((continuous_l1FourierTransform f.integrable).norm.pow 2).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun γ ↦ ‖‖l1FourierTransform μ f γ‖ ^ 2‖ₑ) =
        fun γ ↦ ENNReal.ofReal (‖l1FourierTransform μ f γ‖ ^ 2) from
          funext fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
      have h := congrArg (fun ρ : Measure (PontryaginDual G) ↦ ρ Set.univ)
        (dualMeasure_withDensity_norm_sq_eq_bochner μ f)
      simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
      rw [h]; exact measure_lt_top _ _⟩

private def fourierCcToL2 (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 2 (dualMeasure μ) where
  toFun f := (memLp_l1FourierTransform μ f).toLp (l1FourierTransform μ f)
  map_add' f g := Lp.ext <| by
    filter_upwards [(memLp_l1FourierTransform μ (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_l1FourierTransform μ f).toLp _) ((memLp_l1FourierTransform μ g).toLp _),
      (memLp_l1FourierTransform μ f).coeFn_toLp, (memLp_l1FourierTransform μ g).coeFn_toLp]
      with γ hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg, l1FourierTransform_add_cc μ]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_l1FourierTransform μ (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_l1FourierTransform μ f).toLp _),
      (memLp_l1FourierTransform μ f).coeFn_toLp] with γ hcf hsm hf
    rw [hcf, RingHom.id_apply, hsm, Pi.smul_apply, hf, smul_eq_mul, l1FourierTransform_smul_cc μ]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private theorem ccMemLp (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    MemLp (f : G → ℂ) 2 μ := f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private def ccToL2 (μ : Measure G) [μ.IsHaarMeasure] : C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (ccMemLp μ f).toLp f
  map_add' f g := Lp.ext <| by
    filter_upwards [(ccMemLp μ (f + g)).coeFn_toLp,
      Lp.coeFn_add ((ccMemLp μ f).toLp f) ((ccMemLp μ g).toLp g),
      (ccMemLp μ f).coeFn_toLp, (ccMemLp μ g).coeFn_toLp] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, Pi.add_apply, hx3, hx4]; rfl
  map_smul' c f := Lp.ext <| by
    filter_upwards [(ccMemLp μ (c • f)).coeFn_toLp, Lp.coeFn_smul c ((ccMemLp μ f).toLp f),
      (ccMemLp μ f).coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, RingHom.id_apply, hx2, Pi.smul_apply, hx3]; rfl

private theorem norm_sq_toLp_eq_integral {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {u : X → ℂ} (hu : MemLp u 2 ρ) : ‖hu.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂ρ := by
  have h1 : (‖hu.toLp u‖ ^ 2 : ℝ) = RCLike.re ⟪hu.toLp u, hu.toLp u⟫_ℂ :=
    (inner_self_eq_norm_sq _).symm
  rw [h1, L2.inner_def]
  have hcongr : (∫ x, ⟪hu.toLp u x, hu.toLp u x⟫_ℂ ∂ρ) = ∫ x, ((‖u x‖ ^ 2 : ℝ) : ℂ) ∂ρ :=
    integral_congr_ae <| by
      filter_upwards [hu.coeFn_toLp] with x hx; rw [hx, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hcongr]; change RCLike.re (∫ x, Complex.ofRealCLM (‖u x‖ ^ 2) ∂ρ) = _
  rw [Complex.ofRealCLM.integral_comp_comm
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)]; simp

private theorem norm_fourierCcToL2_eq (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (f : C_c(G, ℂ)) : ‖fourierCcToL2 μ f‖ = ‖ccToL2 μ f‖ := by
  have hnorm_sq : ‖fourierCcToL2 μ f‖ ^ 2 = ‖ccToL2 μ f‖ ^ 2 := by
    change ‖(memLp_l1FourierTransform μ f).toLp (l1FourierTransform μ f)‖ ^ 2 =
      ‖(ccMemLp μ f).toLp f‖ ^ 2
    rw [norm_sq_toLp_eq_integral, norm_sq_toLp_eq_integral, plancherel_norm_sq_eq μ f]
  nlinarith [norm_nonneg (fourierCcToL2 μ f), norm_nonneg (ccToL2 μ f)]

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private theorem denseRange_ccToL2 (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    DenseRange (ccToL2 μ) := by
  refine (Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ) (p := 2)
    ENNReal.ofNat_ne_top).mono ?_
  rintro u ⟨f, hfc, hfs, hfu⟩
  exact ⟨⟨⟨f, hfc⟩, hfs⟩, Lp.ext <| ((ccMemLp μ ⟨⟨f, hfc⟩, hfs⟩).coeFn_toLp).trans hfu.symm⟩

private def plancherelIsometry (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (dualMeasure μ) :=
  (fourierCcToL2 μ).extendOfIsometry (denseRange_ccToL2 μ) (norm_fourierCcToL2_eq μ)

/-- **Plancherel Inner-Product Identity on `C_c(G, ℂ)`**:
`∫ γ, l1FourierTransform μ f γ * star (l1FourierTransform μ g γ) ∂(dualMeasure μ) =`
`∫ x, f x * star (g x) ∂μ`. -/
theorem plancherel_inner_eq (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (f g : C_c(G, ℂ)) :
    (∫ γ, l1FourierTransform μ f γ * star (l1FourierTransform μ g γ) ∂(dualMeasure μ)) =
      ∫ x, f x * star (g x) ∂μ := by
  have hinner := (plancherelIsometry μ).inner_map_map (ccToL2 μ g) (ccToL2 μ f)
  have hcc : ∀ h : C_c(G, ℂ), plancherelIsometry μ (ccToL2 μ h) = fourierCcToL2 μ h := fun h ↦
    (fourierCcToL2 μ).extendOfIsometry_eq (denseRange_ccToL2 μ) (norm_fourierCcToL2_eq μ) h
  rw [hcc g, hcc f, L2.inner_def, L2.inner_def] at hinner
  have hL : (∫ γ, ⟪fourierCcToL2 μ g γ, fourierCcToL2 μ f γ⟫_ℂ ∂(dualMeasure μ)) =
      ∫ γ, l1FourierTransform μ f γ * star (l1FourierTransform μ g γ) ∂(dualMeasure μ) :=
    integral_congr_ae <| by
      filter_upwards [(memLp_l1FourierTransform μ f).coeFn_toLp,
        (memLp_l1FourierTransform μ g).coeFn_toLp] with γ hf hg
      change ⟪((memLp_l1FourierTransform μ g).toLp (l1FourierTransform μ g)) γ,
        ((memLp_l1FourierTransform μ f).toLp (l1FourierTransform μ f)) γ⟫_ℂ = _
      rw [hf, hg, RCLike.inner_apply, RCLike.star_def]
  have hR : (∫ x, ⟪ccToL2 μ g x, ccToL2 μ f x⟫_ℂ ∂μ) = ∫ x, f x * star (g x) ∂μ :=
    integral_congr_ae <| by
      filter_upwards [(ccMemLp μ f).coeFn_toLp, (ccMemLp μ g).coeFn_toLp] with x hf hg
      change ⟪(ccMemLp μ g).toLp (g : G → ℂ) x, (ccMemLp μ f).toLp (f : G → ℂ) x⟫_ℂ = _
      rw [hf, hg, RCLike.inner_apply, RCLike.star_def]
  rwa [hL, hR] at hinner

/-- **Fourier Inversion Formula** for convolutions `f * g^*` (`f, g : C_c(G, ℂ)`):
`convCc μ f (involutionCc g) x =`
`∫ γ, l1FourierTransform μ (convCc μ f (involutionCc g)) γ * (γ x : ℂ) ∂(dualMeasure μ)`. -/
theorem fourier_inversion_convCc (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (f g : C_c(G, ℂ)) (x : G) :
    convCc μ f (involutionCc g) x =
      ∫ γ, l1FourierTransform μ (convCc μ f (involutionCc g)) γ * (γ x : ℂ) ∂(dualMeasure μ) := by
  let gx : C_c(G, ℂ) := ⟨⟨fun y ↦ g (x⁻¹ * y), g.continuous.comp (continuous_const_mul x⁻¹)⟩,
    g.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft x⁻¹)⟩
  have hconv : convCc μ f (involutionCc g) x = ∫ y, f y * star (gx y) ∂μ :=
    (convCc_apply μ f (involutionCc g) x).trans <| integral_congr_ae (.of_forall fun y ↦ by
      change f y * star (g (y⁻¹ * x)⁻¹) = f y * star (g (x⁻¹ * y))
      rw [mul_inv_rev, inv_inv, mul_comm x⁻¹ y])
  rw [hconv, ← plancherel_inner_eq μ f gx]
  refine integral_congr_ae (.of_forall fun γ ↦ ?_); dsimp only
  have hgx_ft : l1FourierTransform μ gx γ = star (γ x : ℂ) * l1FourierTransform μ g γ := by
    change l1FourierTransform μ (fun y ↦ g (x⁻¹ * y)) γ = _
    rw [l1FourierTransform_mul_left μ g x⁻¹ γ, map_inv, Circle.coe_inv_eq_conj, RCLike.star_def]
  rw [l1FourierTransform_convCc μ, l1FourierTransform_involutionCc μ, hgx_ft, star_mul',
    star_star]; ring

private theorem surjective_plancherelIsometry (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    Function.Surjective (plancherelIsometry μ) := by
  let T := plancherelIsometry μ
  have hT_cc : ∀ f : C_c(G, ℂ), T (ccToL2 μ f) = fourierCcToL2 μ f := fun f ↦
    (fourierCcToL2 μ).extendOfIsometry_eq (denseRange_ccToL2 μ) (norm_fourierCcToL2_eq μ) f
  let R : Submodule ℂ (Lp ℂ 2 (dualMeasure μ)) := LinearMap.range T.toLinearMap
  have hR_complete : CompleteSpace R :=
    T.isometry.isUniformInducing.isComplete_range.completeSpace_coe
  have hR_orth : Rᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro h hh
    have horth_f : ∀ f : C_c(G, ℂ),
        ∫ γ, star (l1FourierTransform μ f γ) * h γ ∂(dualMeasure μ) = 0 := fun f ↦ by
      have h0 : ⟪fourierCcToL2 μ f, h⟫_ℂ = 0 := (R.mem_orthogonal h).mp hh _ ⟨ccToL2 μ f, hT_cc f⟩
      rw [L2.inner_def] at h0; rw [← h0]; refine integral_congr_ae ?_
      filter_upwards [(memLp_l1FourierTransform μ f).coeFn_toLp] with γ hγ
      change star (l1FourierTransform μ f γ) * h γ =
        ⟪((memLp_l1FourierTransform μ f).toLp (l1FourierTransform μ f)) γ, h γ⟫_ℂ
      rw [hγ, RCLike.inner_apply, mul_comm, RCLike.star_def]
    have hprod_zero : ∀ g : C_c(G, ℂ),
        (fun γ ↦ l1FourierTransform μ g γ * h γ) =ᵐ[dualMeasure μ] 0 := fun g ↦ by
      have hgh_int : Integrable (fun γ ↦ l1FourierTransform μ g γ * h γ) (dualMeasure μ) :=
        (memLp_l1FourierTransform μ g).integrable_mul (Lp.memLp h)
      refine hgh_int.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero
        fun ψ hψ_cont hψ_supp ↦ norm_eq_zero.mp <| le_antisymm
          (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
      rw [zero_add]
      let ψC : C₀(PontryaginDual G, ℂ) := ⟨⟨fun γ ↦ (ψ γ : ℂ), Complex.continuous_ofReal.comp
        hψ_cont⟩, (Complex.continuous_ofReal.tendsto 0).comp
          (by simpa using HasCompactSupport.is_zero_at_infty hψ_supp)⟩
      let M : ℝ := (∫ γ, ‖l1FourierTransform μ g γ * h γ‖ ∂(dualMeasure μ)) + 1
      have hM : 0 < M :=
        add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos
      obtain ⟨f, hf⟩ := dense_fourierTransformC₀ μ ψC (ε := ε / M) (div_pos hε hM)
      have hfg0 : ∫ γ, l1FourierTransform μ f γ * (l1FourierTransform μ g γ * h γ)
          ∂(dualMeasure μ) = 0 := by
        rw [show (fun γ ↦ l1FourierTransform μ f γ * (l1FourierTransform μ g γ * h γ)) =
            fun γ ↦ star (l1FourierTransform μ (convCc μ (involutionCc f) (involutionCc g)) γ) *
              h γ from funext fun γ ↦ by
          rw [l1FourierTransform_convCc μ, l1FourierTransform_involutionCc μ,
            l1FourierTransform_involutionCc μ, star_mul', star_star, star_star]; ring]
        exact horth_f (convCc μ (involutionCc f) (involutionCc g))
      have hdiff_eq : (∫ γ, ψ γ • (l1FourierTransform μ g γ * h γ) ∂(dualMeasure μ)) =
          ∫ γ, ((ψ γ : ℂ) - l1FourierTransform μ f γ) * (l1FourierTransform μ g γ * h γ)
            ∂(dualMeasure μ) := by
        obtain ⟨B, hB⟩ := hψ_cont.bounded_above_of_compact_support hψ_supp
        have hint_ψ : Integrable (fun γ ↦ (ψ γ : ℂ) * (l1FourierTransform μ g γ * h γ))
            (dualMeasure μ) := hgh_int.bdd_mul
          (Complex.continuous_ofReal.comp hψ_cont).aestronglyMeasurable
          (.of_forall fun γ ↦ by simpa using hB γ)
        have hsub := integral_sub hint_ψ
          (hgh_int.bdd_mul (continuous_l1FourierTransform f.integrable).aestronglyMeasurable
            (.of_forall fun γ ↦ norm_l1FourierTransform_le μ f γ))
        rw [hfg0, sub_zero] at hsub
        rw [integral_congr_ae (.of_forall fun _ ↦ Complex.real_smul), ← hsub]
        exact integral_congr_ae (.of_forall fun _ ↦ by ring)
      have hbd : ∀ γ, ‖(ψ γ : ℂ) - l1FourierTransform μ f γ‖ ≤ ε / M := fun γ ↦ by
        rw [norm_sub_rev]; exact (hf γ).le
      rw [hdiff_eq]
      calc ‖∫ γ, ((ψ γ : ℂ) - l1FourierTransform μ f γ) * (l1FourierTransform μ g γ * h γ)
              ∂(dualMeasure μ)‖
          ≤ ∫ γ, ‖((ψ γ : ℂ) - l1FourierTransform μ f γ) * (l1FourierTransform μ g γ * h γ)‖
              ∂(dualMeasure μ) := norm_integral_le_integral_norm _
        _ ≤ ∫ γ, (ε / M) * ‖l1FourierTransform μ g γ * h γ‖ ∂(dualMeasure μ) :=
              integral_mono (hgh_int.bdd_mul ((Complex.continuous_ofReal.comp hψ_cont).sub
                  (continuous_l1FourierTransform f.integrable)).aestronglyMeasurable
                (.of_forall hbd)).norm (hgh_int.norm.const_mul _) fun γ ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbd γ) (norm_nonneg _)
        _ = (ε / M) * ∫ γ, ‖l1FourierTransform μ g γ * h γ‖ ∂(dualMeasure μ) :=
              integral_const_mul _ _
        _ ≤ (ε / M) * M := mul_le_mul_of_nonneg_left (le_of_lt (lt_add_one _))
              (div_nonneg hε.le hM.le)
        _ = ε := div_mul_cancel₀ ε hM.ne'
    have hzero_ae : (fun γ ↦ ‖h γ‖ ^ 2) =ᵐ[dualMeasure μ] 0 := by
      refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).mp (Lp.memLp h))
        |>.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero fun ψ _ hψ_supp ↦ ?_
      obtain ⟨n, g, hg⟩ := exists_fin_cc_sum_norm_sq_pos μ hψ_supp
      have hK0 : ∀ᵐ γ ∂((dualMeasure μ).restrict (tsupport ψ)), h γ = 0 := by
        filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr fun i ↦ hprod_zero (g i)),
          ae_restrict_mem hψ_supp.isClosed.measurableSet] with γ hγ hγK
        have hex : ∃ i : Fin n, l1FourierTransform μ (g i) γ ≠ 0 := by
          by_contra hall0; push Not at hall0
          have hpos := hg γ hγK
          have h0 : ∑ i : Fin n, ‖l1FourierTransform μ (g i) γ‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by rw [hall0 i, norm_zero, zero_pow two_ne_zero]
          linarith
        obtain ⟨i, hi⟩ := hex; exact (mul_eq_zero.mp (hγ i)).resolve_left hi
      have hae0 : (fun γ ↦ ψ γ • ‖h γ‖ ^ 2) =ᵐ[dualMeasure μ] fun _ ↦ (0 : ℝ) := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {γ | ¬ ψ γ • ‖h γ‖ ^ 2 = 0} ⊆ {γ ∈ tsupport ψ | h γ ≠ 0} := fun γ hγ ↦ by
          by_cases hmem : γ ∈ tsupport ψ
          · exact ⟨hmem, fun h0 ↦ hγ (by simp [h0])⟩
          · exact (hγ (by simp [image_eq_zero_of_notMem_tsupport hmem])).elim
        refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
        rw [ae_restrict_iff' hψ_supp.isClosed.measurableSet, ae_iff] at hK0
        exact le_of_eq (by convert hK0 using 2; ext γ; simp)
      rw [integral_congr_ae hae0, integral_zero]
    apply Lp.ext
    filter_upwards [hzero_ae, Lp.coeFn_zero ℂ 2 (dualMeasure μ)] with γ hγ hz
    rw [hz, Pi.zero_apply]; simpa [sq_eq_zero_iff] using hγ
  have hR_top : R = ⊤ := (Submodule.orthogonal_eq_bot_iff (K := R)).mp hR_orth
  intro y; exact LinearMap.mem_range.mp (show y ∈ R by rw [hR_top]; exact Submodule.mem_top)

/-- **Plancherel Theorem**: the Fourier transform extends uniquely from `C_c(G, ℂ)` to a unitary
equivalence `Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (dualMeasure μ)`. -/
def plancherelEquiv (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (dualMeasure μ) :=
  LinearIsometryEquiv.ofSurjective (plancherelIsometry μ) (surjective_plancherelIsometry μ)

/-- `plancherelEquiv μ` maps the `L²` class of `f : C_c(G, ℂ)` to the `L²` class of
`l1FourierTransform μ f`. -/
@[simp]
theorem plancherelEquiv_coe_cc (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (f : C_c(G, ℂ)) :
    plancherelEquiv μ ((f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f) =
      (memLp_l1FourierTransform μ f).toLp (l1FourierTransform μ f) := by
  change plancherelIsometry μ (ccToL2 μ f) = fourierCcToL2 μ f
  exact (fourierCcToL2 μ).extendOfIsometry_eq (denseRange_ccToL2 μ) (norm_fourierCcToL2_eq μ) f

end PlancherelAndInversion

/-! ### Section 5: Concrete Nontrivial Witness on `Circle` -/

section Witness

/-- Concrete nontrivial witness: `Circle` carries a regular Haar measure `μ` and a Plancherel
unitary equivalence `Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (dualMeasure μ)` with nontrivial domain. -/
theorem exists_plancherelEquiv_circle :
    ∃ (_ : MeasurableSpace Circle) (_ : BorelSpace Circle)
      (μ : Measure Circle) (_ : μ.IsHaarMeasure) (_ : μ.Regular)
      (_ : MeasurableSpace (PontryaginDual Circle)) (_ : BorelSpace (PontryaginDual Circle)),
      Nonempty (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (dualMeasure μ)) ∧ Nontrivial (Lp ℂ 2 μ) := by
  let _ : MeasurableSpace Circle := borel Circle; have hborelC : BorelSpace Circle := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual Circle) := borel (PontryaginDual Circle)
  have hborelD : BorelSpace (PontryaginDual Circle) := ⟨rfl⟩
  let μ : Measure Circle := Measure.haar
  refine ⟨inferInstance, hborelC, μ, inferInstance, inferInstance, inferInstance, hborelD,
    ⟨plancherelEquiv μ⟩, ?_⟩
  let oneCc : C_c(Circle, ℂ) := ⟨⟨fun _ ↦ 1, continuous_const⟩, HasCompactSupport.of_compactSpace _⟩
  have hmem : MemLp oneCc 2 μ := oneCc.continuous.memLp_of_hasCompactSupport oneCc.hasCompactSupport
  refine ⟨⟨hmem.toLp oneCc, 0, fun h0 ↦ ?_⟩⟩
  have hsq : ∫ x : Circle, ‖oneCc x‖ ^ 2 ∂μ = 0 :=
    (norm_sq_toLp_eq_integral hmem).symm.trans (by rw [h0, norm_zero, zero_pow two_ne_zero])
  have hpos : 0 < ∫ x : Circle, ‖oneCc x‖ ^ 2 ∂μ :=
    (oneCc.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _) (x := 1) (by simp [oneCc])
  linarith

end Witness

end PontryaginDual
