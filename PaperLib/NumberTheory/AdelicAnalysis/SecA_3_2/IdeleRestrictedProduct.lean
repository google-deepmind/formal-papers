/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_2.ArchimedeanVolume
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_2.LocalTamagawa
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_2.RestrictedProductMeasure
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Invariants
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Units
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

/-!
# Restricted Product Tamagawa Measure and Idele Fundamental Domain

For a number field $K$, this module constructs the restricted product
$\bigotimes_v \mu_v$ of the local multiplicative Tamagawa measures on the idele group
$\mathbb{I}_K = \mathrm{GL}_1(\mathbb{A}_K)$, establishes its exact box factorization and
uniqueness, constructs an explicit measurable fundamental domain $\mathcal{F}_K$ for $K^\times$
in $\mathbb{I}_K$, and computes the exact norm-shell volume
$$\left(\bigotimes_v \mu_v\right)\!\bigl(\mathcal{F}_K \cap \{x : a < \lVert x \rVert \le b\}\bigr)
  = V_K \cdot (\log b - \log a), \qquad
  V_K = \frac{2^{r_1} (2\pi)^{r_2} h_K R_K}{\lvert d_K \rvert^{1/2} w_K}.$$

## Main declarations

* `TauCeti.GlobalNumberFields.infAdeleMulTamagawa_eq_map_pi_localInfMulTamagawa`: product
  factorization of the archimedean Tamagawa measure on $(K_\infty)^\times$.
* `TauCeti.GlobalNumberFields.finiteIdeleRestrictedProductTamagawa`,
  `TauCeti.GlobalNumberFields.ideleRestrictedProductTamagawa`: restricted product of the local
  multiplicative Tamagawa measures on $(\mathbb{A}_K^f)^\times$ and $\mathbb{I}_K$, with box
  factorization (`ideleRestrictedProductTamagawa_box`) and uniqueness
  (`eq_ideleRestrictedProductTamagawa_of_box`).
* `TauCeti.GlobalNumberFields.ofReal_dedekindZeta_residue`,
  `TauCeti.GlobalNumberFields.dedekindZeta_residue_gaussianRationals`: factored `ENNReal` form and
  exact evaluation ($\pi / 4$ for $\mathbb{Q}(i)$) of the Tamagawa volume constant
  `NumberField.dedekindZeta_residue K`.
* `TauCeti.GlobalNumberFields.ideleBasicCell`,
  `TauCeti.GlobalNumberFields.ideleFundamentalDomain`,
  `TauCeti.GlobalNumberFields.isFundamentalDomain_ideleFundamentalDomain`,
  `TauCeti.GlobalNumberFields.ideleRestrictedProductTamagawa_ideleFundamentalDomain_shell`:
  explicit measurable fundamental domain for $K^\times$ in $\mathbb{I}_K$ and its exact norm-shell
  volume under $\bigotimes_v \mu_v$.
-/

public section

open Filter IsDedekindDomain MeasureTheory MeasureTheory.Measure NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding NumberField.Units Set Topology
  TopologicalSpace
open scoped ENNReal Function NNReal NumberField Pointwise Real RestrictedProduct

namespace TauCeti.GlobalNumberFields

/-! ### Archimedean product of local multiplicative Tamagawa measures -/

section ArchimedeanProduct

variable {K : Type*} [Field K]

private lemma borelSpace_units_of_field (F : Type*) [Field F] [TopologicalSpace F]
    [ContinuousInv₀ F] [MeasurableSpace F] [BorelSpace F] : BorelSpace Fˣ :=
  ⟨by change MeasurableSpace.comap (_root_.Units.val : Fˣ → F) ‹_› = borel Fˣ
      rw [BorelSpace.measurable_eq (α := F), ← borel_comap,
        (_root_.Units.isEmbedding_val₀ (G₀ := F)).eq_induced]⟩

private lemma lintegral_real_Icc_inv :
    ∫⁻ x in Set.Icc (1 : ℝ) (Real.exp 1), ENNReal.ofReal |x|⁻¹ ∂(volume : Measure ℝ) = 1 := by
  have hint : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Icc 1 (Real.exp 1)) volume :=
    ContinuousOn.integrableOn_Icc <|
      continuousOn_inv₀.mono fun _ hx ↦ (zero_lt_one.trans_le hx.1).ne'
  rw [setLIntegral_congr_fun measurableSet_Icc (fun _ hx ↦ by
      rw [abs_of_pos (zero_lt_one.trans_le hx.1)]),
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Icc
      fun _ hx ↦ inv_nonneg.mpr (zero_le_one.trans hx.1)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (Real.one_le_exp zero_le_one),
    integral_inv_of_pos zero_lt_one (Real.exp_pos 1), div_one, Real.log_exp, ENNReal.ofReal_one]

private lemma localInfMulTamagawa_real_Icc {w : InfinitePlace K} (hw : w.IsReal)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ] :
    localInfMulTamagawa w
      {u : w.Completionˣ | InfinitePlace.Completion.ringEquivRealOfIsReal hw (u : w.Completion) ∈
        Set.Icc (1 : ℝ) (Real.exp 1)} = 1 := by
  have _hbr := borelSpace_units_of_field ℝ
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  let E : Set ℝˣ := {u : ℝˣ | (u : ℝ) ∈ Set.Icc (1 : ℝ) (Real.exp 1)}
  have hE : MeasurableSet E := measurableSet_Icc.preimage _root_.Units.continuous_val.measurable
  have hval := congrArg (fun m ↦ m E) (localInfMulTamagawa_map_ringEquivReal hw)
  rw [Measure.map_apply (Continuous.units_map e.toMonoidHom
    (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).continuous).measurable hE] at hval
  have hemb := (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℝ)).measurableEmbedding
  have himg : _root_.Units.val '' E = Set.Icc (1 : ℝ) (Real.exp 1) := by
    ext r; simp only [mem_image, E, mem_ofPred_eq, mem_Icc]
    exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun ⟨hr1, hre⟩ ↦
      ⟨_root_.Units.mk0 r (zero_lt_one.trans_le hr1).ne', ⟨hr1, hre⟩, _root_.Units.val_mk0 _⟩⟩
  change localInfMulTamagawa w ((_root_.Units.map e.toMonoidHom) ⁻¹' E) = 1
  rw [hval, hemb.comap_apply, withDensity_apply _ (hemb.measurableSet_image.mpr hE), himg,
    lintegral_real_Icc_inv]

private lemma lintegral_complex_annulus :
    ∫⁻ z in {z : ℂ | ‖z‖ ∈ Set.Icc (1 : ℝ) (Real.exp 1)},
      ENNReal.ofReal (‖z‖ ^ 2)⁻¹ ∂(volume : Measure ℂ) = ENNReal.ofReal (2 * Real.pi) := by
  let A : Set ℂ := {z : ℂ | ‖z‖ ∈ Set.Icc (1 : ℝ) (Real.exp 1)}
  have hA : MeasurableSet A := measurableSet_Icc.preimage continuous_norm.measurable
  rw [← lintegral_indicator hA, ← Complex.lintegral_comp_polarCoord_symm]
  change ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, _ = _
  rw [Measure.volume_eq_prod, setLIntegral_prod]
  · have hinner (r : ℝ) (hr : r ∈ Set.Ioi (0 : ℝ)) :
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal r • A.indicator
            (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)⁻¹) (Complex.polarCoord.symm (r, θ)) ∂volume =
          (Set.Icc (1 : ℝ) (Real.exp 1)).indicator (fun r ↦ ENNReal.ofReal |r|⁻¹) r *
            ENNReal.ofReal (2 * Real.pi) := by
      have hr0 : (0 : ℝ) < r := hr
      have hc : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal r • A.indicator
          (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)⁻¹) (Complex.polarCoord.symm (r, θ)) =
          (Set.Icc (1 : ℝ) (Real.exp 1)).indicator
            (fun r ↦ ENNReal.ofReal |r|⁻¹) r := fun θ _ ↦ by
        have hn : ‖Complex.polarCoord.symm (r, θ)‖ = r := by simp [abs_of_pos hr0]
        by_cases hm : r ∈ Set.Icc (1 : ℝ) (Real.exp 1)
        · have hmem : Complex.polarCoord.symm (r, θ) ∈ A := by
            change ‖Complex.polarCoord.symm (r, θ)‖ ∈ Set.Icc (1 : ℝ) (Real.exp 1)
            rwa [hn]
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hm, hn, smul_eq_mul,
            ← ENNReal.ofReal_mul hr0.le, abs_of_pos hr0]
          exact congrArg ENNReal.ofReal (by field_simp [hr0.ne'] : r * (r ^ 2)⁻¹ = r⁻¹)
        · have hnot : Complex.polarCoord.symm (r, θ) ∉ A := by
            change ‖Complex.polarCoord.symm (r, θ)‖ ∉ Set.Icc (1 : ℝ) (Real.exp 1)
            rwa [hn]
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hm, smul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioo hc, setLIntegral_const, Real.volume_Ioo,
        sub_neg_eq_add, ← two_mul]
    have hsub_Ioi : Set.Icc (1 : ℝ) (Real.exp 1) ⊆ Set.Ioi (0 : ℝ) :=
      fun _ hr ↦ zero_lt_one.trans_le hr.1
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, setLIntegral_indicator measurableSet_Icc,
      Set.inter_eq_left.mpr hsub_Ioi, lintegral_real_Icc_inv, one_mul]
  · exact (measurable_fst.ennreal_ofReal.mul (((continuous_norm.measurable.pow_const
      2).inv.ennreal_ofReal.indicator hA).comp (Complex.equivRealProdCLM.symm.continuous.comp
        continuous_polarCoord_symm).measurable)).aemeasurable

private lemma localInfMulTamagawa_complex_annulus {w : InfinitePlace K} (hw : w.IsComplex)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ] :
    localInfMulTamagawa w
      {u : w.Completionˣ |
        ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex hw (u : w.Completion)‖ ∈
          Set.Icc (1 : ℝ) (Real.exp 1)} = 2 * ENNReal.ofReal (2 * Real.pi) := by
  have _hbc := borelSpace_units_of_field ℂ
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  let E : Set ℂˣ := {u : ℂˣ | ‖(u : ℂ)‖ ∈ Set.Icc (1 : ℝ) (Real.exp 1)}
  have hE : MeasurableSet E :=
    measurableSet_Icc.preimage (continuous_norm.comp _root_.Units.continuous_val).measurable
  have hval := congrArg (fun m ↦ m E) (localInfMulTamagawa_map_ringEquivComplex hw)
  rw [Measure.map_apply (Continuous.units_map e.toMonoidHom
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      hw).continuous).measurable hE] at hval
  have hemb := (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℂ)).measurableEmbedding
  have himg : _root_.Units.val '' E = {z : ℂ | ‖z‖ ∈ Set.Icc (1 : ℝ) (Real.exp 1)} := by
    ext z; simp only [mem_image, E, mem_ofPred_eq, mem_Icc]
    exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun ⟨hz1, hze⟩ ↦
      ⟨_root_.Units.mk0 z (norm_ne_zero_iff.mp (zero_lt_one.trans_le hz1).ne'), ⟨hz1, hze⟩,
        _root_.Units.val_mk0 _⟩⟩
  change localInfMulTamagawa w ((_root_.Units.map e.toMonoidHom) ⁻¹' E) = _
  rw [hval, hemb.comap_apply, withDensity_apply _ (hemb.measurableSet_image.mpr hE), himg,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, lintegral_complex_annulus]

private lemma secondCountable_completionUnits (w : InfinitePlace K) :
    SecondCountableTopology w.Completionˣ := by
  have _hsc : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  have _hsc_op : SecondCountableTopology w.Completionᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact _root_.Units.isEmbedding_embedProduct.secondCountableTopology

private lemma secondCountable_infAdeleUnits [NumberField K] :
    SecondCountableTopology (InfiniteAdeleRing K)ˣ := by
  have _hsc := secondCountable_completionUnits (K := K)
  exact (ContinuousMulEquiv.piUnits
    (M := fun w : InfinitePlace K ↦ w.Completion)).toHomeomorph.isEmbedding.secondCountableTopology

private lemma locallyCompact_completionUnits (w : InfinitePlace K) :
    LocallyCompactSpace w.Completionˣ := by
  have _hlc : LocallyCompactSpace w.Completion := by
    rcases isReal_or_isComplex w with hw | hw
    · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
        hw).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
    · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        hw).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  exact (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).locallyCompactSpace

private noncomputable def archimedeanTestBox (w : InfinitePlace K) : Set w.Completionˣ :=
  @dite _ w.IsReal (Classical.propDecidable _)
    (fun hw ↦ {u : w.Completionˣ |
      InfinitePlace.Completion.ringEquivRealOfIsReal hw (u : w.Completion) ∈
        Set.Icc (1 : ℝ) (Real.exp 1)})
    (fun hw ↦ {u : w.Completionˣ |
      ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (not_isReal_iff_isComplex.mp hw) (u : w.Completion)‖ ∈ Set.Icc (1 : ℝ) (Real.exp 1)})

private lemma isCompact_archimedeanTestBox (w : InfinitePlace K) :
    IsCompact (archimedeanTestBox w) := by
  classical
  dsimp only [archimedeanTestBox]
  have hopen := IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)
  split_ifs with hw
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    rw [show {u : w.Completionˣ | e (u : w.Completion) ∈ Set.Icc (1 : ℝ) (Real.exp 1)} =
        _root_.Units.val ⁻¹' (e.symm '' Set.Icc (1 : ℝ) (Real.exp 1)) from Set.ext fun u ↦ by
      simp only [mem_preimage, mem_image, mem_ofPred_eq]
      exact ⟨fun hu ↦ ⟨e u, hu, e.symm_apply_apply u⟩, fun ⟨r, hr, h⟩ ↦ h ▸ by simpa using hr⟩]
    exact hopen.isInducing.isCompact_preimage' (isCompact_Icc.image
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.continuous)
      fun _ ⟨r, hr, h⟩ ↦ ⟨_root_.Units.mk0 (e.symm r) (by simp [(zero_lt_one.trans_le hr.1).ne']),
        by simpa using h⟩
  · have hwc := not_isReal_iff_isComplex.mp hw
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc
    let A : Set ℂ := {z : ℂ | ‖z‖ ∈ Set.Icc (1 : ℝ) (Real.exp 1)}
    have hA : IsCompact A := (isCompact_closedBall (0 : ℂ) (Real.exp 1)).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
      fun _ hz ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
    rw [show {u : w.Completionˣ | ‖e (u : w.Completion)‖ ∈ Set.Icc (1 : ℝ) (Real.exp 1)} =
        _root_.Units.val ⁻¹' (e.symm '' A) from Set.ext fun u ↦ by
      simp only [mem_preimage, mem_image, mem_ofPred_eq, A]
      exact ⟨fun hu ↦ ⟨e u, hu, e.symm_apply_apply u⟩, fun ⟨z, hz, h⟩ ↦ h ▸ by simpa using hz⟩]
    exact hopen.isInducing.isCompact_preimage' (hA.image
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).symm.continuous)
      fun _ ⟨z, hz, h⟩ ↦ ⟨_root_.Units.mk0 (e.symm z)
        (by simp [norm_ne_zero_iff.mp (zero_lt_one.trans_le hz.1).ne']), by simpa using h⟩

private lemma interior_nonempty_archimedeanTestBox (w : InfinitePlace K) :
    (interior (archimedeanTestBox w)).Nonempty := by
  classical
  have h2_pos : (0 : ℝ) < (1 + Real.exp 1) / 2 := by positivity
  have h1lt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  dsimp only [archimedeanTestBox]; split_ifs with hw
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    refine ⟨_root_.Units.mk0 (e.symm ((1 + Real.exp 1) / 2))
      (by rw [ne_eq, map_eq_zero_iff _ e.symm.injective]; exact h2_pos.ne'),
      interior_maximal (s := {u : w.Completionˣ | e u ∈ Set.Icc 1 (Real.exp 1)})
        (t := {u : w.Completionˣ | e u ∈ Set.Ioo 1 (Real.exp 1)})
        (fun _ hu ↦ Set.Ioo_subset_Icc_self hu) (isOpen_Ioo.preimage
          ((InfinitePlace.Completion.isometryEquivRealOfIsReal hw).continuous.comp
            _root_.Units.continuous_val)) ?_⟩
    change e _ ∈ Set.Ioo (1 : ℝ) (Real.exp 1)
    simp only [_root_.Units.val_mk0, e.apply_symm_apply, Set.mem_Ioo]; constructor <;> linarith
  · let hwc := not_isReal_iff_isComplex.mp hw
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc
    refine ⟨_root_.Units.mk0 (e.symm (((1 + Real.exp 1) / 2 : ℝ) : ℂ))
      (by rw [ne_eq, map_eq_zero_iff _ e.symm.injective, Complex.ofReal_eq_zero]; exact h2_pos.ne'),
      interior_maximal (s := {u : w.Completionˣ | ‖e u‖ ∈ Set.Icc 1 (Real.exp 1)})
        (t := {u : w.Completionˣ | ‖e u‖ ∈ Set.Ioo 1 (Real.exp 1)})
        (fun _ hu ↦ Set.Ioo_subset_Icc_self hu) (isOpen_Ioo.preimage ((continuous_norm.comp
          (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).continuous).comp
            _root_.Units.continuous_val)) ?_⟩
    change ‖e _‖ ∈ Set.Ioo (1 : ℝ) (Real.exp 1)
    simp only [_root_.Units.val_mk0, e.apply_symm_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h2_pos, Set.mem_Ioo]; constructor <;> linarith

private lemma infAdeleMulTamagawa_eq_comap_mixed [NumberField K]
    [MeasurableSpace (InfiniteAdeleRing K)ˣ] [BorelSpace (InfiniteAdeleRing K)ˣ] :
    (mixedMulTamagawa K).comap (infAdeleUnitsToMixed K) = infAdeleMulTamagawa K := by
  classical
  let ν : Measure (InfiniteAdeleRing K)ˣ := (mixedMulTamagawa K).comap (infAdeleUnitsToMixed K)
  have hopen := isOpenEmbedding_infAdeleUnitsToMixed K; have hemb := hopen.measurableEmbedding
  have _hν_inv : ν.IsMulLeftInvariant := ⟨fun g ↦ by
    ext s hs; rw [Measure.map_apply (continuous_const_mul g).measurable hs,
      hemb.comap_apply, hemb.comap_apply]
    have himg : infAdeleUnitsToMixed K '' ((g * ·) ⁻¹' s) =
        (infAdeleUnitsToMixed K g⁻¹ * ·) '' (infAdeleUnitsToMixed K '' s) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨infAdeleUnitsToMixed K (g * x), ⟨g * x, hx, rfl⟩,
          by dsimp only; rw [← map_mul, inv_mul_cancel_left]⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨g⁻¹ * z, by simpa [Set.mem_preimage] using hz, by dsimp only; rw [map_mul]⟩
    rw [himg]
    exact mixedMulTamagawa_image_mul_left (mixedEmbedding_norm_infAdeleUnitsToMixed_ne_zero g⁻¹) _⟩
  have _hν_fin : IsFiniteMeasureOnCompacts ν := ⟨fun C hC ↦ by
    rw [hemb.comap_apply]; have hKC := hC.image hopen.continuous
    rw [mixedMulTamagawa_apply hKC.isClosed.measurableSet]
    obtain ⟨M, hM⟩ := hKC.exists_bound_of_continuousOn
      ((mixedEmbedding.continuous_norm K).continuousOn.inv₀ fun _ ⟨x, _, hx⟩ ↦
        hx ▸ mixedEmbedding_norm_infAdeleUnitsToMixed_ne_zero x)
    have hle : ∫⁻ y in infAdeleUnitsToMixed K '' C, ENNReal.ofReal (mixedEmbedding.norm y)⁻¹
          ∂volume ≤ ENNReal.ofReal M * volume (infAdeleUnitsToMixed K '' C) :=
      (setLIntegral_mono' hKC.isClosed.measurableSet fun y hy ↦ ENNReal.ofReal_le_ofReal <|
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM y hy)).trans
        (setLIntegral_const _ _).le
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)
      (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKC.measure_lt_top))⟩
  have _hsc_inf := secondCountable_infAdeleUnits (K := K)
  have _hν_sf : SigmaFinite ν := inferInstance
  let shell : Set (InfiniteAdeleRing K)ˣ :=
    {x : (InfiniteAdeleRing K)ˣ | ‖(x : InfiniteAdeleRing K)‖ ∈ Set.Ioc 1 (Real.exp 1)}
  let S_sh : Set (InfiniteAdeleRing K)ˣ := unitFundamentalDomainInf K ∩ shell
  have _hcnt_u : Countable (𝓞 K)ˣ := inferInstance
  have hFD_inf : IsFundamentalDomain (𝓞 K)ˣ (unitFundamentalDomainInf K) ν :=
    IsFundamentalDomain.mk' (measurableSet_unitFundamentalDomainInf K).nullMeasurableSet
      (existsUnique_unit_smul_mem_unitFundamentalDomainInf K)
  have hFD_pre : IsFundamentalDomain (𝓞 K)ˣ
      (infAdeleUnitsToMixed K ⁻¹' unitFundamentalDomainMixed K) ν :=
    IsFundamentalDomain.mk' ((measurableSet_unitFundamentalDomainMixed K).preimage
      hopen.continuous.measurable).nullMeasurableSet fun x ↦ by
        simpa only [Set.mem_preimage, infAdeleUnitsToMixed_unit_smul] using
          existsUnique_unit_smul_mem_unitFundamentalDomainMixed
            (mixedEmbedding_norm_infAdeleUnitsToMixed_ne_zero x)
  have hinv_shell (u : (𝓞 K)ˣ) : (fun x ↦ u • x) ⁻¹' shell = shell := by
    ext x; simp only [shell, mem_preimage, mem_ofPred_eq]
    rw [← mixedEmbedding_norm_infAdeleUnitsToMixed, ← mixedEmbedding_norm_infAdeleUnitsToMixed,
      infAdeleUnitsToMixed_unit_smul, mixedEmbedding.norm_unit_smul]
  have hmeas_shell : MeasurableSet shell := by
    rw [show shell = (fun x ↦ mixedEmbedding.norm (infAdeleUnitsToMixed K x)) ⁻¹'
        Set.Ioc 1 (Real.exp 1) from Set.ext fun x ↦ by simp [shell]]
    exact measurableSet_Ioc.preimage
      ((mixedEmbedding.continuous_norm K).comp hopen.continuous).measurable
  have _hsmul_inv : SMulInvariantMeasure (𝓞 K)ˣ (InfiniteAdeleRing K)ˣ ν :=
    ⟨fun u s _ ↦ measure_preimage_mul ν (unitEmbeddingInf K u) s⟩
  have hS_img : infAdeleUnitsToMixed K ''
      (infAdeleUnitsToMixed K ⁻¹' unitFundamentalDomainMixed K ∩ shell) =
      unitFundamentalDomainMixed K ∩ {y | mixedEmbedding.norm y ∈ Set.Ioc 1 (Real.exp 1)} := by
    ext y; constructor
    · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
      exact ⟨hx₁, by
        change mixedEmbedding.norm (infAdeleUnitsToMixed K x) ∈ Set.Ioc (1 : ℝ) (Real.exp 1)
        rwa [mixedEmbedding_norm_infAdeleUnitsToMixed]⟩
    · rintro ⟨hy₁, hy₂⟩
      have huy : IsUnit y := TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mpr
        (fundamentalCone.norm_pos_of_mem
          (unitFundamentalDomainMixed_subset_fundamentalCone K hy₁)).ne'
      let x : (InfiniteAdeleRing K)ˣ := _root_.Units.mapEquiv
        (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toMulEquiv huy.unit
      have hxy : infAdeleUnitsToMixed K x = y := by
        rw [infAdeleUnitsToMixed_apply, InfiniteAdeleRing.homeomorphMixedSpace_apply]
        exact (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply y
      refine ⟨x, ⟨?_, ?_⟩, hxy⟩
      · change infAdeleUnitsToMixed K x ∈ unitFundamentalDomainMixed K
        rwa [hxy]
      · change ‖(x : InfiniteAdeleRing K)‖ ∈ Set.Ioc (1 : ℝ) (Real.exp 1)
        rwa [← mixedEmbedding_norm_infAdeleUnitsToMixed, hxy]
  have hS_eq : ν S_sh = ν (infAdeleUnitsToMixed K ⁻¹' unitFundamentalDomainMixed K ∩ shell) := by
    simpa only [S_sh, Set.inter_comm] using hFD_inf.measure_set_eq hFD_pre hmeas_shell hinv_shell
  have hν_S : ν S_sh = infAdeleMulTamagawa K S_sh := by
    rw [hS_eq, hemb.comap_apply, hS_img, mixedMulTamagawa_unitFundamentalDomainMixed_unitShell,
      infAdeleMulTamagawa_unitFundamentalDomainInf_unitShell]
  have hS_val : infAdeleMulTamagawa K S_sh = 2 ^ nrRealPlaces K *
      ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
      ENNReal.ofReal (NumberField.Units.regulator K) / (torsionOrder K : ℝ≥0∞) :=
    infAdeleMulTamagawa_unitFundamentalDomainInf_unitShell
  have hS_pos : infAdeleMulTamagawa K S_sh ≠ 0 := by
    rw [hS_val]; exact (ENNReal.div_pos (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'))
      (ENNReal.ofReal_pos.mpr (NumberField.Units.regulator_pos K)).ne')
      (ENNReal.natCast_ne_top _)).ne'
  have hS_top : infAdeleMulTamagawa K S_sh ≠ ∞ := by
    rw [hS_val]; exact ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      ENNReal.ofReal_ne_top) (Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K))
  change ν = infAdeleMulTamagawa K
  rw [measure_eq_div_smul ν (infAdeleMulTamagawa K) hS_pos hS_top, hν_S,
    ENNReal.div_self hS_pos hS_top, one_smul]

/-- The archimedean Tamagawa measure `infAdeleMulTamagawa K` on `(InfiniteAdeleRing K)ˣ` is the
pushforward of the product `Measure.pi (fun w ↦ localInfMulTamagawa w)` along the canonical
topological group isomorphism `(∀ w, w.Completionˣ) ≃ₜ* (InfiniteAdeleRing K)ˣ`. -/
theorem infAdeleMulTamagawa_eq_map_pi_localInfMulTamagawa [NumberField K]
    [mInf : MeasurableSpace (InfiniteAdeleRing K)ˣ] [bInf : BorelSpace (InfiniteAdeleRing K)ˣ]
    [∀ w : InfinitePlace K, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace K, BorelSpace w.Completion]
    [∀ w : InfinitePlace K, MeasurableSpace w.Completionˣ]
    [∀ w : InfinitePlace K, BorelSpace w.Completionˣ] :
    infAdeleMulTamagawa K =
      @Measure.map _ (InfiniteAdeleRing K)ˣ _ mInf
        ((ContinuousMulEquiv.piUnits
          (M := fun w : InfinitePlace K ↦ w.Completion)).symm :
          (∀ w : InfinitePlace K, w.Completionˣ) → (InfiniteAdeleRing K)ˣ)
        (Measure.pi (fun w : InfinitePlace K ↦ localInfMulTamagawa w)) := by
  classical
  have _hsc_w := secondCountable_completionUnits (K := K)
  have _hsc_inf := secondCountable_infAdeleUnits (K := K)
  have _hlc_w := locallyCompact_completionUnits (K := K)
  let ePi : (InfiniteAdeleRing K)ˣ ≃ₜ* ∀ w : InfinitePlace K, w.Completionˣ :=
    ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace K ↦ w.Completion)
  have _hlc_inf : LocallyCompactSpace (InfiniteAdeleRing K)ˣ :=
    ePi.toHomeomorph.locallyCompactSpace_iff.mpr Pi.locallyCompactSpace_of_finite
  have _hb_pi : BorelSpace (∀ w : InfinitePlace K, w.Completionˣ) := inferInstance
  let B_pi : Set (∀ w : InfinitePlace K, w.Completionˣ) := Set.univ.pi archimedeanTestBox
  have hB_pi_int : (interior B_pi).Nonempty := by
    rw [interior_pi_set Set.finite_univ]
    choose u hu using interior_nonempty_archimedeanTestBox (K := K)
    exact ⟨u, fun w _ ↦ hu w⟩
  let K₀ : PositiveCompacts (InfiniteAdeleRing K)ˣ :=
    ⟨⟨ePi ⁻¹' B_pi, ePi.toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi isCompact_archimedeanTestBox)⟩, by
      change (interior (ePi.toHomeomorph ⁻¹' B_pi)).Nonempty
      rw [← ePi.toHomeomorph.preimage_interior]; exact hB_pi_int.preimage ePi.surjective⟩
  let μ_pi := Measure.pi (fun w : InfinitePlace K ↦ localInfMulTamagawa w)
  let μ_rhs : Measure (InfiniteAdeleRing K)ˣ :=
    @Measure.map _ (InfiniteAdeleRing K)ˣ _ mInf (ePi.symm : _ → (InfiniteAdeleRing K)ˣ) μ_pi
  have _hinv_rhs : μ_rhs.IsMulLeftInvariant :=
    isMulLeftInvariant_map ePi.symm.toMulEquiv.toMulHom ePi.symm.continuous.measurable
      ePi.symm.surjective
  have _hsf_rhs : SigmaFinite μ_rhs := ePi.symm.toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  have hval_rhs : μ_rhs K₀ = (2 * ENNReal.ofReal (2 * Real.pi)) ^ nrComplexPlaces K := by
    change μ_pi.map ePi.symm.toHomeomorph.toMeasurableEquiv (ePi ⁻¹' B_pi) = _
    rw [ePi.symm.toHomeomorph.toMeasurableEquiv.map_apply,
      show ePi.symm.toHomeomorph.toMeasurableEquiv ⁻¹' (ePi ⁻¹' B_pi) = B_pi from
        Set.ext fun y ↦ by change ePi (ePi.symm y) ∈ B_pi ↔ y ∈ B_pi; rw [ePi.apply_symm_apply],
      Measure.pi_pi]
    have hterm (w : InfinitePlace K) : localInfMulTamagawa w (archimedeanTestBox w) =
        if w.IsReal then 1 else 2 * ENNReal.ofReal (2 * Real.pi) := by
      dsimp only [archimedeanTestBox]; split_ifs with hw
      · exact localInfMulTamagawa_real_Icc hw
      · exact localInfMulTamagawa_complex_annulus (not_isReal_iff_isComplex.mp hw)
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1; rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_isReal_iff_isComplex)
  have hval_lhs : infAdeleMulTamagawa K K₀ =
      (2 * ENNReal.ofReal (2 * Real.pi)) ^ nrComplexPlaces K := by
    let B_real : Set ({w : InfinitePlace K // w.IsReal} → ℝ) :=
      Set.univ.pi fun _ ↦ Set.Icc (1 : ℝ) (Real.exp 1)
    let B_cplx : Set ({w : InfinitePlace K // w.IsComplex} → ℂ) :=
      Set.univ.pi fun _ ↦ {z : ℂ | ‖z‖ ∈ Set.Icc (1 : ℝ) (Real.exp 1)}
    rw [← infAdeleMulTamagawa_eq_comap_mixed,
      (isOpenEmbedding_infAdeleUnitsToMixed K).measurableEmbedding.comap_apply]
    have hreal_c (x : (InfiniteAdeleRing K)ˣ) (w : {w : InfinitePlace K // w.IsReal}) :
        (infAdeleUnitsToMixed K x).1 w =
          InfinitePlace.Completion.ringEquivRealOfIsReal w.property
              (ePi x w.val : w.val.Completion) := by
      rw [infAdeleUnitsToMixed_apply, InfiniteAdeleRing.homeomorphMixedSpace_apply,
        InfiniteAdeleRing.ringEquiv_mixedSpace_apply]; rfl
    have hcplx_c (x : (InfiniteAdeleRing K)ˣ) (w : {w : InfinitePlace K // w.IsComplex}) :
        (infAdeleUnitsToMixed K x).2 w =
          InfinitePlace.Completion.ringEquivComplexOfIsComplex w.property
            (ePi x w.val : w.val.Completion) := by
      rw [infAdeleUnitsToMixed_apply, InfiniteAdeleRing.homeomorphMixedSpace_apply,
        InfiniteAdeleRing.ringEquiv_mixedSpace_apply]; rfl
    have himg : infAdeleUnitsToMixed K '' (K₀ : Set (InfiniteAdeleRing K)ˣ) =
        B_real ×ˢ B_cplx := by
      ext ⟨xr, xc⟩; constructor
      · rintro ⟨x, hx, hxe⟩; refine ⟨fun w _ ↦ ?_, fun w _ ↦ ?_⟩
        · have hmem := hx w.val trivial
          dsimp only [archimedeanTestBox] at hmem; rw [dite_eq_left w.property] at hmem
          rw [← congrArg Prod.fst hxe, hreal_c]; exact hmem
        · have hmem := hx w.val trivial; dsimp only [archimedeanTestBox] at hmem
          rw [dite_eq_right (not_isReal_iff_isComplex.mpr w.property)] at hmem
          rw [← congrArg Prod.snd hxe, hcplx_c]; exact hmem
      · rintro ⟨hxr, hxc⟩
        have hunit : IsUnit ((xr, xc) : mixedSpace K) := by
          rw [TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero,
            mixedEmbedding.norm_apply]
          refine Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero _ ?_
          rcases isReal_or_isComplex w with hw | hw
          · rw [normAtPlace_apply_of_isReal hw]
            exact norm_ne_zero_iff.mpr (zero_lt_one.trans_le (hxr ⟨w, hw⟩ trivial).1).ne'
          · rw [normAtPlace_apply_of_isComplex hw]
            exact (zero_lt_one.trans_le (hxc ⟨w, hw⟩ trivial).1).ne'
        let x : (InfiniteAdeleRing K)ˣ := _root_.Units.mapEquiv
          (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toMulEquiv hunit.unit
        have hx_eq : infAdeleUnitsToMixed K x = (xr, xc) := by
          rw [infAdeleUnitsToMixed_apply, InfiniteAdeleRing.homeomorphMixedSpace_apply]
          exact (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply (xr, xc)
        refine ⟨x, fun w _ ↦ ?_, hx_eq⟩
        dsimp only [archimedeanTestBox]; split_ifs with hw
        · have h1 := congrFun (congrArg Prod.fst hx_eq) ⟨w, hw⟩
          rw [hreal_c x ⟨w, hw⟩] at h1
          change InfinitePlace.Completion.ringEquivRealOfIsReal hw (ePi x w : w.Completion) ∈
            Set.Icc (1 : ℝ) (Real.exp 1)
          rw [h1]; exact hxr ⟨w, hw⟩ trivial
        · have hwc := not_isReal_iff_isComplex.mp hw
          have h2 := congrFun (congrArg Prod.snd hx_eq) ⟨w, hwc⟩
          rw [hcplx_c x ⟨w, hwc⟩] at h2
          change ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc
            (ePi x w : w.Completion)‖ ∈ Set.Icc (1 : ℝ) (Real.exp 1)
          rw [h2]; exact hxc ⟨w, hwc⟩ trivial
    have hnorm_split (p : mixedSpace K) : ENNReal.ofReal (mixedEmbedding.norm p)⁻¹ =
        (∏ w : {w : InfinitePlace K // w.IsReal}, ENNReal.ofReal |p.1 w|⁻¹) *
          ∏ w : {w : InfinitePlace K // w.IsComplex}, ENNReal.ofReal (‖p.2 w‖ ^ 2)⁻¹ := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _)),
        ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)),
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _)),
        Finset.prod_inv_distrib, Finset.prod_inv_distrib, ← mul_inv]
      congr 2; rw [mixedEmbedding.norm_apply,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w : InfinitePlace K ↦ w.IsReal)]
      congr 1
      · refine Finset.prod_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w _ ↦ ⟨w.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.property⟩, rfl⟩) fun w hw
              ↦ ?_
        have hwr := (Finset.mem_filter.mp hw).2
        rw [normAtPlace_apply_of_isReal hwr, mult_isReal ⟨w, hwr⟩, pow_one, Real.norm_eq_abs]
      · refine Finset.prod_bij
          (fun w hw ↦ ⟨w, not_isReal_iff_isComplex.mp (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w _ ↦ ⟨w.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            not_isReal_iff_isComplex.mpr w.property⟩, rfl⟩) fun w hw ↦ ?_
        have hwc := not_isReal_iff_isComplex.mp (Finset.mem_filter.mp hw).2
        rw [normAtPlace_apply_of_isComplex hwc, mult_isComplex ⟨w, hwc⟩]
    have hBm : MeasurableSet (B_real ×ˢ B_cplx) :=
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).prod
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.preimage continuous_norm.measurable)
    rw [himg, mixedMulTamagawa_apply hBm]; simp_rw [hnorm_split]
    have hm1 : Measurable (fun xr : {w : InfinitePlace K // w.IsReal} → ℝ ↦
        ∏ w, ENNReal.ofReal |xr w|⁻¹) :=
      Finset.measurable_prod _ fun w _ ↦ (continuous_abs.measurable.comp
        (measurable_pi_apply w : Measurable fun xr : _ → ℝ ↦ xr w)).inv.ennreal_ofReal
    have hm2 : Measurable (fun xc : {w : InfinitePlace K // w.IsComplex} → ℂ ↦
        ∏ w, ENNReal.ofReal (‖xc w‖ ^ 2)⁻¹) :=
      Finset.measurable_prod _ fun w _ ↦ ((continuous_norm.measurable.comp
        (measurable_pi_apply w : Measurable fun xc : _ → ℂ ↦ xc w)).pow_const
          2).inv.ennreal_ofReal
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul (μ := (volume : Measure _).restrict B_real)
        (ν := (volume : Measure _).restrict B_cplx) hm1.aemeasurable hm2.aemeasurable]
    have hreal_int : ∫⁻ xr in B_real,
        ∏ w : {w : InfinitePlace K // w.IsReal}, ENNReal.ofReal |xr w|⁻¹ ∂volume = 1 := by
      rw [volume_pi, Measure.restrict_pi_pi, TauCeti.lintegral_fintype_prod_eq_prod
        (fun _ : {w : InfinitePlace K // w.IsReal} ↦
          (volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) (Real.exp 1)))
        (f := fun _ x ↦ ENNReal.ofReal |x|⁻¹)
        (fun _ ↦ continuous_abs.measurable.inv.ennreal_ofReal)]
      simp_rw [lintegral_real_Icc_inv, Finset.prod_const_one]
    have hcplx_int : ∫⁻ xc in B_cplx,
        ∏ w : {w : InfinitePlace K // w.IsComplex}, ENNReal.ofReal (‖xc w‖ ^ 2)⁻¹ ∂volume =
        ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K := by
      rw [volume_pi, Measure.restrict_pi_pi, TauCeti.lintegral_fintype_prod_eq_prod
        (fun _ : {w : InfinitePlace K // w.IsComplex} ↦
          (volume : Measure ℂ).restrict {z : ℂ | ‖z‖ ∈ Set.Icc (1 : ℝ) (Real.exp 1)})
        (f := fun _ z ↦ ENNReal.ofReal (‖z‖ ^ 2)⁻¹)
        (fun _ ↦ (continuous_norm.measurable.pow_const 2).inv.ennreal_ofReal)]
      simp_rw [lintegral_complex_annulus, Finset.prod_const, Finset.card_univ]
    rw [hreal_int, hcplx_int, one_mul, mul_pow]
  calc infAdeleMulTamagawa K = infAdeleMulTamagawa K K₀ • Measure.haarMeasure K₀ :=
        Measure.haarMeasure_unique (infAdeleMulTamagawa K) K₀
    _ = μ_rhs K₀ • Measure.haarMeasure K₀ := by rw [hval_lhs, hval_rhs]
    _ = μ_rhs := (Measure.haarMeasure_unique μ_rhs K₀).symm

end ArchimedeanProduct

/-! ### Restricted product of local multiplicative Tamagawa measures -/

section RestrictedProductTamagawa

variable (K : Type*) [Field K] [NumberField K]

private abbrev FiniteIdeleRG :=
  Πʳ v : HeightOneSpectrum (𝓞 K),
    [(v.adicCompletion K)ˣ,
      ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ)]

private lemma isOpen_localIntegralUnits (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen (((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
      Subgroup (v.adicCompletion K)ˣ) : Set (v.adicCompletion K)ˣ) :=
  Submonoid.isOpen_units (Valued.isOpen_valuationSubring _)

private lemma isCompact_localIntegralUnits (v : HeightOneSpectrum (𝓞 K)) :
    IsCompact (((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
      Subgroup (v.adicCompletion K)ˣ) : Set (v.adicCompletion K)ˣ) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [show ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
      Set (v.adicCompletion K)ˣ) =
      (TauCeti.unitFiltration (v.adicCompletion K) 0 : Set (v.adicCompletion K)ˣ) from
    Set.ext fun u ↦ by
      rw [SetLike.mem_coe, SetLike.mem_coe,
        HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff]
      exact HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
  exact TauCeti.isCompact_unitFiltration 0

private lemma isTopologicalGroup_finiteIdeleRG : IsTopologicalGroup (FiniteIdeleRG K) := by
  let _ : Fact (∀ v : HeightOneSpectrum (𝓞 K), IsOpen ((Submonoid.ofClass
      (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ)) :=
    ⟨isOpen_localIntegralUnits K⟩
  exact RestrictedProduct.isTopologicalGroup _

private lemma locallyCompactSpace_finiteIdeleRG : LocallyCompactSpace (FiniteIdeleRG K) := by
  let _ : Fact (∀ v : HeightOneSpectrum (𝓞 K), IsOpen ((Submonoid.ofClass
      (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ)) :=
    ⟨isOpen_localIntegralUnits K⟩
  exact RestrictedProduct.locallyCompactSpace_of_group _
    (.of_forall (isCompact_localIntegralUnits K))

private lemma secondCountableTopology_localUnits (v : HeightOneSpectrum (𝓞 K)) :
    SecondCountableTopology (v.adicCompletion K)ˣ := by
  have _hlf : IsNonarchimedeanLocalField (v.adicCompletion K) := inferInstance
  have _hsc : SecondCountableTopology (v.adicCompletion K) := inferInstance
  have _hsc_op : SecondCountableTopology (v.adicCompletion K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact _root_.Units.isEmbedding_embedProduct.secondCountableTopology

private lemma locallyCompactSpace_localUnits (v : HeightOneSpectrum (𝓞 K)) :
    LocallyCompactSpace (v.adicCompletion K)ˣ := by
  have _hlf : IsNonarchimedeanLocalField (v.adicCompletion K) := inferInstance
  have _hlc : LocallyCompactSpace (v.adicCompletion K) := inferInstance
  exact (IsOpenUnits.isOpenEmbedding_unitsVal (M := v.adicCompletion K)).locallyCompactSpace

private lemma eventually_localFiniteMulTamagawa_integralUnits
    (mLoc : ∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ)
    (bLoc : ∀ v : HeightOneSpectrum (𝓞 K), @BorelSpace _ _ (mLoc v)) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      @localFiniteMulTamagawa K _ _ v (mLoc v) (bLoc v)
        ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ) =
          1 := by
  filter_upwards [eventually_localDiscrFactor_eq_one (K := K)] with v hv
  rw [@localFiniteMulTamagawa_integralUnits K _ _ v (mLoc v) (bLoc v), hv]

private noncomputable def finiteIdeleRPWith [MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ]
    (mLoc : ∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ)
    (bLoc : ∀ v : HeightOneSpectrum (𝓞 K), @BorelSpace _ _ (mLoc v)) :
    Measure (FiniteAdeleRing (𝓞 K) K)ˣ :=
  let _ : MeasurableSpace (FiniteIdeleRG K) := borel (FiniteIdeleRG K)
  have _ : BorelSpace (FiniteIdeleRG K) := ⟨rfl⟩
  @Measure.map _ (FiniteAdeleRing (𝓞 K) K)ˣ (borel _) _
    (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K).symm
    (@TauCeti.MeasureTheory.restrictedProductHaar
      (HeightOneSpectrum (𝓞 K)) (fun v ↦ (v.adicCompletion K)ˣ) _ _ _ mLoc
      (fun v ↦ (Submonoid.ofClass (v.adicCompletionIntegers K)).units)
      (isOpen_localIntegralUnits K) (isCompact_localIntegralUnits K)
      (borel (FiniteIdeleRG K)) ⟨rfl⟩
      (fun v ↦ @localFiniteMulTamagawa K _ _ v (mLoc v) (bLoc v)))

/-- The restricted product of the local multiplicative Tamagawa measures
$\bigotimes_{v \nmid \infty} \mu_v$ on the finite idele group $(\mathbb{A}_K^f)^\times$. -/
noncomputable def finiteIdeleRestrictedProductTamagawa
    [MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ] :
    Measure (FiniteAdeleRing (𝓞 K) K)ˣ :=
  finiteIdeleRPWith K (fun v ↦ borel (v.adicCompletion K)ˣ)
    (fun v ↦ @BorelSpace.mk _ _ (borel (v.adicCompletion K)ˣ) rfl)

private lemma finiteIdeleRestrictedProductTamagawa_eq_with
    [MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ]
    (mLoc : ∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ)
    (bLoc : ∀ v : HeightOneSpectrum (𝓞 K), @BorelSpace _ _ (mLoc v)) :
    finiteIdeleRestrictedProductTamagawa K = finiteIdeleRPWith K mLoc bLoc := by
  have hm : (fun v : HeightOneSpectrum (𝓞 K) ↦ borel (v.adicCompletion K)ˣ) = mLoc :=
    funext fun v ↦ (bLoc v).measurable_eq.symm
  cases hm
  have hb : (fun v : HeightOneSpectrum (𝓞 K) ↦
      @BorelSpace.mk _ _ (borel (v.adicCompletion K)ˣ) rfl) = bLoc := Subsingleton.elim _ _
  cases hb; rfl

private lemma isHaarMeasure_finiteIdeleRPWith
    [MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ] [BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ]
    (mLoc : ∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ)
    (bLoc : ∀ v : HeightOneSpectrum (𝓞 K), @BorelSpace _ _ (mLoc v)) :
    (finiteIdeleRPWith K mLoc bLoc).IsHaarMeasure := by
  let _ := mLoc; let _ := bLoc
  let _ : MeasurableSpace (FiniteIdeleRG K) := borel (FiniteIdeleRG K)
  have _hbrg : BorelSpace (FiniteIdeleRG K) := ⟨rfl⟩
  have _hcnt := NumberField.countable_heightOneSpectrum K
  have _hsc_v := secondCountableTopology_localUnits K
  have _htg := isTopologicalGroup_finiteIdeleRG K
  have _hlc := locallyCompactSpace_finiteIdeleRG K
  have _hsc : SecondCountableTopology (FiniteIdeleRG K) :=
    (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K)
      K).symm.toHomeomorph.isEmbedding.secondCountableTopology
  have _hhaar : (TauCeti.MeasureTheory.restrictedProductHaar
      (fun v : HeightOneSpectrum (𝓞 K) ↦ (Submonoid.ofClass (v.adicCompletionIntegers K)).units)
      (isOpen_localIntegralUnits K) (isCompact_localIntegralUnits K)
      (fun v ↦ @localFiniteMulTamagawa K _ _ v (mLoc v) (bLoc v))).IsHaarMeasure :=
    TauCeti.MeasureTheory.isHaarMeasure_restrictedProductHaar _ _ _ _
      (eventually_localFiniteMulTamagawa_integralUnits K mLoc bLoc)
  exact (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K).symm.toMulEquiv.isHaarMeasure_map _
    (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K).symm.continuous
    (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K).continuous

/-- `finiteIdeleRestrictedProductTamagawa K` is a Haar measure on `(FiniteAdeleRing (𝓞 K) K)ˣ`. -/
instance instIsHaarMeasureFiniteIdeleRestrictedProductTamagawa
    [MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ] [BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ] :
    (finiteIdeleRestrictedProductTamagawa K).IsHaarMeasure :=
  isHaarMeasure_finiteIdeleRPWith K (fun v ↦ borel (v.adicCompletion K)ˣ)
    (fun v ↦ @BorelSpace.mk _ _ (borel (v.adicCompletion K)ˣ) rfl)

/-- The everywhere-integral finite units $\widehat{\mathcal{O}}_K^\times$ have restricted product
Tamagawa measure $\lvert \mathrm{disc}(K) \rvert^{-1/2}$. -/
theorem finiteIdeleRestrictedProductTamagawa_integralUnits
    [MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ] [BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ] :
    finiteIdeleRestrictedProductTamagawa K
      (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ) =
      ENNReal.ofReal ((Real.sqrt |(NumberField.discr K : ℝ)|)⁻¹) := by
  let _ : ∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ :=
    fun v ↦ borel (v.adicCompletion K)ˣ
  have _hbloc : ∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ := fun _ ↦ ⟨rfl⟩
  let _ : MeasurableSpace (FiniteIdeleRG K) := borel (FiniteIdeleRG K)
  have _hbrg : BorelSpace (FiniteIdeleRG K) := ⟨rfl⟩
  let e := FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K
  have hpre : e.symm.toHomeomorph.toMeasurableEquiv ⁻¹'
      (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ) =
      {x : FiniteIdeleRG K |
        ∀ v, x v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units} := by
    ext x; simp only [mem_preimage, SetLike.mem_coe, FiniteAdeleRing.mem_integralUnits_iff,
      mem_ofPred_eq]
    refine forall_congr' fun v ↦ ?_
    change Valued.v (((FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K).symm x :
      FiniteAdeleRing (𝓞 K) K) v) = 1 ↔ _
    rw [FiniteAdeleRing.unitsContinuousMulEquiv_symm_apply_apply]
    exact (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one (v := v)).symm
  change (TauCeti.MeasureTheory.restrictedProductHaar
    (fun v : HeightOneSpectrum (𝓞 K) ↦ (Submonoid.ofClass (v.adicCompletionIntegers K)).units)
    (isOpen_localIntegralUnits K) (isCompact_localIntegralUnits K)
    (fun v ↦ localFiniteMulTamagawa v)).map e.symm.toHomeomorph.toMeasurableEquiv _ = _
  rw [e.symm.toHomeomorph.toMeasurableEquiv.map_apply, hpre,
    TauCeti.MeasureTheory.restrictedProductHaar_integralSubgroup]
  simp_rw [localFiniteMulTamagawa_integralUnits]; exact finprod_localDiscrFactor

/-- Finite-box factorization for `finiteIdeleRestrictedProductTamagawa K`. -/
theorem finiteIdeleRestrictedProductTamagawa_box
    [MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ] [BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ]
    [mLoc : ∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [bLoc : ∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (E : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)ˣ)
    (hEout : ∀ v ∉ S, E v = ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
      Set (v.adicCompletion K)ˣ)) :
    finiteIdeleRestrictedProductTamagawa K
      {x : (FiniteAdeleRing (𝓞 K) K)ˣ |
        ∀ v, _root_.Units.map (RestrictedProduct.evalMonoidHom _ v) x ∈ E v} =
      (∏ v ∈ S, localFiniteMulTamagawa v (E v)) *
        ∏ᶠ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}, localFiniteMulTamagawa v.val
          ((Submonoid.ofClass (v.val.adicCompletionIntegers K)).units :
            Set (v.val.adicCompletion K)ˣ) := by
  let _ : MeasurableSpace (FiniteIdeleRG K) := borel (FiniteIdeleRG K)
  have _hbrg : BorelSpace (FiniteIdeleRG K) := ⟨rfl⟩
  have _hcnt := NumberField.countable_heightOneSpectrum K
  have _hsc_v := secondCountableTopology_localUnits K
  have _hlc_v := locallyCompactSpace_localUnits K
  have _htg := isTopologicalGroup_finiteIdeleRG K; have _hlc := locallyCompactSpace_finiteIdeleRG K
  have _hsc : SecondCountableTopology (FiniteIdeleRG K) :=
    (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K)
      K).symm.toHomeomorph.isEmbedding.secondCountableTopology
  let e := FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K
  have hpre : e.symm.toHomeomorph.toMeasurableEquiv ⁻¹'
      {x : (FiniteAdeleRing (𝓞 K) K)ˣ |
        ∀ v, _root_.Units.map (RestrictedProduct.evalMonoidHom _ v) x ∈ E v} =
      {x : FiniteIdeleRG K | ∀ v, x v ∈ E v} := by
    ext x; simp only [mem_preimage, mem_ofPred_eq]
    exact forall_congr' fun v ↦ by
      rw [show _root_.Units.map (RestrictedProduct.evalMonoidHom _ v)
          (e.symm.toHomeomorph.toMeasurableEquiv x) = x v from
        _root_.Units.ext (FiniteAdeleRing.unitsContinuousMulEquiv_symm_apply_apply x v)]
  rw [finiteIdeleRestrictedProductTamagawa_eq_with K mLoc bLoc, finiteIdeleRPWith]
  change (TauCeti.MeasureTheory.restrictedProductHaar
    (fun v : HeightOneSpectrum (𝓞 K) ↦ (Submonoid.ofClass (v.adicCompletionIntegers K)).units)
    (isOpen_localIntegralUnits K) (isCompact_localIntegralUnits K)
    (fun v ↦ localFiniteMulTamagawa v)).map e.symm.toHomeomorph.toMeasurableEquiv _ = _
  rw [e.symm.toHomeomorph.toMeasurableEquiv.map_apply, hpre]
  exact TauCeti.MeasureTheory.restrictedProductHaar_box _ _ _ _
    (eventually_localFiniteMulTamagawa_integralUnits K mLoc bLoc) S E hEout

private noncomputable def ideleRPWith [MeasurableSpace (IdeleGroup (𝓞 K) K)]
    (mInf : MeasurableSpace (InfiniteAdeleRing K)ˣ)
    (mFin : MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ) :
    Measure (IdeleGroup (𝓞 K) K) :=
  @Measure.map _ (IdeleGroup (𝓞 K) K) (@Prod.instMeasurableSpace _ _ mInf mFin) _
    (Homeomorph.prodUnits.symm :
      (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ → IdeleGroup (𝓞 K) K)
    (@Measure.prod _ _ mInf mFin (@infAdeleMulTamagawa K _ _ mInf)
      (@finiteIdeleRestrictedProductTamagawa K _ _ mFin))

/-- The full restricted product of the local multiplicative Tamagawa measures
$\bigotimes_v \mu_v$ on `NumberField.IdeleGroup (𝓞 K) K`. -/
noncomputable def ideleRestrictedProductTamagawa
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] :
    Measure (IdeleGroup (𝓞 K) K) :=
  ideleRPWith K (borel (InfiniteAdeleRing K)ˣ) (borel (FiniteAdeleRing (𝓞 K) K)ˣ)

private lemma ideleRestrictedProductTamagawa_eq_with
    [MeasurableSpace (IdeleGroup (𝓞 K) K)]
    (mInf : MeasurableSpace (InfiniteAdeleRing K)ˣ) (bInf : @BorelSpace _ _ mInf)
    (mFin : MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ) (bFin : @BorelSpace _ _ mFin) :
    ideleRestrictedProductTamagawa K = ideleRPWith K mInf mFin := by
  have hmi : borel (InfiniteAdeleRing K)ˣ = mInf := bInf.measurable_eq.symm
  have hmf : borel (FiniteAdeleRing (𝓞 K) K)ˣ = mFin := bFin.measurable_eq.symm
  cases hmi; cases hmf; rfl

/-- `ideleRestrictedProductTamagawa K` is a Haar measure on `IdeleGroup (𝓞 K) K`. -/
instance instIsHaarMeasureIdeleRestrictedProductTamagawa
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)] :
    (ideleRestrictedProductTamagawa K).IsHaarMeasure := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel (InfiniteAdeleRing K)ˣ
  have _hbinf : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  let _ : MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ := borel (FiniteAdeleRing (𝓞 K) K)ˣ
  have _hbfin : BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ := ⟨rfl⟩
  have _hsc_inf := secondCountable_infAdeleUnits (K := K)
  have _hb_prod : BorelSpace ((InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    Prod.borelSpace
  have _hh_fin := instIsHaarMeasureFiniteIdeleRestrictedProductTamagawa K
  have _hprod_haar : ((infAdeleMulTamagawa K).prod
    (finiteIdeleRestrictedProductTamagawa K)).IsHaarMeasure := inferInstance
  let e : (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ ≃* IdeleGroup (𝓞 K) K :=
    MulEquiv.prodUnits.symm
  exact e.isHaarMeasure_map
    ((infAdeleMulTamagawa K).prod (finiteIdeleRestrictedProductTamagawa K))
    (Homeomorph.prodUnits.symm.continuous : Continuous (e : _ → IdeleGroup (𝓞 K) K))
    (Homeomorph.prodUnits.continuous : Continuous (e.symm : IdeleGroup (𝓞 K) K → _))

/-- Evaluation of `ideleRestrictedProductTamagawa K` on a product set `A ×ˢ B` split into its
infinite and finite components. -/
theorem ideleRestrictedProductTamagawa_prod
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)]
    [mInf : MeasurableSpace (InfiniteAdeleRing K)ˣ] [bInf : BorelSpace (InfiniteAdeleRing K)ˣ]
    [mFin : MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ]
    [bFin : BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ]
    (A : Set (InfiniteAdeleRing K)ˣ) (B : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ideleRestrictedProductTamagawa K
      {x : IdeleGroup (𝓞 K) K |
        _root_.Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) x ∈ A ∧
          IdeleGroup.toFiniteIdele (𝓞 K) K x ∈ B} =
      infAdeleMulTamagawa K A * finiteIdeleRestrictedProductTamagawa K B := by
  have _hsc_inf := secondCountable_infAdeleUnits (K := K)
  have _hb_prod : BorelSpace ((InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    Prod.borelSpace
  have _hh_fin := instIsHaarMeasureFiniteIdeleRestrictedProductTamagawa K
  have _hsf_fin : SigmaFinite (finiteIdeleRestrictedProductTamagawa K) := inferInstance
  let eh : (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ ≃ₜ IdeleGroup (𝓞 K) K :=
    Homeomorph.prodUnits.symm
  let e := eh.toMeasurableEquiv
  have hpre :
      e ⁻¹' {x : IdeleGroup (𝓞 K) K |
        _root_.Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) x ∈ A ∧
          IdeleGroup.toFiniteIdele (𝓞 K) K x ∈ B} = A ×ˢ B := by
    ext ⟨u, v⟩; simp only [mem_preimage, mem_ofPred_eq, mem_prod]
    have h1 : _root_.Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
        (eh (u, v)) = u :=
      _root_.Units.ext (rfl : ((eh (u, v) : AdeleRing (𝓞 K) K).1) = (u : InfiniteAdeleRing K))
    have h2 : IdeleGroup.toFiniteIdele (𝓞 K) K (eh (u, v)) = v :=
      _root_.Units.ext (IdeleGroup.coe_toFiniteIdele (𝓞 K) K (eh (u, v)))
    change (_root_.Units.map (MonoidHom.fst _ _) (eh (u, v)) ∈ A ∧
      IdeleGroup.toFiniteIdele (𝓞 K) K (eh (u, v)) ∈ B) ↔ u ∈ A ∧ v ∈ B
    rw [h1, h2]
  rw [ideleRestrictedProductTamagawa_eq_with K mInf bInf mFin bFin, ideleRPWith]
  change ((infAdeleMulTamagawa K).prod (finiteIdeleRestrictedProductTamagawa K)).map e _ = _
  rw [e.map_apply, hpre, Measure.prod_prod]

/-- **Exact restricted-product box factorization** for `ideleRestrictedProductTamagawa K`: on any
box cut out by sets `A_inf w` at the infinite places and `E_fin v` at the finite places with
`E_fin v = 𝒪_vˣ` outside a finite set `S`, the measure factors into the product of local Tamagawa
volumes. -/
theorem ideleRestrictedProductTamagawa_box
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)]
    [∀ w : InfinitePlace K, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace K, BorelSpace w.Completion]
    [∀ w : InfinitePlace K, MeasurableSpace w.Completionˣ]
    [∀ w : InfinitePlace K, BorelSpace w.Completionˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (A_inf : ∀ w : InfinitePlace K, Set w.Completionˣ)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (E_fin : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)ˣ)
    (hEout : ∀ v ∉ S, E_fin v = ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
      Set (v.adicCompletion K)ˣ)) :
    ideleRestrictedProductTamagawa K
      {x : IdeleGroup (𝓞 K) K | (∀ w, w.ideleInfiniteCoord x ∈ A_inf w) ∧
        (∀ v, v.ideleFiniteCoord x ∈ E_fin v)} =
      (∏ w : InfinitePlace K, localInfMulTamagawa w (A_inf w)) *
        (∏ v ∈ S, localFiniteMulTamagawa v (E_fin v)) *
        ∏ᶠ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}, localFiniteMulTamagawa v.val
          ((Submonoid.ofClass (v.val.adicCompletionIntegers K)).units :
            Set (v.val.adicCompletion K)ˣ) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel (InfiniteAdeleRing K)ˣ
  have _hbinf : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  let _ : MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ := borel (FiniteAdeleRing (𝓞 K) K)ˣ
  have _hbfin : BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ := ⟨rfl⟩
  have _hsc_w := secondCountable_completionUnits (K := K)
  have _hb_pi : BorelSpace (∀ w : InfinitePlace K, w.Completionˣ) := inferInstance
  let ePi : (InfiniteAdeleRing K)ˣ ≃ₜ* ∀ w : InfinitePlace K, w.Completionˣ :=
    ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace K ↦ w.Completion)
  let A : Set (InfiniteAdeleRing K)ˣ := ePi ⁻¹' Set.univ.pi A_inf
  let B : Set (FiniteAdeleRing (𝓞 K) K)ˣ :=
    {x | ∀ v, _root_.Units.map (RestrictedProduct.evalMonoidHom _ v) x ∈ E_fin v}
  have hset :
      {x : IdeleGroup (𝓞 K) K | (∀ w, w.ideleInfiniteCoord x ∈ A_inf w) ∧
        (∀ v, v.ideleFiniteCoord x ∈ E_fin v)} =
      {x : IdeleGroup (𝓞 K) K |
        _root_.Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) x ∈ A ∧
          IdeleGroup.toFiniteIdele (𝓞 K) K x ∈ B} := by
    ext x; simp only [mem_ofPred_eq, A, B, mem_preimage, mem_univ_pi]
    refine and_congr (forall_congr' fun w ↦ ?_) (forall_congr' fun v ↦ ?_)
    · rw [show ePi (_root_.Units.map (MonoidHom.fst _ _) x) w = w.ideleInfiniteCoord x from
        _root_.Units.ext (InfinitePlace.coe_ideleInfiniteCoord w x).symm]
    · rw [show _root_.Units.map (RestrictedProduct.evalMonoidHom _ v)
          (IdeleGroup.toFiniteIdele (𝓞 K) K x) = v.ideleFiniteCoord x from _root_.Units.ext (by
        change ((IdeleGroup.toFiniteIdele (𝓞 K) K x : FiniteAdeleRing (𝓞 K) K) v) = _
        rw [IdeleGroup.coe_toFiniteIdele, HeightOneSpectrum.coe_ideleFiniteCoord])]
  rw [hset, ideleRestrictedProductTamagawa_prod K A B,
    infAdeleMulTamagawa_eq_map_pi_localInfMulTamagawa,
    finiteIdeleRestrictedProductTamagawa_box K S E_fin hEout]
  have hA : (Measure.pi (fun w : InfinitePlace K ↦ localInfMulTamagawa w)).map
      ePi.symm.toHomeomorph.toMeasurableEquiv A =
      ∏ w : InfinitePlace K, localInfMulTamagawa w (A_inf w) := by
    rw [ePi.symm.toHomeomorph.toMeasurableEquiv.map_apply,
      show ePi.symm.toHomeomorph.toMeasurableEquiv ⁻¹' A = Set.univ.pi A_inf from
        Set.ext fun y ↦ by
          change ePi (ePi.symm y) ∈ Set.univ.pi A_inf ↔ y ∈ Set.univ.pi A_inf
          rw [ePi.apply_symm_apply],
      Measure.pi_pi]
  change ((Measure.pi (fun w : InfinitePlace K ↦ localInfMulTamagawa w)).map
      ePi.symm.toHomeomorph.toMeasurableEquiv A) * _ = _
  rw [hA, mul_assoc]

/-- Uniqueness of the restricted product Tamagawa measure: any Haar measure on
`IdeleGroup (𝓞 K) K` satisfying the box factorization formula equals
`ideleRestrictedProductTamagawa K`. -/
theorem eq_ideleRestrictedProductTamagawa_of_box
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)]
    [∀ w : InfinitePlace K, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace K, BorelSpace w.Completion]
    [∀ w : InfinitePlace K, MeasurableSpace w.Completionˣ]
    [∀ w : InfinitePlace K, BorelSpace w.Completionˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (ν : Measure (IdeleGroup (𝓞 K) K)) [ν.IsHaarMeasure]
    (hν : ∀ (A_inf : ∀ w : InfinitePlace K, Set w.Completionˣ)
      (S : Finset (HeightOneSpectrum (𝓞 K)))
      (E_fin : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)ˣ),
      (∀ v ∉ S, E_fin v = ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
        Set (v.adicCompletion K)ˣ)) →
      ν {x : IdeleGroup (𝓞 K) K | (∀ w, w.ideleInfiniteCoord x ∈ A_inf w) ∧
          (∀ v, v.ideleFiniteCoord x ∈ E_fin v)} =
        (∏ w : InfinitePlace K, localInfMulTamagawa w (A_inf w)) *
          (∏ v ∈ S, localFiniteMulTamagawa v (E_fin v)) *
          ∏ᶠ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}, localFiniteMulTamagawa v.val
            ((Submonoid.ofClass (v.val.adicCompletionIntegers K)).units :
              Set (v.val.adicCompletion K)ˣ)) :
    ν = ideleRestrictedProductTamagawa K := by
  classical
  have _hlc_w := locallyCompact_completionUnits (K := K)
  let Kw : ∀ w : InfinitePlace K, PositiveCompacts w.Completionˣ := fun _ ↦ Classical.arbitrary _
  let Kfin := TauCeti.MeasureTheory.integralPositiveCompacts
    (fun v : HeightOneSpectrum (𝓞 K) ↦ (Submonoid.ofClass (v.adicCompletionIntegers K)).units)
    (isOpen_localIntegralUnits K) (isCompact_localIntegralUnits K)
  let Kinf : PositiveCompacts (∀ w : InfinitePlace K, w.Completionˣ) :=
    ⟨⟨Set.univ.pi fun w ↦ (Kw w : Set w.Completionˣ),
      isCompact_univ_pi fun w ↦ (Kw w).isCompact⟩, by
      rw [interior_pi_set Set.finite_univ]
      choose u hu using fun w ↦ (Kw w).interior_nonempty; exact ⟨u, fun w _ ↦ hu w⟩⟩
  let eLoc := IdeleGroup.localUnitsEquiv (𝓞 K) K
  let K₀ : PositiveCompacts (IdeleGroup (𝓞 K) K) :=
    (Kinf ×ˢ Kfin).map eLoc.symm eLoc.symm.continuous eLoc.symm.isOpenMap
  have hK₀_set : (K₀ : Set (IdeleGroup (𝓞 K) K)) =
      {x : IdeleGroup (𝓞 K) K | (∀ w, w.ideleInfiniteCoord x ∈ (Kw w : Set w.Completionˣ)) ∧
        (∀ v : HeightOneSpectrum (𝓞 K), v.ideleFiniteCoord x ∈
          ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
            Set (v.adicCompletion K)ˣ))} := by
    ext x; change x ∈ eLoc.symm '' ((Kinf : Set _) ×ˢ (Kfin : Set _)) ↔ _
    rw [Set.mem_image]; constructor
    · rintro ⟨p, hp, rfl⟩; have hp' := eLoc.apply_symm_apply p
      exact ⟨fun w ↦ by rw [← IdeleGroup.localUnitsEquiv_apply_fst, hp']; exact hp.1 w trivial,
        fun v ↦ by rw [← IdeleGroup.localUnitsEquiv_apply_snd, hp']; exact hp.2 v⟩
    · rintro ⟨h1, h2⟩
      exact ⟨eLoc x, ⟨fun w _ ↦ by rw [IdeleGroup.localUnitsEquiv_apply_fst]; exact h1 w,
        fun v ↦ by rw [IdeleGroup.localUnitsEquiv_apply_snd]; exact h2 v⟩, eLoc.symm_apply_apply x⟩
  rw [Measure.haarMeasure_unique ν K₀,
    Measure.haarMeasure_unique (ideleRestrictedProductTamagawa K) K₀, hK₀_set,
    hν (fun w ↦ (Kw w : Set w.Completionˣ)) ∅ _ (fun _ _ ↦ rfl),
    ideleRestrictedProductTamagawa_box K (fun w ↦ (Kw w : Set w.Completionˣ)) ∅ _ (fun _ _ ↦ rfl)]

end RestrictedProductTamagawa

/-! ### The Tamagawa volume constant -/

section TamagawaVolumeConstant

variable (K : Type*) [Field K] [NumberField K]

/-- The `ENNReal.ofReal` form of `NumberField.dedekindZeta_residue K` factored into its
archimedean, class-number, regulator, discriminant, and torsion contributions. -/
theorem ofReal_dedekindZeta_residue :
    ENNReal.ofReal (NumberField.dedekindZeta_residue K) =
      (NumberField.classNumber K : ℝ≥0∞) *
        ((2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
          ENNReal.ofReal (NumberField.Units.regulator K) /
          (NumberField.Units.torsionOrder K : ℝ≥0∞)) *
          ENNReal.ofReal ((Real.sqrt |(NumberField.discr K : ℝ)|)⁻¹)) := by
  have hpi := Real.two_pi_pos.le; have hR := (NumberField.Units.regulator_pos K).le
  have hd : (0 : ℝ) < Real.sqrt |(NumberField.discr K : ℝ)| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero K))
  have hw : (0 : ℝ) < NumberField.Units.torsionOrder K :=
    Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K)
  have htwopow : (2 : ℝ≥0∞) ^ nrRealPlaces K = ENNReal.ofReal (2 ^ nrRealPlaces K) := by
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [htwopow, ← ENNReal.ofReal_pow hpi _, ← ENNReal.ofReal_natCast (NumberField.classNumber K),
    ← ENNReal.ofReal_natCast (NumberField.Units.torsionOrder K),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos hw, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [NumberField.dedekindZeta_residue_def]; field_simp [hd.ne', hw.ne']

variable {K}

/-- For the Gaussian rationals $\mathbb{Q}(i)$, the Dedekind zeta residue / Tamagawa volume
constant equals $\pi / 4$. -/
theorem dedekindZeta_residue_gaussianRationals
    {θ : 𝓞 K} (hmin : minpoly ℤ θ = Polynomial.X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NumberField.dedekindZeta_residue K = Real.pi / 4 := by
  rw [NumberField.dedekindZeta_residue_def,
    TauCeti.NumberField.GaussianRationals.nrRealPlaces_eq_zero hmin,
    TauCeti.NumberField.GaussianRationals.nrComplexPlaces_eq_one hmin hgen,
    TauCeti.NumberField.GaussianRationals.classNumber_eq_one hmin hgen,
    NumberField.Units.regulator_eq_one_of_rank_eq_zero K
      (TauCeti.NumberField.GaussianRationals.units_rank_eq_zero hmin hgen),
    TauCeti.NumberField.GaussianRationals.discr_eq_neg_four hmin hgen,
    TauCeti.NumberField.GaussianRationals.torsionOrder_eq_four hmin hgen,
    show Real.sqrt |((-4 : ℤ) : ℝ)| = 2 from by
      rw [show |((-4 : ℤ) : ℝ)| = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  ring

end TamagawaVolumeConstant

/-! ### Explicit fundamental domain for $K^\times$ acting on $\mathbb{I}_K$ -/

section IdeleFundamentalDomain

variable (K : Type*) [Field K] [NumberField K]

/-- Chosen norm-one idele representative of each ideal class `c : ClassGroup (𝓞 K)`. -/
noncomputable def classGroupIdeleRep (c : ClassGroup (𝓞 K)) : IdeleGroup (𝓞 K) K :=
  (ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq c).choose

/-- Each chosen class-group representative has idele norm `1`. -/
@[simp]
theorem ideleNorm_classGroupIdeleRep (c : ClassGroup (𝓞 K)) :
    ideleNorm (classGroupIdeleRep K c) = 1 :=
  (ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq c).choose_spec.1

/-- Each chosen class-group representative maps to its prescribed ideal class. -/
theorem toClassGroup_classGroupIdeleRep (c : ClassGroup (𝓞 K)) :
    FiniteAdeleRing.toClassGroup (𝓞 K) K
      (IdeleGroup.toFiniteIdele (𝓞 K) K (classGroupIdeleRep K c)) = c :=
  (ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq c).choose_spec.2

/-- The basic idele cell: ideles whose infinite component lies in `unitFundamentalDomainInf K`
and whose finite component is an everywhere-integral unit in $\widehat{\mathcal{O}}_K^\times$. -/
noncomputable def ideleBasicCell : Set (IdeleGroup (𝓞 K) K) :=
  {z : IdeleGroup (𝓞 K) K |
    _root_.Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) z ∈
      unitFundamentalDomainInf K ∧
    IdeleGroup.toFiniteIdele (𝓞 K) K z ∈ FiniteAdeleRing.integralUnits (𝓞 K) K}

/-- `ideleBasicCell K` is measurable in `IdeleGroup (𝓞 K) K`. -/
theorem measurableSet_ideleBasicCell
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)] :
    MeasurableSet (ideleBasicCell K) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel (InfiniteAdeleRing K)ˣ
  have _hbinf : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  let _ : MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ := borel (FiniteAdeleRing (𝓞 K) K)ˣ
  have _hbfin : BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ := ⟨rfl⟩
  have hfst : Continuous (fun z : IdeleGroup (𝓞 K) K ↦
      _root_.Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) z) :=
    (Homeomorph.prodUnits.continuous.fst : Continuous (fun z ↦ (Homeomorph.prodUnits z).1))
  have hsnd : Continuous (IdeleGroup.toFiniteIdele (𝓞 K) K) :=
    (Homeomorph.prodUnits.continuous.snd : Continuous (fun z ↦ (Homeomorph.prodUnits z).2)).congr
      fun z ↦ _root_.Units.ext (IdeleGroup.coe_toFiniteIdele (𝓞 K) K z).symm
  have hint_open : IsOpen (FiniteAdeleRing.integralUnits (𝓞 K) K :
      Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    rw [show (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ) =
        FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K ⁻¹'
          {x | ∀ v, x v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units} from
      Set.ext fun x ↦ by
        simp only [SetLike.mem_coe, FiniteAdeleRing.mem_integralUnits_iff, mem_preimage,
          mem_ofPred_eq]
        exact forall_congr' fun v ↦ by
          rw [← FiniteAdeleRing.coe_unitsContinuousMulEquiv_apply x v]
          exact (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
            (v := v)).symm]
    exact (RestrictedProduct.isOpen_forall_mem (isOpen_localIntegralUnits K)).preimage
      (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K).continuous
  exact ((measurableSet_unitFundamentalDomainInf K).preimage hfst.measurable).inter
    (hint_open.measurableSet.preimage hsnd.measurable)

/-- Explicit measurable fundamental domain for `IdeleGroup.principalSubgroup (𝓞 K) K` acting on
`IdeleGroup (𝓞 K) K`, formed as the disjoint union of the translates of `ideleBasicCell K` by the
norm-one ideal-class representatives `classGroupIdeleRep K c`. -/
noncomputable def ideleFundamentalDomain : Set (IdeleGroup (𝓞 K) K) :=
  ⋃ c : ClassGroup (𝓞 K), (classGroupIdeleRep K c * ·) '' ideleBasicCell K

private lemma left_mul_image_eq_preimage (a : IdeleGroup (𝓞 K) K) (s : Set (IdeleGroup (𝓞 K) K)) :
    (a * ·) '' s = (a⁻¹ * ·) ⁻¹' s := by
  ext x; simp only [mem_image, mem_preimage]
  exact ⟨fun ⟨_, hy, h⟩ ↦ by rw [← h, inv_mul_cancel_left]; exact hy,
    fun hx ↦ ⟨a⁻¹ * x, hx, mul_inv_cancel_left _ _⟩⟩

/-- `ideleFundamentalDomain K` is measurable in `IdeleGroup (𝓞 K) K`. -/
theorem measurableSet_ideleFundamentalDomain
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)] :
    MeasurableSet (ideleFundamentalDomain K) :=
  MeasurableSet.iUnion fun c ↦ by
    rw [left_mul_image_eq_preimage]
    exact (measurableSet_ideleBasicCell K).preimage (continuous_const_mul _).measurable

/-- The class-group pieces `(classGroupIdeleRep K c * ·) '' ideleBasicCell K` are pairwise
disjoint. -/
theorem pairwise_disjoint_classGroupIdeleRep_ideleBasicCell :
    Pairwise (Disjoint on fun c : ClassGroup (𝓞 K) ↦
      (classGroupIdeleRep K c * ·) '' ideleBasicCell K) := by
  intro c₁ c₂ hne; refine Set.disjoint_left.mpr ?_; rintro x ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
  apply hne
  have hcl (z : IdeleGroup (𝓞 K) K) (hz : z ∈ ideleBasicCell K) :
      FiniteAdeleRing.toClassGroup (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K z) = 1 := by
    rw [← MonoidHom.mem_ker, FiniteAdeleRing.ker_toClassGroup]; exact Subgroup.mem_sup_left hz.2
  have h1 := congrArg (fun a ↦
    FiniteAdeleRing.toClassGroup (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K a)) hEq
  dsimp only at h1
  rw [map_mul, map_mul, map_mul, map_mul, toClassGroup_classGroupIdeleRep,
    toClassGroup_classGroupIdeleRep, hcl z₁ hz₁, hcl z₂ hz₂, mul_one, mul_one] at h1
  exact h1.symm

private lemma fst_unitEmbedding_units_eq (u : (𝓞 K)ˣ) :
    _root_.Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
        (IdeleGroup.unitEmbedding (𝓞 K) K (_root_.Units.map (algebraMap (𝓞 K) K) u)) =
      unitEmbeddingInf K u := by
  apply _root_.Units.ext; rw [coe_unitEmbeddingInf]; funext w
  change (IdeleGroup.unitEmbedding (𝓞 K) K (_root_.Units.map (algebraMap (𝓞 K) K) u) :
    AdeleRing (𝓞 K) K).1 w = _
  rw [IdeleGroup.val_unitEmbedding_apply, AdeleRing.algebraMap_fst_apply,
    InfiniteAdeleRing.algebraMap_apply]; rfl

/-- Every idele `x : IdeleGroup (𝓞 K) K` has a unique principal-idele translate in
`ideleFundamentalDomain K` under the right (opposite) action of `principalSubgroup (𝓞 K) K`. -/
theorem existsUnique_principalSubgroup_op_smul_mem_ideleFundamentalDomain
    (x : IdeleGroup (𝓞 K) K) :
    ∃! γ : (IdeleGroup.principalSubgroup (𝓞 K) K).op, γ • x ∈ ideleFundamentalDomain K := by
  set c := FiniteAdeleRing.toClassGroup (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K x)
  have hker : IdeleGroup.toFiniteIdele (𝓞 K) K (x * (classGroupIdeleRep K c)⁻¹) ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K ⊔ (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range := by
    rw [← FiniteAdeleRing.ker_toClassGroup, MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv,
      toClassGroup_classGroupIdeleRep, mul_inv_cancel]
  obtain ⟨f, hf, _, ⟨y, rfl⟩, hfy⟩ := Subgroup.mem_sup.mp hker
  set z := x * (classGroupIdeleRep K c)⁻¹ * (IdeleGroup.unitEmbedding (𝓞 K) K y)⁻¹
  have hzf : IdeleGroup.toFiniteIdele (𝓞 K) K z ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
    rw [map_mul, map_inv, IdeleGroup.toFiniteIdele_unitEmbedding, ← hfy, mul_inv_cancel_right]
    exact hf
  obtain ⟨u, hu, _⟩ := existsUnique_unit_smul_mem_unitFundamentalDomainInf K
    (_root_.Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) z)
  let α : Kˣ := y⁻¹ * _root_.Units.map (algebraMap (𝓞 K) K) u
  let γ0 : (IdeleGroup.principalSubgroup (𝓞 K) K).op :=
    (IdeleGroup.principalSubgroup (𝓞 K) K).equivOp ⟨IdeleGroup.unitEmbedding (𝓞 K) K α, ⟨α, rfl⟩⟩
  have hγ0_mem : γ0 • x ∈ ideleFundamentalDomain K := by
    change x * IdeleGroup.unitEmbedding (𝓞 K) K α ∈ ideleFundamentalDomain K
    refine Set.mem_iUnion.mpr ⟨c, z * IdeleGroup.unitEmbedding (𝓞 K) K
      (_root_.Units.map (algebraMap (𝓞 K) K) u), ⟨?_, ?_⟩, ?_⟩
    · rw [map_mul, fst_unitEmbedding_units_eq, mul_comm]; exact hu
    · rw [map_mul, IdeleGroup.toFiniteIdele_unitEmbedding]
      exact mul_mem hzf (FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u)
    · simp only [z, α, map_mul, map_inv]
      rw [← mul_assoc, ← mul_assoc, mul_left_comm (classGroupIdeleRep K c) x, mul_inv_cancel,
        mul_one, mul_assoc]
  refine ⟨γ0, hγ0_mem, fun γ hγ ↦ Subtype.ext (MulOpposite.unop_injective ?_)⟩
  obtain ⟨c₁, z₁, hz₁, hx₁⟩ := Set.mem_iUnion.mp hγ
  obtain ⟨c₂, z₂, hz₂, hx₂⟩ := Set.mem_iUnion.mp hγ0_mem
  have h1 : x * γ.val.unop = classGroupIdeleRep K c₁ * z₁ := hx₁.symm
  have h2 : x * γ0.val.unop = classGroupIdeleRep K c₂ * z₂ := hx₂.symm
  have hmul : (classGroupIdeleRep K c₁ * z₁) * (γ.val.unop⁻¹ * γ0.val.unop) =
      classGroupIdeleRep K c₂ * z₂ := by rw [← h1, mul_assoc, mul_inv_cancel_left, h2]
  obtain ⟨β, hβ⟩ := mul_mem γ0.property (inv_mem γ.property)
  have hβ' : IdeleGroup.unitEmbedding (𝓞 K) K β = γ.val.unop⁻¹ * γ0.val.unop := by
    simpa [mul_comm] using hβ
  rw [← hβ'] at hmul
  have hcl_cell (z : IdeleGroup (𝓞 K) K) (hz : z ∈ ideleBasicCell K) :
      FiniteAdeleRing.toClassGroup (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K z) = 1 := by
    rw [← MonoidHom.mem_ker, FiniteAdeleRing.ker_toClassGroup]; exact Subgroup.mem_sup_left hz.2
  have hc_eq : c₁ = c₂ := by
    have h := congrArg (fun a ↦
      FiniteAdeleRing.toClassGroup (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K a)) hmul
    have hcl_princ : FiniteAdeleRing.toClassGroup (𝓞 K) K
        (IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.unitEmbedding (𝓞 K) K β)) = 1 := by
      rw [IdeleGroup.toFiniteIdele_unitEmbedding, ← MonoidHom.mem_ker,
        FiniteAdeleRing.ker_toClassGroup]; exact Subgroup.mem_sup_right ⟨β, rfl⟩
    simpa only [map_mul, toClassGroup_classGroupIdeleRep, hcl_cell z₁ hz₁, hcl_cell z₂ hz₂,
      hcl_princ, mul_one] using h
  subst hc_eq; rw [mul_assoc] at hmul
  have hz_eq : z₁ * IdeleGroup.unitEmbedding (𝓞 K) K β = z₂ := mul_left_cancel hmul
  have hβ_fin : FiniteAdeleRing.unitEmbedding (𝓞 K) K β ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K := by
    have h := congrArg (IdeleGroup.toFiniteIdele (𝓞 K) K) hz_eq
    rw [map_mul, IdeleGroup.toFiniteIdele_unitEmbedding] at h
    have hmem : (IdeleGroup.toFiniteIdele (𝓞 K) K z₁)⁻¹ *
        IdeleGroup.toFiniteIdele (𝓞 K) K z₂ ∈ FiniteAdeleRing.integralUnits (𝓞 K) K :=
      mul_mem (inv_mem hz₁.2) hz₂.2
    rwa [← h, inv_mul_cancel_left] at hmem
  have hβ_unit : β ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K := by
    rw [← FiniteAdeleRing.forall_valued_unitEmbedding_eq_one_iff]
    exact fun v _ ↦ FiniteAdeleRing.mem_integralUnits_iff.mp hβ_fin v
  obtain ⟨v_unit, hv_unit⟩ := (Set.mem_unit_empty_iff (R := 𝓞 K) K).mp hβ_unit
  have hβ_eq_v : β = _root_.Units.map (algebraMap (𝓞 K) K) v_unit := _root_.Units.ext hv_unit.symm
  have hz_inf : v_unit •
      _root_.Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) z₁ =
      _root_.Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) z₂ := by
    have h := congrArg
      (_root_.Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))) hz_eq
    rw [map_mul, hβ_eq_v, fst_unitEmbedding_units_eq, mul_comm] at h; exact h
  have hv_eq_one : v_unit = 1 := (existsUnique_unit_smul_mem_unitFundamentalDomainInf K _).unique
    (hz_inf.symm ▸ hz₂.1) (by rw [one_smul]; exact hz₁.1)
  have hβ_one : β = 1 := by rw [hβ_eq_v, hv_eq_one, map_one]
  rw [hβ_one, map_one] at hβ'; exact inv_mul_eq_one.mp hβ'.symm

/-- `ideleFundamentalDomain K` is a fundamental domain for
`(IdeleGroup.principalSubgroup (𝓞 K) K).op` acting on `IdeleGroup (𝓞 K) K` with respect to any
measure on `IdeleGroup (𝓞 K) K`. -/
theorem isFundamentalDomain_ideleFundamentalDomain
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)]
    (ν : Measure (IdeleGroup (𝓞 K) K)) :
    IsFundamentalDomain (IdeleGroup.principalSubgroup (𝓞 K) K).op
      (ideleFundamentalDomain K) ν :=
  IsFundamentalDomain.mk' (measurableSet_ideleFundamentalDomain K).nullMeasurableSet
    (existsUnique_principalSubgroup_op_smul_mem_ideleFundamentalDomain K)

variable {K}

/-- **Exact norm-shell volume of `ideleFundamentalDomain K` under
`ideleRestrictedProductTamagawa K`**:
$$\left(\bigotimes_v \mu_v\right)\!\bigl(\mathcal{F}_K \cap \{x : a < \lVert x \rVert \le b\}\bigr)
  = V_K \cdot (\log b - \log a).$$ -/
theorem ideleRestrictedProductTamagawa_ideleFundamentalDomain_shell
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ideleRestrictedProductTamagawa K
      (ideleFundamentalDomain K ∩ {x : IdeleGroup (𝓞 K) K |
        ((ideleNorm x : ℝ≥0) : ℝ) ∈ Set.Ioc a b}) =
      ENNReal.ofReal (NumberField.dedekindZeta_residue K) *
        ENNReal.ofReal (Real.log b - Real.log a) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel (InfiniteAdeleRing K)ˣ
  have _hbinf : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  let _ : MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ := borel (FiniteAdeleRing (𝓞 K) K)ˣ
  have _hbfin : BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ := ⟨rfl⟩
  let S_shell : Set (IdeleGroup (𝓞 K) K) :=
    {x : IdeleGroup (𝓞 K) K | ((ideleNorm x : ℝ≥0) : ℝ) ∈ Set.Ioc a b}
  have hS_meas : MeasurableSet S_shell := measurableSet_Ioc.preimage
    (NNReal.continuous_coe.comp (_root_.Units.continuous_val.comp continuous_ideleNorm)).measurable
  have hpiece_eq (c : ClassGroup (𝓞 K)) :
      ((classGroupIdeleRep K c * ·) '' ideleBasicCell K) ∩ S_shell =
        (classGroupIdeleRep K c * ·) '' (ideleBasicCell K ∩ S_shell) := by
    ext x; constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩; refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      change ((ideleNorm z : ℝ≥0) : ℝ) ∈ Set.Ioc a b
      rw [← show ideleNorm (classGroupIdeleRep K c * z) = ideleNorm z by
        rw [map_mul, ideleNorm_classGroupIdeleRep, one_mul]]; exact hx
    · rintro ⟨z, ⟨hz, hzs⟩, rfl⟩; refine ⟨⟨z, hz, rfl⟩, ?_⟩
      change ((ideleNorm (classGroupIdeleRep K c * z) : ℝ≥0) : ℝ) ∈ Set.Ioc a b
      rw [map_mul, ideleNorm_classGroupIdeleRep, one_mul]; exact hzs
  have hdecomp : ideleFundamentalDomain K ∩ S_shell =
      ⋃ c : ClassGroup (𝓞 K), (classGroupIdeleRep K c * ·) '' (ideleBasicCell K ∩ S_shell) := by
    rw [ideleFundamentalDomain, Set.iUnion_inter]; exact Set.iUnion_congr hpiece_eq
  have hdisj : Pairwise (Disjoint on fun c : ClassGroup (𝓞 K) ↦
      (classGroupIdeleRep K c * ·) '' (ideleBasicCell K ∩ S_shell)) := fun c₁ c₂ hne ↦ by
    dsimp only [Function.onFun]; rw [← hpiece_eq c₁, ← hpiece_eq c₂]
    exact (pairwise_disjoint_classGroupIdeleRep_ideleBasicCell K hne).mono
      Set.inter_subset_left Set.inter_subset_left
  have hmeas_piece (c : ClassGroup (𝓞 K)) :
      MeasurableSet ((classGroupIdeleRep K c * ·) '' (ideleBasicCell K ∩ S_shell)) := by
    rw [← hpiece_eq c, left_mul_image_eq_preimage]
    exact ((measurableSet_ideleBasicCell K).preimage (continuous_const_mul _).measurable).inter
      hS_meas
  have hcell_shell : ideleBasicCell K ∩ S_shell =
      {z : IdeleGroup (𝓞 K) K |
        _root_.Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) z ∈
          (unitFundamentalDomainInf K ∩
            {x : (InfiniteAdeleRing K)ˣ | ‖(x : InfiniteAdeleRing K)‖ ∈ Set.Ioc a b}) ∧
        IdeleGroup.toFiniteIdele (𝓞 K) K z ∈
          (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ)} := by
    ext z; simp only [Set.mem_inter_iff, ideleBasicCell, S_shell, mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨hz1, hz2⟩, hzn⟩; have hnorm := mixedEmbedding_norm_eq_ideleNorm hz2
      rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
        InfiniteAdeleRing.mixedEmbedding_norm_ringEquiv_mixedSpace] at hnorm
      exact ⟨⟨hz1, by rwa [show ((_root_.Units.map (MonoidHom.fst _ _) z : (InfiniteAdeleRing K)ˣ)
        : InfiniteAdeleRing K) = (z : AdeleRing (𝓞 K) K).1 from rfl, hnorm]⟩, hz2⟩
    · rintro ⟨⟨hz1, hzn⟩, hz2⟩; have hnorm := mixedEmbedding_norm_eq_ideleNorm hz2
      rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
        InfiniteAdeleRing.mixedEmbedding_norm_ringEquiv_mixedSpace] at hnorm
      exact ⟨⟨hz1, hz2⟩, by rwa [← hnorm]⟩
  have htrans (c : ClassGroup (𝓞 K)) : ideleRestrictedProductTamagawa K
      ((classGroupIdeleRep K c * ·) '' (ideleBasicCell K ∩ S_shell)) =
      ideleRestrictedProductTamagawa K (ideleBasicCell K ∩ S_shell) := by
    rw [left_mul_image_eq_preimage]
    exact measure_preimage_mul (ideleRestrictedProductTamagawa K) _ _
  rw [hdecomp, measure_iUnion hdisj hmeas_piece]
  simp_rw [htrans, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (NumberField.classNumber K : ℝ≥0∞) *
      ideleRestrictedProductTamagawa K (ideleBasicCell K ∩ S_shell) = _
  rw [hcell_shell, ideleRestrictedProductTamagawa_prod K,
    infAdeleMulTamagawa_unitFundamentalDomainInf_shell ha hab,
    finiteIdeleRestrictedProductTamagawa_integralUnits K, ofReal_dedekindZeta_residue K]; ring

/-- Exact volume of the unit logarithmic shell `1 < ‖x‖ ≤ exp 1` in `ideleFundamentalDomain K`
under `ideleRestrictedProductTamagawa K`: it equals
`ENNReal.ofReal (NumberField.dedekindZeta_residue K)`. -/
theorem ideleRestrictedProductTamagawa_ideleFundamentalDomain_unitShell
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)] :
    ideleRestrictedProductTamagawa K
      (ideleFundamentalDomain K ∩ {x : IdeleGroup (𝓞 K) K |
        ((ideleNorm x : ℝ≥0) : ℝ) ∈ Set.Ioc 1 (Real.exp 1)}) =
      ENNReal.ofReal (NumberField.dedekindZeta_residue K) := by
  rw [ideleRestrictedProductTamagawa_ideleFundamentalDomain_shell zero_lt_one
    (Real.one_le_exp zero_le_one), Real.log_exp, Real.log_one, sub_zero, ENNReal.ofReal_one,
    mul_one]

end IdeleFundamentalDomain

end TauCeti.GlobalNumberFields
