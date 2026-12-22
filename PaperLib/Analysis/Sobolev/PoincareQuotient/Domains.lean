module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
public import PaperLib.Analysis.Sobolev.PoincareQuotient.Hilbert

public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Sobolev.Dilation
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.AddHaar
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Compactness, Poincaré–Wirtinger Bounds, and Neumann Solvability on Concrete Domains

This module lifts Rellich–Kondrachov compactness, Poincaré–Wirtinger estimates, and Neumann
Lax–Milgram solvability from `PaperLib.Analysis.Sobolev.PoincareQuotient.Basic` and
`PaperLib.Analysis.Sobolev.PoincareQuotient.Hilbert` to general additive Haar measures and
concrete domain classes in finite-dimensional real inner product spaces:

1. **Additive Haar & affine-isometry invariance**: `haarChangeL` transports `W^{1,p}(Ω, μ)`
   across any two additive Haar measures `μ, ν` on `E`, showing that compactness of `W1p.valueL`
   is invariant under rescaling `μ` and under affine isometries `g : E ≃ᵃⁱ[ℝ] E'`.
2. **Concrete domain classes (`1 ≤ p ≤ ∞`)**: `W1p.valueL` is a compact operator on every bounded
   Lipschitz domain (`isCompactOperator_valueL_of_isLipschitzDomain`), every bounded open
   convex domain (`isCompactOperator_valueL_of_convex`), and every open ball
   (`isCompactOperator_valueL_of_eq_ball`), yielding general-`p` zero-mean Poincaré bounds and
   quantitative convex/ball Poincaré–Wirtinger inequalities (`1 ≤ p < ∞`).
3. **Neumann Lax–Milgram solvability on concrete domains (`p = 2`)**: coercivity of
   `zeroMeanDirichletForm` and `quotientDirichletForm`, Fredholm solvability
   `T (W1p.const 1) = 0`, and unique prescribed-mean weak solutions on connected bounded Lipschitz
   domains, bounded convex open domains, and balls.
4. **Non-vacuity and sharpness witnesses**: an explicit nontrivial zero-mean Neumann solution on the
   2D unit disc (`unitDisc2D`), failure on a disconnected two-interval domain
   (`twoIntervalsOpens`), failure without zero-mean/quotient normalization, and failure on the
   unbounded whole line `(⊤ : Opens ℝ)` even for zero-integral smooth functions.

## Main declarations

- `Sobolev.PoincareQuotient.haarChangeL`,
  `Sobolev.PoincareQuotient.isCompactOperator_valueL_of_volume`,
  `Sobolev.PoincareQuotient.isCompactOperator_valueL_iff_volume`,
  `Sobolev.PoincareQuotient.isCompactOperator_valueL_of_affineIsometryEquiv`: Haar measure and
  affine-isometry invariance of `W^{1,p}(Ω, μ)` and compactness of `W1p.valueL`.
- `Sobolev.PoincareQuotient.isCompactOperator_valueL_of_isLipschitzDomain`,
  `Sobolev.PoincareQuotient.isCompactOperator_valueL_of_convex`,
  `Sobolev.PoincareQuotient.isCompactOperator_valueL_of_eq_ball`: Rellich compactness on arbitrary
  bounded Lipschitz, convex, and ball domains (`1 ≤ p ≤ ∞`).
- `Sobolev.PoincareQuotient.norm_value_sub_const_mean_le_of_convex`,
  `Sobolev.PoincareQuotient.norm_value_sub_const_mean_le_of_eq_ball`,
  `Sobolev.PoincareQuotient.integral_value_sub_mean_sq_le_of_eq_ball`,
  `Sobolev.PoincareQuotient.exists_pos_mul_norm_le_norm_gradient_zeroMean_of_isLipschitzDomain`,
  `Sobolev.PoincareQuotient.exists_norm_value_sub_const_le_of_isLipschitzDomain`,
  `Sobolev.PoincareQuotient.exists_pos_mul_norm_le_norm_gradient_zeroMean_of_convex`,
  `Sobolev.PoincareQuotient.exists_norm_value_sub_const_le_of_convex`: quantitative and
  compactness-based Poincaré–Wirtinger inequalities on convex, ball, and Lipschitz domains.
- `Sobolev.PoincareQuotient.isCoercive_zeroMeanDirichletForm_of_isLipschitzDomain`,
  `Sobolev.PoincareQuotient.isCoercive_quotientDirichletForm_of_isLipschitzDomain`,
  `Sobolev.PoincareQuotient.isCoercive_zeroMeanDirichletForm_of_convex`,
  `Sobolev.PoincareQuotient.isCoercive_quotientDirichletForm_of_convex`,
  `Sobolev.PoincareQuotient.isCoercive_zeroMeanDirichletForm_of_eq_ball`,
  `Sobolev.PoincareQuotient.exists_neumann_weakSolution_iff_of_isLipschitzDomain`,
  `Sobolev.PoincareQuotient.existsUnique_neumann_weakSolution_of_mean_eq_of_isLipschitzDomain`,
  `Sobolev.PoincareQuotient.exists_neumann_weakSolution_iff_of_convex`,
  `Sobolev.PoincareQuotient.existsUnique_neumann_weakSolution_of_mean_eq_of_convex`: coercivity
  and Neumann Lax–Milgram solvability on concrete domains.
- `Sobolev.PoincareQuotient.unitDisc2D`,
  `Sobolev.PoincareQuotient.existsUnique_neumann_weakSolution_coordZero_unitDisc2D`,
  `Sobolev.PoincareQuotient.twoIntervalsOpens`,
  `Sobolev.PoincareQuotient.not_isCoercive_zeroMeanDirichletForm_twoIntervals`,
  `Sobolev.PoincareQuotient.not_exists_pos_mul_norm_le_gradient_unitDisc2D`,
  `Sobolev.PoincareQuotient.not_exists_norm_value_le_mul_norm_gradient_zeroIntegral_univ`:
  non-vacuity and sharpness counterexamples.

## References

* Natasha S. Sharma, Giordano Tierra, *Unconditionally Energy Stable Second Order Numerical
  Scheme for a Microemulsion model*, arXiv:2503.23516 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace Sobolev.PoincareQuotient

section HaarTransport

section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]

private theorem hasWeakFDerivOn_smul_measure [InnerProductSpace ℝ E]
    {Omega : Opens E} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} {u : E → F} {U : E → E →L[ℝ] F}
    {c : ℝ≥0} (h : HasWeakFDerivOn μ Omega u U)
    (hu : LocallyIntegrableOn u Omega ((c : ℝ≥0∞) • μ))
    (hU : ∀ v : E, LocallyIntegrableOn (fun x ↦ U x v) Omega ((c : ℝ≥0∞) • μ)) :
    HasWeakFDerivOn ((c : ℝ≥0∞) • μ) Omega u U := by
  refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
  have hv := hasWeakFDerivOn_iff.1 h v
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨hv.completeSpace, hu, hU v, fun φ ↦ ?_⟩
  simp_rw [integral_smul_measure, ENNReal.coe_toReal]
  rw [hv.integral_lineDeriv_smul_eq_neg_integral_smul φ, smul_neg]

private lemma locallyIntegrableOn_of_memLp_restrict {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : Type*} [NormedAddCommGroup F]
    {μ : Measure E} [IsLocallyFiniteMeasure (μ.restrict (Omega : Set E))]
    {f : E → F} (hf : MemLp f p (μ.restrict (Omega : Set E))) :
    LocallyIntegrableOn f (Omega : Set E) μ := by
  intro x _
  obtain ⟨U, hU, hfu⟩ := (hf.locallyIntegrable Fact.out) x
  refine ⟨(Omega : Set E) ∩ U, inter_mem_nhdsWithin _ hU, ?_⟩
  have h' : IntegrableOn f ((Omega : Set E) ∩ U) (μ.restrict (Omega : Set E)) :=
    hfu.mono_set inter_subset_right
  rwa [IntegrableOn, Measure.restrict_restrict_of_subset inter_subset_left] at h'

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]

private lemma haar_restrict_le_smul (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (Omega : Opens E) :
    μ.restrict (Omega : Set E) ≤
      (Measure.addHaarScalarFactor μ ν : ℝ≥0∞) • (ν.restrict (Omega : Set E)) := by
  have h : μ = (Measure.addHaarScalarFactor μ ν : ℝ≥0∞) • ν :=
    (Measure.isAddLeftInvariant_eq_smul μ ν).trans (Measure.coe_nnreal_smul _ _)
  conv_lhs => rw [h, Measure.restrict_smul]

private lemma ae_restrict_haar_eq (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (Omega : Opens E) :
    ae (μ.restrict (Omega : Set E)) = ae (ν.restrict (Omega : Set E)) := by
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ ν
  have hc0 : (c : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν).ne'
  have hμ_eq : μ = (c : ℝ≥0∞) • ν :=
    (Measure.isAddLeftInvariant_eq_smul μ ν).trans (Measure.coe_nnreal_smul _ _)
  rw [hμ_eq, Measure.restrict_smul, Measure.ae_ennreal_smul_measure_eq hc0]

/-- Transporting an element `u : W^{1,p}(Ω, μ)` across an additive Haar change of measure yields a
jet in `W1p.w1pSubmodule ν Omega p`. -/
theorem haarChange_mem_w1pSubmodule (μ ν : Measure E) [μ.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] (Omega : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : W1p μ Omega p) :
    Lp.LpToLpOfMeasureLeSMul (c := (Measure.addHaarScalarFactor ν μ : ℝ≥0∞))
      ENNReal.coe_ne_top (by
        have h : ν = (Measure.addHaarScalarFactor ν μ : ℝ≥0∞) • μ :=
          (Measure.isAddLeftInvariant_eq_smul ν μ).trans (Measure.coe_nnreal_smul _ _)
        conv_lhs => rw [h, Measure.restrict_smul])
      (u : Sobolev1JetLp μ Omega p) ∈ w1pSubmodule ν Omega p := by
  rw [mem_w1pSubmodule_iff_hasWeakFDerivOn]
  let c : ℝ≥0 := Measure.addHaarScalarFactor ν μ
  have hν_eq : ν = (c : ℝ≥0∞) • μ :=
    (Measure.isAddLeftInvariant_eq_smul ν μ).trans (Measure.coe_nnreal_smul _ _)
  have hae_eq := ae_restrict_haar_eq ν μ Omega
  let J : Sobolev1JetLp ν Omega p :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.coe_ne_top (haar_restrict_le_smul ν μ Omega)
      (u : Sobolev1JetLp μ Omega p)
  have hJ_ν : J =ᵐ[ν.restrict (Omega : Set E)] (u : Sobolev1JetLp μ Omega p) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.coe_ne_top (haar_restrict_le_smul ν μ Omega)
      (u : Sobolev1JetLp μ Omega p)
  have hJ_μ : J =ᵐ[μ.restrict (Omega : Set E)] (u : Sobolev1JetLp μ Omega p) :=
    Filter.EventuallyEq.filter_mono hJ_ν hae_eq.symm.le
  have hval_ae :
      Sobolev1JetLp.value J =ᵐ[μ.restrict (Omega : Set E)] W1p.value u := by
    have h1 :
        Sobolev1JetLp.value J =ᵐ[μ.restrict (Omega : Set E)] fun x ↦ WithLp.fst (J x) :=
      Filter.EventuallyEq.filter_mono (Sobolev1JetLp.value_apply_ae J) hae_eq.symm.le
    filter_upwards [h1, W1p.value_apply_ae u, hJ_μ] with x hJv huv hJu
    rw [hJv, huv, hJu]
  have hgrad_ae :
      Sobolev1JetLp.gradient J =ᵐ[μ.restrict (Omega : Set E)] W1p.gradient u := by
    have h1 :
        Sobolev1JetLp.gradient J =ᵐ[μ.restrict (Omega : Set E)] fun x ↦ WithLp.snd (J x) :=
      Filter.EventuallyEq.filter_mono (Sobolev1JetLp.gradient_apply_ae J) hae_eq.symm.le
    filter_upwards [h1, W1p.gradient_apply_ae u, hJ_μ] with x hJg hug hJu
    rw [hJg, hug, hJu]
  have hweak_μ :
      HasWeakFDerivOn μ Omega (Sobolev1JetLp.value J) (Sobolev1JetLp.candidateWeakFDeriv J) := by
    refine ((W1p.hasWeakFDerivOn u).congr_ae hval_ae.symm).congr_ae_deriv ?_
    filter_upwards [hgrad_ae] with x hx
    simp only [Sobolev1JetLp.candidateWeakFDeriv_def, hx]
  have hu_loc :
      LocallyIntegrableOn (Sobolev1JetLp.value J) (Omega : Set E) ((c : ℝ≥0∞) • μ) := by
    rw [← hν_eq]
    exact Lp.locallyIntegrableOn (Sobolev1JetLp.value J) Fact.out
  have hU_loc (v : E) :
      LocallyIntegrableOn (fun x ↦ Sobolev1JetLp.candidateWeakFDeriv J x v)
        (Omega : Set E) ((c : ℝ≥0∞) • μ) := by
    rw [← hν_eq]
    refine locallyIntegrableOn_of_memLp_restrict (p := p) ?_
    simp_rw [Sobolev1JetLp.candidateWeakFDeriv_apply]
    exact (Lp.memLp (Sobolev1JetLp.gradient J)).const_inner v
  have hweak_smul := hasWeakFDerivOn_smul_measure hweak_μ hu_loc hU_loc
  rwa [← hν_eq] at hweak_smul

end

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Bounded linear change-of-measure isomorphism `W^{1,p}(Ω, μ) →L[ℝ] W^{1,p}(Ω, ν)` between any
two additive Haar measures `μ, ν` on `E` (`1 ≤ p ≤ ∞`). -/
def haarChangeL (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] :
    W1p μ Omega p →L[ℝ] W1p ν Omega p :=
  ContinuousLinearMap.codRestrict
    ((Lp.LpToLpOfMeasureLeSMul (c := (Measure.addHaarScalarFactor ν μ : ℝ≥0∞)) ENNReal.coe_ne_top
      (by
        have h : ν = (Measure.addHaarScalarFactor ν μ : ℝ≥0∞) • μ :=
          (Measure.isAddLeftInvariant_eq_smul ν μ).trans (Measure.coe_nnreal_smul _ _)
        conv_lhs => rw [h, Measure.restrict_smul])).comp
      (w1pSubmodule μ Omega p).toSubmodule.subtypeL)
    (w1pSubmodule ν Omega p).toSubmodule
    (haarChange_mem_w1pSubmodule μ ν Omega p)

/-- Explicit `LpToLpOfMeasureLeSMul` characterization of `haarChangeL` on underlying jets. -/
theorem haarChangeL_def (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (u : W1p μ Omega p) :
    ((haarChangeL μ ν u : W1p ν Omega p) : Sobolev1JetLp ν Omega p) =
      Lp.LpToLpOfMeasureLeSMul (c := (Measure.addHaarScalarFactor ν μ : ℝ≥0∞))
        ENNReal.coe_ne_top (by
          have h : ν = (Measure.addHaarScalarFactor ν μ : ℝ≥0∞) • μ :=
            (Measure.isAddLeftInvariant_eq_smul ν μ).trans (Measure.coe_nnreal_smul _ _)
          conv_lhs => rw [h, Measure.restrict_smul])
        (u : Sobolev1JetLp μ Omega p) :=
  rfl

/-- Changing additive Haar measure preserves the pointwise `Lᵖ` value representative almost
everywhere. -/
theorem value_haarChangeL_ae (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (u : W1p μ Omega p) :
    W1p.value (haarChangeL μ ν u) =ᵐ[ν.restrict (Omega : Set E)] W1p.value u := by
  have hae_eq := ae_restrict_haar_eq ν μ Omega
  have hJ :
      ((haarChangeL μ ν u : W1p ν Omega p) : Sobolev1JetLp ν Omega p) =ᵐ[
          ν.restrict (Omega : Set E)]
        (u : Sobolev1JetLp μ Omega p) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.coe_ne_top (haar_restrict_le_smul ν μ Omega)
      (u : Sobolev1JetLp μ Omega p)
  have hu_ν :
      W1p.value u =ᵐ[ν.restrict (Omega : Set E)]
        fun x ↦ WithLp.fst ((u : Sobolev1JetLp μ Omega p) x) :=
    Filter.EventuallyEq.filter_mono (W1p.value_apply_ae u) hae_eq.le
  filter_upwards [W1p.value_apply_ae (haarChangeL μ ν u), hu_ν, hJ] with x h1 h2 h3
  rw [h1, h2, h3]

/-- Changing additive Haar measure preserves the weak gradient representative almost everywhere.
-/
theorem gradient_haarChangeL_ae (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (u : W1p μ Omega p) :
    W1p.gradient (haarChangeL μ ν u) =ᵐ[ν.restrict (Omega : Set E)] W1p.gradient u := by
  have hae_eq := ae_restrict_haar_eq ν μ Omega
  have hJ :
      ((haarChangeL μ ν u : W1p ν Omega p) : Sobolev1JetLp ν Omega p) =ᵐ[
          ν.restrict (Omega : Set E)]
        (u : Sobolev1JetLp μ Omega p) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.coe_ne_top (haar_restrict_le_smul ν μ Omega)
      (u : Sobolev1JetLp μ Omega p)
  have hu_ν :
      W1p.gradient u =ᵐ[ν.restrict (Omega : Set E)]
        fun x ↦ WithLp.snd ((u : Sobolev1JetLp μ Omega p) x) :=
    Filter.EventuallyEq.filter_mono (W1p.gradient_apply_ae u) hae_eq.le
  filter_upwards [W1p.gradient_apply_ae (haarChangeL μ ν u), hu_ν, hJ] with x h1 h2 h3
  rw [h1, h2, h3]

/-- Round-trip composition of additive Haar change-of-measure maps is the identity. -/
@[simp]
theorem haarChangeL_haarChangeL (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (u : W1p μ Omega p) :
    haarChangeL ν μ (haarChangeL μ ν u) = u := by
  have hae_eq := ae_restrict_haar_eq ν μ Omega
  apply W1p.ext
  · refine Lp.ext ?_
    have hv : W1p.value (haarChangeL μ ν u) =ᵐ[μ.restrict (Omega : Set E)] W1p.value u :=
      Filter.EventuallyEq.filter_mono (value_haarChangeL_ae μ ν u) hae_eq.symm.le
    exact (value_haarChangeL_ae ν μ (haarChangeL μ ν u)).trans hv
  · refine Lp.ext ?_
    have hg : W1p.gradient (haarChangeL μ ν u) =ᵐ[μ.restrict (Omega : Set E)]
        W1p.gradient u :=
      Filter.EventuallyEq.filter_mono (gradient_haarChangeL_ae μ ν u) hae_eq.symm.le
    exact (gradient_haarChangeL_ae ν μ (haarChangeL μ ν u)).trans hg

variable {mu : Measure E} [mu.IsAddHaarMeasure]

/-- Compactness of `W1p.value` transfers from Lebesgue `volume` to any additive Haar measure `μ`
on `E` (`1 ≤ p ≤ ∞`). -/
theorem isCompactOperator_valueL_of_volume
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Omega) (p := p))) :
    IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p)) :=
  W1p.isCompactOperator_value_of_addHaar hK

/-- Compactness of `W1p.value` for an additive Haar measure `μ` is equivalent to compactness for
Lebesgue `volume`. -/
theorem isCompactOperator_valueL_iff_volume :
    IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p)) ↔
      IsCompactOperator (W1p.value (mu := volume) (Omega := Omega) (p := p)) :=
  ⟨fun hK ↦ W1p.isCompactOperator_value_of_addHaar hK, isCompactOperator_valueL_of_volume⟩

/-- Compactness of `W1p.value` pulls back along any affine isometry equivalence
`g : E ≃ᵃⁱ[ℝ] E'` satisfying `U = g ⁻¹' V`. -/
theorem isCompactOperator_valueL_of_affineIsometryEquiv
    {E' : Type*} [MeasurableSpace E'] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [BorelSpace E'] {U : Opens E} {V : Opens E'}
    (g : E ≃ᵃⁱ[ℝ] E') (hUV : (U : Set E) = g ⁻¹' (V : Set E'))
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := V) (p := p))) :
    IsCompactOperator (W1p.value (mu := mu) (Omega := U) (p := p)) :=
  isCompactOperator_valueL_of_volume
    (W1p.isCompactOperator_value_of_affineIsometryEquiv g hUV hK)

end HaarTransport

section LipschitzConvexDomains

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℝ E] in
private lemma isCompactOperator_valueL_of_subsingleton [Subsingleton E] :
    IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p)) := by
  have huniv_cpt : IsCompact (Set.univ : Set E) := Set.finite_univ.isCompact
  have hfin : IsFiniteMeasure (mu.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2
      ((measure_mono (Set.subset_univ _)).trans_lt huniv_cpt.measure_lt_top).ne
  have hsurj :
      Function.Surjective (Lp.constₗ (E := ℝ) p (mu.restrict (Omega : Set E)) ℝ) := by
    intro f
    refine ⟨f 0, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_const p (mu.restrict (Omega : Set E)) (f 0)] with x hx
    rw [Lp.constₗ_apply, hx, Function.const_apply, Subsingleton.elim x 0]
  have hfd : FiniteDimensional ℝ (Lp ℝ p (mu.restrict (Omega : Set E))) :=
    Module.Finite.of_surjective (Lp.constₗ (E := ℝ) p (mu.restrict (Omega : Set E)) ℝ) hsurj
  exact (isCompactOperator_id_iff_finiteDimensional.mpr hfd).comp_clm W1p.value

private def splitFirstCoord (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i ↦ x i.succ)
  invFun q := WithLp.toLp 2 (Fin.cons q.fst (WithLp.ofLp q.snd))
  map_add' _ _ := (WithLp.ext_iff 2).2 (Prod.ext rfl (by ext i; rfl))
  map_smul' _ _ := (WithLp.ext_iff 2).2 (Prod.ext rfl (by ext i; rfl))
  left_inv x := by ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  right_inv q := (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by ext i; simp))
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp

private def finiteDimSplitEquiv (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] :
    F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ F - 1))) :=
  ((stdOrthonormalBasis ℝ F).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (Nat.sub_add_cancel (finrank_pos (R := ℝ) (M := F))).symm))).trans
    (splitFirstCoord (finrank ℝ F - 1))

/-- **Rellich–Kondrachov on arbitrary bounded Lipschitz domains** (`1 ≤ p ≤ ∞`, general additive
Haar measure `μ`, any finite-dimensional real inner product space `E`): `W1p.value` is a compact
operator. -/
theorem isCompactOperator_valueL_of_isLipschitzDomain
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hΩ : (Omega : Set E).IsLipschitzDomain E') (hb : IsBounded (Omega : Set E)) :
    IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p)) :=
  W1p.isCompactOperator_value_of_isLipschitzDomain hΩ hb

/-- **Rellich–Kondrachov on bounded open convex domains** (`1 ≤ p ≤ ∞`, general additive Haar
measure `μ`): `W1p.value` is a compact operator. -/
theorem isCompactOperator_valueL_of_convex (hconv : Convex ℝ (Omega : Set E))
    (hb : IsBounded (Omega : Set E)) :
    IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p)) := by
  by_cases hnt : Nontrivial E
  · have hLip := hconv.isLipschitzDomain_of_affineIsometryEquiv Omega.isOpen
      (finiteDimSplitEquiv E).toAffineIsometryEquiv
    exact isCompactOperator_valueL_of_isLipschitzDomain hLip hb
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    exact isCompactOperator_valueL_of_subsingleton

/-- **Rellich–Kondrachov on open balls** (`1 ≤ p ≤ ∞`, general additive Haar measure `μ`):
`W1p.value` is a compact operator whenever `(Omega : Set E) = Metric.ball c R`. -/
theorem isCompactOperator_valueL_of_eq_ball {c : E} {R : ℝ}
    (hOmega : (Omega : Set E) = ball c R) :
    IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p)) :=
  isCompactOperator_valueL_of_convex (hOmega ▸ convex_ball c R)
    (hOmega ▸ Metric.isBounded_ball (x := c) (r := R))

end LipschitzConvexDomains

section DomainPoincareCoercivity

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} [IsFiniteMeasure (mu.restrict (Omega : Set E))]

section LpNormBounds

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Quantitative convex Poincaré–Wirtinger inequality** (`1 ≤ p < ∞`) with explicit constant
`μ(B(0, 1)) * diam(Ω)^{n + 1} / μ(Ω)`. -/
theorem norm_value_sub_const_mean_le_of_convex
    (_hp : p ≠ ∞) (hconv : Convex ℝ (Omega : Set E)) (hb : IsBounded (Omega : Set E))
    (u : W1p mu Omega p) :
    ‖W1p.value u - Lp.const p (mu.restrict (Omega : Set E)) (meanL u)‖ ≤
      (mu.real (ball (0 : E) 1) * diam (Omega : Set E) ^ (finrank ℝ E + 1) /
        mu.real (Omega : Set E)) * ‖W1p.gradient u‖ := by
  by_cases hOmega : mu (Omega : Set E) = 0
  · have hres : mu.restrict (Omega : Set E) = 0 := Measure.restrict_eq_zero.mpr hOmega
    have hLp : Subsingleton (Lp ℝ p (mu.restrict (Omega : Set E))) := ⟨fun f g ↦
      Lp.ext (measure_mono_null (Set.subset_univ _) (by simp [hres]))⟩
    rw [Subsingleton.elim (W1p.value u - Lp.const p (mu.restrict (Omega : Set E)) (meanL u)) 0,
      norm_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg Metric.diam_nonneg _))
      measureReal_nonneg) (norm_nonneg _)
  · set K : ℝ := mu.real (ball (0 : E) 1) * diam (Omega : Set E) ^ (finrank ℝ E + 1) /
        mu.real (Omega : Set E)
    have hK0 : 0 ≤ K :=
      div_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg Metric.diam_nonneg _))
        measureReal_nonneg
    have hP := W1p.eLpNorm_value_sub_setAverage_le_of_convex hconv hb subset_rfl hOmega u
    rw [eLpNorm_sub_const_eq_enorm, ← meanL_apply] at hP
    rw [← toReal_eNorm (W1p.value u - Lp.const p (mu.restrict (Omega : Set E)) (meanL u)),
      ← toReal_eNorm (W1p.gradient u), ← ENNReal.toReal_ofReal hK0, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (by finiteness) hP

/-- **Quantitative ball Poincaré–Wirtinger inequality** (`1 ≤ p < ∞`) with explicit constant
`2^{n + 1} * R`. -/
theorem norm_value_sub_const_mean_le_of_eq_ball {c : E} {R : ℝ}
    (_hp : p ≠ ∞) (hOmega : (Omega : Set E) = ball c R) (u : W1p mu Omega p) :
    ‖W1p.value u - Lp.const p (mu.restrict (Omega : Set E)) (meanL u)‖ ≤
      (2 ^ (finrank ℝ E + 1) * R) * ‖W1p.gradient u‖ := by
  rcases le_or_gt R 0 with hR | hR
  · have hempty : (Omega : Set E) = ∅ := hOmega.trans (Metric.ball_eq_empty.2 hR)
    have hres : mu.restrict (Omega : Set E) = 0 := by rw [hempty, Measure.restrict_empty]
    have hLp : Subsingleton (Lp ℝ p (mu.restrict (Omega : Set E))) := ⟨fun f g ↦
      Lp.ext (measure_mono_null (Set.subset_univ _) (by simp [hres]))⟩
    have hLpg : Subsingleton (Lp E p (mu.restrict (Omega : Set E))) := ⟨fun f g ↦
      Lp.ext (measure_mono_null (Set.subset_univ _) (by simp [hres]))⟩
    rw [Subsingleton.elim (W1p.value u - Lp.const p (mu.restrict (Omega : Set E)) (meanL u)) 0,
      Subsingleton.elim (W1p.gradient u) 0, norm_zero, norm_zero, mul_zero]
  · set C : ℝ := 2 ^ (finrank ℝ E + 1) * R
    have hC0 : 0 ≤ C := by positivity
    have hP := W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball hOmega u
    rw [eLpNorm_sub_const_eq_enorm, ← meanL_apply] at hP
    rw [← toReal_eNorm (W1p.value u - Lp.const p (mu.restrict (Omega : Set E)) (meanL u)),
      ← toReal_eNorm (W1p.gradient u), ← ENNReal.toReal_ofReal hC0, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (by finiteness) hP

/-- Explicit `L²` integral Poincaré–Wirtinger inequality on an open ball `B(c, R)` with constant
`(2^{n + 1} * R)²`. -/
theorem integral_value_sub_mean_sq_le_of_eq_ball {c : E} {R : ℝ}
    (hOmega : (Omega : Set E) = ball c R) (u : W1p mu Omega 2) :
    ∫ x in (Omega : Set E), (W1p.value u x - meanL u) ^ 2 ∂mu ≤
      (2 ^ (finrank ℝ E + 1) * R) ^ 2 *
        ∫ x in (Omega : Set E), ‖W1p.gradient u x‖ ^ 2 ∂mu := by
  simpa only [meanL_apply, ← hOmega] using
    W1p.setIntegral_value_sub_setAverage_sq_le_of_ball_subset hOmega.symm.subset u

/-- Zero-mean Poincaré inequality on any preconnected bounded Lipschitz domain (`1 ≤ p ≤ ∞`). -/
theorem exists_pos_mul_norm_le_norm_gradient_zeroMean_of_isLipschitzDomain
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hΩ : (Omega : Set E).IsLipschitzDomain E') (hb : IsBounded (Omega : Set E))
    (hconn : IsPreconnected (Omega : Set E)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ zeroMeanSubmodule mu Omega p, c * ‖u‖ ≤ ‖W1p.gradient u‖ :=
  exists_pos_mul_norm_le_norm_gradient_zeroMean
    (isCompactOperator_valueL_of_isLipschitzDomain hΩ hb) hconn

/-- Sobolev-norm Poincaré–Wirtinger inequality on any preconnected bounded Lipschitz domain
(`1 ≤ p ≤ ∞`). -/
theorem exists_norm_value_sub_const_le_of_isLipschitzDomain
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hΩ : (Omega : Set E).IsLipschitzDomain E') (hb : IsBounded (Omega : Set E))
    (hconn : IsPreconnected (Omega : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p mu Omega p,
      ‖u - W1p.const (meanL u)‖ ≤ C * ‖W1p.gradient u‖ ∧
        ‖W1p.value u - Lp.const p (mu.restrict Omega) (meanL u)‖ ≤ C * ‖W1p.gradient u‖ :=
  exists_norm_value_sub_const_le_of_isCompactOperator
    (isCompactOperator_valueL_of_isLipschitzDomain hΩ hb) hconn

/-- Zero-mean Poincaré inequality on any bounded open convex domain (`1 ≤ p ≤ ∞`). -/
theorem exists_pos_mul_norm_le_norm_gradient_zeroMean_of_convex
    (hconv : Convex ℝ (Omega : Set E)) (hb : IsBounded (Omega : Set E)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ zeroMeanSubmodule mu Omega p, c * ‖u‖ ≤ ‖W1p.gradient u‖ :=
  exists_pos_mul_norm_le_norm_gradient_zeroMean
    (isCompactOperator_valueL_of_convex hconv hb) hconv.isPreconnected

/-- Sobolev-norm Poincaré–Wirtinger inequality on any bounded open convex domain (`1 ≤ p ≤ ∞`). -/
theorem exists_norm_value_sub_const_le_of_convex
    (hconv : Convex ℝ (Omega : Set E)) (hb : IsBounded (Omega : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p mu Omega p,
      ‖u - W1p.const (meanL u)‖ ≤ C * ‖W1p.gradient u‖ ∧
        ‖W1p.value u - Lp.const p (mu.restrict Omega) (meanL u)‖ ≤ C * ‖W1p.gradient u‖ :=
  exists_norm_value_sub_const_le_of_isCompactOperator
    (isCompactOperator_valueL_of_convex hconv hb) hconv.isPreconnected

end LpNormBounds

section HilbertConcrete

/-- Coercivity of `zeroMeanDirichletForm` on any preconnected bounded Lipschitz domain. -/
theorem isCoercive_zeroMeanDirichletForm_of_isLipschitzDomain
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hΩ : (Omega : Set E).IsLipschitzDomain E') (hb : IsBounded (Omega : Set E))
    (hconn : IsPreconnected (Omega : Set E)) :
    IsCoercive (zeroMeanDirichletForm mu Omega) :=
  isCoercive_zeroMeanDirichletForm_of_isCompactOperator
    (isCompactOperator_valueL_of_isLipschitzDomain hΩ hb) hconn

/-- Coercivity of `quotientDirichletForm` on any preconnected bounded Lipschitz domain. -/
theorem isCoercive_quotientDirichletForm_of_isLipschitzDomain
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hΩ : (Omega : Set E).IsLipschitzDomain E') (hb : IsBounded (Omega : Set E))
    (hconn : IsPreconnected (Omega : Set E)) :
    IsCoercive (quotientDirichletForm mu Omega) :=
  isCoercive_quotientDirichletForm_of_isCompactOperator
    (isCompactOperator_valueL_of_isLipschitzDomain hΩ hb) hconn

/-- Coercivity of `zeroMeanDirichletForm` on any bounded open convex domain. -/
theorem isCoercive_zeroMeanDirichletForm_of_convex
    (hconv : Convex ℝ (Omega : Set E)) (hb : IsBounded (Omega : Set E)) :
    IsCoercive (zeroMeanDirichletForm mu Omega) :=
  isCoercive_zeroMeanDirichletForm_of_isCompactOperator
    (isCompactOperator_valueL_of_convex hconv hb) hconv.isPreconnected

/-- Coercivity of `quotientDirichletForm` on any bounded open convex domain. -/
theorem isCoercive_quotientDirichletForm_of_convex
    (hconv : Convex ℝ (Omega : Set E)) (hb : IsBounded (Omega : Set E)) :
    IsCoercive (quotientDirichletForm mu Omega) :=
  isCoercive_quotientDirichletForm_of_isCompactOperator
    (isCompactOperator_valueL_of_convex hconv hb) hconv.isPreconnected

/-- Coercivity of `zeroMeanDirichletForm` on any open ball `B(c, R)`. -/
theorem isCoercive_zeroMeanDirichletForm_of_eq_ball {c : E} {R : ℝ}
    (hOmega : (Omega : Set E) = ball c R) :
    IsCoercive (zeroMeanDirichletForm mu Omega) :=
  isCoercive_zeroMeanDirichletForm_of_convex (hOmega ▸ convex_ball c R)
    (hOmega ▸ Metric.isBounded_ball (x := c) (r := R))

/-- Fredholm Neumann solvability on a preconnected bounded Lipschitz domain: `-Δ u = T` is
solvable in `H¹(Ω, μ)` iff `T (W1p.const 1) = 0`. -/
theorem exists_neumann_weakSolution_iff_of_isLipschitzDomain
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hΩ : (Omega : Set E).IsLipschitzDomain E') (hb : IsBounded (Omega : Set E))
    (hconn : IsPreconnected (Omega : Set E)) (T : StrongDual ℝ (W1p mu Omega 2)) :
    (∃ u : W1p mu Omega 2, ∀ v : W1p mu Omega 2,
        ∫ x in (Omega : Set E), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu = T v) ↔
      T (W1p.const 1) = 0 :=
  exists_neumann_weakSolution_iff
    (isCoercive_zeroMeanDirichletForm_of_isLipschitzDomain hΩ hb hconn) T

/-- Unique weak solution with prescribed mean `m₀` on a preconnected bounded Lipschitz domain
with `μ(Ω) ≠ 0`, when `T (W1p.const 1) = 0`. -/
theorem existsUnique_neumann_weakSolution_of_mean_eq_of_isLipschitzDomain
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hΩ : (Omega : Set E).IsLipschitzDomain E') (hb : IsBounded (Omega : Set E))
    (hconn : IsPreconnected (Omega : Set E)) (hmu : mu (Omega : Set E) ≠ 0)
    {T : StrongDual ℝ (W1p mu Omega 2)} (hT1 : T (W1p.const 1) = 0) (m0 : ℝ) :
    ∃! u : W1p mu Omega 2, meanL u = m0 ∧ ∀ v : W1p mu Omega 2,
      ∫ x in (Omega : Set E), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu = T v :=
  existsUnique_neumann_weakSolution_of_mean_eq
    (isCoercive_zeroMeanDirichletForm_of_isLipschitzDomain hΩ hb hconn) hmu hT1 m0

/-- Fredholm Neumann solvability on a bounded open convex domain: `-Δ u = T` is solvable in
`H¹(Ω, μ)` iff `T (W1p.const 1) = 0`. -/
theorem exists_neumann_weakSolution_iff_of_convex
    (hconv : Convex ℝ (Omega : Set E)) (hb : IsBounded (Omega : Set E))
    (T : StrongDual ℝ (W1p mu Omega 2)) :
    (∃ u : W1p mu Omega 2, ∀ v : W1p mu Omega 2,
        ∫ x in (Omega : Set E), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu = T v) ↔
      T (W1p.const 1) = 0 :=
  exists_neumann_weakSolution_iff
    (isCoercive_zeroMeanDirichletForm_of_convex hconv hb) T

/-- Unique weak solution with prescribed mean `m₀` on a bounded open convex domain with `μ(Ω) ≠ 0`,
when `T (W1p.const 1) = 0`. -/
theorem existsUnique_neumann_weakSolution_of_mean_eq_of_convex
    (hconv : Convex ℝ (Omega : Set E)) (hb : IsBounded (Omega : Set E))
    (hmu : mu (Omega : Set E) ≠ 0) {T : StrongDual ℝ (W1p mu Omega 2)}
    (hT1 : T (W1p.const 1) = 0) (m0 : ℝ) :
    ∃! u : W1p mu Omega 2, meanL u = m0 ∧ ∀ v : W1p mu Omega 2,
      ∫ x in (Omega : Set E), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂mu = T v :=
  existsUnique_neumann_weakSolution_of_mean_eq
    (isCoercive_zeroMeanDirichletForm_of_convex hconv hb) hmu hT1 m0

end HilbertConcrete

end DomainPoincareCoercivity

section WitnessesAndSharpness

/-- Open unit disc `B(0, 1) ⊆ ℝ²` used for non-vacuity and sharpness witnesses. -/
def unitDisc2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, isOpen_ball⟩

instance instIsFiniteMeasureUnitDisc2D :
    IsFiniteMeasure (volume.restrict (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

/-- Non-vacuity witness: `zeroMeanDirichletForm` is coercive on the 2D unit disc. -/
theorem isCoercive_zeroMeanDirichletForm_unitDisc2D :
    IsCoercive (zeroMeanDirichletForm volume unitDisc2D) :=
  isCoercive_zeroMeanDirichletForm_of_eq_ball (c := 0) (R := 1) rfl

private lemma setIntegral_coordZero_unitDisc2D :
    ∫ x in (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))), x 0 ∂volume = 0 := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) ⁻¹' (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))) =
        unitDisc2D := by
    ext x
    simp [unitDisc2D]
  have hodd :
      ∫ x in (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))), (-x) 0 ∂volume =
        ∫ x in (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))), x 0 ∂volume := by
    conv_lhs => rw [← hpre]
    exact hmp.setIntegral_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding
      (fun x ↦ x 0) (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2)))
  have hneg :
      ∫ x in (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))), (-x) 0 ∂volume =
        -∫ x in (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))), x 0 ∂volume := by
    simpa only [PiLp.neg_apply] using
      integral_neg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
  linarith

private lemma value_ne_zero_of_ae_eq_projZero {g0 : W1p volume unitDisc2D 2}
    (hg0_val : W1p.value g0 =ᵐ[volume.restrict (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2)))]
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) :
    W1p.value g0 ≠ 0 := by
  intro hval0
  let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hsub : Metric.ball c₀ (1 / 4) ⊆ (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    rw [unitDisc2D, Opens.coe_mk, mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hx
    have hc0 : ‖c₀‖ = 1 / 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]
      simp [c₀]
    calc ‖x‖ ≤ ‖x - c₀‖ + ‖c₀‖ := norm_le_norm_sub_add x c₀
      _ < 1 / 4 + 1 / 2 := by linarith
      _ < 1 := by norm_num
  have hae : ∀ᵐ x ∂volume.restrict (Metric.ball c₀ (1 / 4)), x 0 = 0 := by
    have h0 :
        W1p.value g0 =ᵐ[volume.restrict (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2)))]
          (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2
        (volume.restrict (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))))] with x hx
      rw [hval0, hx]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hg0_val,
      ae_restrict_of_ae_restrict_of_subset hsub h0] with x hx1 hx2
    change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x = 0
    rw [← hx1, hx2, Pi.zero_apply]
  have hfalse : ∀ᵐ _ ∂volume.restrict (Metric.ball c₀ (1 / 4)), False := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hae] with x hx h0
    have hdiff : |(x - c₀) 0| ≤ ‖x - c₀‖ := by
      simpa using PiLp.norm_apply_le (x - c₀) 0
    rw [PiLp.sub_apply] at hdiff
    have hc0_0 : c₀ 0 = 1 / 2 := rfl
    rw [hc0_0, h0, zero_sub, abs_neg, abs_of_pos (by norm_num)] at hdiff
    rw [mem_ball, dist_eq_norm] at hx
    linarith
  have h0 : volume (Metric.ball c₀ (1 / 4)) = 0 := by
    simpa [Measure.restrict_apply_univ, ae_iff] using hfalse
  exact (measure_ball_pos volume c₀ (by norm_num)).ne' h0

private lemma exists_coordZero_functional_unitDisc2D :
    ∃ T : StrongDual ℝ (W1p volume unitDisc2D 2),
      (∀ v : W1p volume unitDisc2D 2,
        T v = ∫ x in (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))),
          x 0 * W1p.value v x ∂volume) ∧
      ∃ g0 : W1p volume unitDisc2D 2, T g0 ≠ 0 := by
  let proj0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
  obtain ⟨g0, hg0_val, -⟩ :=
    W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := unitDisc2D)
      (p := 2) Metric.isBounded_ball proj0
  let T : StrongDual ℝ (W1p volume unitDisc2D 2) :=
    (innerSL ℝ (E := Lp ℝ 2 (volume.restrict (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2)))))
      (W1p.value g0)).comp W1p.value
  refine ⟨T, fun v ↦ ?_, g0, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      W1p.inner_value_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [hg0_val] with x hx
    rw [hx]
    rfl
  · intro hTg0
    have hnorm0 : ‖W1p.value g0‖ ^ 2 = 0 := by
      have h : T g0 = ‖W1p.value g0‖ ^ 2 := by
        rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          real_inner_self_eq_norm_sq]
      rwa [h] at hTg0
    exact value_ne_zero_of_ae_eq_projZero hg0_val (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- Non-vacuity witness: the Neumann Poisson problem `-Δ u = x₀` with zero mean on the 2D unit disc
`B(0, 1)` admits a unique weak solution `u ∈ H¹(B(0, 1))`, and this solution is nonzero. -/
theorem existsUnique_neumann_weakSolution_coordZero_unitDisc2D :
    ∃! u : W1p volume unitDisc2D 2,
      meanL u = 0 ∧ u ≠ 0 ∧ ∀ v : W1p volume unitDisc2D 2,
        ∫ x in (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂volume =
          ∫ x in (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))),
            x 0 * W1p.value v x ∂volume := by
  obtain ⟨T, hT_eq, g0, hTg0_ne⟩ := exists_coordZero_functional_unitDisc2D
  have hT1 : T (W1p.const 1) = 0 := by
    rw [hT_eq]
    have hint_one :
        ∫ x in (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))),
            x 0 * W1p.value (W1p.const (mu := volume) (Omega := unitDisc2D) (p := 2) 1) x ∂volume =
          ∫ x in (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))), x 0 ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2
        (volume.restrict (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)] with x hx
      rw [W1p.value_const, hx, Function.const_apply, mul_one]
    rw [hint_one, setIntegral_coordZero_unitDisc2D]
  have hmu : volume (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 :=
    (measure_ball_pos volume 0 zero_lt_one).ne'
  obtain ⟨u, ⟨hu_mean, hu_sol⟩, hu_uniq⟩ :=
    existsUnique_neumann_weakSolution_of_mean_eq_of_convex
      (Omega := unitDisc2D)
      (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1) Metric.isBounded_ball hmu hT1 0
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hTg0 : T g0 = 0 := by
      have h := (hu_sol g0).symm
      rw [← L2.inner_def, hu0, map_zero, inner_zero_left] at h
      exact h
    exact hTg0_ne hTg0
  refine ⟨u, ⟨hu_mean, hu_ne, fun v ↦ (hu_sol v).trans (hT_eq v)⟩, ?_⟩
  rintro u' ⟨hm', -, hs'⟩
  exact hu_uniq u' ⟨hm', fun v ↦ (hs' v).trans (hT_eq v).symm⟩

/-- Disconnected bounded open set `(0, 1) ∪ (2, 3) ⊆ ℝ` witnessing sharpness of connectedness. -/
def twoIntervalsOpens : Opens ℝ :=
  ⟨Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3, isOpen_Ioo.union isOpen_Ioo⟩

private lemma isBounded_twoIntervals : IsBounded (twoIntervalsOpens : Set ℝ) := by
  refine isBounded_iff_subset_ball 0 |>.mpr ⟨4, fun x hx ↦ ?_⟩
  rcases hx with ⟨h0, h1⟩ | ⟨h2, h3⟩
  · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; constructor <;> linarith

instance instIsFiniteMeasureTwoIntervals :
    IsFiniteMeasure (volume.restrict (twoIntervalsOpens : Set ℝ)) :=
  isFiniteMeasure_restrict.2 isBounded_twoIntervals.measure_lt_top.ne

private lemma twoIntervals_measure_ne_zero :
    volume (twoIntervalsOpens : Set ℝ) ≠ 0 := by
  refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono Set.subset_union_left))
  rw [Real.volume_Ioo]
  norm_num

private lemma exists_zeroMean_gradient_zero_ne_zero_twoIntervals :
    ∃ u : W1p volume twoIntervalsOpens 2,
      u ∈ zeroMeanSubmodule volume twoIntervalsOpens 2 ∧
        W1p.gradient u = 0 ∧ u ≠ 0 := by
  let f : ℝ → ℝ := fun x ↦ if x < 3 / 2 then 1 else -1
  have hf_cont : ContDiffOn ℝ 1 f (twoIntervalsOpens : Set ℝ) := by
    intro x hx
    rcases hx with ⟨_, h1⟩ | ⟨h2, _⟩
    · have heq : f =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds (by linarith : x < 3 / 2)] with y hy
        simp [f, mem_Iio.mp hy]
      exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
    · have heq : f =ᶠ[𝓝 x] fun _ ↦ (-1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (by linarith : 3 / 2 < x)] with y hy
        have hnot : ¬ y < 3 / 2 := not_lt.2 hy.le
        simp [f, hnot]
      exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  have hf_grad : ∀ x ∈ (twoIntervalsOpens : Set ℝ), ∇ f x = 0 := by
    intro x hx
    have hzero : HasFDerivAt f (0 : ℝ →L[ℝ] ℝ) x := by
      rcases hx with ⟨_, h1⟩ | ⟨h2, _⟩
      · refine (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds (by linarith : x < 3 / 2)] with y hy
        simp [f, mem_Iio.mp hy]
      · refine (hasFDerivAt_const (-1 : ℝ) x).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds (by linarith : 3 / 2 < x)] with y hy
        have hnot : ¬ y < 3 / 2 := not_lt.2 hy.le
        simp [f, hnot]
    rw [hzero.hasGradientAt.gradient, map_zero]
  have hf_memLp : MemLp f 2 (volume.restrict (twoIntervalsOpens : Set ℝ)) := by
    refine MemLp.of_bound ?_ 1 (ae_of_all _ fun x ↦ ?_)
    · exact (measurable_const.ite measurableSet_Iio measurable_const).aestronglyMeasurable.restrict
    · dsimp only [f]
      split_ifs <;> simp
  have hg_memLp : MemLp (∇ f) 2 (volume.restrict (twoIntervalsOpens : Set ℝ)) := by
    refine (MemLp.zero (p := 2)).ae_eq ?_
    filter_upwards [ae_restrict_mem twoIntervalsOpens.isOpen.measurableSet] with x hx
    exact (hf_grad x hx).symm
  obtain ⟨u, hu_val, hu_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn hf_cont hf_memLp hg_memLp
  have hgrad0 : W1p.gradient u = 0 := by
    refine Lp.ext ?_
    filter_upwards [hu_grad, ae_restrict_mem twoIntervalsOpens.isOpen.measurableSet,
      Lp.coeFn_zero ℝ 2 (volume.restrict (twoIntervalsOpens : Set ℝ))] with x hx1 hxΩ hx0
    rw [hx1, hf_grad x hxΩ, hx0, Pi.zero_apply]
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioo 2 3) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.2, h2.1]
  have hint_f : ∫ x in (twoIntervalsOpens : Set ℝ), f x ∂volume = 0 := by
    change ∫ x in Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3, f x ∂volume = 0
    rw [setIntegral_union hdisj measurableSet_Ioo
      ((hf_memLp.integrable (by norm_num)).mono_measure
        (Measure.restrict_mono Set.subset_union_left le_rfl))
      ((hf_memLp.integrable (by norm_num)).mono_measure
        (Measure.restrict_mono Set.subset_union_right le_rfl))]
    have hI1 : ∫ x in Set.Ioo (0 : ℝ) 1, f x ∂volume = 1 := by
      have hae : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), f x = 1 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        simp [f, hx.2.trans (by norm_num : (1 : ℝ) < 3 / 2)]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Real.volume_Ioo]
      norm_num
    have hI2 : ∫ x in Set.Ioo (2 : ℝ) 3, f x ∂volume = -1 := by
      have hae : ∀ᵐ x ∂volume.restrict (Set.Ioo (2 : ℝ) 3), f x = -1 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hnot : ¬ x < 3 / 2 := not_lt.2 (by linarith [hx.1])
        simp [f, hnot]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_neg_one,
        measureReal_def, Real.volume_Ioo]
      norm_num
    linarith
  have hu_mem : u ∈ zeroMeanSubmodule volume twoIntervalsOpens 2 := by
    rw [mem_zeroMeanSubmodule_iff_setIntegral_eq_zero twoIntervals_measure_ne_zero]
    rw [integral_congr_ae hu_val]
    exact hint_f
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hint1 : ∫ x in Set.Ioo (0 : ℝ) 1, (W1p.value u x) ∂volume = 1 := by
      have hae : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), W1p.value u x = 1 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.subset_union_left hu_val,
          ae_restrict_mem measurableSet_Ioo] with x hx1 hx2
        rw [hx1]
        simp [f, hx2.2.trans (by norm_num : (1 : ℝ) < 3 / 2)]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Real.volume_Ioo]
      norm_num
    have hint0 : ∫ x in Set.Ioo (0 : ℝ) 1, (W1p.value u x) ∂volume = 0 := by
      have hval0 : W1p.value u = 0 := by rw [hu0, map_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.subset_union_left
        (Lp.coeFn_zero ℝ 2 (volume.restrict (twoIntervalsOpens : Set ℝ)))] with x hx
      rw [hval0, hx, Pi.zero_apply]
    linarith
  exact ⟨u, hu_mem, hgrad0, hu_ne⟩

/-- Sharpness of connectedness: on `twoIntervalsOpens = (0, 1) ∪ (2, 3)`, `ker ∇` properly
contains `constSubmodule`. -/
theorem not_ker_gradientL_eq_constSubmodule_twoIntervals :
    LinearMap.ker (W1p.gradient (mu := volume) (Omega := twoIntervalsOpens) (p := 2)).toLinearMap ≠
      constSubmodule volume twoIntervalsOpens 2 := by
  intro heq
  obtain ⟨u, hu_zero, hu_grad, hu_ne⟩ := exists_zeroMean_gradient_zero_ne_zero_twoIntervals
  have hu_ker :
      u ∈ LinearMap.ker
        (W1p.gradient (mu := volume) (Omega := twoIntervalsOpens) (p := 2)).toLinearMap := by
    simpa [LinearMap.mem_ker] using hu_grad
  rw [heq] at hu_ker
  have hzero : u = 0 :=
    Submodule.disjoint_def.mp
      (isCompl_constSubmodule_zeroMeanSubmodule twoIntervals_measure_ne_zero).disjoint
      u hu_ker hu_zero
  exact hu_ne hzero

/-- Sharpness of connectedness: zero-mean Poincaré coercivity fails on the disconnected set
`(0, 1) ∪ (2, 3)`. -/
theorem not_exists_pos_mul_norm_le_gradient_zeroMean_twoIntervals :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ u ∈ zeroMeanSubmodule volume twoIntervalsOpens 2,
        c * ‖u‖ ≤ ‖W1p.gradient u‖ := by
  rintro ⟨c, hc, hle⟩
  obtain ⟨u, hu_zero, hu_grad, hu_ne⟩ := exists_zeroMean_gradient_zero_ne_zero_twoIntervals
  have hbd := hle u hu_zero
  rw [hu_grad, norm_zero] at hbd
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  linarith [mul_pos hc hpos]

/-- Sharpness of connectedness: `zeroMeanDirichletForm` is not coercive on `(0, 1) ∪ (2, 3)`. -/
theorem not_isCoercive_zeroMeanDirichletForm_twoIntervals :
    ¬ IsCoercive (zeroMeanDirichletForm volume twoIntervalsOpens) := by
  rintro ⟨c, hc, hco⟩
  obtain ⟨u, hu_zero, hu_grad, hu_ne⟩ := exists_zeroMean_gradient_zero_ne_zero_twoIntervals
  let u0 : zeroMeanSubmodule volume twoIntervalsOpens 2 := ⟨u, hu_zero⟩
  have hbd := hco u0
  rw [zeroMeanDirichletForm_apply_self] at hbd
  change c * ‖u0‖ * ‖u0‖ ≤ ‖W1p.gradient u‖ ^ 2 at hbd
  rw [hu_grad, norm_zero, sq, mul_zero] at hbd
  have hpos : 0 < ‖u0‖ := norm_pos_iff.mpr fun h ↦ hu_ne (congrArg Subtype.val h)
  linarith [mul_pos (mul_pos hc hpos) hpos]

/-- Sharpness of zero-mean / quotient normalization: without restricting away nonzero constants, no
Poincaré bound `c ‖u‖ ≤ ‖∇ u‖` holds on the 2D unit disc. -/
theorem not_exists_pos_mul_norm_le_gradient_unitDisc2D :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ u : W1p volume unitDisc2D 2, c * ‖u‖ ≤ ‖W1p.gradient u‖ := by
  rintro ⟨c, hc, hle⟩
  have hbd := hle (W1p.const 1)
  rw [W1p.gradient_const, norm_zero, norm_const_two, abs_one, one_mul] at hbd
  have hpos_meas : (0 : ℝ) < volume.real (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2))) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hsqrt : 0 < Real.sqrt (volume.real (unitDisc2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Real.sqrt_pos.mpr hpos_meas
  linarith [mul_pos hc hsqrt]

/-- Sharpness of boundedness: on the whole real line `ℝ`, there is no Poincaré inequality
`‖W1p.value u‖ ≤ C * ‖W1p.gradient u‖` even restricted to compactly supported smooth functions with
`∫_ℝ u = 0`. -/
theorem not_exists_norm_value_le_mul_norm_gradient_zeroIntegral_univ :
    ¬ ∃ C : ℝ, ∀ u : W1p volume (⊤ : Opens ℝ) 2,
      (∫ x : ℝ, W1p.value u x ∂volume = 0) →
        ‖W1p.value u‖ ≤ C * ‖W1p.gradient u‖ := by
  rintro ⟨C, hC⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ : ℝ → ℝ := fun x ↦ φ (x - 3) - φ (x + 3)
  have hψ_cd : ContDiff ℝ 1 ψ :=
    (φ.contDiff.comp (contDiff_id.sub contDiff_const)).sub
      (φ.contDiff.comp (contDiff_id.add contDiff_const))
  have hψ_supp : HasCompactSupport ψ :=
    (φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight 3)).sub
      (φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight 3))
  have hψ_int : ∫ x : ℝ, ψ x ∂volume = 0 := by
    have h1 : Integrable (fun x : ℝ ↦ φ (x - 3)) volume :=
      (φ.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight 3))
    have h2 : Integrable (fun x : ℝ ↦ φ (x + 3)) volume :=
      (φ.continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight 3))
    rw [integral_sub h1 h2, integral_sub_right_eq_self, integral_add_right_eq_self, sub_self]
  let u_of : ∀ r : ℝ, 0 < r →
      { u : W1p volume (⊤ : Opens ℝ) 2 //
        W1p.value u =ᵐ[volume] (fun x ↦ ψ (r⁻¹ • x)) ∧
        W1p.gradient u =ᵐ[volume] ∇ (fun x ↦ ψ (r⁻¹ • x)) ∧
        ‖W1p.value u‖ = (eLpNorm (fun x ↦ ψ (r⁻¹ • x)) 2 volume).toReal ∧
        ‖W1p.gradient u‖ = (eLpNorm (∇ (fun x ↦ ψ (r⁻¹ • x))) 2 volume).toReal } := fun r hr ↦ by
    have hr_cd : ContDiff ℝ 1 (fun x : ℝ ↦ ψ (r⁻¹ • x)) :=
      hψ_cd.comp (ContDiff.const_smul r⁻¹ contDiff_id)
    have hr_supp : HasCompactSupport (fun x : ℝ ↦ ψ (r⁻¹ • x)) :=
      hψ_supp.comp_homeomorph (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
    let w := W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := volume) (p := 2)
      hr_cd hr_supp
    exact ⟨w.choose, w.choose_spec⟩
  have hgrad_eLp (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) :
      eLpNorm (∇ g) 2 volume = eLpNorm (fderiv ℝ g) 2 volume := by
    have hfg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
    have hng : Continuous (∇ g) :=
      ((InnerProductSpace.toDual ℝ ℝ).symm.continuous).comp hfg
    refine eLpNorm_congr_norm_ae hng.aestronglyMeasurable hfg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    change ‖(InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ g x)‖ = ‖fderiv ℝ g x‖
    exact LinearIsometryEquiv.norm_map _ _
  let V₁ : ℝ := (eLpNorm ψ 2 volume).toReal
  let G₁ : ℝ := (eLpNorm (∇ ψ) 2 volume).toReal
  have h_inv_le (r : ℝ) (hr : 0 < r) : V₁ ≤ C * r⁻¹ * G₁ := by
    have hr_cd : ContDiff ℝ 1 (fun x : ℝ ↦ ψ (r⁻¹ • x)) :=
      hψ_cd.comp (ContDiff.const_smul r⁻¹ contDiff_id)
    let u := (u_of r hr).val
    have hu_val := (u_of r hr).property.1
    have hu_nval := (u_of r hr).property.2.2.1
    have hu_ngrad := (u_of r hr).property.2.2.2
    have hu_int : ∫ x : ℝ, W1p.value u x ∂volume = 0 := by
      rw [integral_congr_ae hu_val]
      calc ∫ x : ℝ, ψ (r⁻¹ • x) ∂volume
          = |r| • ∫ x : ℝ, ψ x ∂volume := by
            simpa only [smul_eq_mul] using Measure.integral_comp_inv_mul_left ψ r
        _ = 0 := by rw [hψ_int, smul_zero]
    have hbd := hC u hu_int
    rw [hu_nval, hu_ngrad] at hbd
    have hr0 : 0 ≤ r ^ ((2 : ℝ)⁻¹) := Real.rpow_nonneg hr.le _
    have h_vscale : (eLpNorm (fun x ↦ ψ (r⁻¹ • x)) 2 volume).toReal =
        r ^ ((1 : ℝ) / 2) * V₁ := by
      rw [volume.eLpNorm_comp_inv_smul ψ hr.ne' 2]
      simp [V₁, abs_of_pos hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr0, one_div]
    have hr0' : 0 ≤ r ^ ((2 : ℝ)⁻¹ - 1) := Real.rpow_nonneg hr.le _
    have h_gscale : (eLpNorm (∇ (fun x ↦ ψ (r⁻¹ • x))) 2 volume).toReal =
        r ^ ((1 : ℝ) / 2 - 1) * G₁ := by
      rw [hgrad_eLp _ hr_cd, volume.eLpNorm_fderiv_comp_inv_smul ψ hr.ne' 2,
        ← hgrad_eLp ψ hψ_cd]
      simp [G₁, abs_of_pos hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr0', one_div]
    rw [h_vscale, h_gscale] at hbd
    have hrpow : 0 < r ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hr _
    have hsplit : r ^ ((1 : ℝ) / 2 - 1) = r ^ ((1 : ℝ) / 2) * r⁻¹ := by
      rw [Real.rpow_sub hr, Real.rpow_one, div_eq_mul_inv]
    rw [hsplit] at hbd
    nlinarith [mul_le_mul_of_nonneg_left (show 0 ≤ r ^ ((1 : ℝ) / 2) from hrpow.le) le_rfl]
  have hlim : Filter.Tendsto (fun r : ℝ ↦ C * r⁻¹ * G₁) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun r : ℝ ↦ C * r⁻¹ * G₁) Filter.atTop (𝓝 ((C * 0) * G₁)) :=
      ((tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_zero).mul (tendsto_const_nhds (x := G₁))
    simpa only [mul_zero, zero_mul] using h1
  have hV₁_le : V₁ ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr using h_inv_le r hr
  have hV₁_zero : V₁ = 0 := le_antisymm hV₁_le ENNReal.toReal_nonneg
  have heLp_ne_top : eLpNorm ψ 2 volume ≠ ∞ :=
    (hψ_cd.continuous.memLp_of_hasCompactSupport hψ_supp (μ := volume) (p := 2)).eLpNorm_lt_top.ne
  have heLp0 : eLpNorm ψ 2 volume = 0 :=
    (ENNReal.toReal_eq_zero_iff _).1 hV₁_zero |>.resolve_right heLp_ne_top
  have hzero : ψ = 0 :=
    (Continuous.ae_eq_iff_eq volume hψ_cd.continuous continuous_const).1
      ((eLpNorm_eq_zero_iff (by norm_num)).1 heLp0)
  have h3 : ψ 3 = 1 := by
    have h0 : φ 0 = 1 := φ.one_of_mem_closedBall (by simp [φ.rIn_pos.le])
    have h6 : φ 6 = 0 :=
      φ.zero_of_le_dist (by rw [dist_zero_right]; norm_num [φ])
    dsimp only [ψ]
    rw [sub_self, h0, show (3 : ℝ) + 3 = 6 by norm_num, h6, sub_zero]
  have h3_zero : ψ 3 = 0 := by rw [hzero]; rfl
  linarith

end WitnessesAndSharpness

end Sobolev.PoincareQuotient

end

