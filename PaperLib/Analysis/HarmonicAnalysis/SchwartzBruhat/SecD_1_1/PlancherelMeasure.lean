module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.Convolution
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.FourierTransform
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TauCeti.Analysis.Bochner.LocallyCompactGroup

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Integral.PeakFunction
import TauCeti.MeasureTheory.Measure.Regular

/-!
# The Plancherel Measure on the Pontryagin Dual of an LCA Group

This file constructs the Plancherel measure `MeasureTheory.plancherelMeasure μ` on the Pontryagin
dual `PontryaginDual G` of an arbitrary Hausdorff locally compact abelian group `G` equipped with a
regular Haar measure `μ` (with no second-countability or σ-finiteness hypotheses), and proves its
fundamental identities and uniqueness:

1. **Multiplicative Bochner's theorem** (`MeasureTheory.existsUnique_bochnerMeasure_inv`,
   `MeasureTheory.bochnerMeasureInv`): transfers `TauCeti`'s countability-free Bochner theorem from
   `Additive G` to multiplicative `CommGroup G` with the inverse-character kernel `(χ x⁻¹ : ℂ)`
   matching `MeasureTheory.fourierTransform μ f χ = ∫ g, f g * (χ g : ℂ) ∂μ`.
2. **Autocorrelation Bochner measure** (`MeasureTheory.autocorrMeasure`): the unique finite
   inner-regular measure representing `f ∗ f̃` for `f ∈ C_c(G, ℂ)`, together with its total mass
   formula `autocorrMeasure_univ`, cross-measure Radon–Nikodym symmetry
   `withDensity_autocorrMeasure_comm`, and modulation equivariance `autocorrMeasure_mul_char`.
3. **Construction and properties of `MeasureTheory.plancherelMeasure μ`**: constructed via the
   Riesz–Markov–Kakutani representation theorem on `C_c(PontryaginDual G, ℝ)` from
   `MeasureTheory.plancherelFunctional μ`. We establish regularity (`plancherelMeasure_regular`),
   the Radon–Nikodym identity (`withDensity_plancherelMeasure_eq_autocorrMeasure`), the Plancherel
   identity on `C_c(G, ℂ)` (`integral_norm_sq_fourierTransform_of_hasCompactSupport`), Fourier
   inversion on `C_c ∗ C_c` (`groupConvolution_eq_integral_plancherel`), Haar measure instances
   (`plancherelMeasure_isMulLeftInvariant`, `plancherelMeasure_isHaarMeasure`), and uniqueness
   (`plancherelMeasure_unique`, `plancherelMeasure_unique_of_eLpNorm`).

## Main declarations

* `MeasureTheory.existsUnique_bochnerMeasure_inv`, `MeasureTheory.bochnerMeasureInv`,
  `MeasureTheory.bochnerMeasureInv_innerRegular`, `MeasureTheory.bochnerMeasureInv_spec`,
  `MeasureTheory.bochnerMeasureInv_unique`, `MeasureTheory.bochnerMeasureInv_univ`:
  multiplicative Bochner representation theorem.
* `MeasureTheory.autocorrMeasure`, `MeasureTheory.autocorrMeasure_innerRegular`,
  `MeasureTheory.integral_inv_autocorrMeasure`, `MeasureTheory.autocorrMeasure_univ`,
  `MeasureTheory.autocorrMeasure_univ_real`, `MeasureTheory.withDensity_autocorrMeasure_comm`,
  `MeasureTheory.autocorrMeasure_mul_char`: autocorrelation Bochner measures and their symmetries.
* `MeasureTheory.plancherelFunctional`, `MeasureTheory.plancherelMeasure`,
  `MeasureTheory.plancherelMeasure_regular`, `MeasureTheory.integral_plancherelMeasure`,
  `MeasureTheory.withDensity_plancherelMeasure_eq_autocorrMeasure`: construction of the Plancherel
  measure and its Radon–Nikodym identity.
* `MeasureTheory.integrable_norm_fourierTransform_sq_of_hasCompactSupport`,
  `MeasureTheory.memLp_fourierTransform_two_of_hasCompactSupport`,
  `MeasureTheory.integral_norm_sq_fourierTransform_of_hasCompactSupport`,
  `MeasureTheory.groupConvolution_groupInvolution_eq_integral_plancherel`,
  `MeasureTheory.integrable_fourierTransform_groupConvolution`,
  `MeasureTheory.groupConvolution_eq_integral_plancherel`: Plancherel identity on `C_c(G, ℂ)` and
  Fourier inversion on `C_c ∗ C_c`.
* `MeasureTheory.plancherelMeasure_isMulLeftInvariant`,
  `MeasureTheory.plancherelMeasure_isHaarMeasure`, `MeasureTheory.plancherelMeasure_unique`,
  `MeasureTheory.plancherelMeasure_unique_of_eLpNorm`: Haar measure structure and uniqueness of the
  Plancherel measure.

## Source correspondence

Foundation for the Plancherel theorem and Fourier inversion on arbitrary Hausdorff locally compact
abelian groups.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped CompactlySupported ComplexOrder ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### Section 1: Multiplicative Bochner's theorem -/

section BochnerMultiplicative

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- Auxiliary topological group equivalence `PontryaginDual (Multiplicative (Additive G)) ≃ₜ*
PontryaginDual G` sending `χ ↦ (x ↦ (χ (.ofAdd (.ofMul x)))⁻¹)`. -/
private def dualMultAddInvEquiv :
    PontryaginDual (Multiplicative (Additive G)) ≃ₜ* PontryaginDual G where
  toFun χ :=
    { toFun := fun x ↦ (χ (Multiplicative.ofAdd (Additive.ofMul x)))⁻¹
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [ofMul_mul, ofAdd_add, map_mul, mul_inv]
      continuous_toFun := continuous_inv.comp (map_continuous χ) }
  invFun ψ :=
    { toFun := fun x ↦ (ψ (Additive.toMul (Multiplicative.toAdd x)))⁻¹
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [toAdd_mul, toMul_add, map_mul, mul_inv]
      continuous_toFun := continuous_inv.comp (map_continuous ψ) }
  left_inv χ := PontryaginDual.ext fun x ↦ inv_inv (χ x)
  right_inv ψ := PontryaginDual.ext fun x ↦ inv_inv (ψ x)
  map_mul' χ₁ χ₂ := PontryaginDual.ext fun x ↦ by
    change (((χ₁ * χ₂) (Multiplicative.ofAdd (Additive.ofMul x)))⁻¹ : Circle) =
      (χ₁ (Multiplicative.ofAdd (Additive.ofMul x)))⁻¹ *
        (χ₂ (Multiplicative.ofAdd (Additive.ofMul x)))⁻¹
    rw [PontryaginDual.mul_apply, mul_inv]
  continuous_toFun := by
    let invMap : C(Circle, Circle) := ⟨Inv.inv, continuous_inv⟩
    let liftMap : C(G, Multiplicative (Additive G)) := ⟨id, continuous_id⟩
    exact (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous_iff.mpr <|
      (ContinuousMap.continuous_postcomp invMap).comp <|
        (ContinuousMap.continuous_precomp liftMap).comp
          (ContinuousMonoidHom.isInducing_toContinuousMap _ _).continuous
  continuous_invFun := by
    let invMap : C(Circle, Circle) := ⟨Inv.inv, continuous_inv⟩
    let liftMap : C(Multiplicative (Additive G), G) := ⟨id, continuous_id⟩
    exact (ContinuousMonoidHom.isInducing_toContinuousMap
      (Multiplicative (Additive G)) Circle).continuous_iff.mpr <|
      (ContinuousMap.continuous_postcomp invMap).comp <|
        (ContinuousMap.continuous_precomp liftMap).comp
          (ContinuousMonoidHom.isInducing_toContinuousMap _ _).continuous

variable [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- **Multiplicative Bochner's theorem (existence and uniqueness)**: for every continuous function
`φ : G → ℂ` on a locally compact abelian group whose additive transport is positive definite,
there exists a unique finite inner-regular Borel measure `ν` on `PontryaginDual G` such that
`φ x = ∫ χ, (χ x⁻¹ : ℂ) ∂ν` for all `x : G`. -/
theorem existsUnique_bochnerMeasure_inv {φ : G → ℂ} (hφc : Continuous φ)
    (hφpd : TauCeti.IsPositiveDefiniteSub (fun x : Additive G ↦ φ x.toMul)) :
    ∃! ν : FiniteMeasure (PontryaginDual G),
      ν.toMeasure.InnerRegular ∧ ∀ x : G, φ x = ∫ χ, (χ x⁻¹ : ℂ) ∂ν.toMeasure := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative (Additive G))) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative (Additive G))) := ⟨rfl⟩
  let e := dualMultAddInvEquiv (G := G)
  let eMap : PontryaginDual (Multiplicative (Additive G)) → PontryaginDual G := e
  let eSymm : PontryaginDual G → PontryaginDual (Multiplicative (Additive G)) := e.symm
  have heMap : Continuous eMap := e.continuous
  have heSymm : Continuous eSymm := e.symm.continuous
  have hcont_add : ContinuousAt (fun x : Additive G ↦ φ x.toMul) 0 := hφc.continuousAt
  obtain ⟨μ₀, ⟨hμ₀reg, hμ₀eq⟩, hμ₀uniq⟩ :=
    hφpd.existsUnique_innerRegular_pontryaginMeasureTransform_eq_of_continuousAt hcont_add
  let ν₀ : FiniteMeasure (PontryaginDual G) :=
    ⟨μ₀.toMeasure.map eMap, Measure.isFiniteMeasure_map μ₀.toMeasure eMap⟩
  have hν₀reg : ν₀.toMeasure.InnerRegular := Measure.InnerRegular.map_of_continuous heMap
  have hν₀spec : ∀ x : G, φ x = ∫ χ, (χ x⁻¹ : ℂ) ∂ν₀.toMeasure := fun x ↦ by
    have h1 := congrFun hμ₀eq (Additive.ofMul x)
    rw [FiniteMeasure.pontryaginMeasureTransform_apply] at h1
    change ∫ χ, (χ (Multiplicative.ofAdd (Additive.ofMul x)) : ℂ) ∂μ₀.toMeasure = φ x at h1
    rw [← h1]
    change _ = ∫ χ, (χ x⁻¹ : ℂ) ∂μ₀.toMeasure.map eMap
    rw [integral_map heMap.aemeasurable
      (TauCeti.PontryaginDual.continuous_coe_eval_const x⁻¹).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    change _ = (((χ (Multiplicative.ofAdd (Additive.ofMul x⁻¹)))⁻¹ : Circle) : ℂ)
    rw [ofMul_inv, ofAdd_neg, map_inv, inv_inv]
  refine ⟨ν₀, ⟨hν₀reg, hν₀spec⟩, fun ν ⟨hνreg, hνspec⟩ ↦ ?_⟩
  let μ₁ : FiniteMeasure (PontryaginDual (Multiplicative (Additive G))) :=
    ⟨ν.toMeasure.map eSymm, Measure.isFiniteMeasure_map ν.toMeasure eSymm⟩
  have hμ₁reg : μ₁.toMeasure.InnerRegular := Measure.InnerRegular.map_of_continuous heSymm
  have hμ₁eq : μ₁.pontryaginMeasureTransform = fun x : Additive G ↦ φ x.toMul := by
    funext x
    rw [FiniteMeasure.pontryaginMeasureTransform_apply, hνspec x.toMul]
    change ∫ χ, (χ (Multiplicative.ofAdd x) : ℂ) ∂ν.toMeasure.map eSymm =
      ∫ ψ, (ψ x.toMul⁻¹ : ℂ) ∂ν.toMeasure
    rw [integral_map heSymm.aemeasurable
      (TauCeti.PontryaginDual.continuous_coe_eval_const
        (Multiplicative.ofAdd x)).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ψ ↦ ?_)
    change (((ψ x.toMul)⁻¹ : Circle) : ℂ) = (ψ x.toMul⁻¹ : ℂ)
    rw [map_inv]
  have hmap : μ₁.toMeasure.map eMap = μ₀.toMeasure.map eMap :=
    congrArg (fun m ↦ m.toMeasure.map eMap) (hμ₀uniq μ₁ ⟨hμ₁reg, hμ₁eq⟩)
  apply FiniteMeasure.toMeasure_injective
  change ν.toMeasure = μ₀.toMeasure.map eMap
  rw [← hmap]
  change ν.toMeasure = (ν.toMeasure.map eSymm).map eMap
  rw [Measure.map_map heMap.measurable heSymm.measurable,
    show eMap ∘ eSymm = id from funext e.apply_symm_apply, Measure.map_id]

/-- The unique finite inner-regular Borel measure on `PontryaginDual G` representing a continuous
positive-definite function `φ : G → ℂ` via `φ x = ∫ χ, (χ x⁻¹ : ℂ) ∂ν`. -/
@[expose]
def bochnerMeasureInv {φ : G → ℂ} (hφc : Continuous φ)
    (hφpd : TauCeti.IsPositiveDefiniteSub (fun x : Additive G ↦ φ x.toMul)) :
    FiniteMeasure (PontryaginDual G) :=
  (existsUnique_bochnerMeasure_inv hφc hφpd).choose

/-- `bochnerMeasureInv` is inner regular. -/
theorem bochnerMeasureInv_innerRegular {φ : G → ℂ} (hφc : Continuous φ)
    (hφpd : TauCeti.IsPositiveDefiniteSub (fun x : Additive G ↦ φ x.toMul)) :
    (bochnerMeasureInv hφc hφpd).toMeasure.InnerRegular :=
  (existsUnique_bochnerMeasure_inv hφc hφpd).choose_spec.1.1

/-- Representation formula for `bochnerMeasureInv`. -/
theorem bochnerMeasureInv_spec {φ : G → ℂ} (hφc : Continuous φ)
    (hφpd : TauCeti.IsPositiveDefiniteSub (fun x : Additive G ↦ φ x.toMul)) (x : G) :
    φ x = ∫ χ, (χ x⁻¹ : ℂ) ∂(bochnerMeasureInv hφc hφpd).toMeasure :=
  (existsUnique_bochnerMeasure_inv hφc hφpd).choose_spec.1.2 x

/-- Uniqueness of `bochnerMeasureInv` among finite inner-regular Borel measures on
`PontryaginDual G`. -/
theorem bochnerMeasureInv_unique {φ : G → ℂ} (hφc : Continuous φ)
    (hφpd : TauCeti.IsPositiveDefiniteSub (fun x : Additive G ↦ φ x.toMul))
    {ν : FiniteMeasure (PontryaginDual G)} [ν.toMeasure.InnerRegular]
    (hν : ∀ x : G, φ x = ∫ χ, (χ x⁻¹ : ℂ) ∂ν.toMeasure) :
    ν = bochnerMeasureInv hφc hφpd :=
  (existsUnique_bochnerMeasure_inv hφc hφpd).choose_spec.2 ν ⟨inferInstance, hν⟩

/-- Two finite inner-regular Borel measures on `PontryaginDual G` with the same inverse-character
Fourier–Stieltjes transform are equal. -/
theorem ext_of_forall_integral_inv_eq_of_innerRegular
    {ν₁ ν₂ : Measure (PontryaginDual G)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    [ν₁.InnerRegular] [ν₂.InnerRegular]
    (h : ∀ x : G, ∫ χ, (χ x⁻¹ : ℂ) ∂ν₁ = ∫ χ, (χ x⁻¹ : ℂ) ∂ν₂) :
    ν₁ = ν₂ := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative (Additive G))) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative (Additive G))) := ⟨rfl⟩
  let e := dualMultAddInvEquiv (G := G)
  let eMap : PontryaginDual (Multiplicative (Additive G)) → PontryaginDual G := e
  let eSymm : PontryaginDual G → PontryaginDual (Multiplicative (Additive G)) := e.symm
  have heMap : Continuous eMap := e.continuous
  have heSymm : Continuous eSymm := e.symm.continuous
  let P₁ : FiniteMeasure (PontryaginDual (Multiplicative (Additive G))) :=
    ⟨ν₁.map eSymm, Measure.isFiniteMeasure_map ν₁ eSymm⟩
  let P₂ : FiniteMeasure (PontryaginDual (Multiplicative (Additive G))) :=
    ⟨ν₂.map eSymm, Measure.isFiniteMeasure_map ν₂ eSymm⟩
  have _ : P₁.toMeasure.InnerRegular := Measure.InnerRegular.map_of_continuous heSymm
  have _ : P₂.toMeasure.InnerRegular := Measure.InnerRegular.map_of_continuous heSymm
  have hP : P₁ = P₂ :=
    FiniteMeasure.ext_of_forall_pontryaginMeasureTransform_eq_of_innerRegular fun x ↦ by
      rw [FiniteMeasure.pontryaginMeasureTransform_apply,
        FiniteMeasure.pontryaginMeasureTransform_apply]
      change ∫ χ, (χ (Multiplicative.ofAdd x) : ℂ) ∂ν₁.map eSymm =
        ∫ χ, (χ (Multiplicative.ofAdd x) : ℂ) ∂ν₂.map eSymm
      rw [integral_map heSymm.aemeasurable
          (TauCeti.PontryaginDual.continuous_coe_eval_const
            (Multiplicative.ofAdd x)).aestronglyMeasurable,
        integral_map heSymm.aemeasurable
          (TauCeti.PontryaginDual.continuous_coe_eval_const
            (Multiplicative.ofAdd x)).aestronglyMeasurable]
      have harg : ∀ ψ : PontryaginDual G,
          ((eSymm ψ (Multiplicative.ofAdd x) : Circle) : ℂ) = (ψ x.toMul⁻¹ : ℂ) := fun ψ ↦ by
        change (((ψ x.toMul)⁻¹ : Circle) : ℂ) = (ψ x.toMul⁻¹ : ℂ)
        rw [map_inv]
      simp_rw [harg]
      exact h x.toMul
  have hmap : (ν₁.map eSymm).map eMap = (ν₂.map eSymm).map eMap :=
    congrArg (fun m ↦ m.toMeasure.map eMap) hP
  rw [Measure.map_map heMap.measurable heSymm.measurable,
    Measure.map_map heMap.measurable heSymm.measurable,
    show eMap ∘ eSymm = id from funext e.apply_symm_apply, Measure.map_id, Measure.map_id] at hmap
  exact hmap

/-- Total mass of `bochnerMeasureInv` equals `φ 1`. -/
theorem bochnerMeasureInv_univ {φ : G → ℂ} (hφc : Continuous φ)
    (hφpd : TauCeti.IsPositiveDefiniteSub (fun x : Additive G ↦ φ x.toMul)) :
    ((bochnerMeasureInv hφc hφpd).toMeasure.real Set.univ : ℂ) = φ 1 := by
  have h1 := bochnerMeasureInv_spec hφc hφpd 1
  simpa using h1.symm

end BochnerMultiplicative

/-! ### Section 2: Autocorrelation Bochner measures and Radon–Nikodym symmetry -/

section AutocorrMeasure

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- Auxiliary lemma: `groupConvolution μ f (groupInvolution f)` is continuous and positive definite
for every continuous compactly supported `f : G → ℂ`. -/
lemma autocorr_continuous_and_isPositiveDefinite (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (groupConvolution μ f (groupInvolution f)) ∧
      TauCeti.IsPositiveDefiniteSub
        (fun x : Additive G ↦ groupConvolution μ f (groupInvolution f) x.toMul) :=
  ⟨continuous_groupConvolution_of_hasCompactSupport hfc hfs hfc.groupInvolution,
    (hfc.memLp_of_hasCompactSupport hfs).isPositiveDefiniteSub_groupConvolution_groupInvolution⟩

/-- The finite inner-regular Bochner measure on `PontryaginDual G` associated to the
autocorrelation `f ∗ f̃` of a continuous compactly supported function `f : G → ℂ`. -/
@[expose]
def autocorrMeasure (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    FiniteMeasure (PontryaginDual G) :=
  bochnerMeasureInv
    (autocorr_continuous_and_isPositiveDefinite μ hfc hfs).1
    (autocorr_continuous_and_isPositiveDefinite μ hfc hfs).2

omit [T2Space G] in
/-- `autocorrMeasure` is inner regular. -/
theorem autocorrMeasure_innerRegular (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    (autocorrMeasure μ hfc hfs).toMeasure.InnerRegular :=
  bochnerMeasureInv_innerRegular _ _

omit [T2Space G] in
/-- The inverse-character transform of `autocorrMeasure μ hfc hfs` is `f ∗ f̃`. -/
theorem integral_inv_autocorrMeasure (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) (x : G) :
    ∫ χ, (χ x⁻¹ : ℂ) ∂(autocorrMeasure μ hfc hfs).toMeasure =
      groupConvolution μ f (groupInvolution f) x :=
  (bochnerMeasureInv_spec
    (autocorr_continuous_and_isPositiveDefinite μ hfc hfs).1
    (autocorr_continuous_and_isPositiveDefinite μ hfc hfs).2 x).symm

omit [T2Space G] in
/-- The total mass of `autocorrMeasure μ hfc hfs` equals `∫ g, ‖f g‖² ∂μ` (in `ℂ`). -/
theorem autocorrMeasure_univ (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ((autocorrMeasure μ hfc hfs).toMeasure.real Set.univ : ℂ) =
      ∫ g, ((‖f g‖ ^ 2 : ℝ) : ℂ) ∂μ := by
  rw [autocorrMeasure, bochnerMeasureInv_univ, groupConvolution_groupInvolution_one_eq_integral]

omit [T2Space G] in
/-- Real-valued total mass identity for `autocorrMeasure`. -/
theorem autocorrMeasure_univ_real (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    (autocorrMeasure μ hfc hfs).toMeasure.real Set.univ = ∫ g, ‖f g‖ ^ 2 ∂μ := by
  have h := autocorrMeasure_univ μ hfc hfs
  have hsq_s : HasCompactSupport (fun g ↦ ‖f g‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hfs fun g hg ↦
      subset_tsupport f fun h0 ↦ hg (by simp [h0])
  have hreal : (∫ g, ((‖f g‖ ^ 2 : ℝ) : ℂ) ∂μ) = ((∫ g, ‖f g‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm ((hfc.norm.pow 2).integrable_of_hasCompactSupport hsq_s)
  rw [hreal] at h
  exact Complex.ofReal_injective h

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- Auxiliary lemma: `withDensity` of a finite inner-regular measure by a bounded nonnegative
function `w : PontryaginDual G → ℝ` is finite and inner regular. -/
private theorem isFiniteMeasure_and_innerRegular_withDensity_of_bounded
    {ν : Measure (PontryaginDual G)} [IsFiniteMeasure ν] [ν.InnerRegular]
    {w : PontryaginDual G → ℝ} {C : ℝ} (hC : ∀ χ, w χ ≤ C) :
    IsFiniteMeasure (ν.withDensity fun χ ↦ ENNReal.ofReal (w χ)) ∧
      (ν.withDensity fun χ ↦ ENNReal.ofReal (w χ)).InnerRegular := by
  have hfin : IsFiniteMeasure (ν.withDensity fun χ ↦ ENNReal.ofReal (w χ)) := by
    refine isFiniteMeasure_withDensity ?_
    have hle : ∫⁻ χ, ENNReal.ofReal (w χ) ∂ν ≤ ∫⁻ _ : PontryaginDual G, ENNReal.ofReal C ∂ν :=
      lintegral_mono fun χ ↦ ENNReal.ofReal_le_ofReal (hC χ)
    refine ne_of_lt (hle.trans_lt ?_)
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)
  exact ⟨hfin, (withDensity_absolutelyContinuous ν _).innerRegular⟩

omit [T2Space G] in
/-- Auxiliary Fubini lemma: for `h ∈ C_c(G, ℂ)` and a finite inner-regular measure `ν` on
`PontryaginDual G`, integrating `h` against the inverse-character transform of `ν` swaps with
the integral against `ν`. -/
private theorem integral_mul_integral_inv_eq
    (μ : Measure G) [μ.IsHaarMeasure]
    {h : G → ℂ} (hhc : Continuous h) (hhs : HasCompactSupport h)
    {ν : Measure (PontryaginDual G)} [IsFiniteMeasure ν] [ν.InnerRegular] (x : G) :
    ∫ t, h t * (∫ χ, (χ (t⁻¹ * x)⁻¹ : ℂ) ∂ν) ∂μ =
      ∫ χ, (χ x⁻¹ : ℂ) * fourierTransform μ h χ ∂ν := by
  let K : Set G := tsupport h
  have hK_comp : IsCompact K := hhs
  have hK_meas : MeasurableSet K := (isClosed_tsupport h).measurableSet
  have hfin_K : IsFiniteMeasure (μ.restrict K) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hK_comp.measure_lt_top⟩
  let F : G → PontryaginDual G → ℂ := fun t χ ↦ h t * (χ (t⁻¹ * x)⁻¹ : ℂ)
  have hF_cont : Continuous F.uncurry := by
    have heval : Continuous (fun p : G × PontryaginDual G ↦ (p.2 (p.1⁻¹ * x)⁻¹ : ℂ)) :=
      continuous_subtypeVal.comp
        ((continuous_eval (F := G →ₜ* Circle)).comp
          (continuous_snd.prodMk ((continuous_fst.inv.mul continuous_const).inv)))
    exact (hhc.comp continuous_fst).mul heval
  have hF_meas : AEStronglyMeasurable F.uncurry ((μ.restrict K).prod ν) := by
    choose Kν _hKν_sub hKν_comp hKν_cl hKν_err using fun n : ℕ ↦
      MeasurableSet.univ.exists_isCompact_isClosed_sdiff_lt (μ := ν) (measure_ne_top ν _)
        (ε := ((n : ℝ≥0∞) + 1)⁻¹) (by simp)
    have hnull : ν (Set.univ \ ⋃ n, Kν n) = 0 := by
      refine nonpos_iff_eq_zero.1 (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n ↦ ?_)
      calc
        ν (Set.univ \ ⋃ n, Kν n) ≤ ν (Set.univ \ Kν n) :=
          measure_mono (sdiff_subset_sdiff_right (subset_iUnion Kν n))
        _ ≤ ((n : ℝ≥0∞) + 1)⁻¹ := (hKν_err n).le
        _ ≤ (n : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
    have hprod_ae : ∀ᵐ p ∂((μ.restrict K).prod ν), p ∈ K ×ˢ ⋃ n, Kν n := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem
        (hK_meas.prod (MeasurableSet.iUnion fun n ↦ (hKν_cl n).measurableSet))]
      filter_upwards [ae_restrict_mem hK_meas] with t ht
      have huniv : ∀ᵐ χ ∂ν, χ ∈ ⋃ n, Kν n := by
        rw [Filter.eventually_iff_exists_mem]
        refine ⟨(Set.univ \ ⋃ n, Kν n)ᶜ, ?_, fun χ hχ ↦ by simpa using hχ⟩
        rw [mem_ae_iff, compl_compl]
        exact hnull
      filter_upwards [huniv] with χ hχ
      exact ⟨ht, hχ⟩
    let B : ℕ → Set (PontryaginDual G) := Set.accumulate Kν
    have hB_comp : ∀ n, IsCompact (B n) := fun n ↦
      (Set.finite_le_nat n).isCompact_biUnion fun k _ ↦ hKν_comp k
    have hB_cl : ∀ n, IsClosed (B n) := fun n ↦ (hB_comp n).isClosed
    have h_piece : ∀ n, ∃ g : G × PontryaginDual G → ℂ, StronglyMeasurable g ∧
        g =ᵐ[(μ.restrict K).prod ν] (K ×ˢ B n).indicator F.uncurry := by
      intro n
      obtain ⟨φ₁, hφ₁1, hφ₁s, -, _⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK_comp isOpen_univ (subset_univ K)
      obtain ⟨φ₂, hφ₂1, hφ₂s, -, _⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen (hB_comp n) isOpen_univ (subset_univ _)
      let Φ : G × PontryaginDual G → ℂ := fun p ↦ (φ₁ p.1 : ℂ) * (φ₂ p.2 : ℂ) * F.uncurry p
      have hΦ_cont : Continuous Φ :=
        ((Complex.continuous_ofReal.comp (φ₁.continuous.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp (φ₂.continuous.comp continuous_snd))).mul hF_cont
      have hΦ_supp : HasCompactSupport Φ := by
        refine (hφ₁s.prod hφ₂s).of_isClosed_subset isClosed_closure
          (closure_minimal (fun p hp ↦ ?_) ((isClosed_tsupport _).prod (isClosed_tsupport _)))
        refine ⟨?_, ?_⟩
        · by_contra h1
          exact hp (by simp [Φ, image_eq_zero_of_notMem_tsupport h1])
        · by_contra h2
          exact hp (by simp [Φ, image_eq_zero_of_notMem_tsupport h2])
      have hΦ_sm : StronglyMeasurable Φ := hΦ_supp.stronglyMeasurable_of_prod hΦ_cont
      let g := (K ×ˢ B n).indicator Φ
      refine ⟨g, hΦ_sm.indicator (hK_meas.prod (hB_cl n).measurableSet), .of_forall fun p ↦ ?_⟩
      by_cases hp : p ∈ K ×ˢ B n
      · simp [g, Φ, hp, hφ₁1 hp.1, hφ₂1 hp.2]
      · simp [g, hp]
    choose g hg_sm hg_ae using h_piece
    have hg_lim : ∀ᵐ p ∂((μ.restrict K).prod ν),
        Tendsto (fun n ↦ g n p) atTop (𝓝 (F.uncurry p)) := by
      filter_upwards [hprod_ae, ae_all_iff.mpr hg_ae] with p hp hmk
      obtain ⟨hpK, hpU⟩ := hp
      obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hpU
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
      have hmem : p ∈ K ×ˢ B n := ⟨hpK, Set.mem_iUnion₂.mpr ⟨n₀, hn, hn₀⟩⟩
      change F.uncurry p = g n p
      rw [hmk n]
      simp [hmem]
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hg_sm n).aestronglyMeasurable) hg_lim
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hhc.continuousOn
  have hF_int : Integrable F.uncurry ((μ.restrict K).prod ν) := by
    refine (integrable_const M).mono' hF_meas ?_
    have hae : ∀ᵐ p ∂((μ.restrict K).prod ν), p ∈ K ×ˢ (Set.univ : Set (PontryaginDual G)) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem (hK_meas.prod MeasurableSet.univ)]
      filter_upwards [ae_restrict_mem hK_meas] with t ht
      exact .of_forall fun _ ↦ ⟨ht, trivial⟩
    filter_upwards [hae] with p hp
    have hnorm : ‖F.uncurry p‖ = ‖h p.1‖ := by
      change ‖h p.1 * ((p.2 (p.1⁻¹ * x)⁻¹ : Circle) : ℂ)‖ = ‖h p.1‖
      rw [norm_mul, Circle.norm_coe, mul_one]
    rw [hnorm]
    exact hM p.1 hp.1
  have hlhs : ∫ t, h t * (∫ χ, (χ (t⁻¹ * x)⁻¹ : ℂ) ∂ν) ∂μ =
      ∫ t, ∫ χ, F t χ ∂ν ∂μ.restrict K := by
    calc
      ∫ t, h t * (∫ χ, (χ (t⁻¹ * x)⁻¹ : ℂ) ∂ν) ∂μ
          = ∫ t in K, h t * (∫ χ, (χ (t⁻¹ * x)⁻¹ : ℂ) ∂ν) ∂μ := by
            symm
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
            simp [image_eq_zero_of_notMem_tsupport ht]
      _ = ∫ t, ∫ χ, F t χ ∂ν ∂μ.restrict K := by
            congr 1 with t
            exact (integral_const_mul (h t) _).symm
  rw [hlhs, integral_integral_swap hF_int]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_)
  have hrew : (fun t : G ↦ F t χ) = fun t : G ↦ (χ x⁻¹ : ℂ) * (h t * (χ t : ℂ)) := by
    funext t
    simp only [F, mul_inv_rev, inv_inv, map_mul, Circle.coe_mul]
    ring
  change ∫ t, F t χ ∂μ.restrict K = (χ x⁻¹ : ℂ) * fourierTransform μ h χ
  rw [hrew, integral_const_mul]
  congr 1
  change ∫ t in K, h t * (χ t : ℂ) ∂μ = fourierTransform μ h χ
  rw [fourierTransform_def]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
  simp [image_eq_zero_of_notMem_tsupport ht]

/-- **Cross-measure Radon–Nikodym symmetry**: for any `f₁, f₂ ∈ C_c(G, ℂ)`,
`‖f̂₁‖² dν_{f₂} = ‖f̂₂‖² dν_{f₁}` as finite Borel measures on `PontryaginDual G`. -/
theorem withDensity_autocorrMeasure_comm (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f₁ f₂ : G → ℂ} (hf₁c : Continuous f₁) (hf₁s : HasCompactSupport f₁)
    (hf₂c : Continuous f₂) (hf₂s : HasCompactSupport f₂) :
    (autocorrMeasure μ hf₂c hf₂s).toMeasure.withDensity
        (fun χ ↦ ENNReal.ofReal (‖fourierTransform μ f₁ χ‖ ^ 2)) =
      (autocorrMeasure μ hf₁c hf₁s).toMeasure.withDensity
        (fun χ ↦ ENNReal.ofReal (‖fourierTransform μ f₂ χ‖ ^ 2)) := by
  have _ : (autocorrMeasure μ hf₁c hf₁s).toMeasure.InnerRegular :=
    autocorrMeasure_innerRegular μ hf₁c hf₁s
  have _ : (autocorrMeasure μ hf₂c hf₂s).toMeasure.InnerRegular :=
    autocorrMeasure_innerRegular μ hf₂c hf₂s
  have ⟨hfin12, hreg12⟩ := isFiniteMeasure_and_innerRegular_withDensity_of_bounded
    (ν := (autocorrMeasure μ hf₂c hf₂s).toMeasure) fun χ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_fourierTransform_le μ f₁ χ) 2
  have ⟨hfin21, hreg21⟩ := isFiniteMeasure_and_innerRegular_withDensity_of_bounded
    (ν := (autocorrMeasure μ hf₁c hf₁s).toMeasure) fun χ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_fourierTransform_le μ f₂ χ) 2
  have _ := hfin12; have _ := hreg12; have _ := hfin21; have _ := hreg21
  refine ext_of_forall_integral_inv_eq_of_innerRegular fun x ↦ ?_
  have hconv_id : ∀ {a b : G → ℂ} (hac : Continuous a) (has : HasCompactSupport a)
      (hbc : Continuous b) (hbs : HasCompactSupport b),
      ∫ χ, (χ x⁻¹ : ℂ) ∂(autocorrMeasure μ hbc hbs).toMeasure.withDensity
          (fun χ ↦ ENNReal.ofReal (‖fourierTransform μ a χ‖ ^ 2)) =
        groupConvolution μ (groupConvolution μ a (groupInvolution a))
          (groupConvolution μ b (groupInvolution b)) x := by
    intro a b hac has hbc hbs
    have _ : (autocorrMeasure μ hbc hbs).toMeasure.InnerRegular :=
      autocorrMeasure_innerRegular μ hbc hbs
    have hai : Integrable a μ := hac.integrable_of_hasCompactSupport has
    have haic : Continuous (groupConvolution μ a (groupInvolution a)) :=
      continuous_groupConvolution_of_hasCompactSupport hac has hac.groupInvolution
    have hais : HasCompactSupport (groupConvolution μ a (groupInvolution a)) :=
      hasCompactSupport_groupConvolution has has.groupInvolution
    have hft_auto : ∀ χ : PontryaginDual G,
        fourierTransform μ (groupConvolution μ a (groupInvolution a)) χ =
          ((‖fourierTransform μ a χ‖ ^ 2 : ℝ) : ℂ) := fun χ ↦ by
      have h1 := DFunLike.congr_fun
        (Lp.fourierTransformCLM_convolutionL μ (hai.toL1 a)
          (hai.groupInvolution.toL1 (groupInvolution a))) χ
      have hae := hai.convolutionL_toL1_ae_eq_groupConvolution hai.groupInvolution
      change Lp.fourierTransformCLM μ
        (Lp.convolutionL μ 1 ENNReal.one_ne_top (hai.toL1 a)
          (hai.groupInvolution.toL1 (groupInvolution a))) χ =
        Lp.fourierTransformCLM μ (hai.toL1 a) χ *
          Lp.fourierTransformCLM μ (hai.groupInvolution.toL1 (groupInvolution a)) χ at h1
      rw [Lp.fourierTransformCLM_apply, fourierTransform_congr_ae hae χ,
        Lp.fourierTransformCLM_toL1, Lp.fourierTransformCLM_toL1,
        Integrable.fourierTransformC0_apply, Integrable.fourierTransformC0_apply] at h1
      have hconj : fourierTransform μ (groupInvolution a) χ = star (fourierTransform μ a χ) := by
        rw [groupInvolution_def]
        exact fourierTransform_conj_inv μ a χ
      rw [h1, hconj, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hmeas : Measurable (fun χ ↦ ENNReal.ofReal (‖fourierTransform μ a χ‖ ^ 2)) :=
      ((continuous_fourierTransform hai).norm.pow 2).measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hmeas
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hrew : (fun χ : PontryaginDual G ↦
        (ENNReal.ofReal (‖fourierTransform μ a χ‖ ^ 2)).toReal • (χ x⁻¹ : ℂ)) =
        fun χ ↦ (χ x⁻¹ : ℂ) * fourierTransform μ (groupConvolution μ a (groupInvolution a)) χ := by
      funext χ
      rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, hft_auto χ, mul_comm]
    rw [hrew, ← integral_mul_integral_inv_eq μ haic hais x]
    simp_rw [integral_inv_autocorrMeasure μ hbc hbs]
    rw [groupConvolution_apply]
  rw [hconv_id hf₁c hf₁s hf₂c hf₂s, hconv_id hf₂c hf₂s hf₁c hf₁s]
  exact congrFun
    (groupConvolution_comm_of_hasCompactSupport
      (continuous_groupConvolution_of_hasCompactSupport hf₁c hf₁s hf₁c.groupInvolution)
      (hasCompactSupport_groupConvolution hf₁s hf₁s.groupInvolution)
      (continuous_groupConvolution_of_hasCompactSupport hf₂c hf₂s hf₂c.groupInvolution)
      (hasCompactSupport_groupConvolution hf₂s hf₂s.groupInvolution)) x

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [BorelSpace G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- Modulation of `f ∈ C_c(G, ℂ)` by a character `ψ` multiplies its autocorrelation `f ∗ f̃` by
`ψ`. -/
theorem groupConvolution_groupInvolution_mul_char (μ : Measure G) (f : G → ℂ) (ψ : PontryaginDual G)
    (x : G) :
    groupConvolution μ (fun g ↦ f g * (ψ g : ℂ)) (groupInvolution fun g ↦ f g * (ψ g : ℂ)) x =
      (ψ x : ℂ) * groupConvolution μ f (groupInvolution f) x := by
  simp only [groupConvolution_apply, groupInvolution_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  have h1 : star ((ψ (g⁻¹ * x)⁻¹ : Circle) : ℂ) = ((ψ (g⁻¹ * x) : Circle) : ℂ) := by
    rw [map_inv, Circle.coe_inv_eq_conj, RCLike.star_def, RCLike.conj_conj]
  have h2 : ((ψ g : Circle) : ℂ) * ((ψ (g⁻¹ * x) : Circle) : ℂ) = (ψ x : ℂ) := by
    rw [← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]
  change f g * (ψ g : ℂ) * star (f (g⁻¹ * x)⁻¹ * (ψ (g⁻¹ * x)⁻¹ : ℂ)) =
    (ψ x : ℂ) * (f g * star (f (g⁻¹ * x)⁻¹))
  rw [star_mul, h1]
  calc
    f g * (ψ g : ℂ) * ((ψ (g⁻¹ * x) : ℂ) * star (f (g⁻¹ * x)⁻¹))
        = ((ψ g : ℂ) * (ψ (g⁻¹ * x) : ℂ)) * (f g * star (f (g⁻¹ * x)⁻¹)) := by ring
    _ = (ψ x : ℂ) * (f g * star (f (g⁻¹ * x)⁻¹)) := by rw [h2]

omit [T2Space G] in
/-- **Modulation equivariance of `autocorrMeasure`**: modulating `f` by `ψ : PontryaginDual G`
translates `autocorrMeasure μ f` by `· * ψ⁻¹`. -/
theorem autocorrMeasure_mul_char (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) (ψ : PontryaginDual G) :
    (autocorrMeasure μ
        (hfc.mul (continuous_subtypeVal.comp (map_continuous ψ)))
        hfs.mul_right).toMeasure =
      (autocorrMeasure μ hfc hfs).toMeasure.map (fun χ ↦ χ * ψ⁻¹) := by
  let fψ : G → ℂ := fun g ↦ f g * (ψ g : ℂ)
  have hfψc : Continuous fψ := hfc.mul (continuous_subtypeVal.comp (map_continuous ψ))
  have hfψs : HasCompactSupport fψ := hfs.mul_right
  have _ : (autocorrMeasure μ hfψc hfψs).toMeasure.InnerRegular :=
    autocorrMeasure_innerRegular μ hfψc hfψs
  have _ : (autocorrMeasure μ hfc hfs).toMeasure.InnerRegular :=
    autocorrMeasure_innerRegular μ hfc hfs
  let shift : PontryaginDual G → PontryaginDual G := fun χ ↦ χ * ψ⁻¹
  have hshift_cont : Continuous shift := continuous_id.mul continuous_const
  have _ : IsFiniteMeasure ((autocorrMeasure μ hfc hfs).toMeasure.map shift) :=
    Measure.isFiniteMeasure_map _ _
  have _ : ((autocorrMeasure μ hfc hfs).toMeasure.map shift).InnerRegular :=
    Measure.InnerRegular.map_of_continuous hshift_cont
  refine ext_of_forall_integral_inv_eq_of_innerRegular fun x ↦ ?_
  rw [integral_inv_autocorrMeasure μ hfψc hfψs x, groupConvolution_groupInvolution_mul_char]
  change (ψ x : ℂ) * groupConvolution μ f (groupInvolution f) x =
    ∫ χ, (χ x⁻¹ : ℂ) ∂(autocorrMeasure μ hfc hfs).toMeasure.map shift
  rw [integral_map hshift_cont.aemeasurable
    (TauCeti.PontryaginDual.continuous_coe_eval_const x⁻¹).aestronglyMeasurable]
  have hrew : (fun χ : PontryaginDual G ↦ ((shift χ x⁻¹ : Circle) : ℂ)) =
      fun χ ↦ (ψ x : ℂ) * (χ x⁻¹ : ℂ) := by
    funext χ
    have h1 : (χ * ψ⁻¹) x⁻¹ = ψ x * χ x⁻¹ := by
      rw [PontryaginDual.mul_apply, mul_comm]
      congr 1
      change (ψ x⁻¹)⁻¹ = ψ x
      rw [map_inv, inv_inv]
    simp only [shift, h1, Circle.coe_mul]
  rw [hrew, integral_const_mul, integral_inv_autocorrMeasure μ hfc hfs x]

end AutocorrMeasure

/-! ### Section 3: Construction and properties of the Plancherel measure -/

section PlancherelConstruction

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

omit [T2Space G] [MeasurableSpace (PontryaginDual G)]
  [BorelSpace (PontryaginDual G)] in
/-- Auxiliary lemma: for any character `χ₀ : PontryaginDual G`, there exists a continuous compactly
supported function `f : G → ℂ` with `fourierTransform μ f χ₀ = 1`. -/
private theorem exists_continuous_hasCompactSupport_fourierTransform_eq_one
    (μ : Measure G) [μ.IsHaarMeasure] (χ₀ : PontryaginDual G) :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ fourierTransform μ f χ₀ = 1 := by
  obtain ⟨φ, -, -, hφ_int1⟩ := TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ
    (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
  let f : G → ℂ := fun g ↦ (φ g : ℂ) * star (χ₀ g : ℂ)
  have hfc : Continuous f :=
    (Complex.continuous_ofReal.comp φ.continuous).mul
      (continuous_star.comp (continuous_subtypeVal.comp (map_continuous χ₀)))
  have hfs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun g hg ↦
      subset_tsupport (φ : G → ℝ) fun h0 ↦ hg (by simp [f, h0])
  refine ⟨f, hfc, hfs, ?_⟩
  rw [fourierTransform_def]
  have hintegrand : (fun g ↦ f g * (χ₀ g : ℂ)) = fun g ↦ (φ g : ℂ) := by
    funext g
    dsimp only [f]
    have hunit : star (χ₀ g : ℂ) * (χ₀ g : ℂ) = 1 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num
    rw [mul_assoc, hunit, mul_one]
  have hreal : (∫ g, (φ g : ℂ) ∂μ) = ((∫ g, φ g ∂μ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
  rw [hintegrand, hreal, hφ_int1, Complex.ofReal_one]

/-- A finite family of continuous compactly supported functions on `G` whose squared Fourier
transforms sum to a strictly positive function on a compact set `K ⊆ PontryaginDual G`. -/
private structure DualCover (μ : Measure G) (K : Set (PontryaginDual G)) where
  n : ℕ
  fn : Fin n → G → ℂ
  cont : ∀ i, Continuous (fn i)
  supp : ∀ i, HasCompactSupport (fn i)
  pos : ∀ χ ∈ K, 0 < ∑ i : Fin n, ‖fourierTransform μ (fn i) χ‖ ^ 2

omit [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- Every compact subset of `PontryaginDual G` admits a `DualCover`. -/
private theorem exists_dualCover (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {K : Set (PontryaginDual G)} (hK : IsCompact K) :
    Nonempty (DualCover μ K) := by
  have hpt : ∀ χ : PontryaginDual G, ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
      0 < ‖fourierTransform μ f χ‖ ^ 2 := fun χ ↦ by
    obtain ⟨f, hfc, hfs, h1⟩ := exists_continuous_hasCompactSupport_fourierTransform_eq_one μ χ
    exact ⟨f, hfc, hfs, by rw [h1]; norm_num⟩
  choose f hfc hfs hfpos using hpt
  let U : PontryaginDual G → Set (PontryaginDual G) :=
    fun γ ↦ {χ | 0 < ‖fourierTransform μ (f γ) χ‖ ^ 2}
  have hU_open : ∀ γ, IsOpen (U γ) := fun γ ↦
    isOpen_lt continuous_const
      ((continuous_fourierTransform ((hfc γ).integrable_of_hasCompactSupport (hfs γ))).norm.pow 2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open fun χ _ ↦ Set.mem_iUnion.mpr ⟨χ, hfpos χ⟩
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  refine ⟨⟨t.card, fun i ↦ f (e i).val, fun i ↦ hfc (e i).val,
    fun i ↦ hfs (e i).val, fun χ hχ ↦ ?_⟩⟩
  obtain ⟨γ, hγt, hχU⟩ := Set.mem_iUnion₂.mp (ht hχ)
  let i₀ : Fin t.card := e.symm ⟨γ, hγt⟩
  have hpos₀ : 0 < ‖fourierTransform μ (f (e i₀).val) χ‖ ^ 2 := by
    have heq : (e i₀).val = γ := congrArg Subtype.val (e.apply_symm_apply ⟨γ, hγt⟩)
    rwa [heq]
  exact lt_of_lt_of_le hpos₀ <| Finset.single_le_sum (f := fun i : Fin t.card ↦
    ‖fourierTransform μ (f (e i).val) χ‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)

/-- Total squared Fourier weight `W(χ) = ∑ i, ‖f̂_i(χ)‖²` of a `DualCover`. -/
private def DualCover.weight {μ : Measure G} {K : Set (PontryaginDual G)}
    (C : DualCover μ K) (χ : PontryaginDual G) : ℝ :=
  ∑ i : Fin C.n, ‖fourierTransform μ (C.fn i) χ‖ ^ 2

/-- Sum of autocorrelation measures `∑ i, autocorrMeasure μ (C.fn i)` of a `DualCover`. -/
private def DualCover.measure {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {K : Set (PontryaginDual G)} (C : DualCover μ K) : Measure (PontryaginDual G) :=
  ∑ i : Fin C.n, (autocorrMeasure μ (C.cont i) (C.supp i)).toMeasure

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [BorelSpace G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private theorem DualCover.weight_nonneg {μ : Measure G} {K : Set (PontryaginDual G)}
    (C : DualCover μ K) (χ : PontryaginDual G) : 0 ≤ C.weight χ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace (PontryaginDual G)]
  [BorelSpace (PontryaginDual G)] in
private theorem DualCover.continuous_weight {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {K : Set (PontryaginDual G)} (C : DualCover μ K) : Continuous C.weight :=
  continuous_finsetSum _ fun i _ ↦
    (continuous_fourierTransform ((C.cont i).integrable_of_hasCompactSupport (C.supp i))).norm.pow 2

omit [T2Space G] in
private theorem DualCover.isFiniteMeasure {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {K : Set (PontryaginDual G)} (C : DualCover μ K) : IsFiniteMeasure C.measure := by
  dsimp only [DualCover.measure]
  infer_instance

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace (PontryaginDual G)]
  [BorelSpace (PontryaginDual G)] in
/-- For any continuous compactly supported function `ψ : PontryaginDual G → ℝ` whose support lies
in `K`, the ratio `ψ / C.weight` is continuous. -/
private theorem DualCover.continuous_div_weight {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {K : Set (PontryaginDual G)} (C : DualCover μ K)
    {ψ : PontryaginDual G → ℝ} (hψc : Continuous ψ) (hψK : tsupport ψ ⊆ K) :
    Continuous (fun χ ↦ ψ χ / C.weight χ) := by
  rw [continuous_iff_continuousAt]
  intro χ
  by_cases hχ : χ ∈ tsupport ψ
  · exact hψc.continuousAt.div C.continuous_weight.continuousAt (C.pos χ (hψK hχ)).ne'
  · have hU : (tsupport ψ)ᶜ ∈ 𝓝 χ := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hχ
    have heq : (fun γ ↦ ψ γ / C.weight γ) =ᶠ[𝓝 χ] 0 := by
      filter_upwards [hU] with γ hγ
      simp [image_eq_zero_of_notMem_tsupport hγ]
    exact (continuousAt_const : ContinuousAt (0 : PontryaginDual G → ℝ) χ).congr heq.symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [BorelSpace G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private theorem DualCover.hasCompactSupport_div_weight {μ : Measure G}
    {K : Set (PontryaginDual G)} (C : DualCover μ K)
    {ψ : PontryaginDual G → ℝ} (hψs : HasCompactSupport ψ) :
    HasCompactSupport (fun χ ↦ ψ χ / C.weight χ) :=
  HasCompactSupport.of_support_subset_isCompact hψs fun χ hχ ↦
    subset_tsupport ψ fun h0 ↦ hχ (by simp [h0])

/-- Auxiliary helper: evaluation of a finite sum of measures on a set. -/
private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (A : Set α) : (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp [ih]

/-- Auxiliary lemma: `C₁.measure` weighted by `C₂.weight` equals `C₂.measure` weighted by
`C₁.weight`. -/
private theorem DualCover.withDensity_weight_comm {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {K₁ K₂ : Set (PontryaginDual G)} (C₁ : DualCover μ K₁) (C₂ : DualCover μ K₂) :
    C₂.measure.withDensity (fun χ ↦ ENNReal.ofReal (C₁.weight χ)) =
      C₁.measure.withDensity (fun χ ↦ ENNReal.ofReal (C₂.weight χ)) := by
  have hsum_meas : ∀ {n : ℕ} (m : Fin n → Measure (PontryaginDual G))
      (w : PontryaginDual G → ℝ≥0∞),
      (∑ i : Fin n, m i).withDensity w = ∑ i : Fin n, (m i).withDensity w := fun m w ↦ by
    ext s hs
    rw [withDensity_apply _ hs, measure_finset_sum_apply]
    have h1 : (∑ i : Fin _, m i).restrict s = ∑ i : Fin _, (m i).restrict s := by
      ext t ht
      rw [Measure.restrict_apply ht, measure_finset_sum_apply, measure_finset_sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ (Measure.restrict_apply ht).symm
    rw [h1, lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun i _ ↦ (withDensity_apply w hs).symm
  have hsum_dens : ∀ {n : ℕ} (ν : Measure (PontryaginDual G))
      (w : Fin n → PontryaginDual G → ℝ≥0∞), (∀ i, Measurable (w i)) →
      ν.withDensity (fun χ ↦ ∑ i : Fin n, w i χ) = ∑ i : Fin n, ν.withDensity (w i) := by
    intro n ν w hw
    ext s hs
    rw [withDensity_apply _ hs, measure_finset_sum_apply,
      lintegral_finsetSum Finset.univ fun i _ ↦ hw i]
    exact Finset.sum_congr rfl fun i _ ↦ (withDensity_apply (w i) hs).symm
  have hofReal_sum : ∀ {K : Set (PontryaginDual G)} (C : DualCover μ K),
      (fun χ ↦ ENNReal.ofReal (C.weight χ)) =
        fun χ ↦ ∑ i : Fin C.n, ENNReal.ofReal (‖fourierTransform μ (C.fn i) χ‖ ^ 2) := fun C ↦
    funext fun _ ↦ ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _
  have hmeas_term : ∀ {K : Set (PontryaginDual G)} (C : DualCover μ K) (i : Fin C.n),
      Measurable (fun χ ↦ ENNReal.ofReal (‖fourierTransform μ (C.fn i) χ‖ ^ 2)) := fun C i ↦
    ((continuous_fourierTransform
      ((C.cont i).integrable_of_hasCompactSupport (C.supp i))).norm.pow 2).measurable.ennreal_ofReal
  calc
    C₂.measure.withDensity (fun χ ↦ ENNReal.ofReal (C₁.weight χ))
        = ∑ j : Fin C₂.n, (autocorrMeasure μ (C₂.cont j) (C₂.supp j)).toMeasure.withDensity
            (fun χ ↦ ∑ i : Fin C₁.n, ENNReal.ofReal (‖fourierTransform μ (C₁.fn i) χ‖ ^ 2)) := by
          rw [DualCover.measure, hofReal_sum C₁, hsum_meas]
    _ = ∑ j : Fin C₂.n, ∑ i : Fin C₁.n,
          (autocorrMeasure μ (C₂.cont j) (C₂.supp j)).toMeasure.withDensity
            (fun χ ↦ ENNReal.ofReal (‖fourierTransform μ (C₁.fn i) χ‖ ^ 2)) :=
          Finset.sum_congr rfl fun j _ ↦ hsum_dens _ _ (hmeas_term C₁)
    _ = ∑ i : Fin C₁.n, ∑ j : Fin C₂.n,
          (autocorrMeasure μ (C₁.cont i) (C₁.supp i)).toMeasure.withDensity
            (fun χ ↦ ENNReal.ofReal (‖fourierTransform μ (C₂.fn j) χ‖ ^ 2)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            withDensity_autocorrMeasure_comm μ (C₁.cont i) (C₁.supp i) (C₂.cont j) (C₂.supp j)
    _ = ∑ i : Fin C₁.n, (autocorrMeasure μ (C₁.cont i) (C₁.supp i)).toMeasure.withDensity
          (fun χ ↦ ∑ j : Fin C₂.n, ENNReal.ofReal (‖fourierTransform μ (C₂.fn j) χ‖ ^ 2)) :=
          Finset.sum_congr rfl fun i _ ↦ (hsum_dens _ _ (hmeas_term C₂)).symm
    _ = C₁.measure.withDensity (fun χ ↦ ENNReal.ofReal (C₂.weight χ)) := by
          rw [DualCover.measure, hofReal_sum C₂, hsum_meas]

/-- **Cover independence**: for any `ψ : C_c(PontryaginDual G, ℝ)` and any two covers `C₁, C₂` of
compact sets containing `tsupport ψ`, the defining integrals coincide. -/
private theorem DualCover.integral_div_weight_eq {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {K₁ K₂ : Set (PontryaginDual G)} (C₁ : DualCover μ K₁) (C₂ : DualCover μ K₂)
    {ψ : PontryaginDual G → ℝ} (hψK₁ : tsupport ψ ⊆ K₁) (hψK₂ : tsupport ψ ⊆ K₂) :
    ∫ χ, ψ χ / C₁.weight χ ∂C₁.measure = ∫ χ, ψ χ / C₂.weight χ ∂C₂.measure := by
  have hstep : ∀ {K K' : Set (PontryaginDual G)} (A : DualCover μ K) (B : DualCover μ K'),
      tsupport ψ ⊆ K' →
      ∫ χ, ψ χ / (A.weight χ * B.weight χ) ∂
          A.measure.withDensity (fun χ ↦ ENNReal.ofReal (B.weight χ)) =
        ∫ χ, ψ χ / A.weight χ ∂A.measure := fun A B hψK' ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul B.continuous_weight.measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    change (ENNReal.ofReal (B.weight χ)).toReal • (ψ χ / (A.weight χ * B.weight χ)) =
      ψ χ / A.weight χ
    rw [ENNReal.toReal_ofReal (B.weight_nonneg χ), smul_eq_mul]
    by_cases hχ : χ ∈ tsupport ψ
    · have hpos : B.weight χ ≠ 0 := (B.pos χ (hψK' hχ)).ne'
      field_simp [hpos]
    · simp [image_eq_zero_of_notMem_tsupport hχ]
  have h1 := hstep C₁ C₂ hψK₂
  have h2 := hstep C₂ C₁ hψK₁
  have hcomm_integrand : (fun χ ↦ ψ χ / (C₁.weight χ * C₂.weight χ)) =
      fun χ ↦ ψ χ / (C₂.weight χ * C₁.weight χ) := funext fun χ ↦ by rw [mul_comm]
  rw [← h1, ← h2, C₁.withDensity_weight_comm C₂, hcomm_integrand]

/-- The positive linear functional `C_c(PontryaginDual G, ℝ) →ₚ[ℝ] ℝ` defining the Plancherel
measure dual to the regular Haar measure `μ` on `G`. -/
def plancherelFunctional (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    C_c(PontryaginDual G, ℝ) →ₚ[ℝ] ℝ where
  toFun ψ :=
    let C := Classical.choice (exists_dualCover μ ψ.hasCompactSupport)
    ∫ χ, ψ χ / C.weight χ ∂C.measure
  map_add' ψ₁ ψ₂ := by
    let C := Classical.choice (exists_dualCover μ
      (ψ₁.hasCompactSupport.union ψ₂.hasCompactSupport))
    have h12 : tsupport ((ψ₁ + ψ₂ : C_c(PontryaginDual G, ℝ)) : PontryaginDual G → ℝ) ⊆
        tsupport (ψ₁ : PontryaginDual G → ℝ) ∪ tsupport (ψ₂ : PontryaginDual G → ℝ) := by
      change tsupport (fun χ ↦ ψ₁ χ + ψ₂ χ) ⊆ _
      exact tsupport_add (ψ₁ : PontryaginDual G → ℝ) (ψ₂ : PontryaginDual G → ℝ)
    have _ : IsFiniteMeasure C.measure := C.isFiniteMeasure
    dsimp only
    rw [DualCover.integral_div_weight_eq (Classical.choice _) C Subset.rfl h12,
      DualCover.integral_div_weight_eq (Classical.choice _) C Subset.rfl subset_union_left,
      DualCover.integral_div_weight_eq (Classical.choice _) C Subset.rfl subset_union_right]
    have hi₁ : Integrable (fun χ ↦ ψ₁ χ / C.weight χ) C.measure :=
      (C.continuous_div_weight ψ₁.continuous subset_union_left).integrable_of_hasCompactSupport
        (C.hasCompactSupport_div_weight ψ₁.hasCompactSupport)
    have hi₂ : Integrable (fun χ ↦ ψ₂ χ / C.weight χ) C.measure :=
      (C.continuous_div_weight ψ₂.continuous subset_union_right).integrable_of_hasCompactSupport
        (C.hasCompactSupport_div_weight ψ₂.hasCompactSupport)
    rw [← integral_add hi₁ hi₂]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    simp [add_div]
  map_smul' r ψ := by
    let C := Classical.choice (exists_dualCover μ ψ.hasCompactSupport)
    have hr : tsupport ((r • ψ : C_c(PontryaginDual G, ℝ)) : PontryaginDual G → ℝ) ⊆
        tsupport (ψ : PontryaginDual G → ℝ) := by
      change tsupport (fun χ ↦ r • ψ χ) ⊆ _
      exact tsupport_smul_subset_right (fun _ : PontryaginDual G ↦ r) (ψ : PontryaginDual G → ℝ)
    dsimp only [RingHom.id_apply, smul_eq_mul]
    rw [DualCover.integral_div_weight_eq (Classical.choice _) C Subset.rfl hr,
      DualCover.integral_div_weight_eq (Classical.choice _) C Subset.rfl Subset.rfl,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    simp [mul_div_assoc]
  monotone' ψ₁ ψ₂ hle := by
    let C := Classical.choice (exists_dualCover μ
      (ψ₁.hasCompactSupport.union ψ₂.hasCompactSupport))
    have _ : IsFiniteMeasure C.measure := C.isFiniteMeasure
    dsimp only
    rw [DualCover.integral_div_weight_eq (Classical.choice _) C Subset.rfl subset_union_left,
      DualCover.integral_div_weight_eq (Classical.choice _) C Subset.rfl subset_union_right]
    have hi₁ : Integrable (fun χ ↦ ψ₁ χ / C.weight χ) C.measure :=
      (C.continuous_div_weight ψ₁.continuous subset_union_left).integrable_of_hasCompactSupport
        (C.hasCompactSupport_div_weight ψ₁.hasCompactSupport)
    have hi₂ : Integrable (fun χ ↦ ψ₂ χ / C.weight χ) C.measure :=
      (C.continuous_div_weight ψ₂.continuous subset_union_right).integrable_of_hasCompactSupport
        (C.hasCompactSupport_div_weight ψ₂.hasCompactSupport)
    exact integral_mono hi₁ hi₂ fun χ ↦ div_le_div_of_nonneg_right (hle χ) (C.weight_nonneg χ)

/-- Evaluation formula for `plancherelFunctional μ` using any finite cover of `tsupport ψ`. -/
private theorem plancherelFunctional_eq_of_cover (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {K : Set (PontryaginDual G)} (C : DualCover μ K) (ψ : C_c(PontryaginDual G, ℝ))
    (hψK : tsupport (ψ : PontryaginDual G → ℝ) ⊆ K) :
    plancherelFunctional μ ψ = ∫ χ, ψ χ / C.weight χ ∂C.measure :=
  DualCover.integral_div_weight_eq (Classical.choice _) C Subset.rfl hψK

/-- The **Plancherel measure** on `PontryaginDual G` dual to a regular Haar measure `μ` on `G`,
constructed via the Riesz–Markov–Kakutani representation theorem applied to
`plancherelFunctional μ`. -/
@[expose]
def plancherelMeasure (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    Measure (PontryaginDual G) :=
  RealRMK.rieszMeasure (plancherelFunctional μ)

/-- `plancherelMeasure μ` is a regular Borel measure on `PontryaginDual G`. -/
instance plancherelMeasure_regular (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    (plancherelMeasure μ).Regular :=
  RealRMK.regular_rieszMeasure (plancherelFunctional μ)

/-- Integration of `ψ : C_c(PontryaginDual G, ℝ)` against `plancherelMeasure μ` equals
`plancherelFunctional μ ψ`. -/
@[simp, grind =]
theorem integral_plancherelMeasure (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ψ : C_c(PontryaginDual G, ℝ)) :
    ∫ χ, ψ χ ∂(plancherelMeasure μ) = plancherelFunctional μ ψ :=
  RealRMK.integral_rieszMeasure (plancherelFunctional μ) ψ

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- Auxiliary helper: any set on which `‖f̂‖²` is bounded below by a positive constant is
contained in a compact set, whenever `f ∈ L¹(μ)`. -/
private theorem exists_isCompact_superset_of_fourierTransform_sq_ge
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfi : Integrable f μ) {r : ℝ} (hr : 0 < r) :
    ∃ K : Set (PontryaginDual G), IsCompact K ∧
      ∀ χ, r ≤ ‖fourierTransform μ f χ‖ ^ 2 → χ ∈ K := by
  have hev : ∀ᶠ χ in cocompact (PontryaginDual G),
      ‖fourierTransform μ f χ‖ < Real.sqrt r := by
    simpa [dist_zero_right] using
      (Metric.tendsto_nhds.mp hfi.tendsto_cocompact_fourierTransform)
        (Real.sqrt r) (Real.sqrt_pos.mpr hr)
  obtain ⟨K, hKc, hKsub⟩ := mem_cocompact.mp hev
  refine ⟨K, hKc, fun χ hχ ↦ ?_⟩
  by_contra hnotK
  have hsq : ‖fourierTransform μ f χ‖ ^ 2 < r := by
    have hsq1 : ‖fourierTransform μ f χ‖ ^ 2 < (Real.sqrt r) ^ 2 :=
      pow_lt_pow_left₀ (hKsub hnotK) (norm_nonneg _) (by norm_num)
    rwa [Real.sq_sqrt hr.le] at hsq1
  exact not_lt_of_ge hχ hsq

/-- **Radon–Nikodym identity for `plancherelMeasure μ`**: for every continuous compactly supported
`f : G → ℂ`, weighting `plancherelMeasure μ` by `‖fourierTransform μ f‖²` yields
`autocorrMeasure μ hfc hfs`. -/
theorem withDensity_plancherelMeasure_eq_autocorrMeasure (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    (plancherelMeasure μ).withDensity (fun χ ↦ ENNReal.ofReal (‖fourierTransform μ f χ‖ ^ 2)) =
      (autocorrMeasure μ hfc hfs).toMeasure := by
  have hfi : Integrable f μ := hfc.integrable_of_hasCompactSupport hfs
  have hwc : Continuous (fun χ ↦ ‖fourierTransform μ f χ‖ ^ 2) :=
    (continuous_fourierTransform hfi).norm.pow 2
  have hwm : Measurable (fun χ ↦ ENNReal.ofReal (‖fourierTransform μ f χ‖ ^ 2)) :=
    hwc.measurable.ennreal_ofReal
  let ν₁ : Measure (PontryaginDual G) :=
    (plancherelMeasure μ).withDensity (fun χ ↦ ENNReal.ofReal (‖fourierTransform μ f χ‖ ^ 2))
  let ν₂ : Measure (PontryaginDual G) := (autocorrMeasure μ hfc hfs).toMeasure
  have h_int_eq : ∀ ψ : C_c(PontryaginDual G, ℝ), ∫ χ, ψ χ ∂ν₁ = ∫ χ, ψ χ ∂ν₂ := by
    intro ψ
    let ψw : C_c(PontryaginDual G, ℝ) :=
      ⟨⟨fun χ ↦ ‖fourierTransform μ f χ‖ ^ 2 * ψ χ, hwc.mul ψ.continuous⟩,
        ψ.hasCompactSupport.mul_left⟩
    rw [integral_withDensity_eq_integral_toReal_smul hwm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hstep1 : ∫ χ, (ENNReal.ofReal (‖fourierTransform μ f χ‖ ^ 2)).toReal • ψ χ ∂
        (plancherelMeasure μ) = ∫ χ, ψw χ ∂(plancherelMeasure μ) :=
      integral_congr_ae (.of_forall fun χ ↦ by
        change (ENNReal.ofReal (‖fourierTransform μ f χ‖ ^ 2)).toReal •
          (ψ : PontryaginDual G → ℝ) χ = ψw χ
        rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]; rfl)
    rw [hstep1, integral_plancherelMeasure]
    let C := Classical.choice (exists_dualCover μ ψ.hasCompactSupport)
    rw [plancherelFunctional_eq_of_cover μ C ψw tsupport_mul_subset_right]
    have hCf : C.measure.withDensity (fun χ ↦ ENNReal.ofReal (‖fourierTransform μ f χ‖ ^ 2)) =
        ν₂.withDensity (fun χ ↦ ENNReal.ofReal (C.weight χ)) := by
      let Cf : DualCover μ ∅ := ⟨1, fun _ ↦ f, fun _ ↦ hfc, fun _ ↦ hfs, fun _ h ↦ h.elim⟩
      have h1 : Cf.weight = fun χ ↦ ‖fourierTransform μ f χ‖ ^ 2 :=
        funext fun χ ↦ by simp [DualCover.weight, Cf]
      have h2 : Cf.measure = ν₂ := by simp [DualCover.measure, Cf, ν₂]
      simpa [h1, h2] using Cf.withDensity_weight_comm C
    calc
      ∫ χ, ψw χ / C.weight χ ∂C.measure
          = ∫ χ, (ENNReal.ofReal (‖fourierTransform μ f χ‖ ^ 2)).toReal •
              (ψ χ / C.weight χ) ∂C.measure :=
            integral_congr_ae (.of_forall fun χ ↦ by
              change ‖fourierTransform μ f χ‖ ^ 2 * ψ χ / C.weight χ =
                (ENNReal.ofReal (‖fourierTransform μ f χ‖ ^ 2)).toReal • (ψ χ / C.weight χ)
              rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_div_assoc])
      _ = ∫ χ, ψ χ / C.weight χ ∂
            C.measure.withDensity (fun χ ↦ ENNReal.ofReal (‖fourierTransform μ f χ‖ ^ 2)) :=
            (integral_withDensity_eq_integral_toReal_smul hwm
              (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _).symm
      _ = ∫ χ, ψ χ / C.weight χ ∂ν₂.withDensity (fun χ ↦ ENNReal.ofReal (C.weight χ)) := by
            rw [hCf]
      _ = ∫ χ, (ENNReal.ofReal (C.weight χ)).toReal • (ψ χ / C.weight χ) ∂ν₂ :=
            integral_withDensity_eq_integral_toReal_smul
              C.continuous_weight.measurable.ennreal_ofReal
              (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _
      _ = ∫ χ, ψ χ ∂ν₂ :=
            integral_congr_ae (.of_forall fun χ ↦ by
              change (ENNReal.ofReal (C.weight χ)).toReal • (ψ χ / C.weight χ) = ψ χ
              rw [ENNReal.toReal_ofReal (C.weight_nonneg χ), smul_eq_mul]
              by_cases hχ : χ ∈ tsupport (ψ : PontryaginDual G → ℝ)
              · exact mul_div_cancel₀ _ (C.pos χ hχ).ne'
              · simp [image_eq_zero_of_notMem_tsupport hχ])
  have hν₁_fin_comp : IsFiniteMeasureOnCompacts ν₁ := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [withDensity_apply _ hK.isClosed.measurableSet]
    have hle : ∫⁻ χ in K, ENNReal.ofReal (‖fourierTransform μ f χ‖ ^ 2) ∂plancherelMeasure μ ≤
        ∫⁻ _ in K, ENNReal.ofReal ((∫ g, ‖f g‖ ∂μ) ^ 2) ∂plancherelMeasure μ :=
      setLIntegral_mono' hK.isClosed.measurableSet fun χ _ ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
          (norm_fourierTransform_le μ f χ) 2)
    refine hle.trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  let U : ℕ → Set (PontryaginDual G) := fun n ↦ {χ | ((n : ℝ) + 1)⁻¹ ≤ ‖fourierTransform μ f χ‖ ^ 2}
  have hU_comp : ∀ n, IsCompact (U n) := fun n ↦ by
    obtain ⟨K, hKc, hKsub⟩ :=
      exists_isCompact_superset_of_fourierTransform_sq_ge μ hfi (r := ((n : ℝ) + 1)⁻¹)
        (by positivity)
    exact hKc.of_isClosed_subset (isClosed_le continuous_const hwc) hKsub
  let B : ℕ → Set (PontryaginDual G) := Set.accumulate U
  have hB_comp : ∀ n, IsCompact (B n) := fun n ↦
    (Set.finite_le_nat n).isCompact_biUnion fun k _ ↦ hU_comp k
  have hB_mono : Monotone B := Set.monotone_accumulate
  have hν₁_eq_iUnion : ∀ A : Set (PontryaginDual G), MeasurableSet A →
      ν₁ A = ν₁ (⋃ n, A ∩ B n) := fun A hA ↦ by
    have hm : MeasurableSet (A ∩ ⋃ n, B n) :=
      hA.inter (MeasurableSet.iUnion fun n ↦ (hB_comp n).isClosed.measurableSet)
    rw [← Set.inter_iUnion, withDensity_apply _ hA, withDensity_apply _ hm,
      ← lintegral_indicator hA, ← lintegral_indicator hm]
    refine lintegral_congr fun χ ↦ ?_
    by_cases hχA : χ ∈ A
    · by_cases hχB : χ ∈ ⋃ n, B n
      · simp [hχA, hχB]
      · have hw0 : ‖fourierTransform μ f χ‖ ^ 2 = 0 := by
          by_contra hne
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne))
          have hmem : χ ∈ U n := by
            change ((n : ℝ) + 1)⁻¹ ≤ ‖fourierTransform μ f χ‖ ^ 2
            simpa [one_div] using hn.le
          exact hχB (Set.mem_iUnion.mpr ⟨n, Set.subset_accumulate hmem⟩)
        rw [Set.indicator_of_mem hχA, Set.indicator_of_notMem (by simp [hχB]), hw0,
          ENNReal.ofReal_zero]
    · simp [hχA]
  have hν₁_fin : IsFiniteMeasure ν₁ := by
    have hle : ∀ K : Set (PontryaginDual G), IsCompact K → ν₁ K ≤ ν₂ Set.univ := fun K hK ↦ by
      obtain ⟨φ, hφ1, hφs, -, hφ01⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
      let ψ : C_c(PontryaginDual G, ℝ) := ⟨φ, hφs⟩
      have hK_le : ν₁.real K ≤ ∫ χ, ψ χ ∂ν₁ := by
        have hind : Integrable (K.indicator fun _ : PontryaginDual G ↦ (1 : ℝ)) ν₁ :=
          (integrableOn_const (C := (1 : ℝ)) (hs := hK.measure_lt_top.ne)).integrable_indicator
            hK.isClosed.measurableSet
        rw [← integral_indicator_one hK.isClosed.measurableSet]
        refine integral_mono hind
          (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport) fun χ ↦ ?_
        by_cases hχ : χ ∈ K
        · have h1 : ψ χ = 1 := hφ1 hχ
          simp [hχ, h1]
        · have h0 : 0 ≤ ψ χ := (hφ01 χ).1
          simp [hχ, h0]
      have hψ_le : ∫ χ, ψ χ ∂ν₂ ≤ ν₂.real Set.univ := by
        have hconst : ∫ _ : PontryaginDual G, (1 : ℝ) ∂ν₂ = ν₂.real Set.univ := by simp
        rw [← hconst]
        exact integral_mono (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)
          (integrable_const 1) fun χ ↦ (hφ01 χ).2
      have hreal : ν₁.real K ≤ ν₂.real Set.univ := hK_le.trans ((h_int_eq ψ).le.trans hψ_le)
      rwa [Measure.real, Measure.real,
        ENNReal.toReal_le_toReal hK.measure_lt_top.ne (measure_ne_top ν₂ Set.univ)] at hreal
    refine ⟨?_⟩
    rw [hν₁_eq_iUnion Set.univ MeasurableSet.univ, (monotone_const.inter hB_mono).measure_iUnion]
    exact (iSup_le fun n ↦ by rw [Set.univ_inter]; exact hle (B n) (hB_comp n)).trans_lt
      (measure_lt_top ν₂ Set.univ)
  have hν₁_inner : ν₁.InnerRegular := by
    refine ⟨fun A hA r hr ↦ ?_⟩
    rw [hν₁_eq_iUnion A hA, (monotone_const.inter hB_mono).measure_iUnion] at hr
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hr
    have h_ac : ν₁.restrict (B n) ≪ (plancherelMeasure μ).restrict (B n) := by
      rw [restrict_withDensity (hB_comp n).isClosed.measurableSet]
      exact withDensity_absolutelyContinuous _ _
    have _ : IsFiniteMeasure ((plancherelMeasure μ).restrict (B n)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using (hB_comp n).measure_lt_top⟩
    have _ : ((plancherelMeasure μ).restrict (B n)).InnerRegular := inferInstance
    have _ : (ν₁.restrict (B n)).InnerRegular := h_ac.innerRegular
    have hr' : r < ν₁.restrict (B n) A := by rwa [Measure.restrict_apply hA]
    obtain ⟨K, hKA, hKc, hrK⟩ := hA.exists_lt_isCompact hr'
    exact ⟨K, hKA, hKc, hrK.trans_le (Measure.restrict_apply_le _ _)⟩
  have hreg_of_inner : ∀ {ν : Measure (PontryaginDual G)} [IsFiniteMeasure ν] [ν.InnerRegular],
      ν.Regular := fun {ν} _ _ ↦ by
    have _ : ν.InnerRegularCompactLTTop := inferInstance
    have _ : ν.WeaklyRegular :=
      Measure.InnerRegular.innerRegularWRT_isClosed_isOpen.weaklyRegular_of_finite _
    exact ⟨fun U hU r hr ↦ MeasurableSet.exists_lt_isCompact hU.measurableSet hr⟩
  have _ : ν₁.Regular := hreg_of_inner
  have _ : ν₂.InnerRegular := autocorrMeasure_innerRegular μ hfc hfs
  have _ : ν₂.Regular := hreg_of_inner
  exact Measure.ext_of_integral_eq_on_compactlySupported h_int_eq

end PlancherelConstruction

/-! ### Section 4: Plancherel identity on `C_c(G, ℂ)` and Fourier inversion on `C_c ∗ C_c` -/

section PlancherelAndInversion

/-- Auxiliary polarization combination of four complex Bochner integrals. -/
private lemma integral_polar_comb {α : Type*} [MeasurableSpace α] {m : Measure α}
    {p q r s : α → ℂ} (hp : Integrable p m) (hq : Integrable q m)
    (hr : Integrable r m) (hs : Integrable s m) :
    (∫ a, p a ∂m) - (∫ a, q a ∂m) + Complex.I * (∫ a, r a ∂m) - Complex.I * (∫ a, s a ∂m) =
      ∫ a, (p a - q a + Complex.I * r a - Complex.I * s a) ∂m := by
  have hpq : Integrable (fun a ↦ p a - q a) m := hp.sub hq
  have hr' : Integrable (fun a ↦ Complex.I * r a) m := hr.const_mul Complex.I
  have hs' : Integrable (fun a ↦ Complex.I * s a) m := hs.const_mul Complex.I
  have hpqr : Integrable (fun a ↦ p a - q a + Complex.I * r a) m := hpq.add hr'
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hp hq,
    ← integral_add hpq hr', ← integral_sub hpqr hs']

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- For `f ∈ C_c(G, ℂ)`, `χ ↦ ‖fourierTransform μ f χ‖²` is integrable against
`plancherelMeasure μ`. -/
theorem integrable_norm_fourierTransform_sq_of_hasCompactSupport
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Integrable (fun χ ↦ ‖fourierTransform μ f χ‖ ^ 2) (plancherelMeasure μ) := by
  have hwc : Continuous (fun χ ↦ ‖fourierTransform μ f χ‖ ^ 2) :=
    (continuous_fourierTransform (hfc.integrable_of_hasCompactSupport hfs)).norm.pow 2
  refine ⟨hwc.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∫⁻ χ, ‖‖fourierTransform μ f χ‖ ^ 2‖ₑ ∂plancherelMeasure μ =
      (autocorrMeasure μ hfc hfs).toMeasure Set.univ := by
    rw [← withDensity_plancherelMeasure_eq_autocorrMeasure μ hfc hfs,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_congr fun χ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
  rw [heq]
  exact measure_lt_top _ Set.univ

/-- For `f ∈ C_c(G, ℂ)`, `fourierTransform μ f` belongs to
`L²(PontryaginDual G, plancherelMeasure μ)`. -/
theorem memLp_fourierTransform_two_of_hasCompactSupport
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    MemLp (fourierTransform μ f) 2 (plancherelMeasure μ) :=
  (memLp_two_iff_integrable_sq_norm
    (continuous_fourierTransform
      (hfc.integrable_of_hasCompactSupport hfs)).aestronglyMeasurable).mpr
    (integrable_norm_fourierTransform_sq_of_hasCompactSupport μ hfc hfs)

/-- **Plancherel identity on `C_c(G, ℂ)`**: `∫ χ, ‖f̂(χ)‖² dμ̂ = ∫ g, ‖f g‖² dμ`. -/
theorem integral_norm_sq_fourierTransform_of_hasCompactSupport
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ∫ χ, ‖fourierTransform μ f χ‖ ^ 2 ∂(plancherelMeasure μ) = ∫ g, ‖f g‖ ^ 2 ∂μ := by
  have hint := integrable_norm_fourierTransform_sq_of_hasCompactSupport μ hfc hfs
  rw [← autocorrMeasure_univ_real μ hfc hfs, Measure.real,
    ← withDensity_plancherelMeasure_eq_autocorrMeasure μ hfc hfs,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- **Fourier inversion for autocorrelations `f ∗ f̃`** (`f ∈ C_c(G, ℂ)`). -/
theorem groupConvolution_groupInvolution_eq_integral_plancherel
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) (x : G) :
    groupConvolution μ f (groupInvolution f) x =
      ∫ χ, (χ x⁻¹ : ℂ) * ((‖fourierTransform μ f χ‖ ^ 2 : ℝ) : ℂ) ∂(plancherelMeasure μ) := by
  have hwm : Measurable (fun χ ↦ ENNReal.ofReal (‖fourierTransform μ f χ‖ ^ 2)) :=
    ((continuous_fourierTransform
      (hfc.integrable_of_hasCompactSupport hfs)).norm.pow 2).measurable.ennreal_ofReal
  rw [← integral_inv_autocorrMeasure μ hfc hfs x,
    ← withDensity_plancherelMeasure_eq_autocorrMeasure μ hfc hfs,
    integral_withDensity_eq_integral_toReal_smul hwm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_)
  change (ENNReal.ofReal (‖fourierTransform μ f χ‖ ^ 2)).toReal • (χ x⁻¹ : ℂ) = _
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_comm]

omit [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- For `f₁, f₂ ∈ C_c(G, ℂ)`, the Fourier transform of `f₁ ∗ f₂` equals `f̂₁ · f̂₂` everywhere. -/
theorem fourierTransform_groupConvolution_of_hasCompactSupport
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f₁ f₂ : G → ℂ} (hf₁c : Continuous f₁) (hf₁s : HasCompactSupport f₁)
    (hf₂c : Continuous f₂) (hf₂s : HasCompactSupport f₂) (χ : PontryaginDual G) :
    fourierTransform μ (groupConvolution μ f₁ f₂) χ =
      fourierTransform μ f₁ χ * fourierTransform μ f₂ χ := by
  have hi₁ : Integrable f₁ μ := hf₁c.integrable_of_hasCompactSupport hf₁s
  have hi₂ : Integrable f₂ μ := hf₂c.integrable_of_hasCompactSupport hf₂s
  have h := DFunLike.congr_fun
    (Lp.fourierTransformCLM_convolutionL μ (hi₁.toL1 f₁) (hi₂.toL1 f₂)) χ
  change Lp.fourierTransformCLM μ
    (Lp.convolutionL μ 1 ENNReal.one_ne_top (hi₁.toL1 f₁) (hi₂.toL1 f₂)) χ =
    Lp.fourierTransformCLM μ (hi₁.toL1 f₁) χ * Lp.fourierTransformCLM μ (hi₂.toL1 f₂) χ at h
  rw [Lp.fourierTransformCLM_apply,
    fourierTransform_congr_ae (hi₁.convolutionL_toL1_ae_eq_groupConvolution hi₂) χ,
    Lp.fourierTransformCLM_toL1, Lp.fourierTransformCLM_toL1,
    Integrable.fourierTransformC0_apply, Integrable.fourierTransformC0_apply] at h
  exact h

/-- For `f₁, f₂ ∈ C_c(G, ℂ)`, `fourierTransform μ (groupConvolution μ f₁ f₂)` is integrable against
`plancherelMeasure μ`. -/
theorem integrable_fourierTransform_groupConvolution
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f₁ f₂ : G → ℂ} (hf₁c : Continuous f₁) (hf₁s : HasCompactSupport f₁)
    (hf₂c : Continuous f₂) (hf₂s : HasCompactSupport f₂) :
    Integrable (fourierTransform μ (groupConvolution μ f₁ f₂)) (plancherelMeasure μ) :=
  ((memLp_fourierTransform_two_of_hasCompactSupport μ hf₁c hf₁s).integrable_mul
    (memLp_fourierTransform_two_of_hasCompactSupport μ hf₂c hf₂s)).congr
    (.of_forall fun χ ↦
      (fourierTransform_groupConvolution_of_hasCompactSupport μ hf₁c hf₁s hf₂c hf₂s χ).symm)

/-- **Polarized Fourier inversion on `C_c ∗ C_c`**: for all `f₁, f₂ ∈ C_c(G, ℂ)` and `x : G`,
`(f₁ ∗ f₂)(x) = ∫ χ, (χ x⁻¹ : ℂ) * fourierTransform μ (groupConvolution μ f₁ f₂) χ`
integrated against `plancherelMeasure μ`. -/
theorem groupConvolution_eq_integral_plancherel
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f₁ f₂ : G → ℂ} (hf₁c : Continuous f₁) (hf₁s : HasCompactSupport f₁)
    (hf₂c : Continuous f₂) (hf₂s : HasCompactSupport f₂) (x : G) :
    groupConvolution μ f₁ f₂ x =
      ∫ χ, (χ x⁻¹ : ℂ) *
        fourierTransform μ (groupConvolution μ f₁ f₂) χ ∂(plancherelMeasure μ) := by
  let g₂ : G → ℂ := groupInvolution f₂
  have hg₂c : Continuous g₂ := hf₂c.groupInvolution
  have hg₂s : HasCompactSupport g₂ := hf₂s.groupInvolution
  have hg₂_inv : groupInvolution g₂ = f₂ := groupInvolution_involutive f₂
  let hA : G → ℂ := fun y ↦ f₁ y + g₂ y
  let hB : G → ℂ := fun y ↦ f₁ y - g₂ y
  let hC : G → ℂ := fun y ↦ f₁ y + Complex.I * g₂ y
  let hD : G → ℂ := fun y ↦ f₁ y - Complex.I * g₂ y
  have hAc : Continuous hA := hf₁c.add hg₂c
  have hAs : HasCompactSupport hA := hf₁s.add hg₂s
  have hBc : Continuous hB := hf₁c.sub hg₂c
  have hBs : HasCompactSupport hB := hf₁s.sub hg₂s
  have hCc : Continuous hC := hf₁c.add (continuous_const.mul hg₂c)
  have hCs : HasCompactSupport hC := hf₁s.add hg₂s.mul_left
  have hDc : Continuous hD := hf₁c.sub (continuous_const.mul hg₂c)
  have hDs : HasCompactSupport hD := hf₁s.sub hg₂s.mul_left
  have hpol_lhs : (4 : ℂ) * groupConvolution μ f₁ f₂ x =
      groupConvolution μ hA (groupInvolution hA) x - groupConvolution μ hB (groupInvolution hB) x +
      Complex.I * groupConvolution μ hC (groupInvolution hC) x -
      Complex.I * groupConvolution μ hD (groupInvolution hD) x := by
    have hci : ∀ {u v : G → ℂ}, Continuous u → HasCompactSupport u → Continuous v →
        Integrable (fun y ↦ u y * v (y⁻¹ * x)) μ := fun huc hus hvc ↦
      (huc.mul (hvc.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        hus.mul_right
    simp only [groupConvolution_apply]
    rw [← integral_const_mul, integral_polar_comb (hci hAc hAs hAc.groupInvolution)
      (hci hBc hBs hBc.groupInvolution) (hci hCc hCs hCc.groupInvolution)
      (hci hDc hDs hDc.groupInvolution)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hg₂_eq : (starRingEnd ℂ) (g₂ (y⁻¹ * x)⁻¹) = f₂ (y⁻¹ * x) := by
      simpa [groupInvolution_apply] using congrFun hg₂_inv (y⁻¹ * x)
    simp only [hA, hB, hC, hD, groupInvolution_apply, star_add, star_sub, star_mul',
      RCLike.star_def, Complex.conj_I]
    rw [hg₂_eq]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hpol_ft : ∀ χ : PontryaginDual G,
      (4 : ℂ) * fourierTransform μ (groupConvolution μ f₁ f₂) χ =
        ((‖fourierTransform μ hA χ‖ ^ 2 : ℝ) : ℂ) -
        ((‖fourierTransform μ hB χ‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖fourierTransform μ hC χ‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖fourierTransform μ hD χ‖ ^ 2 : ℝ) : ℂ) := fun χ ↦ by
    have hf₁i : Integrable f₁ μ := hf₁c.integrable_of_hasCompactSupport hf₁s
    have hg₂i : Integrable g₂ μ := hg₂c.integrable_of_hasCompactSupport hg₂s
    have hft_g₂ : (starRingEnd ℂ) (fourierTransform μ g₂ χ) = fourierTransform μ f₂ χ := by
      rw [← RCLike.star_def, ← fourierTransform_conj_inv μ g₂ χ, ← groupInvolution_def, hg₂_inv]
    have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := fun z ↦ by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    rw [fourierTransform_groupConvolution_of_hasCompactSupport μ hf₁c hf₁s hf₂c hf₂s χ,
      ← hft_g₂, hsq, hsq, hsq, hsq,
      fourierTransform_add hf₁i hg₂i χ, fourierTransform_sub hf₁i hg₂i χ,
      fourierTransform_add hf₁i (hg₂i.const_mul Complex.I) χ,
      fourierTransform_sub hf₁i (hg₂i.const_mul Complex.I) χ, fourierTransform_smul]
    simp only [map_add, map_sub, map_mul, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hint_sq : ∀ {h : G → ℂ} (hhc : Continuous h) (hhs : HasCompactSupport h),
      Integrable (fun χ ↦ (χ x⁻¹ : ℂ) * ((‖fourierTransform μ h χ‖ ^ 2 : ℝ) : ℂ))
        (plancherelMeasure μ) := fun {h} hhc hhs ↦ by
    have hcont : Continuous (fun χ : PontryaginDual G ↦
        (χ x⁻¹ : ℂ) * ((‖fourierTransform μ h χ‖ ^ 2 : ℝ) : ℂ)) :=
      (TauCeti.PontryaginDual.continuous_coe_eval_const x⁻¹).mul
        (Complex.continuous_ofReal.comp
          ((continuous_fourierTransform (hhc.integrable_of_hasCompactSupport hhs)).norm.pow 2))
    refine (integrable_norm_fourierTransform_sq_of_hasCompactSupport μ hhc hhs).mono'
      hcont.aestronglyMeasurable (.of_forall fun χ ↦ ?_)
    rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have h4 : (4 : ℂ) * groupConvolution μ f₁ f₂ x =
      (4 : ℂ) * ∫ χ, (χ x⁻¹ : ℂ) * fourierTransform μ (groupConvolution μ f₁ f₂) χ
        ∂(plancherelMeasure μ) := by
    rw [hpol_lhs,
      groupConvolution_groupInvolution_eq_integral_plancherel μ hAc hAs x,
      groupConvolution_groupInvolution_eq_integral_plancherel μ hBc hBs x,
      groupConvolution_groupInvolution_eq_integral_plancherel μ hCc hCs x,
      groupConvolution_groupInvolution_eq_integral_plancherel μ hDc hDs x,
      integral_polar_comb (hint_sq hAc hAs) (hint_sq hBc hBs) (hint_sq hCc hCs) (hint_sq hDc hDs),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    have hft4 := hpol_ft χ
    calc
      (χ x⁻¹ : ℂ) * ((‖fourierTransform μ hA χ‖ ^ 2 : ℝ) : ℂ) -
          (χ x⁻¹ : ℂ) * ((‖fourierTransform μ hB χ‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((χ x⁻¹ : ℂ) * ((‖fourierTransform μ hC χ‖ ^ 2 : ℝ) : ℂ)) -
          Complex.I * ((χ x⁻¹ : ℂ) * ((‖fourierTransform μ hD χ‖ ^ 2 : ℝ) : ℂ))
          = (χ x⁻¹ : ℂ) * (((‖fourierTransform μ hA χ‖ ^ 2 : ℝ) : ℂ) -
              ((‖fourierTransform μ hB χ‖ ^ 2 : ℝ) : ℂ) +
              Complex.I * ((‖fourierTransform μ hC χ‖ ^ 2 : ℝ) : ℂ) -
              Complex.I * ((‖fourierTransform μ hD χ‖ ^ 2 : ℝ) : ℂ)) := by ring
      _ = (χ x⁻¹ : ℂ) * ((4 : ℂ) * fourierTransform μ (groupConvolution μ f₁ f₂) χ) := by
          rw [← hft4]
      _ = (4 : ℂ) * ((χ x⁻¹ : ℂ) * fourierTransform μ (groupConvolution μ f₁ f₂) χ) := by ring
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

end PlancherelAndInversion

/-! ### Section 5: Haar measure properties and uniqueness of `plancherelMeasure μ` -/

section HaarAndUniqueness

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- `plancherelMeasure μ` is left-invariant on `PontryaginDual G`. -/
instance plancherelMeasure_isMulLeftInvariant (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    (plancherelMeasure μ).IsMulLeftInvariant where
  map_mul_left_eq_self γ := by
    have _ : ((plancherelMeasure μ).map (γ * ·)).Regular :=
      Measure.Regular.map (Homeomorph.mulLeft γ)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun ψ ↦ ?_
    have hlhs_map : ∫ χ, ψ χ ∂(plancherelMeasure μ).map (γ * ·) =
        ∫ χ, ψ (γ * χ) ∂plancherelMeasure μ :=
      integral_map (continuous_const_mul γ).aemeasurable ψ.continuous.aestronglyMeasurable
    rw [hlhs_map]
    let ψγ : C_c(PontryaginDual G, ℝ) :=
      ⟨⟨fun χ ↦ ψ (γ * χ), ψ.continuous.comp (continuous_const_mul γ)⟩,
        ψ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft γ)⟩
    have hψγ_eq : ∫ χ, ψ (γ * χ) ∂(plancherelMeasure μ) = ∫ χ, ψγ χ ∂(plancherelMeasure μ) := rfl
    rw [hψγ_eq, integral_plancherelMeasure, integral_plancherelMeasure]
    let C := Classical.choice (exists_dualCover μ ψ.hasCompactSupport)
    let C' : DualCover μ (tsupport (ψγ : PontryaginDual G → ℝ)) :=
      { n := C.n
        fn := fun i g ↦ C.fn i g * (γ g : ℂ)
        cont := fun i ↦ (C.cont i).mul (continuous_subtypeVal.comp (map_continuous γ))
        supp := fun i ↦ (C.supp i).mul_right
        pos := fun χ hχ ↦ by
          have hmem : γ * χ ∈ tsupport (ψ : PontryaginDual G → ℝ) := by
            have heq := tsupport_comp_eq_preimage (ψ : PontryaginDual G → ℝ) (Homeomorph.mulLeft γ)
            exact heq.subset hχ
          have hft : ∀ i, fourierTransform μ (fun g ↦ C.fn i g * (γ g : ℂ)) χ =
              fourierTransform μ (C.fn i) (γ * χ) := fun i ↦ by
            rw [fourierTransform_mul_char, mul_comm]
          simp_rw [hft]
          exact C.pos (γ * χ) hmem }
    rw [plancherelFunctional_eq_of_cover μ C' ψγ Subset.rfl,
      plancherelFunctional_eq_of_cover μ C ψ Subset.rfl]
    have hweight : ∀ χ, C'.weight χ = C.weight (γ * χ) := fun χ ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [fourierTransform_mul_char, mul_comm]
    let shift : PontryaginDual G → PontryaginDual G := fun χ ↦ χ * γ⁻¹
    have hshift_cont : Continuous shift := continuous_id.mul continuous_const
    have hmeas : C'.measure = C.measure.map shift := by
      simp only [DualCover.measure, C']
      have hmap_sum : ∀ {n : ℕ} (m : Fin n → Measure (PontryaginDual G)),
          (∑ i : Fin n, m i).map shift = ∑ i : Fin n, (m i).map shift := fun m ↦ by
        ext s hs
        rw [Measure.map_apply hshift_cont.measurable hs,
          measure_finset_sum_apply, measure_finset_sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ (Measure.map_apply hshift_cont.measurable hs).symm
      rw [hmap_sum]
      exact Finset.sum_congr rfl fun i _ ↦ autocorrMeasure_mul_char μ (C.cont i) (C.supp i) γ
    have hrhs_map : ∫ χ, ψγ χ / C'.weight χ ∂C.measure.map shift =
        ∫ χ, ψγ (shift χ) / C'.weight (shift χ) ∂C.measure :=
      integral_map hshift_cont.aemeasurable
        (C'.continuous_div_weight ψγ.continuous Subset.rfl).aestronglyMeasurable
    rw [hmeas, hrhs_map]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    have hcancel : γ * (χ * γ⁻¹) = χ := by rw [mul_comm, inv_mul_cancel_right]
    change ψ (γ * (χ * γ⁻¹)) / C'.weight (χ * γ⁻¹) = ψ χ / C.weight χ
    rw [hweight (χ * γ⁻¹), hcancel]

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- Auxiliary helper: any Haar measure `μ` on `G` yields a continuous compactly supported
`f : G → ℂ` with `0 < ∫ g, ‖f g‖ ^ 2 ∂μ`. -/
private theorem exists_continuous_hasCompactSupport_integral_norm_sq_pos
    (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ 0 < ∫ g, ‖f g‖ ^ 2 ∂μ := by
  obtain ⟨φ, -, -, hφ1⟩ := TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ
    (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
  let f : G → ℂ := fun g ↦ (φ g : ℂ)
  have hfc : Continuous f := Complex.continuous_ofReal.comp φ.continuous
  have hfs : HasCompactSupport f := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, φ g₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∫ g, φ g ∂μ = 0 := by simp [hall]
    linarith
  have hsq_s : HasCompactSupport (fun g ↦ ‖f g‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hfs fun g hg ↦
      subset_tsupport f fun h0 ↦ hg (by simp [h0])
  refine ⟨f, hfc, hfs, (hfc.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := g₀)
    hsq_s (fun _ ↦ sq_nonneg _) ?_⟩
  simp [f, hg₀]

/-- `plancherelMeasure μ` is a Haar measure on `PontryaginDual G`. -/
instance plancherelMeasure_isHaarMeasure (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    (plancherelMeasure μ).IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := inferInstance
  toIsMulLeftInvariant := inferInstance
  toIsOpenPosMeasure := by
    obtain ⟨f, hfc, hfs, hpos_int⟩ := exists_continuous_hasCompactSupport_integral_norm_sq_pos μ
    have hpos_dual : 0 < ∫ χ, ‖fourierTransform μ f χ‖ ^ 2 ∂(plancherelMeasure μ) := by
      rwa [integral_norm_sq_fourierTransform_of_hasCompactSupport μ hfc hfs]
    have hne_zero : (plancherelMeasure μ) ≠ 0 := by
      intro h0
      rw [h0, integral_zero_measure] at hpos_dual
      exact lt_irrefl 0 hpos_dual
    have _ : NeZero (plancherelMeasure μ) := ⟨hne_zero⟩
    have _ : (plancherelMeasure μ).IsMulLeftInvariant := plancherelMeasure_isMulLeftInvariant μ
    exact inferInstance

/-- **Uniqueness of `plancherelMeasure μ`** (from the `C_c` Plancherel identity): any regular Haar
measure `ν` on `PontryaginDual G` satisfying `∫ χ, ‖f̂(χ)‖² ∂ν = ∫ g, ‖f g‖² ∂μ` for every
`f ∈ C_c(G, ℂ)` equals `plancherelMeasure μ`. -/
theorem plancherelMeasure_unique (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ν : Measure (PontryaginDual G)) [ν.IsHaarMeasure] [ν.Regular]
    (hν : ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
      ∫ χ, ‖fourierTransform μ f χ‖ ^ 2 ∂ν = ∫ g, ‖f g‖ ^ 2 ∂μ) :
    ν = plancherelMeasure μ := by
  let c : ℝ≥0 := Measure.haarScalarFactor ν (plancherelMeasure μ)
  have hc : ν = c • plancherelMeasure μ :=
    Measure.isMulLeftInvariant_eq_smul_of_regular ν (plancherelMeasure μ)
  obtain ⟨f, hfc, hfs, hpos⟩ := exists_continuous_hasCompactSupport_integral_norm_sq_pos μ
  have h1 := hν f hfc hfs
  rw [hc, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    integral_norm_sq_fourierTransform_of_hasCompactSupport μ hfc hfs] at h1
  have hc1_real : (c : ℝ) = 1 :=
    mul_right_cancel₀ hpos.ne' (by simpa using h1)
  have hc1 : c = 1 := NNReal.coe_injective hc1_real
  rw [hc, hc1, one_smul]

/-- Auxiliary `L²` norm-squared formula in terms of `eLpNorm`. -/
private lemma integral_norm_sq_eq_eLpNorm_toReal_sq {X : Type*} [MeasurableSpace X]
    {m : Measure X} {g : X → ℂ} (hg : MemLp g 2 m) :
    ∫ x, ‖g x‖ ^ 2 ∂m = (eLpNorm g 2 m).toReal ^ 2 := by
  have hint : Integrable (fun x ↦ ‖g x‖ ^ 2) m :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hlint : ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂m = eLpNorm g 2 m ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
      ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.rpow_two, ← Real.eNorm_eq_ofReal (sq_nonneg _), eNorm_pow, eNorm_norm]
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _), hlint,
    ← ENNReal.toReal_rpow, Real.rpow_two]

/-- **Uniqueness of `plancherelMeasure μ`** (from the `L¹ ∩ L²` Plancherel `eLpNorm` identity):
any regular Haar measure `ν` on `PontryaginDual G` satisfying
`eLpNorm (fourierTransform μ f) 2 ν = eLpNorm f 2 μ` for all `f ∈ L¹(μ) ∩ L²(μ)` equals
`plancherelMeasure μ`. -/
theorem plancherelMeasure_unique_of_eLpNorm (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ν : Measure (PontryaginDual G)) [ν.IsHaarMeasure] [ν.Regular]
    (hν : ∀ f : G → ℂ, Integrable f μ → MemLp f 2 μ →
      eLpNorm (fourierTransform μ f) 2 ν = eLpNorm f 2 μ) :
    ν = plancherelMeasure μ := by
  refine plancherelMeasure_unique μ ν fun f hfc hfs ↦ ?_
  have hf2 : MemLp f 2 μ := hfc.memLp_of_hasCompactSupport hfs
  have heq := hν f (hfc.integrable_of_hasCompactSupport hfs) hf2
  have hft_mem : MemLp (fourierTransform μ f) 2 ν := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, heq]
    exact hf2.eLpNorm_lt_top
  rw [integral_norm_sq_eq_eLpNorm_toReal_sq hft_mem,
    integral_norm_sq_eq_eLpNorm_toReal_sq hf2, heq]

end HaarAndUniqueness

end MeasureTheory
