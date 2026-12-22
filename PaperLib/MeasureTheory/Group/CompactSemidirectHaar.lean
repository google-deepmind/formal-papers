module

public import PaperLib.MeasureTheory.Group.AutomorphismModulus
public import PaperLib.Topology.Algebra.SemidirectProduct
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Group
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Haar Measure, Automorphism Scaling, and Unimodularity on Semidirect Products

This module develops Haar measure and modular-character theory on topological semidirect products
`N ⋊[φ] G` (`SemidirectProduct N G φ`), inner-conjugation and automorphism invariance of the
modular character, unimodularity criteria, compact semidirect probability Haar Fubini identities
for external and internal semidirect products, and concrete unimodular and non-unimodular witnesses.

## Main declarations

- `SemidirectProduct.instMeasurableSpace`, `SemidirectProduct.measurableEquivProd`,
  `SemidirectProduct.instBorelSpace`, `SemidirectProduct.continuousMulAut`: product `σ`-algebra,
  Borel structure, and bundled automorphisms `N ≃ₜ* N` from `[ContinuousAction φ]`.
- `MeasureTheory.semidirectHaarMeasure` (`_def`),
  `MeasureTheory.lintegral_semidirectHaarMeasure_ofProd`,
  `MeasureTheory.integral_semidirectHaarMeasure_ofProd`: weighted semidirect Haar measure
  `μN ⋊[φ] μG` pushing forward `μN.prod (μG.withDensity fun g ↦ (mulEquivHaarChar (φ g))⁻¹)`.
- `MeasureTheory.mulEquivHaarChar_conj`, `MeasureTheory.modularCharacter_continuousMulEquiv`:
  `mulEquivHaarChar (TauCeti.ContinuousAut.conj g) = Measure.modularCharacter g` and
  `Measure.modularCharacter (ψ g) = Measure.modularCharacter g`.
- `MeasureTheory.semidirectHaarCharHom`,
  `MeasureTheory.continuous_mulEquivHaarChar_continuousMulAut`,
  `MeasureTheory.sigmaFinite_semidirectHaarMeasure`,
  `MeasureTheory.isHaarMeasure_semidirectHaarMeasure`,
  `MeasureTheory.lintegral_semidirectHaarMeasure`, `MeasureTheory.integral_semidirectHaarMeasure`,
  `MeasureTheory.modularCharacter_semidirectProduct`: continuity/homomorphism of `δ ∘ φ`, left Haar
  structure, and exact modular character `Δ_{N ⋊[φ] G}(n, g) = Δ_N(n) · δ(φ(g)) · Δ_G(g)`.
- `MeasureTheory.modularCharacter_semidirectProduct_eq_one_iff`,
  `MeasureTheory.modularCharacter_semidirectProduct_eq_one_iff_of_unimodular`,
  `MeasureTheory.isMulRightInvariant_semidirectHaarMeasure`,
  `MeasureTheory.isMulRightInvariant_semidirectHaarMeasure_iff`,
  `MeasureTheory.mulEquivHaarChar_continuousMulAut_eq_one_of_compactSpace`,
  `MeasureTheory.modularCharacter_semidirectProduct_eq_one_of_compactSpace`,
  `MeasureTheory.isMulRightInvariant_semidirectHaarMeasure_of_compactSpace`: unimodularity criteria.
- `MeasureTheory.haarProb_semidirectProduct_eq_map_prod`,
  `MeasureTheory.integral_haarProb_semidirectProduct`,
  `MeasureTheory.integral_haarProb_semidirectProduct_symm`,
  `Subgroup.isComplement'_of_normal_inf_sup`, `Subgroup.isComplement'_of_inf_bot_of_exists_mul`,
  `SemidirectProduct.internalContinuousMulEquiv`,
  `MeasureTheory.haarProb_eq_map_internalSemidirect`,
  `MeasureTheory.integral_haarProb_internalSemidirect`,
  `MeasureTheory.integral_haarProb_internalSemidirect_symm`: compact semidirect Haar probability
  and internal semidirect Fubini theorems.
- `MeasureTheory.reflAction`, `MeasureTheory.dyadicScaleAction`: unimodular (`ℝ ⋊ ZMod 2`) and
  non-unimodular dyadic affine (`ℝ ⋊ ℤ`, `Δ(x, k) = 2^k`) witnesses.

## References

* Chase Bender, Debraj Chakrabarti, *Polarization identities*, arXiv:2204.12014 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### 1. Measurable Structure and Continuous Twisting Automorphisms -/

namespace SemidirectProduct

section MeasurableStructure
variable {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}

/-- The product `σ`-algebra on `N ⋊[φ] G` induced along `SemidirectProduct.toProd`. -/
instance instMeasurableSpace [MeasurableSpace N] [MeasurableSpace G] :
    MeasurableSpace (N ⋊[φ] G) := MeasurableSpace.comap toProd inferInstance

/-- `SemidirectProduct.toProd : N ⋊[φ] G → N × G` is measurable. -/
@[fun_prop] theorem measurable_toProd [MeasurableSpace N] [MeasurableSpace G] :
    Measurable (toProd : N ⋊[φ] G → N × G) := measurable_iff_comap_le.mpr le_rfl

/-- `SemidirectProduct.ofProd : N × G → N ⋊[φ] G` is measurable. -/
@[fun_prop] theorem measurable_ofProd [MeasurableSpace N] [MeasurableSpace G] :
    Measurable (ofProd : N × G → N ⋊[φ] G) := by
  rw [measurable_iff_comap_le]; dsimp only [instMeasurableSpace]; rw [MeasurableSpace.comap_comp]
  have hcomp : toProd ∘ (ofProd : N × G → N ⋊[φ] G) = id := funext toProd_ofProd
  rw [hcomp, MeasurableSpace.comap_id]

/-- The left coordinate projection `SemidirectProduct.left` is measurable. -/
@[fun_prop] theorem measurable_left [MeasurableSpace N] [MeasurableSpace G] :
    Measurable (SemidirectProduct.left : N ⋊[φ] G → N) := by
  rw [show (SemidirectProduct.left : N ⋊[φ] G → N) = Prod.fst ∘ toProd from
    funext fun x ↦ (toProd_fst x).symm]
  exact measurable_fst.comp measurable_toProd

/-- The right coordinate projection `SemidirectProduct.right` is measurable. -/
@[fun_prop] theorem measurable_right [MeasurableSpace N] [MeasurableSpace G] :
    Measurable (SemidirectProduct.right : N ⋊[φ] G → G) := by
  rw [show (SemidirectProduct.right : N ⋊[φ] G → G) = Prod.snd ∘ toProd from
    funext fun x ↦ (toProd_snd x).symm]
  exact measurable_snd.comp measurable_toProd

/-- Canonical measurable equivalence `(N ⋊[φ] G) ≃ᵐ (N × G)`. -/
def measurableEquivProd [MeasurableSpace N] [MeasurableSpace G] : (N ⋊[φ] G) ≃ᵐ (N × G) where
  toEquiv := equivProd
  measurable_toFun := by rw [coe_equivProd]; exact measurable_toProd
  measurable_invFun := by rw [coe_equivProd_symm]; exact measurable_ofProd

theorem measurableEquivProd_def [MeasurableSpace N] [MeasurableSpace G] :
    (measurableEquivProd : (N ⋊[φ] G) ≃ᵐ (N × G)).toEquiv = equivProd := rfl

@[simp, grind =] theorem measurableEquivProd_apply [MeasurableSpace N] [MeasurableSpace G]
    (x : N ⋊[φ] G) : measurableEquivProd x = (x.left, x.right) := rfl

@[simp, grind =] theorem measurableEquivProd_symm_apply [MeasurableSpace N] [MeasurableSpace G]
    (p : N × G) : (measurableEquivProd (φ := φ)).symm p = ⟨p.1, p.2⟩ := rfl

theorem coe_measurableEquivProd [MeasurableSpace N] [MeasurableSpace G] :
    ⇑(measurableEquivProd (φ := φ)) = toProd := coe_equivProd

theorem coe_measurableEquivProd_symm [MeasurableSpace N] [MeasurableSpace G] :
    ⇑(measurableEquivProd (φ := φ)).symm = ofProd := coe_equivProd_symm

/-- `SemidirectProduct.toProd` is a measurable embedding. -/
theorem measurableEmbedding_toProd [MeasurableSpace N] [MeasurableSpace G] :
    MeasurableEmbedding (toProd : N ⋊[φ] G → N × G) :=
  coe_measurableEquivProd (φ := φ) ▸ measurableEquivProd.measurableEmbedding

/-- `SemidirectProduct.ofProd` is a measurable embedding. -/
theorem measurableEmbedding_ofProd [MeasurableSpace N] [MeasurableSpace G] :
    MeasurableEmbedding (ofProd : N × G → N ⋊[φ] G) :=
  coe_measurableEquivProd_symm (φ := φ) ▸ measurableEquivProd.symm.measurableEmbedding

/-- Product `σ`-algebra on `N ⋊[φ] G` coincides with its Borel `σ`-algebra. -/
instance instBorelSpace [TopologicalSpace N] [TopologicalSpace G]
    [MeasurableSpace N] [MeasurableSpace G] [BorelSpace N] [BorelSpace G]
    [SecondCountableTopologyEither N G] : BorelSpace (N ⋊[φ] G) :=
  measurableEmbedding_toProd.borelSpace isInducing_toProd
end MeasurableStructure

section ContinuousMulAut

variable {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]

/-- Under `ContinuousAction φ`, each `φ g` upgrades to a topological group automorphism
`N ≃ₜ* N`. -/
def continuousMulAut (φ : G →* MulAut N) [ContinuousAction φ] (g : G) : N ≃ₜ* N where
  toMulEquiv := φ g
  continuous_toFun := ContinuousAction.continuous_mulAut g
  continuous_invFun := by
    have hinv : ⇑(φ g).symm = ⇑(φ g⁻¹) := funext fun n ↦ by simp [map_inv]
    change Continuous ⇑(φ g).symm; rw [hinv]; exact ContinuousAction.continuous_mulAut g⁻¹

theorem continuousMulAut_def (φ : G →* MulAut N) [ContinuousAction φ] (g : G) :
    (continuousMulAut φ g).toMulEquiv = φ g := rfl

@[simp, grind =] theorem continuousMulAut_apply (φ : G →* MulAut N) [ContinuousAction φ]
    (g : G) (n : N) : continuousMulAut φ g n = φ g n := rfl

@[grind =] theorem continuousMulAut_symm_apply (φ : G →* MulAut N) [ContinuousAction φ]
    (g : G) (n : N) : (continuousMulAut φ g).symm n = φ g⁻¹ n := by
  change (φ g)⁻¹ n = φ g⁻¹ n; rw [map_inv]

@[simp] theorem continuousMulAut_toHomeomorph (φ : G →* MulAut N) [ContinuousAction φ] (g : G) :
    (continuousMulAut φ g).toHomeomorph = homeomorphOfContinuousAction φ g := by
  ext n; rw [SemidirectProduct.homeomorphOfContinuousAction_apply]; rfl

@[simp] theorem continuousMulAut_one (φ : G →* MulAut N) [ContinuousAction φ] :
    continuousMulAut φ 1 = ContinuousMulEquiv.refl N := by ext n; simp

@[simp] theorem continuousMulAut_mul (φ : G →* MulAut N) [ContinuousAction φ] (g₁ g₂ : G) :
    continuousMulAut φ (g₁ * g₂) = (continuousMulAut φ g₂).trans (continuousMulAut φ g₁) := by
  ext n; simp

@[simp] theorem continuousMulAut_symm (φ : G →* MulAut N) [ContinuousAction φ] (g : G) :
    (continuousMulAut φ g).symm = continuousMulAut φ g⁻¹ := by
  ext n; simp [continuousMulAut_symm_apply]

end ContinuousMulAut

end SemidirectProduct

/-! ### 2. Weighted Semidirect Haar Measure -/

namespace MeasureTheory

section SemidirectHaarDef

variable {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
  [MeasurableSpace N] [BorelSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
  (φ : G →* MulAut N) [SemidirectProduct.ContinuousAction φ]

private lemma coe_inv_mulEquivHaarChar_eq (g : G) :
    ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0∞) =
      (((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0) : ℝ≥0∞) :=
  (ENNReal.coe_inv (mulEquivHaarChar_pos _).ne').symm

variable [MeasurableSpace G]

/-- The **semidirect Haar product measure** `μN ⋊[φ] μG` on `N ⋊[φ] G`, defined as the
pushforward along `SemidirectProduct.ofProd` of `μN.prod (μG.withDensity fun g ↦ δ(φ g)⁻¹)`. -/
noncomputable def semidirectHaarMeasure (μN : Measure N) (μG : Measure G) :
    Measure (N ⋊[φ] G) :=
  (μN.prod (μG.withDensity fun g ↦
    ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0∞))).map
    SemidirectProduct.ofProd

/-- Definitional unfolding of `MeasureTheory.semidirectHaarMeasure`. -/
theorem semidirectHaarMeasure_def (μN : Measure N) (μG : Measure G) :
    semidirectHaarMeasure φ μN μG =
      (μN.prod (μG.withDensity fun g ↦
        ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0∞))).map
        SemidirectProduct.ofProd := rfl

/-- Lower Lebesgue integral unfolding of `semidirectHaarMeasure` into `N × G`. -/
theorem lintegral_semidirectHaarMeasure_ofProd (μN : Measure N) (μG : Measure G)
    (f : (N ⋊[φ] G) → ℝ≥0∞) :
    ∫⁻ x, f x ∂semidirectHaarMeasure φ μN μG =
      ∫⁻ p, f ⟨p.1, p.2⟩ ∂(μN.prod (μG.withDensity fun g ↦
        ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0∞))) := by
  rw [semidirectHaarMeasure_def, ← SemidirectProduct.coe_measurableEquivProd_symm,
    lintegral_map_equiv]
  rfl

/-- Bochner integral unfolding of `semidirectHaarMeasure` into `N × G`. -/
theorem integral_semidirectHaarMeasure_ofProd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μN : Measure N) (μG : Measure G) (f : (N ⋊[φ] G) → E) :
    ∫ x, f x ∂semidirectHaarMeasure φ μN μG =
      ∫ p, f ⟨p.1, p.2⟩ ∂(μN.prod (μG.withDensity fun g ↦
        ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0∞))) := by
  rw [semidirectHaarMeasure_def, ← SemidirectProduct.coe_measurableEquivProd_symm,
    integral_map_equiv]
  rfl

end SemidirectHaarDef

/-! ### 3. Inner Conjugation Scaling and Automorphism Invariance of the Modular Character -/

section AutomorphismModular

/-- On a locally compact Borel topological group `G`,
`mulEquivHaarChar (TauCeti.ContinuousAut.conj g) = Measure.modularCharacter g`. -/
theorem mulEquivHaarChar_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (g : G) :
    mulEquivHaarChar (TauCeti.ContinuousAut.conj g) = Measure.modularCharacter g := by
  let μ : Measure G := Measure.haar
  have hmap : μ.map (TauCeti.ContinuousAut.conj g) = Measure.modularCharacter g⁻¹ • μ := by
    have hcomp : ⇑(TauCeti.ContinuousAut.conj g) = (· * g⁻¹) ∘ (g * ·) := by
      ext x; simp [TauCeti.ContinuousAut.conj_apply]
    rw [hcomp, ← Measure.map_map (continuous_mul_const g⁻¹).measurable
      (continuous_const_mul g).measurable, map_mul_left_eq_self μ g,
      Measure.map_right_mul_eq_modularCharacter_smul_of_regular μ g⁻¹]
  have hsmul := mulEquivHaarChar_smul_map μ (TauCeti.ContinuousAut.conj g)
  rw [hmap, smul_smul, map_inv] at hsmul
  let K : TopologicalSpace.PositiveCompacts G := Classical.arbitrary _
  have heval := congrArg (fun ν : Measure G ↦ ν (K : Set G)) hsmul
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul] at heval
  have hmul : ((mulEquivHaarChar (TauCeti.ContinuousAut.conj g) : ℝ≥0∞) *
      ((Measure.modularCharacter g)⁻¹ : ℝ≥0)) * μ K = 1 * μ K := by simpa [one_mul] using heval
  exact eq_of_mul_inv_eq_one <| ENNReal.coe_injective <| by
    simpa using (ENNReal.mul_left_inj
      (measure_pos_of_nonempty_interior μ K.interior_nonempty).ne'
      K.isCompact.measure_lt_top.ne).mp hmul

/-- The modular character of a locally compact topological group `G` is invariant under every
topological group automorphism `ψ : G ≃ₜ* G`. -/
theorem modularCharacter_continuousMulEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (ψ : G ≃ₜ* G) (g : G) :
    Measure.modularCharacter (ψ g) = Measure.modularCharacter g := by
  borelize G
  rw [← mulEquivHaarChar_conj (ψ g), ← mulEquivHaarChar_conj g,
    (TauCeti.ContinuousAut.mul_conj_mul_inv ψ g).symm, TauCeti.ContinuousAut.mul_def,
    TauCeti.ContinuousAut.mul_def, show ψ⁻¹ = ψ.symm from rfl, mulEquivHaarChar_trans,
    mulEquivHaarChar_trans, mulEquivHaarChar_symm, mul_left_comm,
    inv_mul_cancel₀ (mulEquivHaarChar_pos ψ).ne', mul_one]

end AutomorphismModular

/-! ### 4. Continuity, Haar Structure, and Modular Character of Semidirect Products -/

section HaarAndModulus
section HomAndContinuity

variable {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
  [IsTopologicalGroup N] [LocallyCompactSpace N] [MeasurableSpace N] [BorelSpace N]
  (φ : G →* MulAut N) [SemidirectProduct.ContinuousAction φ]

/-- At `1 : G`, `mulEquivHaarChar (continuousMulAut φ 1) = 1`. -/
theorem mulEquivHaarChar_continuousMulAut_one :
    mulEquivHaarChar (SemidirectProduct.continuousMulAut φ 1) = 1 := by
  rw [SemidirectProduct.continuousMulAut_one, mulEquivHaarChar_refl]

/-- `g ↦ mulEquivHaarChar (continuousMulAut φ g)` is multiplicative. -/
theorem mulEquivHaarChar_continuousMulAut_mul (g₁ g₂ : G) :
    mulEquivHaarChar (SemidirectProduct.continuousMulAut φ (g₁ * g₂)) =
      mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g₁) *
        mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g₂) := by
  rw [SemidirectProduct.continuousMulAut_mul, mulEquivHaarChar_trans, mul_comm]

/-- On inverses, `mulEquivHaarChar (continuousMulAut φ g⁻¹) = (mulEquivHaarChar ...)⁻¹`. -/
@[simp] theorem mulEquivHaarChar_continuousMulAut_inv (g : G) :
    mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g⁻¹) =
      (mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ := by
  rw [← SemidirectProduct.continuousMulAut_symm, mulEquivHaarChar_symm]

/-- Bundled homomorphism `G →* ℝ≥0` sending `g` to `mulEquivHaarChar (continuousMulAut φ g)`. -/
noncomputable def semidirectHaarCharHom : G →* ℝ≥0 where
  toFun g := mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g)
  map_one' := mulEquivHaarChar_continuousMulAut_one φ
  map_mul' := mulEquivHaarChar_continuousMulAut_mul φ

theorem semidirectHaarCharHom_def :
    ⇑(semidirectHaarCharHom φ) =
      fun g ↦ mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g) := rfl

@[simp, grind =] theorem semidirectHaarCharHom_apply (g : G) :
    semidirectHaarCharHom φ g = mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g) := rfl

/-- When `N` and `G` are locally compact topological groups and `φ` has continuous action,
`g ↦ mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g)` is continuous on `G`. -/
@[fun_prop] theorem continuous_mulEquivHaarChar_continuousMulAut [IsTopologicalGroup G]
    [LocallyCompactSpace G] :
    Continuous fun g : G ↦ mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g) := by
  let μ₀ : Measure N := Measure.haar
  obtain ⟨⟨f, hf_cont⟩, hf_comp, hf_nn, hf_one⟩ := exists_continuous_nonneg_pos (1 : N)
  have hI_pos : 0 < ∫ n, f n ∂μ₀ :=
    hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf_comp hf_nn hf_one
  have hformula (g : G) : (mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g) : ℝ) =
      (∫ n, f (φ g⁻¹ n) ∂μ₀) / ∫ n, f n ∂μ₀ := by
    have hchg := integral_comp_mulEquiv μ₀ (SemidirectProduct.continuousMulAut φ g⁻¹) f
    simp only [SemidirectProduct.continuousMulAut_apply, mulEquivHaarChar_continuousMulAut_inv,
      NNReal.coe_inv, inv_inv, smul_eq_mul] at hchg
    rw [hchg, mul_div_cancel_right₀ _ hI_pos.ne']
  refine continuous_induced_rng.mpr <| (Continuous.div_const ?_ _).congr fun g ↦ (hformula g).symm
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds g₀
  let L : Set N := (fun p : G × N ↦ φ p.1 p.2) '' (K₀ ×ˢ tsupport f)
  have hL_comp : IsCompact L :=
    (hK₀_comp.prod hf_comp).image SemidirectProduct.ContinuousAction.continuous_apply
  have hsupp : ∀ g n, g ∈ K₀ → n ∉ L → f (φ g⁻¹ n) = 0 := fun g n hg hn ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hn ⟨(g, φ g⁻¹ n), ⟨hg, hmem⟩, by simp⟩
  have hcont_fn : Continuous (Function.uncurry fun (g : G) (n : N) ↦ f (φ g⁻¹ n)) :=
    hf_cont.comp (continuous_fst.inv.semidirectAction continuous_snd)
  exact (continuousOn_integral_of_compact_support (μ := μ₀) (f := fun g n ↦ f (φ g⁻¹ n))
    hL_comp hcont_fn.continuousOn hsupp).continuousAt hK₀_nhds

end HomAndContinuity

section SemidirectHaarIntegralAndProperties
variable {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
  [IsTopologicalGroup N] [IsTopologicalGroup G] [LocallyCompactSpace N] [LocallyCompactSpace G]
  [MeasurableSpace N] [MeasurableSpace G] [BorelSpace N] [BorelSpace G]
  (φ : G →* MulAut N) [SemidirectProduct.ContinuousAction φ]

omit [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_semidirectHaarWeightNN :
    Continuous fun g : G ↦ (mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ :=
  (continuous_mulEquivHaarChar_continuousMulAut φ).inv₀ fun _ ↦ (mulEquivHaarChar_pos _).ne'

private lemma measurable_semidirectHaarWeight :
    Measurable fun g : G ↦
      ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0∞) := by
  simp_rw [coe_inv_mulEquivHaarChar_eq]
  exact (continuous_semidirectHaarWeightNN φ).measurable.coe_nnreal_ennreal

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] in
private lemma sigmaFinite_withDensity_semidirectWeight (μG : Measure G) [SigmaFinite μG] :
    SigmaFinite (μG.withDensity fun g ↦
      ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0∞)) :=
  SigmaFinite.withDensity_of_ne_top <| ae_of_all _ fun g ↦ by
    rw [coe_inv_mulEquivHaarChar_eq]; exact ENNReal.coe_ne_top

omit [IsTopologicalGroup N] [IsTopologicalGroup G] [LocallyCompactSpace N] [LocallyCompactSpace G]
  [MeasurableSpace N] [MeasurableSpace G] [BorelSpace N] [BorelSpace G]
  [SemidirectProduct.ContinuousAction φ] in
private lemma coe_homeomorphProd_symm :
    ⇑(SemidirectProduct.homeomorphProd (N := N) (G := G) (φ := φ)).symm =
      SemidirectProduct.ofProd := by
  rw [← SemidirectProduct.coe_equivProd_symm, ← SemidirectProduct.homeomorphProd_toEquiv]; rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] in
private lemma integrable_prod_of_semidirectHaar {E : Type*} [NormedAddCommGroup E]
    (μN : Measure N) (μG : Measure G) {f : (N ⋊[φ] G) → E}
    (hf : Integrable f (semidirectHaarMeasure φ μN μG)) :
    Integrable (fun p : N × G ↦ f ⟨p.1, p.2⟩) (μN.prod (μG.withDensity fun g ↦
      ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0∞))) := by
  rw [semidirectHaarMeasure_def] at hf
  exact (SemidirectProduct.measurableEmbedding_ofProd.integrable_map_iff.mp hf).congr
    (.of_forall fun p ↦ by simp [SemidirectProduct.ofProd_def])

/-- `semidirectHaarMeasure φ μN μG` is `σ`-finite whenever `μN` and `μG` are `σ`-finite. -/
instance sigmaFinite_semidirectHaarMeasure (μN : Measure N) (μG : Measure G)
    [SigmaFinite μN] [SigmaFinite μG] : SigmaFinite (semidirectHaarMeasure φ μN μG) := by
  have _ := sigmaFinite_withDensity_semidirectWeight φ μG
  rw [semidirectHaarMeasure_def, ← SemidirectProduct.coe_measurableEquivProd_symm]
  exact SemidirectProduct.measurableEquivProd.symm.sigmaFinite_map

/-- Lower Lebesgue integral Fubini unfolding for `semidirectHaarMeasure`. -/
theorem lintegral_semidirectHaarMeasure (μN : Measure N) (μG : Measure G)
    [SigmaFinite μN] [SigmaFinite μG] {f : (N ⋊[φ] G) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂semidirectHaarMeasure φ μN μG = ∫⁻ g, (∫⁻ n, f ⟨n, g⟩ ∂μN) *
      ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0∞) ∂μG := by
  have _ := sigmaFinite_withDensity_semidirectWeight φ μG
  rw [semidirectHaarMeasure_def, ← SemidirectProduct.coe_measurableEquivProd_symm,
    lintegral_map_equiv]
  have hcomp : Measurable fun p : N × G ↦ f (SemidirectProduct.measurableEquivProd.symm p) :=
    hf.comp SemidirectProduct.measurableEquivProd.symm.measurable
  rw [lintegral_prod_symm _ hcomp.aemeasurable, lintegral_withDensity_eq_lintegral_mul₀
    (measurable_semidirectHaarWeight φ).aemeasurable]
  · exact lintegral_congr fun g ↦ by
      simp [mul_comm, SemidirectProduct.measurableEquivProd_symm_apply]
  · exact (Measurable.lintegral_prod_left' (μ := μN) hcomp).aemeasurable

/-- Bochner integral Fubini unfolding for `semidirectHaarMeasure` (`N` first, then `G`). -/
theorem integral_semidirectHaarMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μN : Measure N) (μG : Measure G) [SigmaFinite μN] [SigmaFinite μG]
    {f : (N ⋊[φ] G) → E} (hf : Integrable f (semidirectHaarMeasure φ μN μG)) :
    ∫ x, f x ∂semidirectHaarMeasure φ μN μG =
      ∫ g, (mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g) : ℝ)⁻¹ •
        (∫ n, f ⟨n, g⟩ ∂μN) ∂μG := by
  have _ := sigmaFinite_withDensity_semidirectWeight φ μG
  rw [integral_semidirectHaarMeasure_ofProd,
    integral_prod_symm _ (integrable_prod_of_semidirectHaar φ μN μG hf)]
  simp_rw [coe_inv_mulEquivHaarChar_eq]
  rw [integral_withDensity_eq_integral_smul (continuous_semidirectHaarWeightNN φ).measurable]
  simp only [NNReal.smul_def, NNReal.coe_inv]

/-- Bochner integral Fubini unfolding for `semidirectHaarMeasure` (`G` first, then `N`). -/
theorem integral_semidirectHaarMeasure_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μN : Measure N) (μG : Measure G) [SigmaFinite μN] [SigmaFinite μG]
    {f : (N ⋊[φ] G) → E} (hf : Integrable f (semidirectHaarMeasure φ μN μG)) :
    ∫ x, f x ∂semidirectHaarMeasure φ μN μG =
      ∫ n, ∫ g, (mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g) : ℝ)⁻¹ •
        f ⟨n, g⟩ ∂μG ∂μN := by
  have _ := sigmaFinite_withDensity_semidirectWeight φ μG
  rw [integral_semidirectHaarMeasure_ofProd,
    integral_prod _ (integrable_prod_of_semidirectHaar φ μN μG hf)]
  simp_rw [coe_inv_mulEquivHaarChar_eq]; congr with n
  rw [integral_withDensity_eq_integral_smul (continuous_semidirectHaarWeightNN φ).measurable]
  simp only [NNReal.smul_def, NNReal.coe_inv]

/-- `semidirectHaarMeasure φ μN μG` is a `σ`-finite left Haar measure on `N ⋊[φ] G`. -/
theorem isHaarMeasure_semidirectHaarMeasure [SecondCountableTopologyEither N G]
    (μN : Measure N) (μG : Measure G) [μN.IsHaarMeasure] [μN.Regular] [SigmaFinite μN]
    [μG.IsHaarMeasure] [SigmaFinite μG] : (semidirectHaarMeasure φ μN μG).IsHaarMeasure := by
  let w : G → ℝ≥0∞ := fun g ↦
    ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0∞)
  let νG : Measure G := μG.withDensity w
  have _ : SigmaFinite νG := sigmaFinite_withDensity_semidirectWeight φ μG
  have _ : IsLocallyFiniteMeasure νG := by
    rw [show νG = μG.withDensity fun g ↦
      ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0) from
      congrArg μG.withDensity (funext fun g ↦ coe_inv_mulEquivHaarChar_eq φ g)]
    exact IsLocallyFiniteMeasure.withDensity_coe (continuous_semidirectHaarWeightNN φ)
  have _ : νG.IsOpenPosMeasure := ⟨fun U hU ⟨g₀, hg₀⟩ hzero ↦
    (hU.measure_pos μG ⟨g₀, hg₀⟩).ne' <| (withDensity_absolutelyContinuous'
      (measurable_semidirectHaarWeight φ).aemeasurable (ae_of_all _ fun g ↦ by
        rw [coe_inv_mulEquivHaarChar_eq]
        exact ENNReal.coe_ne_zero.mpr (inv_ne_zero (mulEquivHaarChar_pos _).ne'))) hzero⟩
  have _ : IsFiniteMeasureOnCompacts (semidirectHaarMeasure φ μN μG) := by
    rw [semidirectHaarMeasure_def, ← coe_homeomorphProd_symm]
    exact IsFiniteMeasureOnCompacts.map (μN.prod νG) SemidirectProduct.homeomorphProd.symm
  have _ : (semidirectHaarMeasure φ μN μG).IsOpenPosMeasure := by
    rw [semidirectHaarMeasure_def]
    exact SemidirectProduct.continuous_ofProd.isOpenPosMeasure_map
      (coe_homeomorphProd_symm (φ := φ) ▸ SemidirectProduct.homeomorphProd.symm.surjective)
  have _ : (semidirectHaarMeasure φ μN μG).IsMulLeftInvariant := by
    rw [← forall_measure_preimage_mul_iff]; intro x₀ S hS
    have hpre_m : MeasurableSet (SemidirectProduct.ofProd ⁻¹' ((x₀ * ·) ⁻¹' S)) :=
      (hS.preimage (continuous_const_mul x₀).measurable).preimage
        SemidirectProduct.measurable_ofProd
    have hS_m : MeasurableSet (SemidirectProduct.ofProd ⁻¹' S) :=
      hS.preimage SemidirectProduct.measurable_ofProd
    rw [semidirectHaarMeasure_def, Measure.map_apply SemidirectProduct.measurable_ofProd
      (hS.preimage (continuous_const_mul x₀).measurable),
      Measure.map_apply SemidirectProduct.measurable_ofProd hS]
    change (μN.prod νG) _ = (μN.prod νG) _
    rw [Measure.prod_apply_symm hpre_m, Measure.prod_apply_symm hS_m]
    have hinner (g : G) : μN ((fun n : N ↦ (n, g)) ⁻¹'
        (SemidirectProduct.ofProd ⁻¹' ((x₀ * ·) ⁻¹' S))) =
        w x₀.right * μN ((fun n : N ↦ (n, x₀.right * g)) ⁻¹'
          (SemidirectProduct.ofProd ⁻¹' S)) := by
      have hset : ((fun n : N ↦ (n, g)) ⁻¹' (SemidirectProduct.ofProd ⁻¹' ((x₀ * ·) ⁻¹' S))) =
          (SemidirectProduct.continuousMulAut φ x₀.right) ⁻¹' ((x₀.left * ·) ⁻¹'
            ((fun n : N ↦ (n, x₀.right * g)) ⁻¹' (SemidirectProduct.ofProd ⁻¹' S))) := by
        ext n; simp only [mem_preimage]
        have heq : x₀ * SemidirectProduct.ofProd (n, g) = SemidirectProduct.ofProd
            (x₀.left * SemidirectProduct.continuousMulAut φ x₀.right n, x₀.right * g) := by
          ext <;> simp [SemidirectProduct.ofProd_def]
        rw [heq]
      rw [hset, measure_preimage_mulEquiv, measure_preimage_mul, ENNReal.smul_def, smul_eq_mul,
        ← coe_inv_mulEquivHaarChar_eq]
    have hmeas_shifted : Measurable fun g : G ↦
        w x₀.right * μN ((fun n : N ↦ (n, x₀.right * g)) ⁻¹' (SemidirectProduct.ofProd ⁻¹' S)) :=
      ((measurable_measure_prodMk_right hS_m).comp (measurable_const_mul x₀.right)).const_mul _
    simp_rw [hinner]
    rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_semidirectHaarWeight φ).aemeasurable
      hmeas_shifted.aemeasurable]
    have hswap (g : G) :
        ((fun g ↦ ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0∞)) *
          fun g ↦ w x₀.right * μN ((fun n ↦ (n, x₀.right * g)) ⁻¹'
            (SemidirectProduct.ofProd ⁻¹' S))) g =
        w (x₀.right * g) * μN ((fun n : N ↦ (n, x₀.right * g)) ⁻¹'
          (SemidirectProduct.ofProd ⁻¹' S)) := by
      dsimp only [Pi.mul_apply]
      have hw_mul : w g * w x₀.right = w (x₀.right * g) := by
        simp only [w, coe_inv_mulEquivHaarChar_eq, ← ENNReal.coe_mul,
          mulEquivHaarChar_continuousMulAut_mul, mul_inv, mul_comm]
      exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) hw_mul)
    have hfin_eq : (fun h : G ↦ w h * μN ((fun n : N ↦ (n, h)) ⁻¹'
        (SemidirectProduct.ofProd ⁻¹' S))) =
        ((fun g ↦ ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0∞)) *
          fun y ↦ μN ((fun n : N ↦ (n, y)) ⁻¹' (SemidirectProduct.ofProd ⁻¹' S))) := rfl
    rw [lintegral_congr hswap, lintegral_mul_left_eq_self (μ := μG) (fun h : G ↦
        w h * μN ((fun n : N ↦ (n, h)) ⁻¹' (SemidirectProduct.ofProd ⁻¹' S))) x₀.right, hfin_eq,
      ← lintegral_withDensity_eq_lintegral_mul₀ (measurable_semidirectHaarWeight φ).aemeasurable
        (measurable_measure_prodMk_right hS_m).aemeasurable]
  exact ⟨⟩
end SemidirectHaarIntegralAndProperties

section ExactModularCharacter
variable {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
  [IsTopologicalGroup N] [IsTopologicalGroup G] [LocallyCompactSpace N] [LocallyCompactSpace G]
  [MeasurableSpace N] [BorelSpace N]

omit [LocallyCompactSpace N] [LocallyCompactSpace G] in
private lemma semidirect_iterated_swap {φ : G →* MulAut N}
    {mG : MeasurableSpace G} [OpensMeasurableSpace G]
    {mP : MeasurableSpace (N ⋊[φ] G)} [OpensMeasurableSpace (N ⋊[φ] G)]
    (μN : Measure N) [IsFiniteMeasureOnCompacts μN] (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    (μP : Measure (N ⋊[φ] G)) [IsFiniteMeasureOnCompacts μP] {F : (N ⋊[φ] G) → N → G → ℝ}
    (hF : Continuous fun r : (N ⋊[φ] G) × N × G ↦ F r.1 r.2.1 r.2.2)
    {Mz : Set (N ⋊[φ] G)} (hMz : IsCompact Mz) (hMz_cl : IsClosed Mz)
    {K : Set (N ⋊[φ] G)} (hK : IsCompact K)
    (hzero : ∀ z n g, z ∉ Mz ∨ (⟨n, g⟩ : N ⋊[φ] G) ∉ K → F z n g = 0) :
    ∫ g, (∫ n, (∫ z, F z n g ∂μP) ∂μN) ∂μG = ∫ z, (∫ g, (∫ n, F z n g ∂μN) ∂μG) ∂μP := by
  have hKN := (hK.image SemidirectProduct.continuous_left).closure
  have hKG := (hK.image SemidirectProduct.continuous_right).closure
  have hzero' : ∀ z n g, z ∉ Mz ∨ n ∉ closure (SemidirectProduct.left '' K) ∨
      g ∉ closure (SemidirectProduct.right '' K) → F z n g = 0 := fun z n g h ↦
    h.elim (fun hz ↦ hzero z n g (Or.inl hz)) fun h' ↦ h'.elim
      (fun hn ↦ hzero z n g (Or.inr fun hk ↦ hn (subset_closure ⟨⟨n, g⟩, hk, rfl⟩)))
      (fun hg ↦ hzero z n g (Or.inr fun hk ↦ hg (subset_closure ⟨⟨n, g⟩, hk, rfl⟩)))
  have hswap1 (g : G) : ∫ n, (∫ z, F z n g ∂μP) ∂μN = ∫ z, (∫ n, F z n g ∂μN) ∂μP :=
    (integral_integral_swap_of_hasCompactSupport (f := fun z n ↦ F z n g)
      (hF.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
      (HasCompactSupport.intro' (hMz.prod hKN) (hMz_cl.prod isClosed_closure) fun ⟨z, n⟩ hzn ↦
        hzero' z n g ((Classical.em (z ∈ Mz)).elim
          (fun hz ↦ Or.inr (Or.inl fun hn ↦ hzn ⟨hz, hn⟩)) Or.inl))).symm
  simp_rw [hswap1]
  have hcont_inner : Continuous fun p : G × (N ⋊[φ] G) ↦ ∫ n : N, F p.2 n p.1 ∂μN :=
    continuousOn_univ.mp <| continuousOn_integral_of_compact_support (μ := μN)
      (f := fun (p : G × (N ⋊[φ] G)) (n : N) ↦ F p.2 n p.1) hKN
      (hF.comp (continuous_fst.snd.prodMk (continuous_snd.prodMk continuous_fst.fst))).continuousOn
      fun p n _ hn ↦ hzero' p.2 n p.1 (Or.inr (Or.inl hn))
  refine integral_integral_swap_of_hasCompactSupport (f := fun g z ↦ ∫ n, F z n g ∂μN)
    hcont_inner (HasCompactSupport.intro' (hKG.prod hMz) (isClosed_closure.prod hMz_cl)
      fun ⟨g, z⟩ hgz ↦ by
        have h0 : (fun n : N ↦ F z n g) = 0 := funext fun n ↦ hzero' z n g
          ((Classical.em (z ∈ Mz)).elim (fun hz ↦ Or.inr (Or.inr fun hg ↦ hgz ⟨hg, hz⟩)) Or.inl)
        change ∫ n, F z n g ∂μN = 0; rw [h0]; exact integral_zero _ _)

private lemma semidirect_functional_proportional {φ : G →* MulAut N}
    [SemidirectProduct.ContinuousAction φ] {mG : MeasurableSpace G} [BorelSpace G]
    {mP : MeasurableSpace (N ⋊[φ] G)} [BorelSpace (N ⋊[φ] G)] :
    ∃ c : ℝ, 0 < c ∧ ∀ F : (N ⋊[φ] G) → ℝ, Continuous F → HasCompactSupport F →
      (∫ g, (mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g) : ℝ)⁻¹ *
        (∫ n, F ⟨n, g⟩ ∂(Measure.haar : Measure N)) ∂(Measure.haar : Measure G)) =
        c * ∫ q, F q ∂(Measure.haar : Measure (N ⋊[φ] G)) := by
  let μN : Measure N := Measure.haar; let μG : Measure G := Measure.haar
  let μP : Measure (N ⋊[φ] G) := Measure.haar; let μPinv : Measure (N ⋊[φ] G) := μP.inv
  let w : G → ℝ := fun g ↦ (mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g) : ℝ)⁻¹
  have hw_cont : Continuous w :=
    (NNReal.continuous_coe.comp (continuous_mulEquivHaarChar_continuousMulAut φ)).inv₀
      fun g ↦ NNReal.coe_ne_zero.mpr (mulEquivHaarChar_pos _).ne'
  let Λ : ((N ⋊[φ] G) → ℝ) → ℝ := fun F ↦ ∫ g, w g * (∫ n, F ⟨n, g⟩ ∂μN) ∂μG
  have hΛ_left (z : N ⋊[φ] G) (F : (N ⋊[φ] G) → ℝ) : Λ (fun x ↦ F (z * x)) = Λ F := by
    have hinner (g : G) : ∫ n : N, F (z * ⟨n, g⟩) ∂μN =
        w z.right * ∫ u : N, F ⟨u, z.right * g⟩ ∂μN := by
      have hmul : (fun n : N ↦ F (z * ⟨n, g⟩)) = fun n ↦
          (fun u : N ↦ F ⟨z.left * u, z.right * g⟩)
            (SemidirectProduct.continuousMulAut φ z.right n) := rfl
      rw [hmul, integral_comp_mulEquiv μN (SemidirectProduct.continuousMulAut φ z.right)
        (fun u : N ↦ F ⟨z.left * u, z.right * g⟩), smul_eq_mul,
        integral_mul_left_eq_self (fun u : N ↦ F ⟨u, z.right * g⟩) z.left]
    dsimp only [Λ]; simp_rw [hinner]
    have hpull : (fun g : G ↦ w g * (w z.right * ∫ u, F ⟨u, z.right * g⟩ ∂μN)) =
        fun g : G ↦ w (z.right * g) * ∫ u, F ⟨u, z.right * g⟩ ∂μN := by
      ext g; rw [← mul_assoc]; congr 1
      simp only [w, mulEquivHaarChar_continuousMulAut_mul, NNReal.coe_mul, mul_inv, mul_comm]
    rw [hpull]
    exact integral_mul_left_eq_self (μ := μG) (fun h ↦ w h * ∫ u, F ⟨u, h⟩ ∂μN) z.right
  obtain ⟨⟨g₀, hg₀_cont⟩, hg₀_comp, hg₀_nn, hg₀_one⟩ := exists_continuous_nonneg_pos (1 : N ⋊[φ] G)
  have hg₀_pos : 0 < ∫ q, g₀ q ∂μP :=
    hg₀_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg₀_comp hg₀_nn hg₀_one
  have hΛg₀_pos : 0 < Λ g₀ := by
    have hsl : Continuous fun g : G ↦ ∫ n : N, g₀ ⟨n, g⟩ ∂μN := continuousOn_univ.mp <|
      continuousOn_integral_of_compact_support (μ := μN) (f := fun g n ↦ g₀ ⟨n, g⟩)
        (hg₀_comp.image SemidirectProduct.continuous_left).closure
        (hg₀_cont.comp (SemidirectProduct.continuous_mk continuous_snd continuous_fst)).continuousOn
        fun g n _ hn ↦
          image_eq_zero_of_notMem_tsupport (f := g₀) fun hm ↦ hn (subset_closure ⟨⟨n, g⟩, hm, rfl⟩)
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μG)
      (hw_cont.mul hsl) (HasCompactSupport.intro'
        (hg₀_comp.image SemidirectProduct.continuous_right).closure isClosed_closure fun g hg ↦ by
        have h0 : ∀ n : N, g₀ ⟨n, g⟩ = 0 := fun n ↦
          image_eq_zero_of_notMem_tsupport (f := g₀) fun hm ↦ hg (subset_closure ⟨⟨n, g⟩, hm, rfl⟩)
        simp_rw [h0]; rw [integral_zero, mul_zero])
      (fun g ↦ mul_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg _))
        (integral_nonneg fun n ↦ hg₀_nn ⟨n, g⟩))
      (mul_ne_zero (inv_ne_zero (NNReal.coe_ne_zero.mpr (mulEquivHaarChar_pos _).ne'))
        (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μN)
          (hg₀_cont.comp (SemidirectProduct.continuous_mk continuous_id continuous_const))
          (HasCompactSupport.intro' (hg₀_comp.image SemidirectProduct.continuous_left).closure
            isClosed_closure fun n hn ↦ image_eq_zero_of_notMem_tsupport (f := g₀) fun hm ↦
              hn (subset_closure ⟨⟨n, 1⟩, hm, rfl⟩))
          (fun n ↦ hg₀_nn ⟨n, 1⟩) (show g₀ ⟨1, 1⟩ ≠ 0 from hg₀_one)).ne')
  refine ⟨Λ g₀ / ∫ q, g₀ q ∂μP, div_pos hΛg₀_pos hg₀_pos, fun f hf_cont hf_comp ↦ ?_⟩
  let D : (N ⋊[φ] G) → ℝ := fun x ↦ ∫ z, g₀ (z⁻¹ * x) ∂μPinv
  have hD_cont : Continuous D := continuous_integral_apply_inv_mul hg₀_cont hg₀_comp
  have hD_pos (x) : 0 < D x := by
    have hC : Continuous fun z : N ⋊[φ] G ↦ g₀ (z⁻¹ * x) :=
      hg₀_cont.comp (continuous_inv.mul continuous_const)
    exact (integral_pos_iff_support_of_nonneg (fun z ↦ hg₀_nn (z⁻¹ * x))
      (hC.integrable_of_hasCompactSupport (hg₀_comp.comp_homeomorph
        ((Homeomorph.inv (N ⋊[φ] G)).trans (Homeomorph.mulRight x))))).mpr
      (hC.isOpen_support.measure_pos μPinv ⟨x, by simpa using hg₀_one⟩)
  let Mz : Set (N ⋊[φ] G) :=
    closure ((fun r : (N ⋊[φ] G) × (N ⋊[φ] G) ↦ r.1 * r.2⁻¹) '' (tsupport f ×ˢ tsupport g₀))
  have hMz_comp : IsCompact Mz :=
    ((hf_comp.prod hg₀_comp).image (continuous_fst.mul continuous_snd.inv)).closure
  let F1 : (N ⋊[φ] G) → N → G → ℝ :=
    fun z n g ↦ w g * (f ⟨n, g⟩ * (D ⟨n, g⟩)⁻¹ * g₀ (z⁻¹ * ⟨n, g⟩))
  let F2 : (N ⋊[φ] G) → N → G → ℝ :=
    fun z n g ↦ w g * (f (z * ⟨n, g⟩) * (D (z * ⟨n, g⟩))⁻¹ * g₀ ⟨n, g⟩)
  have hmk : Continuous fun r : (N ⋊[φ] G) × N × G ↦ (⟨r.2.1, r.2.2⟩ : N ⋊[φ] G) :=
    SemidirectProduct.continuous_mk continuous_snd.fst continuous_snd.snd
  have hF1_cont : Continuous fun r : (N ⋊[φ] G) × N × G ↦ F1 r.1 r.2.1 r.2.2 :=
    (hw_cont.comp continuous_snd.snd).mul (((hf_cont.comp hmk).mul
      ((hD_cont.comp hmk).inv₀ fun _ ↦ (hD_pos _).ne')).mul
        (hg₀_cont.comp (continuous_fst.inv.mul hmk)))
  have hF2_cont : Continuous fun r : (N ⋊[φ] G) × N × G ↦ F2 r.1 r.2.1 r.2.2 :=
    (hw_cont.comp continuous_snd.snd).mul (((hf_cont.comp (continuous_fst.mul hmk)).mul
      ((hD_cont.comp (continuous_fst.mul hmk)).inv₀ fun _ ↦ (hD_pos _).ne')).mul
        (hg₀_cont.comp hmk))
  have hF1_zero (z n g) (h : z ∉ Mz ∨ (⟨n, g⟩ : N ⋊[φ] G) ∉ tsupport f) : F1 z n g = 0 := by
    dsimp only [F1]
    by_cases hx : (⟨n, g⟩ : N ⋊[φ] G) ∈ tsupport f
    · have hg0 : g₀ (z⁻¹ * ⟨n, g⟩) = 0 := image_eq_zero_of_notMem_tsupport (f := g₀) fun hgz ↦
        h.resolve_right (not_not.mpr hx)
          (subset_closure ⟨(⟨n, g⟩, z⁻¹ * ⟨n, g⟩), ⟨hx, hgz⟩, by group⟩)
      rw [hg0, mul_zero, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (f := f) hx, zero_mul, zero_mul, mul_zero]
  have hF2_zero (z n g) (h : z ∉ Mz ∨ (⟨n, g⟩ : N ⋊[φ] G) ∉ tsupport g₀) : F2 z n g = 0 := by
    dsimp only [F2]
    by_cases hx : (⟨n, g⟩ : N ⋊[φ] G) ∈ tsupport g₀
    · have hf0 : f (z * ⟨n, g⟩) = 0 := image_eq_zero_of_notMem_tsupport (f := f) fun hfz ↦
        h.resolve_right (not_not.mpr hx)
          (subset_closure ⟨(z * ⟨n, g⟩, ⟨n, g⟩), ⟨hfz, hx⟩, by group⟩)
      rw [hf0, zero_mul, zero_mul, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (f := g₀) hx, mul_zero, mul_zero]
  have hΛ_f : Λ f = (∫ z, f z * (D z)⁻¹ ∂μPinv) * Λ g₀ := by
    calc Λ f = ∫ g, w g * ∫ n, f ⟨n, g⟩ * (D ⟨n, g⟩)⁻¹ * D ⟨n, g⟩ ∂μN ∂μG := by
          refine integral_congr_ae (ae_of_all _ fun g ↦ congrArg (w g * ·) <|
            integral_congr_ae (ae_of_all _ fun n ↦ ?_))
          dsimp only
          rw [mul_assoc, inv_mul_cancel₀ (hD_pos ⟨n, g⟩).ne', mul_one]
      _ = ∫ g, ∫ n, ∫ z, F1 z n g ∂μPinv ∂μN ∂μG := by
          refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
          dsimp only; rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun n ↦ ?_)
          dsimp only [F1, D]; rw [← integral_const_mul, ← integral_const_mul]
      _ = ∫ z, ∫ g, ∫ n, F1 z n g ∂μN ∂μG ∂μPinv :=
          semidirect_iterated_swap μN μG μPinv hF1_cont hMz_comp isClosed_closure hf_comp hF1_zero
      _ = ∫ z, ∫ g, ∫ n, F2 z n g ∂μN ∂μG ∂μPinv := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          have hl : (∫ g, ∫ n, F1 z n g ∂μN ∂μG) =
              Λ (fun x ↦ f x * (D x)⁻¹ * g₀ (z⁻¹ * x)) := by simp only [Λ, F1, ← integral_const_mul]
          have hr : (∫ g, ∫ n, F2 z n g ∂μN ∂μG) =
              Λ (fun x ↦ f (z * x) * (D (z * x))⁻¹ * g₀ x) := by
            simp only [Λ, F2, ← integral_const_mul]
          rw [hl, hr, ← hΛ_left z (fun x ↦ f x * (D x)⁻¹ * g₀ (z⁻¹ * x))]
          have hfn : (fun x : N ⋊[φ] G ↦ f (z * x) * (D (z * x))⁻¹ * g₀ (z⁻¹ * (z * x))) =
              fun x ↦ f (z * x) * (D (z * x))⁻¹ * g₀ x := by
            ext x; rw [inv_mul_cancel_left]
          rw [hfn]
      _ = ∫ g, ∫ n, ∫ z, F2 z n g ∂μPinv ∂μN ∂μG :=
          (semidirect_iterated_swap μN μG μPinv hF2_cont hMz_comp isClosed_closure
            hg₀_comp hF2_zero).symm
      _ = (∫ z, f z * (D z)⁻¹ ∂μPinv) * Λ g₀ := by
          have hrw (n g) : ∫ z, F2 z n g ∂μPinv =
              (∫ z, f z * (D z)⁻¹ ∂μPinv) * (w g * g₀ ⟨n, g⟩) := by
            have hF2_rw : (fun z : N ⋊[φ] G ↦ F2 z n g) = fun z ↦
                (w g * g₀ ⟨n, g⟩) * (f (z * ⟨n, g⟩) * (D (z * ⟨n, g⟩))⁻¹) := by
              ext z; simp only [F2]; ring
            rw [hF2_rw, integral_const_mul,
              integral_mul_right_eq_self (μ := μPinv) (fun z ↦ f z * (D z)⁻¹) ⟨n, g⟩]; ring
          simp_rw [hrw, integral_const_mul]; rfl
  change Λ f = (Λ g₀ / ∫ q, g₀ q ∂μP) * ∫ q, f q ∂μP
  rw [hΛ_f, Measure.integral_isMulLeftInvariant_isMulRightInvariant_combo
    (μ := μP) (ν := μPinv) hf_cont hf_comp hg₀_cont hg₀_comp hg₀_nn hg₀_one]
  change (∫ z, f z * (D z)⁻¹ ∂μPinv) * Λ g₀ =
    (Λ g₀ / ∫ q, g₀ q ∂μP) * ((∫ y, f y * (D y)⁻¹ ∂μPinv) * ∫ x, g₀ x ∂μP)
  field_simp [hg₀_pos.ne']

private lemma modularCharacter_semidirectProduct_aux {φ : G →* MulAut N}
    [SemidirectProduct.ContinuousAction φ] {mG : MeasurableSpace G} [instBG : BorelSpace G]
    {mP : MeasurableSpace (N ⋊[φ] G)} [instBP : BorelSpace (N ⋊[φ] G)] (x₁ : N ⋊[φ] G) :
    Measure.modularCharacter x₁ =
      Measure.modularCharacter x₁.left *
        mulEquivHaarChar (SemidirectProduct.continuousMulAut φ x₁.right) *
          Measure.modularCharacter x₁.right := by
  let μN : Measure N := Measure.haar; let μG : Measure G := Measure.haar
  let μP : Measure (N ⋊[φ] G) := Measure.haar
  let w : G → ℝ := fun g ↦ (mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g) : ℝ)⁻¹
  have hw_cont : Continuous w :=
    (NNReal.continuous_coe.comp (continuous_mulEquivHaarChar_continuousMulAut φ)).inv₀
      fun g ↦ NNReal.coe_ne_zero.mpr (mulEquivHaarChar_pos _).ne'
  obtain ⟨c, hc_pos, hc_eq⟩ := semidirect_functional_proportional (N := N) (G := G) (φ := φ)
  obtain ⟨⟨fN, hfN_cont⟩, hfN_comp, hfN_nn, hfN_one⟩ := exists_continuous_nonneg_pos (1 : N)
  obtain ⟨⟨fG, hfG_cont⟩, hfG_comp, hfG_nn, hfG_one⟩ := exists_continuous_nonneg_pos (1 : G)
  have hIN_pos : 0 < ∫ n, fN n ∂μN :=
    hfN_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfN_comp hfN_nn hfN_one
  let hG_fun : G → ℝ := fun g ↦ w g * fG g
  have hhG_cont : Continuous hG_fun := hw_cont.mul hfG_cont
  have hhG_comp : HasCompactSupport hG_fun := hfG_comp.mul_left
  have hIG_pos : 0 < ∫ g, hG_fun g ∂μG :=
    hhG_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hhG_comp
      (fun g ↦ mul_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg _)) (hfG_nn g))
      (mul_ne_zero (inv_ne_zero (NNReal.coe_ne_zero.mpr (mulEquivHaarChar_pos _).ne')) hfG_one)
  let F : (N ⋊[φ] G) → ℝ := fun x ↦ fN x.left * fG x.right
  have hF_cont : Continuous F :=
    (hfN_cont.comp SemidirectProduct.continuous_left).mul
      (hfG_cont.comp SemidirectProduct.continuous_right)
  have hF_comp : HasCompactSupport F := HasCompactSupport.intro'
    ((hfN_comp.prod hfG_comp).image SemidirectProduct.continuous_ofProd).closure
    isClosed_closure fun x hx ↦ by
    by_cases hxN : x.left ∈ tsupport fN
    · have hxG : x.right ∉ tsupport fG := fun hG ↦ hx (subset_closure
        ⟨(x.left, x.right), ⟨hxN, hG⟩, by rw [SemidirectProduct.ofProd_def]⟩)
      rw [show F x = fN x.left * fG x.right from rfl,
        image_eq_zero_of_notMem_tsupport hxG, mul_zero]
    · rw [show F x = fN x.left * fG x.right from rfl,
        image_eq_zero_of_notMem_tsupport hxN, zero_mul]
  have hF_pos : 0 < ∫ q, F q ∂μP :=
    hF_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hF_comp
      (fun q ↦ mul_nonneg (hfN_nn q.left) (hfG_nn q.right))
      (show F ⟨1, 1⟩ ≠ 0 from mul_ne_zero hfN_one hfG_one)
  have hΛF : c * ∫ q, F q ∂μP = (∫ n, fN n ∂μN) * (∫ g, hG_fun g ∂μG) := by
    rw [← hc_eq F hF_cont hF_comp]
    simp only [F, hG_fun, integral_mul_const, ← integral_const_mul, w]; congr 1 with g; ring
  have hΛF_tr : c * ∫ q, F (q * x₁) ∂μP =
      ((Measure.modularCharacter x₁.left : ℝ) *
        (mulEquivHaarChar (SemidirectProduct.continuousMulAut φ x₁.right) : ℝ) *
          (Measure.modularCharacter x₁.right : ℝ)) *
        ((∫ n, fN n ∂μN) * (∫ g, hG_fun g ∂μG)) := by
    rw [← hc_eq (fun q ↦ F (q * x₁)) (hF_cont.comp (continuous_id.mul continuous_const))
      (hF_comp.comp_homeomorph (Homeomorph.mulRight x₁))]
    have hinner (g : G) : ∫ n : N, F (⟨n, g⟩ * x₁) ∂μN =
        (Measure.modularCharacter x₁.left : ℝ) * (∫ n, fN n ∂μN) * fG (g * x₁.right) := by
      rw [show (fun n : N ↦ F (⟨n, g⟩ * x₁)) = fun n : N ↦
          fN (n * SemidirectProduct.continuousMulAut φ g x₁.left) * fG (g * x₁.right) from rfl,
        integral_mul_const,
        TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μN) hfN_cont hfN_comp
          (SemidirectProduct.continuousMulAut φ g x₁.left),
        modularCharacter_continuousMulEquiv]
      simp only [smul_eq_mul]
    have houter : (fun g : G ↦ w g * ∫ n : N, F (⟨n, g⟩ * x₁) ∂μN) = fun g : G ↦
        ((Measure.modularCharacter x₁.left : ℝ) *
          (mulEquivHaarChar (SemidirectProduct.continuousMulAut φ x₁.right) : ℝ) *
            (∫ n, fN n ∂μN)) * hG_fun (g * x₁.right) := by
      ext g; rw [hinner g]
      have hpos : (mulEquivHaarChar (SemidirectProduct.continuousMulAut φ x₁.right) : ℝ) ≠ 0 :=
        NNReal.coe_ne_zero.mpr (mulEquivHaarChar_pos _).ne'
      have hw_tr : w g = (mulEquivHaarChar (SemidirectProduct.continuousMulAut φ x₁.right) : ℝ) *
          w (g * x₁.right) := by
        simp only [w, mulEquivHaarChar_continuousMulAut_mul, NNReal.coe_mul, mul_inv]
        field_simp [hpos]
      rw [hw_tr]; simp only [hG_fun]; ring
    rw [houter, integral_const_mul,
      TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μG) hhG_cont hhG_comp x₁.right]
    simp only [smul_eq_mul]; ring
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_mul,
    TauCeti.modularCharacter_eq_integral_div hF_cont hF_comp hF_pos.ne' x₁,
    ← mul_div_mul_left (∫ q, F (q * x₁) ∂μP) (∫ q, F q ∂μP) hc_pos.ne',
    hΛF_tr, hΛF, mul_div_cancel_right₀ _ (mul_ne_zero hIN_pos.ne' hIG_pos.ne')]

/-- **Exact modular character of a topological semidirect product**: for locally compact
topological groups `N` and `G` and a jointly continuous twisting action `φ : G →* MulAut N`,
`Δ_{N ⋊[φ] G}(n, g) = Δ_N(n) · δ(φ(g)) · Δ_G(g)`. -/
theorem modularCharacter_semidirectProduct (φ : G →* MulAut N)
    [SemidirectProduct.ContinuousAction φ] (x : N ⋊[φ] G) :
    Measure.modularCharacter x =
      Measure.modularCharacter x.left *
        mulEquivHaarChar (SemidirectProduct.continuousMulAut φ x.right) *
          Measure.modularCharacter x.right := by
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace (N ⋊[φ] G) := borel (N ⋊[φ] G); have _ : BorelSpace (N ⋊[φ] G) := ⟨rfl⟩
  exact modularCharacter_semidirectProduct_aux x
end ExactModularCharacter
end HaarAndModulus

/-! ### 5. Unimodularity Criteria and Compact-Top Unimodularity -/

section Unimodularity
variable {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
  [IsTopologicalGroup N] [IsTopologicalGroup G] [LocallyCompactSpace N] [LocallyCompactSpace G]
  [MeasurableSpace N] [BorelSpace N]

private lemma modularCharacter_eq_one_of_isMulRightInvariant {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (h : H) : Measure.modularCharacter h = 1 := by
  obtain ⟨⟨f, hf⟩, hfc, hfnn, hf1⟩ := exists_continuous_nonneg_pos (1 : H)
  have hf0 : ∫ y, f y ∂μ ≠ 0 :=
    (hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hfnn hf1).ne'
  apply NNReal.eq
  rw [TauCeti.modularCharacter_eq_integral_div hf hfc hf0 h, integral_mul_right_eq_self,
    div_self hf0, NNReal.coe_one]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
private lemma nnreal_eq_one_of_compact_continuous_hom [CompactSpace G] (χ : G →* ℝ≥0)
    (hχ_cont : Continuous χ) (hχ_pos : ∀ g, 0 < (χ g : ℝ)) (g₀ : G) : χ g₀ = 1 := by
  by_contra hne
  obtain ⟨C, hC⟩ := (isCompact_range (NNReal.continuous_coe.comp hχ_cont)).isBounded.exists_norm_le
  rcases lt_trichotomy (χ g₀ : ℝ) 1 with hlt | heq | hgt
  · obtain ⟨n, hn⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt
      ((one_lt_inv₀ (hχ_pos g₀)).mpr hlt)) (max C 0 + 1)).exists
    have hle := hC (((χ g₀ : ℝ)⁻¹) ^ n) ⟨(g₀⁻¹) ^ n, by simp [map_pow, map_inv]⟩
    rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (hχ_pos g₀).le) n)] at hle
    linarith [le_max_left C 0]
  · exact hne (NNReal.eq heq)
  · obtain ⟨n, hn⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hgt)
      (max C 0 + 1)).exists
    have hle := hC ((χ g₀ : ℝ) ^ n) ⟨g₀ ^ n, by simp [map_pow]⟩
    rw [Real.norm_of_nonneg (pow_nonneg (hχ_pos g₀).le n)] at hle; linarith [le_max_left C 0]

/-- Unimodularity of `N ⋊[φ] G` is equivalent to unimodularity of `N` and `δ(φ g) · Δ_G(g) = 1`. -/
theorem modularCharacter_semidirectProduct_eq_one_iff (φ : G →* MulAut N)
    [SemidirectProduct.ContinuousAction φ] :
    (∀ x : N ⋊[φ] G, Measure.modularCharacter x = 1) ↔
      (∀ n : N, Measure.modularCharacter n = 1) ∧
        ∀ g : G, mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g) *
          Measure.modularCharacter g = 1 := by
  refine ⟨fun h ↦ ⟨fun n ↦ ?_, fun g ↦ ?_⟩, fun ⟨hN, hG⟩ x ↦ ?_⟩
  · simpa [modularCharacter_semidirectProduct, mul_assoc] using h ⟨n, 1⟩
  · simpa [modularCharacter_semidirectProduct, mul_assoc] using h ⟨1, g⟩
  · rw [modularCharacter_semidirectProduct, hN x.left, one_mul, hG x.right]

/-- When `N` and `G` are unimodular, `N ⋊[φ] G` is unimodular iff `δ(φ g) = 1` for all `g`. -/
theorem modularCharacter_semidirectProduct_eq_one_iff_of_unimodular (φ : G →* MulAut N)
    [SemidirectProduct.ContinuousAction φ] (hN : ∀ n : N, Measure.modularCharacter n = 1)
    (hG : ∀ g : G, Measure.modularCharacter g = 1) :
    (∀ x : N ⋊[φ] G, Measure.modularCharacter x = 1) ↔
      ∀ g : G, mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g) = 1 := by
  rw [modularCharacter_semidirectProduct_eq_one_iff]; simp [hN, hG]

omit [LocallyCompactSpace G] in
/-- Right-invariance of `semidirectHaarMeasure φ μN μG` when `N` is unimodular and `δ ∘ φ = 1`. -/
theorem isMulRightInvariant_semidirectHaarMeasure [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopologyEither N G] (φ : G →* MulAut N)
    [SemidirectProduct.ContinuousAction φ] (μN : Measure N) (μG : Measure G)
    [μN.IsHaarMeasure] [μN.Regular] [SigmaFinite μN] [μG.IsMulRightInvariant] [SigmaFinite μG]
    (hN : ∀ n : N, Measure.modularCharacter n = 1)
    (hφ : ∀ g : G, mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g) = 1) :
    (semidirectHaarMeasure φ μN μG).IsMulRightInvariant := by
  have hwt : (fun g : G ↦
      ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g))⁻¹ : ℝ≥0∞)) = 1 := by
    ext g; simp [hφ g]
  rw [show semidirectHaarMeasure φ μN μG = (μN.prod μG).map SemidirectProduct.ofProd by
    rw [semidirectHaarMeasure_def, hwt, withDensity_one], ← forall_measure_preimage_mul_right_iff]
  intro x₁ S hS
  have hpre_m : MeasurableSet (SemidirectProduct.ofProd ⁻¹' ((· * x₁) ⁻¹' S)) :=
    (hS.preimage (continuous_mul_const x₁).measurable).preimage SemidirectProduct.measurable_ofProd
  have hS_m : MeasurableSet (SemidirectProduct.ofProd ⁻¹' S) :=
    hS.preimage SemidirectProduct.measurable_ofProd
  rw [Measure.map_apply SemidirectProduct.measurable_ofProd
      (hS.preimage (continuous_mul_const x₁).measurable),
    Measure.map_apply SemidirectProduct.measurable_ofProd hS,
    Measure.prod_apply_symm hpre_m, Measure.prod_apply_symm hS_m]
  have hinner (g : G) : μN ((fun n : N ↦ (n, g)) ⁻¹'
      (SemidirectProduct.ofProd ⁻¹' ((· * x₁) ⁻¹' S))) =
      μN ((fun n : N ↦ (n, g * x₁.right)) ⁻¹' (SemidirectProduct.ofProd ⁻¹' S)) := by
    have hset : ((fun n : N ↦ (n, g)) ⁻¹' (SemidirectProduct.ofProd ⁻¹' ((· * x₁) ⁻¹' S))) =
        (· * SemidirectProduct.continuousMulAut φ g x₁.left) ⁻¹'
          ((fun n : N ↦ (n, g * x₁.right)) ⁻¹' (SemidirectProduct.ofProd ⁻¹' S)) := by
      ext n; simp only [mem_preimage]
      have heq : SemidirectProduct.ofProd (n, g) * x₁ = SemidirectProduct.ofProd
          (n * SemidirectProduct.continuousMulAut φ g x₁.left, g * x₁.right) := by
        ext <;> simp [SemidirectProduct.ofProd_def]
      rw [heq]
    rw [hset, Measure.measure_preimage_mul_right_eq_modularCharacter_mul_of_regular,
      hN (SemidirectProduct.continuousMulAut φ g x₁.left), ENNReal.coe_one, one_mul]
  simp_rw [hinner]
  exact lintegral_mul_right_eq_self
    (fun h : G ↦ μN ((fun n : N ↦ (n, h)) ⁻¹' (SemidirectProduct.ofProd ⁻¹' S))) x₁.right

/-- Under unimodularity of `N` and `G`, `semidirectHaarMeasure φ μN μG` is right-invariant iff
`mulEquivHaarChar (continuousMulAut φ g) = 1` for all `g : G`. -/
theorem isMulRightInvariant_semidirectHaarMeasure_iff [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopologyEither N G] (φ : G →* MulAut N)
    [SemidirectProduct.ContinuousAction φ] (μN : Measure N) (μG : Measure G)
    [μN.IsHaarMeasure] [μN.Regular] [SigmaFinite μN]
    [μG.IsHaarMeasure] [μG.Regular] [SigmaFinite μG]
    (hN : ∀ n : N, Measure.modularCharacter n = 1) (hG : ∀ g : G, Measure.modularCharacter g = 1) :
    (semidirectHaarMeasure φ μN μG).IsMulRightInvariant ↔
      ∀ g : G, mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g) = 1 := by
  have _ := isHaarMeasure_semidirectHaarMeasure φ μN μG
  have _ : μG.IsMulRightInvariant := ⟨fun g ↦ by
    rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular μG g, hG g, one_smul]⟩
  exact ⟨fun _ g ↦ (modularCharacter_semidirectProduct_eq_one_iff_of_unimodular φ hN hG).mp
      (modularCharacter_eq_one_of_isMulRightInvariant (semidirectHaarMeasure φ μN μG)) g,
    fun hφ ↦ isMulRightInvariant_semidirectHaarMeasure φ μN μG hN hφ⟩

/-- Continuous automorphism actions of a compact group `G` preserve Haar measure on `N`. -/
theorem mulEquivHaarChar_continuousMulAut_eq_one_of_compactSpace [CompactSpace G]
    (φ : G →* MulAut N) [SemidirectProduct.ContinuousAction φ] (g : G) :
    mulEquivHaarChar (SemidirectProduct.continuousMulAut φ g) = 1 :=
  nnreal_eq_one_of_compact_continuous_hom (semidirectHaarCharHom φ)
    (continuous_mulEquivHaarChar_continuousMulAut φ)
    (fun _ ↦ NNReal.coe_pos.mpr (mulEquivHaarChar_pos _)) g

/-- If `N` is unimodular and `G` is compact, then `N ⋊[φ] G` is unimodular. -/
theorem modularCharacter_semidirectProduct_eq_one_of_compactSpace [CompactSpace G]
    (φ : G →* MulAut N) [SemidirectProduct.ContinuousAction φ]
    (hN : ∀ n : N, Measure.modularCharacter n = 1) (x : N ⋊[φ] G) :
    Measure.modularCharacter x = 1 := by
  have hG (g : G) : Measure.modularCharacter g = 1 :=
    nnreal_eq_one_of_compact_continuous_hom Measure.modularCharacter
      TauCeti.continuous_modularCharacter (fun h ↦ NNReal.coe_pos.mpr
        (TauCeti.modularCharacter_apply h ▸ Measure.modularCharacterFun_pos h)) g
  exact (modularCharacter_semidirectProduct_eq_one_iff_of_unimodular φ hN hG).mpr
    (mulEquivHaarChar_continuousMulAut_eq_one_of_compactSpace φ) x

/-- If `N` is unimodular and `G` is compact, then `semidirectHaarMeasure φ μN μG` is
right-invariant. -/
theorem isMulRightInvariant_semidirectHaarMeasure_of_compactSpace [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopologyEither N G]
    (φ : G →* MulAut N) [SemidirectProduct.ContinuousAction φ] (μN : Measure N)
    (μG : Measure G) [μN.IsHaarMeasure] [μN.Regular] [SigmaFinite μN] [μG.IsHaarMeasure]
    (hN : ∀ n : N, Measure.modularCharacter n = 1) :
    (semidirectHaarMeasure φ μN μG).IsMulRightInvariant := by
  have _ := Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μG
  exact isMulRightInvariant_semidirectHaarMeasure φ μN μG hN
    (mulEquivHaarChar_continuousMulAut_eq_one_of_compactSpace φ)
end Unimodularity

/-! ### 6. Compact Semidirect Probability Haar and Internal Semidirect Fubini Identity -/

section CompactSemidirectHaarProb

variable {N H : Type*} [Group N] [Group H] [TopologicalSpace N] [TopologicalSpace H]
  [IsTopologicalGroup N] [IsTopologicalGroup H] [CompactSpace N] [CompactSpace H]
  [MeasurableSpace N] [MeasurableSpace H] [BorelSpace N] [BorelSpace H]
  [SecondCountableTopologyEither N H]

private lemma regular_haarProb (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : (TauCeti.haarProb G).Regular := by
  rw [TauCeti.haarProb_def]; exact Regular.smul (ENNReal.inv_ne_top.mpr (NeZero.ne _))

/-- On a compact semidirect product `N ⋊[φ] H` (with `[SecondCountableTopologyEither N H]`),
`TauCeti.haarProb (N ⋊[φ] H) = ((TauCeti.haarProb N).prod (TauCeti.haarProb H)).map ofProd`. -/
theorem haarProb_semidirectProduct_eq_map_prod (φ : H →* MulAut N)
    [SemidirectProduct.ContinuousAction φ] :
    TauCeti.haarProb (N ⋊[φ] H) =
      ((TauCeti.haarProb N).prod (TauCeti.haarProb H)).map SemidirectProduct.ofProd := by
  have hwt : (fun h : H ↦
      ((mulEquivHaarChar (SemidirectProduct.continuousMulAut φ h))⁻¹ : ℝ≥0∞)) = 1 := by
    ext h; simp [mulEquivHaarChar_continuousMulAut_eq_one_of_compactSpace]
  have hsd_eq : semidirectHaarMeasure φ (TauCeti.haarProb N) (TauCeti.haarProb H) =
      ((TauCeti.haarProb N).prod (TauCeti.haarProb H)).map SemidirectProduct.ofProd := by
    rw [semidirectHaarMeasure_def, hwt, withDensity_one]
  have _ : (TauCeti.haarProb N).Regular := regular_haarProb N
  have hhaar := isHaarMeasure_semidirectHaarMeasure φ (TauCeti.haarProb N) (TauCeti.haarProb H)
  have _ : (((TauCeti.haarProb N).prod (TauCeti.haarProb H)).map
      (SemidirectProduct.ofProd (φ := φ))).IsMulLeftInvariant :=
    hsd_eq ▸ hhaar.toIsMulLeftInvariant
  refine (Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ ?_).symm
  rw [Measure.map_apply SemidirectProduct.measurable_ofProd MeasurableSet.univ, preimage_univ,
    measure_univ, measure_univ]

/-- Lower Lebesgue integral Fubini formula for `TauCeti.haarProb (N ⋊[φ] H)`. -/
theorem lintegral_haarProb_semidirectProduct (φ : H →* MulAut N)
    [SemidirectProduct.ContinuousAction φ] {f : (N ⋊[φ] H) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂TauCeti.haarProb (N ⋊[φ] H) =
      ∫⁻ n, ∫⁻ h, f ⟨n, h⟩ ∂TauCeti.haarProb H ∂TauCeti.haarProb N := by
  rw [haarProb_semidirectProduct_eq_map_prod, ← SemidirectProduct.coe_measurableEquivProd_symm,
    lintegral_map_equiv]
  exact lintegral_prod _
    (hf.comp SemidirectProduct.measurableEquivProd.symm.measurable).aemeasurable

/-- Swapped lower Lebesgue integral Fubini formula for `TauCeti.haarProb (N ⋊[φ] H)`. -/
theorem lintegral_haarProb_semidirectProduct_symm (φ : H →* MulAut N)
    [SemidirectProduct.ContinuousAction φ] {f : (N ⋊[φ] H) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂TauCeti.haarProb (N ⋊[φ] H) =
      ∫⁻ h, ∫⁻ n, f ⟨n, h⟩ ∂TauCeti.haarProb N ∂TauCeti.haarProb H := by
  rw [haarProb_semidirectProduct_eq_map_prod, ← SemidirectProduct.coe_measurableEquivProd_symm,
    lintegral_map_equiv]
  exact lintegral_prod_symm _
    (hf.comp SemidirectProduct.measurableEquivProd.symm.measurable).aemeasurable

private lemma integrable_prod_of_haarProb_semidirect {E : Type*} [NormedAddCommGroup E]
    (φ : H →* MulAut N) [SemidirectProduct.ContinuousAction φ] {f : (N ⋊[φ] H) → E}
    (hf : Integrable f (TauCeti.haarProb (N ⋊[φ] H))) :
    Integrable (fun p : N × H ↦ f ⟨p.1, p.2⟩) ((TauCeti.haarProb N).prod (TauCeti.haarProb H)) := by
  rw [haarProb_semidirectProduct_eq_map_prod] at hf
  exact (SemidirectProduct.measurableEmbedding_ofProd.integrable_map_iff.mp hf).congr
    (.of_forall fun p ↦ by simp [SemidirectProduct.ofProd_def])

/-- Bochner integral Fubini formula for `TauCeti.haarProb (N ⋊[φ] H)`. -/
theorem integral_haarProb_semidirectProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : H →* MulAut N) [SemidirectProduct.ContinuousAction φ] {f : (N ⋊[φ] H) → E}
    (hf : Integrable f (TauCeti.haarProb (N ⋊[φ] H))) :
    ∫ x, f x ∂TauCeti.haarProb (N ⋊[φ] H) =
      ∫ n, ∫ h, f ⟨n, h⟩ ∂TauCeti.haarProb H ∂TauCeti.haarProb N := by
  have hf_prod := integrable_prod_of_haarProb_semidirect φ hf
  rw [haarProb_semidirectProduct_eq_map_prod, ← SemidirectProduct.coe_measurableEquivProd_symm,
    integral_map_equiv]
  exact integral_prod _ hf_prod

/-- Swapped Bochner integral Fubini formula for `TauCeti.haarProb (N ⋊[φ] H)`. -/
theorem integral_haarProb_semidirectProduct_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : H →* MulAut N) [SemidirectProduct.ContinuousAction φ]
    {f : (N ⋊[φ] H) → E} (hf : Integrable f (TauCeti.haarProb (N ⋊[φ] H))) :
    ∫ x, f x ∂TauCeti.haarProb (N ⋊[φ] H) =
      ∫ h, ∫ n, f ⟨n, h⟩ ∂TauCeti.haarProb N ∂TauCeti.haarProb H := by
  have hf_prod := integrable_prod_of_haarProb_semidirect φ hf
  rw [haarProb_semidirectProduct_eq_map_prod, ← SemidirectProduct.coe_measurableEquivProd_symm,
    integral_map_equiv]
  exact integral_prod_symm _ hf_prod

end CompactSemidirectHaarProb
end MeasureTheory

namespace Subgroup

/-- Complementary subgroups from `N.Normal`, `N ⊓ H = ⊥`, and `N ⊔ H = ⊤`. -/
theorem isComplement'_of_normal_inf_sup {K : Type*} [Group K] (N H : Subgroup K) [N.Normal]
    (hinf : N ⊓ H = ⊥) (hsup : N ⊔ H = ⊤) : N.IsComplement' H := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hinf) ?_
  rw [← Subgroup.normal_mul, hsup, Subgroup.coe_top]

/-- Complementary subgroups from `N ⊓ H = ⊥` and surjective factorization
`∀ k : K, ∃ n ∈ N, ∃ h ∈ H, n * h = k`. -/
theorem isComplement'_of_inf_bot_of_exists_mul {K : Type*} [Group K] (N H : Subgroup K)
    (hinf : N ⊓ H = ⊥) (hmul : ∀ k : K, ∃ n ∈ N, ∃ h ∈ H, n * h = k) : N.IsComplement' H := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hinf) ?_
  ext k; simpa [Set.mem_mul] using hmul k

end Subgroup

namespace SemidirectProduct
section InternalSemidirect

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- The conjugation action of `H` on a normal subgroup `N` of a topological group `K` is jointly
continuous. -/
instance instContinuousActionConjNormalSubtype (N H : Subgroup K) [N.Normal] :
    ContinuousAction ((MulAut.conjNormal (G := K) (H := N)).comp H.subtype) where
  continuous_apply := continuous_induced_rng.mpr <| by
    have hfun : Subtype.val ∘ (fun p : H × N ↦
        (MulAut.conjNormal (G := K) (H := N)).comp H.subtype p.1 p.2) =
        fun p : H × N ↦ (p.1 : K) * (p.2 : K) * (p.1 : K)⁻¹ := by
      ext p; simp [MulAut.conjNormal_apply]
    rw [hfun]
    exact ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)).mul
      (continuous_subtypeVal.comp continuous_fst).inv

/-- **Internal semidirect product topological group isomorphism**: when `N` and `H` are compact
complementary subgroups of a Hausdorff topological group `K` with `N` normal, `⟨n, h⟩ ↦ n * h` is
a topological group isomorphism `(N ⋊[MulAut.conjNormal.comp H.subtype] H) ≃ₜ* K`. -/
noncomputable def internalContinuousMulEquiv [T2Space K] (N H : Subgroup K) [N.Normal]
    [CompactSpace N] [CompactSpace H] (hcomp : N.IsComplement' H) :
    (N ⋊[(MulAut.conjNormal (G := K) (H := N)).comp H.subtype] H) ≃ₜ* K :=
  let f : (N ⋊[(MulAut.conjNormal (G := K) (H := N)).comp H.subtype] H) →* K :=
    SemidirectProduct.lift N.subtype H.subtype (fun h ↦ by ext n; simp)
  let e : (N ⋊[(MulAut.conjNormal (G := K) (H := N)).comp H.subtype] H) ≃* K :=
    MulEquiv.ofBijective f ((SemidirectProduct.equivProd.bijective_comp _).mpr hcomp)
  let hcont : Continuous e :=
    (continuous_subtypeVal.comp SemidirectProduct.continuous_left).mul
      (continuous_subtypeVal.comp SemidirectProduct.continuous_right)
  { toMulEquiv := e
    continuous_toFun := hcont
    continuous_invFun := (hcont.homeoOfEquivCompactToT2 (f := e.toEquiv)).continuous_invFun }

theorem internalContinuousMulEquiv_def [T2Space K] (N H : Subgroup K) [N.Normal]
    [CompactSpace N] [CompactSpace H] (hcomp : N.IsComplement' H) :
    ⇑(internalContinuousMulEquiv N H hcomp) =
      fun x : N ⋊[(MulAut.conjNormal (G := K) (H := N)).comp H.subtype] H ↦
        (x.left : K) * (x.right : K) := rfl

@[simp, grind =] theorem internalContinuousMulEquiv_apply [T2Space K] (N H : Subgroup K) [N.Normal]
    [CompactSpace N] [CompactSpace H] (hcomp : N.IsComplement' H)
    (x : N ⋊[(MulAut.conjNormal (G := K) (H := N)).comp H.subtype] H) :
    internalContinuousMulEquiv N H hcomp x = (x.left : K) * (x.right : K) := rfl

@[simp, grind =] theorem internalContinuousMulEquiv_symm_mul [T2Space K] (N H : Subgroup K)
    [N.Normal] [CompactSpace N] [CompactSpace H] (hcomp : N.IsComplement' H) (n : N) (h : H) :
    (internalContinuousMulEquiv N H hcomp).symm ((n : K) * (h : K)) = ⟨n, h⟩ :=
  (internalContinuousMulEquiv N H hcomp).injective
    (by rw [ContinuousMulEquiv.apply_symm_apply]; rfl)

theorem internalContinuousMulEquiv_symm_apply_mul [T2Space K] (N H : Subgroup K) [N.Normal]
    [CompactSpace N] [CompactSpace H] (hcomp : N.IsComplement' H) (k : K) :
    (((internalContinuousMulEquiv N H hcomp).symm k).left : K) *
      (((internalContinuousMulEquiv N H hcomp).symm k).right : K) = k :=
  (internalContinuousMulEquiv N H hcomp).apply_symm_apply k

end InternalSemidirect
end SemidirectProduct

namespace MeasureTheory
section InternalSemidirectHaarProb

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (N H : Subgroup K) [N.Normal]
  [CompactSpace N] [CompactSpace H] [SecondCountableTopologyEither N H]

private noncomputable def internalSemidirectMeasurableEquiv (hcomp : N.IsComplement' H) :
    (N × H) ≃ᵐ K :=
  SemidirectProduct.measurableEquivProd.symm.trans
    (SemidirectProduct.internalContinuousMulEquiv N H hcomp).toHomeomorph.toMeasurableEquiv

/-- When `K` is a compact Hausdorff topological group with complementary compact subgroups `N`
and `H` (`N` normal, at least one second-countable), `TauCeti.haarProb K` is the pushforward of
`(TauCeti.haarProb N).prod (TauCeti.haarProb H)` along `(n, h) ↦ (n : K) * (h : K)`. -/
theorem haarProb_eq_map_internalSemidirect_of_isComplement' (hcomp : N.IsComplement' H) :
    TauCeti.haarProb K =
      ((TauCeti.haarProb N).prod (TauCeti.haarProb H)).map
        (fun p : N × H ↦ (p.1 : K) * (p.2 : K)) := by
  let e := SemidirectProduct.internalContinuousMulEquiv N H hcomp
  have he_m : Measurable ⇑e := e.continuous_toFun.measurable
  have he_map : (TauCeti.haarProb
      (N ⋊[(MulAut.conjNormal (G := K) (H := N)).comp H.subtype] H)).map e =
      TauCeti.haarProb K := by
    have _ := (e.isHaarMeasure_map (TauCeti.haarProb _)).toIsMulLeftInvariant
    refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ ?_
    rw [Measure.map_apply he_m MeasurableSet.univ, preimage_univ, measure_univ, measure_univ]
  rw [← he_map, haarProb_semidirectProduct_eq_map_prod,
    Measure.map_map he_m SemidirectProduct.measurable_ofProd]
  congr 1 with p; simp [e, SemidirectProduct.ofProd_def]

/-- Internal semidirect product Haar probability measure factorization under `N.Normal`,
`N ⊓ H = ⊥`, and `N ⊔ H = ⊤`. -/
theorem haarProb_eq_map_internalSemidirect (hinf : N ⊓ H = ⊥) (hsup : N ⊔ H = ⊤) :
    TauCeti.haarProb K =
      ((TauCeti.haarProb N).prod (TauCeti.haarProb H)).map
        (fun p : N × H ↦ (p.1 : K) * (p.2 : K)) :=
  haarProb_eq_map_internalSemidirect_of_isComplement' N H
    (Subgroup.isComplement'_of_normal_inf_sup N H hinf hsup)

private lemma integrable_prod_of_haarProb_internal {E : Type*} [NormedAddCommGroup E]
    (hcomp : N.IsComplement' H) {f : K → E} (hf : Integrable f (TauCeti.haarProb K)) :
    Integrable (fun p : N × H ↦ f ((p.1 : K) * (p.2 : K)))
      ((TauCeti.haarProb N).prod (TauCeti.haarProb H)) := by
  let me := internalSemidirectMeasurableEquiv N H hcomp
  have hmap : ((TauCeti.haarProb N).prod (TauCeti.haarProb H)).map me = TauCeti.haarProb K := by
    rw [haarProb_eq_map_internalSemidirect_of_isComplement' N H hcomp]; rfl
  rw [← hmap] at hf; exact me.measurableEmbedding.integrable_map_iff.mp hf

/-- **Internal semidirect Bochner Fubini theorem** (general `IsComplement'` form). -/
theorem integral_haarProb_internalSemidirect_of_isComplement' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hcomp : N.IsComplement' H) {f : K → E}
    (hf : Integrable f (TauCeti.haarProb K)) :
    ∫ k : K, f k ∂TauCeti.haarProb K =
      ∫ h : H, (∫ n : N, f ((n : K) * (h : K)) ∂TauCeti.haarProb N) ∂TauCeti.haarProb H := by
  let me := internalSemidirectMeasurableEquiv N H hcomp
  rw [haarProb_eq_map_internalSemidirect_of_isComplement' N H hcomp]
  change ∫ k, f k ∂((TauCeti.haarProb N).prod (TauCeti.haarProb H)).map me = _
  rw [integral_map_equiv me f]
  exact integral_prod_symm _ (integrable_prod_of_haarProb_internal N H hcomp hf)

/-- **Swapped internal semidirect Bochner Fubini theorem** (general `IsComplement'` form). -/
theorem integral_haarProb_internalSemidirect_symm_of_isComplement' {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hcomp : N.IsComplement' H) {f : K → E}
    (hf : Integrable f (TauCeti.haarProb K)) :
    ∫ k : K, f k ∂TauCeti.haarProb K =
      ∫ n : N, (∫ h : H, f ((n : K) * (h : K)) ∂TauCeti.haarProb H) ∂TauCeti.haarProb N := by
  let me := internalSemidirectMeasurableEquiv N H hcomp
  rw [haarProb_eq_map_internalSemidirect_of_isComplement' N H hcomp]
  change ∫ k, f k ∂((TauCeti.haarProb N).prod (TauCeti.haarProb H)).map me = _
  rw [integral_map_equiv me f]
  exact integral_prod _ (integrable_prod_of_haarProb_internal N H hcomp hf)

/-- **Internal semidirect Bochner Fubini theorem** under `N.Normal`, `N ⊓ H = ⊥`, `N ⊔ H = ⊤`. -/
theorem integral_haarProb_internalSemidirect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : N ⊓ H = ⊥) (hsup : N ⊔ H = ⊤) {f : K → E} (hf : Integrable f (TauCeti.haarProb K)) :
    ∫ k : K, f k ∂TauCeti.haarProb K =
      ∫ h : H, (∫ n : N, f ((n : K) * (h : K)) ∂TauCeti.haarProb N) ∂TauCeti.haarProb H :=
  integral_haarProb_internalSemidirect_of_isComplement' N H
    (Subgroup.isComplement'_of_normal_inf_sup N H hinf hsup) hf

/-- **Swapped internal semidirect Bochner Fubini theorem** under `N.Normal`, `N ⊓ H = ⊥`,
`N ⊔ H = ⊤`. -/
theorem integral_haarProb_internalSemidirect_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hinf : N ⊓ H = ⊥) (hsup : N ⊔ H = ⊤) {f : K → E}
    (hf : Integrable f (TauCeti.haarProb K)) :
    ∫ k : K, f k ∂TauCeti.haarProb K =
      ∫ n : N, (∫ h : H, f ((n : K) * (h : K)) ∂TauCeti.haarProb H) ∂TauCeti.haarProb N :=
  integral_haarProb_internalSemidirect_symm_of_isComplement' N H
    (Subgroup.isComplement'_of_normal_inf_sup N H hinf hsup) hf
end InternalSemidirectHaarProb

/-! ### 7. Non-Abelian Unimodular and Non-Unimodular Witnesses -/

section Witnesses

private lemma isHaarMeasure_count_discrete {H : Type*} [Group H] [TopologicalSpace H]
    [DiscreteTopology H] [MeasurableSpace H] [BorelSpace H] :
    (Measure.count : Measure H).IsHaarMeasure where
  lt_top_of_isCompact _ hK := (Measure.count_apply_lt_top).mpr hK.finite_of_discrete
  open_pos _ _ := fun ⟨x, hx⟩ ↦ by
    have hpos : (0 : ℝ≥0∞) < Measure.count ({x} : Set H) := by
      rw [Measure.count_singleton]; exact zero_lt_one
    exact (hpos.trans_le (measure_mono (singleton_subset_iff.mpr hx))).ne'

private noncomputable abbrev multRealVolume : Measure (Multiplicative ℝ) := (volume : Measure ℝ)

private lemma isHaarMeasure_multRealVolume : multRealVolume.IsHaarMeasure :=
  TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)

private lemma regular_multRealVolume : multRealVolume.Regular := by
  have _ := isHaarMeasure_multRealVolume.toIsFiniteMeasureOnCompacts
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure multRealVolume

private lemma sigmaFinite_multRealVolume : SigmaFinite multRealVolume := by
  have _ := isHaarMeasure_multRealVolume; infer_instance

private lemma modularCharacter_eq_one_of_commGroup {H : Type*} [CommGroup H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] (h : H) :
    Measure.modularCharacter h = 1 := modularCharacter_eq_one_of_isMulRightInvariant μ h

/-- Reflection twisting homomorphism `Multiplicative (ZMod 2) →* MulAut (Multiplicative ℝ)`
sending `1 ∈ ZMod 2` to negation `x ↦ -x` on `ℝ`. -/
def reflAction : Multiplicative (ZMod 2) →* MulAut (Multiplicative ℝ) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else MulEquiv.inv (Multiplicative ℝ)
  map_one' := rfl
  map_mul' a b := by
    ext x
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (Multiplicative.toAdd a) with ha | ha <;>
      rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (Multiplicative.toAdd b) with hb | hb <;>
      simp [toAdd_mul, ha, hb]
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

theorem reflAction_def (g : Multiplicative (ZMod 2)) : reflAction g =
    if Multiplicative.toAdd g = 0 then 1 else MulEquiv.inv (Multiplicative ℝ) := rfl

@[grind =] theorem reflAction_ofAdd_zero (n : Multiplicative ℝ) :
    reflAction (Multiplicative.ofAdd (0 : ZMod 2)) n = n := rfl

@[simp, grind =] theorem reflAction_ofAdd_one (n : Multiplicative ℝ) :
    reflAction (Multiplicative.ofAdd (1 : ZMod 2)) n = n⁻¹ := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [reflAction_def, toAdd_ofAdd, ite_eq_right_iff.mpr fun h ↦ False.elim (h10 h)]; rfl

/-- `reflAction` is jointly continuous on `Multiplicative (ZMod 2) × Multiplicative ℝ`. -/
instance instContinuousActionReflAction : SemidirectProduct.ContinuousAction reflAction where
  continuous_apply := continuous_prod_of_discrete_left.mpr fun g ↦ by
    dsimp only; rw [reflAction_def]; split_ifs; exacts [continuous_id, continuous_inv]

/-- Non-commutativity of `Multiplicative ℝ ⋊[reflAction] Multiplicative (ZMod 2)`. -/
theorem exists_mul_ne_comm_reflAction :
    ∃ x y : Multiplicative ℝ ⋊[reflAction] Multiplicative (ZMod 2), x * y ≠ y * x := by
  refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℝ)),
    SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)), fun hcomm ↦ ?_⟩
  have hleft := congrArg SemidirectProduct.left hcomm
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    map_one, SemidirectProduct.left_inr, mul_one, SemidirectProduct.right_inr, reflAction_ofAdd_one,
    one_mul] at hleft
  linarith [show (1 : ℝ) = -1 by simpa using congrArg Multiplicative.toAdd hleft]

/-- Positive unimodular witness: `Multiplicative ℝ ⋊[reflAction] Multiplicative (ZMod 2)` is
unimodular. -/
theorem modularCharacter_reflAction (x : Multiplicative ℝ ⋊[reflAction] Multiplicative (ZMod 2)) :
    Measure.modularCharacter x = 1 := by
  have _ := isHaarMeasure_multRealVolume
  exact modularCharacter_semidirectProduct_eq_one_of_compactSpace reflAction
    (fun n ↦ modularCharacter_eq_one_of_commGroup multRealVolume n) x

/-- On `Multiplicative ℝ ⋊[reflAction] Multiplicative (ZMod 2)`, `semidirectHaarMeasure` from
Lebesgue measure and counting measure is right-invariant. -/
theorem isMulRightInvariant_semidirectHaarMeasure_reflAction :
    (semidirectHaarMeasure reflAction ((volume : Measure ℝ) : Measure (Multiplicative ℝ))
      (Measure.count : Measure (Multiplicative (ZMod 2)))).IsMulRightInvariant := by
  have _ := isHaarMeasure_multRealVolume; have _ := regular_multRealVolume
  have _ := sigmaFinite_multRealVolume
  have _ : (Measure.count : Measure (Multiplicative (ZMod 2))).IsHaarMeasure :=
    isHaarMeasure_count_discrete
  exact isMulRightInvariant_semidirectHaarMeasure_of_compactSpace reflAction multRealVolume
    (Measure.count : Measure (Multiplicative (ZMod 2)))
    (fun n ↦ modularCharacter_eq_one_of_commGroup multRealVolume n)

/-- Dyadic scaling homomorphism `Multiplicative ℤ →* MulAut (Multiplicative ℝ)` sending `k : ℤ`
to dilation `x ↦ 2^k * x` on `ℝ`. -/
noncomputable def dyadicScaleAction : Multiplicative ℤ →* MulAut (Multiplicative ℝ) where
  toFun k :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((2 : ℝ) ^ (Multiplicative.toAdd k) *
        Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd ((2 : ℝ) ^ (-(Multiplicative.toAdd k)) *
        Multiplicative.toAdd x)
      left_inv := fun x ↦ Multiplicative.toAdd.injective <| by
        dsimp only; rw [toAdd_ofAdd, toAdd_ofAdd, ← mul_assoc, ← zpow_add₀ (by norm_num),
          neg_add_cancel, zpow_zero, one_mul]
      right_inv := fun x ↦ Multiplicative.toAdd.injective <| by
        dsimp only; rw [toAdd_ofAdd, toAdd_ofAdd, ← mul_assoc, ← zpow_add₀ (by norm_num),
          add_neg_cancel, zpow_zero, one_mul]
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective <| by simp [toAdd_mul, mul_add] }
  map_one' := by ext x; apply Multiplicative.toAdd.injective; simp
  map_mul' a b := by
    ext x; apply Multiplicative.toAdd.injective
    simp [toAdd_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc]

theorem dyadicScaleAction_def (k : Multiplicative ℤ) (x : Multiplicative ℝ) :
    dyadicScaleAction k x =
      Multiplicative.ofAdd ((2 : ℝ) ^ (Multiplicative.toAdd k) * Multiplicative.toAdd x) := rfl

@[simp, grind =] theorem dyadicScaleAction_apply (k : Multiplicative ℤ) (x : Multiplicative ℝ) :
    dyadicScaleAction k x =
      Multiplicative.ofAdd ((2 : ℝ) ^ (Multiplicative.toAdd k) * Multiplicative.toAdd x) := rfl

/-- `dyadicScaleAction` is jointly continuous on `Multiplicative ℤ × Multiplicative ℝ`. -/
instance instContinuousActionDyadicScaleAction :
    SemidirectProduct.ContinuousAction dyadicScaleAction where
  continuous_apply := continuous_prod_of_discrete_left.mpr fun k ↦ by
    change Continuous fun x : ℝ ↦ (2 : ℝ) ^ (Multiplicative.toAdd k) * x
    exact continuous_const.mul continuous_id

/-- Non-commutativity of the dyadic affine group. -/
theorem exists_mul_ne_comm_dyadicScaleAction :
    ∃ x y : Multiplicative ℝ ⋊[dyadicScaleAction] Multiplicative ℤ, x * y ≠ y * x := by
  refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℝ)),
    SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)), fun hcomm ↦ ?_⟩
  have hleft := congrArg SemidirectProduct.left hcomm
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    map_one, SemidirectProduct.left_inr, mul_one, SemidirectProduct.right_inr,
    dyadicScaleAction_apply, toAdd_ofAdd, zpow_one, one_mul] at hleft
  linarith [show (1 : ℝ) = 2 by simpa using congrArg Multiplicative.toAdd hleft]

/-- On `Multiplicative ℝ`, the Haar character of dyadic dilation by `k` equals `2^k`. -/
theorem mulEquivHaarChar_continuousMulAut_dyadicScaleAction (k : Multiplicative ℤ) :
    mulEquivHaarChar (SemidirectProduct.continuousMulAut dyadicScaleAction k) =
      (2 : ℝ≥0) ^ Multiplicative.toAdd k := by
  let A : ℝ ≃ₜ+ ℝ :=
    { toFun := fun x ↦ (2 : ℝ) ^ (Multiplicative.toAdd k) * x
      invFun := fun x ↦ (2 : ℝ) ^ (-(Multiplicative.toAdd k)) * x
      left_inv := fun x ↦ by
        dsimp only; rw [← mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_mul]
      right_inv := fun x ↦ by
        dsimp only; rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]
      map_add' := fun x y ↦ by ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hadd : addEquivAddHaarChar A = (2 : ℝ≥0) ^ Multiplicative.toAdd k := by
    rw [addEquivAddHaarChar_continuousAddEquiv_real]; apply NNReal.eq
    simp only [A, ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk, mul_one,
      coe_nnNorm, Real.norm_eq_abs, NNReal.coe_zpow, NNReal.coe_ofNat]
    exact abs_of_pos (zpow_pos (by norm_num) _)
  have _ := isHaarMeasure_multRealVolume; have _ := regular_multRealVolume
  let ψ := SemidirectProduct.continuousMulAut dyadicScaleAction k
  let U : Set (Multiplicative ℝ) := Multiplicative.toAdd ⁻¹' Set.Ioo (0 : ℝ) 1
  have hset : (ψ '' U : Set (Multiplicative ℝ)) =
      Multiplicative.toAdd ⁻¹' (A '' Set.Ioo (0 : ℝ) 1) := by
    ext x; simp only [U, mem_image, mem_preimage, ψ, SemidirectProduct.continuousMulAut_apply,
      dyadicScaleAction_apply, A, ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨Multiplicative.toAdd y, hy, by rw [← hyx, toAdd_ofAdd]⟩,
      fun ⟨a, ha, hax⟩ ↦ ⟨Multiplicative.ofAdd a, by simpa using ha,
        Multiplicative.toAdd.injective (by simpa using hax)⟩⟩
  have hU_eq : multRealVolume U = volume (Set.Ioo (0 : ℝ) 1) := rfl
  have hAU_eq : multRealVolume (Multiplicative.toAdd ⁻¹' (A '' Set.Ioo (0 : ℝ) 1)) =
      volume (A '' Set.Ioo (0 : ℝ) 1) := rfl
  have himg := ((measure_image_mulEquiv multRealVolume ψ U).symm.trans
    (congrArg multRealVolume hset)).trans
    (hAU_eq.trans (measure_image_addEquiv (volume : Measure ℝ) A (Set.Ioo (0 : ℝ) 1)))
  have h0 : volume (Set.Ioo (0 : ℝ) 1) ≠ 0 := by simp
  have htop : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by simp
  rw [hU_eq, ENNReal.smul_def, smul_eq_mul, ENNReal.smul_def, smul_eq_mul] at himg
  rw [← hadd]; exact ENNReal.coe_injective ((ENNReal.mul_left_inj h0 htop).mp himg)

/-- Exact modular character formula on the dyadic affine group: `Δ⟨x, k⟩ = 2^k`. -/
theorem modularCharacter_dyadicScaleAction
    (x : Multiplicative ℝ ⋊[dyadicScaleAction] Multiplicative ℤ) :
    Measure.modularCharacter x = (2 : ℝ≥0) ^ Multiplicative.toAdd x.right := by
  have _ := isHaarMeasure_multRealVolume
  have _ : (Measure.count : Measure (Multiplicative ℤ)).IsHaarMeasure :=
    isHaarMeasure_count_discrete
  rw [modularCharacter_semidirectProduct,
    modularCharacter_eq_one_of_commGroup multRealVolume x.left,
    modularCharacter_eq_one_of_commGroup (Measure.count : Measure (Multiplicative ℤ)) x.right,
    one_mul, mul_one, mulEquivHaarChar_continuousMulAut_dyadicScaleAction]

/-- At `⟨1, Multiplicative.ofAdd (1 : ℤ)⟩`, the modular character of the dyadic affine group
is `2`. -/
theorem modularCharacter_dyadicScaleAction_one :
    Measure.modularCharacter
      (⟨1, Multiplicative.ofAdd (1 : ℤ)⟩ : Multiplicative ℝ ⋊[dyadicScaleAction] Multiplicative ℤ) =
      2 := by rw [modularCharacter_dyadicScaleAction]; simp

/-- Negative witness: the dyadic affine group is not unimodular. -/
theorem not_modularCharacter_eq_one_dyadicScaleAction :
    ¬ ∀ x : Multiplicative ℝ ⋊[dyadicScaleAction] Multiplicative ℤ,
      Measure.modularCharacter x = 1 := by
  intro h; have h21 := h ⟨1, Multiplicative.ofAdd (1 : ℤ)⟩
  rw [modularCharacter_dyadicScaleAction_one] at h21; norm_num at h21

/-- Negative witness: on `Multiplicative ℝ ⋊[dyadicScaleAction] Multiplicative ℤ`,
`semidirectHaarMeasure` from Lebesgue and counting measure is not right-invariant. -/
theorem not_isMulRightInvariant_semidirectHaarMeasure_dyadicScaleAction :
    ¬ (semidirectHaarMeasure dyadicScaleAction ((volume : Measure ℝ) : Measure (Multiplicative ℝ))
        (Measure.count : Measure (Multiplicative ℤ))).IsMulRightInvariant := by
  intro hright
  have _ := isHaarMeasure_multRealVolume; have _ := regular_multRealVolume
  have _ := sigmaFinite_multRealVolume
  let μG : Measure (Multiplicative ℤ) := Measure.count
  have _ : μG.IsHaarMeasure := isHaarMeasure_count_discrete
  have htriv := (isMulRightInvariant_semidirectHaarMeasure_iff dyadicScaleAction multRealVolume μG
    (fun n ↦ modularCharacter_eq_one_of_commGroup multRealVolume n)
    (fun g ↦ modularCharacter_eq_one_of_commGroup μG g)).mp
    hright (Multiplicative.ofAdd (1 : ℤ))
  rw [mulEquivHaarChar_continuousMulAut_dyadicScaleAction] at htriv; norm_num at htriv

end Witnesses
end MeasureTheory
