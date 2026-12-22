/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_2_2.ThetaDecay
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Sets.Compacts

/-!
# Idelic Haar Measures, Character Orthogonality, and Isotypic Adelic Theta Functions

This module sets up the canonical Borel/Haar measure infrastructure on the norm-one idele class
group `C_K¹`, the positive reals `ℝ≥0ˣ`, and the full idele class group `C_K`, together with the
$\omega$-isotypic global adelic theta function $\Phi_{K,\omega}(f)$:

1. **Multiplicative Haar measures**:
   - `normOneHaar K`: probability Haar measure on the compact group `IdeleClassGroup.normOne K`
     (with all general theorems parameterized by an arbitrary finite left-invariant Haar measure
     `μ₁` on `C_K¹` so that the exact volume factor `μ₁.real Set.univ` appears in residues).
   - `nnrealUnitsHaar`: multiplicative Haar measure `dt / t` on `ℝ≥0ˣ` transported from
     `TauCeti.multHaar`, invariant under multiplication and inversion.
   - `ideleClassHaar τ μ₁`: product Haar measure on `C_K ≃ₜ* C_K¹ × ℝ≥0ˣ`, proved left-invariant,
     inversion-invariant, and independent of the choice of section `τ`.
2. **Character orthogonality & polar integrals**:
   - `integral_pontryaginDual_eq_zero_of_ne_one`: $\int_{C_K^1} \omega(u)\,\mathrm{d}\mu_1(u) = 0$
     for every nontrivial continuous character $\omega \neq 1$.
   - `integral_multHaar_Ioc_zero_one_cpow`: exact Mellin integrals
     $\int_0^1 t^s\,\frac{\mathrm{d}t}{t} = s^{-1}$ ($\mathrm{Re}(s) > 0$).
3. **$\omega$-isotypic adelic theta function** (`isotypicAdelicTheta K μ₁ f ω x`):
   $$\Phi_{K,\omega}(f)(x) := \int_{C_K^1} \Phi_K(f)(u \cdot x)\,\omega(u)\,\mathrm{d}\mu_1(u).$$
   We prove its continuity, its exact functional equation for $\omega \neq 1$ (and for $\omega = 1$
   when $f(0) = \hat{f}(0) = 0$), and its rapid decay as $|x|_K \to \infty$ AND as $|x|_K \to 0$.

## Main declarations

- `NumberField.IdelicZeta.normOneHaar`, `NumberField.IdelicZeta.realToNNRealUnits`,
  `NumberField.IdelicZeta.nnrealUnitsHaar`, `NumberField.IdelicZeta.ideleClassHaar`,
  `NumberField.IdelicZeta.integral_ideleClassHaar`,
  `NumberField.IdelicZeta.ideleClassHaar_eq_of_sections`.
- `NumberField.IdelicZeta.integral_pontryaginDual_eq_zero_of_ne_one`,
  `NumberField.IdelicZeta.integral_multHaar_Ioc_zero_one_cpow`.
- `NumberField.IdelicZeta.isotypicAdelicTheta`,
  `NumberField.IdelicZeta.isotypicAdelicTheta_inversion`,
  `NumberField.IdelicZeta.isotypicAdelicTheta_inversion_of_ne_one`,
  `NumberField.IdelicZeta.exists_norm_isotypicAdelicTheta_le_rpow_neg`,
  `NumberField.IdelicZeta.exists_norm_isotypicAdelicTheta_le_rpow_pos_of_ne_one`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Measure NumberField Set
  TauCeti TauCeti.GlobalNumberFields Topology
open scoped BigOperators ENNReal NNReal NumberField Real

namespace NumberField.IdelicZeta

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Borel Measurable Spaces and Multiplicative Haar Measures -/

/-- Canonical Borel measurable space on `IdeleClassGroup.normOne K`. -/
scoped instance instMeasurableSpaceNormOne : MeasurableSpace (IdeleClassGroup.normOne K) :=
  borel (IdeleClassGroup.normOne K)

scoped instance instBorelSpaceNormOne : BorelSpace (IdeleClassGroup.normOne K) := ⟨rfl⟩

/-- Canonical Borel measurable space on `IdeleClassGroup (𝓞 K) K`. -/
scoped instance instMeasurableSpaceIdeleClassGroup :
    MeasurableSpace (IdeleClassGroup (𝓞 K) K) :=
  borel (IdeleClassGroup (𝓞 K) K)

scoped instance instBorelSpaceIdeleClassGroup :
    BorelSpace (IdeleClassGroup (𝓞 K) K) := ⟨rfl⟩

/-- Canonical Borel measurable space on `ℝ≥0ˣ`. -/
scoped instance instMeasurableSpaceNNRealUnits : MeasurableSpace ℝ≥0ˣ :=
  borel ℝ≥0ˣ

scoped instance instBorelSpaceNNRealUnits : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

/-- `ℝ≥0ˣ` is second-countable because `u ↦ (u.1, u⁻¹.1)` embeds it into `ℝ≥0 × ℝ≥0`. -/
scoped instance instSecondCountableTopologyNNRealUnits : SecondCountableTopology ℝ≥0ˣ := by
  have hemb : Topology.IsEmbedding (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0), ((u⁻¹ : ℝ≥0ˣ) : ℝ≥0))) :=
    (Topology.IsEmbedding.prodMap Topology.IsEmbedding.id
      MulOpposite.opHomeomorph.symm.isEmbedding).comp Units.isEmbedding_embedProduct
  exact hemb.secondCountableTopology

variable (K) in
/-- The canonical probability Haar measure on the compact norm-one idele class group `C_K¹`,
normalized so that `normOneHaar K Set.univ = 1`. -/
def normOneHaar :
    Measure (IdeleClassGroup.normOne K) :=
  let K₀ : TopologicalSpace.PositiveCompacts (IdeleClassGroup.normOne K) :=
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by simp [Set.univ_nonempty] }
  Measure.haarMeasure K₀

variable (K) in
@[simp]
theorem normOneHaar_univ :
    normOneHaar K Set.univ = 1 :=
  Measure.haarMeasure_self

variable (K) in
@[simp]
theorem normOneHaar_real_univ :
    (normOneHaar K).real Set.univ = 1 := by
  simp [Measure.real, normOneHaar_univ]

instance instIsMulLeftInvariant_normOneHaar :
    (normOneHaar K).IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_haarMeasure _

instance instIsFiniteMeasure_normOneHaar : IsFiniteMeasure (normOneHaar K) :=
  ⟨by rw [normOneHaar_univ]; exact ENNReal.one_lt_top⟩

instance instIsInvInvariant_normOneHaar : (normOneHaar K).IsInvInvariant := by
  have : (normOneHaar K).Regular := Measure.regular_haarMeasure
  have : (normOneHaar K).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  exact Measure.IsHaarMeasure.isInvInvariant_of_regular (normOneHaar K)

/-- Measurable map `ℝ → ℝ≥0ˣ` sending `t > 0` to `t` and `t ≤ 0` to `1`. -/
def realToNNRealUnits (t : ℝ) : ℝ≥0ˣ :=
  if h : 0 < t then Units.mk0 (Real.toNNReal t) (Real.toNNReal_pos.mpr h).ne' else 1

theorem coe_realToNNRealUnits {t : ℝ} (ht : 0 < t) :
    ((realToNNRealUnits t : ℝ≥0) : ℝ) = t := by
  simp [realToNNRealUnits, ht, Real.coe_toNNReal t ht.le]

@[simp]
theorem realToNNRealUnits_coe (t : ℝ≥0ˣ) :
    realToNNRealUnits ((t : ℝ≥0) : ℝ) = t := by
  have ht : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
  apply Units.ext; apply NNReal.eq
  exact coe_realToNNRealUnits ht

theorem measurable_realToNNRealUnits : Measurable realToNNRealUnits := by
  have hcont : ContinuousOn realToNNRealUnits (Set.Ioi (0 : ℝ)) := by
    rw [Units.isEmbedding_embedProduct.continuousOn_iff]
    refine ContinuousOn.prodMk ?_ ?_
    · refine continuous_real_toNNReal.continuousOn.congr fun t ht ↦ ?_
      apply NNReal.eq
      simpa [Real.coe_toNNReal t (le_of_lt ht)] using coe_realToNNRealUnits ht
    · have hinv_cont : ContinuousOn (fun t : ℝ ↦ MulOpposite.op (Real.toNNReal t⁻¹))
          (Set.Ioi (0 : ℝ)) :=
        MulOpposite.continuous_op.comp_continuousOn <|
          continuous_real_toNNReal.comp_continuousOn
            (continuousOn_id.inv₀ fun t ht ↦ ne_of_gt ht)
      refine hinv_cont.congr fun t ht ↦ ?_
      congr 1; apply NNReal.eq
      rw [Units.val_inv_eq_inv_val, NNReal.coe_inv, coe_realToNNRealUnits ht,
        Real.coe_toNNReal _ (inv_pos.mpr ht).le]
  have heq : realToNNRealUnits =
      Set.piecewise (Set.Ioi (0 : ℝ)) realToNNRealUnits (fun _ ↦ 1) := by
    funext t
    by_cases ht : 0 < t
    · simp [Set.piecewise, ht]
    · simp [Set.piecewise, ht, realToNNRealUnits]
  rw [heq]
  exact hcont.measurable_piecewise continuous_const.continuousOn measurableSet_Ioi

/-- The canonical multiplicative Haar measure `dt / t` on `ℝ≥0ˣ`, obtained as the pushforward of
`TauCeti.multHaar` along `realToNNRealUnits`. -/
def nnrealUnitsHaar : Measure ℝ≥0ˣ :=
  TauCeti.multHaar.map realToNNRealUnits

private theorem map_coe_nnrealUnitsHaar :
    Measure.map (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) nnrealUnitsHaar = TauCeti.multHaar := by
  have hmeas : Measurable (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.comp Units.continuous_val).measurable
  rw [nnrealUnitsHaar, Measure.map_map hmeas measurable_realToNNRealUnits]
  have hae : ((fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) ∘ realToNNRealUnits) =ᵐ[TauCeti.multHaar] id := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    exact coe_realToNNRealUnits ht
  rw [Measure.map_congr hae, Measure.map_id]

/-- Integration against `nnrealUnitsHaar` equals integration against `TauCeti.multHaar`. -/
theorem integral_nnrealUnitsHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0ˣ → E) :
    (∫ t, f t ∂nnrealUnitsHaar) = ∫ t : ℝ, f (realToNNRealUnits t) ∂TauCeti.multHaar := by
  by_cases hf : AEStronglyMeasurable f nnrealUnitsHaar
  · exact integral_map measurable_realToNNRealUnits.aemeasurable hf
  · rw [integral_undef (fun h ↦ hf h.1)]
    have hf' : ¬ Integrable (fun t : ℝ ↦ f (realToNNRealUnits t)) TauCeti.multHaar := by
      intro h
      apply hf
      have hmeas : Measurable (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) :=
        (NNReal.continuous_coe.comp Units.continuous_val).measurable
      have hcomp := h.1.comp_quasiMeasurePreserving (f := fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ))
        ⟨hmeas.aemeasurable, by rw [map_coe_nnrealUnitsHaar]⟩
      exact hcomp.congr (Filter.Eventually.of_forall fun u ↦ by
        simp only [Function.comp_apply, realToNNRealUnits_coe])
    rw [integral_undef hf']

/-- Integrability against `nnrealUnitsHaar` is equivalent to integrability against
`TauCeti.multHaar`. -/
theorem integrable_nnrealUnitsHaar_iff {E : Type*} [NormedAddCommGroup E]
    {f : ℝ≥0ˣ → E} :
    Integrable f nnrealUnitsHaar ↔
      Integrable (fun t : ℝ ↦ f (realToNNRealUnits t)) TauCeti.multHaar := by
  have hmeas : Measurable (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.comp Units.continuous_val).measurable
  have hmp_back : MeasurePreserving (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ))
      nnrealUnitsHaar TauCeti.multHaar := ⟨hmeas, map_coe_nnrealUnitsHaar⟩
  have hmp_fwd : MeasurePreserving realToNNRealUnits TauCeti.multHaar nnrealUnitsHaar :=
    ⟨measurable_realToNNRealUnits, rfl⟩
  constructor
  · intro hf
    exact hmp_fwd.integrable_comp_of_integrable hf
  · intro hf
    exact (hmp_back.integrable_comp_of_integrable hf).congr
      (Filter.Eventually.of_forall fun u ↦ by
        simp only [Function.comp_apply, realToNNRealUnits_coe])

instance instSigmaFinite_nnrealUnitsHaar : SigmaFinite nnrealUnitsHaar := by
  refine FiniteSpanningSetsIn.sigmaFinite
    { set := fun n : ℕ ↦
        {t : ℝ≥0ˣ | ((n + 1 : ℝ)⁻¹) ≤ ((t : ℝ≥0) : ℝ) ∧ ((t : ℝ≥0) : ℝ) ≤ n + 1}
      set_mem := fun _ ↦ Set.mem_univ _
      finite := fun n ↦ by
        have hmeas_set : MeasurableSet
            {t : ℝ≥0ˣ | ((n + 1 : ℝ)⁻¹) ≤ ((t : ℝ≥0) : ℝ) ∧ ((t : ℝ≥0) : ℝ) ≤ n + 1} :=
          (isClosed_le continuous_const
              (NNReal.continuous_coe.comp Units.continuous_val)).measurableSet.inter
            (isClosed_le (NNReal.continuous_coe.comp Units.continuous_val)
              continuous_const).measurableSet
        rw [nnrealUnitsHaar, Measure.map_apply measurable_realToNNRealUnits hmeas_set]
        have hsub : realToNNRealUnits ⁻¹'
            {t : ℝ≥0ˣ | ((n + 1 : ℝ)⁻¹) ≤ ((t : ℝ≥0) : ℝ) ∧ ((t : ℝ≥0) : ℝ) ≤ n + 1} ⊆
            Set.Icc ((n + 1 : ℝ)⁻¹) (n + 1) ∪ Set.Iic 0 := by
          intro t ht
          by_cases hpos : 0 < t
          · left
            change ((n + 1 : ℝ)⁻¹) ≤ ((realToNNRealUnits t : ℝ≥0) : ℝ) ∧
              ((realToNNRealUnits t : ℝ≥0) : ℝ) ≤ n + 1 at ht
            rwa [coe_realToNNRealUnits hpos] at ht
          · right; exact le_of_not_gt hpos
        refine (measure_mono hsub).trans_lt ?_
        refine (measure_union_le _ _).trans_lt ?_
        rw [TauCeti.multHaar_Iic_zero, add_zero,
          TauCeti.multHaar_Icc (by positivity) (by
            have h1 : (1 : ℝ) ≤ n + 1 := by linarith
            exact (inv_le_one_of_one_le₀ h1).trans h1)]
        exact ENNReal.ofReal_lt_top
      spanning := by
        refine Set.eq_univ_of_forall fun t ↦ Set.mem_iUnion.mpr ?_
        have ht : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
        obtain ⟨n, hn⟩ := exists_nat_ge (max ((t : ℝ≥0) : ℝ) (((t : ℝ≥0) : ℝ)⁻¹))
        have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        refine ⟨n, ?_, ?_⟩
        · have h1 : (((t : ℝ≥0) : ℝ)⁻¹) ≤ (n : ℝ) + 1 :=
            (le_max_right _ _).trans (hn.trans (by linarith))
          exact (inv_le_comm₀ hnpos ht).mpr h1
        · exact (le_max_left _ _).trans (hn.trans (by linarith)) }

instance instIsInvInvariant_nnrealUnitsHaar : nnrealUnitsHaar.IsInvInvariant := by
  refine ⟨?_⟩
  rw [nnrealUnitsHaar, Measure.inv, Measure.map_map measurable_inv measurable_realToNNRealUnits]
  have hcomp :
      (Inv.inv ∘ realToNNRealUnits) =ᵐ[TauCeti.multHaar] (realToNNRealUnits ∘ Inv.inv) := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    apply Units.ext; apply NNReal.eq
    simp only [Function.comp_apply, Units.val_inv_eq_inv_val, NNReal.coe_inv,
      coe_realToNNRealUnits ht, coe_realToNNRealUnits (inv_pos.mpr ht)]
  rw [Measure.map_congr hcomp, ← Measure.map_map measurable_realToNNRealUnits measurable_inv,
    TauCeti.map_multHaar_inv]

instance instIsMulLeftInvariant_nnrealUnitsHaar : nnrealUnitsHaar.IsMulLeftInvariant := by
  refine ⟨fun c ↦ ?_⟩
  rw [nnrealUnitsHaar, Measure.map_map (measurable_const_mul c) measurable_realToNNRealUnits]
  have hc : 0 < ((c : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr c.ne_zero.bot_lt
  have hcomp : ((c * ·) ∘ realToNNRealUnits) =ᵐ[TauCeti.multHaar]
      (realToNNRealUnits ∘ (((c : ℝ≥0) : ℝ) * ·)) := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    apply Units.ext; apply NNReal.eq
    simp only [Function.comp_apply, Units.val_mul, NNReal.coe_mul,
      coe_realToNNRealUnits ht, coe_realToNNRealUnits (mul_pos hc ht)]
  rw [Measure.map_congr hcomp,
    ← Measure.map_map measurable_realToNNRealUnits (measurable_const_mul _),
    TauCeti.map_multHaar_mul_left hc]

/-- The product Haar measure on the full idele class group `C_K`, induced from a finite left-
invariant Haar measure `μ₁` on `C_K¹` and `dt / t` on `ℝ≥0ˣ` via the splitting
`τ.normOneProdEquiv : C_K ≃ₜ* C_K¹ × ℝ≥0ˣ`. -/
def ideleClassHaar (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) :
    Measure (IdeleClassGroup (𝓞 K) K) :=
  (μ₁.prod nnrealUnitsHaar).map τ.normOneProdEquiv.symm

private theorem measurable_normOneProdEquiv_symm (τ : IdeleNormSection K) :
    Measurable (⇑τ.normOneProdEquiv.symm) :=
  τ.normOneProdEquiv.symm.continuous.measurable

theorem measurePreserving_normOneProdEquiv_symm (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) :
    MeasurePreserving (⇑τ.normOneProdEquiv.symm) (μ₁.prod nnrealUnitsHaar) (ideleClassHaar τ μ₁) :=
  ⟨measurable_normOneProdEquiv_symm τ, rfl⟩

/-- `ideleClassHaar τ μ₁` is left-invariant on `C_K` whenever `μ₁` is a left-invariant Haar
measure on `C_K¹`. -/
instance instIsMulLeftInvariant_ideleClassHaar (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsMulLeftInvariant] :
    (ideleClassHaar τ μ₁).IsMulLeftInvariant := by
  refine ⟨fun g ↦ ?_⟩
  set p := τ.normOneProdEquiv g
  have hcomp : ((g * ·) ∘ ⇑τ.normOneProdEquiv.symm) =
      ⇑τ.normOneProdEquiv.symm ∘ (p * ·) := by
    funext q
    simp only [Function.comp_apply, map_mul, p, ContinuousMulEquiv.symm_apply_apply]
  have hmeas_p : Measurable (p * ·) := (measurable_const_mul p.1).prodMap (measurable_const_mul p.2)
  rw [ideleClassHaar, Measure.map_map (measurable_const_mul g) (measurable_normOneProdEquiv_symm τ),
    hcomp, ← Measure.map_map (measurable_normOneProdEquiv_symm τ) hmeas_p]
  have hprod_mul : Measure.map (p * ·) (μ₁.prod nnrealUnitsHaar) = μ₁.prod nnrealUnitsHaar := by
    have hp : (p * · : IdeleClassGroup.normOne K × ℝ≥0ˣ → _) =
        Prod.map (p.1 * ·) (p.2 * ·) := rfl
    rw [hp, ← Measure.map_prod_map _ _ (measurable_const_mul p.1) (measurable_const_mul p.2),
      map_mul_left_eq_self, map_mul_left_eq_self]
  rw [hprod_mul]

/-- `ideleClassHaar τ μ₁` is inversion-invariant on `C_K` whenever `μ₁` is inversion-invariant. -/
instance instIsInvInvariant_ideleClassHaar (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsInvInvariant] :
    (ideleClassHaar τ μ₁).IsInvInvariant := by
  refine ⟨?_⟩
  have hcomp : (Inv.inv ∘ ⇑τ.normOneProdEquiv.symm) = ⇑τ.normOneProdEquiv.symm ∘ Inv.inv := by
    funext q
    simp only [Function.comp_apply, map_inv]
  have hmeas_inv : Measurable (Inv.inv : IdeleClassGroup.normOne K × ℝ≥0ˣ → _) :=
    measurable_inv.prodMap measurable_inv
  have hprod_inv : Measure.map (Inv.inv : IdeleClassGroup.normOne K × ℝ≥0ˣ → _)
      (μ₁.prod nnrealUnitsHaar) = μ₁.prod nnrealUnitsHaar := by
    have hpair : (Inv.inv : IdeleClassGroup.normOne K × ℝ≥0ˣ → _) = Prod.map Inv.inv Inv.inv := rfl
    rw [hpair, ← Measure.map_prod_map _ _ measurable_inv measurable_inv,
      Measure.map_inv_eq_self, Measure.map_inv_eq_self]
  rw [ideleClassHaar, Measure.inv,
    Measure.map_map measurable_inv (measurable_normOneProdEquiv_symm τ),
    hcomp, ← Measure.map_map (measurable_normOneProdEquiv_symm τ) hmeas_inv, hprod_inv]

/-- **Product-integral / Fubini formula on `C_K`**: for any integrable function `F : C_K → E`,
$$\int_{C_K} F(x)\,\mathrm{d}\mu(x) =
  \int_0^\infty \left(\int_{C_K^1} F(u \cdot \tau(t))\,\mathrm{d}\mu_1(u)\right)
  \frac{\mathrm{d}t}{t}.$$ -/
theorem integral_ideleClassHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : IdeleNormSection K) (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    {F : IdeleClassGroup (𝓞 K) K → E} (hF : Integrable F (ideleClassHaar τ μ₁)) :
    (∫ x, F x ∂ideleClassHaar τ μ₁) =
      ∫ t : ℝ, (∫ u : IdeleClassGroup.normOne K,
        F ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) ∂μ₁)
        ∂TauCeti.multHaar := by
  have hcomp : Integrable (fun p : IdeleClassGroup.normOne K × ℝ≥0ˣ ↦
      F (τ.normOneProdEquiv.symm p)) (μ₁.prod nnrealUnitsHaar) :=
    (measurePreserving_normOneProdEquiv_symm τ μ₁).integrable_comp_of_integrable hF
  rw [ideleClassHaar, integral_map (measurable_normOneProdEquiv_symm τ).aemeasurable hF.1,
    integral_prod_symm _ hcomp]
  have hfun : (fun t : ℝ≥0ˣ ↦ ∫ u : IdeleClassGroup.normOne K,
      F (τ.normOneProdEquiv.symm (u, t)) ∂μ₁) =
      fun t : ℝ≥0ˣ ↦ ∫ u : IdeleClassGroup.normOne K,
        F ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom t) ∂μ₁ := by
    funext t; refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [IdeleNormSection.normOneProdEquiv_symm_apply]
  rw [hfun, integral_nnrealUnitsHaar]

/-- **Section independence of `ideleClassHaar`**: `ideleClassHaar τ μ₁` does not depend on the
choice of continuous homomorphic norm section `τ`. -/
theorem ideleClassHaar_eq_of_sections (τ₁ τ₂ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant] :
    ideleClassHaar τ₁ μ₁ = ideleClassHaar τ₂ μ₁ := by
  ext A hA
  rw [ideleClassHaar, ideleClassHaar,
    Measure.map_apply (measurable_normOneProdEquiv_symm τ₁) hA,
    Measure.map_apply (measurable_normOneProdEquiv_symm τ₂) hA,
    Measure.prod_apply_symm ((measurable_normOneProdEquiv_symm τ₁) hA),
    Measure.prod_apply_symm ((measurable_normOneProdEquiv_symm τ₂) hA)]
  refine lintegral_congr fun t ↦ ?_
  let u₀ : IdeleClassGroup.normOne K :=
    ⟨τ₂.toClassHom t * (τ₁.toClassHom t)⁻¹, by
      rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv,
        IdeleNormSection.ideleClassNorm_toClassHom, IdeleNormSection.ideleClassNorm_toClassHom,
        mul_inv_cancel]⟩
  have hpre : (fun u : IdeleClassGroup.normOne K ↦ (u, t)) ⁻¹' (τ₂.normOneProdEquiv.symm ⁻¹' A) =
      (u₀ * ·) ⁻¹' ((fun u : IdeleClassGroup.normOne K ↦ (u, t)) ⁻¹'
        (τ₁.normOneProdEquiv.symm ⁻¹' A)) := by
    ext u
    simp only [Set.mem_preimage, IdeleNormSection.normOneProdEquiv_symm_apply]
    have hmul : (u : IdeleClassGroup (𝓞 K) K) * τ₂.toClassHom t =
        ((u₀ * u : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K) * τ₁.toClassHom t := by
      simp only [Subgroup.coe_mul, u₀]
      rw [mul_comm (τ₂.toClassHom t * (τ₁.toClassHom t)⁻¹) (u : IdeleClassGroup (𝓞 K) K),
        mul_assoc, inv_mul_cancel_right]
    rw [hmul]
  rw [hpre, measure_preimage_mul]

/-- Integrability criterion on `C_K`: if `F : C_K → E` is measurable and satisfies
`‖F(x)‖ ≤ g(|x|_K)` for an integrable function `g : ℝ → ℝ` with respect to `TauCeti.multHaar`, then
`F` is integrable on `C_K`. -/
theorem integrable_ideleClassHaar_of_bound {E : Type*} [NormedAddCommGroup E]
    (τ : IdeleNormSection K) (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    {F : IdeleClassGroup (𝓞 K) K → E} (hF_meas : AEStronglyMeasurable F (ideleClassHaar τ μ₁))
    {g : ℝ → ℝ} (hg : Integrable g TauCeti.multHaar)
    (hbound : ∀ x : IdeleClassGroup (𝓞 K) K, ‖F x‖ ≤ g (ideleClassNormReal K x)) :
    Integrable F (ideleClassHaar τ μ₁) := by
  have hg_unit : Integrable (fun t : ℝ≥0ˣ ↦ g ((t : ℝ≥0) : ℝ)) nnrealUnitsHaar := by
    rw [integrable_nnrealUnitsHaar_iff]
    refine hg.congr ?_
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    rw [coe_realToNNRealUnits ht]
  have hprod_bound : Integrable (fun p : IdeleClassGroup.normOne K × ℝ≥0ˣ ↦
      g ((p.2 : ℝ≥0) : ℝ)) (μ₁.prod nnrealUnitsHaar) :=
    hg_unit.comp_snd μ₁
  have hmeas_eq : Measurable (⇑τ.normOneProdEquiv) := by
    refine Measurable.prodMk ?_ ?_
    · exact (continuous_fst.comp τ.normOneProdEquiv.continuous).measurable
    · exact (continuous_snd.comp τ.normOneProdEquiv.continuous).measurable
  have hmp : MeasurePreserving (⇑τ.normOneProdEquiv) (ideleClassHaar τ μ₁)
      (μ₁.prod nnrealUnitsHaar) := by
    refine ⟨hmeas_eq, ?_⟩
    rw [ideleClassHaar, Measure.map_map hmeas_eq (measurable_normOneProdEquiv_symm τ)]
    have hid : (⇑τ.normOneProdEquiv ∘ ⇑τ.normOneProdEquiv.symm) = id :=
      funext fun p ↦ τ.normOneProdEquiv.apply_symm_apply p
    rw [hid, Measure.map_id]
  have hcomp_bound : Integrable (fun x : IdeleClassGroup (𝓞 K) K ↦ g (ideleClassNormReal K x))
      (ideleClassHaar τ μ₁) :=
    (hmp.integrable_comp_of_integrable hprod_bound).congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [Function.comp_apply, ideleClassNormReal_def,
        IdeleNormSection.normOneProdEquiv_snd])
  exact hcomp_bound.mono' hF_meas (Filter.Eventually.of_forall hbound)

/-! ### 2. Character Orthogonality on `C_K¹` and Polar Mellin Integrals -/

/-- **Character orthogonality on `C_K¹`**: for any left-invariant Haar measure `μ₁` on
`C_K¹` and any nontrivial continuous character `ω ∈ PontryaginDual (C_K¹)`,
$$\int_{C_K^1} \omega(u)\,\mathrm{d}\mu_1(u) = 0.$$ -/
theorem integral_pontryaginDual_eq_zero_of_ne_one
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsMulLeftInvariant]
    {ω : PontryaginDual (IdeleClassGroup.normOne K)} (hω : ω ≠ 1) :
    (∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁) = 0 := by
  have hex : ∃ u₀ : IdeleClassGroup.normOne K, ((ω u₀ : Circle) : ℂ) ≠ 1 := by
    by_contra h
    push Not at h
    apply hω
    ext u
    exact h u
  obtain ⟨u₀, hu₀⟩ := hex
  have hshift : (∫ u : IdeleClassGroup.normOne K, ((ω (u₀ * u) : Circle) : ℂ) ∂μ₁) =
      ∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁ :=
    integral_mul_left_eq_self (fun u ↦ ((ω u : Circle) : ℂ)) u₀
  have hpull : (∫ u : IdeleClassGroup.normOne K, ((ω (u₀ * u) : Circle) : ℂ) ∂μ₁) =
      ((ω u₀ : Circle) : ℂ) * ∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁ := by
    have hfun : (fun u : IdeleClassGroup.normOne K ↦ ((ω (u₀ * u) : Circle) : ℂ)) =
        fun u ↦ ((ω u₀ : Circle) : ℂ) * ((ω u : Circle) : ℂ) :=
      funext fun u ↦ by rw [map_mul, Circle.coe_mul]
    rw [hfun, integral_const_mul]
  have heq : (((ω u₀ : Circle) : ℂ) - 1) *
      (∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁) = 0 := by
    linear_combination hpull.symm.trans hshift
  exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hu₀)

/-- Exact elementary Mellin integral on `(0, 1]`: for `0 < s.re`,
$$\int_{(0, 1]} t^s\,\frac{\mathrm{d}t}{t} = \frac{1}{s}.$$ -/
theorem integral_multHaar_Ioc_zero_one_cpow {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ s ∂TauCeti.multHaar) = s⁻¹ := by
  rw [← TauCeti.map_volume_exp]
  have hpre : Real.exp ⁻¹' Set.Ioc (0 : ℝ) 1 = Set.Iic (0 : ℝ) := by
    ext u
    simp [Real.exp_pos u, Real.exp_le_one_iff]
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) 1) := measurableSet_Ioc
  have hcontOn : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ s) (Set.Ioi (0 : ℝ)) := fun t _ ↦
    (Complex.continuousAt_ofReal_cpow_const t s (Or.inl hs)).continuousWithinAt
  have haesm : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ s) (volume.map Real.exp) := by
    rw [TauCeti.map_volume_exp]
    exact hcontOn.aestronglyMeasurable_multHaar
  rw [setIntegral_map hmeas haesm Real.measurable_exp.aemeasurable, hpre]
  have hfun : ∀ u ∈ Set.Iic (0 : ℝ), ((Real.exp u : ℝ) : ℂ) ^ s = Complex.exp (s * (u : ℂ)) := by
    intro u _
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Iic hfun, integral_exp_mul_complex_Iic hs 0]
  simp

/-- Exact elementary real power integrability on `[1, ∞)` against `dt / t`: for `r < 0`,
`t ↦ t ^ r` is integrable on `Set.Ici 1` with respect to `TauCeti.multHaar`. -/
theorem integrableOn_multHaar_Ici_one_rpow {r : ℝ} (hr : r < 0) :
    IntegrableOn (fun t : ℝ ↦ t ^ r) (Set.Ici (1 : ℝ)) TauCeti.multHaar := by
  have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (r - 1)) (Set.Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (r - 1)) (Set.Ici (1 : ℝ)) volume :=
    h1.congr_set_ae Ioi_ae_eq_Ici.symm
  rw [← integrable_indicator_iff measurableSet_Ici, TauCeti.integrable_multHaar_iff]
  have hind : Integrable (Set.indicator (Set.Ici (1 : ℝ)) fun t : ℝ ↦ t ^ (r - 1)) volume :=
    (integrable_indicator_iff measurableSet_Ici).mpr h2
  refine (hind.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  by_cases h1t : t ∈ Set.Ici (1 : ℝ)
  · rw [Set.indicator_of_mem h1t, Set.indicator_of_mem h1t, smul_eq_mul,
      Real.rpow_sub ht, Real.rpow_one, div_eq_inv_mul]
  · rw [Set.indicator_of_notMem h1t, Set.indicator_of_notMem h1t, smul_zero]

/-- Exact elementary real power integrability on `(0, 1]` against `dt / t`: for `0 < r`,
`t ↦ t ^ r` is integrable on `Set.Ioc 0 1` with respect to `TauCeti.multHaar`. -/
theorem integrableOn_multHaar_Ioc_zero_one_rpow {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ r) (Set.Ioc (0 : ℝ) 1) TauCeti.multHaar := by
  have hIci := integrableOn_multHaar_Ici_one_rpow (r := -r) (neg_lt_zero.mpr hr)
  have hind_Ici : Integrable (Set.indicator (Set.Ici (1 : ℝ)) fun t : ℝ ↦ t ^ (-r))
      TauCeti.multHaar := (integrable_indicator_iff measurableSet_Ici).mpr hIci
  have hmp_inv : MeasurePreserving Inv.inv TauCeti.multHaar TauCeti.multHaar :=
    ⟨measurable_inv, TauCeti.map_multHaar_inv⟩
  have hind_comp := hmp_inv.integrable_comp_of_integrable hind_Ici
  rw [← integrable_indicator_iff measurableSet_Ioc]
  refine hind_comp.congr ?_
  filter_upwards [TauCeti.ae_pos_multHaar] with t ht
  by_cases hle : t ≤ 1
  · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, hle⟩
    have hmem' : t⁻¹ ∈ Set.Ici (1 : ℝ) := (one_le_inv₀ ht).mpr hle
    simp only [Function.comp_apply, Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
  · have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ hle h.2
    have hnot' : t⁻¹ ∉ Set.Ici (1 : ℝ) := fun h ↦ hle ((one_le_inv₀ ht).mp h)
    simp only [Function.comp_apply, Set.indicator_of_notMem hnot', Set.indicator_of_notMem hnot]

/-- Exact integral of `t ↦ t^r` on `[1, ∞)` against `dt / t` equals `(-r)⁻¹` for `r < 0`. -/
theorem integral_multHaar_Ici_one_rpow {r : ℝ} (hr : r < 0) :
    (∫ t in Set.Ici (1 : ℝ), t ^ r ∂TauCeti.multHaar) = (-r)⁻¹ := by
  have h1 := integral_multHaar_Ioc_zero_one_cpow (s := (-r : ℂ)) (by simpa using hr)
  have hIoc : (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-r) ∂TauCeti.multHaar) = (-r)⁻¹ := by
    have hre := congrArg Complex.re h1
    have hcast : (fun t : ℝ ↦ ((t : ℂ) ^ (-(r : ℂ)))) =ᵐ[TauCeti.multHaar.restrict (Set.Ioc 0 1)]
        fun t : ℝ ↦ ((t ^ (-r) : ℝ) : ℂ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [← Complex.ofReal_neg, Complex.ofReal_cpow ht.1.le (-r)]
    rw [integral_congr_ae hcast,
      show (∫ t in Set.Ioc (0 : ℝ) 1, ((t ^ (-r) : ℝ) : ℂ) ∂TauCeti.multHaar) =
        ((∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-r) ∂TauCeti.multHaar : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm
          (integrableOn_multHaar_Ioc_zero_one_rpow (neg_pos.mpr hr)),
      Complex.ofReal_re] at hre
    have hr_re : (-(r : ℂ))⁻¹.re = (-r)⁻¹ := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hr_re] at hre
    exact hre
  rw [← hIoc, ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioc]
  have hind_Ici : Integrable (Set.indicator (Set.Ici (1 : ℝ)) fun t : ℝ ↦ t ^ r)
      TauCeti.multHaar := (integrable_indicator_iff measurableSet_Ici).mpr
    (integrableOn_multHaar_Ici_one_rpow hr)
  have hmap_eq : (∫ x : ℝ, (Set.Ici (1 : ℝ)).indicator (fun t : ℝ ↦ t ^ r) x ∂TauCeti.multHaar) =
      ∫ x : ℝ, (Set.Ici (1 : ℝ)).indicator (fun t : ℝ ↦ t ^ r) x⁻¹ ∂TauCeti.multHaar := by
    conv_lhs => rw [← TauCeti.map_multHaar_inv]
    exact integral_map measurable_inv.aemeasurable
      (by rw [TauCeti.map_multHaar_inv]; exact hind_Ici.1)
  rw [hmap_eq]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.ae_pos_multHaar] with t ht
  by_cases hle : t ≤ 1
  · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, hle⟩
    have hmem' : t⁻¹ ∈ Set.Ici (1 : ℝ) := (one_le_inv₀ ht).mpr hle
    rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, Real.inv_rpow ht.le,
      Real.rpow_neg ht.le]
  · have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ hle h.2
    have hnot' : t⁻¹ ∉ Set.Ici (1 : ℝ) := fun h ↦ hle ((one_le_inv₀ ht).mp h)
    rw [Set.indicator_of_notMem hnot', Set.indicator_of_notMem hnot]

/-! ### 3. The $\omega$-Isotypic Adelic Theta Function $\Phi_{K,\omega}(f)$ -/

variable (K) in
/-- **The $\omega$-isotypic global adelic theta function**
$$\Phi_{K,\omega}(f)(x) := \int_{C_K^1} \Phi_K(f)(u \cdot x)\,\omega(u)\,\mathrm{d}\mu_1(u)$$
for a global adelic Schwartz–Bruhat function `f : AdelicSchwartz K`, a character
`ω : PontryaginDual (IdeleClassGroup.normOne K)`, and a finite left-invariant Haar measure `μ₁`
on `C_K¹`. -/
def isotypicAdelicTheta (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K))
    (x : IdeleClassGroup (𝓞 K) K) : ℂ :=
  ∫ u : IdeleClassGroup.normOne K,
    adelicThetaClass K f ((u : IdeleClassGroup (𝓞 K) K) * x) * ((ω u : Circle) : ℂ) ∂μ₁

theorem isotypicAdelicTheta_def (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K))
    (x : IdeleClassGroup (𝓞 K) K) :
    isotypicAdelicTheta K μ₁ f ω x =
      ∫ u : IdeleClassGroup.normOne K,
        adelicThetaClass K f ((u : IdeleClassGroup (𝓞 K) K) * x) * ((ω u : Circle) : ℂ) ∂μ₁ := by
  rfl

/-- Equivariance of `isotypicAdelicTheta` under `C_K¹`:
`Φ_{K,ω}(f)(v * x) = ω(v)⁻¹ * Φ_{K,ω}(f)(x)`. -/
theorem isotypicAdelicTheta_mul_normOne
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsMulLeftInvariant]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K))
    (v : IdeleClassGroup.normOne K) (x : IdeleClassGroup (𝓞 K) K) :
    isotypicAdelicTheta K μ₁ f ω ((v : IdeleClassGroup (𝓞 K) K) * x) =
      ((ω v⁻¹ : Circle) : ℂ) * isotypicAdelicTheta K μ₁ f ω x := by
  rw [isotypicAdelicTheta_def, isotypicAdelicTheta_def]
  have hshift := integral_mul_left_eq_self (μ := μ₁)
    (fun u : IdeleClassGroup.normOne K ↦
      adelicThetaClass K f ((u : IdeleClassGroup (𝓞 K) K) * x) * ((ω u : Circle) : ℂ)) v
  rw [← hshift, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have h1 : ((u : IdeleClassGroup (𝓞 K) K) * ((v : IdeleClassGroup (𝓞 K) K) * x)) =
      (((v * u : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K) * x) := by
    simp only [Subgroup.coe_mul]; rw [mul_comm (v : IdeleClassGroup (𝓞 K) K) u, mul_assoc]
  rw [h1, map_mul, Circle.coe_mul]
  have hinv : ((ω v⁻¹ : Circle) : ℂ) * ((ω v : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← map_mul, inv_mul_cancel, map_one, Circle.coe_one]
  calc adelicThetaClass K f (((v * u : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K) * x) *
          ((ω u : Circle) : ℂ)
      = (((ω v⁻¹ : Circle) : ℂ) * ((ω v : Circle) : ℂ)) *
          (adelicThetaClass K f
            (((v * u : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K) * x) *
            ((ω u : Circle) : ℂ)) := by rw [hinv, one_mul]
    _ = ((ω v⁻¹ : Circle) : ℂ) *
          (adelicThetaClass K f
            (((v * u : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K) * x) *
            (((ω v : Circle) : ℂ) * ((ω u : Circle) : ℂ))) := by ring

/-- **Global theta inversion for the $\omega$-isotypic theta function**:
$$\Phi_{K,\omega}(f)(x) + f(0) \int_{C_K^1} \omega\,\mathrm{d}\mu_1 =
  |x|_K^{-1}\Bigl(\Phi_{K,\omega^{-1}}(\hat{f})(x^{-1}) +
    \hat{f}(0) \int_{C_K^1} \omega\,\mathrm{d}\mu_1\Bigr).$$ -/
theorem isotypicAdelicTheta_inversion
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsInvInvariant]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K))
    (x : IdeleClassGroup (𝓞 K) K) :
    isotypicAdelicTheta K μ₁ f ω x +
        f 0 * (∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁) =
      ((ideleClassNormReal K x)⁻¹ : ℂ) *
        (isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ x⁻¹ +
          f.fourier 0 * (∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁)) := by
  have hint1 : Integrable (fun u : IdeleClassGroup.normOne K ↦
      adelicThetaClass K f ((u : IdeleClassGroup (𝓞 K) K) * x) * ((ω u : Circle) : ℂ)) μ₁ :=
    (((continuous_adelicThetaClass f).comp
        (continuous_subtypeVal.mul continuous_const)).mul
      (continuous_subtypeVal.comp ω.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun u : IdeleClassGroup.normOne K ↦ f 0 * ((ω u : Circle) : ℂ)) μ₁ :=
    (continuous_const.mul
      (continuous_subtypeVal.comp ω.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint3 : Integrable (fun u : IdeleClassGroup.normOne K ↦
      adelicThetaClass K f.fourier ((u : IdeleClassGroup (𝓞 K) K)⁻¹ * x⁻¹) *
        ((ω u : Circle) : ℂ)) μ₁ :=
    (((continuous_adelicThetaClass f.fourier).comp
        ((continuous_subtypeVal.comp continuous_inv).mul continuous_const)).mul
      (continuous_subtypeVal.comp ω.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint4 : Integrable (fun u : IdeleClassGroup.normOne K ↦
      f.fourier 0 * ((ω u : Circle) : ℂ)) μ₁ :=
    (continuous_const.mul
      (continuous_subtypeVal.comp ω.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hLHS : isotypicAdelicTheta K μ₁ f ω x +
        f 0 * (∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁) =
      ∫ u : IdeleClassGroup.normOne K,
        (adelicThetaClass K f ((u : IdeleClassGroup (𝓞 K) K) * x) + f 0) *
          ((ω u : Circle) : ℂ) ∂μ₁ := by
    rw [isotypicAdelicTheta_def, ← integral_const_mul, ← integral_add hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); ring
  have hRHS_inv : isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ x⁻¹ =
      ∫ u : IdeleClassGroup.normOne K,
        adelicThetaClass K f.fourier ((u : IdeleClassGroup (𝓞 K) K)⁻¹ * x⁻¹) *
          ((ω u : Circle) : ℂ) ∂μ₁ := by
    rw [isotypicAdelicTheta_def, ← integral_inv_eq_self _ μ₁]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hωinv : ((ω⁻¹ u⁻¹ : Circle) : ℂ) = ((ω u : Circle) : ℂ) := by
      change ((((ω u⁻¹)⁻¹ : Circle) : ℂ)) = _
      rw [map_inv, inv_inv]
    have huinv : ((u⁻¹ : IdeleClassGroup.normOne K) : IdeleClassGroup (𝓞 K) K) =
        (u : IdeleClassGroup (𝓞 K) K)⁻¹ := rfl
    rw [huinv, hωinv]
  have hRHS : ((ideleClassNormReal K x)⁻¹ : ℂ) *
        (isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ x⁻¹ +
          f.fourier 0 * (∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁)) =
      ∫ u : IdeleClassGroup.normOne K,
        ((ideleClassNormReal K x)⁻¹ : ℂ) *
          (adelicThetaClass K f.fourier ((u : IdeleClassGroup (𝓞 K) K)⁻¹ * x⁻¹) + f.fourier 0) *
          ((ω u : Circle) : ℂ) ∂μ₁ := by
    rw [hRHS_inv, ← integral_const_mul, ← integral_add hint3 hint4, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); ring
  rw [hLHS, hRHS]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hinv := adelicThetaClass_inversion f ((u : IdeleClassGroup (𝓞 K) K) * x)
  have hnorm_ux : ideleClassNormReal K ((u : IdeleClassGroup (𝓞 K) K) * x) =
      ideleClassNormReal K x := by
    rw [ideleClassNormReal_mul, ideleClassNormReal_def, IdeleClassGroup.mem_normOne_iff.mp
        u.property,
      Units.val_one, NNReal.coe_one, one_mul]
  have hmul_inv : ((u : IdeleClassGroup (𝓞 K) K) * x)⁻¹ =
      (u : IdeleClassGroup (𝓞 K) K)⁻¹ * x⁻¹ := by rw [mul_inv_rev, mul_comm]
  rw [hnorm_ux, hmul_inv] at hinv
  rw [hinv]

/-- **Homogeneous functional equation of $\Phi_{K,\omega}(f)$ for $\omega \neq 1$**:
$\Phi_{K,\omega}(f)(x) = |x|_K^{-1}\,\Phi_{K,\omega^{-1}}(\hat{f})(x^{-1})$,
with no vanishing assumptions on $f(0)$ or $\hat{f}(0)$. -/
theorem isotypicAdelicTheta_inversion_of_ne_one
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant]
    (f : AdelicSchwartz K) {ω : PontryaginDual (IdeleClassGroup.normOne K)} (hω : ω ≠ 1)
    (x : IdeleClassGroup (𝓞 K) K) :
    isotypicAdelicTheta K μ₁ f ω x =
      ((ideleClassNormReal K x)⁻¹ : ℂ) * isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ x⁻¹ := by
  have h := isotypicAdelicTheta_inversion μ₁ f ω x
  rw [integral_pontryaginDual_eq_zero_of_ne_one μ₁ hω] at h
  simp only [mul_zero, add_zero] at h
  exact h

/-- Homogeneous functional equation of $\Phi_{K,\omega}(f)$ when $f(0) = \hat{f}(0) = 0$. -/
theorem isotypicAdelicTheta_inversion_of_vanish
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsInvInvariant]
    {f : AdelicSchwartz K} (hf0 : f 0 = 0) (hfhat0 : f.fourier 0 = 0)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) (x : IdeleClassGroup (𝓞 K) K) :
    isotypicAdelicTheta K μ₁ f ω x =
      ((ideleClassNormReal K x)⁻¹ : ℂ) * isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ x⁻¹ := by
  have h := isotypicAdelicTheta_inversion μ₁ f ω x
  simp only [hf0, hfhat0, zero_mul, add_zero] at h
  exact h

/-- Continuity of `isotypicAdelicTheta K μ₁ f ω` on `C_K`, proved without any first-countability
assumption via tube-lemma uniform continuity on the compact fiber `C_K¹`. -/
@[continuity, fun_prop]
theorem continuous_isotypicAdelicTheta
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K)) :
    Continuous (isotypicAdelicTheta K μ₁ f ω) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := μ₁.real Set.univ
  have hM_nonneg : 0 ≤ M := measureReal_nonneg
  set δ : ℝ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  let F : IdeleClassGroup.normOne K × IdeleClassGroup (𝓞 K) K → ℂ := fun p ↦
    adelicThetaClass K f ((p.1 : IdeleClassGroup (𝓞 K) K) * p.2) * ((ω p.1 : Circle) : ℂ)
  have hF_cont : Continuous F :=
    ((continuous_adelicThetaClass f).comp
        ((continuous_subtypeVal.comp continuous_fst).mul continuous_snd)).mul
      (continuous_subtypeVal.comp (ω.continuous.comp continuous_fst))
  have hloc : ∀ u : IdeleClassGroup.normOne K,
      ∃ U : Set (IdeleClassGroup.normOne K), ∃ V : Set (IdeleClassGroup (𝓞 K) K),
        IsOpen U ∧ IsOpen V ∧ u ∈ U ∧ x₀ ∈ V ∧
        ∀ u' ∈ U, ∀ x ∈ V, dist (F (u', x)) (F (u', x₀)) < δ := fun u ↦ by
    have hcont_at : ContinuousAt (fun p : IdeleClassGroup.normOne K × IdeleClassGroup (𝓞 K) K ↦
        dist (F p) (F (p.1, x₀))) (u, x₀) :=
      Continuous.continuousAt (hF_cont.dist (hF_cont.comp (continuous_fst.prodMk continuous_const)))
    have hmem : (fun p : IdeleClassGroup.normOne K × IdeleClassGroup (𝓞 K) K ↦
        dist (F p) (F (p.1, x₀))) ⁻¹' Set.Iio δ ∈ 𝓝 (u, x₀) :=
      hcont_at.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simpa using hδ))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨U₀, hU₀, V₀, hV₀, hsub⟩ := hmem
    obtain ⟨U, hUU₀, hU_open, huU⟩ := mem_nhds_iff.mp hU₀
    obtain ⟨V, hVV₀, hV_open, hx₀V⟩ := mem_nhds_iff.mp hV₀
    exact ⟨U, V, hU_open, hV_open, huU, hx₀V, fun u' hu' x hx ↦ hsub ⟨hUU₀ hu', hVV₀ hx⟩⟩
  choose U V hU_open hV_open huU hx₀V hdist using hloc
  obtain ⟨S, hS_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, huU u⟩)
  let W : Set (IdeleClassGroup (𝓞 K) K) := ⋂ u ∈ S, V u
  have hW_open : IsOpen W := isOpen_biInter_finset fun u _ ↦ hV_open u
  have hx₀W : x₀ ∈ W := Set.mem_iInter₂.mpr fun u _ ↦ hx₀V u
  refine Filter.mem_of_superset (hW_open.mem_nhds hx₀W) fun x hxW ↦ ?_
  have hint : ∀ z : IdeleClassGroup (𝓞 K) K,
      Integrable (fun u : IdeleClassGroup.normOne K ↦ F (u, z)) μ₁ := fun z ↦
    (hF_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ u : IdeleClassGroup.normOne K, ‖F (u, x) - F (u, x₀)‖ ≤ δ := fun u ↦ by
    have hu_cov := hS_cover (Set.mem_univ u)
    simp only [Set.mem_iUnion] at hu_cov
    obtain ⟨u₁, hu₁S, huU₁⟩ := hu_cov
    have hxV₁ : x ∈ V u₁ := Set.mem_iInter₂.mp hxW u₁ hu₁S
    rw [← dist_eq_norm]
    exact (hdist u₁ u huU₁ x hxV₁).le
  change dist (isotypicAdelicTheta K μ₁ f ω x) (isotypicAdelicTheta K μ₁ f ω x₀) < ε
  rw [dist_eq_norm, isotypicAdelicTheta_def, isotypicAdelicTheta_def,
    ← integral_sub (hint x) (hint x₀)]
  have hbound : ‖∫ u : IdeleClassGroup.normOne K, (F (u, x) - F (u, x₀)) ∂μ₁‖ ≤ δ * M := by
    have h := norm_integral_le_of_norm_le_const (μ := μ₁) (C := δ)
      (Filter.Eventually.of_forall hpt)
    simpa [M, mul_comm] using h
  calc ‖∫ u : IdeleClassGroup.normOne K, (F (u, x) - F (u, x₀)) ∂μ₁‖
      ≤ δ * M := hbound
    _ < δ * (M + 1) := by nlinarith
    _ = ε := by dsimp only [δ]; field_simp [show M + 1 ≠ 0 by linarith]

/-- Rapid decay of $\Phi_{K,\omega}(f)(x)$ as $|x|_K \to \infty$ for every `f` and `ω`. -/
theorem exists_norm_isotypicAdelicTheta_le_rpow_neg
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : IdeleClassGroup (𝓞 K) K, 1 ≤ ideleClassNormReal K x →
        ‖isotypicAdelicTheta K μ₁ f ω x‖ ≤ C * (ideleClassNormReal K x) ^ (-(N : ℤ)) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_norm_adelicThetaClass_le_rpow_neg f N
  refine ⟨C₀ * μ₁.real Set.univ, by positivity, fun x hx ↦ ?_⟩
  rw [isotypicAdelicTheta_def]
  have hpt : ∀ u : IdeleClassGroup.normOne K,
      ‖adelicThetaClass K f ((u : IdeleClassGroup (𝓞 K) K) * x) * ((ω u : Circle) : ℂ)‖ ≤
        C₀ * (ideleClassNormReal K x) ^ (-(N : ℤ)) := fun u ↦ by
    rw [norm_mul, Circle.norm_coe, mul_one]
    have hnorm : ideleClassNormReal K ((u : IdeleClassGroup (𝓞 K) K) * x) =
        ideleClassNormReal K x := by
      rw [ideleClassNormReal_mul, ideleClassNormReal_def, IdeleClassGroup.mem_normOne_iff.mp
          u.property,
        Units.val_one, NNReal.coe_one, one_mul]
    rw [← hnorm]
    exact hbound _ (hnorm.symm ▸ hx)
  calc ‖∫ u : IdeleClassGroup.normOne K,
          adelicThetaClass K f ((u : IdeleClassGroup (𝓞 K) K) * x) * ((ω u : Circle) : ℂ) ∂μ₁‖
      ≤ (C₀ * (ideleClassNormReal K x) ^ (-(N : ℤ))) * μ₁.real Set.univ := by
        simpa [mul_comm] using norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hpt)
    _ = C₀ * μ₁.real Set.univ * (ideleClassNormReal K x) ^ (-(N : ℤ)) := by ring

/-- Growth bound $O(|x|_K^{-1})$ of $\Phi_{K,\omega}(f)(x)$ as $|x|_K \to 0$ for any `f`, `ω`. -/
theorem exists_norm_isotypicAdelicTheta_le_inv
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : AdelicSchwartz K) (ω : PontryaginDual (IdeleClassGroup.normOne K)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : IdeleClassGroup (𝓞 K) K, ideleClassNormReal K x ≤ 1 →
        ‖isotypicAdelicTheta K μ₁ f ω x‖ ≤ C * (ideleClassNormReal K x)⁻¹ := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_norm_adelicThetaClass_le_inv f
  refine ⟨C₀ * μ₁.real Set.univ, by positivity, fun x hx ↦ ?_⟩
  rw [isotypicAdelicTheta_def]
  have hpt : ∀ u : IdeleClassGroup.normOne K,
      ‖adelicThetaClass K f ((u : IdeleClassGroup (𝓞 K) K) * x) * ((ω u : Circle) : ℂ)‖ ≤
        C₀ * (ideleClassNormReal K x)⁻¹ := fun u ↦ by
    rw [norm_mul, Circle.norm_coe, mul_one]
    have hnorm : ideleClassNormReal K ((u : IdeleClassGroup (𝓞 K) K) * x) =
        ideleClassNormReal K x := by
      rw [ideleClassNormReal_mul, ideleClassNormReal_def, IdeleClassGroup.mem_normOne_iff.mp
          u.property,
        Units.val_one, NNReal.coe_one, one_mul]
    rw [← hnorm]
    exact hbound _ (hnorm.symm ▸ hx)
  calc ‖∫ u : IdeleClassGroup.normOne K,
          adelicThetaClass K f ((u : IdeleClassGroup (𝓞 K) K) * x) * ((ω u : Circle) : ℂ) ∂μ₁‖
      ≤ (C₀ * (ideleClassNormReal K x)⁻¹) * μ₁.real Set.univ := by
        simpa [mul_comm] using norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hpt)
    _ = C₀ * μ₁.real Set.univ * (ideleClassNormReal K x)⁻¹ := by ring

/-- **Rapid decay of $\Phi_{K,\omega}(f)(x)$ near $0$ for every nontrivial $\omega \neq 1$**:
for every `N : ℕ`, there exists `C ≥ 0` such that
`‖isotypicAdelicTheta K μ₁ f ω x‖ ≤ C * |x|_K ^ N` for all `|x|_K ≤ 1`. -/
theorem exists_norm_isotypicAdelicTheta_le_rpow_pos_of_ne_one
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    [μ₁.IsInvInvariant]
    (f : AdelicSchwartz K) {ω : PontryaginDual (IdeleClassGroup.normOne K)} (hω : ω ≠ 1) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : IdeleClassGroup (𝓞 K) K, ideleClassNormReal K x ≤ 1 →
        ‖isotypicAdelicTheta K μ₁ f ω x‖ ≤ C * (ideleClassNormReal K x) ^ N := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_isotypicAdelicTheta_le_rpow_neg μ₁ f.fourier ω⁻¹ (N + 1)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [isotypicAdelicTheta_inversion_of_ne_one μ₁ f hω x, norm_mul]
  have hx_pos : 0 < ideleClassNormReal K x := ideleClassNormReal_pos x
  have hnorm_xinv : ‖((ideleClassNormReal K x)⁻¹ : ℂ)‖ = (ideleClassNormReal K x)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  have hinv_ge : 1 ≤ ideleClassNormReal K x⁻¹ := by
    rw [ideleClassNormReal_inv]; exact (one_le_inv₀ hx_pos).mpr hx
  have hb := hbound x⁻¹ hinv_ge
  rw [ideleClassNormReal_inv, inv_zpow, zpow_neg, inv_inv, zpow_natCast, pow_succ] at hb
  rw [hnorm_xinv]
  calc (ideleClassNormReal K x)⁻¹ * ‖isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ x⁻¹‖
      ≤ (ideleClassNormReal K x)⁻¹ *
          (C * ((ideleClassNormReal K x) ^ N * ideleClassNormReal K x)) :=
        mul_le_mul_of_nonneg_left hb (inv_pos.mpr hx_pos).le
    _ = C * (ideleClassNormReal K x) ^ N := by
        have hne := hx_pos.ne'
        field_simp [hne]

/-- **Rapid decay of $\Phi_{K,\omega}(f)(x)$ near $0$ when $f(0) = \hat{f}(0) = 0$**:
for every `N : ℕ`, there exists `C ≥ 0` such that
`‖isotypicAdelicTheta K μ₁ f ω x‖ ≤ C * |x|_K ^ N` for all `|x|_K ≤ 1`. -/
theorem exists_norm_isotypicAdelicTheta_le_rpow_pos_of_vanish
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁] [μ₁.IsInvInvariant]
    {f : AdelicSchwartz K} (hf0 : f 0 = 0) (hfhat0 : f.fourier 0 = 0)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : IdeleClassGroup (𝓞 K) K, ideleClassNormReal K x ≤ 1 →
        ‖isotypicAdelicTheta K μ₁ f ω x‖ ≤ C * (ideleClassNormReal K x) ^ N := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_isotypicAdelicTheta_le_rpow_neg μ₁ f.fourier ω⁻¹ (N + 1)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [isotypicAdelicTheta_inversion_of_vanish μ₁ hf0 hfhat0 ω x, norm_mul]
  have hx_pos : 0 < ideleClassNormReal K x := ideleClassNormReal_pos x
  have hnorm_xinv : ‖((ideleClassNormReal K x)⁻¹ : ℂ)‖ = (ideleClassNormReal K x)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  have hinv_ge : 1 ≤ ideleClassNormReal K x⁻¹ := by
    rw [ideleClassNormReal_inv]; exact (one_le_inv₀ hx_pos).mpr hx
  have hb := hbound x⁻¹ hinv_ge
  rw [ideleClassNormReal_inv, inv_zpow, zpow_neg, inv_inv, zpow_natCast, pow_succ] at hb
  rw [hnorm_xinv]
  calc (ideleClassNormReal K x)⁻¹ * ‖isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ x⁻¹‖
      ≤ (ideleClassNormReal K x)⁻¹ *
          (C * ((ideleClassNormReal K x) ^ N * ideleClassNormReal K x)) :=
        mul_le_mul_of_nonneg_left hb (inv_pos.mpr hx_pos).le
    _ = C * (ideleClassNormReal K x) ^ N := by
        have hne := hx_pos.ne'
        field_simp [hne]

end NumberField.IdelicZeta
