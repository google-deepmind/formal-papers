/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.EvolutionSpace.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous

import PaperLib.Analysis.Sobolev.AubinLions
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Sobolev.EvolutionSpace.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Vector-Valued Interval Energy Sobolev Spaces

For a real Hilbert space `H` and endpoints `a, b : ℝ`, `FiniteElement.IntervalEnergySpace H a b`
models the vector-valued Sobolev space `H¹(a, b; H)` of trajectories `u ∈ L²(a, b; H)` with weak
time derivative `u' ∈ L²(a, b; H)` on `(a, b)`, wrapping
`TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) a b`. When `a < b` (`[Fact (a < b)]`), it
carries the initial-value energy inner product
`⟪u, v⟫_ℝ = ∫ t in Ioo a b, ⟪u'(t), v'(t)⟫_ℝ + ⟪u(a), v(a)⟫_ℝ` and norm
`‖u‖ ^ 2 = ‖u'‖_{L²} ^ 2 + ‖u(a)‖_H ^ 2`, under which the Volterra primitive
`(f, g) ↦ (t ↦ g + ∫ s in a..t, f s)` is a linear isometric isomorphism from `L²(a, b; H) ×₂ H`.

## Main declarations

* Carrier & Volterra isometry: `FiniteElement.IntervalEnergySpace`, `toEvolutionSpaceLinearEquiv`,
  `energyJetEquiv`, `energyJetLIE`, `volterraPrimitiveLIE`, `volterraPrimitiveCLM`,
  `toEvolutionSpaceCLE`.
* Projections & calculus: `weakDerivL`, `toContinuousMapL`, `evalAtL`, `evalLeftL`, `evalRightL`,
  `toL2L`, `inner_eq_add`, `inner_eq_integral_add`, `norm_sq_eq`, `inner_volterraPrimitive_left`,
  `evalAtL_sub_evalAtL`, `toL2L_ae_eq_toContinuousMapL`, `toContinuousMapL_injective`,
  `toL2L_injective`, `integral_inner_weakDerivL_eq_sub`.
* Sharp embeddings & compactness: `exists_pos_h1Norm_equiv`, `norm_toContinuousMapL_le`,
  `norm_toContinuousMapL_eq`, `norm_toL2L_le`, `sqrt_sub_le_norm_toL2L`, `norm_toL2L_pos`,
  `isCompactOperator_toL2L`.
* Curve constructors, composition & `H²`: `absolutelyContinuousOnInterval_toContinuousMapL`,
  `ofAbsolutelyContinuous`, `ofContDiffOn`, `compContDiff`, `FiniteElement.intervalH2Submodule`,
  `FiniteElement.secondWeakDeriv`, `FiniteElement.hasWeakLineDerivOn_secondWeakDeriv`,
  `FiniteElement.secondWeakDeriv_eq_iff`, `FiniteElement.secondWeakDerivLinear`,
  `FiniteElement.firstDerivOfMemH2`,
  `FiniteElement.volterraPrimitive_toL2L_mem_intervalH2Submodule`,
  `FiniteElement.volterraPrimitive_mem_intervalH2Submodule`.
* Unit-interval witnesses: `FiniteElement.unitAffineEnergyWitness`,
  `FiniteElement.norm_toContinuousMapL_unitAffineEnergyWitness`,
  `FiniteElement.unitRampEnergyWitness`,
  `FiniteElement.unitRampEnergyWitness_notMem_intervalH2Submodule`.

## References

* Matthias Chung, Justin Krueger, Honghu Liu, *Least-Squares Finite Element Method for Ordinary
  Differential Equations*, arXiv:2109.15133 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace NNReal Topology

namespace FiniteElement

/-! ### 1. Carrier and Unconditional Module Structure -/

/-- Vector-valued Sobolev space `H¹(a, b; H)` of trajectories `u ∈ L²(a, b; H)` with weak time
derivative `u' ∈ L²(a, b; H)` on `(a, b)`, equipped when `a < b` with the initial-value energy
inner product `⟪u, v⟫_ℝ = ⟪u', v'⟫_{L²} + ⟪u(a), v(a)⟫_H`. -/
@[ext]
structure IntervalEnergySpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (a b : ℝ) where
  /-- Underlying Gelfand evolution-space element for the identity pivot `id : H →L[ℝ] H`. -/
  toEvolutionSpace : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) a b

namespace IntervalEnergySpace

section Algebraic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {a b : ℝ}

/-- `IntervalEnergySpace.toEvolutionSpace` is injective. -/
theorem toEvolutionSpace_injective :
    Function.Injective (toEvolutionSpace (H := H) (a := a) (b := b)) :=
  fun _ _ ↦ IntervalEnergySpace.ext

/-- Zero trajectory in `IntervalEnergySpace H a b`. -/
instance instZero : Zero (IntervalEnergySpace H a b) := ⟨⟨0⟩⟩
/-- Pointwise sum in `IntervalEnergySpace H a b`. -/
instance instAdd : Add (IntervalEnergySpace H a b) :=
    ⟨fun u v ↦ ⟨u.toEvolutionSpace + v.toEvolutionSpace⟩⟩
/-- Negation in `IntervalEnergySpace H a b`. -/
instance instNeg : Neg (IntervalEnergySpace H a b) := ⟨fun u ↦ ⟨-u.toEvolutionSpace⟩⟩
/-- Subtraction in `IntervalEnergySpace H a b`. -/
instance instSub : Sub (IntervalEnergySpace H a b) :=
    ⟨fun u v ↦ ⟨u.toEvolutionSpace - v.toEvolutionSpace⟩⟩
/-- Natural-number scalar multiplication in `IntervalEnergySpace H a b`. -/
instance instSMulNat : SMul ℕ (IntervalEnergySpace H a b) := ⟨fun n u ↦ ⟨n • u.toEvolutionSpace⟩⟩
/-- Integer scalar multiplication in `IntervalEnergySpace H a b`. -/
instance instSMulInt : SMul ℤ (IntervalEnergySpace H a b) := ⟨fun n u ↦ ⟨n • u.toEvolutionSpace⟩⟩
/-- Real scalar multiplication in `IntervalEnergySpace H a b`. -/
instance instSMulReal : SMul ℝ (IntervalEnergySpace H a b) := ⟨fun c u ↦ ⟨c • u.toEvolutionSpace⟩⟩
/-- Inhabited instance on `IntervalEnergySpace H a b` witnessed by `0`. -/
instance instInhabited : Inhabited (IntervalEnergySpace H a b) := ⟨0⟩

@[simp, grind =] theorem zero_toEvolutionSpace :
    (0 : IntervalEnergySpace H a b).toEvolutionSpace = 0 := by rfl
@[simp, grind =] theorem add_toEvolutionSpace (u v : IntervalEnergySpace H a b) :
    (u + v).toEvolutionSpace = u.toEvolutionSpace + v.toEvolutionSpace := by rfl
@[simp, grind =] theorem neg_toEvolutionSpace (u : IntervalEnergySpace H a b) :
    (-u).toEvolutionSpace = -u.toEvolutionSpace := by rfl
@[simp, grind =] theorem sub_toEvolutionSpace (u v : IntervalEnergySpace H a b) :
    (u - v).toEvolutionSpace = u.toEvolutionSpace - v.toEvolutionSpace := by rfl
@[simp, grind =] theorem smul_toEvolutionSpace (c : ℝ) (u : IntervalEnergySpace H a b) :
    (c • u).toEvolutionSpace = c • u.toEvolutionSpace := by rfl

/-- Unconditional additive group structure on `IntervalEnergySpace H a b`. -/
instance instAddCommGroup : AddCommGroup (IntervalEnergySpace H a b) :=
  toEvolutionSpace_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Unconditional `ℝ`-module structure on `IntervalEnergySpace H a b`. -/
instance instModule : Module ℝ (IntervalEnergySpace H a b) :=
  toEvolutionSpace_injective.module ℝ
    { toFun := toEvolutionSpace, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Linear equivalence between `IntervalEnergySpace H a b` and
`TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) a b`. -/
def toEvolutionSpaceLinearEquiv :
    IntervalEnergySpace H a b ≃ₗ[ℝ] TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) a b where
  toFun := toEvolutionSpace
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding identity for `toEvolutionSpaceLinearEquiv`. -/
theorem toEvolutionSpaceLinearEquiv_def (u : IntervalEnergySpace H a b) :
    toEvolutionSpaceLinearEquiv u = u.toEvolutionSpace := by rfl
@[simp, grind =] theorem toEvolutionSpaceLinearEquiv_apply (u : IntervalEnergySpace H a b) :
    toEvolutionSpaceLinearEquiv u = u.toEvolutionSpace := by rfl
@[simp, grind =] theorem toEvolutionSpaceLinearEquiv_symm_apply
    (v : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) a b) :
    (toEvolutionSpaceLinearEquiv (H := H) (a := a) (b := b)).symm v = ⟨v⟩ := by rfl

end Algebraic

/-! ### 2. Volterra Primitive Isometry and Hilbert Space Structure -/

section MeasureHelpers

private lemma isFiniteMeasure_restrict_Ioo (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne

/-- Any curve continuous on the compact interval `Icc a b` belongs to `L²(Ioo a b)`. -/
theorem memLp_two_Ioo_of_continuousOn_Icc {F : Type*} [NormedAddCommGroup F] {a b : ℝ}
    {w : ℝ → F} (hw : ContinuousOn w (Icc a b)) :
    MemLp w 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict_Ioo a b
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine MemLp.of_bound (hw.aestronglyMeasurable measurableSet_Icc |>.mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

private lemma intervalIntegrable_lp_two {F : Type*} [NormedAddCommGroup F]
    {a b : ℝ} (hab : a ≤ b) (f : Lp F 2 (volume.restrict (Ioo a b))) :
    IntervalIntegrable f volume a b := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict_Ioo a b
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 ((Lp.memLp f).integrable one_le_two)

private lemma norm_integral_lp_two_sq_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (f : Lp F 2 (volume.restrict (Ioo a b))) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖∫ s in a..t, f s‖ ^ 2 ≤ (t - a) * ‖f‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict_Ioo a b
  have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
  have : IsFiniteMeasure (volume.restrict (Ioo a t)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hf_sub : MemLp f 2 (volume.restrict (Ioo a t)) := by
    simpa [Measure.restrict_restrict_of_subset hsub] using (Lp.memLp f).restrict (Ioo a t)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (μ := volume.restrict (Ioo a t)) (f := fun _ ↦ (1 : ℝ)) (g := fun s ↦ ‖f s‖)
    (memLp_const 1) hf_sub.norm
  simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo_of_le ht.1] at hcs
  have hint_eq : ∫ s in a..t, f s = ∫ s in Ioo a t, f s := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  have hmono : ∫ s in Ioo a t, ‖f s‖ ^ 2 ≤ ∫ s in Ioo a b, ‖f s‖ ^ 2 :=
    setIntegral_mono_set ((Lp.memLp f).integrable_norm_pow two_ne_zero)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub)
  calc ‖∫ s in a..t, f s‖ ^ 2 = ‖∫ s in Ioo a t, f s‖ ^ 2 := by rw [hint_eq]
    _ ≤ (∫ s in Ioo a t, ‖f s‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (MeasureTheory.norm_integral_le_integral_norm _) 2
    _ ≤ (t - a) * ∫ s in Ioo a t, ‖f s‖ ^ 2 := hcs
    _ ≤ (t - a) * ∫ s in Ioo a b, ‖f s‖ ^ 2 := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr ht.1)
    _ = (t - a) * ‖f‖ ^ 2 := by rw [Lp.integral_norm_sq_eq_norm_sq]

private lemma integral_toLp_eq_of_mem_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {d : ℝ → F} (hd : MemLp d 2 (volume.restrict (Ioo a b))) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ s in a..t, (hd.toLp d) s = ∫ s in a..t, d s := by
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hd.coeFn_toLp)

end MeasureHelpers

section HilbertStructure
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {a b : ℝ}

variable (H) in
private def rieszToDualCLM : H →L[ℝ] StrongDual ℝ H :=
  (InnerProductSpace.toDual ℝ H).toLinearIsometry.toContinuousLinearMap

variable (H) in
private def rieszFromDualCLM : StrongDual ℝ H →L[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap

private lemma gelfandDual_id_eq_rieszToDualCLM (x : H) :
    (ContinuousLinearMap.id ℝ H).gelfandDual (ContinuousLinearMap.id ℝ H x) =
      rieszToDualCLM H x := by
  ext y; rw [ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply]; rfl

private lemma rieszFromDualCLM_rieszToDualCLM (x : H) :
    rieszFromDualCLM H (rieszToDualCLM H x) = x :=
  (InnerProductSpace.toDual ℝ H).symm_apply_apply x

private def rawWeakDeriv (u : IntervalEnergySpace H a b) : Lp H 2 (volume.restrict (Ioo a b)) :=
  (rieszFromDualCLM H).compLpL 2 (volume.restrict (Ioo a b))
    (TauCeti.EvolutionSpace.timeDeriv u.toEvolutionSpace)

private lemma norm_rawWeakDeriv_eq (u : IntervalEnergySpace H a b) :
    ‖rawWeakDeriv u‖ = ‖TauCeti.EvolutionSpace.timeDeriv u.toEvolutionSpace‖ := by
  rw [rawWeakDeriv, Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [(rieszFromDualCLM H).coeFn_compLpL
    (TauCeti.EvolutionSpace.timeDeriv u.toEvolutionSpace)] with t ht
  rw [ht]; exact (InnerProductSpace.toDual ℝ H).symm.norm_map _

private lemma hasWeakLineDerivOn_raw (u : IntervalEnergySpace H a b) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (TauCeti.EvolutionSpace.value u.toEvolutionSpace) (rawWeakDeriv u) 1 := by
  have h := (TauCeti.EvolutionSpace.hasWeakLineDerivOn u.toEvolutionSpace).clm_comp
    (rieszFromDualCLM H)
  refine (h.congr_ae (Eventually.of_forall fun t ↦ ?_)).congr_ae_deriv
    ((rieszFromDualCLM H).coeFn_compLpL (TauCeti.EvolutionSpace.timeDeriv u.toEvolutionSpace)).symm
  dsimp only; rw [gelfandDual_id_eq_rieszToDualCLM, rieszFromDualCLM_rieszToDualCLM]

/-- Construct an element of `IntervalEnergySpace H a b` from an `L²(a, b; H)` value field and its
`L²(a, b; H)` weak time derivative. -/
def ofHasWeakLineDerivOn (u d : Lp H 2 (volume.restrict (Ioo a b)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u d 1) :
    IntervalEnergySpace H a b := by
  let dLp := (rieszToDualCLM H).compLpL 2 (volume.restrict (Ioo a b)) d
  refine ⟨TauCeti.EvolutionSpace.mk u dLp (((h.clm_comp (rieszToDualCLM H)).congr_ae
    (Eventually.of_forall fun t ↦ ?_)).congr_ae_deriv ((rieszToDualCLM H).coeFn_compLpL d).symm)⟩
  dsimp only; rw [gelfandDual_id_eq_rieszToDualCLM]

private lemma value_ofHasWeakLineDerivOn (u d : Lp H 2 (volume.restrict (Ioo a b)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u d 1) :
    TauCeti.EvolutionSpace.value (ofHasWeakLineDerivOn u d h).toEvolutionSpace = u := by
  rw [ofHasWeakLineDerivOn, TauCeti.EvolutionSpace.value_mk]

private lemma rawWeakDeriv_ofHasWeakLineDerivOn (u d : Lp H 2 (volume.restrict (Ioo a b)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u d 1) :
    rawWeakDeriv (ofHasWeakLineDerivOn u d h) = d := by
  apply Lp.ext; rw [rawWeakDeriv, ofHasWeakLineDerivOn, TauCeti.EvolutionSpace.timeDeriv_mk]
  filter_upwards [(rieszFromDualCLM H).coeFn_compLpL
      ((rieszToDualCLM H).compLpL 2 (volume.restrict (Ioo a b)) d),
    (rieszToDualCLM H).coeFn_compLpL d] with t ht1 ht2
  rw [ht1, ht2, rieszFromDualCLM_rieszToDualCLM]

variable [Fact (a < b)]

variable (a b) in
/-- Left endpoint `a` viewed as an element of `Set.Icc a b` when `a < b`. -/
def leftEndpoint : Icc a b := ⟨a, left_mem_Icc.mpr (Fact.out : a < b).le⟩
variable (a b) in
/-- Right endpoint `b` viewed as an element of `Set.Icc a b` when `a < b`. -/
def rightEndpoint : Icc a b := ⟨b, right_mem_Icc.mpr (Fact.out : a < b).le⟩
@[simp, grind =] theorem coe_leftEndpoint : ((leftEndpoint a b : Icc a b) : ℝ) = a := by rfl
@[simp, grind =] theorem coe_rightEndpoint : ((rightEndpoint a b : Icc a b) : ℝ) = b := by rfl

private def rawToContinuousMap (u : IntervalEnergySpace H a b) : C(Icc a b, H) :=
  TauCeti.EvolutionSpace.toContinuousMap (Fact.out : a < b) u.toEvolutionSpace
private def rawEvalLeft (u : IntervalEnergySpace H a b) : H :=
  rawToContinuousMap u (leftEndpoint a b)
private def rawVolterraFun (f : Lp H 2 (volume.restrict (Ioo a b))) (g : H) : ℝ → H :=
  fun t ↦ g + ∫ s in a..t, f s

omit [CompleteSpace H] in
private lemma continuousOn_rawVolterraFun (f : Lp H 2 (volume.restrict (Ioo a b))) (g : H) :
    ContinuousOn (rawVolterraFun f g) (Icc a b) := by
  have hab : a ≤ b := (Fact.out : a < b).le
  rw [← uIcc_of_le hab]
  exact continuousOn_const.add
    (intervalIntegral.continuousOn_primitive_interval' (intervalIntegrable_lp_two hab f)
      left_mem_uIcc)

private def rawVolterra (f : Lp H 2 (volume.restrict (Ioo a b))) (g : H) :
    IntervalEnergySpace H a b := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict_Ioo a b
  have hw_mem := memLp_two_Ioo_of_continuousOn_Icc (continuousOn_rawVolterraFun f g)
  have hweakH := ((TauCeti.hasWeakLineDerivOn_const
    (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := (1 : ℝ)) g).add
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
      ((Lp.memLp f).integrable one_le_two))).congr_ae_deriv (EventuallyEq.of_eq (zero_add _))
  exact ofHasWeakLineDerivOn (hw_mem.toLp (rawVolterraFun f g)) f
    (hweakH.congr_ae hw_mem.coeFn_toLp.symm)

private lemma rawToContinuousMap_rawVolterra (f : Lp H 2 (volume.restrict (Ioo a b))) (g : H) :
    rawToContinuousMap (rawVolterra f g) = ⟨(Icc a b).domRestrict (rawVolterraFun f g),
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_rawVolterraFun f g)⟩ := by
  rw [rawToContinuousMap, TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
  have hw_mem := memLp_two_Ioo_of_continuousOn_Icc (continuousOn_rawVolterraFun f g)
  change (fun t ↦ TauCeti.EvolutionSpace.value (rawVolterra f g).toEvolutionSpace t) =ᵐ[_] _
  rw [rawVolterra, value_ofHasWeakLineDerivOn]
  filter_upwards [hw_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [ht, projIcc_of_mem (Fact.out : a < b).le (Ioo_subset_Icc_self hmem)]; rfl

private lemma rawWeakDeriv_rawVolterra (f : Lp H 2 (volume.restrict (Ioo a b))) (g : H) :
    rawWeakDeriv (rawVolterra f g) = f := by
  rw [rawVolterra, rawWeakDeriv_ofHasWeakLineDerivOn]

private lemma rawEvalLeft_rawVolterra (f : Lp H 2 (volume.restrict (Ioo a b))) (g : H) :
    rawEvalLeft (rawVolterra f g) = g := by
  rw [rawEvalLeft, rawToContinuousMap_rawVolterra]
  change g + ∫ s in a..a, f s = g; rw [intervalIntegral.integral_same, add_zero]

private lemma rawToContinuousMap_eq_ftc (u : IntervalEnergySpace H a b) (t : Icc a b) :
    rawToContinuousMap u t = rawEvalLeft u + ∫ s in a..(t : ℝ), rawWeakDeriv u s := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict_Ioo a b
  have hab : a < b := Fact.out
  let w : ℝ → H := fun r ↦ rawToContinuousMap u (projIcc a b hab.le r)
  have hw : ContinuousOn w (Icc a b) :=
    ((rawToContinuousMap u).continuous.comp continuous_projIcc).continuousOn
  have hftc := (hasWeakLineDerivOn_raw u).integral_eq_sub
    ((Lp.memLp (rawWeakDeriv u)).integrable one_le_two) hw
    (TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hab u.toEvolutionSpace)
    (left_mem_Icc.mpr hab.le) t.property
  have hwa : w a = rawEvalLeft u :=
    congrArg (rawToContinuousMap u) (projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le))
  have hwt : w t = rawToContinuousMap u t :=
    congrArg (rawToContinuousMap u) (projIcc_of_mem hab.le t.property)
  rw [hwt, hwa] at hftc; rw [hftc, add_sub_cancel]

/-- Linear equivalence sending `u : IntervalEnergySpace H a b` to its energy jet
`(u', u(a)) ∈ L²(a, b; H) ×₂ H`, with inverse given by the Volterra primitive. -/
def energyJetEquiv :
    IntervalEnergySpace H a b ≃ₗ[ℝ] WithLp 2 (Lp H 2 (volume.restrict (Ioo a b)) × H) where
  toFun u := WithLp.toLp 2 (rawWeakDeriv u, rawEvalLeft u)
  map_add' u v := by
    apply WithLp.ofLp_injective; ext1
    · simp [rawWeakDeriv, map_add]
    · simp [rawEvalLeft, rawToContinuousMap, map_add]
  map_smul' c u := by
    apply WithLp.ofLp_injective; ext1
    · simp [rawWeakDeriv, map_smul]
    · simp [rawEvalLeft, rawToContinuousMap, map_smul]
  invFun p := rawVolterra p.fst p.snd
  left_inv u := by
    apply IntervalEnergySpace.ext
    apply TauCeti.EvolutionSpace.toContinuousMap_injective (Fact.out : a < b) Function.injective_id
    ext t; change rawToContinuousMap (rawVolterra _ _) t = rawToContinuousMap u t
    rw [rawToContinuousMap_rawVolterra, rawToContinuousMap_eq_ftc]; rfl
  right_inv p := by
    apply WithLp.ofLp_injective; ext1
    · exact rawWeakDeriv_rawVolterra p.fst p.snd
    · exact rawEvalLeft_rawVolterra p.fst p.snd

/-- Initial-value energy norm on `IntervalEnergySpace H a b` pulled back along `energyJetEquiv`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (IntervalEnergySpace H a b) :=
  NormedAddCommGroup.induced _ _ (energyJetEquiv (H := H) (a := a) (b := b))
    (energyJetEquiv (H := H) (a := a) (b := b)).injective

/-- Initial-value energy inner product on `IntervalEnergySpace H a b` via `energyJetEquiv`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (IntervalEnergySpace H a b) :=
  InnerProductSpace.induced (energyJetEquiv (H := H) (a := a) (b := b))

/-- Linear isometric isomorphism `u ↦ (u', u(a))` onto `L²(a, b; H) ×₂ H`. -/
def energyJetLIE :
    IntervalEnergySpace H a b ≃ₗᵢ[ℝ] WithLp 2 (Lp H 2 (volume.restrict (Ioo a b)) × H) :=
  { energyJetEquiv (H := H) (a := a) (b := b) with norm_map' := fun _ ↦ rfl }

/-- Unfolding identity for `energyJetLIE`. -/
theorem energyJetLIE_def :
    (energyJetLIE (H := H) (a := a) (b := b)).toLinearEquiv =
      energyJetEquiv (H := H) (a := a) (b := b) := by rfl

/-- Linear isometric isomorphism `(f, g) ↦ (t ↦ g + ∫ s in a..t, f s)` from `L²(a, b; H) ×₂ H`
onto `IntervalEnergySpace H a b`. -/
def volterraPrimitiveLIE :
    WithLp 2 (Lp H 2 (volume.restrict (Ioo a b)) × H) ≃ₗᵢ[ℝ] IntervalEnergySpace H a b :=
  (energyJetLIE (H := H) (a := a) (b := b)).symm

/-- Unfolding identity for `volterraPrimitiveLIE`. -/
theorem volterraPrimitiveLIE_def :
    volterraPrimitiveLIE (H := H) (a := a) (b := b) =
      (energyJetLIE (H := H) (a := a) (b := b)).symm := by rfl
@[simp, grind =] theorem energyJetLIE_symm :
    (energyJetLIE (H := H) (a := a) (b := b)).symm =
      volterraPrimitiveLIE (H := H) (a := a) (b := b) := by rfl
@[simp, grind =] theorem volterraPrimitiveLIE_symm :
    (volterraPrimitiveLIE (H := H) (a := a) (b := b)).symm =
      energyJetLIE (H := H) (a := a) (b := b) := by rfl

/-- Continuous linear Volterra primitive operator `(f, g) ↦ (t ↦ g + ∫ s in a..t, f s)`. -/
def volterraPrimitiveCLM :
    WithLp 2 (Lp H 2 (volume.restrict (Ioo a b)) × H) →L[ℝ] IntervalEnergySpace H a b :=
  (volterraPrimitiveLIE (H := H) (a := a) (b := b)).toLinearIsometry.toContinuousLinearMap

/-- Unfolding identity for `volterraPrimitiveCLM`. -/
theorem volterraPrimitiveCLM_def :
    volterraPrimitiveCLM (H := H) (a := a) (b := b) =
      (volterraPrimitiveLIE (H := H) (a := a) (b := b)).toLinearIsometry.toContinuousLinearMap := by
  rfl
@[simp, grind =] theorem volterraPrimitiveCLM_apply
    (p : WithLp 2 (Lp H 2 (volume.restrict (Ioo a b)) × H)) :
    volterraPrimitiveCLM p = volterraPrimitiveLIE p := by rfl

/-- Hilbert-space completeness of `IntervalEnergySpace H a b` under the energy norm. -/
instance instCompleteSpace : CompleteSpace (IntervalEnergySpace H a b) :=
  (energyJetLIE (H := H) (a := a) (b := b)).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-! ### 3. Norm Equivalence with `TauCeti.EvolutionSpace` and Continuous Projections -/

private lemma pointwise_norm_sq_le_energy (u : IntervalEnergySpace H a b) (t : Icc a b) :
    ‖rawToContinuousMap u t‖ ^ 2 ≤ (1 + ((t : ℝ) - a)) * ‖u‖ ^ 2 := by
  have hta : 0 ≤ (t : ℝ) - a := sub_nonneg.mpr t.property.1
  have hnorm_u : ‖u‖ ^ 2 = ‖rawWeakDeriv u‖ ^ 2 + ‖rawEvalLeft u‖ ^ 2 := by
    change ‖energyJetLIE u‖ ^ 2 = _; rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hint_le : ‖∫ s in a..(t : ℝ), rawWeakDeriv u s‖ ≤
      Real.sqrt ((t : ℝ) - a) * ‖rawWeakDeriv u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine (Real.sqrt_le_sqrt (norm_integral_lp_two_sq_le (rawWeakDeriv u) t.property)).trans_eq ?_
    rw [Real.sqrt_mul hta, Real.sqrt_sq (norm_nonneg _)]
  have htri : ‖rawToContinuousMap u t‖ ≤
      ‖rawEvalLeft u‖ + Real.sqrt ((t : ℝ) - a) * ‖rawWeakDeriv u‖ := by
    rw [rawToContinuousMap_eq_ftc]
    linarith [norm_add_le (rawEvalLeft u) (∫ s in a..(t : ℝ), rawWeakDeriv u s)]
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq_rt : Real.sqrt ((t : ℝ) - a) ^ 2 = (t : ℝ) - a := Real.sq_sqrt hta
  nlinarith [sq_nonneg (Real.sqrt ((t : ℝ) - a) * ‖rawEvalLeft u‖ - ‖rawWeakDeriv u‖)]

private lemma norm_value_sq_le_energy (u : IntervalEnergySpace H a b) :
    ‖TauCeti.EvolutionSpace.value u.toEvolutionSpace‖ ^ 2 ≤
      ((b - a) + (b - a) ^ 2 / 2) * ‖u‖ ^ 2 := by
  have hab : a < b := Fact.out
  let w : ℝ → H := fun r ↦ rawToContinuousMap u (projIcc a b hab.le r)
  have hae : (TauCeti.EvolutionSpace.value u.toEvolutionSpace : ℝ → H) =ᵐ[volume.restrict (Ioo a b)]
      w := TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hab u.toEvolutionSpace
  have h1 : ‖TauCeti.EvolutionSpace.value u.toEvolutionSpace‖ ^ 2 = ∫ t in Ioo a b, ‖w t‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hae.mono fun t ht ↦ by dsimp only; rw [ht])
  have hw_int : IntegrableOn (fun t ↦ ‖w t‖ ^ 2) (Ioo a b) :=
    (((rawToContinuousMap u).continuous.comp continuous_projIcc).continuousOn.norm.pow 2
      |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hrhs_cont : Continuous fun t : ℝ ↦ (1 + (t - a)) * ‖u‖ ^ 2 := by fun_prop
  have hrhs_int : IntegrableOn (fun t : ℝ ↦ (1 + (t - a)) * ‖u‖ ^ 2) (Ioo a b) :=
    (hrhs_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hmono : ∫ t in Ioo a b, ‖w t‖ ^ 2 ≤ ∫ t in Ioo a b, (1 + (t - a)) * ‖u‖ ^ 2 :=
    setIntegral_mono_on hw_int hrhs_int measurableSet_Ioo fun t ht ↦ by
      dsimp only [w]; rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self ht)]
      exact pointwise_norm_sq_le_energy u ⟨t, Ioo_subset_Icc_self ht⟩
  have hcalc : ∫ t in Ioo a b, (1 + (t - a)) * ‖u‖ ^ 2 =
      ((b - a) + (b - a) ^ 2 / 2) * ‖u‖ ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    let F : ℝ → ℝ := fun t ↦ ((t - a) + (t - a) ^ 2 / 2) * ‖u‖ ^ 2
    have hF : ∀ t ∈ Icc a b, HasDerivAt F ((1 + (t - a)) * ‖u‖ ^ 2) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
      have hd2 : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2 / 2) (t - a) t := by
        convert (hd1.pow 2).div_const 2 using 1; ring
      exact (hd1.add hd2).mul_const (‖u‖ ^ 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (by fun_prop)
      (fun t ht ↦ hF t (Ioo_subset_Icc_self ht)) (hrhs_cont.intervalIntegrable a b)]
    simp [F]
  exact h1.trans_le (hmono.trans_eq hcalc)

private lemma norm_evolution_sq_le_energy (u : IntervalEnergySpace H a b) :
    ‖u.toEvolutionSpace‖ ^ 2 ≤ (1 + (b - a) + (b - a) ^ 2 / 2) * ‖u‖ ^ 2 := by
  have hevol := TauCeti.EvolutionSpace.norm_sq_eq_norm_value_sq_add_norm_timeDeriv_sq
    u.toEvolutionSpace
  rw [← norm_rawWeakDeriv_eq] at hevol
  have hval := norm_value_sq_le_energy u
  have hnorm_u : ‖u‖ ^ 2 = ‖rawWeakDeriv u‖ ^ 2 + ‖rawEvalLeft u‖ ^ 2 := by
    change ‖energyJetLIE u‖ ^ 2 = _; rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  nlinarith [sq_nonneg ‖rawEvalLeft u‖]

private lemma norm_energy_sq_le_evolution (u : IntervalEnergySpace H a b) :
    ‖u‖ ^ 2 ≤ (2 / (b - a) + 1 + 2 * (b - a)) * ‖u.toEvolutionSpace‖ ^ 2 := by
  have hab : a < b := Fact.out
  have hL : 0 < b - a := sub_pos.mpr hab
  let w : ℝ → H := fun r ↦ rawToContinuousMap u (projIcc a b hab.le r)
  have hae : (TauCeti.EvolutionSpace.value u.toEvolutionSpace : ℝ → H) =ᵐ[volume.restrict (Ioo a b)]
      w := TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hab u.toEvolutionSpace
  have hpt : ∀ t ∈ Ioo a b,
      ‖rawEvalLeft u‖ ^ 2 ≤ 2 * ‖w t‖ ^ 2 + 2 * (b - a) * ‖rawWeakDeriv u‖ ^ 2 := fun t ht ↦ by
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hwt : w t = rawToContinuousMap u ⟨t, htIcc⟩ :=
      congrArg (rawToContinuousMap u) (projIcc_of_mem hab.le htIcc)
    have hsub : rawEvalLeft u = w t - ∫ s in a..t, rawWeakDeriv u s := by
      rw [hwt, rawToContinuousMap_eq_ftc u ⟨t, htIcc⟩, add_sub_cancel_right]
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) (hsub ▸ norm_sub_le _ _) 2
    have hint_sq := (norm_integral_lp_two_sq_le (rawWeakDeriv u) htIcc).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right htIcc.2 a) (sq_nonneg _))
    nlinarith [sq_nonneg (‖w t‖ - ‖∫ s in a..t, rawWeakDeriv u s‖)]
  have hw_int : IntegrableOn (fun t ↦ ‖w t‖ ^ 2) (Ioo a b) :=
    (((rawToContinuousMap u).continuous.comp continuous_projIcc).continuousOn.norm.pow 2
      |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hint_bound : (b - a) * ‖rawEvalLeft u‖ ^ 2 ≤
      2 * ‖TauCeti.EvolutionSpace.value u.toEvolutionSpace‖ ^ 2 +
        2 * (b - a) ^ 2 * ‖rawWeakDeriv u‖ ^ 2 := by
    have hlhs : (b - a) * ‖rawEvalLeft u‖ ^ 2 = ∫ _ in Ioo a b, ‖rawEvalLeft u‖ ^ 2 := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul]
    have hrhs_eq : ∫ t in Ioo a b, (2 * ‖w t‖ ^ 2 + 2 * (b - a) * ‖rawWeakDeriv u‖ ^ 2) =
        2 * ‖TauCeti.EvolutionSpace.value u.toEvolutionSpace‖ ^ 2 +
          2 * (b - a) ^ 2 * ‖rawWeakDeriv u‖ ^ 2 := by
      rw [MeasureTheory.integral_add (hw_int.const_mul 2)
          (integrableOn_const measure_Ioo_lt_top.ne),
        MeasureTheory.integral_const_mul, setIntegral_const,
        Real.volume_real_Ioo_of_le hab.le, smul_eq_mul,
        show ∫ t in Ioo a b, ‖w t‖ ^ 2 =
          ‖TauCeti.EvolutionSpace.value u.toEvolutionSpace‖ ^ 2 from by
          rw [← Lp.integral_norm_sq_eq_norm_sq]
          exact integral_congr_ae (hae.symm.mono fun t ht ↦ by dsimp only; rw [ht])]
      ring
    rw [hlhs, ← hrhs_eq]
    exact setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
      ((hw_int.const_mul 2).add (integrableOn_const measure_Ioo_lt_top.ne)) measurableSet_Ioo hpt
  have heval_le : ‖rawEvalLeft u‖ ^ 2 ≤
      (2 / (b - a)) * ‖TauCeti.EvolutionSpace.value u.toEvolutionSpace‖ ^ 2 +
        2 * (b - a) * ‖rawWeakDeriv u‖ ^ 2 := by
    have hmul : (b - a) * ((2 / (b - a)) *
        ‖TauCeti.EvolutionSpace.value u.toEvolutionSpace‖ ^ 2 +
        2 * (b - a) * ‖rawWeakDeriv u‖ ^ 2) =
        2 * ‖TauCeti.EvolutionSpace.value u.toEvolutionSpace‖ ^ 2 +
          2 * (b - a) ^ 2 * ‖rawWeakDeriv u‖ ^ 2 := by field_simp [hL.ne']
    exact le_of_mul_le_mul_left (hmul.symm ▸ hint_bound) hL
  have hnorm_u : ‖u‖ ^ 2 = ‖rawWeakDeriv u‖ ^ 2 + ‖rawEvalLeft u‖ ^ 2 := by
    change ‖energyJetLIE u‖ ^ 2 = _; rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hevol_sq := TauCeti.EvolutionSpace.norm_sq_eq_norm_value_sq_add_norm_timeDeriv_sq
    u.toEvolutionSpace
  rw [← norm_rawWeakDeriv_eq] at hevol_sq
  have hpos1 : 0 ≤ 2 / (b - a) := by positivity
  have hpos2 : 0 ≤ 1 + 2 * (b - a) := by positivity
  nlinarith [sq_nonneg ‖TauCeti.EvolutionSpace.value u.toEvolutionSpace‖,
    sq_nonneg ‖rawWeakDeriv u‖]

/-- Topological linear isomorphism between `IntervalEnergySpace H a b` and
`TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) a b`. -/
def toEvolutionSpaceCLE :
    IntervalEnergySpace H a b ≃L[ℝ] TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) a b :=
  (toEvolutionSpaceLinearEquiv (H := H) (a := a) (b := b)).toContinuousLinearEquivOfBounds
    (Real.sqrt (1 + (b - a) + (b - a) ^ 2 / 2)) (Real.sqrt (2 / (b - a) + 1 + 2 * (b - a)))
    (fun u ↦ by
      have hab : 0 < b - a := sub_pos.mpr (Fact.out : a < b)
      rw [← Real.sqrt_sq (norm_nonneg (toEvolutionSpaceLinearEquiv u))]
      refine (Real.sqrt_le_sqrt (norm_evolution_sq_le_energy u)).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg u)])
    (fun v ↦ by
      have hab : 0 < b - a := sub_pos.mpr (Fact.out : a < b)
      rw [← Real.sqrt_sq (norm_nonneg
        ((toEvolutionSpaceLinearEquiv (H := H) (a := a) (b := b)).symm v))]
      refine (Real.sqrt_le_sqrt (norm_energy_sq_le_evolution ⟨v⟩)).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg v)])

/-- Unfolding identity for `toEvolutionSpaceCLE`. -/
theorem toEvolutionSpaceCLE_def :
    (toEvolutionSpaceCLE (H := H) (a := a) (b := b)).toLinearEquiv =
      toEvolutionSpaceLinearEquiv (H := H) (a := a) (b := b) := by rfl
@[simp, grind =] theorem toEvolutionSpaceCLE_apply (u : IntervalEnergySpace H a b) :
    (toEvolutionSpaceCLE (H := H) (a := a) (b := b)) u = u.toEvolutionSpace := by rfl
@[simp, grind =] theorem toEvolutionSpaceCLE_symm_apply
    (v : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) a b) :
    (toEvolutionSpaceCLE (H := H) (a := a) (b := b)).symm v = ⟨v⟩ := by rfl

/-- Continuous linear map projecting `u : IntervalEnergySpace H a b` to its `H`-valued weak time
derivative in `L²(a, b; H)`. -/
def weakDerivL : IntervalEnergySpace H a b →L[ℝ] Lp H 2 (volume.restrict (Ioo a b)) :=
  (((InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap.compLpL
    2 (volume.restrict (Ioo a b))).comp
    (TauCeti.EvolutionSpace.timeDerivL (ι := ContinuousLinearMap.id ℝ H) (a := a) (b := b))).comp
    (toEvolutionSpaceCLE (H := H) (a := a) (b := b)).toContinuousLinearMap

/-- Unfolding identity for `weakDerivL`. -/
theorem weakDerivL_def :
    weakDerivL (H := H) (a := a) (b := b) =
      (((InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap.compLpL
        2 (volume.restrict (Ioo a b))).comp
        (TauCeti.EvolutionSpace.timeDerivL
          (ι := ContinuousLinearMap.id ℝ H) (a := a) (b := b))).comp
        (toEvolutionSpaceCLE (H := H) (a := a) (b := b)).toContinuousLinearMap := by rfl

private lemma weakDerivL_eq_rawWeakDeriv (u : IntervalEnergySpace H a b) :
    weakDerivL u = rawWeakDeriv u := by
  change (rieszFromDualCLM H).compLpL 2 (volume.restrict (Ioo a b))
    (TauCeti.EvolutionSpace.timeDerivL u.toEvolutionSpace) = _
  rw [TauCeti.EvolutionSpace.timeDerivL_apply]; rfl

/-- Continuous linear embedding into `C([a, b], H)` assigning the continuous representative. -/
def toContinuousMapL : IntervalEnergySpace H a b →L[ℝ] C(Icc a b, H) :=
  (TauCeti.EvolutionSpace.toContinuousMap
    (ι := ContinuousLinearMap.id ℝ H) (Fact.out : a < b)).comp
    (toEvolutionSpaceCLE (H := H) (a := a) (b := b)).toContinuousLinearMap

/-- Unfolding identity for `toContinuousMapL`. -/
theorem toContinuousMapL_def :
    toContinuousMapL (H := H) (a := a) (b := b) =
      (TauCeti.EvolutionSpace.toContinuousMap
        (ι := ContinuousLinearMap.id ℝ H) (Fact.out : a < b)).comp
        (toEvolutionSpaceCLE (H := H) (a := a) (b := b)).toContinuousLinearMap := by rfl
theorem toContinuousMapL_apply (u : IntervalEnergySpace H a b) :
    toContinuousMapL u =
      TauCeti.EvolutionSpace.toContinuousMap (Fact.out : a < b) u.toEvolutionSpace := by rfl

/-- Bounded point-evaluation trace `u ↦ u(t)` at `t : Icc a b`. -/
def evalAtL (t : Icc a b) : IntervalEnergySpace H a b →L[ℝ] H :=
  (ContinuousMap.evalCLM ℝ t).comp (toContinuousMapL (H := H) (a := a) (b := b))
/-- Unfolding identity for `evalAtL`. -/
theorem evalAtL_def (t : Icc a b) :
    evalAtL (H := H) t =
      (ContinuousMap.evalCLM ℝ t).comp (toContinuousMapL (H := H) (a := a) (b := b)) := by rfl
theorem evalAtL_eq_toContinuousMapL_apply (t : Icc a b) (u : IntervalEnergySpace H a b) :
    evalAtL t u = toContinuousMapL u t := by rfl

/-- Bounded left-endpoint trace `u ↦ u(a)` on `IntervalEnergySpace H a b`. -/
def evalLeftL : IntervalEnergySpace H a b →L[ℝ] H := evalAtL (H := H) (leftEndpoint a b)
/-- Unfolding identity for `evalLeftL`. -/
theorem evalLeftL_def :
    evalLeftL (H := H) (a := a) (b := b) = evalAtL (leftEndpoint a b) := by rfl
theorem evalLeftL_eq_toContinuousMapL_apply (u : IntervalEnergySpace H a b) :
    evalLeftL u = toContinuousMapL u (leftEndpoint a b) := by rfl
@[simp, grind =] theorem evalAtL_leftEndpoint (u : IntervalEnergySpace H a b) :
    evalAtL (leftEndpoint a b) u = evalLeftL u := by rfl

/-- Bounded right-endpoint trace `u ↦ u(b)` on `IntervalEnergySpace H a b`. -/
def evalRightL : IntervalEnergySpace H a b →L[ℝ] H := evalAtL (H := H) (rightEndpoint a b)
/-- Unfolding identity for `evalRightL`. -/
theorem evalRightL_def :
    evalRightL (H := H) (a := a) (b := b) = evalAtL (rightEndpoint a b) := by rfl
theorem evalRightL_eq_toContinuousMapL_apply (u : IntervalEnergySpace H a b) :
    evalRightL u = toContinuousMapL u (rightEndpoint a b) := by rfl
@[simp, grind =] theorem evalAtL_rightEndpoint (u : IntervalEnergySpace H a b) :
    evalAtL (rightEndpoint a b) u = evalRightL u := by rfl

/-- Continuous linear inclusion of `IntervalEnergySpace H a b` into `L²(a, b; H)`. -/
def toL2L : IntervalEnergySpace H a b →L[ℝ] Lp H 2 (volume.restrict (Ioo a b)) :=
  (TauCeti.EvolutionSpace.valueL (ι := ContinuousLinearMap.id ℝ H) (a := a) (b := b)).comp
    (toEvolutionSpaceCLE (H := H) (a := a) (b := b)).toContinuousLinearMap

/-- Unfolding identity for `toL2L`. -/
theorem toL2L_def :
    toL2L (H := H) (a := a) (b := b) =
      (TauCeti.EvolutionSpace.valueL (ι := ContinuousLinearMap.id ℝ H) (a := a) (b := b)).comp
        (toEvolutionSpaceCLE (H := H) (a := a) (b := b)).toContinuousLinearMap := by rfl
theorem toL2L_apply (u : IntervalEnergySpace H a b) :
    toL2L u = TauCeti.EvolutionSpace.value u.toEvolutionSpace :=
  TauCeti.EvolutionSpace.valueL_apply u.toEvolutionSpace

@[simp, grind =] theorem toL2L_ofHasWeakLineDerivOn (u d : Lp H 2 (volume.restrict (Ioo a b)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u d 1) :
    toL2L (ofHasWeakLineDerivOn u d h) = u := by
  rw [toL2L_apply, value_ofHasWeakLineDerivOn]
@[simp, grind =] theorem weakDerivL_ofHasWeakLineDerivOn (u d : Lp H 2 (volume.restrict (Ioo a b)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u d 1) :
    weakDerivL (ofHasWeakLineDerivOn u d h) = d := by
  rw [weakDerivL_eq_rawWeakDeriv, rawWeakDeriv_ofHasWeakLineDerivOn]
@[simp, grind =] theorem energyJetEquiv_apply (u : IntervalEnergySpace H a b) :
    energyJetEquiv u = WithLp.toLp 2 (weakDerivL u, evalLeftL u) := by
  apply WithLp.ofLp_injective; ext1; exacts [(weakDerivL_eq_rawWeakDeriv u).symm, rfl]
@[simp, grind =] theorem energyJetLIE_apply (u : IntervalEnergySpace H a b) :
    energyJetLIE u = WithLp.toLp 2 (weakDerivL u, evalLeftL u) := energyJetEquiv_apply u
@[simp, grind =] theorem weakDerivL_volterraPrimitiveLIE
    (p : WithLp 2 (Lp H 2 (volume.restrict (Ioo a b)) × H)) :
    weakDerivL (volterraPrimitiveLIE p) = p.fst := by
  rw [weakDerivL_eq_rawWeakDeriv]; exact rawWeakDeriv_rawVolterra p.fst p.snd
@[simp, grind =] theorem evalLeftL_volterraPrimitiveLIE
    (p : WithLp 2 (Lp H 2 (volume.restrict (Ioo a b)) × H)) :
    evalLeftL (volterraPrimitiveLIE p) = p.snd := rawEvalLeft_rawVolterra p.fst p.snd
@[simp, grind =] theorem toContinuousMapL_volterraPrimitiveLIE_apply
    (p : WithLp 2 (Lp H 2 (volume.restrict (Ioo a b)) × H)) (t : Icc a b) :
    toContinuousMapL (volterraPrimitiveLIE p) t = p.snd + ∫ s in a..(t : ℝ), p.fst s := by
  change rawToContinuousMap (rawVolterra p.fst p.snd) t = _
  rw [rawToContinuousMap_rawVolterra]; rfl
@[simp, grind =] theorem evalAtL_volterraPrimitiveLIE (t : Icc a b)
    (p : WithLp 2 (Lp H 2 (volume.restrict (Ioo a b)) × H)) :
    evalAtL t (volterraPrimitiveLIE p) = p.snd + ∫ s in a..(t : ℝ), p.fst s :=
  toContinuousMapL_volterraPrimitiveLIE_apply p t
@[simp, grind =] theorem evalRightL_volterraPrimitiveLIE
    (p : WithLp 2 (Lp H 2 (volume.restrict (Ioo a b)) × H)) :
    evalRightL (volterraPrimitiveLIE p) = p.snd + ∫ s in a..b, p.fst s :=
  toContinuousMapL_volterraPrimitiveLIE_apply p (rightEndpoint a b)
@[simp, grind =] theorem volterraPrimitiveLIE_energyJet (u : IntervalEnergySpace H a b) :
    volterraPrimitiveLIE (WithLp.toLp 2 (weakDerivL u, evalLeftL u)) = u := by
  rw [← energyJetLIE_apply]; exact (energyJetLIE (H := H) (a := a) (b := b)).symm_apply_apply u

/-! ### 4. Inner Product, Norm, Fundamental Theorem of Calculus, and Integration by Parts -/

/-- Energy inner product decomposition on `IntervalEnergySpace H a b`. -/
theorem inner_eq_add (u v : IntervalEnergySpace H a b) :
    ⟪u, v⟫_ℝ = ⟪weakDerivL u, weakDerivL v⟫_ℝ + ⟪evalLeftL u, evalLeftL v⟫_ℝ := by
  change ⟪energyJetLIE u, energyJetLIE v⟫_ℝ = _
  rw [energyJetLIE_apply, energyJetLIE_apply, WithLp.prod_inner_apply]
/-- Integral representation of the initial-value energy inner product on `IntervalEnergySpace`. -/
theorem inner_eq_integral_add (u v : IntervalEnergySpace H a b) :
    ⟪u, v⟫_ℝ = (∫ t in Ioo a b, ⟪weakDerivL u t, weakDerivL v t⟫_ℝ) +
      ⟪evalLeftL u, evalLeftL v⟫_ℝ := by rw [inner_eq_add, L2.inner_def]
/-- Squared energy norm identity `‖u‖ ^ 2 = ‖weakDerivL u‖ ^ 2 + ‖evalLeftL u‖ ^ 2`. -/
theorem norm_sq_eq (u : IntervalEnergySpace H a b) :
    ‖u‖ ^ 2 = ‖weakDerivL u‖ ^ 2 + ‖evalLeftL u‖ ^ 2 := by
  rw [← (energyJetLIE (H := H) (a := a) (b := b)).norm_map u, energyJetLIE_apply,
    WithLp.prod_norm_sq_eq_of_L2]; rfl
/-- Integral representation of the squared energy norm on `IntervalEnergySpace H a b`. -/
theorem norm_sq_eq_integral_add (u : IntervalEnergySpace H a b) :
    ‖u‖ ^ 2 = (∫ t in Ioo a b, ‖weakDerivL u t‖ ^ 2) + ‖evalLeftL u‖ ^ 2 := by
  rw [norm_sq_eq, ← Lp.integral_norm_sq_eq_norm_sq]
/-- The `L²` norm of `weakDerivL u` is bounded by the energy norm `‖u‖`. -/
theorem norm_weakDerivL_le (u : IntervalEnergySpace H a b) : ‖weakDerivL u‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_eq u, norm_nonneg u, norm_nonneg (weakDerivL u), sq_nonneg ‖evalLeftL u‖]
/-- The norm of the left-endpoint trace `evalLeftL u` is bounded by the energy norm `‖u‖`. -/
theorem norm_evalLeftL_le (u : IntervalEnergySpace H a b) : ‖evalLeftL u‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_eq u, norm_nonneg u, norm_nonneg (evalLeftL u), sq_nonneg ‖weakDerivL u‖]

/-- Riesz representation identity for `volterraPrimitiveLIE` in the energy inner product. -/
theorem inner_volterraPrimitive_left (f : Lp H 2 (volume.restrict (Ioo a b))) (g : H)
    (v : IntervalEnergySpace H a b) :
    ⟪volterraPrimitiveLIE (WithLp.toLp 2 (f, g)), v⟫_ℝ =
      (∫ t in Ioo a b, ⟪f t, weakDerivL v t⟫_ℝ) + ⟪g, evalLeftL v⟫_ℝ := by
  rw [inner_eq_integral_add, weakDerivL_volterraPrimitiveLIE, evalLeftL_volterraPrimitiveLIE]; rfl

/-- Symmetric Riesz representation identity with `volterraPrimitiveLIE` in the right slot. -/
theorem inner_volterraPrimitive_right (u : IntervalEnergySpace H a b)
    (f : Lp H 2 (volume.restrict (Ioo a b))) (g : H) :
    ⟪u, volterraPrimitiveLIE (WithLp.toLp 2 (f, g))⟫_ℝ =
      (∫ t in Ioo a b, ⟪weakDerivL u t, f t⟫_ℝ) + ⟪evalLeftL u, g⟫_ℝ := by
  rw [inner_eq_integral_add, weakDerivL_volterraPrimitiveLIE, evalLeftL_volterraPrimitiveLIE]; rfl

/-- `weakDerivL u` is the `H`-valued weak time derivative of `toL2L u` on `Ioo a b`. -/
theorem hasWeakLineDerivOn_toL2L (u : IntervalEnergySpace H a b) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (toL2L u) (weakDerivL u) 1 := by
  rw [toL2L_apply, weakDerivL_eq_rawWeakDeriv]; exact hasWeakLineDerivOn_raw u

/-- `weakDerivL u` is Bochner integrable on `Ioo a b`. -/
theorem integrableOn_weakDerivL (u : IntervalEnergySpace H a b) :
    IntegrableOn (weakDerivL u) (Ioo a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict_Ioo a b
  exact (Lp.memLp (weakDerivL u)).integrable one_le_two

/-- `weakDerivL u` is interval integrable between any two points of `Icc a b`. -/
theorem intervalIntegrable_weakDerivL (u : IntervalEnergySpace H a b) (s t : Icc a b) :
    IntervalIntegrable (weakDerivL u) volume (s : ℝ) (t : ℝ) := by
  have hab : a ≤ b := (Fact.out : a < b).le
  exact (intervalIntegrable_lp_two hab (weakDerivL u)).mono_set
    (by simpa only [uIcc_of_le hab] using ordConnected_Icc.uIcc_subset s.property t.property)

/-- The `L²` field `toL2L u` agrees almost everywhere on `Ioo a b` with `toContinuousMapL u`. -/
theorem toL2L_ae_eq_toContinuousMapL (u : IntervalEnergySpace H a b) :
    (toL2L u : ℝ → H) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ toContinuousMapL u (projIcc a b (Fact.out : a < b).le t) := by
  rw [toL2L_apply, toContinuousMapL_apply]
  exact TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap (Fact.out : a < b) u.toEvolutionSpace

/-- Fundamental theorem of calculus for point-evaluation traces on `IntervalEnergySpace H a b`. -/
theorem evalAtL_sub_evalAtL (u : IntervalEnergySpace H a b) (s t : Icc a b) :
    evalAtL t u - evalAtL s u = ∫ r in (s : ℝ)..(t : ℝ), weakDerivL u r := by
  have hab : a < b := Fact.out
  let w : ℝ → H := fun r ↦ toContinuousMapL u (projIcc a b hab.le r)
  have hw : ContinuousOn w (Icc a b) :=
    ((toContinuousMapL u).continuous.comp continuous_projIcc).continuousOn
  have hftc := (hasWeakLineDerivOn_toL2L u).integral_eq_sub (integrableOn_weakDerivL u) hw
    (toL2L_ae_eq_toContinuousMapL u) s.property t.property
  have hws : w s = evalAtL s u := congrArg (toContinuousMapL u) (projIcc_of_mem hab.le s.property)
  have hwt : w t = evalAtL t u := congrArg (toContinuousMapL u) (projIcc_of_mem hab.le t.property)
  rw [← hws, ← hwt, hftc]

/-- Fundamental theorem of calculus from the left endpoint `a`. -/
theorem evalAtL_eq_evalLeftL_add_integral (u : IntervalEnergySpace H a b) (t : Icc a b) :
    evalAtL t u = evalLeftL u + ∫ r in a..(t : ℝ), weakDerivL u r := by
  have h := evalAtL_sub_evalAtL u (leftEndpoint a b) t
  rw [evalAtL_leftEndpoint, coe_leftEndpoint, sub_eq_iff_eq_add'] at h; exact h

/-- Endpoint difference identity `evalRightL u - evalLeftL u = ∫ r in a..b, weakDerivL u r`. -/
theorem evalRightL_sub_evalLeftL (u : IntervalEnergySpace H a b) :
    evalRightL u - evalLeftL u = ∫ r in a..b, weakDerivL u r :=
  evalAtL_sub_evalAtL u (leftEndpoint a b) (rightEndpoint a b)

/-- Injectivity of the continuous-representative embedding `toContinuousMapL`. -/
theorem toContinuousMapL_injective :
    Function.Injective (toContinuousMapL (H := H) (a := a) (b := b)) := fun _ _ h ↦
  IntervalEnergySpace.ext
    (TauCeti.EvolutionSpace.toContinuousMap_injective (Fact.out : a < b) Function.injective_id h)

/-- Injectivity of the canonical `L²` inclusion `toL2L`. -/
theorem toL2L_injective :
    Function.Injective (toL2L (H := H) (a := a) (b := b)) := by
  intro u v h; rw [toL2L_apply, toL2L_apply] at h
  exact IntervalEnergySpace.ext (TauCeti.EvolutionSpace.ext h)

/-- Integration by parts between arbitrary times `s, t ∈ Icc a b` in `IntervalEnergySpace H a b`. -/
theorem integral_inner_weakDerivL_eq_sub_of_mem (u v : IntervalEnergySpace H a b)
    (s t : Icc a b) :
    (∫ r in (s : ℝ)..(t : ℝ), ⟪weakDerivL u r, toL2L v r⟫_ℝ) =
      ⟪evalAtL t u, evalAtL t v⟫_ℝ - ⟪evalAtL s u, evalAtL s v⟫_ℝ -
        ∫ r in (s : ℝ)..(t : ℝ), ⟪toL2L u r, weakDerivL v r⟫_ℝ := by
  have hab : a < b := Fact.out
  have hibp := TauCeti.EvolutionSpace.integral_timeDeriv_value_eq_sub hab
    u.toEvolutionSpace v.toEvolutionSpace s t
  have h_ae (w : IntervalEnergySpace H a b) : ∀ᵐ r ∂volume, r ∈ Ioo a b → weakDerivL w r =
      rieszFromDualCLM H (TauCeti.EvolutionSpace.timeDeriv w.toEvolutionSpace r) := by
    refine (ae_restrict_iff' measurableSet_Ioo).1 ?_
    rw [weakDerivL_eq_rawWeakDeriv]; exact (rieszFromDualCLM H).coeFn_compLpL _
  have hmem_Ioo : ∀ r : ℝ, r ≠ b → r ∈ uIoc (s : ℝ) (t : ℝ) → r ∈ Ioo a b := fun r hrb hr ↦
    ⟨lt_of_le_of_lt (le_min s.property.1 t.property.1) hr.1,
      lt_of_le_of_ne (ordConnected_Icc.uIcc_subset s.property t.property
          (uIoc_subset_uIcc hr)).2 hrb⟩
  have hL : (∫ r in (s : ℝ)..(t : ℝ), ⟪weakDerivL u r, toL2L v r⟫_ℝ) =
      ∫ r in (s : ℝ)..(t : ℝ), TauCeti.EvolutionSpace.timeDeriv u.toEvolutionSpace r
        (TauCeti.EvolutionSpace.value v.toEvolutionSpace r) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h_ae u, volume.ae_ne b] with r hur hrb hr
    rw [hur (hmem_Ioo r hrb hr), toL2L_apply]; exact InnerProductSpace.toDual_symm_apply
  have hR : (∫ r in (s : ℝ)..(t : ℝ), ⟪toL2L u r, weakDerivL v r⟫_ℝ) =
      ∫ r in (s : ℝ)..(t : ℝ), TauCeti.EvolutionSpace.timeDeriv v.toEvolutionSpace r
        (TauCeti.EvolutionSpace.value u.toEvolutionSpace r) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h_ae v, volume.ae_ne b] with r hvr hrb hr
    rw [real_inner_comm, hvr (hmem_Ioo r hrb hr), toL2L_apply]
    exact InnerProductSpace.toDual_symm_apply
  rw [hL, hR, hibp]; rfl

/-- Integration by parts over `a..b` in `IntervalEnergySpace H a b`. -/
theorem integral_inner_weakDerivL_eq_sub (u v : IntervalEnergySpace H a b) :
    (∫ r in a..b, ⟪weakDerivL u r, toL2L v r⟫_ℝ) =
      ⟪evalRightL u, evalRightL v⟫_ℝ - ⟪evalLeftL u, evalLeftL v⟫_ℝ -
        ∫ r in a..b, ⟪toL2L u r, weakDerivL v r⟫_ℝ :=
  integral_inner_weakDerivL_eq_sub_of_mem u v (leftEndpoint a b) (rightEndpoint a b)

/-! ### 5. `H¹`-Norm Equivalence, Sharp Embedding Constants, and Compactness -/

/-- Equivalence between the initial-value energy norm `‖u‖` and the standard `H¹(a, b; H)` graph
norm `√(‖toL2L u‖ ^ 2 + ‖weakDerivL u‖ ^ 2)` on `IntervalEnergySpace H a b`. -/
theorem exists_pos_h1Norm_equiv :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : IntervalEnergySpace H a b,
      c₁ * ‖u‖ ≤ Real.sqrt (‖toL2L u‖ ^ 2 + ‖weakDerivL u‖ ^ 2) ∧
        Real.sqrt (‖toL2L u‖ ^ 2 + ‖weakDerivL u‖ ^ 2) ≤ c₂ * ‖u‖ := by
  have hL : 0 < b - a := sub_pos.mpr (Fact.out : a < b)
  let M₁ : ℝ := 2 / (b - a) + 1 + 2 * (b - a)
  let M₂ : ℝ := 1 + (b - a) + (b - a) ^ 2 / 2
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  refine ⟨(Real.sqrt M₁)⁻¹, by positivity, Real.sqrt M₂, by positivity, fun u ↦ ?_⟩
  have hevol_sq : ‖u.toEvolutionSpace‖ ^ 2 = ‖toL2L u‖ ^ 2 + ‖weakDerivL u‖ ^ 2 := by
    rw [toL2L_apply, weakDerivL_eq_rawWeakDeriv, norm_rawWeakDeriv_eq]
    exact TauCeti.EvolutionSpace.norm_sq_eq_norm_value_sq_add_norm_timeDeriv_sq u.toEvolutionSpace
  rw [← hevol_sq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨?_, ?_⟩
  · have h1 := Real.sqrt_le_sqrt (norm_energy_sq_le_evolution u)
    rw [Real.sqrt_sq (norm_nonneg u), Real.sqrt_mul hM₁.le,
      Real.sqrt_sq (norm_nonneg u.toEvolutionSpace)] at h1
    exact (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hM₁)).mpr h1
  · have h2 := Real.sqrt_le_sqrt (norm_evolution_sq_le_energy u)
    rw [Real.sqrt_sq (norm_nonneg u.toEvolutionSpace), Real.sqrt_mul hM₂.le,
      Real.sqrt_sq (norm_nonneg u)] at h2
    exact h2

/-- Pointwise evaluation bound `‖evalAtL t u‖ ≤ √(1 + (t - a)) * ‖u‖`. -/
theorem norm_evalAtL_apply_le (t : Icc a b) (u : IntervalEnergySpace H a b) :
    ‖evalAtL t u‖ ≤ Real.sqrt (1 + ((t : ℝ) - a)) * ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (evalAtL t u))]
  refine (Real.sqrt_le_sqrt (pointwise_norm_sq_le_energy u t)).trans_eq ?_
  rw [Real.sqrt_mul (by linarith [t.property.1]), Real.sqrt_sq (norm_nonneg u)]

/-- Operator-norm upper bound `‖toContinuousMapL‖ ≤ √(1 + (b - a))`. -/
theorem norm_toContinuousMapL_le :
    ‖toContinuousMapL (H := H) (a := a) (b := b)‖ ≤ Real.sqrt (1 + (b - a)) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦
      (norm_evalAtL_apply_le t u).trans (by gcongr; exact t.property.2)

/-- Exact operator norm `‖toContinuousMapL‖ = √(1 + (b - a))` when `H` is nontrivial, attained at
`t ↦ (1 + (t - a)) • e` for any unit vector `e : H`. -/
theorem norm_toContinuousMapL_eq [Nontrivial H] :
    ‖toContinuousMapL (H := H) (a := a) (b := b)‖ = Real.sqrt (1 + (b - a)) := by
  have hab : a < b := Fact.out
  have hpos : 0 < 1 + (b - a) := by linarith
  refine le_antisymm norm_toContinuousMapL_le ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let e : H := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := norm_smul_inv_norm hx
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict_Ioo a b
  let fConst : Lp H 2 (volume.restrict (Ioo a b)) := Lp.const 2 (volume.restrict (Ioo a b)) e
  let u : IntervalEnergySpace H a b := volterraPrimitiveLIE (WithLp.toLp 2 (fConst, e))
  have hf_sq : ‖fConst‖ ^ 2 = b - a := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun t ↦ ‖fConst t‖ ^ 2) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo a b)) e] with t ht
      rw [ht, Function.const_apply, he, one_pow]
    rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Ioo_of_le hab.le,
      smul_eq_mul, mul_one]
  have hu_norm : ‖u‖ = Real.sqrt (1 + (b - a)) := by
    have hsq : ‖u‖ ^ 2 = 1 + (b - a) := by
      rw [norm_sq_eq, weakDerivL_volterraPrimitiveLIE, evalLeftL_volterraPrimitiveLIE]
      change ‖fConst‖ ^ 2 + ‖e‖ ^ 2 = _; rw [hf_sq, he]; ring
    rw [← Real.sqrt_sq (norm_nonneg u), hsq]
  have hu_pos : 0 < ‖u‖ := hu_norm ▸ Real.sqrt_pos.mpr hpos
  have hint_e : ∫ s in a..b, fConst s = (b - a) • e := by
    have hae : (fConst : ℝ → H) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ e :=
      Lp.coeFn_const 2 (volume.restrict (Ioo a b)) e
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hae, setIntegral_const, Real.volume_real_Ioo_of_le hab.le]
  have hub : toContinuousMapL u (rightEndpoint a b) = (1 + (b - a)) • e := by
    rw [toContinuousMapL_volterraPrimitiveLIE_apply]
    change e + ∫ s in a..b, fConst s = _; rw [hint_e, add_smul, one_smul]
  have hval_le : 1 + (b - a) ≤ ‖toContinuousMapL (H := H) (a := a) (b := b)‖ * ‖u‖ := by
    calc 1 + (b - a) = ‖(1 + (b - a)) • e‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, he, mul_one]
      _ = ‖toContinuousMapL u (rightEndpoint a b)‖ := by rw [hub]
      _ ≤ ‖toContinuousMapL u‖ := ContinuousMap.norm_coe_le_norm _ _
      _ ≤ ‖toContinuousMapL (H := H) (a := a) (b := b)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
  have hprod : Real.sqrt (1 + (b - a)) * ‖u‖ = 1 + (b - a) := by
    rw [hu_norm, ← sq, Real.sq_sqrt hpos.le]
  exact le_of_mul_le_mul_right (hprod.trans_le hval_le) hu_pos

/-- Operator-norm upper bound `‖toL2L‖ ≤ √((b - a) + (b - a) ^ 2 / 2)` for the `L²` embedding. -/
theorem norm_toL2L_le :
    ‖toL2L (H := H) (a := a) (b := b)‖ ≤ Real.sqrt ((b - a) + (b - a) ^ 2 / 2) := by
  have hab : 0 < b - a := sub_pos.mpr (Fact.out : a < b)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg (toL2L u)), toL2L_apply]
  refine (Real.sqrt_le_sqrt (norm_value_sq_le_energy u)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg u)]

/-- Operator-norm lower bound `√(b - a) ≤ ‖toL2L‖` when `H` is nontrivial. -/
theorem sqrt_sub_le_norm_toL2L [Nontrivial H] :
    Real.sqrt (b - a) ≤ ‖toL2L (H := H) (a := a) (b := b)‖ := by
  have hab : a < b := Fact.out
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let e : H := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := norm_smul_inv_norm hx
  let u : IntervalEnergySpace H a b := volterraPrimitiveLIE (WithLp.toLp 2 (0, e))
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [norm_sq_eq, weakDerivL_volterraPrimitiveLIE, evalLeftL_volterraPrimitiveLIE]
      change ‖(0 : Lp H 2 (volume.restrict (Ioo a b)))‖ ^ 2 + ‖e‖ ^ 2 = 1; rw [norm_zero, he]; ring
    nlinarith [norm_nonneg u]
  have hcont_u : ∀ t : Icc a b, toContinuousMapL u t = e := fun t ↦ by
    rw [toContinuousMapL_volterraPrimitiveLIE_apply]
    change e + ∫ s in a..(t : ℝ), (0 : Lp H 2 (volume.restrict (Ioo a b))) s = e
    have hz : ∫ s in a..(t : ℝ), (0 : Lp H 2 (volume.restrict (Ioo a b))) s = 0 := by
      have hae : ((0 : Lp H 2 (volume.restrict (Ioo a b))) : ℝ → H) =ᵐ[volume.restrict (Ioo a t)]
          fun _ ↦ (0 : H) :=
              ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.property.2)
          (Lp.coeFn_zero H 2 (volume.restrict (Ioo a b)))
      rw [intervalIntegral.integral_of_le t.property.1, integral_Ioc_eq_integral_Ioo,
        integral_congr_ae hae, integral_zero]
    rw [hz, add_zero]
  have hl2_sq : ‖toL2L u‖ ^ 2 = b - a := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun t ↦ ‖toL2L u t‖ ^ 2) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [toL2L_ae_eq_toContinuousMapL u] with t ht
      rw [ht, hcont_u, he, one_pow]
    rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Ioo_of_le hab.le,
      smul_eq_mul, mul_one]
  calc Real.sqrt (b - a) = ‖toL2L u‖ := by rw [← hl2_sq, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ ‖toL2L (H := H) (a := a) (b := b)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖toL2L (H := H) (a := a) (b := b)‖ := by rw [hu_norm, mul_one]

/-- Positivity of `‖toL2L‖` when `H` is nontrivial and `a < b`. -/
theorem norm_toL2L_pos [Nontrivial H] :
    0 < ‖toL2L (H := H) (a := a) (b := b)‖ :=
  (Real.sqrt_pos.mpr (sub_pos.mpr (Fact.out : a < b))).trans_le sqrt_sub_le_norm_toL2L

/-- **Rellich--Kondrachov compactness on intervals.** When `H` is finite-dimensional, the canonical
embedding `toL2L : IntervalEnergySpace H a b →L[ℝ] L²(a, b; H)` is a compact linear operator. -/
theorem isCompactOperator_toL2L [FiniteDimensional ℝ H] :
    IsCompactOperator (toL2L (H := H) (a := a) (b := b)) := by
  have hid : IsCompactOperator (ContinuousLinearMap.id ℝ H) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := H)).mpr ‹_›
  have hpivot : toL2L (H := H) (a := a) (b := b) =
      (TauCeti.EvolutionSpace.pivotLpL (ContinuousLinearMap.id ℝ H) a b).comp
        (toEvolutionSpaceCLE (H := H) (a := a) (b := b)).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      toEvolutionSpaceCLE_apply, toL2L_apply]
    exact (TauCeti.EvolutionSpace.coeFn_pivotLpL
      (ContinuousLinearMap.id ℝ H) a b u.toEvolutionSpace).symm
  rw [hpivot]
  exact (TauCeti.EvolutionSpace.isCompactOperator_pivotLpL hid a b).comp_clm
    (toEvolutionSpaceCLE (H := H) (a := a) (b := b)).toContinuousLinearMap

/-! ### 6. Constructors from Absolutely Continuous and `C¹` Curves and Nonlinear Composition -/

/-- The canonical continuous representative of any `u : IntervalEnergySpace H a b` (clamped outside
`[a, b]` via `Set.projIcc`) is absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_toContinuousMapL (u : IntervalEnergySpace H a b) :
    AbsolutelyContinuousOnInterval
      (fun t ↦ toContinuousMapL u (projIcc a b (Fact.out : a < b).le t)) a b :=
  (hasWeakLineDerivOn_toL2L u).absolutelyContinuousOnInterval (integrableOn_weakDerivL u)
    ((toContinuousMapL u).continuous.comp continuous_projIcc).continuousOn
    (toL2L_ae_eq_toContinuousMapL u) (Fact.out : a < b).le

omit [Fact (a < b)] in
/-- Construct an element of `IntervalEnergySpace H a b` from an absolutely continuous curve
`f : ℝ → H` in finite dimension with `deriv f ∈ L²(a, b; H)`. -/
def ofAbsolutelyContinuous [FiniteDimensional ℝ H] {f : ℝ → H}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : MemLp (deriv f) 2 (volume.restrict (Ioo a b))) :
    IntervalEnergySpace H a b :=
  let hf_mem := memLp_two_Ioo_of_continuousOn_Icc (hf.continuousOn.mono Icc_subset_uIcc)
  ofHasWeakLineDerivOn (hf_mem.toLp f) (hderiv.toLp (deriv f))
    (((AbsolutelyContinuousOnInterval.hasWeakLineDerivOn hf).congr_ae
      hf_mem.coeFn_toLp.symm).congr_ae_deriv hderiv.coeFn_toLp.symm)

omit [Fact (a < b)] in
/-- Unfolding identity for `ofAbsolutelyContinuous`. -/
theorem ofAbsolutelyContinuous_def [FiniteDimensional ℝ H] {f : ℝ → H}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : MemLp (deriv f) 2 (volume.restrict (Ioo a b))) :
    ofAbsolutelyContinuous hf hderiv =
      let hf_mem := memLp_two_Ioo_of_continuousOn_Icc (hf.continuousOn.mono Icc_subset_uIcc)
      ofHasWeakLineDerivOn (hf_mem.toLp f) (hderiv.toLp (deriv f))
        (((AbsolutelyContinuousOnInterval.hasWeakLineDerivOn hf).congr_ae
          hf_mem.coeFn_toLp.symm).congr_ae_deriv hderiv.coeFn_toLp.symm) := by rfl

@[simp, grind =] theorem weakDerivL_ofAbsolutelyContinuous [FiniteDimensional ℝ H] {f : ℝ → H}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : MemLp (deriv f) 2 (volume.restrict (Ioo a b))) :
    weakDerivL (ofAbsolutelyContinuous hf hderiv) = hderiv.toLp (deriv f) := by
  rw [ofAbsolutelyContinuous_def, weakDerivL_ofHasWeakLineDerivOn]

/-- `weakDerivL (ofAbsolutelyContinuous hf hderiv)` agrees a.e. on `Ioo a b` with `deriv f`. -/
theorem weakDerivL_ofAbsolutelyContinuous_ae_eq [FiniteDimensional ℝ H] {f : ℝ → H}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : MemLp (deriv f) 2 (volume.restrict (Ioo a b))) :
    (weakDerivL (ofAbsolutelyContinuous hf hderiv) : ℝ → H) =ᵐ[volume.restrict (Ioo a b)]
      deriv f := by
  rw [weakDerivL_ofAbsolutelyContinuous]; exact hderiv.coeFn_toLp

@[simp, grind =] theorem toContinuousMapL_ofAbsolutelyContinuous [FiniteDimensional ℝ H]
    {f : ℝ → H} (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : MemLp (deriv f) 2 (volume.restrict (Ioo a b))) :
    toContinuousMapL (ofAbsolutelyContinuous hf hderiv) =
      ⟨(Icc a b).domRestrict f,
        continuousOn_iff_continuous_domRestrict.mp (hf.continuousOn.mono Icc_subset_uIcc)⟩ := by
  rw [toContinuousMapL_apply, TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
  let hf_mem := memLp_two_Ioo_of_continuousOn_Icc (hf.continuousOn.mono Icc_subset_uIcc)
  have hval : TauCeti.EvolutionSpace.value (ofAbsolutelyContinuous hf hderiv).toEvolutionSpace =
      hf_mem.toLp f := by
    rw [← toL2L_apply, ofAbsolutelyContinuous_def, toL2L_ofHasWeakLineDerivOn]
  filter_upwards [hf_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [ContinuousLinearMap.id_apply, hval, ht,
    projIcc_of_mem (Fact.out : a < b).le (Ioo_subset_Icc_self hmem)]; rfl
@[simp, grind =] theorem evalAtL_ofAbsolutelyContinuous [FiniteDimensional ℝ H] {f : ℝ → H}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : MemLp (deriv f) 2 (volume.restrict (Ioo a b))) (t : Icc a b) :
    evalAtL t (ofAbsolutelyContinuous hf hderiv) = f t := by
  rw [evalAtL_eq_toContinuousMapL_apply, toContinuousMapL_ofAbsolutelyContinuous]; rfl
@[simp, grind =] theorem evalLeftL_ofAbsolutelyContinuous [FiniteDimensional ℝ H] {f : ℝ → H}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : MemLp (deriv f) 2 (volume.restrict (Ioo a b))) :
    evalLeftL (ofAbsolutelyContinuous hf hderiv) = f a :=
  evalAtL_ofAbsolutelyContinuous hf hderiv (leftEndpoint a b)
@[simp, grind =] theorem evalRightL_ofAbsolutelyContinuous [FiniteDimensional ℝ H] {f : ℝ → H}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : MemLp (deriv f) 2 (volume.restrict (Ioo a b))) :
    evalRightL (ofAbsolutelyContinuous hf hderiv) = f b :=
  evalAtL_ofAbsolutelyContinuous hf hderiv (rightEndpoint a b)
/-- Construct an element of `IntervalEnergySpace H a b` from a `C¹` curve `f : ℝ → H` on `Icc a b`
(valid for any real Hilbert space `H`, without finite-dimensionality). -/
def ofContDiffOn {f : ℝ → H} (hf : ContDiffOn ℝ 1 f (Icc a b)) : IntervalEnergySpace H a b :=
  let hd_cont := hf.continuousOn_derivWithin (uniqueDiffOn_Icc (Fact.out : a < b)) le_rfl
  volterraPrimitiveLIE (WithLp.toLp 2
    ((memLp_two_Ioo_of_continuousOn_Icc hd_cont).toLp (derivWithin f (Icc a b)), f a))
/-- Unfolding identity for `ofContDiffOn`. -/
theorem ofContDiffOn_def {f : ℝ → H} (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ofContDiffOn hf = volterraPrimitiveLIE (WithLp.toLp 2
      ((memLp_two_Ioo_of_continuousOn_Icc
        (hf.continuousOn_derivWithin (uniqueDiffOn_Icc (Fact.out : a < b)) le_rfl)).toLp
        (derivWithin f (Icc a b)), f a)) := by rfl
@[simp, grind =] theorem toContinuousMapL_ofContDiffOn {f : ℝ → H}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    toContinuousMapL (ofContDiffOn hf) =
      ⟨(Icc a b).domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf.continuousOn⟩ := by
  let hd_cont := hf.continuousOn_derivWithin (uniqueDiffOn_Icc (Fact.out : a < b)) le_rfl
  let hd_mem := memLp_two_Ioo_of_continuousOn_Icc hd_cont
  ext t; rw [ofContDiffOn_def, toContinuousMapL_volterraPrimitiveLIE_apply]
  change f a + ∫ s in a..(t : ℝ), (hd_mem.toLp (derivWithin f (Icc a b))) s = f t
  rw [integral_toLp_eq_of_mem_Icc hd_mem t.property]
  rcases eq_or_lt_of_le t.property.1 with hta | hat
  · rw [← hta, intervalIntegral.integral_same, add_zero]
  · have hsub : Icc a (t : ℝ) ⊆ Icc a b := Icc_subset_Icc_right t.property.2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le (hf.continuousOn.mono hsub)
      (fun s hs ↦ by
        have hnhds : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le t.property.2)
        rw [derivWithin_of_mem_nhds hnhds]
        exact ((hf.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hat.le).2
        ((hd_cont.mono hsub).integrableOn_compact isCompact_Icc)), add_sub_cancel]

@[simp, grind =] theorem evalAtL_ofContDiffOn {f : ℝ → H}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (t : Icc a b) :
    evalAtL t (ofContDiffOn hf) = f t := by
  rw [evalAtL_eq_toContinuousMapL_apply, toContinuousMapL_ofContDiffOn]; rfl
@[simp, grind =] theorem evalLeftL_ofContDiffOn {f : ℝ → H} (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    evalLeftL (ofContDiffOn hf) = f a := evalAtL_ofContDiffOn hf (leftEndpoint a b)
@[simp, grind =] theorem evalRightL_ofContDiffOn {f : ℝ → H} (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    evalRightL (ofContDiffOn hf) = f b := evalAtL_ofContDiffOn hf (rightEndpoint a b)

/-- `weakDerivL (ofContDiffOn hf)` agrees almost everywhere on `Ioo a b` with `deriv f`. -/
theorem weakDerivL_ofContDiffOn_ae_eq {f : ℝ → H} (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    (weakDerivL (ofContDiffOn hf) : ℝ → H) =ᵐ[volume.restrict (Ioo a b)] deriv f := by
  let hd_mem := memLp_two_Ioo_of_continuousOn_Icc
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc (Fact.out : a < b)) le_rfl)
  rw [ofContDiffOn_def, weakDerivL_volterraPrimitiveLIE]
  filter_upwards [hd_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with s hs hmem
  change (hd_mem.toLp (derivWithin f (Icc a b))) s = deriv f s
  rw [hs, derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hmem.2)]

private lemma hasWeakLineDerivOn_fderiv_comp {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] (u : IntervalEnergySpace H a b)
    {Φ : H → K} (hΦ : ContDiff ℝ 1 Φ) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun s ↦ Φ (toContinuousMapL u (projIcc a b (Fact.out : a < b).le s)))
      (fun s ↦ fderiv ℝ Φ (toContinuousMapL u (projIcc a b (Fact.out : a < b).le s))
        (weakDerivL u s)) 1 := by
  let w : ℝ → H := fun s ↦ toContinuousMapL u (projIcc a b (Fact.out : a < b).le s)
  have hw_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ w
      (fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ (weakDerivL u s)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]; intro v
    have hv := ((hasWeakLineDerivOn_toL2L u).congr_ae
      (toL2L_ae_eq_toContinuousMapL u)).smul_direction v
    rw [smul_eq_mul, mul_one] at hv; exact hv
  simpa [ContinuousLinearMap.comp_apply] using
    (hw_fderiv.contDiff_comp ((toContinuousMapL u).continuous.comp continuous_projIcc).continuousOn
      hΦ).hasWeakLineDerivOn 1

private lemma memLp_fderiv_comp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (u : IntervalEnergySpace H a b) {Φ : H → K} (hΦ : ContDiff ℝ 1 Φ) :
    MemLp (fun t ↦ fderiv ℝ Φ (toContinuousMapL u (projIcc a b (Fact.out : a < b).le t))
      (weakDerivL u t)) 2 (volume.restrict (Ioo a b)) := by
  let A : ℝ → H →L[ℝ] K := fun t ↦
    fderiv ℝ Φ (toContinuousMapL u (projIcc a b (Fact.out : a < b).le t))
  have hA_cont : ContinuousOn A (Icc a b) :=
    (hΦ.continuous_fderiv one_ne_zero).comp_continuousOn
      ((toContinuousMapL u).continuous.comp continuous_projIcc).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  refine ((Lp.memLp (weakDerivL u)).norm.const_mul M).mono
    (hasWeakLineDerivOn_fderiv_comp u hΦ).locallyIntegrableOn_deriv.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hMt : ‖A t‖ ≤ M := hM t (Ioo_subset_Icc_self ht)
  calc ‖A t (weakDerivL u t)‖ ≤ ‖A t‖ * ‖weakDerivL u t‖ := (A t).le_opNorm _
    _ ≤ M * ‖weakDerivL u t‖ := mul_le_mul_of_nonneg_right hMt (norm_nonneg _)
    _ = ‖M * ‖weakDerivL u t‖‖ :=
        (Real.norm_of_nonneg (mul_nonneg ((norm_nonneg _).trans hMt) (norm_nonneg _))).symm

/-- Nonlinear composition of `u : IntervalEnergySpace H a b` with a `C¹` map `Φ : H → K`. -/
def compContDiff {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (u : IntervalEnergySpace H a b) {Φ : H → K} (hΦ : ContDiff ℝ 1 Φ) :
    IntervalEnergySpace K a b :=
  volterraPrimitiveLIE (WithLp.toLp 2
    ((memLp_fderiv_comp u hΦ).toLp
      (fun t ↦ fderiv ℝ Φ (toContinuousMapL u (projIcc a b (Fact.out : a < b).le t))
        (weakDerivL u t)), Φ (evalLeftL u)))

/-- The continuous representative of `compContDiff u hΦ` is `t ↦ Φ (toContinuousMapL u t)`. -/
@[simp, grind =] theorem toContinuousMapL_compContDiff_apply {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] (u : IntervalEnergySpace H a b)
    {Φ : H → K} (hΦ : ContDiff ℝ 1 Φ) (t : Icc a b) :
    toContinuousMapL (compContDiff u hΦ) t = Φ (toContinuousMapL u t) := by
  have hab : a < b := Fact.out
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict_Ioo a b
  have hftc := (hasWeakLineDerivOn_fderiv_comp u hΦ).integral_eq_sub
    ((memLp_fderiv_comp u hΦ).integrable one_le_two)
    (hΦ.continuous.comp ((toContinuousMapL u).continuous.comp continuous_projIcc)).continuousOn
    EventuallyEq.rfl (left_mem_Icc.mpr hab.le) t.property
  dsimp only [Function.comp_apply] at hftc
  rw [compContDiff, toContinuousMapL_volterraPrimitiveLIE_apply]
  change Φ (evalLeftL u) + ∫ s in a..(t : ℝ), ((memLp_fderiv_comp u hΦ).toLp _) s = _
  rw [integral_toLp_eq_of_mem_Icc (memLp_fderiv_comp u hΦ) t.property, hftc,
    projIcc_of_mem hab.le t.property, projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le),
    evalLeftL_eq_toContinuousMapL_apply]
  exact add_sub_cancel _ _

/-- Weak chain rule for `compContDiff u hΦ` almost everywhere on `Ioo a b`. -/
theorem weakDerivL_compContDiff_ae_eq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] (u : IntervalEnergySpace H a b)
    {Φ : H → K} (hΦ : ContDiff ℝ 1 Φ) :
    (weakDerivL (compContDiff u hΦ) : ℝ → K) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ fderiv ℝ Φ (toContinuousMapL u (projIcc a b (Fact.out : a < b).le t))
        (weakDerivL u t) := by
  rw [compContDiff, weakDerivL_volterraPrimitiveLIE]; exact (memLp_fderiv_comp u hΦ).coeFn_toLp

end HilbertStructure
end IntervalEnergySpace

/-! ### 7. Second-Order Subspace `intervalH2Submodule` and Second Weak Derivative -/

section SecondOrder
open IntervalEnergySpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {a b : ℝ} [Fact (a < b)]

variable (H a b) in
/-- The second-order Sobolev subspace `H²(a, b; H) ⊆ IntervalEnergySpace H a b` of trajectories `u`
whose weak first derivative `weakDerivL u` admits a weak time derivative in `L²(a, b; H)`. -/
def intervalH2Submodule : Submodule ℝ (IntervalEnergySpace H a b) where
  carrier := {u | ∃ w : Lp H 2 (volume.restrict (Ioo a b)),
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (weakDerivL u) w 1}
  zero_mem' := ⟨0, by
    rw [map_zero]
    exact (TauCeti.hasWeakLineDerivOn_zero
      (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (F := H) (v := (1 : ℝ))).congr_ae
      (Lp.coeFn_zero H 2 (volume.restrict (Ioo a b))).symm |>.congr_ae_deriv
      (Lp.coeFn_zero H 2 (volume.restrict (Ioo a b))).symm⟩
  add_mem' {u v} := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ + w₂, by
    rw [map_add]
    exact ((hw₁.add hw₂).congr_ae (Lp.coeFn_add (weakDerivL u) (weakDerivL v)).symm).congr_ae_deriv
      (Lp.coeFn_add w₁ w₂).symm⟩
  smul_mem' c {u} := fun ⟨w, hw⟩ ↦ ⟨c • w, by
    rw [map_smul]
    exact ((hw.const_smul c).congr_ae (Lp.coeFn_smul c (weakDerivL u)).symm).congr_ae_deriv
      (Lp.coeFn_smul c w).symm⟩
/-- Unfolding identity for `intervalH2Submodule`. -/
theorem intervalH2Submodule_def :
    (intervalH2Submodule H a b : Set (IntervalEnergySpace H a b)) =
      {u | ∃ w : Lp H 2 (volume.restrict (Ioo a b)),
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (weakDerivL u) w 1} := by rfl
@[simp, grind =] theorem mem_intervalH2Submodule {u : IntervalEnergySpace H a b} :
    u ∈ intervalH2Submodule H a b ↔ ∃ w : Lp H 2 (volume.restrict (Ioo a b)),
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (weakDerivL u) w 1 := by rfl
/-- The second weak time derivative `u'' ∈ L²(a, b; H)` of `u : IntervalEnergySpace H a b`, equal
to the unique weak derivative of `weakDerivL u` when `u ∈ intervalH2Submodule H a b` and `0`
otherwise. -/
def secondWeakDeriv (u : IntervalEnergySpace H a b) : Lp H 2 (volume.restrict (Ioo a b)) := by
  classical
  exact if hu : u ∈ intervalH2Submodule H a b then (mem_intervalH2Submodule.mp hu).choose else 0
/-- Unfolding identity for `secondWeakDeriv` when `u ∈ intervalH2Submodule H a b`. -/
theorem secondWeakDeriv_def {u : IntervalEnergySpace H a b} (hu : u ∈ intervalH2Submodule H a b) :
    secondWeakDeriv u = (mem_intervalH2Submodule.mp hu).choose := by
  classical simp only [secondWeakDeriv, hu, ↓reduceDIte]
/-- For `u ∈ intervalH2Submodule H a b`, `secondWeakDeriv u` is the weak time derivative of
`weakDerivL u` on `Ioo a b`. -/
theorem hasWeakLineDerivOn_secondWeakDeriv {u : IntervalEnergySpace H a b}
    (hu : u ∈ intervalH2Submodule H a b) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (weakDerivL u) (secondWeakDeriv u) 1 := by
  rw [secondWeakDeriv_def hu]; exact (mem_intervalH2Submodule.mp hu).choose_spec
/-- Uniqueness characterization of `secondWeakDeriv u` for `u ∈ intervalH2Submodule H a b`. -/
theorem secondWeakDeriv_eq_iff {u : IntervalEnergySpace H a b}
    (hu : u ∈ intervalH2Submodule H a b) (w : Lp H 2 (volume.restrict (Ioo a b))) :
    secondWeakDeriv u = w ↔
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (weakDerivL u) w 1 :=
  ⟨fun h ↦ h ▸ hasWeakLineDerivOn_secondWeakDeriv hu,
    fun hw ↦ Lp.ext ((hasWeakLineDerivOn_secondWeakDeriv hu).ae_eq hw)⟩
@[simp, grind =] theorem secondWeakDeriv_of_notMem {u : IntervalEnergySpace H a b}
    (hu : u ∉ intervalH2Submodule H a b) : secondWeakDeriv u = 0 := by
  classical simp only [secondWeakDeriv, hu, ↓reduceDIte]
@[simp, grind =] theorem secondWeakDeriv_zero :
    secondWeakDeriv (0 : IntervalEnergySpace H a b) = 0 := by
  rw [secondWeakDeriv_eq_iff (Submodule.zero_mem _) 0, map_zero]
  exact (TauCeti.hasWeakLineDerivOn_zero
    (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (F := H) (v := (1 : ℝ))).congr_ae
    (Lp.coeFn_zero H 2 (volume.restrict (Ioo a b))).symm |>.congr_ae_deriv
    (Lp.coeFn_zero H 2 (volume.restrict (Ioo a b))).symm
/-- Additivity of `secondWeakDeriv` on `intervalH2Submodule H a b`. -/
theorem secondWeakDeriv_add {u v : IntervalEnergySpace H a b}
    (hu : u ∈ intervalH2Submodule H a b) (hv : v ∈ intervalH2Submodule H a b) :
    secondWeakDeriv (u + v) = secondWeakDeriv u + secondWeakDeriv v := by
  rw [secondWeakDeriv_eq_iff (Submodule.add_mem _ hu hv), map_add]
  exact (((hasWeakLineDerivOn_secondWeakDeriv hu).add
    (hasWeakLineDerivOn_secondWeakDeriv hv)).congr_ae
    (Lp.coeFn_add (weakDerivL u) (weakDerivL v)).symm).congr_ae_deriv
    (Lp.coeFn_add (secondWeakDeriv u) (secondWeakDeriv v)).symm
/-- Homogeneity of `secondWeakDeriv` under real scalar multiplication. -/
theorem secondWeakDeriv_smul (c : ℝ) (u : IntervalEnergySpace H a b) :
    secondWeakDeriv (c • u) = c • secondWeakDeriv u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hu : u ∈ intervalH2Submodule H a b
    · rw [secondWeakDeriv_eq_iff (Submodule.smul_mem _ c hu), map_smul]
      exact (((hasWeakLineDerivOn_secondWeakDeriv hu).const_smul c).congr_ae
        (Lp.coeFn_smul c (weakDerivL u)).symm).congr_ae_deriv
        (Lp.coeFn_smul c (secondWeakDeriv u)).symm
    · have hcu : c • u ∉ intervalH2Submodule H a b := fun h ↦
        hu (by simpa [inv_smul_smul₀ hc] using Submodule.smul_mem _ c⁻¹ h)
      rw [secondWeakDeriv_of_notMem hcu, secondWeakDeriv_of_notMem hu, smul_zero]
@[simp, grind =] theorem secondWeakDeriv_neg (u : IntervalEnergySpace H a b) :
    secondWeakDeriv (-u) = -secondWeakDeriv u := by simpa using secondWeakDeriv_smul (-1 : ℝ) u
/-- Compatibility of `secondWeakDeriv` with subtraction on `intervalH2Submodule H a b`. -/
theorem secondWeakDeriv_sub {u v : IntervalEnergySpace H a b}
    (hu : u ∈ intervalH2Submodule H a b) (hv : v ∈ intervalH2Submodule H a b) :
    secondWeakDeriv (u - v) = secondWeakDeriv u - secondWeakDeriv v := by
  rw [sub_eq_add_neg, secondWeakDeriv_add hu (Submodule.neg_mem _ hv), secondWeakDeriv_neg,
    sub_eq_add_neg]
/-- `secondWeakDeriv` bundled as an `ℝ`-linear map on `intervalH2Submodule H a b`. -/
def secondWeakDerivLinear :
    intervalH2Submodule H a b →ₗ[ℝ] Lp H 2 (volume.restrict (Ioo a b)) where
  toFun u := secondWeakDeriv u.val
  map_add' u v := secondWeakDeriv_add u.property v.property
  map_smul' c u := secondWeakDeriv_smul c u.val
@[simp, grind =] theorem secondWeakDerivLinear_apply (u : intervalH2Submodule H a b) :
    secondWeakDerivLinear u = secondWeakDeriv u.val := by rfl
/-- Lift `weakDerivL u` of `u ∈ intervalH2Submodule H a b` to an element of
`IntervalEnergySpace H a b` with `toL2L = weakDerivL u` and `weakDerivL = secondWeakDeriv u`. -/
def firstDerivOfMemH2 {u : IntervalEnergySpace H a b} (hu : u ∈ intervalH2Submodule H a b) :
    IntervalEnergySpace H a b :=
  ofHasWeakLineDerivOn (weakDerivL u) (secondWeakDeriv u) (hasWeakLineDerivOn_secondWeakDeriv hu)
@[simp, grind =] theorem toL2L_firstDerivOfMemH2 {u : IntervalEnergySpace H a b}
    (hu : u ∈ intervalH2Submodule H a b) :
    toL2L (firstDerivOfMemH2 hu) = weakDerivL u := toL2L_ofHasWeakLineDerivOn _ _ _
@[simp, grind =] theorem weakDerivL_firstDerivOfMemH2 {u : IntervalEnergySpace H a b}
    (hu : u ∈ intervalH2Submodule H a b) :
    weakDerivL (firstDerivOfMemH2 hu) = secondWeakDeriv u := weakDerivL_ofHasWeakLineDerivOn _ _ _
/-- For any `v : IntervalEnergySpace H a b` and `g : H`, the Volterra primitive of `(toL2L v, g)`
belongs to `intervalH2Submodule H a b` with second weak derivative `weakDerivL v`. -/
theorem volterraPrimitive_toL2L_mem_intervalH2Submodule (v : IntervalEnergySpace H a b) (g : H) :
    volterraPrimitiveLIE (WithLp.toLp 2 (toL2L v, g)) ∈ intervalH2Submodule H a b ∧
      secondWeakDeriv (volterraPrimitiveLIE (WithLp.toLp 2 (toL2L v, g))) = weakDerivL v := by
  have hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (weakDerivL (volterraPrimitiveLIE (WithLp.toLp 2 (toL2L v, g)))) (weakDerivL v) 1 := by
    rw [weakDerivL_volterraPrimitiveLIE]; exact hasWeakLineDerivOn_toL2L v
  exact ⟨⟨weakDerivL v, hw⟩, (secondWeakDeriv_eq_iff ⟨weakDerivL v, hw⟩ (weakDerivL v)).mpr hw⟩
/-- When `H` is finite-dimensional and `f : ℝ → H` is absolutely continuous on `[a, b]` with
`deriv f ∈ L²(a, b; H)`, the Volterra primitive of any `L²` representative `fLp` of `f` belongs to
`intervalH2Submodule H a b` with `secondWeakDeriv = deriv f` in `L²(a, b; H)`. -/
theorem volterraPrimitive_mem_intervalH2Submodule [FiniteDimensional ℝ H] {f : ℝ → H}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : MemLp (deriv f) 2 (volume.restrict (Ioo a b)))
    {fLp : Lp H 2 (volume.restrict (Ioo a b))}
    (hfae : (fLp : ℝ → H) =ᵐ[volume.restrict (Ioo a b)] f) (g : H) :
    volterraPrimitiveLIE (WithLp.toLp 2 (fLp, g)) ∈ intervalH2Submodule H a b ∧
      secondWeakDeriv (volterraPrimitiveLIE (WithLp.toLp 2 (fLp, g))) = hderiv.toLp (deriv f) := by
  have hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (weakDerivL (volterraPrimitiveLIE (WithLp.toLp 2 (fLp, g)))) (hderiv.toLp (deriv f)) 1 := by
    rw [weakDerivL_volterraPrimitiveLIE]
    exact ((AbsolutelyContinuousOnInterval.hasWeakLineDerivOn hf).congr_ae
      hfae.symm).congr_ae_deriv hderiv.coeFn_toLp.symm
  exact ⟨⟨hderiv.toLp (deriv f), hw⟩, (secondWeakDeriv_eq_iff ⟨_, hw⟩ _).mpr hw⟩
/-- Pointwise a.e. identification `secondWeakDeriv = deriv f` for the Volterra primitive of an
absolutely continuous curve in finite dimension. -/
theorem secondWeakDeriv_volterraPrimitive_ae_eq [FiniteDimensional ℝ H] {f : ℝ → H}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : MemLp (deriv f) 2 (volume.restrict (Ioo a b)))
    {fLp : Lp H 2 (volume.restrict (Ioo a b))}
    (hfae : (fLp : ℝ → H) =ᵐ[volume.restrict (Ioo a b)] f) (g : H) :
    (secondWeakDeriv (volterraPrimitiveLIE (WithLp.toLp 2 (fLp, g))) : ℝ → H) =ᵐ[
      volume.restrict (Ioo a b)] deriv f := by
  rw [(volterraPrimitive_mem_intervalH2Submodule hf hderiv hfae g).2]; exact hderiv.coeFn_toLp
end SecondOrder

/-! ### 8. Concrete Unit-Interval Witnesses on `[0, 1]` -/

section UnitIntervalWitnesses
open IntervalEnergySpace

/-- `Fact ((0 : ℝ) < 1)` local instance for unit-interval Sobolev energy space witnesses. -/
local instance instFactZeroLtOneReal_intervalEnergy : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Unit-interval affine trajectory `t ↦ 1 + t` in `IntervalEnergySpace ℝ 0 1`, attaining the
sharp uniform embedding constant `√2`. -/
def unitAffineEnergyWitness : IntervalEnergySpace ℝ 0 1 :=
  ofContDiffOn (f := fun t : ℝ ↦ 1 + t) (contDiff_const.add contDiff_id).contDiffOn

/-- Pointwise trace formula `evalAtL t unitAffineEnergyWitness = 1 + t` on `[0, 1]`. -/
@[simp, grind =] theorem evalAtL_unitAffineEnergyWitness (t : Icc (0 : ℝ) 1) :
    evalAtL t unitAffineEnergyWitness = 1 + (t : ℝ) := evalAtL_ofContDiffOn _ t

/-- `unitAffineEnergyWitness` has energy norm `√2` and supremum norm `2`, attaining
`‖toContinuousMapL unitAffineEnergyWitness‖ = √2 * ‖unitAffineEnergyWitness‖`. -/
theorem norm_toContinuousMapL_unitAffineEnergyWitness :
    ‖unitAffineEnergyWitness‖ = Real.sqrt 2 ∧
      ‖toContinuousMapL unitAffineEnergyWitness‖ = 2 ∧
      ‖toContinuousMapL unitAffineEnergyWitness‖ =
        Real.sqrt 2 * ‖unitAffineEnergyWitness‖ := by
  have hd_ae : (weakDerivL unitAffineEnergyWitness : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun _ ↦ (1 : ℝ) := by
    rw [unitAffineEnergyWitness]
    filter_upwards [weakDerivL_ofContDiffOn_ae_eq (f := fun t : ℝ ↦ 1 + t)
      ((contDiff_const.add contDiff_id).contDiffOn (s := Icc (0 : ℝ) 1))] with t ht
    rw [ht]; exact ((hasDerivAt_id t).const_add (1 : ℝ)).deriv
  have hd_sq : ‖weakDerivL unitAffineEnergyWitness‖ ^ 2 = 1 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae2 : (fun t ↦ ‖weakDerivL unitAffineEnergyWitness t‖ ^ 2) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) :=
      hd_ae.mono fun t ht ↦ by dsimp only; rw [ht]; norm_num
    rw [integral_congr_ae hae2, setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]; norm_num
  have hu_norm : ‖unitAffineEnergyWitness‖ = Real.sqrt 2 := by
    have hsq : ‖unitAffineEnergyWitness‖ ^ 2 = 2 := by
      rw [norm_sq_eq, hd_sq, unitAffineEnergyWitness, evalLeftL_ofContDiffOn]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg unitAffineEnergyWitness), hsq]
  have hsup : ‖toContinuousMapL unitAffineEnergyWitness‖ = 2 := by
    refine le_antisymm ((ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_) ?_
    · rw [← evalAtL_eq_toContinuousMapL_apply, evalAtL_unitAffineEnergyWitness,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [t.property.1])]; linarith [t.property.2]
    · calc (2 : ℝ) = ‖toContinuousMapL unitAffineEnergyWitness (rightEndpoint 0 1)‖ := by
              rw [← evalRightL_eq_toContinuousMapL_apply, unitAffineEnergyWitness,
                evalRightL_ofContDiffOn]; norm_num
        _ ≤ ‖toContinuousMapL unitAffineEnergyWitness‖ := ContinuousMap.norm_coe_le_norm _ _
  exact ⟨hu_norm, hsup, by rw [hsup, hu_norm, ← sq, Real.sq_sqrt (by positivity)]⟩

private lemma half_Ioo_measure_ne_top :
    (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (1 / 2 : ℝ) 1) ≠ ∞ :=
  ((Measure.restrict_apply_le _ _).trans_lt measure_Ioo_lt_top).ne

/-- Unit-interval ramp trajectory `t ↦ max (t - 1 / 2) 0` constructed as the Volterra primitive of
`1_{(1/2, 1)}` in `IntervalEnergySpace ℝ 0 1`. -/
def unitRampEnergyWitness : IntervalEnergySpace ℝ 0 1 :=
  volterraPrimitiveLIE
    (WithLp.toLp 2 (indicatorConstLp 2 measurableSet_Ioo half_Ioo_measure_ne_top (1 : ℝ), 0))

/-- `unitRampEnergyWitness` belongs to `IntervalEnergySpace ℝ 0 1` with `‖u‖ ^ 2 = 1 / 2`, yet
does not belong to the second-order subspace `intervalH2Submodule ℝ 0 1`. -/
theorem unitRampEnergyWitness_notMem_intervalH2Submodule :
    ‖unitRampEnergyWitness‖ ^ 2 = 1 / 2 ∧
      unitRampEnergyWitness ∉ intervalH2Submodule ℝ 0 1 := by
  let stepLp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    indicatorConstLp 2 measurableSet_Ioo half_Ioo_measure_ne_top (1 : ℝ)
  have hstep_ae : (stepLp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  constructor
  · rw [norm_sq_eq, unitRampEnergyWitness, weakDerivL_volterraPrimitiveLIE,
      evalLeftL_volterraPrimitiveLIE]
    change ‖stepLp‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 1 / 2
    rw [norm_zero, zero_pow two_ne_zero, add_zero, ← Lp.integral_norm_sq_eq_norm_sq]
    have hae_sq : (fun t ↦ ‖stepLp t‖ ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hstep_ae] with t ht
      rw [ht]
      by_cases hmem : t ∈ Ioo (1 / 2 : ℝ) 1
      · rw [indicator_of_mem hmem]; norm_num
      · rw [indicator_of_notMem hmem]; norm_num
    rw [integral_congr_ae hae_sq, MeasureTheory.integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo (by norm_num) le_rfl), setIntegral_const,
      Real.volume_real_Ioo_of_le (by norm_num)]; norm_num
  · intro hmem
    let v : IntervalEnergySpace ℝ 0 1 := firstDerivOfMemH2 hmem
    let wExt : ℝ → ℝ := fun t ↦ toContinuousMapL v (projIcc 0 1 zero_le_one t)
    have hw_cont : Continuous wExt := (toContinuousMapL v).continuous.comp continuous_projIcc
    have hw_ae : wExt =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
      have hv_eq : toL2L v = stepLp := by
        rw [toL2L_firstDerivOfMemH2, unitRampEnergyWitness, weakDerivL_volterraPrimitiveLIE]; rfl
      exact (toL2L_ae_eq_toContinuousMapL v).symm.trans (hv_eq ▸ hstep_ae)
    have haeL : wExt =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl (by norm_num))
        hw_ae, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
      rw [ht, indicator_of_notMem (fun h ↦ by linarith [ht_mem.2, h.1])]
    have heqL : EqOn wExt (fun _ ↦ (0 : ℝ)) (Icc (0 : ℝ) (1 / 2)) :=
      (Measure.eqOn_open_of_ae_eq haeL isOpen_Ioo hw_cont.continuousOn
        continuousOn_const).of_subset_closure hw_cont.continuousOn continuousOn_const
        Ioo_subset_Icc_self (closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)).ge
    have haeR : wExt =ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) 1)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (by norm_num) le_rfl)
        hw_ae, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
      rw [ht, indicator_of_mem ht_mem]
    have heqR : EqOn wExt (fun _ ↦ (1 : ℝ)) (Icc (1 / 2 : ℝ) 1) :=
      (Measure.eqOn_open_of_ae_eq haeR isOpen_Ioo hw_cont.continuousOn
        continuousOn_const).of_subset_closure hw_cont.continuousOn continuousOn_const
        Ioo_subset_Icc_self (closure_Ioo (by norm_num : (1 / 2 : ℝ) ≠ 1)).ge
    have h0 : wExt (1 / 2) = 0 := heqL ⟨by norm_num, le_rfl⟩
    have h1 : wExt (1 / 2) = 1 := heqR ⟨le_rfl, by norm_num⟩
    linarith

end UnitIntervalWitnesses
end FiniteElement
