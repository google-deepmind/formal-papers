/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.Analysis.Spectral.VariationalInertia
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Sobolev.W1p.InfiniteDimensional
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Regular Sturm–Liouville Energy Space, Agmon Inequality, and Spectral Theory

Foundational variational spectral theory for regular Sturm–Liouville operators
`L[q] u = -u'' + q u` on a bounded open interval `(a, b) ⊂ ℝ` (`a < b`) with real potential
`q ∈ L²(a, b)` and separated boundary conditions
`u(a) cos α + u'(a) sin α = 0`, `u(b) cos β + u'(b) sin β = 0` (`α, β ∈ ℝ`):

1. **Separated-boundary Sobolev energy space (`EnergySpace`)**: closed Hilbert subspace
   `V_{α,β}(a, b) ⊆ W^{1,2}(a, b)` containing `W^{1,2}_0(a, b)`, with compact dense
   infinite-dimensional embedding `energyValL : EnergySpace hab α β →L[ℝ] L²(a, b)` and continuous
   representative map `energyRepL : EnergySpace hab α β →L[ℝ] C([a, b], ℝ)`.
2. **One-dimensional Agmon inequality**: pointwise `L^∞([a, b])` control
   `ũ(x)² ≤ (b - a)⁻¹ ‖u‖²_{L²} + 2 ‖u‖_{L²} ‖u'‖_{L²}` and its `ε`-weighted Young form on
   `W^{1,2}(a, b)`.
3. **Bilinear form and uniform shifted coercivity**: continuous symmetric bilinear form
   `slBilinForm hab α β q` on `EnergySpace hab α β`, explicit shift `coerciveShift a b α β R > 0`
   uniformly over `‖q‖_{L²} ≤ R`, and coercive lower bound
   `(1 / 2) ‖u‖²_{W^{1,2}} ≤ B_q(u, u) + c₀ ‖u‖²_{L²}`.
4. **Compact coercive spectral sequence, Courant–Fischer min-max, and `L²`-continuity**:
   nondecreasing divergent eigenvalues `eigval hab α β q : ℕ → ℝ`, eigenfunctions
   `eigvec hab α β q : ℕ → EnergySpace hab α β`, orthonormal Hilbert basis `eigenBasis hab α β q`
   of `L²(a, b)`, Courant–Fischer min-max `courantFischer_slBilinForm`, `L²`-continuity
   `continuous_eigval`, and constant-potential shift `eigval_add_const`.
5. **`W^{2,2}(a, b)` regularity and uniform eigenfunction bound**: lifting weak solutions of
   `B_q(u, ·) = ⟪f, ·⟫_{L²}` to `W^{2,2}(a, b)` solving `-w'' + q w = f` almost everywhere with
   separated boundary conditions, and a uniform `W^{2,2}(a, b)` bound for `L²`-normalized
   eigenfunctions.

## Main declarations

* `SturmLiouville.IntervalDomain`, `SturmLiouville.IntervalL2`, `SturmLiouville.IntervalH1`,
  `SturmLiouville.energySubmodule`, `SturmLiouville.EnergySpace`, `SturmLiouville.energyValL`,
  `SturmLiouville.energyRepL`, `SturmLiouville.isCompactOperator_energyValL`,
  `SturmLiouville.denseRange_energyValL`.
* `SturmLiouville.sq_intervalRepresentativeL_le_agmon`,
  `SturmLiouville.sq_intervalRepresentativeL_le_eps`.
* `SturmLiouville.boundaryPairing`, `SturmLiouville.l2InnerForm`, `SturmLiouville.slBilinForm`,
  `SturmLiouville.exists_coercive_shift_slBilinForm`, `SturmLiouville.coerciveShift`,
  `SturmLiouville.isCoercive_slBilinForm_add_coerciveShift`,
  `SturmLiouville.half_norm_sq_le_slBilinForm_add_coerciveShift`.
* `SturmLiouville.eigval`, `SturmLiouville.eigvec`, `SturmLiouville.eigenBasis`,
  `SturmLiouville.monotone_eigval`, `SturmLiouville.tendsto_eigval_atTop`,
  `SturmLiouville.slBilinForm_eigvec`, `SturmLiouville.neg_coerciveShift_le_eigval_zero`,
  `SturmLiouville.courantFischer_slBilinForm`, `SturmLiouville.continuous_eigval`,
  `SturmLiouville.eigval_add_const`.
* `SturmLiouville.exists_wkp_two_of_slBilinForm_eq`,
  `SturmLiouville.exists_norm_wkp_two_le_of_eigenpair`.

## References

* Y. Sh. Ilyasov, N. F. Valeev, *On an inverse spectral problem and a generalized Sturm's nodal
  theorem for nonlinear boundary value problems*, arXiv:1809.00229 (2018) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace SturmLiouville

/-! ### 1. Interval Sobolev Spaces and Separated-Boundary Energy Space -/

section EnergySpaceSection

/-- The bounded open interval `(a, b) ⊂ ℝ` as an open set. -/
abbrev IntervalDomain (a b : ℝ) : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩

/-- The real Hilbert space `L²(a, b)` with respect to restricted Lebesgue measure. -/
abbrev IntervalL2 (a b : ℝ) : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo a b))

/-- The first-order real Sobolev Hilbert space `W^{1,2}(a, b)`. -/
abbrev IntervalH1 (a b : ℝ) : Type := TauCeti.W1p MeasureTheory.volume (IntervalDomain a b) 2

variable {a b : ℝ}

/-- The separated-boundary Sobolev subspace `V_{α,β}(a, b) ⊆ W^{1,2}(a, b)` enforcing
`ũ(a) = 0` when `sin α = 0` and `ũ(b) = 0` when `sin β = 0`. -/
def energySubmodule (hab : a < b) (α β : ℝ) : Submodule ℝ (IntervalH1 a b) where
  carrier := {u : IntervalH1 a b |
    (Real.sin α = 0 →
      TauCeti.W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0) ∧
    (Real.sin β = 0 →
      TauCeti.W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0)}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, map_add, add_apply] at hu hv ⊢
    exact ⟨fun hα ↦ by rw [hu.1 hα, hv.1 hα, add_zero],
      fun hβ ↦ by rw [hu.2 hβ, hv.2 hβ, add_zero]⟩
  smul_mem' c {u} hu := by
    simp only [Set.mem_ofPred_eq, map_smul, smul_apply, smul_eq_mul] at hu ⊢
    exact ⟨fun hα ↦ by rw [hu.1 hα, mul_zero], fun hβ ↦ by rw [hu.2 hβ, mul_zero]⟩

@[simp, grind =]
theorem mem_energySubmodule_iff (hab : a < b) (α β : ℝ) (u : IntervalH1 a b) :
    u ∈ energySubmodule hab α β ↔
      (Real.sin α = 0 →
        TauCeti.W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0) ∧
      (Real.sin β = 0 →
        TauCeti.W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0) := Iff.rfl

/-- `energySubmodule hab α β` is a closed subspace of `W^{1,2}(a, b)`. -/
theorem isClosed_energySubmodule (hab : a < b) (α β : ℝ) :
    IsClosed (energySubmodule hab α β : Set (IntervalH1 a b)) := by
  let evalL : IntervalH1 a b →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ ⟨a, left_mem_Icc.2 hab.le⟩).comp
    (TauCeti.W1p.intervalRepresentativeL (p := 2) hab)
  let evalR : IntervalH1 a b →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ ⟨b, right_mem_Icc.2 hab.le⟩).comp
    (TauCeti.W1p.intervalRepresentativeL (p := 2) hab)
  have hset : (energySubmodule hab α β : Set (IntervalH1 a b)) =
      (if Real.sin α = 0 then evalL ⁻¹' {0} else Set.univ) ∩
      (if Real.sin β = 0 then evalR ⁻¹' {0} else Set.univ) := by
    ext u; simp only [SetLike.mem_coe, mem_energySubmodule_iff, Set.mem_inter_iff]
    by_cases hα : Real.sin α = 0 <;> by_cases hβ : Real.sin β = 0 <;> simp [evalL, evalR, hα, hβ]
  rw [hset]; refine IsClosed.inter ?_ ?_
  · split_ifs; exacts [isClosed_singleton.preimage evalL.continuous, isClosed_univ]
  · split_ifs; exacts [isClosed_singleton.preimage evalR.continuous, isClosed_univ]

/-- The separated-boundary Sobolev energy space `V_{α,β}(a, b)` equipped with the `W^{1,2}(a, b)`
Hilbert space structure. -/
abbrev EnergySpace (hab : a < b) (α β : ℝ) := energySubmodule hab α β

/-- Completeness of `EnergySpace hab α β` inherited from closedness in `W^{1,2}(a, b)`. -/
instance instCompleteSpaceEnergySpace (hab : a < b) (α β : ℝ) :
    CompleteSpace (EnergySpace hab α β) := (isClosed_energySubmodule hab α β).completeSpace_coe

/-- Every zero-boundary Sobolev function `u ∈ W^{1,2}_0(a, b)` belongs to `V_{α,β}(a, b)`. -/
theorem w1p0Submodule_le_energySubmodule (hab : a < b) (α β : ℝ) :
    (TauCeti.w1p0Submodule MeasureTheory.volume (IntervalDomain a b) 2 :
      Submodule ℝ (IntervalH1 a b)) ≤ energySubmodule hab α β := by
  intro u hu; have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab hu
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  exact ⟨fun _ ↦ congrArg Prod.fst htr, fun _ ↦ congrArg Prod.snd htr⟩

/-- Canonical continuous embedding `J : V_{α,β}(a, b) →L[ℝ] L²(a, b)`. -/
def energyValL (hab : a < b) (α β : ℝ) : EnergySpace hab α β →L[ℝ] IntervalL2 a b :=
  (TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := IntervalDomain a b) (p := 2)).comp
    (energySubmodule hab α β).subtypeL

@[simp, grind =]
theorem energyValL_apply (hab : a < b) (α β : ℝ) (u : EnergySpace hab α β) :
    energyValL hab α β u = TauCeti.W1p.value (u : IntervalH1 a b) :=
  rfl

private theorem injective_energyValL (hab : a < b) (α β : ℝ) :
    Function.Injective (energyValL hab α β) :=
  fun _ _ huv ↦ Subtype.ext (TauCeti.W1p.ext_value (by simpa only [energyValL_apply] using huv))

/-- Canonical continuous representative map `V_{α,β}(a, b) →L[ℝ] C([a, b], ℝ)`. -/
def energyRepL (hab : a < b) (α β : ℝ) : EnergySpace hab α β →L[ℝ] C(Set.Icc a b, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (p := 2) hab).comp (energySubmodule hab α β).subtypeL

@[simp, grind =]
theorem energyRepL_apply (hab : a < b) (α β : ℝ) (u : EnergySpace hab α β) :
    energyRepL hab α β u = TauCeti.W1p.intervalRepresentativeL hab (u : IntervalH1 a b) := rfl

/-- Rellich–Kondrachov compactness of the canonical inclusion `V_{α,β}(a, b) → L²(a, b)`. -/
theorem isCompactOperator_energyValL (hab : a < b) (α β : ℝ) :
    IsCompactOperator (energyValL hab α β) :=
  (TauCeti.W1p.isCompactOperator_valueL_interval (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
    hab).comp_clm (energySubmodule hab α β).subtypeL

/-- The canonical inclusion `V_{α,β}(a, b) → L²(a, b)` has dense range. -/
theorem denseRange_energyValL (hab : a < b) (α β : ℝ) : DenseRange (energyValL hab α β) := by
  refine (TauCeti.W1p0.denseRange_valueL_two (mu := MeasureTheory.volume)
    (Omega := IntervalDomain a b)).mono ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨⟨u.val, w1p0Submodule_le_energySubmodule hab α β u.property⟩,
    by rw [energyValL_apply, TauCeti.W1p0.valueL_apply]⟩

/-- `L²(a, b)` is infinite-dimensional whenever `a < b`. -/
theorem not_finiteDimensional_intervalL2 (hab : a < b) :
    ¬ FiniteDimensional ℝ (IntervalL2 a b) := by
  intro hfin
  have hinj : Function.Injective (TauCeti.W1p.value (mu := MeasureTheory.volume)
      (Omega := IntervalDomain a b) (p := 2)) :=
    fun _ _ h ↦ TauCeti.W1p.ext_value h
  exact TauCeti.W1p.not_finiteDimensional (mu := MeasureTheory.volume)
    (Omega := IntervalDomain a b) (p := 2) (Set.nonempty_Ioo.mpr hab)
    (Module.Finite.of_injective (TauCeti.W1p.value (mu := MeasureTheory.volume)
      (Omega := IntervalDomain a b) (p := 2)).toLinearMap hinj)

/-- `EnergySpace hab α β` is infinite-dimensional whenever `a < b`. -/
theorem not_finiteDimensional_energySpace (hab : a < b) (α β : ℝ) :
    ¬ FiniteDimensional ℝ (EnergySpace hab α β) := by
  intro hfin
  let Rng : Submodule ℝ (IntervalL2 a b) := LinearMap.range (energyValL hab α β).toLinearMap
  have hclosed : IsClosed (Rng : Set (IntervalL2 a b)) :=
    Submodule.isClosed_of_finiteDimensional Rng
  have hcl : Rng.topologicalClosure = ⊤ := Submodule.dense_iff_topologicalClosure_eq_top.mp
    (dense_iff_closure_eq.mpr (denseRange_energyValL hab α β).closure_eq)
  have htop : Rng = ⊤ := (SetLike.coe_injective
    (by rw [Submodule.topologicalClosure_coe, hclosed.closure_eq])).symm.trans hcl
  exact not_finiteDimensional_intervalL2 hab (Module.Finite.equiv (LinearEquiv.ofTop Rng htop))

end EnergySpaceSection

/-! ### 2. One-Dimensional Agmon Inequality -/

section AgmonInequality

variable {a b : ℝ}

private lemma integral_abs_mul_abs_le {μ : Measure ℝ} (f g : MeasureTheory.Lp ℝ 2 μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using MeasureTheory.Lp.memLp f : MemLp (f : ℝ → ℝ) (ENNReal.ofReal 2) μ)
    (by simpa using MeasureTheory.Lp.memLp g : MemLp (g : ℝ → ℝ) (ENNReal.ofReal 2) μ)
  have hnorm : ∀ h : MeasureTheory.Lp ℝ 2 μ,
      (∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖h‖ := fun h ↦ by
    have hsq : ∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ = ‖h‖ ^ 2 := by
      simpa using MeasureTheory.Lp.integral_norm_sq_eq_norm_sq h
    rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg h)]; norm_num
  rw [hnorm f, hnorm g] at hholder; simpa only [Real.norm_eq_abs] using hholder

/-- **One-dimensional Agmon inequality** on `W^{1,2}(a, b)`: for every `x ∈ [a, b]`,
`ũ(x)² ≤ (b - a)⁻¹ ‖u‖²_{L²(a, b)} + 2 ‖u‖_{L²(a, b)} ‖u'‖_{L²(a, b)}`. -/
theorem sq_intervalRepresentativeL_le_agmon (hab : a < b) (u : IntervalH1 a b)
    (x : Set.Icc a b) :
    (TauCeti.W1p.intervalRepresentativeL hab u x) ^ 2 ≤
      (b - a)⁻¹ * ‖TauCeti.W1p.value u‖ ^ 2 +
        2 * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖ := by
  set w : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le t)
  have hw_ac := TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u
  have hw_der := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab u
  have hval_ae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u
  have hint_prod : IntegrableOn (fun t ↦ w t * TauCeti.W1p.gradient u t) (Set.Ioc a b)
      MeasureTheory.volume := by
    have hi := (MeasureTheory.Lp.memLp (TauCeti.W1p.value u)).integrable_mul
      (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient u))
    rw [IntegrableOn, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    exact hi.congr (hval_ae.mono fun _ ht ↦ by dsimp only [Pi.mul_apply]; rw [ht])
  have hdiff_le : ∀ y : Set.Icc a b,
      w x.val ^ 2 ≤ w y.val ^ 2 + 2 * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖ := fun y ↦ by
    have hsub : Set.uIcc y.val x.val ⊆ Set.uIcc a b :=
      Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc y.property) (Set.Icc_subset_uIcc x.property)
    have hibp := (hw_ac.mono hsub).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hw_ac.mono hsub)
      (hw_der.mono fun _ ht hmem ↦ ht (Set.uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub hmem))
      (hw_der.mono fun _ ht hmem ↦ ht (Set.uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub hmem))
    have hcomm : ∫ t in y.val..x.val, TauCeti.W1p.gradient u t * w t =
        ∫ t in y.val..x.val, w t * TauCeti.W1p.gradient u t :=
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    have hsq_eq : w x.val ^ 2 - w y.val ^ 2 =
        2 * ∫ t in y.val..x.val, w t * TauCeti.W1p.gradient u t := by
      linarith [hibp, hcomm]
    have hseg : ∀ {p q : ℝ}, p ≤ q → Set.Ioc p q ⊆ Set.Ioc a b →
        |∫ t in p..q, w t * TauCeti.W1p.gradient u t| ≤
          ∫ t in Set.Ioo a b, |TauCeti.W1p.value u t| * |TauCeti.W1p.gradient u t| := by
      intro p q hpq hpq_sub; rw [intervalIntegral.integral_of_le hpq]
      refine MeasureTheory.abs_integral_le_integral_abs.trans
        ((MeasureTheory.setIntegral_mono_set hint_prod.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hpq_sub.eventuallySubset).trans_eq ?_)
      rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      exact MeasureTheory.integral_congr_ae
        (hval_ae.mono fun _ ht ↦ by dsimp only; rw [ht, abs_mul])
    have habs_int : |∫ t in y.val..x.val, w t * TauCeti.W1p.gradient u t| ≤
        ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖ := by
      refine le_trans ?_ (integral_abs_mul_abs_le (TauCeti.W1p.value u) (TauCeti.W1p.gradient u))
      rcases le_total y.val x.val with hyx | hxy
      · exact hseg hyx (Set.Ioc_subset_Ioc y.property.1 x.property.2)
      · rw [intervalIntegral.integral_symm x.val y.val, abs_neg]
        exact hseg hxy (Set.Ioc_subset_Ioc x.property.1 y.property.2)
    linarith [(abs_le.mp habs_int).2]
  have hw_sq_int : IntegrableOn (fun y ↦ w y ^ 2) (Set.Ioo a b) MeasureTheory.volume :=
    (((TauCeti.W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc).pow
      2).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self
  have hconst_int : IntegrableOn
      (fun _ : ℝ ↦ 2 * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖)
      (Set.Ioo a b) MeasureTheory.volume :=
    integrableOn_const (by simp : MeasureTheory.volume (Set.Ioo a b) ≠ ⊤)
  have hint_mono : ∫ _ in Set.Ioo a b, w x.val ^ 2 ≤
      ∫ y in Set.Ioo a b, (w y ^ 2 + 2 * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖) := by
    refine MeasureTheory.setIntegral_mono_on
      (integrableOn_const (by simp : MeasureTheory.volume (Set.Ioo a b) ≠ ⊤))
      (hw_sq_int.add hconst_int) measurableSet_Ioo fun y hy ↦ ?_
    simpa only [w, projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hy)] using
      hdiff_le ⟨y, Set.Ioo_subset_Icc_self hy⟩
  have hlhs : ∫ _ in Set.Ioo a b, w x.val ^ 2 = (b - a) * w x.val ^ 2 := by
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul]
  have hw_sq_eq : ∫ y in Set.Ioo a b, w y ^ 2 = ‖TauCeti.W1p.value u‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq u]
    exact MeasureTheory.integral_congr_ae (hval_ae.mono fun _ hy ↦ by dsimp only; rw [hy])
  have hrhs : ∫ y in Set.Ioo a b,
      (w y ^ 2 + 2 * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖) = ‖TauCeti.W1p.value u‖ ^ 2 +
        (b - a) * (2 * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖) := by
    rw [MeasureTheory.integral_add hw_sq_int hconst_int, hw_sq_eq,
      MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul]
  have hba : 0 < b - a := sub_pos.2 hab
  rw [show TauCeti.W1p.intervalRepresentativeL hab u x = w x.val by
    simp only [w, projIcc_of_mem hab.le x.property]]
  calc w x.val ^ 2 = (b - a)⁻¹ * ((b - a) * w x.val ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]
    _ ≤ (b - a)⁻¹ * (‖TauCeti.W1p.value u‖ ^ 2 +
          (b - a) * (2 * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖)) :=
        mul_le_mul_of_nonneg_left (by linarith [hint_mono, hlhs, hrhs]) (inv_nonneg.2 hba.le)
    _ = _ := by rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]

/-- **Epsilon-weighted 1D Agmon inequality**: for every `u ∈ W^{1,2}(a, b)`, `ε > 0`, and
`x ∈ [a, b]`, `ũ(x)² ≤ ε ‖u'‖²_{L²(a, b)} + ((b - a)⁻¹ + ε⁻¹) ‖u‖²_{L²(a, b)}`. -/
theorem sq_intervalRepresentativeL_le_eps (hab : a < b) (u : IntervalH1 a b)
    {ε : ℝ} (hε : 0 < ε) (x : Set.Icc a b) :
    (TauCeti.W1p.intervalRepresentativeL hab u x) ^ 2 ≤
      ε * ‖TauCeti.W1p.gradient u‖ ^ 2 + ((b - a)⁻¹ + ε⁻¹) * ‖TauCeti.W1p.value u‖ ^ 2 := by
  have hag := sq_intervalRepresentativeL_le_agmon hab u x
  have hmul : Real.sqrt ε * Real.sqrt ε⁻¹ = 1 := by
    rw [← Real.sqrt_mul hε.le, mul_inv_cancel₀ hε.ne', Real.sqrt_one]
  have hexp : (Real.sqrt ε * ‖TauCeti.W1p.gradient u‖ -
      Real.sqrt ε⁻¹ * ‖TauCeti.W1p.value u‖) ^ 2 = ε * ‖TauCeti.W1p.gradient u‖ ^ 2 +
        ε⁻¹ * ‖TauCeti.W1p.value u‖ ^ 2 - 2 * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖ := by
    calc _ = Real.sqrt ε ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 + Real.sqrt ε⁻¹ ^ 2 *
          ‖TauCeti.W1p.value u‖ ^ 2 - 2 * (Real.sqrt ε * Real.sqrt ε⁻¹) *
            (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖) := by ring
      _ = _ := by rw [Real.sq_sqrt hε.le, Real.sq_sqrt (inv_nonneg.2 hε.le), hmul]; ring
  linarith [sq_nonneg (Real.sqrt ε * ‖TauCeti.W1p.gradient u‖ -
    Real.sqrt ε⁻¹ * ‖TauCeti.W1p.value u‖)]

end AgmonInequality

/-! ### 3. Sturm–Liouville Bilinear Form and Uniform Shifted Coercivity -/

section BilinearFormSection

variable {a b : ℝ}

/-- Separated-boundary pairing `b_{α,β}(u, v)` on `W^{1,2}(a, b)`. -/
def boundaryPairing (hab : a < b) (α β : ℝ) :
    IntervalH1 a b →L[ℝ] IntervalH1 a b →L[ℝ] ℝ :=
  let evalL := (ContinuousMap.evalCLM ℝ ⟨a, left_mem_Icc.2 hab.le⟩).comp
    (TauCeti.W1p.intervalRepresentativeL (p := 2) hab)
  let evalR := (ContinuousMap.evalCLM ℝ ⟨b, right_mem_Icc.2 hab.le⟩).comp
    (TauCeti.W1p.intervalRepresentativeL (p := 2) hab)
  let cA : ℝ := if Real.sin α = 0 then 0 else -(Real.cos α / Real.sin α)
  let cB : ℝ := if Real.sin β = 0 then 0 else Real.cos β / Real.sin β
  let m : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  cA • m.bilinearComp evalL evalL + cB • m.bilinearComp evalR evalR

@[simp, grind =]
theorem boundaryPairing_apply (hab : a < b) (α β : ℝ) (u v : IntervalH1 a b) :
    boundaryPairing hab α β u v =
      -(if Real.sin α = 0 then 0 else (Real.cos α / Real.sin α) *
          TauCeti.W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ *
          TauCeti.W1p.intervalRepresentativeL hab v ⟨a, left_mem_Icc.2 hab.le⟩) +
      (if Real.sin β = 0 then 0 else (Real.cos β / Real.sin β) *
          TauCeti.W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ *
          TauCeti.W1p.intervalRepresentativeL hab v ⟨b, right_mem_Icc.2 hab.le⟩) := by
  simp only [boundaryPairing, add_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.mul_apply', smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousMap.evalCLM_apply]
  by_cases hα : Real.sin α = 0 <;> by_cases hβ : Real.sin β = 0 <;> simp [hα, hβ] <;> ring

private theorem boundaryPairing_symm (hab : a < b) (α β : ℝ) (u v : IntervalH1 a b) :
    boundaryPairing hab α β u v = boundaryPairing hab α β v u := by
  simp only [boundaryPairing_apply]; split_ifs <;> ring

private lemma integral_abs_le_sqrt_mul_norm (hab : a < b) (q : IntervalL2 a b) :
    ∫ x in Set.Ioo a b, |q x| ≤ Real.sqrt (b - a) * ‖q‖ := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  have h := MeasureTheory.Lp.integral_norm_le_mul_norm q
  simp only [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioo, Real.norm_eq_abs] at h
  have hpow : (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      Real.sqrt (b - a) := by
    rw [ENNReal.toReal_ofNat, show (1 - 1 / (2 : ℝ) : ℝ) = 1 / 2 by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.2 hab.le), Real.sqrt_eq_rpow]
  rwa [hpow] at h

private lemma integrable_potential_prod (hab : a < b) (q : IntervalL2 a b)
    (u v : IntervalH1 a b) :
    Integrable (fun x ↦ q x *
        TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) *
        TauCeti.W1p.intervalRepresentativeL hab v (projIcc a b hab.le x))
      (MeasureTheory.volume.restrict (Set.Ioo a b)) := by
  have hcont : Continuous (fun x ↦
      TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) *
      TauCeti.W1p.intervalRepresentativeL hab v (projIcc a b hab.le x)) :=
    ((TauCeti.W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc).mul
      ((TauCeti.W1p.intervalRepresentativeL hab v).continuous.comp continuous_projIcc)
  have hbdd : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo a b),
      ‖TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) *
        TauCeti.W1p.intervalRepresentativeL hab v (projIcc a b hab.le x)‖ ≤
        ‖TauCeti.W1p.intervalRepresentativeL hab u‖ *
          ‖TauCeti.W1p.intervalRepresentativeL hab v‖ :=
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((TauCeti.W1p.intervalRepresentativeL hab u).norm_coe_le_norm _)
        ((TauCeti.W1p.intervalRepresentativeL hab v).norm_coe_le_norm _)
        (abs_nonneg _) (norm_nonneg _)
  exact (((MeasureTheory.Lp.memLp q).integrable one_le_two).bdd_mul
    hcont.aestronglyMeasurable hbdd).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)

/-- Potential multiplication bilinear form `(u, v) ↦ ∫_a^b q(x) ũ(x) ṽ(x) dx` on `W^{1,2}(a, b)`.
-/
def potentialPairing (hab : a < b) (q : IntervalL2 a b) :
    IntervalH1 a b →L[ℝ] IntervalH1 a b →L[ℝ] ℝ :=
  let repNormBound : ℝ := (((b - a)⁻¹ + 1) *
    (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal)
  let B₀ : IntervalH1 a b →ₗ[ℝ] IntervalH1 a b →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun u v ↦ ∫ x in Set.Ioo a b,
        q x * TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) *
          TauCeti.W1p.intervalRepresentativeL hab v (projIcc a b hab.le x))
      (fun u₁ u₂ v ↦ by
        simp only [map_add, FunLike.coe_add, Pi.add_apply, add_mul, mul_add]
        exact MeasureTheory.integral_add
          (integrable_potential_prod hab q u₁ v) (integrable_potential_prod hab q u₂ v))
      (fun c u v ↦ by
        have h : (fun x ↦ q x *
            TauCeti.W1p.intervalRepresentativeL hab (c • u) (projIcc a b hab.le x) *
            TauCeti.W1p.intervalRepresentativeL hab v (projIcc a b hab.le x)) =
            fun x ↦ c * (q x * TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) *
              TauCeti.W1p.intervalRepresentativeL hab v (projIcc a b hab.le x)) := by
          ext x; rw [map_smul, smul_apply, smul_eq_mul]; ring
        rw [h, MeasureTheory.integral_const_mul, smul_eq_mul])
      (fun u v₁ v₂ ↦ by
        simp only [map_add, FunLike.coe_add, Pi.add_apply, mul_add]
        exact MeasureTheory.integral_add
          (integrable_potential_prod hab q u v₁) (integrable_potential_prod hab q u v₂))
      (fun c u v ↦ by
        have h : (fun x ↦ q x *
            TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) *
            TauCeti.W1p.intervalRepresentativeL hab (c • v) (projIcc a b hab.le x)) =
            fun x ↦ c * (q x * TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) *
              TauCeti.W1p.intervalRepresentativeL hab v (projIcc a b hab.le x)) := by
          ext x; rw [map_smul, smul_apply, smul_eq_mul]; ring
        rw [h, MeasureTheory.integral_const_mul, smul_eq_mul])
  B₀.mkContinuous₂ (repNormBound * repNormBound * Real.sqrt (b - a) * ‖q‖) fun u v ↦ by
    rw [Real.norm_eq_abs]
    have h1 : |B₀ u v| ≤ ∫ x in Set.Ioo a b, (‖TauCeti.W1p.intervalRepresentativeL hab u‖ *
          ‖TauCeti.W1p.intervalRepresentativeL hab v‖) * |q x| := by
      refine MeasureTheory.abs_integral_le_integral_abs.trans (MeasureTheory.integral_mono_ae
        (integrable_potential_prod hab q u v).abs
        (((MeasureTheory.Lp.memLp q).integrable one_le_two).abs.const_mul _)
        (Eventually.of_forall fun x ↦ ?_))
      dsimp only; rw [abs_mul, abs_mul]
      have hu := (TauCeti.W1p.intervalRepresentativeL hab u).norm_coe_le_norm (projIcc a b hab.le x)
      have hv := (TauCeti.W1p.intervalRepresentativeL hab v).norm_coe_le_norm (projIcc a b hab.le x)
      rw [Real.norm_eq_abs] at hu hv
      calc |q x| * |TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)| *
            |TauCeti.W1p.intervalRepresentativeL hab v (projIcc a b hab.le x)|
          ≤ |q x| * ‖TauCeti.W1p.intervalRepresentativeL hab u‖ *
              ‖TauCeti.W1p.intervalRepresentativeL hab v‖ := by gcongr
        _ = _ := by ring
    have h2 : ∫ x in Set.Ioo a b, (‖TauCeti.W1p.intervalRepresentativeL hab u‖ *
          ‖TauCeti.W1p.intervalRepresentativeL hab v‖) * |q x| ≤
        (repNormBound * ‖u‖) * (repNormBound * ‖v‖) * (Real.sqrt (b - a) * ‖q‖) := by
      rw [MeasureTheory.integral_const_mul]
      have hu := TauCeti.W1p.norm_intervalRepresentativeL_le hab u
      have hv := TauCeti.W1p.norm_intervalRepresentativeL_le hab v
      have hq := integral_abs_le_sqrt_mul_norm hab q; gcongr
    exact h1.trans (h2.trans_eq (by ring))

@[simp]
private theorem potentialPairing_apply (hab : a < b) (q : IntervalL2 a b) (u v : IntervalH1 a b) :
    potentialPairing hab q u v = ∫ x in Set.Ioo a b,
      q x * TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) *
        TauCeti.W1p.intervalRepresentativeL hab v (projIcc a b hab.le x) := rfl

/-- The `L²(a, b)` inner product bilinear form `(u, v) ↦ ⟪u, v⟫_{L²(a, b)}` on `EnergySpace`. -/
def l2InnerForm (hab : a < b) (α β : ℝ) :
    EnergySpace hab α β →L[ℝ] EnergySpace hab α β →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (energyValL hab α β) (energyValL hab α β)

@[simp, grind =]
theorem l2InnerForm_apply (hab : a < b) (α β : ℝ) (u v : EnergySpace hab α β) :
    l2InnerForm hab α β u v =
      ⟪TauCeti.W1p.value (u : IntervalH1 a b), TauCeti.W1p.value (v : IntervalH1 a b)⟫_ℝ := by
  simp only [l2InnerForm, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    energyValL_apply]

private theorem l2InnerForm_isPosDefOn_top (hab : a < b) (α β : ℝ) :
    (l2InnerForm hab α β).toBilinForm.IsPosDefOn ⊤ := fun u _ hu ↦ by
  simp only [ContinuousLinearMap.toBilinForm_apply, l2InnerForm_apply, real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦
    hu (injective_energyValL hab α β (by simpa only [energyValL_apply, map_zero] using h0)))

/-- The symmetric continuous Sturm–Liouville bilinear form `B_q` on `EnergySpace hab α β`. -/
def slBilinForm (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) :
    EnergySpace hab α β →L[ℝ] EnergySpace hab α β →L[ℝ] ℝ :=
  (((innerSL ℝ).bilinearComp
        (TauCeti.W1p.gradient (mu := MeasureTheory.volume) (Omega := IntervalDomain a b) (p := 2))
        (TauCeti.W1p.gradient (mu := MeasureTheory.volume) (Omega := IntervalDomain a b) (p := 2)) :
      IntervalH1 a b →L[ℝ] IntervalH1 a b →L[ℝ] ℝ) +
    boundaryPairing hab α β + potentialPairing hab q).bilinearComp
      (energySubmodule hab α β).subtypeL (energySubmodule hab α β).subtypeL

theorem slBilinForm_def (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) :
    slBilinForm hab α β q =
      (((innerSL ℝ).bilinearComp
            (TauCeti.W1p.gradient (mu := MeasureTheory.volume)
              (Omega := IntervalDomain a b) (p := 2))
            (TauCeti.W1p.gradient (mu := MeasureTheory.volume)
              (Omega := IntervalDomain a b) (p := 2)) :
          IntervalH1 a b →L[ℝ] IntervalH1 a b →L[ℝ] ℝ) +
        boundaryPairing hab α β + potentialPairing hab q).bilinearComp
          (energySubmodule hab α β).subtypeL (energySubmodule hab α β).subtypeL := rfl

@[simp, grind =]
theorem slBilinForm_apply (hab : a < b) (α β : ℝ) (q : IntervalL2 a b)
    (u v : EnergySpace hab α β) :
    slBilinForm hab α β q u v =
      ⟪TauCeti.W1p.gradient (u : IntervalH1 a b), TauCeti.W1p.gradient (v : IntervalH1 a b)⟫_ℝ +
        boundaryPairing hab α β u v + ∫ x in Set.Ioo a b,
          q x * TauCeti.W1p.intervalRepresentativeL hab (u : IntervalH1 a b)
              (projIcc a b hab.le x) *
            TauCeti.W1p.intervalRepresentativeL hab (v : IntervalH1 a b)
              (projIcc a b hab.le x) := by
  simp only [slBilinForm, ContinuousLinearMap.bilinearComp_apply, add_apply, innerSL_apply_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, potentialPairing_apply]

/-- Evaluation of `slBilinForm` written entirely as `L²(a, b)` integrals of weak derivatives and
Sobolev values. -/
theorem slBilinForm_apply_eq_integral_value (hab : a < b) (α β : ℝ) (q : IntervalL2 a b)
    (u v : EnergySpace hab α β) :
    slBilinForm hab α β q u v =
      (∫ x in Set.Ioo a b,
        TauCeti.W1p.gradient (u : IntervalH1 a b) x *
          TauCeti.W1p.gradient (v : IntervalH1 a b) x) +
        boundaryPairing hab α β u v +
        ∫ x in Set.Ioo a b,
          q x * TauCeti.W1p.value (u : IntervalH1 a b) x *
            TauCeti.W1p.value (v : IntervalH1 a b) x := by
  rw [slBilinForm_apply]
  have hg : ⟪TauCeti.W1p.gradient (u : IntervalH1 a b),
      TauCeti.W1p.gradient (v : IntervalH1 a b)⟫_ℝ =
      ∫ x in Set.Ioo a b, TauCeti.W1p.gradient (u : IntervalH1 a b) x *
        TauCeti.W1p.gradient (v : IntervalH1 a b) x := by
    rw [MeasureTheory.L2.inner_def]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm])
  have hp : (∫ x in Set.Ioo a b,
        q x * TauCeti.W1p.intervalRepresentativeL hab (u : IntervalH1 a b) (projIcc a b hab.le x) *
          TauCeti.W1p.intervalRepresentativeL hab (v : IntervalH1 a b) (projIcc a b hab.le x)) =
      ∫ x in Set.Ioo a b, q x * TauCeti.W1p.value (u : IntervalH1 a b) x *
        TauCeti.W1p.value (v : IntervalH1 a b) x := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (u : IntervalH1 a b),
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (v : IntervalH1 a b)] with _ hu hv
    rw [hu, hv]
  rw [hg, hp]

/-- Symmetry of `slBilinForm`. -/
theorem slBilinForm_symm (hab : a < b) (α β : ℝ) (q : IntervalL2 a b)
    (u v : EnergySpace hab α β) :
    slBilinForm hab α β q u v = slBilinForm hab α β q v u := by
  rw [slBilinForm_apply, slBilinForm_apply, real_inner_comm, boundaryPairing_symm]
  congr 1; exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Explicit uniform coercivity shift constant `c₀(a, b, α, β, R) > 0` for `L²` potential balls of
radius `R`. -/
def coerciveShift (a b α β R : ℝ) : ℝ :=
  let cA : ℝ := if Real.sin α = 0 then 0 else Real.cos α / Real.sin α
  let cB : ℝ := if Real.sin β = 0 then 0 else Real.cos β / Real.sin β
  let M : ℝ := |cA| + |cB| + Real.sqrt (b - a) * max R 0
  let ε : ℝ := (2 * (M + 1))⁻¹
  M * ((b - a)⁻¹ + ε⁻¹) + 1 / 2

/-- Positivity of `coerciveShift`. -/
theorem coerciveShift_pos (hab : a < b) (α β R : ℝ) :
    0 < coerciveShift a b α β R := by
  dsimp only [coerciveShift]; have hba : 0 < b - a := sub_pos.2 hab; positivity

/-- Quantitative shifted coercivity lower bound
`(1 / 2) ‖u‖²_{W^{1,2}} ≤ B_q(u, u) + coerciveShift a b α β R * ‖u‖²_{L²}` for `‖q‖ ≤ R`. -/
theorem half_norm_sq_le_slBilinForm_add_coerciveShift (hab : a < b) (α β : ℝ) {R : ℝ}
    (q : IntervalL2 a b) (hq : ‖q‖ ≤ R) (u : EnergySpace hab α β) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤
      slBilinForm hab α β q u u + coerciveShift a b α β R * ‖energyValL hab α β u‖ ^ 2 := by
  set cA : ℝ := if Real.sin α = 0 then 0 else Real.cos α / Real.sin α
  set cB : ℝ := if Real.sin β = 0 then 0 else Real.cos β / Real.sin β
  set M : ℝ := |cA| + |cB| + Real.sqrt (b - a) * max R 0
  set ε : ℝ := (2 * (M + 1))⁻¹
  have hM_nn : 0 ≤ M := by positivity
  have hε_pos : 0 < ε := by positivity
  have hMε : M * ε ≤ 1 / 2 := by
    dsimp only [ε]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1))]; linarith
  set B_ag : ℝ := ε * ‖TauCeti.W1p.gradient (u : IntervalH1 a b)‖ ^ 2 +
    ((b - a)⁻¹ + ε⁻¹) * ‖TauCeti.W1p.value (u : IntervalH1 a b)‖ ^ 2
  have hB_ag_nn : 0 ≤ B_ag := by have hba : 0 < b - a := sub_pos.2 hab; positivity
  have hrep_le : ∀ x : Set.Icc a b,
      (TauCeti.W1p.intervalRepresentativeL hab (u : IntervalH1 a b) x) ^ 2 ≤ B_ag :=
    fun x ↦ sq_intervalRepresentativeL_le_eps hab (u : IntervalH1 a b) hε_pos x
  have hbdry_abs : |boundaryPairing hab α β u u| ≤ (|cA| + |cB|) * B_ag := by
    rw [boundaryPairing_apply]
    set uA := TauCeti.W1p.intervalRepresentativeL hab (u : IntervalH1 a b)
      ⟨a, left_mem_Icc.2 hab.le⟩
    set uB := TauCeti.W1p.intervalRepresentativeL hab (u : IntervalH1 a b)
      ⟨b, right_mem_Icc.2 hab.le⟩
    have hA : |if Real.sin α = 0 then 0 else (Real.cos α / Real.sin α) * uA * uA| ≤
        |cA| * B_ag := by
      split_ifs with hα
      · simp [cA, hα]
      · rw [show cA = Real.cos α / Real.sin α from by simp [cA, hα],
          show (Real.cos α / Real.sin α) * uA * uA = (Real.cos α / Real.sin α) * (uA ^ 2) by ring,
          abs_mul, abs_of_nonneg (sq_nonneg uA)]
        exact mul_le_mul_of_nonneg_left (hrep_le ⟨a, left_mem_Icc.2 hab.le⟩) (abs_nonneg _)
    have hB : |if Real.sin β = 0 then 0 else (Real.cos β / Real.sin β) * uB * uB| ≤
        |cB| * B_ag := by
      split_ifs with hβ
      · simp [cB, hβ]
      · rw [show cB = Real.cos β / Real.sin β from by simp [cB, hβ],
          show (Real.cos β / Real.sin β) * uB * uB = (Real.cos β / Real.sin β) * (uB ^ 2) by ring,
          abs_mul, abs_of_nonneg (sq_nonneg uB)]
        exact mul_le_mul_of_nonneg_left (hrep_le ⟨b, right_mem_Icc.2 hab.le⟩) (abs_nonneg _)
    calc _ ≤ |-(if Real.sin α = 0 then 0 else (Real.cos α / Real.sin α) * uA * uA)| +
            |if Real.sin β = 0 then 0 else (Real.cos β / Real.sin β) * uB * uB| := abs_add_le _ _
      _ ≤ |cA| * B_ag + |cB| * B_ag := by rw [abs_neg]; exact add_le_add hA hB
      _ = (|cA| + |cB|) * B_ag := by ring
  set ru : ℝ → ℝ := fun x ↦
    TauCeti.W1p.intervalRepresentativeL hab (u : IntervalH1 a b) (projIcc a b hab.le x)
  have hpot_abs : |∫ x in Set.Ioo a b, q x * ru x * ru x| ≤ Real.sqrt (b - a) * max R 0 * B_ag := by
    have h1 : |∫ x in Set.Ioo a b, q x * ru x * ru x| ≤ ∫ x in Set.Ioo a b, B_ag * |q x| := by
      refine MeasureTheory.abs_integral_le_integral_abs.trans (MeasureTheory.integral_mono_ae
        (integrable_potential_prod hab q u.val u.val).abs
        (((MeasureTheory.Lp.memLp q).integrable one_le_two).abs.const_mul B_ag)
        (Eventually.of_forall fun x ↦ ?_))
      dsimp only
      rw [abs_mul, abs_mul, show |q x| * |ru x| * |ru x| = ru x ^ 2 * |q x| by rw [← sq_abs]; ring]
      exact mul_le_mul_of_nonneg_right (hrep_le (projIcc a b hab.le x)) (abs_nonneg _)
    rw [MeasureTheory.integral_const_mul] at h1
    calc |∫ x in Set.Ioo a b, q x * ru x * ru x| ≤ B_ag * ∫ x in Set.Ioo a b, |q x| := h1
      _ ≤ B_ag * (Real.sqrt (b - a) * ‖q‖) :=
          mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_mul_norm hab q) hB_ag_nn
      _ ≤ B_ag * (Real.sqrt (b - a) * max R 0) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hq.trans (le_max_left R 0)) (Real.sqrt_nonneg _)) hB_ag_nn
      _ = Real.sqrt (b - a) * max R 0 * B_ag := by ring
  have hpert_le : |boundaryPairing hab α β u u + ∫ x in Set.Ioo a b, q x * ru x * ru x| ≤
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : IntervalH1 a b)‖ ^ 2 +
        (coerciveShift a b α β R - 1 / 2) * ‖TauCeti.W1p.value (u : IntervalH1 a b)‖ ^ 2 := by
    have hsum : |boundaryPairing hab α β u u + ∫ x in Set.Ioo a b, q x * ru x * ru x| ≤ M * B_ag :=
      (abs_add_le _ _).trans ((add_le_add hbdry_abs hpot_abs).trans_eq (by dsimp only [M]; ring))
    have hexp : M * B_ag = (M * ε) * ‖TauCeti.W1p.gradient (u : IntervalH1 a b)‖ ^ 2 +
        (coerciveShift a b α β R - 1 / 2) * ‖TauCeti.W1p.value (u : IntervalH1 a b)‖ ^ 2 := by
      dsimp only [B_ag, coerciveShift, cA, cB, M, ε]; ring
    linarith [mul_le_mul_of_nonneg_right hMε
      (sq_nonneg ‖TauCeti.W1p.gradient (u : IntervalH1 a b)‖)]
  have hnorm_u := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : IntervalH1 a b)
  rw [slBilinForm_apply, real_inner_self_eq_norm_sq, energyValL_apply]
  change (1 / 2 : ℝ) * ‖(u : IntervalH1 a b)‖ ^ 2 ≤ _
  rw [hnorm_u]; linarith [(abs_le.mp hpert_le).1]

/-- Coercivity of `slBilinForm hab α β q + coerciveShift a b α β R • l2InnerForm hab α β` whenever
`‖q‖ ≤ R`. -/
theorem isCoercive_slBilinForm_add_coerciveShift (hab : a < b) (α β : ℝ) {R : ℝ}
    (q : IntervalL2 a b) (hq : ‖q‖ ≤ R) :
    IsCoercive (slBilinForm hab α β q + coerciveShift a b α β R • l2InnerForm hab α β) :=
  ⟨1 / 2, by norm_num, fun u ↦ by
    have h := half_norm_sq_le_slBilinForm_add_coerciveShift hab α β q hq u
    simp only [add_apply, smul_apply, smul_eq_mul, l2InnerForm_apply, real_inner_self_eq_norm_sq]
    rw [energyValL_apply] at h; linarith⟩

/-- **Uniform semi-boundedness below and shifted coercivity**: for any `R : ℝ`, there exists
`c₀ > 0` depending only on `a, b, α, β, R` such that `B_q + c₀ ⟪·, ·⟫_{L²}` is coercive on
`EnergySpace hab α β` with `(1 / 2) ‖u‖²_{W^{1,2}} ≤ B_q(u, u) + c₀ ‖u‖²_{L²}` uniformly for all
`q ∈ L²(a, b)` with `‖q‖_{L²} ≤ R`. -/
theorem exists_coercive_shift_slBilinForm (hab : a < b) (α β : ℝ) (R : ℝ) :
    ∃ c₀ > 0, ∀ q : IntervalL2 a b, ‖q‖ ≤ R →
      IsCoercive (slBilinForm hab α β q + c₀ • l2InnerForm hab α β) ∧
      ∀ u : EnergySpace hab α β,
        (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ slBilinForm hab α β q u u + c₀ * ‖energyValL hab α β u‖ ^ 2 :=
  ⟨coerciveShift a b α β R, coerciveShift_pos hab α β R, fun q hq ↦
    ⟨isCoercive_slBilinForm_add_coerciveShift hab α β q hq,
      half_norm_sq_le_slBilinForm_add_coerciveShift hab α β q hq⟩⟩

end BilinearFormSection

/-! ### 4. Spectral Sequence, Courant–Fischer Min-Max, and `L²`-Continuity -/

section SpectralSequenceSection

variable {a b : ℝ}

/-- Bundled compact coercive spectral resolution for `(slBilinForm hab α β q, energyValL hab α β)`.
-/
def spectralData (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) :
    Σ' (basis : HilbertBasis ℕ ℝ (IntervalL2 a b)) (kappa : ℕ → ℝ)
      (u : ℕ → EnergySpace hab α β),
      (∀ n, 0 < kappa n) ∧ Monotone kappa ∧ Tendsto kappa atTop atTop ∧
      (∀ n, energyValL hab α β (u n) = basis n) ∧
      (∀ (n : ℕ) (v : EnergySpace hab α β),
        (slBilinForm hab α β q + coerciveShift a b α β ‖q‖ • l2InnerForm hab α β) (u n) v =
          kappa n * ⟪energyValL hab α β (u n), energyValL hab α β v⟫_ℝ) := by
  classical
  have hex := IsCoercive.exists_hilbertBasis_nat_monotone
    (isCoercive_slBilinForm_add_coerciveShift hab α β q le_rfl)
    (isCompactOperator_energyValL hab α β) (denseRange_energyValL hab α β)
    (fun x y ↦ by
      simp only [add_apply, smul_apply, smul_eq_mul, l2InnerForm_apply]
      rw [slBilinForm_symm hab α β q x y, real_inner_comm])
    (not_finiteDimensional_intervalL2 hab)
  exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
    hex.choose_spec.choose_spec.choose_spec.2.2.1, hex.choose_spec.choose_spec.choose_spec.1,
    hex.choose_spec.choose_spec.choose_spec.2.1,
    hex.choose_spec.choose_spec.choose_spec.2.2.2.1,
    hex.choose_spec.choose_spec.choose_spec.2.2.2.2.1⟩

/-- The `0`-indexed nondecreasing sequence of Sturm–Liouville eigenvalues `λ_0(q) ≤ λ_1(q) ≤ ⋯`.
-/
def eigval (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) : ℝ :=
  (spectralData hab α β q).2.1 n - coerciveShift a b α β ‖q‖

/-- The `0`-indexed sequence of Sturm–Liouville eigenfunctions `φ_n(q) ∈ V_{α,β}(a, b)`. -/
def eigvec (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) : ℕ → EnergySpace hab α β :=
  (spectralData hab α β q).2.2.1

/-- The `0`-indexed orthonormal Hilbert basis of `L²(a, b)` of Sturm–Liouville eigenfunctions. -/
def eigenBasis (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) :
    HilbertBasis ℕ ℝ (IntervalL2 a b) :=
  (spectralData hab α β q).1

@[simp, grind =]
theorem eigenBasis_apply (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    eigenBasis hab α β q n = energyValL hab α β (eigvec hab α β q n) :=
  ((spectralData hab α β q).2.2.2.2.2.2.1 n).symm

/-- Monotonicity `λ_0(q) ≤ λ_1(q) ≤ ⋯` of Sturm–Liouville eigenvalues. -/
theorem monotone_eigval (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) :
    Monotone (eigval hab α β q) :=
  fun _ _ hij ↦ sub_le_sub_right ((spectralData hab α β q).2.2.2.2.1 hij) _

/-- Divergence `λ_n(q) → +∞` as `n → ∞`. -/
theorem tendsto_eigval_atTop (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) :
    Filter.Tendsto (eigval hab α β q) Filter.atTop Filter.atTop :=
  (spectralData hab α β q).2.2.2.2.2.1.atTop_add tendsto_const_nhds

/-- Weak eigenvalue equation `B_q(φ_n(q), v) = λ_n(q) ⟪φ_n(q), v⟫_{L²}` for all
`v ∈ V_{α,β}(a, b)`. -/
theorem slBilinForm_eigvec (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ)
    (v : EnergySpace hab α β) :
    slBilinForm hab α β q (eigvec hab α β q n) v = eigval hab α β q n *
      ⟪energyValL hab α β (eigvec hab α β q n), energyValL hab α β v⟫_ℝ := by
  have h := (spectralData hab α β q).2.2.2.2.2.2.2 n v
  simp only [add_apply, smul_apply, smul_eq_mul, l2InnerForm_apply, energyValL_apply] at h
  simp only [eigval, eigvec, energyValL_apply]; linarith

/-- Uniform lower bound `-coerciveShift a b α β R ≤ eigval hab α β q 0` whenever `‖q‖ ≤ R`. -/
theorem neg_coerciveShift_le_eigval_zero (hab : a < b) (α β : ℝ) {R : ℝ}
    (q : IntervalL2 a b) (hq : ‖q‖ ≤ R) :
    -coerciveShift a b α β R ≤ eigval hab α β q 0 := by
  have hnorm : ‖energyValL hab α β (eigvec hab α β q 0)‖ = 1 := by
    rw [← eigenBasis_apply]; exact (eigenBasis hab α β q).orthonormal.1 0
  have heig := slBilinForm_eigvec hab α β q 0 (eigvec hab α β q 0)
  rw [real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one] at heig
  have hcoerc := half_norm_sq_le_slBilinForm_add_coerciveShift hab α β q hq (eigvec hab α β q 0)
  rw [heig, hnorm, one_pow, mul_one] at hcoerc
  linarith [sq_nonneg ‖eigvec hab α β q 0‖]

private lemma orthonormal_inner_eq_ite {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : ι → H} (hb : Orthonormal ℝ b)
    (i j : ι) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [hb.1 i]
  · simp [h, hb.2 h]

private lemma eigval_mul_norm_sq_le_slBilinForm_of_ortho (hab : a < b) (α β : ℝ)
    (q : IntervalL2 a b) (k : ℕ) (v : EnergySpace hab α β)
    (hortho : ∀ i < k, ⟪eigenBasis hab α β q i, energyValL hab α β v⟫_ℝ = 0) :
    eigval hab α β q k * ‖energyValL hab α β v‖ ^ 2 ≤ slBilinForm hab α β q v v := by
  set c₀ : ℝ := coerciveShift a b α β ‖q‖
  set B₀ := slBilinForm hab α β q + c₀ • l2InnerForm hab α β
  set κ : ℕ → ℝ := fun j ↦ eigval hab α β q j + c₀
  have hB₀_coerc : IsCoercive B₀ := isCoercive_slBilinForm_add_coerciveShift hab α β q le_rfl
  have hB₀_symm : ∀ x y : EnergySpace hab α β, B₀ x y = B₀ y x := fun x y ↦ by
    simp only [B₀, add_apply, smul_apply, smul_eq_mul, l2InnerForm_apply]
    rw [slBilinForm_symm hab α β q x y, real_inner_comm]
  have hB₀_eig : ∀ j (w : EnergySpace hab α β), B₀ (eigvec hab α β q j) w =
      κ j * ⟪energyValL hab α β (eigvec hab α β q j), energyValL hab α β w⟫_ℝ := fun j w ↦ by
    simp only [B₀, κ, add_apply, smul_apply, smul_eq_mul, l2InnerForm_apply, energyValL_apply]
    rw [slBilinForm_eigvec hab α β q j w]; simp only [energyValL_apply]; ring
  let c : ℕ → ℝ := fun j ↦ (eigenBasis hab α β q).repr (energyValL hab α β v) j
  have hc_eq (j : ℕ) : c j = ⟪eigenBasis hab α β q j, energyValL hab α β v⟫_ℝ :=
    (eigenBasis hab α β q).repr_apply_apply (energyValL hab α β v) j
  have hgram (N : ℕ) : ∑ j ∈ Finset.range N, κ j * (c j) ^ 2 ≤ B₀ v v := by
    let sN : EnergySpace hab α β := ∑ j ∈ Finset.range N, c j • eigvec hab α β q j
    have hae (i j : ℕ) :
        B₀ (eigvec hab α β q i) (eigvec hab α β q j) = if i = j then κ i else 0 := by
      rw [hB₀_eig i (eigvec hab α β q j), ← eigenBasis_apply, ← eigenBasis_apply,
        orthonormal_inner_eq_ite (eigenBasis hab α β q).orthonormal i j]; split_ifs <;> ring
    have hsNv : B₀ sN v = ∑ j ∈ Finset.range N, κ j * (c j) ^ 2 := by
      simp only [sN, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hB₀_eig,
        ← eigenBasis_apply, ← hc_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsNsN : B₀ sN sN = ∑ j ∈ Finset.range N, κ j * (c j) ^ 2 := by
      simp only [sN, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hae]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj]) (fun h ↦ (h hj).elim)]
      simp only [↓reduceIte]; ring
    have hexp : B₀ (v - sN) (v - sN) = B₀ v v - ∑ j ∈ Finset.range N, κ j * (c j) ^ 2 := by
      simp only [map_sub, sub_apply, hsNv, hB₀_symm v sN, hsNsN]; ring
    linarith [hB₀_coerc.apply_self_nonneg (v - sN)]
  have hκ_mono : Monotone κ := fun _ _ hij ↦ add_le_add (monotone_eigval hab α β q hij) le_rfl
  have hpartial (N : ℕ) : κ k * ∑ j ∈ Finset.range N, (c j) ^ 2 ≤ B₀ v v := by
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hgram N)
    by_cases hjk : j < k
    · rw [hc_eq, hortho j hjk]; simp
    · exact mul_le_mul_of_nonneg_right (hκ_mono (not_lt.mp hjk)) (sq_nonneg _)
  have hparseval : HasSum (fun j : ℕ ↦ (c j) ^ 2) (‖energyValL hab α β v‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      ((eigenBasis hab α β q).repr (energyValL hab α β v))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, (eigenBasis hab α β q).repr.norm_map] at h
    exact h.congr_fun fun j ↦ by simp [c, Real.norm_eq_abs, sq_abs]
  have hlim := le_of_tendsto (hparseval.tendsto_sum_nat.const_mul (κ k))
    (Eventually.of_forall hpartial)
  simp only [B₀, κ, add_apply, smul_apply, smul_eq_mul, l2InnerForm_apply,
    real_inner_self_eq_norm_sq, energyValL_apply] at hlim
  rw [energyValL_apply]; linarith

/-- **Courant–Fischer min-max characterization** of Sturm–Liouville eigenvalues on
`EnergySpace hab α β`. -/
theorem courantFischer_slBilinForm (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (n : ℕ) :
    LinearMap.BilinForm.courantFischer (slBilinForm hab α β q).toBilinForm
      (l2InnerForm hab α β).toBilinForm ⊤ n = eigval hab α β q n := by
  refine LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal
    (l2InnerForm_isPosDefOn_top hab α β) (e := fun i : Fin (n + 1) ↦ eigvec hab α β q i.val)
    (μ := fun i : Fin (n + 1) ↦ eigval hab α β q i.val)
    (fun _ _ hij ↦ monotone_eigval hab α β q hij)
    (fun i ↦ ⟨trivial, fun v _ ↦ by
      simp only [ContinuousLinearMap.toBilinForm_apply, l2InnerForm_apply, ← energyValL_apply]
      exact slBilinForm_eigvec hab α β q i.val v⟩)
    (fun i j ↦ by
      simp only [ContinuousLinearMap.toBilinForm_apply, l2InnerForm_apply, ← energyValL_apply,
        ← eigenBasis_apply]
      simpa [Fin.ext_iff] using
        orthonormal_inner_eq_ite (eigenBasis hab α β q).orthonormal i.val j.val)
    (fun v _ hv ↦ ?_)
  simp only [ContinuousLinearMap.toBilinForm_apply, l2InnerForm_apply, real_inner_self_eq_norm_sq,
    ← energyValL_apply]
  exact eigval_mul_norm_sq_le_slBilinForm_of_ortho hab α β q n v fun i hi ↦ by
    simpa only [ContinuousLinearMap.toBilinForm_apply, l2InnerForm_apply, ← energyValL_apply,
      ← eigenBasis_apply, Fin.val_castSucc] using hv ⟨i, hi⟩

private lemma exists_ne_zero_span_eigvec_ortho (hab : a < b) (α β : ℝ)
    (q₁ q₂ : IntervalL2 a b) (n : ℕ) :
    ∃ v : EnergySpace hab α β, 0 < ‖energyValL hab α β v‖ ^ 2 ∧
      slBilinForm hab α β q₁ v v ≤ eigval hab α β q₁ n * ‖energyValL hab α β v‖ ^ 2 ∧
      eigval hab α β q₂ n * ‖energyValL hab α β v‖ ^ 2 ≤ slBilinForm hab α β q₂ v v := by
  let B := (l2InnerForm hab α β).toBilinForm
  let e₁ : Fin (n + 1) → EnergySpace hab α β := fun i ↦ eigvec hab α β q₁ i.val
  have hortho₁ : ∀ i j : Fin (n + 1), B (e₁ i) (e₁ j) = if i = j then 1 else 0 := fun i j ↦ by
    simp only [B, e₁, ContinuousLinearMap.toBilinForm_apply, l2InnerForm_apply, ← energyValL_apply,
      ← eigenBasis_apply]
    simpa [Fin.ext_iff] using
      orthonormal_inner_eq_ite (eigenBasis hab α β q₁).orthonormal i.val j.val
  have he₁ : ∀ i : Fin (n + 1),
      e₁ i ∈ (slBilinForm hab α β q₁).toBilinForm.genEigenspace B ⊤ (eigval hab α β q₁ i.val) :=
    fun i ↦ ⟨trivial, fun v _ ↦ by
      simp only [B, e₁, ContinuousLinearMap.toBilinForm_apply, l2InnerForm_apply,
        ← energyValL_apply]
      exact slBilinForm_eigvec hab α β q₁ i.val v⟩
  let W₁ : Submodule ℝ (EnergySpace hab α β) := Submodule.span ℝ (Set.range e₁)
  have hDim : Module.finrank ℝ W₁ = n + 1 := by
    rw [finrank_span_eq_card (LinearMap.BilinForm.linearIndependent_of_b_orthonormal B hortho₁),
      Fintype.card_fin]
  obtain ⟨v, hvW, hvne, hvOrtho⟩ := LinearMap.BilinForm.exists_nonzero_ortho_of_lt_finrank B
    (by omega : n < Module.finrank ℝ W₁) (fun i : Fin n ↦ eigvec hab α β q₂ i.val)
  have hpos : 0 < ‖energyValL hab α β v‖ ^ 2 := by
    have h := l2InnerForm_isPosDefOn_top hab α β v trivial hvne
    simpa only [ContinuousLinearMap.toBilinForm_apply, l2InnerForm_apply,
      real_inner_self_eq_norm_sq, ← energyValL_apply] using h
  refine ⟨v, hpos, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hvW
    have ha := LinearMap.BilinForm.apply_sum_smul_of_b_orthonormal_eigenvecs he₁ hortho₁ c
    have hb := LinearMap.BilinForm.b_apply_sum_smul_of_b_orthonormal hortho₁ c
    simp only [B, ContinuousLinearMap.toBilinForm_apply, l2InnerForm_apply,
      real_inner_self_eq_norm_sq, ← energyValL_apply] at ha hb
    rw [ha, hb, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := mul_le_mul_of_nonneg_left
      (monotone_eigval hab α β q₁ (Nat.le_of_lt_succ i.isLt)) (sq_nonneg (c i))
    linarith
  · exact eigval_mul_norm_sq_le_slBilinForm_of_ortho hab α β q₂ n v fun i hi ↦ by
      simpa only [B, ContinuousLinearMap.toBilinForm_apply, l2InnerForm_apply, ← energyValL_apply,
        ← eigenBasis_apply] using hvOrtho ⟨i, hi⟩

private lemma bddBelow_slBilinForm_courantFischerSet (hab : a < b) (α β : ℝ)
    (q : IntervalL2 a b) (n : ℕ) :
    BddBelow ((slBilinForm hab α β q).toBilinForm.courantFischerSet
      (l2InnerForm hab α β).toBilinForm ⊤ n) := by
  refine ⟨-coerciveShift a b α β ‖q‖, ?_⟩
  rintro r ⟨W, ⟨_, hFinW, hDimW⟩, rfl⟩
  obtain ⟨v, hvW, hvne⟩ := LinearMap.BilinForm.exists_ne_zero_of_finrank_pos
    (by rw [hDimW]; exact Nat.succ_pos n : 0 < Module.finrank ℝ W)
  have hray : -coerciveShift a b α β ‖q‖ ≤
      (slBilinForm hab α β q).toBilinForm.rayleighQuotient (l2InnerForm hab α β).toBilinForm v := by
    rw [LinearMap.BilinForm.le_rayleighQuotient_iff
      (l2InnerForm_isPosDefOn_top hab α β v trivial hvne)]
    have hc := half_norm_sq_le_slBilinForm_add_coerciveShift hab α β q le_rfl v
    simp only [ContinuousLinearMap.toBilinForm_apply, l2InnerForm_apply,
      real_inner_self_eq_norm_sq, ← energyValL_apply]
    linarith [sq_nonneg ‖v‖]
  have := hFinW
  exact hray.trans (le_csSup
    (LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite
      ((l2InnerForm_isPosDefOn_top hab α β).mono le_top))
    ⟨v, ⟨hvW, hvne⟩, rfl⟩)

/-- **Continuity of eigenvalues on `L²(a, b)`**: for every `n ≥ 0`, the map
`q ↦ eigval hab α β q n : L²(a, b) → ℝ` is continuous. -/
theorem continuous_eigval (hab : a < b) (α β : ℝ) (n : ℕ) :
    Continuous (fun q : IntervalL2 a b ↦ eigval hab α β q n) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  let R : ℝ := ‖q₀‖ + 1
  let c₀ : ℝ := coerciveShift a b α β R
  let K : ℝ := Real.sqrt (b - a) * max 1 ((b - a)⁻¹ + 1)
  have hK_nn : 0 ≤ K := by positivity
  have hcoerc₀ := half_norm_sq_le_slBilinForm_add_coerciveShift hab α β q₀ (by linarith : ‖q₀‖ ≤ R)
  let δ : IntervalL2 a b → ℝ := fun q ↦ 2 * K * ‖q - q₀‖
  have hdiff : ∀ (q : IntervalL2 a b) (u : EnergySpace hab α β),
      |slBilinForm hab α β q u u - slBilinForm hab α β q₀ u u| ≤
        δ q * (slBilinForm hab α β q₀ u u + c₀ * ‖energyValL hab α β u‖ ^ 2) := fun q u ↦ by
    set ru : ℝ → ℝ := fun x ↦
      TauCeti.W1p.intervalRepresentativeL hab (u : IntervalH1 a b) (projIcc a b hab.le x)
    have hsub_eq : slBilinForm hab α β q u u - slBilinForm hab α β q₀ u u =
        ∫ x in Set.Ioo a b, (q x - q₀ x) * ru x ^ 2 := by
      rw [slBilinForm_apply, slBilinForm_apply, add_sub_add_left_eq_sub,
        ← MeasureTheory.integral_sub (integrable_potential_prod hab q u.val u.val)
          (integrable_potential_prod hab q₀ u.val u.val)]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hag_u : ∀ x : Set.Icc a b,
        (TauCeti.W1p.intervalRepresentativeL hab (u : IntervalH1 a b) x) ^ 2 ≤
          max 1 ((b - a)⁻¹ + 1) * ‖u‖ ^ 2 := fun x ↦ by
      have h1 := sq_intervalRepresentativeL_le_eps hab (u : IntervalH1 a b) one_pos x
      have hnorm_u := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : IntervalH1 a b)
      have hm1 : 1 ≤ max 1 ((b - a)⁻¹ + 1) := le_max_left _ _
      have hm2 : (b - a)⁻¹ + 1 ≤ max 1 ((b - a)⁻¹ + 1) := le_max_right _ _
      calc _ ≤ 1 * ‖TauCeti.W1p.gradient (u : IntervalH1 a b)‖ ^ 2 + ((b - a)⁻¹ + 1⁻¹) *
            ‖TauCeti.W1p.value (u : IntervalH1 a b)‖ ^ 2 := h1
        _ ≤ max 1 ((b - a)⁻¹ + 1) * ‖TauCeti.W1p.gradient (u : IntervalH1 a b)‖ ^ 2 +
            max 1 ((b - a)⁻¹ + 1) * ‖TauCeti.W1p.value (u : IntervalH1 a b)‖ ^ 2 := by
          rw [inv_one]; gcongr
        _ = max 1 ((b - a)⁻¹ + 1) * ‖u‖ ^ 2 := by
          change _ = _ * ‖(u : IntervalH1 a b)‖ ^ 2; rw [hnorm_u]; ring
    have hmono : ∫ x in Set.Ioo a b, |(q x - q₀ x) * ru x ^ 2| ≤
        (max 1 ((b - a)⁻¹ + 1) * ‖u‖ ^ 2) * ∫ x in Set.Ioo a b, |(q - q₀) x| := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono_ae (((integrable_potential_prod hab q u.val u.val).sub
        (integrable_potential_prod hab q₀ u.val u.val)).abs.congr (Eventually.of_forall fun _ ↦ by
          dsimp only [Pi.sub_apply]
          rw [show q _ * ru _ * ru _ - q₀ _ * ru _ * ru _ = (q _ - q₀ _) * ru _ ^ 2 by ring]))
        (((MeasureTheory.Lp.memLp (q - q₀)).integrable one_le_two).abs.const_mul
          (max 1 ((b - a)⁻¹ + 1) * ‖u‖ ^ 2)) ?_
      filter_upwards [MeasureTheory.Lp.coeFn_sub q q₀] with x hx
      rw [hx, Pi.sub_apply, abs_mul, abs_sq, mul_comm]
      exact mul_le_mul_of_nonneg_right (hag_u (projIcc a b hab.le x)) (abs_nonneg _)
    calc |slBilinForm hab α β q u u - slBilinForm hab α β q₀ u u|
        = |∫ x in Set.Ioo a b, (q x - q₀ x) * ru x ^ 2| := by rw [hsub_eq]
      _ ≤ ∫ x in Set.Ioo a b, |(q x - q₀ x) * ru x ^ 2| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ max 1 ((b - a)⁻¹ + 1) * ‖u‖ ^ 2 * ∫ x in Set.Ioo a b, |(q - q₀) x| := hmono
      _ ≤ max 1 ((b - a)⁻¹ + 1) * ‖u‖ ^ 2 * (Real.sqrt (b - a) * ‖q - q₀‖) :=
          mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_mul_norm hab (q - q₀)) (by positivity)
      _ = K * ‖q - q₀‖ * ‖u‖ ^ 2 := by dsimp only [K]; ring
      _ ≤ K * ‖q - q₀‖ *
            (2 * (slBilinForm hab α β q₀ u u + c₀ * ‖energyValL hab α β u‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith [hcoerc₀ u]) (by positivity)
      _ = δ q * (slBilinForm hab α β q₀ u u + c₀ * ‖energyValL hab α β u‖ ^ 2) := by
          dsimp only [δ]; ring
  have hδ_lim : Filter.Tendsto δ (𝓝 q₀) (𝓝 0) := by
    simpa [δ] using (tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id).const_mul (2 * K)
  have hupper : ∀ q : IntervalL2 a b,
      eigval hab α β q n + c₀ ≤ (1 + δ q) * (eigval hab α β q₀ n + c₀) := fun q ↦ by
    obtain ⟨v, hpos, hv₀, hv⟩ := exists_ne_zero_span_eigvec_ortho hab α β q₀ q n
    have hdv := (abs_le.mp (hdiff q v)).2
    have h2 := mul_le_mul_of_nonneg_left (by linarith :
      slBilinForm hab α β q₀ v v + c₀ * ‖energyValL hab α β v‖ ^ 2 ≤
        (eigval hab α β q₀ n + c₀) * ‖energyValL hab α β v‖ ^ 2)
      (by dsimp only [δ]; positivity : 0 ≤ 1 + δ q)
    exact le_of_mul_le_mul_right (by linarith) hpos
  have hlower : ∀ᶠ q in 𝓝 q₀,
      (1 - δ q) * (eigval hab α β q₀ n + c₀) ≤ eigval hab α β q n + c₀ := by
    filter_upwards [hδ_lim.eventually (Iic_mem_nhds zero_lt_one)] with q hδq
    obtain ⟨w, hpos, hw, hw₀⟩ := exists_ne_zero_span_eigvec_ortho hab α β q q₀ n
    have hdw := (abs_le.mp (hdiff q w)).1
    have h2 := mul_le_mul_of_nonneg_left (by linarith :
      (eigval hab α β q₀ n + c₀) * ‖energyValL hab α β w‖ ^ 2 ≤
        slBilinForm hab α β q₀ w w + c₀ * ‖energyValL hab α β w‖ ^ 2) (sub_nonneg.mpr hδq)
    exact le_of_mul_le_mul_right (by linarith) hpos
  have hlim_shift : Filter.Tendsto (fun q ↦ eigval hab α β q n + c₀)
      (𝓝 q₀) (𝓝 (eigval hab α β q₀ n + c₀)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_lim).mul_const _)
      (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hδ_lim).mul_const _)
      hlower (Eventually.of_forall hupper)
  change Filter.Tendsto (fun q ↦ eigval hab α β q n) (𝓝 q₀) (𝓝 (eigval hab α β q₀ n))
  simpa [add_sub_cancel_right] using hlim_shift.sub (tendsto_const_nhds (x := c₀))

/-- **Constant-potential eigenvalue shift**: adding a constant potential `c` on `(a, b)` shifts
every Sturm–Liouville eigenvalue by `+ c`. -/
theorem eigval_add_const (hab : a < b) (α β : ℝ) (q : IntervalL2 a b) (c : ℝ) (n : ℕ) :
    eigval hab α β
      (q + MeasureTheory.Lp.const 2 (MeasureTheory.volume.restrict (Set.Ioo a b)) c) n =
      eigval hab α β q n + c := by
  let q_c : IntervalL2 a b :=
    MeasureTheory.Lp.const 2 (MeasureTheory.volume.restrict (Set.Ioo a b)) c
  have hquad : ∀ u : EnergySpace hab α β,
      slBilinForm hab α β (q + q_c) u u =
        slBilinForm hab α β q u u + c * ‖energyValL hab α β u‖ ^ 2 := fun u ↦ by
    set ru : ℝ → ℝ := fun x ↦
      TauCeti.W1p.intervalRepresentativeL hab (u : IntervalH1 a b) (projIcc a b hab.le x)
    have hint_c : Integrable (fun x ↦ c * (ru x * ru x))
        (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
      (((MeasureTheory.Lp.memLp (TauCeti.W1p.value (u : IntervalH1 a b))).integrable_mul
          (MeasureTheory.Lp.memLp (TauCeti.W1p.value (u : IntervalH1 a b)))).congr
        ((TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (u : IntervalH1 a b)).mono
          fun _ hx ↦ by dsimp only [ru, Pi.mul_apply] at hx ⊢; rw [hx])).const_mul c
    have hcongr : (∫ x in Set.Ioo a b, (q + q_c) x * ru x * ru x) =
        ∫ x in Set.Ioo a b, (q x * ru x * ru x + c * (ru x * ru x)) :=
      MeasureTheory.integral_congr_ae (by
        filter_upwards [MeasureTheory.Lp.coeFn_add q q_c,
          MeasureTheory.Lp.coeFn_const 2 (MeasureTheory.volume.restrict (Set.Ioo a b)) c]
          with _ hadd hc
        rw [hadd, Pi.add_apply, hc, Function.const_apply]; ring)
    have hnorm : ∫ x in Set.Ioo a b, ru x * ru x = ‖energyValL hab α β u‖ ^ 2 := by
      rw [energyValL_apply, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq (u : IntervalH1 a b)]
      exact MeasureTheory.integral_congr_ae
        ((TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (u : IntervalH1 a b)).mono
          fun _ hu ↦ by dsimp only [ru]; rw [hu, sq])
    rw [slBilinForm_apply, slBilinForm_apply, hcongr,
      MeasureTheory.integral_add (integrable_potential_prod hab q u.val u.val) hint_c,
      MeasureTheory.integral_const_mul, hnorm]; ring
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hpos, hvq, hvc⟩ := exists_ne_zero_span_eigvec_ortho hab α β q (q + q_c) n
    exact le_of_mul_le_mul_right (by rw [add_mul]; linarith [hquad v]) hpos
  · obtain ⟨w, hpos, hwc, hwq⟩ := exists_ne_zero_span_eigvec_ortho hab α β (q + q_c) q n
    exact le_of_mul_le_mul_right (by rw [add_mul]; linarith [hquad w]) hpos

end SpectralSequenceSection

/-! ### 5. `W^{2,2}(a, b)` Regularity and Uniform Eigenfunction Bound -/

section RegularitySection

variable {a b : ℝ}

private lemma ibp_boundary_pairing (hab : a < b) (α β : ℝ) (q f : IntervalL2 a b)
    (u : EnergySpace hab α β)
    (hu : ∀ v : EnergySpace hab α β,
      slBilinForm hab α β q u v = ⟪f, energyValL hab α β v⟫_ℝ)
    (w : TauCeti.Wkp MeasureTheory.volume (IntervalDomain a b) 2 2)
    (hw_lo : TauCeti.Wkp.lowerOrder 1 w = (u : IntervalH1 a b))
    (hw_pde : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo a b),
      -(TauCeti.Wkp.iteratedGradient 1 w x 1) + q x * TauCeti.Wkp.value 2 w x = f x)
    (v : EnergySpace hab α β) :
    TauCeti.Wkp.derivIntervalRepresentativeL hab w ⟨b, right_mem_Icc.2 hab.le⟩ *
      energyRepL hab α β v ⟨b, right_mem_Icc.2 hab.le⟩ -
    TauCeti.Wkp.derivIntervalRepresentativeL hab w ⟨a, left_mem_Icc.2 hab.le⟩ *
      energyRepL hab α β v ⟨a, left_mem_Icc.2 hab.le⟩ +
    boundaryPairing hab α β u v = 0 := by
  let dw : IntervalH1 a b := TauCeti.Wkp.derivW1pL a b 2 w
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab dw
    (v : IntervalH1 a b)
  have hL : ∫ t in a..b, TauCeti.W1p.intervalRepresentativeL hab dw (projIcc a b hab.le t) *
        TauCeti.W1p.gradient (v : IntervalH1 a b) t =
      ∫ x in Set.Ioo a b, TauCeti.W1p.gradient (u : IntervalH1 a b) x *
        TauCeti.W1p.gradient (v : IntervalH1 a b) x := by
    rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_congr_ae
      ((TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab w).mono fun _ ht ↦ by
        dsimp only at ht ⊢
        rw [← TauCeti.Wkp.derivIntervalRepresentativeL_def hab w, ← ht, hw_lo])
  have hR : ∫ t in a..b, TauCeti.W1p.gradient dw t *
        TauCeti.W1p.intervalRepresentativeL hab (v : IntervalH1 a b) (projIcc a b hab.le t) =
      ∫ x in Set.Ioo a b,
        TauCeti.Wkp.iteratedGradient 1 w x 1 * TauCeti.W1p.value (v : IntervalH1 a b) x := by
    rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae w,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (v : IntervalH1 a b)] with _ ht1 ht2
    rw [ht1, ht2]
  have htr_dw : TauCeti.W1p.intervalTraceL hab dw =
      (TauCeti.Wkp.derivIntervalRepresentativeL hab w ⟨a, left_mem_Icc.2 hab.le⟩,
       TauCeti.Wkp.derivIntervalRepresentativeL hab w ⟨b, right_mem_Icc.2 hab.le⟩) := by
    rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.Wkp.derivIntervalRepresentativeL_def]
  have htr_v : TauCeti.W1p.intervalTraceL hab (v : IntervalH1 a b) =
      (energyRepL hab α β v ⟨a, left_mem_Icc.2 hab.le⟩,
       energyRepL hab α β v ⟨b, right_mem_Icc.2 hab.le⟩) := by
    rw [TauCeti.W1p.intervalTraceL_apply, energyRepL_apply]
  have hvol : -(∫ x in Set.Ioo a b,
      TauCeti.Wkp.iteratedGradient 1 w x 1 * TauCeti.W1p.value (v : IntervalH1 a b) x) +
      (∫ x in Set.Ioo a b, q x * TauCeti.W1p.value (u : IntervalH1 a b) x *
        TauCeti.W1p.value (v : IntervalH1 a b) x) = ⟪f, energyValL hab α β v⟫_ℝ := by
    have hi_sec_neg : Integrable (fun x ↦ -(TauCeti.Wkp.iteratedGradient 1 w x 1 *
          TauCeti.W1p.value (v : IntervalH1 a b) x))
        (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
      (((MeasureTheory.Lp.memLp (TauCeti.W1p.gradient dw)).integrable_mul
        (MeasureTheory.Lp.memLp (TauCeti.W1p.value (v : IntervalH1 a b)))).congr
        ((TauCeti.Wkp.gradient_derivW1pL_ae w).mono fun _ hx ↦ by
          dsimp only [Pi.mul_apply]; rw [hx])).neg
    have hi_q : Integrable (fun x ↦ q x * TauCeti.W1p.value (u : IntervalH1 a b) x *
          TauCeti.W1p.value (v : IntervalH1 a b) x)
        (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
      (integrable_potential_prod hab q u.val (v : IntervalH1 a b)).congr (by
        filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u.val,
          TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (v : IntervalH1 a b)] with _ hu1 hv1
        rw [hu1, hv1])
    have hf_eq : ⟪f, energyValL hab α β v⟫_ℝ =
        ∫ x in Set.Ioo a b, f x * TauCeti.W1p.value (v : IntervalH1 a b) x := by
      rw [MeasureTheory.L2.inner_def]
      exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [energyValL_apply, RCLike.inner_apply, RCLike.conj_to_real, mul_comm])
    rw [← MeasureTheory.integral_neg, ← MeasureTheory.integral_add hi_sec_neg hi_q, hf_eq]
    refine MeasureTheory.integral_congr_ae (hw_pde.mono fun x hpde ↦ ?_)
    have hvu : TauCeti.Wkp.value 2 w x = TauCeti.W1p.value (u : IntervalH1 a b) x := by
      rw [← TauCeti.Wkp.value_lowerOrder_one, hw_lo]
    dsimp only; rw [hvu] at hpde; rw [← hpde]; ring
  have hweak := hu v; rw [slBilinForm_apply_eq_integral_value] at hweak
  rw [hL, hR, htr_dw, htr_v] at hibp; dsimp only at hibp; linarith [hibp, hvol, hweak]

private lemma mul_cos_add_mul_sin_eq_zero {u_pt w'_pt θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (hdiv : w'_pt + (Real.cos θ / Real.sin θ) * u_pt = 0) :
    u_pt * Real.cos θ + w'_pt * Real.sin θ = 0 := by
  calc u_pt * Real.cos θ + w'_pt * Real.sin θ
      = (w'_pt + (Real.cos θ / Real.sin θ) * u_pt) * Real.sin θ := by field_simp [hsin]; ring
    _ = 0 := by rw [hdiv, zero_mul]

/-- **Elliptic `W^{2,2}(a, b)` regularity and classical separated boundary conditions**: if
`u ∈ V_{α,β}(a, b)` solves `B_q(u, v) = ⟪f, v⟫_{L²(a, b)}` for all `v ∈ V_{α,β}(a, b)`, then
`u` lifts to `w ∈ W^{2,2}(a, b)` solving `-w'' + q w = f` almost everywhere on `(a, b)` and
satisfying `w(a) cos α + w'(a) sin α = 0` and `w(b) cos β + w'(b) sin β = 0`. -/
theorem exists_wkp_two_of_slBilinForm_eq (hab : a < b) (α β : ℝ) (q f : IntervalL2 a b)
    (u : EnergySpace hab α β)
    (hu : ∀ v : EnergySpace hab α β,
      slBilinForm hab α β q u v = ⟪f, energyValL hab α β v⟫_ℝ) :
    ∃ w : TauCeti.Wkp MeasureTheory.volume (IntervalDomain a b) 2 2,
      TauCeti.Wkp.lowerOrder 1 w = (u : IntervalH1 a b) ∧
      (∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo a b),
        -(TauCeti.Wkp.iteratedGradient 1 w x 1) + q x * TauCeti.Wkp.value 2 w x = f x) ∧
      energyRepL hab α β u ⟨a, left_mem_Icc.2 hab.le⟩ * Real.cos α +
        TauCeti.Wkp.derivIntervalRepresentativeL hab w ⟨a, left_mem_Icc.2 hab.le⟩ *
          Real.sin α = 0 ∧
      energyRepL hab α β u ⟨b, right_mem_Icc.2 hab.le⟩ * Real.cos β +
        TauCeti.Wkp.derivIntervalRepresentativeL hab w ⟨b, right_mem_Icc.2 hab.le⟩ *
          Real.sin β = 0 := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (IntervalDomain a b : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  let u₁ : IntervalH1 a b := (u : IntervalH1 a b)
  let rep_u : ℝ → ℝ :=
    fun x ↦ TauCeti.W1p.intervalRepresentativeL hab u₁ (projIcc a b hab.le x)
  let rhs : ℝ → ℝ := fun x ↦ q x * rep_u x - f x
  have hrep_cont : Continuous rep_u :=
    (TauCeti.W1p.intervalRepresentativeL hab u₁).continuous.comp continuous_projIcc
  have hq_rep_memLp : MemLp (fun x ↦ q x * rep_u x) 2
      (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
    (MeasureTheory.Lp.memLp q).of_le_mul (c := ‖TauCeti.W1p.intervalRepresentativeL hab u₁‖)
      ((MeasureTheory.Lp.aestronglyMeasurable q).mul hrep_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((TauCeti.W1p.intervalRepresentativeL hab u₁).norm_coe_le_norm _) (abs_nonneg _))
  have hrhs_memLp : MemLp rhs 2 (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
    hq_rep_memLp.sub (MeasureTheory.Lp.memLp f)
  have hd₁ : TauCeti.HasWeakLineDerivOn MeasureTheory.volume (IntervalDomain a b)
      (TauCeti.W1p.value u₁) (TauCeti.W1p.gradient u₁) 1 := by
    simpa using (TauCeti.W1p.hasWeakFDerivOn u₁).hasWeakLineDerivOn (1 : ℝ)
  have hd₂ : TauCeti.HasWeakLineDerivOn MeasureTheory.volume (IntervalDomain a b)
      (TauCeti.W1p.gradient u₁) rhs 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, MeasureTheory.IntegrableOn.locallyIntegrableOn
        ((MeasureTheory.Lp.memLp (TauCeti.W1p.gradient u₁)).integrable one_le_two),
      MeasureTheory.IntegrableOn.locallyIntegrableOn (hrhs_memLp.integrable one_le_two),
      fun φ ↦ ?_⟩
    have hφ_mem0 := TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule
      (mu := MeasureTheory.volume) (Omega := IntervalDomain a b) (p := 2) φ
    let v : EnergySpace hab α β := ⟨TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume
      (IntervalDomain a b) 2 φ, w1p0Submodule_le_energySubmodule hab α β hφ_mem0⟩
    have htest := hu v
    have htr0 := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab hφ_mem0
    rw [TauCeti.W1p.intervalTraceL_apply] at htr0
    have hgrad_ae : (TauCeti.W1p.gradient (v : IntervalH1 a b) : ℝ → ℝ) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo a b)] fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
      change (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume
        (IntervalDomain a b) 2 φ) : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] _
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := MeasureTheory.volume)
        (Omega := IntervalDomain a b) 2 φ] with x hx
      have hcd : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by decide)
      rw [hx, (hcd.differentiable one_ne_zero x).lineDeriv_eq_fderiv,
        ← toDual_gradient, InnerProductSpace.toDual_apply_apply]; simp
    have hval_ae := TauCeti.W1p.value_ofTestFunctionₗ_ae
      (mu := MeasureTheory.volume) (Omega := IntervalDomain a b) (p := 2) φ
    have hrep_v_ae := (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
      (v : IntervalH1 a b)).symm.trans hval_ae
    have hint_d : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • TauCeti.W1p.gradient u₁ x =
        ⟪TauCeti.W1p.gradient u₁, TauCeti.W1p.gradient (v : IntervalH1 a b)⟫_ℝ := by
      rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (Ω := IntervalDomain a b)
        φ 1, MeasureTheory.L2.inner_def]
      exact MeasureTheory.integral_congr_ae (hgrad_ae.mono fun x hx ↦ by
        dsimp only [IntervalDomain, Opens.coe_mk] at hx ⊢
        rw [hx, smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real])
    have hint_rhs : ∫ x, (φ : ℝ → ℝ) x • rhs x = (∫ x in Set.Ioo a b, q x * rep_u x *
          TauCeti.W1p.intervalRepresentativeL hab (v : IntervalH1 a b) (projIcc a b hab.le x)) -
        ⟪f, energyValL hab α β v⟫_ℝ := by
      have hf_eq : ⟪f, energyValL hab α β v⟫_ℝ =
          ∫ x in Set.Ioo a b, f x * TauCeti.W1p.value (v : IntervalH1 a b) x := by
        rw [MeasureTheory.L2.inner_def]
        exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [energyValL_apply, RCLike.inner_apply, RCLike.conj_to_real, mul_comm])
      have hi1 : Integrable (fun x ↦ q x * rep_u x *
          TauCeti.W1p.intervalRepresentativeL hab (v : IntervalH1 a b) (projIcc a b hab.le x))
          (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
        integrable_potential_prod hab q u₁ v.val
      have hi2 : Integrable (fun x ↦ f x * TauCeti.W1p.value (v : IntervalH1 a b) x)
          (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
        ((MeasureTheory.Lp.memLp f).integrable_mul
          (MeasureTheory.Lp.memLp (TauCeti.W1p.value (v : IntervalH1 a b)))).congr
          (Eventually.of_forall fun _ ↦ rfl)
      rw [← TauCeti.setIntegral_smul_eq_integral_smul (Ω := IntervalDomain a b) φ, hf_eq,
        ← MeasureTheory.integral_sub hi1 hi2]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hrep_v_ae, hval_ae] with x h1 h2
      dsimp only [rhs, IntervalDomain, Opens.coe_mk] at h1 h2 ⊢; rw [smul_eq_mul, h1, h2]; ring
    rw [slBilinForm_apply, show boundaryPairing hab α β u v = 0 by
      rw [boundaryPairing_apply, (Prod.mk.inj htr0).1, (Prod.mk.inj htr0).2]
      simp, add_zero] at htest
    linarith [htest, hint_d, hint_rhs]
  obtain ⟨w, hw0, -, hw2⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn
    (MeasureTheory.Lp.memLp (TauCeti.W1p.value u₁))
    (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient u₁)) hrhs_memLp hd₁ hd₂
  have hw_lo : TauCeti.Wkp.lowerOrder 1 w = u₁ :=
    TauCeti.W1p.ext_value (by rw [TauCeti.Wkp.value_lowerOrder_one]; exact MeasureTheory.Lp.ext hw0)
  have hw_pde : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo a b),
      -(TauCeti.Wkp.iteratedGradient 1 w x 1) + q x * TauCeti.Wkp.value 2 w x = f x := by
    have hval_w : (TauCeti.Wkp.value 2 w : ℝ → ℝ) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo a b)] rep_u := by
      rw [← TauCeti.Wkp.value_lowerOrder_one, hw_lo]
      exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u₁
    filter_upwards [hw2, hval_w] with _ hx2 hvw; dsimp only [rhs] at hx2; rw [hx2, hvw]; ring
  have hibp_all := ibp_boundary_pairing hab α β q f u hu w hw_lo hw_pde
  refine ⟨w, hw_lo, hw_pde, ?_, ?_⟩
  · by_cases hα : Real.sin α = 0
    · rw [energyRepL_apply, (mem_energySubmodule_iff hab α β u₁).mp u.property |>.1 hα, hα]; ring
    · have htr := TauCeti.W1p.intervalTraceL_intervalLiftL (p := 2) hab (1, 0)
      rw [TauCeti.W1p.intervalTraceL_apply] at htr
      have htr' := Prod.mk.inj htr
      have hibpA := hibp_all ⟨TauCeti.W1p.intervalLiftL (p := 2) a b (1, 0),
        (mem_energySubmodule_iff hab α β _).mpr ⟨fun h ↦ (hα h).elim, fun _ ↦ htr'.2⟩⟩
      simp only [boundaryPairing_apply, energyRepL_apply] at hibpA ⊢
      rw [htr'.1, htr'.2] at hibpA; split_ifs at hibpA
      all_goals exact mul_cos_add_mul_sin_eq_zero hα (by linarith)
  · by_cases hβ : Real.sin β = 0
    · rw [energyRepL_apply, (mem_energySubmodule_iff hab α β u₁).mp u.property |>.2 hβ, hβ]; ring
    · have htr := TauCeti.W1p.intervalTraceL_intervalLiftL (p := 2) hab (0, 1)
      rw [TauCeti.W1p.intervalTraceL_apply] at htr
      have htr' := Prod.mk.inj htr
      have hibpB := hibp_all ⟨TauCeti.W1p.intervalLiftL (p := 2) a b (0, 1),
        (mem_energySubmodule_iff hab α β _).mpr ⟨fun _ ↦ htr'.1, fun h ↦ (hβ h).elim⟩⟩
      simp only [boundaryPairing_apply, energyRepL_apply] at hibpB ⊢
      rw [htr'.1, htr'.2] at hibpB; split_ifs at hibpB
      all_goals exact mul_cos_add_mul_sin_eq_zero hβ (by linarith)

private lemma norm_iteratedGradient_one_apply (T : TauCeti.IteratedGradient ℝ 1) : ‖T‖ = |T 1| := by
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (abs_nonneg _) fun x ↦ ?_
    have hx : T x = x • T 1 := by simpa only [smul_eq_mul, mul_one] using T.map_smul x (1 : ℝ)
    rw [hx, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  · simpa only [Real.norm_eq_abs, norm_one, mul_one] using T.le_opNorm (1 : ℝ)

/-- **Uniform `W^{2,2}(a, b)` eigenfunction bound**: for any `R, Λ : ℝ`, there exists `C > 0`
depending only on `a, b, α, β, R, Λ` such that `‖w‖_{W^{2,2}(a, b)} ≤ C` for every
`L²`-normalized eigenfunction `w ∈ W^{2,2}(a, b)` with `w|_{W^{1,2}} ∈ V_{α,β}(a, b)`,
`‖q‖_{L²} ≤ R`, and `|λ| ≤ Λ`. -/
theorem exists_norm_wkp_two_le_of_eigenpair (hab : a < b) (α β : ℝ) (R Λ : ℝ) :
    ∃ C > 0, ∀ (q : IntervalL2 a b) (lam : ℝ)
      (w : TauCeti.Wkp MeasureTheory.volume (IntervalDomain a b) 2 2)
      (hw_mem : TauCeti.Wkp.lowerOrder 1 w ∈ energySubmodule hab α β),
      ‖q‖ ≤ R → |lam| ≤ Λ → ‖TauCeti.Wkp.value 2 w‖ = 1 →
      (∀ v : EnergySpace hab α β,
        slBilinForm hab α β q ⟨TauCeti.Wkp.lowerOrder 1 w, hw_mem⟩ v =
          lam * ⟪TauCeti.Wkp.value 2 w, energyValL hab α β v⟫_ℝ) →
      ‖w‖ ≤ C := by
  let c₀ : ℝ := coerciveShift a b α β R
  let C₁ : ℝ := Real.sqrt (2 * (max Λ 0 + c₀))
  let M_inf : ℝ := Real.sqrt ((b - a)⁻¹ + 2 * C₁)
  refine ⟨max 1 (C₁ + M_inf * max R 0 + max Λ 0), by positivity,
    fun q lam w hw_mem hq hlam hw_norm heig ↦ ?_⟩
  have hΛ_nn : 0 ≤ max Λ 0 := le_max_right Λ 0
  have hlam' : |lam| ≤ max Λ 0 := hlam.trans (le_max_left Λ 0)
  have hq' : ‖q‖ ≤ max R 0 := hq.trans (le_max_left R 0)
  let u : EnergySpace hab α β := ⟨TauCeti.Wkp.lowerOrder 1 w, hw_mem⟩
  have hu_val : energyValL hab α β u = TauCeti.Wkp.value 2 w := by
    simp only [energyValL_apply, u, TauCeti.Wkp.value_lowerOrder_one]
  have hu_val_norm : ‖energyValL hab α β u‖ = 1 := by rw [hu_val, hw_norm]
  have heig_u : slBilinForm hab α β q u u = lam := by
    have h := heig u; rwa [← hu_val, real_inner_self_eq_norm_sq, hu_val_norm, one_pow, mul_one] at h
  have hcoerc := half_norm_sq_le_slBilinForm_add_coerciveShift hab α β q hq u
  rw [heig_u, hu_val_norm, one_pow, mul_one] at hcoerc
  have hu_norm : ‖u‖ ≤ C₁ := by
    rw [← Real.sqrt_sq (norm_nonneg u)]
    exact Real.sqrt_le_sqrt (by linarith [le_abs_self lam, hlam'])
  have hrep_bound : ∀ x : Set.Icc a b,
      |TauCeti.W1p.intervalRepresentativeL hab (TauCeti.Wkp.lowerOrder 1 w : IntervalH1 a b) x| ≤
        M_inf := fun x ↦ by
    have hag := sq_intervalRepresentativeL_le_agmon hab
      (TauCeti.Wkp.lowerOrder 1 w : IntervalH1 a b) x
    have hgrad_norm : ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w : IntervalH1 a b)‖ ≤ C₁ :=
      (TauCeti.W1p.norm_gradient_le (TauCeti.Wkp.lowerOrder 1 w : IntervalH1 a b)).trans hu_norm
    rw [TauCeti.Wkp.value_lowerOrder_one w, hw_norm] at hag
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨w', hw'_lo, hw'_pde, -, -⟩ := exists_wkp_two_of_slBilinForm_eq hab α β q
    (lam • TauCeti.Wkp.value 2 w) u (fun v ↦ by rw [real_inner_smul_left]; exact heig v)
  rw [TauCeti.Wkp.ext_lowerOrder 1 hw'_lo] at hw'_pde
  have hsec_ae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo a b),
      ‖TauCeti.Wkp.iteratedGradient 1 w x‖ ≤
        M_inf * ‖q x‖ + max Λ 0 * ‖TauCeti.Wkp.value 2 w x‖ := by
    filter_upwards [hw'_pde, MeasureTheory.Lp.coeFn_smul lam (TauCeti.Wkp.value 2 w),
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
        (TauCeti.Wkp.lowerOrder 1 w : IntervalH1 a b)] with x hpde hsmul hrep
    rw [hsmul, Pi.smul_apply, smul_eq_mul] at hpde
    have hsec_eq : TauCeti.Wkp.iteratedGradient 1 w x 1 =
        (q x - lam) * TauCeti.Wkp.value 2 w x := by linarith
    have hval_eq : TauCeti.Wkp.value 2 w x = TauCeti.W1p.intervalRepresentativeL hab
        (TauCeti.Wkp.lowerOrder 1 w : IntervalH1 a b) (projIcc a b hab.le x) := by
      rw [← TauCeti.Wkp.value_lowerOrder_one w]; exact hrep
    rw [norm_iteratedGradient_one_apply, hsec_eq, Real.norm_eq_abs, Real.norm_eq_abs]
    have htri : |q x - lam| ≤ |q x| + max Λ 0 := (abs_sub _ _).trans (add_le_add_right hlam' _)
    have hrep_le := hrep_bound (projIcc a b hab.le x)
    calc |(q x - lam) * TauCeti.Wkp.value 2 w x|
        = |q x - lam| * |TauCeti.Wkp.value 2 w x| := abs_mul _ _
      _ ≤ (|q x| + max Λ 0) * |TauCeti.Wkp.value 2 w x| :=
          mul_le_mul_of_nonneg_right htri (abs_nonneg _)
      _ = |q x| * |TauCeti.W1p.intervalRepresentativeL hab
            (TauCeti.Wkp.lowerOrder 1 w : IntervalH1 a b) (projIcc a b hab.le x)| +
            max Λ 0 * |TauCeti.Wkp.value 2 w x| := by rw [hval_eq]; ring
      _ ≤ |q x| * M_inf + max Λ 0 * |TauCeti.Wkp.value 2 w x| := by gcongr
      _ = M_inf * |q x| + max Λ 0 * |TauCeti.Wkp.value 2 w x| := by ring
  have hM_nn : 0 ≤ M_inf := Real.sqrt_nonneg _
  have hlp := MeasureTheory.Lp.norm_le_add_of_ae_norm_le hM_nn hΛ_nn hsec_ae
  have hMR : M_inf * ‖q‖ ≤ M_inf * max R 0 := mul_le_mul_of_nonneg_left hq' hM_nn
  rw [hw_norm, mul_one] at hlp
  have hlo_norm : ‖TauCeti.Wkp.lowerOrder 1 w‖ ≤ C₁ := hu_norm
  have hw_le := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 w
  exact (by linarith : ‖w‖ ≤ C₁ + M_inf * max R 0 + max Λ 0).trans (le_max_right _ _)

end RegularitySection

/-! ### 6. Concrete Spectral Witnesses on `(0, π)` and Coercivity Shift Sharpness -/

section Witnesses

private lemma slBilinForm_zero_neumann_eq
    (w : EnergySpace Real.pi_pos (Real.pi / 2) (Real.pi / 2)) :
    slBilinForm Real.pi_pos (Real.pi / 2) (Real.pi / 2) 0 w w =
      ∫ x in Set.Ioo (0 : ℝ) Real.pi, TauCeti.W1p.gradient (w : IntervalH1 0 Real.pi) x *
        TauCeti.W1p.gradient (w : IntervalH1 0 Real.pi) x := by
  have hpot : (∫ x in Set.Ioo (0 : ℝ) Real.pi, (0 : IntervalL2 0 Real.pi) x *
      TauCeti.W1p.value (w : IntervalH1 0 Real.pi) x *
        TauCeti.W1p.value (w : IntervalH1 0 Real.pi) x) = 0 :=
    MeasureTheory.integral_eq_zero_of_ae ((MeasureTheory.Lp.coeFn_zero ℝ 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi))).mono fun x hx ↦ by
        change (0 : IntervalL2 0 Real.pi) x * _ * _ = 0; rw [hx, Pi.zero_apply, zero_mul, zero_mul])
  rw [slBilinForm_apply_eq_integral_value, show boundaryPairing Real.pi_pos (Real.pi / 2)
    (Real.pi / 2) w.val w.val = 0 by simp [boundaryPairing_apply]]
  change _ + 0 + (∫ x in Set.Ioo (0 : ℝ) Real.pi, (0 : IntervalL2 0 Real.pi) x * _ * _) = _
  rw [hpot, add_zero, add_zero]

private theorem neumann_zero_eigenmode_witness :
    let h0pi : (0 : ℝ) < Real.pi := Real.pi_pos
    let u₀ : IntervalH1 0 Real.pi := TauCeti.W1p.intervalLiftL (p := 2) 0 Real.pi (1, 1)
    u₀ ∈ energySubmodule h0pi (Real.pi / 2) (Real.pi / 2) ∧
      slBilinForm h0pi (Real.pi / 2) (Real.pi / 2) 0
        ⟨u₀, by simp [u₀, Real.sin_pi_div_two]⟩ ⟨u₀, by simp [u₀, Real.sin_pi_div_two]⟩ = 0 ∧
      ¬ IsCoercive (slBilinForm h0pi (Real.pi / 2) (Real.pi / 2) 0) := by
  have h0pi : (0 : ℝ) < Real.pi := Real.pi_pos
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (IntervalDomain 0 Real.pi : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 Real.pi
  let u₀ : IntervalH1 0 Real.pi := TauCeti.W1p.intervalLiftL (p := 2) 0 Real.pi (1, 1)
  let U₀ : EnergySpace h0pi (Real.pi / 2) (Real.pi / 2) := ⟨u₀, by simp [u₀, Real.sin_pi_div_two]⟩
  have hu₀_const : u₀ = TauCeti.W1p.const (mu := MeasureTheory.volume)
      (Omega := IntervalDomain 0 Real.pi) (p := 2) 1 := by
    apply TauCeti.W1p.ext_value; apply MeasureTheory.Lp.ext; rw [TauCeti.W1p.value_const]
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL h0pi u₀,
      MeasureTheory.Lp.coeFn_const 2 _ (1 : ℝ)] with _ hx1 hx2
    rw [hx1, TauCeti.W1p.intervalRepresentativeL_intervalLiftL, hx2]; norm_num
  have hform : slBilinForm h0pi (Real.pi / 2) (Real.pi / 2) 0 U₀ U₀ = 0 :=
    (slBilinForm_zero_neumann_eq U₀).trans <| MeasureTheory.integral_eq_zero_of_ae
      ((MeasureTheory.Lp.coeFn_zero ℝ 2
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi))).mono fun x hx ↦ by
          change TauCeti.W1p.gradient u₀ x * TauCeti.W1p.gradient u₀ x = 0
          rw [hu₀_const, TauCeti.W1p.gradient_const, hx, Pi.zero_apply, mul_zero])
  have hnorm_pos : 0 < ‖U₀‖ := by
    have hvol : MeasureTheory.volume.real (IntervalDomain 0 Real.pi : Set ℝ) = Real.pi := by
      change MeasureTheory.volume.real (Set.Ioo (0 : ℝ) Real.pi) = Real.pi
      rw [Real.volume_real_Ioo_of_le h0pi.le, sub_zero]
    have hsq : 0 < ‖U₀‖ ^ 2 := by
      change 0 < ‖u₀‖ ^ 2
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u₀,
        ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq u₀, hu₀_const, TauCeti.W1p.value_const,
        MeasureTheory.integral_congr_ae ((MeasureTheory.Lp.coeFn_const 2 _ (1 : ℝ)).mono
          fun _ hx ↦ by rw [hx, Function.const_apply, one_pow]),
        MeasureTheory.setIntegral_const, hvol, smul_eq_mul, mul_one]
      positivity
    have hne : ‖U₀‖ ≠ 0 := fun h ↦ by
      have h0 : (0 : ℝ) ^ 2 = 0 := zero_pow two_ne_zero; rw [← h] at h0; linarith
    exact lt_of_le_of_ne (norm_nonneg U₀) hne.symm
  refine ⟨U₀.property, hform, fun ⟨C, hC, hle⟩ ↦ ?_⟩
  have hU₀ := hle U₀; rw [hform] at hU₀; linarith [mul_pos (mul_pos hC hnorm_pos) hnorm_pos]

/-- **Sharpness witness on `(0, π)`**: for Neumann boundary conditions `α = β = π / 2` and zero
potential `q = 0`, the constant function `1` lies in `EnergySpace` with zero quadratic form value
and `eigval h0pi (π / 2) (π / 2) 0 0 = 0`, while under Dirichlet boundary conditions
`α = β = 0` the constant function `1` does not belong to `energySubmodule`. -/
theorem neumann_dirichlet_witness_Ioo_pi :
    let h0pi : (0 : ℝ) < Real.pi := Real.pi_pos
    let u₀ : IntervalH1 0 Real.pi := TauCeti.W1p.intervalLiftL (p := 2) 0 Real.pi (1, 1)
    u₀ ∉ energySubmodule h0pi 0 0 ∧
      ¬ IsCoercive (slBilinForm h0pi (Real.pi / 2) (Real.pi / 2) 0) ∧
      eigval h0pi (Real.pi / 2) (Real.pi / 2) 0 0 = 0 := by
  have h0pi : (0 : ℝ) < Real.pi := Real.pi_pos
  let u₀ : IntervalH1 0 Real.pi := TauCeti.W1p.intervalLiftL (p := 2) 0 Real.pi (1, 1)
  have hnot_dir : u₀ ∉ energySubmodule h0pi 0 0 := fun hmem ↦ by
    have ha := (mem_energySubmodule_iff h0pi 0 0 u₀).mp hmem |>.1 Real.sin_zero; simp [u₀] at ha
  obtain ⟨hu₀_mem, hform, hnot_coerc⟩ := neumann_zero_eigenmode_witness
  have heig0_le : eigval h0pi (Real.pi / 2) (Real.pi / 2) 0 0 ≤ 0 := by
    have hcf := LinearMap.BilinForm.courantFischer_zero_le_rayleighQuotient
      (a := (slBilinForm h0pi (Real.pi / 2) (Real.pi / 2) 0).toBilinForm)
      (b := (l2InnerForm h0pi (Real.pi / 2) (Real.pi / 2)).toBilinForm)
      (V := ⊤) (u := ⟨u₀, hu₀_mem⟩) trivial
      (fun h0 ↦ hnot_dir (by
        rw [show u₀ = 0 from congrArg Subtype.val h0]; exact (energySubmodule h0pi 0 0).zero_mem))
      (bddBelow_slBilinForm_courantFischerSet h0pi (Real.pi / 2) (Real.pi / 2) 0 0)
    rw [courantFischer_slBilinForm, LinearMap.BilinForm.rayleighQuotient_def,
      ContinuousLinearMap.toBilinForm_apply, hform, zero_div] at hcf; exact hcf
  have heig0_nn : 0 ≤ eigval h0pi (Real.pi / 2) (Real.pi / 2) 0 0 := by
    set v₀ := eigvec h0pi (Real.pi / 2) (Real.pi / 2) 0 0
    have heig := slBilinForm_eigvec h0pi (Real.pi / 2) (Real.pi / 2) 0 0 v₀
    rw [real_inner_self_eq_norm_sq, show ‖energyValL h0pi (Real.pi / 2) (Real.pi / 2) v₀‖ = 1 by
      rw [← eigenBasis_apply]
      exact (eigenBasis h0pi (Real.pi / 2) (Real.pi / 2) 0).orthonormal.1 0,
      one_pow, mul_one] at heig
    linarith [show 0 ≤ slBilinForm h0pi (Real.pi / 2) (Real.pi / 2) 0 v₀ v₀ from
      (slBilinForm_zero_neumann_eq v₀).symm ▸ MeasureTheory.integral_nonneg fun _ ↦
        mul_self_nonneg _]
  exact ⟨hnot_dir, hnot_coerc, le_antisymm heig0_le heig0_nn⟩

end Witnesses

end SturmLiouville

end
