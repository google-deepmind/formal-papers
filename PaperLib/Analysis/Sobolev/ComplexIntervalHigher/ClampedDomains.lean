/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ComplexIntervalHigher.ComplexSpaces
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Complex One-Dimensional Higher-Order Hinged and Clamped Sobolev Domains

This module develops the hinged second-order and clamped fourth-order complex one-dimensional
Hilbert Sobolev domain spaces on a bounded open interval `(a, b)` (`a < b`), built directly on
`PaperLib.Analysis.Sobolev.ComplexIntervalHigher.ComplexSpaces`:

1. **Hinged second-order domain `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)` (`Sobolev.H2H10Complex a b`)**:
   the closed complex Hilbert subspace of `H²(a, b; ℂ)` whose first-order projection lies in
   `W^{1,2}_0(a, b; ℂ)`, equipped with injective `L²` and `H¹₀` embeddings, dense range in both
   `L²(a, b; ℂ)` and `H¹₀(a, b; ℂ)`, second-order integration by parts against `H¹₀(a, b; ℂ)`,
   Dirichlet surjectivity `-u'' = f`, and the `H¹₀ → H² ∩ H¹₀` variational regularity bridge.
2. **Clamped fourth-order domain `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)` (`Sobolev.H4H20Complex a b`)**:
   the closed complex Hilbert subspace of `H⁴(a, b; ℂ)` whose second-order projection lies in
   `W^{2,2}_0(a, b; ℂ)`, equipped with injective `L²` and `H²₀` embeddings, dense range in both
   `L²(a, b; ℂ)` and `H²₀(a, b; ℂ)`, fourth-order integration by parts against `H²₀(a, b; ℂ)`,
   biharmonic surjectivity `w'''' = f`, and the `H²₀ → H⁴ ∩ H²₀` variational regularity bridge.
3. **Nontrivial domain witnesses on `(0, 1)`**: explicit witnesses verifying that neither
   `Sobolev.H2H10Complex 0 1` nor `Sobolev.H4H20Complex 0 1` collapses to `{0}`.

## Main declarations

* `Sobolev.h2h10Submodule`, `Sobolev.h2h10Submodule_def`, `Sobolev.mem_h2h10Submodule_iff`,
  `Sobolev.mem_h2h10Submodule_iff_re_im`, `Sobolev.h2h10Submodule_isClosed`,
  `Sobolev.H2H10Complex`, `Sobolev.H2H10Complex.instCompleteSpace`,
  `Sobolev.H2H10Complex.instInnerProductSpace`, `Sobolev.H2H10Complex.valueL`,
  `Sobolev.H2H10Complex.toH10ComplexL`, `Sobolev.H2H10Complex.deriv1L`,
  `Sobolev.H2H10Complex.deriv2L`, `Sobolev.H2H10Complex.valueL_toH10ComplexL`,
  `Sobolev.H2H10Complex.toH10ComplexL_injective`, `Sobolev.H2H10Complex.valueL_injective`,
  `Sobolev.H2H10Complex.norm_sq_eq`, `Sobolev.H2H10Complex.norm_valueL_le`,
  `Sobolev.H2H10Complex.inner_deriv2L_h10`, `Sobolev.H2H10Complex.denseRange_valueL`,
  `Sobolev.H2H10Complex.denseRange_toH10ComplexL`,
  `Sobolev.H2H10Complex.exists_neg_deriv2L_eq`,
  `Sobolev.H2H10Complex.exists_of_inner_derivL_eq`,
  `Sobolev.H2H10Complex.exists_neg_deriv2L_ne_zero`.
* `Sobolev.h4h20Submodule`, `Sobolev.h4h20Submodule_def`, `Sobolev.mem_h4h20Submodule_iff`,
  `Sobolev.mem_h4h20Submodule_iff_re_im`, `Sobolev.h4h20Submodule_isClosed`,
  `Sobolev.H4H20Complex`, `Sobolev.H4H20Complex.instCompleteSpace`,
  `Sobolev.H4H20Complex.instInnerProductSpace`, `Sobolev.H4H20Complex.valueL`,
  `Sobolev.H4H20Complex.toH20ComplexL`, `Sobolev.H4H20Complex.deriv1L`,
  `Sobolev.H4H20Complex.deriv2L`, `Sobolev.H4H20Complex.deriv3L`,
  `Sobolev.H4H20Complex.deriv4L`, `Sobolev.H4H20Complex.valueL_toH20ComplexL`,
  `Sobolev.H4H20Complex.deriv1L_toH20ComplexL`, `Sobolev.H4H20Complex.deriv2L_toH20ComplexL`,
  `Sobolev.H4H20Complex.toH20ComplexL_injective`, `Sobolev.H4H20Complex.valueL_injective`,
  `Sobolev.H4H20Complex.norm_sq_eq`, `Sobolev.H4H20Complex.inner_deriv4L_h20`,
  `Sobolev.H4H20Complex.denseRange_valueL`, `Sobolev.H4H20Complex.denseRange_toH20ComplexL`,
  `Sobolev.H4H20Complex.exists_deriv4L_eq`,
  `Sobolev.H4H20Complex.exists_of_inner_deriv2L_eq`,
  `Sobolev.H4H20Complex.exists_deriv4L_ne_zero`.

## References

* Kaïs Ammari, Vilmos Komornik, Mauricio Sepúlveda, Octavio Vera, *Stability of the Rao-Nakra
  sandwich beam with a dissipation of fractional derivative type: theoretical and numerical
  study*, arXiv:2405.18619 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace TauCeti intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace Sobolev

/-! ### Private iterated-derivative and real Dirichlet bridges -/

section PrivateBridges

private lemma value_iteratedDerivToW12L_eq (Omega : Opens ℝ) (k : ℕ)
    (u : WkpComplex Omega (k + 2)) :
    TauCeti.W12Complex.value (WkpComplex.iteratedDerivToW12L Omega k u) =
      WkpComplex.derivL Omega k (WkpComplex.lowerOrderL Omega (k + 1) u) := by
  apply Lp.ext
  filter_upwards [TauCeti.W12Complex.value_apply_ae (WkpComplex.iteratedDerivToW12L Omega k u),
    WkpComplex.derivL_apply_ae Omega k (WkpComplex.lowerOrderL Omega (k + 1) u)] with x h1 h2
  rw [h1, h2, WkpComplex.re_iteratedDerivToW12L, WkpComplex.im_iteratedDerivToW12L,
    Sobolev.value_iteratedDerivToW1pL, Sobolev.value_iteratedDerivToW1pL,
    WkpComplex.re_lowerOrderL, WkpComplex.im_lowerOrderL]

private lemma derivL_iteratedDerivToW12L_eq (Omega : Opens ℝ) (k : ℕ)
    (u : WkpComplex Omega (k + 2)) :
    W12Complex.derivL Omega (WkpComplex.iteratedDerivToW12L Omega k u) =
      WkpComplex.derivL Omega (k + 1) u := by
  apply Lp.ext
  filter_upwards [W12Complex.derivL_apply_ae Omega (WkpComplex.iteratedDerivToW12L Omega k u),
    WkpComplex.derivL_apply_ae Omega (k + 1) u] with x h1 h2
  rw [h1, h2, TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def,
    WkpComplex.re_iteratedDerivToW12L, WkpComplex.im_iteratedDerivToW12L,
    Sobolev.gradient_iteratedDerivToW1pL, Sobolev.gradient_iteratedDerivToW1pL]

private lemma exists_real_dirichlet_sol {a b : ℝ} (hab : a < b)
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∃ u : Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      Wkp.firstOrder 1 u ∈ w1p0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 ∧
      Sobolev.scalarDerivL ⟨Ioo a b, isOpen_Ioo⟩ 1 u = g := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hL : 0 < b - a := sub_pos.2 hab
  have hgi : IntegrableOn (g : ℝ → ℝ) (Ioo a b) volume := (Lp.memLp g).integrable one_le_two
  set G₁ : ℝ → ℝ := fun t ↦ ∫ s in a..t, (g : ℝ → ℝ) s
  have hG₁c : ContinuousOn G₁ (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hgi
      (left_mem_Icc.2 hab.le)
  have hG₁i : IntegrableOn G₁ (Ioo a b) volume :=
    hG₁c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  set G₂ : ℝ → ℝ := fun t ↦ ∫ s in a..t, G₁ s
  have hG₂c : ContinuousOn G₂ (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hG₁i
      (left_mem_Icc.2 hab.le)
  set c₁ : ℝ := G₂ b / (b - a)
  set u₀ : ℝ → ℝ := fun t ↦ G₂ t - c₁ * (t - a)
  set u₁ : ℝ → ℝ := fun t ↦ G₁ t - c₁
  have hu₀c : ContinuousOn u₀ (Icc a b) :=
    hG₂c.sub (by fun_prop : Continuous fun t : ℝ ↦ c₁ * (t - a)).continuousOn
  have hu₁c : ContinuousOn u₁ (Icc a b) := hG₁c.sub continuousOn_const
  have hm₀ : MemLp u₀ 2 (volume.restrict (Ioo a b)) :=
    hu₀c.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hm₁ : MemLp u₁ 2 (volume.restrict (Ioo a b)) :=
    hu₁c.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hd₀ : HasWeakLineDerivOn volume Ω u₀ u₁ 1 := by
    have hp : HasWeakLineDerivOn volume Ω (fun t ↦ c₁ * (t - a)) (fun _ ↦ c₁) 1 :=
      hasWeakLineDerivOn_of_continuous_hasDerivAt (by fun_prop) continuous_const fun t ↦ by
        convert ((hasDerivAt_id' t).sub_const a).const_mul c₁ using 1; ring
    refine ((hasWeakLineDerivOn_intervalIntegral_left hG₁i).sub hp).congr_ae
      (Eventually.of_forall fun t ↦ by dsimp only [u₀, Pi.sub_apply]) |>.congr_ae_deriv
      (Eventually.of_forall fun t ↦ by dsimp only [u₁, Pi.sub_apply])
  have hd₁ : HasWeakLineDerivOn volume Ω u₁ (g : ℝ → ℝ) 1 :=
    ((hasWeakLineDerivOn_intervalIntegral_left hgi).sub
      (hasWeakLineDerivOn_const c₁)).congr_ae_deriv (EventuallyEq.of_eq (sub_zero _))
  obtain ⟨u, hu_val, _, hu_d2⟩ :=
    Wkp.exists_two_of_hasWeakLineDerivOn hm₀ hm₁ (Lp.memLp g) hd₀ hd₁
  refine ⟨u, ?_, Lp.ext ?_⟩
  · have hu₀_a : u₀ a = 0 := by simp [u₀, G₂]
    have hu₀_b : u₀ b = 0 := by
      have hne : b - a ≠ 0 := hL.ne'
      dsimp only [u₀, c₁]
      field_simp; ring
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
      (by simpa [Ω] using Metric.isBounded_Ioo a b) (g := u₀)
      (by simpa [Ω, closure_Ioo hab.ne] using hu₀c) (fun t ht ↦ ?_) ?_
    · simp only [Opens.coe_mk, frontier_Ioo hab, mem_insert_iff, mem_singleton_iff] at ht
      rcases ht with rfl | rfl <;> assumption
    · rwa [Wkp.value_firstOrder]
  · filter_upwards [Sobolev.scalarDerivL_one_ae Ω u, hu_d2] with x hx1 hx2
    exact hx1.trans hx2

private lemma exists_nonzero_const_lp_complex_Ioo_zero_one :
    ∃ f : Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) 1)), f ≠ 0 := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  let f : Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℂ)
  refine ⟨f, fun hf ↦ ?_⟩
  have h1 : (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (1 : ℂ) :=
    Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℂ)
  have h0 : (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    rw [hf]; exact Lp.coeFn_zero ℂ 2 _
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot :=
    ae_restrict_neBot.2 (by simp)
  obtain ⟨_, hx1, hx0⟩ := (h1.and h0).exists
  exact one_ne_zero (hx1.symm.trans hx0)

end PrivateBridges

/-! ### Section 1: Hinged second-order complex domain `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)` -/

/-- The closed complex subspace `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)` inside `Sobolev.WkpComplex Ω 2`,
cut out by requiring the first-order projection `WkpComplex.firstOrderTwoL` to lie in
`w12ZeroSubmodule volume Ω`. -/
def h2h10Submodule (a b : ℝ) : Submodule ℂ (WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2) where
  carrier := {u : WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2 |
    WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩ u ∈
      w12ZeroSubmodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero]
    exact Submodule.zero_mem _
  add_mem' := fun {u v} hu hv ↦ by
    rw [Set.mem_ofPred_eq, map_add]
    exact Submodule.add_mem _ hu hv
  smul_mem' := fun c {u} hu ↦ by
    rw [Set.mem_ofPred_eq, map_smul]
    exact Submodule.smul_mem _ c hu

/-- Definitional unfolding of `Sobolev.h2h10Submodule`. -/
theorem h2h10Submodule_def (a b : ℝ) :
    h2h10Submodule a b =
      (w12ZeroSubmodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩).comap
        (WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩ :
          WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2 →ₗ[ℂ]
            TauCeti.W12Complex (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩) :=
  Submodule.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `Sobolev.h2h10Submodule`. -/
@[simp, grind =]
theorem mem_h2h10Submodule_iff (a b : ℝ) (u : WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    u ∈ h2h10Submodule a b ↔
      WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩ u ∈
        w12ZeroSubmodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ :=
  Iff.rfl

/-- Componentwise real/imaginary characterization of `Sobolev.h2h10Submodule`. -/
theorem mem_h2h10Submodule_iff_re_im (a b : ℝ) (u : WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    u ∈ h2h10Submodule a b ↔
      Wkp.firstOrder 1 u.re ∈ w1p0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 ∧
      Wkp.firstOrder 1 u.im ∈ w1p0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 := by
  rw [mem_h2h10Submodule_iff, mem_w12ZeroSubmodule_iff,
    WkpComplex.re_firstOrderTwoL, WkpComplex.im_firstOrderTwoL]

/-- `Sobolev.h2h10Submodule` is a closed subspace of
`Sobolev.WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2`. -/
theorem h2h10Submodule_isClosed (a b : ℝ) :
    IsClosed (h2h10Submodule a b : Set (WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2)) := by
  have heq : (h2h10Submodule a b : Set (WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2)) =
      (WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩) ⁻¹'
        (w12ZeroSubmodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ :
          Set (TauCeti.W12Complex (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩)) :=
    Set.ext fun u ↦ mem_h2h10Submodule_iff a b u
  rw [heq]
  exact (w12ZeroSubmodule_isClosed (mu := (volume : Measure ℝ))
    (Omega := ⟨Ioo a b, isOpen_Ioo⟩)).preimage
    (WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩).continuous

/-- The canonical complex hinged second-order Hilbert Sobolev space `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)`
on `(a, b)`. -/
@[ext]
structure H2H10Complex (a b : ℝ) : Type _ where
  /-- Underlying element of `H²(a, b; ℂ)`. -/
  val : WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2
  /-- Hinged boundary membership in `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)`. -/
  mem : val ∈ h2h10Submodule a b

namespace H2H10Complex

/-- Additive commutative group structure on `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)`. -/
instance instAddCommGroup (a b : ℝ) : AddCommGroup (H2H10Complex a b) :=
  let _ : Zero (H2H10Complex a b) := ⟨⟨0, Submodule.zero_mem _⟩⟩
  let _ : Add (H2H10Complex a b) := ⟨fun u v ↦ ⟨u.val + v.val, Submodule.add_mem _ u.mem v.mem⟩⟩
  let _ : Neg (H2H10Complex a b) := ⟨fun u ↦ ⟨-u.val, Submodule.neg_mem _ u.mem⟩⟩
  let _ : Sub (H2H10Complex a b) := ⟨fun u v ↦ ⟨u.val - v.val, Submodule.sub_mem _ u.mem v.mem⟩⟩
  let _ : SMul ℕ (H2H10Complex a b) :=
    ⟨fun n u ↦ ⟨n • u.val, Submodule.smul_of_tower_mem _ n u.mem⟩⟩
  let _ : SMul ℤ (H2H10Complex a b) :=
    ⟨fun n u ↦ ⟨n • u.val, Submodule.smul_of_tower_mem _ n u.mem⟩⟩
  Function.Injective.addCommGroup val (fun _ _ h ↦ H2H10Complex.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)`. -/
instance instModuleComplex (a b : ℝ) : Module ℂ (H2H10Complex a b) :=
  let _ : SMul ℂ (H2H10Complex a b) := ⟨fun c u ↦ ⟨c • u.val, Submodule.smul_mem _ c u.mem⟩⟩
  Function.Injective.module ℂ
    { toFun := val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ H2H10Complex.ext h) (fun _ _ ↦ rfl)

/-- Real vector space structure on `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)`. -/
instance instModuleReal (a b : ℝ) : Module ℝ (H2H10Complex a b) :=
  let _ : SMul ℝ (H2H10Complex a b) :=
    ⟨fun r u ↦ ⟨r • u.val, Submodule.smul_of_tower_mem _ r u.mem⟩⟩
  Function.Injective.module ℝ
    { toFun := val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ H2H10Complex.ext h) (fun _ _ ↦ rfl)

/-- Scalar compatibility between `ℝ` and `ℂ` on `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)`. -/
instance instIsScalarTowerRealComplex (a b : ℝ) : IsScalarTower ℝ ℂ (H2H10Complex a b) where
  smul_assoc r c u := H2H10Complex.ext (smul_assoc r c u.val)

/-- Normed additive commutative group structure on `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)`, induced from
`Sobolev.WkpComplex`. -/
instance instNormedAddCommGroup (a b : ℝ) : NormedAddCommGroup (H2H10Complex a b) :=
  NormedAddCommGroup.induced (H2H10Complex a b) (WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2)
    ({ toFun := val
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } :
      H2H10Complex a b →+ WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (fun _ _ h ↦ H2H10Complex.ext h)

/-- Complex Hilbert inner product structure on `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)`. -/
instance instInnerProductSpace (a b : ℝ) : InnerProductSpace ℂ (H2H10Complex a b) where
  norm_smul_le c u := norm_smul_le c u.val
  inner u v := ⟪u.val, v.val⟫_ℂ
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.val
  conj_inner_symm u v := inner_conj_symm u.val v.val
  add_left u v w := inner_add_left u.val v.val w.val
  smul_left u v c := inner_smul_left u.val v.val c

/-- Real normed space structure on `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)`. -/
instance instNormedSpaceReal (a b : ℝ) : NormedSpace ℝ (H2H10Complex a b) where
  norm_smul_le r u := norm_smul_le r u.val

@[simp, grind =] theorem val_zero (a b : ℝ) : (0 : H2H10Complex a b).val = 0 := rfl

@[simp, grind =] theorem val_add {a b : ℝ} (u v : H2H10Complex a b) :
    (u + v).val = u.val + v.val := rfl

@[simp, grind =] theorem val_neg {a b : ℝ} (u : H2H10Complex a b) : (-u).val = -u.val := rfl

@[simp, grind =] theorem val_sub {a b : ℝ} (u v : H2H10Complex a b) :
    (u - v).val = u.val - v.val := rfl

@[simp, grind =] theorem val_smul_real {a b : ℝ} (r : ℝ) (u : H2H10Complex a b) :
    (r • u).val = r • u.val := rfl

@[simp, grind =] theorem val_smul {a b : ℝ} (c : ℂ) (u : H2H10Complex a b) :
    (c • u).val = c • u.val := rfl

/-- The norm on `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)` coincides with the `H²(a, b; ℂ)` norm of `u.val`. -/
theorem norm_val {a b : ℝ} (u : H2H10Complex a b) : ‖u‖ = ‖u.val‖ := rfl

private def toSubtypeLinearIsometryEquiv (a b : ℝ) :
    H2H10Complex a b ≃ₗᵢ[ℂ] h2h10Submodule a b where
  toFun u := ⟨u.val, u.mem⟩
  invFun u := ⟨u.val, u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)` is a complete complex Hilbert space. -/
instance instCompleteSpace (a b : ℝ) : CompleteSpace (H2H10Complex a b) :=
  let _ : CompleteSpace (h2h10Submodule a b) := (h2h10Submodule_isClosed a b).completeSpace_coe
  (Equiv.toUniformEquivOfIsUniformInducing
    (toSubtypeLinearIsometryEquiv a b).toEquiv
    (toSubtypeLinearIsometryEquiv a b).isometry.isUniformInducing
    ).completeSpace_iff.mpr inferInstance

private def valL (a b : ℝ) : H2H10Complex a b →L[ℂ] WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  (h2h10Submodule a b).subtypeL.comp
    (toSubtypeLinearIsometryEquiv a b).toLinearIsometry.toContinuousLinearMap

/-- Continuous `ℂ`-linear value embedding `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
def valueL (a b : ℝ) : H2H10Complex a b →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  (WkpComplex.valueL ⟨Ioo a b, isOpen_Ioo⟩ 2).comp (valL a b)

/-- Evaluation of `Sobolev.H2H10Complex.valueL` in terms of `Sobolev.WkpComplex.valueL`. -/
@[grind =]
theorem valueL_apply (a b : ℝ) (u : H2H10Complex a b) :
    valueL a b u = WkpComplex.valueL ⟨Ioo a b, isOpen_Ioo⟩ 2 u.val := by
  unfold valueL valL; rfl

/-- Continuous `ℂ`-linear inclusion `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ) →L[ℂ] H¹₀(a, b; ℂ)`. -/
def toH10ComplexL (a b : ℝ) : H2H10Complex a b →L[ℂ] H10Complex a b :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩ u.val,
        (mem_h2h10Submodule_iff a b u.val).mp u.mem⟩
      map_add' := fun u v ↦ H10Complex.ext (map_add _ u.val v.val)
      map_smul' := fun c u ↦ H10Complex.ext (map_smul _ c u.val) }
    ‖WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩‖ fun u ↦ by
      change ‖WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩ u.val‖ ≤
        ‖WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩‖ * ‖u.val‖
      exact (WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩).le_opNorm u.val

/-- Underlying `W^{1,2}(a, b; ℂ)` element of `Sobolev.H2H10Complex.toH10ComplexL`. -/
@[grind =]
theorem toH10ComplexL_apply (a b : ℝ) (u : H2H10Complex a b) :
    (toH10ComplexL a b u).val = WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩ u.val := by
  unfold toH10ComplexL; rfl

/-- Continuous `ℂ`-linear weak first derivative `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
def deriv1L (a b : ℝ) : H2H10Complex a b →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  (H10Complex.derivL a b).comp (toH10ComplexL a b)

/-- Definitional unfolding of `Sobolev.H2H10Complex.deriv1L`. -/
theorem deriv1L_def (a b : ℝ) :
    deriv1L a b = (H10Complex.derivL a b).comp (toH10ComplexL a b) := by
  rw [deriv1L]

/-- Evaluation of `Sobolev.H2H10Complex.deriv1L` via `Sobolev.H10Complex.derivL`. -/
@[grind =]
theorem deriv1L_apply (a b : ℝ) (u : H2H10Complex a b) :
    deriv1L a b u = H10Complex.derivL a b (toH10ComplexL a b u) := by
  rw [deriv1L_def]; rfl

/-- Continuous `ℂ`-linear weak second derivative
`H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
def deriv2L (a b : ℝ) : H2H10Complex a b →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  (WkpComplex.derivL ⟨Ioo a b, isOpen_Ioo⟩ 1).comp (valL a b)

/-- Evaluation of `Sobolev.H2H10Complex.deriv2L` via `Sobolev.WkpComplex.derivL`. -/
@[grind =]
theorem deriv2L_apply (a b : ℝ) (u : H2H10Complex a b) :
    deriv2L a b u = WkpComplex.derivL ⟨Ioo a b, isOpen_Ioo⟩ 1 u.val := by
  unfold deriv2L valL; rfl

/-- The inclusion `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ) → H¹₀(a, b; ℂ)` preserves `L²(a, b; ℂ)` values. -/
@[simp, grind =]
theorem valueL_toH10ComplexL (a b : ℝ) (u : H2H10Complex a b) :
    H10Complex.valueL a b (toH10ComplexL a b u) = valueL a b u := Lp.ext <| by
  filter_upwards [TauCeti.W12Complex.value_apply_ae (toH10ComplexL a b u).val,
    WkpComplex.valueL_apply_ae ⟨Ioo a b, isOpen_Ioo⟩ 2 u.val] with x h1 h2
  rw [H10Complex.valueL_apply, h1, valueL_apply, h2, toH10ComplexL_apply,
    WkpComplex.re_firstOrderTwoL, WkpComplex.im_firstOrderTwoL,
    Wkp.value_firstOrder, Wkp.value_firstOrder]

/-- The value embedding `Sobolev.H2H10Complex.valueL` is injective. -/
theorem valueL_injective (a b : ℝ) : Function.Injective (valueL a b) := fun u v h ↦ by
  rw [valueL_apply, valueL_apply] at h
  exact H2H10Complex.ext (WkpComplex.valueL_injective ⟨Ioo a b, isOpen_Ioo⟩ 2 h)

/-- The inclusion `Sobolev.H2H10Complex.toH10ComplexL` is injective. -/
theorem toH10ComplexL_injective (a b : ℝ) : Function.Injective (toH10ComplexL a b) :=
  fun _ _ h ↦ valueL_injective a b <| by
    rw [← valueL_toH10ComplexL, h, valueL_toH10ComplexL]

/-- Exact squared-norm decomposition on `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)`:
`‖u‖² = ‖u‖_{L²}² + ‖u'‖_{L²}² + ‖u''‖_{L²}²`. -/
theorem norm_sq_eq (a b : ℝ) (u : H2H10Complex a b) :
    ‖u‖ ^ 2 = ‖valueL a b u‖ ^ 2 + ‖deriv1L a b u‖ ^ 2 + ‖deriv2L a b u‖ ^ 2 := by
  have h1 := WkpComplex.norm_sq_succ ⟨Ioo a b, isOpen_Ioo⟩ 1 u.val
  have h2 := H10Complex.norm_sq_eq a b (toH10ComplexL a b u)
  have hlo : ‖WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 1 u.val‖ = ‖toH10ComplexL a b u‖ := by
    rw [← WkpComplex.norm_firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩ u.val,
      ← toH10ComplexL_apply a b u, H10Complex.norm_val]
  rw [norm_val, h1, hlo, h2, valueL_toH10ComplexL, ← deriv1L_apply, ← deriv2L_apply]

/-- First-order Poincaré inequality on `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)`:
`‖u‖_{L²} ≤ (b - a) * ‖u'‖_{L²}`. -/
theorem norm_valueL_le {a b : ℝ} (hab : a < b) (u : H2H10Complex a b) :
    ‖valueL a b u‖ ≤ (b - a) * ‖deriv1L a b u‖ := by
  have h := H10Complex.norm_valueL_le hab (toH10ComplexL a b u)
  rwa [valueL_toH10ComplexL, ← deriv1L_apply] at h

private lemma deriv1L_eq_derivL_lowerOrder (a b : ℝ) (u : H2H10Complex a b) :
    deriv1L a b u =
      WkpComplex.derivL ⟨Ioo a b, isOpen_Ioo⟩ 0
        (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 1 u.val) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  apply Lp.ext
  filter_upwards [W12Complex.derivL_apply_ae Ω (toH10ComplexL a b u).val,
    WkpComplex.derivL_apply_ae Ω 0 (WkpComplex.lowerOrderL Ω 1 u.val)] with x h1 h2
  rw [deriv1L_apply, H10Complex.derivL_apply, h1, h2,
    TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def, toH10ComplexL_apply,
    WkpComplex.re_firstOrderTwoL, WkpComplex.im_firstOrderTwoL,
    Wkp.firstOrder_one, Wkp.firstOrder_one,
    WkpComplex.re_lowerOrderL, WkpComplex.im_lowerOrderL,
    Sobolev.scalarDerivL_zero, Sobolev.scalarDerivL_zero]

/-- **Second-order complex integration by parts** between `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)` and
`H¹₀(a, b; ℂ)`: `⟪u'', v⟫_{L²} = -⟪u', v'⟫_{L²}`. -/
theorem inner_deriv2L_h10 (a b : ℝ) (u : H2H10Complex a b) (v : H10Complex a b) :
    ⟪deriv2L a b u, H10Complex.valueL a b v⟫_ℂ = -⟪deriv1L a b u, H10Complex.derivL a b v⟫_ℂ := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let u₁ : TauCeti.W12Complex (volume : Measure ℝ) Ω := WkpComplex.iteratedDerivToW12L Ω 0 u.val
  have hibp := W12Complex.inner_value_deriv_eq_neg_of_mem_w12Zero v.mem u₁
  have hval : TauCeti.W12Complex.value u₁ = deriv1L a b u :=
    (value_iteratedDerivToW12L_eq Ω 0 u.val).trans (deriv1L_eq_derivL_lowerOrder a b u).symm
  have hder : W12Complex.derivL Ω u₁ = deriv2L a b u :=
    (derivL_iteratedDerivToW12L_eq Ω 0 u.val).trans (deriv2L_apply a b u).symm
  rw [← H10Complex.valueL_apply a b v, ← H10Complex.derivL_apply a b v, hval, hder] at hibp
  calc ⟪deriv2L a b u, H10Complex.valueL a b v⟫_ℂ
      = starRingEnd ℂ ⟪H10Complex.valueL a b v, deriv2L a b u⟫_ℂ :=
          (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ (-⟪H10Complex.derivL a b v, deriv1L a b u⟫_ℂ) := by rw [hibp]
    _ = -starRingEnd ℂ ⟪H10Complex.derivL a b v, deriv1L a b u⟫_ℂ := map_neg _ _
    _ = -⟪deriv1L a b u, H10Complex.derivL a b v⟫_ℂ := by rw [inner_conj_symm]

/-- `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)` embeds densely into `L²(a, b; ℂ)` via
`Sobolev.H2H10Complex.valueL`. -/
theorem denseRange_valueL (a b : ℝ) : DenseRange (valueL a b) := by
  have hsub : Set.range (H20Complex.valueL a b) ⊆ Set.range (valueL a b) := by
    rintro _ ⟨w, rfl⟩
    have hw : w.val ∈ h2h10Submodule a b := by
      rw [mem_h2h10Submodule_iff, ← H20Complex.toH10ComplexL_coe a b w]
      exact (H20Complex.toH10ComplexL a b w).mem
    refine ⟨⟨w.val, hw⟩, ?_⟩
    rw [valueL_apply, H20Complex.valueL_apply]
  exact (H20Complex.denseRange_valueL a b).mono hsub

/-- `H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)` embeds densely into `H¹₀(a, b; ℂ)` via
`Sobolev.H2H10Complex.toH10ComplexL`. -/
theorem denseRange_toH10ComplexL (a b : ℝ) : DenseRange (toH10ComplexL a b) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  change Dense (Set.range (toH10ComplexL a b))
  rw [Metric.dense_iff]; intro v ε hε
  obtain ⟨hre, him⟩ := (mem_w12ZeroSubmodule_iff v.val).mp v.mem
  have hre_cl :
      v.val.re ∈ closure (Set.range (W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2)) := by
    rwa [← coe_w1p0Submodule]
  have him_cl :
      v.val.im ∈ closure (Set.range (W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2)) := by
    rwa [← coe_w1p0Submodule]
  obtain ⟨_, ⟨φRe, rfl⟩, hdRe⟩ := (Metric.mem_closure_iff.mp hre_cl) (ε / 2) (half_pos hε)
  obtain ⟨_, ⟨φIm, rfl⟩, hdIm⟩ := (Metric.mem_closure_iff.mp him_cl) (ε / 2) (half_pos hε)
  let uRaw : WkpComplex Ω 2 :=
    WkpComplex.mk (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φRe)
      (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φIm)
  have hre_eq : Wkp.firstOrder 1 uRaw.re = W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 φRe := by
    rw [WkpComplex.re_mk, Wkp.firstOrder_one, Wkp.lowerOrder_ofTestFunctionₗ]
    exact congrFun (congrArg DFunLike.coe
      (Wkp.ofTestFunctionₗ_one (mu := volume) (Omega := Ω) (p := 2))) φRe
  have him_eq : Wkp.firstOrder 1 uRaw.im = W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 φIm := by
    rw [WkpComplex.im_mk, Wkp.firstOrder_one, Wkp.lowerOrder_ofTestFunctionₗ]
    exact congrFun (congrArg DFunLike.coe
      (Wkp.ofTestFunctionₗ_one (mu := volume) (Omega := Ω) (p := 2))) φIm
  have huMem : uRaw ∈ h2h10Submodule a b :=
    (mem_h2h10Submodule_iff_re_im a b uRaw).mpr
      ⟨hre_eq ▸ W1p.ofTestFunctionₗ_mem_w1p0Submodule φRe,
        him_eq ▸ W1p.ofTestFunctionₗ_mem_w1p0Submodule φIm⟩
  let u : H2H10Complex a b := ⟨uRaw, huMem⟩
  refine ⟨toH10ComplexL a b u, ?_, ⟨u, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  rw [dist_eq_norm] at hdRe hdIm
  have hnorm : ‖toH10ComplexL a b u - v‖ ≤
      ‖W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 φRe - v.val.re‖ +
        ‖W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 φIm - v.val.im‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      change ‖(toH10ComplexL a b u).val - v.val‖ ^ 2 ≤ _
      rw [TauCeti.W12Complex.norm_sq_eq]
      have hre' : ((toH10ComplexL a b u).val - v.val).re =
          W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 φRe - v.val.re := by
        change (toH10ComplexL a b u).val.re - v.val.re = _
        rw [toH10ComplexL_apply, WkpComplex.re_firstOrderTwoL, hre_eq]
      have him' : ((toH10ComplexL a b u).val - v.val).im =
          W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 φIm - v.val.im := by
        change (toH10ComplexL a b u).val.im - v.val.im = _
        rw [toH10ComplexL_apply, WkpComplex.im_firstOrderTwoL, him_eq]
      rw [hre', him']
      nlinarith [norm_nonneg (W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 φRe - v.val.re),
        norm_nonneg (W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 φIm - v.val.im)]
  rw [norm_sub_rev] at hdRe hdIm
  exact hnorm.trans_lt ((add_lt_add hdRe hdIm).trans_eq (add_halves ε))

/-- **One-dimensional complex Dirichlet surjectivity (`-u'' = f` with `u ∈ H² ∩ H¹₀`)**:
for every `a < b` and `f ∈ L²(a, b; ℂ)`, there exists `u ∈ H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)` with
`-deriv2L a b u = f`. -/
theorem exists_neg_deriv2L_eq {a b : ℝ} (hab : a < b)
    (f : Lp ℂ 2 (volume.restrict (Ioo a b))) :
    ∃ u : H2H10Complex a b, -deriv2L a b u = f := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let fRe : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    Complex.reCLM.compLpL 2 (volume.restrict (Ioo a b)) f
  let fIm : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    Complex.imCLM.compLpL 2 (volume.restrict (Ioo a b)) f
  obtain ⟨uRe, huRe_mem, huRe_d2⟩ := exists_real_dirichlet_sol hab (-fRe)
  obtain ⟨uIm, huIm_mem, huIm_d2⟩ := exists_real_dirichlet_sol hab (-fIm)
  let uRaw : WkpComplex Ω 2 := WkpComplex.mk uRe uIm
  have huMem : uRaw ∈ h2h10Submodule a b :=
    (mem_h2h10Submodule_iff_re_im a b uRaw).mpr ⟨huRe_mem, huIm_mem⟩
  let u : H2H10Complex a b := ⟨uRaw, huMem⟩
  refine ⟨u, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_neg (deriv2L a b u), WkpComplex.derivL_apply_ae Ω 1 uRaw,
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Ioo a b)) f,
    Complex.imCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Ioo a b)) f,
    Lp.coeFn_neg fRe, Lp.coeFn_neg fIm] with x hneg hder hr hi hnre hnim
  rw [hneg, Pi.neg_apply, deriv2L_apply, hder, WkpComplex.re_mk, WkpComplex.im_mk,
    huRe_d2, huIm_d2, hnre, hnim, Pi.neg_apply, Pi.neg_apply, hr, hi,
    Complex.reCLM_apply, Complex.imCLM_apply]
  apply Complex.ext <;> simp

/-- **Variational regularity bridge `H¹₀(a, b; ℂ) → H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)`**:
if `u ∈ H¹₀(a, b; ℂ)` and `f ∈ L²(a, b; ℂ)` satisfy `⟪v', u'⟫_{L²} = ⟪v, f⟫_{L²}` for all
`v ∈ H¹₀(a, b; ℂ)`, then `u` is the image of some `ũ ∈ H²(a, b; ℂ) ∩ H¹₀(a, b; ℂ)` with
`-ũ'' = f`. -/
theorem exists_of_inner_derivL_eq {a b : ℝ} (hab : a < b) (u : H10Complex a b)
    (f : Lp ℂ 2 (volume.restrict (Ioo a b)))
    (hvar : ∀ v : H10Complex a b,
      ⟪H10Complex.derivL a b v, H10Complex.derivL a b u⟫_ℂ = ⟪H10Complex.valueL a b v, f⟫_ℂ) :
    ∃ u₀ : H2H10Complex a b, toH10ComplexL a b u₀ = u ∧ -deriv2L a b u₀ = f := by
  obtain ⟨u₀, hu₀_eq⟩ := exists_neg_deriv2L_eq hab f
  refine ⟨u₀, ?_, hu₀_eq⟩
  let d : H10Complex a b := toH10ComplexL a b u₀ - u
  have hvar_u₀ : ∀ v : H10Complex a b,
      ⟪H10Complex.derivL a b v, H10Complex.derivL a b (toH10ComplexL a b u₀)⟫_ℂ =
        ⟪H10Complex.valueL a b v, f⟫_ℂ := fun v ↦ by
    calc ⟪H10Complex.derivL a b v, H10Complex.derivL a b (toH10ComplexL a b u₀)⟫_ℂ
        = ⟪H10Complex.derivL a b v, deriv1L a b u₀⟫_ℂ := by rw [deriv1L_apply]
      _ = starRingEnd ℂ ⟪deriv1L a b u₀, H10Complex.derivL a b v⟫_ℂ :=
            (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ (-⟪deriv2L a b u₀, H10Complex.valueL a b v⟫_ℂ) := by
            rw [inner_deriv2L_h10 a b u₀ v, neg_neg]
      _ = ⟪H10Complex.valueL a b v, -deriv2L a b u₀⟫_ℂ := by
            rw [map_neg, inner_conj_symm, inner_neg_right]
      _ = ⟪H10Complex.valueL a b v, f⟫_ℂ := by rw [hu₀_eq]
  have hd_inner : ⟪H10Complex.derivL a b d, H10Complex.derivL a b d⟫_ℂ = 0 := by
    have h1 := hvar_u₀ d
    have h2 := hvar d
    have hsub : ⟪H10Complex.derivL a b d,
        H10Complex.derivL a b (toH10ComplexL a b u₀) - H10Complex.derivL a b u⟫_ℂ = 0 := by
      rw [inner_sub_right, h1, h2, sub_self]
    rwa [← map_sub] at hsub
  have hd_norm : ‖H10Complex.derivL a b d‖ = 0 := by
    have hre : ‖H10Complex.derivL a b d‖ ^ 2 = 0 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hd_inner]; simp
    exact sq_eq_zero_iff.mp hre
  have h0 : ‖d‖ = 0 := le_antisymm
    ((H10Complex.norm_le_mul_norm_derivL hab d).trans (by rw [hd_norm, mul_zero]))
    (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Concrete nontriviality witness on `(0, 1)`: there exists `u ∈ H²(0, 1; ℂ) ∩ H¹₀(0, 1; ℂ)`
with `-u'' ≠ 0`. -/
theorem exists_neg_deriv2L_ne_zero :
    ∃ u : H2H10Complex 0 1, -deriv2L 0 1 u ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_nonzero_const_lp_complex_Ioo_zero_one
  obtain ⟨u, hu⟩ := exists_neg_deriv2L_eq (zero_lt_one' ℝ) f
  exact ⟨u, hu.symm ▸ hf⟩

end H2H10Complex

/-! ### Section 2: Clamped fourth-order complex domain `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)` -/

/-- The closed complex subspace `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)` inside `Sobolev.WkpComplex Ω 4`,
cut out by requiring the second-order projection to lie in `w22ZeroSubmodule Ω`. -/
def h4h20Submodule (a b : ℝ) : Submodule ℂ (WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 4) where
  carrier := {w : WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 4 |
    WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 2
        (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3 w) ∈
      w22ZeroSubmodule ⟨Ioo a b, isOpen_Ioo⟩}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, map_zero]
    exact Submodule.zero_mem _
  add_mem' := fun {u v} hu hv ↦ by
    rw [Set.mem_ofPred_eq, map_add, map_add]
    exact Submodule.add_mem _ hu hv
  smul_mem' := fun c {w} hw ↦ by
    rw [Set.mem_ofPred_eq, map_smul, map_smul]
    exact Submodule.smul_mem _ c hw

/-- Definitional unfolding of `Sobolev.h4h20Submodule`. -/
theorem h4h20Submodule_def (a b : ℝ) :
    h4h20Submodule a b =
      (w22ZeroSubmodule ⟨Ioo a b, isOpen_Ioo⟩).comap
        (((WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 2).comp
          (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3) :
            WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 4 →L[ℂ] WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2) :
          WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 4 →ₗ[ℂ] WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
  Submodule.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `Sobolev.h4h20Submodule`. -/
@[simp, grind =]
theorem mem_h4h20Submodule_iff (a b : ℝ) (w : WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 4) :
    w ∈ h4h20Submodule a b ↔
      WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 2
          (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3 w) ∈
        w22ZeroSubmodule ⟨Ioo a b, isOpen_Ioo⟩ :=
  Iff.rfl

/-- Componentwise real/imaginary characterization of `Sobolev.h4h20Submodule`. -/
theorem mem_h4h20Submodule_iff_re_im (a b : ℝ) (w : WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 4) :
    w ∈ h4h20Submodule a b ↔
      Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w.re) ∈
          wkp0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 2 ∧
      Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w.im) ∈
          wkp0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := by
  rw [mem_h4h20Submodule_iff, mem_w22ZeroSubmodule_iff,
    WkpComplex.re_lowerOrderL, WkpComplex.re_lowerOrderL,
    WkpComplex.im_lowerOrderL, WkpComplex.im_lowerOrderL]

/-- `Sobolev.h4h20Submodule` is a closed subspace of
`Sobolev.WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 4`. -/
theorem h4h20Submodule_isClosed (a b : ℝ) :
    IsClosed (h4h20Submodule a b : Set (WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 4)) := by
  have heq : (h4h20Submodule a b : Set (WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 4)) =
      ((WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 2).comp
        (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3)) ⁻¹'
        (w22ZeroSubmodule ⟨Ioo a b, isOpen_Ioo⟩ :
          Set (WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2)) :=
    Set.ext fun w ↦ mem_h4h20Submodule_iff a b w
  rw [heq]
  exact (w22ZeroSubmodule_isClosed ⟨Ioo a b, isOpen_Ioo⟩).preimage
    ((WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 2).comp
      (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3)).continuous

/-- The canonical complex clamped fourth-order Hilbert Sobolev space `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)`
on `(a, b)`. -/
@[ext]
structure H4H20Complex (a b : ℝ) : Type _ where
  /-- Underlying element of `H⁴(a, b; ℂ)`. -/
  val : WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 4
  /-- Clamped boundary membership in `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)`. -/
  mem : val ∈ h4h20Submodule a b

namespace H4H20Complex

/-- Additive commutative group structure on `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)`. -/
instance instAddCommGroup (a b : ℝ) : AddCommGroup (H4H20Complex a b) :=
  let _ : Zero (H4H20Complex a b) := ⟨⟨0, Submodule.zero_mem _⟩⟩
  let _ : Add (H4H20Complex a b) := ⟨fun u v ↦ ⟨u.val + v.val, Submodule.add_mem _ u.mem v.mem⟩⟩
  let _ : Neg (H4H20Complex a b) := ⟨fun u ↦ ⟨-u.val, Submodule.neg_mem _ u.mem⟩⟩
  let _ : Sub (H4H20Complex a b) := ⟨fun u v ↦ ⟨u.val - v.val, Submodule.sub_mem _ u.mem v.mem⟩⟩
  let _ : SMul ℕ (H4H20Complex a b) :=
    ⟨fun n u ↦ ⟨n • u.val, Submodule.smul_of_tower_mem _ n u.mem⟩⟩
  let _ : SMul ℤ (H4H20Complex a b) :=
    ⟨fun n u ↦ ⟨n • u.val, Submodule.smul_of_tower_mem _ n u.mem⟩⟩
  Function.Injective.addCommGroup val (fun _ _ h ↦ H4H20Complex.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)`. -/
instance instModuleComplex (a b : ℝ) : Module ℂ (H4H20Complex a b) :=
  let _ : SMul ℂ (H4H20Complex a b) := ⟨fun c u ↦ ⟨c • u.val, Submodule.smul_mem _ c u.mem⟩⟩
  Function.Injective.module ℂ
    { toFun := val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ H4H20Complex.ext h) (fun _ _ ↦ rfl)

/-- Real vector space structure on `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)`. -/
instance instModuleReal (a b : ℝ) : Module ℝ (H4H20Complex a b) :=
  let _ : SMul ℝ (H4H20Complex a b) :=
    ⟨fun r u ↦ ⟨r • u.val, Submodule.smul_of_tower_mem _ r u.mem⟩⟩
  Function.Injective.module ℝ
    { toFun := val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ H4H20Complex.ext h) (fun _ _ ↦ rfl)

/-- Scalar compatibility between `ℝ` and `ℂ` on `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)`. -/
instance instIsScalarTowerRealComplex (a b : ℝ) : IsScalarTower ℝ ℂ (H4H20Complex a b) where
  smul_assoc r c u := H4H20Complex.ext (smul_assoc r c u.val)

/-- Normed additive commutative group structure on `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)`, induced from
`Sobolev.WkpComplex`. -/
instance instNormedAddCommGroup (a b : ℝ) : NormedAddCommGroup (H4H20Complex a b) :=
  NormedAddCommGroup.induced (H4H20Complex a b) (WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 4)
    ({ toFun := val
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } :
      H4H20Complex a b →+ WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 4)
    (fun _ _ h ↦ H4H20Complex.ext h)

/-- Complex Hilbert inner product structure on `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)`. -/
instance instInnerProductSpace (a b : ℝ) : InnerProductSpace ℂ (H4H20Complex a b) where
  norm_smul_le c u := by
    have h1 : ‖c • u‖ = ‖(c • u).val‖ := rfl
    have h2 : ‖u‖ = ‖u.val‖ := rfl
    have h3 : (c • u).val = c • u.val := rfl
    rw [h1, h2, h3]
    exact norm_smul_le c u.val
  inner u v := ⟪u.val, v.val⟫_ℂ
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.val
  conj_inner_symm u v := inner_conj_symm u.val v.val
  add_left u v w := inner_add_left u.val v.val w.val
  smul_left u v c := inner_smul_left u.val v.val c

/-- Real normed space structure on `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)`. -/
instance instNormedSpaceReal (a b : ℝ) : NormedSpace ℝ (H4H20Complex a b) where
  norm_smul_le r u := by
    have h1 : ‖r • u‖ = ‖(r • u).val‖ := rfl
    have h2 : ‖u‖ = ‖u.val‖ := rfl
    have h3 : (r • u).val = r • u.val := rfl
    rw [h1, h2, h3]
    exact norm_smul_le r u.val

@[simp, grind =] theorem val_zero (a b : ℝ) : (0 : H4H20Complex a b).val = 0 := rfl

@[simp, grind =] theorem val_add {a b : ℝ} (u v : H4H20Complex a b) :
    (u + v).val = u.val + v.val := rfl

@[simp, grind =] theorem val_neg {a b : ℝ} (u : H4H20Complex a b) : (-u).val = -u.val := rfl

@[simp, grind =] theorem val_sub {a b : ℝ} (u v : H4H20Complex a b) :
    (u - v).val = u.val - v.val := rfl

@[simp, grind =] theorem val_smul_real {a b : ℝ} (r : ℝ) (u : H4H20Complex a b) :
    (r • u).val = r • u.val := rfl

@[simp, grind =] theorem val_smul {a b : ℝ} (c : ℂ) (u : H4H20Complex a b) :
    (c • u).val = c • u.val := rfl

/-- The norm on `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)` coincides with the `H⁴(a, b; ℂ)` norm of `w.val`. -/
theorem norm_val {a b : ℝ} (w : H4H20Complex a b) : ‖w‖ = ‖w.val‖ := rfl

private def toSubtypeLinearIsometryEquiv (a b : ℝ) :
    H4H20Complex a b ≃ₗᵢ[ℂ] h4h20Submodule a b where
  toFun w := ⟨w.val, w.mem⟩
  invFun w := ⟨w.val, w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)` is a complete complex Hilbert space. -/
instance instCompleteSpace (a b : ℝ) : CompleteSpace (H4H20Complex a b) :=
  let _ : CompleteSpace (h4h20Submodule a b) := (h4h20Submodule_isClosed a b).completeSpace_coe
  (Equiv.toUniformEquivOfIsUniformInducing
    (toSubtypeLinearIsometryEquiv a b).toEquiv
    (toSubtypeLinearIsometryEquiv a b).isometry.isUniformInducing
    ).completeSpace_iff.mpr inferInstance

private def valL (a b : ℝ) : H4H20Complex a b →L[ℂ] WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 4 :=
  (h4h20Submodule a b).subtypeL.comp
    (toSubtypeLinearIsometryEquiv a b).toLinearIsometry.toContinuousLinearMap

/-- Continuous `ℂ`-linear value embedding `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
def valueL (a b : ℝ) : H4H20Complex a b →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  (WkpComplex.valueL ⟨Ioo a b, isOpen_Ioo⟩ 4).comp (valL a b)

/-- Evaluation of `Sobolev.H4H20Complex.valueL` in terms of `Sobolev.WkpComplex.valueL`. -/
@[grind =]
theorem valueL_apply (a b : ℝ) (w : H4H20Complex a b) :
    valueL a b w = WkpComplex.valueL ⟨Ioo a b, isOpen_Ioo⟩ 4 w.val := by
  unfold valueL valL; rfl

/-- Continuous `ℂ`-linear inclusion `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ) →L[ℂ] H²₀(a, b; ℂ)`. -/
def toH20ComplexL (a b : ℝ) : H4H20Complex a b →L[ℂ] H20Complex a b :=
  let L := (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 2).comp
    (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3)
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨L w.val, (mem_h4h20Submodule_iff a b w.val).mp w.mem⟩
      map_add' := fun u v ↦ H20Complex.ext (map_add L u.val v.val)
      map_smul' := fun c u ↦ H20Complex.ext (map_smul L c u.val) }
    ‖L‖ fun w ↦ by
      change ‖L w.val‖ ≤ ‖L‖ * ‖w.val‖
      exact L.le_opNorm w.val

/-- Underlying `H²(a, b; ℂ)` element of `Sobolev.H4H20Complex.toH20ComplexL`. -/
@[grind =]
theorem toH20ComplexL_apply (a b : ℝ) (w : H4H20Complex a b) :
    (toH20ComplexL a b w).val =
      WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 2
        (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3 w.val) := by
  unfold toH20ComplexL; rfl

/-- Continuous `ℂ`-linear weak first derivative `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
def deriv1L (a b : ℝ) : H4H20Complex a b →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  (H20Complex.deriv1L a b).comp (toH20ComplexL a b)

/-- Definitional unfolding of `Sobolev.H4H20Complex.deriv1L`. -/
theorem deriv1L_def (a b : ℝ) :
    deriv1L a b = (H20Complex.deriv1L a b).comp (toH20ComplexL a b) := by
  rw [deriv1L]

/-- Evaluation of `Sobolev.H4H20Complex.deriv1L` via `Sobolev.H20Complex.deriv1L`. -/
@[grind =]
theorem deriv1L_apply (a b : ℝ) (w : H4H20Complex a b) :
    deriv1L a b w = H20Complex.deriv1L a b (toH20ComplexL a b w) := by
  rw [deriv1L_def]; rfl

/-- Continuous `ℂ`-linear weak second derivative
`H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
def deriv2L (a b : ℝ) : H4H20Complex a b →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  (H20Complex.deriv2L a b).comp (toH20ComplexL a b)

/-- Definitional unfolding of `Sobolev.H4H20Complex.deriv2L`. -/
theorem deriv2L_def (a b : ℝ) :
    deriv2L a b = (H20Complex.deriv2L a b).comp (toH20ComplexL a b) := by
  rw [deriv2L]

/-- Evaluation of `Sobolev.H4H20Complex.deriv2L` via `Sobolev.H20Complex.deriv2L`. -/
@[grind =]
theorem deriv2L_apply (a b : ℝ) (w : H4H20Complex a b) :
    deriv2L a b w = H20Complex.deriv2L a b (toH20ComplexL a b w) := by
  rw [deriv2L_def]; rfl

/-- Continuous `ℂ`-linear weak third derivative `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
def deriv3L (a b : ℝ) : H4H20Complex a b →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  ((WkpComplex.derivL ⟨Ioo a b, isOpen_Ioo⟩ 2).comp
    (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3)).comp (valL a b)

/-- Evaluation of `Sobolev.H4H20Complex.deriv3L` via `Sobolev.WkpComplex.derivL`. -/
@[grind =]
theorem deriv3L_apply (a b : ℝ) (w : H4H20Complex a b) :
    deriv3L a b w =
      WkpComplex.derivL ⟨Ioo a b, isOpen_Ioo⟩ 2
        (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3 w.val) := by
  unfold deriv3L valL; rfl

/-- Continuous `ℂ`-linear weak fourth derivative
`H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
def deriv4L (a b : ℝ) : H4H20Complex a b →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  (WkpComplex.derivL ⟨Ioo a b, isOpen_Ioo⟩ 3).comp (valL a b)

/-- Evaluation of `Sobolev.H4H20Complex.deriv4L` via `Sobolev.WkpComplex.derivL`. -/
@[grind =]
theorem deriv4L_apply (a b : ℝ) (w : H4H20Complex a b) :
    deriv4L a b w = WkpComplex.derivL ⟨Ioo a b, isOpen_Ioo⟩ 3 w.val := by
  unfold deriv4L valL; rfl

/-- The inclusion `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ) → H²₀(a, b; ℂ)` preserves `L²(a, b; ℂ)` values. -/
@[simp, grind =]
theorem valueL_toH20ComplexL (a b : ℝ) (w : H4H20Complex a b) :
    H20Complex.valueL a b (toH20ComplexL a b w) = valueL a b w := Lp.ext <| by
  have hre : (toH20ComplexL a b w).val.re = Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w.val.re) :=
    (congrArg WkpComplex.re (toH20ComplexL_apply a b w)).trans
      ((WkpComplex.re_lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 2 _).trans
        (congrArg (Wkp.lowerOrder 2) (WkpComplex.re_lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3 w.val)))
  have him : (toH20ComplexL a b w).val.im = Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w.val.im) :=
    (congrArg WkpComplex.im (toH20ComplexL_apply a b w)).trans
      ((WkpComplex.im_lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 2 _).trans
        (congrArg (Wkp.lowerOrder 2) (WkpComplex.im_lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3 w.val)))
  have hvre :
      Wkp.value 4 w.val.re = Wkp.value 2 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w.val.re)) :=
    (Wkp.value_succ 3 w.val.re).trans (Wkp.value_succ 2 (Wkp.lowerOrder 3 w.val.re))
  have hvim :
      Wkp.value 4 w.val.im = Wkp.value 2 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w.val.im)) :=
    (Wkp.value_succ 3 w.val.im).trans (Wkp.value_succ 2 (Wkp.lowerOrder 3 w.val.im))
  filter_upwards [WkpComplex.valueL_apply_ae ⟨Ioo a b, isOpen_Ioo⟩ 2 (toH20ComplexL a b w).val,
    WkpComplex.valueL_apply_ae ⟨Ioo a b, isOpen_Ioo⟩ 4 w.val] with x h1 h2
  have h1' : H20Complex.valueL a b (toH20ComplexL a b w) x =
      (Wkp.value 2 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w.val.re)) x : ℂ) +
        Complex.I * (Wkp.value 2 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w.val.im)) x : ℂ) := by
    rw [H20Complex.valueL_apply, h1, hre, him]
  have h2' : valueL a b w x =
      (Wkp.value 2 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w.val.re)) x : ℂ) +
        Complex.I * (Wkp.value 2 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w.val.im)) x : ℂ) := by
    rw [valueL_apply, h2, hvre, hvim]
  exact h1'.trans h2'.symm

/-- The inclusion `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ) → H²₀(a, b; ℂ)` preserves weak first
derivatives. -/
@[simp, grind =]
theorem deriv1L_toH20ComplexL (a b : ℝ) (w : H4H20Complex a b) :
    H20Complex.deriv1L a b (toH20ComplexL a b w) = deriv1L a b w :=
  (deriv1L_apply a b w).symm

/-- The inclusion `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ) → H²₀(a, b; ℂ)` preserves weak second
derivatives. -/
@[simp, grind =]
theorem deriv2L_toH20ComplexL (a b : ℝ) (w : H4H20Complex a b) :
    H20Complex.deriv2L a b (toH20ComplexL a b w) = deriv2L a b w :=
  (deriv2L_apply a b w).symm

/-- The value embedding `Sobolev.H4H20Complex.valueL` is injective. -/
theorem valueL_injective (a b : ℝ) : Function.Injective (valueL a b) := fun u v h ↦ by
  rw [valueL_apply, valueL_apply] at h
  exact H4H20Complex.ext (WkpComplex.valueL_injective ⟨Ioo a b, isOpen_Ioo⟩ 4 h)

/-- The inclusion `Sobolev.H4H20Complex.toH20ComplexL` is injective. -/
theorem toH20ComplexL_injective (a b : ℝ) : Function.Injective (toH20ComplexL a b) :=
  fun _ _ h ↦ valueL_injective a b <| by
    rw [← valueL_toH20ComplexL, h, valueL_toH20ComplexL]

/-- Exact squared-norm decomposition on `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)`:
`‖w‖² = ‖w‖_{L²}² + ‖w'‖_{L²}² + ‖w''‖_{L²}² + ‖w'''‖_{L²}² + ‖w''''‖_{L²}²`. -/
theorem norm_sq_eq (a b : ℝ) (w : H4H20Complex a b) :
    ‖w‖ ^ 2 = ‖valueL a b w‖ ^ 2 + ‖deriv1L a b w‖ ^ 2 + ‖deriv2L a b w‖ ^ 2 +
      ‖deriv3L a b w‖ ^ 2 + ‖deriv4L a b w‖ ^ 2 := by
  have h1 : ‖w.val‖ ^ 2 =
      ‖WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3 w.val‖ ^ 2 + ‖deriv4L a b w‖ ^ 2 :=
    (WkpComplex.norm_sq_succ ⟨Ioo a b, isOpen_Ioo⟩ 3 w.val).trans
      (congrArg (fun x ↦ ‖WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3 w.val‖ ^ 2 + ‖x‖ ^ 2)
        (deriv4L_apply a b w).symm)
  have hlo : ‖WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 2
      (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3 w.val)‖ ^ 2 = ‖toH20ComplexL a b w‖ ^ 2 :=
    congrArg (fun x ↦ ‖x‖ ^ 2) (toH20ComplexL_apply a b w).symm
  have h2 : ‖WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3 w.val‖ ^ 2 =
      ‖toH20ComplexL a b w‖ ^ 2 + ‖deriv3L a b w‖ ^ 2 :=
    (WkpComplex.norm_sq_succ ⟨Ioo a b, isOpen_Ioo⟩ 2
      (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3 w.val)).trans
      (congrArg₂ (· + ·) hlo (congrArg (fun x ↦ ‖x‖ ^ 2) (deriv3L_apply a b w).symm))
  have h3_raw := H20Complex.norm_sq_eq a b (toH20ComplexL a b w)
  have h3 : ‖toH20ComplexL a b w‖ ^ 2 =
      ‖valueL a b w‖ ^ 2 + ‖deriv1L a b w‖ ^ 2 + ‖deriv2L a b w‖ ^ 2 :=
    h3_raw.trans <| congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (congrArg (fun x ↦ ‖x‖ ^ 2) (valueL_toH20ComplexL a b w))
        (congrArg (fun x ↦ ‖x‖ ^ 2) (deriv1L_toH20ComplexL a b w)))
      (congrArg (fun x ↦ ‖x‖ ^ 2) (deriv2L_toH20ComplexL a b w))
  have hw : ‖w‖ ^ 2 = ‖w.val‖ ^ 2 := rfl
  linarith

/-- **Fourth-order complex integration by parts** between `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)` and
`H²₀(a, b; ℂ)`: `⟪w'''', z⟫_{L²} = ⟪w'', z''⟫_{L²}`. -/
theorem inner_deriv4L_h20 {a b : ℝ} (hab : a < b) (w : H4H20Complex a b) (z : H20Complex a b) :
    ⟪deriv4L a b w, H20Complex.valueL a b z⟫_ℂ = ⟪deriv2L a b w, H20Complex.deriv2L a b z⟫_ℂ := by
  let w₃ : TauCeti.W12Complex (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ :=
    WkpComplex.iteratedDerivToW12L ⟨Ioo a b, isOpen_Ioo⟩ 2 w.val
  let w₂ : TauCeti.W12Complex (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ :=
    WkpComplex.iteratedDerivToW12L ⟨Ioo a b, isOpen_Ioo⟩ 1
      (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3 w.val)
  have hw₃_val : TauCeti.W12Complex.value w₃ = deriv3L a b w :=
    (value_iteratedDerivToW12L_eq ⟨Ioo a b, isOpen_Ioo⟩ 2 w.val).trans (deriv3L_apply a b w).symm
  have hw₃_der : W12Complex.derivL ⟨Ioo a b, isOpen_Ioo⟩ w₃ = deriv4L a b w :=
    (derivL_iteratedDerivToW12L_eq ⟨Ioo a b, isOpen_Ioo⟩ 2 w.val).trans (deriv4L_apply a b w).symm
  have hw₂_val : TauCeti.W12Complex.value w₂ = deriv2L a b w :=
    (value_iteratedDerivToW12L_eq ⟨Ioo a b, isOpen_Ioo⟩ 1
        (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3 w.val)).trans
      ((congrArg (WkpComplex.derivL ⟨Ioo a b, isOpen_Ioo⟩ 1) (toH20ComplexL_apply a b w).symm).trans
        ((H20Complex.deriv2L_apply a b (toH20ComplexL a b w)).symm.trans
          (deriv2L_apply a b w).symm))
  have hw₂_der : W12Complex.derivL ⟨Ioo a b, isOpen_Ioo⟩ w₂ = deriv3L a b w :=
    (derivL_iteratedDerivToW12L_eq ⟨Ioo a b, isOpen_Ioo⟩ 1
      (WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 3 w.val)).trans (deriv3L_apply a b w).symm
  have hz1_val : TauCeti.W12Complex.value (H20Complex.toH10ComplexL a b z).val =
      H20Complex.valueL a b z :=
    (H10Complex.valueL_apply a b (H20Complex.toH10ComplexL a b z)).symm.trans
      (H20Complex.valueL_toH10ComplexL a b z)
  have hz1_der : W12Complex.derivL ⟨Ioo a b, isOpen_Ioo⟩ (H20Complex.toH10ComplexL a b z).val =
      H20Complex.deriv1L a b z :=
    (H10Complex.derivL_apply a b (H20Complex.toH10ComplexL a b z)).symm.trans
      (H20Complex.deriv1L_apply a b z).symm
  have hz2_val : TauCeti.W12Complex.value (H20Complex.derivToH10ComplexL hab z).val =
      H20Complex.deriv1L a b z :=
    (H10Complex.valueL_apply a b (H20Complex.derivToH10ComplexL hab z)).symm.trans
      (H20Complex.valueL_derivToH10ComplexL hab z)
  have hz2_der : W12Complex.derivL ⟨Ioo a b, isOpen_Ioo⟩
      (H20Complex.derivToH10ComplexL hab z).val = H20Complex.deriv2L a b z :=
    (H10Complex.derivL_apply a b (H20Complex.derivToH10ComplexL hab z)).symm.trans
      (H20Complex.derivL_derivToH10ComplexL hab z)
  let ip : Lp ℂ 2 (volume.restrict (Ioo a b)) → Lp ℂ 2 (volume.restrict (Ioo a b)) → ℂ :=
    fun x y ↦ ⟪x, y⟫_ℂ
  have hibp1_raw := W12Complex.inner_value_deriv_eq_neg_of_mem_w12Zero
    (H20Complex.toH10ComplexL a b z).mem w₃
  have hibp1 : ⟪H20Complex.valueL a b z, deriv4L a b w⟫_ℂ =
      -⟪H20Complex.deriv1L a b z, deriv3L a b w⟫_ℂ :=
    (congrArg₂ ip hz1_val.symm hw₃_der.symm).trans
      (hibp1_raw.trans (congrArg Neg.neg (congrArg₂ ip hz1_der hw₃_val)))
  have hibp2_raw := W12Complex.inner_value_deriv_eq_neg_of_mem_w12Zero
    (H20Complex.derivToH10ComplexL hab z).mem w₂
  have hibp2 : ⟪H20Complex.deriv1L a b z, deriv3L a b w⟫_ℂ =
      -⟪H20Complex.deriv2L a b z, deriv2L a b w⟫_ℂ :=
    (congrArg₂ ip hz2_val.symm hw₂_der.symm).trans
      (hibp2_raw.trans (congrArg Neg.neg (congrArg₂ ip hz2_der hw₂_val)))
  have hstep1 : ⟪deriv4L a b w, H20Complex.valueL a b z⟫_ℂ =
      -⟪deriv3L a b w, H20Complex.deriv1L a b z⟫_ℂ :=
    (inner_conj_symm _ _).symm.trans
      ((congrArg (starRingEnd ℂ) hibp1).trans
        ((map_neg _ _).trans (congrArg Neg.neg (inner_conj_symm _ _))))
  have hstep2 : ⟪deriv3L a b w, H20Complex.deriv1L a b z⟫_ℂ =
      -⟪deriv2L a b w, H20Complex.deriv2L a b z⟫_ℂ :=
    (inner_conj_symm _ _).symm.trans
      ((congrArg (starRingEnd ℂ) hibp2).trans
        ((map_neg _ _).trans (congrArg Neg.neg (inner_conj_symm _ _))))
  exact hstep1.trans ((congrArg Neg.neg hstep2).trans (neg_neg _))

/-- `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)` embeds densely into `H²₀(a, b; ℂ)` via
`Sobolev.H4H20Complex.toH20ComplexL`. -/
theorem denseRange_toH20ComplexL (a b : ℝ) : DenseRange (toH20ComplexL a b) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  change Dense (Set.range (toH20ComplexL a b))
  rw [Metric.dense_iff]; intro z ε hε
  obtain ⟨hre, him⟩ := (mem_w22ZeroSubmodule_iff Ω z.val).mp z.mem
  have hre_cl : z.val.re ∈
      closure (Set.range (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2)) := by
    rwa [← coe_wkp0Submodule 2]
  have him_cl : z.val.im ∈
      closure (Set.range (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2)) := by
    rwa [← coe_wkp0Submodule 2]
  obtain ⟨_, ⟨φRe, rfl⟩, hdRe⟩ := (Metric.mem_closure_iff.mp hre_cl) (ε / 2) (half_pos hε)
  obtain ⟨_, ⟨φIm, rfl⟩, hdIm⟩ := (Metric.mem_closure_iff.mp him_cl) (ε / 2) (half_pos hε)
  let gRe := Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φRe
  let gIm := Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φIm
  let wRaw : WkpComplex Ω 4 :=
    WkpComplex.mk (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 4 φRe)
      (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 4 φIm)
  have hre_lo : Wkp.lowerOrder 2 (Wkp.lowerOrder 3 wRaw.re) = gRe := by
    rw [WkpComplex.re_mk, Wkp.lowerOrder_ofTestFunctionₗ, Wkp.lowerOrder_ofTestFunctionₗ]
  have him_lo : Wkp.lowerOrder 2 (Wkp.lowerOrder 3 wRaw.im) = gIm := by
    rw [WkpComplex.im_mk, Wkp.lowerOrder_ofTestFunctionₗ, Wkp.lowerOrder_ofTestFunctionₗ]
  have hwMem : wRaw ∈ h4h20Submodule a b :=
    (mem_h4h20Submodule_iff_re_im a b wRaw).mpr
      ⟨hre_lo ▸ Wkp.ofTestFunctionₗ_mem_wkp0Submodule 2 φRe,
        him_lo ▸ Wkp.ofTestFunctionₗ_mem_wkp0Submodule 2 φIm⟩
  let w : H4H20Complex a b := ⟨wRaw, hwMem⟩
  refine ⟨toH20ComplexL a b w, ?_, ⟨w, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  rw [dist_eq_norm] at hdRe hdIm
  have hnorm : ‖toH20ComplexL a b w - z‖ ≤ ‖gRe - z.val.re‖ + ‖gIm - z.val.im‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      change ‖(toH20ComplexL a b w).val - z.val‖ ^ 2 ≤ _
      rw [WkpComplex.norm_sq_eq]
      have hre' : ((toH20ComplexL a b w).val - z.val).re = gRe - z.val.re := by
        change (toH20ComplexL a b w).val.re - z.val.re = _
        rw [toH20ComplexL_apply, WkpComplex.re_lowerOrderL, WkpComplex.re_lowerOrderL, hre_lo]
      have him' : ((toH20ComplexL a b w).val - z.val).im = gIm - z.val.im := by
        change (toH20ComplexL a b w).val.im - z.val.im = _
        rw [toH20ComplexL_apply, WkpComplex.im_lowerOrderL, WkpComplex.im_lowerOrderL, him_lo]
      rw [hre', him']
      nlinarith [norm_nonneg (gRe - z.val.re), norm_nonneg (gIm - z.val.im)]
  rw [norm_sub_rev] at hdRe hdIm
  linarith

/-- `H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)` embeds densely into `L²(a, b; ℂ)` via
`Sobolev.H4H20Complex.valueL`. -/
theorem denseRange_valueL (a b : ℝ) : DenseRange (valueL a b) := by
  have heq : (valueL a b : H4H20Complex a b → Lp ℂ 2 (volume.restrict (Ioo a b))) =
      (H20Complex.valueL a b) ∘ (toH20ComplexL a b) :=
    funext fun w ↦ (valueL_toH20ComplexL a b w).symm
  rw [heq]
  exact (H20Complex.denseRange_valueL a b).comp (denseRange_toH20ComplexL a b)
    (H20Complex.valueL a b).continuous

/-- **One-dimensional complex clamped biharmonic surjectivity (`w'''' = f` with `w ∈ H⁴ ∩ H²₀`)**:
for every `a < b` and `f ∈ L²(a, b; ℂ)`, there exists `w ∈ H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)` with
`deriv4L a b w = f`. -/
theorem exists_deriv4L_eq {a b : ℝ} (hab : a < b)
    (f : Lp ℂ 2 (volume.restrict (Ioo a b))) :
    ∃ w : H4H20Complex a b, deriv4L a b w = f := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let fRe : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    Complex.reCLM.compLpL 2 (volume.restrict (Ioo a b)) f
  let fIm : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    Complex.imCLM.compLpL 2 (volume.restrict (Ioo a b)) f
  obtain ⟨wRe, hwRe_mem, hwRe_d4⟩ :=
    Sobolev.exists_four_mem_wkp0Submodule_and_scalarDerivL_eq hab fRe
  obtain ⟨wIm, hwIm_mem, hwIm_d4⟩ :=
    Sobolev.exists_four_mem_wkp0Submodule_and_scalarDerivL_eq hab fIm
  let wRaw : WkpComplex Ω 4 := WkpComplex.mk wRe wIm
  have hwMem : wRaw ∈ h4h20Submodule a b :=
    (mem_h4h20Submodule_iff_re_im a b wRaw).mpr ⟨hwRe_mem, hwIm_mem⟩
  let w : H4H20Complex a b := ⟨wRaw, hwMem⟩
  refine ⟨w, Lp.ext ?_⟩
  filter_upwards [WkpComplex.derivL_apply_ae Ω 3 wRaw,
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Ioo a b)) f,
    Complex.imCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Ioo a b)) f] with x hder hr hi
  rw [deriv4L_apply, hder, WkpComplex.re_mk, WkpComplex.im_mk, hwRe_d4, hwIm_d4, hr, hi,
    Complex.reCLM_apply, Complex.imCLM_apply]
  exact Complex.ext (by simp) (by simp)

/-- **Variational regularity bridge `H²₀(a, b; ℂ) → H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)`**:
if `w ∈ H²₀(a, b; ℂ)` and `f ∈ L²(a, b; ℂ)` satisfy `⟪z'', w''⟫_{L²} = ⟪z, f⟫_{L²}` for all
`z ∈ H²₀(a, b; ℂ)`, then `w` is the image of some `w̃ ∈ H⁴(a, b; ℂ) ∩ H²₀(a, b; ℂ)` with
`w̃'''' = f`. -/
theorem exists_of_inner_deriv2L_eq {a b : ℝ} (hab : a < b) (w : H20Complex a b)
    (f : Lp ℂ 2 (volume.restrict (Ioo a b)))
    (hvar : ∀ z : H20Complex a b,
      ⟪H20Complex.deriv2L a b z, H20Complex.deriv2L a b w⟫_ℂ = ⟪H20Complex.valueL a b z, f⟫_ℂ) :
    ∃ w₀ : H4H20Complex a b, toH20ComplexL a b w₀ = w ∧ deriv4L a b w₀ = f := by
  obtain ⟨w₀, hw₀_eq⟩ := exists_deriv4L_eq hab f
  refine ⟨w₀, ?_, hw₀_eq⟩
  let d : H20Complex a b := toH20ComplexL a b w₀ - w
  have hvar_w₀ : ∀ z : H20Complex a b,
      ⟪H20Complex.deriv2L a b z, H20Complex.deriv2L a b (toH20ComplexL a b w₀)⟫_ℂ =
        ⟪H20Complex.valueL a b z, f⟫_ℂ := fun z ↦ by
    calc ⟪H20Complex.deriv2L a b z, H20Complex.deriv2L a b (toH20ComplexL a b w₀)⟫_ℂ
        = ⟪H20Complex.deriv2L a b z, deriv2L a b w₀⟫_ℂ := by rw [deriv2L_toH20ComplexL]
      _ = starRingEnd ℂ ⟪deriv2L a b w₀, H20Complex.deriv2L a b z⟫_ℂ :=
            (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪deriv4L a b w₀, H20Complex.valueL a b z⟫_ℂ := by
            rw [inner_deriv4L_h20 hab w₀ z]
      _ = ⟪H20Complex.valueL a b z, deriv4L a b w₀⟫_ℂ := inner_conj_symm _ _
      _ = ⟪H20Complex.valueL a b z, f⟫_ℂ := by rw [hw₀_eq]
  have hd_inner : ⟪H20Complex.deriv2L a b d, H20Complex.deriv2L a b d⟫_ℂ = 0 := by
    have h1 := hvar_w₀ d
    have h2 := hvar d
    have hsub : ⟪H20Complex.deriv2L a b d,
        H20Complex.deriv2L a b (toH20ComplexL a b w₀) - H20Complex.deriv2L a b w⟫_ℂ = 0 := by
      rw [inner_sub_right, h1, h2, sub_self]
    rwa [← map_sub] at hsub
  have hd_norm : ‖H20Complex.deriv2L a b d‖ = 0 := by
    have hre : ‖H20Complex.deriv2L a b d‖ ^ 2 = 0 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hd_inner]; simp
    exact sq_eq_zero_iff.mp hre
  have h0 : ‖d‖ = 0 := le_antisymm
    ((H20Complex.norm_le_mul_norm_deriv2L hab d).trans (by rw [hd_norm, mul_zero]))
    (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Concrete nontriviality witness on `(0, 1)`: there exists `w ∈ H⁴(0, 1; ℂ) ∩ H²₀(0, 1; ℂ)`
with `w'''' ≠ 0`. -/
theorem exists_deriv4L_ne_zero :
    ∃ w : H4H20Complex 0 1, deriv4L 0 1 w ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_nonzero_const_lp_complex_Ioo_zero_one
  obtain ⟨w, hw⟩ := exists_deriv4L_eq (zero_lt_one' ℝ) f
  exact ⟨w, hw.symm ▸ hf⟩

end H4H20Complex

end Sobolev

end
