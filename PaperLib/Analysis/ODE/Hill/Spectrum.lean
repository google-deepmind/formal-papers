/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Sobolev.PeriodicReal.Embedding
public import PaperLib.Analysis.ODE.Hill.FloquetMonodromy
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Spectral Theory and Fredholm Alternative for Periodic Hill Operators

This module develops the self-adjoint spectral theory, orthonormal eigenbasis expansion, and
Fredholm alternative for the periodic Hill operator `L_Q u := -u'' + Q u` on
`H²_per([0, L]) ⊂ L²(AddCircle L)` with continuous potential `Q : C(AddCircle L, ℝ)` and
period `L > 0`.

## Main declarations

* **Hill operator and quadratic form**:
  `HillOperator.hillOp`, `HillOperator.hillForm`, `HillOperator.hillOp_def`,
  `HillOperator.hillOp_apply`, `HillOperator.hillForm_def`, `HillOperator.hillForm_apply`,
  `HillOperator.hillForm_symm`, `HillOperator.inner_hillOp_left`,
  `HillOperator.inner_hillOp_comm`, `HillOperator.hillForm_eq_integral_of_lifts`,
  `HillOperator.hillOp_eq_zero_iff_isHillSol`, `HillOperator.contDiff_two_of_forall_hillForm_eq`.
* **Lax--Milgram shifted resolvent**:
  `HillOperator.hillShiftedResolvent`, `HillOperator.isCompactOperator_hillShiftedResolvent`,
  `HillOperator.isSymmetric_hillShiftedResolvent`, `HillOperator.inner_hillShiftedResolvent_pos`,
  `HillOperator.hillForm_hillShiftedResolvent`, `HillOperator.hillShiftedResolvent_mem_periodicH2`,
  `HillOperator.hillShiftedResolvent_eq_iff`.
* **Discrete spectrum, orthonormal eigenbasis, and Fredholm alternative**:
  `HillOperator.hillEigenvalue`, `HillOperator.hillEigenfunction`,
  `HillOperator.monotone_hillEigenvalue`, `HillOperator.tendsto_hillEigenvalue_atTop`,
  `HillOperator.hillEigenvalue_bddBelow`, `HillOperator.orthonormal_hillEigenfunction`,
  `HillOperator.hillEigenbasis`, `HillOperator.hillEigenbasis_apply`,
  `HillOperator.hillOp_hillEigenfunction`, `HillOperator.hillForm_hillEigenfunction_right`,
  `HillOperator.isHillSol_hillEigenfunction`, `HillOperator.isHillSol_hillEigenfunction_lift`,
  `HillOperator.hillForm_eq_tsum`, `HillOperator.mem_range_hillOp_iff`,
  `HillOperator.exists_contDiff_hillOp_eq_of_ortho`.

## References

* Giovana Alves, Fábio Natali, *Monotonicity of the period map for the equation
  $-\varphi''+\varphi-\varphi^{k}=0$*, arXiv:2212.07561 (2022) (source licensed under CC BY
  4.0).
-/
public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped InnerProductSpace Real Topology

namespace HillOperator

/-! ### 1. Hill operator, quadratic form, and weak elliptic regularity -/

section OperatorAndForm

variable (L : ℝ) [hL : Fact (0 < L)] (Q : C(AddCircle L, ℝ))

/-- The periodic Hill differential operator `u ↦ -u'' + Q u` from `H²_per([0, L])` to
`L²(AddCircle L)`. -/
def hillOp :
    AddCircle.PeriodicH L 2 →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  -(AddCircle.PeriodicH.derivCLM L 2 2) +
    (AddCircle.mulContL2 L Q) ∘L (AddCircle.PeriodicH.toL2 L 2)

/-- Function-level unfolding of `HillOperator.hillOp`. -/
theorem hillOp_def :
    hillOp L Q = -(AddCircle.PeriodicH.derivCLM L 2 2) +
      (AddCircle.mulContL2 L Q) ∘L (AddCircle.PeriodicH.toL2 L 2) := by
  unfold hillOp; rfl

/-- Pointwise evaluation of `HillOperator.hillOp`. -/
@[simp, grind =]
theorem hillOp_apply (u : AddCircle.PeriodicH L 2) :
    hillOp L Q u = -(u.deriv 2) + AddCircle.mulContL2 L Q u.val := by
  rw [hillOp_def]
  simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    AddCircle.PeriodicH.derivCLM_apply, AddCircle.PeriodicH.toL2_apply]

/-- The symmetric bilinear quadratic form `⟪u', v'⟫_{L²} + ⟪Q u, v⟫_{L²}` associated with the
periodic Hill operator on `H¹_per([0, L])`. -/
def hillForm (u v : AddCircle.PeriodicH L 1) : ℝ :=
  ⟪u.deriv 1, v.deriv 1⟫_ℝ + ⟪AddCircle.mulContL2 L Q u.val, v.val⟫_ℝ

/-- Function-level unfolding of `HillOperator.hillForm`. -/
theorem hillForm_def :
    hillForm L Q =
      fun u v ↦ ⟪u.deriv 1, v.deriv 1⟫_ℝ + ⟪AddCircle.mulContL2 L Q u.val, v.val⟫_ℝ := by
  unfold hillForm; rfl

/-- Evaluation of `HillOperator.hillForm`. -/
@[simp, grind =]
theorem hillForm_apply (u v : AddCircle.PeriodicH L 1) :
    hillForm L Q u v = ⟪u.deriv 1, v.deriv 1⟫_ℝ + ⟪AddCircle.mulContL2 L Q u.val, v.val⟫_ℝ := by
  unfold hillForm; rfl

/-- Symmetry of `HillOperator.hillForm`. -/
theorem hillForm_symm (u v : AddCircle.PeriodicH L 1) :
    hillForm L Q u v = hillForm L Q v u := by
  simp only [hillForm_apply]
  rw [real_inner_comm (u.deriv 1), AddCircle.inner_mulContL2_left, real_inner_comm u.val]

theorem hillForm_zero_left (v : AddCircle.PeriodicH L 1) : hillForm L Q 0 v = 0 := by
  simp [hillForm_apply]

theorem hillForm_zero_right (u : AddCircle.PeriodicH L 1) : hillForm L Q u 0 = 0 := by
  simp [hillForm_apply]

theorem hillForm_add_left (u₁ u₂ v : AddCircle.PeriodicH L 1) :
    hillForm L Q (u₁ + u₂) v = hillForm L Q u₁ v + hillForm L Q u₂ v := by
  simp only [hillForm_apply, AddCircle.PeriodicH.deriv_add, AddCircle.PeriodicH.val_add,
    map_add, inner_add_left]; ring

theorem hillForm_add_right (u v₁ v₂ : AddCircle.PeriodicH L 1) :
    hillForm L Q u (v₁ + v₂) = hillForm L Q u v₁ + hillForm L Q u v₂ := by
  rw [hillForm_symm, hillForm_add_left, hillForm_symm L Q u v₁, hillForm_symm L Q u v₂]

theorem hillForm_neg_left (u v : AddCircle.PeriodicH L 1) :
    hillForm L Q (-u) v = -hillForm L Q u v := by
  simp only [hillForm_apply, AddCircle.PeriodicH.deriv_neg, AddCircle.PeriodicH.val_neg,
    map_neg, inner_neg_left]; ring

theorem hillForm_neg_right (u v : AddCircle.PeriodicH L 1) :
    hillForm L Q u (-v) = -hillForm L Q u v := by
  rw [hillForm_symm, hillForm_neg_left, hillForm_symm]

theorem hillForm_sub_left (u₁ u₂ v : AddCircle.PeriodicH L 1) :
    hillForm L Q (u₁ - u₂) v = hillForm L Q u₁ v - hillForm L Q u₂ v := by
  rw [sub_eq_add_neg, hillForm_add_left, hillForm_neg_left, sub_eq_add_neg]

theorem hillForm_sub_right (u v₁ v₂ : AddCircle.PeriodicH L 1) :
    hillForm L Q u (v₁ - v₂) = hillForm L Q u v₁ - hillForm L Q u v₂ := by
  rw [sub_eq_add_neg, hillForm_add_right, hillForm_neg_right, sub_eq_add_neg]

theorem hillForm_smul_left (c : ℝ) (u v : AddCircle.PeriodicH L 1) :
    hillForm L Q (c • u) v = c * hillForm L Q u v := by
  simp only [hillForm_apply, AddCircle.PeriodicH.deriv_smul, AddCircle.PeriodicH.val_smul,
    map_smul, inner_smul_left, RCLike.conj_to_real]; ring

theorem hillForm_smul_right (c : ℝ) (u v : AddCircle.PeriodicH L 1) :
    hillForm L Q u (c • v) = c * hillForm L Q u v := by
  rw [hillForm_symm, hillForm_smul_left, hillForm_symm]

private theorem norm_sq_one_eq_val_add_deriv (u : AddCircle.PeriodicH L 1) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ‖u.deriv 1‖ ^ 2 := by
  rw [AddCircle.PeriodicH.norm_sq_eq]; simp

/-- Boundedness of `HillOperator.hillForm` in the `H¹_per` norm. -/
theorem abs_hillForm_le (u v : AddCircle.PeriodicH L 1) :
    |hillForm L Q u v| ≤ max 1 ‖Q‖ * ‖u‖ * ‖v‖ := by
  rw [hillForm_apply]
  have hcs1 : |⟪u.deriv 1, v.deriv 1⟫_ℝ| ≤ ‖u.deriv 1‖ * ‖v.deriv 1‖ :=
    abs_real_inner_le_norm _ _
  have hcs2 : |⟪AddCircle.mulContL2 L Q u.val, v.val⟫_ℝ| ≤ ‖Q‖ * ‖u.val‖ * ‖v.val‖ :=
    (abs_real_inner_le_norm _ _).trans <| by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (AddCircle.norm_mulContL2_apply_le L Q u.val) (norm_nonneg _)
  have hcs2d : ‖u.deriv 1‖ * ‖v.deriv 1‖ + ‖u.val‖ * ‖v.val‖ ≤ ‖u‖ * ‖v‖ := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, norm_sq_one_eq_val_add_deriv, norm_sq_one_eq_val_add_deriv]
    nlinarith [sq_nonneg (‖u.deriv 1‖ * ‖v.val‖ - ‖u.val‖ * ‖v.deriv 1‖)]
  have h1 : ‖u.deriv 1‖ * ‖v.deriv 1‖ ≤ max 1 ‖Q‖ * (‖u.deriv 1‖ * ‖v.deriv 1‖) :=
    le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have h2 : ‖Q‖ * (‖u.val‖ * ‖v.val‖) ≤ max 1 ‖Q‖ * (‖u.val‖ * ‖v.val‖) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have h3 : max 1 ‖Q‖ * (‖u.deriv 1‖ * ‖v.deriv 1‖ + ‖u.val‖ * ‖v.val‖) ≤
      max 1 ‖Q‖ * (‖u‖ * ‖v‖) :=
    mul_le_mul_of_nonneg_left hcs2d (le_trans zero_le_one (le_max_left _ _))
  calc
    |⟪u.deriv 1, v.deriv 1⟫_ℝ + ⟪AddCircle.mulContL2 L Q u.val, v.val⟫_ℝ|
        ≤ |⟪u.deriv 1, v.deriv 1⟫_ℝ| + |⟪AddCircle.mulContL2 L Q u.val, v.val⟫_ℝ| :=
          abs_add_le _ _
    _ ≤ max 1 ‖Q‖ * ‖u‖ * ‖v‖ := by linarith

private theorem deriv_one_toLower (u : AddCircle.PeriodicH L 2) :
    (AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) u).deriv 1 = u.deriv 1 := by
  apply AddCircle.realL2ToCircleSobolev0_injective L; ext n
  rw [AddCircle.PeriodicH.deriv_of_le le_rfl, AddCircle.PeriodicH.deriv_of_le (by decide)]; simp

/-- Integration by parts identity linking `hillOp` and `hillForm`. -/
theorem inner_hillOp_left (u : AddCircle.PeriodicH L 2) (v : AddCircle.PeriodicH L 1) :
    ⟪hillOp L Q u, v.val⟫_ℝ = hillForm L Q (AddCircle.PeriodicH.toLower L (by decide) u) v := by
  rw [hillOp_apply, inner_add_left, hillForm_apply, deriv_one_toLower,
    AddCircle.PeriodicH.val_toLower, AddCircle.PeriodicH.deriv_of_le le_rfl,
    AddCircle.PeriodicH.deriv_of_le (by decide), AddCircle.PeriodicH.deriv_of_le le_rfl,
    AddCircle.inner_neg_periodicIterDeriv_two_left L u.mem v.mem]

/-- Symmetry of `hillOp` on `H²_per([0, L])` with respect to the `L²` inner product. -/
theorem inner_hillOp_comm (u v : AddCircle.PeriodicH L 2) :
    ⟪hillOp L Q u, v.val⟫_ℝ = ⟪u.val, hillOp L Q v⟫_ℝ := by
  rw [← AddCircle.PeriodicH.val_toLower L (by decide : 1 ≤ 2) v, inner_hillOp_left, hillForm_symm,
    ← inner_hillOp_left, AddCircle.PeriodicH.val_toLower, real_inner_comm]

/-- Integral representation of `hillForm` on lifted continuous `L`-periodic functions and
derivatives. -/
theorem hillForm_eq_integral_of_lifts {u v : AddCircle.PeriodicH L 1}
    {Q_r u₀ u₁ v₀ v₁ : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hu₀ : Continuous u₀) (hpu₀ : Function.Periodic u₀ L)
    (hu₁ : Continuous u₁) (hpu₁ : Function.Periodic u₁ L)
    (hv₀ : Continuous v₀) (hpv₀ : Function.Periodic v₀ L)
    (hv₁ : Continuous v₁) (hpv₁ : Function.Periodic v₁ L)
    (hu₀_eq : u.val = AddCircle.liftRealL2 L hu₀ hpu₀)
    (hu₁_eq : u.deriv 1 = AddCircle.liftRealL2 L hu₁ hpu₁)
    (hv₀_eq : v.val = AddCircle.liftRealL2 L hv₀ hpv₀)
    (hv₁_eq : v.deriv 1 = AddCircle.liftRealL2 L hv₁ hpv₁) :
    hillForm L (AddCircle.liftContinuous L hQr hpQr) u v =
      ∫ x in (0 : ℝ)..L, (u₁ x * v₁ x + Q_r x * u₀ x * v₀ x) := by
  have hQu_per : Function.Periodic (fun x ↦ Q_r x * u₀ x) L := fun x ↦ by
    dsimp; rw [hpQr x, hpu₀ x]
  have hmul : AddCircle.mulContL2 L (AddCircle.liftContinuous L hQr hpQr)
      (AddCircle.liftRealL2 L hu₀ hpu₀) =
      AddCircle.liftRealL2 L (hQr.mul hu₀) hQu_per := by
    apply Lp.ext
    filter_upwards [AddCircle.coeFn_mulContL2 L (AddCircle.liftContinuous L hQr hpQr)
        (AddCircle.liftRealL2 L hu₀ hpu₀),
      AddCircle.coeFn_liftRealL2 L hu₀ hpu₀,
      AddCircle.coeFn_liftRealL2 L (hQr.mul hu₀) hQu_per] with x h1 h2 h3
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [h1, h2, h3, AddCircle.liftContinuous_coe, AddCircle.liftContinuous_coe]
    exact (AddCircle.liftContinuous_coe L (hQr.mul hu₀) hQu_per y).symm
  rw [hillForm_apply, hu₁_eq, hv₁_eq, hu₀_eq, hv₀_eq, hmul,
    AddCircle.inner_liftRealL2 L hu₁ hpu₁ hv₁ hpv₁,
    AddCircle.inner_liftRealL2 L (hQr.mul hu₀) hQu_per hv₀ hpv₀,
    ← intervalIntegral.integral_add
      (f := fun x ↦ u₁ x * v₁ x) (g := fun x ↦ (Q_r * u₀) x * v₀ x)
      ((hu₁.mul hv₁).intervalIntegrable 0 L) (((hQr.mul hu₀).mul hv₀).intervalIntegrable 0 L)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp

private theorem hillOp_ofContDiffTwo_eq_liftRealL2 {Q_r f_r u : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hfr : Continuous f_r) (hpfr : Function.Periodic f_r L)
    (hucd : ContDiff ℝ 2 u) (huper : Function.Periodic u L)
    (heq : ∀ x : ℝ, -iteratedDeriv 2 u x + Q_r x * u x = f_r x) :
    hillOp L (AddCircle.liftContinuous L hQr hpQr)
      (AddCircle.PeriodicH.ofContDiffTwo L hucd huper) =
      AddCircle.liftRealL2 L hfr hpfr := by
  generalize hu₂ : AddCircle.PeriodicH.ofContDiffTwo L hucd huper = u₂
  rw [hillOp_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (-u₂.deriv 2)
      (AddCircle.mulContL2 L (AddCircle.liftContinuous L hQr hpQr) u₂.val),
    Lp.coeFn_neg (u₂.deriv 2),
    AddCircle.coeFn_mulContL2 L (AddCircle.liftContinuous L hQr hpQr) u₂.val,
    AddCircle.coeFn_liftRealL2 L _ _,
    AddCircle.coeFn_liftRealL2 L hucd.continuous huper,
    AddCircle.coeFn_liftRealL2 L hfr hpfr] with x hx1 hx2 hx3 hx4 hx5 hx6
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [hx1, Pi.add_apply, hx2, Pi.neg_apply, hx3, ← hu₂,
    AddCircle.PeriodicH.deriv_two_ofContDiffTwo, AddCircle.PeriodicH.val_ofContDiffTwo,
    hx4, hx5, hx6,
    AddCircle.liftContinuous_coe, AddCircle.liftContinuous_coe, AddCircle.liftContinuous_coe,
    AddCircle.liftContinuous_coe]
  exact heq y

/-- Kernel characterization: `hillOp L (liftContinuous L hQr hpQr) u = 0` holds if and only if
the continuous representative of `u` is a classical `C²` solution of `-u'' + Q_r u = 0`. -/
theorem hillOp_eq_zero_iff_isHillSol {Q_r : ℝ → ℝ} (hQr : Continuous Q_r)
    (hpQr : Function.Periodic Q_r L) (u : AddCircle.PeriodicH L 2) :
    hillOp L (AddCircle.liftContinuous L hQr hpQr) u = 0 ↔
      IsHillSol Q_r (fun x : ℝ ↦ u.toContinuousMap L (by decide) x) := by
  let u₀ : ℝ → ℝ := fun x : ℝ ↦ u.toContinuousMap L (by decide) x
  have hu₀_per : Function.Periodic u₀ L := AddCircle.PeriodicH.periodic_toContinuousMap_coe L u _
  have hz_per : Function.Periodic (0 : ℝ → ℝ) L := fun _ ↦ rfl
  have hzero : AddCircle.liftRealL2 L continuous_zero hz_per = 0 := by
    apply Lp.ext
    filter_upwards [AddCircle.coeFn_liftRealL2 L continuous_zero hz_per,
      Lp.coeFn_zero ℝ 2 (volume : Measure (AddCircle L))] with x hx₁ hx₂
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hx₁, hx₂, AddCircle.liftContinuous_coe]; rfl
  constructor
  · intro h0
    rw [hillOp_apply] at h0
    have hreg := AddCircle.PeriodicH.contDiff_two_of_hill_eq L hQr hpQr continuous_zero
      hz_per u (h0.trans hzero.symm)
    rw [isHillSol_iff]
    exact ⟨hreg.1, fun x ↦ by simpa using hreg.2.2 x⟩
  · intro hsol
    obtain ⟨hcd, heq⟩ := (isHillSol_iff _ _).1 hsol
    have hu_eq : u = AddCircle.PeriodicH.ofContDiffTwo L hcd hu₀_per :=
      AddCircle.PeriodicH.ext <| by
        rw [AddCircle.PeriodicH.val_ofContDiffTwo]
        exact (AddCircle.PeriodicH.liftRealL2_toContinuousMap L (by decide) u).symm
    rw [hu_eq]
    exact (hillOp_ofContDiffTwo_eq_liftRealL2 L hQr hpQr continuous_zero hz_per hcd hu₀_per
      heq).trans hzero

/-! #### Fourier mode testing for weak-to-strong elliptic regularity -/

private def symmMode (n : ℤ) (c : ℂ) : TauCeti.CircleSobolev 0 ℂ :=
  TauCeti.CircleSobolev.single n c + TauCeti.CircleSobolev.single (-n) (starRingEnd ℂ c)

private theorem symmMode_coeff (n : ℤ) (c : ℂ) (k : ℤ) :
    (symmMode n c).coeff k =
      (Pi.single n c : ℤ → ℂ) k + (Pi.single (-n) (starRingEnd ℂ c) : ℤ → ℂ) k := by
  simp [symmMode, TauCeti.CircleSobolev.coeff_single]

private theorem symmMode_conj (n : ℤ) (c : ℂ) (k : ℤ) :
    (symmMode n c).coeff (-k) = starRingEnd ℂ ((symmMode n c).coeff k) := by
  simp only [symmMode_coeff, Pi.single_apply, map_add]
  have e1 : (-k = n) ↔ (k = -n) := neg_eq_iff_eq_neg
  have e2 : (-k = -n) ↔ (k = n) := neg_inj
  rw [add_comm (if -k = n then c else 0)]
  simp only [e1, e2, apply_ite (starRingEnd ℂ), map_zero, starRingEnd_self_apply]

private def symmModeH1 (n : ℤ) (c : ℂ) : AddCircle.PeriodicH L 1 :=
  ⟨AddCircle.circleSobolev0ToRealL2 L (symmMode n c), by
    rw [AddCircle.memPeriodicH_iff,
      AddCircle.realL2ToCircleSobolev0_circleSobolev0ToRealL2 L (symmMode_conj n c)]
    refine summable_of_ne_finset_zero (s := ({n, -n} : Finset ℤ)) fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [symmMode_coeff, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]⟩

private theorem inner_conj_add_conj (z c : ℂ) :
    (⟪z, c⟫_ℂ + ⟪starRingEnd ℂ z, starRingEnd ℂ c⟫_ℂ).re = 2 * (⟪z, c⟫_ℂ).re := by
  simp only [RCLike.inner_apply, starRingEnd_self_apply, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]; ring

private theorem tsum_pair_single (w z : ℤ → ℂ) (n : ℤ) (c : ℂ) :
    (∑' k : ℤ, w k * ⟪z k, (Pi.single n c : ℤ → ℂ) k +
      (Pi.single (-n) (starRingEnd ℂ c) : ℤ → ℂ) k⟫_ℂ) =
      w n * ⟪z n, c⟫_ℂ + w (-n) * ⟪z (-n), starRingEnd ℂ c⟫_ℂ := by
  have hfun : (fun k : ℤ ↦ w k * ⟪z k, (Pi.single n c : ℤ → ℂ) k +
      (Pi.single (-n) (starRingEnd ℂ c) : ℤ → ℂ) k⟫_ℂ) =
      fun k : ℤ ↦ w k * ⟪z k, (Pi.single n c : ℤ → ℂ) k⟫_ℂ +
        w k * ⟪z k, (Pi.single (-n) (starRingEnd ℂ c) : ℤ → ℂ) k⟫_ℂ := by
    ext k; rw [inner_add_right, mul_add]
  have h1 : Summable fun k : ℤ ↦ w k * ⟪z k, (Pi.single n c : ℤ → ℂ) k⟫_ℂ :=
    summable_of_ne_finset_zero (s := {n}) fun k hk ↦ by
      simp [Pi.single_eq_of_ne (Finset.mem_singleton.not.1 hk)]
  have h2 : Summable fun k : ℤ ↦ w k * ⟪z k, (Pi.single (-n) (starRingEnd ℂ c) : ℤ → ℂ) k⟫_ℂ :=
    summable_of_ne_finset_zero (s := {-n}) fun k hk ↦ by
      simp [Pi.single_eq_of_ne (Finset.mem_singleton.not.1 hk)]
  rw [hfun, h1.tsum_add h2,
    tsum_eq_single n (fun k hk ↦ by simp [Pi.single_eq_of_ne hk]),
    tsum_eq_single (-n) (fun k hk ↦ by simp [Pi.single_eq_of_ne hk])]
  simp [Pi.single_eq_same]

private theorem inner_symmModeH1_val (u : Lp ℝ 2 (volume : Measure (AddCircle L)))
    (n : ℤ) (c : ℂ) :
    ⟪u, (symmModeH1 L n c).val⟫_ℝ =
      2 * L * (⟪(AddCircle.realL2ToCircleSobolev0 L u).coeff n, c⟫_ℂ).re := by
  let a := AddCircle.realL2ToCircleSobolev0 L u
  have hval : AddCircle.realL2ToCircleSobolev0 L (symmModeH1 L n c).val = symmMode n c :=
    AddCircle.realL2ToCircleSobolev0_circleSobolev0ToRealL2 L (symmMode_conj n c)
  rw [AddCircle.inner_eq_mul_re_inner_realL2ToCircleSobolev0 L,
    TauCeti.CircleSobolev.inner_eq_tsum]
  have hfun : (fun k : ℤ ↦ (TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) k : ℂ) *
      ⟪a.coeff k, (AddCircle.realL2ToCircleSobolev0 L (symmModeH1 L n c).val).coeff k⟫_ℂ) =
      fun k : ℤ ↦ (1 : ℂ) * ⟪a.coeff k, (Pi.single n c : ℤ → ℂ) k +
        (Pi.single (-n) (starRingEnd ℂ c) : ℤ → ℂ) k⟫_ℂ := by
    ext k; rw [hval, mul_zero, TauCeti.CircleSobolev.weight_zero_left, Complex.ofReal_one,
      symmMode_coeff]
  rw [hfun, tsum_pair_single, one_mul, one_mul,
    show a.coeff (-n) = starRingEnd ℂ (a.coeff n) from
      AddCircle.coeff_realL2ToCircleSobolev0_neg L u n, inner_conj_add_conj]; ring

private theorem inner_symmModeH1_deriv (w : AddCircle.PeriodicH L 1) (n : ℤ) (c : ℂ) :
    ⟪w.deriv 1, (symmModeH1 L n c).deriv 1⟫_ℝ =
      2 * L * ((2 * Real.pi * (n : ℝ) / L) ^ 2 *
        (⟪(AddCircle.realL2ToCircleSobolev0 L w.val).coeff n, c⟫_ℂ).re) := by
  let a := AddCircle.realL2ToCircleSobolev0 L w.val
  have hval : AddCircle.realL2ToCircleSobolev0 L (symmModeH1 L n c).val = symmMode n c :=
    AddCircle.realL2ToCircleSobolev0_circleSobolev0ToRealL2 L (symmMode_conj n c)
  rw [AddCircle.inner_eq_mul_re_inner_realL2ToCircleSobolev0 L,
    TauCeti.CircleSobolev.inner_eq_tsum]
  have hmul : ∀ (k : ℤ) (z₁ z₂ : ℂ),
      ⟪(2 * Real.pi * I * k / L : ℂ) * z₁, (2 * Real.pi * I * k / L : ℂ) * z₂⟫_ℂ =
        (((2 * Real.pi * (k : ℝ) / L) ^ 2 : ℝ) : ℂ) * ⟪z₁, z₂⟫_ℂ := fun k z₁ z₂ ↦ by
    simp only [RCLike.inner_apply, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, map_intCast]
    have hI : I * (-I) = 1 := by linear_combination -Complex.I_sq
    push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2 / (L : ℂ) ^ 2 *
      (z₂ * starRingEnd ℂ z₁)) * hI
  have hfun : (fun k : ℤ ↦ (TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) k : ℂ) *
      ⟪(AddCircle.realL2ToCircleSobolev0 L (w.deriv 1)).coeff k,
        (AddCircle.realL2ToCircleSobolev0 L ((symmModeH1 L n c).deriv 1)).coeff k⟫_ℂ) =
      fun k : ℤ ↦ (((2 * Real.pi * (k : ℝ) / L) ^ 2 : ℝ) : ℂ) *
        ⟪a.coeff k, (Pi.single n c : ℤ → ℂ) k +
          (Pi.single (-n) (starRingEnd ℂ c) : ℤ → ℂ) k⟫_ℂ := by
    ext k
    rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
      AddCircle.PeriodicH.deriv_of_le le_rfl, AddCircle.PeriodicH.deriv_of_le le_rfl,
      AddCircle.coeff_realL2ToCircleSobolev0_periodicIterDeriv,
      AddCircle.coeff_realL2ToCircleSobolev0_periodicIterDeriv, pow_one, hval, hmul, symmMode_coeff]
  rw [hfun, tsum_pair_single]
  have hneg : (((2 * Real.pi * ((-n : ℤ) : ℝ) / L) ^ 2 : ℝ) : ℂ) =
      (((2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) := by
    simp only [Int.cast_neg, mul_neg, neg_div, neg_sq]
  rw [hneg, ← mul_add, show a.coeff (-n) = starRingEnd ℂ (a.coeff n) from
    AddCircle.coeff_realL2ToCircleSobolev0_neg L w.val n, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, inner_conj_add_conj]; ring

private theorem eq_zero_of_forall_inner_h1_eq_zero
    (f : Lp ℝ 2 (volume : Measure (AddCircle L)))
    (hf : ∀ v : AddCircle.PeriodicH L 1, ⟪f, v.val⟫_ℝ = 0) : f = 0 := by
  apply AddCircle.realL2ToCircleSobolev0_injective L; ext n
  have h1 := hf (symmModeH1 L n 1); have hI := hf (symmModeH1 L n I)
  rw [inner_symmModeH1_val] at h1 hI
  have h2L : 2 * L ≠ 0 := mul_ne_zero two_ne_zero hL.out.ne'
  have hre := (mul_eq_zero.1 h1).resolve_left h2L
  have him := (mul_eq_zero.1 hI).resolve_left h2L
  simp only [RCLike.inner_apply, one_mul, Complex.conj_re, Complex.I_mul_re, Complex.conj_im,
    neg_neg] at hre him
  exact Complex.ext (by simpa using hre) (by simpa using him)

private theorem memPeriodicH_two_and_neg_deriv_two_eq_of_forall_inner_deriv
    (w : AddCircle.PeriodicH L 1) (g : Lp ℝ 2 (volume : Measure (AddCircle L)))
    (hwg : ∀ v : AddCircle.PeriodicH L 1, ⟪w.deriv 1, v.deriv 1⟫_ℝ = ⟪g, v.val⟫_ℝ) :
    ∃ u : AddCircle.PeriodicH L 2, u.val = w.val ∧ -(u.deriv 2) = g := by
  have hcoeff : ∀ n : ℤ,
      (((2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) *
        (AddCircle.realL2ToCircleSobolev0 L w.val).coeff n =
        (AddCircle.realL2ToCircleSobolev0 L g).coeff n := fun n ↦ by
    have h1 := hwg (symmModeH1 L n 1); have hI := hwg (symmModeH1 L n I)
    rw [inner_symmModeH1_deriv, inner_symmModeH1_val] at h1 hI
    have h2L : 2 * L ≠ 0 := mul_ne_zero two_ne_zero hL.out.ne'
    have hre := mul_left_cancel₀ h2L h1; have him := mul_left_cancel₀ h2L hI
    simp only [RCLike.inner_apply, one_mul, Complex.conj_re, Complex.I_mul_re, Complex.conj_im,
      neg_neg] at hre him
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; exact hre
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; exact him
  have hw2 : AddCircle.MemPeriodicH L 2 w.val := by
    rw [AddCircle.memPeriodicH_iff]
    convert (TauCeti.CircleSobolev.hasSum_norm_sq
      (AddCircle.realL2ToCircleSobolev0 L g)).summable using 1
    ext n; rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul, ← hcoeff n, norm_mul,
      mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨⟨w.val, hw2⟩, rfl, ?_⟩
  rw [neg_eq_iff_eq_neg]; apply AddCircle.realL2ToCircleSobolev0_injective L; ext n
  rw [AddCircle.PeriodicH.deriv_of_le le_rfl,
    AddCircle.coeff_realL2ToCircleSobolev0_periodicIterDeriv,
    map_neg, TauCeti.CircleSobolev.coeff_neg, Pi.neg_apply, ← hcoeff n]
  have hi2 : (2 * ↑Real.pi * I * ↑n / ↑L : ℂ) ^ 2 =
      -(((2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) := by
    have hI : I ^ 2 = -1 := Complex.I_sq
    refine eq_neg_of_add_eq_zero_left ?_; push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 / (L : ℂ) ^ 2) * hI
  rw [hi2, neg_mul]

/-- Weak-to-classical elliptic regularity: any `v ∈ H¹_per([0, L])` solving
`hillForm L Q v w = ⟪f, w⟫_{L²}` for all `w ∈ H¹_per([0, L])` lifts to `u ∈ H²_per([0, L])`
satisfying `hillOp L Q u = f`. -/
theorem contDiff_two_of_forall_hillForm_eq (v : AddCircle.PeriodicH L 1)
    (f : Lp ℝ 2 (volume : Measure (AddCircle L)))
    (h : ∀ w : AddCircle.PeriodicH L 1, hillForm L Q v w = ⟪f, w.val⟫_ℝ) :
    ∃ u : AddCircle.PeriodicH L 2, u.val = v.val ∧ hillOp L Q u = f := by
  have hwg : ∀ w : AddCircle.PeriodicH L 1,
      ⟪v.deriv 1, w.deriv 1⟫_ℝ = ⟪f - AddCircle.mulContL2 L Q v.val, w.val⟫_ℝ := fun w ↦ by
    have hw := h w; rw [hillForm_apply] at hw; rw [inner_sub_left]; linarith
  obtain ⟨u, huv, hu_eq⟩ := memPeriodicH_two_and_neg_deriv_two_eq_of_forall_inner_deriv L v
    (f - AddCircle.mulContL2 L Q v.val) hwg
  exact ⟨u, huv, by rw [hillOp_apply, hu_eq, huv, sub_add_cancel]⟩

end OperatorAndForm

/-! ### 2. Lax--Milgram shifted resolvent -/

section Resolvent

variable (L : ℝ) [hL : Fact (0 < L)] (Q : C(AddCircle L, ℝ))

private def hillShiftedBilin (μ : ℝ) :
    AddCircle.PeriodicH L 1 →L[ℝ] AddCircle.PeriodicH L 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ hillForm L Q u v + μ * ⟪u.val, v.val⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by
            rw [hillForm_add_right, AddCircle.PeriodicH.val_add, inner_add_right]; ring
          map_smul' := fun c v ↦ by
            rw [hillForm_smul_right, AddCircle.PeriodicH.val_smul, inner_smul_right,
              RingHom.id_apply]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [hillForm_add_left, AddCircle.PeriodicH.val_add, inner_add_left]; ring
      map_smul' := fun c u ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [hillForm_smul_left, AddCircle.PeriodicH.val_smul, inner_smul_left,
          RCLike.conj_to_real]; ring }
    (max 1 ‖Q‖ + |μ|)
    (fun u v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have h1 := abs_hillForm_le L Q u v
      have h2 : |μ * ⟪u.val, v.val⟫_ℝ| ≤ |μ| * ‖u‖ * ‖v‖ := by
        rw [abs_mul]
        calc
          |μ| * |⟪u.val, v.val⟫_ℝ| ≤ |μ| * (‖u.val‖ * ‖v.val‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
          _ ≤ |μ| * (‖u‖ * ‖v‖) := by
            gcongr
            · exact AddCircle.PeriodicH.norm_val_le u
            · exact AddCircle.PeriodicH.norm_val_le v
          _ = |μ| * ‖u‖ * ‖v‖ := by ring
      exact (abs_add_le _ _).trans (by linarith))

private theorem hillShiftedBilin_apply (μ : ℝ) (u v : AddCircle.PeriodicH L 1) :
    hillShiftedBilin L Q μ u v = hillForm L Q u v + μ * ⟪u.val, v.val⟫_ℝ := rfl

private theorem hillShiftedBilin_self_ge (μ : ℝ) (u : AddCircle.PeriodicH L 1) :
    min 1 (μ - ‖Q‖) * ‖u‖ * ‖u‖ ≤ hillShiftedBilin L Q μ u u := by
  rw [hillShiftedBilin_apply, hillForm_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  have hQ : -‖Q‖ * ‖u.val‖ ^ 2 ≤ ⟪AddCircle.mulContL2 L Q u.val, u.val⟫_ℝ := by
    have hcs : |⟪AddCircle.mulContL2 L Q u.val, u.val⟫_ℝ| ≤ ‖Q‖ * ‖u.val‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans <| by
        simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right
          (AddCircle.norm_mulContL2_apply_le L Q u.val) (norm_nonneg _)
    linarith [neg_abs_le ⟪AddCircle.mulContL2 L Q u.val, u.val⟫_ℝ]
  have hnorm : ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ‖u.deriv 1‖ ^ 2 := norm_sq_one_eq_val_add_deriv L u
  have hc1 : min 1 (μ - ‖Q‖) ≤ 1 := min_le_left _ _
  have hc2 : min 1 (μ - ‖Q‖) ≤ μ - ‖Q‖ := min_le_right _ _
  calc
    min 1 (μ - ‖Q‖) * ‖u‖ * ‖u‖
        = min 1 (μ - ‖Q‖) * ‖u.val‖ ^ 2 + min 1 (μ - ‖Q‖) * ‖u.deriv 1‖ ^ 2 := by
          rw [mul_assoc, ← sq, hnorm]; ring
    _ ≤ (μ - ‖Q‖) * ‖u.val‖ ^ 2 + 1 * ‖u.deriv 1‖ ^ 2 := by gcongr
    _ ≤ ‖u.deriv 1‖ ^ 2 + ⟪AddCircle.mulContL2 L Q u.val, u.val⟫_ℝ + μ * ‖u.val‖ ^ 2 := by
          linarith

private theorem isCoercive_hillShiftedBilin {μ : ℝ} (hμ : ‖Q‖ < μ) :
    IsCoercive (hillShiftedBilin L Q μ) :=
  ⟨min 1 (μ - ‖Q‖), lt_min zero_lt_one (sub_pos.2 hμ), hillShiftedBilin_self_ge L Q μ⟩

private def toH1Dual :
    Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] StrongDual ℝ (AddCircle.PeriodicH L 1) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure (AddCircle L))) f :
          Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] ℝ).comp
          (AddCircle.PeriodicH.toL2 L 1))
      map_add' := fun f g ↦ by ext v; simp
      map_smul' := fun c f ↦ by ext v; simp }
    1
    (fun f ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg zero_le_one (norm_nonneg f)) fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply,
        AddCircle.PeriodicH.toL2_apply, Real.norm_eq_abs, one_mul]
      have hd : ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure (AddCircle L))) f :
          Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] ℝ) v.val) = ⟪f, v.val⟫_ℝ :=
        InnerProductSpace.toDual_apply_apply
      rw [hd]
      exact (abs_real_inner_le_norm f v.val).trans
        (mul_le_mul_of_nonneg_left (AddCircle.PeriodicH.norm_val_le v) (norm_nonneg f)))

private theorem toH1Dual_apply (f : Lp ℝ 2 (volume : Measure (AddCircle L)))
    (v : AddCircle.PeriodicH L 1) : toH1Dual L f v = ⟪f, v.val⟫_ℝ := by
  unfold toH1Dual
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.comp_apply, AddCircle.PeriodicH.toL2_apply]
  exact InnerProductSpace.toDual_apply_apply

private def hillShiftedResolventH1 {μ : ℝ} (hμ : ‖Q‖ < μ) :
    Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] AddCircle.PeriodicH L 1 :=
  (isCoercive_hillShiftedBilin L Q hμ).solutionOfFunctional ∘L (toH1Dual L)

private theorem hillShiftedResolventH1_eq {μ : ℝ} (hμ : ‖Q‖ < μ)
    (f : Lp ℝ 2 (volume : Measure (AddCircle L))) (v : AddCircle.PeriodicH L 1) :
    hillForm L Q (hillShiftedResolventH1 L Q hμ f) v +
      μ * ⟪(hillShiftedResolventH1 L Q hμ f).val, v.val⟫_ℝ = ⟪f, v.val⟫_ℝ := by
  have h1 := (isCoercive_hillShiftedBilin L Q hμ).apply_solutionOfFunctional_eq (toH1Dual L f) v
  rwa [hillShiftedBilin_apply, toH1Dual_apply] at h1

/-- The shifted resolvent `(-d²/dx² + Q + μ)⁻¹ : L²(AddCircle L) →L[ℝ] L²(AddCircle L)`
for `‖Q‖ < μ`, constructed via Lax--Milgram in `H¹_per([0, L])` composed with the compact
embedding `H¹_per ↪ L²`. -/
def hillShiftedResolvent (μ : ℝ) (hμ : ‖Q‖ < μ) :
    Lp ℝ 2 (volume : Measure (AddCircle L)) →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) :=
  (AddCircle.PeriodicH.toL2 L 1) ∘L (hillShiftedResolventH1 L Q hμ)

private theorem hillShiftedResolvent_eq_val {μ : ℝ} (hμ : ‖Q‖ < μ)
    (f : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    hillShiftedResolvent L Q μ hμ f = (hillShiftedResolventH1 L Q hμ f).val := by
  unfold hillShiftedResolvent; rw [ContinuousLinearMap.comp_apply, AddCircle.PeriodicH.toL2_apply]

/-- Compactness of `hillShiftedResolvent`, factoring through `H¹_per ↪ L²`. -/
theorem isCompactOperator_hillShiftedResolvent {μ : ℝ} (hμ : ‖Q‖ < μ) :
    IsCompactOperator (hillShiftedResolvent L Q μ hμ) := by
  unfold hillShiftedResolvent
  exact (AddCircle.isCompactOperator_toL2 L).comp_clm (hillShiftedResolventH1 L Q hμ)

/-- Self-adjointness (symmetry) of `hillShiftedResolvent` on `L²(AddCircle L)`. -/
theorem isSymmetric_hillShiftedResolvent {μ : ℝ} (hμ : ‖Q‖ < μ) :
    (hillShiftedResolvent L Q μ hμ :
      Lp ℝ 2 (volume : Measure (AddCircle L)) →ₗ[ℝ]
        Lp ℝ 2 (volume : Measure (AddCircle L))).IsSymmetric := by
  intro f g; simp only [ContinuousLinearMap.coe_coe]
  let wf := hillShiftedResolventH1 L Q hμ f; let wg := hillShiftedResolventH1 L Q hμ g
  rw [hillShiftedResolvent_eq_val, hillShiftedResolvent_eq_val]
  calc
    ⟪wf.val, g⟫_ℝ = ⟪g, wf.val⟫_ℝ := real_inner_comm g wf.val
    _ = hillForm L Q wg wf + μ * ⟪wg.val, wf.val⟫_ℝ :=
          (hillShiftedResolventH1_eq L Q hμ g wf).symm
    _ = hillForm L Q wf wg + μ * ⟪wf.val, wg.val⟫_ℝ := by
          rw [hillForm_symm, real_inner_comm wg.val wf.val]
    _ = ⟪f, wg.val⟫_ℝ := hillShiftedResolventH1_eq L Q hμ f wg

/-- Strict positivity of `hillShiftedResolvent` for `‖Q‖ < μ`. -/
theorem inner_hillShiftedResolvent_pos {μ : ℝ} (hμ : ‖Q‖ < μ)
    {f : Lp ℝ 2 (volume : Measure (AddCircle L))} (hf : f ≠ 0) :
    0 < ⟪f, hillShiftedResolvent L Q μ hμ f⟫_ℝ := by
  let w := hillShiftedResolventH1 L Q hμ f
  rw [hillShiftedResolvent_eq_val, ← hillShiftedResolventH1_eq L Q hμ f w, ← hillShiftedBilin_apply]
  have hw0 : w ≠ 0 := by
    intro hzero; apply hf
    refine eq_zero_of_forall_inner_h1_eq_zero L f fun v ↦ ?_
    rw [← hillShiftedResolventH1_eq L Q hμ f v]
    change hillForm L Q w v + μ * ⟪w.val, v.val⟫_ℝ = 0
    rw [hzero, hillForm_zero_left, AddCircle.PeriodicH.val_zero, inner_zero_left, mul_zero,
      add_zero]
  have hpos : 0 < min 1 (μ - ‖Q‖) * ‖w‖ * ‖w‖ := by
    have h1 := lt_min zero_lt_one (sub_pos.2 hμ); have h2 := norm_pos_iff.2 hw0; positivity
  exact lt_of_lt_of_le hpos (hillShiftedBilin_self_ge L Q μ w)

/-- Variational identity characterizing `hillShiftedResolvent L Q μ hμ f`. -/
theorem hillForm_hillShiftedResolvent {μ : ℝ} (hμ : ‖Q‖ < μ)
    (f : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    ∃ w : AddCircle.PeriodicH L 1, w.val = hillShiftedResolvent L Q μ hμ f ∧
      ∀ v : AddCircle.PeriodicH L 1, hillForm L Q w v + μ * ⟪w.val, v.val⟫_ℝ = ⟪f, v.val⟫_ℝ :=
  ⟨hillShiftedResolventH1 L Q hμ f, (hillShiftedResolvent_eq_val L Q hμ f).symm,
    hillShiftedResolventH1_eq L Q hμ f⟩

/-- `H²_per` elliptic regularity for the shifted resolvent: every image `T f` lifts to
`u ∈ H²_per([0, L])` solving `(-d²/dx² + Q + μ) u = f`. -/
theorem hillShiftedResolvent_mem_periodicH2 {μ : ℝ} (hμ : ‖Q‖ < μ)
    (f : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    ∃ u : AddCircle.PeriodicH L 2, u.val = hillShiftedResolvent L Q μ hμ f ∧
      hillOp L Q u + μ • u.val = f := by
  obtain ⟨w, hwval, hweq⟩ := hillForm_hillShiftedResolvent L Q hμ f
  have hfor : ∀ v : AddCircle.PeriodicH L 1, hillForm L Q w v = ⟪f - μ • w.val, v.val⟫_ℝ := by
    intro v; rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]; linarith [hweq v]
  obtain ⟨u, huv, hueq⟩ := contDiff_two_of_forall_hillForm_eq L Q w (f - μ • w.val) hfor
  exact ⟨u, huv.trans hwval, by rw [hueq, huv, sub_add_cancel]⟩

/-- Equivalence between `(-d²/dx² + Q + μ) u = f` and `u = (hillShiftedResolvent L Q μ hμ) f`
for `u ∈ H²_per([0, L])`. -/
theorem hillShiftedResolvent_eq_iff {μ : ℝ} (hμ : ‖Q‖ < μ)
    (u : AddCircle.PeriodicH L 2) (f : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    hillOp L Q u + μ • u.val = f ↔ u.val = hillShiftedResolvent L Q μ hμ f := by
  constructor
  · intro heq
    have hvar : ∀ v : AddCircle.PeriodicH L 1,
        hillShiftedBilin L Q μ (AddCircle.PeriodicH.toLower L (by decide) u) v =
          toH1Dual L f v := fun v ↦ by
      rw [hillShiftedBilin_apply, AddCircle.PeriodicH.val_toLower, ← inner_hillOp_left,
        toH1Dual_apply, ← heq, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have huniq := (isCoercive_hillShiftedBilin L Q hμ).eq_solutionOfFunctional hvar
    simpa [AddCircle.PeriodicH.val_toLower, hillShiftedResolvent_eq_val,
      hillShiftedResolventH1] using congrArg AddCircle.PeriodicH.val huniq
  · intro hval
    obtain ⟨u', hu'val, hu'eq⟩ := hillShiftedResolvent_mem_periodicH2 L Q hμ f
    rwa [AddCircle.PeriodicH.ext (hval.trans hu'val.symm)]

end Resolvent

/-! ### 3. Compact-coercive variational spectral theorem, eigenbasis, and Courant--Fischer -/

section SpectralTheory

section EigenData

variable (L : ℝ) [hL : Fact (0 < L)] (Q : C(AddCircle L, ℝ))

private theorem denseRange_periodicH1_toL2 :
    DenseRange (AddCircle.PeriodicH.toL2 L 1) := by
  let K : Submodule ℝ (Lp ℝ 2 (volume : Measure (AddCircle L))) :=
    LinearMap.range (AddCircle.PeriodicH.toL2 L 1 :
      AddCircle.PeriodicH L 1 →ₗ[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)))
  have hKorth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    refine eq_zero_of_forall_inner_h1_eq_zero L f fun v ↦ ?_
    rw [real_inner_comm, ← AddCircle.PeriodicH.toL2_apply L v]
    exact hf ((AddCircle.PeriodicH.toL2 L 1) v) ⟨v, rfl⟩
  change Dense (Set.range (AddCircle.PeriodicH.toL2 L 1))
  have hcoe : (K : Set (Lp ℝ 2 (volume : Measure (AddCircle L)))) =
      Set.range (AddCircle.PeriodicH.toL2 L 1) := by
    ext x; simp [K]
  rw [← hcoe, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff]
  exact hKorth

private def hillResolventMu0 : ℝ := ‖Q‖ + 1

private theorem hillResolventMu0_lt : ‖Q‖ < hillResolventMu0 L Q := lt_add_one ‖Q‖

private theorem hillShiftedBilin_symm (μ : ℝ) (u v : AddCircle.PeriodicH L 1) :
    hillShiftedBilin L Q μ u v = hillShiftedBilin L Q μ v u := by
  simp only [hillShiftedBilin_apply]
  rw [hillForm_symm, real_inner_comm]

private def hillSpectralTriple :
    { t : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure (AddCircle L))) ×
        (ℕ → ℝ) × (ℕ → AddCircle.PeriodicH L 1) //
      (∀ n, 0 < t.2.1 n) ∧
      Monotone t.2.1 ∧
      Tendsto t.2.1 atTop atTop ∧
      (∀ n, (t.2.2 n).val = t.1 n) ∧
      ∀ (n : ℕ) (v : AddCircle.PeriodicH L 1),
        hillShiftedBilin L Q (hillResolventMu0 L Q) (t.2.2 n) v =
          t.2.1 n * ⟪(t.2.2 n).val, v.val⟫_ℝ } :=
  let h := (isCoercive_hillShiftedBilin L Q
    (hillResolventMu0_lt L Q)).exists_hilbertBasis_nat_monotone
    (AddCircle.isCompactOperator_toL2 L) (denseRange_periodicH1_toL2 L)
    (hillShiftedBilin_symm L Q (hillResolventMu0 L Q))
    (AddCircle.not_finiteDimensional_realL2 L)
  ⟨(h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose), by
    have hspec := h.choose_spec.choose_spec.choose_spec
    refine ⟨hspec.2.2.1, hspec.1, hspec.2.1, fun n ↦ ?_, fun n v ↦ ?_⟩
    · simpa [AddCircle.PeriodicH.toL2_apply] using hspec.2.2.2.1 n
    · simpa [AddCircle.PeriodicH.toL2_apply] using hspec.2.2.2.2.1 n v⟩

/-- The `n`-th periodic Hill eigenvalue `λₙ(Q)` (`n ∈ ℕ`, ordered nondecreasingly with
multiplicity). -/
def hillEigenvalue (n : ℕ) : ℝ :=
  (hillSpectralTriple L Q).val.2.1 n - hillResolventMu0 L Q

/-- Orthonormal Hilbert basis of `L²(AddCircle L)` formed by the periodic Hill eigenfunctions. -/
def hillEigenbasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure (AddCircle L))) :=
  (hillSpectralTriple L Q).val.1

private theorem hillEigenvalue_add_mu0_pos (n : ℕ) :
    0 < hillEigenvalue L Q n + hillResolventMu0 L Q := by
  unfold hillEigenvalue
  linarith [(hillSpectralTriple L Q).property.1 n]

private theorem hillEigenfunction_exists (n : ℕ) :
    ∃ u : AddCircle.PeriodicH L 2,
      u.val = hillEigenbasis L Q n ∧ hillOp L Q u = hillEigenvalue L Q n • u.val := by
  let w := (hillSpectralTriple L Q).val.2.2 n
  have hw_val : w.val = hillEigenbasis L Q n := (hillSpectralTriple L Q).property.2.2.2.1 n
  have hfor : ∀ v : AddCircle.PeriodicH L 1,
      hillForm L Q w v = ⟪hillEigenvalue L Q n • w.val, v.val⟫_ℝ := fun v ↦ by
    have heq := (hillSpectralTriple L Q).property.2.2.2.2 n v
    rw [hillShiftedBilin_apply] at heq
    rw [inner_smul_left, RCLike.conj_to_real]
    unfold hillEigenvalue
    linarith
  obtain ⟨u, huv, hueq⟩ :=
    contDiff_two_of_forall_hillForm_eq L Q w (hillEigenvalue L Q n • w.val) hfor
  exact ⟨u, huv.trans hw_val, by rw [hueq, huv]⟩

/-- The `n`-th periodic Hill eigenfunction `eₙ ∈ H²_per([0, L])` corresponding to
`hillEigenvalue L Q n`. -/
def hillEigenfunction (n : ℕ) : AddCircle.PeriodicH L 2 :=
  (hillEigenfunction_exists L Q n).choose

/-- Characterization of `hillEigenbasis L Q n` as `(hillEigenfunction L Q n).val`. -/
@[simp, grind =]
theorem hillEigenbasis_apply (n : ℕ) :
    hillEigenbasis L Q n = (hillEigenfunction L Q n).val :=
  ((hillEigenfunction_exists L Q n).choose_spec.1).symm

/-- Eigenvalue equation `hillOp L Q (hillEigenfunction L Q n) = λₙ • (hillEigenfunction L Q n)`. -/
theorem hillOp_hillEigenfunction (n : ℕ) :
    hillOp L Q (hillEigenfunction L Q n) =
      hillEigenvalue L Q n • (hillEigenfunction L Q n).val :=
  (hillEigenfunction_exists L Q n).choose_spec.2

/-- Orthonormality of the periodic Hill eigenfunctions in `L²(AddCircle L)`. -/
theorem orthonormal_hillEigenfunction :
    Orthonormal ℝ (fun n : ℕ ↦ (hillEigenfunction L Q n).val) := by
  simpa only [← hillEigenbasis_apply] using (hillEigenbasis L Q).orthonormal

/-- Nondecreasing monotonicity of the Hill eigenvalue sequence `n ↦ λₙ(Q)`. -/
theorem monotone_hillEigenvalue : Monotone (hillEigenvalue L Q) := fun _ _ hmn ↦ by
  unfold hillEigenvalue
  linarith [(hillSpectralTriple L Q).property.2.1 hmn]

/-- Divergence of `hillEigenvalue L Q n` to `+∞` as `n → ∞`. -/
theorem tendsto_hillEigenvalue_atTop : Tendsto (hillEigenvalue L Q) atTop atTop := by
  have heq : hillEigenvalue L Q =
      fun n ↦ (hillSpectralTriple L Q).val.2.1 n + (-hillResolventMu0 L Q) := by
    funext n; unfold hillEigenvalue; ring
  rw [heq]
  exact (hillSpectralTriple L Q).property.2.2.1.atTop_add tendsto_const_nhds

/-- Weak variational identity for the `n`-th Hill eigenfunction. -/
theorem hillForm_hillEigenfunction_right (n : ℕ) (v : AddCircle.PeriodicH L 1) :
    hillForm L Q (AddCircle.PeriodicH.toLower L (by decide) (hillEigenfunction L Q n)) v =
      hillEigenvalue L Q n * ⟪(hillEigenfunction L Q n).val, v.val⟫_ℝ := by
  rw [← inner_hillOp_left, hillOp_hillEigenfunction, inner_smul_left, RCLike.conj_to_real]

/-- Lower bound `-‖Q‖ ≤ hillEigenvalue L Q 0` for the ground-state eigenvalue. -/
theorem hillEigenvalue_bddBelow : -‖Q‖ ≤ hillEigenvalue L Q 0 := by
  have h1 := hillForm_hillEigenfunction_right L Q 0
    (AddCircle.PeriodicH.toLower L (by decide) (hillEigenfunction L Q 0))
  have hnorm : ‖(hillEigenfunction L Q 0).val‖ = 1 := (orthonormal_hillEigenfunction L Q).1 0
  rw [AddCircle.PeriodicH.val_toLower, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one,
    hillForm_apply, AddCircle.PeriodicH.val_toLower] at h1
  have habs : |⟪AddCircle.mulContL2 L Q (hillEigenfunction L Q 0).val,
      (hillEigenfunction L Q 0).val⟫_ℝ| ≤ ‖Q‖ :=
    (abs_real_inner_le_norm _ _).trans <| by
      simpa [hnorm] using mul_le_mul_of_nonneg_right
        (AddCircle.norm_mulContL2_apply_le L Q (hillEigenfunction L Q 0).val)
        (norm_nonneg (hillEigenfunction L Q 0).val)
  have hder : 0 ≤ ⟪(AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2)
      (hillEigenfunction L Q 0)).deriv 1,
      (AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2)
      (hillEigenfunction L Q 0)).deriv 1⟫_ℝ := real_inner_self_nonneg
  linarith [neg_abs_le ⟪AddCircle.mulContL2 L Q (hillEigenfunction L Q 0).val,
    (hillEigenfunction L Q 0).val⟫_ℝ]

/-- Classical `C²` ODE characterization of the `n`-th periodic Hill eigenfunction. -/
theorem isHillSol_hillEigenfunction (n : ℕ) :
    IsHillSol (fun x : ℝ ↦ Q (x : AddCircle L) - hillEigenvalue L Q n)
      (fun x : ℝ ↦ (hillEigenfunction L Q n).toContinuousMap L (by decide) x) := by
  let Q_r : ℝ → ℝ := fun x : ℝ ↦ Q (x : AddCircle L) - hillEigenvalue L Q n
  have hQr : Continuous Q_r :=
    (Q.continuous.comp (AddCircle.continuous_mk' L)).sub continuous_const
  have hpQr : Function.Periodic Q_r L := fun x ↦ by simp [Q_r]
  have hQl : AddCircle.liftContinuous L hQr hpQr =
      Q - ContinuousMap.const (AddCircle L) (hillEigenvalue L Q n) := by
    ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    simp [AddCircle.liftContinuous_coe, Q_r]
  rw [← hillOp_eq_zero_iff_isHillSol L hQr hpQr, hQl, hillOp_apply]
  have heig := hillOp_hillEigenfunction L Q n; rw [hillOp_apply] at heig
  have hmul : AddCircle.mulContL2 L
      (Q - ContinuousMap.const (AddCircle L) (hillEigenvalue L Q n))
      (hillEigenfunction L Q n).val =
      AddCircle.mulContL2 L Q (hillEigenfunction L Q n).val -
        hillEigenvalue L Q n • (hillEigenfunction L Q n).val := by
    apply Lp.ext
    filter_upwards [AddCircle.coeFn_mulContL2 L _ (hillEigenfunction L Q n).val,
      AddCircle.coeFn_mulContL2 L Q (hillEigenfunction L Q n).val,
      Lp.coeFn_sub (AddCircle.mulContL2 L Q (hillEigenfunction L Q n).val)
        (hillEigenvalue L Q n • (hillEigenfunction L Q n).val),
      Lp.coeFn_smul (hillEigenvalue L Q n) (hillEigenfunction L Q n).val] with x hx1 hx2 hx3 hx4
    rw [hx1, hx3, Pi.sub_apply, hx2, hx4, Pi.smul_apply, smul_eq_mul, sub_apply,
      ContinuousMap.const_apply]; ring
  rw [hmul]
  calc
    -((hillEigenfunction L Q n).deriv 2) +
        (AddCircle.mulContL2 L Q (hillEigenfunction L Q n).val -
          hillEigenvalue L Q n • (hillEigenfunction L Q n).val)
        = (-(hillEigenfunction L Q n).deriv 2 +
            AddCircle.mulContL2 L Q (hillEigenfunction L Q n).val) -
            hillEigenvalue L Q n • (hillEigenfunction L Q n).val := by abel
    _ = 0 := sub_eq_zero.2 heig

/-- Lift version of `isHillSol_hillEigenfunction` for `Q = liftContinuous L hQr hpQr`. -/
theorem isHillSol_hillEigenfunction_lift {Q_r : ℝ → ℝ} (hQr : Continuous Q_r)
    (hpQr : Function.Periodic Q_r L) (n : ℕ) :
    IsHillSol (fun x : ℝ ↦ Q_r x - hillEigenvalue L (AddCircle.liftContinuous L hQr hpQr) n)
      (fun x : ℝ ↦
        (hillEigenfunction L (AddCircle.liftContinuous L hQr hpQr) n).toContinuousMap
          L (by decide) x) := by
  simpa [AddCircle.liftContinuous_coe] using
    isHillSol_hillEigenfunction L (AddCircle.liftContinuous L hQr hpQr) n

/-! #### Spectral expansion of `hillForm` and Courant--Fischer bounds -/

private def eigenH1 (n : ℕ) : AddCircle.PeriodicH L 1 :=
  AddCircle.PeriodicH.toLower L (by decide) (hillEigenfunction L Q n)

private theorem hillShiftedBilin_eigenH1_right (n : ℕ) (v : AddCircle.PeriodicH L 1) :
    hillShiftedBilin L Q (hillResolventMu0 L Q) (eigenH1 L Q n) v =
      (hillEigenvalue L Q n + hillResolventMu0 L Q) *
        ⟪(hillEigenfunction L Q n).val, v.val⟫_ℝ := by
  rw [hillShiftedBilin_apply, eigenH1, hillForm_hillEigenfunction_right,
    AddCircle.PeriodicH.val_toLower]; ring

private theorem hillShiftedBilin_eigenH1_eigenH1 (m n : ℕ) :
    hillShiftedBilin L Q (hillResolventMu0 L Q) (eigenH1 L Q m) (eigenH1 L Q n) =
      if m = n then hillEigenvalue L Q m + hillResolventMu0 L Q else 0 := by
  rw [hillShiftedBilin_eigenH1_right, eigenH1, AddCircle.PeriodicH.val_toLower,
    (orthonormal_iff_ite.1 (orthonormal_hillEigenfunction L Q)) m n]
  by_cases h : m = n <;> simp [h]

private theorem val_sum_periodicH {ι : Type*} (s : Finset ι)
    (f : ι → AddCircle.PeriodicH L 1) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  have h := map_sum (AddCircle.PeriodicH.toL2 L 1) f s
  simp only [AddCircle.PeriodicH.toL2_apply] at h
  exact h

private theorem inner_eigenfunction_sum_eigenH1 (a : ℕ → ℝ) (S : Finset ℕ) (k : ℕ) :
    ⟪(hillEigenfunction L Q k).val, (∑ n ∈ S, a n • eigenH1 L Q n).val⟫_ℝ =
      if k ∈ S then a k else 0 := by
  rw [val_sum_periodicH, inner_sum]
  by_cases hk : k ∈ S
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hk h), Finset.sum_eq_single k]
    · simp [eigenH1, AddCircle.PeriodicH.val_toLower, inner_smul_right,
        (orthonormal_hillEigenfunction L Q).1 k]
    · intro j _ hjk
      simp [eigenH1, AddCircle.PeriodicH.val_toLower, inner_smul_right,
        (orthonormal_hillEigenfunction L Q).2 (Ne.symm hjk)]
    · intro hk'; exact absurd hk hk'
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hk)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : k ≠ j := fun h ↦ hk (h ▸ hj)
    simp [eigenH1, AddCircle.PeriodicH.val_toLower, inner_smul_right,
      (orthonormal_hillEigenfunction L Q).2 hne]

private theorem hillShiftedBilin_sum_eigenH1_self (a : ℕ → ℝ) (S : Finset ℕ) :
    hillShiftedBilin L Q (hillResolventMu0 L Q)
      (∑ n ∈ S, a n • eigenH1 L Q n) (∑ n ∈ S, a n • eigenH1 L Q n) =
      ∑ n ∈ S, (hillEigenvalue L Q n + hillResolventMu0 L Q) * a n ^ 2 := by
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.sum_eq_single m]
  · simp only [map_smul, smul_apply, smul_eq_mul,
      hillShiftedBilin_eigenH1_eigenH1, ↓reduceIte]; ring
  · intro n _ hnm
    simp only [map_smul, smul_apply, smul_eq_mul,
      hillShiftedBilin_eigenH1_eigenH1, hnm, ↓reduceIte, mul_zero]
  · intro hm'; exact absurd hm hm'

private theorem exists_h1_of_summable_energy (a : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ (hillEigenvalue L Q n + hillResolventMu0 L Q) * a n ^ 2) :
    ∃ w : AddCircle.PeriodicH L 1,
      (∀ k : ℕ, ⟪(hillEigenfunction L Q k).val, w.val⟫_ℝ = a k) ∧
      ∀ v : AddCircle.PeriodicH L 1,
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          a n * (hillEigenvalue L Q n + hillResolventMu0 L Q) *
            ⟪(hillEigenfunction L Q n).val, v.val⟫_ℝ)
          atTop (nhds (hillShiftedBilin L Q (hillResolventMu0 L Q) w v)) := by
  let μ₀ := hillResolventMu0 L Q
  let B := hillShiftedBilin L Q μ₀
  let s : ℕ → AddCircle.PeriodicH L 1 := fun N ↦ ∑ n ∈ Finset.range N, a n • eigenH1 L Q n
  have hc : 0 < min 1 (μ₀ - ‖Q‖) := lt_min zero_lt_one (sub_pos.2 (hillResolventMu0_lt L Q))
  have hs_cauchy : CauchySeq s := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha.hasSum.tendsto_sum_nat.cauchySeq
      (min 1 (μ₀ - ‖Q‖) * ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hdiff : s n - s m = ∑ k ∈ Finset.Ico m n, a k • eigenH1 L Q k :=
      (eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico (fun k ↦ a k • eigenH1 L Q k) hmn)).symm
    have hnorm_sq : min 1 (μ₀ - ‖Q‖) * ‖s m - s n‖ ^ 2 ≤
        ∑ k ∈ Finset.Ico m n, (hillEigenvalue L Q k + μ₀) * a k ^ 2 := by
      rw [norm_sub_rev]
      calc
        min 1 (μ₀ - ‖Q‖) * ‖s n - s m‖ ^ 2
            = min 1 (μ₀ - ‖Q‖) * ‖s n - s m‖ * ‖s n - s m‖ := by ring
        _ ≤ B (s n - s m) (s n - s m) := hillShiftedBilin_self_ge L Q μ₀ (s n - s m)
        _ = ∑ k ∈ Finset.Ico m n, (hillEigenvalue L Q k + μ₀) * a k ^ 2 := by
              rw [hdiff]; exact hillShiftedBilin_sum_eigenH1_self L Q a (Finset.Ico m n)
    have hico_lt : ∑ k ∈ Finset.Ico m n, (hillEigenvalue L Q k + μ₀) * a k ^ 2 <
        min 1 (μ₀ - ‖Q‖) * ε ^ 2 := by
      have hnn : 0 ≤ ∑ k ∈ Finset.Ico m n, (hillEigenvalue L Q k + μ₀) * a k ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ by
          have hpos : 0 < hillEigenvalue L Q k + μ₀ := hillEigenvalue_add_mu0_pos L Q k
          positivity
      have hd := hN n hn m hm
      rwa [Real.dist_eq,
        ← Finset.sum_range_add_sum_Ico (fun k ↦ (hillEigenvalue L Q k + μ₀) * a k ^ 2) hmn,
        add_sub_cancel_left, abs_of_nonneg hnn] at hd
    rw [dist_eq_norm]; refine (sq_lt_sq₀ (norm_nonneg _) hε.le).1 ?_; nlinarith
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hs_cauchy
  refine ⟨w, fun k ↦ ?_, fun v ↦ ?_⟩
  · have hcont : Continuous fun u : AddCircle.PeriodicH L 1 ↦
        ⟪(hillEigenfunction L Q k).val, u.val⟫_ℝ :=
      ((innerSL ℝ (hillEigenfunction L Q k).val).continuous.comp
        (AddCircle.PeriodicH.toL2 L 1).continuous).congr fun u ↦ by
          simp [AddCircle.PeriodicH.toL2_apply]
    refine tendsto_nhds_unique (hcont.tendsto w |>.comp hw_lim) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop k] with N hN
    dsimp only [s, Function.comp_apply]; rw [inner_eigenfunction_sum_eigenH1,
      ite_eq_left_iff.2 fun h ↦ absurd (Finset.mem_range.2 hN) h]
  · refine (((B.flip v).continuous).tendsto w |>.comp hw_lim).congr fun N ↦ ?_
    dsimp only [s, Function.comp_apply]; rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply,
      hillShiftedBilin_eigenH1_right]; ring

private theorem hasSum_hillEigenbasis_inner_mul_const
    (u v : Lp ℝ 2 (volume : Measure (AddCircle L))) (c : ℝ) :
    HasSum (fun n : ℕ ↦
      c * ⟪u, (hillEigenfunction L Q n).val⟫_ℝ * ⟪(hillEigenfunction L Q n).val, v⟫_ℝ)
      (c * ⟪u, v⟫_ℝ) := by
  have h0 := ((hillEigenbasis L Q).hasSum_inner_mul_inner u v).mul_left c
  convert h0 using 1; ext n; rw [hillEigenbasis_apply]; ring

/-- Spectral series expansion of `hillForm L Q v v` for `v ∈ H¹_per([0, L])`. -/
theorem hillForm_eq_tsum (v : AddCircle.PeriodicH L 1) :
    Summable (fun n : ℕ ↦ hillEigenvalue L Q n * ⟪v.val, (hillEigenfunction L Q n).val⟫_ℝ ^ 2) ∧
      hillForm L Q v v =
        ∑' n : ℕ, hillEigenvalue L Q n * ⟪v.val, (hillEigenfunction L Q n).val⟫_ℝ ^ 2 := by
  let μ₀ := hillResolventMu0 L Q
  let B := hillShiftedBilin L Q μ₀
  let a : ℕ → ℝ := fun n ↦ ⟪v.val, (hillEigenfunction L Q n).val⟫_ℝ
  have hlam_pos : ∀ n : ℕ, 0 < hillEigenvalue L Q n + μ₀ := hillEigenvalue_add_mu0_pos L Q
  have hpart : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (hillEigenvalue L Q n + μ₀) * a n ^ 2 ≤ B v v := fun N ↦ by
    let sN : AddCircle.PeriodicH L 1 := ∑ n ∈ Finset.range N, a n • eigenH1 L Q n
    have horth_rem : B sN (v - sN) = 0 := by
      dsimp only [sN]; rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hillShiftedBilin_eigenH1_right,
        AddCircle.PeriodicH.val_sub, inner_sub_right, inner_eigenfunction_sum_eigenH1,
        ite_eq_left_iff.2 (fun h ↦ absurd hn h)]
      simp [a, real_inner_comm]
    have hrem_nn : 0 ≤ B (v - sN) (v - sN) :=
      (isCoercive_hillShiftedBilin L Q (hillResolventMu0_lt L Q)).apply_self_nonneg (v - sN)
    have hsplit : B v v = B sN sN + B (v - sN) (v - sN) := by
      have hv : v = sN + (v - sN) := (add_sub_cancel sN v).symm
      conv_lhs => rw [hv]
      simp only [map_add, add_apply, horth_rem]
      have hsym : B (v - sN) sN = B sN (v - sN) := by
        simp only [B, hillShiftedBilin_apply]; rw [hillForm_symm, real_inner_comm]
      rw [hsym, horth_rem]; ring
    have hBsN := hillShiftedBilin_sum_eigenH1_self L Q a (Finset.range N)
    linarith
  have ha_sum : Summable (fun n : ℕ ↦ (hillEigenvalue L Q n + μ₀) * a n ^ 2) :=
    summable_of_sum_range_le (fun n ↦ mul_nonneg (hlam_pos n).le (sq_nonneg _)) hpart
  obtain ⟨w, hw_coeff, hw_lim⟩ := exists_h1_of_summable_energy L Q a ha_sum
  have hw_eq_v : w = v := by
    apply AddCircle.PeriodicH.val_injective; apply (hillEigenbasis L Q).repr.injective; ext n
    rw [(hillEigenbasis L Q).repr_apply_apply, (hillEigenbasis L Q).repr_apply_apply,
      hillEigenbasis_apply, hw_coeff n, real_inner_comm]
  have hE : HasSum (fun n : ℕ ↦ (hillEigenvalue L Q n + μ₀) * a n ^ 2) (B v v) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ mul_nonneg (hlam_pos n).le (sq_nonneg _))]
    convert hw_eq_v ▸ hw_lim v using 1; ext N
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [a]; rw [real_inner_comm (hillEigenfunction L Q n).val v.val]; ring
  have hL2 : HasSum (fun n : ℕ ↦ μ₀ * a n ^ 2) (μ₀ * ‖v.val‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    convert hasSum_hillEigenbasis_inner_mul_const L Q v.val v.val μ₀ using 1
    ext n; dsimp only [a]; rw [real_inner_comm v.val]; ring
  have hsub := hE.sub hL2
  have hfun : (fun n : ℕ ↦ (hillEigenvalue L Q n + μ₀) * a n ^ 2 - μ₀ * a n ^ 2) =
      (fun n : ℕ ↦ hillEigenvalue L Q n * a n ^ 2) := by ext n; ring
  have hB_sub : B v v - μ₀ * ‖v.val‖ ^ 2 = hillForm L Q v v := by
    simp only [B, hillShiftedBilin_apply, real_inner_self_eq_norm_sq]; ring
  rw [hfun, hB_sub] at hsub
  exact ⟨hsub.summable, hsub.tsum_eq.symm⟩


/-- **Fredholm alternative** in `L²(AddCircle L)`: `f ∈ range (hillOp L Q)` if and only if `f`
is `L²`-orthogonal to every `p ∈ ker (hillOp L Q)`. -/
theorem mem_range_hillOp_iff (f : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    f ∈ Set.range (hillOp L Q) ↔
      ∀ p : AddCircle.PeriodicH L 2, hillOp L Q p = 0 → ⟪f, p.val⟫_ℝ = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ p hp; rw [inner_hillOp_comm, hp, inner_zero_right]
  · intro horth
    let μ₀ := hillResolventMu0 L Q
    let c : ℕ → ℝ := fun k ↦
      if hillEigenvalue L Q k = 0 then 0
      else (hillEigenvalue L Q k)⁻¹ * ⟪(hillEigenbasis L Q) k, f⟫_ℝ
    have hc_sum : Summable (fun k : ℕ ↦ (hillEigenvalue L Q k + μ₀) * c k ^ 2) := by
      obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.1 (tendsto_hillEigenvalue_atTop L Q)) 1
      have hf_sum : Summable (fun k : ℕ ↦ ⟪(hillEigenbasis L Q) k, f⟫_ℝ ^ 2) := by
        convert (hillEigenbasis L Q).summable_inner_mul_inner f f using 1
        ext k; rw [real_inner_comm f, sq]
      refine (summable_nat_add_iff K).1 ?_
      refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
        (((summable_nat_add_iff K).2 hf_sum).mul_left (1 + μ₀))
      · have hpos : 0 < hillEigenvalue L Q (k + K) + μ₀ :=
          hillEigenvalue_add_mu0_pos L Q (k + K)
        positivity
      · have hlam_ge : 1 ≤ hillEigenvalue L Q (k + K) := hK (k + K) (Nat.le_add_left K k)
        have hlam_ne : hillEigenvalue L Q (k + K) ≠ 0 := by linarith
        have hc_eq : c (k + K) =
            (hillEigenvalue L Q (k + K))⁻¹ * ⟪(hillEigenbasis L Q) (k + K), f⟫_ℝ :=
          ite_eq_right_iff.2 fun h ↦ absurd h hlam_ne
        rw [hc_eq, mul_pow]
        have hμ0_nn : 0 ≤ μ₀ := by dsimp [μ₀, hillResolventMu0]; positivity
        have hratio : (hillEigenvalue L Q (k + K) + μ₀) * (hillEigenvalue L Q (k + K))⁻¹ ^ 2 ≤
            1 + μ₀ := by
          rw [inv_pow, mul_comm, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos (by linarith))]
          nlinarith [show hillEigenvalue L Q (k + K) ≤ hillEigenvalue L Q (k + K) ^ 2 by nlinarith]
        nlinarith [sq_nonneg (⟪(hillEigenbasis L Q) (k + K), f⟫_ℝ)]
    obtain ⟨w, hw_coeff, hw_lim⟩ := exists_h1_of_summable_energy L Q c hc_sum
    have hw_var : ∀ v : AddCircle.PeriodicH L 1, hillForm L Q w v = ⟪f, v.val⟫_ℝ := fun v ↦ by
      have hterm_norm : Summable (fun k : ℕ ↦
          ‖c k * (hillEigenvalue L Q k + μ₀) * ⟪(hillEigenfunction L Q k).val, v.val⟫_ℝ‖) := by
        have hv_sum : Summable (fun k : ℕ ↦
            (hillEigenvalue L Q k + μ₀) * ⟪v.val, (hillEigenfunction L Q k).val⟫_ℝ ^ 2) := by
          have h1 := (hillForm_eq_tsum L Q v).1
          have h2 := ((hillEigenbasis L Q).summable_inner_mul_inner v.val v.val).mul_left μ₀
          convert h1.add h2 using 1
          ext k; rw [hillEigenbasis_apply, real_inner_comm (hillEigenfunction L Q k).val v.val, sq]
          ring
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hc_sum.add hv_sum)
        have hpos : 0 < hillEigenvalue L Q k + μ₀ := hillEigenvalue_add_mu0_pos L Q k
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hpos,
          real_inner_comm v.val (hillEigenfunction L Q k).val]
        have hquad : 0 ≤ (hillEigenvalue L Q k + μ₀) *
            (|c k| - |⟪v.val, (hillEigenfunction L Q k).val⟫_ℝ|) ^ 2 := by positivity
        have hquad_exp : (hillEigenvalue L Q k + μ₀) *
            (|c k| - |⟪v.val, (hillEigenfunction L Q k).val⟫_ℝ|) ^ 2 =
            (hillEigenvalue L Q k + μ₀) * c k ^ 2 +
            (hillEigenvalue L Q k + μ₀) * ⟪v.val, (hillEigenfunction L Q k).val⟫_ℝ ^ 2 -
            2 * (|c k| * (hillEigenvalue L Q k + μ₀) *
              |⟪v.val, (hillEigenfunction L Q k).val⟫_ℝ|) := by
          rw [sub_sq, sq_abs, sq_abs]; ring
        have hnonneg2 : 0 ≤ |c k| * (hillEigenvalue L Q k + μ₀) *
            |⟪v.val, (hillEigenfunction L Q k).val⟫_ℝ| := by positivity
        linarith
      have hE : HasSum (fun k : ℕ ↦
          c k * (hillEigenvalue L Q k + μ₀) * ⟪(hillEigenfunction L Q k).val, v.val⟫_ℝ)
          (hillShiftedBilin L Q μ₀ w v) :=
        (hasSum_iff_tendsto_nat_of_summable_norm hterm_norm).2 (hw_lim v)
      have hL2 : HasSum (fun k : ℕ ↦ c k * μ₀ * ⟪(hillEigenfunction L Q k).val, v.val⟫_ℝ)
          (μ₀ * ⟪w.val, v.val⟫_ℝ) := by
        convert hasSum_hillEigenbasis_inner_mul_const L Q w.val v.val μ₀ using 1
        ext k; rw [real_inner_comm (hillEigenfunction L Q k).val w.val, hw_coeff k]; ring
      have hsub := hE.sub hL2
      have hfun_sub : (fun k : ℕ ↦
          c k * (hillEigenvalue L Q k + μ₀) * ⟪(hillEigenfunction L Q k).val, v.val⟫_ℝ -
            c k * μ₀ * ⟪(hillEigenfunction L Q k).val, v.val⟫_ℝ) =
          fun k : ℕ ↦ ⟪f, (hillEigenbasis L Q) k⟫_ℝ * ⟪(hillEigenbasis L Q) k, v.val⟫_ℝ := by
        ext k; rw [hillEigenbasis_apply]
        have hck : c k * hillEigenvalue L Q k = ⟪f, (hillEigenfunction L Q k).val⟫_ℝ := by
          dsimp only [c]
          by_cases hk : hillEigenvalue L Q k = 0
          · rw [ite_eq_left_iff.2 fun h ↦ absurd hk h, zero_mul]
            exact (horth (hillEigenfunction L Q k) (by
              rw [hillOp_hillEigenfunction, hk, zero_smul])).symm
          · rw [ite_eq_right_iff.2 fun h ↦ absurd h hk, hillEigenbasis_apply, mul_comm,
              ← mul_assoc, mul_inv_cancel₀ hk, one_mul, real_inner_comm]
        calc
          c k * (hillEigenvalue L Q k + μ₀) * ⟪(hillEigenfunction L Q k).val, v.val⟫_ℝ -
              c k * μ₀ * ⟪(hillEigenfunction L Q k).val, v.val⟫_ℝ =
            (c k * hillEigenvalue L Q k) * ⟪(hillEigenfunction L Q k).val, v.val⟫_ℝ := by ring
          _ = ⟪f, (hillEigenfunction L Q k).val⟫_ℝ * ⟪(hillEigenfunction L Q k).val, v.val⟫_ℝ := by
            rw [hck]
      rw [hfun_sub, show hillShiftedBilin L Q μ₀ w v - μ₀ * ⟪w.val, v.val⟫_ℝ =
        hillForm L Q w v by rw [hillShiftedBilin_apply]; ring] at hsub
      exact hsub.unique ((hillEigenbasis L Q).hasSum_inner_mul_inner f v.val)
    obtain ⟨u, _, hu_eq⟩ := contDiff_two_of_forall_hillForm_eq L Q w f hw_var
    exact ⟨u, hu_eq⟩

/-- Classical `C²` `L`-periodic Fredholm alternative: `-u'' + Q_r u = f_r` admits a `C²`
`L`-periodic solution if and only if `f_r` is `L²([0, L])`-orthogonal to all `L`-periodic
solutions of `-p'' + Q_r p = 0`. -/
theorem exists_contDiff_hillOp_eq_of_ortho {Q_r f_r : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L)
    (hfr : Continuous f_r) (hpfr : Function.Periodic f_r L) :
    (∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ Function.Periodic u L ∧
        ∀ x : ℝ, -iteratedDeriv 2 u x + Q_r x * u x = f_r x) ↔
      ∀ p : ℝ → ℝ, IsHillSol Q_r p → Function.Periodic p L →
        ∫ x in (0 : ℝ)..L, f_r x * p x = 0 := by
  let Q := AddCircle.liftContinuous L hQr hpQr
  let f := AddCircle.liftRealL2 L hfr hpfr
  constructor
  · rintro ⟨u, hucd, huper, hueq⟩ p hp hpper
    let uH := AddCircle.PeriodicH.ofContDiffTwo L hucd huper
    let pH := AddCircle.PeriodicH.ofContDiffTwo L ((isHillSol_iff _ _).1 hp).1 hpper
    have hu_eq : hillOp L Q uH = f :=
      hillOp_ofContDiffTwo_eq_liftRealL2 L hQr hpQr hfr hpfr hucd huper hueq
    have hp_ker : hillOp L Q pH = 0 := by
      rw [hillOp_eq_zero_iff_isHillSol L hQr hpQr]
      simpa [pH, AddCircle.PeriodicH.toContinuousMap_ofContDiffTwo] using hp
    have hinner0 := (mem_range_hillOp_iff L Q f).1 ⟨uH, hu_eq⟩ pH hp_ker
    rwa [AddCircle.PeriodicH.val_ofContDiffTwo, AddCircle.inner_liftRealL2] at hinner0
  · intro horth
    have hmem : f ∈ Set.range (hillOp L Q) := by
      rw [mem_range_hillOp_iff]
      intro p hp_ker
      let p₀ : ℝ → ℝ := fun x : ℝ ↦ p.toContinuousMap L (by decide) x
      have hp_sol : IsHillSol Q_r p₀ := (hillOp_eq_zero_iff_isHillSol L hQr hpQr p).1 hp_ker
      have hp_per : Function.Periodic p₀ L := AddCircle.PeriodicH.periodic_toContinuousMap_coe L p _
      rw [← AddCircle.PeriodicH.liftRealL2_toContinuousMap L (by decide) p,
        AddCircle.inner_liftRealL2]
      exact horth p₀ hp_sol hp_per
    obtain ⟨uH, hu_eq⟩ := hmem
    rw [hillOp_apply] at hu_eq
    exact ⟨_, AddCircle.PeriodicH.contDiff_two_of_hill_eq L hQr hpQr hfr hpfr uH hu_eq⟩


end EigenData

end SpectralTheory

end HillOperator
