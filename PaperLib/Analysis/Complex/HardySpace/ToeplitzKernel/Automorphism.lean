/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ToeplitzKernel.Basic
public import PaperLib.Analysis.Complex.HardySpace.ToeplitzKernel.Multiplier

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Disc Automorphisms and Boundary Pullback on $L^\infty(\mathbb{T})$

This module defines Möbius disc automorphisms $\psi_{u, a}(z) = u(a - z)/(1 - \bar{a}z)$, their
boundary circle homeomorphisms $\tilde{\psi}_{u, a}$, their inner boundary multipliers in
$H^\infty(\mathbb{T})$, and the induced isometric $*$-algebra automorphism
`Hardy.compDiskAutomorphismLinf` preserving $H^\infty(\mathbb{T})$ and inner multipliers,

## Main declarations

- `Hardy.diskAutomorphism`, `Hardy.diskAutomorphism_def`, `Hardy.diskAutomorphismInv`,
  `Hardy.diskAutomorphismInv_def`, `Hardy.diskAutomorphism_apply_zero`,
  `Hardy.diskAutomorphism_apply_center`, `Hardy.mapsTo_ball_diskAutomorphism`,
  `Hardy.mapsTo_ball_diskAutomorphismInv`, `Hardy.differentiableOn_diskAutomorphism`,
  `Hardy.differentiableOn_diskAutomorphismInv`, `Hardy.norm_diskAutomorphism_of_norm_eq_one`,
  `Hardy.norm_diskAutomorphismInv_of_norm_eq_one`, `Hardy.diskAutomorphismInv_comp`,
  `Hardy.diskAutomorphism_comp_inv`.
- `Hardy.diskAutomorphismBoundary`, `Hardy.diskAutomorphismBoundaryInv`,
  `Hardy.toCircle_diskAutomorphismBoundary`, `Hardy.toCircle_diskAutomorphismBoundaryInv`,
  `Hardy.continuous_diskAutomorphismBoundary`, `Hardy.continuous_diskAutomorphismBoundaryInv`,
  `Hardy.leftInverse_diskAutomorphismBoundary`,
  `Hardy.rightInverse_diskAutomorphismBoundary`, `Hardy.memLp_diskAutomorphismBoundary`,
  `Hardy.diskAutomorphismMultiplier`, `Hardy.diskAutomorphismMultiplier_def`,
  `Hardy.coeFn_diskAutomorphismMultiplier_ae`,
  `Hardy.isInnerMultiplier_diskAutomorphismMultiplier`,
  `Hardy.diskFunction_toeplitz_diskAutomorphismMultiplier`.
- `Hardy.compDiskAutomorphismLinf`, `Hardy.coeFn_compDiskAutomorphismLinf_ae`,
  `Hardy.compDiskAutomorphismLinf_mul`, `Hardy.compDiskAutomorphismLinf_star`,
  `Hardy.compDiskAutomorphismLinf_one`, `Hardy.map_haar_diskAutomorphismBoundary_le`,
  `Hardy.map_haar_diskAutomorphismBoundaryInv_le`,
  `Hardy.integral_poissonWeight_mul_fourier_comp`, `Hardy.poissonWeight`,
  `Hardy.poissonWeight_def`, `Hardy.weightMultiplierFn`, `Hardy.weightMultiplierFn_def`,
  `Hardy.memLp_weightMultiplierFn`, `Hardy.weightMultiplier`, `Hardy.coeFn_weightMultiplier_ae`,
  `Hardy.weightMultiplier_mem_hardyMultiplierAlgebra`,
  `Hardy.diskFunction_toeplitz_weightMultiplier`.

## References

* Yuxia Liang, Jonathan R. Partington, *Cyclic nearly invariant subspaces for semigroups of
  isometries*, arXiv:2309.08306 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

open TauCeti

namespace Hardy

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma cont_toC : Continuous toC :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

private def homeoCircle : UnitAddCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero

private lemma homeoCircle_apply (t : UnitAddCircle) :
    (homeoCircle t : ℂ) = toC t := by
  dsimp only [homeoCircle, toC]
  rw [AddCircle.homeomorphCircle_apply]

private lemma toC_homeoCircle_symm (z : Circle) :
    toC (homeoCircle.symm z) = (z : ℂ) := by
  rw [← homeoCircle_apply, homeoCircle.apply_symm_apply]

private lemma radialSeq_spec :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ (∀ n, r n < 1) ∧ Tendsto r atTop (𝓝 1) := by
  refine ⟨fun n ↦ 1 - 1 / ((n : ℝ) + 2), fun n ↦ ?_, fun n ↦ sub_lt_self 1 (by positivity), ?_⟩
  · have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

/-! ### Disc automorphisms and their algebraic/analytic properties -/

section DiskAutomorphism

/-- The disc automorphism $\psi_{u, a}(z) = u\,(a - z)/(1 - \bar{a} z)$ for $u \in S^1$ and
$a \in B(0, 1)$. -/
def diskAutomorphism (u : Circle) (a : Metric.ball (0 : ℂ) 1) (z : ℂ) : ℂ :=
  (u : ℂ) * ((a.val - z) / (1 - starRingEnd ℂ a.val * z))

/-- Explicit formula for `Hardy.diskAutomorphism`. -/
theorem diskAutomorphism_def (u : Circle) (a : Metric.ball (0 : ℂ) 1) (z : ℂ) :
    diskAutomorphism u a z = (u : ℂ) * ((a.val - z) / (1 - starRingEnd ℂ a.val * z)) :=
  (rfl)

/-- The inverse disc automorphism $\psi_{u, a}^{-1}(w) = (a - \bar{u} w)/(1 - \bar{a}\bar{u} w)$
for $u \in S^1$ and $a \in B(0, 1)$. -/
def diskAutomorphismInv (u : Circle) (a : Metric.ball (0 : ℂ) 1) (w : ℂ) : ℂ :=
  (a.val - starRingEnd ℂ (u : ℂ) * w) / (1 - starRingEnd ℂ a.val * (starRingEnd ℂ (u : ℂ) * w))

/-- Explicit formula for `Hardy.diskAutomorphismInv`. -/
theorem diskAutomorphismInv_def (u : Circle) (a : Metric.ball (0 : ℂ) 1) (w : ℂ) :
    diskAutomorphismInv u a w =
      (a.val - starRingEnd ℂ (u : ℂ) * w) /
        (1 - starRingEnd ℂ a.val * (starRingEnd ℂ (u : ℂ) * w)) :=
  (rfl)

/-- Value of `Hardy.diskAutomorphism u a` at the origin. -/
@[simp]
theorem diskAutomorphism_apply_zero (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    diskAutomorphism u a 0 = (u : ℂ) * a.val := by
  simp [diskAutomorphism_def]

/-- `Hardy.diskAutomorphism u a` vanishes at its center $a$. -/
@[simp]
theorem diskAutomorphism_apply_center (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    diskAutomorphism u a a.val = 0 := by
  simp [diskAutomorphism_def]

private lemma one_sub_conj_a_mul_ne_zero (a : Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - starRingEnd ℂ a.val * z ≠ 0 :=
  one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz (mem_ball_zero_iff.mp a.property)

private lemma one_sub_conj_au_mul_ne_zero (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 - starRingEnd ℂ a.val * (starRingEnd ℂ (u : ℂ) * w) ≠ 0 := by
  refine one_sub_conj_a_mul_ne_zero a ?_
  rw [norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul]
  exact hw

private lemma one_sub_norm_a_sq_pos (a : Metric.ball (0 : ℂ) 1) :
    0 < 1 - ‖a.val‖ ^ 2 := by
  have ha : ‖a.val‖ < 1 := mem_ball_zero_iff.mp a.property
  nlinarith [norm_nonneg a.val]

/-- `Hardy.diskAutomorphism u a` maps the open unit disc into itself. -/
theorem mapsTo_ball_diskAutomorphism (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    MapsTo (diskAutomorphism u a) (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro z hz
  rw [diskAutomorphism_def, mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul,
    show (a.val - z) / (1 - starRingEnd ℂ a.val * z) =
        -((z - a.val) / (1 - starRingEnd ℂ a.val * z)) by
      ring,
    norm_neg]
  exact mem_ball_zero_iff.mp
    (mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp a.property) hz)

/-- `Hardy.diskAutomorphismInv u a` maps the open unit disc into itself. -/
theorem mapsTo_ball_diskAutomorphismInv (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    MapsTo (diskAutomorphismInv u a) (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro w hw
  have hw' : starRingEnd ℂ (u : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul]
    exact mem_ball_zero_iff.mp hw
  have h := mapsTo_ball_diskAutomorphism 1 a hw'
  simpa only [diskAutomorphism_def, diskAutomorphismInv_def, Circle.coe_one, one_mul] using h

/-- `Hardy.diskAutomorphism u a` is holomorphic on the open unit disc. -/
theorem differentiableOn_diskAutomorphism (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (diskAutomorphism u a) (Metric.ball 0 1) := by
  have hfun : diskAutomorphism u a =
      fun z ↦ (-(u : ℂ)) * ((z - a.val) / (1 - starRingEnd ℂ a.val * z)) := by
    funext z; rw [diskAutomorphism_def]; ring
  rw [hfun]
  exact (differentiableOn_const _).mul
    (differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp a.property))

/-- `Hardy.diskAutomorphismInv u a` is holomorphic on the open unit disc. -/
theorem differentiableOn_diskAutomorphismInv (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (diskAutomorphismInv u a) (Metric.ball 0 1) := by
  have hfun : diskAutomorphismInv u a =
      (diskAutomorphism 1 a) ∘ (fun w : ℂ ↦ starRingEnd ℂ (u : ℂ) * w) := by
    funext w; simp [diskAutomorphism_def, diskAutomorphismInv_def]
  rw [hfun]
  refine (differentiableOn_diskAutomorphism 1 a).comp
    ((differentiableOn_const _).mul differentiableOn_id) ?_
  intro w hw
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul]
  exact mem_ball_zero_iff.mp hw

/-- `Hardy.diskAutomorphism u a` has modulus $1$ on the unit circle. -/
theorem norm_diskAutomorphism_of_norm_eq_one (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖diskAutomorphism u a z‖ = 1 := by
  have ha : ‖a.val‖ < 1 := mem_ball_zero_iff.mp a.property
  have hden_pos := norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le ha
  have hid := norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a.val
  rw [hz, one_pow, sub_self, zero_mul, sub_eq_zero] at hid
  rw [diskAutomorphism_def, norm_mul, Circle.norm_coe, one_mul, norm_div, norm_sub_rev,
    (sq_eq_sq₀ (norm_nonneg _) hden_pos.le).mp hid.symm, div_self hden_pos.ne']

/-- `Hardy.diskAutomorphismInv u a` has modulus $1$ on the unit circle. -/
theorem norm_diskAutomorphismInv_of_norm_eq_one (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {w : ℂ} (hw : ‖w‖ = 1) :
    ‖diskAutomorphismInv u a w‖ = 1 := by
  have hw' : ‖starRingEnd ℂ (u : ℂ) * w‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul, hw]
  simpa only [diskAutomorphism_def, diskAutomorphismInv_def, Circle.coe_one, one_mul] using
    norm_diskAutomorphism_of_norm_eq_one 1 a hw'

/-- Left-inverse identity $\psi_{u, a}^{-1}(\psi_{u, a}(z)) = z$ on the closed unit disc. -/
theorem diskAutomorphismInv_comp (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    diskAutomorphismInv u a (diskAutomorphism u a z) = z := by
  have hden1 : 1 - starRingEnd ℂ a.val * z ≠ 0 := one_sub_conj_a_mul_ne_zero a hz
  have hu : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe]; norm_num
  have h1a : 1 - starRingEnd ℂ a.val * a.val ≠ 0 := by
    rw [Complex.conj_mul']
    exact_mod_cast (one_sub_norm_a_sq_pos a).ne'
  rw [diskAutomorphismInv_def, diskAutomorphism_def, ← mul_assoc, hu, one_mul]
  have hden2 : 1 - starRingEnd ℂ a.val * ((a.val - z) / (1 - starRingEnd ℂ a.val * z)) =
      (1 - starRingEnd ℂ a.val * a.val) / (1 - starRingEnd ℂ a.val * z) := by
    refine eq_div_of_mul_eq hden1 ?_
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden1]
    ring
  have hnum2 : a.val - (a.val - z) / (1 - starRingEnd ℂ a.val * z) =
      z * (1 - starRingEnd ℂ a.val * a.val) / (1 - starRingEnd ℂ a.val * z) := by
    refine eq_div_of_mul_eq hden1 ?_
    rw [sub_mul, div_mul_cancel₀ _ hden1]
    ring
  rw [hden2, hnum2, div_div_div_cancel_right₀ hden1, mul_div_cancel_right₀ _ h1a]

/-- Right-inverse identity $\psi_{u, a}(\psi_{u, a}^{-1}(w)) = w$ on the closed unit disc. -/
theorem diskAutomorphism_comp_inv (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    diskAutomorphism u a (diskAutomorphismInv u a w) = w := by
  have hden1 : 1 - starRingEnd ℂ a.val * (starRingEnd ℂ (u : ℂ) * w) ≠ 0 :=
    one_sub_conj_au_mul_ne_zero u a hw
  have hu : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
    rw [Complex.mul_conj', Circle.norm_coe]; norm_num
  have h1a : 1 - starRingEnd ℂ a.val * a.val ≠ 0 := by
    rw [Complex.conj_mul']
    exact_mod_cast (one_sub_norm_a_sq_pos a).ne'
  rw [diskAutomorphism_def, diskAutomorphismInv_def]
  set v : ℂ := starRingEnd ℂ (u : ℂ) * w
  have hden2 : 1 - starRingEnd ℂ a.val * ((a.val - v) / (1 - starRingEnd ℂ a.val * v)) =
      (1 - starRingEnd ℂ a.val * a.val) / (1 - starRingEnd ℂ a.val * v) := by
    refine eq_div_of_mul_eq hden1 ?_
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden1]
    ring
  have hnum2 : a.val - (a.val - v) / (1 - starRingEnd ℂ a.val * v) =
      v * (1 - starRingEnd ℂ a.val * a.val) / (1 - starRingEnd ℂ a.val * v) := by
    refine eq_div_of_mul_eq hden1 ?_
    rw [sub_mul, div_mul_cancel₀ _ hden1]
    ring
  rw [hden2, hnum2, div_div_div_cancel_right₀ hden1, mul_div_cancel_right₀ _ h1a]
  calc (u : ℂ) * v = ((u : ℂ) * starRingEnd ℂ (u : ℂ)) * w := by dsimp only [v]; ring
    _ = w := by rw [hu, one_mul]

/-- The boundary circle homeomorphism $\tilde{\psi}_{u, a} \colon \mathbb{T} \to \mathbb{T}$
satisfying $e^{2\pi i \tilde{\psi}_{u, a}(t)} = \psi_{u, a}(e^{2\pi i t})$. -/
def diskAutomorphismBoundary (u : Circle) (a : Metric.ball (0 : ℂ) 1) (t : UnitAddCircle) :
    UnitAddCircle :=
  homeoCircle.symm ⟨diskAutomorphism u a (toC t),
    mem_sphere_zero_iff_norm.mpr (norm_diskAutomorphism_of_norm_eq_one u a (Circle.norm_coe _))⟩

/-- The inverse boundary circle homeomorphism $\tilde{\psi}_{u, a}^{-1} \colon \mathbb{T} \to
\mathbb{T}$. -/
def diskAutomorphismBoundaryInv (u : Circle) (a : Metric.ball (0 : ℂ) 1) (t : UnitAddCircle) :
    UnitAddCircle :=
  homeoCircle.symm ⟨diskAutomorphismInv u a (toC t),
    mem_sphere_zero_iff_norm.mpr (norm_diskAutomorphismInv_of_norm_eq_one u a (Circle.norm_coe _))⟩

@[simp]
theorem toCircle_diskAutomorphismBoundary (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    (t : UnitAddCircle) :
    (AddCircle.toCircle (diskAutomorphismBoundary u a t) : ℂ) =
      diskAutomorphism u a (AddCircle.toCircle t : ℂ) :=
  toC_homeoCircle_symm _

@[simp]
theorem toCircle_diskAutomorphismBoundaryInv (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    (t : UnitAddCircle) :
    (AddCircle.toCircle (diskAutomorphismBoundaryInv u a t) : ℂ) =
      diskAutomorphismInv u a (AddCircle.toCircle t : ℂ) :=
  toC_homeoCircle_symm _

theorem continuous_diskAutomorphismBoundary (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    Continuous (diskAutomorphismBoundary u a) := by
  refine homeoCircle.symm.continuous.comp (Continuous.subtype_mk ?_ _)
  unfold diskAutomorphism
  exact continuous_const.mul ((continuous_const.sub cont_toC).div
    (continuous_const.sub (continuous_const.mul cont_toC))
    fun t ↦ one_sub_conj_a_mul_ne_zero a (Circle.norm_coe _).le)

theorem continuous_diskAutomorphismBoundaryInv (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    Continuous (diskAutomorphismBoundaryInv u a) := by
  refine homeoCircle.symm.continuous.comp (Continuous.subtype_mk ?_ _)
  unfold diskAutomorphismInv
  exact (continuous_const.sub (continuous_const.mul cont_toC)).div
    (continuous_const.sub (continuous_const.mul (continuous_const.mul cont_toC)))
    fun t ↦ one_sub_conj_au_mul_ne_zero u a (Circle.norm_coe _).le

theorem leftInverse_diskAutomorphismBoundary (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    Function.LeftInverse (diskAutomorphismBoundaryInv u a) (diskAutomorphismBoundary u a) := by
  intro t
  apply homeoCircle.injective; apply Circle.ext
  rw [homeoCircle_apply, homeoCircle_apply]
  change (AddCircle.toCircle (diskAutomorphismBoundaryInv u a (diskAutomorphismBoundary u a t)) :
      ℂ) = toC t
  rw [toCircle_diskAutomorphismBoundaryInv, toCircle_diskAutomorphismBoundary]
  exact diskAutomorphismInv_comp u a (Circle.norm_coe _).le

theorem rightInverse_diskAutomorphismBoundary (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    Function.RightInverse (diskAutomorphismBoundaryInv u a) (diskAutomorphismBoundary u a) := by
  intro t
  apply homeoCircle.injective; apply Circle.ext
  rw [homeoCircle_apply, homeoCircle_apply]
  change (AddCircle.toCircle (diskAutomorphismBoundary u a (diskAutomorphismBoundaryInv u a t)) :
      ℂ) = toC t
  rw [toCircle_diskAutomorphismBoundary, toCircle_diskAutomorphismBoundaryInv]
  exact diskAutomorphism_comp_inv u a (Circle.norm_coe _).le

/-- Essential boundedness of the boundary function of a disc automorphism. -/
theorem memLp_diskAutomorphismBoundary (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    MemLp (fun t : UnitAddCircle ↦ diskAutomorphism u a (AddCircle.toCircle t : ℂ)) ∞
      (AddCircle.haarAddCircle (T := 1)) :=
  memLp_top_of_bound (by
    have hcont : Continuous fun t : UnitAddCircle ↦ diskAutomorphism u a (toC t) :=
      (cont_toC.comp (continuous_diskAutomorphismBoundary u a)).congr fun t ↦
        toCircle_diskAutomorphismBoundary u a t
    exact hcont.aestronglyMeasurable) 1
    (Eventually.of_forall fun t ↦
      (norm_diskAutomorphism_of_norm_eq_one u a (Circle.norm_coe _)).le)

/-- The boundary $L^\infty(\mathbb{T})$ multiplier $t \mapsto \psi_{u, a}(e^{2\pi i t})$ of a
disc automorphism. -/
def diskAutomorphismMultiplier (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  (memLp_diskAutomorphismBoundary u a).toLp
    (fun t : UnitAddCircle ↦ diskAutomorphism u a (AddCircle.toCircle t : ℂ))

/-- Explicit `MemLp.toLp` definition of `Hardy.diskAutomorphismMultiplier`. -/
theorem diskAutomorphismMultiplier_def (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    diskAutomorphismMultiplier u a =
      (memLp_diskAutomorphismBoundary u a).toLp
        (fun t : UnitAddCircle ↦ diskAutomorphism u a (AddCircle.toCircle t : ℂ)) :=
  (rfl)

/-- Almost-everywhere boundary formula for `Hardy.diskAutomorphismMultiplier`. -/
theorem coeFn_diskAutomorphismMultiplier_ae (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    (diskAutomorphismMultiplier u a : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t ↦ diskAutomorphism u a (AddCircle.toCircle t : ℂ) :=
  (memLp_diskAutomorphismBoundary u a).coeFn_toLp

private lemma diskAutomorphismMultiplier_spec (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    diskAutomorphismMultiplier u a ∈ hardyMultiplierAlgebra ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz (diskAutomorphismMultiplier u a) (hardyBasis 0)).diskFunction w =
          diskAutomorphism u a w := by
  obtain ⟨r, hr0, hr1, hr_lim⟩ := radialSeq_spec
  refine mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae (M := 1)
    (differentiableOn_diskAutomorphism u a)
    (fun w hw ↦ (mem_ball_zero_iff.mp (mapsTo_ball_diskAutomorphism u a hw)).le)
    hr0 hr1 hr_lim ?_
  filter_upwards [coeFn_diskAutomorphismMultiplier_ae u a] with t ht
  rw [ht]
  have hcont : ContinuousAt (diskAutomorphism u a) (toC t) := by
    unfold diskAutomorphism
    exact continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      (one_sub_conj_a_mul_ne_zero a (Circle.norm_coe _).le))
  exact hcont.tendsto.comp (by
    simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hr_lim).mul_const (toC t))

/-- Every disc automorphism defines an inner multiplier in $H^\infty(\mathbb{T})$. -/
theorem isInnerMultiplier_diskAutomorphismMultiplier (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    IsInnerMultiplier (diskAutomorphismMultiplier u a) :=
  isInnerMultiplier_iff.mpr ⟨(diskAutomorphismMultiplier_spec u a).1,
    (coeFn_diskAutomorphismMultiplier_ae u a).mono fun t ht ↦ by
      rw [ht]; exact norm_diskAutomorphism_of_norm_eq_one u a (Circle.norm_coe _)⟩

/-- The holomorphic disk function of `Hardy.diskAutomorphismMultiplier u a` is
`Hardy.diskAutomorphism u a`. -/
theorem diskFunction_toeplitz_diskAutomorphismMultiplier
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (toeplitz (diskAutomorphismMultiplier u a) (hardyBasis 0)).diskFunction w =
      diskAutomorphism u a w :=
  (diskAutomorphismMultiplier_spec u a).2 w hw

/-! ### Poisson change of variables and boundary pullback on $L^\infty(\mathbb{T})$ -/

/-- The Poisson change-of-variables Jacobian density $(1 - |a|^2)/|1 - \bar{a} e^{2\pi i t}|^2$
on $\mathbb{T}$. -/
def poissonWeight (a : Metric.ball (0 : ℂ) 1) (t : UnitAddCircle) : ℝ :=
  (1 - ‖a.val‖ ^ 2) / ‖1 - starRingEnd ℂ a.val * toC t‖ ^ 2

private lemma poissonWeight_eq_poissonKernel (a : Metric.ball (0 : ℂ) 1) (t : UnitAddCircle) :
    poissonWeight a t = poissonKernel 0 a.val (toC t) := by
  have ht1 : ‖toC t‖ = 1 := Circle.norm_coe _
  have hden : ‖toC t - a.val‖ = ‖1 - starRingEnd ℂ a.val * toC t‖ := by
    calc ‖toC t - a.val‖ = ‖starRingEnd ℂ (toC t - a.val)‖ := (Complex.norm_conj _).symm
      _ = ‖starRingEnd ℂ (toC t) - starRingEnd ℂ a.val‖ := by rw [map_sub]
      _ = ‖toC t‖ * ‖starRingEnd ℂ (toC t) - starRingEnd ℂ a.val‖ := by rw [ht1, one_mul]
      _ = ‖toC t * (starRingEnd ℂ (toC t) - starRingEnd ℂ a.val)‖ := (norm_mul _ _).symm
      _ = ‖1 - starRingEnd ℂ a.val * toC t‖ := by
          congr 1
          have htc : toC t * starRingEnd ℂ (toC t) = 1 := by
            rw [Complex.mul_conj', ht1]; norm_num
          linear_combination htc
  simp only [poissonWeight, poissonKernel_def, sub_zero, ht1, one_pow, hden]

private lemma poissonWeight_nonneg (a : Metric.ball (0 : ℂ) 1) (t : UnitAddCircle) :
    0 ≤ poissonWeight a t :=
  div_nonneg (one_sub_norm_a_sq_pos a).le (sq_nonneg _)

private lemma poissonWeight_le (a : Metric.ball (0 : ℂ) 1) (t : UnitAddCircle) :
    poissonWeight a t ≤ (1 + ‖a.val‖) / (1 - ‖a.val‖) := by
  have ha : ‖a.val‖ < 1 := mem_ball_zero_iff.mp a.property
  have h1a : 0 < 1 - ‖a.val‖ := sub_pos.mpr ha
  have hden_ge : 1 - ‖a.val‖ ≤ ‖1 - starRingEnd ℂ a.val * toC t‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a.val * toC t)
    rw [norm_one, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one] at htri
    exact htri
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a.val * toC t‖ := h1a.trans_le hden_ge
  rw [poissonWeight, div_le_div_iff₀ (sq_pos_of_pos hden_pos) h1a]
  calc (1 - ‖a.val‖ ^ 2) * (1 - ‖a.val‖)
      = (1 + ‖a.val‖) * (1 - ‖a.val‖) ^ 2 := by ring
    _ ≤ (1 + ‖a.val‖) * ‖1 - starRingEnd ℂ a.val * toC t‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1a.le hden_ge 2) (by positivity)

private lemma continuous_poissonWeight (a : Metric.ball (0 : ℂ) 1) :
    Continuous (poissonWeight a) :=
  continuous_const.div
    (((continuous_const.sub (continuous_const.mul cont_toC)).norm).pow 2)
    fun _ ↦ pow_ne_zero 2
      (norm_ne_zero_iff.mpr (one_sub_conj_a_mul_ne_zero a (Circle.norm_coe _).le))

/-- Poisson change-of-variables formula on Fourier modes for a disc automorphism boundary map. -/
theorem integral_poissonWeight_mul_fourier_comp
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (n : ℤ) :
    ∫ t : UnitAddCircle,
        poissonWeight a t • AddCircle.fourier (T := 1) n (diskAutomorphismBoundary u a t)
        ∂AddCircle.haarAddCircle =
      ∫ t : UnitAddCircle, AddCircle.fourier (T := 1) n t ∂AddCircle.haarAddCircle := by
  have hnat (k : ℕ) :
      ∫ t : UnitAddCircle,
          poissonWeight a t • AddCircle.fourier (T :=
              1) (k : ℤ) (diskAutomorphismBoundary u a t) ∂μT =
        if k = 0 then (1 : ℂ) else 0 := by
    have hfun : (fun t : UnitAddCircle ↦
          poissonWeight a t • AddCircle.fourier (T := 1) (k : ℤ) (diskAutomorphismBoundary u a t)) =
        fun t ↦ poissonKernel 0 a.val (toC t) • (diskAutomorphism u a (toC t)) ^ k := by
      funext t
      rw [poissonWeight_eq_poissonKernel, AddCircle.fourier_apply, natCast_zsmul,
          AddCircle.toCircle_nsmul,
        Circle.coe_pow, toCircle_diskAutomorphismBoundary]
    rw [hfun]
    have htr := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun z : ℂ ↦ poissonKernel 0 a.val z • (diskAutomorphism u a z) ^ k) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at htr
    rw [htr]
    have hdiff : DiffContOnCl ℂ (fun z : ℂ ↦ (diskAutomorphism u a z) ^ k) (Metric.ball 0 1) := by
      refine ⟨(differentiableOn_diskAutomorphism u a).pow k, ?_⟩
      rw [closure_ball 0 one_ne_zero]
      refine ContinuousOn.pow ?_ k
      unfold diskAutomorphism
      exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun z hz ↦ one_sub_conj_a_mul_ne_zero a (mem_closedBall_zero_iff.mp hz))
    have havg := hdiff.circleAverage_re_herglotzRieszKernel_smul a.property
    have hcongr : Real.circleAverage
        (fun z : ℂ ↦ poissonKernel 0 a.val z • (diskAutomorphism u a z) ^ k) 0 1 =
        Real.circleAverage
        (Complex.re ∘ herglotzRieszKernel 0 a.val • fun z ↦ (diskAutomorphism u a z) ^ k) 0 1 :=
      Real.circleAverage_congr_sphere fun z _ ↦ by
        simp [poissonKernel_eq_re_herglotzRieszKernel]
    rw [hcongr, havg, diskAutomorphism_apply_center]
    cases k <;> simp
  have hRHS (m : ℤ) : ∫ t : UnitAddCircle, AddCircle.fourier (T := 1) m t ∂μT =
      if m = 0 then (1 : ℂ) else 0 := by
    have h := congrFun (AddCircle.fourierCoeff_fourier (T := 1) m) 0
    rw [AddCircle.fourierCoeff] at h
    simp only [neg_zero, AddCircle.fourier_zero, one_smul, Pi.single_apply] at h
    rw [h]
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm, Ne.symm hm]
  rw [hRHS n]
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [hnat k]; simp
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n)
    have hnk : n = -(k : ℤ) := by omega
    have hk0 : k ≠ 0 := by omega
    rw [hnk, ite_eq_right (by omega : -(k : ℤ) ≠ 0)]
    have hconj : ∫ t : UnitAddCircle,
          poissonWeight a t • AddCircle.fourier (T :=
              1) (-(k : ℤ)) (diskAutomorphismBoundary u a t) ∂μT =
        starRingEnd ℂ (∫ t : UnitAddCircle,
          poissonWeight a t • AddCircle.fourier (T :=
              1) (k : ℤ) (diskAutomorphismBoundary u a t) ∂μT) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, AddCircle.fourier_neg]
    rw [hconj, hnat k, ite_eq_right hk0, map_zero]

private lemma integral_poissonWeight_mul_continuous_comp
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (f : C(UnitAddCircle, ℂ)) :
    ∫ t : UnitAddCircle, poissonWeight a t • f (diskAutomorphismBoundary u a t) ∂μT =
      ∫ t : UnitAddCircle, f t ∂μT := by
  have hint_L (g : C(UnitAddCircle, ℂ)) :
      Integrable (fun t : UnitAddCircle ↦
        poissonWeight a t • g (diskAutomorphismBoundary u a t)) μT :=
    ((continuous_poissonWeight a).smul
      (g.continuous.comp (continuous_diskAutomorphismBoundary u a))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_R (g : C(UnitAddCircle, ℂ)) : Integrable (g : UnitAddCircle → ℂ) μT :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L₁ : C(UnitAddCircle, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ ∫ t : UnitAddCircle,
        poissonWeight a t • g (diskAutomorphismBoundary u a t) ∂μT
      map_add' := fun g₁ g₂ ↦ by
        simp only [add_apply, smul_add]
        exact integral_add (hint_L g₁) (hint_L g₂)
      map_smul' := fun c g ↦ by
        simp only [smul_apply, smul_eq_mul, Complex.real_smul, RingHom.id_apply]
        have h : (fun t ↦ (poissonWeight a t : ℂ) * (c * g (diskAutomorphismBoundary u a t))) =
            fun t ↦ c * ((poissonWeight a t : ℂ) * g (diskAutomorphismBoundary u a t)) :=
          funext fun _ ↦ by ring
        rw [h, integral_const_mul] }
  let M : ℝ := (1 + ‖a.val‖) / (1 - ‖a.val‖)
  have hM0 : 0 ≤ M := div_nonneg (by positivity) (sub_pos.mpr (mem_ball_zero_iff.mp a.property)).le
  let L₁c : C(UnitAddCircle, ℂ) →L[ℂ] ℂ := L₁.mkContinuous M fun g ↦ by
    change ‖∫ t : UnitAddCircle, poissonWeight a t • g (diskAutomorphismBoundary u a t) ∂μT‖ ≤
      M * ‖g‖
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ t : UnitAddCircle, ‖poissonWeight a t • g (diskAutomorphismBoundary u a t)‖ ∂μT
        ≤ ∫ _ : UnitAddCircle, M * ‖g‖ ∂μT := by
          refine integral_mono (hint_L g).norm (integrable_const _) fun t ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (poissonWeight_nonneg a t)]
          exact mul_le_mul (poissonWeight_le a t) (g.norm_coe_le_norm _) (norm_nonneg _) hM0
      _ = M * ‖g‖ := by simp [μT]
  let L₂ : C(UnitAddCircle, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ ∫ t : UnitAddCircle, g t ∂μT
      map_add' := fun g₁ g₂ ↦ integral_add (hint_R g₁) (hint_R g₂)
      map_smul' := fun c g ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ }
  let L₂c : C(UnitAddCircle, ℂ) →L[ℂ] ℂ := L₂.mkContinuous 1 fun g ↦ by
    rw [one_mul]
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono (hint_R g).norm (integrable_const _) fun t ↦ g.norm_coe_le_norm t).trans_eq
        (by simp [μT])
  have heq : L₁c = L₂c := by
    refine ContinuousLinearMap.ext fun g ↦ ?_
    have hker : Submodule.span ℂ (Set.range (AddCircle.fourier (T := 1))) ≤ (L₁c - L₂c).ker := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      change L₁c (AddCircle.fourier (T := 1) n) - L₂c (AddCircle.fourier (T := 1) n) = 0
      rw [sub_eq_zero]
      exact integral_poissonWeight_mul_fourier_comp u a n
    have htop := Submodule.topologicalClosure_minimal _ hker (L₁c - L₂c).isClosed_ker
    rw [AddCircle.span_fourier_closure_eq_top, top_le_iff] at htop
    have h0 : g ∈ (L₁c - L₂c).ker := htop.symm ▸ Submodule.mem_top
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp h0)
  exact DFunLike.congr_fun heq f

private lemma map_haar_withDensity_poissonWeight_eq
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    (μT.withDensity fun t ↦ ENNReal.ofReal (poissonWeight a t)).map
      (diskAutomorphismBoundary u a) = μT := by
  let w : UnitAddCircle → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (poissonWeight a t)
  have hw_meas : Measurable w :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_poissonWeight a).measurable
  have hwd_fin : IsFiniteMeasure (μT.withDensity w) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hle : ∫⁻ t : UnitAddCircle, w t ∂μT ≤
        ∫⁻ _ : UnitAddCircle, ENNReal.ofReal ((1 + ‖a.val‖) / (1 - ‖a.val‖)) ∂μT :=
      lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (poissonWeight_le a t)
    exact hle.trans_lt (by simp [μT])
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  change ∫ x : UnitAddCircle, f x ∂(μT.withDensity w).map (diskAutomorphismBoundary u a) =
    ∫ x : UnitAddCircle, f x ∂μT
  rw [integral_map (continuous_diskAutomorphismBoundary u a).aemeasurable
      f.continuous.aestronglyMeasurable (f := (f : UnitAddCircle → ℝ)),
    integral_withDensity_eq_integral_toReal_smul (μ := μT) hw_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hre := congrArg Complex.re
    (integral_poissonWeight_mul_continuous_comp u a
      ⟨fun t ↦ (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩)
  change (∫ t : UnitAddCircle, poissonWeight a t • (f (diskAutomorphismBoundary u a t) : ℂ)
        ∂μT).re =
      (∫ t : UnitAddCircle, (f t : ℂ) ∂μT).re at hre
  have hL : (∫ t : UnitAddCircle,
        poissonWeight a t • (f (diskAutomorphismBoundary u a t) : ℂ) ∂μT).re =
      ∫ t : UnitAddCircle, (w t).toReal • f (diskAutomorphismBoundary u a t) ∂μT := by
    have hint_f : Integrable (fun t : UnitAddCircle ↦
        poissonWeight a t • (f (diskAutomorphismBoundary u a t) : ℂ)) μT :=
      Continuous.integrable_of_hasCompactSupport
        ((continuous_poissonWeight a).smul
          ((Complex.continuous_ofReal.comp f.continuous).comp
            (continuous_diskAutomorphismBoundary u a)))
        (HasCompactSupport.of_compactSpace _)
    have hcomm := Complex.reCLM.integral_comp_comm hint_f
    rw [← Complex.reCLM_apply, ← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, smul_eq_mul, w,
      ENNReal.toReal_ofReal (poissonWeight_nonneg a t)]
  have hR : (∫ t : UnitAddCircle, (f t : ℂ) ∂μT).re = ∫ t : UnitAddCircle, f t ∂μT := by
    have hint_r : Integrable (fun t : UnitAddCircle ↦ (f t : ℂ)) μT :=
      Continuous.integrable_of_hasCompactSupport
        (Complex.continuous_ofReal.comp f.continuous)
        (HasCompactSupport.of_compactSpace _)
    have hcomm := Complex.reCLM.integral_comp_comm hint_r
    rw [← Complex.reCLM_apply, ← hcomm]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp)
  rw [hL, hR] at hre
  exact hre

/-- Pushforward domination of Haar measure by a disc automorphism boundary map. -/
theorem map_haar_diskAutomorphismBoundary_le
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    (AddCircle.haarAddCircle (T := 1)).map (diskAutomorphismBoundary u a) ≤
      ENNReal.ofReal ((1 + ‖a.val‖) / (1 - ‖a.val‖)) • AddCircle.haarAddCircle (T := 1) := by
  let w : UnitAddCircle → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (poissonWeight a t)
  have hwd_eq := map_haar_withDensity_poissonWeight_eq u a
  have hw_ge (t : UnitAddCircle) :
      ENNReal.ofReal ((1 - ‖a.val‖) / (1 + ‖a.val‖)) ≤ w t := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hden_le : ‖1 - starRingEnd ℂ a.val * toC t‖ ≤ 1 + ‖a.val‖ := by
      calc ‖1 - starRingEnd ℂ a.val * toC t‖
          ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ a.val * toC t‖ := norm_sub_le _ _
        _ = 1 + ‖a.val‖ := by rw [norm_one, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
    have hden_pos : 0 < ‖1 - starRingEnd ℂ a.val * toC t‖ :=
      norm_pos_iff.mpr (one_sub_conj_a_mul_ne_zero a (Circle.norm_coe _).le)
    rw [poissonWeight, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hden_pos)]
    calc (1 - ‖a.val‖) * ‖1 - starRingEnd ℂ a.val * toC t‖ ^ 2
        ≤ (1 - ‖a.val‖) * (1 + ‖a.val‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hden_pos.le hden_le 2)
            (sub_pos.mpr (mem_ball_zero_iff.mp a.property)).le
      _ = (1 - ‖a.val‖ ^ 2) * (1 + ‖a.val‖) := by ring
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  have h1 : μT.map (diskAutomorphismBoundary u a) s =
      μT (diskAutomorphismBoundary u a ⁻¹' s) :=
    Measure.map_apply (continuous_diskAutomorphismBoundary u a).measurable hs
  have h2 : μT s = (μT.withDensity w).map (diskAutomorphismBoundary u a) s := by rw [hwd_eq]
  rw [Measure.map_apply (continuous_diskAutomorphismBoundary u a).measurable hs,
    withDensity_apply _ ((continuous_diskAutomorphismBoundary u a).measurable hs)] at h2
  have h3 : ENNReal.ofReal ((1 - ‖a.val‖) / (1 + ‖a.val‖)) *
        μT (diskAutomorphismBoundary u a ⁻¹' s) ≤ μT s := by
    rw [h2]
    calc ENNReal.ofReal ((1 - ‖a.val‖) / (1 + ‖a.val‖)) *
            μT (diskAutomorphismBoundary u a ⁻¹' s)
        = ∫⁻ _ in diskAutomorphismBoundary u a ⁻¹' s,
            ENNReal.ofReal ((1 - ‖a.val‖) / (1 + ‖a.val‖)) ∂μT := by rw [setLIntegral_const]
      _ ≤ ∫⁻ t in diskAutomorphismBoundary u a ⁻¹' s, w t ∂μT :=
            setLIntegral_mono' ((continuous_diskAutomorphismBoundary u a).measurable hs)
              fun t _ ↦ hw_ge t
  have hinv : ENNReal.ofReal ((1 + ‖a.val‖) / (1 - ‖a.val‖)) *
      ENNReal.ofReal ((1 - ‖a.val‖) / (1 + ‖a.val‖)) = 1 := by
    rw [← ENNReal.ofReal_mul (div_nonneg (by positivity)
      (sub_pos.mpr (mem_ball_zero_iff.mp a.property)).le)]
    have hmul : (1 + ‖a.val‖) / (1 - ‖a.val‖) * ((1 - ‖a.val‖) / (1 + ‖a.val‖)) = 1 := by
      field_simp [(sub_pos.mpr (mem_ball_zero_iff.mp a.property)).ne',
        (by positivity : (0 : ℝ) < 1 + ‖a.val‖).ne']
    rw [hmul, ENNReal.ofReal_one]
  rw [h1, smul_apply, smul_eq_mul]
  calc μT (diskAutomorphismBoundary u a ⁻¹' s)
      = ENNReal.ofReal ((1 + ‖a.val‖) / (1 - ‖a.val‖)) *
          (ENNReal.ofReal ((1 - ‖a.val‖) / (1 + ‖a.val‖)) *
            μT (diskAutomorphismBoundary u a ⁻¹' s)) := by
          rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal ((1 + ‖a.val‖) / (1 - ‖a.val‖)) * μT s :=
          mul_le_mul_right h3 _

/-- Pushforward domination of Haar measure by the inverse disc automorphism boundary map. -/
theorem map_haar_diskAutomorphismBoundaryInv_le
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    (AddCircle.haarAddCircle (T := 1)).map (diskAutomorphismBoundaryInv u a) ≤
      ENNReal.ofReal ((1 + ‖a.val‖) / (1 - ‖a.val‖)) • AddCircle.haarAddCircle (T := 1) := by
  let u' : Circle := u⁻¹
  let a' : Metric.ball (0 : ℂ) 1 := ⟨(u : ℂ) * a.val, by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_ball_zero_iff.mp a.property⟩
  have hfn : diskAutomorphismBoundaryInv u a = diskAutomorphismBoundary u' a' := by
    funext t
    apply homeoCircle.injective; apply Circle.ext
    rw [homeoCircle_apply, homeoCircle_apply]
    change (AddCircle.toCircle (diskAutomorphismBoundaryInv u a t) : ℂ) =
      (AddCircle.toCircle (diskAutomorphismBoundary u' a' t) : ℂ)
    rw [toCircle_diskAutomorphismBoundaryInv, toCircle_diskAutomorphismBoundary,
      diskAutomorphismInv_def, diskAutomorphism_def]
    have hu : (u' : ℂ) = starRingEnd ℂ (u : ℂ) := by
      dsimp only [u']; rw [Circle.coe_inv_eq_conj]
    have ha' : a'.val = (u : ℂ) * a.val := rfl
    have hu1 : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by
      rw [Complex.conj_mul', Circle.norm_coe]; norm_num
    rw [hu, ha', map_mul]
    calc (a.val - starRingEnd ℂ (u : ℂ) * toC t) /
            (1 - starRingEnd ℂ a.val * (starRingEnd ℂ (u : ℂ) * toC t))
        = (starRingEnd ℂ (u : ℂ) * ((u : ℂ) * a.val - toC t)) /
            (1 - starRingEnd ℂ (u : ℂ) * starRingEnd ℂ a.val * toC t) := by
            congr 1
            · linear_combination -a.val * hu1
            · ring
      _ = starRingEnd ℂ (u : ℂ) * (((u : ℂ) * a.val - toC t) /
            (1 - starRingEnd ℂ (u : ℂ) * starRingEnd ℂ a.val * toC t)) := by ring
  have hnorm : ‖a'.val‖ = ‖a.val‖ := by
    change ‖(u : ℂ) * a.val‖ = ‖a.val‖
    rw [norm_mul, Circle.norm_coe, one_mul]
  rw [hfn, ← hnorm]
  exact map_haar_diskAutomorphismBoundary_le u' a'

/-- Boundary pullback $f \mapsto f \circ \tilde{\psi}_{u, a}$ as an isometric linear equivalence
on $L^\infty(\mathbb{T})$. -/
def compDiskAutomorphismLinf (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) ≃ₗᵢ[ℂ]
      Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  let e : LinfT ≃L[ℂ] LinfT :=
    Lp.compEquivOfMapLeSmul ℂ
      (continuous_diskAutomorphismBoundary u a).aemeasurable ENNReal.ofReal_ne_top
      (map_haar_diskAutomorphismBoundary_le u a)
      (continuous_diskAutomorphismBoundaryInv u a).aemeasurable ENNReal.ofReal_ne_top
      (map_haar_diskAutomorphismBoundaryInv_le u a)
      (leftInverse_diskAutomorphismBoundary u a)
      (rightInverse_diskAutomorphismBoundary u a)
  { toLinearEquiv := e.toLinearEquiv
    norm_map' := fun f ↦ by
      have hle₁ : ‖e f‖ ≤ ‖f‖ := by
        rw [show e f = Lp.compOfMapLeSmul ℂ
            (continuous_diskAutomorphismBoundary u a).aemeasurable ENNReal.ofReal_ne_top
            (map_haar_diskAutomorphismBoundary_le u a) f from
          Lp.compEquivOfMapLeSmul_apply _ _ _ _ _ _ _ _ f]
        have h := Lp.norm_compOfMapLeSmul_le (𝕜 := ℂ)
          (continuous_diskAutomorphismBoundary u a).aemeasurable ENNReal.ofReal_ne_top
          (map_haar_diskAutomorphismBoundary_le u a) f
        simpa using h
      have hle₂ : ‖f‖ ≤ ‖e f‖ := by
        have h := Lp.norm_compOfMapLeSmul_le (𝕜 := ℂ)
          (continuous_diskAutomorphismBoundaryInv u a).aemeasurable ENNReal.ofReal_ne_top
          (map_haar_diskAutomorphismBoundaryInv_le u a) (e f)
        have hsymm : Lp.compOfMapLeSmul ℂ
            (continuous_diskAutomorphismBoundaryInv u a).aemeasurable ENNReal.ofReal_ne_top
            (map_haar_diskAutomorphismBoundaryInv_le u a) (e f) = e.symm (e f) :=
          (Lp.compEquivOfMapLeSmul_symm_apply _ _ _ _ _ _ _ _ (e f)).symm
        rw [hsymm, e.symm_apply_apply] at h
        simpa using h
      exact le_antisymm hle₁ hle₂ }

/-- Almost-everywhere boundary formula for `Hardy.compDiskAutomorphismLinf`. -/
theorem coeFn_compDiskAutomorphismLinf_ae (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    (f : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (compDiskAutomorphismLinf u a f : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t ↦ f (diskAutomorphismBoundary u a t) := by
  have heq : compDiskAutomorphismLinf u a f =
      Lp.compOfMapLeSmul ℂ
        (continuous_diskAutomorphismBoundary u a).aemeasurable ENNReal.ofReal_ne_top
        (map_haar_diskAutomorphismBoundary_le u a) f :=
    Lp.compEquivOfMapLeSmul_apply _ _ _ _ _ _ _ _ f
  rw [heq]
  exact Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
    (continuous_diskAutomorphismBoundary u a).aemeasurable ENNReal.ofReal_ne_top
    (map_haar_diskAutomorphismBoundary_le u a) f

private lemma qmp_diskAutomorphismBoundary (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    QuasiMeasurePreserving (diskAutomorphismBoundary u a) μT μT :=
  QuasiMeasurePreserving.of_map_le_smul
    (continuous_diskAutomorphismBoundary u a).aemeasurable
    (map_haar_diskAutomorphismBoundary_le u a)

/-- `Hardy.compDiskAutomorphismLinf u a` preserves multiplication in $L^\infty(\mathbb{T})$. -/
@[simp]
theorem compDiskAutomorphismLinf_mul (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    (f g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    compDiskAutomorphismLinf u a (f * g) =
      compDiskAutomorphismLinf u a f * compDiskAutomorphismLinf u a g := by
  apply Lp.ext
  filter_upwards [coeFn_compDiskAutomorphismLinf_ae u a (f * g),
    Lp.coeFn_mul (compDiskAutomorphismLinf u a f) (compDiskAutomorphismLinf u a g),
    coeFn_compDiskAutomorphismLinf_ae u a f, coeFn_compDiskAutomorphismLinf_ae u a g,
    (qmp_diskAutomorphismBoundary u a).ae_eq_comp
      (Lp.coeFn_mul f g)] with t h1 h2 h3 h4 h5
  rw [h1, h2, Pi.mul_apply, h3, h4]
  exact h5

/-- `Hardy.compDiskAutomorphismLinf u a` preserves pointwise conjugation in
$L^\infty(\mathbb{T})$. -/
@[simp]
theorem compDiskAutomorphismLinf_star (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    (f : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    compDiskAutomorphismLinf u a (star f) = star (compDiskAutomorphismLinf u a f) := by
  apply Lp.ext
  filter_upwards [coeFn_compDiskAutomorphismLinf_ae u a (star f),
    Lp.coeFn_star (compDiskAutomorphismLinf u a f), coeFn_compDiskAutomorphismLinf_ae u a f,
    (qmp_diskAutomorphismBoundary u a).ae_eq_comp
      (Lp.coeFn_star f)] with t h1 h2 h3 h4
  rw [h1, h2, Pi.star_apply, h3]
  exact h4

/-- `Hardy.compDiskAutomorphismLinf u a` fixes `1`. -/
@[simp]
theorem compDiskAutomorphismLinf_one (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    compDiskAutomorphismLinf u a 1 = 1 := by
  apply Lp.ext
  filter_upwards [coeFn_compDiskAutomorphismLinf_ae u a 1, Lp.coeFn_one (E := ℂ) (μ := μT),
    (qmp_diskAutomorphismBoundary u a).ae_eq_comp
      (Lp.coeFn_one (E := ℂ) (μ := μT))] with t h1 h2 h3
  rw [h1, h2]
  exact h3

/-- The boundary Szegő weight function $t \mapsto \sqrt{1 - |a|^2}/(1 - \bar{a} e^{2\pi i t})$
on $\mathbb{T}$. -/
def weightMultiplierFn (a : Metric.ball (0 : ℂ) 1) (t : UnitAddCircle) : ℂ :=
  (Real.sqrt (1 - ‖a.val‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ a.val * toC t)

/-- Essential boundedness of `Hardy.weightMultiplierFn`. -/
theorem memLp_weightMultiplierFn (a : Metric.ball (0 : ℂ) 1) :
    MemLp (weightMultiplierFn a) ∞ (AddCircle.haarAddCircle (T := 1)) := by
  have hcont : Continuous (weightMultiplierFn a) :=
    continuous_const.div (continuous_const.sub (continuous_const.mul cont_toC))
      fun t ↦ one_sub_conj_a_mul_ne_zero a (Circle.norm_coe _).le
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact memLp_top_of_bound hcont.aestronglyMeasurable M
    (Eventually.of_forall fun t ↦ hM t (mem_univ t))

/-- The $L^\infty(\mathbb{T})$ multiplier class of `Hardy.weightMultiplierFn`. -/
def weightMultiplier (a : Metric.ball (0 : ℂ) 1) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  (memLp_weightMultiplierFn a).toLp (weightMultiplierFn a)

private lemma weightMultiplier_spec (a : Metric.ball (0 : ℂ) 1) :
    weightMultiplier a ∈ hardyMultiplierAlgebra ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz (weightMultiplier a) (hardyBasis 0)).diskFunction w =
          (Real.sqrt (1 - ‖a.val‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ a.val * w) := by
  obtain ⟨r, hr0, hr1, hr_lim⟩ := radialSeq_spec
  let F : ℂ → ℂ := fun w ↦ (Real.sqrt (1 - ‖a.val‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ a.val * w)
  have h1a : 0 < 1 - ‖a.val‖ := sub_pos.mpr (mem_ball_zero_iff.mp a.property)
  refine mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (M := Real.sqrt (1 - ‖a.val‖ ^ 2) / (1 - ‖a.val‖)) ?_ ?_ hr0 hr1 hr_lim ?_
  · exact (differentiableOn_const _).div
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
      fun w hw ↦ one_sub_conj_a_mul_ne_zero a (mem_ball_zero_iff.mp hw).le
  · intro w hw
    have hden_ge : 1 - ‖a.val‖ ≤ ‖1 - starRingEnd ℂ a.val * w‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a.val * w)
      rw [norm_one, norm_mul, Complex.norm_conj] at htri
      have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
      nlinarith [norm_nonneg a.val, norm_nonneg w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) h1a hden_ge
  · filter_upwards [(memLp_weightMultiplierFn a).coeFn_toLp] with t ht
    change Tendsto (fun n ↦ F ((r n : ℂ) * toC t)) atTop (𝓝 ((weightMultiplier a) t))
    rw [weightMultiplier, ht]
    have hcont : ContinuousAt F (toC t) :=
      continuousAt_const.div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (one_sub_conj_a_mul_ne_zero a (Circle.norm_coe _).le)
    exact hcont.tendsto.comp (by
      simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hr_lim).mul_const (toC t))

/-- Explicit formula for `Hardy.poissonWeight`. -/
theorem poissonWeight_def (a : Metric.ball (0 : ℂ) 1) (t : UnitAddCircle) :
    poissonWeight a t =
      (1 - ‖a.val‖ ^ 2) / ‖1 - starRingEnd ℂ a.val * (AddCircle.toCircle t : ℂ)‖ ^ 2 :=
  (rfl)

/-- Explicit formula for `Hardy.weightMultiplierFn`. -/
theorem weightMultiplierFn_def (a : Metric.ball (0 : ℂ) 1) (t : UnitAddCircle) :
    weightMultiplierFn a t =
      (Real.sqrt (1 - ‖a.val‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ a.val * (AddCircle.toCircle t : ℂ)) :=
  (rfl)

/-- Almost-everywhere boundary formula for `Hardy.weightMultiplier`. -/
theorem coeFn_weightMultiplier_ae (a : Metric.ball (0 : ℂ) 1) :
    (weightMultiplier a : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      weightMultiplierFn a :=
  (memLp_weightMultiplierFn a).coeFn_toLp

/-- The Szegő weight multiplier belongs to $H^\infty(\mathbb{T})$. -/
theorem weightMultiplier_mem_hardyMultiplierAlgebra (a : Metric.ball (0 : ℂ) 1) :
    weightMultiplier a ∈ hardyMultiplierAlgebra :=
  (weightMultiplier_spec a).1

/-- Disk function of `Hardy.weightMultiplier a`. -/
theorem diskFunction_toeplitz_weightMultiplier (a : Metric.ball (0 : ℂ) 1)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (toeplitz (weightMultiplier a) (hardyBasis 0)).diskFunction w =
      (Real.sqrt (1 - ‖a.val‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ a.val * w) :=
  (weightMultiplier_spec a).2 w hw

end DiskAutomorphism

end Hardy
