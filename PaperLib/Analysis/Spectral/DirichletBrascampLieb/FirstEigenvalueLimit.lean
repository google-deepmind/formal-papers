/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletBrascampLieb.TrotterProduct
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Eigenbasis
public import PaperLib.Geometry.Convex.DifferenceBody

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Truncation

/-!
# Spectral Rate of the Killed Heat Form and Brascamp--Lieb Minkowski Concavity

Identifies the exponential decay rate `-T⁻¹ log ⟪1_Ω, ψ_T(R₀) 1_Ω⟫ → λ_1(Ω)` as `T → ∞` via
eigenbasis spectral upper bounds and absolute-value ground-state lower bounds, combines this rate
with the Trotter product formula and Prékopa--Leindler log-concavity to obtain domain convexity
`λ_1(t Ω₀ + (1 - t) Ω₁) ≤ t λ_1(Ω₀) + (1 - t) λ_1(Ω₁)` on bounded convex nonempty open sets, and
deduces the Brascamp--Lieb Minkowski concavity theorem
`Spectral.brascampLieb_firstDirichletEigenvalue` for `λ_1(K)^(-1/2)` under standard Lean axioms.

## Main declarations

* `Spectral.trotter_form_le_norm_sq_mul_exp`: spectral upper bound
  `⟪1_Ω, ψ_T(R₀) 1_Ω⟫ ≤ ‖1_Ω‖² exp(-T λ_1(Ω))` for `T > 0`.
* `Spectral.exists_pos_mul_exp_le_trotter_form`: ground-state lower bound
  `C exp(-T λ_1(Ω)) ≤ ⟪1_Ω, ψ_T(R₀) 1_Ω⟫` (`C > 0`) obtained by taking the absolute value of a
  first Dirichlet eigenfunction in `W^{1,2}_0(Ω)`.
* `Spectral.tendsto_neg_inv_mul_log_trotter_form`: exponential decay limit
  `-T⁻¹ log ⟪1_Ω, ψ_T(R₀) 1_Ω⟫ → λ_1(Ω)` as `T → ∞`.
* `Spectral.firstDirichletEigenvalue_convexCombination_open_le`: domain convexity inequality
  `λ_1(Ω_t) ≤ t λ_1(Ω₀) + (1 - t) λ_1(Ω₁)` whenever `t Ω₀ + (1 - t) Ω₁ ⊆ Ω_t`.
* `Spectral.brascampLieb_firstDirichletEigenvalue`: Brascamp--Lieb Minkowski concavity
  `λ_1(t K + (1 - t) L)^(-1/2) ≥ t λ_1(K)^(-1/2) + (1 - t) λ_1(L)^(-1/2)` on convex bodies in
  `ℝ^N` (`N ≥ 1`).

## References

* Trí Minh Lê, Khai-Hoan Nguyen-Dang, *Impossibility of a nontrivial Brunn--Minkowski inequality
  for higher Dirichlet eigenvalue*, arXiv:2607.04418 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Spectral

open Filter _root_.MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Pointwise Real

/-! ### Spectral Action, Ground-State Lower Bound, and Exponential Rate -/

section SpectralDecayRate

private lemma laplacian_symm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ∀ u v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 u.val v.val =
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 v.val u.val := by
  intro u v
  rw [energyFormH1_one_zero_zero_eq_inner, energyFormH1_one_zero_zero_eq_inner, real_inner_comm]

private lemma cfc_trotterWeight_shiftedDirichletResolvent_eigen
    {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {u : W1p0 volume Ω 2}
    (heq : ∀ v : W1p0 volume Ω 2,
      ⟪W1p.gradient u.val, W1p.gradient v.val⟫_ℝ = κ * ⟪W1p.value u.val, W1p.value v.val⟫_ℝ) :
    cfc (trotterWeight T) (shiftedDirichletResolvent Ω) (W1p.value u.val) =
      Real.exp (-T * κ) • W1p.value u.val := by
  let f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (κ + 1) • W1p.value u.val
  have hu_weak : IsWeakSolutionDirichlet
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 (fun _ ↦ (1 : ℝ)) f u := by
    rw [isWeakSolutionDirichlet_iff]
    intro v
    refine (energyFormH1_id_zero_one_eq u.val v.val).trans ?_
    have h1 : ⟪W1p.gradient u.val, W1p.gradient v.val⟫_ℝ + ⟪W1p.value u.val, W1p.value v.val⟫_ℝ =
        (κ + 1) * ⟪W1p.value u.val, W1p.value v.val⟫_ℝ := by
      rw [heq v]
      ring
    refine h1.trans ?_
    refine (congrArg ((κ + 1) * ·) (W1p.inner_value_eq_setIntegral u.val v.val)).trans ?_
    refine (MeasureTheory.integral_const_mul _ _).symm.trans (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_smul (κ + 1) (W1p.value u.val)] with x hx
    have hfx : f x = (κ + 1) * W1p.value u.val x := by
      simpa [f, smul_eq_mul] using hx
    rw [hfx, mul_assoc]
  have hu_eq : u = weakSolutionDirichlet (memLp_energyIntegrand_id_zero_one Ω)
      (isCoercive_energyFormH1L0_id_zero_one Ω) f := by
    refine eq_weakSolutionDirichlet (memLp_energyIntegrand_id_zero_one Ω)
      (isCoercive_energyFormH1L0_id_zero_one Ω) ?_
    convert hu_weak using 1
    funext _
    exact Matrix.ext fun i j ↦ by simp [Matrix.one_apply]
  have hres_smul : shiftedDirichletResolvent Ω ((κ + 1) • W1p.value u.val) = W1p.value u.val := by
    change shiftedDirichletResolvent Ω f = W1p.value u.val
    rw [shiftedDirichletResolvent_apply, hu_eq]
  have hκ1 : κ + 1 ≠ 0 := by linarith
  have hres : shiftedDirichletResolvent Ω (W1p.value u.val) = (κ + 1)⁻¹ • W1p.value u.val := by
    have h1 := congrArg (fun z ↦ (κ + 1)⁻¹ • z) hres_smul
    rw [map_smul, smul_smul, inv_mul_cancel₀ hκ1, one_smul] at h1
    exact h1
  have hrpos : 0 < (κ + 1)⁻¹ := inv_pos.2 (by linarith)
  have hIcc : (κ + 1)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨hrpos.le, inv_le_one_of_one_le₀ (by linarith)⟩
  rw [cfc_apply_eq_smul_of_apply_eq_smul (shiftedDirichletResolvent_nonneg Ω)
    (shiftedDirichletResolvent_le_one Ω) (continuous_trotterWeight hT).continuousOn hIcc hres,
    trotterWeight_of_pos T hrpos, inv_inv, add_sub_cancel_right]

private lemma inner_op_le_norm_sq_mul_of_hilbertBasis
    {s H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis s ℝ H) (A : H →L[ℝ] H) (mu : s → ℝ) (lam : ℝ)
    (hA : ∀ g, A (basis g) = mu g • basis g) (hle : ∀ g, mu g ≤ lam) (one : H) :
    ⟪one, A one⟫_ℝ ≤ ‖one‖ ^ 2 * lam := by
  have hrepr : HasSum (fun g : s ↦ basis.repr one g • basis g) one := basis.hasSum_repr one
  have hA_sum : HasSum (fun g : s ↦ (basis.repr one g * mu g) • basis g) (A one) := by
    have h1 := A.hasSum hrepr
    refine h1.congr_fun fun g ↦ ?_
    rw [map_smul, hA g]
    exact (smul_smul _ _ _).symm
  have hcoeff (g : s) : ⟪one, basis g⟫_ℝ = basis.repr one g :=
    (real_inner_comm (basis g) one).trans (basis.repr_apply_apply one g).symm
  have hinner_lhs : HasSum (fun g : s ↦ (basis.repr one g) ^ 2 * mu g) ⟪one, A one⟫_ℝ := by
    have h1 := (innerSL ℝ one).hasSum hA_sum
    refine h1.congr_fun fun g ↦ ?_
    rw [innerSL_apply_apply, real_inner_smul_right, hcoeff g]
    ring
  have hinner_norm : HasSum (fun g : s ↦ (basis.repr one g) ^ 2) (‖one‖ ^ 2) := by
    have h1 := (innerSL ℝ one).hasSum hrepr
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h1
    refine h1.congr_fun fun g ↦ ?_
    rw [innerSL_apply_apply, real_inner_smul_right, hcoeff g, sq]
  exact hasSum_le (fun g ↦ mul_le_mul_of_nonneg_left (hle g) (sq_nonneg _))
    hinner_lhs (hinner_norm.mul_right lam)

/-- **Spectral upper bound**: for any bounded nonempty open set `Ω ⊆ ℝ^{n+1}` and `T > 0`,
`⟪1_Ω, ψ_T(R₀) 1_Ω⟫ ≤ ‖1_Ω‖² * exp(-T λ_1(Ω))`. -/
theorem trotter_form_le_norm_sq_mul_exp
    {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hNe : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hBdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {T : ℝ} (hT : 0 < T) :
    ⟪oneLp hBdd.measure_lt_top,
        cfc (trotterWeight T) (shiftedDirichletResolvent Ω)
          (oneLp hBdd.measure_lt_top)⟫_ℝ ≤
      ‖oneLp hBdd.measure_lt_top‖ ^ 2 *
        Real.exp (-T * dirichletVariationalEigenvalue Ω 1) := by
  refine Exists.elim (exists_isCoercive_laplacian_of_isBounded hBdd) fun hcoeff0 hcoercive0 ↦ ?_
  obtain ⟨s, basis, kappa, u, hbasis, hpos, hEig, hval, heq, -⟩ :=
    exists_hilbertBasis_forall_isDirichletEigenvalue hcoeff0 hcoercive0 hBdd (laplacian_symm Ω)
  have hlam : firstDirichletEigenvalue hcoeff0 hcoercive0 = dirichletVariationalEigenvalue Ω 1 :=
    (dirichletVariationalEigenvalue_one_eq_firstDirichletEigenvalue hcoeff0 hcoercive0 hNe).symm
  refine inner_op_le_norm_sq_mul_of_hilbertBasis basis
    (cfc (trotterWeight T) (shiftedDirichletResolvent Ω))
    (fun g ↦ Real.exp (-T * kappa g))
    (Real.exp (-T * dirichletVariationalEigenvalue Ω 1)) (fun g ↦ ?_) (fun g ↦ ?_)
    (oneLp hBdd.measure_lt_top)
  · have hbg : basis g = W1p.value (u g).val := by
      rw [hval g]
      exact congrFun hbasis g
    rw [hbg]
    refine cfc_trotterWeight_shiftedDirichletResolvent_eigen Ω hT (hpos g) fun v ↦ ?_
    simpa only [energyFormH1_one_zero_zero_eq_inner] using heq g v
  · have hle_lam : dirichletVariationalEigenvalue Ω 1 ≤ kappa g := by
      rw [← hlam]
      exact firstDirichletEigenvalue_le hcoeff0 hcoercive0 (hEig g)
    exact Real.exp_le_exp.2 (by nlinarith)

private lemma inner_oneLp_pos_of_ae_nonneg_of_ne_zero
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ∞)
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hw_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] w)
    (hw_ne : w ≠ 0) :
    0 < ⟪oneLp hΩ_fin, w⟫_ℝ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hΩ_fin.ne
  have hint : Integrable (w : EuclideanSpace ℝ (Fin d) → ℝ)
      (volume.restrict (Ω : Set _)) :=
    (Lp.memLp w).integrable one_le_two
  rw [inner_oneLp_eq_integral]
  have hge0 : 0 ≤ ∫ x in (Ω : Set _), w x := integral_nonneg_of_ae hw_nn
  refine lt_of_le_of_ne hge0 fun hzero ↦ ?_
  have hae0 : (w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hw_nn hint).1 hzero.symm
  have hz0 : ((0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 :=
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  exact hw_ne (Lp.ext (hae0.trans hz0.symm))

private lemma value_posPart_add_neg_ae
    {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u₁ : W1p volume Ω 2) :
    let hp2 : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    (W1p.value (W1p.posPart hp2 u₁ + W1p.posPart hp2 (-u₁)) : _ → ℝ) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ |W1p.value u₁ x| := by
  intro hp2
  have hval_pos : (W1p.value (W1p.posPart hp2 u₁) : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ max (W1p.value u₁ x) 0 := by
    rw [W1p.value_posPart]
    exact Lp.coeFn_posPart (W1p.value u₁)
  have hval_neg_p : (W1p.value (W1p.posPart hp2 (-u₁)) : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ max (-(W1p.value u₁ x)) 0 := by
    rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value (-u₁)), W1p.value_neg_ae u₁] with x hx1 hx2
    rw [hx1, hx2, Pi.neg_apply]
  filter_upwards [W1p.value_add_ae (W1p.posPart hp2 u₁) (W1p.posPart hp2 (-u₁)),
    hval_pos, hval_neg_p] with x hxadd hx1 hx2
  rw [hxadd, Pi.add_apply, hx1, hx2]
  rcases le_total 0 (W1p.value u₁ x) with h0 | h0
  · simp [abs_of_nonneg h0, max_eq_left h0, max_eq_right (neg_nonpos.2 h0)]
  · simp [abs_of_nonpos h0, max_eq_right h0, max_eq_left (neg_nonneg.2 h0)]

private lemma norm_sq_gradient_posPart_add_neg_ae
    {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u₁ : W1p volume Ω 2) :
    let hp2 : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    (fun x ↦ ‖W1p.gradient (W1p.posPart hp2 u₁ + W1p.posPart hp2 (-u₁)) x‖ ^ 2) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ‖W1p.gradient u₁ x‖ ^ 2 := by
  intro hp2
  rw [map_add W1p.gradient (W1p.posPart hp2 u₁) (W1p.posPart hp2 (-u₁))]
  have hgrad_neg : (W1p.gradient (-u₁) : _ → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ω : Set _)] fun x ↦ -(W1p.gradient u₁ x) := by
    rw [map_neg W1p.gradient u₁]
    exact Lp.coeFn_neg (W1p.gradient u₁)
  filter_upwards [Lp.coeFn_add (W1p.gradient (W1p.posPart hp2 u₁))
      (W1p.gradient (W1p.posPart hp2 (-u₁))),
    W1p.gradient_posPart_ae hp2 u₁, W1p.gradient_posPart_ae hp2 (-u₁),
    W1p.value_neg_ae u₁, hgrad_neg, W1p.gradient_ae_eq_zero_on_level_set hp2 u₁ 0] with
    x hxadd hgp hgn hvn hgn_val hzero
  rw [hxadd, Pi.add_apply]
  have hgp' : W1p.gradient (W1p.posPart hp2 u₁) x =
      {y | 0 < W1p.value u₁ y}.indicator (⇑(W1p.gradient u₁)) x := hgp
  have hgn' : W1p.gradient (W1p.posPart hp2 (-u₁)) x =
      {y | 0 < W1p.value (-u₁) y}.indicator (⇑(W1p.gradient (-u₁))) x := hgn
  rw [hgp', hgn']
  rcases lt_trichotomy (W1p.value u₁ x) 0 with hlt | heq | hgt
  · have hnot : ¬ (0 < W1p.value u₁ x) := not_lt_of_gt hlt
    have hpos_neg : 0 < W1p.value (-u₁) x := by
      rw [hvn, Pi.neg_apply]
      exact neg_pos.2 hlt
    rw [Set.indicator_of_notMem hnot, zero_add,
      Set.indicator_of_mem hpos_neg, hgn_val, norm_neg]
  · have hnot1 : ¬ (0 < W1p.value u₁ x) := by simp [heq]
    have hnot2 : ¬ (0 < W1p.value (-u₁) x) := by
      rw [hvn, Pi.neg_apply, heq, neg_zero]
      simp
    rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2,
      add_zero, hzero heq, norm_zero]
  · have hnot2 : ¬ (0 < W1p.value (-u₁) x) := by
      rw [hvn, Pi.neg_apply]
      exact not_lt.2 (neg_nonpos.2 hgt.le)
    rw [Set.indicator_of_mem hgt, Set.indicator_of_notMem hnot2, add_zero]

private lemma abs_mem_w1p0_energy_eq
    {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u₁ : W1p0 volume Ω 2) :
    ∃ uAbs : W1p0 volume Ω 2,
      (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value uAbs.val) ∧
      dirichletL2NormSq uAbs = dirichletL2NormSq u₁ ∧
      dirichletEnergy uAbs = dirichletEnergy u₁ := by
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let uPos : W1p0 volume Ω 2 :=
    ⟨W1p.posPart hp2 u₁.val, W1p.posPart_mem_w1p0Submodule hp2 u₁.property⟩
  let uNeg : W1p0 volume Ω 2 :=
    ⟨W1p.posPart hp2 (-u₁.val), W1p.posPart_mem_w1p0Submodule hp2 (Submodule.neg_mem _ u₁.property)⟩
  let uAbs : W1p0 volume Ω 2 := uPos + uNeg
  have hcoe : uAbs.val = W1p.posPart hp2 u₁.val + W1p.posPart hp2 (-u₁.val) := rfl
  have hval_abs : (W1p.value uAbs.val : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ |W1p.value u₁.val x| := by
    rw [hcoe]
    exact value_posPart_add_neg_ae Ω u₁.val
  have hgrad_abs_sq : (fun x ↦ ‖W1p.gradient uAbs.val x‖ ^ 2) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ‖W1p.gradient u₁.val x‖ ^ 2 := by
    rw [hcoe]
    exact norm_sq_gradient_posPart_add_neg_ae Ω u₁.val
  refine ⟨uAbs, hval_abs.mono fun x hx ↦ hx.symm ▸ abs_nonneg _, ?_, ?_⟩
  · rw [dirichletL2NormSq_eq_setIntegral, dirichletL2NormSq_eq_setIntegral]
    refine integral_congr_ae (hval_abs.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, sq_abs]
  · rw [dirichletEnergy_eq_setIntegral, dirichletEnergy_eq_setIntegral]
    exact integral_congr_ae hgrad_abs_sq

private lemma dirichletEnergy_add_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : W1p0 volume Ω 2) (c : ℝ) :
    dirichletEnergy (u + c • v) =
      dirichletEnergy u + 2 * c * dirichletBilin u v + c ^ 2 * dirichletEnergy v := by
  rw [← dirichletBilin_self (u + c • v), dirichletBilin_add_left, dirichletBilin_add_right,
    dirichletBilin_add_right]
  simp only [dirichletBilin_smul_left, dirichletBilin_smul_right, dirichletBilin_self,
    dirichletEnergy_smul]
  rw [dirichletBilin_comm v u]
  ring

private lemma dirichletL2NormSq_add_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : W1p0 volume Ω 2) (c : ℝ) :
    dirichletL2NormSq (u + c • v) =
      dirichletL2NormSq u + 2 * c * dirichletL2Inner u v + c ^ 2 * dirichletL2NormSq v := by
  rw [← dirichletL2Inner_self (u + c • v), dirichletL2Inner_add_left, dirichletL2Inner_add_right,
    dirichletL2Inner_add_right]
  simp only [dirichletL2Inner_smul_left, dirichletL2Inner_smul_right, dirichletL2Inner_self,
    dirichletL2NormSq_smul]
  rw [dirichletL2Inner_comm v u]
  ring

private lemma firstEigenfunction_of_rayleigh_eq
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u : W1p0 volume Ω 2}
    (hQ0 : dirichletEnergy u - dirichletVariationalEigenvalue Ω 1 * dirichletL2NormSq u = 0) :
    ∀ v : W1p0 volume Ω 2,
      ⟪W1p.gradient u.val, W1p.gradient v.val⟫_ℝ =
        dirichletVariationalEigenvalue Ω 1 * ⟪W1p.value u.val, W1p.value v.val⟫_ℝ := by
  intro v
  let B : ℝ := dirichletBilin u v - dirichletVariationalEigenvalue Ω 1 * dirichletL2Inner u v
  let q : ℝ := dirichletEnergy v - dirichletVariationalEigenvalue Ω 1 * dirichletL2NormSq v
  have hq : 0 ≤ q := sub_nonneg.2 (dirichletVariationalEigenvalue_one_mul_norm_sq_le v)
  let t : ℝ := -B / (q + 1)
  have hmin : 0 ≤ dirichletEnergy (u + t • v) -
      dirichletVariationalEigenvalue Ω 1 * dirichletL2NormSq (u + t • v) :=
    sub_nonneg.2 (dirichletVariationalEigenvalue_one_mul_norm_sq_le (u + t • v))
  have hexp : dirichletEnergy (u + t • v) -
      dirichletVariationalEigenvalue Ω 1 * dirichletL2NormSq (u + t • v) =
      2 * t * B + t ^ 2 * q := by
    rw [dirichletEnergy_add_smul u v t, dirichletL2NormSq_add_smul u v t]
    dsimp only [B, q]
    linarith [hQ0]
  have hquad : 0 ≤ -(B ^ 2 * (q + 2)) / (q + 1) ^ 2 := by
    have h1 := hmin.trans_eq hexp
    have hq1 : q + 1 ≠ 0 := by linarith
    refine h1.trans_eq ?_
    dsimp only [t]
    field_simp [hq1]
    ring
  have hB2 : B ^ 2 * (q + 2) ≤ 0 := by
    have hden : 0 < (q + 1) ^ 2 := sq_pos_of_pos (by linarith)
    linarith [(div_nonneg_iff.1 hquad).resolve_right (fun h ↦ by linarith)]
  have hB0 : B = 0 := by
    nlinarith [sq_nonneg B]
  dsimp only [B] at hB0
  rw [← dirichletBilin_def, ← dirichletL2Inner_def]
  linarith

private lemma exists_nonneg_firstEigenfunction_of_isCoercive
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hNe : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hBdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcoeff0 : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)
      ((0 : EuclideanSpace ℝ (Fin d) → ℝ) x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hcoercive0 : IsCoercive (energyFormH1L0 hcoeff0)) :
    ∃ u : W1p0 volume Ω 2, u ≠ 0 ∧
      (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value u.val) ∧
      ∀ v : W1p0 volume Ω 2,
        ⟪W1p.gradient u.val, W1p.gradient v.val⟫_ℝ =
          dirichletVariationalEigenvalue Ω 1 * ⟪W1p.value u.val, W1p.value v.val⟫_ℝ := by
  refine Exists.elim ((isDirichletEigenvalue_iff _).1
    (isDirichletEigenvalue_first hcoeff0 hcoercive0 hBdd (laplacian_symm Ω) hNe))
    fun u₁ ⟨hu₁_ne, hu₁_eq⟩ ↦ ?_
  have hlam : firstDirichletEigenvalue hcoeff0 hcoercive0 = dirichletVariationalEigenvalue Ω 1 :=
    (dirichletVariationalEigenvalue_one_eq_firstDirichletEigenvalue hcoeff0 hcoercive0 hNe).symm
  refine Exists.elim (abs_mem_w1p0_energy_eq Ω u₁) fun uAbs ⟨hnn, hL2_eq, hEn_eq⟩ ↦ ?_
  have huAbs_ne : uAbs ≠ 0 :=
    dirichletL2NormSq_pos_iff.1 (hL2_eq.symm ▸ dirichletL2NormSq_pos_iff.2 hu₁_ne)
  have hEn₁ : dirichletEnergy u₁ = dirichletVariationalEigenvalue Ω 1 * dirichletL2NormSq u₁ := by
    refine (dirichletEnergy_eq_energyFormH1 u₁).trans ?_
    have h := hu₁_eq u₁
    rw [hlam, real_inner_self_eq_norm_sq, ← dirichletL2NormSq_def u₁] at h
    exact h
  have hQ0 :
      dirichletEnergy uAbs - dirichletVariationalEigenvalue Ω 1 * dirichletL2NormSq uAbs = 0 := by
    rw [hEn_eq, hL2_eq, hEn₁, sub_self]
  exact ⟨uAbs, huAbs_ne, hnn, firstEigenfunction_of_rayleigh_eq hQ0⟩

private lemma exists_nonneg_firstEigenfunction
    {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hNe : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hBdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ u : W1p0 volume Ω 2, u ≠ 0 ∧
      (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))] W1p.value u.val) ∧
      ∀ v : W1p0 volume Ω 2,
        ⟪W1p.gradient u.val, W1p.gradient v.val⟫_ℝ =
          dirichletVariationalEigenvalue Ω 1 * ⟪W1p.value u.val, W1p.value v.val⟫_ℝ :=
  Exists.elim (exists_isCoercive_laplacian_of_isBounded hBdd)
    (exists_nonneg_firstEigenfunction_of_isCoercive hNe hBdd)

private lemma inner_op_ge_of_eigenvector
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (hAnn : 0 ≤ A) (hAsa : IsSelfAdjoint A)
    (one w : H) (hw_pos_sq : 0 < ‖w‖ ^ 2) {mu : ℝ} (hAw_eig : A w = mu • w) :
    (⟪one, w⟫_ℝ ^ 2 / ‖w‖ ^ 2) * mu ≤ ⟪one, A one⟫_ℝ := by
  have hA_symm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hAsa
  let c : ℝ := ⟪one, w⟫_ℝ / ‖w‖ ^ 2
  let r : H := one - c • w
  have hrw : ⟪r, w⟫_ℝ = 0 := by
    dsimp only [r, c]
    rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hw_pos_sq.ne', sub_self]
  have hwr : ⟪w, r⟫_ℝ = 0 := by rw [real_inner_comm, hrw]
  have hA_r_pos : 0 ≤ ⟪r, A r⟫_ℝ := by
    have hpos := ((ContinuousLinearMap.isPositive_iff' _).1
      (ContinuousLinearMap.nonneg_iff_isPositive.1 hAnn)).2 r
    rwa [real_inner_comm] at hpos
  have hsplit : one = c • w + r := by
    dsimp only [r]
    abel
  have hAw : A (c • w) = (c * mu) • w := by
    rw [map_smul, hAw_eig, smul_smul]
  have hcwr : ⟪c • w, A r⟫_ℝ = 0 := by
    rw [← hA_symm, hAw, inner_smul_left, starRingEnd_apply, star_trivial, hwr, mul_zero]
  have hrcw : ⟪r, A (c • w)⟫_ℝ = 0 := by
    rw [hAw, inner_smul_right, hrw, mul_zero]
  have hcww : ⟪c • w, A (c • w)⟫_ℝ = (⟪one, w⟫_ℝ ^ 2 / ‖w‖ ^ 2) * mu := by
    rw [hAw, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq]
    dsimp only [c]
    field_simp [hw_pos_sq.ne']
  have hform : ⟪one, A one⟫_ℝ = (⟪one, w⟫_ℝ ^ 2 / ‖w‖ ^ 2) * mu + ⟪r, A r⟫_ℝ := by
    conv_lhs => rw [hsplit]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hcwr, hrcw, hcww]
    ring
  linarith

/-- **Ground-state lower bound**: for any bounded nonempty open set `Ω ⊆ ℝ^{n+1}`, there exists a
strictly positive constant `C > 0` (independent of `T`) such that
`C * exp(-T λ_1(Ω)) ≤ ⟪1_Ω, ψ_T(R₀) 1_Ω⟫` for all `T > 0`. -/
theorem exists_pos_mul_exp_le_trotter_form
    {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hNe : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hBdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ C > 0, ∀ {T : ℝ}, 0 < T →
      C * Real.exp (-T * dirichletVariationalEigenvalue Ω 1) ≤
        ⟪oneLp hBdd.measure_lt_top,
          cfc (trotterWeight T) (shiftedDirichletResolvent Ω)
            (oneLp hBdd.measure_lt_top)⟫_ℝ := by
  obtain ⟨u, hu_ne, hu_nn, hu_eq⟩ := exists_nonneg_firstEigenfunction hNe hBdd
  let one := oneLp hBdd.measure_lt_top
  let w := W1p.value u.val
  have hw_pos_sq : 0 < ‖w‖ ^ 2 := by
    rw [← dirichletL2NormSq_def]
    exact dirichletL2NormSq_pos_iff.2 hu_ne
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero, sq, mul_zero] at hw_pos_sq
    exact lt_irrefl 0 hw_pos_sq
  have hin_pos : 0 < ⟪one, w⟫_ℝ :=
    inner_oneLp_pos_of_ae_nonneg_of_ne_zero hBdd.measure_lt_top hu_nn hw_ne
  have hlam_pos : 0 < dirichletVariationalEigenvalue Ω 1 := by
    refine Exists.elim (exists_isCoercive_laplacian_of_isBounded hBdd) fun hcoeff0 hcoercive0 ↦ ?_
    rw [dirichletVariationalEigenvalue_one_eq_firstDirichletEigenvalue hcoeff0 hcoercive0 hNe]
    exact firstDirichletEigenvalue_pos hcoeff0 hcoercive0 hBdd (laplacian_symm Ω) hNe
  refine ⟨⟪one, w⟫_ℝ ^ 2 / ‖w‖ ^ 2, div_pos (sq_pos_of_pos hin_pos) hw_pos_sq, fun {T} hT ↦ ?_⟩
  exact inner_op_ge_of_eigenvector (cfc (trotterWeight T) (shiftedDirichletResolvent Ω))
    (cfc_nonneg fun s _ ↦ trotterWeight_nonneg T s) (cfc_predicate _ _) one w hw_pos_sq
    (cfc_trotterWeight_shiftedDirichletResolvent_eigen Ω hT hlam_pos hu_eq)


/-- **Exponential decay limit**: for any bounded nonempty open set `Ω ⊆ ℝ^{n+1}`,
`-T⁻¹ * Real.log ⟪1_Ω, ψ_T(R₀) 1_Ω⟫ → λ_1(Ω)` as `T → ∞`. -/
theorem tendsto_neg_inv_mul_log_trotter_form
    {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hNe : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hBdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    Tendsto (fun T : ℝ ↦
        -T⁻¹ * Real.log ⟪oneLp hBdd.measure_lt_top,
          cfc (trotterWeight T) (shiftedDirichletResolvent Ω)
            (oneLp hBdd.measure_lt_top)⟫_ℝ)
      atTop (𝓝 (dirichletVariationalEigenvalue Ω 1)) := by
  obtain ⟨C, hC_pos, hC_le⟩ := exists_pos_mul_exp_le_trotter_form hNe hBdd
  let one := oneLp hBdd.measure_lt_top
  have hΩ_pos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Ω.isOpen.measure_pos volume hNe
  have hone_ne : one ≠ 0 := by
    intro h0
    have hzero : ⟪one, one⟫_ℝ = 0 := by rw [h0, inner_zero_left]
    rw [inner_oneLp_eq_integral] at hzero
    have heq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), one x =
        (volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal := by
      have hconst : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), (1 : ℝ) =
          (volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal := by
        simp [Measure.real]
      rw [← hconst]
      refine integral_congr_ae ((coeFn_oneLp hBdd.measure_lt_top).mono fun x hx ↦ ?_)
      dsimp only [one]
      exact hx
    rw [heq] at hzero
    have hmeas_pos : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal :=
      ENNReal.toReal_pos hΩ_pos.ne' hBdd.measure_lt_top.ne
    linarith
  have hD_pos : 0 < ‖one‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hone_ne)
  let D : ℝ := ‖one‖ ^ 2
  let lam := dirichletVariationalEigenvalue Ω 1
  have hlower : Tendsto (fun T : ℝ ↦ lam - Real.log D / T) atTop (𝓝 lam) := by
    have h := (tendsto_const_nhds (x := lam)).sub
      ((tendsto_const_nhds (x := Real.log D)).div_atTop
        (tendsto_id : Tendsto (fun T : ℝ ↦ T) atTop atTop))
    rwa [sub_zero] at h
  have hupper : Tendsto (fun T : ℝ ↦ lam - Real.log C / T) atTop (𝓝 lam) := by
    have h := (tendsto_const_nhds (x := lam)).sub
      ((tendsto_const_nhds (x := Real.log C)).div_atTop
        (tendsto_id : Tendsto (fun T : ℝ ↦ T) atTop atTop))
    rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hlow : 0 < C * Real.exp (-T * lam) := mul_pos hC_pos (Real.exp_pos _)
    have hform_pos : 0 < ⟪one, cfc (trotterWeight T) (shiftedDirichletResolvent Ω) one⟫_ℝ :=
      lt_of_lt_of_le hlow (hC_le hT)
    have hup := trotter_form_le_norm_sq_mul_exp hNe hBdd hT
    have hlog := Real.log_le_log hform_pos hup
    rw [Real.log_mul hD_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hdiv := mul_le_mul_of_nonneg_left hlog (inv_pos.2 hT).le
    have hsimp1 : T⁻¹ * (Real.log D + -T * lam) = Real.log D / T - lam := by
      field_simp [hT.ne']
      ring
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hlow : 0 < C * Real.exp (-T * lam) := mul_pos hC_pos (Real.exp_pos _)
    have hlog := Real.log_le_log hlow (hC_le hT)
    rw [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hdiv := mul_le_mul_of_nonneg_left hlog (inv_pos.2 hT).le
    have hsimp1 : T⁻¹ * (Real.log C + -T * lam) = Real.log C / T - lam := by
      field_simp [hT.ne']
      ring
    linarith

end SpectralDecayRate

/-! ### Domain Convexity and Brascamp--Lieb Minkowski Concavity -/

section DomainConvexityAndBrascampLieb

/-- **Domain convexity of `λ_1`**: for bounded convex nonempty open sets `Ω₀, Ω₁, Ω_t ⊆ ℝ^{n+1}`
with `t ∈ (0, 1)` and `t • Ω₀ + (1 - t) • Ω₁ ⊆ Ω_t`,
`λ_1(Ω_t) ≤ t λ_1(Ω₀) + (1 - t) λ_1(Ω₁)`. -/
theorem firstDirichletEigenvalue_convexCombination_open_le
    {n : ℕ} {Ω₀ Ω₁ Ωt : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hConv₀ : Convex ℝ (Ω₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hConv₁ : Convex ℝ (Ω₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hConvt : Convex ℝ (Ωt : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hNe₀ : (Ω₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hNe₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hNet : (Ωt : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hBdd₀ : Bornology.IsBounded (Ω₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hBdd₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hBddt : Bornology.IsBounded (Ωt : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hsub : t • (Ω₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) +
        (1 - t) • (Ω₁ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ωt : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    dirichletVariationalEigenvalue Ωt 1 ≤
      t * dirichletVariationalEigenvalue Ω₀ 1 +
        (1 - t) * dirichletVariationalEigenvalue Ω₁ 1 := by
  let f₀ (T : ℝ) : ℝ := ⟪oneLp hBdd₀.measure_lt_top,
    cfc (trotterWeight T) (shiftedDirichletResolvent Ω₀) (oneLp hBdd₀.measure_lt_top)⟫_ℝ
  let f₁ (T : ℝ) : ℝ := ⟪oneLp hBdd₁.measure_lt_top,
    cfc (trotterWeight T) (shiftedDirichletResolvent Ω₁) (oneLp hBdd₁.measure_lt_top)⟫_ℝ
  let ft (T : ℝ) : ℝ := ⟪oneLp hBddt.measure_lt_top,
    cfc (trotterWeight T) (shiftedDirichletResolvent Ωt) (oneLp hBddt.measure_lt_top)⟫_ℝ
  have hlog_ineq : ∀ᶠ T : ℝ in atTop,
      -T⁻¹ * Real.log (ft T) ≤
        t * (-T⁻¹ * Real.log (f₀ T)) + (1 - t) * (-T⁻¹ * Real.log (f₁ T)) := by
    obtain ⟨C₀, hC₀_pos, hC₀_le⟩ := exists_pos_mul_exp_le_trotter_form hNe₀ hBdd₀
    obtain ⟨C₁, hC₁_pos, hC₁_le⟩ := exists_pos_mul_exp_le_trotter_form hNe₁ hBdd₁
    obtain ⟨Ct, hCt_pos, hCt_le⟩ := exists_pos_mul_exp_le_trotter_form hNet hBddt
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h0_pos : 0 < f₀ T := lt_of_lt_of_le (mul_pos hC₀_pos (Real.exp_pos _)) (hC₀_le hT)
    have h1_pos : 0 < f₁ T := lt_of_lt_of_le (mul_pos hC₁_pos (Real.exp_pos _)) (hC₁_le hT)
    have ht_pos : 0 < ft T := lt_of_lt_of_le (mul_pos hCt_pos (Real.exp_pos _)) (hCt_le hT)
    have hm_ineq : ∀ m : ℕ, 1 ≤ m →
        ⟪oneLp hBdd₀.measure_lt_top,
          (killedHeatOp Ω₀.isOpen.measurableSet (T / (m : ℝ)) ^ m)
            (oneLp hBdd₀.measure_lt_top)⟫_ℝ ^ t *
          ⟪oneLp hBdd₁.measure_lt_top,
            (killedHeatOp Ω₁.isOpen.measurableSet (T / (m : ℝ)) ^ m)
              (oneLp hBdd₁.measure_lt_top)⟫_ℝ ^ (1 - t) ≤
        ⟪oneLp hBddt.measure_lt_top,
          (killedHeatOp Ωt.isOpen.measurableSet (T / (m : ℝ)) ^ m)
            (oneLp hBddt.measure_lt_top)⟫_ℝ := fun m hm ↦
      inner_oneLp_killedHeatOp_pow_oneLp_prekopaLeindler_smul_add
        (div_pos hT (Nat.cast_pos.2 hm)) ht
        Ω₀.isOpen.measurableSet Ω₁.isOpen.measurableSet Ωt.isOpen.measurableSet
        hBdd₀.measure_lt_top hBdd₁.measure_lt_top hBddt.measure_lt_top hsub m
    have hlim₀ : Tendsto (fun m : ℕ ↦
        ⟪oneLp hBdd₀.measure_lt_top,
          (killedHeatOp Ω₀.isOpen.measurableSet (T / (m : ℝ)) ^ m)
            (oneLp hBdd₀.measure_lt_top)⟫_ℝ ^ t)
        atTop (𝓝 (f₀ T ^ t)) :=
      ((tendsto_inner_killedHeatOp_pow_div hConv₀ hNe₀ hBdd₀ hT _).rpow_const (Or.inl h0_pos.ne'))
    have hlim₁ : Tendsto (fun m : ℕ ↦
        ⟪oneLp hBdd₁.measure_lt_top,
          (killedHeatOp Ω₁.isOpen.measurableSet (T / (m : ℝ)) ^ m)
            (oneLp hBdd₁.measure_lt_top)⟫_ℝ ^ (1 - t))
        atTop (𝓝 (f₁ T ^ (1 - t))) :=
      ((tendsto_inner_killedHeatOp_pow_div hConv₁ hNe₁ hBdd₁ hT _).rpow_const (Or.inl h1_pos.ne'))
    have hlimt : Tendsto (fun m : ℕ ↦
        ⟪oneLp hBddt.measure_lt_top,
          (killedHeatOp Ωt.isOpen.measurableSet (T / (m : ℝ)) ^ m)
            (oneLp hBddt.measure_lt_top)⟫_ℝ)
        atTop (𝓝 (ft T)) :=
      tendsto_inner_killedHeatOp_pow_div hConvt hNet hBddt hT _
    have hprod_le : f₀ T ^ t * f₁ T ^ (1 - t) ≤ ft T :=
      le_of_tendsto_of_tendsto (hlim₀.mul hlim₁) hlimt
        ((eventually_ge_atTop 1).mono fun m hm ↦ hm_ineq m hm)
    have hlog := Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos h0_pos t) (Real.rpow_pos_of_pos h1_pos (1 - t))) hprod_le
    rw [Real.log_mul (Real.rpow_pos_of_pos h0_pos t).ne'
        (Real.rpow_pos_of_pos h1_pos (1 - t)).ne',
      Real.log_rpow h0_pos, Real.log_rpow h1_pos] at hlog
    have hneg : -(T⁻¹ * Real.log (ft T)) ≤
        -(T⁻¹ * (t * Real.log (f₀ T) + (1 - t) * Real.log (f₁ T))) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hlog (inv_pos.2 hT).le)
    linarith
  have hlim_lhs := tendsto_neg_inv_mul_log_trotter_form hNet hBddt
  have hlim_rhs :=
    ((tendsto_const_nhds (x := t)).mul (tendsto_neg_inv_mul_log_trotter_form hNe₀ hBdd₀)).add
      ((tendsto_const_nhds (x := 1 - t)).mul (tendsto_neg_inv_mul_log_trotter_form hNe₁ hBdd₁))
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hlog_ineq

private lemma isBounded_interior_of_isConvexBody
    {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} (hK : Convex.IsConvexBody K) :
    Bornology.IsBounded (Opens.interior K : Set (EuclideanSpace ℝ (Fin N))) :=
  hK.isCompact.isBounded.subset interior_subset

private lemma convex_interior_of_isConvexBody
    {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} (hK : Convex.IsConvexBody K) :
    Convex ℝ (Opens.interior K : Set (EuclideanSpace ℝ (Fin N))) :=
  hK.convex.interior

private lemma smul_interior_subset_interior_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} (hr : r ≠ 0) (K : Set E) :
    r • interior K ⊆ interior (r • K) := by
  let h : E ≃ₜ E := Homeomorph.smulOfNeZero r hr
  have himg : r • K = h '' K := Set.image_smul.symm
  rw [himg, ← h.image_interior]
  exact Set.image_smul.le

private lemma rescaled_convexCombination_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : c = t * a + (1 - t) * b) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (K L : Set E) :
    (t * a / c) • (a⁻¹ • K) + (1 - t * a / c) • (b⁻¹ • L) =
      c⁻¹ • (t • K + (1 - t) • L) := by
  have hc_pos : 0 < c := by
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    linarith [mul_pos ht.1 ha, mul_pos h1t hb]
  have h1α : 1 - t * a / c = (1 - t) * b / c := by
    field_simp [hc_pos.ne']
    linarith
  rw [h1α]
  ext z
  simp only [Set.mem_add, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨t • x + (1 - t) • y, ⟨t • x, ⟨x, hx, rfl⟩, (1 - t) • y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, div_eq_mul_inv,
      mul_assoc (t * a) c⁻¹ a⁻¹, mul_comm c⁻¹ a⁻¹, ← mul_assoc (t * a), mul_assoc t a a⁻¹,
      mul_inv_cancel₀ ha.ne', mul_one, mul_comm t c⁻¹, div_eq_mul_inv,
      mul_assoc ((1 - t) * b) c⁻¹ b⁻¹, mul_comm c⁻¹ b⁻¹, ← mul_assoc ((1 - t) * b),
      mul_assoc (1 - t) b b⁻¹, mul_inv_cancel₀ hb.ne', mul_one, mul_comm (1 - t) c⁻¹]
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨((t * a / c) • (a⁻¹ • x)), ⟨a⁻¹ • x, ⟨x, hx, rfl⟩, rfl⟩,
      (((1 - t) * b / c) • (b⁻¹ • y)), ⟨b⁻¹ • y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, div_eq_mul_inv,
      mul_assoc (t * a) c⁻¹ a⁻¹, mul_comm c⁻¹ a⁻¹, ← mul_assoc (t * a), mul_assoc t a a⁻¹,
      mul_inv_cancel₀ ha.ne', mul_one, mul_comm t c⁻¹, div_eq_mul_inv,
      mul_assoc ((1 - t) * b) c⁻¹ b⁻¹, mul_comm c⁻¹ b⁻¹, ← mul_assoc ((1 - t) * b),
      mul_assoc (1 - t) b b⁻¹, mul_inv_cancel₀ hb.ne', mul_one, mul_comm (1 - t) c⁻¹]

/-- **Brascamp--Lieb Minkowski concavity of the first Dirichlet eigenvalue** (Brascamp & Lieb,
*J. Funct. Anal.* **22** (1976), Theorem 6.1): for every dimension `N ≥ 1`, every pair of
convex bodies `K, L ⊆ ℝ^N`, and every `t ∈ [0, 1]`,
`λ_1(t K + (1 - t) L)^(-1/2) ≥ t λ_1(K)^(-1/2) + (1 - t) λ_1(L)^(-1/2)`,
where `λ_1(K) := TauCeti.PDE.dirichletVariationalEigenvalue (Opens.interior K) 1`. -/
theorem brascampLieb_firstDirichletEigenvalue
    {N : ℕ} (hN : 1 ≤ N)
    {K L : Set (EuclideanSpace ℝ (Fin N))}
    (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * (dirichletVariationalEigenvalue (Opens.interior K) 1) ^ (-(1 / 2 : ℝ)) +
      (1 - t) * (dirichletVariationalEigenvalue (Opens.interior L) 1) ^ (-(1 / 2 : ℝ)) ≤
      (dirichletVariationalEigenvalue
        (Opens.interior (t • K + (1 - t) • L)) 1) ^ (-(1 / 2 : ℝ)) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [zero_smul_set hK.nonempty]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp [zero_smul_set hL.nonempty]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have lamPos {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hC : Convex.IsConvexBody C) :
      0 < dirichletVariationalEigenvalue (Opens.interior C) 1 := by
    obtain ⟨hcoeff0, hcoercive0⟩ :=
      exists_isCoercive_laplacian_of_isBounded (isBounded_interior_of_isConvexBody hC)
    rw [dirichletVariationalEigenvalue_one_eq_firstDirichletEigenvalue hcoeff0 hcoercive0
      hC.nonempty_interior]
    exact firstDirichletEigenvalue_pos hcoeff0 hcoercive0 (isBounded_interior_of_isConvexBody hC)
      (laplacian_symm _) hC.nonempty_interior
  have hlamK_pos : 0 < dirichletVariationalEigenvalue (Opens.interior K) 1 := lamPos hK
  have hlamL_pos : 0 < dirichletVariationalEigenvalue (Opens.interior L) 1 := lamPos hL
  let M : Set (EuclideanSpace ℝ (Fin (n + 1))) := t • K + (1 - t) • L
  have hM : Convex.IsConvexBody M := (hK.smul ht0.ne').add (hL.smul (sub_pos.2 ht1).ne')
  have hlamM_pos : 0 < dirichletVariationalEigenvalue (Opens.interior M) 1 := lamPos hM
  let a : ℝ := (dirichletVariationalEigenvalue (Opens.interior K) 1) ^ (-(1 / 2 : ℝ))
  let b : ℝ := (dirichletVariationalEigenvalue (Opens.interior L) 1) ^ (-(1 / 2 : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hlamK_pos _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hlamL_pos _
  let c : ℝ := t * a + (1 - t) * b
  have hc_pos : 0 < c := by positivity
  let α : ℝ := t * a / c
  have hα_pos : 0 < α := div_pos (mul_pos ht0 ha_pos) hc_pos
  have hα_lt : α < 1 := by
    rw [div_lt_one hc_pos]
    have h1tb : 0 < (1 - t) * b := mul_pos (sub_pos.2 ht1) hb_pos
    linarith
  have hαIoo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt⟩
  let K' : Set (EuclideanSpace ℝ (Fin (n + 1))) := a⁻¹ • K
  let L' : Set (EuclideanSpace ℝ (Fin (n + 1))) := b⁻¹ • L
  let M' : Set (EuclideanSpace ℝ (Fin (n + 1))) := α • K' + (1 - α) • L'
  have hK' : Convex.IsConvexBody K' := hK.smul (inv_ne_zero ha_pos.ne')
  have hL' : Convex.IsConvexBody L' := hL.smul (inv_ne_zero hb_pos.ne')
  have hM'_eq : M' = c⁻¹ • M :=
    rescaled_convexCombination_eq ha_pos hb_pos rfl htIoo K L
  have hM' : Convex.IsConvexBody M' := hM'_eq ▸ hM.smul (inv_ne_zero hc_pos.ne')
  have hlamK' : dirichletVariationalEigenvalue (Opens.interior K') 1 = 1 := by
    rw [dirichletVariationalEigenvalue_interior_smul (inv_pos.2 ha_pos) K 1,
      Real.inv_rpow ha_pos.le]
    have ha_sq : a ^ (-2 : ℝ) = dirichletVariationalEigenvalue (Opens.interior K) 1 := by
      dsimp only [a]
      rw [← Real.rpow_mul hlamK_pos.le]
      norm_num
    rw [ha_sq, inv_mul_cancel₀ hlamK_pos.ne']
  have hlamL' : dirichletVariationalEigenvalue (Opens.interior L') 1 = 1 := by
    rw [dirichletVariationalEigenvalue_interior_smul (inv_pos.2 hb_pos) L 1,
      Real.inv_rpow hb_pos.le]
    have hb_sq : b ^ (-2 : ℝ) = dirichletVariationalEigenvalue (Opens.interior L) 1 := by
      dsimp only [b]
      rw [← Real.rpow_mul hlamL_pos.le]
      norm_num
    rw [hb_sq, inv_mul_cancel₀ hlamL_pos.ne']
  have hlamM' : dirichletVariationalEigenvalue (Opens.interior M') 1 =
      c ^ 2 * dirichletVariationalEigenvalue (Opens.interior M) 1 := by
    rw [hM'_eq, dirichletVariationalEigenvalue_interior_smul (inv_pos.2 hc_pos) M 1,
      Real.inv_rpow hc_pos.le, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hc_pos.le, Real.rpow_natCast, inv_inv]
  have hsub : α • (Opens.interior K' : Set (EuclideanSpace ℝ (Fin (n + 1)))) +
      (1 - α) • (Opens.interior L' : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Opens.interior M' : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    refine (Set.add_subset_add (smul_interior_subset_interior_smul hα_pos.ne' K')
      (smul_interior_subset_interior_smul (sub_pos.2 hα_lt).ne' L')).trans ?_
    exact subset_interior_add
  have hconv_ineq := firstDirichletEigenvalue_convexCombination_open_le
    (convex_interior_of_isConvexBody hK') (convex_interior_of_isConvexBody hL')
    (convex_interior_of_isConvexBody hM') hK'.nonempty_interior hL'.nonempty_interior
    hM'.nonempty_interior (isBounded_interior_of_isConvexBody hK')
    (isBounded_interior_of_isConvexBody hL') (isBounded_interior_of_isConvexBody hM')
    hαIoo hsub
  rw [hlamM', hlamK', hlamL', mul_one, mul_one, add_sub_cancel] at hconv_ineq
  have hle_inv : dirichletVariationalEigenvalue (Opens.interior M) 1 ≤ c ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc_pos.le, Real.rpow_natCast,
      ← one_div, le_div_iff₀ (sq_pos_of_pos hc_pos)]
    linarith
  have hrpow := Real.rpow_le_rpow_of_nonpos hlamM_pos hle_inv (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hc_eq : (c ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) = c := by
    rw [← Real.rpow_mul hc_pos.le]
    norm_num
  rwa [hc_eq] at hrpow

end DomainConvexityAndBrascampLieb

end Spectral

end
