module

public import PaperLib.Analysis.PDE.DirichletInhomogeneousHeat
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Spectral Eigenbasis and Parabolic Convergence for Perturbed Dirichlet Operators

Variational spectral decomposition for relatively form-bounded symmetric perturbations $-\Delta - P$
on bounded open domains $\Omega \subseteq E$, together with spectral exponential decay bounds,
uniform/$L^2((0, T))$ completeness tools, and Gelfand-triple weak time-derivative closure under
standard Lean axioms.

## Main declarations

* `MeasureTheory.exists_perturbed_dirichlet_eigenbasis`: $L^2(\Omega)$ Hilbert eigenbasis
  `(b, w, κ, lam)` for $-\Delta - P$ on a bounded open set $\Omega$ under a symmetric relative
  form bound `|⟪P w, w⟫| ≤ θ ‖∇w‖² + C₀ ‖w‖²` with `θ < 1`.
* `MeasureTheory.orthonormal_finset_sum_norm_sq`: Parseval identity for finite orthonormal sums.
* `MeasureTheory.pow_mul_exp_neg_le`, `MeasureTheory.integral_mul_exp_neg_two_mul_le`: spectral
  exponential decay estimates `λ^k e^{-2λt} ≤ (k / (2 t₀))^k` and `∫₀^T λ e^{-2λt} dt ≤ 1/2`.
* `MeasureTheory.exists_pow_half_sq_mul_lt`, `MeasureTheory.uniformCauchySeqOn_of_dyadic_sq_le`,
  `MeasureTheory.continuousOn_Ioi_of_tendstoUniformlyOn`,
  `MeasureTheory.exists_memLp_limit_of_integral_sq_cauchy`,
  `MeasureTheory.tendsto_lintegral_enorm_sub_of_tendsto_sq`,
  `MeasureTheory.tendsto_integral_sq_sub_of_tendstoUniformlyOn`: dyadic Cauchy convergence in
  uniform and $L^2((0, T))$ topologies.
* `MeasureTheory.hasWeakLineDerivOn_gelfandDual_of_tendstoUniformlyOn`: weak line-derivative
  limit theorem in the Gelfand triple `W^{1,2}_0(Ω) ↪ L²(Ω) ↪ (W^{1,2}_0(Ω))*`.

## References

* Can Zhang, *Quantitative unique continuation for the heat equation with Coulomb potentials*,
  arXiv:1707.07744 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter InnerProductSpace Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Variational spectral eigenbasis for $-\Delta - P$ -/

section PerturbedEigenbasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def perturbedForm (Ω : Opens E)
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (C₀ : ℝ) : TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 →L[ℝ] ℝ :=
  TauCeti.PDE.dirichletForm Ω (C₀ + 1) -
    ((innerSL ℝ (E := Lp ℝ 2 (volume.restrict (Ω : Set E)))).bilinearComp P
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) :
      TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 →L[ℝ] ℝ)

private lemma perturbedForm_apply (Ω : Opens E)
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (C₀ : ℝ) (u v : TauCeti.W1p0 volume Ω 2) :
    perturbedForm Ω P C₀ u v =
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ +
        (C₀ + 1) * ⟪TauCeti.W1p0.valueL u, TauCeti.W1p0.valueL v⟫_ℝ -
        ⟪P u, TauCeti.W1p0.valueL v⟫_ℝ := by
  simp only [perturbedForm, sub_apply, TauCeti.PDE.dirichletForm_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, TauCeti.W1p0.valueL_apply]

private lemma perturbedForm_symm (Ω : Opens E)
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsymm : ∀ v w : TauCeti.W1p0 volume Ω 2,
      ⟪P v, TauCeti.W1p0.valueL w⟫_ℝ = ⟪TauCeti.W1p0.valueL v, P w⟫_ℝ)
    (C₀ : ℝ) (u v : TauCeti.W1p0 volume Ω 2) :
    perturbedForm Ω P C₀ u v = perturbedForm Ω P C₀ v u := by
  rw [perturbedForm_apply, perturbedForm_apply,
    real_inner_comm (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)),
    real_inner_comm (TauCeti.W1p0.valueL u) (TauCeti.W1p0.valueL v), hsymm u v,
    real_inner_comm (TauCeti.W1p0.valueL u) (P v)]

private lemma perturbedForm_self (Ω : Opens E)
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (C₀ : ℝ) (u : TauCeti.W1p0 volume Ω 2) :
    perturbedForm Ω P C₀ u u =
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 +
        (C₀ + 1) * ‖TauCeti.W1p0.valueL u‖ ^ 2 - ⟪P u, TauCeti.W1p0.valueL u⟫_ℝ := by
  rw [perturbedForm_apply,
    real_inner_self_eq_norm_sq (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)),
    real_inner_self_eq_norm_sq (TauCeti.W1p0.valueL u)]

private lemma perturbedForm_lower_bound (Ω : Opens E)
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))} {θ C₀ : ℝ}
    (hbound : ∀ w : TauCeti.W1p0 volume Ω 2,
      |⟪P w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
        θ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          C₀ * ‖TauCeti.W1p0.valueL w‖ ^ 2)
    (u : TauCeti.W1p0 volume Ω 2) :
    min (1 - θ) 1 * ‖u‖ ^ 2 ≤ perturbedForm Ω P C₀ u u := by
  rw [perturbedForm_self, show ‖u‖ = ‖(u : TauCeti.W1p volume Ω 2)‖ from rfl,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : TauCeti.W1p volume Ω 2),
    ← TauCeti.W1p0.valueL_apply]
  have hb := (le_abs_self _).trans (hbound u)
  nlinarith [min_le_left (1 - θ) 1, min_le_right (1 - θ) 1,
    sq_nonneg ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖,
    sq_nonneg ‖TauCeti.W1p0.valueL u‖]

private lemma perturbedForm_self_ge_value_sq (Ω : Opens E)
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))} {θ C₀ : ℝ}
    (hθ : θ ≤ 1) (hbound : ∀ w : TauCeti.W1p0 volume Ω 2,
      |⟪P w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
        θ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          C₀ * ‖TauCeti.W1p0.valueL w‖ ^ 2)
    (u : TauCeti.W1p0 volume Ω 2) :
    ‖TauCeti.W1p0.valueL u‖ ^ 2 ≤ perturbedForm Ω P C₀ u u := by
  rw [perturbedForm_self]
  have hb := (le_abs_self _).trans (hbound u)
  linarith [mul_nonneg (sub_nonneg.mpr hθ)
    (sq_nonneg ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖)]

private lemma grad_norm_sq_le_perturbedForm_sub (Ω : Opens E)
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))} {θ C₀ : ℝ}
    (hbound : ∀ w : TauCeti.W1p0 volume Ω 2,
      |⟪P w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
        θ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          C₀ * ‖TauCeti.W1p0.valueL w‖ ^ 2)
    (u : TauCeti.W1p0 volume Ω 2) :
    (1 - θ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      perturbedForm Ω P C₀ u u - ‖TauCeti.W1p0.valueL u‖ ^ 2 := by
  rw [perturbedForm_self]
  have hb := (le_abs_self _).trans (hbound u)
  linarith

/-- Parseval norm-squared identity for finite linear combinations of a `HilbertBasis`. -/
theorem orthonormal_finset_sum_norm_sq {s H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis s ℝ H) (F : Finset s) (c : s → ℝ) :
    ‖∑ g ∈ F, c g • b g‖ ^ 2 = ∑ g ∈ F, c g ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.conj_to_real, sq]

private lemma perturbedForm_eq_sub_inner (Ω : Opens E)
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    {C₀ κ_g lam_g : ℝ} (hκ : κ_g = lam_g - C₀)
    {u v : TauCeti.W1p0 volume Ω 2} {bg : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hbg : TauCeti.W1p0.valueL u = bg)
    (heig : perturbedForm Ω P C₀ u v = (lam_g + 1) * ⟪bg, TauCeti.W1p0.valueL v⟫_ℝ) :
    ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ - ⟪P u, TauCeti.W1p0.valueL v⟫_ℝ =
      κ_g * ⟪bg, TauCeti.W1p0.valueL v⟫_ℝ := by
  have h1 := perturbedForm_apply Ω P C₀ u v
  have h2 := congrArg (fun z ↦ ⟪z, TauCeti.W1p0.valueL v⟫_ℝ) hbg
  rw [h1, h2] at heig
  rw [hκ]; linarith

private lemma perturbedForm_finset_sum_diag {Ω : Opens E} {s : Type*}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (C₀ : ℝ) (lam : s → ℝ) (w : s → TauCeti.W1p0 volume Ω 2)
    (hval_b : ∀ g, TauCeti.W1p0.valueL (w g) = b g)
    (heig_B : ∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
      perturbedForm Ω P C₀ (w g) v = (lam g + 1) * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ)
    (F : Finset s) (d : s → ℝ) :
    perturbedForm Ω P C₀ (∑ g ∈ F, d g • w g) (∑ g ∈ F, d g • w g) =
      ∑ g ∈ F, (lam g + 1) * d g ^ 2 := by
  classical
  let B := perturbedForm Ω P C₀
  let z : TauCeti.W1p0 volume Ω 2 := ∑ g ∈ F, d g • w g
  have hz_val : TauCeti.W1p0.valueL z = ∑ g ∈ F, d g • b g := by
    simp [z, map_sum, map_smul, hval_b]
  have hsum1 : B z = ∑ g ∈ F, d g • B (w g) := by
    change B (∑ g ∈ F, d g • w g) = _; simp only [map_sum, map_smul]
  calc (B z) z = (∑ g ∈ F, d g • B (w g)) z := congrArg (fun T ↦ T z) hsum1
    _ = ∑ g ∈ F, d g * (B (w g) z) := by
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    _ = ∑ g ∈ F, (lam g + 1) * d g ^ 2 := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [heig_B g z, hz_val, inner_sum, Finset.sum_eq_single g
        (fun g' _ hne ↦ by rw [real_inner_smul_right, b.orthonormal.2 hne.symm, mul_zero])
        (fun hnot ↦ absurd hg hnot),
        real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one g,
        one_pow, mul_one]
      ring

private lemma perturbedForm_grad_finset_sum_le {Ω : Opens E} {s : Type*}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    {θ C₀ : ℝ} (lam : s → ℝ) (w : s → TauCeti.W1p0 volume Ω 2)
    (hval_b : ∀ g, TauCeti.W1p0.valueL (w g) = b g)
    (heig_B : ∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
      perturbedForm Ω P C₀ (w g) v = (lam g + 1) * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ)
    (hbound : ∀ w' : TauCeti.W1p0 volume Ω 2,
      |⟪P w', TauCeti.W1p0.valueL w'⟫_ℝ| ≤
        θ * ‖TauCeti.W1p.gradient (w' : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          C₀ * ‖TauCeti.W1p0.valueL w'‖ ^ 2)
    (F : Finset s) (d : s → ℝ) :
    (1 - θ) * ‖TauCeti.W1p.gradient
      ((∑ g ∈ F, d g • w g : TauCeti.W1p0 volume Ω 2) :
        TauCeti.W1p volume Ω 2)‖ ^ 2 ≤ ∑ g ∈ F, lam g * d g ^ 2 := by
  let z : TauCeti.W1p0 volume Ω 2 := ∑ g ∈ F, d g • w g
  have hz := grad_norm_sq_le_perturbedForm_sub Ω hbound z
  have hz_val : TauCeti.W1p0.valueL z = ∑ g ∈ F, d g • b g := by
    simp only [z, map_sum, map_smul, hval_b]
  have hval_sq' : ‖TauCeti.W1p0.valueL z‖ ^ 2 = ∑ g ∈ F, d g ^ 2 := by
    rw [hz_val, orthonormal_finset_sum_norm_sq b F d]
  have hdiag := perturbedForm_finset_sum_diag b P C₀ lam w hval_b heig_B F d
  change perturbedForm Ω P C₀ z z = _ at hdiag
  rw [hdiag, hval_sq', ← Finset.sum_sub_distrib] at hz
  exact hz.trans_eq (Finset.sum_congr rfl fun g _ ↦ by ring)

/-- **Variational spectral eigenbasis for $-\Delta - P$:** on any bounded open set `Ω`, a
symmetric operator `P : W^{1,2}_0(Ω) →L[ℝ] L²(Ω)` satisfying the relative form bound
`|⟪P w, w⟫| ≤ θ ‖∇w‖² + C₀ ‖w‖²` with `θ < 1` admits an `L²(Ω)`-orthonormal Hilbert basis
`b` of `W^{1,2}_0(Ω)` eigenfunctions `w` solving `(-\Delta - P) w_g = κ_g w_g` weakly with
`κ_g = lam_g - C₀`, `0 ≤ lam_g`, and finite-mode `W^{1,2}_0` and gradient bounds. -/
theorem exists_perturbed_dirichlet_eigenbasis (Ω : Opens E) (hΩ : IsBounded (Ω : Set E))
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsymm : ∀ v w : TauCeti.W1p0 volume Ω 2,
      ⟪P v, TauCeti.W1p0.valueL w⟫_ℝ = ⟪TauCeti.W1p0.valueL v, P w⟫_ℝ)
    {θ C₀ : ℝ} (hθ : θ < 1)
    (hbound : ∀ w : TauCeti.W1p0 volume Ω 2,
      |⟪P w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
        θ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          C₀ * ‖TauCeti.W1p0.valueL w‖ ^ 2) :
    ∃ (s : Set (Lp ℝ 2 (volume.restrict (Ω : Set E))))
      (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
      (κ lam : s → ℝ) (w : s → TauCeti.W1p0 volume Ω 2),
      (∀ g, 0 ≤ lam g) ∧ (∀ g, κ g = lam g - C₀) ∧
      (∀ g, TauCeti.W1p0.valueL (w g) = b g) ∧
      (∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
        ⟪TauCeti.W1p.gradient (w g : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ -
          ⟪P (w g), TauCeti.W1p0.valueL v⟫_ℝ = κ g * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ) ∧
      (∀ (F : Finset s) (d : s → ℝ),
        ‖∑ g ∈ F, d g • w g‖ ^ 2 ≤
          (min (1 - θ) 1)⁻¹ * ∑ g ∈ F, (lam g + 1) * d g ^ 2) ∧
      (∀ (F : Finset s) (d : s → ℝ),
        (1 - θ) * ‖TauCeti.W1p.gradient
          ((∑ g ∈ F, d g • w g : TauCeti.W1p0 volume Ω 2) :
            TauCeti.W1p volume Ω 2)‖ ^ 2 ≤ ∑ g ∈ F, lam g * d g ^ 2) := by
  classical
  have hB : IsCoercive (perturbedForm Ω P C₀) :=
    ⟨min (1 - θ) 1, lt_min (sub_pos.mpr hθ) one_pos, fun u ↦ by
      simpa only [sq, mul_assoc] using perturbedForm_lower_bound Ω hbound u⟩
  obtain ⟨s, b, μ, w, hb, _, _, hval, heig, _⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner
      (TauCeti.W1p0.isCompactOperator_valueL ENNReal.ofNat_ne_top hΩ)
      TauCeti.W1p0.denseRange_valueL_two (perturbedForm_symm Ω hsymm C₀)
  have hval_b : ∀ g : s, TauCeti.W1p0.valueL (w g) = b g := fun g ↦ by
    rw [hval g, ← congrFun hb g]
  have hbg_one : ∀ g : s, ⟪b g, b g⟫_ℝ = 1 := fun g ↦ by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one g, one_pow]
  let lam : s → ℝ := fun g ↦ μ g - 1
  let κ : s → ℝ := fun g ↦ μ g - (C₀ + 1)
  have heig_B : ∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
      perturbedForm Ω P C₀ (w g) v = (lam g + 1) * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ := fun g v ↦ by
    have h := heig g v; rw [hval_b g] at h; simpa only [lam, sub_add_cancel] using h
  have hlam_nn : ∀ g, 0 ≤ lam g := fun g ↦ by
    have h1 : perturbedForm Ω P C₀ (w g) (w g) = lam g + 1 := by
      simpa only [hval_b g, hbg_one g, mul_one] using heig_B g (w g)
    have h2 := perturbedForm_self_ge_value_sq Ω hθ.le hbound (w g)
    rw [h1, hval_b g, b.orthonormal.norm_eq_one g, one_pow] at h2
    linarith
  have heig_sub : ∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
      ⟪TauCeti.W1p.gradient (w g : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ - ⟪P (w g), TauCeti.W1p0.valueL v⟫_ℝ =
        κ g * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ := fun g v ↦
    perturbedForm_eq_sub_inner Ω P (by dsimp only [κ, lam]; ring) (hval_b g) (heig_B g v)
  have hB_diag := perturbedForm_finset_sum_diag b P C₀ lam w hval_b heig_B
  refine ⟨s, b, κ, lam, w, hlam_nn, fun g ↦ by dsimp only [κ, lam]; ring, hval_b, heig_sub,
    fun F d ↦ (le_inv_mul_iff₀ (lt_min (sub_pos.mpr hθ) one_pos)).mpr (by
      rw [← hB_diag F d]; exact perturbedForm_lower_bound Ω hbound _),
    perturbedForm_grad_finset_sum_le b P lam w hval_b heig_B hbound⟩

end PerturbedEigenbasis

/-! ### Spectral decay, uniform/$L^2$ convergence, and Gelfand-dual weak time derivatives -/

section ConvergenceAndGelfand

private lemma isFiniteMeasure_restrict_Ioo_local (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegral_eq_Ioo {a b : ℝ} (hab : a ≤ b) (φ : ℝ → ℝ) :
    ∫ τ in a..b, φ τ = ∫ τ in Ioo a b, φ τ := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma continuousOn_Icc_memLp_Ioo {F : Type*} [NormedAddCommGroup F] (a b : ℝ)
    {g : ℝ → F} (hg : ContinuousOn g (Icc a b)) : MemLp g 2 (volume.restrict (Ioo a b)) :=
  hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma continuous_memLp_Ioo {F : Type*} [NormedAddCommGroup F] (a b : ℝ) {g : ℝ → F}
    (hg : Continuous g) : MemLp g 2 (volume.restrict (Ioo a b)) :=
  continuousOn_Icc_memLp_Ioo a b hg.continuousOn

/-- Uniform spectral polynomial-exponential decay bound: for `0 ≤ lam` and `0 < t₀ ≤ t`,
`lam ^ k * exp (-2 * lam * t) ≤ (k / (2 * t₀)) ^ k`. -/
theorem pow_mul_exp_neg_le (k : ℕ) {lam t₀ t : ℝ}
    (hlam : 0 ≤ lam) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    lam ^ k * Real.exp (-2 * lam * t) ≤ ((k : ℝ) / (2 * t₀)) ^ k := by
  have ht_nn : 0 ≤ t := ht₀.le.trans ht
  rcases eq_or_ne k 0 with rfl | hk
  · have h0 : -2 * lam * t ≤ 0 := by nlinarith [hlam, ht_nn]
    simpa only [pow_zero, one_mul] using Real.exp_le_one_iff.mpr h0
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have h1 : 2 * lam * t / k * Real.exp (-(2 * lam * t / k)) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 * lam * t / k)] :
          2 * lam * t / k ≤ Real.exp (2 * lam * t / k))
        (Real.exp_pos (-(2 * lam * t / k))).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    have hexp : Real.exp (-2 * lam * t) = (Real.exp (-(2 * lam * t / k))) ^ k := by
      rw [← Real.exp_natCast_mul]; congr 1; field_simp
    have h2 : (2 * lam * t₀ / k) ^ k * Real.exp (-2 * lam * t) ≤ 1 := by
      have hpow : (2 * lam * t₀ / k) ^ k ≤ (2 * lam * t / k) ^ k :=
        pow_le_pow_left₀ (by positivity) (by gcongr) k
      have hnn : 0 ≤ 2 * lam * t / k * Real.exp (-(2 * lam * t / k)) :=
        mul_nonneg (div_nonneg (by positivity) hk_pos.le) (Real.exp_pos _).le
      calc (2 * lam * t₀ / k) ^ k * Real.exp (-2 * lam * t)
          ≤ (2 * lam * t / k) ^ k * (Real.exp (-(2 * lam * t / k))) ^ k := by
            rw [hexp]; exact mul_le_mul_of_nonneg_right hpow (pow_nonneg (Real.exp_pos _).le k)
        _ = (2 * lam * t / k * Real.exp (-(2 * lam * t / k))) ^ k := (mul_pow _ _ _).symm
        _ ≤ 1 := (pow_le_pow_left₀ hnn h1 k).trans_eq (one_pow k)
    have hden : 0 < ((k : ℝ) / (2 * t₀)) ^ k := pow_pos (div_pos hk_pos (by linarith)) k
    have hmul := mul_le_mul_of_nonneg_right h2 hden.le
    rw [one_mul, mul_right_comm, ← mul_pow] at hmul
    convert hmul using 2; field_simp

/-- Integral bound `∫ t in Ioo 0 T, lam * exp (-2 * lam * t) ≤ 1 / 2` for `0 ≤ lam` and
`0 ≤ T`. -/
theorem integral_mul_exp_neg_two_mul_le {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 ≤ T) :
    ∫ t in Ioo 0 T, lam * Real.exp (-2 * lam * t) ≤ 1 / 2 := by
  rcases hlam.eq_or_lt with rfl | hpos
  · simp
  · rw [← intervalIntegral_eq_Ioo hT]
    have hderiv : ∀ t ∈ uIcc 0 T,
        HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * Real.exp (-2 * lam * s))
          (lam * Real.exp (-2 * lam * t)) t := fun t _ ↦
      ((((hasDerivAt_id' t).const_mul (-2 * lam)).congr_deriv (mul_one _)).exp.const_mul
        (-(1 / 2 : ℝ))).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t ↦ lam * Real.exp (-2 * lam * t)) volume 0 T :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero]
    linarith [Real.exp_pos (-2 * lam * T)]

/-- Dyadic threshold choice: for any real `C` and `ε > 0`, some `N : ℕ` satisfies
`C * ((1 / 2 : ℝ) ^ N) ^ 2 < ε ^ 2`. -/
theorem exists_pow_half_sq_mul_lt (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, C * ((1 / 2 : ℝ) ^ N) ^ 2 < ε ^ 2 := by
  let M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / Real.sqrt M)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hsqrt : (1 / 2 : ℝ) ^ N * Real.sqrt M < ε := (lt_div_iff₀ (Real.sqrt_pos.mpr hM)).mp hN
  refine ⟨N, (mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg _)).trans_lt ?_⟩
  rw [show M * ((1 / 2 : ℝ) ^ N) ^ 2 = ((1 / 2 : ℝ) ^ N * Real.sqrt M) ^ 2 by
    rw [mul_pow, Real.sq_sqrt hM.le]; ring]
  exact sq_lt_sq' (by linarith [show 0 ≤ (1 / 2 : ℝ) ^ N * Real.sqrt M by positivity]) hsqrt

/-- Uniform Cauchy criterion from dyadic squared norm differences on a set `S`. -/
theorem uniformCauchySeqOn_of_dyadic_sq_le {α G : Type*} [NormedAddCommGroup G]
    (seq : ℕ → α → G) (S : Set α) (C : ℝ)
    (hbd : ∀ N m n, N ≤ m → N ≤ n → ∀ x ∈ S,
      ‖seq m x - seq n x‖ ^ 2 ≤ C * ((1 / 2 : ℝ) ^ N) ^ 2) :
    UniformCauchySeqOn seq atTop S := by
  rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_half_sq_mul_lt C hε
  refine ⟨N, fun m hm n hn x hx ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  rw [dist_eq_norm]; exact (hbd N m n hm hn x hx).trans_lt hN

/-- Continuity on `(0, ∞)` inherited from uniform convergence on every compact interval
`[t₀, T] ⊂ (0, ∞)`. -/
theorem continuousOn_Ioi_of_tendstoUniformlyOn {G : Type*} [NormedAddCommGroup G]
    {seq : ℕ → ℝ → G} {lim : ℝ → G}
    (hcont : ∀ k, Continuous (seq k))
    (hunif : ∀ t₀ T, 0 < t₀ → t₀ ≤ T → TendstoUniformlyOn seq lim atTop (Icc t₀ T)) :
    ContinuousOn lim (Ioi 0) := fun t ht ↦ by
  have hc := (hunif (t / 2) (t + 1) (by linarith [ht.out]) (by linarith [ht.out])).continuousOn
    (.of_forall fun k ↦ (hcont k).continuousOn)
  exact (hc t ⟨by linarith [ht.out], by linarith [ht.out]⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds
      (⟨by linarith [ht.out], by linarith [ht.out]⟩ : t ∈ Ioo (t / 2) (t + 1))))
      fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)

/-- Complete `$L^2((0, T))$` limit and a.e. convergent subsequence from geometric dyadic
integral-square Cauchy bounds. -/
theorem exists_memLp_limit_of_integral_sq_cauchy {F : Type*} [NormedAddCommGroup F]
    [CompleteSpace F] {T : ℝ} {g : ℕ → ℝ → F}
    (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Ioo 0 T))) (C : ℝ)
    (hbd : ∀ N m n, N ≤ m → N ≤ n →
      ∫ t in Ioo 0 T, ‖g m t - g n t‖ ^ 2 ≤ C * ((1 / 2 : ℝ) ^ N) ^ 2) :
    ∃ (g₀ : ℝ → F) (ns : ℕ → ℕ),
      StrictMono ns ∧ MemLp g₀ 2 (volume.restrict (Ioo 0 T)) ∧
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖g k t - g₀ t‖ ^ 2) atTop (𝓝 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), Tendsto (fun i ↦ g (ns i) t) atTop (𝓝 (g₀ t))) := by
  have h_cauchy : CauchySeq fun k ↦ (hg k).toLp (g k) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_half_sq_mul_lt C hε
    refine ⟨N, fun m hm n hn ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    rw [dist_eq_norm, ← MemLp.toLp_sub, MemLp.norm_toLp_sq]
    exact (hbd N m n hm hn).trans_lt hN
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h_cauchy
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hnorm0 : Tendsto (fun k ↦ ‖(hg k).toLp (g k) - L‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using (hL.sub_const L).norm.pow 2
  refine ⟨L, ns, hns_mono, Lp.memLp L, hnorm0.congr fun k ↦ ?_, ?_⟩
  · have hsub := ((hg k).sub (Lp.memLp L)).norm_toLp_sq
    rwa [MemLp.toLp_sub (hg k) (Lp.memLp L), Lp.toLp_coeFn] at hsub
  · filter_upwards [hns_ae, ae_all_iff.2 fun k ↦ MemLp.coeFn_toLp (hg k)] with t ht hc
    exact ht.congr fun i ↦ hc (ns i)

/-- On finite-measure `(0, T)`, `$L^2$` convergence implies convergence of `L¹` `enorm`
integrals. -/
theorem tendsto_lintegral_enorm_sub_of_tendsto_sq {F : Type*} [NormedAddCommGroup F]
    {T : ℝ} {g : ℕ → ℝ → F} {g₀ : ℝ → F}
    (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Ioo 0 T)))
    (hg₀ : MemLp g₀ 2 (volume.restrict (Ioo 0 T)))
    (hL2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖g k t - g₀ t‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ t in Ioo 0 T, ‖g k t - g₀ t‖ₑ) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  have hle : ∀ k, ∫⁻ t in Ioo 0 T, ‖g k t - g₀ t‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (∫ t in Ioo 0 T, ‖g k t - g₀ t‖ ^ 2)) *
        μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) := fun k ↦ by
    let d := (hg k).sub hg₀
    have heq : ENNReal.ofReal (Real.sqrt (∫ t in Ioo 0 T, ‖g k t - g₀ t‖ ^ 2)) =
        eLpNorm (g k - g₀) 2 μ := by
      have hsq : ‖d.toLp (g k - g₀)‖ = Real.sqrt (∫ t in Ioo 0 T, ‖g k t - g₀ t‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), d.norm_toLp_sq]; rfl
      rw [← hsq, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp d),
        ENNReal.ofReal_toReal d.eLpNorm_lt_top.ne]
    change ∫⁻ t in Ioo 0 T, ‖(g k - g₀) t‖ₑ ≤ _
    rw [heq, ← eLpNorm_one_eq_lintegral_eNorm d.aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two d.aestronglyMeasurable
  have hof : Tendsto (fun k ↦ ENNReal.ofReal (Real.sqrt (∫ t in Ioo 0 T, ‖g k t - g₀ t‖ ^ 2)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa only [Real.sqrt_zero] using hL2.sqrt)
  have hne : μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using ENNReal.Tendsto.mul_const hof (Or.inr hne))
    (fun _ ↦ zero_le) hle

/-- Uniform convergence on `[0, T]` implies `$L^2((0, T))$` convergence when `0 < T`. -/
theorem tendsto_integral_sq_sub_of_tendstoUniformlyOn {F : Type*} [NormedAddCommGroup F]
    {T : ℝ} (hT : 0 < T) {g : ℕ → ℝ → F} {g₀ : ℝ → F}
    (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Ioo 0 T)))
    (hg₀ : MemLp g₀ 2 (volume.restrict (Ioo 0 T)))
    (hunif : TendstoUniformlyOn g g₀ atTop (Icc 0 T)) :
    Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖g k t - g₀ t‖ ^ 2) atTop (𝓝 0) := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := Real.sqrt (ε / (2 * T))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif δ hδ] with k hk
  have hint : IntegrableOn (fun t ↦ ‖g k t - g₀ t‖ ^ 2) (Ioo 0 T) volume :=
    (memLp_two_iff_integrable_sq_norm
      ((hg k).sub hg₀).aestronglyMeasurable).mp ((hg k).sub hg₀)
  have hmono := setIntegral_mono_on hint
    (integrableOn_const (C := ε / (2 * T)) measure_Ioo_lt_top.ne) measurableSet_Ioo fun t ht ↦ by
      have hbd : ‖g k t - g₀ t‖ ≤ δ := by
        simpa only [dist_comm, dist_eq_norm] using (hk t (Ioo_subset_Icc_self ht)).le
      exact (pow_le_pow_left₀ (norm_nonneg _) hbd 2).trans_eq (Real.sq_sqrt (by positivity))
  have hvol : ∫ _ in Ioo (0 : ℝ) T, (ε / (2 * T)) = ε / 2 := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul]
    field_simp [hT.ne']
  rw [hvol] at hmono
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)]
  linarith

/-- Gelfand-dual weak line-derivative closure under uniform convergence of `L²(Ω)` values on
`[0, T]` and `$L^2((0, T); (W^{1,2}_0(Ω))^*)$` convergence of time derivatives. -/
theorem hasWeakLineDerivOn_gelfandDual_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} {T : ℝ} (hT : 0 < T)
    {uSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {uVSeq uVDerivSeq : ℕ → ℝ → TauCeti.W1p0 volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {U'Lim : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    (hU'_mem : MemLp U'Lim 2 (volume.restrict (Ioo 0 T)))
    (hu_eq_val : ∀ k t, TauCeti.W1p0.valueL (uVSeq k t) = uSeq k t)
    (hderiv : ∀ k t, HasDerivAt (uVSeq k) (uVDerivSeq k t) t)
    (hu_cont_k : ∀ k, Continuous (uSeq k)) (hu'_cont_k : ∀ k, Continuous (uVDerivSeq k))
    (hu_unif : TendstoUniformlyOn uSeq u atTop (Icc 0 T)) (hu_cont : ContinuousOn u (Icc 0 T))
    (hu'_L2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖(TauCeti.W1p0.valueL (mu := volume) (Omega := Ω)
      (p := 2)).gelfandDual (TauCeti.W1p0.valueL (uVDerivSeq k t)) - U'Lim t‖ ^ 2) atTop (𝓝 0)) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual (u t))
      U'Lim 1 := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  let ι := TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
  let L := ι.gelfandDual.comp ι
  let u'Seq : ℕ → ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2) := fun k t ↦ L (uVDerivSeq k t)
  have hu'_mem : ∀ k, MemLp (u'Seq k) 2 (volume.restrict (Ioo 0 T)) := fun k ↦
    L.comp_memLp' (continuous_memLp_Ioo 0 T (hu'_cont_k k))
  have hug_mem : ∀ k, MemLp (fun t ↦ ι.gelfandDual (uSeq k t)) 2 (volume.restrict (Ioo 0 T)) :=
    fun k ↦ ι.gelfandDual.comp_memLp' (continuous_memLp_Ioo 0 T (hu_cont_k k))
  have hug_lim_mem : MemLp (fun t ↦ ι.gelfandDual (u t)) 2 (volume.restrict (Ioo 0 T)) :=
    ι.gelfandDual.comp_memLp' (continuousOn_Icc_memLp_Ioo 0 T hu_cont)
  have hug_unif : TendstoUniformlyOn (fun k t ↦ ι.gelfandDual (uSeq k t))
      (fun t ↦ ι.gelfandDual (u t)) atTop (Icc 0 T) :=
    ι.gelfandDual.uniformContinuous.comp_tendstoUniformlyOn hu_unif
  have hug_L2 := tendsto_integral_sq_sub_of_tendstoUniformlyOn hT hug_mem hug_lim_mem hug_unif
  refine TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
    (IntegrableOn.locallyIntegrableOn (hug_lim_mem.integrable one_le_two))
    (IntegrableOn.locallyIntegrableOn (hU'_mem.integrable one_le_two)) (fun k ↦ ?_)
    (tendsto_lintegral_enorm_sub_of_tendsto_sq hug_mem hug_lim_mem hug_L2)
    (tendsto_lintegral_enorm_sub_of_tendsto_sq hu'_mem hU'_mem hu'_L2)
  have huV_mem : MemLp (uVSeq k) 2 (volume.restrict (Ioo 0 T)) :=
    continuous_memLp_Ioo 0 T (continuous_iff_continuousAt.mpr fun t ↦ (hderiv k t).continuousAt)
  have huV_int : IntegrableOn (L ∘ uVSeq k) (Ioo 0 T) volume :=
    (L.comp_memLp' huV_mem).integrable one_le_two
  have hu'_int : IntegrableOn (u'Seq k) (Ioo 0 T) volume :=
    (hu'_mem k).integrable one_le_two
  exact (TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt huV_int.locallyIntegrableOn
    hu'_int.locallyIntegrableOn fun t _ ↦ by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (L.hasFDerivAt.comp_hasDerivAt t (hderiv k t)).hasFDerivAt.hasLineDerivAt 1).congr_ae
    (.of_forall fun t ↦ show (L ∘ uVSeq k) t = ι.gelfandDual (uSeq k t) from
      congrArg ι.gelfandDual (hu_eq_val k t))

end ConvergenceAndGelfand

end MeasureTheory

end
