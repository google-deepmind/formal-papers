/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceRegularized
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.LevelSetDecay
import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.ContDiff

/-!
# Scale-Invariant Moser Gradient Bound and Level-Set Alternative

For classical `C²` solutions `hcl` of `-div (w.flux (∇h)) = 0` associated to any
`w : RadialEllipticWeight`, this module establishes scale-invariant interior estimates whose
constants depend only on the dimension `n + 1` and the logarithmic derivative bounds
`(w.θLo, w.θHi)` (never on the global regularization bounds `w.cLo, w.cHi`):

1. The differentiated linear elliptic PDE for directional derivatives `u_e = ⟪∇hcl, e⟫`.
2. The exact subsolution identity for the radial energy `W(x) = 2 * w.energy (∇hcl x)` against
   the normalized linearized operator `w.normDiffMatrix (∇hcl x)`.
3. **Moser gradient bound (E1)**:
   `w.energy (∇hcl x) ≤ C(n, θLo, θHi) * ⨍_{ball y R} w.energy (∇hcl)` for every `x ∈ ball y (R/2)`.
4. **Case A (Supremum decay)**: If `2 * w.energy (∇hcl x) ≤ (1 - δ) * (2 * w.energy M)` on a
   `θ`-fraction of `ball y (r / 2)`, then `‖∇hcl x‖ ≤ (1 - γ) * M` everywhere on `ball y (r / 4)`.
-/

public section

noncomputable section

open Filter Function LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Scale-Invariant Energy Equivalence and Normalized Linearized Matrix -/

section EnergyMatrix

variable (w : RadialEllipticWeight)

/-- Scale-invariant upper bound on `w.energy`:
`w.energy ξ ≤ (1 / (2 - w.θLo)) * w.μ (‖ξ‖²) * ‖ξ‖²`. -/
theorem RadialEllipticWeight.energy_le_μ_mul_sq {E : Type*} [NormedAddCommGroup E] (ξ : E) :
    w.energy ξ ≤ (1 / (2 - w.θLo)) * w.μ (‖ξ‖ ^ 2) * ‖ξ‖ ^ 2 := by
  set s : ℝ := ‖ξ‖ ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
  · rw [RadialEllipticWeight.energy_def, show ‖ξ‖ ^ 2 = 0 from hs_zero.symm]; simp [← hs_zero]
  have h1θ : 0 < 1 - w.θLo / 2 := w.one_sub_half_θ_lo_pos
  have hint_all : IntervalIntegrable w.μ volume 0 s :=
    (w.continuousOn_μ_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs0
  have hint_le : ∫ t in (0 : ℝ)..s, w.μ t ≤ (1 / (1 - w.θLo / 2)) * w.μ s * s := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε : ℝ := min (s / 2) (δ / w.cHi)
    have hε_pos : 0 < ε := lt_min (half_pos hs_pos) (div_pos hδ w.c_hi_pos)
    have hε_le_s : ε ≤ s := (min_le_left _ _).trans (half_le_self hs0)
    have hε_le_δ : w.cHi * ε ≤ δ := by
      calc w.cHi * ε ≤ w.cHi * (δ / w.cHi) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) w.c_hi_pos.le
        _ = δ := mul_div_cancel₀ δ w.c_hi_pos.ne'
    have hint1 : IntervalIntegrable w.μ volume 0 ε :=
      (w.continuousOn_μ_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hε_pos.le
    have hint2 : IntervalIntegrable w.μ volume ε s :=
      (w.continuousOn_μ_Ici.mono fun t (ht : t ∈ Icc ε s) ↦
        hε_pos.le.trans ht.1).intervalIntegrable_of_Icc hε_le_s
    have hsplit : ∫ t in (0 : ℝ)..s, w.μ t =
        (∫ t in (0 : ℝ)..ε, w.μ t) + ∫ t in ε..s, w.μ t :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hpart1 : ∫ t in (0 : ℝ)..ε, w.μ t ≤ w.cHi * ε := by
      calc ∫ t in (0 : ℝ)..ε, w.μ t
          ≤ ∫ _ in (0 : ℝ)..ε, w.cHi :=
            intervalIntegral.integral_mono_on hε_pos.le hint1 intervalIntegrable_const fun t ht ↦
              (w.hμ_bounds t ht.1).2
        _ = w.cHi * ε := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    have hpow_int : IntervalIntegrable
        (fun t : ℝ ↦ s ^ (w.θLo / 2) * w.μ s * t ^ (-(w.θLo / 2))) volume ε s := by
      apply ContinuousOn.intervalIntegrable_of_Icc hε_le_s
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
        Or.inl (hε_pos.trans_le ht.1).ne')
    have hpart2 : ∫ t in ε..s, w.μ t ≤ (1 / (1 - w.θLo / 2)) * w.μ s * s := by
      have hmono : ∫ t in ε..s, w.μ t ≤
          ∫ t in ε..s, s ^ (w.θLo / 2) * w.μ s * t ^ (-(w.θLo / 2)) := by
        refine intervalIntegral.integral_mono_on hε_le_s hint2 hpow_int fun t ht ↦ ?_
        have ht_pos : 0 < t := hε_pos.trans_le ht.1
        have hrat := (w.μ_ratio_bounds ht_pos ht.2).1
        rw [Real.div_rpow ht_pos.le hs0, div_mul_eq_mul_div,
          div_le_iff₀ (Real.rpow_pos_of_pos hs_pos _)] at hrat
        have hmul : w.μ t ≤ s ^ (w.θLo / 2) * w.μ s * (t ^ (w.θLo / 2))⁻¹ := by
          rw [mul_comm (w.μ s)] at hrat
          exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos ht_pos _)).mpr (by linarith)
        rwa [← Real.rpow_neg ht_pos.le] at hmul
      have hftc : ∫ t in ε..s, s ^ (w.θLo / 2) * w.μ s * t ^ (-(w.θLo / 2)) =
          s ^ (w.θLo / 2) * w.μ s *
            ((s ^ (1 - w.θLo / 2) - ε ^ (1 - w.θLo / 2)) / (1 - w.θLo / 2)) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hd : ∀ t ∈ uIcc ε s, HasDerivAt
            (fun u : ℝ ↦ u ^ (1 - w.θLo / 2) / (1 - w.θLo / 2)) (t ^ (-(w.θLo / 2))) t := by
          intro t ht
          rw [uIcc_of_le hε_le_s] at ht
          have ht_pos : 0 < t := hε_pos.trans_le ht.1
          have h1 := ((hasDerivAt_id' t).rpow_const (p := 1 - w.θLo / 2)
            (Or.inl ht_pos.ne')).div_const (1 - w.θLo / 2)
          convert h1 using 1
          have hexp : 1 - w.θLo / 2 - 1 = -(w.θLo / 2) := by ring
          rw [hexp, one_mul, mul_div_cancel_left₀ _ h1θ.ne']
        have hcont_t : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(w.θLo / 2))) volume ε s :=
          (continuousOn_id.rpow_const fun t (ht : t ∈ Icc ε s) ↦
            Or.inl (hε_pos.trans_le ht.1).ne').intervalIntegrable_of_Icc hε_le_s
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_t, sub_div]
      have hpow_comb : s ^ (w.θLo / 2) * s ^ (1 - w.θLo / 2) = s := by
        rw [← Real.rpow_add hs_pos]; ring_nf; exact Real.rpow_one s
      have hε_nonneg : 0 ≤ ε ^ (1 - w.θLo / 2) := Real.rpow_nonneg hε_pos.le _
      calc ∫ t in ε..s, w.μ t
          ≤ s ^ (w.θLo / 2) * w.μ s *
              ((s ^ (1 - w.θLo / 2) - ε ^ (1 - w.θLo / 2)) / (1 - w.θLo / 2)) :=
            hmono.trans_eq hftc
        _ ≤ s ^ (w.θLo / 2) * w.μ s * (s ^ (1 - w.θLo / 2) / (1 - w.θLo / 2)) := by
            gcongr
            · exact mul_nonneg (Real.rpow_nonneg hs0 _) (w.μ_nonneg hs0)
            · linarith
        _ = (1 / (1 - w.θLo / 2)) * w.μ s * (s ^ (w.θLo / 2) * s ^ (1 - w.θLo / 2)) := by ring
        _ = (1 / (1 - w.θLo / 2)) * w.μ s * s := by rw [hpow_comb]
    linarith
  rw [RadialEllipticWeight.energy_def]
  have hhalf : (1 / 2 : ℝ) * ((1 / (1 - w.θLo / 2)) * w.μ s * s) =
      (1 / (2 - w.θLo)) * w.μ s * s := by
    have hne1 : 1 - w.θLo / 2 ≠ 0 := h1θ.ne'
    have hne2 : 2 - w.θLo ≠ 0 := by linarith [w.hθ_lo_lt]
    field_simp [hne1, hne2]
  linarith

/-- Normalized linearized coefficient matrix `μ(‖ξ‖²)⁻¹ • w.diffMatrix ξ`, whose ellipticity
constants `(1 - w.θLo, 1 + w.θHi)` are completely independent of `w.cLo, w.cHi`. -/
def RadialEllipticWeight.normDiffMatrix {n : ℕ} (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (w.μ (‖ξ‖ ^ 2))⁻¹ • w.diffMatrix ξ

@[simp]
theorem RadialEllipticWeight.normDiffMatrix_def {n : ℕ} (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    w.normDiffMatrix ξ = (w.μ (‖ξ‖ ^ 2))⁻¹ • w.diffMatrix ξ := by rfl

theorem RadialEllipticWeight.matrixBilinearForm_normDiffMatrix {n : ℕ}
    (ξ η ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    matrixBilinearForm (w.normDiffMatrix ξ) η ζ =
      (w.μ (‖ξ‖ ^ 2))⁻¹ * ⟪η, w.fluxDeriv ξ ζ⟫_ℝ := by
  rw [normDiffMatrix_def, ← w.matrixBilinearForm_diffMatrix, matrixBilinearForm_apply,
    matrixBilinearForm_apply]
  have hsmul : ((w.μ (‖ξ‖ ^ 2))⁻¹ • w.diffMatrix ξ) *ᵥ ζ.ofLp =
      (w.μ (‖ξ‖ ^ 2))⁻¹ • (w.diffMatrix ξ *ᵥ ζ.ofLp) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hsmul, dotProduct_smul, smul_eq_mul]

/-- Scale-invariant uniform ellipticity of `w.normDiffMatrix (G x)` with constants
`(1 - w.θLo, 1 + w.θHi)`. -/
theorem RadialEllipticWeight.uniformlyEllipticOn_normDiffMatrix {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    UniformlyEllipticOn S (fun x ↦ w.normDiffMatrix (G x)) (1 - w.θLo) (1 + w.θHi) := by
  refine uniformlyEllipticOn_iff.mpr ⟨w.one_sub_θ_lo_pos,
    by linarith [w.hθ_lo_nonneg, w.hθ_hi_nonneg], fun x _ ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · have hμ := w.μ_pos (sq_nonneg ‖G x‖)
    rw [← matrixBilinearForm_self, w.matrixBilinearForm_normDiffMatrix]
    calc (1 - w.θLo) * ‖ξ‖ ^ 2
        = (w.μ (‖G x‖ ^ 2))⁻¹ * ((1 - w.θLo) * w.μ (‖G x‖ ^ 2) * ‖ξ‖ ^ 2) := by
          field_simp [hμ.ne']
      _ ≤ (w.μ (‖G x‖ ^ 2))⁻¹ * ⟪ξ, w.fluxDeriv (G x) ξ⟫_ℝ :=
          mul_le_mul_of_nonneg_left (w.inner_fluxDeriv_bounds (G x) ξ).1 (inv_nonneg.mpr hμ.le)
  · have hμ := w.μ_pos (sq_nonneg ‖G x‖)
    rw [← matrixBilinearForm_apply, w.matrixBilinearForm_normDiffMatrix, abs_mul,
      abs_of_pos (inv_pos.mpr hμ)]
    calc (w.μ (‖G x‖ ^ 2))⁻¹ * |⟪η, w.fluxDeriv (G x) ξ⟫_ℝ|
        ≤ (w.μ (‖G x‖ ^ 2))⁻¹ * ((1 + w.θHi) * w.μ (‖G x‖ ^ 2) * ‖η‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (w.abs_inner_fluxDeriv_le (G x) η ξ) (inv_nonneg.mpr hμ.le)
      _ = (1 + w.θHi) * ‖η‖ * ‖ξ‖ := by field_simp [hμ.ne']

end EnergyMatrix

/-! ### 2. Differentiated PDE and Exact Energy Subsolution Identity -/

section DifferentiatedPDE

variable {n : ℕ}

/-- Continuity of `w.diffMatrix : ℝ^{n+1} → M_{n+1}(ℝ)`. -/
theorem RadialEllipticWeight.continuous_diffMatrix (w : RadialEllipticWeight) :
    Continuous (w.diffMatrix (n := n)) := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have heq : (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ w.diffMatrix ξ i j) =
      fun ξ ↦ ⟪b i, w.fluxDeriv ξ (b j)⟫_ℝ := funext fun ξ ↦ by
    rw [← w.matrixBilinearForm_diffMatrix, matrixBilinearForm_apply]
    simp [b, dotProduct, Matrix.mulVec, EuclideanSpace.basisFun_apply]
  rw [heq]
  exact continuous_const.inner (w.continuous_fluxDeriv_apply.comp
    (continuous_id.prodMk continuous_const))

/-- Continuity of `w.normDiffMatrix : ℝ^{n+1} → M_{n+1}(ℝ)`. -/
theorem RadialEllipticWeight.continuous_normDiffMatrix (w : RadialEllipticWeight) :
    Continuous (w.normDiffMatrix (n := n)) := by
  have hμ : Continuous (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ w.μ (‖ξ‖ ^ 2)) :=
    w.continuousOn_μ_Ici.comp_continuous (continuous_norm.pow 2) fun ξ ↦ sq_nonneg _
  exact (hμ.inv₀ fun ξ ↦ (w.μ_pos (sq_nonneg ‖ξ‖)).ne').smul w.continuous_diffMatrix

/-- Bridge from a weak solution `w.IsWeakSol h` with classical `C²` representative `hcl` to the
classical test-function formulation of `-div (w.flux (∇ hcl)) = 0`. -/
theorem isWeakSol_classical_of_isWeakSol (w : RadialEllipticWeight)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {h : W1p volume Ω 2} {hcl : _ → ℝ}
    (hh : w.IsWeakSol h)
    (hgrad : (W1p.gradient h : _ → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (Ω : Set _)]
      ∇ hcl)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set _), ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0 := by
  have h0 := (w.isWeakSol_def h).mp hh
    ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [hgrad, gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hgx hφx
  rw [hgx, W1p.gradient_ofTestFunctionₗ, hφx]

private lemma inner_gradient_eq_fderiv_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x v : E) :
    ⟪∇ f x, v⟫_ℝ = fderiv ℝ f x v := by
  rw [_root_.gradient, InnerProductSpace.toDual_symm_apply]

private lemma gradient_eq_of_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x g : E}
    (hf : HasFDerivAt f (innerSL ℝ g) x) : ∇ f x = g := by
  rw [_root_.gradient, hf.fderiv]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply g

private lemma hasFDerivAt_innerSL_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) : HasFDerivAt f (innerSL ℝ (∇ f x)) x := by
  have heq : innerSL ℝ (∇ f x) = fderiv ℝ f x := by
    ext v; exact inner_gradient_eq_fderiv_apply f x v
  rw [heq]; exact hf.hasFDerivAt

private lemma contDiffOn_gradient_of_contDiffOn_two
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set _)) :
    ContDiffOn ℝ 1 (∇ hcl) (Ω : Set _) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.contDiff
    (n := (1 : ℕ∞ω))).comp_contDiffOn (hhcl.fderiv_of_isOpen Ω.isOpen (by norm_num))

private lemma fderiv_gradient_symm {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set _))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _))
    (v u : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪fderiv ℝ (∇ hcl) x v, u⟫_ℝ = ⟪fderiv ℝ (∇ hcl) x u, v⟫_ℝ := by
  have hdiff_grad : DifferentiableAt ℝ (∇ hcl) x :=
    ((contDiffOn_gradient_of_contDiffOn_two hhcl).differentiableOn one_ne_zero x hx)
      |>.differentiableAt (Ω.isOpen.mem_nhds hx)
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ hcl) x :=
    ((hhcl.fderiv_of_isOpen Ω.isOpen (by norm_num)).differentiableOn one_ne_zero x hx)
      |>.differentiableAt (Ω.isOpen.mem_nhds hx)
  have hsymm := (hhcl.contDiffAt (Ω.isOpen.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  have hpair : ∀ a b : EuclideanSpace ℝ (Fin (n + 1)),
      ⟪fderiv ℝ (∇ hcl) x a, b⟫_ℝ = fderiv ℝ (fderiv ℝ hcl) x a b := fun a b ↦ by
    have h1 : HasFDerivAt (fun y ↦ ⟪∇ hcl y, b⟫_ℝ)
        ((innerSL ℝ b).comp (fderiv ℝ (∇ hcl) x)) x := by
      have hcomm : (fun y ↦ ⟪∇ hcl y, b⟫_ℝ) = (fun y ↦ innerSL ℝ b (∇ hcl y)) := by
        ext y; exact real_inner_comm _ _
      rw [hcomm]
      exact (innerSL ℝ b).hasFDerivAt.comp x hdiff_grad.hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ fderiv ℝ hcl y b)
        ((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ hcl) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x hdiff_fd.hasFDerivAt
    have heq : (fun y ↦ ⟪∇ hcl y, b⟫_ℝ) =ᶠ[𝓝 x] (fun y ↦ fderiv ℝ hcl y b) :=
      Eventually.of_forall fun y ↦ inner_gradient_eq_fderiv_apply hcl y b
    have hfd_eq := (h1.congr_of_eventuallyEq heq.symm).unique h2
    have := congrArg (fun L ↦ L a) hfd_eq
    simpa [real_inner_comm] using this
  rw [hpair v u, hpair u v, hsymm v u]

private lemma gradient_inner_gradient_eq_fderiv_gradient
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set _)) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (Ω : Set _)) (e : EuclideanSpace ℝ (Fin (n + 1))) :
    ∇ (fun y ↦ ⟪∇ hcl y, e⟫_ℝ) x = fderiv ℝ (∇ hcl) x e := by
  have hdiff_grad : DifferentiableAt ℝ (∇ hcl) x :=
    ((contDiffOn_gradient_of_contDiffOn_two hhcl).differentiableOn one_ne_zero x hx)
      |>.differentiableAt (Ω.isOpen.mem_nhds hx)
  have hfd : HasFDerivAt (fun y ↦ ⟪∇ hcl y, e⟫_ℝ) (innerSL ℝ (fderiv ℝ (∇ hcl) x e)) x := by
    have h1 : HasFDerivAt (fun y ↦ ⟪∇ hcl y, e⟫_ℝ)
        ((innerSL ℝ e).comp (fderiv ℝ (∇ hcl) x)) x := by
      have hcomm : (fun y ↦ ⟪∇ hcl y, e⟫_ℝ) = (fun y ↦ innerSL ℝ e (∇ hcl y)) := by
        ext y; exact real_inner_comm _ _
      rw [hcomm]
      exact (innerSL ℝ e).hasFDerivAt.comp x hdiff_grad.hasFDerivAt
    convert h1 using 1
    ext v
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply]
    rw [fderiv_gradient_symm hhcl hx e v, real_inner_comm]
  exact gradient_eq_of_hasFDerivAt_innerSL hfd

private lemma gradient_two_energy_eq (w : RadialEllipticWeight)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set _)) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (Ω : Set _)) :
    ∇ (fun y ↦ 2 * w.energy (∇ hcl y)) x =
      (2 * w.μ (‖∇ hcl x‖ ^ 2)) •
        ∑ j : Fin (n + 1),
          ⟪∇ hcl x, EuclideanSpace.basisFun (Fin (n + 1)) ℝ j⟫_ℝ •
            fderiv ℝ (∇ hcl) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j) := by
  set b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hdiff_grad : DifferentiableAt ℝ (∇ hcl) x :=
    ((contDiffOn_gradient_of_contDiffOn_two hhcl).differentiableOn one_ne_zero x hx)
      |>.differentiableAt (Ω.isOpen.mem_nhds hx)
  have hcomp : HasFDerivAt (fun y ↦ 2 * w.energy (∇ hcl y))
      ((2 : ℝ) • ((innerSL ℝ (w.flux (∇ hcl x))).comp (fderiv ℝ (∇ hcl) x))) x :=
    ((w.hasFDerivAt_energy (∇ hcl x)).comp x hdiff_grad.hasFDerivAt).const_mul 2
  have hvec : ∇ hcl x = ∑ j : Fin (n + 1), ⟪∇ hcl x, b j⟫_ℝ • b j := by
    have hsum := (b.sum_repr' (∇ hcl x)).symm
    refine hsum.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [real_inner_comm]
  have htarget : HasFDerivAt (fun y ↦ 2 * w.energy (∇ hcl y))
      (innerSL ℝ ((2 * w.μ (‖∇ hcl x‖ ^ 2)) •
        ∑ j : Fin (n + 1), ⟪∇ hcl x, b j⟫_ℝ • fderiv ℝ (∇ hcl) x (b j))) x := by
    convert hcomp using 1
    ext v
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      smul_apply, smul_eq_mul, w.flux_def, real_inner_smul_left]
    rw [mul_assoc]
    congr 1; congr 1
    rw [sum_inner]
    conv_rhs => rw [hvec, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_left, fderiv_gradient_symm hhcl hx (b j) v,
      real_inner_comm (b j), real_inner_comm (fderiv ℝ (∇ hcl) x v) (b j)]
  exact gradient_eq_of_hasFDerivAt_innerSL htarget

/-- Differentiated PDE for a classical `C²` solution `hcl` of `-div (w.flux (∇ hcl)) = 0`:
for every direction `e` and test function `φ ∈ 𝓓(Ω, ℝ)`,
`∫_Ω ⟪w.fluxDeriv (∇ hcl x) (D(∇ hcl)(x) e), ∇ φ x⟫ = 0`. -/
theorem integral_inner_fluxDeriv_fderiv_gradient_eq_zero (w : RadialEllipticWeight)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set _))
    (hh : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set _), ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0)
    (e : EuclideanSpace ℝ (Fin (n + 1))) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set _), ⟪w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x e), ∇ (φ : _ → ℝ) x⟫_ℝ = 0 := by
  set b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hgrad_c1 : ContDiffOn ℝ 1 (∇ hcl) (Ω : Set _) := contDiffOn_gradient_of_contDiffOn_two hhcl
  have hF_c1 : ContDiffOn ℝ 1 (fun x ↦ w.flux (∇ hcl x)) (Ω : Set _) :=
    (w.contDiff_flux.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by decide)).comp_contDiffOn hgrad_c1
  have hF'_cont : ContinuousOn
      (fun x ↦ w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x e)) (Ω : Set _) := by
    have hfd_cont : ContinuousOn (fun x ↦ fderiv ℝ (∇ hcl) x e) (Ω : Set _) :=
      (ContinuousLinearMap.apply ℝ _ e).continuous.comp_continuousOn
        (hgrad_c1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
    exact (w.continuous_fluxDeriv_apply).comp_continuousOn (hgrad_c1.continuousOn.prodMk hfd_cont)
  have hweak_coord : ∀ i : Fin (n + 1),
      HasWeakLineDerivOn volume Ω (fun x ↦ ⟪w.flux (∇ hcl x), b i⟫_ℝ)
        (fun x ↦ ⟪w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x e), b i⟫_ℝ) e := by
    intro i
    have hu_cont : ContinuousOn (fun x ↦ ⟪w.flux (∇ hcl x), b i⟫_ℝ) (Ω : Set _) :=
      (hF_c1.continuousOn).inner continuousOn_const
    have hu'_cont : ContinuousOn
        (fun x ↦ ⟪w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x e), b i⟫_ℝ) (Ω : Set _) :=
      hF'_cont.inner continuousOn_const
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      (hu_cont.locallyIntegrableOn Ω.isOpen.measurableSet)
      (hu'_cont.locallyIntegrableOn Ω.isOpen.measurableSet) fun x hx ↦ ?_
    have hdg : HasFDerivAt (∇ hcl) (fderiv ℝ (∇ hcl) x) x :=
      ((hgrad_c1.differentiableOn one_ne_zero x hx).differentiableAt
        (Ω.isOpen.mem_nhds hx)).hasFDerivAt
    have hcomp : HasFDerivAt (fun y ↦ ⟪w.flux (∇ hcl y), b i⟫_ℝ)
        ((innerSL ℝ (b i)).comp ((w.fluxDeriv (∇ hcl x)).comp (fderiv ℝ (∇ hcl) x))) x := by
      have hcomm : (fun y ↦ ⟪w.flux (∇ hcl y), b i⟫_ℝ) =
          fun y ↦ innerSL ℝ (b i) (w.flux (∇ hcl y)) := by
        ext y; exact real_inner_comm _ _
      rw [hcomm]
      exact (innerSL ℝ (b i)).hasFDerivAt.comp x ((w.hasFDerivAt_flux (∇ hcl x)).comp x hdg)
    simpa [real_inner_comm] using hcomp.hasLineDerivAt e
  have hsum_ibp : ∑ i : Fin (n + 1),
      ∫ x, lineDeriv ℝ ((∂_{b i} φ : 𝓓(Ω, ℝ)) : _ → ℝ) x e * ⟪w.flux (∇ hcl x), b i⟫_ℝ =
    -∑ i : Fin (n + 1),
      ∫ x, ((∂_{b i} φ : 𝓓(Ω, ℝ)) : _ → ℝ) x *
        ⟪w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x e), b i⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [smul_eq_mul] using
      (hweak_coord i).integral_lineDeriv_smul_eq_neg_integral_smul (∂_{b i} φ)
  have hint_lhs : ∀ i : Fin (n + 1),
      Integrable (fun x ↦ lineDeriv ℝ ((∂_{b i} φ : 𝓓(Ω, ℝ)) : _ → ℝ) x e *
        ⟪w.flux (∇ hcl x), b i⟫_ℝ) volume := by
    intro i
    have hloc : LocallyIntegrableOn (fun x ↦ ⟪w.flux (∇ hcl x), b i⟫_ℝ) (Ω : Set _) volume :=
      ((hF_c1.continuousOn).inner continuousOn_const).locallyIntegrableOn Ω.isOpen.measurableSet
    simpa [smul_eq_mul] using
      ((∂_{e} (∂_{b i} φ) : 𝓓(Ω, ℝ)).integrable_smul hloc)
  have hint_rhs : ∀ i : Fin (n + 1),
      Integrable (fun x ↦ ((∂_{b i} φ : 𝓓(Ω, ℝ)) : _ → ℝ) x *
        ⟪w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x e), b i⟫_ℝ) volume := by
    intro i
    have hloc : LocallyIntegrableOn
        (fun x ↦ ⟪w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x e), b i⟫_ℝ) (Ω : Set _) volume :=
      (hF'_cont.inner continuousOn_const).locallyIntegrableOn Ω.isOpen.measurableSet
    simpa [smul_eq_mul] using ((∂_{b i} φ : 𝓓(Ω, ℝ)).integrable_smul hloc)
  have hinner_expand : ∀ (u : EuclideanSpace ℝ (Fin (n + 1))) (ψ : 𝓓(Ω, ℝ)) (x : _),
      ∑ i : Fin (n + 1), ((∂_{b i} ψ : 𝓓(Ω, ℝ)) : _ → ℝ) x * ⟪u, b i⟫_ℝ =
        ⟪u, ∇ (ψ : _ → ℝ) x⟫_ℝ := by
    intro u ψ x
    have hcoord : ∀ i, ((∂_{b i} ψ : 𝓓(Ω, ℝ)) : _ → ℝ) x = ⟪∇ (ψ : _ → ℝ) x, b i⟫_ℝ := fun i ↦ by
      rw [TestFunction.lineDerivOp_apply_eq_fderiv, inner_gradient_eq_fderiv_apply]
    simp_rw [hcoord]
    conv_rhs => rw [← b.sum_repr' (∇ (ψ : _ → ℝ) x)]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm (b i)]
  have hset_eq : ∀ (g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (ψ : 𝓓(Ω, ℝ)),
      ∫ x, ⟪g x, ∇ (ψ : _ → ℝ) x⟫_ℝ = ∫ x in (Ω : Set _), ⟪g x, ∇ (ψ : _ → ℝ) x⟫_ℝ := by
    intro g ψ
    rw [← integral_indicator Ω.isOpen.measurableSet]
    congr 1; ext x
    by_cases hx : x ∈ (Ω : Set _)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hxts : x ∉ tsupport (ψ : _ → ℝ) := fun h ↦ hx (ψ.tsupport_subset h)
      have hgrad0 : ∇ (ψ : _ → ℝ) x = 0 := by
        rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hxts, map_zero]
      rw [hgrad0, inner_zero_right]
  have hlhs_zero : ∑ i : Fin (n + 1),
      ∫ x, lineDeriv ℝ ((∂_{b i} φ : 𝓓(Ω, ℝ)) : _ → ℝ) x e * ⟪w.flux (∇ hcl x), b i⟫_ℝ = 0 := by
    rw [← integral_finsetSum _ fun i _ ↦ hint_lhs i]
    have hpt : ∀ x, ∑ i : Fin (n + 1),
        lineDeriv ℝ ((∂_{b i} φ : 𝓓(Ω, ℝ)) : _ → ℝ) x e * ⟪w.flux (∇ hcl x), b i⟫_ℝ =
        ⟪w.flux (∇ hcl x), ∇ ((∂_{e} φ : 𝓓(Ω, ℝ)) : _ → ℝ) x⟫_ℝ := fun x ↦ by
      have hcomm : ∀ i, lineDeriv ℝ ((∂_{b i} φ : 𝓓(Ω, ℝ)) : _ → ℝ) x e =
          ((∂_{b i} (∂_{e} φ) : 𝓓(Ω, ℝ)) : _ → ℝ) x := fun i ↦ by
        rw [TestFunction.lineDerivOp_apply, TestFunction.lineDeriv_lineDerivOp_comm]
      simp_rw [hcomm]
      exact hinner_expand (w.flux (∇ hcl x)) (∂_{e} φ) x
    simp_rw [hpt]
    rw [hset_eq _ (∂_{e} φ)]
    exact hh (∂_{e} φ)
  have hrhs_eq : ∑ i : Fin (n + 1),
      ∫ x, ((∂_{b i} φ : 𝓓(Ω, ℝ)) : _ → ℝ) x *
        ⟪w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x e), b i⟫_ℝ =
      ∫ x in (Ω : Set _), ⟪w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x e), ∇ (φ : _ → ℝ) x⟫_ℝ := by
    rw [← integral_finsetSum _ fun i _ ↦ hint_rhs i]
    simp_rw [hinner_expand _ φ]
    exact hset_eq _ φ
  linarith

/-- Nonnegative weighted Hessian density
`2 * ∑ j, ⟪D(∇ hcl)(x) b_j, w.fluxDeriv (∇ hcl x) (D(∇ hcl)(x) b_j)⟫`. -/
def hessianEnergyDensity (w : RadialEllipticWeight)
    (hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  2 * ∑ j : Fin (n + 1),
    ⟪fderiv ℝ (∇ hcl) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j),
      w.fluxDeriv (∇ hcl x)
        (fderiv ℝ (∇ hcl) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j))⟫_ℝ

theorem hessianEnergyDensity_def (w : RadialEllipticWeight)
    (hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    hessianEnergyDensity w hcl x =
      2 * ∑ j : Fin (n + 1),
        ⟪fderiv ℝ (∇ hcl) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j),
          w.fluxDeriv (∇ hcl x)
            (fderiv ℝ (∇ hcl) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j))⟫_ℝ :=
  by rfl

theorem continuousOn_hessianEnergyDensity (w : RadialEllipticWeight)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set _)) :
    ContinuousOn (fun x ↦ hessianEnergyDensity w hcl x) (Ω : Set _) := by
  have hgrad_c1 : ContDiffOn ℝ 1 (∇ hcl) (Ω : Set _) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.contDiff
      (n := (1 : ℕ∞ω))).comp_contDiffOn (hhcl.fderiv_of_isOpen Ω.isOpen (by norm_num))
  have hfd_cont : ∀ j : Fin (n + 1), ContinuousOn
      (fun x ↦ fderiv ℝ (∇ hcl) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) (Ω : Set _) :=
    fun j ↦ ((hgrad_c1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
      continuousOn_const)
  unfold hessianEnergyDensity
  exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
    (hfd_cont j).inner (w.continuous_fluxDeriv_apply.comp_continuousOn
      (hgrad_c1.continuousOn.prodMk (hfd_cont j))))

theorem hessianEnergyDensity_ge (w : RadialEllipticWeight)
    (hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    2 * (1 - w.θLo) * w.μ (‖∇ hcl x‖ ^ 2) *
        ∑ j : Fin (n + 1), ‖fderiv ℝ (∇ hcl) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)‖ ^ 2 ≤
      hessianEnergyDensity w hcl x := by
  rw [hessianEnergyDensity, mul_assoc 2, mul_assoc 2, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
  have h1 := (w.inner_fluxDeriv_bounds (∇ hcl x)
    (fderiv ℝ (∇ hcl) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j))).1
  linarith [show (1 - w.θLo) * (w.μ (‖∇ hcl x‖ ^ 2) *
      ‖fderiv ℝ (∇ hcl) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)‖ ^ 2) =
    (1 - w.θLo) * w.μ (‖∇ hcl x‖ ^ 2) *
      ‖fderiv ℝ (∇ hcl) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)‖ ^ 2 by ring]

theorem hessianEnergyDensity_nonneg (w : RadialEllipticWeight)
    (hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ hessianEnergyDensity w hcl x := by
  refine le_trans ?_ (hessianEnergyDensity_ge w hcl x)
  have h1 : 0 < 1 - w.θLo := w.one_sub_θ_lo_pos
  have h2 : 0 < w.μ (‖∇ hcl x‖ ^ 2) := w.μ_pos (sq_nonneg _)
  have h3 : 0 ≤ ∑ j : Fin (n + 1),
      ‖fderiv ℝ (∇ hcl) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

private lemma memLp_energyIntegrand_of_uniformlyElliptic_zero
    {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (huell : UniformlyEllipticOn (V : Set _) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (V : Set _))) :
    MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤ (volume.restrict (V : Set _)) :=
  memLp_energyIntegrand_of_bounds (mu := volume) (Omega := V) (a := a) (b := 0) (c := 0)
    (beta := 0) (gamma := 0) huell.upper_nonneg ha aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _ hx η ξ ↦ huell.upper_bound hx η ξ)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Each directional derivative `⟪∇ hcl, b j⟫` lies in `W^{1,2}(V)` on any compactly contained
subdomain `V ⊂⊂ Ω` and solves the linearized divergence-form PDE. -/
private lemma exists_partial_sol_on_compact_sub (w : RadialEllipticWeight)
    {Ω V : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hh : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0)
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (j : Fin (n + 1)) :
    ∃ wj : W1p volume V 2,
      W1p.value wj =ᵐ[volume.restrict (V : Set _)]
        (fun x ↦ ⟪∇ hcl x, EuclideanSpace.basisFun (Fin (n + 1)) ℝ j⟫_ℝ) ∧
      (W1p.gradient wj : _ → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (V : Set _)]
        (fun x ↦ fderiv ℝ (∇ hcl) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) ∧
      ∀ v : W1p0 volume V 2,
        energyFormH1 (fun x ↦ w.diffMatrix (∇ hcl x)) 0 0 wj (v : W1p volume V 2) = 0 := by
  set b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := subset_closure.trans hVΩ
  have hgrad_c1 : ContDiffOn ℝ 1 (∇ hcl) (Ω : Set _) := contDiffOn_gradient_of_contDiffOn_two hhcl
  have huj_c1 : ContDiffOn ℝ 1 (fun x ↦ ⟪∇ hcl x, b j⟫_ℝ) (Ω : Set _) :=
    hgrad_c1.inner ℝ contDiffOn_const
  obtain ⟨wj, hwj_val, hwj_grad0⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := V)
      (p := 2) Ω.isOpen huj_c1 hVc subset_closure hVΩ
  have hwj_grad :
      (W1p.gradient wj : _ → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (V : Set _)]
        (fun x ↦ fderiv ℝ (∇ hcl) x (b j)) := by
    filter_upwards [hwj_grad0, ae_restrict_mem V.isOpen.measurableSet] with x hx hxV
    rw [hx, gradient_inner_gradient_eq_fderiv_gradient hhcl (hV_sub hxV) (b j)]
  have ha_meas : AEStronglyMeasurable (fun x ↦ w.diffMatrix (∇ hcl x))
      (volume.restrict (V : Set _)) :=
    w.continuous_diffMatrix.comp_aestronglyMeasurable
      ((hgrad_c1.continuousOn.mono hV_sub).aestronglyMeasurable V.isOpen.measurableSet)
  have hcoeff := memLp_energyIntegrand_of_uniformlyElliptic_zero
    (w.uniformlyEllipticOn_diffMatrix (V : Set _) (∇ hcl)) ha_meas
  have hzero_int : ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ∫ x in (V : Set _), (0 : Lp ℝ 2 (volume.restrict (V : Set _))) x * g x = 0 := fun g ↦ by
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards
      [Lp.coeFn_zero ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
      with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  refine ⟨wj, hwj_val, hwj_grad, fun v ↦ ?_⟩
  have hmain := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff 0 wj).mpr
    (fun φ ↦ by
      rw [hzero_int, energyFormH1_zero_zero_eq_setIntegral]
      let φΩ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hV_sub⟩
      have hφΩ_coe : (φΩ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) = (φ : _ → ℝ) := rfl
      have hzero := integral_inner_fluxDeriv_fderiv_gradient_eq_zero w hhcl hh (b j) φΩ
      rw [hφΩ_coe] at hzero
      have h1 : ∫ x in (V : Set _),
            matrixBilinearForm (w.diffMatrix (∇ hcl x))
              (W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) x) (W1p.gradient wj x) =
          ∫ x in (V : Set _),
            ⟪w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x (b j)), ∇ (φ : _ → ℝ) x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, hwj_grad]
          with x hφx hgx
        rw [W1p.gradient_ofTestFunctionₗ, hφx, hgx, w.matrixBilinearForm_diffMatrix,
          real_inner_comm]
      rw [h1, ← integral_indicator V.isOpen.measurableSet, ← hzero,
        ← integral_indicator Ω.isOpen.measurableSet]
      congr 1; ext x
      by_cases hxV : x ∈ (V : Set _)
      · rw [indicator_of_mem hxV, indicator_of_mem (hV_sub hxV)]
      · rw [indicator_of_notMem hxV]
        by_cases hxΩ : x ∈ (Ω : Set _)
        · rw [indicator_of_mem hxΩ]
          have hxts : x ∉ tsupport (φ : _ → ℝ) := fun h ↦ hxV (φ.tsupport_subset h)
          have hgrad0 : ∇ (φ : _ → ℝ) x = 0 := by
            rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hxts, map_zero]
          rw [hgrad0, inner_zero_right]
        · rw [indicator_of_notMem hxΩ]) v
  rw [hmain, hzero_int]

/-- Test-function step for `exists_energy_sol_eq_neg_hessian`: for every `φ ∈ 𝓓(V, ℝ)`,
`energyFormH1 (w.normDiffMatrix ∘ ∇ hcl) 0 0 uW (ofTestFunctionₗ φ) = -∫_V hessianDensity * φ`. -/
private lemma energyFormH1_two_energy_testFunction (w : RadialEllipticWeight)
    {Ω V : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hh : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0)
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {uW : W1p volume V 2}
    (huW_grad :
      (W1p.gradient uW : _ → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (V : Set _)]
        ∇ (fun x ↦ 2 * w.energy (∇ hcl x)))
    (φ : 𝓓(V, ℝ)) :
    energyFormH1 (fun x ↦ w.normDiffMatrix (∇ hcl x)) 0 0 uW
        (W1p.ofTestFunctionₗ volume V 2 φ) =
      ∫ x in (V : Set _), (-hessianEnergyDensity w hcl x) * (φ : _ → ℝ) x := by
  set b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := subset_closure.trans hVΩ
  have hgrad_c1 : ContDiffOn ℝ 1 (∇ hcl) (Ω : Set _) := contDiffOn_gradient_of_contDiffOn_two hhcl
  have hfd_c : ∀ j : Fin (n + 1), ContinuousOn (fun x ↦ fderiv ℝ (∇ hcl) x (b j)) (Ω : Set _) :=
    fun j ↦ (ContinuousLinearMap.apply ℝ _ (b j)).continuous.comp_continuousOn
      (hgrad_c1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  have hφg : Continuous (∇ (φ : _ → ℝ)) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
  have hint1 : ∀ j : Fin (n + 1), IntegrableOn (fun x ↦ ⟪∇ hcl x, b j⟫_ℝ *
      ⟪∇ (φ : _ → ℝ) x, w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x (b j))⟫_ℝ)
      (V : Set _) volume := fun j ↦ by
    have hc : ContinuousOn (fun x ↦ ⟪∇ hcl x, b j⟫_ℝ *
        ⟪∇ (φ : _ → ℝ) x, w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x (b j))⟫_ℝ) (Ω : Set _) :=
      (hgrad_c1.continuousOn.inner continuousOn_const).mul
        (hφg.continuousOn.inner (w.continuous_fluxDeriv_apply.comp_continuousOn
          (hgrad_c1.continuousOn.prodMk (hfd_c j))))
    exact ((hc.mono hVΩ).integrableOn_compact hVc).mono_set subset_closure
  have hint2 : ∀ j : Fin (n + 1), IntegrableOn (fun x ↦ (φ : _ → ℝ) x *
      ⟪fderiv ℝ (∇ hcl) x (b j), w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x (b j))⟫_ℝ)
      (V : Set _) volume := fun j ↦ by
    have hc : ContinuousOn (fun x ↦ (φ : _ → ℝ) x *
        ⟪fderiv ℝ (∇ hcl) x (b j), w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x (b j))⟫_ℝ)
        (Ω : Set _) :=
      φ.continuous.continuousOn.mul
        ((hfd_c j).inner (w.continuous_fluxDeriv_apply.comp_continuousOn
          (hgrad_c1.continuousOn.prodMk (hfd_c j))))
    exact ((hc.mono hVΩ).integrableOn_compact hVc).mono_set subset_closure
  have hterm_j : ∀ j : Fin (n + 1),
      ∫ x in (V : Set _),
          ⟪∇ hcl x, b j⟫_ℝ *
            ⟪∇ (φ : _ → ℝ) x, w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x (b j))⟫_ℝ =
        -∫ x in (V : Set _),
          (φ : _ → ℝ) x *
            ⟪fderiv ℝ (∇ hcl) x (b j), w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x (b j))⟫_ℝ := by
    intro j
    obtain ⟨wj, _, hwj_grad, hwj_sol⟩ :=
      exists_partial_sol_on_compact_sub w hhcl hh hVc hVΩ j
    have hgj_c1 : ContDiffOn ℝ 1 (fun x ↦ ⟪∇ hcl x, b j⟫_ℝ * (φ : _ → ℝ) x) (Ω : Set _) :=
      (hgrad_c1.inner ℝ contDiffOn_const).mul
        ((φ.contDiff.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by decide)).contDiffOn)
    obtain ⟨vj, hvj_val, hvj_grad⟩ :=
      W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := V)
        (p := 2) Ω.isOpen hgj_c1 hVc subset_closure hVΩ
    have hvj_mem : vj ∈ w1p0Submodule volume V 2 := by
      refine W1p.mem_w1p0Submodule_of_isCompact (by norm_num) φ.hasCompactSupport
        φ.tsupport_subset ?_
      filter_upwards [hvj_val] with x hx hxts
      rw [hx, image_eq_zero_of_notMem_tsupport hxts, mul_zero]
    have hzero := hwj_sol ⟨vj, hvj_mem⟩
    rw [energyFormH1_zero_zero_eq_setIntegral] at hzero
    have hprod_grad : ∀ x ∈ (V : Set _),
        ∇ (fun y ↦ ⟪∇ hcl y, b j⟫_ℝ * (φ : _ → ℝ) y) x =
          ⟪∇ hcl x, b j⟫_ℝ • ∇ (φ : _ → ℝ) x +
            (φ : _ → ℝ) x • fderiv ℝ (∇ hcl) x (b j) := fun x hxV ↦ by
      have hxΩ : x ∈ (Ω : Set _) := hV_sub hxV
      have hd1 : HasFDerivAt (fun y ↦ ⟪∇ hcl y, b j⟫_ℝ)
          (innerSL ℝ (fderiv ℝ (∇ hcl) x (b j))) x := by
        have hdi : DifferentiableAt ℝ (fun y ↦ ⟪∇ hcl y, b j⟫_ℝ) x :=
          ((hgrad_c1.inner ℝ contDiffOn_const).differentiableOn one_ne_zero x hxΩ)
            |>.differentiableAt (Ω.isOpen.mem_nhds hxΩ)
        rw [← gradient_inner_gradient_eq_fderiv_gradient hhcl hxΩ (b j)]
        exact hasFDerivAt_innerSL_gradient hdi
      have hd2 : HasFDerivAt (φ : _ → ℝ) (innerSL ℝ (∇ (φ : _ → ℝ) x)) x :=
        hasFDerivAt_innerSL_gradient (φ.contDiff.differentiable (by simp) x)
      have hmul : HasFDerivAt (fun y ↦ ⟪∇ hcl y, b j⟫_ℝ * (φ : _ → ℝ) y)
          (innerSL ℝ (⟪∇ hcl x, b j⟫_ℝ • ∇ (φ : _ → ℝ) x +
            (φ : _ → ℝ) x • fderiv ℝ (∇ hcl) x (b j))) x := by
        convert hd1.mul hd2 using 1
        ext v
        simp only [innerSL_apply_apply, FunLike.coe_add, Pi.add_apply,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inner_add_left,
          real_inner_smul_left]
      exact gradient_eq_of_hasFDerivAt_innerSL hmul
    have hsplit : ∫ x in (V : Set _),
          matrixBilinearForm (w.diffMatrix (∇ hcl x))
            (W1p.gradient vj x) (W1p.gradient wj x) =
        (∫ x in (V : Set _),
          ⟪∇ hcl x, b j⟫_ℝ *
            ⟪∇ (φ : _ → ℝ) x, w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x (b j))⟫_ℝ) +
        ∫ x in (V : Set _),
          (φ : _ → ℝ) x *
            ⟪fderiv ℝ (∇ hcl) x (b j), w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x (b j))⟫_ℝ := by
      rw [← integral_add (hint1 j) (hint2 j)]
      refine integral_congr_ae ?_
      filter_upwards [hvj_grad, hwj_grad, ae_restrict_mem V.isOpen.measurableSet]
        with x hgv hgw hxV
      rw [hgv, hgw, hprod_grad x hxV, w.matrixBilinearForm_diffMatrix, inner_add_left,
        real_inner_smul_left, real_inner_smul_left]
    linarith
  rw [energyFormH1_zero_zero_eq_setIntegral]
  have hlhs : ∫ x in (V : Set _),
        matrixBilinearForm (w.normDiffMatrix (∇ hcl x))
          (W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) x) (W1p.gradient uW x) =
      2 * ∑ j : Fin (n + 1),
        ∫ x in (V : Set _), ⟪∇ hcl x, b j⟫_ℝ *
          ⟪∇ (φ : _ → ℝ) x, w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x (b j))⟫_ℝ := by
    rw [← integral_finsetSum _ fun j _ ↦ hint1 j, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, huW_grad,
      ae_restrict_mem V.isOpen.measurableSet] with x hφx hgx hxV
    rw [W1p.gradient_ofTestFunctionₗ, hφx, hgx, gradient_two_energy_eq w hhcl (hV_sub hxV),
      w.matrixBilinearForm_normDiffMatrix, map_smul, real_inner_smul_right, map_sum, inner_sum]
    have hμ_ne : w.μ (‖∇ hcl x‖ ^ 2) ≠ 0 := (w.μ_pos (sq_nonneg _)).ne'
    rw [← mul_assoc, inv_mul_eq_div, mul_div_cancel_right₀ (2 : ℝ) hμ_ne]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_right]
  have hrhs : ∫ x in (V : Set _), (-hessianEnergyDensity w hcl x) * (φ : _ → ℝ) x =
      2 * ∑ j : Fin (n + 1),
        -∫ x in (V : Set _), (φ : _ → ℝ) x *
          ⟪fderiv ℝ (∇ hcl) x (b j), w.fluxDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x (b j))⟫_ℝ := by
    rw [Finset.sum_neg_distrib, mul_neg, ← integral_finsetSum _ fun j _ ↦ hint2 j,
      ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [hessianEnergyDensity]
    rw [neg_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, hrhs]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hterm_j j

theorem contDiffOn_two_energy (w : RadialEllipticWeight)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ContDiffOn ℝ 1 (fun x ↦ 2 * w.energy (∇ hcl x)) (Ω : Set _) := by
  have he_c1 : ContDiff ℝ 1 (w.energy : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
    contDiff_one_iff_fderiv.mpr ⟨fun ξ ↦ (w.hasFDerivAt_energy ξ).differentiableAt, by
      have heq : fderiv ℝ (w.energy : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =
          fun ξ ↦ innerSL ℝ (w.flux ξ) := funext fun ξ ↦ (w.hasFDerivAt_energy ξ).fderiv
      rw [heq]
      exact (innerSL ℝ).continuous.comp w.contDiff_flux.continuous⟩
  exact contDiffOn_const.mul
    (he_c1.contDiffOn.comp (contDiffOn_gradient_of_contDiffOn_two hhcl) (mapsTo_univ _ _))

private lemma exists_lp_neg_hessianEnergyDensity (w : RadialEllipticWeight)
    {Ω V : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ fH : Lp ℝ 2 (volume.restrict (V : Set _)),
      (fH : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] (fun x ↦ -hessianEnergyDensity w hcl x) := by
  have hgrad_c1 : ContDiffOn ℝ 1 (∇ hcl) (Ω : Set _) := contDiffOn_gradient_of_contDiffOn_two hhcl
  have hfd_cont : ∀ j, ContinuousOn
      (fun x ↦ fderiv ℝ (∇ hcl) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) (Ω : Set _) :=
    fun j ↦ (ContinuousLinearMap.apply ℝ _ _).continuous.comp_continuousOn
      (hgrad_c1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  have hpos : ContinuousOn (fun x ↦ hessianEnergyDensity w hcl x) (Ω : Set _) := by
    unfold hessianEnergyDensity
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
      (hfd_cont j).inner (w.continuous_fluxDeriv_apply.comp_continuousOn
        (hgrad_c1.continuousOn.prodMk (hfd_cont j))))
  have hH_memLp : MemLp (fun x ↦ -hessianEnergyDensity w hcl x) 2
      (volume.restrict (V : Set _)) :=
    (hpos.neg.mono hVΩ).memLp_restrict_of_subset_isCompact hVc V.isOpen.measurableSet
      subset_closure 2
  exact ⟨hH_memLp.toLp _, hH_memLp.coeFn_toLp⟩

/-- Exact weak PDE identity for the radial energy `W(x) = 2 * w.energy (∇ hcl x)` on any compactly
contained open subset `V ⊂⊂ Ω`:
`energyFormH1 (w.normDiffMatrix ∘ ∇ hcl) 0 0 uW v = -∫_V hessianEnergyDensity w hcl * v`
for EVERY `v ∈ W^{1,2}_0(V)`. -/
theorem exists_energy_sol_eq_neg_hessian (w : RadialEllipticWeight)
    {Ω V : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hh : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0)
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ uW : W1p volume V 2,
      W1p.value uW =ᵐ[volume.restrict (V : Set _)] (fun x ↦ 2 * w.energy (∇ hcl x)) ∧
      (W1p.gradient uW : _ → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (V : Set _)]
        ∇ (fun x ↦ 2 * w.energy (∇ hcl x)) ∧
      ∀ v : W1p0 volume V 2,
        energyFormH1 (fun x ↦ w.normDiffMatrix (∇ hcl x)) 0 0 uW (v : W1p volume V 2) =
          -∫ x in (V : Set _),
            hessianEnergyDensity w hcl x * W1p.value (v : W1p volume V 2) x := by
  rcases W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := V)
      (p := 2) Ω.isOpen (contDiffOn_two_energy w hhcl) hVc subset_closure hVΩ with
    ⟨uW, huW_val, huW_grad⟩
  rcases exists_lp_neg_hessianEnergyDensity w hhcl hVc hVΩ with ⟨fH, hfH⟩
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := subset_closure.trans hVΩ
  have haW_meas : AEStronglyMeasurable (fun x ↦ w.normDiffMatrix (∇ hcl x))
      (volume.restrict (V : Set _)) :=
    w.continuous_normDiffMatrix.comp_aestronglyMeasurable
      (((contDiffOn_gradient_of_contDiffOn_two hhcl).continuousOn.mono hV_sub).aestronglyMeasurable
        V.isOpen.measurableSet)
  have hcoeffW := memLp_energyIntegrand_of_uniformlyElliptic_zero
    (w.uniformlyEllipticOn_normDiffMatrix (V : Set _) (∇ hcl)) haW_meas
  have hmain := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeffW fH uW).mpr
    fun φ ↦ (energyFormH1_two_energy_testFunction w hhcl hh hVc hVΩ huW_grad φ).trans
      (integral_congr_ae (hfH.mono fun x hx ↦ congrArg (· * (φ : _ → ℝ) x) hx.symm))
  refine ⟨uW, huW_val, huW_grad, fun v ↦ (hmain v).trans ?_⟩
  exact (integral_congr_ae (hfH.mono fun x hx ↦
    (congrArg (· * W1p.value (v : W1p volume V 2) x) hx).trans (neg_mul _ _))).trans
    (integral_neg _)

end DifferentiatedPDE

/-! ### 3. Scale-Invariant Moser Gradient Bound (E1) and Case A Supremum Decay -/

section MoserAndCaseA

variable {n : ℕ}

/-- A continuous function on an open set bounded almost everywhere by `c` is bounded everywhere on
that open set by `c`. -/
private lemma le_of_ae_le_on_open {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : ContinuousOn f U) {c : ℝ}
    (hae : ∀ᵐ x ∂volume.restrict U, f x ≤ c) : ∀ x ∈ U, f x ≤ c := by
  intro x hx
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {y ∈ U | c < f y} := hf.isOpen_inter_preimage hU isOpen_Ioi
  have hpos : 0 < volume {y ∈ U | c < f y} := hopen.measure_pos volume ⟨x, hx, hlt⟩
  have hzero : volume {y | y ∈ U ∧ ¬ f y ≤ c} = 0 := by
    simpa [ae_restrict_iff' hU.measurableSet, ae_iff] using hae
  have hsub : {y ∈ U | c < f y} ⊆ {y | y ∈ U ∧ ¬ f y ≤ c} := fun y hy ↦ ⟨hy.1, not_le.mpr hy.2⟩
  exact hpos.ne' (measure_mono_null hsub hzero)

theorem volume_real_ball_eq (y : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R) :
    volume.real (ball y R) =
      R ^ (n + 1) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  rw [Measure.real, Measure.real, Measure.addHaar_ball_of_pos volume y hR,
    finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le _)]

private lemma volume_real_unitBall_pos :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
    measure_ball_lt_top.ne

theorem uniformlyEllipticOn_normDiffMatrix_of_le (w : RadialEllipticWeight)
    {θLo θHi : ℝ} (hθLo : θLo < 1) (hwLo : w.θLo ≤ θLo) (hwHi : w.θHi ≤ θHi)
    (s : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) :
    UniformlyEllipticOn s (fun x ↦ w.normDiffMatrix (g x)) (1 - θLo) (1 + θHi) := by
  have h := w.uniformlyEllipticOn_normDiffMatrix s g
  rw [uniformlyEllipticOn_iff] at h ⊢
  refine ⟨by linarith, by linarith [w.hθ_lo_nonneg, w.hθ_hi_nonneg],
    fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans ((h.2.2 hx).1 ξ)
  · have hnn : 0 ≤ ‖η‖ * ‖ξ‖ := by positivity
    have hup := (h.2.2 hx).2 η ξ
    nlinarith

theorem energy_mono_of_norm_le (w : RadialEllipticWeight)
    {E : Type*} [NormedAddCommGroup E] {ξ : E} {M : ℝ} (hM : 0 ≤ M) (hξ : ‖ξ‖ ≤ M) :
    w.energy ξ ≤ w.energy M := by
  rw [w.energy_def, w.energy_def, Real.norm_of_nonneg hM]
  have hsq : ‖ξ‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg ξ]
  have hint1 : IntervalIntegrable w.μ volume 0 (‖ξ‖ ^ 2) :=
    (w.continuousOn_μ_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (sq_nonneg _)
  have hint2 : IntervalIntegrable w.μ volume (‖ξ‖ ^ 2) (M ^ 2) :=
    (w.continuousOn_μ_Ici.mono fun s (hs : s ∈ Icc (‖ξ‖ ^ 2) (M ^ 2)) ↦
      (sq_nonneg ‖ξ‖).trans hs.1).intervalIntegrable_of_Icc hsq
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hnn : 0 ≤ ∫ s in (‖ξ‖ ^ 2)..(M ^ 2), w.μ s :=
    intervalIntegral.integral_nonneg hsq fun s hs ↦ w.μ_nonneg ((sq_nonneg ‖ξ‖).trans hs.1)
  linarith

/-- **Moser gradient bound (E1) on compactly contained balls.**
For any `C²` solution `hcl` of `-div (w.flux (∇ hcl)) = 0` on `Ω` and `closedBall y R ⊆ Ω`,
`w.energy (∇ hcl x) ≤ C(n, θLo, θHi) * ⨍_{ball y R} w.energy (∇ hcl)` on `ball y (R / 2)`. -/
theorem exists_energy_grad_le_setAverage_energy_closedBall
    {θLo θHi : ℝ} (hθLo : θLo < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : RadialEllipticWeight),
      w.θLo ≤ θLo → w.θHi ≤ θHi →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {y : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
      ContDiffOn ℝ 2 hcl (Ω : Set _) →
      (∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set _), ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0) →
      0 < R → closedBall y R ⊆ (Ω : Set _) →
      ∀ x ∈ ball y (R / 2),
        w.energy (∇ hcl x) ≤ C * ⨍ z in ball y R, w.energy (∇ hcl z) := by
  obtain ⟨D, hD, hbound⟩ :=
    exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow (ι := Fin (n + 1)) (mu := volume)
      (lam := 1 - θLo) (Lam := 1 + θHi) (p := 1) zero_lt_one one_le_two
  let v1 := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hv1 : 0 < v1 := volume_real_unitBall_pos
  refine ⟨D * v1, mul_pos hD hv1, fun w hwLo hwHi {Ω hcl y R} hhcl hh hR hRΩ ↦ ?_⟩
  let V : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball y R, isOpen_ball⟩
  have hcl_sub : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closedBall y R :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (isCompact_closedBall y R).of_isClosed_subset isClosed_closure hcl_sub
  have hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := hcl_sub.trans hRΩ
  obtain ⟨uW, huW_val, _, huW_eq⟩ := exists_energy_sol_eq_neg_hessian w hhcl hh hVc hVΩ
  have huell := uniformlyEllipticOn_normDiffMatrix_of_le w hθLo hwLo hwHi (V : Set _) (∇ hcl)
  have hgrad_c1 := contDiffOn_gradient_of_contDiffOn_two hhcl
  have haW : AEStronglyMeasurable (fun x ↦ w.normDiffMatrix (∇ hcl x))
      (volume.restrict (V : Set _)) :=
    w.continuous_normDiffMatrix.comp_aestronglyMeasurable
      ((hgrad_c1.continuousOn.mono (subset_closure.trans hVΩ)).aestronglyMeasurable
        V.isOpen.measurableSet)
  have hsub : ∀ v : W1p0 volume V 2,
      (∀ᵐ x ∂volume.restrict (V : Set _), 0 ≤ W1p.value (v : W1p volume V 2) x) →
        energyFormH1 (fun x ↦ w.normDiffMatrix (∇ hcl x)) 0 0 uW (v : W1p volume V 2) ≤ 0 := by
    intro v hv
    rw [huW_eq v, neg_nonpos]
    refine integral_nonneg_of_ae (hv.mono fun x hx ↦ ?_)
    exact mul_nonneg (hessianEnergyDensity_nonneg w hcl x) hx
  have hae0 := hbound (Omega := V) (k := 0) huell haW hsub Subset.rfl
  have hhalf_sub : ball y (R / 2) ⊆ (V : Set _) := ball_subset_ball (by linarith)
  have hint_eq : ∫ z in ball y R, max (W1p.value uW z - 0) 0 ^ (1 : ℝ) =
      2 * ∫ z in ball y R, w.energy (∇ hcl z) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (huW_val.mono fun z hz ↦ ?_)
    dsimp only
    rw [hz, sub_zero, Real.rpow_one, max_eq_left (mul_nonneg (by norm_num) (w.energy_nonneg _))]
  have hae : ∀ᵐ x ∂volume.restrict (ball y (R / 2)),
      w.energy (∇ hcl x) ≤ D * v1 * ⨍ z in ball y R, w.energy (∇ hcl z) := by
    have hval_half : W1p.value uW =ᵐ[volume.restrict (ball y (R / 2))]
        fun x ↦ 2 * w.energy (∇ hcl x) :=
      ae_restrict_of_ae_restrict_of_subset hhalf_sub huW_val
    filter_upwards [hae0, hval_half] with x hx hxv
    rw [hxv, zero_add, hint_eq, inv_one, Real.rpow_one, div_one, Fintype.card_fin,
      Real.rpow_neg hR.le, Real.rpow_natCast] at hx
    have havg : ∫ z in ball y R, w.energy (∇ hcl z) =
        volume.real (ball y R) * ⨍ z in ball y R, w.energy (∇ hcl z) := by
      have hpos : 0 < volume.real (ball y R) := by rw [volume_real_ball_eq y hR]; positivity
      rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hpos.ne']
    rw [havg, volume_real_ball_eq y hR] at hx
    have hRn : R ^ (n + 1) ≠ 0 := (pow_pos hR (n + 1)).ne'
    have hsimp : D * (R ^ (n + 1))⁻¹ * (2 * (R ^ (n + 1) * v1 *
        ⨍ z in ball y R, w.energy (∇ hcl z))) =
        2 * (D * v1 * ⨍ z in ball y R, w.energy (∇ hcl z)) := by
      field_simp [hRn]
    linarith
  have hcont : ContinuousOn (fun x ↦ w.energy (∇ hcl x)) (ball y (R / 2)) := by
    have hsub_Ω : ball y (R / 2) ⊆ (Ω : Set _) := hhalf_sub.trans (ball_subset_closedBall.trans hRΩ)
    have h2c : ContinuousOn (fun x ↦ 2 * w.energy (∇ hcl x)) (ball y (R / 2)) :=
      (contDiffOn_two_energy w hhcl).continuousOn.mono hsub_Ω
    have heq : (fun x ↦ w.energy (∇ hcl x)) = fun x ↦ (2 : ℝ)⁻¹ * (2 * w.energy (∇ hcl x)) := by
      ext x; ring
    rw [heq]
    exact continuousOn_const.mul h2c
  exact le_of_ae_le_on_open isOpen_ball hcont hae

/-- **Moser gradient bound (E1) on open balls.**
Same constant `C(n, θLo, θHi)` as on compactly contained balls, assuming only `ball y R ⊆ Ω` and
integrability of `w.energy (∇ hcl)` on `ball y R`. -/
theorem exists_energy_grad_le_setAverage_energy
    {θLo θHi : ℝ} (hθLo : θLo < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : RadialEllipticWeight),
      w.θLo ≤ θLo → w.θHi ≤ θHi →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {y : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ},
      ContDiffOn ℝ 2 hcl (Ω : Set _) →
      (∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set _), ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0) →
      0 < R → ball y R ⊆ (Ω : Set _) →
      IntegrableOn (fun z ↦ w.energy (∇ hcl z)) (ball y R) volume →
      ∀ x ∈ ball y (R / 2),
        w.energy (∇ hcl x) ≤ C * ⨍ z in ball y R, w.energy (∇ hcl z) := by
  obtain ⟨C, hC, hcl_bd⟩ :=
    exists_energy_grad_le_setAverage_energy_closedBall (n := n) (θHi := θHi) hθLo
  refine ⟨C, hC, fun w hwLo hwHi {Ω hcl y R} hhcl hh hR hRΩ hint x hx ↦ ?_⟩
  set A := C * ⨍ z in ball y R, w.energy (∇ hcl z)
  have hA_nn : 0 ≤ A := by
    refine mul_nonneg hC.le ?_
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg isOpen_ball.measurableSet fun z _ ↦ w.energy_nonneg _)
  have hstep : ∀ ε : ℝ, 0 < ε → w.energy (∇ hcl x) ≤ (1 + ε) * A := by
    intro ε hε
    have hd : dist x y < R / 2 := mem_ball.mp hx
    set t := (1 + ε) ^ (((n + 1 : ℕ) : ℝ)⁻¹)
    have ht1 : 1 < t := Real.one_lt_rpow (by linarith) (by positivity)
    set r := max ((2 * dist x y + R) / 2) (R / t)
    have hr_pos : 0 < r := lt_of_lt_of_le (div_pos hR (zero_lt_one.trans ht1)) (le_max_right _ _)
    have hr_lt : r < R := max_lt (by linarith) (div_lt_self hR ht1)
    have hxr : x ∈ ball y (r / 2) := by
      rw [mem_ball]
      have : (2 * dist x y + R) / 2 ≤ r := le_max_left _ _
      linarith
    have hcl_sub : closedBall y r ⊆ (Ω : Set _) := (closedBall_subset_ball hr_lt).trans hRΩ
    have hbr := hcl_bd w hwLo hwHi hhcl hh hr_pos hcl_sub x hxr
    have hratio : (R / r) ^ (n + 1) ≤ 1 + ε := by
      have hRr : R / r ≤ t := by
        rw [div_le_iff₀ hr_pos]
        have h1 : R / t ≤ r := le_max_right _ _
        have := mul_le_mul_of_nonneg_left h1 (zero_lt_one.trans ht1).le
        rwa [mul_div_cancel₀ _ (zero_lt_one.trans ht1).ne'] at this
      calc (R / r) ^ (n + 1) ≤ t ^ (n + 1) :=
            pow_le_pow_left₀ (div_nonneg hR.le hr_pos.le) hRr _
        _ = ((1 + ε) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ^ ((n + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
        _ = 1 + ε := Real.rpow_inv_rpow (by linarith) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have havg_le : ⨍ z in ball y r, w.energy (∇ hcl z) ≤
        (R / r) ^ (n + 1) * ⨍ z in ball y R, w.energy (∇ hcl z) := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
        volume_real_ball_eq y hr_pos, volume_real_ball_eq y hR]
      have hint_le : ∫ z in ball y r, w.energy (∇ hcl z) ≤
          ∫ z in ball y R, w.energy (∇ hcl z) :=
        setIntegral_mono_set hint (Eventually.of_forall fun z ↦ w.energy_nonneg _)
          (Eventually.of_forall (ball_subset_ball hr_lt.le))
      have hv1 : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
        volume_real_unitBall_pos
      have hpow_r : 0 < r ^ (n + 1) := pow_pos hr_pos _
      have hpow_R : 0 < R ^ (n + 1) := pow_pos hR _
      have heq : (r ^ (n + 1) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹ =
          (R / r) ^ (n + 1) *
            (R ^ (n + 1) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹ := by
        rw [div_pow]; field_simp [hpow_r.ne', hpow_R.ne', hv1.ne']
      rw [heq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hint_le (by positivity)) (by positivity)
    calc w.energy (∇ hcl x)
        ≤ C * ⨍ z in ball y r, w.energy (∇ hcl z) := hbr
      _ ≤ C * ((R / r) ^ (n + 1) * ⨍ z in ball y R, w.energy (∇ hcl z)) :=
          mul_le_mul_of_nonneg_left havg_le hC.le
      _ = (R / r) ^ (n + 1) * A := by ring
      _ ≤ (1 + ε) * A := mul_le_mul_of_nonneg_right hratio hA_nn
  by_contra hlt
  push Not at hlt
  set ε := (w.energy (∇ hcl x) - A) / (2 * (A + 1))
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have hle := hstep ε hε
  have hεA : ε * A < (w.energy (∇ hcl x) - A) / 2 := by
    have : ε * (A + 1) = (w.energy (∇ hcl x) - A) / 2 := by
      simp only [ε]; field_simp [show A + 1 ≠ 0 by linarith]
    nlinarith
  linarith

/-- Converting energy decay `2 * w.energy ξ ≤ (1 - γW) * (2 * w.energy M)` (with `‖ξ‖ ≤ M`)
into norm decay `‖ξ‖ ≤ (1 - γ) * M` with a scale-invariant `γ > 0`. -/
private lemma norm_le_one_sub_of_energy_le (w : RadialEllipticWeight)
    {θLo θHi γW : ℝ} (hwLo : w.θLo ≤ θLo) (hwHi : w.θHi ≤ θHi) (hγW : 0 < γW)
    {E : Type*} [NormedAddCommGroup E] {ξ : E} {M : ℝ} (hM : 0 < M) (hξM : ‖ξ‖ ≤ M)
    (hE : 2 * w.energy ξ ≤ (1 - γW) * (2 * w.energy M)) :
    ‖ξ‖ ≤ (1 - min (1 / 2) (γW / (4 * 2 ^ θLo * 2 ^ (θHi / 2)))) * M := by
  set γ := min (1 / 2) (γW / (4 * 2 ^ θLo * 2 ^ (θHi / 2)))
  by_contra hgt
  push Not at hgt
  have hγ_half : γ ≤ 1 / 2 := min_le_left _ _
  have hξ_low : M / 2 < ‖ξ‖ := by nlinarith
  have hsq_pos : 0 < ‖ξ‖ ^ 2 := by nlinarith
  have hsq_le : ‖ξ‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg ξ]
  have hint1 : IntervalIntegrable w.μ volume 0 (‖ξ‖ ^ 2) :=
    (w.continuousOn_μ_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (sq_nonneg _)
  have hint2 : IntervalIntegrable w.μ volume (‖ξ‖ ^ 2) (M ^ 2) :=
    (w.continuousOn_μ_Ici.mono fun s (hs : s ∈ Icc (‖ξ‖ ^ 2) (M ^ 2)) ↦
      (sq_nonneg ‖ξ‖).trans hs.1).intervalIntegrable_of_Icc hsq_le
  have hdiff : 2 * w.energy M - 2 * w.energy ξ = ∫ s in (‖ξ‖ ^ 2)..(M ^ 2), w.μ s := by
    rw [w.energy_def, w.energy_def, Real.norm_of_nonneg hM.le]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    linarith
  have hμ_up : ∀ s ∈ Icc (‖ξ‖ ^ 2) (M ^ 2), w.μ s ≤ 2 ^ θLo * w.μ (M ^ 2) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hsq_pos hs.1
    have hratio := (w.μ_ratio_bounds hs_pos hs.2).1
    have hMs_le : M ^ 2 / s ≤ 4 := by
      rw [div_le_iff₀ hs_pos]
      have : M ^ 2 / 4 < ‖ξ‖ ^ 2 := by nlinarith
      linarith [hs.1]
    have hpow_le : (M ^ 2 / s) ^ (w.θLo / 2) ≤ 2 ^ θLo := by
      calc (M ^ 2 / s) ^ (w.θLo / 2)
          ≤ (4 : ℝ) ^ (w.θLo / 2) :=
            Real.rpow_le_rpow (by positivity) hMs_le (by linarith [w.hθ_lo_nonneg])
        _ ≤ (4 : ℝ) ^ (θLo / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = ((2 : ℝ) ^ (2 : ℝ)) ^ (θLo / 2) := by norm_num
        _ = (2 : ℝ) ^ θLo := by rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hinv : (M ^ 2 / s) ^ (w.θLo / 2) * (s / M ^ 2) ^ (w.θLo / 2) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show M ^ 2 / s * (s / M ^ 2) = 1 by field_simp [hs_pos.ne', (sq_pos_of_pos hM).ne'],
        Real.one_rpow]
    have hmul := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ (M ^ 2 / s) ^ (w.θLo / 2))
    rw [← mul_assoc, hinv, one_mul] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right hpow_le (w.μ_nonneg (sq_nonneg M)))
  have hint_le : ∫ s in (‖ξ‖ ^ 2)..(M ^ 2), w.μ s ≤
      2 ^ θLo * w.μ (M ^ 2) * (M ^ 2 - ‖ξ‖ ^ 2) := by
    calc ∫ s in (‖ξ‖ ^ 2)..(M ^ 2), w.μ s
        ≤ ∫ _ in (‖ξ‖ ^ 2)..(M ^ 2), 2 ^ θLo * w.μ (M ^ 2) :=
          intervalIntegral.integral_mono_on hsq_le hint2 intervalIntegrable_const hμ_up
      _ = 2 ^ θLo * w.μ (M ^ 2) * (M ^ 2 - ‖ξ‖ ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hsq_diff : M ^ 2 - ‖ξ‖ ^ 2 < 2 * γ * M ^ 2 := by nlinarith [norm_nonneg ξ]
  have hμM : w.μ (M ^ 2) * M ^ 2 ≤ 2 * 2 ^ (θHi / 2) * (2 * w.energy M) := by
    have h1 := w.μ_mul_le_energy_scalar (sq_nonneg M)
    have h2 : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(M ^ 2), w.μ t = w.energy M := by
      rw [w.energy_def, Real.norm_of_nonneg hM.le]
    rw [h2] at h1
    have hpow : (2 : ℝ) ^ (w.θHi / 2) ≤ (2 : ℝ) ^ (θHi / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    nlinarith [w.energy_nonneg M]
  have hEM_pos : 0 < 2 * w.energy M := by
    have hb := (w.energy_bounds M).1
    rw [Real.norm_of_nonneg hM.le] at hb
    have := w.hc_lo
    nlinarith [sq_pos_of_pos hM]
  have hγ_le : γ ≤ γW / (4 * 2 ^ θLo * 2 ^ (θHi / 2)) := min_le_right _ _
  have hprod : 4 * 2 ^ θLo * 2 ^ (θHi / 2) * γ ≤ γW := by
    have hpos : 0 < 4 * (2 : ℝ) ^ θLo * (2 : ℝ) ^ (θHi / 2) := by positivity
    exact (mul_le_mul_of_nonneg_left hγ_le hpos.le).trans_eq (mul_div_cancel₀ _ hpos.ne')
  have hlt1 : 2 ^ θLo * w.μ (M ^ 2) * (M ^ 2 - ‖ξ‖ ^ 2) <
      2 ^ θLo * w.μ (M ^ 2) * (2 * γ * M ^ 2) :=
    mul_lt_mul_of_pos_left hsq_diff (mul_pos (by positivity) (w.μ_pos (sq_nonneg M)))
  have hle2 : 2 ^ θLo * w.μ (M ^ 2) * (2 * γ * M ^ 2) ≤
      4 * 2 ^ θLo * 2 ^ (θHi / 2) * γ * (2 * w.energy M) := by
    have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
    calc 2 ^ θLo * w.μ (M ^ 2) * (2 * γ * M ^ 2)
        = (2 * 2 ^ θLo * γ) * (w.μ (M ^ 2) * M ^ 2) := by ring
      _ ≤ (2 * 2 ^ θLo * γ) * (2 * 2 ^ (θHi / 2) * (2 * w.energy M)) :=
          mul_le_mul_of_nonneg_left hμM (by positivity)
      _ = 4 * 2 ^ θLo * 2 ^ (θHi / 2) * γ * (2 * w.energy M) := by ring
  have hle3 : 4 * 2 ^ θLo * 2 ^ (θHi / 2) * γ * (2 * w.energy M) ≤ γW * (2 * w.energy M) :=
    mul_le_mul_of_nonneg_right hprod hEM_pos.le
  linarith

private lemma exists_nat_sqrt_decay_le_half {D2 v1 Cls : ℝ} (hD2 : 0 < D2) (hv1 : 0 < v1)
    (hCls : 0 < Cls) :
    ∃ j : ℕ, 0 < (j : ℝ) ∧ D2 * Real.sqrt v1 * Real.sqrt (Cls / Real.sqrt j) ≤ 1 / 2 := by
  refine ⟨Nat.ceil ((4 * D2 ^ 2 * v1 * Cls) ^ 2) + 1, by positivity, ?_⟩
  set j : ℕ := Nat.ceil ((4 * D2 ^ 2 * v1 * Cls) ^ 2) + 1
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hj_gt : (4 * D2 ^ 2 * v1 * Cls) ^ 2 < (j : ℝ) := by
    have h1 : (4 * D2 ^ 2 * v1 * Cls) ^ 2 ≤ (Nat.ceil ((4 * D2 ^ 2 * v1 * Cls) ^ 2) : ℝ) :=
      Nat.le_ceil _
    push_cast [j]; linarith
  have hsqj : 4 * D2 ^ 2 * v1 * Cls < Real.sqrt j := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * D2 ^ 2 * v1 * Cls)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hj_gt
  have hdiv : Cls / Real.sqrt j ≤ 1 / (4 * D2 ^ 2 * v1) := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hj_pos) (by positivity)]
    linarith
  calc D2 * Real.sqrt v1 * Real.sqrt (Cls / Real.sqrt j)
      ≤ D2 * Real.sqrt v1 * Real.sqrt (1 / (4 * D2 ^ 2 * v1)) := by gcongr
    _ = 1 / 2 := by
        have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [one_div, Real.sqrt_inv, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          hsq4, Real.sqrt_sq hD2.le]
        field_simp [hD2.ne', (Real.sqrt_pos.mpr hv1).ne']

private lemma setIntegral_max_sub_rpow_two_le {y : EuclideanSpace ℝ (Fin (n + 1))} {ρ kj WM : ℝ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (ball y ρ)))
    (hf_le : ∀ᵐ x ∂volume.restrict (ball y ρ), f x ≤ WM) :
    ∫ x in ball y ρ, max (f x - kj) 0 ^ (2 : ℝ) ≤
      (WM - kj) ^ 2 * (volume.restrict (ball y ρ)).real {x | kj ≤ f x} := by
  let g := hf_meas.mk f
  have hg_sm : StronglyMeasurable g := hf_meas.stronglyMeasurable_mk
  have hfg : f =ᵐ[volume.restrict (ball y ρ)] g := hf_meas.ae_eq_mk
  set S := {x | kj ≤ g x}
  have hS_meas : MeasurableSet S := hg_sm.measurable isClosed_Ici.measurableSet
  have hbound_ae : ∀ᵐ x ∂volume.restrict (ball y ρ),
      max (f x - kj) 0 ^ (2 : ℝ) ≤ S.indicator (fun _ ↦ (WM - kj) ^ 2) x := by
    filter_upwards [hf_le, hfg] with x hxM hxfg
    rw [hxfg]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, Real.rpow_two, max_eq_left (sub_nonneg.mpr hxS)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hxS) (by linarith) 2
    · rw [indicator_of_notMem hxS, Real.rpow_two]
      have hle0 : g x - kj ≤ 0 := by
        have : ¬ kj ≤ g x := hxS
        linarith
      rw [max_eq_right hle0]; norm_num
  have hint_lhs : Integrable (fun x ↦ max (f x - kj) 0 ^ (2 : ℝ))
      (volume.restrict (ball y ρ)) := by
    have hbd : ∀ᵐ x ∂volume.restrict (ball y ρ),
        ‖max (f x - kj) 0 ^ (2 : ℝ)‖ ≤ (WM - kj) ^ 2 := by
      filter_upwards [hbound_ae] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
      exact hx.trans (by
        by_cases hxS : x ∈ S
        · rw [indicator_of_mem hxS]
        · rw [indicator_of_notMem hxS]; exact sq_nonneg _)
    have hcont : Continuous (fun t : ℝ ↦ max (t - kj) 0 ^ (2 : ℝ)) := by
      simp only [Real.rpow_two]; fun_prop
    have hmeas : AEStronglyMeasurable (fun x ↦ max (f x - kj) 0 ^ (2 : ℝ))
        (volume.restrict (ball y ρ)) := hcont.comp_aestronglyMeasurable hf_meas
    exact (integrableOn_const (C := (WM - kj) ^ 2) (hs := measure_ball_lt_top.ne)).mono' hmeas hbd
  have hint_rhs : Integrable (S.indicator (fun _ ↦ (WM - kj) ^ 2))
      (volume.restrict (ball y ρ)) :=
    (integrableOn_const (C := (WM - kj) ^ 2) (hs := measure_ball_lt_top.ne)).indicator hS_meas
  have hS_eq : (volume.restrict (ball y ρ)).real S =
      (volume.restrict (ball y ρ)).real {x | kj ≤ f x} := by
    unfold Measure.real
    congr 1
    exact measure_congr (hfg.mono fun x hx ↦ by simp [S, hx])
  calc ∫ x in ball y ρ, max (f x - kj) 0 ^ (2 : ℝ)
      ≤ ∫ x in ball y ρ, S.indicator (fun _ ↦ (WM - kj) ^ 2) x :=
        integral_mono_ae hint_lhs hint_rhs hbound_ae
    _ = (volume.restrict (ball y ρ)).real S * (WM - kj) ^ 2 := by
        rw [integral_indicator_const _ hS_meas, smul_eq_mul]
    _ = (WM - kj) ^ 2 * (volume.restrict (ball y ρ)).real {x | kj ≤ f x} := by
        rw [hS_eq, mul_comm]

private lemma rpow_neg_dim_mul_sqrt_volume_ball (y : EuclideanSpace ℝ (Fin (n + 1)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) * Real.sqrt (volume.real (ball y ρ)) =
      Real.sqrt (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  rw [Fintype.card_fin, volume_real_ball_eq y hρ,
    Real.sqrt_mul (pow_nonneg hρ.le _), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast ρ, ← Real.rpow_mul hρ.le, ← mul_assoc, ← Real.rpow_add hρ]
  have hexp : -((n + 1 : ℕ) : ℝ) / 2 + ((n + 1 : ℕ) : ℝ) * (1 / 2) = 0 := by ring
  rw [hexp, Real.rpow_zero, one_mul]

private lemma energy_decay_step_bound {y : EuclideanSpace ℝ (Fin (n + 1))}
    {D2 Cls δ r WM I : ℝ} {j : ℕ} (hD2 : 0 < D2) (hCls : 0 < Cls) (hδ : 0 < δ) (hr : 0 < r)
    (hWM : 0 < WM) (hj_pos : 0 < (j : ℝ))
    (hj_sqrt : D2 * Real.sqrt (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) *
      Real.sqrt (Cls / Real.sqrt j) ≤ 1 / 2)
    (hI : I ≤ (δ * WM / 2 ^ j) ^ 2 * ((Cls / Real.sqrt j) * volume.real (ball y (r / 2)))) :
    (WM - δ * WM / 2 ^ j) +
      D2 * (r / 2) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) * I ^ (2 : ℝ)⁻¹ ≤
      (1 - δ / (2 * 2 ^ j)) * WM := by
  have hdiff_pos : 0 < δ * WM / 2 ^ j := by positivity
  have hsqrt_le : I ^ (2 : ℝ)⁻¹ ≤
      (δ * WM / 2 ^ j) * Real.sqrt (Cls / Real.sqrt j) *
        Real.sqrt (volume.real (ball y (r / 2))) := by
    rw [inv_eq_one_div, ← Real.sqrt_eq_rpow]
    calc Real.sqrt I
        ≤ Real.sqrt ((δ * WM / 2 ^ j) ^ 2 * ((Cls / Real.sqrt j) *
            volume.real (ball y (r / 2)))) := Real.sqrt_le_sqrt hI
      _ = (δ * WM / 2 ^ j) * Real.sqrt (Cls / Real.sqrt j) *
            Real.sqrt (volume.real (ball y (r / 2))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdiff_pos.le,
            Real.sqrt_mul (by positivity), mul_assoc]
  have hstep1 : D2 * (r / 2) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) * I ^ (2 : ℝ)⁻¹ ≤
      (1 / 2) * (δ * WM / 2 ^ j) := by
    calc D2 * (r / 2) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) * I ^ (2 : ℝ)⁻¹
        ≤ D2 * (r / 2) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
            ((δ * WM / 2 ^ j) * Real.sqrt (Cls / Real.sqrt j) *
              Real.sqrt (volume.real (ball y (r / 2)))) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (D2 * ((r / 2) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
            Real.sqrt (volume.real (ball y (r / 2)))) * Real.sqrt (Cls / Real.sqrt j)) *
            (δ * WM / 2 ^ j) := by ring
      _ = (D2 * Real.sqrt (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) *
            Real.sqrt (Cls / Real.sqrt j)) * (δ * WM / 2 ^ j) := by
          rw [rpow_neg_dim_mul_sqrt_volume_ball y (half_pos hr)]
      _ ≤ (1 / 2) * (δ * WM / 2 ^ j) := mul_le_mul_of_nonneg_right hj_sqrt hdiff_pos.le
  have hfin : (WM - δ * WM / 2 ^ j) + (1 / 2) * (δ * WM / 2 ^ j) =
      (1 - δ / (2 * 2 ^ j)) * WM := by ring
  linarith only [hstep1, hfin]

/-- Linear De Giorgi oscillation decay for a bounded subsolution with a lower level-set fraction. -/
private lemma exists_energy_decay_of_subsolution
    {θLo θHi δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) :
    ∃ γW : ℝ, 0 < γW ∧ ∀ {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {uW : W1p volume V 2} {y : EuclideanSpace ℝ (Fin (n + 1))} {r WM : ℝ},
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball y r → 0 < r → 0 < WM →
      UniformlyEllipticOn (V : Set _) a (1 - θLo) (1 + θHi) →
      AEStronglyMeasurable a (volume.restrict (V : Set _)) →
      (∀ v : W1p0 volume V 2,
        (∀ᵐ x ∂volume.restrict (V : Set _), 0 ≤ W1p.value (v : W1p volume V 2) x) →
        energyFormH1 a 0 0 uW (v : W1p volume V 2) ≤ 0) →
      (∀ᵐ x ∂volume.restrict (V : Set _), W1p.value uW x ≤ WM) →
      θ * volume.real (ball y (r / 2)) ≤
        (volume.restrict (ball y (r / 2))).real {x | W1p.value uW x ≤ (1 - δ) * WM} →
      ∀ᵐ x ∂volume.restrict (ball y (r / 4)), W1p.value uW x ≤ (1 - γW) * WM := by
  refine Exists.elim (exists_sqrt_mul_measureReal_le_mul_measureReal_ball (ι := Fin (n + 1))
      (lam := 1 - θLo) (Lam := 1 + θHi) hθ) fun Cls ⟨hCls, hlevel⟩ ↦ ?_
  refine Exists.elim (exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow (ι := Fin (n + 1))
      (mu := volume) (lam := 1 - θLo) (Lam := 1 + θHi) (p := 2) zero_lt_two le_rfl)
    fun D2 ⟨hD2, hloc2⟩ ↦ ?_
  refine Exists.elim (exists_nat_sqrt_decay_le_half hD2 (volume_real_unitBall_pos (n := n)) hCls)
    fun j ⟨hj_pos, hj_sqrt⟩ ↦ ?_
  refine ⟨δ / (2 * 2 ^ j), by positivity, ?_⟩
  intro V a uW y r WM hV hr hWM huell haW hsub huW_le_V hfrac_uW
  have hkM : (1 - δ) * WM < WM := by nlinarith only [hδ, hWM]
  have h2r : 2 * (r / 2) = r := by ring
  have hball2 : ball y (2 * (r / 2)) ⊆ (V : Set _) := by rw [h2r, hV]
  have huW_le_WM : ∀ᵐ x ∂volume.restrict (ball y (2 * (r / 2))), W1p.value uW x ≤ WM := by
    rwa [h2r, ← hV]
  have hpos_memLp : MemLp (fun x ↦ max (W1p.value uW x - (1 - δ) * WM) 0) 2
      (volume.restrict (V : Set _)) := by
    have hc : MemLp (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ WM - (1 - δ) * WM) 2
        (volume.restrict (V : Set _)) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mpr
        (integrableOn_const (hs := by rw [hV]; exact measure_ball_lt_top.ne))
    refine hc.mono'
      (((Lp.aestronglyMeasurable (W1p.value uW)).sub aestronglyMeasurable_const).sup
        aestronglyMeasurable_const) ?_
    filter_upwards [huW_le_V] with x h1
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith only [h1]) (by linarith only [hkM])
  have hhalf_sub : ball y (r / 2) ⊆ (V : Set _) := by
    rw [hV]; exact ball_subset_ball (by linarith only [hr])
  have hdecay := hlevel huell haW hsub (half_pos hr) hball2 hkM hpos_memLp huW_le_WM hfrac_uW j
  have hkj_eq : WM - (WM - (1 - δ) * WM) / 2 ^ j = WM - δ * WM / 2 ^ j := by ring
  rw [hkj_eq] at hdecay
  have hmeas_kj : (volume.restrict (ball y (r / 2))).real
      {x | WM - δ * WM / 2 ^ j ≤ W1p.value uW x} ≤
      (Cls / Real.sqrt j) * volume.real (ball y (r / 2)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' (Real.sqrt_pos.mpr hj_pos)]
    exact hdecay
  have hint_le : ∫ x in ball y (r / 2),
      max (W1p.value uW x - (WM - δ * WM / 2 ^ j)) 0 ^ (2 : ℝ) ≤
      (δ * WM / 2 ^ j) ^ 2 * ((Cls / Real.sqrt j) * volume.real (ball y (r / 2))) := by
    have h1 := setIntegral_max_sub_rpow_two_le (kj := WM - δ * WM / 2 ^ j) (WM := WM)
      ((Lp.aestronglyMeasurable (W1p.value uW)).mono_measure
        (Measure.restrict_mono hhalf_sub le_rfl))
      (ae_restrict_of_ae_restrict_of_subset hhalf_sub huW_le_V)
    rw [show WM - (WM - δ * WM / 2 ^ j) = δ * WM / 2 ^ j by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hmeas_kj (sq_nonneg _))
  have hae2 := hloc2 (Omega := V) (k := WM - δ * WM / 2 ^ j) (x₀ := y) (R := r / 2)
    huell haW hsub hhalf_sub
  rw [show r / 2 / 2 = r / 4 by ring] at hae2
  have hbd := energy_decay_step_bound hD2 hCls hδ hr hWM hj_pos hj_sqrt hint_le
  filter_upwards [hae2] with x hx
  exact hx.trans hbd

/-- **Case A (Supremum decay from a lower level-set fraction).**
If `‖∇ hcl‖ ≤ M` on `ball y r` and `2 * w.energy (∇ hcl x) ≤ (1 - δ) * (2 * w.energy M)` holds on
a `θ`-fraction of `ball y (r / 2)`, then `‖∇ hcl x‖ ≤ (1 - γ) * M` everywhere on `ball y (r / 4)`,
with `γ > 0` depending only on `n, θLo, θHi, δ, θ`. -/
theorem exists_sup_decay_of_energy_levelSet
    {θLo θHi δ θ : ℝ} (hθLo : θLo < 1) (hδ : 0 < δ) (hθ : 0 < θ) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 2 ∧ ∀ (w : RadialEllipticWeight),
      w.θLo ≤ θLo → w.θHi ≤ θHi →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {y : EuclideanSpace ℝ (Fin (n + 1))} {r M : ℝ},
      ContDiffOn ℝ 2 hcl (Ω : Set _) →
      (∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set _), ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0) →
      0 < r → closedBall y r ⊆ (Ω : Set _) → 0 < M →
      (∀ x ∈ ball y r, ‖∇ hcl x‖ ≤ M) →
      θ * volume.real (ball y (r / 2)) ≤
        (volume.restrict (ball y (r / 2))).real
          {x | 2 * w.energy (∇ hcl x) ≤ (1 - δ) * (2 * w.energy M)} →
      ∀ x ∈ ball y (r / 4), ‖∇ hcl x‖ ≤ (1 - γ) * M := by
  rcases exists_energy_decay_of_subsolution (n := n) (θLo := θLo) (θHi := θHi) hδ hθ with
    ⟨γW, hγW, hdec⟩
  let γ : ℝ := min (1 / 2) (γW / (4 * 2 ^ θLo * 2 ^ (θHi / 2)))
  refine ⟨γ, lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro w hwLo hwHi Ω hcl y r M hhcl hh hr hrΩ hM hMbound hfrac
  let V : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball y r, isOpen_ball⟩
  have hcl_sub : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closedBall y r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (isCompact_closedBall y r).of_isClosed_subset isClosed_closure hcl_sub
  have hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := hcl_sub.trans hrΩ
  rcases exists_energy_sol_eq_neg_hessian w hhcl hh hVc hVΩ with ⟨uW, huW_val, _, huW_eq⟩
  have huell := uniformlyEllipticOn_normDiffMatrix_of_le w hθLo hwLo hwHi (V : Set _) (∇ hcl)
  have haW : AEStronglyMeasurable (fun x ↦ w.normDiffMatrix (∇ hcl x))
      (volume.restrict (V : Set _)) :=
    w.continuous_normDiffMatrix.comp_aestronglyMeasurable
      (((contDiffOn_gradient_of_contDiffOn_two hhcl).continuousOn.mono
        (subset_closure.trans hVΩ)).aestronglyMeasurable V.isOpen.measurableSet)
  have hsub : ∀ v : W1p0 volume V 2,
      (∀ᵐ x ∂volume.restrict (V : Set _), 0 ≤ W1p.value (v : W1p volume V 2) x) →
        energyFormH1 (fun x ↦ w.normDiffMatrix (∇ hcl x)) 0 0 uW (v : W1p volume V 2) ≤ 0 := by
    intro v hv
    rw [huW_eq v, neg_nonpos]
    exact integral_nonneg_of_ae (hv.mono fun x hx ↦
      mul_nonneg (hessianEnergyDensity_nonneg w hcl x) hx)
  let WM : ℝ := 2 * w.energy M
  have hWM_pos : 0 < WM := by
    have hb := (w.energy_bounds M).1
    rw [Real.norm_of_nonneg hM.le] at hb
    have hclo := w.hc_lo
    dsimp only [WM]; nlinarith only [hb, hclo, sq_pos_of_pos hM]
  have huW_le_V : ∀ᵐ x ∂volume.restrict (V : Set _), W1p.value uW x ≤ WM := by
    filter_upwards [huW_val, ae_restrict_mem isOpen_ball.measurableSet] with x hx hxb
    rw [hx]
    exact mul_le_mul_of_nonneg_left (energy_mono_of_norm_le w hM.le (hMbound x hxb)) (by norm_num)
  have hhalf_sub : ball y (r / 2) ⊆ (V : Set _) := ball_subset_ball (by linarith only [hr])
  have hval_half : W1p.value uW =ᵐ[volume.restrict (ball y (r / 2))]
      fun x ↦ 2 * w.energy (∇ hcl x) :=
    ae_restrict_of_ae_restrict_of_subset hhalf_sub huW_val
  have hfrac_uW : θ * volume.real (ball y (r / 2)) ≤
      (volume.restrict (ball y (r / 2))).real {x | W1p.value uW x ≤ (1 - δ) * WM} := by
    refine hfrac.trans_eq ?_
    unfold Measure.real
    congr 1
    exact measure_congr (hval_half.mono fun x hx ↦ by simp [hx, WM])
  have hae_uW := hdec rfl hr hWM_pos huell haW hsub huW_le_V hfrac_uW
  have hquarter_sub : ball y (r / 4) ⊆ (V : Set _) := ball_subset_ball (by linarith only [hr])
  have hval_q : W1p.value uW =ᵐ[volume.restrict (ball y (r / 4))]
      fun x ↦ 2 * w.energy (∇ hcl x) :=
    ae_restrict_of_ae_restrict_of_subset hquarter_sub huW_val
  have hae_W : ∀ᵐ x ∂volume.restrict (ball y (r / 4)),
      2 * w.energy (∇ hcl x) ≤ (1 - γW) * WM := by
    filter_upwards [hae_uW, hval_q] with x hx hxv
    rwa [← hxv]
  have hcont : ContinuousOn (fun x ↦ 2 * w.energy (∇ hcl x)) (ball y (r / 4)) :=
    (contDiffOn_two_energy w hhcl).continuousOn.mono
      (hquarter_sub.trans (ball_subset_closedBall.trans hrΩ))
  intro x hx
  exact norm_le_one_sub_of_energy_le w hwLo hwHi hγW hM (hMbound x (hquarter_sub hx))
    (le_of_ae_le_on_open isOpen_ball hcont hae_W x hx)

end MoserAndCaseA

end TauCeti.PDE

end
