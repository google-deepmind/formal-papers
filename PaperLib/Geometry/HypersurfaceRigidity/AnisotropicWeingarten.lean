module

public import PaperLib.Geometry.HypersurfaceRigidity.WulffDuality
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.MeanInequalities

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace

/-!
# Anisotropic Weingarten Operator and Wulff Touching Bounds

Spectral representation of the anisotropic Weingarten operator `W_x^F = D(∇F)(ν(x)) ∘ dν_x` via
conjugation by `(D(∇F)(ν(x))|_{T_x ∂Ω})^{1/2}`, enclosing Wulff positivity of anisotropic mean
curvature, and inscribed Wulff Jacobian determinant and equality-umbilicity bounds.

## Main declarations

* `HypersurfaceRigidity.fderiv_cahnHoffman_mem_orth`:
  for any local `C^1` Cahn–Hoffman extension `Ξ` agreeing with `∇F ∘ ν` along `frontier Ω`,
  `fderiv ℝ Ξ x` maps `(ℝ ∙ ν x)ᗮ` into `(ℝ ∙ ν x)ᗮ`.
* `HypersurfaceRigidity.exists_pos_anisotropicMeanCurvature`:
  every `C^2` bounded nonempty open set in `ℝ^{n+1}` (`1 ≤ n`) admits a boundary point where
  `0 < HF x₀`.
* `HypersurfaceRigidity.inscribed_wulff_det_bound`,
  `HypersurfaceRigidity.inscribed_wulff_umbilic_of_det_eq`:
  at any boundary point `x ∈ frontier Ω` admitting an inscribed open Wulff shape of radius `s > 0`
  centered at `x - s • ∇F(ν x)`, `s * HF x ≤ n` and
  `0 ≤ det(Id - s W_x^F) ≤ (1 - s * HF x / n) ^ n`, with equality for `s * HF x < n` forcing
  `fderiv ℝ Ξ x v = (HF x / n) • v` on `(ℝ ∙ ν x)ᗮ`.
-/

@[expose] public section

namespace HypersurfaceRigidity

open Filter MeasureTheory Metric Module Set
open scoped Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

private lemma finrank_orth_unit {n : ℕ} {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (ℝ ∙ u)ᗮ = n := by
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (fun h0 : u = 0 ↦ by simp [h0] at hu), finrank_euclideanSpace_fin] at h
  omega

private lemma mem_orth_sub_inner_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (y : E) : y - inner ℝ u y • u ∈ (ℝ ∙ u)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm, sub_self]

private lemma inner_eq_zero_of_mem_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hv : v ∈ (ℝ ∙ u)ᗮ) : inner ℝ u v = 0 := by
  rw [real_inner_comm]
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private lemma contDiffOn_gradient_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : Set E} {φ : E → ℝ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) : ContDiffOn ℝ 1 (gradient φ) U :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
    (hφ.fderiv_of_isOpen hU (by norm_num))

private lemma contDiffOn_gradient_anisotropicNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} (hconv : IsUniformlyConvexSq F) :
    ContDiffOn ℝ 1 (gradient F) ({(0 : E)}ᶜ) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
    (hconv.contDiffOn.fderiv_of_isOpen isOpen_compl_singleton (by norm_num))

private lemma differentiableAt_gradient_anisotropicNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} (hconv : IsUniformlyConvexSq F)
    {x : E} (hx : x ≠ 0) : DifferentiableAt ℝ (gradient F) x :=
  ((contDiffOn_gradient_anisotropicNorm hconv).contDiffAt
    (isOpen_compl_singleton.mem_nhds hx)).differentiableAt one_ne_zero

private lemma fderiv_gradient_symm_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (u v : E) :
    inner ℝ (fderiv ℝ (gradient φ) x u) v = inner ℝ u (fderiv ℝ (gradient φ) x v) := by
  have hsymm : IsSymmSndFDerivAt ℝ φ x := hφ.isSymmSndFDerivAt (by simp)
  have hrel : ∀ w : E, fderiv ℝ (gradient φ) x w =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ φ) x w) := fun w ↦ by
    have hfd := ((InnerProductSpace.toDual ℝ E).symm.hasFDerivAt.comp x
      ((hφ.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    exact congrArg (fun L : E →L[ℝ] E ↦ L w) hfd
  rw [hrel u, hrel v, InnerProductSpace.toDual_symm_apply, real_inner_comm _ u,
    InnerProductSpace.toDual_symm_apply]
  exact hsymm.eq u v

private lemma openWulff_defining_package {n : ℕ} {F : Euc[n + 1] → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) (c₀ : Euc[n + 1]) {R : ℝ} (hR : 0 < R) :
    let φW : Euc[n + 1] → ℝ :=
      fun y ↦ (1 / 2 : ℝ) * (dualNorm F (y - c₀)) ^ 2 - (1 / 2 : ℝ) * R ^ 2
    let gW : Euc[n + 1] → Euc[n + 1] :=
      fun y ↦ dualNorm F (y - c₀) • gradient (dualNorm F) (y - c₀)
    ContDiffOn ℝ 2 φW ({c₀}ᶜ) ∧
      (∀ y ∈ ({c₀}ᶜ : Set Euc[n + 1]), y ∈ {z | dualNorm F (z - c₀) < R} ↔ φW y < 0) ∧
      (∀ y ∈ ({c₀}ᶜ : Set Euc[n + 1]),
        y ∈ frontier {z | dualNorm F (z - c₀) < R} ↔ φW y = 0) ∧
      ∀ x ∈ ({c₀}ᶜ : Set Euc[n + 1]), HasGradientAt φW (gW x) x ∧ gW x ≠ 0 := by
  intro φW gW
  have hFstar := isAnisotropicNorm_dualNorm hF
  have hmaps : MapsTo (fun y : Euc[n + 1] ↦ y - c₀) ({c₀}ᶜ) ({(0 : Euc[n + 1])}ᶜ) :=
    fun y hy ↦ sub_ne_zero.mpr hy
  have hcd : ContDiffOn ℝ 2 φW ({c₀}ᶜ) :=
    ((contDiffOn_dualNorm_sq hF hconv).comp (contDiff_id.sub contDiff_const).contDiffOn hmaps).sub
      contDiffOn_const
  refine ⟨hcd, fun y _ ↦ ?_, fun y _ ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp [φW]
    rw [sub_lt_zero]
    exact ⟨fun h ↦ by nlinarith [hFstar.nonneg (y - c₀)],
      fun h ↦ by nlinarith [hFstar.nonneg (y - c₀)]⟩
  · rw [frontier_openWulff_eq hF c₀ hR, mem_ofPred_eq]
    dsimp [φW]
    rw [sub_eq_zero]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [hFstar.nonneg (y - c₀)]⟩
  · have hne : x - c₀ ≠ 0 := sub_ne_zero.mpr hx
    have hpos : 0 < dualNorm F (x - c₀) := hFstar.pos_of_ne_zero hne
    have hgrad_sq := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_dualNorm_sq_smul hF hconv hne)
    have hcomp := (hgrad_sq.comp x ((hasFDerivAt_id x).sub_const c₀)).sub_const
      ((1 / 2 : ℝ) * R ^ 2)
    change HasFDerivAt φW _ x at hcomp
    have hg : HasGradientAt φW (gW x) x :=
      hasGradientAt_iff_hasFDerivAt.mpr (hcomp.congr_fderiv (by ext w; simp [gW]))
    have hg_ne : gradient (dualNorm F) (x - c₀) ≠ 0 := fun h0 ↦ by
      have h1 := anisotropicNorm_gradient_dualNorm hF hconv hne
      rw [h0, hF.map_zero] at h1; norm_num at h1
    exact ⟨hg, smul_ne_zero hpos.ne' hg_ne⟩

private lemma unitGrad_eq_of_nonpos {n : ℕ} {Ω U₁ U₂ : Set Euc[n + 1]} {x g₂ : Euc[n + 1]}
    {φ₁ φ₂ : Euc[n + 1] → ℝ} (hx : x ∈ frontier Ω) (hU₁ : IsOpen U₁) (hxU₁ : x ∈ U₁)
    (hφ₁cd : ContDiffOn ℝ 2 φ₁ U₁) (hφ₁Ω : ∀ y ∈ U₁, y ∈ Ω ↔ φ₁ y < 0)
    (hφ₁fr : ∀ y ∈ U₁, y ∈ frontier Ω ↔ φ₁ y = 0) (hg₁ : gradient φ₁ x ≠ 0)
    (hU₂ : IsOpen U₂) (hxU₂ : x ∈ U₂) (hfd₂ : HasGradientAt φ₂ g₂ x)
    (hg₂ : g₂ ≠ 0) (hφ₂x : φ₂ x = 0) (hφ₂le : ∀ y ∈ U₂, y ∈ closure Ω → φ₂ y ≤ 0) :
    ‖gradient φ₁ x‖⁻¹ • gradient φ₁ x = ‖g₂‖⁻¹ • g₂ := by
  have hg₁_pos : 0 < ‖gradient φ₁ x‖ := norm_pos_iff.mpr hg₁
  let u₁ := ‖gradient φ₁ x‖⁻¹ • gradient φ₁ x
  have hu₁_norm : ‖u₁‖ = 1 := norm_inv_norm_smul hg₁
  have hfd₁ : HasGradientAt φ₁ (gradient φ₁ x) x :=
    ((hφ₁cd.contDiffAt (hU₁.mem_nhds hxU₁)).differentiableAt (by norm_num)).hasGradientAt
  have horth : ∀ v, inner ℝ (gradient φ₁ x) v = 0 → inner ℝ g₂ v = 0 := fun v hv ↦ by
    rcases exists_frontier_curve_tangent hx hU₁ hxU₁ hφ₁cd hφ₁fr hg₁ hv with ⟨γ, hγ0, hγfr, hγd⟩
    have hfd₂' : HasFDerivAt φ₂ (InnerProductSpace.toDual ℝ _ g₂) (γ 0) := by
      rw [hγ0]; exact hasGradientAt_iff_hasFDerivAt.mp hfd₂
    have hmax : IsLocalMax (φ₂ ∘ γ) 0 := by
      filter_upwards [hγfr, hγd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hU₂.mem_nhds hxU₂)]
        with t htfr htU₂
      simpa [Function.comp_apply, hγ0, hφ₂x] using hφ₂le (γ t) htU₂ (frontier_subset_closure htfr)
    exact hmax.hasDerivAt_eq_zero
      ((hfd₂'.comp_hasDerivAt 0 hγd).congr_deriv InnerProductSpace.toDual_apply_apply)
  let α : ℝ := inner ℝ g₂ u₁
  have hg₂_eq : g₂ = α • u₁ := by
    let w := g₂ - α • u₁
    have huw : inner ℝ u₁ w = 0 := by
      simp [w, α, inner_sub_right, real_inner_smul_right, hu₁_norm, real_inner_comm]
    have hgw := horth w ((mul_eq_zero.mp
      (real_inner_smul_left (gradient φ₁ x) w ‖gradient φ₁ x‖⁻¹ ▸ huw)).resolve_left
        (inv_ne_zero hg₁_pos.ne'))
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
      (by rw [inner_sub_left, hgw, real_inner_smul_left, huw]; simp))
  have hα_nonneg : 0 ≤ α := by
    let σ : ℝ → Euc[n + 1] := fun t ↦ x - t • u₁
    have hσ0 : σ 0 = x := by simp [σ]
    have hσd : HasDerivAt σ (-u₁) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const u₁).const_sub x).congr_deriv (by simp)
    have hlim : ∀ {ψ : Euc[n + 1] → ℝ} {w : Euc[n + 1]}, HasGradientAt ψ w x →
        Filter.Tendsto (slope (ψ ∘ σ) 0) (𝓝[>] 0) (𝓝 (-inner ℝ w u₁)) := fun {ψ w} hw ↦ by
      have hfd : HasFDerivAt ψ (InnerProductSpace.toDual ℝ _ _) (σ 0) :=
        hσ0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hw
      exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        ((hfd.comp_hasDerivAt 0 hσd).congr_deriv
          (by rw [InnerProductSpace.toDual_apply_apply, inner_neg_right])).hasDerivWithinAt
    have htend₁ := hlim hfd₁
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hg₁_pos.ne']
      at htend₁
    have hφ₁0 : φ₁ (σ 0) = 0 := hσ0.symm ▸ (hφ₁fr x hxU₁).mp hx
    have hφ₂0 : φ₂ (σ 0) = 0 := hσ0.symm ▸ hφ₂x
    have hev₂ : ∀ᶠ t in 𝓝[>] 0, slope (φ₂ ∘ σ) 0 t ≤ 0 := by
      filter_upwards [htend₁.eventually (gt_mem_nhds (neg_lt_zero.mpr hg₁_pos)),
        self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hσd.continuousAt.preimage_mem_nhds (hσ0.symm ▸ hU₁.mem_nhds hxU₁)),
        nhdsWithin_le_nhds (hσd.continuousAt.preimage_mem_nhds (hσ0.symm ▸ hU₂.mem_nhds hxU₂))]
        with t hlt₁ htpos htU₁ htU₂
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, hφ₁0, sub_zero, sub_zero,
        div_lt_iff₀ htpos, zero_mul] at hlt₁
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, hφ₂0, sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg
        (hφ₂le (σ t) htU₂ (subset_closure ((hφ₁Ω (σ t) htU₁).mpr hlt₁))) htpos.le
    linarith [le_of_tendsto (hlim hfd₂) hev₂]
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg fun h0 ↦ hg₂ (by simp [hg₂_eq, ← h0])
  rw [hg₂_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, hu₁_norm, mul_one,
    smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]

/-- Parabolic second-order comparison for two `C^2` functions with aligned positive gradients and
one-sided inclusion `φ₁ y < 0 → φ₂ y ≤ 0`. -/
private lemma hessian_le_of_defining_imp {n : ℕ} {U₁ U₂ : Set Euc[n + 1]} {x u₀ : Euc[n + 1]}
    {φ₁ φ₂ : Euc[n + 1] → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hu₀ : ‖u₀‖ = 1)
    (hU₁ : IsOpen U₁) (hxU₁ : x ∈ U₁) (hφ₁cd : ContDiffOn ℝ 2 φ₁ U₁) (hφ₁0 : φ₁ x = 0)
    (hg₁_eq : gradient φ₁ x = c₁ • u₀)
    (hU₂ : IsOpen U₂) (hxU₂ : x ∈ U₂) (hφ₂cd : ContDiffOn ℝ 2 φ₂ U₂) (hφ₂0 : φ₂ x = 0)
    (hg₂_eq : gradient φ₂ x = c₂ • u₀)
    (himp : ∀ y ∈ U₁ ∩ U₂, φ₁ y < 0 → φ₂ y ≤ 0)
    {w : Euc[n + 1]} (huw : inner ℝ u₀ w = 0) :
    c₂⁻¹ * inner ℝ (fderiv ℝ (gradient φ₂) x w) w ≤
      c₁⁻¹ * inner ℝ (fderiv ℝ (gradient φ₁) x w) w := by
  by_contra hlt
  push Not at hlt
  obtain ⟨α, hα, hgt₂⟩ := exists_between hlt
  have hg₁d : DifferentiableAt ℝ (gradient φ₁) x :=
    ((contDiffOn_gradient_of_isOpen hU₁ hφ₁cd).contDiffAt (hU₁.mem_nhds hxU₁)).differentiableAt
      one_ne_zero
  have hg₂d : DifferentiableAt ℝ (gradient φ₂) x :=
    ((contDiffOn_gradient_of_isOpen hU₂ hφ₂cd).contDiffAt (hU₂.mem_nhds hxU₂)).differentiableAt
      one_ne_zero
  let γ : ℝ → Euc[n + 1] := fun t ↦ x + t • w - ((2⁻¹ * α) * t ^ 2) • u₀
  let γ' : ℝ → Euc[n + 1] := fun t ↦ w - (α * t) • u₀
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ'0 : γ' 0 = w := by simp [γ']
  have hγd : ∀ t : ℝ, HasDerivAt γ (γ' t) t := fun t ↦
    ((((hasDerivAt_id t).smul_const w).const_add x).congr_deriv (one_smul ℝ w)).fun_sub
      ((((hasDerivAt_pow 2 t).const_mul (2⁻¹ * α)).smul_const u₀).congr_deriv
        (by congr 1; ring))
  have hγ'd0 : HasDerivAt γ' (-(α • u₀)) 0 :=
    ((hasDerivAt_const (0 : ℝ) w).fun_sub
      ((((hasDerivAt_id (0 : ℝ)).const_mul α).smul_const u₀).congr_deriv
        (by rw [mul_one]))).congr_deriv (zero_sub _)
  let h₁ : ℝ → ℝ := fun t ↦ inner ℝ (gradient φ₁ (γ t)) (γ' t)
  let h₂ : ℝ → ℝ := fun t ↦ inner ℝ (gradient φ₂ (γ t)) (γ' t)
  have hh₁0 : h₁ 0 = 0 := by
    dsimp [h₁]; rw [hγ0, hγ'0, hg₁_eq, real_inner_smul_left, huw, mul_zero]
  have hh₂0 : h₂ 0 = 0 := by
    dsimp [h₂]; rw [hγ0, hγ'0, hg₂_eq, real_inner_smul_left, huw, mul_zero]
  have hh₁_d : ∀ t : ℝ, γ t ∈ U₁ → HasDerivAt (φ₁ ∘ γ) (h₁ t) t := fun t htU ↦
    ((((hφ₁cd.contDiffAt (hU₁.mem_nhds htU)).differentiableAt
      (by norm_num)).hasGradientAt.hasFDerivAt).comp_hasDerivAt t (hγd t)).congr_deriv
        InnerProductSpace.toDual_apply_apply
  have hh₂_d : ∀ t : ℝ, γ t ∈ U₂ → HasDerivAt (φ₂ ∘ γ) (h₂ t) t := fun t htU ↦
    ((((hφ₂cd.contDiffAt (hU₂.mem_nhds htU)).differentiableAt
      (by norm_num)).hasGradientAt.hasFDerivAt).comp_hasDerivAt t (hγd t)).congr_deriv
        InnerProductSpace.toDual_apply_apply
  have hh₁_d0 : HasDerivAt h₁ (inner ℝ (fderiv ℝ (gradient φ₁) x w) w - c₁ * α) 0 := by
    have hd_g : HasDerivAt ((gradient φ₁) ∘ γ) (fderiv ℝ (gradient φ₁) x w) 0 :=
      ((hγ0.symm ▸ hg₁d.hasFDerivAt).comp_hasDerivAt 0 (hγd 0)).congr_deriv (by rw [hγ0, hγ'0])
    refine (hd_g.inner ℝ hγ'd0).congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [hγ0, hγ'0, hg₁_eq, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
    ring
  have hh₂_d0 : HasDerivAt h₂ (inner ℝ (fderiv ℝ (gradient φ₂) x w) w - c₂ * α) 0 := by
    have hd_g : HasDerivAt ((gradient φ₂) ∘ γ) (fderiv ℝ (gradient φ₂) x w) 0 :=
      ((hγ0.symm ▸ hg₂d.hasFDerivAt).comp_hasDerivAt 0 (hγd 0)).congr_deriv (by rw [hγ0, hγ'0])
    refine (hd_g.inner ℝ hγ'd0).congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [hγ0, hγ'0, hg₂_eq, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
    ring
  have hlt₁ : inner ℝ (fderiv ℝ (gradient φ₁) x w) w - c₁ * α < 0 := by
    have hmul := mul_lt_mul_of_pos_left hα hc₁
    rw [← mul_assoc, mul_inv_cancel₀ hc₁.ne', one_mul] at hmul
    linarith
  have hpos₂ : 0 < inner ℝ (fderiv ℝ (gradient φ₂) x w) w - c₂ * α := by
    have hmul := mul_lt_mul_of_pos_left hgt₂ hc₂
    rw [← mul_assoc, mul_inv_cancel₀ hc₂.ne', one_mul] at hmul
    linarith
  have htend₁ := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hh₁_d0.hasDerivWithinAt
  have htend₂ := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hh₂_d0.hasDerivWithinAt
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), h₁ t < 0 ∧ 0 < h₂ t ∧ γ t ∈ U₁ ∧ γ t ∈ U₂ := by
    filter_upwards [htend₁.eventually (gt_mem_nhds hlt₁),
      htend₂.eventually (lt_mem_nhds hpos₂), self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hγd 0).continuousAt.preimage_mem_nhds (hγ0.symm ▸ hU₁.mem_nhds hxU₁)),
      nhdsWithin_le_nhds ((hγd 0).continuousAt.preimage_mem_nhds (hγ0.symm ▸ hU₂.mem_nhds hxU₂))]
      with t hsl₁ hsl₂ htpos htU₁ htU₂
    rw [slope_def_field, hh₁0, sub_zero, sub_zero, div_lt_iff₀ htpos, zero_mul] at hsl₁
    rw [slope_def_field, hh₂0, sub_zero, sub_zero, lt_div_iff₀ htpos, zero_mul] at hsl₂
    exact ⟨hsl₁, hsl₂, htU₁, htU₂⟩
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hδ_prop⟩
  let t₁ := δ / 2
  have ht₁_pos : 0 < t₁ := half_pos hδ
  have hsub : ∀ s ∈ Icc (0 : ℝ) t₁, 0 < s → h₁ s < 0 ∧ 0 < h₂ s ∧ γ s ∈ U₁ ∧ γ s ∈ U₂ :=
    fun s hs hspos ↦ hδ_prop ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hspos]
      linarith [hs.2, show t₁ = δ / 2 from rfl], hspos⟩
  have hU₁_Icc : ∀ s ∈ Icc (0 : ℝ) t₁, γ s ∈ U₁ := fun s hs ↦
    if hs0 : s = 0 then by simpa [hs0, hγ0] using hxU₁
    else (hsub s hs (lt_of_le_of_ne hs.1 (Ne.symm hs0))).2.2.1
  have hU₂_Icc : ∀ s ∈ Icc (0 : ℝ) t₁, γ s ∈ U₂ := fun s hs ↦
    if hs0 : s = 0 then by simpa [hs0, hγ0] using hxU₂
    else (hsub s hs (lt_of_le_of_ne hs.1 (Ne.symm hs0))).2.2.2
  obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope (φ₁ ∘ γ) h₁ ht₁_pos
    (fun s hs ↦ (hh₁_d s (hU₁_Icc s hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hh₁_d s (hU₁_Icc s ⟨hs.1.le, hs.2.le⟩))
  obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope (φ₂ ∘ γ) h₂ ht₁_pos
    (fun s hs ↦ (hh₂_d s (hU₂_Icc s hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hh₂_d s (hU₂_Icc s ⟨hs.1.le, hs.2.le⟩))
  have hξ₁_neg : h₁ ξ₁ < 0 := (hsub ξ₁ ⟨hξ₁.1.le, hξ₁.2.le⟩ hξ₁.1).1
  have hξ₂_pos : 0 < h₂ ξ₂ := (hsub ξ₂ ⟨hξ₂.1.le, hξ₂.2.le⟩ hξ₂.1).2.1
  rw [Function.comp_apply, Function.comp_apply, hγ0, hφ₁0, sub_zero, sub_zero,
    eq_div_iff ht₁_pos.ne'] at hsl₁
  rw [Function.comp_apply, Function.comp_apply, hγ0, hφ₂0, sub_zero, sub_zero,
    eq_div_iff ht₁_pos.ne'] at hsl₂
  have hφ₁_neg : φ₁ (γ t₁) < 0 := by nlinarith
  have hφ₂_pos : 0 < φ₂ (γ t₁) := by nlinarith
  have hφ₂_le : φ₂ (γ t₁) ≤ 0 :=
    himp (γ t₁) ⟨hU₁_Icc t₁ ⟨ht₁_pos.le, le_rfl⟩, hU₂_Icc t₁ ⟨ht₁_pos.le, le_rfl⟩⟩ hφ₁_neg
  linarith

private noncomputable def tangentialTrace {n : ℕ} (L : Euc[n + 1] →L[ℝ] Euc[n + 1])
    (u : Euc[n + 1]) : ℝ :=
  (∑ i : Fin (n + 1), inner ℝ (L e[i]) e[i]) - inner ℝ (L u) u

private lemma tangentialTrace_eq_sum_stdOrthonormalBasis {n : ℕ}
    (L : Euc[n + 1] →L[ℝ] Euc[n + 1]) {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    tangentialTrace L u = ∑ j : Fin (Module.finrank ℝ (ℝ ∙ u)ᗮ),
      inner ℝ (L (stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ j)) (stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ j) := by
  let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ u)ᗮ
  let b := stdOrthonormalBasis ℝ K
  have hsum_e : ∀ w : Euc[n + 1], ∑ i : Fin (n + 1), inner ℝ w e[i] • e[i] = w := fun w ↦ by
    ext k; simp [EuclideanSpace.inner_single_right, Pi.single_apply]
  have hdecomp : ∀ x : Euc[n + 1],
      x = inner ℝ u x • u + ∑ j, inner ℝ (b j : Euc[n + 1]) x • (b j : Euc[n + 1]) := fun x ↦ by
    let p : K := ⟨x - inner ℝ u x • u, mem_orth_sub_inner_smul hu x⟩
    have hrep := congrArg K.subtype (b.sum_repr' p)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at hrep; dsimp [p] at hrep
    have hrep' : (∑ j, inner ℝ (b j : Euc[n + 1]) x • (b j : Euc[n + 1])) =
        x - inner ℝ u x • u := by
      rw [← hrep]; refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • (b j : Euc[n + 1])) ?_
      rw [inner_sub_right, real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b j).property, mul_zero, sub_zero]
    rw [hrep', add_sub_cancel]
  have hterm : ∀ i : Fin (n + 1), inner ℝ (L e[i]) e[i] = inner ℝ (L (inner ℝ u e[i] • e[i])) u +
      ∑ j, inner ℝ (L (inner ℝ (b j : Euc[n + 1]) e[i] • e[i])) (b j) := fun i ↦ by
    calc inner ℝ (L e[i]) e[i]
        = inner ℝ (L e[i]) (inner ℝ u e[i] • u +
            ∑ j, inner ℝ (b j : Euc[n + 1]) e[i] • (b j : Euc[n + 1])) := by rw [← hdecomp e[i]]
      _ = _ := by
          rw [inner_add_right, inner_sum, real_inner_smul_right, map_smul, real_inner_smul_left]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_smul_right, map_smul, real_inner_smul_left]
  have hsum_all : ∑ i : Fin (n + 1), inner ℝ (L e[i]) e[i] =
      inner ℝ (L u) u + ∑ j, inner ℝ (L (b j)) (b j) := by
    simp_rw [hterm, Finset.sum_add_distrib]; congr 1
    · rw [← sum_inner, ← map_sum, hsum_e u]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sum_inner, ← map_sum, hsum_e (b j)]
  dsimp [tangentialTrace]; linarith [hsum_all]

private lemma fderiv_cahnHoffman_eq_on_orth {n : ℕ} {Ω W₁ W₂ : Set Euc[n + 1]} {x : Euc[n + 1]}
    {ν Ξ₁ Ξ₂ : Euc[n + 1] → Euc[n + 1]} (hν : IsOutwardUnitNormal Ω ν) (hx : x ∈ frontier Ω)
    (hW₁ : IsOpen W₁) (hxW₁ : x ∈ W₁) (hcd₁ : ContDiffOn ℝ 1 Ξ₁ W₁)
    (hW₂ : IsOpen W₂) (hxW₂ : x ∈ W₂) (hcd₂ : ContDiffOn ℝ 1 Ξ₂ W₂)
    (hag : ∀ y ∈ (W₁ ∩ W₂) ∩ frontier Ω, Ξ₁ y = Ξ₂ y)
    {v : Euc[n + 1]} (hv : inner ℝ (ν x) v = 0) :
    fderiv ℝ Ξ₁ x v = fderiv ℝ Ξ₂ x v := by
  rcases hν x hx with ⟨_, U, hU, hxU, φ, hφcd, -, hφfr, hg, hνeq⟩
  have hv_g : inner ℝ (gradient φ x) v = 0 :=
    (mul_eq_zero.mp (by rwa [hνeq, real_inner_smul_left] at hv)).resolve_left
      (inv_ne_zero (norm_pos_iff.mpr hg).ne')
  rcases exists_frontier_curve_tangent hx hU hxU hφcd hφfr hg hv_g with ⟨γ, hγ0, hγfr, hγd⟩
  have hd₁ : HasFDerivAt Ξ₁ (fderiv ℝ Ξ₁ x) (γ 0) :=
    hγ0.symm ▸ ((hcd₁.contDiffAt (hW₁.mem_nhds hxW₁)).differentiableAt one_ne_zero).hasFDerivAt
  have hd₂ : HasFDerivAt Ξ₂ (fderiv ℝ Ξ₂ x) (γ 0) :=
    hγ0.symm ▸ ((hcd₂.contDiffAt (hW₂.mem_nhds hxW₂)).differentiableAt one_ne_zero).hasFDerivAt
  have hev : (Ξ₁ ∘ γ) =ᶠ[𝓝 0] (Ξ₂ ∘ γ) := by
    filter_upwards [hγfr, hγd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hW₁.mem_nhds hxW₁),
      hγd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hW₂.mem_nhds hxW₂)] with t htfr htW₁ htW₂
    exact hag (γ t) ⟨⟨htW₁, htW₂⟩, htfr⟩
  exact (hd₁.comp_hasDerivAt 0 hγd).unique ((hd₂.comp_hasDerivAt 0 hγd).congr_of_eventuallyEq hev)

private lemma exists_symm_pos_sqrt {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ K] {m : ℕ} (hm : Module.finrank ℝ K = m) {A : K →ₗ[ℝ] K}
    (hAsymm : A.IsSymmetric) (hApos : ∀ v : K, v ≠ 0 → 0 < inner ℝ (A v) v) :
    ∃ (B Binv : K →ₗ[ℝ] K), B.IsSymmetric ∧ Binv.IsSymmetric ∧
      B ∘ₗ B = A ∧ Binv ∘ₗ B = LinearMap.id ∧ B ∘ₗ Binv = LinearMap.id := by
  let b := hAsymm.eigenvectorBasis hm
  let μ := hAsymm.eigenvalues hm
  have hμ_pos : ∀ i : Fin m, 0 < μ i := fun i ↦ by
    refine eigenvalue_pos_of_pos (hAsymm.hasEigenvalue_eigenvalues hm i) fun v hv ↦ ?_
    simpa [real_inner_comm] using hApos v hv
  let diagMap : (Fin m → ℝ) → (K →ₗ[ℝ] K) := fun c ↦
    b.repr.symm.toLinearEquiv.toLinearMap ∘ₗ
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.constr ℝ
        (fun i ↦ c i • EuclideanSpace.single i (1 : ℝ)) ∘ₗ
      b.repr.toLinearEquiv.toLinearMap
  have hdiag_apply : ∀ (c : Fin m → ℝ) (v : K) (i : Fin m),
      b.repr (diagMap c v) i = c i * b.repr v i := fun c v i ↦ by
    dsimp [diagMap]
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hrep : b.repr v = ∑ j : Fin m, b.repr v j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hrep, map_sum]
    simp only [map_smul]
    simp [Pi.single_apply, mul_comm]
  have hdiag_symm : ∀ c : Fin m → ℝ, (diagMap c).IsSymmetric := fun c x y ↦ by
    rw [← b.repr.inner_map_map (diagMap c x) y, ← b.repr.inner_map_map x (diagMap c y),
      PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, hdiag_apply]
    ring
  have hdiag_comp : ∀ c₁ c₂ : Fin m → ℝ,
      diagMap c₁ ∘ₗ diagMap c₂ = diagMap (fun i ↦ c₁ i * c₂ i) := fun c₁ c₂ ↦ by
    refine LinearMap.ext fun v ↦ b.repr.injective ?_
    ext i; simp [hdiag_apply, mul_assoc]
  have hdiag_one : diagMap (fun _ ↦ 1) = LinearMap.id := by
    refine LinearMap.ext fun v ↦ b.repr.injective ?_
    ext i; simp [hdiag_apply]
  have hdiag_A : diagMap μ = A := by
    refine LinearMap.ext fun v ↦ b.repr.injective ?_
    ext i
    rw [hdiag_apply, hAsymm.eigenvectorBasis_apply_self_apply hm v i]
    rfl
  let B := diagMap (fun i ↦ Real.sqrt (μ i))
  let Binv := diagMap (fun i ↦ (Real.sqrt (μ i))⁻¹)
  refine ⟨B, Binv, hdiag_symm _, hdiag_symm _, ?_, ?_, ?_⟩
  · dsimp [B]; rw [hdiag_comp]
    have hsq : (fun i ↦ Real.sqrt (μ i) * Real.sqrt (μ i)) = μ :=
      funext fun i ↦ Real.mul_self_sqrt (hμ_pos i).le
    rw [hsq, hdiag_A]
  · dsimp [B, Binv]; rw [hdiag_comp]
    have h1 : (fun i ↦ (Real.sqrt (μ i))⁻¹ * Real.sqrt (μ i)) = fun _ ↦ 1 :=
      funext fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hμ_pos i)).ne'
    rw [h1, hdiag_one]
  · dsimp [B, Binv]; rw [hdiag_comp]
    have h1 : (fun i ↦ Real.sqrt (μ i) * (Real.sqrt (μ i))⁻¹) = fun _ ↦ 1 :=
      funext fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hμ_pos i)).ne'
    rw [h1, hdiag_one]

private lemma trace_conj_of_inv {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ K] {B Binv M : K →ₗ[ℝ] K} (hBBinv : B ∘ₗ Binv = LinearMap.id) :
    LinearMap.trace ℝ K (Binv ∘ₗ M ∘ₗ B) = LinearMap.trace ℝ K M := by
  let b := (stdOrthonormalBasis ℝ K).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.trace_eq_matrix_trace ℝ b]
  have hcomp : LinearMap.toMatrix b b (Binv ∘ₗ M ∘ₗ B) =
      LinearMap.toMatrix b b Binv * (LinearMap.toMatrix b b M * LinearMap.toMatrix b b B) := by
    rw [LinearMap.toMatrix_comp b b b Binv (M ∘ₗ B), LinearMap.toMatrix_comp b b b M B]
  have h1 : LinearMap.toMatrix b b B * LinearMap.toMatrix b b Binv = 1 := by
    rw [← LinearMap.toMatrix_comp, hBBinv, LinearMap.toMatrix_id]
  rw [hcomp, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one]

private lemma det_one_sub_smul_conj_of_inv {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [FiniteDimensional ℝ K] {B Binv M : K →ₗ[ℝ] K}
    (hBinvB : Binv ∘ₗ B = LinearMap.id) (hBBinv : B ∘ₗ Binv = LinearMap.id) (s : ℝ) :
    (1 - s • (Binv ∘ₗ M ∘ₗ B)).det = (1 - s • M).det := by
  let b := (stdOrthonormalBasis ℝ K).toBasis
  have hrew : (1 : K →ₗ[ℝ] K) - s • (Binv ∘ₗ M ∘ₗ B) = Binv ∘ₗ (1 - s • M) ∘ₗ B := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [Module.End.one_eq_id, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, map_sub, map_smul]
    have hv : Binv (B v) = v := LinearMap.congr_fun hBinvB v
    rw [hv]
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b, hrew,
    LinearMap.toMatrix_comp b b b Binv ((1 - s • M) ∘ₗ B),
    LinearMap.toMatrix_comp b b b (1 - s • M) B, Matrix.det_mul, Matrix.det_mul]
  have h1 : (LinearMap.toMatrix b b B * LinearMap.toMatrix b b Binv).det = 1 := by
    rw [← LinearMap.toMatrix_comp, hBBinv, LinearMap.toMatrix_id, Matrix.det_one]
  rw [Matrix.det_mul] at h1
  linear_combination (LinearMap.toMatrix b b (1 - s • M)).det * h1

/-- Any `C^1` Cahn–Hoffman extension `Ξ` agreeing with `∇F ∘ ν` along `W ∩ frontier Ω` maps the
tangent space `(ℝ ∙ ν x)ᗮ` into itself at `x ∈ W ∩ frontier Ω`. -/
theorem fderiv_cahnHoffman_mem_orth {n : ℕ} {F : Euc[n + 1] → ℝ}
    (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {Ω W : Set Euc[n + 1]} {ν Ξ : Euc[n + 1] → Euc[n + 1]}
    (hν : IsOutwardUnitNormal Ω ν) {x : Euc[n + 1]} (hx : x ∈ frontier Ω)
    (hW : IsOpen W) (hxW : x ∈ W) (hΞcd : ContDiffOn ℝ 1 Ξ W)
    (hΞag : ∀ y ∈ W ∩ frontier Ω, Ξ y = gradient F (ν y)) :
    ∀ v ∈ (ℝ ∙ ν x)ᗮ, fderiv ℝ Ξ x v ∈ (ℝ ∙ ν x)ᗮ := by
  rcases hν x hx with ⟨hν1, U, hU, hxU, φ, hφcd, hφΩ, hφfr, hg_ne, hνeq⟩
  have hν_ne : ν x ≠ 0 := fun h0 ↦ by simp [h0] at hν1
  let U₀ : Set Euc[n + 1] := {y ∈ U | gradient φ y ≠ 0}
  have hg_cd : ContDiffOn ℝ 1 (gradient φ) U := contDiffOn_gradient_of_isOpen hU hφcd
  have hU₀_open : IsOpen U₀ := hg_cd.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  have hxU₀ : x ∈ U₀ := ⟨hxU, hg_ne⟩
  let ν₀ : Euc[n + 1] → Euc[n + 1] := fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y
  have hν₀_cd : ContDiffOn ℝ 1 ν₀ U₀ := by
    have hgU₀ : ContDiffOn ℝ 1 (gradient φ) U₀ := hg_cd.mono fun _ hy ↦ hy.1
    exact ((hgU₀.norm ℝ fun _ hy ↦ hy.2).inv fun _ hy ↦ norm_ne_zero_iff.mpr hy.2).smul hgU₀
  have hν₀_ag : ∀ y ∈ U₀ ∩ frontier Ω, ν₀ y = ν y := fun y ⟨hyU₀, hyfr⟩ ↦ by
    rcases hν y hyfr with ⟨-, U₂, hU₂, hyU₂, φ₂, hφ₂cd, hφ₂Ω, hφ₂fr, hg₂, hνy⟩
    exact (unitGrad_eq_of_nonpos hyfr hU hyU₀.1 hφcd hφΩ hφfr hyU₀.2 hU₂ hyU₂
      (((hφ₂cd.contDiffAt (hU₂.mem_nhds hyU₂)).differentiableAt (by norm_num)).hasGradientAt)
      hg₂ ((hφ₂fr y hyU₂).mp hyfr) fun z hzU₂ hzcl ↦ by
        by_cases hzi : z ∈ interior Ω
        · exact ((hφ₂Ω z hzU₂).mp (interior_subset hzi)).le
        · exact ((hφ₂fr z hzU₂).mp ⟨hzcl, hzi⟩).le).trans hνy.symm
  let Ξ₀ : Euc[n + 1] → Euc[n + 1] := fun y ↦ gradient F (ν₀ y)
  have hΞ₀_cd : ContDiffOn ℝ 1 Ξ₀ U₀ :=
    (contDiffOn_gradient_anisotropicNorm hconv).comp hν₀_cd fun y hy ↦ by
      have h1 : ‖ν₀ y‖ = 1 := norm_inv_norm_smul hy.2
      intro h0; rw [h0, norm_zero] at h1; norm_num at h1
  intro v hv
  have hΞ_eq : fderiv ℝ Ξ x v = fderiv ℝ Ξ₀ x v :=
    fderiv_cahnHoffman_eq_on_orth hν hx hW hxW hΞcd hU₀_open hxU₀ hΞ₀_cd
      (fun y hy ↦ (hΞag y ⟨hy.1.1, hy.2⟩).trans (by dsimp [Ξ₀]; rw [hν₀_ag y ⟨hy.1.2, hy.2⟩]))
      (inner_eq_zero_of_mem_orth hv)
  have hchain : fderiv ℝ Ξ₀ x = (fderiv ℝ (gradient F) (ν x)).comp (fderiv ℝ ν₀ x) := by
    have hd1 : HasFDerivAt (gradient F) (fderiv ℝ (gradient F) (ν x)) (ν₀ x) :=
      hνeq.symm ▸ (differentiableAt_gradient_anisotropicNorm hconv hν_ne).hasFDerivAt
    have hd2 : HasFDerivAt ν₀ (fderiv ℝ ν₀ x) x :=
      ((hν₀_cd.contDiffAt (hU₀_open.mem_nhds hxU₀)).differentiableAt one_ne_zero).hasFDerivAt
    exact (hd1.comp x hd2).fderiv
  rw [hΞ_eq, hchain, ContinuousLinearMap.comp_apply,
    Submodule.mem_orthogonal_singleton_iff_inner_left]
  exact inner_fderiv_gradient_anisotropicNorm_self_right hF hconv hν_ne _

private lemma weingarten_spectral_package {n : ℕ} {F : Euc[n + 1] → ℝ}
    (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {Ω W : Set Euc[n + 1]} {ν Ξ : Euc[n + 1] → Euc[n + 1]} {HF : Euc[n + 1] → ℝ}
    (hMC : HasAnisotropicMeanCurvature n F Ω ν HF) {x : Euc[n + 1]} (hx : x ∈ frontier Ω)
    (hW : IsOpen W) (hxW : x ∈ W) (hΞcd : ContDiffOn ℝ 1 Ξ W)
    (hΞag : ∀ y ∈ W ∩ frontier Ω, Ξ y = gradient F (ν y)) :
    let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ ν x)ᗮ
    have hmem : ∀ v ∈ K, fderiv ℝ Ξ x v ∈ K :=
      fderiv_cahnHoffman_mem_orth hF hconv hMC.1 hx hW hxW hΞcd hΞag
    ∃ (B Binv S : K →ₗ[ℝ] K),
      let Wop : K →ₗ[ℝ] K := (fderiv ℝ Ξ x).toLinearMap.restrict hmem
      let Wsym : K →ₗ[ℝ] K := B ∘ₗ S ∘ₗ B
      B.IsSymmetric ∧ Binv.IsSymmetric ∧ Wsym.IsSymmetric ∧
      Binv ∘ₗ B = LinearMap.id ∧ B ∘ₗ Binv = LinearMap.id ∧
      Binv ∘ₗ Wop ∘ₗ B = Wsym ∧ Wop = (B ∘ₗ B) ∘ₗ S ∧
      LinearMap.trace ℝ K Wop = HF x ∧
      (∀ v w : K, inner ℝ ((B ∘ₗ B) v) w =
        inner ℝ (fderiv ℝ (gradient F) (ν x) v.val) w.val) ∧
      (∃ U, IsOpen U ∧ x ∈ U ∧ ∃ φ : Euc[n + 1] → ℝ,
        ContDiffOn ℝ 2 φ U ∧ (∀ y ∈ U, y ∈ Ω ↔ φ y < 0) ∧
        (∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0) ∧ gradient φ x ≠ 0 ∧
        ν x = ‖gradient φ x‖⁻¹ • gradient φ x ∧
        ∀ v : K, inner ℝ (S v) v =
          ‖gradient φ x‖⁻¹ * inner ℝ (fderiv ℝ (gradient φ) x v.val) v.val) := by
  intro K hmem
  rcases hMC.1 x hx with ⟨hν1, U, hU, hxU, φ, hφcd, hφΩ, hφfr, hg_ne, hνeq⟩
  have hν_ne : ν x ≠ 0 := fun h0 ↦ by simp [h0] at hν1
  have hg_pos : 0 < ‖gradient φ x‖ := norm_pos_iff.mpr hg_ne
  let U₀ : Set Euc[n + 1] := {y ∈ U | gradient φ y ≠ 0}
  have hg_cd : ContDiffOn ℝ 1 (gradient φ) U := contDiffOn_gradient_of_isOpen hU hφcd
  have hU₀_open : IsOpen U₀ := hg_cd.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  have hxU₀ : x ∈ U₀ := ⟨hxU, hg_ne⟩
  let ν₀ : Euc[n + 1] → Euc[n + 1] := fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y
  have hν₀_cd : ContDiffOn ℝ 1 ν₀ U₀ := by
    have hgU₀ : ContDiffOn ℝ 1 (gradient φ) U₀ := hg_cd.mono fun _ hy ↦ hy.1
    exact ((hgU₀.norm ℝ fun _ hy ↦ hy.2).inv fun _ hy ↦ norm_ne_zero_iff.mpr hy.2).smul hgU₀
  have hν₀_ag : ∀ y ∈ U₀ ∩ frontier Ω, ν₀ y = ν y := fun y ⟨hyU₀, hyfr⟩ ↦ by
    rcases hMC.1 y hyfr with ⟨-, U₂, hU₂, hyU₂, φ₂, hφ₂cd, hφ₂Ω, hφ₂fr, hg₂, hνy⟩
    exact (unitGrad_eq_of_nonpos hyfr hU hyU₀.1 hφcd hφΩ hφfr hyU₀.2 hU₂ hyU₂
      (((hφ₂cd.contDiffAt (hU₂.mem_nhds hyU₂)).differentiableAt (by norm_num)).hasGradientAt)
      hg₂ ((hφ₂fr y hyU₂).mp hyfr) fun z hzU₂ hzcl ↦ by
        by_cases hzi : z ∈ interior Ω
        · exact ((hφ₂Ω z hzU₂).mp (interior_subset hzi)).le
        · exact ((hφ₂fr z hzU₂).mp ⟨hzcl, hzi⟩).le).trans hνy.symm
  let Ξ₀ : Euc[n + 1] → Euc[n + 1] := fun y ↦ gradient F (ν₀ y)
  have hΞ₀_cd : ContDiffOn ℝ 1 Ξ₀ U₀ :=
    (contDiffOn_gradient_anisotropicNorm hconv).comp hν₀_cd fun y hy ↦ by
      have h1 : ‖ν₀ y‖ = 1 := norm_inv_norm_smul hy.2
      intro h0; rw [h0, norm_zero] at h1; norm_num at h1
  have hΞ_eq_orth : ∀ v : Euc[n + 1], inner ℝ (ν x) v = 0 → fderiv ℝ Ξ x v = fderiv ℝ Ξ₀ x v :=
    fun v hv ↦ fderiv_cahnHoffman_eq_on_orth hMC.1 hx hW hxW hΞcd hU₀_open hxU₀ hΞ₀_cd
      (fun y hy ↦ (hΞag y ⟨hy.1.1, hy.2⟩).trans (by dsimp [Ξ₀]; rw [hν₀_ag y ⟨hy.1.2, hy.2⟩])) hv
  have hΞ₀_chain : fderiv ℝ Ξ₀ x = (fderiv ℝ (gradient F) (ν x)).comp (fderiv ℝ ν₀ x) := by
    have hd1 : HasFDerivAt (gradient F) (fderiv ℝ (gradient F) (ν x)) (ν₀ x) :=
      hνeq.symm ▸ (differentiableAt_gradient_anisotropicNorm hconv hν_ne).hasFDerivAt
    have hd2 : HasFDerivAt ν₀ (fderiv ℝ ν₀ x) x :=
      ((hν₀_cd.contDiffAt (hU₀_open.mem_nhds hxU₀)).differentiableAt one_ne_zero).hasFDerivAt
    exact (hd1.comp x hd2).fderiv
  have hA_mem : ∀ v ∈ K, fderiv ℝ (gradient F) (ν x) v ∈ K := fun v _ ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact inner_fderiv_gradient_anisotropicNorm_self_right hF hconv hν_ne v
  have hS_mem : ∀ v ∈ K, fderiv ℝ ν₀ x v ∈ K := fun v _ ↦ by
    have hnorm1 : (fun y ↦ ‖ν₀ y‖ ^ 2) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hU₀_open.mem_nhds hxU₀] with y hy
      rw [norm_inv_norm_smul hy.2, one_pow]
    have hd_ν₀ : HasFDerivAt ν₀ (fderiv ℝ ν₀ x) x :=
      ((hν₀_cd.contDiffAt (hU₀_open.mem_nhds hxU₀)).differentiableAt one_ne_zero).hasFDerivAt
    have hzero_fd :=
      hd_ν₀.norm_sq.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hnorm1)
    have happ := congrArg (fun L : Euc[n + 1] →L[ℝ] ℝ ↦ L v) hzero_fd
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply,
      nsmul_eq_mul, Nat.cast_ofNat] at happ
    have hν0_eq : ν x = ν₀ x := hνeq
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm, hν0_eq]
    exact (mul_eq_zero.mp happ).resolve_left two_ne_zero
  let A : K →ₗ[ℝ] K := (fderiv ℝ (gradient F) (ν x)).toLinearMap.restrict hA_mem
  let S : K →ₗ[ℝ] K := (fderiv ℝ ν₀ x).toLinearMap.restrict hS_mem
  have hS_quad : ∀ v w : K,
      inner ℝ (S v) w = ‖gradient φ x‖⁻¹ * inner ℝ (fderiv ℝ (gradient φ) x v.val) w.val := by
    intro v w
    have hg_d : DifferentiableAt ℝ (gradient φ) x :=
      (hg_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    have hinv_d : DifferentiableAt ℝ (fun y ↦ ‖gradient φ y‖⁻¹) x :=
      (hg_d.norm ℝ hg_ne).inv hg_pos.ne'
    have hfd_ν₀ : fderiv ℝ ν₀ x =
        ‖gradient φ x‖⁻¹ • fderiv ℝ (gradient φ) x +
          (fderiv ℝ (fun y ↦ ‖gradient φ y‖⁻¹) x).smulRight (gradient φ x) :=
      (hinv_d.hasFDerivAt.smul hg_d.hasFDerivAt).fderiv
    have hgw0 : inner ℝ (gradient φ x) w.val = 0 := by
      have hw0 : inner ℝ (ν x) w.val = 0 := inner_eq_zero_of_mem_orth w.property
      have hgrad_eq : gradient φ x = ‖gradient φ x‖ • ν x := by
        rw [hνeq, smul_inv_smul₀ hg_pos.ne']
      rw [hgrad_eq, real_inner_smul_left, hw0, mul_zero]
    change inner ℝ (fderiv ℝ ν₀ x v.val) w.val = _
    rw [hfd_ν₀]
    simp [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
      real_inner_smul_left, hgw0]
  have hS_symm : S.IsSymmetric := fun v w ↦ by
    rw [hS_quad v w,
      fderiv_gradient_symm_of_contDiffAt (hφcd.contDiffAt (hU.mem_nhds hxU)) v.val w.val,
      real_inner_comm _ v.val, ← hS_quad w v, real_inner_comm]
  have hA_symm : A.IsSymmetric := fun v w ↦
    fderiv_gradient_anisotropicNorm_symm hconv hν_ne v.val w.val
  obtain ⟨lam, hlam_pos, hlam⟩ := hconv.exists_hessian_bound
  have hA_pos : ∀ v : K, v ≠ 0 → 0 < inner ℝ (A v) v := fun v hv ↦ by
    have hv1 : v.val ≠ 0 := fun h0 ↦ hv (Subtype.ext h0)
    have horth : inner ℝ (ν x) v.val = 0 := inner_eq_zero_of_mem_orth v.property
    have hge := hessian_anisotropicNorm_orth_pos hF hconv hlam_pos hlam hν_ne horth
    have hFν : 0 < F (ν x) := hF.pos_of_ne_zero hν_ne
    have hpos : 0 < lam * ‖v.val‖ ^ 2 := mul_pos hlam_pos (sq_pos_of_pos (norm_pos_iff.mpr hv1))
    exact pos_of_mul_pos_right (lt_of_lt_of_le hpos hge) hFν.le
  obtain ⟨B, Binv, hBsymm, hBinvsymm, hBB, hBinvB, hBBinv⟩ :=
    exists_symm_pos_sqrt (finrank_orth_unit hν1) hA_symm hA_pos
  let Wop : K →ₗ[ℝ] K := (fderiv ℝ Ξ x).toLinearMap.restrict hmem
  have hWop_eq : Wop = A ∘ₗ S := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    change fderiv ℝ Ξ x v.val = fderiv ℝ (gradient F) (ν x) (fderiv ℝ ν₀ x v.val)
    rw [hΞ_eq_orth v.val (inner_eq_zero_of_mem_orth v.property), hΞ₀_chain,
      ContinuousLinearMap.comp_apply]
  let Wsym : K →ₗ[ℝ] K := B ∘ₗ S ∘ₗ B
  have hWsym_symm : Wsym.IsSymmetric := fun v w ↦ by
    change inner ℝ (B (S (B v))) w = inner ℝ v (B (S (B w)))
    rw [hBsymm _ w, hS_symm (B v) (B w), ← hBsymm v _]
  have hconj : Binv ∘ₗ Wop ∘ₗ B = Wsym := by
    rw [hWop_eq, ← hBB]
    refine LinearMap.ext fun v ↦ ?_
    simpa [Wsym] using LinearMap.congr_fun hBinvB (B (S (B v)))
  have hHF_eq : LinearMap.trace ℝ K Wop = HF x := by
    rcases hMC.2 x hx with ⟨W₂, hW₂, hxW₂, νExt, hνExt_cd, hνExt_ag, hνExt_ne, hHFx⟩
    let Ξ₂ : Euc[n + 1] → Euc[n + 1] := fun y ↦ gradient F (νExt y)
    have hΞ₂_cd : ContDiffOn ℝ 1 Ξ₂ W₂ :=
      (contDiffOn_gradient_anisotropicNorm hconv).comp hνExt_cd hνExt_ne
    let bK := stdOrthonormalBasis ℝ K
    rw [LinearMap.trace_eq_matrix_trace ℝ bK.toBasis, Matrix.trace]
    have htr1 : ∑ i, (LinearMap.toMatrix bK.toBasis bK.toBasis Wop).diag i =
        tangentialTrace (fderiv ℝ Ξ x) (ν x) := by
      rw [tangentialTrace_eq_sum_stdOrthonormalBasis _ hν1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      exact real_inner_comm _ _
    have htr2 : tangentialTrace (fderiv ℝ Ξ x) (ν x) =
        tangentialTrace (fderiv ℝ Ξ₂ x) (ν x) := by
      rw [tangentialTrace_eq_sum_stdOrthonormalBasis _ hν1,
        tangentialTrace_eq_sum_stdOrthonormalBasis _ hν1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have horth_i : inner ℝ (ν x) (bK i).val = 0 := inner_eq_zero_of_mem_orth (bK i).property
      have hfd_i := fderiv_cahnHoffman_eq_on_orth hMC.1 hx hW hxW hΞcd hW₂ hxW₂ hΞ₂_cd
        (fun y hy ↦ (hΞag y ⟨hy.1.1, hy.2⟩).trans (by dsimp [Ξ₂]; rw [hνExt_ag y ⟨hy.1.2, hy.2⟩]))
        horth_i
      rw [hfd_i]
    rw [htr1, htr2, hHFx]; rfl
  refine ⟨B, Binv, S, hBsymm, hBinvsymm, hWsym_symm, hBinvB, hBBinv, hconj, ?_, hHF_eq,
    fun v w ↦ ?_, U, hU, hxU, φ, hφcd, hφΩ, hφfr, hg_ne, hνeq, fun v ↦ hS_quad v v⟩
  · exact hBB ▸ hWop_eq
  · rw [hBB]; rfl

private lemma wulff_quadratic_form_eq {n : ℕ} {F : Euc[n + 1] → ℝ}
    (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {c₀ x u₀ : Euc[n + 1]} {R : ℝ} (hR : 0 < R) (hxR : dualNorm F (x - c₀) = R)
    (hu₀_eq : u₀ = ‖dualNorm F (x - c₀) • gradient (dualNorm F) (x - c₀)‖⁻¹ •
      (dualNorm F (x - c₀) • gradient (dualNorm F) (x - c₀))) :
    let φW : Euc[n + 1] → ℝ :=
      fun y ↦ (1 / 2 : ℝ) * (dualNorm F (y - c₀)) ^ 2 - (1 / 2 : ℝ) * R ^ 2
    let gW : Euc[n + 1] := dualNorm F (x - c₀) • gradient (dualNorm F) (x - c₀)
    let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ u₀)ᗮ
    ∀ {B Binv : K →ₗ[ℝ] K}, B.IsSymmetric → Binv ∘ₗ B = LinearMap.id →
      (∀ v w : K, inner ℝ ((B ∘ₗ B) v) w = inner ℝ (fderiv ℝ (gradient F) u₀ v.val) w.val) →
      ∀ v : K, ‖gW‖⁻¹ * inner ℝ (fderiv ℝ (gradient φW) x (B v).val) (B v).val =
        R⁻¹ * ‖v‖ ^ 2 := by
  intro φW gW K B Binv hBsymm hBinvB hBB v
  have hxc_ne : x - c₀ ≠ 0 := fun h0 ↦ by rw [h0, dualNorm_zero] at hxR; exact hR.ne hxR
  rcases openWulff_defining_package hF hconv c₀ hR with ⟨hφW_cd, -, -, hφW_grad⟩
  have hxx : x ∈ ({c₀}ᶜ : Set Euc[n + 1]) := sub_ne_zero.mp hxc_ne
  have hgW_ne : gW ≠ 0 := (hφW_grad x hxx).2
  have hgW_pos : 0 < ‖gW‖ := norm_pos_iff.mpr hgW_ne
  have hu₀_norm : ‖u₀‖ = 1 := hu₀_eq ▸ norm_inv_norm_smul hgW_ne
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
  let U₀ : Set Euc[n + 1] := {y ∈ ({c₀}ᶜ : Set Euc[n + 1]) | gradient φW y ≠ 0}
  have hgφW_cd : ContDiffOn ℝ 1 (gradient φW) ({c₀}ᶜ) :=
    contDiffOn_gradient_of_isOpen isOpen_compl_singleton hφW_cd
  have hU₀_open : IsOpen U₀ :=
    hgφW_cd.continuousOn.isOpen_inter_preimage isOpen_compl_singleton isOpen_compl_singleton
  have hxU₀ : x ∈ U₀ := ⟨hxx, by rw [(hφW_grad x hxx).1.gradient]; exact hgW_ne⟩
  let νW : Euc[n + 1] → Euc[n + 1] := fun y ↦ ‖gradient φW y‖⁻¹ • gradient φW y
  have hνW_x : νW x = u₀ := by
    have hgx : gradient φW x = dualNorm F (x - c₀) • gradient (dualNorm F) (x - c₀) :=
      (hφW_grad x hxx).1.gradient
    dsimp [νW]; rw [hgx, ← hu₀_eq]
  have hCH_W : (fun y ↦ (dualNorm F (y - c₀))⁻¹ • (y - c₀)) =ᶠ[𝓝 x]
      fun y ↦ gradient F (νW y) := by
    filter_upwards [hU₀_open.mem_nhds hxU₀] with y hy
    have hy_ne : y - c₀ ≠ 0 := sub_ne_zero.mpr hy.1
    have hgy : gradient φW y = dualNorm F (y - c₀) • gradient (dualNorm F) (y - c₀) :=
      (hφW_grad y hy.1).1.gradient
    have hgn : 0 < ‖gradient φW y‖ := norm_pos_iff.mpr hy.2
    rw [hgy] at hgn
    have hdu : 0 < dualNorm F (y - c₀) := (isAnisotropicNorm_dualNorm hF).pos_of_ne_zero hy_ne
    have hg_dual_ne : gradient (dualNorm F) (y - c₀) ≠ 0 := fun h0 ↦ by
      have h1 := anisotropicNorm_gradient_dualNorm hF hconv hy_ne
      rw [h0, hF.map_zero] at h1; norm_num at h1
    dsimp [νW]
    rw [hgy, smul_smul,
      gradient_anisotropicNorm_smul_pos hF hconv hg_dual_ne (mul_pos (inv_pos.mpr hgn) hdu),
      gradient_F_gradient_dualNorm hF hconv hy_ne]
  let w : Euc[n + 1] := (B v).val
  have huw : inner ℝ u₀ w = 0 := inner_eq_zero_of_mem_orth (B v).property
  have hgw0 : inner ℝ gW w = 0 := by
    have hg_eq : gW = ‖gW‖ • u₀ := by rw [hu₀_eq]; exact (smul_inv_smul₀ hgW_pos.ne' gW).symm
    rw [hg_eq, real_inner_smul_left, huw, mul_zero]
  have hνW_cd : ContDiffOn ℝ 1 νW U₀ := by
    have hgU₀ : ContDiffOn ℝ 1 (gradient φW) U₀ := hgφW_cd.mono fun _ hy ↦ hy.1
    exact ((hgU₀.norm ℝ fun _ hy ↦ hy.2).inv fun _ hy ↦ norm_ne_zero_iff.mpr hy.2).smul hgU₀
  have hd_lhs : HasFDerivAt (fun y ↦ gradient F (νW y))
      ((fderiv ℝ (gradient F) u₀).comp (fderiv ℝ νW x)) x := by
    have hd1 : HasFDerivAt (gradient F) (fderiv ℝ (gradient F) u₀) (νW x) :=
      hνW_x ▸ (differentiableAt_gradient_anisotropicNorm hconv hu₀_ne).hasFDerivAt
    have hd2 : HasFDerivAt νW (fderiv ℝ νW x) x :=
      ((hνW_cd.contDiffAt (hU₀_open.mem_nhds hxU₀)).differentiableAt one_ne_zero).hasFDerivAt
    exact hd1.comp x hd2
  have hd_dual : HasFDerivAt (fun y ↦ dualNorm F (y - c₀))
      (InnerProductSpace.toDual ℝ Euc[n + 1] (R⁻¹ • gW)) x := by
    have hgrad_d : gradient (dualNorm F) (x - c₀) = R⁻¹ • gW := by
      dsimp [gW]; rw [hxR, inv_smul_smul₀ hR.ne']
    have hd1 : HasFDerivAt (dualNorm F)
        (InnerProductSpace.toDual ℝ Euc[n + 1] (gradient (dualNorm F) (x - c₀))) (x - c₀) :=
      hasGradientAt_iff_hasFDerivAt.mp
        (((contDiffOn_dualNorm hF hconv).contDiffAt
          (isOpen_compl_singleton.mem_nhds hxc_ne)).differentiableAt (by norm_num)).hasGradientAt
    rw [hgrad_d] at hd1
    exact (hd1.comp x ((hasFDerivAt_id x).sub_const c₀)).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hd_inv : HasFDerivAt (fun y ↦ (dualNorm F (y - c₀))⁻¹)
      (-(R ^ 2)⁻¹ • InnerProductSpace.toDual ℝ Euc[n + 1] (R⁻¹ • gW)) x := by
    have hc := (hasDerivAt_inv (by rw [hxR]; exact hR.ne')).comp_hasFDerivAt x hd_dual
    change HasFDerivAt (fun y ↦ (dualNorm F (y - c₀))⁻¹) _ x at hc
    rw [hxR] at hc
    exact hc.congr_fderiv (by ext z; simp [smul_eq_mul])
  have hd_rhs := hd_inv.smul ((hasFDerivAt_id x).sub_const c₀)
  change HasFDerivAt (fun y ↦ (dualNorm F (y - c₀))⁻¹ • (y - c₀)) _ x at hd_rhs
  have hfd_eq := (hd_lhs.congr_of_eventuallyEq hCH_W).unique hd_rhs
  have happ := congrArg (fun L : Euc[n + 1] →L[ℝ] Euc[n + 1] ↦ L w) hfd_eq
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, hgw0, mul_zero, smul_zero,
    zero_smul, add_zero, hxR] at happ
  have hgφW_d : DifferentiableAt ℝ (gradient φW) x :=
    (hgφW_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hxx)).differentiableAt one_ne_zero
  have hgφW_x : gradient φW x = gW := (hφW_grad x hxx).1.gradient
  have hinv_d : DifferentiableAt ℝ (fun y ↦ ‖gradient φW y‖⁻¹) x :=
    (hgφW_d.norm ℝ (hgφW_x ▸ hgW_ne)).inv (norm_ne_zero_iff.mpr (hgφW_x ▸ hgW_ne))
  have hfd_νW : fderiv ℝ νW x =
      ‖gradient φW x‖⁻¹ • fderiv ℝ (gradient φW) x +
        (fderiv ℝ (fun y ↦ ‖gradient φW y‖⁻¹) x).smulRight (gradient φW x) :=
    (hinv_d.hasFDerivAt.smul hgφW_d.hasFDerivAt).fderiv
  have hSW_mem : fderiv ℝ νW x w ∈ K := by
    have hnorm1 : (fun y ↦ ‖νW y‖ ^ 2) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hU₀_open.mem_nhds hxU₀] with y hy
      rw [norm_inv_norm_smul hy.2, one_pow]
    have hd_νW : HasFDerivAt νW (fderiv ℝ νW x) x :=
      ((hνW_cd.contDiffAt (hU₀_open.mem_nhds hxU₀)).differentiableAt one_ne_zero).hasFDerivAt
    have hzero :=
      hd_νW.norm_sq.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hnorm1)
    have h0w := congrArg (fun L : Euc[n + 1] →L[ℝ] ℝ ↦ L w) hzero
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply,
      nsmul_eq_mul, Nat.cast_ofNat, hνW_x] at h0w
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
    exact (mul_eq_zero.mp h0w).resolve_left two_ne_zero
  let sVec : K := ⟨fderiv ℝ νW x w, hSW_mem⟩
  have hBsq_eq : (B ∘ₗ B) sVec = R⁻¹ • B v := by
    apply Subtype.ext
    refine ext_inner_right ℝ fun z : Euc[n + 1] ↦ ?_
    let zK : K := ⟨z - inner ℝ u₀ z • u₀, mem_orth_sub_inner_smul hu₀_norm z⟩
    have hz_split : z = inner ℝ u₀ z • u₀ + zK.val := by dsimp [zK]; abel
    rw [hz_split, inner_add_right, inner_add_right]
    have h1 : inner ℝ ((B ∘ₗ B) sVec).val (inner ℝ u₀ z • u₀) = 0 := by
      rw [real_inner_smul_right, real_inner_comm,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp ((B ∘ₗ B) sVec).property, mul_zero]
    have h2 : inner ℝ (R⁻¹ • B v).val (inner ℝ u₀ z • u₀) = 0 := by
      rw [real_inner_smul_right, real_inner_comm,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R⁻¹ • B v).property, mul_zero]
    rw [h1, h2, zero_add, zero_add]
    change inner ℝ ((B ∘ₗ B) sVec) zK = inner ℝ (R⁻¹ • B v).val zK.val
    rw [hBB sVec zK]
    change inner ℝ (fderiv ℝ (gradient F) u₀ (fderiv ℝ νW x w)) zK.val = _
    rw [happ]; rfl
  have hBs_eq : B sVec = R⁻¹ • v := by
    have h1 := congrArg Binv hBsq_eq
    have h2 : Binv ((B ∘ₗ B) sVec) = B sVec := LinearMap.congr_fun hBinvB (B sVec)
    have h3 : Binv (R⁻¹ • B v) = R⁻¹ • v := by
      rw [map_smul]; exact congrArg (R⁻¹ • ·) (LinearMap.congr_fun hBinvB v)
    exact h2.symm.trans (h1.trans h3)
  have hinner_s : inner ℝ sVec (B v) = R⁻¹ * ‖v‖ ^ 2 := by
    rw [← hBsymm sVec v, hBs_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hs_eval : inner ℝ sVec (B v) =
      ‖gW‖⁻¹ * inner ℝ (fderiv ℝ (gradient φW) x (B v).val) (B v).val := by
    change inner ℝ (fderiv ℝ νW x w) w = ‖gW‖⁻¹ * inner ℝ (fderiv ℝ (gradient φW) x w) w
    rw [hfd_νW, hgφW_x]
    simp [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
      real_inner_smul_left, hgw0]
  exact hs_eval.symm.trans hinner_s

/-- **Enclosing Wulff Positivity**: on any `C^2` bounded nonempty open set `Ω ⊆ ℝ^{n+1}` (`1 ≤ n`),
there exists a boundary point `x₀ ∈ frontier Ω` where the anisotropic mean curvature is strictly
positive (`0 < HF x₀`). -/
theorem exists_pos_anisotropicMeanCurvature {n : ℕ} (hn : 1 ≤ n)
    {F : Euc[n + 1] → ℝ} (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν : Euc[n + 1] → Euc[n + 1]} {HF : Euc[n + 1] → ℝ}
    (hMC : HasAnisotropicMeanCurvature n F Ω ν HF) :
    ∃ x₀ ∈ frontier Ω, 0 < HF x₀ := by
  have hFstar := isAnisotropicNorm_dualNorm hF
  rcases hΩ.2.2.1 with ⟨c₀, hc₀⟩
  rcases (isCompact_of_isClosed_isBounded isClosed_closure hΩ.2.1.closure).exists_isMaxOn
    ⟨c₀, subset_closure hc₀⟩
    (hFstar.continuous.comp (continuous_id.sub continuous_const)).continuousOn
      with ⟨x₀, hx₀_cl, hx₀_max⟩
  let R : ℝ := dualNorm F (x₀ - c₀)
  rcases Metric.isOpen_iff.mp hΩ.1 c₀ hc₀ with ⟨r₀, hr₀, hball_c⟩
  have hR_pos : 0 < R := by
    let p := c₀ + (r₀ / 2) • e[(0 : Fin (n + 1))]
    have hp_ne : p - c₀ ≠ 0 := by
      rw [show p - c₀ = (r₀ / 2) • e[(0 : Fin (n + 1))] by simp [p]]
      exact smul_ne_zero (half_pos hr₀).ne' (by simp)
    have hpos_p : 0 < dualNorm F (p - c₀) := hFstar.pos_of_ne_zero hp_ne
    have hmem_p : p ∈ closure Ω := subset_closure (hball_c (by
      rw [mem_ball, dist_eq_norm, show p - c₀ = (r₀ / 2) • e[(0 : Fin (n + 1))] by simp [p],
        norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr₀)]
      simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]; linarith))
    exact lt_of_lt_of_le hpos_p (hx₀_max hmem_p)
  have hout : ∀ y : Euc[n + 1], R ≤ dualNorm F (y - c₀) → y ∉ Ω := fun y hy hyΩ ↦ by
    rcases Metric.isOpen_iff.mp hΩ.1 y hyΩ with ⟨ε, hε, hball_y⟩
    have hy_ne : y - c₀ ≠ 0 := fun h0 ↦ by rw [h0, dualNorm_zero] at hy; linarith
    have hy_n : 0 < ‖y - c₀‖ := norm_pos_iff.mpr hy_ne
    let u := ‖y - c₀‖⁻¹ • (y - c₀)
    have hu : ‖u‖ = 1 := norm_inv_norm_smul hy_ne
    let z := y + (ε / 2) • u
    have hz_le : dualNorm F (z - c₀) ≤ R := hx₀_max (subset_closure (hball_y (by
      rw [mem_ball, dist_eq_norm, show z - y = (ε / 2) • u by simp [z],
        norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε), hu, mul_one]; linarith)))
    have hzc : z - c₀ = (1 + (ε / 2) * ‖y - c₀‖⁻¹) • (y - c₀) := by
      dsimp [z, u]; rw [add_sub_right_comm, add_smul, one_smul, smul_smul]
    have hfac : 1 < 1 + (ε / 2) * ‖y - c₀‖⁻¹ :=
      by linarith [mul_pos (half_pos hε) (inv_pos.mpr hy_n)]
    rw [hzc, dualNorm_smul_of_nonneg F (by positivity)] at hz_le
    nlinarith
  have hx₀_fr : x₀ ∈ frontier Ω := ⟨hx₀_cl, fun hi ↦ hout x₀ le_rfl (interior_subset hi)⟩
  rcases hMC.2 x₀ hx₀_fr with ⟨W₂, hW₂, hx₀W₂, νExt, hνExt_cd, hνExt_ag, hνExt_ne, -⟩
  let Ξ : Euc[n + 1] → Euc[n + 1] := fun y ↦ gradient F (νExt y)
  have hΞ_cd : ContDiffOn ℝ 1 Ξ W₂ :=
    (contDiffOn_gradient_anisotropicNorm hconv).comp hνExt_cd hνExt_ne
  rcases weingarten_spectral_package hF hconv hMC hx₀_fr hW₂ hx₀W₂ hΞ_cd
    (fun y hy ↦ by dsimp [Ξ]; rw [hνExt_ag y hy]) with
    ⟨B, Binv, S, hBsymm, -, -, hBinvB, hBBinv, hconj, -, hHF_eq, hBB,
      U, hU, hx₀U, φ, hφcd, hφΩ, hφfr, hg_ne, hνeq, hS_quad⟩
  let φW : Euc[n + 1] → ℝ :=
    fun y ↦ (1 / 2 : ℝ) * (dualNorm F (y - c₀)) ^ 2 - (1 / 2 : ℝ) * R ^ 2
  let gW : Euc[n + 1] := dualNorm F (x₀ - c₀) • gradient (dualNorm F) (x₀ - c₀)
  rcases openWulff_defining_package hF hconv c₀ hR_pos with ⟨hφW_cd, -, -, hφW_grad⟩
  have hxx₀ : x₀ ∈ ({c₀}ᶜ : Set Euc[n + 1]) := fun h0 ↦ by
    have : x₀ = c₀ := h0; simp [R, this] at hR_pos
  have hgW_ne : gW ≠ 0 := (hφW_grad x₀ hxx₀).2
  have hunit_eq : ν x₀ = ‖gW‖⁻¹ • gW := by
    rw [hνeq]
    exact unitGrad_eq_of_nonpos hx₀_fr hU hx₀U hφcd hφΩ hφfr hg_ne isOpen_compl_singleton hxx₀
      (hφW_grad x₀ hxx₀).1 hgW_ne (by simp [R]) fun y _ hycl ↦ by
        have hle : dualNorm F (y - c₀) ≤ R := hx₀_max hycl
        nlinarith [hFstar.nonneg (y - c₀)]
  have hν1 : ‖ν x₀‖ = 1 := (hMC.1 x₀ hx₀_fr).1
  let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ ν x₀)ᗮ
  have hg₁_eq : gradient φ x₀ = ‖gradient φ x₀‖ • ν x₀ := by
    rw [hνeq, smul_inv_smul₀ (norm_pos_iff.mpr hg_ne).ne']
  have hg₂_eq : gradient φW x₀ = ‖gW‖ • ν x₀ := by
    rw [(hφW_grad x₀ hxx₀).1.gradient, hunit_eq, smul_inv_smul₀ (norm_pos_iff.mpr hgW_ne).ne']
  have hw_ge : ∀ v : K, R⁻¹ * ‖v‖ ^ 2 ≤ inner ℝ ((B ∘ₗ S ∘ₗ B) v) v := fun v ↦ by
    have hcomp := hessian_le_of_defining_imp (norm_pos_iff.mpr hg_ne) (norm_pos_iff.mpr hgW_ne)
      hν1 hU hx₀U hφcd ((hφfr x₀ hx₀U).mp hx₀_fr) hg₁_eq
      isOpen_compl_singleton hxx₀ hφW_cd (by simp [R]) hg₂_eq
      (fun y hy hφlt ↦ by
        have hyΩ : y ∈ Ω := (hφΩ y hy.1).mpr hφlt
        have hle : dualNorm F (y - c₀) ≤ R := hx₀_max (subset_closure hyΩ)
        nlinarith [hFstar.nonneg (y - c₀)])
      (inner_eq_zero_of_mem_orth (B v).property)
    have hW_quad := wulff_quadratic_form_eq hF hconv hR_pos rfl hunit_eq hBsymm hBinvB hBB v
    have hB_S : inner ℝ ((B ∘ₗ S ∘ₗ B) v) v = inner ℝ (S (B v)) (B v) := by
      change inner ℝ (B (S (B v))) v = inner ℝ (S (B v)) (B v)
      rw [hBsymm (S (B v)) v]
    rw [hB_S, hS_quad (B v), ← hW_quad]
    exact hcomp
  let bK := stdOrthonormalBasis ℝ K
  have htr_eq : LinearMap.trace ℝ K (B ∘ₗ S ∘ₗ B) = HF x₀ := by
    rw [← hHF_eq, ← hconj, trace_conj_of_inv hBBinv]
  refine ⟨x₀, hx₀_fr, ?_⟩
  rw [← htr_eq, LinearMap.trace_eq_matrix_trace ℝ bK.toBasis, Matrix.trace]
  have hsum : ∑ i, (LinearMap.toMatrix bK.toBasis bK.toBasis (B ∘ₗ S ∘ₗ B)).diag i =
      ∑ i, inner ℝ ((B ∘ₗ S ∘ₗ B) (bK i)) (bK i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    exact real_inner_comm _ _
  rw [hsum]
  have hpos_sum : (n : ℝ) * R⁻¹ ≤ ∑ i, inner ℝ ((B ∘ₗ S ∘ₗ B) (bK i)) (bK i) := by
    calc (n : ℝ) * R⁻¹ = ∑ _i : Fin (Module.finrank ℝ K), R⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_orth_unit hν1,
            nsmul_eq_mul]
      _ ≤ ∑ i, inner ℝ ((B ∘ₗ S ∘ₗ B) (bK i)) (bK i) := Finset.sum_le_sum fun i _ ↦ by
          have hb1 : ‖bK i‖ = 1 := bK.orthonormal.1 i
          simpa [hb1] using hw_ge (bK i)
  exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) (inv_pos.mpr hR_pos)) hpos_sum

/-- Core inscribed Wulff eigenvalue package at `(x, s)`: every eigenvalue `κ_i` of `Wsym` satisfies
`0 ≤ 1 - s * κ_i`, with trace `∑ κ_i = HF x` and `(1 - s • Wop).det = ∏ i, (1 - s * κ_i)`. -/
private lemma inscribed_wulff_eigenvalue_package {n : ℕ} {F : Euc[n + 1] → ℝ}
    (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {Ω W : Set Euc[n + 1]} {ν Ξ : Euc[n + 1] → Euc[n + 1]} {HF : Euc[n + 1] → ℝ}
    (hMC : HasAnisotropicMeanCurvature n F Ω ν HF) {x : Euc[n + 1]} (hx : x ∈ frontier Ω)
    (hW : IsOpen W) (hxW : x ∈ W) (hΞcd : ContDiffOn ℝ 1 Ξ W)
    (hΞag : ∀ y ∈ W ∩ frontier Ω, Ξ y = gradient F (ν y))
    {s : ℝ} (hs : 0 < s)
    (hinsc : {y : Euc[n + 1] | dualNorm F (y - (x - s • gradient F (ν x))) < s} ⊆ Ω) :
    let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ ν x)ᗮ
    have hmem : ∀ v ∈ K, fderiv ℝ Ξ x v ∈ K :=
      fderiv_cahnHoffman_mem_orth hF hconv hMC.1 hx hW hxW hΞcd hΞag
    let Wop : K →ₗ[ℝ] K := (fderiv ℝ Ξ x).toLinearMap.restrict hmem
    ∃ (B Binv Wsym : K →ₗ[ℝ] K) (hWsym : Wsym.IsSymmetric) (hfin : Module.finrank ℝ K = n),
      Binv ∘ₗ B = LinearMap.id ∧ B ∘ₗ Binv = LinearMap.id ∧
      Binv ∘ₗ Wop ∘ₗ B = Wsym ∧
      (∀ i : Fin n, 0 ≤ 1 - s * hWsym.eigenvalues hfin i) ∧
      (∑ i : Fin n, hWsym.eigenvalues hfin i) = HF x ∧
      (1 - s • Wop).det = ∏ i : Fin n, (1 - s * hWsym.eigenvalues hfin i) := by
  intro K hmem Wop
  rcases weingarten_spectral_package hF hconv hMC hx hW hxW hΞcd hΞag with
    ⟨B, Binv, S, hBsymm, -, hWsym_symm, hBinvB, hBBinv, hconj, -, hHF_eq, hBB,
      U, hU, hxU, φ, hφcd, hφΩ, hφfr, hg_ne, hνeq, hS_quad⟩
  have hν1 : ‖ν x‖ = 1 := (hMC.1 x hx).1
  have hν_ne : ν x ≠ 0 := fun h0 ↦ by simp [h0] at hν1
  have hfin : Module.finrank ℝ K = n := finrank_orth_unit hν1
  let c₀ : Euc[n + 1] := x - s • gradient F (ν x)
  have hxc_eq : x - c₀ = s • gradient F (ν x) := by dsimp [c₀]; abel
  have hxs : dualNorm F (x - c₀) = s := by
    rw [hxc_eq, dualNorm_smul_of_nonneg F hs.le, dualNorm_gradient_eq_one hF hconv hν_ne, mul_one]
  let φW : Euc[n + 1] → ℝ :=
    fun y ↦ (1 / 2 : ℝ) * (dualNorm F (y - c₀)) ^ 2 - (1 / 2 : ℝ) * s ^ 2
  let gW : Euc[n + 1] := dualNorm F (x - c₀) • gradient (dualNorm F) (x - c₀)
  rcases openWulff_defining_package hF hconv c₀ hs with ⟨hφW_cd, hφW_in, -, hφW_grad⟩
  have hxx : x ∈ ({c₀}ᶜ : Set Euc[n + 1]) := fun h0 ↦ by
    have : x = c₀ := h0; simp [this] at hxs; exact hs.ne' hxs.symm
  have hgW_eq_ν : gW = (s * (F (ν x))⁻¹) • ν x := by
    dsimp [gW]
    have hg_ne' : gradient F (ν x) ≠ 0 := fun h0 ↦ by
      have h1 := dualNorm_gradient_eq_one hF hconv hν_ne
      rw [h0, dualNorm_zero] at h1; norm_num at h1
    have hsg_ne : s • gradient F (ν x) ≠ 0 := smul_ne_zero hs.ne' hg_ne'
    have hcd1 : DifferentiableAt ℝ (dualNorm F) (s • gradient F (ν x)) :=
      (((contDiffOn_dualNorm hF hconv).contDiffAt
        (isOpen_compl_singleton.mem_nhds hsg_ne)).differentiableAt (by norm_num))
    have hcd2 : DifferentiableAt ℝ (dualNorm F) (gradient F (ν x)) :=
      (((contDiffOn_dualNorm hF hconv).contDiffAt
        (isOpen_compl_singleton.mem_nhds hg_ne')).differentiableAt (by norm_num))
    have hd1 : HasFDerivAt (fun z ↦ dualNorm F (s • z))
        ((fderiv ℝ (dualNorm F) (s • gradient F (ν x))).comp
          (s • ContinuousLinearMap.id ℝ Euc[n + 1])) (gradient F (ν x)) :=
      hcd1.hasFDerivAt.comp (gradient F (ν x)) ((hasFDerivAt_id _).const_smul s)
    have hd2 : HasFDerivAt (fun z ↦ s * dualNorm F z)
        (s • fderiv ℝ (dualNorm F) (gradient F (ν x))) (gradient F (ν x)) :=
      hcd2.hasFDerivAt.const_mul s
    have hfn : (fun z ↦ dualNorm F (s • z)) = fun z ↦ s * dualNorm F z :=
      funext fun z ↦ dualNorm_smul_of_nonneg F hs.le z
    have hfd_eq := (hfn ▸ hd1).unique hd2
    have hgrad_s : gradient (dualNorm F) (s • gradient F (ν x)) =
        gradient (dualNorm F) (gradient F (ν x)) := by
      apply (InnerProductSpace.toDual ℝ Euc[n + 1]).injective
      ext w
      have hw := congrArg (fun L : Euc[n + 1] →L[ℝ] ℝ ↦ L w) hfd_eq
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_eq_mul] at hw
      simpa [toDual_gradient] using mul_left_cancel₀ hs.ne' hw
    rw [hxs, hxc_eq, hgrad_s, gradient_dualNorm_gradient_F hF hconv hν_ne, smul_smul]
  have hFν_pos : 0 < F (ν x) := hF.pos_of_ne_zero hν_ne
  have hgW_norm : ‖gW‖ = s * (F (ν x))⁻¹ := by
    rw [hgW_eq_ν, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hs (inv_pos.mpr hFν_pos)), hν1, mul_one]
  have hunit_eq : ν x = ‖gW‖⁻¹ • gW := by
    rw [hgW_norm, hgW_eq_ν, smul_smul,
      inv_mul_cancel₀ (mul_pos hs (inv_pos.mpr hFν_pos)).ne', one_smul]
  have hg₁_eq : gradient φW x = ‖gW‖ • ν x := by
    rw [(hφW_grad x hxx).1.gradient]
    change gW = ‖gW‖ • ν x
    rw [hgW_norm, hgW_eq_ν]
  have hg₂_eq : gradient φ x = ‖gradient φ x‖ • ν x := by
    rw [hνeq, smul_inv_smul₀ (norm_pos_iff.mpr hg_ne).ne']
  let Wsym : K →ₗ[ℝ] K := B ∘ₗ S ∘ₗ B
  have hw_le : ∀ v : K, inner ℝ (Wsym v) v ≤ s⁻¹ * ‖v‖ ^ 2 := fun v ↦ by
    have hcomp := hessian_le_of_defining_imp
      (by rw [hgW_norm]; positivity) (norm_pos_iff.mpr hg_ne) hν1
      isOpen_compl_singleton hxx hφW_cd (by simp [hxs]) hg₁_eq
      hU hxU hφcd ((hφfr x hxU).mp hx) hg₂_eq
      (fun y hy hlt ↦ le_of_lt ((hφΩ y hy.2).mp (hinsc ((hφW_in y hy.1).mpr hlt))))
      (inner_eq_zero_of_mem_orth (B v).property)
    have hW_quad := wulff_quadratic_form_eq hF hconv hs hxs hunit_eq hBsymm hBinvB hBB v
    have hB_S : inner ℝ (Wsym v) v = inner ℝ (S (B v)) (B v) := by
      change inner ℝ (B (S (B v))) v = inner ℝ (S (B v)) (B v)
      rw [hBsymm (S (B v)) v]
    rw [hB_S, hS_quad (B v), ← hW_quad]
    exact hcomp
  let b := hWsym_symm.eigenvectorBasis hfin
  let eig := hWsym_symm.eigenvalues hfin
  have heig_le : ∀ i : Fin n, 0 ≤ 1 - s * eig i := fun i ↦ by
    have hb1 : ‖b i‖ = 1 := b.orthonormal.1 i
    have hbi := hw_le (b i)
    rw [hWsym_symm.apply_eigenvectorBasis hfin i, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hb1, one_pow, mul_one, mul_one] at hbi
    have hmul := mul_le_mul_of_nonneg_left hbi hs.le
    rw [mul_inv_cancel₀ hs.ne'] at hmul
    change s * eig i ≤ 1 at hmul
    linarith
  have htoMat : ∀ (M : K →ₗ[ℝ] K) (i j : Fin n),
      LinearMap.toMatrix b.toBasis b.toBasis M i j = inner ℝ (b i) (M (b j)) := fun M i j ↦ by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  have hsum_eig : (∑ i : Fin n, eig i) = HF x := by
    rw [← hHF_eq, ← trace_conj_of_inv hBBinv (M := Wop), hconj,
      LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    symm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, htoMat Wsym i i, hWsym_symm.apply_eigenvectorBasis hfin i,
      real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    rfl
  have hdet_eq : (1 - s • Wop).det = ∏ i : Fin n, (1 - s * eig i) := by
    rw [← det_one_sub_smul_conj_of_inv hBinvB hBBinv s, hconj,
      ← LinearMap.det_toMatrix b.toBasis]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis (1 - s • Wsym) =
        Matrix.diagonal (fun i ↦ 1 - s * eig i) := by
      ext i j
      rw [htoMat, Module.End.one_eq_id, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smul_apply, hWsym_symm.apply_eigenvectorBasis hfin j, inner_sub_right,
        real_inner_smul_right, real_inner_smul_right, Matrix.diagonal_apply]
      have hij : inner ℝ (b i) (b j) = if i = j then 1 else 0 :=
        (orthonormal_iff_ite.mp b.orthonormal i j).symm ▸ rfl
      rw [hij]
      change (if i = j then (1 : ℝ) else 0) - s * (eig j * if i = j then 1 else 0) = _
      split_ifs with heq
      · subst heq; ring
      · ring
    rw [hmat, Matrix.det_diagonal]
  exact ⟨B, Binv, Wsym, hWsym_symm, hfin, hBinvB, hBBinv, hconj, heig_le, hsum_eig, hdet_eq⟩

/-- **Inscribed Wulff Determinant Inequality**: if `x ∈ frontier Ω` (`1 ≤ n`) admits an inscribed
open Wulff shape `{y | F_*(y - (x - s • ∇F(ν x))) < s} ⊆ Ω` of radius `s > 0`, then
`s * HF x ≤ n` and `0 ≤ det(Id - s W_x^F) ≤ (1 - s * HF x / n) ^ n`. -/
theorem inscribed_wulff_det_bound {n : ℕ} (hn : 1 ≤ n) {F : Euc[n + 1] → ℝ}
    (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {Ω W : Set Euc[n + 1]} {ν Ξ : Euc[n + 1] → Euc[n + 1]} {HF : Euc[n + 1] → ℝ}
    (hMC : HasAnisotropicMeanCurvature n F Ω ν HF) {x : Euc[n + 1]} (hx : x ∈ frontier Ω)
    (hW : IsOpen W) (hxW : x ∈ W) (hΞcd : ContDiffOn ℝ 1 Ξ W)
    (hΞag : ∀ y ∈ W ∩ frontier Ω, Ξ y = gradient F (ν y))
    {s : ℝ} (hs : 0 < s)
    (hinsc : {y : Euc[n + 1] | dualNorm F (y - (x - s • gradient F (ν x))) < s} ⊆ Ω) :
    let hmem := fderiv_cahnHoffman_mem_orth hF hconv hMC.1 hx hW hxW hΞcd hΞag
    let Wop := (fderiv ℝ Ξ x).toLinearMap.restrict hmem
    s * HF x ≤ (n : ℝ) ∧ 0 ≤ (1 - s • Wop).det ∧
      (1 - s • Wop).det ≤ (1 - s * HF x / (n : ℝ)) ^ n := by
  intro hmem Wop
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases inscribed_wulff_eigenvalue_package hF hconv hMC hx hW hxW hΞcd hΞag hs hinsc with
    ⟨_, _, Wsym, hWsym, hfin, -, -, -, heig_nn, hsum_eig, hdet_eq⟩
  let z : Fin n → ℝ := fun i ↦ 1 - s * hWsym.eigenvalues hfin i
  have hsum_z : (∑ i : Fin n, z i) = (n : ℝ) - s * HF x := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsum_eig]
  have hsum_nn : 0 ≤ (n : ℝ) - s * HF x := hsum_z ▸ Finset.sum_nonneg fun i _ ↦ heig_nn i
  have hsHF_le : s * HF x ≤ (n : ℝ) := by linarith
  have hdet_nn : 0 ≤ (1 - s • Wop).det :=
    hdet_eq ▸ Finset.prod_nonneg fun i _ ↦ heig_nn i
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ((n : ℝ)⁻¹ : ℝ) :=
    fun _ _ ↦ inv_nonneg.mpr hn_pos.le
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), ((n : ℝ)⁻¹ : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n ↦ (n : ℝ)⁻¹) z
    hw_nn hw_sum (fun i _ ↦ heig_nn i)
  have hrhs : (∑ i : Fin n, (n : ℝ)⁻¹ * z i) = 1 - s * HF x / (n : ℝ) := by
    rw [← Finset.mul_sum, hsum_z]
    field_simp [hn_pos.ne']
  rw [hrhs] at hamgm
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (heig_nn i) _) hamgm n
  have hlhs : (∏ i : Fin n, z i ^ ((n : ℝ)⁻¹)) ^ n = ∏ i : Fin n, z i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast (z i ^ ((n : ℝ)⁻¹)) n, ← Real.rpow_mul (heig_nn i),
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  rw [hlhs, ← hdet_eq] at hpow
  exact ⟨hsHF_le, hdet_nn, hpow⟩

/-- **Inscribed Wulff Equality Umbilicity**: if `s > 0`, `s * HF x < n`,
`{y | F_*(y - (x - s • ∇F(ν x))) < s} ⊆ Ω`, and `det(Id - s W_x^F) = (1 - s * HF x / n) ^ n`,
then `fderiv ℝ Ξ x v = (HF x / n) • v` for every tangent vector `v ∈ (ℝ ∙ ν x)ᗮ`. -/
theorem inscribed_wulff_umbilic_of_det_eq {n : ℕ} (hn : 1 ≤ n) {F : Euc[n + 1] → ℝ}
    (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {Ω W : Set Euc[n + 1]} {ν Ξ : Euc[n + 1] → Euc[n + 1]} {HF : Euc[n + 1] → ℝ}
    (hMC : HasAnisotropicMeanCurvature n F Ω ν HF) {x : Euc[n + 1]} (hx : x ∈ frontier Ω)
    (hW : IsOpen W) (hxW : x ∈ W) (hΞcd : ContDiffOn ℝ 1 Ξ W)
    (hΞag : ∀ y ∈ W ∩ frontier Ω, Ξ y = gradient F (ν y))
    {s : ℝ} (hs : 0 < s) (hs_lt : s * HF x < (n : ℝ))
    (hinsc : {y : Euc[n + 1] | dualNorm F (y - (x - s • gradient F (ν x))) < s} ⊆ Ω)
    (hdet : (1 - s • ((fderiv ℝ Ξ x).toLinearMap.restrict
        (fderiv_cahnHoffman_mem_orth hF hconv hMC.1 hx hW hxW hΞcd hΞag))).det =
      (1 - s * HF x / (n : ℝ)) ^ n) :
    ∀ v ∈ (ℝ ∙ ν x)ᗮ, fderiv ℝ Ξ x v = (HF x / (n : ℝ)) • v := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmean_pos : 0 < 1 - s * HF x / (n : ℝ) := by
    have hdiv : s * HF x / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hs_lt
    linarith
  rcases inscribed_wulff_eigenvalue_package hF hconv hMC hx hW hxW hΞcd hΞag hs hinsc with
    ⟨B, Binv, Wsym, hWsym, hfin, hBinvB, hBBinv, hconj, heig_nn, hsum_eig, hdet_eq⟩
  let z : Fin n → ℝ := fun i ↦ 1 - s * hWsym.eigenvalues hfin i
  have hprod_eq : ∏ i : Fin n, z i = (1 - s * HF x / (n : ℝ)) ^ n := hdet_eq.symm.trans hdet
  have hgeom_eq : ∏ i : Fin n, z i ^ ((n : ℝ)⁻¹) = 1 - s * HF x / (n : ℝ) := by
    have hlhs : (∏ i : Fin n, z i ^ ((n : ℝ)⁻¹)) ^ n = ∏ i : Fin n, z i := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast (z i ^ ((n : ℝ)⁻¹)) n, ← Real.rpow_mul (heig_nn i),
        inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
    exact (pow_left_inj₀ (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (heig_nn i) _)
      hmean_pos.le (by omega)).mp (hlhs.trans hprod_eq)
  have hsum_z : (∑ i : Fin n, (n : ℝ)⁻¹ * z i) = 1 - s * HF x / (n : ℝ) := by
    have hz_sum : (∑ i : Fin n, z i) = (n : ℝ) - s * HF x := by
      simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsum_eig]
    rw [← Finset.mul_sum, hz_sum]
    field_simp [hn_pos.ne']
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < ((n : ℝ)⁻¹ : ℝ) :=
    fun _ _ ↦ inv_pos.mpr hn_pos
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), ((n : ℝ)⁻¹ : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']
  have hall_z := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' (s := Finset.univ)
    (fun _ : Fin n ↦ (n : ℝ)⁻¹) z hw_pos hw_sum (fun i _ ↦ heig_nn i)).mp
      (hgeom_eq.trans hsum_z.symm)
  have hall_eig : ∀ j : Fin n, hWsym.eigenvalues hfin j = HF x / (n : ℝ) := fun j ↦ by
    have hj : 1 - s * hWsym.eigenvalues hfin j = 1 - s * HF x / (n : ℝ) :=
      (hall_z j (Finset.mem_univ j)).trans hsum_z
    rw [mul_div_assoc] at hj
    have hmul : s * hWsym.eigenvalues hfin j = s * (HF x / (n : ℝ)) := by linarith
    exact mul_left_cancel₀ hs.ne' hmul
  let b := hWsym.eigenvectorBasis hfin
  have hWsym_id : Wsym = (HF x / (n : ℝ)) • LinearMap.id := by
    refine LinearMap.ext fun u ↦ b.repr.injective ?_
    ext j
    rw [hWsym.eigenvectorBasis_apply_self_apply hfin u j, hall_eig j]
    simp [b]
  let hmem := fderiv_cahnHoffman_mem_orth hF hconv hMC.1 hx hW hxW hΞcd hΞag
  let Wop := (fderiv ℝ Ξ x).toLinearMap.restrict hmem
  have hBBinv_app : ∀ w, B (Binv w) = w := fun w ↦ LinearMap.congr_fun hBBinv w
  have hWop_id : Wop = (HF x / (n : ℝ)) • LinearMap.id := by
    refine LinearMap.ext fun u ↦ ?_
    have h1 := congrArg (fun L : (ℝ ∙ ν x)ᗮ →ₗ[ℝ] (ℝ ∙ ν x)ᗮ ↦ B (L (Binv u))) hconj
    dsimp only [LinearMap.comp_apply] at h1
    rw [hBBinv_app (Wop (B (Binv u))), hBBinv_app u, hWsym_id, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul, hBBinv_app u] at h1
    exact h1
  intro v hv
  have hu := congrArg Subtype.val (LinearMap.congr_fun hWop_id ⟨v, hv⟩)
  simpa [Wop] using hu

end HypersurfaceRigidity
