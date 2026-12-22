/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.JacobiIdentity

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Schur-Complement Patching for Monge–Ampère Higher Regularity

This module establishes the local-to-global `C^{k+1,α} → C^{k+2,α}` (`k ∈ {1, 2}`) nonlinear
patching step for classical uniformly elliptic solutions of `mongeAmpereDet u = g` on a bounded
uniformly convex `C⁵` domain `Ω ⊆ ℝ^{m+1}` (uniformly for all `m : ℕ`, including `m = 0`):

1. **Reusable `LocalCkHolder` / `DomainCkHolderSpace` bridges**:
   - `localCkHolder_of_contDiffOn_succ_bound`: `C^{k+1}` derivative bounds on a bounded convex
     open set yield `LocalCkHolder k γ` for any `γ ≤ 1`.
   - `exists_localCkHolder_of_contDiff_global`: global `C^{k+1}` maps restrict to
     `LocalCkHolder k α` on any bounded open set.
   - `exists_domainCkHolder_of_localCkHolder`: wraps any `LocalCkHolder k α B K g Ω` into
     `DomainCkHolderSpace k α ⟨Ω, hΩ.isOpen⟩ ℝ` with explicit norm bound `(k + 1) * B + K`.
2. **Local Monge–Ampère Schur-complement patch (`exists_local_mongeAmpere_patch`)**:
   - At an interior point `x₀ ∈ Ω`, recovers `LocalCkHolder (k + 2) α` directly from `m + 1`
     interior coordinate shifts via `LocalCkHolder.of_partials`.
   - At a boundary point `x₀ ∈ frontier Ω`, pulls back to a flattened `C⁵` `GraphBoundaryChart`,
     expresses the pulled-back Hessian determinant via `det_chartHessian`, solves for the pure
     normal second partial `∂_{00} (u ∘ c.Φ)` algebraically using `entry_zero_zero_eq_schur`,
     applies `localCkHolder_of_tangential_and_normal`, and pulls back via sharp
     `LocalCkHolder.comp_succ`.
3. **Global shift-derivative cover (`exists_mongeAmpere_shift_cover`)**:
   - Extracts a finite cover of compact `closure Ω` and patches local `LocalCkHolder (k + 2) α`
     bounds into `DomainCkHolderSpace (k + 2) α` via `exists_domainCkHolder_of_local_cover`.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass det_mongeAmpereHessian
  mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_isSymm)
open Metric Set Topology
open scoped ContDiff Matrix NNReal

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.MongeAmpere

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Section 1: Reusable `LocalCkHolder` and `DomainCkHolderSpace` bridges -/

section Helpers

/-- On a bounded convex open set `W`, `ContDiffOn ℝ (k + 1) f W` with derivative bounds `≤ B`
through order `k + 1` implies `LocalCkHolder k γ B (B * diam(W)^(1-γ)) f W` for EVERY `γ ≤ 1`. -/
theorem localCkHolder_of_contDiffOn_succ_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {γ B : ℝ≥0} {W : Set E}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W) (hγ1 : γ ≤ 1)
    {f : E → F} (hf_cd : ContDiffOn ℝ (k + 1) f W)
    (hf_bnd : ∀ r ≤ k + 1, ∀ x ∈ W, ‖iteratedFDeriv ℝ r f x‖ ≤ B) :
    LocalCkHolder k γ B (B * (Metric.diam W).toNNReal ^ ((1 : ℝ) - γ)) f W := by
  have hlip : LipschitzOnWith B (iteratedFDeriv ℝ k f) W := by
    refine hW_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun x ↦ (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F)
        (iteratedFDeriv ℝ (k + 1) f x)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hdiff := ((hf_cd.differentiableOn_iteratedFDerivWithin (m := k)
        (by exact_mod_cast Nat.lt_succ_self k) hW_open.uniqueDiffOn x hx).differentiableAt
        (hW_open.mem_nhds hx)).hasFDerivAt
      have heq : iteratedFDerivWithin ℝ k f W =ᶠ[𝓝 x] iteratedFDeriv ℝ k f :=
        Filter.eventually_of_mem (hW_open.mem_nhds hx) fun y hy ↦
          iteratedFDerivWithin_of_isOpen k hW_open hy
      have h1 := hdiff.congr_of_eventuallyEq heq.symm
      rw [heq.fderiv_eq, fderiv_iteratedFDeriv, Function.comp_apply] at h1
      exact h1.hasFDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnNorm,
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).norm_map]
      exact hf_bnd (k + 1) le_rfl x hx
  exact
    { contDiffOn := hf_cd.of_le (by exact_mod_cast Nat.le_succ k)
      norm_le := fun r hr x hx ↦ hf_bnd r (hr.trans (Nat.le_succ k)) x hx
      holder := holderOnWith_of_lipschitzOnWith_bounded hW_bdd hγ1 hlip }

/-- Variant of `LocalCkHolder.of_succ` permitting an arbitrary target exponent `γ ≤ 1`
(including `γ > α`). -/
theorem localCkHolder_of_succ_exp
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {α γ B K : ℝ≥0} {W : Set E}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W) (hγ1 : γ ≤ 1)
    {f : E → F} (hf : LocalCkHolder (k + 1) α B K f W) :
    LocalCkHolder k γ B (B * (Metric.diam W).toNNReal ^ ((1 : ℝ) - γ)) f W :=
  localCkHolder_of_contDiffOn_succ_bound hW_open hW_conv hW_bdd hγ1 hf.contDiffOn hf.norm_le

/-- Any globally `C^{k+1}` function restricts to `LocalCkHolder k α` on any bounded subset `Ω`. -/
theorem exists_localCkHolder_of_contDiff_global {m k : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_bdd : Bornology.IsBounded Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1) {f : EuclideanSpace ℝ (Fin (m + 1)) → F}
    (hf : ContDiff ℝ (k + 1) f) :
    ∃ B K : ℝ≥0, LocalCkHolder k α B K f Ω := by
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
  obtain ⟨B, K, hball⟩ := LocalCkHolder.exists_of_contDiffOn_closedBall (α := α)
    (W := univ) isOpen_univ (subset_univ (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    hα1 hf.contDiffOn
  exact ⟨B, K, hball.mono hR le_rfl le_rfl⟩

/-- Any `LocalCkHolder k α B K g Ω` on a bounded convex open set `Ω` (`0 < α`) extends uniquely
to an element `v : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ` agreeing with `g` on `Ω` and
obeying `‖v‖ ≤ (k + 1) * B + K`. -/
theorem exists_domainCkHolder_of_localCkHolder {m k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {α B K : ℝ≥0} (hα : 0 < α)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg : LocalCkHolder k α B K g Ω) :
    ∃ v : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ,
      (∀ x (hx : x ∈ Ω), v ⟨x, subset_closure hx⟩ = g x) ∧
      ‖v‖ ≤ ((k + 1 : ℕ) : ℝ) * (B : ℝ) + (K : ℝ) := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Ω, hΩ_open⟩
  have hbdd : ∀ i ≤ k, ∃ C, ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ‖iteratedFDeriv ℝ i g x‖ ≤ C :=
    fun i hi ↦ ⟨(B : ℝ), fun x hx ↦ hg.norm_le i hi x hx⟩
  let v : DomainCkHolderSpace k α U ℝ :=
    DomainCkHolderSpace.ofContDiffOn hΩ_conv g hg.contDiffOn hbdd hα hg.holder
  have hv_eq : ∀ x (hx : x ∈ Ω), v ⟨x, subset_closure hx⟩ = g x := fun x hx ↦
    DomainCkHolderSpace.ofContDiffOn_apply_of_mem hΩ_conv g hg.contDiffOn hbdd hα hg.holder hx
  have hv_loc : LocalCkHolder k α B K v.toAmbientFun Ω :=
    hg.congr hΩ_open fun x hx ↦ by
      rw [v.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
        hv_eq x hx]
  exact ⟨v, hv_eq, norm_domainCkHolder_le_of_localCkHolder hΩ_open v hv_loc⟩

private lemma opNorm_ev_pair_le_one {m : ℕ} (p q : Fin (m + 1)) :
    ‖((ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single q (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] Euc m)
        (EuclideanSpace.single p (1 : ℝ))))‖₊ ≤ 1 := by
  have hp : ‖EuclideanSpace.single p (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hq : ‖EuclideanSpace.single q (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
  rw [one_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.apply_apply]
  calc ‖B (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)‖
      ≤ ‖B (EuclideanSpace.single p 1)‖ * ‖EuclideanSpace.single q (1 : ℝ)‖ :=
        (B _).le_opNorm _
    _ = ‖B (EuclideanSpace.single p 1)‖ := by rw [hq, mul_one]
    _ ≤ ‖B‖ * ‖EuclideanSpace.single p (1 : ℝ)‖ := B.le_opNorm _
    _ = ‖B‖ := by rw [hp, mul_one]

private lemma opNorm_ev_coord_le_one {m : ℕ} (i p : Fin (m + 1)) :
    ‖((EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ (Euc m)
        (EuclideanSpace.single p (1 : ℝ))))‖₊ ≤ 1 := by
  have hp : ‖EuclideanSpace.single p (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
  rw [one_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have h1 : ‖A (EuclideanSpace.single p 1) i‖ ≤ ‖A (EuclideanSpace.single p 1)‖ :=
    PiLp.norm_apply_le _ i
  calc ‖(EuclideanSpace.proj i) (A (EuclideanSpace.single p 1))‖
      = ‖A (EuclideanSpace.single p 1) i‖ := rfl
    _ ≤ ‖A (EuclideanSpace.single p 1)‖ := h1
    _ ≤ ‖A‖ * ‖EuclideanSpace.single p (1 : ℝ)‖ := A.le_opNorm _
    _ = ‖A‖ := by rw [hp, mul_one]

private lemma nnnorm_single_one {m : ℕ} (p : Fin (m + 1)) :
    ‖EuclideanSpace.single p (1 : ℝ)‖₊ = 1 := by
  rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one]
  simp [PiLp.norm_single]

end Helpers

/-! ## Section 2: Local Monge–Ampère Schur-complement regularity patch -/

section NormalSchurPatch

/-- **Boundary chart Schur-complement regularity patch** (`1 ≤ k ≤ 2`): given a `C⁵`
`GraphBoundaryChart` around `x₀ ∈ frontier Ω`, lifts `LocalCkHolder (k + 1) α` regularity of `u`
and its tangential chart derivatives `∂_p (u ∘ c.Φ)` (`p ≠ 0`) plus `LocalCkHolder k α` regularity
of `g = mongeAmpereDet u` and uniform ellipticity of `mongeAmpereHessian u` to
`LocalCkHolder (k + 2) α` on `ball x₀ r_x ∩ Ω` using the exact Schur-complement formula
`entry_zero_zero_eq_schur`. Works uniformly for all `m : ℕ` (including `m = 0`). -/
private lemma exists_boundary_mongeAmpere_patch {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    {Ω : Set (Euc m)} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {x₀ : Euc m} (c : GraphBoundaryChart m 5 Ω x₀) {α : ℝ≥0} (hα1 : α ≤ 1) :
    let r₀ : ℝ := c.R / 4
    ∃ (r_x : ℝ) (_ : 0 < r_x),
      ∀ {lam_H Lam_H : ℝ}, 0 < lam_H → lam_H ≤ Lam_H →
        ∀ (B_u K_u B_t K_t B_g K_g : ℝ≥0),
          ∃ B_out K_out : ℝ≥0,
            ∀ {u g : Euc m → ℝ},
              UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
              LocalCkHolder (k + 1) α B_u K_u u Ω →
              LocalCkHolder k α B_g K_g g Ω →
              (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
              (∀ p : Fin (m + 1), p ≠ 0 →
                LocalCkHolder (k + 1) α B_t K_t
                  (fun z ↦ fderiv ℝ (u ∘ c.Φ) z (EuclideanSpace.single p 1))
                  (halfBallOpen m r₀ : Set (Euc m))) →
              LocalCkHolder (k + 2) α B_out K_out u (ball x₀ r_x ∩ Ω) := by
  let r₀ : ℝ := c.R / 4
  have hr₀_pos : 0 < r₀ := by positivity [c.R_pos]
  have hr₀_lt : r₀ < c.R := by dsimp only [r₀]; linarith [c.R_pos]
  have hr₀_R : r₀ ≤ c.R := hr₀_lt.le
  let W : Set (Euc m) := halfBallOpen m r₀
  let W_amb : Set (Euc m) := c.Φ '' W
  have hW_open : IsOpen W := (halfBallOpen m r₀).isOpen
  have hW_conv : Convex ℝ W := Sb.convex_halfBallOpen
  have hW_bdd : Bornology.IsBounded W := isBounded_ball.subset inter_subset_left
  have hWamb_open : IsOpen W_amb :=
    Sb.GraphBoundaryChart.isOpen_image_halfBallOpen hΩ.isOpen c hr₀_R
  have hWamb_sub_Ω : W_amb ⊆ Ω := by
    rw [show W_amb = c.Φ '' ball 0 r₀ ∩ Ω from
      Sb.GraphBoundaryChart.image_halfBallOpen_eq c hr₀_R]
    exact inter_subset_right
  have hsub_r0 : closedBall (0 : Euc m) r₀ ⊆ ball 0 c.R := closedBall_subset_ball hr₀_lt
  have hmaps_Φ : MapsTo c.Φ W W_amb := mapsTo_image c.Φ W
  have hx0_mem : x₀ ∈ c.Φ '' ball 0 r₀ := ⟨0, mem_ball_self hr₀_pos, c.Φ_zero⟩
  obtain ⟨r_open, hr_open, hball_sub⟩ :=
    Metric.isOpen_iff.1 (c.isOpen_image_ball hr₀_R) x₀ hx0_mem
  let r_x : ℝ := r_open / 2
  have hr_x_pos : 0 < r_x := half_pos hr_open
  have hcb_sub_img : closedBall x₀ r_x ⊆ c.Φ '' ball 0 r₀ :=
    (closedBall_subset_ball (half_lt_self hr_open)).trans hball_sub
  have hcb_sub_V : closedBall x₀ r_x ⊆ c.V :=
    hcb_sub_img.trans (fun _ ⟨z, hz, hy⟩ ↦ hy ▸ c.mapsTo_Φ (ball_subset_ball hr₀_R hz))
  have hmaps_Ψ_ball : MapsTo c.Ψ (ball x₀ r_x) (ball 0 r₀) := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := hcb_sub_img (ball_subset_closedBall hy)
    rw [c.leftInvOn (ball_subset_ball hr₀_R hz)]
    exact hz
  let W_x : Set (Euc m) := ball x₀ r_x ∩ Ω
  have hWx_open : IsOpen W_x := isOpen_ball.inter hΩ.isOpen
  have hWx_conv : Convex ℝ W_x := (convex_ball x₀ r_x).inter hΩ.convex
  have hWx_bdd : Bornology.IsBounded W_x := isBounded_ball.subset inter_subset_left
  have hmaps_Ψ_Wx : MapsTo c.Ψ W_x W := fun y hy ↦
    ⟨hmaps_Ψ_ball hy.1, (c.mapsTo_Ψ_inter ⟨hcb_sub_V (ball_subset_closedBall hy.1), hy.2⟩).2⟩
  -- Chart derivative bounds on `W` and `W_x` (independent of `u`, `g`, `lam_H`, `Lam_H`).
  have hDΦ_cd4 : ContDiffOn ℝ 4 (fderiv ℝ c.Φ) (ball 0 c.R) :=
    c.contDiffOn_Φ.fderiv_of_isOpen isOpen_ball (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)
  have hDΦ_cd : ContDiffOn ℝ (k + 1) (fderiv ℝ c.Φ) (ball 0 c.R) :=
    hDΦ_cd4.of_le (by exact_mod_cast (by omega : k + 1 ≤ 4))
  obtain ⟨B_DΦ, K_DΦ, hDΦ_ball⟩ :=
    LocalCkHolder.exists_of_contDiffOn_closedBall (α := α) isOpen_ball hsub_r0 hα1 hDΦ_cd
  have hDΦ_W : LocalCkHolder k α B_DΦ K_DΦ (fderiv ℝ c.Φ) W :=
    hDΦ_ball.mono inter_subset_left le_rfl le_rfl
  have hD2Φ_cd3 : ContDiffOn ℝ 3 (fderiv ℝ (fderiv ℝ c.Φ)) (ball 0 c.R) :=
    hDΦ_cd4.fderiv_of_isOpen isOpen_ball (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)
  have hD2Φ_cd : ContDiffOn ℝ (k + 1) (fderiv ℝ (fderiv ℝ c.Φ)) (ball 0 c.R) :=
    hD2Φ_cd3.of_le (by exact_mod_cast (by omega : k + 1 ≤ 3))
  obtain ⟨B_D2Φ, K_D2Φ, hD2Φ_ball⟩ :=
    LocalCkHolder.exists_of_contDiffOn_closedBall (α := α) isOpen_ball hsub_r0 hα1 hD2Φ_cd
  have hD2Φ_W : LocalCkHolder k α B_D2Φ K_D2Φ (fderiv ℝ (fderiv ℝ c.Φ)) W :=
    hD2Φ_ball.mono inter_subset_left le_rfl le_rfl
  have hDΨ_cd4 : ContDiffOn ℝ 4 (fderiv ℝ c.Ψ) c.V :=
    c.contDiffOn_Ψ.fderiv_of_isOpen c.isOpen_V (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)
  have hDΨ_k1_cd : ContDiffOn ℝ ((k + 1) + 1) (fderiv ℝ c.Ψ) c.V :=
    hDΨ_cd4.of_le (by exact_mod_cast (by omega : (k + 1) + 1 ≤ 4))
  obtain ⟨B_DΨ, K_DΨ, hDΨ_ball⟩ :=
    LocalCkHolder.exists_of_contDiffOn_closedBall (α := α) c.isOpen_V hcb_sub_V hα1 hDΨ_k1_cd
  have hDΨ_Wx : LocalCkHolder (k + 1) α B_DΨ K_DΨ (fderiv ℝ c.Ψ) W_x :=
    hDΨ_ball.mono inter_subset_left le_rfl le_rfl
  let L_Φ : ℝ≥0 := c.L.toNNReal
  let L_Ψ : ℝ≥0 := c.L'.toNNReal
  have hΦ_lip : LipschitzOnWith L_Φ c.Φ W := by
    refine hW_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := fderiv ℝ c.Φ)
      (fun z hz ↦ (((c.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero z
        (ball_subset_ball hr₀_R hz.1)).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball hr₀_R hz.1))).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (c.norm_fderiv_Φ_le z (ball_subset_ball hr₀_R hz.1)).trans
          (Real.le_coe_toNNReal _))
  have hΨ_lip : LipschitzOnWith L_Ψ c.Ψ W_x := by
    refine hWx_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := fderiv ℝ c.Ψ)
      (fun y hy ↦ (((c.contDiffOn_Ψ.of_le (by norm_num)).differentiableOn one_ne_zero y
        (hcb_sub_V (ball_subset_closedBall hy.1))).differentiableAt
          (c.isOpen_V.mem_nhds (hcb_sub_V (ball_subset_closedBall hy.1)))).hasFDerivAt
          |>.hasFDerivWithinAt)
      (fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (c.norm_fderiv_Ψ_le y (hcb_sub_V (ball_subset_closedBall hy.1))).trans
          (Real.le_coe_toNNReal _))
  have hΦ_cdk1 : ContDiffOn ℝ (k + 1) c.Φ W :=
    (c.contDiffOn_Φ.of_le (by exact_mod_cast (by omega : k + 1 ≤ 5))).mono
      (fun _ hz ↦ ball_subset_ball hr₀_R hz.1)
  have hΦ_cdk : ContDiffOn ℝ k c.Φ W :=
    hΦ_cdk1.of_le (by exact_mod_cast Nat.le_succ k)
  have hΨ_cdk2 : ContDiffOn ℝ ((k + 1) + 1) c.Ψ W_x :=
    (c.contDiffOn_Ψ.of_le (by exact_mod_cast (by omega : (k + 1) + 1 ≤ 5))).mono
      (fun _ hy ↦ hcb_sub_V (ball_subset_closedBall hy.1))
  -- Jacobian entry bounds on `W`.
  have hJ_ent : ∀ i p : Fin (m + 1),
      LocalCkHolder k α B_DΦ K_DΦ (fun z ↦ jacMat c.Φ z i p) W := fun i p ↦ by
    let ev : (Euc m →L[ℝ] Euc m) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp
        (ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single p (1 : ℝ)))
    have hev : ‖ev‖₊ ≤ 1 := opNorm_ev_coord_le_one i p
    have h1 := (hDΦ_W.comp_clm hW_open ev).mono Subset.rfl
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right hev (zero_le (a := B_DΦ)))
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right hev (zero_le (a := K_DΦ)))
    exact h1.congr hW_open fun z _ ↦ (jacMat_apply c.Φ z i p).symm
  let D_W : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
  let D_x : ℝ≥0 := (Metric.diam W_x).toNNReal ^ ((1 : ℝ) - α)
  have hdetJ : LocalCkHolder k α
      (detBound D_W k (m + 1) B_DΦ K_DΦ).1 (detBound D_W k (m + 1) B_DΦ K_DΦ).2
      (fun z ↦ (jacMat c.Φ z).det) W :=
    LocalCkHolder.matrixDet hW_open hW_conv hW_bdd hα1 hJ_ent
  let dj := detBound D_W k (m + 1) B_DΦ K_DΦ
  let dj2 := bilinBound D_W 1 k dj.1 dj.2 dj.1 dj.2
  have hdetJ_sq : LocalCkHolder k α dj2.1 dj2.2 (fun z ↦ ((fderiv ℝ c.Φ z).det) ^ 2) W := by
    have hm := hdetJ.mul hW_open hW_conv hW_bdd hα1 hdetJ
    exact hm.congr hW_open fun z _ ↦ by rw [det_jacMat]; ring
  refine ⟨r_x, hr_x_pos, fun {lam_H Lam_H} hlam_H hLam_H B_u K_u B_t K_t B_g K_g ↦ ?_⟩
  -- Explicit `ℝ≥0` bounds depending only on `(c, α, k, lam_H, B_u, K_u, B_t, K_t, B_g, K_g)`.
  let in_u := compBound D_W α L_Φ B_DΦ k B_u K_u
  let pr_u := bilinBound D_W 1 k in_u.1 in_u.2 B_DΦ K_DΦ
  let B_v : ℝ≥0 := max B_u pr_u.1
  let K_v : ℝ≥0 := pr_u.2
  let low_b := bilinBound D_W 1 k in_u.1 in_u.2 B_D2Φ K_D2Φ
  let B_m : ℝ≥0 := B_t + low_b.1
  let K_m : ℝ≥0 := K_t + low_b.2
  let dt_b := detBound D_W k m B_m K_m
  let ad_b := detBound D_W k m (max B_m 1) K_m
  let t1 := bilinBound D_W 1 k B_m K_m ad_b.1 ad_b.2
  let t2 := bilinBound D_W 1 k t1.1 t1.2 B_m K_m
  let N_m : ℝ≥0 := (m : ℝ≥0)
  let B_sq : ℝ≥0 := N_m * (N_m * t2.1)
  let K_sq : ℝ≥0 := N_m * (N_m * t2.2)
  let gΦ_b := compBound D_W α L_Φ B_DΦ k B_g K_g
  let detM_b := bilinBound D_W 1 k dj2.1 dj2.2 gΦ_b.1 gΦ_b.2
  let B_num : ℝ≥0 := detM_b.1 + B_sq
  let K_num : ℝ≥0 := detM_b.2 + K_sq
  let c_tan_r : ℝ := (lam_H / c.L' ^ 2) ^ m
  have hc_tan_r_pos : 0 < c_tan_r :=
    pow_pos (div_pos hlam_H (sq_pos_of_pos c.L_pos_and_L'_pos.2)) m
  let c_tan : ℝ≥0 := c_tan_r.toNNReal
  have hc_tan_pos : 0 < c_tan := Real.toNNReal_pos.2 hc_tan_r_pos
  let gi_b := invBound D_W c_tan k dt_b.1 dt_b.2
  let m00_b := bilinBound D_W 1 k B_num K_num gi_b.1 gi_b.2
  let B_n : ℝ≥0 := m00_b.1 + low_b.1
  let K_n : ℝ≥0 := m00_b.2 + low_b.2
  let N_dim : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0)
  let B₀' : ℝ≥0 := max B_v (N_dim * max B_t B_n)
  let K₀' : ℝ≥0 := N_dim * max K_t K_n
  let B_v2 : ℝ≥0 := max B_v (N_dim * max B₀' B_t)
  let K_v2 : ℝ≥0 := N_dim * max K₀' K_t
  let out_in := compBound D_x α L_Ψ B_DΨ (k + 1) B_v2 K_v2
  let out_pr := bilinBound D_x 1 (k + 1) out_in.1 out_in.2 B_DΨ K_DΨ
  refine ⟨max B_v2 out_pr.1, out_pr.2, fun {u g} hell hu hg hdet htang ↦ ?_⟩
  have hu_Wamb : LocalCkHolder (k + 1) α B_u K_u u W_amb := hu.mono hWamb_sub_Ω le_rfl le_rfl
  have hg_Wamb : LocalCkHolder k α B_g K_g g W_amb := hg.mono hWamb_sub_Ω le_rfl le_rfl
  have hu2_Ω : ContDiffOn ℝ 2 u Ω :=
    hu.contDiffOn.of_le (by exact_mod_cast (by omega : 2 ≤ k + 1))
  let v : Euc m → ℝ := u ∘ c.Φ
  have hv : LocalCkHolder (k + 1) α B_v K_v v W :=
    Sb.LocalCkHolder.comp_succ hW_open hW_conv hW_bdd hWamb_open hα1 hmaps_Φ hΦ_lip hΦ_cdk1
      hDΦ_W hu_Wamb
  have hv2_W : ContDiffOn ℝ 2 v W :=
    hv.contDiffOn.of_le (by exact_mod_cast (by omega : 2 ≤ k + 1))
  have hW_sub_hb : ∀ z ∈ W, z ∈ halfBall (0 : Euc m) 0 c.R := fun z hz ↦
    ⟨ball_subset_ball hr₀_R hz.1, hz.2⟩
  -- Step 1: Lower-order term `L_{pq}(z) = Du(c.Φ z)(D²Φ(z) e_p e_q)` for ALL `(p, q)`.
  have hDu_Φ : LocalCkHolder k α in_u.1 in_u.2 ((fderiv ℝ u) ∘ c.Φ) W :=
    LocalCkHolder.comp hW_open hW_conv hW_bdd hWamb_open hα1 hmaps_Φ hΦ_lip hΦ_cdk hDΦ_W
      (hu_Wamb.toFDeriv hWamb_open)
  let idL : (Euc m →L[ℝ] ℝ) →L[ℝ] (Euc m →L[ℝ] ℝ) := ContinuousLinearMap.id ℝ (Euc m →L[ℝ] ℝ)
  have hidL : ‖idL‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by simp [idL]
  have hL : ∀ p q : Fin (m + 1), LocalCkHolder k α low_b.1 low_b.2
      (fun z ↦ fderiv ℝ u (c.Φ z)
        (fderiv ℝ (fderiv ℝ c.Φ) z (EuclideanSpace.single p 1)
          (EuclideanSpace.single q 1))) W := fun p q ↦ by
    let ev_pq : (Euc m →L[ℝ] Euc m →L[ℝ] Euc m) →L[ℝ] Euc m :=
      (ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single q (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] Euc m)
          (EuclideanSpace.single p (1 : ℝ)))
    have hev : ‖ev_pq‖₊ ≤ 1 := opNorm_ev_pair_le_one p q
    have hd2 := (hD2Φ_W.comp_clm hW_open ev_pq).mono Subset.rfl
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right hev (zero_le (a := B_D2Φ)))
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right hev (zero_le (a := K_D2Φ)))
    exact LocalCkHolder.bilin hW_open hW_conv hW_bdd hα1 idL hidL hDu_Φ hd2
  -- Step 2: Second partials `∂_{pq} v` when `q ≠ 0` (covers `blockTan` and `blockOff`).
  have hv_pq : ∀ (p q : Fin (m + 1)), q ≠ 0 →
      LocalCkHolder k α B_t K_t
        (fun z ↦ fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single p 1)
          (EuclideanSpace.single q 1)) W := fun p q hq ↦ by
    have h1 := (htang q hq).directionalDeriv hW_open (EuclideanSpace.single p (1 : ℝ))
    rw [nnnorm_single_one p, one_mul, one_mul] at h1
    refine h1.congr hW_open fun z hz ↦ ?_
    exact (Sb.fderiv_partial_eq_sndFDeriv hW_open hv2_W hz q p).symm
  -- Step 3: `chartHessian` tangential block & off-diagonal entries.
  let M : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun z ↦ chartHessian (mongeAmpereHessian u) c.Φ z
  have hM_eq : ∀ z ∈ W, ∀ p q : Fin (m + 1),
      M z p q = fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single p 1)
          (EuclideanSpace.single q 1) -
        fderiv ℝ u (c.Φ z) (fderiv ℝ (fderiv ℝ c.Φ) z
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) := fun z hz p q ↦
    chartHessian_mongeAmpere_eq hΩ.isOpen c hu2_Ω (hW_sub_hb z hz) p q
  have hM_ne : ∀ (p q : Fin (m + 1)), q ≠ 0 →
      LocalCkHolder k α B_m K_m (fun z ↦ M z p q) W := fun p q hq ↦
    ((hv_pq p q hq).sub hW_open (hL p q)).congr hW_open fun z hz ↦ hM_eq z hz p q
  have hTan_loc : ∀ i j : Fin m,
      LocalCkHolder k α B_m K_m (fun z ↦ blockTan (M z) i j) W := fun i j ↦
    hM_ne i.succ j.succ (Fin.succ_ne_zero j)
  have hOff_loc : ∀ i : Fin m,
      LocalCkHolder k α B_m K_m (fun z ↦ blockOff (M z) i) W := fun i ↦
    hM_ne 0 i.succ (Fin.succ_ne_zero i)
  -- Step 4: Uniform ellipticity & determinant lower bound for `blockTan (M z)`.
  have hhell_Wamb : UniformlyEllipticOn W_amb (mongeAmpereHessian u) lam_H Lam_H :=
    uniformlyEllipticOn_iff.2
      ⟨(uniformlyEllipticOn_iff.1 hell).1, (uniformlyEllipticOn_iff.1 hell).2.1,
        fun _ hx ↦ (uniformlyEllipticOn_iff.1 hell).2.2 (hWamb_sub_Ω hx)⟩
  have hM_ell : UniformlyEllipticOn W M (lam_H / c.L' ^ 2) (Lam_H * c.L ^ 2) :=
    chartHessian_uniformlyElliptic (by norm_num : (1 : WithTop ℕ∞) ≤ 5) c (S := W)
      (fun _ hz ↦ ball_subset_ball hr₀_R hz.1) hlam_H hLam_H hhell_Wamb
  have hM_symm : ∀ z ∈ W, (M z).IsSymm := fun z hz ↦
    chartHessian_isSymm c.Φ
      (mongeAmpereHessian_isSymm (hu2_Ω.contDiffAt (hΩ.isOpen.mem_nhds (hWamb_sub_Ω ⟨z, hz, rfl⟩))))
  have hdetTan_low : ∀ z ∈ W, (c_tan : ℝ) ≤ |(blockTan (M z)).det| := fun z hz ↦ by
    have hlow_q := ((uniformlyEllipticOn_iff.1 hM_ell).2.2 hz).1
    have hge := det_blockTan_ge_of_lower_bound
      (div_pos hlam_H (sq_pos_of_pos c.L_pos_and_L'_pos.2)) (hM_symm z hz) hlow_q
    change c_tan_r.toNNReal ≤ |(blockTan (M z)).det|
    rw [Real.coe_toNNReal _ hc_tan_r_pos.le]
    exact hge.trans (le_abs_self _)
  -- Step 5: Schur-complement recovery of `M z 0 0` and `∂_{00} v(z)`.
  have hdetTan_loc : LocalCkHolder k α dt_b.1 dt_b.2 (fun z ↦ (blockTan (M z)).det) W :=
    LocalCkHolder.matrixDet hW_open hW_conv hW_bdd hα1 hTan_loc
  have hadj_loc : ∀ i j : Fin m,
      LocalCkHolder k α ad_b.1 ad_b.2 (fun z ↦ (blockTan (M z)).adjugate i j) W := fun i j ↦
    LocalCkHolder.matrixAdjugate hW_open hW_conv hW_bdd hα1 hTan_loc i j
  have hsq_term : ∀ i j : Fin m, LocalCkHolder k α t2.1 t2.2
      (fun z ↦ blockOff (M z) i * (blockTan (M z)).adjugate i j * blockOff (M z) j) W :=
    fun i j ↦
      ((hOff_loc i).mul hW_open hW_conv hW_bdd hα1 (hadj_loc i j)).mul
        hW_open hW_conv hW_bdd hα1 (hOff_loc j)
  have hsq_sum : LocalCkHolder k α B_sq K_sq
      (fun z ↦ ∑ i : Fin m, ∑ j : Fin m,
        blockOff (M z) i * (blockTan (M z)).adjugate i j * blockOff (M z) j) W := by
    have hs := LocalCkHolder.sum (Finset.univ : Finset (Fin m)) hW_open fun i _ ↦
      LocalCkHolder.sum (Finset.univ : Finset (Fin m)) hW_open fun j _ ↦ hsq_term i j
    simpa [B_sq, K_sq, N_m, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hs
  have hg_Φ : LocalCkHolder k α gΦ_b.1 gΦ_b.2 (g ∘ c.Φ) W :=
    LocalCkHolder.comp hW_open hW_conv hW_bdd hWamb_open hα1 hmaps_Φ hΦ_lip hΦ_cdk hDΦ_W hg_Wamb
  have hdetM_loc : LocalCkHolder k α detM_b.1 detM_b.2 (fun z ↦ (M z).det) W := by
    have hprod := hdetJ_sq.mul hW_open hW_conv hW_bdd hα1 hg_Φ
    refine hprod.congr hW_open fun z hz ↦ ?_
    rw [det_chartHessian, det_mongeAmpereHessian, hdet (c.Φ z) (hWamb_sub_Ω ⟨z, hz, rfl⟩)]
    rfl
  have hnum_loc : LocalCkHolder k α B_num K_num
      (fun z ↦ (M z).det + ∑ i : Fin m, ∑ j : Fin m,
        blockOff (M z) i * (blockTan (M z)).adjugate i j * blockOff (M z) j) W :=
    hdetM_loc.add hW_open hsq_sum
  have hM00_loc : LocalCkHolder k α m00_b.1 m00_b.2 (fun z ↦ M z 0 0) W := by
    have hdiv := hnum_loc.div hW_open hW_conv hW_bdd hα1 hc_tan_pos hdetTan_loc hdetTan_low
    refine hdiv.congr hW_open fun z hz ↦ ?_
    have hne : (blockTan (M z)).det ≠ 0 := by
      intro h0
      have h1 := hdetTan_low z hz
      rw [h0, abs_zero] at h1
      exact not_lt.2 h1 (NNReal.coe_pos.2 hc_tan_pos)
    exact entry_zero_zero_eq_schur (hM_symm z hz) hne
  have hnorm_loc : LocalCkHolder k α B_n K_n
      (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w (EuclideanSpace.single 0 1)) z
        (EuclideanSpace.single 0 1)) W := by
    refine (hM00_loc.add hW_open (hL 0 0)).congr hW_open fun z hz ↦ ?_
    rw [Sb.fderiv_partial_eq_sndFDeriv hW_open hv2_W hz 0 0, hM_eq z hz 0 0]
    ring
  -- Step 6: Assemble `v ∈ LocalCkHolder (k + 2) α` on `W` and pull back `u = v ∘ c.Ψ` on `W_x`.
  have hv_high : LocalCkHolder (k + 2) α B_v2 K_v2 v W :=
    Sb.localCkHolder_of_tangential_and_normal hk1 hW_open hv htang hnorm_loc
  have hpull : LocalCkHolder (k + 2) α (max B_v2 out_pr.1) out_pr.2 (v ∘ c.Ψ) W_x :=
    Sb.LocalCkHolder.comp_succ hWx_open hWx_conv hWx_bdd hW_open hα1 hmaps_Ψ_Wx hΨ_lip
      hΨ_cdk2 hDΨ_Wx hv_high
  refine hpull.congr hWx_open fun y hy ↦ ?_
  change u y = u (c.Φ (c.Ψ y))
  rw [c.rightInvOn (hcb_sub_V (ball_subset_closedBall hy.1))]

/-- **Local interior or boundary Monge–Ampère regularity patch** (`1 ≤ k ≤ 2`): around any point
`x₀ ∈ closure Ω`, produces a radius `r_x > 0` and `m + 1` global shift families `S_x` depending
ONLY on `(Ω, x₀)` such that uniform ellipticity of `mongeAmpereHessian u`, `u ∈ C^{k+1,α}`,
`g = mongeAmpereDet u ∈ C^{k,α}`, and `Du · (S_x p).X ∈ C^{k+1,α}` lift `u` to
`LocalCkHolder (k + 2) α` on `ball x₀ r_x ∩ Ω` with uniform `(B_out, K_out)` independent of `u, g`.
-/
theorem exists_local_mongeAmpere_patch {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ closure Ω) :
    ∃ (r_x : ℝ) (_ : 0 < r_x) (S_x : Fin (m + 1) → DomainShiftFamily m Ω),
      ∀ {lam_H Lam_H : ℝ}, 0 < lam_H → lam_H ≤ Lam_H →
        ∀ (B_u K_u B_d K_d B_g K_g : ℝ≥0),
          ∃ B_out K_out : ℝ≥0,
            ∀ {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
              UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
              LocalCkHolder (k + 1) α B_u K_u u Ω →
              LocalCkHolder k α B_g K_g g Ω →
              (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
              (∀ p : Fin (m + 1), LocalCkHolder (k + 1) α B_d K_d
                (fun x ↦ fderiv ℝ u x ((S_x p).X x)) Ω) →
              LocalCkHolder (k + 2) α B_out K_out u (ball x₀ r_x ∩ Ω) := by
  by_cases hxΩ : x₀ ∈ Ω
  · -- Interior point: recover `LocalCkHolder (k + 2) α` from `m + 1` coordinate shifts.
    obtain ⟨r_op, hr_op, hball⟩ := Metric.isOpen_iff.1 hΩ.isOpen x₀ hxΩ
    let r_x : ℝ := r_op / 4
    have hr_x : 0 < r_x := by positivity
    have hcb_sub : closedBall x₀ (2 * r_x) ⊆ Ω :=
      (closedBall_subset_ball (by dsimp only [r_x]; linarith)).trans hball
    have hball_eq : ball x₀ r_x ∩ Ω = ball x₀ r_x :=
      inter_eq_left.2 ((ball_subset_closedBall.trans (closedBall_subset_closedBall
        (by linarith))).trans hcb_sub)
    choose S_x hS_x using fun p : Fin (m + 1) ↦
      exists_interior_domainShiftFamily hΩ.isOpen hr_x hcb_sub p
    refine ⟨r_x, hr_x, S_x, fun {lam_H Lam_H} _ _ B_u K_u B_d K_d _ _ ↦ ?_⟩
    let N : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0)
    refine ⟨max B_u (N * B_d), N * K_d, fun {u g} _ hu _ _ hdir ↦ ?_⟩
    rw [hball_eq]
    have hsub_Ω : ball x₀ r_x ⊆ Ω := hball_eq ▸ inter_subset_right
    have hdiff : DifferentiableOn ℝ u (ball x₀ r_x) :=
      ((hu.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).differentiableOn one_ne_zero).mono
        hsub_Ω
    have hB₀ : ∀ x ∈ ball x₀ r_x, ‖u x‖ ≤ (B_u : ℝ) := fun x hx ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hu.norm_le 0 (Nat.zero_le _) x (hsub_Ω hx)
    have hpart : ∀ p : Fin (m + 1), LocalCkHolder (k + 1) α B_d K_d
        (fun x ↦ fderiv ℝ u x (EuclideanSpace.single p 1)) (ball x₀ r_x) := fun p ↦
      ((hdir p).mono hsub_Ω le_rfl le_rfl).congr isOpen_ball fun x hx ↦ by rw [hS_x p x hx]
    exact LocalCkHolder.of_partials isOpen_ball hdiff hB₀ hpart
  · -- Boundary point: build `C⁵` `GraphBoundaryChart`, tangential shifts, and apply Schur patch.
    have hxfr : x₀ ∈ frontier Ω := ⟨hx₀, by rwa [hΩ.isOpen.interior_eq]⟩
    obtain ⟨c⟩ := exists_graphBoundaryChart hΩ (by norm_num) (by decide) hxfr
    let r₀ : ℝ := c.R / 4
    have hr₀_pos : 0 < r₀ := by positivity [c.R_pos]
    have hr₀_lt : r₀ < c.R := by dsimp only [r₀]; linarith [c.R_pos]
    obtain ⟨r_x, hr_x, hpatch⟩ := exists_boundary_mongeAmpere_patch hk1 hk2 hΩ c hα1
    obtain ⟨y₀, hy₀⟩ := hΩ.nonempty
    obtain ⟨r_d, hr_d, hball_d⟩ := Metric.isOpen_iff.1 hΩ.isOpen y₀ hy₀
    obtain ⟨S_dummy, _⟩ := exists_interior_domainShiftFamily hΩ.isOpen (by positivity : 0 < r_d / 4)
      ((closedBall_subset_ball (by linarith)).trans hball_d) 0
    have hex_S : ∀ p : Fin (m + 1), ∃ S : DomainShiftFamily m Ω,
        p ≠ 0 → ∀ z ∈ ball (0 : Euc m) (c.R / 4),
          S.X (c.Φ z) = fderiv ℝ c.Φ z (EuclideanSpace.single p 1) := fun p ↦ by
      by_cases hp : p = 0
      · exact ⟨S_dummy, fun hne ↦ absurd hp hne⟩
      · obtain ⟨S_b, hSb, _⟩ := exists_boundary_domainShiftFamily hΩ c hp
        exact ⟨S_b, fun _ ↦ hSb⟩
    choose S_x hS_x using hex_S
    let W : Set (Euc m) := halfBallOpen m r₀
    let W_amb : Set (Euc m) := c.Φ '' W
    have hW_open : IsOpen W := (halfBallOpen m r₀).isOpen
    have hW_conv : Convex ℝ W := Sb.convex_halfBallOpen
    have hW_bdd : Bornology.IsBounded W := isBounded_ball.subset inter_subset_left
    have hWamb_open : IsOpen W_amb :=
      Sb.GraphBoundaryChart.isOpen_image_halfBallOpen hΩ.isOpen c hr₀_lt.le
    have hWamb_sub_Ω : W_amb ⊆ Ω := by
      rw [show W_amb = c.Φ '' ball 0 r₀ ∩ Ω from
        Sb.GraphBoundaryChart.image_halfBallOpen_eq c hr₀_lt.le]
      exact inter_subset_right
    have hDΦ_cd : ContDiffOn ℝ (k + 1) (fderiv ℝ c.Φ) (ball 0 c.R) :=
      (c.contDiffOn_Φ.fderiv_of_isOpen isOpen_ball (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).of_le
        (by exact_mod_cast (by omega : k + 1 ≤ 4))
    obtain ⟨B_DΦ, K_DΦ, hDΦ_ball⟩ := LocalCkHolder.exists_of_contDiffOn_closedBall (α := α)
      isOpen_ball (closedBall_subset_ball hr₀_lt) hα1 hDΦ_cd
    have hDΦ_W : LocalCkHolder k α B_DΦ K_DΦ (fderiv ℝ c.Φ) W :=
      hDΦ_ball.mono inter_subset_left le_rfl le_rfl
    let L_Φ : ℝ≥0 := c.L.toNNReal
    have hΦ_lip : LipschitzOnWith L_Φ c.Φ W := by
      refine hW_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := fderiv ℝ c.Φ)
        (fun z hz ↦ (((c.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero z
          (ball_subset_ball hr₀_lt.le hz.1)).differentiableAt
            (isOpen_ball.mem_nhds (ball_subset_ball hr₀_lt.le hz.1))).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]
          exact (c.norm_fderiv_Φ_le z (ball_subset_ball hr₀_lt.le hz.1)).trans
            (Real.le_coe_toNNReal _))
    have hΦ_cdk1 : ContDiffOn ℝ (k + 1) c.Φ W :=
      (c.contDiffOn_Φ.of_le (by exact_mod_cast (by omega : k + 1 ≤ 5))).mono
        (fun _ hz ↦ ball_subset_ball hr₀_lt.le hz.1)
    let D_W : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    refine ⟨r_x, hr_x, S_x, fun {lam_H Lam_H} hlam_H hLam_H B_u K_u B_d K_d B_g K_g ↦ ?_⟩
    let in_d := compBound D_W α L_Φ B_DΦ k B_d K_d
    let pr_d := bilinBound D_W 1 k in_d.1 in_d.2 B_DΦ K_DΦ
    let B_t : ℝ≥0 := max B_d pr_d.1
    let K_t : ℝ≥0 := pr_d.2
    obtain ⟨B_out, K_out, hbound⟩ := hpatch hlam_H hLam_H B_u K_u B_t K_t B_g K_g
    refine ⟨B_out, K_out, fun {u g} hell hu hg hdet hdir ↦ ?_⟩
    have htang : ∀ p : Fin (m + 1), p ≠ 0 →
        LocalCkHolder (k + 1) α B_t K_t
          (fun z ↦ fderiv ℝ (u ∘ c.Φ) z (EuclideanSpace.single p 1)) W := fun p hp ↦ by
      have hcomp := Sb.LocalCkHolder.comp_succ hW_open hW_conv hW_bdd hWamb_open hα1
        (mapsTo_image c.Φ W) hΦ_lip hΦ_cdk1 hDΦ_W ((hdir p).mono hWamb_sub_Ω le_rfl le_rfl)
      refine hcomp.congr hW_open fun z hz ↦ ?_
      have hΦz : c.Φ z ∈ Ω := hWamb_sub_Ω ⟨z, hz, rfl⟩
      have hud : HasFDerivAt u (fderiv ℝ u (c.Φ z)) (c.Φ z) :=
        (((hu.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).differentiableOn one_ne_zero
          (c.Φ z) hΦz).differentiableAt (hΩ.isOpen.mem_nhds hΦz)).hasFDerivAt
      have hΦd : HasFDerivAt c.Φ (fderiv ℝ c.Φ z) z :=
        (((c.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero z
          (ball_subset_ball hr₀_lt.le hz.1)).differentiableAt
            (isOpen_ball.mem_nhds (ball_subset_ball hr₀_lt.le hz.1))).hasFDerivAt
      rw [(hud.comp z hΦd).fderiv, ContinuousLinearMap.comp_apply, Function.comp_apply,
        hS_x p hp z hz.1]
    exact hbound hell hu hg hdet htang

/-- **Global Monge–Ampère patching from finitely many shift-derivative bounds** (`1 ≤ k ≤ 2`):
extracts a finite family `S : ι → DomainShiftFamily m Ω` such that for any fixed ellipticity
constants `(lam_H, Lam_H)` and `LocalCkHolder` bounds `(B_u, K_u, B_d, K_d, B_g, K_g)`, any
solution `u` of `mongeAmpereDet u = g` lifts to `DomainCkHolderSpace (k + 2) α` with a uniform
norm bound `M_out > 0`. -/
theorem exists_mongeAmpere_shift_cover {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → DomainShiftFamily m Ω),
      ∀ {lam_H Lam_H : ℝ}, 0 < lam_H → lam_H ≤ Lam_H →
        ∀ (B_u K_u B_d K_d B_g K_g : ℝ≥0),
          ∃ M_out : ℝ, 0 < M_out ∧
            ∀ {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
              UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
              LocalCkHolder (k + 1) α B_u K_u u Ω →
              LocalCkHolder k α B_g K_g g Ω →
              (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
              (∀ idx : ι, LocalCkHolder (k + 1) α B_d K_d
                (fun x ↦ fderiv ℝ u x ((S idx).X x)) Ω) →
              ∃ v : DomainCkHolderSpace (k + 2) α ⟨Ω, hΩ.isOpen⟩ ℝ,
                (∀ x (hx : x ∈ Ω), v ⟨x, subset_closure hx⟩ = u x) ∧ ‖v‖ ≤ M_out := by
  choose rad hrad_pos S_pt hpt using fun x : closure Ω ↦
    exists_local_mongeAmpere_patch hk1 hk2 hΩ hα1 x.property
  have hcover : closure Ω ⊆ ⋃ x : closure Ω, ball x.val (rad x) := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hrad_pos ⟨x, hx⟩)⟩
  obtain ⟨s, hs_cov⟩ := hΩ.isBounded.isCompact_closure.elim_finite_subcover
    (fun x : closure Ω ↦ ball x.val (rad x)) (fun _ ↦ isOpen_ball) hcover
  obtain ⟨C_cov, hC_cov_pos, hpatch⟩ := exists_domainCkHolder_of_local_cover (k := k + 2) hΩ hα s
    (fun x ↦ x.val) rad hs_cov
  refine ⟨s × Fin (m + 1), inferInstance, fun idx ↦ S_pt idx.1.val idx.2,
    fun {lam_H Lam_H} hlam_H hLam_H B_u K_u B_d K_d B_g K_g ↦ ?_⟩
  choose B_pt K_pt hBK using fun x : closure Ω ↦
    hpt x hlam_H hLam_H B_u K_u B_d K_d B_g K_g
  let B_max : ℝ≥0 := s.sup B_pt
  let K_max : ℝ≥0 := s.sup K_pt
  let M_out : ℝ := C_cov * ((B_max : ℝ) + (K_max : ℝ)) + 1
  refine ⟨M_out, by positivity, fun {u g} hell hu hg hdet hdir ↦ ?_⟩
  have hloc_all : ∀ x ∈ s, LocalCkHolder (k + 2) α B_max K_max u (ball x.val (rad x) ∩ Ω) :=
    fun x hx ↦
      (hBK x hell hu hg hdet fun p ↦ hdir (⟨x, hx⟩, p)).mono Subset.rfl
        (Finset.le_sup (f := B_pt) hx) (Finset.le_sup (f := K_pt) hx)
  obtain ⟨v, hv_eq, hv_norm⟩ := hpatch hloc_all
  exact ⟨v, hv_eq, hv_norm.trans (by dsimp only [M_out]; linarith)⟩

end NormalSchurPatch

end TauCeti.PDE

end
