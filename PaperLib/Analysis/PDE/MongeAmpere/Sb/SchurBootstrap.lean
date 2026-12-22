/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SchurPatch

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Global `C^{2,γ} → C^{4,α}` Monge–Ampère Schauder–Schur Bootstrap

This module proves the full global `C^{4,α}` a priori regularity bootstrap for classical convex
solutions of the Monge–Ampère equation `mongeAmpereDet u = g` on a bounded uniformly convex `C⁵`
domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), with `0 < c_g ≤ g ≤ C_g`, `g ∈ C^{2,α}(Ω)`, and
`φ ∈ C⁵(Ω) ∩ C(closure Ω)`:

1. **Shift-derivative `C^{2,θ}` estimate (`exists_mongeAmpere_shift_c2holder`)**:
   for any global `DomainShiftFamily` `S`, applies `JacobiIdentity.mongeAmpere_jacobi_identity`,
   `JacobiIdentity.eq_on_frontier_fderiv_shift`,
   `GlobalSchauder.existsUnique_nonDivOpCLM_dirichlet`,
   `JacobiIdentity.eq_of_nonDivOpCLM_eq_and_eqOn_frontier`, and
   `GlobalSchauder.exists_global_schauder_bound` to obtain a uniform `LocalCkHolder 2 θ` bound on
   `Du · S.X`.
2. **Shift-derivative `C^{3,α}` estimate (`exists_mongeAmpere_shift_c3holder`)**:
   same elliptic identification lifted from `C^{2,α}` to `C^{3,α}` via
   `JacobiIdentity.exists_c3alpha_of_c2alpha` using `localCkHolder_inverseHessian` (`k = 1`).
3. **Global bootstrap (`exists_mongeAmpere_c4alpha_bound_succ` /
   `exists_mongeAmpere_c4alpha_bound`)**:
   chains:
   - `EvansKrylovBoundary.exists_mongeAmpere_c2gamma_bound_succ` (`C^{2,γ}`),
   - `exists_mongeAmpere_shift_cover` (`k = 1, γ`) (`C^{2,γ} → C^{3,γ}`),
   - `DomainCkHolderSpace.inclusionOrderL` (`C^{3,γ} → C^{2,α}`, even when `γ > α`),
   - `exists_mongeAmpere_shift_cover` (`k = 1, α`) (`C^{2,α} → C^{3,α}`),
   - `exists_mongeAmpere_shift_cover` (`k = 2, α`) (`C^{3,α} → C^{4,α}`).
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass dense_open_in_closure
  det_mongeAmpereHessian mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply)
open Metric Set Topology
open scoped ContDiff Matrix NNReal

namespace TauCeti.PDE

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Section 0: Local calculus, extension, and Jacobi RHS helpers -/

section Helpers

private lemma opNorm_id_eval_le_one {m : ℕ} :
    ‖ContinuousLinearMap.id ℝ (Euc m →L[ℝ] ℝ)‖₊ ≤ 1 := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by simp

private lemma eqOn_closure_of_continuousOn_eqOn_open {m : ℕ} {Ω : Set (Euc m)}
    {f g : Euc m → ℝ} (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (heq : EqOn f g Ω) : EqOn f g (closure Ω) := by
  intro x hx
  have hF : Continuous (fun z : closure Ω ↦ f z.val) :=
    continuousOn_iff_continuous_domRestrict.1 hf
  have hG : Continuous (fun z : closure Ω ↦ g z.val) :=
    continuousOn_iff_continuous_domRestrict.1 hg
  have hcl : IsClosed {z : closure Ω | f z.val = g z.val} := isClosed_eq hF hG
  have hsub : {z : closure Ω | z.val ∈ Ω} ⊆ {z : closure Ω | f z.val = g z.val} :=
    fun z hz ↦ heq hz
  have hmem : (⟨x, hx⟩ : closure Ω) ∈ closure {z : closure Ω | z.val ∈ Ω} := by
    rw [(dense_open_in_closure Ω).closure_eq]
    exact mem_univ _
  exact closure_minimal hsub hcl hmem

private lemma exists_continuousOn_fderiv_ext {m k : ℕ} (hk : 1 ≤ k)
    {Ω : Set (Euc m)} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ) :
    ∃ D1u : Euc m → (Euc m →L[ℝ] ℝ),
      ContinuousOn D1u (closure Ω) ∧ ∀ x ∈ Ω, D1u x = fderiv ℝ u.toAmbientFun x := by
  classical
  have hk1 : 1 < k + 1 := Nat.succ_le_succ hk
  let D1u : Euc m → (Euc m →L[ℝ] ℝ) := fun x ↦
    if hx : x ∈ closure Ω then
      continuousMultilinearCurryFin1 ℝ (Euc m) ℝ (u.iteratedFDeriv ⟨1, hk1⟩ ⟨x, hx⟩)
    else 0
  refine ⟨D1u, ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous (fun z : closure Ω ↦
        continuousMultilinearCurryFin1 ℝ (Euc m) ℝ (u.iteratedFDeriv ⟨1, hk1⟩ z)) :=
      (continuousMultilinearCurryFin1 ℝ (Euc m) ℝ).continuous.comp
        (u.iteratedFDeriv ⟨1, hk1⟩).continuous
    refine hcont.congr fun z ↦ ?_
    change continuousMultilinearCurryFin1 ℝ (Euc m) ℝ (u.iteratedFDeriv ⟨1, hk1⟩ z) = D1u z.val
    cases z with
    | mk x hx => simp only [D1u, hx, ↓reduceDIte]
  · simp only [D1u, subset_closure hx, ↓reduceDIte]
    have h1 : u.iteratedFDeriv ⟨1, hk1⟩ ⟨x, subset_closure hx⟩ =
        iteratedFDeriv ℝ 1 u.toAmbientFun x :=
      (u.iteratedFDeriv_toAmbientFun_eq ⟨1, hk1⟩ hx).symm
    rw [h1]
    ext v
    simp only [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    congr 1

private lemma exists_continuousOn_fderiv2_ext {m k : ℕ} (hk : 2 ≤ k)
    {Ω : Set (Euc m)} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ) :
    ∃ D2u : Euc m → (Euc m →L[ℝ] Euc m →L[ℝ] ℝ),
      ContinuousOn D2u (closure Ω) ∧ ∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u.toAmbientFun) x := by
  classical
  have hk2 : 2 < k + 1 := Nat.succ_le_succ hk
  let e1 : (Euc m [×1]→L[ℝ] ℝ) →L[ℝ] (Euc m →L[ℝ] ℝ) :=
    (continuousMultilinearCurryFin1 ℝ (Euc m) ℝ).toLinearIsometry.toContinuousLinearMap
  let e0 : (Euc m [×2]→L[ℝ] ℝ) →L[ℝ] (Euc m →L[ℝ] Euc m [×1]→L[ℝ] ℝ) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ Euc m)
      ℝ).toLinearIsometry.toContinuousLinearMap
  let e2 : (Euc m [×2]→L[ℝ] ℝ) →L[ℝ] (Euc m →L[ℝ] Euc m →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Euc m) (Euc m [×1]→L[ℝ] ℝ) (Euc m →L[ℝ] ℝ) e1).comp e0
  let D2u : Euc m → (Euc m →L[ℝ] Euc m →L[ℝ] ℝ) := fun x ↦
    if hx : x ∈ closure Ω then e2 (u.iteratedFDeriv ⟨2, hk2⟩ ⟨x, hx⟩) else 0
  refine ⟨D2u, ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (e2.continuous.comp (u.iteratedFDeriv ⟨2, hk2⟩).continuous).congr fun z ↦ ?_
    change e2 (u.iteratedFDeriv ⟨2, hk2⟩ z) = D2u z.val
    cases z with
    | mk x hx =>
      have hx' : x ∈ closure Ω := hx
      simp only [D2u, hx', ↓reduceDIte]
  · simp only [D2u, subset_closure hx, ↓reduceDIte]
    have h2 : u.iteratedFDeriv ⟨2, hk2⟩ ⟨x, subset_closure hx⟩ =
        iteratedFDeriv ℝ 2 u.toAmbientFun x :=
      (u.iteratedFDeriv_toAmbientFun_eq ⟨2, hk2⟩ hx).symm
    rw [h2]
    ext v w
    change (iteratedFDeriv ℝ 2 u.toAmbientFun x) (Fin.cons v (Fin.snoc 0 w)) =
      fderiv ℝ (fderiv ℝ u.toAmbientFun) x v w
    simp [iteratedFDeriv_two_apply]

private lemma exists_domainCkHolder_shift_bdry {m k : ℕ} (hk3 : k ≤ 3)
    {Ω : Set (Euc m)} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {θ : ℝ≥0} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (S : DomainShiftFamily m Ω) (Mφ : ℝ≥0) :
    ∃ C_bdry : ℝ, 0 < C_bdry ∧
      ∀ (φ : DomainCkHolderSpace (k + 1) θ ⟨Ω, hΩ.isOpen⟩ ℝ), ‖φ‖₊ ≤ Mφ →
        ∃ q_φ : DomainCkHolderSpace k θ ⟨Ω, hΩ.isOpen⟩ ℝ,
          (∀ x (hx : x ∈ Ω),
            q_φ ⟨x, subset_closure hx⟩ = fderiv ℝ φ.toAmbientFun x (S.X x)) ∧
          ‖q_φ‖ ≤ C_bdry := by
  have hX_cd : ContDiff ℝ (k + 1) S.X :=
    S.contDiff_X.of_le (by exact_mod_cast (by omega : k + 1 ≤ 4))
  obtain ⟨B_X, K_X, hX_loc⟩ :=
    exists_localCkHolder_of_contDiff_global hΩ.isBounded hθ1 hX_cd
  let D : ℝ≥0 := (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - θ)
  let pb := bilinBound D 1 k Mφ Mφ B_X K_X
  let C_bdry : ℝ := ((k + 1 : ℕ) : ℝ) * (pb.1 : ℝ) + (pb.2 : ℝ) + 1
  refine ⟨C_bdry, by positivity, fun φ hφ ↦ ?_⟩
  have hφ_loc : LocalCkHolder (k + 1) θ Mφ Mφ φ.toAmbientFun Ω :=
    (LocalCkHolder.of_domainCkHolder φ).mono Subset.rfl hφ hφ
  have hDφ_loc : LocalCkHolder k θ Mφ Mφ (fderiv ℝ φ.toAmbientFun) Ω :=
    hφ_loc.toFDeriv hΩ.isOpen
  let idL : (Euc m →L[ℝ] ℝ) →L[ℝ] (Euc m →L[ℝ] ℝ) := ContinuousLinearMap.id ℝ (Euc m →L[ℝ] ℝ)
  have hq_loc : LocalCkHolder k θ pb.1 pb.2
      (fun x ↦ fderiv ℝ φ.toAmbientFun x (S.X x)) Ω :=
    LocalCkHolder.bilin hΩ.isOpen hΩ.convex hΩ.isBounded hθ1 idL opNorm_id_eval_le_one
      hDφ_loc hX_loc
  obtain ⟨q_φ, hq_eq, hq_norm⟩ :=
    exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hθ hq_loc
  exact ⟨q_φ, hq_eq, hq_norm.trans (by dsimp only [C_bdry]; linarith)⟩

private lemma exists_localCkHolder_neg_jacobiRhs {m k : ℕ} (hk : k ≤ 1)
    {Ω : Set (Euc m)} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {θ : ℝ≥0} (hθ1 : θ ≤ 1) (S : DomainShiftFamily m Ω)
    {lam_H Lam_H c_g C_g : ℝ} (hlam_H : 0 < lam_H) (hc_g : 0 < c_g) (_hCg : c_g ≤ C_g)
    (B_u K_u B_g K_g : ℝ≥0) :
    ∃ B_F K_F : ℝ≥0,
      ∀ {u g : Euc m → ℝ},
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
        LocalCkHolder (k + 2) θ B_u K_u u Ω →
        LocalCkHolder (k + 1) θ B_g K_g g Ω →
        (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        LocalCkHolder k θ B_F K_F
          (fun x ↦ -(fderiv ℝ (fun y ↦ Real.log (g y)) x (S.X x) +
            2 * ∑ j : Fin (m + 1), fderiv ℝ S.X x (EuclideanSpace.single j 1) j +
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              (mongeAmpereHessian u x)⁻¹ i j *
                fderiv ℝ u x (fderiv ℝ (fderiv ℝ S.X) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) Ω := by
  have hX_cd : ContDiff ℝ (k + 1) S.X :=
    S.contDiff_X.of_le (by exact_mod_cast (by omega : k + 1 ≤ 4))
  obtain ⟨B_X, K_X, hX_loc⟩ :=
    exists_localCkHolder_of_contDiff_global hΩ.isBounded hθ1 hX_cd
  have hDX_cd3 : ContDiff ℝ 3 (fderiv ℝ S.X) :=
    contDiffOn_univ.1 (S.contDiff_X.contDiffOn.fderiv_of_isOpen (m := 3) isOpen_univ (by norm_num))
  have hD2X_cd2 : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ S.X)) :=
    contDiffOn_univ.1 (hDX_cd3.contDiffOn.fderiv_of_isOpen (m := 2) isOpen_univ (by norm_num))
  have hdiv_cd : ContDiff ℝ (k + 1)
      (fun x ↦ (2 : ℝ) * ∑ j : Fin (m + 1), fderiv ℝ S.X x (EuclideanSpace.single j 1) j) := by
    refine contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)
    let evj : (Euc m →L[ℝ] Euc m) →L[ℝ] ℝ :=
      (EuclideanSpace.proj j).comp
        (ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single j (1 : ℝ)))
    exact evj.contDiff.comp (hDX_cd3.of_le (by exact_mod_cast (by omega : k + 1 ≤ 3)))
  obtain ⟨B_div, K_div, hdiv_loc⟩ :=
    exists_localCkHolder_of_contDiff_global hΩ.isBounded hθ1 hdiv_cd
  have hex_d2X : ∀ p : Fin (m + 1) × Fin (m + 1),
      ∃ B K : ℝ≥0, LocalCkHolder k θ B K
        (fun x ↦ fderiv ℝ (fderiv ℝ S.X) x (EuclideanSpace.single p.1 1)
          (EuclideanSpace.single p.2 1)) Ω := fun p ↦ by
    let evp : (Euc m →L[ℝ] Euc m →L[ℝ] Euc m) →L[ℝ] Euc m :=
      (ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single p.2 (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] Euc m) (EuclideanSpace.single p.1 (1 : ℝ)))
    have hcd : ContDiff ℝ (k + 1)
        (fun x ↦ evp (fderiv ℝ (fderiv ℝ S.X) x)) :=
      evp.contDiff.comp (hD2X_cd2.of_le (by exact_mod_cast (by omega : k + 1 ≤ 2)))
    exact exists_localCkHolder_of_contDiff_global hΩ.isBounded hθ1 hcd
  choose B_d2 K_d2 hd2_loc using hex_d2X
  let B_x2 : ℝ≥0 := Finset.univ.sup B_d2
  let K_x2 : ℝ≥0 := Finset.univ.sup K_d2
  let D : ℝ≥0 := (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - θ)
  let c_nn : ℝ≥0 := c_g.toNNReal
  have hc_nn : 0 < c_nn := Real.toNNReal_pos.2 hc_g
  let B₀_log : ℝ≥0 := (max |Real.log c_g| |Real.log C_g|).toNNReal
  let lb := logBound D c_nn B₀_log (k + 1) B_g K_g
  let t1 := bilinBound D 1 k lb.1 lb.2 B_X K_X
  let c_det : ℝ≥0 := (lam_H ^ (m + 1)).toNNReal
  let dt := detBound D k (m + 1) B_u K_u
  let ad := detBound D k (m + 1) (max B_u 1) K_u
  let gi := invBound D c_det k dt.1 dt.2
  let inv_b := bilinBound D 1 k ad.1 ad.2 gi.1 gi.2
  let K_Du : ℝ≥0 := B_u * D
  let du_b := bilinBound D 1 k B_u K_Du B_x2 K_x2
  let term_b := bilinBound D 1 k inv_b.1 inv_b.2 du_b.1 du_b.2
  let N : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0)
  let B_t3 : ℝ≥0 := N * (N * term_b.1)
  let K_t3 : ℝ≥0 := N * (N * term_b.2)
  refine ⟨t1.1 + B_div + B_t3, t1.2 + K_div + K_t3, fun {u g} hell hu hg hgbnd ↦ ?_⟩
  have hlog_bnd : ∀ x ∈ Ω, |Real.log (g x)| ≤ (B₀_log : ℝ) := fun x hx ↦ by
    have hlow := (hgbnd x hx).1
    have hupp := (hgbnd x hx).2
    have hgx_pos : 0 < g x := lt_of_lt_of_le hc_g hlow
    have h1 : Real.log c_g ≤ Real.log (g x) := Real.log_le_log hc_g hlow
    have h2 : Real.log (g x) ≤ Real.log C_g := Real.log_le_log hgx_pos hupp
    have habs : |Real.log (g x)| ≤ max |Real.log c_g| |Real.log C_g| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log c_g), le_max_left |Real.log c_g| |Real.log C_g|]
      · linarith [le_abs_self (Real.log C_g), le_max_right |Real.log c_g| |Real.log C_g|]
    exact habs.trans (Real.le_coe_toNNReal _)
  have hlow_nn : ∀ x ∈ Ω, (c_nn : ℝ) ≤ g x := fun x hx ↦ by
    change c_g.toNNReal ≤ g x
    rw [Real.coe_toNNReal _ hc_g.le]
    exact (hgbnd x hx).1
  have hlog_loc : LocalCkHolder (k + 1) θ lb.1 lb.2 (fun x ↦ Real.log (g x)) Ω :=
    LocalCkHolder.log hΩ.isOpen hΩ.convex hΩ.isBounded hθ1 hc_nn hg hlow_nn hlog_bnd
  let idL : (Euc m →L[ℝ] ℝ) →L[ℝ] (Euc m →L[ℝ] ℝ) := ContinuousLinearMap.id ℝ (Euc m →L[ℝ] ℝ)
  have ht1 : LocalCkHolder k θ t1.1 t1.2
      (fun x ↦ fderiv ℝ (fun y ↦ Real.log (g y)) x (S.X x)) Ω :=
    LocalCkHolder.bilin hΩ.isOpen hΩ.convex hΩ.isBounded hθ1 idL opNorm_id_eval_le_one
      (hlog_loc.toFDeriv hΩ.isOpen) hX_loc
  have hDu_k : LocalCkHolder k θ B_u K_Du (fderiv ℝ u) Ω :=
    localCkHolder_of_succ_exp hΩ.isOpen hΩ.convex hΩ.isBounded hθ1 (hu.toFDeriv hΩ.isOpen)
  have ht3_entry : ∀ i j : Fin (m + 1), LocalCkHolder k θ term_b.1 term_b.2
      (fun x ↦ (mongeAmpereHessian u x)⁻¹ i j *
        fderiv ℝ u x (fderiv ℝ (fderiv ℝ S.X) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) Ω := fun i j ↦ by
    have hinv := localCkHolder_inverseHessian hΩ.isOpen hΩ.convex hΩ.isBounded hθ1 hlam_H
      hu hell i j
    have hd2_ij : LocalCkHolder k θ B_x2 K_x2
        (fun x ↦ fderiv ℝ (fderiv ℝ S.X) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) Ω :=
      (hd2_loc (i, j)).mono Subset.rfl
        (Finset.le_sup (f := B_d2) (Finset.mem_univ (i, j)))
        (Finset.le_sup (f := K_d2) (Finset.mem_univ (i, j)))
    have hpair := LocalCkHolder.bilin hΩ.isOpen hΩ.convex hΩ.isBounded hθ1 idL
      opNorm_id_eval_le_one hDu_k hd2_ij
    exact hinv.mul hΩ.isOpen hΩ.convex hΩ.isBounded hθ1 hpair
  have ht3 : LocalCkHolder k θ B_t3 K_t3
      (fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (mongeAmpereHessian u x)⁻¹ i j *
          fderiv ℝ u x (fderiv ℝ (fderiv ℝ S.X) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) Ω := by
    have hs := LocalCkHolder.sum (Finset.univ : Finset (Fin (m + 1))) hΩ.isOpen fun i _ ↦
      LocalCkHolder.sum (Finset.univ : Finset (Fin (m + 1))) hΩ.isOpen fun j _ ↦ ht3_entry i j
    simpa [B_t3, K_t3, N, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hs
  exact ((ht1.add hΩ.isOpen hdiv_loc).add hΩ.isOpen ht3).neg

end Helpers

/-! ## Section 1: Shift-derivative `C^{2,θ}` estimate (`C^{2,θ} → C^{3,θ}`) -/

section ShiftC2

/-- **Uniform `C^{2,θ}` bound on shift derivatives `Du · S.X`**: for any `C⁵` uniformly convex
domain `Ω ⊆ ℝ^{m+1}`, `θ ∈ (0, 1)`, global shift family `S`, and `u ∈ C^{2,θ}(closure Ω) ∩ C³(Ω)`
solving `mongeAmpereDet u = g ∈ C^{1,θ}(Ω)` with `c_g ≤ g ≤ C_g` and `u = φ ∈ C^{3,θ}(closure Ω)`
on `frontier Ω`, the directional derivative `x ↦ fderiv ℝ u x (S.X x)` satisfies a uniform
`LocalCkHolder 2 θ` bound depending only on `(Ω, θ, S, lam_H, Lam_H, c_g, C_g, M_u, B_g, K_g, Mφ)`.
-/
theorem exists_mongeAmpere_shift_c2holder {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {θ : ℝ≥0} (hθ : 0 < θ) (hθ1 : θ < 1)
    (S : DomainShiftFamily m Ω)
    {lam_H Lam_H c_g C_g : ℝ}
    (hlam_H : 0 < lam_H) (hLam_H : lam_H ≤ Lam_H) (hc_g : 0 < c_g) (hCg : c_g ≤ C_g)
    (M_u B_g K_g Mφ : ℝ≥0) :
    ∃ B_d K_d : ℝ≥0,
      ∀ {u : DomainCkHolderSpace 2 θ ⟨Ω, hΩ.isOpen⟩ ℝ}
        {φ : DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ}
        {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        ‖u‖₊ ≤ M_u → ‖φ‖₊ ≤ Mφ →
        ContDiffOn ℝ 3 u.toAmbientFun Ω →
        UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H →
        LocalCkHolder 1 θ B_g K_g g Ω →
        (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u.toAmbientFun x = g x) →
        (∀ z (hz : z ∈ frontier Ω),
          u ⟨z, frontier_subset_closure hz⟩ = φ ⟨z, frontier_subset_closure hz⟩) →
        LocalCkHolder 2 θ B_d K_d (fun x ↦ fderiv ℝ u.toAmbientFun x (S.X x)) Ω := by
  let M_coeff : ℝ≥0 := invHessianCoeffM m lam_H M_u
  obtain ⟨C_sch, hC_sch, hsch⟩ := exists_global_schauder_bound hΩ hθ hθ1
    (lam := Lam_H⁻¹) (Lam := lam_H⁻¹) (inv_pos.2 (lt_of_lt_of_le hlam_H hLam_H)) M_coeff
  obtain ⟨B_F, K_F, hF⟩ := exists_localCkHolder_neg_jacobiRhs (k := 0) (by omega) hΩ hθ1.le S
    hlam_H hc_g hCg M_u M_u B_g K_g
  obtain ⟨C_bdry, hC_bdry, hbdry_q⟩ :=
    exists_domainCkHolder_shift_bdry (k := 2) (by omega) hΩ hθ hθ1.le S Mφ
  let B_d : ℝ≥0 := (C_sch * (((B_F : ℝ) + (K_F : ℝ)) + C_bdry)).toNNReal
  refine ⟨B_d, B_d, fun {u φ g} huM hφM hu3 hell hg hgbnd hdet hbdry ↦ ?_⟩
  let E := inverseHessianCoeffs hΩ.isOpen u hlam_H hLam_H hell
  have hu_loc : LocalCkHolder 2 θ M_u M_u u.toAmbientFun Ω :=
    (LocalCkHolder.of_domainCkHolder u).mono Subset.rfl huM huM
  have hF_loc := hF hell hu_loc hg hgbnd
  obtain ⟨f_dom, hf_eq, hf_norm⟩ :=
    exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hθ hF_loc
  obtain ⟨q_φ, hqφ_eq, hqφ_norm⟩ := hbdry_q φ hφM
  obtain ⟨w, ⟨hw_pde, hw_bdry⟩, _⟩ :=
    existsUnique_nonDivOpCLM_dirichlet hΩ hθ hθ1 E f_dom q_φ
  obtain ⟨D1u, hD1u_c, hD1u_eq⟩ := exists_continuousOn_fderiv_ext (by omega) hΩ.isOpen u
  obtain ⟨D1φ, hD1φ_c, hD1φ_eq⟩ := exists_continuousOn_fderiv_ext (by omega) hΩ.isOpen φ
  let q_S : Euc m → ℝ := fun x ↦ D1u x (S.X x)
  have hqS_cont : ContinuousOn q_S (closure Ω) :=
    hD1u_c.clm_apply S.contDiff_X.continuous.continuousOn
  have hqS_eq_Ω : EqOn q_S (fun x ↦ fderiv ℝ u.toAmbientFun x (S.X x)) Ω := fun x hx ↦ by
    simp only [q_S, hD1u_eq x hx]
  have hqS_cd : ContDiffOn ℝ 2 q_S Ω := by
    have hdu : ContDiffOn ℝ 2 (fderiv ℝ u.toAmbientFun) Ω :=
      hu3.fderiv_of_isOpen (m := 2) hΩ.isOpen (by norm_num)
    have hX2 : ContDiffOn ℝ 2 S.X Ω :=
      (S.contDiff_X.of_le (by norm_num)).contDiffOn
    exact (hdu.clm_apply hX2).congr fun x hx ↦ hqS_eq_Ω hx
  have hqφ_cl : EqOn (fun x ↦ D1φ x (S.X x)) q_φ.toAmbientFun (closure Ω) := by
    refine eqOn_closure_of_continuousOn_eqOn_open
      (hD1φ_c.clm_apply S.contDiff_X.continuous.continuousOn) q_φ.continuousOn_closure ?_
    intro x hx
    change D1φ x (S.X x) = q_φ.toAmbientFun x
    rw [hD1φ_eq x hx, q_φ.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
      hqφ_eq x hx]
  have hbdry_amb : EqOn u.toAmbientFun φ.toAmbientFun (frontier Ω) := fun z hz ↦ by
    rw [u.toAmbientFun_of_mem (frontier_subset_closure hz),
      φ.toAmbientFun_of_mem (frontier_subset_closure hz),
      DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
    exact hbdry z hz
  have htrace := eq_on_frontier_fderiv_shift hΩ.isOpen S
    u.continuousOn_closure φ.continuousOn_closure
    hD1u_c hD1u_eq hD1φ_c hD1φ_eq
    ((u.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero)
    ((φ.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero) hbdry_amb
  have hqS_bdry : ∀ z (hz : z ∈ frontier Ω), q_S z = w ⟨z, frontier_subset_closure hz⟩ :=
    fun z hz ↦ by
      have hclz : D1φ z (S.X z) = q_φ.toAmbientFun z := hqφ_cl (frontier_subset_closure hz)
      rw [show q_S z = D1u z (S.X z) from rfl, htrace z hz, hclz,
        q_φ.toAmbientFun_of_mem (frontier_subset_closure hz),
        DomainCkHolderSpace.toFun_eq_coe, hw_bdry z hz]
  have hqS_pde : ∀ x (hx : x ∈ Ω),
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a x i j * fderiv ℝ (fderiv ℝ q_S) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        -(nonDivOpCLM hΩ.isBounded hΩ.convex hθ hθ1.le E w ⟨x, subset_closure hx⟩) := by
    intro x hx
    have hev : q_S =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u.toAmbientFun y (S.X y) :=
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ hqS_eq_Ω hy
    rw [hev.fderiv.fderiv_eq, hw_pde, hf_eq x hx]
    have hE_a : ∀ i j, E.a x i j = (mongeAmpereHessian u.toAmbientFun x)⁻¹ i j := fun i j ↦ by
      simpa only [E] using
        congrFun (congrFun (inverseHessianCoeffs_a_eq_inv hΩ.isOpen u hlam_H hLam_H hell hx) i) j
    simp_rw [hE_a]
    have hjac := mongeAmpere_jacobi_identity hΩ.isOpen hu3
      ((S.contDiff_X.of_le (by norm_num)).contDiffOn) hg.contDiffOn
      (fun y hy ↦ lt_of_lt_of_le hc_g (hgbnd y hy).1) hdet hx
    rw [hjac, neg_neg]
  have hqS_eq_w := eq_of_nonDivOpCLM_eq_and_eqOn_frontier hΩ hθ hθ1.le E
    (fun x _ ↦ inverseHessianCoeffs_b hΩ.isOpen u hlam_H hLam_H hell x)
    (fun x _ ↦ inverseHessianCoeffs_c hΩ.isOpen u hlam_H hLam_H hell x)
    w hqS_cont hqS_cd hqS_bdry hqS_pde
  have hEM : E.M ≤ M_coeff := by
    rw [inverseHessianCoeffs_M]
    exact max_le_max_left _ (mul_le_mul_of_nonneg_left huM zero_le)
  have hw_norm : ‖w‖ ≤ (B_d : ℝ) := by
    have h1 := hsch E (by simp [E]) (by simp [E]) hEM w q_φ hw_bdry
    rw [hw_pde] at h1
    have hf_norm' : ‖f_dom‖ ≤ (B_F : ℝ) + (K_F : ℝ) := by
      simpa using hf_norm
    have h2 : ‖w‖ ≤ C_sch * (((B_F : ℝ) + (K_F : ℝ)) + C_bdry) :=
      h1.trans (mul_le_mul_of_nonneg_left (add_le_add hf_norm' hqφ_norm) hC_sch.le)
    exact h2.trans (Real.le_coe_toNNReal _)
  have hw_nn : ‖w‖₊ ≤ B_d := by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hw_norm
  refine ((LocalCkHolder.of_domainCkHolder w).mono Subset.rfl hw_nn hw_nn).congr hΩ.isOpen
    fun x hx ↦ ?_
  rw [w.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
    ← hqS_eq_w x (subset_closure hx)]
  exact (hqS_eq_Ω hx).symm

end ShiftC2

/-! ## Section 2: Shift-derivative `C^{3,α}` estimate (`C^{3,α} → C^{4,α}`) -/

section ShiftC3

/-- **Uniform `C^{3,α}` bound on shift derivatives `Du · S.X`**: lifts a `C^{3,α}` solution
`u : DomainCkHolderSpace 3 α` of `mongeAmpereDet u = g ∈ C^{2,α}(Ω)` (`c_g ≤ g ≤ C_g`) with
`u = φ ∈ C^{4,α}(closure Ω)` on `frontier Ω` to a uniform `LocalCkHolder 3 α` bound on `Du · S.X`,
using `JacobiIdentity.exists_c3alpha_of_c2alpha` and `localCkHolder_inverseHessian` (`k = 1`). -/
theorem exists_mongeAmpere_shift_c3holder {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (S : DomainShiftFamily m Ω)
    {lam_H Lam_H c_g C_g : ℝ}
    (hlam_H : 0 < lam_H) (hLam_H : lam_H ≤ Lam_H) (hc_g : 0 < c_g) (hCg : c_g ≤ C_g)
    (M_u B_g K_g Mφ : ℝ≥0) :
    ∃ B_d K_d : ℝ≥0,
      ∀ {u : DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ}
        {φ : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ}
        {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        ‖u‖₊ ≤ M_u → ‖φ‖₊ ≤ Mφ →
        UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H →
        LocalCkHolder 2 α B_g K_g g Ω →
        (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u.toAmbientFun x = g x) →
        (∀ z (hz : z ∈ frontier Ω),
          u ⟨z, frontier_subset_closure hz⟩ = φ ⟨z, frontier_subset_closure hz⟩) →
        LocalCkHolder 3 α B_d K_d (fun x ↦ fderiv ℝ u.toAmbientFun x (S.X x)) Ω := by
  let incl23 : DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionOrderL (k := 2) hΩ.isBounded hΩ.convex hα1.le
  let M_u2 : ℝ≥0 := ‖incl23‖₊ * M_u
  let M_coeff : ℝ≥0 := invHessianCoeffM m lam_H M_u2
  let D : ℝ≥0 := (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)
  let c_det : ℝ≥0 := (lam_H ^ (m + 1)).toNNReal
  let dt := detBound D 1 (m + 1) M_u M_u
  let ad := detBound D 1 (m + 1) (max M_u 1) M_u
  let gi := invBound D c_det 1 dt.1 dt.2
  let inv_b := bilinBound D 1 1 ad.1 ad.2 gi.1 gi.2
  let M_a : ℝ≥0 := max inv_b.1 inv_b.2
  obtain ⟨C₃, hC₃, hc3⟩ := exists_c3alpha_of_c2alpha hΩ hα hα1
    (lam := Lam_H⁻¹) (Lam := lam_H⁻¹) (inv_pos.2 (lt_of_lt_of_le hlam_H hLam_H)) M_coeff M_a
  obtain ⟨B_F, K_F, hF⟩ := exists_localCkHolder_neg_jacobiRhs (k := 1) le_rfl hΩ hα1.le S
    hlam_H hc_g hCg M_u M_u B_g K_g
  obtain ⟨C_bdry, hC_bdry, hbdry_q⟩ :=
    exists_domainCkHolder_shift_bdry (k := 3) le_rfl hΩ hα hα1.le S Mφ
  let B_d : ℝ≥0 := (C₃ * ((B_F : ℝ) + (K_F : ℝ) + C_bdry)).toNNReal
  refine ⟨B_d, B_d, fun {u φ g} huM hφM hell hg hgbnd hdet hbdry ↦ ?_⟩
  let u₂ : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := incl23 u
  have hu2_eq_cl : ∀ z : closure Ω, u₂ z = u z := fun z ↦ by
    simp only [u₂, incl23, DomainCkHolderSpace.inclusionOrderL_apply]
  have hu2_ev : ∀ x ∈ Ω, u₂.toAmbientFun =ᶠ[𝓝 x] u.toAmbientFun := fun x hx ↦ by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
    rw [u₂.toAmbientFun_of_mem (subset_closure hy), u.toAmbientFun_of_mem (subset_closure hy),
      DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
    exact hu2_eq_cl ⟨y, subset_closure hy⟩
  have hu2_hess : ∀ x ∈ Ω,
      mongeAmpereHessian u₂.toAmbientFun x = mongeAmpereHessian u.toAmbientFun x := fun x hx ↦ by
    ext i j
    rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, (hu2_ev x hx).fderiv.fderiv_eq]
  have hu2_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u₂.toAmbientFun) lam_H Lam_H := by
    rw [uniformlyEllipticOn_iff] at hell ⊢
    refine ⟨hell.1, hell.2.1, fun x hx ↦ ?_⟩
    rw [hu2_hess x hx]
    exact hell.2.2 hx
  have hu2_norm : ‖u₂‖₊ ≤ M_u2 := by
    change ‖incl23 u‖₊ ≤ ‖incl23‖₊ * M_u
    exact (incl23.le_opNNNorm u).trans (mul_le_mul_of_nonneg_left huM zero_le)
  let E := inverseHessianCoeffs hΩ.isOpen u₂ hlam_H hLam_H hu2_ell
  have hu_loc : LocalCkHolder 3 α M_u M_u u.toAmbientFun Ω :=
    (LocalCkHolder.of_domainCkHolder u).mono Subset.rfl huM huM
  have ha_reg : ∀ i j : Fin (m + 1), LocalCkHolder 1 α M_a M_a (fun x ↦ E.a x i j) Ω := fun i j ↦ by
    have hinv := localCkHolder_inverseHessian (k := 1) hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le
      hlam_H hu_loc hell i j
    refine (hinv.mono Subset.rfl (le_max_left _ _) (le_max_right _ _)).congr hΩ.isOpen fun x hx ↦ ?_
    have h1 := congrFun (congrFun
      (inverseHessianCoeffs_a_eq_inv hΩ.isOpen u₂ hlam_H hLam_H hu2_ell hx) i) j
    rw [hu2_hess x hx] at h1
    exact h1
  have hF_loc := hF hell hu_loc hg hgbnd
  have hF0_loc := localCkHolder_of_succ_exp hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le hF_loc
  obtain ⟨f_dom, hf_eq, _⟩ :=
    exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hα hF0_loc
  obtain ⟨q_φ₃, hqφ3_eq, hqφ3_norm⟩ := hbdry_q φ hφM
  let q_φ₂ : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := incl23 q_φ₃
  have hqφ2_eq_cl : ∀ z : closure Ω, q_φ₂ z = q_φ₃ z := fun z ↦ by
    simp only [q_φ₂, incl23, DomainCkHolderSpace.inclusionOrderL_apply]
  obtain ⟨w, ⟨hw_pde, hw_bdry⟩, _⟩ :=
    existsUnique_nonDivOpCLM_dirichlet hΩ hα hα1 E f_dom q_φ₂
  obtain ⟨D1u, hD1u_c, hD1u_eq⟩ := exists_continuousOn_fderiv_ext (by omega) hΩ.isOpen u
  obtain ⟨D1φ, hD1φ_c, hD1φ_eq⟩ := exists_continuousOn_fderiv_ext (by omega) hΩ.isOpen φ
  let q_S : Euc m → ℝ := fun x ↦ D1u x (S.X x)
  have hqS_cont : ContinuousOn q_S (closure Ω) :=
    hD1u_c.clm_apply S.contDiff_X.continuous.continuousOn
  have hqS_eq_Ω : EqOn q_S (fun x ↦ fderiv ℝ u.toAmbientFun x (S.X x)) Ω := fun x hx ↦ by
    simp only [q_S, hD1u_eq x hx]
  have hqS_cd : ContDiffOn ℝ 2 q_S Ω := by
    have hdu : ContDiffOn ℝ 2 (fderiv ℝ u.toAmbientFun) Ω :=
      u.contDiffOn.fderiv_of_isOpen (m := 2) hΩ.isOpen (by norm_num)
    have hX2 : ContDiffOn ℝ 2 S.X Ω :=
      (S.contDiff_X.of_le (by norm_num)).contDiffOn
    exact (hdu.clm_apply hX2).congr fun x hx ↦ hqS_eq_Ω hx
  have hqφ_cl : EqOn (fun x ↦ D1φ x (S.X x)) q_φ₃.toAmbientFun (closure Ω) := by
    refine eqOn_closure_of_continuousOn_eqOn_open
      (hD1φ_c.clm_apply S.contDiff_X.continuous.continuousOn) q_φ₃.continuousOn_closure ?_
    intro x hx
    change D1φ x (S.X x) = q_φ₃.toAmbientFun x
    rw [hD1φ_eq x hx, q_φ₃.toAmbientFun_of_mem (subset_closure hx),
      DomainCkHolderSpace.toFun_eq_coe, hqφ3_eq x hx]
  have hbdry_amb : EqOn u.toAmbientFun φ.toAmbientFun (frontier Ω) := fun z hz ↦ by
    rw [u.toAmbientFun_of_mem (frontier_subset_closure hz),
      φ.toAmbientFun_of_mem (frontier_subset_closure hz),
      DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
    exact hbdry z hz
  have htrace := eq_on_frontier_fderiv_shift hΩ.isOpen S
    u.continuousOn_closure φ.continuousOn_closure
    hD1u_c hD1u_eq hD1φ_c hD1φ_eq
    ((u.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero)
    ((φ.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero) hbdry_amb
  have hqS_bdry : ∀ z (hz : z ∈ frontier Ω), q_S z = w ⟨z, frontier_subset_closure hz⟩ :=
    fun z hz ↦ by
      have hclz : D1φ z (S.X z) = q_φ₃.toAmbientFun z := hqφ_cl (frontier_subset_closure hz)
      rw [show q_S z = D1u z (S.X z) from rfl, htrace z hz, hclz,
        q_φ₃.toAmbientFun_of_mem (frontier_subset_closure hz),
        DomainCkHolderSpace.toFun_eq_coe, ← hqφ2_eq_cl ⟨z, frontier_subset_closure hz⟩,
        hw_bdry z hz]
  have hqS_pde : ∀ x (hx : x ∈ Ω),
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a x i j * fderiv ℝ (fderiv ℝ q_S) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        -(nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E w ⟨x, subset_closure hx⟩) := by
    intro x hx
    have hev : q_S =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u.toAmbientFun y (S.X y) :=
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ hqS_eq_Ω hy
    rw [hev.fderiv.fderiv_eq, hw_pde, hf_eq x hx]
    have hE_a : ∀ i j, E.a x i j = (mongeAmpereHessian u.toAmbientFun x)⁻¹ i j := fun i j ↦ by
      have h1 := congrFun (congrFun
        (inverseHessianCoeffs_a_eq_inv hΩ.isOpen u₂ hlam_H hLam_H hu2_ell hx) i) j
      rw [hu2_hess x hx] at h1
      exact h1
    simp_rw [hE_a]
    have hg1 : ContDiffOn ℝ 1 g Ω := hg.contDiffOn.of_le (by norm_num)
    have hjac := mongeAmpere_jacobi_identity hΩ.isOpen u.contDiffOn
      ((S.contDiff_X.of_le (by norm_num)).contDiffOn) hg1
      (fun y hy ↦ lt_of_lt_of_le hc_g (hgbnd y hy).1) hdet hx
    rw [hjac, neg_neg]
  have hqS_eq_w := eq_of_nonDivOpCLM_eq_and_eqOn_frontier hΩ hα hα1.le E
    (fun x _ ↦ inverseHessianCoeffs_b hΩ.isOpen u₂ hlam_H hLam_H hu2_ell x)
    (fun x _ ↦ inverseHessianCoeffs_c hΩ.isOpen u₂ hlam_H hLam_H hu2_ell x)
    w hqS_cont hqS_cd hqS_bdry hqS_pde
  have hEM : E.M ≤ M_coeff := by
    rw [inverseHessianCoeffs_M]
    exact max_le_max_left _ (mul_le_mul_of_nonneg_left hu2_norm zero_le)
  have hw_bdry3 : ∀ z (hz : z ∈ frontier Ω),
      w ⟨z, frontier_subset_closure hz⟩ = q_φ₃ ⟨z, frontier_subset_closure hz⟩ := fun z hz ↦ by
    rw [hw_bdry z hz, hqφ2_eq_cl ⟨z, frontier_subset_closure hz⟩]
  have hLw_loc : LocalCkHolder 1 α B_F K_F
      (nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E w).toAmbientFun Ω := by
    rw [hw_pde]
    refine hF_loc.congr hΩ.isOpen fun x hx ↦ ?_
    rw [f_dom.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe, hf_eq x hx]
  obtain ⟨w₃, hw3_eq, hw3_norm⟩ := hc3 E (by simp [E]) (by simp [E]) hEM
    (fun x _ ↦ inverseHessianCoeffs_b hΩ.isOpen u₂ hlam_H hLam_H hu2_ell x)
    (fun x _ ↦ inverseHessianCoeffs_c hΩ.isOpen u₂ hlam_H hLam_H hu2_ell x)
    ha_reg w q_φ₃ B_F K_F hw_bdry3 hLw_loc
  have hw3_le : ‖w₃‖ ≤ (B_d : ℝ) := by
    have h1 : ‖w₃‖ ≤ C₃ * ((B_F : ℝ) + (K_F : ℝ) + C_bdry) :=
      hw3_norm.trans (mul_le_mul_of_nonneg_left (by linarith [hqφ3_norm]) hC₃.le)
    exact h1.trans (Real.le_coe_toNNReal _)
  have hw3_nn : ‖w₃‖₊ ≤ B_d := by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hw3_le
  refine ((LocalCkHolder.of_domainCkHolder w₃).mono Subset.rfl hw3_nn hw3_nn).congr hΩ.isOpen
    fun x hx ↦ ?_
  rw [w₃.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
    hw3_eq x (subset_closure hx), ← hqS_eq_w x (subset_closure hx)]
  exact (hqS_eq_Ω hx).symm

end ShiftC3

/-! ## Section 3: Global `C^{2,γ} → C^{4,α}` bootstrap -/

section GlobalBootstrap

private lemma exists_domainCkHolder_from_c5_bound {m : ℕ}
    {Ω : Set (Euc m)} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {θ : ℝ≥0} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {Mφ : ℝ} (_hMφ : 0 ≤ Mφ) :
    ∃ Mφ₄ : ℝ≥0,
      ∀ {φ : Euc m → ℝ},
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
        (∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        ∃ φ₄ : DomainCkHolderSpace 4 θ ⟨Ω, hΩ.isOpen⟩ ℝ,
          (∀ x (hx : x ∈ closure Ω), φ₄ ⟨x, hx⟩ = φ x) ∧ ‖φ₄‖₊ ≤ Mφ₄ := by
  let B : ℝ≥0 := Mφ.toNNReal
  let K : ℝ≥0 := B * (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - θ)
  let Mφ₄ : ℝ≥0 := ((5 : ℝ) * (B : ℝ) + (K : ℝ)).toNNReal
  refine ⟨Mφ₄, fun {φ} hφ_cont hφ_cd hφ_bdd ↦ ?_⟩
  have hloc : LocalCkHolder 4 θ B K φ Ω :=
    localCkHolder_of_contDiffOn_succ_bound hΩ.isOpen hΩ.convex hΩ.isBounded hθ1 hφ_cd
      fun r hr x hx ↦ (hφ_bdd r hr x hx).trans (Real.le_coe_toNNReal _)
  obtain ⟨φ₄, hφ4_eq, hφ4_norm⟩ :=
    exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hθ hloc
  have hcl : EqOn φ₄.toAmbientFun φ (closure Ω) :=
    eqOn_closure_of_continuousOn_eqOn_open φ₄.continuousOn_closure hφ_cont fun x hx ↦ by
      rw [φ₄.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
        hφ4_eq x hx]
  refine ⟨φ₄, fun x hx ↦ ?_, ?_⟩
  · have h := hcl hx
    rwa [φ₄.toAmbientFun_of_mem hx, DomainCkHolderSpace.toFun_eq_coe] at h
  · rw [← NNReal.coe_le_coe, coe_nnNorm]
    have h5 : ((4 + 1 : ℕ) : ℝ) * (B : ℝ) + (K : ℝ) = (5 : ℝ) * (B : ℝ) + (K : ℝ) := by norm_num
    rw [h5] at hφ4_norm
    exact hφ4_norm.trans (Real.le_coe_toNNReal _)

private lemma exists_c2_to_c3_step {m : ℕ}
    {Ω : Set (Euc m)} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {θ : ℝ≥0} (hθ : 0 < θ) (hθ1 : θ < 1)
    {lam_H Lam_H c_g C_g : ℝ}
    (hlam_H : 0 < lam_H) (hLam_H : lam_H ≤ Lam_H) (hc_g : 0 < c_g) (hCg : c_g ≤ C_g)
    (M_u B_g K_g Mφ : ℝ≥0) :
    ∃ M_u3 : ℝ, 0 < M_u3 ∧
      ∀ {u : DomainCkHolderSpace 2 θ ⟨Ω, hΩ.isOpen⟩ ℝ}
        {φ : DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ}
        {g : Euc m → ℝ},
        ‖u‖₊ ≤ M_u → ‖φ‖₊ ≤ Mφ →
        ContDiffOn ℝ 3 u.toAmbientFun Ω →
        UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H →
        LocalCkHolder 1 θ B_g K_g g Ω →
        (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u.toAmbientFun x = g x) →
        (∀ z (hz : z ∈ frontier Ω),
          u ⟨z, frontier_subset_closure hz⟩ = φ ⟨z, frontier_subset_closure hz⟩) →
        ∃ u₃ : DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ,
          (∀ x (hx : x ∈ closure Ω), u₃ ⟨x, hx⟩ = u ⟨x, hx⟩) ∧ ‖u₃‖ ≤ M_u3 := by
  obtain ⟨ι, hfin, S, hcov⟩ :=
    exists_mongeAmpere_shift_cover (k := 1) le_rfl (by omega) hΩ hθ hθ1.le
  choose B_idx K_idx hS_idx using fun idx : ι ↦
    exists_mongeAmpere_shift_c2holder hΩ hθ hθ1 (S idx) hlam_H hLam_H hc_g hCg M_u B_g K_g Mφ
  let B_d : ℝ≥0 := Finset.univ.sup B_idx
  let K_d : ℝ≥0 := Finset.univ.sup K_idx
  obtain ⟨M_u3, hMu3_pos, hpatch⟩ := hcov hlam_H hLam_H M_u M_u B_d K_d B_g K_g
  refine ⟨M_u3, hMu3_pos, fun {u φ g} huM hφM hu3 hell hg hgbnd hdet hbdry ↦ ?_⟩
  have hu_loc : LocalCkHolder 2 θ M_u M_u u.toAmbientFun Ω :=
    (LocalCkHolder.of_domainCkHolder u).mono Subset.rfl huM huM
  have hdir : ∀ idx : ι, LocalCkHolder 2 θ B_d K_d
      (fun x ↦ fderiv ℝ u.toAmbientFun x ((S idx).X x)) Ω := fun idx ↦
    (hS_idx idx huM hφM hu3 hell hg hgbnd hdet hbdry).mono Subset.rfl
      (Finset.le_sup (f := B_idx) (Finset.mem_univ idx))
      (Finset.le_sup (f := K_idx) (Finset.mem_univ idx))
  obtain ⟨u₃, hu3_eq, hu3_norm⟩ := hpatch hell hu_loc hg hdet hdir
  have hcl : EqOn u₃.toAmbientFun u.toAmbientFun (closure Ω) :=
    eqOn_closure_of_continuousOn_eqOn_open u₃.continuousOn_closure u.continuousOn_closure
      fun x hx ↦ by
        rw [u₃.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
          hu3_eq x hx]
  refine ⟨u₃, fun x hx ↦ ?_, hu3_norm⟩
  have h := hcl hx
  rwa [u₃.toAmbientFun_of_mem hx, u.toAmbientFun_of_mem hx,
    DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe] at h

private lemma exists_c3_to_c4_step {m : ℕ}
    {Ω : Set (Euc m)} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam_H Lam_H c_g C_g : ℝ}
    (hlam_H : 0 < lam_H) (hLam_H : lam_H ≤ Lam_H) (hc_g : 0 < c_g) (hCg : c_g ≤ C_g)
    (M_u B_g K_g Mφ : ℝ≥0) :
    ∃ M_u4 : ℝ, 0 < M_u4 ∧
      ∀ {u : DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ}
        {φ : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ}
        {g : Euc m → ℝ},
        ‖u‖₊ ≤ M_u → ‖φ‖₊ ≤ Mφ →
        UniformlyEllipticOn Ω (mongeAmpereHessian u.toAmbientFun) lam_H Lam_H →
        LocalCkHolder 2 α B_g K_g g Ω →
        (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u.toAmbientFun x = g x) →
        (∀ z (hz : z ∈ frontier Ω),
          u ⟨z, frontier_subset_closure hz⟩ = φ ⟨z, frontier_subset_closure hz⟩) →
        ∃ u₄ : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ,
          (∀ x (hx : x ∈ closure Ω), u₄ ⟨x, hx⟩ = u ⟨x, hx⟩) ∧ ‖u₄‖ ≤ M_u4 := by
  obtain ⟨ι, hfin, S, hcov⟩ :=
    exists_mongeAmpere_shift_cover (k := 2) (by omega) le_rfl hΩ hα hα1.le
  choose B_idx K_idx hS_idx using fun idx : ι ↦
    exists_mongeAmpere_shift_c3holder hΩ hα hα1 (S idx) hlam_H hLam_H hc_g hCg M_u B_g K_g Mφ
  let B_d : ℝ≥0 := Finset.univ.sup B_idx
  let K_d : ℝ≥0 := Finset.univ.sup K_idx
  obtain ⟨M_u4, hMu4_pos, hpatch⟩ := hcov hlam_H hLam_H M_u M_u B_d K_d B_g K_g
  refine ⟨M_u4, hMu4_pos, fun {u φ g} huM hφM hell hg hgbnd hdet hbdry ↦ ?_⟩
  have hu_loc : LocalCkHolder 3 α M_u M_u u.toAmbientFun Ω :=
    (LocalCkHolder.of_domainCkHolder u).mono Subset.rfl huM huM
  have hdir : ∀ idx : ι, LocalCkHolder 3 α B_d K_d
      (fun x ↦ fderiv ℝ u.toAmbientFun x ((S idx).X x)) Ω := fun idx ↦
    (hS_idx idx huM hφM hell hg hgbnd hdet hbdry).mono Subset.rfl
      (Finset.le_sup (f := B_idx) (Finset.mem_univ idx))
      (Finset.le_sup (f := K_idx) (Finset.mem_univ idx))
  obtain ⟨u₄, hu4_eq, hu4_norm⟩ := hpatch hell hu_loc hg hdet hdir
  have hcl : EqOn u₄.toAmbientFun u.toAmbientFun (closure Ω) :=
    eqOn_closure_of_continuousOn_eqOn_open u₄.continuousOn_closure u.continuousOn_closure
      fun x hx ↦ by
        rw [u₄.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
          hu4_eq x hx]
  refine ⟨u₄, fun x hx ↦ ?_, hu4_norm⟩
  have h := hcl hx
  rwa [u₄.toAmbientFun_of_mem hx, u.toAmbientFun_of_mem hx,
    DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe] at h

/-- **Global `C^{4,α}` a priori estimate for Monge–Ampère (`Ω ⊆ ℝ^{m+1}`)**:
every classical convex `C⁴(Ω) ∩ C²(closure Ω)` solution of `mongeAmpereDet u = g ∈ C^{2,α}(Ω)`
(`0 < c_g ≤ g ≤ C_g`) with `C⁵` boundary datum `φ` belongs to `DomainCkHolderSpace 4 α` with
uniform norm bound `M₄ > 0` depending only on `(Ω, α, c_g, C_g, B_g, K_g, Mφ)`. -/
theorem exists_mongeAmpere_c4alpha_bound_succ {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {c_g C_g Mφ : ℝ} {B_g K_g : ℝ≥0}
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hMφ : 0 ≤ Mφ) :
    ∃ M₄ : ℝ, 0 < M₄ ∧
      ∀ {u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {D1u : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
        {D2u : EuclideanSpace ℝ (Fin (m + 1)) →
          (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
        ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
        ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
        LocalCkHolder 2 α B_g K_g g Ω →
        (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
        (∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        EqOn u φ (frontier Ω) →
        ∃ u₄ : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ,
          (∀ x (hx : x ∈ closure Ω), u₄ ⟨x, hx⟩ = u x) ∧ ‖u₄‖ ≤ M₄ := by
  -- Step 1: Global Evans–Krylov `C^{2,γ}` constants.
  obtain ⟨γ, C₂, M₂, lam_H, Lam_H, _, _, hγ, hγ1, hM₂_pos, hlamH, hLamH, _, _, hEK⟩ :=
    exists_mongeAmpere_c2gamma_bound_succ hΩ hc_g hCg (K_g := (B_g : ℝ)) (NNReal.coe_nonneg B_g) hMφ
  let M_u2γ : ℝ≥0 := ((3 : ℝ) * (M₂.toNNReal : ℝ) + (C₂ : ℝ)).toNNReal
  obtain ⟨Mφ₄γ, hφ4γ⟩ := exists_domainCkHolder_from_c5_bound hΩ hγ hγ1.le hMφ
  obtain ⟨Mφ₄α, hφ4α⟩ := exists_domainCkHolder_from_c5_bound hΩ hα hα1.le hMφ
  let incl34γ : DomainCkHolderSpace 4 γ ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionOrderL (k := 3) hΩ.isBounded hΩ.convex hγ1.le
  let incl34α : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionOrderL (k := 3) hΩ.isBounded hΩ.convex hα1.le
  let incl23γα : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionOrderL (k := 2) hΩ.isBounded hΩ.convex hα1.le
  let Mφ₃γ : ℝ≥0 := ‖incl34γ‖₊ * Mφ₄γ
  let Mφ₃α : ℝ≥0 := ‖incl34α‖₊ * Mφ₄α
  let K_gγ : ℝ≥0 := B_g * (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - γ)
  let K_gα : ℝ≥0 := B_g * (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)
  -- Step 2: Uniform stage constants: `C^{2,γ} → C^{3,γ} → C^{2,α} → C^{3,α} → C^{4,α}`.
  obtain ⟨M_u3γ, hMu3γ_pos, hstep1⟩ :=
    exists_c2_to_c3_step hΩ hγ hγ1 hlamH hLamH hc_g hCg M_u2γ B_g K_gγ Mφ₃γ
  let M_u2α : ℝ≥0 := ‖incl23γα‖₊ * M_u3γ.toNNReal
  obtain ⟨M_u3α, hMu3α_pos, hstep2⟩ :=
    exists_c2_to_c3_step hΩ hα hα1 hlamH hLamH hc_g hCg M_u2α B_g K_gα Mφ₃α
  obtain ⟨M₄, hM₄_pos, hstep3⟩ :=
    exists_c3_to_c4_step hΩ hα hα1 hlamH hLamH hc_g hCg M_u3α.toNNReal B_g K_g Mφ₄α
  refine ⟨M₄, hM₄_pos, fun {u φ g D1u D2u} hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq
      hg hgbnd hdet hφ_cont hφ_cd hφ_bdd hbdry ↦ ?_⟩
  -- Apply global Evans–Krylov `C^{2,γ}`.
  obtain ⟨hu_c2, hu_hol, hu_ell, _⟩ := hEK hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq
    hg.contDiffOn hgbnd hdet
    (fun x hx ↦ hg.norm_le 1 (by omega) x hx)
    (fun x hx ↦ hg.norm_le 2 le_rfl x hx)
    hφ_cont (hφ_cd.of_le (by norm_num)) (fun j hj x hx ↦ hφ_bdd j (by omega) x hx) hbdry
  have hu_loc2γ : LocalCkHolder 2 γ M₂.toNNReal C₂ u Ω :=
    { contDiffOn := hu_cd.of_le (by norm_num)
      norm_le := fun r hr x hx ↦ (hu_c2 r hr x hx).trans (Real.le_coe_toNNReal _)
      holder := hu_hol }
  obtain ⟨u₂γ, hu2γ_eq, hu2γ_norm⟩ :=
    exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hγ hu_loc2γ
  have hu2γ_cl : ∀ x (hx : x ∈ closure Ω), u₂γ ⟨x, hx⟩ = u x := by
    have hcl := eqOn_closure_of_continuousOn_eqOn_open u₂γ.continuousOn_closure hu_cont
      fun x hx ↦ by
        rw [u₂γ.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
          hu2γ_eq x hx]
    intro x hx
    have h := hcl hx
    rwa [u₂γ.toAmbientFun_of_mem hx, DomainCkHolderSpace.toFun_eq_coe] at h
  have hu2γ_nn : ‖u₂γ‖₊ ≤ M_u2γ := by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    have h3 : ((2 + 1 : ℕ) : ℝ) * (M₂.toNNReal : ℝ) + (C₂ : ℝ) =
        (3 : ℝ) * (M₂.toNNReal : ℝ) + (C₂ : ℝ) := by norm_num
    rw [h3] at hu2γ_norm
    exact hu2γ_norm.trans (Real.le_coe_toNNReal _)
  have hcongr_amb : ∀ {k : ℕ} {θ : ℝ≥0} (v : DomainCkHolderSpace k θ ⟨Ω, hΩ.isOpen⟩ ℝ),
      (∀ x (hx : x ∈ closure Ω), v ⟨x, hx⟩ = u x) →
      ContDiffOn ℝ 3 v.toAmbientFun Ω ∧
      UniformlyEllipticOn Ω (mongeAmpereHessian v.toAmbientFun) lam_H Lam_H ∧
      (∀ x ∈ Ω, mongeAmpereDet v.toAmbientFun x = g x) := fun {k θ} v hv_cl ↦ by
    have hv_eq : EqOn v.toAmbientFun u Ω := fun x hx ↦ by
      rw [v.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
        hv_cl x (subset_closure hx)]
    have hv_ev : ∀ x ∈ Ω, v.toAmbientFun =ᶠ[𝓝 x] u := fun x hx ↦
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ hv_eq hy
    have hv_hess : ∀ x ∈ Ω, mongeAmpereHessian v.toAmbientFun x = mongeAmpereHessian u x :=
      fun x hx ↦ by
        ext i j
        rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, (hv_ev x hx).fderiv.fderiv_eq]
    refine ⟨(hu_cd.of_le (by norm_num)).congr hv_eq, ?_, fun x hx ↦ ?_⟩
    · rw [uniformlyEllipticOn_iff] at hu_ell ⊢
      refine ⟨hu_ell.1, hu_ell.2.1, fun x hx ↦ ?_⟩
      rw [hv_hess x hx]
      exact hu_ell.2.2 hx
    · rw [← det_mongeAmpereHessian, hv_hess x hx, det_mongeAmpereHessian, hdet x hx]
  obtain ⟨φ₄γ, hφ4γ_cl, hφ4γ_nn⟩ := hφ4γ hφ_cont hφ_cd hφ_bdd
  obtain ⟨φ₄α, hφ4α_cl, hφ4α_nn⟩ := hφ4α hφ_cont hφ_cd hφ_bdd
  let φ₃γ : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ := incl34γ φ₄γ
  have hφ3γ_nn : ‖φ₃γ‖₊ ≤ Mφ₃γ :=
    (incl34γ.le_opNNNorm φ₄γ).trans (mul_le_mul_of_nonneg_left hφ4γ_nn zero_le)
  let φ₃α : DomainCkHolderSpace 3 α ⟨Ω, hΩ.isOpen⟩ ℝ := incl34α φ₄α
  have hφ3α_nn : ‖φ₃α‖₊ ≤ Mφ₃α :=
    (incl34α.le_opNNNorm φ₄α).trans (mul_le_mul_of_nonneg_left hφ4α_nn zero_le)
  have hg1γ : LocalCkHolder 1 γ B_g K_gγ g Ω :=
    localCkHolder_of_succ_exp hΩ.isOpen hΩ.convex hΩ.isBounded hγ1.le hg
  have hg1α : LocalCkHolder 1 α B_g K_gα g Ω :=
    localCkHolder_of_succ_exp hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le hg
  -- Stage 1: `C^{2,γ} → C^{3,γ}`.
  obtain ⟨hu2γ_cd3, hu2γ_ell, hu2γ_det⟩ := hcongr_amb u₂γ hu2γ_cl
  obtain ⟨u₃γ, hu3γ_eq, hu3γ_norm⟩ := hstep1 hu2γ_nn hφ3γ_nn hu2γ_cd3 hu2γ_ell hg1γ hgbnd hu2γ_det
    fun z hz ↦ by
      rw [hu2γ_cl z (frontier_subset_closure hz), hbdry hz]
      simp only [φ₃γ, incl34γ, DomainCkHolderSpace.inclusionOrderL_apply]
      exact (hφ4γ_cl z (frontier_subset_closure hz)).symm
  -- Stage 2: `C^{3,γ} → C^{2,α}` via `inclusionOrderL`.
  let u₂α : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := incl23γα u₃γ
  have hu2α_cl : ∀ x (hx : x ∈ closure Ω), u₂α ⟨x, hx⟩ = u x := fun x hx ↦ by
    simp only [u₂α, incl23γα, DomainCkHolderSpace.inclusionOrderL_apply]
    rw [hu3γ_eq x hx, hu2γ_cl x hx]
  have hu3γ_nn : ‖u₃γ‖₊ ≤ M_u3γ.toNNReal := by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hu3γ_norm.trans (Real.le_coe_toNNReal _)
  have hu2α_nn : ‖u₂α‖₊ ≤ M_u2α :=
    (incl23γα.le_opNNNorm u₃γ).trans (mul_le_mul_of_nonneg_left hu3γ_nn zero_le)
  -- Stage 3: `C^{2,α} → C^{3,α}`.
  obtain ⟨hu2α_cd3, hu2α_ell, hu2α_det⟩ := hcongr_amb u₂α hu2α_cl
  obtain ⟨u₃α, hu3α_eq, hu3α_norm⟩ := hstep2 hu2α_nn hφ3α_nn hu2α_cd3 hu2α_ell hg1α hgbnd hu2α_det
    fun z hz ↦ by
      rw [hu2α_cl z (frontier_subset_closure hz), hbdry hz]
      simp only [φ₃α, incl34α, DomainCkHolderSpace.inclusionOrderL_apply]
      exact (hφ4α_cl z (frontier_subset_closure hz)).symm
  have hu3α_cl : ∀ x (hx : x ∈ closure Ω), u₃α ⟨x, hx⟩ = u x := fun x hx ↦ by
    rw [hu3α_eq x hx, hu2α_cl x hx]
  have hu3α_nn : ‖u₃α‖₊ ≤ M_u3α.toNNReal := by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hu3α_norm.trans (Real.le_coe_toNNReal _)
  -- Stage 4: `C^{3,α} → C^{4,α}`.
  obtain ⟨_, hu3α_ell, hu3α_det⟩ := hcongr_amb u₃α hu3α_cl
  obtain ⟨u₄α, hu4α_eq, hu4α_norm⟩ := hstep3 hu3α_nn hφ4α_nn hu3α_ell hg hgbnd hu3α_det
    fun z hz ↦ by
      rw [hu3α_cl z (frontier_subset_closure hz), hbdry hz,
        hφ4α_cl z (frontier_subset_closure hz)]
  exact ⟨u₄α, fun x hx ↦ by rw [hu4α_eq x hx, hu3α_cl x hx], hu4α_norm⟩

/-- **Global `C^{4,α}` a priori estimate for Monge–Ampère (general dimension `n ≥ 1`)**:
dimension-general wrapper around `exists_mongeAmpere_c4alpha_bound_succ`. -/
theorem exists_mongeAmpere_c4alpha_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {c_g C_g Mφ : ℝ} {B_g K_g : ℝ≥0}
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hMφ : 0 ≤ Mφ) :
    ∃ M₄ : ℝ, 0 < M₄ ∧
      ∀ {u φ g : EuclideanSpace ℝ (Fin n) → ℝ}
        {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
        {D2u : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
        ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
        ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
        LocalCkHolder 2 α B_g K_g g Ω →
        (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
        (∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        EqOn u φ (frontier Ω) →
        ∃ u₄ : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ,
          (∀ x (hx : x ∈ closure Ω), u₄ ⟨x, hx⟩ = u x) ∧ ‖u₄‖ ≤ M₄ := by
  rcases n with _ | m
  · exact absurd hΩ.dim_pos (Nat.not_lt_zero 0)
  · exact exists_mongeAmpere_c4alpha_bound_succ hΩ hα hα1 hc_g hCg hMφ

/-- Convenience wrapper for upgrading an existing `DomainCkHolderSpace 4 θ` (`0 < θ`) convex
solution of `mongeAmpereDet u = g ∈ LocalCkHolder 2 α` to `DomainCkHolderSpace 4 α` with uniform
norm bound `M₄ > 0`, automatically supplying continuous `D1u, D2u` extensions on `closure Ω`. -/
theorem exists_mongeAmpere_c4alpha_of_domainCkHolder {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {θ α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {c_g C_g Mφ : ℝ} {B_g K_g : ℝ≥0}
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hMφ : 0 ≤ Mφ) :
    ∃ M₄ : ℝ, 0 < M₄ ∧
      ∀ (u : DomainCkHolderSpace 4 θ ⟨Ω, hΩ.isOpen⟩ ℝ) {φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        ConvexOn ℝ Ω u.toAmbientFun →
        LocalCkHolder 2 α B_g K_g g Ω →
        (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u.toAmbientFun x = g x) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
        (∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        EqOn u.toAmbientFun φ (frontier Ω) →
        ∃ u₄ : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ,
          (∀ x (hx : x ∈ closure Ω), u₄ ⟨x, hx⟩ = u ⟨x, hx⟩) ∧ ‖u₄‖ ≤ M₄ := by
  obtain ⟨M₄, hM₄, hboot⟩ :=
    exists_mongeAmpere_c4alpha_bound_succ hΩ hα hα1 (B_g := B_g) (K_g := K_g) hc_g hCg hMφ
  refine ⟨M₄, hM₄, fun u {φ g} hu_conv hg hgbnd hdet hφ_cont hφ_cd hφ_bdd hbdry ↦ ?_⟩
  obtain ⟨D1u, hD1u_c, hD1u_eq⟩ := exists_continuousOn_fderiv_ext (by omega) hΩ.isOpen u
  obtain ⟨D2u, hD2u_c, hD2u_eq⟩ := exists_continuousOn_fderiv2_ext (by omega) hΩ.isOpen u
  obtain ⟨u₄, hu4_eq, hu4_norm⟩ := hboot u.continuousOn_closure u.contDiffOn hu_conv
    hD1u_c hD1u_eq hD2u_c hD2u_eq hg hgbnd hdet hφ_cont hφ_cd hφ_bdd hbdry
  refine ⟨u₄, fun x hx ↦ ?_, hu4_norm⟩
  rw [hu4_eq x hx, u.toAmbientFun_of_mem hx, DomainCkHolderSpace.toFun_eq_coe]

end GlobalBootstrap

end TauCeti.PDE

end
