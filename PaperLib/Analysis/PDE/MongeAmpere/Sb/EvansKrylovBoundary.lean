/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.BoundaryChartHolder
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.MongeAmpereC2

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Global Evans–Krylov `C^{2,γ}` A Priori Estimate up to the Boundary

Combining:
- global `C²` and uniform ellipticity bounds
  (`MongeAmpereC2.exists_mongeAmpere_c2_bound_of_g_bounds`),
- single-chart ambient boundary `C^{0,γ_*}` regularity
  (`BoundaryChartHolder.exists_chart_ambient_boundary_holder`),
- finite compactness covering of `frontier Ω`, and
- interior Evans–Krylov oscillation decay
  (`EvansKrylovInterior.exists_evansKrylov_interior_holder`),

we prove the global up-to-the-boundary Evans–Krylov `C^{2,γ}` a priori estimate
`exists_mongeAmpere_c2gamma_bound` for classical convex `C⁴` solutions of
`mongeAmpereDet u = g` (`0 < c_g ≤ g ≤ C_g`) with `u = φ` on `frontier Ω` on a bounded
uniformly convex `C⁵` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`).
-/

open PaperLib.PDE (IsUniformlyConvexDomainOfClass mongeAmpereCofactor mongeAmpereDet
  mongeAmpereHessian)
open Set Metric Filter Topology Real
open scoped Matrix NNReal

namespace TauCeti.PDE

public section

section GlobalEvansKrylov

private lemma frontier_nonempty_of_bounded_open_nonempty {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    (frontier Ω).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcl : IsClosed Ω := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    by_contra hxΩ
    have hfr : x ∈ frontier Ω := ⟨hx, by rwa [hopen.interior_eq]⟩
    rw [hemp] at hfr
    exact hfr
  have huniv : Ω = Set.univ := IsClopen.eq_univ ⟨hcl, hopen⟩ hne
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
  let v : EuclideanSpace ℝ (Fin (m + 1)) :=
    (max R 0 + 1) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have hv_mem : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R :=
    hR (by rw [huniv]; exact mem_univ v)
  rw [mem_closedBall, dist_zero_right] at hv_mem
  have hv_norm : ‖v‖ = max R 0 + 1 := by
    have hpos : 0 ≤ max R 0 + 1 := by linarith [le_max_right R 0]
    simp [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, PiLp.norm_single]
  linarith [le_max_left R 0, hv_mem, hv_norm]

private lemma closedBall_subset_of_lt_frontier {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hopen : IsOpen Ω)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ Ω) {R : ℝ} (hR : 0 ≤ R)
    (hdist : ∀ z ∈ frontier Ω, R < dist y z) :
    closedBall y R ⊆ Ω := by
  have hdisj : Disjoint (closedBall y R) (frontier Ω) := by
    rw [Set.disjoint_left]
    intro w hw hwf
    have h1 := mem_closedBall'.1 hw
    exact not_lt_of_ge h1 (hdist w hwf)
  have hcov : closedBall y R ⊆ Ω ∪ (closure Ω)ᶜ := by
    intro w hw
    by_cases hwΩ : w ∈ Ω
    · exact Or.inl hwΩ
    · right
      intro hwcl
      have hwfr : w ∈ frontier Ω := ⟨hwcl, by rwa [hopen.interior_eq]⟩
      exact Set.disjoint_left.1 hdisj hw hwfr
  have hpre : IsPreconnected (closedBall y R) := (convex_closedBall y R).isPreconnected
  have hor := hpre.subset_left_of_subset_union hopen isClosed_closure.isOpen_compl
    (by
      rw [Set.disjoint_iff_inter_eq_empty]
      ext w
      simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      intro hwΩ hwnc
      exact hwnc (subset_closure hwΩ))
    hcov
  exact hor ⟨y, mem_closedBall_self hR, hy⟩

private lemma norm_sub_iteratedFDeriv_two_eq {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ =
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ := by
  have hle1 : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
      ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have heq : (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) v w =
        (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y) ![v, w] := by
      simp [iteratedFDeriv_two_apply]
    rw [heq]
    calc ‖(iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y) ![v, w]‖
        ≤ ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ * ∏ i : Fin 2, ‖![v, w] i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ * ‖v‖ * ‖w‖ := by
          simp [Fin.prod_univ_two, mul_assoc]
  have hle2 : ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
    have heq : (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y) m =
        (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) (m 0) (m 1) := by
      simp [iteratedFDeriv_two_apply]
    rw [heq, Fin.prod_univ_two]
    calc ‖(fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) (m 0) (m 1)‖
        ≤ ‖(fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) (m 0)‖ * ‖m 1‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ * ‖m 0‖) * ‖m 1‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ * (‖m 0‖ * ‖m 1‖) := by ring
  exact le_antisymm hle2 hle1

private lemma norm_le_on_closure_of_eq_on_open {E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] {Ω : Set E} {f : E → F} {M : ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hf_bnd : ∀ x ∈ Ω, ‖f x‖ ≤ M) :
    ∀ x ∈ closure Ω, ‖f x‖ ≤ M := by
  have hcl : IsClosed {z : closure Ω | ‖f z.val‖ ≤ M} :=
    isClosed_le (continuous_norm.comp (continuousOn_iff_continuous_domRestrict.1 hf_cont))
      continuous_const
  intro x hx
  have hsub : {z : closure Ω | z.val ∈ Ω} ⊆ {z : closure Ω | ‖f z.val‖ ≤ M} :=
      fun z hz ↦ hf_bnd z.val hz
  have hdense : Dense {z : closure Ω | z.val ∈ Ω} := by
    intro ⟨w, hw⟩
    rw [_root_.mem_closure_iff]
    intro U hU hwU
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV_open, rfl⟩ := hU
    obtain ⟨y, hyV, hyΩ⟩ := _root_.mem_closure_iff.1 hw V hV_open hwU
    exact ⟨⟨y, subset_closure hyΩ⟩, hyV, hyΩ⟩
  exact closure_minimal hsub hcl (by rw [hdense.closure_eq]; exact mem_univ (⟨x, hx⟩ : closure Ω))

private lemma log_g_bounds_global {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ} {c_g K_g : ℝ}
    (hc_g : 0 < c_g) (_hKg : 0 ≤ K_g) (hg_cd : ContDiffOn ℝ 2 g Ω)
    (hg_low : ∀ x ∈ Ω, c_g ≤ g x)
    (hg1 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g)
    (hg2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K_g) :
    (∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ K_g / c_g) ∧
    (∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      -(K_g / c_g + (K_g / c_g) ^ 2) * ‖v‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x v v) := by
  have hlog1 : ∀ x ∈ Ω,
      fderiv ℝ (fun y ↦ Real.log (g y)) x = (g x)⁻¹ • fderiv ℝ g x := fun x hx ↦ by
    have hgd := ((hg_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
    have hgp : g x ≠ 0 := (lt_of_lt_of_le hc_g (hg_low x hx)).ne'
    exact ((Real.hasDerivAt_log hgp).comp_hasFDerivAt x hgd).fderiv
  have hg1_norm : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ K_g := fun x hx ↦ by
    rw [norm_fderiv_eq_iteratedFDeriv_one]; exact hg1 x hx
  refine ⟨fun x hx ↦ ?_, fun x hx v ↦ ?_⟩
  · have hgp : 0 < g x := lt_of_lt_of_le hc_g (hg_low x hx)
    rw [hlog1 x hx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hgp)]
    calc (g x)⁻¹ * ‖fderiv ℝ g x‖ ≤ c_g⁻¹ * K_g :=
          mul_le_mul (inv_anti₀ hc_g (hg_low x hx)) (hg1_norm x hx) (norm_nonneg _)
            (inv_nonneg.2 hc_g.le)
      _ = K_g / c_g := by ring
  · have hgp : 0 < g x := lt_of_lt_of_le hc_g (hg_low x hx)
    have hev : fderiv ℝ (fun y ↦ Real.log (g y)) =ᶠ[𝓝 x] fun y ↦ (g y)⁻¹ • fderiv ℝ g y := by
      filter_upwards [hΩ_open.mem_nhds hx] with y hy; exact hlog1 y hy
    rw [hev.fderiv_eq (𝕜 := ℝ)]
    have hgd := ((hg_cd.contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
    have hinv_d : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) x := by
      have h := (hasDerivAt_inv hgp.ne').comp_hasFDerivAt x hgd
      refine h.congr_fderiv ?_
      ext w; simp [smul_apply, smul_eq_mul]
    have hdg_d := (((hg_cd.fderiv_of_isOpen (m := 1) hΩ_open le_rfl).contDiffAt
      (hΩ_open.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hsmul := hinv_d.smul hdg_d
    have hfun_eq : (fun y ↦ (g y)⁻¹ • fderiv ℝ g y) = (fun y ↦ (g y)⁻¹) • fderiv ℝ g := rfl
    rw [hfun_eq, hsmul.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    have h1 : |fderiv ℝ (fderiv ℝ g) x v v| ≤ K_g * ‖v‖ ^ 2 := by
      have hnorm : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ K_g := by
        rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]; exact hg2 x hx
      calc |fderiv ℝ (fderiv ℝ g) x v v|
          ≤ ‖fderiv ℝ (fderiv ℝ g) x v‖ * ‖v‖ :=
            by simpa only [Real.norm_eq_abs] using (fderiv ℝ (fderiv ℝ g) x v).le_opNorm v
        _ ≤ (‖fderiv ℝ (fderiv ℝ g) x‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ g) x).le_opNorm v) (norm_nonneg _)
        _ ≤ (K_g * ‖v‖) * ‖v‖ := by gcongr
        _ = K_g * ‖v‖ ^ 2 := by ring
    have h2 : |fderiv ℝ g x v| ≤ K_g * ‖v‖ :=
      calc |fderiv ℝ g x v| ≤ ‖fderiv ℝ g x‖ * ‖v‖ :=
            by simpa only [Real.norm_eq_abs] using (fderiv ℝ g x).le_opNorm v
        _ ≤ K_g * ‖v‖ := mul_le_mul_of_nonneg_right (hg1_norm x hx) (norm_nonneg _)
    have ht1 : -(K_g / c_g) * ‖v‖ ^ 2 ≤ (g x)⁻¹ * fderiv ℝ (fderiv ℝ g) x v v := by
      have hab : |(g x)⁻¹ * fderiv ℝ (fderiv ℝ g) x v v| ≤ (K_g / c_g) * ‖v‖ ^ 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hgp)]
        calc (g x)⁻¹ * |fderiv ℝ (fderiv ℝ g) x v v|
            ≤ c_g⁻¹ * (K_g * ‖v‖ ^ 2) :=
                mul_le_mul (inv_anti₀ hc_g (hg_low x hx)) h1 (abs_nonneg _)
                  (inv_nonneg.2 hc_g.le)
          _ = (K_g / c_g) * ‖v‖ ^ 2 := by ring
      linarith only [(abs_le.1 hab).1]
    have ht2 : -((K_g / c_g) ^ 2) * ‖v‖ ^ 2 ≤
        -((g x ^ 2)⁻¹ * (fderiv ℝ g x v) * (fderiv ℝ g x v)) := by
      have hsq : (fderiv ℝ g x v) ^ 2 ≤ (K_g * ‖v‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hgx_sq : c_g ^ 2 ≤ g x ^ 2 := pow_le_pow_left₀ hc_g.le (hg_low x hx) 2
      have hbound : (g x ^ 2)⁻¹ * (fderiv ℝ g x v) ^ 2 ≤ (K_g / c_g) ^ 2 * ‖v‖ ^ 2 :=
        calc (g x ^ 2)⁻¹ * (fderiv ℝ g x v) ^ 2
            ≤ (c_g ^ 2)⁻¹ * (K_g * ‖v‖) ^ 2 :=
                mul_le_mul (inv_anti₀ (pow_pos hc_g 2) hgx_sq) hsq (sq_nonneg _) (by positivity)
          _ = (K_g / c_g) ^ 2 * ‖v‖ ^ 2 := by ring
      have hsqeq : (fderiv ℝ g x v) * (fderiv ℝ g x v) = (fderiv ℝ g x v) ^ 2 := by ring
      linarith only [hbound, hsqeq]
    linarith only [ht1, ht2]

/-- **Global up-to-the-boundary Evans–Krylov `C^{2,γ}` estimate** (succ-dimension form `ℝ^{m+1}`):
on a bounded uniformly convex `C⁵` domain `Ω ⊆ ℝ^{m+1}`, given positive bounds `0 < c_g ≤ C_g`,
`K_g ≥ 0`, and boundary-data bound `Mφ ≥ 0`, there exist universal constants `γ ∈ (0, 1)`,
`C₂ : ℝ≥0`, `M₂, lam_H, Lam_H, lam_U, Lam_U > 0` such that every classical convex `C⁴` solution `u`
of `mongeAmpereDet u = g` (`c_g ≤ g ≤ C_g`, `‖D g‖, ‖D² g‖ ≤ K_g`) with `u = φ` on `frontier Ω`
and continuous gradient/Hessian extensions `D1u, D2u` on `closure Ω` satisfies global `C²` bounds,
uniform ellipticity of both `mongeAmpereHessian u` and `mongeAmpereCofactor u`, AND the global
`C^{2,γ}` Hölder estimate `HolderOnWith C₂ γ (iteratedFDeriv ℝ 2 u) Ω`. -/
theorem exists_mongeAmpere_c2gamma_bound_succ {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {c_g C_g K_g Mφ : ℝ}
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg : 0 ≤ K_g) (hMφ : 0 ≤ Mφ) :
    ∃ (γ C₂ : ℝ≥0) (M₂ lam_H Lam_H lam_U Lam_U : ℝ),
      0 < γ ∧ γ < 1 ∧ 0 < M₂ ∧ 0 < lam_H ∧ lam_H ≤ Lam_H ∧ 0 < lam_U ∧ lam_U ≤ Lam_U ∧
      ∀ {u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {D1u : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
        {D2u : EuclideanSpace ℝ (Fin (m + 1)) →
          (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
        ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
        ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
        ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K_g) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
        (∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        EqOn u φ (frontier Ω) →
        (∀ j ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M₂) ∧
        HolderOnWith C₂ γ (iteratedFDeriv ℝ 2 u) Ω ∧
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H ∧
        UniformlyEllipticOn Ω (mongeAmpereCofactor u) lam_U Lam_U := by
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  have hΩ_conv : Convex ℝ Ω := hΩ.convex
  have hΩ_bdd : Bornology.IsBounded Ω := hΩ.isBounded
  have hΩ_ne : Ω.Nonempty := hΩ.nonempty
  -- Step 1: Global C² and uniform ellipticity constants from `MongeAmpereC2`.
  obtain ⟨M₂, lam_H, Lam_H, lam_U, Lam_U, hM₂_pos, hlamH, hLamH, hlamU, hLamU, hC2⟩ :=
    exists_mongeAmpere_c2_bound_of_g_bounds (hΩ.of_le (by norm_num)) hc_g hCg hKg hMφ
  -- Step 2: Finite compactness cover of `frontier Ω` by single-chart boundary Hölder estimates.
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_bounded_open_nonempty hΩ_open hΩ_bdd hΩ_ne
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let chart : (p : frontier Ω) → GraphBoundaryChart m 5 Ω p.val := fun p ↦
    Classical.choice (exists_graphBoundaryChart hΩ (by norm_num) (by decide) p.property)
  have hex_chart : ∀ p : frontier Ω,
      ∃ ρ γp Cp : ℝ, 0 < ρ ∧ 0 < γp ∧ γp < 1 ∧ 0 < Cp ∧
        ∀ {u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
          {D1u D1φ : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
          {D2u D2φ : EuclideanSpace ℝ (Fin (m + 1)) →
            EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
          ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
          ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
          ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
          (∀ x ∈ closure Ω, ‖D1u x‖ ≤ M₂) → (∀ x ∈ closure Ω, ‖D2u x‖ ≤ M₂) →
          ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
          (∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
          ContinuousOn D1φ (closure Ω) → (∀ x ∈ Ω, D1φ x = fderiv ℝ φ x) →
          ContinuousOn D2φ (closure Ω) → (∀ x ∈ Ω, D2φ x = fderiv ℝ (fderiv ℝ φ) x) →
          (∀ x ∈ closure Ω, ‖D1φ x‖ ≤ Mφ) → (∀ x ∈ closure Ω, ‖D2φ x‖ ≤ Mφ) →
          ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
          (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g) →
          (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K_g) →
          (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
          UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
          EqOn u φ (frontier Ω) →
          ∀ x ∈ ball p.val (2 * ρ), x ∈ closure Ω →
            ∀ x_b ∈ ball p.val (2 * ρ), x_b ∈ frontier Ω →
              ‖D2u x - D2u x_b‖ ≤ Cp * (dist x x_b) ^ γp := fun p ↦
    exists_chart_ambient_boundary_holder hΩ_open hΩ_conv (chart p) hc_g hCg hKg hM₂_pos.le hMφ
      hlamH hLamH
  choose ρ γp Cp hρ_pos hγp_pos hγp_lt1 hCp_pos hChart using hex_chart
  have hcov : frontier Ω ⊆ ⋃ p : frontier Ω, ball p.val (ρ p) := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hρ_pos ⟨x, hx⟩)⟩
  obtain ⟨s, hs_cov⟩ := hfr_cpt.elim_finite_subcover (fun p : frontier Ω ↦ ball p.val (ρ p))
    (fun _ ↦ isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hfr_ne
    obtain ⟨p, hps, _⟩ := mem_iUnion₂.1 (hs_cov hz₀)
    exact ⟨p, hps⟩
  let ρ_min : ℝ := s.inf' hs_ne ρ
  let γ_bd : ℝ := s.inf' hs_ne γp
  let C_bd : ℝ := s.sup' hs_ne Cp
  have hρ_min_pos : 0 < ρ_min := (Finset.lt_inf'_iff hs_ne).2 fun p _ ↦ hρ_pos p
  have hγ_bd_pos : 0 < γ_bd := (Finset.lt_inf'_iff hs_ne).2 fun p _ ↦ hγp_pos p
  have hγ_bd_lt1 : γ_bd < 1 := by
    obtain ⟨p₀, hp₀⟩ := hs_ne
    exact (Finset.inf'_le γp hp₀).trans_lt (hγp_lt1 p₀)
  have hC_bd_pos : 0 < C_bd := by
    obtain ⟨p₀, hp₀⟩ := hs_ne
    exact (hCp_pos p₀).trans_le (Finset.le_sup' Cp hp₀)
  let r_cap : ℝ := min 1 ρ_min
  have hr_cap_pos : 0 < r_cap := lt_min zero_lt_one hρ_min_pos
  have hr_cap_le1 : r_cap ≤ 1 := min_le_left _ _
  have hr_cap_le_ρ : ∀ p ∈ s, r_cap ≤ ρ p := fun p hp ↦
    (min_le_right 1 ρ_min).trans (Finset.inf'_le ρ hp)
  -- Step 3: Interior Evans–Krylov constants and patching exponent.
  obtain ⟨γ₀, C_ek, hγ₀_pos, hγ₀_lt1, hCek_pos, hek⟩ :=
    exists_evansKrylov_interior_holder (Nat.succ_pos m) hlamH hLamH
  let q : ℝ := γ₀ / (γ₀ + γ_bd)
  have hsum_pos : 0 < γ₀ + γ_bd := add_pos hγ₀_pos hγ_bd_pos
  have hq_pos : 0 < q := div_pos hγ₀_pos hsum_pos
  have hq_lt1 : q < 1 := by
    dsimp [q]; rw [div_lt_one hsum_pos]; linarith only [hγ_bd_pos]
  let γ_final : ℝ := γ₀ * γ_bd / (γ₀ + γ_bd)
  have hγf_pos : 0 < γ_final := by dsimp [γ_final]; positivity
  have hγf_lt1 : γ_final < 1 := by
    have hlt : γ_final < γ₀ := by
      dsimp [γ_final]
      rw [div_lt_iff₀ hsum_pos]
      nlinarith only [hγ₀_pos, hγ_bd_pos]
    exact hlt.trans hγ₀_lt1
  have hq_mul : q * γ_bd = γ_final := by dsimp [q, γ_final]; field_simp [hsum_pos.ne']
  have h1q_mul : (1 - q) * γ₀ = γ_final := by
    dsimp [q, γ_final]; field_simp [hsum_pos.ne']; ring
  let δ₀ : ℝ := (1 / 2) * min 1 ((r_cap / 3) ^ (1 / q))
  have hδ₀_pos : 0 < δ₀ := by
    have h1 : 0 < (r_cap / 3) ^ (1 / q) := Real.rpow_pos_of_pos (by positivity) _
    dsimp [δ₀]; positivity
  let K_g1 : ℝ := K_g / c_g
  let K_g2 : ℝ := K_g / c_g + (K_g / c_g) ^ 2
  have hKg1_nn : 0 ≤ K_g1 := div_nonneg hKg hc_g.le
  have hKg2_nn : 0 ≤ K_g2 := by dsimp [K_g2]; positivity
  let D_Ω : ℝ := Metric.diam (closure Ω) + 1
  have hD_Ω_pos : 0 < D_Ω := by
    have : 0 ≤ Metric.diam (closure Ω) := Metric.diam_nonneg
    dsimp [D_Ω]; linarith
  let C_case0 : ℝ := 2 * M₂ / δ₀ ^ γ_final
  let C_case1 : ℝ := C_bd * (2 + (3 : ℝ) ^ γ_bd) * (2 : ℝ) ^ γ_final
  let C_case2 : ℝ := C_ek * (M₂ + K_g1 * D_Ω + K_g2 * D_Ω ^ 2) * (2 : ℝ) ^ γ_final
  let C_tot : ℝ := max (max C_case0 C_case1) C_case2
  have hCtot_nn : 0 ≤ C_tot := le_trans (by dsimp [C_case0]; positivity)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  let γ_nn : ℝ≥0 := ⟨γ_final, hγf_pos.le⟩
  let C₂_nn : ℝ≥0 := ⟨C_tot, hCtot_nn⟩
  refine ⟨γ_nn, C₂_nn, M₂, lam_H, Lam_H, lam_U, Lam_U,
    NNReal.coe_pos.1 hγf_pos, by exact_mod_cast hγf_lt1,
    hM₂_pos, hlamH, hLamH, hlamU, hLamU, ?_⟩
  intro u φ g D1u D2u hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq
    hg_cd hg_bnd hdet hg1 hg2 hφ_cont hφ_cd hφ_bdd hbdry
  obtain ⟨hu_c2, hH_ell, hU_ell⟩ :=
    hC2 hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hg_cd hg_bnd hdet hg1 hg2
      hφ_cont hφ_cd hφ_bdd hbdry
  -- Extend `D1φ, D2φ` to `closure Ω` via `ClosureTaylor`.
  obtain ⟨D1φ, D2φ, _, hD1φ_c, hD1φ_eq, hD1φ_b, hD2φ_c, hD2φ_eq, hD2φ_b, _⟩ :=
    exists_closure_taylor_four_of_contDiffOn hΩ_open hΩ_conv hφ_cont hφ_cd hφ_bdd
  have hD1u_b : ∀ x ∈ closure Ω, ‖D1u x‖ ≤ M₂ :=
    norm_le_on_closure_of_eq_on_open hD1u_c fun x hx ↦ by
      rw [hD1u_eq x hx, norm_fderiv_eq_iteratedFDeriv_one]
      exact hu_c2 1 (by norm_num) x hx
  have hD2u_b : ∀ x ∈ closure Ω, ‖D2u x‖ ≤ M₂ :=
    norm_le_on_closure_of_eq_on_open hD2u_c fun x hx ↦ by
      rw [hD2u_eq x hx, norm_fderiv_fderiv_eq_iteratedFDeriv_two]
      exact hu_c2 2 (by norm_num) x hx
  -- Uniform global boundary Hölder bound within distance `< r_cap`.
  have hbd_unif : ∀ x ∈ closure Ω, ∀ x_b ∈ frontier Ω, dist x x_b < r_cap →
      ‖D2u x - D2u x_b‖ ≤ C_bd * (dist x x_b) ^ γ_bd := by
    intro x hx x_b hxb hdist
    obtain ⟨p, hps, hxb_p⟩ := mem_iUnion₂.1 (hs_cov hxb)
    have hxb_2p : x_b ∈ ball p.val (2 * ρ p) :=
      ball_subset_ball (by linarith only [hρ_pos p]) hxb_p
    have hx_2p : x ∈ ball p.val (2 * ρ p) := by
      rw [mem_ball] at hxb_p ⊢
      calc dist x p.val ≤ dist x x_b + dist x_b p.val := dist_triangle x x_b p.val
        _ < r_cap + ρ p := add_lt_add hdist hxb_p
        _ ≤ ρ p + ρ p := add_le_add (hr_cap_le_ρ p hps) le_rfl
        _ = 2 * ρ p := by ring
    have hchart_p := hChart p hu_cont hu_cd hu_conv hD1u_c hD1u_eq hD2u_c hD2u_eq hD1u_b hD2u_b
      hφ_cont hφ_cd hφ_bdd hD1φ_c hD1φ_eq hD2φ_c hD2φ_eq hD1φ_b hD2φ_b
      hg_cd hg_bnd hg1 hg2 hdet hH_ell hbdry x hx_2p hx x_b hxb_2p hxb
    have hCp_le : Cp p ≤ C_bd := Finset.le_sup' Cp hps
    have hγ_le : γ_bd ≤ γp p := Finset.inf'_le γp hps
    have hd_le1 : dist x x_b ≤ 1 := hdist.le.trans hr_cap_le1
    have hrpow : (dist x x_b) ^ (γp p) ≤ (dist x x_b) ^ γ_bd := by
      by_cases hd0 : dist x x_b = 0
      · rw [hd0, Real.zero_rpow (hγp_pos p).ne', Real.zero_rpow hγ_bd_pos.ne']
      · have hd_pos : 0 < dist x x_b := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
        exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 hγ_le
    calc ‖D2u x - D2u x_b‖ ≤ Cp p * (dist x x_b) ^ (γp p) := hchart_p
      _ ≤ C_bd * (dist x x_b) ^ γ_bd :=
          mul_le_mul hCp_le hrpow (Real.rpow_nonneg dist_nonneg _) hC_bd_pos.le
  -- Nearest boundary point selector on compact nonempty `frontier Ω`.
  have hlog := log_g_bounds_global hΩ_open hc_g hKg hg_cd (fun x hx ↦ (hg_bnd x hx).1) hg1 hg2
  have hu_quad : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin (m + 1)),
      |fderiv ℝ (fderiv ℝ u) x v v| ≤ M₂ * ‖v‖ ^ 2 := fun x hx v ↦ by
    have hnorm : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M₂ := by
      rw [← hD2u_eq x hx]; exact hD2u_b x (subset_closure hx)
    calc |fderiv ℝ (fderiv ℝ u) x v v|
        ≤ ‖fderiv ℝ (fderiv ℝ u) x v‖ * ‖v‖ :=
          by simpa only [Real.norm_eq_abs] using (fderiv ℝ (fderiv ℝ u) x v).le_opNorm v
      _ ≤ (‖fderiv ℝ (fderiv ℝ u) x‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ u) x).le_opNorm v) (norm_nonneg _)
      _ ≤ (M₂ * ‖v‖) * ‖v‖ := by gcongr
      _ = M₂ * ‖v‖ ^ 2 := by ring
  have hnearest : ∀ x ∈ Ω, ∃ x_b ∈ frontier Ω, ∀ z ∈ frontier Ω, dist x x_b ≤ dist x z := by
    intro x _
    have hcont : ContinuousOn (fun z ↦ dist x z) (frontier Ω) :=
      (continuous_const.dist continuous_id).continuousOn
    obtain ⟨x_b, hxb_fr, hxb_min⟩ := hfr_cpt.exists_isMinOn hfr_ne hcont
    exact ⟨x_b, hxb_fr, fun z hz ↦ hxb_min hz⟩
  -- Core asymmetric bound assuming `dist x x_b ≤ dist y y_b`.
  have hcore : ∀ {x y x_b y_b : EuclideanSpace ℝ (Fin (m + 1))},
      x ∈ Ω → y ∈ Ω → x_b ∈ frontier Ω → y_b ∈ frontier Ω →
      (∀ z ∈ frontier Ω, dist y y_b ≤ dist y z) →
      dist x x_b ≤ dist y y_b →
      ‖D2u x - D2u y‖ ≤ C_tot * (dist x y) ^ γ_final := by
    intro x y x_b y_b hx hy hxb_fr hyb_fr hy_min hdx_le_dy
    by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, norm_zero, dist_self, Real.zero_rpow hγf_pos.ne', mul_zero, le_refl]
    set δ : ℝ := dist x y
    have hδ_pos : 0 < δ := dist_pos.2 hxy
    have h2δ_pos : 0 < 2 * δ := by positivity
    by_cases hδ_big : δ₀ ≤ δ
    · have hpow : δ₀ ^ γ_final ≤ δ ^ γ_final :=
        Real.rpow_le_rpow hδ₀_pos.le hδ_big hγf_pos.le
      have h1 : ‖D2u x - D2u y‖ ≤ 2 * M₂ :=
        (norm_sub_le _ _).trans
          (by linarith only [hD2u_b x (subset_closure hx), hD2u_b y (subset_closure hy)])
      have hC0_le : C_case0 ≤ C_tot := (le_max_left _ _).trans (le_max_left _ _)
      calc ‖D2u x - D2u y‖ ≤ 2 * M₂ := h1
        _ = C_case0 * δ₀ ^ γ_final := by
            dsimp [C_case0]; field_simp [(Real.rpow_pos_of_pos hδ₀_pos γ_final).ne']
        _ ≤ C_case0 * δ ^ γ_final :=
            mul_le_mul_of_nonneg_left hpow (by dsimp [C_case0]; positivity)
        _ ≤ C_tot * δ ^ γ_final :=
            mul_le_mul_of_nonneg_right hC0_le (Real.rpow_nonneg hδ_pos.le _)
    · push Not at hδ_big
      have h2δ_lt_min : 2 * δ < min 1 ((r_cap / 3) ^ (1 / q)) := by
        dsimp [δ₀] at hδ_big; linarith
      have h2δ_lt1 : 2 * δ < 1 := lt_of_lt_of_le h2δ_lt_min (min_le_left _ _)
      have h2δ_lt_r : 2 * δ < (r_cap / 3) ^ (1 / q) :=
        lt_of_lt_of_le h2δ_lt_min (min_le_right _ _)
      have h2δ_q_lt : (2 * δ) ^ q < r_cap / 3 := by
        calc (2 * δ) ^ q < ((r_cap / 3) ^ (1 / q)) ^ q :=
              Real.rpow_lt_rpow h2δ_pos.le h2δ_lt_r hq_pos
          _ = (r_cap / 3) ^ ((1 / q) * q) := (Real.rpow_mul (by positivity) _ _).symm
          _ = r_cap / 3 := by rw [one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have h2δ_le_q : 2 * δ ≤ (2 * δ) ^ q := by
        calc 2 * δ = (2 * δ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (2 * δ) ^ q := Real.rpow_le_rpow_of_exponent_ge h2δ_pos h2δ_lt1.le hq_lt1.le
      set d_x : ℝ := dist x x_b
      set d_y : ℝ := dist y y_b
      by_cases hcase : d_y ≤ (2 * δ) ^ q
      · -- Case 1: both points are close to `frontier Ω` (boundary triangle estimate).
        have hdy_lt : d_y < r_cap := by linarith only [hcase, h2δ_q_lt, hr_cap_pos]
        have hdx_lt : d_x < r_cap := lt_of_le_of_lt hdx_le_dy hdy_lt
        have hxb_yb_le : dist x_b y_b ≤ 3 * (2 * δ) ^ q := by
          have htri : dist x_b y_b ≤ dist x_b x + dist x y + dist y y_b :=
            (dist_triangle x_b y y_b).trans (add_le_add (dist_triangle x_b x y) le_rfl)
          rw [dist_comm x_b x] at htri
          linarith only [htri, hdx_le_dy, hcase, h2δ_le_q, hδ_pos]
        have hxb_yb_lt : dist x_b y_b < r_cap := by
          linarith only [hxb_yb_le, h2δ_q_lt]
        have hpow_q : ((2 * δ) ^ q) ^ γ_bd = (2 * δ) ^ γ_final := by
          rw [← Real.rpow_mul h2δ_pos.le, hq_mul]
        have hpow_2δ : (2 * δ) ^ γ_final = (2 : ℝ) ^ γ_final * δ ^ γ_final :=
          Real.mul_rpow zero_le_two hδ_pos.le
        have ht1 : ‖D2u x - D2u x_b‖ ≤ C_bd * (2 * δ) ^ γ_final := by
          have h := hbd_unif x (subset_closure hx) x_b hxb_fr hdx_lt
          have hp : d_x ^ γ_bd ≤ ((2 * δ) ^ q) ^ γ_bd :=
            Real.rpow_le_rpow dist_nonneg (hdx_le_dy.trans hcase) hγ_bd_pos.le
          exact h.trans (by rw [← hpow_q]; exact mul_le_mul_of_nonneg_left hp hC_bd_pos.le)
        have ht2 : ‖D2u x_b - D2u y_b‖ ≤ C_bd * (3 : ℝ) ^ γ_bd * (2 * δ) ^ γ_final := by
          have h := hbd_unif x_b (frontier_subset_closure hxb_fr) y_b hyb_fr hxb_yb_lt
          have hp : (dist x_b y_b) ^ γ_bd ≤ (3 * (2 * δ) ^ q) ^ γ_bd :=
            Real.rpow_le_rpow dist_nonneg hxb_yb_le hγ_bd_pos.le
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg h2δ_pos.le q), hpow_q] at hp
          calc ‖D2u x_b - D2u y_b‖ ≤ C_bd * (dist x_b y_b) ^ γ_bd := h
            _ ≤ C_bd * ((3 : ℝ) ^ γ_bd * (2 * δ) ^ γ_final) :=
                mul_le_mul_of_nonneg_left hp hC_bd_pos.le
            _ = C_bd * (3 : ℝ) ^ γ_bd * (2 * δ) ^ γ_final := by ring
        have ht3 : ‖D2u y_b - D2u y‖ ≤ C_bd * (2 * δ) ^ γ_final := by
          rw [norm_sub_rev]
          have h := hbd_unif y (subset_closure hy) y_b hyb_fr hdy_lt
          have hp : d_y ^ γ_bd ≤ ((2 * δ) ^ q) ^ γ_bd :=
            Real.rpow_le_rpow dist_nonneg hcase hγ_bd_pos.le
          exact h.trans (by rw [← hpow_q]; exact mul_le_mul_of_nonneg_left hp hC_bd_pos.le)
        have htri_norm : ‖D2u x - D2u y‖ ≤
            ‖D2u x - D2u x_b‖ + ‖D2u x_b - D2u y_b‖ + ‖D2u y_b - D2u y‖ := by
          have hsplit : D2u x - D2u y =
              (D2u x - D2u x_b) + (D2u x_b - D2u y_b) + (D2u y_b - D2u y) := by abel
          rw [hsplit]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        have hC1_le : C_case1 ≤ C_tot := (le_max_right _ _).trans (le_max_left _ _)
        calc ‖D2u x - D2u y‖
            ≤ C_bd * (2 * δ) ^ γ_final + C_bd * (3 : ℝ) ^ γ_bd * (2 * δ) ^ γ_final +
                C_bd * (2 * δ) ^ γ_final := by linarith only [htri_norm, ht1, ht2, ht3]
          _ = C_bd * (2 + (3 : ℝ) ^ γ_bd) * ((2 * δ) ^ γ_final) := by ring
          _ = C_case1 * δ ^ γ_final := by rw [hpow_2δ]; dsimp [C_case1]; ring
          _ ≤ C_tot * δ ^ γ_final :=
              mul_le_mul_of_nonneg_right hC1_le (Real.rpow_nonneg hδ_pos.le _)
      · -- Case 2: `y` is well inside `Ω` (`(2 * δ) ^ q < d_y`), apply interior Evans–Krylov.
        push Not at hcase
        have hdy_pos : 0 < d_y := (Real.rpow_pos_of_pos h2δ_pos q).trans hcase
        let R : ℝ := d_y / 2
        have hR_pos : 0 < R := half_pos hdy_pos
        have hδ_lt_R : δ < R := by
          have : 2 * δ < d_y := lt_of_le_of_lt h2δ_le_q hcase
          dsimp [R]; linarith
        have hball_sub : closedBall y R ⊆ Ω :=
          closedBall_subset_of_lt_frontier hΩ_open hy hR_pos.le fun z hz ↦ by
            have hmin := hy_min z hz
            dsimp [R]; linarith only [hmin, hdy_pos]
        have hx_ball : x ∈ ball y R := by rw [mem_ball]; exact hδ_lt_R
        have hEK := hek hΩ_open hKg1_nn hKg2_nn hM₂_pos.le hu_conv hu_cd hg_cd
          (fun w hw ↦ lt_of_lt_of_le hc_g (hg_bnd w hw).1) hdet hH_ell hlog.1 hlog.2 hu_quad
          hR_pos hball_sub hx_ball
        have hR_le_D : R ≤ D_Ω := by
          have hd_diam : d_y ≤ Metric.diam (closure Ω) :=
            Metric.dist_le_diam_of_mem hΩ_bdd.closure (subset_closure hy)
              (frontier_subset_closure hyb_fr)
          dsimp [R, D_Ω]
          linarith only [hd_diam, hdy_pos]
        have hcoef_le : M₂ + K_g1 * R + K_g2 * R ^ 2 ≤ M₂ + K_g1 * D_Ω + K_g2 * D_Ω ^ 2 := by
          have hsq : R ^ 2 ≤ D_Ω ^ 2 := pow_le_pow_left₀ hR_pos.le hR_le_D 2
          nlinarith only [hKg1_nn, hKg2_nn, hR_le_D, hsq]
        have hratio_le : δ / R ≤ (2 * δ) ^ (1 - q) := by
          have heq1 : δ / R = (2 * δ) / d_y := by dsimp [R]; field_simp [hdy_pos.ne']
          rw [heq1]
          calc (2 * δ) / d_y ≤ (2 * δ) / (2 * δ) ^ q :=
                div_le_div_of_nonneg_left h2δ_pos.le (Real.rpow_pos_of_pos h2δ_pos q) hcase.le
            _ = (2 * δ) ^ (1 : ℝ) / (2 * δ) ^ q := by rw [Real.rpow_one]
            _ = (2 * δ) ^ (1 - q) := (Real.rpow_sub h2δ_pos 1 q).symm
        have hpow_ek : (δ / R) ^ γ₀ ≤ (2 : ℝ) ^ γ_final * δ ^ γ_final := by
          calc (δ / R) ^ γ₀ ≤ ((2 * δ) ^ (1 - q)) ^ γ₀ :=
                Real.rpow_le_rpow (by positivity) hratio_le hγ₀_pos.le
            _ = (2 * δ) ^ ((1 - q) * γ₀) := (Real.rpow_mul h2δ_pos.le _ _).symm
            _ = (2 * δ) ^ γ_final := by rw [h1q_mul]
            _ = (2 : ℝ) ^ γ_final * δ ^ γ_final := Real.mul_rpow zero_le_two hδ_pos.le
        have hC2_le : C_case2 ≤ C_tot := le_max_right _ _
        rw [hD2u_eq x hx, hD2u_eq y hy]
        calc ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖
            ≤ C_ek * (δ / R) ^ γ₀ * (M₂ + K_g1 * R + K_g2 * R ^ 2) := hEK
          _ ≤ C_ek * ((2 : ℝ) ^ γ_final * δ ^ γ_final) *
                (M₂ + K_g1 * D_Ω + K_g2 * D_Ω ^ 2) := by
                have h1 : 0 ≤ M₂ + K_g1 * R + K_g2 * R ^ 2 := by positivity
                have h2 : 0 ≤ C_ek * ((2 : ℝ) ^ γ_final * δ ^ γ_final) := by positivity
                gcongr
          _ = C_case2 * δ ^ γ_final := by dsimp [C_case2]; ring
          _ ≤ C_tot * δ ^ γ_final :=
              mul_le_mul_of_nonneg_right hC2_le (Real.rpow_nonneg hδ_pos.le _)
  -- Assemble the symmetric `HolderOnWith` bound on `iteratedFDeriv ℝ 2 u`.
  refine ⟨hu_c2, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_, hH_ell, hU_ell⟩
  rw [dist_eq_norm, norm_sub_iteratedFDeriv_two_eq, ← hD2u_eq x hx, ← hD2u_eq y hy]
  obtain ⟨x_b, hxb_fr, hx_min⟩ := hnearest x hx
  obtain ⟨y_b, hyb_fr, hy_min⟩ := hnearest y hy
  rcases le_total (dist x x_b) (dist y y_b) with hle | hle
  · exact hcore hx hy hxb_fr hyb_fr hy_min hle
  · rw [norm_sub_rev, dist_comm]
    exact hcore hy hx hyb_fr hxb_fr hx_min hle

/-- **Global up-to-the-boundary Evans–Krylov `C^{2,γ}` estimate** (general dimension `n ≥ 1`):
wrapper around `exists_mongeAmpere_c2gamma_bound_succ` using `hΩ.dim_pos`. -/
theorem exists_mongeAmpere_c2gamma_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {c_g C_g K_g Mφ : ℝ}
    (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg : 0 ≤ K_g) (hMφ : 0 ≤ Mφ) :
    ∃ (γ C₂ : ℝ≥0) (M₂ lam_H Lam_H lam_U Lam_U : ℝ),
      0 < γ ∧ γ < 1 ∧ 0 < M₂ ∧ 0 < lam_H ∧ lam_H ≤ Lam_H ∧ 0 < lam_U ∧ lam_U ≤ Lam_U ∧
      ∀ {u φ g : EuclideanSpace ℝ (Fin n) → ℝ}
        {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
        {D2u : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
        ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
        ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
        ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K_g) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
        (∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        EqOn u φ (frontier Ω) →
        (∀ j ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ M₂) ∧
        HolderOnWith C₂ γ (iteratedFDeriv ℝ 2 u) Ω ∧
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H ∧
        UniformlyEllipticOn Ω (mongeAmpereCofactor u) lam_U Lam_U := by
  rcases n with _ | m
  · exact absurd hΩ.dim_pos (Nat.not_lt_zero 0)
  · exact exists_mongeAmpere_c2gamma_bound_succ hΩ hc_g hCg hKg hMφ

end GlobalEvansKrylov

end

end TauCeti.PDE
