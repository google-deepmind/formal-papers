/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BrouwerDegree.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Product Formula, Smooth Approximation, and Leray--Schauder Continuation for Brouwer Degree

This module establishes uniform smooth approximation on compact sets, regular-value perturbation via
Sard's lemma, the Cartesian product stabilization identity for `TauCeti.brouwerDegree`, and
Leray--Schauder compact-homotopy continuation on products `U₁ × U₂` with finite-dimensional `E₁`
and arbitrary real normed `E₂`.

## Main declarations

* `BrouwerDegree.exists_contDiff_norm_sub_lt_of_continuousOn`: uniform $C^\infty$ approximation of a
  continuous map on a compact subset of a finite-dimensional real normed space.
* `BrouwerDegree.brouwerDegree_prod_id`: product stabilization
  `deg((f, id), U₁ × U₂, 0) = deg(f, U₁, 0)` whenever `0 ∈ U₂`.
* `BrouwerDegree.brouwerDegree_id_prod`: symmetric product stabilization
  `deg((id, g), U₁ × U₂, 0) = deg(g, U₂, 0)` whenever `0 ∈ U₁`.
* `BrouwerDegree.brouwerDegree_prod_id_eq_zero_of_notMem_closure`: vanishing when `0 ∉ closure U₂`.
* `BrouwerDegree.leraySchauder_compact_homotopy_prod`: Leray--Schauder compact-homotopy
  continuation on bounded open product domains `U₁ × U₂ ⊆ E₁ × E₂`.

## References

* ALzaki Fadlallah, *Linear elliptic system with nonlinear boundary conditions without
  Landesman-Lazer conditions*, arXiv:1411.3184 (2014) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal NNReal

namespace BrouwerDegree

section SmoothApprox

/-- Uniform $C^\infty$ approximation of a continuous map `f : E → F` on a compact set `K ⊆ E`
between finite-dimensional real normed spaces. -/
theorem exists_contDiff_norm_sub_lt_of_continuousOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ‖g x - f x‖ < ε := by
  by_cases hKne : K.Nonempty
  · have hcov : ∀ x ∈ K, ∃ r > 0, ∀ y ∈ K, dist y x < r → ‖f y - f x‖ < ε := fun x hx ↦ by
      simpa only [dist_eq_norm] using Metric.continuousOn_iff.mp hf x hx ε hε
    choose r hrpos hrbound using fun x : K ↦ hcov x.val x.property
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover
      (fun x : K ↦ ball x.val (r x)) (fun _ ↦ isOpen_ball) fun x hx ↦
        mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrpos ⟨x, hx⟩)⟩
    have hpsi (i : K) : ∃ ψ : E → ℝ, ψ.support = ball i.val (r i) ∧
        ContDiff ℝ ∞ ψ ∧ Set.range ψ ⊆ Set.Icc 0 1 :=
      isOpen_ball.exists_contDiff_support_eq
    choose ψ hψsupp hψdiff hψrng using hpsi
    obtain ⟨ψ₀, hψ₀supp, hψ₀diff, hψ₀rng⟩ := hK.isClosed.isOpen_compl.exists_contDiff_support_eq
    have hψ_nn (i : K) (x : E) : 0 ≤ ψ i x := (hψrng i (mem_range_self x)).1
    have hψ₀_nn (x : E) : 0 ≤ ψ₀ x := (hψ₀rng (mem_range_self x)).1
    let D : E → ℝ := fun x ↦ ψ₀ x + ∑ i ∈ s, ψ i x
    have hD_pos (x : E) : 0 < D x := by
      by_cases hxK : x ∈ K
      · obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp (hs hxK)
        have hi_pos : 0 < ψ i x := by
          have hmem : x ∈ (ψ i).support := hψsupp i ▸ hxi
          exact lt_of_le_of_ne (hψ_nn i x) (Ne.symm (Function.mem_support.mp hmem))
        have hsum_pos : 0 < ∑ j ∈ s, ψ j x :=
          Finset.sum_pos' (fun j _ ↦ hψ_nn j x) ⟨i, his, hi_pos⟩
        exact add_pos_of_nonneg_of_pos (hψ₀_nn x) hsum_pos
      · have hmem : x ∈ ψ₀.support := hψ₀supp ▸ hxK
        have h0_pos : 0 < ψ₀ x :=
          lt_of_le_of_ne (hψ₀_nn x) (Ne.symm (Function.mem_support.mp hmem))
        exact add_pos_of_pos_of_nonneg h0_pos (Finset.sum_nonneg fun j _ ↦ hψ_nn j x)
    have hD_diff : ContDiff ℝ ∞ D :=
      hψ₀diff.add (ContDiff.sum fun i _ ↦ hψdiff i)
    let g : E → F := fun x ↦ (D x)⁻¹ • ∑ i ∈ s, ψ i x • f i.val
    refine ⟨g, (hD_diff.inv fun x ↦ (hD_pos x).ne').smul
      (ContDiff.sum fun i _ ↦ (hψdiff i).smul contDiff_const), fun x hxK ↦ ?_⟩
    have hψ₀_zero : ψ₀ x = 0 := by
      rw [← Function.notMem_support, hψ₀supp, mem_compl_iff, not_not]
      exact hxK
    have hD_eq : D x = ∑ i ∈ s, ψ i x := by simp only [D, hψ₀_zero, zero_add]
    have hD_pos_x : 0 < D x := hD_pos x
    have hsum_weights : (∑ i ∈ s, (D x)⁻¹ * ψ i x) = 1 := by
      rw [← Finset.mul_sum, ← hD_eq, inv_mul_cancel₀ hD_pos_x.ne']
    have hdiff_eq : g x - f x = ∑ i ∈ s, ((D x)⁻¹ * ψ i x) • (f i.val - f x) := by
      simp only [g, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_weights, one_smul,
        Finset.smul_sum, smul_smul]
    have hterm_le (i : K) :
        ‖((D x)⁻¹ * ψ i x) • (f i.val - f x)‖ ≤ ((D x)⁻¹ * ψ i x) * ε := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hD_pos_x.le) (hψ_nn i x))]
      by_cases hzi : ψ i x = 0
      · simp [hzi]
      · have hxball : x ∈ ball i.val (r i) := hψsupp i ▸ Function.mem_support.mpr hzi
        have hfx : ‖f x - f i.val‖ < ε := hrbound i x hxK (mem_ball.mp hxball)
        rw [norm_sub_rev] at hfx
        exact mul_le_mul_of_nonneg_left hfx.le
          (mul_nonneg (inv_nonneg.mpr hD_pos_x.le) (hψ_nn i x))
    obtain ⟨i₀, hi₀s, hxi₀⟩ := mem_iUnion₂.mp (hs hxK)
    have hi₀_pos : 0 < ψ i₀ x :=
      lt_of_le_of_ne (hψ_nn i₀ x)
        (Ne.symm (Function.mem_support.mp (hψsupp i₀ ▸ hxi₀)))
    have hterm_lt :
        ‖((D x)⁻¹ * ψ i₀ x) • (f i₀.val - f x)‖ < ((D x)⁻¹ * ψ i₀ x) * ε := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hD_pos_x.le) (hψ_nn i₀ x))]
      have hfx : ‖f x - f i₀.val‖ < ε := hrbound i₀ x hxK (mem_ball.mp hxi₀)
      rw [norm_sub_rev] at hfx
      exact mul_lt_mul_of_pos_left hfx (mul_pos (inv_pos.mpr hD_pos_x) hi₀_pos)
    calc ‖g x - f x‖
        = ‖∑ i ∈ s, ((D x)⁻¹ * ψ i x) • (f i.val - f x)‖ := by rw [hdiff_eq]
      _ ≤ ∑ i ∈ s, ‖((D x)⁻¹ * ψ i x) • (f i.val - f x)‖ := norm_sum_le _ _
      _ < ∑ i ∈ s, ((D x)⁻¹ * ψ i x) * ε :=
          Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨i₀, hi₀s, hterm_lt⟩
      _ = ε := by rw [← Finset.sum_mul, hsum_weights, one_mul]
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨fun _ ↦ 0, contDiff_const, fun _ hx ↦ by simp [hKne] at hx⟩

end SmoothApprox

section ProductFormula

private lemma frontier_prod_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (s : Set X) (t : Set Y) :
    frontier (s ×ˢ t) ⊆ (frontier s ×ˢ closure t) ∪ (closure s ×ˢ frontier t) := by
  rw [frontier_prod_eq]
  rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
  · exact Or.inr ⟨hx, hy⟩
  · exact Or.inl ⟨hx, hy⟩

private lemma brouwerDegree_prod_id_subsingleton_left
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [Subsingleton E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {U₁ : Set E₁} {U₂ : Set E₂} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hy₀ : (0 : E₂) ∈ U₂)
    (f : E₁ → E₁) :
    brouwerDegree (fun p : E₁ × E₂ ↦ (f p.1, p.2)) (U₁ ×ˢ U₂) 0 = brouwerDegree f U₁ 0 := by
  rcases eq_empty_or_nonempty U₁ with rfl | ⟨x₀, hx₀⟩
  · simp [brouwerDegree_empty]
  · have hU₁_univ : U₁ = univ := eq_univ_of_forall fun x ↦ by
      rwa [Subsingleton.elim x x₀]
    have h0U₁ : (0 : E₁) ∈ U₁ := hU₁_univ ▸ mem_univ _
    have hf0 : f = id := funext fun x ↦ Subsingleton.elim (f x) (id x)
    rw [hf0]
    have hlhs_id : (fun p : E₁ × E₂ ↦ (id p.1, p.2)) = id := funext fun _ ↦ rfl
    rw [hlhs_id, brouwerDegree_id_of_mem (hU₁.prod hU₂) ⟨h0U₁, hy₀⟩,
      brouwerDegree_id_of_mem hU₁ h0U₁]

private lemma brouwerDegree_prod_id_regular
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {U₁ : Set E₁} {U₂ : Set E₂} (hU₁ : IsOpen U₁) (hb₁ : Bornology.IsBounded U₁)
    (hU₂ : IsOpen U₂) (hb₂ : Bornology.IsBounded U₂) (hy₀ : (0 : E₂) ∈ U₂)
    {g : E₁ → E₁} (hg : ContDiff ℝ 1 g)
    (hg_fr : (0 : E₁) ∉ g '' frontier U₁)
    (hg_reg : ∀ x ∈ U₁, g x = 0 → (fderiv ℝ g x).det ≠ 0) :
    brouwerDegree (fun p : E₁ × E₂ ↦ (g p.1, p.2)) (U₁ ×ˢ U₂) 0 = brouwerDegree g U₁ 0 := by
  let G : E₁ × E₂ → E₁ × E₂ := fun p ↦ (g p.1, p.2)
  let G' : E₁ × E₂ → (E₁ × E₂ →L[ℝ] E₁ × E₂) :=
    fun p ↦ (fderiv ℝ g p.1).prodMap (ContinuousLinearMap.id ℝ E₂)
  have hG_cont : ContinuousOn G (closure (U₁ ×ˢ U₂)) :=
    (hg.continuous.comp continuous_fst).prodMk continuous_snd |>.continuousOn
  have hG_fr : (0 : E₁ × E₂) ∉ G '' frontier (U₁ ×ˢ U₂) := by
    rintro ⟨⟨x, y⟩, hxy, hGxy⟩
    have hx : g x = 0 := congrArg Prod.fst hGxy
    have hy : y = 0 := congrArg Prod.snd hGxy
    rcases frontier_prod_subset U₁ U₂ hxy with ⟨hxF, _⟩ | ⟨_, hyF⟩
    · exact hg_fr ⟨x, hxF, hx⟩
    · rw [hy, hU₂.frontier_eq] at hyF
      exact hyF.2 hy₀
  have hG_deriv : ∀ p ∈ U₁ ×ˢ U₂, G p = 0 → HasFDerivAt G (G' p) p := by
    intro ⟨x, y⟩ _ _
    exact ((hg.differentiable one_ne_zero x).hasFDerivAt.comp (x, y) hasFDerivAt_fst).prodMk
      hasFDerivAt_snd
  have hG'_det : ∀ p ∈ U₁ ×ˢ U₂, (G' p).det = (fderiv ℝ g p.1).det := fun p _ ↦ by
    change (LinearMap.prodMap (fderiv ℝ g p.1).toLinearMap (LinearMap.id : E₂ →ₗ[ℝ] E₂)).det = _
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  have hG_det : ∀ p ∈ U₁ ×ˢ U₂, G p = 0 → (G' p).det ≠ 0 := fun p hp hp0 ↦ by
    rw [hG'_det p hp]
    exact hg_reg p.1 hp.1 (congrArg Prod.fst hp0)
  rw [brouwerDegree_eq_sum_sign_det (hU₁.prod hU₂) (hb₁.prod hb₂) hG_cont hG_fr hG_deriv hG_det,
    brouwerDegree_eq_sum_sign_det hU₁ hb₁ hg.continuous.continuousOn hg_fr
      (fun x _ _ ↦ (hg.differentiable one_ne_zero x).hasFDerivAt) hg_reg]
  refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finite.mem_toFinset] at hp ⊢
    exact ⟨hp.1.1, congrArg Prod.fst hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ hfst
    rw [Finite.mem_toFinset] at hp₁ hp₂
    exact Prod.ext hfst ((congrArg Prod.snd hp₁.2).trans (congrArg Prod.snd hp₂.2).symm)
  · intro x hx
    rw [Finite.mem_toFinset] at hx
    refine ⟨(x, 0), ?_, rfl⟩
    rw [Finite.mem_toFinset]
    exact ⟨⟨hx.1, hy₀⟩, Prod.ext hx.2 rfl⟩
  · intro p hp
    rw [Finite.mem_toFinset] at hp
    rw [hG'_det p hp.1]

/-- **Product stabilization for Brouwer degree**: for bounded open sets `U₁ ⊆ E₁` and `U₂ ⊆ E₂`
in finite-dimensional real normed spaces with `0 ∈ U₂`, if `f : E₁ → E₁` is continuous on
`closure U₁` and nonzero on `frontier U₁`, then
`brouwerDegree (fun p ↦ (f p.1, p.2)) (U₁ ×ˢ U₂) 0 = brouwerDegree f U₁ 0`. -/
theorem brouwerDegree_prod_id
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {U₁ : Set E₁} {U₂ : Set E₂} (hU₁ : IsOpen U₁) (hb₁ : Bornology.IsBounded U₁)
    (hU₂ : IsOpen U₂) (hb₂ : Bornology.IsBounded U₂) (hy₀ : (0 : E₂) ∈ U₂)
    {f : E₁ → E₁} (hf : ContinuousOn f (closure U₁)) (hf_fr : (0 : E₁) ∉ f '' frontier U₁) :
    brouwerDegree (fun p : E₁ × E₂ ↦ (f p.1, p.2)) (U₁ ×ˢ U₂) 0 = brouwerDegree f U₁ 0 := by
  by_cases hsub : Subsingleton E₁
  · exact brouwerDegree_prod_id_subsingleton_left hU₁ hU₂ hy₀ f
  have hnt : Nontrivial E₁ := not_subsingleton_iff_nontrivial.mp hsub
  by_cases hfr_ne : (frontier U₁).Nonempty
  · have hfr_cpt : IsCompact (frontier U₁) :=
      isCompact_of_isClosed_isBounded isClosed_frontier (hb₁.closure.subset frontier_subset_closure)
    obtain ⟨x₀, hx₀F, hx₀min⟩ := hfr_cpt.exists_isMinOn hfr_ne
      (continuous_norm.comp_continuousOn (hf.mono frontier_subset_closure))
    set δ : ℝ := ‖f x₀‖
    have hδpos : 0 < δ := norm_pos_iff.mpr fun h0 ↦ hf_fr ⟨x₀, hx₀F, h0⟩
    obtain ⟨fSmooth, hfSmooth_diff, hfSmooth_approx⟩ := exists_contDiff_norm_sub_lt_of_continuousOn
      hb₁.isCompact_closure hf (half_pos hδpos)
    let S : Set E₁ := {x ∈ U₁ | (fderiv ℝ fSmooth x).det = 0}
    let _ : MeasurableSpace E₁ := borel E₁
    have _ : BorelSpace E₁ := ⟨rfl⟩
    let μ : Measure E₁ := Measure.addHaar
    have hS_meas : μ (fSmooth '' S) = 0 :=
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ fSmooth)
        (fun x _ ↦ (hfSmooth_diff.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
        fun _ hx ↦ hx.2
    have hball_pos : (0 : ℝ≥0∞) < μ (ball 0 (δ / 2)) :=
      isOpen_ball.measure_pos μ ⟨0, mem_ball_self (half_pos hδpos)⟩
    have hdiff_ne : (ball (0 : E₁) (δ / 2) \ fSmooth '' S).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
      exact hball_pos.ne' (le_antisymm ((measure_mono h).trans_eq hS_meas) zero_le)
    obtain ⟨q, hqball, hqS⟩ := hdiff_ne
    rw [mem_ball_zero_iff] at hqball
    let g : E₁ → E₁ := fun x ↦ fSmooth x - q
    have hg_diff : ContDiff ℝ 1 g := (hfSmooth_diff.of_le (by simp)).sub contDiff_const
    have hgf_lt : ∀ x ∈ closure U₁, ‖g x - f x‖ < δ := fun x hx ↦ by
      have h1 : g x - f x = (fSmooth x - f x) - q := by simp only [g]; abel
      rw [h1]
      exact (norm_sub_le _ _).trans_lt (by linarith [hfSmooth_approx x hx])
    have hg_fr : (0 : E₁) ∉ g '' frontier U₁ := by
      rintro ⟨x, hxF, hgx⟩
      have hlt : ‖g x - f x‖ < ‖f x‖ :=
        (hgf_lt x (frontier_subset_closure hxF)).trans_le (hx₀min hxF)
      have heq : ‖g x - f x‖ = ‖f x‖ := by rw [hgx, zero_sub, norm_neg]
      exact hlt.ne heq
    have hg_reg : ∀ x ∈ U₁, g x = 0 → (fderiv ℝ g x).det ≠ 0 := by
      intro x hxU hgx hdet
      have hfderiv_g : fderiv ℝ g x = fderiv ℝ fSmooth x := by
        have h : g = fun y ↦ fSmooth y - q := rfl
        rw [h]
        exact ((hfSmooth_diff.differentiable (by simp) x).hasFDerivAt.sub_const q).fderiv
      rw [hfderiv_g] at hdet
      exact hqS ⟨x, ⟨hxU, hdet⟩, sub_eq_zero.mp hgx⟩
    have hhom₁ : brouwerDegree f U₁ 0 = brouwerDegree g U₁ 0 :=
      brouwerDegree_eq_of_norm_sub_lt hU₁ hb₁ hf hg_diff.continuous.continuousOn fun x hx ↦ by
        rw [sub_zero]
        exact (hgf_lt x (frontier_subset_closure hx)).trans_le (hx₀min hx)
    let F : E₁ × E₂ → E₁ × E₂ := fun p ↦ (f p.1, p.2)
    let G : E₁ × E₂ → E₁ × E₂ := fun p ↦ (g p.1, p.2)
    have hF_cont : ContinuousOn F (closure (U₁ ×ˢ U₂)) := by
      rw [closure_prod_eq]
      exact ((hf.comp continuousOn_fst mapsTo_fst_prod).prodMk continuousOn_snd)
    have hG_cont : ContinuousOn G (closure (U₁ ×ˢ U₂)) :=
      ((hg_diff.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
    have hhom₂ : brouwerDegree F (U₁ ×ˢ U₂) 0 = brouwerDegree G (U₁ ×ˢ U₂) 0 := by
      refine brouwerDegree_eq_of_segment_ne (hU₁.prod hU₂) (hb₁.prod hb₂) hF_cont hG_cont ?_
      intro t ht ⟨x, y⟩ hxy heq
      have hfst : (1 - t) • f x + t • g x = 0 := congrArg Prod.fst heq
      have hsnd : (1 - t) • y + t • y = 0 := congrArg Prod.snd heq
      rcases frontier_prod_subset U₁ U₂ hxy with ⟨hxF, _⟩ | ⟨_, hyF⟩
      · have hsub : f x = -(t • (g x - f x)) := by
          calc f x = f x - ((1 - t) • f x + t • g x) := by rw [hfst, sub_zero]
            _ = -(t • (g x - f x)) := by module
        have hle : ‖f x‖ ≤ ‖g x - f x‖ := by
          nth_rw 1 [hsub]
          rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg (g x - f x)) ht.2
        have hlt : ‖g x - f x‖ < ‖f x‖ :=
          (hgf_lt x (frontier_subset_closure hxF)).trans_le (hx₀min hxF)
        exact hlt.not_ge hle
      · have hy0 : y = 0 := by
          have : ((1 - t) + t) • y = 0 := by rw [add_smul]; exact hsnd
          simpa using this
        rw [hy0, hU₂.frontier_eq] at hyF
        exact hyF.2 hy₀
    rw [hhom₁, hhom₂]
    exact brouwerDegree_prod_id_regular hU₁ hb₁ hU₂ hb₂ hy₀ hg_diff hg_fr hg_reg
  · rw [Set.not_nonempty_iff_eq_empty] at hfr_ne
    have hU₁_cl : IsClosed U₁ := by
      rw [← closure_subset_iff_isClosed, closure_eq_self_union_frontier, hfr_ne, union_empty]
    rcases isClopen_iff.mp ⟨hU₁_cl, hU₁⟩ with rfl | htop
    · simp [brouwerDegree_empty]
    · exfalso
      rw [htop] at hb₁
      obtain ⟨x, hx⟩ := exists_ne (0 : E₁)
      obtain ⟨R, hR⟩ := hb₁.subset_ball 0
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : ((max R 0 + 1) / ‖x‖) • x ∈ ball (0 : E₁) R := hR (mem_univ _)
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hpos.ne'] at hmem
      linarith [le_max_left R 0]

/-- **Symmetric product stabilization for Brouwer degree**: if `0 ∈ U₁` and `g : E₂ → E₂` is
continuous on `closure U₂` avoiding `0` on `frontier U₂`, then
`brouwerDegree (fun p ↦ (p.1, g p.2)) (U₁ ×ˢ U₂) 0 = brouwerDegree g U₂ 0`. -/
theorem brouwerDegree_id_prod
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {U₁ : Set E₁} {U₂ : Set E₂} (hU₁ : IsOpen U₁) (hb₁ : Bornology.IsBounded U₁)
    (hx₀ : (0 : E₁) ∈ U₁) (hU₂ : IsOpen U₂) (hb₂ : Bornology.IsBounded U₂)
    {g : E₂ → E₂} (hg : ContinuousOn g (closure U₂)) (hg_fr : (0 : E₂) ∉ g '' frontier U₂) :
    brouwerDegree (fun p : E₁ × E₂ ↦ (p.1, g p.2)) (U₁ ×ˢ U₂) 0 = brouwerDegree g U₂ 0 := by
  let Φ : (E₂ × E₁) ≃L[ℝ] (E₁ × E₂) := ContinuousLinearEquiv.prodComm ℝ E₂ E₁
  have hconj := brouwerDegree_conj_continuousLinearEquiv Φ
    (fun p : E₂ × E₁ ↦ (g p.1, p.2)) (U₂ ×ˢ U₁) 0
  have himg : Φ '' (U₂ ×ˢ U₁) = U₁ ×ˢ U₂ := by
    ext ⟨x, y⟩
    exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ ↦ by
      have hx : b = x := congrArg Prod.fst hab
      have hy : a = y := congrArg Prod.snd hab
      exact ⟨hx ▸ hb, hy ▸ ha⟩,
      fun ⟨hx, hy⟩ ↦ ⟨(y, x), ⟨hy, hx⟩, rfl⟩⟩
  have hfun : (Φ ∘ (fun p : E₂ × E₁ ↦ (g p.1, p.2)) ∘ Φ.symm) =
      fun p : E₁ × E₂ ↦ (p.1, g p.2) := by
    ext p <;> rfl
  rw [himg, hfun, map_zero] at hconj
  rw [hconj]
  exact brouwerDegree_prod_id hU₂ hb₂ hU₁ hb₁ hx₀ hg hg_fr

/-- **Vanishing when `0 ∉ closure U₂`**: product stabilization requires `0 ∈ U₂`; when `0` lies
outside `closure U₂`, the product map has no zeros on `U₁ ×ˢ U₂` and its Brouwer degree vanishes. -/
theorem brouwerDegree_prod_id_eq_zero_of_notMem_closure
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {U₁ : Set E₁} {U₂ : Set E₂} (hy₀ : (0 : E₂) ∉ closure U₂) (f : E₁ → E₁) :
    brouwerDegree (fun p : E₁ × E₂ ↦ (f p.1, p.2)) (U₁ ×ˢ U₂) 0 = 0 :=
  brouwerDegree_eq_zero_of_forall_ne fun ⟨_, y⟩ ⟨_, hy⟩ h ↦ by
    have hy0 : y = 0 := congrArg Prod.snd h
    exact hy₀ (subset_closure (hy0 ▸ hy))

end ProductFormula

section LeraySchauderProd

private lemma exists_pos_gap_frontier_of_homotopy
    {E : Type*} [NormedAddCommGroup E]
    {U : Set E} {H : ℝ × E → E}
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure U))
    (hK : IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure U))))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ frontier U, H (t, p) ≠ p) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ frontier U, δ ≤ ‖p - H (t, p)‖ := by
  by_contra h
  push Not at h
  choose t ht p hp hlt using fun n : ℕ ↦ h (1 / (n + 1 : ℝ)) (by positivity)
  let K := closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure U))
  let q : ℕ → ℝ × E := fun n ↦ (t n, H (t n, p n))
  have hq_mem (n : ℕ) : q n ∈ Icc (0 : ℝ) 1 ×ˢ K :=
    ⟨ht n, subset_closure ⟨(t n, p n), ⟨ht n, frontier_subset_closure (hp n)⟩, rfl⟩⟩
  obtain ⟨⟨t₀, y⟩, ⟨ht₀, _⟩, φ, hφ_mono, hφ_lim⟩ := (isCompact_Icc.prod hK).tendsto_subseq hq_mem
  have ht_lim : Tendsto (t ∘ φ) atTop (𝓝 t₀) :=
    (continuous_fst.continuousAt.tendsto.comp hφ_lim)
  have hy_lim : Tendsto (fun n ↦ H (t (φ n), p (φ n))) atTop (𝓝 y) :=
    (continuous_snd.continuousAt.tendsto.comp hφ_lim)
  have hdiff_lim : Tendsto (fun n ↦ p (φ n) - H (t (φ n), p (φ n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hlt (φ n)).le) ?_
    have hnat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact hnat.comp hφ_mono.tendsto_atTop
  have hp_lim : Tendsto (fun n ↦ p (φ n)) atTop (𝓝 y) := by
    have hsum := hdiff_lim.add hy_lim
    simpa only [sub_add_cancel, zero_add] using hsum
  have hy_fr : y ∈ frontier U := isClosed_frontier.mem_of_tendsto hp_lim
    (Eventually.of_forall fun n ↦ hp (φ n))
  have hpair_lim : Tendsto (fun n ↦ (t (φ n), p (φ n))) atTop (𝓝 (t₀, y)) :=
    ht_lim.prodMk_nhds hp_lim
  have hH_lim : Tendsto (fun n ↦ H (t (φ n), p (φ n))) atTop (𝓝 (H (t₀, y))) := by
    have hc : ContinuousWithinAt H (Icc (0 : ℝ) 1 ×ˢ closure U) (t₀, y) :=
      hH (t₀, y) ⟨ht₀, frontier_subset_closure hy_fr⟩
    exact hc.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨hpair_lim, Eventually.of_forall fun n ↦ ⟨ht (φ n), frontier_subset_closure (hp (φ n))⟩⟩)
  exact hne t₀ ht₀ y hy_fr (tendsto_nhds_unique hH_lim hy_lim)

private lemma exists_pos_gap_closure_of_ne
    {E : Type*} [NormedAddCommGroup E]
    {U : Set E} {g : E → E}
    (hg : ContinuousOn g (closure U))
    (hK : IsCompact (closure (g '' closure U)))
    (hne : ∀ p ∈ closure U, g p ≠ p) :
    ∃ δ > 0, ∀ p ∈ closure U, δ ≤ ‖p - g p‖ := by
  by_contra h
  push Not at h
  choose p hp hlt using fun n : ℕ ↦ h (1 / (n + 1 : ℝ)) (by positivity)
  obtain ⟨y, _, φ, hφ_mono, hy_lim⟩ :=
    hK.tendsto_subseq (x := fun n ↦ g (p n)) fun n ↦ subset_closure ⟨p n, hp n, rfl⟩
  have hdiff_lim : Tendsto (fun n ↦ p (φ n) - g (p (φ n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hlt (φ n)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hp_lim : Tendsto (fun n ↦ p (φ n)) atTop (𝓝 y) := by
    have hsum : Tendsto (fun n ↦ p (φ n) - g (p (φ n)) + g (p (φ n))) atTop (𝓝 (0 + y)) :=
      hdiff_lim.add hy_lim
    simpa only [sub_add_cancel, zero_add] using hsum
  have hy_cl : y ∈ closure U := isClosed_closure.mem_of_tendsto hp_lim
    (Eventually.of_forall fun n ↦ hp (φ n))
  have hg_lim : Tendsto (fun n ↦ g (p (φ n))) atTop (𝓝 (g y)) :=
    (hg y hy_cl).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hp_lim, Eventually.of_forall fun n ↦ hp (φ n)⟩)
  exact hne y hy_cl (tendsto_nhds_unique hg_lim hy_lim)

/-- **Leray--Schauder compact-homotopy continuation on a product domain**: let `E₁` be a
finite-dimensional real normed space and `E₂` a real normed space, let `U₁ ⊆ E₁` and `U₂ ⊆ E₂` be
bounded open sets with `0 ∈ U₂`, and let `H : ℝ × (E₁ × E₂) → E₁ × E₂` be continuous on
`[0, 1] × closure (U₁ ×ˢ U₂)` with relatively compact image
`IsCompact (closure (H '' (Icc 0 1 ×ˢ closure (U₁ ×ˢ U₂))))`. Suppose `H (t, p) ≠ p` for every
`t ∈ [0, 1]` and `p ∈ frontier (U₁ ×ˢ U₂)`, and at `t = 0` one has `H (0, p) = (f p.1, 0)` for a
map `f : E₁ → E₁` satisfying `brouwerDegree (fun x ↦ x - f x) U₁ 0 ≠ 0`. Then `H (1, ·)` has a
fixed point `p ∈ U₁ ×ˢ U₂`. -/
theorem leraySchauder_compact_homotopy_prod
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {U₁ : Set E₁} {U₂ : Set E₂} (hU₁ : IsOpen U₁) (hb₁ : Bornology.IsBounded U₁)
    (hU₂ : IsOpen U₂) (hb₂ : Bornology.IsBounded U₂) (hy₀ : (0 : E₂) ∈ U₂)
    {H : ℝ × (E₁ × E₂) → E₁ × E₂}
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure (U₁ ×ˢ U₂)))
    (hK : IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure (U₁ ×ˢ U₂)))))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ frontier (U₁ ×ˢ U₂), H (t, p) ≠ p)
    {f : E₁ → E₁} (hH₀ : ∀ p ∈ closure (U₁ ×ˢ U₂), H (0, p) = (f p.1, 0))
    (hdeg : brouwerDegree (fun x ↦ x - f x) U₁ 0 ≠ 0) :
    ∃ p ∈ U₁ ×ˢ U₂, H (1, p) = p := by
  by_contra hno
  push Not at hno
  let U : Set (E₁ × E₂) := U₁ ×ˢ U₂
  have hno_cl : ∀ p ∈ closure U, H (1, p) ≠ p := by
    intro p hp
    rw [closure_eq_self_union_frontier] at hp
    rcases hp with hpU | hpF
    · exact hno p hpU
    · exact hne 1 ⟨zero_le_one, le_rfl⟩ p hpF
  obtain ⟨δ₁, hδ₁, hgap_fr⟩ := exists_pos_gap_frontier_of_homotopy hH hK hne
  have hH₁_cont : ContinuousOn (fun p ↦ H (1, p)) (closure U) :=
    hH.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨⟨zero_le_one, le_rfl⟩, hp⟩
  have hK₁ : IsCompact (closure ((fun p ↦ H (1, p)) '' closure U)) := by
    refine hK.of_isClosed_subset isClosed_closure (closure_mono ?_)
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(1, p), ⟨⟨zero_le_one, le_rfl⟩, hp⟩, rfl⟩
  obtain ⟨δ₂, hδ₂, hgap_cl⟩ := exists_pos_gap_closure_of_ne hH₁_cont hK₁ hno_cl
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.isOpen_iff.mp hU₂ 0 hy₀
  have hr₂_fr : ∀ y ∈ frontier U₂, r₂ ≤ ‖y‖ := fun y hy ↦ by
    rw [hU₂.frontier_eq] at hy
    by_contra hlt
    exact hy.2 (hr₂_ball (mem_ball_zero_iff.mpr (not_le.mp hlt)))
  let ε : ℝ := min (min δ₁ δ₂) r₂ / 2
  have hε_pos : 0 < ε := by positivity
  have hε_le_δ₁ : ε < δ₁ := by
    have h1 : min (min δ₁ δ₂) r₂ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [ε]
    linarith
  have hε_le_δ₂ : ε < δ₂ := by
    have h2 : min (min δ₁ δ₂) r₂ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [ε]
    linarith
  have hε_le_r₂ : ε ≤ r₂ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let K : Set (E₁ × E₂) := closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure U))
  let K₂ : Set E₂ := insert 0 (Prod.snd '' K)
  have hK₂ : IsCompact K₂ := (hK.image continuous_snd).insert 0
  obtain ⟨s, hs⟩ := hK₂.elim_finite_subcover
    (fun c : K₂ ↦ ball c.val ε) (fun _ ↦ isOpen_ball)
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self hε_pos⟩
  let V₂ : Submodule ℝ E₂ := Submodule.span ℝ (Subtype.val '' (s : Set K₂))
  have : FiniteDimensional ℝ V₂ :=
    FiniteDimensional.span_of_finite ℝ (s.finite_toSet.image Subtype.val)
  let cv (c : s) : V₂ := ⟨c.val.val, Submodule.subset_span ⟨c.val, c.property, rfl⟩⟩
  let w (c : s) (z : E₂) : ℝ := max (0 : ℝ) (ε - ‖z - c.val.val‖)
  let D (z : E₂) : ℝ := ∑ c ∈ s.attach, w c z
  have hD_pos {z : E₂} (hz : z ∈ K₂) : 0 < D z := by
    obtain ⟨c₀, hc₀s, hzc₀⟩ := mem_iUnion₂.mp (hs hz)
    have hw_pos : 0 < w ⟨c₀, hc₀s⟩ z := by
      dsimp only [w]
      rw [mem_ball, dist_eq_norm] at hzc₀
      exact lt_max_iff.mpr (Or.inr (sub_pos.mpr hzc₀))
    exact Finset.sum_pos' (fun c _ ↦ le_max_left _ _) ⟨⟨c₀, hc₀s⟩, Finset.mem_attach _ _, hw_pos⟩
  let SV (z : E₂) : V₂ := (D z)⁻¹ • ∑ c ∈ s.attach, w c z • cv c
  have hSV_cont : ContinuousOn SV K₂ := by
    change ContinuousOn (fun z ↦ (D z)⁻¹ • ∑ c ∈ s.attach, w c z • cv c) K₂
    refine ContinuousOn.smul (f := fun z ↦ (D z)⁻¹) (g := fun z ↦ ∑ c ∈ s.attach, w c z • cv c)
      ?_ ?_
    · refine ContinuousOn.inv₀ ?_ fun z hz ↦ (hD_pos hz).ne'
      exact (continuous_finsetSum _ fun c _ ↦
        continuous_const.max
          (continuous_const.sub (continuous_id.sub continuous_const).norm)).continuousOn
    · exact (continuous_finsetSum _ fun c _ ↦
        ((continuous_const.max (continuous_const.sub
          (continuous_id.sub continuous_const).norm)).smul continuous_const)).continuousOn
  have hSV_approx {z : E₂} (hz : z ∈ K₂) : ‖(SV z : E₂) - z‖ < ε := by
    have hD_px : 0 < D z := hD_pos hz
    have hsum_w : (∑ c ∈ s.attach, (D z)⁻¹ * w c z) = 1 := by
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hD_px.ne'
    have hcoe : (SV z : E₂) = (D z)⁻¹ • ∑ c ∈ s.attach, w c z • c.val.val := by
      simp [SV, cv]
    have hdiff : (SV z : E₂) - z = ∑ c ∈ s.attach, ((D z)⁻¹ * w c z) • (c.val.val - z) := by
      rw [hcoe]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, one_smul,
        Finset.smul_sum, smul_smul]
    have hterm_le (c : s) : ‖((D z)⁻¹ * w c z) • (c.val.val - z)‖ ≤ ((D z)⁻¹ * w c z) * ε := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hD_px.le) (le_max_left _ _))]
      by_cases hw0 : w c z = 0
      · dsimp only [w] at hw0 ⊢
        simp [hw0]
      · have hwgt : 0 < ε - ‖z - c.val.val‖ := by
          by_contra hle
          exact hw0 (max_eq_left (not_lt.mp hle))
        have hlt : ‖c.val.val - z‖ < ε := by rw [norm_sub_rev]; linarith
        exact mul_le_mul_of_nonneg_left hlt.le
          (mul_nonneg (inv_nonneg.mpr hD_px.le) (le_max_left _ _))
    obtain ⟨c₀, hc₀s, hzc₀⟩ := mem_iUnion₂.mp (hs hz)
    let c₀' : s := ⟨c₀, hc₀s⟩
    have hw0_pos : 0 < w c₀' z := by
      rw [mem_ball, dist_eq_norm] at hzc₀
      exact lt_max_iff.mpr (Or.inr (sub_pos.mpr hzc₀))
    have hterm_lt : ‖((D z)⁻¹ * w c₀' z) • (c₀'.val.val - z)‖ < ((D z)⁻¹ * w c₀' z) * ε := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hD_px.le) (le_max_left _ _))]
      rw [mem_ball, dist_eq_norm] at hzc₀
      rw [norm_sub_rev c₀'.val.val z]
      change (D z)⁻¹ * w c₀' z * ‖z - c₀'.val.val‖ < (D z)⁻¹ * w c₀' z * ε
      exact mul_lt_mul_of_pos_left hzc₀ (mul_pos (inv_pos.mpr hD_px) hw0_pos)
    calc ‖(SV z : E₂) - z‖
        = ‖∑ c ∈ s.attach, ((D z)⁻¹ * w c z) • (c.val.val - z)‖ := by rw [hdiff]
      _ ≤ ∑ c ∈ s.attach, ‖((D z)⁻¹ * w c z) • (c.val.val - z)‖ := norm_sum_le _ _
      _ < ∑ c ∈ s.attach, ((D z)⁻¹ * w c z) * ε :=
          Finset.sum_lt_sum (fun c _ ↦ hterm_le c) ⟨c₀', Finset.mem_attach _ _, hterm_lt⟩
      _ = ε := by rw [← Finset.sum_mul, hsum_w, one_mul]
  let U₂V : Set V₂ := Subtype.val ⁻¹' U₂
  have hU₂V_open : IsOpen U₂V := hU₂.preimage continuous_subtypeVal
  have hU₂V_bdd : Bornology.IsBounded U₂V := by
    obtain ⟨R₂, hR₂⟩ := hb₂.subset_ball 0
    refine isBounded_iff_subset_ball (0 : V₂) |>.mpr ⟨R₂, fun v hv ↦ ?_⟩
    exact hR₂ hv
  have hy₀V : (0 : V₂) ∈ U₂V := hy₀
  let Ω : Set (E₁ × V₂) := U₁ ×ˢ U₂V
  have hΩ_open : IsOpen Ω := hU₁.prod hU₂V_open
  have hΩ_bdd : Bornology.IsBounded Ω := hb₁.prod hU₂V_bdd
  have hproj_cl {p : E₁ × V₂} (hp : p ∈ closure Ω) : (p.1, (p.2 : E₂)) ∈ closure U := by
    rw [closure_prod_eq] at hp ⊢
    exact ⟨hp.1, continuous_subtypeVal.closure_preimage_subset U₂ hp.2⟩
  have hproj_fr {p : E₁ × V₂} (hp : p ∈ frontier Ω) : (p.1, (p.2 : E₂)) ∈ frontier U := by
    rw [frontier_prod_eq]
    rcases frontier_prod_subset U₁ U₂V hp with ⟨hxF, hvC⟩ | ⟨hxC, hvF⟩
    · exact Or.inr ⟨hxF, continuous_subtypeVal.closure_preimage_subset U₂ hvC⟩
    · refine Or.inl ⟨hxC, ?_⟩
      rw [hU₂V_open.frontier_eq] at hvF
      rw [hU₂.frontier_eq]
      exact ⟨continuous_subtypeVal.closure_preimage_subset U₂ hvF.1, hvF.2⟩
  let HV (tp : ℝ × (E₁ × V₂)) : E₁ × V₂ :=
    ((H (tp.1, (tp.2.1, (tp.2.2 : E₂)))).1, SV (H (tp.1, (tp.2.1, (tp.2.2 : E₂)))).2)
  let FV (tp : ℝ × (E₁ × V₂)) : E₁ × V₂ := tp.2 - HV tp
  have hFV_cont : ContinuousOn FV (Icc (0 : ℝ) 1 ×ˢ closure Ω) := by
    have hmap : MapsTo (fun tp : ℝ × (E₁ × V₂) ↦ (tp.1, (tp.2.1, (tp.2.2 : E₂))))
        (Icc (0 : ℝ) 1 ×ˢ closure Ω) (Icc (0 : ℝ) 1 ×ˢ closure U) := fun tp htp ↦
      ⟨htp.1, hproj_cl htp.2⟩
    have hH_comp : ContinuousOn (fun tp : ℝ × (E₁ × V₂) ↦ H (tp.1, (tp.2.1, (tp.2.2 : E₂))))
        (Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
      hH.comp (continuousOn_fst.prodMk
        ((continuousOn_fst.comp continuousOn_snd mapsTo_snd_prod).prodMk
          (continuous_subtypeVal.continuousOn.comp
            (continuousOn_snd.comp continuousOn_snd mapsTo_snd_prod) (mapsTo_univ _ _))))
        hmap
    have hK₂_map : MapsTo (fun tp : ℝ × (E₁ × V₂) ↦ (H (tp.1, (tp.2.1, (tp.2.2 : E₂)))).2)
        (Icc (0 : ℝ) 1 ×ˢ closure Ω) K₂ := fun tp htp ↦
      Or.inr ⟨_, subset_closure ⟨_, hmap htp, rfl⟩, rfl⟩
    exact continuousOn_snd.sub
      ((continuousOn_fst.comp hH_comp (mapsTo_univ _ _)).prodMk
        (hSV_cont.comp (continuousOn_snd.comp hH_comp (mapsTo_univ _ _)) hK₂_map))
  have hFV_approx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p : E₁ × V₂) (hp : p ∈ closure Ω) :
      ‖((HV (t, p)).1, ((HV (t, p)).2 : E₂)) - H (t, (p.1, (p.2 : E₂)))‖ < ε := by
    have hmem : (H (t, (p.1, (p.2 : E₂)))).2 ∈ K₂ :=
      Or.inr ⟨_, subset_closure ⟨(t, (p.1, (p.2 : E₂))), ⟨ht, hproj_cl hp⟩, rfl⟩, rfl⟩
    have hnorm : ‖((HV (t, p)).1, ((HV (t, p)).2 : E₂)) - H (t, (p.1, (p.2 : E₂)))‖ =
        ‖(SV (H (t, (p.1, (p.2 : E₂)))).2 : E₂) - (H (t, (p.1, (p.2 : E₂)))).2‖ := by
      have hfst : ((HV (t, p)).1 - (H (t, (p.1, (p.2 : E₂)))).1) = 0 := sub_self _
      change ‖(((HV (t, p)).1 - (H (t, (p.1, (p.2 : E₂)))).1),
        ((HV (t, p)).2 : E₂) - (H (t, (p.1, (p.2 : E₂)))).2)‖ = _
      rw [hfst, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    rw [hnorm]
    exact hSV_approx hmem
  have hFV_fr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ frontier Ω, FV (t, p) ≠ 0 := by
    intro t ht p hp heq
    have hp_sub : ((HV (t, p)).1, ((HV (t, p)).2 : E₂)) = (p.1, (p.2 : E₂)) := by
      have hp' := sub_eq_zero.mp heq
      ext <;> simp [← hp']
    have hgap := hgap_fr t ht (p.1, (p.2 : E₂)) (hproj_fr hp)
    have happrox := hFV_approx t ht p (frontier_subset_closure hp)
    rw [hp_sub] at happrox
    exact (happrox.trans hε_le_δ₁).not_ge hgap
  have hhom₁ : brouwerDegree (fun p ↦ FV (0, p)) Ω 0 = brouwerDegree (fun p ↦ FV (1, p)) Ω 0 :=
    brouwerDegree_eq_of_homotopyOn hΩ_open hΩ_bdd hFV_cont hFV_fr
  let c₀ : V₂ := SV 0
  have hc₀_norm : ‖c₀‖ < r₂ := by
    have hc₀_lt := hSV_approx (Or.inl rfl : (0 : E₂) ∈ K₂)
    rw [sub_zero] at hc₀_lt
    change ‖(c₀ : E₂)‖ < r₂
    exact hc₀_lt.trans_le (hε_le_r₂.trans (half_le_self hr₂_pos.le))
  let F₀_lin (p : E₁ × V₂) : E₁ × V₂ := (p.1 - f p.1, p.2 - c₀)
  let G₀_lin (p : E₁ × V₂) : E₁ × V₂ := (p.1 - f p.1, p.2)
  have hF₀_eq : EqOn (fun p ↦ FV (0, p)) F₀_lin (closure Ω) := fun p hp ↦ by
    have hp0 := hH₀ (p.1, (p.2 : E₂)) (hproj_cl hp)
    simp only [FV, HV, hp0]
    rfl
  have hf_cont : ContinuousOn f (closure U₁) := by
    have hmap0 : MapsTo (fun x : E₁ ↦ ((0 : ℝ), (x, (0 : E₂)))) (closure U₁)
        (Icc (0 : ℝ) 1 ×ˢ closure U) := fun x hx ↦
      ⟨⟨le_rfl, zero_le_one⟩, by rw [closure_prod_eq]; exact ⟨hx, subset_closure hy₀⟩⟩
    have h0 := (continuousOn_fst.comp hH (mapsTo_univ _ _)).comp
      (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const)) hmap0
    refine h0.congr fun x hx ↦ ?_
    have hxU : (x, (0 : E₂)) ∈ closure U := by rw [closure_prod_eq]; exact ⟨hx, subset_closure hy₀⟩
    exact congrArg Prod.fst (hH₀ (x, 0) hxU) |>.symm
  have hF₀_cont : ContinuousOn F₀_lin (closure Ω) :=
    ((continuousOn_fst.sub (hf_cont.comp continuousOn_fst fun p hp ↦ by
      rw [closure_prod_eq] at hp; exact hp.1)).prodMk
      (continuousOn_snd.sub continuousOn_const))
  have hG₀_cont : ContinuousOn G₀_lin (closure Ω) :=
    ((continuousOn_fst.sub (hf_cont.comp continuousOn_fst fun p hp ↦ by
      rw [closure_prod_eq] at hp; exact hp.1)).prodMk continuousOn_snd)
  have hdeg_F₀ : brouwerDegree (fun p ↦ FV (0, p)) Ω 0 = brouwerDegree F₀_lin Ω 0 :=
    brouwerDegree_congr_on fun p hp ↦ hF₀_eq (subset_closure hp)
  have hhom₂ : brouwerDegree F₀_lin Ω 0 = brouwerDegree G₀_lin Ω 0 := by
    refine brouwerDegree_eq_of_segment_ne hΩ_open hΩ_bdd hF₀_cont hG₀_cont fun t ht p hp heq ↦ ?_
    have hfst : p.1 - f p.1 = 0 := by
      have h1 := congrArg Prod.fst heq
      dsimp only [F₀_lin, G₀_lin] at h1
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero] at h1
      have hcomb : (1 - t) • (p.1 - f p.1) + t • (p.1 - f p.1) = p.1 - f p.1 := by module
      exact hcomb.symm.trans h1
    have hsnd : p.2 - (1 - t) • c₀ = 0 := by
      have h2 := congrArg Prod.snd heq
      dsimp only [F₀_lin, G₀_lin] at h2
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero] at h2
      have hcomb : (1 - t) • (p.2 - c₀) + t • p.2 = p.2 - (1 - t) • c₀ := by module
      exact hcomb.symm.trans h2
    rcases frontier_prod_subset U₁ U₂V hp with ⟨hxF, _⟩ | ⟨_, hvF⟩
    · have h0U : (p.1, (0 : E₂)) ∈ frontier U := by
        rw [frontier_prod_eq]
        exact Or.inr ⟨hxF, subset_closure hy₀⟩
      have hne0 := hne 0 ⟨le_rfl, zero_le_one⟩ (p.1, 0) h0U
      rw [hH₀ (p.1, 0) (frontier_subset_closure h0U)] at hne0
      exact hne0 (Prod.ext (sub_eq_zero.mp hfst).symm rfl)
    · rw [hU₂V_open.frontier_eq] at hvF
      have hv_fr : (p.2 : E₂) ∈ frontier U₂ := by
        rw [hU₂.frontier_eq]
        exact ⟨continuous_subtypeVal.closure_preimage_subset U₂ hvF.1, hvF.2⟩
      have hge := hr₂_fr (p.2 : E₂) hv_fr
      have hpeq : p.2 = (1 - t) • c₀ := sub_eq_zero.mp hsnd
      have hle : ‖(p.2 : E₂)‖ < r₂ := by
        change ‖p.2‖ < r₂
        rw [hpeq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans_lt hc₀_norm
      exact hle.not_ge hge
  have hprod : brouwerDegree G₀_lin Ω 0 = brouwerDegree (fun x ↦ x - f x) U₁ 0 :=
    brouwerDegree_prod_id hU₁ hb₁ hU₂V_open hU₂V_bdd hy₀V
      (continuousOn_id.sub hf_cont) fun ⟨x, hxF, hfx⟩ ↦ by
        have h0U : (x, (0 : E₂)) ∈ frontier U := by
          rw [frontier_prod_eq]; exact Or.inr ⟨hxF, subset_closure hy₀⟩
        have hne0 := hne 0 ⟨le_rfl, zero_le_one⟩ (x, 0) h0U
        rw [hH₀ (x, 0) (frontier_subset_closure h0U)] at hne0
        exact hne0 (Prod.ext (sub_eq_zero.mp hfx).symm rfl)
  have hFV₁_ne : brouwerDegree (fun p ↦ FV (1, p)) Ω 0 ≠ 0 := by
    rw [← hhom₁, hdeg_F₀, hhom₂, hprod]
    exact hdeg
  obtain ⟨p, hpΩ, hp_fix⟩ := exists_mem_and_eq_of_brouwerDegree_ne_zero hFV₁_ne
  have hp_sub : ((HV (1, p)).1, ((HV (1, p)).2 : E₂)) = (p.1, (p.2 : E₂)) := by
    have hp' := sub_eq_zero.mp hp_fix
    ext <;> simp [← hp']
  have happrox := hFV_approx 1 ⟨zero_le_one, le_rfl⟩ p (subset_closure hpΩ)
  rw [hp_sub] at happrox
  have hgap := hgap_cl (p.1, (p.2 : E₂)) (hproj_cl (subset_closure hpΩ))
  exact (happrox.trans hε_le_δ₂).not_ge hgap

end LeraySchauderProd

end BrouwerDegree

end
