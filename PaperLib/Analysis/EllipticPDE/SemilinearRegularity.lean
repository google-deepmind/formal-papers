/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.WeakPoissonRegularity

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Topology.MetricSpace.Holder

/-!
# Interior `C³` Bootstrap for Semilinear Elliptic Equations

This module proves interior `C³` regularity for `C¹` distributional and energy solutions of
general semilinear elliptic equations `-Δu = G(x, u, ∇u)` on open domains `Ω ⊆ ℝⁿ` (`n ≥ 1`),
assuming `G ∈ C²(S)` on an open set `S ⊆ ℝⁿ × ℝ × ℝⁿ` containing the 1-jet graph
`{(x, u(x), ∇u(x)) : x ∈ Ω}`.

## Main declarations

* `EllipticPDE.exists_contDiff_three_of_distributional_laplacian_semilinear`: interior `C³`
  bootstrap and pointwise PDE identity for `C¹` distributional solutions of `-Δu = G(x, u, ∇u)`.
* `EllipticPDE.exists_contDiff_three_of_energy_laplacian_semilinear`: the corresponding `C³`
  bootstrap for `C¹` energy/gradient-form weak solutions.

## References

* Wenguo Liang, Zhengce Zhang, *Gradient estimates and Liouville-type theorems for the
  semilinear elliptic equation involving the nonlinear gradient source*, arXiv:2609.13738 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TopologicalSpace
open TauCeti
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace EllipticPDE

section SemilinearBootstrap

private def extendTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Opens E} (hUV : U ≤ V) (φ : 𝓓(U, ℝ)) : 𝓓(V, ℝ) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hUV⟩

private lemma energy_to_distributional {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u F : EuclideanSpace ℝ (Fin n) → ℝ} (hu_c1 : ContDiffOn ℝ 1 u Ω)
    (hu_weak : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∫ x, F x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) :
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * F x := by
  intro φ
  have hweak := (hasWeakFDerivOn_gradient_of_contDiffOn hu_c1 (μ := volume)
    (Ω := Ω)).integral_laplacian_smul_eq_neg_integral_inner φ
  simp only [smul_eq_mul] at hweak
  rw [hweak]
  have hcomm : (∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, ∇ u x⟫_ℝ) =
      ∫ x, ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  rw [hcomm, hu_weak φ, neg_inj]
  congr 1 with x
  ring

private lemma holderOnWith_of_lipschitz_bounded {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {s : Set E} {f : E → F} {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    {α : ℝ≥0} (hα1 : α ≤ 1) (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    (hlip : LipschitzOnWith L.toNNReal f s) :
    HolderOnWith ((L * D ^ (1 - (α : ℝ))).toNNReal) α f s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  have h0 : dist (f x) (f y) ≤ L * dist x y := by
    have h1 := hlip.dist_le_mul x hx y hy
    rwa [Real.coe_toNNReal _ hL] at h1
  by_cases hxy : x = y
  · subst hxy
    simp only [dist_self]; positivity
  · have hd_pos : 0 < dist x y := dist_pos.2 hxy
    have hpow : dist x y ^ (1 - (α : ℝ)) ≤ D ^ (1 - (α : ℝ)) :=
      Real.rpow_le_rpow dist_nonneg (hs x hx y hy) (sub_nonneg.2 hα1)
    have hsplit : dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
      rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
    calc dist (f x) (f y) ≤ L * (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
          simpa [← hsplit] using h0
      _ ≤ L * (D ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
      _ = L * D ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by ring

private lemma local_holder_of_c1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → F} (hf : ContDiffOn ℝ 1 f Ω) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α f T := by
  intro x hx
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hrcΩ : closedBall x (r / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hr)).trans hrΩ
  have hDf_cont : ContinuousOn (fderiv ℝ f) (closedBall x (r / 2)) :=
    (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hrcΩ
  obtain ⟨L, hL⟩ := (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn hDf_cont
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hL x (mem_closedBall_self (by positivity)))
  have hlip : LipschitzOnWith L.toNNReal f (closedBall x (r / 2)) :=
    LipschitzOnWith.of_dist_le' fun a ha b hb ↦ by
      rw [dist_comm, dist_eq_norm, dist_comm a b, dist_eq_norm]
      exact (convex_closedBall x (r / 2)).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hf.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds (hrcΩ hz)))
        hL ha hb
  refine ⟨closedBall x (r / 2), closedBall_mem_nhds x (half_pos hr),
    (L * r ^ (1 - (α : ℝ))).toNNReal, ?_⟩
  refine holderOnWith_of_lipschitz_bounded hL_nn hr.le hα1 (fun a ha b hb ↦ ?_) hlip
  have hbx : dist x b ≤ r / 2 := by simpa [dist_comm] using mem_closedBall.1 hb
  calc dist a b ≤ dist a x + dist x b := dist_triangle a x b
    _ ≤ r / 2 + r / 2 := add_le_add (mem_closedBall.1 ha) hbx
    _ = r := by ring

private lemma local_holder_comp_c1 {E A B : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [ProperSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {Ω : Set E} (hΩ : IsOpen Ω) {S : Set A}
    (hS : IsOpen S) {G : A → B} (hG : ContDiffOn ℝ 1 G S) {Φ : E → A}
    (hΦ_map : ∀ x ∈ Ω, Φ x ∈ S) {α : ℝ≥0}
    (hΦ_hol : ∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α Φ T)
    (hΦ_cont : ContinuousOn Φ Ω) :
    ∀ x ∈ Ω, ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (G ∘ Φ) T := by
  intro x₀ hx₀
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 hS (Φ x₀) (hΦ_map x₀ hx₀)
  have hrcS : closedBall (Φ x₀) (r / 2) ⊆ S := (closedBall_subset_ball (half_lt_self hr)).trans hrS
  have hDf_cont : ContinuousOn (fderiv ℝ G) (closedBall (Φ x₀) (r / 2)) :=
    (hG.continuousOn_fderiv_of_isOpen hS le_rfl).mono hrcS
  obtain ⟨L_G, hL_G⟩ := (isCompact_closedBall (Φ x₀) (r / 2)).exists_bound_of_continuousOn hDf_cont
  have hL_G_nn : 0 ≤ L_G :=
    (norm_nonneg _).trans (hL_G (Φ x₀) (mem_closedBall_self (by positivity)))
  have hG_lip : LipschitzOnWith L_G.toNNReal G (closedBall (Φ x₀) (r / 2)) :=
    LipschitzOnWith.of_dist_le' fun a ha b hb ↦ by
      rw [dist_comm, dist_eq_norm, dist_comm a b, dist_eq_norm]
      exact (convex_closedBall (Φ x₀) (r / 2)).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hG.differentiableOn one_ne_zero).differentiableAt (hS.mem_nhds (hrcS hz)))
        hL_G ha hb
  have hpre : Φ ⁻¹' ball (Φ x₀) (r / 2) ∈ 𝓝 x₀ :=
    (hΦ_cont.continuousAt (hΩ.mem_nhds hx₀)) (ball_mem_nhds (Φ x₀) (half_pos hr))
  obtain ⟨T, hT, K, hTK⟩ := hΦ_hol x₀ hx₀
  refine ⟨T ∩ (Φ ⁻¹' ball (Φ x₀) (r / 2)), Filter.inter_mem hT hpre, L_G.toNNReal * K, ?_⟩
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have h1 : dist (G (Φ x)) (G (Φ y)) ≤ L_G * dist (Φ x) (Φ y) := by
    have h0 := hG_lip.dist_le_mul (Φ x) (ball_subset_closedBall hx.2) (Φ y)
      (ball_subset_closedBall hy.2)
    rwa [Real.coe_toNNReal _ hL_G_nn] at h0
  calc dist (G (Φ x)) (G (Φ y)) ≤ L_G * ((K : ℝ) * dist x y ^ (α : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_left (hTK.dist_le hx.1 hy.1) hL_G_nn)
    _ = ((L_G.toNNReal * K : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hL_G_nn, mul_assoc]

private lemma holder_clm_comp {E A B C : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {s : Set E} {α : ℝ≥0}
    {L : E → B →L[ℝ] C} {R : E → A →L[ℝ] B} {KL KR ML MR : ℝ≥0}
    (hL : HolderOnWith KL α L s) (hR : HolderOnWith KR α R s)
    (hML : ∀ x ∈ s, ‖L x‖ ≤ ML) (hMR : ∀ x ∈ s, ‖R x‖ ≤ MR) :
    HolderOnWith (ML * KR + KL * MR) α (fun x ↦ (L x).comp (R x)) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm]
  have hsplit : (L x).comp (R x) - (L y).comp (R y) =
      (L x).comp (R x - R y) + (L x - L y).comp (R y) := by
    ext v
    simp [ContinuousLinearMap.comp_apply]
  rw [hsplit]
  have h1 : ‖(L x).comp (R x - R y)‖ ≤ (ML : ℝ) * ((KR : ℝ) * dist x y ^ (α : ℝ)) :=
    ((L x).opNorm_comp_le _).trans (mul_le_mul (hML x hx)
      (by simpa [dist_eq_norm] using hR.dist_le hx hy) (norm_nonneg _) ML.coe_nonneg)
  have h2 : ‖(L x - L y).comp (R y)‖ ≤ ((KL : ℝ) * dist x y ^ (α : ℝ)) * (MR : ℝ) :=
    ((L x - L y).opNorm_comp_le _).trans (mul_le_mul
      (by simpa [dist_eq_norm] using hL.dist_le hx hy) (hMR y hy) (norm_nonneg _) (by positivity))
  calc ‖(L x).comp (R x - R y) + (L x - L y).comp (R y)‖
      ≤ ‖(L x).comp (R x - R y)‖ + ‖(L x - L y).comp (R y)‖ := norm_add_le _ _
    _ ≤ (ML : ℝ) * ((KR : ℝ) * dist x y ^ (α : ℝ)) +
          ((KL : ℝ) * dist x y ^ (α : ℝ)) * (MR : ℝ) := add_le_add h1 h2
    _ = ((ML * KR + KL * MR : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        push_cast; ring

/-- **Interior `C³` bootstrap for `C¹` distributional solutions of semilinear elliptic equations.**
Let `n ≥ 1`, `Ω ⊆ ℝⁿ` open, `S ⊆ ℝⁿ × ℝ × ℝⁿ` open, `G ∈ C²(S, ℝ)`, and `u ∈ C¹(Ω)` satisfy
`(x, u(x), ∇u(x)) ∈ S` on `Ω` and the distributional PDE `∫ Δφ · u = -∫ φ · G(x, u(x), ∇u(x))`
for all `φ ∈ 𝓓(Ω, ℝ)`. Then `u ∈ C³(Ω)` and `-Δu(x) = G(x, u(x), ∇u(x))` everywhere on `Ω`. -/
theorem exists_contDiff_three_of_distributional_laplacian_semilinear {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {G : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ContDiffOn ℝ 2 G S) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 u Ω)
    (hmap : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), (x, u x, ∇ u x) ∈ S)
    (hu_eq : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * G (x, u x, ∇ u x)) :
    ContDiffOn ℝ 3 u Ω ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -Δ u x = G (x, u x, ∇ u x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let A := E × ℝ × E
  let Φ : E → A := fun x ↦ (x, u x, ∇ u x)
  let F : E → ℝ := fun x ↦ G (Φ x)
  have hgrad_cont : ContinuousOn (∇ u) Ω :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hu_c1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  have hΦ_cont : ContinuousOn Φ Ω :=
    continuousOn_id.prodMk (hu_c1.continuousOn.prodMk hgrad_cont)
  have hloc : ∀ x₀ ∈ (Ω : Set E), ∃ r > 0, ball x₀ r ⊆ Ω ∧ ContDiffOn ℝ 3 u (ball x₀ r) ∧
      ∀ x ∈ ball x₀ r, -Δ u x = F x := by
    intro x₀ hx₀
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
    let r : ℝ := R / 3
    have hr : 0 < r := by positivity
    have h2r_Ω : closedBall x₀ (2 * r) ⊆ Ω :=
      (closedBall_subset_ball (by dsimp [r]; linarith)).trans hRΩ
    let B₂ : Opens E := ⟨ball x₀ (2 * r), isOpen_ball⟩
    let B₁ : Opens E := ⟨ball x₀ r, isOpen_ball⟩
    have hB₂_Ω : B₂ ≤ Ω := ball_subset_closedBall.trans h2r_Ω
    have hB₁_Ω : B₁ ≤ Ω := (ball_subset_ball (by linarith)).trans hB₂_Ω
    have hF_cont : ContinuousOn F (closedBall x₀ (2 * r)) :=
      hG.continuousOn.comp (hΦ_cont.mono h2r_Ω) fun x hx ↦ hmap x (h2r_Ω hx)
    obtain ⟨MF, hMF⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn hF_cont
    obtain ⟨Mu, hMu⟩ :=
      (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn (hu_c1.continuousOn.mono h2r_Ω)
    obtain ⟨C, α, _, hα0, hα1, hmain⟩ :=
      exists_c1r_of_distributional_laplacian_ball hn x₀ hr (by linarith : r < 2 * r)
    have hres := hmain (hu_c1.continuousOn.mono hB₂_Ω)
      ((hF_cont.mono ball_subset_closedBall).locallyIntegrableOn isOpen_ball.measurableSet)
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using hMu x (ball_subset_closedBall hx))
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using hMF x (ball_subset_closedBall hx))
      fun φ ↦ hu_eq (extendTest hB₂_Ω φ)
    have hgrad_hol_B1 : HolderOnWith (C * (Mu + MF)).toNNReal α (∇ u) (closedBall x₀ r) :=
      (InnerProductSpace.toDual ℝ E).symm.isometry.comp_holderOnWith hres.2.1
    have hΦ_hol_B1 : ∀ x ∈ (B₁ : Set E), ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α Φ T := by
      intro x hx
      obtain ⟨T₁, hT₁, K₁, hKT₁⟩ :=
        local_holder_of_c1 isOpen_univ (contDiffOn_id (n := 1)) hα1.le x (mem_univ x)
      obtain ⟨T₂, hT₂, K₂, hKT₂⟩ := local_holder_of_c1 Ω.isOpen hu_c1 hα1.le x (hB₁_Ω hx)
      refine ⟨T₁ ∩ T₂ ∩ closedBall x₀ r,
        Filter.inter_mem (Filter.inter_mem hT₁ hT₂) (closedBall_mem_nhds_of_mem hx),
        max K₁ (max K₂ (C * (Mu + MF)).toNNReal),
        HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
      have hd_prod : dist (Φ y) (Φ z) =
          max (dist y z) (max (dist (u y) (u z)) (dist (∇ u y) (∇ u z))) := rfl
      rw [hd_prod]
      refine max_le ?_ (max_le ?_ ?_)
      · exact (hKT₁.dist_le hy.1.1 hz.1.1).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast le_max_left K₁ _) (by positivity))
      · exact (hKT₂.dist_le hy.1.2 hz.1.2).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (le_max_left K₂ _).trans (le_max_right K₁ _)) (by positivity))
      · exact (hgrad_hol_B1.dist_le hy.2 hz.2).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (le_max_right K₂ _).trans (le_max_right K₁ _)) (by positivity))
    have hF_hol_B1 : ∀ x ∈ (B₁ : Set E), ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α F T :=
      local_holder_comp_c1 isOpen_ball hS (hG.of_le one_le_two)
        (fun x hx ↦ hmap x (hB₁_Ω hx)) hΦ_hol_B1 (hΦ_cont.mono hB₁_Ω)
    obtain ⟨hu_c2_B1, -⟩ := exists_contDiff_two_of_distributional_laplacian_holder hn hα0 hα1
      (hu_c1.continuousOn.mono hB₁_Ω) hF_hol_B1 fun φ ↦ hu_eq (extendTest hB₁_Ω φ)
    have hgrad_c1_B1 : ContDiffOn ℝ 1 (∇ u) B₁ :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
        (hu_c2_B1.fderiv_of_isOpen isOpen_ball (m := 1) le_rfl)
    have hΦ_c1_B1 : ContDiffOn ℝ 1 Φ B₁ :=
      contDiffOn_id.prodMk ((hu_c1.mono hB₁_Ω).prodMk hgrad_c1_B1)
    have hF_c1_B1 : ContDiffOn ℝ 1 F B₁ :=
      (hG.of_le one_le_two).comp hΦ_c1_B1 fun x hx ↦ hmap x (hB₁_Ω hx)
    obtain ⟨-, -, hD2_hol_ball⟩ :=
      exists_contDiff_two_and_holder_hessian_of_distributional_laplacian_c1 hn
        (hu_c1.continuousOn.mono hB₁_Ω) hF_c1_B1 fun φ ↦ hu_eq (extendTest hB₁_Ω φ)
    let B₀ : Opens E := ⟨ball x₀ (r / 2), isOpen_ball⟩
    have hB₀_B₁ : closedBall x₀ (r / 2) ⊆ B₁ := closedBall_subset_ball (half_lt_self hr)
    have hB₀_B₁_open : B₀ ≤ B₁ := ball_subset_closedBall.trans hB₀_B₁
    obtain ⟨K₂, α₂, hα₂0, hα₂1, hD2_hol⟩ :=
      hD2_hol_ball x₀ (r := r / 2) (R := 3 * r / 4) (by positivity) (by linarith)
        (closedBall_subset_ball (by linarith))
    have hDgrad_hol : HolderOnWith K₂ α₂ (fderiv ℝ (∇ u)) (closedBall x₀ (r / 2)) := by
      let dualSymm : (E →L[ℝ] ℝ) →L[ℝ] E :=
        (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
      have hT_eq : ∀ x ∈ closedBall x₀ (r / 2),
          fderiv ℝ (∇ u) x = dualSymm.comp (fderiv ℝ (fderiv ℝ u) x) := fun x hx ↦ by
        have hxB₁ : x ∈ B₁ := hB₀_B₁ hx
        have h1 : HasFDerivAt (∇ u) (dualSymm.comp (fderiv ℝ (fderiv ℝ u) x)) x :=
          (InnerProductSpace.toDual ℝ E).symm.hasFDerivAt.comp x
            (((hu_c2_B1.fderiv_of_isOpen isOpen_ball (m := 1) le_rfl).differentiableOn
              one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hxB₁)).hasFDerivAt
        exact h1.fderiv
      have hT_norm : ‖dualSymm‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
          change ‖(InnerProductSpace.toDual ℝ E).symm L‖ ≤ 1 * ‖L‖
          rw [(InnerProductSpace.toDual ℝ E).symm.norm_map L, one_mul]
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      rw [hT_eq x hx, hT_eq y hy, dist_eq_norm]
      have hsub : dualSymm.comp (fderiv ℝ (fderiv ℝ u) x) -
          dualSymm.comp (fderiv ℝ (fderiv ℝ u) y) =
          dualSymm.comp (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) := by
        ext v; simp [ContinuousLinearMap.comp_apply]
      rw [hsub]
      calc ‖dualSymm.comp (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)‖
          ≤ ‖dualSymm‖ * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ :=
            dualSymm.opNorm_comp_le _
        _ ≤ 1 * ((K₂ : ℝ) * dist x y ^ (α₂ : ℝ)) :=
            mul_le_mul hT_norm (by simpa [dist_eq_norm] using hD2_hol.dist_le hx hy)
              (norm_nonneg _) zero_le_one
        _ = (K₂ : ℝ) * dist x y ^ (α₂ : ℝ) := one_mul _
    have hDΦ_hol : ∀ x ∈ (B₀ : Set E), ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α₂ (fderiv ℝ Φ) T := by
      intro x hx
      have hfd_Φ : ∀ y ∈ B₁, fderiv ℝ Φ y =
          (ContinuousLinearMap.id ℝ E).prod
            ((fderiv ℝ u y).prod (fderiv ℝ (∇ u) y)) := fun y hy ↦ by
        have h1 : HasFDerivAt Φ
            ((ContinuousLinearMap.id ℝ E).prod ((fderiv ℝ u y).prod (fderiv ℝ (∇ u) y))) y :=
          (hasFDerivAt_id y).prodMk (((hu_c1.mono hB₁_Ω).differentiableOn one_ne_zero
            |>.differentiableAt (isOpen_ball.mem_nhds hy)).hasFDerivAt.prodMk
            ((hgrad_c1_B1.differentiableOn one_ne_zero).differentiableAt
              (isOpen_ball.mem_nhds hy)).hasFDerivAt)
        exact h1.fderiv
      obtain ⟨T₂, hT₂, K_u, hKu⟩ :=
        local_holder_of_c1 isOpen_ball
          (hu_c2_B1.fderiv_of_isOpen isOpen_ball (m := 1) le_rfl) hα₂1.le x (hB₀_B₁_open hx)
      refine ⟨T₂ ∩ closedBall x₀ (r / 2), Filter.inter_mem hT₂ (closedBall_mem_nhds_of_mem hx),
        max K_u K₂, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
      rw [hfd_Φ y (hB₀_B₁ hy.2), hfd_Φ z (hB₀_B₁ hz.2), dist_eq_norm]
      have hsub : (ContinuousLinearMap.id ℝ E).prod ((fderiv ℝ u y).prod (fderiv ℝ (∇ u) y)) -
          (ContinuousLinearMap.id ℝ E).prod ((fderiv ℝ u z).prod (fderiv ℝ (∇ u) z)) =
          (0 : E →L[ℝ] E).prod ((fderiv ℝ u y - fderiv ℝ u z).prod
            (fderiv ℝ (∇ u) y - fderiv ℝ (∇ u) z)) := by
        ext v <;> simp
      rw [hsub]
      have hnorm : ‖(0 : E →L[ℝ] E).prod ((fderiv ℝ u y - fderiv ℝ u z).prod
            (fderiv ℝ (∇ u) y - fderiv ℝ (∇ u) z))‖ ≤
          max ‖fderiv ℝ u y - fderiv ℝ u z‖ ‖fderiv ℝ (∇ u) y - fderiv ℝ (∇ u) z‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [ContinuousLinearMap.prod_apply, zero_apply, Prod.norm_def, norm_zero]
        refine max_le (by positivity) (max_le ?_ ?_)
        · exact (ContinuousLinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        · exact (ContinuousLinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      refine hnorm.trans (max_le ?_ ?_)
      · have h1 : ‖fderiv ℝ u y - fderiv ℝ u z‖ ≤ (K_u : ℝ) * dist y z ^ (α₂ : ℝ) := by
          simpa [dist_eq_norm] using hKu.dist_le hy.1 hz.1
        exact h1.trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K_u K₂) (by positivity))
      · have h2 : ‖fderiv ℝ (∇ u) y - fderiv ℝ (∇ u) z‖ ≤ (K₂ : ℝ) * dist y z ^ (α₂ : ℝ) := by
          simpa [dist_eq_norm] using hDgrad_hol.dist_le hy.2 hz.2
        exact h2.trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right K_u K₂) (by positivity))
    have hDG_hol : ∀ x ∈ (B₀ : Set E),
        ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α₂ (fun y ↦ fderiv ℝ G (Φ y)) T :=
      local_holder_comp_c1 isOpen_ball hS (hG.fderiv_of_isOpen hS (m := 1) le_rfl)
        (fun x hx ↦ hmap x (hB₁_Ω (hB₀_B₁_open hx)))
        (fun x hx ↦ local_holder_of_c1 isOpen_ball (hΦ_c1_B1.mono hB₀_B₁_open) hα₂1.le x hx)
        ((hΦ_cont.mono hB₁_Ω).mono hB₀_B₁_open)
    have hDF_hol_B0 : ∀ x ∈ (B₀ : Set E),
        ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α₂ (fderiv ℝ F) T := by
      intro x hx
      obtain ⟨T₁, hT₁, K₁, hKT₁⟩ := hDG_hol x hx
      obtain ⟨T₂, hT₂, K₂, hKT₂⟩ := hDΦ_hol x hx
      obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1
        (Filter.inter_mem (isOpen_ball.mem_nhds hx) (Filter.inter_mem hT₁ hT₂))
      have hcδ : closedBall x (δ / 2) ⊆ (B₀ : Set E) ∩ (T₁ ∩ T₂) :=
        (closedBall_subset_ball (half_lt_self hδ)).trans hδsub
      have hcδ_B1 : closedBall x (δ / 2) ⊆ B₁ :=
        hcδ.trans (inter_subset_left.trans hB₀_B₁_open)
      have hDG_cont : ContinuousOn (fun y ↦ fderiv ℝ G (Φ y)) (closedBall x (δ / 2)) :=
        ((hG.continuousOn_fderiv_of_isOpen hS one_le_two).comp (hΦ_cont.mono hB₁_Ω)
          fun y hy ↦ hmap y (hB₁_Ω hy)).mono hcδ_B1
      have hDΦ_cont : ContinuousOn (fderiv ℝ Φ) (closedBall x (δ / 2)) :=
        (hΦ_c1_B1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hcδ_B1
      obtain ⟨ML, hML⟩ := (isCompact_closedBall x (δ / 2)).exists_bound_of_continuousOn hDG_cont
      obtain ⟨MR, hMR⟩ := (isCompact_closedBall x (δ / 2)).exists_bound_of_continuousOn hDΦ_cont
      have hML_nn : 0 ≤ ML := (norm_nonneg _).trans (hML x (mem_closedBall_self (by positivity)))
      have hMR_nn : 0 ≤ MR := (norm_nonneg _).trans (hMR x (mem_closedBall_self (by positivity)))
      have hDF_eq : EqOn (fderiv ℝ F) (fun y ↦ (fderiv ℝ G (Φ y)).comp (fderiv ℝ Φ y))
          (closedBall x (δ / 2)) := fun y hy ↦ by
        have hyB₁ : y ∈ B₁ := hcδ_B1 hy
        have h1 : HasFDerivAt F ((fderiv ℝ G (Φ y)).comp (fderiv ℝ Φ y)) y :=
          ((hG.differentiableOn (by norm_num)).differentiableAt
            (hS.mem_nhds (hmap y (hB₁_Ω hyB₁)))).hasFDerivAt.comp y
            ((hΦ_c1_B1.differentiableOn one_ne_zero).differentiableAt
              (isOpen_ball.mem_nhds hyB₁)).hasFDerivAt
        exact h1.fderiv
      have hcomp := holder_clm_comp
        (hKT₁.mono (hcδ.trans (inter_subset_right.trans inter_subset_left)))
        (hKT₂.mono (hcδ.trans (inter_subset_right.trans inter_subset_right)))
        (fun y hy ↦ (hML y hy).trans_eq (Real.coe_toNNReal ML hML_nn).symm)
        (fun y hy ↦ (hMR y hy).trans_eq (Real.coe_toNNReal MR hMR_nn).symm)
      refine ⟨closedBall x (δ / 2), closedBall_mem_nhds x (half_pos hδ),
        ML.toNNReal * K₂ + K₁ * MR.toNNReal, fun y hy z hz ↦ ?_⟩
      rw [hDF_eq hy, hDF_eq hz]
      exact hcomp y hy z hz
    have hB₀_Ω : B₀ ≤ Ω := hB₀_B₁_open.trans hB₁_Ω
    obtain ⟨hu_c3_B0, hu_pde_B0⟩ :=
      exists_contDiff_three_of_distributional_laplacian_c1_holder hn hα₂0 hα₂1
        (hu_c1.continuousOn.mono hB₀_Ω) (hF_c1_B1.mono hB₀_B₁_open) hDF_hol_B0
        fun φ ↦ hu_eq (extendTest hB₀_Ω φ)
    exact ⟨r / 2, by positivity, hB₀_Ω, hu_c3_B0, hu_pde_B0⟩
  choose r hr hrΩ hrc3 hrpde using hloc
  refine ⟨contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine ⟨ball x (r x hx), isOpen_ball, mem_ball_self (hr x hx), ?_⟩
    exact (hrc3 x hx).mono inter_subset_right
  · exact hrpde x hx x (mem_ball_self (hr x hx))

/-- **Interior `C³` bootstrap for `C¹` energy solutions of semilinear elliptic equations.** -/
theorem exists_contDiff_three_of_energy_laplacian_semilinear {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {G : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ContDiffOn ℝ 2 G S) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 u Ω)
    (hmap : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), (x, u x, ∇ u x) ∈ S)
    (hu_weak : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, ⟪∇ u x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∫ x, G (x, u x, ∇ u x) * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) :
    ContDiffOn ℝ 3 u Ω ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), -Δ u x = G (x, u x, ∇ u x) :=
  exists_contDiff_three_of_distributional_laplacian_semilinear hn hS hG hu_c1 hmap
    (energy_to_distributional hu_c1 hu_weak)

end SemilinearBootstrap

end EllipticPDE
