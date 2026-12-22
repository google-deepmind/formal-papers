module

public import PaperLib.Analysis.NormedSpace.MazurIntersection.Properties
public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space

import PaperLib.Analysis.NormedSpace.MazurIntersection.ModulusConvexity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Analysis.Convex.Uniform.Modulus
import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# Slice, Duality, and Convex-Dual Characterizations of MIP, UMIP, and H-MIP

This module establishes the classical dual-slice, duality-continuity, and concrete-space
characterizations of the Mazur intersection property (MIP), uniform MIP (UMIP), and hyperplane MIP
(H-MIP):

* `NormedSpace.hasMazurIntersectionProperty_iff_forall_isWeakStarSemidentingPoint`: Chen–Lin
  characterization of MIP via weak-star semidenting points of the dual closed unit ball.
* `NormedSpace.hasUniformMazurIntersectionProperty_iff_isUniformlyWeakStarSemidenting`:
  Bandyopadhyay–Ganesh–Gothwal characterization of UMIP via uniform weak-star semidenting.
* `NormedSpace.hasHyperplaneMazurIntersectionProperty_iff_forall_isWeakStarDentingPoint`:
  Chen–Lin characterization of H-MIP via weak-star denting points of the dual closed unit ball.
* `NormedSpace.isUniformlyQuasicontinuousDuality_of_hasUniformMazurIntersectionProperty`,
  `NormedSpace.hasUniformMazurIntersectionProperty_of_isUniformlyQuasicontinuousDuality`, and
  `NormedSpace.hasUniformMazurIntersectionProperty_iff_isUniformlyQuasicontinuousDuality`:
  uniformly quasicontinuous duality selection characterization of UMIP on real normed spaces
  (with the converse implication proved via the Banach completion).
* `NormedSpace.HasUniformMazurIntersectionProperty.of_uniformConvexSpace_strongDual` and
  `NormedSpace.not_hasMazurIntersectionProperty_pi_fin_two`: positive witness for spaces with
  uniformly convex dual and negative witness `(Fin 2 → ℝ)` with the supremum norm.

## References

* Deepak Gothwal, *More on the (Uniform) Mazur Intersection Property*, arXiv:2404.11970 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set Bornology

namespace NormedSpace

/-! ### Private Geometry Helpers -/

private lemma norm_le_and_apply_ge_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StrongDual ℝ E) (η : ℝ) :
    {y : E | ‖y‖ ≤ 1 ∧ η ≤ f y} = closedBall 0 1 ∩ f.toLinearMap ⁻¹' Ici η := by
  ext y; simp

private lemma isClosed_norm_le_and_apply_ge {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : StrongDual ℝ E) (η : ℝ) :
    IsClosed {y : E | ‖y‖ ≤ 1 ∧ η ≤ f y} := by
  rw [norm_le_and_apply_ge_eq]
  exact isClosed_closedBall.inter (isClosed_Ici.preimage f.continuous)

private lemma isBounded_norm_le_and_apply_ge {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : StrongDual ℝ E) (η : ℝ) :
    IsBounded {y : E | ‖y‖ ≤ 1 ∧ η ≤ f y} :=
  isBounded_closedBall.subset fun _ hy ↦ mem_closedBall_zero_iff.mpr hy.1

private lemma convex_norm_le_and_apply_ge {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : StrongDual ℝ E) (η : ℝ) :
    Convex ℝ {y : E | ‖y‖ ≤ 1 ∧ η ≤ f y} := by
  rw [norm_le_and_apply_ge_eq]
  exact (convex_closedBall 0 1).inter ((convex_Ici η).linear_preimage f.toLinearMap)

private lemma exists_strongDual_norm_eq_one_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} (hDne : D.Nonempty) (hDcv : Convex ℝ D) {r : ℝ} (hr : 0 < r)
    (hDr : ∀ z ∈ D, r ≤ ‖z‖) :
    ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ ∀ z ∈ D, r ≤ f z := by
  have hdisj : Disjoint (ball (0 : E) r) D :=
    disjoint_left.mpr fun z hz hzD ↦ not_le_of_gt (mem_ball_zero_iff.mp hz) (hDr z hzD)
  obtain ⟨f₀, u, hf₀ball, hf₀D⟩ :=
    geometric_hahn_banach_open (convex_ball 0 r) isOpen_ball hDcv hdisj
  have hu_pos : 0 < u := by simpa using hf₀ball 0 (mem_ball_self hr)
  obtain ⟨z₀, hz₀⟩ := hDne
  have hf₀ne : f₀ ≠ 0 := fun h0 ↦ by
    have := hf₀D z₀ hz₀
    simp only [h0, zero_apply] at this
    linarith
  have hf₀_pos : 0 < ‖f₀‖ := lt_of_le_of_ne (norm_nonneg _) fun h ↦ hf₀ne <| by
    ext z; simpa [← h] using f₀.le_opNorm z
  have hru : r * ‖f₀‖ ≤ u := by
    by_contra! hlt
    set s : ℝ := (u / ‖f₀‖ + r) / 2
    have hlt_div : u / ‖f₀‖ < r := (div_lt_iff₀ hf₀_pos).mpr hlt
    have hs_lt : s < r := by dsimp [s]; linarith
    have hle := (StrongDual.re_apply_add_mul_norm_le_iff (f := f₀) (x := 0) (by positivity)).mpr
      fun y hy ↦ (hf₀ball y (closedBall_subset_ball hs_lt hy)).le
    simp only [map_zero, zero_add] at hle
    have hlt2 : u < s * ‖f₀‖ := (div_lt_iff₀ hf₀_pos).mp (by dsimp [s]; linarith)
    linarith
  refine ⟨‖f₀‖⁻¹ • f₀, ?_, fun z hz ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf₀_pos.le), inv_mul_cancel₀ hf₀_pos.ne']
  · simp only [smul_apply, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hf₀_pos]
    exact hru.trans (hf₀D z hz)

private lemma subset_closedBall_sub_of_add_closedBall_subset {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {c : E} {s R : ℝ}
    (hs : 0 ≤ s) (hsR : s ≤ R)
    (hD : ∀ y ∈ C, ∀ w : E, ‖w‖ ≤ s → y + w ∈ closedBall c R) :
    C ⊆ closedBall c (R - s) := by
  intro y hy
  rw [mem_closedBall, dist_eq_norm]
  set u : E := y - c
  by_cases hu : ‖u‖ = 0
  · rw [hu]; linarith
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    set w : E := (s / ‖u‖) • u
    have hw_norm : ‖w‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
    have hmem := hD y hy w hw_norm.le
    rw [mem_closedBall, dist_eq_norm] at hmem
    have heq : y + w - c = (1 + s / ‖u‖) • u := by dsimp [w, u]; module
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)] at hmem
    have hmul : (1 + s / ‖u‖) * ‖u‖ = ‖u‖ + s := by field_simp [hu_pos.ne']
    linarith

private lemma weakStarUnitBallSlice_subset_ball_of_unitBallSlice_subset_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 3)
    {x₀ : E} {r₀ α : ℝ} (hr₀ : 0 < r₀) (hx₀r : r₀ < ‖x₀‖)
    (hsub : unitBallSlice E f η ⊆ closedBall x₀ r₀)
    (hαr : r₀ / ‖x₀‖ ≤ α) (hαη : 1 - η ≤ α) :
    weakStarUnitBallSlice E (‖x₀‖⁻¹ • x₀) α ⊆ ball f (3 * η) := by
  intro g hg
  rw [mem_weakStarUnitBallSlice_iff] at hg
  have hx₀_pos : 0 < ‖x₀‖ := hr₀.trans hx₀r
  have hx_norm : ‖‖x₀‖⁻¹ • x₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_pos.le), inv_mul_cancel₀ hx₀_pos.ne']
  have hg_gt : 1 - η < ‖g‖ := by
    have h2 : g (‖x₀‖⁻¹ • x₀) ≤ ‖g‖ :=
      (le_abs_self _).trans ((g.le_opNorm _).trans_eq (by rw [hx_norm, mul_one]))
    linarith [hg.2]
  have hgpos : 0 < ‖g‖ := by linarith
  set g₁ : StrongDual ℝ E := ‖g‖⁻¹ • g
  have hg₁_norm : ‖g₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgpos.le), inv_mul_cancel₀ hgpos.ne']
  have hgx₀ : r₀ < g x₀ := by
    have h1 : r₀ / ‖x₀‖ < g (‖x₀‖⁻¹ • x₀) := hαr.trans_lt hg.2
    rw [map_smul, smul_eq_mul, inv_mul_eq_div] at h1
    simpa [div_mul_cancel₀ _ hx₀_pos.ne'] using mul_lt_mul_of_pos_right h1 hx₀_pos
  have hfg₁ : ‖f - g₁‖ ≤ 2 * η := by
    refine StrongDual.norm_sub_le_two_mul_of_unitBallSlice_subset hf hg₁_norm hη0.le fun w hw ↦ ?_
    have hw_ball : ‖x₀ - w‖ ≤ r₀ := by
      simpa [mem_closedBall, dist_comm, dist_eq_norm] using hsub hw
    have hgw_pos : 0 < g w := by
      have hdiff : g x₀ - g w ≤ r₀ := by
        calc g x₀ - g w = g (x₀ - w) := (map_sub g x₀ w).symm
          _ ≤ |g (x₀ - w)| := le_abs_self _
          _ ≤ ‖g‖ * ‖x₀ - w‖ := g.le_opNorm _
          _ ≤ 1 * r₀ := mul_le_mul hg.1 hw_ball (norm_nonneg _) zero_le_one
          _ = r₀ := one_mul r₀
      linarith
    simp only [g₁, smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hgpos) hgw_pos
  have hgg₁ : ‖g₁ - g‖ < η := by
    have heq : g₁ - g = (1 - ‖g‖) • g₁ := by
      ext z; simp only [g₁, sub_apply, smul_apply, smul_eq_mul]; field_simp [hgpos.ne']
    rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [hg.1]), hg₁_norm, mul_one]
    linarith
  rw [mem_ball, dist_eq_norm, norm_sub_rev]
  calc ‖f - g‖ = ‖(f - g₁) + (g₁ - g)‖ := by congr 1; abel
    _ ≤ ‖f - g₁‖ + ‖g₁ - g‖ := norm_add_le _ _
    _ < 2 * η + η := add_lt_add_of_le_of_lt hfg₁ hgg₁
    _ = 3 * η := by ring

/-! ### Main Characterization Theorems -/

section Characterizations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Chen–Lin characterization of MIP**: `E` has the Mazur intersection property if and only if
every unit functional `f ∈ S(E*)` is a weak-star semidenting point of the dual unit ball. -/
theorem hasMazurIntersectionProperty_iff_forall_isWeakStarSemidentingPoint :
    HasMazurIntersectionProperty E ↔
      ∀ f : StrongDual ℝ E, ‖f‖ = 1 → IsWeakStarSemidentingPoint f := by
  rw [hasMazurIntersectionProperty_def]
  constructor
  · intro hMIP f hf
    rw [isWeakStarSemidentingPoint_def]
    refine ⟨hf, fun ε hε ↦ ?_⟩
    set η : ℝ := min (1 / 3) (ε / 4)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_third : η ≤ 1 / 3 := min_le_left _ _
    let C : Set E := {y : E | ‖y‖ ≤ 1 ∧ η ≤ f y}
    obtain ⟨y₀, hy₀⟩ := unitBallSlice_nonempty hf (by linarith : η < 1)
    rw [mem_unitBallSlice_iff] at hy₀
    have h0nC : (0 : E) ∉ C := fun h0 ↦ by have := h0.2; rw [map_zero] at this; linarith
    obtain ⟨x₀, r₀, hr₀, hCB, h0nB⟩ := hMIP C ⟨y₀, hy₀.1, hy₀.2.le⟩
      (isClosed_norm_le_and_apply_ge f η) (isBounded_norm_le_and_apply_ge f η)
      (convex_norm_le_and_apply_ge f η) 0 h0nC
    have hx₀r : r₀ < ‖x₀‖ := lt_of_not_ge (by simpa [mem_closedBall, dist_zero_left] using h0nB)
    have hx₀_pos : 0 < ‖x₀‖ := hr₀.trans hx₀r
    refine ⟨‖x₀‖⁻¹ • x₀, max (r₀ / ‖x₀‖) (1 - η), ?_,
      lt_of_lt_of_le (div_pos hr₀ hx₀_pos) (le_max_left _ _),
      max_lt ((div_lt_one hx₀_pos).mpr hx₀r) (by linarith), ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_pos.le), inv_mul_cancel₀ hx₀_pos.ne']
    · exact (weakStarUnitBallSlice_subset_ball_of_unitBallSlice_subset_closedBall hf hη_pos
        hη_third hr₀ hx₀r (fun _ hw ↦ hCB ⟨(mem_unitBallSlice_iff.mp hw).1,
          (mem_unitBallSlice_iff.mp hw).2.le⟩) (le_max_left _ _)
        (le_max_right _ _)).trans (ball_subset_ball (by linarith [min_le_right (1 / 3) (ε / 4)]))
  · intro hsemi C ⟨y₀, hy₀⟩ hcl hbd hcv p hpC
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl p hpC
    let D : Set E := (fun y ↦ -p + y) '' C
    have hDne : D.Nonempty := ⟨-p + y₀, y₀, hy₀, rfl⟩
    have hDr : ∀ z ∈ D, δ ≤ ‖z‖ := by
      rintro z ⟨y, hy, rfl⟩
      by_contra! hlt
      exact hball
        (by rw [mem_ball', dist_eq_norm, show p - y = -(-p + y) by abel, norm_neg]; exact hlt) hy
    obtain ⟨f, hf1, hfD⟩ := exists_strongDual_norm_eq_one_le hDne (hcv.translate (-p)) hδ hDr
    obtain ⟨R, hR⟩ := hbd.exists_norm_le
    set M' : ℝ := max δ (‖p‖ + R)
    have hDM' : ∀ z ∈ D, ‖z‖ ≤ M' := by
      rintro z ⟨y, hy, rfl⟩
      exact ((norm_add_le (-p) y).trans
        (by rw [norm_neg]; exact add_le_add le_rfl (hR y hy))).trans (le_max_right _ _)
    have hM'pos : 0 < M' := lt_of_lt_of_le hδ (le_max_left _ _)
    have hsemif := hsemi f hf1
    rw [isWeakStarSemidentingPoint_def] at hsemif
    obtain ⟨x, α, hx1, hα0, hα1, hslice_ball⟩ := hsemif.2 (δ / (M' + 1)) (by positivity)
    have hslice : ∀ g ∈ weakStarUnitBallSlice E x α, ∀ z ∈ D, 0 ≤ g z := by
      intro g hg z hz
      have hgf : ‖g - f‖ < δ / (M' + 1) := mem_ball_iff_norm.mp (hslice_ball hg)
      have hdiff : |f z - g z| ≤ (δ / (M' + 1)) * M' := by
        calc |f z - g z| = |(f - g) z| := by rw [sub_apply]
          _ ≤ ‖f - g‖ * ‖z‖ := (f - g).le_opNorm z
          _ = ‖g - f‖ * ‖z‖ := by rw [norm_sub_rev]
          _ ≤ (δ / (M' + 1)) * M' := mul_le_mul hgf.le (hDM' z hz) (norm_nonneg _) (by positivity)
      have hlt : (δ / (M' + 1)) * M' < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
      linarith [(abs_le.mp hdiff).2, hfD z hz]
    have hD_enc := subset_closedBall_of_weakStarUnitBallSlice_subset hx1 hα0.le hα1 hδ
      (fun z hz ↦ ⟨hDr z hz, hDM' z hz⟩) hslice
    set lam : ℝ := M' / (1 - α)
    set d : ℝ := δ * (1 - α) / (1 + α)
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hd_pos : 0 < d := by positivity
    have hr₀_pos : 0 < lam - d := by
      have hd_lt : d < M' := by
        have hfrac : (1 - α) / (1 + α) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        calc d = δ * ((1 - α) / (1 + α)) := by ring
          _ ≤ M' * ((1 - α) / (1 + α)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ < M' * 1 := mul_lt_mul_of_pos_left hfrac hM'pos
          _ = M' := mul_one M'
      have hM_lt_lam : M' < lam := (lt_div_iff₀ h1α).mpr (by nlinarith)
      linarith
    refine ⟨p + lam • x, lam - d, hr₀_pos, fun y hy ↦ ?_, fun hpB ↦ ?_⟩
    · simpa [mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm, add_assoc] using
        hD_enc ⟨y, hy, rfl⟩
    · rw [mem_closedBall, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (div_nonneg hM'pos.le h1α.le), hx1, mul_one] at hpB
      linarith

/-- **Bandyopadhyay–Ganesh–Gothwal characterization of UMIP**: `E` has the uniform Mazur
intersection property if and only if the dual unit ball is uniformly weak-star semidenting. -/
theorem hasUniformMazurIntersectionProperty_iff_isUniformlyWeakStarSemidenting :
    HasUniformMazurIntersectionProperty E ↔ IsUniformlyWeakStarSemidenting E := by
  rw [hasUniformMazurIntersectionProperty_def, isUniformlyWeakStarSemidenting_def]
  constructor
  · intro hUMIP ε hε
    set η : ℝ := min (1 / 3) (ε / 4)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_third : η ≤ 1 / 3 := min_le_left _ _
    obtain ⟨K, hK, hU⟩ := hUMIP η hη_pos
    refine ⟨max (K / (K + η / 2)) (1 - η),
      lt_of_lt_of_le (div_pos hK (by positivity)) (le_max_left _ _),
      max_lt ((div_lt_one (by positivity)).mpr (by linarith)) (by linarith), fun f hf ↦ ?_⟩
    let C : Set E := {y : E | ‖y‖ ≤ 1 ∧ η ≤ f y}
    obtain ⟨y₀, hy₀⟩ := unitBallSlice_nonempty hf (by linarith : η < 1)
    rw [mem_unitBallSlice_iff] at hy₀
    have hdiam : diam C < 1 / η := by
      have hd2 : diam C ≤ 2 := by
        have := diam_le_of_subset_closedBall zero_le_one
          (fun _ hy ↦ mem_closedBall_zero_iff.mpr hy.1 : C ⊆ closedBall (0 : E) 1)
        linarith
      have h3 : 3 ≤ 1 / η := (le_div_iff₀ hη_pos).mpr (by linarith)
      linarith
    have hdist : ∀ y ∈ C, η ≤ dist 0 y := fun y hy ↦ by
      rw [dist_zero_left]
      exact hy.2.trans ((le_abs_self _).trans ((f.le_opNorm y).trans_eq (by rw [hf, one_mul])))
    obtain ⟨x₀, r₀, hr₀, hr₀K, hCB, hBdist⟩ := hU C ⟨y₀, hy₀.1, hy₀.2.le⟩
      (isClosed_norm_le_and_apply_ge f η) (isBounded_norm_le_and_apply_ge f η)
      (convex_norm_le_and_apply_ge f η) hdiam 0 hdist
    have h0nB : (0 : E) ∉ closedBall x₀ r₀ := fun h0 ↦ by
      have := hBdist 0 h0; rw [dist_self] at this; linarith
    have hx₀r : r₀ < ‖x₀‖ := lt_of_not_ge (by simpa [mem_closedBall, dist_zero_left] using h0nB)
    have hx₀_pos : 0 < ‖x₀‖ := hr₀.trans hx₀r
    have hgap : r₀ + η / 2 ≤ ‖x₀‖ := by
      set y : E := (1 - r₀ / ‖x₀‖) • x₀
      have hy_mem : y ∈ closedBall x₀ r₀ := by
        rw [mem_closedBall, dist_eq_norm, show y - x₀ = -(r₀ / ‖x₀‖) • x₀ by dsimp [y]; module,
          norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hr₀.le hx₀_pos.le),
          div_mul_cancel₀ _ hx₀_pos.ne']
      have hynorm := hBdist y hy_mem
      rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hx₀_pos).mpr
        hx₀r.le)), sub_mul, div_mul_cancel₀ _ hx₀_pos.ne'] at hynorm
      linarith
    have hr₀_ratio : r₀ / ‖x₀‖ ≤ K / (K + η / 2) := by
      rw [div_le_div_iff₀ hx₀_pos (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hr₀K (by positivity : 0 ≤ η / 2)]
    refine ⟨‖x₀‖⁻¹ • x₀, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_pos.le), inv_mul_cancel₀ hx₀_pos.ne']
    · exact (weakStarUnitBallSlice_subset_ball_of_unitBallSlice_subset_closedBall hf hη_pos
        hη_third hr₀ hx₀r (fun _ hw ↦ hCB ⟨(mem_unitBallSlice_iff.mp hw).1,
          (mem_unitBallSlice_iff.mp hw).2.le⟩) (hr₀_ratio.trans (le_max_left _ _))
        (le_max_right _ _)).trans (ball_subset_ball (by linarith [min_le_right (1 / 3) (ε / 4)]))
  · intro hsemi ε hε
    set M'' : ℝ := 2 / ε + ε
    have hM''_pos : 0 < M'' := by positivity
    obtain ⟨α, hα0, hα1, hsem⟩ := hsemi (ε / (3 * M'')) (by positivity)
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    refine ⟨max (1 / ε) (M'' / (1 - α)), lt_max_of_lt_left (by positivity),
      fun C ⟨y₀, hy₀⟩ hcl hbd hcv hdiam p hp ↦ ?_⟩
    by_cases hfar : 1 / ε + ε / 2 ≤ dist p y₀
    · refine ⟨y₀, 1 / ε, by positivity, le_max_left _ _, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · exact mem_closedBall.mpr ((dist_le_diam_of_mem hbd hy hy₀).trans hdiam.le)
      · rw [mem_closedBall] at hy; linarith [dist_triangle p y y₀]
    · push Not at hfar
      let D₀ : Set E := (fun y ↦ -p + y) '' C
      have hD₀ne : D₀.Nonempty := ⟨-p + y₀, y₀, hy₀, rfl⟩
      have hD₀_bound : ∀ z ∈ D₀, ε ≤ ‖z‖ ∧ ‖z‖ ≤ 2 / ε + ε / 2 := by
        rintro z ⟨y, hy, rfl⟩
        have hnorm : ‖-p + y‖ = dist p y := by
          rw [dist_eq_norm, show -p + y = -(p - y) by abel, norm_neg]
        refine ⟨hnorm.symm ▸ hp y hy, ?_⟩
        rw [hnorm, dist_comm p y]
        have h2ε : 1 / ε + 1 / ε = 2 / ε := by ring
        linarith [dist_triangle y y₀ p, dist_le_diam_of_mem hbd hy hy₀, dist_comm y₀ p]
      obtain ⟨f, hf1, hfD₀⟩ := exists_strongDual_norm_eq_one_le hD₀ne
        (hcv.translate (-p)) hε fun z hz ↦ (hD₀_bound z hz).1
      let D : Set E := {w : E | ∃ z ∈ D₀, ∃ v : E, ‖v‖ ≤ ε / 2 ∧ w = z + v}
      have hD_bound : ∀ w ∈ D, ε / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ M'' := by
        rintro w ⟨z, hz, v, hv, rfl⟩
        have hzw := hD₀_bound z hz
        have hfv : |f v| ≤ ε / 2 := (f.le_opNorm v).trans (by rw [hf1, one_mul]; exact hv)
        have hfw : ε / 2 ≤ f (z + v) := by rw [map_add]; linarith [hfD₀ z hz, (abs_le.mp hfv).1]
        exact ⟨hfw.trans ((le_abs_self _).trans ((f.le_opNorm _).trans_eq (by rw [hf1, one_mul]))),
          (norm_add_le z v).trans (by dsimp [M'']; linarith)⟩
      obtain ⟨x, hx1, hslice_ball⟩ := hsem f hf1
      have hslice : ∀ g ∈ weakStarUnitBallSlice E x α, ∀ w ∈ D, 0 ≤ g w := by
        intro g hg w hw
        obtain ⟨z, hz, v, hv, rfl⟩ := hw
        have hgf : ‖g - f‖ < ε / (3 * M'') := mem_ball_iff_norm.mp (hslice_ball hg)
        have hfv : |f v| ≤ ε / 2 := (f.le_opNorm v).trans (by rw [hf1, one_mul]; exact hv)
        have hfw : ε / 2 ≤ f (z + v) := by rw [map_add]; linarith [hfD₀ z hz, (abs_le.mp hfv).1]
        have hwm : ‖z + v‖ ≤ M'' := (hD_bound (z + v) ⟨z, hz, v, hv, rfl⟩).2
        have hdiff : |f (z + v) - g (z + v)| ≤ (ε / (3 * M'')) * M'' := by
          calc |f (z + v) - g (z + v)| = |(f - g) (z + v)| := by rw [sub_apply]
            _ ≤ ‖f - g‖ * ‖z + v‖ := (f - g).le_opNorm _
            _ = ‖g - f‖ * ‖z + v‖ := by rw [norm_sub_rev]
            _ ≤ (ε / (3 * M'')) * M'' := mul_le_mul hgf.le hwm (norm_nonneg _) (by positivity)
        have hlt : (ε / (3 * M'')) * M'' = ε / 3 := by field_simp [hM''_pos.ne']
        linarith [(abs_le.mp hdiff).2]
      have hD_enc := subset_closedBall_of_weakStarUnitBallSlice_subset hx1 hα0.le hα1 (half_pos hε)
        hD_bound hslice
      set lam : ℝ := M'' / (1 - α)
      set d : ℝ := (ε / 2) * (1 - α) / (1 + α)
      have hd_lt : d < ε / 2 := by
        have h1 : (1 - α) / (1 + α) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        calc d = (ε / 2) * ((1 - α) / (1 + α)) := by ring
          _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left h1 (half_pos hε)
          _ = ε / 2 := mul_one _
      have hM''_gt : ε < M'' := by dsimp [M'']; linarith [show 0 < 2 / ε by positivity]
      have hlam_gt : ε < lam := hM''_gt.trans ((lt_div_iff₀ h1α).mpr (by nlinarith))
      have hsub_D₀ : D₀ ⊆ closedBall (lam • x) (lam - d - ε / 2) :=
        subset_closedBall_sub_of_add_closedBall_subset (half_pos hε).le (by linarith)
          fun z hz v hv ↦ hD_enc ⟨z, hz, v, hv, rfl⟩
      have hd_pos : 0 < d := by positivity
      refine ⟨p + lam • x, lam - ε / 2, by linarith,
        (by linarith : lam - ε / 2 ≤ lam).trans (le_max_right _ _), fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · have := hsub_D₀ ⟨y, hy, rfl⟩
        rw [mem_closedBall, dist_eq_norm] at this ⊢
        rw [show y - (p + lam • x) = (-p + y) - lam • x by abel]
        linarith
      · rw [mem_closedBall, dist_eq_norm, show y - (p + lam • x) = (-p + y) - lam • x by abel] at hy
        have hnorm_lam : ‖lam • x‖ = lam := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM''_pos.le h1α.le), hx1, mul_one]
        have htri := norm_sub_norm_le (lam • x) (-p + y)
        rw [norm_sub_rev, hnorm_lam] at htri
        rw [dist_eq_norm, show p - y = -(-p + y) by abel, norm_neg]
        linarith

/-- **Characterization of H-MIP via weak-star denting points**: `E` has the hyperplane Mazur
intersection property if and only if every unit functional `f ∈ S(E*)` is a weak-star denting
point of the dual closed unit ball. -/
theorem hasHyperplaneMazurIntersectionProperty_iff_forall_isWeakStarDentingPoint :
    HasHyperplaneMazurIntersectionProperty E ↔
      ∀ f : StrongDual ℝ E, ‖f‖ = 1 → IsWeakStarDentingPoint f := by
  rw [hasHyperplaneMazurIntersectionProperty_def]
  constructor
  · intro hHMIP f hf
    rw [isWeakStarDentingPoint_def]
    refine ⟨hf, fun ε hε ↦ ?_⟩
    set δ : ℝ := min (1 / 16) (ε / 17)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le : δ ≤ 1 / 16 := min_le_left _ _
    let A : Set E := {x : E | ‖x‖ ≤ 1 ∧ δ ≤ f x}
    obtain ⟨u, hu⟩ := unitBallSlice_nonempty hf (by linarith : 1 - δ < 1)
    rw [mem_unitBallSlice_iff] at hu
    have hfu_pos : 0 < f u := by linarith [hu.2]
    set y : E := (δ / f u) • u
    have hy_norm : ‖y‖ ≤ 2 * δ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ_pos.le hfu_pos.le)]
      calc (δ / f u) * ‖u‖ ≤ (δ / (1 - δ)) * 1 :=
            mul_le_mul (div_le_div_of_nonneg_left hδ_pos.le (by linarith) hu.2.le) hu.1
              (norm_nonneg _) (div_nonneg hδ_pos.le (by linarith))
        _ ≤ 2 * δ := by rw [mul_one, div_le_iff₀ (by linarith)]; nlinarith
    have hfy : f y = δ := by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfu_pos.ne']
    have hyA : y ∈ A := ⟨by linarith, hfy.ge⟩
    have huA : u ∈ A := ⟨hu.1, by linarith [hu.2]⟩
    obtain ⟨x₀, r₀, hr₀, hAB, m', hm', hm'B⟩ := hHMIP A ⟨y, hyA⟩
      (isClosed_norm_le_and_apply_ge f δ) (isBounded_norm_le_and_apply_ge f δ)
      (convex_norm_le_and_apply_ge f δ) f hf ⟨δ, hδ_pos, fun _ hx ↦ hx.2⟩
    have hyB : ‖x₀ - y‖ ≤ r₀ := by simpa [mem_closedBall, dist_comm, dist_eq_norm] using hAB hyA
    have huB : ‖u - x₀‖ ≤ r₀ := by simpa [mem_closedBall, dist_eq_norm] using hAB huA
    have hx₀_norm_le : ‖x₀‖ ≤ r₀ + 2 * δ := by
      calc ‖x₀‖ = ‖(x₀ - y) + y‖ := by congr 1; abel
        _ ≤ ‖x₀ - y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ r₀ + 2 * δ := add_le_add hyB hy_norm
    have hr₀_ge : 1 - 2 * δ < 2 * r₀ := by
      have h1 : f u - f y ≤ ‖u - y‖ := (map_sub f u y).symm ▸
        (le_abs_self _).trans ((f.le_opNorm _).trans_eq (by rw [hf, one_mul]))
      have h2 : ‖u - y‖ ≤ 2 * r₀ := by
        calc ‖u - y‖ = ‖(u - x₀) + (x₀ - y)‖ := by congr 1; abel
          _ ≤ ‖u - x₀‖ + ‖x₀ - y‖ := norm_add_le _ _
          _ ≤ r₀ + r₀ := add_le_add huB hyB
          _ = 2 * r₀ := by ring
      linarith [hu.2]
    have hfx₀_ge : r₀ + m' ≤ f x₀ := by
      have hle := (StrongDual.re_apply_add_mul_norm_le_iff (f := -f) (x := x₀) hr₀.le).mpr
        fun w hw ↦ by simpa only [neg_apply, RCLike.re_to_real] using neg_le_neg (hm'B w hw)
      simp only [neg_apply, RCLike.re_to_real, norm_neg, hf, mul_one] at hle
      linarith
    have hx₀_pos : 0 < ‖x₀‖ := by
      have h2 : f x₀ ≤ ‖x₀‖ :=
        (le_abs_self _).trans ((f.le_opNorm _).trans_eq (by rw [hf, one_mul]))
      linarith
    set z₀ : E := ‖x₀‖⁻¹ • x₀
    have hz₀_norm : ‖z₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_pos.le), inv_mul_cancel₀ hx₀_pos.ne']
    have hfz₀_gt : r₀ / ‖x₀‖ < f z₀ := by
      rw [map_smul, smul_eq_mul, inv_mul_eq_div, div_lt_div_iff_of_pos_right hx₀_pos]; linarith
    have hfz₀_half : 1 / 2 < f z₀ := by
      have h1 : r₀ / (r₀ + 2 * δ) ≤ r₀ / ‖x₀‖ :=
        div_le_div_of_nonneg_left hr₀.le hx₀_pos hx₀_norm_le
      have h2 : 1 / 2 < r₀ / (r₀ + 2 * δ) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
      linarith [hfz₀_gt, h1, h2]
    have hfz₀_le1 : f z₀ ≤ 1 :=
      (le_abs_self _).trans ((f.le_opNorm _).trans_eq (by rw [hf, hz₀_norm, mul_one]))
    set α' : ℝ := (max (r₀ / ‖x₀‖) (f z₀ * (1 - δ)) + f z₀) / 2
    have hmax_lt : max (r₀ / ‖x₀‖) (f z₀ * (1 - δ)) < f z₀ := max_lt hfz₀_gt (by nlinarith)
    have hα'_pos : 0 < α' := by
      have := div_pos hr₀ hx₀_pos; have := le_max_left (r₀ / ‖x₀‖) (f z₀ * (1 - δ))
      dsimp [α']; linarith
    refine ⟨z₀, α', hz₀_norm, hα'_pos, by dsimp [α']; linarith,
      mem_weakStarUnitBallSlice_iff.mpr ⟨hf.le, by dsimp [α']; linarith⟩, ?_⟩
    have hbound : ∀ g ∈ weakStarUnitBallSlice E z₀ α', ‖f - g‖ ≤ 8 * δ := by
      intro g hg
      rw [mem_weakStarUnitBallSlice_iff] at hg
      have hg_max : max (r₀ / ‖x₀‖) (f z₀ * (1 - δ)) < g z₀ := by dsimp [α'] at hg; linarith [hg.2]
      have hgz₀_gt1 : f z₀ * (1 - δ) < g z₀ := (le_max_right _ _).trans_lt hg_max
      have hgz₀_gt2 : r₀ / ‖x₀‖ < g z₀ := (le_max_left _ _).trans_lt hg_max
      have hgpos : 0 < ‖g‖ := by
        have h1 : 0 < f z₀ * (1 - δ) := mul_pos (by linarith) (by linarith)
        have h2 : g z₀ ≤ ‖g‖ :=
          (le_abs_self _).trans ((g.le_opNorm _).trans_eq (by rw [hz₀_norm, mul_one]))
        linarith
      set g₁ : StrongDual ℝ E := ‖g‖⁻¹ • g
      have hg₁_norm : ‖g₁‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgpos.le), inv_mul_cancel₀ hgpos.ne']
      have hgx₀ : r₀ < g x₀ := by
        rw [map_smul, smul_eq_mul, inv_mul_eq_div] at hgz₀_gt2
        simpa [div_mul_cancel₀ _ hx₀_pos.ne'] using mul_lt_mul_of_pos_right hgz₀_gt2 hx₀_pos
      have hfg₁ : ‖f - g₁‖ ≤ 2 * δ := by
        refine StrongDual.norm_sub_le_two_mul_of_unitBallSlice_subset
          hf hg₁_norm hδ_pos.le fun w hw ↦ ?_
        have hwB : ‖x₀ - w‖ ≤ r₀ := by
          simpa [mem_closedBall, dist_comm, dist_eq_norm] using
            hAB ⟨(mem_unitBallSlice_iff.mp hw).1, (mem_unitBallSlice_iff.mp hw).2.le⟩
        have hgw_pos : 0 < g w := by
          have hdiff : g x₀ - g w ≤ r₀ := by
            calc g x₀ - g w = g (x₀ - w) := (map_sub g x₀ w).symm
              _ ≤ |g (x₀ - w)| := le_abs_self _
              _ ≤ ‖g‖ * ‖x₀ - w‖ := g.le_opNorm _
              _ ≤ 1 * r₀ := mul_le_mul hg.1 hwB (norm_nonneg _) zero_le_one
              _ = r₀ := one_mul r₀
          linarith
        simp only [g₁, smul_apply, smul_eq_mul]
        exact mul_pos (inv_pos.mpr hgpos) hgw_pos
      have hgz₀_le : g z₀ ≤ ‖g‖ * (f z₀ + 2 * δ) := by
        have hg₁z₀ : g₁ z₀ ≤ f z₀ + 2 * δ := by
          have h1 : g₁ z₀ - f z₀ ≤ ‖g₁ - f‖ :=
            (le_abs_self _).trans (((g₁ - f).le_opNorm _).trans_eq (by rw [hz₀_norm, mul_one]))
          rw [norm_sub_rev] at h1; linarith
        have h2 : g z₀ = ‖g‖ * g₁ z₀ := by
          simp only [g₁, smul_apply, smul_eq_mul]; field_simp [hgpos.ne']
        rw [h2]; exact mul_le_mul_of_nonneg_left hg₁z₀ hgpos.le
      have h1_sub_g : 1 - ‖g‖ < 6 * δ := by
        have h3 : f z₀ * (1 - ‖g‖) < 3 * δ := by nlinarith [hg.1]
        have h4 : (1 / 2 : ℝ) * (1 - ‖g‖) ≤ f z₀ * (1 - ‖g‖) :=
          mul_le_mul_of_nonneg_right hfz₀_half.le (sub_nonneg.mpr hg.1)
        linarith
      have hgg₁ : ‖g₁ - g‖ < 6 * δ := by
        have heq : g₁ - g = (1 - ‖g‖) • g₁ := by
          ext z; simp only [g₁, sub_apply, smul_apply, smul_eq_mul]; field_simp [hgpos.ne']
        rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hg.1), hg₁_norm, mul_one]
        exact h1_sub_g
      calc ‖f - g‖ = ‖(f - g₁) + (g₁ - g)‖ := by congr 1; abel
        _ ≤ ‖f - g₁‖ + ‖g₁ - g‖ := norm_add_le _ _
        _ ≤ 2 * δ + 6 * δ := add_le_add hfg₁ hgg₁.le
        _ = 8 * δ := by ring
    have hdiam_le : diam (weakStarUnitBallSlice E z₀ α') ≤ 16 * δ := by
      refine diam_le_of_forall_dist_le (by positivity) fun g hg h hh ↦ ?_
      rw [dist_eq_norm]
      calc ‖g - h‖ = ‖(g - f) + (f - h)‖ := by congr 1; abel
        _ ≤ ‖g - f‖ + ‖f - h‖ := norm_add_le _ _
        _ = ‖f - g‖ + ‖f - h‖ := by rw [norm_sub_rev]
        _ ≤ 8 * δ + 8 * δ := add_le_add (hbound g hg) (hbound h hh)
        _ = 16 * δ := by ring
    exact hdiam_le.trans_lt (by linarith [min_le_right (1 / 16) (ε / 17)])
  · intro hdent C ⟨y₀, hy₀⟩ hcl hbd _ f hf ⟨m, hm, hmC⟩
    obtain ⟨M, hM⟩ := hbd.exists_norm_le
    set M₁ : ℝ := max 0 M
    have hCM₁ : ∀ y ∈ C, ‖y‖ ≤ M₁ := fun y hy ↦ (hM y hy).trans (le_max_right 0 M)
    set M' : ℝ := M₁ + m / 2
    have hmM₁ : m ≤ M₁ := (hmC y₀ hy₀).trans ((le_abs_self _).trans ((f.le_opNorm y₀).trans
      (by rw [hf, one_mul]; exact hCM₁ y₀ hy₀)))
    have hM'pos : 0 < M' := by dsimp [M']; linarith
    let D : Set E := {z : E | ∃ y ∈ C, ∃ w : E, ‖w‖ ≤ m / 2 ∧ z = y + w}
    have hD_bound : ∀ z ∈ D, m / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ M' := by
      rintro z ⟨y, hy, w, hw, rfl⟩
      have hfw : |f w| ≤ m / 2 := (f.le_opNorm w).trans (by rw [hf, one_mul]; exact hw)
      have hfz : m / 2 ≤ f (y + w) := by rw [map_add]; linarith [hmC y hy, (abs_le.mp hfw).1]
      exact ⟨hfz.trans ((le_abs_self _).trans ((f.le_opNorm _).trans_eq (by rw [hf, one_mul]))),
        (norm_add_le y w).trans (add_le_add (hCM₁ y hy) hw)⟩
    have hfdent := hdent f hf
    rw [isWeakStarDentingPoint_def] at hfdent
    obtain ⟨x₁, α₁, hx₁, -, -, hfS₀, hdiam₀⟩ := hfdent.2 ((m / 2) / (2 * (M' + 1))) (by positivity)
    set gap : ℝ := f x₁ - α₁
    have hgap_pos : 0 < gap := sub_pos.mpr (mem_weakStarUnitBallSlice_iff.mp hfS₀).2
    obtain ⟨k, hk_gt⟩ := exists_nat_gt (M' / (m / 2))
    have hk_pos : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk_gt
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hk_pos)
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hMk : M' / (2 * (k : ℝ)) < m / 4 := by
      have h1 : M' < (k : ℝ) * (m / 2) := (div_lt_iff₀ (half_pos hm)).mp hk_gt
      rw [div_lt_iff₀ (by positivity)]; linarith
    set δ₁ : ℝ := min (gap / (4 * (k : ℝ))) (1 / (4 * (k : ℝ)))
    have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
    obtain ⟨x₂, γ, hx₂, hγ0, hγ1, hfS₁, hdiam₁⟩ := hfdent.2 δ₁ hδ₁_pos
    have h1γ : 1 - δ₁ ≤ γ :=
      le_one_sub_of_diam_weakStarUnitBallSlice_lt hx₂ hδ₁_pos hγ0.le hγ1 hdiam₁
    set η : ℝ := 1 - 2 * (k : ℝ) * (1 - γ)
    have hη_ge : 1 / 2 ≤ η := by
      have h1 : 1 - γ ≤ 1 / (4 * (k : ℝ)) := by
        linarith [min_le_right (gap / (4 * (k : ℝ))) (1 / (4 * (k : ℝ)))]
      have h2 : 2 * (k : ℝ) * (1 - γ) ≤ 2 * (k : ℝ) * (1 / (4 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 2 * (k : ℝ) * (1 / (4 * (k : ℝ))) = 1 / 2 := by field_simp [hk_pos.ne']; norm_num
      dsimp [η]; linarith
    have hη0 : 0 < η := by linarith
    have hη_le_γ : η ≤ γ := by dsimp [η]; nlinarith [sub_pos.mpr hγ1]
    have hη1 : η < 1 := hη_le_γ.trans_lt hγ1
    have hdiam_η : diam (weakStarUnitBallSlice E x₂ η) < gap / 2 := by
      have hratio :=
        diam_weakStarUnitBallSlice_le_mul_of_one_sub hx₂ hγ1 (by linarith : (1 : ℝ) ≤ 2 * k)
      have h2k : 2 * (k : ℝ) * diam (weakStarUnitBallSlice E x₂ γ) < 2 * (k : ℝ) * δ₁ :=
        mul_lt_mul_of_pos_left hdiam₁ (by positivity)
      have hδ₁_gap : 2 * (k : ℝ) * δ₁ ≤ gap / 2 := by
        calc 2 * (k : ℝ) * δ₁ ≤ 2 * (k : ℝ) * (gap / (4 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          _ = gap / 2 := by field_simp [hk_pos.ne']; norm_num
      exact hratio.trans_lt (h2k.trans_le hδ₁_gap)
    have hfS_η : f ∈ weakStarUnitBallSlice E x₂ η := mem_weakStarUnitBallSlice_iff.mpr
      ⟨hf.le, hη_le_γ.trans_lt (mem_weakStarUnitBallSlice_iff.mp hfS₁).2⟩
    have hslice_D : ∀ g ∈ weakStarUnitBallSlice E x₂ η, ∀ z ∈ D, 0 ≤ g z := by
      intro g hg z hz
      obtain ⟨y, hy, w, hw, rfl⟩ := hz
      have hdist_gf : dist g f < gap / 2 :=
        (dist_le_diam_of_mem (isBounded_weakStarUnitBallSlice x₂ η) hg hfS_η).trans_lt hdiam_η
      have hgS₀ : g ∈ weakStarUnitBallSlice E x₁ α₁ := by
        refine mem_weakStarUnitBallSlice_iff.mpr ⟨(mem_weakStarUnitBallSlice_iff.mp hg).1, ?_⟩
        have hdiff : f x₁ - g x₁ < gap := by
          calc f x₁ - g x₁ = (f - g) x₁ := (sub_apply f g x₁).symm
            _ ≤ |(f - g) x₁| := le_abs_self _
            _ ≤ ‖f - g‖ * ‖x₁‖ := (f - g).le_opNorm x₁
            _ = dist g f := by rw [hx₁, mul_one, dist_eq_norm, norm_sub_rev]
            _ < gap / 2 := hdist_gf
            _ < gap := half_lt_self hgap_pos
        dsimp [gap] at hdiff; linarith
      have hdist_fg₀ : ‖f - g‖ < (m / 2) / (2 * (M' + 1)) := by
        rw [← dist_eq_norm]
        exact (dist_le_diam_of_mem (isBounded_weakStarUnitBallSlice x₁ α₁) hfS₀ hgS₀).trans_lt
          hdiam₀
      have hfw : |f w| ≤ m / 2 := (f.le_opNorm w).trans (by rw [hf, one_mul]; exact hw)
      have hfzw : m / 2 ≤ f (y + w) := by rw [map_add]; linarith [hmC y hy, (abs_le.mp hfw).1]
      have hzm : ‖y + w‖ ≤ M' := (hD_bound (y + w) ⟨y, hy, w, hw, rfl⟩).2
      have hdiff : |f (y + w) - g (y + w)| ≤ ((m / 2) / (2 * (M' + 1))) * M' := by
        calc |f (y + w) - g (y + w)| = |(f - g) (y + w)| := by rw [sub_apply]
          _ ≤ ‖f - g‖ * ‖y + w‖ := (f - g).le_opNorm _
          _ ≤ ((m / 2) / (2 * (M' + 1))) * M' :=
              mul_le_mul hdist_fg₀.le hzm (norm_nonneg _) (by positivity)
      have hlt : ((m / 2) / (2 * (M' + 1))) * M' < m / 4 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      linarith [(abs_le.mp hdiff).2]
    have hD_enc := subset_closedBall_of_weakStarUnitBallSlice_subset hx₂ hη0.le hη1 (half_pos hm)
      hD_bound hslice_D
    set lam : ℝ := M' / (1 - η)
    set d : ℝ := (m / 2) * (1 - η) / (1 + η)
    have h1η : 0 < 1 - η := sub_pos.mpr hη1
    have hd_lt : d < m / 2 := by
      have h1 : (1 - η) / (1 + η) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      calc d = (m / 2) * ((1 - η) / (1 + η)) := by ring
        _ < (m / 2) * 1 := mul_lt_mul_of_pos_left h1 (half_pos hm)
        _ = m / 2 := mul_one _
    have hlam_gt : M' < lam := (lt_div_iff₀ h1η).mpr (by nlinarith)
    have hm_le_lam_d : m / 2 ≤ lam - d := by dsimp [M'] at hlam_gt; linarith
    have hsub_C : C ⊆ closedBall (lam • x₂) (lam - d - m / 2) :=
      subset_closedBall_sub_of_add_closedBall_subset (half_pos hm).le hm_le_lam_d
        fun y hy w hw ↦ hD_enc ⟨y, hy, w, hw, rfl⟩
    have hd_pos : 0 < d := by positivity
    refine ⟨lam • x₂, lam - m / 2, by linarith,
      hsub_C.trans (closedBall_subset_closedBall (by linarith)), m / 4, by positivity, ?_⟩
    intro x hx
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hx
    have hdiff : lam * f x₂ - f x ≤ lam - m / 2 := by
      calc lam * f x₂ - f x = f (lam • x₂ - x) := by rw [map_sub, map_smul, smul_eq_mul]
        _ ≤ |f (lam • x₂ - x)| := le_abs_self _
        _ ≤ ‖f‖ * ‖lam • x₂ - x‖ := f.le_opNorm _
        _ ≤ 1 * (lam - m / 2) := mul_le_mul hf.le hx (norm_nonneg _) zero_le_one
        _ = lam - m / 2 := one_mul _
    have hlam_pos : 0 < lam := div_pos hM'pos h1η
    have hprod : lam * (γ - 1) = -(M' / (2 * (k : ℝ))) := by
      have h1η_eq : 1 - η = 2 * (k : ℝ) * (1 - γ) := by dsimp [η]; ring
      dsimp [lam]; rw [h1η_eq]
      have h1γ_ne : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
      field_simp [hk_pos.ne', h1γ_ne]; ring
    have hfx₂ : lam * γ < lam * f x₂ :=
      mul_lt_mul_of_pos_left (mem_weakStarUnitBallSlice_iff.mp hfS₁).2 hlam_pos
    linarith

/-- If `E` has the uniform Mazur intersection property, then `E` admits a uniformly
quasicontinuous duality selection. -/
theorem isUniformlyQuasicontinuousDuality_of_hasUniformMazurIntersectionProperty
    (h : HasUniformMazurIntersectionProperty E) : IsUniformlyQuasicontinuousDuality E := by
  have hsemi := hasUniformMazurIntersectionProperty_iff_isUniformlyWeakStarSemidenting.mp h
  rw [isUniformlyWeakStarSemidenting_def] at hsemi
  rw [isUniformlyQuasicontinuousDuality_def]
  intro ε hε
  obtain ⟨α, hα0, hα1, hsem⟩ := hsemi ε hε
  refine ⟨1 - α, sub_pos.mpr hα1, fun f hf ↦ ?_⟩
  obtain ⟨x, hx1, hslice⟩ := hsem f hf
  refine ⟨x, hx1, fun y _ hxy g hg ↦ ?_⟩
  rw [mem_unitSupportSet_iff] at hg
  have hgx : α < g x := by
    have hdiff : g y - g x ≤ ‖x - y‖ := by
      calc g y - g x = g (y - x) := (map_sub g y x).symm
        _ ≤ |g (y - x)| := le_abs_self _
        _ ≤ ‖g‖ * ‖y - x‖ := g.le_opNorm _
        _ = ‖x - y‖ := by rw [hg.1, one_mul, norm_sub_rev]
    linarith [hg.2]
  have hg_ball : g ∈ ball f ε := hslice (mem_weakStarUnitBallSlice_iff.mpr ⟨hg.1.le, hgx⟩)
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hg_ball
  exact hg_ball

private lemma norm_fromCompletion_eq (f : StrongDual ℝ E) : ‖f.fromCompletion‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun z ↦ ?_
    induction z using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih x =>
      rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
      exact f.le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    calc ‖f x‖ = ‖f.fromCompletion (x : UniformSpace.Completion E)‖ := by simp
      _ ≤ ‖f.fromCompletion‖ * ‖(x : UniformSpace.Completion E)‖ := f.fromCompletion.le_opNorm _
      _ = ‖f.fromCompletion‖ * ‖x‖ := by rw [UniformSpace.Completion.norm_coe]

private lemma fromCompletion_sub (f g : StrongDual ℝ E) :
    f.fromCompletion - g.fromCompletion = (f - g).fromCompletion :=
  (ContinuousLinearMap.fromCompletion_unique (f - g)
    (f.fromCompletion - g.fromCompletion) fun x ↦ by simp).symm

private lemma norm_add_smul_sub_norm_le_of_qcd {f : StrongDual ℝ E} {x : E} {δ ε₀ k t : ℝ}
    (hkδ : k ≤ δ / 3) (ht : 0 < t) (htδ : t ≤ δ / 4) (htq : t ≤ 1 / 4)
    (hfx : ∀ y : E, ‖y‖ = 1 → ‖x - y‖ < δ → ∀ g ∈ unitSupportSet E y, ‖f - g‖ < ε₀)
    {yhat : UniformSpace.Completion E} (hyhat : ‖yhat‖ = 1)
    (hyx : ‖yhat - (x : UniformSpace.Completion E)‖ < k / 2)
    (vhat : UniformSpace.Completion E) (hvhat : ‖vhat‖ < 1) :
    ‖yhat + t • vhat‖ - ‖yhat‖ ≤ t * (f.fromCompletion vhat + ε₀) := by
  have hδ : 0 < δ := by linarith
  have hE : ∀ v : E, ‖v‖ ≤ 1 →
      ‖yhat + t • (v : UniformSpace.Completion E)‖ - ‖yhat‖ ≤ t * (f v + ε₀) := by
    intro v hv
    refine le_of_forall_pos_le_add fun η₀ hη₀ ↦ ?_
    set η : ℝ := min (δ / 8) (η₀ / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (half_pos hη₀)
    obtain ⟨y₁, hy₁⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt yhat
      (lt_min (half_pos hη_pos) (by norm_num : (0 : ℝ) < 1 / 2))
    have hy₁_dist : ‖(y₁ : UniformSpace.Completion E) - yhat‖ < min (η / 2) (1 / 2) := by
      simpa [dist_eq_norm, norm_sub_rev] using hy₁
    have hy₁_pos : 0 < ‖y₁‖ := by
      have h1 := norm_sub_norm_le yhat (y₁ : UniformSpace.Completion E)
      rw [hyhat, UniformSpace.Completion.norm_coe, norm_sub_rev] at h1
      linarith [hy₁_dist.trans_le (min_le_right _ _)]
    set y : E := ‖y₁‖⁻¹ • y₁
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy₁_pos.le), inv_mul_cancel₀ hy₁_pos.ne']
    have hy_yhat : ‖(y : UniformSpace.Completion E) - yhat‖ < η := by
      have hy_y₁ : ‖(y : UniformSpace.Completion E) - (y₁ : UniformSpace.Completion E)‖ =
          |1 - ‖y₁‖| := by
        rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
        have heq : y - y₁ = (1 - ‖y₁‖) • y := by
          dsimp [y]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hy₁_pos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, hy_norm, mul_one]
      have h1y₁ : |1 - ‖y₁‖| ≤ ‖(y₁ : UniformSpace.Completion E) - yhat‖ := by
        rw [← hyhat, ← UniformSpace.Completion.norm_coe y₁, abs_sub_comm]
        exact abs_norm_sub_norm_le _ _
      calc ‖(y : UniformSpace.Completion E) - yhat‖
          = ‖((y : UniformSpace.Completion E) - (y₁ : UniformSpace.Completion E)) +
              ((y₁ : UniformSpace.Completion E) - yhat)‖ := by congr 1; abel
        _ ≤ ‖(y : UniformSpace.Completion E) - (y₁ : UniformSpace.Completion E)‖ +
              ‖(y₁ : UniformSpace.Completion E) - yhat‖ := norm_add_le _ _
        _ < η / 2 + η / 2 := by linarith [hy₁_dist.trans_le (min_le_left _ _)]
        _ = η := add_halves η
    set z : E := y + t • v
    have hz_pos : 0 < ‖z‖ := by
      have h1 : ‖y‖ - ‖t • v‖ ≤ ‖y + t • v‖ := by
        simpa [sub_neg_eq_add] using norm_sub_norm_le y (-(t • v))
      rw [hy_norm, norm_smul, Real.norm_of_nonneg ht.le] at h1
      nlinarith
    set w : E := ‖z‖⁻¹ • z
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
    have hwx : ‖x - w‖ < δ := by
      have hzy : ‖z - y‖ ≤ t := by
        rw [show z - y = t • v by dsimp [z]; abel, norm_smul, Real.norm_of_nonneg ht.le]
        exact mul_le_of_le_one_right ht.le hv
      have hwz : ‖w - z‖ ≤ t := by
        have heq : w - z = (1 - ‖z‖) • w := by
          dsimp [w]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, hw_norm, mul_one, ← hy_norm, abs_sub_comm]
        exact (abs_norm_sub_norm_le z y).trans hzy
      have hwx' : ‖(w : UniformSpace.Completion E) - (x : UniformSpace.Completion E)‖ < δ := by
        set w' : UniformSpace.Completion E := (w : UniformSpace.Completion E)
        set z' : UniformSpace.Completion E := (z : UniformSpace.Completion E)
        set y' : UniformSpace.Completion E := (y : UniformSpace.Completion E)
        set x' : UniformSpace.Completion E := (x : UniformSpace.Completion E)
        have h1 : ‖w' - z'‖ = ‖w - z‖ := by
          rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
        have h2 : ‖z' - y'‖ = ‖z - y‖ := by
          rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
        have t1 := norm_sub_le_norm_sub_add_norm_sub w' z' x'
        have t2 := norm_sub_le_norm_sub_add_norm_sub z' y' x'
        have t3 := norm_sub_le_norm_sub_add_norm_sub y' yhat x'
        linarith [min_le_left (δ / 8) (η₀ / 2)]
      simpa [norm_sub_rev, ← UniformSpace.Completion.coe_sub,
        UniformSpace.Completion.norm_coe] using hwx'
    obtain ⟨gw, hgw⟩ := unitSupportSet_nonempty hw_norm
    have hfgw : ‖f - gw‖ < ε₀ := hfx w hw_norm hwx gw hgw
    rw [mem_unitSupportSet_iff] at hgw
    have hgw_z : gw z = ‖z‖ := by
      have h2 : z = ‖z‖ • w := by dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
      conv_lhs => rw [h2]
      rw [map_smul, smul_eq_mul, hgw.2, mul_one]
    have hdiff_E : ‖y + t • v‖ - ‖y‖ ≤ t * (f v + ε₀) := by
      have hgy : gw y ≤ ‖y‖ :=
        (le_abs_self _).trans ((gw.le_opNorm y).trans_eq (by rw [hgw.1, one_mul]))
      have hgv : gw v ≤ f v + ε₀ := by
        have h1 : (gw - f) v ≤ ‖gw - f‖ * ‖v‖ := (le_abs_self _).trans ((gw - f).le_opNorm v)
        have h2 : ‖gw - f‖ * ‖v‖ ≤ ε₀ * 1 := mul_le_mul (by rw [norm_sub_rev]; exact hfgw.le) hv
          (norm_nonneg _) ((norm_nonneg (f - gw)).trans hfgw.le)
        rw [sub_apply] at h1; linarith
      have hgw_add : gw (y + t • v) = gw y + t * gw v := by
        rw [gw.map_add]; rw [gw.map_smul t v, smul_eq_mul]
      calc ‖y + t • v‖ - ‖y‖ = gw (y + t • v) - ‖y‖ := by rw [← hgw_z]
        _ = (gw y - ‖y‖) + t * gw v := by rw [hgw_add]; ring
        _ ≤ 0 + t * (f v + ε₀) := by nlinarith
        _ = t * (f v + ε₀) := zero_add _
    have h1 := norm_add_le ((y : UniformSpace.Completion E) + t • (v : UniformSpace.Completion E))
      (yhat - (y : UniformSpace.Completion E))
    rw [show ((y : UniformSpace.Completion E) + t • (v : UniformSpace.Completion E)) +
      (yhat - (y : UniformSpace.Completion E)) =
      yhat + t • (v : UniformSpace.Completion E) by abel] at h1
    have h2 : ‖(y : UniformSpace.Completion E)‖ - ‖yhat‖ ≤
        ‖(y : UniformSpace.Completion E) - yhat‖ := norm_sub_norm_le _ _
    have hcoe : ‖(y : UniformSpace.Completion E) + t • (v : UniformSpace.Completion E)‖ -
        ‖(y : UniformSpace.Completion E)‖ = ‖y + t • v‖ - ‖y‖ := by
      rw [← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_add,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    have hη_le : ‖yhat - (y : UniformSpace.Completion E)‖ ≤ η := by
      rw [norm_sub_rev]; exact hy_yhat.le
    linarith [min_le_right (δ / 8) (η₀ / 2)]
  have hmem : vhat ∈ closure ((fun v : E ↦ (v : UniformSpace.Completion E)) '' closedBall 0 1) := by
    rw [Metric.mem_closure_iff]
    intro r₀ hr₀
    obtain ⟨v, hv⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt vhat
      (lt_min hr₀ (sub_pos.mpr hvhat))
    refine ⟨(v : UniformSpace.Completion E), mem_image_of_mem _ ?_, hv.trans_le (min_le_left _ _)⟩
    have h1 := norm_sub_norm_le (v : UniformSpace.Completion E) vhat
    rw [UniformSpace.Completion.norm_coe] at h1
    have h2 : ‖(v : UniformSpace.Completion E) - vhat‖ < 1 - ‖vhat‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using hv.trans_le (min_le_right _ _)
    rw [mem_closedBall_zero_iff]
    linarith
  have hclosed : IsClosed
      {w : UniformSpace.Completion E | ‖yhat + t • w‖ - ‖yhat‖ ≤ t * (f.fromCompletion w + ε₀)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine hclosed.closure_subset_iff.mpr ?_ hmem
  rintro _ ⟨v, hv, rfl⟩
  change ‖yhat + t • (v : UniformSpace.Completion E)‖ - ‖yhat‖ ≤
    t * (f.fromCompletion (v : UniformSpace.Completion E) + ε₀)
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  exact hE v (mem_closedBall_zero_iff.mp hv)

/-- A real normed space admitting a uniformly quasicontinuous duality selection has the uniform
Mazur intersection property (proved via the Banach completion `UniformSpace.Completion E`). -/
theorem hasUniformMazurIntersectionProperty_of_isUniformlyQuasicontinuousDuality
    (h : IsUniformlyQuasicontinuousDuality E) : HasUniformMazurIntersectionProperty E := by
  rw [isUniformlyQuasicontinuousDuality_def] at h
  rw [hasUniformMazurIntersectionProperty_iff_isUniformlyWeakStarSemidenting,
    isUniformlyWeakStarSemidenting_def]
  intro ε hε
  obtain ⟨δ, hδ, hqcd⟩ := h (ε / 16) (by positivity)
  set k : ℝ := min (1 / 2) (min (δ / 3) (ε / 7))
  have hk_pos : 0 < k := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hk_half : k ≤ 1 / 2 := min_le_left _ _
  have hk1 : k < 1 := hk_half.trans_lt (by norm_num)
  have hk_δ : k ≤ δ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hk_ε : k ≤ ε / 7 := (min_le_right _ _).trans (min_le_right _ _)
  set α : ℝ := 1 - k ^ 2 / 2
  refine ⟨α, by dsimp [α]; nlinarith, by dsimp [α]; nlinarith, fun f hf ↦ ?_⟩
  obtain ⟨x, hx1, hfx⟩ := hqcd f hf
  refine ⟨x, hx1, fun h hh ↦ ?_⟩
  rw [mem_weakStarUnitBallSlice_iff] at hh
  have hhhat_norm : ‖h.fromCompletion‖ ≤ 1 := by rw [norm_fromCompletion_eq]; exact hh.1
  have hxhat_norm : ‖(x : UniformSpace.Completion E)‖ ≤ 1 := by
    rw [UniformSpace.Completion.norm_coe, hx1]
  have hhhat_x : 1 - k ^ 2 / 2 < h.fromCompletion (x : UniformSpace.Completion E) := by
    rw [ContinuousLinearMap.fromCompletion_apply_coe]; exact hh.2
  obtain ⟨yhat, ghat, hghat_mem, hyhat_norm, hyx_hat, hhg_hat⟩ :=
    exists_unitSupportSet_norm_sub_lt_of_norm_le_one hhhat_norm hxhat_norm hk_pos hk1 hhhat_x
  rw [mem_unitSupportSet_iff] at hghat_mem
  set t : ℝ := min (δ / 4) (1 / 4)
  have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
  have hsubgrad : ∀ w : UniformSpace.Completion E, ‖w‖ < 1 →
      ‖yhat + t • w‖ - ‖yhat‖ ≤ t * (f.fromCompletion w + ε / 16) :=
    norm_add_smul_sub_norm_le_of_qcd hk_δ ht_pos (min_le_left _ _) (min_le_right _ _)
      hfx hyhat_norm hyx_hat
  have hfghat : ‖f.fromCompletion - ghat‖ ≤ ε / 8 := by
    have hunit : ∀ w : UniformSpace.Completion E, ‖w‖ < 1 →
        |(f.fromCompletion - ghat) w| ≤ ε / 16 := by
      have hpos : ∀ w : UniformSpace.Completion E, ‖w‖ < 1 →
          (ghat - f.fromCompletion) w ≤ ε / 16 := fun w hw ↦ by
        have hgw : t * ghat w ≤ ‖yhat + t • w‖ - ‖yhat‖ := by
          have h1 : ghat (yhat + t • w) ≤ ‖yhat + t • w‖ :=
            (le_abs_self _).trans ((ghat.le_opNorm _).trans_eq (by rw [hghat_mem.1, one_mul]))
          rw [map_add, map_smul, smul_eq_mul, hghat_mem.2, ← hyhat_norm] at h1
          linarith
        have htw := hgw.trans (hsubgrad w hw)
        rw [sub_apply]
        nlinarith
      intro w hw
      rw [abs_le]
      exact ⟨by have := hpos w hw; rw [sub_apply] at this ⊢; linarith,
        by have := hpos (-w) (by simpa using hw); rw [sub_apply, map_neg, map_neg] at this
           rw [sub_apply]; linarith⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun vhat ↦ ?_
    by_cases hv0 : vhat = 0
    · simp [hv0]
    have hv_pos : 0 < ‖vhat‖ := norm_pos_iff.mpr hv0
    have hw1 : ‖(2 * ‖vhat‖)⁻¹ • vhat‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
        div_lt_one (by positivity)]
      linarith
    have habs := hunit ((2 * ‖vhat‖)⁻¹ • vhat) hw1
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)] at habs
    have hmul := mul_le_mul_of_nonneg_right habs (by positivity : 0 ≤ 2 * ‖vhat‖)
    have heq : (2 * ‖vhat‖)⁻¹ * |(f.fromCompletion - ghat) vhat| * (2 * ‖vhat‖) =
        |(f.fromCompletion - ghat) vhat| := by field_simp [hv_pos.ne']
    rw [heq] at hmul
    rw [Real.norm_eq_abs]
    linarith
  have hnorm_fh : ‖f - h‖ = ‖f.fromCompletion - h.fromCompletion‖ := by
    rw [← norm_fromCompletion_eq (f - h), ← fromCompletion_sub]
  rw [mem_ball, dist_eq_norm, norm_sub_rev, hnorm_fh]
  calc ‖f.fromCompletion - h.fromCompletion‖
      = ‖(f.fromCompletion - ghat) + (ghat - h.fromCompletion)‖ := by congr 1; abel
    _ ≤ ‖f.fromCompletion - ghat‖ + ‖ghat - h.fromCompletion‖ := norm_add_le _ _
    _ = ‖f.fromCompletion - ghat‖ + ‖h.fromCompletion - ghat‖ := by rw [norm_sub_rev ghat]
    _ < ε / 8 + 3 * k := add_lt_add_of_le_of_lt hfghat hhg_hat
    _ ≤ ε / 8 + 3 * (ε / 7) := by gcongr
    _ < ε := by linarith

/-- **Uniformly quasicontinuous duality characterization of UMIP**: on a real normed space `E`,
the uniform Mazur intersection property is equivalent to admitting a uniformly quasicontinuous
duality selection. -/
theorem hasUniformMazurIntersectionProperty_iff_isUniformlyQuasicontinuousDuality :
    HasUniformMazurIntersectionProperty E ↔ IsUniformlyQuasicontinuousDuality E :=
  ⟨isUniformlyQuasicontinuousDuality_of_hasUniformMazurIntersectionProperty,
    hasUniformMazurIntersectionProperty_of_isUniformlyQuasicontinuousDuality⟩

end Characterizations

/-! ### Witnesses -/

section Witnesses

/-- Any real normed space whose continuous dual is uniformly convex satisfies the uniform Mazur
intersection property (and hence the MIP), without assuming completeness of `E`. -/
theorem HasUniformMazurIntersectionProperty.of_uniformConvexSpace_strongDual
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace (StrongDual ℝ E)] :
    HasUniformMazurIntersectionProperty E := by
  rw [hasUniformMazurIntersectionProperty_iff_isUniformlyWeakStarSemidenting,
    isUniformlyWeakStarSemidenting_def]
  intro ε hε
  set ε₁ : ℝ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
  set δ : ℝ := TauCeti.modulusOfConvexity (StrongDual ℝ E) ε₁
  have hδ_pos : 0 < δ := TauCeti.modulusOfConvexity_pos (StrongDual ℝ E) hε₁_pos
  have hδ_le1 : δ ≤ 1 := TauCeti.modulusOfConvexity_le_one (StrongDual ℝ E) ε₁
  refine ⟨1 - δ / 2, by linarith, by linarith, fun f hf ↦ ?_⟩
  obtain ⟨v, hv⟩ := (StrongDual.exists_mul_norm_lt_re_apply_iff f
    (by linarith : (0 : ℝ) ≤ 1 - δ / 2)).mpr (by rw [hf]; linarith)
  simp only [RCLike.re_to_real] at hv
  have hv_ne : v ≠ 0 := by
    rintro rfl; simp only [norm_zero, mul_zero, map_zero] at hv; linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set x : E := ‖v‖⁻¹ • v
  have hx1 : ‖x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hfx : 1 - δ / 2 < f x := by
    rw [map_smul, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ hv_pos]; linarith
  refine ⟨x, hx1, fun g hg ↦ ?_⟩
  rw [mem_weakStarUnitBallSlice_iff] at hg
  have hfg_lt : ‖f - g‖ < ε₁ := by
    by_contra! hge
    have hmod := TauCeti.modulusOfConvexity_le (StrongDual ℝ E) hf.le hg.1 hge
    have hsum1 : 2 - δ < (f + g) x := by rw [add_apply]; linarith [hfx, hg.2]
    have hsum2 : (f + g) x ≤ ‖f + g‖ :=
      (le_abs_self _).trans (((f + g).le_opNorm x).trans_eq (by rw [hx1, mul_one]))
    linarith
  rw [mem_ball, dist_eq_norm, norm_sub_rev]
  exact hfg_lt.trans_le (min_le_left ε 1)

/-- The plane `(Fin 2 → ℝ)` with the supremum norm fails the Mazur intersection property. -/
theorem not_hasMazurIntersectionProperty_pi_fin_two :
    ¬ HasMazurIntersectionProperty (Fin 2 → ℝ) := by
  intro hMIP
  let f : StrongDual ℝ (Fin 2 → ℝ) :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
  have hf_le : ‖f‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp only [f, smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      one_mul, Real.norm_eq_abs]
    have h0 : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
    have h1 : |v 1| ≤ ‖v‖ := norm_le_pi_norm v 1
    rw [abs_mul, abs_of_pos (by norm_num)]
    linarith [abs_add_le (v 0) (v 1)]
  have hf_ge : 1 ≤ ‖f‖ := by
    let u : Fin 2 → ℝ := fun _ ↦ 1
    have hu : ‖u‖ ≤ 1 := pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun _ ↦ by norm_num
    have hfu : f u = 1 := by simp [f, u]; norm_num
    have h1 := (le_abs_self (f u)).trans (f.le_opNorm u)
    have h2 : ‖f‖ * ‖u‖ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg f)
    linarith
  have hsem := hasMazurIntersectionProperty_iff_forall_isWeakStarSemidentingPoint.mp hMIP f
    (le_antisymm hf_le hf_ge)
  rw [isWeakStarSemidentingPoint_def] at hsem
  obtain ⟨x, α, hx1, -, hα1, hslice⟩ := hsem.2 (1 / 2) (by norm_num)
  have hex : ∃ i : Fin 2, ‖x i‖ = 1 := by
    by_contra hnot
    have h0 : |x 0| < 1 := lt_of_le_of_ne (by simpa [hx1] using norm_le_pi_norm x 0)
      fun h ↦ hnot ⟨0, by simpa [Real.norm_eq_abs] using h⟩
    have h1 : |x 1| < 1 := lt_of_le_of_ne (by simpa [hx1] using norm_le_pi_norm x 1)
      fun h ↦ hnot ⟨1, by simpa [Real.norm_eq_abs] using h⟩
    have hxm : ‖x‖ ≤ max |x 0| |x 1| := pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i ↦ by
      fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    linarith [max_lt h0 h1]
  obtain ⟨i, hi⟩ := hex
  rw [Real.norm_eq_abs] at hi
  set s : ℝ := if 0 ≤ x i then 1 else -1
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_xi : s * x i = 1 := by
    dsimp [s]
    split_ifs with h
    · simpa [abs_of_nonneg h] using hi
    · linarith [show -x i = 1 by simpa [abs_of_neg (not_le.mp h)] using hi]
  let g : StrongDual ℝ (Fin 2 → ℝ) :=
    s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hg1 : ‖g‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp only [g, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, one_mul,
      Real.norm_eq_abs, abs_mul, hs_abs]
    exact norm_le_pi_norm v i
  have hgf : ‖g - f‖ < 1 / 2 :=
    mem_ball_iff_norm.mp (hslice (mem_weakStarUnitBallSlice_iff.mpr
      ⟨hg1, by simpa [g, hs_xi] using hα1⟩))
  let w : Fin 2 → ℝ := fun j ↦ if j = i then s else -s
  have hw1 : ‖w‖ ≤ 1 := pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun j ↦ by
    dsimp [w]; split_ifs <;> simp [hs_abs]
  have hgw : g w = 1 := by
    simp only [g, w, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, ↓reduceIte]
    dsimp [s]; split_ifs <;> norm_num
  have hfw : f w = 0 := by
    simp only [f, w, smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    fin_cases i <;> simp
  have hcontra : (1 : ℝ) ≤ ‖g - f‖ :=
    (by simp [hgw, hfw] : (1 : ℝ) = |(g - f) w|).trans_le
      (((g - f).le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg _) hw1))
  linarith

end Witnesses

end NormedSpace
