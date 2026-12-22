module

public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Hartogs Figures and Shilov Maximum Principle on Polydiscs

This module establishes the distinguished-boundary (Shilov) maximum modulus principle on polydiscs
and the Hartogs figure extension theorem in `ℂ × (Fin n → ℂ)`: Euclidean Hartogs figures
`Complex.hartogsFigure` inside ambient disc-products `Complex.hartogsAmbient`, openness and
connectedness, the explicit Cauchy contour extension operator `Complex.hartogsFigureExtend`,
analyticity, uniqueness, uniform norm preservation, and scalar range preservation.

## Main declarations

* `Complex.norm_le_of_forall_mem_pi_sphere_of_differentiableAt_update`,
  `Complex.norm_le_of_forall_mem_pi_sphere_of_differentiableOn_closedBall`,
  `Complex.norm_le_of_forall_mem_pi_sphere_of_differentiableOn`: Shilov boundary maximum principle.
* `Complex.hartogsFigure`, `Complex.hartogsAmbient`: Hartogs figures and ambient products in
  `ℂ × (Fin n → ℂ)`, with `@[simp]` membership lemmas and strict-inclusion witnesses.
* `Complex.isOpen_hartogsFigure`, `Complex.isConnected_hartogsFigure`,
  `Complex.isOpen_hartogsAmbient`, `Complex.isConnected_hartogsAmbient`: topological properties.
* `Complex.hartogsFigureExtend`, `Complex.analyticOnNhd_hartogsFigureExtend`,
  `Complex.differentiableOn_hartogsFigureExtend`, `Complex.eqOn_hartogsFigureExtend`,
  `Complex.eqOn_hartogsAmbient_of_eqOn_hartogsFigure`,
  `Complex.exists_differentiableOn_hartogsAmbient_eqOn`,
  `Complex.norm_le_on_hartogsAmbient_of_eqOn_hartogsFigure`,
  `Complex.norm_hartogsFigureExtend_le`,
  `Complex.image_hartogsAmbient_eq_image_hartogsFigure_of_eqOn`,
  `Complex.image_hartogsFigureExtend_eq`: Hartogs figure holomorphic extension, uniqueness, norm
  preservation, and scalar range equality.
-/

public section

open Metric Set
open scoped Topology

namespace Complex

/-! ### Distinguished boundary maximum principle on polydiscs -/

section ShilovMaximumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

/-- **Distinguished boundary maximum principle on polydiscs** (for separately complex-differentiable
maps). If `0 < R j` for all `j`, `f : (Fin n → ℂ) → E` is continuous on
`∏ j, closedBall (c j) (R j)`
and complex differentiable in each coordinate `j` separately whenever `z j ∈ ball (c j) (R j)`, then
any norm bound `‖f ζ‖ ≤ M` on `∏ j, sphere (c j) (R j)` holds throughout the closed polydisc. -/
theorem norm_le_of_forall_mem_pi_sphere_of_differentiableAt_update
    {f : (Fin n → ℂ) → E} {c : Fin n → ℂ} {R : Fin n → ℝ} {M : ℝ} (hR : ∀ j, 0 < R j)
    (hc : ContinuousOn f (univ.pi fun j ↦ closedBall (c j) (R j)))
    (hd : ∀ z ∈ univ.pi (fun j ↦ closedBall (c j) (R j)), ∀ j, z j ∈ ball (c j) (R j) →
      DifferentiableAt ℂ (fun x ↦ f (Function.update z j x)) (z j))
    (hM : ∀ ζ ∈ univ.pi (fun j ↦ sphere (c j) (R j)), ‖f ζ‖ ≤ M)
    {w : Fin n → ℂ} (hw : w ∈ univ.pi fun j ↦ closedBall (c j) (R j)) : ‖f w‖ ≤ M := by
  induction n with
  | zero => exact hM w (mem_univ_pi.mpr fun j ↦ Fin.elim0 j)
  | succ n ih =>
    have hcons : ∀ x ∈ closedBall (c 0) (R 0),
        ∀ y ∈ univ.pi (fun j ↦ closedBall (Fin.tail c j) (Fin.tail R j)),
        (Fin.cons x y : Fin (n + 1) → ℂ) ∈ univ.pi fun j ↦ closedBall (c j) (R j) := by
      intro x hx y hy; rw [mem_univ_pi, Fin.forall_fin_succ]
      exact ⟨hx, fun j ↦ mem_univ_pi.mp hy j⟩
    have hwt : Fin.tail w ∈ univ.pi fun j ↦ closedBall (Fin.tail c j) (Fin.tail R j) :=
      mem_univ_pi.mpr fun j ↦ mem_univ_pi.mp hw j.succ
    have hslice : ∀ ζ₀ ∈ sphere (c 0) (R 0), ‖f (Fin.cons ζ₀ (Fin.tail w))‖ ≤ M := fun ζ₀ hζ₀ ↦ by
      refine ih (f := fun y ↦ f (Fin.cons ζ₀ y)) (fun j ↦ hR j.succ)
        (hc.comp (by fun_prop) fun y hy ↦ hcons ζ₀ (sphere_subset_closedBall hζ₀) y hy)
        (fun y hy j hyj ↦ ?_) (fun ζ' hζ' ↦ ?_) hwt
      · simpa only [Fin.cons_update, Fin.cons_succ] using
          hd (Fin.cons ζ₀ y) (hcons ζ₀ (sphere_subset_closedBall hζ₀) y hy) j.succ hyj
      · refine hM (Fin.cons ζ₀ ζ') ?_; rw [mem_univ_pi, Fin.forall_fin_succ]
        exact ⟨hζ₀, fun j ↦ mem_univ_pi.mp hζ' j⟩
    let g : ℂ → E := fun x ↦ f (Fin.cons x (Fin.tail w))
    have hg_diff : DiffContOnCl ℂ g (ball (c 0) (R 0)) := by
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · have hx' : DifferentiableAt ℂ g x := by
          simpa only [g, Fin.update_cons_zero, Fin.cons_zero] using
            hd (Fin.cons x (Fin.tail w)) (hcons x (ball_subset_closedBall hx) _ hwt) 0 hx
        exact hx'.differentiableWithinAt
      · rw [closure_ball (c 0) (hR 0).ne']
        exact hc.comp (by fun_prop) fun x hx ↦ hcons x hx (Fin.tail w) hwt
    have hw₀ : w 0 ∈ closure (ball (c 0) (R 0)) :=
      (closure_ball (c 0) (hR 0).ne').symm ▸ mem_univ_pi.mp hw 0
    simpa only [g, Fin.cons_self_tail] using norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hg_diff (fun x hx ↦ hslice x (by rwa [frontier_ball (c 0) (hR 0).ne'] at hx)) hw₀

/-- **Distinguished boundary maximum principle on polydiscs** (for maps complex differentiable on
the closed polydisc). -/
theorem norm_le_of_forall_mem_pi_sphere_of_differentiableOn_closedBall
    {f : (Fin n → ℂ) → E} {c : Fin n → ℂ} {R : Fin n → ℝ} {M : ℝ} (hR : ∀ j, 0 < R j)
    (hf : DifferentiableOn ℂ f (univ.pi fun j ↦ closedBall (c j) (R j)))
    (hM : ∀ ζ ∈ univ.pi (fun j ↦ sphere (c j) (R j)), ‖f ζ‖ ≤ M)
    {w : Fin n → ℂ} (hw : w ∈ univ.pi fun j ↦ closedBall (c j) (R j)) : ‖f w‖ ≤ M := by
  refine norm_le_of_forall_mem_pi_sphere_of_differentiableAt_update hR hf.continuousOn
    (fun z hz j hzj ↦ ?_) hM hw
  exact ((hf z hz).comp_update j (t := closedBall (c j) (R j)) fun x hx ↦
    mem_univ_pi.mpr fun k ↦ by
      rcases eq_or_ne k j with rfl | hkj
      · simpa using hx
      · simpa [hkj] using mem_univ_pi.mp hz k).differentiableAt (closedBall_mem_nhds_of_mem hzj)

/-- **Distinguished boundary maximum principle on polydiscs** (for maps complex differentiable on a
set `U` containing the closed polydisc). -/
theorem norm_le_of_forall_mem_pi_sphere_of_differentiableOn
    {f : (Fin n → ℂ) → E} {U : Set (Fin n → ℂ)} {c : Fin n → ℂ} {R : Fin n → ℝ} {M : ℝ}
    (hR : ∀ j, 0 < R j) (hf : DifferentiableOn ℂ f U)
    (hU : (univ.pi fun j ↦ closedBall (c j) (R j)) ⊆ U)
    (hM : ∀ ζ ∈ univ.pi (fun j ↦ sphere (c j) (R j)), ‖f ζ‖ ≤ M)
    {w : Fin n → ℂ} (hw : w ∈ univ.pi fun j ↦ closedBall (c j) (R j)) : ‖f w‖ ≤ M :=
  norm_le_of_forall_mem_pi_sphere_of_differentiableOn_closedBall hR (hf.mono hU) hM hw

end ShilovMaximumPrinciple

/-! ### Hartogs figures and ambient products in `ℂ × (Fin n → ℂ)` -/

section HartogsFigureDefs

variable {n : ℕ} {c₀ : ℂ} {r₀ R₀ : ℝ} {V W : Set (Fin n → ℂ)}

/-- The **Hartogs figure** `({z₀ : ℂ | r₀ < ‖z₀ - c₀‖ ∧ ‖z₀ - c₀‖ < R₀} ×ˢ V) ∪ (ball c₀ R₀ ×ˢ W)`
in `ℂ × (Fin n → ℂ)`. -/
noncomputable def hartogsFigure (c₀ : ℂ) (r₀ R₀ : ℝ) (V W : Set (Fin n → ℂ)) :
    Set (ℂ × (Fin n → ℂ)) :=
  ({z₀ : ℂ | r₀ < ‖z₀ - c₀‖ ∧ ‖z₀ - c₀‖ < R₀} ×ˢ V) ∪ (ball c₀ R₀ ×ˢ W)

/-- The **ambient product** `ball c₀ R₀ ×ˢ V` in `ℂ × (Fin n → ℂ)`. -/
noncomputable def hartogsAmbient (c₀ : ℂ) (R₀ : ℝ) (V : Set (Fin n → ℂ)) :
    Set (ℂ × (Fin n → ℂ)) :=
  ball c₀ R₀ ×ˢ V

/-- Explicit set-theoretic formula for `hartogsFigure`. -/
theorem hartogsFigure_def (c₀ : ℂ) (r₀ R₀ : ℝ) (V W : Set (Fin n → ℂ)) :
    hartogsFigure c₀ r₀ R₀ V W =
      ({z₀ : ℂ | r₀ < ‖z₀ - c₀‖ ∧ ‖z₀ - c₀‖ < R₀} ×ˢ V) ∪ (ball c₀ R₀ ×ˢ W) := by rfl

/-- Explicit set-theoretic formula for `hartogsAmbient`. -/
theorem hartogsAmbient_def (c₀ : ℂ) (R₀ : ℝ) (V : Set (Fin n → ℂ)) :
    hartogsAmbient c₀ R₀ V = ball c₀ R₀ ×ˢ V := by rfl

/-- Membership characterization of `Complex.hartogsFigure`. -/
@[simp, grind =]
theorem mem_hartogsFigure_iff {z : ℂ × (Fin n → ℂ)} :
    z ∈ hartogsFigure c₀ r₀ R₀ V W ↔
      ((r₀ < ‖z.1 - c₀‖ ∧ ‖z.1 - c₀‖ < R₀) ∧ z.2 ∈ V) ∨ (z.1 ∈ ball c₀ R₀ ∧ z.2 ∈ W) := by rfl

/-- Membership characterization of `Complex.hartogsAmbient`. -/
@[simp, grind =]
theorem mem_hartogsAmbient_iff {z : ℂ × (Fin n → ℂ)} :
    z ∈ hartogsAmbient c₀ R₀ V ↔ z.1 ∈ ball c₀ R₀ ∧ z.2 ∈ V := by rfl

/-- The annulus-product piece is contained in `Complex.hartogsFigure`. -/
theorem annulus_prod_subset_hartogsFigure :
    {z₀ : ℂ | r₀ < ‖z₀ - c₀‖ ∧ ‖z₀ - c₀‖ < R₀} ×ˢ V ⊆ hartogsFigure c₀ r₀ R₀ V W := by
  rw [hartogsFigure_def]; exact subset_union_left

/-- The ball-product piece `ball c₀ R₀ ×ˢ W` is contained in `Complex.hartogsFigure`. -/
theorem ball_prod_subset_hartogsFigure :
    ball c₀ R₀ ×ˢ W ⊆ hartogsFigure c₀ r₀ R₀ V W := by
  rw [hartogsFigure_def]; exact subset_union_right

/-- Whenever `W ⊆ V`, `hartogsFigure c₀ r₀ R₀ V W` lies inside `hartogsAmbient c₀ R₀ V`. -/
theorem hartogsFigure_subset_hartogsAmbient (hWV : W ⊆ V) :
    hartogsFigure c₀ r₀ R₀ V W ⊆ hartogsAmbient c₀ R₀ V := fun z hz ↦ by
  rcases mem_hartogsFigure_iff.mp hz with ⟨⟨-, hzR⟩, hzV⟩ | ⟨hzR, hzW⟩
  · exact mem_hartogsAmbient_iff.mpr ⟨mem_ball_iff_norm.mpr hzR, hzV⟩
  · exact mem_hartogsAmbient_iff.mpr ⟨hzR, hWV hzW⟩

private lemma annulus_nonempty (c₀ : ℂ) (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀) :
    {z₀ : ℂ | r₀ < ‖z₀ - c₀‖ ∧ ‖z₀ - c₀‖ < R₀}.Nonempty := by
  refine ⟨c₀ + ((r₀ + R₀) / 2 : ℝ), ?_⟩
  have hpos : 0 < (r₀ + R₀) / 2 := by linarith
  simp only [Set.mem_ofPred_eq, add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  constructor <;> linarith

/-- When `0 ≤ r₀ < R₀` and `V` is nonempty, `hartogsFigure c₀ r₀ R₀ V W` is nonempty. -/
theorem hartogsFigure_nonempty (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀) (hV : V.Nonempty) :
    (hartogsFigure c₀ r₀ R₀ V W).Nonempty :=
  ((annulus_nonempty c₀ hr₀ hrR).prod hV).mono annulus_prod_subset_hartogsFigure

/-- When `0 ≤ r₀ < R₀` and `W ⊂ V`, `hartogsAmbient c₀ R₀ V \ hartogsFigure c₀ r₀ R₀ V W` is
nonempty. -/
theorem hartogsAmbient_diff_hartogsFigure_nonempty (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀) (hWV : W ⊂ V) :
    (hartogsAmbient c₀ R₀ V \ hartogsFigure c₀ r₀ R₀ V W).Nonempty := by
  obtain ⟨v, hvV, hvW⟩ := exists_of_ssubset hWV
  refine ⟨(c₀, v), mem_hartogsAmbient_iff.mpr ⟨mem_ball_self (hr₀.trans_lt hrR), hvV⟩, fun hz ↦ ?_⟩
  rcases mem_hartogsFigure_iff.mp hz with ⟨⟨hlt, -⟩, -⟩ | ⟨-, hvW'⟩
  · simp only [sub_self, norm_zero] at hlt; linarith
  · exact hvW hvW'

/-- When `0 ≤ r₀ < R₀` and `W ⊂ V`, the Hartogs figure is a strict subset of `hartogsAmbient`. -/
theorem hartogsFigure_ssubset_hartogsAmbient (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀) (hWV : W ⊂ V) :
    hartogsFigure c₀ r₀ R₀ V W ⊂ hartogsAmbient c₀ R₀ V :=
  ssubset_iff_subset_not_subset.mpr ⟨hartogsFigure_subset_hartogsAmbient hWV.subset, fun hsub ↦ by
    obtain ⟨z, hzA, hzH⟩ := hartogsAmbient_diff_hartogsFigure_nonempty hr₀ hrR hWV
    exact hzH (hsub hzA)⟩

/-- Nontrivial positive and negative membership witness on `ℂ × (Fin (n + 1) → ℂ)` for
`V = ball 0 2` and `W = ball 0 1`. -/
theorem exists_mem_hartogsFigure_and_mem_hartogsAmbient_diff (n : ℕ) :
    ∃ p q : ℂ × (Fin (n + 1) → ℂ),
      p ∈ hartogsFigure 0 (1 / 2) 1 (ball 0 2) (ball 0 1) ∧
      q ∈ hartogsAmbient 0 1 (ball 0 2) ∧
      q ∉ hartogsFigure 0 (1 / 2) 1 (ball 0 2) (ball 0 1) := by
  have hWV : (ball (0 : Fin (n + 1) → ℂ) 1) ⊂ ball 0 2 := by
    refine ssubset_iff_subset_not_subset.mpr ⟨ball_subset_ball (by norm_num), fun hsub ↦ ?_⟩
    let u : Fin (n + 1) → ℂ := fun _ ↦ 1
    have hmem : u ∈ ball (0 : Fin (n + 1) → ℂ) 2 := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 2)]; intro j; simp [u]
    have hnot : u ∉ ball (0 : Fin (n + 1) → ℂ) 1 := by
      rw [mem_ball_zero_iff]; have h1 : ‖u 0‖ ≤ ‖u‖ := norm_le_pi_norm u 0
      simp only [u, norm_one] at h1; linarith
    exact hnot (hsub hmem)
  obtain ⟨p, hp⟩ := hartogsFigure_nonempty (c₀ := 0) (W := ball 0 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (nonempty_ball.mpr (by norm_num : (0 : ℝ) < 2))
  obtain ⟨q, hqA, hqH⟩ := hartogsAmbient_diff_hartogsFigure_nonempty (c₀ := 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hWV
  exact ⟨p, q, hp, hqA, hqH⟩

end HartogsFigureDefs

/-! ### Openness, connectedness, and Cauchy extension on Hartogs figures -/

section HartogsFigureTopology

variable {n : ℕ} {c₀ : ℂ} {r₀ R₀ : ℝ} {V W : Set (Fin n → ℂ)}

private lemma isOpen_annulus (c₀ : ℂ) (r₀ R₀ : ℝ) :
    IsOpen {z₀ : ℂ | r₀ < ‖z₀ - c₀‖ ∧ ‖z₀ - c₀‖ < R₀} :=
  isOpen_Ioo.preimage ((continuous_id.sub continuous_const).norm)

private lemma isConnected_annulus (c₀ : ℂ) (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀) :
    IsConnected {z₀ : ℂ | r₀ < ‖z₀ - c₀‖ ∧ ‖z₀ - c₀‖ < R₀} := by
  have heq : {z₀ : ℂ | r₀ < ‖z₀ - c₀‖ ∧ ‖z₀ - c₀‖ < R₀} =
      (fun w : ℂ ↦ w + c₀) '' (ball (0 : ℂ) R₀ \ closedBall 0 r₀) := by
    ext z₀
    simp only [Set.mem_ofPred_eq, mem_image, Set.mem_sdiff, mem_ball_zero_iff,
      mem_closedBall_zero_iff, not_le]
    exact ⟨fun h ↦ ⟨z₀ - c₀, ⟨h.2, h.1⟩, sub_add_cancel z₀ c₀⟩,
      by rintro ⟨w, ⟨hwR, hwr⟩, rfl⟩; simpa only [add_sub_cancel_right] using ⟨hwr, hwR⟩⟩
  refine ⟨annulus_nonempty c₀ hr₀ hrR, ?_⟩; rw [heq]
  exact (TauCeti.Complex.isPreconnected_ball_diff_closedBall hr₀ R₀).image _ (by fun_prop)

/-- If `V` and `W` are open subsets of `Fin n → ℂ`, then `hartogsFigure c₀ r₀ R₀ V W` is open. -/
theorem isOpen_hartogsFigure (hVo : IsOpen V) (hWo : IsOpen W) :
    IsOpen (hartogsFigure c₀ r₀ R₀ V W) := by
  rw [hartogsFigure_def]; exact ((isOpen_annulus c₀ r₀ R₀).prod hVo).union (isOpen_ball.prod hWo)

/-- If `V` is open in `Fin n → ℂ`, then `hartogsAmbient c₀ R₀ V` is open. -/
theorem isOpen_hartogsAmbient (hVo : IsOpen V) : IsOpen (hartogsAmbient c₀ R₀ V) := by
  rw [hartogsAmbient_def]; exact isOpen_ball.prod hVo

/-- If `0 < R₀` and `V` is connected, then `hartogsAmbient c₀ R₀ V` is connected. -/
theorem isConnected_hartogsAmbient (hR₀ : 0 < R₀) (hVc : IsConnected V) :
    IsConnected (hartogsAmbient c₀ R₀ V) := by
  rw [hartogsAmbient_def]; exact ((convex_ball c₀ R₀).isConnected (nonempty_ball.mpr hR₀)).prod hVc

/-- If `0 ≤ r₀ < R₀`, `V` is connected, and `W ⊆ V` is nonempty, then
`hartogsFigure c₀ r₀ R₀ V W` is connected (without requiring `W` itself to be connected). -/
theorem isConnected_hartogsFigure
    (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀) (hVc : IsConnected V) (hWne : W.Nonempty) (hWV : W ⊆ V) :
    IsConnected (hartogsFigure c₀ r₀ R₀ V W) := by
  set H := hartogsFigure c₀ r₀ R₀ V W
  have hA := isConnected_annulus c₀ hr₀ hrR
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  obtain ⟨w₀, hw₀⟩ := id hWne
  refine ⟨⟨(a₀, w₀), annulus_prod_subset_hartogsFigure ⟨ha₀, hWV hw₀⟩⟩, ?_⟩
  have hAV : {z₀ : ℂ | r₀ < ‖z₀ - c₀‖ ∧ ‖z₀ - c₀‖ < R₀} ×ˢ V ⊆
      connectedComponentIn H (a₀, w₀) :=
    (hA.prod hVc).isPreconnected.subset_connectedComponentIn (mk_mem_prod ha₀ (hWV hw₀))
      annulus_prod_subset_hartogsFigure
  have hsub : H ⊆ connectedComponentIn H (a₀, w₀) := fun z hz ↦ by
    rcases mem_hartogsFigure_iff.mp hz with hzAV | ⟨hz₁, hz₂⟩
    · exact hAV hzAV
    · have hslice : IsPreconnected (ball c₀ R₀ ×ˢ ({z.2} : Set (Fin n → ℂ))) :=
        (convex_ball c₀ R₀).isPreconnected.prod isPreconnected_singleton
      have hslice_sub : ball c₀ R₀ ×ˢ ({z.2} : Set (Fin n → ℂ)) ⊆ H :=
        (prod_mono Subset.rfl (singleton_subset_iff.mpr hz₂)).trans ball_prod_subset_hartogsFigure
      rw [← (connectedComponentIn_eq (hAV (mk_mem_prod ha₀ (hWV hz₂)))).symm]
      exact hslice.subset_connectedComponentIn
        (mk_mem_prod (mem_ball_iff_norm.mpr ha₀.2) (mem_singleton z.2))
        hslice_sub (mk_mem_prod hz₁ (mem_singleton z.2))
  exact Subset.antisymm (connectedComponentIn_subset H (a₀, w₀)) hsub ▸
    isPreconnected_connectedComponentIn

end HartogsFigureTopology

section HartogsFigureExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
  {c₀ : ℂ} {r₀ R₀ : ℝ} {V W : Set (Fin n → ℂ)}

private noncomputable def hartogsCircleAux (c₀ : ℂ) (ρ : ℝ)
    (f : ℂ × (Fin n → ℂ) → E) (z : ℂ × (Fin n → ℂ)) : E :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(c₀, ρ), (ζ - z.1)⁻¹ • f (ζ, z.2)

/-- Explicit **Hartogs figure extension operator**: evaluates the one-variable Cauchy integral of
`ζ ↦ f (ζ, z.2)` around `c₀` at adaptive radius `(max r₀ ‖z.1 - c₀‖ + R₀) / 2`. -/
noncomputable def hartogsFigureExtend (c₀ : ℂ) (r₀ R₀ : ℝ)
    (f : ℂ × (Fin n → ℂ) → E) (z : ℂ × (Fin n → ℂ)) : E :=
  (2 * Real.pi * I : ℂ)⁻¹ •
    ∮ ζ in C(c₀, (max r₀ ‖z.1 - c₀‖ + R₀) / 2), (ζ - z.1)⁻¹ • f (ζ, z.2)

/-- Definitional unfolding of `Complex.hartogsFigureExtend`. -/
theorem hartogsFigureExtend_def (c₀ : ℂ) (r₀ R₀ : ℝ) (f : ℂ × (Fin n → ℂ) → E) :
    hartogsFigureExtend c₀ r₀ R₀ f = fun z ↦
      (2 * Real.pi * I : ℂ)⁻¹ •
        ∮ ζ in C(c₀, (max r₀ ‖z.1 - c₀‖ + R₀) / 2), (ζ - z.1)⁻¹ • f (ζ, z.2) := by rfl

/-- Pointwise evaluation formula for `Complex.hartogsFigureExtend`. -/
theorem hartogsFigureExtend_apply (c₀ : ℂ) (r₀ R₀ : ℝ)
    (f : ℂ × (Fin n → ℂ) → E) (z : ℂ × (Fin n → ℂ)) :
    hartogsFigureExtend c₀ r₀ R₀ f z =
      (2 * Real.pi * I : ℂ)⁻¹ •
        ∮ ζ in C(c₀, (max r₀ ‖z.1 - c₀‖ + R₀) / 2), (ζ - z.1)⁻¹ • f (ζ, z.2) := by rfl

/-- The Hartogs figure extension of the zero function is zero. -/
@[simp, grind =]
theorem hartogsFigureExtend_zero (c₀ : ℂ) (r₀ R₀ : ℝ) :
    hartogsFigureExtend c₀ r₀ R₀ (0 : ℂ × (Fin n → ℂ) → E) = 0 := by
  ext z; simp [hartogsFigureExtend, circleIntegral]

private lemma adaptiveRadius_bounds {z₀ : ℂ}
    (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀) (hz₀ : ‖z₀ - c₀‖ < R₀) :
    0 < (max r₀ ‖z₀ - c₀‖ + R₀) / 2 ∧ r₀ < (max r₀ ‖z₀ - c₀‖ + R₀) / 2 ∧
      (max r₀ ‖z₀ - c₀‖ + R₀) / 2 < R₀ ∧ ‖z₀ - c₀‖ < (max r₀ ‖z₀ - c₀‖ + R₀) / 2 := by
  have hmax : max r₀ ‖z₀ - c₀‖ < R₀ := max_lt hrR hz₀
  have hle₁ : r₀ ≤ max r₀ ‖z₀ - c₀‖ := le_max_left _ _
  have hle₂ : ‖z₀ - c₀‖ ≤ max r₀ ‖z₀ - c₀‖ := le_max_right _ _
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma diffContOnCl_slice {ρ : ℝ} {S : Set (ℂ × (Fin n → ℂ))}
    {F : ℂ × (Fin n → ℂ) → E} {z' : Fin n → ℂ}
    (hρ_pos : 0 < ρ) (hρR : ρ < R₀) (hF : DifferentiableOn ℂ F S)
    (hsub : ∀ ζ ∈ ball c₀ R₀, (ζ, z') ∈ S) :
    DiffContOnCl ℂ (fun ζ ↦ F (ζ, z')) (ball c₀ ρ) := by
  have hg : DifferentiableOn ℂ (fun ζ ↦ F (ζ, z')) (ball c₀ R₀) :=
    hF.comp (differentiable_id.prodMk (differentiable_const z')).differentiableOn hsub
  refine ⟨hg.mono (ball_subset_ball hρR.le), ?_⟩
  rw [closure_ball c₀ hρ_pos.ne']
  exact (hg.mono (closedBall_subset_ball hρR)).continuousOn

/-- Uniform norm bound preservation across a Hartogs figure for any holomorphic extension `F` on
`hartogsAmbient c₀ R₀ V`. -/
theorem norm_le_on_hartogsAmbient_of_eqOn_hartogsFigure {M : ℝ} {f F : ℂ × (Fin n → ℂ) → E}
    (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀) (hFd : DifferentiableOn ℂ F (hartogsAmbient c₀ R₀ V))
    (hEq : EqOn F f (hartogsFigure c₀ r₀ R₀ V W))
    (hM : ∀ z ∈ hartogsFigure c₀ r₀ R₀ V W, ‖f z‖ ≤ M)
    {z : ℂ × (Fin n → ℂ)} (hz : z ∈ hartogsAmbient c₀ R₀ V) : ‖F z‖ ≤ M := by
  rcases mem_hartogsAmbient_iff.mp hz with ⟨hz₁, hz₂⟩
  obtain ⟨hρ_pos, hrρ, hρR, hzρ⟩ := adaptiveRadius_bounds hr₀ hrR (mem_ball_iff_norm.mp hz₁)
  have hg_dc := diffContOnCl_slice hρ_pos hρR hFd fun ζ hζ ↦ mem_hartogsAmbient_iff.mpr ⟨hζ, hz₂⟩
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg_dc (fun ζ hζ ↦ ?_)
    (subset_closure (mem_ball_iff_norm.mpr hzρ))
  rw [frontier_ball c₀ hρ_pos.ne', mem_sphere_iff_norm] at hζ
  have hmem : (ζ, z.2) ∈ hartogsFigure c₀ r₀ R₀ V W :=
    annulus_prod_subset_hartogsFigure ⟨⟨hζ ▸ hrρ, hζ ▸ hρR⟩, hz₂⟩
  simpa only [hEq hmem] using hM (ζ, z.2) hmem

section CompleteSpace

variable [CompleteSpace E]

private lemma analyticOnNhd_hartogsCircleAux {ρ : ℝ} {f : ℂ × (Fin n → ℂ) → E}
    (hr₀ : 0 ≤ r₀) (hrρ : r₀ < ρ) (hρR : ρ < R₀) (hVo : IsOpen V) (hWo : IsOpen W)
    (hf : DifferentiableOn ℂ f (hartogsFigure c₀ r₀ R₀ V W)) :
    AnalyticOnNhd ℂ (hartogsCircleAux c₀ ρ f) (ball c₀ ρ ×ˢ V) := by
  have hfa := hf.analyticOnNhd_of_finiteDimensional (isOpen_hartogsFigure hVo hWo)
  have hρ_pos : 0 < ρ := hr₀.trans_lt hrρ
  intro z hz
  refine (TauCeti.analyticAt_circleIntegral
    (f := fun y : (ℂ × (Fin n → ℂ)) × ℂ ↦ (y.2 - y.1.1)⁻¹ • f (y.2, y.1.2))
    fun ζ hζ ↦ ?_).const_smul
  rw [abs_of_pos hρ_pos] at hζ
  have hζ_norm : ‖ζ - c₀‖ = ρ := mem_sphere_iff_norm.mp hζ
  have hne : ζ - z.1 ≠ 0 := sub_ne_zero.mpr fun heq ↦
    (heq ▸ mem_ball_iff_norm.mp hz.1).ne hζ_norm
  refine ((analyticAt_snd.sub (analyticAt_fst.comp analyticAt_fst)).inv hne).smul ?_
  have hmem : (ζ, z.2) ∈ hartogsFigure c₀ r₀ R₀ V W :=
    annulus_prod_subset_hartogsFigure ⟨⟨hζ_norm ▸ hrρ, hζ_norm ▸ hρR⟩, hz.2⟩
  exact (hfa (ζ, z.2) hmem).comp_of_eq
    (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst)) rfl

private lemma eqOn_hartogsCircleAux_ball_prod {ρ : ℝ} {f : ℂ × (Fin n → ℂ) → E}
    (hρR : ρ < R₀) (hf : DifferentiableOn ℂ f (hartogsFigure c₀ r₀ R₀ V W)) :
    EqOn (hartogsCircleAux c₀ ρ f) f (ball c₀ ρ ×ˢ W) := by
  rintro ⟨z₀, z'⟩ ⟨hz₀, hz'⟩
  have hcauchy := (diffContOnCl_slice (pos_of_mem_ball hz₀) hρR hf
    fun ζ hζ ↦ ball_prod_subset_hartogsFigure ⟨hζ, hz'⟩).circleIntegral_sub_inv_smul hz₀
  simp only [hartogsCircleAux] at hcauchy ⊢
  rw [hcauchy, inv_smul_smul₀ two_pi_I_ne_zero]

private lemma eqOn_hartogsCircleAux_of_le {ρ₁ ρ₂ : ℝ} {f : ℂ × (Fin n → ℂ) → E}
    (hr₀ : 0 ≤ r₀) (hrρ₁ : r₀ < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (hρ₂R : ρ₂ < R₀)
    (hVo : IsOpen V) (hVc : IsConnected V) (hWo : IsOpen W) (hWne : W.Nonempty) (hWV : W ⊆ V)
    (hf : DifferentiableOn ℂ f (hartogsFigure c₀ r₀ R₀ V W)) :
    EqOn (hartogsCircleAux c₀ ρ₁ f) (hartogsCircleAux c₀ ρ₂ f) (ball c₀ ρ₁ ×ˢ V) := by
  have h₁ := analyticOnNhd_hartogsCircleAux hr₀ hrρ₁ (hρ₁₂.trans_lt hρ₂R) hVo hWo hf
  have h₂ := (analyticOnNhd_hartogsCircleAux hr₀ (hrρ₁.trans_le hρ₁₂) hρ₂R hVo hWo hf).mono
    (prod_mono (ball_subset_ball hρ₁₂) Subset.rfl)
  obtain ⟨w₀, hw₀⟩ := id hWne
  have hρ₁_pos : 0 < ρ₁ := hr₀.trans_lt hrρ₁
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂
    ((convex_ball c₀ ρ₁).isPreconnected.prod hVc.isPreconnected)
    (mk_mem_prod (mem_ball_self hρ₁_pos) (hWV hw₀)) ?_
  filter_upwards [(isOpen_ball.prod hWo).mem_nhds (mk_mem_prod (mem_ball_self hρ₁_pos) hw₀)]
    with z hz
  rw [eqOn_hartogsCircleAux_ball_prod (hρ₁₂.trans_lt hρ₂R) hf hz,
    eqOn_hartogsCircleAux_ball_prod hρ₂R hf ⟨ball_subset_ball hρ₁₂ hz.1, hz.2⟩]

private lemma eqOn_hartogsFigureExtend_ball_prod {ρ : ℝ} {f : ℂ × (Fin n → ℂ) → E}
    (hr₀ : 0 ≤ r₀) (hrρ : r₀ < ρ) (hρR : ρ < R₀)
    (hVo : IsOpen V) (hVc : IsConnected V) (hWo : IsOpen W) (hWne : W.Nonempty) (hWV : W ⊆ V)
    (hf : DifferentiableOn ℂ f (hartogsFigure c₀ r₀ R₀ V W)) :
    EqOn (hartogsFigureExtend c₀ r₀ R₀ f) (hartogsCircleAux c₀ ρ f) (ball c₀ ρ ×ˢ V) := by
  intro z hz
  obtain ⟨-, hrρz, hρzR, hz_ρz⟩ :=
    adaptiveRadius_bounds hr₀ (hrρ.trans hρR) ((mem_ball_iff_norm.mp hz.1).trans hρR)
  change hartogsCircleAux c₀ ((max r₀ ‖z.1 - c₀‖ + R₀) / 2) f z = hartogsCircleAux c₀ ρ f z
  rcases le_total ((max r₀ ‖z.1 - c₀‖ + R₀) / 2) ρ with hle | hle
  · exact eqOn_hartogsCircleAux_of_le hr₀ hrρz hle hρR hVo hVc hWo hWne hWV hf
      ⟨mem_ball_iff_norm.mpr hz_ρz, hz.2⟩
  · exact (eqOn_hartogsCircleAux_of_le hr₀ hrρ hle hρzR hVo hVc hWo hWne hWV hf hz).symm

/-- `hartogsFigureExtend c₀ r₀ R₀ f` is complex-analytic on `hartogsAmbient c₀ R₀ V` whenever `f`
is complex differentiable on `hartogsFigure c₀ r₀ R₀ V W`. -/
theorem analyticOnNhd_hartogsFigureExtend {f : ℂ × (Fin n → ℂ) → E}
    (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀)
    (hVo : IsOpen V) (hVc : IsConnected V) (hWo : IsOpen W) (hWne : W.Nonempty) (hWV : W ⊆ V)
    (hf : DifferentiableOn ℂ f (hartogsFigure c₀ r₀ R₀ V W)) :
    AnalyticOnNhd ℂ (hartogsFigureExtend c₀ r₀ R₀ f) (hartogsAmbient c₀ R₀ V) := by
  intro z hz
  rcases mem_hartogsAmbient_iff.mp hz with ⟨hz₁, hz₂⟩
  obtain ⟨-, hrρ, hρR, hzρ⟩ := adaptiveRadius_bounds hr₀ hrR (mem_ball_iff_norm.mp hz₁)
  have hz_mem : z ∈ ball c₀ ((max r₀ ‖z.1 - c₀‖ + R₀) / 2) ×ˢ V := ⟨mem_ball_iff_norm.mpr hzρ, hz₂⟩
  refine (analyticOnNhd_hartogsCircleAux hr₀ hrρ hρR hVo hWo hf z hz_mem).congr ?_
  filter_upwards [(isOpen_ball.prod hVo).mem_nhds hz_mem] with w hw
  exact (eqOn_hartogsFigureExtend_ball_prod hr₀ hrρ hρR hVo hVc hWo hWne hWV hf hw).symm

/-- `hartogsFigureExtend c₀ r₀ R₀ f` is complex differentiable on `hartogsAmbient c₀ R₀ V`
whenever `f` is complex differentiable on `hartogsFigure c₀ r₀ R₀ V W`. -/
theorem differentiableOn_hartogsFigureExtend {f : ℂ × (Fin n → ℂ) → E}
    (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀)
    (hVo : IsOpen V) (hVc : IsConnected V) (hWo : IsOpen W) (hWne : W.Nonempty) (hWV : W ⊆ V)
    (hf : DifferentiableOn ℂ f (hartogsFigure c₀ r₀ R₀ V W)) :
    DifferentiableOn ℂ (hartogsFigureExtend c₀ r₀ R₀ f) (hartogsAmbient c₀ R₀ V) :=
  (analyticOnNhd_hartogsFigureExtend hr₀ hrR hVo hVc hWo hWne hWV hf).differentiableOn

/-- `hartogsFigureExtend c₀ r₀ R₀ f` agrees with `f` on `hartogsFigure c₀ r₀ R₀ V W`. -/
theorem eqOn_hartogsFigureExtend {f : ℂ × (Fin n → ℂ) → E}
    (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀)
    (hVo : IsOpen V) (hVc : IsConnected V) (hWo : IsOpen W) (hWne : W.Nonempty) (hWV : W ⊆ V)
    (hf : DifferentiableOn ℂ f (hartogsFigure c₀ r₀ R₀ V W)) :
    EqOn (hartogsFigureExtend c₀ r₀ R₀ f) f (hartogsFigure c₀ r₀ R₀ V W) := by
  have hExt := (analyticOnNhd_hartogsFigureExtend hr₀ hrR hVo hVc hWo hWne hWV hf).mono
    (hartogsFigure_subset_hartogsAmbient (r₀ := r₀) hWV)
  have hfa := hf.analyticOnNhd_of_finiteDimensional (isOpen_hartogsFigure hVo hWo)
  have hrρ : r₀ < (r₀ + R₀) / 2 := by linarith
  have hρR : (r₀ + R₀) / 2 < R₀ := by linarith
  obtain ⟨w₀, hw₀⟩ := id hWne
  have hc₀ : c₀ ∈ ball c₀ ((r₀ + R₀) / 2) := mem_ball_self (hr₀.trans_lt hrρ)
  have hp₀ : (c₀, w₀) ∈ hartogsFigure c₀ r₀ R₀ V W :=
    ball_prod_subset_hartogsFigure ⟨ball_subset_ball hρR.le hc₀, hw₀⟩
  refine hExt.eqOn_of_preconnected_of_eventuallyEq hfa
    (isConnected_hartogsFigure hr₀ hrR hVc hWne hWV).isPreconnected hp₀ ?_
  filter_upwards [(isOpen_ball.prod hWo).mem_nhds (mk_mem_prod hc₀ hw₀)] with z hz
  exact (eqOn_hartogsFigureExtend_ball_prod hr₀ hrρ hρR hVo hVc hWo hWne hWV hf
    ⟨hz.1, hWV hz.2⟩).trans (eqOn_hartogsCircleAux_ball_prod hρR hf hz)

/-- Uniqueness of holomorphic extensions from a Hartogs figure to `hartogsAmbient c₀ R₀ V`. -/
theorem eqOn_hartogsAmbient_of_eqOn_hartogsFigure {f F G : ℂ × (Fin n → ℂ) → E}
    (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀)
    (hVo : IsOpen V) (hVc : IsConnected V) (hWo : IsOpen W) (hWV : W ⊆ V)
    (hFd : DifferentiableOn ℂ F (hartogsAmbient c₀ R₀ V))
    (hGd : DifferentiableOn ℂ G (hartogsAmbient c₀ R₀ V))
    (hFf : EqOn F f (hartogsFigure c₀ r₀ R₀ V W))
    (hGf : EqOn G f (hartogsFigure c₀ r₀ R₀ V W)) :
    EqOn G F (hartogsAmbient c₀ R₀ V) := by
  have hFa := hFd.analyticOnNhd_of_finiteDimensional (isOpen_hartogsAmbient hVo)
  have hGa := hGd.analyticOnNhd_of_finiteDimensional (isOpen_hartogsAmbient hVo)
  obtain ⟨p₀, hp₀⟩ := hartogsFigure_nonempty (W := W) hr₀ hrR hVc.nonempty
  refine hGa.eqOn_of_preconnected_of_eventuallyEq hFa
    (isConnected_hartogsAmbient (hr₀.trans_lt hrR) hVc).isPreconnected
    (hartogsFigure_subset_hartogsAmbient hWV hp₀) ?_
  filter_upwards [(isOpen_hartogsFigure hVo hWo).mem_nhds hp₀] with z hz
  exact (hGf hz).trans (hFf hz).symm

/-- **Hartogs extension theorem on Hartogs figures**: every map `f : ℂ × (Fin n → ℂ) → E` into a
complex Banach space `E` complex differentiable on `hartogsFigure c₀ r₀ R₀ V W` admits a
holomorphic extension `F` on `hartogsAmbient c₀ R₀ V`, unique up to `Set.EqOn`. -/
theorem exists_differentiableOn_hartogsAmbient_eqOn {f : ℂ × (Fin n → ℂ) → E}
    (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀)
    (hVo : IsOpen V) (hVc : IsConnected V) (hWo : IsOpen W) (hWne : W.Nonempty) (hWV : W ⊆ V)
    (hf : DifferentiableOn ℂ f (hartogsFigure c₀ r₀ R₀ V W)) :
    ∃ F : ℂ × (Fin n → ℂ) → E, DifferentiableOn ℂ F (hartogsAmbient c₀ R₀ V) ∧
      EqOn F f (hartogsFigure c₀ r₀ R₀ V W) ∧
      ∀ G : ℂ × (Fin n → ℂ) → E, DifferentiableOn ℂ G (hartogsAmbient c₀ R₀ V) →
        EqOn G f (hartogsFigure c₀ r₀ R₀ V W) → EqOn G F (hartogsAmbient c₀ R₀ V) :=
  ⟨hartogsFigureExtend c₀ r₀ R₀ f,
    differentiableOn_hartogsFigureExtend hr₀ hrR hVo hVc hWo hWne hWV hf,
    eqOn_hartogsFigureExtend hr₀ hrR hVo hVc hWo hWne hWV hf, fun G hGd hGf ↦
      eqOn_hartogsAmbient_of_eqOn_hartogsFigure (G := G) hr₀ hrR hVo hVc hWo hWV
        (differentiableOn_hartogsFigureExtend hr₀ hrR hVo hVc hWo hWne hWV hf) hGd
        (eqOn_hartogsFigureExtend hr₀ hrR hVo hVc hWo hWne hWV hf) hGf⟩

/-- Norm bound preservation for `hartogsFigureExtend` across `hartogsAmbient c₀ R₀ V`. -/
theorem norm_hartogsFigureExtend_le {M : ℝ} {f : ℂ × (Fin n → ℂ) → E}
    (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀)
    (hVo : IsOpen V) (hVc : IsConnected V) (hWo : IsOpen W) (hWne : W.Nonempty) (hWV : W ⊆ V)
    (hf : DifferentiableOn ℂ f (hartogsFigure c₀ r₀ R₀ V W))
    (hM : ∀ z ∈ hartogsFigure c₀ r₀ R₀ V W, ‖f z‖ ≤ M)
    {z : ℂ × (Fin n → ℂ)} (hz : z ∈ hartogsAmbient c₀ R₀ V) :
    ‖hartogsFigureExtend c₀ r₀ R₀ f z‖ ≤ M :=
  norm_le_on_hartogsAmbient_of_eqOn_hartogsFigure hr₀ hrR
    (differentiableOn_hartogsFigureExtend hr₀ hrR hVo hVc hWo hWne hWV hf)
    (eqOn_hartogsFigureExtend hr₀ hrR hVo hVc hWo hWne hWV hf) hM hz

end CompleteSpace

/-- Range preservation for scalar holomorphic extensions on Hartogs figures: any complex
differentiable extension `F : ℂ × (Fin n → ℂ) → ℂ` on `hartogsAmbient c₀ R₀ V` agreeing with `f`
on `hartogsFigure c₀ r₀ R₀ V W` has the exact same image as `f` on `hartogsFigure`. -/
theorem image_hartogsAmbient_eq_image_hartogsFigure_of_eqOn {f F : ℂ × (Fin n → ℂ) → ℂ}
    (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀)
    (hVo : IsOpen V) (hVc : IsConnected V) (hWo : IsOpen W) (hWne : W.Nonempty) (hWV : W ⊆ V)
    (hf : DifferentiableOn ℂ f (hartogsFigure c₀ r₀ R₀ V W))
    (hFd : DifferentiableOn ℂ F (hartogsAmbient c₀ R₀ V))
    (hEq : EqOn F f (hartogsFigure c₀ r₀ R₀ V W)) :
    F '' hartogsAmbient c₀ R₀ V = f '' hartogsFigure c₀ r₀ R₀ V W := by
  refine Subset.antisymm ?_ (hEq.image_eq ▸ image_mono (hartogsFigure_subset_hartogsAmbient hWV))
  rintro w ⟨p, hp, rfl⟩; by_contra hw
  have hne : ∀ z ∈ hartogsFigure c₀ r₀ R₀ V W, f z - F p ≠ 0 :=
    fun z hz hsub ↦ hw ⟨z, hz, sub_eq_zero.mp hsub⟩
  let g : ℂ × (Fin n → ℂ) → ℂ := fun z ↦ (f z - F p)⁻¹
  have hgd : DifferentiableOn ℂ g (hartogsFigure c₀ r₀ R₀ V W) := (hf.sub_const (F p)).inv hne
  let G := hartogsFigureExtend c₀ r₀ R₀ g
  have hGd := differentiableOn_hartogsFigureExtend hr₀ hrR hVo hVc hWo hWne hWV hgd
  have hGg := eqOn_hartogsFigureExtend hr₀ hrR hVo hVc hWo hWne hWV hgd
  let h : ℂ × (Fin n → ℂ) → ℂ := fun z ↦ (F z - F p) * G z
  have hha : AnalyticOnNhd ℂ h (hartogsAmbient c₀ R₀ V) :=
    ((hFd.sub_const (F p)).mul hGd).analyticOnNhd_of_finiteDimensional (isOpen_hartogsAmbient hVo)
  obtain ⟨z₁, hz₁⟩ := hartogsFigure_nonempty (W := W) hr₀ hrR hVc.nonempty
  have heq1 : EqOn h (fun _ ↦ (1 : ℂ)) (hartogsAmbient c₀ R₀ V) := by
    refine hha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (isConnected_hartogsAmbient (hr₀.trans_lt hrR) hVc).isPreconnected
      (hartogsFigure_subset_hartogsAmbient hWV hz₁) ?_
    filter_upwards [(isOpen_hartogsFigure hVo hWo).mem_nhds hz₁] with z hz
    simp only [h, G, hEq hz, hGg hz, g, mul_inv_cancel₀ (hne z hz)]
  have hp1 := heq1 hp
  simp only [h, sub_self, zero_mul, zero_ne_one] at hp1

/-- Scalar range preservation for `hartogsFigureExtend`. -/
theorem image_hartogsFigureExtend_eq {f : ℂ × (Fin n → ℂ) → ℂ}
    (hr₀ : 0 ≤ r₀) (hrR : r₀ < R₀)
    (hVo : IsOpen V) (hVc : IsConnected V) (hWo : IsOpen W) (hWne : W.Nonempty) (hWV : W ⊆ V)
    (hf : DifferentiableOn ℂ f (hartogsFigure c₀ r₀ R₀ V W)) :
    hartogsFigureExtend c₀ r₀ R₀ f '' hartogsAmbient c₀ R₀ V =
      f '' hartogsFigure c₀ r₀ R₀ V W :=
  image_hartogsAmbient_eq_image_hartogsFigure_of_eqOn hr₀ hrR hVo hVc hWo hWne hWV hf
    (differentiableOn_hartogsFigureExtend hr₀ hrR hVo hVc hWo hWne hWV hf)
    (eqOn_hartogsFigureExtend hr₀ hrR hVo hVc hWo hWne hWV hf)

end HartogsFigureExtension

end Complex
