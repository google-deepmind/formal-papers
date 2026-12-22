module

public import PaperLib.Analysis.RiemannStieltjes.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Banach-Space Riemann–Stieltjes Integration on Compact Intervals

This module develops (under standard Lean axioms) the Riemann–Stieltjes integral for
operator-valued integrands `F : ℝ → E →L[ℝ] X` against Banach-space-valued control paths
`γ : ℝ → E` over compact intervals `[a, b]`, built on the canonical `IntervalSubdivision` and
`IntervalSubdivision.IsTag` carriers.

## Main definitions

* `PaperLib.MeasureTheory.riemannStieltjesSum`: the Riemann–Stieltjes sum
  `∑ k, F (ξ k) (γ (P.pts k.succ) - γ (P.pts k.castSucc))` for a tagged subdivision `(P, ξ)`.
* `PaperLib.MeasureTheory.HasRiemannStieltjesIntegral`: mesh-limit convergence of
  Riemann–Stieltjes sums to a limit `I : X`.
* `PaperLib.MeasureTheory.RiemannStieltjesIntegrable`: existence of a Banach-space
  Riemann–Stieltjes integral.
* `PaperLib.MeasureTheory.riemannStieltjesIntegral`: the value of the Banach-space
  Riemann–Stieltjes integral (returning `0` when not integrable).

## Main results

* `PaperLib.MeasureTheory.HasRiemannStieltjesIntegral.unique`: uniqueness of the integral value.
* `PaperLib.MeasureTheory.hasRiemannStieltjesIntegral_const_integrand`: exact evaluation for
  constant operator-valued integrands via telescoping sums.
* `PaperLib.MeasureTheory.hasRiemannStieltjesIntegral_of_hasDerivAt`: reduction to the Bochner
  interval integral `∫ s in a..b, F s (γ' s)` for `C^1` control paths.
* `PaperLib.MeasureTheory.hasRiemannStieltjesIntegral_smulRight_id_of_continuousOn` and
  `PaperLib.MeasureTheory.hasRiemannStieltjesIntegral_smulRight_id_of_finite_discont`: integration
  against `id` for continuous and bounded finitely discontinuous integrands.

## References

* P. Kidger, J. Morrill, J. Foster, T. Lyons, "Neural Controlled Differential Equations for
  Irregular Time Series", NeurIPS 2020.
* W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., McGraw-Hill, 1976, Chapter 6.
* Zander W. Blasingame, Chen Liu, *AdjointDEIS: Efficient Gradients for Diffusion Models*,
  arXiv:2405.15020 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MeasureTheory

open Filter IntervalSubdivision Metric Set Topology
open intervalIntegral
open _root_.MeasureTheory (volume)

/-! ### 1. Private Subdivision Helpers -/

private lemma sum_fin_succ_sub {M : Type*} [AddCommGroup M] :
    ∀ (n : ℕ) (f : Fin (n + 1) → M),
      ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub n (fun i ↦ f i.castSucc)
    have hcs : ∀ i : Fin n, f i.succ.castSucc - f i.castSucc.castSucc =
        f i.castSucc.succ - f i.castSucc.castSucc := fun _ ↦ rfl
    simp only [hcs] at ih
    rw [ih]; simp [Fin.castSucc_zero, Fin.succ_last]

private lemma sum_pts_succ_sub_castSucc_group {M : Type*} [AddCommGroup M] {a b : ℝ}
    (P : IntervalSubdivision a b) (γ : ℝ → M) :
    ∑ k : Fin P.n, (γ (P.pts k.succ) - γ (P.pts k.castSucc)) = γ b - γ a := by
  rw [sum_fin_succ_sub P.n (fun k ↦ γ (P.pts k)), P.pts_last, P.pts_zero]

private lemma exists_subdivision_mesh_lt {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ P : IntervalSubdivision a b, P.mesh < δ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((IntervalSubdivision.tendsto_mesh_uniform hab).eventually (gt_mem_nhds hδ))
  exact ⟨IntervalSubdivision.uniform hab (N + 1) (Nat.succ_pos N), hN N le_rfl⟩

private lemma dist_mem_cell_le {a b : ℝ} (P : IntervalSubdivision a b) (i : Fin P.n)
    {u v : ℝ} (hu : u ∈ Icc (P.pts i.castSucc) (P.pts i.succ))
    (hv : v ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) :
    dist u v ≤ P.pts i.succ - P.pts i.castSucc := by
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩

private lemma sum_intervalIntegral_subdivision {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {a b : ℝ} (P : IntervalSubdivision a b) {f : ℝ → X}
    (hf : IntervalIntegrable f volume a b) :
    ∑ i : Fin P.n, ∫ s in (P.pts i.castSucc)..(P.pts i.succ), f s = ∫ s in a..b, f s := by
  let κ : ℕ → ℝ := fun k ↦ if hk : k ≤ P.n then P.pts ⟨k, Nat.lt_succ_of_le hk⟩ else b
  have hk_eq : ∀ (k : ℕ) (hk : k ≤ P.n), κ k = P.pts ⟨k, Nat.lt_succ_of_le hk⟩ :=
    fun k hk ↦ by dsimp [κ]; split_ifs; rfl
  have h0 : κ 0 = a := (hk_eq 0 (Nat.zero_le _)).trans P.pts_zero
  have hn : κ P.n = b := (hk_eq P.n le_rfl).trans P.pts_last
  have hint : ∀ k < P.n, IntervalIntegrable f volume (κ k) (κ (k + 1)) := fun k hk ↦ by
    rw [hk_eq k hk.le, hk_eq (k + 1) hk]
    exact hf.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc (P.pts_mem_Icc _))
      (Icc_subset_uIcc (P.pts_mem_Icc _)))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [h0, hn] at hsum; rw [← hsum]
  have hcast : ∀ i : Fin P.n,
      ∫ s in (P.pts i.castSucc)..(P.pts i.succ), f s =
        ∫ s in (κ i.val)..(κ (i.val + 1)), f s := fun i ↦ by
    rw [hk_eq i.val i.isLt.le, hk_eq (i.val + 1) i.isLt]; rfl
  simp_rw [hcast]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ ∫ s in (κ k)..(κ (k + 1)), f s) P.n

private lemma norm_integral_subinterval_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {a b C : ℝ} (P : IntervalSubdivision a b) (i : Fin P.n) {h : ℝ → X}
    (hC : ∀ s ∈ Icc (P.pts i.castSucc) (P.pts i.succ), ‖h s‖ ≤ C) :
    ‖∫ s in (P.pts i.castSucc)..(P.pts i.succ), h s‖ ≤
      C * (P.pts i.succ - P.pts i.castSucc) := by
  have hle : P.pts i.castSucc ≤ P.pts i.succ := P.pts_castSucc_le_succ i
  calc
    ‖∫ s in (P.pts i.castSucc)..(P.pts i.succ), h s‖
        ≤ C * |P.pts i.succ - P.pts i.castSucc| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
          hC s (Ioc_subset_Icc_self (uIoc_of_le hle ▸ hs))
    _ = C * (P.pts i.succ - P.pts i.castSucc) := by rw [abs_of_nonneg (sub_nonneg.mpr hle)]

/-! ### 2. Riemann–Stieltjes Sums and Integral Definition -/

section RiemannStieltjesDef

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Banach-space Riemann–Stieltjes sum
`∑ k, F (ξ k) (γ (P.pts k.succ) - γ (P.pts k.castSucc))` associated to a subdivision `P` and
tags `ξ`. -/
@[expose] def riemannStieltjesSum {a b : ℝ} (F : ℝ → E →L[ℝ] X) (γ : ℝ → E)
    (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) : X :=
  ∑ k : Fin P.n, F (ξ k) (γ (P.pts k.succ) - γ (P.pts k.castSucc))

/-- Congruence of Riemann–Stieltjes sums for functions agreeing on `[a, b]` when `P.IsTag ξ`. -/
theorem riemannStieltjesSum_congr {F₁ F₂ : ℝ → E →L[ℝ] X} {γ₁ γ₂ : ℝ → E} {a b : ℝ}
    {P : IntervalSubdivision a b} {ξ : Fin P.n → ℝ} (hξ : P.IsTag ξ)
    (hF : EqOn F₁ F₂ (Icc a b)) (hγ : EqOn γ₁ γ₂ (Icc a b)) :
    riemannStieltjesSum F₁ γ₁ P ξ = riemannStieltjesSum F₂ γ₂ P ξ := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hF (hξ.mem_Icc k), hγ (P.pts_mem_Icc k.succ), hγ (P.pts_mem_Icc k.castSucc)]

/-- Evaluating a Riemann–Stieltjes sum of a constant operator `L` yields `L (γ b - γ a)`. -/
theorem riemannStieltjesSum_const_integrand (L : E →L[ℝ] X) (γ : ℝ → E) {a b : ℝ}
    (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) :
    riemannStieltjesSum (fun _ ↦ L) γ P ξ = L (γ b - γ a) := by
  simp only [riemannStieltjesSum]
  rw [← map_sum, sum_pts_succ_sub_castSucc_group]

/-- The Riemann–Stieltjes sum of the zero operator vanishes identically. -/
@[simp] theorem riemannStieltjesSum_zero (γ : ℝ → E) {a b : ℝ}
    (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) :
    riemannStieltjesSum (fun _ ↦ (0 : E →L[ℝ] X)) γ P ξ = 0 := by
  simp [riemannStieltjesSum]

/-- Evaluating a Riemann–Stieltjes sum against a constant control path yields `0`. -/
@[simp] theorem riemannStieltjesSum_const_integrator (F : ℝ → E →L[ℝ] X) (v : E) {a b : ℝ}
    (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) :
    riemannStieltjesSum F (fun _ ↦ v) P ξ = 0 := by
  simp [riemannStieltjesSum]

/-- On a degenerate interval `[a, a]`, every Riemann–Stieltjes sum vanishes. -/
theorem riemannStieltjesSum_self {a b : ℝ} (h : a = b) (F : ℝ → E →L[ℝ] X) (γ : ℝ → E)
    (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) :
    riemannStieltjesSum F γ P ξ = 0 := by
  simp only [riemannStieltjesSum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [P.pts_eq_of_eq h k.succ, P.pts_eq_of_eq h k.castSucc, sub_self, map_zero]

/-- Additivity of Riemann–Stieltjes sums in the integrand. -/
theorem riemannStieltjesSum_add (F₁ F₂ : ℝ → E →L[ℝ] X) (γ : ℝ → E) {a b : ℝ}
    (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) :
    riemannStieltjesSum (fun s ↦ F₁ s + F₂ s) γ P ξ =
      riemannStieltjesSum F₁ γ P ξ + riemannStieltjesSum F₂ γ P ξ := by
  simp [riemannStieltjesSum, Finset.sum_add_distrib]

/-- Negation of Riemann–Stieltjes sums in the integrand. -/
theorem riemannStieltjesSum_neg (F : ℝ → E →L[ℝ] X) (γ : ℝ → E) {a b : ℝ}
    (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) :
    riemannStieltjesSum (fun s ↦ -F s) γ P ξ = -riemannStieltjesSum F γ P ξ := by
  simp [riemannStieltjesSum]

/-- Subtraction of Riemann–Stieltjes sums in the integrand. -/
theorem riemannStieltjesSum_sub (F₁ F₂ : ℝ → E →L[ℝ] X) (γ : ℝ → E) {a b : ℝ}
    (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) :
    riemannStieltjesSum (fun s ↦ F₁ s - F₂ s) γ P ξ =
      riemannStieltjesSum F₁ γ P ξ - riemannStieltjesSum F₂ γ P ξ := by
  simp [riemannStieltjesSum, Finset.sum_sub_distrib]

/-- Scalar homogeneity of Riemann–Stieltjes sums in the integrand. -/
theorem riemannStieltjesSum_smul (c : ℝ) (F : ℝ → E →L[ℝ] X) (γ : ℝ → E) {a b : ℝ}
    (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) :
    riemannStieltjesSum (fun s ↦ c • F s) γ P ξ = c • riemannStieltjesSum F γ P ξ := by
  simp only [riemannStieltjesSum, smul_apply, Finset.smul_sum]

/-- `HasRiemannStieltjesIntegral F γ a b I` holds if `a ≤ b` and `riemannStieltjesSum F γ P ξ`
converges to `I` as `P.mesh → 0` over all tagged subdivisions `(P, ξ)` of `[a, b]`. -/
def HasRiemannStieltjesIntegral (F : ℝ → E →L[ℝ] X) (γ : ℝ → E) (a b : ℝ) (I : X) : Prop :=
  a ≤ b ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ P : IntervalSubdivision a b, P.mesh < δ → ∀ ξ : Fin P.n → ℝ, P.IsTag ξ →
      ‖riemannStieltjesSum F γ P ξ - I‖ < ε

/-- Characterization of `HasRiemannStieltjesIntegral`. -/
theorem hasRiemannStieltjesIntegral_iff (F : ℝ → E →L[ℝ] X) (γ : ℝ → E) (a b : ℝ) (I : X) :
    HasRiemannStieltjesIntegral F γ a b I ↔
      a ≤ b ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ P : IntervalSubdivision a b, P.mesh < δ → ∀ ξ : Fin P.n → ℝ, P.IsTag ξ →
          ‖riemannStieltjesSum F γ P ξ - I‖ < ε := by rfl

/-- Endpoint ordering from a `HasRiemannStieltjesIntegral` witness. -/
theorem HasRiemannStieltjesIntegral.le {F : ℝ → E →L[ℝ] X} {γ : ℝ → E} {a b : ℝ} {I : X}
    (h : HasRiemannStieltjesIntegral F γ a b I) : a ≤ b := h.1

/-- `RiemannStieltjesIntegrable F γ a b` holds if `F` admits some Banach-space Riemann–Stieltjes
integral against `γ` on `[a, b]`. -/
def RiemannStieltjesIntegrable (F : ℝ → E →L[ℝ] X) (γ : ℝ → E) (a b : ℝ) : Prop :=
  ∃ I : X, HasRiemannStieltjesIntegral F γ a b I

/-- Characterization of `RiemannStieltjesIntegrable`. -/
theorem riemannStieltjesIntegrable_iff (F : ℝ → E →L[ℝ] X) (γ : ℝ → E) (a b : ℝ) :
    RiemannStieltjesIntegrable F γ a b ↔ ∃ I : X, HasRiemannStieltjesIntegral F γ a b I := by rfl

/-- Any `HasRiemannStieltjesIntegral` witness implies `RiemannStieltjesIntegrable`. -/
theorem HasRiemannStieltjesIntegral.riemannStieltjesIntegrable {F : ℝ → E →L[ℝ] X} {γ : ℝ → E}
    {a b : ℝ} {I : X} (h : HasRiemannStieltjesIntegral F γ a b I) :
    RiemannStieltjesIntegrable F γ a b := ⟨I, h⟩

/-- Endpoint ordering from `RiemannStieltjesIntegrable`. -/
theorem RiemannStieltjesIntegrable.le {F : ℝ → E →L[ℝ] X} {γ : ℝ → E} {a b : ℝ}
    (h : RiemannStieltjesIntegrable F γ a b) : a ≤ b := h.choose_spec.le

/-- The Banach-space Riemann–Stieltjes integral, defined as the unique mesh-limit value when
`RiemannStieltjesIntegrable F γ a b` holds and `0` otherwise. -/
noncomputable def riemannStieltjesIntegral (F : ℝ → E →L[ℝ] X) (γ : ℝ → E) (a b : ℝ) : X := by
  classical
  exact if h : RiemannStieltjesIntegrable F γ a b then h.choose else 0

/-- Uniqueness of the Banach-space Riemann–Stieltjes integral value. -/
theorem HasRiemannStieltjesIntegral.unique {F : ℝ → E →L[ℝ] X} {γ : ℝ → E} {a b : ℝ} {I₁ I₂ : X}
    (h₁ : HasRiemannStieltjesIntegral F γ a b I₁)
    (h₂ : HasRiemannStieltjesIntegral F γ a b I₂) : I₁ = I₂ := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hP₁⟩ := h₁.2 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hP₂⟩ := h₂.2 (ε / 2) (half_pos hε)
  obtain ⟨P, hP⟩ := exists_subdivision_mesh_lt h₁.1 (lt_min hδ₁ hδ₂)
  let ξ : Fin P.n → ℝ := fun k ↦ P.pts k.castSucc
  have hξ : P.IsTag ξ := P.isTag_pts_castSucc
  have h1 := hP₁ P (hP.trans_le (min_le_left _ _)) ξ hξ
  have h2 := hP₂ P (hP.trans_le (min_le_right _ _)) ξ hξ
  have hdist : dist I₁ I₂ ≤
      dist (riemannStieltjesSum F γ P ξ) I₁ + dist (riemannStieltjesSum F γ P ξ) I₂ := by
    calc dist I₁ I₂ ≤ dist I₁ (riemannStieltjesSum F γ P ξ) +
          dist (riemannStieltjesSum F γ P ξ) I₂ := dist_triangle _ _ _
      _ = _ := by rw [dist_comm I₁]
  simp only [dist_eq_norm] at hdist h1 h2 ⊢
  linarith

/-- Any integrable pair satisfies `HasRiemannStieltjesIntegral` with its
`riemannStieltjesIntegral` value. -/
theorem RiemannStieltjesIntegrable.hasRiemannStieltjesIntegral {F : ℝ → E →L[ℝ] X} {γ : ℝ → E}
    {a b : ℝ} (h : RiemannStieltjesIntegrable F γ a b) :
    HasRiemannStieltjesIntegral F γ a b (riemannStieltjesIntegral F γ a b) := by
  classical
  simp only [riemannStieltjesIntegral, h, ↓reduceDIte]
  exact h.choose_spec

/-- Any `HasRiemannStieltjesIntegral` witness determines `riemannStieltjesIntegral`. -/
theorem HasRiemannStieltjesIntegral.riemannStieltjesIntegral_eq {F : ℝ → E →L[ℝ] X} {γ : ℝ → E}
    {a b : ℝ} {I : X} (h : HasRiemannStieltjesIntegral F γ a b I) :
    riemannStieltjesIntegral F γ a b = I :=
  h.riemannStieltjesIntegrable.hasRiemannStieltjesIntegral.unique h

/-- If `F` is not Riemann–Stieltjes integrable against `γ` on `[a, b]`, then
`riemannStieltjesIntegral F γ a b = 0`. -/
theorem riemannStieltjesIntegral_of_not_integrable {F : ℝ → E →L[ℝ] X} {γ : ℝ → E} {a b : ℝ}
    (h : ¬RiemannStieltjesIntegrable F γ a b) :
    riemannStieltjesIntegral F γ a b = 0 := by
  classical
  simp only [riemannStieltjesIntegral, h, ↓reduceDIte]

/-- Transfer of `HasRiemannStieltjesIntegral` across tagged-sum equality. -/
theorem HasRiemannStieltjesIntegral.congr_sum {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F₁ : ℝ → E₁ →L[ℝ] X} {γ₁ : ℝ → E₁} {F₂ : ℝ → E₂ →L[ℝ] X} {γ₂ : ℝ → E₂} {a b : ℝ}
    {I : X}
    (h_sum : ∀ (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ),
      P.IsTag ξ → riemannStieltjesSum F₁ γ₁ P ξ = riemannStieltjesSum F₂ γ₂ P ξ)
    (h : HasRiemannStieltjesIntegral F₁ γ₁ a b I) :
    HasRiemannStieltjesIntegral F₂ γ₂ a b I := by
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hP⟩ := h.2 ε hε
  exact ⟨δ, hδ, fun P hPm ξ hξ ↦ (h_sum P ξ hξ) ▸ hP P hPm ξ hξ⟩

/-- Transfer of `HasRiemannStieltjesIntegral` under agreement on `[a, b]`. -/
theorem HasRiemannStieltjesIntegral.congr {F₁ F₂ : ℝ → E →L[ℝ] X} {γ₁ γ₂ : ℝ → E} {a b : ℝ}
    {I : X} (h : HasRiemannStieltjesIntegral F₁ γ₁ a b I)
    (hF : EqOn F₁ F₂ (Icc a b)) (hγ : EqOn γ₁ γ₂ (Icc a b)) :
    HasRiemannStieltjesIntegral F₂ γ₂ a b I :=
  h.congr_sum fun _ _ hξ ↦ riemannStieltjesSum_congr hξ hF hγ

/-- Congruence of `riemannStieltjesIntegral` under agreement on `[a, b]`. -/
theorem riemannStieltjesIntegral_congr {F₁ F₂ : ℝ → E →L[ℝ] X} {γ₁ γ₂ : ℝ → E} {a b : ℝ}
    (hF : EqOn F₁ F₂ (Icc a b)) (hγ : EqOn γ₁ γ₂ (Icc a b)) :
    riemannStieltjesIntegral F₁ γ₁ a b = riemannStieltjesIntegral F₂ γ₂ a b := by
  by_cases h : RiemannStieltjesIntegrable F₁ γ₁ a b
  · exact ((h.hasRiemannStieltjesIntegral.congr hF hγ).riemannStieltjesIntegral_eq).symm
  · have h₂ : ¬RiemannStieltjesIntegrable F₂ γ₂ a b := fun ⟨I, hI⟩ ↦
      h ⟨I, hI.congr hF.symm hγ.symm⟩
    rw [riemannStieltjesIntegral_of_not_integrable h, riemannStieltjesIntegral_of_not_integrable h₂]

/-- On a degenerate interval `a = b`, any pair `(F, γ)` has Riemann–Stieltjes integral `0`. -/
theorem hasRiemannStieltjesIntegral_self (F : ℝ → E →L[ℝ] X) (γ : ℝ → E) {a b : ℝ}
    (h : a = b) : HasRiemannStieltjesIntegral F γ a b 0 := by
  refine ⟨h.le, fun ε hε ↦ ⟨1, zero_lt_one, fun P _ ξ _ ↦ ?_⟩⟩
  simpa [riemannStieltjesSum_self h] using hε

/-- On a degenerate interval `[a, a]`, `riemannStieltjesIntegral` equals `0`. -/
@[simp] theorem riemannStieltjesIntegral_self (F : ℝ → E →L[ℝ] X) (γ : ℝ → E) (a : ℝ) :
    riemannStieltjesIntegral F γ a a = 0 :=
  (hasRiemannStieltjesIntegral_self F γ rfl).riemannStieltjesIntegral_eq

/-- A constant operator-valued integrand `s ↦ L` has exact Riemann–Stieltjes integral
`L (γ b - γ a)` via telescoping sums. -/
theorem hasRiemannStieltjesIntegral_const_integrand (L : E →L[ℝ] X) (γ : ℝ → E) {a b : ℝ}
    (hab : a ≤ b) : HasRiemannStieltjesIntegral (fun _ ↦ L) γ a b (L (γ b - γ a)) := by
  refine ⟨hab, fun ε hε ↦ ⟨1, zero_lt_one, fun P _ ξ _ ↦ ?_⟩⟩
  rw [riemannStieltjesSum_const_integrand, sub_self, norm_zero]
  exact hε

/-- The Riemann–Stieltjes integral of a constant operator `L` equals `L (γ b - γ a)`. -/
theorem riemannStieltjesIntegral_const_integrand (L : E →L[ℝ] X) (γ : ℝ → E) {a b : ℝ}
    (hab : a ≤ b) : riemannStieltjesIntegral (fun _ ↦ L) γ a b = L (γ b - γ a) :=
  (hasRiemannStieltjesIntegral_const_integrand L γ hab).riemannStieltjesIntegral_eq

/-- The Riemann–Stieltjes integral of the zero operator vanishes unconditionally. -/
@[simp] theorem riemannStieltjesIntegral_zero (γ : ℝ → E) (a b : ℝ) :
    riemannStieltjesIntegral (fun _ ↦ (0 : E →L[ℝ] X)) γ a b = 0 := by
  by_cases hab : a ≤ b
  · simp [riemannStieltjesIntegral_const_integrand (0 : E →L[ℝ] X) γ hab]
  · exact riemannStieltjesIntegral_of_not_integrable fun h ↦ hab h.le

/-- The Riemann–Stieltjes integral against a constant control path vanishes unconditionally. -/
@[simp] theorem riemannStieltjesIntegral_const_integrator (F : ℝ → E →L[ℝ] X) (v : E)
    (a b : ℝ) : riemannStieltjesIntegral F (fun _ ↦ v) a b = 0 := by
  by_cases hab : a ≤ b
  · have h : HasRiemannStieltjesIntegral F (fun _ ↦ v) a b 0 :=
      ⟨hab, fun ε hε ↦ ⟨1, zero_lt_one, fun P _ ξ _ ↦ by simp [hε]⟩⟩
    exact h.riemannStieltjesIntegral_eq
  · exact riemannStieltjesIntegral_of_not_integrable fun h ↦ hab h.le

/-- Additivity of `HasRiemannStieltjesIntegral` in the integrand. -/
theorem HasRiemannStieltjesIntegral.add {F₁ F₂ : ℝ → E →L[ℝ] X} {γ : ℝ → E} {a b : ℝ}
    {I₁ I₂ : X} (h₁ : HasRiemannStieltjesIntegral F₁ γ a b I₁)
    (h₂ : HasRiemannStieltjesIntegral F₂ γ a b I₂) :
    HasRiemannStieltjesIntegral (fun s ↦ F₁ s + F₂ s) γ a b (I₁ + I₂) := by
  refine ⟨h₁.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hP₁⟩ := h₁.2 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hP₂⟩ := h₂.2 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hPm ξ hξ ↦ ?_⟩
  have h1 := hP₁ P (hPm.trans_le (min_le_left _ _)) ξ hξ
  have h2 := hP₂ P (hPm.trans_le (min_le_right _ _)) ξ hξ
  have hdiff : riemannStieltjesSum (fun s ↦ F₁ s + F₂ s) γ P ξ - (I₁ + I₂) =
      (riemannStieltjesSum F₁ γ P ξ - I₁) + (riemannStieltjesSum F₂ γ P ξ - I₂) := by
    rw [riemannStieltjesSum_add]; abel
  calc ‖riemannStieltjesSum (fun s ↦ F₁ s + F₂ s) γ P ξ - (I₁ + I₂)‖
      ≤ ‖riemannStieltjesSum F₁ γ P ξ - I₁‖ + ‖riemannStieltjesSum F₂ γ P ξ - I₂‖ :=
          hdiff ▸ norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Scalar homogeneity of `HasRiemannStieltjesIntegral` in the integrand. -/
theorem HasRiemannStieltjesIntegral.smul {F : ℝ → E →L[ℝ] X} {γ : ℝ → E} {a b : ℝ} {I : X}
    (h : HasRiemannStieltjesIntegral F γ a b I) (c : ℝ) :
    HasRiemannStieltjesIntegral (fun s ↦ c • F s) γ a b (c • I) := by
  by_cases hc : c = 0
  · subst hc
    simpa using hasRiemannStieltjesIntegral_const_integrand (0 : E →L[ℝ] X) γ h.1
  · refine ⟨h.1, fun ε hε ↦ ?_⟩
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨δ, hδ, hP⟩ := h.2 (ε / |c|) (div_pos hε hc_pos)
    refine ⟨δ, hδ, fun P hPm ξ hξ ↦ ?_⟩
    rw [riemannStieltjesSum_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖riemannStieltjesSum F γ P ξ - I‖
        < |c| * (ε / |c|) := mul_lt_mul_of_pos_left (hP P hPm ξ hξ) hc_pos
      _ = ε := mul_div_cancel₀ ε hc_pos.ne'

/-- Negation of `HasRiemannStieltjesIntegral` in the integrand. -/
theorem HasRiemannStieltjesIntegral.neg {F : ℝ → E →L[ℝ] X} {γ : ℝ → E} {a b : ℝ} {I : X}
    (h : HasRiemannStieltjesIntegral F γ a b I) :
    HasRiemannStieltjesIntegral (fun s ↦ -F s) γ a b (-I) := by
  simpa using h.smul (-1)

/-- Subtraction of `HasRiemannStieltjesIntegral` in the integrand. -/
theorem HasRiemannStieltjesIntegral.sub {F₁ F₂ : ℝ → E →L[ℝ] X} {γ : ℝ → E} {a b : ℝ}
    {I₁ I₂ : X} (h₁ : HasRiemannStieltjesIntegral F₁ γ a b I₁)
    (h₂ : HasRiemannStieltjesIntegral F₂ γ a b I₂) :
    HasRiemannStieltjesIntegral (fun s ↦ F₁ s - F₂ s) γ a b (I₁ - I₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Additivity of `riemannStieltjesIntegral` in the integrand. -/
theorem riemannStieltjesIntegral_add {F₁ F₂ : ℝ → E →L[ℝ] X} {γ : ℝ → E} {a b : ℝ}
    (h₁ : RiemannStieltjesIntegrable F₁ γ a b) (h₂ : RiemannStieltjesIntegrable F₂ γ a b) :
    riemannStieltjesIntegral (fun s ↦ F₁ s + F₂ s) γ a b =
      riemannStieltjesIntegral F₁ γ a b + riemannStieltjesIntegral F₂ γ a b :=
  (h₁.hasRiemannStieltjesIntegral.add
    h₂.hasRiemannStieltjesIntegral).riemannStieltjesIntegral_eq

/-- Scalar homogeneity of `riemannStieltjesIntegral` in the integrand. -/
theorem riemannStieltjesIntegral_smul (c : ℝ) (F : ℝ → E →L[ℝ] X) (γ : ℝ → E) (a b : ℝ) :
    riemannStieltjesIntegral (fun s ↦ c • F s) γ a b = c • riemannStieltjesIntegral F γ a b := by
  by_cases h : RiemannStieltjesIntegrable F γ a b
  · exact (h.hasRiemannStieltjesIntegral.smul c).riemannStieltjesIntegral_eq
  · by_cases hc : c = 0
    · subst hc; simp
    · have hcF : ¬RiemannStieltjesIntegrable (fun s ↦ c • F s) γ a b := by
        intro h'
        apply h
        refine ⟨c⁻¹ • riemannStieltjesIntegral (fun s ↦ c • F s) γ a b, ?_⟩
        simpa [smul_smul, inv_mul_cancel₀ hc] using h'.hasRiemannStieltjesIntegral.smul c⁻¹
      rw [riemannStieltjesIntegral_of_not_integrable hcF,
        riemannStieltjesIntegral_of_not_integrable h, smul_zero]

end RiemannStieltjesDef

/-! ### 3. Reduction to Bochner Interval Integrals -/

section BochnerReduction

/-- For a `C^1` control path `γ` with continuous derivative `γ'` on `[a, b]` and continuous
integrand `F : ℝ → E →L[ℝ] X`, the Riemann–Stieltjes integral equals `∫ s in a..b, F s (γ' s)`. -/
theorem hasRiemannStieltjesIntegral_of_hasDerivAt {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : ℝ → E →L[ℝ] X} {γ γ' : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hγ_deriv : ∀ s ∈ Icc a b, HasDerivAt γ (γ' s) s) (hγ'_cont : ContinuousOn γ' (Icc a b)) :
    HasRiemannStieltjesIntegral F γ a b (∫ s in a..b, F s (γ' s)) := by
  have hFγ'_cont : ContinuousOn (fun s ↦ F s (γ' s)) (Icc a b) := hF.clm_apply hγ'_cont
  have hFγ'_int : IntervalIntegrable (fun s ↦ F s (γ' s)) volume a b :=
    hFγ'_cont.intervalIntegrable_of_Icc hab
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ'_cont
  set M : ℝ := max C 0
  have hγ'_bdd : ∀ s ∈ Icc a b, ‖γ' s‖ ≤ M := fun s hs ↦ (hC s hs).trans (le_max_left C 0)
  refine ⟨hab, fun ε hε ↦ ?_⟩
  set η : ℝ := ε / (2 * (M + 1) * (b - a + 1))
  have hη : 0 < η := by
    have h1 : 0 < M + 1 := by linarith [le_max_right C 0]
    have h2 : 0 < b - a + 1 := by linarith
    positivity
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) η hη
  refine ⟨δ, hδ, fun P hP ξ hξ ↦ ?_⟩
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    fun s hs ↦ (hγ_deriv s hs).continuousAt.continuousWithinAt
  have hdiff_eq : riemannStieltjesSum F γ P ξ - ∫ s in a..b, F s (γ' s) =
      ∑ i : Fin P.n,
        ∫ s in (P.pts i.castSucc)..(P.pts i.succ), (F (ξ i) (γ' s) - F s (γ' s)) := by
    rw [riemannStieltjesSum, ← sum_intervalIntegral_subdivision P hFγ'_int,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub := P.cell_subset_Icc i
    have hle : P.pts i.castSucc ≤ P.pts i.succ := P.pts_castSucc_le_succ i
    have hint₁ : IntervalIntegrable (fun s ↦ F (ξ i) (γ' s)) volume
        (P.pts i.castSucc) (P.pts i.succ) :=
      ((F (ξ i)).continuous.comp_continuousOn
        (hγ'_cont.mono hsub)).intervalIntegrable_of_Icc hle
    have hint₂ : IntervalIntegrable (fun s ↦ F s (γ' s)) volume
        (P.pts i.castSucc) (P.pts i.succ) :=
      (hFγ'_cont.mono hsub).intervalIntegrable_of_Icc hle
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      ((F (ξ i)).continuous.comp_continuousOn (hγ_cont.mono hsub))
      (fun s hs ↦ (F (ξ i)).hasFDerivAt.comp_hasDerivAt s
        (hγ_deriv s (hsub (Ioo_subset_Icc_self hs)))) hint₁
    dsimp only [Function.comp_apply] at hftc
    rw [map_sub, ← hftc, intervalIntegral.integral_sub hint₁ hint₂]
  have hterm_bound : ∀ i : Fin P.n,
      ‖∫ s in (P.pts i.castSucc)..(P.pts i.succ), (F (ξ i) (γ' s) - F s (γ' s))‖ ≤
        (η * M) * (P.pts i.succ - P.pts i.castSucc) := fun i ↦ by
    refine norm_integral_subinterval_le P i fun s hs ↦ ?_
    have hdist_le := dist_mem_cell_le P i ((P.isTag_iff ξ).mp hξ i) hs
    have hF_lt : ‖F (ξ i) - F s‖ < η := by
      simpa only [dist_eq_norm] using hδ_uc (ξ i) (hξ.mem_Icc i) s
        (P.cell_subset_Icc i hs) (hdist_le.trans_lt ((P.sub_le_mesh i).trans_lt hP))
    calc
      ‖F (ξ i) (γ' s) - F s (γ' s)‖ = ‖(F (ξ i) - F s) (γ' s)‖ := by simp
      _ ≤ ‖F (ξ i) - F s‖ * ‖γ' s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ η * M := mul_le_mul hF_lt.le (hγ'_bdd s (P.cell_subset_Icc i hs))
          (norm_nonneg _) hη.le
  calc
    ‖riemannStieltjesSum F γ P ξ - ∫ s in a..b, F s (γ' s)‖
        ≤ ∑ i : Fin P.n,
            ‖∫ s in (P.pts i.castSucc)..(P.pts i.succ), (F (ξ i) (γ' s) - F s (γ' s))‖ :=
          hdiff_eq ▸ norm_sum_le _ _
    _ ≤ ∑ i : Fin P.n, (η * M) * (P.pts i.succ - P.pts i.castSucc) :=
          Finset.sum_le_sum fun i _ ↦ hterm_bound i
    _ = (η * M) * (b - a) := by
          rw [← Finset.mul_sum, P.sum_pts_succ_sub_castSucc (fun x ↦ x)]
    _ < ε := by
      have h1 : (η * M) * (b - a) ≤ (η * (M + 1)) * (b - a + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (lt_add_one M).le hη.le)
          (lt_add_one (b - a)).le (sub_nonneg.mpr hab) (by positivity)
      have h2 : (η * (M + 1)) * (b - a + 1) = ε / 2 := by
        dsimp [η]; have hM1 : (M + 1 : ℝ) ≠ 0 := by linarith [le_max_right C 0]
        have hba1 : (b - a + 1 : ℝ) ≠ 0 := by linarith
        field_simp [hM1, hba1]
      linarith

/-- For a `C^1` control path `γ` with continuous derivative `γ'` on `[a, b]` and continuous
integrand `F`, `riemannStieltjesIntegral F γ a b = ∫ s in a..b, F s (γ' s)`. -/
theorem riemannStieltjesIntegral_of_hasDerivAt {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : ℝ → E →L[ℝ] X} {γ γ' : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hγ_deriv : ∀ s ∈ Icc a b, HasDerivAt γ (γ' s) s) (hγ'_cont : ContinuousOn γ' (Icc a b)) :
    riemannStieltjesIntegral F γ a b = ∫ s in a..b, F s (γ' s) :=
  (hasRiemannStieltjesIntegral_of_hasDerivAt hab hF hγ_deriv hγ'_cont).riemannStieltjesIntegral_eq

/-- For a continuous function `g : ℝ → X` on `[a, b]`, integrating
`s ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (g s)` against `id` yields `∫ s in a..b, g s`. -/
theorem hasRiemannStieltjesIntegral_smulRight_id_of_continuousOn {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {g : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    HasRiemannStieltjesIntegral (fun s ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (g s)) id a b
      (∫ s in a..b, g s) := by
  have hF_cont : ContinuousOn (fun s ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (g s)) (Icc a b) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ X
      (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn hg
  simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using
    hasRiemannStieltjesIntegral_of_hasDerivAt hab hF_cont (fun s _ ↦ hasDerivAt_id s)
      continuousOn_const

/-- Evaluation form of `hasRiemannStieltjesIntegral_smulRight_id_of_continuousOn`. -/
theorem riemannStieltjesIntegral_smulRight_id_of_continuousOn {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {g : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    riemannStieltjesIntegral (fun s ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (g s)) id a b =
      ∫ s in a..b, g s :=
  (hasRiemannStieltjesIntegral_smulRight_id_of_continuousOn hab hg).riemannStieltjesIntegral_eq

private lemma clamp_ball_subinterval_sum_le {a b r : ℝ} (P : IntervalSubdivision a b)
    (hP_r : P.mesh < r) (c : ℝ)
    [DecidablePred fun i : Fin P.n ↦
      (Icc (P.pts i.castSucc) (P.pts i.succ) ∩ Metric.ball c r).Nonempty] :
    ∑ i ∈ Finset.univ.filter (fun i : Fin P.n ↦
        (Icc (P.pts i.castSucc) (P.pts i.succ) ∩ Metric.ball c r).Nonempty),
      (P.pts i.succ - P.pts i.castSucc) ≤ 4 * r := by
  let φ : ℝ → ℝ := fun x ↦ max (c - 2 * r) (min x (c + 2 * r))
  have hφ_mono : Monotone φ := fun _ _ hxy ↦ max_le_max le_rfl (min_le_min hxy le_rfl)
  have hφ_eq : ∀ i ∈ Finset.univ.filter (fun i : Fin P.n ↦
      (Icc (P.pts i.castSucc) (P.pts i.succ) ∩ Metric.ball c r).Nonempty),
      P.pts i.succ - P.pts i.castSucc = φ (P.pts i.succ) - φ (P.pts i.castSucc) := by
    intro i hi
    obtain ⟨s, hs_Icc, hs_ball⟩ := (Finset.mem_filter.mp hi).2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs_ball
    have hstep : P.pts i.succ - P.pts i.castSucc < r := (P.sub_le_mesh i).trans_lt hP_r
    have hlo : c - 2 * r ≤ P.pts i.castSucc := by linarith [hs_Icc.1, hs_Icc.2, hs_ball.1]
    have hhi : P.pts i.succ ≤ c + 2 * r := by linarith [hs_Icc.1, hs_Icc.2, hs_ball.2]
    have hle : P.pts i.castSucc ≤ P.pts i.succ := P.pts_castSucc_le_succ i
    have hφ0 : φ (P.pts i.castSucc) = P.pts i.castSucc := by
      dsimp [φ]; rw [min_eq_left (hle.trans hhi), max_eq_right hlo]
    have hφ1 : φ (P.pts i.succ) = P.pts i.succ := by
      dsimp [φ]; rw [min_eq_left hhi, max_eq_right (hlo.trans hle)]
    rw [hφ0, hφ1]
  calc
    ∑ i ∈ Finset.univ.filter (fun i : Fin P.n ↦
        (Icc (P.pts i.castSucc) (P.pts i.succ) ∩ Metric.ball c r).Nonempty),
        (P.pts i.succ - P.pts i.castSucc)
        = ∑ i ∈ Finset.univ.filter _, (φ (P.pts i.succ) - φ (P.pts i.castSucc)) :=
          Finset.sum_congr rfl hφ_eq
    _ ≤ ∑ i : Fin P.n, (φ (P.pts i.succ) - φ (P.pts i.castSucc)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
            sub_nonneg.mpr (hφ_mono (P.pts_castSucc_le_succ i))
    _ = φ b - φ a := P.sum_pts_succ_sub_castSucc φ
    _ ≤ (c + 2 * r) - (c - 2 * r) :=
          sub_le_sub (max_le (by linarith [P.mesh_nonneg, hP_r]) (min_le_right _ _))
            (le_max_left _ _)
    _ = 4 * r := by ring

/-- For a bounded interval-integrable function `g : ℝ → X` on `[a, b]` that is continuous on
`[a, b] \ S` for a finite set `S : Finset ℝ`, integrating
`s ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (g s)` against `id` yields `∫ s in a..b, g s`. -/
theorem hasRiemannStieltjesIntegral_smulRight_id_of_finite_discont {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {g : ℝ → X} {S : Finset ℝ}
    {a b : ℝ} (hab : a ≤ b) (hg_bdd : ∃ M : ℝ, ∀ s ∈ Icc a b, ‖g s‖ ≤ M)
    (hg_cont : ∀ s ∈ Icc a b \ (S : Set ℝ), ContinuousWithinAt g (Icc a b) s)
    (hg_int : IntervalIntegrable g volume a b) :
    HasRiemannStieltjesIntegral (fun s ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (g s)) id a b
      (∫ s in a..b, g s) := by
  classical
  obtain ⟨M, hM⟩ := hg_bdd
  set M₀ : ℝ := max M 0
  have hg_bdd₀ : ∀ s ∈ Icc a b, ‖g s‖ ≤ M₀ := fun s hs ↦ (hM s hs).trans (le_max_left M 0)
  refine ⟨hab, fun ε hε ↦ ?_⟩
  set r : ℝ := ε / (4 * (2 * M₀ + 1) * (4 * (S.card : ℝ) + 1))
  have hr : 0 < r := by positivity
  let K : Set ℝ := Icc a b \ ⋃ c ∈ S, Metric.ball c r
  have hK_uc : UniformContinuousOn g K := (isCompact_Icc.diff (isOpen_biUnion fun _ _ ↦
    Metric.isOpen_ball)).uniformContinuousOn_of_continuous fun s hs ↦ by
    have hs_not_S : s ∉ (S : Set ℝ) := fun hc ↦
      hs.2 (Set.mem_iUnion₂.mpr ⟨s, hc, Metric.mem_ball_self hr⟩)
    exact (hg_cont s ⟨hs.1, hs_not_S⟩).mono Set.sdiff_subset
  set η : ℝ := ε / (4 * (b - a + 1))
  have hη : 0 < η := by
    have hba : 0 < b - a + 1 := by linarith
    positivity
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp hK_uc η hη
  refine ⟨min r δ₁, lt_min hr hδ₁, fun P hP ξ hξ ↦ ?_⟩
  have hP_r : P.mesh < r := hP.trans_le (min_le_left _ _)
  have hP_δ₁ : P.mesh < δ₁ := hP.trans_le (min_le_right _ _)
  let J : ℝ → Finset (Fin P.n) := fun c ↦
    Finset.univ.filter fun i ↦ (Icc (P.pts i.castSucc) (P.pts i.succ) ∩ Metric.ball c r).Nonempty
  let Bad : Finset (Fin P.n) := Finset.univ.filter fun i ↦ ∃ c ∈ S, i ∈ J c
  have hdiff_eq :
      riemannStieltjesSum (fun s ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (g s)) id P ξ -
          ∫ s in a..b, g s =
        ∑ i : Fin P.n, ∫ s in (P.pts i.castSucc)..(P.pts i.succ), (g (ξ i) - g s) := by
    rw [riemannStieltjesSum, ← sum_intervalIntegral_subdivision P hg_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_g : IntervalIntegrable g volume (P.pts i.castSucc) (P.pts i.succ) :=
      hg_int.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc (P.pts_mem_Icc _))
        (Icc_subset_uIcc (P.pts_mem_Icc _)))
    have hconst_eq : ((ContinuousLinearMap.id ℝ ℝ).smulRight (g (ξ i)))
          (id (P.pts i.succ) - id (P.pts i.castSucc)) =
        ∫ _s in (P.pts i.castSucc)..(P.pts i.succ), g (ξ i) := by
      simp [intervalIntegral.integral_const]
    rw [hconst_eq, ← intervalIntegral.integral_sub intervalIntegrable_const hint_g]
  have hgood_bound : ∀ i ∈ Finset.univ \ Bad,
      ‖∫ s in (P.pts i.castSucc)..(P.pts i.succ), (g (ξ i) - g s)‖ ≤
        η * (P.pts i.succ - P.pts i.castSucc) := fun i hi ↦ by
    refine norm_integral_subinterval_le P i fun s hs ↦ ?_
    have hsub_K : Icc (P.pts i.castSucc) (P.pts i.succ) ⊆ K := fun x hx ↦ by
      refine ⟨P.cell_subset_Icc i hx, fun hxU ↦ (Finset.mem_sdiff.mp hi).2 ?_⟩
      obtain ⟨c, hcS, hxc⟩ := Set.mem_iUnion₂.mp hxU
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, c, hcS,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, x, hx, hxc⟩⟩
    have htag := (P.isTag_iff ξ).mp hξ i
    have hdist_le := dist_mem_cell_le P i htag hs
    have hlt := hδ₁_uc (ξ i) (hsub_K htag) s (hsub_K hs)
      (hdist_le.trans_lt ((P.sub_le_mesh i).trans_lt hP_δ₁))
    simpa only [dist_eq_norm] using hlt.le
  have hbad_bound : ∀ i : Fin P.n,
      ‖∫ s in (P.pts i.castSucc)..(P.pts i.succ), (g (ξ i) - g s)‖ ≤
        (2 * M₀) * (P.pts i.succ - P.pts i.castSucc) := fun i ↦
    norm_integral_subinterval_le P i fun s hs ↦ (norm_sub_le _ _).trans
      (by linarith [hg_bdd₀ (ξ i) (hξ.mem_Icc i), hg_bdd₀ s (P.cell_subset_Icc i hs)])
  have hsum_good :
      ∑ i ∈ Finset.univ \ Bad,
          ‖∫ s in (P.pts i.castSucc)..(P.pts i.succ), (g (ξ i) - g s)‖ < ε / 4 := by
    have hba1 : η * (b - a + 1) = ε / 4 := by
      have hpos : (b - a + 1 : ℝ) ≠ 0 := by linarith
      dsimp [η]
      field_simp [hpos]
    calc
      ∑ i ∈ Finset.univ \ Bad,
          ‖∫ s in (P.pts i.castSucc)..(P.pts i.succ), (g (ξ i) - g s)‖
          ≤ ∑ i ∈ Finset.univ \ Bad, η * (P.pts i.succ - P.pts i.castSucc) :=
            Finset.sum_le_sum hgood_bound
      _ ≤ ∑ i : Fin P.n, η * (P.pts i.succ - P.pts i.castSucc) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
              mul_nonneg hη.le (P.sub_nonneg_pts i)
      _ = η * (b - a) := by rw [← Finset.mul_sum, P.sum_pts_succ_sub_castSucc (fun x ↦ x)]
      _ < ε / 4 := hba1 ▸ mul_lt_mul_of_pos_left (lt_add_one (b - a)) hη
  have hsum_bad :
      ∑ i ∈ Bad,
          ‖∫ s in (P.pts i.castSucc)..(P.pts i.succ), (g (ξ i) - g s)‖ < ε / 4 := by
    have h1 : ∑ i ∈ Bad, (P.pts i.succ - P.pts i.castSucc) ≤
        ∑ c ∈ S, ∑ i ∈ J c, (P.pts i.succ - P.pts i.castSucc) := by
      calc
        ∑ i ∈ Bad, (P.pts i.succ - P.pts i.castSucc)
            ≤ ∑ i ∈ Bad, ∑ c ∈ S,
                (if i ∈ J c then P.pts i.succ - P.pts i.castSucc else 0) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              obtain ⟨c, hcS, hci⟩ := (Finset.mem_filter.mp hi).2
              simpa [hci] using Finset.single_le_sum (f := fun c ↦
                  if i ∈ J c then P.pts i.succ - P.pts i.castSucc else 0)
                (fun c _ ↦ by split_ifs <;> [exact P.sub_nonneg_pts i; exact le_rfl]) hcS
        _ = ∑ c ∈ S, ∑ i ∈ Bad.filter (· ∈ J c), (P.pts i.succ - P.pts i.castSucc) := by
              rw [Finset.sum_comm]; simp_rw [Finset.sum_filter]
        _ ≤ ∑ c ∈ S, ∑ i ∈ J c, (P.pts i.succ - P.pts i.castSucc) :=
              Finset.sum_le_sum fun c _ ↦
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun _ hi ↦ (Finset.mem_filter.mp hi).2) fun i _ _ ↦ P.sub_nonneg_pts i
    have h2M : 0 ≤ 2 * M₀ := by linarith [le_max_right M 0]
    have hr_eq : (2 * M₀ + 1) * ((4 * (S.card : ℝ) + 1) * r) = ε / 4 := by
      dsimp [r]; have h1 : (2 * M₀ + 1 : ℝ) ≠ 0 := by linarith
      have h2 : (4 * (S.card : ℝ) + 1 : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]
    calc
      ∑ i ∈ Bad, ‖∫ s in (P.pts i.castSucc)..(P.pts i.succ), (g (ξ i) - g s)‖
          ≤ ∑ i ∈ Bad, (2 * M₀) * (P.pts i.succ - P.pts i.castSucc) :=
            Finset.sum_le_sum fun i _ ↦ hbad_bound i
      _ = (2 * M₀) * ∑ i ∈ Bad, (P.pts i.succ - P.pts i.castSucc) :=
            (Finset.mul_sum Bad _ _).symm
      _ ≤ (2 * M₀) * ∑ c ∈ S, ∑ i ∈ J c, (P.pts i.succ - P.pts i.castSucc) :=
            mul_le_mul_of_nonneg_left h1 h2M
      _ ≤ (2 * M₀) * ∑ _c ∈ S, (4 * r) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦
              clamp_ball_subinterval_sum_le P hP_r c) h2M
      _ = (2 * M₀) * ((S.card : ℝ) * (4 * r)) := by simp
      _ = (2 * M₀) * ((4 * (S.card : ℝ)) * r) := by ring
      _ ≤ (2 * M₀) * ((4 * (S.card : ℝ) + 1) * r) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (lt_add_one _).le hr.le) h2M
      _ < (2 * M₀ + 1) * ((4 * (S.card : ℝ) + 1) * r) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = ε / 4 := hr_eq
  calc
    ‖riemannStieltjesSum (fun s ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (g s)) id P ξ -
        ∫ s in a..b, g s‖
        ≤ ∑ i : Fin P.n,
            ‖∫ s in (P.pts i.castSucc)..(P.pts i.succ), (g (ξ i) - g s)‖ :=
          hdiff_eq ▸ norm_sum_le _ _
    _ = ∑ i ∈ Finset.univ \ Bad,
            ‖∫ s in (P.pts i.castSucc)..(P.pts i.succ), (g (ξ i) - g s)‖ +
          ∑ i ∈ Bad, ‖∫ s in (P.pts i.castSucc)..(P.pts i.succ), (g (ξ i) - g s)‖ := by
          rw [← Finset.sum_sdiff (Finset.subset_univ Bad), add_comm]
    _ < ε / 4 + ε / 4 := add_lt_add hsum_good hsum_bad
    _ < ε := by linarith

/-- Evaluation form of `hasRiemannStieltjesIntegral_smulRight_id_of_finite_discont`. -/
theorem riemannStieltjesIntegral_smulRight_id_of_finite_discont {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {g : ℝ → X} {S : Finset ℝ}
    {a b : ℝ} (hab : a ≤ b) (hg_bdd : ∃ M : ℝ, ∀ s ∈ Icc a b, ‖g s‖ ≤ M)
    (hg_cont : ∀ s ∈ Icc a b \ (S : Set ℝ), ContinuousWithinAt g (Icc a b) s)
    (hg_int : IntervalIntegrable g volume a b) :
    riemannStieltjesIntegral (fun s ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (g s)) id a b =
      ∫ s in a..b, g s :=
  (hasRiemannStieltjesIntegral_smulRight_id_of_finite_discont hab hg_bdd hg_cont
    hg_int).riemannStieltjesIntegral_eq

end BochnerReduction

/-! ### 4. Non-Vacuity Witnesses -/

example :
    RiemannStieltjesIntegrable
      (fun s : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight ((1 : ℝ), s))
      (fun t : ℝ ↦ t * t) 0 1 := by
  have hF : ContinuousOn
      (fun s : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight ((1 : ℝ), s)) (Icc (0 : ℝ) 1) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ (ℝ × ℝ)
      (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t * t) (1 * s + s * 1) s := fun s _ ↦
    (hasDerivAt_id' s).mul (hasDerivAt_id' s)
  have hγ' : ContinuousOn (fun s : ℝ ↦ 1 * s + s * 1) (Icc (0 : ℝ) 1) :=
    ((continuous_const.mul continuous_id).add (continuous_id.mul continuous_const)).continuousOn
  exact (hasRiemannStieltjesIntegral_of_hasDerivAt zero_le_one hF hγ hγ').riemannStieltjesIntegrable

example :
    RiemannStieltjesIntegrable
      (fun s : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight
        ((Ici (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) s))
      id 0 1 := by
  let g : ℝ → ℝ := (Ici (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  have hg_bdd : ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ‖g s‖ ≤ M := ⟨1, fun s _ ↦ by
    dsimp [g, Set.indicator]
    split_ifs <;> norm_num⟩
  have hg_cont : ∀ s ∈ Icc (0 : ℝ) 1 \ (({1 / 2} : Finset ℝ) : Set ℝ),
      ContinuousWithinAt g (Icc (0 : ℝ) 1) s := fun s hs ↦ by
    have hne : s ≠ 1 / 2 := by simpa using hs.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : g =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        exact Set.indicator_of_notMem (not_le_of_gt ht) _
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · have hev : g =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with t ht
        exact Set.indicator_of_mem ht.le _
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((intervalIntegrable_const (c := (1 : ℝ))).1.indicator measurableSet_Ici)
  exact (hasRiemannStieltjesIntegral_smulRight_id_of_finite_discont (S := {1 / 2}) zero_le_one
    hg_bdd hg_cont hg_int).riemannStieltjesIntegrable

end PaperLib.MeasureTheory
