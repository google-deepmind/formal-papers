/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.EllipticComparison
public import TauCeti.Topology.Algebra.Module.Trace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Perron's Method for Elliptic Viscosity Solutions

Perron's method (Ishii 1987; Crandall–Ishii–Lions) for degenerate elliptic Dirichlet problems
$F(x, u(x), \nabla u(x), D^2 u(x)) = 0$ on open subsets $\Omega$ of real Hilbert spaces and
existence-uniqueness on bounded open subsets of $\mathbb{R}^N$ equipped with continuous
subsolution/supersolution barriers agreeing on $\partial\Omega$.

## Main declarations

* `Viscosity.perronAdmissible`, `Viscosity.perronAdmissible_def`,
  `Viscosity.mem_perronAdmissible_iff`.
* `Viscosity.perronSup`, `Viscosity.perronSup_def`, `Viscosity.perronSup_apply`,
  `Viscosity.le_perronSup_of_mem`, `Viscosity.perronSup_le_of_mem`.
* `Viscosity.perron_bump_isSubsolution_and_isSupersolution`: envelope barrier inequalities,
  boundary attainment, subsolution property of `uscEnvelope (closure Ω) W`, and supersolution
  property of `lscEnvelope (closure Ω) W`.
* `Viscosity.existsUnique_dirichlet_solution_of_proper`: existence and uniqueness of a continuous
  viscosity solution to $G(\nabla u, D^2 u) + \gamma u - f(x) = 0$ ($\gamma > 0$) on a bounded
  open subset $\Omega \subseteq \mathrm{EuclideanSpace}\ \mathbb{R}\ \iota$ between matching
  continuous barriers.
* `Viscosity.existsUnique_dirichlet_solution_ball_fin2`: concrete non-vacuity witness on the unit
  ball in $\mathbb{R}^2$ for $-\Delta u + u = 0$ with zero boundary data.

## References

* Isabeau Birindelli, Giulio Galise, Hitoshi Ishii, *Balance between degenerate elliptic
  operators and coercive Hamiltonians*, arXiv:2608.02198 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace Viscosity

/-! ### Section 1: Perron Admissible Family and Supremum -/

section PerronDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Admissible Perron family of upper semicontinuous viscosity subsolutions on `Ω` bounded
between `uLow` and `uHigh` on `closure Ω`. -/
def perronAdmissible (Ω : Set E) (F : E → ℝ → E → (E →L[ℝ] E) → ℝ)
    (uLow uHigh : E → ℝ) : Set (E → ℝ) :=
  {w | UpperSemicontinuousOn w Ω ∧ IsSubsolutionOn Ω F w ∧
    ∀ x ∈ closure Ω, uLow x ≤ w x ∧ w x ≤ uHigh x}

/-- Definitional unfolding of `Viscosity.perronAdmissible`. -/
theorem perronAdmissible_def (Ω : Set E) (F : E → ℝ → E → (E →L[ℝ] E) → ℝ)
    (uLow uHigh : E → ℝ) :
    perronAdmissible Ω F uLow uHigh =
      {w | UpperSemicontinuousOn w Ω ∧ IsSubsolutionOn Ω F w ∧
        ∀ x ∈ closure Ω, uLow x ≤ w x ∧ w x ≤ uHigh x} := rfl

/-- Membership characterization for `Viscosity.perronAdmissible`. -/
@[simp, grind =]
theorem mem_perronAdmissible_iff {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    {uLow uHigh w : E → ℝ} :
    w ∈ perronAdmissible Ω F uLow uHigh ↔
      UpperSemicontinuousOn w Ω ∧ IsSubsolutionOn Ω F w ∧
        ∀ x ∈ closure Ω, uLow x ≤ w x ∧ w x ≤ uHigh x := Iff.rfl

/-- Pointwise Perron supremum of all admissible viscosity subsolutions between `uLow` and
`uHigh`. -/
def perronSup (Ω : Set E) (F : E → ℝ → E → (E →L[ℝ] E) → ℝ)
    (uLow uHigh : E → ℝ) (x : E) : ℝ :=
  sSup ((fun w : E → ℝ ↦ w x) '' perronAdmissible Ω F uLow uHigh)

/-- Function-level unfolding of `Viscosity.perronSup`. -/
theorem perronSup_def (Ω : Set E) (F : E → ℝ → E → (E →L[ℝ] E) → ℝ)
    (uLow uHigh : E → ℝ) :
    perronSup Ω F uLow uHigh =
      fun x ↦ sSup ((fun w : E → ℝ ↦ w x) '' perronAdmissible Ω F uLow uHigh) := rfl

/-- Pointwise unfolding of `Viscosity.perronSup`. -/
@[grind =]
theorem perronSup_apply (Ω : Set E) (F : E → ℝ → E → (E →L[ℝ] E) → ℝ)
    (uLow uHigh : E → ℝ) (x : E) :
    perronSup Ω F uLow uHigh x =
      sSup ((fun w : E → ℝ ↦ w x) '' perronAdmissible Ω F uLow uHigh) := rfl

/-- Any admissible Perron subsolution lies pointwise below `perronSup` on `closure Ω`. -/
theorem le_perronSup_of_mem {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    {uLow uHigh w : E → ℝ} (hw : w ∈ perronAdmissible Ω F uLow uHigh) {x : E}
    (hx : x ∈ closure Ω) :
    w x ≤ perronSup Ω F uLow uHigh x := by
  rw [perronSup_apply]
  refine le_csSup ⟨uHigh x, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨v, hv, rfl⟩; exact (hv.2.2 x hx).2

/-- `perronSup` lies pointwise below `uHigh` on `closure Ω` whenever `perronAdmissible` is
nonempty. -/
theorem perronSup_le_of_mem {Ω : Set E} {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    {uLow uHigh w₀ : E → ℝ} (hw₀ : w₀ ∈ perronAdmissible Ω F uLow uHigh) {x : E}
    (hx : x ∈ closure Ω) :
    perronSup Ω F uLow uHigh x ≤ uHigh x := by
  rw [perronSup_apply]
  refine csSup_le ⟨w₀ x, w₀, hw₀, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩; exact (hv.2.2 x hx).2

end PerronDefinitions

/-! ### Section 2: Perron's Bump Lemma -/

section PerronBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma gradient_norm_sq_sub (x₀ z : E) :
    ∇ (fun y : E ↦ ‖y - x₀‖ ^ 2) z = (2 : ℝ) • (z - x₀) := by
  have hfd : HasFDerivAt (fun y : E ↦ ⟪y - x₀, y - x₀⟫_ℝ)
      (InnerProductSpace.toDual ℝ E ((2 : ℝ) • (z - x₀))) z := by
    refine (((hasFDerivAt_id z).sub_const x₀).inner ℝ
      ((hasFDerivAt_id z).sub_const x₀)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [id_eq, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    rw [real_inner_comm (x := z - x₀) (y := h)]; ring
  have heq : (fun y : E ↦ ‖y - x₀‖ ^ 2) = fun y : E ↦ ⟪y - x₀, y - x₀⟫_ℝ :=
    funext fun y ↦ (real_inner_self_eq_norm_sq (y - x₀)).symm
  rw [heq]; exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

omit [CompleteSpace E] in
private lemma contDiff_norm_sq_sub (x₀ : E) : ContDiff ℝ ⊤ (fun z : E ↦ ‖z - x₀‖ ^ 2) := by
  have heq : (fun z : E ↦ ‖z - x₀‖ ^ 2) = fun z : E ↦ ⟪z - x₀, z - x₀⟫_ℝ :=
    funext fun z ↦ (real_inner_self_eq_norm_sq (z - x₀)).symm
  rw [heq]; exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)

omit [CompleteSpace E] in
private lemma contDiff_bump_test {φ : E → ℝ} (hφ : ContDiff ℝ ⊤ φ) (x₀ : E) (δ γ : ℝ) :
    ContDiff ℝ ⊤ (fun y : E ↦ φ y + δ - γ * ‖y - x₀‖ ^ 2) :=
  (hφ.add contDiff_const).sub (contDiff_const.mul (contDiff_norm_sq_sub x₀))

private lemma gradient_bump_test {φ : E → ℝ} (hφ : ContDiff ℝ ⊤ φ) (x₀ : E) (δ γ : ℝ) (y : E) :
    ∇ (fun z : E ↦ φ z + δ - γ * ‖z - x₀‖ ^ 2) y = ∇ φ y - (2 * γ) • (y - x₀) := by
  have h1 : DifferentiableAt ℝ (fun z : E ↦ φ z + δ) y :=
    (hφ.differentiable (by simp) y).add (differentiableAt_const δ)
  have h2 : DifferentiableAt ℝ (fun z : E ↦ γ * ‖z - x₀‖ ^ 2) y :=
    ((contDiff_norm_sq_sub x₀).differentiable (by simp) y).const_mul γ
  have hadd : ∇ (fun z : E ↦ φ z + δ) y = ∇ φ y := by
    simp only [gradient, fderiv_add_const]
  have hmul : ∇ (fun z : E ↦ γ * ‖z - x₀‖ ^ 2) y = (2 * γ) • (y - x₀) := by
    change ∇ (γ • fun z : E ↦ ‖z - x₀‖ ^ 2) y = (2 * γ) • (y - x₀)
    rw [TauCeti.gradient_const_smul, conj_trivial, gradient_norm_sq_sub, smul_smul]; ring_nf
  have hsub : (fun z : E ↦ φ z + δ - γ * ‖z - x₀‖ ^ 2) =
      (fun z ↦ φ z + δ) - (fun z ↦ γ * ‖z - x₀‖ ^ 2) := rfl
  rw [hsub, TauCeti.gradient_sub h1 h2, hadd, hmul]

private lemma hessianOperator_bump_test {φ : E → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (x₀ : E) (δ γ : ℝ) (y : E) :
    TauCeti.hessianOperator (fun z : E ↦ φ z + δ - γ * ‖z - x₀‖ ^ 2) y =
      TauCeti.hessianOperator φ y - (2 * γ) • ContinuousLinearMap.id ℝ E := by
  have hEq : ∇ (fun z : E ↦ φ z + δ - γ * ‖z - x₀‖ ^ 2) =
      fun z ↦ ∇ φ z - (2 * γ) • (z - x₀) :=
    funext (gradient_bump_test hφ x₀ δ γ)
  rw [← TauCeti.fderiv_gradient, hEq]
  have hφ_grad_diff : DifferentiableAt ℝ (∇ φ) y := by
    have hcd : ContDiff ℝ ⊤ (∇ φ) :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hφ.fderiv_right le_top)
    exact hcd.differentiable (by simp) y
  have hlin_eq : (fun z : E ↦ (2 * γ) • (z - x₀)) =
      fun z ↦ ((2 * γ) • ContinuousLinearMap.id ℝ E) z - (2 * γ) • x₀ :=
    funext fun z ↦ by simp [smul_sub]
  have hlin_diff : DifferentiableAt ℝ (fun z : E ↦ (2 * γ) • (z - x₀)) y := by
    rw [hlin_eq]
    exact (((2 * γ) • ContinuousLinearMap.id ℝ E).differentiableAt).sub (differentiableAt_const _)
  have hf : fderiv ℝ (fun z : E ↦ (2 * γ) • (z - x₀)) y =
      (2 * γ) • ContinuousLinearMap.id ℝ E := by
    rw [hlin_eq, fderiv_sub_const, ContinuousLinearMap.fderiv]
  change fderiv ℝ (∇ φ - fun z : E ↦ (2 * γ) • (z - x₀)) y = _
  rw [fderiv_sub hφ_grad_diff hlin_diff, TauCeti.fderiv_gradient, hf]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma isLocallyBoundedOn_between_cont {s : Set E} {uLow uHigh w : E → ℝ}
    (huLow : ContinuousOn uLow s) (huHigh : ContinuousOn uHigh s)
    (hw : ∀ x ∈ s, uLow x ≤ w x ∧ w x ≤ uHigh x) : IsLocallyBoundedOn w s := by
  rw [isLocallyBoundedOn_real_iff]; intro x hx
  have h1 : ∀ᶠ y in 𝓝[s] x, |uLow y - uLow x| < 1 :=
    (huLow x hx).eventually (Metric.ball_mem_nhds (uLow x) zero_lt_one)
  have h2 : ∀ᶠ y in 𝓝[s] x, |uHigh y - uHigh x| < 1 :=
    (huHigh x hx).eventually (Metric.ball_mem_nhds (uHigh x) zero_lt_one)
  obtain ⟨U, hU, hU_sub⟩ :=
    Filter.eventually_iff_exists_mem.mp (eventually_nhdsWithin_iff.mp (h1.and h2))
  refine ⟨U, hU, max (|uLow x| + 1) (|uHigh x| + 1), fun y hy ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hw y hy.2
  obtain ⟨hd1, hd2⟩ := hU_sub y hy.1 hy.2
  have hb1 : -(|uLow x| + 1) ≤ uLow y := by
    linarith [(abs_lt.mp hd1).1, neg_abs_le (uLow x)]
  have hb2 : uHigh y ≤ |uHigh x| + 1 := by
    linarith [(abs_lt.mp hd2).2, le_abs_self (uHigh x)]
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (hb1.trans hlo),
    hhi.trans (hb2.trans (le_max_right _ _))⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma upperSemicontinuousOn_glue_ball {Ω : Set E}
    {u w : E → ℝ} (hu_usc : UpperSemicontinuousOn u Ω)
    (hw_cont : Continuous w) {x₀ : E} {r : ℝ} [DecidablePred (· ∈ Metric.ball x₀ r)]
    (hbdry : ∀ y ∈ Metric.sphere x₀ r, w y < u y) :
    UpperSemicontinuousOn
      (fun y ↦ if y ∈ Metric.ball x₀ r then max (u y) (w y) else u y) Ω := by
  intro x hx c hc
  dsimp only at hc
  by_cases hxb : x ∈ Metric.ball x₀ r
  · split_ifs at hc; rw [gt_iff_lt, max_lt_iff] at hc
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.isOpen_ball.mem_nhds hxb,
      eventually_nhdsWithin_iff.mp (hu_usc x hx c hc.1),
      hw_cont.continuousAt.eventually (Iio_mem_nhds hc.2)] with y hyb hyu hyw hyΩ
    split_ifs; exact max_lt (hyu hyΩ) hyw
  · split_ifs at hc
    by_cases hxs : x ∈ Metric.sphere x₀ r
    · have hwc : w x < c := (hbdry x hxs).trans hc
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_nhdsWithin_iff.mp (hu_usc x hx c hc),
        hw_cont.continuousAt.eventually (Iio_mem_nhds hwc)] with y hyu hyw hyΩ
      split_ifs
      · exact max_lt (hyu hyΩ) hyw
      · exact hyu hyΩ
    · have hgt : r < dist x x₀ := by
        rcases lt_trichotomy (dist x x₀) r with hlt | heq | hgt
        · exact absurd (Metric.mem_ball.mpr hlt) hxb
        · exact absurd (Metric.mem_sphere.mpr heq) hxs
        · exact hgt
      have hnot_ev : ∀ᶠ y in 𝓝 x, y ∉ Metric.ball x₀ r := by
        filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hgt)] with y hy hyb
        have hd1 : dist y x < dist x x₀ - r := Metric.mem_ball.mp hy
        have hd2 : dist y x₀ < r := Metric.mem_ball.mp hyb
        have htri : dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
        rw [dist_comm x y] at htri; linarith
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hnot_ev, eventually_nhdsWithin_iff.mp (hu_usc x hx c hc)] with y hyn hyu hyΩ
      split_ifs; exact hyu hyΩ

private lemma isSubsolutionOn_glue_ball {Ω : Set E} (hΩ : IsOpen Ω)
    {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ))
    {u w : E → ℝ} (hu_sub : IsSubsolutionOn Ω F u)
    {x₀ : E} {r : ℝ} [DecidablePred (· ∈ Metric.ball x₀ r)] (hball : Metric.closedBall x₀ r ⊆ Ω)
    (hv_sub : IsSubsolutionOn (Metric.ball x₀ r) F w) :
    IsSubsolutionOn Ω F (fun y ↦ if y ∈ Metric.ball x₀ r then max (u y) (w y) else u y) := by
  let b : E → ℝ := fun y ↦ if y ∈ Metric.ball x₀ r then max (u y) (w y) else u y
  have hu_le_b : ∀ y, u y ≤ b y := fun y ↦ by
    dsimp [b]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hb_eq_out : EqOn b u (Ω \ Metric.closedBall x₀ r) := fun y hy ↦ by
    have hnot : y ∉ Metric.ball x₀ r := fun hmem ↦ hy.2 (Metric.ball_subset_closedBall hmem)
    dsimp [b]; split_ifs; rfl
  have hb_eq_in : EqOn b (fun y ↦ max (u y) (w y)) (Metric.ball x₀ r) := fun y hy ↦ by
    dsimp [b]; split_ifs; rfl
  have hsub_out : IsSubsolutionOn (Ω \ Metric.closedBall x₀ r) F b :=
    (hu_sub.mono (hΩ.sdiff Metric.isClosed_closedBall) Set.sdiff_subset).congr
      (fun _ _ _ _ _ ↦ rfl) hb_eq_out.symm
  have hsub_in : IsSubsolutionOn (Metric.ball x₀ r) F b :=
    (isSubsolutionOn_max (hu_sub.mono Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hball)) hv_sub).congr
      (fun _ _ _ _ _ ↦ rfl) hb_eq_in.symm
  change IsSubsolutionOn Ω F b
  refine ((tfae_isSubsolutionOn (u := b) hF).out 1 2).mpr fun x hx φ hφ ht ↦ ?_
  rw [TauCeti.PDE.strictTouchesFromAboveOn_iff, nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx)] at ht
  by_cases hx_ball : x ∈ Metric.ball x₀ r
  · have ht_in : TauCeti.PDE.StrictTouchesFromAboveOn (Metric.ball x₀ r) b φ x :=
      TauCeti.PDE.strictTouchesFromAboveOn_iff.mpr ⟨hx_ball, ht.2.1,
        ht.2.2.filter_mono nhdsWithin_le_nhds⟩
    exact hsub_in x hx_ball φ (hφ.contDiffAt.of_le (by simp)) ht_in.touchesFromAboveOn
  · by_cases hx_sph : x ∈ Metric.sphere x₀ r
    · have hxu : b x = u x := by dsimp [b]; split_ifs; rfl
      have ht_u : TauCeti.PDE.TouchesFromAboveOn Ω u φ x := by
        rw [TauCeti.PDE.touchesFromAboveOn_iff, nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx)]
        refine ⟨hx, hxu.symm.trans ht.2.1, ht.2.2.mono fun y hy ↦ ?_⟩
        by_cases hyx : y = x
        · subst hyx; exact (hxu.symm.trans ht.2.1).le
        · exact (hu_le_b y).trans (hy hyx).le
      rw [hxu]; exact hu_sub x hx _ (hφ.contDiffAt.of_le (by simp)) ht_u
    · have hx_out : x ∈ Ω \ Metric.closedBall x₀ r := by
        refine ⟨hx, fun hmem ↦ ?_⟩
        rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hmem) with hlt | heq
        · exact hx_ball (Metric.mem_ball.mpr hlt)
        · exact hx_sph (Metric.mem_sphere.mpr heq)
      have ht_out : TauCeti.PDE.StrictTouchesFromAboveOn (Ω \ Metric.closedBall x₀ r) b φ x :=
        TauCeti.PDE.strictTouchesFromAboveOn_iff.mpr ⟨hx_out, ht.2.1,
          ht.2.2.filter_mono nhdsWithin_le_nhds⟩
      exact hsub_out x hx_out φ (hφ.contDiffAt.of_le (by simp)) ht_out.touchesFromAboveOn

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma lsc_sub_cont_on {s : Set E} {f g : E → ℝ} (hf : LowerSemicontinuousOn f s)
    (hg : Continuous g) : LowerSemicontinuousOn (fun x ↦ f x - g x) s := fun x hx c hc ↦ by
  change c < f x - g x at hc
  have hε : 0 < ((f x - g x) - c) / 2 := div_pos (sub_pos.mpr hc) two_pos
  filter_upwards [hf x hx (f x - ((f x - g x) - c) / 2) (sub_lt_self (f x) hε),
    hg.continuousWithinAt.eventually
      (Iio_mem_nhds (lt_add_of_pos_right (g x) hε))] with y hyf hyg
  have hdiff : c < f y - g y := by
    calc c = (f x - ((f x - g x) - c) / 2) - (g x + ((f x - g x) - c) / 2) := by ring
      _ < f y - g y := sub_lt_sub hyf hyg
  exact hdiff

/-- **Perron's bump lemma**: for an open set `Ω`, a continuous degenerate elliptic operator `F`,
and matching continuous barriers `uLow ≤ uHigh` on `closure Ω`, the Perron supremum `W` satisfies
`uLow ≤ lscEnvelope (closure Ω) W ≤ W ≤ uscEnvelope (closure Ω) W ≤ uHigh` on `closure Ω`, attains
the boundary values `uLow = uHigh` on `frontier Ω`, `uscEnvelope (closure Ω) W` is a viscosity
subsolution on `Ω`, and `lscEnvelope (closure Ω) W` is a viscosity supersolution on `Ω`. -/
theorem perron_bump_isSubsolution_and_isSupersolution [ProperSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {F : E → ℝ → E → (E →L[ℝ] E) → ℝ}
    (hF_cont : ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ))
    (hF_ell : TauCeti.PDE.IsDegenerateElliptic F)
    {uLow uHigh : E → ℝ} (huLow_cont : ContinuousOn uLow (closure Ω))
    (huHigh_cont : ContinuousOn uHigh (closure Ω))
    (horder : ∀ x ∈ closure Ω, uLow x ≤ uHigh x)
    (hbdry : ∀ x ∈ frontier Ω, uLow x = uHigh x)
    (huLow_sub : IsSubsolutionOn Ω F uLow) (huHigh_sup : IsSupersolutionOn Ω F uHigh) :
    (∀ x ∈ closure Ω,
      uLow x ≤ lscEnvelope (closure Ω) (perronSup Ω F uLow uHigh) x ∧
      lscEnvelope (closure Ω) (perronSup Ω F uLow uHigh) x ≤ perronSup Ω F uLow uHigh x ∧
      perronSup Ω F uLow uHigh x ≤ uscEnvelope (closure Ω) (perronSup Ω F uLow uHigh) x ∧
      uscEnvelope (closure Ω) (perronSup Ω F uLow uHigh) x ≤ uHigh x) ∧
    (∀ x ∈ frontier Ω,
      uscEnvelope (closure Ω) (perronSup Ω F uLow uHigh) x = uLow x ∧
      lscEnvelope (closure Ω) (perronSup Ω F uLow uHigh) x = uLow x) ∧
    IsSubsolutionOn Ω F (uscEnvelope (closure Ω) (perronSup Ω F uLow uHigh)) ∧
    IsSupersolutionOn Ω F (lscEnvelope (closure Ω) (perronSup Ω F uLow uHigh)) := by
  let W : E → ℝ := perronSup Ω F uLow uHigh
  let WStar : E → ℝ := uscEnvelope (closure Ω) W
  let WSub : E → ℝ := lscEnvelope (closure Ω) W
  have huLow_adm : uLow ∈ perronAdmissible Ω F uLow uHigh :=
    ⟨(huLow_cont.mono subset_closure).upperSemicontinuousOn, huLow_sub,
      fun x hx ↦ ⟨le_rfl, horder x hx⟩⟩
  have hW_between : ∀ x ∈ closure Ω, uLow x ≤ W x ∧ W x ≤ uHigh x :=
    fun x hx ↦ ⟨le_perronSup_of_mem huLow_adm hx, perronSup_le_of_mem huLow_adm hx⟩
  have hW_locBdd : IsLocallyBoundedOn W (closure Ω) :=
    isLocallyBoundedOn_between_cont huLow_cont huHigh_cont hW_between
  have h_env_bounds : ∀ x ∈ closure Ω,
      uLow x ≤ WSub x ∧ WSub x ≤ W x ∧ W x ≤ WStar x ∧ WStar x ≤ uHigh x := fun x hx ↦
    ⟨le_lscEnvelope_of_lowerSemicontinuousOn huLow_cont.lowerSemicontinuousOn
      (fun y hy ↦ (hW_between y hy).1) hx,
     lscEnvelope_le hW_locBdd hx,
     le_uscEnvelope hW_locBdd hx,
     uscEnvelope_le_of_upperSemicontinuousOn huHigh_cont.upperSemicontinuousOn
      (fun y hy ↦ (hW_between y hy).2) hx⟩
  have h_bdry_env : ∀ x ∈ frontier Ω, WStar x = uLow x ∧ WSub x = uLow x := fun x hx ↦ by
    have hx_cl : x ∈ closure Ω := frontier_subset_closure hx
    obtain ⟨h1, h2, h3, h4⟩ := h_env_bounds x hx_cl
    have heq : uLow x = uHigh x := hbdry x hx
    exact ⟨le_antisymm (h4.trans heq.symm.le) (h1.trans (h2.trans h3)),
      le_antisymm (h2.trans (h3.trans (h4.trans heq.symm.le))) h1⟩
  have hW_bdd_Ω : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ M : ℝ,
      ∀ w ∈ perronAdmissible Ω F uLow uHigh, ∀ y ∈ U ∩ Ω, w y ≤ M := fun x hx ↦ by
    obtain ⟨U, hU, M, hM⟩ := isLocallyBoundedOn_real_iff.mp hW_locBdd x (subset_closure hx)
    refine ⟨U, hU, M, fun w hw y hy ↦ ?_⟩
    exact (le_perronSup_of_mem hw (subset_closure hy.2)).trans
      ((le_abs_self _).trans (hM y ⟨hy.1, subset_closure hy.2⟩))
  have hWStar_eq_Ω : EqOn WStar (uscEnvelope Ω W) Ω :=
    uscEnvelope_eqOn_of_isOpen_subset hΩ subset_closure fun x hx ↦ by
      obtain ⟨U, hU, M, hM⟩ := isLocallyBoundedOn_real_iff.mp hW_locBdd x (subset_closure hx)
      exact ⟨U, hU, M, by
        rintro _ ⟨y, hy, rfl⟩; exact (le_abs_self (W y)).trans (hM y ⟨hy.1, subset_closure hy.2⟩)⟩
  have hWStar_sub : IsSubsolutionOn Ω F WStar :=
    (isSubsolutionOn_uscEnvelope_sSup hΩ hF_cont ⟨uLow, huLow_adm⟩
      (fun w hw ↦ hw.1) (fun w hw ↦ hw.2.1) hW_bdd_Ω).congr
      (fun _ _ _ _ _ ↦ rfl) hWStar_eq_Ω.symm
  have hWSub_sup : IsSupersolutionOn Ω F WSub := by
    classical
    refine ((tfae_isSupersolutionOn hF_cont).out 1 2).mpr fun x₀ hx₀ φ hφ ht ↦ ?_
    by_contra hnot; push Not at hnot
    rw [TauCeti.PDE.strictTouchesFromBelowOn_iff, nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx₀)] at ht
    have hWSub_le_uHigh : WSub x₀ ≤ uHigh x₀ := by
      obtain ⟨_, h2, h3, h4⟩ := h_env_bounds x₀ (subset_closure hx₀)
      exact h2.trans (h3.trans h4)
    have hWSub_lt_uHigh : WSub x₀ < uHigh x₀ := by
      refine lt_of_le_of_ne hWSub_le_uHigh fun heq ↦ ?_
      have ht_hi : TauCeti.PDE.TouchesFromBelowOn Ω uHigh φ x₀ := by
        rw [TauCeti.PDE.touchesFromBelowOn_iff, nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx₀)]
        refine ⟨hx₀, heq.symm.trans ht.2.1, ?_⟩
        filter_upwards [hΩ.mem_nhds hx₀, ht.2.2] with y hyΩ hy
        obtain ⟨_, h2, h3, h4⟩ := h_env_bounds y (subset_closure hyΩ)
        by_cases hyx : y = x₀
        · subst hyx; exact (ht.2.1.symm.trans heq).le
        · exact (hy hyx).le.trans (h2.trans (h3.trans h4))
      have hres := huHigh_sup x₀ hx₀ φ (hφ.contDiffAt.of_le (by simp)) ht_hi
      rw [← heq] at hres; linarith
    let v : ℝ → ℝ → E → ℝ := fun δ γ y ↦ φ y + δ - γ * ‖y - x₀‖ ^ 2
    let Φ : E × ℝ × ℝ → ℝ := fun p ↦
      F p.1 (v p.2.1 p.2.2 p.1) (∇ (v p.2.1 p.2.2) p.1)
        (TauCeti.hessianOperator (v p.2.1 p.2.2) p.1)
    have hgrad_cont : Continuous (∇ φ) := by
      have hcd : ContDiff ℝ ⊤ (∇ φ) :=
        (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hφ.fderiv_right le_top)
      exact hcd.continuous
    have hhess_cont : Continuous (TauCeti.hessianOperator φ) := by
      have hcd : ContDiff ℝ ⊤ (∇ φ) :=
        (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hφ.fderiv_right le_top)
      have hcd2 : ContDiff ℝ ⊤ (fderiv ℝ (∇ φ)) := hcd.fderiv_right le_top
      have hEq : TauCeti.hessianOperator φ = fderiv ℝ (∇ φ) :=
        funext fun y ↦ (TauCeti.fderiv_gradient (f := φ) y).symm
      rw [hEq]; exact hcd2.continuous
    have hΦ_cont : ContinuousAt Φ (x₀, (0 : ℝ), (0 : ℝ)) := by
      have harg : Continuous fun p : E × ℝ × ℝ ↦
          (p.1, v p.2.1 p.2.2 p.1, ∇ (v p.2.1 p.2.2) p.1,
            TauCeti.hessianOperator (v p.2.1 p.2.2) p.1) := by
        have h1 : Continuous fun p : E × ℝ × ℝ ↦ v p.2.1 p.2.2 p.1 := by
          dsimp [v]; fun_prop
        have h2 : Continuous fun p : E × ℝ × ℝ ↦ ∇ (v p.2.1 p.2.2) p.1 := by
          have heq : (fun p : E × ℝ × ℝ ↦ ∇ (v p.2.1 p.2.2) p.1) =
              fun p ↦ ∇ φ p.1 - (2 * p.2.2) • (p.1 - x₀) :=
            funext fun p ↦ gradient_bump_test hφ x₀ p.2.1 p.2.2 p.1
          rw [heq]; fun_prop
        have h3 : Continuous fun p : E × ℝ × ℝ ↦
            TauCeti.hessianOperator (v p.2.1 p.2.2) p.1 := by
          have heq : (fun p : E × ℝ × ℝ ↦ TauCeti.hessianOperator (v p.2.1 p.2.2) p.1) =
              fun p ↦ TauCeti.hessianOperator φ p.1 -
                (2 * p.2.2) • ContinuousLinearMap.id ℝ E :=
            funext fun p ↦ hessianOperator_bump_test hφ x₀ p.2.1 p.2.2 p.1
          rw [heq]; fun_prop
        exact continuous_fst.prodMk (h1.prodMk (h2.prodMk h3))
      have h0 : (x₀, v 0 0 x₀, ∇ (v 0 0) x₀, TauCeti.hessianOperator (v 0 0) x₀) =
          (x₀, WSub x₀, ∇ φ x₀, TauCeti.hessianOperator φ x₀) := by
        rw [gradient_bump_test hφ, hessianOperator_bump_test hφ]
        simp [v, ht.2.1]
      have hFc : ContinuousAt (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
          (x₀, v 0 0 x₀, ∇ (v 0 0) x₀, TauCeti.hessianOperator (v 0 0) x₀) := by
        rw [h0]; exact hF_cont.continuousAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hx₀, trivial⟩)
      exact ContinuousAt.comp
        (g := fun q : E × ℝ × E × (E →L[ℝ] E) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
        (f := fun p : E × ℝ × ℝ ↦
          (p.1, v p.2.1 p.2.2 p.1, ∇ (v p.2.1 p.2.2) p.1,
            TauCeti.hessianOperator (v p.2.1 p.2.2) p.1))
        hFc (harg.continuousAt (x := (x₀, (0 : ℝ), (0 : ℝ))))
    have hΦ0 : Φ (x₀, (0 : ℝ), (0 : ℝ)) < 0 := by
      dsimp [Φ]; rw [gradient_bump_test hφ, hessianOperator_bump_test hφ]
      simpa [v, ht.2.1] using hnot
    have hU_p : ∀ᶠ p in 𝓝 (x₀, (0 : ℝ), (0 : ℝ)), Φ p < 0 :=
      hΦ_cont.eventually (Iio_mem_nhds hΦ0)
    rw [nhds_prod_eq, nhds_prod_eq] at hU_p
    obtain ⟨U_x, hU_x, U_d, hU_d, hU_sub1⟩ := Filter.mem_prod_iff.mp hU_p
    obtain ⟨U_δ, hU_δ, U_γ, hU_γ, hU_sub2⟩ := Filter.mem_prod_iff.mp hU_d
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hU_x
    obtain ⟨η_δ, hη_δ, hη_δ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hU_δ
    obtain ⟨η_γ, hη_γ, hη_γ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hU_γ
    set η₁ : ℝ := min η_δ η_γ; have hη₁ : 0 < η₁ := lt_min hη_δ hη_γ
    set η₁' : ℝ := min (η₁ / 2) ((uHigh x₀ - φ x₀) / 2)
    have hη₁' : 0 < η₁' := lt_min (half_pos hη₁) (half_pos (sub_pos.mpr (ht.2.1 ▸ hWSub_lt_uHigh)))
    have huHigh_at : ContinuousAt uHigh x₀ :=
      (huHigh_cont.continuousWithinAt (subset_closure hx₀)).continuousAt
        (mem_nhds_iff.mpr ⟨Ω, subset_closure, hΩ, hx₀⟩)
    have hgap_ev : ∀ᶠ y in 𝓝 x₀, η₁' < uHigh y - φ y :=
      (huHigh_at.sub hφ.continuous.continuousAt).eventually
        (Ioi_mem_nhds (by dsimp [η₁']; linarith [min_le_right (η₁ / 2) ((uHigh x₀ - φ x₀) / 2)]))
    have hall_ev : ∀ᶠ y in 𝓝 x₀, y ∈ Ω ∧ η₁' < uHigh y - φ y ∧ (y ≠ x₀ → φ y < WSub y) :=
      Filter.Eventually.and (hΩ.mem_nhds hx₀) (hgap_ev.and ht.2.2)
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp hall_ev
    set r : ℝ := min (r₁ / 2) (r₂ / 2); have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hr₂)
    have hball_Ω : Metric.closedBall x₀ r ⊆ Ω := fun y hy ↦
      (hr₂_sub (lt_of_le_of_lt hy ((min_le_right _ _).trans_lt (half_lt_self hr₂)))).1
    have hball_r₁ : Metric.closedBall x₀ r ⊆ Metric.ball x₀ r₁ := fun y hy ↦
      lt_of_le_of_lt hy ((min_le_left _ _).trans_lt (half_lt_self hr₁))
    have hex_params : ∃ δ γ : ℝ, 0 < δ ∧ δ ≤ η₁' ∧ 0 < γ ∧ γ < η₁ ∧
        ∀ y ∈ Metric.sphere x₀ r, v δ γ y < WSub y := by
      by_cases hS : (Metric.sphere x₀ r).Nonempty
      · obtain ⟨yₘ, hyₘS, hyₘ_min⟩ := (lsc_sub_cont_on
          ((lowerSemicontinuousOn_lscEnvelope hW_locBdd).mono
            (Metric.sphere_subset_closedBall.trans (hball_Ω.trans subset_closure)))
          hφ.continuous).exists_isMinOn hS (isCompact_sphere x₀ r)
        have hyₘ_ne : yₘ ≠ x₀ := fun h ↦ by
          have hs : dist yₘ x₀ = r := Metric.mem_sphere.mp hyₘS
          simp [h] at hs; linarith
        have hm : 0 < WSub yₘ - φ yₘ :=
          sub_pos.mpr ((hr₂_sub (lt_of_le_of_lt (Metric.sphere_subset_closedBall hyₘS)
            ((min_le_right _ _).trans_lt (half_lt_self hr₂)))).2.2 hyₘ_ne)
        set γ : ℝ := min (η₁ / 2) ((WSub yₘ - φ yₘ) / (2 * r ^ 2))
        have hγ_pos : 0 < γ := lt_min (half_pos hη₁) (div_pos hm (by positivity))
        have hγ_lt : γ < η₁ := (min_le_left _ _).trans_lt (half_lt_self hη₁)
        set δ : ℝ := min η₁' (γ * r ^ 2 / 2)
        have hδ_pos : 0 < δ := lt_min hη₁' (half_pos (mul_pos hγ_pos (sq_pos_of_pos hr)))
        refine ⟨δ, γ, hδ_pos, min_le_left _ _, hγ_pos, hγ_lt, fun y hyS ↦ ?_⟩
        have hdist : ‖y - x₀‖ ^ 2 = r ^ 2 := by
          rw [← dist_eq_norm, Metric.mem_sphere.mp hyS]
        have hmin_y : WSub yₘ - φ yₘ ≤ WSub y - φ y := hyₘ_min hyS
        have hδ_le : δ ≤ γ * r ^ 2 / 2 := min_le_right _ _
        have hγ_le : γ * r ^ 2 ≤ (WSub yₘ - φ yₘ) / 2 := by
          have h1 := mul_le_mul_of_nonneg_right
            (min_le_right (η₁ / 2) ((WSub yₘ - φ yₘ) / (2 * r ^ 2))) (sq_nonneg r)
          have h2 : (WSub yₘ - φ yₘ) / (2 * r ^ 2) * r ^ 2 = (WSub yₘ - φ yₘ) / 2 := by
            field_simp [hr.ne']
          linarith
        dsimp [v]; rw [hdist]; linarith
      · refine ⟨η₁', η₁ / 2, hη₁', le_rfl, half_pos hη₁, half_lt_self hη₁, fun y hyS ↦ ?_⟩
        exact absurd ⟨y, hyS⟩ hS
    obtain ⟨δ, γ, hδ_pos, hδ_le, hγ_pos, hγ_lt, hsph_lt⟩ := hex_params
    have hδ_abs : |δ| < η₁ := by
      rw [abs_of_pos hδ_pos]
      exact hδ_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη₁))
    have hγ_abs : |γ| < η₁ := by rw [abs_of_pos hγ_pos]; exact hγ_lt
    have hv_sub : IsSubsolutionOn (Metric.ball x₀ r) F (v δ γ) := by
      refine (isSubsolutionOn_iff_classical Metric.isOpen_ball
        ((contDiff_bump_test hφ x₀ δ γ).contDiffOn.of_le le_top) hF_ell).mpr fun y hy ↦ ?_
      have hy_r₁ : y ∈ Metric.ball x₀ r₁ := hball_r₁ (Metric.ball_subset_closedBall hy)
      have hmem : (y, δ, γ) ∈ U_x ×ˢ (U_δ ×ˢ U_γ) :=
        ⟨hr₁_sub hy_r₁, hη_δ_sub (by simpa [Real.dist_eq] using hδ_abs.trans_le (min_le_left _ _)),
          hη_γ_sub (by simpa [Real.dist_eq] using hγ_abs.trans_le (min_le_right _ _))⟩
      exact (hU_sub1 ⟨hmem.1, hU_sub2 hmem.2⟩).le
    have hWStar_usc : UpperSemicontinuousOn WStar Ω :=
      (upperSemicontinuousOn_uscEnvelope hW_locBdd).mono subset_closure
    have hv_cont : Continuous (v δ γ) := (contDiff_bump_test hφ x₀ δ γ).continuous
    let b : E → ℝ := fun y ↦ if y ∈ Metric.ball x₀ r then max (WStar y) (v δ γ y) else WStar y
    have hsph_lt_WStar : ∀ y ∈ Metric.sphere x₀ r, v δ γ y < WStar y := fun y hyS ↦ by
      obtain ⟨_, h2, h3, _⟩ := h_env_bounds y
        (subset_closure (hball_Ω (Metric.sphere_subset_closedBall hyS)))
      exact (hsph_lt y hyS).trans_le (h2.trans h3)
    have hb_adm : b ∈ perronAdmissible Ω F uLow uHigh := by
      refine ⟨upperSemicontinuousOn_glue_ball hWStar_usc hv_cont hsph_lt_WStar,
        isSubsolutionOn_glue_ball hΩ hF_cont hWStar_sub hball_Ω hv_sub, fun y hy_cl ↦ ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := h_env_bounds y hy_cl
      by_cases hyb : y ∈ Metric.ball x₀ r
      · dsimp [b]; split_ifs
        have hv_hi : v δ γ y ≤ uHigh y := by
          have hgap := (hr₂_sub (lt_of_lt_of_le hyb
            ((min_le_right _ _).trans (half_le_self hr₂.le)))).2.1
          have hnn : 0 ≤ γ * ‖y - x₀‖ ^ 2 := by positivity
          dsimp [v]; linarith
        exact ⟨(h1.trans (h2.trans h3)).trans (le_max_left _ _), max_le h4 hv_hi⟩
      · dsimp [b]; split_ifs; exact ⟨h1.trans (h2.trans h3), h4⟩
    obtain ⟨ρ₁, hρ₁, hv_close⟩ := Metric.continuousAt_iff.mp hv_cont.continuousAt
      (δ / 2) (half_pos hδ_pos)
    set ρ : ℝ := min r ρ₁; have hρ : 0 < ρ := lt_min hr hρ₁
    have hv_x₀ : v δ γ x₀ = WSub x₀ + δ := by simp [v, ht.2.1]
    have hlb_nhds : ∀ y ∈ Metric.ball x₀ ρ ∩ closure Ω, WSub x₀ + δ / 2 ≤ W y := fun y hy ↦ by
      have hyb : y ∈ Metric.ball x₀ r :=
        Metric.ball_subset_ball (min_le_left _ _) hy.1
      have hdist : dist (v δ γ y) (v δ γ x₀) < δ / 2 :=
        hv_close (lt_of_lt_of_le hy.1 (min_le_right _ _))
      have hv_ge : WSub x₀ + δ / 2 ≤ v δ γ y := by
        rw [Real.dist_eq, hv_x₀] at hdist; linarith [(abs_lt.mp hdist).1]
      have hb_ge : v δ γ y ≤ b y := by dsimp [b]; split_ifs; exact le_max_right _ _
      exact hv_ge.trans (hb_ge.trans (le_perronSup_of_mem hb_adm hy.2))
    have hbdd_below : BddBelow (W '' (Metric.ball x₀ ρ ∩ closure Ω)) :=
      ⟨WSub x₀ + δ / 2, by rintro _ ⟨y, hy, rfl⟩; exact hlb_nhds y hy⟩
    have hle_sInf : WSub x₀ + δ / 2 ≤ sInf (W '' (Metric.ball x₀ ρ ∩ closure Ω)) :=
      le_csInf ⟨W x₀, x₀, ⟨Metric.mem_ball_self hρ, subset_closure hx₀⟩, rfl⟩
        (by rintro _ ⟨y, hy, rfl⟩; exact hlb_nhds y hy)
    have hsInf_le : sInf (W '' (Metric.ball x₀ ρ ∩ closure Ω)) ≤ WSub x₀ :=
      sInf_le_lscEnvelope (subset_closure hx₀)
        ⟨Metric.isOpen_ball, Metric.mem_ball_self hρ, hbdd_below⟩
    linarith
  exact ⟨h_env_bounds, h_bdry_env, hWStar_sub, hWSub_sup⟩

end PerronBump

/-! ### Section 3: Existence and Uniqueness for Proper Elliptic Dirichlet Problems -/

section ProperDirichlet

private lemma continuousOn_proper_op_perron {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set E}
    {G : E → (E →L[ℝ] E) → ℝ} (hG : Continuous (Function.uncurry G))
    (γ : ℝ) {f : E → ℝ} (hf : ContinuousOn f Ω) :
    ContinuousOn (fun q : E × ℝ × E × (E →L[ℝ] E) ↦ G q.2.2.1 q.2.2.2 + γ * q.2.1 - f q.1)
      (Ω ×ˢ Set.univ) :=
  ((hG.comp (continuous_snd.comp continuous_snd)).continuousOn.add
    (continuous_const.mul (continuous_fst.comp continuous_snd)).continuousOn).sub
    (hf.comp continuous_fst.continuousOn fun _ hq ↦ hq.1)

/-- **Perron existence and uniqueness theorem**: on a bounded open subset
`Ω ⊆ EuclideanSpace ℝ ι`, given a continuous degenerate elliptic operator `G`, `γ > 0`,
`ContinuousOn f Ω`, and continuous subsolution/supersolution barriers `uLow ≤ uHigh` on `closure Ω`
agreeing with `g` on `frontier Ω`, there exists a unique continuous viscosity solution `u` on
`closure Ω` to `G(∇ u, D² u) + γ u - f(x) = 0` with `u = g` on `frontier Ω` (and `uLow ≤ u ≤ uHigh`
on `closure Ω`). -/
theorem existsUnique_dirichlet_solution_of_proper {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {G : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) → ℝ}
    (hG_cont : Continuous (Function.uncurry G))
    (hG_ell : TauCeti.PDE.IsDegenerateElliptic (fun (_ : EuclideanSpace ℝ ι) (_ : ℝ) p X ↦ G p X))
    {γ : ℝ} (hγ : 0 < γ)
    {f g uLow uHigh : EuclideanSpace ℝ ι → ℝ} (hf : ContinuousOn f Ω)
    (huLow_cont : ContinuousOn uLow (closure Ω)) (huHigh_cont : ContinuousOn uHigh (closure Ω))
    (horder : ∀ x ∈ closure Ω, uLow x ≤ uHigh x)
    (hbdry_low : ∀ x ∈ frontier Ω, uLow x = g x)
    (hbdry_high : ∀ x ∈ frontier Ω, uHigh x = g x)
    (huLow_sub : IsSubsolutionOn Ω (fun x r p X ↦ G p X + γ * r - f x) uLow)
    (huHigh_sup : IsSupersolutionOn Ω (fun x r p X ↦ G p X + γ * r - f x) uHigh) :
    ∃ u : EuclideanSpace ℝ ι → ℝ,
      ContinuousOn u (closure Ω) ∧
      IsSolutionOn Ω (fun x r p X ↦ G p X + γ * r - f x) u ∧
      (∀ x ∈ frontier Ω, u x = g x) ∧
      (∀ x ∈ closure Ω, uLow x ≤ u x ∧ u x ≤ uHigh x) ∧
      ∀ v : EuclideanSpace ℝ ι → ℝ,
        ContinuousOn v (closure Ω) →
        IsSolutionOn Ω (fun x r p X ↦ G p X + γ * r - f x) v →
        (∀ x ∈ frontier Ω, v x = g x) →
        EqOn v u (closure Ω) := by
  let F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) → ℝ :=
    fun x r p X ↦ G p X + γ * r - f x
  let W : EuclideanSpace ℝ ι → ℝ := perronSup Ω F uLow uHigh
  let WStar : EuclideanSpace ℝ ι → ℝ := uscEnvelope (closure Ω) W
  let WSub : EuclideanSpace ℝ ι → ℝ := lscEnvelope (closure Ω) W
  have hF_cont := continuousOn_proper_op_perron hG_cont γ hf
  have hF_ell : TauCeti.PDE.IsDegenerateElliptic F := by
    rw [TauCeti.PDE.isDegenerateElliptic_iff] at hG_ell ⊢
    intro x r p X Y hX hY hle
    exact sub_le_sub_right (add_le_add_left (hG_ell x 0 p X Y hX hY hle) (γ * r)) (f x)
  obtain ⟨h_bounds, h_bdry_env, hWStar_sub, hWSub_sup⟩ :=
    perron_bump_isSubsolution_and_isSupersolution hΩ_open hF_cont hF_ell
      huLow_cont huHigh_cont horder
      (fun x hx ↦ (hbdry_low x hx).trans (hbdry_high x hx).symm)
      huLow_sub huHigh_sup
  have hW_locBdd : IsLocallyBoundedOn W (closure Ω) :=
    isLocallyBoundedOn_between_cont huLow_cont huHigh_cont fun x hx ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := h_bounds x hx
      exact ⟨h1.trans h2, h3.trans h4⟩
  have hWStar_le_WSub : ∀ x ∈ closure Ω, WStar x ≤ WSub x :=
    comparison_of_proper_elliptic hΩ_open hΩ_bdd hG_cont hG_ell hγ hf
      (upperSemicontinuousOn_uscEnvelope hW_locBdd)
      (lowerSemicontinuousOn_lscEnvelope hW_locBdd)
      hWStar_sub hWSub_sup fun x hx ↦ by
        obtain ⟨h1, h2⟩ := h_bdry_env x hx; linarith
  have hWSub_eq : EqOn WSub W (closure Ω) := fun x hx ↦ by
    obtain ⟨_, h2, h3, _⟩ := h_bounds x hx
    exact le_antisymm h2 (h3.trans (hWStar_le_WSub x hx))
  have hWStar_eq : EqOn WStar W (closure Ω) := fun x hx ↦ by
    obtain ⟨_, h2, h3, _⟩ := h_bounds x hx
    exact le_antisymm ((hWStar_le_WSub x hx).trans h2) h3
  have hW_cont : ContinuousOn W (closure Ω) := by
    intro x hx
    have h1 : LowerSemicontinuousOn W (closure Ω) := fun z hz c hc ↦ by
      change c < W z at hc; rw [← hWSub_eq hz] at hc
      filter_upwards [lowerSemicontinuousOn_lscEnvelope hW_locBdd z hz c hc,
        self_mem_nhdsWithin] with y hy hycl
      change c < W y; rwa [← hWSub_eq hycl]
    have h2 : UpperSemicontinuousOn W (closure Ω) := fun z hz c hc ↦ by
      change W z < c at hc; rw [← hWStar_eq hz] at hc
      filter_upwards [upperSemicontinuousOn_uscEnvelope hW_locBdd z hz c hc,
        self_mem_nhdsWithin] with y hy hycl
      change W y < c; rwa [← hWStar_eq hycl]
    exact continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.mpr ⟨h1 x hx, h2 x hx⟩
  have hW_sol : IsSolutionOn Ω F W :=
    ⟨hWStar_sub.congr (fun _ _ _ _ _ ↦ rfl) (fun _ hx ↦ hWStar_eq (subset_closure hx)),
     hWSub_sup.congr (fun _ _ _ _ _ ↦ rfl) (fun _ hx ↦ hWSub_eq (subset_closure hx))⟩
  have hW_bdry : ∀ x ∈ frontier Ω, W x = g x := fun x hx ↦ by
    have hbd : WStar x = uLow x := (h_bdry_env x hx).1
    rw [← hWStar_eq (frontier_subset_closure hx), hbd, hbdry_low x hx]
  have hW_order : ∀ x ∈ closure Ω, uLow x ≤ W x ∧ W x ≤ uHigh x := fun x hx ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := h_bounds x hx
    exact ⟨h1.trans h2, h3.trans h4⟩
  refine ⟨W, hW_cont, hW_sol, hW_bdry, hW_order, fun v hv_cont hv_sol hv_bdry x hx ↦ ?_⟩
  refine le_antisymm ?_ ?_
  · exact comparison_of_proper_elliptic hΩ_open hΩ_bdd hG_cont hG_ell hγ hf
      hv_cont.upperSemicontinuousOn hW_cont.lowerSemicontinuousOn hv_sol.1 hW_sol.2
      (fun y hy ↦ by rw [hv_bdry y hy, hW_bdry y hy]) x hx
  · exact comparison_of_proper_elliptic hΩ_open hΩ_bdd hG_cont hG_ell hγ hf
      hW_cont.upperSemicontinuousOn hv_cont.lowerSemicontinuousOn hW_sol.1 hv_sol.2
      (fun y hy ↦ by rw [hv_bdry y hy, hW_bdry y hy]) x hx

end ProperDirichlet

/-! ### Section 4: Non-Vacuity Witness on the Unit Ball in `ℝ²` -/

section NonVacuityWitness

/-- **Concrete non-vacuity witness**: on the unit ball
`Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`, the proper degenerate elliptic equation
`-trace(D² u) + u = 0` with zero Dirichlet boundary condition admits a unique continuous
viscosity solution `u`, which vanishes identically on the closed unit ball. -/
theorem existsUnique_dirichlet_solution_ball_fin2 :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContinuousOn u (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      IsSolutionOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun _ r _ X ↦ -TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 2)) X + 1 * r - 0) u ∧
      (∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), u x = 0) ∧
      EqOn u 0 (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let Ω : Set E2 := Metric.ball 0 1
  let G : E2 → (E2 →L[ℝ] E2) → ℝ := fun _ X ↦ -TauCeti.traceCLM ℝ E2 X
  have hG_cont : Continuous (Function.uncurry G) :=
    (TauCeti.traceCLM ℝ E2).continuous.comp continuous_snd |>.neg
  have hG_ell : TauCeti.PDE.IsDegenerateElliptic (fun (_ : E2) (_ : ℝ) p X ↦ G p X) := by
    rw [TauCeti.PDE.isDegenerateElliptic_iff]
    intro _ _ _ X Y _ _ hle
    dsimp [G]; refine neg_le_neg ?_
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [TauCeti.traceCLM_apply, TauCeti.traceCLM_apply,
      LinearMap.trace_eq_matrix_trace ℝ b.toBasis, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      ContinuousLinearMap.coe_coe]
    change (b.repr (X (b i))) i ≤ (b.repr (Y (b i))) i
    rw [b.repr_apply_apply, b.repr_apply_apply, ← real_inner_comm (b i) (X (b i)),
      ← real_inner_comm (b i) (Y (b i))]
    exact hle (b i)
  have h0_c2 : ContDiffOn ℝ 2 (0 : E2 → ℝ) Ω := contDiffOn_const
  have h0_eq : ∀ x ∈ Ω,
      G (∇ (0 : E2 → ℝ) x) (TauCeti.hessianOperator (0 : E2 → ℝ) x) + 1 * (0 : E2 → ℝ) x - 0 = 0 :=
    fun x _ ↦ by
      have hhess : TauCeti.hessianOperator (0 : E2 → ℝ) x = 0 := by
        rw [← TauCeti.fderiv_gradient]
        have hg : ∇ (0 : E2 → ℝ) = 0 := funext fun _ ↦ by simp [gradient]
        rw [hg, fderiv_zero]; rfl
      dsimp [G]; rw [hhess, map_zero]; ring
  have h0_sub : IsSubsolutionOn Ω (fun x r p X ↦ G p X + 1 * r - 0) 0 :=
    (isSubsolutionOn_iff_classical Metric.isOpen_ball h0_c2 (by
      rw [TauCeti.PDE.isDegenerateElliptic_iff] at hG_ell ⊢
      intro x r p X Y hX hY hle
      exact sub_le_sub_right (add_le_add_left (hG_ell x 0 p X Y hX hY hle) (1 * r)) 0)).mpr
      fun x hx ↦ (h0_eq x hx).le
  have h0_sup : IsSupersolutionOn Ω (fun x r p X ↦ G p X + 1 * r - 0) 0 :=
    (isSupersolutionOn_iff_classical Metric.isOpen_ball h0_c2 (by
      rw [TauCeti.PDE.isDegenerateElliptic_iff] at hG_ell ⊢
      intro x r p X Y hX hY hle
      exact sub_le_sub_right (add_le_add_left (hG_ell x 0 p X Y hX hY hle) (1 * r)) 0)).mpr
      fun x hx ↦ (h0_eq x hx).ge
  obtain ⟨u, hu_cont, hu_sol, hu_bdry, hu_ord, _⟩ :=
    existsUnique_dirichlet_solution_of_proper Metric.isOpen_ball Metric.isBounded_ball
      hG_cont hG_ell zero_lt_one continuousOn_const continuousOn_const continuousOn_const
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h0_sub h0_sup
  exact ⟨u, hu_cont, hu_sol, hu_bdry, fun x hx ↦ le_antisymm (hu_ord x hx).2 (hu_ord x hx).1⟩

end NonVacuityWitness

end Viscosity
