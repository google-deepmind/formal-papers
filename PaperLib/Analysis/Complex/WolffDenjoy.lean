/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Analysis.Complex.HyperbolicDomain
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Denjoy–Wolff Iteration, Wolff's Lemma, and Cowen's Classification

Builds on `PaperLib.Analysis.Complex.AngularDerivative` and
`PaperLib.Analysis.Complex.HyperbolicDomain` to develop:
1. Elliptic–non-elliptic Denjoy–Wolff dichotomy and Schwarz contraction at interior fixed points.
2. Horocycles, tangent open discs, and Wolff's lemma on `Metric.ball (0 : ℂ) 1` and `ℍ`.
3. Intrinsic hyperbolic-step criterion for angular derivative `δ < 1`.
4. Absorbing domains, fundamental sets, (under standard Lean axioms) Cowen type uniqueness & iterate
   invariance, and
   explicit rational witnesses for all four dynamical types.

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology
open scoped ComplexConjugate ENNReal UpperHalfPlane

namespace Complex

private lemma iterate_injOn {f : ℂ → ℂ} {s : Set ℂ} (hm : MapsTo f s s) (hi : InjOn f s) :
    ∀ n : ℕ, InjOn (f^[n]) s
  | 0 => injOn_id s
  | n + 1 => fun _ h₁ _ h₂ eq ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at eq
      exact iterate_injOn hm hi n h₁ h₂ (hi (hm.iterate n h₁) (hm.iterate n h₂) eq)

private lemma iterate_diffOn {f : ℂ → ℂ} {s : Set ℂ} (hf : DifferentiableOn ℂ f s)
    (hm : MapsTo f s s) : ∀ n : ℕ, DifferentiableOn ℂ (f^[n]) s
  | 0 => differentiableOn_id
  | n + 1 => by rw [Function.iterate_succ']; exact hf.comp (iterate_diffOn hf hm n) (hm.iterate n)

private lemma iterate_semiconjOn {f T ψ : ℂ → ℂ} {U : Set ℂ} (hm : MapsTo f U U)
    (hs : ∀ z ∈ U, ψ (f z) = T (ψ z)) : ∀ n : ℕ, ∀ z ∈ U, ψ (f^[n] z) = T^[n] (ψ z)
  | 0, _, _ => rfl
  | n + 1, z, hz => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hs _ (hm.iterate n hz),
        iterate_semiconjOn hm hs n z hz]

private lemma re_add_div_sub_eq_horo {u z : ℂ} (hu : ‖u‖ = 1) :
    ((u + z) / (u - z)).re = (1 - ‖z‖ ^ 2) / ‖u - z‖ ^ 2 := by
  rw [div_re, normSq_eq_norm_sq, ← add_div]; congr 1
  have hu2 := Complex.normSq_apply u; rw [Complex.normSq_eq_norm_sq, hu] at hu2
  have hz2 := Complex.normSq_apply z; rw [Complex.normSq_eq_norm_sq] at hz2
  simp only [add_re, add_im, sub_re, sub_im]; nlinarith

private lemma iterate_add_const (s : ℂ) :
    ∀ m : ℕ, ∀ w : ℂ, (fun u : ℂ ↦ u + s)^[m] w = w + (m : ℂ) * s
  | 0, _ => by simp
  | m + 1, w => by rw [Function.iterate_succ_apply', iterate_add_const s m w]; push_cast; ring

private lemma not_isOpen_singleton_complex (c : ℂ) : ¬ IsOpen ({c} : Set ℂ) := fun ho ↦ by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho c (mem_singleton c)
  have hm : c + ((r / 2 : ℝ) : ℂ) ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination mem_singleton_iff.mp (hsub hm)
  have : r / 2 = 0 := by exact_mod_cast h0
  linarith

/-! ### Section 1: Elliptic–Non-Elliptic Denjoy–Wolff Dichotomy & Schwarz Contraction -/

section Dichotomy

/-- **Denjoy–Wolff Theorem** for holomorphic self-maps of `ball 0 1` that are not elliptic
automorphisms (in particular, not the identity on `ball 0 1`). -/
theorem denjoy_wolff_of_not_eqOn_id {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hnot : ¬ IsEllipticAut g) :
    ∃! p ∈ closedBall (0 : ℂ) 1,
      TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ p) atTop (ball 0 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ g^[n] z) atTop (𝓝 p) := by
  obtain ⟨p, ⟨hp_cl, hconv, _, _⟩, _⟩ := denjoy_wolff hg hmaps hnot
  refine ⟨p, ⟨hp_cl, hconv, fun _ hz ↦ hconv.tendsto_at hz⟩, fun p' ⟨_, hconv', _⟩ ↦ ?_⟩
  exact tendsto_nhds_unique (hconv'.tendsto_at (mem_ball_self one_pos))
    (hconv.tendsto_at (mem_ball_self one_pos))

/-- **Elliptic–non-elliptic dichotomy** for non-elliptic-automorphism self-maps of `ball 0 1`. -/
theorem exists_fixedPt_or_denjoy_wolff_sphere {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hnot : ¬ IsEllipticAut g) :
    (∃ z₀ ∈ ball (0 : ℂ) 1, g z₀ = z₀ ∧ ‖deriv g z₀‖ < 1 ∧
      TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ z₀) atTop (ball 0 1)) ∨
    ((∀ z ∈ ball (0 : ℂ) 1, g z ≠ z) ∧
      ∃! p ∈ sphere (0 : ℂ) 1,
        TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ p) atTop (ball 0 1) ∧
        HasNontangentialLimit g p p ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ HasAngularDerivAt g p p (δ : ℂ)) := by
  obtain ⟨p, ⟨hp_cl, hconv, hin, hbd⟩, _⟩ := denjoy_wolff hg hmaps hnot
  by_cases hfix : ∃ z₀ ∈ ball (0 : ℂ) 1, g z₀ = z₀
  · obtain ⟨z₀, hz₀, hgz₀⟩ := hfix
    have hp_eq : p = z₀ := tendsto_nhds_unique (hconv.tendsto_at hz₀)
      (tendsto_const_nhds.congr fun n ↦ (Function.IsFixedPt.iterate hgz₀ n).symm)
    subst hp_eq; obtain ⟨hgz₀', hd⟩ := hin hz₀; exact Or.inl ⟨p, hz₀, hgz₀', hd, hconv⟩
  · push Not at hfix
    have hp_sph : p ∈ sphere (0 : ℂ) 1 := by
      rcases (mem_closedBall_zero_iff.mp hp_cl).lt_or_eq with hlt | heq
      · exact (hfix p (mem_ball_zero_iff.mpr hlt) (hin (mem_ball_zero_iff.mpr hlt)).1).elim
      · exact mem_sphere_zero_iff_norm.mpr heq
    obtain ⟨hnt, δ, hδ0, hδ1, hang⟩ := hbd hp_sph
    refine Or.inr ⟨hfix, p, ⟨hp_sph, hconv, hnt, δ, hδ0, hδ1, hang⟩, fun p' ⟨_, hconv', _⟩ ↦ ?_⟩
    exact tendsto_nhds_unique (hconv'.tendsto_at (mem_ball_self one_pos))
      (hconv.tendsto_at (mem_ball_self one_pos))

/-- **Generalized Schwarz Lemma at an interior fixed point**. -/
theorem pseudoHyperbolicExpr_map_le_of_fixedPt {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hgz₀ : g z₀ = z₀) (hnot : ¬ IsEllipticAut g)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    TauCeti.pseudoHyperbolicExpr (g z) z₀ ≤
      TauCeti.pseudoHyperbolicExpr z z₀ *
        (TauCeti.pseudoHyperbolicExpr z z₀ + ‖deriv g z₀‖) /
        (1 + TauCeti.pseudoHyperbolicExpr z z₀ * ‖deriv g z₀‖) := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hderiv_lt : ‖deriv g z₀‖ < 1 := by
    have h1 := TauCeti.norm_deriv_div_one_sub_norm_sq_le hg hmaps hz₀
    rw [hgz₀, div_le_div_iff_of_pos_right (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz₀_lt)] at h1
    exact h1.lt_of_ne fun heq ↦
      hnot ((isEllipticAut_iff_exists_fixedPt_norm_deriv_eq_one hg hmaps).mpr ⟨z₀, hz₀, hgz₀, heq⟩)
  obtain ⟨hψd, hψm, hψ0⟩ :=
    TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate hg hmaps hz₀_lt
  have hhp : (1 : ℂ) - starRingEnd ℂ (g z₀) * g z₀ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp (hmaps hz₀)).le (mem_ball_zero_iff.mp (hmaps hz₀))
  have hψ_deriv : HasDerivAt (TauCeti.schwarzPickConjugate g z₀) (deriv g z₀) 0 := by
    have h := TauCeti.hasDerivAt_schwarzPickConjugate_zero hhp
      (hg.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt
    rwa [hgz₀, mul_div_cancel_right₀ _ (by rwa [← hgz₀])] at h
  have hnotrot : ∀ c : ℂ, ‖c‖ = 1 →
      ¬ EqOn (TauCeti.schwarzPickConjugate g z₀) (fun w ↦ c * w) (ball 0 1) := fun c hc heq ↦ by
    have hd : HasDerivAt (TauCeti.schwarzPickConjugate g z₀) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul c).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) heq)
    rw [← hd.deriv, hψ_deriv.deriv] at hc; linarith
  have hbound := norm_le_mul_div_of_mapsTo_ball_zero hψd hψm hψ0 hnotrot
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz₀_lt hz)
  have hψ_val : TauCeti.schwarzPickConjugate g z₀ ((z - z₀) / (1 - starRingEnd ℂ z₀ * z)) =
      (g z - z₀) / (1 - starRingEnd ℂ z₀ * g z) := by
    simpa [hgz₀] using TauCeti.schwarzPickConjugate_apply_unitDiscMoebiusFormula (f := g)
      hz₀_lt (mem_ball_zero_iff.mp hz)
  rw [show TauCeti.schwarzPickConjugate g z₀ ((z - z₀) / (1 - starRingEnd ℂ z₀ * z)) =
      (g z - z₀) / (1 - starRingEnd ℂ z₀ * g z) from hψ_val,
    show deriv (TauCeti.schwarzPickConjugate g z₀) 0 = deriv g z₀ from hψ_deriv.deriv] at hbound
  simpa [TauCeti.pseudoHyperbolicExpr_def] using hbound

/-- **Strict hyperbolic contraction at an interior fixed point**. -/
theorem domainHyperbolicDist_map_lt_of_fixedPt {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hgz₀ : g z₀ = z₀) (hnot : ¬ IsEllipticAut g)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hne : z ≠ z₀) :
    domainHyperbolicDist (ball 0 1) (g z) z₀ < domainHyperbolicDist (ball 0 1) z z₀ := by
  have hderiv_lt : ‖deriv g z₀‖ < 1 := by
    have h1 := TauCeti.norm_deriv_div_one_sub_norm_sq_le hg hmaps hz₀
    rw [hgz₀, div_le_div_iff_of_pos_right
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz₀))] at h1
    exact h1.lt_of_ne fun heq ↦
      hnot ((isEllipticAut_iff_exists_fixedPt_norm_deriv_eq_one hg hmaps).mpr ⟨z₀, hz₀, hgz₀, heq⟩)
  have hbd := pseudoHyperbolicExpr_map_le_of_fixedPt hg hmaps hz₀ hgz₀ hnot hz
  set p : ℝ := TauCeti.pseudoHyperbolicExpr z z₀
  have hp_pos : 0 < p := (TauCeti.pseudoHyperbolicExpr_nonneg z z₀).lt_of_ne' fun h0 ↦
    hne ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball hz hz₀).mp h0)
  have hp_lt : p < 1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz hz₀
  have hfrac_lt : (p + ‖deriv g z₀‖) / (1 + p * ‖deriv g z₀‖) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [norm_nonneg (deriv g z₀)]
  have hstrict : TauCeti.pseudoHyperbolicExpr (g z) z₀ < p := hbd.trans_lt (by
    rw [mul_div_assoc]; exact (mul_lt_mul_of_pos_left hfrac_lt hp_pos).trans_eq (mul_one p))
  rw [domainHyperbolicDist_ball_zero_one (hmaps hz) hz₀, domainHyperbolicDist_ball_zero_one hz hz₀]
  refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos two_pos (by
    rw [TauCeti.hyperbolicDist_def]; exact Real.artanh_pos ⟨hp_pos, hp_lt⟩))).mpr ?_
  rw [TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def]
  gcongr
  exact Real.artanh_lt_artanh (by linarith [TauCeti.pseudoHyperbolicExpr_nonneg (g z) z₀])
    hp_lt hstrict

/-- Every holomorphic self-map `g` of `ball 0 1` fixing `z₀ ∈ ball 0 1` leaves every hyperbolic
ball `domainHyperbolicBall (ball 0 1) z₀ r` forward-invariant. -/
theorem mapsTo_domainHyperbolicBall_of_fixedPt {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hgz₀ : g z₀ = z₀) (r : ℝ) :
    MapsTo g (domainHyperbolicBall (ball 0 1) z₀ r) (domainHyperbolicBall (ball 0 1) z₀ r) := by
  intro z hz; rw [mem_domainHyperbolicBall_iff] at hz ⊢
  refine ⟨hmaps hz.1, lt_of_le_of_lt ?_ hz.2⟩
  have hle := TauCeti.hyperbolicDist_map_le hg hmaps hz.1 hz₀
  rw [hgz₀] at hle
  rw [domainHyperbolicDist_comm (ball 0 1) z₀ (g z), domainHyperbolicDist_comm (ball 0 1) z₀ z,
    domainHyperbolicDist_ball_zero_one (hmaps hz.1) hz₀,
    domainHyperbolicDist_ball_zero_one hz.1 hz₀]
  gcongr

/-- Every holomorphic self-map `g` of `ball 0 1` fixing `0` leaves `ball 0 r` (`r ≤ 1`)
forward-invariant. -/
theorem mapsTo_ball_of_map_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    (hg0 : g 0 = 0) {r : ℝ} (hr1 : r ≤ 1) :
    MapsTo g (ball (0 : ℂ) r) (ball (0 : ℂ) r) := fun _ hz ↦ by
  rw [mem_ball_zero_iff] at hz ⊢
  exact (Complex.norm_le_norm_of_mapsTo_ball hg (fun _ hw ↦ ball_subset_closedBall (hmaps hw)) hg0
    (hz.trans_le hr1)).trans_lt hz

end Dichotomy

/-! ### Section 2: Horocycles, Tangent Open Discs, and Wolff's Lemma -/

section WolffLemma

/-- The open **horocycle region** tangent to `sphere 0 1` at `p` of parameter `R`. -/
def horocycleRegion (p : ℂ) (R : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | ‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2) < R}

theorem horocycleRegion_def (p : ℂ) (R : ℝ) :
    horocycleRegion p R = {z ∈ ball (0 : ℂ) 1 | ‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2) < R} := by rfl

@[simp, grind =]
theorem mem_horocycleRegion_iff {p z : ℂ} {R : ℝ} :
    z ∈ horocycleRegion p R ↔ z ∈ ball (0 : ℂ) 1 ∧ ‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2) < R := Iff.rfl

theorem horocycleRegion_subset_ball (p : ℂ) (R : ℝ) : horocycleRegion p R ⊆ ball (0 : ℂ) 1 :=
  fun _ hz ↦ hz.1

theorem horocycleRegion_mono (p : ℂ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    horocycleRegion p R₁ ⊆ horocycleRegion p R₂ := fun _ hz ↦ ⟨hz.1, hz.2.trans_le hR⟩

private lemma norm_sub_sq_tangent {p z : ℂ} (hp : ‖p‖ = 1) (r : ℝ) :
    ‖z - ((1 - r : ℝ) : ℂ) * p‖ ^ 2 - r ^ 2 = (1 - r) * ‖p - z‖ ^ 2 - r * (1 - ‖z‖ ^ 2) := by
  have hp2 : p.re ^ 2 + p.im ^ 2 = 1 := by
    have := Complex.normSq_apply p; rw [Complex.normSq_eq_norm_sq, hp, one_pow] at this; nlinarith
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re,
    ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (r ^ 2 - r) * hp2

/-- For `‖p‖ = 1` and `r ∈ (0, 1)`, `ball ((1 - r) * p) r = horocycleRegion p (r / (1 - r))`. -/
theorem ball_tangent_eq_horocycleRegion {p : ℂ} (hp : ‖p‖ = 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    ball (((1 - r : ℝ) : ℂ) * p) r = horocycleRegion p (r / (1 - r)) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  ext z; rw [mem_ball_iff_norm, mem_horocycleRegion_iff]
  constructor
  · intro hz
    have hnorm : ‖z‖ < 1 := by
      have ht := norm_add_le (z - ((1 - r : ℝ) : ℂ) * p) (((1 - r : ℝ) : ℂ) * p)
      have hc : ‖((1 - r : ℝ) : ℂ) * p‖ = 1 - r := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg h1r.le, hp, mul_one]
      rw [sub_add_cancel] at ht; linarith
    have h1z := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hnorm
    have hsq : ‖z - ((1 - r : ℝ) : ℂ) * p‖ ^ 2 - r ^ 2 < 0 := by
      nlinarith [(sq_lt_sq₀ (norm_nonneg _) hr0.le).mpr hz]
    rw [norm_sub_sq_tangent hp r] at hsq
    exact ⟨mem_ball_zero_iff.mpr hnorm, (div_lt_div_iff₀ h1z h1r).mpr (by linarith)⟩
  · rintro ⟨hz_ball, hlt⟩
    have h1z := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz_ball)
    rw [div_lt_div_iff₀ h1z h1r] at hlt
    exact (sq_lt_sq₀ (norm_nonneg _) hr0.le).mp (by linarith [norm_sub_sq_tangent hp r (z := z)])

/-- Euclidean center of a disc inside `ball 0 1` tangent to `sphere 0 1` at `p`. -/
theorem eq_one_sub_mul_of_dist_eq_of_norm_add_eq {p c : ℂ} (hp : ‖p‖ = 1) {r : ℝ}
    (hdist : dist c p = r) (hadd : ‖c‖ + r = 1) : c = ((1 - r : ℝ) : ℂ) * p := by
  have hc_norm : ‖c‖ = 1 - r := by linarith
  have hpc : ‖p - c‖ = r := by simpa [dist_eq_norm, norm_sub_rev] using hdist
  have hdiff : ‖c - ((1 - r : ℝ) : ℂ) * p‖ ^ 2 = 0 := by
    have hp2 : p.re * p.re + p.im * p.im = 1 := by
      have h := congrArg (· ^ 2) hp
      rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at h; exact h
    have hc2 : c.re * c.re + c.im * c.im = (1 - r) ^ 2 := by
      have h := congrArg (· ^ 2) hc_norm
      rw [Complex.sq_norm, Complex.normSq_apply] at h; exact h
    have hpc2 : (p.re - c.re) * (p.re - c.re) + (p.im - c.im) * (p.im - c.im) = r ^ 2 := by
      have h := congrArg (· ^ 2) hpc
      rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im] at h; exact h
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re,
      ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination r * hc2 + (1 - r) * hpc2 - r * (1 - r) * hp2
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))

/-- Identification of tangent open discs `ball c r` with `horocycleRegion p (r / (1 - r))`. -/
theorem ball_eq_horocycleRegion_of_tangent {p c : ℂ} (hp : ‖p‖ = 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hdist : dist c p = r) (hadd : ‖c‖ + r = 1) :
    ball c r = horocycleRegion p (r / (1 - r)) := by
  rw [eq_one_sub_mul_of_dist_eq_of_norm_add_eq hp hdist hadd]
  exact ball_tangent_eq_horocycleRegion hp hr0 hr1

/-- Equivalence between `horocycleRegion p R` and the Cayley half-plane (`R > 0`). -/
theorem mem_horocycleRegion_iff_re_cayley_gt {p z : ℂ} (hp : ‖p‖ = 1) {R : ℝ} (hR : 0 < R) :
    z ∈ horocycleRegion p R ↔ z ∈ ball (0 : ℂ) 1 ∧ R⁻¹ < ((p + z) / (p - z)).re := by
  rw [mem_horocycleRegion_iff]; refine and_congr_right fun hz ↦ ?_
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz_lt
  have hpz : 0 < ‖p - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
    hz_lt.ne (by rw [← sub_eq_zero.mp h0, hp]))
  rw [re_add_div_sub_eq_horo hp, lt_div_iff₀ hpz, div_lt_iff₀ h1z, inv_mul_lt_iff₀ hR]

/-- Equivalence between tangent open discs `ball c r` and Cayley half-planes. -/
theorem mem_ball_tangent_iff_re_cayley_gt {p c z : ℂ} (hp : ‖p‖ = 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hdist : dist c p = r) (hadd : ‖c‖ + r = 1) :
    z ∈ ball c r ↔ z ∈ ball (0 : ℂ) 1 ∧ (1 - r) / r < ((p + z) / (p - z)).re := by
  rw [ball_eq_horocycleRegion_of_tangent hp hr0 hr1 hdist hadd,
    mem_horocycleRegion_iff_re_cayley_gt hp (div_pos hr0 (sub_pos.mpr hr1)), inv_div]

/-- Positive witness for `Complex.horocycleRegion`. -/
theorem one_sub_mul_mem_horocycleRegion {p : ℂ} (hp : ‖p‖ = 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    ((1 - r : ℝ) : ℂ) * p ∈ horocycleRegion p (r / (1 - r)) := by
  rw [← ball_tangent_eq_horocycleRegion hp hr0 hr1]; exact mem_ball_self hr0

/-- Negative witness for `Complex.horocycleRegion`. -/
theorem zero_notMem_horocycleRegion_one_half : (0 : ℂ) ∉ horocycleRegion 1 (1 / 2) := by
  simp [mem_horocycleRegion_iff]; norm_num

private lemma hasAngularDerivAt_denjoyWolff_of_tendsto_sphere {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hconv : TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ p) atTop (ball 0 1)) :
    HasNontangentialLimit g p p ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ HasAngularDerivAt g p p (δ : ℂ) := by
  have hnofix : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ z := fun z hz hgz ↦ by
    have hpeq : p = z := tendsto_nhds_unique (hconv.tendsto_at hz)
      (tendsto_const_nhds.congr fun n ↦ (Function.IsFixedPt.iterate hgz n).symm)
    exact (mem_ball_zero_iff.mp hz).ne (by rw [← hpeq, mem_sphere_zero_iff_norm.mp hp])
  have hnot : ¬ IsEllipticAut g := fun hell ↦ by
    obtain ⟨_, _, z₀, hz₀, hgz₀⟩ := isEllipticAut_iff.mp hell; exact hnofix z₀ hz₀ hgz₀
  obtain ⟨w, ⟨_, hconv', _, hbd⟩, _⟩ := denjoy_wolff hg hmaps hnot
  have hpw : w = p := tendsto_nhds_unique (hconv'.tendsto_at (mem_ball_self one_pos))
    (hconv.tendsto_at (mem_ball_self one_pos))
  subst hpw; exact hbd hp

/-- **Wolff's Lemma (Horocycle Form)**: a holomorphic self-map `g` of `ball 0 1` with Denjoy–Wolff
point `p ∈ sphere 0 1` leaves every horocycle `horocycleRegion p R` forward-invariant. -/
theorem wolff_lemma {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hconv : TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ p) atTop (ball 0 1)) :
    (∀ z ∈ ball (0 : ℂ) 1,
      ‖p - g z‖ ^ 2 / (1 - ‖g z‖ ^ 2) ≤ ‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) ∧
    (∀ R : ℝ, MapsTo g (horocycleRegion p R) (horocycleRegion p R)) ∧
    HasNontangentialLimit g p p := by
  obtain ⟨hnt, δ, hδ0, hδ1, hang⟩ :=
    hasAngularDerivAt_denjoyWolff_of_tendsto_sphere hg hmaps hp hconv
  have hjulia := julia_lemma_of_hasAngularDerivAt hg hmaps hang
  have hle : ∀ z ∈ ball (0 : ℂ) 1,
      ‖p - g z‖ ^ 2 / (1 - ‖g z‖ ^ 2) ≤ ‖p - z‖ ^ 2 / (1 - ‖z‖ ^ 2) := fun z hz ↦ by
    have hj := hjulia z hz
    rw [show ‖(δ : ℂ)‖ = δ by simp [Real.norm_of_nonneg hδ0.le]] at hj
    exact hj.trans (mul_le_of_le_one_left (div_nonneg (sq_nonneg _)
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)).le) hδ1)
  exact ⟨hle, fun R z hz ↦ ⟨hmaps hz.1, (hle z hz.1).trans_lt hz.2⟩, hnt⟩

/-- **Wolff's Lemma (Euclidean Tangent-Disc Form)**: every open disc `ball c r ⊆ ball 0 1`
tangent to `sphere 0 1` at the Denjoy–Wolff point `p` is forward-invariant under `g`. -/
theorem wolff_lemma_ball {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {p c : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hconv : TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ p) atTop (ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hdist : dist c p = r) (hadd : ‖c‖ + r = 1) :
    MapsTo g (ball c r) (ball c r) := by
  rw [ball_eq_horocycleRegion_of_tangent (mem_sphere_zero_iff_norm.mp hp) hr0 hr1 hdist hadd]
  exact (wolff_lemma hg hmaps hp hconv).2.1 (r / (1 - r))

private lemma cayley_re_eq_im_uhp {z : ℂ} :
    ((1 + z) / (1 - z)).re = (I * (1 + z) / (1 - z)).im := by
  rw [show I * (1 + z) / (1 - z) = I * ((1 + z) / (1 - z)) by ring]; simp

private lemma differentiableOn_ballToUhp :
    DifferentiableOn ℂ (fun z : ℂ ↦ I * (1 + z) / (1 - z)) (ball (0 : ℂ) 1) := fun z hz ↦
  (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub fun h ↦ by simp [h] at hz).differentiableAt
    |>.differentiableWithinAt

private lemma differentiableOn_uhpToBall :
    DifferentiableOn ℂ (fun w : ℂ ↦ (w - I) / (w + I)) {w : ℂ | 0 < w.im} :=
  TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hw : 0 < _) ↦ hw.le

/-- **Upper Half-Plane Wolff's Lemma (Imaginary-Part Monotonicity)**: if `h : ℂ → ℂ` is
holomorphic on `{w | 0 < w.im}` into `{w | 0 < w.im}` with `h^[n] w → cobounded ℂ`, then
`w.im ≤ (h w).im`. -/
theorem uhp_im_le_of_tendsto_cobounded {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {w : ℂ | 0 < w.im})
    (hmaps : MapsTo h {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hinf : ∀ w ∈ {w : ℂ | 0 < w.im}, Tendsto (fun n ↦ h^[n] w) atTop (cobounded ℂ))
    {w : ℂ} (hw : 0 < w.im) : w.im ≤ (h w).im := by
  let c : ℂ → ℂ := fun ζ ↦ (ζ - I) / (ζ + I)
  let cinv : ℂ → ℂ := fun z ↦ I * (1 + z) / (1 - z)
  let g : ℂ → ℂ := c ∘ h ∘ cinv
  have hc_maps := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
  have hcinv_maps := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    differentiableOn_uhpToBall.comp (hh.comp differentiableOn_ballToUhp hcinv_maps)
      (hmaps.comp hcinv_maps)
  have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := hc_maps.comp (hmaps.comp hcinv_maps)
  have h_cinv_c : ∀ ζ : ℂ, 0 < ζ.im → cinv (c ζ) = ζ := fun ζ hζ ↦
    TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub (TauCeti.add_I_ne_zero_of_im_nonneg hζ.le)
  have hg_nofix : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ z := fun z hz hgz ↦ by
    have hfix_w : h (cinv z) = cinv z := by
      have h1 := congrArg cinv hgz; dsimp only [g, Function.comp_apply] at h1
      rwa [h_cinv_c _ (hmaps (hcinv_maps hz))] at h1
    have ht := (hinf (cinv z) (hcinv_maps hz)).congr (Function.IsFixedPt.iterate hfix_w)
    exact absurd (ht (isBounded_def.mp (isBounded_singleton (x := cinv z)))) (by simp)
  have hg_not_ell : ¬ IsEllipticAut g := fun hell ↦ by
    obtain ⟨_, _, z₀, hz₀, hgz₀⟩ := isEllipticAut_iff.mp hell; exact hg_nofix z₀ hz₀ hgz₀
  obtain ⟨p, ⟨_, hconv, _, _⟩, _⟩ := denjoy_wolff hg_diff hg_maps hg_not_ell
  have hg_it : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, g^[n] z = c (h^[n] (cinv z)) := fun n ↦ by
    induction n with
    | zero =>
      intro z hz; have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hz
      dsimp only [c, cinv, Function.iterate_zero, id_eq]; field_simp [h1z]; ring
    | succ n ih =>
      intro z hz; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih z hz]
      change c (h (cinv (c (h^[n] (cinv z))))) = c (h (h^[n] (cinv z)))
      rw [h_cinv_c _ (hmaps.iterate n (hcinv_maps hz))]
  have hp_eq : p = 1 := tendsto_nhds_unique (hconv.tendsto_at (mem_ball_self one_pos))
    ((TauCeti.tendsto_sub_I_div_add_I_cobounded.comp
      (hinf (cinv 0) (hcinv_maps (mem_ball_self one_pos)))).congr
      fun n ↦ (hg_it n 0 (mem_ball_self one_pos)).symm)
  subst hp_eq
  have hw_ball : c w ∈ ball (0 : ℂ) 1 := hc_maps hw
  have hle := (wolff_lemma hg_diff hg_maps (by simp) hconv).1 (c w) hw_ball
  have hre_cw : ((1 + c w) / (1 - c w)).re = w.im := by
    rw [cayley_re_eq_im_uhp]; exact congrArg Complex.im (h_cinv_c w hw)
  have hre_gcw : ((1 + g (c w)) / (1 - g (c w))).re = (h w).im := by
    rw [cayley_re_eq_im_uhp, show g (c w) = c (h w) by
      dsimp only [g, Function.comp_apply]; rw [h_cinv_c w hw]]
    exact congrArg Complex.im (h_cinv_c (h w) (hmaps hw))
  rw [← hre_cw, ← hre_gcw, re_add_div_sub_eq_horo norm_one, re_add_div_sub_eq_horo norm_one]
  have h1z := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hw_ball)
  have h1gz := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hg_maps hw_ball))
  have hd1 : 0 < ‖1 - c w‖ ^ 2 := pow_pos (norm_pos_iff.mpr fun h0 ↦ by
    have : c w = 1 := (sub_eq_zero.mp h0).symm; simp [this] at hw_ball) 2
  have hd2 : 0 < ‖1 - g (c w)‖ ^ 2 := pow_pos (norm_pos_iff.mpr fun h0 ↦ by
    have : g (c w) = 1 := (sub_eq_zero.mp h0).symm; have hm := hg_maps hw_ball; simp [this] at hm) 2
  rw [div_le_div_iff₀ hd1 hd2]; rw [div_le_div_iff₀ h1gz h1z] at hle; linarith

/-- **Upper Half-Plane Wolff's Lemma (Forward Invariance)** of `{w : ℂ | ρ < w.im}`. -/
theorem uhp_mapsTo_im_gt {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {w : ℂ | 0 < w.im})
    (hmaps : MapsTo h {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hinf : ∀ w ∈ {w : ℂ | 0 < w.im}, Tendsto (fun n ↦ h^[n] w) atTop (cobounded ℂ))
    {ρ : ℝ} (hρ : 0 ≤ ρ) : MapsTo h {w : ℂ | ρ < w.im} {w : ℂ | ρ < w.im} := fun _ hw ↦
  lt_of_lt_of_le hw (uhp_im_le_of_tendsto_cobounded hh hmaps hinf (hρ.trans_lt hw))

/-- **Upper Half-Plane Wolff's Lemma (Contrapositive for Preimages)**: `h z = w` and `w.im < ρ`
imply `z.im < ρ`. -/
theorem uhp_im_lt_of_eq {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {w : ℂ | 0 < w.im})
    (hmaps : MapsTo h {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hinf : ∀ w ∈ {w : ℂ | 0 < w.im}, Tendsto (fun n ↦ h^[n] w) atTop (cobounded ℂ))
    {ρ : ℝ} {z w : ℂ} (hz : 0 < z.im) (hzw : h z = w) (hw : w.im < ρ) : z.im < ρ :=
  lt_of_le_of_lt (hzw ▸ uhp_im_le_of_tendsto_cobounded hh hmaps hinf hz) hw

/-- **Upper Half-Plane Wolff's Lemma (Inverse-Branch Height Bound)**. -/
theorem uhp_im_lt_of_rightInv {h H₁ : ℂ → ℂ} {s : Set ℂ}
    (hh : DifferentiableOn ℂ h {w : ℂ | 0 < w.im})
    (hmaps : MapsTo h {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hinf : ∀ w ∈ {w : ℂ | 0 < w.im}, Tendsto (fun n ↦ h^[n] w) atTop (cobounded ℂ))
    (hH₁_maps : MapsTo H₁ s {w : ℂ | 0 < w.im}) (hinv : ∀ w ∈ s, h (H₁ w) = w)
    {ρ : ℝ} {w : ℂ} (hw_mem : w ∈ s) (hw : w.im < ρ) : (H₁ w).im < ρ :=
  uhp_im_lt_of_eq hh hmaps hinf (hH₁_maps hw_mem) (hinv w hw_mem) hw

end WolffLemma

/-! ### Section 3: Intrinsic Hyperbolic-Step Classification -/

section HyperbolicStep

/-- Monotone descent of `n ↦ 2 * TauCeti.hyperbolicDist (g^[n + 1] z) (g^[n] z)`. -/
theorem hyperbolicDist_iterate_antitone {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Antitone (fun n : ℕ ↦ 2 * TauCeti.hyperbolicDist (g^[n + 1] z) (g^[n] z)) :=
  antitone_nat_of_succ_le fun n ↦ by
    have hsp := TauCeti.hyperbolicDist_map_le hg hmaps
      (hmaps.iterate (n + 1) hz) (hmaps.iterate n hz)
    rw [← Function.iterate_succ_apply' g (n + 1) z, ← Function.iterate_succ_apply' g n z] at hsp
    linarith

private lemma log_le_dist_uhp_mul {l : ℝ} (hl : 0 < l) (w : ℍ) :
    Real.log l ≤ dist (⟨(l : ℂ) * w, by simpa using mul_pos hl w.im_pos⟩ : ℍ) w := by
  have him := UpperHalfPlane.dist_log_im_le
    (⟨(l : ℂ) * w, by simpa using mul_pos hl w.im_pos⟩ : ℍ) w
  have him_eq : (⟨(l : ℂ) * w, by simpa using mul_pos hl w.im_pos⟩ : ℍ).im = l * w.im := by simp
  rw [Real.dist_eq, him_eq, Real.log_mul hl.ne' w.im_pos.ne'] at him
  rw [show Real.log l + Real.log w.im - Real.log w.im = Real.log l by ring] at him
  exact (le_abs_self _).trans him

private lemma uhp_dist_mul_self_scaling (y : ℝ) (hy : 0 < y) (u v : ℍ) :
    dist (⟨(y : ℂ) * u, by simpa using mul_pos hy u.im_pos⟩ : ℍ)
        ⟨(y : ℂ) * v, by simpa using mul_pos hy v.im_pos⟩ = dist u v := by
  rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq]; congr 2
  have him : (⟨(y : ℂ) * u, by simpa using mul_pos hy u.im_pos⟩ : ℍ).im = y * u.im := by simp
  have him' : (⟨(y : ℂ) * v, by simpa using mul_pos hy v.im_pos⟩ : ℍ).im = y * v.im := by simp
  have hcd : dist ((y : ℂ) * u) ((y : ℂ) * v) = y * dist (u : ℂ) v := by
    rw [Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hy.le]
  rw [him, him', hcd, show √(y * u.im * (y * v.im)) = y * √(u.im * v.im) by
    rw [show y * u.im * (y * v.im) = y ^ 2 * (u.im * v.im) by ring,
      Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]]
  field_simp [hy.ne']

private lemma cayley_rot_eq {p u : ℂ} (hp0 : p ≠ 0) (hpc : p * starRingEnd ℂ p = 1) :
    I * (1 + starRingEnd ℂ p * u) / (1 - starRingEnd ℂ p * u) = I * (p + u) / (p - u) := by
  rw [← show p * (1 + starRingEnd ℂ p * u) = p + u by linear_combination u * hpc,
    ← show p * (1 - starRingEnd ℂ p * u) = p - u by linear_combination -u * hpc]
  field_simp [hp0]

/-- **Intrinsic hyperbolic-step criterion**: `δ < 1` iff `2 * TauCeti.hyperbolicDist (g z) z`
has a uniform positive lower bound on `ball 0 1`. -/
theorem hasAngularDerivAt_lt_one_iff_exists_le_hyperbolicDist {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {p : ℂ} (hp : ‖p‖ = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hang : HasAngularDerivAt g p p (δ : ℂ)) :
    δ < 1 ↔ ∃ c > 0, ∀ z ∈ ball (0 : ℂ) 1, c ≤ 2 * TauCeti.hyperbolicDist (g z) z := by
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
  have hpc : p * starRingEnd ℂ p = 1 := by rw [mul_comm, Complex.conj_mul', hp]; norm_num
  let φ : ℂ → ℂ := fun z ↦ I * (p + z) / (p - z)
  have hrot : ∀ z ∈ ball (0 : ℂ) 1, starRingEnd ℂ p * z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hp, one_mul]; exact mem_ball_zero_iff.mp hz
  have hφ_im : ∀ z ∈ ball (0 : ℂ) 1, 0 < (φ z).im := fun z hz ↦ by
    have hm := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo (hrot z hz)
    rwa [cayley_rot_eq hp0 hpc] at hm
  have hφ_dist : ∀ (u : ℂ) (hu : u ∈ ball (0 : ℂ) 1) (v : ℂ) (hv : v ∈ ball (0 : ℂ) 1),
      2 * TauCeti.hyperbolicDist u v =
        dist (⟨φ u, hφ_im u hu⟩ : ℍ) ⟨φ v, hφ_im v hv⟩ := fun u hu v hv ↦ by
    have hconj_eq : TauCeti.hyperbolicDist u v =
        TauCeti.hyperbolicDist (starRingEnd ℂ p * u) (starRingEnd ℂ p * v) := by
      rw [TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def,
        TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def]; congr 1
      have hm : starRingEnd ℂ (starRingEnd ℂ p * v) * (starRingEnd ℂ p * u) =
          starRingEnd ℂ v * u := by
        rw [map_mul, Complex.conj_conj]; linear_combination u * starRingEnd ℂ v * hpc
      rw [hm, norm_div, norm_div, ← mul_sub, norm_mul, Complex.norm_conj, hp, one_mul]
    have h_uhp : ∀ (w : ℂ) (hw : w ∈ ball 0 1),
        (⟨φ w, hφ_im w hw⟩ : ℍ) = ⟨I * (1 + starRingEnd ℂ p * w) / (1 - starRingEnd ℂ p * w),
          TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo (hrot w hw)⟩ := fun w _ ↦
      UpperHalfPlane.ext (cayley_rot_eq hp0 hpc).symm
    have hcayley_inv : ∀ w ∈ ball (0 : ℂ) 1,
        (I * (1 + w) / (1 - w) - I) / (I * (1 + w) / (1 - w) + I) = w := fun w hw ↦ by
      have h1w : (1 : ℂ) - w ≠ 0 := fun h0 ↦
        (mem_ball_zero_iff.mp hw).ne (by rw [← sub_eq_zero.mp h0]; norm_num)
      have hden : I * (1 + w) / (1 - w) + I ≠ 0 := fun h0 ↦ by
        have him := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw
        change 0 < (I * (1 + w) / (1 - w)).im at him
        have := congrArg Complex.im h0; simp at this; linarith
      rw [div_eq_iff hden]; field_simp [h1w]; ring
    rw [hconj_eq, Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley,
      h_uhp u hu, h_uhp v hv]
    dsimp only [UpperHalfPlane.coe_mk]
    rw [hcayley_inv _ (hrot u hu), hcayley_inv _ (hrot v hv)]
  have hφ_im_eq : ∀ u ∈ ball (0 : ℂ) 1, (φ u).im = (1 - ‖u‖ ^ 2) / ‖p - u‖ ^ 2 := fun u _ ↦ by
    rw [show φ u = I * ((p + u) / (p - u)) by dsimp only [φ]; ring]
    simp only [mul_im, I_re, zero_mul, I_im, one_mul, zero_add]; exact re_add_div_sub_eq_horo hp
  constructor
  · intro hlt
    refine ⟨Real.log δ⁻¹, Real.log_pos ((one_lt_inv₀ hδ0).mpr hlt), fun z hz ↦ ?_⟩
    rw [hφ_dist (g z) (hmaps hz) z hz]
    have hjulia := julia_lemma_of_hasAngularDerivAt hg hmaps hang z hz
    rw [show ‖(δ : ℂ)‖ = δ by simp [Real.norm_of_nonneg hδ0.le]] at hjulia
    have h1z := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
    have h1gz := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps hz))
    have hpz : 0 < ‖p - z‖ ^ 2 := pow_pos (norm_pos_iff.mpr fun h0 ↦
      (mem_ball_zero_iff.mp hz).ne (by rw [← sub_eq_zero.mp h0, hp])) 2
    have hpgz : 0 < ‖p - g z‖ ^ 2 := pow_pos (norm_pos_iff.mpr fun h0 ↦
      (mem_ball_zero_iff.mp (hmaps hz)).ne (by rw [← sub_eq_zero.mp h0, hp])) 2
    have him_ge : δ⁻¹ * (φ z).im ≤ (φ (g z)).im := by
      rw [hφ_im_eq _ (hmaps hz), hφ_im_eq _ hz, mul_div_assoc', div_le_div_iff₀ hpz hpgz]
      rw [mul_div_assoc', div_le_div_iff₀ h1gz h1z] at hjulia
      calc δ⁻¹ * (1 - ‖z‖ ^ 2) * ‖p - g z‖ ^ 2
          = δ⁻¹ * (‖p - g z‖ ^ 2 * (1 - ‖z‖ ^ 2)) := by ring
        _ ≤ δ⁻¹ * (δ * ‖p - z‖ ^ 2 * (1 - ‖g z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hjulia (inv_pos.mpr hδ0).le
        _ = (1 - ‖g z‖ ^ 2) * ‖p - z‖ ^ 2 := by field_simp [hδ0.ne']
    have hlog_le : Real.log δ⁻¹ ≤ Real.log (φ (g z)).im - Real.log (φ z).im := by
      rw [← Real.log_div (hφ_im _ (hmaps hz)).ne' (hφ_im _ hz).ne']
      exact Real.log_le_log (inv_pos.mpr hδ0) ((le_div_iff₀ (hφ_im _ hz)).mpr him_ge)
    have hdl := UpperHalfPlane.dist_log_im_le
      (⟨φ (g z), hφ_im _ (hmaps hz)⟩ : ℍ) ⟨φ z, hφ_im _ hz⟩
    rw [Real.dist_eq] at hdl; exact hlog_le.trans ((le_abs_self _).trans hdl)
  · rintro ⟨c, hc0, hcle⟩; by_contra hge
    have hδ_eq : δ = 1 := le_antisymm hδ1 (not_lt.mp hge); subst hδ_eq
    have hrad : Tendsto (fun r : ℝ ↦ (p - g ((r : ℂ) * p)) / (p - (r : ℂ) * p))
        (𝓝[<] 1) (𝓝 1) := by simpa using hang.tendsto_radial_div
    have hlim_g := hang.hasNontangentialLimit.tendsto_radial hp
    have hratio_lim : Tendsto (fun r : ℝ ↦ φ (g ((r : ℂ) * p)) / φ ((r : ℂ) * p))
        (𝓝[<] 1) (𝓝 1) := by
      have h1 : Tendsto (fun r : ℝ ↦ (p + g ((r : ℂ) * p)) / (p + (r : ℂ) * p))
          (𝓝[<] 1) (𝓝 1) := by
        have hden : Tendsto (fun r : ℝ ↦ p + (r : ℂ) * p) (𝓝[<] 1) (𝓝 (p + p)) :=
          (tendsto_const_nhds (x := p)).add
            (((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const p |>.trans
              (by simp))
        have hne : p + p ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hp0
        simpa [Pi.div_def, div_self hne] using
          ((tendsto_const_nhds (x := p)).add hlim_g).div hden hne
      refine (by simpa using h1.mul (hrad.inv₀ one_ne_zero) : Tendsto (fun r : ℝ ↦
          ((p + g ((r : ℂ) * p)) / (p + (r : ℂ) * p)) *
            ((p - (r : ℂ) * p) / (p - g ((r : ℂ) * p)))) (𝓝[<] 1) (𝓝 1)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hrp : (r : ℂ) * p ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le, hp, mul_one]
        exact hr1
      have hp1 : p + (r : ℂ) * p ≠ 0 := fun h0 ↦ by
        have h1 := congrArg norm (eq_neg_of_add_eq_zero_right h0)
        rw [norm_neg, hp] at h1; linarith [mem_ball_zero_iff.mp hrp]
      have hp2 : p - (r : ℂ) * p ≠ 0 := fun h0 ↦
        (mem_ball_zero_iff.mp hrp).ne (by rw [← sub_eq_zero.mp h0, hp])
      have hpg : p - g ((r : ℂ) * p) ≠ 0 := fun h0 ↦
        (mem_ball_zero_iff.mp (hmaps hrp)).ne (by rw [← sub_eq_zero.mp h0, hp])
      dsimp only [φ]; field_simp [hp1, hp2, hpg]
    have hy_eq : ∀ r : ℝ, 0 ≤ r → r < 1 →
        φ ((r : ℂ) * p) = (((1 + r) / (1 - r) : ℝ) : ℂ) * I := fun r _ hr1 ↦ by
      dsimp only [φ]
      have h1r : (1 - (r : ℂ)) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      rw [show p + (r : ℂ) * p = p * (1 + r) by ring,
        show p - (r : ℂ) * p = p * (1 - r) by ring]
      push_cast; field_simp [hp0, h1r]
    have hI_lim : Tendsto (fun r : ℝ ↦ I * (φ (g ((r : ℂ) * p)) / φ ((r : ℂ) * p)))
        (𝓝[<] 1) (𝓝 I) := by simpa using hratio_lim.const_mul I
    have hscaled_lim : Tendsto (fun r : ℝ ↦
        (((1 - r) / (1 + r) : ℝ) : ℂ) * φ (g ((r : ℂ) * p))) (𝓝[<] 1) (𝓝 I) := by
      refine hI_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      rw [hy_eq r hr0.le hr1]
      have h1r : (1 - r : ℝ) ≠ 0 := (sub_pos.mpr hr1).ne'
      have h1pr : (1 + r : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [h1r, h1pr, I_ne_zero]
    have him_lim : Tendsto (fun r : ℝ ↦
        ((((1 - r) / (1 + r) : ℝ) : ℂ) * φ (g ((r : ℂ) * p))).im) (𝓝[<] 1) (𝓝 1) := by
      simpa only [Function.comp_def, I_im] using (Complex.continuous_im.tendsto I).comp hscaled_lim
    have hsqrt : Tendsto (fun r : ℝ ↦
        √(((((1 - r) / (1 + r) : ℝ) : ℂ) * φ (g ((r : ℂ) * p))).im * 1)) (𝓝[<] 1) (𝓝 1) := by
      have h1 := him_lim.mul_const (1 : ℝ)
      rw [one_mul] at h1
      have hs := (Real.continuous_sqrt.tendsto 1).comp h1
      rw [Real.sqrt_one] at hs; exact hs
    have hupper_lim : Tendsto (fun r : ℝ ↦
        dist ((((1 - r) / (1 + r) : ℝ) : ℂ) * φ (g ((r : ℂ) * p))) I /
          √(((((1 - r) / (1 + r) : ℝ) : ℂ) * φ (g ((r : ℂ) * p))).im * 1)) (𝓝[<] 1) (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using
        (tendsto_iff_dist_tendsto_zero.mp hscaled_lim).div hsqrt one_ne_zero
    obtain ⟨r, hlt, hr0, hr1⟩ :=
      ((Metric.tendsto_nhds.mp hupper_lim c hc0).and (Ioo_mem_nhdsLT zero_lt_one)).exists
    have hrp : (r : ℂ) * p ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le, hp, mul_one]
      exact hr1
    have hy_inv : 0 < (1 - r) / (1 + r) := div_pos (sub_pos.mpr hr1) (by linarith)
    have hsc := uhp_dist_mul_self_scaling ((1 - r) / (1 + r)) hy_inv
      ⟨φ (g ((r : ℂ) * p)), hφ_im _ (hmaps hrp)⟩ ⟨φ ((r : ℂ) * p), hφ_im _ hrp⟩
    have heq_I : ∀ h, (⟨((1 - r) / (1 + r) : ℝ) * φ ((r : ℂ) * p), h⟩ : ℍ) = ⟨I, by simp⟩ :=
      fun _ ↦ by
      apply UpperHalfPlane.ext; dsimp only [UpperHalfPlane.coe_mk]
      rw [hy_eq r hr0.le hr1, ← mul_assoc, ← Complex.ofReal_mul]
      have h1r : (1 - r : ℝ) ≠ 0 := (sub_pos.mpr hr1).ne'
      have h1pr : (1 + r : ℝ) ≠ 0 := by positivity
      rw [show ((1 - r) / (1 + r)) * ((1 + r) / (1 - r)) = 1 by field_simp [h1r, h1pr],
        Complex.ofReal_one, one_mul]
    have hle_dist : 2 * TauCeti.hyperbolicDist (g ((r : ℂ) * p)) ((r : ℂ) * p) ≤
        dist ((((1 - r) / (1 + r) : ℝ) : ℂ) * φ (g ((r : ℂ) * p))) I /
          √(((((1 - r) / (1 + r) : ℝ) : ℂ) * φ (g ((r : ℂ) * p))).im * 1) := by
      rw [hφ_dist _ (hmaps hrp) _ hrp, ← hsc, heq_I _]
      exact UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg (Real.sqrt_nonneg _))] at hlt
    linarith [hcle ((r : ℂ) * p) hrp]

end HyperbolicStep

/-! ### Section 4: Absorbing Domains, Fundamental Sets, and Cowen's Classification -/

section CowenClassification

/-- An **absorbing domain** `V ⊆ U` for `f` in `U`. -/
def IsAbsorbingDomain (f : ℂ → ℂ) (U V : Set ℂ) : Prop :=
  IsOpen V ∧ IsConnected V ∧ V ⊆ U ∧ MapsTo f V V ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ n : ℕ, MapsTo (f^[n]) K V

theorem isAbsorbingDomain_def (f : ℂ → ℂ) (U V : Set ℂ) :
    IsAbsorbingDomain f U V ↔ IsOpen V ∧ IsConnected V ∧ V ⊆ U ∧ MapsTo f V V ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ n : ℕ, MapsTo (f^[n]) K V := by rfl

@[simp, grind =]
theorem isAbsorbingDomain_iff {f : ℂ → ℂ} {U V : Set ℂ} :
    IsAbsorbingDomain f U V ↔ IsOpen V ∧ IsConnected V ∧ V ⊆ U ∧ MapsTo f V V ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ n : ℕ, MapsTo (f^[n]) K V := by rfl

theorem IsAbsorbingDomain.isOpen {f : ℂ → ℂ} {U V : Set ℂ} (h : IsAbsorbingDomain f U V) :
    IsOpen V := h.1

theorem IsAbsorbingDomain.isConnected {f : ℂ → ℂ} {U V : Set ℂ} (h : IsAbsorbingDomain f U V) :
    IsConnected V := h.2.1

theorem IsAbsorbingDomain.nonempty {f : ℂ → ℂ} {U V : Set ℂ} (h : IsAbsorbingDomain f U V) :
    V.Nonempty := h.2.1.nonempty

theorem IsAbsorbingDomain.subset {f : ℂ → ℂ} {U V : Set ℂ} (h : IsAbsorbingDomain f U V) :
    V ⊆ U := h.2.2.1

theorem IsAbsorbingDomain.mapsTo {f : ℂ → ℂ} {U V : Set ℂ} (h : IsAbsorbingDomain f U V) :
    MapsTo f V V := h.2.2.2.1

theorem IsAbsorbingDomain.exists_iterate_mapsTo {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsAbsorbingDomain f U V) {K : Set ℂ} (hKc : IsCompact K) (hKU : K ⊆ U) :
    ∃ n : ℕ, MapsTo (f^[n]) K V := h.2.2.2.2 K hKc hKU

/-- Every absorbing domain for `f` in `U` is also an absorbing domain for `f^[k]` (`1 ≤ k`). -/
theorem IsAbsorbingDomain.iterate {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsAbsorbingDomain f U V) {k : ℕ} (hk : 1 ≤ k) : IsAbsorbingDomain (f^[k]) U V := by
  refine ⟨h.isOpen, h.isConnected, h.subset, h.mapsTo.iterate k, fun K hKc hKU ↦ ?_⟩
  obtain ⟨n, hn⟩ := h.exists_iterate_mapsTo hKc hKU
  refine ⟨n, fun z hz ↦ ?_⟩
  have heq : (f^[k])^[n] z = f^[k * n - n] (f^[n] z) := by
    rw [← Function.iterate_mul, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hk)]
  rw [heq]; exact h.mapsTo.iterate (k * n - n) (hn hz)

/-- A **fundamental set** `V ⊆ U` for `f` in `U`. -/
def IsFundamentalSet (f : ℂ → ℂ) (U V : Set ℂ) : Prop :=
  IsAbsorbingDomain f U V ∧ IsSimplyConnected V ∧ InjOn f V

theorem isFundamentalSet_def (f : ℂ → ℂ) (U V : Set ℂ) :
    IsFundamentalSet f U V ↔ IsAbsorbingDomain f U V ∧ IsSimplyConnected V ∧ InjOn f V := by rfl

@[simp, grind =]
theorem isFundamentalSet_iff {f : ℂ → ℂ} {U V : Set ℂ} :
    IsFundamentalSet f U V ↔ IsAbsorbingDomain f U V ∧ IsSimplyConnected V ∧ InjOn f V := by rfl

theorem IsFundamentalSet.isAbsorbingDomain {f : ℂ → ℂ} {U V : Set ℂ} (h : IsFundamentalSet f U V) :
    IsAbsorbingDomain f U V := h.1

theorem IsFundamentalSet.isSimplyConnected {f : ℂ → ℂ} {U V : Set ℂ} (h : IsFundamentalSet f U V) :
    IsSimplyConnected V := h.2.1

theorem IsFundamentalSet.injOn {f : ℂ → ℂ} {U V : Set ℂ} (h : IsFundamentalSet f U V) :
    InjOn f V := h.2.2

/-- Every fundamental set for `f` in `U` is also a fundamental set for `f^[k]` (`1 ≤ k`). -/
theorem IsFundamentalSet.iterate {f : ℂ → ℂ} {U V : Set ℂ}
    (h : IsFundamentalSet f U V) {k : ℕ} (hk : 1 ≤ k) : IsFundamentalSet (f^[k]) U V :=
  ⟨h.isAbsorbingDomain.iterate hk, h.isSimplyConnected,
    iterate_injOn h.isAbsorbingDomain.mapsTo h.injOn k⟩

/-- The four dynamical types in Cowen's classification of holomorphic self-maps of `ball 0 1`. -/
inductive CowenType : Type
  | elliptic | doublyParabolic | hyperbolic | simplyParabolic
  deriving DecidableEq, Repr

/-- `g` admits a **Cowen model** on `(V, Ω, T)`. -/
def HasCowenModelFor (g : ℂ → ℂ) (V Ω : Set ℂ) (T : ℂ → ℂ) : Prop :=
  IsFundamentalSet g (ball 0 1) V ∧
  ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ MapsTo ψ (ball 0 1) Ω ∧
    InjOn ψ V ∧ IsFundamentalSet T Ω (ψ '' V) ∧ ∀ z ∈ ball (0 : ℂ) 1, ψ (g z) = T (ψ z)

theorem hasCowenModelFor_def (g : ℂ → ℂ) (V Ω : Set ℂ) (T : ℂ → ℂ) :
    HasCowenModelFor g V Ω T ↔ IsFundamentalSet g (ball 0 1) V ∧
      ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ MapsTo ψ (ball 0 1) Ω ∧
        InjOn ψ V ∧ IsFundamentalSet T Ω (ψ '' V) ∧ ∀ z ∈ ball (0 : ℂ) 1, ψ (g z) = T (ψ z) := by
  rfl

@[simp, grind =]
theorem hasCowenModelFor_iff {g : ℂ → ℂ} {V Ω : Set ℂ} {T : ℂ → ℂ} :
    HasCowenModelFor g V Ω T ↔ IsFundamentalSet g (ball 0 1) V ∧
      ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ MapsTo ψ (ball 0 1) Ω ∧
        InjOn ψ V ∧ IsFundamentalSet T Ω (ψ '' V) ∧ ∀ z ∈ ball (0 : ℂ) 1, ψ (g z) = T (ψ z) := by
  rfl

/-- `g` has **Cowen model** `(Ω, T)`. -/
def HasCowenModel (g : ℂ → ℂ) (Ω : Set ℂ) (T : ℂ → ℂ) : Prop :=
  ∃ V : Set ℂ, HasCowenModelFor g V Ω T

theorem hasCowenModel_def (g : ℂ → ℂ) (Ω : Set ℂ) (T : ℂ → ℂ) :
    HasCowenModel g Ω T ↔ ∃ V : Set ℂ, HasCowenModelFor g V Ω T := by rfl

@[simp, grind =]
theorem hasCowenModel_iff {g : ℂ → ℂ} {Ω : Set ℂ} {T : ℂ → ℂ} :
    HasCowenModel g Ω T ↔ ∃ V : Set ℂ, HasCowenModelFor g V Ω T := by rfl

/-- Predicate assigning a `CowenType` to a holomorphic self-map `g` of `Metric.ball (0 : ℂ) 1`. -/
def HasCowenType (g : ℂ → ℂ) : CowenType → Prop
  | .elliptic => DifferentiableOn ℂ g (ball 0 1) ∧ MapsTo g (ball 0 1) (ball 0 1) ∧
      ∃ z₀ ∈ ball (0 : ℂ) 1, g z₀ = z₀
  | .doublyParabolic => HasCowenModel g Set.univ (· + 1)
  | .hyperbolic => ∃ l : ℝ, 1 < l ∧ HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ (l : ℂ) * w)
  | .simplyParabolic =>
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ w + (s : ℂ))

@[simp, grind =] theorem hasCowenType_elliptic_iff {g : ℂ → ℂ} :
    HasCowenType g .elliptic ↔ DifferentiableOn ℂ g (ball 0 1) ∧
      MapsTo g (ball 0 1) (ball 0 1) ∧ ∃ z₀ ∈ ball (0 : ℂ) 1, g z₀ = z₀ := by rfl

@[simp, grind =] theorem hasCowenType_doublyParabolic_iff {g : ℂ → ℂ} :
    HasCowenType g .doublyParabolic ↔ HasCowenModel g Set.univ (· + 1) := by rfl

@[simp, grind =] theorem hasCowenType_hyperbolic_iff {g : ℂ → ℂ} :
    HasCowenType g .hyperbolic ↔
      ∃ l : ℝ, 1 < l ∧ HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ (l : ℂ) * w) := by rfl

@[simp, grind =] theorem hasCowenType_simplyParabolic_iff {g : ℂ → ℂ} :
    HasCowenType g .simplyParabolic ↔
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ w + (s : ℂ)) := by rfl

private lemma exists_holomorphic_intertwiner_of_hasCowenModelFor {g : ℂ → ℂ}
    (hmaps : MapsTo g (ball 0 1) (ball 0 1)) {V₁ Ω₁ V₂ Ω₂ : Set ℂ} {T₁ T₂ S₂ : ℂ → ℂ}
    (hΩ₁ : IsOpen Ω₁) (hT₁_diff : DifferentiableOn ℂ T₁ Ω₁) (hT₁_maps : MapsTo T₁ Ω₁ Ω₁)
    (hT₂_maps : MapsTo T₂ Ω₂ Ω₂)
    (hS₂_diff : DifferentiableOn ℂ S₂ Ω₂) (hS₂_maps : MapsTo S₂ Ω₂ Ω₂)
    (hST₂ : ∀ w ∈ Ω₂, S₂ (T₂ w) = w) (hTS₂ : ∀ w ∈ Ω₂, T₂ (S₂ w) = w)
    (hm₁ : HasCowenModelFor g V₁ Ω₁ T₁) (hm₂ : HasCowenModelFor g V₂ Ω₂ T₂) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ Ω₁ ∧ MapsTo Φ Ω₁ Ω₂ ∧
      (∀ w ∈ Ω₁, Φ (T₁ w) = T₂ (Φ w)) ∧ ¬ (∃ c : ℂ, ∀ w ∈ Ω₁, Φ w = c) := by
  classical
  rcases hm₁ with ⟨hV₁, ψ₁, hψ₁_diff, _, hψ₁_inj, hψ₁V₁, hsemi₁⟩
  rcases hm₂ with ⟨hV₂, ψ₂, hψ₂_diff, hψ₂_maps, _, hψ₂V₂, hsemi₂⟩
  have hmem_n : ∀ w ∈ Ω₁, ∃ n : ℕ, T₁^[n] w ∈ ψ₁ '' V₁ := fun w hw ↦
    let ⟨n, hn⟩ := hψ₁V₁.isAbsorbingDomain.exists_iterate_mapsTo isCompact_singleton
      (singleton_subset_iff.mpr hw)
    ⟨n, hn (mem_singleton w)⟩
  let Φ : ℂ → ℂ := fun w ↦ if hw : w ∈ Ω₁ then
    let n := Classical.choose (hmem_n w hw)
    S₂^[n] (ψ₂ (Function.invFunOn ψ₁ V₁ (T₁^[n] w))) else 0
  have hST_it : ∀ m : ℕ, ∀ y ∈ Ω₂, S₂^[m] (T₂^[m] y) = y := fun m ↦ by
    induction m with
    | zero => intro _ _; rfl
    | succ m ih => intro y hy; rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
        ih _ (hT₂_maps hy), hST₂ y hy]
  have hshift : ∀ (k : ℕ) {u : ℂ}, u ∈ ψ₁ '' V₁ →
      S₂^[k] (ψ₂ (Function.invFunOn ψ₁ V₁ (T₁^[k] u))) = ψ₂ (Function.invFunOn ψ₁ V₁ u) := by
    intro k u hu; set v := Function.invFunOn ψ₁ V₁ u; have hv : v ∈ V₁ := Function.invFunOn_mem hu
    have hgk : g^[k] v ∈ V₁ := hV₁.isAbsorbingDomain.mapsTo.iterate k hv
    have hTku : T₁^[k] u = ψ₁ (g^[k] v) := by
      rw [← Function.invFunOn_eq hu,
        ← iterate_semiconjOn hmaps hsemi₁ k v (hV₁.isAbsorbingDomain.subset hv)]
    rw [show Function.invFunOn ψ₁ V₁ (T₁^[k] u) = g^[k] v by
      rw [hTku]; exact hψ₁_inj.leftInvOn_invFunOn hgk,
      iterate_semiconjOn hmaps hsemi₂ k v (hV₁.isAbsorbingDomain.subset hv)]
    exact hST_it k _ (hψ₂_maps (hV₁.isAbsorbingDomain.subset hv))
  have hΦ_well : ∀ {w : ℂ} (hw : w ∈ Ω₁) {n : ℕ}, T₁^[n] w ∈ ψ₁ '' V₁ →
      Φ w = S₂^[n] (ψ₂ (Function.invFunOn ψ₁ V₁ (T₁^[n] w))) := by
    intro w hw n hn; dsimp only [Φ]; split_ifs
    set m := Classical.choose (hmem_n w hw); have hm := Classical.choose_spec (hmem_n w hw)
    rcases le_total m n with hmn | hnm
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmn
      rw [hk, Function.iterate_add_apply S₂ m k, add_comm m k, Function.iterate_add_apply T₁ k m,
        hshift k hm]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hnm
      rw [hk, Function.iterate_add_apply S₂ n k, add_comm n k, Function.iterate_add_apply T₁ k n,
        hshift k hn]
  have hΦ_maps : MapsTo Φ Ω₁ Ω₂ := fun w hw ↦ by
    have hm := Classical.choose_spec (hmem_n w hw); rw [hΦ_well hw hm]
    exact hS₂_maps.iterate _ (hψ₂_maps (hV₁.isAbsorbingDomain.subset (Function.invFunOn_mem hm)))
  have hΦ_diff : DifferentiableOn ℂ Φ Ω₁ := fun w₀ hw₀ ↦ by
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ₁ w₀ hw₀
    have hcl_sub : closedBall w₀ (r / 2) ⊆ Ω₁ :=
      (closedBall_subset_ball (half_lt_self hr)).trans hr_sub
    obtain ⟨n₀, hn₀⟩ := hψ₁V₁.isAbsorbingDomain.exists_iterate_mapsTo
      (isCompact_closedBall w₀ (r / 2)) hcl_sub
    let F : ℂ → ℂ := fun w ↦ S₂^[n₀] (ψ₂ (Function.invFunOn ψ₁ V₁ (T₁^[n₀] w)))
    have hinv_diff := DifferentiableOn.invFunOn (hψ₁_diff.mono hV₁.isAbsorbingDomain.subset)
      hV₁.isAbsorbingDomain.isOpen hψ₁_inj
    have hF_diff : DifferentiableOn ℂ F (ball w₀ (r / 2)) :=
      (iterate_diffOn hS₂_diff hS₂_maps n₀).comp
        (hψ₂_diff.comp (hinv_diff.comp
          ((iterate_diffOn hT₁_diff hT₁_maps n₀).mono (ball_subset_closedBall.trans hcl_sub))
          (fun _ hz ↦ hn₀ (ball_subset_closedBall hz)))
          (fun _ hz ↦ hV₁.isAbsorbingDomain.subset
            (Function.invFunOn_mem (hn₀ (ball_subset_closedBall hz)))))
        (fun _ hz ↦ hψ₂_maps (hV₁.isAbsorbingDomain.subset
          (Function.invFunOn_mem (hn₀ (ball_subset_closedBall hz)))))
    refine ((hF_diff.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_self (half_pos hr)))).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))] with w hw
    exact hΦ_well (hcl_sub (ball_subset_closedBall hw)) (hn₀ (ball_subset_closedBall hw))
  have hΦ_inter : ∀ w ∈ Ω₁, Φ (T₁ w) = T₂ (Φ w) := fun w hw ↦ by
    set n := Classical.choose (hmem_n w hw); have hn := Classical.choose_spec (hmem_n w hw)
    set v := Function.invFunOn ψ₁ V₁ (T₁^[n] w); have hv : v ∈ V₁ := Function.invFunOn_mem hn
    have hgv : g v ∈ V₁ := hV₁.isAbsorbingDomain.mapsTo hv
    have hTnTw : T₁^[n] (T₁ w) = ψ₁ (g v) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
        ← Function.invFunOn_eq hn, hsemi₁ v (hV₁.isAbsorbingDomain.subset hv)]
    rw [hΦ_well hw hn, hΦ_well (hT₁_maps hw) (hTnTw ▸ mem_image_of_mem ψ₁ hgv), hTnTw,
      hψ₁_inj.leftInvOn_invFunOn hgv, hsemi₂ v (hV₁.isAbsorbingDomain.subset hv)]
    have hcomm : ∀ m : ℕ, ∀ y ∈ Ω₂, S₂^[m] (T₂ y) = T₂ (S₂^[m] y) := fun m ↦ by
      induction m with
      | zero => intro _ _; rfl
      | succ m ih => intro y hy; rw [Function.iterate_succ_apply, hST₂ y hy,
          Function.iterate_succ_apply', hTS₂ _ (hS₂_maps.iterate m hy)]
    exact hcomm n _ (hψ₂_maps (hV₁.isAbsorbingDomain.subset hv))
  refine ⟨Φ, hΦ_diff, hΦ_maps, hΦ_inter, fun ⟨c, hc⟩ ↦ ?_⟩
  have hψ₂_const : ∀ v ∈ V₁, ψ₂ v = c := fun v hv ↦ by
    have hv_Ω : ψ₁ v ∈ Ω₁ := hψ₁V₁.isAbsorbingDomain.subset (mem_image_of_mem ψ₁ hv)
    have hΦv := hΦ_well hv_Ω (show T₁^[0] (ψ₁ v) ∈ ψ₁ '' V₁ from mem_image_of_mem ψ₁ hv)
    simp only [Function.iterate_zero, id_eq, hψ₁_inj.leftInvOn_invFunOn hv] at hΦv
    rw [← hΦv, hc _ hv_Ω]
  obtain ⟨v₀, hv₀⟩ := hV₁.isAbsorbingDomain.nonempty
  have hψ₂_eq : EqOn ψ₂ (fun _ ↦ c) (ball 0 1) :=
    (hψ₂_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_ball (0 : ℂ) 1).isPreconnected (hV₁.isAbsorbingDomain.subset hv₀)
      (Filter.eventually_of_mem (hV₁.isAbsorbingDomain.isOpen.mem_nhds hv₀) hψ₂_const)
  have him_sing : ψ₂ '' V₂ = {c} := by
    ext y; constructor
    · rintro ⟨v, hv, rfl⟩; exact mem_singleton_iff.mpr (hψ₂_eq (hV₂.isAbsorbingDomain.subset hv))
    · intro hy; obtain ⟨v₂, hv₂⟩ := hV₂.isAbsorbingDomain.nonempty
      exact ⟨v₂, hv₂, (hψ₂_eq (hV₂.isAbsorbingDomain.subset hv₂)).trans
        (mem_singleton_iff.mp hy).symm⟩
  exact not_isOpen_singleton_complex c (him_sing ▸ hψ₂V₂.isAbsorbingDomain.isOpen)

private lemma uhp_mul_mapsTo {c : ℝ} (hc : 0 < c) :
    MapsTo (fun w : ℂ ↦ (c : ℂ) * w) {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} := fun w hw ↦ by
  simp only [mem_ofPred_eq, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]; exact mul_pos hc hw

private lemma uhp_add_real_mapsTo (s : ℝ) :
    MapsTo (fun w : ℂ ↦ w + (s : ℂ)) {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} := fun _ hw ↦ by
  simpa only [mem_ofPred_eq, add_im, ofReal_im, add_zero] using hw

private lemma not_hasCowenModel_of_fixedPt {g : ℂ → ℂ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hgz₀ : g z₀ = z₀) :
    ¬ HasCowenModel g Set.univ (· + 1) ∧
    (∀ l : ℝ, 1 < l → ¬ HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ (l : ℂ) * w)) ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 → ¬ HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ w + (s : ℂ))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨V, -, ψ, -, -, -, -, hsemi⟩
    have h1 := hsemi z₀ hz₀; rw [hgz₀] at h1
    exact one_ne_zero (by linear_combination -h1 : (1 : ℂ) = 0)
  · rintro l hl ⟨V, -, ψ, -, hψ_maps, -, -, hsemi⟩
    have h1 := hsemi z₀ hz₀; rw [hgz₀] at h1
    have hmul : ((l : ℂ) - 1) * ψ z₀ = 0 := by dsimp only at h1; linear_combination -h1
    have hψ0 : ψ z₀ = 0 := (mul_eq_zero.mp hmul).resolve_left
      (sub_ne_zero.mpr (by exact_mod_cast hl.ne'))
    have him := hψ_maps hz₀; rw [hψ0] at him; simp at him
  · rintro s hs ⟨V, -, ψ, -, -, -, -, hsemi⟩
    have h1 := hsemi z₀ hz₀; rw [hgz₀] at h1
    have hs0 : s = 0 := by exact_mod_cast (by linear_combination -h1 : (s : ℂ) = 0)
    rcases hs with rfl | rfl <;> norm_num at hs0

private lemma not_both_doublyParabolic_uhp {g : ℂ → ℂ}
    (hmaps : MapsTo g (ball 0 1) (ball 0 1)) {T₂ S₂ : ℂ → ℂ}
    (hT₂_maps : MapsTo T₂ {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hS₂_diff : DifferentiableOn ℂ S₂ {w : ℂ | 0 < w.im})
    (hS₂_maps : MapsTo S₂ {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hST₂ : ∀ w ∈ {w : ℂ | 0 < w.im}, S₂ (T₂ w) = w)
    (hTS₂ : ∀ w ∈ {w : ℂ | 0 < w.im}, T₂ (S₂ w) = w)
    (hdp : HasCowenModel g Set.univ (· + 1))
    (huhp : HasCowenModel g {w : ℂ | 0 < w.im} T₂) : False := by
  obtain ⟨V₁, hm₁⟩ := hdp; obtain ⟨V₂, hm₂⟩ := huhp
  obtain ⟨Φ, hΦ_diff, hΦ_maps, -, hΦ_nc⟩ :=
    exists_holomorphic_intertwiner_of_hasCowenModelFor hmaps isOpen_univ
      (differentiableOn_id.add (differentiableOn_const 1)) (mapsTo_univ _ _)
      hT₂_maps hS₂_diff hS₂_maps hST₂ hTS₂ hm₁ hm₂
  have hF_diff : Differentiable ℂ (fun w ↦ (Φ w - I) / (Φ w + I)) :=
    differentiableOn_univ.mp (differentiableOn_uhpToBall.comp hΦ_diff hΦ_maps)
  have hF_bd : IsBounded (range (fun w ↦ (Φ w - I) / (Φ w + I))) := isBounded_iff_forall_norm_le.mpr
    ⟨1, by rintro _ ⟨w, rfl⟩; exact (mem_ball_zero_iff.mp
      (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (hΦ_maps (mem_univ w)))).le⟩
  refine hΦ_nc ⟨Φ 0, fun w _ ↦ TauCeti.injOn_sub_I_div_add_I
    (TauCeti.add_I_ne_zero_of_im_nonneg (hΦ_maps (mem_univ w)).le)
    (TauCeti.add_I_ne_zero_of_im_nonneg (hΦ_maps (mem_univ 0)).le)
    (hF_diff.apply_eq_apply_of_bounded hF_bd w 0)⟩

private lemma differentiableOn_const_mul (c : ℂ) (s : Set ℂ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ c * w) s := by
  simpa [Pi.mul_def] using (differentiableOn_const c).mul differentiableOn_id

private lemma not_both_hyperbolic_simplyParabolic {g : ℂ → ℂ}
    (hmaps : MapsTo g (ball 0 1) (ball 0 1)) {l s : ℝ} (hl : 1 < l) (hs : s = 1 ∨ s = -1)
    (hhyp : HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ (l : ℂ) * w))
    (hsp : HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ w + (s : ℂ))) : False := by
  obtain ⟨V₁, hm₁⟩ := hsp; obtain ⟨V₂, hm₂⟩ := hhyp; have hl0 : l ≠ 0 := by linarith
  obtain ⟨Φ, hΦ_diff, hΦ_maps, hΦ_inter, -⟩ :=
    exists_holomorphic_intertwiner_of_hasCowenModelFor hmaps
      (isOpen_lt continuous_const Complex.continuous_im)
      ((differentiable_id.add_const (s : ℂ)).differentiableOn) (uhp_add_real_mapsTo s)
      (uhp_mul_mapsTo (by linarith))
      (differentiableOn_const_mul ((l⁻¹ : ℝ) : ℂ) _)
      (uhp_mul_mapsTo (inv_pos.mpr (by linarith)))
      (fun w _ ↦ by push_cast; rw [← mul_assoc]; simp [hl0])
      (fun w _ ↦ by push_cast; rw [← mul_assoc]; simp [hl0]) hm₁ hm₂
  have hlog_pos : 0 < Real.log l := Real.log_pos hl
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / Real.log l)
  let K : ℕ := max k 1; have hK_pos : (0 : ℝ) < K := by exact_mod_cast le_max_right k 1
  have hK_gt : 1 / Real.log l < K := hk_gt.trans_le (by exact_mod_cast le_max_left k 1)
  let wK : ℂ := (K : ℂ) * I
  have hwK_im : 0 < wK.im := by simpa [wK] using hK_pos
  have hwKs_im : 0 < (wK + (s : ℂ)).im := by simpa [wK] using hK_pos
  have hsp_uhp := Fuchsian.dist_map_le_of_differentiableOn_upperHalfPlane hΦ_diff hΦ_maps
    (⟨wK + (s : ℂ), hwKs_im⟩ : ℍ) ⟨wK, hwK_im⟩
  rw [show (⟨Φ (wK + (s : ℂ)), hΦ_maps hwKs_im⟩ : ℍ) =
      ⟨(l : ℂ) * Φ wK, uhp_mul_mapsTo (by linarith) (hΦ_maps hwK_im)⟩ from
    UpperHalfPlane.ext (hΦ_inter wK hwK_im)] at hsp_uhp
  have hdist_le : dist (⟨wK + (s : ℂ), hwKs_im⟩ : ℍ) ⟨wK, hwK_im⟩ ≤ 1 / (K : ℝ) := by
    refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _).trans ?_
    have hcoe : dist ((⟨wK + (s : ℂ), hwKs_im⟩ : ℍ) : ℂ) (⟨wK, hwK_im⟩ : ℍ) = 1 := by
      rw [UpperHalfPlane.coe_mk, UpperHalfPlane.coe_mk, Complex.dist_eq, add_sub_cancel_left,
        Complex.norm_real, Real.norm_eq_abs]; rcases hs with rfl | rfl <;> norm_num
    rw [hcoe, show (⟨wK + (s : ℂ), hwKs_im⟩ : ℍ).im = K by simp [wK],
      show (⟨wK, hwK_im⟩ : ℍ).im = K by simp [wK], ← sq, Real.sqrt_sq hK_pos.le]
  have hbad := (log_le_dist_uhp_mul (by linarith) ⟨Φ wK, hΦ_maps hwK_im⟩).trans
    (hsp_uhp.trans hdist_le)
  have h1 := (div_lt_iff₀ hlog_pos).mp hK_gt; have h2 := (le_div_iff₀ hK_pos).mp hbad; linarith

private lemma not_hasCowenType_asym {g : ℂ → ℂ} (hmaps : MapsTo g (ball 0 1) (ball 0 1)) :
    ∀ {t₁ t₂ : CowenType}, HasCowenType g t₁ → HasCowenType g t₂ → t₁ = t₂ := by
  have hdp_uhp : ∀ {l : ℝ}, 1 < l → HasCowenModel g Set.univ (· + 1) →
      HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ (l : ℂ) * w) → False := fun {l} hl h₁ hm ↦
    not_both_doublyParabolic_uhp hmaps (uhp_mul_mapsTo (by linarith))
      (differentiableOn_const_mul ((l⁻¹ : ℝ) : ℂ) _)
      (uhp_mul_mapsTo (inv_pos.mpr (by linarith)))
      (fun w _ ↦ by
        push_cast; rw [← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr (by linarith)), one_mul])
      (fun w _ ↦ by
        push_cast; rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr (by linarith)), one_mul])
      h₁ hm
  have hdp_sp : ∀ {s : ℝ}, HasCowenModel g Set.univ (· + 1) →
      HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ w + (s : ℂ)) → False := fun {s} h₁ hm ↦
    not_both_doublyParabolic_uhp hmaps (uhp_add_real_mapsTo s)
      ((differentiable_id.add_const ((-s : ℝ) : ℂ)).differentiableOn) (uhp_add_real_mapsTo (-s))
      (fun w _ ↦ by simp) (fun w _ ↦ by simp) h₁ hm
  have h_ell : ∀ {t : CowenType}, HasCowenType g .elliptic → HasCowenType g t → t = .elliptic := by
    rintro t ⟨_, _, z₀, hz₀, hgz₀⟩ ht
    cases t with
    | elliptic => rfl
    | doublyParabolic => exact ((not_hasCowenModel_of_fixedPt hz₀ hgz₀).1 ht).elim
    | hyperbolic =>
      obtain ⟨l, hl, hm⟩ := ht; exact ((not_hasCowenModel_of_fixedPt hz₀ hgz₀).2.1 l hl hm).elim
    | simplyParabolic =>
      obtain ⟨s, hs, hm⟩ := ht; exact ((not_hasCowenModel_of_fixedPt hz₀ hgz₀).2.2 s hs hm).elim
  intro t₁ t₂ h₁ h₂
  cases t₁ with
  | elliptic => exact (h_ell h₁ h₂).symm
  | doublyParabolic =>
    cases t₂ with
    | elliptic => exact h_ell h₂ h₁
    | doublyParabolic => rfl
    | hyperbolic => obtain ⟨l, hl, hm⟩ := h₂; exact (hdp_uhp hl h₁ hm).elim
    | simplyParabolic => obtain ⟨_, _, hm⟩ := h₂; exact (hdp_sp h₁ hm).elim
  | hyperbolic =>
    cases t₂ with
    | elliptic => exact h_ell h₂ h₁
    | doublyParabolic => obtain ⟨l, hl, hm⟩ := h₁; exact (hdp_uhp hl h₂ hm).elim
    | hyperbolic => rfl
    | simplyParabolic =>
      obtain ⟨l, hl, hm₁⟩ := h₁; obtain ⟨s, hs, hm₂⟩ := h₂
      exact (not_both_hyperbolic_simplyParabolic hmaps hl hs hm₁ hm₂).elim
  | simplyParabolic =>
    cases t₂ with
    | elliptic => exact h_ell h₂ h₁
    | doublyParabolic => obtain ⟨_, _, hm⟩ := h₁; exact (hdp_sp h₂ hm).elim
    | hyperbolic =>
      obtain ⟨l, hl, hm₂⟩ := h₂; obtain ⟨s, hs, hm₁⟩ := h₁
      exact (not_both_hyperbolic_simplyParabolic hmaps hl hs hm₂ hm₁).elim
    | simplyParabolic => rfl

/-- **Uniqueness of Cowen type**: no self-map of `ball 0 1` satisfies two distinct types. -/
theorem HasCowenType.unique {g : ℂ → ℂ} (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {t₁ t₂ : CowenType} (h₁ : HasCowenType g t₁) (h₂ : HasCowenType g t₂) : t₁ = t₂ :=
  not_hasCowenType_asym hmaps h₁ h₂

/-- **Uniqueness of the hyperbolic Cowen multiplier `l > 1`**. -/
theorem hasCowenModel_hyperbolic_unique {g : ℂ → ℂ}
    (hmaps : MapsTo g (ball 0 1) (ball 0 1)) {l₁ l₂ : ℝ} (hl₁ : 1 < l₁) (hl₂ : 1 < l₂)
    (hm₁ : HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ (l₁ : ℂ) * w))
    (hm₂ : HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ (l₂ : ℂ) * w)) : l₁ = l₂ := by
  have hle : ∀ {a b : ℝ}, 1 < a → 1 < b →
      HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ (a : ℂ) * w) →
      HasCowenModel g {w : ℂ | 0 < w.im} (fun w ↦ (b : ℂ) * w) → b ≤ a := by
    intro a b ha hb ⟨V₁, hma⟩ ⟨V₂, hmb⟩; have hb0 : b ≠ 0 := by linarith
    obtain ⟨Φ, hΦ_diff, hΦ_maps, hΦ_inter, -⟩ :=
      exists_holomorphic_intertwiner_of_hasCowenModelFor hmaps
        (isOpen_lt continuous_const Complex.continuous_im)
        (differentiableOn_const_mul (a : ℂ) _)
        (uhp_mul_mapsTo (by linarith)) (uhp_mul_mapsTo (by linarith))
        (differentiableOn_const_mul ((b⁻¹ : ℝ) : ℂ) _)
        (uhp_mul_mapsTo (inv_pos.mpr (by linarith)))
        (fun w _ ↦ by push_cast; rw [← mul_assoc]; simp [hb0])
        (fun w _ ↦ by push_cast; rw [← mul_assoc]; simp [hb0]) hma hmb
    have hI_im : (0 : ℝ) < I.im := by simp
    have haI_im : (0 : ℝ) < ((a : ℂ) * I).im := by simpa using (by linarith : (0 : ℝ) < a)
    have hsp := Fuchsian.dist_map_le_of_differentiableOn_upperHalfPlane hΦ_diff hΦ_maps
      (⟨(a : ℂ) * I, haI_im⟩ : ℍ) ⟨I, hI_im⟩
    rw [show (⟨Φ ((a : ℂ) * I), hΦ_maps haI_im⟩ : ℍ) =
        ⟨(b : ℂ) * Φ I, uhp_mul_mapsTo (by linarith) (hΦ_maps hI_im)⟩ from
      UpperHalfPlane.ext (hΦ_inter I hI_im)] at hsp
    have hdist_a : dist (⟨(a : ℂ) * I, haI_im⟩ : ℍ) ⟨I, hI_im⟩ = Real.log a := by
      rw [UpperHalfPlane.dist_of_re_eq
        (by simp : (⟨(a : ℂ) * I, haI_im⟩ : ℍ).re = (⟨I, hI_im⟩ : ℍ).re), Real.dist_eq]
      simp [abs_of_pos (Real.log_pos ha)]
    exact (Real.log_le_log_iff (by linarith) (by linarith)).mp
      ((log_le_dist_uhp_mul (by linarith) ⟨Φ I, hΦ_maps hI_im⟩).trans (hsp.trans_eq hdist_a))
  exact le_antisymm (hle hl₂ hl₁ hm₂ hm₁) (hle hl₁ hl₂ hm₁ hm₂)

private lemma isFundamentalSet_smul_pos {Ω W : Set ℂ} {T₁ T₂ : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hT₁_maps : MapsTo T₁ Ω Ω) (hΩ_maps : MapsTo (fun w : ℂ ↦ (a : ℂ) * w) Ω Ω)
    (hΩ_inv : MapsTo (fun w : ℂ ↦ (a⁻¹ : ℂ) * w) Ω Ω)
    (hconj : ∀ w ∈ Ω, (a : ℂ) * T₁ w = T₂ ((a : ℂ) * w)) (hW : IsFundamentalSet T₁ Ω W) :
    IsFundamentalSet T₂ Ω ((fun w : ℂ ↦ (a : ℂ) * w) '' W) := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  let mulA : ℂ ≃ₜ ℂ :=
    { toFun := fun w ↦ (a : ℂ) * w, invFun := fun w ↦ (a⁻¹ : ℂ) * w
      left_inv := fun w ↦ by dsimp only; rw [← mul_assoc]; simp [ha.ne']
      right_inv := fun w ↦ by dsimp only; rw [← mul_assoc]; simp [ha.ne']
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  refine ⟨⟨?_, hW.isAbsorbingDomain.isConnected.image _ mulA.continuous.continuousOn, ?_, ?_, ?_⟩,
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hW.isAbsorbingDomain.isOpen
      hW.isSimplyConnected ((differentiableOn_const _).mul differentiableOn_id)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ ha0 h), ?_⟩
  · rw [show (fun w : ℂ ↦ (a : ℂ) * w) '' W = mulA.symm ⁻¹' W from mulA.image_eq_preimage_symm W]
    exact hW.isAbsorbingDomain.isOpen.preimage mulA.symm.continuous
  · rintro _ ⟨w, hw, rfl⟩; exact hΩ_maps (hW.isAbsorbingDomain.subset hw)
  · rintro _ ⟨w, hw, rfl⟩
    rw [← hconj w (hW.isAbsorbingDomain.subset hw)]
    exact mem_image_of_mem _ (hW.isAbsorbingDomain.mapsTo hw)
  · intro K hKc hKΩ
    obtain ⟨n, hn⟩ := hW.isAbsorbingDomain.exists_iterate_mapsTo
      (hKc.image (continuous_const.mul continuous_id))
      (by rintro _ ⟨w, hw, rfl⟩; exact hΩ_inv (hKΩ hw))
    have hT_it : ∀ m : ℕ, ∀ u ∈ Ω, T₂^[m] ((a : ℂ) * u) = (a : ℂ) * T₁^[m] u := fun m ↦ by
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro u hu; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih u hu]
        exact (hconj _ (hT₁_maps.iterate m hu)).symm
    refine ⟨n, fun w hw ↦ ?_⟩
    rw [show T₂^[n] w = (a : ℂ) * T₁^[n] ((a⁻¹ : ℂ) * w) by
      rw [← hT_it n _ (hΩ_inv (hKΩ hw)), ← mul_assoc]; simp [ha.ne']]
    exact mem_image_of_mem _ (hn (mem_image_of_mem _ hw))
  · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ heq
    rw [← hconj w₁ (hW.isAbsorbingDomain.subset hw₁),
      ← hconj w₂ (hW.isAbsorbingDomain.subset hw₂)] at heq
    rw [hW.injOn hw₁ hw₂ (mul_left_cancel₀ ha0 heq)]

private lemma hasCowenModel_add_iterate {g : ℂ → ℂ}
    (hmaps : MapsTo g (ball 0 1) (ball 0 1)) {Ω : Set ℂ} {s : ℝ}
    (hΩ_add : MapsTo (fun w : ℂ ↦ w + (s : ℂ)) Ω Ω)
    (hΩ_smul : ∀ {c : ℝ}, 0 < c → MapsTo (fun w : ℂ ↦ (c : ℂ) * w) Ω Ω)
    (hm : HasCowenModel g Ω (fun w ↦ w + (s : ℂ))) {k : ℕ} (hk : 1 ≤ k) :
    HasCowenModel (g^[k]) Ω (fun w ↦ w + (s : ℂ)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
  obtain ⟨V, hV, ψ, hψ_diff, hψ_maps, hψ_inj, hψV, hsemi⟩ := hm
  let ψ' : ℂ → ℂ := fun z ↦ (((k : ℝ)⁻¹ : ℝ) : ℂ) * ψ z
  refine ⟨V, hV.iterate hk, ψ', (differentiableOn_const _).mul hψ_diff,
    fun z hz ↦ by dsimp only [ψ']; exact hΩ_smul (inv_pos.mpr hk_pos) (hψ_maps hz),
    fun _ hz₁ _ hz₂ heq ↦ hψ_inj hz₁ hz₂
      (mul_left_cancel₀ (by push_cast; exact inv_ne_zero hk0) heq), ?_, ?_⟩
  · rw [show ψ' '' V = (fun w : ℂ ↦ (((k : ℝ)⁻¹ : ℝ) : ℂ) * w) '' (ψ '' V) by ext y; simp [ψ']]
    have hψV_it := hψV.iterate hk
    have hit_eq : (fun w : ℂ ↦ w + (s : ℂ))^[k] = fun w : ℂ ↦ w + (k : ℂ) * (s : ℂ) :=
      funext (iterate_add_const (s : ℂ) k)
    rw [hit_eq] at hψV_it
    exact isFundamentalSet_smul_pos (T₂ := fun w ↦ w + (s : ℂ)) (inv_pos.mpr hk_pos)
      (fun w hw ↦ (iterate_add_const (s : ℂ) k w).symm ▸ hΩ_add.iterate k hw)
      (hΩ_smul (inv_pos.mpr hk_pos))
      (fun w hw ↦ by rw [ofReal_inv, inv_inv]; exact hΩ_smul hk_pos hw)
      (fun w _ ↦ by push_cast; rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]) hψV_it
  · intro z hz; dsimp only [ψ']
    have hsc := @iterate_semiconjOn g (fun w ↦ w + (s : ℂ)) ψ (ball 0 1) hmaps hsemi k z hz
    rw [hsc, iterate_add_const (s : ℂ) k (ψ z)]
    push_cast; rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]

/-- **Iterate invariance of elliptic Cowen type**. -/
theorem hasCowenType_elliptic_iterate_iff {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {k : ℕ} (hk : 1 ≤ k) : HasCowenType (g^[k]) .elliptic ↔ HasCowenType g .elliptic := by
  constructor
  · rintro ⟨_, _, z₀, hz₀, hgkz₀⟩; refine ⟨hg, hmaps, ?_⟩
    by_contra hnofix; push Not at hnofix
    obtain ⟨p, ⟨hp_cl, hconv, hin, _⟩, _⟩ := denjoy_wolff hg hmaps fun hell ↦ by
      obtain ⟨_, _, w, hw, hgw⟩ := isEllipticAut_iff.mp hell; exact hnofix w hw hgw
    have hp_sph : p ∈ sphere (0 : ℂ) 1 := by
      rcases (mem_closedBall_zero_iff.mp hp_cl).lt_or_eq with hlt | heq
      · exact (hnofix p (mem_ball_zero_iff.mpr hlt) (hin (mem_ball_zero_iff.mpr hlt)).1).elim
      · exact mem_sphere_zero_iff_norm.mpr heq
    have hconst : ∀ m : ℕ, g^[k * m] z₀ = z₀ := fun m ↦ by
      rw [Function.iterate_mul]; exact (Function.IsFixedPt.iterate hgkz₀ m).eq
    have hmul_top : Tendsto (fun m : ℕ ↦ k * m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by nlinarith⟩
    have hp_eq : p = z₀ := tendsto_nhds_unique ((hconv.tendsto_at hz₀).comp hmul_top)
      (tendsto_const_nhds.congr fun m ↦ (hconst m).symm)
    exact (mem_ball_zero_iff.mp hz₀).ne (by rw [← hp_eq, mem_sphere_zero_iff_norm.mp hp_sph])
  · rintro ⟨_, _, z₀, hz₀, hgz₀⟩
    exact ⟨iterate_diffOn hg hmaps k, hmaps.iterate k, z₀, hz₀, Function.IsFixedPt.iterate hgz₀ k⟩

/-- **Iterate invariance of Cowen type (forward direction)**. -/
theorem HasCowenType.iterate {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {t : CowenType} (ht : HasCowenType g t) {k : ℕ} (hk : 1 ≤ k) : HasCowenType (g^[k]) t := by
  cases t with
  | elliptic => exact (hasCowenType_elliptic_iterate_iff hg hmaps hk).mpr ht
  | doublyParabolic =>
    simpa only [hasCowenType_doublyParabolic_iff, ofReal_one] using
      hasCowenModel_add_iterate hmaps (mapsTo_univ _ _) (fun _ ↦ mapsTo_univ _ _) ht hk
  | hyperbolic =>
    obtain ⟨l, hl, V, hV, ψ, hψ_diff, hψ_maps, hψ_inj, hψV, hsemi⟩ := ht
    have hmul_it : ∀ m : ℕ, ∀ w : ℂ, (fun u : ℂ ↦ (l : ℂ) * u)^[m] w = (l ^ m : ℝ) * w := fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ m ih => intro w; rw [Function.iterate_succ_apply', ih]; push_cast; ring
    refine ⟨l ^ k, one_lt_pow₀ hl (by omega), V, hV.iterate hk, ψ, hψ_diff, hψ_maps, hψ_inj,
      by simpa only [funext (hmul_it k)] using hψV.iterate hk, fun z hz ↦ ?_⟩
    have hsc := iterate_semiconjOn hmaps hsemi k z hz; rw [hsc, hmul_it k (ψ z)]
  | simplyParabolic =>
    obtain ⟨s, hs, hm⟩ := ht
    exact ⟨s, hs, hasCowenModel_add_iterate hmaps (uhp_add_real_mapsTo s)
      (fun hc ↦ uhp_mul_mapsTo hc) hm hk⟩

/-- **Iterate invariance of Cowen type (equality form)**. -/
theorem HasCowenType.eq_of_iterate {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {k : ℕ} (hk : 1 ≤ k) {t₁ t₂ : CowenType}
    (h₁ : HasCowenType g t₁) (h₂ : HasCowenType (g^[k]) t₂) : t₁ = t₂ :=
  (h₁.iterate hg hmaps hk).unique (hmaps.iterate k) h₂

/-- **Cowen's classification under iterates**. -/
theorem HasCowenType.iff_iterate {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1))
    {k : ℕ} (hk : 1 ≤ k) (hg_t : ∃ t', HasCowenType g t') (t : CowenType) :
    HasCowenType g t ↔ HasCowenType (g^[k]) t := by
  refine ⟨fun h ↦ h.iterate hg hmaps hk, fun h ↦ ?_⟩
  obtain ⟨t', ht'⟩ := hg_t; rwa [ht'.eq_of_iterate hg hmaps hk h] at ht'

end CowenClassification

/-! ### Section 5: Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma isFundamentalSet_ball_self {g : ℂ → ℂ}
    (hmaps : MapsTo g (ball 0 1) (ball 0 1)) (hinj : InjOn g (ball 0 1)) :
    IsFundamentalSet g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  ⟨⟨isOpen_ball, (convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩,
    Subset.rfl, hmaps, fun _ _ hKU ↦ ⟨0, fun _ hz ↦ hKU hz⟩⟩,
    (convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, mem_ball_self one_pos⟩, hinj⟩

private lemma isFundamentalSet_uhp_self {T : ℂ → ℂ}
    (hmaps : MapsTo T {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im}) (hinj : InjOn T {w : ℂ | 0 < w.im}) :
    IsFundamentalSet T {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} := by
  have hconv : Convex ℝ {w : ℂ | 0 < w.im} := fun _ hu _ hv a b ha hb hab ↦ by
    simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul] at hu hv ⊢
    rcases eq_or_lt_of_le ha with rfl | _
    · rw [show b = 1 by linarith]; linarith
    · nlinarith
  exact ⟨⟨isOpen_lt continuous_const Complex.continuous_im, hconv.isConnected ⟨I, by simp⟩,
    Subset.rfl, hmaps, fun _ _ hKU ↦ ⟨0, fun _ hz ↦ hKU hz⟩⟩,
    hconv.isSimplyConnected ⟨I, by simp⟩, hinj⟩

private lemma hasCowenModel_uhp_of_cayley {g T : ℂ → ℂ}
    (hT_maps : MapsTo T {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hT_inj : InjOn T {w : ℂ | 0 < w.im})
    (hg_eq : ∀ z ∈ ball (0 : ℂ) 1,
      (T (I * (1 + z) / (1 - z)) - I) / (T (I * (1 + z) / (1 - z)) + I) = g z) :
    HasCowenModel g {w : ℂ | 0 < w.im} T := by
  let ψ : ℂ → ℂ := fun z ↦ I * (1 + z) / (1 - z)
  have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [← hg_eq z hz]
    exact TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
      (hT_maps (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hz))
  have hsemi : ∀ z ∈ ball (0 : ℂ) 1, ψ (g z) = T (ψ z) := fun z hz ↦ by
    rw [← hg_eq z hz]
    exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg
        (hT_maps (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hz)).le)
  have hψ_inj := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.injOn
  refine ⟨ball 0 1, isFundamentalSet_ball_self hg_maps fun z₁ hz₁ z₂ hz₂ heq ↦
      hψ_inj hz₁ hz₂ (hT_inj (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hz₁)
        (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hz₂)
        (by rw [← hsemi z₁ hz₁, ← hsemi z₂ hz₂, heq])),
    ψ, differentiableOn_ballToUhp, TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo,
    hψ_inj, ?_, hsemi⟩
  rw [TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.image_eq]
  exact isFundamentalSet_uhp_self hT_maps hT_inj

/-- Positive witness for `IsAbsorbingDomain` and `IsFundamentalSet`. -/
theorem isFundamentalSet_half_mul :
    IsFundamentalSet (fun z : ℂ ↦ (1 / 2 : ℂ) * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  isFundamentalSet_ball_self
    (fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
      linarith [mem_ball_zero_iff.mp hz])
    (fun _ _ _ _ h ↦ mul_left_cancel₀ (by norm_num) h)

/-- Negative witness for `IsAbsorbingDomain` and `IsFundamentalSet`. -/
theorem not_isAbsorbingDomain_id_half_ball :
    ¬ IsAbsorbingDomain id (ball (0 : ℂ) 1) (ball (0 : ℂ) (1 / 2)) := fun h ↦ by
  obtain ⟨n, hn⟩ := h.exists_iterate_mapsTo isCompact_singleton
    (singleton_subset_iff.mpr (show (3 / 4 : ℂ) ∈ ball 0 1 by rw [mem_ball_zero_iff]; norm_num))
  have hmem := hn (mem_singleton (3 / 4 : ℂ)); simp at hmem; norm_num at hmem

/-- Positive witness for `.elliptic` (and negation of the three non-elliptic types). -/
theorem hasCowenType_half_mul_elliptic :
    HasCowenType (fun z : ℂ ↦ (1 / 2 : ℂ) * z) .elliptic ∧
    ¬ HasCowenType (fun z : ℂ ↦ (1 / 2 : ℂ) * z) .doublyParabolic ∧
    ¬ HasCowenType (fun z : ℂ ↦ (1 / 2 : ℂ) * z) .hyperbolic ∧
    ¬ HasCowenType (fun z : ℂ ↦ (1 / 2 : ℂ) * z) .simplyParabolic := by
  have hg : DifferentiableOn ℂ (fun z : ℂ ↦ (1 / 2 : ℂ) * z) (ball 0 1) :=
    (differentiableOn_const _).mul differentiableOn_id
  have hmaps := isFundamentalSet_half_mul.isAbsorbingDomain.mapsTo
  have hell : HasCowenType (fun z : ℂ ↦ (1 / 2 : ℂ) * z) .elliptic :=
    ⟨hg, hmaps, 0, mem_ball_self one_pos, by simp⟩
  exact ⟨hell, fun h ↦ absurd (hell.unique hmaps h) (by decide),
    fun h ↦ absurd (hell.unique hmaps h) (by decide),
    fun h ↦ absurd (hell.unique hmaps h) (by decide)⟩

/-- Positive witness for `.doublyParabolic`: `g z = (1 + z) / (3 - z)`. -/
theorem hasCowenType_doublyParabolic_witness :
    HasCowenType (fun z : ℂ ↦ (1 + z) / (3 - z)) .doublyParabolic := by
  let g : ℂ → ℂ := fun z ↦ (1 + z) / (3 - z)
  let ψ : ℂ → ℂ := fun z ↦ (1 + z) / (1 - z)
  have h3z : ∀ z ∈ ball (0 : ℂ) 1, (3 : ℂ) - z ≠ 0 := fun z hz h0 ↦ by
    have h1 := mem_ball_zero_iff.mp hz; rw [(sub_eq_zero.mp h0).symm] at h1; norm_num at h1
  have h1z : ∀ z ∈ ball (0 : ℂ) 1, (1 : ℂ) - z ≠ 0 := fun z hz h0 ↦ by
    have h1 := mem_ball_zero_iff.mp hz; rw [(sub_eq_zero.mp h0).symm] at h1; norm_num at h1
  have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr (h3z z hz)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    have hz_sq : z.re * z.re + z.im * z.im < 1 := by
      simpa [Complex.sq_norm, Complex.normSq_apply] using
        (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr (mem_ball_zero_iff.mp hz)
    simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, zero_add]
    rw [show (3 : ℂ).re = 3 by norm_num, show (3 : ℂ).im = 0 by norm_num]
    nlinarith [sq_nonneg z.im]
  have hsemi : ∀ z ∈ ball (0 : ℂ) 1, ψ (g z) = ψ z + 1 := fun z hz ↦ by
    dsimp only [g, ψ]
    have h1 : 1 + (1 + z) / (3 - z) = 4 / (3 - z) := by field_simp [h3z z hz]; ring
    have h2 : 1 - (1 + z) / (3 - z) = 2 * (1 - z) / (3 - z) := by field_simp [h3z z hz]; ring
    rw [h1, h2]; field_simp [h1z z hz, h3z z hz]; ring
  have hψ_inj : InjOn ψ (ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    dsimp only [ψ] at heq; rw [div_eq_div_iff (h1z z₁ hz₁) (h1z z₂ hz₂)] at heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination heq : 2 * (z₁ - z₂) = 0)).resolve_left two_ne_zero)
  have hψ_im : ψ '' ball (0 : ℂ) 1 = {w : ℂ | 0 < w.re} := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      have him := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hz
      change 0 < (I * (1 + z) / (1 - z)).im at him
      rwa [show I * (1 + z) / (1 - z) = I * ψ z by dsimp only [ψ]; ring,
        mul_im, I_re, zero_mul, I_im, one_mul, zero_add] at him
    · intro (hw : 0 < w.re)
      have hw1 : w + 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
      refine ⟨(w - 1) / (w + 1), ?_, by dsimp only [ψ]; field_simp [hw1]; ring⟩
      rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hw1),
        ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, sub_im, add_re, add_im, one_re, one_im, sub_zero, add_zero]; nlinarith
  have hR_conv : Convex ℝ {w : ℂ | 0 < w.re} := fun _ hu _ hv a b ha hb hab ↦ by
    simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] at hu hv ⊢
    rcases eq_or_lt_of_le ha with rfl | _
    · rw [show b = 1 by linarith]; linarith
    · nlinarith
  refine ⟨ball 0 1, isFundamentalSet_ball_self hg_maps fun z₁ hz₁ z₂ hz₂ heq ↦ by
      change g z₁ = g z₂ at heq
      exact hψ_inj hz₁ hz₂ (add_right_cancel (by rw [← hsemi z₁ hz₁, ← hsemi z₂ hz₂, heq])),
    ψ, (differentiableOn_const 1 |>.add differentiableOn_id).div
      (differentiableOn_const 1 |>.sub differentiableOn_id) h1z,
    fun _ _ ↦ mem_univ _, hψ_inj, ?_, hsemi⟩
  rw [hψ_im]
  refine ⟨⟨isOpen_lt continuous_const Complex.continuous_re, hR_conv.isConnected ⟨1, by simp⟩,
    subset_univ _, fun w (hw : 0 < w.re) ↦ by simp; linarith, fun K hKc _ ↦ ?_⟩,
    hR_conv.isSimplyConnected ⟨1, by simp⟩, fun _ _ _ _ h ↦ add_right_cancel h⟩
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_ball (0 : ℂ); obtain ⟨n, hn⟩ := exists_nat_gt (max R 0)
  refine ⟨n, fun z hz ↦ ?_⟩
  rw [show (fun w : ℂ ↦ w + 1)^[n] z = z + (n : ℂ) by simp [iterate_add_const 1 n z]]
  have hzR := mem_ball_zero_iff.mp (hR hz)
  have hre : -‖z‖ ≤ z.re := neg_le_of_neg_le (by linarith [abs_le.mp (Complex.abs_re_le_norm z)])
  change 0 < (z + (n : ℂ)).re; simp; linarith [le_max_left R 0]

/-- Positive witness for `.hyperbolic`: `g z = (1 + 3 * z) / (3 + z)`. -/
theorem hasCowenType_hyperbolic_witness :
    HasCowenType (fun z : ℂ ↦ (1 + 3 * z) / (3 + z)) .hyperbolic := by
  refine ⟨2, one_lt_two, hasCowenModel_uhp_of_cayley (uhp_mul_mapsTo two_pos)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ two_ne_zero h) fun z hz ↦ ?_⟩
  have h3z : (3 : ℂ) + z ≠ 0 := fun h0 ↦ by
    have h1 := mem_ball_zero_iff.mp hz; rw [eq_neg_of_add_eq_zero_right h0] at h1; norm_num at h1
  have h1z : (1 : ℂ) - z ≠ 0 := fun h0 ↦ by
    have h1 := mem_ball_zero_iff.mp hz; rw [(sub_eq_zero.mp h0).symm] at h1; norm_num at h1
  have hden : ((2 : ℝ) : ℂ) * (I * (1 + z) / (1 - z)) + I ≠ 0 := fun h0 ↦ by
    have him := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hz
    change 0 < (I * (1 + z) / (1 - z)).im at him
    have := congrArg Complex.im h0; simp at this; linarith
  push_cast at hden ⊢
  rw [div_eq_div_iff hden h3z]
  field_simp [h1z]; ring

/-- Positive witness for `.simplyParabolic`: `g z = (1 + (2 * I - 1) * z) / (1 + 2 * I - z)`. -/
theorem hasCowenType_simplyParabolic_witness :
    HasCowenType (fun z : ℂ ↦ (1 + (2 * I - 1) * z) / (1 + 2 * I - z)) .simplyParabolic := by
  refine ⟨1, Or.inl rfl, hasCowenModel_uhp_of_cayley (uhp_add_real_mapsTo 1)
    (fun _ _ _ _ h ↦ add_right_cancel h) fun z hz ↦ ?_⟩
  have hden : (1 : ℂ) + 2 * I - z ≠ 0 := fun h0 ↦ by
    have hlt := (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr (mem_ball_zero_iff.mp hz)
    rw [(sub_eq_zero.mp h0).symm, Complex.sq_norm, Complex.normSq_apply] at hlt; norm_num at hlt
  have h1z : (1 : ℂ) - z ≠ 0 := fun h0 ↦ by
    have h1 := mem_ball_zero_iff.mp hz; rw [(sub_eq_zero.mp h0).symm] at h1; norm_num at h1
  have hden' : I * (1 + z) / (1 - z) + ((1 : ℝ) : ℂ) + I ≠ 0 := fun h0 ↦ by
    have him := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hz
    change 0 < (I * (1 + z) / (1 - z)).im at him
    have := congrArg Complex.im h0; simp at this; linarith
  push_cast at hden' ⊢; field_simp [h1z, hden, hden']; ring

end Witnesses

end Complex
