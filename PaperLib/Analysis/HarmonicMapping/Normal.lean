module

public import Mathlib.Topology.UniformSpace.Equicontinuity
public import PaperLib.Analysis.HarmonicMapping.Elliptic
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Length
public import TauCeti.Analysis.Normed.Group.LocallyBounded
public import TauCeti.MeasureTheory.Integral.PolarCoord

import PaperLib.Analysis.Complex.UnivalentDistortion.ConvexUnivalence
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Density
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Clunie--Sheil-Small Convexity, Colonna Bloch Identity, and Harmonic Montel Compactness

This module develops four reusable pillars of planar harmonic mapping theory on top of
`PaperLib.Analysis.HarmonicMapping.{Basic,Elliptic}`,
`PaperLib.Analysis.UnivalentFunctions.CloseToConvex`,
`PaperLib.Analysis.Complex.UnivalentDistortion.ConvexUnivalence`, and `TauCeti`'s
hyperbolic-length, polar-integration, and harmonic gradient-estimate libraries:

1. **Clunie--Sheil-Small convex-analytic univalence corollary (1984)**: specializes
   `Complex.injOn_add_conj_of_convex_image` to `h ∈ Complex.IsConvexOfOrder α` for `0 ≤ α`
   (`Complex.injOn_add_conj_ball_of_isConvexOfOrder`).
2. **Planar harmonic Bloch seminorm and Colonna's hyperbolic Lipschitz theorem (1989)**: defines
   `Complex.harmonicBlochSeminorm`, `Complex.IsHarmonicBlochBoundedBy`,
   `Complex.hyperbolicLipschitzSeminorm`, and `Complex.IsHyperbolicLipschitzWith` on
   `Metric.ball (0 : ℂ) 1`, and proves that for every `C¹` (in particular harmonic) planar mapping
   `f`, the Bloch seminorm $\sup_{z \in \mathbb{D}} (1 - |z|^2)\Lambda_f(z)$ coincides with the
   hyperbolic Lipschitz seminorm
   $\sup_{z \neq \xi \in \mathbb{D}} |f(z) - f(\xi)| / \mathcal{Q}(z, \xi)$
   with respect to `TauCeti.hyperbolicDist`
   (`Complex.harmonicBlochSeminorm_eq_hyperbolicLipschitzSeminorm`).
3. **Montel's compactness and selection theorem for planar harmonic mappings**: proves
   equicontinuity, compact-open relative compactness
   (`Complex.isCompact_closure_range_of_isLocallyBoundedOn_harmonicOnNhd`), the equivalence with
   `TauCeti.IsLocallyBoundedOn`, and sequential locally uniform extraction with harmonic limit
   (`Complex.exists_subseq_tendstoLocallyUniformlyOn_harmonicOnNhd`).
4. **Polar Jacobian area formulas**: proves the polar integral formula for `complexJacobian` on
   closed balls and on open balls (`Complex.setIntegral_complexJacobian_closedBall`,
   `Complex.setIntegral_complexJacobian_ball`).

## Main declarations

* `Complex.injOn_add_conj_ball_of_isConvexOfOrder`: Clunie--Sheil-Small univalence theorem for
  sense-preserving harmonic mappings whose analytic part belongs to `Complex.IsConvexOfOrder α`
  (`0 ≤ α`).
* `Complex.harmonicBlochSeminorm`, `Complex.IsHarmonicBlochBoundedBy`,
  `Complex.hyperbolicLipschitzSeminorm`, `Complex.IsHyperbolicLipschitzWith`,
  `Complex.isHarmonicBlochBoundedBy_iff_isHyperbolicLipschitzWith`,
  `Complex.harmonicBlochSeminorm_eq_hyperbolicLipschitzSeminorm`: planar harmonic Bloch seminorm
  and Colonna's hyperbolic Lipschitz characterization.
* `Complex.equicontinuousOn_of_isLocallyBoundedOn_harmonicOnNhd`,
  `Complex.isCompact_closure_range_of_isLocallyBoundedOn_harmonicOnNhd`,
  `Complex.isCompact_closure_range_iff_isLocallyBoundedOn_harmonicOnNhd`,
  `Complex.exists_subseq_tendstoLocallyUniformlyOn_harmonicOnNhd`: harmonic Montel normal-family
  theorems.
* `Complex.setIntegral_complexJacobian_closedBall`, `Complex.setIntegral_complexJacobian_ball`:
  polar complex-Jacobian area integrals on closed and open discs.

## References

* B. K. Chinahara, P. Gochhayat, S. Maharana, *A subclass of harmonic univalent mappings with a
  restricted analytic part*, arXiv:1809.05251 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace MeasureTheory Metric Module Real Set
open scoped ComplexConjugate NNReal Topology

/-! ### 1. Clunie--Sheil-Small univalence theorem for convex analytic part -/

section ClunieSheilSmall

private lemma isConvexAnalytic_of_isConvexOfOrder {α : ℝ} (hα : 0 ≤ α) {h : ℂ → ℂ}
    (hh : IsConvexOfOrder α h) : IsConvexAnalytic h := by
  rw [← isConvexOfOrder_zero_iff_isConvexAnalytic, isConvexOfOrder_iff]
  exact ⟨hh.isNormalizedAnalytic, fun _ hz ↦ hh.deriv_ne_zero hz,
    fun _ hz ↦ hα.trans_lt (hh.re_one_add_mul_deriv_div_gt hz)⟩

/-- **Clunie--Sheil-Small univalence for `IsConvexOfOrder`:** if `0 ≤ α`, `h ∈ IsConvexOfOrder α`,
`g` is holomorphic on `Metric.ball (0 : ℂ) 1`, and `f = h + conj g` is sense-preserving on
`Metric.ball (0 : ℂ) 1`, then `f` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_add_conj_ball_of_isConvexOfOrder {α : ℝ} (hα : 0 ≤ α) {h g : ℂ → ℂ}
    (hh : IsConvexOfOrder α h) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hsense : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball 0 1)) :
    Set.InjOn (fun z ↦ h z + conj (g z)) (ball 0 1) := by
  have hconv : IsConvexAnalytic h := isConvexAnalytic_of_isConvexOfOrder hα hh
  have hlt : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖ :=
    (isSensePreservingOn_add_conj_iff
      (fun z hz ↦ hconv.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz))
      (fun z hz ↦ hg.differentiableAt (isOpen_ball.mem_nhds hz))).mp hsense
  exact injOn_add_conj_of_convex_image isOpen_ball hconv.isNormalizedAnalytic.differentiableOn hg
    hconv.isSchlicht.injOn hconv.convex_image_ball hlt

end ClunieSheilSmall

/-! ### 2. Planar harmonic Bloch seminorm and Colonna's hyperbolic Lipschitz theorem -/

section ColonnaLipschitz

/-- The planar harmonic Bloch seminorm
$\mathcal{B}_f = \sup_{z \in B(0,1)} (1 - |z|^2)\Lambda_f(z)$ on the open unit disc
`Metric.ball (0 : ℂ) 1`. -/
noncomputable def harmonicBlochSeminorm (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * maxDirectionalStretch f z) '' ball (0 : ℂ) 1)

/-- Definitional formula for `Complex.harmonicBlochSeminorm`. -/
lemma harmonicBlochSeminorm_def (f : ℂ → ℂ) :
    harmonicBlochSeminorm f =
      sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * maxDirectionalStretch f z) '' ball (0 : ℂ) 1) := rfl

/-- `f : ℂ → ℂ` has harmonic Bloch seminorm bounded by `A : ℝ` on `Metric.ball (0 : ℂ) 1` if
`(1 - ‖z‖ ^ 2) * maxDirectionalStretch f z ≤ A` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsHarmonicBlochBoundedBy (f : ℂ → ℂ) (A : ℝ) : Prop :=
  ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * maxDirectionalStretch f z ≤ A

/-- Definitional characterization of `Complex.IsHarmonicBlochBoundedBy`. -/
@[simp, grind =]
lemma isHarmonicBlochBoundedBy_iff {f : ℂ → ℂ} {A : ℝ} :
    IsHarmonicBlochBoundedBy f A ↔
      ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * maxDirectionalStretch f z ≤ A := Iff.rfl

/-- Any harmonic Bloch bound `A` is nonnegative. -/
lemma IsHarmonicBlochBoundedBy.nonneg {f : ℂ → ℂ} {A : ℝ}
    (hA : IsHarmonicBlochBoundedBy f A) : 0 ≤ A := by
  have h0 := hA 0 (mem_ball_self one_pos)
  have hnn := maxDirectionalStretch_nonneg f 0
  simpa using hnn.trans (by simpa using h0)

/-- Equivalence between `IsHarmonicBlochBoundedBy f A` and `BddAbove` plus
`harmonicBlochSeminorm f ≤ A`. -/
theorem isHarmonicBlochBoundedBy_iff_bddAbove_and_le {f : ℂ → ℂ} {A : ℝ} :
    IsHarmonicBlochBoundedBy f A ↔
      BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * maxDirectionalStretch f z) '' ball (0 : ℂ) 1) ∧
        harmonicBlochSeminorm f ≤ A := by
  have hne :
      ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * maxDirectionalStretch f z) '' ball (0 : ℂ) 1).Nonempty :=
    ⟨_, 0, mem_ball_self one_pos, rfl⟩
  constructor
  · intro hA
    have hbdd :
        BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * maxDirectionalStretch f z) '' ball (0 : ℂ) 1) :=
      ⟨A, by rintro _ ⟨z, hz, rfl⟩; exact hA z hz⟩
    exact ⟨hbdd, csSup_le hne fun _ ⟨z, hz, hval⟩ ↦ hval ▸ hA z hz⟩
  · rintro ⟨hbdd, hle⟩ z hz
    exact (le_csSup hbdd ⟨z, hz, rfl⟩).trans hle

/-- The hyperbolic Lipschitz seminorm
$\sup_{z, \xi \in B(0,1),\, z \neq \xi} |f(z) - f(\xi)| / \mathcal{Q}(z, \xi)$ with respect to the
Poincar\'e distance `TauCeti.hyperbolicDist`. -/
noncomputable def hyperbolicLipschitzSeminorm (f : ℂ → ℂ) : ℝ :=
  sSup ((fun p : ℂ × ℂ ↦ ‖f p.1 - f p.2‖ / TauCeti.hyperbolicDist p.1 p.2) ''
    {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ ball (0 : ℂ) 1 ∧ p.1 ≠ p.2})

/-- Definitional formula for `Complex.hyperbolicLipschitzSeminorm`. -/
lemma hyperbolicLipschitzSeminorm_def (f : ℂ → ℂ) :
    hyperbolicLipschitzSeminorm f =
      sSup ((fun p : ℂ × ℂ ↦ ‖f p.1 - f p.2‖ / TauCeti.hyperbolicDist p.1 p.2) ''
        {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ ball (0 : ℂ) 1 ∧ p.1 ≠ p.2}) := rfl

/-- `f : ℂ → ℂ` is `A`-Lipschitz on `Metric.ball (0 : ℂ) 1` with respect to
`TauCeti.hyperbolicDist` if `‖f z - f ξ‖ ≤ A * TauCeti.hyperbolicDist z ξ` for all
`z, ξ ∈ Metric.ball (0 : ℂ) 1` (for `A ≥ 0`). -/
def IsHyperbolicLipschitzWith (f : ℂ → ℂ) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ z ∈ ball (0 : ℂ) 1, ∀ ξ ∈ ball (0 : ℂ) 1,
    ‖f z - f ξ‖ ≤ A * TauCeti.hyperbolicDist z ξ

/-- Definitional characterization of `Complex.IsHyperbolicLipschitzWith`. -/
@[simp, grind =]
lemma isHyperbolicLipschitzWith_iff {f : ℂ → ℂ} {A : ℝ} :
    IsHyperbolicLipschitzWith f A ↔
      0 ≤ A ∧ ∀ z ∈ ball (0 : ℂ) 1, ∀ ξ ∈ ball (0 : ℂ) 1,
        ‖f z - f ξ‖ ≤ A * TauCeti.hyperbolicDist z ξ := Iff.rfl

private lemma hyperbolicDist_pos_of_mem_ball_of_ne {z ξ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hξ : ξ ∈ ball (0 : ℂ) 1) (hne : z ≠ ξ) :
    0 < TauCeti.hyperbolicDist z ξ := by
  have hle : 0 ≤ TauCeti.hyperbolicDist z ξ := TauCeti.hyperbolicDist_nonneg z ξ
  have hne0 : TauCeti.hyperbolicDist z ξ ≠ 0 :=
    mt (TauCeti.hyperbolicDist_eq_zero_iff_of_mem_ball hz hξ).mp hne
  exact lt_of_le_of_ne hle hne0.symm

/-- Equivalence between `IsHyperbolicLipschitzWith f A` and `BddAbove` of the hyperbolic difference
quotients plus `hyperbolicLipschitzSeminorm f ≤ A`. -/
theorem isHyperbolicLipschitzWith_iff_bddAbove_and_le {f : ℂ → ℂ} {A : ℝ} :
    IsHyperbolicLipschitzWith f A ↔
      0 ≤ A ∧
        BddAbove ((fun p : ℂ × ℂ ↦ ‖f p.1 - f p.2‖ / TauCeti.hyperbolicDist p.1 p.2) ''
          {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ ball (0 : ℂ) 1 ∧ p.1 ≠ p.2}) ∧
        hyperbolicLipschitzSeminorm f ≤ A := by
  let Q : Set ℝ := (fun p : ℂ × ℂ ↦ ‖f p.1 - f p.2‖ / TauCeti.hyperbolicDist p.1 p.2) ''
    {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ ball (0 : ℂ) 1 ∧ p.1 ≠ p.2}
  have h12 : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hne_set : Q.Nonempty :=
    ⟨_, (0, (1 / 2 : ℝ)), ⟨mem_ball_self one_pos, h12, by norm_num⟩, rfl⟩
  constructor
  · rintro ⟨hA0, hlip⟩
    have hbdd : BddAbove Q := by
      refine ⟨A, ?_⟩
      rintro _ ⟨⟨z, ξ⟩, ⟨hz, hξ, hne⟩, rfl⟩
      dsimp only
      rw [div_le_iff₀ (hyperbolicDist_pos_of_mem_ball_of_ne hz hξ hne)]
      exact hlip z hz ξ hξ
    refine ⟨hA0, hbdd, csSup_le hne_set ?_⟩
    rintro _ ⟨⟨z, ξ⟩, ⟨hz, hξ, hne⟩, rfl⟩
    dsimp only
    rw [div_le_iff₀ (hyperbolicDist_pos_of_mem_ball_of_ne hz hξ hne)]
    exact hlip z hz ξ hξ
  · rintro ⟨hA0, hbdd, hle⟩
    refine ⟨hA0, fun z hz ξ hξ ↦ ?_⟩
    by_cases hne : z = ξ
    · subst hne
      simp only [sub_self, norm_zero, TauCeti.hyperbolicDist_self, mul_zero, le_rfl]
    · have hpos := hyperbolicDist_pos_of_mem_ball_of_ne hz hξ hne
      rw [← div_le_iff₀ hpos]
      exact (le_csSup hbdd ⟨(z, ξ), ⟨hz, hξ, hne⟩, rfl⟩).trans hle

/-- **Colonna's equivalence (bounded form, 1989):** for any `C¹` planar mapping `f : ℂ → ℂ` on
`Metric.ball (0 : ℂ) 1` (in particular any harmonic mapping), `(1 - ‖z‖^2) * Λ_f(z) ≤ A` on
`Metric.ball (0 : ℂ) 1` if and only if `f` is `A`-Lipschitz with respect to
`TauCeti.hyperbolicDist`. -/
theorem isHarmonicBlochBoundedBy_iff_isHyperbolicLipschitzWith {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1)) {A : ℝ} :
    IsHarmonicBlochBoundedBy f A ↔ IsHyperbolicLipschitzWith f A := by
  constructor
  · intro hA
    refine ⟨hA.nonneg, fun z hz ξ hξ ↦ ?_⟩
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hξ1 : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
    obtain ⟨r, γ, γ', hr, hγ_cont, hγ_deriv, hγ'_cont, hγ_mem, hγ0, hγr, hlen⟩ :=
      TauCeti.exists_hyperbolicLength_eq_hyperbolicDist hξ1 hz1
    have hγ_ball : ∀ t ∈ Icc 0 r, γ t ∈ ball (0 : ℂ) 1 :=
      fun t ht ↦ mem_ball_zero_iff.mpr (hγ_mem t ht)
    have hf_diff : ∀ y ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ f y := fun y hy ↦
      ((hf y hy).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt one_ne_zero
    let u : ℝ → ℂ := f ∘ γ
    have hu_cont : ContinuousOn u (uIcc 0 r) := by
      rw [uIcc_of_le hr]
      exact hf.continuousOn.comp hγ_cont hγ_ball
    have hu_diff : DifferentiableOn ℝ u (uIoo 0 r) := by
      rw [uIoo_of_le hr]
      intro t ht
      exact ((hf_diff _ (hγ_ball t (Ioo_subset_Icc_self ht))).comp t
        (hγ_deriv t ht).differentiableAt).differentiableWithinAt
    let ρA : ℂ → ℝ := fun w ↦ A * (1 - ‖w‖ ^ 2)⁻¹
    have hbound : ∀ t ∈ uIoo 0 r, ‖deriv u t‖ ≤ ρA (γ t) * ‖deriv γ t‖ := by
      rw [uIoo_of_le hr]
      intro t ht
      have ht_cl : t ∈ Icc 0 r := Ioo_subset_Icc_self ht
      have hγt_ball : γ t ∈ ball (0 : ℂ) 1 := hγ_ball t ht_cl
      have hchain : HasDerivAt u (fderiv ℝ f (γ t) (γ' t)) t :=
        (hf_diff _ hγt_ball).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)
      rw [hchain.deriv, (hγ_deriv t ht).deriv]
      have hop := (fderiv ℝ f (γ t)).le_opNorm (γ' t)
      rw [norm_fderiv_eq_maxDirectionalStretch] at hop
      have hden_pos : 0 < 1 - ‖γ t‖ ^ 2 := by nlinarith [hγ_mem t ht_cl, norm_nonneg (γ t)]
      have hstr : maxDirectionalStretch f (γ t) ≤ A * (1 - ‖γ t‖ ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hden_pos, mul_comm]
        exact hA (γ t) hγt_ball
      exact hop.trans (mul_le_mul_of_nonneg_right hstr (norm_nonneg _))
    have hint_base : IntervalIntegrable (fun t ↦ (1 - ‖γ t‖ ^ 2)⁻¹ * ‖deriv γ t‖) volume 0 r := by
      have hγu : ContinuousOn γ (uIcc 0 r) := by rwa [uIcc_of_le hr]
      have hγ'u : ContinuousOn γ' (uIcc 0 r) := by rwa [uIcc_of_le hr]
      have hderivu : ∀ t ∈ uIoo 0 r, HasDerivAt γ (γ' t) t := by rwa [uIoo_of_le hr]
      have hmemu : ∀ t ∈ uIcc 0 r, ‖γ t‖ < 1 := by rwa [uIcc_of_le hr]
      simpa only [div_eq_inv_mul] using
        TauCeti.intervalIntegrable_norm_deriv_div_one_sub_norm_sq hγu hγ'u hderivu hmemu
    have hint : IntervalIntegrable (fun t ↦ ρA (γ t) * ‖deriv γ t‖) volume 0 r := by
      have heq : (fun t ↦ ρA (γ t) * ‖deriv γ t‖) =
          fun t ↦ A * ((1 - ‖γ t‖ ^ 2)⁻¹ * ‖deriv γ t‖) := funext fun t ↦ by dsimp [ρA]; ring
      rw [heq]
      exact hint_base.const_mul A
    have hdisp := TauCeti.norm_sub_le_densityLength (ρ := ρA) (γ := γ)
      hu_cont hu_diff (.of_forall hbound) hint
    have hdlen : TauCeti.densityLength ρA γ 0 r = A * TauCeti.hyperbolicLength γ 0 r := by
      have hhl : TauCeti.hyperbolicLength γ 0 r =
          ∫ t in (0 : ℝ)..r, (1 - ‖γ t‖ ^ 2)⁻¹ * ‖deriv γ t‖ := by
        rw [TauCeti.hyperbolicLength_def, uIcc_of_le hr, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hr]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [div_eq_inv_mul]
      rw [TauCeti.densityLength_eq_intervalIntegral ρA γ hr, hhl,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [ρA]
      ring
    simpa only [u, Function.comp_apply, hγr, hγ0, hdlen, hlen, TauCeti.hyperbolicDist_comm]
      using hdisp
  · rintro ⟨_, hlip⟩ z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hden_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    obtain ⟨v, hv_sph, hv_val⟩ := (isGreatest_norm_fderiv_sphere_one f z).1
    dsimp only at hv_val
    rw [mem_sphere_zero_iff_norm] at hv_sph
    have hf_at : HasFDerivAt f (fderiv ℝ f z) z :=
      (((hf z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    let φ : ℝ → ℂ := fun t ↦ z + t • v
    have hφ0 : φ 0 = z := by simp [φ]
    have hφ_deriv : HasDerivAt (f ∘ φ) (fderiv ℝ f z v) 0 := by
      have hlin : HasDerivAt φ v 0 := by
        refine (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z).congr_deriv ?_
        exact one_smul ℝ v
      have hf_at0 : HasFDerivAt f (fderiv ℝ f z) (φ 0) := by rwa [hφ0]
      exact hf_at0.comp_hasDerivAt (0 : ℝ) hlin
    have hslope : Tendsto (fun t : ℝ ↦ ‖f (φ t) - f z‖ / t) (𝓝[>] 0) (𝓝 (‖fderiv ℝ f z v‖)) := by
      have h2 := hφ_deriv.tendsto_slope_zero_right.norm
      refine h2.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
      simp only [Function.comp_apply, zero_add, hφ0]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
    have hφ_nhds : Tendsto φ (𝓝[>] 0) (𝓝[≠] z) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun t (ht : 0 < t) h ↦ ?_⟩
      · have hc : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
        exact hφ0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · exfalso
        have htv : t • v = 0 := add_eq_left.mp (mem_singleton_iff.mp h)
        have hnorm0 : |t| * ‖v‖ = 0 := by simpa [norm_smul] using congrArg norm htv
        rw [hv_sph, mul_one, abs_of_pos ht] at hnorm0
        exact ht.ne' hnorm0
    have hhyp : Tendsto (fun t : ℝ ↦ TauCeti.hyperbolicDist z (φ t) / t) (𝓝[>] 0)
        (𝓝 ((1 - ‖z‖ ^ 2)⁻¹)) := by
      have h1 := (TauCeti.tendsto_hyperbolicDist_div_norm_sub hz1).comp hφ_nhds
      refine h1.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
      dsimp only [Function.comp_apply, φ]
      rw [add_sub_cancel_left, norm_smul, hv_sph, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    have hφ_ball : ∀ᶠ t : ℝ in 𝓝[>] 0, φ t ∈ ball (0 : ℂ) 1 := by
      have hc : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
      exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
        (hφ0.symm ▸ isOpen_ball.mem_nhds hz)
    have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ‖f (φ t) - f z‖ / t ≤ A * (TauCeti.hyperbolicDist z (φ t) / t) := by
      filter_upwards [self_mem_nhdsWithin, hφ_ball] with t (ht : 0 < t) hφB
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ ht.le
      simpa [norm_sub_rev, TauCeti.hyperbolicDist_comm] using hlip z hz (φ t) hφB
    have hlim_le : ‖fderiv ℝ f z v‖ ≤ A * (1 - ‖z‖ ^ 2)⁻¹ :=
      le_of_tendsto_of_tendsto hslope (hhyp.const_mul A) hle_ev
    rw [hv_val, ← div_eq_mul_inv, le_div_iff₀ hden_pos, mul_comm] at hlim_le
    exact hlim_le

/-- **Colonna's Bloch-constant identity (1989):** for every `C¹` mapping `f : ℂ → ℂ` on
`Metric.ball (0 : ℂ) 1` (in particular every planar harmonic mapping), the Bloch seminorm
`harmonicBlochSeminorm f` equals the hyperbolic Lipschitz seminorm
`hyperbolicLipschitzSeminorm f` (including when both are `0` in the unbounded case). -/
theorem harmonicBlochSeminorm_eq_hyperbolicLipschitzSeminorm {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1)) :
    harmonicBlochSeminorm f = hyperbolicLipschitzSeminorm f := by
  let S₁ : Set ℝ := (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * maxDirectionalStretch f z) '' ball (0 : ℂ) 1
  let S₂ : Set ℝ := (fun p : ℂ × ℂ ↦ ‖f p.1 - f p.2‖ / TauCeti.hyperbolicDist p.1 p.2) ''
    {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ ball (0 : ℂ) 1 ∧ p.1 ≠ p.2}
  have h12 : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hne₂ : S₂.Nonempty := ⟨_, (0, (1 / 2 : ℝ)), ⟨mem_ball_self one_pos, h12, by norm_num⟩, rfl⟩
  have hbdd_iff : BddAbove S₁ ↔ BddAbove S₂ := by
    constructor
    · rintro ⟨A, hA⟩
      have hB : IsHarmonicBlochBoundedBy f A := fun z hz ↦ hA ⟨z, hz, rfl⟩
      exact (isHyperbolicLipschitzWith_iff_bddAbove_and_le.mp
        ((isHarmonicBlochBoundedBy_iff_isHyperbolicLipschitzWith hf).mp hB)).2.1
    · rintro ⟨A, hA⟩
      let A' : ℝ := max A 0
      have hlip : IsHyperbolicLipschitzWith f A' :=
        isHyperbolicLipschitzWith_iff_bddAbove_and_le.mpr
          ⟨le_max_right A 0, ⟨A, hA⟩, csSup_le hne₂ fun _ hx ↦ (hA hx).trans (le_max_left A 0)⟩
      exact (isHarmonicBlochBoundedBy_iff_bddAbove_and_le.mp
        ((isHarmonicBlochBoundedBy_iff_isHyperbolicLipschitzWith hf).mpr hlip)).1
  by_cases hbdd₁ : BddAbove S₁
  · have hbdd₂ : BddAbove S₂ := hbdd_iff.mp hbdd₁
    apply le_antisymm
    · have h0 : 0 ≤ sSup S₂ := by
        have hpos := hyperbolicDist_pos_of_mem_ball_of_ne (mem_ball_self one_pos) h12 (by norm_num)
        have hnn : 0 ≤ ‖f 0 - f (1 / 2 : ℝ)‖ / TauCeti.hyperbolicDist 0 (1 / 2 : ℝ) :=
          div_nonneg (norm_nonneg _) hpos.le
        exact hnn.trans
          (le_csSup hbdd₂ ⟨(0, (1 / 2 : ℝ)), ⟨mem_ball_self one_pos, h12, by norm_num⟩, rfl⟩)
      have hlip : IsHyperbolicLipschitzWith f (sSup S₂) :=
        isHyperbolicLipschitzWith_iff_bddAbove_and_le.mpr ⟨h0, hbdd₂, le_rfl⟩
      rw [← hyperbolicLipschitzSeminorm_def] at hlip
      exact (isHarmonicBlochBoundedBy_iff_bddAbove_and_le.mp
        ((isHarmonicBlochBoundedBy_iff_isHyperbolicLipschitzWith hf).mpr hlip)).2
    · have hB : IsHarmonicBlochBoundedBy f (harmonicBlochSeminorm f) :=
        isHarmonicBlochBoundedBy_iff_bddAbove_and_le.mpr ⟨hbdd₁, le_rfl⟩
      exact (isHyperbolicLipschitzWith_iff_bddAbove_and_le.mp
        ((isHarmonicBlochBoundedBy_iff_isHyperbolicLipschitzWith hf).mp hB)).2.2
  · have hbdd₂ : ¬ BddAbove S₂ := mt hbdd_iff.mpr hbdd₁
    rw [harmonicBlochSeminorm_def, hyperbolicLipschitzSeminorm_def,
      Real.sSup_of_not_bddAbove hbdd₁, Real.sSup_of_not_bddAbove hbdd₂]

/-- Positive witness: `harmonicBlochSeminorm id = 1`. -/
theorem harmonicBlochSeminorm_id : harmonicBlochSeminorm id = 1 := by
  have hB : IsHarmonicBlochBoundedBy id 1 := fun z _ ↦ by
    rw [maxDirectionalStretch_apply, planarWirtingerDeriv_id', planarWirtingerDerivBar_id',
      norm_one, norm_zero, add_zero, mul_one]
    nlinarith [norm_nonneg z]
  apply le_antisymm
  · exact (isHarmonicBlochBoundedBy_iff_bddAbove_and_le.mp hB).2
  · have hbdd := (isHarmonicBlochBoundedBy_iff_bddAbove_and_le.mp hB).1
    refine le_csSup hbdd ⟨0, mem_ball_self one_pos, ?_⟩
    simp [maxDirectionalStretch_apply]

/-- Negative witness: `z ↦ 2 * z` is not harmonic-Bloch bounded by `1`. -/
theorem not_isHarmonicBlochBoundedBy_two_mul_id :
    ¬ IsHarmonicBlochBoundedBy (fun z : ℂ ↦ 2 * z) 1 := by
  intro h
  have h0 := h 0 (mem_ball_self one_pos)
  have hd : planarWirtingerDeriv (fun z : ℂ ↦ (2 : ℂ) * z) 0 = 2 :=
    planarWirtingerDeriv_of_hasDerivAt (((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).congr_deriv
      (mul_one 2))
  have hdb : planarWirtingerDerivBar (fun z : ℂ ↦ (2 : ℂ) * z) 0 = 0 :=
    planarWirtingerDerivBar_of_hasDerivAt ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ))
  rw [maxDirectionalStretch_apply, hd, hdb] at h0
  norm_num at h0

end ColonnaLipschitz

/-! ### 3. Montel's compactness and selection theorem for planar harmonic mappings -/

section HarmonicMontel

private lemma exists_pos_closedBall_three_mul_subset_open {U : Set ℂ} (hU : IsOpen U) {z : ℂ}
    (hz : z ∈ U) : ∃ r > 0, closedBall z (3 * r) ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU z hz
  refine ⟨δ / 4, by positivity, fun w hw ↦ hδU ?_⟩
  rw [mem_ball]
  linarith [mem_closedBall.mp hw]

/-- **Equicontinuity of locally bounded planar harmonic families:** any locally bounded family of
harmonic mappings `F : ι → ℂ → ℂ` on an open set `Ω ⊆ ℂ` is equicontinuous on `Ω`. -/
theorem equicontinuousOn_of_isLocallyBoundedOn_harmonicOnNhd {ι : Type*} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) {F : ι → ℂ → ℂ} (hF : ∀ i, HarmonicOnNhd (F i) Ω)
    (hb : TauCeti.IsLocallyBoundedOn F Ω) : EquicontinuousOn F Ω := by
  intro z₀ hz₀
  refine EquicontinuousAt.equicontinuousWithinAt ?_ Ω
  obtain ⟨r, hr, hsub⟩ := exists_pos_closedBall_three_mul_subset_open hΩ hz₀
  obtain ⟨M, hM⟩ := TauCeti.isLocallyBoundedOn_def.mp hb _ hsub (isCompact_closedBall z₀ (3 * r))
  let C : ℝ := 2 ^ finrank ℝ ℂ * finrank ℝ ℂ * max M 0 / r
  refine Metric.equicontinuousAt_of_continuity_modulus (fun z ↦ C * dist z₀ z) ?_ F ?_
  · have hc : Continuous fun z : ℂ ↦ C * dist z₀ z :=
      continuous_const.mul (continuous_const.dist continuous_id)
    simpa using hc.tendsto z₀
  · filter_upwards [ball_mem_nhds z₀ hr] with z hz i
    have hcl_z₀ : closedBall z₀ r ⊆ Ω := fun w hw ↦
      hsub (closedBall_subset_closedBall (by linarith) hw)
    have hcl_z : closedBall z r ⊆ Ω := fun w hw ↦ hsub (by
      rw [mem_closedBall] at hw ⊢
      linarith [mem_ball.mp hz, dist_triangle w z z₀])
    have hbound : ∀ w ∈ ball z₀ r ∪ ball z r, ‖F i w‖ ≤ max M 0 := by
      intro w hw
      refine (hM i w ?_).trans (le_max_left M 0)
      rcases hw with hw₀ | hw₁
      · exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw₀)
      · rw [mem_closedBall]
        linarith [mem_ball.mp hw₁, mem_ball.mp hz, dist_triangle w z z₀]
    have hdiff := ((hF i).mono hcl_z₀).norm_sub_le_of_norm_le ((hF i).mono hcl_z) hbound hr
    rw [dist_eq_norm]
    exact hdiff.trans_eq (by dsimp only [C]; ring)

/-- **Montel's theorem for planar harmonic mappings (relative-compactness form):** a locally
bounded family of harmonic mappings `F : ι → ℂ → ℂ` on an open set `Ω ⊆ ℂ` restricts to a
relatively compact family in `C(↥Ω, ℂ)`. -/
theorem isCompact_closure_range_of_isLocallyBoundedOn_harmonicOnNhd {ι : Type*} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) {F : ι → ℂ → ℂ} {f : ι → C(Ω, ℂ)}
    (hF : ∀ i, HarmonicOnNhd (F i) Ω) (hb : TauCeti.IsLocallyBoundedOn F Ω)
    (hf : ∀ i, ⇑(f i) = Ω.domRestrict (F i)) :
    IsCompact (closure (Set.range f)) := by
  have heq : Equicontinuous fun i ↦ (f i : Ω → ℂ) := by
    rw [funext hf]
    exact (equicontinuous_restrict_iff F).mpr
      (equicontinuousOn_of_isLocallyBoundedOn_harmonicOnNhd hΩ hF hb)
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous heq fun x ↦ ?_
  obtain ⟨C, hC⟩ := hb.exists_forall_norm_le x.property
  refine ⟨closedBall 0 C, isCompact_closedBall _ _, fun i ↦ ?_⟩
  simpa [hf i, mem_closedBall, dist_zero_right] using hC i

/-- **Montel's theorem for planar harmonic mappings (equivalence form):** for a family of harmonic
mappings on an open set `Ω ⊆ ℂ`, relative compactness in `C(↥Ω, ℂ)` is equivalent to
`TauCeti.IsLocallyBoundedOn`. -/
theorem isCompact_closure_range_iff_isLocallyBoundedOn_harmonicOnNhd {ι : Type*} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) {F : ι → ℂ → ℂ} {f : ι → C(Ω, ℂ)}
    (hF : ∀ i, HarmonicOnNhd (F i) Ω) (hf : ∀ i, ⇑(f i) = Ω.domRestrict (F i)) :
    IsCompact (closure (Set.range f)) ↔ TauCeti.IsLocallyBoundedOn F Ω :=
  ⟨fun h ↦ TauCeti.isLocallyBoundedOn_of_totallyBounded_range hf
      (h.totallyBounded.subset subset_closure),
    fun hb ↦ isCompact_closure_range_of_isLocallyBoundedOn_harmonicOnNhd hΩ hF hb hf⟩

/-- **Montel's selection theorem for planar harmonic mappings:** every locally bounded sequence of
harmonic mappings `F : ℕ → ℂ → ℂ` on an open set `Ω ⊆ ℂ` admits a subsequence converging locally
uniformly on `Ω` to a harmonic mapping `g : ℂ → ℂ`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_harmonicOnNhd {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {F : ℕ → ℂ → ℂ} (hF : ∀ n, HarmonicOnNhd (F n) Ω) (hb : TauCeti.IsLocallyBoundedOn F Ω) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ HarmonicOnNhd g Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ F (φ n)) g atTop Ω := by
  classical
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let f : ℕ → C(Ω, ℂ) := fun n ↦ ⟨Ω.domRestrict (F n), ((hF n).continuousOn).domRestrict⟩
  have hcpt : IsCompact (closure (Set.range f)) :=
    isCompact_closure_range_of_isLocallyBoundedOn_harmonicOnNhd hΩ hF hb fun _ ↦ rfl
  obtain ⟨a, -, φ, hφ, hconv⟩ := hcpt.tendsto_subseq (x := f) fun n ↦ subset_closure ⟨n, rfl⟩
  let g : ℂ → ℂ := fun z ↦ if hz : z ∈ Ω then a ⟨z, hz⟩ else 0
  have hlim : (g ∘ (Subtype.val : Ω → ℂ)) = fun x : Ω ↦ a x := by
    funext x
    simp [g, x.property]
  have hconvOn : TendstoLocallyUniformlyOn (fun n ↦ F (φ n)) g atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, hlim]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hconv
  exact ⟨φ, g, hφ, TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn hΩ
    (Eventually.of_forall fun n ↦ hF (φ n)) hconvOn, hconvOn⟩

end HarmonicMontel

/-! ### 4. Polar area formulas -/

section JacobianPolar

/-- **Polar formula for the complex Jacobian on a closed disc:** if `0 ≤ R` and `complexJacobian f`
is continuous on `Metric.closedBall z₀ R`, then the integral of `complexJacobian f` on
`Metric.closedBall z₀ R` equals
`∫ r in 0..R, r * ∫ θ in -π..π, complexJacobian f (circleMap z₀ r θ)`. -/
theorem setIntegral_complexJacobian_closedBall {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hcont : ContinuousOn (complexJacobian f) (closedBall z₀ R)) :
    (∫ z in closedBall z₀ R, complexJacobian f z) =
      ∫ r in (0 : ℝ)..R, r * ∫ θ in -π..π, complexJacobian f (circleMap z₀ r θ) := by
  have hann : {z : ℂ | 0 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ R} = closedBall z₀ R := by
    ext z
    simp [mem_closedBall, dist_eq_norm, norm_nonneg]
  have hpol := TauCeti.integral_annulus_eq_integral_circleMap (f := complexJacobian f)
    (z₀ := z₀) le_rfl hR (hann.symm ▸ hcont.integrableOn_compact (isCompact_closedBall z₀ R))
  rw [hann] at hpol
  simpa only [smul_eq_mul] using hpol

/-- **Polar formula for the complex Jacobian on an open disc:** if `0 < R` and `complexJacobian f`
is integrable on `Metric.ball z₀ R`, then the integral of `complexJacobian f` on
`Metric.ball z₀ R` equals
`∫ r in Ioo 0 R, r * ∫ θ in -π..π, complexJacobian f (circleMap z₀ r θ)`. -/
theorem setIntegral_complexJacobian_ball {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hint : IntegrableOn (complexJacobian f) (ball z₀ R)) :
    (∫ z in ball z₀ R, complexJacobian f z) =
      ∫ r in Ioo (0 : ℝ) R, r * ∫ θ in -π..π, complexJacobian f (circleMap z₀ r θ) := by
  let g : ℂ → ℝ := (ball z₀ R).indicator (complexJacobian f)
  have hg_tr : Integrable (fun z : ℂ ↦ g (z₀ + z)) volume :=
    (hint.integrable_indicator measurableSet_ball).comp_add_left z₀
  have hp := TauCeti.integrableOn_comp_complexPolarCoord_symm_iff.mpr hg_tr
  have htot : (∫ z in ball z₀ R, complexJacobian f z) =
      ∫ p in _root_.polarCoord.target, p.1 • g (z₀ + Complex.polarCoord.symm p) := by
    rw [← integral_indicator measurableSet_ball, ← integral_add_left_eq_self g z₀,
      ← Complex.integral_comp_polarCoord_symm]
  rw [htot]
  rw [_root_.polarCoord_target, Measure.volume_eq_prod] at hp ⊢
  have hp_sub : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • g (z₀ + Complex.polarCoord.symm p))
      (Ioo (0 : ℝ) R ×ˢ Ioo (-π) π) (volume.prod volume) :=
    hp.mono_set (prod_mono (fun _ hr ↦ hr.1) Subset.rfl)
  have hsupp_prod : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        p.1 • g (z₀ + Complex.polarCoord.symm p) ∂volume.prod volume) =
      ∫ p in Ioo (0 : ℝ) R ×ˢ Ioo (-π) π,
        p.1 • g (z₀ + Complex.polarCoord.symm p) ∂volume.prod volume := by
    have hsplit : Ioi (0 : ℝ) ×ˢ Ioo (-π) π =
        (Ioo (0 : ℝ) R ×ˢ Ioo (-π) π) ∪ (Ici R ×ˢ Ioo (-π) π) := by
      ext ⟨r, θ⟩
      simp only [mem_prod, mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun ⟨hr, hθ⟩ ↦ (lt_or_ge r R).imp (fun hlt ↦ ⟨⟨hr, hlt⟩, hθ⟩) (fun hge ↦ ⟨hge, hθ⟩),
        fun h ↦ h.elim (fun ⟨⟨hr, _⟩, hθ⟩ ↦ ⟨hr, hθ⟩) (fun ⟨hge, hθ⟩ ↦ ⟨hR.trans_le hge, hθ⟩)⟩
    have hdisj : Disjoint (Ioo (0 : ℝ) R ×ˢ Ioo (-π) π) (Ici R ×ˢ Ioo (-π) π) :=
      Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦ not_lt.mpr hp₂.1 hp₁.1.2
    rw [hsplit] at hp ⊢
    rw [setIntegral_union hdisj (measurableSet_Ici.prod measurableSet_Ioo)
      hp.left_of_union hp.right_of_union]
    have hzero : (∫ p in Ici R ×ˢ Ioo (-π) π,
        p.1 • g (z₀ + Complex.polarCoord.symm p) ∂volume.prod volume) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun ⟨r, θ⟩ ⟨hr, _⟩ ↦ ?_
      have hnot : z₀ + Complex.polarCoord.symm (r, θ) ∉ ball z₀ R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
          abs_of_nonneg (hR.le.trans hr)]
        exact not_lt.mpr hr
      dsimp only [g]
      rw [indicator_of_notMem hnot, smul_zero]
    rw [hzero, add_zero]
  rw [hsupp_prod, setIntegral_prod _ hp_sub]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hθ_eq : EqOn (fun θ : ℝ ↦ r • g (z₀ + Complex.polarCoord.symm (r, θ)))
      (fun θ : ℝ ↦ r * complexJacobian f (circleMap z₀ r θ)) (Ioo (-π) π) := fun θ _ ↦ by
    have hmem : z₀ + Complex.polarCoord.symm (r, θ) ∈ ball z₀ R := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
        abs_of_pos hr.1]
      exact hr.2
    dsimp only [g]
    rw [indicator_of_mem hmem, TauCeti.add_polarCoord_symm_eq_circleMap, smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo hθ_eq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    intervalIntegral.integral_const_mul]

end JacobianPolar

end Complex
