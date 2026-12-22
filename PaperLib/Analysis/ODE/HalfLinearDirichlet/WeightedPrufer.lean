module

public import PaperLib.Analysis.ODE.HalfLinearDirichlet.Basic

import PaperLib.Analysis.ODE.GlobalRay
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# Generalized $p$-Prüfer Shooting for Weighted Half-Linear Dirichlet ODEs

This module develops the generalized $p$-Prüfer phase-amplitude shooting method for the
divergence-form weighted half-linear second-order ODE
$$(P(t)\,\Phi_p(v'(t)))' + \lambda\,q(t)\,\Phi_p(v(t)) = 0, \qquad t \in [a, b],$$
for $p > 1$, $\lambda = (p - 1)\alpha^p > 0$ ($\alpha > 0$), and continuous positive weights
$P, q \in C([a, b])$ ($P > 0, q > 0$ on $[a, b]$), **without** requiring $P$ to be differentiable.

Using the conjugate polar parameterization $\alpha\,v(t) = e(t)\,\sin_p\psi(t)$ and
$P(t)^{1/(p-1)} v'(t) = e(t)\,\cos_p\psi(t)$ (equivalently
$z(t) = P(t)\Phi_p(v'(t)) = \Phi_p(e(t)\cos_p\psi(t))$), the phase $\psi$ solves the globally
Lipschitz scalar ODE
$$\psi'(t) = \alpha\Bigl(P(t)^{-1/(p-1)}\lvert\cos_p\psi(t)\rvert^p
  + q(t)\lvert\sin_p\psi(t)\rvert^p\Bigr),$$
while the amplitude satisfies the linear log-derivative law
$$e'(t) = \alpha\Bigl(P(t)^{-1/(p-1)} - q(t)\Bigr)\,\Phi_p(\sin_p\psi(t))\,\cos_p\psi(t)\,e(t),$$
which follows directly by differentiating the quasi-derivative energy
$$E_\alpha(t) = \lvert\alpha v(t)\rvert^p + \lvert z(t)\rvert^{p/(p-1)} = e(t)^p.$$

## Main declarations

* `ODE.weightedPruferRhs`, `ODE.weightedPruferRhs_def`, `ODE.weightedPruferRhs_add_piP`,
  `ODE.abs_weightedPruferRhs_sub_le`, `ODE.weightedPruferRhs_int_mul_piP`,
  `ODE.IsWeightedPruferPhaseSolOn`, `ODE.isWeightedPruferPhaseSolOn_def`,
  `ODE.isWeightedPruferPhaseSolOn_iff`: right-hand side and solution predicate for the weighted
  $p$-Prüfer phase equation.
* `ODE.weightedPruferPhase`, `ODE.weightedPruferPhase_left`,
  `ODE.isWeightedPruferPhaseSolOn_weightedPruferPhase`,
  `ODE.hasDerivWithinAt_weightedPruferPhase`, `ODE.continuousOn_weightedPruferPhase`,
  `ODE.weightedPruferPhase_zero`, `ODE.eqOn_of_isWeightedPruferPhaseSolOn`:
  global Cauchy–Lipschitz shooting and uniqueness on $[a, b]$.
* `ODE.weightedPruferPhase_gt_int_mul_piP`, `ODE.weightedPruferPhase_pos`,
  `ODE.weightedPruferPhase_lt_of_le_end`, `ODE.weightedPruferPhase_injOn_int_mul_piP`:
  level-crossing barriers and phase injectivity at integer multiples of $\pi_p$.
* `ODE.weightedPruferAmp`, `ODE.weightedPruferAmp_def`, `ODE.weightedPruferAmp_left`,
  `ODE.weightedPruferAmp_pos`, `ODE.continuousOn_weightedPruferAmp`,
  `ODE.weightedPruferSol`, `ODE.weightedPruferSol_def`, `ODE.weightedPruferSol_left`,
  `ODE.weightedPruferSol_right`, `ODE.weightedPruferSol_isHalfLinearWeightSolOn`,
  `ODE.ncard_zeros_weightedPruferSol`:
  explicit amplitude and solution reconstruction solving `ODE.IsHalfLinearWeightSolOn` on
  `[a, b]` for arbitrary positive continuous weights $P, q \in C([a, b])$, and exact interior
  node count $m - 1$ when $\psi_\alpha(b) = m\,\pi_p$.
* `ODE.weightedPruferPhase_dist_le_gronwall`, `ODE.continuous_weightedPruferPhase_end`,
  `ODE.weightedPruferPhase_le_of_le`, `ODE.strictMono_weightedPruferPhase_end`,
  `ODE.tendsto_weightedPruferPhase_end_atTop`:
  continuous and strictly increasing dependence of $\psi_\alpha(b)$ on $\alpha$, forward phase
  comparison, and $\lim_{\alpha \to \infty} \psi_\alpha(b) = \infty$.

## References

* Anderson L. A. de Araujo, *Asymptotic behavior for the radial eigenvalues of p-Laplacian in
  certain annular domains*, arXiv:1705.05182 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Manifold
open scoped NNReal Topology

namespace ODE

/-! ### Private Helpers: Conjugate Powers, Trigonometric Bounds, and Clamp Extension -/

private lemma conj_gt_one {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  rw [one_lt_div (sub_pos.mpr hp)]
  linarith

private lemma abs_sinP_rpow_sub_le {p : ℝ} (hp : 1 < p) (φ₁ φ₂ : ℝ) :
    |(|sinP p φ₁| ^ p) - |sinP p φ₂| ^ p| ≤ p * |φ₁ - φ₂| := by
  have h1 : ∀ y : ℝ, HasDerivAt (fun x : ℝ ↦ |sinP p x| ^ p)
      (p * signedPower p (sinP p y) * cosP p y) y := by
    intro y
    have hsp := (hasDerivAt_sinP hp y)
    have hp0 : 0 < p := zero_lt_one.trans hp
    rcases lt_trichotomy (sinP p y) 0 with hs | hs | hs
    · refine ((((hsp.neg).rpow_const (p := p) (Or.inl (neg_pos.mpr hs).ne')).congr_of_eventuallyEq
        (by
          filter_upwards [(continuous_sinP hp).continuousAt.eventually (gt_mem_nhds hs)] with t ht
          simp [abs_of_neg ht])).congr_deriv ?_)
      simp only [Pi.neg_apply, signedPower_of_neg p hs]
      ring
    · rw [hs, signedPower_zero, mul_zero, zero_mul, hasDerivAt_iff_tendsto_slope]
      refine squeeze_zero_norm' ?_ (by
        have hp1 : 0 < p - 1 := sub_pos.mpr hp
        simpa [Real.zero_rpow hp1.ne'] using
          (((continuousAt_id (x := y)).sub (continuousAt_const (y := y))).abs.rpow_const
            (Or.inr hp1.le)).tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hsin_le : |sinP p t| ≤ |t - y| := by
        have hlip := (lipschitzWith_one_sinP hp).dist_le_mul t y
        rwa [hs, Real.dist_eq, sub_zero, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
      have hle : |sinP p t| ^ p ≤ |t - y| ^ p :=
        rpow_le_rpow (abs_nonneg _) hsin_le hp0.le
      have hpow : |t - y| ^ p / |t - y| = |t - y| ^ (p - 1) := by
        have hty0 : 0 < |t - y| := abs_pos.mpr (sub_ne_zero.mpr (mem_compl_singleton_iff.mp ht))
        calc |t - y| ^ p / |t - y|
            = (|t - y| ^ (p - 1) * |t - y|) / |t - y| := by
                rw [← rpow_add_one hty0.ne']; congr 2; ring
          _ = |t - y| ^ (p - 1) := mul_div_cancel_right₀ _ hty0.ne'
      rw [slope_def_field, hs, abs_zero, Real.zero_rpow hp0.ne', sub_zero, Real.norm_eq_abs,
        abs_div, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
      exact (div_le_div_of_nonneg_right hle (abs_nonneg _)).trans_eq hpow
    · exact ((hsp.rpow_const (p := p) (Or.inl hs.ne')).congr_of_eventuallyEq (by
        filter_upwards [(continuous_sinP hp).continuousAt.eventually (lt_mem_nhds hs)] with t ht
        rw [abs_of_pos ht])).congr_deriv (by rw [signedPower_of_nonneg hp hs.le]; ring)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x : ℝ ↦ |sinP p x| ^ p)
    (s := univ) (fun y _ ↦ (h1 y).hasDerivWithinAt) (C := p) (fun y _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hp),
        abs_signedPower hp]
      have hle1 : |sinP p y| ^ (p - 1) ≤ 1 :=
        (rpow_le_rpow (abs_nonneg _) (abs_sinP_le_one hp y) (sub_pos.mpr hp).le).trans_eq
          (one_rpow _)
      have hle2 : |cosP p y| ≤ 1 := abs_cosP_le_one hp y
      nlinarith [mul_le_mul hle1 hle2 (abs_nonneg _) zero_le_one])
    convex_univ (mem_univ φ₂) (mem_univ φ₁)
  simpa only [Real.norm_eq_abs] using hmvt

private lemma clampProj_mem {a b t : ℝ} (hab : a ≤ b) : min (max a t) b ∈ Icc a b :=
  ⟨le_min (le_max_left a t) hab, min_le_right _ _⟩

private lemma clampProj_eq_self {a b t : ℝ} (ht : t ∈ Icc a b) : min (max a t) b = t := by
  rw [max_eq_right ht.1, min_eq_left ht.2]

private lemma continuous_clampProj (a b : ℝ) : Continuous (fun t : ℝ ↦ min (max a t) b) :=
  (continuous_const.max continuous_id).min continuous_const

private lemma hasDerivWithinAt_primitive_Icc {f : ℝ → ℝ} {a b r : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ t in a..x, f t) (f r) (Icc a b) r := by
  have h1 : IntervalIntegrable f volume a r :=
    (hf.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
  rcases eq_or_lt_of_le hr.1 with har_eq | har
  · subst har_eq
    have hnhds : 𝓝[Ioo a b] a = 𝓝[>] a := nhdsWithin_Ioo_eq_nhdsGT hab
    exact (intervalIntegral.integral_hasDerivWithinAt_right h1
      (by rw [← hnhds]
          exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioo a)
      (by rw [ContinuousWithinAt, ← hnhds]; exact (hf a hr).mono Ioo_subset_Icc_self)).mono
      Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hr.2 with hrb_eq | hrb
    · subst hrb_eq
      have hnhds : 𝓝[Icc a r] r = 𝓝[≤] r := nhdsWithin_Icc_eq_nhdsLE hab
      exact (intervalIntegral.integral_hasDerivWithinAt_right h1
        (by rw [← hnhds]; exact hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
        (by rw [ContinuousWithinAt, ← hnhds]; exact hf r hr)).mono Icc_subset_Iic_self
    · have hmem : Icc a b ∈ 𝓝 r := Icc_mem_nhds har hrb
      exact (intervalIntegral.integral_hasDerivAt_right h1
        ⟨Icc a b, hmem, hf.aestronglyMeasurable measurableSet_Icc⟩
        (hf.continuousAt hmem)).hasDerivWithinAt

private lemma exists_min_pos_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf_pos : ∀ t ∈ Icc a b, 0 < f t) :
    ∃ m > 0, ∀ t ∈ Icc a b, m ≤ f t := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩ hf
  exact ⟨f t₀, hf_pos t₀ ht₀, fun t ht ↦ hmin ht⟩

private lemma exists_max_bound_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ M ≥ 0, ∀ t ∈ Icc a b, |f t| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max M₀ 0, le_max_right _ _, fun t ht ↦
    (by simpa only [Real.norm_eq_abs] using hM₀ t ht : |f t| ≤ M₀).trans (le_max_left _ _)⟩

/-! ### Section 1: Weighted Prüfer Phase RHS and Global Phase Shooting -/

section WeightedPhaseDef

/-- Right-hand side of the weighted generalized $p$-Prüfer phase ODE:
$$\alpha\Bigl(P(t)^{-1/(p-1)} \lvert\cos_p \psi\rvert^p + q(t)\lvert\sin_p \psi\rvert^p\Bigr).$$ -/
def weightedPruferRhs (p α : ℝ) (P q : ℝ → ℝ) (t ψ : ℝ) : ℝ :=
  α * (P t ^ (-(1 / (p - 1))) * |cosP p ψ| ^ p + q t * |sinP p ψ| ^ p)

/-- Definitional unfolding of `ODE.weightedPruferRhs`. -/
theorem weightedPruferRhs_def (p α : ℝ) (P q : ℝ → ℝ) (t ψ : ℝ) :
    weightedPruferRhs p α P q t ψ =
      α * (P t ^ (-(1 / (p - 1))) * |cosP p ψ| ^ p + q t * |sinP p ψ| ^ p) := by
  rw [weightedPruferRhs]

/-- Shifting the phase by $\pi_p$ leaves `ODE.weightedPruferRhs` invariant for $p > 1$. -/
theorem weightedPruferRhs_add_piP {p : ℝ} (hp : 1 < p) (α : ℝ) (P q : ℝ → ℝ) (t ψ : ℝ) :
    weightedPruferRhs p α P q t (ψ + piP p) = weightedPruferRhs p α P q t ψ := by
  simp only [weightedPruferRhs_def, sinP_add_piP hp, cosP_add_piP hp, abs_neg]

/-- Global Lipschitz bound in $\psi$ for `ODE.weightedPruferRhs`. -/
theorem abs_weightedPruferRhs_sub_le {p : ℝ} (hp : 1 < p) (α : ℝ) (P q : ℝ → ℝ) (t ψ₁ ψ₂ : ℝ) :
    |weightedPruferRhs p α P q t ψ₁ - weightedPruferRhs p α P q t ψ₂| ≤
      |α| * p * |q t - P t ^ (-(1 / (p - 1)))| * |ψ₁ - ψ₂| := by
  let A : ℝ := P t ^ (-(1 / (p - 1)))
  have hcos1 : |cosP p ψ₁| ^ p = 1 - |sinP p ψ₁| ^ p := by
    linarith [abs_sinP_rpow_add_abs_cosP_rpow hp ψ₁]
  have hcos2 : |cosP p ψ₂| ^ p = 1 - |sinP p ψ₂| ^ p := by
    linarith [abs_sinP_rpow_add_abs_cosP_rpow hp ψ₂]
  have hdiff : weightedPruferRhs p α P q t ψ₁ - weightedPruferRhs p α P q t ψ₂ =
      α * (q t - A) * (|sinP p ψ₁| ^ p - |sinP p ψ₂| ^ p) := by
    dsimp only [weightedPruferRhs, A]
    rw [hcos1, hcos2]
    ring
  rw [hdiff, abs_mul, abs_mul]
  calc |α| * |q t - A| * |(|sinP p ψ₁| ^ p) - |sinP p ψ₂| ^ p|
      ≤ |α| * |q t - A| * (p * |ψ₁ - ψ₂|) :=
        mul_le_mul_of_nonneg_left (abs_sinP_rpow_sub_le hp ψ₁ ψ₂)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = |α| * p * |q t - A| * |ψ₁ - ψ₂| := by ring

/-- Pointwise evaluation of `ODE.weightedPruferRhs` at an integer multiple $k\,\pi_p$. -/
theorem weightedPruferRhs_int_mul_piP {p : ℝ} (hp : 1 < p) (α : ℝ) (P q : ℝ → ℝ) (t : ℝ)
    (k : ℤ) :
    weightedPruferRhs p α P q t (k * piP p) = α * P t ^ (-(1 / (p - 1))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsin : sinP p (k * piP p) = 0 := (sinP_eq_zero_iff hp).mpr ⟨k, rfl⟩
  have hcos : |cosP p (k * piP p)| ^ p = 1 := by
    have hpyth := abs_sinP_rpow_add_abs_cosP_rpow hp (k * piP p)
    rw [hsin, abs_zero, Real.zero_rpow hp0.ne', zero_add] at hpyth
    exact hpyth
  rw [weightedPruferRhs_def, hsin, abs_zero, Real.zero_rpow hp0.ne', mul_zero, add_zero, hcos,
    mul_one]

/-- Within-interval solution predicate on `I ⊆ ℝ` for the weighted generalized $p$-Prüfer phase
ODE $\psi'(t) = \mathrm{weightedPruferRhs}\,p\,\alpha\,P\,q\,t\,(\psi(t))$. -/
def IsWeightedPruferPhaseSolOn (p α : ℝ) (P q : ℝ → ℝ) (I : Set ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt ψ (weightedPruferRhs p α P q t (ψ t)) I t

/-- Definitional unfolding of `ODE.IsWeightedPruferPhaseSolOn`. -/
theorem isWeightedPruferPhaseSolOn_def (p α : ℝ) (P q : ℝ → ℝ) (I : Set ℝ) (ψ : ℝ → ℝ) :
    IsWeightedPruferPhaseSolOn p α P q I ψ =
      (∀ t ∈ I, HasDerivWithinAt ψ (weightedPruferRhs p α P q t (ψ t)) I t) := by
  rw [IsWeightedPruferPhaseSolOn]

/-- Pointwise characterization of `ODE.IsWeightedPruferPhaseSolOn`. -/
@[simp, grind =]
theorem isWeightedPruferPhaseSolOn_iff {p α : ℝ} {P q : ℝ → ℝ} {I : Set ℝ} {ψ : ℝ → ℝ} :
    IsWeightedPruferPhaseSolOn p α P q I ψ ↔
      ∀ t ∈ I, HasDerivWithinAt ψ (weightedPruferRhs p α P q t (ψ t)) I t :=
  Iff.rfl

/-- Subset restriction for `ODE.IsWeightedPruferPhaseSolOn`. -/
theorem IsWeightedPruferPhaseSolOn.mono {p α : ℝ} {P q : ℝ → ℝ} {I J : Set ℝ} {ψ : ℝ → ℝ}
    (hψ : IsWeightedPruferPhaseSolOn p α P q I ψ) (hJI : J ⊆ I) :
    IsWeightedPruferPhaseSolOn p α P q J ψ :=
  fun t ht ↦ (hψ t (hJI ht)).mono hJI

/-- Continuity on `I` for `ODE.IsWeightedPruferPhaseSolOn`. -/
theorem IsWeightedPruferPhaseSolOn.continuousOn {p α : ℝ} {P q : ℝ → ℝ} {I : Set ℝ}
    {ψ : ℝ → ℝ} (hψ : IsWeightedPruferPhaseSolOn p α P q I ψ) : ContinuousOn ψ I :=
  fun t ht ↦ (hψ t ht).continuousWithinAt

private lemma exists_weightedPruferPhase_Icc {p α a b : ℝ} (hp : 1 < p) (hab : a ≤ b)
    {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ t ∈ Icc a b, 0 < P t) :
    ∃ ψ : ℝ → ℝ, ψ a = 0 ∧ IsWeightedPruferPhaseSolOn p α P q (Icc a b) ψ := by
  let P_ext : ℝ → ℝ := fun u ↦ P (min (max a (a + u)) b)
  let q_ext : ℝ → ℝ := fun u ↦ q (min (max a (a + u)) b)
  have hmaps : ∀ u ∈ Ici (0 : ℝ), min (max a (a + u)) b ∈ Icc a b :=
    fun u _ ↦ clampProj_mem hab
  have hP_ext_c : ContinuousOn P_ext (Ici 0) :=
    hP.comp ((continuous_clampProj a b).comp (continuous_const.add continuous_id)).continuousOn
      hmaps
  have hq_ext_c : ContinuousOn q_ext (Ici 0) :=
    hq.comp ((continuous_clampProj a b).comp (continuous_const.add continuous_id)).continuousOn
      hmaps
  have hP_ext_ne : ∀ u ∈ Ici (0 : ℝ), P_ext u ≠ 0 :=
    fun u hu ↦ (hP_pos _ (hmaps u hu)).ne'
  have hPr_ext_c : ContinuousOn (fun u ↦ P_ext u ^ (-(1 / (p - 1)))) (Ici 0) :=
    hP_ext_c.rpow_const fun u hu ↦ Or.inl (hP_ext_ne u hu)
  let L : ℝ → ℝ := fun u ↦ |α| * p * |q_ext u - P_ext u ^ (-(1 / (p - 1)))|
  have hL_c : ContinuousOn L (Ici 0) :=
    continuousOn_const.mul (continuous_abs.comp_continuousOn (hq_ext_c.sub hPr_ext_c))
  have hf_c : ∀ y : ℝ, ContinuousOn (fun u ↦ weightedPruferRhs p α P_ext q_ext u y) (Ici 0) :=
    fun y ↦ continuousOn_const.mul
      ((hPr_ext_c.mul continuousOn_const).add (hq_ext_c.mul continuousOn_const))
  have hf_lip : ∀ u ∈ Ici (0 : ℝ), ∀ y₁ y₂ : ℝ,
      ‖weightedPruferRhs p α P_ext q_ext u y₁ - weightedPruferRhs p α P_ext q_ext u y₂‖ ≤
        L u * ‖y₁ - y₂‖ := fun u _ y₁ y₂ ↦ by
    simpa only [Real.norm_eq_abs] using abs_weightedPruferRhs_sub_le hp α P_ext q_ext u y₁ y₂
  obtain ⟨Y, hY, _⟩ := existsUnique_isGlobalODESolutionIci (E := ℝ) hL_c hf_c hf_lip (0 : ℝ)
  refine ⟨fun t ↦ Y (t - a), by simp [hY.apply_zero], fun t ht ↦ ?_⟩
  have hmaps_t : MapsTo (fun s ↦ s - a) (Icc a b) (Ici 0) := fun s hs ↦ sub_nonneg.mpr hs.1
  have hd := (hY.hasDerivWithinAt (sub_nonneg.mpr ht.1)).comp t
    ((hasDerivAt_id t).sub_const a).hasDerivWithinAt hmaps_t
  refine hd.congr_deriv ?_
  dsimp only [weightedPruferRhs, P_ext, q_ext]
  rw [add_sub_cancel, clampProj_eq_self ht, mul_one]

/-- Canonical **weighted generalized $p$-Prüfer phase** $\psi_\alpha$ solving
$\psi_\alpha(a) = 0$ and
$\psi_\alpha'(t) = \mathrm{weightedPruferRhs}\,p\,\alpha\,P\,q\,t\,(\psi_\alpha(t))$
on $[a, b]$. -/
def weightedPruferPhase (p α : ℝ) (P q : ℝ → ℝ) (a b t : ℝ) : ℝ := by
  classical
  exact if h : 1 < p ∧ a ≤ b ∧ ContinuousOn P (Icc a b) ∧ ContinuousOn q (Icc a b) ∧
      ∀ s ∈ Icc a b, 0 < P s then
    Classical.choose (exists_weightedPruferPhase_Icc (α := α) h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2) t
  else 0

/-- Initial condition $\psi_\alpha(a) = 0$ for `ODE.weightedPruferPhase`. -/
@[simp, grind =]
theorem weightedPruferPhase_left (p α : ℝ) (P q : ℝ → ℝ) (a b : ℝ) :
    weightedPruferPhase p α P q a b a = 0 := by
  classical
  dsimp only [weightedPruferPhase]
  split_ifs with h
  · exact (Classical.choose_spec (exists_weightedPruferPhase_Icc (α := α) h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2)).1
  · rfl

/-- Within-`[a, b]` phase ODE satisfied by `ODE.weightedPruferPhase`. -/
theorem isWeightedPruferPhaseSolOn_weightedPruferPhase {p α a b : ℝ} (hp : 1 < p) (hab : a ≤ b)
    {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ t ∈ Icc a b, 0 < P t) :
    IsWeightedPruferPhaseSolOn p α P q (Icc a b) (weightedPruferPhase p α P q a b) := by
  classical
  intro t ht
  have hcond : 1 < p ∧ a ≤ b ∧ ContinuousOn P (Icc a b) ∧ ContinuousOn q (Icc a b) ∧
      ∀ s ∈ Icc a b, 0 < P s := ⟨hp, hab, hP, hq, hP_pos⟩
  have heq : EqOn (weightedPruferPhase p α P q a b)
      (Classical.choose (exists_weightedPruferPhase_Icc (α := α) hp hab hP hq hP_pos))
      (Icc a b) := fun s _ ↦ by
    dsimp only [weightedPruferPhase]
    split_ifs
    rfl
  have hd := (Classical.choose_spec (exists_weightedPruferPhase_Icc (α := α) hp hab hP hq
    hP_pos)).2 t ht
  simpa only [heq ht] using hd.congr heq (heq ht)

/-- Pointwise within-`[a, b]` derivative of `ODE.weightedPruferPhase`. -/
theorem hasDerivWithinAt_weightedPruferPhase {p α a b : ℝ} (hp : 1 < p) (hab : a ≤ b)
    {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ t ∈ Icc a b, 0 < P t) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (weightedPruferPhase p α P q a b)
      (weightedPruferRhs p α P q t (weightedPruferPhase p α P q a b t)) (Icc a b) t :=
  isWeightedPruferPhaseSolOn_weightedPruferPhase hp hab hP hq hP_pos t ht

/-- Continuity on `[a, b]` of `ODE.weightedPruferPhase`. -/
theorem continuousOn_weightedPruferPhase {p α a b : ℝ} (hp : 1 < p) (hab : a ≤ b)
    {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ t ∈ Icc a b, 0 < P t) :
    ContinuousOn (weightedPruferPhase p α P q a b) (Icc a b) :=
  (isWeightedPruferPhaseSolOn_weightedPruferPhase hp hab hP hq hP_pos).continuousOn

/-- At $\alpha = 0$, `ODE.weightedPruferPhase` vanishes identically on `[a, b]`. -/
@[simp, grind =]
theorem weightedPruferPhase_zero {p a b : ℝ} (hp : 1 < p) (hab : a ≤ b) {P q : ℝ → ℝ}
    (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ t ∈ Icc a b, 0 < P t) {t : ℝ} (ht : t ∈ Icc a b) :
    weightedPruferPhase p 0 P q a b t = 0 := by
  have hderiv : ∀ s ∈ Icc a b,
      HasDerivWithinAt (weightedPruferPhase p 0 P q a b) 0 (Icc a b) s := fun s hs ↦ by
    simpa only [weightedPruferRhs_def, zero_mul] using
      hasDerivWithinAt_weightedPruferPhase (α := 0) hp hab hP hq hP_pos hs
  have hle := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv (C := 0) (fun _ _ ↦ by rw [norm_zero]) (left_mem_Icc.mpr hab) ht
  rw [weightedPruferPhase_left, zero_mul, norm_le_zero_iff, sub_zero] at hle
  exact hle

/-- Uniqueness on `[a, b]` of solutions to the weighted $p$-Prüfer phase ODE. -/
theorem eqOn_of_isWeightedPruferPhaseSolOn {p α a b : ℝ} (hp : 1 < p) (hab : a ≤ b)
    {P q ψ₁ ψ₂ : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ t ∈ Icc a b, 0 < P t)
    (h₁ : IsWeightedPruferPhaseSolOn p α P q (Icc a b) ψ₁)
    (h₂ : IsWeightedPruferPhaseSolOn p α P q (Icc a b) ψ₂)
    (hinit : ψ₁ a = ψ₂ a) :
    EqOn ψ₁ ψ₂ (Icc a b) := by
  have hPr_c : ContinuousOn (fun t ↦ q t - P t ^ (-(1 / (p - 1)))) (Icc a b) :=
    hq.sub (hP.rpow_const fun t ht ↦ Or.inl (hP_pos t ht).ne')
  obtain ⟨M, _, hM⟩ := exists_max_bound_on_Icc hPr_c
  let K : ℝ := |α| * p * M
  intro t ht
  exact sub_eq_zero.mp <| TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    (f := fun s ↦ ψ₁ s - ψ₂ s)
    (f' := fun s ↦ weightedPruferRhs p α P q s (ψ₁ s) - weightedPruferRhs p α P q s (ψ₂ s))
    (K := K) (fun s hs ↦ (h₁ s hs).sub (h₂ s hs))
    (fun s hs ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hlip := abs_weightedPruferRhs_sub_le hp α P q s (ψ₁ s) (ψ₂ s)
      have hMs := hM s hs
      have hnonneg : 0 ≤ |α| * p * |ψ₁ s - ψ₂ s| := by positivity
      calc |weightedPruferRhs p α P q s (ψ₁ s) - weightedPruferRhs p α P q s (ψ₂ s)|
          ≤ |α| * p * |q s - P s ^ (-(1 / (p - 1)))| * |ψ₁ s - ψ₂ s| := hlip
        _ = (|α| * p * |ψ₁ s - ψ₂ s|) * |q s - P s ^ (-(1 / (p - 1)))| := by ring
        _ ≤ (|α| * p * |ψ₁ s - ψ₂ s|) * M := mul_le_mul_of_nonneg_left hMs hnonneg
        _ = K * |ψ₁ s - ψ₂ s| := by dsimp only [K]; ring)
    (left_mem_Icc.mpr hab) (sub_eq_zero.mpr hinit) t ht

end WeightedPhaseDef

/-! ### Section 2: Phase Level-Crossing Barriers and Injectivity at $k\,\pi_p$ -/

section WeightedPhaseBarriers

/-- **Forward level-crossing barrier for weighted $p$-Prüfer phases:** if $\psi$ solves the
weighted $p$-Prüfer phase ODE on $[a, b]$ with $p > 1$, $\alpha > 0$, $P > 0$ on $[a, b]$, and
$k\,\pi_p \le \psi(t_0)$ at $t_0 \in [a, b)$, then $k\,\pi_p < \psi(t)$ for all $t \in (t_0, b]$. -/
theorem weightedPruferPhase_gt_int_mul_piP {p α a b t₀ : ℝ} {k : ℤ} {P q ψ : ℝ → ℝ}
    (hp : 1 < p) (hα : 0 < α) (hP_pos : ∀ t ∈ Icc a b, 0 < P t)
    (hψ : IsWeightedPruferPhaseSolOn p α P q (Icc a b) ψ) (ht₀ : t₀ ∈ Ico a b)
    (hk₀ : (k : ℝ) * piP p ≤ ψ t₀) :
    ∀ t ∈ Ioc t₀ b, (k : ℝ) * piP p < ψ t := by
  have hk_deriv : ∀ s ∈ Icc a b, ψ s = (k : ℝ) * piP p →
      0 < weightedPruferRhs p α P q s (ψ s) ∧
        HasDerivWithinAt ψ (weightedPruferRhs p α P q s (ψ s)) (Icc a b) s := by
    intro s hs hψs
    rw [hψs, weightedPruferRhs_int_mul_piP hp]
    refine ⟨mul_pos hα (rpow_pos_of_pos (hP_pos s hs) _), ?_⟩
    simpa only [hψs, weightedPruferRhs_int_mul_piP hp] using hψ s hs
  intro t ht
  by_contra hle
  push Not at hle
  let S : Set ℝ := {s ∈ Ioc t₀ b | ψ s ≤ (k : ℝ) * piP p}
  have hS_ne : S.Nonempty := ⟨t, ht, hle⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1.le⟩
  let t₁ : ℝ := sInf S
  have hψc : ContinuousOn ψ (Icc a b) := hψ.continuousOn
  have ht₀_lt : t₀ < t₁ := by
    have hex_delta : ∃ δ > 0, ∀ s ∈ Ioc t₀ b, s < t₀ + δ → (k : ℝ) * piP p < ψ s := by
      rcases lt_or_eq_of_le hk₀ with hgt | heq
      · have hev := (hψc t₀ (Ico_subset_Icc_self ht₀)).eventually (Ioi_mem_nhds hgt)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ_pos, hδ⟩ := hev
        exact ⟨δ, hδ_pos, fun s hs hlt ↦ hδ (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]; linarith) ⟨ht₀.1.trans hs.1.le, hs.2⟩⟩
      · obtain ⟨hrhs_pos, hd₀⟩ := hk_deriv t₀ (Ico_subset_Icc_self ht₀) heq.symm
        have hev' := (hasDerivWithinAt_iff_tendsto_slope.1 hd₀).eventually (Ioi_mem_nhds
          (show (0 : ℝ) < weightedPruferRhs p α P q t₀ (ψ t₀) from hrhs_pos))
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev'
        obtain ⟨δ, hδ_pos, hδ⟩ := hev'
        refine ⟨δ, hδ_pos, fun s hs hlt ↦ ?_⟩
        have hpos := hδ (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]; linarith)
          ⟨⟨ht₀.1.trans hs.1.le, hs.2⟩, hs.1.ne'⟩
        rw [slope_def_field, ← heq] at hpos
        have hmul := mul_pos hpos (sub_pos.2 hs.1)
        rw [div_mul_cancel₀ _ (sub_pos.2 hs.1).ne'] at hmul
        linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := hex_delta
    have hle_inf : t₀ + δ ≤ t₁ := le_csInf hS_ne fun s hs ↦ by
      by_contra hlt
      exact (hδ s hs.1 (not_le.1 hlt)).not_ge hs.2
    linarith
  have ht₁_le_b : t₁ ≤ b := (csInf_le hS_bdd ⟨ht, hle⟩).trans ht.2
  have ht₁_icc : t₁ ∈ Icc a b := ⟨ht₀.1.trans ht₀_lt.le, ht₁_le_b⟩
  have hne : (𝓝[Ioo t₀ t₁] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    rw [closure_Ioo ht₀_lt.ne]
    exact right_mem_Icc.2 ht₀_lt.le
  have ht₁_le_k : ψ t₁ ≤ (k : ℝ) * piP p := by
    have hcl := mem_closure_iff_nhdsWithin_neBot.1 (csInf_mem_closure hS_ne hS_bdd)
    exact le_of_tendsto ((hψc t₁ ht₁_icc).mono_left
      (nhdsWithin_mono t₁ fun (s : ℝ) (hs : s ∈ S) ↦ ⟨ht₀.1.trans hs.1.1.le, hs.1.2⟩))
      (eventually_nhdsWithin_of_forall fun (s : ℝ) (hs : s ∈ S) ↦ hs.2)
  have hgt_ioo : ∀ s ∈ Ioo t₀ t₁, (k : ℝ) * piP p < ψ s := fun s hs ↦ by
    by_contra hlt
    exact (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_le_b⟩, not_lt.1 hlt⟩).not_gt hs.2
  have ht₁_ge_k : (k : ℝ) * piP p ≤ ψ t₁ :=
    ge_of_tendsto ((hψc t₁ ht₁_icc).mono_left (nhdsWithin_mono t₁ fun (s : ℝ)
      (hs : s ∈ Ioo t₀ t₁) ↦ ⟨ht₀.1.trans hs.1.le, hs.2.le.trans ht₁_le_b⟩))
      (eventually_nhdsWithin_of_forall fun (s : ℝ) (hs : s ∈ Ioo t₀ t₁) ↦ (hgt_ioo s hs).le)
  have ht₁_eq : ψ t₁ = (k : ℝ) * piP p := le_antisymm ht₁_le_k ht₁_ge_k
  obtain ⟨hrhs_pos, hd₁⟩ := hk_deriv t₁ ht₁_icc ht₁_eq
  have hd₁' := (hasDerivWithinAt_iff_tendsto_slope.1 hd₁).mono_left
    (nhdsWithin_mono t₁ fun (s : ℝ) (hs : s ∈ Ioo t₀ t₁) ↦
      ⟨⟨ht₀.1.trans hs.1.le, hs.2.le.trans ht₁_le_b⟩, hs.2.ne⟩)
  have hle_zero : weightedPruferRhs p α P q t₁ (ψ t₁) ≤ 0 :=
    le_of_tendsto hd₁' (eventually_nhdsWithin_of_forall fun (s : ℝ) (hs : s ∈ Ioo t₀ t₁) ↦ by
      rw [slope_def_field, ht₁_eq]
      exact div_nonpos_of_nonneg_of_nonpos (sub_pos.2 (hgt_ioo s hs)).le (sub_neg.2 hs.2).le)
  exact not_lt_of_ge hle_zero hrhs_pos

/-- Positivity of `ODE.weightedPruferPhase` on `(a, b]` for $\alpha > 0$. -/
theorem weightedPruferPhase_pos {p α a b t : ℝ} (hp : 1 < p) (hα : 0 < α) (hab : a < b)
    {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ s ∈ Icc a b, 0 < P s) (ht : t ∈ Ioc a b) :
    0 < weightedPruferPhase p α P q a b t := by
  have h0 := weightedPruferPhase_gt_int_mul_piP (k := 0) hp hα hP_pos
    (isWeightedPruferPhaseSolOn_weightedPruferPhase hp hab.le hP hq hP_pos)
    ⟨le_rfl, hab⟩ (by simp) t ht
  simpa using h0

/-- Backward level-crossing contrapositive: if $\psi_\alpha(b) \le k\,\pi_p$, then
$\psi_\alpha(t) < k\,\pi_p$ for all $t \in [a, b)$. -/
theorem weightedPruferPhase_lt_of_le_end {p α a b : ℝ} {k : ℤ} (hp : 1 < p) (hα : 0 < α)
    (hab : a < b) {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ s ∈ Icc a b, 0 < P s)
    (hkb : weightedPruferPhase p α P q a b b ≤ (k : ℝ) * piP p) {t : ℝ} (ht : t ∈ Ico a b) :
    weightedPruferPhase p α P q a b t < (k : ℝ) * piP p := by
  by_contra hge
  push Not at hge
  exact (weightedPruferPhase_gt_int_mul_piP (k := k) hp hα hP_pos
    (isWeightedPruferPhaseSolOn_weightedPruferPhase hp hab.le hP hq hP_pos)
    ht hge b ⟨ht.2, le_rfl⟩).not_ge hkb

/-- Injectivity of `ODE.weightedPruferPhase` at any fixed level $k\,\pi_p$ on $[a, b]$. -/
theorem weightedPruferPhase_injOn_int_mul_piP {p α a b : ℝ} {k : ℤ} (hp : 1 < p) (hα : 0 < α)
    (hab : a < b) {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ s ∈ Icc a b, 0 < P s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b)
    (h₁ : weightedPruferPhase p α P q a b t₁ = (k : ℝ) * piP p)
    (h₂ : weightedPruferPhase p α P q a b t₂ = (k : ℝ) * piP p) : t₁ = t₂ := by
  have hsol := isWeightedPruferPhaseSolOn_weightedPruferPhase (α := α) hp hab.le hP hq hP_pos
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd h₂ (weightedPruferPhase_gt_int_mul_piP (k := k) hp hα hP_pos hsol
      ⟨ht₁.1, hlt.trans_le ht₂.2⟩ h₁.ge t₂ ⟨hlt, ht₂.2⟩).ne'
  · rfl
  · exact absurd h₁ (weightedPruferPhase_gt_int_mul_piP (k := k) hp hα hP_pos hsol
      ⟨ht₂.1, hgt.trans_le ht₁.2⟩ h₂.ge t₁ ⟨hgt, ht₁.2⟩).ne'

end WeightedPhaseBarriers

/-! ### Section 3: Weighted Amplitude Reconstruction and Exact Zero Count -/

section WeightedAmplitudeAndSol

/-- Canonical **weighted generalized $p$-Prüfer amplitude** $e(t) > 0$ associated with
`ODE.weightedPruferPhase p α P q a b`, given explicitly on `[a, b]` by
$$e(t) \coloneqq \exp\!\left(\alpha \int_a^t \Bigl(P(s)^{-1/(p-1)} - q(s)\Bigr)
  \Phi_p(\sin_p \psi_\alpha(s))\,\cos_p \psi_\alpha(s)\,ds\right).$$ -/
def weightedPruferAmp (p α : ℝ) (P q : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  exp (∫ s in a..t,
    α * (P s ^ (-(1 / (p - 1))) - q s) *
      (signedPower p (sinP p (weightedPruferPhase p α P q a b s)) *
        cosP p (weightedPruferPhase p α P q a b s)))

/-- Definitional unfolding of `ODE.weightedPruferAmp`. -/
theorem weightedPruferAmp_def (p α : ℝ) (P q : ℝ → ℝ) (a b t : ℝ) :
    weightedPruferAmp p α P q a b t =
      exp (∫ s in a..t,
        α * (P s ^ (-(1 / (p - 1))) - q s) *
          (signedPower p (sinP p (weightedPruferPhase p α P q a b s)) *
            cosP p (weightedPruferPhase p α P q a b s))) := by
  rw [weightedPruferAmp]

/-- Initial normalization `ODE.weightedPruferAmp p α P q a b a = 1`. -/
@[simp, grind =]
theorem weightedPruferAmp_left (p α : ℝ) (P q : ℝ → ℝ) (a b : ℝ) :
    weightedPruferAmp p α P q a b a = 1 := by
  simp [weightedPruferAmp_def]

/-- Positivity of `ODE.weightedPruferAmp`. -/
theorem weightedPruferAmp_pos (p α : ℝ) (P q : ℝ → ℝ) (a b t : ℝ) :
    0 < weightedPruferAmp p α P q a b t :=
  exp_pos _

/-- Continuity on `[a, b]` of `ODE.weightedPruferAmp`. -/
theorem continuousOn_weightedPruferAmp {p α a b : ℝ} (hp : 1 < p) (hab : a ≤ b) {P q : ℝ → ℝ}
    (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ s ∈ Icc a b, 0 < P s) :
    ContinuousOn (weightedPruferAmp p α P q a b) (Icc a b) := by
  have hψc := continuousOn_weightedPruferPhase (α := α) hp hab hP hq hP_pos
  have hPr_c : ContinuousOn (fun s ↦ P s ^ (-(1 / (p - 1)))) (Icc a b) :=
    hP.rpow_const fun s hs ↦ Or.inl (hP_pos s hs).ne'
  let g : ℝ → ℝ := fun s ↦
    α * (P s ^ (-(1 / (p - 1))) - q s) *
      (signedPower p (sinP p (weightedPruferPhase p α P q a b s)) *
        cosP p (weightedPruferPhase p α P q a b s))
  have hg_c : ContinuousOn g (Icc a b) :=
    (continuousOn_const.mul (hPr_c.sub hq)).mul
      ((((continuous_signedPower hp).comp (continuous_sinP hp)).mul
        (continuous_cosP hp)).comp_continuousOn hψc)
  have hg_int : IntervalIntegrable g volume a b := hg_c.intervalIntegrable_of_Icc hab
  have hprim := intervalIntegral.continuousOn_primitive_interval' hg_int (a := a)
    (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
  rw [uIcc_of_le hab] at hprim
  exact (continuous_exp.comp_continuousOn hprim).congr
    fun _ _ ↦ by dsimp only [weightedPruferAmp, g, Function.comp_apply]

private theorem hasDerivWithinAt_weightedPruferAmp {p α a b : ℝ} (hp : 1 < p) (hab : a < b)
    {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ s ∈ Icc a b, 0 < P s) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (weightedPruferAmp p α P q a b)
      (α * (P t ^ (-(1 / (p - 1))) - q t) *
        (signedPower p (sinP p (weightedPruferPhase p α P q a b t)) *
          cosP p (weightedPruferPhase p α P q a b t)) *
        weightedPruferAmp p α P q a b t)
      (Icc a b) t := by
  have hψc := continuousOn_weightedPruferPhase (α := α) hp hab.le hP hq hP_pos
  have hPr_c : ContinuousOn (fun s ↦ P s ^ (-(1 / (p - 1)))) (Icc a b) :=
    hP.rpow_const fun s hs ↦ Or.inl (hP_pos s hs).ne'
  let g : ℝ → ℝ := fun s ↦
    α * (P s ^ (-(1 / (p - 1))) - q s) *
      (signedPower p (sinP p (weightedPruferPhase p α P q a b s)) *
        cosP p (weightedPruferPhase p α P q a b s))
  have hg_c : ContinuousOn g (Icc a b) :=
    (continuousOn_const.mul (hPr_c.sub hq)).mul
      ((((continuous_signedPower hp).comp (continuous_sinP hp)).mul
        (continuous_cosP hp)).comp_continuousOn hψc)
  exact ((hasDerivWithinAt_primitive_Icc hab hg_c ht).exp).congr_deriv (by
    dsimp only [weightedPruferAmp, g]; ring)

/-- Canonical **weighted generalized $p$-Prüfer shooting solution** on `[a, b]`:
$$v(t) \coloneqq \frac{e(t)}{\alpha}\,\sin_p \psi_\alpha(t).$$ -/
def weightedPruferSol (p α : ℝ) (P q : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  weightedPruferAmp p α P q a b t / α * sinP p (weightedPruferPhase p α P q a b t)

/-- Definitional unfolding of `ODE.weightedPruferSol`. -/
theorem weightedPruferSol_def (p α : ℝ) (P q : ℝ → ℝ) (a b t : ℝ) :
    weightedPruferSol p α P q a b t =
      weightedPruferAmp p α P q a b t / α * sinP p (weightedPruferPhase p α P q a b t) := by
  rw [weightedPruferSol]

/-- Left boundary value `ODE.weightedPruferSol p α P q a b a = 0` for $p > 1$. -/
@[simp, grind =]
theorem weightedPruferSol_left {p : ℝ} (hp : 1 < p) (α : ℝ) (P q : ℝ → ℝ) (a b : ℝ) :
    weightedPruferSol p α P q a b a = 0 := by
  simp [weightedPruferSol_def, sinP_zero hp]

/-- Right boundary value `ODE.weightedPruferSol p α P q a b b` in terms of $\psi_\alpha(b)$. -/
theorem weightedPruferSol_right (p α : ℝ) (P q : ℝ → ℝ) (a b : ℝ) :
    weightedPruferSol p α P q a b b =
      weightedPruferAmp p α P q a b b / α * sinP p (weightedPruferPhase p α P q a b b) := by
  rw [weightedPruferSol_def]

/-- **Exact polar-reconstruction theorem for weighted half-linear ODEs without differentiating
`P`:** for $p > 1$, $\alpha > 0$, $a < b$, and $P, q \in C([a, b])$ with $P > 0$, the shooting
function $v(t) = (e(t)/\alpha)\sin_p \psi_\alpha(t)$ satisfies `ODE.IsHalfLinearWeightSolOn` on
`[a, b]` with parameter $\lambda = (p - 1)\alpha^p$, within-interval derivative
$v'_{[a, b]}(t) = P(t)^{-1/(p-1)} e(t) \cos_p \psi_\alpha(t)$, and flux
$P(t)\Phi_p(v'_{[a, b]}(t)) = \Phi_p(e(t)\cos_p \psi_\alpha(t))$. -/
theorem weightedPruferSol_isHalfLinearWeightSolOn {p α a b : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hab : a < b) {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ s ∈ Icc a b, 0 < P s) :
    let v : ℝ → ℝ := weightedPruferSol p α P q a b
    let e : ℝ → ℝ := weightedPruferAmp p α P q a b
    let ψ : ℝ → ℝ := weightedPruferPhase p α P q a b
    IsHalfLinearWeightSolOn p ((p - 1) * α ^ p) P q (Icc a b) v ∧
      (∀ t ∈ Icc a b,
        derivWithin v (Icc a b) t = P t ^ (-(1 / (p - 1))) * e t * cosP p (ψ t)) ∧
      (∀ t ∈ Icc a b,
        P t * signedPower p (derivWithin v (Icc a b) t) = signedPower p (e t * cosP p (ψ t))) := by
  intro v e ψ
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hdv : ∀ t ∈ Icc a b,
      HasDerivWithinAt v (P t ^ (-(1 / (p - 1))) * e t * cosP p (ψ t)) (Icc a b) t := by
    intro t ht
    have he_d := hasDerivWithinAt_weightedPruferAmp (α := α) hp hab hP hq hP_pos ht
    have hψ_d := hasDerivWithinAt_weightedPruferPhase (α := α) hp hab.le hP hq hP_pos ht
    have hsin_d := (hasDerivAt_sinP hp (ψ t)).comp_hasDerivWithinAt t hψ_d
    refine ((he_d.div_const α).mul hsin_d).congr_deriv ?_
    dsimp only [weightedPruferRhs]
    set Pt := P t ^ (-(1 / (p - 1)))
    set s := sinP p (ψ t)
    set c := cosP p (ψ t)
    have hsp_s : signedPower p s * s = |s| ^ p := signedPower_mul_self hp s
    have hpyth : |s| ^ p + |c| ^ p = 1 := abs_sinP_rpow_add_abs_cosP_rpow hp (ψ t)
    calc (α * (Pt - q t) * (signedPower p s * c) * e t) / α * s +
          e t / α * (c * (α * (Pt * |c| ^ p + q t * |s| ^ p)))
        = e t * ((Pt - q t) * (signedPower p s * s) * c +
            c * (Pt * |c| ^ p + q t * |s| ^ p)) := by
          field_simp [hα.ne']
      _ = e t * ((Pt - q t) * |s| ^ p * c + c * (Pt * |c| ^ p + q t * |s| ^ p)) := by
          rw [hsp_s]
      _ = e t * (Pt * c * (|s| ^ p + |c| ^ p)) := by ring
      _ = Pt * e t * c := by rw [hpyth]; ring
  have hdv_eq : ∀ t ∈ Icc a b,
      derivWithin v (Icc a b) t = P t ^ (-(1 / (p - 1))) * e t * cosP p (ψ t) := fun t ht ↦
    (hdv t ht).derivWithin (hU t ht)
  have hflux_eq : ∀ t ∈ Icc a b,
      P t * signedPower p (derivWithin v (Icc a b) t) = signedPower p (e t * cosP p (ψ t)) := by
    intro t ht
    have hPt_pos : 0 < P t := hP_pos t ht
    have hPr_nonneg : 0 ≤ P t ^ (-(1 / (p - 1))) := rpow_nonneg hPt_pos.le _
    rw [hdv_eq t ht, mul_assoc (P t ^ (-(1 / (p - 1)))), signedPower_mul,
      signedPower_of_nonneg hp hPr_nonneg, ← rpow_mul hPt_pos.le,
      show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [hp1.ne'],
      rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hPt_pos.ne', one_mul]
  rw [isHalfLinearWeightSolOn_iff]
  refine ⟨⟨fun t ht ↦ (hdv t ht).differentiableWithinAt, fun t ht ↦ ?_⟩, hdv_eq, hflux_eq⟩
  have hfun : EqOn (fun r ↦ P r * signedPower p (derivWithin v (Icc a b) r))
      (fun r ↦ (e r) ^ (p - 1) * signedPower p (cosP p (ψ r))) (Icc a b) := by
    intro r hr
    dsimp only
    rw [hflux_eq r hr, signedPower_mul, signedPower_of_nonneg hp (weightedPruferAmp_pos ..).le]
  have het_pos : 0 < e t := weightedPruferAmp_pos ..
  have he_d := hasDerivWithinAt_weightedPruferAmp (α := α) hp hab hP hq hP_pos ht
  have he_pow : HasDerivWithinAt (fun r ↦ (e r) ^ (p - 1))
      ((p - 1) * α * (P t ^ (-(1 / (p - 1))) - q t) *
        (signedPower p (sinP p (ψ t)) * cosP p (ψ t)) * (e t) ^ (p - 1)) (Icc a b) t := by
    refine (he_d.rpow_const (p := p - 1) (Or.inl het_pos.ne')).congr_deriv ?_
    dsimp only [e, ψ]
    have hep : (weightedPruferAmp p α P q a b t) ^ (p - 1 - 1) *
        weightedPruferAmp p α P q a b t = (weightedPruferAmp p α P q a b t) ^ (p - 1) := by
      rw [← rpow_add_one het_pos.ne']
      congr 1
      ring
    calc α * (P t ^ (-(1 / (p - 1))) - q t) *
          (signedPower p (sinP p (weightedPruferPhase p α P q a b t)) *
            cosP p (weightedPruferPhase p α P q a b t)) *
          weightedPruferAmp p α P q a b t *
          (p - 1) * (weightedPruferAmp p α P q a b t) ^ (p - 1 - 1)
        = (p - 1) * α * (P t ^ (-(1 / (p - 1))) - q t) *
            (signedPower p (sinP p (weightedPruferPhase p α P q a b t)) *
              cosP p (weightedPruferPhase p α P q a b t)) *
            ((weightedPruferAmp p α P q a b t) ^ (p - 1 - 1) *
              weightedPruferAmp p α P q a b t) := by ring
      _ = (p - 1) * α * (P t ^ (-(1 / (p - 1))) - q t) *
            (signedPower p (sinP p (weightedPruferPhase p α P q a b t)) *
              cosP p (weightedPruferPhase p α P q a b t)) *
            (weightedPruferAmp p α P q a b t) ^ (p - 1) := by rw [hep]
  have hψ_d := hasDerivWithinAt_weightedPruferPhase (α := α) hp hab.le hP hq hP_pos ht
  have hcos_pow : HasDerivWithinAt (fun r ↦ signedPower p (cosP p (ψ r)))
      (-(p - 1) * signedPower p (sinP p (ψ t)) * weightedPruferRhs p α P q t (ψ t))
      (Icc a b) t :=
    (hasDerivAt_signedPower_cosP hp (ψ t)).comp_hasDerivWithinAt t hψ_d
  refine ((he_pow.mul hcos_pow).congr hfun (hfun ht)).congr_deriv ?_
  dsimp only [v, weightedPruferSol, weightedPruferRhs]
  set Pt := P t ^ (-(1 / (p - 1)))
  set s := sinP p (ψ t)
  set c := cosP p (ψ t)
  have hsp_c : signedPower p c * c = |c| ^ p := signedPower_mul_self hp c
  have hpyth : |s| ^ p + |c| ^ p = 1 := abs_sinP_rpow_add_abs_cosP_rpow hp (ψ t)
  have hsp_v : signedPower p (e t / α * s) =
      (e t) ^ (p - 1) / α ^ (p - 1) * signedPower p s := by
    rw [signedPower_mul, signedPower_of_nonneg hp (div_pos het_pos hα).le,
      div_rpow het_pos.le hα.le]
  have hα_pow : α ^ p = α ^ (p - 1) * α := by
    rw [← rpow_add_one hα.ne']
    congr 1
    ring
  rw [hsp_v, hα_pow]
  have hcancel : α ^ (p - 1) * α * ((e t) ^ (p - 1) / α ^ (p - 1)) = α * (e t) ^ (p - 1) := by
    field_simp [(rpow_pos_of_pos hα (p - 1)).ne']
  calc ((p - 1) * α * (Pt - q t) * (signedPower p s * c) * (e t) ^ (p - 1)) *
          signedPower p c +
        (e t) ^ (p - 1) *
          (-(p - 1) * signedPower p s * (α * (Pt * |c| ^ p + q t * |s| ^ p)))
      = (p - 1) * α * (e t) ^ (p - 1) * signedPower p s *
          ((Pt - q t) * (signedPower p c * c) - (Pt * |c| ^ p + q t * |s| ^ p)) := by ring
    _ = (p - 1) * α * (e t) ^ (p - 1) * signedPower p s *
          ((Pt - q t) * |c| ^ p - (Pt * |c| ^ p + q t * |s| ^ p)) := by rw [hsp_c]
    _ = -(p - 1) * (α * (e t) ^ (p - 1)) * q t * signedPower p s * (|s| ^ p + |c| ^ p) := by
        ring
    _ = -((p - 1) * (α ^ (p - 1) * α)) * q t *
          ((e t) ^ (p - 1) / α ^ (p - 1) * signedPower p s) := by
        rw [hpyth, mul_one, ← hcancel]
        ring

/-- **Exact interior zero count for weighted $p$-Prüfer shooting solutions:** if $p > 1$,
$\alpha > 0$, $a < b$, $P, q \in C([a, b])$ with $P > 0$, $m \ge 1$, and
$\psi_\alpha(b) = m\,\pi_p$, then `ODE.weightedPruferSol p α P q a b` has finitely many zeros in
$(a, b)$ and their exact cardinality is $m - 1$. -/
theorem ncard_zeros_weightedPruferSol {p α a b : ℝ} {m : ℕ} (hp : 1 < p) (hα : 0 < α)
    (hab : a < b) {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ s ∈ Icc a b, 0 < P s) (hm : 0 < m)
    (hψb : weightedPruferPhase p α P q a b b = (m : ℝ) * piP p) :
    {t ∈ Ioo a b | weightedPruferSol p α P q a b t = 0}.Finite ∧
      {t ∈ Ioo a b | weightedPruferSol p α P q a b t = 0}.ncard = m - 1 := by
  classical
  let ψ : ℝ → ℝ := weightedPruferPhase p α P q a b
  let v : ℝ → ℝ := weightedPruferSol p α P q a b
  have hT : 0 < piP p := piP_pos hp
  have hψc : ContinuousOn ψ (Icc a b) :=
    continuousOn_weightedPruferPhase (α := α) hp hab.le hP hq hP_pos
  have hex_root : ∀ j : Fin (m - 1),
      ∃ t ∈ Ioo a b, ψ t = (((j : ℕ) + 1 : ℕ) : ℝ) * piP p := by
    intro j
    let y : ℝ := (((j : ℕ) + 1 : ℕ) : ℝ) * piP p
    have hy_pos : 0 < y := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hT
    have hy_lt : y < (m : ℝ) * piP p := by
      have hj_lt : (((j : ℕ) + 1 : ℕ) : ℝ) < m := by exact_mod_cast (show (j : ℕ) + 1 < m by omega)
      exact mul_lt_mul_of_pos_right hj_lt hT
    have hmem_y : y ∈ Icc (ψ a) (ψ b) := by
      dsimp only [ψ]
      rw [weightedPruferPhase_left, hψb]
      exact ⟨hy_pos.le, hy_lt.le⟩
    obtain ⟨t, ht_icc, hψt⟩ := intermediate_value_Icc hab.le hψc hmem_y
    have hta : t ≠ a := fun h ↦ by
      rw [h] at hψt
      dsimp only [ψ] at hψt
      rw [weightedPruferPhase_left] at hψt
      exact hy_pos.ne' hψt.symm
    have htb : t ≠ b := fun h ↦ by
      rw [h] at hψt
      dsimp only [ψ] at hψt
      rw [hψb] at hψt
      exact hy_lt.ne hψt.symm
    exact ⟨t, ⟨lt_of_le_of_ne ht_icc.1 hta.symm, lt_of_le_of_ne ht_icc.2 htb⟩, hψt⟩
  let f : Fin (m - 1) → ℝ := fun j ↦ Classical.choose (hex_root j)
  have hf_spec : ∀ j : Fin (m - 1),
      f j ∈ Ioo a b ∧ ψ (f j) = (((j : ℕ) + 1 : ℕ) : ℝ) * piP p := fun j ↦
    Classical.choose_spec (hex_root j)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hjeq
    have h1 := (hf_spec j₁).2
    have h2 := (hf_spec j₂).2
    rw [hjeq] at h1
    have hcast : (((j₁ : ℕ) + 1 : ℕ) : ℝ) = (((j₂ : ℕ) + 1 : ℕ) : ℝ) :=
      mul_right_cancel₀ hT.ne' (h1.symm.trans h2)
    have hnat : (j₁ : ℕ) + 1 = (j₂ : ℕ) + 1 := by exact_mod_cast hcast
    exact Fin.ext (by omega)
  have hrange : {t ∈ Ioo a b | v t = 0} = Set.range f := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_range]
    constructor
    · rintro ⟨ht_ioo, hvt⟩
      have he_ne : weightedPruferAmp p α P q a b t / α ≠ 0 :=
        (div_pos (weightedPruferAmp_pos ..) hα).ne'
      have hsin0 : sinP p (ψ t) = 0 := (mul_eq_zero.mp hvt).resolve_left he_ne
      obtain ⟨k, hk⟩ := (sinP_eq_zero_iff hp).mp hsin0
      have hψ_pos : 0 < ψ t :=
        weightedPruferPhase_pos hp hα hab hP hq hP_pos ⟨ht_ioo.1, ht_ioo.2.le⟩
      have hψ_lt : ψ t < (m : ℝ) * piP p :=
        weightedPruferPhase_lt_of_le_end hp hα hab hP hq hP_pos hψb.le ⟨ht_ioo.1.le, ht_ioo.2⟩
      rw [hk] at hψ_pos hψ_lt
      have hk_gt0 : (0 : ℝ) < k := pos_of_mul_pos_left hψ_pos hT.le
      have hk_lt_m : (k : ℝ) < m := (mul_lt_mul_iff_left₀ hT).mp hψ_lt
      have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (by exact_mod_cast hk_gt0 : (0 : ℤ) < k)
      have hkm : k < (m : ℤ) := by exact_mod_cast hk_lt_m
      let j : Fin (m - 1) := ⟨(k - 1).toNat, by omega⟩
      refine ⟨j, weightedPruferPhase_injOn_int_mul_piP (k := k) hp hα hab hP hq hP_pos
        (Ioo_subset_Icc_self (hf_spec j).1) (Ioo_subset_Icc_self ht_ioo) ?_ hk⟩
      have hfj : ψ (f j) = (((j : ℕ) + 1 : ℕ) : ℝ) * piP p := (hf_spec j).2
      dsimp only [ψ] at hfj
      rw [hfj]
      have hcast : (((j : ℕ) + 1 : ℕ) : ℝ) = (k : ℝ) := by
        have h1 : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast show ((k - 1).toNat : ℤ) + 1 = k by omega
      rw [hcast]
    · rintro ⟨j, rfl⟩
      refine ⟨(hf_spec j).1, ?_⟩
      have hfj : ψ (f j) = (((j : ℕ) + 1 : ℕ) : ℝ) * piP p := (hf_spec j).2
      dsimp only [v, ψ, weightedPruferSol] at hfj ⊢
      rw [hfj,
        (sinP_eq_zero_iff hp).mpr ⟨(((j : ℕ) + 1 : ℕ) : ℤ), by push_cast; rfl⟩, mul_zero]
  rw [hrange]
  exact ⟨Set.finite_range f, by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]⟩

end WeightedAmplitudeAndSol

/-! ### Section 4: Parameter Continuity, Comparison, Monotonicity, and Asymptotics -/

section WeightedPhaseMonotone

/-- **Grönwall stability of `ODE.weightedPruferPhase` with respect to $\alpha$:** around any
$\alpha_2 \in \mathbb{R}$, there is a uniform constant $C \ge 0$ such that for all
$\alpha_1 \in \mathbb{R}$ and $t \in [a, b]$,
$\lvert \psi_{\alpha_1}(t) - \psi_{\alpha_2}(t) \rvert \le C\,\lvert \alpha_1 - \alpha_2 \rvert$. -/
theorem weightedPruferPhase_dist_le_gronwall {p α₂ a b : ℝ} (hp : 1 < p) (hab : a ≤ b)
    {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ s ∈ Icc a b, 0 < P s) :
    ∃ C ≥ 0, ∀ α₁ : ℝ, ∀ t ∈ Icc a b,
      |weightedPruferPhase p α₁ P q a b t - weightedPruferPhase p α₂ P q a b t| ≤
        C * |α₁ - α₂| := by
  have hPr_c : ContinuousOn (fun s ↦ P s ^ (-(1 / (p - 1)))) (Icc a b) :=
    hP.rpow_const fun s hs ↦ Or.inl (hP_pos s hs).ne'
  obtain ⟨MP, hMP_nn, hMP⟩ := exists_max_bound_on_Icc hPr_c
  obtain ⟨Mq, hMq_nn, hMq⟩ := exists_max_bound_on_Icc hq
  let K : ℝ := |α₂| * p * (Mq + MP)
  have hK : 0 ≤ K := by positivity
  let C : ℝ := (MP + Mq) * (b - a) * exp (K * (b - a))
  have hC : 0 ≤ C := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  refine ⟨C, hC, fun α₁ t ht ↦ ?_⟩
  let ψ₁ : ℝ → ℝ := weightedPruferPhase p α₁ P q a b
  let ψ₂ : ℝ → ℝ := weightedPruferPhase p α₂ P q a b
  let ε : ℝ := |α₁ - α₂| * (MP + Mq)
  have hε : 0 ≤ ε := by positivity
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (δ := 0)
    (f := fun s ↦ ψ₁ s - ψ₂ s)
    (f' := fun s ↦ weightedPruferRhs p α₁ P q s (ψ₁ s) - weightedPruferRhs p α₂ P q s (ψ₂ s))
    (K := K) (ε := ε) (left_mem_Icc.mpr hab)
    (fun s hs ↦ (hasDerivWithinAt_weightedPruferPhase (α := α₁) hp hab hP hq hP_pos hs).sub
      (hasDerivWithinAt_weightedPruferPhase (α := α₂) hp hab hP hq hP_pos hs))
    (by simp [ψ₁, ψ₂])
    (fun s hs ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hpyth := abs_sinP_rpow_add_abs_cosP_rpow hp (ψ₁ s)
      have hcos_le : |cosP p (ψ₁ s)| ^ p ≤ 1 := by
        linarith [rpow_nonneg (abs_nonneg (sinP p (ψ₁ s))) p]
      have hsin_le : |sinP p (ψ₁ s)| ^ p ≤ 1 := by
        linarith [rpow_nonneg (abs_nonneg (cosP p (ψ₁ s))) p]
      have hrhs1 : |weightedPruferRhs p α₁ P q s (ψ₁ s) - weightedPruferRhs p α₂ P q s (ψ₁ s)| ≤
          ε := by
        have hfac : weightedPruferRhs p α₁ P q s (ψ₁ s) - weightedPruferRhs p α₂ P q s (ψ₁ s) =
            (α₁ - α₂) * (P s ^ (-(1 / (p - 1))) * |cosP p (ψ₁ s)| ^ p +
              q s * |sinP p (ψ₁ s)| ^ p) := by
          simp only [weightedPruferRhs_def]
          ring
        rw [hfac, abs_mul]
        have hsum_le : |P s ^ (-(1 / (p - 1))) * |cosP p (ψ₁ s)| ^ p +
            q s * |sinP p (ψ₁ s)| ^ p| ≤ MP + Mq := by
          calc |P s ^ (-(1 / (p - 1))) * |cosP p (ψ₁ s)| ^ p + q s * |sinP p (ψ₁ s)| ^ p|
              ≤ |P s ^ (-(1 / (p - 1))) * |cosP p (ψ₁ s)| ^ p| +
                  |q s * |sinP p (ψ₁ s)| ^ p| := abs_add_le _ _
            _ = |P s ^ (-(1 / (p - 1)))| * |cosP p (ψ₁ s)| ^ p +
                  |q s| * |sinP p (ψ₁ s)| ^ p := by
                rw [abs_mul, abs_mul, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),
                  abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
            _ ≤ MP * 1 + Mq * 1 :=
                add_le_add (mul_le_mul (hMP s hs) hcos_le (rpow_nonneg (abs_nonneg _) _) hMP_nn)
                  (mul_le_mul (hMq s hs) hsin_le (rpow_nonneg (abs_nonneg _) _) hMq_nn)
            _ = MP + Mq := by ring
        exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      have hrhs2 : |weightedPruferRhs p α₂ P q s (ψ₁ s) - weightedPruferRhs p α₂ P q s (ψ₂ s)| ≤
          K * |ψ₁ s - ψ₂ s| := by
        have hqP : |q s - P s ^ (-(1 / (p - 1)))| ≤ Mq + MP :=
          (abs_sub _ _).trans (add_le_add (hMq s hs) (hMP s hs))
        have hnonneg : 0 ≤ |α₂| * p * |ψ₁ s - ψ₂ s| := by positivity
        calc |weightedPruferRhs p α₂ P q s (ψ₁ s) - weightedPruferRhs p α₂ P q s (ψ₂ s)|
            ≤ |α₂| * p * |q s - P s ^ (-(1 / (p - 1)))| * |ψ₁ s - ψ₂ s| :=
              abs_weightedPruferRhs_sub_le hp α₂ P q s (ψ₁ s) (ψ₂ s)
          _ = (|α₂| * p * |ψ₁ s - ψ₂ s|) * |q s - P s ^ (-(1 / (p - 1)))| := by ring
          _ ≤ (|α₂| * p * |ψ₁ s - ψ₂ s|) * (Mq + MP) :=
              mul_le_mul_of_nonneg_left hqP hnonneg
          _ = K * |ψ₁ s - ψ₂ s| := by dsimp only [K]; ring
      have htri := abs_sub_le (weightedPruferRhs p α₁ P q s (ψ₁ s))
        (weightedPruferRhs p α₂ P q s (ψ₁ s)) (weightedPruferRhs p α₂ P q s (ψ₂ s))
      linarith)
    t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hgr
  have hgr2 := hgr.trans (TauCeti.gronwallBound_zero_le_mul_exp hK hε)
  have ht_le : t - a ≤ b - a := sub_le_sub_right ht.2 a
  have hexp_le : exp (K * (t - a)) ≤ exp (K * (b - a)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le hK)
  calc |ψ₁ t - ψ₂ t|
      ≤ ε * (t - a) * exp (K * (t - a)) := hgr2
    _ ≤ ε * (b - a) * exp (K * (b - a)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht_le hε) hexp_le (exp_pos _).le
          (mul_nonneg hε (sub_nonneg.mpr hab))
    _ = C * |α₁ - α₂| := by dsimp only [C, ε]; ring

/-- Continuity of the terminal weighted $p$-Prüfer phase $\alpha \mapsto \psi_\alpha(b)$ on
$\mathbb{R}$. -/
theorem continuous_weightedPruferPhase_end {p a b : ℝ} (hp : 1 < p) (hab : a ≤ b) {P q : ℝ → ℝ}
    (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ s ∈ Icc a b, 0 < P s) :
    Continuous (fun α : ℝ ↦ weightedPruferPhase p α P q a b b) := by
  rw [continuous_iff_continuousAt]
  intro α₂
  obtain ⟨C, hC, hbd⟩ := weightedPruferPhase_dist_le_gronwall (α₂ := α₂) hp hab hP hq hP_pos
  have htend : Tendsto (fun α₁ : ℝ ↦ C * |α₁ - α₂|) (𝓝 α₂) (𝓝 0) := by
    have hsub : Tendsto (fun α₁ : ℝ ↦ |α₁ - α₂|) (𝓝 α₂) (𝓝 0) := by
      simpa only [sub_self, abs_zero] using
        ((continuous_sub_right α₂).abs.continuousAt (x := α₂)).tendsto
    simpa only [mul_zero] using hsub.const_mul C
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun α₁ ↦ by simpa only [Real.norm_eq_abs] using hbd α₁ b (right_mem_Icc.mpr hab)) htend)

/-- **Forward comparison in $(\alpha, P, q)$ for `ODE.weightedPruferPhase`:** if
$0 \le \alpha_1 \le \alpha_2$, $0 < P_2 \le P_1$, and $0 \le q_1 \le q_2$ on $[a, b]$, then
$\psi_{\alpha_1, P_1, q_1}(t) \le \psi_{\alpha_2, P_2, q_2}(t)$ for all $t \in [a, b]$. -/
theorem weightedPruferPhase_le_of_le {p α₁ α₂ a b : ℝ} (hp : 1 < p) (hab : a ≤ b)
    {P₁ q₁ P₂ q₂ : ℝ → ℝ} (hP₁ : ContinuousOn P₁ (Icc a b)) (hq₁ : ContinuousOn q₁ (Icc a b))
    (hP₁_pos : ∀ s ∈ Icc a b, 0 < P₁ s) (hP₂ : ContinuousOn P₂ (Icc a b))
    (hq₂ : ContinuousOn q₂ (Icc a b)) (hP₂_pos : ∀ s ∈ Icc a b, 0 < P₂ s)
    (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (hP_le : ∀ s ∈ Icc a b, P₂ s ≤ P₁ s)
    (hq₁_nonneg : ∀ s ∈ Icc a b, 0 ≤ q₁ s) (hq_le : ∀ s ∈ Icc a b, q₁ s ≤ q₂ s) :
    ∀ t ∈ Icc a b,
      weightedPruferPhase p α₁ P₁ q₁ a b t ≤ weightedPruferPhase p α₂ P₂ q₂ a b t := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · intro t ht
    have hta : t = a := le_antisymm ht.2 ht.1
    rw [hta, weightedPruferPhase_left, weightedPruferPhase_left]
  · have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hPr₂_c : ContinuousOn (fun s ↦ q₂ s - P₂ s ^ (-(1 / (p - 1)))) (Icc a b) :=
      hq₂.sub (hP₂.rpow_const fun s hs ↦ Or.inl (hP₂_pos s hs).ne')
    obtain ⟨M, _, hM⟩ := exists_max_bound_on_Icc hPr₂_c
    let K : ℝ := |α₂| * p * M
    have hK : 0 ≤ K := by positivity
    refine ode_comparison_le_of_le (F := weightedPruferRhs p α₂ P₂ q₂) hK
      (continuousOn_weightedPruferPhase (α := α₁) hp hab hP₁ hq₁ hP₁_pos)
      (continuousOn_weightedPruferPhase (α := α₂) hp hab hP₂ hq₂ hP₂_pos)
      (fun t ht ↦ (hasDerivWithinAt_weightedPruferPhase (α := α₁) hp hab hP₁ hq₁ hP₁_pos
        (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun t ht ↦ (hasDerivWithinAt_weightedPruferPhase (α := α₂) hp hab hP₂ hq₂ hP₂_pos
        (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun t ht y₁ y₂ hy ↦ by
        have hIcc := Ioo_subset_Icc_self ht
        have hlip := abs_weightedPruferRhs_sub_le hp α₂ P₂ q₂ t y₁ y₂
        rw [abs_of_nonneg (sub_nonneg.mpr hy)] at hlip
        have hnonneg : 0 ≤ |α₂| * p * (y₁ - y₂) := by
          have := sub_nonneg.mpr hy
          positivity
        calc weightedPruferRhs p α₂ P₂ q₂ t y₁ - weightedPruferRhs p α₂ P₂ q₂ t y₂
            ≤ |weightedPruferRhs p α₂ P₂ q₂ t y₁ - weightedPruferRhs p α₂ P₂ q₂ t y₂| :=
              le_abs_self _
          _ ≤ |α₂| * p * |q₂ t - P₂ t ^ (-(1 / (p - 1)))| * (y₁ - y₂) := hlip
          _ = (|α₂| * p * (y₁ - y₂)) * |q₂ t - P₂ t ^ (-(1 / (p - 1)))| := by ring
          _ ≤ (|α₂| * p * (y₁ - y₂)) * M := mul_le_mul_of_nonneg_left (hM t hIcc) hnonneg
          _ = K * (y₁ - y₂) := by dsimp only [K]; ring)
      (fun t ht ↦ by
        have hIcc := Ioo_subset_Icc_self ht
        set y : ℝ := weightedPruferPhase p α₁ P₁ q₁ a b t
        have hcos_nn : 0 ≤ |cosP p y| ^ p := rpow_nonneg (abs_nonneg _) _
        have hsin_nn : 0 ≤ |sinP p y| ^ p := rpow_nonneg (abs_nonneg _) _
        have hPr_le : P₁ t ^ (-(1 / (p - 1))) ≤ P₂ t ^ (-(1 / (p - 1))) :=
          rpow_le_rpow_of_nonpos (hP₂_pos t hIcc) (hP_le t hIcc)
            (neg_nonpos.mpr (one_div_nonneg.mpr hp1.le))
        have hsum_nn : 0 ≤ P₁ t ^ (-(1 / (p - 1))) * |cosP p y| ^ p + q₁ t * |sinP p y| ^ p :=
          add_nonneg (mul_nonneg (rpow_nonneg (hP₁_pos t hIcc).le _) hcos_nn)
            (mul_nonneg (hq₁_nonneg t hIcc) hsin_nn)
        have hsum_le : P₁ t ^ (-(1 / (p - 1))) * |cosP p y| ^ p + q₁ t * |sinP p y| ^ p ≤
            P₂ t ^ (-(1 / (p - 1))) * |cosP p y| ^ p + q₂ t * |sinP p y| ^ p :=
          add_le_add (mul_le_mul_of_nonneg_right hPr_le hcos_nn)
            (mul_le_mul_of_nonneg_right (hq_le t hIcc) hsin_nn)
        exact mul_le_mul hα hsum_le hsum_nn (hα₁.trans hα))
      (fun _ _ ↦ le_rfl)
      (by simp)

/-- **Strict monotonicity of the terminal weighted $p$-Prüfer phase in $\alpha$:** for $p > 1$,
$a < b$, and positive continuous weights $P, q \in C([a, b])$, the map
$\alpha \mapsto \psi_\alpha(b)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_weightedPruferPhase_end {p a b : ℝ} (hp : 1 < p) (hab : a < b) {P q : ℝ → ℝ}
    (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ s ∈ Icc a b, 0 < P s) (hq_pos : ∀ s ∈ Icc a b, 0 < q s) :
    StrictMono (fun α : ℝ ↦ weightedPruferPhase p α P q a b b) := by
  have hPr_c : ContinuousOn (fun s ↦ P s ^ (-(1 / (p - 1)))) (Icc a b) :=
    hP.rpow_const fun s hs ↦ Or.inl (hP_pos s hs).ne'
  obtain ⟨m₁, hm₁_pos, hm₁⟩ := exists_min_pos_on_Icc hab.le hPr_c
    (fun s hs ↦ rpow_pos_of_pos (hP_pos s hs) _)
  obtain ⟨m₂, hm₂_pos, hm₂⟩ := exists_min_pos_on_Icc hab.le hq hq_pos
  let m : ℝ := min m₁ m₂
  have hm_pos : 0 < m := lt_min hm₁_pos hm₂_pos
  have hPr_q_c : ContinuousOn (fun s ↦ q s - P s ^ (-(1 / (p - 1)))) (Icc a b) := hq.sub hPr_c
  obtain ⟨M, _, hM⟩ := exists_max_bound_on_Icc hPr_q_c
  intro α₁ α₂ hα
  let K : ℝ := |α₂| * p * M
  have hK : 0 ≤ K := by positivity
  have hlt := ode_comparison_lt_of_le_of_strict (F := weightedPruferRhs p α₂ P q) hK
    (continuousOn_weightedPruferPhase (α := α₁) hp hab.le hP hq hP_pos)
    (continuousOn_weightedPruferPhase (α := α₂) hp hab.le hP hq hP_pos)
    (fun t ht ↦ (hasDerivWithinAt_weightedPruferPhase (α := α₁) hp hab.le hP hq hP_pos
      (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht ↦ (hasDerivWithinAt_weightedPruferPhase (α := α₂) hp hab.le hP hq hP_pos
      (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht y₁ y₂ ↦ by
      have hIcc := Ioo_subset_Icc_self ht
      have hnonneg : 0 ≤ |α₂| * p * |y₁ - y₂| := by positivity
      calc |weightedPruferRhs p α₂ P q t y₁ - weightedPruferRhs p α₂ P q t y₂|
          ≤ |α₂| * p * |q t - P t ^ (-(1 / (p - 1)))| * |y₁ - y₂| :=
            abs_weightedPruferRhs_sub_le hp α₂ P q t y₁ y₂
        _ = (|α₂| * p * |y₁ - y₂|) * |q t - P t ^ (-(1 / (p - 1)))| := by ring
        _ ≤ (|α₂| * p * |y₁ - y₂|) * M := mul_le_mul_of_nonneg_left (hM t hIcc) hnonneg
        _ = K * |y₁ - y₂| := by dsimp only [K]; ring)
    (fun t ht ↦ by
      have hIcc := Ioo_subset_Icc_self ht
      set y : ℝ := weightedPruferPhase p α₁ P q a b t
      have hcos_nn : 0 ≤ |cosP p y| ^ p := rpow_nonneg (abs_nonneg _) _
      have hsin_nn : 0 ≤ |sinP p y| ^ p := rpow_nonneg (abs_nonneg _) _
      have hpyth : |sinP p y| ^ p + |cosP p y| ^ p = 1 := abs_sinP_rpow_add_abs_cosP_rpow hp y
      have hsum_pos : 0 < P t ^ (-(1 / (p - 1))) * |cosP p y| ^ p + q t * |sinP p y| ^ p := by
        calc 0 < m := hm_pos
          _ = m * |cosP p y| ^ p + m * |sinP p y| ^ p := by
              rw [← mul_add, add_comm, hpyth, mul_one]
          _ ≤ P t ^ (-(1 / (p - 1))) * |cosP p y| ^ p + q t * |sinP p y| ^ p :=
              add_le_add (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hm₁ t hIcc)) hcos_nn)
                (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (hm₂ t hIcc)) hsin_nn)
      exact mul_lt_mul_of_pos_right hα hsum_pos)
    (fun _ _ ↦ le_rfl)
    (by simp)
  exact hlt b ⟨hab, le_rfl⟩

/-- **Unbounded growth of the terminal weighted $p$-Prüfer phase as $\alpha \to \infty$:** for
$p > 1$, $a < b$, and positive continuous weights $P, q \in C([a, b])$,
$\lim_{\alpha \to \infty} \psi_\alpha(b) = \infty$. -/
theorem tendsto_weightedPruferPhase_end_atTop {p a b : ℝ} (hp : 1 < p) (hab : a < b)
    {P q : ℝ → ℝ} (hP : ContinuousOn P (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hP_pos : ∀ s ∈ Icc a b, 0 < P s) (hq_pos : ∀ s ∈ Icc a b, 0 < q s) :
    Tendsto (fun α : ℝ ↦ weightedPruferPhase p α P q a b b) atTop atTop := by
  have hPr_c : ContinuousOn (fun s ↦ P s ^ (-(1 / (p - 1)))) (Icc a b) :=
    hP.rpow_const fun s hs ↦ Or.inl (hP_pos s hs).ne'
  obtain ⟨m₁, hm₁_pos, hm₁⟩ := exists_min_pos_on_Icc hab.le hPr_c
    (fun s hs ↦ rpow_pos_of_pos (hP_pos s hs) _)
  obtain ⟨m₂, hm₂_pos, hm₂⟩ := exists_min_pos_on_Icc hab.le hq hq_pos
  let m : ℝ := min m₁ m₂
  have hm_pos : 0 < m := lt_min hm₁_pos hm₂_pos
  have hba : 0 < b - a := sub_pos.mpr hab
  have hlower : ∀ᶠ α : ℝ in atTop,
      α * (m * (b - a)) ≤ weightedPruferPhase p α P q a b b := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with α hα
    let ψ : ℝ → ℝ := weightedPruferPhase p α P q a b
    let g : ℝ → ℝ := fun t ↦ weightedPruferRhs p α P q t (ψ t)
    have hψc : ContinuousOn ψ (Icc a b) :=
      continuousOn_weightedPruferPhase (α := α) hp hab.le hP hq hP_pos
    have hg_c : ContinuousOn g (Icc a b) :=
      continuousOn_const.mul
        ((hPr_c.mul (((continuous_cosP hp).comp_continuousOn hψc).abs.rpow_const
          fun _ _ ↦ Or.inr (zero_lt_one.trans hp).le)).add
          (hq.mul (((continuous_sinP hp).comp_continuousOn hψc).abs.rpow_const
            fun _ _ ↦ Or.inr (zero_lt_one.trans hp).le)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hψc
      (fun t ht ↦ (hasDerivWithinAt_weightedPruferPhase (α := α) hp hab.le hP hq hP_pos
        (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (hg_c.intervalIntegrable_of_Icc hab.le)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hab.le intervalIntegrable_const
      (hg_c.intervalIntegrable_of_Icc hab.le) (fun t ht ↦ by
        have hcos_nn : 0 ≤ |cosP p (ψ t)| ^ p := rpow_nonneg (abs_nonneg _) _
        have hsin_nn : 0 ≤ |sinP p (ψ t)| ^ p := rpow_nonneg (abs_nonneg _) _
        have hpyth : |sinP p (ψ t)| ^ p + |cosP p (ψ t)| ^ p = 1 :=
          abs_sinP_rpow_add_abs_cosP_rpow hp (ψ t)
        have hsum_ge : m ≤ P t ^ (-(1 / (p - 1))) * |cosP p (ψ t)| ^ p +
            q t * |sinP p (ψ t)| ^ p := by
          calc m = m * |cosP p (ψ t)| ^ p + m * |sinP p (ψ t)| ^ p := by
                rw [← mul_add, add_comm, hpyth, mul_one]
            _ ≤ P t ^ (-(1 / (p - 1))) * |cosP p (ψ t)| ^ p + q t * |sinP p (ψ t)| ^ p :=
                add_le_add (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hm₁ t ht)) hcos_nn)
                  (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (hm₂ t ht)) hsin_nn)
        exact mul_le_mul_of_nonneg_left hsum_ge hα)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    dsimp only [ψ] at hftc
    rw [weightedPruferPhase_left, sub_zero] at hftc
    calc α * (m * (b - a)) = (b - a) * (α * m) := by ring
      _ ≤ ∫ u in a..b, g u := hmono
      _ = weightedPruferPhase p α P q a b b := hftc
  exact tendsto_atTop_mono' atTop hlower (tendsto_id.atTop_mul_const (mul_pos hm_pos hba))

end WeightedPhaseMonotone

end ODE

end
