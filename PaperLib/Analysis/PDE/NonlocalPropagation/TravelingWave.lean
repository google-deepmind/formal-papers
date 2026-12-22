module

public import PaperLib.Analysis.PDE.NonlocalPropagation.TravelingWaveLimit

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monostable Nonlocal Traveling-Wave Existence and Minimal-Speed Dichotomy

Existence, continuity, and minimal-speed dichotomy for $(1 \to 0)$ traveling-wave viscosity
solutions of one-dimensional nonlocal monostable reaction-dispersal equations
$\partial_t u - \mathcal{D}_J[u] - \tilde{f}(u) = 0$
associated with an arbitrary nontrivial symmetric nonnegative Lévy kernel
$J \colon \mathbb{R} \to [0, \infty)$ and a monostable reaction $f$ Lipschitz on $[0, 1]$ with
$f(0) = f(1) = 0$ and $f(s) > 0$ on $(0, 1)$.

Given any antitone continuous $(1 \to 0)$ traveling-wave viscosity supersolution at speed $c_0$,
we construct a strictly positive minimal speed $c^* \in (0, c_0]$ such that:
1. For every speed $c \ge c^*$, there exists an antitone continuous $(1 \to 0)$ traveling-wave
   global viscosity solution $(c, \varphi)$ (via Weinberger's discrete-time monotone recursion,
   uniform short-time shift barriers, Helly selection, and positive-speed regularity for $c > c^*$,
   followed by a second Helly limit passage as $c_k \downarrow c^*$).
2. For every speed $c < c^*$, no $(1 \to 0)$ traveling-wave global viscosity solution exists
   (even without assuming monotonicity of the profile, proved by passing to the running infimum
   $\hat{\varphi}(x) = \inf_{y \le x} \varphi(y)$).

As a concrete base-case verification, we instantiate the theorem on the Gaussian Lévy kernel
$J_G(y) = \pi^{-1/2} e^{-y^2}$ and logistic Fisher--KPP reaction $f(s) = s (1 - s)$ using the
explicit smooth logistic supersolution $w(x) = (1 + e^x)^{-1}$.

## Main declarations

* `NonlocalPropagation.IsNonlocalTravelingWave`: definition of a $(1 \to 0)$ traveling-wave global
  viscosity solution $(c, \varphi)$, with `isNonlocalTravelingWave_def`,
  `isNonlocalTravelingWave_iff`, `IsNonlocalTravelingWave.continuous`, and
  `IsNonlocalTravelingWave.translate`.
* `NonlocalPropagation.isNonlocalViscositySupersol_travelingWave_of_classical`:
  classical-to-viscosity bridge for $C^2$ $[0, 1]$-valued traveling-wave supersolutions.
* `NonlocalPropagation.exists_monostable_travelingWave_of_supersol`: minimal-speed dichotomy and
  existence of antitone traveling waves for all $c \ge c^* > 0$.
* `NonlocalPropagation.exists_travelingWave_gaussian_kpp`: concrete base-case witness for the
  Gaussian Fisher--KPP equation.

## References

* Emeric Bouin, Jérôme Coville, Xi Zhang, *Acceleration or finite speed propagation in
  integro-differential equations with logarithmic Allee effect*, arXiv:2412.06505 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NonlocalPropagation

open Filter _root_.MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Traveling-wave definition and classical supersolution bridge -/

/-- A $(1 \to 0)$ traveling-wave global viscosity solution $(c, \varphi)$ of
$\partial_t u - \mathcal{D}_J[u] - \tilde{f}(u) = 0$. -/
def IsNonlocalTravelingWave (J f : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
    Tendsto φ atBot (𝓝 1) ∧
    Tendsto φ atTop (𝓝 0) ∧
    IsGlobalNonlocalViscositySol J f φ (fun t x ↦ φ (x - c * t))

theorem isNonlocalTravelingWave_def (J f : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    IsNonlocalTravelingWave J f c φ =
      ((∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
        Tendsto φ atBot (𝓝 1) ∧
        Tendsto φ atTop (𝓝 0) ∧
        IsGlobalNonlocalViscositySol J f φ (fun t x ↦ φ (x - c * t))) := by rfl

theorem isNonlocalTravelingWave_iff {J f : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsNonlocalTravelingWave J f c φ ↔
      (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧
        Tendsto φ atBot (𝓝 1) ∧
        Tendsto φ atTop (𝓝 0) ∧
        IsGlobalNonlocalViscositySol J f φ (fun t x ↦ φ (x - c * t)) := by rfl

/-- Every traveling-wave global viscosity solution has a continuous profile $\varphi$. -/
theorem IsNonlocalTravelingWave.continuous {J f : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hφ : IsNonlocalTravelingWave J f c φ) : Continuous φ := by
  have hcont := (isGlobalNonlocalViscositySol_iff.mp hφ.2.2.2).1
  have hcomp : Continuous (fun x : ℝ ↦ Function.uncurry (fun t z ↦ φ (z - c * t)) (0, x)) :=
    hcont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨Set.mem_Ici.mpr le_rfl, trivial⟩
  simpa [Function.uncurry] using hcomp

/-- Spatial translation invariance of traveling-wave global viscosity solutions. -/
theorem IsNonlocalTravelingWave.translate {J f : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hφ : IsNonlocalTravelingWave J f c φ) (h : ℝ) :
    IsNonlocalTravelingWave J f c (fun x ↦ φ (x + h)) := by
  refine ⟨fun x ↦ hφ.1 (x + h),
    hφ.2.1.comp (tendsto_atBot_add_const_right _ h tendsto_id),
    hφ.2.2.1.comp (tendsto_atTop_add_const_right _ h tendsto_id), ?_⟩
  have heq : (fun t x ↦ φ (x + h - c * t)) = fun t x ↦ (fun z ↦ φ (z + h)) (x - c * t) := by
    funext t x; dsimp only; congr 1; ring
  exact heq ▸ hφ.2.2.2.translate_space h

/-- Classical-to-viscosity traveling-wave supersolution bridge: any $C^2$ $[0, 1]$-valued profile
$w$ satisfying $\mathcal{D}_J[w](x) + c_0 w'(x) + f(w(x)) \le 0$ for all $x \in \mathbb{R}$
generates a traveling-wave viscosity supersolution $(t, x) \mapsto w(x - c_0 t)$ on
$(0, T] \times \mathbb{R}$ for every $T > 0$. -/
theorem isNonlocalViscositySupersol_travelingWave_of_classical
    {J f w : ℝ → ℝ} {c₀ : ℝ}
    (hJ : IsSymmetricLevyKernel J)
    (hw_cd : ContDiff ℝ 2 w)
    (hw_mem : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    (hw_pde : ∀ x, nonlocalPVOp J w x + c₀ * deriv w x + f (w x) ≤ 0)
    {T : ℝ} (_hT : 0 < T) :
    IsNonlocalViscositySupersol J f T (fun t x ↦ w (x - c₀ * t)) := by
  rw [isNonlocalViscositySupersol_iff]
  refine isNonlocalViscositySupersolOn_of_classical hJ subset_rfl
    ((hw_cd.continuous.comp
      (continuous_snd.sub (continuous_const.mul continuous_fst))).continuousOn
      |>.lowerSemicontinuousOn)
    ⟨1, fun t _ x ↦ abs_le.mpr ⟨by linarith [(hw_mem (x - c₀ * t)).1], (hw_mem (x - c₀ * t)).2⟩⟩
    (fun t _ ↦ (hw_cd.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (fun t₀ x₀ _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ x₀ - c₀ * s) (-c₀) t₀ := by
        simpa using ((hasDerivAt_id t₀).const_mul c₀).const_sub x₀
      exact ((hw_cd.differentiable (by decide) _).hasDerivAt.comp t₀ hd).differentiableAt)
    (fun t₀ _ _ ↦ ⟨1, zero_lt_one, (hw_cd.comp (contDiff_id.sub contDiff_const)).contDiffOn⟩)
    fun t₀ x₀ _ ↦ ?_
  have hdt : deriv (fun s ↦ w (x₀ - c₀ * s)) t₀ = -c₀ * deriv w (x₀ - c₀ * t₀) := by
    have hd_arg : HasDerivAt (fun s : ℝ ↦ x₀ - c₀ * s) (-c₀) t₀ := by
      simpa using ((hasDerivAt_id t₀).const_mul c₀).const_sub x₀
    have hd_w : HasDerivAt w (deriv w (x₀ - c₀ * t₀)) (x₀ - c₀ * t₀) :=
      (hw_cd.differentiable (by decide) _).hasDerivAt
    have hcomp := hd_w.comp t₀ hd_arg
    change deriv (w ∘ fun s ↦ x₀ - c₀ * s) t₀ = _
    rw [hcomp.deriv]; ring
  have hpv : nonlocalPVOp J (fun z ↦ w (z - c₀ * t₀)) x₀ = nonlocalPVOp J w (x₀ - c₀ * t₀) := by
    have heq : (fun z ↦ w (z - c₀ * t₀)) = fun z ↦ w (z + (-c₀ * t₀)) := by
      ext z; congr 1; ring
    rw [heq, nonlocalPVOp_translate]; congr 1; ring
  rw [hdt, hpv, reactionExt_of_mem_Icc f (hw_mem (x₀ - c₀ * t₀))]
  linarith [hw_pde (x₀ - c₀ * t₀)]

/-! ### Private global viscosity semigroup and half-relaxed limit helpers -/

private def semigrp {J f : ℝ → ℝ} {Lf : ℝ≥0}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (u₀ : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  let _ := Classical.propDecidable
  if h : Continuous u₀ ∧ ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1 then
    (existsUnique_isGlobalNonlocalViscositySol hJ hLf hf0 hf1 h.1 h.2).choose
  else fun _ _ ↦ 0

private lemma semigrp_isSol {J f : ℝ → ℝ} {Lf : ℝ≥0}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) {u₀ : ℝ → ℝ}
    (hcont : Continuous u₀) (hmem : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) :
    IsGlobalNonlocalViscositySol J f u₀ (semigrp hJ hLf hf0 hf1 u₀) := by
  classical
  dsimp [semigrp]
  split_ifs with h
  · exact (existsUnique_isGlobalNonlocalViscositySol hJ hLf hf0 hf1 h.1 h.2).choose_spec.1
  · exact absurd ⟨hcont, hmem⟩ h

private lemma semigrp_eq {J f : ℝ → ℝ} {Lf : ℝ≥0}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hcont : Continuous u₀) (hmem : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hu : IsGlobalNonlocalViscositySol J f u₀ u) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    semigrp hJ hLf hf0 hf1 u₀ t x = u t x :=
  (semigrp_isSol hJ hLf hf0 hf1 hcont hmem).unique hJ hLf hu t ht x

private lemma semigrp_zero {J f : ℝ → ℝ} {Lf : ℝ≥0}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) {u₀ : ℝ → ℝ}
    (hcont : Continuous u₀) (hmem : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    semigrp hJ hLf hf0 hf1 u₀ 0 x = u₀ x :=
  (isGlobalNonlocalViscositySol_iff.mp (semigrp_isSol hJ hLf hf0 hf1 hcont hmem)).2.2.1 x

private lemma semigrp_mem_Icc {J f : ℝ → ℝ} {Lf : ℝ≥0}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) {u₀ : ℝ → ℝ}
    (hcont : Continuous u₀) (hmem : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    semigrp hJ hLf hf0 hf1 u₀ t x ∈ Set.Icc (0 : ℝ) 1 :=
  (semigrp_isSol hJ hLf hf0 hf1 hcont hmem).mem_Icc_zero_one hJ hLf hf0 hf1 hmem t ht x

private lemma semigrp_cont_x {J f : ℝ → ℝ} {Lf : ℝ≥0}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) {u₀ : ℝ → ℝ}
    (hcont : Continuous u₀) (hmem : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) : Continuous (semigrp hJ hLf hf0 hf1 u₀ t) := by
  have hco := (isGlobalNonlocalViscositySol_iff.mp (semigrp_isSol hJ hLf hf0 hf1 hcont hmem)).1
  exact hco.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, trivial⟩

private lemma semigrp_anti_x {J f : ℝ → ℝ} {Lf : ℝ≥0}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) {u₀ : ℝ → ℝ}
    (hcont : Continuous u₀) (hmem : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hanti : Antitone u₀)
    {t : ℝ} (ht : 0 ≤ t) : Antitone (semigrp hJ hLf hf0 hf1 u₀ t) :=
  (semigrp_isSol hJ hLf hf0 hf1 hcont hmem).antitone_x hJ hLf hanti t ht

private lemma semigrp_mono {J f : ℝ → ℝ} {Lf : ℝ≥0}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) {u₀ v₀ : ℝ → ℝ}
    (hu_cont : Continuous u₀) (hu_mem : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hv_cont : Continuous v₀) (hv_mem : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ x, u₀ x ≤ v₀ x) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    semigrp hJ hLf hf0 hf1 u₀ t x ≤ semigrp hJ hLf hf0 hf1 v₀ t x :=
  (semigrp_isSol hJ hLf hf0 hf1 hu_cont hu_mem).le_of_init_le hJ hLf (fun _ _ ↦ le_rfl)
    (semigrp_isSol hJ hLf hf0 hf1 hv_cont hv_mem) hle t ht x

private lemma semigrp_translate {J f : ℝ → ℝ} {Lf : ℝ≥0}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) {u₀ : ℝ → ℝ}
    (hcont : Continuous u₀) (hmem : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1)
    (h : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    semigrp hJ hLf hf0 hf1 (fun z ↦ u₀ (z + h)) t x = semigrp hJ hLf hf0 hf1 u₀ t (x + h) :=
  semigrp_eq hJ hLf hf0 hf1 (hcont.comp (continuous_id.add continuous_const))
    (fun z ↦ hmem (z + h)) ((semigrp_isSol hJ hLf hf0 hf1 hcont hmem).translate_space h) ht x

private lemma semigrp_add {J f : ℝ → ℝ} {Lf : ℝ≥0}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) {u₀ : ℝ → ℝ}
    (hcont : Continuous u₀) (hmem : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (x : ℝ) :
    semigrp hJ hLf hf0 hf1 (semigrp hJ hLf hf0 hf1 u₀ t₁) t₂ x =
      semigrp hJ hLf hf0 hf1 u₀ (t₂ + t₁) x :=
  semigrp_eq hJ hLf hf0 hf1 (semigrp_cont_x hJ hLf hf0 hf1 hcont hmem ht₁)
    (semigrp_mem_Icc hJ hLf hf0 hf1 hcont hmem ht₁)
    ((semigrp_isSol hJ hLf hf0 hf1 hcont hmem).shift_time ht₁) ht₂ x

private lemma semigrp_le_add_exp_mul {J f : ℝ → ℝ} {Lf : ℝ≥0}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) {u₀ v₀ : ℝ → ℝ} {δ : ℝ}
    (hu_cont : Continuous u₀) (hu_mem : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hv_cont : Continuous v₀) (hv_mem : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hδ : 0 ≤ δ) (hle : ∀ x, u₀ x ≤ v₀ x + δ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    semigrp hJ hLf hf0 hf1 u₀ t x ≤
      semigrp hJ hLf hf0 hf1 v₀ t x + δ * Real.exp ((Lf : ℝ) * t) :=
  (semigrp_isSol hJ hLf hf0 hf1 hu_cont hu_mem).le_add_exp_mul hJ hLf
    (semigrp_isSol hJ hLf hf0 hf1 hv_cont hv_mem) hδ hle t ht x

private lemma limsupStar_bddBelow' {T M : ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hM : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |u n t' x'| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    BddBelow {s : ℝ | ∃ N : ℕ, ∃ ε > 0, ∀ n ≥ N, ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t| < ε → |x' - x| < ε → u n t' x' ≤ s} :=
  ⟨-M, fun _ ⟨N, _, hε, hs⟩ ↦
    (neg_le_of_abs_le (hM N t ht x)).trans
      (hs N le_rfl t ht x (by simpa using hε) (by simpa using hε))⟩

private lemma limsupStar_nonempty' {T M : ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hM : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |u n t' x'| ≤ M) (t x : ℝ) :
    {s : ℝ | ∃ N : ℕ, ∃ ε > 0, ∀ n ≥ N, ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t| < ε → |x' - x| < ε → u n t' x' ≤ s}.Nonempty :=
  ⟨M, 0, 1, zero_lt_one, fun n _ t' ht' x' _ _ ↦ (le_abs_self _).trans (hM n t' ht' x')⟩

private lemma limsupStar_le_of_eventually {T M B : ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hM : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |u n t' x'| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ)
    (hev : ∃ N : ℕ, ∃ ε > 0, ∀ n ≥ N, ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t| < ε → |x' - x| < ε → u n t' x' ≤ B) :
    limsupStar T u t x ≤ B := by
  rw [limsupStar_apply]; exact csInf_le (limsupStar_bddBelow' hM ht x) hev

private lemma le_liminfStar_of_eventually {T M B : ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hM : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |u n t' x'| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ)
    (hev : ∃ N : ℕ, ∃ ε > 0, ∀ n ≥ N, ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t| < ε → |x' - x| < ε → B ≤ u n t' x') :
    B ≤ liminfStar T u t x := by
  rw [liminfStar_apply]
  have hneg_M : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |-u n t' x'| ≤ M := fun n t' ht' x' ↦ by
    simpa using hM n t' ht' x'
  have hle : limsupStar T (fun n t' x' ↦ -u n t' x') t x ≤ -B :=
    limsupStar_le_of_eventually hneg_M ht x
      (let ⟨N, ε, hε, h⟩ := hev; ⟨N, ε, hε, fun n hn t' ht' x' h1 h2 ↦
        neg_le_neg (h n hn t' ht' x' h1 h2)⟩)
  linarith

private lemma liminfStar_le_limsupStar_of_le {T M : ℝ} {u v : ℕ → ℝ → ℝ → ℝ}
    (hMu : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |u n t' x'| ≤ M)
    (hMv : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |v n t' x'| ≤ M)
    (hle : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', u n t' x' ≤ v n t' x')
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    liminfStar T u t x ≤ limsupStar T v t x := by
  rw [liminfStar_apply, limsupStar_apply, limsupStar_apply]
  have hneg_M : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |-u n t' x'| ≤ M := fun n t' ht' x' ↦ by
    simpa using hMu n t' ht' x'
  refine le_csInf (limsupStar_nonempty' hMv t x) ?_
  rintro s₁ ⟨N₁, ε₁, hε₁, hs₁⟩
  have hneg_le : -s₁ ≤ sInf {s : ℝ | ∃ N : ℕ, ∃ ε > 0, ∀ n ≥ N, ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t| < ε → |x' - x| < ε → -u n t' x' ≤ s} := by
    refine le_csInf (limsupStar_nonempty' hneg_M t x) ?_
    rintro s₂ ⟨N₂, ε₂, hε₂, hs₂⟩
    let n : ℕ := max N₁ N₂
    have h1 : v n t x ≤ s₁ :=
      hs₁ n (le_max_left _ _) t ht x (by simpa using hε₁) (by simpa using hε₁)
    have h2 : -u n t x ≤ s₂ :=
      hs₂ n (le_max_right _ _) t ht x (by simpa using hε₂) (by simpa using hε₂)
    linarith [hle n t ht x]
  linarith

private lemma iSup_le_liminfStar_of_monotone_continuous {T M : ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hM : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |u n t' x'| ≤ M)
    (hmono : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', u n t' x' ≤ u (n + 1) t' x')
    (hcont : ∀ n, ContinuousOn (Function.uncurry (u n)) (Set.Icc 0 T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    (⨆ n, u n t x) ≤ liminfStar T u t x := by
  have hmono_le : ∀ {m n}, m ≤ n → ∀ t' ∈ Set.Icc 0 T, ∀ x', u m t' x' ≤ u n t' x' := by
    intro m n hmn; induction hmn with
    | refl => intro _ _ _; exact le_rfl
    | step _ ih => intro t' ht' x'; exact (ih t' ht' x').trans (hmono _ t' ht' x')
  refine ciSup_le fun n ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hca := Metric.continuousWithinAt_iff.mp ((hcont n) (t, x) ⟨ht, trivial⟩) ε hε
  obtain ⟨δ, hδ, hball⟩ := hca
  have hge : u n t x - ε ≤ liminfStar T u t x :=
    le_liminfStar_of_eventually hM ht x ⟨n, δ, hδ, fun m hm t' ht' x' h1 h2 ↦ by
      have hdist : dist (t', x') (t, x) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2
      have hclose : |u n t' x' - u n t x| < ε := by
        simpa [Function.uncurry, Real.dist_eq] using hball ⟨ht', trivial⟩ hdist
      have hle_m : u n t' x' ≤ u m t' x' := hmono_le hm t' ht' x'
      linarith [(abs_lt.mp hclose).1]⟩
  linarith

/-! ### Running-infimum helper for non-monotone traveling waves -/

private lemma uniformContinuous_of_tendsto_atBot_atTop {φ : ℝ → ℝ} {L₀ L₁ : ℝ}
    (hcont : Continuous φ) (hbot : Tendsto φ atBot (𝓝 L₁)) (htop : Tendsto φ atTop (𝓝 L₀)) :
    UniformContinuous φ := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := eventually_atBot.mp
    ((Metric.tendsto_nhds.mp hbot) (ε / 2) (half_pos hε))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp htop) (ε / 2) (half_pos hε))
  let M : ℝ := max (max (-M₁) M₂) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_left : ∀ z ≤ -M, |φ z - L₁| < ε / 2 := fun z hz ↦ by
    have : z ≤ M₁ := by linarith [(le_max_left (-M₁) M₂).trans (le_max_left (max (-M₁) M₂) 1)]
    simpa [Real.dist_eq] using hM₁ z this
  have hM_right : ∀ z ≥ M, |φ z - L₀| < ε / 2 := fun z hz ↦ by
    have : M₂ ≤ z := by linarith [(le_max_right (-M₁) M₂).trans (le_max_left (max (-M₁) M₂) 1)]
    simpa [Real.dist_eq] using hM₂ z this
  have huc_K := isCompact_Icc.uniformContinuousOn_of_continuous
    (hcont.continuousOn (s := Set.Icc (-M - 2) (M + 2)))
  rw [Metric.uniformContinuousOn_iff] at huc_K
  obtain ⟨δ₁, hδ₁, hK⟩ := huc_K ε hε
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun x y hxy ↦ ?_⟩
  have hxy_abs : |x - y| < min δ₁ 1 := by simpa [Real.dist_eq] using hxy
  have hxy_1 : |x - y| < 1 := lt_of_lt_of_le hxy_abs (min_le_right _ _)
  have hxy_δ : dist x y < δ₁ := lt_of_lt_of_le hxy (min_le_left _ _)
  rcases le_or_gt x (-M - 1) with hxL | hxL
  · have hyL : y ≤ -M := by linarith [(abs_lt.mp hxy_1).1]
    have h1 := hM_left x (by linarith)
    have h2 := hM_left y hyL
    rw [Real.dist_eq]; linarith [(abs_sub_le (φ x) L₁ (φ y)), abs_sub_comm L₁ (φ y)]
  · rcases le_or_gt (M + 1) x with hxR | hxR
    · have hyR : M ≤ y := by linarith [(abs_lt.mp hxy_1).2]
      have h1 := hM_right x (by linarith)
      have h2 := hM_right y hyR
      rw [Real.dist_eq]; linarith [(abs_sub_le (φ x) L₀ (φ y)), abs_sub_comm L₀ (φ y)]
    · have hxK : x ∈ Set.Icc (-M - 2) (M + 2) := ⟨by linarith, by linarith⟩
      have hyK : y ∈ Set.Icc (-M - 2) (M + 2) :=
        ⟨by linarith [(abs_lt.mp hxy_1).2], by linarith [(abs_lt.mp hxy_1).1]⟩
      exact hK x hxK y hyK hxy_δ

private lemma continuous_runningInf {φ : ℝ → ℝ}
    (huc : UniformContinuous φ) (hmem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (fun x ↦ sInf (φ '' Set.Iic x)) := by
  have hne : ∀ x, (φ '' Set.Iic x).Nonempty := fun x ↦ ⟨φ x, x, Set.mem_Iic.mpr le_rfl, rfl⟩
  have hbdd : ∀ x, BddBelow (φ '' Set.Iic x) := fun x ↦
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact (hmem y).1⟩
  have hanti : Antitone (fun x ↦ sInf (φ '' Set.Iic x)) := fun x₁ x₂ hle ↦
    csInf_le_csInf (hbdd x₂) (hne x₁) (Set.image_mono (Set.Iic_subset_Iic.mpr hle))
  have huc_hat : UniformContinuous (fun x ↦ sInf (φ '' Set.Iic x)) := by
    rw [Metric.uniformContinuous_iff] at huc ⊢
    intro ε hε
    obtain ⟨δ, hδ, hstep⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x₁ x₂ hdist ↦ ?_⟩
    have hle_diff : ∀ a b, a ≤ b → b - a < δ →
        sInf (φ '' Set.Iic a) - sInf (φ '' Set.Iic b) ≤ ε / 2 := fun a b hab hba ↦ by
      have hge : sInf (φ '' Set.Iic a) - ε / 2 ≤ sInf (φ '' Set.Iic b) := by
        refine le_csInf (hne b) ?_
        rintro _ ⟨y, hy, rfl⟩
        have hy' : y - (b - a) ≤ a := by linarith [Set.mem_Iic.mp hy]
        have h1 : sInf (φ '' Set.Iic a) ≤ φ (y - (b - a)) :=
          csInf_le (hbdd a) ⟨y - (b - a), Set.mem_Iic.mpr hy', rfl⟩
        have hclose : |φ (y - (b - a)) - φ y| < ε / 2 := by
          simpa [Real.dist_eq] using hstep (a := y - (b - a)) (b := y) (by
            rw [Real.dist_eq, show y - (b - a) - y = -(b - a) by ring, abs_neg,
              abs_of_nonneg (sub_nonneg.mpr hab)]; exact hba)
        linarith [(abs_lt.mp hclose).2]
      linarith
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total x₁ x₂ with h12 | h21
    · rw [abs_of_nonneg (sub_nonneg.mpr (hanti h12))]
      exact (hle_diff x₁ x₂ h12 (by linarith [(abs_lt.mp hdist).1])).trans_lt (by linarith)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hanti h21))]
      exact (hle_diff x₂ x₁ h21 (by linarith [(abs_lt.mp hdist).2])).trans_lt (by linarith)
  exact huc_hat.continuous

/-! ### Weinberger monotone recursion for any admissible supersolution speed -/

private lemma exists_antitone_travelingWave_of_subinvariant
    {J f φSup : ℝ → ℝ} {Lf : ℝ≥0} {c : ℝ}
    (hJ : IsNontrivialSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < f s)
    (hc : 0 < c)
    (hsup_cont : Continuous φSup)
    (hsup_mem : ∀ x, φSup x ∈ Set.Icc (0 : ℝ) 1)
    (hsup_bot : Tendsto φSup atBot (𝓝 1)) (hsup_top : Tendsto φSup atTop (𝓝 0))
    (hsup_inv : ∀ t ≥ 0, ∀ x,
      semigrp hJ.isSymmetricLevyKernel hLf hf0 hf1 φSup t (x + c * t) ≤ φSup x) :
    ∃ φ : ℝ → ℝ, Antitone φ ∧ IsNonlocalTravelingWave J f c φ := by
  let hJs := hJ.isSymmetricLevyKernel
  let S := semigrp hJs hLf hf0 hf1
  let h : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ))
  let δ : ℕ → ℝ := fun k ↦ (4 : ℝ) ^ (-(k : ℤ)) / 4
  have hh_pos : ∀ k, 0 < h k := fun k ↦ by dsimp [h]; positivity
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ_le_qtr : ∀ k, δ k ≤ 1 / 4 := fun k ↦ by
    dsimp [δ]
    have h1 : (4 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
    linarith
  have hδ_div_h : ∀ k, δ k / h k = (2 : ℝ) ^ (-(k : ℤ)) / 4 := fun k ↦ by
    dsimp [δ, h]
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    rw [h4]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
  have hh_tend : Tendsto h atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine h1.congr fun k ↦ ?_
    dsimp [h]; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  -- Initial bump ψ k x = δ k * max 0 (min 1 (-x)).
  let ψ : ℕ → ℝ → ℝ := fun k x ↦ δ k * max 0 (min 1 (-x))
  have hψ_cont : ∀ k, Continuous (ψ k) := fun k ↦
    continuous_const.mul (continuous_const.max (continuous_const.min continuous_neg))
  have hψ_anti : ∀ k, Antitone (ψ k) := fun k x₁ x₂ hle ↦
    mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl (neg_le_neg hle))) (hδ_pos k).le
  have hψ_mem : ∀ k x, ψ k x ∈ Set.Icc (0 : ℝ) 1 := fun k x ↦ by
    dsimp [ψ]
    have h0 : (0 : ℝ) ≤ max 0 (min 1 (-x)) := le_max_left _ _
    have h1 : max 0 (min 1 (-x)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hd := hδ_le_qtr k
    exact ⟨mul_nonneg (hδ_pos k).le h0, by nlinarith [hδ_pos k]⟩
  have hψ_le_δ : ∀ k x, ψ k x ≤ δ k := fun k x ↦ by
    dsimp [ψ]
    have h1 : max 0 (min 1 (-x)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    nlinarith [hδ_pos k]
  have hψ_left : ∀ k, ∀ x ≤ (-1 : ℝ), ψ k x = δ k := fun k x hx ↦ by
    dsimp [ψ]
    rw [min_eq_left (by linarith : (1 : ℝ) ≤ -x), max_eq_right zero_le_one, mul_one]
  have hψ_right : ∀ k, ∀ x ≥ (0 : ℝ), ψ k x = 0 := fun k x hx ↦ by
    dsimp [ψ]
    rw [max_eq_left ((min_le_right 1 (-x)).trans (by linarith)), mul_zero]
  -- Shift τ k so ψ k x ≤ φSup (x - τ k) everywhere.
  have hτ_ex : ∀ k, ∃ τ : ℝ, ∀ x, ψ k x ≤ φSup (x - τ) := fun k ↦ by
    obtain ⟨b, hb⟩ := eventually_atBot.mp
      (hsup_bot (isOpen_Ioi.mem_nhds (by norm_num : (1 / 4 : ℝ) < 1)))
    refine ⟨-b, fun x ↦ ?_⟩
    rcases le_or_gt x 0 with hx | hx
    · exact (hψ_le_δ k x).trans ((hδ_le_qtr k).trans (le_of_lt (hb (x - (-b)) (by linarith))))
    · rw [hψ_right k x hx.le]; exact (hsup_mem _).1
  let τ : ℕ → ℝ := fun k ↦ (hτ_ex k).choose
  have hτ_le : ∀ k x, ψ k x ≤ φSup (x - τ k) := fun k ↦ (hτ_ex k).choose_spec
  -- Weinberger monotone recursion a k n.
  let a : ℕ → ℕ → ℝ → ℝ := fun k ↦
    Nat.rec (ψ k) (fun _ prev x ↦ max (ψ k x) (S prev (h k) (x + c * h k)))
  have ha_props : ∀ k n, Continuous (a k n) ∧ Antitone (a k n) ∧
      (∀ x, a k n x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, a k n x ≤ φSup (x - τ k)) := fun k n ↦ by
    induction n with
    | zero => exact ⟨hψ_cont k, hψ_anti k, hψ_mem k, hτ_le k⟩
    | succ n ih =>
      obtain ⟨hco, han, hme, hup⟩ := ih
      have hSc : Continuous (S (a k n) (h k)) :=
        semigrp_cont_x hJs hLf hf0 hf1 hco hme (hh_pos k).le
      have hSa : Antitone (S (a k n) (h k)) :=
        semigrp_anti_x hJs hLf hf0 hf1 hco hme han (hh_pos k).le
      have hSm : ∀ x, S (a k n) (h k) x ∈ Set.Icc (0 : ℝ) 1 :=
        semigrp_mem_Icc hJs hLf hf0 hf1 hco hme (hh_pos k).le
      refine ⟨(hψ_cont k).max (hSc.comp (continuous_id.add continuous_const)),
        fun x₁ x₂ hle ↦ max_le_max (hψ_anti k hle) (hSa (by linarith)),
        fun x ↦ ⟨le_max_of_le_left (hψ_mem k x).1, max_le (hψ_mem k x).2 (hSm _).2⟩,
        fun x ↦ max_le (hτ_le k x) ?_⟩
      have h1 : S (a k n) (h k) (x + c * h k) ≤
          S (fun z ↦ φSup (z + (-τ k))) (h k) (x + c * h k) :=
        semigrp_mono hJs hLf hf0 hf1 hco hme (hsup_cont.comp (continuous_id.add continuous_const))
          (fun z ↦ hsup_mem _) (fun z ↦ by simpa [sub_eq_add_neg] using hup z) (hh_pos k).le _
      dsimp only [S] at h1 ⊢
      rw [semigrp_translate hJs hLf hf0 hf1 hsup_cont hsup_mem (-τ k) (hh_pos k).le] at h1
      have h2 := hsup_inv (h k) (hh_pos k).le (x - τ k)
      have heq : x + c * h k + -τ k = x - τ k + c * h k := by ring
      rw [heq] at h1; exact h1.trans h2
  have ha_mono : ∀ k n x, a k n x ≤ a k (n + 1) x := fun k n ↦ by
    induction n with
    | zero => intro x; exact le_max_left _ _
    | succ n ih =>
      intro x
      exact max_le_max le_rfl (semigrp_mono hJs hLf hf0 hf1
        (ha_props k n).1 (ha_props k n).2.2.1 (ha_props k (n + 1)).1 (ha_props k (n + 1)).2.2.1
        ih (hh_pos k).le _)
  -- Lower bound from S (a k 0) along discrete steps n * h k.
  have ha_ge_init : ∀ (k n : ℕ) (x : ℝ),
      S (a k 0) ((n : ℝ) * h k) (x + c * ((n : ℝ) * h k)) ≤ a k n x := fun k n ↦ by
    induction n with
    | zero =>
      intro x; simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      dsimp only [S]; rw [semigrp_zero hJs hLf hf0 hf1 (ha_props k 0).1 (ha_props k 0).2.2.1]
    | succ n ih =>
      intro x
      have htime : ((n + 1 : ℕ) : ℝ) * h k = h k + (n : ℝ) * h k := by push_cast; ring
      dsimp only [S]
      rw [htime, ← semigrp_add hJs hLf hf0 hf1 (ha_props k 0).1 (ha_props k 0).2.2.1
        (mul_nonneg (Nat.cast_nonneg n) (hh_pos k).le) (hh_pos k).le]
      have hsh := semigrp_translate hJs hLf hf0 hf1
        (semigrp_cont_x hJs hLf hf0 hf1 (ha_props k 0).1 (ha_props k 0).2.2.1
          (mul_nonneg (Nat.cast_nonneg n) (hh_pos k).le))
        (semigrp_mem_Icc hJs hLf hf0 hf1 (ha_props k 0).1 (ha_props k 0).2.2.1
          (mul_nonneg (Nat.cast_nonneg n) (hh_pos k).le))
        (c * ((n : ℝ) * h k)) (hh_pos k).le (x + c * h k)
      have harg : x + c * (h k + (n : ℝ) * h k) = x + c * h k + c * ((n : ℝ) * h k) := by ring
      rw [harg, ← hsh]
      have hmono := semigrp_mono hJs hLf hf0 hf1
        ((semigrp_cont_x hJs hLf hf0 hf1 (ha_props k 0).1 (ha_props k 0).2.2.1
          (mul_nonneg (Nat.cast_nonneg n) (hh_pos k).le)).comp
            (continuous_id.add continuous_const))
        (fun z ↦ semigrp_mem_Icc hJs hLf hf0 hf1 (ha_props k 0).1 (ha_props k 0).2.2.1
          (mul_nonneg (Nat.cast_nonneg n) (hh_pos k).le) _)
        (ha_props k n).1 (ha_props k n).2.2.1 ih (hh_pos k).le (x + c * h k)
      exact hmono.trans (le_max_right _ _)
  -- Discrete grid-time two-sided semigroup bounds for a k n.
  have hgrid_upper : ∀ (k m n : ℕ) (x : ℝ),
      S (a k n) ((m : ℝ) * h k) x ≤ a k (n + m) (x - c * ((m : ℝ) * h k)) := fun k m ↦ by
    induction m with
    | zero =>
      intro n x; simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, add_zero]
      dsimp only [S]; rw [semigrp_zero hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1]
    | succ m ih =>
      intro n x
      have htime : ((m + 1 : ℕ) : ℝ) * h k = (m : ℝ) * h k + h k := by push_cast; ring
      dsimp only [S]
      rw [htime, ← semigrp_add hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1
        (hh_pos k).le (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le)]
      have hstep : ∀ z, S (a k n) (h k) z ≤ a k (n + 1) (z + (-c * h k)) := fun z ↦ by
        have h1 : S (a k n) (h k) ((z + (-c * h k)) + c * h k) ≤ a k (n + 1) (z + (-c * h k)) :=
          le_max_right _ _
        simpa [add_assoc] using h1
      have h1 := semigrp_mono hJs hLf hf0 hf1
        (v₀ := fun z ↦ a k (n + 1) (z + (-c * h k)))
        (semigrp_cont_x hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1 (hh_pos k).le)
        (semigrp_mem_Icc hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1 (hh_pos k).le)
        ((ha_props k (n + 1)).1.comp (continuous_id.add continuous_const))
        (fun z ↦ (ha_props k (n + 1)).2.2.1 _)
        hstep (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le) x
      rw [semigrp_translate hJs hLf hf0 hf1 (ha_props k (n + 1)).1 (ha_props k (n + 1)).2.2.1
        (-c * h k) (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le)] at h1
      have h2 := ih (n + 1) (x + -c * h k)
      have hidx : n + 1 + m = n + (m + 1) := by omega
      have harg : x + -c * h k - c * ((m : ℝ) * h k) = x - c * ((m : ℝ) * h k + h k) := by ring
      rw [hidx, harg] at h2
      exact h1.trans h2
  have hgrid_lower : ∀ (k m n : ℕ) (x : ℝ),
      a k (n + m) (x - c * ((m : ℝ) * h k)) ≤
        S (a k n) ((m : ℝ) * h k) x +
          (m : ℝ) * δ k * Real.exp ((Lf : ℝ) * ((m : ℝ) * h k)) := fun k m ↦ by
    induction m with
    | zero =>
      intro n x; simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, add_zero]
      dsimp only [S]; rw [semigrp_zero hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1]
    | succ m ih =>
      intro n x
      have htime : ((m + 1 : ℕ) : ℝ) * h k = (m : ℝ) * h k + h k := by push_cast; ring
      dsimp only [S]
      rw [htime, ← semigrp_add hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1
        (hh_pos k).le (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le)]
      have hih := ih (n + 1) (x + -c * h k)
      have hidx : n + 1 + m = n + (m + 1) := by omega
      have harg : x + -c * h k - c * ((m : ℝ) * h k) = x - c * ((m : ℝ) * h k + h k) := by ring
      rw [hidx, harg] at hih
      have hstep : ∀ z, a k (n + 1) (z + (-c * h k)) ≤ S (a k n) (h k) z + δ k := fun z ↦ by
        change max (ψ k (z + -c * h k)) (S (a k n) (h k) (z + -c * h k + c * h k)) ≤ _
        rw [show z + -c * h k + c * h k = z by ring]
        have hnn := (semigrp_mem_Icc hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1
          (hh_pos k).le z).1
        exact max_le (by linarith [hψ_le_δ k (z + -c * h k)]) (by linarith [hδ_pos k])
      have h1 := semigrp_le_add_exp_mul hJs hLf hf0 hf1
        (u₀ := fun z ↦ a k (n + 1) (z + (-c * h k)))
        ((ha_props k (n + 1)).1.comp (continuous_id.add continuous_const))
        (fun z ↦ (ha_props k (n + 1)).2.2.1 _)
        (semigrp_cont_x hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1 (hh_pos k).le)
        (semigrp_mem_Icc hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1 (hh_pos k).le)
        (hδ_pos k).le hstep (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le) x
      rw [semigrp_translate hJs hLf hf0 hf1 (ha_props k (n + 1)).1 (ha_props k (n + 1)).2.2.1
        (-c * h k) (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le)] at h1
      have hexp_mono : Real.exp ((Lf : ℝ) * ((m : ℝ) * h k)) ≤
          Real.exp ((Lf : ℝ) * ((m : ℝ) * h k + h k)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hh_pos k]) Lf.val_nonneg)
      have hcomb : ((m : ℝ) + 1) * δ k * Real.exp ((Lf : ℝ) * ((m : ℝ) * h k)) ≤
          (((m + 1 : ℕ) : ℝ)) * δ k * Real.exp ((Lf : ℝ) * ((m : ℝ) * h k + h k)) := by
        push_cast
        exact mul_le_mul_of_nonneg_left hexp_mono (by positivity)
      linarith
  -- Monotone limit A k x := ⨆ n, a k n x.
  let A : ℕ → ℝ → ℝ := fun k x ↦ ⨆ n, a k n x
  have hA_bdd : ∀ k x, BddAbove (Set.range fun n ↦ a k n x) := fun k x ↦
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (ha_props k n).2.2.1 x |>.2⟩
  have hA_mem : ∀ k x, A k x ∈ Set.Icc (0 : ℝ) 1 := fun k x ↦
    ⟨((ha_props k 0).2.2.1 x).1.trans (le_ciSup (hA_bdd k x) 0),
      ciSup_le fun n ↦ ((ha_props k n).2.2.1 x).2⟩
  have hA_anti : ∀ k, Antitone (A k) := fun k x₁ x₂ hle ↦
    ciSup_le fun n ↦ ((ha_props k n).2.1 hle).trans (le_ciSup (hA_bdd k x₁) n)
  have hA_le_sup : ∀ k x, A k x ≤ φSup (x - τ k) := fun k x ↦
    ciSup_le fun n ↦ (ha_props k n).2.2.2 x
  -- Show A k (-∞) = 1 via halfline_invasion on S (a k 0).
  have hA_bot : ∀ k, Tendsto (A k) atBot (𝓝 1) := fun k ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let lam : ℝ := max (1 - ε / 2) (1 / 2)
    have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt (by linarith) (by norm_num)⟩
    obtain ⟨T₀, _, hinv⟩ := halfline_invasion hJ hLf hf0 hf1 hf_pos
      (semigrp_isSol hJs hLf hf0 hf1 (ha_props k 0).1 (ha_props k 0).2.2.1)
      (ha_props k 0).2.2.1 ⟨δ k, hδ_pos k, -1, fun x hx ↦ (hψ_left k x hx).ge⟩ hlam_mem 0
    obtain ⟨n, hn⟩ := exists_nat_gt (T₀ / h k)
    have hnT : T₀ ≤ (n : ℝ) * h k := le_of_lt ((div_lt_iff₀ (hh_pos k)).mp hn)
    rw [eventually_atBot]
    refine ⟨-c * ((n : ℝ) * h k), fun x hx ↦ ?_⟩
    have hgt : lam < S (a k 0) ((n : ℝ) * h k) (x + c * ((n : ℝ) * h k)) :=
      hinv ((n : ℝ) * h k) hnT (x + c * ((n : ℝ) * h k)) (by linarith)
    have hleA : S (a k 0) ((n : ℝ) * h k) (x + c * ((n : ℝ) * h k)) ≤ A k x :=
      (ha_ge_init k n x).trans (le_ciSup (hA_bdd k x) n)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_left (1 - ε / 2) (1 / 2)], by linarith [(hA_mem k x).2]⟩
  have hA_top : ∀ k, Tendsto (A k) atTop (𝓝 0) := fun k ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hsup_top.comp (tendsto_atTop_add_const_right _ (-τ k) tendsto_id))
      (fun x ↦ (hA_mem k x).1) (fun x ↦ by simpa [sub_eq_add_neg] using hA_le_sup k x)
  -- Normalization shift xShift k := sSup {x | 1 / 2 ≤ A k x}.
  let xShift : ℕ → ℝ := fun k ↦ sSup {x : ℝ | (1 / 2 : ℝ) ≤ A k x}
  have hxShift_ne : ∀ k, {x : ℝ | (1 / 2 : ℝ) ≤ A k x}.Nonempty := fun k ↦ by
    obtain ⟨x₀, hx₀⟩ := eventually_atBot.mp
      ((hA_bot k) (isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    exact ⟨x₀, le_of_lt (hx₀ x₀ le_rfl)⟩
  have hxShift_bdd : ∀ k, BddAbove {x : ℝ | (1 / 2 : ℝ) ≤ A k x} := fun k ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((hA_top k) (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    refine ⟨M, fun x hx ↦ ?_⟩
    by_contra hgt; push Not at hgt
    have hlt := Set.mem_Iio.mp (hM x hgt.le); linarith [Set.mem_ofPred_eq.mp hx]
  let ATilde : ℕ → ℝ → ℝ := fun k x ↦ A k (x + xShift k)
  have hATilde_anti : ∀ k, Antitone (ATilde k) := fun k x₁ x₂ hle ↦
    hA_anti k (by linarith)
  have hATilde_mem : ∀ k x, ATilde k x ∈ Set.Icc (0 : ℝ) 1 := fun k x ↦ hA_mem k _
  have hATilde_left : ∀ k, ∀ x < 0, (1 / 2 : ℝ) ≤ ATilde k x := fun k x hx ↦ by
    obtain ⟨y, hy, hlt⟩ := (lt_csSup_iff (hxShift_bdd k) (hxShift_ne k)).mp
      (show x + xShift k < xShift k by linarith)
    exact (Set.mem_ofPred_eq.mp hy).trans (hA_anti k hlt.le)
  have hATilde_right : ∀ k, ∀ x > 0, ATilde k x ≤ 1 / 2 := fun k x hx ↦ by
    by_contra hgt; push Not at hgt
    have hle := le_csSup (hxShift_bdd k) (show x + xShift k ∈ {z : ℝ | (1 / 2 : ℝ) ≤ A k z} from
      hgt.le)
    linarith
  -- Apply Helly's selection principle to ATilde.
  obtain ⟨σ, φ, hσ_sm, hφ_anti, hφ_mem, hφ_left, hhelly_up, hhelly_lo⟩ :=
    exists_antitone_helly_limit hATilde_anti hATilde_mem
  have hφ_left_half : ∀ x ≤ 0, (1 / 2 : ℝ) ≤ φ x := by
    have hlt0 : ∀ x < 0, (1 / 2 : ℝ) ≤ φ x := fun x hx ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ₀, hδ₀, N, hN⟩ := hhelly_up x ε hε
      have h1 := hATilde_left (σ N) x hx
      have h2 := hN N le_rfl x (by linarith)
      linarith
    intro x hx
    rcases lt_or_eq_of_le hx with hlt | rfl
    · exact hlt0 x hlt
    · rw [← hφ_left 0, leftLimFun_apply]
      refine le_csInf ⟨φ (-1), -1, Set.mem_Iio.mpr (by norm_num), rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩; exact hlt0 y (Set.mem_Iio.mp hy)
  have hφ_right_half : ∀ x > 0, φ x ≤ 1 / 2 := fun x hx ↦ by
    have hright_le : rightLimFun φ (x / 2) ≤ 1 / 2 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ₀, hδ₀, N, hN⟩ := hhelly_lo (x / 2) ε hε
      have h1 := hATilde_right (σ N) (x / 2) (half_pos hx)
      have h2 := hN N le_rfl (x / 2) (by linarith)
      linarith
    rw [← hφ_left x]
    exact (leftLimFun_le_rightLimFun_of_lt hφ_mem (by linarith)).trans hright_le
  -- Pass to the traveling wave via the half-relaxed sandwich theorem.
  refine ⟨φ, hφ_anti, ?_⟩
  rw [isNonlocalTravelingWave_iff]
  have hsand_res := isGlobalNonlocalViscositySol_travelingWave_of_halfRelaxed_sandwich
    hJ hLf hf0 hf1 hf_pos hc hφ_anti hφ_mem hφ_left_half hφ_right_half ?_
  · exact ⟨hφ_mem, hsand_res.2.1, hsand_res.2.2.1, hsand_res.2.2.2⟩
  intro T hT
  let uSeq : ℕ → ℕ → ℝ → ℝ → ℝ := fun k n t x ↦ S (a k n) t (x + xShift k)
  have huSeq_sol : ∀ k n,
      IsGlobalNonlocalViscositySol J f (fun z ↦ a k n (z + xShift k)) (uSeq k n) := fun k n ↦
    (semigrp_isSol hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1).translate_space (xShift k)
  have huSeq_mem : ∀ k n, ∀ t ∈ Set.Icc 0 T, ∀ x, uSeq k n t x ∈ Set.Icc (0 : ℝ) 1 :=
    fun k n t ht _ ↦ semigrp_mem_Icc hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1 ht.1 _
  have huSeq_bdd : ∀ k n, ∀ t ∈ Set.Icc 0 T, ∀ x, |uSeq k n t x| ≤ 1 := fun k n t ht x ↦
    abs_le.mpr ⟨by linarith [(huSeq_mem k n t ht x).1], (huSeq_mem k n t ht x).2⟩
  have huSeq_mono : ∀ k n, ∀ t ∈ Set.Icc 0 T, ∀ x, uSeq k n t x ≤ uSeq k (n + 1) t x :=
    fun k n t ht x ↦ semigrp_mono hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1
      (ha_props k (n + 1)).1 (ha_props k (n + 1)).2.2.1 (ha_mono k n) ht.1 _
  have huSeq_cont : ∀ k n,
      ContinuousOn (Function.uncurry (uSeq k n)) (Set.Icc 0 T ×ˢ Set.univ) := fun k n ↦
    (isGlobalNonlocalViscositySol_iff.mp (huSeq_sol k n)).1.mono
      (Set.prod_mono (fun _ ht ↦ ht.1) subset_rfl)
  let W : ℕ → ℝ → ℝ → ℝ := fun k ↦ limsupStar T (uSeq k)
  let U : ℕ → ℝ → ℝ → ℝ := fun k ↦ liminfStar T (uSeq k)
  have hW_sub : ∀ k, IsNonlocalViscositySubsol J f T (W k) := fun k ↦
    isNonlocalViscositySubsol_limsupStar hJs hLf.continuousOn ⟨1, huSeq_bdd k⟩
      (fun n ↦ ((isGlobalNonlocalViscositySol_iff.mp (huSeq_sol k n)).2.2.2 T hT).1)
  have hU_sup : ∀ k, IsNonlocalViscositySupersol J f T (U k) := fun k ↦
    isNonlocalViscositySupersol_liminfStar hJs hLf.continuousOn ⟨1, huSeq_bdd k⟩
      (fun n ↦ ((isGlobalNonlocalViscositySol_iff.mp (huSeq_sol k n)).2.2.2 T hT).2)
  have hW_bdd : ∀ k, ∀ t ∈ Set.Icc 0 T, ∀ x, |W k t x| ≤ 1 := fun k t ht x ↦
    abs_limsupStar_le (huSeq_bdd k) ht x
  have hU_bdd : ∀ k, ∀ t ∈ Set.Icc 0 T, ∀ x, |U k t x| ≤ 1 := fun k t ht x ↦ by
    dsimp [U]; rw [liminfStar_apply, abs_neg]
    exact abs_limsupStar_le (fun n t' ht' x' ↦ by simpa using huSeq_bdd k n t' ht' x') ht x
  have hUW_le : ∀ k, ∀ t ∈ Set.Icc 0 T, ∀ x, U k t x ≤ W k t x := fun k t ht x ↦
    liminfStar_le_limsupStar_of_le (huSeq_bdd k) (huSeq_bdd k) (fun _ _ _ _ ↦ le_rfl) ht x
  -- Short-time shift bounds for W k (upper) and U k (lower).
  have hW_upper : ∀ η > 0, ∃ C > 0, ∀ k, ∀ t ∈ Set.Icc 0 T, ∀ x,
      W k t x ≤ ATilde k (x - c * t - 2 * η) + C * h k := fun η hη ↦ by
    obtain ⟨C, hC_pos, hshort⟩ :=
      IsGlobalNonlocalViscositySol.antitone_short_time_bounds hJs hLf hη
    refine ⟨C, hC_pos, fun k t ht x ↦ ?_⟩
    let ε₀ : ℝ := η / (1 + c)
    have hε₀ : 0 < ε₀ := by positivity
    refine limsupStar_le_of_eventually (huSeq_bdd k) ht x ⟨0, ε₀, hε₀, fun n _ t' ht' x' h1 h2 ↦ ?_⟩
    let m : ℕ := Nat.floor (t' / h k)
    let r : ℝ := t' - (m : ℝ) * h k
    have hm_le : (m : ℝ) * h k ≤ t' :=
      (le_div_iff₀ (hh_pos k)).mp (Nat.floor_le (div_nonneg ht'.1 (hh_pos k).le))
    have ht'_lt : t' < ((m : ℝ) + 1) * h k := (div_lt_iff₀ (hh_pos k)).mp (Nat.lt_floor_add_one _)
    have hr_nn : 0 ≤ r := sub_nonneg.mpr hm_le
    have hr_le : r ≤ h k := by dsimp [r]; linarith
    have hu_split : uSeq k n t' x' =
        S (S (a k n) ((m : ℝ) * h k)) r (x' + xShift k) := by
      dsimp [uSeq, S]
      rw [semigrp_add hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1
        (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le) hr_nn,
        show r + (m : ℝ) * h k = t' by dsimp [r]; ring]
    have hstep := (hshort (S (a k n) ((m : ℝ) * h k)) (S (S (a k n) ((m : ℝ) * h k)))
      (semigrp_isSol hJs hLf hf0 hf1
        (semigrp_cont_x hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1
          (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le))
        (semigrp_mem_Icc hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1
          (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le)))
      (semigrp_anti_x hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1 (ha_props k n).2.1
        (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le))
      (semigrp_mem_Icc hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1
        (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le))
      r hr_nn (x' + xShift k)).2
    have hgrid := (hgrid_upper k m n (x' + xShift k - η)).trans
      (le_ciSup (hA_bdd k _) (n + m))
    have harg_le : x - c * t - 2 * η + xShift k ≤ x' + xShift k - η - c * ((m : ℝ) * h k) := by
      have h1a := abs_lt.mp h1
      have h2a := abs_lt.mp h2
      have hεc : (1 + c) * ε₀ = η := by dsimp [ε₀]; field_simp [(by linarith : 1 + c ≠ 0)]
      nlinarith
    have hA_le := hA_anti k harg_le
    rw [hu_split]
    have hCr : C * r ≤ C * h k := mul_le_mul_of_nonneg_left hr_le hC_pos.le
    dsimp [ATilde, A] at hgrid hA_le ⊢
    linarith
  have hU_lower : ∀ η > 0, ∃ C > 0, ∀ k, ∀ t ∈ Set.Icc 0 T, ∀ x,
      ATilde k (x - c * t + η + c * h k) -
        T * (δ k / h k) * Real.exp ((Lf : ℝ) * T) - C * h k ≤ U k t x := fun η hη ↦ by
    obtain ⟨C, hC_pos, hshort⟩ :=
      IsGlobalNonlocalViscositySol.antitone_short_time_bounds hJs hLf hη
    refine ⟨C, hC_pos, fun k t ht x ↦ ?_⟩
    have hsup_le_U : (⨆ n, uSeq k n t x) ≤ U k t x :=
      iSup_le_liminfStar_of_monotone_continuous (huSeq_bdd k) (huSeq_mono k) (huSeq_cont k) ht x
    let m : ℕ := Nat.floor (t / h k)
    let r : ℝ := t - (m : ℝ) * h k
    have hm_le : (m : ℝ) * h k ≤ t :=
      (le_div_iff₀ (hh_pos k)).mp (Nat.floor_le (div_nonneg ht.1 (hh_pos k).le))
    have ht_lt : t < ((m : ℝ) + 1) * h k := (div_lt_iff₀ (hh_pos k)).mp (Nat.lt_floor_add_one _)
    have hr_nn : 0 ≤ r := sub_nonneg.mpr hm_le
    have hr_le : r ≤ h k := by dsimp [r]; linarith
    have hm_T : (m : ℝ) * h k ≤ T := hm_le.trans ht.2
    have hm_err : (m : ℝ) * δ k * Real.exp ((Lf : ℝ) * ((m : ℝ) * h k)) ≤
        T * (δ k / h k) * Real.exp ((Lf : ℝ) * T) := by
      have hm_div : (m : ℝ) * δ k = ((m : ℝ) * h k) * (δ k / h k) := by
        field_simp [(hh_pos k).ne']
      rw [hm_div]
      refine mul_le_mul (mul_le_mul_of_nonneg_right hm_T (by positivity))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_T Lf.val_nonneg))
        (Real.exp_nonneg _) (by positivity)
    have hA_le_sup : ATilde k (x - c * t + η + c * h k) ≤
        (⨆ n, uSeq k n t x) + T * (δ k / h k) * Real.exp ((Lf : ℝ) * T) + C * h k := by
      have harg_le : x + xShift k + η - c * ((m : ℝ) * h k) ≤
          x - c * t + η + c * h k + xShift k := by nlinarith
      refine (hA_anti k harg_le).trans ?_
      refine ciSup_le fun n ↦ ?_
      have hgl := hgrid_lower k m n (x + xShift k + η)
      have ha_le : a k n (x + xShift k + η - c * ((m : ℝ) * h k)) ≤
          a k (n + m) (x + xShift k + η - c * ((m : ℝ) * h k)) := by
        have hinc : ∀ d, a k n (x + xShift k + η - c * ((m : ℝ) * h k)) ≤
            a k (n + d) (x + xShift k + η - c * ((m : ℝ) * h k)) := fun d ↦ by
          induction d with
          | zero => exact le_rfl
          | succ d ih => exact ih.trans (ha_mono k (n + d) _)
        exact hinc m
      have hstep := (hshort (S (a k n) ((m : ℝ) * h k)) (S (S (a k n) ((m : ℝ) * h k)))
        (semigrp_isSol hJs hLf hf0 hf1
          (semigrp_cont_x hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1
            (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le))
          (semigrp_mem_Icc hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1
            (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le)))
        (semigrp_anti_x hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1 (ha_props k n).2.1
          (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le))
        (semigrp_mem_Icc hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1
          (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le))
        r hr_nn (x + xShift k)).1
      have hu_split : S (S (a k n) ((m : ℝ) * h k)) r (x + xShift k) = uSeq k n t x := by
        dsimp [uSeq, S]
        rw [semigrp_add hJs hLf hf0 hf1 (ha_props k n).1 (ha_props k n).2.2.1
          (mul_nonneg (Nat.cast_nonneg m) (hh_pos k).le) hr_nn,
          show r + (m : ℝ) * h k = t by dsimp [r]; ring]
      have hu_le_sup : uSeq k n t x ≤ ⨆ j, uSeq k j t x :=
        le_ciSup (f := fun j ↦ uSeq k j t x)
          ⟨1, by rintro _ ⟨j, rfl⟩; exact (huSeq_mem k j t ht x).2⟩ n
      have hCr : C * r ≤ C * h k := mul_le_mul_of_nonneg_left hr_le hC_pos.le
      rw [hu_split] at hstep
      linarith
    linarith
  -- Outer half-relaxed limits along the Helly subsequence σ.
  let uBar : ℝ → ℝ → ℝ := limsupStar T (fun k ↦ W (σ k))
  let uUnd : ℝ → ℝ → ℝ := liminfStar T (fun k ↦ U (σ k))
  refine ⟨uBar, uUnd,
    isNonlocalViscositySubsol_limsupStar hJs hLf.continuousOn ⟨1, fun k ↦ hW_bdd (σ k)⟩
      (fun k ↦ hW_sub (σ k)),
    isNonlocalViscositySupersol_liminfStar hJs hLf.continuousOn ⟨1, fun k ↦ hU_bdd (σ k)⟩
      (fun k ↦ hU_sup (σ k)),
    fun t ht x ↦ ⟨?_, ?_, ?_⟩⟩
  · -- rightLimFun φ (x - c * t) ≤ uUnd t x
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ_h, hδ_h, N₁, hN₁⟩ := hhelly_lo (x - c * t) (ε / 2) (half_pos hε)
    let η : ℝ := δ_h / 4
    have hη : 0 < η := by positivity
    obtain ⟨C, hC_pos, hU_lo⟩ := hU_lower η hη
    let ε₀ : ℝ := η / (1 + c)
    have hε₀ : 0 < ε₀ := by positivity
    have hh_sub : Tendsto (fun k ↦ h (σ k)) atTop (𝓝 0) :=
      hh_tend.comp hσ_sm.tendsto_atTop
    have herr_tend : Tendsto
        (fun k ↦ T * (δ (σ k) / h (σ k)) * Real.exp ((Lf : ℝ) * T) + C * h (σ k))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ δ (σ k) / h (σ k)) atTop (𝓝 0) := by
        have hdiv : Tendsto (fun k ↦ h (σ k) / 4) atTop (𝓝 0) := by
          simpa [zero_div] using hh_sub.div_const 4
        exact hdiv.congr fun k ↦ by rw [hδ_div_h]
      have h2 := (((tendsto_const_nhds (x := T)).mul h1).mul
        (tendsto_const_nhds (x := Real.exp ((Lf : ℝ) * T)))).add
        ((tendsto_const_nhds (x := C)).mul hh_sub)
      simpa using h2
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hh_sub (isOpen_Iio.mem_nhds (div_pos hη hc)))
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (herr_tend (isOpen_Iio.mem_nhds (half_pos hε)))
    have hge : rightLimFun φ (x - c * t) - ε ≤ uUnd t x :=
      le_liminfStar_of_eventually (fun k ↦ hU_bdd (σ k)) ht x
        ⟨max N₁ (max N₂ N₃), ε₀, hε₀, fun k hk t' ht' x' h1 h2 ↦ by
          have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
          have hk2 : N₂ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
          have hk3 : N₃ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
          have hch : c * h (σ k) < η := by
            have := (lt_div_iff₀ hc).mp (Set.mem_Iio.mp (hN₂ k hk2)); linarith
          have h1a := abs_lt.mp h1
          have h2a := abs_lt.mp h2
          have hεc : (1 + c) * ε₀ = η := by dsimp [ε₀]; field_simp [(by linarith : 1 + c ≠ 0)]
          have harg_lt : x' - c * t' + η + c * h (σ k) < (x - c * t) + δ_h := by
            dsimp [η] at hεc hch ⊢; nlinarith
          have hlo1 := hN₁ k hk1 _ harg_lt
          have hlo2 := hU_lo (σ k) t' ht' x'
          have herr_lt : T * (δ (σ k) / h (σ k)) * Real.exp ((Lf : ℝ) * T) + C * h (σ k) < ε / 2 :=
            Set.mem_Iio.mp (hN₃ k hk3)
          linarith⟩
    linarith
  · exact liminfStar_le_limsupStar_of_le (fun k ↦ hU_bdd (σ k)) (fun k ↦ hW_bdd (σ k))
      (fun k t' ht' x' ↦ hUW_le (σ k) t' ht' x') ht x
  · -- uBar t x ≤ leftLimFun φ (x - c * t)
    rw [hφ_left]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ_h, hδ_h, N₁, hN₁⟩ := hhelly_up (x - c * t) (ε / 2) (half_pos hε)
    let η : ℝ := δ_h / 4
    have hη : 0 < η := by positivity
    obtain ⟨C, hC_pos, hW_up⟩ := hW_upper η hη
    let ε₀ : ℝ := η / (1 + c)
    have hε₀ : 0 < ε₀ := by positivity
    have hh_sub : Tendsto (fun k ↦ h (σ k)) atTop (𝓝 0) :=
      hh_tend.comp hσ_sm.tendsto_atTop
    have hCh_tend : Tendsto (fun k ↦ C * h (σ k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul hh_sub
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hCh_tend (isOpen_Iio.mem_nhds (half_pos hε)))
    refine limsupStar_le_of_eventually (fun k ↦ hW_bdd (σ k)) ht x
      ⟨max N₁ N₂, ε₀, hε₀, fun k hk t' ht' x' h1 h2 ↦ ?_⟩
    have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
    have hk2 : N₂ ≤ k := (le_max_right _ _).trans hk
    have h1a := abs_lt.mp h1
    have h2a := abs_lt.mp h2
    have hεc : (1 + c) * ε₀ = η := by dsimp [ε₀]; field_simp [(by linarith : 1 + c ≠ 0)]
    have harg_gt : (x - c * t) - δ_h < x' - c * t' - 2 * η := by
      dsimp [η] at hεc ⊢; nlinarith
    have hup1 := hN₁ k hk1 _ harg_gt
    have hup2 := hW_up (σ k) t' ht' x'
    have hCh : C * h (σ k) < ε / 2 := Set.mem_Iio.mp (hN₂ k hk2)
    linarith

/-! ### Main minimal-speed existence and dichotomy theorem -/

/-- Monostable nonlocal traveling-wave existence and minimal-speed dichotomy: given a nontrivial
symmetric nonnegative Lévy kernel $J$, a monostable reaction $f$ Lipschitz on $[0, 1]$ with
$f(0) = f(1) = 0$ and $f(s) > 0$ on $(0, 1)$, and any continuous antitone $(1 \to 0)$
traveling-wave viscosity supersolution $w$ at speed $c_0$, there exists a minimal speed
$c^* \in (0, c_0]$ such that:
1. for every $c \ge c^*$, there exists an antitone continuous $(1 \to 0)$ traveling-wave global
   viscosity solution $(c, \varphi)$;
2. for every $c < c^*$, no $(1 \to 0)$ traveling-wave global viscosity solution exists. -/
theorem exists_monostable_travelingWave_of_supersol
    {J f w : ℝ → ℝ} {Lf : ℝ≥0} {c₀ : ℝ}
    (hJ : IsNontrivialSymmetricLevyKernel J)
    (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < f s)
    (hw_cont : Continuous w) (hw_anti : Antitone w)
    (hw_mem : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    (hw_bot : Tendsto w atBot (𝓝 1)) (hw_top : Tendsto w atTop (𝓝 0))
    (hw_sup : ∀ T > 0, IsNonlocalViscositySupersol J f T (fun t x ↦ w (x - c₀ * t))) :
    ∃ cStar > 0, cStar ≤ c₀ ∧
      (∀ c ≥ cStar, ∃ φ : ℝ → ℝ, Antitone φ ∧ IsNonlocalTravelingWave J f c φ) ∧
      (∀ c < cStar, ¬∃ φ : ℝ → ℝ, IsNonlocalTravelingWave J f c φ) := by
  let hJs := hJ.isSymmetricLevyKernel
  let S := semigrp hJs hLf hf0 hf1
  -- Admissible supersolution speed set C_set.
  let C_set : Set ℝ := {c : ℝ | ∃ φ : ℝ → ℝ, Continuous φ ∧ Antitone φ ∧
    (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) ∧ Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0) ∧
    ∀ t ≥ 0, ∀ x, S φ t (x + c * t) ≤ φ x}
  -- 1. c₀ ∈ C_set via w.
  have hc₀_mem : c₀ ∈ C_set := by
    refine ⟨w, hw_cont, hw_anti, hw_mem, hw_bot, hw_top, fun t ht x ↦ ?_⟩
    have hT : 0 < t + 1 := by linarith
    have hsol := semigrp_isSol hJs hLf hf0 hf1 hw_cont hw_mem
    obtain ⟨_, _, hu0, hvisc⟩ := isGlobalNonlocalViscositySol_iff.mp hsol
    have hcomp := nonlocal_viscosity_comparison hJs hLf hT (hvisc (t + 1) hT).1 (hw_sup (t + 1) hT)
      (fun z ↦ by rw [hu0 z]; simp) t ⟨ht, by linarith⟩ (x + c₀ * t)
    simpa [S] using hcomp
  -- 2. Uniform positive lower bound c_hair > 0 on C_set.
  obtain ⟨c_hair, hc_hair_pos, R_hair, _, hspread⟩ :=
    exists_uniform_spreading_speed hJ hLf hf0 hf1 hf_pos (lam' := 1 / 2) (by norm_num)
  have hC_lower : ∀ c ∈ C_set, c_hair ≤ c := by
    rintro c ⟨φ, hφ_cont, _, hφ_mem, hφ_bot, hφ_top, hφ_inv⟩
    obtain ⟨b₁, hb₁⟩ := eventually_atBot.mp
      (hφ_bot (isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (hφ_top (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    by_contra hlt; push Not at hlt
    have hgap : 0 < c_hair - c := sub_pos.mpr hlt
    let t : ℝ := max 0 ((M - b₁ + R_hair) / (c_hair - c))
    have ht_nn : 0 ≤ t := le_max_left _ _
    have hmul : M - b₁ + R_hair ≤ t * (c_hair - c) := (div_le_iff₀ hgap).mp (le_max_right _ _)
    let y : ℝ := b₁ + c_hair * t - R_hair - c * t
    have hge : (1 / 2 : ℝ) ≤ S φ t (y + c * t) := by
      have h1 := hspread φ (S φ) b₁ (semigrp_isSol hJs hLf hf0 hf1 hφ_cont hφ_mem)
        hφ_mem (fun z hz ↦ (hb₁ z hz).le) t ht_nn (y + c * t) (by dsimp [y]; linarith)
      exact h1
    have hlt_half : φ y < 1 / 2 := hM y (by dsimp [y]; linarith)
    linarith [hφ_inv t ht_nn y]
  -- 3. Upward closure of C_set.
  have hC_up : ∀ {c₁ c₂ : ℝ}, c₁ ∈ C_set → c₁ ≤ c₂ → c₂ ∈ C_set := by
    rintro c₁ c₂ ⟨φ, hφ_cont, hφ_anti, hφ_mem, hφ_bot, hφ_top, hφ_inv⟩ hle
    refine ⟨φ, hφ_cont, hφ_anti, hφ_mem, hφ_bot, hφ_top, fun t ht x ↦ ?_⟩
    have harg : x + c₁ * t ≤ x + c₂ * t := by nlinarith
    exact (semigrp_anti_x hJs hLf hf0 hf1 hφ_cont hφ_mem hφ_anti ht harg).trans (hφ_inv t ht x)
  -- 4. Minimal speed cStar := sInf C_set.
  let cStar : ℝ := sInf C_set
  have hC_ne : C_set.Nonempty := ⟨c₀, hc₀_mem⟩
  have hC_bdd : BddBelow C_set := ⟨c_hair, fun c hc ↦ hC_lower c hc⟩
  have hcStar_ge : c_hair ≤ cStar := le_csInf hC_ne hC_lower
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le hc_hair_pos hcStar_ge
  have hcStar_le : cStar ≤ c₀ := csInf_le hC_bdd hc₀_mem
  -- 5. Existence for all c > cStar (since c ∈ C_set).
  have hexists_gt : ∀ c > cStar, ∃ φ : ℝ → ℝ, Antitone φ ∧ IsNonlocalTravelingWave J f c φ := by
    intro c hc_gt
    obtain ⟨c₁, hc₁_mem, hc₁_lt⟩ := (csInf_lt_iff hC_bdd hC_ne).mp hc_gt
    obtain ⟨φSup, hsc, _, hsm, hsb, hst, hsi⟩ := hC_up hc₁_mem hc₁_lt.le
    exact exists_antitone_travelingWave_of_subinvariant hJ hLf hf0 hf1 hf_pos
      (lt_trans hcStar_pos hc_gt) hsc hsm hsb hst hsi
  -- 6. Non-existence for all c < cStar via running infimum φHat.
  have hnot_lt : ∀ c < cStar, ¬∃ φ : ℝ → ℝ, IsNonlocalTravelingWave J f c φ := by
    rintro c hc_lt ⟨φ, hφ⟩
    let φHat : ℝ → ℝ := fun x ↦ sInf (φ '' Set.Iic x)
    have hne : ∀ x, (φ '' Set.Iic x).Nonempty := fun x ↦ ⟨φ x, x, Set.mem_Iic.mpr le_rfl, rfl⟩
    have hbdd : ∀ x, BddBelow (φ '' Set.Iic x) := fun x ↦
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact (hφ.1 y).1⟩
    have hhat_mem : ∀ x, φHat x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨le_csInf (hne x) (by rintro _ ⟨y, _, rfl⟩; exact (hφ.1 y).1),
        (csInf_le (hbdd x) ⟨x, Set.mem_Iic.mpr le_rfl, rfl⟩).trans (hφ.1 x).2⟩
    have hhat_anti : Antitone φHat := fun x₁ x₂ hle ↦
      csInf_le_csInf (hbdd x₂) (hne x₁) (Set.image_mono (Set.Iic_subset_Iic.mpr hle))
    have hhat_cont : Continuous φHat :=
      continuous_runningInf (uniformContinuous_of_tendsto_atBot_atTop hφ.continuous hφ.2.1 hφ.2.2.1)
        hφ.1
    have hhat_bot : Tendsto φHat atBot (𝓝 1) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨M, hM⟩ := eventually_atBot.mp
        (hφ.2.1 (isOpen_Ioi.mem_nhds (sub_lt_self (1 : ℝ) (half_pos hε))))
      rw [eventually_atBot]
      refine ⟨M, fun x hx ↦ ?_⟩
      have hge : 1 - ε / 2 ≤ φHat x :=
        le_csInf (hne x) (by
          rintro _ ⟨y, hy, rfl⟩
          exact le_of_lt (hM y ((Set.mem_Iic.mp hy).trans hx)))
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [(hhat_mem x).2]⟩
    have hhat_top : Tendsto φHat atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ.2.2.1
        (fun x ↦ (hhat_mem x).1)
        (fun x ↦ csInf_le (hbdd x) ⟨x, Set.mem_Iic.mpr le_rfl, rfl⟩)
    have hhat_inv : ∀ t ≥ 0, ∀ x, S φHat t (x + c * t) ≤ φHat x := fun t ht x ↦ by
      refine le_csInf (hne x) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hyx : y ≤ x := Set.mem_Iic.mp hy
      let h_sh : ℝ := y - x
      have hinit_le : ∀ z, φHat z ≤ φ (z + h_sh) := fun z ↦
        csInf_le (hbdd z) ⟨z + h_sh, Set.mem_Iic.mpr (by dsimp [h_sh]; linarith), rfl⟩
      have hsol_tr := (hφ.2.2.2).translate_space h_sh
      have hle_sol := (semigrp_isSol hJs hLf hf0 hf1 hhat_cont hhat_mem).le_of_init_le
        hJs hLf (fun _ _ ↦ le_rfl) hsol_tr hinit_le t ht (x + c * t)
      have heq_arg : x + c * t + h_sh - c * t = y := by dsimp [h_sh]; ring
      rwa [heq_arg] at hle_sol
    have hc_mem : c ∈ C_set := ⟨φHat, hhat_cont, hhat_anti, hhat_mem, hhat_bot, hhat_top, hhat_inv⟩
    linarith [csInf_le hC_bdd hc_mem]
  -- 7. Existence at c = cStar via limit passage c_k = cStar + 1 / (k + 1) ↓ cStar.
  have hexists_eq : ∃ φ : ℝ → ℝ, Antitone φ ∧ IsNonlocalTravelingWave J f cStar φ := by
    let cSeq : ℕ → ℝ := fun k ↦ cStar + 1 / ((k : ℝ) + 1)
    have hcSeq_gt : ∀ k, cStar < cSeq k := fun k ↦ by
      dsimp [cSeq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hcSeq_tend : Tendsto cSeq atTop (𝓝 cStar) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [cSeq] using tendsto_const_nhds.add h1
    -- For each k, pick an antitone traveling wave ψSeq k at speed cSeq k with ψSeq k 0 = 1/2.
    have hnorm_ex : ∀ k, ∃ ψ : ℝ → ℝ, Antitone ψ ∧ IsNonlocalTravelingWave J f (cSeq k) ψ ∧
        ψ 0 = 1 / 2 := fun k ↦ by
      obtain ⟨φk, hanti_k, htw_k⟩ := hexists_gt (cSeq k) (hcSeq_gt k)
      obtain ⟨a, ha⟩ := eventually_atBot.mp
        (htw_k.2.1 (isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      obtain ⟨b, hb⟩ := eventually_atTop.mp
        (htw_k.2.2.1 (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
      let a' : ℝ := min a b
      let b' : ℝ := max a b
      have ha'_le : a' ≤ b' := (min_le_left a b).trans (le_max_left a b)
      have hfa : (1 / 2 : ℝ) ≤ φk a' := le_of_lt (ha a' (min_le_left a b))
      have hfb : φk b' ≤ 1 / 2 := le_of_lt (hb b' (le_max_right a b))
      obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc' ha'_le htw_k.continuous.continuousOn ⟨hfb, hfa⟩
      refine ⟨fun x ↦ φk (x + x₀), fun x₁ x₂ hle ↦ hanti_k (by linarith), htw_k.translate x₀, ?_⟩
      simpa using hx₀
    let ψSeq : ℕ → ℝ → ℝ := fun k ↦ (hnorm_ex k).choose
    have hψSeq_anti : ∀ k, Antitone (ψSeq k) := fun k ↦ (hnorm_ex k).choose_spec.1
    have hψSeq_tw : ∀ k, IsNonlocalTravelingWave J f (cSeq k) (ψSeq k) :=
      fun k ↦ (hnorm_ex k).choose_spec.2.1
    have hψSeq_zero : ∀ k, ψSeq k 0 = 1 / 2 := fun k ↦ (hnorm_ex k).choose_spec.2.2
    obtain ⟨σ, φ, hσ_sm, hφ_anti, hφ_mem, hφ_left, hhelly_up, hhelly_lo⟩ :=
      exists_antitone_helly_limit hψSeq_anti (fun k ↦ (hψSeq_tw k).1)
    have hφ_left_half : ∀ x ≤ 0, (1 / 2 : ℝ) ≤ φ x := fun x hx ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ₀, hδ₀, N, hN⟩ := hhelly_up x ε hε
      have h1 : (1 / 2 : ℝ) ≤ ψSeq (σ N) x := by
        rw [← hψSeq_zero (σ N)]; exact hψSeq_anti (σ N) hx
      have h2 := hN N le_rfl x (by linarith)
      linarith
    have hφ_right_half : ∀ x > 0, φ x ≤ 1 / 2 := fun x hx ↦ by
      have hright_le : rightLimFun φ (x / 2) ≤ 1 / 2 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ₀, hδ₀, N, hN⟩ := hhelly_lo (x / 2) ε hε
        have h1 : ψSeq (σ N) (x / 2) ≤ 1 / 2 := by
          rw [← hψSeq_zero (σ N)]; exact hψSeq_anti (σ N) (half_pos hx).le
        have h2 := hN N le_rfl (x / 2) (by linarith)
        linarith
      rw [← hφ_left x]
      exact (leftLimFun_le_rightLimFun_of_lt hφ_mem (by linarith)).trans hright_le
    refine ⟨φ, hφ_anti, ?_⟩
    rw [isNonlocalTravelingWave_iff]
    have hsand_res := isGlobalNonlocalViscositySol_travelingWave_of_halfRelaxed_sandwich
      hJ hLf hf0 hf1 hf_pos hcStar_pos hφ_anti hφ_mem hφ_left_half hφ_right_half ?_
    · exact ⟨hφ_mem, hsand_res.2.1, hsand_res.2.2.1, hsand_res.2.2.2⟩
    intro T hT
    let uSeq : ℕ → ℝ → ℝ → ℝ := fun k t x ↦ ψSeq (σ k) (x - cSeq (σ k) * t)
    have hu_bdd : ∀ k, ∀ t ∈ Set.Icc 0 T, ∀ x, |uSeq k t x| ≤ 1 := fun k t _ x ↦
      abs_le.mpr ⟨by linarith [((hψSeq_tw (σ k)).1 (x - cSeq (σ k) * t)).1],
        ((hψSeq_tw (σ k)).1 (x - cSeq (σ k) * t)).2⟩
    let uBar : ℝ → ℝ → ℝ := limsupStar T uSeq
    let uUnd : ℝ → ℝ → ℝ := liminfStar T uSeq
    refine ⟨uBar, uUnd,
      isNonlocalViscositySubsol_limsupStar hJs hLf.continuousOn ⟨1, hu_bdd⟩
        (fun k ↦ ((isGlobalNonlocalViscositySol_iff.mp (hψSeq_tw (σ k)).2.2.2).2.2.2 T hT).1),
      isNonlocalViscositySupersol_liminfStar hJs hLf.continuousOn ⟨1, hu_bdd⟩
        (fun k ↦ ((isGlobalNonlocalViscositySol_iff.mp (hψSeq_tw (σ k)).2.2.2).2.2.2 T hT).2),
      fun t ht x ↦ ⟨?_, ?_, ?_⟩⟩
    · -- rightLimFun φ (x - cStar * t) ≤ uUnd t x
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ_h, hδ_h, N₁, hN₁⟩ := hhelly_lo (x - cStar * t) ε hε
      let ε₀ : ℝ := δ_h / (2 * (1 + cStar))
      have hε₀ : 0 < ε₀ := by positivity
      have hge : rightLimFun φ (x - cStar * t) - ε ≤ uUnd t x :=
        le_liminfStar_of_eventually hu_bdd ht x ⟨N₁, ε₀, hε₀, fun k hk t' ht' x' h1 h2 ↦ by
          have h1a := abs_lt.mp h1
          have h2a := abs_lt.mp h2
          have hεc : (1 + cStar) * ε₀ = δ_h / 2 := by
            dsimp [ε₀]; field_simp [(by linarith : 1 + cStar ≠ 0)]
          have hc_le : cStar * t' ≤ cSeq (σ k) * t' :=
            mul_le_mul_of_nonneg_right (hcSeq_gt (σ k)).le ht'.1
          have harg_lt : x' - cSeq (σ k) * t' < (x - cStar * t) + δ_h := by nlinarith
          exact le_of_lt (hN₁ k hk _ harg_lt)⟩
      linarith
    · exact liminfStar_le_limsupStar_of_le hu_bdd hu_bdd (fun _ _ _ _ ↦ le_rfl) ht x
    · -- uBar t x ≤ leftLimFun φ (x - cStar * t)
      rw [hφ_left]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ_h, hδ_h, N₁, hN₁⟩ := hhelly_up (x - cStar * t) ε hε
      let ε₀ : ℝ := δ_h / (3 * (1 + cStar))
      have hε₀ : 0 < ε₀ := by positivity
      have hc_sub : Tendsto (fun k ↦ (cSeq (σ k) - cStar) * T) atTop (𝓝 0) := by
        have h1 := (hcSeq_tend.comp hσ_sm.tendsto_atTop).sub (tendsto_const_nhds (x := cStar))
        simpa using h1.mul (tendsto_const_nhds (x := T))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
        (hc_sub (isOpen_Iio.mem_nhds (by positivity : 0 < δ_h / 3)))
      refine limsupStar_le_of_eventually hu_bdd ht x
        ⟨max N₁ N₂, ε₀, hε₀, fun k hk t' ht' x' h1 h2 ↦ ?_⟩
      have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
      have hk2 : N₂ ≤ k := (le_max_right _ _).trans hk
      have h1a := abs_lt.mp h1
      have h2a := abs_lt.mp h2
      have hεc : (1 + cStar) * ε₀ = δ_h / 3 := by
        dsimp [ε₀]; field_simp [(by linarith : 1 + cStar ≠ 0)]
      have hdiff_t : (cSeq (σ k) - cStar) * t' < δ_h / 3 := by
        have h1' : (cSeq (σ k) - cStar) * t' ≤ (cSeq (σ k) - cStar) * T :=
          mul_le_mul_of_nonneg_left ht'.2 (sub_nonneg.mpr (hcSeq_gt (σ k)).le)
        exact lt_of_le_of_lt h1' (Set.mem_Iio.mp (hN₂ k hk2))
      have harg_gt : (x - cStar * t) - δ_h < x' - cSeq (σ k) * t' := by nlinarith
      exact le_of_lt (hN₁ k hk1 _ harg_gt)
  refine ⟨cStar, hcStar_pos, hcStar_le, fun c hc ↦ ?_, hnot_lt⟩
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact hexists_eq
  · exact hexists_gt c hlt

/-! ### Concrete base-case witness: Gaussian Fisher--KPP traveling waves -/

/-- Base-case verification of `exists_monostable_travelingWave_of_supersol`: for the normalized
Gaussian Lévy kernel $J_G(y) = \pi^{-1/2} e^{-y^2}$ and logistic Fisher--KPP reaction
$f(s) = s (1 - s)$, there exists a strictly positive minimal speed $c^* > 0$ separating existence
of antitone traveling waves ($c \ge c^*$) from non-existence ($c < c^*$). -/
theorem exists_travelingWave_gaussian_kpp :
    ∃ cStar > 0,
      (∀ c ≥ cStar, ∃ φ : ℝ → ℝ,
        Antitone φ ∧ IsNonlocalTravelingWave gaussianLevyKernel (fun s ↦ s * (1 - s)) c φ) ∧
      (∀ c < cStar,
        ¬∃ φ : ℝ → ℝ, IsNonlocalTravelingWave gaussianLevyKernel (fun s ↦ s * (1 - s)) c φ) := by
  let f : ℝ → ℝ := fun s ↦ s * (1 - s)
  have hLf : LipschitzOnWith 1 f (Set.Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s₁ hs₁ s₂ hs₂
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have hfac : f s₁ - f s₂ = (s₁ - s₂) * (1 - (s₁ + s₂)) := by dsimp [f]; ring
    rw [hfac, abs_mul]
    have h1 : |1 - (s₁ + s₂)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hs₁.2, hs₂.2], by linarith [hs₁.1, hs₂.1]⟩
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  let w : ℝ → ℝ := fun x ↦ (1 + Real.exp x)⁻¹
  have hw_pos_den : ∀ x, 0 < 1 + Real.exp x := fun x ↦ add_pos zero_lt_one (Real.exp_pos x)
  have hw_cd : ContDiff ℝ 2 w :=
    (contDiff_const.add Real.contDiff_exp).inv fun x ↦ (hw_pos_den x).ne'
  have hw_anti : Antitone w := fun x₁ x₂ hle ↦
    inv_anti₀ (hw_pos_den x₁) (add_le_add le_rfl (Real.exp_le_exp.mpr hle))
  have hw_mem : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨inv_nonneg.mpr (hw_pos_den x).le, inv_le_one_of_one_le₀ (by linarith [Real.exp_pos x])⟩
  have hw_bot : Tendsto w atBot (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.exp x) atBot (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add Real.tendsto_exp_atBot
    simpa [w] using h1.inv₀ (by norm_num)
  have hw_top : Tendsto w atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 Real.tendsto_exp_atTop)
  have hw_deriv : ∀ x, deriv w x = -w x * (1 - w x) := fun x ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ 1 + Real.exp z) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_add 1
    have hd2 : HasDerivAt w (-(Real.exp x) / (1 + Real.exp x) ^ 2) x :=
      hd1.inv (hw_pos_den x).ne'
    rw [hd2.deriv]
    have hne := (hw_pos_den x).ne'
    dsimp [w]; field_simp [hne]; ring
  have hexp_int : Integrable (fun y : ℝ ↦ Real.exp y * gaussianLevyKernel y) volume := by
    have hsh : Integrable (fun y : ℝ ↦ Real.exp (-(1 : ℝ) * (y - 1 / 2) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).comp_sub_right (1 / 2)
    refine (hsh.const_mul ((Real.pi)⁻¹.sqrt * Real.exp (1 / 4))).congr
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [gaussianLevyKernel_apply, mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp y),
      ← Real.exp_add]
    congr 2; ring
  let C_J : ℝ := ∫ y, Real.exp y * gaussianLevyKernel y
  let c₀ : ℝ := C_J + 1
  have hw_pde : ∀ x,
      nonlocalPVOp gaussianLevyKernel w x + c₀ * deriv w x + f (w x) ≤ 0 := fun x ↦ by
    have hpv := isSymmetricLevyKernel_gaussianLevyKernel.nonlocalPVOp_eq_integral_of_integrable
      integrable_gaussianLevyKernel (x := x) hw_cd.continuous.aestronglyMeasurable
      ⟨1, fun y ↦ abs_le.mpr ⟨by linarith [(hw_mem y).1], (hw_mem y).2⟩⟩
    have hpt : ∀ y, (w (x - y) - w x) * gaussianLevyKernel y ≤
        (w x * (1 - w x)) * (Real.exp y * gaussianLevyKernel y) := fun y ↦ by
      have hJ_nn : 0 ≤ gaussianLevyKernel y := (gaussianLevyKernel_pos y).le
      have hdiff : w (x - y) - w x ≤ w x * (1 - w x) * Real.exp y := by
        rcases le_or_gt y 0 with hy | hy
        · have hle : w (x - y) ≤ w x := hw_anti (by linarith)
          have hnn : 0 ≤ w x * (1 - w x) * Real.exp y :=
            mul_nonneg (mul_nonneg (hw_mem x).1 (sub_nonneg.mpr (hw_mem x).2)) (Real.exp_pos y).le
          linarith
        · have h1 := hw_pos_den (x - y)
          have h2 := hw_pos_den x
          have hge1 : 1 ≤ Real.exp y := Real.one_le_exp hy.le
          have hmul_exp : Real.exp (x - y) * Real.exp y = Real.exp x := by
            rw [← Real.exp_add, sub_add_cancel]
          have hident : w (x - y) - w x =
              (Real.exp x - Real.exp (x - y)) / ((1 + Real.exp (x - y)) * (1 + Real.exp x)) := by
            dsimp [w]; field_simp [h1.ne', h2.ne']; ring
          have hprod : w x * (1 - w x) * Real.exp y =
              (Real.exp x * Real.exp y) / (1 + Real.exp x) ^ 2 := by
            dsimp [w]; field_simp [h2.ne']; ring
          rw [hident, hprod, div_le_div_iff₀ (mul_pos h1 h2) (pow_pos h2 2)]
          have hpos_ex : 0 < Real.exp x := Real.exp_pos x
          have hpos_exy : 0 < Real.exp (x - y) := Real.exp_pos (x - y)
          have hkey : Real.exp x * Real.exp y * (1 + Real.exp (x - y)) =
              Real.exp x * Real.exp y + Real.exp x * Real.exp x := by
            calc Real.exp x * Real.exp y * (1 + Real.exp (x - y))
                = Real.exp x * Real.exp y + Real.exp x * (Real.exp (x - y) * Real.exp y) := by ring
              _ = Real.exp x * Real.exp y + Real.exp x * Real.exp x := by rw [hmul_exp]
          nlinarith
      nlinarith
    have hint_lhs : Integrable (fun y ↦ (w (x - y) - w x) * gaussianLevyKernel y) volume := by
      refine integrable_gaussianLevyKernel.const_mul 2 |>.mono'
        ((((hw_cd.continuous.comp (continuous_const.sub continuous_id)).sub
          continuous_const).aestronglyMeasurable).mul
          isSymmetricLevyKernel_gaussianLevyKernel.measurable.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianLevyKernel_pos y).le]
      have hbd : |w (x - y) - w x| ≤ 2 :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (hw_mem _).1, abs_of_nonneg (hw_mem _).1]
          linarith [(hw_mem (x - y)).2, (hw_mem x).2])
      nlinarith [(gaussianLevyKernel_pos y).le]
    have hint_le : nonlocalPVOp gaussianLevyKernel w x ≤ w x * (1 - w x) * C_J := by
      rw [hpv, show w x * (1 - w x) * C_J =
          ∫ y, (w x * (1 - w x)) * (Real.exp y * gaussianLevyKernel y) by
        rw [integral_const_mul]]
      exact integral_mono hint_lhs (hexp_int.const_mul _) hpt
    rw [hw_deriv x]
    dsimp [f, c₀]
    linarith
  obtain ⟨cStar, hcStar_pos, _, hex, hno⟩ :=
    exists_monostable_travelingWave_of_supersol
      isNontrivialSymmetricLevyKernel_gaussianLevyKernel hLf
      (by dsimp [f]; norm_num) (by dsimp [f]; norm_num)
      (fun s hs ↦ mul_pos hs.1 (sub_pos.mpr hs.2))
      hw_cd.continuous hw_anti hw_mem hw_bot hw_top
      (fun T hT ↦ isNonlocalViscositySupersol_travelingWave_of_classical
        isSymmetricLevyKernel_gaussianLevyKernel hw_cd hw_mem hw_pde hT)
  exact ⟨cStar, hcStar_pos, hex, hno⟩

end NonlocalPropagation
