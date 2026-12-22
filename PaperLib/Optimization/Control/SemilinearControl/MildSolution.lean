module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Semigroups.Identity
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Mild Solutions and Partial Exact Controllability of Semilinear Evolution Systems

This module develops the well-posedness and controllability framework for abstract semilinear
control systems
$$x'(t) = A x(t) + B u(t) + f(t, x(t), u(t)), \qquad 0 < t \le T, \quad x(0) = x_0,$$
driven by a strongly continuous semigroup $S$ on a real Banach space $X$, a bounded input operator
$B : U \to X$, a Carathéodory–Lipschitz–bounded nonlinearity $f$, and admissible $L^2(0, T; U)$
controls, together with $L$-partial exact controllability through a bounded linear observation map
$L : X \to H$.

## Main declarations

* `PaperLib.SemilinearControl.IsCaratheodoryLipschitzBounded`: Carathéodory–Lipschitz–bounded
  nonlinearities with integrable state Lipschitz weight $K \in L^1(0, T)$ and uniform bound
  $c \ge 0$, together with `of_joint_lipschitz`, `aestronglyMeasurable_comp`, `integrableOn_comp`,
  `mono`, and `shift`.
* `PaperLib.SemilinearControl.continuousOn_duhamelIntegral`: continuity of the semigroup Duhamel
  convolution on `[0, T]` for any $g \in L^1(0, T; X)$.
* `PaperLib.SemilinearControl.IsSemilinearMildSolution` and
  `PaperLib.SemilinearControl.linearMildSolution`: mild solutions in Duhamel integral form and
  their linear specialization.
* `PaperLib.SemilinearControl.exists_isSemilinearMildSolution`,
  `PaperLib.SemilinearControl.IsSemilinearMildSolution.eqOn_of_isSemilinearMildSolution`,
  `PaperLib.SemilinearControl.exists_unique_isSemilinearMildSolution`, and
  `PaperLib.SemilinearControl.semilinearMildSolution`: global well-posedness via a
  Bielecki-weighted Banach contraction on $C([0, T], X)$.
* `PaperLib.SemilinearControl.norm_sub_linearMildSolution_le`,
  `PaperLib.SemilinearControl.norm_semilinearMildSolution_sub_linear_le`,
  `PaperLib.SemilinearControl.memLp_concat`, and
  `PaperLib.SemilinearControl.isSemilinearMildSolution_concat`: linear-deviation bound and cocycle
  gluing across a split time $\tau$.
* `PaperLib.SemilinearControl.IsPartiallyExactlyControllableTo`,
  `PaperLib.SemilinearControl.IsPartiallyExactlyControllable`,
  `PaperLib.SemilinearControl.IsExactlyControllable`,
  `PaperLib.SemilinearControl.IsLinearlyPartiallyExactlyControllable`,
  `PaperLib.SemilinearControl.IsExactlyControllable.isPartiallyExactlyControllable_of_surjective`,
  and `PaperLib.SemilinearControl.exists_partiallyExactlyControllable_not_exactlyControllable`:
  partial and full exact controllability predicates, linear equivalence, and a separation witness
  on `WithLp 2 (ℝ × ℝ)`.

## References

* Javad A. Asadzade, Nazim I. Mahmudov, *Approximate controllability of impulsive semilinear
  evolution equations in Hilbert spaces*, arXiv:2411.02766 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

namespace PaperLib.SemilinearControl

/-! ### Carathéodory–Lipschitz–bounded nonlinearities -/

section Caratheodory

variable {X U : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U]

/-- Carathéodory–Lipschitz–bounded nonlinearity on `[0, T]` with integrable nonnegative state
Lipschitz weight `K` and uniform bound `c ≥ 0`: `‖f t x u‖ ≤ c`, `t ↦ f t x u` is a.e. strongly
measurable on `(0, T]`, `f t · u` is `K t`-Lipschitz, and `u ↦ f t x u` is continuous. -/
structure IsCaratheodoryLipschitzBounded (f : ℝ → X → U → X) (T : ℝ) (K : ℝ → ℝ) (c : ℝ) :
    Prop where
  /-- Nonnegativity of the uniform bound `c`. -/
  nonneg_bound : 0 ≤ c
  /-- Uniform bound `‖f t x u‖ ≤ c` on `[0, T] × X × U`. -/
  norm_le : ∀ t ∈ Icc 0 T, ∀ x u, ‖f t x u‖ ≤ c
  /-- Time measurability (a.e. strong measurability on `(0, T]`) for each fixed `(x, u)`. -/
  aestronglyMeasurable_time : ∀ x u,
    AEStronglyMeasurable (fun t ↦ f t x u) (volume.restrict (Ioc 0 T))
  /-- Integrability of the state Lipschitz weight `K` on `(0, T]`. -/
  integrable_lipschitz : IntegrableOn K (Ioc 0 T) volume
  /-- Nonnegativity of the Lipschitz weight `K` on `[0, T]`. -/
  nonneg_lipschitz : ∀ t ∈ Icc 0 T, 0 ≤ K t
  /-- State Lipschitz bound `‖f t x₁ u - f t x₂ u‖ ≤ K t * ‖x₁ - x₂‖` uniformly in `u`. -/
  lipschitz_state : ∀ t ∈ Icc 0 T, ∀ x₁ x₂ u, ‖f t x₁ u - f t x₂ u‖ ≤ K t * ‖x₁ - x₂‖
  /-- Continuity in the control variable `u` for each fixed `t ∈ [0, T]` and `x ∈ X`. -/
  continuous_control : ∀ t ∈ Icc 0 T, ∀ x, Continuous (fun u ↦ f t x u)

/-- A jointly Lipschitz bounded time-measurable nonlinearity satisfies
`IsCaratheodoryLipschitzBounded`. -/
theorem IsCaratheodoryLipschitzBounded.of_joint_lipschitz {f : ℝ → X → U → X} {T : ℝ}
    {K : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hnorm : ∀ t ∈ Icc 0 T, ∀ x u, ‖f t x u‖ ≤ c)
    (hmeas : ∀ x u, AEStronglyMeasurable (fun t ↦ f t x u) (volume.restrict (Ioc 0 T)))
    (hK_int : IntegrableOn K (Ioc 0 T) volume) (hK_nn : ∀ t ∈ Icc 0 T, 0 ≤ K t)
    (hlip : ∀ t ∈ Icc 0 T, ∀ x₁ x₂ u₁ u₂,
      ‖f t x₁ u₁ - f t x₂ u₂‖ ≤ K t * (‖x₁ - x₂‖ + ‖u₁ - u₂‖)) :
    IsCaratheodoryLipschitzBounded f T K c where
  nonneg_bound := hc
  norm_le := hnorm
  aestronglyMeasurable_time := hmeas
  integrable_lipschitz := hK_int
  nonneg_lipschitz := hK_nn
  lipschitz_state := fun t ht x₁ x₂ u ↦ by
    simpa [sub_self, norm_zero, add_zero] using hlip t ht x₁ x₂ u u
  continuous_control := fun t ht x ↦ Metric.continuous_iff.mpr fun u₀ ε hε ↦ by
    have hKpos : 0 < K t + 1 := by linarith [hK_nn t ht]
    refine ⟨ε / (K t + 1), div_pos hε hKpos, fun u hu ↦ ?_⟩
    rw [dist_eq_norm] at hu ⊢
    have h1 : ‖f t x u - f t x u₀‖ ≤ K t * ‖u - u₀‖ := by
      simpa [sub_self, norm_zero, zero_add] using hlip t ht x x u u₀
    calc _ ≤ (K t + 1) * ‖u - u₀‖ := by nlinarith [norm_nonneg (u - u₀)]
      _ < (K t + 1) * (ε / (K t + 1)) := mul_lt_mul_of_pos_left hu hKpos
      _ = ε := mul_div_cancel₀ ε hKpos.ne'

/-- The zero nonlinearity is Carathéodory–Lipschitz–bounded with zero weight and bound. -/
theorem isCaratheodoryLipschitzBounded_zero (T : ℝ) :
    IsCaratheodoryLipschitzBounded (0 : ℝ → X → U → X) T 0 0 where
  nonneg_bound := le_rfl
  norm_le := fun _ _ _ _ ↦ by simp
  aestronglyMeasurable_time := fun _ _ ↦ aestronglyMeasurable_const
  integrable_lipschitz := integrableOn_zero
  nonneg_lipschitz := fun _ _ ↦ le_rfl
  lipschitz_state := fun _ _ _ _ _ ↦ by simp
  continuous_control := fun _ _ _ ↦ continuous_const

/-- For each `t ∈ [0, T]`, `f t` is jointly continuous in `(x, u) ∈ X × U`. -/
theorem IsCaratheodoryLipschitzBounded.continuous_state_control {f : ℝ → X → U → X} {T : ℝ}
    {K : ℝ → ℝ} {c : ℝ} (hf : IsCaratheodoryLipschitzBounded f T K c) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun p : X × U ↦ f t p.1 p.2) := Metric.continuous_iff.mpr fun ⟨x₀, u₀⟩ ε hε ↦ by
  obtain ⟨δ₁, hδ₁, hu⟩ :=
    Metric.continuous_iff.mp (hf.continuous_control t ht x₀) u₀ (ε / 2) (half_pos hε)
  have hKpos : 0 < K t + 1 := by linarith [hf.nonneg_lipschitz t ht]
  refine ⟨min δ₁ (ε / (2 * (K t + 1))), lt_min hδ₁ (div_pos hε (by linarith)), fun ⟨x, u⟩ hxu ↦ ?_⟩
  have hx_lt : ‖x - x₀‖ < ε / (2 * (K t + 1)) := by
    simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_left _ _) (hxu.trans_le (min_le_right _ _))
  have h1 : ‖f t x u - f t x₀ u‖ < ε / 2 :=
    calc _ ≤ K t * ‖x - x₀‖ := hf.lipschitz_state t ht x x₀ u
      _ ≤ (K t + 1) * ‖x - x₀‖ := by nlinarith [norm_nonneg (x - x₀)]
      _ < (K t + 1) * (ε / (2 * (K t + 1))) := mul_lt_mul_of_pos_left hx_lt hKpos
      _ = ε / 2 := by field_simp
  have h2 : ‖f t x₀ u - f t x₀ u₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using
      hu u (lt_of_le_of_lt (le_max_right _ _) (hxu.trans_le (min_le_left _ _)))
  rw [dist_eq_norm]
  calc _ = ‖(f t x u - f t x₀ u) + (f t x₀ u - f t x₀ u₀)‖ := by abel_nf
    _ ≤ ‖f t x u - f t x₀ u‖ + ‖f t x₀ u - f t x₀ u₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Carathéodory composition measurability on `(0, T]`. -/
theorem IsCaratheodoryLipschitzBounded.aestronglyMeasurable_comp {f : ℝ → X → U → X} {T : ℝ}
    {K : ℝ → ℝ} {c : ℝ} (hf : IsCaratheodoryLipschitzBounded f T K c) {x : ℝ → X} {u : ℝ → U}
    (hx : AEStronglyMeasurable x (volume.restrict (Ioc 0 T)))
    (hu : AEStronglyMeasurable u (volume.restrict (Ioc 0 T))) :
    AEStronglyMeasurable (fun t ↦ f t (x t) (u t)) (volume.restrict (Ioc 0 T)) :=
  (hx.prodMk hu).apply_of_forall_of_continuousAt (g := fun t (p : X × U) ↦ f t p.1 p.2)
    (fun p ↦ hf.aestronglyMeasurable_time p.1 p.2)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦
      (hf.continuous_state_control (Ioc_subset_Icc_self ht)).continuousAt)

/-- Carathéodory composition Bochner integrability on `(0, T]`. -/
theorem IsCaratheodoryLipschitzBounded.integrableOn_comp {f : ℝ → X → U → X} {T : ℝ}
    {K : ℝ → ℝ} {c : ℝ} (hf : IsCaratheodoryLipschitzBounded f T K c) {x : ℝ → X} {u : ℝ → U}
    (hx : AEStronglyMeasurable x (volume.restrict (Ioc 0 T)))
    (hu : AEStronglyMeasurable u (volume.restrict (Ioc 0 T))) :
    IntegrableOn (fun t ↦ f t (x t) (u t)) (Ioc 0 T) volume :=
  (integrableOn_const (C := c) (hs := measure_Ioc_lt_top.ne)).mono'
    (hf.aestronglyMeasurable_comp hx hu)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      hf.norm_le t (Ioc_subset_Icc_self ht) (x t) (u t))

/-- Restriction of a Carathéodory–Lipschitz–bounded nonlinearity to a shorter horizon `τ ≤ T`. -/
theorem IsCaratheodoryLipschitzBounded.mono {f : ℝ → X → U → X} {T τ : ℝ} {K : ℝ → ℝ} {c : ℝ}
    (hf : IsCaratheodoryLipschitzBounded f T K c) (hτT : τ ≤ T) :
    IsCaratheodoryLipschitzBounded f τ K c where
  nonneg_bound := hf.nonneg_bound
  norm_le := fun t ht ↦ hf.norm_le t ⟨ht.1, ht.2.trans hτT⟩
  aestronglyMeasurable_time := fun x u ↦
    (hf.aestronglyMeasurable_time x u).mono_set (Ioc_subset_Ioc_right hτT)
  integrable_lipschitz := hf.integrable_lipschitz.mono_set (Ioc_subset_Ioc_right hτT)
  nonneg_lipschitz := fun t ht ↦ hf.nonneg_lipschitz t ⟨ht.1, ht.2.trans hτT⟩
  lipschitz_state := fun t ht ↦ hf.lipschitz_state t ⟨ht.1, ht.2.trans hτT⟩
  continuous_control := fun t ht ↦ hf.continuous_control t ⟨ht.1, ht.2.trans hτT⟩

private lemma measurePreserving_add_right_Ioc (τ T : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ t + τ)
      (volume.restrict (Ioc 0 (T - τ))) (volume.restrict (Ioc τ T)) := by
  have hpre : (fun t : ℝ ↦ t + τ) ⁻¹' Ioc τ T = Ioc 0 (T - τ) := by
    ext t; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  simpa [hpre] using
    (measurePreserving_add_right volume τ).restrict_preimage (s := Ioc τ T) measurableSet_Ioc

/-- Time-shift invariance on `[0, T - τ]` with weight `t ↦ K (t + τ)` and bound `c`. -/
theorem IsCaratheodoryLipschitzBounded.shift {f : ℝ → X → U → X} {T τ : ℝ} {K : ℝ → ℝ} {c : ℝ}
    (hf : IsCaratheodoryLipschitzBounded f T K c) (hτ : 0 ≤ τ) :
    IsCaratheodoryLipschitzBounded (fun t x u ↦ f (t + τ) x u) (T - τ) (fun t ↦ K (t + τ)) c where
  nonneg_bound := hf.nonneg_bound
  norm_le := fun t ht ↦ hf.norm_le (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  aestronglyMeasurable_time := fun x u ↦
    ((hf.aestronglyMeasurable_time x u).mono_set
      (Ioc_subset_Ioc_left hτ)).comp_quasiMeasurePreserving
      (measurePreserving_add_right_Ioc τ T).quasiMeasurePreserving
  integrable_lipschitz :=
    ((measurePreserving_add_right_Ioc τ T).integrable_comp_emb
      (measurableEmbedding_addRight τ)).mpr
      (hf.integrable_lipschitz.mono_set (Ioc_subset_Ioc_left hτ))
  nonneg_lipschitz := fun t ht ↦
    hf.nonneg_lipschitz (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  lipschitz_state := fun t ht ↦
    hf.lipschitz_state (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  continuous_control := fun t ht ↦
    hf.continuous_control (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Positive witness for `IsCaratheodoryLipschitzBounded` on `ℝ`. -/
theorem exists_isCaratheodoryLipschitzBounded_real :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (K : ℝ → ℝ) (c : ℝ), IsCaratheodoryLipschitzBounded f 1 K c :=
  ⟨0, 0, 0, isCaratheodoryLipschitzBounded_zero 1⟩

/-- Negative witness for `IsCaratheodoryLipschitzBounded` on `ℝ`: `(t, x, u) ↦ x` is unbounded. -/
theorem exists_not_isCaratheodoryLipschitzBounded_real :
    ∃ f : ℝ → ℝ → ℝ → ℝ, ∀ (K : ℝ → ℝ) (c : ℝ), ¬ IsCaratheodoryLipschitzBounded f 1 K c := by
  refine ⟨fun _ x _ ↦ x, fun K c hf ↦ ?_⟩
  have h := hf.norm_le 0 ⟨le_rfl, zero_le_one⟩ (c + 1) 0
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hf.nonneg_bound])] at h; linarith

end Caratheodory

/-! ### Semigroup Bochner integration and continuity of Duhamel integrals -/

section DuhamelIntegral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Every strongly continuous semigroup on a Banach space has a uniform norm bound `M ≥ 1` on
`[0, T]`. -/
theorem exists_norm_realOperator_le_on_Icc (S : StronglyContinuousSemigroup X) (T : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc 0 T, ‖S.realOperator t‖ ≤ M := by
  obtain ⟨ω, M₀, hb⟩ := S.existsGrowthBound
  refine ⟨M₀ * Real.exp (max ω 0 * max T 0), ?_, fun t ht ↦
    hb.norm_le_mul_exp_max_zero_mul_of_le ht.1 (ht.2.trans (le_max_left T 0))⟩
  nlinarith [hb.one_le, Real.one_le_exp (mul_nonneg (le_max_right ω 0) (le_max_right T 0))]

/-- Applying `s ↦ S.realOperator (t - s)` preserves a.e. strong measurability on `(a, b]`. -/
theorem aestronglyMeasurable_semigroup_apply (S : StronglyContinuousSemigroup X) {g : ℝ → X}
    {a b : ℝ} (t : ℝ) (hg : AEStronglyMeasurable g (volume.restrict (Ioc a b))) :
    AEStronglyMeasurable (fun s ↦ S.realOperator (t - s) (g s)) (volume.restrict (Ioc a b)) :=
  hg.apply_of_forall_of_continuousAt (g := fun s z ↦ S.realOperator (t - s) z)
    (fun z ↦ ((S.continuous_realOperator_apply z).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun s ↦ (S.realOperator (t - s)).continuous.continuousAt)

/-- If `g ∈ L¹(0, T; X)`, then `s ↦ S.realOperator (t - s) (g s)` lies in `L¹(0, t; X)` for all
`t ∈ [0, T]`. -/
theorem integrableOn_semigroup_apply (S : StronglyContinuousSemigroup X) {g : ℝ → X} {T t : ℝ}
    (hg : IntegrableOn g (Ioc 0 T) volume) (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (g s)) (Ioc 0 t) volume := by
  obtain ⟨M, _, hM⟩ := exists_norm_realOperator_le_on_Icc S T
  have hg_t := hg.mono_set (Ioc_subset_Ioc_right ht.2)
  exact (hg_t.norm.const_mul M).mono'
    (aestronglyMeasurable_semigroup_apply S t hg_t.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ((S.realOperator _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right
        (hM (t - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩) (norm_nonneg _)))

/-- Continuity of the Duhamel convolution `t ↦ ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g s)` on
`[0, T]` for any `g ∈ L¹(0, T; X)`. -/
theorem continuousOn_duhamelIntegral (S : StronglyContinuousSemigroup X) {g : ℝ → X} {T : ℝ}
    (hg : IntegrableOn g (Ioc 0 T) volume) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g s)) (Icc 0 T) := by
  obtain ⟨M, hM1, hM⟩ := exists_norm_realOperator_le_on_Icc S T
  intro t₀ ht₀
  let G : ℝ → ℝ → X := fun t s ↦ (Ioc 0 t).indicator (fun r ↦ S.realOperator (t - r) (g r)) s
  have hG_eq : ∀ t ∈ Icc 0 T,
      (∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g s)) = ∫ s in Ioc 0 T, G t s := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht.1, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right ht.2)]
  have htend : Tendsto (fun t ↦ ∫ s in Ioc 0 T, G t s) (𝓝[Icc 0 T] t₀)
      (𝓝 (∫ s in Ioc 0 T, G t₀ s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ M * ‖g s‖)
      (Eventually.of_forall fun t ↦
        (aestronglyMeasurable_semigroup_apply S t hg.aestronglyMeasurable).indicator
          measurableSet_Ioc)
      (eventually_nhdsWithin_of_forall fun t ht ↦
        ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ ?_) (hg.norm.const_mul M) ?_
    · dsimp only [G]
      by_cases hst : s ∈ Ioc 0 t
      · rw [indicator_of_mem hst]
        exact ((S.realOperator _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (hM (t - s) ⟨sub_nonneg.mpr hst.2, by linarith [hst.1, ht.2]⟩) (norm_nonneg _))
      · rw [indicator_of_notMem hst, norm_zero]
        exact mul_nonneg (zero_le_one.trans hM1) (norm_nonneg _)
    · have hne : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), s ≠ t₀ := by
        rw [ae_iff, show {s : ℝ | ¬ s ≠ t₀} = {t₀} by ext; simp,
          Measure.restrict_apply (MeasurableSet.singleton t₀)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      filter_upwards [(ae_restrict_mem measurableSet_Ioc).and hne] with s ⟨hs, hsne⟩
      rcases lt_or_gt_of_ne hsne with hlt | hgt
      · have hev : ∀ᶠ t in 𝓝[Icc 0 T] t₀, G t s = S.realOperator (t - s) (g s) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with t ht
          exact indicator_of_mem (⟨hs.1, ht.le⟩ : s ∈ Ioc 0 t) _
        rw [show G t₀ s = S.realOperator (t₀ - s) (g s) from
          indicator_of_mem (⟨hs.1, hlt.le⟩ : s ∈ Ioc 0 t₀) _]
        exact ((((S.continuous_realOperator_apply (g s)).comp
          (continuous_id.sub continuous_const)).tendsto t₀).mono_left
            nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm)
      · have hev : ∀ᶠ t in 𝓝[Icc 0 T] t₀, G t s = 0 := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with t ht
          exact indicator_of_notMem (fun (h : s ∈ Ioc 0 t) ↦ not_lt.mpr h.2 ht) _
        rw [show G t₀ s = 0 from
          indicator_of_notMem (fun (h : s ∈ Ioc 0 t₀) ↦ not_lt.mpr h.2 hgt) _]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact (htend.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hG_eq t ht).symm)).trans
    (by rw [← hG_eq t₀ ht₀])

end DuhamelIntegral

/-! ### Semilinear and linear mild solutions -/

section MildSolutions

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A trajectory `x : ℝ → X` is a mild solution on `[0, T]` of
`x'(t) = A x(t) + B u(t) + f(t, x(t), u(t))` with initial state `x₀` and control `u` if `x` is
continuous on `[0, T]` and satisfies Duhamel's integral equation for all `t ∈ [0, T]`. -/
def IsSemilinearMildSolution (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : ℝ → X → U → X) (T : ℝ) (x₀ : X) (u : ℝ → U) (x : ℝ → X) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
    x t = S.realOperator t x₀ +
      ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (B (u s) + f s (x s) (u s))

/-- Equational unfolding of `IsSemilinearMildSolution`. -/
theorem isSemilinearMildSolution_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : ℝ → X → U → X) (T : ℝ) (x₀ : X) (u : ℝ → U) (x : ℝ → X) :
    IsSemilinearMildSolution S B f T x₀ u x = (ContinuousOn x (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
      x t = S.realOperator t x₀ +
        ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (B (u s) + f s (x s) (u s))) := by rfl

/-- Logical characterization of `IsSemilinearMildSolution`. -/
@[grind =]
theorem isSemilinearMildSolution_iff {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : ℝ → X → U → X} {T : ℝ} {x₀ : X} {u : ℝ → U} {x : ℝ → X} :
    IsSemilinearMildSolution S B f T x₀ u x ↔ ContinuousOn x (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
      x t = S.realOperator t x₀ +
        ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (B (u s) + f s (x s) (u s)) := Iff.rfl

/-- Every semilinear mild solution is continuous on `[0, T]`. -/
theorem IsSemilinearMildSolution.continuousOn {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : ℝ → X → U → X} {T : ℝ} {x₀ : X} {u : ℝ → U} {x : ℝ → X}
    (hx : IsSemilinearMildSolution S B f T x₀ u x) : ContinuousOn x (Icc 0 T) := hx.1

/-- Duhamel integral equation satisfied by a semilinear mild solution on `[0, T]`. -/
theorem IsSemilinearMildSolution.eq_integral {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : ℝ → X → U → X} {T : ℝ} {x₀ : X} {u : ℝ → U} {x : ℝ → X}
    (hx : IsSemilinearMildSolution S B f T x₀ u x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t = S.realOperator t x₀ +
      ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (B (u s) + f s (x s) (u s)) := hx.2 t ht

/-- Any semilinear mild solution on `[0, T]` with `0 ≤ T` satisfies `x 0 = x₀`. -/
theorem IsSemilinearMildSolution.apply_zero {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : ℝ → X → U → X} {T : ℝ} {x₀ : X} {u : ℝ → U} {x : ℝ → X}
    (hx : IsSemilinearMildSolution S B f T x₀ u x) (hT : 0 ≤ T) : x 0 = x₀ := by
  simpa only [StronglyContinuousSemigroup.realOperator_zero, ContinuousLinearMap.id_apply,
    intervalIntegral.integral_same, add_zero] using hx.eq_integral ⟨le_rfl, hT⟩

/-- Congruence of `IsSemilinearMildSolution` under agreement on `[0, T]` and `(0, T]`. -/
theorem IsSemilinearMildSolution.congr {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : ℝ → X → U → X} {T : ℝ} {x₀ : X} {u₁ u₂ : ℝ → U} {x₁ x₂ : ℝ → X}
    (hx : IsSemilinearMildSolution S B f T x₀ u₁ x₁)
    (hu : EqOn u₁ u₂ (Ioc 0 T)) (hxeq : EqOn x₁ x₂ (Icc 0 T)) :
    IsSemilinearMildSolution S B f T x₀ u₂ x₂ := by
  refine ⟨hx.1.congr (fun _ ht ↦ (hxeq ht).symm), fun t ht ↦ ?_⟩
  rw [← hxeq ht, hx.2 t ht]; congr 1
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩; rw [hu hsT, hxeq (Ioc_subset_Icc_self hsT)]

/-- Explicit linear mild solution `t ↦ S.realOperator t x₀ + ∫ s in 0..t, S.realOperator (t - s)
(B (u s))`. -/
def linearMildSolution (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (x₀ : X) (u : ℝ → U) (t : ℝ) : X :=
  S.realOperator t x₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (B (u s))

/-- Function-level unfolding of `linearMildSolution`. -/
theorem linearMildSolution_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (x₀ : X) (u : ℝ → U) : linearMildSolution S B x₀ u =
      fun t ↦ S.realOperator t x₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (B (u s)) := by rfl

/-- Pointwise evaluation of `linearMildSolution`. -/
@[simp, grind =]
theorem linearMildSolution_apply (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (x₀ : X) (u : ℝ → U) (t : ℝ) : linearMildSolution S B x₀ u t =
      S.realOperator t x₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (B (u s)) := by rfl

/-- At `t = 0`, the linear mild solution evaluates to `x₀`. -/
theorem linearMildSolution_zero (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (x₀ : X) (u : ℝ → U) : linearMildSolution S B x₀ u 0 = x₀ := by simp [linearMildSolution_apply]

/-- Continuity of `linearMildSolution` on `[0, T]` for any `L²(0, T; U)` control `u`. -/
theorem continuousOn_linearMildSolution [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] X) {T : ℝ} (x₀ : X) {u : ℝ → U} (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    ContinuousOn (linearMildSolution S B x₀ u) (Icc 0 T) := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  exact (S.continuous_realOperator_apply x₀).continuousOn.add
    (continuousOn_duhamelIntegral S (B.integrable_comp (hu.integrable one_le_two)))

/-- For `f = 0` and any `u ∈ L²(0, T; U)`, `linearMildSolution` is a mild solution on `[0, T]`. -/
theorem isSemilinearMildSolution_linearMildSolution [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X) {T : ℝ} (x₀ : X) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    IsSemilinearMildSolution S B 0 T x₀ u (linearMildSolution S B x₀ u) :=
  ⟨continuousOn_linearMildSolution S B x₀ hu, fun _ _ ↦ by simp [linearMildSolution_apply]⟩

/-- For `f = 0`, `x` is a mild solution on `[0, T]` iff it agrees with `linearMildSolution` on
`[0, T]`. -/
theorem isSemilinearMildSolution_zero_iff [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {T : ℝ} {x₀ : X} {u : ℝ → U} {x : ℝ → X}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    IsSemilinearMildSolution S B 0 T x₀ u x ↔ EqOn x (linearMildSolution S B x₀ u) (Icc 0 T) :=
  ⟨fun hx t ht ↦ by simpa [linearMildSolution_apply] using hx.2 t ht,
    fun heq ↦ ⟨(continuousOn_linearMildSolution S B x₀ hu).congr heq,
      fun t ht ↦ by simpa [linearMildSolution_apply] using heq ht⟩⟩

end MildSolutions

/-! ### Bielecki weighted contraction, existence, uniqueness, deviation bound, and cocycle -/

section WellPosedness

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Smooth cumulative Bielecki weight `G` for `K ∈ L¹(0, T)` giving contraction factor `1/2`. -/
private lemma exists_bielecki_weight {T : ℝ} {K : ℝ → ℝ}
    (hK_int : IntegrableOn K (Ioc 0 T) volume) (hK_nn : ∀ t ∈ Icc 0 T, 0 ≤ K t)
    {M : ℝ} (hM : 1 ≤ M) :
    ∃ G : ℝ → ℝ, Continuous G ∧ ∀ t ∈ Icc 0 T,
      ∫ s in Ioc 0 t, K s * Real.exp ((4 * M) * G s) ≤
        (1 / (2 * M)) * Real.exp ((4 * M) * G t) := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hK_ind : Integrable ((Ioc 0 T).indicator K) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hK_int
  obtain ⟨h, _, hh_dist, hh_cont, hh_int⟩ :=
    hK_ind.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < 1 / (4 * M))
  let g : ℝ → ℝ := fun s ↦ max (h s) 0
  have hg_cont : Continuous g := hh_cont.max continuous_const
  have hg_ioc : IntegrableOn g (Ioc 0 T) volume :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdiff_le : ∫ s in Ioc 0 T, |K s - g s| ≤ 1 / (4 * M) := by
    calc ∫ s in Ioc 0 T, |K s - g s| ≤ ∫ s in Ioc 0 T, ‖(Ioc 0 T).indicator K s - h s‖ :=
          setIntegral_mono_on (hK_int.sub hg_ioc).norm (hK_ind.sub hh_int).norm.integrableOn
            measurableSet_Ioc fun s hs ↦ by
              rw [indicator_of_mem hs, Real.norm_eq_abs]
              have hKs := hK_nn s (Ioc_subset_Icc_self hs); dsimp only [g]
              rcases le_total (h s) 0 with hle | hge
              · rw [max_eq_right hle, sub_zero, abs_of_nonneg hKs, abs_of_nonneg (by linarith)]
                linarith
              · rw [max_eq_left hge]
      _ ≤ ∫ s, ‖(Ioc 0 T).indicator K s - h s‖ :=
          setIntegral_le_integral (hK_ind.sub hh_int).norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      _ ≤ 1 / (4 * M) := hh_dist
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hG_deriv : ∀ t, HasDerivAt G (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv t).continuousAt
  have hG_mono : ∀ s t, s ≤ t → G s ≤ G t := fun s t hst ↦ by
    dsimp only [G]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 s) (hg_cont.intervalIntegrable s t)]
    have hnn : 0 ≤ ∫ r in s..t, g r :=
      intervalIntegral.integral_nonneg hst fun r _ ↦ le_max_right (h r) 0
    linarith
  refine ⟨G, hG_cont, fun t ht ↦ ?_⟩
  set β : ℝ := 4 * M
  have hβpos : 0 < β := by positivity
  have hexp_cont : Continuous (fun s ↦ Real.exp (β * G s)) :=
    Real.continuous_exp.comp (continuous_const.mul hG_cont)
  have hftc : ∫ s in (0 : ℝ)..t, β * g s * Real.exp (β * G s) = Real.exp (β * G t) - 1 := by
    have hderiv : ∀ s ∈ uIcc 0 t,
        HasDerivAt (fun r ↦ Real.exp (β * G r)) (β * g s * Real.exp (β * G s)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r ↦ β * G r) (β * g s) s :=
        ((hasDerivAt_const s β).mul (hG_deriv s)).congr_deriv (by simp)
      simpa [mul_comm, mul_left_comm, mul_assoc] using h1.exp
    simpa [G, intervalIntegral.integral_same, mul_zero, Real.exp_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((continuous_const.mul hg_cont).mul hexp_cont).intervalIntegrable 0 t)
  have hpart1 : ∫ s in Ioc 0 t, g s * Real.exp (β * G s) ≤ (1 / β) * Real.exp (β * G t) := by
    rw [← intervalIntegral.integral_of_le ht.1, one_div, ← div_eq_inv_mul, le_div_iff₀' hβpos,
      ← intervalIntegral.integral_const_mul]
    linarith [show (∫ s in (0 : ℝ)..t, β * (g s * Real.exp (β * G s))) = Real.exp (β * G t) - 1
      by simpa [mul_assoc] using hftc]
  have hsub_t : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hdiff_t : IntegrableOn (fun s ↦ |K s - g s|) (Ioc 0 t) volume :=
    ((hK_int.mono_set hsub_t).sub (hg_ioc.mono_set hsub_t)).norm
  have hexp_le : ∀ s ∈ Ioc 0 t, Real.exp (β * G s) ≤ Real.exp (β * G t) := fun s hs ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hG_mono s t hs.2) hβpos.le)
  have hdiff_exp_int : IntegrableOn (fun s ↦ |K s - g s| * Real.exp (β * G s)) (Ioc 0 t) volume :=
    (hdiff_t.mul_const (Real.exp (β * G t))).mono'
      (hdiff_t.aestronglyMeasurable.mul hexp_cont.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hexp_le s hs) (abs_nonneg _))
  have hpart2 : ∫ s in Ioc 0 t, |K s - g s| * Real.exp (β * G s) ≤
      (1 / (4 * M)) * Real.exp (β * G t) :=
    calc _ ≤ ∫ s in Ioc 0 t, |K s - g s| * Real.exp (β * G t) :=
          setIntegral_mono_on hdiff_exp_int (hdiff_t.mul_const _) measurableSet_Ioc fun s hs ↦
            mul_le_mul_of_nonneg_left (hexp_le s hs) (abs_nonneg _)
      _ = (∫ s in Ioc 0 t, |K s - g s|) * Real.exp (β * G t) := integral_mul_const _ _
      _ ≤ (∫ s in Ioc 0 T, |K s - g s|) * Real.exp (β * G t) := mul_le_mul_of_nonneg_right
          (setIntegral_mono_set (hK_int.sub hg_ioc).norm (ae_of_all _ fun _ ↦ abs_nonneg _)
            hsub_t.eventuallySubset) (Real.exp_nonneg _)
      _ ≤ (1 / (4 * M)) * Real.exp (β * G t) :=
          mul_le_mul_of_nonneg_right hdiff_le (Real.exp_nonneg _)
  have hK_exp_int : IntegrableOn (fun s ↦ K s * Real.exp (β * G s)) (Ioc 0 t) volume :=
    ((hK_int.mono_set hsub_t).norm.mul_const (Real.exp (β * G t))).mono'
      ((hK_int.mono_set hsub_t).aestronglyMeasurable.mul hexp_cont.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hexp_le s hs) (norm_nonneg _))
  have hg_exp_int : IntegrableOn (fun s ↦ g s * Real.exp (β * G s)) (Ioc 0 t) volume :=
    (hg_cont.mul hexp_cont).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc _ ≤ ∫ s in Ioc 0 t, (g s * Real.exp (β * G s) + |K s - g s| * Real.exp (β * G s)) :=
        setIntegral_mono_on hK_exp_int (hg_exp_int.add hdiff_exp_int) measurableSet_Ioc fun s _ ↦ by
          nlinarith [le_abs_self (K s - g s), Real.exp_pos (β * G s)]
    _ = (∫ s in Ioc 0 t, g s * Real.exp (β * G s)) +
          ∫ s in Ioc 0 t, |K s - g s| * Real.exp (β * G s) := integral_add hg_exp_int hdiff_exp_int
    _ ≤ (1 / β) * Real.exp (β * G t) + (1 / (4 * M)) * Real.exp (β * G t) :=
        add_le_add hpart1 hpart2
    _ = (1 / (2 * M)) * Real.exp (β * G t) := by dsimp [β]; ring

private def clampIcc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min s T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

private lemma continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

private lemma clampIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    clampIcc hT s = ⟨s, hs⟩ := by ext; simp [clampIcc, min_eq_left hs.2, max_eq_right hs.1]

/-- Bielecki-weighted Duhamel operator on `C(Icc 0 T, X)`. -/
private def bieleckiOp (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {f : ℝ → X → U → X} {T : ℝ} {K : ℝ → ℝ} {c : ℝ} (hT : 0 ≤ T)
    (hf : IsCaratheodoryLipschitzBounded f T K c) (x₀ : X) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) {G : ℝ → ℝ} (hG_cont : Continuous G) (β : ℝ)
    (y : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, X) :=
  ⟨fun t ↦ Real.exp (-β * G t.val) • (S.realOperator t.val x₀ + ∫ s in (0 : ℝ)..t.val,
      S.realOperator (t.val - s) (B (u s) + f s (Real.exp (β * G s) • y (clampIcc hT s)) (u s))),
    by
      have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
      have hstate : Continuous (fun s ↦ Real.exp (β * G s) • y (clampIcc hT s)) :=
        (Real.continuous_exp.comp (continuous_const.mul hG_cont)).smul
          (y.continuous.comp (continuous_clampIcc hT))
      have hforcing := (B.integrable_comp (hu.integrable one_le_two)).add
        (hf.integrableOn_comp hstate.aestronglyMeasurable hu.aestronglyMeasurable)
      exact ((Real.continuous_exp.comp (continuous_const.mul hG_cont)).continuousOn.smul
        ((S.continuous_realOperator_apply x₀).continuousOn.add
          (continuousOn_duhamelIntegral S hforcing))).comp_continuous
        continuous_subtypeVal fun t ↦ t.property⟩

private lemma bieleckiOp_apply (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {f : ℝ → X → U → X} {T : ℝ} {K : ℝ → ℝ} {c : ℝ} (hT : 0 ≤ T)
    (hf : IsCaratheodoryLipschitzBounded f T K c) (x₀ : X) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) {G : ℝ → ℝ} (hG_cont : Continuous G) (β : ℝ)
    (y : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T) :
    bieleckiOp S B hT hf x₀ hu hG_cont β y t =
      Real.exp (-β * G t.val) • (S.realOperator t.val x₀ + ∫ s in (0 : ℝ)..t.val,
        S.realOperator (t.val - s)
          (B (u s) + f s (Real.exp (β * G s) • y (clampIcc hT s)) (u s))) := by rfl

private lemma contractingWith_bieleckiOp (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {f : ℝ → X → U → X} {T M : ℝ} {K : ℝ → ℝ} {c : ℝ} (hT : 0 ≤ T)
    (hf : IsCaratheodoryLipschitzBounded f T K c) (x₀ : X) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) (hM1 : 1 ≤ M)
    (hM : ∀ t ∈ Icc 0 T, ‖S.realOperator t‖ ≤ M) {G : ℝ → ℝ} (hG_cont : Continuous G)
    (hG_est : ∀ t ∈ Icc 0 T,
      ∫ s in Ioc 0 t, K s * Real.exp ((4 * M) * G s) ≤ (1 / (2 * M)) * Real.exp ((4 * M) * G t)) :
    ContractingWith (1 / 2 : ℝ≥0) (bieleckiOp S B hT hf x₀ hu hG_cont (4 * M)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  set β : ℝ := 4 * M
  have hBu := B.integrable_comp (hu.integrable one_le_two)
  have hstate : ∀ y : C(Icc (0 : ℝ) T, X),
      Continuous (fun s ↦ Real.exp (β * G s) • y (clampIcc hT s)) := fun y ↦
    (Real.continuous_exp.comp (continuous_const.mul hG_cont)).smul
      (y.continuous.comp (continuous_clampIcc hT))
  have hforcing : ∀ y : C(Icc (0 : ℝ) T, X),
      IntegrableOn (fun s ↦ B (u s) + f s (Real.exp (β * G s) • y (clampIcc hT s)) (u s))
        (Ioc 0 T) volume := fun y ↦
    hBu.add (hf.integrableOn_comp (hstate y).aestronglyMeasurable hu.aestronglyMeasurable)
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ⟨t, ht⟩ ↦ ?_
  change ‖bieleckiOp S B hT hf x₀ hu hG_cont β y₁ ⟨t, ht⟩ -
      bieleckiOp S B hT hf x₀ hu hG_cont β y₂ ⟨t, ht⟩‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖
  have hsub : bieleckiOp S B hT hf x₀ hu hG_cont β y₁ ⟨t, ht⟩ -
        bieleckiOp S B hT hf x₀ hu hG_cont β y₂ ⟨t, ht⟩ =
      Real.exp (-β * G t) • ∫ s in Ioc 0 t, S.realOperator (t - s)
        (f s (Real.exp (β * G s) • y₁ (clampIcc hT s)) (u s) -
          f s (Real.exp (β * G s) • y₂ (clampIcc hT s)) (u s)) := by
    rw [bieleckiOp_apply, bieleckiOp_apply, ← smul_sub, add_sub_add_left_eq_sub,
      intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      ← integral_sub (integrableOn_semigroup_apply S (hforcing y₁) ht)
        (integrableOn_semigroup_apply S (hforcing y₂) ht)]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
      rw [← map_sub, add_sub_add_left_eq_sub]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hdiff_int := (hf.integrableOn_comp (hstate y₁).aestronglyMeasurable
    hu.aestronglyMeasurable).sub
    (hf.integrableOn_comp (hstate y₂).aestronglyMeasurable hu.aestronglyMeasurable)
  have hKt := hf.integrable_lipschitz.mono_set (Ioc_subset_Ioc_right ht.2)
  have hint_K : IntegrableOn (fun s ↦ K s * Real.exp (β * G s)) (Ioc 0 t) volume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Real.continuous_exp.comp (continuous_const.mul hG_cont)).continuousOn
    exact (hKt.norm.mul_const C).mono' (hKt.aestronglyMeasurable.mul
      (Real.continuous_exp.comp (continuous_const.mul hG_cont)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC s ⟨hs.1.le, hs.2.trans ht.2⟩)
          (norm_nonneg _))
  have hnorm_int : ‖∫ s in Ioc 0 t, S.realOperator (t - s)
        (f s (Real.exp (β * G s) • y₁ (clampIcc hT s)) (u s) -
          f s (Real.exp (β * G s) • y₂ (clampIcc hT s)) (u s))‖ ≤
      M * ‖y₁ - y₂‖ * ∫ s in Ioc 0 t, K s * Real.exp (β * G s) :=
    calc _ ≤ ∫ s in Ioc 0 t, ‖S.realOperator (t - s)
            (f s (Real.exp (β * G s) • y₁ (clampIcc hT s)) (u s) -
              f s (Real.exp (β * G s) • y₂ (clampIcc hT s)) (u s))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 t, M * ‖y₁ - y₂‖ * (K s * Real.exp (β * G s)) :=
          setIntegral_mono_on (integrableOn_semigroup_apply S hdiff_int ht).norm
            (hint_K.const_mul (M * ‖y₁ - y₂‖)) measurableSet_Ioc fun s hs ↦ by
              have hs_icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
              have hy_le : ‖Real.exp (β * G s) • y₁ (clampIcc hT s) -
                  Real.exp (β * G s) • y₂ (clampIcc hT s)‖ ≤ Real.exp (β * G s) * ‖y₁ - y₂‖ := by
                rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_left
                  (ContinuousMap.norm_coe_le_norm (y₁ - y₂) (clampIcc hT s)) (Real.exp_nonneg _)
              calc _ ≤ ‖S.realOperator (t - s)‖ * _ := (S.realOperator (t - s)).le_opNorm _
                _ ≤ M * (K s * _) := mul_le_mul
                    (hM (t - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩)
                    (hf.lipschitz_state s hs_icc _ _ (u s)) (norm_nonneg _) hMpos.le
                _ ≤ M * (K s * (Real.exp (β * G s) * ‖y₁ - y₂‖)) := mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hy_le (hf.nonneg_lipschitz s hs_icc)) hMpos.le
                _ = M * ‖y₁ - y₂‖ * (K s * Real.exp (β * G s)) := by ring
      _ = M * ‖y₁ - y₂‖ * ∫ s in Ioc 0 t, K s * Real.exp (β * G s) := integral_const_mul _ _
  calc _ ≤ Real.exp (-β * G t) * (M * ‖y₁ - y₂‖ * ∫ s in Ioc 0 t, K s * Real.exp (β * G s)) :=
        mul_le_mul_of_nonneg_left hnorm_int (Real.exp_nonneg _)
    _ ≤ Real.exp (-β * G t) * (M * ‖y₁ - y₂‖ * ((1 / (2 * M)) * Real.exp (β * G t))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hG_est t ht) (mul_nonneg hMpos.le (norm_nonneg _)))
          (Real.exp_nonneg _)
    _ = (Real.exp (-β * G t) * Real.exp (β * G t)) * (M * (1 / (2 * M))) * ‖y₁ - y₂‖ := by ring
    _ = (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]; field_simp [hMpos.ne']

/-- Existence and uniqueness of semilinear mild solutions on `[0, T]` via the Bielecki-weighted
Banach contraction principle on `C(Icc 0 T, X)`. -/
theorem exists_unique_isSemilinearMildSolution (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {f : ℝ → X → U → X} {T : ℝ} {K : ℝ → ℝ} {c : ℝ} (hT : 0 ≤ T)
    (hf : IsCaratheodoryLipschitzBounded f T K c) (x₀ : X) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    ∃ x : ℝ → X, IsSemilinearMildSolution S B f T x₀ u x ∧
      ∀ y : ℝ → X, IsSemilinearMildSolution S B f T x₀ u y → EqOn y x (Icc 0 T) := by
  obtain ⟨M, hM1, hM⟩ := exists_norm_realOperator_le_on_Icc S T
  obtain ⟨G, hG_cont, hG_est⟩ :=
    exists_bielecki_weight hf.integrable_lipschitz hf.nonneg_lipschitz hM1
  set β : ℝ := 4 * M
  have hcontr := contractingWith_bieleckiOp S B hT hf x₀ hu hM1 hM hG_cont hG_est
  obtain ⟨yStar, hyStar_fp, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top 0 _)
  let toState : C(Icc (0 : ℝ) T, X) → ℝ → X := fun y s ↦ Real.exp (β * G s) • y (clampIcc hT s)
  refine ⟨toState yStar, ⟨((Real.continuous_exp.comp (continuous_const.mul hG_cont)).smul
      (yStar.continuous.comp (continuous_clampIcc hT))).continuousOn, fun t ht ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have hfp_t := congrArg (fun z : C(Icc (0 : ℝ) T, X) ↦ z ⟨t, ht⟩) hyStar_fp.symm
    dsimp only [toState]
    rw [clampIcc_of_mem hT ht, hfp_t, bieleckiOp_apply, smul_smul, ← Real.exp_add, neg_mul,
      add_neg_cancel, Real.exp_zero, one_smul]
  · let w : C(Icc (0 : ℝ) T, X) := ⟨fun t ↦ Real.exp (-β * G t.val) • y t.val,
      ((Real.continuous_exp.comp (continuous_const.mul hG_cont)).continuousOn.smul
        hy.continuousOn).comp_continuous continuous_subtypeVal fun t ↦ t.property⟩
    have hw_eval : ∀ s (hs : s ∈ Icc 0 T), Real.exp (β * G s) • w (clampIcc hT s) = y s := by
      intro s hs; rw [clampIcc_of_mem hT hs]
      change Real.exp (β * G s) • (Real.exp (-β * G s) • y s) = y s
      rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
    have hw_fp : Function.IsFixedPt (bieleckiOp S B hT hf x₀ hu hG_cont β) w := by
      ext ⟨t, ht⟩; rw [bieleckiOp_apply]
      change Real.exp (-β * G t) • _ = Real.exp (-β * G t) • y t
      rw [hy.eq_integral ht]; congr 2
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [hw_eval s ⟨hs.1.le, hs.2.trans ht.2⟩]
    have hweq := (hcontr.eq_or_edist_eq_top_of_fixedPoints hw_fp hyStar_fp).resolve_right
      (edist_ne_top _ _)
    intro t ht
    calc y t = Real.exp (β * G t) • w (clampIcc hT t) := (hw_eval t ht).symm
      _ = toState yStar t := by
        rw [clampIcc_of_mem hT ht, congrArg (fun z : C(Icc (0 : ℝ) T, X) ↦ z ⟨t, ht⟩) hweq]
        simp [toState, clampIcc_of_mem hT ht]

/-- Global existence of a semilinear mild solution on `[0, T]`. -/
theorem exists_isSemilinearMildSolution (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {f : ℝ → X → U → X} {T : ℝ} {K : ℝ → ℝ} {c : ℝ} (hT : 0 ≤ T)
    (hf : IsCaratheodoryLipschitzBounded f T K c) (x₀ : X) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    ∃ x : ℝ → X, IsSemilinearMildSolution S B f T x₀ u x :=
  let ⟨x, hx, _⟩ := exists_unique_isSemilinearMildSolution S B hT hf x₀ hu; ⟨x, hx⟩

/-- Uniqueness on `[0, T]` of semilinear mild solutions. -/
theorem IsSemilinearMildSolution.eqOn_of_isSemilinearMildSolution
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : ℝ → X → U → X} {T : ℝ}
    {K : ℝ → ℝ} {c : ℝ} {x₀ : X} {u : ℝ → U} {x₁ x₂ : ℝ → X}
    (hx₁ : IsSemilinearMildSolution S B f T x₀ u x₁)
    (hx₂ : IsSemilinearMildSolution S B f T x₀ u x₂) (hT : 0 ≤ T)
    (hf : IsCaratheodoryLipschitzBounded f T K c) (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    EqOn x₁ x₂ (Icc 0 T) := by
  obtain ⟨_, _, huniq⟩ := exists_unique_isSemilinearMildSolution S B hT hf x₀ hu
  exact (huniq x₁ hx₁).trans (huniq x₂ hx₂).symm

/-- Canonical mild solution trajectory associated with `(S, B, f, T, x₀, u)`, chosen whenever a
mild solution exists on `[0, T]` and defaulting to `0` otherwise. -/
def semilinearMildSolution (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : ℝ → X → U → X) (T : ℝ) (x₀ : X) (u : ℝ → U) : ℝ → X := by
  classical exact if h : ∃ x, IsSemilinearMildSolution S B f T x₀ u x then h.choose else 0

omit [CompleteSpace X] in
/-- Equational unfolding of `semilinearMildSolution`. -/
theorem semilinearMildSolution_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : ℝ → X → U → X) (T : ℝ) (x₀ : X) (u : ℝ → U) : semilinearMildSolution S B f T x₀ u =
      @dite _ (∃ x, IsSemilinearMildSolution S B f T x₀ u x) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- The canonical trajectory `semilinearMildSolution` is a semilinear mild solution on `[0, T]`. -/
theorem isSemilinearMildSolution_semilinearMildSolution (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] X) {f : ℝ → X → U → X} {T : ℝ} {K : ℝ → ℝ} {c : ℝ} (hT : 0 ≤ T)
    (hf : IsCaratheodoryLipschitzBounded f T K c) (x₀ : X) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    IsSemilinearMildSolution S B f T x₀ u (semilinearMildSolution S B f T x₀ u) := by
  have hex := exists_isSemilinearMildSolution S B hT hf x₀ hu
  rw [semilinearMildSolution_def, dite_eq_left hex]; exact hex.choose_spec

/-- The canonical mild solution evaluates to `x₀` at `t = 0`. -/
theorem semilinearMildSolution_zero (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {f : ℝ → X → U → X} {T : ℝ} {K : ℝ → ℝ} {c : ℝ} (hT : 0 ≤ T)
    (hf : IsCaratheodoryLipschitzBounded f T K c) (x₀ : X) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) : semilinearMildSolution S B f T x₀ u 0 = x₀ :=
  (isSemilinearMildSolution_semilinearMildSolution S B hT hf x₀ hu).apply_zero hT

/-- Continuity of `semilinearMildSolution` on `[0, T]`. -/
theorem continuousOn_semilinearMildSolution (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {f : ℝ → X → U → X} {T : ℝ} {K : ℝ → ℝ} {c : ℝ} (hT : 0 ≤ T)
    (hf : IsCaratheodoryLipschitzBounded f T K c) (x₀ : X) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    ContinuousOn (semilinearMildSolution S B f T x₀ u) (Icc 0 T) :=
  (isSemilinearMildSolution_semilinearMildSolution S B hT hf x₀ hu).continuousOn

/-- Duhamel integral equation satisfied by `semilinearMildSolution` on `[0, T]`. -/
theorem semilinearMildSolution_eq_integral (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {f : ℝ → X → U → X} {T : ℝ} {K : ℝ → ℝ} {c : ℝ} (hT : 0 ≤ T)
    (hf : IsCaratheodoryLipschitzBounded f T K c) (x₀ : X) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    semilinearMildSolution S B f T x₀ u t = S.realOperator t x₀ +
      ∫ s in (0 : ℝ)..t,
        S.realOperator (t - s) (B (u s) + f s (semilinearMildSolution S B f T x₀ u s) (u s)) :=
  (isSemilinearMildSolution_semilinearMildSolution S B hT hf x₀ hu).eq_integral ht

/-- Any mild solution agrees with `semilinearMildSolution` everywhere on `[0, T]`. -/
theorem eqOn_semilinearMildSolution {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : ℝ → X → U → X} {T : ℝ} {K : ℝ → ℝ} {c : ℝ} {x₀ : X} {u : ℝ → U} {x : ℝ → X}
    (hx : IsSemilinearMildSolution S B f T x₀ u x) (hT : 0 ≤ T)
    (hf : IsCaratheodoryLipschitzBounded f T K c) (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    EqOn x (semilinearMildSolution S B f T x₀ u) (Icc 0 T) :=
  hx.eqOn_of_isSemilinearMildSolution
    (isSemilinearMildSolution_semilinearMildSolution S B hT hf x₀ hu) hT hf hu

/-- Deviation bound: `‖x t - linearMildSolution S B x₀ u t‖ ≤ M_T * c * t` on `[0, T]`. -/
theorem norm_sub_linearMildSolution_le {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : ℝ → X → U → X} {T M_T : ℝ} {K : ℝ → ℝ} {c : ℝ} {x₀ : X} {u : ℝ → U} {x : ℝ → X}
    (hx : IsSemilinearMildSolution S B f T x₀ u x) (hf : IsCaratheodoryLipschitzBounded f T K c)
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T)))
    (hM : ∀ s ∈ Icc 0 T, ‖S.realOperator s‖ ≤ M_T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖x t - linearMildSolution S B x₀ u t‖ ≤ M_T * c * t := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  have hM0 : 0 ≤ M_T := (norm_nonneg _).trans (hM 0 ⟨le_rfl, ht.1.trans ht.2⟩)
  have hBu := B.integrable_comp (hu.integrable one_le_two)
  have hf_int := hf.integrableOn_comp
    ((hx.1.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) hu.aestronglyMeasurable
  have hdiff : x t - linearMildSolution S B x₀ u t =
      ∫ s in Ioc 0 t, S.realOperator (t - s) (f s (x s) (u s)) := by
    rw [hx.2 t ht, linearMildSolution_apply, add_sub_add_left_eq_sub,
      intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    simp_rw [map_add]
    rw [integral_add (integrableOn_semigroup_apply S hBu ht)
      (integrableOn_semigroup_apply S hf_int ht), add_sub_cancel_left]
  rw [hdiff]
  calc _ ≤ ∫ s in Ioc 0 t, ‖S.realOperator (t - s) (f s (x s) (u s))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc 0 t, (M_T * c) :=
        setIntegral_mono_on (integrableOn_semigroup_apply S hf_int ht).norm
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s hs ↦
          ((S.realOperator _).le_opNorm _).trans (mul_le_mul
            (hM (t - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩)
            (hf.norm_le s ⟨hs.1.le, hs.2.trans ht.2⟩ (x s) (u s)) (norm_nonneg _) hM0)
    _ = M_T * c * t := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal ht.1, mul_comm]

/-- Deviation bound specialized to `semilinearMildSolution`. -/
theorem norm_semilinearMildSolution_sub_linear_le (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] X) {f : ℝ → X → U → X} {T M_T : ℝ} {K : ℝ → ℝ} {c : ℝ} (hT : 0 ≤ T)
    (hf : IsCaratheodoryLipschitzBounded f T K c) (x₀ : X) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T)))
    (hM : ∀ s ∈ Icc 0 T, ‖S.realOperator s‖ ≤ M_T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖semilinearMildSolution S B f T x₀ u t - linearMildSolution S B x₀ u t‖ ≤ M_T * c * t :=
  norm_sub_linearMildSolution_le
    (isSemilinearMildSolution_semilinearMildSolution S B hT hf x₀ hu) hf hu hM ht

omit [NormedSpace ℝ U] in
/-- Concatenating `L²(0, τ; U)` and `L²(0, T - τ; U)` controls preserves `L²(0, T; U)`. -/
theorem memLp_concat {T τ : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) {u₁ u₂ : ℝ → U}
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioc 0 τ)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioc 0 (T - τ)))) :
    MemLp (fun t ↦ if t ≤ τ then u₁ t else u₂ (t - τ)) 2 (volume.restrict (Ioc 0 T)) := by
  have h1 : MemLp ((Ioc 0 τ).indicator u₁) 2 (volume.restrict (Ioc 0 T)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc_right hτT)]
    exact hu₁.eLpNorm_lt_top
  have hpre : (fun t : ℝ ↦ t - τ) ⁻¹' Ioc 0 (T - τ) = Ioc τ T := by
    ext t; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have hu₂_shift : MemLp (fun t ↦ u₂ (t - τ)) 2 (volume.restrict (Ioc τ T)) :=
    hu₂.comp_measurePreserving (by
      simpa [hpre] using
        (measurePreserving_sub_right volume τ).restrict_preimage (s := Ioc 0 (T - τ))
          measurableSet_Ioc)
  have h2 : MemLp ((Ioc τ T).indicator (fun t ↦ u₂ (t - τ))) 2 (volume.restrict (Ioc 0 T)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc_left hτ)]
    exact hu₂_shift.eLpNorm_lt_top
  refine (h1.add h2).ae_eq (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  dsimp only [Pi.add_apply]
  by_cases hle : t ≤ τ
  · rw [ite_eq_left hle, indicator_of_mem (⟨ht.1, hle⟩ : t ∈ Ioc 0 τ),
      indicator_of_notMem (fun (h : t ∈ Ioc τ T) ↦ not_lt.mpr hle h.1), add_zero]
  · rw [ite_eq_right hle, indicator_of_notMem (fun (h : t ∈ Ioc 0 τ) ↦ hle h.2),
      indicator_of_mem (⟨not_le.mp hle, ht.2⟩ : t ∈ Ioc τ T), zero_add]

/-- Semigroup cocycle / gluing theorem: concatenating mild solutions on `[0, τ]` and `[0, T - τ]`
produces a mild solution on `[0, T]` for the concatenated control. -/
theorem isSemilinearMildSolution_concat {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : ℝ → X → U → X} {T τ : ℝ} {K : ℝ → ℝ} {c : ℝ} {x₀ : X} {u₁ u₂ : ℝ → U} {x₁ x₂ : ℝ → X}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hf : IsCaratheodoryLipschitzBounded f T K c)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioc 0 τ)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioc 0 (T - τ))))
    (hx₁ : IsSemilinearMildSolution S B f τ x₀ u₁ x₁)
    (hx₂ : IsSemilinearMildSolution S B (fun t x u ↦ f (t + τ) x u) (T - τ) (x₁ τ) u₂ x₂) :
    IsSemilinearMildSolution S B f T x₀
      (fun t ↦ if t ≤ τ then u₁ t else u₂ (t - τ))
      (fun t ↦ if t ≤ τ then x₁ t else x₂ (t - τ)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  let uCat : ℝ → U := fun t ↦ if t ≤ τ then u₁ t else u₂ (t - τ)
  let xCat : ℝ → X := fun t ↦ if t ≤ τ then x₁ t else x₂ (t - τ)
  have hx₂_zero : x₂ 0 = x₁ τ := hx₂.apply_zero (sub_nonneg.mpr hτT)
  have hxCat_cont : ContinuousOn xCat (Icc 0 T) := by
    have hleft : ContinuousOn xCat (Icc 0 τ) := hx₁.1.congr fun _ ht ↦ ite_eq_left ht.2
    have hright : ContinuousOn xCat (Icc τ T) := by
      have hcomp : ContinuousOn (fun t ↦ x₂ (t - τ)) (Icc τ T) :=
        hx₂.1.comp (continuous_id.sub continuous_const).continuousOn
          fun _ ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩
      refine hcomp.congr fun t ht ↦ ?_
      by_cases hle : t ≤ τ
      · obtain rfl : t = τ := le_antisymm hle ht.1; simp [xCat, hx₂_zero]
      · exact ite_eq_right hle
    simpa [Icc_union_Icc_eq_Icc hτ hτT] using
      hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  have huCat_lp := memLp_concat hτ hτT hu₁ hu₂
  have hforcing : IntegrableOn (fun s ↦ B (uCat s) + f s (xCat s) (uCat s)) (Ioc 0 T) volume :=
    (B.integrable_comp (huCat_lp.integrable one_le_two)).add (hf.integrableOn_comp
      ((hxCat_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      huCat_lp.aestronglyMeasurable)
  refine ⟨hxCat_cont, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ τ
  · change xCat t = S.realOperator t x₀ +
      ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (B (uCat s) + f s (xCat s) (uCat s))
    rw [show xCat t = x₁ t from ite_eq_left hle, hx₁.2 t ⟨ht.1, hle⟩]; congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦ by
      simp only [uCat, xCat, ite_eq_left (hs.2.trans hle)]
  · have hlt : τ < t := not_le.mp hle
    set h : ℝ := t - τ
    have hh0 : 0 ≤ h := sub_nonneg.mpr hlt.le
    have hint_all := integrableOn_semigroup_apply S hforcing ht
    have hint_0τ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mpr
      (hint_all.mono_set (Ioc_subset_Ioc_right hlt.le))
    have hint_τt := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr
      (hint_all.mono_set (Ioc_subset_Ioc_left hτ))
    have hint_x1_τ : IntervalIntegrable
        (fun s ↦ S.realOperator (τ - s) (B (u₁ s) + f s (x₁ s) (u₁ s))) volume 0 τ := by
      have : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := ⟨by simp⟩
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mpr
        (integrableOn_semigroup_apply S ((B.integrable_comp (hu₁.integrable one_le_two)).add
          ((hf.mono hτT).integrableOn_comp
            ((hx₁.1.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
            hu₁.aestronglyMeasurable)) ⟨hτ, le_rfl⟩)
    have hfirst : (∫ s in (0 : ℝ)..τ,
          S.realOperator (t - s) (B (uCat s) + f s (xCat s) (uCat s))) =
        S.realOperator h (∫ s in (0 : ℝ)..τ,
          S.realOperator (τ - s) (B (u₁ s) + f s (x₁ s) (u₁ s))) := by
      rw [← (S.realOperator h).intervalIntegral_comp_comm hint_x1_τ,
        intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hτ]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      change S.realOperator (t - s) (B (uCat s) + f s (xCat s) (uCat s)) =
        S.realOperator h (S.realOperator (τ - s) (B (u₁ s) + f s (x₁ s) (u₁ s)))
      simp only [uCat, xCat, ite_eq_left hs.2]
      rw [← S.realOperator_add_apply h (τ - s) hh0 (sub_nonneg.mpr hs.2),
        show h + (τ - s) = t - s by dsimp [h]; ring]
    have hsecond : (∫ s in τ..t,
          S.realOperator (t - s) (B (uCat s) + f s (xCat s) (uCat s))) =
        ∫ r in (0 : ℝ)..h, S.realOperator (h - r) (B (u₂ r) + f (r + τ) (x₂ r) (u₂ r)) := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun s ↦ S.realOperator (t - s) (B (uCat s) + f s (xCat s) (uCat s))) τ (a := 0) (b := h)
      rw [zero_add, show h + τ = t by dsimp [h]; ring] at hcomp
      rw [← hcomp, intervalIntegral.integral_of_le hh0, intervalIntegral.integral_of_le hh0]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hnot : ¬ (r + τ ≤ τ) := by linarith [hr.1]
      change S.realOperator (t - (r + τ))
          (B (uCat (r + τ)) + f (r + τ) (xCat (r + τ)) (uCat (r + τ))) = _
      simp only [uCat, xCat, ite_eq_right hnot, add_sub_cancel_right]
      rw [show t - (r + τ) = h - r by dsimp [h]; ring]
    change xCat t = S.realOperator t x₀ +
      ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (B (uCat s) + f s (xCat s) (uCat s))
    rw [show xCat t = x₂ h from ite_eq_right hle,
      (intervalIntegral.integral_add_adjacent_intervals hint_0τ hint_τt).symm,
      hfirst, hsecond, hx₂.2 h ⟨hh0, sub_le_sub_right ht.2 τ⟩, hx₁.2 τ ⟨hτ, le_rfl⟩, map_add,
      ← S.realOperator_add_apply h τ hh0 hτ x₀, show h + τ = t by dsimp [h]; ring, add_assoc]

end WellPosedness

/-! ### Partial exact controllability and exact controllability -/

section Controllability

variable {X U H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `(S, B, f)` is `L`-partially exactly controllable to `M ⊆ H` on `[0, T]`. -/
def IsPartiallyExactlyControllableTo (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : ℝ → X → U → X) (L : X →L[ℝ] H) (T : ℝ) (M : Set H) : Prop :=
  ∀ (x₀ : X), ∀ h ∈ M, ∃ u : ℝ → U, MemLp u 2 (volume.restrict (Ioc 0 T)) ∧
    ∃ x : ℝ → X, IsSemilinearMildSolution S B f T x₀ u x ∧ L (x T) = h

/-- Equational unfolding of `IsPartiallyExactlyControllableTo`. -/
theorem isPartiallyExactlyControllableTo_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : ℝ → X → U → X) (L : X →L[ℝ] H) (T : ℝ) (M : Set H) :
    IsPartiallyExactlyControllableTo S B f L T M = (∀ (x₀ : X), ∀ h ∈ M,
      ∃ u : ℝ → U, MemLp u 2 (volume.restrict (Ioc 0 T)) ∧
        ∃ x : ℝ → X, IsSemilinearMildSolution S B f T x₀ u x ∧ L (x T) = h) := by rfl

/-- Logical characterization of `IsPartiallyExactlyControllableTo`. -/
@[grind =]
theorem isPartiallyExactlyControllableTo_iff {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : ℝ → X → U → X} {L : X →L[ℝ] H} {T : ℝ} {M : Set H} :
    IsPartiallyExactlyControllableTo S B f L T M ↔ ∀ (x₀ : X), ∀ h ∈ M,
      ∃ u : ℝ → U, MemLp u 2 (volume.restrict (Ioc 0 T)) ∧
        ∃ x : ℝ → X, IsSemilinearMildSolution S B f T x₀ u x ∧ L (x T) = h := Iff.rfl

/-- `(S, B, f)` is `L`-partially exactly controllable on `[0, T]`. -/
def IsPartiallyExactlyControllable (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : ℝ → X → U → X) (L : X →L[ℝ] H) (T : ℝ) : Prop :=
  ∀ (x₀ : X) (h : H), ∃ u : ℝ → U, MemLp u 2 (volume.restrict (Ioc 0 T)) ∧
    ∃ x : ℝ → X, IsSemilinearMildSolution S B f T x₀ u x ∧ L (x T) = h

/-- Equational unfolding of `IsPartiallyExactlyControllable`. -/
theorem isPartiallyExactlyControllable_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : ℝ → X → U → X) (L : X →L[ℝ] H) (T : ℝ) : IsPartiallyExactlyControllable S B f L T =
      (∀ (x₀ : X) (h : H), ∃ u : ℝ → U, MemLp u 2 (volume.restrict (Ioc 0 T)) ∧
        ∃ x : ℝ → X, IsSemilinearMildSolution S B f T x₀ u x ∧ L (x T) = h) := by rfl

/-- Logical characterization of `IsPartiallyExactlyControllable`. -/
@[grind =]
theorem isPartiallyExactlyControllable_iff {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : ℝ → X → U → X} {L : X →L[ℝ] H} {T : ℝ} : IsPartiallyExactlyControllable S B f L T ↔
      ∀ (x₀ : X) (h : H), ∃ u : ℝ → U, MemLp u 2 (volume.restrict (Ioc 0 T)) ∧
        ∃ x : ℝ → X, IsSemilinearMildSolution S B f T x₀ u x ∧ L (x T) = h := Iff.rfl

/-- `L`-partial exact controllability coincides with controllability to `Set.univ`. -/
theorem isPartiallyExactlyControllable_iff_to_univ {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {f : ℝ → X → U → X} {L : X →L[ℝ] H} {T : ℝ} :
    IsPartiallyExactlyControllable S B f L T ↔ IsPartiallyExactlyControllableTo S B f L T univ := by
  simp [isPartiallyExactlyControllable_iff, isPartiallyExactlyControllableTo_iff]

/-- `(S, B, f)` is exactly controllable on `[0, T]` (`id`-partially exactly controllable). -/
def IsExactlyControllable (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : ℝ → X → U → X) (T : ℝ) : Prop :=
  IsPartiallyExactlyControllable S B f (ContinuousLinearMap.id ℝ X) T

/-- Equational unfolding of `IsExactlyControllable`. -/
theorem isExactlyControllable_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : ℝ → X → U → X) (T : ℝ) : IsExactlyControllable S B f T =
      IsPartiallyExactlyControllable S B f (ContinuousLinearMap.id ℝ X) T := by rfl

/-- Logical characterization of `IsExactlyControllable`. -/
@[grind =]
theorem isExactlyControllable_iff {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X}
    {f : ℝ → X → U → X} {T : ℝ} : IsExactlyControllable S B f T ↔
      ∀ (x₀ x₁ : X), ∃ u : ℝ → U, MemLp u 2 (volume.restrict (Ioc 0 T)) ∧
        ∃ x : ℝ → X, IsSemilinearMildSolution S B f T x₀ u x ∧ x T = x₁ := Iff.rfl

/-- `(S, B)` is linearly `L`-partially exactly controllable on `[0, T]`. -/
def IsLinearlyPartiallyExactlyControllable (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (L : X →L[ℝ] H) (T : ℝ) : Prop :=
  ∀ (x₀ : X) (h : H),
    ∃ u : ℝ → U, MemLp u 2 (volume.restrict (Ioc 0 T)) ∧ L (linearMildSolution S B x₀ u T) = h

/-- Equational unfolding of `IsLinearlyPartiallyExactlyControllable`. -/
theorem isLinearlyPartiallyExactlyControllable_def (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] X) (L : X →L[ℝ] H) (T : ℝ) : IsLinearlyPartiallyExactlyControllable S B L T =
      (∀ (x₀ : X) (h : H), ∃ u : ℝ → U, MemLp u 2 (volume.restrict (Ioc 0 T)) ∧
        L (linearMildSolution S B x₀ u T) = h) := by rfl

/-- Logical characterization of `IsLinearlyPartiallyExactlyControllable`. -/
@[grind =]
theorem isLinearlyPartiallyExactlyControllable_iff {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {L : X →L[ℝ] H} {T : ℝ} : IsLinearlyPartiallyExactlyControllable S B L T ↔
      ∀ (x₀ : X) (h : H), ∃ u : ℝ → U, MemLp u 2 (volume.restrict (Ioc 0 T)) ∧
        L (linearMildSolution S B x₀ u T) = h := Iff.rfl

/-- For `0 ≤ T` on a Banach space `X`, linear `L`-partial exact controllability coincides with
semilinear `L`-partial exact controllability for `f = 0`. -/
theorem isLinearlyPartiallyExactlyControllable_iff_isPartiallyExactlyControllable_zero
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {L : X →L[ℝ] H}
    {T : ℝ} (hT : 0 ≤ T) :
    IsLinearlyPartiallyExactlyControllable S B L T ↔ IsPartiallyExactlyControllable S B 0 L T :=
  ⟨fun hlin x₀ h ↦ let ⟨u, hu, hL⟩ := hlin x₀ h
    ⟨u, hu, linearMildSolution S B x₀ u, isSemilinearMildSolution_linearMildSolution S B x₀ hu, hL⟩,
   fun hsemi x₀ h ↦ let ⟨u, hu, _, hx, hL⟩ := hsemi x₀ h
    ⟨u, hu, ((isSemilinearMildSolution_zero_iff hu).mp hx ⟨hT, le_rfl⟩) ▸ hL⟩⟩

/-- Exact controllability implies `L`-partial exact controllability for every surjective `L`. -/
theorem IsExactlyControllable.isPartiallyExactlyControllable_of_surjective
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : ℝ → X → U → X} {T : ℝ}
    (hctrl : IsExactlyControllable S B f T) {L : X →L[ℝ] H} (hL : Function.Surjective L) :
    IsPartiallyExactlyControllable S B f L T := fun x₀ h ↦
  let ⟨x₁, hx₁⟩ := hL h; let ⟨u, hu, x, hx, hxT⟩ := hctrl x₀ x₁
  ⟨u, hu, x, hx, hx₁ ▸ congrArg L hxT⟩

private lemma id_realOperator_eq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) :
    (StronglyContinuousSemigroup.id E).realOperator r = ContinuousLinearMap.id ℝ E := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]

/-- Nontrivial separation witness on `WithLp 2 (ℝ × ℝ)`: with `S = id`, `B u = (u, 0)`,
`L (x₁, x₂) = x₁`, `f = 0`, and `T = 1`, the system is `L`-partially exactly controllable (and
linearly so) while failing to be exactly controllable. -/
theorem exists_partiallyExactlyControllable_not_exactlyControllable :
    ∃ (S : StronglyContinuousSemigroup (WithLp 2 (ℝ × ℝ)))
      (B : ℝ →L[ℝ] WithLp 2 (ℝ × ℝ)) (L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ),
      IsPartiallyExactlyControllable S B 0 L 1 ∧
        IsLinearlyPartiallyExactlyControllable S B L 1 ∧ ¬ IsExactlyControllable S B 0 1 := by
  let S := StronglyContinuousSemigroup.id (WithLp 2 (ℝ × ℝ))
  let B : ℝ →L[ℝ] WithLp 2 (ℝ × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let L : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
  have hlin : IsLinearlyPartiallyExactlyControllable S B L 1 := fun x₀ h ↦
    ⟨fun _ ↦ h - L x₀, memLp_const _, by
      simp only [S, linearMildSolution_apply, id_realOperator_eq, ContinuousLinearMap.id_apply,
        intervalIntegral.integral_const, sub_zero, one_smul, map_add]
      change L x₀ + (h - L x₀) = h; ring⟩
  have hnot : ¬ IsExactlyControllable S B 0 1 := fun hex ↦ by
    obtain ⟨u, hu, x, hx, hx1⟩ := hex 0 (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    have hBu : IntervalIntegrable (fun s ↦ B (u s)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (B.integrable_comp (hu.integrable one_le_two))
    have hsnd : WithLp.sndL 2 ℝ ℝ ℝ (x 1) = 0 := by
      rw [(isSemilinearMildSolution_zero_iff hu).mp hx ⟨zero_le_one, le_rfl⟩,
        linearMildSolution_apply]
      simp only [S, id_realOperator_eq, ContinuousLinearMap.id_apply, zero_add]
      rw [← (WithLp.sndL 2 ℝ ℝ ℝ).intervalIntegral_comp_comm hBu]
      have h0 : ∀ s : ℝ, WithLp.sndL 2 ℝ ℝ ℝ (B (u s)) = 0 := fun _ ↦ rfl; simp [h0]
    have hx1' : x 1 = WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) := hx1
    rw [hx1'] at hsnd; change (1 : ℝ) = 0 at hsnd; exact one_ne_zero hsnd
  exact ⟨S, B, L,
    (isLinearlyPartiallyExactlyControllable_iff_isPartiallyExactlyControllable_zero
      zero_le_one).mp hlin, hlin, hnot⟩

/-- Positive witness for `IsExactlyControllable` on `ℝ` (`S = id`, `B = id`, `f = 0`, `T = 1`). -/
theorem exists_isExactlyControllable_real :
    ∃ (S : StronglyContinuousSemigroup ℝ) (B : ℝ →L[ℝ] ℝ), IsExactlyControllable S B 0 1 := by
  refine ⟨StronglyContinuousSemigroup.id ℝ, ContinuousLinearMap.id ℝ ℝ, ?_⟩
  rw [IsExactlyControllable,
    ← isLinearlyPartiallyExactlyControllable_iff_isPartiallyExactlyControllable_zero zero_le_one]
  exact fun x₀ x₁ ↦ ⟨fun _ ↦ x₁ - x₀, memLp_const _, by
    simp [linearMildSolution_apply, id_realOperator_eq]⟩

/-- Negative witness for `IsPartiallyExactlyControllable` on `ℝ` (`B = 0`, `L = id`, `T = 1`). -/
theorem exists_not_isPartiallyExactlyControllable_real :
    ∃ (S : StronglyContinuousSemigroup ℝ) (B : ℝ →L[ℝ] ℝ) (L : ℝ →L[ℝ] ℝ),
      ¬ IsPartiallyExactlyControllable S B 0 L 1 := by
  refine ⟨StronglyContinuousSemigroup.id ℝ, 0, ContinuousLinearMap.id ℝ ℝ, ?_⟩
  rw [← isLinearlyPartiallyExactlyControllable_iff_isPartiallyExactlyControllable_zero zero_le_one]
  intro hctrl; obtain ⟨u, _, hL⟩ := hctrl 0 1
  simp [linearMildSolution_apply, id_realOperator_eq] at hL

end Controllability

end PaperLib.SemilinearControl

end
