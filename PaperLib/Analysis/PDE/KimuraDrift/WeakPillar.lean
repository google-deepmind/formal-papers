module

public import PaperLib.Analysis.PDE.KimuraDrift.Basic

import PaperLib.Analysis.PDE.KimuraDrift.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chalub–Souza Well-Posedness Pillar, Asymptotics, and Sharpness for Kimura Diffusion

Global well-posedness, regularity, and exponential convergence theorem of Chalub and Souza (2009)
for the degenerate one-dimensional Kimura / Wright–Fisher selection-drift equation on $[0, 1]$,
together with probability-measure and pure-drift corollaries, the wrong-sign adjoint formulation,
and base-case and sharpness counterexamples proved under standard Lean axioms.

## Main declarations

* `TauCeti.PDE.kimuraWrongSignBackwardOp`, `TauCeti.PDE.IsKimuraWrongSignWeakSolution`,
  `TauCeti.PDE.isKimuraWrongSignWeakSolution_iff`,
  `TauCeti.PDE.isKimuraWrongSignWeakSolution_iff_neg_drift`,
  `TauCeti.PDE.isKimuraWrongSignWeakSolution_iff_selectionDrift_neg`:
  reversed-drift-sign backward operator and weak solution predicate with exact reduction to
  negated drift.
* `TauCeti.PDE.chalubSouza_boundaryDirac_unconditional`,
  `TauCeti.PDE.not_isKimuraWeakSolution_wrongSign_conservation`,
  `TauCeti.PDE.not_isKimuraWeakSolution_oneWay_stationaryDiracZero`:
  stationary boundary-Dirac solutions, sign-sharpness of the backward drift operator via
  conservation-law distortion, and non-stationarity of $\delta_0$ under non-vanishing one-way
  mutation drift.
* `TauCeti.PDE.chalubSouza_kimura_weak_solution`:
  Chalub–Souza (2009) well-posedness, smoothness, conservation, and exponential decay theorem for
  arbitrary finite Borel measures supported on $[0, 1]$ under natural selection drift
  $M(x) = x(1 - x)(\eta x + \beta)$.
* `TauCeti.PDE.chalubSouza_kimura_prob`, `TauCeti.PDE.chalubSouza_kimura_pureDrift`,
  `TauCeti.PDE.exists_isKimuraWrongSignWeakSolution_dirac_mid`:
  specializations to probability measures, pure drift ($M \equiv 0$), and a joint inhabitation
  witness for the sign-sharpness counterexample.

## References

* Chenghua Duan, Chun Liu, Xingye Yue, *The Cumulative Distribution Function Based Method for
  Random Drift Model*, arXiv:2310.17117 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### Wrong-sign backward operator and weak solution predicate -/

section WrongSign

/-- Reversed-drift-sign backward Kolmogorov operator
$a(x)\,\varphi''(x) - M(x)\,\varphi'(x)$, corresponding to
$x(1 - x)\frac{M(x)}{x(x - 1)}\varphi'(x)$ on $(0, 1)$. -/
def kimuraWrongSignBackwardOp (M φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  kimuraDiffCoeff x * deriv (deriv φ) x - M x * deriv φ x

/-- Defining formula for `kimuraWrongSignBackwardOp`. -/
lemma kimuraWrongSignBackwardOp_def (M φ : ℝ → ℝ) :
    kimuraWrongSignBackwardOp M φ = fun x ↦
      kimuraDiffCoeff x * deriv (deriv φ) x - M x * deriv φ x := rfl

/-- Pointwise evaluation of `kimuraWrongSignBackwardOp`. -/
@[simp, grind =]
lemma kimuraWrongSignBackwardOp_apply (M φ : ℝ → ℝ) (x : ℝ) :
    kimuraWrongSignBackwardOp M φ x =
      kimuraDiffCoeff x * deriv (deriv φ) x - M x * deriv φ x := rfl

/-- Rewriting `kimuraWrongSignBackwardOp` as `kimuraBackwardOp` with negated drift. -/
lemma kimuraWrongSignBackwardOp_eq_kimuraBackwardOp_neg (M φ : ℝ → ℝ) (x : ℝ) :
    kimuraWrongSignBackwardOp M φ x = kimuraBackwardOp (fun y ↦ -M y) φ x := by
  rw [kimuraWrongSignBackwardOp_apply, kimuraBackwardOp_apply]
  ring

/-- Wrong-sign measure-valued weak solution predicate on $[0, \infty) \times [0, 1]$, identical to
`IsKimuraWeakSolution` except for replacing `kimuraBackwardOp` with
`kimuraWrongSignBackwardOp`. -/
def IsKimuraWrongSignWeakSolution (M : ℝ → ℝ) (f₀ : Measure ℝ) (f : ℝ → Measure ℝ) : Prop :=
  (IsFiniteMeasure f₀ ∧ f₀ (Icc 0 1)ᶜ = 0) ∧
  (∀ t : ℝ, 0 ≤ t → IsFiniteMeasure (f t) ∧ f t (Icc 0 1)ᶜ = 0) ∧
  (∃ B : ℝ, ∀ᵐ t ∂(Measure.restrict volume (Ici 0)), (f t Set.univ).toReal ≤ B) ∧
  (∀ g : ℝ → ℝ, Continuous g →
    AEStronglyMeasurable (fun t ↦ ∫ x, g x ∂(f t)) (Measure.restrict volume (Ici 0))) ∧
  (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    -∫ t in Ici (0 : ℝ), ∫ x, deriv (fun s ↦ φ (s, x)) t ∂(f t) =
      (∫ t in Ici (0 : ℝ), ∫ x, kimuraWrongSignBackwardOp M (fun y ↦ φ (t, y)) x ∂(f t)) +
        ∫ x, φ (0, x) ∂f₀)

/-- Defining formula for `IsKimuraWrongSignWeakSolution`. -/
lemma isKimuraWrongSignWeakSolution_def (M : ℝ → ℝ) (f₀ : Measure ℝ) (f : ℝ → Measure ℝ) :
    IsKimuraWrongSignWeakSolution M f₀ f =
      ((IsFiniteMeasure f₀ ∧ f₀ (Icc 0 1)ᶜ = 0) ∧
      (∀ t : ℝ, 0 ≤ t → IsFiniteMeasure (f t) ∧ f t (Icc 0 1)ᶜ = 0) ∧
      (∃ B : ℝ, ∀ᵐ t ∂(Measure.restrict volume (Ici 0)), (f t Set.univ).toReal ≤ B) ∧
      (∀ g : ℝ → ℝ, Continuous g →
        AEStronglyMeasurable (fun t ↦ ∫ x, g x ∂(f t)) (Measure.restrict volume (Ici 0))) ∧
      (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        -∫ t in Ici (0 : ℝ), ∫ x, deriv (fun s ↦ φ (s, x)) t ∂(f t) =
          (∫ t in Ici (0 : ℝ), ∫ x, kimuraWrongSignBackwardOp M (fun y ↦ φ (t, y)) x ∂(f t)) +
            ∫ x, φ (0, x) ∂f₀)) := rfl

/-- Equivalent expanded predicate for `IsKimuraWrongSignWeakSolution`. -/
@[simp, grind =]
lemma isKimuraWrongSignWeakSolution_iff (M : ℝ → ℝ) (f₀ : Measure ℝ) (f : ℝ → Measure ℝ) :
    IsKimuraWrongSignWeakSolution M f₀ f ↔
      (IsFiniteMeasure f₀ ∧ f₀ (Icc 0 1)ᶜ = 0) ∧
      (∀ t : ℝ, 0 ≤ t → IsFiniteMeasure (f t) ∧ f t (Icc 0 1)ᶜ = 0) ∧
      (∃ B : ℝ, ∀ᵐ t ∂(Measure.restrict volume (Ici 0)), (f t Set.univ).toReal ≤ B) ∧
      (∀ g : ℝ → ℝ, Continuous g →
        AEStronglyMeasurable (fun t ↦ ∫ x, g x ∂(f t)) (Measure.restrict volume (Ici 0))) ∧
      (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        -∫ t in Ici (0 : ℝ), ∫ x, deriv (fun s ↦ φ (s, x)) t ∂(f t) =
          (∫ t in Ici (0 : ℝ), ∫ x, kimuraWrongSignBackwardOp M (fun y ↦ φ (t, y)) x ∂(f t)) +
            ∫ x, φ (0, x) ∂f₀) := Iff.rfl

section WrongSignAccessors

variable {M : ℝ → ℝ} {f₀ : Measure ℝ} {f : ℝ → Measure ℝ}

/-- The initial measure of a wrong-sign Kimura weak solution is finite. -/
lemma IsKimuraWrongSignWeakSolution.isFiniteMeasure_init
    (h : IsKimuraWrongSignWeakSolution M f₀ f) : IsFiniteMeasure f₀ := h.1.1

/-- The initial measure of a wrong-sign Kimura weak solution is supported on $[0, 1]$. -/
lemma IsKimuraWrongSignWeakSolution.init_compl_Icc
    (h : IsKimuraWrongSignWeakSolution M f₀ f) : f₀ (Icc 0 1)ᶜ = 0 := h.1.2

/-- For $t \ge 0$, `f t` of a wrong-sign Kimura weak solution is finite. -/
lemma IsKimuraWrongSignWeakSolution.isFiniteMeasure_at
    (h : IsKimuraWrongSignWeakSolution M f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    IsFiniteMeasure (f t) := (h.2.1 t ht).1

/-- For $t \ge 0$, `f t` of a wrong-sign Kimura weak solution is supported on $[0, 1]$. -/
lemma IsKimuraWrongSignWeakSolution.compl_Icc_at
    (h : IsKimuraWrongSignWeakSolution M f₀ f) {t : ℝ} (ht : 0 ≤ t) :
    f t (Icc 0 1)ᶜ = 0 := (h.2.1 t ht).2

/-- Essential $L^\infty([0, \infty))$ mass bound for a wrong-sign Kimura weak solution. -/
lemma IsKimuraWrongSignWeakSolution.exists_bound
    (h : IsKimuraWrongSignWeakSolution M f₀ f) :
    ∃ B : ℝ, ∀ᵐ t ∂(Measure.restrict volume (Ici 0)), (f t Set.univ).toReal ≤ B := h.2.2.1

/-- Weak* measurability of `t ↦ ∫ x, g x ∂(f t)` on $[0, \infty)$ for continuous $g$. -/
lemma IsKimuraWrongSignWeakSolution.aestronglyMeasurable_integral
    (h : IsKimuraWrongSignWeakSolution M f₀ f) {g : ℝ → ℝ} (hg : Continuous g) :
    AEStronglyMeasurable (fun t ↦ ∫ x, g x ∂(f t)) (Measure.restrict volume (Ici 0)) :=
  h.2.2.2.1 g hg

/-- Wrong-sign weak PDE identity tested against $C_c^\infty(\mathbb{R} \times \mathbb{R})$
functions. -/
lemma IsKimuraWrongSignWeakSolution.weak_eq
    (h : IsKimuraWrongSignWeakSolution M f₀ f) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    -∫ t in Ici (0 : ℝ), ∫ x, deriv (fun s ↦ φ (s, x)) t ∂(f t) =
      (∫ t in Ici (0 : ℝ), ∫ x, kimuraWrongSignBackwardOp M (fun y ↦ φ (t, y)) x ∂(f t)) +
        ∫ x, φ (0, x) ∂f₀ :=
  h.2.2.2.2 φ hφ hφc

end WrongSignAccessors

/-- Equivalence between `IsKimuraWrongSignWeakSolution M f₀ f` and
`IsKimuraWeakSolution (fun y ↦ -M y) f₀ f`. -/
theorem isKimuraWrongSignWeakSolution_iff_neg_drift
    (M : ℝ → ℝ) (f₀ : Measure ℝ) (f : ℝ → Measure ℝ) :
    IsKimuraWrongSignWeakSolution M f₀ f ↔ IsKimuraWeakSolution (fun y ↦ -M y) f₀ f := by
  simp_rw [isKimuraWrongSignWeakSolution_iff, isKimuraWeakSolution_iff,
    kimuraWrongSignBackwardOp_eq_kimuraBackwardOp_neg]

/-- Equivalence between `IsKimuraWrongSignWeakSolution (kimuraSelectionDrift η β) f₀ f` and
`IsKimuraWeakSolution (kimuraSelectionDrift (-η) (-β)) f₀ f`. -/
theorem isKimuraWrongSignWeakSolution_iff_selectionDrift_neg
    (η β : ℝ) (f₀ : Measure ℝ) (f : ℝ → Measure ℝ) :
    IsKimuraWrongSignWeakSolution (kimuraSelectionDrift η β) f₀ f ↔
      IsKimuraWeakSolution (kimuraSelectionDrift (-η) (-β)) f₀ f := by
  have hneg : (fun y ↦ -kimuraSelectionDrift η β y) = kimuraSelectionDrift (-η) (-β) := by
    ext y
    simp only [kimuraSelectionDrift_apply]
    ring
  rw [isKimuraWrongSignWeakSolution_iff_neg_drift, hneg]

end WrongSign

/-! ### Unmarked base-case and sharpness theorems (under standard Lean axioms) -/

section Witnesses

private def unitIntervalBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private def timeBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private lemma unitIntervalBump_eventuallyEq_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (unitIntervalBump : ℝ → ℝ) =ᶠ[𝓝 x] 1 := by
  refine unitIntervalBump.eventuallyEq_one_of_mem_ball ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  change -(1 : ℝ) < x - 1 / 2 ∧ x - 1 / 2 < 1
  constructor <;> linarith [hx.1, hx.2]

private lemma timeBump_zero : timeBump 0 = 1 :=
  timeBump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)

private lemma timeBump_two : timeBump 2 = 0 :=
  timeBump.zero_of_le_dist (by simp [timeBump])

private lemma timeBump_eq_zero_of_gt {t T : ℝ} (hT : 0 < T) (ht : 2 * T < t) :
    (fun s ↦ timeBump (s / T)) =ᶠ[𝓝 t] 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds ht] with s hs
  have hs' : 2 * T < s := hs
  refine timeBump.zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (lt_trans (by positivity) hs') hT)]
  change 2 ≤ s / T
  exact (le_div_iff₀ hT).mpr hs'.le

private lemma hasCompactSupport_timeBump_div {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (fun t : ℝ ↦ timeBump (t / T)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (2 * T))
    fun t ht ↦ ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  by_contra hlt
  push Not at hlt
  have hzero : timeBump (t / T) = 0 := by
    refine timeBump.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hT]
    change 2 ≤ |t| / T
    exact (le_div_iff₀ hT).mpr hlt.le
  exact ht hzero

private lemma quasiMeasurePreserving_mul_Ioc_Ici {T : ℝ} (hT : 0 < T) :
    QuasiMeasurePreserving (fun u : ℝ ↦ T * u)
      (volume.restrict (Ioc (0 : ℝ) 2)) (volume.restrict (Ici (0 : ℝ))) := by
  refine ⟨(continuous_const_mul T).measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply (continuous_const_mul T).measurable hs,
    Measure.restrict_apply (hs.preimage (continuous_const_mul T).measurable)]
  rw [Measure.restrict_apply hs] at hs0
  have hsub : (fun u : ℝ ↦ T * u) ⁻¹' s ∩ Ioc (0 : ℝ) 2 ⊆
      (fun u : ℝ ↦ T * u) ⁻¹' (s ∩ Ici (0 : ℝ)) :=
    fun u hu ↦ ⟨hu.1, le_of_lt (mul_pos hT hu.2.1)⟩
  refine measure_mono_null hsub ?_
  simpa [smul_eq_mul] using
    (Measure.quasiMeasurePreserving_smul (μ := volume) hT.ne').preimage_null hs0

private lemma limit_integral_eq_init_of_isKimuraWeakSolution
    {M : ℝ → ℝ} {f₀ : Measure ℝ} {f : ℝ → Measure ℝ}
    (hf : IsKimuraWeakSolution M f₀ f)
    {θ : ℝ → ℝ} (hθ_cd : ContDiff ℝ ∞ θ)
    (hθ_op : ∀ x ∈ Icc (0 : ℝ) 1, kimuraBackwardOp M θ x = 0)
    {L : ℝ} (hlim : Tendsto (fun t ↦ ∫ x, θ x ∂(f t)) atTop (𝓝 L)) :
    L = ∫ x, θ x ∂f₀ := by
  let χ : ℝ → ℝ := unitIntervalBump
  let ψ : ℝ → ℝ := fun x ↦ χ x * θ x
  have hχ_cd : ContDiff ℝ ∞ χ := unitIntervalBump.contDiff
  have hψ_cd : ContDiff ℝ ∞ ψ := hχ_cd.mul hθ_cd
  have hψ_supp : HasCompactSupport ψ := unitIntervalBump.hasCompactSupport.mul_right
  have hψ_nhds : ∀ x ∈ Icc (0 : ℝ) 1, ψ =ᶠ[𝓝 x] θ := fun x hx ↦ by
    filter_upwards [unitIntervalBump_eventuallyEq_one hx] with y hy
    have hy' : χ y = 1 := hy
    simp [ψ, hy']
  have hψ_op : ∀ x ∈ Icc (0 : ℝ) 1, kimuraBackwardOp M ψ x = 0 := fun x hx ↦ by
    have h1 : deriv ψ x = deriv θ x := (hψ_nhds x hx).deriv_eq
    have h_ev : deriv ψ =ᶠ[𝓝 x] deriv θ :=
      (hψ_nhds x hx).eventuallyEq_nhds.mono fun _ hy ↦ hy.deriv_eq
    have h2 : deriv (deriv ψ) x = deriv (deriv θ) x := h_ev.deriv_eq
    rw [kimuraBackwardOp_apply, h1, h2, ← kimuraBackwardOp_apply, hθ_op x hx]
  let g : ℝ → ℝ := fun t ↦ ∫ x, θ x ∂(f t)
  have h_const_T : ∀ T : ℝ, 0 < T →
      -∫ t in Ici (0 : ℝ), deriv (fun s ↦ timeBump (s / T)) t * g t = ∫ x, θ x ∂f₀ := by
    intro T hT
    let η : ℝ → ℝ := fun t ↦ timeBump (t / T)
    have hη_cd : ContDiff ℝ ∞ η := timeBump.contDiff.comp (contDiff_id.div_const T)
    have hη_supp : HasCompactSupport η := hasCompactSupport_timeBump_div hT
    let φ : ℝ × ℝ → ℝ := fun p ↦ η p.1 * ψ p.2
    have hφ_cd : ContDiff ℝ ∞ φ :=
      (hη_cd.comp contDiff_fst).mul (hψ_cd.comp contDiff_snd)
    have hφ_supp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hη_supp.isCompact.prod hψ_supp.isCompact) fun p hp ↦ ?_
      rw [Function.mem_support] at hp
      have h1 : η p.1 ≠ 0 := fun h0 ↦ hp (by simp [φ, h0])
      have h2 : ψ p.2 ≠ 0 := fun h0 ↦ hp (by simp [φ, h0])
      exact ⟨subset_tsupport η h1, subset_tsupport ψ h2⟩
    have hweak := hf.weak_eq hφ_cd hφ_supp
    have hinit : ∫ x, φ (0, x) ∂f₀ = ∫ x, θ x ∂f₀ := by
      have hae : ∀ᵐ x ∂f₀, x ∈ Icc (0 : ℝ) 1 := by
        rw [ae_iff]
        exact hf.init_compl_Icc
      refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
      have hη0 : η 0 = 1 := by simp [η, timeBump_zero]
      simp [φ, hη0, (hψ_nhds x hx).eq_of_nhds]
    have hback : ∀ t ∈ Ici (0 : ℝ),
        ∫ x, kimuraBackwardOp M (fun y ↦ φ (t, y)) x ∂(f t) = 0 := by
      intro t ht
      have hae : ∀ᵐ x ∂(f t), x ∈ Icc (0 : ℝ) 1 := by
        rw [ae_iff]
        exact hf.compl_Icc_at ht
      refine integral_eq_zero_of_ae (hae.mono fun x hx ↦ ?_)
      have hψ_d1 : Differentiable ℝ ψ :=
        (hψ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero
      have hψ_d2 : Differentiable ℝ (deriv ψ) :=
        ((hψ_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).deriv' (n := 1)).differentiable
          one_ne_zero
      have hd1 : deriv (fun y ↦ η t * ψ y) = fun y ↦ η t * deriv ψ y := funext fun y ↦
        deriv_const_mul (η t) (hψ_d1 y)
      have hd2 : deriv (deriv (fun y ↦ η t * ψ y)) x = η t * deriv (deriv ψ) x := by
        rw [hd1]
        exact deriv_const_mul (η t) (hψ_d2 x)
      rw [kimuraBackwardOp_apply]
      dsimp only [φ]
      rw [hd2, hd1]
      calc kimuraDiffCoeff x * (η t * deriv (deriv ψ) x) + M x * (η t * deriv ψ x)
          = η t * kimuraBackwardOp M ψ x := by rw [kimuraBackwardOp_apply]; ring
        _ = 0 := by rw [hψ_op x hx, mul_zero]
    have hback_int : ∫ t in Ici (0 : ℝ),
        ∫ x, kimuraBackwardOp M (fun y ↦ φ (t, y)) x ∂(f t) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ici hback, integral_zero]
    have htime : ∀ t ∈ Ici (0 : ℝ),
        ∫ x, deriv (fun s ↦ φ (s, x)) t ∂(f t) = deriv η t * g t := by
      intro t ht
      have hη_d : DifferentiableAt ℝ η t :=
        ((hη_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero) t
      have hderiv : ∀ x : ℝ, deriv (fun s ↦ φ (s, x)) t = deriv η t * ψ x := fun x ↦ by
        dsimp only [φ]
        exact deriv_mul_const hη_d (ψ x)
      simp_rw [hderiv, integral_const_mul]
      congr 1
      have hae : ∀ᵐ x ∂(f t), x ∈ Icc (0 : ℝ) 1 := by
        rw [ae_iff]
        exact hf.compl_Icc_at ht
      exact integral_congr_ae (hae.mono fun x hx ↦ (hψ_nhds x hx).eq_of_nhds)
    rw [setIntegral_congr_fun measurableSet_Ici htime, hback_int, zero_add, hinit] at hweak
    exact hweak
  let F : ℕ → ℝ → ℝ := fun n u ↦ (-deriv timeBump u) * g ((n + 1 : ℝ) * u)
  have h_seq_eq : ∀ n : ℕ, ∫ u in (0 : ℝ)..2, F n u = ∫ x, θ x ∂f₀ := fun n ↦ by
    let T : ℝ := (n + 1 : ℝ)
    have hT : 0 < T := by positivity
    have hT0 := h_const_T T hT
    have hderiv_chain : ∀ t : ℝ,
        -deriv (fun s ↦ timeBump (s / T)) t = T⁻¹ * (-deriv timeBump (t / T)) := fun t ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s / T) T⁻¹ t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const T
      have hd2 : HasDerivAt (timeBump : ℝ → ℝ) (deriv timeBump (t / T)) (t / T) :=
        ((timeBump.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable
          one_ne_zero _).hasDerivAt
      have hcomp : deriv (fun s ↦ timeBump (s / T)) t = deriv timeBump (t / T) * T⁻¹ := by
        rw [show (fun s ↦ timeBump (s / T)) = (timeBump : ℝ → ℝ) ∘ (fun s ↦ s / T) from rfl,
          (hd2.comp t hd1).deriv]
      rw [hcomp]
      ring
    have hvan : ∀ t ∈ Ioi (0 : ℝ) \ Ioc (0 : ℝ) (2 * T),
        (-deriv (fun s ↦ timeBump (s / T)) t) * g t = 0 := fun t ht ↦ by
      have hgt : 2 * T < t := by
        by_contra hle
        push Not at hle
        exact ht.2 ⟨ht.1, hle⟩
      have hd0 : deriv (fun s ↦ timeBump (s / T)) t = 0 := by
        rw [(timeBump_eq_zero_of_gt hT hgt).deriv_eq]
        simp
      rw [hd0, neg_zero, zero_mul]
    have hset : -∫ t in Ici (0 : ℝ), deriv (fun s ↦ timeBump (s / T)) t * g t =
        ∫ t in (0 : ℝ)..(2 * T), (-deriv (fun s ↦ timeBump (s / T)) t) * g t := by
      have hneg_fn : -(∫ t in Ici (0 : ℝ), deriv (fun s ↦ timeBump (s / T)) t * g t) =
          ∫ t in Ici (0 : ℝ), (-deriv (fun s ↦ timeBump (s / T)) t) * g t := by
        rw [← integral_neg]
        congr 1
        ext t
        ring
      rw [hneg_fn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
      have h2 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
        measurableSet_Ioi Ioc_subset_Ioi_self fun t ht ↦ hvan t ht
      rw [h2, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * T)]
    have hsub : ∫ t in (0 : ℝ)..(2 * T), (-deriv (fun s ↦ timeBump (s / T)) t) * g t =
        ∫ u in (0 : ℝ)..2, F n u := by
      have hrewrite : (fun t : ℝ ↦ (-deriv (fun s ↦ timeBump (s / T)) t) * g t) =
          fun t ↦ T⁻¹ * ((-deriv timeBump (t / T)) * g t) := funext fun t ↦ by
        rw [hderiv_chain t]
        ring
      rw [hrewrite, intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun u ↦ (-deriv timeBump u) * g (T * u)) (inv_ne_zero hT.ne')
        (a := (0 : ℝ)) (b := 2 * T)
      have h2T : T⁻¹ * (2 * T) = 2 := by field_simp [hT.ne']
      rw [h2T] at hcomp
      simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp
      have hfn : (fun t : ℝ ↦ (-deriv timeBump (T⁻¹ * t)) * g (T * (T⁻¹ * t))) =
          fun t ↦ (-deriv timeBump (t / T)) * g t := funext fun t ↦ by
        rw [mul_inv_cancel_left₀ hT.ne', inv_mul_eq_div]
      rw [hfn] at hcomp
      rw [hcomp, inv_mul_cancel_left₀ hT.ne']
    rw [hset, hsub] at hT0
    exact hT0
  obtain ⟨B, hB⟩ := hf.exists_bound
  obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ_cd.continuous.continuousOn
  let M_B : ℝ := max B 0 * max Mθ 0
  have hg_bound : ∀ t : ℝ, 0 ≤ t → (f t Set.univ).toReal ≤ B → ‖g t‖ ≤ M_B := fun t ht hBt ↦ by
    have hfin : IsFiniteMeasure (f t) := hf.isFiniteMeasure_at ht
    have hae : ∀ᵐ x ∂(f t), x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      exact hf.compl_Icc_at ht
    have hθ_int : Integrable θ (f t) :=
      Integrable.of_bound hθ_cd.continuous.aestronglyMeasurable (max Mθ 0)
        (hae.mono fun x hx ↦ (hMθ x hx).trans (le_max_left _ _))
    calc ‖g t‖ = ‖∫ x, θ x ∂(f t)‖ := rfl
      _ ≤ ∫ x, ‖θ x‖ ∂(f t) := norm_integral_le_integral_norm θ
      _ ≤ ∫ _ : ℝ, max Mθ 0 ∂(f t) := by
          refine integral_mono_ae hθ_int.norm (integrable_const _) ?_
          exact hae.mono fun x hx ↦ (hMθ x hx).trans (le_max_left _ _)
      _ = (f t Set.univ).toReal * max Mθ 0 := by simp [Measure.real]
      _ ≤ max B 0 * max Mθ 0 :=
          mul_le_mul_of_nonneg_right (hBt.trans (le_max_left _ _)) (le_max_right _ _)
  have hd_cont : Continuous (deriv (timeBump : ℝ → ℝ)) :=
    (timeBump.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuous_deriv le_rfl
  let bound : ℝ → ℝ := fun u ↦ ‖deriv (timeBump : ℝ → ℝ) u‖ * M_B
  have hbound_int : IntegrableOn bound (Ioc (0 : ℝ) 2) :=
    ((hd_cont.norm.mul continuous_const).intervalIntegrable 0 2).1
  have hF_meas : ∀ n : ℕ,
      AEStronglyMeasurable (F n) (volume.restrict (Ioc (0 : ℝ) 2)) := fun n ↦ by
    have hT : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hg_meas := (hf.aestronglyMeasurable_integral hθ_cd.continuous).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_mul_Ioc_Ici hT)
    exact hd_cont.neg.aestronglyMeasurable.mul hg_meas
  have hF_bound : ∀ n : ℕ, ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 2)),
      ‖F n u‖ ≤ bound u := fun n ↦ by
    let T : ℝ := (n + 1 : ℝ)
    have hT : 0 < T := by positivity
    have hae_B : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 2)),
        (f (T * u) Set.univ).toReal ≤ B := (quasiMeasurePreserving_mul_Ioc_Ici hT).ae hB
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_B] with u hu hBu
    have hTu_nonneg : 0 ≤ T * u := mul_nonneg hT.le hu.1.le
    dsimp only [F, bound]
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left (hg_bound (T * u) hTu_nonneg hBu) (norm_nonneg _)
  have hF_lim : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 2)),
      Tendsto (fun n : ℕ ↦ F n u) atTop (𝓝 ((-deriv timeBump u) * L)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have ht_lim : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * u) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hu.1
    exact tendsto_const_nhds.mul (hlim.comp ht_lim)
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  have hlim_rhs : ∫ u in (0 : ℝ)..2, (-deriv timeBump u) * L = L := by
    have hderiv_tb : ∀ u ∈ [[(0 : ℝ), 2]],
        HasDerivAt (fun x ↦ -timeBump x) (-deriv timeBump u) u := fun u _ ↦
      ((timeBump.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable
        one_ne_zero u).hasDerivAt.neg
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_tb
        (hd_cont.neg.intervalIntegrable 0 2)]
    simp [timeBump_two, timeBump_zero]
  have hconst_seq : Tendsto (fun n : ℕ ↦ ∫ u in (0 : ℝ)..2, F n u) atTop (𝓝 (∫ x, θ x ∂f₀)) := by
    simp_rw [h_seq_eq]
    exact tendsto_const_nhds
  simp_rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)] at htend
  rw [hlim_rhs] at htend
  exact tendsto_nhds_unique htend hconst_seq

/-- Unconditional base-case witness under standard Lean axioms: for any $\eta, \beta \in
\mathbb{R}$ and boundary weights $a_0, b_0 \ge 0$, the stationary boundary-Dirac solution
$f(t) \equiv f_0 = a_0\,\delta_0 + b_0\,\delta_1$ ($r \equiv 0$, $a \equiv a_0$, $b \equiv b_0$)
satisfies all existence, regularity, decomposition, monotonicity, conservation, and exponential
convergence properties of the Chalub–Souza theorem. -/
theorem chalubSouza_boundaryDirac_unconditional (η β a₀ b₀ : ℝ) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) :
    let f₀ : Measure ℝ := ENNReal.ofReal a₀ • Measure.dirac 0 + ENNReal.ofReal b₀ • Measure.dirac 1
    let f : ℝ → Measure ℝ := fun _ ↦ f₀
    let r : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let a : ℝ → ℝ := fun _ ↦ a₀
    let b : ℝ → ℝ := fun _ ↦ b₀
    IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ f ∧
      f 0 = f₀ ∧
      (∀ ψ : ℝ → ℝ, Continuous ψ →
        Tendsto (fun t ↦ ∫ x, ψ x ∂(f t)) (𝓝[>] 0) (𝓝 (∫ x, ψ x ∂f₀))) ∧
      (∀ t : ℝ, 0 ≤ t → f t Set.univ = f₀ Set.univ) ∧
      (∀ t : ℝ, 0 ≤ t →
        ∫ x, kimuraFixationProb η β x ∂(f t) = ∫ x, kimuraFixationProb η β x ∂f₀) ∧
      (∀ t : ℝ, 0 < t →
        f t = (Measure.restrict volume (Set.Ioo 0 1)).withDensity (fun x ↦ ENNReal.ofReal (r t x)) +
          ENNReal.ofReal (a t) • Measure.dirac 0 + ENNReal.ofReal (b t) • Measure.dirac 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r t x) ∧
      ContDiffOn ℝ ∞ (Function.uncurry r) (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv (fun s ↦ r s x) t + kimuraForwardOp (kimuraSelectionDrift η β) (r t) x = 0) ∧
      ContinuousOn a (Set.Ici 0) ∧ ContDiffOn ℝ ∞ a (Set.Ioi 0) ∧ MonotoneOn a (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ a t) ∧
      ContinuousOn b (Set.Ici 0) ∧ ContDiffOn ℝ ∞ b (Set.Ioi 0) ∧ MonotoneOn b (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ b t) ∧
      Tendsto (fun t ↦ sSup ((fun x ↦ r t x) '' Set.Icc 0 1)) atTop (𝓝 0) ∧
      Tendsto a atTop (𝓝 (∫ x, (1 - kimuraFixationProb η β x) ∂f₀)) ∧
      Tendsto b atTop (𝓝 (∫ x, kimuraFixationProb η β x ∂f₀)) ∧
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ t : ℝ, t₀ ≤ t →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, r t x ≤ C * Real.exp (-lam * t)) ∧
        |a t - ∫ x, (1 - kimuraFixationProb η β x) ∂f₀| ≤ C * Real.exp (-lam * t) ∧
        |b t - ∫ x, kimuraFixationProb η β x ∂f₀| ≤ C * Real.exp (-lam * t)) := by
  intro f₀ f r a b
  obtain ⟨hweak, hmass, hmom, _, hprob⟩ :=
    isKimuraWeakSolution_boundaryDirac η β a₀ b₀ ha₀ hb₀
  have ha_int : ∫ x, (1 - kimuraFixationProb η β x) ∂f₀ = a₀ := by
    have hi0 : Integrable (fun x ↦ 1 - kimuraFixationProb η β x)
        (ENNReal.ofReal a₀ • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi1 : Integrable (fun x ↦ 1 - kimuraFixationProb η β x)
        (ENNReal.ofReal b₀ • Measure.dirac 1) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    dsimp only [f₀]
    rw [integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal ha₀, ENNReal.toReal_ofReal hb₀]
    simp [kimuraFixationProb_zero, kimuraFixationProb_one]
  have hsSup0 : ∀ t : ℝ, sSup ((fun x ↦ r t x) '' Set.Icc 0 1) = 0 := fun t ↦ by
    have himg : ((fun x ↦ r t x) '' Set.Icc (0 : ℝ) 1) = {0} := by
      ext y
      simp only [r, mem_image, mem_Icc, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hy.symm⟩⟩
    rw [himg, csSup_singleton]
  have hdecomp : ∀ t : ℝ, 0 < t →
      f t = (Measure.restrict volume (Set.Ioo 0 1)).withDensity (fun x ↦ ENNReal.ofReal (r t x)) +
        ENNReal.ofReal (a t) • Measure.dirac 0 + ENNReal.ofReal (b t) • Measure.dirac 1 := by
    intro t _
    simp [f, r, a, b, f₀]
  have hpde : ∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun s ↦ r s x) t + kimuraForwardOp (kimuraSelectionDrift η β) (r t) x = 0 := by
    intro t _ x _
    simp [r, kimuraForwardOp_apply]
  have hexp : ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ t : ℝ, t₀ ≤ t →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, r t x ≤ C * Real.exp (-lam * t)) ∧
      |a t - ∫ x, (1 - kimuraFixationProb η β x) ∂f₀| ≤ C * Real.exp (-lam * t) ∧
      |b t - ∫ x, kimuraFixationProb η β x ∂f₀| ≤ C * Real.exp (-lam * t) := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun t _ ↦ ?_⟩
    rw [ha_int, hprob]
    refine ⟨fun x _ ↦ by dsimp only [r]; exact mul_nonneg zero_le_one (Real.exp_pos _).le,
      by simp [a, (Real.exp_pos _).le], by simp [b, (Real.exp_pos _).le]⟩
  refine ⟨hweak, rfl, fun _ _ ↦ tendsto_const_nhds, fun t _ ↦ hmass t, fun t _ ↦ hmom t,
    hdecomp, fun _ _ _ _ ↦ le_rfl, contDiffOn_const, hpde,
    continuousOn_const, contDiffOn_const, monotoneOn_const, fun _ _ ↦ ha₀,
    continuousOn_const, contDiffOn_const, monotoneOn_const, fun _ _ ↦ hb₀,
    by simp_rw [hsSup0]; exact tendsto_const_nhds,
    by rw [ha_int]; exact tendsto_const_nhds,
    by rw [hprob]; exact tendsto_const_nhds,
    hexp⟩

/-- Sign-sharpness counterexample (under standard Lean axioms): reversing the sign of the drift term
in `kimuraBackwardOp` (`kimuraWrongSignBackwardOp`) distorts the conserved fixation functional
for `M = kimuraSelectionDrift 0 1` ($\eta = 0, \beta = 1$) and $f_0 = \delta_{1/2}$, forcing the
asymptotic $x = 1$ boundary mass $b^\infty$ of any wrong-sign weak solution converging to
$a^\infty \delta_0 + b^\infty \delta_1$ to equal $(e^{1/2} - 1)/(e - 1)$ rather than the true
fixation probability $e^{1/2}/(e^{1/2} + 1) = \int \theta_{0,1}\,d\delta_{1/2}$, and refuting the
true weak-solution property for that trajectory. -/
theorem not_isKimuraWeakSolution_wrongSign_conservation
    {f : ℝ → Measure ℝ} {aInf bInf : ℝ}
    (hf : IsKimuraWrongSignWeakSolution (kimuraSelectionDrift 0 1) (Measure.dirac (1 / 2 : ℝ)) f)
    (hlim : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      Tendsto (fun t ↦ ∫ x, ψ x ∂(f t)) atTop (𝓝 (aInf * ψ 0 + bInf * ψ 1))) :
    bInf = (Real.exp (1 / 2) - 1) / (Real.exp 1 - 1) ∧
      (Real.exp (1 / 2) - 1) / (Real.exp 1 - 1) ≠ Real.exp (1 / 2) / (Real.exp (1 / 2) + 1) ∧
      Real.exp (1 / 2) / (Real.exp (1 / 2) + 1) =
        ∫ x, kimuraFixationProb 0 1 x ∂(Measure.dirac (1 / 2 : ℝ)) ∧
      ¬ IsKimuraWeakSolution (kimuraSelectionDrift 0 1) (Measure.dirac (1 / 2 : ℝ)) f := by
  let θbad : ℝ → ℝ := fun x ↦ (Real.exp x - 1) / (Real.exp 1 - 1)
  have hθbad_cd : ContDiff ℝ ∞ θbad :=
    ((Real.contDiff_exp.sub contDiff_const).div_const (Real.exp 1 - 1))
  have hθbad_0 : θbad 0 = 0 := by simp [θbad]
  have hθbad_1 : θbad 1 = 1 := by
    have hne : Real.exp 1 - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
    simp [θbad, div_self hne]
  have hθbad_op : ∀ x ∈ Icc (0 : ℝ) 1,
      kimuraBackwardOp (fun y ↦ -kimuraSelectionDrift 0 1 y) θbad x = 0 := by
    intro x _
    have hd1 : deriv θbad = fun y ↦ Real.exp y / (Real.exp 1 - 1) := funext fun y ↦ by
      have h : HasDerivAt θbad (Real.exp y / (Real.exp 1 - 1)) y := by
        simpa [θbad] using ((Real.hasDerivAt_exp y).sub_const 1).div_const (Real.exp 1 - 1)
      exact h.deriv
    have hd2 : deriv (deriv θbad) x = Real.exp x / (Real.exp 1 - 1) := by
      rw [hd1]
      have h : HasDerivAt (fun y ↦ Real.exp y / (Real.exp 1 - 1))
          (Real.exp x / (Real.exp 1 - 1)) x :=
        (Real.hasDerivAt_exp x).div_const (Real.exp 1 - 1)
      exact h.deriv
    rw [kimuraBackwardOp_apply, hd2, hd1, kimuraDiffCoeff_apply, kimuraSelectionDrift_apply]
    ring
  have hf_neg : IsKimuraWeakSolution (fun y ↦ -kimuraSelectionDrift 0 1 y)
      (Measure.dirac (1 / 2 : ℝ)) f :=
    (isKimuraWrongSignWeakSolution_iff_neg_drift _ _ _).mp hf
  have hb_eq : bInf = (Real.exp (1 / 2) - 1) / (Real.exp 1 - 1) := by
    have hlim_bad := hlim θbad hθbad_cd
    rw [hθbad_0, hθbad_1, mul_zero, zero_add, mul_one] at hlim_bad
    have h := limit_integral_eq_init_of_isKimuraWeakSolution hf_neg hθbad_cd hθbad_op hlim_bad
    rw [integral_dirac] at h
    exact h
  let E : ℝ := Real.exp (1 / 2)
  have hE_gt : 1 < E := Real.one_lt_exp_iff.mpr (by norm_num)
  have hE_pos : 0 < E := zero_lt_one.trans hE_gt
  have hE_sq : E ^ 2 = Real.exp 1 := by
    dsimp only [E]
    rw [sq, ← Real.exp_add]
    norm_num
  have hne :
      (Real.exp (1 / 2) - 1) / (Real.exp 1 - 1) ≠ Real.exp (1 / 2) / (Real.exp (1 / 2) + 1) := by
    dsimp only [E] at hE_gt hE_pos hE_sq
    rw [← hE_sq]
    intro heq
    have h1 : Real.exp (1 / 2) ^ 2 - 1 ≠ 0 := by nlinarith
    have h2 : Real.exp (1 / 2) + 1 ≠ 0 := by linarith
    rw [div_eq_div_iff h1 h2] at heq
    have hdiff : (Real.exp (1 / 2) - 1) * (Real.exp (1 / 2) + 1) =
        Real.exp (1 / 2) ^ 2 - 1 := by ring
    rw [hdiff] at heq
    nlinarith [mul_pos (sub_pos.mpr hE_gt) (show (0 : ℝ) < Real.exp (1 / 2) ^ 2 - 1 by nlinarith)]
  have hfix_val : Real.exp (1 / 2) / (Real.exp (1 / 2) + 1) =
      ∫ x, kimuraFixationProb 0 1 x ∂(Measure.dirac (1 / 2 : ℝ)) := by
    rw [integral_dirac, kimuraFixationProb_apply, kimuraFixationDenom_def]
    have hderiv_exp_neg : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-x)) x :=
      fun x ↦ ((hasDerivAt_neg x).exp).neg.congr_deriv (by ring)
    have hcont_exp_neg : Continuous (fun s : ℝ ↦ Real.exp (-s)) :=
      Real.continuous_exp.comp continuous_neg
    have hint1 : ∫ s in (0 : ℝ)..1, Real.exp (-(0 / 2) * s ^ 2 - 1 * s) = 1 - Real.exp (-1) := by
      have hfn : (fun s : ℝ ↦ Real.exp (-(0 / 2) * s ^ 2 - 1 * s)) = fun s ↦ Real.exp (-s) :=
        funext fun s ↦ by ring_nf
      rw [hfn, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_exp_neg s)
        (hcont_exp_neg.intervalIntegrable 0 1)]
      simp only [Real.exp_zero, neg_zero]
      ring
    have hint_half : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-(0 / 2) * s ^ 2 - 1 * s) =
        1 - Real.exp (-(1 / 2)) := by
      have hfn : (fun s : ℝ ↦ Real.exp (-(0 / 2) * s ^ 2 - 1 * s)) = fun s ↦ Real.exp (-s) :=
        funext fun s ↦ by ring_nf
      rw [hfn, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_exp_neg s)
        (hcont_exp_neg.intervalIntegrable 0 (1 / 2))]
      simp only [Real.exp_zero, neg_zero]
      ring
    rw [hint1, hint_half]
    have hE_inv : Real.exp (-(1 / 2)) = E⁻¹ := Real.exp_neg (1 / 2)
    have hE1_inv : Real.exp (-1) = (E ^ 2)⁻¹ := by
      rw [Real.exp_neg 1, hE_sq]
    change E / (E + 1) = (1 - Real.exp (-(1 / 2))) / (1 - Real.exp (-1))
    rw [hE_inv, hE1_inv]
    have h1 : E + 1 ≠ 0 := by linarith
    have h3 : E ^ 2 - 1 ≠ 0 := by nlinarith
    have h2 : 1 - (E ^ 2)⁻¹ ≠ 0 := by
      have hsq_gt : 1 < E ^ 2 := by nlinarith
      have hinv_lt : (E ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq_gt
      linarith
    field_simp [hE_pos.ne', h1, h2, h3]
    ring
  have hnot_weak :
      ¬ IsKimuraWeakSolution (kimuraSelectionDrift 0 1) (Measure.dirac (1 / 2 : ℝ)) f := by
    intro hweak
    have hlim_fix := hlim (kimuraFixationProb 0 1) (contDiff_kimuraFixationProb 0 1)
    rw [kimuraFixationProb_zero, kimuraFixationProb_one, mul_zero, zero_add, mul_one] at hlim_fix
    have hb_fix := limit_integral_eq_init_of_isKimuraWeakSolution hweak
      (contDiff_kimuraFixationProb 0 1)
      (fun x _ ↦ kimuraBackwardOp_kimuraFixationProb 0 1 x) hlim_fix
    rw [hb_eq, ← hfix_val] at hb_fix
    exact hne hb_fix
  exact ⟨hb_eq, hne, hfix_val, hnot_weak⟩

/-- Drift-form sharpness counterexample (under standard Lean axioms): when the drift does not
vanish at the boundary, such as one-way mutation $M = \mathrm{kimuraMutationDrift}\; 1\; 0$
($M(0) = 1 \ne 0$), the boundary measure $f_0 = \delta_0$ does NOT admit the stationary trajectory
$f(t) \equiv \delta_0$ as a weak solution. -/
theorem not_isKimuraWeakSolution_oneWay_stationaryDiracZero :
    ¬ IsKimuraWeakSolution (kimuraMutationDrift 1 0) (Measure.dirac (0 : ℝ))
      (fun _ ↦ Measure.dirac (0 : ℝ)) := by
  intro hweak
  let η : ℝ → ℝ := timeBump
  let χ : ℝ → ℝ := unitIntervalBump
  let φ : ℝ × ℝ → ℝ := fun p ↦ η p.1 * (χ p.2 * p.2)
  have hη_cd : ContDiff ℝ ∞ η := timeBump.contDiff
  have hχ_cd : ContDiff ℝ ∞ χ := unitIntervalBump.contDiff
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (hη_cd.comp contDiff_fst).mul ((hχ_cd.comp contDiff_snd).mul contDiff_snd)
  have hφ_supp : HasCompactSupport φ := by
    have hψ_supp : HasCompactSupport (fun x : ℝ ↦ χ x * x) :=
      unitIntervalBump.hasCompactSupport.mul_right
    refine HasCompactSupport.of_support_subset_isCompact
      (timeBump.hasCompactSupport.isCompact.prod hψ_supp.isCompact) fun p hp ↦ ?_
    rw [Function.mem_support] at hp
    exact ⟨subset_tsupport η fun h0 ↦ hp (by simp [φ, h0]),
      subset_tsupport (fun x : ℝ ↦ χ x * x) fun h0 ↦ hp (by simp [φ, h0])⟩
  have heq := hweak.weak_eq hφ_cd hφ_supp
  have hinit : ∫ x, φ (0, x) ∂(Measure.dirac (0 : ℝ)) = 0 := by
    rw [integral_dirac]
    simp [φ]
  have hlhs : ∫ t in Ici (0 : ℝ), ∫ x, deriv (fun s ↦ φ (s, x)) t ∂(Measure.dirac (0 : ℝ)) = 0 := by
    have hpt : ∀ t : ℝ, ∫ x, deriv (fun s ↦ φ (s, x)) t ∂(Measure.dirac (0 : ℝ)) = 0 := fun t ↦ by
      rw [integral_dirac]
      have h0 : (fun s : ℝ ↦ φ (s, 0)) = fun _ ↦ 0 := funext fun s ↦ by simp [φ]
      rw [h0]
      simp
    simp_rw [hpt, integral_zero]
  have hback : ∀ t : ℝ,
      ∫ x, kimuraBackwardOp (kimuraMutationDrift 1 0) (fun y ↦ φ (t, y)) x
        ∂(Measure.dirac (0 : ℝ)) = η t := fun t ↦ by
    rw [integral_dirac, kimuraBackwardOp_apply, kimuraDiffCoeff_zero, zero_mul, zero_add,
      kimuraMutationDrift_apply]
    have hloc : (fun y : ℝ ↦ φ (t, y)) =ᶠ[𝓝 (0 : ℝ)] fun y ↦ η t * y := by
      filter_upwards [unitIntervalBump_eventuallyEq_one ⟨le_rfl, zero_le_one⟩] with y hy
      simp [φ, χ, hy]
    have hd : deriv (fun y ↦ φ (t, y)) 0 = η t := by
      rw [hloc.deriv_eq]
      have hlin : HasDerivAt (fun y : ℝ ↦ η t * y) (η t) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (η t)
      exact hlin.deriv
    rw [hd]
    ring
  rw [hlhs, neg_zero, hinit, add_zero] at heq
  simp_rw [hback] at heq
  have hpos : 0 < ∫ t in Ici (0 : ℝ), η t := by
    have hη_int : IntegrableOn η (Ici (0 : ℝ)) :=
      (hη_cd.continuous.integrable_of_hasCompactSupport timeBump.hasCompactSupport).integrableOn
    have hsub : Icc (0 : ℝ) 1 ⊆ Ici (0 : ℝ) := fun t ht ↦ ht.1
    have hle : ∫ t in Icc (0 : ℝ) 1, η t ≤ ∫ t in Ici (0 : ℝ), η t :=
      setIntegral_mono_set hη_int (ae_of_all _ fun _ ↦ timeBump.nonneg) hsub.eventuallySubset
    have hIcc_one : ∫ t in Icc (0 : ℝ) 1, η t = 1 := by
      have hcon : ∀ t ∈ Icc (0 : ℝ) 1, η t = 1 := fun t ht ↦
        timeBump.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          exact ht.2)
      rw [setIntegral_congr_fun measurableSet_Icc hcon, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one]
    linarith
  linarith

end Witnesses

/-! ### Global Chalub–Souza well-posedness and exponential convergence -/

section WellPosedness

/-- **Chalub–Souza global well-posedness, regularity, and exponential convergence**
(F. A. Chalub and M. O. Souza, *A non-standard evolution problem arising in population genetics*,
*Commun. Math. Sci.* 7(2) (2009), 489–502).
For any selection parameters $\eta, \beta \in \mathbb{R}$ and any finite nonnegative Borel
measure $f_0$ supported on $[0, 1]$, there exists a unique global measure-valued weak solution
$f$ of the Kimura forward equation with drift $M(x) = x(1 - x)(\eta x + \beta)$ and initial datum
$f_0$ (weak* continuous at $t = 0^+$), conserving total mass and the $\theta_{\eta,\beta}$-moment,
decomposing for $t > 0$ as $f(t) = r(t, \cdot)\,dx|_{(0,1)} + a(t)\,\delta_0 + b(t)\,\delta_1$
with $r \in C^\infty((0, \infty) \times [0, 1])$ solving the classical forward PDE on
$(0, \infty) \times (0, 1)$, $a, b \in C([0, \infty)) \cap C^\infty((0, \infty))$ nonnegative and
monotone increasing, $r(t, \cdot) \to 0$ uniformly on $[0, 1]$,
$a(t) \to \int (1 - \theta_{\eta,\beta})\,df_0$, and $b(t) \to \int \theta_{\eta,\beta}\,df_0$,
all with exponential convergence on $[t_0, \infty)$ for some $t_0 > 0$. -/
theorem chalubSouza_kimura_weak_solution
    (η β : ℝ) (f₀ : Measure ℝ) (hf₀_fin : IsFiniteMeasure f₀) (hf₀_supp : f₀ (Set.Icc 0 1)ᶜ = 0) :
    ∃ (f : ℝ → Measure ℝ) (r : ℝ → ℝ → ℝ) (a b : ℝ → ℝ),
      IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ f ∧
      f 0 = f₀ ∧
      (∀ ψ : ℝ → ℝ, Continuous ψ →
        Tendsto (fun t ↦ ∫ x, ψ x ∂(f t)) (𝓝[>] 0) (𝓝 (∫ x, ψ x ∂f₀))) ∧
      (∀ t : ℝ, 0 ≤ t → f t Set.univ = f₀ Set.univ) ∧
      (∀ t : ℝ, 0 ≤ t →
        ∫ x, kimuraFixationProb η β x ∂(f t) = ∫ x, kimuraFixationProb η β x ∂f₀) ∧
      (∀ t : ℝ, 0 < t →
        f t = (Measure.restrict volume (Set.Ioo 0 1)).withDensity (fun x ↦ ENNReal.ofReal (r t x)) +
          ENNReal.ofReal (a t) • Measure.dirac 0 + ENNReal.ofReal (b t) • Measure.dirac 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r t x) ∧
      ContDiffOn ℝ ∞ (Function.uncurry r) (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv (fun s ↦ r s x) t + kimuraForwardOp (kimuraSelectionDrift η β) (r t) x = 0) ∧
      ContinuousOn a (Set.Ici 0) ∧ ContDiffOn ℝ ∞ a (Set.Ioi 0) ∧ MonotoneOn a (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ a t) ∧
      ContinuousOn b (Set.Ici 0) ∧ ContDiffOn ℝ ∞ b (Set.Ioi 0) ∧ MonotoneOn b (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ b t) ∧
      Tendsto (fun t ↦ sSup ((fun x ↦ r t x) '' Set.Icc 0 1)) atTop (𝓝 0) ∧
      Tendsto a atTop (𝓝 (∫ x, (1 - kimuraFixationProb η β x) ∂f₀)) ∧
      Tendsto b atTop (𝓝 (∫ x, kimuraFixationProb η β x ∂f₀)) ∧
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ t : ℝ, t₀ ≤ t →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, r t x ≤ C * Real.exp (-lam * t)) ∧
        |a t - ∫ x, (1 - kimuraFixationProb η β x) ∂f₀| ≤ C * Real.exp (-lam * t) ∧
        |b t - ∫ x, kimuraFixationProb η β x ∂f₀| ≤ C * Real.exp (-lam * t)) ∧
      (∀ f' : ℝ → Measure ℝ, IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ f' →
        ∀ᵐ t ∂(Measure.restrict volume (Set.Ici 0)), f' t = f t) := by
  obtain ⟨hsup, ha_lim, hb_lim, hexp⟩ :=
    KimuraDrift.kimuraWeakTrajectory_exponential_decay η β hf₀_supp
  refine ⟨KimuraDrift.kimuraWeakTrajectory η β f₀, KimuraDrift.kimuraInteriorDensity η β f₀,
    KimuraDrift.kimuraLeftAtom η β f₀, KimuraDrift.kimuraRightAtom η β f₀,
    KimuraDrift.isKimuraWeakSolution_kimuraWeakTrajectory η β hf₀_supp,
    KimuraDrift.kimuraWeakTrajectory_zero η β f₀,
    fun ψ hψ ↦ ?_,
    fun _ ht ↦ KimuraDrift.kimuraWeakTrajectory_univ η β hf₀_supp ht,
    fun _ ht ↦ KimuraDrift.integral_kimuraFixationProb_kimuraWeakTrajectory η β hf₀_supp ht,
    fun _ ht ↦ KimuraDrift.kimuraWeakTrajectory_of_pos η β f₀ ht,
    fun _ ht _ hx ↦ KimuraDrift.kimuraInteriorDensity_nonneg η β f₀ ht hx,
    KimuraDrift.contDiffOn_kimuraInteriorDensity η β f₀,
    fun _ ht _ hx ↦
      KimuraDrift.deriv_kimuraInteriorDensity_add_kimuraForwardOp_eq_zero η β f₀ ht hx,
    KimuraDrift.continuousOn_kimuraLeftAtom η β f₀,
    KimuraDrift.contDiffOn_kimuraLeftAtom η β f₀,
    KimuraDrift.monotoneOn_kimuraLeftAtom η β f₀,
    fun _ ht ↦ KimuraDrift.kimuraLeftAtom_nonneg η β f₀ ht,
    KimuraDrift.continuousOn_kimuraRightAtom η β f₀,
    KimuraDrift.contDiffOn_kimuraRightAtom η β f₀,
    KimuraDrift.monotoneOn_kimuraRightAtom η β f₀,
    fun _ ht ↦ KimuraDrift.kimuraRightAtom_nonneg η β f₀ ht,
    hsup, ha_lim, hb_lim, hexp,
    fun _ hf' ↦ KimuraDrift.ae_eq_kimuraWeakTrajectory_of_isKimuraWeakSolution η β hf₀_supp hf'⟩
  have hc := (KimuraDrift.continuousOn_integral_kimuraWeakTrajectory η β hf₀_supp hψ 0
    le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  rwa [KimuraDrift.kimuraWeakTrajectory_zero] at hc

end WellPosedness

/-! ### Specializations to probability measures and pure neutral drift -/

section Corollaries

/-- Probability-measure specialization of `chalubSouza_kimura_weak_solution`: when $f_0$ is a
Borel probability measure supported in $[0, 1]$, total mass stays equal to $1$ and the asymptotic
boundary weights satisfy $a^\infty = 1 - \int \theta_{\eta,\beta}\,df_0$ and
$b^\infty = \int \theta_{\eta,\beta}\,df_0$ with exponential convergence. -/
theorem chalubSouza_kimura_prob
    (η β : ℝ) (f₀ : Measure ℝ) [IsProbabilityMeasure f₀] (hf₀_supp : f₀ (Set.Icc 0 1)ᶜ = 0) :
    ∃ (f : ℝ → Measure ℝ) (r : ℝ → ℝ → ℝ) (a b : ℝ → ℝ),
      IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ f ∧
      f 0 = f₀ ∧
      (∀ ψ : ℝ → ℝ, Continuous ψ →
        Tendsto (fun t ↦ ∫ x, ψ x ∂(f t)) (𝓝[>] 0) (𝓝 (∫ x, ψ x ∂f₀))) ∧
      (∀ t : ℝ, 0 ≤ t → f t Set.univ = 1) ∧
      (∀ t : ℝ, 0 ≤ t →
        ∫ x, kimuraFixationProb η β x ∂(f t) = ∫ x, kimuraFixationProb η β x ∂f₀) ∧
      (∀ t : ℝ, 0 < t →
        f t = (Measure.restrict volume (Set.Ioo 0 1)).withDensity (fun x ↦ ENNReal.ofReal (r t x)) +
          ENNReal.ofReal (a t) • Measure.dirac 0 + ENNReal.ofReal (b t) • Measure.dirac 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r t x) ∧
      ContDiffOn ℝ ∞ (Function.uncurry r) (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv (fun s ↦ r s x) t + kimuraForwardOp (kimuraSelectionDrift η β) (r t) x = 0) ∧
      ContinuousOn a (Set.Ici 0) ∧ ContDiffOn ℝ ∞ a (Set.Ioi 0) ∧ MonotoneOn a (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ a t) ∧
      ContinuousOn b (Set.Ici 0) ∧ ContDiffOn ℝ ∞ b (Set.Ioi 0) ∧ MonotoneOn b (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ b t) ∧
      Tendsto (fun t ↦ sSup ((fun x ↦ r t x) '' Set.Icc 0 1)) atTop (𝓝 0) ∧
      Tendsto a atTop (𝓝 (1 - ∫ x, kimuraFixationProb η β x ∂f₀)) ∧
      Tendsto b atTop (𝓝 (∫ x, kimuraFixationProb η β x ∂f₀)) ∧
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ t : ℝ, t₀ ≤ t →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, r t x ≤ C * Real.exp (-lam * t)) ∧
        |a t - (1 - ∫ x, kimuraFixationProb η β x ∂f₀)| ≤ C * Real.exp (-lam * t) ∧
        |b t - ∫ x, kimuraFixationProb η β x ∂f₀| ≤ C * Real.exp (-lam * t)) ∧
      (∀ f' : ℝ → Measure ℝ, IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ f' →
        ∀ᵐ t ∂(Measure.restrict volume (Set.Ici 0)), f' t = f t) := by
  obtain ⟨f, r, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4, h12, h13, h14, h15, h16⟩ :=
    chalubSouza_kimura_weak_solution η β f₀ inferInstance hf₀_supp
  have hae : ∀ᵐ x ∂f₀, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact hf₀_supp
  obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_kimuraFixationProb η β).continuous.continuousOn
  have hθ_int : Integrable (kimuraFixationProb η β) f₀ :=
    Integrable.of_bound (contDiff_kimuraFixationProb η β).continuous.aestronglyMeasurable Mθ
      (hae.mono fun x hx ↦ hMθ x hx)
  have hsub_eq : ∫ x, (1 - kimuraFixationProb η β x) ∂f₀ =
      1 - ∫ x, kimuraFixationProb η β x ∂f₀ := by
    rw [integral_sub (integrable_const (1 : ℝ)) hθ_int]
    simp
  rw [hsub_eq] at h13 h15
  simp only [measure_univ] at h4
  exact ⟨f, r, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4, h12, h13, h14, h15, h16⟩

/-- Pure-drift specialization ($\eta = 0, \beta = 0$, $M \equiv 0$) of
`chalubSouza_kimura_prob`: when $f_0$ is a probability measure supported in $[0, 1]$, the unique
weak solution conserves the expectation $\int x\,df_t(x) = \int x\,df_0(x)$ and converges
exponentially to $(1 - \int x\,df_0)\,\delta_0 + (\int x\,df_0)\,\delta_1$. -/
theorem chalubSouza_kimura_pureDrift
    (f₀ : Measure ℝ) [IsProbabilityMeasure f₀] (hf₀_supp : f₀ (Set.Icc 0 1)ᶜ = 0) :
    ∃ (f : ℝ → Measure ℝ) (r : ℝ → ℝ → ℝ) (a b : ℝ → ℝ),
      IsKimuraWeakSolution (fun _ ↦ 0) f₀ f ∧
      f 0 = f₀ ∧
      (∀ ψ : ℝ → ℝ, Continuous ψ →
        Tendsto (fun t ↦ ∫ x, ψ x ∂(f t)) (𝓝[>] 0) (𝓝 (∫ x, ψ x ∂f₀))) ∧
      (∀ t : ℝ, 0 ≤ t → f t Set.univ = 1) ∧
      (∀ t : ℝ, 0 ≤ t → ∫ x, x ∂(f t) = ∫ x, x ∂f₀) ∧
      (∀ t : ℝ, 0 < t →
        f t = (Measure.restrict volume (Set.Ioo 0 1)).withDensity (fun x ↦ ENNReal.ofReal (r t x)) +
          ENNReal.ofReal (a t) • Measure.dirac 0 + ENNReal.ofReal (b t) • Measure.dirac 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r t x) ∧
      ContDiffOn ℝ ∞ (Function.uncurry r) (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv (fun s ↦ r s x) t + kimuraForwardOp (fun _ ↦ 0) (r t) x = 0) ∧
      ContinuousOn a (Set.Ici 0) ∧ ContDiffOn ℝ ∞ a (Set.Ioi 0) ∧ MonotoneOn a (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ a t) ∧
      ContinuousOn b (Set.Ici 0) ∧ ContDiffOn ℝ ∞ b (Set.Ioi 0) ∧ MonotoneOn b (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ b t) ∧
      Tendsto (fun t ↦ sSup ((fun x ↦ r t x) '' Set.Icc 0 1)) atTop (𝓝 0) ∧
      Tendsto a atTop (𝓝 (1 - ∫ x, x ∂f₀)) ∧
      Tendsto b atTop (𝓝 (∫ x, x ∂f₀)) ∧
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ t : ℝ, t₀ ≤ t →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, r t x ≤ C * Real.exp (-lam * t)) ∧
        |a t - (1 - ∫ x, x ∂f₀)| ≤ C * Real.exp (-lam * t) ∧
        |b t - ∫ x, x ∂f₀| ≤ C * Real.exp (-lam * t)) ∧
      (∀ f' : ℝ → Measure ℝ, IsKimuraWeakSolution (fun _ ↦ 0) f₀ f' →
        ∀ᵐ t ∂(Measure.restrict volume (Set.Ici 0)), f' t = f t) := by
  have hM : kimuraSelectionDrift 0 0 = fun _ ↦ 0 := funext kimuraSelectionDrift_zero
  simpa only [hM, kimuraFixationProb_pureDrift] using chalubSouza_kimura_prob 0 0 f₀ hf₀_supp

/-- Joint inhabitation witness showing that the hypotheses of
`not_isKimuraWeakSolution_wrongSign_conservation` are non-vacuous: the Chalub–Souza solution for
$(\eta, \beta) = (0, -1)$ and $f_0 = \delta_{1/2}$ is a wrong-sign weak solution for
`kimuraSelectionDrift 0 1` whose test integrals converge to
$a^\infty \psi(0) + b^\infty \psi(1)$. -/
theorem exists_isKimuraWrongSignWeakSolution_dirac_mid :
    ∃ (f : ℝ → Measure ℝ) (aInf bInf : ℝ),
      IsKimuraWrongSignWeakSolution (kimuraSelectionDrift 0 1) (Measure.dirac (1 / 2 : ℝ)) f ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
        Tendsto (fun t ↦ ∫ x, ψ x ∂(f t)) atTop (𝓝 (aInf * ψ 0 + bInf * ψ 1))) := by
  have hsupp : Measure.dirac (1 / 2 : ℝ) (Icc 0 1)ᶜ = 0 := by
    simp [Measure.dirac_apply' _ measurableSet_Icc.compl]
    norm_num
  obtain ⟨f, r, a, b, hweak, _, _, _, _, hdecomp, hr_nn, hr_cd, _,
    _, _, _, ha_nn, _, _, _, hb_nn, hsup, ha_lim, hb_lim, _, _⟩ :=
    chalubSouza_kimura_prob 0 (-1) (Measure.dirac (1 / 2 : ℝ)) hsupp
  refine ⟨f, 1 - ∫ x, kimuraFixationProb 0 (-1) x ∂(Measure.dirac (1 / 2 : ℝ)),
    ∫ x, kimuraFixationProb 0 (-1) x ∂(Measure.dirac (1 / 2 : ℝ)),
    (isKimuraWrongSignWeakSolution_iff_selectionDrift_neg 0 1 _ _).mpr (by simpa using hweak),
    fun ψ hψ_cd ↦ ?_⟩
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
  let M_ψ : ℝ := max Mψ 0
  have hMψ_nn : 0 ≤ M_ψ := le_max_right _ _
  have hr_int_lim : Tendsto
      (fun t ↦ ∫ x, ψ x ∂((Measure.restrict volume (Set.Ioo 0 1)).withDensity
        (fun y ↦ ENNReal.ofReal (r t y))))
      atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    let δ : ℝ := ε / (M_ψ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hsup δ hδ
    refine ⟨max T 1, fun t ht ↦ ?_⟩
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right T 1) ht)
    have htT : T ≤ t := le_trans (le_max_left T 1) ht
    have hr_cont : ContinuousOn (r t) (Icc 0 1) :=
      hr_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht0, hx⟩
    have hdist_r : sSup ((fun x ↦ r t x) '' Icc 0 1) < δ := by
      have hsub := hT t htT
      rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hsub
      · exact hsub
      · exact (hr_nn t ht0 0 ⟨le_rfl, zero_le_one⟩).trans
          (le_csSup (isCompact_Icc.image_of_continuousOn hr_cont).bddAbove
            ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    have hr_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (r t y)) (volume.restrict (Ioo 0 1)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        (hr_cont.mono Ioo_subset_Icc_self)).aemeasurable measurableSet_Ioo
    rw [integral_withDensity_eq_integral_toReal_smul₀ hr_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt : ∀ᵐ x ∂(volume.restrict (Ioo 0 1)),
        ‖(ENNReal.ofReal (r t x)).toReal • ψ x‖ ≤ sSup ((fun y ↦ r t y) '' Icc 0 1) * M_ψ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
      have hr_x_nn : 0 ≤ r t x := hr_nn t ht0 x hxIcc
      rw [ENNReal.toReal_ofReal hr_x_nn, smul_eq_mul, norm_mul, Real.norm_of_nonneg hr_x_nn]
      have hle_sup : r t x ≤ sSup ((fun y ↦ r t y) '' Icc 0 1) :=
        le_csSup (isCompact_Icc.image_of_continuousOn hr_cont).bddAbove ⟨x, hxIcc, rfl⟩
      exact mul_le_mul hle_sup ((hMψ x hxIcc).trans (le_max_left _ _)) (norm_nonneg _)
        (le_trans hr_x_nn hle_sup)
    have hnorm : ‖∫ x in Ioo (0 : ℝ) 1, (ENNReal.ofReal (r t x)).toReal • ψ x‖ ≤
        sSup ((fun y ↦ r t y) '' Icc 0 1) * M_ψ := by
      have hfin_Ioo : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      have hint : Integrable (fun x ↦ (ENNReal.ofReal (r t x)).toReal • ψ x)
          (volume.restrict (Ioo 0 1)) := by
        refine Integrable.of_bound ?_ (sSup ((fun y ↦ r t y) '' Icc 0 1) * M_ψ) hpt
        have hr_meas' : AEStronglyMeasurable (fun x ↦ (ENNReal.ofReal (r t x)).toReal)
            (volume.restrict (Ioo 0 1)) :=
          hr_meas.ennreal_toReal.aestronglyMeasurable
        exact hr_meas'.smul hψ_cd.continuous.aestronglyMeasurable
      calc ‖∫ x in Ioo (0 : ℝ) 1, (ENNReal.ofReal (r t x)).toReal • ψ x‖
          ≤ ∫ x in Ioo (0 : ℝ) 1, ‖(ENNReal.ofReal (r t x)).toReal • ψ x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioo (0 : ℝ) 1, sSup ((fun y ↦ r t y) '' Icc 0 1) * M_ψ :=
            integral_mono_ae hint.norm (integrable_const _) hpt
        _ = (volume.real (Ioo (0 : ℝ) 1)) * (sSup ((fun y ↦ r t y) '' Icc 0 1) * M_ψ) := by
            simp [Measure.real]
        _ = sSup ((fun y ↦ r t y) '' Icc 0 1) * M_ψ := by
            simp [Measure.real, Real.volume_Ioo]
    rw [Real.dist_eq, sub_zero]
    calc ‖∫ x in Ioo (0 : ℝ) 1, (ENNReal.ofReal (r t x)).toReal • ψ x‖
        ≤ sSup ((fun y ↦ r t y) '' Icc 0 1) * M_ψ := hnorm
      _ ≤ δ * M_ψ := mul_le_mul_of_nonneg_right hdist_r.le hMψ_nn
      _ < δ * (M_ψ + 1) := mul_lt_mul_of_pos_left (lt_add_one M_ψ) hδ
      _ = ε := by
          dsimp only [δ]
          exact div_mul_cancel₀ ε (by positivity)
  have hsum_lim : Tendsto
      (fun t ↦ (∫ x, ψ x ∂((Measure.restrict volume (Set.Ioo 0 1)).withDensity
        (fun y ↦ ENNReal.ofReal (r t y)))) + a t * ψ 0 + b t * ψ 1)
      atTop
      (𝓝 ((0 + (1 - ∫ x, kimuraFixationProb 0 (-1) x ∂(Measure.dirac (1 / 2 : ℝ))) * ψ 0) +
        (∫ x, kimuraFixationProb 0 (-1) x ∂(Measure.dirac (1 / 2 : ℝ))) * ψ 1)) :=
    (hr_int_lim.add (ha_lim.mul_const (ψ 0))).add (hb_lim.mul_const (ψ 1))
  rw [zero_add] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [hdecomp t ht]
  have hfin_r : IsFiniteMeasure
      ((Measure.restrict volume (Set.Ioo 0 1)).withDensity (fun y ↦ ENNReal.ofReal (r t y))) := by
    refine ⟨?_⟩
    have hr_cont : ContinuousOn (r t) (Icc 0 1) :=
      hr_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩
    obtain ⟨Cr, hCr⟩ := isCompact_Icc.exists_bound_of_continuousOn hr_cont
    have hle : ∀ x ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (r t x) ≤ ENNReal.ofReal (max Cr 0) :=
      fun x hx ↦ ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans ((hCr x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)))
    calc ((Measure.restrict volume (Set.Ioo 0 1)).withDensity
            (fun y ↦ ENNReal.ofReal (r t y))) Set.univ
        = ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (r t y) := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (max Cr 0) :=
          setLIntegral_mono' measurableSet_Ioo hle
      _ < ⊤ := by
          rw [setLIntegral_const, Real.volume_Ioo]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have ha_fin : IsFiniteMeasure (ENNReal.ofReal (a t) • Measure.dirac (0 : ℝ)) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hb_fin : IsFiniteMeasure (ENNReal.ofReal (b t) • Measure.dirac (1 : ℝ)) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hi_r : Integrable ψ
      ((Measure.restrict volume (Set.Ioo 0 1)).withDensity (fun y ↦ ENNReal.ofReal (r t y))) := by
    have hae : ∀ᵐ x ∂((Measure.restrict volume (Set.Ioo 0 1)).withDensity
        (fun y ↦ ENNReal.ofReal (r t y))), x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      change ((Measure.restrict volume (Set.Ioo 0 1)).withDensity
        (fun y ↦ ENNReal.ofReal (r t y))) (Icc 0 1)ᶜ = 0
      refine withDensity_absolutelyContinuous _ _ ?_
      rw [Measure.restrict_apply measurableSet_Icc.compl, Set.inter_comm, ← Set.sdiff_eq,
        Set.sdiff_eq_empty.mpr Ioo_subset_Icc_self, measure_empty]
    exact Integrable.of_bound hψ_cd.continuous.aestronglyMeasurable M_ψ
      (hae.mono fun x hx ↦ (hMψ x hx).trans (le_max_left _ _))
  have hi_a : Integrable ψ (ENNReal.ofReal (a t) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi_b : Integrable ψ (ENNReal.ofReal (b t) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (hi_r.add_measure hi_a) hi_b,
    integral_add_measure hi_r hi_a,
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (ha_nn t ht.le), ENNReal.toReal_ofReal (hb_nn t ht.le),
    smul_eq_mul, smul_eq_mul]

end Corollaries

end TauCeti.PDE
