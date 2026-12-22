module

public import PaperLib.Dynamics.DistributedDelay.BieleckiWellPosedness
public import PaperLib.Dynamics.DistributedDelay.ErlangChain
public import PaperLib.Dynamics.DistributedDelay.MeasureLinear

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Constant-Delay Equivalence, Joint Continuity, and Measure Specializations

This module connects the measure-distributed linear delay equation (`Dynamics.IsMeasureDelaySol`)
to constant-delay equations (`Dynamics.IsConstantDelaySol`), finite discrete multi-delay sums of
Dirac masses, and absolutely continuous kernel measures (`Dynamics.IsTimeDelayKernel`). It further
develops the canonical solution API for `Dynamics.constantDelaySol`, explicit closed forms at
zero delay or locally constant initial history, and joint continuity of `constantDelaySol` in
`(δ, t) ∈ [0, ∞) × ℝ` via a weighted Bielecki estimate.

## Main declarations

* `Dynamics.isMeasureDelaySol_dirac_iff`, `Dynamics.existsUnique_isConstantDelaySol`,
  `Dynamics.isConstantDelaySol_constantDelaySol`, `Dynamics.eq_constantDelaySol`,
  `Dynamics.constantDelaySol_eq_measureDelaySol_dirac`: Dirac reduction and canonical solution API
  for constant-delay equations.
* `Dynamics.norm_constantDelaySol_le`, `Dynamics.constantDelaySol_zero_history`,
  `Dynamics.constantDelaySol_add`, `Dynamics.constantDelaySol_smul`,
  `Dynamics.constantDelaySol_neg`, `Dynamics.constantDelaySol_sub`,
  `Dynamics.constantDelaySol_zero_delay`, `Dynamics.constantDelaySol_const_initial`: growth bound,
  linearity, and explicit short-horizon / zero-delay formulas.
* `Dynamics.continuous_constantDelaySol_uncurry`, `Dynamics.continuous_constantDelaySol_delay`,
  `Dynamics.continuous_constantDelaySol_max_delay`,
  `Dynamics.aestronglyMeasurable_constantDelaySol_delay`: joint continuity in `(δ, t)` and
  measurability in the delay parameter.
* `Dynamics.isMeasureDelaySol_finset_sum_dirac_iff`,
  `Dynamics.existsUnique_isMeasureDelaySol_finset_sum_dirac`: discrete multi-delay equivalence and
  well-posedness.
* `Dynamics.isTimeDelayKernel_measure_isProbabilityMeasure`,
  `Dynamics.isTimeDelayKernel_measure_Iio_eq_zero`, `Dynamics.integral_distributedMemory_eq`:
  measure-theoretic embedding of `IsTimeDelayKernel` densities.

## References

* Philip Doldo, Jamol Pender, *A Note on the Interpretation of Distributed Delay Equations*,
  arXiv:2106.11413 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Dynamics

private lemma dirac_Iio_eq_zero {δ : ℝ} (hδ : 0 ≤ δ) : Measure.dirac δ (Set.Iio 0) = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem (not_lt.mpr hδ)]

private lemma dirac_Ioi_self_eq_zero (δ : ℝ) : Measure.dirac δ (Set.Ioi δ) = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem (not_lt.mpr le_rfl)]

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ τ : ℝ ∂μ, 0 ≤ τ := by
  rw [ae_iff]
  simpa only [not_le, Set.Iio_def] using hμ

/-! ### Dirac and constant-delay equivalences and linearity -/

section ConstantDelay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When the history vanishes identically, the canonical constant-delay solution is identically
zero. -/
@[simp]
theorem constantDelaySol_zero_history (α δ : ℝ) :
    constantDelaySol α δ (0 : ℝ → E) = 0 := by
  rw [constantDelaySol_def, measureDelaySol_def]
  split_ifs with h
  · exact (h.choose_spec.2 0 (isMeasureDelaySol_zero α (Measure.dirac δ))).symm
  · rfl

/-- Alias equating `constantDelaySol α δ φ` with `measureDelaySol α (Measure.dirac δ) φ`. -/
theorem constantDelaySol_eq_measureDelaySol_dirac (α δ : ℝ) (φ : ℝ → E) :
    constantDelaySol α δ φ = measureDelaySol α (Measure.dirac δ) φ :=
  constantDelaySol_def α δ φ

variable [CompleteSpace E]

/-- A trajectory solves the measure-distributed linear delay equation against `Measure.dirac δ`
if and only if it solves the constant-delay equation with lag `δ`. -/
theorem isMeasureDelaySol_dirac_iff {α δ : ℝ} {φ v : ℝ → E} :
    IsMeasureDelaySol α (Measure.dirac δ) φ v ↔ IsConstantDelaySol α δ φ v := by
  rw [isMeasureDelaySol_iff, isConstantDelaySol_iff]
  constructor
  · rintro ⟨hv_cont, hv_hist, _, hv_deriv⟩
    refine ⟨hv_cont, hv_hist, fun t ht ↦ ?_⟩
    have h := hv_deriv t ht
    rw [integral_dirac] at h
    exact h
  · rintro ⟨hv_cont, hv_hist, hv_deriv⟩
    refine ⟨hv_cont, hv_hist, fun t _ ↦ integrable_dirac (by simp), fun t ht ↦ ?_⟩
    rw [integral_dirac]
    exact hv_deriv t ht

/-- Global existence and uniqueness for the constant-delay linear differential equation
$v'(t) = \alpha \cdot v(t - \delta)$ with nonnegative delay $\delta \ge 0$ and continuous initial
history $\phi$ on $(-\infty, 0]$. -/
theorem existsUnique_isConstantDelaySol {α δ : ℝ} (hδ : 0 ≤ δ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) :
    ∃! v : ℝ → E, IsConstantDelaySol α δ φ v := by
  obtain ⟨v, hv_sol, hv_uniq⟩ := existsUnique_isMeasureDelaySol_of_bddSupport (α := α)
    (dirac_Iio_eq_zero hδ) ⟨δ, hδ, dirac_Ioi_self_eq_zero δ⟩ hφ_cont
  exact ⟨v, isMeasureDelaySol_dirac_iff.mp hv_sol,
    fun w hw ↦ hv_uniq w (isMeasureDelaySol_dirac_iff.mpr hw)⟩

/-- For $\delta \ge 0$ and continuous history $\phi$ on $(-\infty, 0]$, `constantDelaySol α δ φ`
solves `IsConstantDelaySol α δ φ`. -/
theorem isConstantDelaySol_constantDelaySol {α δ : ℝ} (hδ : 0 ≤ δ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) :
    IsConstantDelaySol α δ φ (constantDelaySol α δ φ) := by
  rw [constantDelaySol_def, ← isMeasureDelaySol_dirac_iff]
  exact isMeasureDelaySol_measureDelaySol_of_bddSupport
    (dirac_Iio_eq_zero hδ) ⟨δ, hδ, dirac_Ioi_self_eq_zero δ⟩ hφ_cont

/-- Uniqueness characterization of `Dynamics.constantDelaySol`: for $\delta \ge 0$ and
continuous history $\phi$ on $(-\infty, 0]$, every constant-delay solution equals
`constantDelaySol α δ φ`. -/
theorem eq_constantDelaySol {α δ : ℝ} (hδ : 0 ≤ δ) {φ v : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hv : IsConstantDelaySol α δ φ v) :
    v = constantDelaySol α δ φ := by
  rw [constantDelaySol_def]
  exact eq_measureDelaySol
    (existsUnique_isMeasureDelaySol_of_bddSupport (dirac_Iio_eq_zero hδ)
      ⟨δ, hδ, dirac_Ioi_self_eq_zero δ⟩ hφ_cont)
    (isMeasureDelaySol_dirac_iff.mpr hv)

/-- Delay-uniform exponential growth bound for constant-delay linear solutions: if $\delta \ge 0$
and $\|\phi(s)\| \le C$ for all $s \le 0$ ($C \ge 0$), then
$\|v_\delta(t)\| \le C \mathrm{e}^{|\alpha| t}$ for all $t \ge 0$. -/
theorem norm_constantDelaySol_le {α δ : ℝ} (hδ : 0 ≤ δ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s ≤ 0, ‖φ s‖ ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    ‖constantDelaySol α δ φ t‖ ≤ C * Real.exp (|α| * t) := by
  rw [constantDelaySol_def]
  exact norm_measureDelaySol_le (dirac_Iio_eq_zero hδ) hφ_cont hC0 hC ht

/-- Additivity of `constantDelaySol` in the initial history for $\delta \ge 0$. -/
theorem constantDelaySol_add {α δ : ℝ} (hδ : 0 ≤ δ) {φ₁ φ₂ : ℝ → E}
    (hφ₁ : ContinuousOn φ₁ (Set.Iic 0)) (hφ₂ : ContinuousOn φ₂ (Set.Iic 0)) :
    constantDelaySol α δ (φ₁ + φ₂) = constantDelaySol α δ φ₁ + constantDelaySol α δ φ₂ :=
  (eq_constantDelaySol hδ (hφ₁.add hφ₂)
    ((isConstantDelaySol_constantDelaySol hδ hφ₁).add
      (isConstantDelaySol_constantDelaySol hδ hφ₂))).symm

/-- Real homogeneity of `constantDelaySol` in the initial history for $\delta \ge 0$. -/
theorem constantDelaySol_smul {α δ : ℝ} (hδ : 0 ≤ δ) (c : ℝ) {φ : ℝ → E}
    (hφ : ContinuousOn φ (Set.Iic 0)) :
    constantDelaySol α δ (c • φ) = c • constantDelaySol α δ φ :=
  (eq_constantDelaySol hδ (hφ.const_smul c)
    ((isConstantDelaySol_constantDelaySol hδ hφ).smul c)).symm

/-- Negation of `constantDelaySol` in the initial history for $\delta \ge 0$. -/
theorem constantDelaySol_neg {α δ : ℝ} (hδ : 0 ≤ δ) {φ : ℝ → E}
    (hφ : ContinuousOn φ (Set.Iic 0)) :
    constantDelaySol α δ (-φ) = -constantDelaySol α δ φ :=
  (eq_constantDelaySol hδ hφ.neg
    (isConstantDelaySol_constantDelaySol hδ hφ).neg).symm

/-- Subtraction linearity of `constantDelaySol` in the initial history for $\delta \ge 0$. -/
theorem constantDelaySol_sub {α δ : ℝ} (hδ : 0 ≤ δ) {φ₁ φ₂ : ℝ → E}
    (hφ₁ : ContinuousOn φ₁ (Set.Iic 0)) (hφ₂ : ContinuousOn φ₂ (Set.Iic 0)) :
    constantDelaySol α δ (φ₁ - φ₂) = constantDelaySol α δ φ₁ - constantDelaySol α δ φ₂ :=
  (eq_constantDelaySol hδ (hφ₁.sub hφ₂)
    ((isConstantDelaySol_constantDelaySol hδ hφ₁).sub
      (isConstantDelaySol_constantDelaySol hδ hφ₂))).symm

/-- At zero delay $\delta = 0$, the canonical solution satisfies
$v_0(t) = \mathrm{e}^{\alpha t} \phi(0)$ for all $t \ge 0$. -/
theorem constantDelaySol_zero_delay (α : ℝ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {t : ℝ} (ht : 0 ≤ t) :
    constantDelaySol α 0 φ t = Real.exp (α * t) • φ 0 := by
  let w : ℝ → E := fun r ↦ if r ≤ 0 then φ r else Real.exp (α * r) • φ 0
  have hw_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), w s = Real.exp (α * s) • φ 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp [w]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs_pos)
  have hw_cont : Continuous w := by
    have h1 : Continuous (fun r : ℝ ↦ φ (min r 0)) :=
      hφ_cont.comp_continuous (continuous_id'.min continuous_const) fun r ↦ min_le_right r 0
    have h2 : Continuous (fun r : ℝ ↦ Real.exp (α * r) • φ 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id')).smul continuous_const
    have hif : Continuous (fun r : ℝ ↦ if r ≤ 0 then φ (min r 0) else Real.exp (α * r) • φ 0) :=
      Continuous.if_le h1 h2 continuous_id' continuous_const fun r hr ↦ by subst hr; simp
    refine hif.congr fun r ↦ ?_
    dsimp only [w]
    split_ifs with hr
    · rw [min_eq_left hr]
    · rfl
  have hw_sol : IsConstantDelaySol α 0 φ w := by
    refine (isConstantDelaySol_iff _ _ _ _).mpr ⟨hw_cont, ?_, ?_⟩
    · exact fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h
    · intro s hs
      have hderiv_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (α * r)) (Real.exp (α * s) * α) s := by
        simpa using ((hasDerivAt_id' s).const_mul α).exp
      have hderiv_smul : HasDerivAt (fun r : ℝ ↦ Real.exp (α * r) • φ 0)
          (α • (Real.exp (α * s) • φ 0)) s := by
        simpa [mul_comm, smul_smul] using hderiv_exp.smul_const (φ 0)
      have hval : w (s - 0) = Real.exp (α * s) • φ 0 := by
        rw [sub_zero]; exact hw_nonneg s hs
      rw [hval]
      exact hderiv_smul.hasDerivWithinAt.congr hw_nonneg (hw_nonneg s hs)
  rw [← eq_constantDelaySol le_rfl hφ_cont hw_sol]
  exact hw_nonneg t ht

/-- On the initial delay interval $0 \le t \le \delta$, if $\phi$ takes the constant value $c$ on
$[-\delta, 0]$, then $v_\delta(t) = (1 + \alpha t) c$. -/
theorem constantDelaySol_const_initial {α δ : ℝ} (hδ : 0 ≤ δ) {c : E} {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hconst : ∀ s ∈ Set.Icc (-δ) 0, φ s = c)
    {t : ℝ} (ht0 : 0 ≤ t) (htδ : t ≤ δ) :
    constantDelaySol α δ φ t = (1 + α * t) • c := by
  have hv : IsConstantDelaySol α δ φ (constantDelaySol α δ φ) :=
    isConstantDelaySol_constantDelaySol hδ hφ_cont
  rw [hv.eq_integral ht0, hconst 0 ⟨neg_nonpos.mpr hδ, le_rfl⟩]
  have hint : ∫ s in (0 : ℝ)..t, constantDelaySol α δ φ (s - δ) = ∫ _ in (0 : ℝ)..t, c := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht0] at hs
    have hsδ : s - δ ≤ 0 := sub_nonpos.mpr (hs.2.trans htδ)
    rw [hv.eq_history hsδ]
    exact hconst (s - δ) ⟨by linarith [hs.1], hsδ⟩
  rw [hint, intervalIntegral.integral_const, sub_zero, smul_smul, add_smul, one_smul]

end ConstantDelay

/-! ### Joint continuity in `(δ, t)` and measurability in `δ` -/

section JointContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma integral_exp_mul_zero_to {γ t : ℝ} (hγ : 0 < γ) :
    ∫ s in (0 : ℝ)..t, Real.exp (γ * s) = (Real.exp (γ * t) - 1) / γ := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (γ * x) / γ) (Real.exp (γ * s)) s :=
    fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ γ * x) γ s := by
        simpa using (hasDerivAt_id' s).const_mul γ
      exact (h1.exp.div_const γ).congr_deriv (by field_simp [hγ.ne'])
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.exp (γ * x)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint]
  simp only [mul_zero, Real.exp_zero]; ring

private lemma bielecki_diff_le (α : ℝ) {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0))
    {δ δ₀ T : ℝ} (hδ : 0 ≤ δ) (hδ₀ : 0 ≤ δ₀) (hT : 0 ≤ T) :
    ∀ t ≤ T,
      ‖constantDelaySol α δ φ t - constantDelaySol α δ₀ φ t‖ ≤
        Real.exp ((2 * |α| + 1) * T) *
          (2 * |α| *
            ∫ s in (0 : ℝ)..T,
              ‖constantDelaySol α δ₀ φ (s - δ) - constantDelaySol α δ₀ φ (s - δ₀)‖) := by
  set γ : ℝ := 2 * |α| + 1
  have hγ : 0 < γ := by positivity
  let v : ℝ → E := constantDelaySol α δ φ
  let v₀ : ℝ → E := constantDelaySol α δ₀ φ
  have hv : IsConstantDelaySol α δ φ v := isConstantDelaySol_constantDelaySol hδ hφ_cont
  have hv₀ : IsConstantDelaySol α δ₀ φ v₀ := isConstantDelaySol_constantDelaySol hδ₀ hφ_cont
  let z : C(Set.Icc (0 : ℝ) T, E) :=
    ⟨fun s ↦ Real.exp (-γ * (s : ℝ)) • v s,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).smul
        (hv.continuous.comp continuous_subtypeVal)⟩
  let z₀ : C(Set.Icc (0 : ℝ) T, E) :=
    ⟨fun s ↦ Real.exp (-γ * (s : ℝ)) • v₀ s,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).smul
        (hv₀.continuous.comp continuous_subtypeVal)⟩
  let I₀ : ℝ := ∫ s in (0 : ℝ)..T, ‖v₀ (s - δ) - v₀ (s - δ₀)‖
  have hI₀_nonneg : 0 ≤ I₀ :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
  have hint_diff : IntervalIntegrable (fun s : ℝ ↦ ‖v₀ (s - δ) - v₀ (s - δ₀)‖) volume 0 T :=
    (((hv₀.continuous.comp (continuous_id'.sub continuous_const)).sub
      (hv₀.continuous.comp (continuous_id'.sub continuous_const))).norm).intervalIntegrable 0 T
  have hz_pt : ∀ t : Set.Icc (0 : ℝ) T, ‖(z - z₀) t‖ ≤ (1 / 2) * ‖z - z₀‖ + |α| * I₀ := by
    intro t
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ v (s - δ)) volume 0 (t : ℝ) :=
      (hv.continuous.comp (continuous_id'.sub continuous_const)).intervalIntegrable 0 (t : ℝ)
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ v₀ (s - δ)) volume 0 (t : ℝ) :=
      (hv₀.continuous.comp (continuous_id'.sub continuous_const)).intervalIntegrable 0 (t : ℝ)
    have hint3 : IntervalIntegrable (fun s : ℝ ↦ v₀ (s - δ₀)) volume 0 (t : ℝ) :=
      (hv₀.continuous.comp (continuous_id'.sub continuous_const)).intervalIntegrable 0 (t : ℝ)
    have hvol : v (t : ℝ) - v₀ (t : ℝ) =
        α • ((∫ s in (0 : ℝ)..(t : ℝ), (v (s - δ) - v₀ (s - δ))) +
          (∫ s in (0 : ℝ)..(t : ℝ), (v₀ (s - δ) - v₀ (s - δ₀)))) := by
      rw [hv.eq_integral t.property.1, hv₀.eq_integral t.property.1, add_sub_add_left_eq_sub, ←
          smul_sub,
        ← intervalIntegral.integral_sub hint1 hint3,
        ← intervalIntegral.integral_add (hint1.sub hint2) (hint2.sub hint3)]
      congr 2
      ext s
      exact (sub_add_sub_cancel _ _ _).symm
    have hdiff_z : (z - z₀) t = Real.exp (-γ * (t : ℝ)) • (v (t : ℝ) - v₀ (t : ℝ)) := by
      change Real.exp (-γ * (t : ℝ)) • v t - Real.exp (-γ * (t : ℝ)) • v₀ t = _
      rw [← smul_sub]
    rw [hdiff_z, hvol, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have h1_bound : ‖∫ s in (0 : ℝ)..(t : ℝ), (v (s - δ) - v₀ (s - δ))‖ ≤
        ‖z - z₀‖ * ((Real.exp (γ * (t : ℝ)) - 1) / γ) := by
      have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) (t : ℝ),
          ‖v (s - δ) - v₀ (s - δ)‖ ≤ ‖z - z₀‖ * Real.exp (γ * s) := by
        intro s hs
        rcases le_or_gt (s - δ) 0 with hle | hgt
        · rw [hv.eq_history hle, hv₀.eq_history hle, sub_self, norm_zero]
          positivity
        · have hsδ_T : s - δ ≤ T := (sub_le_self s hδ).trans (hs.2.trans t.property.2)
          let p : Set.Icc (0 : ℝ) T := ⟨s - δ, hgt.le, hsδ_T⟩
          have heq : v (s - δ) - v₀ (s - δ) = Real.exp (γ * (s - δ)) • (z - z₀) p := by
            change v p - v₀ p = Real.exp (γ * (p : ℝ)) •
              (Real.exp (-γ * (p : ℝ)) • v p - Real.exp (-γ * (p : ℝ)) • v₀ p)
            rw [← smul_sub, smul_smul, ← Real.exp_add,
              show γ * (p : ℝ) + -γ * (p : ℝ) = 0 by ring, Real.exp_zero, one_smul]
          rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm ‖z - z₀‖]
          refine mul_le_mul (Real.exp_le_exp.mpr ?_) ((z - z₀).norm_coe_le_norm p)
            (norm_nonneg _) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (sub_le_self s hδ) hγ.le
      have hint_exp : IntervalIntegrable (fun s : ℝ ↦ ‖z - z₀‖ * Real.exp (γ * s))
          volume 0 (t : ℝ) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).const_mul
          ‖z - z₀‖).intervalIntegrable 0 (t : ℝ)
      have hle := intervalIntegral.norm_integral_le_of_norm_le t.property.1
        (Filter.Eventually.of_forall hpt) hint_exp
      rwa [intervalIntegral.integral_const_mul, integral_exp_mul_zero_to hγ] at hle
    have h2_bound : ‖∫ s in (0 : ℝ)..(t : ℝ), (v₀ (s - δ) - v₀ (s - δ₀))‖ ≤ I₀ := by
      have hle1 : ‖∫ s in (0 : ℝ)..(t : ℝ), (v₀ (s - δ) - v₀ (s - δ₀))‖ ≤
          ∫ s in (0 : ℝ)..(t : ℝ), ‖v₀ (s - δ) - v₀ (s - δ₀)‖ :=
        intervalIntegral.norm_integral_le_integral_norm t.property.1
      have hle2 : ∫ s in (0 : ℝ)..(t : ℝ), ‖v₀ (s - δ) - v₀ (s - δ₀)‖ ≤ I₀ :=
        intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_diff
      exact hle1.trans hle2
    have htri : ‖(∫ s in (0 : ℝ)..(t : ℝ), (v (s - δ) - v₀ (s - δ))) +
        (∫ s in (0 : ℝ)..(t : ℝ), (v₀ (s - δ) - v₀ (s - δ₀)))‖ ≤
        ‖z - z₀‖ * ((Real.exp (γ * (t : ℝ)) - 1) / γ) + I₀ :=
      (norm_add_le _ _).trans (add_le_add h1_bound h2_bound)
    have hexp_le1 : Real.exp (-γ * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) t.property.1)
    have h1_part : Real.exp (-γ * (t : ℝ)) * |α| *
        (‖z - z₀‖ * ((Real.exp (γ * (t : ℝ)) - 1) / γ)) ≤ (1 / 2) * ‖z - z₀‖ := by
      have hexp_mul : Real.exp (-γ * (t : ℝ)) * (Real.exp (γ * (t : ℝ)) - 1) =
          1 - Real.exp (-γ * (t : ℝ)) := by
        rw [mul_sub, ← Real.exp_add, mul_one, show -γ * (t : ℝ) + γ * (t : ℝ) = 0 by ring,
          Real.exp_zero]
      rw [show Real.exp (-γ * (t : ℝ)) * |α| *
          (‖z - z₀‖ * ((Real.exp (γ * (t : ℝ)) - 1) / γ)) =
          (|α| / γ) * (1 - Real.exp (-γ * (t : ℝ))) * ‖z - z₀‖ by rw [← hexp_mul]; ring]
      have hcoeff : |α| / γ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hγ zero_lt_two]
        change |α| * 2 ≤ 1 * (2 * |α| + 1)
        linarith
      have h1exp0 : 0 ≤ 1 - Real.exp (-γ * (t : ℝ)) := sub_nonneg.mpr hexp_le1
      have h1exp1 : 1 - Real.exp (-γ * (t : ℝ)) ≤ 1 := by linarith [Real.exp_pos (-γ * (t : ℝ))]
      calc
        |α| / γ * (1 - Real.exp (-γ * (t : ℝ))) * ‖z - z₀‖
          ≤ (1 / 2) * 1 * ‖z - z₀‖ := by gcongr
        _ = (1 / 2) * ‖z - z₀‖ := by ring
    have h2_part : Real.exp (-γ * (t : ℝ)) * |α| * I₀ ≤ |α| * I₀ := by
      calc
        Real.exp (-γ * (t : ℝ)) * |α| * I₀
          = Real.exp (-γ * (t : ℝ)) * (|α| * I₀) := by ring
        _ ≤ 1 * (|α| * I₀) :=
            mul_le_mul_of_nonneg_right hexp_le1 (mul_nonneg (abs_nonneg _) hI₀_nonneg)
        _ = |α| * I₀ := one_mul _
    calc
      Real.exp (-γ * (t : ℝ)) * |α| *
          ‖(∫ s in (0 : ℝ)..(t : ℝ), (v (s - δ) - v₀ (s - δ))) +
            (∫ s in (0 : ℝ)..(t : ℝ), (v₀ (s - δ) - v₀ (s - δ₀)))‖
        ≤ Real.exp (-γ * (t : ℝ)) * |α| *
            (‖z - z₀‖ * ((Real.exp (γ * (t : ℝ)) - 1) / γ) + I₀) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = Real.exp (-γ * (t : ℝ)) * |α| * (‖z - z₀‖ * ((Real.exp (γ * (t : ℝ)) - 1) / γ)) +
            Real.exp (-γ * (t : ℝ)) * |α| * I₀ := by ring
      _ ≤ (1 / 2) * ‖z - z₀‖ + |α| * I₀ := add_le_add h1_part h2_part
  have hz_norm : ‖z - z₀‖ ≤ 2 * |α| * I₀ := by
    have hle := (ContinuousMap.norm_le _ (by positivity)).mpr hz_pt
    linarith
  intro t htT
  change ‖v t - v₀ t‖ ≤ Real.exp (γ * T) * (2 * |α| * I₀)
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [hv.eq_history ht0, hv₀.eq_history ht0, sub_self, norm_zero]
    positivity
  · let p : Set.Icc (0 : ℝ) T := ⟨t, ht0.le, htT⟩
    have heq : v t - v₀ t = Real.exp (γ * t) • (z - z₀) p := by
      change v p - v₀ p = Real.exp (γ * (p : ℝ)) •
        (Real.exp (-γ * (p : ℝ)) • v p - Real.exp (-γ * (p : ℝ)) • v₀ p)
      rw [← smul_sub, smul_smul, ← Real.exp_add,
        show γ * (p : ℝ) + -γ * (p : ℝ) = 0 by ring, Real.exp_zero, one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_le : Real.exp (γ * t) ≤ Real.exp (γ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hγ.le)
    calc
      Real.exp (γ * t) * ‖(z - z₀) p‖
        ≤ Real.exp (γ * T) * ‖z - z₀‖ :=
          mul_le_mul hexp_le ((z - z₀).norm_coe_le_norm p) (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (γ * T) * (2 * |α| * I₀) :=
          mul_le_mul_of_nonneg_left hz_norm (Real.exp_pos _).le

/-- Joint continuity of `constantDelaySol α δ φ t` in `(δ, t) ∈ [0, ∞) × ℝ` whenever $\phi$ is
continuous on $(-\infty, 0]$. -/
theorem continuous_constantDelaySol_uncurry (α : ℝ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ constantDelaySol α p.1 φ p.2) (Set.Ici 0 ×ˢ Set.univ) := by
  rintro ⟨δ₀, t₀⟩ ⟨hδ₀ : 0 ≤ δ₀, _⟩
  set D : ℝ := δ₀ + 1
  set T : ℝ := max t₀ 0 + 1
  set γ : ℝ := 2 * |α| + 1
  have hT : 0 ≤ T := by positivity
  have ht₀_lt : t₀ < T := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  let v₀ : ℝ → E := constantDelaySol α δ₀ φ
  have hv₀_cont : Continuous v₀ := (isConstantDelaySol_constantDelaySol hδ₀ hφ_cont).continuous
  have huc : UniformContinuousOn v₀ (Set.Icc (-D) T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hv₀_cont.continuousOn
  have hI_lim : Tendsto (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..T, ‖v₀ (s - δ) - v₀ (s - δ₀)‖)
      (𝓝[Set.Ici 0] δ₀) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hε' : 0 < ε / (T + 1) := div_pos hε (by positivity)
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (T + 1)) hε'
    refine ⟨min η 1, lt_min hη_pos zero_lt_one, fun δ hδ_mem hδ_dist ↦ ?_⟩
    have hδ0 : 0 ≤ δ := hδ_mem
    have hδ_D : δ ≤ D := by
      have h1 : |δ - δ₀| < 1 := (Real.dist_eq δ δ₀) ▸ hδ_dist.trans_le (min_le_right _ _)
      linarith [abs_lt.mp h1]
    have hδ₀_D : δ₀ ≤ D := by linarith
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖v₀ (s - δ) - v₀ (s - δ₀)‖ ≤ ε / (T + 1) := by
      intro s hs
      have hm1 : s - δ ∈ Set.Icc (-D) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hm2 : s - δ₀ ∈ Set.Icc (-D) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsd : dist (s - δ) (s - δ₀) < η := by
        rw [Real.dist_eq, show (s - δ) - (s - δ₀) = -(δ - δ₀) by ring, abs_neg, ← Real.dist_eq]
        exact hδ_dist.trans_le (min_le_left _ _)
      rw [← dist_eq_norm]
      exact (hη (s - δ) hm1 (s - δ₀) hm2 hsd).le
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖v₀ (s - δ) - v₀ (s - δ₀)‖ :=
      intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hint_diff : IntervalIntegrable (fun s : ℝ ↦ ‖v₀ (s - δ) - v₀ (s - δ₀)‖) volume 0 T :=
      (((hv₀_cont.comp (continuous_id'.sub continuous_const)).sub
        (hv₀_cont.comp (continuous_id'.sub continuous_const))).norm).intervalIntegrable 0 T
    have hbound : ∫ s in (0 : ℝ)..T, ‖v₀ (s - δ) - v₀ (s - δ₀)‖ ≤ T * (ε / (T + 1)) := by
      have hle := intervalIntegral.integral_mono_on hT hint_diff intervalIntegrable_const hpt
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using hle
    refine hbound.trans_lt ?_
    calc
      T * (ε / (T + 1)) = (T / (T + 1)) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right (div_lt_one (by positivity) |>.mpr (lt_add_one T)) hε
      _ = ε := one_mul ε
  let B : ℝ → ℝ := fun δ ↦
    Real.exp (γ * T) * (2 * |α| * ∫ s in (0 : ℝ)..T, ‖v₀ (s - δ) - v₀ (s - δ₀)‖)
  have hB_lim : Tendsto (fun p : ℝ × ℝ ↦ B p.1)
      (𝓝[Set.Ici 0 ×ˢ Set.univ] (δ₀, t₀)) (𝓝 0) := by
    have hB_δ : Tendsto B (𝓝[Set.Ici 0] δ₀) (𝓝 0) := by
      simpa [B] using (hI_lim.const_mul (2 * |α|)).const_mul (Real.exp (γ * T))
    rw [nhdsWithin_prod_eq]
    exact hB_δ.comp tendsto_fst
  have hv₀_lim : Tendsto (fun p : ℝ × ℝ ↦ ‖v₀ p.2 - v₀ t₀‖)
      (𝓝[Set.Ici 0 ×ˢ Set.univ] (δ₀, t₀)) (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ ‖v₀ t - v₀ t₀‖) (𝓝 t₀) (𝓝 0) := by
      simpa only [Pi.sub_apply, sub_self, norm_zero] using
        ((hv₀_cont.sub (continuous_const (y := v₀ t₀))).norm.tendsto t₀)
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact hlim.comp tendsto_snd
  have hsum_lim : Tendsto (fun p : ℝ × ℝ ↦ B p.1 + ‖v₀ p.2 - v₀ t₀‖)
      (𝓝[Set.Ici 0 ×ˢ Set.univ] (δ₀, t₀)) (𝓝 0) := by
    simpa using hB_lim.add hv₀_lim
  have hev_mem : ∀ᶠ p : ℝ × ℝ in 𝓝[Set.Ici 0 ×ˢ Set.univ] (δ₀, t₀),
      0 ≤ p.1 ∧ p.2 < T := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝[Set.Ici 0 ×ˢ Set.univ] (δ₀, t₀),
        p ∈ Set.Ici (0 : ℝ) ×ˢ Set.univ :=
      eventually_mem_nhdsWithin
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝[Set.Ici 0 ×ˢ Set.univ] (δ₀, t₀), p.2 < T := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact (tendsto_snd (f := 𝓝[Set.Ici 0] δ₀) (g := 𝓝 t₀)).eventually (Iio_mem_nhds ht₀_lt)
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1.1, hp2⟩
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hev_mem, hsum_lim.eventually (Iio_mem_nhds hε)] with p ⟨hp1, hp2⟩ hlt
  rw [dist_eq_norm]
  calc
    ‖constantDelaySol α p.1 φ p.2 - constantDelaySol α δ₀ φ t₀‖
      ≤ ‖constantDelaySol α p.1 φ p.2 - constantDelaySol α δ₀ φ p.2‖ +
          ‖constantDelaySol α δ₀ φ p.2 - constantDelaySol α δ₀ φ t₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Real.exp (γ * T) *
            (2 * |α| * ∫ s in (0 : ℝ)..T,
              ‖constantDelaySol α δ₀ φ (s - p.1) - constantDelaySol α δ₀ φ (s - δ₀)‖) +
          ‖constantDelaySol α δ₀ φ p.2 - constantDelaySol α δ₀ φ t₀‖ :=
        add_le_add (bielecki_diff_le α hφ_cont hp1 hδ₀ hT p.2 hp2.le) le_rfl
    _ < ε := hlt

/-- Continuity of `δ ↦ constantDelaySol α δ φ t` on $[0, \infty)$ for fixed evaluation time $t$
and continuous history $\phi$. -/
theorem continuous_constantDelaySol_delay (α : ℝ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (t : ℝ) :
    ContinuousOn (fun δ : ℝ ↦ constantDelaySol α δ φ t) (Set.Ici 0) :=
  (continuous_constantDelaySol_uncurry α hφ_cont).comp
    (continuous_id'.prodMk continuous_const).continuousOn fun _ hδ ↦ ⟨hδ, Set.mem_univ t⟩

/-- Global continuity of the nonnegative-clamped delay map `δ ↦ constantDelaySol α (max δ 0) φ t`
on $\mathbb{R}$. -/
theorem continuous_constantDelaySol_max_delay (α : ℝ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (t : ℝ) :
    Continuous (fun δ : ℝ ↦ constantDelaySol α (max δ 0) φ t) :=
  (continuous_constantDelaySol_delay α hφ_cont t).comp_continuous
    (continuous_id'.max continuous_const) fun δ ↦ le_max_right δ 0

/-- Strong Borel measurability of `δ ↦ constantDelaySol α δ φ t` with respect to any measure
$\mu$ on $\mathbb{R}$ vanishing on $(-\infty, 0)$. -/
theorem aestronglyMeasurable_constantDelaySol_delay (α : ℝ) {μ : Measure ℝ}
    (hμ : μ (Set.Iio 0) = 0) {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0)) (t : ℝ) :
    AEStronglyMeasurable (fun δ : ℝ ↦ constantDelaySol α δ φ t) μ := by
  refine (continuous_constantDelaySol_max_delay α hφ_cont t).aestronglyMeasurable.congr ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ] with δ hδ
  rw [max_eq_left hδ]

end JointContinuity

/-! ### Discrete multi-delay and `IsTimeDelayKernel` specializations -/

section Specializations

section FinsetDirac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Equivalence between `IsMeasureDelaySol` against a finite weighted sum of Dirac measures
$\sum_{i \in s} p_i \delta_{d_i}$ ($p_i \ge 0$) and the discrete multi-delay differential equation
$u'(t) = \sum_{i \in s} p_i (L_{\alpha, d_i} u)(t)$. -/
theorem isMeasureDelaySol_finset_sum_dirac_iff {ι : Type*} (s : Finset ι) {p d : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) {α : ℝ} {φ u : ℝ → E} :
    IsMeasureDelaySol α (∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (d i)) φ u ↔
      Continuous u ∧ (∀ t ≤ 0, u t = φ t) ∧
        ∀ t ≥ 0, HasDerivWithinAt u (∑ i ∈ s, p i • pointDelayOp α (d i) u t) (Set.Ici 0) t := by
  let μ : Measure ℝ := ∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (d i)
  have hint : ∀ t : ℝ, ∀ i ∈ s,
      Integrable (fun τ : ℝ ↦ u (t - τ)) (ENNReal.ofReal (p i) • Measure.dirac (d i)) :=
    fun t i _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have heq : ∀ t : ℝ,
      α • ∫ τ : ℝ, u (t - τ) ∂μ = ∑ i ∈ s, p i • pointDelayOp α (d i) u t := fun t ↦ by
    rw [integral_finsetSum_measure (hint t)]
    have hsum : ∑ i ∈ s, ∫ τ : ℝ, u (t - τ) ∂(ENNReal.ofReal (p i) • Measure.dirac (d i)) =
        ∑ i ∈ s, p i • u (t - d i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp i hi)]
    rw [hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm, pointDelayOp_apply]
  rw [isMeasureDelaySol_iff]
  constructor
  · rintro ⟨hu_cont, hu_hist, _, hu_deriv⟩
    refine ⟨hu_cont, hu_hist, fun t ht ↦ ?_⟩
    have h := hu_deriv t ht
    rw [show α • ∫ τ : ℝ, u (t - τ) ∂(∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (d i)) =
      ∑ i ∈ s, p i • pointDelayOp α (d i) u t from heq t] at h
    exact h
  · rintro ⟨hu_cont, hu_hist, hu_deriv⟩
    refine ⟨hu_cont, hu_hist, fun t _ ↦ integrable_finsetSum_measure.mpr (hint t), fun t ht ↦ ?_⟩
    rw [show α • ∫ τ : ℝ, u (t - τ) ∂(∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (d i)) =
      ∑ i ∈ s, p i • pointDelayOp α (d i) u t from heq t]
    exact hu_deriv t ht

/-- Global existence and uniqueness for finite nonnegative discrete multi-delay linear equations
with nonnegative delays $d_i \ge 0$ and continuous initial history $\phi$ on $(-\infty, 0]$. -/
theorem existsUnique_isMeasureDelaySol_finset_sum_dirac {ι : Type*}
    (s : Finset ι) {p d : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hd : ∀ i ∈ s, 0 ≤ d i)
    {α : ℝ} {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0)) :
    ∃! u : ℝ → E,
      IsMeasureDelaySol α (∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (d i)) φ u := by
  let μ : Measure ℝ := ∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (d i)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, measure_univ,
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hp]
    exact ENNReal.ofReal_lt_top
  have hIio : μ (Set.Iio 0) = 0 := by
    simp only [μ, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [dirac_Iio_eq_zero (hd i hi), mul_zero]
  have hsupp : ∃ R ≥ 0, μ (Set.Ioi R) = 0 := by
    refine ⟨∑ i ∈ s, d i, Finset.sum_nonneg hd, ?_⟩
    simp only [μ, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hle : d i ≤ ∑ j ∈ s, d j := Finset.single_le_sum (fun j hj ↦ hd j hj) hi
    rw [Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem (not_lt.mpr hle),
      mul_zero]
  exact existsUnique_isMeasureDelaySol_of_bddSupport hIio hsupp hφ_cont

end FinsetDirac

/-- Every time-delay kernel $K$ induces a Borel probability measure
`(volume.restrict (Set.Ioi 0)).withDensity (fun τ ↦ ENNReal.ofReal (K τ))` on $\mathbb{R}$. -/
theorem isTimeDelayKernel_measure_isProbabilityMeasure (K : ℝ → ℝ) [IsTimeDelayKernel K] :
    IsProbabilityMeasure
      ((volume.restrict (Set.Ioi 0)).withDensity (fun τ ↦ ENNReal.ofReal (K τ))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : ∀ᵐ τ ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ K τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact IsTimeDelayKernel.nonneg τ hτ.le
  rw [← ofReal_integral_eq_lintegral_ofReal IsTimeDelayKernel.integrableOn_Ioi hnn,
    IsTimeDelayKernel.integral_Ioi_eq_one, ENNReal.ofReal_one]

/-- For any density function $K : \mathbb{R} \to \mathbb{R}$, the restricted density measure
`(volume.restrict (Set.Ioi 0)).withDensity (fun τ ↦ ENNReal.ofReal (K τ))` vanishes on
$(-\infty, 0)$. -/
theorem isTimeDelayKernel_measure_Iio_eq_zero (K : ℝ → ℝ) :
    ((volume.restrict (Set.Ioi 0)).withDensity (fun τ ↦ ENNReal.ofReal (K τ)))
      (Set.Iio 0) = 0 := by
  rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.Iio_inter_Ioi, Set.Ioo_self, Measure.restrict_empty, lintegral_zero_measure]

/-- Integration of $x(t - \tau)$ against the density measure induced by a time-delay kernel $K$
coincides with `Dynamics.distributedMemory K x t`. -/
theorem integral_distributedMemory_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℝ → ℝ) [IsTimeDelayKernel K] (x : ℝ → E) (t : ℝ) :
    ∫ τ : ℝ, x (t - τ) ∂((volume.restrict (Set.Ioi 0)).withDensity
      (fun τ ↦ ENNReal.ofReal (K τ))) = distributedMemory K x t := by
  have hmeas : Measurable (fun τ : ℝ ↦ ENNReal.ofReal (K τ)) :=
    ENNReal.measurable_ofReal.comp IsTimeDelayKernel.measurable
  have hlt : ∀ᵐ τ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ENNReal.ofReal (K τ) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt, distributedMemory_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  rw [ENNReal.toReal_ofReal (IsTimeDelayKernel.nonneg τ hτ.le)]

end Specializations

end Dynamics
