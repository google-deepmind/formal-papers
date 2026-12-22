module

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.PointProcess.CountingIntensity.ExponentialMartingale
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Order.PartialSups
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.Martingale.Concentration
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Maximal Bennett Concentration for Centered Poisson and Counting Processes

Develops maximal Bennett concentration inequalities on finite horizons `[0, T]` for centered
monotone counting processes with Lipschitz compensators and applies them to Poisson random
measures and bounded random time changes (Draief–Massoulié 2009, Proposition 5.2):

- **Bennett rate symmetry and monotonicity**: `bennettRate u ≤ bennettRate (-u)` on `[0, 1)`,
  boundary evaluation `bennettRate 1 ≤ 1`, and antitonicity of `τ ↦ τ * bennettRate (x / τ)` on
  `(0, ∞)` for `x ≥ 0`.
- **Discrete approximate Ville inequality**: finite-horizon maximal probability bound
  `μ.real {ω | c ≤ partialSups Z N ω} ≤ cStep ^ N * (∫ ω, Z 0 ω ∂μ) / c` when conditional
  expectations satisfy `μ[Z (k + 1) | ℱ k] ≤ᵐ[μ] cStep * Z k` with `cStep ≥ 1`.
- **Dyadic-grid maximal Bennett inequalities**: one-sided and two-sided continuous-time maximal
  concentration for monotone counting processes with Lipschitz compensators under approximate
  dyadic exponential supermartingale bounds (and continuous-time `Supermartingale`
  specialization).
- **Centered Poisson maximal concentration and bounded time-change corollary**: maximal Bennett
  inequality for `IsPoissonRandomMeasure` with piecewise linear intensity rate `r` on `(0, T]`,
  bounded random time-change extension, and canonical witness on `nnvolume.poissonLaw`.

## Main declarations

- `ProbabilityTheory.bennettRate_le_bennettRate_neg`,
  `ProbabilityTheory.bennettRate_one_le_one`,
  `ProbabilityTheory.bennettRate_le_bennettRate_neg_of_le_one`,
  `ProbabilityTheory.antitoneOn_mul_bennettRate_div`
- `MeasureTheory.Supermartingale.measureReal_partialSups_ge_le_of_mul_step`
- `ProbabilityTheory.measureReal_exists_sub_gt_le_of_dyadic`,
  `ProbabilityTheory.measureReal_exists_compensator_sub_gt_le_neg_of_dyadic`,
  `ProbabilityTheory.measureReal_exists_compensator_sub_gt_eq_zero_of_le`,
  `ProbabilityTheory.measureReal_exists_compensator_sub_gt_le_of_dyadic`,
  `ProbabilityTheory.measureReal_exists_abs_sub_gt_le_of_dyadic_supermartingale`,
  `ProbabilityTheory.measureReal_exists_sub_gt_le_of_supermartingale`,
  `ProbabilityTheory.measureReal_exists_compensator_sub_gt_le_of_supermartingale`,
  `ProbabilityTheory.measureReal_exists_abs_sub_gt_le_of_supermartingale`
- `TauCeti.Probability.IsPoissonRandomMeasure`:
  `measureReal_exists_sub_gt_le_exp_bennettRate`,
  `measureReal_exists_compensator_sub_gt_le_exp_bennettRate`,
  `measureReal_exists_abs_sub_gt_le_two_mul_exp_bennettRate`,
  `measureReal_exists_abs_sub_timeChange_gt_le`
- `ProbabilityTheory.exists_nontrivial_poissonLaw_maximal_bennett`

## References

* Weina Wang, Qiaomin Xie, Mor Harchol-Balter, *Zero Queueing for Multi-Server Jobs*,
  arXiv:2011.10521 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Symmetry and monotonicity of the Bennett rate function -/

section BennettRateProperties

private lemma hasDerivAt_bennettRate {u : ℝ} (hu : -1 < u) :
    HasDerivAt bennettRate (Real.log (1 + u)) u := by
  have h1u : 0 < 1 + u := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by
    simpa using (hasDerivAt_id u).const_add 1
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u :=
    h1.log h1u.ne'
  have hprod : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x))
      (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u :=
    h1.mul hlog
  have hsub : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x) - x)
      (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u)) - 1) u :=
    HasDerivAt.sub hprod (hasDerivAt_id u)
  have hfn : bennettRate = fun x : ℝ ↦ (1 + x) * Real.log (1 + x) - x := by
    ext x
    exact bennettRate_def x
  have hval : 1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u)) - 1 = Real.log (1 + u) := by
    field_simp [h1u.ne']
    ring
  rw [hfn, ← hval]
  exact hsub

/-- Lower-tail symmetry of `bennettRate`: on `[0, 1)`, `bennettRate u ≤ bennettRate (-u)`. -/
theorem bennettRate_le_bennettRate_neg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    bennettRate u ≤ bennettRate (-u) := by
  let F : ℝ → ℝ := fun x ↦ bennettRate (-x) - bennettRate x
  have hF_deriv : ∀ x ∈ Ico (0 : ℝ) 1,
      HasDerivAt F (-Real.log (1 - x ^ 2)) x := by
    intro x hx
    have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have hneg : HasDerivAt (fun y : ℝ ↦ bennettRate (-y)) (-Real.log (1 - x)) x := by
      have hcomp := (hasDerivAt_bennettRate (u := -x) (by linarith [hx.2])).comp x
        (hasDerivAt_id x).neg
      have hfn : (bennettRate ∘ fun y : ℝ ↦ -y) = fun y : ℝ ↦ bennettRate (-y) := rfl
      have hval : Real.log (1 + -x) * -1 = -Real.log (1 - x) := by
        rw [← sub_eq_add_neg]
        ring
      rwa [hfn, hval] at hcomp
    have hpos : HasDerivAt bennettRate (Real.log (1 + x)) x :=
      hasDerivAt_bennettRate (by linarith [hx.1])
    have hsub := HasDerivAt.sub hneg hpos
    have hval : -Real.log (1 - x) - Real.log (1 + x) = -Real.log (1 - x ^ 2) := by
      have hmul : (1 - x) * (1 + x) = 1 - x ^ 2 := by ring
      rw [← hmul, Real.log_mul h1mx.ne' h1px.ne']
      ring
    exact hval ▸ hsub
  have hF_cont : ContinuousOn F (Icc 0 u) := fun x hx ↦
    (hF_deriv x ⟨hx.1, hx.2.trans_lt hu1⟩).continuousAt.continuousWithinAt
  have hF_diff : DifferentiableOn ℝ F (interior (Icc 0 u)) := by
    rw [interior_Icc]
    intro x hx
    exact (hF_deriv x ⟨hx.1.le, hx.2.trans_le hu1.le⟩).differentiableAt.differentiableWithinAt
  have hF_mono : MonotoneOn F (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hF_cont hF_diff ?_
    rw [interior_Icc]
    intro x hx
    have hx' : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans_le hu1.le⟩
    rw [(hF_deriv x hx').deriv]
    have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2.trans_le hu1.le]
    have hle1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have hlog_nonpos : Real.log (1 - x ^ 2) ≤ 0 := Real.log_nonpos h1x2.le hle1
    linarith
  have hF0 : F 0 = 0 := by simp [F]
  have hle := hF_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  rw [hF0] at hle
  dsimp only [F] at hle
  linarith

/-- Boundary comparison `bennettRate 1 ≤ 1` (`= bennettRate (-1)`). -/
theorem bennettRate_one_le_one : bennettRate 1 ≤ 1 := by
  rw [bennettRate_def]
  have hlog : Real.log (1 + (1 : ℝ)) ≤ (1 + (1 : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  linarith

/-- Extended symmetry `bennettRate u ≤ bennettRate (-u)` on the closed interval `[0, 1]`. -/
theorem bennettRate_le_bennettRate_neg_of_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    bennettRate u ≤ bennettRate (-u) := by
  rcases hu1.lt_or_eq with hlt | rfl
  · exact bennettRate_le_bennettRate_neg hu0 hlt
  · simpa using bennettRate_one_le_one

/-- For every `x ≥ 0`, the scaled Bennett exponent `τ ↦ τ * bennettRate (x / τ)` is antitone on
`(0, ∞)`. -/
theorem antitoneOn_mul_bennettRate_div {x : ℝ} (hx : 0 ≤ x) :
    AntitoneOn (fun τ : ℝ ↦ τ * bennettRate (x / τ)) (Ioi 0) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · intro τ₁ _ τ₂ _ _
    simp
  let g : ℝ → ℝ := fun τ ↦ τ * bennettRate (x / τ)
  have hderiv : ∀ τ ∈ Ioi (0 : ℝ),
      HasDerivAt g (Real.log (1 + x / τ) - x / τ) τ := by
    intro τ (hτ : 0 < τ)
    have h1 : HasDerivAt (fun t : ℝ ↦ t + x) 1 τ := by
      simpa using (hasDerivAt_id τ).add_const x
    have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-τ ^ 2)⁻¹ τ := by
      simpa using hasDerivAt_inv hτ.ne'
    have hdiv : HasDerivAt (fun t : ℝ ↦ 1 + x / t) (-x / τ ^ 2) τ := by
      have hmul := hinv.const_mul x
      have hadd := (hasDerivAt_const τ (1 : ℝ)).add hmul
      have hval : 0 + x * (-τ ^ 2)⁻¹ = -x / τ ^ 2 := by
        rw [zero_add, ← div_eq_mul_inv]
        ring
      rw [hval] at hadd
      refine hadd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      simp [div_eq_mul_inv]
    have hpos : 0 < 1 + x / τ := by positivity
    have hlog := hdiv.log hpos.ne'
    have hprod := h1.mul hlog
    have hsub := hprod.sub (hasDerivAt_const τ x)
    have hval : 1 * Real.log (1 + x / τ) + (τ + x) * ((-x / τ ^ 2) / (1 + x / τ)) - 0 =
        Real.log (1 + x / τ) - x / τ := by
      have hτx : τ + x ≠ 0 := by positivity
      field_simp [hτ.ne', hpos.ne', hτx]
      ring
    rw [hval] at hsub
    refine hsub.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hτ.ne'] with t ht
    dsimp only [g, Pi.sub_apply, Pi.mul_apply]
    rw [bennettRate_def, mul_sub, mul_div_cancel₀ _ ht, ← mul_assoc, mul_add, mul_one,
      mul_div_cancel₀ _ ht]
  have hcont : ContinuousOn g (Ioi 0) := fun τ hτ ↦
    (hderiv τ hτ).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Ioi 0)) := by
    rw [interior_Ioi]
    intro τ hτ
    exact (hderiv τ hτ).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont hdiff ?_
  rw [interior_Ioi]
  intro τ (hτ : 0 < τ)
  rw [(hderiv τ hτ).deriv]
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x / τ)
  linarith

end BennettRateProperties

end ProbabilityTheory

/-! ### Discrete Ville inequality under multiplicative conditional step growth -/

namespace MeasureTheory.Supermartingale

section ApproximateVille

/-- Discrete finite-horizon Ville maximal inequality under multiplicative conditional step growth:
if `Z` is strongly adapted, integrable, and pointwise nonnegative on a finite measure space with
`1 ≤ cStep` and `μ[Z (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ cStep * Z k ω` for all `k < N`, then for every
`c > 0`, `μ.real {ω | c ≤ partialSups Z N ω} ≤ cStep ^ N * (∫ ω, Z 0 ω ∂μ) / c`. -/
theorem measureReal_partialSups_ge_le_of_mul_step {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ}
    (hZ_adap : StronglyAdapted ℱ Z) (hZ_int : ∀ n, Integrable (Z n) μ)
    (hZ_nonneg : ∀ n ω, 0 ≤ Z n ω) {cStep : ℝ} (hcStep : 1 ≤ cStep) (N : ℕ)
    (hstep : ∀ k < N, μ[Z (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ cStep * Z k ω)
    {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c ≤ partialSups Z N ω} ≤ cStep ^ N * (∫ ω, Z 0 ω ∂μ) / c := by
  have hcStep_pos : 0 < cStep := lt_of_lt_of_le zero_lt_one hcStep
  let Y : ℕ → Ω → ℝ := fun k ω ↦ cStep ^ (-(min k N : ℤ)) * Z (min k N) ω
  have hY_adap : StronglyAdapted ℱ Y := fun k ↦
    stronglyMeasurable_const.mul ((hZ_adap (min k N)).mono (ℱ.mono (min_le_left k N)))
  have hY_int : ∀ k, Integrable (Y k) μ := fun k ↦ (hZ_int (min k N)).const_mul _
  have hY_step : ∀ k, μ[Y (k + 1) | ℱ k] ≤ᵐ[μ] Y k := by
    intro k
    by_cases hk : k < N
    · have hk1 : min (k + 1) N = k + 1 := min_eq_left hk
      have hk0 : min k N = k := min_eq_left hk.le
      have hY_rew : Y (k + 1) = cStep ^ (-(k + 1 : ℤ)) • Z (k + 1) := by
        ext ω
        dsimp only [Y, Pi.smul_apply]
        rw [hk1, smul_eq_mul]
        congr 2
        omega
      rw [hY_rew]
      have hsmul := condExp_smul (m₀ := m0) (μ := μ) (cStep ^ (-(k + 1 : ℤ))) (Z (k + 1)) (ℱ k)
      have hw_nonneg : 0 ≤ cStep ^ (-(k + 1 : ℤ)) := zpow_nonneg hcStep_pos.le _
      filter_upwards [hsmul, hstep k hk] with ω h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul]
      have hmul : cStep ^ (-(k + 1 : ℤ)) * μ[Z (k + 1) | ℱ k] ω ≤
          cStep ^ (-(k + 1 : ℤ)) * (cStep * Z k ω) :=
        mul_le_mul_of_nonneg_left h2 hw_nonneg
      have hexp : cStep ^ (-(k + 1 : ℤ)) * (cStep * Z k ω) = Y k ω := by
        dsimp only [Y]
        rw [hk0, ← mul_assoc, ← zpow_add_one₀ hcStep_pos.ne']
        congr 2
        omega
      exact hmul.trans_eq hexp
    · have hk_ge : N ≤ k := Nat.le_of_not_lt hk
      have hk1 : min (k + 1) N = N := min_eq_right (hk_ge.trans (Nat.le_succ k))
      have hk0 : min k N = N := min_eq_right hk_ge
      have hEq : Y (k + 1) = Y k := by
        ext ω
        dsimp only [Y]
        rw [hk1, hk0]
        congr 3
        omega
      rw [hEq]
      have hcond := condExp_of_stronglyMeasurable (ℱ.le k) (hY_adap k) (hY_int k)
      exact (EventuallyEq.of_eq hcond).le
  have hY_sup : Supermartingale Y ℱ μ :=
    MeasureTheory.supermartingale_nat hY_adap hY_int hY_step
  have hY_nonneg : ∀ n, 0 ≤ᵐ[μ] Y n := fun n ↦ ae_of_all μ fun ω ↦
    mul_nonneg (zpow_nonneg hcStep_pos.le _) (hZ_nonneg (min n N) ω)
  let l : ℝ := c * cStep ^ (-(N : ℤ))
  have hl : 0 < l := mul_pos hc (zpow_pos hcStep_pos _)
  have hsub : {ω | c ≤ partialSups Z N ω} ⊆ {ω | l ≤ partialSups Y N ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Pi.partialSups_apply, partialSups_apply] at hω ⊢
    obtain ⟨k, hk_mem, hk_ge⟩ := (Finset.le_sup'_iff Finset.nonempty_Iic).mp hω
    have hkN : k ≤ N := Finset.mem_Iic.mp hk_mem
    have hzpow_le : cStep ^ (-(N : ℤ)) ≤ cStep ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_neg]
      exact inv_anti₀ (zpow_pos hcStep_pos _) (zpow_le_zpow_right₀ hcStep (Int.ofNat_le.mpr hkN))
    refine (Finset.le_sup'_iff Finset.nonempty_Iic).mpr ⟨k, hk_mem, ?_⟩
    have hY_k : Y k ω = cStep ^ (-(k : ℤ)) * Z k ω := by
      dsimp only [Y]
      rw [min_eq_left hkN]
      congr 2
      omega
    rw [hY_k]
    calc
      c * cStep ^ (-(N : ℤ))
        ≤ c * cStep ^ (-(k : ℤ)) := mul_le_mul_of_nonneg_left hzpow_le hc.le
      _ ≤ Z k ω * cStep ^ (-(k : ℤ)) :=
          mul_le_mul_of_nonneg_right hk_ge (zpow_nonneg hcStep_pos.le _)
      _ = cStep ^ (-(k : ℤ)) * Z k ω := mul_comm _ _
  have hville := hY_sup.measureReal_partialSups_ge_le hY_nonneg N hl
  refine (measureReal_mono hsub).trans (hville.trans_eq ?_)
  have hY0 : (fun ω ↦ Y 0 ω) = fun ω ↦ Z 0 ω := by
    ext ω
    simp [Y]
  rw [hY0]
  dsimp only [l]
  rw [zpow_neg, zpow_natCast]
  field_simp [hc.ne', hcStep_pos.ne']

end ApproximateVille

end MeasureTheory.Supermartingale

/-! ### Dyadic-grid maximal Bennett inequalities for monotone counting processes -/

namespace ProbabilityTheory

section DyadicMaximalBennett

private def dyadicGrid (T : ℝ≥0) (m k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) * T / 2 ^ m

private lemma dyadicGrid_mono (T : ℝ≥0) (m : ℕ) : Monotone (dyadicGrid T m) := by
  intro i j hij
  dsimp only [dyadicGrid]
  gcongr

private lemma dyadicGrid_coe (T : ℝ≥0) (m k : ℕ) :
    (dyadicGrid T m k : ℝ) = (k : ℝ) * (T : ℝ) / 2 ^ m := by
  simp [dyadicGrid]

private lemma exists_dyadicGrid_right {T : ℝ≥0} (m : ℕ) {t : ℝ≥0} (ht : t ∈ Icc (0 : ℝ≥0) T) :
    ∃ k ≤ 2 ^ m, t ≤ dyadicGrid T m k ∧ (dyadicGrid T m k : ℝ) - (t : ℝ) ≤ (T : ℝ) / 2 ^ m := by
  by_cases hT0 : T = 0
  · subst hT0
    have ht0 : t = 0 := le_antisymm ht.2 (bot_le : 0 ≤ t)
    subst ht0
    refine ⟨0, Nat.zero_le _, ?_, ?_⟩ <;> simp [dyadicGrid]
  · have hT : 0 < T := pos_iff_ne_zero.mpr hT0
    have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    let q : ℝ := (t : ℝ) * 2 ^ m / (T : ℝ)
    have hq_nn : 0 ≤ q := by positivity
    have hq_le : q ≤ ((2 ^ m : ℕ) : ℝ) := by
      dsimp only [q]
      rw [div_le_iff₀ hT_pos, Nat.cast_pow, Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht.2) h2_pos.le).trans_eq
        (mul_comm _ _)
    let k : ℕ := Nat.ceil q
    refine ⟨k, Nat.ceil_le.mpr hq_le, ?_, ?_⟩
    · rw [← NNReal.coe_le_coe, dyadicGrid_coe]
      have hqk : q ≤ (k : ℝ) := Nat.le_ceil q
      dsimp only [q] at hqk
      rw [div_le_iff₀ hT_pos] at hqk
      exact (le_div_iff₀ h2_pos).mpr hqk
    · rw [dyadicGrid_coe]
      have hk_lt : (k : ℝ) < q + 1 := Nat.ceil_lt_add_one hq_nn
      have hmul : (k : ℝ) * ((T : ℝ) / 2 ^ m) ≤ (q + 1) * ((T : ℝ) / 2 ^ m) :=
        mul_le_mul_of_nonneg_right hk_lt.le (by positivity)
      have hq_eq : (q + 1) * ((T : ℝ) / 2 ^ m) = (t : ℝ) + (T : ℝ) / 2 ^ m := by
        dsimp only [q]
        field_simp [hT_pos.ne', h2_pos.ne']
      linarith [show (k : ℝ) * (T : ℝ) / 2 ^ m = (k : ℝ) * ((T : ℝ) / 2 ^ m) by ring]

private lemma exists_dyadicGrid_left {T : ℝ≥0} (m : ℕ) {t : ℝ≥0} (ht : t ∈ Icc (0 : ℝ≥0) T) :
    ∃ k ≤ 2 ^ m, dyadicGrid T m k ≤ t ∧ (t : ℝ) - (dyadicGrid T m k : ℝ) ≤ (T : ℝ) / 2 ^ m := by
  by_cases hT0 : T = 0
  · subst hT0
    have ht0 : t = 0 := le_antisymm ht.2 (bot_le : 0 ≤ t)
    subst ht0
    refine ⟨0, Nat.zero_le _, ?_, ?_⟩ <;> simp [dyadicGrid]
  · have hT : 0 < T := pos_iff_ne_zero.mpr hT0
    have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    let q : ℝ := (t : ℝ) * 2 ^ m / (T : ℝ)
    have hq_nn : 0 ≤ q := by positivity
    have hq_le : q ≤ ((2 ^ m : ℕ) : ℝ) := by
      dsimp only [q]
      rw [div_le_iff₀ hT_pos, Nat.cast_pow, Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht.2) h2_pos.le).trans_eq
        (mul_comm _ _)
    let k : ℕ := Nat.floor q
    have hk_le : k ≤ 2 ^ m := Nat.cast_le.mp ((Nat.floor_le hq_nn).trans hq_le)
    refine ⟨k, hk_le, ?_, ?_⟩
    · rw [← NNReal.coe_le_coe, dyadicGrid_coe]
      have hkq : (k : ℝ) ≤ q := Nat.floor_le hq_nn
      dsimp only [q] at hkq
      rw [le_div_iff₀ hT_pos] at hkq
      exact (div_le_iff₀ h2_pos).mpr hkq
    · rw [dyadicGrid_coe]
      have hq_lt : q < (k : ℝ) + 1 := Nat.lt_floor_add_one q
      have hmul : q * ((T : ℝ) / 2 ^ m) ≤ ((k : ℝ) + 1) * ((T : ℝ) / 2 ^ m) :=
        mul_le_mul_of_nonneg_right hq_lt.le (by positivity)
      have hq_eq : q * ((T : ℝ) / 2 ^ m) = (t : ℝ) := by
        dsimp only [q]
        field_simp [hT_pos.ne', h2_pos.ne']
      linarith [show ((k : ℝ) + 1) * ((T : ℝ) / 2 ^ m) =
        (k : ℝ) * (T : ℝ) / 2 ^ m + (T : ℝ) / 2 ^ m by ring]

private lemma lipschitzWith_sub_le {R : ℝ} (hR : 0 ≤ R) {f : ℝ≥0 → ℝ}
    (hf : LipschitzWith ⟨R, hR⟩ f) {u v : ℝ≥0} (huv : u ≤ v) :
    |f v - f u| ≤ R * ((v : ℝ) - (u : ℝ)) := by
  have hdist := hf.dist_le_mul v u
  rw [Real.dist_eq, NNReal.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv))] at hdist
  exact hdist

/-- One-sided upper dyadic maximal Bennett inequality for a monotone process `N` and monotone
`R`-Lipschitz compensator `Λ` bounded by `τ` at horizon `T`. -/
theorem measureReal_exists_sub_gt_le_of_dyadic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} {R τ x : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ) (hx : 0 < x)
    {N Λ : ℝ≥0 → Ω → ℝ} (hN_mono : ∀ᵐ ω ∂P, Monotone (N · ω))
    (hΛ_path : ∀ᵐ ω ∂P, Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ)
    (h_upper : ∃ C_pos : ℕ → ℝ, Tendsto C_pos atTop (𝓝 1) ∧
      ∀ m : ℕ, ∀ c : ℝ, 0 < c →
        P.real {ω | c ≤ partialSups (fun (k : ℕ) ω' ↦
          Real.exp (Real.log (1 + x / τ) * N ((k : ℝ≥0) * T / 2 ^ m) ω' -
            (Real.exp (Real.log (1 + x / τ)) - 1) * Λ ((k : ℝ≥0) * T / 2 ^ m) ω'))
          (2 ^ m) ω} ≤ C_pos m / c) :
    P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < N t ω - Λ t ω} ≤
      Real.exp (-τ * bennettRate (x / τ)) := by
  obtain ⟨C_pos, hC_lim, hC_bd⟩ := h_upper
  let a : ℝ := Real.log (1 + x / τ)
  have ha_pos : 0 < a := Real.log_pos (by linarith [div_pos hx hτ])
  have hphi_nn : 0 ≤ bennettPhi a := bennettPhi_nonneg a
  have hdual : a * x - bennettPhi a * τ = τ * bennettRate (x / τ) := by
    have hu_gt : -1 < x / τ := by linarith [div_pos hx hτ]
    have hmul := mul_sub_bennettPhi_log_one_add hu_gt
    have hid : a * x = τ * (Real.log (1 + x / τ) * (x / τ)) := by
      dsimp only [a]
      field_simp [hτ.ne']
    rw [hid, ← hmul]
    dsimp only [a]
    ring
  let δ : ℕ → ℝ := fun m ↦ R * ((T : ℝ) / 2 ^ m)
  let Z : ℕ → ℕ → Ω → ℝ := fun m k ω ↦
    Real.exp (a * N ((k : ℝ≥0) * T / 2 ^ m) ω - (Real.exp a - 1) * Λ ((k : ℝ≥0) * T / 2 ^ m) ω)
  have hbound (m : ℕ) :
      P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < N t ω - Λ t ω} ≤
        C_pos m * Real.exp (-τ * bennettRate (x / τ) + a * δ m) := by
    let c : ℝ := Real.exp (τ * bennettRate (x / τ) - a * δ m)
    have hc_pos : 0 < c := Real.exp_pos _
    have hsub_ae : ({ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < N t ω - Λ t ω} : Set Ω) ⊆
        {ω | c ≤ partialSups (Z m) (2 ^ m) ω} ∪
          {ω | ¬ (Monotone (N · ω) ∧
            (Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ))} := by
      intro ω hω
      by_cases hgood : Monotone (N · ω) ∧
          (Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ)
      · left
        obtain ⟨t, ht, hxt⟩ := hω
        obtain ⟨k, hk, htk, hdiff_t⟩ := exists_dyadicGrid_right m ht
        have hk_le : dyadicGrid T m k ≤ T := by
          have hk' : (k : ℝ≥0) ≤ ((2 ^ m : ℕ) : ℝ≥0) := Nat.cast_le.mpr hk
          push_cast at hk'
          have h1 : (k : ℝ≥0) * T / 2 ^ m ≤ (2 : ℝ≥0) ^ m * T / 2 ^ m := by gcongr
          simpa [dyadicGrid] using h1
        have hN_le : N t ω ≤ N (dyadicGrid T m k) ω := hgood.1 htk
        have hΛ_lip := lipschitzWith_sub_le hR hgood.2.2.1 htk
        have hΛ_diff : Λ (dyadicGrid T m k) ω - Λ t ω ≤ δ m := by
          have h1 := (abs_le.mp hΛ_lip).2
          have h2 : R * ((dyadicGrid T m k : ℝ) - (t : ℝ)) ≤ R * ((T : ℝ) / 2 ^ m) :=
            mul_le_mul_of_nonneg_left hdiff_t hR
          exact h1.trans h2
        have hΛ_ub : Λ (dyadicGrid T m k) ω ≤ τ := (hgood.2.1 hk_le).trans hgood.2.2.2
        have hsub_gt : x - δ m < N (dyadicGrid T m k) ω - Λ (dyadicGrid T m k) ω := by linarith
        have hexp_ge : τ * bennettRate (x / τ) - a * δ m ≤
            a * N (dyadicGrid T m k) ω - (Real.exp a - 1) * Λ (dyadicGrid T m k) ω := by
          have h1 : a * (x - δ m) ≤ a * (N (dyadicGrid T m k) ω - Λ (dyadicGrid T m k) ω) :=
            mul_le_mul_of_nonneg_left hsub_gt.le ha_pos.le
          have h2 : bennettPhi a * Λ (dyadicGrid T m k) ω ≤ bennettPhi a * τ :=
            mul_le_mul_of_nonneg_left hΛ_ub hphi_nn
          have halg : a * N (dyadicGrid T m k) ω - (Real.exp a - 1) * Λ (dyadicGrid T m k) ω =
              a * (N (dyadicGrid T m k) ω - Λ (dyadicGrid T m k) ω) -
                bennettPhi a * Λ (dyadicGrid T m k) ω := by
            rw [bennettPhi_def]
            ring
          rw [halg]
          linarith [hdual]
        simp only [Set.mem_ofPred_eq, Pi.partialSups_apply, partialSups_apply]
        refine (Finset.le_sup'_iff Finset.nonempty_Iic).mpr
          ⟨k, Finset.mem_Iic.mpr hk, Real.exp_le_exp.mpr hexp_ge⟩
      · exact Or.inr hgood
    have hnull : P.real {ω | ¬ (Monotone (N · ω) ∧
        (Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ))} = 0 := by
      rw [measureReal_eq_zero_iff]
      exact ae_iff.mp (hN_mono.and hΛ_path)
    calc
      P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < N t ω - Λ t ω}
        ≤ P.real ({ω | c ≤ partialSups (Z m) (2 ^ m) ω} ∪
            {ω | ¬ (Monotone (N · ω) ∧
              (Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ))}) :=
          measureReal_mono hsub_ae
      _ ≤ P.real {ω | c ≤ partialSups (Z m) (2 ^ m) ω} + 0 :=
          (measureReal_union_le _ _).trans (by rw [hnull])
      _ = P.real {ω | c ≤ partialSups (Z m) (2 ^ m) ω} := add_zero _
      _ ≤ C_pos m / c := hC_bd m c hc_pos
      _ = C_pos m * Real.exp (-τ * bennettRate (x / τ) + a * δ m) := by
          dsimp only [c]
          rw [div_eq_mul_inv, ← Real.exp_neg]
          congr 2
          ring
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hdiv : Tendsto (fun m : ℕ ↦ R * ((T : ℝ) * (2 : ℝ)⁻¹ ^ m))
        atTop (𝓝 (R * ((T : ℝ) * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul hpow)
    simpa [δ, div_eq_mul_inv] using hdiv
  have hrhs_lim :
      Tendsto (fun m ↦ C_pos m * Real.exp (-τ * bennettRate (x / τ) + a * δ m))
        atTop (𝓝 (1 * Real.exp (-τ * bennettRate (x / τ) + a * 0))) :=
    hC_lim.mul ((Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hδ_lim)))
  have hlim := ge_of_tendsto hrhs_lim (Eventually.of_forall hbound)
  simpa using hlim

/-- One-sided lower dyadic maximal Bennett inequality for `0 < x < τ` with negative Bennett rate
`bennettRate (-(x / τ))`. -/
theorem measureReal_exists_compensator_sub_gt_le_neg_of_dyadic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {R τ x : ℝ} (hR : 0 ≤ R) (hx : 0 < x)
    (hxτ : x < τ) {N Λ : ℝ≥0 → Ω → ℝ} (hN_mono : ∀ᵐ ω ∂P, Monotone (N · ω))
    (hΛ_path : ∀ᵐ ω ∂P, Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ)
    (h_lower : ∃ C_neg : ℕ → ℝ, Tendsto C_neg atTop (𝓝 1) ∧
      ∀ m : ℕ, ∀ c : ℝ, 0 < c →
        P.real {ω | c ≤ partialSups (fun (k : ℕ) ω' ↦
          doleansCountingExp (-Real.log (1 - x / τ)) N Λ ((k : ℝ≥0) * T / 2 ^ m) ω')
          (2 ^ m) ω} ≤ C_neg m / c) :
    P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < Λ t ω - N t ω} ≤
      Real.exp (-τ * bennettRate (-(x / τ))) := by
  obtain ⟨C_neg, hC_lim, hC_bd⟩ := h_lower
  have hτ : 0 < τ := hx.trans hxτ
  have h1u : 0 < 1 - x / τ := sub_pos.mpr ((div_lt_one hτ).mpr hxτ)
  let b : ℝ := -Real.log (1 - x / τ)
  have hb_pos : 0 < b := neg_pos.mpr (Real.log_neg h1u (by linarith [div_pos hx hτ]))
  have h1eb_nonpos : 1 - Real.exp (-b) - b ≤ 0 := by
    linarith [Real.add_one_le_exp (-b)]
  have hdual : b * x + (1 - Real.exp (-b) - b) * τ = τ * bennettRate (-(x / τ)) := by
    have hexpb : Real.exp (-b) = 1 - x / τ := by
      dsimp only [b]
      rw [neg_neg, Real.exp_log h1u]
    rw [hexpb, bennettRate_def]
    dsimp only [b]
    rw [← sub_eq_add_neg (1 : ℝ) (x / τ), sub_neg_eq_add]
    set L : ℝ := Real.log (1 - x / τ)
    have hmul : τ * (x / τ) = x := mul_div_cancel₀ x hτ.ne'
    calc
      -L * x + (1 - (1 - x / τ) + L) * τ
        = (x / τ) * τ + (τ - x) * L := by ring
      _ = x + (τ - x) * L := by rw [div_mul_cancel₀ x hτ.ne']
      _ = τ * ((1 - x / τ) * L) + τ * (x / τ) := by
          rw [← mul_assoc, mul_sub, mul_one, hmul]
          ring
      _ = τ * ((1 - x / τ) * L - -(x / τ)) := by ring
  let δ : ℕ → ℝ := fun m ↦ R * ((T : ℝ) / 2 ^ m)
  let W : ℕ → ℕ → Ω → ℝ := fun m k ω ↦
    doleansCountingExp b N Λ ((k : ℝ≥0) * T / 2 ^ m) ω
  have hbound (m : ℕ) :
      P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < Λ t ω - N t ω} ≤
        C_neg m * Real.exp (-τ * bennettRate (-(x / τ)) + b * δ m) := by
    let c : ℝ := Real.exp (τ * bennettRate (-(x / τ)) - b * δ m)
    have hc_pos : 0 < c := Real.exp_pos _
    have hsub_ae : ({ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < Λ t ω - N t ω} : Set Ω) ⊆
        {ω | c ≤ partialSups (W m) (2 ^ m) ω} ∪
          {ω | ¬ (Monotone (N · ω) ∧
            (Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ))} := by
      intro ω hω
      by_cases hgood : Monotone (N · ω) ∧
          (Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ)
      · left
        obtain ⟨t, ht, hxt⟩ := hω
        obtain ⟨k, hk, hkt, hdiff_t⟩ := exists_dyadicGrid_left m ht
        have hk_le : dyadicGrid T m k ≤ T := by
          have hk' : (k : ℝ≥0) ≤ ((2 ^ m : ℕ) : ℝ≥0) := Nat.cast_le.mpr hk
          push_cast at hk'
          have h1 : (k : ℝ≥0) * T / 2 ^ m ≤ (2 : ℝ≥0) ^ m * T / 2 ^ m := by gcongr
          simpa [dyadicGrid] using h1
        have hN_le : N (dyadicGrid T m k) ω ≤ N t ω := hgood.1 hkt
        have hΛ_lip := lipschitzWith_sub_le hR hgood.2.2.1 hkt
        have hΛ_diff : Λ t ω - Λ (dyadicGrid T m k) ω ≤ δ m := by
          have h1 := (abs_le.mp hΛ_lip).2
          have h2 : R * ((t : ℝ) - (dyadicGrid T m k : ℝ)) ≤ R * ((T : ℝ) / 2 ^ m) :=
            mul_le_mul_of_nonneg_left hdiff_t hR
          exact h1.trans h2
        have hΛ_ub : Λ (dyadicGrid T m k) ω ≤ τ := (hgood.2.1 hk_le).trans hgood.2.2.2
        have hsub_gt : x - δ m < Λ (dyadicGrid T m k) ω - N (dyadicGrid T m k) ω := by linarith
        have hexp_ge : τ * bennettRate (-(x / τ)) - b * δ m ≤
            -b * N (dyadicGrid T m k) ω + (1 - Real.exp (-b)) * Λ (dyadicGrid T m k) ω := by
          have h1 : b * (x - δ m) ≤ b * (Λ (dyadicGrid T m k) ω - N (dyadicGrid T m k) ω) :=
            mul_le_mul_of_nonneg_left hsub_gt.le hb_pos.le
          have h2 : (1 - Real.exp (-b) - b) * τ ≤
              (1 - Real.exp (-b) - b) * Λ (dyadicGrid T m k) ω :=
            mul_le_mul_of_nonpos_left hΛ_ub h1eb_nonpos
          have halg : -b * N (dyadicGrid T m k) ω +
                (1 - Real.exp (-b)) * Λ (dyadicGrid T m k) ω =
              b * (Λ (dyadicGrid T m k) ω - N (dyadicGrid T m k) ω) +
                (1 - Real.exp (-b) - b) * Λ (dyadicGrid T m k) ω := by ring
          rw [halg]
          linarith [hdual]
        simp only [Set.mem_ofPred_eq, Pi.partialSups_apply, partialSups_apply]
        refine (Finset.le_sup'_iff Finset.nonempty_Iic).mpr ⟨k, Finset.mem_Iic.mpr hk, ?_⟩
        dsimp only [W]
        rw [doleansCountingExp_apply]
        exact Real.exp_le_exp.mpr hexp_ge
      · exact Or.inr hgood
    have hnull : P.real {ω | ¬ (Monotone (N · ω) ∧
        (Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ))} = 0 := by
      rw [measureReal_eq_zero_iff]
      exact ae_iff.mp (hN_mono.and hΛ_path)
    calc
      P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < Λ t ω - N t ω}
        ≤ P.real ({ω | c ≤ partialSups (W m) (2 ^ m) ω} ∪
            {ω | ¬ (Monotone (N · ω) ∧
              (Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ))}) :=
          measureReal_mono hsub_ae
      _ ≤ P.real {ω | c ≤ partialSups (W m) (2 ^ m) ω} + 0 :=
          (measureReal_union_le _ _).trans (by rw [hnull])
      _ = P.real {ω | c ≤ partialSups (W m) (2 ^ m) ω} := add_zero _
      _ ≤ C_neg m / c := hC_bd m c hc_pos
      _ = C_neg m * Real.exp (-τ * bennettRate (-(x / τ)) + b * δ m) := by
          dsimp only [c]
          rw [div_eq_mul_inv, ← Real.exp_neg]
          congr 2
          ring
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hdiv : Tendsto (fun m : ℕ ↦ R * ((T : ℝ) * (2 : ℝ)⁻¹ ^ m))
        atTop (𝓝 (R * ((T : ℝ) * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul hpow)
    simpa [δ, div_eq_mul_inv] using hdiv
  have hrhs_lim :
      Tendsto (fun m ↦ C_neg m * Real.exp (-τ * bennettRate (-(x / τ)) + b * δ m))
        atTop (𝓝 (1 * Real.exp (-τ * bennettRate (-(x / τ)) + b * 0))) :=
    hC_lim.mul ((Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hδ_lim)))
  have hlim := ge_of_tendsto hrhs_lim (Eventually.of_forall hbound)
  simpa using hlim

/-- When `τ ≤ x` and `N 0 = 0`, `N` is monotone, and `Λ ≤ τ` on `[0, T]` a.e., the lower
deviation event `∃ t ∈ [0, T], x < Λ t ω - N t ω` has probability `0`. -/
theorem measureReal_exists_compensator_sub_gt_eq_zero_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0} {τ x : ℝ} (hτx : τ ≤ x)
    {N Λ : ℝ≥0 → Ω → ℝ} (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN_mono : ∀ᵐ ω ∂P, Monotone (N · ω))
    (hΛ_path : ∀ᵐ ω ∂P, Monotone (Λ · ω) ∧ Λ T ω ≤ τ) :
    P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < Λ t ω - N t ω} = 0 := by
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hN0.and (hN_mono.and hΛ_path)))
  intro ⟨h0, hNm, hΛm, hΛT⟩
  obtain ⟨t, ht, hxt⟩ := hω
  have hNt : 0 ≤ N t ω := h0 ▸ hNm ht.1
  have hΛt : Λ t ω ≤ τ := (hΛm ht.2).trans hΛT
  linarith

/-- One-sided lower dyadic maximal Bennett inequality for all `x > 0` with symmetric rate
`bennettRate (x / τ)`. -/
theorem measureReal_exists_compensator_sub_gt_le_of_dyadic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {R τ x : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ)
    (hx : 0 < x) {N Λ : ℝ≥0 → Ω → ℝ} (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN_mono : ∀ᵐ ω ∂P, Monotone (N · ω))
    (hΛ_path : ∀ᵐ ω ∂P, Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ)
    (h_lower : x < τ → ∃ C_neg : ℕ → ℝ, Tendsto C_neg atTop (𝓝 1) ∧
      ∀ m : ℕ, ∀ c : ℝ, 0 < c →
        P.real {ω | c ≤ partialSups (fun (k : ℕ) ω' ↦
          doleansCountingExp (-Real.log (1 - x / τ)) N Λ ((k : ℝ≥0) * T / 2 ^ m) ω')
          (2 ^ m) ω} ≤ C_neg m / c) :
    P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < Λ t ω - N t ω} ≤
      Real.exp (-τ * bennettRate (x / τ)) := by
  rcases lt_or_ge x τ with hxτ | hτx
  · refine (measureReal_exists_compensator_sub_gt_le_neg_of_dyadic hR hx hxτ hN_mono hΛ_path
      (h_lower hxτ)).trans (Real.exp_le_exp.mpr ?_)
    have hsym := bennettRate_le_bennettRate_neg (div_pos hx hτ).le ((div_lt_one hτ).mpr hxτ)
    nlinarith
  · rw [measureReal_exists_compensator_sub_gt_eq_zero_of_le hτx hN0 hN_mono
      (hΛ_path.mono fun _ h ↦ ⟨h.1, h.2.2⟩)]
    exact (Real.exp_pos _).le

/-- **Two-sided dyadic-grid maximal Bennett inequality** for monotone counting processes with
Lipschitz compensators bounded by `τ` on `[0, T]`. -/
theorem measureReal_exists_abs_sub_gt_le_of_dyadic_supermartingale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {R τ x : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ)
    (hx : 0 < x) {N Λ : ℝ≥0 → Ω → ℝ} (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN_mono : ∀ᵐ ω ∂P, Monotone (N · ω))
    (hΛ_path : ∀ᵐ ω ∂P, Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ)
    (h_upper : ∃ C_pos : ℕ → ℝ, Tendsto C_pos atTop (𝓝 1) ∧
      ∀ m : ℕ, ∀ c : ℝ, 0 < c →
        P.real {ω | c ≤ partialSups (fun (k : ℕ) ω' ↦
          Real.exp (Real.log (1 + x / τ) * N ((k : ℝ≥0) * T / 2 ^ m) ω' -
            (Real.exp (Real.log (1 + x / τ)) - 1) * Λ ((k : ℝ≥0) * T / 2 ^ m) ω'))
          (2 ^ m) ω} ≤ C_pos m / c)
    (h_lower : x < τ → ∃ C_neg : ℕ → ℝ, Tendsto C_neg atTop (𝓝 1) ∧
      ∀ m : ℕ, ∀ c : ℝ, 0 < c →
        P.real {ω | c ≤ partialSups (fun (k : ℕ) ω' ↦
          doleansCountingExp (-Real.log (1 - x / τ)) N Λ ((k : ℝ≥0) * T / 2 ^ m) ω')
          (2 ^ m) ω} ≤ C_neg m / c) :
    P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < |N t ω - Λ t ω|} ≤
      2 * Real.exp (-τ * bennettRate (x / τ)) := by
  have hsub : {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < |N t ω - Λ t ω|} ⊆
      {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < N t ω - Λ t ω} ∪
        {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < Λ t ω - N t ω} := by
    intro ω ⟨t, ht, hxt⟩
    rcases lt_abs.mp hxt with hpos | hneg
    · exact Or.inl ⟨t, ht, hpos⟩
    · exact Or.inr ⟨t, ht, by linarith⟩
  have hu := measureReal_exists_sub_gt_le_of_dyadic hR hτ hx hN_mono hΛ_path h_upper
  have hl := measureReal_exists_compensator_sub_gt_le_of_dyadic hR hτ hx hN0 hN_mono hΛ_path
    h_lower
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

private lemma partialSups_dyadic_le_of_supermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0)
    {X : ℝ≥0 → Ω → ℝ} (hX : Supermartingale X ℱ P) (hX_nonneg : ∀ t ω, 0 ≤ X t ω)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 1) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ partialSups (fun (k : ℕ) ω' ↦ X ((k : ℝ≥0) * T / 2 ^ m) ω') (2 ^ m) ω} ≤
      1 / c := by
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun k ↦ ℱ (dyadicGrid T m k)
      mono' := fun _ _ hij ↦ ℱ.mono (dyadicGrid_mono T m hij)
      le' := fun k ↦ ℱ.le (dyadicGrid T m k) }
  let Y : ℕ → Ω → ℝ := fun k ω ↦ X (dyadicGrid T m k) ω
  have hY : Supermartingale Y 𝒢 P :=
    ⟨fun k ↦ hX.stronglyAdapted (dyadicGrid T m k),
      fun hij ↦ hX.condExp_ae_le (dyadicGrid_mono T m hij),
      fun k ↦ hX.integrable (dyadicGrid T m k)⟩
  have hY_nonneg : ∀ k, 0 ≤ᵐ[P] Y k := fun k ↦ ae_of_all P fun ω ↦ hX_nonneg _ ω
  have hville := hY.measureReal_partialSups_ge_le hY_nonneg (2 ^ m) hc
  have hY0 : ∫ ω, Y 0 ω ∂P = 1 := by
    have h0 : Y 0 =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hX0] with ω hω
      simpa [Y, dyadicGrid] using hω
    rw [integral_congr_ae h0, integral_const, probReal_univ, one_smul]
  rw [hY0] at hville
  exact hville

/-- One-sided upper maximal Bennett inequality specialized to a continuous-time
`Supermartingale`. -/
theorem measureReal_exists_sub_gt_le_of_supermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {R τ x : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ) (hx : 0 < x) {N Λ : ℝ≥0 → Ω → ℝ}
    (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hΛ0 : ∀ᵐ ω ∂P, Λ 0 ω = 0)
    (hN_mono : ∀ᵐ ω ∂P, Monotone (N · ω))
    (hΛ_path : ∀ᵐ ω ∂P, Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ)
    (h_upper : Supermartingale (fun t ω ↦
      Real.exp (Real.log (1 + x / τ) * N t ω - (Real.exp (Real.log (1 + x / τ)) - 1) * Λ t ω))
      ℱ P) :
    P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < N t ω - Λ t ω} ≤
      Real.exp (-τ * bennettRate (x / τ)) := by
  refine measureReal_exists_sub_gt_le_of_dyadic hR hτ hx hN_mono hΛ_path
    ⟨fun _ ↦ 1, tendsto_const_nhds, fun m c hc ↦ ?_⟩
  have h0 : ∀ᵐ ω ∂P,
      Real.exp (Real.log (1 + x / τ) * N 0 ω -
        (Real.exp (Real.log (1 + x / τ)) - 1) * Λ 0 ω) = 1 := by
    filter_upwards [hN0, hΛ0] with ω h1 h2
    simp [h1, h2]
  exact partialSups_dyadic_le_of_supermartingale T h_upper (fun _ _ ↦ (Real.exp_pos _).le) h0 m hc

/-- One-sided lower maximal Bennett inequality specialized to a continuous-time
`Supermartingale`. -/
theorem measureReal_exists_compensator_sub_gt_le_of_supermartingale {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {R τ x : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ) (hx : 0 < x) {N Λ : ℝ≥0 → Ω → ℝ}
    (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hΛ0 : ∀ᵐ ω ∂P, Λ 0 ω = 0)
    (hN_mono : ∀ᵐ ω ∂P, Monotone (N · ω))
    (hΛ_path : ∀ᵐ ω ∂P, Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ)
    (h_lower : x < τ → Supermartingale (doleansCountingExp (-Real.log (1 - x / τ)) N Λ) ℱ P) :
    P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < Λ t ω - N t ω} ≤
      Real.exp (-τ * bennettRate (x / τ)) := by
  refine measureReal_exists_compensator_sub_gt_le_of_dyadic hR hτ hx hN0 hN_mono hΛ_path
    fun hxτ ↦ ⟨fun _ ↦ 1, tendsto_const_nhds, fun m c hc ↦ ?_⟩
  have h0 : ∀ᵐ ω ∂P, doleansCountingExp (-Real.log (1 - x / τ)) N Λ 0 ω = 1 := by
    filter_upwards [hN0, hΛ0] with ω h1 h2
    exact doleansCountingExp_zero h1 h2
  exact partialSups_dyadic_le_of_supermartingale T (h_lower hxτ)
    (fun t ω ↦ doleansCountingExp_nonneg _ _ _ t ω) h0 m hc

/-- **Two-sided maximal Bennett inequality for continuous-time exponential supermartingales**. -/
theorem measureReal_exists_abs_sub_gt_le_of_supermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {R τ x : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ) (hx : 0 < x) {N Λ : ℝ≥0 → Ω → ℝ}
    (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hΛ0 : ∀ᵐ ω ∂P, Λ 0 ω = 0)
    (hN_mono : ∀ᵐ ω ∂P, Monotone (N · ω))
    (hΛ_path : ∀ᵐ ω ∂P, Monotone (Λ · ω) ∧ LipschitzWith ⟨R, hR⟩ (Λ · ω) ∧ Λ T ω ≤ τ)
    (h_upper : Supermartingale (fun t ω ↦
      Real.exp (Real.log (1 + x / τ) * N t ω - (Real.exp (Real.log (1 + x / τ)) - 1) * Λ t ω))
      ℱ P)
    (h_lower : x < τ → Supermartingale (doleansCountingExp (-Real.log (1 - x / τ)) N Λ) ℱ P) :
    P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < |N t ω - Λ t ω|} ≤
      2 * Real.exp (-τ * bennettRate (x / τ)) := by
  have hsub : {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < |N t ω - Λ t ω|} ⊆
      {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < N t ω - Λ t ω} ∪
        {ω | ∃ t ∈ Icc (0 : ℝ≥0) T, x < Λ t ω - N t ω} := by
    intro ω ⟨t, ht, hxt⟩
    rcases lt_abs.mp hxt with hpos | hneg
    · exact Or.inl ⟨t, ht, hpos⟩
    · exact Or.inr ⟨t, ht, by linarith⟩
  have hu :=
    measureReal_exists_sub_gt_le_of_supermartingale hR hτ hx hN0 hΛ0 hN_mono hΛ_path h_upper
  have hl := measureReal_exists_compensator_sub_gt_le_of_supermartingale hR hτ hx hN0 hΛ0 hN_mono
    hΛ_path h_lower
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

end DyadicMaximalBennett

end ProbabilityTheory

/-! ### Draief–Massoulié Proposition 5.2 and bounded time-change corollary -/

namespace TauCeti.Probability.IsPoissonRandomMeasure

section PoissonMaximalBennett

open ProbabilityTheory

private def clampedGrid (T : ℝ≥0) (m k : ℕ) : ℝ≥0 :=
  min ((k : ℝ≥0) * T / 2 ^ m) T

private lemma clampedGrid_mono (T : ℝ≥0) (m : ℕ) : Monotone (clampedGrid T m) := by
  intro i j hij
  exact min_le_min_right T (by gcongr)

private lemma clampedGrid_le (T : ℝ≥0) (m k : ℕ) : clampedGrid T m k ≤ T :=
  min_le_right _ _

private lemma clampedGrid_eq_of_le (T : ℝ≥0) (m : ℕ) {k : ℕ} (hk : k ≤ 2 ^ m) :
    clampedGrid T m k = (k : ℝ≥0) * T / 2 ^ m := by
  refine min_eq_left ?_
  have hk' : (k : ℝ≥0) ≤ ((2 ^ m : ℕ) : ℝ≥0) := Nat.cast_le.mpr hk
  push_cast at hk'
  have h1 : (k : ℝ≥0) * T / 2 ^ m ≤ (2 : ℝ≥0) ^ m * T / 2 ^ m := by gcongr
  simpa using h1

private lemma clampedGrid_zero (T : ℝ≥0) (m : ℕ) : clampedGrid T m 0 = 0 := by
  simp [clampedGrid]

private lemma measurable_measure_restrict {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) :
    Measurable (fun ν : Measure X ↦ ν.restrict s) :=
  Measure.measurable_measure.mpr fun A hA ↦ by
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

private lemma stronglyMeasurable_comap_exp_count {Ω : Type*} (M : Ω → Measure ℝ≥0)
    (s u : ℝ≥0) (θ c : ℝ) :
    StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc s u)) inferInstance]
      (fun ω ↦ Real.exp (θ * (⌊(M ω (Ioc s u)).toNNReal⌋₊ : ℝ) - c)) := by
  let f : Measure ℝ≥0 → ℝ := fun ν ↦ Real.exp (θ * (⌊(ν (Ioc s u)).toNNReal⌋₊ : ℝ) - c)
  have hf : StronglyMeasurable f :=
    ((((Measurable.of_discrete.comp
      (Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor).const_mul
        θ).sub_const c).exp).stronglyMeasurable
  have hsub : (fun ω ↦ Real.exp (θ * (⌊(M ω (Ioc s u)).toNNReal⌋₊ : ℝ) - c)) =
      f ∘ fun ω ↦ (M ω).restrict (Ioc s u) := by
    ext1 ω
    simp [f, Measure.restrict_apply measurableSet_Ioc]
  rw [hsub]
  exact hf.comp_measurable (comap_measurable _)

private def clampedRestrictFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (M : Ω → Measure ℝ≥0) (hM : Measurable M) (T : ℝ≥0) (m : ℕ) : Filtration ℕ mΩ where
  seq k := MeasurableSpace.comap
    (fun ω ↦ (M ω).restrict (Ioc 0 (clampedGrid T m k))) inferInstance
  mono' i j hij := by
    change MeasurableSpace.comap
        (fun ω ↦ (M ω).restrict (Ioc 0 (clampedGrid T m i))) inferInstance ≤
      MeasurableSpace.comap
        (fun ω ↦ (M ω).restrict (Ioc 0 (clampedGrid T m j))) inferInstance
    have hcomp : (fun ω ↦ (M ω).restrict (Ioc 0 (clampedGrid T m i))) =
        (fun ν : Measure ℝ≥0 ↦ ν.restrict (Ioc 0 (clampedGrid T m i))) ∘
          (fun ω ↦ (M ω).restrict (Ioc 0 (clampedGrid T m j))) := by
      ext1 ω
      rw [Function.comp_apply, Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc,
        max_self, min_eq_left (clampedGrid_mono T m hij)]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_measure_restrict measurableSet_Ioc).comap_le
  le' k := ((measurable_measure_restrict measurableSet_Ioc).comp hM).comap_le

private def poissonExpGridProcess {Ω : Type*} (M : Ω → Measure ℝ≥0) (r T : ℝ≥0) (θ : ℝ)
    (m k : ℕ) (ω : Ω) : ℝ :=
  Real.exp (θ * (⌊(M ω (Ioc 0 (clampedGrid T m k))).toNNReal⌋₊ : ℝ) -
    (Real.exp θ - 1) * ((r : ℝ) * (clampedGrid T m k : ℝ)))

private lemma stronglyAdapted_poissonExpGrid {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Measure ℝ≥0) (hM : Measurable M) (r T : ℝ≥0) (θ : ℝ) (m : ℕ) :
    StronglyAdapted (clampedRestrictFiltration M hM T m) (poissonExpGridProcess M r T θ m) :=
  fun k ↦ stronglyMeasurable_comap_exp_count M 0 (clampedGrid T m k) θ
    ((Real.exp θ - 1) * ((r : ℝ) * (clampedGrid T m k : ℝ)))

private lemma integrable_poissonExpGrid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    (hM : IsPoissonRandomMeasure P M Λ) (r T : ℝ≥0) (θ : ℝ) (m k : ℕ) :
    Integrable (poissonExpGridProcess M r T θ m k) P := by
  let μk : ℝ≥0 := (Λ (Ioc 0 (clampedGrid T m k))).toNNReal
  have hlaw : HasLaw (fun ω ↦ ⌊(M ω (Ioc 0 (clampedGrid T m k))).toNNReal⌋₊)
      (poissonMeasure μk) P :=
    hM.hasLaw_nat_count_Ioc 0 (clampedGrid T m k)
  have hint_nat : Integrable (fun n : ℕ ↦ Real.exp (θ * ((n : ℝ) - (μk : ℝ))))
      (poissonMeasure μk) :=
    integrable_exp_mul_sub_poissonMeasure μk θ
  have hZ_eq : poissonExpGridProcess M r T θ m k =
      fun ω ↦ Real.exp (θ * (μk : ℝ) - (Real.exp θ - 1) * ((r : ℝ) * (clampedGrid T m k : ℝ))) *
        Real.exp (θ * ((⌊(M ω (Ioc 0 (clampedGrid T m k))).toNNReal⌋₊ : ℝ) - (μk : ℝ))) := by
    ext ω
    dsimp only [poissonExpGridProcess]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hZ_eq]
  exact (hlaw.integrable_fun_comp hint_nat).const_mul _

private lemma condExp_poissonExpGrid_succ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    (hM : IsPoissonRandomMeasure P M Λ) {r T : ℝ≥0}
    (hΛ : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T → (Λ (Ioc s t)).toNNReal = r * (t - s))
    (θ : ℝ) (m k : ℕ) :
    P[poissonExpGridProcess M r T θ m (k + 1) | clampedRestrictFiltration M hM.measurable T m k]
      =ᵐ[P] poissonExpGridProcess M r T θ m k := by
  have hP : IsProbabilityMeasure P := hM.isProbabilityMeasure
  let ℱ := clampedRestrictFiltration M hM.measurable T m
  let s : ℝ≥0 := clampedGrid T m k
  let u : ℝ≥0 := clampedGrid T m (k + 1)
  have hsu : s ≤ u := clampedGrid_mono T m (Nat.le_succ k)
  have huT : u ≤ T := clampedGrid_le T m (k + 1)
  let μsu : ℝ≥0 := (Λ (Ioc s u)).toNNReal
  have hμsu : μsu = r * (u - s) := hΛ hsu huT
  let K : Ω → ℝ := fun ω ↦ (⌊(M ω (Ioc s u)).toNNReal⌋₊ : ℝ)
  let inc : Ω → ℝ := fun ω ↦
    Real.exp (θ * K ω - (Real.exp θ - 1) * ((r : ℝ) * ((u - s : ℝ≥0) : ℝ)))
  have hm_su_le :
      MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc s u)) inferInstance ≤ mΩ :=
    ((measurable_measure_restrict measurableSet_Ioc).comp hM.measurable).comap_le
  have hinc_sm :
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc s u)) inferInstance]
        inc :=
    stronglyMeasurable_comap_exp_count M s u θ
      ((Real.exp θ - 1) * ((r : ℝ) * ((u - s : ℝ≥0) : ℝ)))
  have hind : Indep (MeasurableSpace.comap (fun ω ↦ (M ω).restrict (Ioc s u)) inferInstance)
      (ℱ k) P :=
    hM.indepFun_restrict measurableSet_Ioc measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl).symm
  have hlaw_K : HasLaw (fun ω ↦ ⌊(M ω (Ioc s u)).toNNReal⌋₊) (poissonMeasure μsu) P :=
    hM.hasLaw_nat_count_Ioc s u
  have hinc_eq_mgf : inc = fun ω ↦
      Real.exp (-(μsu : ℝ) * bennettPhi θ) * Real.exp (θ * (K ω - (μsu : ℝ))) := by
    ext ω
    dsimp only [inc]
    rw [← Real.exp_add, bennettPhi_def, hμsu]
    congr 1
    simp only [NNReal.coe_mul]
    ring
  have hinc_int : Integrable inc P := by
    rw [hinc_eq_mgf]
    have hint_nat := integrable_exp_mul_sub_poissonMeasure μsu θ
    exact (hlaw_K.integrable_fun_comp hint_nat).const_mul _
  have hinc_mean : ∫ ω, inc ω ∂P = 1 := by
    rw [hinc_eq_mgf, integral_const_mul]
    have hcomp : ∫ ω, Real.exp (θ * (K ω - (μsu : ℝ))) ∂P =
        ∫ n : ℕ, Real.exp (θ * ((n : ℝ) - (μsu : ℝ))) ∂poissonMeasure μsu := by
      simpa only [Function.comp_def] using
        hlaw_K.integral_comp (f := fun n : ℕ ↦ Real.exp (θ * ((n : ℝ) - (μsu : ℝ))))
          Measurable.of_discrete.aestronglyMeasurable
    have hmgf : ∫ n : ℕ, Real.exp (θ * ((n : ℝ) - (μsu : ℝ))) ∂poissonMeasure μsu =
        Real.exp ((μsu : ℝ) * bennettPhi θ) := by
      simpa [mgf] using mgf_sub_poissonMeasure μsu θ
    rw [hcomp, hmgf, ← Real.exp_add]
    simp
  have hinc_cond : P[inc | ℱ k] =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    (condExp_indep_eq hm_su_le (ℱ.le k) hinc_sm hind).trans (by rw [hinc_mean])
  have hZ_mul_ae : poissonExpGridProcess M r T θ m (k + 1) =ᵐ[P]
      fun ω ↦ poissonExpGridProcess M r T θ m k ω * inc ω := by
    filter_upwards [hM.ae_natCast_natFloor_eq (A := Ioc 0 s) measurableSet_Ioc
        measure_Ioc_lt_top,
      hM.ae_natCast_natFloor_eq (A := Ioc s u) measurableSet_Ioc measure_Ioc_lt_top]
      with ω hωs hωsu
    have hadd := measure_union (μ := M ω) (s₁ := Ioc 0 s) (s₂ := Ioc s u)
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    rw [Ioc_union_Ioc_eq_Ioc (a := 0) bot_le hsu, ← hωs, ← hωsu, ← Nat.cast_add] at hadd
    have hN_add : (⌊(M ω (Ioc 0 u)).toNNReal⌋₊ : ℝ) =
        (⌊(M ω (Ioc 0 s)).toNNReal⌋₊ : ℝ) + K ω := by
      dsimp only [K]
      rw [hadd, ENNReal.toNNReal_natCast, Nat.floor_natCast, Nat.cast_add]
    dsimp only [poissonExpGridProcess, inc]
    rw [← Real.exp_add]
    congr 1
    change θ * (⌊(M ω (Ioc 0 u)).toNNReal⌋₊ : ℝ) - (Real.exp θ - 1) * ((r : ℝ) * (u : ℝ)) =
      θ * (⌊(M ω (Ioc 0 s)).toNNReal⌋₊ : ℝ) - (Real.exp θ - 1) * ((r : ℝ) * (s : ℝ)) +
        (θ * K ω - (Real.exp θ - 1) * ((r : ℝ) * ((u - s : ℝ≥0) : ℝ)))
    rw [hN_add, NNReal.coe_sub hsu]
    ring
  have hmul_int : Integrable (fun ω ↦ poissonExpGridProcess M r T θ m k ω * inc ω) P :=
    (integrable_poissonExpGrid hM r T θ m (k + 1)).congr hZ_mul_ae
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (stronglyAdapted_poissonExpGrid M hM.measurable r T θ m k) hmul_int hinc_int
  filter_upwards [condExp_congr_ae hZ_mul_ae, hpull, hinc_cond] with ω h1 h2 h3
  change P[poissonExpGridProcess M r T θ m (k + 1) | ℱ k] ω =
    poissonExpGridProcess M r T θ m k ω
  rw [h1]
  have h2' : P[fun ω' ↦ poissonExpGridProcess M r T θ m k ω' * inc ω' | ℱ k] ω =
      poissonExpGridProcess M r T θ m k ω * P[inc | ℱ k] ω :=
    h2
  rw [h2', h3, mul_one]

private lemma supermartingale_poissonExpGrid {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    (hM : IsPoissonRandomMeasure P M Λ) {r T : ℝ≥0}
    (hΛ : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T → (Λ (Ioc s t)).toNNReal = r * (t - s))
    (θ : ℝ) (m : ℕ) :
    Supermartingale (poissonExpGridProcess M r T θ m)
      (clampedRestrictFiltration M hM.measurable T m) P := by
  have hP : IsProbabilityMeasure P := hM.isProbabilityMeasure
  let ℱ := clampedRestrictFiltration M hM.measurable T m
  have hadap := stronglyAdapted_poissonExpGrid M hM.measurable r T θ m
  have hint := integrable_poissonExpGrid hM r T θ m
  refine ⟨hadap, ?_, hint⟩
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base =>
    exact (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le i) (hadap i) (hint i))).le
  | succ j hij ih =>
    have htower := condExp_condExp_of_le (m₀ := mΩ) (μ := P) (ℱ.mono hij) (ℱ.le j)
      (f := poissonExpGridProcess M r T θ m (j + 1))
    have hstep := condExp_poissonExpGrid_succ hM hΛ θ m j
    have hmono := condExp_mono (m := ℱ i) (m₀ := mΩ)
      (integrable_condExp (m := ℱ j) (m₀ := mΩ) (μ := P)
        (f := poissonExpGridProcess M r T θ m (j + 1)))
      (hint j) hstep.le
    exact ((htower.symm.le).trans hmono).trans ih

private lemma poisson_dyadic_partialSups_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    (hM : IsPoissonRandomMeasure P M Λ) {r T : ℝ≥0}
    (hΛ : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T → (Λ (Ioc s t)).toNNReal = r * (t - s))
    (θ : ℝ) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ partialSups (fun (k : ℕ) ω' ↦
      Real.exp (θ * (⌊(M ω' (Ioc 0 ((k : ℝ≥0) * T / 2 ^ m))).toNNReal⌋₊ : ℝ) -
        (Real.exp θ - 1) * ((r : ℝ) * (((k : ℝ≥0) * T / 2 ^ m : ℝ≥0) : ℝ)))) (2 ^ m) ω} ≤
      1 / c := by
  have hP : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have hsup := supermartingale_poissonExpGrid hM hΛ θ m
  have hnonneg : ∀ k, 0 ≤ᵐ[P] poissonExpGridProcess M r T θ m k :=
    fun _ ↦ ae_of_all P fun _ ↦ (Real.exp_pos _).le
  have hville := hsup.measureReal_partialSups_ge_le hnonneg (2 ^ m) hc
  have h0 : ∫ ω, poissonExpGridProcess M r T θ m 0 ω ∂P = 1 := by
    have heq : poissonExpGridProcess M r T θ m 0 = fun _ ↦ (1 : ℝ) := by
      ext ω
      simp [poissonExpGridProcess, clampedGrid_zero]
    rw [heq, integral_const, probReal_univ, one_smul]
  rw [h0] at hville
  have hpar_eq : partialSups (fun (k : ℕ) ω' ↦
      Real.exp (θ * (⌊(M ω' (Ioc 0 ((k : ℝ≥0) * T / 2 ^ m))).toNNReal⌋₊ : ℝ) -
        (Real.exp θ - 1) * ((r : ℝ) * (((k : ℝ≥0) * T / 2 ^ m : ℝ≥0) : ℝ)))) (2 ^ m) =
      partialSups (poissonExpGridProcess M r T θ m) (2 ^ m) := by
    ext ω
    simp only [Pi.partialSups_apply, partialSups_apply]
    refine Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦ ?_
    have hk2 : k ≤ 2 ^ m := Finset.mem_Iic.mp hk
    dsimp only [poissonExpGridProcess]
    rw [clampedGrid_eq_of_le T m hk2]
  rw [hpar_eq]
  exact hville

private lemma poisson_path_regularity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    (hM : IsPoissonRandomMeasure P M Λ) (r T : ℝ≥0) :
    (∀ᵐ ω ∂P, (⌊(M ω (Ioc 0 (0 : ℝ≥0))).toNNReal⌋₊ : ℝ) = 0) ∧
    (∀ᵐ ω ∂P, Monotone (fun t : ℝ≥0 ↦ (⌊(M ω (Ioc 0 t)).toNNReal⌋₊ : ℝ))) ∧
    (∀ᵐ _ω ∂P, Monotone (fun t : ℝ≥0 ↦ (r : ℝ) * (t : ℝ)) ∧
      LipschitzWith r (fun t : ℝ≥0 ↦ (r : ℝ) * (t : ℝ)) ∧
      (r : ℝ) * (T : ℝ) ≤ (r : ℝ) * (T : ℝ)) := by
  refine ⟨ae_of_all P fun _ ↦ by simp, ?_, ?_⟩
  · filter_upwards [hM.ae_monotone_nat_count] with ω hω
    exact Nat.mono_cast.comp hω
  · refine ae_of_all P fun _ ↦ ⟨fun u v huv ↦ mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr huv) r.coe_nonneg, ?_, le_rfl⟩
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.dist_eq, NNReal.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg r.coe_nonneg]

/-- One-sided upper maximal Bennett inequality for a Poisson random measure with linear
intensity rate `r` on `(0, T]`. -/
theorem measureReal_exists_sub_gt_le_exp_bennettRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure ℝ≥0} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    (hM : IsPoissonRandomMeasure P M Λ) {r T : ℝ≥0} (hr : 0 < r) (hT : 0 < T)
    (hΛ : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T → (Λ (Ioc s t)).toNNReal = r * (t - s))
    {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T,
      x < (⌊(M ω (Ioc 0 t)).toNNReal⌋₊ : ℝ) - (r : ℝ) * (t : ℝ)} ≤
      Real.exp (-((r : ℝ) * (T : ℝ)) * bennettRate (x / ((r : ℝ) * (T : ℝ)))) := by
  have hP : IsProbabilityMeasure P := hM.isProbabilityMeasure
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [measureReal_le_one]
  have hτ_pos : 0 < (r : ℝ) * (T : ℝ) := mul_pos (NNReal.coe_pos.mpr hr) (NNReal.coe_pos.mpr hT)
  obtain ⟨_, hN_mono, hΛ_path⟩ := poisson_path_regularity hM r T
  exact measureReal_exists_sub_gt_le_of_dyadic r.coe_nonneg hτ_pos hx_pos
    hN_mono hΛ_path ⟨fun _ ↦ 1, tendsto_const_nhds, fun m c hc ↦
      poisson_dyadic_partialSups_le hM hΛ (Real.log (1 + x / ((r : ℝ) * (T : ℝ)))) m hc⟩

/-- One-sided lower maximal Bennett inequality for a Poisson random measure with linear
intensity rate `r` on `(0, T]`. -/
theorem measureReal_exists_compensator_sub_gt_le_exp_bennettRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure ℝ≥0} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    (hM : IsPoissonRandomMeasure P M Λ) {r T : ℝ≥0} (hr : 0 < r) (hT : 0 < T)
    (hΛ : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T → (Λ (Ioc s t)).toNNReal = r * (t - s))
    {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T,
      x < (r : ℝ) * (t : ℝ) - (⌊(M ω (Ioc 0 t)).toNNReal⌋₊ : ℝ)} ≤
      Real.exp (-((r : ℝ) * (T : ℝ)) * bennettRate (x / ((r : ℝ) * (T : ℝ)))) := by
  have hP : IsProbabilityMeasure P := hM.isProbabilityMeasure
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [measureReal_le_one]
  have hτ_pos : 0 < (r : ℝ) * (T : ℝ) := mul_pos (NNReal.coe_pos.mpr hr) (NNReal.coe_pos.mpr hT)
  obtain ⟨hN0, hN_mono, hΛ_path⟩ := poisson_path_regularity hM r T
  refine measureReal_exists_compensator_sub_gt_le_of_dyadic r.coe_nonneg hτ_pos
    hx_pos hN0 hN_mono hΛ_path fun hxτ ↦ ⟨fun _ ↦ 1, tendsto_const_nhds, fun m c hc ↦ ?_⟩
  let b : ℝ := -Real.log (1 - x / ((r : ℝ) * (T : ℝ)))
  have hrew : (fun (k : ℕ) ω' ↦ doleansCountingExp b
      (fun u ω ↦ (⌊(M ω (Ioc 0 u)).toNNReal⌋₊ : ℝ)) (fun u _ ↦ (r : ℝ) * (u : ℝ))
      ((k : ℝ≥0) * T / 2 ^ m) ω') =
      fun (k : ℕ) ω' ↦ Real.exp ((-b) * (⌊(M ω' (Ioc 0 ((k : ℝ≥0) * T / 2 ^ m))).toNNReal⌋₊ : ℝ) -
        (Real.exp (-b) - 1) * ((r : ℝ) * (((k : ℝ≥0) * T / 2 ^ m : ℝ≥0) : ℝ))) := by
    ext k ω'
    rw [doleansCountingExp_apply]
    congr 1
    ring
  rw [hrew]
  exact poisson_dyadic_partialSups_le hM hΛ (-b) m hc

/-- **Draief–Massoulié Proposition 5.2 (Maximal Bennett Concentration for Centered Poisson
Processes)**: for any Poisson random measure `M` with locally finite intensity `Λ` having
constant rate `r > 0` on `(0, T]` (`T > 0`), and every `x ≥ 0`,
`P.real {ω | ∃ t ∈ [0, T], x < |N_t(ω) - r t|} ≤ 2 * exp (-r T * bennettRate (x / (r T)))`. -/
theorem measureReal_exists_abs_sub_gt_le_two_mul_exp_bennettRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure ℝ≥0} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    (hM : IsPoissonRandomMeasure P M Λ) {r T : ℝ≥0} (hr : 0 < r) (hT : 0 < T)
    (hΛ : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T → (Λ (Ioc s t)).toNNReal = r * (t - s))
    {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T,
      x < |(⌊(M ω (Ioc 0 t)).toNNReal⌋₊ : ℝ) - (r : ℝ) * (t : ℝ)|} ≤
      2 * Real.exp (-((r : ℝ) * (T : ℝ)) * bennettRate (x / ((r : ℝ) * (T : ℝ)))) := by
  have hP : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have hsub : {ω | ∃ t ∈ Icc (0 : ℝ≥0) T,
        x < |(⌊(M ω (Ioc 0 t)).toNNReal⌋₊ : ℝ) - (r : ℝ) * (t : ℝ)|} ⊆
      {ω | ∃ t ∈ Icc (0 : ℝ≥0) T,
        x < (⌊(M ω (Ioc 0 t)).toNNReal⌋₊ : ℝ) - (r : ℝ) * (t : ℝ)} ∪
        {ω | ∃ t ∈ Icc (0 : ℝ≥0) T,
          x < (r : ℝ) * (t : ℝ) - (⌊(M ω (Ioc 0 t)).toNNReal⌋₊ : ℝ)} := by
    intro ω ⟨t, ht, hxt⟩
    rcases lt_abs.mp hxt with hpos | hneg
    · exact Or.inl ⟨t, ht, hpos⟩
    · exact Or.inr ⟨t, ht, by linarith⟩
  have hu := hM.measureReal_exists_sub_gt_le_exp_bennettRate hr hT hΛ hx
  have hl := hM.measureReal_exists_compensator_sub_gt_le_exp_bennettRate hr hT hΛ hx
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- **Bounded random time-change maximal Bennett inequality**: if `A t ω ≤ τ` for all `t ∈ [0, T]`
and `ω`, and `Λ` has constant rate `r > 0` on `(0, τ]`, then
`P.real {ω | ∃ t ∈ [0, T], x < |N_{A_t(ω)}(ω) - r * A_t(ω)|} ≤
  2 * exp (-r τ * bennettRate (x / (r τ)))`. -/
theorem measureReal_exists_abs_sub_timeChange_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure ℝ≥0} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    (hM : IsPoissonRandomMeasure P M Λ) {r τ : ℝ≥0} (hr : 0 < r) (hτ : 0 < τ)
    (hΛ : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ τ → (Λ (Ioc s t)).toNNReal = r * (t - s))
    (T : ℝ≥0) {A : ℝ≥0 → Ω → ℝ≥0} (hA : ∀ t ∈ Icc (0 : ℝ≥0) T, ∀ ω, A t ω ≤ τ)
    {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ t ∈ Icc (0 : ℝ≥0) T,
      x < |(⌊(M ω (Ioc 0 (A t ω))).toNNReal⌋₊ : ℝ) - (r : ℝ) * (A t ω : ℝ)|} ≤
      2 * Real.exp (-((r : ℝ) * (τ : ℝ)) * bennettRate (x / ((r : ℝ) * (τ : ℝ)))) := by
  have hP : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have hsub : {ω | ∃ t ∈ Icc (0 : ℝ≥0) T,
        x < |(⌊(M ω (Ioc 0 (A t ω))).toNNReal⌋₊ : ℝ) - (r : ℝ) * (A t ω : ℝ)|} ⊆
      {ω | ∃ u ∈ Icc (0 : ℝ≥0) τ,
        x < |(⌊(M ω (Ioc 0 u)).toNNReal⌋₊ : ℝ) - (r : ℝ) * (u : ℝ)|} := by
    intro ω ⟨t, ht, hxt⟩
    exact ⟨A t ω, ⟨bot_le, hA t ht ω⟩, hxt⟩
  exact (measureReal_mono hsub).trans
    (hM.measureReal_exists_abs_sub_gt_le_two_mul_exp_bennettRate hr hτ hΛ hx)

end PoissonMaximalBennett

end TauCeti.Probability.IsPoissonRandomMeasure

namespace ProbabilityTheory

/-! ### Canonical homogeneous Poisson non-vacuity witness -/

section Witness

/-- Non-vacuity witness instantiating the maximal Bennett concentration inequality on the
canonical unit-rate homogeneous Poisson law `(1 : ℝ≥0∞) • nnvolume` (`nnvolume.poissonLaw`) at
`r = 1, T = 1, x = 1`, showing strictly positive deviation probability and nontrivial one-sided
rate `exp (-bennettRate 1) < 1`. -/
theorem exists_nontrivial_poissonLaw_maximal_bennett :
    TauCeti.Probability.IsPoissonRandomMeasure
      TauCeti.nnvolume.poissonLaw id ((1 : ℝ≥0∞) • TauCeti.nnvolume) ∧
    0 < TauCeti.nnvolume.poissonLaw.real {ω : Measure ℝ≥0 |
      ∃ t ∈ Icc (0 : ℝ≥0) 1,
        (1 : ℝ) < |(⌊(ω (Ioc 0 t)).toNNReal⌋₊ : ℝ) - (t : ℝ)|} ∧
    TauCeti.nnvolume.poissonLaw.real {ω : Measure ℝ≥0 |
      ∃ t ∈ Icc (0 : ℝ≥0) 1,
        (1 : ℝ) < |(⌊(ω (Ioc 0 t)).toNNReal⌋₊ : ℝ) - (t : ℝ)|} ≤
      2 * Real.exp (-bennettRate 1) ∧
    Real.exp (-bennettRate 1) < 1 := by
  have hM : TauCeti.Probability.IsPoissonRandomMeasure
      TauCeti.nnvolume.poissonLaw id ((1 : ℝ≥0∞) • TauCeti.nnvolume) := by
    rw [one_smul]
    exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw TauCeti.nnvolume
  have hloc : IsLocallyFiniteMeasure ((1 : ℝ≥0∞) • TauCeti.nnvolume) := by
    rw [one_smul]
    infer_instance
  have hΛ : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ 1 →
      (((1 : ℝ≥0∞) • TauCeti.nnvolume) (Ioc s t)).toNNReal = 1 * (t - s) := by
    intro s t _ _
    simp
  have hbd := hM.measureReal_exists_abs_sub_gt_le_two_mul_exp_bennettRate
    zero_lt_one zero_lt_one hΛ zero_le_one
  have hsub : {ω : Measure ℝ≥0 | ⌊(ω (Ioc 0 (1 : ℝ≥0))).toNNReal⌋₊ = 3} ⊆
      {ω : Measure ℝ≥0 | ∃ t ∈ Icc (0 : ℝ≥0) 1,
        (1 : ℝ) < |(⌊(ω (Ioc 0 t)).toNNReal⌋₊ : ℝ) - (t : ℝ)|} := by
    intro ω hω
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simp only [Set.mem_ofPred_eq] at hω
    rw [hω]
    norm_num
  have hlaw := hM.hasLaw_nat_count_Ioc 0 1
  have h3_ne :
      poissonMeasure (((1 : ℝ≥0∞) • TauCeti.nnvolume) (Ioc 0 (1 : ℝ≥0))).toNNReal {3} ≠ 0 :=
    (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff _ 3).mpr (by
      left
      simp)
  have h3_pos : 0 < (poissonMeasure
      (((1 : ℝ≥0∞) • TauCeti.nnvolume) (Ioc 0 (1 : ℝ≥0))).toNNReal).real {3} :=
    ENNReal.toReal_pos h3_ne (measure_ne_top _ _)
  have hmap_eq : TauCeti.nnvolume.poissonLaw.real
      {ω : Measure ℝ≥0 | ⌊(ω (Ioc 0 (1 : ℝ≥0))).toNNReal⌋₊ = 3} =
      (poissonMeasure
        (((1 : ℝ≥0∞) • TauCeti.nnvolume) (Ioc 0 (1 : ℝ≥0))).toNNReal).real {3} := by
    rw [measureReal_def, measureReal_def, ← hlaw.map_eq,
      Measure.map_apply (hM.measurable_nat_count 1) (measurableSet_singleton 3)]
    rfl
  have hpos : 0 < TauCeti.nnvolume.poissonLaw.real {ω : Measure ℝ≥0 |
      ∃ t ∈ Icc (0 : ℝ≥0) 1,
        (1 : ℝ) < |(⌊(ω (Ioc 0 t)).toNNReal⌋₊ : ℝ) - (t : ℝ)|} := by
    calc
      0 < (poissonMeasure
          (((1 : ℝ≥0∞) • TauCeti.nnvolume) (Ioc 0 (1 : ℝ≥0))).toNNReal).real {3} := h3_pos
      _ = TauCeti.nnvolume.poissonLaw.real
          {ω : Measure ℝ≥0 | ⌊(ω (Ioc 0 (1 : ℝ≥0))).toNNReal⌋₊ = 3} := hmap_eq.symm
      _ ≤ _ := measureReal_mono hsub
  refine ⟨hM, hpos, ?_, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (bennettRate_pos zero_lt_one))⟩
  simpa using hbd

end Witness

end ProbabilityTheory
