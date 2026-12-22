module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
public import PaperLib.Analysis.PDE.WeightedPLaplace.WeightedEnergy
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Continuity and Fréchet Differentiability of Nemytskii Operators and `p`-Dirichlet Energies

This module develops the nonlinear functional analysis of Carathéodory Nemytskii operators on
Lebesgue–Bochner spaces `L^{q₁}(μ; E₁) → L^{q₂}(μ; E₂)`, the `C¹` Fréchet differentiability of
integral Nemytskii functionals and signed weighted `L^q` power functionals on `L^q(μ; ℝ)`, the
`C¹` regularity of the unweighted and weighted `p`-Dirichlet energies on `W^{1,p}(Ω, m)`, and the
`(S_+)` gradient convergence property of the `p`-Laplacian (`1 < p < ∞`).

## Main declarations

* `MeasureTheory.aestronglyMeasurable_comp_of_caratheodory`, `MeasureTheory.memLp_nemytskii`,
  `MeasureTheory.nemytskiiLp`, `MeasureTheory.nemytskiiLp_ae_eq`,
  `MeasureTheory.continuous_nemytskiiLp`:
  Carathéodory measurability, `L^{q₁} → L^{q₂}` boundedness, and norm continuity of Nemytskii
  superposition operators (`1 ≤ q₁, q₂ < ∞`).
* `MeasureTheory.integrable_nemytskii_primitive`, `MeasureTheory.integralNemytskii`,
  `MeasureTheory.integralNemytskiiFDeriv`, `MeasureTheory.integralNemytskiiFDeriv_apply`,
  `MeasureTheory.continuous_integralNemytskiiFDeriv`,
  `MeasureTheory.hasDerivAt_integralNemytskii_line`,
  `MeasureTheory.hasFDerivAt_integralNemytskii`, `MeasureTheory.contDiff_integralNemytskii`:
  `C¹` Fréchet differentiability of integral Nemytskii functionals on `Lp ℝ q μ` (`1 < q < ∞`).
* `MeasureTheory.weightedLpPower`, `MeasureTheory.weightedLpPowerFDeriv`,
  `MeasureTheory.weightedLpPowerFDeriv_apply`, `MeasureTheory.continuous_weightedLpPowerFDeriv`,
  `MeasureTheory.hasFDerivAt_weightedLpPower`, `MeasureTheory.contDiff_weightedLpPower`:
  `C¹` Fréchet differentiability of signed `L^∞`-weighted `L^q` power functionals.
* `TauCeti.PDE.continuous_pLaplacePairingL`, `TauCeti.PDE.hasFDerivAt_pDirichletEnergy`,
  `TauCeti.PDE.contDiff_pDirichletEnergy`, `TauCeti.PDE.weightedPLaplacePairingL`,
  `TauCeti.PDE.weightedPLaplacePairingL_apply`, `TauCeti.PDE.continuous_weightedPLaplacePairingL`,
  `TauCeti.PDE.hasFDerivAt_weightedPDirichletEnergy`,
  `TauCeti.PDE.contDiff_weightedPDirichletEnergy`,
  `TauCeti.PDE.tendsto_gradient_of_pLaplacePairing_sub_tendsto`,
  `TauCeti.PDE.tendsto_of_tendsto_pLaplacePairing_sub`:
  `C¹` regularity of the unweighted and signed-weighted `p`-Dirichlet energies and the `(S_+)`
  gradient convergence property on `W^{1,p}(Ω, m)` (`1 < p < ∞`).
* `MeasureTheory.exists_integralNemytskii_and_weightedLpPower_witnesses`,
  `TauCeti.PDE.exists_pDirichletEnergy_C1_and_SPlus_witnesses`:
  concrete non-vacuity and evaluation witnesses on `ℝ` (including signed weights and quartic
  primitives) and on `unitBallR2`.

## References

* Emer Lopera, Nsoki Mavinga, Diana Sanchez, *Nonresonance for problems involving
  $(p,q)$-Laplacian equations with nonlinear perturbations*, arXiv:2507.08229 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Carathéodory measurability and `L^{q₁} → L^{q₂}` continuity of Nemytskii operators -/

namespace MeasureTheory

section CaratheodoryAndNemytskii

private lemma rpow_two_mul_add_le {a b d p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hp : 0 ≤ p) : (2 * a + b + d) ^ p ≤ 4 ^ p * (a ^ p + b ^ p + d ^ p) := by
  let m := max (max a b) d
  have ham : a ≤ m := (le_max_left a b).trans (le_max_left _ d)
  have hbm : b ≤ m := (le_max_right a b).trans (le_max_left _ d)
  have hdm : d ≤ m := le_max_right _ d
  have hm_nonneg : 0 ≤ m := ha.trans ham
  have hpow_le : (2 * a + b + d) ^ p ≤ 4 ^ p * m ^ p :=
    (Real.rpow_le_rpow (by positivity) (by linarith) hp).trans_eq
      (Real.mul_rpow (by norm_num) hm_nonneg)
  have hm_pow : m ^ p ≤ a ^ p + b ^ p + d ^ p := by
    have ha_p : 0 ≤ a ^ p := Real.rpow_nonneg ha p
    have hb_p : 0 ≤ b ^ p := Real.rpow_nonneg hb p
    have hd_p : 0 ≤ d ^ p := Real.rpow_nonneg hd p
    rcases max_cases (max a b) d with ⟨hm1, -⟩ | ⟨hm1, -⟩
    · rcases max_cases a b with ⟨hm2, -⟩ | ⟨hm2, -⟩ <;>
        · dsimp only [m]; rw [hm1, hm2]; linarith
    · dsimp only [m]; rw [hm1]; linarith
  exact hpow_le.trans (mul_le_mul_of_nonneg_left hm_pow (by positivity))

variable {X E₁ E₂ : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]

/-- Composition of a Carathéodory map `g : X → E₁ → E₂` with any `μ`-a.e. strongly measurable
function `u : X → E₁` is `μ`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_comp_of_caratheodory_ae {g : X → E₁ → E₂}
    (hg_meas : ∀ y, AEStronglyMeasurable (fun x ↦ g x y) μ)
    (hg_cont : ∀ᵐ x ∂μ, Continuous (g x)) {u : X → E₁}
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x ↦ g x (u x)) μ := by
  let s : ℕ → SimpleFunc X E₁ := hu.stronglyMeasurable_mk.approx
  have hs_meas : ∀ n, AEStronglyMeasurable (fun x ↦ g x (s n x)) μ := fun n ↦ by
    have hsum : AEStronglyMeasurable
        (∑ y ∈ (s n).range, ((s n) ⁻¹' {y}).indicator (fun z ↦ g z y)) μ :=
      Finset.aestronglyMeasurable_sum _ fun y _ ↦
        (hg_meas y).indicator ((s n).measurableSet_preimage {y})
    refine hsum.congr (Eventually.of_forall fun x ↦ ?_)
    rw [Finset.sum_apply]
    refine (Finset.sum_eq_single_of_mem (s n x) ((s n).mem_range_self x)
      fun y _ hy ↦ indicator_of_notMem (by simp [hy.symm]) _).trans ?_
    exact indicator_of_mem rfl _
  refine aestronglyMeasurable_of_tendsto_ae atTop hs_meas ?_
  filter_upwards [hg_cont, hu.ae_eq_mk] with x hcont hmk
  rw [hmk]
  exact hcont.continuousAt.tendsto.comp (hu.stronglyMeasurable_mk.tendsto_approx x)

/-- Composition of a Carathéodory map `g : X → E₁ → E₂` with an `Lp E₁ q μ` function is
`μ`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_comp_of_caratheodory {q : ℝ≥0∞} {g : X → E₁ → E₂}
    (hg_meas : ∀ y, AEStronglyMeasurable (fun x ↦ g x y) μ)
    (hg_cont : ∀ᵐ x ∂μ, Continuous (g x)) (u : Lp E₁ q μ) :
    AEStronglyMeasurable (fun x ↦ g x (u x)) μ :=
  aestronglyMeasurable_comp_of_caratheodory_ae hg_meas hg_cont (Lp.aestronglyMeasurable u)

private lemma memLp_norm_rpow_div {q₁ q₂ : ℝ≥0∞} (hq₁_le : 1 ≤ q₁) (hq₁_top : q₁ ≠ ∞)
    (hq₂_le : 1 ≤ q₂) (hq₂_top : q₂ ≠ ∞) (u : Lp E₁ q₁ μ) :
    MemLp (fun x ↦ ‖u x‖ ^ (q₁.toReal / q₂.toReal)) q₂ μ := by
  have hq₁_ne : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁_le).ne'
  have hq₂_ne : q₂ ≠ 0 := (zero_lt_one.trans_le hq₂_le).ne'
  have hq₁_pos : 0 < q₁.toReal := ENNReal.toReal_pos hq₁_ne hq₁_top
  have hq₂_pos : 0 < q₂.toReal := ENNReal.toReal_pos hq₂_ne hq₂_top
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖u x‖ ^ (q₁.toReal / q₂.toReal)) μ :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (div_pos hq₁_pos hq₂_pos).le).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u).norm
  refine (integrable_norm_rpow_iff hmeas hq₂_ne hq₂_top).mp ?_
  have heq : (fun x ↦ ‖‖u x‖ ^ (q₁.toReal / q₂.toReal)‖ ^ q₂.toReal) =
      fun x ↦ ‖u x‖ ^ q₁.toReal := by
    ext x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hq₂_pos.ne']
  rw [heq]
  exact (Lp.memLp u).integrable_norm_rpow hq₁_ne hq₁_top

/-- **Nemytskii `L^{q₁} → L^{q₂}` membership.** Under the Carathéodory growth bound
`‖g x y‖ ≤ c₁ x + c₂ * ‖y‖ ^ (q₁ / q₂)` with `c₁ ∈ L^{q₂}(μ)` and `0 ≤ c₂`, the superposition
`x ↦ g x (u x)` belongs to `L^{q₂}(μ; E₂)` for every `u ∈ L^{q₁}(μ; E₁)` (`1 ≤ q₁, q₂ < ∞`). -/
theorem memLp_nemytskii {q₁ q₂ : ℝ≥0∞} (g : X → E₁ → E₂)
    (hg_meas : ∀ y, AEStronglyMeasurable (fun x ↦ g x y) μ)
    (hg_cont : ∀ᵐ x ∂μ, Continuous (g x))
    (hq₁_le : 1 ≤ q₁) (hq₁_top : q₁ ≠ ∞) (hq₂_le : 1 ≤ q₂) (hq₂_top : q₂ ≠ ∞)
    {c₁ : X → ℝ} (hc₁ : MemLp c₁ q₂ μ) {c₂ : ℝ} (_hc₂ : 0 ≤ c₂)
    (hbound : ∀ᵐ x ∂μ, ∀ y, ‖g x y‖ ≤ c₁ x + c₂ * ‖y‖ ^ (q₁.toReal / q₂.toReal))
    (u : Lp E₁ q₁ μ) :
    MemLp (fun x ↦ g x (u x)) q₂ μ := by
  have hdom : MemLp (fun x ↦ c₁ x + c₂ * ‖u x‖ ^ (q₁.toReal / q₂.toReal)) q₂ μ :=
    hc₁.add ((memLp_norm_rpow_div hq₁_le hq₁_top hq₂_le hq₂_top u).const_mul c₂)
  refine hdom.mono' (aestronglyMeasurable_comp_of_caratheodory hg_meas hg_cont u) ?_
  filter_upwards [hbound] with x hx
  exact hx (u x)

/-- The Nemytskii superposition operator `Lp E₁ q₁ μ → Lp E₂ q₂ μ` associated to a Carathéodory
map `g : X → E₁ → E₂` with `L^{q₁} → L^{q₂}` growth (`1 ≤ q₁, q₂ < ∞`). -/
def nemytskiiLp {q₁ q₂ : ℝ≥0∞} (g : X → E₁ → E₂)
    (hg_meas : ∀ y, AEStronglyMeasurable (fun x ↦ g x y) μ)
    (hg_cont : ∀ᵐ x ∂μ, Continuous (g x))
    (hq₁_le : 1 ≤ q₁) (hq₁_top : q₁ ≠ ∞) (hq₂_le : 1 ≤ q₂) (hq₂_top : q₂ ≠ ∞)
    {c₁ : X → ℝ} (hc₁ : MemLp c₁ q₂ μ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hbound : ∀ᵐ x ∂μ, ∀ y, ‖g x y‖ ≤ c₁ x + c₂ * ‖y‖ ^ (q₁.toReal / q₂.toReal))
    (u : Lp E₁ q₁ μ) : Lp E₂ q₂ μ :=
  (memLp_nemytskii g hg_meas hg_cont hq₁_le hq₁_top hq₂_le hq₂_top hc₁ hc₂ hbound u).toLp _

/-- Pointwise `μ`-almost everywhere representation of `nemytskiiLp`. -/
theorem nemytskiiLp_ae_eq {q₁ q₂ : ℝ≥0∞} (g : X → E₁ → E₂)
    (hg_meas : ∀ y, AEStronglyMeasurable (fun x ↦ g x y) μ)
    (hg_cont : ∀ᵐ x ∂μ, Continuous (g x))
    (hq₁_le : 1 ≤ q₁) (hq₁_top : q₁ ≠ ∞) (hq₂_le : 1 ≤ q₂) (hq₂_top : q₂ ≠ ∞)
    {c₁ : X → ℝ} (hc₁ : MemLp c₁ q₂ μ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hbound : ∀ᵐ x ∂μ, ∀ y, ‖g x y‖ ≤ c₁ x + c₂ * ‖y‖ ^ (q₁.toReal / q₂.toReal))
    (u : Lp E₁ q₁ μ) :
    nemytskiiLp g hg_meas hg_cont hq₁_le hq₁_top hq₂_le hq₂_top hc₁ hc₂ hbound u =ᵐ[μ]
      fun x ↦ g x (u x) :=
  (memLp_nemytskii g hg_meas hg_cont hq₁_le hq₁_top hq₂_le hq₂_top hc₁ hc₂ hbound u).coeFn_toLp

private lemma lintegral_enorm_rpow_eq {X' E' : Type*} [MeasurableSpace X'] [NormedAddCommGroup E']
    {μ' : Measure X'} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_ne : q ≠ 0) (hq_top : q ≠ ∞)
    (z : Lp E' q μ') :
    ∫⁻ x, ‖z x‖ₑ ^ q.toReal ∂μ' = ‖z‖ₑ ^ q.toReal := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq_ne hq_top
  calc ∫⁻ x, ‖z x‖ₑ ^ q.toReal ∂μ'
      = ∫⁻ x, ENNReal.ofReal (‖z x‖ ^ q.toReal) ∂μ' :=
        lintegral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [← ofReal_norm (z x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le])
    _ = ENNReal.ofReal (∫ x, ‖z x‖ ^ q.toReal ∂μ') :=
        (ofReal_integral_eq_lintegral_ofReal ((Lp.memLp z).integrable_norm_rpow hq_ne hq_top)
          (Eventually.of_forall fun _ ↦ by positivity)).symm
    _ = ENNReal.ofReal (‖z‖ ^ q.toReal) := by
        rw [Lp.integral_norm_rpow_eq_norm_rpow hq_ne hq_top z]
    _ = ‖z‖ₑ ^ q.toReal := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hq_pos.le, ofReal_norm z]

/-- **Norm continuity of Nemytskii operators `Lp E₁ q₁ μ → Lp E₂ q₂ μ` (`1 ≤ q₁, q₂ < ∞`).**
Proved via a.e. convergent subsequence extraction (`tendstoInMeasure_of_tendsto_Lp`) and
`ENNReal` Fatou's lemma applied to the nonnegative dominating defect. -/
theorem continuous_nemytskiiLp {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (g : X → E₁ → E₂)
    (hg_meas : ∀ y, AEStronglyMeasurable (fun x ↦ g x y) μ)
    (hg_cont : ∀ᵐ x ∂μ, Continuous (g x))
    (hq₁_top : q₁ ≠ ∞) (hq₂_top : q₂ ≠ ∞)
    {c₁ : X → ℝ} (hc₁ : MemLp c₁ q₂ μ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hbound : ∀ᵐ x ∂μ, ∀ y, ‖g x y‖ ≤ c₁ x + c₂ * ‖y‖ ^ (q₁.toReal / q₂.toReal)) :
    Continuous
      (nemytskiiLp g hg_meas hg_cont Fact.out hq₁_top Fact.out hq₂_top hc₁ hc₂ hbound) := by
  let N := nemytskiiLp g hg_meas hg_cont Fact.out hq₁_top Fact.out hq₂_top hc₁ hc₂ hbound
  have hq₁_ne : q₁ ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq₂_ne : q₂ ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp₁_pos : 0 < q₁.toReal := ENNReal.toReal_pos hq₁_ne hq₁_top
  have hp₂_pos : 0 < q₂.toReal := ENNReal.toReal_pos hq₂_ne hq₂_top
  rw [continuous_iff_seqContinuous]
  intro φ u hφ
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, hms_strict, hms_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hφ.comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  let w : ℕ → Lp E₁ q₁ μ := fun k ↦ φ (ns (ms k))
  have hw_lim : Tendsto w atTop (𝓝 u) := hφ.comp (hns.comp hms_strict.tendsto_atTop)
  have hN_ae : ∀ k, N (w k) =ᵐ[μ] fun x ↦ g x (w k x) := fun k ↦
    nemytskiiLp_ae_eq g hg_meas hg_cont Fact.out hq₁_top Fact.out hq₂_top hc₁ hc₂ hbound (w k)
  have hNu_ae : N u =ᵐ[μ] fun x ↦ g x (u x) :=
    nemytskiiLp_ae_eq g hg_meas hg_cont Fact.out hq₁_top Fact.out hq₂_top hc₁ hc₂ hbound u
  let f : ℕ → X → ℝ≥0∞ := fun k x ↦ ‖g x (w k x) - g x (u x)‖ₑ ^ q₂.toReal
  let H : ℕ → X → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal (4 ^ q₂.toReal) * (‖c₁ x‖ₑ ^ q₂.toReal +
      ENNReal.ofReal (c₂ ^ q₂.toReal) * (‖w k x‖ₑ ^ q₁.toReal + ‖u x‖ₑ ^ q₁.toReal))
  let Hlim : X → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (4 ^ q₂.toReal) * (‖c₁ x‖ₑ ^ q₂.toReal +
      ENNReal.ofReal (c₂ ^ q₂.toReal) * (‖u x‖ₑ ^ q₁.toReal + ‖u x‖ₑ ^ q₁.toReal))
  have hf_meas : ∀ k, AEMeasurable (f k) μ := fun k ↦
    ((aestronglyMeasurable_comp_of_caratheodory hg_meas hg_cont (w k)).sub
      (aestronglyMeasurable_comp_of_caratheodory hg_meas hg_cont u)).eNorm.pow_const q₂.toReal
  have hH_meas : ∀ k, AEMeasurable (H k) μ := fun k ↦
    AEMeasurable.const_mul
      ((hc₁.aestronglyMeasurable.eNorm.pow_const q₂.toReal).add
        (AEMeasurable.const_mul
          (((Lp.aestronglyMeasurable (w k)).eNorm.pow_const q₁.toReal).add
            ((Lp.aestronglyMeasurable u).eNorm.pow_const q₁.toReal))
          (ENNReal.ofReal (c₂ ^ q₂.toReal))))
      (ENNReal.ofReal (4 ^ q₂.toReal))
  have hf_le_H : ∀ k, f k ≤ᵐ[μ] H k := fun k ↦ by
    filter_upwards [hbound] with x hx
    have htri : ‖g x (w k x) - g x (u x)‖ ≤
        2 * ‖c₁ x‖ + c₂ * ‖w k x‖ ^ (q₁.toReal / q₂.toReal) +
          c₂ * ‖u x‖ ^ (q₁.toReal / q₂.toReal) := by
      have h1 := hx (w k x)
      have h2 := hx (u x)
      have hc1_le : c₁ x ≤ ‖c₁ x‖ := Real.le_norm_self (c₁ x)
      linarith [norm_sub_le (g x (w k x)) (g x (u x))]
    have hrpow := (Real.rpow_le_rpow (norm_nonneg _) htri hp₂_pos.le).trans
      (rpow_two_mul_add_le (norm_nonneg _) (by positivity) (by positivity) hp₂_pos.le)
    rw [Real.mul_rpow hc₂ (by positivity), Real.mul_rpow hc₂ (by positivity),
      ← Real.rpow_mul (norm_nonneg (w k x)), ← Real.rpow_mul (norm_nonneg (u x)),
      div_mul_cancel₀ _ hp₂_pos.ne'] at hrpow
    calc f k x
        = ENNReal.ofReal (‖g x (w k x) - g x (u x)‖ ^ q₂.toReal) := by
          dsimp only [f]
          rw [← ofReal_norm (g x (w k x) - g x (u x)),
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₂_pos.le]
      _ ≤ ENNReal.ofReal (4 ^ q₂.toReal *
            (‖c₁ x‖ ^ q₂.toReal + c₂ ^ q₂.toReal * ‖w k x‖ ^ q₁.toReal +
              c₂ ^ q₂.toReal * ‖u x‖ ^ q₁.toReal)) := ENNReal.ofReal_le_ofReal hrpow
      _ = H k x := by
          dsimp only [H]
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (c₁ x)) hp₂_pos.le,
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (w k x)) hp₁_pos.le,
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (u x)) hp₁_pos.le,
            ofReal_norm (c₁ x), ofReal_norm (w k x), ofReal_norm (u x)]
          ring
  have hliminf_eq : ∀ᵐ x ∂μ, Hlim x = liminf (fun k ↦ H k x - f k x) atTop := by
    filter_upwards [hg_cont, hms_ae] with x hx_cont hx_w
    change Tendsto (fun k ↦ w k x) atTop (𝓝 (u x)) at hx_w
    have hf_lim : Tendsto (fun k ↦ f k x) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ g x (w k x) - g x (u x)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using
          (hx_cont.continuousAt.tendsto.comp hx_w).sub_const (g x (u x))
      simpa [f, ENNReal.zero_rpow_of_pos hp₂_pos] using hsub.eNorm.ennrpow_const q₂.toReal
    have hH_lim : Tendsto (fun k ↦ H k x) atTop (𝓝 (Hlim x)) :=
      ENNReal.Tendsto.const_mul
        (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
          ((hx_w.eNorm.ennrpow_const q₁.toReal).add_const _) (Or.inr ENNReal.ofReal_ne_top)))
        (Or.inr ENNReal.ofReal_ne_top)
    have hH_ne_top : Hlim x ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
        ⟨ENNReal.rpow_ne_top_of_nonneg hp₂_pos.le eNorm_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
            ⟨ENNReal.rpow_ne_top_of_nonneg hp₁_pos.le eNorm_ne_top,
              ENNReal.rpow_ne_top_of_nonneg hp₁_pos.le eNorm_ne_top⟩)⟩)
    have hdiff_lim : Tendsto (fun k ↦ H k x - f k x) atTop (𝓝 (Hlim x)) := by
      simpa only [tsub_zero] using ENNReal.Tendsto.sub hH_lim hf_lim (Or.inl hH_ne_top)
    exact hdiff_lim.liminf_eq.symm
  have hfatou : ∫⁻ x, Hlim x ∂μ ≤ liminf (fun k ↦ ∫⁻ x, (H k x - f k x) ∂μ) atTop := by
    rw [lintegral_congr_ae hliminf_eq]
    exact lintegral_liminf_le' fun k ↦ (hH_meas k).sub (hf_meas k)
  have hlint_c₁ : ∫⁻ x, ‖c₁ x‖ₑ ^ q₂.toReal ∂μ ≠ ∞ := by
    have heq : ∫⁻ x, ‖c₁ x‖ₑ ^ q₂.toReal ∂μ = ‖hc₁.toLp c₁‖ₑ ^ q₂.toReal := by
      rw [← lintegral_enorm_rpow_eq hq₂_ne hq₂_top (hc₁.toLp c₁)]
      exact lintegral_congr_ae (hc₁.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [heq]
    exact ENNReal.rpow_ne_top_of_nonneg hp₂_pos.le eNorm_ne_top
  have hlint_H₀_eq : ∀ z : Lp E₁ q₁ μ,
      ∫⁻ x, ENNReal.ofReal (4 ^ q₂.toReal) * (‖c₁ x‖ₑ ^ q₂.toReal +
        ENNReal.ofReal (c₂ ^ q₂.toReal) * (‖z x‖ₑ ^ q₁.toReal + ‖u x‖ₑ ^ q₁.toReal)) ∂μ =
      ENNReal.ofReal (4 ^ q₂.toReal) * ((∫⁻ x, ‖c₁ x‖ₑ ^ q₂.toReal ∂μ) +
        ENNReal.ofReal (c₂ ^ q₂.toReal) * (‖z‖ₑ ^ q₁.toReal + ‖u‖ₑ ^ q₁.toReal)) := fun z ↦ by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left' (hc₁.aestronglyMeasurable.eNorm.pow_const q₂.toReal),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left' ((Lp.aestronglyMeasurable z).eNorm.pow_const q₁.toReal),
      lintegral_enorm_rpow_eq hq₁_ne hq₁_top z, lintegral_enorm_rpow_eq hq₁_ne hq₁_top u]
  have hH_fin : ∀ z : Lp E₁ q₁ μ,
      ENNReal.ofReal (4 ^ q₂.toReal) * ((∫⁻ x, ‖c₁ x‖ₑ ^ q₂.toReal ∂μ) +
        ENNReal.ofReal (c₂ ^ q₂.toReal) * (‖z‖ₑ ^ q₁.toReal + ‖u‖ₑ ^ q₁.toReal)) ≠ ∞ := fun z ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hlint_c₁,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
        ⟨ENNReal.rpow_ne_top_of_nonneg hp₁_pos.le eNorm_ne_top,
          ENNReal.rpow_ne_top_of_nonneg hp₁_pos.le eNorm_ne_top⟩)⟩)
  have hlint_Hlim_top : ∫⁻ x, Hlim x ∂μ ≠ ∞ := (hlint_H₀_eq u) ▸ hH_fin u
  have hlint_H_top : ∀ k, ∫⁻ x, H k x ∂μ ≠ ∞ := fun k ↦ (hlint_H₀_eq (w k)) ▸ hH_fin (w k)
  have hlint_H_lim : Tendsto (fun k ↦ ∫⁻ x, H k x ∂μ) atTop (𝓝 (∫⁻ x, Hlim x ∂μ)) := by
    dsimp only [H, Hlim]
    simp_rw [hlint_H₀_eq (w _), hlint_H₀_eq u]
    exact ENNReal.Tendsto.const_mul
      (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
        ((hw_lim.eNorm.ennrpow_const q₁.toReal).add_const _) (Or.inr ENNReal.ofReal_ne_top)))
      (Or.inr ENNReal.ofReal_ne_top)
  have hlint_f_le : ∀ k, ∫⁻ x, f k x ∂μ ≤ ∫⁻ x, H k x ∂μ := fun k ↦ lintegral_mono_ae (hf_le_H k)
  have hlint_sub_eq : ∀ k, ∫⁻ x, (H k x - f k x) ∂μ = (∫⁻ x, H k x ∂μ) - (∫⁻ x, f k x ∂μ) :=
    fun k ↦ lintegral_sub' (hf_meas k) (ne_top_of_le_ne_top (hlint_H_top k) (hlint_f_le k))
      (hf_le_H k)
  simp_rw [hlint_sub_eq] at hfatou
  have hlimsup_zero : limsup (fun k ↦ ∫⁻ x, f k x ∂μ) atTop = 0 := by
    by_contra hne0
    obtain ⟨a, ha0, haL⟩ := exists_between (pos_iff_ne_zero.mpr hne0)
    have hfreq : ∃ᶠ k in atTop, (∫⁻ x, H k x ∂μ) - (∫⁻ x, f k x ∂μ) ≤
        (∫⁻ x, H k x ∂μ) - a :=
      (frequently_lt_of_lt_limsup (by isBoundedDefault) haL).mono fun k hk ↦
        tsub_le_tsub_left hk.le _
    have hsub_lim : Tendsto (fun k ↦ (∫⁻ x, H k x ∂μ) - a) atTop
        (𝓝 ((∫⁻ x, Hlim x ∂μ) - a)) :=
      ENNReal.Tendsto.sub hlint_H_lim tendsto_const_nhds (Or.inl hlint_Hlim_top)
    have hI_le : ∫⁻ x, Hlim x ∂μ ≤ (∫⁻ x, Hlim x ∂μ) - a :=
      hfatou.trans ((liminf_le_limsup_of_frequently_le hfreq).trans_eq hsub_lim.limsup_eq)
    have hI_pos : 0 < ∫⁻ x, Hlim x ∂μ :=
      (pos_iff_ne_zero.mpr hne0).trans_le
        ((limsup_le_limsup (Eventually.of_forall hlint_f_le)).trans_eq hlint_H_lim.limsup_eq)
    exact (ENNReal.sub_lt_self hlint_Hlim_top hI_pos.ne' ha0.ne').not_ge hI_le
  have hlint_f_lim : Tendsto (fun k ↦ ∫⁻ x, f k x ∂μ) atTop (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
      ((limsup_le_iff (by isBoundedDefault) (by isBoundedDefault)).mp hlimsup_zero.le ε hε).mono
        fun _ h ↦ h.le
  rw [tendsto_iff_edist_tendsto_0]
  change Tendsto (fun k ↦ edist (N (w k)) (N u)) atTop (𝓝 0)
  have hed_eq : (fun k ↦ edist (N (w k)) (N u)) =
      fun k ↦ (∫⁻ x, f k x ∂μ) ^ (1 / q₂.toReal) := by
    ext k
    calc edist (N (w k)) (N u)
        = (‖N (w k) - N u‖ₑ ^ q₂.toReal) ^ (1 / q₂.toReal) := by
          rw [eDist_eq_eNorm_sub, ← ENNReal.rpow_mul, mul_one_div_cancel hp₂_pos.ne',
            ENNReal.rpow_one]
      _ = (∫⁻ x, f k x ∂μ) ^ (1 / q₂.toReal) := by
          rw [← lintegral_enorm_rpow_eq hq₂_ne hq₂_top (N (w k) - N u)]
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (N (w k)) (N u), hN_ae k, hNu_ae] with x hsub h1 h2
          rw [hsub, Pi.sub_apply, h1, h2]
  rw [hed_eq]
  simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp₂_pos)] using
    hlint_f_lim.ennrpow_const (1 / q₂.toReal)

end CaratheodoryAndNemytskii

/-! ### Fréchet `C¹` differentiability of integral Nemytskii functionals on `L^q(μ; ℝ)` -/

section IntegralNemytskii

private lemma conjExponent_real_props {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    ENNReal.conjExponent q = ENNReal.ofReal (q.toReal / (q.toReal - 1)) ∧
      1 ≤ ENNReal.conjExponent q ∧ ENNReal.conjExponent q ≠ ∞ ∧
      q.toReal / (ENNReal.conjExponent q).toReal = q.toReal - 1 := by
  have hq_gt : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq1
  let _ : Fact (1 ≤ q) := ⟨hq1.le⟩
  have hne_top : ENNReal.conjExponent q ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent q) q).mpr hq1).ne
  have htoReal : (ENNReal.conjExponent q).toReal = q.toReal / (q.toReal - 1) :=
    (ENNReal.HolderConjugate.toReal (q := ENNReal.conjExponent q) hq_gt).conjugate_eq
  refine ⟨by rw [← htoReal, ENNReal.ofReal_toReal hne_top],
    ENNReal.HolderConjugate.one_le (ENNReal.conjExponent q) q, hne_top, ?_⟩
  rw [htoReal]
  field_simp [(zero_lt_one.trans hq_gt).ne', (sub_pos.mpr hq_gt).ne']

private lemma riemannStep_eval (n : ℕ) (f : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    (∑ k ∈ Finset.range (n + 1),
      (Ico ((k : ℝ) / ((n : ℝ) + 1)) (((k + 1 : ℕ) : ℝ) / ((n : ℝ) + 1))).indicator
        (fun _ ↦ f ((k : ℝ) / ((n : ℝ) + 1))) y) =
      f ((Nat.floor (((n : ℝ) + 1) * y) : ℝ) / ((n : ℝ) + 1)) := by
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have hy0 : 0 < y := hy.1
  let k₀ : ℕ := Nat.floor (N * y)
  have hk₀_lt : k₀ < n + 1 := Nat.floor_lt (by positivity) |>.mpr (by
    have : N * y < N * 1 := mul_lt_mul_of_pos_left hy.2 hN
    simpa [N] using this)
  have hk₀_Ico : y ∈ Ico ((k₀ : ℝ) / N) (((k₀ + 1 : ℕ) : ℝ) / N) := by
    refine ⟨(div_le_iff₀' hN).mpr (Nat.floor_le (by positivity)), (lt_div_iff₀' hN).mpr ?_⟩
    push_cast
    exact Nat.lt_floor_add_one (N * y)
  refine (Finset.sum_eq_single_of_mem k₀ (Finset.mem_range.mpr hk₀_lt) fun j _ hj ↦
    indicator_of_notMem (fun hj_mem ↦ ?_) _).trans (indicator_of_mem hk₀_Ico _)
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hj1 : (((j + 1 : ℕ) : ℝ) / N) ≤ (k₀ : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hN.le
    linarith [hj_mem.2, hk₀_Ico.1]
  · have hk1 : (((k₀ + 1 : ℕ) : ℝ) / N) ≤ (j : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hN.le
    linarith [hk₀_Ico.2, hj_mem.1]

private lemma aestronglyMeasurable_intervalIntegral_zero_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → ℝ → ℝ}
    (hg_meas : ∀ y, AEStronglyMeasurable (fun x ↦ g x y) μ)
    (hg_cont : ∀ᵐ x ∂μ, Continuous (g x)) :
    AEStronglyMeasurable (fun x ↦ ∫ y in (0 : ℝ)..1, g x y) μ := by
  let N : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let R : ℕ → X → ℝ := fun n x ↦
    ∑ k ∈ Finset.range (n + 1), (1 / N n) * g x ((k : ℝ) / N n)
  have hR_meas : ∀ n, AEStronglyMeasurable (R n) μ := fun n ↦
    (Finset.aestronglyMeasurable_sum (Finset.range (n + 1)) fun k _ ↦
      (hg_meas ((k : ℝ) / N n)).const_mul (1 / N n)).congr
      (Eventually.of_forall fun x ↦ by simp only [R, Finset.sum_apply])
  refine aestronglyMeasurable_of_tendsto_ae
    (g := fun x ↦ ∫ y in (0 : ℝ)..1, g x y) atTop hR_meas ?_
  filter_upwards [hg_cont] with x hcont
  let φ : ℕ → ℝ → ℝ := fun n y ↦
    ∑ k ∈ Finset.range (n + 1),
      (Ico ((k : ℝ) / N n) (((k + 1 : ℕ) : ℝ) / N n)).indicator (fun _ ↦ g x ((k : ℝ) / N n)) y
  have hR_eq : ∀ n, R n x = ∫ y in (0 : ℝ)..1, φ n y := fun n ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hint_k : ∀ k ∈ Finset.range (n + 1),
        IntegrableOn (fun y ↦ (Ico ((k : ℝ) / N n) (((k + 1 : ℕ) : ℝ) / N n)).indicator
          (fun _ ↦ g x ((k : ℝ) / N n)) y) (Ioc 0 1) := fun k _ ↦
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ico
    have hsum_int : ∫ y in Ioc 0 1, φ n y =
        ∑ k ∈ Finset.range (n + 1), ∫ y in Ioc 0 1,
          (Ico ((k : ℝ) / N n) (((k + 1 : ℕ) : ℝ) / N n)).indicator
            (fun _ ↦ g x ((k : ℝ) / N n)) y := by
      simpa only [φ] using integral_finsetSum (Finset.range (n + 1)) hint_k
    rw [hsum_int]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k + 1 ≤ n + 1 := Finset.mem_range.mp hk
    have hN_pos : 0 < N n := by positivity
    let a : ℝ := (k : ℝ) / N n
    let b : ℝ := ((k + 1 : ℕ) : ℝ) / N n
    have ha0 : 0 ≤ a := by positivity
    have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_pos.le
    have hb1 : b ≤ 1 := (div_le_one hN_pos).mpr (by dsimp only [N]; exact_mod_cast hk_le)
    rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      setIntegral_const, smul_eq_mul]
    have hvol : volume (Ico a b ∩ Ioc 0 1) = ENNReal.ofReal (b - a) := by
      have h1 : Ioo a b ⊆ Ico a b ∩ Ioc 0 1 := fun y hy ↦
        ⟨⟨hy.1.le, hy.2⟩, ⟨ha0.trans_lt hy.1, hy.2.le.trans hb1⟩⟩
      have h2 : Ico a b ∩ Ioc 0 1 ⊆ Icc a b := fun y hy ↦ ⟨hy.1.1, hy.1.2.le⟩
      exact le_antisymm ((measure_mono h2).trans_eq Real.volume_Icc)
        (Real.volume_Ioo.symm.trans_le (measure_mono h1))
    rw [Measure.real, hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    have hdiff : b - a = 1 / N n := by
      dsimp only [a, b]; push_cast; field_simp [hN_pos.ne']; ring
    rw [hdiff]
  simp_rw [hR_eq, intervalIntegral.integral_of_le zero_le_one]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := g x) (s := Icc (0 : ℝ) 1) hcont.continuousOn
  have hφ_meas : ∀ n, AEStronglyMeasurable (φ n) (volume.restrict (Ioc 0 1)) := fun n ↦
    (Finset.aestronglyMeasurable_sum (Finset.range (n + 1))
      (f := fun (k : ℕ) (y : ℝ) ↦ (Ico ((k : ℝ) / N n) (((k + 1 : ℕ) : ℝ) / N n)).indicator
        (fun _ ↦ g x ((k : ℝ) / N n)) y)
      fun k _ ↦ aestronglyMeasurable_const.indicator measurableSet_Ico).congr
      (Eventually.of_forall fun y ↦ by simp only [φ, Finset.sum_apply])
  have hIoo : ∀ᵐ y ∂volume.restrict (Ioc 0 1), y ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hdiff_null : volume (Ioc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1) = 0 := by
      have hsub : Ioc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1 ⊆ {1} := fun y ⟨hy1, hy2⟩ ↦
        mem_singleton_iff.mpr (le_antisymm hy1.2 (not_lt.mp fun hlt ↦ hy2 ⟨hy1.1, hlt⟩))
      exact measure_mono_null hsub Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr hdiff_null] with y hy hyIoc
    exact by_contra fun hyIoo ↦ hy ⟨hyIoc, hyIoo⟩
  have hφ_bound : ∀ n, ∀ᵐ y ∂volume.restrict (Ioc 0 1), ‖φ n y‖ ≤ max M 0 := fun n ↦
    hIoo.mono fun y hy ↦ by
      have hpt : φ n y = g x ((Nat.floor (N n * y) : ℝ) / N n) := riemannStep_eval n (g x) hy
      rw [hpt]
      have hN_pos : 0 < N n := by positivity
      have hy0 : 0 < y := hy.1
      have hk₀_le : Nat.floor (N n * y) ≤ n :=
        Nat.lt_succ_iff.mp (Nat.floor_lt (by positivity) |>.mpr
          (by have : N n * y < N n * 1 := mul_lt_mul_of_pos_left hy.2 hN_pos; simpa [N] using this))
      have hz_Icc : (Nat.floor (N n * y) : ℝ) / N n ∈ Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, (div_le_one hN_pos).mpr ?_⟩
        dsimp only [N] at hk₀_le ⊢
        exact_mod_cast hk₀_le.trans (Nat.le_succ n)
      exact (hM _ hz_Icc).trans (le_max_left M 0)
  have hφ_lim : ∀ᵐ y ∂volume.restrict (Ioc 0 1), Tendsto (fun n ↦ φ n y) atTop (𝓝 (g x y)) :=
    hIoo.mono fun y hy ↦ by
      have hpt : ∀ n, φ n y = g x ((Nat.floor (N n * y) : ℝ) / N n) :=
        fun n ↦ riemannStep_eval n (g x) hy
      simp_rw [hpt]
      refine hcont.continuousAt.tendsto.comp ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
      have hN_pos : 0 < N n := by positivity
      have hy0 : 0 < y := hy.1
      have hfl1 : (Nat.floor (N n * y) : ℝ) ≤ N n * y := Nat.floor_le (by positivity)
      have hfl2 : N n * y < (Nat.floor (N n * y) : ℝ) + 1 := Nat.lt_floor_add_one (N n * y)
      rw [Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀' hN_pos).mpr hfl1)),
        sub_le_iff_le_add]
      dsimp only [N] at hN_pos hfl2 ⊢
      rw [← add_div, le_div_iff₀' hN_pos]
      linarith
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ max M 0) hφ_meas
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hφ_bound hφ_lim

private lemma aestronglyMeasurable_intervalIntegral_zero_right {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ → ℝ}
    (hf_meas : ∀ s, AEStronglyMeasurable (fun x ↦ f x s) μ)
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x)) (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ ∫ s in (0 : ℝ)..t, f x s) μ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : X ↦ (0 : ℝ)) μ)
  have heq : (fun x ↦ ∫ s in (0 : ℝ)..t, f x s) =
      fun x ↦ t * ∫ y in (0 : ℝ)..1, f x (t * y) := by
    ext x
    have h := intervalIntegral.integral_comp_mul_left (f x) ht (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    calc ∫ s in (0 : ℝ)..t, f x s
        = t * (t⁻¹ * ∫ s in (0 : ℝ)..t, f x s) := by
          rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
      _ = t * ∫ y in (0 : ℝ)..1, f x (t * y) := by rw [h]
  rw [heq]
  have hcont_mul : ∀ᵐ x ∂μ, Continuous (fun y : ℝ ↦ f x (t * y)) :=
    hf_cont.mono fun x hx ↦
      hx.comp (continuous_const.mul (continuous_id : Continuous (fun y : ℝ ↦ y)))
  exact (aestronglyMeasurable_intervalIntegral_zero_one (fun y ↦ hf_meas (t * y))
    hcont_mul).const_mul t

private lemma abs_primitive_sub_le_of_nonneg {F f : ℝ → ℝ} {a₁ a₂ q : ℝ} (hq : 1 < q)
    (hderiv : ∀ s, HasDerivAt F (f s) s) (hf_cont : Continuous f)
    (hbound : ∀ s, |f s| ≤ a₁ + a₂ * |s| ^ (q - 1)) {t : ℝ} (ht : 0 ≤ t) :
    |F t - F 0| ≤ a₁ * t + (a₂ / q) * t ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hftc : F t - F 0 = ∫ s in (0 : ℝ)..t, f s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hf_cont.intervalIntegrable 0 t)).symm
  rw [hftc]
  have habs_le : |∫ s in (0 : ℝ)..t, f s| ≤ ∫ s in (0 : ℝ)..t, |f s| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := f) ht
  have hint_pow : IntervalIntegrable (fun s : ℝ ↦ s ^ (q - 1)) volume 0 t :=
    ((continuousOn_id : ContinuousOn (fun s : ℝ ↦ s) (uIcc 0 t)).rpow_const fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; exact Or.inr (sub_pos.mpr hq).le).intervalIntegrable
  have hint_dom : IntervalIntegrable (fun s : ℝ ↦ a₁ + a₂ * s ^ (q - 1)) volume 0 t :=
    intervalIntegrable_const.add (hint_pow.const_mul a₂)
  have hmono : ∫ s in (0 : ℝ)..t, |f s| ≤ ∫ s in (0 : ℝ)..t, (a₁ + a₂ * s ^ (q - 1)) := by
    refine intervalIntegral.integral_mono_on ht (hf_cont.abs.intervalIntegrable 0 t) hint_dom
      fun s hs ↦ ?_
    simpa only [abs_of_nonneg hs.1] using hbound s
  have heval : ∫ s in (0 : ℝ)..t, (a₁ + a₂ * s ^ (q - 1)) = a₁ * t + (a₂ / q) * t ^ q := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint_pow.const_mul a₂),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t a₁,
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < q - 1)),
      Real.zero_rpow (by linarith : (q - 1) + 1 ≠ 0), sub_zero]
    have hq_eq : (q - 1) + 1 = q := by ring
    rw [hq_eq]
    ring
  exact habs_le.trans (hmono.trans_eq heval)

private lemma abs_primitive_le {F f : ℝ → ℝ} {a₁ a₂ q : ℝ} (hq : 1 < q)
    (hderiv : ∀ s, HasDerivAt F (f s) s) (hf_cont : Continuous f)
    (hbound : ∀ s, |f s| ≤ a₁ + a₂ * |s| ^ (q - 1)) (t : ℝ) :
    |F t| ≤ |F 0| + a₁ * |t| + (a₂ / q) * |t| ^ q := by
  have hsub : |F t - F 0| ≤ a₁ * |t| + (a₂ / q) * |t| ^ q := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      exact abs_primitive_sub_le_of_nonneg hq hderiv hf_cont hbound ht
    · have hG : ∀ s, HasDerivAt (fun r ↦ F (-r)) (-f (-s)) s := fun s ↦ by
        simpa only [Function.comp_def, mul_neg, mul_one] using
          (hderiv (-s)).comp s (hasDerivAt_neg s)
      have hg_cont : Continuous (fun r ↦ -f (-r)) := hf_cont.comp continuous_neg |>.neg
      have hg_bound : ∀ s, |-f (-s)| ≤ a₁ + a₂ * |s| ^ (q - 1) := fun s ↦ by
        simpa only [abs_neg] using hbound (-s)
      have hstep := abs_primitive_sub_le_of_nonneg hq hG hg_cont hg_bound (neg_nonneg.mpr ht)
      simpa only [neg_zero, neg_neg, abs_of_nonpos ht] using hstep
  have htri : |F t| ≤ |F 0| + |F t - F 0| := by
    calc |F t| = |F 0 + (F t - F 0)| := by ring_nf
      _ ≤ |F 0| + |F t - F 0| := abs_add_le _ _
  linarith

private lemma hasFDerivAt_of_continuous_gateaux {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Φ : V → ℝ} {L : V → V →L[ℝ] ℝ} (hL_cont : Continuous L)
    (hline : ∀ u h : V, HasDerivAt (fun t : ℝ ↦ Φ (u + t • h)) (L u h) 0) (u : V) :
    HasFDerivAt Φ (L u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hL_cont.continuousAt (x := u)) ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hderiv_s : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ Φ (u + t • h)) (L (u + s • h) h) s := fun s ↦ by
    let g : ℝ → ℝ := fun r ↦ Φ ((u + s • h) + r • h)
    let τ : ℝ → ℝ := fun t ↦ t - s
    have hshift : (fun t : ℝ ↦ Φ (u + t • h)) = g ∘ τ := by
      ext t; simp only [g, τ, Function.comp_apply, sub_smul]; congr 1; abel
    rw [hshift]
    have hsub0 : HasDerivAt τ 1 s := (hasDerivAt_id s).sub_const s
    have hd : HasDerivAt g (L (u + s • h) h) (τ s) := by
      simpa only [g, τ, sub_self] using hline (u + s • h) h
    exact (hd.comp s hsub0).congr_deriv (mul_one _)
  have hcont_s : Continuous (fun s : ℝ ↦ L (u + s • h) h) :=
    ((hL_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const)
  have hftc : ∫ s in (0 : ℝ)..1, L (u + s • h) h = Φ (u + h) - Φ u := by
    simpa only [one_smul, zero_smul, add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_s s)
        (hcont_s.intervalIntegrable 0 1)
  have hconst : ∫ _ in (0 : ℝ)..1, L u h = L u h := by simp
  have hdiff_int : Φ (u + h) - Φ u - L u h = ∫ s in (0 : ℝ)..1, (L (u + s • h) - L u) h := by
    rw [← hftc, ← hconst, ← intervalIntegral.integral_sub
      (hcont_s.intervalIntegrable 0 1) intervalIntegrable_const]
    rfl
  have hle_const : ∀ s ∈ Icc (0 : ℝ) 1, ‖(L (u + s • h) - L u) h‖ ≤ ε * ‖h‖ := fun s hs ↦ by
    have hdist_s : dist (u + s • h) u < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) hs.2).trans_lt hh
    have hL_le : ‖L (u + s • h) - L u‖ ≤ ε :=
      (dist_eq_norm (L (u + s • h)) (L u) ▸ hδ hdist_s).le
    exact (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_right hL_le (norm_nonneg h))
  rw [Real.norm_eq_abs, hdiff_int, ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun s hs ↦ hle_const s (Ioc_subset_Icc_self hs))
    intervalIntegrable_const).trans_eq (by simp)

private lemma contDiff_one_of_hasFDerivAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Φ : V → ℝ} {L : V → V →L[ℝ] ℝ} (hL_cont : Continuous L)
    (hderiv : ∀ u : V, HasFDerivAt Φ (L u) u) :
    ContDiff ℝ 1 Φ :=
  contDiff_one_iff_fderiv.mpr ⟨fun u ↦ (hderiv u).differentiableAt,
    by simpa only [show fderiv ℝ Φ = L from funext fun u ↦ (hderiv u).fderiv] using hL_cont⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Integrability of Nemytskii primitives.** For `1 < q < ∞` and `q' = q / (q - 1)`, if
`∂_t F(x, t) = f(x, t)` with `f` Carathéodory, `F(·, 0) ∈ L¹(μ)`, and
`|f(x, t)| ≤ a₁(x) + a₂ |t|^{q - 1}` with `a₁ ∈ L^{q'}(μ)` and `0 ≤ a₂`, then
`x ↦ F(x, u(x))` is `μ`-integrable for every `u ∈ L^q(μ; ℝ)`. -/
theorem integrable_nemytskii_primitive {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {F f : X → ℝ → ℝ}
    (hF_deriv : ∀ᵐ x ∂μ, ∀ t, HasDerivAt (F x) (f x t) t)
    (hf_meas : ∀ t, AEStronglyMeasurable (fun x ↦ f x t) μ)
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    (hF0_int : Integrable (fun x ↦ F x 0) μ)
    {a₁ : X → ℝ} (ha₁ : MemLp a₁ (ENNReal.ofReal (q.toReal / (q.toReal - 1))) μ)
    {a₂ : ℝ} (_ha₂ : 0 ≤ a₂)
    (hf_bound : ∀ᵐ x ∂μ, ∀ t, |f x t| ≤ a₁ x + a₂ * |t| ^ (q.toReal - 1))
    (u : Lp ℝ q μ) :
    Integrable (fun x ↦ F x (u x)) μ := by
  have hq_gt : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq1
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  let _ : Fact (1 ≤ q) := ⟨hq1.le⟩
  obtain ⟨hq'_conj, -, -, -⟩ := conjExponent_real_props hq1 hq_top
  have hF_meas_t : ∀ t : ℝ, AEStronglyMeasurable (fun x ↦ F x t) μ := fun t ↦ by
    have hae : (fun x ↦ F x t) =ᵐ[μ] fun x ↦ F x 0 + ∫ s in (0 : ℝ)..t, f x s := by
      filter_upwards [hF_deriv, hf_cont] with x hx_d hx_c
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx_d s)
        (hx_c.intervalIntegrable 0 t)]
    exact (hF0_int.aestronglyMeasurable.add
      (aestronglyMeasurable_intervalIntegral_zero_right hf_meas hf_cont t)).congr hae.symm
  refine ((hF0_int.norm.add ((hq'_conj ▸ ha₁).integrable_mul (Lp.memLp u).norm)).add
    (((Lp.memLp u).integrable_norm_rpow hq0 hq_top).const_mul (a₂ / q.toReal))).mono'
    (aestronglyMeasurable_comp_of_caratheodory hF_meas_t
      (hF_deriv.mono fun _ hx ↦ continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt) u)
    ?_
  filter_upwards [hF_deriv, hf_cont, hf_bound] with x hx_d hx_c hx_b
  rw [Real.norm_eq_abs]
  exact abs_primitive_le hq_gt hx_d hx_c hx_b (u x)

private def nemytskiiDerivLp {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (f : X → ℝ → ℝ) (hf_meas : ∀ t, AEStronglyMeasurable (fun x ↦ f x t) μ)
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    {a₁ : X → ℝ} (ha₁ : MemLp a₁ (ENNReal.ofReal (q.toReal / (q.toReal - 1))) μ)
    {a₂ : ℝ} (ha₂ : 0 ≤ a₂)
    (hf_bound : ∀ᵐ x ∂μ, ∀ t, |f x t| ≤ a₁ x + a₂ * |t| ^ (q.toReal - 1))
    (u : Lp ℝ q μ) : Lp ℝ (ENNReal.conjExponent q) μ :=
  have h := conjExponent_real_props hq1 hq_top
  nemytskiiLp f hf_meas hf_cont Fact.out hq_top h.2.1 h.2.2.1 (h.1 ▸ ha₁) ha₂
    (by simpa only [Real.norm_eq_abs, h.2.2.2] using hf_bound) u

private lemma nemytskiiDerivLp_ae_eq {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (f : X → ℝ → ℝ) (hf_meas : ∀ t, AEStronglyMeasurable (fun x ↦ f x t) μ)
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    {a₁ : X → ℝ} (ha₁ : MemLp a₁ (ENNReal.ofReal (q.toReal / (q.toReal - 1))) μ)
    {a₂ : ℝ} (ha₂ : 0 ≤ a₂)
    (hf_bound : ∀ᵐ x ∂μ, ∀ t, |f x t| ≤ a₁ x + a₂ * |t| ^ (q.toReal - 1))
    (u : Lp ℝ q μ) :
    nemytskiiDerivLp hq1 hq_top f hf_meas hf_cont ha₁ ha₂ hf_bound u =ᵐ[μ] fun x ↦ f x (u x) :=
  have h := conjExponent_real_props hq1 hq_top
  nemytskiiLp_ae_eq f hf_meas hf_cont Fact.out hq_top h.2.1 h.2.2.1 (h.1 ▸ ha₁) ha₂
    (by simpa only [Real.norm_eq_abs, h.2.2.2] using hf_bound) u

private lemma continuous_nemytskiiDerivLp {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q)
    (hq_top : q ≠ ∞) (f : X → ℝ → ℝ) (hf_meas : ∀ t, AEStronglyMeasurable (fun x ↦ f x t) μ)
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    {a₁ : X → ℝ} (ha₁ : MemLp a₁ (ENNReal.ofReal (q.toReal / (q.toReal - 1))) μ)
    {a₂ : ℝ} (ha₂ : 0 ≤ a₂)
    (hf_bound : ∀ᵐ x ∂μ, ∀ t, |f x t| ≤ a₁ x + a₂ * |t| ^ (q.toReal - 1)) :
    let _ : Fact (1 ≤ ENNReal.conjExponent q) :=
      ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent q) q⟩
    Continuous (nemytskiiDerivLp hq1 hq_top f hf_meas hf_cont ha₁ ha₂ hf_bound) := by
  intro _
  obtain ⟨hq'_conj, -, hq'_top, hexp⟩ := conjExponent_real_props hq1 hq_top
  exact continuous_nemytskiiLp f hf_meas hf_cont hq_top hq'_top (hq'_conj ▸ ha₁) ha₂
    (by simpa only [Real.norm_eq_abs, hexp] using hf_bound)

/-- The integral Nemytskii functional `J(u) = ∫ x, F x (u x) ∂μ` on `Lp ℝ q μ`. -/
def integralNemytskii (F : X → ℝ → ℝ) {q : ℝ≥0∞} (u : Lp ℝ q μ) : ℝ :=
  ∫ x, F x (u x) ∂μ

/-- Definitional unfolding of `integralNemytskii F u`. -/
theorem integralNemytskii_def (F : X → ℝ → ℝ) {q : ℝ≥0∞} (u : Lp ℝ q μ) :
    integralNemytskii F u = ∫ x, F x (u x) ∂μ := by rfl

/-- The Fréchet derivative of `integralNemytskii F` at `u : Lp ℝ q μ` (`1 < q < ∞`), defined via
Hölder pairing with the `L^{q / (q - 1)}(μ)` Nemytskii image `f(·, u(·))`. -/
def integralNemytskiiFDeriv {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (f : X → ℝ → ℝ)
    (hf_meas : ∀ t, AEStronglyMeasurable (fun x ↦ f x t) μ)
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    {a₁ : X → ℝ} (ha₁ : MemLp a₁ (ENNReal.ofReal (q.toReal / (q.toReal - 1))) μ)
    {a₂ : ℝ} (ha₂ : 0 ≤ a₂)
    (hf_bound : ∀ᵐ x ∂μ, ∀ t, |f x t| ≤ a₁ x + a₂ * |t| ^ (q.toReal - 1))
    (u : Lp ℝ q μ) : Lp ℝ q μ →L[ℝ] ℝ :=
  let _ : Fact (1 ≤ ENNReal.conjExponent q) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent q) q⟩
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.conjExponent q) q)
    (nemytskiiDerivLp hq1 hq_top f hf_meas hf_cont ha₁ ha₂ hf_bound u)

/-- Integral evaluation `integralNemytskiiFDeriv ... u v = ∫ x, f x (u x) * v x ∂μ`. -/
@[simp, grind =] theorem integralNemytskiiFDeriv_apply {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq1 : 1 < q) (hq_top : q ≠ ∞) (f : X → ℝ → ℝ)
    (hf_meas : ∀ t, AEStronglyMeasurable (fun x ↦ f x t) μ)
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    {a₁ : X → ℝ} (ha₁ : MemLp a₁ (ENNReal.ofReal (q.toReal / (q.toReal - 1))) μ)
    {a₂ : ℝ} (ha₂ : 0 ≤ a₂)
    (hf_bound : ∀ᵐ x ∂μ, ∀ t, |f x t| ≤ a₁ x + a₂ * |t| ^ (q.toReal - 1))
    (u v : Lp ℝ q μ) :
    integralNemytskiiFDeriv hq1 hq_top f hf_meas hf_cont ha₁ ha₂ hf_bound u v =
      ∫ x, f x (u x) * v x ∂μ := by
  let _ : Fact (1 ≤ ENNReal.conjExponent q) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent q) q⟩
  rw [integralNemytskiiFDeriv, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [nemytskiiDerivLp_ae_eq hq1 hq_top f hf_meas hf_cont ha₁ ha₂ hf_bound u]
    with x hx
  simp [hx]

/-- **Norm continuity of the Fréchet derivative `u ↦ integralNemytskiiFDeriv ... u`** into
`StrongDual ℝ (Lp ℝ q μ)` (`1 < q < ∞`). -/
theorem continuous_integralNemytskiiFDeriv {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq1 : 1 < q) (hq_top : q ≠ ∞) (f : X → ℝ → ℝ)
    (hf_meas : ∀ t, AEStronglyMeasurable (fun x ↦ f x t) μ)
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    {a₁ : X → ℝ} (ha₁ : MemLp a₁ (ENNReal.ofReal (q.toReal / (q.toReal - 1))) μ)
    {a₂ : ℝ} (ha₂ : 0 ≤ a₂)
    (hf_bound : ∀ᵐ x ∂μ, ∀ t, |f x t| ≤ a₁ x + a₂ * |t| ^ (q.toReal - 1)) :
    Continuous (integralNemytskiiFDeriv hq1 hq_top f hf_meas hf_cont ha₁ ha₂ hf_bound) := by
  let _ : Fact (1 ≤ ENNReal.conjExponent q) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent q) q⟩
  exact ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.conjExponent q) q).continuous.comp
    (continuous_nemytskiiDerivLp hq1 hq_top f hf_meas hf_cont ha₁ ha₂ hf_bound)

/-- **Directional Gâteaux derivative of `integralNemytskii F`** along `s ↦ u + s • h` at any
`t : ℝ` (`1 < q < ∞`). -/
theorem hasDerivAt_integralNemytskii_line {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {F f : X → ℝ → ℝ}
    (hF_deriv : ∀ᵐ x ∂μ, ∀ s, HasDerivAt (F x) (f x s) s)
    (hf_meas : ∀ s, AEStronglyMeasurable (fun x ↦ f x s) μ)
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    (hF0_int : Integrable (fun x ↦ F x 0) μ)
    {a₁ : X → ℝ} (ha₁ : MemLp a₁ (ENNReal.ofReal (q.toReal / (q.toReal - 1))) μ)
    {a₂ : ℝ} (ha₂ : 0 ≤ a₂)
    (hf_bound : ∀ᵐ x ∂μ, ∀ s, |f x s| ≤ a₁ x + a₂ * |s| ^ (q.toReal - 1))
    (u h : Lp ℝ q μ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ integralNemytskii F (u + s • h))
      (integralNemytskiiFDeriv hq1 hq_top f hf_meas hf_cont ha₁ ha₂ hf_bound (u + t • h) h) t := by
  have hq_gt : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq1
  obtain ⟨hq'_conj, hq'_le, hq'_top, hexp⟩ := conjExponent_real_props hq1 hq_top
  have hF_meas_s : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ F x s) μ := fun s ↦ by
    have hae : (fun x ↦ F x s) =ᵐ[μ] fun x ↦ F x 0 + ∫ r in (0 : ℝ)..s, f x r := by
      filter_upwards [hF_deriv, hf_cont] with x hx_d hx_c
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hx_d r)
        (hx_c.intervalIntegrable 0 s)]
    exact (hF0_int.aestronglyMeasurable.add
      (aestronglyMeasurable_intervalIntegral_zero_right hf_meas hf_cont s)).congr hae.symm
  have hF_cont : ∀ᵐ x ∂μ, Continuous (F x) :=
    hF_deriv.mono fun _ hx ↦ continuous_iff_continuousAt.mpr fun s ↦ (hx s).continuousAt
  let G : ℝ → X → ℝ := fun s x ↦ F x (u x + s * h x)
  let G' : ℝ → X → ℝ := fun s x ↦ f x (u x + s * h x) * h x
  let M : ℝ := |t| + 1
  let bound : X → ℝ := fun x ↦ (a₁ x + a₂ * (|u x| + M * |h x|) ^ (q.toReal - 1)) * |h x|
  have hline_eq : (fun s : ℝ ↦ integralNemytskii F (u + s • h)) =
      fun s : ℝ ↦ ∫ x, G s x ∂μ := funext fun s ↦ by
    rw [integralNemytskii]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u (s • h), Lp.coeFn_smul s h] with x hadd hsm
    simp only [G, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
  have hG_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (G s) μ :=
    Eventually.of_forall fun s ↦ aestronglyMeasurable_comp_of_caratheodory_ae hF_meas_s hF_cont
      ((Lp.aestronglyMeasurable u).add ((Lp.aestronglyMeasurable h).const_mul s))
  have hG_int : Integrable (G t) μ := by
    refine (integrable_nemytskii_primitive hq1 hq_top hF_deriv hf_meas hf_cont hF0_int ha₁ ha₂
      hf_bound (u + t • h)).congr ?_
    filter_upwards [Lp.coeFn_add u (t • h), Lp.coeFn_smul t h] with x hadd hsm
    simp only [G, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
  have hG'_meas : AEStronglyMeasurable (G' t) μ :=
    (aestronglyMeasurable_comp_of_caratheodory_ae hf_meas hf_cont
      ((Lp.aestronglyMeasurable u).add ((Lp.aestronglyMeasurable h).const_mul t))).mul
      (Lp.aestronglyMeasurable h)
  have hbound_int : Integrable bound μ := by
    let w : Lp ℝ q μ :=
      ((Lp.memLp u).norm.add ((Lp.memLp h).norm.const_mul M)).toLp
        (fun x ↦ |u x| + M * |h x|)
    have hw_ae : w =ᵐ[μ] fun x ↦ |u x| + M * |h x| := MemLp.coeFn_toLp _
    have hmem_w : MemLp (fun x ↦ a₁ x + a₂ * ‖w x‖ ^ (q.toReal / (ENNReal.conjExponent q).toReal))
        (ENNReal.conjExponent q) μ :=
      (hq'_conj ▸ ha₁).add ((memLp_norm_rpow_div Fact.out hq_top hq'_le hq'_top w).const_mul a₂)
    have hdom_conj : MemLp (fun x ↦ a₁ x + a₂ * (|u x| + M * |h x|) ^ (q.toReal - 1))
        (ENNReal.conjExponent q) μ := by
      have hM_nn : 0 ≤ M := by positivity
      refine hmem_w.ae_eq (hw_ae.mono fun x hx ↦ ?_)
      rw [hx, Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hM_nn (abs_nonneg _))),
        hexp]
    exact hdom_conj.integrable_mul (Lp.memLp h).norm
  have hdiff : ∀ᵐ x ∂μ, ∀ s ∈ ball t 1, HasDerivAt (G · x) (G' s x) s :=
    hF_deriv.mono fun x hx s _ ↦ by
      have hpath : HasDerivAt (fun r : ℝ ↦ u x + r * h x) (h x) s := by
        simpa using ((hasDerivAt_id s).mul_const (h x)).const_add (u x)
      exact (hx (u x + s * h x)).comp s hpath
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ ball t 1, ‖G' s x‖ ≤ bound x :=
    hf_bound.mono fun x hx s hs ↦ by
      have hs_le : |s| ≤ M := by
        have hst : |s - t| < 1 := mem_ball_iff_norm.mp hs
        linarith [abs_sub_abs_le_abs_sub s t]
      have harg_le : |u x + s * h x| ≤ |u x| + M * |h x| := by
        calc |u x + s * h x| ≤ |u x| + |s * h x| := abs_add_le _ _
          _ = |u x| + |s| * |h x| := by rw [abs_mul]
          _ ≤ |u x| + M * |h x| := by gcongr
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hx _).trans (by gcongr)) (abs_nonneg _)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t zero_lt_one)
    hG_meas hG_int hG'_meas hbound hbound_int hdiff).2
  rw [hline_eq]
  refine hres.congr_deriv ?_
  rw [integralNemytskiiFDeriv_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u (t • h), Lp.coeFn_smul t h] with x hadd hsm
  simp only [G', hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]

/-- **Fréchet differentiability of `integralNemytskii F` on `Lp ℝ q μ` (`1 < q < ∞`).** -/
theorem hasFDerivAt_integralNemytskii {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {F f : X → ℝ → ℝ}
    (hF_deriv : ∀ᵐ x ∂μ, ∀ s, HasDerivAt (F x) (f x s) s)
    (hf_meas : ∀ s, AEStronglyMeasurable (fun x ↦ f x s) μ)
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    (hF0_int : Integrable (fun x ↦ F x 0) μ)
    {a₁ : X → ℝ} (ha₁ : MemLp a₁ (ENNReal.ofReal (q.toReal / (q.toReal - 1))) μ)
    {a₂ : ℝ} (ha₂ : 0 ≤ a₂)
    (hf_bound : ∀ᵐ x ∂μ, ∀ s, |f x s| ≤ a₁ x + a₂ * |s| ^ (q.toReal - 1))
    (u : Lp ℝ q μ) :
    HasFDerivAt (integralNemytskii F)
      (integralNemytskiiFDeriv hq1 hq_top f hf_meas hf_cont ha₁ ha₂ hf_bound u) u :=
  hasFDerivAt_of_continuous_gateaux
    (continuous_integralNemytskiiFDeriv hq1 hq_top f hf_meas hf_cont ha₁ ha₂ hf_bound)
    (fun w h ↦ by
      simpa only [zero_smul, add_zero] using
        hasDerivAt_integralNemytskii_line hq1 hq_top hF_deriv hf_meas hf_cont hF0_int
          ha₁ ha₂ hf_bound w h 0) u

/-- **Continuous Fréchet differentiability (`ContDiff ℝ 1`) of `integralNemytskii F` on
`Lp ℝ q μ` (`1 < q < ∞`).** -/
theorem contDiff_integralNemytskii {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {F f : X → ℝ → ℝ}
    (hF_deriv : ∀ᵐ x ∂μ, ∀ s, HasDerivAt (F x) (f x s) s)
    (hf_meas : ∀ s, AEStronglyMeasurable (fun x ↦ f x s) μ)
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    (hF0_int : Integrable (fun x ↦ F x 0) μ)
    {a₁ : X → ℝ} (ha₁ : MemLp a₁ (ENNReal.ofReal (q.toReal / (q.toReal - 1))) μ)
    {a₂ : ℝ} (ha₂ : 0 ≤ a₂)
    (hf_bound : ∀ᵐ x ∂μ, ∀ s, |f x s| ≤ a₁ x + a₂ * |s| ^ (q.toReal - 1)) :
    ContDiff ℝ 1 (integralNemytskii F : Lp ℝ q μ → ℝ) :=
  contDiff_one_of_hasFDerivAt
    (continuous_integralNemytskiiFDeriv hq1 hq_top f hf_meas hf_cont ha₁ ha₂ hf_bound)
    (hasFDerivAt_integralNemytskii hq1 hq_top hF_deriv hf_meas hf_cont hF0_int ha₁ ha₂ hf_bound)

end IntegralNemytskii

/-! ### Signed `L^∞`-weighted `L^q` power functionals on `Lp ℝ q μ` -/

section WeightedLpPower

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The weighted `L^q` power functional `u ↦ (∫ x, c x * |u x| ^ q.toReal ∂μ) / q.toReal` for any
measurable weight `c : X → ℝ` (including sign-changing weights). -/
def weightedLpPower (c : X → ℝ) (q : ℝ≥0∞) (u : Lp ℝ q μ) : ℝ :=
  (∫ x, c x * |u x| ^ q.toReal ∂μ) / q.toReal

/-- Definitional unfolding of `weightedLpPower c q u`. -/
theorem weightedLpPower_def (c : X → ℝ) (q : ℝ≥0∞) (u : Lp ℝ q μ) :
    weightedLpPower c q u = (∫ x, c x * |u x| ^ q.toReal ∂μ) / q.toReal := by rfl

private lemma weightedLpPower_eq_integralNemytskii (c : X → ℝ) (q : ℝ≥0∞) :
    (weightedLpPower c q : Lp ℝ q μ → ℝ) =
      integralNemytskii (fun x t ↦ c x * |t| ^ q.toReal / q.toReal) := by
  ext u
  rw [weightedLpPower, integralNemytskii, ← integral_div]

private lemma weightedLpPower_hypotheses {q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {c : X → ℝ} {M : ℝ} (hc_bdd : ∀ᵐ x ∂μ, |c x| ≤ M) :
    (∀ᵐ x ∂μ, ∀ s, HasDerivAt (fun t : ℝ ↦ c x * |t| ^ q.toReal / q.toReal)
      (c x * (|s| ^ (q.toReal - 2) * s)) s) ∧
    (∀ᵐ x ∂μ, Continuous (fun t : ℝ ↦ c x * (|t| ^ (q.toReal - 2) * t))) ∧
    (∀ᵐ x ∂μ, ∀ t : ℝ,
      |c x * (|t| ^ (q.toReal - 2) * t)| ≤ 0 + max M 0 * |t| ^ (q.toReal - 1)) := by
  have hq : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq1
  have hq0 : 0 < q.toReal := zero_lt_one.trans hq
  refine ⟨Eventually.of_forall fun x s ↦ ?_, Eventually.of_forall fun x ↦ ?_,
    hc_bdd.mono fun x hx t ↦ ?_⟩
  · refine ((hasDerivAt_abs_rpow s hq).const_mul (c x) |>.div_const q.toReal).congr_deriv ?_
    field_simp [hq0.ne']
  · have hd : (fun t : ℝ ↦ c x * (|t| ^ (q.toReal - 2) * t)) =
        fun t : ℝ ↦ (c x / q.toReal) * deriv (fun s : ℝ ↦ ‖s‖ ^ q.toReal) t := by
      ext t; rw [(hasDerivAt_norm_rpow t hq).deriv, Real.norm_eq_abs]; field_simp [hq0.ne']
    rw [hd]
    exact ((contDiff_norm_rpow (E := ℝ) hq).continuous_deriv le_rfl).const_mul (c x / q.toReal)
  · have hnorm : |(|t| ^ (q.toReal - 2) * t)| = |t| ^ (q.toReal - 1) := by
      rcases eq_or_ne t 0 with rfl | ht
      · simp [(sub_pos.mpr hq).ne']
      · have ht_pos : 0 < |t| := abs_pos.mpr ht
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _),
          ← Real.rpow_add_one ht_pos.ne' (q.toReal - 2)]
        congr 1; ring
    rw [zero_add, abs_mul, hnorm]
    exact mul_le_mul (hx.trans (le_max_left M 0)) le_rfl (Real.rpow_nonneg (abs_nonneg t) _)
      (le_max_right M 0)

/-- The Fréchet derivative of `weightedLpPower c q` at `u : Lp ℝ q μ` (`1 < q < ∞`) for any
signed `c ∈ L^∞(μ)`. -/
def weightedLpPowerFDeriv {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {c : X → ℝ} {M : ℝ} (hc_meas : AEStronglyMeasurable c μ)
    (hc_bdd : ∀ᵐ x ∂μ, |c x| ≤ M) (u : Lp ℝ q μ) : Lp ℝ q μ →L[ℝ] ℝ :=
  have h := weightedLpPower_hypotheses hq1 hq_top hc_bdd
  integralNemytskiiFDeriv hq1 hq_top (fun x t ↦ c x * (|t| ^ (q.toReal - 2) * t))
    (fun _ ↦ hc_meas.mul_const _) h.2.1
    (MemLp.zero : MemLp (0 : X → ℝ) (ENNReal.ofReal (q.toReal / (q.toReal - 1))) μ)
    (le_max_right M 0) h.2.2 u

/-- Integral evaluation
`weightedLpPowerFDeriv ... u v = ∫ x, c x * (|u x| ^ (q - 2) * u x) * v x ∂μ`. -/
@[simp, grind =] theorem weightedLpPowerFDeriv_apply {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq1 : 1 < q) (hq_top : q ≠ ∞) {c : X → ℝ} {M : ℝ}
    (hc_meas : AEStronglyMeasurable c μ) (hc_bdd : ∀ᵐ x ∂μ, |c x| ≤ M)
    (u v : Lp ℝ q μ) :
    weightedLpPowerFDeriv hq1 hq_top hc_meas hc_bdd u v =
      ∫ x, c x * (|u x| ^ (q.toReal - 2) * u x) * v x ∂μ := by
  rw [weightedLpPowerFDeriv, integralNemytskiiFDeriv_apply]

/-- Norm continuity of `u ↦ weightedLpPowerFDeriv ... u` (`1 < q < ∞`, signed `c ∈ L^∞(μ)`). -/
theorem continuous_weightedLpPowerFDeriv {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq1 : 1 < q) (hq_top : q ≠ ∞) {c : X → ℝ} {M : ℝ}
    (hc_meas : AEStronglyMeasurable c μ) (hc_bdd : ∀ᵐ x ∂μ, |c x| ≤ M) :
    Continuous (weightedLpPowerFDeriv hq1 hq_top hc_meas hc_bdd) :=
  continuous_integralNemytskiiFDeriv hq1 hq_top _ _ _ _ _ _

/-- **Fréchet differentiability of `weightedLpPower c q` on `Lp ℝ q μ` (`1 < q < ∞`)** for any
signed `c ∈ L^∞(μ)`. -/
theorem hasFDerivAt_weightedLpPower {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {c : X → ℝ} {M : ℝ} (hc_meas : AEStronglyMeasurable c μ)
    (hc_bdd : ∀ᵐ x ∂μ, |c x| ≤ M) (u : Lp ℝ q μ) :
    HasFDerivAt (weightedLpPower c q)
      (weightedLpPowerFDeriv hq1 hq_top hc_meas hc_bdd u) u := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hF0 : Integrable (fun x ↦ c x * |(0 : ℝ)| ^ q.toReal / q.toReal) μ := by
    simp only [abs_zero, Real.zero_rpow hq_pos.ne', mul_zero, zero_div]
    exact integrable_zero _ _ _
  have h := weightedLpPower_hypotheses hq1 hq_top hc_bdd
  rw [weightedLpPower_eq_integralNemytskii c q]
  exact hasFDerivAt_integralNemytskii hq1 hq_top h.1 (fun _ ↦ hc_meas.mul_const _) h.2.1
    hF0 (MemLp.zero : MemLp (0 : X → ℝ) (ENNReal.ofReal (q.toReal / (q.toReal - 1))) μ)
    (le_max_right M 0) h.2.2 u

/-- **Continuous Fréchet differentiability (`ContDiff ℝ 1`) of `weightedLpPower c q` on
`Lp ℝ q μ` (`1 < q < ∞`)** for any signed `c ∈ L^∞(μ)`. -/
theorem contDiff_weightedLpPower {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {c : X → ℝ} {M : ℝ} (hc_meas : AEStronglyMeasurable c μ)
    (hc_bdd : ∀ᵐ x ∂μ, |c x| ≤ M) :
    ContDiff ℝ 1 (weightedLpPower c q : Lp ℝ q μ → ℝ) :=
  contDiff_one_of_hasFDerivAt
    (continuous_weightedLpPowerFDeriv hq1 hq_top hc_meas hc_bdd)
    (hasFDerivAt_weightedLpPower hq1 hq_top hc_meas hc_bdd)

end WeightedLpPower

end MeasureTheory

/-! ### `C¹` differentiability of `p`-Dirichlet energies and `(S_+)` gradient convergence -/

namespace TauCeti.PDE

open MeasureTheory PaperLib.PDE

section SobolevNemytskiiAndSPlus

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma memLp_top_ae_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {σ : α → ℝ} (hσ : MemLp σ ⊤ μ) :
    ∀ᵐ x ∂μ, ‖σ x‖ ≤ (eLpNorm σ ⊤ μ).toReal := by
  have hae : ∀ᵐ x ∂μ, ‖σ x‖ₑ ≤ eLpNorm σ ⊤ μ :=
    (eLpNorm_exponent_top hσ.aestronglyMeasurable).symm ▸ ae_le_eLpNormEssSup
  refine hae.mono fun x hx ↦ ?_
  simpa [ENNReal.toReal_ofReal (norm_nonneg (σ x))] using
    ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg
      (hx.trans_eq (ENNReal.ofReal_toReal hσ.eLpNorm_lt_top.ne).symm)

private def weightedFluxLp (hp1 : 1 < p) (hp_top : p ≠ ∞) {σ : E → ℝ}
    (hσ : MemLp σ ⊤ (m.restrict Ω)) (u : W1p m Ω p) :
    Lp E (ENNReal.conjExponent p) (m.restrict Ω) :=
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have h := conjExponent_real_props hp1 hp_top
  let M : ℝ := (eLpNorm σ ⊤ (m.restrict Ω)).toReal
  have hbound : ∀ᵐ x ∂m.restrict Ω, ∀ ξ : E,
      ‖σ x • pLaplaceVec p.toReal ξ‖ ≤
        (0 : E → ℝ) x + M * ‖ξ‖ ^ (p.toReal / (ENNReal.conjExponent p).toReal) :=
    (memLp_top_ae_norm_le hσ).mono fun x hx ξ ↦ by
      rw [Pi.zero_apply, zero_add, norm_smul, h.2.2.2, norm_pLaplaceVec hp_gt]
      exact mul_le_mul_of_nonneg_right hx (by positivity)
  nemytskiiLp (μ := m.restrict Ω) (fun x ξ ↦ σ x • pLaplaceVec p.toReal ξ)
    (fun _ ↦ hσ.aestronglyMeasurable.smul_const _)
    (Eventually.of_forall fun x ↦ continuous_const.smul (continuous_pLaplaceVec hp_gt))
    Fact.out hp_top h.2.1 h.2.2.1
    (MemLp.zero : MemLp (0 : E → ℝ) (ENNReal.conjExponent p) (m.restrict Ω))
    ENNReal.toReal_nonneg hbound (W1p.gradient u)

private lemma weightedFluxLp_ae_eq (hp1 : 1 < p) (hp_top : p ≠ ∞) {σ : E → ℝ}
    (hσ : MemLp σ ⊤ (m.restrict Ω)) (u : W1p m Ω p) :
    weightedFluxLp hp1 hp_top hσ u =ᵐ[m.restrict Ω]
      fun x ↦ σ x • pLaplaceVec p.toReal (W1p.gradient u x) := by
  rw [weightedFluxLp]
  exact nemytskiiLp_ae_eq (μ := m.restrict Ω) (fun x ξ ↦ σ x • pLaplaceVec p.toReal ξ)
    _ _ _ _ _ _ _ _ _ (W1p.gradient u)

/-- Bundled continuous linear functional `v ↦ weightedPLaplacePairing σ u v` on `W1p m Ω p`
for `1 < p < ∞` and any (possibly sign-changing) `σ ∈ L^∞(Ω, m)`. -/
def weightedPLaplacePairingL (hp1 : 1 < p) (hp_top : p ≠ ∞) {σ : E → ℝ}
    (hσ : MemLp σ ⊤ (m.restrict Ω)) (u : W1p m Ω p) : W1p m Ω p →L[ℝ] ℝ :=
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).lpPairing (m.restrict Ω)
    (ENNReal.conjExponent p) p (weightedFluxLp hp1 hp_top hσ u)).comp W1p.gradient)

/-- Evaluation of `weightedPLaplacePairingL hp1 hp_top hσ u` at `v` equals
`weightedPLaplacePairing σ u v`. -/
@[simp, grind =] theorem weightedPLaplacePairingL_apply (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {σ : E → ℝ} (hσ : MemLp σ ⊤ (m.restrict Ω)) (u v : W1p m Ω p) :
    weightedPLaplacePairingL hp1 hp_top hσ u v = weightedPLaplacePairing σ u v := by
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  rw [weightedPLaplacePairingL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.lpPairing_eq_integral, weightedPLaplacePairing_def]
  refine integral_congr_ae ?_
  filter_upwards [weightedFluxLp_ae_eq hp1 hp_top hσ u] with x hx
  rw [hx, innerSL_apply_apply, real_inner_smul_left]

/-- **Norm continuity of `weightedPLaplacePairingL`** into `StrongDual ℝ (W1p m Ω p)` for
`1 < p < ∞` and any `σ ∈ L^∞(Ω, m)`. -/
theorem continuous_weightedPLaplacePairingL (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {σ : E → ℝ} (hσ : MemLp σ ⊤ (m.restrict Ω)) :
    Continuous (weightedPLaplacePairingL hp1 hp_top hσ) := by
  obtain ⟨-, hq_le, hq_top, -⟩ := conjExponent_real_props hp1 hp_top
  let _ : Fact (1 ≤ ENNReal.conjExponent p) := ⟨hq_le⟩
  exact (ContinuousLinearMap.isBoundedLinearMap_comp_right
    (E := W1p m Ω p) (F := Lp E p (m.restrict Ω)) (G := ℝ) W1p.gradient).continuous.comp
    ((((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).lpPairing (m.restrict Ω)
      (ENNReal.conjExponent p) p).continuous).comp
      ((continuous_nemytskiiLp (μ := m.restrict Ω) (fun x ξ ↦ σ x • pLaplaceVec p.toReal ξ)
        _ _ hp_top hq_top _ _ _).comp W1p.gradient.continuous))

/-- **Norm continuity of `pLaplacePairingL`** as a map `W1p m Ω p → StrongDual ℝ (W1p m Ω p)`
for `1 < p < ∞`. -/
theorem continuous_pLaplacePairingL (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Continuous (pLaplacePairingL (m := m) (Ω := Ω) (p := p) hp1 hp_top) := by
  have heq : pLaplacePairingL (m := m) (Ω := Ω) (p := p) hp1 hp_top =
      weightedPLaplacePairingL hp1 hp_top (memLp_top_const (1 : ℝ)) := by
    ext u v
    rw [pLaplacePairingL_apply, weightedPLaplacePairingL_apply, weightedPLaplacePairing_const_one]
  exact heq ▸ continuous_weightedPLaplacePairingL hp1 hp_top (memLp_top_const (1 : ℝ))

/-- **Fréchet differentiability of `pDirichletEnergy` on `W^{1,p}(Ω, m)` (`1 < p < ∞`).** -/
theorem hasFDerivAt_pDirichletEnergy (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p m Ω p) :
    HasFDerivAt (pDirichletEnergy (m := m) (Ω := Ω) (p := p))
      (pLaplacePairingL hp1 hp_top u) u :=
  hasFDerivAt_of_continuous_gateaux (continuous_pLaplacePairingL hp1 hp_top) (fun w h ↦ by
    simpa only [pLaplacePairingL_apply] using hasDerivAt_pDirichletEnergy_line hp1 hp_top w h) u

/-- **Continuous Fréchet differentiability (`ContDiff ℝ 1`) of `pDirichletEnergy` on
`W^{1,p}(Ω, m)` (`1 < p < ∞`).** -/
theorem contDiff_pDirichletEnergy (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ContDiff ℝ 1 (pDirichletEnergy (m := m) (Ω := Ω) (p := p)) :=
  contDiff_one_of_hasFDerivAt (continuous_pLaplacePairingL hp1 hp_top)
    (hasFDerivAt_pDirichletEnergy hp1 hp_top)

/-- **Fréchet differentiability of `weightedPDirichletEnergy σ` on `W^{1,p}(Ω, m)` (`1 < p < ∞`)**
for any signed `σ ∈ L^∞(Ω, m)`. -/
theorem hasFDerivAt_weightedPDirichletEnergy (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {σ : E → ℝ} (hσ : MemLp σ ⊤ (m.restrict Ω)) (u : W1p m Ω p) :
    HasFDerivAt (weightedPDirichletEnergy σ : W1p m Ω p → ℝ)
      (weightedPLaplacePairingL hp1 hp_top hσ u) u :=
  hasFDerivAt_of_continuous_gateaux
    (continuous_weightedPLaplacePairingL hp1 hp_top hσ) (fun w h ↦ by
      simpa only [weightedPLaplacePairingL_apply] using
        hasDerivAt_weightedPDirichletEnergy_line hp1 hp_top hσ.aestronglyMeasurable
          (memLp_top_ae_norm_le hσ) w h) u

/-- **Continuous Fréchet differentiability (`ContDiff ℝ 1`) of `weightedPDirichletEnergy σ` on
`W^{1,p}(Ω, m)` (`1 < p < ∞`)** for any signed `σ ∈ L^∞(Ω, m)`. -/
theorem contDiff_weightedPDirichletEnergy (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {σ : E → ℝ} (hσ : MemLp σ ⊤ (m.restrict Ω)) :
    ContDiff ℝ 1 (weightedPDirichletEnergy σ : W1p m Ω p → ℝ) :=
  contDiff_one_of_hasFDerivAt (continuous_weightedPLaplacePairingL hp1 hp_top hσ)
    (hasFDerivAt_weightedPDirichletEnergy hp1 hp_top hσ)

/-- **`(S_+)` gradient convergence property of the `p`-Laplacian (`1 < p < ∞`).** If `u n` has
`L^p`-bounded gradients `‖W1p.gradient (u n)‖ ≤ R` and
`pLaplacePairing (u n) (u n - v) - pLaplacePairing v (u n - v) → 0`, then
`W1p.gradient (u n) → W1p.gradient v` strongly in `Lp E p (m.restrict Ω)`. -/
theorem tendsto_gradient_of_pLaplacePairing_sub_tendsto (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {u : ℕ → W1p m Ω p} {v : W1p m Ω p} {R : ℝ}
    (hbdd : ∀ n, ‖W1p.gradient (u n)‖ ≤ R)
    (hlim : Tendsto (fun n ↦ pLaplacePairing (u n) (u n - v) - pLaplacePairing v (u n - v))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ W1p.gradient (u n)) atTop (𝓝 (W1p.gradient v)) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  let μ := m.restrict Ω
  let D : ℕ → ℝ := fun n ↦ pLaplacePairing (u n) (u n - v) - pLaplacePairing v (u n - v)
  let φ : ℕ → E → ℝ := fun n x ↦
    ⟪pLaplaceVec p.toReal (W1p.gradient (u n) x) - pLaplaceVec p.toReal (W1p.gradient v x),
      W1p.gradient (u n) x - W1p.gradient v x⟫_ℝ
  have hsub_ae : ∀ n, (W1p.gradient (u n) - W1p.gradient v : Lp E p μ) =ᵐ[μ]
      fun x ↦ W1p.gradient (u n) x - W1p.gradient v x := fun n ↦
    (Lp.coeFn_sub (W1p.gradient (u n)) (W1p.gradient v)).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.sub_apply]
  have hφ_int : ∀ n, Integrable (φ n) μ := fun n ↦ by
    refine ((integrable_inner_pLaplaceVec_gradient hp1 hp_top (u n) (u n - v)).sub
      (integrable_inner_pLaplaceVec_gradient hp1 hp_top v (u n - v))).congr ?_
    filter_upwards [map_sub W1p.gradient (u n) v ▸ hsub_ae n] with x hx
    dsimp only [Pi.sub_apply, φ]
    rw [hx, inner_sub_left]
  have hD_eq : ∀ n, D n = ∫ x, φ n x ∂μ := fun n ↦ by
    dsimp only [D]
    rw [pLaplacePairing_def, pLaplacePairing_def, ← integral_sub
      (integrable_inner_pLaplaceVec_gradient hp1 hp_top (u n) (u n - v))
      (integrable_inner_pLaplaceVec_gradient hp1 hp_top v (u n - v))]
    refine integral_congr_ae ?_
    filter_upwards [map_sub W1p.gradient (u n) v ▸ hsub_ae n] with x hx
    dsimp only [Pi.sub_apply, φ]
    rw [hx, inner_sub_left]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rcases le_or_gt 2 p.toReal with hp_sup | hp_sub
  · have hpow_lim : Tendsto (fun n ↦ ‖W1p.gradient (u n) - W1p.gradient v‖ ^ p.toReal)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
        (by simpa only [mul_zero] using hlim.const_mul ((2 : ℝ) ^ (p.toReal - 1)))
      have hmono : (2 : ℝ) ^ (1 - p.toReal) * ‖W1p.gradient (u n) - W1p.gradient v‖ ^ p.toReal ≤
          D n := by
        rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient (u n) - W1p.gradient v),
          hD_eq n, ← integral_const_mul]
        refine integral_mono_ae
          (((Lp.memLp (W1p.gradient (u n) - W1p.gradient v)).integrable_norm_rpow
            hp0 hp_top).const_mul _)
          (hφ_int n) ?_
        filter_upwards [hsub_ae n] with x hx
        rw [hx]
        exact two_rpow_mul_norm_sub_rpow_le_inner_pLaplaceVec_sub
          hp_sup (W1p.gradient (u n) x) (W1p.gradient v x)
      have h2_eq : (2 : ℝ) ^ (p.toReal - 1) * (2 : ℝ) ^ (1 - p.toReal) = 1 := by
        rw [← Real.rpow_add zero_lt_two, show (p.toReal - 1) + (1 - p.toReal) = 0 by ring,
          Real.rpow_zero]
      calc ‖W1p.gradient (u n) - W1p.gradient v‖ ^ p.toReal
          = (2 : ℝ) ^ (p.toReal - 1) *
              ((2 : ℝ) ^ (1 - p.toReal) * ‖W1p.gradient (u n) - W1p.gradient v‖ ^ p.toReal) := by
            rw [← mul_assoc, h2_eq, one_mul]
        _ ≤ (2 : ℝ) ^ (p.toReal - 1) * D n :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
    simpa only [Real.zero_rpow (one_div_pos.mpr hp_pos).ne'] using
      (hpow_lim.rpow_const (Or.inr (one_div_pos.mpr hp_pos).le)).congr fun n ↦ by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  · have hp1_pos : 0 < p.toReal - 1 := sub_pos.mpr hp_gt
    have hr1_nn : 0 ≤ p.toReal / 2 := by positivity
    have hr2_nn : 0 ≤ (2 - p.toReal) / 2 := by linarith
    have hr12 : p.toReal / 2 + (2 - p.toReal) / 2 = 1 := by ring
    let C_B : ℝ≥0∞ :=
      (ENNReal.ofReal (max R 0 + ‖W1p.gradient v‖)) ^ (p.toReal * ((2 - p.toReal) / 2))
    have hCB_top : C_B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    have hlint_lim : Tendsto
        (fun n ↦ ∫⁻ x, ‖W1p.gradient (u n) x - W1p.gradient v x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
      have hstep : ∀ n, ENNReal.ofReal (p.toReal - 1) *
          ∫⁻ x, ‖W1p.gradient (u n) x - W1p.gradient v x‖ₑ ^ p.toReal ∂μ ≤
          ENNReal.ofReal (D n) ^ (p.toReal / 2) * C_B := fun n ↦ by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        let F : E → ℝ≥0∞ := fun x ↦ ‖φ n x‖ₑ
        let G : E → ℝ≥0∞ := fun x ↦ ‖‖W1p.gradient (u n) x‖ + ‖W1p.gradient v x‖‖ₑ ^ p.toReal
        have hF_meas : AEMeasurable F μ := (hφ_int n).aestronglyMeasurable.eNorm
        have hG_meas : AEMeasurable G μ :=
          ((Lp.aestronglyMeasurable (W1p.gradient (u n))).norm.add
            (Lp.aestronglyMeasurable (W1p.gradient v)).norm).eNorm.pow_const p.toReal
        have hpt : ∀ x, ENNReal.ofReal (p.toReal - 1) *
            ‖W1p.gradient (u n) x - W1p.gradient v x‖ₑ ^ p.toReal ≤
            F x ^ (p.toReal / 2) * G x ^ ((2 - p.toReal) / 2) := fun x ↦ by
          have hsubq := subquadratic_mul_norm_sub_rpow_le_rpow_inner_pLaplaceVec_sub
            hp_gt hp_sub.le (W1p.gradient (u n) x) (W1p.gradient v x)
          have hφ_nn : 0 ≤ φ n x :=
            inner_pLaplaceVec_sub_nonneg hp_gt (W1p.gradient (u n) x) (W1p.gradient v x)
          have hS_nn : 0 ≤ ‖W1p.gradient (u n) x‖ + ‖W1p.gradient v x‖ := by positivity
          calc ENNReal.ofReal (p.toReal - 1) *
                ‖W1p.gradient (u n) x - W1p.gradient v x‖ₑ ^ p.toReal
              = ENNReal.ofReal ((p.toReal - 1) *
                  ‖W1p.gradient (u n) x - W1p.gradient v x‖ ^ p.toReal) := by
                rw [← ofReal_norm (W1p.gradient (u n) x - W1p.gradient v x),
                  ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
                  ← ENNReal.ofReal_mul hp1_pos.le]
            _ ≤ ENNReal.ofReal (φ n x ^ (p.toReal / 2) *
                  (‖W1p.gradient (u n) x‖ + ‖W1p.gradient v x‖) ^
                    (p.toReal * (2 - p.toReal) / 2)) := ENNReal.ofReal_le_ofReal hsubq
            _ = F x ^ (p.toReal / 2) * G x ^ ((2 - p.toReal) / 2) := by
                dsimp only [F, G]
                rw [← ofReal_norm (φ n x), Real.norm_of_nonneg hφ_nn,
                  ← ofReal_norm (‖W1p.gradient (u n) x‖ + ‖W1p.gradient v x‖),
                  Real.norm_of_nonneg hS_nn, ← ENNReal.rpow_mul,
                  mul_div_assoc p.toReal (2 - p.toReal) 2,
                  ENNReal.ofReal_rpow_of_nonneg hφ_nn hr1_nn,
                  ENNReal.ofReal_rpow_of_nonneg hS_nn (by positivity),
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg hφ_nn _)]
        have hholder := ENNReal.lintegral_mul_norm_pow_le hF_meas hG_meas hr1_nn hr2_nn hr12
        have hF_int : ∫⁻ x, F x ∂μ = ENNReal.ofReal (D n) := by
          rw [hD_eq n, ofReal_integral_eq_lintegral_ofReal (hφ_int n)
            (Eventually.of_forall fun x ↦ inner_pLaplaceVec_sub_nonneg hp_gt _ _)]
          exact lintegral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only [F]
            rw [← ofReal_norm (φ n x),
              Real.norm_of_nonneg (inner_pLaplaceVec_sub_nonneg hp_gt _ _)])
        have hG_int : (∫⁻ x, G x ∂μ) ^ ((2 - p.toReal) / 2) ≤ C_B := by
          let S := (Lp.memLp (W1p.gradient (u n))).norm.toLp _ +
            (Lp.memLp (W1p.gradient v)).norm.toLp _
          have hS_eq : ∫⁻ x, G x ∂μ = ‖S‖ₑ ^ p.toReal := by
            rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
              (Lp.aestronglyMeasurable S), ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
              ENNReal.rpow_one]
            refine lintegral_congr_ae ?_
            filter_upwards [Lp.coeFn_add ((Lp.memLp (W1p.gradient (u n))).norm.toLp _)
              ((Lp.memLp (W1p.gradient v)).norm.toLp _),
              (Lp.memLp (W1p.gradient (u n))).norm.coeFn_toLp,
              (Lp.memLp (W1p.gradient v)).norm.coeFn_toLp] with x hadd h1 h2
            simp only [G, S, hadd, Pi.add_apply, h1, h2]
          have hS_norm : ‖S‖ₑ ≤ ENNReal.ofReal (max R 0 + ‖W1p.gradient v‖) := by
            have hnorm_toLp : ∀ z : Lp E p μ, ‖(Lp.memLp z).norm.toLp _‖ = ‖z‖ := fun z ↦ by
              rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
            rw [← ofReal_norm S]
            exact ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans (by
              rw [hnorm_toLp, hnorm_toLp]
              exact add_le_add ((hbdd n).trans (le_max_left R 0)) le_rfl))
          rw [hS_eq, ← ENNReal.rpow_mul]
          exact ENNReal.rpow_le_rpow hS_norm (by positivity)
        exact (lintegral_mono hpt).trans (hholder.trans (by rw [hF_int]; gcongr))
      have hrhs_lim : Tendsto (fun n ↦ ENNReal.ofReal (D n) ^ (p.toReal / 2) * C_B)
          atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (half_pos hp_pos), zero_mul] using
          ENNReal.Tendsto.mul_const
            ((ENNReal.tendsto_ofReal hlim).ennrpow_const (p.toReal / 2)) (Or.inr hCB_top)
      have hmul_lim : Tendsto (fun n ↦ ENNReal.ofReal (p.toReal - 1) *
          ∫⁻ x, ‖W1p.gradient (u n) x - W1p.gradient v x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
          (fun _ ↦ zero_le) hstep
      have hc_pos : ENNReal.ofReal (p.toReal - 1) ≠ 0 := (ENNReal.ofReal_pos.mpr hp1_pos).ne'
      simpa only [mul_zero] using
        (ENNReal.Tendsto.const_mul hmul_lim (Or.inr (ENNReal.inv_ne_top.mpr hc_pos))).congr
          fun n ↦ by rw [← mul_assoc, ENNReal.inv_mul_cancel hc_pos ENNReal.ofReal_ne_top, one_mul]
    have hnorm_enn : Tendsto (fun n ↦ ‖W1p.gradient (u n) - W1p.gradient v‖ₑ) atTop (𝓝 0) := by
      have heq : (fun n ↦ ‖W1p.gradient (u n) - W1p.gradient v‖ₑ) =
          fun n ↦ (∫⁻ x, ‖W1p.gradient (u n) x - W1p.gradient v x‖ₑ ^ p.toReal ∂μ) ^
            (1 / p.toReal) := by
        ext n
        rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
          (Lp.aestronglyMeasurable _)]
        refine congrArg (· ^ (1 / p.toReal)) (lintegral_congr_ae ?_)
        filter_upwards [hsub_ae n] with x hx
        rw [hx]
      rw [heq]
      simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)] using
        hlint_lim.ennrpow_const (1 / p.toReal)
    simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_eNorm] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hnorm_enn

/-- **Sobolev norm `(S_+)` property under `p`-Poincaré coercivity (`1 < p < ∞`).** -/
theorem tendsto_of_tendsto_pLaplacePairing_sub [FiniteDimensional ℝ E]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {C_P : ℝ} (hP : SupportsPPoincare m Ω p C_P)
    {u : ℕ → W1p m Ω p} {v : W1p m Ω p}
    (hbdry : ∀ n, u n - v ∈ w1p0Submodule m Ω p) {R : ℝ}
    (hbdd : ∀ n, ‖W1p.gradient (u n)‖ ≤ R)
    (hlim : Tendsto (fun n ↦ pLaplacePairing (u n) (u n - v) - pLaplacePairing v (u n - v))
      atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 v) := by
  have hgrad := tendsto_gradient_of_pLaplacePairing_sub_tendsto hp1 hp_top hbdd hlim
  rw [tendsto_iff_norm_sub_tendsto_zero] at hgrad ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hgrad.const_mul (1 + C_P))
  simpa only [map_sub] using hP.norm_le_one_add_mul_norm_gradient (hbdry n)

end SobolevNemytskiiAndSPlus

end TauCeti.PDE

/-! ### Concrete witnesses on `ℝ` and Sobolev domains -/

namespace MeasureTheory

/-- Concrete witnesses on `ℝ` with `μ = volume.restrict (Ioo (-1 : ℝ) 1)` demonstrating:
1. `ContDiff ℝ 1` Fréchet differentiability of `integralNemytskii (fun _ t ↦ t ^ 4 / 4 + t)` on
   `Lp ℝ 4 μ` with exact evaluation `5 / 2` at the unit indicator;
2. `ContDiff ℝ 1` Fréchet differentiability of `weightedLpPower c 2` on `Lp ℝ 2 μ` for the
   sign-changing weight `c x = if x < 0 then -1 else 2`, separating positive and negative energy
   values (`1` on `(0, 1)` vs `-1 / 2` on `(-1, 0)`). -/
theorem exists_integralNemytskii_and_weightedLpPower_witnesses :
    let μ : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
    let F : ℝ → ℝ → ℝ := fun _ t ↦ t ^ 4 / 4 + t
    let c : ℝ → ℝ := fun x ↦ if x < 0 then -1 else 2
    (let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩;
      ContDiff ℝ 1 (integralNemytskii F : Lp ℝ 4 μ → ℝ) ∧
      (∃ u : Lp ℝ 4 μ, u ≠ 0 ∧ integralNemytskii F u = 5 / 2)) ∧
    ContDiff ℝ 1 (weightedLpPower c 2 : Lp ℝ 2 μ → ℝ) ∧
    (∃ u_pos u_neg : Lp ℝ 2 μ,
      0 < weightedLpPower c 2 u_pos ∧ weightedLpPower c 2 u_neg < 0) := by
  intro μ F c
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hF_deriv : ∀ᵐ x ∂μ, ∀ s : ℝ, HasDerivAt (F x) (s ^ 3 + 1) s :=
    Eventually.of_forall fun _ s ↦
      (((hasDerivAt_pow 4 s).div_const 4).add (hasDerivAt_id s)).congr_deriv (by ring)
  have hf_bound : ∀ᵐ x ∂μ, ∀ s : ℝ,
      |s ^ 3 + 1| ≤ (1 : ℝ) + 1 * |s| ^ (ENNReal.toReal 4 - 1) :=
    Eventually.of_forall fun _ s ↦ by
      rw [show ENNReal.toReal 4 - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast, one_mul, ← abs_pow]
      linarith [abs_add_le (s ^ 3) 1, (abs_one : |(1 : ℝ)| = 1)]
  have hC1_F : ContDiff ℝ 1 (integralNemytskii F : Lp ℝ 4 μ → ℝ) :=
    contDiff_integralNemytskii ((by norm_num) : (1 : ℝ≥0∞) < 4) ENNReal.ofNat_ne_top hF_deriv
      (fun _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ (continuous_pow 3).add continuous_const)
      (by simp [F]) (memLp_const (1 : ℝ)) zero_le_one hf_bound
  let u₀ : Lp ℝ 4 μ := (memLp_const (1 : ℝ)).toLp _
  have hu₀_ae : u₀ =ᵐ[μ] fun _ ↦ (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
  have hvol_Ioo : μ Set.univ = 2 := by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have : (ae μ).NeBot :=
      ae_neBot.mpr (Measure.measure_univ_ne_zero.mp (by rw [hvol_Ioo]; norm_num))
    obtain ⟨_, h⟩ := (hu₀_ae.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 4 μ)).exists; norm_num at h
  have hu₀_val : integralNemytskii F u₀ = 5 / 2 := by
    rw [integralNemytskii, integral_congr_ae (g := fun _ ↦ (5 / 4 : ℝ))
      (hu₀_ae.mono fun _ hx ↦ by dsimp only; rw [hx]; norm_num [F]),
      integral_const, Measure.real, hvol_Ioo]
    norm_num
  have hC1_c : ContDiff ℝ 1 (weightedLpPower c 2 : Lp ℝ 2 μ → ℝ) :=
    contDiff_weightedLpPower ((by norm_num) : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        dsimp only [c]; split_ifs <;> norm_num : ∀ᵐ x ∂μ, |c x| ≤ (2 : ℝ))
  have hsub_val : ∀ (a b v : ℝ), -1 ≤ a → a ≤ b → b ≤ 1 → (∀ x ∈ Ioo a b, c x = v) →
      ∃ u : Lp ℝ 2 μ, weightedLpPower c 2 u = v * (b - a) / 2 := fun a b v ha hab hb hcv ↦ by
    have hmem : MemLp ((Ioo a b).indicator (fun _ ↦ (1 : ℝ))) 2 μ :=
      (memLp_const (1 : ℝ)).indicator
        (measurableSet_Ioo : MeasurableSet (Ioo a b)).nullMeasurableSet
    refine ⟨hmem.toLp _, ?_⟩
    rw [weightedLpPower, integral_congr_ae (g := (Ioo a b).indicator (fun _ ↦ v))
      (hmem.coeFn_toLp.mono fun x hx ↦ by
        by_cases hx_mem : x ∈ Ioo a b
        · simp [hx, hx_mem, hcv x hx_mem]
        · simp [hx, hx_mem]),
      integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo ha hb), setIntegral_const, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul,
      mul_comm (b - a) v, ENNReal.toReal_ofNat]
  obtain ⟨u_pos, hpos_val⟩ := hsub_val 0 1 2 (by norm_num) zero_le_one le_rfl
    fun x hx ↦ by simp [c, not_lt.mpr hx.1.le]
  obtain ⟨u_neg, hneg_val⟩ := hsub_val (-1) 0 (-1) le_rfl (by norm_num) zero_le_one
    fun x hx ↦ by simp [c, hx.2]
  exact ⟨⟨hC1_F, ⟨u₀, hu₀_ne, hu₀_val⟩⟩, hC1_c, ⟨u_pos, u_neg, by linarith, by linarith⟩⟩
end MeasureTheory

namespace TauCeti.PDE
open MeasureTheory PaperLib.PDE
/-- Domain-authentic Sobolev witnesses on `unitBallR2` (`p = 2`):
1. `ContDiff ℝ 1` regularity of `pDirichletEnergy`;
2. `ContDiff ℝ 1` regularity of `weightedPDirichletEnergy σ` for the sign-changing conductivity
   `σ x = if x 0 < 0 then -1 else 2`;
3. `(S_+)` strong gradient convergence along a vanishing perturbation sequence. -/
theorem exists_pDirichletEnergy_C1_and_SPlus_witnesses :
    let σ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if x 0 < 0 then -1 else 2
    ContDiff ℝ 1 (pDirichletEnergy (m := volume) (Ω := unitBallR2) (p := 2)) ∧
    ContDiff ℝ 1 (weightedPDirichletEnergy σ : W1p volume unitBallR2 2 → ℝ) ∧
    (∃ u : ℕ → W1p volume unitBallR2 2,
      Tendsto (fun n ↦ W1p.gradient (u n)) atTop
        (𝓝 (W1p.gradient (0 : W1p volume unitBallR2 2)))) := by
  intro σ
  have hσ_mem : MemLp σ ⊤ (volume.restrict unitBallR2) :=
    memLp_top_of_bound ((Measurable.ite (measurableSet_lt
      (EuclideanSpace.proj 0 |>.continuous).measurable measurable_const)
      measurable_const measurable_const).aestronglyMeasurable) 2
      (Eventually.of_forall fun x ↦ by
        dsimp only [σ]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  obtain ⟨_, ⟨u₀, _⟩, _⟩ := exists_weakPLaplace_witnesses_unitBallR2
  let u : ℕ → W1p volume unitBallR2 2 := fun n ↦ (1 / ((n : ℝ) + 1)) • u₀
  have hgrad_u : ∀ n, W1p.gradient (u n) = (1 / ((n : ℝ) + 1)) • W1p.gradient u₀ :=
    fun n ↦ map_smul W1p.gradient _ _
  have hbdd : ∀ n, ‖W1p.gradient (u n)‖ ≤ ‖W1p.gradient u₀‖ := fun n ↦ by
    rw [hgrad_u n, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))
  have hlim : Tendsto (fun n ↦ pLaplacePairing (u n) (u n - 0) - pLaplacePairing 0 (u n - 0))
      atTop (𝓝 0) := by
    rw [show (fun n ↦ pLaplacePairing (u n) (u n - 0) - pLaplacePairing 0 (u n - 0)) =
        fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2 * ‖W1p.gradient u₀‖ ^ 2 from funext fun n ↦ by
      rw [sub_zero, pLaplacePairing_zero_left, sub_zero,
        pLaplacePairing_self (p := 2) (by norm_num) ENNReal.ofNat_ne_top,
        hgrad_u n, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.mul_rpow (by positivity) (norm_nonneg _), ENNReal.toReal_ofNat, Real.rpow_ofNat _ 2]
      norm_num]
    simpa only [zero_pow two_ne_zero, zero_mul] using ((tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).pow 2).mul_const _
  exact ⟨contDiff_pDirichletEnergy (by norm_num) ENNReal.ofNat_ne_top,
    contDiff_weightedPDirichletEnergy (by norm_num) ENNReal.ofNat_ne_top hσ_mem,
    ⟨u, tendsto_gradient_of_pLaplacePairing_sub_tendsto (by norm_num) ENNReal.ofNat_ne_top
      hbdd hlim⟩⟩

end TauCeti.PDE
