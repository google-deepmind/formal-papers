/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.LogSobolev.Entropy
public import PaperLib.Probability.MarkovProcess.VarentropyCutoff
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Symmetric Markov $L^2$ Semigroups, $L^1$/$L^4$ Extensions, and Entropy Contraction

Foundational theory for self-adjoint Markov $C_0$-semigroups on $L^2(\mu)$:

1. `IsSelfAdjointSemigroup`, `IsMarkovL2Semigroup` (stated directly on
   `MeasureTheory.Lp.const 2 μ`), `IsSpectralGap`, and optimal gap `l2SpectralGap`.
2. Order monotonicity (`realOperator_mono_ae`, `abs_realOperator_le`), mass conservation
   (`integral_realOperator_eq`), pointwise quadratic Jensen inequality
   (`sq_realOperator_le_realOperator_sq`), $L^2$ contraction (`norm_realOperator_le`),
   and $L^1$ contraction (`l1_contraction`).
3. Canonical inclusion `lp2ToLp1` and unique bounded $L^1$ semigroup extension `markovL1Op`.
4. $L^4$ contraction (`l4_contraction`) and $L^4$ continuity
   (`tendsto_realOperator_l4_of_memLp_sq`).
5. Pointwise $x \log x$ Jensen inequality (`mul_log_realOperator_le_markovL1Op`), functional
   entropy contraction (`entropy_realOperator_le`), and spectral-gap attainment
   (`isSpectralGap_l2SpectralGap`, `isSpectralGap_l2SpectralGap_of_selfAdjoint_markov`).

## Main declarations

* `ProbabilityTheory.IsSelfAdjointSemigroup`, `ProbabilityTheory.IsMarkovL2Semigroup`,
  `ProbabilityTheory.IsSpectralGap`, `ProbabilityTheory.l2SpectralGap`.
* `ProbabilityTheory.realOperator_mono_ae`, `ProbabilityTheory.integral_realOperator_eq`,
  `ProbabilityTheory.sq_realOperator_le_realOperator_sq`, `ProbabilityTheory.norm_realOperator_le`,
  `ProbabilityTheory.l1_contraction`.
* `ProbabilityTheory.lp2ToLp1`, `ProbabilityTheory.markovL1Op`,
  `ProbabilityTheory.markovL1Op_lp2ToLp1`, `ProbabilityTheory.norm_markovL1Op_apply_le`,
  `ProbabilityTheory.integral_markovL1Op_eq`, `ProbabilityTheory.markovL1Op_nonneg`,
  `ProbabilityTheory.markovL1Op_mono_ae`.
* `ProbabilityTheory.memLp_sq_realOperator`, `ProbabilityTheory.l4_contraction`,
  `ProbabilityTheory.tendsto_realOperator_l4_of_memLp_sq`.
* `ProbabilityTheory.mul_log_realOperator_le_markovL1Op`,
  `ProbabilityTheory.entropy_realOperator_le`, `ProbabilityTheory.isSpectralGap_l2SpectralGap`,
  `ProbabilityTheory.isSpectralGap_l2SpectralGap_of_selfAdjoint_markov`.

## References

* Justin Salez, *Cutoff for non-negatively curved diffusions*, arXiv:2501.01304 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Self-adjointness, Markov property, and spectral gaps -/

section MarkovL2SemigroupDefs

variable {E : Type*} [MeasurableSpace E]

private lemma coeFn_lpConst (μ : Measure E) [IsFiniteMeasure μ] (c : ℝ) :
    (Lp.const 2 μ c : E → ℝ) =ᵐ[μ] fun _ ↦ c :=
  Lp.coeFn_const 2 μ c

private lemma lpConst_smul (μ : Measure E) [IsFiniteMeasure μ] (a c : ℝ) :
    Lp.const 2 μ (a * c) = a • Lp.const 2 μ c := by
  ext1
  filter_upwards [coeFn_lpConst μ (a * c), Lp.coeFn_smul a (Lp.const 2 μ c),
    coeFn_lpConst μ c] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]

private lemma lpConst_eq_smul_one (μ : Measure E) [IsFiniteMeasure μ] (c : ℝ) :
    Lp.const 2 μ c = c • Lp.const 2 μ (1 : ℝ) := by
  simpa only [mul_one] using lpConst_smul μ c 1

private lemma inner_lpConst_left (μ : Measure E) [IsFiniteMeasure μ] (c : ℝ) (f : Lp ℝ 2 μ) :
    ⟪Lp.const 2 μ c, f⟫_ℝ = c * ∫ x, f x ∂μ := by
  rw [L2.inner_def, ← integral_const_mul]
  exact integral_congr_ae ((coeFn_lpConst μ c).mono fun _ hx ↦ by
    dsimp only at hx ⊢; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])

private lemma integrable_of_lp2 (μ : Measure E) [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    Integrable (f : E → ℝ) μ :=
  memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))

private lemma norm_sq_eq_integral_sq {μ : Measure E} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])

private lemma norm_abs_lp2 {μ : Measure E} (u : Lp ℝ 2 μ) :
    ‖(|u| : Lp ℝ 2 μ)‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_integral_sq,
    norm_sq_eq_integral_sq]
  exact integral_congr_ae ((Lp.coeFn_abs u).mono fun _ hx ↦ by
    dsimp only at hx ⊢; rw [hx, sq_abs])

/-- A strongly continuous semigroup `P` on `Lp ℝ 2 μ` is **self-adjoint** if
`⟪P t f, g⟫ = ⟪f, P t g⟫` for all `t : ℝ≥0` and `f, g : Lp ℝ 2 μ`. -/
def IsSelfAdjointSemigroup {μ : Measure E}
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) : Prop :=
  ∀ (t : ℝ≥0) (f g : Lp ℝ 2 μ), ⟪P t f, g⟫_ℝ = ⟪f, P t g⟫_ℝ

/-- Definitional unfolding of `IsSelfAdjointSemigroup`. -/
lemma isSelfAdjointSemigroup_def {μ : Measure E}
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) :
    IsSelfAdjointSemigroup P ↔
      ∀ (t : ℝ≥0) (f g : Lp ℝ 2 μ), ⟪P t f, g⟫_ℝ = ⟪f, P t g⟫_ℝ := by rfl

/-- Symmetry of `P.realOperator t` for a self-adjoint semigroup `P`. -/
lemma IsSelfAdjointSemigroup.inner_realOperator {μ : Measure E}
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hP : IsSelfAdjointSemigroup P) (t : ℝ) (f g : Lp ℝ 2 μ) :
    ⟪P.realOperator t f, g⟫_ℝ = ⟪f, P.realOperator t g⟫_ℝ := by
  rw [P.realOperator_def]; exact hP t.toNNReal f g

/-- A strongly continuous semigroup `P` on `Lp ℝ 2 μ` is a **Markov $L^2$ semigroup** if it
preserves almost-everywhere nonnegativity and fixes the unit constant `Lp.const 2 μ 1`. -/
def IsMarkovL2Semigroup {μ : Measure E} [IsFiniteMeasure μ]
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) : Prop :=
  (∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ᵐ[μ] f → 0 ≤ᵐ[μ] P t f) ∧
    (∀ t : ℝ≥0, P t (Lp.const 2 μ (1 : ℝ)) = Lp.const 2 μ (1 : ℝ))

/-- Definitional unfolding of `IsMarkovL2Semigroup`. -/
lemma isMarkovL2Semigroup_def {μ : Measure E} [IsFiniteMeasure μ]
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) :
    IsMarkovL2Semigroup P ↔
      (∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ᵐ[μ] f → 0 ≤ᵐ[μ] P t f) ∧
        (∀ t : ℝ≥0, P t (Lp.const 2 μ (1 : ℝ)) = Lp.const 2 μ (1 : ℝ)) := by rfl

/-- A strongly continuous semigroup `P` on `Lp ℝ 2 μ` satisfies an **$L^2$ spectral gap** of rate
`lam ≥ 0` if every mean-zero `f : Lp ℝ 2 μ` satisfies `‖P t f‖ ≤ exp (-lam * t) * ‖f‖`. -/
def IsSpectralGap {μ : Measure E}
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) (lam : ℝ) : Prop :=
  0 ≤ lam ∧
    ∀ f : Lp ℝ 2 μ, (∫ x, f x ∂μ = 0) → ∀ t : ℝ≥0, ‖P t f‖ ≤ Real.exp (-lam * (t : ℝ)) * ‖f‖

/-- Definitional unfolding of `IsSpectralGap`. -/
lemma isSpectralGap_def {μ : Measure E}
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) (lam : ℝ) :
    IsSpectralGap P lam ↔
      0 ≤ lam ∧ ∀ f : Lp ℝ 2 μ, (∫ x, f x ∂μ = 0) →
        ∀ t : ℝ≥0, ‖P t f‖ ≤ Real.exp (-lam * (t : ℝ)) * ‖f‖ := by rfl

/-- The optimal $L^2$ spectral gap `l2SpectralGap P`. -/
noncomputable def l2SpectralGap {μ : Measure E}
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) : ℝ :=
  sSup { lam : ℝ | IsSpectralGap P lam }

/-- Definitional unfolding of `l2SpectralGap`. -/
lemma l2SpectralGap_def {μ : Measure E}
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) :
    l2SpectralGap P = sSup { lam : ℝ | IsSpectralGap P lam } := by rfl

end MarkovL2SemigroupDefs

/-! ### 2. Contractions, $L^1$ extension, $L^4$ continuity, and entropy decay -/

section MarkovL2Properties

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- Almost-everywhere nonnegativity preservation under `P.realOperator t`. -/
lemma IsMarkovL2Semigroup.realOperator_nonneg [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hM : IsMarkovL2Semigroup P) (t : ℝ) {f : Lp ℝ 2 μ} (hf : 0 ≤ᵐ[μ] f) :
    0 ≤ᵐ[μ] P.realOperator t f := by rw [P.realOperator_def]; exact hM.1 t.toNNReal f hf

/-- Constant preservation `P.realOperator t (Lp.const 2 μ c) = Lp.const 2 μ c`. -/
lemma IsMarkovL2Semigroup.realOperator_const [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hM : IsMarkovL2Semigroup P) (t : ℝ) (c : ℝ) :
    P.realOperator t (Lp.const 2 μ c) = Lp.const 2 μ c := by
  rw [P.realOperator_def, lpConst_eq_smul_one, map_smul, hM.2 t.toNNReal]

/-- Order monotonicity of a Markov $L^2$ semigroup. -/
theorem realOperator_mono_ae [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hM : IsMarkovL2Semigroup P) (t : ℝ) {f g : Lp ℝ 2 μ} (hfg : f ≤ᵐ[μ] g) :
    P.realOperator t f ≤ᵐ[μ] P.realOperator t g := by
  have hnonneg := hM.realOperator_nonneg t (by
    filter_upwards [Lp.coeFn_sub g f, hfg] with x hx hle
    rw [Pi.zero_apply, hx, Pi.sub_apply]; exact sub_nonneg.mpr hle)
  rw [map_sub] at hnonneg
  filter_upwards [Lp.coeFn_sub (P.realOperator t g) (P.realOperator t f), hnonneg] with x hx hn
  rw [Pi.zero_apply, hx, Pi.sub_apply, sub_nonneg] at hn; exact hn

/-- Pointwise modulus inequality `|P.realOperator t f| ≤ P.realOperator t |f|` almost everywhere. -/
lemma abs_realOperator_le [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hM : IsMarkovL2Semigroup P) (t : ℝ) (f : Lp ℝ 2 μ) :
    (fun x ↦ |P.realOperator t f x|) ≤ᵐ[μ] (P.realOperator t |f| : E → ℝ) := by
  have hp1 := realOperator_mono_ae hM t (f := f) (g := |f|)
    (by filter_upwards [Lp.coeFn_abs f] with x hx; rw [hx]; exact le_abs_self (f x))
  have hp2 := realOperator_mono_ae hM t (f := -f) (g := |f|) (by
    filter_upwards [Lp.coeFn_neg f, Lp.coeFn_abs f] with x h1 h2
    rw [h1, h2, Pi.neg_apply]; exact neg_le_abs _)
  rw [map_neg] at hp2
  filter_upwards [hp1, hp2, Lp.coeFn_neg (P.realOperator t f)] with x h1 h2 hn
  rw [hn, Pi.neg_apply] at h2; exact abs_le.mpr ⟨by linarith, h1⟩

/-- Mass conservation along a self-adjoint Markov $L^2$ semigroup. -/
theorem integral_realOperator_eq [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t : ℝ) (f : Lp ℝ 2 μ) :
    ∫ x, P.realOperator t f x ∂μ = ∫ x, f x ∂μ := by
  calc ∫ x, P.realOperator t f x ∂μ = ⟪Lp.const 2 μ (1 : ℝ), P.realOperator t f⟫_ℝ := by
        rw [inner_lpConst_left, one_mul]
    _ = ⟪P.realOperator t (Lp.const 2 μ (1 : ℝ)), f⟫_ℝ :=
        (hS.inner_realOperator t (Lp.const 2 μ (1 : ℝ)) f).symm
    _ = ⟪Lp.const 2 μ (1 : ℝ), f⟫_ℝ := by rw [hM.realOperator_const t 1]
    _ = ∫ x, f x ∂μ := by rw [inner_lpConst_left, one_mul]

/-- Pointwise Jensen inequality for `x ↦ x^2` under a Markov $L^2$ semigroup. -/
theorem sq_realOperator_le_realOperator_sq [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hM : IsMarkovL2Semigroup P) (t : ℝ) {f f_sq : Lp ℝ 2 μ}
    (hf_sq : (f_sq : E → ℝ) =ᵐ[μ] fun x ↦ f x ^ 2) :
    (fun x ↦ P.realOperator t f x ^ 2) ≤ᵐ[μ] P.realOperator t f_sq := by
  have hq : ∀ q : ℚ, ∀ᵐ x ∂μ,
      0 ≤ P.realOperator t f_sq x - 2 * (q : ℝ) * P.realOperator t f x + (q : ℝ) ^ 2 := fun q ↦ by
    let h_q : Lp ℝ 2 μ := f_sq - (2 * (q : ℝ)) • f + Lp.const 2 μ ((q : ℝ) ^ 2)
    have hh_nn : 0 ≤ᵐ[μ] h_q := by
      filter_upwards [Lp.coeFn_add (f_sq - (2 * (q : ℝ)) • f) (Lp.const 2 μ ((q : ℝ) ^ 2)),
        Lp.coeFn_sub f_sq ((2 * (q : ℝ)) • f), Lp.coeFn_smul (2 * (q : ℝ)) f,
        coeFn_lpConst μ ((q : ℝ) ^ 2), hf_sq] with x h1 h2 h3 h4 h5
      dsimp only [h_q]
      rw [Pi.zero_apply, h1, Pi.add_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul,
        h4, h5, show f x ^ 2 - 2 * (q : ℝ) * f x + (q : ℝ) ^ 2 = (f x - (q : ℝ)) ^ 2 by ring]
      exact sq_nonneg _
    have hph := hM.realOperator_nonneg t hh_nn
    rw [show P.realOperator t h_q = P.realOperator t f_sq -
        (2 * (q : ℝ)) • P.realOperator t f + Lp.const 2 μ ((q : ℝ) ^ 2) by
      simp only [h_q, map_add, map_sub, map_smul, hM.realOperator_const]] at hph
    filter_upwards [hph,
      Lp.coeFn_add (P.realOperator t f_sq - (2 * (q : ℝ)) • P.realOperator t f)
        (Lp.const 2 μ ((q : ℝ) ^ 2)),
      Lp.coeFn_sub (P.realOperator t f_sq) ((2 * (q : ℝ)) • P.realOperator t f),
      Lp.coeFn_smul (2 * (q : ℝ)) (P.realOperator t f),
      coeFn_lpConst μ ((q : ℝ) ^ 2)] with x hx h1 h2 h3 h4
    rwa [Pi.zero_apply, h1, Pi.add_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4]
      at hx
  filter_upwards [ae_all_iff.mpr hq] with x hx
  have hge : ∀ r : ℝ,
      0 ≤ P.realOperator t f_sq x - 2 * r * P.realOperator t f x + r ^ 2 := by
    refine Rat.denseRange_cast.induction (fun y hy ↦ ?_)
      (isClosed_le continuous_const (by fun_prop))
    rcases hy with ⟨q, rfl⟩; exact hx q
  linarith [hge (P.realOperator t f x)]

/-- Symmetric truncation `symmTrunc n f` lies in `MemLp _ 2 μ` on a finite measure space. -/
lemma memLp_symmTrunc_two [IsFiniteMeasure μ] (n : ℕ) {f : E → ℝ}
    (hf : AEStronglyMeasurable f μ) : MemLp (symmTrunc n f) 2 μ :=
  MemLp.of_bound
    (((continuous_id.min continuous_const).max continuous_const).comp_aestronglyMeasurable hf)
    (n : ℝ) (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using abs_symmTrunc_le n f x)

omit [MeasurableSpace E] in
private lemma abs_symmTrunc_sub_le (n : ℕ) (f : E → ℝ) (x : E) :
    |symmTrunc n f x - f x| ≤ |f x| := by
  rw [symmTrunc_apply]; set a := f x
  rcases le_total a (-(n : ℝ)) with h1 | h1
  · rw [min_eq_left (h1.trans (by linarith)), max_eq_right h1, abs_of_nonneg (by linarith),
      abs_of_nonpos (h1.trans (by linarith))]; linarith
  · rcases le_total a (n : ℝ) with h2 | h2
    · rw [min_eq_left h2, max_eq_left h1, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_right h2, max_eq_left (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonneg (by linarith)]; linarith

omit [MeasurableSpace E] in
private lemma tendsto_symmTrunc_sub_ae (f : E → ℝ) (x : E) :
    Tendsto (fun n : ℕ ↦ symmTrunc n f x - f x) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |f x|
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hle : |f x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  rw [symmTrunc_apply, min_eq_left (abs_le.mp hle).2, max_eq_left (abs_le.mp hle).1, sub_self]

private lemma tendsto_symmTrunc_lp2 [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    Tendsto (fun n : ℕ ↦ (memLp_symmTrunc_two n (Lp.aestronglyMeasurable f)).toLp
      (symmTrunc n f)) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ n : ℕ,
      ‖(memLp_symmTrunc_two n (Lp.aestronglyMeasurable f)).toLp (symmTrunc n f) - f‖ =
        Real.sqrt (∫ x, (symmTrunc n f x - f x) ^ 2 ∂μ) := fun n ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_integral_sq]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub _ f,
      (memLp_symmTrunc_two n (Lp.aestronglyMeasurable f)).coeFn_toLp] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  simp_rw [hnorm]
  have hint_lim : Tendsto (fun n : ℕ ↦ ∫ x, (symmTrunc n f x - f x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 2)
      (F := fun n x ↦ (symmTrunc n f x - f x) ^ 2)
      (fun n ↦ ((memLp_symmTrunc_two n (Lp.aestronglyMeasurable f)).aestronglyMeasurable.sub
        (Lp.aestronglyMeasurable f)).pow 2)
      (Lp.memLp f).integrable_sq
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (symmTrunc n f x - f x),
          ← sq_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_symmTrunc_sub_le n f x) 2)
      (ae_of_all _ fun x ↦ by simpa using (tendsto_symmTrunc_sub_ae f x).pow 2)
    simpa using ht
  have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (∫ x, (symmTrunc n f x - f x) ^ 2 ∂μ))
      atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hint_lim
  rwa [Real.sqrt_zero] at hsq

/-- $L^2$ contraction of a self-adjoint Markov $C_0$-semigroup. -/
theorem norm_realOperator_le [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t : ℝ) (f : Lp ℝ 2 μ) :
    ‖P.realOperator t f‖ ≤ ‖f‖ := by
  have htrunc : ∀ n : ℕ,
      ‖P.realOperator t ((memLp_symmTrunc_two n (Lp.aestronglyMeasurable f)).toLp
        (symmTrunc n f))‖ ≤
        ‖(memLp_symmTrunc_two n (Lp.aestronglyMeasurable f)).toLp (symmTrunc n f)‖ := fun n ↦ by
    set fn := (memLp_symmTrunc_two n (Lp.aestronglyMeasurable f)).toLp (symmTrunc n f)
    have hsq_mem : MemLp (fun x ↦ fn x ^ 2) 2 μ :=
      MemLp.of_bound ((Lp.aestronglyMeasurable fn).pow 2) ((n : ℝ) ^ 2)
        ((memLp_symmTrunc_two n (Lp.aestronglyMeasurable f)).coeFn_toLp.mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), hx, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_symmTrunc_le n f x) 2)
    set fn_sq := hsq_mem.toLp (fun x ↦ fn x ^ 2)
    have hint := integral_mono_ae (Lp.memLp (P.realOperator t fn)).integrable_sq
      (integrable_of_lp2 μ (P.realOperator t fn_sq))
      (sq_realOperator_le_realOperator_sq hM t (f := fn) (f_sq := fn_sq) hsq_mem.coeFn_toLp)
    rw [integral_realOperator_eq hS hM t fn_sq, integral_congr_ae hsq_mem.coeFn_toLp,
      ← norm_sq_eq_integral_sq, ← norm_sq_eq_integral_sq] at hint
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hint
  have hlim := tendsto_symmTrunc_lp2 f
  exact le_of_tendsto_of_tendsto (((P.realOperator t).continuous.tendsto f).comp hlim).norm
    hlim.norm (Eventually.of_forall htrunc)

/-- $L^1$ contraction on `Lp ℝ 2 μ`. -/
theorem l1_contraction [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t : ℝ) (f : Lp ℝ 2 μ) :
    ∫ x, |P.realOperator t f x| ∂μ ≤ ∫ x, |f x| ∂μ := by
  calc ∫ x, |P.realOperator t f x| ∂μ ≤ ∫ x, P.realOperator t |f| x ∂μ :=
        integral_mono_ae (integrable_of_lp2 μ (P.realOperator t f)).abs
          (integrable_of_lp2 μ (P.realOperator t |f|)) (abs_realOperator_le hM t f)
    _ = ∫ x, (|f| : Lp ℝ 2 μ) x ∂μ := integral_realOperator_eq hS hM t |f|
    _ = ∫ x, |f x| ∂μ := integral_congr_ae (Lp.coeFn_abs f)

/-- Canonical inclusion `Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ` on a finite measure space. -/
noncomputable def lp2ToLp1 (μ : Measure E) [IsFiniteMeasure μ] : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ where
  toFun f := ((Lp.memLp f).mono_exponent (p := 1) one_le_two).toLp f
  map_add' f g := by
    ext1
    filter_upwards [((Lp.memLp (f + g)).mono_exponent (p := 1) one_le_two).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add (((Lp.memLp f).mono_exponent (p := 1) one_le_two).toLp f)
        (((Lp.memLp g).mono_exponent (p := 1) one_le_two).toLp g),
      ((Lp.memLp f).mono_exponent (p := 1) one_le_two).coeFn_toLp,
      ((Lp.memLp g).mono_exponent (p := 1) one_le_two).coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
  map_smul' c f := by
    ext1
    filter_upwards [((Lp.memLp (c • f)).mono_exponent (p := 1) one_le_two).coeFn_toLp,
      Lp.coeFn_smul c f,
      Lp.coeFn_smul c (((Lp.memLp f).mono_exponent (p := 1) one_le_two).toLp f),
      ((Lp.memLp f).mono_exponent (p := 1) one_le_two).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, Pi.smul_apply, h4]

/-- Almost-everywhere agreement between `lp2ToLp1 μ f` and `f`. -/
lemma coeFn_lp2ToLp1 [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    (lp2ToLp1 μ f : E → ℝ) =ᵐ[μ] f := by
  rw [lp2ToLp1]
  exact ((Lp.memLp f).mono_exponent (p := 1) one_le_two).coeFn_toLp

/-- `lp2ToLp1 μ` maps `Lp.const 2 μ c` to `Lp.const 1 μ c`. -/
@[simp]
lemma lp2ToLp1_const [IsFiniteMeasure μ] (c : ℝ) :
    lp2ToLp1 μ (Lp.const 2 μ c) = Lp.const 1 μ c := by
  ext1
  filter_upwards [coeFn_lp2ToLp1 (Lp.const 2 μ c), Lp.coeFn_const 2 μ c,
    Lp.coeFn_const 1 μ c] with x h1 h2 h3
  rw [h1, h2, h3]

private lemma norm_lp1_eq_integral_abs (g : Lp ℝ 1 μ) : ‖g‖ = ∫ x, |g x| ∂μ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
    ← integral_toReal (Lp.aestronglyMeasurable g).eNorm (ae_of_all _ fun _ ↦ eNorm_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)])

/-- Continuity of `lp2ToLp1 μ : Lp ℝ 2 μ → Lp ℝ 1 μ` on a finite measure space. -/
lemma continuous_lp2ToLp1 [IsFiniteMeasure μ] : Continuous (lp2ToLp1 μ) := by
  have hbound : ∀ u : Lp ℝ 2 μ, ‖lp2ToLp1 μ u‖ ≤ Real.sqrt (μ.real Set.univ) * ‖u‖ := fun u ↦ by
    have heq : ∫ x, |lp2ToLp1 μ u x| ∂μ = ∫ x, |u x| ∂μ :=
      integral_congr_ae ((coeFn_lp2ToLp1 u).mono fun _ h ↦ by dsimp only at h ⊢; rw [h])
    rw [norm_lp1_eq_integral_abs, heq]
    have hcs : ∫ x, |u x| ∂μ = ⟪Lp.const 2 μ (1 : ℝ), |u|⟫_ℝ := by
      rw [inner_lpConst_left, one_mul]
      exact integral_congr_ae ((Lp.coeFn_abs u).mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
    have hle := hcs ▸ real_inner_le_norm (Lp.const 2 μ (1 : ℝ)) |u|
    have hn1 : ‖Lp.const 2 μ (1 : ℝ)‖ = Real.sqrt (μ.real Set.univ) := by
      have hi : ∫ x, Lp.const 2 μ (1 : ℝ) x ^ 2 ∂μ = ∫ _ : E, (1 : ℝ) ∂μ :=
        integral_congr_ae ((coeFn_lpConst μ 1).mono fun _ hx ↦ by
          dsimp only at hx ⊢; rw [hx, one_pow])
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_integral_sq, hi, integral_const, smul_eq_mul,
        mul_one, measureReal_def]
    rwa [hn1, norm_abs_lp2] at hle
  exact ((lp2ToLp1 μ).mkContinuous (Real.sqrt (μ.real Set.univ)) hbound).continuous

private lemma norm_lp2ToLp1_realOperator_le [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t : ℝ) (f : Lp ℝ 2 μ) :
    ‖((lp2ToLp1 μ).comp (P.realOperator t).toLinearMap) f‖ ≤ 1 * ‖lp2ToLp1 μ f‖ := by
  have h1 : ∫ x, |lp2ToLp1 μ (P.realOperator t f) x| ∂μ = ∫ x, |P.realOperator t f x| ∂μ :=
    integral_congr_ae ((coeFn_lp2ToLp1 (P.realOperator t f)).mono fun _ h ↦ by
      dsimp only at h ⊢; rw [h])
  have h2 : ∫ x, |lp2ToLp1 μ f x| ∂μ = ∫ x, |f x| ∂μ :=
    integral_congr_ae ((coeFn_lp2ToLp1 f).mono fun _ h ↦ by dsimp only at h ⊢; rw [h])
  rw [one_mul, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    norm_lp1_eq_integral_abs, norm_lp1_eq_integral_abs, h1, h2]
  exact l1_contraction hS hM t f

private lemma tendsto_symmTrunc_lp1 [IsFiniteMeasure μ] (g : Lp ℝ 1 μ) :
    Tendsto (fun n : ℕ ↦
      lp2ToLp1 μ ((memLp_symmTrunc_two n (Lp.aestronglyMeasurable g)).toLp (symmTrunc n g)))
      atTop (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ n : ℕ,
      ‖lp2ToLp1 μ ((memLp_symmTrunc_two n (Lp.aestronglyMeasurable g)).toLp (symmTrunc n g)) -
        g‖ = ∫ x, |symmTrunc n g x - g x| ∂μ := fun n ↦ by
    rw [norm_lp1_eq_integral_abs]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub _ g,
      coeFn_lp2ToLp1 ((memLp_symmTrunc_two n (Lp.aestronglyMeasurable g)).toLp (symmTrunc n g)),
      (memLp_symmTrunc_two n (Lp.aestronglyMeasurable g)).coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  simp_rw [hnorm]
  have ht := tendsto_integral_of_dominated_convergence (fun x ↦ |g x|)
    (F := fun n x ↦ |symmTrunc n g x - g x|)
    (fun n ↦ continuous_abs.comp_aestronglyMeasurable
      ((memLp_symmTrunc_two n (Lp.aestronglyMeasurable g)).aestronglyMeasurable.sub
        (Lp.aestronglyMeasurable g)))
    (memLp_one_iff_integrable.mp (Lp.memLp g)).abs
    (fun n ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_symmTrunc_sub_le n g x)
    (ae_of_all _ fun x ↦ (tendsto_symmTrunc_sub_ae g x).abs)
  simpa using ht

private lemma denseRange_lp2ToLp1 [IsFiniteMeasure μ] : DenseRange (lp2ToLp1 μ) := by
  rw [denseRange_iff_closure_range]; ext g; simp only [Set.mem_univ, iff_true]
  exact mem_closure_of_tendsto (tendsto_symmTrunc_lp1 g) (Eventually.of_forall fun n ↦ ⟨_, rfl⟩)

/-- Unique bounded linear extension `markovL1Op P t : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ` of
`P.realOperator t` from `Lp ℝ 2 μ` to `Lp ℝ 1 μ`. -/
noncomputable def markovL1Op [IsFiniteMeasure μ]
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) (t : ℝ) :
    Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  ((lp2ToLp1 μ).comp (P.realOperator t).toLinearMap).extendOfNorm (lp2ToLp1 μ)

/-- Compatibility of `markovL1Op P t` with `P.realOperator t` on `Lp ℝ 2 μ`. -/
lemma markovL1Op_lp2ToLp1 [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t : ℝ) (f : Lp ℝ 2 μ) :
    markovL1Op P t (lp2ToLp1 μ f) = lp2ToLp1 μ (P.realOperator t f) :=
  LinearMap.extendOfNorm_eq denseRange_lp2ToLp1 ⟨1, norm_lp2ToLp1_realOperator_le hS hM t⟩ f

/-- Contraction bound `‖markovL1Op P t g‖ ≤ ‖g‖` on `Lp ℝ 1 μ`. -/
theorem norm_markovL1Op_apply_le [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t : ℝ) (g : Lp ℝ 1 μ) :
    ‖markovL1Op P t g‖ ≤ ‖g‖ := by
  dsimp only [markovL1Op]
  simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le denseRange_lp2ToLp1 1
    (norm_lp2ToLp1_realOperator_le hS hM t) g

/-- Uniqueness of `markovL1Op P t` as the continuous linear extension of `P.realOperator t`. -/
theorem markovL1Op_unique [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t : ℝ)
    (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hT : ∀ f : Lp ℝ 2 μ, T (lp2ToLp1 μ f) = lp2ToLp1 μ (P.realOperator t f)) :
    T = markovL1Op P t := by
  refine (LinearMap.extendOfNorm_unique denseRange_lp2ToLp1 1
    (norm_lp2ToLp1_realOperator_le hS hM t) T ?_).symm
  ext1 f; exact hT f

/-- Mass conservation `∫ markovL1Op P t g ∂μ = ∫ g ∂μ` on `Lp ℝ 1 μ`. -/
theorem integral_markovL1Op_eq [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t : ℝ) (g : Lp ℝ 1 μ) :
    ∫ x, markovL1Op P t g x ∂μ = ∫ x, g x ∂μ := by
  have hint_cont : Continuous (fun h : Lp ℝ 1 μ ↦ ∫ x, h x ∂μ) := by
    let L : Lp ℝ 1 μ →ₗ[ℝ] ℝ :=
      { toFun := fun h ↦ ∫ x, h x ∂μ
        map_add' := fun h₁ h₂ ↦ by
          rw [integral_congr_ae (Lp.coeFn_add h₁ h₂)]
          simpa only [Pi.add_apply] using integral_add
            (memLp_one_iff_integrable.mp (Lp.memLp h₁))
            (memLp_one_iff_integrable.mp (Lp.memLp h₂))
        map_smul' := fun c h ↦ by
          rw [integral_congr_ae (Lp.coeFn_smul c h), RingHom.id_apply, smul_eq_mul]
          simpa only [Pi.smul_apply, smul_eq_mul] using integral_const_mul c (h : E → ℝ) }
    exact (L.mkContinuous 1 fun h ↦ by
      rw [one_mul, norm_lp1_eq_integral_abs]
      exact (norm_integral_le_integral_norm (h : E → ℝ)).trans_eq
        (by simp [Real.norm_eq_abs])).continuous
  refine denseRange_lp2ToLp1.induction (fun y hy ↦ ?_)
    (isClosed_eq (hint_cont.comp (markovL1Op P t).continuous) hint_cont) g
  rcases hy with ⟨f, rfl⟩
  rw [markovL1Op_lp2ToLp1 hS hM t f, integral_congr_ae (coeFn_lp2ToLp1 _),
    integral_congr_ae (coeFn_lp2ToLp1 _), integral_realOperator_eq hS hM t f]

/-- Almost-everywhere nonnegativity preservation under `markovL1Op P t`. -/
theorem markovL1Op_nonneg [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t : ℝ)
    {g : Lp ℝ 1 μ} (hg : 0 ≤ᵐ[μ] g) : 0 ≤ᵐ[μ] markovL1Op P t g := by
  rw [Lp.coeFn_nonneg]
  have hmap_nn : ∀ n : ℕ, (0 : Lp ℝ 1 μ) ≤ markovL1Op P t (lp2ToLp1 μ
      ((memLp_symmTrunc_two n (Lp.aestronglyMeasurable g)).toLp (symmTrunc n g))) := fun n ↦ by
    rw [markovL1Op_lp2ToLp1 hS hM t _, ← Lp.coeFn_nonneg]
    have h2 : 0 ≤ᵐ[μ]
        (memLp_symmTrunc_two n (Lp.aestronglyMeasurable g)).toLp (symmTrunc n g) := by
      filter_upwards [(memLp_symmTrunc_two n (Lp.aestronglyMeasurable g)).coeFn_toLp, hg] with
        x hx hxg
      rw [Pi.zero_apply, hx, symmTrunc_apply]
      exact le_max_of_le_left (le_min hxg (Nat.cast_nonneg n))
    filter_upwards [coeFn_lp2ToLp1 _, hM.realOperator_nonneg t h2] with x hx1 hx2
    rw [Pi.zero_apply, hx1]; exact hx2
  exact (isClosed_le (continuous_const : Continuous (fun _ : Lp ℝ 1 μ ↦ (0 : Lp ℝ 1 μ)))
    (markovL1Op P t).continuous).mem_of_tendsto (tendsto_symmTrunc_lp1 g)
    (Eventually.of_forall hmap_nn)

/-- Order monotonicity of `markovL1Op P t` on `Lp ℝ 1 μ`. -/
theorem markovL1Op_mono_ae [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t : ℝ)
    {g₁ g₂ : Lp ℝ 1 μ} (h : g₁ ≤ᵐ[μ] g₂) : markovL1Op P t g₁ ≤ᵐ[μ] markovL1Op P t g₂ := by
  have hnn := markovL1Op_nonneg hS hM t (by
    filter_upwards [Lp.coeFn_sub g₂ g₁, h] with x hx hle
    rw [Pi.zero_apply, hx, Pi.sub_apply]; exact sub_nonneg.mpr hle)
  rw [map_sub] at hnn
  filter_upwards [Lp.coeFn_sub (markovL1Op P t g₂) (markovL1Op P t g₁), hnn] with x hx hn
  rw [Pi.zero_apply, hx, Pi.sub_apply, sub_nonneg] at hn; exact hn

/-- Semigroup property `markovL1Op P (s + t) g = markovL1Op P s (markovL1Op P t g)` (`s, t ≥ 0`). -/
lemma markovL1Op_add [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (g : Lp ℝ 1 μ) :
    markovL1Op P (s + t) g = markovL1Op P s (markovL1Op P t g) := by
  have hcomp : markovL1Op P (s + t) = (markovL1Op P s).comp (markovL1Op P t) := by
    refine (markovL1Op_unique hS hM (s + t)
      ((markovL1Op P s).comp (markovL1Op P t)) fun f ↦ ?_).symm
    rw [ContinuousLinearMap.comp_apply, markovL1Op_lp2ToLp1 hS hM t f,
      markovL1Op_lp2ToLp1 hS hM s _, ← P.realOperator_add_apply s t hs ht f]
  exact DFunLike.congr_fun hcomp g

/-- Identity action `markovL1Op P 0 g = g` at `t = 0`. -/
@[simp]
lemma markovL1Op_zero [IsFiniteMeasure μ]
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)) (g : Lp ℝ 1 μ) :
    markovL1Op P 0 g = g := by
  have hbound : ∀ u : Lp ℝ 2 μ,
      ‖((lp2ToLp1 μ).comp (P.realOperator 0).toLinearMap) u‖ ≤ 1 * ‖lp2ToLp1 μ u‖ := fun u ↦ by
    rw [one_mul, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, P.realOperator_zero,
      ContinuousLinearMap.id_apply]
  have heq : ∀ f : Lp ℝ 2 μ, markovL1Op P 0 (lp2ToLp1 μ f) = lp2ToLp1 μ f := fun f ↦ by
    have h0 : markovL1Op P 0 (lp2ToLp1 μ f) = lp2ToLp1 μ (P.realOperator 0 f) :=
      LinearMap.extendOfNorm_eq denseRange_lp2ToLp1 ⟨1, hbound⟩ f
    rwa [P.realOperator_zero, ContinuousLinearMap.id_apply] at h0
  exact tendsto_nhds_unique
    (((markovL1Op P 0).continuous.tendsto g).comp (tendsto_symmTrunc_lp1 g))
    (by simpa only [Function.comp_def, heq] using tendsto_symmTrunc_lp1 g)

/-- Constant preservation of `markovL1Op P t` on `lp2ToLp1 μ (Lp.const 2 μ c)`. -/
lemma markovL1Op_const [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t c : ℝ) :
    markovL1Op P t (lp2ToLp1 μ (Lp.const 2 μ c)) = lp2ToLp1 μ (Lp.const 2 μ c) := by
  rw [markovL1Op_lp2ToLp1 hS hM t (Lp.const 2 μ c), hM.realOperator_const t c]

/-- If `f^2 ∈ L^2(μ)`, then `(P.realOperator t f)^2 ∈ L^2(μ)` for every `t : ℝ`. -/
lemma memLp_sq_realOperator [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hM : IsMarkovL2Semigroup P) (t : ℝ) {f : Lp ℝ 2 μ}
    (hf2 : MemLp (fun x ↦ f x ^ 2) 2 μ) :
    MemLp (fun x ↦ P.realOperator t f x ^ 2) 2 μ := by
  set f_sq := hf2.toLp (fun x ↦ f x ^ 2)
  refine (Lp.memLp (P.realOperator t f_sq)).of_le
    ((Lp.aestronglyMeasurable (P.realOperator t f)).pow 2) ?_
  filter_upwards [sq_realOperator_le_realOperator_sq hM t (f := f) (f_sq := f_sq) hf2.coeFn_toLp]
    with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]; exact hx.trans (le_abs_self _)

/-- $L^4$ contraction for a self-adjoint Markov $C_0$-semigroup. -/
theorem l4_contraction [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t : ℝ) {f : Lp ℝ 2 μ}
    (hf2 : MemLp (fun x ↦ f x ^ 2) 2 μ) :
    MemLp (fun x ↦ P.realOperator t f x ^ 2) 2 μ ∧
      ∫ x, P.realOperator t f x ^ 4 ∂μ ≤ ∫ x, f x ^ 4 ∂μ := by
  have hpt_mem := memLp_sq_realOperator hM t hf2
  refine ⟨hpt_mem, ?_⟩
  let f_sq := hf2.toLp (fun x ↦ f x ^ 2)
  let p_sq := hpt_mem.toLp (fun x ↦ P.realOperator t f x ^ 2)
  have hint : ∫ x, P.realOperator t f x ^ 4 ∂μ ≤ ∫ x, P.realOperator t f_sq x ^ 2 ∂μ := by
    refine integral_mono_ae
      ((Lp.memLp p_sq).integrable_sq.congr (hpt_mem.coeFn_toLp.mono fun x hx ↦ by
        dsimp only [p_sq]; rw [hx]; ring))
      (Lp.memLp (P.realOperator t f_sq)).integrable_sq ?_
    filter_upwards [sq_realOperator_le_realOperator_sq hM t (f := f) (f_sq := f_sq)
      hf2.coeFn_toLp] with x hx
    rw [show P.realOperator t f x ^ 4 = (P.realOperator t f x ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) hx 2
  have hnorm : ‖P.realOperator t f_sq‖ ^ 2 ≤ ‖f_sq‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_realOperator_le hS hM t f_sq) 2
  rw [norm_sq_eq_integral_sq, norm_sq_eq_integral_sq] at hnorm
  exact hint.trans (hnorm.trans_eq (integral_congr_ae (hf2.coeFn_toLp.mono fun x hx ↦ by
    dsimp only [f_sq]; rw [hx]; ring)))

/-- $L^4$ convergence of symmetric truncations `symmTrunc n f` whenever `f^2 ∈ L^2(μ)`. -/
theorem tendsto_l4_of_memLp_sq [IsFiniteMeasure μ] {f : Lp ℝ 2 μ}
    (hf2 : MemLp (fun x ↦ f x ^ 2) 2 μ) :
    Tendsto (fun n : ℕ ↦ ∫ x, (symmTrunc n f x - f x) ^ 4 ∂μ) atTop (𝓝 0) := by
  have ht := tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 4)
    (F := fun n x ↦ (symmTrunc n f x - f x) ^ 4)
    (fun n ↦ ((memLp_symmTrunc_two n (Lp.aestronglyMeasurable f)).aestronglyMeasurable.sub
      (Lp.aestronglyMeasurable f)).pow 4)
    (hf2.integrable_sq.congr (ae_of_all _ fun _ ↦ by ring))
    (fun n ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Even.pow_nonneg (by decide) _),
        show (symmTrunc n f x - f x) ^ 4 = |symmTrunc n f x - f x| ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
        show f x ^ 4 = |f x| ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_symmTrunc_sub_le n f x) 4)
    (ae_of_all _ fun x ↦ by simpa using (tendsto_symmTrunc_sub_ae f x).pow 4)
  simpa using ht

private lemma add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : (a + b) ^ 4 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := by
    rw [show (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

private lemma integrable_pow_four_of_memLp_sq {f : E → ℝ}
    (hf2 : MemLp (fun x ↦ f x ^ 2) 2 μ) : Integrable (fun x ↦ f x ^ 4) μ :=
  hf2.integrable_sq.congr (ae_of_all _ fun _ ↦ by ring)

private lemma memLp_sq_sub_of_memLp_sq {u v : Lp ℝ 2 μ}
    (hu2 : MemLp (fun x ↦ u x ^ 2) 2 μ) (hv2 : MemLp (fun x ↦ v x ^ 2) 2 μ) :
    MemLp (fun x ↦ (u - v) x ^ 2) 2 μ := by
  rw [memLp_two_iff_integrable_sq (f := fun x ↦ (u - v) x ^ 2)
    ((Lp.aestronglyMeasurable (u - v)).pow 2)]
  have h4 : Integrable (fun x ↦ (u x - v x) ^ 4) μ := by
    refine ((integrable_pow_four_of_memLp_sq hu2).const_mul 8 |>.add
      ((integrable_pow_four_of_memLp_sq hv2).const_mul 8)).mono'
      (((Lp.aestronglyMeasurable u).sub (Lp.aestronglyMeasurable v)).pow 4) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Even.pow_nonneg (by decide) _), show u x - v x = u x + (-v x) by ring]
    have hle := add_pow_four_le (u x) (-v x)
    rw [show (-v x) ^ 4 = v x ^ 4 by ring] at hle
    change (u x + -v x) ^ 4 ≤ 8 * u x ^ 4 + 8 * v x ^ 4; linarith
  exact h4.congr ((Lp.coeFn_sub u v).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply]; ring)

private lemma integral_pow_four_realOperator_diff_le [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {f : Lp ℝ 2 μ} (hf2 : MemLp (fun x ↦ f x ^ 2) 2 μ) {s r d : ℝ}
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hadd : r = s + d) :
    ∫ x, (P.realOperator r f x - P.realOperator s f x) ^ 4 ∂μ ≤
      ∫ x, (P.realOperator d f x - f x) ^ 4 ∂μ := by
  have hdm := memLp_sq_sub_of_memLp_sq (memLp_sq_realOperator hM d hf2) hf2
  have hl4 := (l4_contraction hS hM s hdm).2
  have h1 : ∫ x, P.realOperator s (P.realOperator d f - f) x ^ 4 ∂μ =
      ∫ x, (P.realOperator r f x - P.realOperator s f x) ^ 4 ∂μ := by
    rw [map_sub, ← P.realOperator_add_apply s d hs hd f, ← hadd]
    exact integral_congr_ae ((Lp.coeFn_sub (P.realOperator r f) (P.realOperator s f)).mono
      fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply])
  have h2 : ∫ x, (P.realOperator d f - f) x ^ 4 ∂μ = ∫ x, (P.realOperator d f x - f x) ^ 4 ∂μ :=
    integral_congr_ae ((Lp.coeFn_sub (P.realOperator d f) f).mono fun _ hx ↦ by
      dsimp only; rw [hx, Pi.sub_apply])
  rwa [h1, h2] at hl4

private lemma tendsto_realOperator_l4_zero_of_memLp_sq [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) {f : Lp ℝ 2 μ}
    (hf2 : MemLp (fun x ↦ f x ^ 2) 2 μ) :
    Tendsto (fun h : ℝ ↦ ∫ x, (P.realOperator h f x - f x) ^ 4 ∂μ) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_l4_of_memLp_sq hf2)) (ε / 144) (by positivity)
  have hN_lt : ∫ x, (symmTrunc N f x - f x) ^ 4 ∂μ < ε / 144 := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
      Even.pow_nonneg (by decide) _)] at h
  set fn : Lp ℝ 2 μ := (memLp_symmTrunc_two N (Lp.aestronglyMeasurable f)).toLp (symmTrunc N f)
  have hfn_bdd : ∀ᵐ x ∂μ, |fn x| ≤ (N : ℝ) :=
    (memLp_symmTrunc_two N (Lp.aestronglyMeasurable f)).coeFn_toLp.mono fun x hx ↦
      hx ▸ abs_symmTrunc_le N f x
  have hfn2 : MemLp (fun x ↦ fn x ^ 2) 2 μ :=
    MemLp.of_bound ((Lp.aestronglyMeasurable fn).pow 2) ((N : ℝ) ^ 2)
      (hfn_bdd.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hfn_l2_tend : Tendsto (fun h : ℝ ↦ ‖P.realOperator h fn - fn‖) (𝓝 0) (𝓝 0) := by
    have hc := (P.realOperator_continuousAt_zero fn).tendsto.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ fn) (𝓝 0) (𝓝 fn))
    rw [P.realOperator_zero, ContinuousLinearMap.id_apply, sub_self] at hc
    simpa only [norm_zero] using hc.norm
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((Metric.tendsto_nhds.mp hfn_l2_tend)
      (Real.sqrt (ε / (2 * (64 * (4 * ((N : ℝ) ^ 2 + 1)))))) (Real.sqrt_pos.mpr (by positivity)))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun {h} hh ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
    Even.pow_nonneg (by decide) _)]
  have hPfn_bdd : ∀ᵐ x ∂μ, |P.realOperator h fn x| ≤ (N : ℝ) := by
    have h1 := realOperator_mono_ae hM h (f := fn) (g := Lp.const 2 μ (N : ℝ))
      (by filter_upwards [hfn_bdd, coeFn_lpConst μ N] with x hx hc; rw [hc]; exact (abs_le.mp hx).2)
    have h2 := realOperator_mono_ae hM h (f := Lp.const 2 μ (-(N : ℝ))) (g := fn)
      (by filter_upwards [hfn_bdd, coeFn_lpConst μ (-N)] with x hx hc
          rw [hc]; exact (abs_le.mp hx).1)
    rw [hM.realOperator_const] at h1 h2
    filter_upwards [h1, h2, coeFn_lpConst μ N, coeFn_lpConst μ (-N)] with x hx1 hx2 hc1 hc2
    rw [hc1] at hx1; rw [hc2] at hx2; exact abs_le.mpr ⟨hx2, hx1⟩
  have hdiff_mem := memLp_sq_sub_of_memLp_sq hf2 hfn2
  have hmid_pt : (fun x ↦ (P.realOperator h fn x - fn x) ^ 4) ≤ᵐ[μ]
      fun x ↦ 4 * ((N : ℝ) ^ 2 + 1) * (P.realOperator h fn - fn) x ^ 2 := by
    filter_upwards [hfn_bdd, hPfn_bdd, Lp.coeFn_sub (P.realOperator h fn) fn] with x _ _ hsx
    have habs : |P.realOperator h fn x - fn x| ≤ 2 * (N : ℝ) := (abs_sub _ _).trans (by linarith)
    have hsq : (P.realOperator h fn x - fn x) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
    rw [hsx, Pi.sub_apply, show (P.realOperator h fn x - fn x) ^ 4 =
      (P.realOperator h fn x - fn x) ^ 2 * (P.realOperator h fn x - fn x) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hsq.trans (by linarith)) (sq_nonneg _)
  have hmid_int : Integrable (fun x ↦ (P.realOperator h fn x - fn x) ^ 4) μ :=
    (integrable_pow_four_of_memLp_sq (memLp_sq_sub_of_memLp_sq
      (memLp_sq_realOperator hM h hfn2) hfn2)).congr
      ((Lp.coeFn_sub (P.realOperator h fn) fn).mono fun _ hx ↦ by
        dsimp only; rw [hx, Pi.sub_apply])
  have hmid : ∫ x, (P.realOperator h fn x - fn x) ^ 4 ∂μ ≤
      4 * ((N : ℝ) ^ 2 + 1) * ‖P.realOperator h fn - fn‖ ^ 2 := by
    refine (integral_mono_ae hmid_int
      ((Lp.memLp (P.realOperator h fn - fn)).integrable_sq.const_mul _) hmid_pt).trans_eq ?_
    rw [integral_const_mul, norm_sq_eq_integral_sq]
  have hnorm_lt := hδ hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hnorm_lt
  have hsq_lt := (pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) (by norm_num)).trans_eq
    (Real.sq_sqrt (by positivity))
  have hmid_lt : 64 * ∫ x, (P.realOperator h fn x - fn x) ^ 4 ∂μ < ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hmid (by norm_num : (0 : ℝ) ≤ 64)
    have h2 : 64 * (4 * ((N : ℝ) ^ 2 + 1) * ‖P.realOperator h fn - fn‖ ^ 2) < ε / 2 := by
      rw [← mul_assoc]
      calc (64 * (4 * ((N : ℝ) ^ 2 + 1))) * ‖P.realOperator h fn - fn‖ ^ 2 <
          (64 * (4 * ((N : ℝ) ^ 2 + 1))) * (ε / (2 * (64 * (4 * ((N : ℝ) ^ 2 + 1))))) :=
            mul_lt_mul_of_pos_left hsq_lt (by positivity)
        _ = ε / 2 := by field_simp
    linarith
  have hsplit : (fun x ↦ (P.realOperator h f x - f x) ^ 4) ≤ᵐ[μ]
      fun x ↦ 8 * P.realOperator h (f - fn) x ^ 4 +
        64 * (P.realOperator h fn x - fn x) ^ 4 + 64 * (f - fn) x ^ 4 := by
    filter_upwards [Lp.coeFn_sub f fn,
      show (P.realOperator h (f - fn) : E → ℝ) =ᵐ[μ]
        fun x ↦ P.realOperator h f x - P.realOperator h fn x by
        rw [map_sub]; exact Lp.coeFn_sub _ _] with x hsub hPsub
    rw [show P.realOperator h f x - f x =
      P.realOperator h (f - fn) x + ((P.realOperator h fn x - fn x) + (-(f - fn) x)) by
      rw [hPsub, hsub, Pi.sub_apply]; ring]
    have ha := add_pow_four_le (P.realOperator h (f - fn) x)
      ((P.realOperator h fn x - fn x) + (-(f - fn) x))
    have hb := add_pow_four_le (P.realOperator h fn x - fn x) (-(f - fn) x)
    rw [show (-(f - fn) x) ^ 4 = (f - fn) x ^ 4 by ring] at hb
    linarith
  have hi_l : Integrable (fun x ↦ (P.realOperator h f x - f x) ^ 4) μ :=
    (integrable_pow_four_of_memLp_sq (memLp_sq_sub_of_memLp_sq
      (memLp_sq_realOperator hM h hf2) hf2)).congr
      ((Lp.coeFn_sub (P.realOperator h f) f).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply])
  have hi1 := (integrable_pow_four_of_memLp_sq (memLp_sq_realOperator hM h hdiff_mem)).const_mul 8
  have hi2 := hmid_int.const_mul 64
  have hi3 := (integrable_pow_four_of_memLp_sq hdiff_mem).const_mul 64
  have hi12 : Integrable (fun x ↦ 8 * P.realOperator h (f - fn) x ^ 4 +
      64 * (P.realOperator h fn x - fn x) ^ 4) μ := hi1.add hi2
  have hint_mono := integral_mono_ae hi_l (hi12.add hi3) hsplit
  simp only [Pi.add_apply] at hint_mono
  rw [integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_mono
  have h1_bound := (l4_contraction hS hM h hdiff_mem).2
  have hdiff_eq : ∫ x, (f - fn) x ^ 4 ∂μ = ∫ x, (symmTrunc N f x - f x) ^ 4 ∂μ :=
    integral_congr_ae (by
      filter_upwards [Lp.coeFn_sub f fn,
        (memLp_symmTrunc_two N (Lp.aestronglyMeasurable f)).coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2]; ring)
  linarith

/-- $L^4$ orbit continuity `r ↦ P.realOperator r f` whenever `f^2 ∈ L^2(μ)`. -/
theorem tendsto_realOperator_l4_of_memLp_sq [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) {f : Lp ℝ 2 μ}
    (hf2 : MemLp (fun x ↦ f x ^ 2) 2 μ) (s : ℝ) :
    Tendsto (fun r : ℝ ↦ ∫ x, (P.realOperator r f x - P.realOperator s f x) ^ 4 ∂μ)
      (𝓝 s) (𝓝 0) := by
  have ht0 := tendsto_realOperator_l4_zero_of_memLp_sq hS hM hf2
  rw [Metric.tendsto_nhds] at ht0 ⊢; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (ht0 ε hε)
  rw [Metric.eventually_nhds_iff]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine ⟨-s, by linarith, fun {r} hr ↦ ?_⟩
    have hr_neg : r < 0 := by rw [Real.dist_eq] at hr; linarith [(abs_lt.mp hr).2]
    rw [P.realOperator_of_nonpos_apply hr_neg.le, P.realOperator_of_nonpos_apply hs.le]
    simpa [sub_self] using hε
  · refine ⟨δ, hδ_pos, fun {r} hr ↦ ?_⟩
    rw [P.realOperator_zero, ContinuousLinearMap.id_apply]; exact hδ hr
  · refine ⟨min s δ, lt_min hs hδ_pos, fun {r} hr ↦ ?_⟩
    rw [Real.dist_eq] at hr
    have hr_pos : 0 < r := by linarith [(abs_lt.mp hr).1, min_le_left s δ]
    have hrs_lt : |r - s| < δ := lt_of_lt_of_le hr (min_le_right s δ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
      Even.pow_nonneg (by decide) _)]
    rcases le_total s r with hsr | hrs
    · have h0 := hδ (by simpa only [Real.dist_eq, sub_zero] using hrs_lt)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
        Even.pow_nonneg (by decide) _)] at h0
      exact (integral_pow_four_realOperator_diff_le hS hM hf2 hs.le (sub_nonneg.mpr hsr)
        (by ring)).trans_lt h0
    · have h0 := hδ (by simpa only [Real.dist_eq, sub_zero, abs_sub_comm] using hrs_lt)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
        Even.pow_nonneg (by decide) _)] at h0
      have hsymm : ∫ x, (P.realOperator r f x - P.realOperator s f x) ^ 4 ∂μ =
          ∫ x, (P.realOperator s f x - P.realOperator r f x) ^ 4 ∂μ := by
        congr 1; ext x; ring
      rw [hsymm]
      exact (integral_pow_four_realOperator_diff_le hS hM hf2 hr_pos.le (sub_nonneg.mpr hrs)
        (by ring)).trans_lt h0

private lemma neg_exp_neg_one_le_mul_log {x : ℝ} (hx : 0 ≤ x) :
    -Real.exp (-1) ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [Real.exp_nonneg]
  · have hlog := Real.one_sub_inv_le_log_of_pos (mul_pos (Real.exp_pos 1) hx_pos)
    rw [Real.log_mul (Real.exp_ne_zero 1) hx_pos.ne', Real.log_exp] at hlog
    have he : (Real.exp 1 * x)⁻¹ = Real.exp (-1) / x := by
      rw [Real.exp_neg, div_eq_mul_inv, mul_inv]
    rw [he] at hlog
    have hlog' : -Real.exp (-1) / x ≤ Real.log x := by rw [neg_div]; linarith
    simpa only [mul_div_cancel₀ _ hx_pos.ne'] using mul_le_mul_of_nonneg_left hlog' hx_pos.le

/-- Pointwise Jensen inequality for `x ↦ x * log x` under `markovL1Op`. -/
lemma mul_log_realOperator_le_markovL1Op [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t : ℝ)
    {f : Lp ℝ 2 μ} (hf_nn : 0 ≤ᵐ[μ] f)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) μ) :
    (fun x ↦ P.realOperator t f x * Real.log (P.realOperator t f x)) ≤ᵐ[μ]
      (markovL1Op P t ((memLp_one_iff_integrable.mpr hf_log).toLp
        (fun x ↦ f x * Real.log (f x))) : E → ℝ) := by
  set g_log : Lp ℝ 1 μ :=
    (memLp_one_iff_integrable.mpr hf_log).toLp (fun x ↦ f x * Real.log (f x))
  have hq : ∀ q : ℚ, 0 < q → ∀ᵐ x ∂μ,
      (Real.log (q : ℝ) + 1) * P.realOperator t f x - (q : ℝ) ≤ markovL1Op P t g_log x := by
    intro q hq_pos
    let lhs_lp : Lp ℝ 1 μ :=
      (Real.log (q : ℝ) + 1) • lp2ToLp1 μ f - lp2ToLp1 μ (Lp.const 2 μ (q : ℝ))
    have hle_lp : (lhs_lp : E → ℝ) ≤ᵐ[μ] (g_log : E → ℝ) := by
      filter_upwards [Lp.coeFn_sub ((Real.log (q : ℝ) + 1) • lp2ToLp1 μ f)
          (lp2ToLp1 μ (Lp.const 2 μ (q : ℝ))),
        Lp.coeFn_smul (Real.log (q : ℝ) + 1) (lp2ToLp1 μ f),
        coeFn_lp2ToLp1 f, coeFn_lp2ToLp1 (Lp.const 2 μ (q : ℝ)), coeFn_lpConst μ (q : ℝ),
        (memLp_one_iff_integrable.mpr hf_log).coeFn_toLp, hf_nn] with x h1 h2 h3 h4 h5 h6 hfx
      dsimp only [lhs_lp]
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, h5, h6]
      have hdef := entropyDefect_nonneg (Rat.cast_pos.mpr hq_pos) hfx
      rw [entropyDefect_apply] at hdef; linarith
    have hmap := markovL1Op_mono_ae hS hM t hle_lp
    rw [show markovL1Op P t lhs_lp = (Real.log (q : ℝ) + 1) • lp2ToLp1 μ (P.realOperator t f) -
        lp2ToLp1 μ (Lp.const 2 μ (q : ℝ)) by
      dsimp only [lhs_lp]
      rw [map_sub, map_smul, markovL1Op_lp2ToLp1 hS hM t f,
        markovL1Op_const hS hM t (q : ℝ)]] at hmap
    filter_upwards [hmap,
      Lp.coeFn_sub ((Real.log (q : ℝ) + 1) • lp2ToLp1 μ (P.realOperator t f))
        (lp2ToLp1 μ (Lp.const 2 μ (q : ℝ))),
      Lp.coeFn_smul (Real.log (q : ℝ) + 1) (lp2ToLp1 μ (P.realOperator t f)),
      coeFn_lp2ToLp1 (P.realOperator t f), coeFn_lp2ToLp1 (Lp.const 2 μ (q : ℝ)),
      coeFn_lpConst μ (q : ℝ)] with x hx h1 h2 h3 h4 h5
    rwa [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, h5] at hx
  filter_upwards [ae_all_iff.mpr (fun q : { q : ℚ // 0 < q } ↦ hq q.val q.property),
    hM.realOperator_nonneg t hf_nn] with x hx hnn
  set y := P.realOperator t f x
  change 0 ≤ y at hnn
  rcases hnn.eq_or_lt with hy0 | hy_pos
  · rw [← hy0, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hq_val := hx ⟨1 / ((n : ℚ) + 1), by positivity⟩
    rw [← hy0, mul_zero, zero_sub] at hq_val
    have hq_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
    rw [hq_cast] at hq_val; linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont : ContinuousAt (fun r : ℝ ↦ (Real.log r + 1) * y - r) y :=
      (((Real.continuousAt_log hy_pos.ne').add continuousAt_const).mul continuousAt_const).sub
        continuousAt_id
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨q, hq1, hq2⟩ :=
      exists_rat_btwn (max_lt (by linarith : y / 2 < y) (by linarith : y - δ < y))
    have hq_pos : 0 < q :=
      Rat.cast_pos.mp (lt_of_le_of_lt (le_max_of_le_left (by positivity)) hq1)
    have hq_near := hδ (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (y / 2) (y - δ)], by linarith⟩)
    rw [Real.dist_eq, show (Real.log y + 1) * y - y = y * Real.log y by ring] at hq_near
    linarith [hx ⟨q, hq_pos⟩, (abs_lt.mp hq_near).1]

/-- Integrability of `(P.realOperator t f) * log(P.realOperator t f)` under `hf_nn` and `hf_log`. -/
lemma integrable_realOperator_mul_log [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t : ℝ)
    {f : Lp ℝ 2 μ} (hf_nn : 0 ≤ᵐ[μ] f)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) μ) :
    Integrable (fun x ↦ P.realOperator t f x * Real.log (P.realOperator t f x)) μ :=
  integrable_of_le_of_le
    (Real.continuous_mul_log.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (P.realOperator t f)))
    ((hM.realOperator_nonneg t hf_nn).mono fun _ hx ↦ neg_exp_neg_one_le_mul_log hx)
    (mul_log_realOperator_le_markovL1Op hS hM t hf_nn hf_log)
    (integrable_const _) (memLp_one_iff_integrable.mp (Lp.memLp (markovL1Op P t _)))

/-- Contraction of functional entropy under a self-adjoint Markov $C_0$-semigroup. -/
theorem entropy_realOperator_le [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P) (t : ℝ)
    {f : Lp ℝ 2 μ} (hf_nn : 0 ≤ᵐ[μ] f)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) μ) :
    μ.entropy (P.realOperator t f) ≤ μ.entropy f := by
  set g_log : Lp ℝ 1 μ :=
    (memLp_one_iff_integrable.mpr hf_log).toLp (fun x ↦ f x * Real.log (f x))
  have hle := integral_mono_ae (integrable_realOperator_mul_log hS hM t hf_nn hf_log)
    (memLp_one_iff_integrable.mp (Lp.memLp (markovL1Op P t g_log)))
    (mul_log_realOperator_le_markovL1Op hS hM t hf_nn hf_log)
  rw [integral_markovL1Op_eq hS hM t g_log,
    integral_congr_ae (memLp_one_iff_integrable.mpr hf_log |>.coeFn_toLp)] at hle
  rw [Measure.entropy_def, Measure.entropy_def, integral_realOperator_eq hS hM t f]
  linarith

/-- Attainment of `l2SpectralGap P` when `IsSpectralGap P 0` holds and a nonzero mean-zero
observable exists in `Lp ℝ 2 μ`. -/
theorem isSpectralGap_l2SpectralGap
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (h0 : IsSpectralGap P 0)
    (hw : ∃ f : Lp ℝ 2 μ, ∫ x, f x ∂μ = 0 ∧ f ≠ 0) :
    IsSpectralGap P (l2SpectralGap P) := by
  let S : Set ℝ := { lam : ℝ | IsSpectralGap P lam }
  have hclosed : IsClosed S := by
    have hS_eq : S = Set.Ici (0 : ℝ) ∩
        ⋂ (f : { f : Lp ℝ 2 μ // ∫ x, f x ∂μ = 0 }) (t : ℝ≥0),
          { lam : ℝ | ‖P t f.val‖ ≤ Real.exp (-lam * (t : ℝ)) * ‖f.val‖ } := by
      ext lam
      simp only [S, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter, Set.mem_ofPred_eq,
        Subtype.forall, isSpectralGap_def]
    rw [hS_eq]
    refine isClosed_Ici.inter (isClosed_iInter fun f ↦ isClosed_iInter fun t ↦
      isClosed_le continuous_const
        ((Real.continuous_exp.comp ((continuous_neg).mul continuous_const)).mul continuous_const))
  have hbdd : BddAbove S := by
    obtain ⟨f, hf_int, hf_ne⟩ := hw
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((Metric.tendsto_nhds.mp (P.continuousAt_zero_tendsto f)) (‖f‖ / 2) (by positivity))
    let t₀ : ℝ≥0 := ⟨min (δ / 2) 1, by positivity⟩
    have ht₀_pos : 0 < (t₀ : ℝ) := lt_min (half_pos hδ_pos) zero_lt_one
    have hnorm_diff := hδ (y := t₀) (by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t₀.coe_nonneg]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
    rw [dist_eq_norm] at hnorm_diff
    have hnorm_ge : ‖f‖ / 2 ≤ ‖P t₀ f‖ := by
      have htri := norm_sub_norm_le f (P t₀ f); rw [norm_sub_rev] at htri; linarith
    refine ⟨Real.log 2 / (t₀ : ℝ), fun lam hlam ↦ ?_⟩
    have hexp_ge : 1 / 2 ≤ Real.exp (-lam * (t₀ : ℝ)) :=
      le_of_mul_le_mul_right (by linarith [hlam.2 f hf_int t₀]) hf_pos
    have hlog := Real.log_le_log (by positivity) hexp_ge
    rw [Real.log_exp, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hlog
    rw [le_div_iff₀ ht₀_pos]; linarith
  exact hclosed.csSup_mem ⟨0, h0⟩ hbdd

/-- Attainment of `l2SpectralGap P` for any self-adjoint Markov $C_0$-semigroup on a finite measure
space admitting a nonzero mean-zero observable. -/
theorem isSpectralGap_l2SpectralGap_of_selfAdjoint_markov [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    (hw : ∃ f : Lp ℝ 2 μ, ∫ x, f x ∂μ = 0 ∧ f ≠ 0) :
    IsSpectralGap P (l2SpectralGap P) :=
  isSpectralGap_l2SpectralGap ⟨le_rfl, fun f _ t ↦ by
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, ← P.realOperator_coe]
    exact norm_realOperator_le hS hM (t : ℝ) f⟩ hw

end MarkovL2Properties

end ProbabilityTheory
