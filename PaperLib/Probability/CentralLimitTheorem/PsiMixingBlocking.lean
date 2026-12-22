module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.Probability.Independence.InfinitePi

/-!
# Multiplicative `ψ`-Mixing, Observable Covariance Factorization, and Block-Exponential Bounds

This module defines multiplicative `ψ`-mixing (`ProbabilityTheory.IsPsiMixing`) for a sequence
of random variables `X : ℕ → Ω → E` on a probability space `(Ω, P)` with respect to the
block `σ`-algebras `TauCeti.Probability.blockSigma X (Set.Icc a b)` and establishes:

* monotonicity in `ψ` (`ProbabilityTheory.IsPsiMixing.mono`);
* mutual independence implies `ψ`-mixing with rate `ψ ≡ 0`
  (`ProbabilityTheory.IsPsiMixing.of_iIndepFun`) plus a `[Nontrivial]` i.i.d. witness
  (`ProbabilityTheory.exists_isPsiMixing_iid_witness`);
* bounded observable covariance factorization:
  `‖E[U V] - E[U] E[V]‖ ≤ ψ (c - b) * E‖U‖ * E‖V‖`
  (`ProbabilityTheory.IsPsiMixing.norm_integral_mul_sub_mul_integral_le`);
* within-block exponential approximation and inter-block tail covariance bounds for
  `Complex.exp (Complex.I * ∑ j ∈ Finset.Ico a b, (X j ω : ℂ))`
  (`ProbabilityTheory.integral_exp_I_mul_sub_one_re_eq`,
  `ProbabilityTheory.norm_integral_exp_Ico_sub_exp_sum_le`,
  `ProbabilityTheory.norm_cov_exp_Ico_sub_one_tail_le`).

## Main declarations

* `ProbabilityTheory.IsPsiMixing`, `ProbabilityTheory.isPsiMixing_def`,
  `ProbabilityTheory.isPsiMixing_iff`, `ProbabilityTheory.IsPsiMixing.mono`,
  `ProbabilityTheory.IsPsiMixing.of_iIndepFun`,
  `ProbabilityTheory.IsPsiMixing.norm_integral_mul_sub_mul_integral_le`,
  `ProbabilityTheory.exists_isPsiMixing_iid_witness`.
* `ProbabilityTheory.integral_exp_I_mul_sub_one_re_eq`,
  `ProbabilityTheory.norm_integral_exp_Ico_sub_exp_sum_le`,
  `ProbabilityTheory.norm_cov_exp_Ico_sub_one_tail_le`.

## References

* Gabriela Ileana Sebe, Dan Lascu, Bilel Selmi, *On the Extreme Value Behavior of
  $\vartheta$-Expansions*, arXiv:2309.12654 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real
open scoped Topology

namespace ProbabilityTheory

/-! ### Multiplicative `ψ`-Mixing and Observable Covariance Factorization -/

/-- Multiplicative `ψ`-mixing of a sequence of random variables `X : ℕ → Ω → E` on `(Ω, P)`
with rate `ψ : ℕ → ℝ`: for any `a ≤ b < c ≤ d` and any events `A` measurable with respect to
`TauCeti.Probability.blockSigma X (Set.Icc a b)` and `B` measurable with respect to
`TauCeti.Probability.blockSigma X (Set.Icc c d)`,
`|P.real (A ∩ B) - P.real A * P.real B| ≤ ψ (c - b) * P.real A * P.real B`. -/
def IsPsiMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (P : Measure Ω) (ψ : ℕ → ℝ) : Prop :=
  ∀ ⦃a b c d : ℕ⦄, a ≤ b → b < c → c ≤ d →
    ∀ ⦃A B : Set Ω⦄,
      MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc a b)] A →
      MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc c d)] B →
      |P.real (A ∩ B) - P.real A * P.real B| ≤ ψ (c - b) * P.real A * P.real B

/-- Definitional unfolding of `ProbabilityTheory.IsPsiMixing`. -/
theorem isPsiMixing_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (P : Measure Ω) (ψ : ℕ → ℝ) :
    IsPsiMixing X P ψ =
      (∀ ⦃a b c d : ℕ⦄, a ≤ b → b < c → c ≤ d →
        ∀ ⦃A B : Set Ω⦄,
          MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc a b)] A →
          MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc c d)] B →
          |P.real (A ∩ B) - P.real A * P.real B| ≤ ψ (c - b) * P.real A * P.real B) := (rfl)

/-- Equivalence characterization of `ProbabilityTheory.IsPsiMixing`. -/
@[simp, grind =]
theorem isPsiMixing_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} {ψ : ℕ → ℝ} :
    IsPsiMixing X P ψ ↔
      ∀ ⦃a b c d : ℕ⦄, a ≤ b → b < c → c ≤ d →
        ∀ ⦃A B : Set Ω⦄,
          MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc a b)] A →
          MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc c d)] B →
          |P.real (A ∩ B) - P.real A * P.real B| ≤ ψ (c - b) * P.real A * P.real B := by rfl

/-- Monotonicity of `ProbabilityTheory.IsPsiMixing` in the mixing rate `ψ`. -/
theorem IsPsiMixing.mono {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} {ψ ψ' : ℕ → ℝ} (hmix : IsPsiMixing X P ψ)
    (hψ : ∀ d, ψ d ≤ ψ' d) : IsPsiMixing X P ψ' := by
  intro a b c d hab hbc hcd A B hA hB
  refine (hmix hab hbc hcd hA hB).trans ?_
  have hP_nn : 0 ≤ P.real A * P.real B := mul_nonneg measureReal_nonneg measureReal_nonneg
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hψ (c - b)) hP_nn

/-- Any mutually independent sequence of measurable random variables is `ψ`-mixing with rate
`ψ ≡ 0`. -/
theorem IsPsiMixing.of_iIndepFun {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} (hind : iIndepFun X P) (hX : ∀ j, Measurable (X j)) :
    IsPsiMixing X P (fun _ ↦ 0) := by
  intro a b c d _ hbc _ A B hA hB
  have hdisj : Disjoint (Set.Icc a b) (Set.Icc c d) := Set.disjoint_left.mpr fun j hj1 hj2 ↦
    not_lt_of_ge hj1.2 (lt_of_lt_of_le hbc hj2.1)
  have hind_blocks : Indep (TauCeti.Probability.blockSigma X (Set.Icc a b))
      (TauCeti.Probability.blockSigma X (Set.Icc c d)) P :=
    TauCeti.Probability.indep_blockSigma_of_disjoint hind hX hdisj
  have hAB : P (A ∩ B) = P A * P B := by simpa using hind_blocks A B hA hB
  have hreal : P.real (A ∩ B) = P.real A * P.real B := by
    simp only [Measure.real, hAB, ENNReal.toReal_mul]
  simp [hreal]

private lemma exists_finset_approxBounded {Ω : Type*} [m : MeasurableSpace Ω]
    {U : Ω → ℂ} (hU : Measurable U) {M : ℝ} (hM : 0 ≤ M) (hU_bdd : ∀ ω, ‖U ω‖ ≤ M) :
    ∃ (Uₙ : ℕ → Ω → ℂ) (R : ℕ → Finset ℂ),
      (∀ n ω, ‖Uₙ n ω‖ ≤ M) ∧
      (∀ ω, Tendsto (fun n ↦ Uₙ n ω) atTop (𝓝 (U ω))) ∧
      (∀ n ω, Uₙ n ω ∈ R n) ∧
      (∀ n x, MeasurableSet[m] (Uₙ n ⁻¹' {x})) := by
  have hU_sm : StronglyMeasurable U := hU.stronglyMeasurable
  refine ⟨fun n ω ↦ hU_sm.approxBounded M n ω, fun n ↦ (hU_sm.approxBounded M n).range,
    fun n ω ↦ hU_sm.norm_approxBounded_le hM n ω,
    fun ω ↦ StronglyMeasurable.tendsto_approxBounded_of_norm_le hU_sm (hU_bdd ω),
    fun n ω ↦ SimpleFunc.mem_range_self _ ω,
    fun n x ↦ (hU_sm.approxBounded M n).measurableSet_fiber x⟩

private lemma norm_integral_mul_sub_mul_integral_le_finite_range
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {r : ℝ}
    (U V : Ω → ℂ) (RU RV : Finset ℂ)
    (hU_mem : ∀ ω, U ω ∈ RU) (hV_mem : ∀ ω, V ω ∈ RV)
    (hU_m : ∀ x, MeasurableSet (U ⁻¹' {x})) (hV_m : ∀ y, MeasurableSet (V ⁻¹' {y}))
    (hmix : ∀ x ∈ RU, ∀ y ∈ RV,
      |P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) - P.real (U ⁻¹' {x}) * P.real (V ⁻¹' {y})| ≤
        r * P.real (U ⁻¹' {x}) * P.real (V ⁻¹' {y})) :
    ‖(∫ ω, U ω * V ω ∂P) - (∫ ω, U ω ∂P) * (∫ ω, V ω ∂P)‖ ≤
      r * (∫ ω, ‖U ω‖ ∂P) * (∫ ω, ‖V ω‖ ∂P) := by
  classical
  have hU_ind : U = fun ω ↦ ∑ x ∈ RU, (U ⁻¹' {x}).indicator (fun _ ↦ x) ω := by
    ext ω
    rw [Finset.sum_eq_single_of_mem (U ω) (hU_mem ω)
      (fun x _ hx ↦ Set.indicator_of_notMem (by simp [Ne.symm hx]) _),
      Set.indicator_of_mem rfl]
  have hV_ind : V = fun ω ↦ ∑ y ∈ RV, (V ⁻¹' {y}).indicator (fun _ ↦ y) ω := by
    ext ω
    rw [Finset.sum_eq_single_of_mem (V ω) (hV_mem ω)
      (fun y _ hy ↦ Set.indicator_of_notMem (by simp [Ne.symm hy]) _),
      Set.indicator_of_mem rfl]
  have hUV_ind : (fun ω ↦ U ω * V ω) = fun ω ↦
      ∑ x ∈ RU, ∑ y ∈ RV, (U ⁻¹' {x} ∩ V ⁻¹' {y}).indicator (fun _ ↦ x * y) ω := by
    ext ω
    conv_lhs => rw [hU_ind, hV_ind]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hx : ω ∈ U ⁻¹' {x} <;> by_cases hy : ω ∈ V ⁻¹' {y} <;> simp [hx, hy]
  have hUnorm_ind : (fun ω ↦ ‖U ω‖) = fun ω ↦
      ∑ x ∈ RU, (U ⁻¹' {x}).indicator (fun _ ↦ ‖x‖) ω := by
    ext ω
    rw [Finset.sum_eq_single_of_mem (U ω) (hU_mem ω)
      (fun x _ hx ↦ Set.indicator_of_notMem (by simp [Ne.symm hx]) _),
      Set.indicator_of_mem rfl]
  have hVnorm_ind : (fun ω ↦ ‖V ω‖) = fun ω ↦
      ∑ y ∈ RV, (V ⁻¹' {y}).indicator (fun _ ↦ ‖y‖) ω := by
    ext ω
    rw [Finset.sum_eq_single_of_mem (V ω) (hV_mem ω)
      (fun y _ hy ↦ Set.indicator_of_notMem (by simp [Ne.symm hy]) _),
      Set.indicator_of_mem rfl]
  have h_intC {s : Set Ω} (hs : MeasurableSet s) (c : ℂ) : Integrable (s.indicator fun _ ↦ c) P :=
    (integrable_const c).indicator hs
  have h_intR {s : Set Ω} (hs : MeasurableSet s) (c : ℝ) : Integrable (s.indicator fun _ ↦ c) P :=
    (integrable_const c).indicator hs
  have hI_UV : ∫ ω, U ω * V ω ∂P =
      ∑ x ∈ RU, ∑ y ∈ RV, (P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) : ℂ) * (x * y) := by
    rw [hUV_ind, integral_finsetSum _ fun x _ ↦
        integrable_finsetSum _ fun y _ ↦ h_intC ((hU_m x).inter (hV_m y)) (x * y)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_finsetSum _ fun y _ ↦ h_intC ((hU_m x).inter (hV_m y)) (x * y)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_indicator_const _ ((hU_m x).inter (hV_m y)), Complex.real_smul]
  have hI_U : ∫ ω, U ω ∂P = ∑ x ∈ RU, (P.real (U ⁻¹' {x}) : ℂ) * x := by
    conv_lhs => rw [hU_ind]
    rw [integral_finsetSum _ fun x _ ↦ h_intC (hU_m x) x]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_indicator_const _ (hU_m x), Complex.real_smul]
  have hI_V : ∫ ω, V ω ∂P = ∑ y ∈ RV, (P.real (V ⁻¹' {y}) : ℂ) * y := by
    conv_lhs => rw [hV_ind]
    rw [integral_finsetSum _ fun y _ ↦ h_intC (hV_m y) y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_indicator_const _ (hV_m y), Complex.real_smul]
  have hI_Unorm : ∫ ω, ‖U ω‖ ∂P = ∑ x ∈ RU, P.real (U ⁻¹' {x}) * ‖x‖ := by
    rw [hUnorm_ind, integral_finsetSum _ fun x _ ↦ h_intR (hU_m x) ‖x‖]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_indicator_const _ (hU_m x), smul_eq_mul]
  have hI_Vnorm : ∫ ω, ‖V ω‖ ∂P = ∑ y ∈ RV, P.real (V ⁻¹' {y}) * ‖y‖ := by
    rw [hVnorm_ind, integral_finsetSum _ fun y _ ↦ h_intR (hV_m y) ‖y‖]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_indicator_const _ (hV_m y), smul_eq_mul]
  rw [hI_UV, hI_U, hI_V, hI_Unorm, hI_Vnorm, Finset.sum_mul]
  have hprod_sum : (∑ x ∈ RU, (P.real (U ⁻¹' {x}) : ℂ) * x *
      ∑ y ∈ RV, (P.real (V ⁻¹' {y}) : ℂ) * y) =
      ∑ x ∈ RU, ∑ y ∈ RV,
        ((P.real (U ⁻¹' {x}) * P.real (V ⁻¹' {y}) : ℝ) : ℂ) * (x * y) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; push_cast; ring
  rw [hprod_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ x ∈ RU, ‖(∑ y ∈ RV, (P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) : ℂ) * (x * y)) -
        ∑ y ∈ RV, ((P.real (U ⁻¹' {x}) * P.real (V ⁻¹' {y}) : ℝ) : ℂ) * (x * y)‖
        ≤ ∑ x ∈ RU, ∑ y ∈ RV,
            ‖((P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) -
              P.real (U ⁻¹' {x}) * P.real (V ⁻¹' {y}) : ℝ) : ℂ) * (x * y)‖ := by
          refine Finset.sum_le_sum fun x _ ↦ ?_; rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
          rw [← sub_mul, ← Complex.ofReal_sub]
    _ = ∑ x ∈ RU, ∑ y ∈ RV,
          |P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) - P.real (U ⁻¹' {x}) * P.real (V ⁻¹' {y})| *
            (‖x‖ * ‖y‖) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
    _ ≤ ∑ x ∈ RU, ∑ y ∈ RV,
          (r * P.real (U ⁻¹' {x}) * P.real (V ⁻¹' {y})) * (‖x‖ * ‖y‖) :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦
            mul_le_mul_of_nonneg_right (hmix x hx y hy) (by positivity)
    _ = r * (∑ x ∈ RU, P.real (U ⁻¹' {x}) * ‖x‖) *
          (∑ y ∈ RV, P.real (V ⁻¹' {y}) * ‖y‖) := by
          rw [mul_assoc, Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Observable covariance factorization under multiplicative `ψ`-mixing**:
if `X : ℕ → Ω → E` is `ψ`-mixing on the probability space `(Ω, P)` and measurable, and
`U, V : Ω → ℂ` are bounded observables measurable with respect to
`TauCeti.Probability.blockSigma X (Set.Icc a b)` and
`TauCeti.Probability.blockSigma X (Set.Icc c d)` respectively (`a ≤ b < c ≤ d`), then
`‖(∫ ω, U ω * V ω ∂P) - (∫ ω, U ω ∂P) * (∫ ω, V ω ∂P)‖` is at most
`ψ (c - b) * (∫ ω, ‖U ω‖ ∂P) * (∫ ω, ‖V ω‖ ∂P)`. -/
theorem IsPsiMixing.norm_integral_mul_sub_mul_integral_le
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    {a b c d : ℕ} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    {U V : Ω → ℂ} {M₁ M₂ : ℝ}
    (hU_meas : Measurable[TauCeti.Probability.blockSigma X (Set.Icc a b)] U)
    (hV_meas : Measurable[TauCeti.Probability.blockSigma X (Set.Icc c d)] V)
    (hU_bdd : ∀ ω, ‖U ω‖ ≤ M₁) (hV_bdd : ∀ ω, ‖V ω‖ ≤ M₂) :
    ‖(∫ ω, U ω * V ω ∂P) - (∫ ω, U ω ∂P) * (∫ ω, V ω ∂P)‖ ≤
      ψ (c - b) * (∫ ω, ‖U ω‖ ∂P) * (∫ ω, ‖V ω‖ ∂P) := by
  classical
  have hΩ : Nonempty Ω := by
    rw [← not_isEmpty_iff]; intro h
    have h1 := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hΩ
  have hM₁ : 0 ≤ M₁ := (norm_nonneg (U ω₀)).trans (hU_bdd ω₀)
  have hM₂ : 0 ≤ M₂ := (norm_nonneg (V ω₀)).trans (hV_bdd ω₀)
  have hm₁ : TauCeti.Probability.blockSigma X (Set.Icc a b) ≤ mΩ :=
    TauCeti.Probability.blockSigma_le _ fun j _ ↦ hX j
  have hm₂ : TauCeti.Probability.blockSigma X (Set.Icc c d) ≤ mΩ :=
    TauCeti.Probability.blockSigma_le _ fun j _ ↦ hX j
  obtain ⟨Uₙ, RU, hUₙ_bdd, hU_lim, hU_mem, hU_m_blk⟩ :=
    exists_finset_approxBounded (m := TauCeti.Probability.blockSigma X (Set.Icc a b))
      hU_meas hM₁ hU_bdd
  obtain ⟨Vₙ, RV, hVₙ_bdd, hV_lim, hV_mem, hV_m_blk⟩ :=
    exists_finset_approxBounded (m := TauCeti.Probability.blockSigma X (Set.Icc c d))
      hV_meas hM₂ hV_bdd
  have hUₙ_mΩ (n : ℕ) : Measurable (Uₙ n) := by
    intro s _
    have hsub : Uₙ n ⁻¹' s = ⋃ x ∈ (RU n).filter (· ∈ s), Uₙ n ⁻¹' {x} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨Uₙ n ω, Finset.mem_filter.mpr ⟨hU_mem n ω, h⟩, rfl⟩,
        fun ⟨x, hx, hEq⟩ ↦ hEq ▸ (Finset.mem_filter.mp hx).2⟩
    rw [hsub]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun x _ ↦ hm₁ _ (hU_m_blk n x)
  have hVₙ_mΩ (n : ℕ) : Measurable (Vₙ n) := by
    intro s _
    have hsub : Vₙ n ⁻¹' s = ⋃ y ∈ (RV n).filter (· ∈ s), Vₙ n ⁻¹' {y} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨Vₙ n ω, Finset.mem_filter.mpr ⟨hV_mem n ω, h⟩, rfl⟩,
        fun ⟨y, hy, hEq⟩ ↦ hEq ▸ (Finset.mem_filter.mp hy).2⟩
    rw [hsub]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun y _ ↦ hm₂ _ (hV_m_blk n y)
  have h_step (n : ℕ) :
      ‖(∫ ω, Uₙ n ω * Vₙ n ω ∂P) - (∫ ω, Uₙ n ω ∂P) * (∫ ω, Vₙ n ω ∂P)‖ ≤
        ψ (c - b) * (∫ ω, ‖Uₙ n ω‖ ∂P) * (∫ ω, ‖Vₙ n ω‖ ∂P) :=
    norm_integral_mul_sub_mul_integral_le_finite_range P (Uₙ n) (Vₙ n) (RU n) (RV n)
      (hU_mem n) (hV_mem n) (fun x ↦ hm₁ _ (hU_m_blk n x)) (fun y ↦ hm₂ _ (hV_m_blk n y))
      fun x _ y _ ↦ hmix hab hbc hcd (hU_m_blk n x) (hV_m_blk n y)
  have hI_UV : Tendsto (fun n ↦ ∫ ω, Uₙ n ω * Vₙ n ω ∂P) atTop (𝓝 (∫ ω, U ω * V ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M₁ * M₂)
      (fun n ↦ ((hUₙ_mΩ n).mul (hVₙ_mΩ n)).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun ω ↦ (norm_mul_le _ _).trans (mul_le_mul (hUₙ_bdd n ω)
        (hVₙ_bdd n ω) (norm_nonneg _) hM₁))
      (.of_forall fun ω ↦ (hU_lim ω).mul (hV_lim ω))
  have hI_U : Tendsto (fun n ↦ ∫ ω, Uₙ n ω ∂P) atTop (𝓝 (∫ ω, U ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M₁)
      (fun n ↦ (hUₙ_mΩ n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun ω ↦ hUₙ_bdd n ω) (.of_forall hU_lim)
  have hI_V : Tendsto (fun n ↦ ∫ ω, Vₙ n ω ∂P) atTop (𝓝 (∫ ω, V ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M₂)
      (fun n ↦ (hVₙ_mΩ n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun ω ↦ hVₙ_bdd n ω) (.of_forall hV_lim)
  have hI_Unorm : Tendsto (fun n ↦ ∫ ω, ‖Uₙ n ω‖ ∂P) atTop (𝓝 (∫ ω, ‖U ω‖ ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M₁)
      (fun n ↦ (hUₙ_mΩ n).norm.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun ω ↦ by
        simp only [Real.norm_of_nonneg (norm_nonneg _)]; exact hUₙ_bdd n ω)
      (.of_forall fun ω ↦ (hU_lim ω).norm)
  have hI_Vnorm : Tendsto (fun n ↦ ∫ ω, ‖Vₙ n ω‖ ∂P) atTop (𝓝 (∫ ω, ‖V ω‖ ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M₂)
      (fun n ↦ (hVₙ_mΩ n).norm.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun ω ↦ by
        simp only [Real.norm_of_nonneg (norm_nonneg _)]; exact hVₙ_bdd n ω)
      (.of_forall fun ω ↦ (hV_lim ω).norm)
  exact le_of_tendsto_of_tendsto (hI_UV.sub (hI_U.mul hI_V)).norm
    ((tendsto_const_nhds.mul hI_Unorm).mul hI_Vnorm) (.of_forall h_step)

/-- Non-vacuity `[Nontrivial]` i.i.d. witness for `ProbabilityTheory.IsPsiMixing`:
the coordinate projections `X j ω = ω j` on `ℕ → ℝ` under
`Measure.infinitePi (fun _ ↦ gaussianReal 0 1)` are non-constant, mutually independent,
and `ψ`-mixing with rate `ψ ≡ 0`. -/
theorem exists_isPsiMixing_iid_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (X : ℕ → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ P ∧ (∀ j, @Measurable Ω ℝ mΩ _ (X j)) ∧
      (∀ j, ∃ ω₁ ω₂, X j ω₁ ≠ X j ω₂) ∧
      @IsPsiMixing Ω ℝ mΩ _ X P (fun _ ↦ 0) := by
  refine ⟨ℕ → ℝ, inferInstance, Measure.infinitePi (fun _ ↦ gaussianReal 0 1),
    fun j ω ↦ ω j, inferInstance, inferInstance, fun j ↦ measurable_pi_apply j, ?_, ?_⟩
  · intro j; exact ⟨fun _ ↦ 0, fun _ ↦ 1, by norm_num⟩
  · exact IsPsiMixing.of_iIndepFun
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ gaussianReal 0 1))
      fun j ↦ measurable_pi_apply j

/-! ### Block-Exponential Covariance & Approximation Lemmas -/

private noncomputable def blockCharExp {Ω : Type*} (X : ℕ → Ω → ℝ) (u v : ℕ) (ω : Ω) : ℂ :=
  Complex.exp (Complex.I * ∑ j ∈ Finset.Ico u v, (X j ω : ℂ))

private lemma norm_blockCharExp {Ω : Type*} (X : ℕ → Ω → ℝ) (u v : ℕ) (ω : Ω) :
    ‖blockCharExp X u v ω‖ = 1 := by
  rw [blockCharExp, ← Complex.ofReal_sum, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma blockCharExp_add {Ω : Type*} {X : ℕ → Ω → ℝ} {u v w : ℕ}
    (huv : u ≤ v) (hvw : v ≤ w) (ω : Ω) :
    blockCharExp X u w ω = blockCharExp X u v ω * blockCharExp X v w ω := by
  simp only [blockCharExp, ← Complex.exp_add, ← mul_add]
  congr 2; exact (Finset.sum_Ico_consecutive (fun j ↦ (X j ω : ℂ)) huv hvw).symm

private lemma blockCharExp_self {Ω : Type*} (X : ℕ → Ω → ℝ) (u : ℕ) (ω : Ω) :
    blockCharExp X u u ω = 1 := by simp [blockCharExp]

private lemma measurable_blockCharExp_blockSigma {Ω : Type*}
    (X : ℕ → Ω → ℝ) {a b u v : ℕ} (hau : a ≤ u) (hvb : v ≤ b + 1) :
    Measurable[TauCeti.Probability.blockSigma X (Set.Icc a b)] (blockCharExp X u v) := by
  refine Complex.continuous_exp.measurable.comp (measurable_const.mul ?_)
  refine Finset.measurable_sum _ fun j hj ↦ ?_
  have hj_mem : j ∈ Set.Icc a b := Set.mem_Icc.mpr ⟨hau.trans (Finset.mem_Ico.mp hj).1,
    Nat.le_of_lt_succ ((Finset.mem_Ico.mp hj).2.trans_le hvb)⟩
  exact Complex.continuous_ofReal.measurable.comp
    (TauCeti.Probability.measurable_blockSigma_of_mem hj_mem)

private lemma blockCharExp_sub_one_eq_sum {Ω : Type*} {X : ℕ → Ω → ℝ} {u v : ℕ}
    (huv : u ≤ v) (ω : Ω) :
    blockCharExp X u v ω - 1 =
      ∑ j ∈ Finset.Ico u v,
        (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) v ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le huv
  clear huv
  induction k generalizing u with
  | zero => simp [blockCharExp_self]
  | succ k ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : u < u + (k + 1))]
    have hsplit : blockCharExp X u (u + (k + 1)) ω =
        Complex.exp (Complex.I * (X u ω : ℂ)) * blockCharExp X (u + 1) (u + (k + 1)) ω := by
      have h1 : blockCharExp X u (u + 1) ω = Complex.exp (Complex.I * (X u ω : ℂ)) := by
        simp [blockCharExp]
      rw [← h1]; exact blockCharExp_add (by omega) (by omega) ω
    have ih' := ih (u := u + 1)
    rw [show u + 1 + k = u + (k + 1) by omega] at ih'
    rw [hsplit, ← ih']; ring

private lemma norm_blockCharExp_sub_one_le {Ω : Type*} {X : ℕ → Ω → ℝ} {u v : ℕ}
    (huv : u ≤ v) (ω : Ω) :
    ‖blockCharExp X u v ω - 1‖ ≤
      ∑ j ∈ Finset.Ico u v, ‖Complex.exp (Complex.I * (X j ω : ℂ)) - 1‖ := by
  rw [blockCharExp_sub_one_eq_sum huv ω]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_blockCharExp, mul_one]

private lemma integrable_exp_I_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (f : Ω → ℝ) (hf : Measurable f) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * (f ω : ℂ))) P :=
  Integrable.mono' (integrable_const (1 : ℝ))
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hf))).aestronglyMeasurable
    (.of_forall fun ω ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])

private lemma norm_exp_sub_one_sub_id_le_half_sq {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - (1 + w)‖ ≤ ‖w‖ ^ 2 / 2 := by
  let F : ℝ → ℂ := fun s ↦ ((1 - s : ℝ) : ℂ) * w * Complex.exp ((s : ℂ) * w) +
    Complex.exp ((s : ℂ) * w)
  have hF (s : ℝ) : HasDerivAt F (((1 - s : ℝ) : ℂ) * w ^ 2 * Complex.exp ((s : ℂ) * w)) s := by
    have hs : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) * w) (-w) s := by
      simpa using (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).ofReal_comp.mul_const w)
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * w))
        (Complex.exp ((s : ℂ) * w) * w) s := by simpa using (hs.mul_const w).cexp
    convert (h1.mul hexp).add hexp using 1; ring
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) * w ^ 2 * Complex.exp ((s : ℂ) * w)) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦
      ((1 - s : ℝ) : ℂ) * w ^ 2 * Complex.exp ((s : ℂ) * w)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s) hint
  have hsub : F 1 - F 0 = Complex.exp w - (1 + w) := by
    simp only [F, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul,
      Complex.exp_zero, sub_zero]; ring
  rw [← hsub, ← hftc]
  have hnorm_le : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖((1 - s : ℝ) : ℂ) * w ^ 2 * Complex.exp ((s : ℂ) * w)‖ ≤ (1 - s) * ‖w‖ ^ 2 := by
    intro s hs
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
      norm_pow, Complex.norm_exp]
    have hexp_le : Real.exp (((s : ℂ) * w).re) ≤ 1 := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.1 hw)
    exact mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg _)) hexp_le
  have h_int_lin : IntervalIntegrable (fun s : ℝ ↦ (1 - s) * ‖w‖ ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * ‖w‖ ^ 2).intervalIntegrable 0 1
  have h_mono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
    hint.norm h_int_lin fun s hs ↦ hnorm_le s hs
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (h_mono.trans_eq ?_)
  rw [intervalIntegral.integral_mul_const]
  have h01 : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
    have hsub := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun _ ↦ (1 : ℝ)) (g := fun s ↦ s)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      integral_id] at hsub
    linarith [hsub]
  rw [h01]; ring

/-- Real part of `E[exp(i f) - 1]` equals `-E[1 - cos f]` for a measurable real random variable
`f` on a probability space. -/
theorem integral_exp_I_mul_sub_one_re_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : Ω → ℝ) (hf : Measurable f) :
    (∫ ω, (Complex.exp (Complex.I * (f ω : ℂ)) - 1) ∂P).re =
      - ∫ ω, (1 - Real.cos (f ω)) ∂P := by
  have hint : Integrable (fun ω ↦ Complex.exp (Complex.I * (f ω : ℂ)) - 1) P :=
    (integrable_exp_I_mul f hf).sub (integrable_const 1)
  have hre : (∫ ω, (Complex.exp (Complex.I * (f ω : ℂ)) - 1) ∂P).re =
      ∫ ω, (Complex.exp (Complex.I * (f ω : ℂ)) - 1).re ∂P := by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre, ← integral_neg]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  change (Complex.exp (Complex.I * (f ω : ℂ)) - 1).re = -(1 - Real.cos (f ω))
  rw [Complex.sub_re, Complex.one_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]; ring

private lemma cov_observable_blockCharExp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j)) (hψ_nn : ∀ d, 0 ≤ ψ d)
    {M : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hε_le : ∀ j < M, ∫ ω, ‖Complex.exp (Complex.I * (X j ω : ℂ)) - 1‖ ∂P ≤ ε)
    {a b c K : ℕ} (hab : a ≤ b) (hbc : b + 1 ≤ c) (hcK : c ≤ K) (hKM : K ≤ M)
    {U : Ω → ℂ} {M₁ E_U : ℝ} (hE_U : 0 ≤ E_U)
    (hU_meas : Measurable[TauCeti.Probability.blockSigma X (Set.Icc a b)] U)
    (hU_bdd : ∀ ω, ‖U ω‖ ≤ M₁) (hU_norm : ∫ ω, ‖U ω‖ ∂P ≤ E_U) :
    ‖(∫ ω, U ω * blockCharExp X (b + 1) K ω ∂P) -
        (∫ ω, U ω ∂P) * (∫ ω, blockCharExp X (b + 1) K ω ∂P)‖ ≤
      (if c < K then E_U * ψ (c - b) else 0) +
        E_U * ε * ∑ d ∈ Finset.Icc 1 (c - 1 - b), ψ d := by
  have hZ_split (ω : Ω) : blockCharExp X (b + 1) K ω =
      blockCharExp X c K ω + ∑ j ∈ Finset.Ico (b + 1) c,
        (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) K ω := by
    have hmul := congrArg (· * blockCharExp X c K ω) (blockCharExp_sub_one_eq_sum (X := X) hbc ω)
    rw [sub_mul, one_mul, ← blockCharExp_add hbc hcK ω, Finset.sum_mul] at hmul
    have hsum : (∑ j ∈ Finset.Ico (b + 1) c,
        (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) c ω *
          blockCharExp X c K ω) =
        ∑ j ∈ Finset.Ico (b + 1) c,
          (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) K ω :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [mul_assoc, ← blockCharExp_add (Finset.mem_Ico.mp hj).2 hcK ω]
    rw [hsum] at hmul; exact eq_add_of_sub_eq' hmul
  have hΩ : Nonempty Ω := by
    rw [← not_isEmpty_iff]; intro h
    have h1 := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hΩ
  have hU_mΩ : Measurable U :=
    hU_meas.mono (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ hX _) le_rfl
  have hM₁ : 0 ≤ M₁ := (norm_nonneg (U ω₀)).trans (hU_bdd ω₀)
  have hZc_mΩ : Measurable (blockCharExp X c K) :=
    (measurable_blockCharExp_blockSigma X (le_refl c) (by omega : K ≤ K - 1 + 1)).mono
      (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ hX _) le_rfl
  have hZc_int : Integrable (blockCharExp X c K) P :=
    Integrable.mono' (integrable_const (1 : ℝ)) hZc_mΩ.aestronglyMeasurable
      (.of_forall fun ω ↦ (norm_blockCharExp _ _ _ ω).le)
  have hUZc_int : Integrable (fun ω ↦ U ω * blockCharExp X c K ω) P :=
    Integrable.mono' (integrable_const M₁) (hU_mΩ.mul hZc_mΩ).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [norm_mul, norm_blockCharExp, mul_one]; exact hU_bdd ω)
  have hterm_meas (j : ℕ) : Measurable
      (fun ω ↦ (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) K ω) :=
    ((Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hX j)))).sub
      measurable_const).mul
      ((measurable_blockCharExp_blockSigma X (le_refl (j + 1)) (by omega : K ≤ K - 1 + 1)).mono
        (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ hX _) le_rfl)
  have hterm_bdd (j : ℕ) (ω : Ω) :
      ‖(Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) K ω‖ ≤ 2 := by
    rw [norm_mul, norm_blockCharExp, mul_one]
    exact (norm_sub_le _ _).trans (by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
  have hterm_int (j : ℕ) : Integrable
      (fun ω ↦ (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) K ω) P :=
    Integrable.mono' (integrable_const (2 : ℝ)) (hterm_meas j).aestronglyMeasurable
      (.of_forall (hterm_bdd j))
  have hUterm_int (j : ℕ) : Integrable
      (fun ω ↦ U ω *
        ((Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) K ω)) P :=
    Integrable.mono' (integrable_const (M₁ * 2)) (hU_mΩ.mul (hterm_meas j)).aestronglyMeasurable
      (.of_forall fun ω ↦ (norm_mul_le _ _).trans (mul_le_mul (hU_bdd ω) (hterm_bdd j ω)
        (norm_nonneg _) hM₁))
  have hcov_split :
      (∫ ω, U ω * blockCharExp X (b + 1) K ω ∂P) -
        (∫ ω, U ω ∂P) * (∫ ω, blockCharExp X (b + 1) K ω ∂P) =
      ((∫ ω, U ω * blockCharExp X c K ω ∂P) -
        (∫ ω, U ω ∂P) * (∫ ω, blockCharExp X c K ω ∂P)) +
      ∑ j ∈ Finset.Ico (b + 1) c,
        ((∫ ω, U ω *
            ((Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) K ω) ∂P) -
          (∫ ω, U ω ∂P) *
            (∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) *
              blockCharExp X (j + 1) K ω ∂P)) := by
    have h1 : (∫ ω, U ω * blockCharExp X (b + 1) K ω ∂P) =
        (∫ ω, U ω * blockCharExp X c K ω ∂P) +
        ∑ j ∈ Finset.Ico (b + 1) c, ∫ ω, U ω *
          ((Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) K ω) ∂P := by
      simp_rw [hZ_split, mul_add, Finset.mul_sum]
      rw [integral_add hUZc_int (integrable_finsetSum _ fun j _ ↦ hUterm_int j),
        integral_finsetSum _ fun j _ ↦ hUterm_int j]
    have h2 : (∫ ω, blockCharExp X (b + 1) K ω ∂P) =
        (∫ ω, blockCharExp X c K ω ∂P) +
        ∑ j ∈ Finset.Ico (b + 1) c,
          ∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) K ω ∂P := by
      simp_rw [hZ_split]
      rw [integral_add hZc_int (integrable_finsetSum _ fun j _ ↦ hterm_int j),
        integral_finsetSum _ fun j _ ↦ hterm_int j]
    rw [h1, h2, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
  rw [hcov_split]
  have h_tail :
      ‖(∫ ω, U ω * blockCharExp X c K ω ∂P) -
          (∫ ω, U ω ∂P) * (∫ ω, blockCharExp X c K ω ∂P)‖ ≤
        if c < K then E_U * ψ (c - b) else 0 := by
    rcases eq_or_lt_of_le hcK with hc_eq | hc_lt
    · simp [hc_eq, blockCharExp_self]
    · simp only [hc_lt, ↓reduceIte]
      have hZc_meas : Measurable[TauCeti.Probability.blockSigma X (Set.Icc c (K - 1))]
          (blockCharExp X c K) :=
        measurable_blockCharExp_blockSigma X le_rfl (by omega)
      have hmix_tail := hmix.norm_integral_mul_sub_mul_integral_le hX hab (by omega) (by omega)
        hU_meas hZc_meas hU_bdd (fun ω ↦ (norm_blockCharExp _ _ _ ω).le)
      have hZc_norm : ∫ ω, ‖blockCharExp X c K ω‖ ∂P = 1 := by
        simp only [norm_blockCharExp, integral_const, probReal_univ, smul_eq_mul, mul_one]
      rw [hZc_norm, mul_one] at hmix_tail
      refine hmix_tail.trans ?_; rw [mul_comm E_U]
      exact mul_le_mul_of_nonneg_left hU_norm (hψ_nn (c - b))
  have h_gap :
      ‖∑ j ∈ Finset.Ico (b + 1) c,
          ((∫ ω, U ω *
              ((Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) K ω) ∂P) -
            (∫ ω, U ω ∂P) *
              (∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) *
                blockCharExp X (j + 1) K ω ∂P))‖ ≤
        E_U * ε * ∑ d ∈ Finset.Icc 1 (c - 1 - b), ψ d := by
    refine (norm_sum_le _ _).trans ?_
    have hterm_le (j : ℕ) (hj : j ∈ Finset.Ico (b + 1) c) :
        ‖(∫ ω, U ω *
            ((Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) K ω) ∂P) -
          (∫ ω, U ω ∂P) *
            (∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) *
              blockCharExp X (j + 1) K ω ∂P)‖ ≤
          ψ (j - b) * (E_U * ε) := by
      have hj_mem := Finset.mem_Ico.mp hj
      have hV_meas : Measurable[TauCeti.Probability.blockSigma X (Set.Icc j (K - 1))]
          (fun ω ↦ (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) K ω) :=
        ((Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (TauCeti.Probability.measurable_blockSigma_of_mem
              (Set.mem_Icc.mpr ⟨le_rfl, by omega⟩))))).sub
          measurable_const).mul (measurable_blockCharExp_blockSigma X (by omega) (by omega))
      have hmix_term := hmix.norm_integral_mul_sub_mul_integral_le hX hab (by omega) (by omega)
        hU_meas hV_meas hU_bdd (hterm_bdd j)
      have hVj : ∫ ω, ‖(Complex.exp (Complex.I * (X j ω : ℂ)) - 1) *
          blockCharExp X (j + 1) K ω‖ ∂P ≤ ε := by
        simpa only [norm_mul, norm_blockCharExp, mul_one] using
          hε_le j ((hj_mem.2.trans_le hcK).trans_le hKM)
      refine hmix_term.trans ?_
      calc ψ (j - b) * (∫ ω, ‖U ω‖ ∂P) *
            (∫ ω, ‖(Complex.exp (Complex.I * (X j ω : ℂ)) - 1) * blockCharExp X (j + 1) K ω‖ ∂P)
            ≤ ψ (j - b) * E_U * ε :=
              mul_le_mul (mul_le_mul_of_nonneg_left hU_norm (hψ_nn _)) hVj
                (integral_nonneg fun _ ↦ norm_nonneg _) (mul_nonneg (hψ_nn _) hE_U)
        _ = ψ (j - b) * (E_U * ε) := by ring
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.sum_mul, mul_comm _ (E_U * ε)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hE_U hε)
    have h_inj : ∀ j ∈ Finset.Ico (b + 1) c, j - b ∈ Finset.Icc 1 (c - 1 - b) := by
      intro j hj; simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega
    have hsum_img : ∑ j ∈ Finset.Ico (b + 1) c, ψ (j - b) =
        ∑ d ∈ (Finset.Ico (b + 1) c).image (fun j ↦ j - b), ψ d := by
      symm
      refine Finset.sum_image fun j₁ hj₁ j₂ hj₂ h ↦ ?_
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂; omega
    rw [hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr h_inj) fun d _ _ ↦ hψ_nn d
  exact (norm_add_le _ _).trans (add_le_add h_tail h_gap)

private lemma block_within_cov_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    (hψ_nn : ∀ d, 0 ≤ ψ d) {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hε_le : ∀ j < N, ∫ ω, ‖Complex.exp (Complex.I * (X j ω : ℂ)) - 1‖ ∂P ≤ ε)
    {a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    ‖(∫ ω, blockCharExp X a b ω ∂P) -
        ∏ j ∈ Finset.Ico a b, ∫ ω, Complex.exp (Complex.I * (X j ω : ℂ)) ∂P‖ ≤
      ((b - a : ℕ) : ℝ) * ε ^ 2 * ∑ d ∈ Finset.Icc 1 (b - a), ψ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k generalizing a with
  | zero => simp [blockCharExp_self]
  | succ k ih =>
    rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : a < a + (k + 1))]
    have ha_int := integrable_exp_I_mul (P := P) (X a) (hX a)
    have hZ_mΩ : Measurable (blockCharExp X (a + 1) (a + (k + 1))) :=
      (measurable_blockCharExp_blockSigma X (le_refl (a + 1))
          (by omega : a + (k + 1) ≤ a + k + 1)).mono
        (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ hX _) le_rfl
    have hZ_int : Integrable (blockCharExp X (a + 1) (a + (k + 1))) P :=
      Integrable.mono' (integrable_const (1 : ℝ)) hZ_mΩ.aestronglyMeasurable
        (.of_forall fun ω ↦ (norm_blockCharExp _ _ _ ω).le)
    have h_mul_int : Integrable
        (fun ω ↦ Complex.exp (Complex.I * (X a ω : ℂ)) *
          blockCharExp X (a + 1) (a + (k + 1)) ω) P :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (((Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp (hX a)))).mul hZ_mΩ)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
            norm_blockCharExp, mul_one])
    have hsplit : blockCharExp X a (a + (k + 1)) =
        fun ω ↦ Complex.exp (Complex.I * (X a ω : ℂ)) *
          blockCharExp X (a + 1) (a + (k + 1)) ω := by
      ext ω
      have h1 : blockCharExp X a (a + 1) ω = Complex.exp (Complex.I * (X a ω : ℂ)) := by
        simp [blockCharExp]
      rw [← h1]; exact blockCharExp_add (by omega) (by omega) ω
    have hcov_id :
        (∫ ω, blockCharExp X a (a + (k + 1)) ω ∂P) -
          (∫ ω, Complex.exp (Complex.I * (X a ω : ℂ)) ∂P) *
            (∏ j ∈ Finset.Ico (a + 1) (a + (k + 1)),
              ∫ ω, Complex.exp (Complex.I * (X j ω : ℂ)) ∂P) =
          ((∫ ω, (Complex.exp (Complex.I * (X a ω : ℂ)) - 1) *
              blockCharExp X (a + 1) (a + (k + 1)) ω ∂P) -
            (∫ ω, (Complex.exp (Complex.I * (X a ω : ℂ)) - 1) ∂P) *
              (∫ ω, blockCharExp X (a + 1) (a + (k + 1)) ω ∂P)) +
          (∫ ω, Complex.exp (Complex.I * (X a ω : ℂ)) ∂P) *
            ((∫ ω, blockCharExp X (a + 1) (a + (k + 1)) ω ∂P) -
              ∏ j ∈ Finset.Ico (a + 1) (a + (k + 1)),
                ∫ ω, Complex.exp (Complex.I * (X j ω : ℂ)) ∂P) := by
      rw [hsplit]
      have hsub1 : (∫ ω, (Complex.exp (Complex.I * (X a ω : ℂ)) - 1) *
          blockCharExp X (a + 1) (a + (k + 1)) ω ∂P) =
          (∫ ω, Complex.exp (Complex.I * (X a ω : ℂ)) * blockCharExp X (a + 1) (a + (k + 1)) ω ∂P) -
            (∫ ω, blockCharExp X (a + 1) (a + (k + 1)) ω ∂P) := by
        simp_rw [sub_mul, one_mul]; exact integral_sub h_mul_int hZ_int
      have hsub2 : (∫ ω, (Complex.exp (Complex.I * (X a ω : ℂ)) - 1) ∂P) =
          (∫ ω, Complex.exp (Complex.I * (X a ω : ℂ)) ∂P) - 1 := by
        rw [integral_sub ha_int (integrable_const 1), integral_const, probReal_univ, one_smul]
      rw [hsub1, hsub2]; ring
    rw [hcov_id]
    have ha_meas : Measurable[TauCeti.Probability.blockSigma X (Set.Icc a a)]
        (fun ω ↦ Complex.exp (Complex.I * (X a ω : ℂ)) - 1) :=
      ((Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (TauCeti.Probability.measurable_blockSigma_of_mem
            (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))))).sub measurable_const)
    have hcov1 := cov_observable_blockCharExp_le hmix hX hψ_nn hε hε_le
      (a := a) (b := a) (c := a + (k + 1)) (K := a + (k + 1))
      le_rfl (by omega) le_rfl hbN hε ha_meas
      (M₁ := 2) (fun ω ↦ (norm_sub_le _ _).trans (by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
      (hε_le a (by omega))
    simp only [lt_self_iff_false, ↓reduceIte, zero_add,
      show a + (k + 1) - 1 - a = k by omega] at hcov1
    have hcov1' : ‖(∫ ω, (Complex.exp (Complex.I * (X a ω : ℂ)) - 1) *
          blockCharExp X (a + 1) (a + (k + 1)) ω ∂P) -
        (∫ ω, (Complex.exp (Complex.I * (X a ω : ℂ)) - 1) ∂P) *
          (∫ ω, blockCharExp X (a + 1) (a + (k + 1)) ω ∂P)‖ ≤
        ε ^ 2 * ∑ d ∈ Finset.Icc 1 (k + 1), ψ d := by
      refine hcov1.trans ?_; rw [show ε * ε = ε ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ k))
          fun d _ _ ↦ hψ_nn d) (sq_nonneg _)
    have ha_norm_le : ‖∫ ω, Complex.exp (Complex.I * (X a ω : ℂ)) ∂P‖ ≤ 1 := by
      refine (norm_integral_le_integral_norm _).trans ?_
      simp [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have ih' := ih (a := a + 1) (by omega : a + 1 + k ≤ N)
    rw [show a + 1 + k = a + (k + 1) by omega, show a + (k + 1) - (a + 1) = k by omega] at ih'
    have hcov2 :
        ‖(∫ ω, Complex.exp (Complex.I * (X a ω : ℂ)) ∂P) *
            ((∫ ω, blockCharExp X (a + 1) (a + (k + 1)) ω ∂P) -
              ∏ j ∈ Finset.Ico (a + 1) (a + (k + 1)),
                ∫ ω, Complex.exp (Complex.I * (X j ω : ℂ)) ∂P)‖ ≤
          (k : ℝ) * ε ^ 2 * ∑ d ∈ Finset.Icc 1 (k + 1), ψ d := by
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right ha_norm_le (norm_nonneg _)).trans ?_
      rw [one_mul]; refine ih'.trans ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ k))
          fun d _ _ ↦ hψ_nn d) (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add hcov1' hcov2).trans_eq ?_)
    rw [show a + (k + 1) - a = k + 1 by omega]; push_cast; ring

/-- Within-block exponential approximation bound for `ψ`-mixing real random variables:
for `a ≤ b ≤ N`, the block characteristic function `E[exp(i ∑_{j ∈ [a, b)} X_j)]` differs from
`exp(∑_{j ∈ [a, b)} E[e^{i X_j} - 1])` by at most
`(b - a) * ε ^ 2 * (1 / 2 + ∑_{d=1}^{b-a} ψ d)`. -/
theorem norm_integral_exp_Ico_sub_exp_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    (hψ_nn : ∀ d, 0 ≤ ψ d) {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hε_le : ∀ j < N, ∫ ω, ‖Complex.exp (Complex.I * (X j ω : ℂ)) - 1‖ ∂P ≤ ε)
    {a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    ‖(∫ ω, Complex.exp (Complex.I * ∑ j ∈ Finset.Ico a b, (X j ω : ℂ)) ∂P) -
        Complex.exp (∑ j ∈ Finset.Ico a b, ∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) ∂P)‖ ≤
      ((b - a : ℕ) : ℝ) * ε ^ 2 * (1 / 2 + ∑ d ∈ Finset.Icc 1 (b - a), ψ d) := by
  let w : ℕ → ℂ := fun j ↦ ∫ ω, (Complex.exp (Complex.I * (X j ω : ℂ)) - 1) ∂P
  have hw_re (j : ℕ) : (w j).re ≤ 0 := by
    rw [integral_exp_I_mul_sub_one_re_eq (X j) (hX j)]
    exact neg_nonpos.mpr (integral_nonneg fun ω ↦ sub_nonneg.mpr (Real.cos_le_one _))
  have hw_one_add (j : ℕ) : 1 + w j = ∫ ω, Complex.exp (Complex.I * (X j ω : ℂ)) ∂P := by
    dsimp only [w]
    rw [integral_sub (integrable_exp_I_mul (X j) (hX j)) (integrable_const 1),
      integral_const, probReal_univ, one_smul]; ring
  have h1 : ‖(∏ j ∈ Finset.Ico a b, ∫ ω, Complex.exp (Complex.I * (X j ω : ℂ)) ∂P) -
      Complex.exp (∑ j ∈ Finset.Ico a b, w j)‖ ≤
      ((b - a : ℕ) : ℝ) * ε ^ 2 * (1 / 2) := by
    rw [Complex.exp_sum]
    have htele := TauCeti.norm_prod_sub_prod_le_sum_norm_sub (Finset.Ico a b)
      (a := fun j ↦ ∫ ω, Complex.exp (Complex.I * (X j ω : ℂ)) ∂P)
      (b := fun j ↦ Complex.exp (w j))
      (fun j _ ↦ (norm_integral_le_integral_norm _).trans (by
        simp [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]))
      (fun j _ ↦ by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (hw_re j))
    refine htele.trans ?_
    have hterm (j : ℕ) (hj : j ∈ Finset.Ico a b) :
        ‖(∫ ω, Complex.exp (Complex.I * (X j ω : ℂ)) ∂P) - Complex.exp (w j)‖ ≤ ε ^ 2 / 2 := by
      rw [← hw_one_add j, norm_sub_rev]
      refine (norm_exp_sub_one_sub_id_le_half_sq (hw_re j)).trans ?_
      have hw_norm : ‖w j‖ ≤ ε :=
        (norm_integral_le_integral_norm _).trans (hε_le j ((Finset.mem_Ico.mp hj).2.trans_le hbN))
      have := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2; linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; linarith
  have h2 := block_within_cov_bound hmix hX hψ_nn hε hε_le hab hbN
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∏ j ∈ Finset.Ico a b, ∫ ω, Complex.exp (Complex.I * (X j ω : ℂ)) ∂P) _).trans ?_
  exact (add_le_add h2 h1).trans_eq (by ring)

/-- Inter-block covariance bound across a gap of length `m` for `ψ`-mixing real random variables:
splitting out the first `m - 1` indices after `b` bounds the covariance between
`exp(i ∑_{j ∈ [a, b)} X_j) - 1` and `exp(i ∑_{j ∈ [b, N)} X_j)` by
`(b - a) * ε * ψ m + (b - a) * ε ^ 2 * ∑_{d=1}^{m-1} ψ d`. -/
theorem norm_cov_exp_Ico_sub_one_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    (hψ_nn : ∀ d, 0 ≤ ψ d) {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hε_le : ∀ j < N, ∫ ω, ‖Complex.exp (Complex.I * (X j ω : ℂ)) - 1‖ ∂P ≤ ε)
    {a b m : ℕ} (hab : a < b) (hm : 1 ≤ m) (hbN : b < N) :
    ‖(∫ ω, (Complex.exp (Complex.I * ∑ j ∈ Finset.Ico a b, (X j ω : ℂ)) - 1) *
          Complex.exp (Complex.I * ∑ j ∈ Finset.Ico b N, (X j ω : ℂ)) ∂P) -
        (∫ ω, (Complex.exp (Complex.I * ∑ j ∈ Finset.Ico a b, (X j ω : ℂ)) - 1) ∂P) *
          (∫ ω, Complex.exp (Complex.I * ∑ j ∈ Finset.Ico b N, (X j ω : ℂ)) ∂P)‖ ≤
      ((b - a : ℕ) : ℝ) * ε * ψ m +
        ((b - a : ℕ) : ℝ) * ε ^ 2 * ∑ d ∈ Finset.Icc 1 (m - 1), ψ d := by
  let c := min (b + (m - 1)) N
  have hU_meas : Measurable[TauCeti.Probability.blockSigma X (Set.Icc a (b - 1))]
      (fun ω ↦ blockCharExp X a b ω - 1) :=
    (measurable_blockCharExp_blockSigma X le_rfl (by omega)).sub measurable_const
  have hU_bdd (ω : Ω) : ‖blockCharExp X a b ω - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_blockCharExp, norm_one]; norm_num)
  have hU_norm_int : ∫ ω, ‖blockCharExp X a b ω - 1‖ ∂P ≤ ((b - a : ℕ) : ℝ) * ε := by
    have hU_mΩ : Measurable (fun ω ↦ blockCharExp X a b ω - 1) :=
      hU_meas.mono (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ hX _) le_rfl
    have hU_int : Integrable (fun ω ↦ blockCharExp X a b ω - 1) P :=
      Integrable.mono' (integrable_const (2 : ℝ)) hU_mΩ.aestronglyMeasurable (.of_forall hU_bdd)
    have hint_j (j : ℕ) : Integrable (fun ω ↦ ‖Complex.exp (Complex.I * (X j ω : ℂ)) - 1‖) P :=
      Integrable.mono' (integrable_const (2 : ℝ))
        (((Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hX j)))).sub
          measurable_const).norm.aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by
            rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
    refine (integral_mono hU_int.norm (integrable_finsetSum _ fun j _ ↦ hint_j j)
      (fun ω ↦ norm_blockCharExp_sub_one_le hab.le ω)).trans ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_j j]
    refine (Finset.sum_le_sum fun j hj ↦
      hε_le j ((Finset.mem_Ico.mp hj).2.trans_le hbN.le)).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hcov := cov_observable_blockCharExp_le hmix hX hψ_nn hε hε_le
    (a := a) (b := b - 1) (c := c) (K := N) (by omega) (by omega) (min_le_right _ _) le_rfl
    (mul_nonneg (Nat.cast_nonneg _) hε) hU_meas hU_bdd hU_norm_int
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hcov
  refine hcov.trans ?_
  have htail_le : (if c < N then ((b - a : ℕ) : ℝ) * ε * ψ (c - (b - 1)) else 0) ≤
      ((b - a : ℕ) : ℝ) * ε * ψ m := by
    split_ifs with hcN
    · have hc_val : c = b + (m - 1) := min_eq_left (by omega)
      rw [show c - (b - 1) = m by omega]
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) (hψ_nn m)
  have hsum_le : ((b - a : ℕ) : ℝ) * ε * ε * ∑ d ∈ Finset.Icc 1 (c - 1 - (b - 1)), ψ d ≤
      ((b - a : ℕ) : ℝ) * ε ^ 2 * ∑ d ∈ Finset.Icc 1 (m - 1), ψ d := by
    rw [show ((b - a : ℕ) : ℝ) * ε * ε = ((b - a : ℕ) : ℝ) * ε ^ 2 by ring]
    have hsub : Finset.Icc 1 (c - 1 - (b - 1)) ⊆ Finset.Icc 1 (m - 1) :=
      Finset.Icc_subset_Icc_right (by have : c ≤ b + (m - 1) := min_le_left _ _; omega)
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦ hψ_nn d) (by positivity)
  exact add_le_add htail_le hsum_le

end ProbabilityTheory
