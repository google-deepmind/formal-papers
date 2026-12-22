module

public import PaperLib.Probability.EmpiricalProcess.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# PAC-Bayes Generalization Bounds and Importance-Weighted Concentration

Non-asymptotic PAC-Bayes generalization inequalities on general measurable spaces via the
Donsker–Varadhan variational formula for Kullback–Leibler divergence `InformationTheory.klDiv`:
the master exponential-moment and two-sided PAC-Bayes inequalities, fixed-temperature and
dyadic square-root McAllester–Hoeffding bounds for bounded losses, centered second-moment CGF
and Bernstein-type importance-weighted PAC-Bayes bounds, self-normalized importance-weighted
risk bounds, and a concrete non-uniform two-point witness on `Bool`.

## Main declarations

* `ProbabilityTheory.donskerVaradhan_integral_le`,
  `ProbabilityTheory.donskerVaradhan_mul_integral_le`: Donsker–Varadhan variational expectation
  upper bounds for probability measures with finite relative entropy.
* `ProbabilityTheory.pacBayes_master_exponential`,
  `ProbabilityTheory.pacBayes_master_abs_exponential`: one- and two-sided master PAC-Bayes
  exponential-moment inequalities.
* `ProbabilityTheory.pacBayes_hoeffding_abs_fixed_temp`,
  `ProbabilityTheory.pacBayes_hoeffding_abs_sqrt`: fixed-temperature and temperature-free dyadic
  square-root Hoeffding–McAllester PAC-Bayes generalization inequalities.
* `ProbabilityTheory.exp_le_one_add_add_sq`,
  `ProbabilityTheory.log_integral_exp_mul_sub_le_of_nonneg_le`,
  `ProbabilityTheory.pacBayes_importance_bernstein_fixed_temp`,
  `ProbabilityTheory.pacBayes_importance_bernstein_sqrt`,
  `ProbabilityTheory.pacBayes_selfNormalized_importance`: quadratic exponential bound, centered
  second-moment CGF bound, fixed-temperature and dyadic importance-weighted Bernstein PAC-Bayes
  inequalities, and self-normalized importance-weighted risk generalization bound.
* `ProbabilityTheory.exists_pacBayes_nontrivial_witness`: non-vacuity witness on `Bool` with
  non-uniform prior and posterior, strictly positive finite KL divergence, and simultaneous
  satisfaction of the Hoeffding and self-normalized importance-weighted bounds.

## References

* Caolu Xu, Zhiyong Chen, Meixia Tao, Li Song, Feng Yang, et al., *Domain-Adaptive
  Communication-Rate Optimization for Sim-to-Real Humanoid-Robot Wireless XR Teleoperation*,
  arXiv:2605.19293 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter InformationTheory MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Donsker–Varadhan Variational Bound and Master PAC-Bayes Inequalities -/

section MasterPacBayes

private lemma one_sub_le_measureReal_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    {δ : ℝ} (hcompl : μ.real sᶜ ≤ δ) : 1 - δ ≤ μ.real s := by
  have h : μ.real sᶜ = 1 - μ.real s := by rw [measureReal_compl hs, probReal_univ]
  linarith

private lemma one_sub_le_measureReal_inter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E₁ E₂ : Set Ω}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {δ₁ δ₂ : ℝ} (h1 : 1 - δ₁ ≤ μ.real E₁) (h2 : 1 - δ₂ ≤ μ.real E₂) :
    1 - (δ₁ + δ₂) ≤ μ.real (E₁ ∩ E₂) := by
  refine one_sub_le_measureReal_of_compl_le (hE₁.inter hE₂) ?_
  have hc1 : μ.real E₁ᶜ ≤ δ₁ := by rw [measureReal_compl hE₁, probReal_univ]; linarith
  have hc2 : μ.real E₂ᶜ ≤ δ₂ := by rw [measureReal_compl hE₂, probReal_univ]; linarith
  rw [Set.compl_inter]
  exact (measureReal_union_le _ _).trans (add_le_add hc1 hc2)

/-- **Donsker–Varadhan variational expectation bound**: for probability measures `Q` and `P` with
`klDiv Q P ≠ ∞` and any `Q`-integrable function `f` whose exponential `exp ∘ f` is `P`-integrable,
`∫ h, f h ∂Q ≤ (klDiv Q P).toReal + Real.log (∫ h, Real.exp (f h) ∂P)`. -/
theorem donskerVaradhan_integral_le
    {ℋ : Type*} [MeasurableSpace ℋ]
    {Q P : Measure ℋ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {f : ℋ → ℝ} (hf : Integrable f Q) (hef : Integrable (fun h ↦ Real.exp (f h)) P)
    (hkl : klDiv Q P ≠ ∞) :
    ∫ h, f h ∂Q ≤ (klDiv Q P).toReal + Real.log (∫ h, Real.exp (f h) ∂P) := by
  have hdv := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf hef)
  linarith

/-- Scaled Donsker–Varadhan variational expectation bound at inverse temperature `lam > 0`. -/
theorem donskerVaradhan_mul_integral_le
    {ℋ : Type*} [MeasurableSpace ℋ]
    {Q P : Measure ℋ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {f : ℋ → ℝ} (hf : Integrable f Q) {lam : ℝ} (hlam : 0 < lam)
    (hef : Integrable (fun h ↦ Real.exp (lam * f h)) P)
    (hkl : klDiv Q P ≠ ∞) :
    ∫ h, f h ∂Q ≤ ((klDiv Q P).toReal + Real.log (∫ h, Real.exp (lam * f h) ∂P)) / lam := by
  have hdv := donskerVaradhan_integral_le (hf.const_mul lam) hef hkl
  rw [integral_const_mul] at hdv
  exact (le_div_iff₀' hlam).mpr hdv

/-- **Master PAC-Bayes exponential-moment inequality**: if `Δ : ℋ → Ω → ℝ` is jointly measurable,
uniformly bounded (`|Δ h ω| ≤ M`), and satisfies the uniform exponential-moment bound
`∫ ω, Real.exp (lam * Δ h ω) ∂μ ≤ Real.exp psi` for `lam > 0`, then for every `δ ∈ (0, 1]` there
exists a measurable event `E` with `1 - δ ≤ μ.real E` such that simultaneously for all `ω ∈ E`
and all probability measures `Q` with `klDiv Q P ≠ ∞`,
`∫ h, Δ h ω ∂Q ≤ ((klDiv Q P).toReal + psi + Real.log (1 / δ)) / lam`. -/
theorem pacBayes_master_exponential
    {ℋ Ω : Type*} [MeasurableSpace ℋ] [MeasurableSpace Ω]
    (P : Measure ℋ) {μ : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Δ : ℋ → Ω → ℝ} (hΔ : Measurable (Function.uncurry Δ))
    {M : ℝ} (hM : ∀ h ω, |Δ h ω| ≤ M)
    {lam psi : ℝ} (hlam : 0 < lam)
    (hpsi : ∀ h, ∫ ω, Real.exp (lam * Δ h ω) ∂μ ≤ Real.exp psi)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        ∫ h, Δ h ω ∂Q ≤ ((klDiv Q P).toReal + psi + Real.log (1 / δ)) / lam := by
  let g : ℋ × Ω → ℝ := fun p ↦ Real.exp (lam * Δ p.1 p.2)
  have hg_meas : Measurable g := (hΔ.const_mul lam).exp
  have hg_bdd : ∀ p : ℋ × Ω, ‖g p‖ ≤ Real.exp (lam * M) := fun p ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM p.1 p.2))
      hlam.le)
  have hg_int : Integrable g (P.prod μ) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (Real.exp (lam * M)) (ae_of_all _ hg_bdd)
  let Z : Ω → ℝ := fun ω ↦ ∫ h, Real.exp (lam * Δ h ω) ∂P
  have hZ_meas : Measurable Z :=
    (StronglyMeasurable.integral_prod_left hg_meas.stronglyMeasurable).measurable
  have hZ_int : Integrable Z μ := hg_int.integral_prod_right
  have hZ_pos : ∀ ω, 0 < Z ω := fun ω ↦ by
    have hslice_meas : Measurable (fun h ↦ Real.exp (lam * Δ h ω)) :=
      (hΔ.comp (measurable_id.prodMk measurable_const)).const_mul lam |>.exp
    have hslice_int : Integrable (fun h ↦ Real.exp (lam * Δ h ω)) P :=
      Integrable.of_bound hslice_meas.aestronglyMeasurable (Real.exp (lam * M))
        (ae_of_all _ fun h ↦ hg_bdd (h, ω))
    exact integral_exp_pos hslice_int
  have hZ_le : ∫ ω, Z ω ∂μ ≤ Real.exp psi := by
    rw [← integral_integral_swap hg_int]
    calc ∫ h, (∫ ω, Real.exp (lam * Δ h ω) ∂μ) ∂P
        ≤ ∫ _ : ℋ, Real.exp psi ∂P :=
          integral_mono hg_int.integral_prod_left (integrable_const _) hpsi
      _ = Real.exp psi := by simp
  let C : ℝ := Real.exp psi / δ
  have hC_pos : 0 < C := div_pos (Real.exp_pos psi) hδ0
  refine ⟨{ω | Z ω ≤ C}, measurableSet_le hZ_meas measurable_const, ?_, ?_⟩
  · refine one_sub_le_measureReal_of_compl_le (measurableSet_le hZ_meas measurable_const) ?_
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ (hZ_pos ω).le) hZ_int C
    have hcompl_eq : ({ω | Z ω ≤ C})ᶜ = {ω | C < Z ω} := by ext ω; simp [not_le]
    rw [hcompl_eq]
    have h1 : μ.real {ω | C < Z ω} ≤ μ.real {ω | C ≤ Z ω} :=
      measureReal_mono fun ω (hω : C < Z ω) ↦ hω.le
    have h2 : C * μ.real {ω | C ≤ Z ω} ≤ Real.exp psi := hmarkov.trans hZ_le
    have h3 : μ.real {ω | C ≤ Z ω} ≤ δ := by
      refine le_of_mul_le_mul_left ?_ hC_pos
      calc C * μ.real {ω | C ≤ Z ω} ≤ Real.exp psi := h2
        _ = C * δ := by dsimp [C]; rw [div_mul_cancel₀ _ hδ0.ne']
    exact h1.trans h3
  · intro ω hω Q _ hkl
    have hΔ_meas : Measurable (fun h ↦ Δ h ω) :=
      hΔ.comp (measurable_id.prodMk measurable_const)
    have hΔ_int : Integrable (fun h ↦ Δ h ω) Q :=
      Integrable.of_bound hΔ_meas.aestronglyMeasurable (max M 0)
        (ae_of_all _ fun h ↦ by
          rw [Real.norm_eq_abs]
          exact (hM h ω).trans (le_max_left M 0))
    have hexp_int : Integrable (fun h ↦ Real.exp (lam * Δ h ω)) P :=
      Integrable.of_bound (hΔ_meas.const_mul lam).exp.aestronglyMeasurable
        (Real.exp (lam * M)) (ae_of_all _ fun h ↦ hg_bdd (h, ω))
    have hdv := donskerVaradhan_mul_integral_le hΔ_int hlam hexp_int hkl
    have hlog_le : Real.log (Z ω) ≤ psi + Real.log (1 / δ) := by
      have h1 : Real.log (Z ω) ≤ Real.log C := Real.log_le_log (hZ_pos ω) hω
      have h2 : Real.log C = psi + Real.log (1 / δ) := by
        dsimp [C]
        rw [Real.log_div (Real.exp_pos psi).ne' hδ0.ne', Real.log_exp, one_div, Real.log_inv]
        ring
      exact h1.trans_eq h2
    refine hdv.trans (div_le_div_of_nonneg_right ?_ hlam.le)
    linarith

/-- **Two-sided master PAC-Bayes exponential-moment inequality**: under symmetric exponential-moment
bounds `∫ ω, Real.exp (lam * Δ h ω) ∂μ ≤ Real.exp psi` and
`∫ ω, Real.exp (-lam * Δ h ω) ∂μ ≤ Real.exp psi`, with probability at least `1 - δ` under `μ`,
simultaneously for all `Q` with `klDiv Q P ≠ ∞`,
`|∫ h, Δ h ω ∂Q| ≤ ((klDiv Q P).toReal + psi + Real.log (2 / δ)) / lam`. -/
theorem pacBayes_master_abs_exponential
    {ℋ Ω : Type*} [MeasurableSpace ℋ] [MeasurableSpace Ω]
    (P : Measure ℋ) {μ : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Δ : ℋ → Ω → ℝ} (hΔ : Measurable (Function.uncurry Δ))
    {M : ℝ} (hM : ∀ h ω, |Δ h ω| ≤ M)
    {lam psi : ℝ} (hlam : 0 < lam)
    (hpsi_pos : ∀ h, ∫ ω, Real.exp (lam * Δ h ω) ∂μ ≤ Real.exp psi)
    (hpsi_neg : ∀ h, ∫ ω, Real.exp (-lam * Δ h ω) ∂μ ≤ Real.exp psi)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        |∫ h, Δ h ω ∂Q| ≤ ((klDiv Q P).toReal + psi + Real.log (2 / δ)) / lam := by
  have hδ2_pos : 0 < δ / 2 := half_pos hδ0
  obtain ⟨E₁, hE₁_meas, hE₁_prob, hE₁_bd⟩ :=
    pacBayes_master_exponential P hΔ hM hlam hpsi_pos hδ2_pos
  have hΔ_neg : Measurable (Function.uncurry fun h ω ↦ -Δ h ω) := hΔ.neg
  have hM_neg : ∀ h ω, |-Δ h ω| ≤ M := fun h ω ↦ by simpa only [abs_neg] using hM h ω
  have hpsi_neg' : ∀ h, ∫ ω, Real.exp (lam * (-Δ h ω)) ∂μ ≤ Real.exp psi := fun h ↦ by
    simpa only [mul_neg, neg_mul] using hpsi_neg h
  obtain ⟨E₂, hE₂_meas, hE₂_prob, hE₂_bd⟩ :=
    pacBayes_master_exponential P hΔ_neg hM_neg hlam hpsi_neg' hδ2_pos
  refine ⟨E₁ ∩ E₂, hE₁_meas.inter hE₂_meas, ?_, ?_⟩
  · have hsum : δ / 2 + δ / 2 = δ := add_halves δ
    exact hsum ▸ one_sub_le_measureReal_inter hE₁_meas hE₂_meas hE₁_prob hE₂_prob
  · rintro ω ⟨hω₁, hω₂⟩ Q _ hkl
    have hlog_eq : 1 / (δ / 2) = 2 / δ := by ring
    have hpos := hE₁_bd ω hω₁ Q hkl
    have hneg := hE₂_bd ω hω₂ Q hkl
    rw [hlog_eq] at hpos hneg
    rw [integral_neg] at hneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end MasterPacBayes

/-! ### 2. Shared Helpers for Product Empirical Averages and Dyadic Union Bounds -/

section Helpers

private lemma abs_sub_le_of_mem_Icc {x y a b : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : |x - y| ≤ b - a :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma empiricalExpectation_mem_Icc {α : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → α) {f : α → ℝ} {a b : ℝ} (hf : ∀ z, f z ∈ Set.Icc a b) :
    empiricalExpectation x f ∈ Set.Icc a b := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_inv_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rw [empiricalExpectation_def, Fintype.card_fin]
  constructor
  · have hsum : (n : ℝ) * a ≤ ∑ i : Fin n, f (x i) := by
      calc (n : ℝ) * a = ∑ _ : Fin n, a := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, f (x i) := Finset.sum_le_sum fun i _ ↦ (hf (x i)).1
    calc a = (n : ℝ)⁻¹ * ((n : ℝ) * a) := (inv_mul_cancel_left₀ hn_ne a).symm
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) := mul_le_mul_of_nonneg_left hsum hn_inv_nn
  · have hsum : ∑ i : Fin n, f (x i) ≤ (n : ℝ) * b := by
      calc ∑ i : Fin n, f (x i) ≤ ∑ _ : Fin n, b := Finset.sum_le_sum fun i _ ↦ (hf (x i)).2
        _ = (n : ℝ) * b := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) ≤ (n : ℝ)⁻¹ * ((n : ℝ) * b) :=
          mul_le_mul_of_nonneg_left hsum hn_inv_nn
      _ = b := inv_mul_cancel_left₀ hn_ne b

private lemma integral_kernel_mem_Icc {α : Type*} [MeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X]
    {f : α → ℝ} (hf_meas : Measurable f) {a b : ℝ} (hf_bdd : ∀ z, f z ∈ Set.Icc a b) :
    ∫ z, f z ∂P_X ∈ Set.Icc a b := by
  have hf_int : Integrable f P_X :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (max |a| |b|)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le_max_abs_abs (hf_bdd z).1 (hf_bdd z).2)
  constructor
  · calc a = ∫ _ : α, a ∂P_X := by simp
      _ ≤ ∫ z, f z ∂P_X := integral_mono (integrable_const a) hf_int fun z ↦ (hf_bdd z).1
  · calc ∫ z, f z ∂P_X ≤ ∫ _ : α, b ∂P_X :=
          integral_mono hf_int (integrable_const b) fun z ↦ (hf_bdd z).2
      _ = b := by simp

private lemma measurable_integral_kernel {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    {P_X : Measure α} [IsProbabilityMeasure P_X]
    {K : ℋ → α → ℝ} (hK : Measurable (Function.uncurry K)) :
    Measurable (fun h ↦ ∫ z, K h z ∂P_X) :=
  (StronglyMeasurable.integral_prod_right hK.stronglyMeasurable).measurable

private lemma measurable_empiricalExpectation_kernel {ℋ α : Type*}
    [MeasurableSpace ℋ] [MeasurableSpace α]
    {n : ℕ} {K : ℋ → α → ℝ} (hK : Measurable (Function.uncurry K)) (x : Fin n → α) :
    Measurable (fun h ↦ empiricalExpectation x (K h)) := by
  simp_rw [empiricalExpectation_def]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    hK.comp (measurable_id.prodMk measurable_const))

private lemma measurable_uncurry_integral_sub_empirical {ℋ α : Type*}
    [MeasurableSpace ℋ] [MeasurableSpace α]
    {P_X : Measure α} [IsProbabilityMeasure P_X] {n : ℕ}
    {K : ℋ → α → ℝ} (hK : Measurable (Function.uncurry K)) :
    Measurable (Function.uncurry fun (h : ℋ) (x : Fin n → α) ↦
      (∫ z, K h z ∂P_X) - empiricalExpectation x (K h)) := by
  refine (measurable_integral_kernel hK).comp measurable_fst |>.sub ?_
  simp_rw [empiricalExpectation_def]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    hK.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

private lemma integral_sub_empirical_eq {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X] {n : ℕ} (hn : 0 < n)
    {K : ℋ → α → ℝ} (hK : Measurable (Function.uncurry K))
    {a b : ℝ} (hK_bdd : ∀ h z, K h z ∈ Set.Icc a b)
    (Q : Measure ℋ) [IsProbabilityMeasure Q] (x : Fin n → α) :
    ∫ h, ((∫ z, K h z ∂P_X) - empiricalExpectation x (K h)) ∂Q =
      (∫ h, (∫ z, K h z ∂P_X) ∂Q) - ∫ h, empiricalExpectation x (K h) ∂Q := by
  have hpop_mem : ∀ h, ∫ z, K h z ∂P_X ∈ Set.Icc a b := fun h ↦
    integral_kernel_mem_Icc P_X (hK.comp (measurable_const.prodMk measurable_id)) (hK_bdd h)
  have hemp_mem : ∀ h, empiricalExpectation x (K h) ∈ Set.Icc a b := fun h ↦
    empiricalExpectation_mem_Icc hn x (hK_bdd h)
  have hpop_int : Integrable (fun h ↦ ∫ z, K h z ∂P_X) Q :=
    Integrable.of_bound (measurable_integral_kernel hK).aestronglyMeasurable (max |a| |b|)
      (ae_of_all _ fun h ↦ by
        rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs (hpop_mem h).1 (hpop_mem h).2)
  have hemp_int : Integrable (fun h ↦ empiricalExpectation x (K h)) Q :=
    Integrable.of_bound (measurable_empiricalExpectation_kernel hK x).aestronglyMeasurable
      (max |a| |b|) (ae_of_all _ fun h ↦ by
        rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs (hemp_mem h).1 (hemp_mem h).2)
  exact integral_sub hpop_int hemp_int

private lemma integral_exp_empiricalExpectation_sub_le {α : Type*} [MeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X] {n : ℕ} (hn : 0 < n)
    {f : α → ℝ} (hf_meas : Measurable f) {v psi1 : ℝ}
    (h1 : ∫ z, Real.exp ((v / (n : ℝ)) * ((∫ y, f y ∂P_X) - f z)) ∂P_X ≤ Real.exp psi1) :
    ∫ x : Fin n → α,
      Real.exp (v * ((∫ z, f z ∂P_X) - empiricalExpectation x f))
      ∂(Measure.pi fun _ : Fin n ↦ P_X) ≤ Real.exp ((n : ℝ) * psi1) := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P_X
  let m : ℝ := ∫ y, f y ∂P_X
  let Y : Fin n → (Fin n → α) → ℝ := fun i x ↦ m - f (x i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    measurable_const.sub (hf_meas.comp (measurable_pi_apply i))
  have hindep : iIndepFun Y Pn :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ P_X) (fun _ ↦ aemeasurable_id)).comp
      (fun _ z ↦ m - f z) (fun _ ↦ measurable_const.sub hf_meas)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfun_eq : (fun x : Fin n → α ↦ Real.exp (v * (m - empiricalExpectation x f))) =
      fun x ↦ Real.exp ((v / (n : ℝ)) * (∑ i : Fin n, Y i) x) := by
    ext x
    rw [Finset.sum_apply]
    congr 1
    simp only [Y, empiricalExpectation_def, Fintype.card_fin, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  rw [hfun_eq]
  change mgf (∑ i : Fin n, Y i) Pn (v / (n : ℝ)) ≤ Real.exp ((n : ℝ) * psi1)
  rw [iIndepFun.mgf_sum hindep hY_meas Finset.univ]
  have hid : ∀ i : Fin n, IdentDistrib (Y i) (fun z ↦ m - f z) Pn P_X := fun i ↦
    ⟨(hY_meas i).aemeasurable, (measurable_const.sub hf_meas).aemeasurable, by
      refine (Measure.map_map (measurable_const.sub hf_meas) (measurable_pi_apply i)).symm.trans ?_
      rw [(measurePreserving_eval (fun _ : Fin n ↦ P_X) i).map_eq]
      rfl⟩
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      mgf (Y i) Pn (v / (n : ℝ)) ≤ Real.exp psi1 := fun i _ ↦ by
    rw [mgf_congr_of_identDistrib (Y i) (fun z ↦ m - f z) (hid i)]
    exact h1
  calc ∏ i : Fin n, mgf (Y i) Pn (v / (n : ℝ))
      ≤ ∏ _ : Fin n, Real.exp psi1 := by
        gcongr with i hi
        · exact fun _ _ ↦ mgf_nonneg
        · exact hterm i hi
    _ = Real.exp ((n : ℝ) * psi1) := by
        rw [Finset.prod_const, Finset.card_fin, ← exp_natCast_mul]

private lemma one_lt_log_four_div {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 < Real.log (4 / δ) := by
  have hexp1 : Real.exp 1 ≤ 3 := by
    have hq := Real.exp_le_one_add_add_sq_div_of_le (le_refl (1 : ℝ)) zero_le_one
      (by norm_num : (1 : ℝ) < 3)
    linarith
  have hlt : Real.exp 1 < 4 / δ := by
    have h4 : (4 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hlt

private lemma nat_le_two_pow (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    push_cast; rw [pow_succ]; linarith

private lemma exists_dyadic_index_and_log_le {K δ : ℝ} (hK : 0 ≤ K)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let L₀ := Real.log (4 / δ)
    let A := K + L₀
    let r := Real.sqrt (A / L₀)
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ r ∧ r ≤ (2 : ℝ) ^ (k + 1) ∧
      K + Real.log (2 / (δ / 2 ^ (k + 1))) ≤ 2 * A := by
  classical
  intro L₀ A r
  have hL₀_gt : 1 < L₀ := one_lt_log_four_div hδ0 hδ1
  have hL₀_pos : 0 < L₀ := zero_lt_one.trans hL₀_gt
  have hL₀_le_A : L₀ ≤ A := le_add_of_nonneg_left hK
  have hA_gt : 1 < A := hL₀_gt.trans_le hL₀_le_A
  have hA_pos : 0 < A := zero_lt_one.trans hA_gt
  have hr_ge : 1 ≤ r := by
    dsimp [r]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hL₀_pos).mpr hL₀_le_A)
  have hr_sq : r ^ 2 = A / L₀ := Real.sq_sqrt (div_nonneg hA_pos.le hL₀_pos.le)
  have hex : ∃ m : ℕ, r < (2 : ℝ) ^ m := pow_unbounded_of_one_lt r one_lt_two
  let m₀ := Nat.find hex
  have hm₀_gt : r < (2 : ℝ) ^ m₀ := Nat.find_spec hex
  have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm₀_gt; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
  have hk_lt : k < m₀ := by omega
  have hk_le : (2 : ℝ) ^ k ≤ r := le_of_not_gt (Nat.find_min hex hk_lt)
  have hk_ge : r ≤ (2 : ℝ) ^ (k + 1) := by rw [hk] at hm₀_gt; exact le_of_lt hm₀_gt
  refine ⟨k, hk_le, hk_ge, ?_⟩
  have hk_le_A : (k : ℝ) ≤ A := by
    have hk1 : (k : ℝ) ≤ r := (nat_le_two_pow k).trans hk_le
    have hk2 : r ≤ r ^ 2 := by nlinarith
    have hk3 : A / L₀ ≤ A := div_le_self hA_pos.le hL₀_gt.le
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) hexp1
  have h2div : 2 / (δ / 2 ^ (k + 1)) = (2 : ℝ) ^ k * (4 / δ) := by
    simp only [div_eq_mul_inv, pow_succ, mul_inv, inv_inv]; ring
  rw [h2div, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hkmul : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
  dsimp [A, L₀]
  linarith

private lemma exists_iInter_measureReal_ge_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {δ : ℝ} (hδ0 : 0 ≤ δ)
    (E : ℕ → Set Ω) (hE_meas : ∀ k, MeasurableSet (E k))
    (hE_prob : ∀ k, 1 - δ / 2 ^ (k + 1) ≤ μ.real (E k)) :
    MeasurableSet (⋂ k, E k) ∧ 1 - δ ≤ μ.real (⋂ k, E k) := by
  refine ⟨MeasurableSet.iInter hE_meas,
    one_sub_le_measureReal_of_compl_le (MeasurableSet.iInter hE_meas) ?_⟩
  have hk_compl : ∀ k, μ.real (E k)ᶜ ≤ δ / 2 ^ (k + 1) := fun k ↦ by
    rw [measureReal_compl (hE_meas k), probReal_univ]
    linarith [hE_prob k]
  have hterm_nn : ∀ k : ℕ, 0 ≤ δ / 2 ^ (k + 1) := fun k ↦ by positivity
  have hterm_eq : (fun k : ℕ ↦ δ / 2 ^ (k + 1)) = fun k : ℕ ↦ (δ / 2) * (1 / 2 : ℝ) ^ k := by
    ext k; rw [one_div_pow, pow_succ]; ring
  have hsumm : Summable (fun k : ℕ ↦ δ / 2 ^ (k + 1)) := by
    rw [hterm_eq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_eq : ∑' k : ℕ, δ / 2 ^ (k + 1) = δ := by
    rw [hterm_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hμ_compl : μ (⋂ k, E k)ᶜ ≤ ENNReal.ofReal δ := by
    rw [Set.compl_iInter]
    calc μ (⋃ k, (E k)ᶜ) ≤ ∑' k, μ (E k)ᶜ := measure_iUnion_le _
      _ = ∑' k, ENNReal.ofReal (μ.real (E k)ᶜ) := by
          refine tsum_congr fun k ↦ ?_
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      _ ≤ ∑' k, ENNReal.ofReal (δ / 2 ^ (k + 1)) :=
          tsum_le_tsum (fun k ↦ ENNReal.ofReal_le_ofReal (hk_compl k))
      _ = ENNReal.ofReal (∑' k, δ / 2 ^ (k + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg hterm_nn hsumm).symm
      _ = ENNReal.ofReal δ := by rw [htsum_eq]
  exact ENNReal.toReal_le_of_le_ofReal hδ0 hμ_compl

private lemma sqrt_mul_div_eq {n A M2 : ℝ} (hn : 0 < n) (hA : 0 ≤ A) (hM2 : 0 < M2) :
    Real.sqrt (n * A / M2) * M2 / n = Real.sqrt (M2 * A / n) := by
  have h1 : Real.sqrt (n * A / M2) * M2 / n =
      Real.sqrt ((n * A / M2) * (M2 / n) ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  rw [h1]; congr 1; field_simp

private lemma div_sqrt_eq {n A M2 : ℝ} (hn : 0 < n) (hA : 0 < A) (hM2 : 0 < M2) :
    A / Real.sqrt (n * A / M2) = Real.sqrt (M2 * A / n) := by
  have h1 : A / Real.sqrt (n * A / M2) = Real.sqrt (A ^ 2 / (n * A / M2)) := by
    rw [Real.sqrt_div (sq_nonneg A), Real.sqrt_sq hA.le]
  rw [h1]; congr 1; field_simp

end Helpers

/-! ### 3. Bounded-Range Hoeffding / McAllester PAC-Bayes Inequalities -/

section HoeffdingPacBayes

/-- **Fixed-temperature Hoeffding–McAllester PAC-Bayes inequality**: for any bounded jointly
measurable loss `L : ℋ → α → ℝ` with values in `[a, b]`, sample size `n > 0`, inverse temperature
`lam > 0`, and confidence `δ ∈ (0, 1]`, with probability at least `1 - δ` over an i.i.d. sample
`x : Fin n → α` from `P_X`, simultaneously for every probability measure `Q` on `ℋ` with
`klDiv Q P ≠ ∞`,
`|∫ h, (∫ z, L h z ∂P_X) ∂Q - ∫ h, empiricalExpectation x (L h) ∂Q| ≤
  ((klDiv Q P).toReal + Real.log (2 / δ)) / lam + lam * (b - a) ^ 2 / (8 * n)`. -/
theorem pacBayes_hoeffding_abs_fixed_temp
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {n : ℕ} (hn : 0 < n)
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    {a b : ℝ} (hL_bdd : ∀ h z, L h z ∈ Set.Icc a b)
    {lam : ℝ} (hlam : 0 < lam)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        |∫ h, (∫ z, L h z ∂P_X) ∂Q - ∫ h, empiricalExpectation x (L h) ∂Q| ≤
          ((klDiv Q P).toReal + Real.log (2 / δ)) / lam + lam * (b - a) ^ 2 / (8 * (n : ℝ)) := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P_X
  let Δ : ℋ → (Fin n → α) → ℝ := fun h x ↦ (∫ z, L h z ∂P_X) - empiricalExpectation x (L h)
  have hΔ_meas : Measurable (Function.uncurry Δ) :=
    measurable_uncurry_integral_sub_empirical hL
  have hL_h_meas : ∀ h, Measurable (L h) := fun h ↦
    hL.comp (measurable_const.prodMk measurable_id)
  have hΔ_bdd : ∀ h x, |Δ h x| ≤ b - a := fun h x ↦
    abs_sub_le_of_mem_Icc (integral_kernel_mem_Icc P_X (hL_h_meas h) (hL_bdd h))
      (empiricalExpectation_mem_Icc hn x (hL_bdd h))
  have hexp_bound : ∀ (v : ℝ) (h : ℋ),
      ∫ x, Real.exp (v * Δ h x) ∂Pn ≤ Real.exp (v ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ))) := by
    intro v h
    have h1 : ∫ z, Real.exp ((v / (n : ℝ)) * ((∫ y, L h y ∂P_X) - L h z)) ∂P_X ≤
        Real.exp ((v / (n : ℝ)) ^ 2 * (b - a) ^ 2 / 8) := by
      have heq : (fun z ↦ Real.exp ((v / (n : ℝ)) * ((∫ y, L h y ∂P_X) - L h z))) =
          fun z ↦ Real.exp ((v / (n : ℝ)) * ∫ y, L h y ∂P_X) *
            Real.exp ((-v / (n : ℝ)) * L h z) := by
        ext z; rw [← Real.exp_add]; congr 1; ring
      rw [heq, integral_const_mul]
      have hhoef := InformationTheory.integral_exp_mul_le_of_mem_Icc (P := P_X)
        (hL_h_meas h).aemeasurable (ae_of_all P_X (hL_bdd h)) (-v / (n : ℝ))
      calc Real.exp ((v / (n : ℝ)) * ∫ y, L h y ∂P_X) *
            ∫ z, Real.exp ((-v / (n : ℝ)) * L h z) ∂P_X
          ≤ Real.exp ((v / (n : ℝ)) * ∫ y, L h y ∂P_X) *
              Real.exp ((-v / (n : ℝ)) * ∫ y, L h y ∂P_X +
                (-v / (n : ℝ)) ^ 2 * (b - a) ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left hhoef (Real.exp_pos _).le
        _ = Real.exp ((v / (n : ℝ)) ^ 2 * (b - a) ^ 2 / 8) := by
            rw [← Real.exp_add]; congr 1; ring
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    refine (integral_exp_empiricalExpectation_sub_le P_X hn (hL_h_meas h) h1).trans_eq ?_
    congr 1; field_simp
  let psi : ℝ := lam ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ))
  have hpsi_pos : ∀ h, ∫ x, Real.exp (lam * Δ h x) ∂Pn ≤ Real.exp psi := fun h ↦
    hexp_bound lam h
  have hpsi_neg : ∀ h, ∫ x, Real.exp (-lam * Δ h x) ∂Pn ≤ Real.exp psi := fun h ↦ by
    refine (hexp_bound (-lam) h).trans_eq ?_
    dsimp [psi]; ring_nf
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_master_abs_exponential P hΔ_meas hΔ_bdd hlam hpsi_pos hpsi_neg hδ0
  refine ⟨E, hE_meas, hE_prob, fun x hx Q _ hkl ↦ ?_⟩
  have hbd := hE_bd x hx Q hkl
  dsimp [Δ, psi] at hbd
  rw [integral_sub_empirical_eq P_X hn hL hL_bdd Q x] at hbd
  refine hbd.trans_eq ?_
  field_simp [hlam.ne']; ring

/-- **Universal-constant square-root Hoeffding–McAllester PAC-Bayes inequality**: eliminating the
inverse temperature `lam` via a countable dyadic union bound over `k : ℕ`, for any bounded jointly
measurable loss `L : ℋ → α → ℝ` with values in `[a, b]`, sample size `n > 0`, and confidence
`δ ∈ (0, 1]`, with probability at least `1 - δ` over `x : Fin n → α`, simultaneously for every
probability measure `Q` on `ℋ` with `klDiv Q P ≠ ∞`,
`|∫ h, (∫ z, L h z ∂P_X) ∂Q - ∫ h, empiricalExpectation x (L h) ∂Q| ≤
  2 * (b - a) * Real.sqrt (((klDiv Q P).toReal + Real.log (4 / δ)) / (2 * n))`. -/
theorem pacBayes_hoeffding_abs_sqrt
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) (P_X : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {n : ℕ} (hn : 0 < n)
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    {a b : ℝ} (hL_bdd : ∀ h z, L h z ∈ Set.Icc a b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        |∫ h, (∫ z, L h z ∂P_X) ∂Q - ∫ h, empiricalExpectation x (L h) ∂Q| ≤
          2 * (b - a) * Real.sqrt (((klDiv Q P).toReal + Real.log (4 / δ)) / (2 * (n : ℝ))) := by
  obtain ⟨h₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure P
  obtain ⟨z₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure P_X
  have hab : a ≤ b := (hL_bdd h₀ z₀).1.trans (hL_bdd h₀ z₀).2
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · obtain ⟨E, hE_meas, hE_prob, _⟩ :=
      pacBayes_hoeffding_abs_fixed_temp P P_X hn hL hL_bdd zero_lt_one hδ0
    refine ⟨E, hE_meas, hE_prob, fun x _ Q _ _ ↦ ?_⟩
    have hL_eq : ∀ h z, L h z = a := fun h z ↦ le_antisymm (hL_bdd h z).2 (hL_bdd h z).1
    have hpop_eq : (fun h ↦ ∫ z, L h z ∂P_X) = fun _ ↦ a := by ext h; simp [hL_eq h]
    have hemp_eq : (fun h ↦ empiricalExpectation x (L h)) = fun _ ↦ a := by
      ext h
      rw [empiricalExpectation_def, Fintype.card_fin]
      simp_rw [hL_eq h]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
    rw [hpop_eq, hemp_eq, sub_self, abs_zero, sub_self, mul_zero, zero_mul]
  · let D : ℝ := b - a
    have hD_pos : 0 < D := sub_pos.mpr hab_lt
    let L₀ : ℝ := Real.log (4 / δ)
    have hL₀_pos : 0 < L₀ := zero_lt_one.trans (one_lt_log_four_div hδ0 hδ1)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let lam₀ : ℝ := 4 * Real.sqrt (2 * (n : ℝ) * L₀) / D
    have hlam₀_pos : 0 < lam₀ := by positivity
    let lam : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * lam₀
    let δk : ℕ → ℝ := fun k ↦ δ / 2 ^ (k + 1)
    have hlam_pos : ∀ k, 0 < lam k := fun k ↦ by positivity
    have hδk_pos : ∀ k, 0 < δk k := fun k ↦ by positivity
    choose E hE_meas hE_prob hE_bd using fun k : ℕ ↦
      pacBayes_hoeffding_abs_fixed_temp P P_X hn hL hL_bdd (hlam_pos k) (hδk_pos k)
    obtain ⟨hE_int_meas, hE_int_prob⟩ :=
      exists_iInter_measureReal_ge_one_sub hδ0.le E hE_meas hE_prob
    refine ⟨⋂ k, E k, hE_int_meas, hE_int_prob, fun x hx Q _ hkl ↦ ?_⟩
    let K : ℝ := (klDiv Q P).toReal
    have hK_nn : 0 ≤ K := ENNReal.toReal_nonneg
    let A : ℝ := K + L₀
    have hA_pos : 0 < A := hL₀_pos.trans_le (le_add_of_nonneg_left hK_nn)
    let r : ℝ := Real.sqrt (A / L₀)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hA_pos hL₀_pos)
    obtain ⟨k, hk_le, hk_ge, hlog_bd⟩ := exists_dyadic_index_and_log_le hK_nn hδ0 hδ1
    have hrlam₀ : r * lam₀ = 4 * Real.sqrt (2 * (n : ℝ) * A) / D := by
      dsimp [lam₀, r]
      have hsqrt_eq : Real.sqrt (A / L₀) * Real.sqrt (2 * (n : ℝ) * L₀) =
          Real.sqrt (2 * (n : ℝ) * A) := by
        rw [← Real.sqrt_mul (div_nonneg hA_pos.le hL₀_pos.le)]
        congr 1; field_simp
      calc Real.sqrt (A / L₀) * (4 * Real.sqrt (2 * (n : ℝ) * L₀) / D)
          = 4 * (Real.sqrt (A / L₀) * Real.sqrt (2 * (n : ℝ) * L₀)) / D := by ring
        _ = 4 * Real.sqrt (2 * (n : ℝ) * A) / D := by rw [hsqrt_eq]
    have hS_eq : D * Real.sqrt (A / (2 * (n : ℝ))) =
        D * Real.sqrt (2 * (n : ℝ) * A) / (2 * (n : ℝ)) := by
      have h1 : Real.sqrt (A / (2 * (n : ℝ))) = Real.sqrt (2 * (n : ℝ) * A) / (2 * (n : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)),
          ← Real.sqrt_div (by positivity)]
        congr 1; field_simp; rw [Real.sq_sqrt (by positivity)]
      rw [h1]; ring
    have hterm1 : (K + Real.log (2 / δk k)) / lam k ≤ D * Real.sqrt (A / (2 * (n : ℝ))) := by
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc (K + Real.log (2 / δk k)) / lam k
          ≤ (2 * A) / ((2 : ℝ) ^ k * lam₀) :=
            div_le_div_of_nonneg_right hlog_bd (hlam_pos k).le
        _ = (2 * A * r) / ((2 : ℝ) ^ k * r * lam₀) := by field_simp
        _ ≤ (2 * A * (2 : ℝ) ^ (k + 1)) / ((2 : ℝ) ^ k * r * lam₀) := by gcongr
        _ = (4 * A) / (r * lam₀) := by rw [pow_succ']; field_simp; norm_num
        _ = D * A / Real.sqrt (2 * (n : ℝ) * A) := by rw [hrlam₀]; field_simp
        _ = D * Real.sqrt (2 * (n : ℝ) * A) / (2 * (n : ℝ)) := by
            field_simp; rw [Real.sq_sqrt (by positivity)]
        _ = D * Real.sqrt (A / (2 * (n : ℝ))) := hS_eq.symm
    have hterm2 : lam k * D ^ 2 / (8 * (n : ℝ)) ≤ D * Real.sqrt (A / (2 * (n : ℝ))) := by
      calc lam k * D ^ 2 / (8 * (n : ℝ))
          = ((2 : ℝ) ^ k * lam₀) * D ^ 2 / (8 * (n : ℝ)) := rfl
        _ ≤ (r * lam₀) * D ^ 2 / (8 * (n : ℝ)) := by gcongr
        _ = (4 * Real.sqrt (2 * (n : ℝ) * A) / D) * D ^ 2 / (8 * (n : ℝ)) := by rw [hrlam₀]
        _ = D * Real.sqrt (2 * (n : ℝ) * A) / (2 * (n : ℝ)) := by field_simp; ring
        _ = D * Real.sqrt (A / (2 * (n : ℝ))) := hS_eq.symm
    have hbound_k := hE_bd k x (Set.mem_iInter.mp hx k) Q hkl
    change |∫ h, (∫ z, L h z ∂P_X) ∂Q - ∫ h, empiricalExpectation x (L h) ∂Q| ≤
      (K + Real.log (2 / δk k)) / lam k + lam k * D ^ 2 / (8 * (n : ℝ)) at hbound_k
    linarith

end HoeffdingPacBayes

/-! ### 4. Importance-Weighted Bernstein and Self-Normalized PAC-Bayes Inequalities -/

section ImportanceBernstein

/-- Elementary quadratic exponential upper bound: for all `u ≤ 1`,
`Real.exp u ≤ 1 + u + u ^ 2`. -/
theorem exp_le_one_add_add_sq {u : ℝ} (hu : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := Real.exp_le_one_add_add_sq_div_of_le hu zero_le_one (by norm_num : (1 : ℝ) < 3)
  have hden : (2 * (1 - (1 : ℝ) / 3)) = 4 / 3 := by norm_num
  rw [hden] at h
  nlinarith [sq_nonneg u]

private lemma integral_exp_mul_sub_le_of_nonneg_le {α : Type*} [MeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X]
    {Y : α → ℝ} (hY_meas : Measurable Y) (hY0 : ∀ z, 0 ≤ Y z)
    {B : ℝ} (hB : 0 < B) (hYB : ∀ z, Y z ≤ B)
    {M2 : ℝ} (hM2 : ∫ z, Y z ^ 2 ∂P_X ≤ M2)
    {s : ℝ} (hs : |s| ≤ 1 / B) :
    ∫ z, Real.exp (s * (Y z - ∫ y, Y y ∂P_X)) ∂P_X ≤ Real.exp (s ^ 2 * M2) := by
  let m : ℝ := ∫ y, Y y ∂P_X
  have hm_mem : m ∈ Set.Icc 0 B :=
    integral_kernel_mem_Icc P_X hY_meas (fun z ↦ ⟨hY0 z, hYB z⟩)
  have hY_int : Integrable Y P_X :=
    Integrable.of_bound hY_meas.aestronglyMeasurable B
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hY0 z)]; exact hYB z)
  have hY2_int : Integrable (fun z ↦ Y z ^ 2) P_X :=
    Integrable.of_bound (hY_meas.pow_const 2).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [hY0 z]) (hYB z))
  have hdiff_int : Integrable (fun z ↦ Y z - m) P_X := hY_int.sub (integrable_const m)
  have hdiff2_int : Integrable (fun z ↦ (Y z - m) ^ 2) P_X := by
    have heq : (fun z ↦ (Y z - m) ^ 2) = fun z ↦ Y z ^ 2 - 2 * m * Y z + m ^ 2 := by
      ext z; ring
    rw [heq]
    exact (hY2_int.sub (hY_int.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have harg_le : ∀ z, s * (Y z - m) ≤ 1 := fun z ↦ by
    have habs : |Y z - m| ≤ B :=
      (abs_sub_le_of_mem_Icc ⟨hY0 z, hYB z⟩ hm_mem).trans_eq (sub_zero B)
    calc s * (Y z - m) ≤ |s * (Y z - m)| := le_abs_self _
      _ = |s| * |Y z - m| := abs_mul s (Y z - m)
      _ ≤ (1 / B) * B := mul_le_mul hs habs (abs_nonneg _) (by positivity)
      _ = 1 := one_div_mul_cancel hB.ne'
  have hexp_int : Integrable (fun z ↦ Real.exp (s * (Y z - m))) P_X :=
    Integrable.of_bound ((hY_meas.sub measurable_const).const_mul s).exp.aestronglyMeasurable
      (Real.exp 1) (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (harg_le z))
  have hpt : ∀ z, Real.exp (s * (Y z - m)) ≤
      1 + s * (Y z - m) + s ^ 2 * (Y z - m) ^ 2 := fun z ↦
    (exp_le_one_add_add_sq (harg_le z)).trans_eq (by ring)
  have hrhs_int : Integrable (fun z ↦ (1 + s * (Y z - m)) + s ^ 2 * (Y z - m) ^ 2) P_X :=
    ((integrable_const (1 : ℝ)).add (hdiff_int.const_mul s)).add (hdiff2_int.const_mul (s ^ 2))
  have hint_diff : ∫ z, (Y z - m) ∂P_X = 0 := by
    rw [integral_sub hY_int (integrable_const m)]; simp [m]
  have hint_diff2 : ∫ z, (Y z - m) ^ 2 ∂P_X ≤ M2 := by
    have heq : (fun z ↦ (Y z - m) ^ 2) = fun z ↦ (Y z ^ 2 - 2 * m * Y z) + m ^ 2 := by
      ext z; ring
    have hsub : ∫ z, (Y z ^ 2 - 2 * m * Y z) ∂P_X =
        (∫ z, Y z ^ 2 ∂P_X) - 2 * m * ∫ z, Y z ∂P_X := by
      simpa [integral_const_mul] using integral_sub hY2_int (hY_int.const_mul (2 * m))
    have hadd : ∫ z, ((Y z ^ 2 - 2 * m * Y z) + m ^ 2) ∂P_X =
        (∫ z, (Y z ^ 2 - 2 * m * Y z) ∂P_X) + m ^ 2 := by
      simpa using integral_add (hY2_int.sub (hY_int.const_mul (2 * m))) (integrable_const (m ^ 2))
    rw [heq, hadd, hsub]
    have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
    change ∫ z, Y z ^ 2 ∂P_X - 2 * m * m + m ^ 2 ≤ M2
    linarith
  have hint_12 : ∫ z, (1 + s * (Y z - m)) ∂P_X = 1 + s * ∫ z, (Y z - m) ∂P_X := by
    simpa [integral_const_mul] using integral_add (integrable_const (1 : ℝ)) (hdiff_int.const_mul s)
  have hint_rhs : ∫ z, (1 + s * (Y z - m) + s ^ 2 * (Y z - m) ^ 2) ∂P_X =
      1 + s * (∫ z, (Y z - m) ∂P_X) + s ^ 2 * (∫ z, (Y z - m) ^ 2 ∂P_X) := by
    simpa [hint_12, integral_const_mul] using
      integral_add ((integrable_const (1 : ℝ)).add (hdiff_int.const_mul s))
        (hdiff2_int.const_mul (s ^ 2))
  calc ∫ z, Real.exp (s * (Y z - m)) ∂P_X
      ≤ ∫ z, (1 + s * (Y z - m) + s ^ 2 * (Y z - m) ^ 2) ∂P_X :=
        integral_mono hexp_int hrhs_int hpt
    _ = 1 + s ^ 2 * (∫ z, (Y z - m) ^ 2 ∂P_X) := by
        rw [hint_rhs, hint_diff, mul_zero, add_zero]
    _ ≤ 1 + s ^ 2 * M2 := by gcongr
    _ ≤ Real.exp (s ^ 2 * M2) := by
        linarith [Real.add_one_le_exp (s ^ 2 * M2)]

private lemma weighted_loss_sq_integral_le {α : Type*} [MeasurableSpace α]
    (P_X : Measure α) [IsProbabilityMeasure P_X]
    {w : α → ℝ} (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {B : ℝ}
    (hwB : ∀ z, w z ≤ B) {M2 : ℝ} (hM2 : ∫ z, w z ^ 2 ∂P_X ≤ M2)
    {g : α → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z, (w z * g z) ^ 2 ∂P_X ≤ M2 := by
  have hY_meas : Measurable (fun z ↦ w z * g z) := hw.mul hg_meas
  have hY0 : ∀ z, 0 ≤ w z * g z := fun z ↦ mul_nonneg (hw0 z) (hg_bdd z).1
  have hYB : ∀ z, w z * g z ≤ B := fun z ↦
    calc w z * g z ≤ w z * 1 := mul_le_mul_of_nonneg_left (hg_bdd z).2 (hw0 z)
      _ = w z := mul_one _
      _ ≤ B := hwB z
  obtain ⟨z₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure P_X
  have hB_nn : 0 ≤ B := (hw0 z₀).trans (hwB z₀)
  have hY2_int : Integrable (fun z ↦ (w z * g z) ^ 2) P_X :=
    Integrable.of_bound (hY_meas.pow_const 2).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [hY0 z, hB_nn]) (hYB z))
  have hw2_int : Integrable (fun z ↦ w z ^ 2) P_X :=
    Integrable.of_bound (hw.pow_const 2).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [hw0 z, hB_nn]) (hwB z))
  have hpt : ∀ z, (w z * g z) ^ 2 ≤ w z ^ 2 := fun z ↦
    sq_le_sq' (by linarith [hY0 z, hw0 z])
      (by calc w z * g z ≤ w z * 1 := mul_le_mul_of_nonneg_left (hg_bdd z).2 (hw0 z)
        _ = w z := mul_one _)
  exact (integral_mono hY2_int hw2_int hpt).trans hM2

/-- **Centered second-moment CGF bound for importance-weighted losses**: if `w : α → ℝ` is
measurable with `0 ≤ w z ≤ B` (`0 < B`) and `∫ z, w z ^ 2 ∂P_X ≤ M2`, and `L : ℋ → α → ℝ`
satisfies `L h z ∈ [0, 1]`, then for any `0 < lam ≤ n / B` (`0 < n`), both
`Real.log (∫ z, Real.exp ((lam / n) * (w z * L h z - ∫ y, w y * L h y ∂P_X)) ∂P_X)` and
`Real.log (∫ z, Real.exp ((lam / n) * ((∫ y, w y * L h y ∂P_X) - w z * L h z)) ∂P_X)` are
bounded above by `(lam / n) ^ 2 * M2`. -/
theorem log_integral_exp_mul_sub_le_of_nonneg_le
    {ℋ α : Type*} [MeasurableSpace α]
    {P_X : Measure α} [IsProbabilityMeasure P_X]
    {w : α → ℝ} (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {B : ℝ} (hB : 0 < B)
    (hwB : ∀ z, w z ≤ B) {M2 : ℝ} (hM2 : ∫ z, w z ^ 2 ∂P_X ≤ M2)
    {L : ℋ → α → ℝ} (hL_meas : ∀ h, Measurable (L h))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ (n : ℝ) / B)
    (h : ℋ) :
    Real.log (∫ z, Real.exp ((lam / (n : ℝ)) *
        (w z * L h z - ∫ y, w y * L h y ∂P_X)) ∂P_X) ≤ (lam / (n : ℝ)) ^ 2 * M2 ∧
      Real.log (∫ z, Real.exp ((lam / (n : ℝ)) *
        ((∫ y, w y * L h y ∂P_X) - w z * L h z)) ∂P_X) ≤ (lam / (n : ℝ)) ^ 2 * M2 := by
  let Y : α → ℝ := fun z ↦ w z * L h z
  have hY_meas : Measurable Y := hw.mul (hL_meas h)
  have hY0 : ∀ z, 0 ≤ Y z := fun z ↦ mul_nonneg (hw0 z) (hL_bdd h z).1
  have hYB : ∀ z, Y z ≤ B := fun z ↦
    calc w z * L h z ≤ w z * 1 := mul_le_mul_of_nonneg_left (hL_bdd h z).2 (hw0 z)
      _ = w z := mul_one _
      _ ≤ B := hwB z
  have hYM2 : ∫ z, Y z ^ 2 ∂P_X ≤ M2 :=
    weighted_loss_sq_integral_le P_X hw hw0 hwB hM2 (hL_meas h) (hL_bdd h)
  have ht_pos : 0 < lam / (n : ℝ) := div_pos hlam_pos (Nat.cast_pos.mpr hn)
  have htB : lam / (n : ℝ) ≤ 1 / B := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) hB]
    have h1 := (le_div_iff₀ hB).mp hlam_le
    linarith
  have hs_pos : |lam / (n : ℝ)| ≤ 1 / B := by rwa [abs_of_pos ht_pos]
  have hs_neg : |-(lam / (n : ℝ))| ≤ 1 / B := by rwa [abs_neg, abs_of_pos ht_pos]
  have hmgf1 := integral_exp_mul_sub_le_of_nonneg_le P_X hY_meas hY0 hB hYB hYM2 hs_pos
  have hmgf2 := integral_exp_mul_sub_le_of_nonneg_le P_X hY_meas hY0 hB hYB hYM2 hs_neg
  have hm := integral_kernel_mem_Icc P_X hY_meas (fun y ↦ ⟨hY0 y, hYB y⟩)
  have hexp_pos1 : 0 < ∫ z, Real.exp ((lam / (n : ℝ)) * (Y z - ∫ y, Y y ∂P_X)) ∂P_X := by
    refine integral_exp_pos (Integrable.of_bound
      ((hY_meas.sub measurable_const).const_mul _).exp.aestronglyMeasurable (Real.exp 1)
      (ae_of_all _ fun z ↦ ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    calc (lam / (n : ℝ)) * (Y z - ∫ y, Y y ∂P_X)
        ≤ (lam / (n : ℝ)) * B :=
          mul_le_mul_of_nonneg_left (by linarith [hYB z, hm.1]) ht_pos.le
      _ ≤ (1 / B) * B := mul_le_mul_of_nonneg_right htB hB.le
      _ = 1 := one_div_mul_cancel hB.ne'
  have hexp_pos2 : 0 < ∫ z, Real.exp ((lam / (n : ℝ)) * ((∫ y, Y y ∂P_X) - Y z)) ∂P_X := by
    refine integral_exp_pos (Integrable.of_bound
      ((measurable_const.sub hY_meas).const_mul _).exp.aestronglyMeasurable (Real.exp 1)
      (ae_of_all _ fun z ↦ ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    calc (lam / (n : ℝ)) * ((∫ y, Y y ∂P_X) - Y z)
        ≤ (lam / (n : ℝ)) * B :=
          mul_le_mul_of_nonneg_left (by linarith [hY0 z, hm.2]) ht_pos.le
      _ ≤ (1 / B) * B := mul_le_mul_of_nonneg_right htB hB.le
      _ = 1 := one_div_mul_cancel hB.ne'
  constructor
  · exact (Real.log_le_log hexp_pos1 hmgf1).trans_eq (Real.log_exp _)
  · have heq2 : (fun z ↦ Real.exp (-(lam / (n : ℝ)) * (Y z - ∫ y, Y y ∂P_X))) =
        fun z ↦ Real.exp ((lam / (n : ℝ)) * ((∫ y, Y y ∂P_X) - Y z)) := by
      ext z; congr 1; ring
    rw [heq2] at hmgf2
    refine (Real.log_le_log hexp_pos2 hmgf2).trans_eq ?_
    rw [Real.log_exp]; ring

/-- **Fixed-temperature importance-weighted Bernstein PAC-Bayes inequality**: for measurable
importance weights `0 ≤ w ≤ B` (`0 < B`) with second moment `∫ w^2 dP_X ≤ M2`, jointly
measurable loss `L : ℋ → α → [0, 1]`, sample size `n > 0`, `0 < lam ≤ n / B`, and `δ ∈ (0, 1]`,
with probability at least `1 - δ` under `Measure.pi (fun _ : Fin n ↦ P_X)`, simultaneously for
all probability measures `Q` on `ℋ` with `klDiv Q P ≠ ∞`,
`|∫ h, (∫ z, w z * L h z ∂P_X) ∂Q - ∫ h, empiricalExpectation x (fun z ↦ w z * L h z) ∂Q| ≤
  ((klDiv Q P).toReal + Real.log (2 / δ)) / lam + lam * M2 / n`. -/
theorem pacBayes_importance_bernstein_fixed_temp
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) {P_X : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {w : α → ℝ} (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {B : ℝ} (hB : 0 < B)
    (hwB : ∀ z, w z ≤ B) {M2 : ℝ} (hM2 : ∫ z, w z ^ 2 ∂P_X ≤ M2)
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ (n : ℝ) / B)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        |∫ h, (∫ z, w z * L h z ∂P_X) ∂Q -
            ∫ h, empiricalExpectation x (fun z ↦ w z * L h z) ∂Q| ≤
          ((klDiv Q P).toReal + Real.log (2 / δ)) / lam + lam * M2 / (n : ℝ) := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P_X
  let K : ℋ → α → ℝ := fun h z ↦ w z * L h z
  have hK_meas : Measurable (Function.uncurry K) := (hw.comp measurable_snd).mul hL
  have hK_h_meas : ∀ h, Measurable (K h) := fun h ↦
    hK_meas.comp (measurable_const.prodMk measurable_id)
  have hK0 : ∀ h z, 0 ≤ K h z := fun h z ↦ mul_nonneg (hw0 z) (hL_bdd h z).1
  have hKB : ∀ h z, K h z ≤ B := fun h z ↦
    calc w z * L h z ≤ w z * 1 := mul_le_mul_of_nonneg_left (hL_bdd h z).2 (hw0 z)
      _ = w z := mul_one _
      _ ≤ B := hwB z
  have hK_bdd : ∀ h z, K h z ∈ Set.Icc 0 B := fun h z ↦ ⟨hK0 h z, hKB h z⟩
  let Δ : ℋ → (Fin n → α) → ℝ := fun h x ↦ (∫ z, K h z ∂P_X) - empiricalExpectation x (K h)
  have hΔ_meas : Measurable (Function.uncurry Δ) :=
    measurable_uncurry_integral_sub_empirical hK_meas
  have hΔ_bdd : ∀ h x, |Δ h x| ≤ B := fun h x ↦ by
    simpa only [sub_zero] using
      abs_sub_le_of_mem_Icc (integral_kernel_mem_Icc P_X (hK_h_meas h) (hK_bdd h))
        (empiricalExpectation_mem_Icc hn x (hK_bdd h))
  have hL_h_meas : ∀ h, Measurable (L h) := fun h ↦
    hL.comp (measurable_const.prodMk measurable_id)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ht_pos : 0 < lam / (n : ℝ) := div_pos hlam_pos (Nat.cast_pos.mpr hn)
  have htB : lam / (n : ℝ) ≤ 1 / B := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) hB]
    have h1 := (le_div_iff₀ hB).mp hlam_le
    linarith
  let psi : ℝ := lam ^ 2 * M2 / (n : ℝ)
  have hpsi_pos : ∀ h, ∫ x, Real.exp (lam * Δ h x) ∂Pn ≤ Real.exp psi := fun h ↦ by
    have hKM2 := weighted_loss_sq_integral_le P_X hw hw0 hwB hM2 (hL_h_meas h) (hL_bdd h)
    have h1 := integral_exp_mul_sub_le_of_nonneg_le P_X (hK_h_meas h) (hK0 h) hB (hKB h) hKM2
      (s := -(lam / (n : ℝ))) (by rwa [abs_neg, abs_of_pos ht_pos])
    have h1' : ∫ z, Real.exp ((lam / (n : ℝ)) * ((∫ y, K h y ∂P_X) - K h z)) ∂P_X ≤
        Real.exp ((lam / (n : ℝ)) ^ 2 * M2) := by
      convert h1 using 2
      · ext z; congr 1; ring
      · ring
    refine (integral_exp_empiricalExpectation_sub_le P_X hn (hK_h_meas h) h1').trans_eq ?_
    congr 1; dsimp [psi]; field_simp
  have hpsi_neg : ∀ h, ∫ x, Real.exp (-lam * Δ h x) ∂Pn ≤ Real.exp psi := fun h ↦ by
    have hKM2 := weighted_loss_sq_integral_le P_X hw hw0 hwB hM2 (hL_h_meas h) (hL_bdd h)
    have h1 := integral_exp_mul_sub_le_of_nonneg_le P_X (hK_h_meas h) (hK0 h) hB (hKB h) hKM2
      (s := lam / (n : ℝ)) (by rwa [abs_of_pos ht_pos])
    have h1' : ∫ z, Real.exp ((-lam / (n : ℝ)) * ((∫ y, K h y ∂P_X) - K h z)) ∂P_X ≤
        Real.exp ((lam / (n : ℝ)) ^ 2 * M2) := by
      convert h1 using 2
      ext z; congr 1; ring
    refine (integral_exp_empiricalExpectation_sub_le P_X hn (hK_h_meas h) h1').trans_eq ?_
    congr 1; dsimp [psi]; field_simp
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_master_abs_exponential P hΔ_meas hΔ_bdd hlam_pos hpsi_pos hpsi_neg hδ0
  refine ⟨E, hE_meas, hE_prob, fun x hx Q _ hkl ↦ ?_⟩
  have hbd := hE_bd x hx Q hkl
  dsimp [Δ, psi] at hbd
  rw [integral_sub_empirical_eq P_X hn hK_meas hK_bdd Q x] at hbd
  refine hbd.trans_eq ?_
  field_simp [hlam_pos.ne']; ring

/-- **Universal-constant dyadic importance-weighted Bernstein PAC-Bayes inequality**: eliminating
the inverse temperature `lam` via a countable dyadic union bound, under the assumptions of
`pacBayes_importance_bernstein_fixed_temp`, with probability at least `1 - δ` under
`Measure.pi (fun _ : Fin n ↦ P_X)`, simultaneously for all probability measures `Q` on `ℋ` with
`klDiv Q P ≠ ∞`,
`|∫ h, (∫ z, w z * L h z ∂P_X) ∂Q - ∫ h, empiricalExpectation x (fun z ↦ w z * L h z) ∂Q| ≤
  4 * Real.sqrt (M2 * ((klDiv Q P).toReal + Real.log (8 / δ)) / n) +
    2 * B * ((klDiv Q P).toReal + Real.log (8 / δ)) / n`. -/
theorem pacBayes_importance_bernstein_sqrt
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) {P_X : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {w : α → ℝ} (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {B : ℝ} (hB : 0 < B)
    (hwB : ∀ z, w z ≤ B) {M2 : ℝ} (hM2_nn : 0 ≤ M2) (hM2 : ∫ z, w z ^ 2 ∂P_X ≤ M2)
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        |∫ h, (∫ z, w z * L h z ∂P_X) ∂Q -
            ∫ h, empiricalExpectation x (fun z ↦ w z * L h z) ∂Q| ≤
          4 * Real.sqrt (M2 * ((klDiv Q P).toReal + Real.log (8 / δ)) / (n : ℝ)) +
            2 * B * ((klDiv Q P).toReal + Real.log (8 / δ)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le hM2_nn with rfl | hM2_pos
  · have hlam_pos : 0 < (n : ℝ) / B := div_pos hn_pos hB
    obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
      pacBayes_importance_bernstein_fixed_temp P hw hw0 hB hwB hM2 hL hL_bdd hn
        hlam_pos le_rfl hδ0
    refine ⟨E, hE_meas, hE_prob, fun x hx Q _ hkl ↦ ?_⟩
    have hbd := hE_bd x hx Q hkl
    have hkl_nn : 0 ≤ (klDiv Q P).toReal := ENNReal.toReal_nonneg
    have hlog28 : Real.log (2 / δ) ≤ Real.log (8 / δ) :=
      Real.log_le_log (by positivity) (by gcongr; norm_num)
    have hlog8_nn : 0 ≤ Real.log (8 / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    have h1 : B * ((klDiv Q P).toReal + Real.log (2 / δ)) / (n : ℝ) ≤
        B * ((klDiv Q P).toReal + Real.log (8 / δ)) / (n : ℝ) := by gcongr
    have h2 : B * ((klDiv Q P).toReal + Real.log (8 / δ)) / (n : ℝ) ≤
        2 * B * ((klDiv Q P).toReal + Real.log (8 / δ)) / (n : ℝ) := by
      have hnn : 0 ≤ B * ((klDiv Q P).toReal + Real.log (8 / δ)) / (n : ℝ) := by positivity
      calc B * ((klDiv Q P).toReal + Real.log (8 / δ)) / (n : ℝ)
          = 1 * (B * ((klDiv Q P).toReal + Real.log (8 / δ)) / (n : ℝ)) := (one_mul _).symm
        _ ≤ 2 * (B * ((klDiv Q P).toReal + Real.log (8 / δ)) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = 2 * B * ((klDiv Q P).toReal + Real.log (8 / δ)) / (n : ℝ) := by ring
    calc |∫ h, (∫ z, w z * L h z ∂P_X) ∂Q -
            ∫ h, empiricalExpectation x (fun z ↦ w z * L h z) ∂Q|
        ≤ ((klDiv Q P).toReal + Real.log (2 / δ)) / ((n : ℝ) / B) +
            ((n : ℝ) / B) * 0 / (n : ℝ) := hbd
      _ = B * ((klDiv Q P).toReal + Real.log (2 / δ)) / (n : ℝ) := by field_simp; ring
      _ ≤ 2 * B * ((klDiv Q P).toReal + Real.log (8 / δ)) / (n : ℝ) := h1.trans h2
      _ = 4 * Real.sqrt (0 * ((klDiv Q P).toReal + Real.log (8 / δ)) / (n : ℝ)) +
            2 * B * ((klDiv Q P).toReal + Real.log (8 / δ)) / (n : ℝ) := by simp
  · let L₀ : ℝ := Real.log (4 / δ)
    have hL₀_pos : 0 < L₀ := zero_lt_one.trans (one_lt_log_four_div hδ0 hδ1)
    let lam₀ : ℝ := 2 * Real.sqrt ((n : ℝ) * L₀ / M2)
    have hlam₀_pos : 0 < lam₀ := by positivity
    let lam : ℕ → ℝ := fun k ↦ min ((2 : ℝ) ^ k * lam₀) ((n : ℝ) / B)
    let δk : ℕ → ℝ := fun k ↦ δ / 2 ^ (k + 1)
    have hlam_pos : ∀ k, 0 < lam k := fun k ↦ lt_min (by positivity) (div_pos hn_pos hB)
    have hlam_le : ∀ k, lam k ≤ (n : ℝ) / B := fun k ↦ min_le_right _ _
    have hδk_pos : ∀ k, 0 < δk k := fun k ↦ by positivity
    choose E hE_meas hE_prob hE_bd using fun k : ℕ ↦
      pacBayes_importance_bernstein_fixed_temp P hw hw0 hB hwB hM2 hL hL_bdd hn
        (hlam_pos k) (hlam_le k) (hδk_pos k)
    obtain ⟨hE_int_meas, hE_int_prob⟩ :=
      exists_iInter_measureReal_ge_one_sub hδ0.le E hE_meas hE_prob
    refine ⟨⋂ k, E k, hE_int_meas, hE_int_prob, fun x hx Q _ hkl ↦ ?_⟩
    let K : ℝ := (klDiv Q P).toReal
    have hK_nn : 0 ≤ K := ENNReal.toReal_nonneg
    let A : ℝ := K + L₀
    have hA_pos : 0 < A := hL₀_pos.trans_le (le_add_of_nonneg_left hK_nn)
    let r : ℝ := Real.sqrt (A / L₀)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hA_pos hL₀_pos)
    obtain ⟨k, hk_le, hk_ge, hlog_bd⟩ := exists_dyadic_index_and_log_le hK_nn hδ0 hδ1
    have hrlam₀ : r * lam₀ = 2 * Real.sqrt ((n : ℝ) * A / M2) := by
      dsimp [lam₀, r]
      have hsqrt_eq : Real.sqrt (A / L₀) * Real.sqrt ((n : ℝ) * L₀ / M2) =
          Real.sqrt ((n : ℝ) * A / M2) := by
        rw [← Real.sqrt_mul (div_nonneg hA_pos.le hL₀_pos.le)]
        congr 1; field_simp
      calc Real.sqrt (A / L₀) * (2 * Real.sqrt ((n : ℝ) * L₀ / M2))
          = 2 * (Real.sqrt (A / L₀) * Real.sqrt ((n : ℝ) * L₀ / M2)) := by ring
        _ = 2 * Real.sqrt ((n : ℝ) * A / M2) := by rw [hsqrt_eq]
    have hprod_eq := sqrt_mul_div_eq hn_pos hA_pos.le hM2_pos
    have hdiv_eq := div_sqrt_eq hn_pos hA_pos hM2_pos
    have hbound_k := hE_bd k x (Set.mem_iInter.mp hx k) Q hkl
    have hbound_A : |∫ h, (∫ z, w z * L h z ∂P_X) ∂Q -
        ∫ h, empiricalExpectation x (fun z ↦ w z * L h z) ∂Q| ≤
        4 * Real.sqrt (M2 * A / (n : ℝ)) + 2 * B * A / (n : ℝ) := by
      rcases le_total ((2 : ℝ) ^ k * lam₀) ((n : ℝ) / B) with hmin | hmin
      · have hlam_eq : lam k = (2 : ℝ) ^ k * lam₀ := min_eq_left hmin
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hterm1 : (K + Real.log (2 / δk k)) / lam k ≤ 2 * Real.sqrt (M2 * A / (n : ℝ)) := by
          calc (K + Real.log (2 / δk k)) / lam k
              ≤ (2 * A) / ((2 : ℝ) ^ k * lam₀) := by
                rw [hlam_eq]
                exact div_le_div_of_nonneg_right hlog_bd (by positivity)
            _ = (2 * A * r) / ((2 : ℝ) ^ k * r * lam₀) := by field_simp
            _ ≤ (2 * A * (2 : ℝ) ^ (k + 1)) / ((2 : ℝ) ^ k * r * lam₀) := by gcongr
            _ = (4 * A) / (r * lam₀) := by rw [pow_succ']; field_simp; ring
            _ = 2 * (A / Real.sqrt ((n : ℝ) * A / M2)) := by rw [hrlam₀]; ring
            _ = 2 * Real.sqrt (M2 * A / (n : ℝ)) := by rw [hdiv_eq]
        have hterm2 : lam k * M2 / (n : ℝ) ≤ 2 * Real.sqrt (M2 * A / (n : ℝ)) := by
          calc lam k * M2 / (n : ℝ)
              = ((2 : ℝ) ^ k * lam₀) * M2 / (n : ℝ) := by rw [hlam_eq]
            _ ≤ (r * lam₀) * M2 / (n : ℝ) := by gcongr
            _ = 2 * (Real.sqrt ((n : ℝ) * A / M2) * M2 / (n : ℝ)) := by rw [hrlam₀]; ring
            _ = 2 * Real.sqrt (M2 * A / (n : ℝ)) := by rw [hprod_eq]
        have h2B_nn : 0 ≤ 2 * B * A / (n : ℝ) := by positivity
        change |∫ h, (∫ z, w z * L h z ∂P_X) ∂Q -
            ∫ h, empiricalExpectation x (fun z ↦ w z * L h z) ∂Q| ≤
          (K + Real.log (2 / δk k)) / lam k + lam k * M2 / (n : ℝ) at hbound_k
        linarith
      · have hlam_eq : lam k = (n : ℝ) / B := min_eq_right hmin
        have hterm1 : (K + Real.log (2 / δk k)) / lam k ≤ 2 * B * A / (n : ℝ) := by
          calc (K + Real.log (2 / δk k)) / lam k
              ≤ (2 * A) / ((n : ℝ) / B) := by
                rw [hlam_eq]
                exact div_le_div_of_nonneg_right hlog_bd (div_pos hn_pos hB).le
            _ = 2 * B * A / (n : ℝ) := by field_simp
        have hterm2 : lam k * M2 / (n : ℝ) ≤ 2 * Real.sqrt (M2 * A / (n : ℝ)) := by
          calc lam k * M2 / (n : ℝ)
              = ((n : ℝ) / B) * M2 / (n : ℝ) := by rw [hlam_eq]
            _ ≤ ((2 : ℝ) ^ k * lam₀) * M2 / (n : ℝ) := by gcongr
            _ ≤ (r * lam₀) * M2 / (n : ℝ) := by gcongr
            _ = 2 * (Real.sqrt ((n : ℝ) * A / M2) * M2 / (n : ℝ)) := by rw [hrlam₀]; ring
            _ = 2 * Real.sqrt (M2 * A / (n : ℝ)) := by rw [hprod_eq]
        have hsqrt_nn : 0 ≤ Real.sqrt (M2 * A / (n : ℝ)) := Real.sqrt_nonneg _
        change |∫ h, (∫ z, w z * L h z ∂P_X) ∂Q -
            ∫ h, empiricalExpectation x (fun z ↦ w z * L h z) ∂Q| ≤
          (K + Real.log (2 / δk k)) / lam k + lam k * M2 / (n : ℝ) at hbound_k
        linarith
    have hlog48 : Real.log (4 / δ) ≤ Real.log (8 / δ) :=
      Real.log_le_log (by positivity) (by gcongr; norm_num)
    have hA_le8 : A ≤ K + Real.log (8 / δ) := by dsimp [A, L₀]; linarith
    refine hbound_A.trans (add_le_add ?_ ?_)
    · gcongr
    · gcongr

/-- **Self-normalized importance-weighted PAC-Bayes inequality**: under the assumptions of
`pacBayes_importance_bernstein_sqrt` together with exact normalization `∫ z, w z ∂P_X = 1`, with
probability at least `1 - δ` under `Measure.pi (fun _ : Fin n ↦ P_X)`, simultaneously for all
probability measures `Q` on `ℋ` with `klDiv Q P ≠ ∞`,
`|∫ h, (∫ z, w z * L h z ∂P_X) ∂Q -
    ∫ h, (empiricalExpectation x (fun z ↦ w z * L h z) / empiricalExpectation x w) ∂Q| ≤
  6 * Real.sqrt (M2 * ((klDiv Q P).toReal + Real.log (16 / δ)) / n) +
    3 * B * ((klDiv Q P).toReal + Real.log (16 / δ)) / n`. -/
theorem pacBayes_selfNormalized_importance
    {ℋ α : Type*} [MeasurableSpace ℋ] [MeasurableSpace α]
    (P : Measure ℋ) {P_X : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure P_X]
    {w : α → ℝ} (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z) {B : ℝ} (hB : 0 < B)
    (hwB : ∀ z, w z ≤ B) {M2 : ℝ} (hM2_nn : 0 ≤ M2) (hM2 : ∫ z, w z ^ 2 ∂P_X ≤ M2)
    (hw1 : ∫ z, w z ∂P_X = 1)
    {L : ℋ → α → ℝ} (hL : Measurable (Function.uncurry L))
    (hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P_X).real E ∧
      ∀ x ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ∞ →
        |∫ h, (∫ z, w z * L h z ∂P_X) ∂Q -
            ∫ h, (empiricalExpectation x (fun z ↦ w z * L h z) /
              empiricalExpectation x w) ∂Q| ≤
          6 * Real.sqrt (M2 * ((klDiv Q P).toReal + Real.log (16 / δ)) / (n : ℝ)) +
            3 * B * ((klDiv Q P).toReal + Real.log (16 / δ)) / (n : ℝ) := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P_X
  have hδ2_pos : 0 < δ / 2 := half_pos hδ0
  have hδ2_le : δ / 2 ≤ 1 := by linarith
  obtain ⟨E₁, hE₁_meas, hE₁_prob, hE₁_bd⟩ :=
    pacBayes_importance_bernstein_sqrt P hw hw0 hB hwB hM2_nn hM2 hL hL_bdd hn hδ2_pos hδ2_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL4_pos : 0 < Real.log (4 / δ) := zero_lt_one.trans (one_lt_log_four_div hδ0 hδ1)
  have h_w_event : ∃ E₂ : Set (Fin n → α), MeasurableSet E₂ ∧
      1 - δ / 2 ≤ Pn.real E₂ ∧
      ∀ x ∈ E₂, |1 - empiricalExpectation x w| ≤
        2 * Real.sqrt (M2 * Real.log (4 / δ) / (n : ℝ)) + B * Real.log (4 / δ) / (n : ℝ) := by
    let L₁ : ℋ → α → ℝ := fun _ _ ↦ 1
    have hL₁_meas : Measurable (Function.uncurry L₁) := measurable_const
    have hL₁_bdd : ∀ h z, L₁ h z ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
    have hkl_self : klDiv P P ≠ ∞ := by simp
    have hpop_one : ∫ h, (∫ z, w z * L₁ h z ∂P_X) ∂P = 1 := by simp [L₁, hw1]
    have hemp_w : ∀ x : Fin n → α, ∫ h, empiricalExpectation x (fun z ↦ w z * L₁ h z) ∂P =
        empiricalExpectation x w := fun x ↦ by simp [L₁]
    rcases eq_or_lt_of_le hM2_nn with rfl | hM2_pos
    · obtain ⟨E₂, hE₂_meas, hE₂_prob, hE₂_bd⟩ :=
        pacBayes_importance_bernstein_fixed_temp P hw hw0 hB hwB hM2 hL₁_meas hL₁_bdd hn
          (div_pos hn_pos hB) le_rfl hδ2_pos
      refine ⟨E₂, hE₂_meas, hE₂_prob, fun x hx ↦ ?_⟩
      have hbd := hE₂_bd x hx P hkl_self
      rw [hpop_one, hemp_w x, klDiv_self, ENNReal.toReal_zero, zero_add] at hbd
      have h2div : 2 / (δ / 2) = 4 / δ := by ring
      rw [h2div] at hbd
      refine hbd.trans_eq ?_
      simp [div_eq_mul_inv]; ring
    · let lam_w : ℝ := min (Real.sqrt ((n : ℝ) * Real.log (4 / δ) / M2)) ((n : ℝ) / B)
      have hlam_w_pos : 0 < lam_w := lt_min (by positivity) (div_pos hn_pos hB)
      have hlam_w_le : lam_w ≤ (n : ℝ) / B := min_le_right _ _
      obtain ⟨E₂, hE₂_meas, hE₂_prob, hE₂_bd⟩ :=
        pacBayes_importance_bernstein_fixed_temp P hw hw0 hB hwB hM2 hL₁_meas hL₁_bdd hn
          hlam_w_pos hlam_w_le hδ2_pos
      refine ⟨E₂, hE₂_meas, hE₂_prob, fun x hx ↦ ?_⟩
      have hbd := hE₂_bd x hx P hkl_self
      rw [hpop_one, hemp_w x, klDiv_self, ENNReal.toReal_zero, zero_add] at hbd
      have h2div : 2 / (δ / 2) = 4 / δ := by ring
      rw [h2div] at hbd
      refine hbd.trans ?_
      have hprod_w := sqrt_mul_div_eq hn_pos hL4_pos.le hM2_pos
      rcases le_total (Real.sqrt ((n : ℝ) * Real.log (4 / δ) / M2)) ((n : ℝ) / B) with
        hmin | hmin
      · have hlam_eq : lam_w = Real.sqrt ((n : ℝ) * Real.log (4 / δ) / M2) := min_eq_left hmin
        rw [hlam_eq, div_sqrt_eq hn_pos hL4_pos hM2_pos, hprod_w]
        have hB_nn : 0 ≤ B * Real.log (4 / δ) / (n : ℝ) := by positivity
        linarith
      · have hlam_eq : lam_w = (n : ℝ) / B := min_eq_right hmin
        rw [hlam_eq]
        have h1 : Real.log (4 / δ) / ((n : ℝ) / B) = B * Real.log (4 / δ) / (n : ℝ) := by
          field_simp
        have h2 : ((n : ℝ) / B) * M2 / (n : ℝ) ≤
            Real.sqrt (M2 * Real.log (4 / δ) / (n : ℝ)) := by
          calc ((n : ℝ) / B) * M2 / (n : ℝ)
              ≤ Real.sqrt ((n : ℝ) * Real.log (4 / δ) / M2) * M2 / (n : ℝ) := by gcongr
            _ = Real.sqrt (M2 * Real.log (4 / δ) / (n : ℝ)) := hprod_w
        have hsqrt_nn : 0 ≤ Real.sqrt (M2 * Real.log (4 / δ) / (n : ℝ)) := Real.sqrt_nonneg _
        linarith
  obtain ⟨E₂, hE₂_meas, hE₂_prob, hE₂_bd⟩ := h_w_event
  refine ⟨E₁ ∩ E₂, hE₁_meas.inter hE₂_meas, ?_, ?_⟩
  · have hsum : δ / 2 + δ / 2 = δ := add_halves δ
    exact hsum ▸ one_sub_le_measureReal_inter hE₁_meas hE₂_meas hE₁_prob hE₂_prob
  · rintro x ⟨hx₁, hx₂⟩ Q _ hkl
    let K : ℋ → α → ℝ := fun h z ↦ w z * L h z
    have hK_meas : Measurable (Function.uncurry K) := (hw.comp measurable_snd).mul hL
    have hK_bdd : ∀ h z, K h z ∈ Set.Icc 0 B := fun h z ↦
      ⟨mul_nonneg (hw0 z) (hL_bdd h z).1,
        calc w z * L h z ≤ w z * 1 := mul_le_mul_of_nonneg_left (hL_bdd h z).2 (hw0 z)
          _ = w z := mul_one _
          _ ≤ B := hwB z⟩
    have hemp_mem : ∀ h, empiricalExpectation x (K h) ∈ Set.Icc 0 B := fun h ↦
      empiricalExpectation_mem_Icc hn x (hK_bdd h)
    have hemp_le_w : ∀ h, empiricalExpectation x (K h) ≤ empiricalExpectation x w := fun h ↦
      empiricalExpectation_mono fun i ↦
        calc w (x i) * L h (x i) ≤ w (x i) * 1 :=
              mul_le_mul_of_nonneg_left (hL_bdd h (x i)).2 (hw0 (x i))
          _ = w (x i) := mul_one _
    obtain ⟨h₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure P
    have hw_emp_nn : 0 ≤ empiricalExpectation x w :=
      (hemp_mem h₀).1.trans (hemp_le_w h₀)
    have hpt_diff : ∀ h, |empiricalExpectation x (K h) -
        empiricalExpectation x (K h) / empiricalExpectation x w| ≤
        |1 - empiricalExpectation x w| := fun h ↦ by
      set num := empiricalExpectation x (K h)
      set den := empiricalExpectation x w
      have hnum0 : 0 ≤ num := (hemp_mem h).1
      have hnum_den : num ≤ den := hemp_le_w h
      rcases eq_or_lt_of_le hw_emp_nn with hden0 | hden_pos
      · have hden0' : den = 0 := hden0.symm
        have hnum0' : num = 0 := le_antisymm (hnum_den.trans hden0'.le) hnum0
        rw [hnum0', hden0']
        norm_num
      · have hratio_nn : 0 ≤ num / den := div_nonneg hnum0 hden_pos.le
        have hratio_le : num / den ≤ 1 := (div_le_one hden_pos).mpr hnum_den
        have hratio_abs : |num / den| ≤ 1 := by rwa [abs_of_nonneg hratio_nn]
        have hid_sub : num - num / den = (num / den) * (den - 1) := by
          field_simp [hden_pos.ne']
        rw [hid_sub, abs_mul, abs_sub_comm den 1]
        exact mul_le_of_le_one_left (abs_nonneg _) hratio_abs
    have hemp_int : Integrable (fun h ↦ empiricalExpectation x (K h)) Q :=
      Integrable.of_bound (measurable_empiricalExpectation_kernel hK_meas x).aestronglyMeasurable B
        (ae_of_all _ fun h ↦ by
          rw [Real.norm_of_nonneg (hemp_mem h).1]
          exact (hemp_mem h).2)
    have hsn_int : Integrable (fun h ↦ empiricalExpectation x (K h) / empiricalExpectation x w) Q :=
      Integrable.of_bound
        ((measurable_empiricalExpectation_kernel hK_meas x).div_const _).aestronglyMeasurable 1
        (ae_of_all _ fun h ↦ by
          rw [Real.norm_eq_abs, abs_le]
          rcases eq_or_lt_of_le hw_emp_nn with hden0 | hden_pos
          · rw [← hden0, div_zero]
            norm_num
          · exact ⟨by linarith [div_nonneg (hemp_mem h).1 hden_pos.le],
              (div_le_one hden_pos).mpr (hemp_le_w h)⟩)
    have hsn_diff : |∫ h, empiricalExpectation x (fun z ↦ w z * L h z) ∂Q -
        ∫ h, (empiricalExpectation x (fun z ↦ w z * L h z) / empiricalExpectation x w) ∂Q| ≤
        |1 - empiricalExpectation x w| := by
      change |∫ h, empiricalExpectation x (K h) ∂Q -
          ∫ h, (empiricalExpectation x (K h) / empiricalExpectation x w) ∂Q| ≤
        |1 - empiricalExpectation x w|
      rw [← integral_sub hemp_int hsn_int]
      calc |∫ h, (empiricalExpectation x (K h) -
              empiricalExpectation x (K h) / empiricalExpectation x w) ∂Q|
          ≤ ∫ h, |empiricalExpectation x (K h) -
              empiricalExpectation x (K h) / empiricalExpectation x w| ∂Q :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℋ, |1 - empiricalExpectation x w| ∂Q :=
            integral_mono (hemp_int.sub hsn_int).abs (integrable_const _) hpt_diff
        _ = |1 - empiricalExpectation x w| := by simp
    have hbd1 := hE₁_bd x hx₁ Q hkl
    have hbd2 := hE₂_bd x hx₂
    have h8div : 8 / (δ / 2) = 16 / δ := by ring
    rw [h8div] at hbd1
    have hkl_nn : 0 ≤ (klDiv Q P).toReal := ENNReal.toReal_nonneg
    have hlog4_le_16 : Real.log (4 / δ) ≤ (klDiv Q P).toReal + Real.log (16 / δ) := by
      have hlog_le : Real.log (4 / δ) ≤ Real.log (16 / δ) :=
        Real.log_le_log (by positivity) (by gcongr; norm_num)
      linarith
    have hbd2' : |1 - empiricalExpectation x w| ≤
        2 * Real.sqrt (M2 * ((klDiv Q P).toReal + Real.log (16 / δ)) / (n : ℝ)) +
          B * ((klDiv Q P).toReal + Real.log (16 / δ)) / (n : ℝ) := by
      refine hbd2.trans (add_le_add ?_ ?_)
      · gcongr
      · gcongr
    calc |∫ h, (∫ z, w z * L h z ∂P_X) ∂Q -
            ∫ h, (empiricalExpectation x (fun z ↦ w z * L h z) / empiricalExpectation x w) ∂Q|
        ≤ |∫ h, (∫ z, w z * L h z ∂P_X) ∂Q -
              ∫ h, empiricalExpectation x (fun z ↦ w z * L h z) ∂Q| +
            |∫ h, empiricalExpectation x (fun z ↦ w z * L h z) ∂Q -
              ∫ h, (empiricalExpectation x (fun z ↦ w z * L h z) / empiricalExpectation x w) ∂Q| :=
          abs_sub_le _ _ _
      _ ≤ (4 * Real.sqrt (M2 * ((klDiv Q P).toReal + Real.log (16 / δ)) / (n : ℝ)) +
            2 * B * ((klDiv Q P).toReal + Real.log (16 / δ)) / (n : ℝ)) +
            (2 * Real.sqrt (M2 * ((klDiv Q P).toReal + Real.log (16 / δ)) / (n : ℝ)) +
            B * ((klDiv Q P).toReal + Real.log (16 / δ)) / (n : ℝ)) :=
          add_le_add hbd1 (hsn_diff.trans hbd2')
      _ = 6 * Real.sqrt (M2 * ((klDiv Q P).toReal + Real.log (16 / δ)) / (n : ℝ)) +
            3 * B * ((klDiv Q P).toReal + Real.log (16 / δ)) / (n : ℝ) := by ring

end ImportanceBernstein

/-! ### 5. Non-Vacuity Witness on a Two-Point Space -/

section Witness

private lemma isProbabilityMeasure_twoPoint_bool {p q : ℝ≥0} (hpq : p + q = 1) :
    IsProbabilityMeasure (p • Measure.dirac true + q • Measure.dirac false) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, hpq, ENNReal.coe_one]

private lemma integral_bool_twoPoint {μ : Measure Bool} [IsFiniteMeasure μ] (f : Bool → ℝ) :
    ∫ b, f b ∂μ = μ.real {true} * f true + μ.real {false} * f false := by
  rw [integral_fintype (f := f) (μ := μ) Integrable.of_finite, Fintype.sum_bool]
  simp [smul_eq_mul]

/-- **Non-vacuity witness**: on the two-point space `Bool`, there exist non-uniform probability
measures `P ≠ Q` and data law `P_X`, a bounded measurable loss `L : Bool → Bool → [0, 1]`, and
normalized bounded importance weights `w : Bool → [0, 2]` with `∫ w dP_X = 1` and
`∫ w^2 dP_X ≤ 4 / 3` such that `klDiv Q P ≠ ∞`, `0 < (klDiv Q P).toReal`, the population risk
`∫ h, (∫ z, L h z ∂P_X) ∂Q` is strictly positive, and there is a nonempty high-probability event
`E` on `Fin 4 → Bool` where both the Hoeffding–McAllester and self-normalized importance-weighted
PAC-Bayes bounds hold simultaneously. -/
theorem exists_pacBayes_nontrivial_witness :
    ∃ (P Q P_X : Measure Bool) (L : Bool → Bool → ℝ) (w : Bool → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsProbabilityMeasure P_X ∧
      P ≠ Q ∧ P {true} ≠ P {false} ∧
      klDiv Q P ≠ ∞ ∧ 0 < (klDiv Q P).toReal ∧
      Measurable (Function.uncurry L) ∧ (∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1) ∧
      Measurable w ∧ (∀ z, 0 ≤ w z) ∧ (∀ z, w z ≤ 2) ∧
      (∫ z, w z ∂P_X = 1) ∧ (∫ z, w z ^ 2 ∂P_X ≤ 4 / 3) ∧
      (0 < ∫ h, (∫ z, L h z ∂P_X) ∂Q) ∧
      (∃ E : Set (Fin 4 → Bool), MeasurableSet E ∧
        1 / 2 ≤ (Measure.pi fun _ : Fin 4 ↦ P_X).real E ∧
        E.Nonempty ∧
        ∀ x ∈ E,
          |∫ h, (∫ z, L h z ∂P_X) ∂Q - ∫ h, empiricalExpectation x (L h) ∂Q| ≤
            2 * 1 * Real.sqrt (((klDiv Q P).toReal + Real.log (4 / (1 / 4))) / (2 * 4)) ∧
          |∫ h, (∫ z, w z * L h z ∂P_X) ∂Q -
              ∫ h, (empiricalExpectation x (fun z ↦ w z * L h z) /
                empiricalExpectation x w) ∂Q| ≤
            6 * Real.sqrt ((4 / 3) * ((klDiv Q P).toReal + Real.log (16 / (1 / 4))) / 4) +
              3 * 2 * ((klDiv Q P).toReal + Real.log (16 / (1 / 4))) / 4) := by
  let P : Measure Bool := (1 / 3 : ℝ≥0) • Measure.dirac true + (2 / 3 : ℝ≥0) • Measure.dirac false
  let Q : Measure Bool := (2 / 3 : ℝ≥0) • Measure.dirac true + (1 / 3 : ℝ≥0) • Measure.dirac false
  let P_X : Measure Bool := (1 / 4 : ℝ≥0) • Measure.dirac true + (3 / 4 : ℝ≥0) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_twoPoint_bool (by norm_num)
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_twoPoint_bool (by norm_num)
  have hPX_prob : IsProbabilityMeasure P_X := isProbabilityMeasure_twoPoint_bool (by norm_num)
  have hP_nonunif : P {true} ≠ P {false} := by
    intro h
    have h' := congr_arg ENNReal.toReal h
    simp [P] at h'
    norm_num at h'
  have hPQ_ne : P ≠ Q := by
    intro heq
    have h1 := congr_arg (fun m : Measure Bool ↦ m.real {true}) heq
    simp [P, Q, Measure.real] at h1
    norm_num at h1
  have hP_pos : ∀ b : Bool, P {b} ≠ 0 := fun b ↦ by
    cases b <;> simp [P]
  have hkl_eq : klDiv Q P = ENNReal.ofReal
      ((∑ b : Bool, Q.real {b} * Real.log (Q.real {b} / P.real {b})) +
        P.real Set.univ - Q.real Set.univ) :=
    TauCeti.klDiv_eq_ofReal_sum_log_singleton hP_pos
  have hkl_ne_top : klDiv Q P ≠ ∞ := by
    rw [hkl_eq]
    exact ENNReal.ofReal_ne_top
  have hkl_pos : 0 < (klDiv Q P).toReal := by
    refine ENNReal.toReal_pos (fun h0 ↦ hPQ_ne ?_) hkl_ne_top
    exact (klDiv_eq_zero_iff.mp h0).symm
  let L : Bool → Bool → ℝ := fun h z ↦ if h == z then 0 else 1
  have hL_meas : Measurable (Function.uncurry L) := Measurable.of_discrete
  have hL_bdd : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1 := fun h z ↦ by
    cases h <;> cases z <;> simp [L]
  let w : Bool → ℝ := fun z ↦ if z then 2 else 2 / 3
  have hw_meas : Measurable w := Measurable.of_discrete
  have hw0 : ∀ z, 0 ≤ w z := fun z ↦ by cases z <;> simp [w]; norm_num
  have hw2 : ∀ z, w z ≤ 2 := fun z ↦ by cases z <;> simp [w]; norm_num
  have hPX_true : P_X.real {true} = 1 / 4 := by simp [P_X, Measure.real]
  have hPX_false : P_X.real {false} = 3 / 4 := by simp [P_X, Measure.real]
  have hQ_true : Q.real {true} = 2 / 3 := by simp [Q, Measure.real]
  have hQ_false : Q.real {false} = 1 / 3 := by simp [Q, Measure.real]
  have hw_mean : ∫ z, w z ∂P_X = 1 := by
    rw [integral_bool_twoPoint, hPX_true, hPX_false]
    simp [w]; norm_num
  have hw_sq : ∫ z, w z ^ 2 ∂P_X ≤ 4 / 3 := by
    rw [integral_bool_twoPoint, hPX_true, hPX_false]
    simp [w]; norm_num
  have hrisk_pos : 0 < ∫ h, (∫ z, L h z ∂P_X) ∂Q := by
    rw [integral_bool_twoPoint, integral_bool_twoPoint, integral_bool_twoPoint,
      hQ_true, hQ_false, hPX_true, hPX_false]
    simp [L]; norm_num
  obtain ⟨E₁, hE₁_meas, hE₁_prob, hE₁_bd⟩ :=
    pacBayes_hoeffding_abs_sqrt P P_X (n := 4) (by norm_num) hL_meas (a := 0) (b := 1)
      hL_bdd (δ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨E₂, hE₂_meas, hE₂_prob, hE₂_bd⟩ :=
    pacBayes_selfNormalized_importance P hw_meas hw0 (B := 2) (by norm_num) hw2
      (M2 := 4 / 3) (by norm_num) hw_sq hw_mean hL_meas hL_bdd (n := 4) (by norm_num)
      (δ := 1 / 4) (by norm_num) (by norm_num)
  let Pn : Measure (Fin 4 → Bool) := Measure.pi fun _ : Fin 4 ↦ P_X
  let E : Set (Fin 4 → Bool) := E₁ ∩ E₂
  have hE_meas : MeasurableSet E := hE₁_meas.inter hE₂_meas
  have hE_prob : 1 / 2 ≤ Pn.real E := by
    have hsum : (1 : ℝ) - (1 / 4 + 1 / 4) = 1 / 2 := by norm_num
    exact hsum ▸ one_sub_le_measureReal_inter hE₁_meas hE₂_meas hE₁_prob hE₂_prob
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hE_prob
    norm_num at hE_prob
  refine ⟨P, Q, P_X, L, w, hP_prob, hQ_prob, hPX_prob, hPQ_ne, hP_nonunif,
    hkl_ne_top, hkl_pos, hL_meas, hL_bdd, hw_meas, hw0, hw2, hw_mean, hw_sq, hrisk_pos,
    E, hE_meas, hE_prob, hE_ne, ?_⟩
  rintro x ⟨hx₁, hx₂⟩
  simpa using And.intro (hE₁_bd x hx₁ Q hkl_ne_top) (hE₂_bd x hx₂ Q hkl_ne_top)

end Witness

end ProbabilityTheory
