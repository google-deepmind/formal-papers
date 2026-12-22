module

public import PaperLib.Probability.Concentration.VectorBernstein
public import PaperLib.Probability.Martingale.Concentration

import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Dimension-Free Hilbert-Space Vector Freedman and Non-Uniform Vector Bernstein Inequalities

This module develops three tools in infinite-dimensional probability and martingale concentration:
(1) `StandardBorelSpace`-free conditional expectation evaluation under independence on Banach
spaces; (2) non-uniform-variance vector Bernstein MGF and strict `1 - δ` tail bounds in separable
Hilbert spaces (Mirzaei et al., 2025, Theorem 5); and (3) Pinelis's (1994) dimension-free
Hilbert-space vector Freedman `cosh` supermartingale, tail/quantile bounds, and sharpness.

## Main declarations

* `ProbabilityTheory.condExp_comp_prod_ae_eq_integral_map`
* `ProbabilityTheory.iIndepFun.mgf_norm_sum_sub_sqrt_sum_le`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_gt_sqrt_sum_mul_add_lt`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_le_sqrt_mul_add_ge_sub`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_fin_sum_le_sqrt_mul_add_ge_sub`
* `MeasureTheory.pinelisGrad`, `MeasureTheory.cosh_mul_norm_add_le`, `MeasureTheory.pinelisQuadVar`,
  `MeasureTheory.pinelisFreedmanProcess`, `MeasureTheory.supermartingale_pinelisFreedmanProcess`
* `MeasureTheory.measureReal_exists_norm_sum_hilbert_ge_and_quadVar_le`,
  `MeasureTheory.measureReal_exists_le_norm_sum_hilbert_ge_and_quadVar_le`,
  `MeasureTheory.measureReal_exists_le_norm_sum_hilbert_gt_quantile_le_exp_neg`,
  `MeasureTheory.measureReal_norm_sum_hilbert_gt_quantile_le_exp_neg`,
  `MeasureTheory.measureReal_norm_sum_hilbert_le_two_mul_ge_one_sub_exp`,
  `MeasureTheory.exists_nontrivial_hilbert_freedman`,
  `MeasureTheory.not_exists_const_hilbert_freedman_all_eta_pos`

## References

* Taha El Bakkali, El Mahdi Chayti, Qiuyi Zhang, Imane Rahali, Omar Saadi, *Stochastic
  Zeroth-Order Optimization Under Heavy-Tailed Noise*, arXiv:2605.17394 (2026) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### 1. Conditional Expectation Evaluation Under Independence -/

namespace ProbabilityTheory

/-- **Conditional expectation of a bounded product observable under independence.**
On a probability space `(Ω, m0, μ)` with `m ≤ m0`, if `X : Ω → α` is `m`-measurable, `Y : Ω → β` is
`m0`-measurable with `σ(Y)` independent of `m`, and `φ : α × β → F` is strongly measurable and
bounded into a real Banach space `F`, then
`μ[fun ω ↦ φ (X ω, Y ω) | m] =ᵐ[μ] fun ω ↦ ∫ y, φ (X ω, y) ∂(μ.map Y)`. -/
theorem condExp_comp_prod_ae_eq_integral_map
    {Ω α β F : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {X : Ω → α} {Y : Ω → β} {φ : α × β → F} (hX : Measurable[m] X) (hY : Measurable Y)
    (hindep : Indep (MeasurableSpace.comap Y inferInstance) m μ)
    (hφ_meas : StronglyMeasurable φ) (hφ_bdd : ∃ C, ∀ p, ‖φ p‖ ≤ C) :
    μ[fun ω ↦ φ (X ω, Y ω) | m] =ᵐ[μ] fun ω ↦ ∫ y, φ (X ω, y) ∂(μ.map Y) := by
  obtain ⟨C, hC⟩ := hφ_bdd
  have hY_prob : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  let g : α → F := fun x ↦ ∫ y, φ (x, y) ∂(μ.map Y)
  have hg_meas : StronglyMeasurable g := hφ_meas.integral_prod_right'
  have hgX_meas : StronglyMeasurable[m] (fun ω ↦ g (X ω)) := hg_meas.comp_measurable hX
  have hg_bdd (x : α) : ‖g x‖ ≤ C := by
    have hφx_int : Integrable (fun y ↦ φ (x, y)) (μ.map Y) := Integrable.of_bound
      (hφ_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (ae_of_all _ fun y ↦ hC (x, y))
    exact (norm_integral_le_integral_norm _).trans ((integral_mono hφx_int.norm (integrable_const C)
      fun y ↦ hC (x, y)).trans_eq (by simp [probReal_univ]))
  have hX_m0 : Measurable X := hX.mono hm le_rfl
  have hf_int : Integrable (fun ω ↦ φ (X ω, Y ω)) μ := Integrable.of_bound
    (hφ_meas.comp_measurable (hX_m0.prodMk hY)).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ hC (X ω, Y ω))
  have hgX_int : Integrable (fun ω ↦ g (X ω)) μ := Integrable.of_bound
    (hgX_meas.mono hm).aestronglyMeasurable C (ae_of_all _ fun ω ↦ hg_bdd (X ω))
  symm; refine ae_eq_condExp_of_forall_setIntegral_eq hm hf_int (fun _ _ _ ↦ hgX_int.integrableOn)
    (fun s hs _ ↦ ?_) hgX_meas.aestronglyMeasurable
  let Z : Ω → ℝ × α := fun ω ↦ (s.indicator (fun _ ↦ (1 : ℝ)) ω, X ω)
  have hZ_m : Measurable[m] Z :=
    ((measurable_const : Measurable[m] fun _ : Ω ↦ (1 : ℝ)).indicator hs).prodMk hX
  have hZ_m0 : Measurable Z := hZ_m.mono hm le_rfl
  have hZY : IndepFun Z Y μ := indep_of_indep_of_le_left hindep.symm hZ_m.comap_le
  have hZ_prob : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_m0.aemeasurable).mpr inferInstance
  let τ : ℝ → ℝ := fun r ↦ max 0 (min 1 r)
  have hτ_cont : Continuous τ := continuous_const.max (continuous_const.min continuous_id)
  have hτ_ind (ω : Ω) : τ (s.indicator (fun _ ↦ (1 : ℝ)) ω) = s.indicator (fun _ ↦ (1 : ℝ)) ω := by
    by_cases hω : ω ∈ s <;> simp [τ, hω]
  let Ψ : (ℝ × α) × β → F := fun q ↦ τ q.1.1 • φ (q.1.2, q.2)
  have hΨ_meas : StronglyMeasurable Ψ :=
    (hτ_cont.comp_stronglyMeasurable (measurable_fst.comp measurable_fst).stronglyMeasurable).smul
      (hφ_meas.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hΨ_int : Integrable Ψ ((μ.map Z).prod (μ.map Y)) :=
    Integrable.of_bound hΨ_meas.aestronglyMeasurable C <| ae_of_all _ fun q ↦ by
      rw [norm_smul, Real.norm_of_nonneg (le_max_left 0 _)]
      exact (mul_le_mul (max_le zero_le_one (min_le_left 1 _)) (hC _) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul C)
  have hτg_meas : StronglyMeasurable (fun z : ℝ × α ↦ τ z.1 • g z.2) :=
    (hτ_cont.comp_stronglyMeasurable measurable_fst.stronglyMeasurable).smul
      (hg_meas.comp_measurable measurable_snd)
  calc ∫ ω in s, g (X ω) ∂μ
      = ∫ ω, s.indicator (fun ω' ↦ g (X ω')) ω ∂μ := (integral_indicator (hm s hs)).symm
    _ = ∫ ω, τ (Z ω).1 • g (Z ω).2 ∂μ := integral_congr_ae (ae_of_all _ fun ω ↦ by
          simp only [Z, hτ_ind]; by_cases hω : ω ∈ s <;> simp [hω])
    _ = ∫ z, τ z.1 • g z.2 ∂(μ.map Z) :=
          (integral_map hZ_m0.aemeasurable hτg_meas.aestronglyMeasurable).symm
    _ = ∫ z, (∫ y, Ψ (z, y) ∂(μ.map Y)) ∂(μ.map Z) := by simp_rw [Ψ, integral_smul]; rfl
    _ = ∫ q, Ψ q ∂((μ.map Z).prod (μ.map Y)) := (integral_prod Ψ hΨ_int).symm
    _ = ∫ q, Ψ q ∂(μ.map (fun ω ↦ (Z ω, Y ω))) := by
          rw [hZY.map_prod_eq_prod_map_map hZ_m0.aemeasurable hY.aemeasurable]
    _ = ∫ ω, Ψ (Z ω, Y ω) ∂μ :=
          integral_map (hZ_m0.prodMk hY).aemeasurable hΨ_meas.aestronglyMeasurable
    _ = ∫ ω, s.indicator (fun ω' ↦ φ (X ω', Y ω')) ω ∂μ := integral_congr_ae (ae_of_all _ fun ω ↦ by
          simp only [Ψ, Z, hτ_ind]; by_cases hω : ω ∈ s <;> simp [hω])
    _ = ∫ ω in s, φ (X ω, Y ω) ∂μ := integral_indicator (hm s hs)

/-! ### 2. Non-Uniform-Variance Vector Bernstein in Separable Hilbert Spaces -/

section NonUniformNormHelpers
variable {Ω ι H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup H]

private lemma ae_forall_eq_zero_of_sum_integral_sq_eq_zero {X : ι → Ω → H} {s : Finset ι} {c : ℝ}
    (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) P) (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ c)
    [IsFiniteMeasure P] (hsum : ∑ i ∈ s, ∫ ω', ‖X i ω'‖ ^ 2 ∂P = 0) :
    ∀ᵐ ω ∂P, ∀ i ∈ s, X i ω = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)] at hsum
  refine (ae_ball_iff s.countable_toSet).mpr fun i hi ↦ ?_
  have hsq_int : Integrable (fun ω' ↦ ‖X i ω'‖ ^ 2) P :=
    Integrable.of_bound ((h_meas i hi).norm.pow 2) (c ^ 2) (by
      filter_upwards [h_bound i hi] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int).mp (hsum i hi)] with ω hω
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)

private lemma ae_norm_sum_le_of_nonneg {X : ι → Ω → H} {s : Finset ι} {c : ℝ}
    (hc : 0 ≤ c) (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ c) :
    ∀ᵐ ω ∂P, ‖∑ i ∈ s, X i ω‖ ≤ |(#s : ℝ) * c| := by
  classical
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hc)]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    filter_upwards [h_bound a (mem_insert_self a t),
      ih fun i hi ↦ h_bound i (mem_insert_of_mem hi)] with ω h1 h2
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    linarith [norm_add_le (X a ω) (∑ i ∈ t, X i ω)]

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private lemma integrable_exp_mul_norm_sum_sub [IsFiniteMeasure P]
    {X : ι → Ω → H} (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {c : ℝ}
    (hc : 0 ≤ c) (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ c) (m l : ℝ) :
    Integrable (fun ω ↦ Real.exp (l * (‖∑ i ∈ s, X i ω‖ - m))) P := by
  have hS_meas : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
    (s.aemeasurable_sum fun i _ ↦ h_meas i).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ Finset.sum_apply ω s X)
  refine Integrable.of_bound ((Real.continuous_exp.comp
    (continuous_const.mul (continuous_norm.sub continuous_const))).comp_aestronglyMeasurable
    hS_meas) (Real.exp (|l| * (|(#s : ℝ) * c| + |m|))) ?_
  filter_upwards [ae_norm_sum_le_of_nonneg hc h_bound] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have h1 : |‖∑ i ∈ s, X i ω‖ - m| ≤ |(#s : ℝ) * c| + |m| := by
    linarith [abs_sub (‖∑ i ∈ s, X i ω‖) m, abs_of_nonneg (norm_nonneg (∑ i ∈ s, X i ω)), hω]
  exact (le_abs_self _).trans ((abs_mul l _).trans_le (mul_le_mul_of_nonneg_left h1 (abs_nonneg l)))

variable [NormedSpace ℝ H] [CompleteSpace H]

private lemma integral_exp_mul_comp_sum_le_nonuniform {X : ι → Ω → H}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {c l : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hc : 0 ≤ c) (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ c)
    {F : H → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_lip : ∀ x y, |F x - F y| ≤ ‖x - y‖)
    (hl₀ : 0 ≤ l) (hl₁ : l * c < 3) :
    ∫ ω, Real.exp (l * F (∑ i ∈ s, X i ω)) ∂P ≤ Real.exp (l * (∫ ω, F (∑ i ∈ s, X i ω) ∂P) +
      (∑ i ∈ s, ∫ ω', ‖X i ω'‖ ^ 2 ∂P) * l ^ 2 / (2 * (1 - l * c / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | insert a t ha ih =>
    let W : Ω → H := ∑ i ∈ t, X i
    have hW_eq (ω : Ω) : W ω = ∑ i ∈ t, X i ω := Finset.sum_apply ω t X
    have hW_bound : ∀ᵐ ω ∂P, ‖W ω‖ ≤ |(#t : ℝ) * c| := by
      simpa [hW_eq] using ae_norm_sum_le_of_nonneg hc fun i hi ↦ h_bound i (mem_insert_of_mem hi)
    have hσa_sq : (Real.sqrt (∫ ω', ‖X a ω'‖ ^ 2 ∂P)) ^ 2 = ∫ ω', ‖X a ω'‖ ^ 2 ∂P :=
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    have h_step_t (u : H) : ∫ ω, Real.exp (l * F (u + W ω)) ∂P ≤
        Real.exp (l * (∫ ω, F (u + W ω) ∂P) +
          (∑ i ∈ t, ∫ ω', ‖X i ω'‖ ^ 2 ∂P) * l ^ 2 / (2 * (1 - l * c / 3))) := by
      simpa [hW_eq] using ih (fun i hi ↦ h_mean i (mem_insert_of_mem hi))
        (fun i hi ↦ h_bound i (mem_insert_of_mem hi))
        (hF_conv.comp_affineMap (AffineMap.const ℝ H u + AffineMap.id ℝ H))
        (fun v₁ v₂ ↦ by simpa [add_sub_add_left_eq_sub] using hF_lip (u + v₁) (u + v₂))
    simp_rw [Finset.sum_insert ha, ← hW_eq]
    refine (PaperLib.ProbabilityTheory.IndepFun.integral_exp_mul_add_le
      (h_indep.indepFun_finsetSum_of_notMem₀ h_meas ha).symm
      (h_meas a) (t.aemeasurable_sum fun i _ ↦ h_meas i) (h_mean a (mem_insert_self a t))
      (h_bound a (mem_insert_self a t)) hσa_sq.ge hW_bound hF_conv hF_lip hl₀ hl₁
      h_step_t).trans_eq ?_
    congr 1; rw [hσa_sq]; ring
end NonUniformNormHelpers

section NonUniformVectorBernstein
variable {Ω ι H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- **Centered-norm MGF bound with non-uniform summand variances in a separable Hilbert space.** -/
theorem iIndepFun.mgf_norm_sum_sub_sqrt_sum_le {X : ι → Ω → H}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {c l : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hc : 0 ≤ c)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ c) (hl₀ : 0 ≤ l) (hl₁ : l * c < 3) :
    ∫ ω, Real.exp (l * (‖∑ i ∈ s, X i ω‖ - Real.sqrt (∑ i ∈ s, ∫ ω', ‖X i ω'‖ ^ 2 ∂P))) ∂P ≤
      Real.exp ((∑ i ∈ s, ∫ ω', ‖X i ω'‖ ^ 2 ∂P) * l ^ 2 / (2 * (1 - l * c / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set V : ℝ := ∑ i ∈ s, ∫ ω', ‖X i ω'‖ ^ 2 ∂P
  set m : ℝ := ∫ ω', ‖∑ i ∈ s, X i ω'‖ ∂P
  have hm_le : m ≤ Real.sqrt V := by
    have h1 := PaperLib.ProbabilityTheory.integral_norm_sum_le_sqrt_integral_norm_sum_sq
      (fun i _ ↦ (h_meas i).aestronglyMeasurable) h_bound
    rwa [PaperLib.ProbabilityTheory.iIndepFun.integral_norm_sum_sq_eq
      h_indep h_meas h_mean h_bound] at h1
  have h_mgf_m : ∫ ω, Real.exp (l * (‖∑ i ∈ s, X i ω‖ - m)) ∂P ≤
      Real.exp (V * l ^ 2 / (2 * (1 - l * c / 3))) := by
    have h_step := integral_exp_mul_comp_sum_le_nonuniform h_indep h_meas h_mean hc h_bound
      convexOn_univ_norm abs_norm_sub_norm_le hl₀ hl₁
    rw [show (fun ω ↦ Real.exp (l * (‖∑ i ∈ s, X i ω‖ - m))) =
        fun ω ↦ Real.exp (-l * m) * Real.exp (l * ‖∑ i ∈ s, X i ω‖) by
      ext ω; rw [← Real.exp_add]; ring_nf, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h_step (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; dsimp [m, V]; ring)
  exact (integral_mono (integrable_exp_mul_norm_sum_sub h_meas hc h_bound (Real.sqrt V) l)
    (integrable_exp_mul_norm_sum_sub h_meas hc h_bound m l) fun _ ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hm_le _) hl₀)).trans h_mgf_m

/-- **Non-uniform-variance vector Bernstein inequality (Mirzaei et al., 2025, Theorem 5).** -/
theorem iIndepFun.measureReal_norm_sum_gt_sqrt_sum_mul_add_lt {X : ι → Ω → H}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {c δ : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hc : 0 ≤ c)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ c) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | Real.sqrt (∑ i ∈ s, ∫ ω', ‖X i ω'‖ ^ 2 ∂P) *
        (1 + Real.sqrt (2 * Real.log (1 / δ))) +
        4 * c / 3 * Real.log (1 / δ) < ‖∑ i ∈ s, X i ω‖} < δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨hδ₀, hδ₁⟩ := hδ
  set L : ℝ := Real.log (1 / δ); have hL_pos : 0 < L := Real.log_pos (one_lt_one_div hδ₀ hδ₁)
  set V : ℝ := ∑ i ∈ s, ∫ ω', ‖X i ω'‖ ^ 2 ∂P
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  set u : ℝ := Real.sqrt V * Real.sqrt (2 * L) + 4 * c / 3 * L
  set T : ℝ := Real.sqrt V * (1 + Real.sqrt (2 * L)) + 4 * c / 3 * L
  have hT_nonneg : 0 ≤ T := by positivity
  rcases eq_or_lt_of_le hV_nonneg with hV0 | hV_pos
  · have h_empty : {ω | T < ‖∑ i ∈ s, X i ω‖} ≤ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [ae_forall_eq_zero_of_sum_integral_sq_eq_zero
        (fun i _ ↦ (h_meas i).aestronglyMeasurable) h_bound hV0.symm] with ω hω hmem
      simp only [Finset.sum_eq_zero hω, norm_zero] at hmem; exact not_lt_of_ge hT_nonneg hmem
    exact ((ENNReal.toReal_mono (measure_ne_top P ∅) (measure_mono_ae h_empty)).trans_eq
      measureReal_empty).trans_lt hδ₀
  · have hc_pos : 0 < c := hc.lt_of_ne' fun hc0 ↦ hV_pos.ne' <| Finset.sum_eq_zero fun i hi ↦
      integral_eq_zero_of_ae <| by
        filter_upwards [h_bound i hi] with ω hω
        have h0 : ‖X i ω‖ = 0 := le_antisymm (hc0 ▸ hω) (norm_nonneg _)
        change ‖X i ω‖ ^ 2 = 0; rw [h0, zero_pow two_ne_zero]
    have hu_pos : 0 < u := by positivity
    set D : ℝ := V + c * u / 3; have hD_pos : 0 < D := by positivity
    set l : ℝ := u / D; have hl₀ : 0 ≤ l := div_nonneg hu_pos.le hD_pos.le
    have hl₁ : l * c < 3 := by rw [div_mul_eq_mul_div, div_lt_iff₀ hD_pos]; dsimp [D]; linarith
    set Y : Ω → ℝ := fun ω ↦ ‖∑ i ∈ s, X i ω‖ - Real.sqrt V
    have h_mgf : mgf Y P l ≤ Real.exp (V * l ^ 2 / (2 * (1 - l * c / 3))) := by
      simpa [mgf, Y, V] using h_indep.mgf_norm_sum_sub_sqrt_sum_le h_meas h_mean hc h_bound hl₀ hl₁
    have h_tail_le : P.real {ω | T < ‖∑ i ∈ s, X i ω‖} ≤ Real.exp (-(u ^ 2) / (2 * D)) := by
      calc P.real {ω | T < ‖∑ i ∈ s, X i ω‖}
          ≤ P.real {ω | u ≤ Y ω} := measureReal_mono fun _ (hω : T < _) ↦ by
            simp only [Set.mem_ofPred_eq, T, u, Y] at hω ⊢; linarith
        _ ≤ Real.exp (-l * u) * mgf Y P l := measure_ge_le_exp_mul_mgf u hl₀
            (integrable_exp_mul_norm_sum_sub h_meas hc h_bound (Real.sqrt V) l)
        _ ≤ Real.exp (-l * u) * Real.exp (V * l ^ 2 / (2 * (1 - l * c / 3))) :=
            mul_le_mul_of_nonneg_left h_mgf (Real.exp_pos _).le
        _ = Real.exp (-(u ^ 2) / (2 * D)) := by
            rw [← Real.exp_add]; congr 1
            have h1 : 1 - l * c / 3 = V / D := by dsimp [l, D]; field_simp; ring
            rw [h1]; dsimp [l]; field_simp; ring
    have h_quad_gt : L < u ^ 2 / (2 * D) := by
      set s₀ : ℝ := Real.sqrt V * Real.sqrt (2 * L)
      have hs₀_pos : 0 < s₀ :=
        mul_pos (Real.sqrt_pos.mpr hV_pos) (Real.sqrt_pos.mpr (by positivity))
      have hs₀_sq : s₀ ^ 2 = 2 * V * L := by
        dsimp [s₀]; rw [mul_pow, Real.sq_sqrt hV_pos.le, Real.sq_sqrt (by positivity)]; ring
      rw [lt_div_iff₀ (by positivity : 0 < 2 * D)]
      have h_ident : u ^ 2 - L * (2 * D) = 2 * c * L * s₀ + 8 / 9 * (c * L) ^ 2 := by
        have hu_eq : u = s₀ + 4 * c / 3 * L := rfl
        rw [hu_eq]; dsimp [D]; rw [hu_eq]; linear_combination hs₀_sq
      linarith [show 0 < 2 * c * L * s₀ + 8 / 9 * (c * L) ^ 2 by positivity]
    have hexpL : Real.exp (-L) = δ := by
      dsimp [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ₀]
    refine h_tail_le.trans_lt ?_; rw [← hexpL, neg_div]
    exact Real.exp_lt_exp.mpr (neg_lt_neg h_quad_gt)

/-- **Variance-proxy high-probability corollary of the non-uniform vector Bernstein inequality.** -/
theorem iIndepFun.measureReal_norm_sum_le_sqrt_mul_add_ge_sub {X : ι → Ω → H}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P) {s : Finset ι} {c V δ : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hc : 0 ≤ c)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ c) (hV : ∑ i ∈ s, ∫ ω', ‖X i ω'‖ ^ 2 ∂P ≤ V)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ P.real {ω | ‖∑ i ∈ s, X i ω‖ ≤
      Real.sqrt V * (1 + Real.sqrt (2 * Real.log (1 / δ))) + 4 * c / 3 * Real.log (1 / δ)} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set L : ℝ := Real.log (1 / δ)
  set T : ℝ := Real.sqrt V * (1 + Real.sqrt (2 * L)) + 4 * c / 3 * L
  set Ts : ℝ := Real.sqrt (∑ i ∈ s, ∫ ω', ‖X i ω'‖ ^ 2 ∂P) * (1 + Real.sqrt (2 * L)) +
    4 * c / 3 * L
  have hTs_le : Ts ≤ T := by
    linarith [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hV)
      (by positivity : 0 ≤ 1 + Real.sqrt (2 * L))]
  have hS_aem : AEMeasurable (fun ω ↦ ‖∑ i ∈ s, X i ω‖) P :=
    ((s.aemeasurable_sum fun i _ ↦ h_meas i).congr
      (Eventually.of_forall fun ω ↦ Finset.sum_apply ω s X)).norm
  let E : Set Ω := {ω | ‖∑ i ∈ s, X i ω‖ ≤ T}
  have hE_null : NullMeasurableSet E P := hS_aem.nullMeasurable measurableSet_Iic
  have h_compl_lt : P.real Eᶜ < δ :=
    (measureReal_mono fun ω hω ↦ by
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
      exact hTs_le.trans_lt hω).trans_lt
      (h_indep.measureReal_norm_sum_gt_sqrt_sum_mul_add_lt h_meas h_mean hc h_bound hδ)
  rw [probReal_compl_eq_one_sub₀ hE_null] at h_compl_lt; linarith

/-- **`Fin M` specialization of `iIndepFun.measureReal_norm_sum_le_sqrt_mul_add_ge_sub`.** -/
theorem iIndepFun.measureReal_norm_fin_sum_le_sqrt_mul_add_ge_sub
    {M : ℕ} {X : Fin M → Ω → H} (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P)
    {c V δ : ℝ} (h_mean : ∀ i, ∫ ω, X i ω ∂P = 0) (hc : 0 ≤ c)
    (h_bound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ c) (hV : ∑ i : Fin M, ∫ ω', ‖X i ω'‖ ^ 2 ∂P ≤ V)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ P.real {ω | ‖∑ i : Fin M, X i ω‖ ≤
      Real.sqrt V * (1 + Real.sqrt (2 * Real.log (1 / δ))) + 4 * c / 3 * Real.log (1 / δ)} :=
  h_indep.measureReal_norm_sum_le_sqrt_mul_add_ge_sub h_meas (s := Finset.univ)
    (fun i _ ↦ h_mean i) hc (fun i _ ↦ h_bound i) hV hδ
end NonUniformVectorBernstein
end ProbabilityTheory

/-! ### 3. Pinelis's (1994) Dimension-Free Hilbert-Space Vector Freedman Inequality -/

namespace MeasureTheory
section PinelisDeterministicSmoothness

private lemma sinh_le_mul_cosh_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Real.sinh r ≤ r * Real.cosh r := by
  let g : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hderiv (t : ℝ) : HasDerivAt g (t * Real.sinh t) t := by
    simpa only [g, id_eq, one_mul, add_sub_cancel_left] using
      ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub (Real.hasDerivAt_sinh t)
  have h0 : g 0 ≤ g r := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).hasDerivWithinAt)
    (fun _ ht ↦ mul_nonneg (interior_subset ht) (Real.sinh_nonneg_iff.mpr (interior_subset ht)))
    (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hr hr
  simp only [g, zero_mul, Real.sinh_zero, sub_zero] at h0; linarith

private lemma cosh_add_le_exp_mul_cosh {A B : ℝ} (hB : 0 ≤ B) :
    Real.cosh (A + B) ≤ Real.exp B * Real.cosh A := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have hexpB : Real.exp (-B) ≤ Real.exp B := Real.exp_le_exp.mpr (by linarith)
  have hdiff : Real.exp B * ((Real.exp A + Real.exp (-A)) / 2) -
      (Real.exp (A + B) + Real.exp (-(A + B))) / 2 =
      Real.exp (-A) * (Real.exp B - Real.exp (-B)) / 2 := by
    rw [show -(A + B) = -A + -B by ring, Real.exp_add, Real.exp_add]; ring
  linarith [div_nonneg (mul_nonneg (Real.exp_pos (-A)).le (sub_nonneg.mpr hexpB)) zero_le_two]

private lemma cosh_monotone_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun _ _ ↦ Real.continuous_cosh.continuousAt.continuousWithinAt)
    (fun t _ ↦ (Real.hasDerivAt_cosh t).hasDerivWithinAt)
    (fun _ ht ↦ Real.sinh_nonneg_iff.mpr (interior_subset ht)) ha (ha.trans hab) hab

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pinelis's radial hyperbolic-cosine gradient `g_λ(x)` of `x ↦ cosh (λ * ‖x‖)` on `H`. -/
def pinelisGrad (lam : ℝ) (x : H) : H := (lam * Real.sinh (lam * ‖x‖) / ‖x‖) • x

/-- Definitional equation for `MeasureTheory.pinelisGrad`. -/
theorem pinelisGrad_def (lam : ℝ) (x : H) :
    pinelisGrad lam x = (lam * Real.sinh (lam * ‖x‖) / ‖x‖) • x := by rfl

/-- Piecewise characterization of `MeasureTheory.pinelisGrad`. -/
theorem pinelisGrad_eq_ite (lam : ℝ) (x : H) [Decidable (x = 0)] :
    pinelisGrad lam x = if x = 0 then 0 else (lam * Real.sinh (lam * ‖x‖) / ‖x‖) • x := by
  rw [pinelisGrad_def]; split_ifs with hx <;> simp [hx]

@[simp, grind =]
theorem pinelisGrad_zero (lam : ℝ) : pinelisGrad (H := H) lam 0 = 0 := by simp [pinelisGrad_def]

@[simp, grind =]
theorem pinelisGrad_zero_left (x : H) : pinelisGrad 0 x = 0 := by simp [pinelisGrad_def]

/-- Norm identity `‖pinelisGrad lam x‖ = |lam * Real.sinh (lam * ‖x‖)|`. -/
theorem norm_pinelisGrad (lam : ℝ) (x : H) :
    ‖pinelisGrad lam x‖ = |lam * Real.sinh (lam * ‖x‖)| := by
  rw [pinelisGrad_def]; by_cases hx : x = 0
  · simp [hx]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hnx, div_mul_cancel₀ _ hnx.ne']

/-- Continuity of `MeasureTheory.pinelisGrad lam` on any real inner product space `H`. -/
theorem continuous_pinelisGrad (lam : ℝ) : Continuous (pinelisGrad (H := H) lam) := by
  rw [continuous_iff_continuousAt]; intro x₀; by_cases hx₀ : x₀ = 0
  · subst hx₀; rw [ContinuousAt, pinelisGrad_zero, tendsto_iff_norm_sub_tendsto_zero]
    have hcont : Continuous (fun x : H ↦ |lam * Real.sinh (lam * ‖x‖)|) :=
      continuous_abs.comp (continuous_const.mul
        (Real.continuous_sinh.comp (continuous_const.mul continuous_norm)))
    have hlim := hcont.tendsto 0
    simp only [norm_zero, mul_zero, Real.sinh_zero, abs_zero] at hlim
    simpa only [sub_zero, norm_pinelisGrad] using hlim
  · have hnum : Continuous (fun x : H ↦ lam * Real.sinh (lam * ‖x‖)) :=
      continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_norm))
    exact ((hnum.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hx₀)).smul continuousAt_id).congr
      (Eventually.of_forall fun x ↦ (pinelisGrad_def lam x).symm)

private lemma cosh_mul_sqrt_add_sq_le {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) (x y : H) :
    Real.cosh (lam * Real.sqrt (‖x + y‖ ^ 2 + ε ^ 2)) ≤
      Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) +
        (lam * Real.sinh (lam * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) /
          Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) * ⟪x, y⟫_ℝ +
        Real.cosh (lam * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) *
          (Real.exp (lam * ‖y‖) - 1 - lam * ‖y‖) := by
  let a : ℝ := ‖x‖ ^ 2 + ε ^ 2; let b : ℝ := ⟪x, y⟫_ℝ; let c : ℝ := ‖y‖ ^ 2
  let q : ℝ → ℝ := fun s ↦ a + 2 * b * s + c * s ^ 2
  have hq_eq (s : ℝ) : q s = ‖x + s • y‖ ^ 2 + ε ^ 2 := by
    dsimp [q, a, b, c]
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hq_pos (s : ℝ) : 0 < q s := by rw [hq_eq]; positivity
  let u : ℝ → ℝ := fun s ↦ Real.sqrt (q s)
  have hu_pos (s : ℝ) : 0 < u s := Real.sqrt_pos.mpr (hq_pos s)
  let u' : ℝ → ℝ := fun s ↦ (b + c * s) / u s
  let u'' : ℝ → ℝ := fun s ↦ (c * u s - (b + c * s) * u' s) / (u s) ^ 2
  have hq_deriv (s : ℝ) : HasDerivAt q (2 * b + 2 * c * s) s :=
    (((hasDerivAt_const s a).fun_add ((hasDerivAt_id s).const_mul (2 * b))).fun_add
      (((hasDerivAt_id s).fun_pow 2).const_mul c)).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat]; ring)
  have hu_deriv (s : ℝ) : HasDerivAt u (u' s) s := by
    have hsimp : (2 * b + 2 * c * s) / (2 * u s) = u' s := by dsimp [u']; field_simp
    simpa only [u, hsimp] using (hq_deriv s).sqrt (hq_pos s).ne'
  have hu'_deriv (s : ℝ) : HasDerivAt u' (u'' s) s :=
    (by simpa using (hasDerivAt_const s b).fun_add ((hasDerivAt_id s).const_mul c) :
      HasDerivAt (fun t ↦ b + c * t) c s).fun_div (hu_deriv s) (hu_pos s).ne'
  have hu_ident (s : ℝ) : (u' s) ^ 2 + u s * u'' s = c := by
    have hne : u s ≠ 0 := (hu_pos s).ne'; dsimp [u'', u']; field_simp; ring
  have hu''_nonneg (s : ℝ) : 0 ≤ u'' s := by
    have hbcs : b + c * s = ⟪x + s • y, y⟫_ℝ := by
      dsimp [b, c]
      rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]; ring
    have hcs : (b + c * s) ^ 2 ≤ c * (u s) ^ 2 := by
      have h1 := abs_real_inner_le_norm (x + s • y) y
      have h2 : ⟪x + s • y, y⟫_ℝ ^ 2 ≤ ‖x + s • y‖ ^ 2 * ‖y‖ ^ 2 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)
      rw [hbcs, show (u s) ^ 2 = ‖x + s • y‖ ^ 2 + ε ^ 2 by
        dsimp [u]; rw [Real.sq_sqrt (hq_pos s).le, hq_eq]]
      dsimp [c]; nlinarith [sq_nonneg ε, sq_nonneg ‖y‖]
    have hne : u s ≠ 0 := (hu_pos s).ne'
    have hnum_eq : c * u s - (b + c * s) * u' s = (c * (u s) ^ 2 - (b + c * s) ^ 2) / u s := by
      dsimp [u']; field_simp
    dsimp [u'']; rw [hnum_eq]
    exact div_nonneg (div_nonneg (sub_nonneg.mpr hcs) (hu_pos s).le) (sq_nonneg _)
  have hu_le (s : ℝ) (hs : 0 ≤ s) : u s ≤ u 0 + s * ‖y‖ := by
    have htri : ‖x + s • y‖ ≤ ‖x‖ + s * ‖y‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hs])
    have hx_le : ‖x‖ ≤ u 0 := by
      dsimp [u, q, a]; simp only [mul_zero, add_zero, zero_pow two_ne_zero]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
    have hus2 : (u s) ^ 2 = ‖x + s • y‖ ^ 2 + ε ^ 2 := by
      dsimp [u]; rw [Real.sq_sqrt (hq_pos s).le, hq_eq]
    have hu02 : (u 0) ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := by
      dsimp [u, q, a]; rw [Real.sq_sqrt (hq_pos 0).le]; ring
    have hsq : (u s) ^ 2 ≤ (u 0 + s * ‖y‖) ^ 2 := by
      rw [hus2]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
        mul_le_mul_of_nonneg_left hx_le (by positivity : 0 ≤ 2 * s * ‖y‖)]
    exact (Real.sqrt_sq (hu_pos s).le).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  let h : ℝ → ℝ := fun s ↦ Real.cosh (lam * u s)
  let h' : ℝ → ℝ := fun s ↦ lam * Real.sinh (lam * u s) * u' s
  let h'' : ℝ → ℝ := fun s ↦
    lam ^ 2 * Real.cosh (lam * u s) * (u' s) ^ 2 + lam * Real.sinh (lam * u s) * u'' s
  have hh_deriv (s : ℝ) : HasDerivAt h (h' s) s := by
    convert ((hu_deriv s).const_mul lam).cosh using 1; dsimp [h']; ring
  have hh'_deriv (s : ℝ) : HasDerivAt h' (h'' s) s := by
    have hsinh : HasDerivAt (fun t ↦ lam * Real.sinh (lam * u t))
        (lam ^ 2 * Real.cosh (lam * u s) * u' s) s := by
      convert (((hu_deriv s).const_mul lam).sinh).const_mul lam using 1; ring
    simpa only [h', h'', mul_assoc, ← sq] using hsinh.fun_mul (hu'_deriv s)
  let r : ℝ := lam * ‖y‖; have hr_nonneg : 0 ≤ r := mul_nonneg hlam (norm_nonneg y)
  have hh''_le (s : ℝ) (hs : 0 ≤ s) :
      h'' s ≤ Real.cosh (lam * u 0) * (r ^ 2 * Real.exp (s * r)) := by
    have hmul := mul_le_mul_of_nonneg_right
      (sinh_le_mul_cosh_of_nonneg (mul_nonneg hlam (hu_pos s).le))
      (mul_nonneg hlam (hu''_nonneg s))
    have hstep1 : h'' s ≤ r ^ 2 * Real.cosh (lam * u s) := by
      have hsum : h'' s ≤ lam ^ 2 * Real.cosh (lam * u s) * ((u' s) ^ 2 + u s * u'' s) := by
        dsimp [h'']; nlinarith
      rw [hu_ident] at hsum; exact hsum.trans_eq (by dsimp [r, c]; ring)
    have hcosh_le : Real.cosh (lam * u s) ≤ Real.exp (s * r) * Real.cosh (lam * u 0) :=
      (cosh_monotone_nonneg (mul_nonneg hlam (hu_pos s).le)
        ((mul_le_mul_of_nonneg_left (hu_le s hs) hlam).trans_eq (by dsimp [r]; ring))).trans
        (cosh_add_le_exp_mul_cosh (mul_nonneg hs hr_nonneg))
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hcosh_le (sq_nonneg r)).trans_eq (by ring))
  have h1s_deriv (s : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
  let F : ℝ → ℝ := fun s ↦ h s + (1 - s) * h' s
  have hF_deriv (s : ℝ) : HasDerivAt F ((1 - s) * h'' s) s := by
    convert (hh_deriv s).fun_add ((h1s_deriv s).fun_mul (hh'_deriv s)) using 1; ring
  have hlin_cont : Continuous (fun s : ℝ ↦ b + c * s) := by fun_prop
  have hu_cont : Continuous u := Real.continuous_sqrt.comp (by dsimp [q]; fun_prop)
  have hu'_cont : Continuous u' := Continuous.div hlin_cont hu_cont fun s ↦ (hu_pos s).ne'
  have hh''_cont : Continuous h'' :=
    (((continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul hu_cont))).mul
      (hu'_cont.pow 2)).add
      ((continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul hu_cont))).mul
        (Continuous.div ((continuous_const.mul hu_cont).sub (hlin_cont.mul hu'_cont))
          (hu_cont.pow 2) fun s ↦ pow_ne_zero 2 (hu_pos s).ne')))
  have hF_ftc : ∫ s in (0 : ℝ)..1, (1 - s) * h'' s = h 1 - h 0 - h' 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
      (((continuous_const.sub continuous_id).mul hh''_cont).intervalIntegrable 0 1)]
    dsimp [F]; ring
  let G : ℝ → ℝ := fun s ↦ Real.exp (s * r) + (1 - s) * (r * Real.exp (s * r))
  have hG_deriv (s : ℝ) : HasDerivAt G ((1 - s) * (r ^ 2 * Real.exp (s * r))) s := by
    have hexp_s : HasDerivAt (fun t ↦ Real.exp (t * r)) (r * Real.exp (s * r)) s :=
      (((hasDerivAt_id s).mul_const r).exp).congr_deriv (by simp only [id_eq]; ring)
    convert hexp_s.fun_add ((h1s_deriv s).fun_mul (hexp_s.const_mul r)) using 1; ring
  have hG_ftc : ∫ s in (0 : ℝ)..1,
      Real.cosh (lam * u 0) * ((1 - s) * (r ^ 2 * Real.exp (s * r))) =
      Real.cosh (lam * u 0) * (Real.exp r - 1 - r) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hG_deriv s) ((by fun_prop : Continuous fun s ↦
        (1 - s) * (r ^ 2 * Real.exp (s * r))).intervalIntegrable 0 1)]
    dsimp [G]; simp only [one_mul, sub_self, zero_mul, add_zero, Real.exp_zero, sub_zero]; ring
  have hint_le : ∫ s in (0 : ℝ)..1, (1 - s) * h'' s ≤
      ∫ s in (0 : ℝ)..1, Real.cosh (lam * u 0) * ((1 - s) * (r ^ 2 * Real.exp (s * r))) :=
    intervalIntegral.integral_mono_on zero_le_one
      (((continuous_const.sub continuous_id).mul hh''_cont).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1) fun s hs ↦
      (mul_le_mul_of_nonneg_left (hh''_le s hs.1) (sub_nonneg.mpr hs.2)).trans_eq (by ring)
  rw [hF_ftc, hG_ftc] at hint_le
  have hu1 : u 1 = Real.sqrt (‖x + y‖ ^ 2 + ε ^ 2) := by dsimp [u]; rw [hq_eq, one_smul]
  have hu0 : u 0 = Real.sqrt (‖x‖ ^ 2 + ε ^ 2) := by dsimp [u, q, a]; congr 1; ring
  have hh'0 : h' 0 = (lam * Real.sinh (lam * Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) /
      Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) * ⟪x, y⟫_ℝ := by dsimp [h', u', b]; rw [hu0]; ring
  dsimp [h, r] at hint_le; rw [hu1, hu0, hh'0] at hint_le; linarith

/-- **Pinelis's deterministic hyperbolic-cosine smoothness inequality.** -/
theorem cosh_mul_norm_add_le {lam : ℝ} (hlam : 0 ≤ lam) (x y : H) :
    Real.cosh (lam * ‖x + y‖) ≤ Real.cosh (lam * ‖x‖) + ⟪pinelisGrad lam x, y⟫_ℝ +
      Real.cosh (lam * ‖x‖) * (Real.exp (lam * ‖y‖) - 1 - lam * ‖y‖) := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε0 : Tendsto ε atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsqrt_lim (z : H) : Tendsto (fun n ↦ Real.sqrt (‖z‖ ^ 2 + (ε n) ^ 2)) atTop (nhds ‖z‖) := by
    have h1 := (Real.continuous_sqrt.tendsto (‖z‖ ^ 2 + 0 ^ 2)).comp
      (tendsto_const_nhds.add (hε0.pow 2))
    rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg z)] at h1
  have hlhs_lim := (Real.continuous_cosh.tendsto _).comp ((hsqrt_lim (x + y)).const_mul lam)
  have hcosh_x_lim := (Real.continuous_cosh.tendsto _).comp ((hsqrt_lim x).const_mul lam)
  have hgrad_lim : Tendsto (fun n ↦
      (lam * Real.sinh (lam * Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2)) /
        Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2)) * ⟪x, y⟫_ℝ) atTop (nhds ⟪pinelisGrad lam x, y⟫_ℝ) := by
    by_cases hx : x = 0
    · subst hx; simp only [inner_zero_left, mul_zero, pinelisGrad_zero, tendsto_const_nhds]
    · have hnum := ((Real.continuous_sinh.tendsto _).comp
        ((hsqrt_lim x).const_mul lam)).const_mul lam
      have hdiv : Tendsto (fun n ↦ (lam * Real.sinh (lam * Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2)) /
          Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2)) * ⟪x, y⟫_ℝ)
          atTop (nhds ((lam * Real.sinh (lam * ‖x‖) / ‖x‖) * ⟪x, y⟫_ℝ)) :=
        (hnum.div (hsqrt_lim x) (norm_ne_zero_iff.mpr hx)).mul_const ⟪x, y⟫_ℝ
      simpa only [pinelisGrad_def, inner_smul_left, RCLike.conj_to_real] using hdiv
  exact le_of_tendsto_of_tendsto hlhs_lim ((hcosh_x_lim.add hgrad_lim).add
    (hcosh_x_lim.mul_const (Real.exp (lam * ‖y‖) - 1 - lam * ‖y‖)))
    (Eventually.of_forall fun n ↦ cosh_mul_sqrt_add_sq_le hlam (hε_pos n) x y)
end PinelisDeterministicSmoothness

section PinelisProcessDefs
variable {Ω H : Type*} {m0 : MeasurableSpace Ω} [SeminormedAddCommGroup H]
  (X : ℕ → Ω → H) (ℱ : Filtration ℕ m0) (μ : Measure Ω)

/-- The Hilbert predictable quadratic variation `∑ k ∈ Finset.range n, μ[‖X k‖ ^ 2 | ℱ k] ω`. -/
def pinelisQuadVar (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖X k ω'‖ ^ 2 | ℱ k] ω

/-- Definitional equation for `MeasureTheory.pinelisQuadVar`. -/
theorem pinelisQuadVar_def (n : ℕ) (ω : Ω) :
    pinelisQuadVar X ℱ μ n ω = ∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖X k ω'‖ ^ 2 | ℱ k] ω := by rfl

@[simp, grind =]
theorem pinelisQuadVar_zero (ω : Ω) : pinelisQuadVar X ℱ μ 0 ω = 0 := by simp [pinelisQuadVar_def]

@[simp, grind =]
theorem pinelisQuadVar_succ (n : ℕ) (ω : Ω) : pinelisQuadVar X ℱ μ (n + 1) ω =
    pinelisQuadVar X ℱ μ n ω + μ[fun ω' ↦ ‖X n ω'‖ ^ 2 | ℱ n] ω := by
  rw [pinelisQuadVar_def, Finset.sum_range_succ, ← pinelisQuadVar_def]

@[simp]
theorem pinelisQuadVar_neg (n : ℕ) (ω : Ω) :
    pinelisQuadVar (-X) ℱ μ n ω = pinelisQuadVar X ℱ μ n ω := by simp [pinelisQuadVar_def]

/-- Predictability: `pinelisQuadVar X ℱ μ (n + 1)` is `ℱ n`-strongly measurable. -/
theorem stronglyMeasurable_pinelisQuadVar_succ (n : ℕ) :
    StronglyMeasurable[ℱ n] (pinelisQuadVar X ℱ μ (n + 1)) := by
  rw [show pinelisQuadVar X ℱ μ (n + 1) =
      ∑ k ∈ Finset.range (n + 1), μ[fun ω' ↦ ‖X k ω'‖ ^ 2 | ℱ k] by
    ext ω; simp only [pinelisQuadVar_def, Finset.sum_apply]]
  exact Finset.stronglyMeasurable_sum _ fun k hk ↦
    stronglyMeasurable_condExp.mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- Strong adaptedness of `pinelisQuadVar X ℱ μ` with respect to `ℱ`. -/
theorem stronglyAdapted_pinelisQuadVar : StronglyAdapted ℱ (pinelisQuadVar X ℱ μ)
  | 0 => by rw [show pinelisQuadVar X ℱ μ 0 = 0 by ext; simp]; exact stronglyMeasurable_const
  | m + 1 => (stronglyMeasurable_pinelisQuadVar_succ X ℱ μ m).mono (ℱ.mono (Nat.le_succ m))

private lemma ae_mono_and_nonneg_pinelisQuadVar :
    ∀ᵐ ω ∂μ, Monotone (fun n ↦ pinelisQuadVar X ℱ μ n ω) ∧ ∀ n, 0 ≤ pinelisQuadVar X ℱ μ n ω := by
  filter_upwards [ae_all_iff.mpr fun k ↦
    condExp_nonneg (μ := μ) (m := ℱ k) (ae_of_all _ fun ω' ↦ sq_nonneg ‖X k ω'‖)] with ω hω
  exact ⟨monotone_nat_of_le_succ fun n ↦ by
      rw [pinelisQuadVar_succ]; exact le_add_of_nonneg_right (hω n),
    fun n ↦ by rw [pinelisQuadVar_def]; exact Finset.sum_nonneg fun k _ ↦ hω k⟩

/-- Pinelis's exponential hyperbolic-cosine supermartingale process. -/
def pinelisFreedmanProcess (R lam : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.cosh (lam * ‖∑ k ∈ Finset.range n, X k ω‖) *
    Real.exp (-freedmanCumulant R lam * pinelisQuadVar X ℱ μ n ω)

/-- Definitional equation for `MeasureTheory.pinelisFreedmanProcess`. -/
theorem pinelisFreedmanProcess_def (R lam : ℝ) (n : ℕ) (ω : Ω) :
    pinelisFreedmanProcess X ℱ μ R lam n ω = Real.cosh (lam * ‖∑ k ∈ Finset.range n, X k ω‖) *
      Real.exp (-freedmanCumulant R lam * pinelisQuadVar X ℱ μ n ω) := by rfl

@[simp, grind =]
theorem pinelisFreedmanProcess_zero (R lam : ℝ) (ω : Ω) :
    pinelisFreedmanProcess X ℱ μ R lam 0 ω = 1 := by simp [pinelisFreedmanProcess_def]

@[simp, grind =]
theorem pinelisFreedmanProcess_zero_lam (R : ℝ) (n : ℕ) (ω : Ω) :
    pinelisFreedmanProcess X ℱ μ R 0 n ω = 1 := by simp [pinelisFreedmanProcess_def]

/-- Pointwise strict positivity of `MeasureTheory.pinelisFreedmanProcess`. -/
theorem pinelisFreedmanProcess_pos (R lam : ℝ) (n : ℕ) (ω : Ω) :
    0 < pinelisFreedmanProcess X ℱ μ R lam n ω := mul_pos (Real.cosh_pos _) (Real.exp_pos _)

/-- Pointwise nonnegativity of `MeasureTheory.pinelisFreedmanProcess`. -/
theorem pinelisFreedmanProcess_nonneg (R lam : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ pinelisFreedmanProcess X ℱ μ R lam n ω := (pinelisFreedmanProcess_pos X ℱ μ R lam n ω).le
end PinelisProcessDefs

section PinelisSupermartingaleAndBounds

private lemma cosh_le_exp_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.cosh u ≤ Real.exp u := by
  rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ u)]

private lemma hilbert_freedman_quantile_le {R V Λ : ℝ} (hR : 0 ≤ R) (hV : 0 < V) (hΛ : 0 ≤ Λ) :
    Λ ≤ ((Real.sqrt (2 * V * Λ) + 2 / 3 * R * Λ) ^ 2 / 2) /
      (V + R * (Real.sqrt (2 * V * Λ) + 2 / 3 * R * Λ) / 3) := by
  set s : ℝ := Real.sqrt (2 * V * Λ)
  have hs2 : s ^ 2 = 2 * V * Λ := Real.sq_sqrt (by positivity)
  rw [le_div_iff₀ (by positivity : 0 < V + R * (s + 2 / 3 * R * Λ) / 3)]
  have hdiff : (s + 2 / 3 * R * Λ) ^ 2 / 2 - Λ * (V + R * (s + 2 / 3 * R * Λ) / 3) =
      1 / 3 * R * Λ * s := by linear_combination (1 / 2 : ℝ) * hs2
  linarith [show 0 ≤ 1 / 3 * R * Λ * s by positivity]

variable {Ω H : Type*} {m0 : MeasurableSpace Ω}

private lemma stronglyMeasurable_sum_range_hilbert [NormedAddCommGroup H]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → H}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (n : ℕ) :
    StronglyMeasurable[ℱ n] (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) := by
  rw [show (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) = ∑ k ∈ Finset.range n, X k by
    ext ω; simp only [Finset.sum_apply]]
  exact Finset.stronglyMeasurable_sum _ fun k hk ↦
    (hX_meas k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))

private lemma ae_norm_sum_range_le [NormedAddCommGroup H] {μ : Measure Ω}
    {X : ℕ → Ω → H} {R : ℝ} (hX_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ R) (n : ℕ) :
    ∀ᵐ ω ∂μ, ‖∑ k ∈ Finset.range n, X k ω‖ ≤ (n : ℝ) * R := by
  filter_upwards [ae_all_iff.mpr hX_bdd] with ω hω
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hω k).trans_eq (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))

/-- Strong adaptedness of `pinelisFreedmanProcess`. -/
theorem stronglyAdapted_pinelisFreedmanProcess [NormedAddCommGroup H]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} {X : ℕ → Ω → H}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (R lam : ℝ) :
    StronglyAdapted ℱ (pinelisFreedmanProcess X ℱ μ R lam) := fun n ↦
  (Real.continuous_cosh.comp_stronglyMeasurable
    ((stronglyMeasurable_sum_range_hilbert hX_meas n).norm.const_mul lam)).mul
    (Real.continuous_exp.comp_stronglyMeasurable
      ((stronglyAdapted_pinelisQuadVar X ℱ μ n).const_mul (-freedmanCumulant R lam)))

private lemma ae_cosh_sum_range_le [NormedAddCommGroup H] {μ : Measure Ω}
    {X : ℕ → Ω → H} {R lam : ℝ} (hR : 0 ≤ R) (hX_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ R)
    (hlam : 0 ≤ lam) (n : ℕ) :
    ∀ᵐ ω ∂μ, Real.cosh (lam * ‖∑ k ∈ Finset.range n, X k ω‖) ≤ Real.exp ((n : ℝ) * (lam * R)) := by
  filter_upwards [ae_norm_sum_range_le hX_bdd n] with ω hSn
  exact (cosh_monotone_nonneg (mul_nonneg hlam (norm_nonneg _))
    ((mul_le_mul_of_nonneg_left hSn hlam).trans_eq (by ring))).trans
    (cosh_le_exp_of_nonneg (by positivity))

private lemma integral_pinelisQuadVar_eq_sum [SeminormedAddCommGroup H] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → H} (n : ℕ) :
    Integrable (pinelisQuadVar X ℱ μ n) μ ∧
      ∫ ω, pinelisQuadVar X ℱ μ n ω ∂μ = ∑ j ∈ Finset.range n, ∫ ω, ‖X j ω‖ ^ 2 ∂μ := by
  induction n with
  | zero => have h0 : pinelisQuadVar X ℱ μ 0 = 0 := by ext; simp
            simp [h0]
  | succ k ih =>
    have hsucc : pinelisQuadVar X ℱ μ (k + 1) =
        pinelisQuadVar X ℱ μ k + μ[fun ω' ↦ ‖X k ω'‖ ^ 2 | ℱ k] := by ext ω; simp
    rw [hsucc, Finset.sum_range_succ]; refine ⟨ih.1.add integrable_condExp, ?_⟩
    change ∫ ω, pinelisQuadVar X ℱ μ k ω + μ[fun ω' ↦ ‖X k ω'‖ ^ 2 | ℱ k] ω ∂μ = _
    rw [integral_add ih.1 integrable_condExp, ih.2, integral_condExp (ℱ.le k)]

section CompleteInnerProduct
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {X : ℕ → Ω → H}

/-- **Pinelis's exponential hyperbolic-cosine supermartingale theorem.** -/
theorem supermartingale_pinelisFreedmanProcess
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {R lam : ℝ} (hR : 0 ≤ R)
    (hX_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ R) (hX_mean : ∀ k, μ[X k | ℱ k] =ᵐ[μ] 0)
    (hlam : 0 ≤ lam) (hlamR : lam * R < 3) :
    Supermartingale (pinelisFreedmanProcess X ℱ μ R lam) ℱ μ := by
  let ψ : ℝ := freedmanCumulant R lam; have hψ : 0 ≤ ψ := freedmanCumulant_nonneg hlamR
  let Z := pinelisFreedmanProcess X ℱ μ R lam
  have hadp : StronglyAdapted ℱ Z := stronglyAdapted_pinelisFreedmanProcess hX_meas R lam
  have hintZ (n : ℕ) : Integrable (Z n) μ := Integrable.of_bound
    ((hadp n).mono (ℱ.le n)).aestronglyMeasurable (Real.exp ((n : ℝ) * (lam * R))) (by
      filter_upwards [ae_cosh_sum_range_le hR hX_bdd hlam n,
        ae_mono_and_nonneg_pinelisQuadVar X ℱ μ] with ω h1 hW
      rw [Real.norm_of_nonneg (pinelisFreedmanProcess_nonneg X ℱ μ R lam n ω),
        pinelisFreedmanProcess_def]
      exact (mul_le_mul h1 (Real.exp_le_one_iff.mpr (by nlinarith [hW.2 n]))
        (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (mul_one _))
  refine supermartingale_nat hadp hintZ fun k ↦ ?_
  let Sk : Ω → H := fun ω ↦ ∑ j ∈ Finset.range k, X j ω
  have hSk_meas : StronglyMeasurable[ℱ k] Sk := stronglyMeasurable_sum_range_hilbert hX_meas k
  let Enext : Ω → ℝ := fun ω ↦ Real.exp (-ψ * pinelisQuadVar X ℱ μ (k + 1) ω)
  have hEnext_meas : StronglyMeasurable[ℱ k] Enext := Real.continuous_exp.comp_stronglyMeasurable
    ((stronglyMeasurable_pinelisQuadVar_succ X ℱ μ k).const_mul (-ψ))
  let Cnext : Ω → ℝ := fun ω ↦ Real.cosh (lam * ‖Sk ω + X k ω‖)
  have hfact : Z (k + 1) = Enext * Cnext := by
    ext ω; simp only [Z, Enext, Cnext, Sk, ψ, Pi.mul_apply, pinelisFreedmanProcess_def,
      Finset.sum_range_succ, mul_comm]
  have hXk_meas : StronglyMeasurable (X k) := (hX_meas k).mono (ℱ.le (k + 1))
  have hCnext_int : Integrable Cnext μ := Integrable.of_bound
    (Real.continuous_cosh.comp_stronglyMeasurable
      ((((hSk_meas.mono (ℱ.le k)).add hXk_meas).norm).const_mul lam)).aestronglyMeasurable
    (Real.exp (((k + 1 : ℕ) : ℝ) * (lam * R))) (by
      filter_upwards [ae_cosh_sum_range_le hR hX_bdd hlam (k + 1)] with ω h1
      rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
      simpa only [Cnext, Sk, Finset.sum_range_succ] using h1)
  have hpull : μ[Z (k + 1) | ℱ k] =ᵐ[μ] Enext * μ[Cnext | ℱ k] := by
    rw [hfact]; exact condExp_mul_of_stronglyMeasurable_left hEnext_meas
      (by rw [← hfact]; exact hintZ (k + 1)) hCnext_int
  let A₁ : Ω → ℝ := fun ω ↦ Real.cosh (lam * ‖Sk ω‖)
  let G : Ω → H := fun ω ↦ pinelisGrad lam (Sk ω)
  let A₂ : Ω → ℝ := fun ω ↦ ⟪G ω, X k ω⟫_ℝ; let A₃ : Ω → ℝ := fun ω ↦ (A₁ ω * ψ) * ‖X k ω‖ ^ 2
  have hA₁_meas : StronglyMeasurable[ℱ k] A₁ :=
    Real.continuous_cosh.comp_stronglyMeasurable (hSk_meas.norm.const_mul lam)
  have hA₁_int : Integrable A₁ μ := Integrable.of_bound
    (hA₁_meas.mono (ℱ.le k)).aestronglyMeasurable (Real.exp ((k : ℝ) * (lam * R))) (by
      filter_upwards [ae_cosh_sum_range_le hR hX_bdd hlam k] with ω h1
      rwa [Real.norm_of_nonneg (Real.cosh_pos _).le])
  have hG_meas : StronglyMeasurable[ℱ k] G :=
    (continuous_pinelisGrad lam).comp_stronglyMeasurable hSk_meas
  have hXk_int : Integrable (X k) μ :=
    Integrable.of_bound hXk_meas.aestronglyMeasurable R (hX_bdd k)
  have hA₂_int : Integrable A₂ μ := Integrable.of_bound
    ((hG_meas.mono (ℱ.le k)).inner hXk_meas).aestronglyMeasurable
    (lam * Real.sinh ((k : ℝ) * (lam * R)) * R) (by
      filter_upwards [ae_norm_sum_range_le hX_bdd k, hX_bdd k] with ω hSn hXb
      have hGn : ‖G ω‖ ≤ lam * Real.sinh ((k : ℝ) * (lam * R)) := by
        dsimp [G]; rw [norm_pinelisGrad,
          abs_of_nonneg (mul_nonneg hlam (Real.sinh_nonneg_iff.mpr (by positivity)))]
        exact mul_le_mul_of_nonneg_left
          (Real.sinh_le_sinh.mpr ((mul_le_mul_of_nonneg_left hSn hlam).trans_eq (by ring))) hlam
      exact (Real.norm_eq_abs _ ▸ abs_real_inner_le_norm (G ω) (X k ω)).trans
        (mul_le_mul hGn hXb (norm_nonneg _) (by positivity)))
  have hXk2_int : Integrable (fun ω ↦ ‖X k ω‖ ^ 2) μ :=
    Integrable.of_bound (hXk_meas.norm.pow 2).aestronglyMeasurable (R ^ 2) (by
      filter_upwards [hX_bdd k] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hA₃_int : Integrable A₃ μ := Integrable.of_bound
    ((((hA₁_meas.mono (ℱ.le k)).mul_const ψ).mul (hXk_meas.norm.pow 2)).aestronglyMeasurable)
    (Real.exp ((k : ℝ) * (lam * R)) * ψ * R ^ 2) (by
      filter_upwards [ae_cosh_sum_range_le hR hX_bdd hlam k, hX_bdd k] with ω h1 h2
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.cosh_pos _).le hψ) (sq_nonneg _))]
      exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hψ)
        (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _) (by positivity))
  have hdom : Cnext ≤ᵐ[μ] A₁ + A₂ + A₃ := by
    filter_upwards [hX_bdd k] with ω hω
    have hcosh := cosh_mul_norm_add_le hlam (Sk ω) (X k ω)
    have hexp := Real.exp_le_one_add_add_sq_div_of_le
      (mul_le_mul_of_nonneg_left hω hlam) (mul_nonneg hlam hR) hlamR
    have hrem : Real.exp (lam * ‖X k ω‖) - 1 - lam * ‖X k ω‖ ≤ ψ * ‖X k ω‖ ^ 2 := by
      have h1 : (lam * ‖X k ω‖) ^ 2 / (2 * (1 - lam * R / 3)) = ψ * ‖X k ω‖ ^ 2 := by
        dsimp [ψ]; rw [freedmanCumulant_def]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hrem (Real.cosh_pos (lam * ‖Sk ω‖)).le
    simp only [Cnext, A₁, A₂, A₃, G, Pi.add_apply]; linarith
  have hcond_le : μ[Cnext | ℱ k] ≤ᵐ[μ] μ[A₁ + A₂ + A₃ | ℱ k] :=
    condExp_mono hCnext_int ((hA₁_int.add hA₂_int).add hA₃_int) hdom
  have hcond_A₂ : μ[A₂ | ℱ k] =ᵐ[μ] 0 := by
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hG_meas hA₂_int hXk_int,
      hX_mean k] with ω hb hm; exact hb.trans (by simp [hm])
  have hcond_A₃ : μ[A₃ | ℱ k] =ᵐ[μ] fun ω ↦ (A₁ ω * ψ) * μ[fun ω' ↦ ‖X k ω'‖ ^ 2 | ℱ k] ω :=
    condExp_mul_of_stronglyMeasurable_left (hA₁_meas.mul_const ψ) hA₃_int hXk2_int
  have hcond_sum : μ[A₁ + A₂ + A₃ | ℱ k] =ᵐ[μ]
      fun ω ↦ A₁ ω * (1 + ψ * μ[fun ω' ↦ ‖X k ω'‖ ^ 2 | ℱ k] ω) := by
    filter_upwards [condExp_add (hA₁_int.add hA₂_int) hA₃_int (ℱ k),
      condExp_add hA₁_int hA₂_int (ℱ k), hcond_A₂, hcond_A₃] with ω ha1 ha2 hc2 hc3
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply,
      condExp_of_stronglyMeasurable (ℱ.le k) hA₁_meas hA₁_int, hc2, Pi.zero_apply, hc3]; ring
  filter_upwards [hpull, hcond_le, hcond_sum] with ω hp hle hcs
  rw [hp, Pi.mul_apply]; let vk : ℝ := μ[fun ω' ↦ ‖X k ω'‖ ^ 2 | ℱ k] ω
  have hC_bound : μ[Cnext | ℱ k] ω ≤ A₁ ω * Real.exp (ψ * vk) := (hle.trans_eq hcs).trans
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (ψ * vk)]) (Real.cosh_pos _).le)
  refine (mul_le_mul_of_nonneg_left hC_bound (Real.exp_pos _).le).trans_eq ?_
  simp only [A₁, Sk, ψ, vk, pinelisFreedmanProcess_def, pinelisQuadVar_succ]
  rw [show -freedmanCumulant R lam * (pinelisQuadVar X ℱ μ k ω + vk) =
      -freedmanCumulant R lam * pinelisQuadVar X ℱ μ k ω +
        -(freedmanCumulant R lam * vk) by ring, Real.exp_add]
  have hcancel : Real.exp (-(freedmanCumulant R lam * vk)) *
      Real.exp (freedmanCumulant R lam * vk) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination Real.cosh (lam * ‖∑ j ∈ Finset.range k, X j ω‖) *
    Real.exp (-freedmanCumulant R lam * pinelisQuadVar X ℱ μ k ω) * hcancel

/-- Expectation upper bound `∫ ω, pinelisFreedmanProcess X ℱ μ R lam n ω ∂μ ≤ 1`. -/
theorem integral_pinelisFreedmanProcess_le_one
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {R lam : ℝ} (hR : 0 ≤ R)
    (hX_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ R) (hX_mean : ∀ k, μ[X k | ℱ k] =ᵐ[μ] 0)
    (hlam : 0 ≤ lam) (hlamR : lam * R < 3) (n : ℕ) :
    ∫ ω, pinelisFreedmanProcess X ℱ μ R lam n ω ∂μ ≤ 1 := by
  simpa only [Measure.restrict_univ, pinelisFreedmanProcess_zero, integral_const, probReal_univ,
    smul_eq_mul, one_mul] using
    (supermartingale_pinelisFreedmanProcess hX_meas hR hX_bdd hX_mean hlam hlamR).setIntegral_le
      (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ

/-- **Pinelis's anytime dimension-free Hilbert-space vector Freedman inequality.** -/
theorem measureReal_exists_norm_sum_hilbert_ge_and_quadVar_le
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {R : ℝ} (hR : 0 ≤ R)
    (hX_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ R) (hX_mean : ∀ k, μ[X k | ℱ k] =ᵐ[μ] 0)
    {t V : ℝ} (ht : 0 ≤ t) (hV : 0 < V) :
    μ.real {ω | ∃ k : ℕ, t ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧ pinelisQuadVar X ℱ μ k ω ≤ V} ≤
      2 * Real.exp (-(t ^ 2 / 2) / (V + R * t / 3)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      mul_zero, add_zero, Real.exp_zero, mul_one]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans one_le_two
  let D : ℝ := V + R * t / 3; have hD : 0 < D := by positivity
  let lam : ℝ := t / D; have hlam : 0 ≤ lam := div_nonneg ht_pos.le hD.le
  have hlamR : lam * R < 3 := by rw [div_mul_eq_mul_div, div_lt_iff₀ hD]; dsimp [D]; linarith
  let ψ : ℝ := freedmanCumulant R lam; have hψ : 0 ≤ ψ := freedmanCumulant_nonneg hlamR
  have hexp_id : lam * t - ψ * V = (t ^ 2 / 2) / D := by
    have h1 : 1 - lam * R / 3 = V / D := by dsimp [lam, D]; field_simp; ring
    dsimp [ψ]; rw [freedmanCumulant_def, h1]; dsimp [lam]; field_simp; ring
  let l : ℝ := Real.exp ((t ^ 2 / 2) / D) / 2
  have hZ := supermartingale_pinelisFreedmanProcess hX_meas hR hX_bdd hX_mean hlam hlamR
  have hZ0 := integral_pinelisFreedmanProcess_le_one hX_meas hR hX_bdd hX_mean hlam hlamR 0
  have hsub : {ω | ∃ k : ℕ, t ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧ pinelisQuadVar X ℱ μ k ω ≤ V} ⊆
      {ω | ∃ k : ℕ, l ≤ pinelisFreedmanProcess X ℱ μ R lam k ω} := by
    rintro ω ⟨k, hnorm, hqv⟩; refine ⟨k, ?_⟩; rw [pinelisFreedmanProcess_def]
    have hcosh_ge : Real.exp (lam * ‖∑ j ∈ Finset.range k, X j ω‖) / 2 ≤
        Real.cosh (lam * ‖∑ j ∈ Finset.range k, X j ω‖) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(lam * ‖∑ j ∈ Finset.range k, X j ω‖))]
    have hexp_le : Real.exp ((t ^ 2 / 2) / D) ≤ Real.exp (lam * ‖∑ j ∈ Finset.range k, X j ω‖) *
        Real.exp (-ψ * pinelisQuadVar X ℱ μ k ω) := by
      rw [← Real.exp_add, ← hexp_id]
      exact Real.exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_left hnorm hlam, mul_le_mul_of_nonneg_left hqv hψ])
    exact ((div_le_div_of_nonneg_right hexp_le zero_le_two).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hcosh_ge (Real.exp_pos _).le)
  refine (measureReal_mono hsub).trans ((hZ.measureReal_exists_ge_le_inv
    (fun k ↦ ae_of_all _ (pinelisFreedmanProcess_nonneg X ℱ μ R lam k)) hZ0
    (half_pos (Real.exp_pos _))).trans_eq ?_)
  rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg, neg_div]

/-- **Pinelis's finite-horizon dimension-free Hilbert-space vector Freedman inequality.** -/
theorem measureReal_exists_le_norm_sum_hilbert_ge_and_quadVar_le
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {R : ℝ} (hR : 0 ≤ R)
    (hX_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ R) (hX_mean : ∀ k, μ[X k | ℱ k] =ᵐ[μ] 0)
    (n : ℕ) {t V : ℝ} (ht : 0 ≤ t) (hV : 0 < V) :
    μ.real {ω | ∃ k ≤ n, t ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧ pinelisQuadVar X ℱ μ k ω ≤ V} ≤
      2 * Real.exp (-(t ^ 2 / 2) / (V + R * t / 3)) :=
  (measureReal_mono (by rintro _ ⟨k, _, h1, h2⟩; exact ⟨k, h1, h2⟩)).trans
    (measureReal_exists_norm_sum_hilbert_ge_and_quadVar_le hX_meas hR hX_bdd hX_mean ht hV)

/-- **Maximal quantile form of Pinelis's Hilbert-space vector Freedman inequality.** -/
theorem measureReal_exists_le_norm_sum_hilbert_gt_quantile_le_exp_neg
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {R V η : ℝ} (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hX_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ R) (hX_mean : ∀ k, μ[X k | ℱ k] =ᵐ[μ] 0) {n : ℕ}
    (hQV : pinelisQuadVar X ℱ μ n ≤ᵐ[μ] fun _ ↦ V) (hη : 0 < η) :
    μ.real {ω | ∃ k ≤ n, Real.sqrt (2 * V * (η + Real.log 2)) + 2 / 3 * R * (η + Real.log 2) <
      ‖∑ j ∈ Finset.range k, X j ω‖} ≤ Real.exp (-η) := by
  set Λ : ℝ := η + Real.log 2; have hΛ : 0 ≤ Λ := (add_pos hη (Real.log_pos one_lt_two)).le
  set t : ℝ := Real.sqrt (2 * V * Λ) + 2 / 3 * R * Λ; have ht : 0 ≤ t := by positivity
  rcases eq_or_lt_of_le hV with rfl | hV_pos
  · have hWn_zero : pinelisQuadVar X ℱ μ n =ᵐ[μ] 0 := by
      filter_upwards [ae_mono_and_nonneg_pinelisQuadVar X ℱ μ, hQV] with ω hmono hle
      exact le_antisymm hle (hmono.2 n)
    have hsum_zero : ∑ j ∈ Finset.range n, ∫ ω, ‖X j ω‖ ^ 2 ∂μ = 0 := by
      rw [← (integral_pinelisQuadVar_eq_sum n).2, integral_congr_ae hWn_zero, Pi.zero_def,
        integral_zero]
    have hempty : {ω | ∃ k ≤ n, t < ‖∑ j ∈ Finset.range k, X j ω‖} ≤ᵐ[μ] (∅ : Set Ω) := by
      filter_upwards [ProbabilityTheory.ae_forall_eq_zero_of_sum_integral_sq_eq_zero
        (fun j _ ↦ ((hX_meas j).mono (ℱ.le (j + 1))).aestronglyMeasurable)
        (fun j _ ↦ hX_bdd j) hsum_zero] with ω hω ⟨k, hkn, htk⟩
      rw [Finset.sum_eq_zero fun j hj ↦
        hω j (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hkn)), norm_zero] at htk
      exact not_lt_of_ge ht htk
    exact (ENNReal.toReal_mono (measure_ne_top μ ∅) (measure_mono_ae hempty)).trans
      (by simp [(Real.exp_pos _).le])
  · have hsub : {ω | ∃ k ≤ n, t < ‖∑ j ∈ Finset.range k, X j ω‖} ≤ᵐ[μ]
        {ω | ∃ k ≤ n, t ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧ pinelisQuadVar X ℱ μ k ω ≤ V} := by
      filter_upwards [ae_mono_and_nonneg_pinelisQuadVar X ℱ μ, hQV] with ω hmono hVn ⟨k, hkn, htk⟩
      exact ⟨k, hkn, htk.le, (hmono.1 hkn).trans hVn⟩
    have htail := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans
      (measureReal_exists_le_norm_sum_hilbert_ge_and_quadVar_le
        hX_meas hR hX_bdd hX_mean n ht hV_pos)
    have hexp_le : Real.exp (-(t ^ 2 / 2) / (V + R * t / 3)) ≤ Real.exp (-Λ) := by
      rw [neg_div]
      exact Real.exp_le_exp.mpr (neg_le_neg (hilbert_freedman_quantile_le hR hV_pos hΛ))
    refine htail.trans ((mul_le_mul_of_nonneg_left hexp_le zero_le_two).trans_eq ?_)
    dsimp [Λ]; rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log zero_lt_two]; ring

/-- **Fixed-horizon quantile form of Pinelis's Hilbert-space vector Freedman inequality.** -/
theorem measureReal_norm_sum_hilbert_gt_quantile_le_exp_neg
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {R V η : ℝ} (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hX_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ R) (hX_mean : ∀ k, μ[X k | ℱ k] =ᵐ[μ] 0) {n : ℕ}
    (hQV : pinelisQuadVar X ℱ μ n ≤ᵐ[μ] fun _ ↦ V) (hη : 0 < η) :
    μ.real {ω | Real.sqrt (2 * V * (η + Real.log 2)) + 2 / 3 * R * (η + Real.log 2) <
      ‖∑ j ∈ Finset.range n, X j ω‖} ≤ Real.exp (-η) := by
  refine (measureReal_mono ?_).trans
    (measureReal_exists_le_norm_sum_hilbert_gt_quantile_le_exp_neg
      hX_meas hR hV hX_bdd hX_mean hQV hη)
  exact fun _ hω ↦ ⟨n, le_rfl, hω⟩

/-- **Dimension-free Hilbert-space vector Freedman high-probability bound with `C_F = 2`.** -/
theorem measureReal_norm_sum_hilbert_le_two_mul_ge_one_sub_exp
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {R V η : ℝ} (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hX_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ R) (hX_mean : ∀ k, μ[X k | ℱ k] =ᵐ[μ] 0) {n : ℕ}
    (hQV : pinelisQuadVar X ℱ μ n ≤ᵐ[μ] fun _ ↦ V) (hη : Real.log 2 ≤ η) :
    1 - Real.exp (-η) ≤ μ.real {ω |
      ‖∑ j ∈ Finset.range n, X j ω‖ ≤ 2 * (Real.sqrt (V * η) + R * η)} := by
  have hη_pos : 0 < η := (Real.log_pos one_lt_two).trans_le hη
  set T₀ : ℝ := Real.sqrt (2 * V * (η + Real.log 2)) + 2 / 3 * R * (η + Real.log 2)
  set T : ℝ := 2 * (Real.sqrt (V * η) + R * η)
  have hT₀_le : T₀ ≤ T := by
    have h1 : 2 * V * (η + Real.log 2) ≤ (2 * Real.sqrt (V * η)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hV hη_pos.le)]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : η + Real.log 2 ≤ 2 * η)
        (by positivity : 0 ≤ 2 * V)]
    have hsqrt_le := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hlin_le : 2 / 3 * R * (η + Real.log 2) ≤ 2 * R * η := by
      nlinarith [mul_nonneg hR hη_pos.le,
        mul_le_mul_of_nonneg_left (by linarith : η + Real.log 2 ≤ 2 * η)
          (by positivity : 0 ≤ 2 / 3 * R)]
    dsimp [T₀, T]; linarith
  let E : Set Ω := {ω | ‖∑ j ∈ Finset.range n, X j ω‖ ≤ T}
  have hE_meas : MeasurableSet E :=
    (((stronglyMeasurable_sum_range_hilbert hX_meas n).mono (ℱ.le n)).norm).measurable
      measurableSet_Iic
  have hcompl_le : μ.real Eᶜ ≤ Real.exp (-η) :=
    (measureReal_mono fun ω hω ↦ by
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
      exact hT₀_le.trans_lt hω).trans
      (measureReal_norm_sum_hilbert_gt_quantile_le_exp_neg hX_meas hR hV hX_bdd hX_mean hQV hη_pos)
  rw [probReal_compl_eq_one_sub hE_meas] at hcompl_le; linarith
end CompleteInnerProduct
end PinelisSupermartingaleAndBounds

/-! ### 4. Non-Vacuity Witnesses and Small-Deviation Threshold Sharpness -/

section Witnesses

private def oneStepHilbertFairCoin {E : Type*} [Zero E] [SMul ℝ E] (e : E) : ℕ → Bool → E
  | 0, b => fairCoinWalk 1 b • e
  | _ + 1, _ => 0

private abbrev hilbertFairCoinMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private lemma oneStepHilbertFairCoin_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {e : E} (he : ‖e‖ = 1) :
    (∀ k, StronglyMeasurable[fairCoinFiltration (k + 1)] (oneStepHilbertFairCoin e k)) ∧
    (∀ k, ∀ᵐ b ∂hilbertFairCoinMeasure, ‖oneStepHilbertFairCoin e k b‖ ≤ 1) ∧
    (∀ k, hilbertFairCoinMeasure[oneStepHilbertFairCoin e k | fairCoinFiltration k] =ᵐ[
      hilbertFairCoinMeasure] 0) ∧
    (∀ b, pinelisQuadVar (oneStepHilbertFairCoin e) fairCoinFiltration hilbertFairCoinMeasure 1 b =
      1) := by
  refine ⟨fun | 0 => (martingale_fairCoinWalk.stronglyAdapted 1).smul stronglyMeasurable_const
              | _ + 1 => stronglyMeasurable_const,
    fun | 0 => ae_of_all _ fun b ↦ by
            rw [show oneStepHilbertFairCoin e 0 b = fairCoinWalk 1 b • e from rfl, norm_smul,
              Real.norm_eq_abs, he, mul_one]; cases b <;> simp
        | _ + 1 => ae_of_all _ fun _ ↦ by simp [oneStepHilbertFairCoin],
    fun | 0 => by
            let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e
            have h0 : hilbertFairCoinMeasure[fairCoinWalk 1 | fairCoinFiltration 0] =ᵐ[
                hilbertFairCoinMeasure] 0 := by
              filter_upwards [martingale_fairCoinWalk.condExp_ae_eq (Nat.zero_le 1)] with b hb
              simpa only [fairCoinWalk_zero, Pi.zero_apply] using hb
            filter_upwards [(L.comp_condExp_comm (martingale_fairCoinWalk.integrable 1)
              (m := fairCoinFiltration 0)).symm, h0] with b hcb hb0
            change hilbertFairCoinMeasure[L ∘ fairCoinWalk 1 | fairCoinFiltration 0] b = 0
            rw [hcb, Function.comp_apply, hb0, Pi.zero_apply, map_zero]
        | m + 1 => by
            change hilbertFairCoinMeasure[0 | fairCoinFiltration (m + 1)] =ᵐ[
              hilbertFairCoinMeasure] 0; rw [condExp_zero],
    fun b ↦ by
      rw [pinelisQuadVar_succ, pinelisQuadVar_zero, zero_add,
        show (fun ω' : Bool ↦ ‖oneStepHilbertFairCoin e 0 ω'‖ ^ 2) = fun _ ↦ (1 : ℝ) by
          ext ω'; rw [show oneStepHilbertFairCoin e 0 ω' = fairCoinWalk 1 ω' • e from rfl,
            norm_smul, he, mul_one, Real.norm_eq_abs]; cases ω' <;> simp,
        condExp_const (fairCoinFiltration.le 0)]⟩

/-- **Non-vacuity witness for Pinelis's Hilbert-space vector Freedman inequality** on
`EuclideanSpace ℝ (Fin 2)` over `Bool`. -/
theorem exists_nontrivial_hilbert_freedman :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ (∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) ∧
      (∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ 1) ∧ (∀ k, μ[X k | ℱ k] =ᵐ[μ] 0) ∧ X 0 true ≠ X 0 false ∧
      0 < μ.real {ω | ∃ k ≤ 1, 1 ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧
          pinelisQuadVar X ℱ μ k ω ≤ 1} ∧
      μ.real {ω | ∃ k ≤ 1, (4 : ℝ) ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧
          pinelisQuadVar X ℱ μ k ω ≤ 1} ≤
        2 * Real.exp (-((4 : ℝ) ^ 2 / 2) / (1 + 1 * 4 / 3)) ∧
      2 * Real.exp (-((4 : ℝ) ^ 2 / 2) / (1 + 1 * 4 / 3)) < 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let X := oneStepHilbertFairCoin e₀
  obtain ⟨hX_meas, hX_bdd, hX_mean, hQV1⟩ := oneStepHilbertFairCoin_props he₀
  refine ⟨hilbertFairCoinMeasure, fairCoinFiltration, X, inferInstance, hX_meas, hX_bdd, hX_mean,
    fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      simp [X, oneStepHilbertFairCoin, e₀] at this; norm_num at this, ?_,
    measureReal_exists_le_norm_sum_hilbert_ge_and_quadVar_le
      hX_meas zero_le_one hX_bdd hX_mean 1 (by norm_num) zero_lt_one, ?_⟩
  · have huniv : {ω : Bool | ∃ k ≤ 1, 1 ≤ ‖∑ j ∈ Finset.range k, X j ω‖ ∧
        pinelisQuadVar X fairCoinFiltration hilbertFairCoinMeasure k ω ≤ 1} = Set.univ := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨1, le_rfl, ?_, (hQV1 b).le⟩
      simp only [Finset.sum_range_one, X, oneStepHilbertFairCoin, norm_smul, he₀, mul_one,
        Real.norm_eq_abs]; cases b <;> simp
    rw [huniv, probReal_univ]; exact zero_lt_one
  · rw [show -((4 : ℝ) ^ 2 / 2) / (1 + 1 * 4 / 3) = -(24 / 7 : ℝ) by norm_num, Real.exp_neg]
    exact (mul_inv_lt_iff₀ (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (24 / 7 : ℝ)])

/-- **Sharpness of the `Real.log 2 ≤ η` threshold in Pinelis's `C_F = 2` bound.** -/
theorem not_exists_const_hilbert_freedman_all_eta_pos
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → H),
      IsProbabilityMeasure μ ∧ (∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) ∧
      (∀ k, ∀ᵐ ω ∂μ, ‖X k ω‖ ≤ 1) ∧ (∀ k, μ[X k | ℱ k] =ᵐ[μ] 0) ∧
      (pinelisQuadVar X ℱ μ 1 ≤ᵐ[μ] fun _ ↦ (1 : ℝ)) ∧
      ¬ ∃ C_F > (0 : ℝ), ∀ η > (0 : ℝ),
        1 - Real.exp (-η) ≤ μ.real {ω |
          ‖∑ j ∈ Finset.range 1, X j ω‖ ≤ C_F * (Real.sqrt (1 * η) + 1 * η)} := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H); have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : H := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
  let X := oneStepHilbertFairCoin e
  obtain ⟨hX_meas, hX_bdd, hX_mean, hQV1⟩ := oneStepHilbertFairCoin_props he
  refine ⟨hilbertFairCoinMeasure, fairCoinFiltration, X, inferInstance, hX_meas, hX_bdd, hX_mean,
    ae_of_all _ fun b ↦ (hQV1 b).le, ?_⟩
  rintro ⟨C_F, hCF_pos, h_all⟩
  let δ₀ : ℝ := min (1 / 2) (1 / (4 * C_F))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_half : δ₀ ≤ 1 / 2 := min_le_left _ _
  have hδ₀_CF : δ₀ ≤ 1 / (4 * C_F) := min_le_right _ _
  let η : ℝ := δ₀ ^ 2; have hη_pos : 0 < η := sq_pos_of_pos hδ₀_pos
  have hthresh_lt : C_F * (Real.sqrt (1 * η) + 1 * η) < 1 := by
    rw [one_mul, Real.sqrt_sq hδ₀_pos.le]
    have hmul := mul_le_mul_of_nonneg_left hδ₀_CF (by positivity : 0 ≤ 2 * C_F)
    have heq : 2 * C_F * (1 / (4 * C_F)) = 1 / 2 := by field_simp; ring
    nlinarith [show η ≤ δ₀ by dsimp [η]; nlinarith]
  have hempty : {ω : Bool |
      ‖∑ j ∈ Finset.range 1, X j ω‖ ≤ C_F * (Real.sqrt (1 * η) + 1 * η)} = ∅ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
      Finset.sum_range_one, X, oneStepHilbertFairCoin, norm_smul, he, mul_one, Real.norm_eq_abs]
    have hb1 : |fairCoinWalk 1 b| = 1 := by cases b <;> simp
    rwa [hb1]
  have hinst := h_all η hη_pos
  rw [hempty, measureReal_empty] at hinst
  linarith [Real.exp_lt_one_iff.mpr (by linarith : -η < 0)]
end Witnesses
end MeasureTheory
end
