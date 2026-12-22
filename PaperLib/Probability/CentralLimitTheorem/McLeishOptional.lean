module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleArray

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# McLeish's Optional-Quadratic-Variation Martingale Array Central Limit Theorem

Stopping a square-integrable martingale difference array `ξ` strictly before its prior optional
quadratic variation `∑ r ∈ Finset.range j, ξ n r ω ^ 2` exceeds `v + 1` controls McLeish's
trigonometric product `ProbabilityTheory.mcleishProd` pathwise by
`exp (t ^ 2 * K / 2) * (1 + |t| * rowMaxAbs ξ k n ω)`. Consequently, uniform `L²` boundedness and
in-probability negligibility of the row maximum jump `ProbabilityTheory.rowMaxAbs`, together with
convergence in probability of the row optional quadratic variation
`ProbabilityTheory.rowOptionalQuadVar` to `v : ℝ≥0`, imply normal convergence of the row sums
without predictable conditional-variance or conditional Lindeberg hypotheses.

## Main declarations

* `ProbabilityTheory.rowOptionalQuadVar`, `ProbabilityTheory.rowMaxAbs`,
  `ProbabilityTheory.sq_rowMaxAbs_le_rowOptionalQuadVar`,
  `ProbabilityTheory.stronglyMeasurable_rowOptionalQuadVar`,
  `ProbabilityTheory.integrable_rowOptionalQuadVar`,
  `ProbabilityTheory.stronglyMeasurable_rowMaxAbs`,
  `ProbabilityTheory.integrable_sq_rowMaxAbs`: row optional quadratic variation and row maximum
  jump of a real triangular array, dominance `rowMaxAbs ^ 2 ≤ rowOptionalQuadVar`, and
  measurability and integrability APIs.
* `ProbabilityTheory.IsMartingaleDiffArray.tendsto_integral_exp_I_mul_sum_of_optionalQuadVar`,
  `ProbabilityTheory.IsMartingaleDiffArray.tendsto_charFun_sum_exp_of_optionalQuadVar`,
  `ProbabilityTheory.IsMartingaleDiffArray.tendsto_charFun_sum_of_optionalQuadVar`,
  `ProbabilityTheory.IsMartingaleDiffArray.tendsto_probabilityMeasure_map_sum_of_optionalQuadVar`,
  `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_optionalQuadVar`:
  McLeish's optional-quadratic-variation martingale central limit theorem in characteristic
  function, weak-convergence, and distributional forms.
* `ProbabilityTheory.tendstoInDistribution_sum_Icc_one_of_optionalQuadVar`: one-indexed
  `Finset.Icc 1 (m n)` filtration wrapper for McLeish's optional-quadratic-variation martingale
  central limit theorem.
* `ProbabilityTheory.exists_mcleishOptional_rademacher_witness`,
  `ProbabilityTheory.exists_mcleishOptional_nonconst_quadVar_not_gaussianReal_std`: non-degenerate
  Rademacher array witness at `v = 1` and random-scale Bernoulli `{0, 2}` mixture sharpness witness
  showing failure of normal convergence when `rowOptionalQuadVar` does not stabilize to a constant.

## References

* Daniel Ahlberg, Maria Deijfen, Tiffany Y. Y. Lo, *Gaussian and non-Gaussian fluctuations in
  mean field stable matchings*, arXiv:2510.22701 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Helpers

private lemma fold_max_zero_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private lemma fold_max_zero_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ j ∈ s, f j ≤ c) : s.fold max (0 : ℝ) f ≤ c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a t _ ih =>
    rw [Finset.fold_insert_idem]
    exact max_le (hf a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma le_fold_max_zero {ι : Type*} {s : Finset ι} {f : ι → ℝ} {j : ι} (hj : j ∈ s) :
    f j ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp at hj
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem]
    exact (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ le_max_left _ _)
      fun hjt ↦ (ih hjt).trans (le_max_right _ _)

private lemma sq_fold_max_zero_abs_le_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (s.fold max (0 : ℝ) fun j ↦ |f j|) ^ 2 ≤ ∑ j ∈ s, f j ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.fold_insert_idem, Finset.sum_insert hat]
    have hsum_nn : 0 ≤ ∑ j ∈ t, f j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases le_total |f a| (t.fold max (0 : ℝ) fun j ↦ |f j|) with hle | hge
    · rw [max_eq_right hle]; linarith [ih, sq_nonneg (f a)]
    · rw [max_eq_left hge, sq_abs]; linarith [hsum_nn]

private lemma stronglyMeasurable_fold_max_zero {Ω₀ ι : Type*} [MeasurableSpace Ω₀] (s : Finset ι)
    {g : ι → Ω₀ → ℝ} (hg : ∀ j ∈ s, StronglyMeasurable (g j)) :
    StronglyMeasurable (fun ω ↦ s.fold max (0 : ℝ) fun j ↦ g j ω) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using stronglyMeasurable_const
  | insert a t _ ih =>
    have heq : (fun ω ↦ (insert a t).fold max (0 : ℝ) fun j ↦ g j ω) =
        fun ω ↦ max (g a ω) (t.fold max (0 : ℝ) fun j ↦ g j ω) := by
      ext ω; exact Finset.fold_insert_idem
    rw [heq]
    exact continuous_max.comp_stronglyMeasurable <|
      (hg a (Finset.mem_insert_self a t)).prodMk
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma norm_one_add_I_mul_le_exp_sq_div_two (u : ℝ) :
    ‖(1 : ℂ) + Complex.I * u‖ ≤ Real.exp (u ^ 2 / 2) := by
  have h1 : ‖(1 : ℂ) + Complex.I * u‖ ^ 2 = 1 + u ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, show (1 : ℂ) + Complex.I * u = ⟨1, u⟩ by
      apply Complex.ext <;> simp, Complex.normSq_mk]; ring
  have h2 : Real.exp (u ^ 2 / 2) ^ 2 = Real.exp (u ^ 2) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  exact le_of_sq_le_sq (by linarith [Real.add_one_le_exp (u ^ 2)]) (Real.exp_pos _).le

private lemma norm_mcleishProd_le_exp (y : ℕ → ℝ) (p : ℕ) (t : ℝ) :
    ‖mcleishProd y p t‖ ≤ Real.exp (t ^ 2 * (∑ r ∈ Finset.range p, y r ^ 2) / 2) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [mcleishProd_succ, norm_mul, Finset.sum_range_succ]
    have hfac : ‖(1 : ℂ) + Complex.I * t * y p‖ ≤ Real.exp ((t * y p) ^ 2 / 2) := by
      simpa [mul_assoc] using norm_one_add_I_mul_le_exp_sq_div_two (t * y p)
    calc ‖mcleishProd y p t‖ * ‖(1 : ℂ) + Complex.I * t * y p‖
        ≤ Real.exp (t ^ 2 * (∑ r ∈ Finset.range p, y r ^ 2) / 2) *
            Real.exp ((t * y p) ^ 2 / 2) :=
          mul_le_mul ih hfac (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * ((∑ r ∈ Finset.range p, y r ^ 2) + y p ^ 2) / 2) := by
          rw [← Real.exp_add]; congr 1; ring

private lemma norm_mcleishProd_trunc_le {x : ℕ → ℝ} {p : ℕ} {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hx : ∀ j < p, |x j| ≤ M) (t : ℝ) :
    ‖mcleishProd (fun j ↦ (if ∑ r ∈ Finset.range j, x r ^ 2 ≤ K then 1 else 0) * x j) p t‖ ≤
      Real.exp (t ^ 2 * K / 2) * (1 + |t| * M) := by
  let x' : ℕ → ℝ := fun j ↦ (if ∑ r ∈ Finset.range j, x r ^ 2 ≤ K then 1 else 0) * x j
  have hx'_sq (r : ℕ) : x' r ^ 2 ≤ x r ^ 2 := by
    dsimp only [x']
    by_cases hr : ∑ u ∈ Finset.range r, x u ^ 2 ≤ K <;> simp [hr, sq_nonneg]
  change ‖mcleishProd x' p t‖ ≤ Real.exp (t ^ 2 * K / 2) * (1 + |t| * M)
  induction p with
  | zero =>
    rw [mcleishProd_zero_horizon, norm_one]
    nlinarith [Real.one_le_exp (show 0 ≤ t ^ 2 * K / 2 by positivity),
      show 0 ≤ |t| * M by positivity]
  | succ p ih =>
    rw [mcleishProd_succ, norm_mul]
    by_cases hp : ∑ r ∈ Finset.range p, x r ^ 2 ≤ K
    · have hprod_le : ‖mcleishProd x' p t‖ ≤ Real.exp (t ^ 2 * K / 2) := by
        refine (norm_mcleishProd_le_exp x' p t).trans (Real.exp_le_exp.mpr ?_)
        have hsum_le : ∑ r ∈ Finset.range p, x' r ^ 2 ≤ K :=
          (Finset.sum_le_sum fun r _ ↦ hx'_sq r).trans hp
        nlinarith [sq_nonneg t]
      have hfac_le : ‖(1 : ℂ) + Complex.I * t * x' p‖ ≤ 1 + |t| * M := by
        have hxp : x' p = x p := by simp [x', hp]
        rw [hxp]
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr; exact hx p (Nat.lt_succ_self p)
      exact mul_le_mul hprod_le hfac_le (norm_nonneg _) (Real.exp_pos _).le
    · have hxp : x' p = 0 := by simp [x', hp]
      rw [hxp, Complex.ofReal_zero, mul_zero, add_zero, norm_one, mul_one]
      exact ih fun j hj ↦ hx j (Nat.lt_succ_of_lt hj)

private lemma integrable_and_integral_mul_eq_zero_of_memLp_two {Ω₀ : Type*}
    {m m₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {F : Ω₀ → ℂ} {Y : Ω₀ → ℝ} (hF_sm : StronglyMeasurable[m] F) (hF_mem : MemLp F 2 μ)
    (hY_mem : MemLp Y 2 μ) (hY_int : Integrable Y μ) (hY0 : μ[Y | m] =ᵐ[μ] 0) :
    Integrable (fun ω ↦ F ω * (Y ω : ℂ)) μ ∧ ∫ ω, F ω * (Y ω : ℂ) ∂μ = 0 := by
  have hreal (h : Ω₀ → ℝ) (hh_sm : StronglyMeasurable[m] h) (hh_mem : MemLp h 2 μ) :
      Integrable (fun ω ↦ h ω * Y ω) μ ∧ ∫ ω, h ω * Y ω ∂μ = 0 := by
    have hprod_int : Integrable (h * Y) μ := hh_mem.integrable_mul hY_mem
    have hcond : μ[h * Y | m] =ᵐ[μ] 0 :=
      (condExp_mul_of_stronglyMeasurable_left hh_sm hprod_int hY_int).trans
        (hY0.mono fun _ hω ↦ by simp [hω])
    refine ⟨hprod_int, ?_⟩
    change ∫ ω, (h * Y) ω ∂μ = 0
    rw [← integral_condExp hm, integral_congr_ae hcond]; simp
  obtain ⟨hre_int, hre_zero⟩ := hreal (fun ω ↦ (F ω).re)
    (Complex.continuous_re.comp_stronglyMeasurable hF_sm) (Complex.reCLM.comp_memLp' hF_mem)
  obtain ⟨him_int, him_zero⟩ := hreal (fun ω ↦ (F ω).im)
    (Complex.continuous_im.comp_stronglyMeasurable hF_sm) (Complex.imCLM.comp_memLp' hF_mem)
  have hint_re : Integrable (fun ω ↦ (((F ω).re * Y ω : ℝ) : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp hre_int
  have hint_im : Integrable (fun ω ↦ Complex.I * (((F ω).im * Y ω : ℝ) : ℂ)) μ :=
    (Complex.ofRealCLM.integrable_comp him_int).const_mul Complex.I
  have hsplit : (fun ω ↦ F ω * (Y ω : ℂ)) =
      fun ω ↦ (((F ω).re * Y ω : ℝ) : ℂ) + Complex.I * (((F ω).im * Y ω : ℝ) : ℂ) := by
    ext ω; nth_rw 1 [← Complex.re_add_im (F ω)]; push_cast; ring
  refine ⟨(hint_re.add hint_im).congr (.of_forall fun ω ↦ (congrFun hsplit ω).symm), ?_⟩
  rw [hsplit, integral_add hint_re hint_im, integral_complex_ofReal, integral_const_mul,
    integral_complex_ofReal, hre_zero, him_zero]; simp

private lemma tendsto_integral_of_nonneg_bdd_of_tendsto_measure {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {g : (n : ℕ) → Ω n → ℝ} {B : ℝ}
    (hg_meas : ∀ n, AEStronglyMeasurable (g n) (P n)) (hg_nn : ∀ n ω, 0 ≤ g n ω)
    (hg_bdd : ∀ n ω, g n ω ≤ B)
    (hg_prob : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ (P n).real {ω | η ≤ g n ω}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, g n ω ∂P n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hη : 0 < ε / 2 := half_pos hε
  have hBprob : Tendsto (fun n ↦ B * (P n).real {ω | ε / 2 ≤ g n ω}) atTop (𝓝 0) := by
    simpa using (hg_prob (ε / 2) hη).const_mul B
  filter_upwards [(tendsto_order.mp hBprob).2 (ε / 2) hη] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hg_nn n))]
  let A : Set (Ω n) := {ω | ε / 2 ≤ g n ω}
  have hAm : NullMeasurableSet A (P n) :=
    (hg_meas n).aemeasurable.nullMeasurable measurableSet_Ici
  have hg_int : Integrable (g n) (P n) :=
    Integrable.mono' (integrable_const B) (hg_meas n)
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hg_nn n ω)]; exact hg_bdd n ω)
  let dom : Ω n → ℝ := fun ω ↦ ε / 2 + A.indicator (fun _ ↦ B) ω
  have hdom_int : Integrable dom (P n) :=
    (integrable_const (ε / 2)).add ((integrable_const B).integrableOn.integrable_indicator₀ hAm)
  have hle : ∫ ω, g n ω ∂P n ≤ ∫ ω, dom ω ∂P n := by
    refine integral_mono hg_int hdom_int fun ω ↦ ?_; dsimp only [dom]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; linarith [hg_bdd n ω]
    · rw [Set.indicator_of_notMem hω, add_zero]; exact le_of_not_ge hω
  have hdom_eq : ∫ ω, dom ω ∂P n = ε / 2 + B * (P n).real A := by
    dsimp only [dom]
    rw [integral_add (integrable_const (ε / 2))
      ((integrable_const B).integrableOn.integrable_indicator₀ hAm),
      integral_const, integral_indicator₀ hAm, setIntegral_const, smul_eq_mul, smul_eq_mul,
      probReal_univ, one_mul, mul_comm]
  linarith

private lemma tendsto_integral_mul_of_memLp_two_of_bdd_tendsto_measure {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {F G : (n : ℕ) → Ω n → ℂ} {M₂ B : ℝ}
    (hM₂ : 0 ≤ M₂) (hF_mem : ∀ n, MemLp (F n) 2 (P n))
    (hF_sq : ∀ n, ∫ ω, ‖F n ω‖ ^ 2 ∂P n ≤ M₂)
    (hG_meas : ∀ n, AEStronglyMeasurable (G n) (P n))
    (hG_bdd : ∀ n ω, ‖G n ω‖ ≤ B)
    (hG_prob : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ (P n).real {ω | η ≤ ‖G n ω‖}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, F n ω * G n ω ∂P n) atTop (𝓝 0) := by
  have hGsq_tendsto : Tendsto (fun n ↦ ∫ ω, ‖G n ω‖ ^ 2 ∂P n) atTop (𝓝 0) := by
    refine tendsto_integral_of_nonneg_bdd_of_tendsto_measure
      (fun n ↦ (hG_meas n).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun n ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hG_bdd n ω) 2) fun η hη ↦ ?_
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hG_prob (√η) (Real.sqrt_pos.mpr hη))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hω⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let α : ℝ := 2 * (M₂ + 1) / ε
  have hα_pos : 0 < α := by positivity
  have hterm1 : M₂ / (2 * α) < ε / 2 := by
    have heq : 2 * α = 4 * (M₂ + 1) / ε := by dsimp only [α]; ring
    rw [heq, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hG_scaled : Tendsto (fun n ↦ (α / 2) * ∫ ω, ‖G n ω‖ ^ 2 ∂P n) atTop (𝓝 0) := by
    simpa using hGsq_tendsto.const_mul (α / 2)
  filter_upwards [(tendsto_order.mp hG_scaled).2 (ε / 2) (half_pos hε)] with n hn
  rw [dist_zero_right]
  have hFG_int : Integrable (fun ω ↦ F n ω * G n ω) (P n) := by
    simpa only [mul_comm (G n _)] using
      Integrable.bdd_mul ((hF_mem n).integrable one_le_two) (hG_meas n) (.of_forall (hG_bdd n))
  have hFsq_int : Integrable (fun ω ↦ ‖F n ω‖ ^ 2) (P n) :=
    (hF_mem n).integrable_norm_pow two_ne_zero
  have hGsq_int : Integrable (fun ω ↦ ‖G n ω‖ ^ 2) (P n) :=
    Integrable.mono' (integrable_const (B ^ 2)) ((hG_meas n).norm.pow 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hG_bdd n ω) 2)
  let dom : Ω n → ℝ := fun ω ↦ (2 * α)⁻¹ * ‖F n ω‖ ^ 2 + (α / 2) * ‖G n ω‖ ^ 2
  have hdom_int : Integrable dom (P n) :=
    (hFsq_int.const_mul (2 * α)⁻¹).add (hGsq_int.const_mul (α / 2))
  have hpt (ω : Ω n) : ‖F n ω * G n ω‖ ≤ dom ω := by
    rw [norm_mul]; dsimp only [dom]
    have hsq : 0 ≤ (‖F n ω‖ - α * ‖G n ω‖) ^ 2 / (2 * α) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hident : (2 * α)⁻¹ * ‖F n ω‖ ^ 2 + (α / 2) * ‖G n ω‖ ^ 2 - ‖F n ω‖ * ‖G n ω‖ =
        (‖F n ω‖ - α * ‖G n ω‖) ^ 2 / (2 * α) := by field_simp [hα_pos.ne']; ring
    linarith
  have hint_le : ‖∫ ω, F n ω * G n ω ∂P n‖ ≤
      M₂ / (2 * α) + (α / 2) * ∫ ω, ‖G n ω‖ ^ 2 ∂P n := by
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono hFG_int.norm hdom_int hpt).trans ?_)
    dsimp only [dom]
    rw [integral_add (hFsq_int.const_mul _) (hGsq_int.const_mul _), integral_const_mul,
      integral_const_mul]
    have h1 : (2 * α)⁻¹ * ∫ ω, ‖F n ω‖ ^ 2 ∂P n ≤ M₂ / (2 * α) := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (hF_sq n) (by positivity)
    linarith
  linarith

private lemma integrable_exp_I_mul {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {f : Ω₀ → ℝ} (hf : StronglyMeasurable f) (t : ℝ) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * t * (f ω : ℂ))) μ :=
  Integrable.mono' (integrable_const (1 : ℝ))
    (Complex.continuous_exp.comp_stronglyMeasurable
      ((Complex.continuous_ofReal.comp_stronglyMeasurable hf).const_mul
        (Complex.I * t))).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [show Complex.I * t * (f ω : ℂ) = (t * f ω : ℝ) * Complex.I by push_cast; ring]
      exact (Complex.norm_exp_ofReal_mul_I _).le)

end Helpers

/-! ### Row Optional Quadratic Variation and Row Maximum Jump -/

section OptionalQuadVarDefs

variable {Ω : ℕ → Type*}

/-- The **row optional quadratic variation** of a real triangular array `ξ` at row `n` is the
pathwise sum of squared jumps `U_n(ω) = ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2`. -/
def rowOptionalQuadVar (ξ : (n : ℕ) → ℕ → Ω n → ℝ) (k : ℕ → ℕ) (n : ℕ) (ω : Ω n) : ℝ :=
  ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2

/-- Definitional unfolding of `ProbabilityTheory.rowOptionalQuadVar`. -/
theorem rowOptionalQuadVar_def (ξ : (n : ℕ) → ℕ → Ω n → ℝ) (k : ℕ → ℕ) (n : ℕ) (ω : Ω n) :
    rowOptionalQuadVar ξ k n ω = ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 := by rfl

/-- For identically zero row lengths, `rowOptionalQuadVar` vanishes identically. -/
@[simp, grind =]
theorem rowOptionalQuadVar_zero_length (ξ : (n : ℕ) → ℕ → Ω n → ℝ) (n : ℕ) (ω : Ω n) :
    rowOptionalQuadVar ξ (fun _ ↦ 0) n ω = 0 := by simp [rowOptionalQuadVar_def]

/-- For the identically zero array, `rowOptionalQuadVar` vanishes identically. -/
@[simp, grind =]
theorem rowOptionalQuadVar_zero (k : ℕ → ℕ) (n : ℕ) (ω : Ω n) :
    rowOptionalQuadVar (fun _ _ _ ↦ 0) k n ω = 0 := by simp [rowOptionalQuadVar_def]

/-- The row optional quadratic variation `rowOptionalQuadVar ξ k n ω` is always nonnegative. -/
theorem rowOptionalQuadVar_nonneg (ξ : (n : ℕ) → ℕ → Ω n → ℝ) (k : ℕ → ℕ) (n : ℕ) (ω : Ω n) :
    0 ≤ rowOptionalQuadVar ξ k n ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- If every active entry `ξ n j` (`j < k n`) is strongly measurable, then
`rowOptionalQuadVar ξ k n` is strongly measurable. -/
theorem stronglyMeasurable_rowOptionalQuadVar {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {n : ℕ}
    (hξ : ∀ j < k n, StronglyMeasurable (ξ n j)) :
    StronglyMeasurable (rowOptionalQuadVar ξ k n) :=
  Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ (hξ j (Finset.mem_range.mp hj)).pow 2

/-- If every active entry `ξ n j` (`j < k n`) belongs to `L²(P n)`, then
`rowOptionalQuadVar ξ k n` is integrable under `P n`. -/
theorem integrable_rowOptionalQuadVar {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)} {n : ℕ}
    (hξ : ∀ j < k n, MemLp (ξ n j) 2 (P n)) :
    Integrable (rowOptionalQuadVar ξ k n) (P n) :=
  integrable_finsetSum _ fun j hj ↦ (hξ j (Finset.mem_range.mp hj)).integrable_sq

/-- The **row maximum jump** of a real triangular array `ξ` at row `n` is
`M_n^*(ω) = (Finset.range (k n)).fold max 0 (fun j ↦ |ξ n j ω|)`. -/
noncomputable def rowMaxAbs (ξ : (n : ℕ) → ℕ → Ω n → ℝ) (k : ℕ → ℕ) (n : ℕ) (ω : Ω n) : ℝ :=
  (Finset.range (k n)).fold max 0 (fun j ↦ |ξ n j ω|)

/-- Definitional unfolding of `ProbabilityTheory.rowMaxAbs`. -/
theorem rowMaxAbs_def (ξ : (n : ℕ) → ℕ → Ω n → ℝ) (k : ℕ → ℕ) (n : ℕ) (ω : Ω n) :
    rowMaxAbs ξ k n ω = (Finset.range (k n)).fold max 0 (fun j ↦ |ξ n j ω|) := by rfl

/-- For identically zero row lengths, `rowMaxAbs` vanishes identically. -/
@[simp, grind =]
theorem rowMaxAbs_zero_length (ξ : (n : ℕ) → ℕ → Ω n → ℝ) (n : ℕ) (ω : Ω n) :
    rowMaxAbs ξ (fun _ ↦ 0) n ω = 0 := by simp [rowMaxAbs_def]

/-- For the identically zero array, `rowMaxAbs` vanishes identically. -/
@[simp, grind =]
theorem rowMaxAbs_zero (k : ℕ → ℕ) (n : ℕ) (ω : Ω n) :
    rowMaxAbs (fun _ _ _ ↦ 0) k n ω = 0 := by
  rw [rowMaxAbs_def]
  exact le_antisymm (fold_max_zero_le _ le_rfl fun _ _ ↦ by simp) (fold_max_zero_nonneg _ _)

/-- The row maximum jump `rowMaxAbs ξ k n ω` is always nonnegative. -/
theorem rowMaxAbs_nonneg (ξ : (n : ℕ) → ℕ → Ω n → ℝ) (k : ℕ → ℕ) (n : ℕ) (ω : Ω n) :
    0 ≤ rowMaxAbs ξ k n ω :=
  fold_max_zero_nonneg _ _

/-- Every active jump magnitude `|ξ n j ω|` (`j < k n`) is bounded by `rowMaxAbs ξ k n ω`. -/
theorem abs_le_rowMaxAbs (ξ : (n : ℕ) → ℕ → Ω n → ℝ) (k : ℕ → ℕ) (n : ℕ) {j : ℕ}
    (hj : j < k n) (ω : Ω n) : |ξ n j ω| ≤ rowMaxAbs ξ k n ω :=
  le_fold_max_zero (f := fun j' ↦ |ξ n j' ω|) (Finset.mem_range.mpr hj)

/-- Pointwise upper-bound characterization of `ProbabilityTheory.rowMaxAbs`:
`rowMaxAbs ξ k n ω ≤ c` holds if and only if `0 ≤ c` and `|ξ n j ω| ≤ c` for all `j < k n`. -/
theorem rowMaxAbs_le_iff {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {n : ℕ} {ω : Ω n} {c : ℝ} :
    rowMaxAbs ξ k n ω ≤ c ↔ 0 ≤ c ∧ ∀ j < k n, |ξ n j ω| ≤ c where
  mp h := ⟨(rowMaxAbs_nonneg ξ k n ω).trans h, fun _ hj ↦ (abs_le_rowMaxAbs ξ k n hj ω).trans h⟩
  mpr h := fold_max_zero_le _ h.1 fun j hj ↦ h.2 j (Finset.mem_range.mp hj)

/-- Pathwise quadratic dominance: the squared row maximum jump never exceeds the row optional
quadratic variation. -/
theorem sq_rowMaxAbs_le_rowOptionalQuadVar (ξ : (n : ℕ) → ℕ → Ω n → ℝ) (k : ℕ → ℕ) (n : ℕ)
    (ω : Ω n) : rowMaxAbs ξ k n ω ^ 2 ≤ rowOptionalQuadVar ξ k n ω :=
  sq_fold_max_zero_abs_le_sum_sq (Finset.range (k n)) (fun j ↦ ξ n j ω)

/-- If every active entry `ξ n j` (`j < k n`) is strongly measurable, then `rowMaxAbs ξ k n` is
strongly measurable. -/
theorem stronglyMeasurable_rowMaxAbs {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {n : ℕ}
    (hξ : ∀ j < k n, StronglyMeasurable (ξ n j)) :
    StronglyMeasurable (rowMaxAbs ξ k n) :=
  stronglyMeasurable_fold_max_zero (Finset.range (k n)) fun j hj ↦
    continuous_abs.comp_stronglyMeasurable (hξ j (Finset.mem_range.mp hj))

/-- If every active entry `ξ n j` (`j < k n`) is strongly measurable and belongs to `L²(P n)`,
then `fun ω ↦ rowMaxAbs ξ k n ω ^ 2` is integrable under `P n`. -/
theorem integrable_sq_rowMaxAbs {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)} {n : ℕ}
    (hξ_sm : ∀ j < k n, StronglyMeasurable (ξ n j))
    (hξ_mem : ∀ j < k n, MemLp (ξ n j) 2 (P n)) :
    Integrable (fun ω ↦ rowMaxAbs ξ k n ω ^ 2) (P n) :=
  Integrable.mono' (integrable_rowOptionalQuadVar hξ_mem)
    ((stronglyMeasurable_rowMaxAbs hξ_sm).pow 2).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_rowMaxAbs_le_rowOptionalQuadVar ξ k n ω)

end OptionalQuadVarDefs

/-! ### McLeish's Optional-Quadratic-Variation Martingale Central Limit Theorem -/

section McLeishOptionalCLT

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

private lemma stopped_mcleishProd_bounds
    {ξ ξ' : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hξ : IsMartingaleDiffArray ξ ℱ k P) {B K : ℝ} (hB_nn : 0 ≤ B) (hK_pos : 0 < K)
    (hmax_sq_B : ∀ n, ∫ ω, rowMaxAbs ξ k n ω ^ 2 ∂P n ≤ B)
    (hξ'_def : ∀ n j ω,
      ξ' n j ω = (if ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K then 1 else 0) * ξ n j ω)
    (t : ℝ) :
    IsMartingaleDiffArray ξ' ℱ k P ∧
      ∃ M₂ : ℝ, 0 ≤ M₂ ∧
        (∀ n, MemLp (fun ω ↦ mcleishProd (fun j ↦ ξ' n j ω) (k n) t) 2 (P n)) ∧
        (∀ n, ∫ ω, ‖mcleishProd (fun j ↦ ξ' n j ω) (k n) t‖ ^ 2 ∂P n ≤ M₂) ∧
        (∀ n, ∫ ω, mcleishProd (fun j ↦ ξ' n j ω) (k n) t ∂P n = 1) := by
  let H : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    if ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K then 1 else 0
  have hH_sm (n : ℕ) {j : ℕ} (hj : j ≤ k n) : StronglyMeasurable[ℱ n j] (H n j) := by
    have hsum : StronglyMeasurable[ℱ n j] (fun ω ↦ ∑ r ∈ Finset.range j, ξ n r ω ^ 2) :=
      Finset.stronglyMeasurable_fun_sum _ fun r hr ↦
        ((hξ.stronglyMeasurable n ((Finset.mem_range.mp hr).trans_le hj)).mono
          ((ℱ n).mono (Nat.succ_le_of_lt (Finset.mem_range.mp hr)))).pow 2
    have hs : MeasurableSet[ℱ n j] {ω | ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K} :=
      hsum.measurable measurableSet_Iic
    have heq : H n j = {ω | ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K}.indicator (fun _ ↦ 1) := by
      ext ω; by_cases hω : ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K <;> simp [H, hω]
    rw [heq]; exact (@stronglyMeasurable_const _ _ (ℱ n j) _ _).indicator hs
  have hH_abs (n j : ℕ) (ω : Ω n) : |H n j ω| ≤ 1 := by
    by_cases hω : ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K <;> simp [H, hω]
  have hξ'_eq : ξ' = fun n j ω ↦ H n j ω * ξ n j ω := by
    ext n j ω; exact hξ'_def n j ω
  have hξ' : IsMartingaleDiffArray ξ' ℱ k P := by
    rw [hξ'_eq]
    exact hξ.bdd_mul (fun n _ hj ↦ hH_sm n hj.le) (fun n j _ ↦ ⟨1, hH_abs n j⟩)
  let T : (n : ℕ) → ℕ → Ω n → ℂ := fun n p ω ↦ mcleishProd (fun j ↦ ξ' n j ω) p t
  have hT_sm (n : ℕ) {p : ℕ} (hp : p ≤ k n) : StronglyMeasurable[ℱ n p] (T n p) := by
    have heq : T n p = fun ω ↦ ∏ j ∈ Finset.range p, (1 + Complex.I * t * (ξ' n j ω : ℂ)) := by
      ext ω; exact mcleishProd_def _ p t
    rw [heq]
    exact Finset.stronglyMeasurable_fun_prod _ fun j hj ↦
      stronglyMeasurable_const.add <|
        (Complex.continuous_ofReal.comp_stronglyMeasurable
          ((hξ'.stronglyMeasurable n ((Finset.mem_range.mp hj).trans_le hp)).mono
            ((ℱ n).mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))))).const_mul (Complex.I * t)
  let C₀ : ℝ := 2 * Real.exp (t ^ 2 * K / 2) ^ 2
  have hC₀_pos : 0 < C₀ := by positivity
  have hT_sq_le (n : ℕ) {p : ℕ} (hp : p ≤ k n) (ω : Ω n) :
      ‖T n p ω‖ ^ 2 ≤ C₀ * (1 + t ^ 2 * rowMaxAbs ξ k n ω ^ 2) := by
    have hnorm : ‖T n p ω‖ ≤ Real.exp (t ^ 2 * K / 2) * (1 + |t| * rowMaxAbs ξ k n ω) := by
      dsimp only [T]; rw [hξ'_eq]
      exact norm_mcleishProd_trunc_le hK_pos.le (rowMaxAbs_nonneg ξ k n ω)
        (fun _ hj ↦ abs_le_rowMaxAbs ξ k n (hj.trans_le hp) ω) t
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2 : (1 + |t| * rowMaxAbs ξ k n ω) ^ 2 ≤ 2 * (1 + t ^ 2 * rowMaxAbs ξ k n ω ^ 2) := by
      have hsq : 0 ≤ (1 - |t| * rowMaxAbs ξ k n ω) ^ 2 := sq_nonneg _
      have habs : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith
    dsimp only [C₀]
    calc ‖T n p ω‖ ^ 2
        ≤ Real.exp (t ^ 2 * K / 2) ^ 2 * (1 + |t| * rowMaxAbs ξ k n ω) ^ 2 := by
          rwa [mul_pow] at h1
      _ ≤ Real.exp (t ^ 2 * K / 2) ^ 2 * (2 * (1 + t ^ 2 * rowMaxAbs ξ k n ω ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * Real.exp (t ^ 2 * K / 2) ^ 2 * (1 + t ^ 2 * rowMaxAbs ξ k n ω ^ 2) := by ring
  have hmax_sq_int (n : ℕ) : Integrable (fun ω ↦ rowMaxAbs ξ k n ω ^ 2) (P n) :=
    integrable_sq_rowMaxAbs (fun _ hj ↦ hξ.stronglyMeasurable_ambient n hj)
      (fun _ hj ↦ hξ.memLp n hj)
  have hT_mem (n : ℕ) {p : ℕ} (hp : p ≤ k n) : MemLp (T n p) 2 (P n) := by
    have hsm_amb : StronglyMeasurable (T n p) := (hT_sm n hp).mono ((ℱ n).le p)
    refine (memLp_two_iff_integrable_sq_norm hsm_amb.aestronglyMeasurable).mpr ?_
    refine Integrable.mono'
      (((integrable_const (1 : ℝ)).add ((hmax_sq_int n).const_mul (t ^ 2))).const_mul C₀)
      (hsm_amb.norm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hT_sq_le n hp ω
  let M₂ : ℝ := C₀ * (1 + t ^ 2 * B)
  have hT_sq_int_le (n : ℕ) : ∫ ω, ‖T n (k n) ω‖ ^ 2 ∂P n ≤ M₂ := by
    have hdom_int : Integrable (fun ω ↦ C₀ * (1 + t ^ 2 * rowMaxAbs ξ k n ω ^ 2)) (P n) :=
      ((integrable_const (1 : ℝ)).add ((hmax_sq_int n).const_mul (t ^ 2))).const_mul C₀
    refine (integral_mono ((hT_mem n le_rfl).integrable_norm_pow two_ne_zero) hdom_int
      (hT_sq_le n le_rfl)).trans ?_
    rw [integral_const_mul, integral_add (integrable_const (1 : ℝ))
      ((hmax_sq_int n).const_mul (t ^ 2)), integral_const, integral_const_mul, probReal_univ,
      smul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left (hmax_sq_B n) (sq_nonneg t)) 1) hC₀_pos.le
  have hT_int_one (n : ℕ) : ∀ p ≤ k n, ∫ ω, T n p ω ∂P n = 1 := by
    intro p hp
    induction p with
    | zero =>
      have h0 : T n 0 = fun _ ↦ 1 := by ext ω; exact mcleishProd_zero_horizon _ t
      rw [h0, integral_const, probReal_univ, one_smul]
    | succ p ih =>
      have hlt : p < k n := Nat.lt_of_succ_le hp
      obtain ⟨hmul_int, hmul_zero⟩ := integrable_and_integral_mul_eq_zero_of_memLp_two
        ((ℱ n).le p) (hT_sm n hlt.le) (hT_mem n hlt.le) (hξ'.memLp n hlt)
        (hξ'.integrable n hlt) (hξ'.condExp_ae_eq_zero n hlt)
      have hrec : T n (p + 1) =
          fun ω ↦ T n p ω + (Complex.I * t) * (T n p ω * (ξ' n p ω : ℂ)) := by
        ext ω; dsimp only [T]; rw [mcleishProd_succ]; ring
      rw [hrec, integral_add ((hT_mem n hlt.le).integrable one_le_two)
        (hmul_int.const_mul (Complex.I * t)), ih hlt.le, integral_const_mul, hmul_zero,
        mul_zero, add_zero]
  exact ⟨hξ', M₂, by positivity, fun n ↦ hT_mem n le_rfl, hT_sq_int_le,
    fun n ↦ hT_int_one n (k n) le_rfl⟩

private lemma tendsto_integral_mcleishProd_mul_exp
    {ξ' : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0} {M₂ : ℝ}
    (hM₂_nn : 0 ≤ M₂) (hξ' : IsMartingaleDiffArray ξ' ℱ k P)
    (hU'_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |rowOptionalQuadVar ξ' k n ω - (v : ℝ)|}) atTop (𝓝 0))
    {t : ℝ}
    (hT_mem : ∀ n, MemLp (fun ω ↦ mcleishProd (fun j ↦ ξ' n j ω) (k n) t) 2 (P n))
    (hT_sq_int_le : ∀ n, ∫ ω, ‖mcleishProd (fun j ↦ ξ' n j ω) (k n) t‖ ^ 2 ∂P n ≤ M₂)
    (hT_int_one : ∀ n, ∫ ω, mcleishProd (fun j ↦ ξ' n j ω) (k n) t ∂P n = 1) :
    Tendsto (fun n ↦ ∫ ω, mcleishProd (fun j ↦ ξ' n j ω) (k n) t *
      Complex.exp (-((t : ℂ) ^ 2 / 2) * (rowOptionalQuadVar ξ' k n ω : ℂ)) ∂P n)
      atTop (𝓝 (Complex.exp (-(v : ℝ) * t ^ 2 / 2))) := by
  let T : (n : ℕ) → Ω n → ℂ := fun n ω ↦ mcleishProd (fun j ↦ ξ' n j ω) (k n) t
  let U' : (n : ℕ) → Ω n → ℝ := rowOptionalQuadVar ξ' k
  have hU'_sm (n : ℕ) : StronglyMeasurable (U' n) :=
    stronglyMeasurable_rowOptionalQuadVar fun _ hj ↦ hξ'.stronglyMeasurable_ambient n hj
  let g_exp : ℂ := Complex.exp (-(v : ℝ) * t ^ 2 / 2)
  let c_t : ℂ := -((t : ℂ) ^ 2 / 2)
  let G₁ : (n : ℕ) → Ω n → ℂ := fun n ω ↦ Complex.exp (c_t * (U' n ω : ℂ)) - g_exp
  have hExp_U'_le_one (n : ℕ) (ω : Ω n) : ‖Complex.exp (c_t * (U' n ω : ℂ))‖ ≤ 1 := by
    have heq : c_t * (U' n ω : ℂ) = ((-(t ^ 2 / 2) * U' n ω : ℝ) : ℂ) := by
      dsimp only [c_t]; push_cast; ring
    rw [heq, Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (rowOptionalQuadVar_nonneg ξ' k n ω)
  have hg_exp_le_one : ‖g_exp‖ ≤ 1 := by
    have heq : -(v : ℝ) * (t : ℂ) ^ 2 / 2 = ((-(v : ℝ) * t ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast; ring
    dsimp only [g_exp]; rw [heq, Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
    nlinarith [sq_nonneg t, v.coe_nonneg]
  have hE_sm (n : ℕ) : StronglyMeasurable (fun ω ↦ Complex.exp (c_t * (U' n ω : ℂ))) :=
    Complex.continuous_exp.comp_stronglyMeasurable
      ((Complex.continuous_ofReal.comp_stronglyMeasurable (hU'_sm n)).const_mul c_t)
  have hTE_int (n : ℕ) : Integrable (fun ω ↦ T n ω * Complex.exp (c_t * (U' n ω : ℂ))) (P n) := by
    simpa only [mul_comm (Complex.exp _)] using
      Integrable.bdd_mul ((hT_mem n).integrable one_le_two) (hE_sm n).aestronglyMeasurable
        (.of_forall (hExp_U'_le_one n))
  have hG₁_prob : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ (P n).real {ω | η ≤ ‖G₁ n ω‖}) atTop (𝓝 0) := by
    intro η hη
    have hcont : ContinuousAt (fun x : ℝ ↦ ‖Complex.exp (c_t * (x : ℂ)) - g_exp‖) (v : ℝ) := by
      fun_prop
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hU'_prob δ hδ_pos)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt; push Not at hlt
    have hlt' := hδ (by simpa [Real.dist_eq] using hlt)
    have hzero : ‖Complex.exp (c_t * ((v : ℝ) : ℂ)) - g_exp‖ = 0 := by
      rw [norm_sub_eq_zero_iff]; dsimp only [c_t, g_exp]; congr 1; ring
    rw [hzero, Real.dist_eq, sub_zero, abs_norm] at hlt'; linarith
  have hTG₁_zero := tendsto_integral_mul_of_memLp_two_of_bdd_tendsto_measure (F := T) (G := G₁)
    (B := 2) hM₂_nn hT_mem hT_sq_int_le
    (fun n ↦ ((hE_sm n).sub stronglyMeasurable_const).aestronglyMeasurable)
    (fun n ω ↦ (norm_sub_le _ _).trans (by linarith [hExp_U'_le_one n ω, hg_exp_le_one])) hG₁_prob
  have hsum_t : Tendsto (fun n ↦ (∫ ω, T n ω * G₁ n ω ∂P n) + g_exp) atTop (𝓝 g_exp) := by
    simpa only [zero_add] using hTG₁_zero.add (tendsto_const_nhds (x := g_exp))
  refine hsum_t.congr fun n ↦ ?_
  have hTg_int : Integrable (fun ω ↦ T n ω * g_exp) (P n) :=
    ((hT_mem n).integrable one_le_two).mul_const g_exp
  rw [show (fun ω ↦ T n ω * G₁ n ω) =
    fun ω ↦ T n ω * Complex.exp (c_t * (U' n ω : ℂ)) - T n ω * g_exp by
      ext ω; dsimp only [G₁]; ring,
    integral_sub (hTE_int n) hTg_int, integral_mul_const, hT_int_one n, one_mul, sub_add_cancel]

private lemma tendsto_integral_exp_stopped_of_mcleishProd
    {ξ ξ' : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0} {K M₂ : ℝ}
    (hK_pos : 0 < K) (hM₂_nn : 0 ≤ M₂)
    (hξ : IsMartingaleDiffArray ξ ℱ k P) (hξ' : IsMartingaleDiffArray ξ' ℱ k P)
    (hξ'_le_ξ : ∀ n j ω, |ξ' n j ω| ≤ |ξ n j ω|)
    (hU'_eq : ∀ n ω, rowOptionalQuadVar ξ k n ω ≤ K →
      rowOptionalQuadVar ξ' k n ω = rowOptionalQuadVar ξ k n ω)
    (hA_compl_prob : Tendsto (fun n ↦ (P n).real {ω | rowOptionalQuadVar ξ k n ω ≤ K}ᶜ)
      atTop (𝓝 0))
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ rowMaxAbs ξ k n ω}) atTop (𝓝 0))
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |rowOptionalQuadVar ξ k n ω - (v : ℝ)|}) atTop (𝓝 0))
    {t : ℝ}
    (hT_mem : ∀ n, MemLp (fun ω ↦ mcleishProd (fun j ↦ ξ' n j ω) (k n) t) 2 (P n))
    (hT_sq_int_le : ∀ n, ∫ ω, ‖mcleishProd (fun j ↦ ξ' n j ω) (k n) t‖ ^ 2 ∂P n ≤ M₂)
    (hT_int_one : ∀ n, ∫ ω, mcleishProd (fun j ↦ ξ' n j ω) (k n) t ∂P n = 1) :
    Tendsto (fun n ↦ ∫ ω, Complex.exp (Complex.I * t * ∑ j ∈ Finset.range (k n), ξ' n j ω) ∂P n)
      atTop (𝓝 (Complex.exp (-(v : ℝ) * t ^ 2 / 2))) := by
  let A : (n : ℕ) → Set (Ω n) := fun n ↦ {ω | rowOptionalQuadVar ξ k n ω ≤ K}
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    (stronglyMeasurable_rowOptionalQuadVar
      (fun _ hj ↦ hξ.stronglyMeasurable_ambient n hj)).measurable measurableSet_Iic
  let T : (n : ℕ) → Ω n → ℂ := fun n ω ↦ mcleishProd (fun j ↦ ξ' n j ω) (k n) t
  let U' : (n : ℕ) → Ω n → ℝ := rowOptionalQuadVar ξ' k
  have hU'_sm (n : ℕ) : StronglyMeasurable (U' n) :=
    stronglyMeasurable_rowOptionalQuadVar fun _ hj ↦ hξ'.stronglyMeasurable_ambient n hj
  have hU'_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |U' n ω - (v : ℝ)|}) atTop (𝓝 0) := fun ε hε ↦ by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa using (hV_prob ε hε).add hA_compl_prob)
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    by_cases hA : ω ∈ A n
    · exact Or.inl (by simpa [U', hU'_eq n ω hA] using hω)
    · exact Or.inr hA
  let g_exp : ℂ := Complex.exp (-(v : ℝ) * t ^ 2 / 2)
  let c_t : ℂ := -((t : ℂ) ^ 2 / 2)
  have hExp_U'_le_one (n : ℕ) (ω : Ω n) : ‖Complex.exp (c_t * (U' n ω : ℂ))‖ ≤ 1 := by
    have heq : c_t * (U' n ω : ℂ) = ((-(t ^ 2 / 2) * U' n ω : ℝ) : ℂ) := by
      dsimp only [c_t]; push_cast; ring
    rw [heq, Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (rowOptionalQuadVar_nonneg ξ' k n ω)
  have hTE_int (n : ℕ) : Integrable (fun ω ↦ T n ω * Complex.exp (c_t * (U' n ω : ℂ))) (P n) := by
    have hE_sm : StronglyMeasurable (fun ω ↦ Complex.exp (c_t * (U' n ω : ℂ))) :=
      Complex.continuous_exp.comp_stronglyMeasurable
        ((Complex.continuous_ofReal.comp_stronglyMeasurable (hU'_sm n)).const_mul c_t)
    simpa only [mul_comm (Complex.exp _)] using
      Integrable.bdd_mul ((hT_mem n).integrable one_le_two) hE_sm.aestronglyMeasurable
        (.of_forall (hExp_U'_le_one n))
  have hTExp_tendsto := tendsto_integral_mcleishProd_mul_exp hM₂_nn hξ' hU'_prob hT_mem
    hT_sq_int_le hT_int_one
  let S' : (n : ℕ) → Ω n → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ' n j ω
  have hS'_sm (n : ℕ) : StronglyMeasurable (S' n) :=
    Finset.stronglyMeasurable_fun_sum _ fun _ hj ↦
      hξ'.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)
  have hS'_diff_zero : Tendsto (fun n ↦
      (∫ ω, Complex.exp (Complex.I * t * (S' n ω : ℂ)) ∂P n) -
        ∫ ω, T n ω * Complex.exp (c_t * (U' n ω : ℂ)) ∂P n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η₀ hη₀
    let ε : ℝ := η₀ / (6 * (|t| ^ 3 * K + 1))
    have hε_pos : 0 < ε := by positivity
    have hterm_ε : 2 * |t| ^ 3 * K * ε < η₀ / 3 := by
      dsimp only [ε]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg t]
    let α : ℝ := 3 * (M₂ + 1) / η₀
    have hα_pos : 0 < α := by positivity
    have hterm_α : M₂ / (2 * α) < η₀ / 3 := by
      have heq : 2 * α = 6 * (M₂ + 1) / η₀ := by dsimp only [α]; ring
      rw [heq, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    let E_good : (n : ℕ) → Set (Ω n) := fun n ↦ {ω | rowMaxAbs ξ k n ω ≤ ε} ∩ A n
    have hEm (n : ℕ) : MeasurableSet (E_good n) :=
      ((stronglyMeasurable_rowMaxAbs
        (fun _ hj ↦ hξ.stronglyMeasurable_ambient n hj)).measurable measurableSet_Iic).inter (hAm n)
    have hEc_prob : Tendsto (fun n ↦ (1 + α / 2) * (P n).real (E_good n)ᶜ) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ (P n).real (E_good n)ᶜ) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
          (by simpa using (hmax_prob ε hε_pos).add hA_compl_prob)
        refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
        simp only [E_good, Set.mem_compl_iff, Set.mem_inter_iff, not_and_or, Set.mem_ofPred_eq,
          not_le] at hω
        exact hω.imp le_of_lt id
      simpa using h0.const_mul (1 + α / 2)
    filter_upwards [(tendsto_order.mp hEc_prob).2 (η₀ / 3) (by positivity)] with n hn
    rw [dist_zero_right]
    have hint1 := integrable_exp_I_mul (μ := P n) (hS'_sm n) t
    rw [← integral_sub hint1 (hTE_int n)]
    let dom₁ : Ω n → ℝ := fun ω ↦ 2 * |t| ^ 3 * K * ε + (2 * α)⁻¹ * ‖T n ω‖ ^ 2
    let dom₂ : Ω n → ℝ := (E_good n)ᶜ.indicator (fun _ ↦ 1 + α / 2)
    have hTsq_int : Integrable (fun ω ↦ ‖T n ω‖ ^ 2) (P n) :=
      (hT_mem n).integrable_norm_pow two_ne_zero
    have hdom₁_int : Integrable dom₁ (P n) :=
      (integrable_const _).add (hTsq_int.const_mul (2 * α)⁻¹)
    have hdom₂_int : Integrable dom₂ (P n) :=
      (integrable_const (1 + α / 2)).integrableOn.integrable_indicator (hEm n).compl
    have hpt (ω : Ω n) :
        ‖Complex.exp (Complex.I * t * (S' n ω : ℂ)) -
            T n ω * Complex.exp (c_t * (U' n ω : ℂ))‖ ≤ dom₁ ω + dom₂ ω := by
      dsimp only [dom₁, dom₂]
      by_cases hω : ω ∈ E_good n
      · rw [Set.indicator_of_notMem (not_not_intro hω), add_zero]
        have hξ'_ε (j : ℕ) (hj : j < k n) : |ξ' n j ω| ≤ ε :=
          (hξ'_le_ξ n j ω).trans ((abs_le_rowMaxAbs ξ k n hj ω).trans hω.1)
        have happrox := norm_exp_sum_sub_mcleishProd_mul_exp_le (fun j ↦ ξ' n j ω) (k n) hξ'_ε t
        have hU'_le_K : U' n ω ≤ K := (hU'_eq n ω hω.2).trans_le hω.2
        have hle1 : 2 * |t| ^ 3 * ε * U' n ω ≤ 2 * |t| ^ 3 * K * ε :=
          (mul_le_mul_of_nonneg_left hU'_le_K (by positivity)).trans_eq (by ring)
        exact (happrox.trans hle1).trans (le_add_of_nonneg_right (by positivity))
      · have hc : ω ∈ (E_good n)ᶜ := hω
        rw [Set.indicator_of_mem hc]
        have hn1 : ‖Complex.exp (Complex.I * t * (S' n ω : ℂ))‖ = 1 := by
          rw [show Complex.I * t * (S' n ω : ℂ) = (t * S' n ω : ℝ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        have hn2 : ‖T n ω * Complex.exp (c_t * (U' n ω : ℂ))‖ ≤ ‖T n ω‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hExp_U'_le_one n ω)
        have hyoung : ‖T n ω‖ ≤ (2 * α)⁻¹ * ‖T n ω‖ ^ 2 + α / 2 := by
          have hsq : 0 ≤ (‖T n ω‖ - α) ^ 2 / (2 * α) :=
            div_nonneg (sq_nonneg _) (by positivity)
          have hid : (2 * α)⁻¹ * ‖T n ω‖ ^ 2 + α / 2 - ‖T n ω‖ =
              (‖T n ω‖ - α) ^ 2 / (2 * α) := by field_simp [hα_pos.ne']; ring
          linarith
        have hnn1 : 0 ≤ 2 * |t| ^ 3 * K * ε := by positivity
        exact (norm_sub_le _ _).trans (by linarith)
    have hint_le :
        ‖∫ ω, (Complex.exp (Complex.I * t * (S' n ω : ℂ)) -
            T n ω * Complex.exp (c_t * (U' n ω : ℂ))) ∂P n‖ ≤
          2 * |t| ^ 3 * K * ε + M₂ / (2 * α) + (1 + α / 2) * (P n).real (E_good n)ᶜ := by
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono (hint1.sub (hTE_int n)).norm (hdom₁_int.add hdom₂_int) hpt).trans ?_)
      change ∫ ω, dom₁ ω + dom₂ ω ∂P n ≤ _
      rw [integral_add hdom₁_int hdom₂_int]; dsimp only [dom₁, dom₂]
      rw [integral_add (integrable_const _) (hTsq_int.const_mul _), integral_const,
        integral_const_mul, integral_indicator (hEm n).compl, setIntegral_const, probReal_univ,
        one_smul, smul_eq_mul, mul_comm ((P n).real _)]
      have h1 : (2 * α)⁻¹ * ∫ ω, ‖T n ω‖ ^ 2 ∂P n ≤ M₂ / (2 * α) := by
        rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (hT_sq_int_le n) (by positivity)
      linarith
    linarith
  dsimp only [T, c_t, U'] at hS'_diff_zero
  simpa [S'] using hS'_diff_zero.add hTExp_tendsto

/-- **McLeish's optional-quadratic-variation martingale central limit theorem (characteristic
integral form)**: let `ξ` be a real square-integrable martingale difference array on probability
spaces `(P n)`. If `∫ ω, rowMaxAbs ξ k n ω ^ 2 ∂P n` is uniformly bounded in `n`,
`rowMaxAbs ξ k n` converges to `0` in `(P n)`-probability, and `rowOptionalQuadVar ξ k n`
converges to `v : ℝ≥0` in `(P n)`-probability, then for every `t : ℝ`,
`∫ ω, exp (I * t * ∑_{j < k n} ξ n j ω) ∂P n → exp (-v * t^2 / 2)`. -/
theorem IsMartingaleDiffArray.tendsto_integral_exp_I_mul_sum_of_optionalQuadVar
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0}
    (hξ : IsMartingaleDiffArray ξ ℱ k P)
    (hmax_sq : ∃ B : ℝ, ∀ n, ∫ ω, rowMaxAbs ξ k n ω ^ 2 ∂P n ≤ B)
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ rowMaxAbs ξ k n ω}) atTop (𝓝 0))
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |rowOptionalQuadVar ξ k n ω - (v : ℝ)|}) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n ↦ ∫ ω, Complex.exp (Complex.I * t * ∑ j ∈ Finset.range (k n), ξ n j ω) ∂P n)
      atTop (𝓝 (Complex.exp (-(v : ℝ) * t ^ 2 / 2))) := by
  obtain ⟨B₀, hB₀⟩ := hmax_sq
  let K : ℝ := (v : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  let ξ' : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    (if ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K then 1 else 0) * ξ n j ω
  obtain ⟨hξ', M₂, hM₂_nn, hT_mem, hT_sq_int_le, hT_int_one⟩ :=
    stopped_mcleishProd_bounds (ξ' := ξ') hξ (le_max_left 0 B₀) hK_pos
      (fun n ↦ (hB₀ n).trans (le_max_right 0 B₀)) (fun _ _ _ ↦ rfl) t
  have hξ'_le_ξ (n j : ℕ) (ω : Ω n) : |ξ' n j ω| ≤ |ξ n j ω| := by
    dsimp only [ξ']; rw [abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    by_cases hω : ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K <;> simp [hω]
  let A : (n : ℕ) → Set (Ω n) := fun n ↦ {ω | rowOptionalQuadVar ξ k n ω ≤ K}
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    (stronglyMeasurable_rowOptionalQuadVar
      (fun _ hj ↦ hξ.stronglyMeasurable_ambient n hj)).measurable measurableSet_Iic
  have hA_compl_prob : Tendsto (fun n ↦ (P n).real (A n)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hV_prob 1 zero_lt_one)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, A, K] at hω
    change 1 ≤ |rowOptionalQuadVar ξ k n ω - (v : ℝ)|
    exact le_abs.mpr (Or.inl (by linarith))
  have hξ'_eq_on_A (n : ℕ) {ω : Ω n} (hω : ω ∈ A n) {j : ℕ} (hj : j < k n) :
      ξ' n j ω = ξ n j ω := by
    dsimp only [ξ']
    rw [ite_eq_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.le)
      fun _ _ _ ↦ sq_nonneg _).trans hω), one_mul]
  have hU'_eq (n : ℕ) (ω : Ω n) (hω : ω ∈ A n) :
      rowOptionalQuadVar ξ' k n ω = rowOptionalQuadVar ξ k n ω := by
    simp only [rowOptionalQuadVar_def]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hξ'_eq_on_A n hω (Finset.mem_range.mp hj)]
  have hS'_tendsto := tendsto_integral_exp_stopped_of_mcleishProd hK_pos hM₂_nn hξ hξ' hξ'_le_ξ
    hU'_eq hA_compl_prob hmax_prob hV_prob hT_mem hT_sq_int_le hT_int_one
  let S_row : (n : ℕ) → Ω n → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω
  let S' : (n : ℕ) → Ω n → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ' n j ω
  have hS_sm (n : ℕ) : StronglyMeasurable (S_row n) :=
    Finset.stronglyMeasurable_fun_sum _ fun _ hj ↦
      hξ.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)
  have hS'_sm (n : ℕ) : StronglyMeasurable (S' n) :=
    Finset.stronglyMeasurable_fun_sum _ fun _ hj ↦
      hξ'.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)
  have hdiff_S : Tendsto (fun n ↦
      (∫ ω, Complex.exp (Complex.I * t * (S_row n ω : ℂ)) ∂P n) -
        ∫ ω, Complex.exp (Complex.I * t * (S' n ω : ℂ)) ∂P n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hA_compl_prob.const_mul (2 : ℝ))
    have hintS := integrable_exp_I_mul (μ := P n) (hS_sm n) t
    have hintS' := integrable_exp_I_mul (μ := P n) (hS'_sm n) t
    rw [← integral_sub hintS hintS']
    refine (norm_integral_le_integral_norm _).trans ?_
    let dom : Ω n → ℝ := (A n)ᶜ.indicator (fun _ ↦ 2)
    have hdom_int : Integrable dom (P n) :=
      (integrable_const (2 : ℝ)).integrableOn.integrable_indicator (hAm n).compl
    refine (integral_mono (hintS.sub hintS').norm hdom_int fun ω ↦ ?_).trans_eq ?_
    · dsimp only [dom, Pi.sub_apply]
      by_cases hω : ω ∈ A n
      · have hS_eq : S' n ω = S_row n ω :=
          Finset.sum_congr rfl fun j hj ↦ hξ'_eq_on_A n hω (Finset.mem_range.mp hj)
        simp [not_not_intro hω, hS_eq]
      · have hc : ω ∈ (A n)ᶜ := hω
        rw [Set.indicator_of_mem hc]
        have hn1 : ‖Complex.exp (Complex.I * t * (S_row n ω : ℂ))‖ = 1 := by
          rw [show Complex.I * t * (S_row n ω : ℂ) = (t * S_row n ω : ℝ) * Complex.I by
            push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
        have hn2 : ‖Complex.exp (Complex.I * t * (S' n ω : ℂ))‖ = 1 := by
          rw [show Complex.I * t * (S' n ω : ℂ) = (t * S' n ω : ℝ) * Complex.I by
            push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
        exact (norm_sub_le _ _).trans (by linarith)
    · rw [integral_indicator (hAm n).compl, setIntegral_const, smul_eq_mul, mul_comm]
  simpa [S_row, S'] using hdiff_S.add hS'_tendsto

/-- **McLeish's optional-quadratic-variation martingale CLT (`charFun` exponential form)**: under
the hypotheses of `IsMartingaleDiffArray.tendsto_integral_exp_I_mul_sum_of_optionalQuadVar`, the
characteristic functions of the row sums converge pointwise to `t ↦ exp (-v * t^2 / 2)`. -/
theorem IsMartingaleDiffArray.tendsto_charFun_sum_exp_of_optionalQuadVar
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0}
    (hξ : IsMartingaleDiffArray ξ ℱ k P)
    (hmax_sq : ∃ B : ℝ, ∀ n, ∫ ω, rowMaxAbs ξ k n ω ^ 2 ∂P n ≤ B)
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ rowMaxAbs ξ k n ω}) atTop (𝓝 0))
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |rowOptionalQuadVar ξ k n ω - (v : ℝ)|}) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n ↦ charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω)) t)
      atTop (𝓝 (Complex.exp (-(v : ℝ) * t ^ 2 / 2))) := by
  refine (hξ.tendsto_integral_exp_I_mul_sum_of_optionalQuadVar hmax_sq hmax_prob hV_prob t).congr
    fun n ↦ ?_
  have hmeas : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω) (P n) :=
    Finset.aemeasurable_fun_sum _ fun _ hj ↦ (hξ.memLp n (Finset.mem_range.mp hj)).aemeasurable
  rw [charFun_apply_real, integral_map hmeas (by fun_prop)]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring_nf)

/-- **McLeish's optional-quadratic-variation martingale CLT (`charFun (gaussianReal 0 v)`
form)**. -/
theorem IsMartingaleDiffArray.tendsto_charFun_sum_of_optionalQuadVar
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0}
    (hξ : IsMartingaleDiffArray ξ ℱ k P)
    (hmax_sq : ∃ B : ℝ, ∀ n, ∫ ω, rowMaxAbs ξ k n ω ^ 2 ∂P n ≤ B)
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ rowMaxAbs ξ k n ω}) atTop (𝓝 0))
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |rowOptionalQuadVar ξ k n ω - (v : ℝ)|}) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n ↦ charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω)) t)
      atTop (𝓝 (charFun (gaussianReal 0 v) t)) := by
  have hgauss : charFun (gaussianReal 0 v) t = Complex.exp (-(v : ℝ) * t ^ 2 / 2) := by
    rw [charFun_gaussianReal]; simp [neg_div]
  rw [hgauss]
  exact hξ.tendsto_charFun_sum_exp_of_optionalQuadVar hmax_sq hmax_prob hV_prob t

/-- **McLeish's optional-quadratic-variation martingale CLT (`ProbabilityMeasure` weak-convergence
form)**: under uniform `L²` boundedness and in-probability negligibility of `rowMaxAbs ξ k n` and
in-probability convergence of `rowOptionalQuadVar ξ k n` to `v : ℝ≥0`, the pushforward probability
laws of `∑_{j < k n} ξ n j` converge weakly to `gaussianReal 0 v`. -/
theorem IsMartingaleDiffArray.tendsto_probabilityMeasure_map_sum_of_optionalQuadVar
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0}
    (hξ : IsMartingaleDiffArray ξ ℱ k P)
    (hmax_sq : ∃ B : ℝ, ∀ n, ∫ ω, rowMaxAbs ξ k n ω ^ 2 ∂P n ≤ B)
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ rowMaxAbs ξ k n ω}) atTop (𝓝 0))
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |rowOptionalQuadVar ξ k n ω - (v : ℝ)|}) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨(P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω), inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 v, inferInstance⟩) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦
    hξ.tendsto_charFun_sum_of_optionalQuadVar hmax_sq hmax_prob hV_prob t

/-- **McLeish's optional-quadratic-variation martingale central limit theorem
(`TendstoInDistribution` form)**: let `ξ` be a real square-integrable martingale difference array
on probability spaces `(P n)`. If `∫ ω, rowMaxAbs ξ k n ω ^ 2 ∂P n` is uniformly bounded,
`rowMaxAbs ξ k n` converges to `0` in `(P n)`-probability, and `rowOptionalQuadVar ξ k n`
converges to `v : ℝ≥0` in `(P n)`-probability, then `∑_{j < k n} ξ n j` converges in distribution
to any random variable `Z` with law `gaussianReal 0 v`. -/
theorem IsMartingaleDiffArray.tendstoInDistribution_sum_of_optionalQuadVar
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {v : ℝ≥0}
    (hξ : IsMartingaleDiffArray ξ ℱ k P)
    (hmax_sq : ∃ B : ℝ, ∀ n, ∫ ω, rowMaxAbs ξ k n ω ^ 2 ∂P n ≤ B)
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ rowMaxAbs ξ k n ω}) atTop (𝓝 0))
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |rowOptionalQuadVar ξ k n ω - (v : ℝ)|}) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω) atTop Z P P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ Finset.aemeasurable_fun_sum _ fun _ hj ↦
      (hξ.memLp n (Finset.mem_range.mp hj)).aemeasurable) hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq]
  exact hξ.tendsto_charFun_sum_of_optionalQuadVar hmax_sq hmax_prob hV_prob t

/-- **One-indexed `Finset.Icc 1 (m n)` McLeish optional-quadratic-variation martingale central
limit theorem**: for filtrations `ℱ n : Filtration ℕ (mΩ n)` and differences `Δ n j` (`1 ≤ j ≤ m n`)
that are strongly `ℱ n j`-measurable, belong to `L²(P n)`, and have `ℱ n (j - 1)`-conditional
expectation `0` a.e., uniform `L²` boundedness and in-probability negligibility of the maximum jump
over `Finset.Icc 1 (m n)` together with convergence in probability of
`∑ j ∈ Finset.Icc 1 (m n), Δ n j ω ^ 2` to `v : ℝ≥0` imply distributional convergence of
`∑ j ∈ Finset.Icc 1 (m n), Δ n j` to `Z` with law `gaussianReal 0 v`. -/
theorem tendstoInDistribution_sum_Icc_one_of_optionalQuadVar
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {m : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {v : ℝ≥0} {Δ : (n : ℕ) → ℕ → Ω n → ℝ}
    (hΔ_meas : ∀ n j, 1 ≤ j → j ≤ m n → StronglyMeasurable[ℱ n j] (Δ n j))
    (hΔ_mem : ∀ n j, 1 ≤ j → j ≤ m n → MemLp (Δ n j) 2 (P n))
    (hΔ_cond : ∀ n j, 1 ≤ j → j ≤ m n → (P n)[Δ n j | ℱ n (j - 1)] =ᵐ[P n] 0)
    (hmax_sq : ∃ B : ℝ, ∀ n,
      ∫ ω, ((Finset.Icc 1 (m n)).fold max 0 (fun j ↦ |Δ n j ω|)) ^ 2 ∂P n ≤ B)
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real
        {ω | ε ≤ (Finset.Icc 1 (m n)).fold max 0 (fun j ↦ |Δ n j ω|)}) atTop (𝓝 0))
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real
        {ω | ε ≤ |(∑ j ∈ Finset.Icc 1 (m n), Δ n j ω ^ 2) - (v : ℝ)|}) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.Icc 1 (m n), Δ n j ω) atTop Z P P' := by
  let ξ : (n : ℕ) → ℕ → Ω n → ℝ := fun n j' ω ↦ Δ n (j' + 1) ω
  have hIcc_eq (q : ℕ) :
      Finset.Icc 1 q = (Finset.range q).map ⟨fun j' ↦ j' + 1, add_left_injective 1⟩ := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
  have hmax_eq (n : ℕ) (ω : Ω n) :
      (Finset.Icc 1 (m n)).fold max 0 (fun j ↦ |Δ n j ω|) = rowMaxAbs ξ m n ω := by
    rw [hIcc_eq (m n), Finset.fold_map, rowMaxAbs_def]; rfl
  have hV_eq (n : ℕ) (ω : Ω n) :
      (∑ j ∈ Finset.Icc 1 (m n), Δ n j ω ^ 2) = rowOptionalQuadVar ξ m n ω := by
    rw [hIcc_eq (m n), Finset.sum_map, rowOptionalQuadVar_def]; rfl
  have hsum_eq : (fun n ω ↦ ∑ j ∈ Finset.Icc 1 (m n), Δ n j ω) =
      fun n ω ↦ ∑ j' ∈ Finset.range (m n), ξ n j' ω := by
    ext n ω; rw [hIcc_eq (m n), Finset.sum_map]; rfl
  have hmda : IsMartingaleDiffArray ξ ℱ m P :=
    isMartingaleDiffArray_iff.mpr fun n j' hj' ↦ by
      have h1 : 1 ≤ j' + 1 := Nat.succ_pos j'
      have hm : j' + 1 ≤ m n := Nat.succ_le_of_lt hj'
      exact ⟨hΔ_meas n (j' + 1) h1 hm, hΔ_mem n (j' + 1) h1 hm,
        (hΔ_mem n (j' + 1) h1 hm).integrable one_le_two,
        by simpa using hΔ_cond n (j' + 1) h1 hm⟩
  obtain ⟨B, hB⟩ := hmax_sq
  rw [hsum_eq]
  exact hmda.tendstoInDistribution_sum_of_optionalQuadVar
    ⟨B, fun n ↦ by simpa only [← hmax_eq n] using hB n⟩
    (fun ε hε ↦ (hmax_prob ε hε).congr fun n ↦ by simp_rw [hmax_eq n])
    (fun ε hε ↦ (hV_prob ε hε).congr fun n ↦ by simp_rw [hV_eq n]) hZ

end McLeishOptionalCLT

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma rademacherShiftedArray_props :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
    let ℱ : Filtration ℕ inferInstance := Filtration.natural (fun m (ω : ℕ → ℝ) ↦ ω m)
      fun m ↦ (measurable_pi_apply m).stronglyMeasurable
    let ξ₀ : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n j ω ↦ (√((n : ℝ) + 1))⁻¹ * ω (j + 1)
    (∀ m, MeasurePreserving (fun ω : ℕ → ℝ ↦ ω m) P TauCeti.Probability.rademacherMeasure) ∧
      (∀ m, ∀ᵐ ω ∂P, |ω m| = 1) ∧
      (∀ m, ∀ᵐ ω ∂P, ω m ^ 2 = 1) ∧
      IsMartingaleDiffArray ξ₀ (fun _ ↦ ℱ) (fun n ↦ n + 1) (fun _ ↦ P) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun m ω ↦ ω m
  have hX_sm (m : ℕ) : StronglyMeasurable (X m) := (measurable_pi_apply m).stronglyMeasurable
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hmp (m : ℕ) : MeasurePreserving (X m) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) m
  have habs (m : ℕ) : ∀ᵐ ω ∂P, |ω m| = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp m).map_eq).mono
      fun _ hω ↦ by rcases hω with h | h <;> simp [X, h]
  have hsq (m : ℕ) : ∀ᵐ ω ∂P, ω m ^ 2 = 1 :=
    (habs m).mono fun _ hω ↦ by rw [← sq_abs, hω, one_pow]
  have hmean (m : ℕ) : ∫ ω, X m ω ∂P = 0 := by
    have hm := integral_map (μ := P) (φ := X m) (measurable_pi_apply m).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp m).map_eq] at hm
    exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  let ℱ : Filtration ℕ inferInstance := Filtration.natural X hX_sm
  let ξ₀ : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n j ω ↦ (√((n : ℝ) + 1))⁻¹ * X (j + 1) ω
  have hmda : IsMartingaleDiffArray ξ₀ (fun _ ↦ ℱ) (fun n ↦ n + 1) (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun n j _ ↦ by
      have hsm1 : StronglyMeasurable[ℱ (j + 1)] (X (j + 1)) :=
        ((comap_measurable (X (j + 1))).mono (le_iSup₂ (f := fun i (_ : i ≤ j + 1) ↦
          MeasurableSpace.comap (X i) inferInstance) (j + 1) le_rfl) le_rfl).stronglyMeasurable
      have hX_mem : MemLp (X (j + 1)) 2 P :=
        (memLp_two_iff_integrable_sq (hX_sm (j + 1)).aestronglyMeasurable).mpr
          ((integrable_const (1 : ℝ)).congr ((hsq (j + 1)).mono fun _ h ↦ h.symm))
      have hcondX : P[X (j + 1) | ℱ j] =ᵐ[P] 0 :=
        (hind.condExp_natural_ae_eq_of_lt hX_sm (Nat.lt_succ_self j)).trans
          (by simp only [hmean (j + 1)]; rfl)
      refine ⟨hsm1.const_mul _, hX_mem.const_mul _, (hX_mem.integrable one_le_two).const_mul _, ?_⟩
      filter_upwards [condExp_smul (μ := P) (√((n : ℝ) + 1))⁻¹ (X (j + 1)) (ℱ j), hcondX]
        with ω h1 h2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
      change P[(√((n : ℝ) + 1))⁻¹ • X (j + 1) | ℱ j] ω = 0
      rw [h1, h2, mul_zero]
  exact ⟨hmp, habs, hsq, hmda⟩

/-- **Rademacher non-vacuity witness at `v = 1`**: on the infinite Rademacher product space
`ℕ → ℝ`, the standardized coordinate array `ξ n j ω = (√(n + 1))⁻¹ * ω (j + 1)` (`k n = n + 1`)
is a genuinely non-constant square-integrable martingale difference array satisfying all hypotheses
of `IsMartingaleDiffArray.tendstoInDistribution_sum_of_optionalQuadVar` with `v = 1`, and its row
sums converge in distribution to `gaussianReal 0 1`. -/
theorem exists_mcleishOptional_rademacher_witness :
    Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧
      ∃ (P : ProbabilityMeasure (ℕ → ℝ)) (ℱ : Filtration ℕ inferInstance) (k : ℕ → ℕ)
        (ξ : ℕ → ℕ → (ℕ → ℝ) → ℝ),
        (∀ n, 0 < k n ∧ ∀ j < k n, ∃ ω₁ ω₂ : ℕ → ℝ, ξ n j ω₁ ≠ ξ n j ω₂) ∧
        IsMartingaleDiffArray ξ (fun _ ↦ ℱ) k (fun _ ↦ (P : Measure (ℕ → ℝ))) ∧
        (∃ B : ℝ, ∀ n, ∫ ω, rowMaxAbs ξ k n ω ^ 2 ∂(P : Measure (ℕ → ℝ)) ≤ B) ∧
        (∀ ε : ℝ, 0 < ε →
          Tendsto (fun n ↦ (P : Measure (ℕ → ℝ)).real {ω | ε ≤ rowMaxAbs ξ k n ω})
            atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε →
          Tendsto (fun n ↦ (P : Measure (ℕ → ℝ)).real
            {ω | ε ≤ |rowOptionalQuadVar ξ k n ω - 1|}) atTop (𝓝 0)) ∧
        TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω) atTop (id : ℝ → ℝ)
          (fun _ ↦ (P : Measure (ℕ → ℝ))) (gaussianReal 0 1) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let ℱ : Filtration ℕ inferInstance :=
    Filtration.natural (fun m (ω : ℕ → ℝ) ↦ ω m) fun m ↦ (measurable_pi_apply m).stronglyMeasurable
  let k : ℕ → ℕ := fun n ↦ n + 1
  let ξ : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n j ω ↦ (√((n : ℝ) + 1))⁻¹ * ω (j + 1)
  obtain ⟨_, habs, hsq, hmda⟩ := rademacherShiftedArray_props
  have hU_ae (n : ℕ) : rowOptionalQuadVar ξ k n =ᵐ[P] fun _ ↦ 1 := by
    have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P, ξ n j.val ω ^ 2 = ((n : ℝ) + 1)⁻¹ := fun j ↦
      (hsq (j.val + 1)).mono fun ω hω ↦ by
        dsimp only [ξ]; rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), hω, mul_one]
    filter_upwards [eventually_all.mpr hall] with ω hω
    rw [rowOptionalQuadVar_def]
    calc ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2
        = ∑ _ ∈ Finset.range (n + 1), ((n : ℝ) + 1)⁻¹ :=
          Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
      _ = 1 := by simp; field_simp
  have hmax_ae (n : ℕ) : rowMaxAbs ξ k n =ᵐ[P] fun _ ↦ (√((n : ℝ) + 1))⁻¹ := by
    have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P, |ξ n j.val ω| = (√((n : ℝ) + 1))⁻¹ := fun j ↦
      (habs (j.val + 1)).mono fun ω hω ↦ by
        dsimp only [ξ]
        rw [abs_mul, abs_of_pos (by positivity : 0 < (√((n : ℝ) + 1))⁻¹), hω, mul_one]
    filter_upwards [eventually_all.mpr hall] with ω hω
    refine le_antisymm (rowMaxAbs_le_iff.mpr ⟨by positivity, fun j hj ↦ (hω ⟨j, hj⟩).le⟩) ?_
    have h0 : 0 < k n := Nat.succ_pos n
    exact (hω ⟨0, h0⟩).symm.trans_le (abs_le_rowMaxAbs ξ k n h0 ω)
  have hmax_sq : ∃ B : ℝ, ∀ n, ∫ ω, rowMaxAbs ξ k n ω ^ 2 ∂P ≤ B := ⟨1, fun n ↦ by
    have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have heq : ∫ ω, rowMaxAbs ξ k n ω ^ 2 ∂P = ((n : ℝ) + 1)⁻¹ := by
      have hae : (fun ω ↦ rowMaxAbs ξ k n ω ^ 2) =ᵐ[P] fun _ ↦ ((n : ℝ) + 1)⁻¹ :=
        (hmax_ae n).mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω, inv_pow, Real.sq_sqrt hn1]
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    rw [heq]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ rowMaxAbs ξ k n ω}) atTop (𝓝 0) := fun ε hε ↦ by
    have hsqrt : Tendsto (fun n : ℕ ↦ (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine tendsto_const_nhds.congr' ((hsqrt.eventually (gt_mem_nhds hε)).mono fun n hn ↦ ?_)
    dsimp only
    rw [measureReal_congr (t := ∅) ((hmax_ae n).mono fun _ hω ↦ by
      dsimp only at hω; simp [hω, not_le_of_gt hn]), measureReal_empty]
  have hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |rowOptionalQuadVar ξ k n ω - 1|}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_const_nhds.congr fun n ↦ by
      rw [measureReal_congr (t := ∅) ((hU_ae n).mono fun _ hω ↦ by
        dsimp only at hω; simp [hω, not_le_of_gt hε]), measureReal_empty]
  have hnonconst (n : ℕ) : 0 < k n ∧ ∀ j < k n, ∃ ω₁ ω₂ : ℕ → ℝ, ξ n j ω₁ ≠ ξ n j ω₂ :=
    ⟨Nat.succ_pos n, fun _ _ ↦ ⟨fun _ ↦ 1, fun _ ↦ -1, fun h ↦ by
      have hpos : (0 : ℝ) < (√((n : ℝ) + 1))⁻¹ := by positivity
      dsimp only [ξ] at h; nlinarith⟩⟩
  have hclt := hmda.tendstoInDistribution_sum_of_optionalQuadVar (v := 1) hmax_sq hmax_prob
    (by simpa using hV_prob) (HasLaw.id (μ := gaussianReal 0 1))
  exact ⟨inferInstance, inferInstance, ⟨P, inferInstance⟩, ℱ, k, ξ, hnonconst, hmda, hmax_sq,
    hmax_prob, hV_prob, hclt⟩

/-- **Random-scale Bernoulli `{0, 2}` mixture sharpness witness**: on `ℕ → ℝ` equipped with the
infinite Rademacher product measure, scaling the standardized differences `ω (j + 1)` by the
initial predictable factor `σ ω = if 0 < ω 0 then √2 else 0` produces a square-integrable
martingale difference array satisfying uniform `L²` boundedness and in-probability negligibility of
`rowMaxAbs` as well as unit unconditional variance `∫ ω, rowOptionalQuadVar ζ k n ω ∂P = 1` for
every `n`, yet `rowOptionalQuadVar` fails to converge in probability to any deterministic constant
`c : ℝ` and the row sums do not converge in distribution to `gaussianReal 0 1`. -/
theorem exists_mcleishOptional_nonconst_quadVar_not_gaussianReal_std :
    Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧
      ∃ (P : ProbabilityMeasure (ℕ → ℝ)) (ℱ : Filtration ℕ inferInstance) (k : ℕ → ℕ)
        (ζ : ℕ → ℕ → (ℕ → ℝ) → ℝ),
        IsMartingaleDiffArray ζ (fun _ ↦ ℱ) k (fun _ ↦ (P : Measure (ℕ → ℝ))) ∧
        (∃ B : ℝ, ∀ n, ∫ ω, rowMaxAbs ζ k n ω ^ 2 ∂(P : Measure (ℕ → ℝ)) ≤ B) ∧
        (∀ ε : ℝ, 0 < ε →
          Tendsto (fun n ↦ (P : Measure (ℕ → ℝ)).real {ω | ε ≤ rowMaxAbs ζ k n ω})
            atTop (𝓝 0)) ∧
        (∀ n, ∫ ω, rowOptionalQuadVar ζ k n ω ∂(P : Measure (ℕ → ℝ)) = 1) ∧
        (∀ c : ℝ, ¬ Tendsto (fun n ↦ (P : Measure (ℕ → ℝ)).real
          {ω | (1 / 2 : ℝ) ≤ |rowOptionalQuadVar ζ k n ω - c|}) atTop (𝓝 0)) ∧
        ¬ TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), ζ n j ω) atTop (id : ℝ → ℝ)
          (fun _ ↦ (P : Measure (ℕ → ℝ))) (gaussianReal 0 1) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let ℱ : Filtration ℕ inferInstance :=
    Filtration.natural (fun m (ω : ℕ → ℝ) ↦ ω m) fun m ↦ (measurable_pi_apply m).stronglyMeasurable
  let k : ℕ → ℕ := fun n ↦ n + 1
  let σ : (ℕ → ℝ) → ℝ := fun ω ↦ if 0 < ω 0 then √2 else 0
  let ξ₀ : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n j ω ↦ (√((n : ℝ) + 1))⁻¹ * ω (j + 1)
  let ζ : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n j ω ↦ σ ω * ξ₀ n j ω
  obtain ⟨hmp, habs, hsq, hξ₀_mda⟩ := rademacherShiftedArray_props
  have hσ_sm0 : StronglyMeasurable[ℱ 0] σ := by
    have hX0_sm : StronglyMeasurable[ℱ 0] (fun ω : ℕ → ℝ ↦ ω 0) :=
      ((comap_measurable (fun ω : ℕ → ℝ ↦ ω 0)).mono (le_iSup₂ (f := fun i (_ : i ≤ 0) ↦
        MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance) 0 le_rfl)
          le_rfl).stronglyMeasurable
    have hs : MeasurableSet[ℱ 0] {ω : ℕ → ℝ | 0 < ω 0} := hX0_sm.measurable measurableSet_Ioi
    have heq : σ = {ω : ℕ → ℝ | 0 < ω 0}.indicator (fun _ ↦ √2) := by
      ext ω; by_cases hω : 0 < ω 0 <;> simp [σ, hω]
    rw [heq]; exact (@stronglyMeasurable_const _ _ (ℱ 0) _ _).indicator hs
  have hσ_abs (ω : ℕ → ℝ) : |σ ω| ≤ √2 := by
    by_cases hω : 0 < ω 0 <;> simp [σ, hω, abs_of_nonneg (Real.sqrt_nonneg 2), Real.sqrt_nonneg 2]
  have hmda : IsMartingaleDiffArray ζ (fun _ ↦ ℱ) k (fun _ ↦ P) :=
    hξ₀_mda.bdd_mul (fun _ j _ ↦ hσ_sm0.mono (ℱ.mono (Nat.zero_le j)))
      (fun _ _ _ ↦ ⟨√2, hσ_abs⟩)
  have hmax_le_ae (n : ℕ) : ∀ᵐ ω ∂P, rowMaxAbs ζ k n ω ≤ √2 * (√((n : ℝ) + 1))⁻¹ := by
    have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P, |ω (j.val + 1)| = 1 := fun j ↦ habs (j.val + 1)
    filter_upwards [eventually_all.mpr hall] with ω hω
    rw [rowMaxAbs_le_iff]
    refine ⟨by positivity, fun j hj ↦ ?_⟩
    dsimp only [ζ, ξ₀]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (√((n : ℝ) + 1))⁻¹), hω ⟨j, hj⟩, mul_one]
    exact mul_le_mul_of_nonneg_right (hσ_abs ω) (by positivity)
  have hmax_sq : ∃ B : ℝ, ∀ n, ∫ ω, rowMaxAbs ζ k n ω ^ 2 ∂P ≤ B := ⟨2, fun n ↦ by
    have hsq_int : Integrable (fun ω ↦ rowMaxAbs ζ k n ω ^ 2) P :=
      integrable_sq_rowMaxAbs (P := fun _ ↦ P) (fun _ hj ↦ hmda.stronglyMeasurable_ambient n hj)
        (fun _ hj ↦ hmda.memLp n hj)
    refine (integral_mono_ae hsq_int (integrable_const (2 : ℝ)) ?_).trans_eq (by simp)
    filter_upwards [hmax_le_ae n] with ω hω
    calc rowMaxAbs ζ k n ω ^ 2
        ≤ (√2 * (√((n : ℝ) + 1))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (rowMaxAbs_nonneg ζ k n ω) hω 2
      _ = 2 * ((n : ℝ) + 1)⁻¹ := by
          rw [mul_pow, Real.sq_sqrt zero_le_two, inv_pow, Real.sq_sqrt (by positivity)]
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) zero_le_two
      _ = 2 := mul_one 2⟩
  have hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ rowMaxAbs ζ k n ω}) atTop (𝓝 0) := fun ε hε ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ √2 * (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).const_mul √2
    refine tendsto_const_nhds.congr' ((hlim.eventually (gt_mem_nhds hε)).mono fun n hn ↦ ?_)
    dsimp only
    rw [measureReal_congr (t := ∅) ((hmax_le_ae n).mono fun _ hω ↦ by
      simp [not_le_of_gt (hω.trans_lt hn)]), measureReal_empty]
  have hU_ae (n : ℕ) : rowOptionalQuadVar ζ k n =ᵐ[P] fun ω ↦ σ ω ^ 2 := by
    have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P, ω (j.val + 1) ^ 2 = 1 := fun j ↦ hsq (j.val + 1)
    filter_upwards [eventually_all.mpr hall] with ω hω
    rw [rowOptionalQuadVar_def]
    calc ∑ j ∈ Finset.range (k n), ζ n j ω ^ 2
        = ∑ _ ∈ Finset.range (n + 1), σ ω ^ 2 * ((n : ℝ) + 1)⁻¹ :=
          Finset.sum_congr rfl fun j hj ↦ by
            dsimp only [ζ, ξ₀]
            rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
              hω ⟨j, Finset.mem_range.mp hj⟩, mul_one]
      _ = σ ω ^ 2 := by simp; field_simp
  let gσ : ℝ → ℝ := fun u ↦ (if 0 < u then √2 else 0) ^ 2
  have hU_mean (n : ℕ) : ∫ ω, rowOptionalQuadVar ζ k n ω ∂P = 1 := by
    rw [integral_congr_ae (hU_ae n)]
    change ∫ ω, gσ (ω 0) ∂P = 1
    have hg_meas : Measurable gσ := by
      have heq : gσ = (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ 2) := by
        ext u; by_cases hu : 0 < u <;> simp [gσ, hu, Real.sq_sqrt zero_le_two]
      rw [heq]; exact measurable_const.indicator measurableSet_Ioi
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hg_meas.aestronglyMeasurable,
      (hmp 0).map_eq, TauCeti.Probability.integral_rademacherMeasure]
    norm_num [gσ, Real.sq_sqrt zero_le_two]
  have hP_neg : P.real {ω | ω 0 ≤ 0} = 1 / 2 := by
    have heq : {ω : ℕ → ℝ | ω 0 ≤ 0} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Iic 0 := rfl
    rw [heq, Measure.real_def, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic,
      (hmp 0).map_eq, ← Measure.real_def, ← cdf_eq_real,
      TauCeti.Probability.cdf_rademacherMeasure]
    norm_num
  have hP_pos : P.real {ω | 0 < ω 0} = 1 / 2 := by
    have hcompl : {ω : ℕ → ℝ | 0 < ω 0} = {ω : ℕ → ℝ | ω 0 ≤ 0}ᶜ := by ext; simp [not_le]
    have hm : MeasurableSet {ω : ℕ → ℝ | ω 0 ≤ 0} := (measurable_pi_apply 0) measurableSet_Iic
    rw [hcompl, probReal_compl_eq_one_sub hm, hP_neg]; norm_num
  have hnot_prob (c : ℝ) :
      ¬ Tendsto (fun n ↦ P.real {ω | (1 / 2 : ℝ) ≤ |rowOptionalQuadVar ζ k n ω - c|})
        atTop (𝓝 0) := by
    intro hlim
    have hge (n : ℕ) :
        (1 / 2 : ℝ) ≤ P.real {ω | (1 / 2 : ℝ) ≤ |rowOptionalQuadVar ζ k n ω - c|} := by
      rw [measureReal_congr (t := {ω | (1 / 2 : ℝ) ≤ |σ ω ^ 2 - c|})
        ((hU_ae n).mono fun _ hω ↦ by dsimp only [Set.mem_ofPred_eq] at hω ⊢; rw [hω])]
      rcases le_or_gt c 1 with hc | hc
      · rw [← hP_pos]; refine measureReal_mono fun ω (hω : 0 < ω 0) ↦ ?_
        dsimp only [Set.mem_ofPred_eq, σ]
        rw [ite_eq_left hω, Real.sq_sqrt zero_le_two]
        exact le_abs.mpr (Or.inl (by linarith))
      · rw [← hP_neg]; refine measureReal_mono fun ω (hω : ω 0 ≤ 0) ↦ ?_
        dsimp only [Set.mem_ofPred_eq, σ]
        rw [ite_eq_right (not_lt_of_ge hω), zero_pow two_ne_zero]
        exact le_abs.mpr (Or.inr (by linarith))
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 (1 / 4) (by norm_num)).exists
    linarith [hge n]
  have hnot_clt :
      ¬ TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), ζ n j ω) atTop (id : ℝ → ℝ)
        (fun _ ↦ P) (gaussianReal 0 1) := by
    intro hclt
    let S_ζ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ζ n j ω
    have hcdf_lim := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
      (m := 0) (v := 1) one_ne_zero hclt.forall_aemeasurable
      (HasLaw.id (μ := gaussianReal 0 1))).mp hclt
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hcdf_lim).2 (1 / 10) (by norm_num)).exists
    have hbdd_range : BddAbove (Set.range fun x : ℝ ↦
        |P.real {ω | S_ζ n ω ≤ x} - cdf (gaussianReal 0 1) x|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact (abs_sub _ _).trans <| by
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (cdf_nonneg _ y)]
        linarith [measureReal_le_one (μ := P) (s := {ω | S_ζ n ω ≤ y}),
          cdf_le_one (gaussianReal 0 1) y]
    have hbdd (x : ℝ) :
        |P.real {ω | S_ζ n ω ≤ x} - cdf (gaussianReal 0 1) x| < 1 / 10 :=
      (le_csSup hbdd_range ⟨x, rfl⟩).trans_lt hn
    let δ : ℝ := √(2 * Real.pi) / 10
    have hδ_pos : 0 < δ :=
      div_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num)
    have h_hi := (abs_lt.mp (hbdd δ)).2
    have h_lo := (abs_lt.mp (hbdd (-δ))).1
    have h_cdf_gap : cdf (gaussianReal 0 1) δ - cdf (gaussianReal 0 1) (-δ) ≤ 1 / 5 := by
      have h_lip := abs_cdf_gaussianReal_sub_le 0 (v := 1) one_ne_zero δ (-δ)
      have h_rhs : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * |δ - -δ| = 1 / 5 := by
        have hpos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        have habs : |δ - -δ| = 2 * δ := by
          rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
        rw [NNReal.coe_one, mul_one, habs]; dsimp only [δ]; field_simp [hpos.ne']; ring
      linarith [le_abs_self (cdf (gaussianReal 0 1) δ - cdf (gaussianReal 0 1) (-δ))]
    have h_prob_gap :
        (1 / 2 : ℝ) ≤ P.real {ω | S_ζ n ω ≤ δ} - P.real {ω | S_ζ n ω ≤ -δ} := by
      have hm_neg : MeasurableSet {ω : ℕ → ℝ | ω 0 ≤ 0} :=
        (measurable_pi_apply 0) measurableSet_Iic
      have hS_zero {ω : ℕ → ℝ} (hω : ω 0 ≤ 0) : S_ζ n ω = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by
          dsimp only [ζ, σ]; rw [ite_eq_right (not_lt_of_ge hω), zero_mul]
      have hdisj : Disjoint {ω | S_ζ n ω ≤ -δ} {ω : ℕ → ℝ | ω 0 ≤ 0} :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ by
          simp only [Set.mem_ofPred_eq] at h1 h2; rw [hS_zero h2] at h1; linarith
      have hsub : {ω | S_ζ n ω ≤ -δ} ∪ {ω : ℕ → ℝ | ω 0 ≤ 0} ⊆ {ω | S_ζ n ω ≤ δ} := by
        rintro ω (h1 | h2)
        · simp only [Set.mem_ofPred_eq] at h1 ⊢; linarith
        · simp only [Set.mem_ofPred_eq] at h2 ⊢; rw [hS_zero h2]; exact hδ_pos.le
      have h_un := measureReal_union hdisj hm_neg (measure_ne_top P _) (measure_ne_top P _)
      have h_mo := measureReal_mono hsub (measure_ne_top P _)
      linarith [hP_neg]
    linarith
  exact ⟨inferInstance, inferInstance, ⟨P, inferInstance⟩, ℱ, k, ζ, hmda, hmax_sq, hmax_prob,
    hU_mean, hnot_prob, hnot_clt⟩

end Witnesses

end ProbabilityTheory
