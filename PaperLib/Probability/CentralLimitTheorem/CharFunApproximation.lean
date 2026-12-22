module

public import PaperLib.Probability.CentralLimitTheorem.RademacherSeriesCLT

import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Characteristic-Function Stability, Filter-Indexed Lévy Continuity, and Double-Limit Transfer

Characteristic-function approximation toolkit for weak convergence across varying probability
spaces and countably generated index filters: perturbation bounds, filter-indexed Lévy continuity,
degenerate-safe Gaussian convergence, Billingsley Theorem 3.2 double-limit transfer, and active
`[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` and `ℝ`.

## Main declarations

* `ProbabilityTheory.norm_charFun_map_sub_le_measureReal`,
  `ProbabilityTheory.norm_charFun_map_sub_le_integral_norm_sub`,
  `ProbabilityTheory.norm_charFun_map_sub_le_sqrt_integral_sq`,
  `ProbabilityTheory.norm_charFun_map_real_sub_le_sqrt_integral_sq`,
  `ProbabilityTheory.tendsto_charFun_sub_of_tendstoInMeasure`,
  `ProbabilityTheory.tendsto_charFun_of_tendstoInMeasure`.
* `MeasureTheory.ProbabilityMeasure.tendsto_charFun_of_tendsto`,
  `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun_filter`,
  `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun_filter`,
  `MeasureTheory.TendstoInDistribution.tendsto_charFun_filter`,
  `MeasureTheory.TendstoInDistribution.of_tendsto_charFun_filter`,
  `MeasureTheory.tendstoInDistribution_iff_tendsto_charFun_filter`.
* `ProbabilityTheory.tendsto_gaussianReal_probabilityMeasure`,
  `ProbabilityTheory.tendsto_charFun_gaussianReal_of_tendsto`,
  `ProbabilityTheory.tendstoInDistribution_gaussianReal_of_tendsto`.
* `MeasureTheory.tendsto_charFun_of_doubleLimit`,
  `MeasureTheory.tendstoInDistribution_of_charFun_approx`,
  `MeasureTheory.tendstoInDistribution_of_integral_sq_doubleLimit`,
  `ProbabilityTheory.tendstoInDistribution_gaussianReal_of_integral_sq_approx`.
* `ProbabilityTheory.exists_doubleLimit_rademacher_tail_witness`,
  `ProbabilityTheory.exists_not_tendstoInDistribution_doubleLimit_without_tail_bound`.

## References

* Yasunari Hikima, Atsushi Iwasaki, Ken Umeno, *The reference distributions of Maurer's
  universal statistical test and its improved tests*, arXiv:2103.10660 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Characteristic-Function Stability under Perturbations -/

namespace ProbabilityTheory

section CharFunPerturbation

private lemma norm_cexp_inner_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y x t : E) :
    ‖Complex.exp (⟪y, t⟫ * Complex.I) - Complex.exp (⟪x, t⟫ * Complex.I)‖ ≤ ‖t‖ * ‖y - x‖ := by
  have hexp : Complex.exp (⟪y, t⟫ * Complex.I) - Complex.exp (⟪x, t⟫ * Complex.I) =
      Complex.exp (⟪x, t⟫ * Complex.I) * (Complex.exp (Complex.I * (⟪y - x, t⟫ : ℝ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; rw [inner_sub_left, Complex.ofReal_sub]; ring
  rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    (by simpa [Real.norm_eq_abs, mul_comm] using abs_real_inner_le_norm (y - x) t)

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

private lemma charFun_map_sub_eq_integral [IsFiniteMeasure P] [OpensMeasurableSpace E]
    {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (t : E) :
    charFun (P.map Y) t - charFun (P.map X) t =
      ∫ ω, (Complex.exp (⟪Y ω, t⟫ * Complex.I) - Complex.exp (⟪X ω, t⟫ * Complex.I)) ∂P := by
  have hcont : Continuous fun x : E ↦ Complex.exp (⟪x, t⟫ * Complex.I) := by fun_prop
  have h_int {Z : Ω → E} (hZ : AEMeasurable Z P) :
      Integrable (fun ω ↦ Complex.exp (⟪Z ω, t⟫ * Complex.I)) P :=
    Integrable.of_bound (hcont.measurable.comp_aemeasurable hZ).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [charFun_apply, charFun_apply, integral_map hY hcont.aestronglyMeasurable,
    integral_map hX hcont.aestronglyMeasurable, ← integral_sub (h_int hY) (h_int hX)]

/-- **Lipschitz-and-tail characteristic-function stability bound**: for `P`-a.e. measurable `X, Y`
and `0 ≤ ε`,
`‖charFun (P.map Y) t - charFun (P.map X) t‖ ≤ ‖t‖ * ε + 2 * P.real {ω | ε < ‖Y ω - X ω‖}`. -/
theorem norm_charFun_map_sub_le_measureReal [IsProbabilityMeasure P] [OpensMeasurableSpace E]
    {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {ε : ℝ} (hε : 0 ≤ ε)
    (t : E) :
    ‖charFun (P.map Y) t - charFun (P.map X) t‖ ≤
      ‖t‖ * ε + 2 * P.real {ω | ε < ‖Y ω - X ω‖} := by
  let f : Ω → ℂ := fun ω ↦ Complex.exp (⟪Y ω, t⟫ * Complex.I) - Complex.exp (⟪X ω, t⟫ * Complex.I)
  have hf_bdd (ω : Ω) : ‖f ω‖ ≤ 2 := (norm_sub_le _ _).trans <| by
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hf_int : Integrable f P := by
    have hcont : Continuous fun x : E ↦ Complex.exp (⟪x, t⟫ * Complex.I) := by fun_prop
    exact Integrable.of_bound (((hcont.measurable.comp_aemeasurable hY).sub
      (hcont.measurable.comp_aemeasurable hX)).aestronglyMeasurable) 2 (ae_of_all _ hf_bdd)
  let S : Set Ω := {ω | ε < ‖Y ω - X ω‖}; let S' : Set Ω := toMeasurable P S
  have hS'_meas : MeasurableSet S' := measurableSet_toMeasurable P S
  rw [charFun_map_sub_eq_integral hX hY t]
  calc ‖∫ ω, f ω ∂P‖ ≤ ∫ ω, ‖f ω‖ ∂P := norm_integral_le_integral_norm f
    _ = (∫ ω in S', ‖f ω‖ ∂P) + ∫ ω in S'ᶜ, ‖f ω‖ ∂P :=
        (integral_add_compl hS'_meas hf_int.norm).symm
    _ ≤ (∫ _ in S', (2 : ℝ) ∂P) + ∫ _ in S'ᶜ, (‖t‖ * ε) ∂P := add_le_add
        (setIntegral_mono_on hf_int.norm.integrableOn integrableOn_const hS'_meas
          fun ω _ ↦ hf_bdd ω)
        (setIntegral_mono_on hf_int.norm.integrableOn integrableOn_const hS'_meas.compl fun ω hω ↦
          (norm_cexp_inner_sub_le (Y ω) (X ω) t).trans (mul_le_mul_of_nonneg_left
            (not_lt.mp fun hlt ↦ hω (subset_toMeasurable P S hlt)) (norm_nonneg t)))
    _ = 2 * P.real S' + (‖t‖ * ε) * P.real S'ᶜ := by
        simp only [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ‖t‖ * ε + 2 * P.real S := by
        linarith [mul_le_of_le_one_right (mul_nonneg (norm_nonneg t) hε)
          (measureReal_le_one (μ := P) (s := S'ᶜ)),
          show P.real S' = P.real S by simp [Measure.real, S', measure_toMeasurable]]

/-- **$L^1$ characteristic-function stability bound**: on a finite measure space `(Ω, P)`,
`‖charFun (P.map Y) t - charFun (P.map X) t‖ ≤ ‖t‖ * ∫ ω, ‖Y ω - X ω‖ ∂P`. -/
theorem norm_charFun_map_sub_le_integral_norm_sub [IsFiniteMeasure P] [OpensMeasurableSpace E]
    {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hint : Integrable (fun ω ↦ ‖Y ω - X ω‖) P) (t : E) :
    ‖charFun (P.map Y) t - charFun (P.map X) t‖ ≤ ‖t‖ * ∫ ω, ‖Y ω - X ω‖ ∂P := by
  rw [charFun_map_sub_eq_integral hX hY t]
  exact (norm_integral_le_of_norm_le (hint.const_mul ‖t‖)
    (ae_of_all _ fun ω ↦ norm_cexp_inner_sub_le (Y ω) (X ω) t)).trans_eq (integral_const_mul ‖t‖ _)

/-- **$L^2$ characteristic-function stability bound**: on a probability space `(Ω, P)`,
`‖charFun (P.map Y) t - charFun (P.map X) t‖ ≤ ‖t‖ * Real.sqrt (∫ ω, ‖Y ω - X ω‖ ^ 2 ∂P)`. -/
theorem norm_charFun_map_sub_le_sqrt_integral_sq [IsProbabilityMeasure P] [OpensMeasurableSpace E]
    {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : MemLp (fun ω ↦ Y ω - X ω) 2 P) (t : E) :
    ‖charFun (P.map Y) t - charFun (P.map X) t‖ ≤
      ‖t‖ * Real.sqrt (∫ ω, ‖Y ω - X ω‖ ^ 2 ∂P) := by
  let g : Ω → ℝ := fun ω ↦ ‖Y ω - X ω‖
  have hg_int := hXY.norm.integrable one_le_two; have hg_sq := hXY.norm.integrable_sq
  let m : ℝ := ∫ ω, g ω ∂P
  have h_eq : ∫ ω, (g ω - m) ^ 2 ∂P = ∫ ω, g ω ^ 2 ∂P - m ^ 2 := by
    rw [show (fun ω ↦ (g ω - m) ^ 2) = fun ω ↦ (g ω ^ 2 - 2 * m * g ω) + m ^ 2 from by ext ω; ring,
      integral_add (f := fun ω ↦ g ω ^ 2 - 2 * m * g ω) (g := fun _ ↦ m ^ 2)
        (hg_sq.sub (hg_int.const_mul (2 * m))) (integrable_const _),
      integral_sub hg_sq (hg_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, g ω ^ 2 ∂P - 2 * m * m) + m ^ 2 = _; ring
  exact (norm_charFun_map_sub_le_integral_norm_sub hX hY hg_int t).trans <|
    mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
      (by linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg (g ω - m)])) (norm_nonneg t)

/-- Scalar (`E = ℝ`) specialization of `norm_charFun_map_sub_le_sqrt_integral_sq`. -/
theorem norm_charFun_map_real_sub_le_sqrt_integral_sq [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : MemLp (fun ω ↦ Y ω - X ω) 2 P) (t : ℝ) :
    ‖charFun (P.map Y) t - charFun (P.map X) t‖ ≤
      |t| * Real.sqrt (∫ ω, (Y ω - X ω) ^ 2 ∂P) := by
  simpa only [Real.norm_eq_abs, sq_abs] using norm_charFun_map_sub_le_sqrt_integral_sq hX hY hXY t

/-- If `Y i - X i → 0` in `P`-measure along `l`, then `charFun (P.map (Y i)) t -
charFun (P.map (X i)) t → 0` along `l`. -/
theorem tendsto_charFun_sub_of_tendstoInMeasure [IsProbabilityMeasure P] [OpensMeasurableSpace E]
    {ι : Type*} {l : Filter ι} {X Y : ι → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hXY : TendstoInMeasure P (fun i ω ↦ Y i ω - X i ω) l 0) (t : E) :
    Tendsto (fun i ↦ charFun (P.map (Y i)) t - charFun (P.map (X i)) t) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  let ε : ℝ := η / (4 * (‖t‖ + 1)); have hε_pos : 0 < ε := by positivity
  have h_prob : Tendsto (fun i ↦ P.real {ω | ε ≤ ‖Y i ω - X i ω‖}) l (𝓝 0) := by
    simpa only [Pi.zero_apply, sub_zero] using
      (tendstoInMeasure_iff_measureReal_norm.mp hXY) ε hε_pos
  filter_upwards [h_prob.eventually (gt_mem_nhds (by positivity : 0 < η / 4))] with i hi
  rw [dist_zero_right]
  have h_mono : P.real {ω | ε < ‖Y i ω - X i ω‖} ≤ P.real {ω | ε ≤ ‖Y i ω - X i ω‖} :=
    measureReal_mono fun _ (hω : ε < ‖Y i _ - X i _‖) ↦ hω.le
  have h_t_eps : ‖t‖ * ε ≤ η / 4 := by
    have h1 : ‖t‖ / (‖t‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [norm_nonneg t])
    have h_eq : ‖t‖ * ε = (‖t‖ / (‖t‖ + 1)) * (η / 4) := by
      dsimp [ε]; field_simp [show (‖t‖ + 1 : ℝ) ≠ 0 by positivity]
    nlinarith
  linarith [norm_charFun_map_sub_le_measureReal (hX i) (hY i) hε_pos.le t]

/-- Convergence in `P`-measure `X i → Z` along `l` implies pointwise convergence of characteristic
functions `charFun (P.map (X i)) t → charFun (P.map Z) t`. -/
theorem tendsto_charFun_of_tendstoInMeasure [IsProbabilityMeasure P] [OpensMeasurableSpace E]
    {ι : Type*} {l : Filter ι} {X : ι → Ω → E} {Z : Ω → E}
    (hX : ∀ i, AEMeasurable (X i) P) (hZ : AEMeasurable Z P)
    (hXZ : TendstoInMeasure P X l Z) (t : E) :
    Tendsto (fun i ↦ charFun (P.map (X i)) t) l (𝓝 (charFun (P.map Z) t)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact tendsto_charFun_sub_of_tendstoInMeasure (fun _ ↦ hZ) hX (by
    rw [tendstoInMeasure_iff_norm] at hXZ ⊢; simpa only [Pi.zero_apply, sub_zero] using hXZ) t

end CharFunPerturbation

end ProbabilityTheory

/-! ### 2. Filter-Indexed Lévy Continuity on `E` -/

namespace MeasureTheory

section FilterLevyContinuity

variable {ι Ω' E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Forward Lévy continuity for probability measures along an arbitrary filter `l`: weak
convergence `μ → μ₀` implies pointwise convergence of characteristic functions. -/
theorem ProbabilityMeasure.tendsto_charFun_of_tendsto [OpensMeasurableSpace E]
    {l : Filter ι} {μ : ι → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (h : Tendsto μ l (𝓝 μ₀)) (t : E) :
    Tendsto (fun i ↦ charFun (μ i) t) l (𝓝 (charFun μ₀ t)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at h
  simp_rw [charFun_eq_integral_innerProbChar]
  exact h (BoundedContinuousFunction.innerProbChar t)

/-- Convergence in distribution along an arbitrary filter `l` implies pointwise convergence of
characteristic functions of the pushforward laws. -/
theorem TendstoInDistribution.tendsto_charFun_filter [OpensMeasurableSpace E]
    {l : Filter ι} {X : (i : ι) → Ω i → E} {Z : Ω' → E}
    (h : TendstoInDistribution X l Z P P') (t : E) :
    Tendsto (fun i ↦ charFun ((P i).map (X i)) t) l (𝓝 (charFun (P'.map Z) t)) := by
  simpa only [Measure.coe_toProbabilityMeasure] using
    ProbabilityMeasure.tendsto_charFun_of_tendsto h.tendsto t

section Borel

variable [FiniteDimensional ℝ E] [BorelSpace E] {l : Filter ι} [l.IsCountablyGenerated]

/-- **Filter-indexed Lévy convergence theorem**: along any countably generated filter `l`, pointwise
convergence of characteristic functions implies weak convergence in `ProbabilityMeasure E`. -/
theorem ProbabilityMeasure.tendsto_of_tendsto_charFun_filter
    {μ : ι → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (h : ∀ t : E, Tendsto (fun i ↦ charFun (μ i) t) l (𝓝 (charFun μ₀ t))) :
    Tendsto μ l (𝓝 μ₀) :=
  tendsto_iff_seq_tendsto.mpr fun _ hu ↦
    ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ (h t).comp hu

/-- **Filter-indexed Lévy equivalence**: along any countably generated filter `l`, weak convergence
in `ProbabilityMeasure E` is equivalent to pointwise convergence of characteristic functions. -/
theorem ProbabilityMeasure.tendsto_iff_tendsto_charFun_filter
    {μ : ι → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E} :
    Tendsto μ l (𝓝 μ₀) ↔ ∀ t : E, Tendsto (fun i ↦ charFun (μ i) t) l (𝓝 (charFun μ₀ t)) :=
  ⟨fun h t ↦ ProbabilityMeasure.tendsto_charFun_of_tendsto h t,
    ProbabilityMeasure.tendsto_of_tendsto_charFun_filter⟩

/-- Pointwise convergence of characteristic functions along a countably generated filter `l` implies
convergence in distribution on a finite-dimensional real inner product Borel space `E`. -/
theorem TendstoInDistribution.of_tendsto_charFun_filter {X : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : AEMeasurable Z P')
    (h : ∀ t : E, Tendsto (fun i ↦ charFun ((P i).map (X i)) t) l (𝓝 (charFun (P'.map Z) t))) :
    TendstoInDistribution X l Z P P' :=
  ⟨hX, hZ, ProbabilityMeasure.tendsto_of_tendsto_charFun_filter <| by simpa⟩

/-- Along any countably generated filter `l`, convergence in distribution on a finite-dimensional
real inner product Borel space `E` is equivalent to pointwise convergence of characteristic
functions. -/
theorem tendstoInDistribution_iff_tendsto_charFun_filter {X : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X l Z P P' ↔
      ∀ t : E, Tendsto (fun i ↦ charFun ((P i).map (X i)) t) l (𝓝 (charFun (P'.map Z) t)) where
  mp := TendstoInDistribution.tendsto_charFun_filter
  mpr := TendstoInDistribution.of_tendsto_charFun_filter hX hZ

end Borel

end FilterLevyContinuity

end MeasureTheory

/-! ### 3. Degenerate-Safe Gaussian Convergence -/

namespace ProbabilityTheory

section DegenerateSafeGaussian

variable {ι : Type*} {l : Filter ι} {m : ι → ℝ} {m₀ : ℝ} {v : ι → ℝ≥0} {v₀ : ℝ≥0}

/-- Weak convergence of univariate Gaussian probability measures under `m i → m₀` in `ℝ` and
`v i → v₀` in `ℝ≥0`, including the degenerate Dirac limit `v₀ = 0`. -/
theorem tendsto_gaussianReal_probabilityMeasure (hm : Tendsto m l (𝓝 m₀))
    (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i ↦ (gaussianReal (m i) (v i)).toProbabilityMeasure) l
      (𝓝 (gaussianReal m₀ v₀).toProbabilityMeasure) :=
  (TauCeti.Probability.continuous_gaussianReal.tendsto (m₀, v₀)).comp (hm.prodMk_nhds hv)

/-- Pointwise convergence of univariate Gaussian characteristic functions under `m i → m₀` in `ℝ`
and `v i → v₀` in `ℝ≥0`, including `v₀ = 0`. -/
theorem tendsto_charFun_gaussianReal_of_tendsto (hm : Tendsto m l (𝓝 m₀))
    (hv : Tendsto v l (𝓝 v₀)) (t : ℝ) :
    Tendsto (fun i ↦ charFun (gaussianReal (m i) (v i)) t) l
      (𝓝 (charFun (gaussianReal m₀ v₀) t)) := by
  simpa only [Measure.coe_toProbabilityMeasure] using
    ProbabilityMeasure.tendsto_charFun_of_tendsto (tendsto_gaussianReal_probabilityMeasure hm hv) t

/-- Convergence in distribution of Gaussian random variables `Z i ~ gaussianReal (m i) (v i)` to
`Z₀ ~ gaussianReal m₀ v₀` when `m i → m₀` and `v i → v₀` in `ℝ≥0` (allowing `v₀ = 0`). -/
theorem tendstoInDistribution_gaussianReal_of_tendsto {Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : (i : ι) → Ω i → ℝ} {Z₀ : Ω' → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal (m i) (v i)) (P i))
    (hZ₀ : HasLaw Z₀ (gaussianReal m₀ v₀) P')
    (hm : Tendsto m l (𝓝 m₀)) (hv : Tendsto v l (𝓝 v₀)) :
    TendstoInDistribution Z l Z₀ P P' := by
  refine ⟨fun i ↦ (hZ i).aemeasurable, hZ₀.aemeasurable, ?_⟩
  rw [show (fun i ↦ ((P i).map (Z i)).toProbabilityMeasure) =
      fun i ↦ (gaussianReal (m i) (v i)).toProbabilityMeasure from
      funext fun i ↦ (Measure.toProbabilityMeasure_inj _ _).mpr (hZ i).map_eq,
    show (P'.map Z₀).toProbabilityMeasure = (gaussianReal m₀ v₀).toProbabilityMeasure from
      (Measure.toProbabilityMeasure_inj _ _).mpr hZ₀.map_eq]
  exact tendsto_gaussianReal_probabilityMeasure hm hv

end DegenerateSafeGaussian

end ProbabilityTheory

/-! ### 4. Billingsley Theorem 3.2 Double-Limit Transfer -/

namespace MeasureTheory

section DoubleLimitTransfer

private lemma isBoundedUnder_norm_charFun_sub {ι Ω' E : Type*} {Ω : ι → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l_n : Filter ι} {Y X : (n : ι) → Ω n → E} {Z : Ω' → E}
    (hY : ∀ n, AEMeasurable (Y n) (P n)) (hXZ : TendstoInDistribution X l_n Z P P') (t : E) :
    l_n.IsBoundedUnder (· ≤ ·)
      (fun n ↦ ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X n)) t‖) := by
  refine isBoundedUnder_of ⟨2, fun n ↦ ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff (hY n)).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (hXZ.forall_aemeasurable n)).mpr inferInstance
  have h1 := norm_charFun_le_one (μ := (P n).map (Y n)) t
  have h2 := norm_charFun_le_one (μ := (P n).map (X n)) t
  exact (norm_sub_le _ _).trans (by linarith)

variable {ι κ Ω' E : Type*} {Ω : ι → Type*} {Ω_Z : κ → Type*}
  [∀ n, MeasurableSpace (Ω n)] [∀ J, MeasurableSpace (Ω_Z J)] [MeasurableSpace Ω']
  {P : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {P_Z : (J : κ) → Measure (Ω_Z J)} [∀ J, IsProbabilityMeasure (P_Z J)]
  {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] {l_n : Filter ι} {l_J : Filter κ} [l_J.NeBot]
  {Y : (n : ι) → Ω n → E} {X : κ → (n : ι) → Ω n → E} {Z : (J : κ) → Ω_Z J → E} {Z₀ : Ω' → E}

/-- **Billingsley double-limit characteristic-function transfer**: if `X J n → Z J` along `l_n`,
`Z J → Z₀` along `l_J`, and
`limsup_n ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X J n)) t‖ → 0` along `l_J`,
then `charFun ((P n).map (Y n)) t → charFun (P'.map Z₀) t` along `l_n`. -/
theorem tendsto_charFun_of_doubleLimit [OpensMeasurableSpace E] (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hXZ : ∀ J, TendstoInDistribution (X J) l_n (Z J) P (P_Z J))
    (hZZ : TendstoInDistribution Z l_J Z₀ P_Z P') (t : E)
    (h_approx : Tendsto (fun J ↦ limsup (fun n ↦
      ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X J n)) t‖) l_n) l_J (𝓝 0)) :
    Tendsto (fun n ↦ charFun ((P n).map (Y n)) t) l_n (𝓝 (charFun (P'.map Z₀) t)) := by
  rcases l_n.eq_or_neBot with rfl | _
  · exact tendsto_bot
  · rw [Metric.tendsto_nhds]; intro ε hε
    have hJ_z : ∀ᶠ J in l_J, ‖charFun ((P_Z J).map (Z J)) t - charFun (P'.map Z₀) t‖ < ε / 3 := by
      simpa only [dist_eq_norm] using
        Metric.tendsto_nhds.mp (hZZ.tendsto_charFun_filter t) (ε / 3) (by positivity)
    obtain ⟨J, hJ_ap, hJ_zz⟩ :=
      ((h_approx.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).and hJ_z).exists
    have hn_ap := eventually_lt_of_limsup_lt hJ_ap
      (isBoundedUnder_norm_charFun_sub (P' := P_Z J) hY (hXZ J) t)
    have hn_xz : ∀ᶠ n in l_n,
        ‖charFun ((P n).map (X J n)) t - charFun ((P_Z J).map (Z J)) t‖ < ε / 3 := by
      simpa only [dist_eq_norm] using
        Metric.tendsto_nhds.mp ((hXZ J).tendsto_charFun_filter t) (ε / 3) (by positivity)
    filter_upwards [hn_ap, hn_xz] with n h1 h2
    rw [dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (charFun ((P n).map (Y n)) t)
      (charFun ((P n).map (X J n)) t) (charFun (P'.map Z₀) t)
    have := norm_sub_le_norm_sub_add_norm_sub (charFun ((P n).map (X J n)) t)
      (charFun ((P_Z J).map (Z J)) t) (charFun (P'.map Z₀) t)
    linarith

section BorelDoubleLimit

variable [FiniteDimensional ℝ E] [BorelSpace E] [l_n.IsCountablyGenerated]

/-- **Billingsley Theorem 3.2 double-limit weak-convergence transfer**: on a finite-dimensional real
inner product Borel space `E`, if `X J n → Z J` along a countably generated filter `l_n`,
`Z J → Z₀` along `l_J`, and the `l_n`-`limsup` of characteristic-function approximation errors
tends to `0` along `l_J` at each `t : E`, then `Y n → Z₀` in distribution along `l_n`. -/
theorem tendstoInDistribution_of_charFun_approx (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hXZ : ∀ J, TendstoInDistribution (X J) l_n (Z J) P (P_Z J))
    (hZZ : TendstoInDistribution Z l_J Z₀ P_Z P')
    (h_approx : ∀ t : E, Tendsto (fun J ↦ limsup (fun n ↦
      ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X J n)) t‖) l_n) l_J (𝓝 0)) :
    TendstoInDistribution Y l_n Z₀ P P' :=
  TendstoInDistribution.of_tendsto_charFun_filter hY hZZ.aemeasurable_limit fun t ↦
    tendsto_charFun_of_doubleLimit hY hXZ hZZ t (h_approx t)

/-- **Billingsley $L^2$ double-limit weak-convergence transfer**: if `X J n → Z J` along a
countably generated filter `l_n`, `Z J → Z₀` along `l_J`, eventually `Y n - X J n ∈ L²(P n)` with
`n ↦ ∫ ω, ‖Y n ω - X J n ω‖ ^ 2 ∂(P n)` bounded above along `l_n`, and
`limsup_n ∫ ‖Y n - X J n‖^2 → 0` along `l_J`, then `Y n → Z₀` in distribution along `l_n`. -/
theorem tendstoInDistribution_of_integral_sq_doubleLimit (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hXZ : ∀ J, TendstoInDistribution (X J) l_n (Z J) P (P_Z J))
    (hZZ : TendstoInDistribution Z l_J Z₀ P_Z P')
    (hL2 : ∀ᶠ J in l_J, ∀ᶠ n in l_n, MemLp (fun ω ↦ Y n ω - X J n ω) 2 (P n))
    (hbdd : ∀ᶠ J in l_J, l_n.IsBoundedUnder (· ≤ ·) (fun n ↦ ∫ ω, ‖Y n ω - X J n ω‖ ^ 2 ∂(P n)))
    (h_lim : Tendsto (fun J ↦ limsup (fun n ↦ ∫ ω, ‖Y n ω - X J n ω‖ ^ 2 ∂(P n)) l_n) l_J (𝓝 0)) :
    TendstoInDistribution Y l_n Z₀ P P' := by
  rcases l_n.eq_or_neBot with rfl | _
  · exact ⟨hY, hZZ.aemeasurable_limit, tendsto_bot⟩
  · refine tendstoInDistribution_of_charFun_approx hY hXZ hZZ fun t ↦ ?_
    have h_cf_nn (J n) : 0 ≤ ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X J n)) t‖ :=
      norm_nonneg _
    have h_le_ev : ∀ᶠ J in l_J,
        0 ≤ limsup (fun n ↦ ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X J n)) t‖) l_n ∧
        limsup (fun n ↦ ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X J n)) t‖) l_n ≤
          ‖t‖ * Real.sqrt (limsup (fun n ↦ ∫ ω, ‖Y n ω - X J n ω‖ ^ 2 ∂(P n)) l_n) := by
      filter_upwards [hL2, hbdd] with J hJ_L2 hJ_bdd
      refine ⟨le_limsup_of_frequently_le (Frequently.of_forall (h_cf_nn J))
        (isBoundedUnder_norm_charFun_sub (P' := P_Z J) hY (hXZ J) t), ?_⟩
      let a : ℝ := limsup (fun n ↦ ∫ ω, ‖Y n ω - X J n ω‖ ^ 2 ∂(P n)) l_n
      have h_add : Tendsto (fun ε : ℝ ↦ a + ε) (𝓝[>] 0) (𝓝 a) := by
        simpa only [id_eq, add_zero] using (tendsto_const_nhds (x := a)).add
          (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)))
      refine ge_of_tendsto (tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto a).comp h_add))
        (eventually_nhdsWithin_of_forall fun ε hε ↦ limsup_le_of_le
          (isCoboundedUnder_le_of_le l_n (h_cf_nn J)) ?_)
      filter_upwards [hJ_L2, eventually_lt_of_limsup_lt (lt_add_of_pos_right a hε) hJ_bdd]
        with n hn_L2 hn_sq
      exact (ProbabilityTheory.norm_charFun_map_sub_le_sqrt_integral_sq
        ((hXZ J).forall_aemeasurable n) (hY n) hn_L2 t).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn_sq.le) (norm_nonneg t))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
        (tendsto_const_nhds (x := ‖t‖)).mul ((Real.continuous_sqrt.tendsto 0).comp h_lim))
      (h_le_ev.mono fun _ h ↦ h.1) (h_le_ev.mono fun _ h ↦ h.2)

end BorelDoubleLimit

end DoubleLimitTransfer

end MeasureTheory

namespace ProbabilityTheory

/-- **Gaussian $L^2$ double-limit CLT**: if `X J n → Z J` along a countably generated filter `l_n`,
`Z J ~ gaussianReal (m J) (v J)` with `m J → m₀` and `v J → v₀` in `ℝ≥0` (`v₀ = 0` allowed), and
`limsup_n ∫ (Y n - X J n)^2 ∂(P n) → 0` along `l_J`, then `Y n → Z₀` in distribution for any
`Z₀ ~ gaussianReal m₀ v₀`. -/
theorem tendstoInDistribution_gaussianReal_of_integral_sq_approx {ι κ Ω' : Type*}
    {Ω : ι → Type*} {Ω_Z : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ J, MeasurableSpace (Ω_Z J)] [MeasurableSpace Ω']
    {P : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P_Z : (J : κ) → Measure (Ω_Z J)} [∀ J, IsProbabilityMeasure (P_Z J)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l_n : Filter ι} [l_n.IsCountablyGenerated] {l_J : Filter κ} [l_J.NeBot]
    {Y : (n : ι) → Ω n → ℝ} {X : κ → (n : ι) → Ω n → ℝ}
    {Z : (J : κ) → Ω_Z J → ℝ} {Z₀ : Ω' → ℝ} {m : κ → ℝ} {m₀ : ℝ} {v : κ → ℝ≥0} {v₀ : ℝ≥0}
    (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hXZ : ∀ J, TendstoInDistribution (X J) l_n (Z J) P (P_Z J))
    (hZJ : ∀ J, HasLaw (Z J) (gaussianReal (m J) (v J)) (P_Z J))
    (hZ₀ : HasLaw Z₀ (gaussianReal m₀ v₀) P') (hm : Tendsto m l_J (𝓝 m₀))
    (hv : Tendsto v l_J (𝓝 v₀))
    (hL2 : ∀ᶠ J in l_J, ∀ᶠ n in l_n, MemLp (fun ω ↦ Y n ω - X J n ω) 2 (P n))
    (hbdd : ∀ᶠ J in l_J, l_n.IsBoundedUnder (· ≤ ·) (fun n ↦ ∫ ω, (Y n ω - X J n ω) ^ 2 ∂(P n)))
    (h_lim : Tendsto (fun J ↦ limsup (fun n ↦ ∫ ω, (Y n ω - X J n ω) ^ 2 ∂(P n)) l_n)
      l_J (𝓝 0)) :
    TendstoInDistribution Y l_n Z₀ P P' :=
  MeasureTheory.tendstoInDistribution_of_integral_sq_doubleLimit hY hXZ
    (tendstoInDistribution_gaussianReal_of_tendsto hZJ hZ₀ hm hv) hL2
    (by simpa only [Real.norm_eq_abs, sq_abs] using hbdd)
    (by simpa only [Real.norm_eq_abs, sq_abs] using h_lim)

/-! ### 5. Active `[Nontrivial]` Positive and Sharpness Witnesses -/

private lemma rademacherSeq_Ico_bound (J M : ℕ) {w : ℕ → ℝ} (hw : Summable fun k ↦ w k ^ 2) :
    MemLp (fun ω : RademacherSeq ℕ ↦ ∑ k ∈ Finset.Ico J M, w k * ω k) 2
        (rademacherSeqMeasure ℕ) ∧
      ∫ ω : RademacherSeq ℕ, (∑ k ∈ Finset.Ico J M, w k * ω k) ^ 2 ∂(rademacherSeqMeasure ℕ) ≤
        (∑' k, w k ^ 2) - ∑ k ∈ Finset.range J, w k ^ 2 := by
  have hmeas : Measurable (fun ω : RademacherSeq ℕ ↦ ∑ k ∈ Finset.Ico J M, w k * ω k) :=
    Finset.measurable_sum _ fun k _ ↦ (measurable_const_mul (w k)).comp (measurable_pi_apply k)
  refine ⟨(memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr <|
    Integrable.mono' (integrable_const ((∑ k ∈ Finset.Ico J M, |w k|) ^ 2))
      (hmeas.pow_const 2).aestronglyMeasurable ?_, ?_⟩
  · filter_upwards [(ae_ball_iff (Finset.Ico J M).countable_toSet).mpr
      fun k _ ↦ ae_abs_eval_rademacherSeq_eq_one ℕ k] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans_eq <|
      Finset.sum_congr rfl fun k hk ↦ by rw [abs_mul, hω k hk, mul_one]) 2
  · rw [integral_sq_sum_rademacherSeq ℕ (Finset.Ico J M) w]
    rcases le_or_gt M J with hMJ | hJM
    · rw [Finset.Ico_eq_empty_of_le hMJ, Finset.sum_empty, sub_nonneg]
      exact hw.sum_le_tsum (Finset.range J) fun _ _ ↦ sq_nonneg _
    · rw [Finset.sum_Ico_eq_sub _ hJM.le]
      exact sub_le_sub_right (hw.sum_le_tsum (Finset.range M) fun _ _ ↦ sq_nonneg _) _

/-- **Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`**: finite Rademacher
truncations along `M n = 2 * n + 1` with weights `c k = toLp 2 ![2⁻¹ ^ k, 3⁻¹ ^ k]` converge
to the full series in distribution via `tendstoInDistribution_of_integral_sq_doubleLimit`. -/
theorem exists_doubleLimit_rademacher_tail_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (c : ℕ → EuclideanSpace ℝ (Fin 2)) (M : ℕ → ℕ)
        (Z₀ : RademacherSeq ℕ → EuclideanSpace ℝ (Fin 2)),
        (∀ k, c k ≠ 0) ∧ Tendsto M atTop atTop ∧ Summable (fun k ↦ ‖c k‖ ^ 2) ∧
        AEMeasurable Z₀ (rademacherSeqMeasure ℕ) ∧
        TendstoInDistribution
          (fun n (ω : RademacherSeq ℕ) ↦ ∑ k ∈ Finset.range (M n), ω k • c k)
          atTop Z₀ (fun _ ↦ rademacherSeqMeasure ℕ) (rademacherSeqMeasure ℕ) := by
  let P := rademacherSeqMeasure ℕ
  let w2 : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k; let w3 : ℕ → ℝ := fun k ↦ (3 : ℝ)⁻¹ ^ k
  let c : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![w2 k, w3 k]
  let M : ℕ → ℕ := fun n ↦ 2 * n + 1
  let Y : ℕ → RademacherSeq ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ ∑ k ∈ Finset.range (M n), ω k • c k
  let X : ℕ → ℕ → RademacherSeq ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun J n ω ↦ ∑ k ∈ Finset.range (min J (M n)), ω k • c k
  let Z : ℕ → RademacherSeq ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun J ω ↦ ∑ k ∈ Finset.range J, ω k • c k
  let Z₀ : RademacherSeq ℕ → EuclideanSpace ℝ (Fin 2) := fun ω ↦
    WithLp.toLp 2 ![rademacherSeries ℕ Finset.range w2 ω, rademacherSeries ℕ Finset.range w3 ω]
  have hw2_sum : Summable fun k ↦ w2 k ^ 2 := by
    simp_rw [w2, ← pow_mul, mul_comm _ 2, pow_mul]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hw3_sum : Summable fun k ↦ w3 k ^ 2 := by
    simp_rw [w3, ← pow_mul, mul_comm _ 2, pow_mul]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_meas (s : Finset ℕ) : Measurable (fun ω : RademacherSeq ℕ ↦ ∑ k ∈ s, ω k • c k) :=
    Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).smul_const (c k)
  have hZ₀_meas : AEMeasurable Z₀ P :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp <|
      measurable_pi_iff.mpr fun i : Fin 2 ↦ by
        fin_cases i <;> [exact measurable_rademacherSeries ℕ Finset.range w2;
          exact measurable_rademacherSeries ℕ Finset.range w3]).aemeasurable
  have hM_top : Tendsto M atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun n hn ↦ by dsimp [M]; omega⟩
  have h_cov : ⋃ n : ℕ, (Finset.range n : Set ℕ) = Set.univ :=
    Set.iUnion_eq_univ_iff.mpr fun k ↦ ⟨k + 1, Finset.mem_range.mpr k.lt_succ_self⟩
  have h_norm_sq (J n : ℕ) (ω : RademacherSeq ℕ) : ‖Y n ω - X J n ω‖ ^ 2 =
      (∑ k ∈ Finset.Ico J (M n), w2 k * ω k) ^ 2 +
        (∑ k ∈ Finset.Ico J (M n), w3 k * ω k) ^ 2 := by
    rw [show Y n ω - X J n ω = ∑ k ∈ Finset.Ico J (M n), ω k • c k from by
      dsimp only [Y, X]; rcases le_or_gt (M n) J with hMJ | hJM
      · rw [min_eq_right hMJ, sub_self, Finset.Ico_eq_empty_of_le hMJ, Finset.sum_empty]
      · rw [min_eq_left hJM.le, ← Finset.sum_Ico_eq_sub _ hJM.le],
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [c, Real.norm_eq_abs, sq_abs, mul_comm (ω _)]
  let tail : ℕ → ℝ := fun J ↦ ((∑' k, w2 k ^ 2) - ∑ k ∈ Finset.range J, w2 k ^ 2) +
    ((∑' k, w3 k ^ 2) - ∑ k ∈ Finset.range J, w3 k ^ 2)
  have h_int_le (J n : ℕ) : ∫ ω, ‖Y n ω - X J n ω‖ ^ 2 ∂P ≤ tail J := by
    simp_rw [h_norm_sq J n]
    rw [integral_add (rademacherSeq_Ico_bound J (M n) hw2_sum).1.integrable_sq
      (rademacherSeq_Ico_bound J (M n) hw3_sum).1.integrable_sq]
    exact add_le_add (rademacherSeq_Ico_bound J (M n) hw2_sum).2
      (rademacherSeq_Ico_bound J (M n) hw3_sum).2
  have hbdd (J : ℕ) : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ ∫ ω, ‖Y n ω - X J n ω‖ ^ 2 ∂P) :=
    isBoundedUnder_of ⟨tail J, h_int_le J⟩
  refine ⟨⟨0, WithLp.toLp 2 ![1, 0], fun h ↦ zero_ne_one (congrArg
    (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩, c, M, Z₀, fun k h ↦ by
      have h0 : w2 k = 0 := by simpa [c] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      exact (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k).ne' h0,
    hM_top, by
      simp_rw [fun k ↦ show ‖c k‖ ^ 2 = w2 k ^ 2 + w3 k ^ 2 by
        rw [EuclideanSpace.norm_sq_eq]; simp [c, Fin.sum_univ_two]]
      exact hw2_sum.add hw3_sum, hZ₀_meas,
    MeasureTheory.tendstoInDistribution_of_integral_sq_doubleLimit
      (fun n ↦ (hsum_meas (Finset.range (M n))).aemeasurable)
      (fun J ↦ ⟨fun n ↦ (hsum_meas (Finset.range (min J (M n)))).aemeasurable,
        (hsum_meas (Finset.range J)).aemeasurable, tendsto_const_nhds.congr' <| by
          filter_upwards [hM_top.eventually (eventually_ge_atTop J)] with n hn
          rw [Measure.toProbabilityMeasure_inj]
          congr 1; ext ω; simp only [min_eq_left hn]⟩)
      (tendstoInDistribution_of_ae_tendsto (fun J ↦ (hsum_meas (Finset.range J)).aemeasurable)
        hZ₀_meas <| by
          filter_upwards [ae_tendsto_rademacherSeries Finset.range_mono h_cov hw2_sum,
            ae_tendsto_rademacherSeries Finset.range_mono h_cov hw3_sum] with ω h2 h3
          have h_coord : Tendsto (fun J ↦ (fun i : Fin 2 ↦ (Z J ω).ofLp i)) atTop
              (𝓝 (fun i : Fin 2 ↦ (Z₀ ω).ofLp i)) := by
            rw [tendsto_pi_nhds]; intro i; fin_cases i <;>
              [simpa [Z, c, Z₀, mul_comm] using h2; simpa [Z, c, Z₀, mul_comm] using h3]
          simpa [Function.comp_def, Z₀] using
            ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto _).comp h_coord)
      (Eventually.of_forall fun J ↦ Eventually.of_forall fun n ↦
        (memLp_two_iff_integrable_sq_norm
          ((hsum_meas (Finset.range (M n))).sub
            (hsum_meas (Finset.range (min J (M n))))).aestronglyMeasurable).mpr <| by
          change Integrable (fun ω ↦ ‖Y n ω - X J n ω‖ ^ 2) P; simp_rw [h_norm_sq J n]
          exact (rademacherSeq_Ico_bound J (M n) hw2_sum).1.integrable_sq.add
            (rademacherSeq_Ico_bound J (M n) hw3_sum).1.integrable_sq)
      (Eventually.of_forall hbdd) (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by have h2 := (tendsto_const_nhds (x := ∑' k, w2 k ^ 2)).sub hw2_sum.tendsto_sum_tsum_nat
            have h3 := (tendsto_const_nhds (x := ∑' k, w3 k ^ 2)).sub hw3_sum.tendsto_sum_tsum_nat
            simpa [tail] using h2.add h3)
        (fun J ↦ le_limsup_of_frequently_le
          (Frequently.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (hbdd J))
        (fun J ↦ limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _) (Eventually.of_forall (h_int_le J))))⟩

/-- **Negative sharpness witness on `ℝ`**: dropping the vanishing $L^2$ tail condition
`limsup_n ∫ (Y n - X J n)^2 ∂P → 0` allows `Y n` to fail to converge in distribution to `Z₀`. -/
theorem exists_not_tendstoInDistribution_doubleLimit_without_tail_bound :
    Nontrivial ℝ ∧
      ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
        (Y : ℕ → ℝ → ℝ) (X : ℕ → ℕ → ℝ → ℝ) (Z : ℕ → ℝ → ℝ) (Z₀ : ℝ → ℝ),
        (∀ n, AEMeasurable (Y n) P) ∧
        (∀ J, TendstoInDistribution (X J) atTop (Z J) (fun _ ↦ P) P) ∧
        TendstoInDistribution Z atTop Z₀ (fun _ ↦ P) P ∧
        (∀ J n, MemLp (fun ω ↦ Y n ω - X J n ω) 2 P) ∧
        (∀ J, atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ ∫ ω, (Y n ω - X J n ω) ^ 2 ∂P)) ∧
        ¬ Tendsto (fun J ↦ limsup (fun n ↦ ∫ ω, (Y n ω - X J n ω) ^ 2 ∂P) atTop) atTop (𝓝 0) ∧
        ¬ TendstoInDistribution Y atTop Z₀ (fun _ ↦ P) P := by
  let P : Measure ℝ := gaussianReal 0 1; let Y : ℕ → ℝ → ℝ := fun _ ω ↦ ω
  let X : ℕ → ℕ → ℝ → ℝ := fun J _ ω ↦ ((J : ℝ) + 1)⁻¹ * ω
  let Z : ℕ → ℝ → ℝ := fun J ω ↦ ((J : ℝ) + 1)⁻¹ * ω; let Z₀ : ℝ → ℝ := fun _ ↦ 0
  have h_int_eq (J n : ℕ) : ∫ ω, (Y n ω - X J n ω) ^ 2 ∂P = (1 - ((J : ℝ) + 1)⁻¹) ^ 2 := by
    have hv := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    rw [show (fun ω ↦ (Y n ω - X J n ω) ^ 2) = fun ω ↦ (1 - ((J : ℝ) + 1)⁻¹) ^ 2 * ω ^ 2 from by
      ext ω; simp [Y, X]; ring, integral_const_mul, show ∫ ω, ω ^ 2 ∂P = 1 by simpa [P] using hv,
      mul_one]
  refine ⟨inferInstance, P, inferInstance, Y, X, Z, Z₀, fun _ ↦ aemeasurable_id,
    fun J ↦ tendstoInDistribution_const (measurable_const.mul measurable_id).aemeasurable,
    tendstoInDistribution_of_ae_tendsto (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)
      aemeasurable_const (ae_of_all _ fun ω ↦ by
        simpa only [Z, Z₀, one_div, zero_mul] using
          tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ω),
    fun J _ ↦ by
      rw [show (fun ω ↦ Y 0 ω - X J 0 ω) = (1 - ((J : ℝ) + 1)⁻¹) • (id : ℝ → ℝ) from by
        ext ω; simp [Y, X]; ring]
      exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).const_smul _,
    fun J ↦ by simp_rw [h_int_eq]; exact isBoundedUnder_const, ?_, fun hconv ↦ ?_⟩
  · simp_rw [h_int_eq, limsup_const]
    exact fun h0 ↦ one_ne_zero (tendsto_nhds_unique (by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        tendsto_one_div_add_atTop_nhds_zero_nat).pow 2) h0)
  · let μ_id : ProbabilityMeasure ℝ := ⟨P.map id, inferInstance⟩
    let μ_Z : ProbabilityMeasure ℝ := ⟨P.map Z₀, inferInstance⟩
    have h_meas := congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ).real {0})
      (tendsto_nhds_unique (hconv.tendsto : Tendsto (fun _ : ℕ ↦ μ_id) atTop (𝓝 μ_Z))
        (tendsto_const_nhds (x := μ_id)))
    have : NullSingletonClass P := nullSingletonClass_gaussianReal one_ne_zero
    simp only [μ_id, ProbabilityMeasure.coe_mk, Measure.map_id, Measure.map_const, measure_univ,
      one_smul, Z₀] at h_meas
    simp [Measure.real, measure_singleton (0 : ℝ)] at h_meas

end ProbabilityTheory
