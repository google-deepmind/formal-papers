module

public import PaperLib.Geometry.IsotropicConvex.LogConcaveDensity
public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
public import PaperLib.InformationTheory.Renyi.BrunnMinkowski

import PaperLib.InformationTheory.Renyi.OrderComparison
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Subcritical and All-Order Rényi Entropy Power Inequalities for Log-Concave Measures

Standard Lean axioms Euclidean Rényi entropy power inequalities on any finite-dimensional real inner
product
space `E` for log-concave probability measures (`MeasureTheory.IsLogConcaveMeasure`) and
log-concave probability densities (`MeasureTheory.IsLogConcaveDensity`) across the subcritical
orders $\alpha \in [0, 1)$ and the unified extended order range $\alpha \in [0, \infty]$
(Bobkov–Marsiglietti 2017, Marsiglietti–Melbourne 2018, Fradelizi–Madiman–Wang 2016), together with
convolution closure of log-concave probability measures, unconditional convolution monotonicity of
differential Rényi entropy across all $\alpha \in [0, \infty]$, and exact attainment of the reverse
Rényi comparison constant $e^2 \alpha^{\frac{2}{1 - \alpha}}$ on the one-sided exponential law.

## Main declarations

- `MeasureTheory.IsLogConcaveDensity.isLogConcaveMeasure_withDensity`,
  `MeasureTheory.isLogConcaveMeasure_iff_exists_isLogConcaveDensity`,
  `MeasureTheory.IsLogConcaveMeasure.conv`,
  `MeasureTheory.IsLogConcaveMeasure.piMeasureConv`:
  exact equivalence between `IsLogConcaveMeasure` and `IsLogConcaveDensity`, and closure of
  log-concave probability measures under binary and nonempty finite-family convolution.
- `InformationTheory.diffRenyiEntropyMeasure_le_conv_right_all`,
  `InformationTheory.diffRenyiEntropyMeasure_le_conv_left_all`,
  `InformationTheory.diffRenyiEntropyPowerMeasure_le_conv_right_all`,
  `InformationTheory.diffRenyiEntropyPowerMeasure_le_conv_left_all`,
  `InformationTheory.diffRenyiEntropyPowerMeasure_le_piMeasureConv_all`:
  unconditional convolution monotonicity across the entire extended range $\alpha \in [0, \infty]$.
- `InformationTheory.lintegral_rpow_logConcave_ge`,
  `InformationTheory.diffRenyiEntropyPowerMeasure_ne_top_of_isLogConcaveMeasure`,
  `InformationTheory.mul_diffRenyiEntropyPowerMeasure_le_one_of_isLogConcaveMeasure`,
  `InformationTheory.oneSidedExpMeasure`,
  `InformationTheory.isLogConcaveMeasure_oneSidedExpMeasure`,
  `InformationTheory.diffRenyiEntropyPowerMeasure_one_oneSidedExpMeasure`,
  `InformationTheory.mul_diffRenyiEntropyPowerMeasure_oneSidedExpMeasure_eq_one`,
  `InformationTheory.exists_isLogConcaveMeasure_real_reverse_renyi_eq`:
  Prékopa–Leindler power-integral log-concavity, finiteness $N_\alpha(\mu) < \infty$ for
  $\alpha > 0$, sharp reverse Rényi entropy power comparison
  $e^2 \alpha^{\frac{2}{1 - \alpha}} N_\alpha(\mu) \le N_1(\mu)$ for $\alpha \in (0, 1)$, and
  exact attainment on the one-sided exponential law on $\mathbb{R}$.
- `InformationTheory.logConcaveRenyiEPIConst`,
  `InformationTheory.logConcaveRenyiEPIConst_pos`,
  `InformationTheory.logConcaveRenyiEPIConst_lt_one`,
  `InformationTheory.logConcaveRenyiEPIConst_le_one`,
  `InformationTheory.logConcaveRenyiEPIConst_mul_sum_le_piMeasureConv`,
  `InformationTheory.logConcaveRenyiEPIConst_mul_sum_le_of_iIndepFun`,
  `InformationTheory.sum_varianceRenyiEntropyPower_le_of_iIndepFun_hasPDF`:
  explicit dimension-free and summand-count-free constant $c_{\mathrm{LC}}(\alpha) > 0$ across all
  $\alpha \in [0, \infty]$ and the Marsiglietti–Melbourne / Bobkov–Marsiglietti Rényi entropy power
  inequality for mutually independent log-concave random vectors.
-/

@[expose] public section
open Filter MeasureTheory Real Set
open scoped Convolution ENNReal NNReal Pointwise RealInnerProductSpace Topology
noncomputable section

/-! ### Equivalence of Log-Concave Measures and Densities & Convolution Closure -/

namespace MeasureTheory

section LogConcaveClosure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Every log-concave Lebesgue probability density `φ : E → ℝ` induces a log-concave Borel
probability measure `volume.withDensity (ENNReal.ofReal ∘ φ)`. -/
theorem IsLogConcaveDensity.isLogConcaveMeasure_withDensity {φ : E → ℝ}
    (hφ : IsLogConcaveDensity φ) :
    IsLogConcaveMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) := by
  refine ⟨hφ.isProbabilityDensity.isProbabilityMeasure_withDensity,
    fun x ↦ ENNReal.ofReal ((interior (Function.support φ)).indicator φ x),
    hφ.measurable_indicator_interior_support.ennreal_ofReal,
    hφ.logConcave_indicator_interior_support, ?_⟩
  exact withDensity_congr_ae
    (hφ.indicator_interior_support_ae_eq.symm.mono fun x hx ↦ congrArg ENNReal.ofReal hx)

/-- Exact characterization: a Borel measure $\mu$ on `E` satisfies `IsLogConcaveMeasure μ` if and
only if it has a real-valued `IsLogConcaveDensity` with respect to Lebesgue `volume`. -/
theorem isLogConcaveMeasure_iff_exists_isLogConcaveDensity (μ : Measure E) :
    IsLogConcaveMeasure μ ↔
      ∃ φ : E → ℝ, IsLogConcaveDensity φ ∧
        μ = volume.withDensity fun x ↦ ENNReal.ofReal (φ x) := by
  refine ⟨fun ⟨hprob, f, hf_meas, hf_lc, hμf⟩ ↦ ?_,
    fun ⟨φ, hφ, hμ⟩ ↦ hμ ▸ hφ.isLogConcaveMeasure_withDensity⟩
  obtain ⟨x₀, A, B, _, _, hbound⟩ := IsLogConcaveMeasure.exists_exp_decay_density hprob hf_lc hμf
  have hf_ne_top : ∀ x : E, f x ≠ ⊤ := fun x ↦
    ne_of_lt ((hbound x).trans_lt ENNReal.ofReal_lt_top)
  set φ : E → ℝ := fun x ↦ (f x).toReal
  have hof : (fun x : E ↦ ENNReal.ofReal (φ x)) = f :=
    funext fun x ↦ ENNReal.ofReal_toReal (hf_ne_top x)
  have hf_lint : ∫⁻ x : E, f x = 1 := by
    have hu := hprob.measure_univ
    rwa [hμf, withDensity_apply f MeasurableSet.univ, Measure.restrict_univ] at hu
  have hφ_nonneg : ∀ x : E, 0 ≤ φ x := fun _ ↦ ENNReal.toReal_nonneg
  have hφ_int : Integrable φ volume := by
    refine ⟨hf_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hφ_nonneg), hof, hf_lint]
    exact ENNReal.one_lt_top
  have hφ_one : ∫ x : E, φ x = 1 :=
    ENNReal.ofReal_eq_one.mp
      ((ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall hφ_nonneg)).trans
        (hof ▸ hf_lint))
  exact ⟨φ, (isLogConcaveDensity_def φ).mpr
    ⟨(InformationTheory.isProbabilityDensity_def φ).mpr ⟨hφ_nonneg, hφ_int, hφ_one⟩,
      hof.symm ▸ hf_lc⟩, hof.symm ▸ hμf⟩

/-- **Prékopa's convolution closure theorem**: the convolution $\mu \mathbin{\ast} \nu$ of two
log-concave probability measures on `E` is again a log-concave probability measure. -/
theorem IsLogConcaveMeasure.conv {μ ν : Measure E}
    (hμ : IsLogConcaveMeasure μ) (hν : IsLogConcaveMeasure ν) :
    IsLogConcaveMeasure (μ ∗ ν) := by
  obtain ⟨hμ_prob, f, hf_meas, hf_lc, rfl⟩ := hμ
  obtain ⟨hν_prob, g, hg_meas, hg_lc, rfl⟩ := hν
  have : IsProbabilityMeasure (volume.withDensity f) := hμ_prob
  have : IsProbabilityMeasure (volume.withDensity g) := hν_prob
  set K : E × E → ℝ≥0∞ := fun p ↦ f p.2 * g (p.1 - p.2)
  have hK_meas : Measurable K :=
    (hf_meas.comp measurable_snd).mul (hg_meas.comp (measurable_fst.sub measurable_snd))
  have hK_lc : TauCeti.LogConcave K :=
    (hf_lc.comp_affineMap (LinearMap.snd ℝ E E).toAffineMap).mul
      (hg_lc.comp_affineMap (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E).toAffineMap)
  refine ⟨inferInstance, fun z ↦ ∫⁻ y : E, K (z, y), hK_meas.lintegral_prod_right',
    hK_lc.lintegral_prod_right (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume E h0 h1) hK_meas,
    ?_⟩
  exact InformationTheory.conv_withDensity_withDensity hf_meas hg_meas

/-- Nonempty finite-family convolution of log-concave probability measures is log-concave. -/
theorem IsLogConcaveMeasure.piMeasureConv {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : ι → Measure E} (hμ : ∀ i, IsLogConcaveMeasure (μ i)) :
    IsLogConcaveMeasure (InformationTheory.piMeasureConv μ) := by
  have hfin : ∀ (m : ℕ) (ν : Fin (m + 1) → Measure E),
      (∀ j, IsLogConcaveMeasure (ν j)) →
        IsLogConcaveMeasure (InformationTheory.piMeasureConv ν) := by
    intro m
    induction m with
    | zero =>
      intro ν hν
      change IsLogConcaveMeasure (InformationTheory.piMeasureConv (fun j : Fin 1 ↦ ν j))
      rw [InformationTheory.piMeasureConv_unique]
      exact hν default
    | succ k ih =>
      intro ν hν
      have : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ (hν j).1
      rw [InformationTheory.piMeasureConv_fin_succ_succ]
      exact (ih (Fin.init ν) fun j ↦ hν j.castSucc).conv (hν (Fin.last (k + 1)))
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  let e' : Fin (m + 1) ≃ ι := (finCongr hm).symm.trans e.symm
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (hμ i).1
  rw [← InformationTheory.piMeasureConv_equiv e' (μ := μ)]
  exact hfin m (fun j ↦ μ (e' j)) fun j ↦ hμ (e' j)

end LogConcaveClosure

end MeasureTheory

namespace InformationTheory

/-! ### Unconditional Convolution Monotonicity Across All $\alpha \in [0, \infty]$ -/

section AllOrderConvolutionMonotonicity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma ereal_coe_mul_mono_pos {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (h : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · induction x with
    | bot => rw [EReal.coe_mul_bot_of_pos hpos]; exact bot_le
    | coe rx =>
      induction y with
      | bot => exact absurd (le_bot_iff.mp h) (EReal.coe_ne_bot rx)
      | coe ry =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp h) hc
      | top => rw [EReal.coe_mul_top_of_pos hpos]; exact le_top
    | top =>
      have hy : y = ⊤ := top_unique h
      rw [hy]

/-- **Right convolution monotonicity of extended differential Rényi entropy across all orders**:
for every $\alpha \in [0, \infty]$ and all Borel probability measures $\mu, \nu$ on `E`,
$h_\alpha(\mu) \le h_\alpha(\mu \mathbin{\ast} \nu)$. -/
theorem diffRenyiEntropyMeasure_le_conv_right_all (α : ℝ≥0∞)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    diffRenyiEntropyMeasure α μ ≤ diffRenyiEntropyMeasure α (μ ∗ ν) := by
  by_cases h0 : α = 0
  · exact diffRenyiEntropyMeasure_le_conv_right (Or.inl h0) μ ν
  by_cases h1_le : 1 ≤ α
  · exact diffRenyiEntropyMeasure_le_conv_right (Or.inr h1_le) μ ν
  have hlt1 : α < 1 := not_le.mp h1_le
  have h1 : α ≠ 1 := hlt1.ne
  have htop : α ≠ ⊤ := (hlt1.trans ENNReal.one_lt_top).ne
  by_cases hac : μ ≪ volume
  · set F : E → ℝ≥0∞ := μ.rnDeriv volume
    have hF_meas : Measurable F := Measure.measurable_rnDeriv μ volume
    set G : E → ℝ≥0∞ := fun z ↦ ∫⁻ y, F (z - y) ∂ν
    have hG_meas : Measurable G :=
      (hF_meas.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
    have hconv_eq : μ ∗ ν = volume.withDensity G := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hac]
      exact conv_withDensity_left hF_meas ν
    have hac_conv : μ ∗ ν ≪ volume := by
      rw [hconv_eq]; exact withDensity_absolutelyContinuous volume G
    have hrn_conv : (μ ∗ ν).rnDeriv volume =ᵐ[volume] G := by
      rw [hconv_eq]; exact Measure.rnDeriv_withDensity volume hG_meas
    rw [diffRenyiEntropyMeasure_of_ac α hac, diffRenyiEntropyMeasure_of_ac α hac_conv]
    simp only [h0, h1, htop, ↓reduceIte]
    set a : ℝ := α.toReal
    have ha_pos : 0 < a := ENNReal.toReal_pos h0 htop
    have ha_lt1 : a < 1 := by
      simpa using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hlt1
    have hinv_nn : 0 ≤ (1 - a)⁻¹ := inv_nonneg.mpr (sub_pos.mpr ha_lt1).le
    have hlint_eq : (∫⁻ z, ((μ ∗ ν).rnDeriv volume z) ^ a) = ∫⁻ z, G z ^ a :=
      lintegral_congr_ae (hrn_conv.mono fun z hz ↦ by dsimp only; rw [hz])
    rw [hlint_eq]
    refine ereal_coe_mul_mono_pos hinv_nn (ENNReal.log_monotone ?_)
    set p : ℝ := 1 / a
    set q : ℝ := 1 / (1 - a)
    have hp_gt1 : 1 < p := one_lt_one_div ha_pos ha_lt1
    have hconj : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp_gt1, by
      dsimp only [p, q]
      field_simp [ha_pos.ne', (sub_pos.mpr ha_lt1).ne']
      ring⟩
    have hpt : ∀ z : E, (∫⁻ y, F (z - y) ^ a ∂ν) ≤ G z ^ a := fun z ↦ by
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
        ((hF_meas.comp (measurable_const.sub measurable_id)).pow_const a).aemeasurable
        aemeasurable_const (f := fun y ↦ F (z - y) ^ a) (g := fun _ ↦ (1 : ℝ≥0∞))
      have hpow : (fun y : E ↦ (F (z - y) ^ a) ^ p) = fun y ↦ F (z - y) := funext fun y ↦ by
        rw [← ENNReal.rpow_mul,
          show a * p = 1 by dsimp only [p]; exact mul_one_div_cancel ha_pos.ne',
          ENNReal.rpow_one]
      have hp_inv : 1 / p = a := one_div_one_div a
      simp only [Pi.mul_apply, mul_one, hpow, hp_inv, ENNReal.one_rpow, lintegral_const,
        measure_univ] at hhold
      exact hhold
    calc ∫⁻ x, F x ^ a
        = ∫⁻ y, (∫⁻ z, F (z - y) ^ a) ∂ν := by
            have htrans : ∀ y : E, (∫⁻ z, F (z - y) ^ a) = ∫⁻ x, F x ^ a := fun y ↦
              lintegral_sub_right_eq_self (fun x ↦ F x ^ a) y
            simp_rw [htrans, lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ z, (∫⁻ y, F (z - y) ^ a ∂ν) := by
            have hm : Measurable fun r : E × E ↦ F (r.1 - r.2) ^ a :=
              (hF_meas.pow_const a).comp (measurable_fst.sub measurable_snd)
            exact (lintegral_lintegral_swap hm.aemeasurable).symm
      _ ≤ ∫⁻ z, G z ^ a := lintegral_mono hpt
  · rw [diffRenyiEntropyMeasure_of_not_ac α hac]
    exact bot_le

/-- **Left convolution monotonicity of extended differential Rényi entropy across all orders**:
for every $\alpha \in [0, \infty]$ and all Borel probability measures $\mu, \nu$ on `E`,
$h_\alpha(\nu) \le h_\alpha(\mu \mathbin{\ast} \nu)$. -/
theorem diffRenyiEntropyMeasure_le_conv_left_all (α : ℝ≥0∞)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    diffRenyiEntropyMeasure α ν ≤ diffRenyiEntropyMeasure α (μ ∗ ν) := by
  rw [Measure.conv_comm μ ν]
  exact diffRenyiEntropyMeasure_le_conv_right_all α ν μ

/-- **Right convolution monotonicity of variance-homogeneous Rényi entropy power across all
orders**: for every $\alpha \in [0, \infty]$ and all Borel probability measures $\mu, \nu$ on `E`,
$N_\alpha(\mu) \le N_\alpha(\mu \mathbin{\ast} \nu)$. -/
theorem diffRenyiEntropyPowerMeasure_le_conv_right_all (α : ℝ≥0∞)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    diffRenyiEntropyPowerMeasure α μ ≤ diffRenyiEntropyPowerMeasure α (μ ∗ ν) := by
  rw [diffRenyiEntropyPowerMeasure_def, diffRenyiEntropyPowerMeasure_def]
  split_ifs with hd
  · exact le_rfl
  · exact EReal.exp_monotone (ereal_coe_mul_mono_pos (by positivity)
      (diffRenyiEntropyMeasure_le_conv_right_all α μ ν))

/-- **Left convolution monotonicity of variance-homogeneous Rényi entropy power across all
orders**: for every $\alpha \in [0, \infty]$ and all Borel probability measures $\mu, \nu$ on `E`,
$N_\alpha(\nu) \le N_\alpha(\mu \mathbin{\ast} \nu)$. -/
theorem diffRenyiEntropyPowerMeasure_le_conv_left_all (α : ℝ≥0∞)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    diffRenyiEntropyPowerMeasure α ν ≤ diffRenyiEntropyPowerMeasure α (μ ∗ ν) := by
  rw [Measure.conv_comm μ ν]
  exact diffRenyiEntropyPowerMeasure_le_conv_right_all α ν μ

/-- **Single-summand lower bound for finite-family convolution across all orders**: for any finite
family of Borel probability measures $(\mu_i)_{i \in \iota}$, any $i_0 \in \iota$, and every
$\alpha \in [0, \infty]$, $N_\alpha(\mu_{i_0}) \le N_\alpha(\mathrm{piMeasureConv}\,\mu)$. -/
theorem diffRenyiEntropyPowerMeasure_le_piMeasureConv_all {ι : Type*} [Fintype ι]
    (α : ℝ≥0∞) {μ : ι → Measure E} [∀ i, IsProbabilityMeasure (μ i)] (i₀ : ι) :
    diffRenyiEntropyPowerMeasure α (μ i₀) ≤
      diffRenyiEntropyPowerMeasure α (piMeasureConv μ) := by
  classical
  rw [piMeasureConv_eq_conv_compl i₀]
  exact diffRenyiEntropyPowerMeasure_le_conv_right_all α _ _

end AllOrderConvolutionMonotonicity

/-! ### Prékopa–Leindler Power Concavity and Sharp Reverse Rényi Comparison -/

section ReverseRenyiComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma lintegral_comp_inv_smul {c : ℝ} (hc : 0 < c) (H : E → ℝ≥0∞) :
    (∫⁻ x : E, H (c⁻¹ • x)) = ENNReal.ofReal (c ^ Module.finrank ℝ E) * ∫⁻ y : E, H y := by
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc.ne')).toMeasurableEquiv
  have he : (e : E → E) = fun x ↦ c⁻¹ • x := rfl
  have hmap : Measure.map e (volume : Measure E) =
      ENNReal.ofReal (c ^ Module.finrank ℝ E) • (volume : Measure E) := by
    ext s hs
    have hpre : (e : E → E) ⁻¹' s = c • s := by
      ext x
      rw [he, mem_preimage, mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    rw [Measure.map_apply e.measurable hs, hpre, Measure.addHaar_smul volume c s,
      abs_of_pos (pow_pos hc _), smul_apply, smul_eq_mul]
  change (∫⁻ x : E, H (e x)) = _
  rw [← lintegral_map_equiv H e, hmap, lintegral_smul_measure, smul_eq_mul]

/-- **Prékopa–Leindler power-integral log-concavity**: for any measurable log-concave function
$F : E \to [0, \infty]$ on a finite-dimensional real inner product space `E` (with
$d = \dim_{\mathbb{R}} E$), any exponents $p, q > 0$, and any weight $\theta \in [0, 1]$ with
$r = (1 - \theta) p + \theta q$,
$$\Bigl(p^d \int^- F^p\Bigr)^{1 - \theta} \Bigl(q^d \int^- F^q\Bigr)^\theta \le
  r^d \int^- F^r.$$ -/
theorem lintegral_rpow_logConcave_ge {F : E → ℝ≥0∞} (hF_meas : Measurable F)
    (hF_lc : TauCeti.LogConcave F) {p q θ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    let d := Module.finrank ℝ E
    let r := (1 - θ) * p + θ * q
    (ENNReal.ofReal (p ^ d) * ∫⁻ x : E, F x ^ p) ^ (1 - θ) *
      (ENNReal.ofReal (q ^ d) * ∫⁻ x : E, F x ^ q) ^ θ ≤
      ENNReal.ofReal (r ^ d) * ∫⁻ x : E, F x ^ r := by
  intro d r
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hr : 0 < r := by
    rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos
    · simpa [r] using hp
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1θ hp.le) (mul_pos hθ_pos hq)
  set u : E → ℝ≥0∞ := fun x ↦ F (p⁻¹ • x) ^ p
  set v : E → ℝ≥0∞ := fun y ↦ F (q⁻¹ • y) ^ q
  set w : E → ℝ≥0∞ := fun z ↦ F (r⁻¹ • z) ^ r
  have hu_meas : Measurable u := (hF_meas.comp (measurable_const_smul p⁻¹)).pow_const p
  have hv_meas : Measurable v := (hF_meas.comp (measurable_const_smul q⁻¹)).pow_const q
  have hw_meas : Measurable w := (hF_meas.comp (measurable_const_smul r⁻¹)).pow_const r
  have hpt : ∀ x y : E, u x ^ (1 - θ) * v y ^ θ ≤ w ((1 - θ) • x + θ • y) := fun x y ↦ by
    set lam1 : ℝ := (1 - θ) * p / r
    set lam2 : ℝ := θ * q / r
    have hlam1 : 0 ≤ lam1 := div_nonneg (mul_nonneg h1θ hp.le) hr.le
    have hlam2 : 0 ≤ lam2 := div_nonneg (mul_nonneg hθ₀ hq.le) hr.le
    have hlam_sum : lam1 + lam2 = 1 := by
      dsimp only [lam1, lam2]
      rw [← add_div, div_self hr.ne']
    have hcomb : lam1 • (p⁻¹ • x) + lam2 • (q⁻¹ • y) = r⁻¹ • ((1 - θ) • x + θ • y) := by
      rw [smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
      have hc1 : lam1 * p⁻¹ = r⁻¹ * (1 - θ) := by
        dsimp only [lam1]; field_simp [hp.ne', hr.ne']
      have hc2 : lam2 * q⁻¹ = r⁻¹ * θ := by
        dsimp only [lam2]; field_simp [hq.ne', hr.ne']
      rw [hc1, hc2]
    have hlc := hF_lc.rpow_mul_rpow_le (x := p⁻¹ • x) (y := q⁻¹ • y) hlam1 hlam2 hlam_sum
    rw [hcomb] at hlc
    have hrpow := ENNReal.rpow_le_rpow hlc hr.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hrpow
    have he1 : lam1 * r = p * (1 - θ) := by
      dsimp only [lam1]; field_simp [hr.ne']
    have he2 : lam2 * r = q * θ := by
      dsimp only [lam2]; field_simp [hr.ne']
    rw [he1, he2, ENNReal.rpow_mul, ENNReal.rpow_mul] at hrpow
    exact hrpow
  have hPL := (Measure.hasPrekopaLeindler_def volume θ).mp
    (TauCeti.hasPrekopaLeindler_volume E hθ₀ hθ₁) hu_meas hv_meas hw_meas hpt
  simpa only [ENNReal.rpow_eq_pow, u, v, w, lintegral_comp_inv_smul hp (fun x ↦ F x ^ p),
    lintegral_comp_inv_smul hq (fun x ↦ F x ^ q),
    lintegral_comp_inv_smul hr (fun x ↦ F x ^ r)] using hPL

private lemma tendsto_rpow_two_div_sub_one :
    Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) ^ (2 / ((n : ℝ) + 1)⁻¹))
      atTop (𝓝 (Real.exp 2)) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
  have hderiv : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
  have hslope : Tendsto (fun δ : ℝ ↦ δ⁻¹ • (Real.log (1 + δ) - Real.log 1)) (𝓝[≠] 0) (𝓝 1) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hlog : Tendsto (fun n : ℕ ↦ 2 * (((n : ℝ) + 1) * Real.log (1 + ((n : ℝ) + 1)⁻¹)))
      atTop (𝓝 (2 * 1)) := by
    refine tendsto_const_nhds.mul ?_
    simpa [Function.comp_def, Real.log_one, smul_eq_mul] using hslope.comp hinv
  have hexp := (Real.continuous_exp.tendsto 2).comp (by simpa using hlog)
  refine hexp.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hpos : 0 < 1 + ((n : ℝ) + 1)⁻¹ := by positivity
  rw [Real.rpow_def_of_pos hpos, div_inv_eq_mul]
  congr 1
  ring

private lemma diffRenyiEntropyPowerMeasure_ne_top_of_lt_one {α : ℝ≥0∞} (hα : 0 < α)
    (hlt1 : α < 1) {μ : Measure E} (hμ : MeasureTheory.IsLogConcaveMeasure μ) :
    diffRenyiEntropyPowerMeasure α μ ≠ ⊤ := by
  by_cases hd : Module.finrank ℝ E = 0
  · simp [diffRenyiEntropyPowerMeasure_def, hd]
  obtain ⟨hprob, F, hF_meas, hF_lc, hμF⟩ := hμ
  obtain ⟨x₀, A, B, _, hB, hbound⟩ :=
    MeasureTheory.IsLogConcaveMeasure.exists_exp_decay_density hprob hF_lc hμF
  have hF_le_A : ∀ x : E, F x ≤ ENNReal.ofReal A := fun x ↦ by
    refine (hbound x).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp_le : Real.exp (-B * ‖x - x₀‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg (x - x₀)])
    nlinarith
  have hF_one : ∫⁻ x : E, F x = 1 := by
    have hu := hprob.measure_univ
    rwa [hμF, withDensity_apply F MeasurableSet.univ, Measure.restrict_univ] at hu
  set a : ℝ := α.toReal
  have h0 : α ≠ 0 := hα.ne'
  have h1 : α ≠ 1 := hlt1.ne
  have htop : α ≠ ⊤ := (hlt1.trans ENNReal.one_lt_top).ne
  have ha_pos : 0 < a := ENNReal.toReal_pos h0 htop
  have ha_lt1 : a < 1 := by
    simpa using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hlt1
  set θ : ℝ := (1 - a) / (2 - a)
  have hθ₀ : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ₁ : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h1θ_pos : 0 < 1 - θ := by
    have h1θ_eq : 1 - θ = 1 / (2 - a) := by
      dsimp only [θ]; field_simp [show 2 - a ≠ 0 by linarith]; ring
    rw [h1θ_eq]; exact div_pos zero_lt_one (by linarith)
  have hr_eq : (1 - θ) * a + θ * 2 = 1 := by
    dsimp only [θ]; field_simp [show 2 - a ≠ 0 by linarith]; ring
  have hPL := lintegral_rpow_logConcave_ge (E := E) hF_meas hF_lc ha_pos two_pos hθ₀ hθ₁
  dsimp only at hPL
  rw [hr_eq, one_pow, ENNReal.ofReal_one, one_mul,
    show (∫⁻ x : E, F x ^ (1 : ℝ)) = 1 by simpa using hF_one] at hPL
  have hI2_pos : 0 < ∫⁻ x : E, F x ^ (2 : ℝ) := by
    by_contra hnot
    have hzero : (∫⁻ x : E, F x ^ (2 : ℝ)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    have hae0 : ∀ᵐ x : E ∂volume, F x = 0 := by
      filter_upwards [(lintegral_eq_zero_iff (hF_meas.pow_const 2)).mp hzero] with x hx
      by_contra hFx
      exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hFx)
        (ne_of_lt ((hF_le_A x).trans_lt ENNReal.ofReal_lt_top))).ne' hx
    exact zero_ne_one (((lintegral_eq_zero_iff hF_meas).mpr hae0).symm.trans hF_one)
  have hQ_pos : 0 < (ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) *
      ∫⁻ x : E, F x ^ (2 : ℝ)) ^ θ := by
    have hI2_top : (∫⁻ x : E, F x ^ (2 : ℝ)) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal A * ∫⁻ x : E, F x) ?_ ?_)
      · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x ↦ ?_
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, sq]
        exact mul_le_mul_of_nonneg_right (hF_le_A x) zero_le
      · rw [hF_one, mul_one]; exact ENNReal.ofReal_lt_top
    exact ENNReal.rpow_pos
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos two_pos _)).ne' hI2_pos.ne')
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI2_top)
  have hIa_top : (∫⁻ x : E, F x ^ a) ≠ ⊤ := by
    intro hItop
    have had_ne : ENNReal.ofReal (a ^ Module.finrank ℝ E) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos ha_pos _)).ne'
    rw [hItop, ENNReal.mul_top had_ne, ENNReal.top_rpow_of_pos h1θ_pos,
      ENNReal.top_mul hQ_pos.ne'] at hPL
    exact ENNReal.top_ne_one (top_unique hPL).symm
  have hac : μ ≪ volume := hμF ▸ withDensity_absolutelyContinuous volume F
  have hrn : μ.rnDeriv volume =ᵐ[volume] F := hμF ▸ Measure.rnDeriv_withDensity volume hF_meas
  have hlint_eq : (∫⁻ x : E, (μ.rnDeriv volume x) ^ a) = ∫⁻ x : E, F x ^ a :=
    lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [diffRenyiEntropyPowerMeasure_of_ne_of_ac hd h0 h1 htop hac, hlint_eq]
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  exact ENNReal.rpow_ne_top_of_nonneg
    (div_nonneg zero_le_two (mul_nonneg hd_pos.le (sub_pos.mpr ha_lt1).le)) hIa_top

/-- Every log-concave Borel probability measure $\mu$ on `E` has finite variance-homogeneous Rényi
entropy power $N_\alpha(\mu) < \infty$ for every order $\alpha \in (0, \infty]$. -/
theorem diffRenyiEntropyPowerMeasure_ne_top_of_isLogConcaveMeasure {α : ℝ≥0∞} (hα : 0 < α)
    {μ : Measure E} (hμ : MeasureTheory.IsLogConcaveMeasure μ) :
    diffRenyiEntropyPowerMeasure α μ ≠ ⊤ := by
  have : IsProbabilityMeasure μ := hμ.1
  rcases lt_trichotomy α 1 with hlt1 | rfl | hgt1
  · exact diffRenyiEntropyPowerMeasure_ne_top_of_lt_one hα hlt1 hμ
  · have hhalf_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
    have hhalf_lt : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact ne_of_lt ((one_le_diffRenyiEntropyPowerMeasure_of_le_one hhalf_lt.le μ).trans_lt
      (lt_top_iff_ne_top.mpr (diffRenyiEntropyPowerMeasure_ne_top_of_lt_one hhalf_pos hhalf_lt hμ)))
  · exact diffRenyiEntropyPowerMeasure_ne_top_of_one_lt hgt1 μ

/-- **Sharp reverse Rényi entropy power inequality for log-concave probability measures**
(Bobkov–Madiman 2011, Fradelizi–Madiman–Wang 2016): for every log-concave Borel probability
measure $\mu$ on `E` and every subcritical order $\alpha \in (0, 1)$,
$$e^2 \alpha^{\frac{2}{1 - \alpha}} N_\alpha(\mu) \le N_1(\mu).$$ -/
theorem mul_diffRenyiEntropyPowerMeasure_le_one_of_isLogConcaveMeasure
    {α : ℝ≥0∞} (hα₀ : 0 < α) (hα₁ : α < 1)
    {μ : Measure E} (hμ : MeasureTheory.IsLogConcaveMeasure μ) :
    ENNReal.ofReal (Real.exp 2 * α.toReal ^ (2 / (1 - α.toReal))) *
        diffRenyiEntropyPowerMeasure α μ ≤
      diffRenyiEntropyPowerMeasure 1 μ := by
  have : IsProbabilityMeasure μ := hμ.1
  by_cases hd : Module.finrank ℝ E = 0
  · simp [diffRenyiEntropyPowerMeasure_def, hd]
  set d := Module.finrank ℝ E
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  obtain ⟨hprob, F, hF_meas, hF_lc, hμF⟩ := hμ
  obtain ⟨x₀, A, B, hA, _, hbound⟩ :=
    MeasureTheory.IsLogConcaveMeasure.exists_exp_decay_density hprob hF_lc hμF
  have hF_le_A : ∀ x : E, F x ≤ ENNReal.ofReal A := fun x ↦ by
    refine (hbound x).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp_le : Real.exp (-B * ‖x - x₀‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg (x - x₀), ‹0 < B›])
    nlinarith
  have hF_one : ∫⁻ x : E, F x = 1 := by
    have hu := hprob.measure_univ
    rwa [hμF, withDensity_apply F MeasurableSet.univ, Measure.restrict_univ] at hu
  have hac : μ ≪ volume := hμF ▸ withDensity_absolutelyContinuous volume F
  have hrn : μ.rnDeriv volume =ᵐ[volume] F := hμF ▸ Measure.rnDeriv_withDensity volume hF_meas
  set a : ℝ := α.toReal
  have h0 : α ≠ 0 := hα₀.ne'
  have h1 : α ≠ 1 := hα₁.ne
  have htop : α ≠ ⊤ := (hα₁.trans ENNReal.one_lt_top).ne
  have ha_pos : 0 < a := ENNReal.toReal_pos h0 htop
  have ha_lt1 : a < 1 := by
    simpa using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hα₁
  have hstep : ∀ (p : ℝ), 1 < p →
      ENNReal.ofReal (p ^ (2 / (p - 1)) * a ^ (2 / (1 - a))) *
        diffRenyiEntropyPowerMeasure α μ ≤
        diffRenyiEntropyPowerMeasure 1 μ := by
    intro p hp1
    have hp_pos : 0 < p := zero_lt_one.trans hp1
    set θ : ℝ := (1 - a) / (p - a)
    have hpa_pos : 0 < p - a := by linarith
    have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt1
    have hp_sub1_pos : 0 < p - 1 := sub_pos.mpr hp1
    have hθ₀ : 0 ≤ θ := div_nonneg h1a_pos.le hpa_pos.le
    have hθ₁ : θ ≤ 1 := (div_le_one hpa_pos).mpr (by linarith)
    have h1θ_eq : 1 - θ = (p - 1) / (p - a) := by
      dsimp only [θ]; field_simp [hpa_pos.ne']; ring
    have h1θ_pos : 0 < 1 - θ := h1θ_eq ▸ div_pos hp_sub1_pos hpa_pos
    have hr_eq : (1 - θ) * a + θ * p = 1 := by
      dsimp only [θ]; field_simp [hpa_pos.ne']; ring
    have hPL := lintegral_rpow_logConcave_ge (E := E) hF_meas hF_lc ha_pos hp_pos hθ₀ hθ₁
    dsimp only at hPL
    rw [hr_eq, one_pow, ENNReal.ofReal_one, one_mul,
      show (∫⁻ x : E, F x ^ (1 : ℝ)) = 1 by simpa using hF_one] at hPL
    set Ia := ∫⁻ x : E, F x ^ a
    set Ip := ∫⁻ x : E, F x ^ p
    have hIp_pos : 0 < Ip := by
      by_contra hnot
      have hzero : Ip = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
      have hae0 : ∀ᵐ x : E ∂volume, F x = 0 := by
        filter_upwards [(lintegral_eq_zero_iff (hF_meas.pow_const p)).mp hzero] with x hx
        by_contra hFx
        exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hFx)
          (ne_of_lt ((hF_le_A x).trans_lt ENNReal.ofReal_lt_top))).ne' hx
      exact zero_ne_one (((lintegral_eq_zero_iff hF_meas).mpr hae0).symm.trans hF_one)
    have hIp_top : Ip ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt
        (b := ENNReal.ofReal (A ^ (p - 1)) * ∫⁻ x : E, F x) ?_ ?_)
      · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x ↦ ?_
        by_cases hFx : F x = 0
        · simp [hFx, ENNReal.zero_rpow_of_pos hp_pos]
        · have hFx_top : F x ≠ ⊤ := ne_of_lt ((hF_le_A x).trans_lt ENNReal.ofReal_lt_top)
          have hsplit : F x ^ p = F x ^ (p - 1) * F x := by
            conv_lhs => rw [show p = (p - 1) + 1 by ring]
            rw [ENNReal.rpow_add _ _ hFx hFx_top, ENNReal.rpow_one]
          rw [hsplit, ← ENNReal.ofReal_rpow_of_pos hA]
          exact mul_le_mul_of_nonneg_right
            (ENNReal.rpow_le_rpow (hF_le_A x) hp_sub1_pos.le) zero_le
      · rw [hF_one, mul_one]; exact ENNReal.ofReal_lt_top
    set P := ENNReal.ofReal (p ^ d) * Ip
    have hP_pos : 0 < P := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hp_pos d)).ne'
      hIp_pos.ne'
    have hP_top : P ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIp_top
    have hdiv : (ENNReal.ofReal (a ^ d) * Ia) ^ (1 - θ) ≤ (P ^ θ)⁻¹ :=
      ENNReal.le_inv_iff_mul_le.mpr hPL
    rw [← ENNReal.rpow_neg] at hdiv
    set s : ℝ := 2 / ((d : ℝ) * (1 - a) * (1 - θ))
    have hs_pos : 0 < s := div_pos two_pos (mul_pos (mul_pos hd_pos h1a_pos) h1θ_pos)
    have hrpow := ENNReal.rpow_le_rpow hdiv hs_pos.le
    have hexp_lhs : (1 - θ) * s = 2 / ((d : ℝ) * (1 - a)) := by
      dsimp only [s]; field_simp [hd_pos.ne', h1a_pos.ne', h1θ_pos.ne']
    have hexp_rhs : -θ * s = 2 / ((d : ℝ) * (1 - p)) := by
      dsimp only [s, θ]
      rw [h1θ_eq]
      field_simp [hd_pos.ne', h1a_pos.ne', hp_sub1_pos.ne', hpa_pos.ne',
        (sub_neg.mpr hp1).ne]
      ring
    rw [← ENNReal.rpow_mul, hexp_lhs, ← ENNReal.rpow_mul, hexp_rhs,
      ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_two (mul_nonneg hd_pos.le h1a_pos.le)),
      ENNReal.mul_rpow_of_ne_top (ENNReal.ofReal_ne_top) hIp_top] at hrpow
    have had_rpow : (ENNReal.ofReal (a ^ d)) ^ (2 / ((d : ℝ) * (1 - a))) =
        ENNReal.ofReal (a ^ (2 / (1 - a))) := by
      rw [ENNReal.ofReal_rpow_of_pos (pow_pos ha_pos d), ← Real.rpow_natCast a d,
        ← Real.rpow_mul ha_pos.le]
      congr 2
      field_simp [hd_pos.ne', h1a_pos.ne']
    have hpd_rpow : (ENNReal.ofReal (p ^ d)) ^ (2 / ((d : ℝ) * (1 - p))) =
        ENNReal.ofReal (p ^ (-2 / (p - 1))) := by
      rw [ENNReal.ofReal_rpow_of_pos (pow_pos hp_pos d), ← Real.rpow_natCast p d,
        ← Real.rpow_mul hp_pos.le]
      congr 2
      field_simp [hd_pos.ne', hp_sub1_pos.ne', (sub_neg.mpr hp1).ne]
      ring
    have hNa_eq : diffRenyiEntropyPowerMeasure α μ = Ia ^ (2 / ((d : ℝ) * (1 - a))) := by
      rw [diffRenyiEntropyPowerMeasure_of_ne_of_ac hd h0 h1 htop hac]
      congr 1
      exact lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
    set β : ℝ≥0∞ := ENNReal.ofReal p
    have hβ_gt1 : 1 < β := (ENNReal.one_lt_ofReal).mpr hp1
    have hNp_eq : diffRenyiEntropyPowerMeasure β μ = Ip ^ (2 / ((d : ℝ) * (1 - p))) := by
      rw [diffRenyiEntropyPowerMeasure_of_ne_of_ac hd (zero_lt_one.trans hβ_gt1).ne'
        hβ_gt1.ne' ENNReal.ofReal_ne_top hac, ENNReal.toReal_ofReal hp_pos.le]
      congr 1
      exact lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [had_rpow, hpd_rpow, ← hNa_eq, ← hNp_eq] at hrpow
    have hmul := mul_le_mul_of_nonneg_left hrpow
      (zero_le (a := ENNReal.ofReal (p ^ (2 / (p - 1)))))
    have hcancel_p : ENNReal.ofReal (p ^ (2 / (p - 1))) *
        (ENNReal.ofReal (p ^ (-2 / (p - 1))) * diffRenyiEntropyPowerMeasure β μ) =
        diffRenyiEntropyPowerMeasure β μ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hp_pos.le _),
        ← Real.rpow_add hp_pos, show 2 / (p - 1) + -2 / (p - 1) = 0 by ring,
        Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rw [hcancel_p, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hp_pos.le _)] at hmul
    exact hmul.trans (diffRenyiEntropyPowerMeasure_le_one_of_one_le hβ_gt1.le μ)
  have hNα_top : diffRenyiEntropyPowerMeasure α μ ≠ ⊤ :=
    diffRenyiEntropyPowerMeasure_ne_top_of_isLogConcaveMeasure hα₀ ⟨hprob, F, hF_meas, hF_lc, hμF⟩
  have htend_const : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal
        (((1 + ((n : ℝ) + 1)⁻¹) ^ (2 / ((n : ℝ) + 1)⁻¹)) * a ^ (2 / (1 - a))) *
        diffRenyiEntropyPowerMeasure α μ)
      atTop
      (𝓝 (ENNReal.ofReal (Real.exp 2 * a ^ (2 / (1 - a))) *
        diffRenyiEntropyPowerMeasure α μ)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr hNα_top)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_rpow_two_div_sub_one.mul_const _)
  refine le_of_tendsto htend_const (Eventually.of_forall fun n ↦ ?_)
  have hp_gt1 : 1 < 1 + ((n : ℝ) + 1)⁻¹ := lt_add_of_pos_right 1 (by positivity)
  simpa [add_sub_cancel_left] using hstep (1 + ((n : ℝ) + 1)⁻¹) hp_gt1

/-- The **one-sided standard exponential probability measure** $\mu_{\mathrm{exp}}$ on $\mathbb{R}$
with density $e^{-x} \mathbf{1}_{(0, \infty)}(x)$ with respect to Lebesgue `volume`. -/
def oneSidedExpMeasure : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦ ENNReal.ofReal ((Ioi (0 : ℝ)).indicator (fun y ↦ Real.exp (-y)) x)

theorem oneSidedExpMeasure_def :
    oneSidedExpMeasure = volume.withDensity fun x : ℝ ↦
      ENNReal.ofReal ((Ioi (0 : ℝ)).indicator (fun y ↦ Real.exp (-y)) x) := rfl

private lemma isLogConcaveDensity_oneSidedExpPDF :
    MeasureTheory.IsLogConcaveDensity ((Ioi (0 : ℝ)).indicator fun x ↦ Real.exp (-x)) := by
  set φ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun x ↦ Real.exp (-x)
  have hφ_nn : ∀ x : ℝ, 0 ≤ φ x := fun x ↦ indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x
  have hφ_int : Integrable φ volume :=
    (integrableOn_exp_neg_Ioi 0).integrable_indicator measurableSet_Ioi
  have hφ_one : ∫ x : ℝ, φ x = 1 := by
    rw [integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi_zero]
  have hφ_lc : TauCeti.LogConcave (fun x : ℝ ↦ ENNReal.ofReal (φ x)) := by
    have hrew : (fun x : ℝ ↦ ENNReal.ofReal (φ x)) =
        (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x))) *
          (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [φ, hx]
    rw [hrew]
    refine (TauCeti.logConcave_ofReal_exp_iff.mpr ?_).mul ((convex_Ioi 0).logConcave_indicator 1)
    exact (convexOn_id (convex_univ (𝕜 := ℝ) (E := ℝ))).neg
  exact (MeasureTheory.isLogConcaveDensity_def φ).mpr
    ⟨(isProbabilityDensity_def φ).mpr ⟨hφ_nn, hφ_int, hφ_one⟩, hφ_lc⟩

/-- The one-sided exponential measure `oneSidedExpMeasure` on $\mathbb{R}$ is a log-concave Borel
probability measure. -/
theorem isLogConcaveMeasure_oneSidedExpMeasure :
    MeasureTheory.IsLogConcaveMeasure oneSidedExpMeasure :=
  isLogConcaveDensity_oneSidedExpPDF.isLogConcaveMeasure_withDensity

/-- `IsProbabilityMeasure` instance for `oneSidedExpMeasure`. -/
instance instIsProbabilityMeasureOneSidedExpMeasure :
    IsProbabilityMeasure oneSidedExpMeasure :=
  isLogConcaveMeasure_oneSidedExpMeasure.1

/-- The Shannon differential entropy power of `oneSidedExpMeasure` on $\mathbb{R}$ equals $e^2$. -/
theorem diffRenyiEntropyPowerMeasure_one_oneSidedExpMeasure :
    diffRenyiEntropyPowerMeasure 1 oneSidedExpMeasure = ENNReal.ofReal (Real.exp 2) := by
  set φ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun x ↦ Real.exp (-x)
  have hφ_meas : Measurable φ :=
    (Real.continuous_exp.comp continuous_neg).measurable.indicator measurableSet_Ioi
  have hφ_nn : ∀ x : ℝ, 0 ≤ φ x := fun x ↦ indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x
  have hfin1 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have hd : Module.finrank ℝ ℝ ≠ 0 := by simp
  have hφ_log_eq : (fun x : ℝ ↦ φ x * Real.log (φ x)) =
      (Ioi (0 : ℝ)).indicator (fun x ↦ -(x * Real.exp (-x))) := funext fun x ↦ by
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp [φ, hx, Real.log_exp, mul_comm]
    · simp [φ, hx]
  have hcont_xe : Continuous fun x : ℝ ↦ x * Real.exp (-x) := by fun_prop
  have hderiv_xe : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ -(t + 1) * Real.exp (-t)) (x * Real.exp (-x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1) x := ((hasDerivAt_id x).add_const 1).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    convert h1.mul h2 using 1
    ring
  have hprim : ∀ b : ℝ,
      (∫ x in (0 : ℝ)..b, x * Real.exp (-x)) = 1 - (b + 1) * Real.exp (-b) := fun b ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv_xe x)
      (hcont_xe.intervalIntegrable 0 b)]
    simp; ring
  have hx_exp_int : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x)) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded 1 0
      (fun b ↦ (hcont_xe.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self) tendsto_id ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with b hb
    have heq_on : EqOn (fun x : ℝ ↦ ‖x * Real.exp (-x)‖)
        (fun x : ℝ ↦ x * Real.exp (-x)) (Set.uIcc 0 b) := fun x hx ↦ by
      rw [Set.uIcc_of_le hb] at hx
      exact Real.norm_of_nonneg (mul_nonneg hx.1 (Real.exp_pos _).le)
    dsimp only [id]
    rw [intervalIntegral.integral_congr heq_on, hprim b]
    have hnn : 0 ≤ (b + 1) * Real.exp (-b) := mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  have hx_exp_val : (∫ x : ℝ in Ioi 0, x * Real.exp (-x)) = 1 := by
    have htend := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hx_exp_int tendsto_id
    simp_rw [hprim] at htend
    have hlim : Tendsto (fun b : ℝ ↦ 1 - (b + 1) * Real.exp (-b)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun b : ℝ ↦ b * Real.exp (-b)) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
      have h2 : Tendsto (fun b : ℝ ↦ Real.exp (-b)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have hsum : Tendsto (fun b : ℝ ↦ (b + 1) * Real.exp (-b)) atTop (𝓝 0) := by
        simpa [add_mul, one_mul] using h1.add h2
      simpa using tendsto_const_nhds.sub hsum
    exact tendsto_nhds_unique htend hlim
  have hint_flog : Integrable (fun x : ℝ ↦ φ x * Real.log (φ x)) volume := by
    rw [hφ_log_eq]
    exact hx_exp_int.neg.integrable_indicator measurableSet_Ioi
  rw [oneSidedExpMeasure_def, diffRenyiEntropyPowerMeasure_withDensity_ofReal 1
    hφ_meas.aemeasurable, varianceRenyiEntropyPower_one_of_integrable hd
    (Eventually.of_forall hφ_nn) hφ_meas.aemeasurable hint_flog,
    shannonEntropyPower_of_finrank_pos (by simp), hfin1, Nat.cast_one, div_one,
    shannonDiffEntropy_def, hφ_log_eq, integral_indicator measurableSet_Ioi,
    integral_neg, hx_exp_val, neg_neg, mul_one]

/-- **Exact reverse Rényi attainment on the one-sided exponential law**: for every subcritical order
$\alpha \in (0, 1)$, `oneSidedExpMeasure` attains exact equality
$$e^2 \alpha^{\frac{2}{1 - \alpha}} N_\alpha(\mu_{\mathrm{exp}}) = N_1(\mu_{\mathrm{exp}}).$$ -/
theorem mul_diffRenyiEntropyPowerMeasure_oneSidedExpMeasure_eq_one {α : ℝ≥0∞}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    ENNReal.ofReal (Real.exp 2 * α.toReal ^ (2 / (1 - α.toReal))) *
      diffRenyiEntropyPowerMeasure α oneSidedExpMeasure =
        diffRenyiEntropyPowerMeasure 1 oneSidedExpMeasure := by
  set φ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun x ↦ Real.exp (-x)
  have hφ_meas : Measurable φ :=
    (Real.continuous_exp.comp continuous_neg).measurable.indicator measurableSet_Ioi
  have hfin1 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have hd : Module.finrank ℝ ℝ ≠ 0 := by simp
  set a : ℝ := α.toReal
  have h0 : α ≠ 0 := hα₀.ne'
  have h1 : α ≠ 1 := hα₁.ne
  have htop : α ≠ ⊤ := (hα₁.trans ENNReal.one_lt_top).ne
  have ha_pos : 0 < a := ENNReal.toReal_pos h0 htop
  rw [diffRenyiEntropyPowerMeasure_one_oneSidedExpMeasure, oneSidedExpMeasure_def,
    diffRenyiEntropyPowerMeasure_withDensity_ofReal α hφ_meas.aemeasurable,
    varianceRenyiEntropyPower_of_ne hd h0 h1 htop, hfin1, Nat.cast_one, one_mul]
  have hpow_eq : (fun x : ℝ ↦ ENNReal.ofReal (φ x) ^ a) =
      (Ioi (0 : ℝ)).indicator (fun x ↦ ENNReal.ofReal (Real.exp ((-a) * x))) := funext fun x ↦ by
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [φ, indicator_of_mem hx]
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, neg_mul, mul_comm x a,
        neg_mul]
    · simp [φ, hx, ENNReal.zero_rpow_of_pos ha_pos]
  have hlint_a : (∫⁻ x : ℝ, ENNReal.ofReal (φ x) ^ a) = ENNReal.ofReal a⁻¹ := by
    rw [hpow_eq, lintegral_indicator measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha_pos) 0)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      integral_exp_mul_Ioi (neg_lt_zero.mpr ha_pos) 0]
    simp [div_eq_inv_mul]
  rw [hlint_a, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr ha_pos),
    Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos 2).le (Real.rpow_nonneg ha_pos.le _)),
    mul_assoc, ← Real.rpow_add ha_pos, show 2 / (1 - a) + -(2 / (1 - a)) = 0 by ring,
    Real.rpow_zero, mul_one]

/-- **Sharpness of the reverse Rényi entropy power constant**: there exists a log-concave Borel
probability measure on $\mathbb{R}$ (namely `oneSidedExpMeasure`) with $N_1(\mu) = e^2$ attaining
exact equality $e^2 \alpha^{\frac{2}{1 - \alpha}} N_\alpha(\mu) = N_1(\mu)$ for every
$\alpha \in (0, 1)$. -/
theorem exists_isLogConcaveMeasure_real_reverse_renyi_eq :
    ∃ μ : Measure ℝ, MeasureTheory.IsLogConcaveMeasure μ ∧
      diffRenyiEntropyPowerMeasure 1 μ = ENNReal.ofReal (Real.exp 2) ∧
      ∀ {α : ℝ≥0∞}, 0 < α → α < 1 →
        ENNReal.ofReal (Real.exp 2 * α.toReal ^ (2 / (1 - α.toReal))) *
          diffRenyiEntropyPowerMeasure α μ = diffRenyiEntropyPowerMeasure 1 μ :=
  ⟨oneSidedExpMeasure, isLogConcaveMeasure_oneSidedExpMeasure,
    diffRenyiEntropyPowerMeasure_one_oneSidedExpMeasure,
    fun hα₀ hα₁ ↦ mul_diffRenyiEntropyPowerMeasure_oneSidedExpMeasure_eq_one hα₀ hα₁⟩

end ReverseRenyiComparison

/-! ### The Log-Concave Rényi Entropy Power Inequality Across $\alpha \in [0, \infty]$ -/

section LogConcaveEPI
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Explicit dimension-free and summand-count-free **log-concave Rényi entropy power inequality
constant** across the entire extended order range $\alpha \in [0, \infty]$:
$$c_{\mathrm{LC}}(\alpha) = \begin{cases}
  1, & \alpha = 0, \\
  e^2 \alpha^{\frac{2}{1 - \alpha}}, & 0 < \alpha < 1, \\
  \mathrm{renyiEPIConst}(\alpha), & 1 \le \alpha \le \infty.
\end{cases}$$ -/
def logConcaveRenyiEPIConst (α : ℝ≥0∞) : ℝ :=
  if α = 0 then 1
  else if α < 1 then Real.exp 2 * α.toReal ^ (2 / (1 - α.toReal))
  else renyiEPIConst α

/-- Unfolding lemma for `logConcaveRenyiEPIConst`. -/
theorem logConcaveRenyiEPIConst_def (α : ℝ≥0∞) :
    logConcaveRenyiEPIConst α =
      if α = 0 then 1
      else if α < 1 then Real.exp 2 * α.toReal ^ (2 / (1 - α.toReal))
      else renyiEPIConst α := rfl

@[simp]
theorem logConcaveRenyiEPIConst_zero : logConcaveRenyiEPIConst 0 = 1 := by
  simp [logConcaveRenyiEPIConst_def]

@[simp]
theorem logConcaveRenyiEPIConst_one : logConcaveRenyiEPIConst 1 = 1 := by
  simp [logConcaveRenyiEPIConst_def]

@[simp]
theorem logConcaveRenyiEPIConst_top : logConcaveRenyiEPIConst ⊤ = (Real.exp 1)⁻¹ := by
  simp [logConcaveRenyiEPIConst_def]

theorem logConcaveRenyiEPIConst_of_pos_of_lt_one {α : ℝ≥0∞} (h0 : 0 < α) (h1 : α < 1) :
    logConcaveRenyiEPIConst α = Real.exp 2 * α.toReal ^ (2 / (1 - α.toReal)) := by
  simp [logConcaveRenyiEPIConst_def, h0.ne', h1]

theorem logConcaveRenyiEPIConst_of_one_le {α : ℝ≥0∞} (h1 : 1 ≤ α) :
    logConcaveRenyiEPIConst α = renyiEPIConst α := by
  have h0 : α ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have hnot_lt : ¬ α < 1 := not_lt.mpr h1
  simp [logConcaveRenyiEPIConst_def, h0, hnot_lt]

/-- Strict positivity $0 < c_{\mathrm{LC}}(\alpha)$ for **every** extended order
$\alpha \in [0, \infty]$. -/
theorem logConcaveRenyiEPIConst_pos (α : ℝ≥0∞) : 0 < logConcaveRenyiEPIConst α := by
  by_cases h0 : α = 0
  · subst h0; simp
  by_cases h1 : α < 1
  · rw [logConcaveRenyiEPIConst_of_pos_of_lt_one (pos_iff_ne_zero.mpr h0) h1]
    have ha_pos : 0 < α.toReal := ENNReal.toReal_pos h0 (h1.trans ENNReal.one_lt_top).ne
    exact mul_pos (Real.exp_pos 2) (Real.rpow_pos_of_pos ha_pos _)
  · rw [logConcaveRenyiEPIConst_of_one_le (not_lt.mp h1)]
    exact renyiEPIConst_pos (not_lt.mp h1)

/-- Nonnegativity $0 \le c_{\mathrm{LC}}(\alpha)$ for all $\alpha \in [0, \infty]$. -/
theorem logConcaveRenyiEPIConst_nonneg (α : ℝ≥0∞) : 0 ≤ logConcaveRenyiEPIConst α :=
  (logConcaveRenyiEPIConst_pos α).le

/-- Strict sub-unity $c_{\mathrm{LC}}(\alpha) < 1$ for every
$\alpha \in (0, 1) \cup (1, \infty]$. -/
theorem logConcaveRenyiEPIConst_lt_one {α : ℝ≥0∞} (h0 : α ≠ 0) (h1 : α ≠ 1) :
    logConcaveRenyiEPIConst α < 1 := by
  rcases lt_trichotomy α 1 with hlt1 | rfl | hgt1
  · rw [logConcaveRenyiEPIConst_of_pos_of_lt_one (pos_iff_ne_zero.mpr h0) hlt1]
    have htop : α ≠ ⊤ := (hlt1.trans ENNReal.one_lt_top).ne
    have ha_pos : 0 < α.toReal := ENNReal.toReal_pos h0 htop
    have ha_lt1 : α.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hlt1
    rw [Real.rpow_def_of_pos ha_pos, ← Real.exp_add, Real.exp_lt_one_iff]
    have hlog := Real.log_lt_sub_one_of_pos ha_pos ha_lt1.ne
    have hdiv : Real.log α.toReal * (2 / (1 - α.toReal)) < -2 := by
      rw [mul_div_assoc', div_lt_iff₀ (sub_pos.mpr ha_lt1)]
      linarith
    linarith
  · exact absurd rfl h1
  · rw [logConcaveRenyiEPIConst_of_one_le hgt1.le]
    exact renyiEPIConst_lt_one hgt1

/-- Upper bound $c_{\mathrm{LC}}(\alpha) \le 1$ for all $\alpha \in [0, \infty]$. -/
theorem logConcaveRenyiEPIConst_le_one (α : ℝ≥0∞) : logConcaveRenyiEPIConst α ≤ 1 := by
  by_cases h0 : α = 0
  · subst h0; simp
  by_cases h1 : α = 1
  · subst h1; simp
  exact (logConcaveRenyiEPIConst_lt_one h0 h1).le

/-- **Marsiglietti–Melbourne / Bobkov–Marsiglietti Rényi entropy power inequality for log-concave
probability measures** (`piMeasureConv` form): for any finite family of log-concave Borel
probability measures $(\mu_i)_{i \in \iota}$ on `E` and every order $\alpha \in [0, \infty]$,
$$c_{\mathrm{LC}}(\alpha) \sum_{i \in \iota} N_\alpha(\mu_i) \le
  N_\alpha(\mathrm{piMeasureConv}\,\mu),$$
where $c_{\mathrm{LC}}(\alpha) > 0$ depends only on $\alpha$. -/
theorem logConcaveRenyiEPIConst_mul_sum_le_piMeasureConv {ι : Type*} [Fintype ι]
    (α : ℝ≥0∞) {μ : ι → Measure E} (hμ : ∀ i, MeasureTheory.IsLogConcaveMeasure (μ i)) :
    ENNReal.ofReal (logConcaveRenyiEPIConst α) *
        ∑ i, diffRenyiEntropyPowerMeasure α (μ i) ≤
      diffRenyiEntropyPowerMeasure α (piMeasureConv μ) := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (hμ i).1
  by_cases h0 : α = 0
  · subst h0
    simp only [logConcaveRenyiEPIConst_zero, ENNReal.ofReal_one, one_mul]
    exact sum_diffRenyiEntropyPowerMeasure_zero_le_piMeasureConv μ
  by_cases h1_le : 1 ≤ α
  · rw [logConcaveRenyiEPIConst_of_one_le h1_le]
    exact renyiEPIConst_mul_sum_le_piMeasureConv h1_le μ
  have hlt1 : α < 1 := not_le.mp h1_le
  rw [Finset.mul_sum]
  calc ∑ i, ENNReal.ofReal (logConcaveRenyiEPIConst α) *
          diffRenyiEntropyPowerMeasure α (μ i)
      ≤ ∑ i, diffRenyiEntropyPowerMeasure 1 (μ i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [logConcaveRenyiEPIConst_of_pos_of_lt_one (pos_iff_ne_zero.mpr h0) hlt1]
        exact mul_diffRenyiEntropyPowerMeasure_le_one_of_isLogConcaveMeasure
          (pos_iff_ne_zero.mpr h0) hlt1 (hμ i)
    _ ≤ diffRenyiEntropyPowerMeasure 1 (piMeasureConv μ) :=
        sum_diffRenyiEntropyPowerMeasure_one_le_piMeasureConv μ
    _ ≤ diffRenyiEntropyPowerMeasure α (piMeasureConv μ) :=
        one_le_diffRenyiEntropyPowerMeasure_of_le_one hlt1.le (piMeasureConv μ)

/-- **Mutually independent random-vector form of the log-concave Rényi entropy power inequality**:
for mutually independent log-concave `E`-valued random vectors $(X_i)_{i \in \iota}$ on a
probability space $(\Omega, P)$ and every order $\alpha \in [0, \infty]$,
$$c_{\mathrm{LC}}(\alpha) \sum_{i \in \iota} N_\alpha(P.\mathrm{map}\,(X_i)) \le
  N_\alpha\Bigl(P.\mathrm{map}\,\Bigl(\sum_{i \in \iota} X_i\Bigr)\Bigr).$$ -/
theorem logConcaveRenyiEPIConst_mul_sum_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ι : Type*} [Fintype ι] (α : ℝ≥0∞)
    {X : ι → Ω → E} (hIndep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P)
    (hlc : ∀ i, MeasureTheory.IsLogConcaveMeasure (P.map (X i))) :
    ENNReal.ofReal (logConcaveRenyiEPIConst α) *
        ∑ i, diffRenyiEntropyPowerMeasure α (P.map (X i)) ≤
      diffRenyiEntropyPowerMeasure α (P.map fun ω ↦ ∑ i, X i ω) := by
  have hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (P.map (X i)) P := fun i ↦ ⟨hX i, rfl⟩
  rw [(hasLaw_sum_of_iIndepFun hIndep hLaw).map_eq]
  exact logConcaveRenyiEPIConst_mul_sum_le_piMeasureConv α hlc

/-- Density-form corollary for mutually independent random vectors $(X_i)_{i \in \iota}$ with
log-concave Lebesgue densities $(f_i)_{i \in \iota}$ (`MeasureTheory.IsLogConcaveDensity (f i)` and
`P.map (X i) = volume.withDensity (ENNReal.ofReal ∘ f i)`): for every $\alpha \in [0, \infty]$,
$$c_{\mathrm{LC}}(\alpha) \sum_{i \in \iota} N_\alpha(f_i) \le
  N_\alpha\Bigl(P.\mathrm{map}\,\Bigl(\sum_{i \in \iota} X_i\Bigr)\Bigr).$$ -/
theorem sum_varianceRenyiEntropyPower_le_of_iIndepFun_hasPDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ι : Type*} [Fintype ι] (α : ℝ≥0∞)
    {X : ι → Ω → E} {f : ι → E → ℝ}
    (hIndep : ProbabilityTheory.iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (hf_lc : ∀ i, MeasureTheory.IsLogConcaveDensity (f i))
    (hmap : ∀ i, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) :
    ENNReal.ofReal (logConcaveRenyiEPIConst α) *
        ∑ i, varianceRenyiEntropyPower α (f i) ≤
      diffRenyiEntropyPowerMeasure α (P.map fun ω ↦ ∑ i, X i ω) := by
  have hlc : ∀ i, MeasureTheory.IsLogConcaveMeasure (P.map (X i)) := fun i ↦
    hmap i ▸ (hf_lc i).isLogConcaveMeasure_withDensity
  have hsum : (∑ i, varianceRenyiEntropyPower α (f i)) =
      ∑ i, diffRenyiEntropyPowerMeasure α (P.map (X i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmap i, diffRenyiEntropyPowerMeasure_withDensity_ofReal α
      (hf_lc i).isProbabilityDensity.integrable.aemeasurable]
  rw [hsum]
  exact logConcaveRenyiEPIConst_mul_sum_le_of_iIndepFun α hIndep hX hlc

end LogConcaveEPI

end InformationTheory
end
