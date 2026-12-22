module

public import PaperLib.Probability.BrownianExcursion.Defs
public import PaperLib.Probability.BrownianMotion.ExcursionPath

import PaperLib.Probability.BrownianMotion.SubBridge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.SmallBall

/-!
# Sample-Path Regularity of the Standard Brownian Excursion

This module proves sample-path regularity properties of
`ProbabilityTheory.stdBrownianExcursionMeasure` on `C(unitInterval, ℝ)` under standard Lean axioms:

* `ProbabilityTheory.ae_pos_on_Icc_stdBrownianExcursionMeasure` and
  `ProbabilityTheory.ae_pos_on_Ioo_stdBrownianExcursionMeasure`: almost-sure strict positivity on
  compact interior subintervals and on `(0, 1)`.
* `ProbabilityTheory.ae_inf_lt_left_stdBrownianExcursionMeasure` and
  `ProbabilityTheory.ae_inf_lt_right_stdBrownianExcursionMeasure`: almost-sure non-attainment of
  subinterval minima at the endpoints.
* `ProbabilityTheory.ae_sInf_ne_of_disjoint_stdBrownianExcursionMeasure`: almost-sure distinctness
  of minima on disjoint compact interior subintervals.
* `ProbabilityTheory.ae_unique_interior_min_stdBrownianExcursionMeasure`: almost-sure uniqueness
  and interiority of the minimizer on any `[a, b] ⊂ (0, 1)`.
-/

public section
noncomputable section
open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology unitInterval

namespace PaperLib.ProbabilityTheory
/-! ### 1. Product-Measure Independence, Gaussian Dominance, and Borel–Cantelli -/

private lemma indepFun_pi_of_indepFun {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → α} {g : Ω → β}
    (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g μ) :
    IndepFun (fun (b : Fin 3 → Ω) (i : Fin 3) ↦ f (b i))
      (fun (b : Fin 3 → Ω) (i : Fin 3) ↦ g (b i)) (Measure.pi (fun _ : Fin 3 ↦ μ)) := by
  have hF : Measurable (fun (b : Fin 3 → Ω) (i : Fin 3) ↦ f (b i)) :=
    Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  have hG : Measurable (fun (b : Fin 3 → Ω) (i : Fin 3) ↦ g (b i)) :=
    Measurable.of_eval fun i ↦ hg.comp (measurable_pi_apply i)
  have hfg : Measurable (fun (b : Fin 3 → Ω) (i : Fin 3) ↦ (f (b i), g (b i))) :=
    Measurable.of_eval fun i ↦ (hf.prodMk hg).comp (measurable_pi_apply i)
  rw [indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable]
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin 3)
  change (Measure.pi fun _ : Fin 3 ↦ μ).map (e ∘ fun b i ↦ (f (b i), g (b i))) = _
  rw [← Measure.map_map e.measurable hfg,
    Measure.pi_map_pi fun _ ↦ (hf.prodMk hg).aemeasurable,
    (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hind,
    Measure.pi_map_pi fun _ ↦ hf.aemeasurable, Measure.pi_map_pi fun _ ↦ hg.aemeasurable]
  have : IsProbabilityMeasure (μ.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact (measurePreserving_arrowProdEquivProdArrow α β (Fin 3)
    (fun _ ↦ μ.map f) (fun _ ↦ μ.map g)).map_eq

private lemma ae_not_mem_of_indepFun {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {S : Set (α × β)} (hS : MeasurableSet S)
    (hnull : ∀ᵐ x ∂(μ.map X), (μ.map Y) {y | (x, y) ∈ S} = 0) :
    ∀ᵐ ω ∂μ, (X ω, Y ω) ∉ S := by
  have : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ.map Y) :=
    ⟨by rw [Measure.map_apply hY MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [ae_iff, show {ω | ¬ (X ω, Y ω) ∉ S} = (fun ω ↦ (X ω, Y ω)) ⁻¹' S by ext ω; simp,
    ← Measure.map_apply (hX.prodMk hY) hS,
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind,
    Measure.prod_apply hS]
  exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)).mpr
    (by filter_upwards [hnull] with x hx; exact hx)

private lemma exp_neg_le_factorial_div_pow {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-x) ≤ (Nat.factorial k : ℝ) / x ^ k := by
  have hpow : x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
    (Finset.single_le_sum (f := fun i ↦ x ^ i / (Nat.factorial i : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg hx.le (k + 1))
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hx k), inv_mul_le_iff₀ (Real.exp_pos x)]
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ))).mp hpow
  linarith [mul_comm (Real.exp x) (Nat.factorial k : ℝ)]

private lemma volume_ac_map_toLp_pi_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) ≪
      (Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 v)).map (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) := by
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)).symm.map_eq]
  exact ((volume_pi (α := fun _ : Fin 3 ↦ ℝ)).symm ▸
    Measure.AbsolutelyContinuous.pi fun _ ↦ gaussianReal_absolutelyContinuous' 0 hv).map
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable

private lemma map_toLp_pi_gaussianReal_ac_volume {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 v)).map (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ≪
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)).symm.map_eq]
  exact ((volume_pi (α := fun _ : Fin 3 ↦ ℝ)).symm ▸
    Measure.AbsolutelyContinuous.pi fun _ ↦ gaussianReal_absolutelyContinuous 0 hv).map
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum' t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measureReal_le_inv_sum_of_pairwise_indepSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ℕ → Set Ω}
    (hEm : ∀ n, MeasurableSet (E n)) (hind : Pairwise fun i j ↦ IndepSet (E i) (E j) μ)
    (M K : ℕ) {c : ℝ} (hc : 0 < c) (hK : 1 ≤ K) (hge : ∀ n, c ≤ μ.real (E n)) :
    μ.real {ω | ¬ ∃ n ≥ M, ω ∈ E n} ≤ 1 / ((K : ℝ) * c) := by
  let J : Finset ℕ := Finset.Ico M (M + K); let f (k : ℕ) := (E k).indicator (1 : Ω → ℝ)
  let S : Ω → ℝ := fun ω ↦ ∑ k ∈ J, f k ω; let p : ℝ := ∑ k ∈ J, μ.real (E k)
  have hp_ge : (K : ℝ) * c ≤ p := by
    calc (K : ℝ) * c = ∑ _k ∈ J, c := by simp [J, Finset.sum_const]
      _ ≤ ∑ k ∈ J, μ.real (E k) := Finset.sum_le_sum fun k _ ↦ hge k
  have hp_pos : 0 < p := lt_of_lt_of_le (mul_pos (by exact_mod_cast hK) hc) hp_ge
  have hf_int (k : ℕ) : Integrable (f k) μ := (integrable_const (1 : ℝ)).indicator (hEm k)
  have hf_mul_eq (i j : ℕ) : (fun ω ↦ f i ω * f j ω) = (E i ∩ E j).indicator (1 : Ω → ℝ) := by
    ext ω; by_cases hi : ω ∈ E i <;> by_cases hj : ω ∈ E j <;> simp [f, hi, hj]
  have hf_mul_int (i j : ℕ) : Integrable (fun ω ↦ f i ω * f j ω) μ :=
    hf_mul_eq i j ▸ (integrable_const (1 : ℝ)).indicator ((hEm i).inter (hEm j))
  have hS_int : Integrable S μ := integrable_finset_sum' J fun k _ ↦ hf_int k
  have hS2_eq : (fun ω ↦ (S ω) ^ 2) = fun ω ↦ ∑ i ∈ J, ∑ j ∈ J, f i ω * f j ω := by
    ext ω; simp only [S, sq, Finset.sum_mul_sum]
  have hS2_int : Integrable (fun ω ↦ (S ω) ^ 2) μ :=
    hS2_eq ▸ integrable_finset_sum' J fun i _ ↦ integrable_finset_sum' J fun j _ ↦ hf_mul_int i j
  have hIntS : ∫ ω, S ω ∂μ = p := by
    rw [show S = fun ω ↦ ∑ k ∈ J, f k ω from rfl, integral_finset_sum' J fun k _ ↦ hf_int k]
    exact Finset.sum_congr rfl fun k _ ↦ integral_indicator_one (hEm k)
  have hIntS2 : ∫ ω, (S ω) ^ 2 ∂μ ≤ p + p ^ 2 := by
    rw [hS2_eq, integral_finset_sum' J fun i _ ↦ integrable_finset_sum' J fun j _ ↦ hf_mul_int i j]
    have hinner (i : ℕ) : ∫ ω, (∑ j ∈ J, f i ω * f j ω) ∂μ = ∑ j ∈ J, μ.real (E i ∩ E j) := by
      rw [integral_finset_sum' J fun j _ ↦ hf_mul_int i j]
      exact Finset.sum_congr rfl fun j _ ↦
        by rw [hf_mul_eq]; exact integral_indicator_one ((hEm i).inter (hEm j))
    simp_rw [hinner]
    have hterm (i j : ℕ) :
        μ.real (E i ∩ E j) ≤ (if i = j then μ.real (E i) else 0) + μ.real (E i) * μ.real (E j) := by
      by_cases hij : i = j
      · subst hij; simp only [Set.inter_self, ↓reduceIte]
        nlinarith [measureReal_nonneg (μ := μ) (s := E i)]
      · simp only [hij, ↓reduceIte, zero_add]
        have hreal := congrArg ENNReal.toReal (hind hij).measure_inter_eq_mul
        rw [ENNReal.toReal_mul] at hreal; exact hreal.le
    calc ∑ i ∈ J, ∑ j ∈ J, μ.real (E i ∩ E j)
        ≤ ∑ i ∈ J, ∑ j ∈ J, ((if i = j then μ.real (E i) else 0) + μ.real (E i) * μ.real (E j)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = ∑ i ∈ J, (μ.real (E i) + ∑ j ∈ J, μ.real (E i) * μ.real (E j)) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq J i (fun _ ↦ μ.real (E i))]; simp [hi]
      _ = p + p ^ 2 := by
        rw [Finset.sum_add_distrib]; congr 1; simp only [p, sq, Finset.sum_mul_sum]
  have hsub_int : Integrable (fun ω ↦ (S ω) ^ 2 - 2 * p * S ω) μ :=
    hS2_int.sub (hS_int.const_mul (2 * p))
  have hvar_eq : (fun ω ↦ (S ω - p) ^ 2) = fun ω ↦ ((S ω) ^ 2 - 2 * p * S ω) + p ^ 2 := by
    ext ω; ring
  have hvar_le : ∫ ω, (S ω - p) ^ 2 ∂μ ≤ p := by
    rw [hvar_eq, integral_add hsub_int (integrable_const _),
      integral_sub hS2_int (hS_int.const_mul (2 * p)), integral_const_mul, hIntS,
      integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith
  have hA_sub : {ω | ¬ ∃ n ≥ M, ω ∈ E n} ⊆ {ω | p ^ 2 ≤ (S ω - p) ^ 2} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, not_exists, not_and] at hω
    have hS0 : S ω = 0 := Finset.sum_eq_zero fun k hk ↦ by simp [f, hω k (Finset.mem_Ico.mp hk).1]
    simp [hS0]
  have hmk := (mul_le_mul_of_nonneg_left (measureReal_mono hA_sub) (sq_nonneg p)).trans
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω ↦ sq_nonneg (S ω - p))
      (hvar_eq ▸ hsub_int.add (integrable_const _)) (p ^ 2)).trans hvar_le)
  exact ((le_div_iff₀ hp_pos).mpr (by nlinarith)).trans
    (one_div_le_one_div_of_le (mul_pos (by exact_mod_cast hK) hc) hp_ge)

private lemma ae_limsup_of_pairwise_indepSet_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ℕ → Set Ω}
    (hEm : ∀ n, MeasurableSet (E n)) (hind : Pairwise fun i j ↦ IndepSet (E i) (E j) μ)
    {c : ℝ} (hc : 0 < c) (hge : ∀ n, c ≤ μ.real (E n)) :
    ∀ᵐ ω ∂μ, ∀ M : ℕ, ∃ n ≥ M, ω ∈ E n := by
  refine ae_all_iff.mpr fun M ↦ ae_iff.mpr ?_
  have hlim : Tendsto (fun K : ℕ ↦ 1 / ((K : ℝ) * c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp <|
    le_antisymm (ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun K hK ↦
      measureReal_le_inv_sum_of_pairwise_indepSet hEm hind M K hc hK hge⟩)) measureReal_nonneg

/-! ### 2. Strict Positivity on Compact Interior Subintervals -/

private lemma hasLaw_sub_eval_stdBrownianBridgeMeasure {c d : unitInterval} (hcd : c ≤ d) :
    HasLaw (fun γ : C(unitInterval, ℝ) ↦ γ d - γ c)
      (gaussianReal 0 ⟨((d : ℝ) - (c : ℝ)) * (1 - ((d : ℝ) - (c : ℝ))),
        mul_nonneg (sub_nonneg.mpr hcd) (by linarith [c.property.1, d.property.2])⟩)
      stdBrownianBridgeMeasure := by
  have hgp : IsGaussianProcess (fun (_ : Unit) (γ : C(unitInterval, ℝ)) ↦ γ d - γ c)
      stdBrownianBridgeMeasure := by
    classical
    refine isGaussianProcess_eval_stdBrownianBridgeMeasure.of_isGaussianProcess fun _ ↦ ⟨{c, d},
      { toFun x := x ⟨d, by simp⟩ - x ⟨c, by simp⟩
        map_add' x y := by simp; ring
        map_smul' r x := by simp; ring }, fun γ ↦ by simp⟩
  have hgauss := hgp.hasGaussianLaw_eval ()
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal]
  have hint (u : unitInterval) :=
    (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval u).integrable
  have hmem (u : unitInterval) :=
    (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval u).memLp_two
  have hmean :
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))[fun γ ↦ γ d - γ c] = (0 : ℝ) := by
    rw [integral_sub (hint d) (hint c), integral_eval_stdBrownianBridgeMeasure,
      integral_eval_stdBrownianBridgeMeasure, sub_self]
  have hvar : Var[fun γ : C(unitInterval, ℝ) ↦ γ d - γ c; stdBrownianBridgeMeasure] =
      ((d : ℝ) - (c : ℝ)) * (1 - ((d : ℝ) - (c : ℝ))) := by
    have hsubm : MemLp (fun γ : C(unitInterval, ℝ) ↦ γ d - γ c) 2 stdBrownianBridgeMeasure :=
      (hmem d).sub (hmem c)
    rw [← covariance_self hsubm.aemeasurable, covariance_fun_sub_left (hmem d) (hmem c) hsubm,
      covariance_fun_sub_right (hmem d) (hmem d) (hmem c),
      covariance_fun_sub_right (hmem c) (hmem d) (hmem c),
      covariance_eval_stdBrownianBridgeMeasure, covariance_eval_stdBrownianBridgeMeasure,
      covariance_eval_stdBrownianBridgeMeasure, covariance_eval_stdBrownianBridgeMeasure,
      min_self, min_self, min_eq_right (Subtype.coe_le_coe.mpr hcd),
      min_eq_left (Subtype.coe_le_coe.mpr hcd)]; ring
  rw [hmean, hvar]; congr 1; ext
  exact Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hcd))
    (by linarith [c.property.1, d.property.2]))

private lemma measureReal_gaussianReal_ge_le {v : ℝ≥0} {σSq r : ℝ}
    (hv : (v : ℝ) ≤ σSq) (hσ : 0 < σSq) (hr : 0 ≤ r) :
    (gaussianReal 0 v).real (Set.Ici r) ≤ Real.exp (-r ^ 2 / (2 * σSq)) := by
  let t : ℝ := r / σSq
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) (t := t) r
    (div_nonneg hr hσ.le) (integrable_exp_mul_gaussianReal t)
  rw [mgf_id_gaussianReal] at hmarkov; dsimp only at hmarkov
  rw [zero_mul, zero_add, ← Real.exp_add] at hmarkov
  refine hmarkov.trans (Real.exp_le_exp.mpr ?_)
  have hsimp : -t * r + σSq * t ^ 2 / 2 = -r ^ 2 / (2 * σSq) := by
    dsimp [t]; field_simp [hσ.ne']; ring
  nlinarith [show (0 : ℝ) ≤ t ^ 2 / 2 by positivity]

private lemma measureReal_abs_sub_eval_stdBrownianBridgeMeasure_le
    {c d : unitInterval} (hcd : c < d) {r : ℝ} (hr : 0 ≤ r) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real
        {γ : C(unitInterval, ℝ) | r ≤ |γ d - γ c|} ≤
      2 * Real.exp (-r ^ 2 / (2 * ((d : ℝ) - (c : ℝ)))) := by
  let Δ : ℝ := (d : ℝ) - (c : ℝ)
  have hΔ : 0 < Δ := sub_pos.mpr (Subtype.coe_lt_coe.mpr hcd)
  let v : ℝ≥0 := ⟨Δ * (1 - Δ), mul_nonneg hΔ.le (by linarith [c.property.1, d.property.2])⟩
  have hv_le : (v : ℝ) ≤ Δ := by change Δ * (1 - Δ) ≤ Δ; nlinarith [sq_nonneg Δ]
  have hlaw : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map
      (fun γ : C(unitInterval, ℝ) ↦ γ d - γ c) = gaussianReal 0 v :=
    (hasLaw_sub_eval_stdBrownianBridgeMeasure hcd.le).map_eq
  have hm : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ d - γ c) :=
    (ContinuousMap.measurable_eval d).sub (ContinuousMap.measurable_eval c)
  have htail {f : C(unitInterval, ℝ) → ℝ} (hf : Measurable f)
      (hmap : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map f = gaussianReal 0 v) :
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | r ≤ f γ} ≤
        Real.exp (-r ^ 2 / (2 * Δ)) := by
    rw [show {γ : C(unitInterval, ℝ) | r ≤ f γ} = f ⁻¹' Set.Ici r from rfl,
      ← map_measureReal_apply hf measurableSet_Ici, hmap]
    exact measureReal_gaussianReal_ge_le hv_le hΔ hr
  rw [show {γ : C(unitInterval, ℝ) | r ≤ |γ d - γ c|} =
    {γ | r ≤ γ d - γ c} ∪ {γ | r ≤ -(γ d - γ c)} by ext γ; simp [le_abs]]
  have hmap_neg : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map
      (fun γ ↦ -(γ d - γ c)) = gaussianReal 0 v := by
    rw [show (fun γ : C(unitInterval, ℝ) ↦ -(γ d - γ c)) =
        (fun x : ℝ ↦ (-1 : ℝ) * x) ∘ (fun γ ↦ γ d - γ c) by ext γ; simp,
      ← Measure.map_map (measurable_const_mul _) hm, hlaw, gaussianReal_map_const_mul]; simp
  have hm_neg : Measurable (fun γ : C(unitInterval, ℝ) ↦ -(γ d - γ c)) := hm.neg
  linarith [measureReal_union_le (μ := (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)))
    {γ | r ≤ γ d - γ c} {γ | r ≤ -(γ d - γ c)}, htail hm hlaw, htail hm_neg hmap_neg]

private lemma measureReal_zero_on_Icc_le {a b : unitInterval} (ha : 0 < a) (hlt : a < b)
    (hb : b < 1) {m : ℕ} (hm : 1 ≤ m) :
    let C₁ : ℝ := Real.sqrt (2 / (Real.pi * ((a : ℝ) * (1 - (b : ℝ)))))
    let c : ℝ := (8 * ((b : ℝ) - (a : ℝ)))⁻¹
    (Measure.pi (fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)))).real
      {B | ∃ t ∈ Set.Icc a b, bessel3NormMap B t = 0} ≤
      C₁ ^ 3 / (m : ℝ) + (1440 / c ^ 5) / (m : ℝ) ^ 2 := by
  intro C₁ c
  let μ3 : Measure (Fin 3 → C(unitInterval, ℝ)) :=
    Measure.pi (fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)))
  have hba : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt)
  have hc0 : 0 < (a : ℝ) * (1 - (b : ℝ)) := mul_pos ha (sub_pos.mpr hb)
  have hc_pos : 0 < c := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let N : ℕ := m ^ 8; have hN_pos : 0 < N := pow_pos hm 8
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let h : ℝ := ((b : ℝ) - (a : ℝ)) / (N : ℝ); have hh_pos : 0 < h := div_pos hba hN_real
  let δ : ℝ := ((m : ℝ) ^ 3)⁻¹; have hδ_pos : 0 < δ := by positivity
  let grid : Fin (N + 1) → unitInterval := fun k ↦
    ⟨(a : ℝ) + (k : ℝ) * h, by linarith [a.property.1, show 0 ≤ (k : ℝ) * h by positivity], by
      have hk : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      have : (k : ℝ) * h ≤ (b : ℝ) - (a : ℝ) := by
        dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hN_real]; nlinarith
      linarith [b.property.2]⟩
  have hgrid_lt (k : Fin N) : grid k.castSucc < grid k.succ := by
    rw [← Subtype.coe_lt_coe]; change (a : ℝ) + (k : ℝ) * h < (a : ℝ) + ((k.val + 1 : ℕ) : ℝ) * h
    push_cast; linarith
  have hgrid_sub (k : Fin N) : (grid k.succ : ℝ) - (grid k.castSucc : ℝ) = h := by
    change ((a : ℝ) + ((k.val + 1 : ℕ) : ℝ) * h) - ((a : ℝ) + (k : ℝ) * h) = h; push_cast; ring
  let A (k : Fin N) : Set (Fin 3 → C(unitInterval, ℝ)) := {B | ∀ i, |B i (grid k.castSucc)| ≤ δ}
  let B₁ (k : Fin N) (i : Fin 3) : Set (Fin 3 → C(unitInterval, ℝ)) :=
    {B | δ / 2 ≤ |B i (grid k.succ) - B i (grid k.castSucc)|}
  let B₂ (k : Fin N) (i : Fin 3) : Set (Fin 3 → C(unitInterval, ℝ)) :=
    {B | δ / (2 * Real.sqrt h) < ‖rescaleSubBridge (grid k.castSucc) (grid k.succ) (B i)‖}
  have hE_sub : {B | ∃ t ∈ Set.Icc a b, bessel3NormMap B t = 0} ⊆
      ⋃ k : Fin N, (A k ∪ ⋃ i : Fin 3, (B₁ k i ∪ B₂ k i)) := by
    intro B ⟨t, ht, h0⟩
    have hBi0 (i : Fin 3) : B i t = 0 := by
      have hsq := sq_bessel3NormMap_apply B t; rw [h0, zero_pow two_ne_zero] at hsq
      fin_cases i <;> exact sq_eq_zero_iff.mp
        (by dsimp; nlinarith [sq_nonneg (B 0 t), sq_nonneg (B 1 t), sq_nonneg (B 2 t)])
    let idx : ℕ := min (N - 1) (Nat.floor (((t : ℝ) - (a : ℝ)) / h))
    let k : Fin N := ⟨idx, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN_pos one_pos)⟩
    have ht_ge : grid k.castSucc ≤ t := by
      rw [← Subtype.coe_le_coe]; change (a : ℝ) + (idx : ℝ) * h ≤ (t : ℝ)
      have hfl : (idx : ℝ) ≤ ((t : ℝ) - (a : ℝ)) / h := (Nat.cast_le.mpr (min_le_right _ _)).trans
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le))
      linarith [(le_div_iff₀ hh_pos).mp hfl]
    have ht_le : t ≤ grid k.succ := by
      rw [← Subtype.coe_le_coe]; change (t : ℝ) ≤ (a : ℝ) + ((idx + 1 : ℕ) : ℝ) * h
      by_cases hcmp : Nat.floor (((t : ℝ) - (a : ℝ)) / h) ≤ N - 1
      · have hlt_fl : ((t : ℝ) - (a : ℝ)) / h < ((idx + 1 : ℕ) : ℝ) := by
          rw [show idx = Nat.floor (((t : ℝ) - (a : ℝ)) / h) from min_eq_right hcmp]; push_cast
          exact Nat.lt_floor_add_one _
        linarith [(div_lt_iff₀ hh_pos).mp hlt_fl]
      · rw [show ((idx + 1 : ℕ) : ℝ) = (N : ℝ) by
          rw [show idx = N - 1 from min_eq_left (le_of_not_ge hcmp), Nat.sub_add_cancel hN_pos]]
        linarith [show (N : ℝ) * h = (b : ℝ) - (a : ℝ) from mul_div_cancel₀ _ hN_real.ne',
          show (t : ℝ) ≤ (b : ℝ) from ht.2]
    refine mem_iUnion.mpr ⟨k, ?_⟩
    by_cases hAk : B ∈ A k
    · exact Or.inl hAk
    · right
      simp only [A, mem_ofPred_eq, not_forall, not_le] at hAk; obtain ⟨i, hi⟩ := hAk
      refine mem_iUnion.mpr ⟨i, ?_⟩
      let c₀ := grid k.castSucc; let d₀ := grid k.succ
      have hsub_eq := subBridge_apply_of_mem_Icc (hgrid_lt k) ⟨ht_ge, ht_le⟩ (B i)
      have hdecomp : B i t - B i c₀ =
          ((t : ℝ) - (c₀ : ℝ)) / h * (B i d₀ - B i c₀) + subBridge c₀ d₀ (B i) t := by
        rw [hgrid_sub k] at hsub_eq
        have hsum : ((d₀ : ℝ) - (t : ℝ)) / h + ((t : ℝ) - (c₀ : ℝ)) / h = 1 := by
          rw [← add_div, show (d₀ : ℝ) - (t : ℝ) + ((t : ℝ) - (c₀ : ℝ)) =
            (d₀ : ℝ) - (c₀ : ℝ) by ring, hgrid_sub k, div_self hh_pos.ne']
        linear_combination -hsub_eq + B i c₀ * hsum
      have hr_le : ((t : ℝ) - (c₀ : ℝ)) / h ≤ 1 :=
        (div_le_one hh_pos).mpr (by linarith [show (t : ℝ) ≤ (d₀ : ℝ) from ht_le, hgrid_sub k])
      let r_pt : unitInterval :=
        ⟨((t : ℝ) - (c₀ : ℝ)) / h,
          div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr ht_ge)) hh_pos.le, hr_le⟩
      have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one
          ((c₀ : ℝ) + ((d₀ : ℝ) - (c₀ : ℝ)) * (r_pt : ℝ)) = t := by
        ext; rw [hgrid_sub k, show (c₀ : ℝ) + h * (r_pt : ℝ) = (t : ℝ) by
          change (c₀ : ℝ) + h * (((t : ℝ) - (c₀ : ℝ)) / h) = (t : ℝ)
          rw [mul_div_cancel₀ _ hh_pos.ne']; ring,
          Set.coe_projIcc, min_eq_right t.property.2, max_eq_right t.property.1]
      have hresc : subBridge c₀ d₀ (B i) t = Real.sqrt h * rescaleSubBridge c₀ d₀ (B i) r_pt := by
        rw [rescaleSubBridge_apply (hgrid_lt k) (B i) r_pt, hproj, hgrid_sub k,
          ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hh_pos).ne', one_mul]
      have htri : δ < |B i d₀ - B i c₀| + Real.sqrt h * ‖rescaleSubBridge c₀ d₀ (B i)‖ := by
        have h2 : |((t : ℝ) - (c₀ : ℝ)) / h * (B i d₀ - B i c₀)| ≤ |B i d₀ - B i c₀| := by
          rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr
            (Subtype.coe_le_coe.mpr ht_ge)) hh_pos.le)]
          exact mul_le_of_le_one_left (abs_nonneg _) hr_le
        have h3 : |subBridge c₀ d₀ (B i) t| ≤ Real.sqrt h * ‖rescaleSubBridge c₀ d₀ (B i)‖ := by
          rw [hresc, abs_mul, abs_of_nonneg (Real.sqrt_nonneg h)]
          exact mul_le_mul_of_nonneg_left
            ((rescaleSubBridge c₀ d₀ (B i)).norm_coe_le_norm r_pt) (Real.sqrt_nonneg h)
        calc δ < |B i c₀| := hi
          _ = |B i t - B i c₀| := by rw [hBi0 i, zero_sub, abs_neg]
          _ ≤ |((t : ℝ) - (c₀ : ℝ)) / h * (B i d₀ - B i c₀)| + |subBridge c₀ d₀ (B i) t| := by
              rw [hdecomp]; exact abs_add_le _ _
          _ ≤ |B i d₀ - B i c₀| + Real.sqrt h * ‖rescaleSubBridge c₀ d₀ (B i)‖ := add_le_add h2 h3
      by_cases hB1 : δ / 2 ≤ |B i d₀ - B i c₀|
      · exact Or.inl hB1
      · right; change δ / (2 * Real.sqrt h) < ‖rescaleSubBridge c₀ d₀ (B i)‖
        rw [div_lt_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hh_pos))]; linarith
  have hAk_bound (k : Fin N) : μ3.real (A k) ≤ C₁ ^ 3 / (m : ℝ) ^ 9 := by
    let t₀ := grid k.castSucc; let S₀ : Set C(unitInterval, ℝ) := {γ | |γ t₀| ≤ δ}
    have hcoord : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) S₀ ≤
        ENNReal.ofReal (C₁ * δ) := by
      have ht₀_ge : (a : ℝ) ≤ (t₀ : ℝ) := by
        change (a : ℝ) ≤ (a : ℝ) + (k : ℝ) * h; linarith [show 0 ≤ (k : ℝ) * h by positivity]
      have ht₀_le : (t₀ : ℝ) ≤ (b : ℝ) := by
        have hk : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt.le
        change (a : ℝ) + (k.val : ℝ) * h ≤ (b : ℝ)
        have : (k.val : ℝ) * h ≤ (b : ℝ) - (a : ℝ) := by
          dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hN_real]; nlinarith
        linarith
      let v₀ : ℝ≥0 := ⟨(t₀ : ℝ) * (1 - (t₀ : ℝ)), mul_nonneg t₀.prop.1 (sub_nonneg.mpr t₀.prop.2)⟩
      have hv₀_ge : (a : ℝ) * (1 - (b : ℝ)) ≤ (v₀ : ℝ) :=
        mul_le_mul ht₀_ge (by linarith) (sub_nonneg.mpr hb.le) t₀.property.1
      have hv₀_ne : v₀ ≠ 0 := fun hv0 ↦ by
        have h0 : (v₀ : ℝ) = 0 := congrArg NNReal.toReal hv0; linarith
      rw [show S₀ = (fun γ : C(unitInterval, ℝ) ↦ γ t₀) ⁻¹' Set.Icc (-δ) δ by
          ext γ; simp [S₀, abs_le],
        ← Measure.map_apply (ContinuousMap.measurable_eval t₀) measurableSet_Icc,
        (hasLaw_eval_stdBrownianBridgeMeasure t₀).map_eq]
      exact (TauCeti.Probability.gaussianReal_Icc_neg_le 0 hv₀_ne δ).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_left zero_le_two (mul_pos Real.pi_pos hc0)
            (mul_le_mul_of_nonneg_left hv₀_ge Real.pi_pos.le))) hδ_pos.le))
    have hpi_le : μ3 (A k) ≤ ENNReal.ofReal ((C₁ * δ) ^ 3) := by
      rw [show A k = Set.univ.pi (fun _ : Fin 3 ↦ S₀) by ext B; simp [A, S₀, t₀], Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (pow_le_pow_left hcoord 3).trans_eq (ENNReal.ofReal_pow (by positivity) 3).symm
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpi_le
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    exact hreal.trans_eq (by dsimp [δ]; field_simp [hm_pos.ne'])
  have hB1_bound (k : Fin N) (i : Fin 3) : μ3.real (B₁ k i) ≤ 2 * Real.exp (-c * (m : ℝ) ^ 2) := by
    let T₁ : Set C(unitInterval, ℝ) := {γ | δ / 2 ≤ |γ (grid k.succ) - γ (grid k.castSucc)|}
    have hS_m : MeasurableSet T₁ := (isClosed_le continuous_const
      ((continuous_eval_const _).sub (continuous_eval_const _)).abs).measurableSet
    rw [show B₁ k i = (fun B : Fin 3 → C(unitInterval, ℝ) ↦ B i) ⁻¹' T₁ from rfl,
      ← map_measureReal_apply (measurable_pi_apply i) hS_m,
      (measurePreserving_eval (fun _ : Fin 3 ↦
        (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) i).map_eq]
    refine (measureReal_abs_sub_eval_stdBrownianBridgeMeasure_le (hgrid_lt k)
      (by positivity)).trans_eq ?_
    congr 2; rw [hgrid_sub k]; dsimp [h, N, δ, c]; push_cast; field_simp [hm_pos.ne', hba.ne']; ring
  have hB2_bound (k : Fin N) (i : Fin 3) : μ3.real (B₂ k i) ≤ 2 * Real.exp (-c * (m : ℝ) ^ 2) := by
    let f := rescaleSubBridge (grid k.castSucc) (grid k.succ)
    have hf_m : Measurable (fun B : Fin 3 → C(unitInterval, ℝ) ↦ f (B i)) :=
      (continuous_rescaleSubBridge _ _).measurable.comp (measurable_pi_apply i)
    have hmap : μ3.map (fun B : Fin 3 →
      C(unitInterval, ℝ) ↦ f (B i)) = stdBrownianBridgeMeasure := by
      change μ3.map (f ∘ fun B : Fin 3 → C(unitInterval, ℝ) ↦ B i) = _
      rw [← Measure.map_map (continuous_rescaleSubBridge _ _).measurable (measurable_pi_apply i),
        (measurePreserving_eval (fun _ : Fin 3 ↦
          (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) i).map_eq,
        (hasLaw_rescale_subBridge (hgrid_lt k)).map_eq]
    rw [show B₂ k i = (fun B : Fin 3 → C(unitInterval, ℝ) ↦ f (B i)) ⁻¹'
        {γ | δ / (2 * Real.sqrt h) < ‖γ‖} from rfl,
      ← map_measureReal_apply hf_m (isOpen_lt continuous_const continuous_norm).measurableSet, hmap]
    refine (measureReal_lt_norm_stdBrownianBridgeMeasure_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have heq : -2 * (δ / (2 * Real.sqrt h)) ^ 2 = -4 * c * (m : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hh_pos.le]
      dsimp [h, N, δ, c]; push_cast; field_simp [hm_pos.ne', hba.ne']; ring
    rw [heq]; nlinarith [sq_nonneg (m : ℝ)]
  have hsum_le : μ3.real {B | ∃ t ∈ Set.Icc a b, bessel3NormMap B t = 0} ≤
      ∑ k : Fin N, (μ3.real (A k) + ∑ i : Fin 3, (μ3.real (B₁ k i) + μ3.real (B₂ k i))) :=
    (measureReal_mono hE_sub).trans ((measureReal_iUnion_fintype_le _).trans
      (Finset.sum_le_sum fun k _ ↦ (measureReal_union_le _ _).trans (add_le_add le_rfl
        ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦
          measureReal_union_le _ _)))))
  calc μ3.real {B | ∃ t ∈ Set.Icc a b, bessel3NormMap B t = 0}
      ≤ ∑ _k : Fin N, (C₁ ^ 3 / (m : ℝ) ^ 9 + 12 * Real.exp (-c * (m : ℝ) ^ 2)) :=
        hsum_le.trans (Finset.sum_le_sum fun k _ ↦ add_le_add (hAk_bound k)
          ((Finset.sum_le_sum fun i _ ↦ add_le_add (hB1_bound k i) (hB2_bound k i)).trans_eq
            (by simp; ring)))
    _ = (N : ℝ) * (C₁ ^ 3 / (m : ℝ) ^ 9) + 12 * (N : ℝ) * Real.exp (-c * (m : ℝ) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ C₁ ^ 3 / (m : ℝ) + (1440 / c ^ 5) / (m : ℝ) ^ 2 := by
        have h1 : (N : ℝ) * (C₁ ^ 3 / (m : ℝ) ^ 9) = C₁ ^ 3 / (m : ℝ) := by
          dsimp [N]; push_cast; field_simp [hm_pos.ne']
        have hexp := exp_neg_le_factorial_div_pow (mul_pos hc_pos (pow_pos hm_pos 2)) 5
        rw [show (Nat.factorial 5 : ℝ) = 120 by norm_num,
          show -(c * (m : ℝ) ^ 2) = -c * (m : ℝ) ^ 2 by ring] at hexp
        have h2 : 12 * (N : ℝ) * Real.exp (-c * (m : ℝ) ^ 2) ≤ (1440 / c ^ 5) / (m : ℝ) ^ 2 :=
          (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 12 * (N : ℝ))).trans_eq
            (by dsimp [N]; push_cast; field_simp [hm_pos.ne', hc_pos.ne']; ring)
        linarith

/-- **Strict positivity on compact interior subintervals** of `stdBrownianExcursionMeasure`:
for any `0 < a ≤ b < 1` in `unitInterval`, almost every Brownian excursion stays strictly positive
throughout `Set.Icc a b`. -/
theorem ae_pos_on_Icc_stdBrownianExcursionMeasure {a b : unitInterval}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∀ᵐ e ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∀ t ∈ Set.Icc a b, 0 < e t := by
  rcases hab.eq_or_lt with rfl | hlt
  · filter_upwards [ae_eval_pos_stdBrownianExcursionMeasure ha hb] with e he t ht
    exact (le_antisymm ht.2 ht.1) ▸ he
  let μ3 : Measure (Fin 3 → C(unitInterval, ℝ)) :=
    Measure.pi (fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)))
  have hS_meas : MeasurableSet {e : C(unitInterval, ℝ) | ∀ t ∈ Set.Icc a b, 0 < e t} := by
    have hcompl : {e : C(unitInterval, ℝ) | ∀ t ∈ Set.Icc a b, 0 < e t}ᶜ =
        {e : C(unitInterval, ℝ) | sInf (e '' Set.Icc a b) ≤ 0} := by
      ext e; simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_lt]
      refine ⟨fun ⟨t, ht, hle⟩ ↦ (csInf_le (isCompact_Icc.image e.continuous).bddBelow
        ⟨t, ht, rfl⟩).trans hle, fun hle ↦ ?_⟩
      obtain ⟨t, ht, hmin⟩ := (isCompact_Icc.image e.continuous).sInf_mem
        ((Set.nonempty_Icc.mpr hab).image _)
      exact ⟨t, ht, hmin.trans_le hle⟩
    rw [← MeasurableSet.compl_iff, hcompl]
    exact (isClosed_le (sInf_Icc_continuousOn.comp_continuous (continuous_id.prodMk
      (continuous_const : Continuous fun _ : C(unitInterval, ℝ) ↦ (a, b))) fun _ ↦ hab)
      continuous_const).measurableSet
  rw [coe_stdBrownianExcursionMeasure,
    ae_map_iff continuous_bessel3NormMap.measurable.aemeasurable hS_meas, ae_iff]
  let C₁ : ℝ := Real.sqrt (2 / (Real.pi * ((a : ℝ) * (1 - (b : ℝ)))))
  let c : ℝ := (8 * ((b : ℝ) - (a : ℝ)))⁻¹
  have hlim : Tendsto (fun m : ℕ ↦ C₁ ^ 3 / (m : ℝ) + (1440 / c ^ 5) / (m : ℝ) ^ 2)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).add
      (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hE_null : μ3 {B | ∃ t ∈ Set.Icc a b, bessel3NormMap B t = 0} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top μ3 _)).mp <| le_antisymm
      (ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun _ hm ↦
        measureReal_zero_on_Icc_le ha hlt hb hm⟩)) measureReal_nonneg
  refine measure_mono_null (fun B hB ↦ ?_) hE_null
  simp only [mem_ofPred_eq, not_forall, not_lt] at hB
  obtain ⟨t, ht, hle⟩ := hB; exact ⟨t, ht, le_antisymm hle (bessel3NormMap_nonneg B t)⟩

/-- **Almost-sure strict positivity throughout `(0, 1)`** of `stdBrownianExcursionMeasure`:
almost every Brownian excursion satisfies `0 < e t` for all `t ∈ Set.Ioo (0 : unitInterval) 1`. -/
theorem ae_pos_on_Ioo_stdBrownianExcursionMeasure :
    ∀ᵐ e ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∀ t ∈ Set.Ioo (0 : unitInterval) 1, 0 < e t := by
  let aN (n : ℕ) : unitInterval := ⟨((n : ℝ) + 3)⁻¹, by positivity,
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  let bN (n : ℕ) : unitInterval := ⟨1 - ((n : ℝ) + 3)⁻¹,
    by linarith [inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] :
      (1 : ℝ) ≤ (n : ℝ) + 3)], by linarith [show (0 : ℝ) ≤ ((n : ℝ) + 3)⁻¹ by positivity]⟩
  have hall : ∀ᵐ e ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∀ n : ℕ, ∀ t ∈ Set.Icc (aN n) (bN n), 0 < e t :=
    ae_all_iff.mpr fun n ↦ ae_pos_on_Icc_stdBrownianExcursionMeasure
      (by rw [← Subtype.coe_lt_coe]; change 0 < ((n : ℝ) + 3)⁻¹; positivity)
      (by rw [← Subtype.coe_le_coe]; change ((n : ℝ) + 3)⁻¹ ≤ 1 - ((n : ℝ) + 3)⁻¹
          have h1 : ((n : ℝ) + 3)⁻¹ ≤ (1 / 3 : ℝ) := by
            rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith)
      (by rw [← Subtype.coe_lt_coe]; change 1 - ((n : ℝ) + 3)⁻¹ < 1
          linarith [show (0 : ℝ) < ((n : ℝ) + 3)⁻¹ by positivity])
  filter_upwards [hall] with e he t ⟨ht0, ht1⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (show (0 : ℝ) < (t : ℝ) from ht0)
    (sub_pos.mpr ht1))
  have hinv : ((n : ℝ) + 3)⁻¹ < min (t : ℝ) (1 - (t : ℝ)) :=
    lt_of_le_of_lt (by rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)) hn
  exact he n t ⟨le_of_lt (hinv.trans_le (min_le_left _ _)),
    by change (t : ℝ) ≤ 1 - ((n : ℝ) + 3)⁻¹; linarith [hinv.trans_le (min_le_right _ _)]⟩

/-! ### 3. Non-Attainment of Subinterval Minima at Endpoints -/

private def dyadicScale (n : ℕ) : unitInterval :=
  ⟨((4 : ℝ) ^ ((n + 1) ^ 2))⁻¹, by positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))⟩

private lemma dyadicScale_pos (n : ℕ) : 0 < (dyadicScale n : ℝ) := by
  change 0 < ((4 : ℝ) ^ ((n + 1) ^ 2))⁻¹; positivity

private lemma dyadicScale_ratio (n : ℕ) :
    (dyadicScale (n + 1) : ℝ) / (dyadicScale n : ℝ) = ((4 : ℝ) ^ (2 * n + 3))⁻¹ := by
  change ((4 : ℝ) ^ ((n + 1 + 1) ^ 2))⁻¹ / ((4 : ℝ) ^ ((n + 1) ^ 2))⁻¹ = _
  rw [show (n + 1 + 1) ^ 2 = (n + 1) ^ 2 + (2 * n + 3) by ring, pow_add, mul_inv,
    div_eq_mul_inv, inv_inv]; field_simp

private lemma dyadicScale_lt (n : ℕ) : dyadicScale (n + 1) < dyadicScale n := by
  rw [← Subtype.coe_lt_coe]
  exact (div_lt_one (dyadicScale_pos n)).mp (by
    rw [dyadicScale_ratio]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) (by omega)))

private lemma dyadicScale_tendsto : Tendsto (fun n : ℕ ↦ (dyadicScale n : ℝ)) atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ (dyadicScale_pos n).le) (fun n ↦ by
    change ((4 : ℝ) ^ ((n + 1) ^ 2))⁻¹ ≤ ((4 : ℝ)⁻¹) ^ n; rw [← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by nlinarith))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹) (by norm_num))

private lemma ae_eventually_small_wiener_triple :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin 3 ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))),
      ∀ᶠ n in atTop,
        ‖WithLp.toLp 2 (fun i : Fin 3 ↦ w i (dyadicScale (n + 1)))‖ <
          Real.sqrt (dyadicScale n : ℝ) / 2 := by
  let μW : Measure C(unitInterval, ℝ) := stdWienerMeasure
  let μW3 : Measure (Fin 3 → C(unitInterval, ℝ)) := Measure.pi (fun _ : Fin 3 ↦ μW)
  let A : ℕ → Set (Fin 3 → C(unitInterval, ℝ)) := fun n ↦
    {w | Real.sqrt (dyadicScale n : ℝ) / 2 ≤
      ‖WithLp.toLp 2 (fun i : Fin 3 ↦ w i (dyadicScale (n + 1)))‖}
  have hA_bound (n : ℕ) : μW3 (A n) ≤ ENNReal.ofReal (12 * ((4 : ℝ)⁻¹) ^ n) := by
    let t := dyadicScale (n + 1)
    have hsq_eq (w : Fin 3 → C(unitInterval, ℝ)) :
        ‖WithLp.toLp 2 (fun i : Fin 3 ↦ w i t)‖ ^ 2 = ∑ i : Fin 3, (w i t) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    have hcoord (i : Fin 3) :
        Integrable (fun w : Fin 3 → C(unitInterval, ℝ) ↦ (w i t) ^ 2) μW3 ∧
          ∫ w, (w i t) ^ 2 ∂μW3 = (t : ℝ) := by
      let vt : ℝ≥0 := ⟨t.val, t.property.1⟩
      have heval : Measurable (fun w : Fin 3 → C(unitInterval, ℝ) ↦ w i t) :=
        (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
      have hmap : μW3.map (fun w : Fin 3 → C(unitInterval, ℝ) ↦ w i t) = gaussianReal 0 vt := by
        change μW3.map ((fun γ : C(unitInterval, ℝ) ↦ γ t) ∘ fun w ↦ w i) = _
        rw [← Measure.map_map (ContinuousMap.measurable_eval t) (measurable_pi_apply i),
          (measurePreserving_eval (fun _ : Fin 3 ↦ μW) i).map_eq, map_eval_wienerMeasure 1 t]
        congr 1; exact one_mul vt
      have hint_g : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 vt) := by
        simpa using (memLp_id_gaussianReal (μ := 0) (v := vt) 2).integrable_sq
      have hvar_g : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 vt) = (t : ℝ) := by
        have hv := variance_id_gaussianReal (μ := 0) (v := vt)
        rw [variance_eq_integral measurable_id.aemeasurable] at hv
        dsimp only [id_eq] at hv; rw [integral_id_gaussianReal] at hv
        simp only [sub_zero] at hv; exact hv
      have hint_w : Integrable ((fun x : ℝ ↦ x ^ 2) ∘
          fun w : Fin 3 → C(unitInterval, ℝ) ↦ w i t) μW3 :=
        (integrable_map_measure (hmap.symm ▸ hint_g.aestronglyMeasurable)
          heval.aemeasurable).mp (hmap.symm ▸ hint_g)
      exact ⟨hint_w, by rw [← hvar_g, ← hmap, integral_map heval.aemeasurable
          (hmap.symm ▸ hint_g.aestronglyMeasurable)]⟩
    have hint_n2 : Integrable (fun w ↦ ‖WithLp.toLp 2 (fun i : Fin 3 ↦ w i t)‖ ^ 2) μW3 := by
      simp_rw [hsq_eq]; exact integrable_finset_sum' _ fun i _ ↦ (hcoord i).1
    have hInt_n2 : ∫ w, ‖WithLp.toLp 2 (fun i : Fin 3 ↦ w i t)‖ ^ 2 ∂μW3 = 3 * (t : ℝ) := by
      simp_rw [hsq_eq]; rw [integral_finset_sum' _ fun i _ ↦ (hcoord i).1]
      simp [fun i ↦ (hcoord i).2]
    have hsub : A n ⊆ {w | (dyadicScale n : ℝ) / 4 ≤ ‖WithLp.toLp 2 (fun i : Fin 3 ↦ w i t)‖ ^ 2} :=
      fun w hw ↦ by
        have h1 : (Real.sqrt (dyadicScale n : ℝ) / 2) ^ 2 ≤
            ‖WithLp.toLp 2 (fun i : Fin 3 ↦ w i t)‖ ^ 2 := pow_le_pow_left₀ (by positivity) hw 2
        rw [div_pow, Real.sq_sqrt (dyadicScale_pos n).le] at h1; norm_num at h1 ⊢; exact h1
    have hmk := (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
      (div_nonneg (dyadicScale_pos n).le (by norm_num))).trans
      ((mul_meas_ge_le_integral_of_nonneg (ae_of_all μW3 fun w ↦ sq_nonneg _) hint_n2
        ((dyadicScale n : ℝ) / 4)).trans hInt_n2.le)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μW3 (A n))]
    refine ENNReal.ofReal_le_ofReal <|
      (show μW3.real (A n) ≤ 12 * ((t : ℝ) / (dyadicScale n : ℝ)) by
        rw [mul_div_assoc', le_div_iff₀ (dyadicScale_pos n)]; linarith).trans ?_
    rw [dyadicScale_ratio n, ← inv_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) (by norm_num)
  have htsum : (∑' n : ℕ, μW3 (A n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hA_bound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 12)]
    exact ENNReal.ofReal_ne_top
  rw [ae_iff]
  refine measure_mono_null (fun w hw ↦ ?_) (measure_limsup_atTop_eq_zero htsum)
  rw [mem_ofPred_eq, Filter.not_eventually, Filter.frequently_atTop] at hw
  simpa [Filter.limsup_eq_iInf_iSup_of_nat, A, not_lt] using hw

private lemma indepSet_preimage_of_indepFun {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω}
    {X : Ω → α} {Y : Ω → β} (hind : IndepFun X Y μ)
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    IndepSet (X ⁻¹' s) (Y ⁻¹' t) μ := by
  rw [IndepFun_iff_Indep] at hind; rw [IndepSet_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) ?_
  · exact MeasurableSpace.generateFrom_le fun u hu ↦ by rw [mem_singleton_iff.mp hu]; exact ⟨t, ht,
    rfl⟩
  · exact MeasurableSpace.generateFrom_le fun u hu ↦ by rw [mem_singleton_iff.mp hu]; exact ⟨s, hs,
    rfl⟩

private lemma indepFun_dyadicIncrements_wiener_triple {a b : ℕ} (hab : a < b) :
    IndepFun
      (fun (w : Fin 3 → C(unitInterval, ℝ)) ↦
        WithLp.toLp 2 (fun i : Fin 3 ↦ w i (dyadicScale a) - w i (dyadicScale (a + 1))))
      (fun (w : Fin 3 → C(unitInterval, ℝ)) ↦
        WithLp.toLp 2 (fun i : Fin 3 ↦ w i (dyadicScale b) - w i (dyadicScale (b + 1))))
      (Measure.pi fun _ : Fin 3 ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))) := by
  have hle : dyadicScale b ≤ dyadicScale (a + 1) :=
    (antitone_nat_of_succ_le fun n ↦ (dyadicScale_lt n).le) (Nat.succ_le_of_lt hab)
  let J : Finset unitInterval := {dyadicScale b, dyadicScale (b + 1)}
  have hJ : ∀ t ∈ J, t ≤ dyadicScale (a + 1) := fun t ht ↦ by
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hle
    · exact (dyadicScale_lt b).le.trans hle
  let diffJ : (J → ℝ) → ℝ :=
    fun f ↦ f ⟨dyadicScale b, by simp [J]⟩ - f ⟨dyadicScale (b + 1), by simp [J]⟩
  have hdiff_m : Measurable diffJ := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have h1d : IndepFun (fun γ : C(unitInterval, ℝ) ↦ γ (dyadicScale a) - γ (dyadicScale (a + 1)))
      (fun γ : C(unitInterval, ℝ) ↦ γ (dyadicScale b) - γ (dyadicScale (b + 1)))
      stdWienerMeasure := by
    have hres := (indepFun_sub_eval_evalFinset_wienerMeasure 1 (dyadicScale_lt a).le J hJ).comp
      measurable_id hdiff_m
    rwa [show diffJ ∘ ContinuousMap.evalFinset J =
      fun γ : C(unitInterval, ℝ) ↦ γ (dyadicScale b) - γ (dyadicScale (b + 1)) by
        ext γ; simp [diffJ, ContinuousMap.evalFinset_apply]] at hres
  exact (indepFun_pi_of_indepFun
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)) h1d).comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable

private lemma ae_frequently_neg_dir_increments_wiener_triple (u : EuclideanSpace ℝ (Fin 3))
    (hu : ‖u‖ = 1) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin 3 ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))),
      ∀ M : ℕ, ∃ n ≥ M,
        let Δ := (dyadicScale n : ℝ) - (dyadicScale (n + 1) : ℝ)
        let d := WithLp.toLp 2 (fun i : Fin 3 ↦ w i (dyadicScale n) - w i (dyadicScale (n + 1)))
        ⟪u, d⟫ ≤ -3 * Real.sqrt Δ ∧ ‖d‖ ≤ 4 * Real.sqrt Δ := by
  let μW : Measure C(unitInterval, ℝ) := stdWienerMeasure
  let μW3 : Measure (Fin 3 → C(unitInterval, ℝ)) := Measure.pi (fun _ : Fin 3 ↦ μW)
  let Δ : ℕ → ℝ := fun n ↦ (dyadicScale n : ℝ) - (dyadicScale (n + 1) : ℝ)
  have hΔ_pos (n : ℕ) : 0 < Δ n := sub_pos.mpr (Subtype.coe_lt_coe.mpr (dyadicScale_lt n))
  let D : ℕ → (Fin 3 → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin 3) :=
    fun n w ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ w i (dyadicScale n) - w i (dyadicScale (n + 1)))
  let Sset : ℕ → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun n ↦ {x | ⟪u, x⟫ ≤ -3 * Real.sqrt (Δ n) ∧ ‖x‖ ≤ 4 * Real.sqrt (Δ n)}
  let E : ℕ → Set (Fin 3 → C(unitInterval, ℝ)) := fun n ↦ D n ⁻¹' Sset n
  have hD_cont (n : ℕ) : Continuous (D n) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦
      ((continuous_eval_const _).sub (continuous_eval_const _)).comp (continuous_apply i))
  have hS_meas (n : ℕ) : MeasurableSet (Sset n) :=
    (isClosed_le ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 3) ↦ u).inner
      (𝕜 := ℝ) continuous_id) continuous_const).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hE_indep : Pairwise fun i j ↦ IndepSet (E i) (E j) μW3 := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact indepSet_preimage_of_indepFun
        (indepFun_dyadicIncrements_wiener_triple hlt) (hS_meas i) (hS_meas j)
    · exact (indepSet_preimage_of_indepFun
        (indepFun_dyadicIncrements_wiener_triple hgt) (hS_meas j) (hS_meas i)).symm
  let ν3 : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1).map (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {x | ⟪u, x⟫ < -3 ∧ ‖x‖ < 4}
  have hU_open : IsOpen U :=
    (isOpen_lt ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 3) ↦ u).inner
      (𝕜 := ℝ) continuous_id) continuous_const).inter (isOpen_lt continuous_norm continuous_const)
  have hν3_pos : 0 < ν3.real U := by
    have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))) U :=
      hU_open.measure_pos volume ⟨(-(7 / 2 : ℝ)) • u,
        by rw [inner_smul_right, real_inner_self_eq_norm_sq, hu]; norm_num,
        by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]; norm_num⟩
    have hν_pos : 0 < ν3 U := by
      by_contra hle
      exact hvol_pos.ne' (volume_ac_map_toLp_pi_gaussianReal one_ne_zero
        (nonpos_iff_eq_zero.mp (not_lt.mp hle)))
    have : IsProbabilityMeasure ν3 := ⟨by
      rw [Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable
        MeasurableSet.univ, preimage_univ, measure_univ]⟩
    exact ENNReal.toReal_pos hν_pos.ne' (measure_ne_top ν3 U)
  have hE_ge (n : ℕ) : ν3.real U ≤ μW3.real (E n) := by
    let sc : ℝ := (Real.sqrt (Δ n))⁻¹
    have hsc_pos : 0 < sc := inv_pos.mpr (Real.sqrt_pos.mpr (hΔ_pos n))
    let f1 : C(unitInterval, ℝ) → ℝ := fun γ ↦ sc * (γ (dyadicScale n) - γ (dyadicScale (n + 1)))
    have hf1_m : Measurable f1 :=
      measurable_const.mul ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))
    have hf1_map : μW.map f1 = gaussianReal 0 1 := by
      let vΔ : ℝ≥0 := ⟨Δ n, (hΔ_pos n).le⟩
      have hsub_m : Measurable (fun γ : C(unitInterval, ℝ) ↦
          γ (dyadicScale n) - γ (dyadicScale (n + 1))) :=
        (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
      have hsub_law : μW.map (fun γ : C(unitInterval, ℝ) ↦
          γ (dyadicScale n) - γ (dyadicScale (n + 1))) = gaussianReal 0 vΔ := by
        rw [(hasLaw_sub_eval_wienerMeasure 1 (dyadicScale_lt n).le).map_eq]
        congr 1; exact one_mul vΔ
      change μW.map ((fun x : ℝ ↦ sc * x) ∘
        fun γ ↦ γ (dyadicScale n) - γ (dyadicScale (n + 1))) = _
      rw [← Measure.map_map (measurable_const_mul sc) hsub_m, hsub_law, gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext; change sc ^ 2 * Δ n = 1
        dsimp [sc]; rw [inv_pow, Real.sq_sqrt (hΔ_pos n).le, inv_mul_cancel₀ (hΔ_pos n).ne']
    have hmap_sc : μW3.map (fun w ↦ sc • D n w) = ν3 := by
      have hfi_m : Measurable (fun (w : Fin 3 → C(unitInterval, ℝ)) (i : Fin 3) ↦ f1 (w i)) :=
        Measurable.of_eval fun i ↦ hf1_m.comp (measurable_pi_apply i)
      rw [show (fun w ↦ sc • D n w) = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ∘ (fun w i ↦ f1 (w i)) by
          ext w i; rfl,
        ← Measure.map_map (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable hfi_m,
        Measure.pi_map_pi fun _ ↦ hf1_m.aemeasurable]; simp only [hf1_map, ν3]
    have hU_sub : (fun w ↦ sc • D n w) ⁻¹' U ⊆ E n := fun w ⟨h1, h2⟩ ↦ by
      have hrt : 0 < Real.sqrt (Δ n) := Real.sqrt_pos.mpr (hΔ_pos n)
      refine ⟨?_, ?_⟩
      · rw [inner_smul_right] at h1
        have := (mul_lt_mul_iff_right₀ hrt).mpr h1
        rw [← mul_assoc, mul_inv_cancel₀ hrt.ne', one_mul] at this; linarith
      · rw [norm_smul, Real.norm_of_nonneg hsc_pos.le] at h2
        have := (mul_lt_mul_iff_right₀ hrt).mpr h2
        rw [← mul_assoc, mul_inv_cancel₀ hrt.ne', one_mul] at this; linarith
    calc ν3.real U = (μW3.map (fun w ↦ sc • D n w)).real U := by rw [hmap_sc]
      _ = μW3.real ((fun w ↦ sc • D n w) ⁻¹' U) :=
          map_measureReal_apply ((hD_cont n).const_smul sc).measurable hU_open.measurableSet
      _ ≤ μW3.real (E n) := measureReal_mono hU_sub
  exact ae_limsup_of_pairwise_indepSet_const (fun n ↦ (hS_meas n).preimage (hD_cont n).measurable)
    hE_indep hν3_pos hE_ge

private lemma ae_small_neg_dir_stdBridgeTriple (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    ∀ᵐ γ ∂(Measure.pi fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))),
      ∀ ε : ℝ, 0 < ε → ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < ε ∧
        ⟪u, WithLp.toLp 2 (fun i : Fin 3 ↦ γ i s)⟫ ≤ -Real.sqrt (s : ℝ) ∧
        ‖WithLp.toLp 2 (fun i : Fin 3 ↦ γ i s)‖ ≤ 5 * Real.sqrt (s : ℝ) := by
  let μW3 : Measure (Fin 3 → C(unitInterval, ℝ)) :=
    Measure.pi (fun _ : Fin 3 ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ)))
  let μB3 : Measure (Fin 3 → C(unitInterval, ℝ)) :=
    Measure.pi (fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)))
  let G : Set (Fin 3 → C(unitInterval, ℝ)) :=
    ⋂ N : ℕ, ⋃ n ≥ N, {γ |
      ⟪u, WithLp.toLp 2 (fun i : Fin 3 ↦ γ i (dyadicScale n))⟫ ≤ -Real.sqrt (dyadicScale n : ℝ) ∧
      ‖WithLp.toLp 2 (fun i : Fin 3 ↦ γ i (dyadicScale n))‖ ≤ 5 * Real.sqrt (dyadicScale n : ℝ)}
  have hG_meas : MeasurableSet G := MeasurableSet.iInter fun _ ↦
    MeasurableSet.biUnion (to_countable _) fun n _ ↦ by
      have hvec : Continuous (fun γ : Fin 3 → C(unitInterval, ℝ) ↦
          WithLp.toLp 2 (fun i : Fin 3 ↦ γ i (dyadicScale n))) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
          (continuous_pi fun i ↦ (continuous_eval_const (dyadicScale n)).comp (continuous_apply i))
      exact (isClosed_le ((continuous_const : Continuous fun _ : Fin 3 → C(unitInterval, ℝ) ↦
        u).inner (𝕜 := ℝ) hvec) continuous_const).measurableSet.inter
        (isClosed_le hvec.norm continuous_const).measurableSet
  suffices hG_ae : ∀ᵐ γ ∂μB3, γ ∈ G by
    filter_upwards [hG_ae] with γ hγ ε hε
    obtain ⟨N, hN⟩ := ((tendsto_order.mp dyadicScale_tendsto).2 ε hε).exists_forall_of_atTop
    have hmem := mem_iInter.mp hγ N; simp only [mem_iUnion, mem_ofPred_eq] at hmem
    obtain ⟨n, hn, h1, h2⟩ := hmem
    exact ⟨dyadicScale n, dyadicScale_pos n, hN n hn, h1, h2⟩
  have hmap_bridge : μW3.map (fun (w : Fin 3 → C(unitInterval, ℝ)) (i : Fin 3) ↦
      bridgeProjCLM (w i)) = μB3 := by
    rw [Measure.pi_map_pi fun _ ↦ bridgeProjCLM.continuous.measurable.aemeasurable]
    exact congrArg Measure.pi (funext fun _ ↦ coe_stdBrownianBridgeMeasure.symm)
  have hproj_m : Measurable (fun (w : Fin 3 → C(unitInterval, ℝ)) (i : Fin 3) ↦
      bridgeProjCLM (w i)) :=
    Measurable.of_eval fun i ↦ bridgeProjCLM.continuous.measurable.comp (measurable_pi_apply i)
  rw [← hmap_bridge]; refine (ae_map_iff hproj_m.aemeasurable hG_meas).mpr ?_
  filter_upwards [ae_eventually_small_wiener_triple,
    ae_frequently_neg_dir_increments_wiener_triple u hu] with w hAw hEw
  refine mem_iInter.mpr fun N ↦ ?_
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hAw
  let Wvec : unitInterval → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 (fun i ↦ w i t)
  have h1_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (dyadicScale n : ℝ) * ‖Wvec 1‖) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp dyadicScale_tendsto).mul_const ‖Wvec 1‖
  obtain ⟨N₂, hN₂⟩ := ((tendsto_order.mp h1_lim).2 (1 / 2) (by norm_num)).exists_forall_of_atTop
  obtain ⟨n, hn, hEn⟩ := hEw (max N (max N₁ N₂))
  refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨(le_max_left _ _).trans hn, ?_⟩⟩
  have hA_lt := hN₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hW1_lt := hN₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  let Δ := (dyadicScale n : ℝ) - (dyadicScale (n + 1) : ℝ)
  have hΔ_pos : 0 < Δ := sub_pos.mpr (Subtype.coe_lt_coe.mpr (dyadicScale_lt n))
  have hΔ_ge : (3 / 4 : ℝ) * Real.sqrt (dyadicScale n : ℝ) ≤ Real.sqrt Δ := by
    have h64 : (dyadicScale (n + 1) : ℝ) ≤ (1 / 64 : ℝ) * (dyadicScale n : ℝ) :=
      (div_le_iff₀ (dyadicScale_pos n)).mp (by
        rw [dyadicScale_ratio n, one_div]
        exact inv_anti₀ (by norm_num) ((show (64 : ℝ) = (4 : ℝ) ^ 3 by norm_num).trans_le
          (pow_le_pow_right₀ (by norm_num) (by omega))))
    exact (Real.le_sqrt (by positivity) hΔ_pos.le).mpr
      (by rw [mul_pow, Real.sq_sqrt (dyadicScale_pos n).le]; dsimp [Δ]; linarith)
  have hΔ_le : Real.sqrt Δ ≤ Real.sqrt (dyadicScale n : ℝ) :=
    Real.sqrt_le_sqrt (by dsimp [Δ]; linarith [dyadicScale_pos (n + 1)])
  let d := WithLp.toLp 2 (fun i : Fin 3 ↦ w i (dyadicScale n) - w i (dyadicScale (n + 1)))
  have hvec_eq : WithLp.toLp 2 (fun i : Fin 3 ↦ bridgeProjCLM (w i) (dyadicScale n)) =
      Wvec (dyadicScale (n + 1)) + d - (dyadicScale n : ℝ) • Wvec 1 := by
    ext i; simp [Wvec, d, bridgeProjCLM_apply]
  have hcs1 : ⟪u, Wvec (dyadicScale (n + 1))⟫ ≤ ‖Wvec (dyadicScale (n + 1))‖ := by
    simpa [hu] using real_inner_le_norm u (Wvec (dyadicScale (n + 1)))
  have hcs2 : -⟪u, Wvec 1⟫ ≤ ‖Wvec 1‖ := by
    have := abs_real_inner_le_norm u (Wvec 1); rw [hu, one_mul] at this
    linarith [neg_le_abs (⟪u, Wvec 1⟫)]
  have hsn_mul : (dyadicScale n : ℝ) * ‖Wvec 1‖ ≤ (1 / 2 : ℝ) * Real.sqrt (dyadicScale n : ℝ) := by
    nth_rw 1 [← Real.mul_self_sqrt (dyadicScale_pos n).le]; rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hW1_lt.le (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)
  simp only [mem_ofPred_eq]; rw [hvec_eq]
  constructor
  · rw [inner_sub_right, inner_add_right, inner_smul_right]
    have hterm1 : -((dyadicScale n : ℝ) * ⟪u, Wvec 1⟫) ≤ (dyadicScale n : ℝ) * ‖Wvec 1‖ := by
      linarith [mul_le_mul_of_nonneg_left hcs2 (dyadicScale_pos n).le]
    linarith [hEn.1, hcs1, hA_lt, hΔ_ge, hterm1, hsn_mul]
  · calc ‖Wvec (dyadicScale (n + 1)) + d - (dyadicScale n : ℝ) • Wvec 1‖
        ≤ ‖Wvec (dyadicScale (n + 1)) + d‖ + ‖(dyadicScale n : ℝ) • Wvec 1‖ := norm_sub_le _ _
      _ ≤ ‖Wvec (dyadicScale (n + 1))‖ + ‖d‖ + (dyadicScale n : ℝ) * ‖Wvec 1‖ := by
          rw [norm_smul, Real.norm_of_nonneg (dyadicScale_pos n).le]
          exact add_le_add (norm_add_le (Wvec (dyadicScale (n + 1))) d) le_rfl
      _ ≤ 5 * Real.sqrt (dyadicScale n : ℝ) := by linarith [hA_lt, hEn.2, hΔ_le, hsn_mul]

/-- **Non-attainment at the left endpoint** for `stdBrownianExcursionMeasure`:
for any `0 < a < b < 1` in `unitInterval`, almost every Brownian excursion takes a value strictly
smaller than `e a` at some point in `Set.Ioo a b`. -/
theorem ae_inf_lt_left_stdBrownianExcursionMeasure {a b : unitInterval}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∀ᵐ e ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∃ t ∈ Set.Ioo a b, e t < e a := by
  have hopen : IsOpen {e : C(unitInterval, ℝ) | ∃ t ∈ Set.Ioo a b, e t < e a} := by
    rw [show {e : C(unitInterval, ℝ) | ∃ t ∈ Set.Ioo a b, e t < e a} =
      ⋃ t ∈ Set.Ioo a b, {e : C(unitInterval, ℝ) | e t < e a} by ext e; simp]
    exact isOpen_biUnion fun t _ ↦ isOpen_lt (continuous_eval_const t) (continuous_eval_const a)
  rw [coe_stdBrownianExcursionMeasure,
    ae_map_iff continuous_bessel3NormMap.measurable.aemeasurable hopen.measurableSet]
  let μ3 : Measure (Fin 3 → C(unitInterval, ℝ)) :=
    Measure.pi (fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)))
  have ha1 : a < 1 := hab.trans hb
  have h1a : 0 < 1 - (a : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr ha1)
  let δ : ℝ := ((b : ℝ) - (a : ℝ)) / (1 - (a : ℝ))
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hab)) h1a
  let V : (Fin 3 → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin 3) :=
    fun B ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ outsideBridge a 1 (B i) a)
  let Γ : (Fin 3 → C(unitInterval, ℝ)) → (Fin 3 → C(unitInterval, ℝ)) :=
    fun B i ↦ rescaleSubBridge a 1 (B i)
  have hV_cont : Continuous V :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦
      (continuous_eval_const a).comp ((continuous_outsideBridge a 1).comp (continuous_apply i)))
  have hΓ_cont : Continuous Γ :=
    continuous_pi fun i ↦ (continuous_rescaleSubBridge a 1).comp (continuous_apply i)
  have hind : IndepFun V Γ μ3 :=
    (indepFun_pi_of_indepFun (continuous_outsideBridge a 1).measurable
      (continuous_rescaleSubBridge a 1).measurable
      (indepFun_rescaleSubBridge_outsideBridge ha1).symm).comp
      (((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦
        (continuous_eval_const a).comp (continuous_apply i))).measurable) measurable_id
  have hΓ_map : μ3.map Γ = μ3 := by
    rw [Measure.pi_map_pi fun _ ↦ (continuous_rescaleSubBridge a 1).measurable.aemeasurable]
    exact congrArg Measure.pi (funext fun _ ↦ (hasLaw_rescale_subBridge ha1).map_eq)
  let S : Set (EuclideanSpace ℝ (Fin 3) × (Fin 3 → C(unitInterval, ℝ))) :=
    {p | ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < δ →
      ‖p.1‖ ≤ ‖(1 - (s : ℝ)) • p.1 +
        Real.sqrt (1 - (a : ℝ)) • WithLp.toLp 2 (fun i : Fin 3 ↦ p.2 i s)‖}
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ s : unitInterval, ⋂ _ : 0 < (s : ℝ), ⋂ _ : (s : ℝ) < δ,
        {p : EuclideanSpace ℝ (Fin 3) × (Fin 3 → C(unitInterval, ℝ)) |
          ‖p.1‖ ≤ ‖(1 - (s : ℝ)) • p.1 +
            Real.sqrt (1 - (a : ℝ)) • WithLp.toLp 2 (fun i : Fin 3 ↦ p.2 i s)‖} by ext p; simp [S]]
    refine isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
    have hvec : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × (Fin 3 → C(unitInterval, ℝ)) ↦
        WithLp.toLp 2 (fun i : Fin 3 ↦ p.2 i s)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦
        (continuous_eval_const s).comp ((continuous_apply i).comp continuous_snd))
    exact isClosed_le continuous_fst.norm (((continuous_fst.const_smul (1 - (s : ℝ))).add
      (hvec.const_smul (Real.sqrt (1 - (a : ℝ))))).norm)
  have hV_ne0 : ∀ᵐ v ∂(μ3.map V), v ≠ 0 := by
    change ∀ᵐ v ∂(μ3.map V), v ∈ ({0} : Set (EuclideanSpace ℝ (Fin 3)))ᶜ
    refine (ae_map_iff hV_cont.measurable.aemeasurable
      isClosed_singleton.measurableSet.compl).mpr ?_
    have hpos := ae_eval_pos_stdBrownianExcursionMeasure (t := a) ha ha1
    rw [coe_stdBrownianExcursionMeasure,
      ae_map_iff continuous_bessel3NormMap.measurable.aemeasurable
      (isOpen_lt continuous_const (continuous_eval_const a)).measurableSet] at hpos
    filter_upwards [hpos] with B hB h0
    have hnorm : ‖V B‖ = bessel3NormMap B a := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, bessel3NormMap_apply]; congr 1
      simp only [V, outsideBridge_apply_of_not_mem_Ioo (Or.inl le_rfl), Real.norm_eq_abs, sq_abs]
    have h0' : V B = 0 := h0; rw [h0', norm_zero] at hnorm; linarith
  have hnot_S : ∀ᵐ B ∂μ3, (V B, Γ B) ∉ S := by
    refine ae_not_mem_of_indepFun hV_cont.measurable hΓ_cont.measurable hind
      hS_closed.measurableSet ?_
    filter_upwards [hV_ne0] with v hv
    rw [hΓ_map]
    let r : ℝ := ‖v‖; have hr_pos : 0 < r := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ (Fin 3) := r⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le, inv_mul_cancel₀ hr_pos.ne']
    refine measure_mono_null (fun γ hγ ↦ ?_)
      (ae_iff.mp (ae_small_neg_dir_stdBridgeTriple u hu))
    intro hgood
    let c : ℝ := Real.sqrt (1 - (a : ℝ)); have hc_pos : 0 < c := Real.sqrt_pos.mpr h1a
    obtain ⟨s, hs0, hsε, hin, hnm⟩ := hgood (min δ (min (1 / 2) ((r / (26 * c)) ^ 2)))
      (lt_min hδ_pos (lt_min (by norm_num) (pow_pos (by positivity) 2)))
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ γ i s)
    have hsq_ge : r ^ 2 ≤ ‖(1 - (s : ℝ)) • v + c • x‖ ^ 2 :=
      pow_le_pow_left₀ hr_pos.le (hγ s hs0 (hsε.trans_le (min_le_left _ _))) 2
    have hexp : ‖(1 - (s : ℝ)) • v + c • x‖ ^ 2 =
        (1 - (s : ℝ)) ^ 2 * r ^ 2 + 2 * (1 - (s : ℝ)) * c * r * ⟪u, x⟫ + c ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr s.property.2),
        Real.norm_of_nonneg hc_pos.le, inner_smul_left, inner_smul_right]
      have hvu : ⟪v, x⟫ = r * ⟪u, x⟫ := by
        nth_rw 1 [show v = r • u by
          dsimp [u]; rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hr_pos.ne', one_smul]]
        rw [inner_smul_left]; simp
      rw [hvu]; simp only [conj_trivial]; dsimp [r]; ring
    have h1 : (1 - (s : ℝ)) ^ 2 * r ^ 2 ≤ r ^ 2 := by
      nlinarith [sq_nonneg r, show (1 - (s : ℝ)) ^ 2 ≤ 1 by nlinarith [s.property.1, s.property.2]]
    have h2 : 2 * (1 - (s : ℝ)) * c * r * ⟪u, x⟫ ≤ -c * r * Real.sqrt (s : ℝ) := by
      have h1s : (1 : ℝ) ≤ 2 * (1 - (s : ℝ)) := by
        linarith [hsε.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
      have hcr_neg : c * r * ⟪u, x⟫ ≤ -(c * r * Real.sqrt (s : ℝ)) := by
        linarith [mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ c * r)]
      nlinarith [show 0 ≤ c * r * Real.sqrt (s : ℝ) by positivity]
    have h3 : c ^ 2 * ‖x‖ ^ 2 ≤ 25 * c ^ 2 * (s : ℝ) := by
      have hsqx := pow_le_pow_left₀ (norm_nonneg _) hnm 2
      rw [mul_pow, Real.sq_sqrt hs0.le] at hsqx; nlinarith [sq_nonneg c]
    have h4 : 25 * c ^ 2 * (s : ℝ) < c * r * Real.sqrt (s : ℝ) := by
      have hmul : Real.sqrt (s : ℝ) * (26 * c) < r := (lt_div_iff₀ (by positivity)).mp <|
        (Real.sqrt_lt' (by positivity)).mpr
          (hsε.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      nth_rw 1 [← Real.mul_self_sqrt hs0.le]; nlinarith [mul_pos hc_pos (Real.sqrt_pos.mpr hs0)]
    linarith
  have hB1_zero : ∀ᵐ B ∂μ3, ∀ i : Fin 3, B i 1 = 0 := by
    have hc (i : Fin 3) : ∀ᵐ B ∂μ3, B i 1 = 0 := by
      filter_upwards [(measurePreserving_eval (fun _ : Fin 3 ↦
        (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) i).quasiMeasurePreserving.ae
        ae_eval_zero_one_stdBrownianBridge] with B hB; exact hB.2
    filter_upwards [hc 0, hc 1, hc 2] with B h0 h1 h2 i; fin_cases i <;> assumption
  filter_upwards [hnot_S, hB1_zero] with B hB h1
  simp only [S, mem_ofPred_eq, not_forall, not_le] at hB
  obtain ⟨s, hs0, hsδ, hlt⟩ := hB
  have hts_lt : (a : ℝ) + (1 - (a : ℝ)) * (s : ℝ) < (b : ℝ) := by
    linarith [(lt_div_iff₀ h1a).mp hsδ]
  let t : unitInterval := ⟨(a : ℝ) + (1 - (a : ℝ)) * (s : ℝ),
    by linarith [a.property.1, show 0 ≤ (1 - (a : ℝ)) * (s : ℝ) by positivity],
    hts_lt.le.trans b.property.2⟩
  have ht_gt : a < t := by
    rw [← Subtype.coe_lt_coe]; change (a : ℝ) < (a : ℝ) + (1 - (a : ℝ)) * (s : ℝ); nlinarith
  refine ⟨t, ⟨ht_gt, Subtype.coe_lt_coe.mp hts_lt⟩, ?_⟩
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one
      ((a : ℝ) + (((1 : unitInterval) : ℝ) - (a : ℝ)) * (s : ℝ)) = t := by
    ext; rw [Set.coe_projIcc]; change max 0 (min 1 (t : ℝ)) = (t : ℝ)
    rw [min_eq_right t.property.2, max_eq_right t.property.1]
  have hcoord_eq (i : Fin 3) :
      B i t = (1 - (s : ℝ)) * B i a + Real.sqrt (1 - (a : ℝ)) * Γ B i s := by
    have hdecomp :=
      congrArg (fun f : C(unitInterval, ℝ) ↦ f t) (subBridge_add_outsideBridge a 1 (B i))
    simp only [add_apply] at hdecomp
    have hout := outsideBridge_apply_of_mem_Icc ha1 ⟨ht_gt.le, t.property.2⟩ (B i)
    rw [h1 i, mul_zero, add_zero, show (((1 : unitInterval) : ℝ) - (t : ℝ)) /
      (((1 : unitInterval) : ℝ) - (a : ℝ)) = 1 - (s : ℝ) by
        change (1 - ((a : ℝ) + (1 - (a : ℝ)) * (s : ℝ))) / (1 - (a : ℝ)) = 1 - (s : ℝ)
        field_simp [h1a.ne']; ring] at hout
    have hresc := rescaleSubBridge_apply ha1 (B i) s
    rw [hproj, show ((1 : unitInterval) : ℝ) = 1 from rfl] at hresc
    have hsub : subBridge a 1 (B i) t = Real.sqrt (1 - (a : ℝ)) * Γ B i s := by
      dsimp [Γ]; rw [hresc, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr h1a).ne', one_mul]
    linarith
  have hnorm_t : bessel3NormMap B t =
      ‖(1 - (s : ℝ)) • V B +
        Real.sqrt (1 - (a : ℝ)) • WithLp.toLp 2 (fun i : Fin 3 ↦ Γ B i s)‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, bessel3NormMap_apply]; congr 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, V,
      outsideBridge_apply_of_not_mem_Ioo (Or.inl le_rfl), Real.norm_eq_abs, sq_abs, hcoord_eq]
  have hnorm_a : bessel3NormMap B a = ‖V B‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, bessel3NormMap_apply]; congr 1
    simp only [V, outsideBridge_apply_of_not_mem_Ioo (Or.inl le_rfl), Real.norm_eq_abs, sq_abs]
  rw [hnorm_t, hnorm_a]; exact hlt

/-- **Non-attainment at the right endpoint** for `stdBrownianExcursionMeasure`:
for any `0 < a < b < 1` in `unitInterval`, almost every Brownian excursion takes a value strictly
smaller than `e b` at some point in `Set.Ioo a b`. -/
theorem ae_inf_lt_right_stdBrownianExcursionMeasure {a b : unitInterval}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∀ᵐ e ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∃ t ∈ Set.Ioo a b, e t < e b := by
  have hleft := ae_inf_lt_left_stdBrownianExcursionMeasure
    (by rw [← Subtype.coe_lt_coe, unitInterval.coe_symm_eq]; change (0 : ℝ) < 1 - (b : ℝ)
        linarith [show (b : ℝ) < 1 from hb])
    (unitInterval.symm_lt_symm.mpr hab)
    (by rw [← Subtype.coe_lt_coe, unitInterval.coe_symm_eq]; change 1 - (a : ℝ) < (1 : ℝ)
        linarith [show (0 : ℝ) < (a : ℝ) from ha])
  have hrev_ex : (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)).map bridgeReverse =
      stdBrownianExcursionMeasure := by
    have hrm : Measurable (fun (B : Fin 3 → C(unitInterval, ℝ)) (i : Fin 3) ↦
        bridgeReverse (B i)) :=
      Measurable.of_eval fun i ↦ continuous_bridgeReverse.measurable.comp (measurable_pi_apply i)
    rw [coe_stdBrownianExcursionMeasure,
      Measure.map_map continuous_bridgeReverse.measurable continuous_bessel3NormMap.measurable,
      show bridgeReverse ∘ bessel3NormMap = bessel3NormMap ∘ (fun (B : Fin 3 → C(unitInterval, ℝ))
        (i : Fin 3) ↦ bridgeReverse (B i)) by ext B t; simp [bridgeReverse_apply,
          bessel3NormMap_apply],
      ← Measure.map_map continuous_bessel3NormMap.measurable hrm,
      Measure.pi_map_pi fun _ ↦ continuous_bridgeReverse.measurable.aemeasurable]
    simp only [stdBrownianBridgeMeasure_map_bridgeReverse]
  rw [← hrev_ex] at hleft
  filter_upwards [ae_of_ae_map continuous_bridgeReverse.measurable.aemeasurable hleft] with e
    ⟨s, hs, hlt⟩
  exact ⟨unitInterval.symm s, ⟨by simpa using unitInterval.symm_lt_symm.mpr hs.2,
    by simpa using unitInterval.symm_lt_symm.mpr hs.1⟩, by simpa [bridgeReverse_apply] using hlt⟩

/-! ### 4. Distinctness of Minima on Disjoint Subintervals -/

private lemma volume_sInf_norm_add_eq_zero {p q : unitInterval} (hpq : p ≤ q)
    (f : unitInterval → EuclideanSpace ℝ (Fin 3)) (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      {x | sInf ((fun t ↦ ‖x + f t‖) '' Set.Icc p q) = r} = 0 := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ sInf ((fun t ↦ ‖x + f t‖) '' Set.Icc p q)
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    have hstep (a b : EuclideanSpace ℝ (Fin 3)) : g a - g b ≤ dist a b := by
      have hbdd : BddBelow ((fun t ↦ ‖a + f t‖) '' Set.Icc p q) :=
        ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩
      have hle : g a - dist a b ≤ g b := le_csInf ((Set.nonempty_Icc.mpr hpq).image _) fun _
          ⟨t, ht, ht'⟩ ↦ by
        have hga : g a ≤ ‖a + f t‖ := csInf_le hbdd ⟨t, ht, rfl⟩
        have htri : ‖a + f t‖ ≤ ‖b + f t‖ + dist a b := by
          rw [show a + f t = (b + f t) + (a - b) by abel, dist_eq_norm]; exact norm_add_le _ _
        linarith [ht']
      linarith
    exact ⟨by linarith [hstep y x, dist_comm x y], hstep x y⟩
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {x | g x = r}
  have hfalse : ∀ᵐ _x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict S, False := by
    filter_upwards [Besicovitch.ae_tendsto_measure_inter_div volume S,
      ae_restrict_mem (isClosed_eq hg_lip.continuous continuous_const).measurableSet] with x hlim hx
    have hle_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        volume (S ∩ closedBall x ε) / volume (closedBall x ε) ≤ ENNReal.ofReal (7 / 8) := by
      filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε0, hεr⟩
      obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc.image (continuous_const.add hf).norm).sInf_mem
        ((Set.nonempty_Icc.mpr hpq).image _)
      have hnorm_t0 : ‖x + f t₀‖ = r := hmin.trans hx
      let u : EuclideanSpace ℝ (Fin 3) := -(r⁻¹ • (x + f t₀))
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, hnorm_t0,
          inv_mul_cancel₀ hr.ne']
      let c : EuclideanSpace ℝ (Fin 3) := x + (ε / 2) • u
      have hball_sub : ball c (ε / 2) ⊆ closedBall x ε \ S := fun y hy ↦ by
        have hydist : ‖y - c‖ < ε / 2 := by simpa [dist_eq_norm] using hy
        refine ⟨?_, fun hyS ↦ ?_⟩
        · rw [mem_closedBall, dist_eq_norm, show y - x = (y - c) + (ε / 2) • u by dsimp [c]; abel]
          have h1 := norm_add_le (y - c) ((ε / 2) • u)
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one] at h1; linarith
        · have hgy : g y ≤ ‖y + f t₀‖ :=
            csInf_le ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩ ⟨t₀, ht₀, rfl⟩
          have hxt0 : x + f t₀ = (-r) • u := by
            dsimp [u]; rw [smul_neg, neg_smul, neg_neg, ← smul_assoc, smul_eq_mul,
              mul_inv_cancel₀ hr.ne', one_smul]
          have hyt0 : y + f t₀ = (y - c) + (-(r - ε / 2)) • u := by
            rw [show y + f t₀ = (y - c) + ((x + f t₀) + (ε / 2) • u) by dsimp [c]; abel,
              hxt0, ← add_smul]; congr 2; ring
          have h1 := norm_add_le (y - c) ((-(r - ε / 2)) • u)
          rw [← hyt0, norm_smul, norm_neg, Real.norm_of_nonneg (by linarith), hu_norm,
            mul_one] at h1
          linarith [show g y = r from hyS]
      have hdisj : Disjoint (S ∩ closedBall x ε) (ball c (ε / 2)) :=
        Set.disjoint_left.mpr fun _ hy1 hy2 ↦ (hball_sub hy2).2 hy1.1
      have hadd : volume (S ∩ closedBall x ε) + volume (ball c (ε / 2)) ≤
          volume (closedBall x ε) := by
        rw [← measure_union hdisj isOpen_ball.measurableSet]
        exact measure_mono (union_subset inter_subset_right (hball_sub.trans Set.sdiff_subset))
      rw [show volume (ball c (ε / 2)) = ENNReal.ofReal (1 / 8) * volume (closedBall x ε) by
        rw [Measure.addHaar_ball volume c (by positivity),
          Measure.addHaar_closedBall volume x hε0.le, finrank_euclideanSpace_fin, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring] at hadd
      have h1 : ENNReal.ofReal (7 / 8) * volume (closedBall x ε) +
          ENNReal.ofReal (1 / 8) * volume (closedBall x ε) = volume (closedBall x ε) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
      exact ENNReal.div_le_of_le_mul <| (ENNReal.add_le_add_iff_right
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne)).mp
        (hadd.trans_eq h1.symm)
    exact not_lt_of_ge (le_of_tendsto hlim hle_ev) (by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num))
  rw [ae_iff] at hfalse
  simpa [Measure.restrict_apply_univ] using hfalse

private def disjointVar (q₁ p₂ q₂ : unitInterval) : ℝ := ((p₂ : ℝ) - (q₁ : ℝ))⁻¹ + (1 - (q₂ : ℝ))⁻¹

private def disjointWeight (q₁ p₂ q₂ t : unitInterval) : ℝ :=
  ((p₂ : ℝ) - (q₁ : ℝ))⁻¹ * ((min (t : ℝ) (p₂ : ℝ) - (t : ℝ) * (p₂ : ℝ)) -
    (min (t : ℝ) (q₁ : ℝ) - (t : ℝ) * (q₁ : ℝ))) +
  (1 - (q₂ : ℝ))⁻¹ * (min (t : ℝ) (q₂ : ℝ) - (t : ℝ) * (q₂ : ℝ))

private def disjointX (q₁ p₂ q₂ : unitInterval) (γ : C(unitInterval, ℝ)) : ℝ :=
  (disjointVar q₁ p₂ q₂)⁻¹ * (((p₂ : ℝ) - (q₁ : ℝ))⁻¹ * (γ p₂ - γ q₁) + (1 - (q₂ : ℝ))⁻¹ * γ q₂)

private lemma continuous_disjointWeight (q₁ p₂ q₂ : unitInterval) :
    Continuous (disjointWeight q₁ p₂ q₂) := by
  have hc (u : unitInterval) : Continuous fun t : unitInterval ↦
      min (t : ℝ) (u : ℝ) - (t : ℝ) * (u : ℝ) :=
    (continuous_subtypeVal.min continuous_const).sub (continuous_subtypeVal.mul continuous_const)
  exact (continuous_const.mul ((hc p₂).sub (hc q₁))).add (continuous_const.mul (hc q₂))

private def disjointDecouple (q₁ p₂ q₂ : unitInterval) (γ : C(unitInterval, ℝ)) :
    C(unitInterval, ℝ) :=
  ⟨fun t ↦ γ t - disjointWeight q₁ p₂ q₂ t * disjointX q₁ p₂ q₂ γ,
    γ.continuous.sub ((continuous_disjointWeight q₁ p₂ q₂).mul continuous_const)⟩

private lemma indepFun_decouple_disjoint_stdBrownianBridge
    {q₁ p₂ q₂ : unitInterval} (h12 : q₁ < p₂) (h₂ : p₂ ≤ q₂) (hq₂ : q₂ < 1) :
    0 < disjointVar q₁ p₂ q₂ ∧
      (∀ t : unitInterval, t ≤ q₁ → disjointWeight q₁ p₂ q₂ t = 0) ∧
      (∀ t ∈ Set.Icc p₂ q₂, disjointWeight q₁ p₂ q₂ t = 1) ∧
      Continuous (disjointDecouple q₁ p₂ q₂) ∧ Continuous (disjointX q₁ p₂ q₂) ∧
      IndepFun (disjointDecouple q₁ p₂ q₂) (disjointX q₁ p₂ q₂) stdBrownianBridgeMeasure ∧
      HasLaw (disjointX q₁ p₂ q₂) (gaussianReal 0 ⟨(disjointVar q₁ p₂ q₂)⁻¹, inv_nonneg.mpr (by
        have hd1 : 0 < (p₂ : ℝ) - (q₁ : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr h12)
        have hd2 : 0 < 1 - (q₂ : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hq₂)
        unfold disjointVar; positivity)⟩) stdBrownianBridgeMeasure := by
  let c₁ : ℝ := ((p₂ : ℝ) - (q₁ : ℝ))⁻¹; let c₂ : ℝ := (1 - (q₂ : ℝ))⁻¹
  let v : ℝ := disjointVar q₁ p₂ q₂; let h := disjointWeight q₁ p₂ q₂
  let Z : C(unitInterval, ℝ) → ℝ := fun γ ↦ c₁ * (γ p₂ - γ q₁) + c₂ * γ q₂
  let X := disjointX q₁ p₂ q₂; let dec := disjointDecouple q₁ p₂ q₂
  have hd1 : 0 < (p₂ : ℝ) - (q₁ : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr h12)
  have hd2 : 0 < 1 - (q₂ : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hq₂)
  have hv_pos : 0 < v := by dsimp [v, disjointVar]; positivity
  have hh_le : ∀ t : unitInterval, t ≤ q₁ → h t = 0 := fun t ht ↦ by
    have ht1 : (t : ℝ) ≤ (q₁ : ℝ) := ht
    have ht2 : (t : ℝ) ≤ (p₂ : ℝ) := ht1.trans (Subtype.coe_le_coe.mpr h12.le)
    have ht3 : (t : ℝ) ≤ (q₂ : ℝ) := ht2.trans (Subtype.coe_le_coe.mpr h₂)
    simp only [h, disjointWeight, min_eq_left ht1, min_eq_left ht2, min_eq_left ht3]
    field_simp [hd1.ne', hd2.ne']; ring
  have hh_Icc : ∀ t ∈ Set.Icc p₂ q₂, h t = 1 := fun t ⟨ht2, ht3⟩ ↦ by
    have ht1 : (q₁ : ℝ) ≤ (t : ℝ) := (Subtype.coe_le_coe.mpr h12.le).trans ht2
    simp only [h, disjointWeight, min_eq_right ht1, min_eq_right (show (p₂ : ℝ) ≤ (t : ℝ) from ht2),
      min_eq_left (show (t : ℝ) ≤ (q₂ : ℝ) from ht3)]
    field_simp [hd1.ne', hd2.ne']; ring
  have hX_cont : Continuous X := continuous_const.mul
    ((continuous_const.mul ((continuous_eval_const p₂).sub (continuous_eval_const q₁))).add
      (continuous_const.mul (continuous_eval_const q₂)))
  have hdec_cont : Continuous dec := ContinuousMap.continuous_of_continuous_uncurry dec
    (continuous_eval.sub (((continuous_disjointWeight q₁ p₂ q₂).comp continuous_snd).mul
      (hX_cont.comp continuous_fst)))
  have hmem (u : unitInterval) :=
    (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval u).memLp_two
  have hint (u : unitInterval) :=
    (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval u).integrable
  have hZ1_m : MemLp (fun γ : C(unitInterval, ℝ) ↦ c₁ * (γ p₂ - γ q₁)) 2
      stdBrownianBridgeMeasure := ((hmem p₂).sub (hmem q₁)).const_mul c₁
  have hZ2_m : MemLp (fun γ : C(unitInterval, ℝ) ↦ c₂ * γ q₂) 2 stdBrownianBridgeMeasure :=
    (hmem q₂).const_mul c₂
  have hZm : MemLp Z 2 stdBrownianBridgeMeasure := hZ1_m.add hZ2_m
  have hcov_Z (t : unitInterval) :
      cov[fun γ : C(unitInterval, ℝ) ↦ γ t, Z; stdBrownianBridgeMeasure] = h t := by
    change cov[fun γ : C(unitInterval, ℝ) ↦ γ t,
      (fun γ : C(unitInterval, ℝ) ↦ c₁ * (γ p₂ - γ q₁)) +
        (fun γ : C(unitInterval, ℝ) ↦ c₂ * γ q₂); stdBrownianBridgeMeasure] = h t
    rw [covariance_add_right (hmem t) hZ1_m hZ2_m, covariance_const_mul_right,
      covariance_const_mul_right, covariance_fun_sub_right (hmem t) (hmem p₂) (hmem q₁),
      covariance_eval_stdBrownianBridgeMeasure, covariance_eval_stdBrownianBridgeMeasure,
      covariance_eval_stdBrownianBridgeMeasure]; rfl
  have hvar_Z : Var[Z; stdBrownianBridgeMeasure] = v := by
    rw [← covariance_self hZm.aemeasurable]
    change cov[(fun γ : C(unitInterval, ℝ) ↦ c₁ * (γ p₂ - γ q₁)) +
      (fun γ : C(unitInterval, ℝ) ↦ c₂ * γ q₂), Z; stdBrownianBridgeMeasure] = v
    rw [covariance_add_left hZ1_m hZ2_m hZm, covariance_const_mul_left, covariance_const_mul_left,
      covariance_fun_sub_left (hmem p₂) (hmem q₁) hZm, hcov_Z p₂, hcov_Z q₁, hcov_Z q₂,
      hh_le q₁ le_rfl, hh_Icc p₂ ⟨le_rfl, h₂⟩, hh_Icc q₂ ⟨h₂, le_rfl⟩]
    dsimp [v, disjointVar, c₁, c₂]; ring
  have hgp : IsGaussianProcess
      (Sum.elim (fun (t : unitInterval) (γ : C(unitInterval, ℝ)) ↦ dec γ t)
        (fun (_ : Unit) (γ : C(unitInterval, ℝ)) ↦ X γ)) stdBrownianBridgeMeasure := by
    classical
    apply isGaussianProcess_eval_stdBrownianBridgeMeasure.of_isGaussianProcess
    rintro (t | _)
    · exact ⟨{t, q₁, p₂, q₂},
        { toFun x := x ⟨t, by simp⟩ - h t * (v⁻¹ * (c₁ * (x ⟨p₂, by simp⟩ - x ⟨q₁, by simp⟩) +
            c₂ * x ⟨q₂, by simp⟩))
          map_add' x y := by simp; ring
          map_smul' r x := by simp; ring },
        fun γ ↦ by simp [Sum.elim_inl, dec, disjointDecouple, X, disjointX, h, v, c₁, c₂]⟩
    · exact ⟨{q₁, p₂, q₂},
        { toFun x := v⁻¹ * (c₁ * (x ⟨p₂, by simp⟩ - x ⟨q₁, by simp⟩) + c₂ * x ⟨q₂, by simp⟩)
          map_add' x y := by simp; ring
          map_smul' r x := by simp; ring },
        fun γ ↦ by simp [Sum.elim_inr, X, disjointX, v, c₁, c₂]⟩
  have hind_proc : IndepFun (fun γ t ↦ dec γ t) (fun γ (_ : Unit) ↦ X γ)
      stdBrownianBridgeMeasure := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero hgp
      (fun t ↦ ((continuous_eval_const t).comp hdec_cont).measurable.aemeasurable)
      (fun _ ↦ hX_cont.measurable.aemeasurable) fun t _ ↦ ?_
    have hXm : MemLp X 2 stdBrownianBridgeMeasure := hZm.const_mul v⁻¹
    change cov[fun γ : C(unitInterval, ℝ) ↦ γ t - h t * X γ, X; stdBrownianBridgeMeasure] = 0
    rw [covariance_fun_sub_left (hmem t) (hXm.const_mul (h t)) hXm, covariance_const_mul_left]
    have hcov_tX : cov[fun γ : C(unitInterval, ℝ) ↦ γ t, X; stdBrownianBridgeMeasure] =
      v⁻¹ * h t := by
      change cov[fun γ : C(unitInterval, ℝ) ↦ γ t, fun γ ↦ v⁻¹ * Z γ; stdBrownianBridgeMeasure] = _
      rw [covariance_const_mul_right, hcov_Z t]
    have hcov_XX : cov[X, X; stdBrownianBridgeMeasure] = v⁻¹ := by
      change cov[fun γ : C(unitInterval, ℝ) ↦ v⁻¹ * Z γ, fun γ ↦ v⁻¹ * Z γ;
        stdBrownianBridgeMeasure] = v⁻¹
      rw [covariance_const_mul_left, covariance_const_mul_right, covariance_self hZm.aemeasurable,
        hvar_Z]; field_simp [hv_pos.ne']
    rw [hcov_tX, hcov_XX]; ring
  have hind_dec : IndepFun dec X stdBrownianBridgeMeasure := by
    have hcomap : MeasurableSpace.comap dec inferInstance ≤
        MeasurableSpace.comap (fun γ t ↦ dec γ t) inferInstance := by
      have hborel : (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
          ⨆ t : unitInterval, (inferInstance : MeasurableSpace ℝ).comap (fun f ↦ f t) :=
        ContinuousMap.borel_eq_iSup_comap_eval
      rw [hborel, MeasurableSpace.comap_iSup, iSup_le_iff]; intro t
      rw [MeasurableSpace.comap_comp]
      change MeasurableSpace.comap ((fun g : unitInterval → ℝ ↦ g t) ∘ fun γ s ↦ dec γ s) _ ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le
    have hind_comp := hind_proc.comp measurable_id (measurable_pi_apply ())
    rw [IndepFun_iff_Indep] at hind_comp ⊢; exact indep_of_indep_of_le_left hind_comp hcomap
  have hlaw_X : HasLaw X (gaussianReal 0 ⟨v⁻¹, inv_nonneg.mpr hv_pos.le⟩)
      stdBrownianBridgeMeasure := by
    have hgauss := hgp.hasGaussianLaw_eval (.inr ())
    refine ⟨hgauss.aemeasurable, ?_⟩
    change (stdBrownianBridgeMeasure : Measure _).map
      (Sum.elim (fun t γ ↦ dec γ t) (fun _ γ ↦ X γ) (.inr ())) = _
    rw [hgauss.map_eq_gaussianReal]
    have hmean_Z : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))[Z] = (0 : ℝ) := by
      have hf1 : Integrable (fun γ : C(unitInterval, ℝ) ↦ c₁ * (γ p₂ - γ q₁))
          stdBrownianBridgeMeasure := ((hint p₂).sub (hint q₁)).const_mul c₁
      have hf2 : Integrable (fun γ : C(unitInterval, ℝ) ↦ c₂ * γ q₂)
          stdBrownianBridgeMeasure := (hint q₂).const_mul c₂
      change ∫ (γ : C(unitInterval, ℝ)), (c₁ * (γ p₂ - γ q₁) + c₂ * γ q₂)
        ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) = 0
      rw [integral_add hf1 hf2, integral_const_mul, integral_const_mul,
        integral_sub (hint p₂) (hint q₁), integral_eval_stdBrownianBridgeMeasure,
        integral_eval_stdBrownianBridgeMeasure, integral_eval_stdBrownianBridgeMeasure]; ring
    have hmean_X : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))[X] = (0 : ℝ) := by
      change ∫ (γ : C(unitInterval, ℝ)), v⁻¹ * Z γ
        ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) = 0
      rw [integral_const_mul, hmean_Z, mul_zero]
    have hvar_X : Var[X; stdBrownianBridgeMeasure] = v⁻¹ := by
      change Var[fun γ : C(unitInterval, ℝ) ↦ v⁻¹ * Z γ; stdBrownianBridgeMeasure] = v⁻¹
      rw [variance_const_mul, hvar_Z]; field_simp [hv_pos.ne']
    change gaussianReal ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))[X])
      Var[X; stdBrownianBridgeMeasure].toNNReal = gaussianReal 0 ⟨v⁻¹, inv_nonneg.mpr hv_pos.le⟩
    rw [hmean_X, hvar_X]; congr 1; ext; exact Real.coe_toNNReal _ (inv_nonneg.mpr hv_pos.le)
  exact ⟨hv_pos, hh_le, hh_Icc, hdec_cont, hX_cont, hind_dec, hlaw_X⟩

/-- **Distinctness of minima on disjoint subintervals** for `stdBrownianExcursionMeasure`:
for any `0 < p₁ ≤ q₁ < p₂ ≤ q₂ < 1` in `unitInterval`, almost every Brownian excursion has
strictly different infima on `Set.Icc p₁ q₁` and `Set.Icc p₂ q₂`. -/
theorem ae_sInf_ne_of_disjoint_stdBrownianExcursionMeasure
    {p₁ q₁ p₂ q₂ : unitInterval} (hp₁ : 0 < p₁) (h₁ : p₁ ≤ q₁) (h12 : q₁ < p₂)
    (h₂ : p₂ ≤ q₂) (hq₂ : q₂ < 1) :
    ∀ᵐ (e : C(unitInterval, ℝ)) ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)),
      sInf (e '' Set.Icc p₁ q₁) ≠ sInf (e '' Set.Icc p₂ q₂) := by
  have hcont {u w : unitInterval} (h : u ≤ w) :
      Continuous (fun e : C(unitInterval, ℝ) ↦ sInf (e '' Set.Icc u w)) :=
    sInf_Icc_continuousOn.comp_continuous (continuous_id.prodMk
      (continuous_const : Continuous fun _ : C(unitInterval, ℝ) ↦ (u, w))) fun _ ↦ h
  rw [coe_stdBrownianExcursionMeasure]
  refine (ae_map_iff continuous_bessel3NormMap.measurable.aemeasurable
    (isOpen_ne_fun (hcont h₁) (hcont h₂)).measurableSet).mpr ?_
  let μ3 : Measure (Fin 3 → C(unitInterval, ℝ)) :=
    Measure.pi (fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)))
  obtain ⟨hv_pos, hh_le, hh_Icc, hdec_cont, hX_cont, hind1, hlaw_X⟩ :=
    indepFun_decouple_disjoint_stdBrownianBridge h12 h₂ hq₂
  let η : (Fin 3 → C(unitInterval, ℝ)) → (Fin 3 → C(unitInterval, ℝ)) :=
    fun B i ↦ disjointDecouple q₁ p₂ q₂ (B i)
  let X₃ : (Fin 3 → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin 3) :=
    fun B ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ disjointX q₁ p₂ q₂ (B i))
  have hη_cont : Continuous η := continuous_pi fun i ↦ hdec_cont.comp (continuous_apply i)
  have hX₃_cont : Continuous X₃ := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_pi fun i ↦ hX_cont.comp (continuous_apply i))
  have hind : IndepFun η X₃ μ3 :=
    (indepFun_pi_of_indepFun hdec_cont.measurable hX_cont.measurable hind1).comp
      measurable_id (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable
  let vInv : ℝ≥0 := ⟨(disjointVar q₁ p₂ q₂)⁻¹, inv_nonneg.mpr hv_pos.le⟩
  have hvInv_ne : vInv ≠ 0 := fun h0 ↦ (inv_pos.mpr hv_pos).ne' (congrArg NNReal.toReal h0)
  have hX₃_map : μ3.map X₃ =
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 vInv).map (MeasurableEquiv.toLp 2 (Fin 3 →
        ℝ)) := by
    have hXi_m : Measurable (fun (B : Fin 3 → C(unitInterval, ℝ)) (i : Fin 3) ↦
        disjointX q₁ p₂ q₂ (B i)) :=
      Measurable.of_eval fun i ↦ hX_cont.measurable.comp (measurable_pi_apply i)
    change μ3.map ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ∘ fun B i ↦ disjointX q₁ p₂ q₂ (B i)) = _
    rw [← Measure.map_map (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable hXi_m,
      Measure.pi_map_pi fun _ ↦ hX_cont.measurable.aemeasurable]
    exact congrArg (Measure.map _) (congrArg Measure.pi (funext fun _ ↦ hlaw_X.map_eq))
  let shiftPath : (Fin 3 → C(unitInterval, ℝ)) × EuclideanSpace ℝ (Fin 3) → C(unitInterval, ℝ) :=
    fun p ↦ bessel3NormMap (fun i ↦ p.1 i + ContinuousMap.const unitInterval (p.2 i))
  have hshift_cont : Continuous shiftPath :=
    continuous_bessel3NormMap.comp (continuous_pi fun i ↦
      ((continuous_apply i).comp continuous_fst).add
        (ContinuousMap.continuous_of_continuous_uncurry _
          (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_snd).comp
            continuous_fst)))
  let S : Set ((Fin 3 → C(unitInterval, ℝ)) × EuclideanSpace ℝ (Fin 3)) :=
    {p | sInf (bessel3NormMap p.1 '' Set.Icc p₁ q₁) = sInf (shiftPath p '' Set.Icc p₂ q₂)}
  have himg_left (B : Fin 3 → C(unitInterval, ℝ)) :
      bessel3NormMap (η B) '' Set.Icc p₁ q₁ = bessel3NormMap B '' Set.Icc p₁ q₁ :=
    Set.image_congr fun t ht ↦ by
      simp only [bessel3NormMap_apply]
      have hc (i : Fin 3) : η B i t = B i t := by
        change B i t - disjointWeight q₁ p₂ q₂ t * disjointX q₁ p₂ q₂ (B i) = B i t
        rw [hh_le t ht.2, zero_mul, sub_zero]
      simp [hc]
  have hη_pos : ∀ᵐ f ∂(μ3.map η), 0 < sInf (bessel3NormMap f '' Set.Icc p₁ q₁) := by
    refine (ae_map_iff hη_cont.measurable.aemeasurable
      (isOpen_lt continuous_const ((hcont h₁).comp continuous_bessel3NormMap)).measurableSet).mpr ?_
    have hpos_inf : ∀ᵐ (e : C(unitInterval, ℝ))
        ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)),
        0 < sInf (e '' Set.Icc p₁ q₁) := by
      filter_upwards [ae_pos_on_Icc_stdBrownianExcursionMeasure hp₁ h₁
        (h12.trans (h₂.trans_lt hq₂))] with e he
      obtain ⟨t, ht, hmin⟩ := (isCompact_Icc.image e.continuous).sInf_mem
        ((Set.nonempty_Icc.mpr h₁).image _)
      exact hmin ▸ he t ht
    rw [coe_stdBrownianExcursionMeasure] at hpos_inf
    filter_upwards [(ae_map_iff continuous_bessel3NormMap.measurable.aemeasurable
      (isOpen_lt continuous_const (hcont h₁)).measurableSet).mp hpos_inf] with B hB
    simp only [Function.comp_apply]; rwa [himg_left B]
  have hnot_S : ∀ᵐ B ∂μ3, (η B, X₃ B) ∉ S := by
    refine ae_not_mem_of_indepFun hη_cont.measurable hX₃_cont.measurable hind
      (isClosed_eq ((hcont h₁).comp (continuous_bessel3NormMap.comp continuous_fst))
        ((hcont h₂).comp hshift_cont)).measurableSet ?_
    filter_upwards [hη_pos] with f hf
    rw [hX₃_map]; refine map_toLp_pi_gaussianReal_ac_volume hvInv_ne ?_
    let fvec : unitInterval → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 (fun i ↦ f i t)
    have hfvec_cont : Continuous fvec :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ (f i).continuous)
    rw [show {x : EuclideanSpace ℝ (Fin 3) | (f, x) ∈ S} =
        {x | sInf ((fun t ↦ ‖x + fvec t‖) '' Set.Icc p₂ q₂) =
          sInf (bessel3NormMap f '' Set.Icc p₁ q₁)} by
      ext x; simp only [S, mem_ofPred_eq]
      rw [show shiftPath (f, x) '' Set.Icc p₂ q₂ = (fun t ↦ ‖x + fvec t‖) '' Set.Icc p₂ q₂ from
        Set.image_congr fun t _ ↦ by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
          simp only [shiftPath, bessel3NormMap_apply, add_apply,
            ContinuousMap.const_apply, PiLp.add_apply, fvec, Real.norm_eq_abs, sq_abs]
          congr 1; ring, eq_comm]]
    exact volume_sInf_norm_add_eq_zero h₂ fvec hfvec_cont hf
  filter_upwards [hnot_S] with B hB
  have himg2 : bessel3NormMap B '' Set.Icc p₂ q₂ = shiftPath (η B, X₃ B) '' Set.Icc p₂ q₂ :=
    Set.image_congr fun t ht ↦ by
      simp only [shiftPath, bessel3NormMap_apply, add_apply,
        ContinuousMap.const_apply]
      have hc (i : Fin 3) : η B i t + X₃ B i = B i t := by
        change (B i t - disjointWeight q₁ p₂ q₂ t * disjointX q₁ p₂ q₂ (B i)) +
          disjointX q₁ p₂ q₂ (B i) = B i t
        rw [hh_Icc t ht, one_mul, sub_add_cancel]
      simp [hc]
  rw [← himg_left B, himg2]; exact hB

/-! ### 5. Uniqueness and Interiority of Subinterval Minimizers -/

/-- **Almost-sure unique interior minimizer** for `stdBrownianExcursionMeasure`:
for any `0 < a < b < 1` in `unitInterval`, almost every Brownian excursion attains its minimum on
`Set.Icc a b` at a unique point, which lies strictly inside `Set.Ioo a b` and coincides with
`intervalArgmin e a b`. -/
theorem ae_unique_interior_min_stdBrownianExcursionMeasure {a b : unitInterval}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∀ᵐ e ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)),
      intervalArgmin e a b ∈ Set.Ioo a b ∧
        ∀ t ∈ Set.Icc a b, e t = sInf (e '' Set.Icc a b) → t = intervalArgmin e a b := by
  let pr (q : ℚ) : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ)
  let Q : Set (ℚ × ℚ × ℚ × ℚ) :=
    {q | (a : ℝ) < (q.1 : ℝ) ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
      (q.2.2.2 : ℝ) < (b : ℝ)}
  have hq_coe (q : ℚ) (h0 : (0 : ℝ) ≤ (q : ℝ)) (h1' : (q : ℝ) ≤ 1) : (pr q : ℝ) = (q : ℝ) := by
    rw [Set.coe_projIcc, min_eq_right h1', max_eq_right h0]
  have hQ_disj : ∀ᵐ (e : C(unitInterval, ℝ))
      ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)), ∀ q : Q,
        sInf (e '' Set.Icc (pr q.val.1) (pr q.val.2.1)) ≠
          sInf (e '' Set.Icc (pr q.val.2.2.1) (pr q.val.2.2.2)) := by
    refine ae_all_iff.mpr fun ⟨⟨r₁, s₁, r₂, s₂⟩, hr₁, h1, h12, h2, hs₂⟩ ↦ ?_
    have ha0 : (0 : ℝ) < (a : ℝ) := ha; have hb1 : (b : ℝ) < 1 := hb
    have h1' : (r₁ : ℝ) < (s₁ : ℝ) := by exact_mod_cast h1
    have h12' : (s₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast h12
    have h2' : (r₂ : ℝ) < (s₂ : ℝ) := by exact_mod_cast h2
    have hr1_c := hq_coe r₁ (by linarith) (by linarith); have hs1_c :=
      hq_coe s₁ (by linarith) (by linarith)
    have hr2_c := hq_coe r₂ (by linarith) (by linarith); have hs2_c :=
      hq_coe s₂ (by linarith) (by linarith)
    exact ae_sInf_ne_of_disjoint_stdBrownianExcursionMeasure
      (by rw [← Subtype.coe_lt_coe, hr1_c]; change (0 : ℝ) < (r₁ : ℝ); linarith)
      (by rw [← Subtype.coe_le_coe, hr1_c, hs1_c]; exact h1'.le)
      (by rw [← Subtype.coe_lt_coe, hs1_c, hr2_c]; exact h12')
      (by rw [← Subtype.coe_le_coe, hr2_c, hs2_c]; exact h2'.le)
      (by rw [← Subtype.coe_lt_coe, hs2_c]; change (s₂ : ℝ) < 1; linarith)
  filter_upwards [ae_inf_lt_left_stdBrownianExcursionMeasure ha hab hb,
    ae_inf_lt_right_stdBrownianExcursionMeasure ha hab hb, hQ_disj] with e hleft hright hdisj
  let m := intervalArgmin e a b
  have hm_Icc : m ∈ Set.Icc a b := intervalArgmin_mem_Icc e hab.le
  have hm_eq : e m = sInf (e '' Set.Icc a b) := apply_intervalArgmin_eq_sInf e hab.le
  have hlt_of {u : unitInterval} (h : ∃ t ∈ Set.Ioo a b, e t < e u) :
      sInf (e '' Set.Icc a b) < e u := by
    obtain ⟨t, ht, hlt⟩ := h
    exact (csInf_le (isCompact_Icc.image e.continuous).bddBelow
      ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩).trans_lt hlt
  have hlt_a := hlt_of hleft; have hlt_b := hlt_of hright
  have hm_Ioo : m ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hm_Icc.1 fun h ↦ hlt_a.ne (by rw [← hm_eq, ← h]),
     lt_of_le_of_ne hm_Icc.2 fun h ↦ hlt_b.ne (by rw [← hm_eq, h])⟩
  refine ⟨hm_Ioo, fun t ht hmin ↦ ?_⟩
  by_contra hne
  have hmt : m < t := lt_of_le_of_ne (intervalArgmin_le_of_eq_sInf e hab.le ht hmin) (Ne.symm hne)
  have ht_lt_b : t < b := lt_of_le_of_ne ht.2 fun h ↦ hlt_b.ne (by rw [← hmin, h])
  obtain ⟨r₁, har1, hr1m⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hm_Ioo.1)
  obtain ⟨s₁, hms1, hs1t⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hmt)
  obtain ⟨r₂, hs1r2, hr2t⟩ := exists_rat_btwn hs1t
  obtain ⟨s₂, hts2, hs2b⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr ht_lt_b)
  have hq_mem : (r₁, s₁, r₂, s₂) ∈ Q := ⟨har1, by exact_mod_cast hr1m.trans hms1,
    by exact_mod_cast hs1r2, by exact_mod_cast hr2t.trans hts2, hs2b⟩
  have hp1_c := hq_coe r₁ (by linarith [a.property.1]) (by linarith [b.property.2])
  have hq1_c := hq_coe s₁ (by linarith [a.property.1]) (by linarith [b.property.2])
  have hp2_c := hq_coe r₂ (by linarith [a.property.1]) (by linarith [b.property.2])
  have hq2_c := hq_coe s₂ (by linarith [a.property.1]) (by linarith [b.property.2])
  have hsInf_eq (u w x : unitInterval) (hu : a ≤ u) (hw : w ≤ b) (hx : x ∈ Set.Icc u w)
      (hxm : e x = sInf (e '' Set.Icc a b)) : sInf (e '' Set.Icc u w) = sInf (e '' Set.Icc a b) :=
    le_antisymm ((csInf_le (isCompact_Icc.image e.continuous).bddBelow ⟨x, hx, rfl⟩).trans_eq hxm)
      (le_csInf ((Set.nonempty_Icc.mpr (hx.1.trans hx.2)).image _) fun _ ⟨y, hy, hy'⟩ ↦
        hy' ▸ csInf_le (isCompact_Icc.image e.continuous).bddBelow
          ⟨y, ⟨hu.trans hy.1, hy.2.trans hw⟩, rfl⟩)
  exact hdisj ⟨(r₁, s₁, r₂, s₂), hq_mem⟩ <|
    (hsInf_eq (pr r₁) (pr s₁) m (by rw [← Subtype.coe_le_coe, hp1_c]; exact har1.le)
      (by rw [← Subtype.coe_le_coe, hq1_c]; linarith)
      ⟨by rw [← Subtype.coe_le_coe, hp1_c]; exact hr1m.le,
        by rw [← Subtype.coe_le_coe, hq1_c]; exact hms1.le⟩ hm_eq).trans
    (hsInf_eq (pr r₂) (pr s₂) t (by rw [← Subtype.coe_le_coe, hp2_c]; linarith)
      (by rw [← Subtype.coe_le_coe, hq2_c]; exact hs2b.le)
      ⟨by rw [← Subtype.coe_le_coe, hp2_c]; exact hr2t.le,
        by rw [← Subtype.coe_le_coe, hq2_c]; exact hts2.le⟩ hmin).symm

end PaperLib.ProbabilityTheory
