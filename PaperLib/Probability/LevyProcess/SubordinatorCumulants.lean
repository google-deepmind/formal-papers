module

public import PaperLib.Probability.LevyProcess.SelfDecomposable
public import PaperLib.Probability.Moments.Cumulant

import PaperLib.Probability.LevyProcess.SubordinatorFourier
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Cumulants of Pure-Jump Subordinators and Independent Convolutions

Develops the exponential-integrability, moment-generating, cumulant-generating, and classical
cumulant theory for pure-jump subordinators (Cont & Tankov Proposition 3.13) and convolutions of
real probability measures:

1. **PRM bridge and exponential moments** (`mem_integrableExpSet_pureJumpLevyMeasure`,
   `zero_mem_interior_integrableExpSet_pureJumpLevyMeasure`, `mgf_id_pureJumpLevyMeasure`,
   `cgf_id_pureJumpLevyMeasure`): identifies `pureJumpLevyMeasure 0 Q hfv` as the time-`1` law of
   `prmSubordinator Q`, computes `mgf id` and `cgf id` on `(-∞, r)` when `Q` has an exponential
   moment at `r > 0`, and establishes polynomial-exponential integrability
   `integrable_pow_mul_exp_of_subordinator`.
2. **Subordinator cumulant formulas** (`cumulant_id_pureJumpLevyMeasure_one`,
   `cumulant_id_pureJumpLevyMeasure`, `cumulant_id_pureJumpLevyMeasure_zero_drift`): proves
   $\kappa_1 = \gamma_0 + \int x\,Q(dx)$ and $\kappa_k = \int x^k\,Q(dx)$ for $k \ge 2$ via
   dominated differentiation under the integral sign.
3. **Convolution and shift cumulants** (`zero_mem_interior_integrableExpSet_conv`,
   `cumulant_id_conv`, `cumulant_id_dirac_conv_one`, `cumulant_id_dirac_conv_of_two_le`).

## Main declarations

* `ProbabilityTheory.mem_integrableExpSet_pureJumpLevyMeasure`,
  `ProbabilityTheory.zero_mem_interior_integrableExpSet_pureJumpLevyMeasure`,
  `ProbabilityTheory.mgf_id_pureJumpLevyMeasure`,
  `ProbabilityTheory.cgf_id_pureJumpLevyMeasure`,
  `ProbabilityTheory.integrable_pow_mul_exp_of_subordinator`.
* `ProbabilityTheory.cumulant_id_pureJumpLevyMeasure_one`,
  `ProbabilityTheory.cumulant_id_pureJumpLevyMeasure`,
  `ProbabilityTheory.cumulant_id_pureJumpLevyMeasure_zero_drift`.
* `ProbabilityTheory.zero_mem_interior_integrableExpSet_conv`,
  `ProbabilityTheory.cumulant_id_conv`,
  `ProbabilityTheory.cumulant_id_dirac_conv_one`,
  `ProbabilityTheory.cumulant_id_dirac_conv_of_two_le`.

## References

* Nicola Cufaro Petroni, Piergiacomo Sabino, *Tempered stable distributions and finite variation
  Ornstein-Uhlenbeck processes*, arXiv:2011.09147 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal Nat NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

/-! ### Cumulants of pure-jump subordinators (Cont & Tankov Prop. 3.13) -/

section SubordinatorCumulants

private lemma pureJumpLevyMeasure_zero_eq_map_prmSubordinator {Q : Measure ℝ} [SigmaFinite Q]
    (hQ : IsSubordinatorLevyMeasure Q) :
    pureJumpLevyMeasure 0 Q (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2 =
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod Q).poissonLaw.map (prmSubordinator Q 1) := by
  have hlaw := hasZeroDriftSubordinatorLaw_prmSubordinator hQ
  have hm : Measurable (prmSubordinator Q 1) := hlaw.1.1.measurable_eval zero_le_one
  have : IsProbabilityMeasure
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod Q).poissonLaw.map (prmSubordinator Q 1)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hlaw.1.1.isProbabilityMeasure
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_pureJumpLevyMeasure, pureJumpCharFun_def, pureJumpCharExp_def, Complex.ofReal_one,
    one_mul, Complex.ofReal_zero, mul_zero, zero_mul, zero_add,
    charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  have hcf := charFun_prmSubordinator hQ zero_le_one u
  simp only [Complex.ofReal_one, neg_mul, one_mul] at hcf
  have hleft : (∫ ω, Complex.exp ((u : ℂ) * (prmSubordinator Q 1 ω : ℂ) * Complex.I)
      ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod Q).poissonLaw) =
      Complex.exp (-subordinatorCharExponent Q u) := by
    rw [← hcf]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only; congr 1; ring
  rw [hleft]
  congr 1
  rw [subordinatorCharExponent_def, ← integral_neg]
  have hQ_res : Q.restrict (Set.Ioi (0 : ℝ)) = Q := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff, show {a : ℝ | a ∉ Set.Ioi (0 : ℝ)} = Set.Iic 0 by ext x; simp]
    exact hQ.1.2
  rw [hQ_res]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

private lemma expNeg_ofReal_eq {y : ℝ} (hy : 0 ≤ y) :
    (ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-y)) := by
  rw [← ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, ENNReal.expNeg_coe,
    show ((ENNReal.ofReal y).toNNReal : ℝ) = y from ENNReal.toReal_ofReal hy]; rfl

private lemma ae_prmGood_poissonLaw {Q : Measure ℝ} [SigmaFinite Q]
    (hQ : IsSubordinatorLevyMeasure Q) :
    ∀ᵐ ω ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod Q).poissonLaw,
      ∀ n : ℕ, ∫⁻ p in Set.Ioc (0 : ℝ) n ×ˢ Set.Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞ := by
  let P := ((volume.restrict (Set.Ioi (0 : ℝ))).prod Q).poissonLaw
  rw [ae_all_iff]; intro n
  let S (ω : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
    ∫⁻ p in Set.Ioc (0 : ℝ) n ×ˢ Set.Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω
  have hI : MeasurableSet (Set.Ioc (0 : ℝ) n ×ˢ Set.Ioi (0 : ℝ)) :=
    measurableSet_Ioc.prod measurableSet_Ioi
  have hSm : MeasurableSet {ω : Measure (ℝ × ℝ) | S ω < ∞} := by
    have hm := Measure.measurable_lintegral
      (f := Set.indicator (Set.Ioc (0 : ℝ) n ×ˢ Set.Ioi (0 : ℝ))
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2))
      ((ENNReal.measurable_ofReal.comp measurable_snd).indicator hI)
    have hSeq : S =
        fun ω ↦ ∫⁻ p, Set.indicator (Set.Ioc (0 : ℝ) n ×ˢ Set.Ioi (0 : ℝ))
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) p ∂ω :=
      funext fun ω ↦ (lintegral_indicator hI _).symm
    rw [hSeq]
    exact measurableSet_lt hm measurable_const
  let c (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have hlim_int : Tendsto (fun k : ℕ ↦ ∫ x in Set.Ioi 0, (1 - Real.exp (-c k * x)) ∂Q)
      atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun k x ↦ 1 - Real.exp (-c k * x)) (f := fun _ ↦ (0 : ℝ)) (fun x ↦ min 1 x)
      (fun _ ↦ by fun_prop) hQ.integrableOn_min_one
      (fun k ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hc0 : 0 ≤ c k := by positivity
        have hc1 : c k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le])))]
        exact le_min (by linarith [Real.exp_pos (-c k * x)])
          ((by linarith [Real.add_one_le_exp (-c k * x)] :
            1 - Real.exp (-c k * x) ≤ c k * x).trans (mul_le_of_le_one_left hx.le hc1)))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
        have h0 : Tendsto (fun k : ℕ ↦ -c k * x) atTop (𝓝 0) := by
          simpa [c] using ((tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).neg).mul_const x
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (Real.continuous_exp.continuousAt.tendsto.comp h0))
    rwa [integral_zero] at h
  have hlim1 : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (Real.exp (-(n : ℝ) * ∫ x in Set.Ioi 0, (1 - Real.exp (-c k * x)) ∂Q)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (hlim_int.const_mul (-(n : ℝ))))
  have h1 : 1 ≤ P {ω | S ω < ∞} := le_of_tendsto hlim1 (.of_forall fun k ↦ by
    have hlam : 0 ≤ c k := by positivity
    let Λ : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioi (0 : ℝ))).prod Q
    let f : ℝ × ℝ → ℝ≥0∞ :=
      Set.indicator (Set.Ioc (0 : ℝ) n ×ˢ Set.Ioi (0 : ℝ)) (fun p ↦ ENNReal.ofReal (c k * p.2))
    have hf : Measurable f :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd)).indicator hI
    have hlap := Measure.laplaceFunctional_poissonLaw Λ hf
    have hlhs : Λ.poissonLaw.laplaceFunctional id f = ∫⁻ ω, ENNReal.expNeg
        (ENNReal.ofReal (c k) * S ω) ∂P := by
      rw [Measure.laplaceFunctional_def]
      refine lintegral_congr fun ω ↦ congrArg (fun z : ℝ≥0 ↦ (z : ℝ≥0∞))
        (congrArg ENNReal.expNeg ?_)
      dsimp only [f, id_eq, S]
      rw [lintegral_indicator hI,
        setLIntegral_congr_fun hI (fun _ _ ↦ ENNReal.ofReal_mul hlam)]
      exact lintegral_const_mul (ENNReal.ofReal (c k))
        (ENNReal.measurable_ofReal.comp measurable_snd)
    have hrhs : (ENNReal.expNeg (∫⁻ p, 1 - (ENNReal.expNeg (f p) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (-(n : ℝ) * ∫ x in Set.Ioi 0, (1 - Real.exp (-c k * x)) ∂Q)) := by
      have hfn : (fun p : ℝ × ℝ ↦ 1 - (ENNReal.expNeg (f p) : ℝ≥0∞)) =
          Set.indicator (Set.Ioc (0 : ℝ) n ×ˢ Set.Ioi (0 : ℝ))
            (fun p ↦ ENNReal.ofReal (1 - Real.exp (-c k * p.2))) := by
        ext p
        by_cases hp : p ∈ Set.Ioc (0 : ℝ) n ×ˢ Set.Ioi (0 : ℝ)
        · simp only [f, Set.indicator_of_mem hp, expNeg_ofReal_eq (mul_nonneg hlam hp.2.le),
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _), neg_mul]
        · simp only [f, Set.indicator_of_notMem hp, ENNReal.expNeg_zero, ENNReal.coe_one, tsub_self]
      rw [hfn, lintegral_indicator hI, ← Measure.prod_restrict,
        lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (1 - Real.exp (-c k * p.2))) (by fun_prop)]
      simp only [lintegral_const, Measure.restrict_apply_univ,
        Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
      have hint_e : Integrable (fun x : ℝ ↦ 1 - Real.exp (-c k * x))
          (Q.restrict (Set.Ioi 0)) :=
        ((hQ.integrableOn_min_one).const_mul (max 1 (c k))).mono' (by fun_prop) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le])))]
          rcases le_total 1 x with hx1 | hx1
          · rw [min_eq_left hx1, mul_one]; linarith [Real.exp_pos (-c k * x), le_max_left 1 (c k)]
          · rw [min_eq_right hx1]; nlinarith [Real.add_one_le_exp (-c k * x),
              le_max_right (1 : ℝ) (c k), hx.le])
      have hnn_e : ∀ᵐ x ∂Q.restrict (Set.Ioi 0), 0 ≤ 1 - Real.exp (-c k * x) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le]))
      rw [mul_comm, ← ofReal_integral_eq_lintegral_ofReal hint_e hnn_e,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
        expNeg_ofReal_eq (mul_nonneg (Nat.cast_nonneg n) (integral_nonneg_of_ae hnn_e)), neg_mul]
    rw [hlhs, hrhs] at hlap
    rw [← hlap, ← lintegral_indicator_one hSm]
    refine lintegral_mono fun ω ↦ ?_
    by_cases hω : S ω < ∞
    · rw [Set.indicator_of_mem hω]; exact ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
    · have htop : S ω = ∞ := top_unique (le_of_not_gt hω)
      rw [Set.indicator_of_notMem hω, htop,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity : 0 < c k)).ne',
        ENNReal.expNeg_top]; exact zero_le)
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff (μ := P) hSm).mpr (le_antisymm prob_le_one h1)

private lemma integrable_exp_mul_sub_one_of_lt {Q : Measure ℝ} (hQ : IsSubordinatorLevyMeasure Q)
    {r t : ℝ} (hint : Integrable (fun x : ℝ ↦ Real.exp (r * x) - 1) Q) (ht : t < r) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x) - 1) Q := by
  have hQ_res : Q.restrict (Set.Ioi (0 : ℝ)) = Q := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff, show {a : ℝ | a ∉ Set.Ioi (0 : ℝ)} = Set.Iic 0 by ext x; simp]
    exact hQ.1.2
  rcases le_or_gt t 0 with ht0 | ht0
  · have h1 : IntegrableOn (fun x : ℝ ↦ 1 - Real.exp (t * x)) (Set.Ioi (0 : ℝ)) Q :=
      ((hQ.integrableOn_min_one).const_mul (max 1 (-t))).mono' (by fun_prop) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le])))]
        rcases le_total 1 x with hx1 | hx1
        · rw [min_eq_left hx1, mul_one]; linarith [Real.exp_pos (t * x), le_max_left 1 (-t)]
        · rw [min_eq_right hx1]; nlinarith [Real.add_one_le_exp (t * x), le_max_right 1 (-t),
            hx.le])
    rw [IntegrableOn, hQ_res] at h1
    exact h1.neg.congr (ae_of_all _ fun x ↦ by dsimp; ring)
  · refine hint.mono' (by fun_prop) ?_
    have hae : ∀ᵐ x ∂Q, 0 < x := by
      rw [ae_iff, show {a : ℝ | ¬ (0 < a)} = Set.Iic 0 by ext x; simp]
      exact hQ.1.2
    filter_upwards [hae] with x (hx : 0 < x)
    have h1 : 0 ≤ Real.exp (t * x) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht0.le hx.le))
    rw [Real.norm_of_nonneg h1]
    exact sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith)) 1

private lemma mgf_id_pureJumpLevyMeasure_zero {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {r t : ℝ}
    (hint : Integrable (fun x : ℝ ↦ Real.exp (r * x) - 1) Q) (ht : t < r) :
    t ∈ integrableExpSet id (pureJumpLevyMeasure 0 Q
        (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2) ∧
      mgf id (pureJumpLevyMeasure 0 Q
          (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2) t =
        Real.exp (∫ x, (Real.exp (t * x) - 1) ∂Q) := by
  let : SigmaFinite Q := hQ.1.1.sigmaFinite
  let P := ((volume.restrict (Set.Ioi (0 : ℝ))).prod Q).poissonLaw
  have hlaw := hasZeroDriftSubordinatorLaw_prmSubordinator hQ
  have hm : Measurable (prmSubordinator Q 1) := hlaw.1.1.measurable_eval zero_le_one
  have hP : IsProbabilityMeasure P := hlaw.1.1.isProbabilityMeasure
  have hmap := pureJumpLevyMeasure_zero_eq_map_prmSubordinator hQ
  have hQ_res : Q.restrict (Set.Ioi (0 : ℝ)) = Q := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff, show {a : ℝ | a ∉ Set.Ioi (0 : ℝ)} = Set.Iic 0 by ext x; simp]
    exact hQ.1.2
  have hcont_exp : Continuous fun x : ℝ ↦ Real.exp (t * id x) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rcases le_or_gt t 0 with ht0 | ht0
  · have hint_exp : Integrable (fun ω ↦ Real.exp (t * prmSubordinator Q 1 ω)) P :=
      TauCeti.integrable_exp_mul_of_ge t 0 ht0 hm.aemeasurable
        (ae_of_all _ fun ω ↦ hlaw.1.nonneg ω zero_le_one)
    have hmem : t ∈ integrableExpSet id
        (pureJumpLevyMeasure 0 Q (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2) := by
      rw [hmap, integrableExpSet, Set.mem_ofPred_eq,
        integrable_map_measure hcont_exp.aestronglyMeasurable hm.aemeasurable]
      exact hint_exp
    refine ⟨hmem, ?_⟩
    rw [hmap, mgf, integral_map hm.aemeasurable hcont_exp.aestronglyMeasurable]
    have hlap := laplace_prmSubordinator hQ zero_le_one (neg_nonneg.mpr ht0)
    simp only [id_eq, neg_neg, neg_one_mul] at hlap ⊢
    rw [hlap]
    congr 1
    rw [← integral_neg, hQ_res]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring_nf)
  · let A (n : ℕ) : Set ℝ := Set.Ici (((n : ℝ) + 1)⁻¹)
    let Qn (n : ℕ) : Measure ℝ := Q.restrict (A n)
    have hQn_sub (n : ℕ) : IsSubordinatorLevyMeasure (Qn n) := by
      refine isSubordinatorLevyMeasure_iff.mpr ⟨⟨hQ.1.1.restrict _,
        le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hQ.1.2) bot_le⟩,
        (lintegral_mono' (Measure.restrict_mono Subset.rfl Measure.restrict_le_self)
          le_rfl).trans_lt hQ.2⟩
    have hQn_fin (n : ℕ) : IsFiniteMeasure (Qn n) := by
      have hge := hQ.1.1.isFiniteMeasure_restrict_norm_ge (ε := ((n : ℝ) + 1)⁻¹) (by positivity)
      refine ⟨(Measure.restrict_mono (show A n ⊆ {x : ℝ | ((n : ℝ) + 1)⁻¹ ≤ ‖x‖} from
        fun x (hx : ((n : ℝ) + 1)⁻¹ ≤ x) ↦ by
          simpa [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le (by positivity) hx)] using hx)
        le_rfl Set.univ).trans_lt hge.measure_univ_lt_top⟩
    let sn (n : ℕ) : Set (ℝ × ℝ) := Set.univ ×ˢ A n
    have hsn_meas (n : ℕ) : MeasurableSet (sn n) := MeasurableSet.univ.prod measurableSet_Ici
    let Xn (n : ℕ) (ω : Measure (ℝ × ℝ)) : ℝ := prmSubordinator (Qn n) 1 (ω.restrict (sn n))
    have hXn_meas (n : ℕ) : Measurable (Xn n) :=
      ((hasZeroDriftSubordinatorLaw_prmSubordinator (hQn_sub n)).1.1.measurable_eval
        zero_le_one).comp (by
        refine Measure.measurable_measure.mpr fun s hs ↦ ?_
        simpa only [Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter (hsn_meas n)))
    have hXn_law (n : ℕ) :
        P.map (Xn n) = compoundPoissonSemigroup (Qn n) 1 := by
      have hPRM := isPoissonRandomMeasure_of_laplaceFunctional
        (Λ := (volume.restrict (Set.Ioi (0 : ℝ))).prod Q) measurable_id
        (fun _ hf ↦ Measure.laplaceFunctional_poissonLaw _ hf)
      have hres_prm := hPRM.restrict (hsn_meas n)
      have hΛ_eq : ((volume.restrict (Set.Ioi (0 : ℝ))).prod Q).restrict (sn n) =
          (volume.restrict (Set.Ioi (0 : ℝ))).prod (Qn n) := by
        simpa [sn, Qn, Measure.restrict_univ] using
          (Measure.prod_restrict Set.univ (A n) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
            (ν := Q)).symm
      rw [hΛ_eq] at hres_prm
      have hident := hres_prm.identDistrib (isPoissonRandomMeasure_of_laplaceFunctional
        (Λ := (volume.restrict (Set.Ioi (0 : ℝ))).prod (Qn n)) measurable_id
        (fun _ hf ↦ Measure.laplaceFunctional_poissonLaw _ hf))
      have hlaw_n : P.map (Xn n) =
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (Qn n)).poissonLaw.map
            (prmSubordinator (Qn n) 1) :=
        (hident.comp ((hasZeroDriftSubordinatorLaw_prmSubordinator (hQn_sub n)).1.1.measurable_eval
          zero_le_one)).map_eq
      rw [hlaw_n]
      let : SigmaFinite (Qn n) := (hQn_sub n).1.1.sigmaFinite
      have hm_n := (hasZeroDriftSubordinatorLaw_prmSubordinator (hQn_sub n)).1.1.measurable_eval
        zero_le_one
      have : IsProbabilityMeasure
          (((volume.restrict (Set.Ioi (0 : ℝ))).prod (Qn n)).poissonLaw.map
            (prmSubordinator (Qn n) 1)) :=
        (Measure.isProbabilityMeasure_map_iff hm_n.aemeasurable).mpr
          (hasZeroDriftSubordinatorLaw_prmSubordinator (hQn_sub n)).1.1.isProbabilityMeasure
      refine Measure.ext_of_charFun (funext fun u ↦ ?_)
      rw [charFun_apply_real, integral_map hm_n.aemeasurable (by fun_prop),
        charFun_compoundPoissonSemigroup]
      have hcf := charFun_prmSubordinator (hQn_sub n) zero_le_one u
      simp only [Complex.ofReal_one, neg_mul, one_mul] at hcf
      rw [show (∫ ω, Complex.exp ((u : ℂ) * (prmSubordinator (Qn n) 1 ω : ℂ) * Complex.I)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (Qn n)).poissonLaw) =
          Complex.exp (-subordinatorCharExponent (Qn n) u) by
        rw [← hcf]; refine integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; congr 1; ring)]
      congr 1
      rw [NNReal.coe_one, Complex.ofReal_one, one_mul, subordinatorCharExponent_def, ← integral_neg]
      have hQn_res : (Qn n).restrict (Set.Ioi (0 : ℝ)) = Qn n := by
        refine Measure.restrict_eq_self_of_ae_mem ?_
        rw [ae_iff, show {a : ℝ | a ∉ Set.Ioi (0 : ℝ)} = Set.Iic 0 by ext x; simp]
        exact (hQn_sub n).1.2
      rw [hQn_res]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial, neg_sub]
      congr 2; push_cast; ring
    have hint_Qn (n : ℕ) : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (Qn n) := by
      have h1 : Integrable (fun x : ℝ ↦ Real.exp (t * x) - 1) (Qn n) :=
        (integrable_exp_mul_sub_one_of_lt hQ hint ht).restrict
      exact (h1.add (integrable_const (1 : ℝ))).congr (ae_of_all _ fun x ↦ sub_add_cancel _ _)
    have hmgf_Xn (n : ℕ) :
        ∫ ω, Real.exp (t * Xn n ω) ∂P = Real.exp (∫ x in A n, (Real.exp (t * x) - 1) ∂Q) := by
      have hmap_n : ∫ ω, Real.exp (t * Xn n ω) ∂P =
          ∫ x, Real.exp (t * x) ∂(P.map (Xn n)) :=
        (integral_map (hXn_meas n).aemeasurable hcont_exp.aestronglyMeasurable).symm
      rw [hmap_n, hXn_law n, compoundPoissonSemigroup_def, mul_one]
      have hcond := mgf_compoundPoissonMeasure_cond (μ := Qn n) (f := AddMonoidHom.id ℝ)
        measurable_id (measure_ne_top _ Set.univ) (t := t) (hint_Qn n).integrableOn
      simp only [mgf, AddMonoidHom.coe_id, id_eq] at hcond
      rw [hcond]
      congr 1
      rw [setIntegral_univ, show (Qn n).real Set.univ = ∫ _ : ℝ, (1 : ℝ) ∂Qn n by simp,
        ← integral_sub (hint_Qn n) (integrable_const 1)]
    have hmono_Xn : ∀ᵐ ω ∂P, Monotone (fun n ↦ Xn n ω) ∧
        Tendsto (fun n ↦ Xn n ω) atTop (𝓝 (prmSubordinator Q 1 ω)) := by
      filter_upwards [ae_prmGood_poissonLaw hQ] with ω hω
      have hω_sn (n : ℕ) : ∀ m : ℕ,
          ∫⁻ p in Set.Ioc (0 : ℝ) m ×ˢ Set.Ioi (0 : ℝ),
            ENNReal.ofReal p.2 ∂(ω.restrict (sn n)) < ∞ :=
        fun m ↦ (lintegral_mono' (Measure.restrict_mono Subset.rfl Measure.restrict_le_self)
          le_rfl).trans_lt (hω m)
      have hval (n : ℕ) : Xn n ω =
          (∫⁻ p in Set.Ioc (0 : ℝ) 1 ×ˢ A n, ENNReal.ofReal p.2 ∂ω).toReal := by
        dsimp only [Xn]
        rw [prmSubordinator_def, ite_eq_left ⟨hQn_sub n, zero_le_one, hω_sn n⟩,
          Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioi),
          show (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) ∩ sn n = Set.Ioc (0 : ℝ) 1 ×ˢ A n by
            ext ⟨a, b⟩
            simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioi, sn, Set.mem_univ,
              true_and, A, Set.mem_Ici]
            exact ⟨fun ⟨ha, hb⟩ ↦ ⟨ha.1, hb⟩, fun ⟨ha, hb⟩ ↦
              ⟨⟨ha, (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)).trans_le hb⟩, hb⟩⟩]
      have hvalQ : prmSubordinator Q 1 ω =
          (∫⁻ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω).toReal := by
        rw [prmSubordinator_def, ite_eq_left ⟨hQ, zero_le_one, hω⟩]
      have hfin_lim :
          ∫⁻ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞ := by
        simpa using hω 1
      have hmono_A : Monotone A := fun m n hmn x hx ↦
        (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans hx
      have hUnion :
          ⋃ n : ℕ, (Set.Ioc (0 : ℝ) 1 ×ˢ A n) = Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ) := by
        ext ⟨s, y⟩
        simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioi, A, Set.mem_Ici]
        exact ⟨fun ⟨n, hs, hy⟩ ↦ ⟨hs, lt_of_lt_of_le (by positivity) hy⟩,
          fun ⟨hs, hy⟩ ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt hy
            ⟨n, hs, by simpa [one_div] using hn.le⟩⟩
      constructor
      · intro m n hmn
        dsimp only
        rw [hval m, hval n]
        exact ENNReal.toReal_mono
          ((lintegral_mono_set (Set.prod_mono Subset.rfl
              (fun _ h ↦ lt_of_lt_of_le (by positivity) h)) |>.trans_lt hfin_lim).ne)
          (lintegral_mono_set (Set.prod_mono Subset.rfl (hmono_A hmn)))
      · have htend_lin : Tendsto (fun n ↦
            ∫⁻ p in Set.Ioc (0 : ℝ) 1 ×ˢ A n, ENNReal.ofReal p.2 ∂ω) atTop
            (𝓝 (∫⁻ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ), ENNReal.ofReal p.2 ∂ω)) := by
          have hI_n (k : ℕ) : MeasurableSet (Set.Ioc (0 : ℝ) 1 ×ˢ A k) :=
            measurableSet_Ioc.prod measurableSet_Ici
          simp_rw [← lintegral_indicator (hI_n _),
            ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi)]
          refine lintegral_tendsto_of_tendsto_of_monotone
            (fun k ↦ ((ENNReal.measurable_ofReal.comp measurable_snd).indicator
              (hI_n k)).aemeasurable)
            (.of_forall fun p m n hmn ↦ ?_) (.of_forall fun p ↦ ?_)
          · dsimp only
            by_cases hp : p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ A m
            · have hp' : p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ A n := ⟨hp.1, hmono_A hmn hp.2⟩
              rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
            · rw [Set.indicator_of_notMem hp]; exact bot_le
          · by_cases hp : p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)
            · have hpU := hp
              rw [← hUnion] at hp
              obtain ⟨N, hN1, hN2⟩ := Set.mem_iUnion.mp hp
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [Filter.eventually_ge_atTop N] with k hk
              have hmemk : p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ A k := ⟨hN1, hmono_A hk hN2⟩
              rw [Set.indicator_of_mem hmemk, Set.indicator_of_mem hpU]
            · refine tendsto_const_nhds.congr fun k ↦ ?_
              have hnp : p ∉ Set.Ioc (0 : ℝ) 1 ×ˢ A k := fun h ↦
                hp ⟨h.1, lt_of_lt_of_le (by positivity) h.2⟩
              rw [Set.indicator_of_notMem hnp, Set.indicator_of_notMem hp]
        rw [hvalQ]
        simpa [Function.comp_def, hval] using
          (ENNReal.continuousAt_toReal hfin_lim.ne).tendsto.comp htend_lin
    have hMCT :
        ∫⁻ ω, ENNReal.ofReal (Real.exp (t * prmSubordinator Q 1 ω)) ∂P =
          ENNReal.ofReal (Real.exp (∫ x, (Real.exp (t * x) - 1) ∂Q)) := by
      have hm_lim : Tendsto (fun n ↦
          ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Xn n ω)) ∂P) atTop
          (𝓝 (∫⁻ ω, ENNReal.ofReal (Real.exp (t * prmSubordinator Q 1 ω)) ∂P)) := by
        refine lintegral_tendsto_of_tendsto_of_monotone
          (fun n ↦ (ENNReal.measurable_ofReal.comp
            (Real.continuous_exp.measurable.comp (measurable_const_mul t))).comp
              (hXn_meas n) |>.aemeasurable)
          (hmono_Xn.mono fun ω ⟨hmono, _⟩ m n hmn ↦
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (hmono hmn) ht0.le)))
          (hmono_Xn.mono fun ω ⟨_, htend⟩ ↦
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (Real.continuous_exp.continuousAt.tendsto.comp (htend.const_mul t)))
      have h_rhs_lim : Tendsto (fun n ↦
          ENNReal.ofReal (Real.exp (∫ x in A n, (Real.exp (t * x) - 1) ∂Q))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (∫ x, (Real.exp (t * x) - 1) ∂Q)))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_exp.continuousAt.tendsto.comp ?_)
        have hint_t := integrable_exp_mul_sub_one_of_lt hQ hint ht
        have hAm (n : ℕ) : MeasurableSet (A n) := measurableSet_Ici
        simp_rw [← integral_indicator (hAm _)]
        refine tendsto_integral_of_dominated_convergence (fun x ↦ |Real.exp (t * x) - 1|)
          (fun _ ↦ hint_t.aestronglyMeasurable.indicator measurableSet_Ici) hint_t.abs
          (fun n ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _) ?_
        have hae : ∀ᵐ x ∂Q, 0 < x := by
          rw [ae_iff, show {a : ℝ | ¬ (0 < a)} = Set.Iic 0 by ext x; simp]
          exact hQ.1.2
        filter_upwards [hae] with x (hx : 0 < x)
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hmem : x ∈ A n := by
          dsimp only [A, Set.mem_Ici]
          have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          have hleN : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
          exact hN.le.trans' (by simpa [one_div] using inv_anti₀ hposN hleN)
        exact (Set.indicator_of_mem hmem (fun y ↦ Real.exp (t * y) - 1)).symm
      have heq_n (n : ℕ) :
          ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Xn n ω)) ∂P =
            ENNReal.ofReal (Real.exp (∫ x in A n, (Real.exp (t * x) - 1) ∂Q)) := by
        have hint_exp_Xn : Integrable (fun ω ↦ Real.exp (t * Xn n ω)) P := by
          have hmap_n : Integrable (fun ω ↦ Real.exp (t * Xn n ω)) P ↔
              Integrable (fun x : ℝ ↦ Real.exp (t * x)) (P.map (Xn n)) :=
            (integrable_map_measure hcont_exp.aestronglyMeasurable (hXn_meas n).aemeasurable).symm
          rw [hmap_n, hXn_law n]
          by_cases h0 : Qn n Set.univ = 0
          · rw [Measure.measure_univ_eq_zero.mp h0, compoundPoissonSemigroup_zero_measure]
            exact integrable_dirac' (by fun_prop) (by simp)
          · rw [compoundPoissonSemigroup_def, mul_one]
            refine integrable_exp_mul_compoundPoissonMeasure _ (f := AddMonoidHom.id ℝ)
              measurable_id ?_
            rw [ProbabilityTheory.cond, Measure.restrict_univ]
            exact (hint_Qn n).smul_measure (ENNReal.inv_ne_top.mpr h0)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_exp_Xn
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), hmgf_Xn n]
      exact tendsto_nhds_unique (hm_lim.congr fun n ↦ heq_n n) h_rhs_lim
    have hint_P : Integrable (fun ω ↦ Real.exp (t * prmSubordinator Q 1 ω)) P :=
      ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul hm)).aestronglyMeasurable, by
        rw [HasFiniteIntegral]
        refine (lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le).trans_lt ?_
        rw [hMCT]; exact ENNReal.ofReal_lt_top⟩
    have hmem : t ∈ integrableExpSet id
        (pureJumpLevyMeasure 0 Q (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2) := by
      rw [hmap, integrableExpSet, Set.mem_ofPred_eq,
        integrable_map_measure hcont_exp.aestronglyMeasurable hm.aemeasurable]
      exact hint_P
    refine ⟨hmem, ?_⟩
    rw [hmap, mgf, integral_map hm.aemeasurable hcont_exp.aestronglyMeasurable]
    simp only [id_eq]
    refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (Real.exp_pos _).le).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_P (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      hMCT]

private lemma pureJumpLevyMeasure_eq_map_add_const (γ₀ : ℝ) {ν : Measure ℝ}
    (hν : IsFiniteVariationLevyMeasure ν) :
    pureJumpLevyMeasure γ₀ ν hν = (pureJumpLevyMeasure 0 ν hν).map (· + γ₀) := by
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_map_add_const, charFun_pureJumpLevyMeasure, charFun_pureJumpLevyMeasure,
    pureJumpCharFun_def, pureJumpCharFun_def, pureJumpCharExp_def, pureJumpCharExp_def,
    ← Complex.exp_add]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, mul_zero, zero_mul, zero_add,
    RCLike.inner_apply, conj_trivial]
  congr 1; push_cast; ring

/-- Exponential-integrability domain inclusion for a pure-jump subordinator with exponential moment:
every `t < r` belongs to `integrableExpSet id (pureJumpLevyMeasure γ₀ Q hfv)`. -/
theorem mem_integrableExpSet_pureJumpLevyMeasure (γ₀ : ℝ) {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {r t : ℝ}
    (hint : Integrable (fun x : ℝ ↦ Real.exp (r * x) - 1) Q) (ht : t < r) :
    t ∈ integrableExpSet id (pureJumpLevyMeasure γ₀ Q
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2) := by
  have hcont_exp : Continuous fun x : ℝ ↦ Real.exp (t * id x) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hshift_meas : Measurable fun x : ℝ ↦ x + γ₀ := measurable_id.add_const γ₀
  rw [pureJumpLevyMeasure_eq_map_add_const γ₀, integrableExpSet, Set.mem_ofPred_eq,
    integrable_map_measure hcont_exp.aestronglyMeasurable hshift_meas.aemeasurable]
  simpa only [Function.comp_def, id_eq, mul_add, Real.exp_add] using
    ((mgf_id_pureJumpLevyMeasure_zero hQ hint ht).1).mul_const (Real.exp (t * γ₀))

/-- For a pure-jump subordinator with a positive exponential moment, `0` lies in the interior of
`integrableExpSet id (pureJumpLevyMeasure γ₀ Q hfv)`. -/
theorem zero_mem_interior_integrableExpSet_pureJumpLevyMeasure (γ₀ : ℝ) {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ Real.exp (r * x) - 1) Q) :
    (0 : ℝ) ∈ interior (integrableExpSet id (pureJumpLevyMeasure γ₀ Q
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2)) :=
  interior_maximal (fun _ ht ↦ mem_integrableExpSet_pureJumpLevyMeasure γ₀ hQ hint ht)
    isOpen_Iio hr

/-- Moment-generating function of `pureJumpLevyMeasure γ₀ Q hfv` on `(-∞, r)` when `Q` has an
exponential moment at `r`. -/
theorem mgf_id_pureJumpLevyMeasure (γ₀ : ℝ) {Q : Measure ℝ} (hQ : IsSubordinatorLevyMeasure Q)
    {r t : ℝ} (hint : Integrable (fun x : ℝ ↦ Real.exp (r * x) - 1) Q)
    (ht : t < r) :
    mgf id (pureJumpLevyMeasure γ₀ Q (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2) t =
      Real.exp (γ₀ * t + ∫ x, (Real.exp (t * x) - 1) ∂Q) := by
  have hcont_exp : Continuous fun x : ℝ ↦ Real.exp (t * id x) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hshift_meas : Measurable fun x : ℝ ↦ x + γ₀ := measurable_id.add_const γ₀
  rw [pureJumpLevyMeasure_eq_map_add_const γ₀, mgf,
    integral_map hshift_meas.aemeasurable hcont_exp.aestronglyMeasurable]
  have hmul : (fun x : ℝ ↦ Real.exp (t * id (x + γ₀))) =
      fun x : ℝ ↦ Real.exp (t * γ₀) * Real.exp (t * x) := by
    ext x; simp only [id_eq, mul_add, Real.exp_add, mul_comm]
  have h0 := (mgf_id_pureJumpLevyMeasure_zero hQ hint ht).2
  simp only [mgf, id_eq] at h0
  rw [hmul, integral_const_mul, h0, ← Real.exp_add]
  exact congrArg Real.exp (by ring)

/-- Cumulant-generating function of `pureJumpLevyMeasure γ₀ Q hfv` on `(-∞, r)` when `Q` has an
exponential moment at `r` (Cont & Tankov Proposition 3.13). -/
theorem cgf_id_pureJumpLevyMeasure (γ₀ : ℝ) {Q : Measure ℝ} (hQ : IsSubordinatorLevyMeasure Q)
    {r t : ℝ} (hint : Integrable (fun x : ℝ ↦ Real.exp (r * x) - 1) Q)
    (ht : t < r) :
    cgf id (pureJumpLevyMeasure γ₀ Q (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2) t =
      γ₀ * t + ∫ x, (Real.exp (t * x) - 1) ∂Q := by
  rw [cgf, mgf_id_pureJumpLevyMeasure γ₀ hQ hint ht, Real.log_exp]

/-- Polynomial-exponential integrability for a subordinator Lévy measure with exponential moment at
`r > 0`: for every `k ≥ 1` and `s ≤ r / 2`, `x ^ k * exp (s * x)` is `Q`-integrable. -/
theorem integrable_pow_mul_exp_of_subordinator {Q : Measure ℝ} (hQ : IsSubordinatorLevyMeasure Q)
    {r s : ℝ} (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ Real.exp (r * x) - 1) Q)
    (hs : s ≤ r / 2) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (s * x)) Q := by
  have hQ_ic : Q (Set.Iic 0) = 0 := hQ.1.2
  have h_small : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (s * x)) (Set.Ioo 0 1) Q := by
    have hmin : IntegrableOn (fun x : ℝ ↦ min (1 : ℝ) x * Real.exp (max s 0)) (Set.Ioo 0 1) Q :=
      ((hQ.integrableOn_min_one).mono_set Set.Ioo_subset_Ioi_self).mul_const _
    refine hmin.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.1.le _) (Real.exp_nonneg _)),
      min_eq_right hx.2.le]
    have hpow1 : x ^ k ≤ x := by simpa using pow_le_pow_of_le_one hx.1.le hx.2.le hk
    exact mul_le_mul hpow1
      (Real.exp_le_exp.mpr (by nlinarith [le_max_left s 0, le_max_right s 0, hx.1, hx.2]))
      (Real.exp_nonneg _) (le_trans (pow_nonneg hx.1.le _) hpow1)
  have h_large : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (s * x)) (Set.Ici 1) Q := by
    have hQ1 : Q (Set.Ici 1) < ∞ :=
      (measure_mono (show Set.Ici (1 : ℝ) ⊆ {x : ℝ | (1 : ℝ) ≤ ‖x‖} from fun x hx ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx)] using hx)).trans_lt
        (hQ.1.1.measure_norm_ge_lt_top one_pos)
    have h_exp_r : IntegrableOn (fun x : ℝ ↦ Real.exp (r * x)) (Set.Ici 1) Q := by
      have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici 1) Q :=
        integrableOn_const (hs := hQ1.ne)
      exact ((hint.integrableOn).add hconst).congr_fun (fun _ _ ↦ sub_add_cancel _ _)
        measurableSet_Ici
    let C : ℝ := (k ! : ℝ) / (r / 2) ^ k
    refine (h_exp_r.const_mul C).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    have hpow_le : (r / 2 * x) ^ k / (k ! : ℝ) ≤ Real.exp (r / 2 * x) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ r / 2 * x) (k + 1)
      exact (Finset.single_le_sum (fun i _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum
    have hxk : x ^ k ≤ C * Real.exp (r / 2 * x) := by
      have hk_pos : (0 : ℝ) < k ! := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hr2_pos : (0 : ℝ) < (r / 2) ^ k := pow_pos (half_pos hr) k
      have h1 : (r / 2) ^ k * x ^ k ≤ (k ! : ℝ) * Real.exp (r / 2 * x) := by
        rw [← mul_pow, mul_comm (k ! : ℝ)]
        exact (div_le_iff₀ hk_pos).mp hpow_le
      calc x ^ k = ((r / 2) ^ k * x ^ k) / (r / 2) ^ k := by field_simp [hr2_pos.ne']
        _ ≤ ((k ! : ℝ) * Real.exp (r / 2 * x)) / (r / 2) ^ k :=
            div_le_div_of_nonneg_right h1 hr2_pos.le
        _ = C * Real.exp (r / 2 * x) := by dsimp [C]; ring
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx0 _) (Real.exp_nonneg _))]
    calc x ^ k * Real.exp (s * x)
        ≤ (C * Real.exp (r / 2 * x)) * Real.exp ((r / 2) * x) :=
          mul_le_mul hxk (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs hx0))
            (Real.exp_nonneg _) (by dsimp [C]; positivity)
      _ = C * Real.exp (r * x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hQ_union : (Set.univ : Set ℝ) = Set.Iic 0 ∪ (Set.Ioo 0 1 ∪ Set.Ici 1) := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ici, true_iff]
    by_cases h0 : x ≤ 0
    · exact Or.inl h0
    · exact if h1 : x < 1 then Or.inr (Or.inl ⟨not_le.mp h0, h1⟩)
        else Or.inr (Or.inr (not_lt.mp h1))
  rw [← integrableOn_univ, hQ_union]
  refine IntegrableOn.union ?_ (h_small.union h_large)
  rw [IntegrableOn, Measure.restrict_eq_zero.mpr hQ_ic]
  exact integrable_zero_measure

private lemma hasDerivAt_integral_exp_sub_one {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ Real.exp (r * x) - 1) Q)
    {t : ℝ} (ht : t ∈ Set.Ioo (-r / 2) (r / 2)) :
    HasDerivAt (fun s : ℝ ↦ ∫ x, (Real.exp (s * x) - 1) ∂Q)
      (∫ x, x * Real.exp (t * x) ∂Q) t := by
  have hae : ∀ᵐ x ∂Q, 0 < x := by
    rw [ae_iff, show {a : ℝ | ¬ (0 < a)} = Set.Iic 0 by ext x; simp]
    exact hQ.1.2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Q)
    (F := fun s x ↦ Real.exp (s * x) - 1) (F' := fun s x ↦ x * Real.exp (s * x))
    (bound := fun x ↦ x * Real.exp ((r / 2) * x))
    (isOpen_Ioo.mem_nhds ht) (.of_forall fun _ ↦ (by fun_prop))
    (integrable_exp_mul_sub_one_of_lt hQ hint (by linarith [ht.2])) (by fun_prop)
    (by
      filter_upwards [hae] with x (hx : 0 < x) s hs
      rw [Real.norm_of_nonneg (mul_nonneg hx.le (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.2])) hx.le)
    (by simpa using integrable_pow_mul_exp_of_subordinator hQ hr hint le_rfl (k := 1) le_rfl)
    (ae_of_all _ fun x s _ ↦ by
      have h1 := (((hasDerivAt_id s).mul_const x).exp).fun_sub (hasDerivAt_const s (1 : ℝ))
      simpa [mul_comm, sub_zero] using h1)).2

private lemma iteratedDeriv_integral_exp_sub_one {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ Real.exp (r * x) - 1) Q) :
    ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Ioo (-r / 2) (r / 2) →
      iteratedDeriv (k + 1) (fun s : ℝ ↦ ∫ x, (Real.exp (s * x) - 1) ∂Q) t =
        ∫ x, x ^ (k + 1) * Real.exp (t * x) ∂Q := by
  intro k
  induction k with
  | zero =>
    intro t ht
    simpa [iteratedDeriv_one] using (hasDerivAt_integral_exp_sub_one hQ hr hint ht).deriv
  | succ k ih =>
    intro t ht
    have hev : iteratedDeriv (k + 1) (fun s : ℝ ↦ ∫ x, (Real.exp (s * x) - 1) ∂Q) =ᶠ[𝓝 t]
        fun s ↦ ∫ x, x ^ (k + 1) * Real.exp (s * x) ∂Q := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using ih hs
    have hball : Set.Ioo (-r / 2) (r / 2) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hae : ∀ᵐ x ∂Q, 0 < x := by
      rw [ae_iff, show {a : ℝ | ¬ (0 < a)} = Set.Iic 0 by ext x; simp]
      exact hQ.1.2
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Q)
      (F := fun s x ↦ x ^ (k + 1) * Real.exp (s * x))
      (F' := fun s x ↦ x ^ (k + 2) * Real.exp (s * x))
      (bound := fun x ↦ x ^ (k + 2) * Real.exp ((r / 2) * x))
      hball (.of_forall fun _ ↦ (by fun_prop))
      (integrable_pow_mul_exp_of_subordinator hQ hr hint (by linarith [ht.2]) (Nat.le_add_left 1 k))
      (by fun_prop)
      (by
        filter_upwards [hae] with x (hx : 0 < x) s hs
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le _) (Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.2]))
          (pow_nonneg hx.le _))
      (integrable_pow_mul_exp_of_subordinator hQ hr hint le_rfl (Nat.le_add_left 1 (k + 1)))
      (ae_of_all _ fun x s _ ↦ by
        have h1 := (((hasDerivAt_id s).mul_const x).exp).const_mul (x ^ (k + 1))
        simpa [id_eq, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h1)
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.2.deriv]

/-- First cumulant of a pure-jump subordinator with drift `γ₀` and Lévy measure `Q` having a
positive exponential moment (Cont & Tankov Proposition 3.13):
`cumulant id 1 (pureJumpLevyMeasure γ₀ Q hfv) = γ₀ + ∫ x, x ∂Q`. -/
theorem cumulant_id_pureJumpLevyMeasure_one (γ₀ : ℝ) {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ Real.exp (r * x) - 1) Q) :
    cumulant id 1 (pureJumpLevyMeasure γ₀ Q
        (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2) =
      γ₀ + ∫ x, x ∂Q := by
  have hev : cgf id (pureJumpLevyMeasure γ₀ Q
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2) =ᶠ[𝓝 0]
      fun t ↦ γ₀ * t + ∫ x, (Real.exp (t * x) - 1) ∂Q := by
    filter_upwards [isOpen_Iio.mem_nhds hr] with t ht
    exact cgf_id_pureJumpLevyMeasure γ₀ hQ hint ht
  have ht0 : (0 : ℝ) ∈ Set.Ioo (-r / 2) (r / 2) := ⟨by linarith, by linarith⟩
  have hd0 := hasDerivAt_integral_exp_sub_one hQ hr hint ht0
  simp only [zero_mul, Real.exp_zero, mul_one] at hd0
  have hcomb : HasDerivAt (fun t : ℝ ↦ γ₀ * t + ∫ x, (Real.exp (t * x) - 1) ∂Q)
      (γ₀ + ∫ x, x ∂Q) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul γ₀).fun_add hd0)
  rw [cumulant_def, hev.iteratedDeriv_eq 1, iteratedDeriv_one, hcomb.deriv]

/-- Higher cumulants (`k ≥ 2`) of a pure-jump subordinator with drift `γ₀` and Lévy measure `Q`
having a positive exponential moment (Cont & Tankov Proposition 3.13):
`cumulant id k (pureJumpLevyMeasure γ₀ Q hfv) = ∫ x, x ^ k ∂Q`. -/
theorem cumulant_id_pureJumpLevyMeasure (γ₀ : ℝ) {Q : Measure ℝ} (hQ : IsSubordinatorLevyMeasure Q)
    {r : ℝ} (hr : 0 < r) (hint : Integrable (fun x : ℝ ↦ Real.exp (r * x) - 1) Q)
    {k : ℕ} (hk : 2 ≤ k) :
    cumulant id k (pureJumpLevyMeasure γ₀ Q
        (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2) =
      ∫ x, x ^ k ∂Q := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hev : cgf id (pureJumpLevyMeasure γ₀ Q
      (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2) =ᶠ[𝓝 0]
      fun t ↦ γ₀ * t + ∫ x, (Real.exp (t * x) - 1) ∂Q := by
    filter_upwards [isOpen_Iio.mem_nhds hr] with t ht
    exact cgf_id_pureJumpLevyMeasure γ₀ hQ hint ht
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r / 2) (r / 2) := ⟨by linarith, by linarith⟩
  have h1 : deriv (fun t : ℝ ↦ γ₀ * t + ∫ x, (Real.exp (t * x) - 1) ∂Q) =ᶠ[𝓝 0]
      fun t ↦ γ₀ + deriv (fun s : ℝ ↦ ∫ x, (Real.exp (s * x) - 1) ∂Q) t := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with t ht
    have hdt := hasDerivAt_integral_exp_sub_one hQ hr hint ht
    have hcomb := (((hasDerivAt_id t).const_mul γ₀).fun_add hdt)
    simpa [hdt.deriv] using hcomb.deriv
  have hd := iteratedDeriv_integral_exp_sub_one hQ hr hint (m + 1) h0_mem
  simp only [zero_mul, Real.exp_zero, mul_one] at hd
  rw [cumulant_def, hev.iteratedDeriv_eq (m + 2), iteratedDeriv_succ', h1.iteratedDeriv_eq (m + 1),
    iteratedDeriv_succ', deriv_const_add', ← iteratedDeriv_succ', ← iteratedDeriv_succ', hd]

/-- For a zero-drift pure-jump subordinator with a positive exponential moment, EVERY cumulant of
order `k ≥ 1` equals the `k`-th Lévy moment `∫ x, x ^ k ∂Q`. -/
theorem cumulant_id_pureJumpLevyMeasure_zero_drift {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x : ℝ ↦ Real.exp (r * x) - 1) Q) {k : ℕ} (hk : 1 ≤ k) :
    cumulant id k (pureJumpLevyMeasure 0 Q
        (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2) =
      ∫ x, x ^ k ∂Q := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa using cumulant_id_pureJumpLevyMeasure_one 0 hQ hr hint
  · exact cumulant_id_pureJumpLevyMeasure 0 hQ hr hint hk2

end SubordinatorCumulants

/-! ### Convolution and shift cumulants -/

section ConvolutionCumulants

/-- Convolution of two measures with `0 ∈ interior (integrableExpSet id ·)` preserves the interior
exponential-integrability domain at `0`. -/
theorem zero_mem_interior_integrableExpSet_conv {μ ν : Measure ℝ}
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ))
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν)) :
    (0 : ℝ) ∈ interior (integrableExpSet id (μ ∗ ν)) := by
  refine interior_maximal (fun t ht ↦ ?_) (isOpen_interior.inter isOpen_interior) ⟨hμ, hν⟩
  obtain ⟨htμ, htν⟩ := ht
  have hcont_exp : Continuous fun x : ℝ ↦ Real.exp (t * id x) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hadd_meas : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := measurable_fst.add measurable_snd
  rw [integrableExpSet, Set.mem_ofPred_eq, Measure.conv,
    integrable_map_measure hcont_exp.aestronglyMeasurable hadd_meas.aemeasurable]
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ := interior_subset htμ
  have h2 : Integrable (fun y : ℝ ↦ Real.exp (t * y)) ν := interior_subset htν
  simpa only [Function.comp_def, id_eq, mul_add, Real.exp_add] using h1.mul_prod h2

/-- Additivity of `cumulant id k` under convolution of probability measures. -/
theorem cumulant_id_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ))
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν)) (k : ℕ) :
    cumulant id k (μ ∗ ν) = cumulant id k μ + cumulant id k ν := by
  have hev : cgf id (μ ∗ ν) =ᶠ[𝓝 0] fun t ↦ cgf id μ t + cgf id ν t := by
    filter_upwards [isOpen_interior.mem_nhds hμ, isOpen_interior.mem_nhds hν] with t htμ htν
    rw [cgf, TauCeti.mgf_id_conv, Pi.mul_apply,
      Real.log_mul (mgf_pos (interior_subset htμ)).ne' (mgf_pos (interior_subset htν)).ne',
      cgf, cgf]
  rw [cumulant_def, cumulant_def, cumulant_def, hev.iteratedDeriv_eq k,
    iteratedDeriv_fun_add (contDiffAt_cgf_of_mem_interior hμ) (contDiffAt_cgf_of_mem_interior hν)]

/-- First cumulant of a shifted measure `Measure.dirac c ∗ ν`. -/
theorem cumulant_id_dirac_conv_one (c : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν)) :
    cumulant id 1 (Measure.dirac c ∗ ν) = c + cumulant id 1 ν := by
  have hc : (0 : ℝ) ∈ interior (integrableExpSet id (Measure.dirac c)) := by
    have huniv : integrableExpSet id (Measure.dirac c) = Set.univ := by
      ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact integrable_dirac' (by fun_prop) (by simp)
    simp [huniv]
  rw [cumulant_id_conv hc hν 1]
  congr 1
  have hcgf : cgf id (Measure.dirac c) = fun t ↦ c * t := by
    ext t; rw [cgf, mgf]; simp [mul_comm]
  rw [cumulant_def, hcgf, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
  simp

/-- Higher cumulants (`k ≥ 2`) of a shifted measure `Measure.dirac c ∗ ν` are shift-invariant. -/
theorem cumulant_id_dirac_conv_of_two_le (c : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν)) {k : ℕ} (hk : 2 ≤ k) :
    cumulant id k (Measure.dirac c ∗ ν) = cumulant id k ν := by
  have hc : (0 : ℝ) ∈ interior (integrableExpSet id (Measure.dirac c)) := by
    have huniv : integrableExpSet id (Measure.dirac c) = Set.univ := by
      ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact integrable_dirac' (by fun_prop) (by simp)
    simp [huniv]
  rw [cumulant_id_conv hc hν k]
  have hk1 : k ≠ 1 := by omega
  have hcgf : cgf id (Measure.dirac c) = fun t ↦ c * t := by
    ext t; rw [cgf, mgf]; simp [mul_comm]
  rw [cumulant_def, hcgf, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero,
    ite_eq_right hk1, mul_zero, zero_add]

end ConvolutionCumulants

end ProbabilityTheory
