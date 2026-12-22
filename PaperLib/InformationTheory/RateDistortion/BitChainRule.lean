module

public import PaperLib.InformationTheory.RateDistortion.BitMeasures

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Projection
import TauCeti.Probability.ConditionalProbability

/-!
# Bit-Scaled Entropy and Mutual-Information Chain Rules

Radon–Nikodym slice projections and bit-scaled chain rules for base-$2$ entropy and mutual
information of finite-valued functions of arbitrary random variables, together with conditioning
monotonicity and independence invariance.

## Main declarations

- `InformationTheory.bitMutualInfoRV_add_bitCondEntropyRV_eq`
- `InformationTheory.bitMutualInfoRV_eq_bitCondMutualInfoRV_add`
- `InformationTheory.bitCondMutualInfoRV_add_bitEntropyRV_eq`
- `InformationTheory.bitCondEntropyRV_le_bitEntropyRV`
- `InformationTheory.bitCondMutualInfoRV_le_bitMutualInfoRV`
- `InformationTheory.bitMutualInfoRV_eq_bitCondMutualInfoRV_of_indepFun`

## References

* Jiakun Liu, H. Vincent Poor, Iickho Song, Wenyi Zhang, *A Rate-Distortion Analysis for
  Composite Sources Under Subsource-Dependent Fidelity Criteria*, arXiv:2405.11818 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Function MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section BitChainRules

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

private lemma log_two_pos_chain : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma slice_rnDeriv_le_one {P : Measure Ω} [IsProbabilityMeasure P] {Y_rv : Ω → Y}
    {Z_rv : Ω → Z} (hY : Measurable Y_rv) (z : Z) :
    ∀ᵐ y ∂(P.map Y_rv),
      (((P.restrict (Z_rv ⁻¹' {z})).map Y_rv).rnDeriv (P.map Y_rv) y).toReal ≤ 1 := by
  set ν := P.map Y_rv
  set ν_z := (P.restrict (Z_rv ⁻¹' {z})).map Y_rv
  have hle : ν_z ≤ ν := Measure.map_mono Measure.restrict_le_self hY
  filter_upwards [Measure.rnDeriv_le_one_of_le hle] with y hy
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hy)

private lemma slice_rnDeriv_zero_of_measure_zero {P : Measure Ω}
    {Y_rv : Ω → Y} {Z_rv : Ω → Z} {z : Z} (hz : P (Z_rv ⁻¹' {z}) = 0) :
    ∀ᵐ y ∂(P.map Y_rv),
      (((P.restrict (Z_rv ⁻¹' {z})).map Y_rv).rnDeriv (P.map Y_rv) y).toReal = 0 := by
  have h0 : (P.restrict (Z_rv ⁻¹' {z})).map Y_rv = 0 := by
    rw [Measure.restrict_eq_zero.mpr hz, Measure.map_zero]
  filter_upwards [Measure.rnDeriv_zero (P.map Y_rv)] with y hy
  simp [h0, hy]

private lemma integrable_slice_rnDeriv {P : Measure Ω} [IsProbabilityMeasure P]
    {Y_rv : Ω → Y} {Z_rv : Ω → Z} (hY : Measurable Y_rv) (z : Z) :
    Integrable (fun y ↦
      (((P.restrict (Z_rv ⁻¹' {z})).map Y_rv).rnDeriv (P.map Y_rv) y).toReal) (P.map Y_rv) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable ?_
  filter_upwards [slice_rnDeriv_le_one hY z] with y hy
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact hy

private lemma integral_slice_rnDeriv {P : Measure Ω} [IsProbabilityMeasure P]
    {Y_rv : Ω → Y} {Z_rv : Ω → Z} (hY : Measurable Y_rv) (z : Z) :
    (∫ y, (((P.restrict (Z_rv ⁻¹' {z})).map Y_rv).rnDeriv (P.map Y_rv) y).toReal ∂(P.map Y_rv)) =
      P.real (Z_rv ⁻¹' {z}) := by
  set ν := P.map Y_rv
  set ν_z := (P.restrict (Z_rv ⁻¹' {z})).map Y_rv
  have hle : ν_z ≤ ν := Measure.map_mono Measure.restrict_le_self hY
  have hac : ν_z ≪ ν := Measure.absolutelyContinuous_of_le hle
  have h_ae_lt : ∀ᵐ y ∂ν, ν_z.rnDeriv ν y < ∞ := Measure.rnDeriv_lt_top ν_z ν
  rw [integral_toReal (Measure.measurable_rnDeriv ν_z ν).aemeasurable h_ae_lt,
    Measure.lintegral_rnDeriv hac, Measure.real]
  congr 1
  rw [Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]

private lemma klDiv_slice_add_negMulLog {P : Measure Ω} [IsProbabilityMeasure P]
    {Y_rv : Ω → Y} {Z_rv : Ω → Z} (hY : Measurable Y_rv) (z : Z) :
    klDiv ((P.restrict (Z_rv ⁻¹' {z})).map Y_rv) (P (Z_rv ⁻¹' {z}) • (P.map Y_rv)) +
      (∫⁻ y, ENNReal.ofReal
        (Real.negMulLog (((P.restrict (Z_rv ⁻¹' {z})).map Y_rv).rnDeriv (P.map Y_rv) y).toReal)
        ∂(P.map Y_rv)) =
      ENNReal.ofReal (Real.negMulLog (P.real (Z_rv ⁻¹' {z}))) := by
  set ν := P.map Y_rv
  set ν_z := (P.restrict (Z_rv ⁻¹' {z})).map Y_rv
  set p_z := P (Z_rv ⁻¹' {z})
  rcases eq_or_ne p_z 0 with hp0 | hp_ne
  · have hνz0 : ν_z = 0 := by
      dsimp [ν_z]; rw [Measure.restrict_eq_zero.mpr hp0, Measure.map_zero]
    have hpr : P.real (Z_rv ⁻¹' {z}) = 0 := by
      rw [measureReal_def]; change p_z.toReal = 0; rw [hp0, ENNReal.toReal_zero]
    have hkl0 : klDiv ν_z (p_z • ν) = 0 := by
      rw [hνz0, hp0, zero_smul, klDiv_zero_left]
      simp
    rw [hkl0, zero_add, hpr, Real.negMulLog_zero, ENNReal.ofReal_zero]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [slice_rnDeriv_zero_of_measure_zero hp0] with y hy
    rw [hy, Real.negMulLog_zero, ENNReal.ofReal_zero]
  · have hp_top : p_z ≠ ∞ := measure_ne_top P _
    set cz : ℝ≥0 := p_z.toNNReal
    have hcz : (cz : ℝ≥0∞) = p_z := ENNReal.coe_toNNReal hp_top
    have hcz_ne : cz ≠ 0 := fun h0 ↦ hp_ne (by rw [← hcz, h0, ENNReal.coe_zero])
    have hsmul_eq : cz • ν = (cz : ℝ≥0∞) • ν := by
      ext A; rw [smul_apply]; rfl
    have hp_pos : 0 < p_z.toReal := ENNReal.toReal_pos hp_ne hp_top
    have hle : ν_z ≤ ν := Measure.map_mono Measure.restrict_le_self hY
    have hac_ν : ν_z ≪ ν := Measure.absolutelyContinuous_of_le hle
    have hac_smul : ν_z ≪ cz • ν :=
      hac_ν.trans (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
        rw [hsmul_eq, smul_apply, smul_eq_mul, mul_eq_zero] at hs
        exact hs.resolve_left (ENNReal.coe_ne_zero.mpr hcz_ne))
    have hrn_smul : ν_z.rnDeriv (cz • ν) =ᵐ[cz • ν] fun y ↦ p_z⁻¹ * ν_z.rnDeriv ν y := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
        (measurable_const.mul (Measure.measurable_rnDeriv _ _)) fun B hB _ ↦ ?_
      rw [Measure.setLIntegral_rnDeriv hac_smul, hsmul_eq, Measure.restrict_smul,
        lintegral_smul_measure, lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
        hcz, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hp_ne hp_top, one_mul,
        Measure.setLIntegral_rnDeriv hac_ν]
    have hrn_ν : ν_z.rnDeriv (cz • ν) =ᵐ[ν] fun y ↦ p_z⁻¹ * ν_z.rnDeriv ν y := by
      rw [Filter.EventuallyEq, ae_iff] at hrn_smul ⊢
      have h0 := hrn_smul
      rw [hsmul_eq, smul_apply, smul_eq_mul, mul_eq_zero] at h0
      exact h0.resolve_left (ENNReal.coe_ne_zero.mpr hcz_ne)
    have hkl : klDiv ν_z (p_z • ν) =
        ∫⁻ y, ENNReal.ofReal
          (p_z.toReal * klFun (p_z.toReal⁻¹ * (ν_z.rnDeriv ν y).toReal)) ∂ν := by
      rw [← hcz, ← hsmul_eq, klDiv_eq_lintegral_klFun_of_ac hac_smul,
        lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
        ← lintegral_const_mul' (cz : ℝ≥0∞) _ ENNReal.coe_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [hrn_ν] with y hy
      have hpz_coe : p_z.toReal = (cz : ℝ) := by rw [← hcz, ENNReal.coe_toReal]
      rw [hy, ENNReal.toReal_mul, ENNReal.toReal_inv, hpz_coe, ENNReal.coe_toReal,
        ENNReal.ofReal_mul (p := (cz : ℝ)) (NNReal.coe_nonneg cz), ENNReal.ofReal_coe_nnreal]
    set g : Y → ℝ := fun y ↦ -((ν_z.rnDeriv ν y).toReal) * Real.log p_z.toReal -
      (ν_z.rnDeriv ν y).toReal + p_z.toReal
    have hg_int : Integrable g ν := by
      have h1 := (integrable_slice_rnDeriv (P := P) (Z_rv := Z_rv) hY z).mul_const
        (-Real.log p_z.toReal)
      have h2 := h1.sub (integrable_slice_rnDeriv (P := P) (Z_rv := Z_rv) hY z)
      exact (h2.add (integrable_const p_z.toReal)).congr
        (Filter.EventuallyEq.of_eq (funext fun y ↦ by dsimp [g]; ring))
    have hae_eq : ∀ᵐ y ∂ν,
        ENNReal.ofReal (p_z.toReal * klFun (p_z.toReal⁻¹ * (ν_z.rnDeriv ν y).toReal)) +
          ENNReal.ofReal (Real.negMulLog (ν_z.rnDeriv ν y).toReal) =
          ENNReal.ofReal (g y) := by
      filter_upwards [slice_rnDeriv_le_one hY z] with y hy
      have hr0 : 0 ≤ (ν_z.rnDeriv ν y).toReal := ENNReal.toReal_nonneg
      have h1 : 0 ≤ p_z.toReal * klFun (p_z.toReal⁻¹ * (ν_z.rnDeriv ν y).toReal) :=
        mul_nonneg hp_pos.le (klFun_nonneg (mul_nonneg (inv_nonneg.mpr hp_pos.le) hr0))
      have h2 : 0 ≤ Real.negMulLog (ν_z.rnDeriv ν y).toReal := Real.negMulLog_nonneg hr0 hy
      rw [← ENNReal.ofReal_add h1 h2]
      congr 1
      dsimp [g]
      rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
      · have hr_zero : (ν_z.rnDeriv ν y).toReal = 0 := hr_eq.symm
        rw [hr_zero]; simp [klFun]
      · rw [klFun, Real.negMulLog, Real.log_mul (inv_ne_zero hp_pos.ne') hr_pos.ne',
          Real.log_inv]
        field_simp [hp_pos.ne']
        ring
    have hg_nn : 0 ≤ᵐ[ν] g := by
      filter_upwards [hae_eq, slice_rnDeriv_le_one hY z] with y hy hle_y
      have h1 : 0 ≤ p_z.toReal * klFun (p_z.toReal⁻¹ * (ν_z.rnDeriv ν y).toReal) :=
        mul_nonneg hp_pos.le (klFun_nonneg (mul_nonneg (inv_nonneg.mpr hp_pos.le)
          ENNReal.toReal_nonneg))
      have h2 : 0 ≤ Real.negMulLog (ν_z.rnDeriv ν y).toReal :=
        Real.negMulLog_nonneg ENNReal.toReal_nonneg hle_y
      by_contra hneg
      push Not at hneg
      change g y < 0 at hneg
      have h0 : ENNReal.ofReal (g y) = 0 := ENNReal.ofReal_of_nonpos hneg.le
      rw [h0, add_eq_zero] at hy
      have h20 : Real.negMulLog (ν_z.rnDeriv ν y).toReal = 0 := by
        have := congrArg ENNReal.toReal hy.2
        rwa [ENNReal.toReal_ofReal h2, ENNReal.toReal_zero] at this
      have h10 : p_z.toReal * klFun (p_z.toReal⁻¹ * (ν_z.rnDeriv ν y).toReal) = 0 := by
        have := congrArg ENNReal.toReal hy.1
        rwa [ENNReal.toReal_ofReal h1, ENNReal.toReal_zero] at this
      have hsum0 : p_z.toReal * klFun (p_z.toReal⁻¹ * (ν_z.rnDeriv ν y).toReal) +
          Real.negMulLog (ν_z.rnDeriv ν y).toReal = 0 := by linarith
      have heq_real : p_z.toReal * klFun (p_z.toReal⁻¹ * (ν_z.rnDeriv ν y).toReal) +
          Real.negMulLog (ν_z.rnDeriv ν y).toReal = g y := by
        dsimp [g]
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := ν_z.rnDeriv ν y)) with hr0 | hrp
        · have hr_zero : (ν_z.rnDeriv ν y).toReal = 0 := hr0.symm
          rw [hr_zero]; simp [klFun]
        · rw [klFun, Real.negMulLog, Real.log_mul (inv_ne_zero hp_pos.ne') hrp.ne', Real.log_inv]
          field_simp [hp_pos.ne']; ring
      linarith
    have hmeas_f : Measurable (fun y ↦
        ENNReal.ofReal (p_z.toReal * klFun (p_z.toReal⁻¹ * (ν_z.rnDeriv ν y).toReal))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_klFun.comp
        (measurable_const.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal)))
    rw [hkl, ← lintegral_add_left hmeas_f,
      lintegral_congr_ae hae_eq, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
    congr 1
    dsimp [g]
    have hint1 : Integrable (fun y ↦ -((ν_z.rnDeriv ν y).toReal) * Real.log p_z.toReal) ν :=
      ((integrable_slice_rnDeriv (P := P) (Z_rv := Z_rv) hY z).neg.mul_const
        (Real.log p_z.toReal)).congr
        (Filter.EventuallyEq.of_eq (funext fun y ↦ by simp only [Pi.neg_apply]; ring))
    have hint2 : Integrable (fun y ↦ (ν_z.rnDeriv ν y).toReal) ν :=
      integrable_slice_rnDeriv (P := P) (Z_rv := Z_rv) hY z
    have hint12 : Integrable (fun y ↦ -((ν_z.rnDeriv ν y).toReal) * Real.log p_z.toReal -
        (ν_z.rnDeriv ν y).toReal) ν := hint1.sub hint2
    rw [integral_add hint12 (integrable_const p_z.toReal),
      integral_sub hint1 hint2, integral_const, probReal_univ, one_smul]
    have hint1_eq : (∫ y, -((ν_z.rnDeriv ν y).toReal) * Real.log p_z.toReal ∂ν) =
        -(∫ y, (ν_z.rnDeriv ν y).toReal ∂ν) * Real.log p_z.toReal := by
      have : (fun y ↦ -((ν_z.rnDeriv ν y).toReal) * Real.log p_z.toReal) =
          (fun y ↦ ((ν_z.rnDeriv ν y).toReal) * (-Real.log p_z.toReal)) := by
        funext y; ring
      rw [this, integral_mul_const]
      ring
    rw [hint1_eq, integral_slice_rnDeriv (P := P) hY z]
    change -P.real (Z_rv ⁻¹' {z}) * Real.log p_z.toReal - P.real (Z_rv ⁻¹' {z}) + p_z.toReal =
      Real.negMulLog (P.real (Z_rv ⁻¹' {z}))
    rw [Real.negMulLog]
    change -P.real (Z_rv ⁻¹' {z}) * Real.log (P.real (Z_rv ⁻¹' {z})) - P.real (Z_rv ⁻¹' {z}) +
      P.real (Z_rv ⁻¹' {z}) = -P.real (Z_rv ⁻¹' {z}) * Real.log (P.real (Z_rv ⁻¹' {z}))
    ring

/-- **Bit-scaled entropy-mutual-information chain rule**:
$I_{P,\mathrm{bits}}(Z; Y) + H_{P,\mathrm{bits}}(Z \mid Y) = H_{P,\mathrm{bits}}(Z)$
for any finite-valued random variable $Z$ and arbitrary measurable random variable $Y$. -/
theorem bitMutualInfoRV_add_bitCondEntropyRV_eq [MeasurableSpace Z] [Fintype Z]
    [MeasurableSingletonClass Z]
    {Z_rv : Ω → Z} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : Measurable Z_rv) (hY : Measurable Y_rv) :
    bitMutualInfoRV Z_rv Y_rv P + bitCondEntropyRV Z_rv Y_rv P = bitEntropyRV Z_rv P := by
  classical
  rw [bitMutualInfoRV_def, bitMutualInfo_def, bitCondEntropyRV_def, bitEntropyRV_def,
    ← ENNReal.add_div, ENNReal.ofReal_div_of_pos log_two_pos_chain]
  congr 1
  set μ := P.map (fun ω ↦ (Z_rv ω, Y_rv ω))
  set π := (P.map Z_rv).prod (P.map Y_rv)
  have hfst : μ.fst = P.map Z_rv := Measure.fst_map_prodMk hZ hY
  have hsnd : μ.snd = P.map Y_rv := Measure.snd_map_prodMk hZ hY
  rw [mutualInfo_def, hfst, hsnd]
  let E : Z → Set (Z × Y) := fun z ↦ ({z} : Set Z) ×ˢ Set.univ
  have hE_meas : ∀ z, MeasurableSet (E z) := fun z ↦
    (measurableSet_singleton z).prod MeasurableSet.univ
  have hE_disj : Pairwise (Disjoint on E) := fun i j hij ↦
    Set.disjoint_left.mpr fun ⟨z, _⟩ hz hz' ↦
      Set.disjoint_left.mp (Set.disjoint_singleton.mpr hij) hz.1 hz'.1
  have hE_univ : (⋃ z, E z) = Set.univ := by ext ⟨z, y⟩; simp [E]
  rw [klDiv_eq_sum_restrict μ π hE_meas hE_disj hE_univ]
  have hslice_kl : ∀ z : Z,
      klDiv (μ.restrict (E z)) (π.restrict (E z)) =
        klDiv ((P.restrict (Z_rv ⁻¹' {z})).map Y_rv) (P (Z_rv ⁻¹' {z}) • (P.map Y_rv)) := by
    intro z
    let ι : Y → Z × Y := fun y ↦ (z, y)
    have hι : Measurable ι := measurable_const.prodMk measurable_id
    have h1 : (μ.restrict (E z)).map Prod.snd = (P.restrict (Z_rv ⁻¹' {z})).map Y_rv := by
      ext B hB
      rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB),
        Measure.map_apply (hZ.prodMk hY) ((measurable_snd hB).inter (hE_meas z)),
        Measure.map_apply hY hB, Measure.restrict_apply (hY hB)]
      congr 1; ext ω; simp [E, and_comm]
    have h2 : (π.restrict (E z)).map Prod.snd = P (Z_rv ⁻¹' {z}) • (P.map Y_rv) := by
      ext B hB
      rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB),
        smul_apply, smul_eq_mul]
      have hset : Prod.snd ⁻¹' B ∩ E z = ({z} : Set Z) ×ˢ B := by
        ext ⟨z', y'⟩; simp [E, and_comm]
      rw [hset]
      dsimp only [π]
      rw [Measure.prod_prod, Measure.map_apply hZ (measurableSet_singleton z)]
    have h3 : ((P.restrict (Z_rv ⁻¹' {z})).map Y_rv).map ι = μ.restrict (E z) := by
      ext A hA
      rw [Measure.map_apply hι hA, Measure.map_apply hY (hι hA),
        Measure.restrict_apply (hY (hι hA)), Measure.restrict_apply hA,
        Measure.map_apply (hZ.prodMk hY) (hA.inter (hE_meas z))]
      congr 1; ext ω
      simp only [ι, E, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_univ, and_true]
      by_cases h : Z_rv ω = z <;> simp [h]
    have h4 : (P (Z_rv ⁻¹' {z}) • (P.map Y_rv)).map ι = π.restrict (E z) := by
      ext A hA
      rw [Measure.map_apply hι hA, smul_apply, smul_eq_mul, Measure.restrict_apply hA]
      dsimp only [π]
      rw [Measure.prod_apply (hA.inter (hE_meas z))]
      symm
      rw [lintegral_fintype, Finset.sum_eq_single z]
      · have hpre_eq : ι ⁻¹' A = Prod.mk z ⁻¹' (A ∩ E z) := by
          ext y; simp [ι, E]
        rw [Measure.map_apply hZ (measurableSet_singleton z), hpre_eq]
        exact mul_comm _ _
      · intro z' _ hz'
        have hemp : Prod.mk z' ⁻¹' (A ∩ E z) = ∅ := by
          ext y; simp [E, hz']
        simp [hemp]
      · intro hz; exact False.elim (hz (Finset.mem_univ z))
    have : IsFiniteMeasure (P (Z_rv ⁻¹' {z}) • P.map Y_rv) := by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact measure_lt_top P _
    refine le_antisymm ?_ ?_
    · calc klDiv (μ.restrict (E z)) (π.restrict (E z))
          = klDiv (((P.restrict (Z_rv ⁻¹' {z})).map Y_rv).map ι)
              ((P (Z_rv ⁻¹' {z}) • (P.map Y_rv)).map ι) := by rw [h3, h4]
        _ ≤ klDiv ((P.restrict (Z_rv ⁻¹' {z})).map Y_rv) (P (Z_rv ⁻¹' {z}) • (P.map Y_rv)) :=
            klDiv_map_le _ _ hι
    · calc klDiv ((P.restrict (Z_rv ⁻¹' {z})).map Y_rv) (P (Z_rv ⁻¹' {z}) • (P.map Y_rv))
          = klDiv ((μ.restrict (E z)).map Prod.snd) ((π.restrict (E z)).map Prod.snd) := by
            rw [h1, h2]
        _ ≤ klDiv (μ.restrict (E z)) (π.restrict (E z)) :=
            klDiv_map_le _ _ measurable_snd
  simp_rw [hslice_kl]
  have hlint_sum : (∫⁻ y, ENNReal.ofReal
      (∑ z : Z, Real.negMulLog
        (((P.restrict (Z_rv ⁻¹' {z})).map Y_rv).rnDeriv (P.map Y_rv) y).toReal)
      ∂(P.map Y_rv)) =
      ∑ z : Z, ∫⁻ y, ENNReal.ofReal
        (Real.negMulLog (((P.restrict (Z_rv ⁻¹' {z})).map Y_rv).rnDeriv (P.map Y_rv) y).toReal)
        ∂(P.map Y_rv) := by
    have hae : ∀ z : Z, ∀ᵐ y ∂(P.map Y_rv),
        0 ≤ Real.negMulLog (((P.restrict (Z_rv ⁻¹' {z})).map Y_rv).rnDeriv (P.map Y_rv) y).toReal :=
      fun z ↦ by
        filter_upwards [slice_rnDeriv_le_one hY z] with y hy
        exact Real.negMulLog_nonneg ENNReal.toReal_nonneg hy
    rw [← ae_all_iff] at hae
    let F : Z → Y → ℝ≥0∞ := fun z y ↦ ENNReal.ofReal
      (Real.negMulLog (((P.restrict (Z_rv ⁻¹' {z})).map Y_rv).rnDeriv (P.map Y_rv) y).toReal)
    have hF_meas : ∀ z : Z, Measurable (F z) := fun z ↦
      ENNReal.measurable_ofReal.comp
        (Real.continuous_negMulLog.measurable.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal)
    have hsum_lint : ∀ (s : Finset Z),
        (∫⁻ y, ∑ z ∈ s, F z y ∂(P.map Y_rv)) = ∑ z ∈ s, ∫⁻ y, F z y ∂(P.map Y_rv) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert z s hz ih =>
        simp_rw [Finset.sum_insert hz]
        rw [lintegral_add_left (hF_meas z), ih]
    change (∫⁻ y, ENNReal.ofReal
      (∑ z : Z, Real.negMulLog
        (((P.restrict (Z_rv ⁻¹' {z})).map Y_rv).rnDeriv (P.map Y_rv) y).toReal)
      ∂(P.map Y_rv)) = ∑ z : Z, ∫⁻ y, F z y ∂(P.map Y_rv)
    rw [← hsum_lint Finset.univ]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with y hy
    exact ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hy z
  rw [hlint_sum, ← Finset.sum_add_distrib]
  simp_rw [klDiv_slice_add_negMulLog hY]
  have hprob_le : ∀ z : Z, (P (Z_rv ⁻¹' {z})).toReal ≤ 1 := fun z ↦
    ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using prob_le_one (μ := P) (s := Z_rv ⁻¹' {z}))
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def,
    ← ENNReal.ofReal_sum_of_nonneg fun z _ ↦
      Real.negMulLog_nonneg measureReal_nonneg (hprob_le z)]
  refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun z _ ↦ ?_)
  dsimp only [Measure.real]
  rw [Measure.map_apply hZ (measurableSet_singleton z)]

/-- **Bit-scaled mutual-information chain rule** for a deterministic function `Z = f ∘ X`:
$I_{P,\mathrm{bits}}(X; Y) = I_{P,\mathrm{bits}}(X; Y \mid f(X)) + I_{P,\mathrm{bits}}(f(X); Y)$. -/
theorem bitMutualInfoRV_eq_bitCondMutualInfoRV_add [MeasurableSpace Z] [Fintype Z]
    [MeasurableSingletonClass Z]
    {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X_rv) (hY : Measurable Y_rv) {f : X → Z} (hf : Measurable f) :
    bitMutualInfoRV X_rv Y_rv P =
      bitCondMutualInfoRV X_rv Y_rv (f ∘ X_rv) P + bitMutualInfoRV (f ∘ X_rv) Y_rv P := by
  classical
  rw [bitMutualInfoRV_def, bitMutualInfo_def, bitCondMutualInfoRV_def]
  simp_rw [bitMutualInfoRV_def, bitMutualInfo_def]
  have hsum_div :
      (∑ z : Z, P ((f ∘ X_rv) ⁻¹' {z}) * (mutualInfo ((P[|(f ∘ X_rv) ⁻¹' {z}]).map
        (fun ω ↦ (X_rv ω, Y_rv ω))) / ENNReal.ofReal (Real.log 2))) =
      (∑ z : Z, P ((f ∘ X_rv) ⁻¹' {z}) * mutualInfo ((P[|(f ∘ X_rv) ⁻¹' {z}]).map
        (fun ω ↦ (X_rv ω, Y_rv ω)))) / ENNReal.ofReal (Real.log 2) := by
    rw [ENNReal.sum_div]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [mul_div_assoc]
  rw [hsum_div, ← ENNReal.add_div, add_comm]
  congr 1
  set σ := P.map (fun ω ↦ (X_rv ω, Y_rv ω))
  set π := (P.map X_rv).prod (P.map Y_rv)
  have hσ_fst : σ.fst = P.map X_rv := Measure.fst_map_prodMk hX hY
  have hσ_snd : σ.snd = P.map Y_rv := Measure.snd_map_prodMk hX hY
  have hZ_fst : (P.map (fun ω ↦ ((f ∘ X_rv) ω, Y_rv ω))).fst = P.map (f ∘ X_rv) :=
    Measure.fst_map_prodMk (hf.comp hX) hY
  have hZ_snd : (P.map (fun ω ↦ ((f ∘ X_rv) ω, Y_rv ω))).snd = P.map Y_rv :=
    Measure.snd_map_prodMk (hf.comp hX) hY
  rw [mutualInfo_def, mutualInfo_def, hσ_fst, hσ_snd, hZ_fst, hZ_snd]
  let g : X × Y → Z × Y := Prod.map f id
  have hg : Measurable g := hf.prodMap measurable_id
  have hσg : σ.map g = P.map (fun ω ↦ ((f ∘ X_rv) ω, Y_rv ω)) := by
    rw [Measure.map_map hg (hX.prodMk hY)]; rfl
  have hπg : π.map g = (P.map (f ∘ X_rv)).prod (P.map Y_rv) := by
    dsimp only [g, π]
    rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id, Measure.map_map hf hX]
  rw [← hσg, ← hπg, TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw hg rfl]
  congr 1
  let E : Z → Set (X × Y) := fun z ↦ (f ⁻¹' {z}) ×ˢ Set.univ
  have hE_meas : ∀ z, MeasurableSet (E z) := fun z ↦
    (hf (measurableSet_singleton z)).prod MeasurableSet.univ
  have hE_disj : Pairwise (Disjoint on E) := fun i j hij ↦
    Set.disjoint_left.mpr fun ⟨x, _⟩ hx hx' ↦
      Set.disjoint_left.mp (Set.disjoint_singleton.mpr hij) hx.1 hx'.1
  have hE_univ : (⋃ z, E z) = Set.univ := by ext ⟨x, y⟩; simp [E]
  have : IsFiniteMeasure (π.fitLaw g (σ.map g)) := Measure.isFiniteMeasure_fitLaw hg
  rw [klDiv_eq_sum_restrict σ (π.fitLaw g (σ.map g)) hE_meas hE_disj hE_univ]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  set p_z := P ((f ∘ X_rv) ⁻¹' {z})
  rcases eq_or_ne p_z 0 with hp0 | hp_ne
  · have hσ0 : σ.restrict (E z) = 0 := by
      rw [Measure.restrict_eq_zero, Measure.map_apply (hX.prodMk hY) (hE_meas z)]
      have hpre : (fun ω ↦ (X_rv ω, Y_rv ω)) ⁻¹' E z = (f ∘ X_rv) ⁻¹' {z} := by
        ext ω; simp [E]
      rw [hpre]
      exact hp0
    have hπ0 : (π.fitLaw g (σ.map g)).restrict (E z) = 0 := by
      rw [Measure.restrict_eq_zero]
      refine Measure.fitLaw_absolutelyContinuous ?_
      have hπE : π (E z) = (P.map X_rv) (f ⁻¹' {z}) * (P.map Y_rv) Set.univ :=
        Measure.prod_prod _ _
      rw [hπE, Measure.map_apply hX (hf (measurableSet_singleton z))]
      change p_z * (P.map Y_rv) Set.univ = 0
      rw [hp0, zero_mul]
    rw [hσ0, hπ0, klDiv_zero_left, hp0, zero_mul]
    simp
  · have hp_top : p_z ≠ ∞ := measure_ne_top P _
    have : IsProbabilityMeasure (P[|(f ∘ X_rv) ⁻¹' {z}]) := cond_isProbabilityMeasure hp_ne
    set Pz := P[|(f ∘ X_rv) ⁻¹' {z}]
    have hPz_fst : (Pz.map (fun ω ↦ (X_rv ω, Y_rv ω))).fst = Pz.map X_rv :=
      Measure.fst_map_prodMk hX hY
    have hPz_snd : (Pz.map (fun ω ↦ (X_rv ω, Y_rv ω))).snd = Pz.map Y_rv :=
      Measure.snd_map_prodMk hX hY
    rw [mutualInfo_def, hPz_fst, hPz_snd]
    set σ_z := (P.restrict ((f ∘ X_rv) ⁻¹' {z})).map (fun ω ↦ (X_rv ω, Y_rv ω))
    set μ_X := (P.map X_rv).restrict (f ⁻¹' {z})
    set ν := P.map Y_rv
    set ν_z := (P.restrict ((f ∘ X_rv) ⁻¹' {z})).map Y_rv
    have hσ_eq : σ.restrict (E z) = σ_z := by
      ext A hA
      rw [Measure.restrict_apply hA, Measure.map_apply (hX.prodMk hY) (hA.inter (hE_meas z)),
        Measure.map_apply (hX.prodMk hY) hA, Measure.restrict_apply ((hX.prodMk hY) hA)]
      congr 1; ext ω; simp [E, and_comm]
    have hμg_ac : σ.map g ≪ π.map g := by
      rw [hσg, hπg]
      refine Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_
      rw [Measure.prod_apply hA, lintegral_fintype] at h0
      rw [Measure.map_apply ((hf.comp hX).prodMk hY) hA]
      have hpart : (((f ∘ X_rv) ⁻¹' Set.univ) ∩ ((fun ω ↦ ((f ∘ X_rv) ω, Y_rv ω)) ⁻¹' A)) =
          ⋃ z' : Z, (((f ∘ X_rv) ⁻¹' {z'}) ∩ ((fun ω ↦ ((f ∘ X_rv) ω, Y_rv ω)) ⁻¹' A)) := by
        rw [← Set.iUnion_inter, ← Set.preimage_iUnion,
          show (⋃ z' : Z, ({z'} : Set Z)) = Set.univ by ext z'; simp]
      rw [← Set.univ_inter (_ ⁻¹' A), ← Set.preimage_univ (f := f ∘ X_rv), hpart,
        measure_iUnion_null_iff]
      intro z'
      have hsum0 := Finset.sum_eq_zero_iff.mp h0 z' (Finset.mem_univ z')
      rw [mul_eq_zero] at hsum0
      rcases hsum0 with hslice0 | hz'0
      · rw [Measure.map_apply hY (measurable_prodMk_left hA)] at hslice0
        refine measure_mono_null (fun ω ⟨hω1, hω2⟩ ↦ ?_) hslice0
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff] at hω1
        change (f (X_rv ω), Y_rv ω) ∈ A at hω2
        rwa [hω1] at hω2
      · rw [Measure.map_apply (hf.comp hX) (measurableSet_singleton z')] at hz'0
        exact measure_mono_null Set.inter_subset_left hz'0
    have hrn_slice : (fun y ↦ (σ.map g).rnDeriv (π.map g) (z, y)) =ᵐ[ν]
        (fun y ↦ p_z⁻¹ * ν_z.rnDeriv ν y) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        ((Measure.measurable_rnDeriv _ _).comp (measurable_const.prodMk measurable_id))
        (measurable_const.mul (Measure.measurable_rnDeriv _ _)) fun B hB _ ↦ ?_
      have h_lhs : (∫⁻ p in ({z} : Set Z) ×ˢ B, (σ.map g).rnDeriv (π.map g) p ∂(π.map g)) =
          p_z * ∫⁻ y in B, (σ.map g).rnDeriv (π.map g) (z, y) ∂ν := by
        have hsb : MeasurableSet (({z} : Set Z) ×ˢ B) :=
          (measurableSet_singleton z).prod hB
        rw [hπg, ← lintegral_indicator hsb,
          lintegral_prod _ ((Measure.measurable_rnDeriv _ _).indicator hsb).aemeasurable,
          lintegral_fintype, Finset.sum_eq_single z]
        · rw [Measure.map_apply (hf.comp hX) (measurableSet_singleton z), mul_comm]
          congr 1
          rw [← lintegral_indicator hB]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ B <;> simp [hy]
        · intro z' _ hz'
          have h0 : ∀ y, (({z} : Set Z) ×ˢ B).indicator
              ((σ.map g).rnDeriv ((P.map (f ∘ X_rv)).prod ν)) (z', y) = 0 := fun y ↦
            Set.indicator_of_notMem (by simp [hz']) _
          rw [lintegral_congr h0, lintegral_zero, zero_mul]
        · intro hz; exact False.elim (hz (Finset.mem_univ z))
      have h_rhs : (σ.map g) (({z} : Set Z) ×ˢ B) = ν_z B := by
        rw [hσg, Measure.map_apply ((hf.comp hX).prodMk hY) ((measurableSet_singleton z).prod hB),
          Measure.map_apply hY hB, Measure.restrict_apply (hY hB)]
        congr 1; ext ω; simp [and_comm]
      have h_eq := Measure.setLIntegral_rnDeriv hμg_ac (s := ({z} : Set Z) ×ˢ B)
      rw [h_lhs, h_rhs, ← Measure.setLIntegral_rnDeriv
          (Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self hY))
          (s := B)] at h_eq
      change p_z * ∫⁻ y in B, (σ.map g).rnDeriv (π.map g) (z, y) ∂ν =
        ∫⁻ y in B, ν_z.rnDeriv ν y ∂ν at h_eq
      have h_cancel := congrArg (p_z⁻¹ * ·) h_eq
      rw [← mul_assoc, ENNReal.inv_mul_cancel hp_ne hp_top, one_mul,
        ← lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)] at h_cancel
      exact h_cancel
    have : IsFiniteMeasure μ_X := inferInstance
    have : IsFiniteMeasure ν_z := inferInstance
    have : IsFiniteMeasure ((π.fitLaw g (σ.map g)).restrict (E z)) := inferInstance
    have hfit_eq : (π.fitLaw g (σ.map g)).restrict (E z) = p_z⁻¹ • (μ_X.prod ν_z) := by
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      rw [Measure.restrict_apply (hA.prod hB), Measure.fitLaw_def,
        withDensity_apply _ ((hA.prod hB).inter (hE_meas z)),
        smul_apply, smul_eq_mul, Measure.prod_prod]
      have hinter : (A ×ˢ B) ∩ E z = (A ∩ f ⁻¹' {z}) ×ˢ B := by
        ext ⟨x, y⟩; simp [E]; tauto
      have hAz : MeasurableSet (A ∩ f ⁻¹' {z}) := hA.inter (hf (measurableSet_singleton z))
      have h_rn_meas : Measurable (fun p : X × Y ↦ (σ.map g).rnDeriv (π.map g) (g p)) :=
        (Measure.measurable_rnDeriv _ _).comp hg
      rw [hinter, ← lintegral_indicator (hAz.prod hB),
        lintegral_prod _ (h_rn_meas.indicator (hAz.prod hB)).aemeasurable]
      have hμX_eq : (P.map X_rv) (A ∩ f ⁻¹' {z}) = μ_X A := by
        rw [Measure.restrict_apply hA]
      have hinner : ∀ x,
          (∫⁻ y, ((A ∩ f ⁻¹' {z}) ×ˢ B).indicator
            (fun p : X × Y ↦ (σ.map g).rnDeriv (π.map g) (g p)) (x, y) ∂ν) =
          (A ∩ f ⁻¹' {z}).indicator (fun _ ↦ p_z⁻¹ * ν_z B) x := by
        intro x
        by_cases hx : x ∈ A ∩ f ⁻¹' {z}
        · rw [Set.indicator_of_mem hx]
          have hind_eq : (fun y ↦ ((A ∩ f ⁻¹' {z}) ×ˢ B).indicator
              (fun p : X × Y ↦ (σ.map g).rnDeriv (π.map g) (g p)) (x, y)) =
              B.indicator (fun y ↦ (σ.map g).rnDeriv (π.map g) (g (x, y))) := by
            funext y
            by_cases hy : y ∈ B <;> simp [hx, hy]
          rw [hind_eq, lintegral_indicator hB]
          have hfx : f x = z := hx.2
          have h_ae : (fun y ↦ (σ.map g).rnDeriv (π.map g) (g (x, y))) =ᵐ[ν.restrict B]
              (fun y ↦ p_z⁻¹ * ν_z.rnDeriv ν y) := by
            refine ae_restrict_of_ae ?_
            filter_upwards [hrn_slice] with y hy
            simpa [g, hfx] using hy
          rw [lintegral_congr_ae h_ae,
            lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
            Measure.setLIntegral_rnDeriv
              (Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self hY))
              (s := B)]
        · rw [Set.indicator_of_notMem hx]
          have hind0 : ∀ y, ((A ∩ f ⁻¹' {z}) ×ˢ B).indicator
              (fun p : X × Y ↦ (σ.map g).rnDeriv (π.map g) (g p)) (x, y) = 0 := fun y ↦
            Set.indicator_of_notMem (by simp [hx]) _
          rw [lintegral_congr hind0, lintegral_zero]
      rw [lintegral_congr hinner, lintegral_indicator hAz, lintegral_const,
        Measure.restrict_apply_univ, hμX_eq, mul_assoc, mul_comm (ν_z B)]
    have hEz_meas : MeasurableSet ((f ∘ X_rv) ⁻¹' {z}) :=
      (hf.comp hX) (measurableSet_singleton z)
    have hPz_map_XY : Pz.map (fun ω ↦ (X_rv ω, Y_rv ω)) = p_z⁻¹ • σ_z := by
      ext A hA
      dsimp only [Pz]
      rw [Measure.map_apply (hX.prodMk hY) hA, cond_apply hEz_meas,
        smul_apply, smul_eq_mul, Measure.map_apply (hX.prodMk hY) hA,
        Measure.restrict_apply ((hX.prodMk hY) hA), Set.inter_comm]
    have hPz_map_X : Pz.map X_rv = p_z⁻¹ • μ_X := by
      ext A hA
      dsimp only [Pz]
      rw [Measure.map_apply hX hA, cond_apply hEz_meas, smul_apply, smul_eq_mul,
        Measure.restrict_apply hA, Measure.map_apply hX (hA.inter (hf (measurableSet_singleton z))),
        Set.inter_comm]
      rfl
    have hPz_map_Y : Pz.map Y_rv = p_z⁻¹ • ν_z := by
      ext B hB
      dsimp only [Pz]
      rw [Measure.map_apply hY hB, cond_apply hEz_meas, smul_apply, smul_eq_mul,
        Measure.map_apply hY hB, Measure.restrict_apply (hY hB), Set.inter_comm]
    rw [hσ_eq, hfit_eq, hPz_map_XY, hPz_map_X, hPz_map_Y,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    set c : ℝ≥0 := p_z.toNNReal
    have hc_coe : (c : ℝ≥0∞) = p_z := ENNReal.coe_toNNReal hp_top
    have hc_ne : c ≠ 0 := fun h0 ↦ hp_ne (by rw [← hc_coe, h0, ENNReal.coe_zero])
    have h_smul_coe : ∀ (r : ℝ≥0) (m : Measure (X × Y)), (r : ℝ≥0∞) • m = r • m :=
      fun r m ↦ by ext A _; rw [smul_apply]; rfl
    have h_smul1 : p_z⁻¹ • σ_z = c⁻¹ • σ_z := by
      rw [← hc_coe, ← ENNReal.coe_inv hc_ne, h_smul_coe]
    have h_smul_prod1 : p_z⁻¹ • (μ_X.prod ν_z) = c⁻¹ • (μ_X.prod ν_z) := by
      rw [← hc_coe, ← ENNReal.coe_inv hc_ne, h_smul_coe]
    have h_smul2 : (p_z⁻¹ * p_z⁻¹) • (μ_X.prod ν_z) = c⁻¹ • (c⁻¹ • (μ_X.prod ν_z)) := by
      rw [← hc_coe, ← ENNReal.coe_inv hc_ne, ← ENNReal.coe_mul, h_smul_coe, mul_smul]
    have h_id1 : c • (c⁻¹ • σ_z) = σ_z := by
      rw [← mul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    have h_id2 : c • (c⁻¹ • (c⁻¹ • (μ_X.prod ν_z))) = c⁻¹ • (μ_X.prod ν_z) := by
      rw [← mul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    rw [h_smul1, h_smul_prod1, h_smul2]
    conv_lhs => rw [← h_id1, ← h_id2]
    rw [klDiv_smul_same, hc_coe]

/-- **Joint-observation bit-scaled chain rule**:
$I_{P,\mathrm{bits}}(X; (Y, f(X))) = I_{P,\mathrm{bits}}(X; Y) + H_{P,\mathrm{bits}}(f(X) \mid Y)
= I_{P,\mathrm{bits}}(X; Y \mid f(X)) + H_{P,\mathrm{bits}}(f(X))$. -/
theorem bitCondMutualInfoRV_add_bitEntropyRV_eq [MeasurableSpace Z] [Fintype Z]
    [MeasurableSingletonClass Z]
    {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X_rv) (hY : Measurable Y_rv) {f : X → Z} (hf : Measurable f) :
    bitMutualInfoRV X_rv (fun ω ↦ (Y_rv ω, f (X_rv ω))) P =
      bitCondMutualInfoRV X_rv Y_rv (f ∘ X_rv) P + bitEntropyRV (f ∘ X_rv) P ∧
    bitMutualInfoRV X_rv (fun ω ↦ (Y_rv ω, f (X_rv ω))) P =
      bitMutualInfoRV X_rv Y_rv P + bitCondEntropyRV (f ∘ X_rv) Y_rv P := by
  let YZ : Ω → Y × Z := fun ω ↦ (Y_rv ω, (f ∘ X_rv) ω)
  have hYZ : Measurable YZ := hY.prodMk (hf.comp hX)
  have hchain := bitMutualInfoRV_eq_bitCondMutualInfoRV_add (P := P) hX hYZ hf
  have hcond_eq : bitCondMutualInfoRV X_rv YZ (f ∘ X_rv) P =
      bitCondMutualInfoRV X_rv Y_rv (f ∘ X_rv) P := by
    rw [bitCondMutualInfoRV_def, bitCondMutualInfoRV_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rcases eq_or_ne (P ((f ∘ X_rv) ⁻¹' {z})) 0 with hz | hz
    · simp [hz]
    · have : IsProbabilityMeasure (P[|(f ∘ X_rv) ⁻¹' {z}]) := cond_isProbabilityMeasure hz
      congr 1
      refine le_antisymm ?_ ?_
      · have h_ae : (fun ω ↦ (Y_rv ω, z)) =ᵐ[P[|(f ∘ X_rv) ⁻¹' {z}]] YZ := by
          rw [Filter.EventuallyEq, ae_iff]
          have hsub : {ω | (Y_rv ω, z) ≠ YZ ω} ⊆ ((f ∘ X_rv) ⁻¹' {z})ᶜ := by
            intro ω hω hmem
            apply hω
            simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff] at hmem
            simp [YZ, hmem]
          refine measure_mono_null hsub ?_
          rw [cond_apply ((hf.comp hX) (measurableSet_singleton z))]
          simp
        have hmap_eq : (P[|(f ∘ X_rv) ⁻¹' {z}]).map (fun ω ↦ (X_rv ω, YZ ω)) =
            (P[|(f ∘ X_rv) ⁻¹' {z}]).map (fun ω ↦ (X_rv ω, (Y_rv ω, z))) := by
          refine Measure.map_congr ?_
          filter_upwards [h_ae] with ω hω
          simp [hω]
        have hle := bitMutualInfoRV_comp_le (P := P[|(f ∘ X_rv) ⁻¹' {z}])
          hX.aemeasurable hY.aemeasurable
          (measurable_id : Measurable (id : X → X))
          ((measurable_id : Measurable (id : Y → Y)).prodMk (measurable_const (a := z)))
        rw [bitMutualInfoRV_def, bitMutualInfoRV_def] at hle
        rw [bitMutualInfoRV_def, bitMutualInfoRV_def, hmap_eq]
        exact hle
      · exact bitMutualInfoRV_comp_le (P := P[|(f ∘ X_rv) ⁻¹' {z}])
          hX.aemeasurable hYZ.aemeasurable
          (measurable_id : Measurable (id : X → X))
          (measurable_fst : Measurable (Prod.fst : Y × Z → Y))
  have hZ_ent : bitMutualInfoRV (f ∘ X_rv) YZ P = bitEntropyRV (f ∘ X_rv) P := by
    have h0 : bitCondEntropyRV (f ∘ X_rv) YZ P = 0 := by
      have heq : (f ∘ X_rv) = Prod.snd ∘ YZ := rfl
      rw [heq]
      exact bitCondEntropyRV_comp_self measurable_snd hYZ
    have hadd := bitMutualInfoRV_add_bitCondEntropyRV_eq (P := P) (hf.comp hX) hYZ
    rwa [h0, add_zero] at hadd
  have hfirst : bitMutualInfoRV X_rv YZ P =
      bitCondMutualInfoRV X_rv Y_rv (f ∘ X_rv) P + bitEntropyRV (f ∘ X_rv) P := by
    rw [hchain, hcond_eq, hZ_ent]
  refine ⟨hfirst, ?_⟩
  change bitMutualInfoRV X_rv YZ P = _
  rw [hfirst, bitMutualInfoRV_eq_bitCondMutualInfoRV_add (P := P) hX hY hf, add_assoc,
    bitMutualInfoRV_add_bitCondEntropyRV_eq (P := P) (hf.comp hX) hY]

/-- Conditioning cannot increase base-$2$ entropy:
$H_{P,\mathrm{bits}}(Z \mid Y) \le H_{P,\mathrm{bits}}(Z)$. -/
theorem bitCondEntropyRV_le_bitEntropyRV [MeasurableSpace Z] [Fintype Z]
    [MeasurableSingletonClass Z]
    {Z_rv : Ω → Z} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : Measurable Z_rv) (hY : Measurable Y_rv) :
    bitCondEntropyRV Z_rv Y_rv P ≤ bitEntropyRV Z_rv P := by
  rw [← bitMutualInfoRV_add_bitCondEntropyRV_eq hZ hY]
  exact le_add_self

/-- Conditioning on a function `f(X)` cannot increase mutual information with `X`:
$I_{P,\mathrm{bits}}(X; Y \mid f(X)) \le I_{P,\mathrm{bits}}(X; Y)$. -/
theorem bitCondMutualInfoRV_le_bitMutualInfoRV [MeasurableSpace Z] [Fintype Z]
    [MeasurableSingletonClass Z]
    {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X_rv) (hY : Measurable Y_rv) {f : X → Z} (hf : Measurable f) :
    bitCondMutualInfoRV X_rv Y_rv (f ∘ X_rv) P ≤ bitMutualInfoRV X_rv Y_rv P := by
  rw [bitMutualInfoRV_eq_bitCondMutualInfoRV_add hX hY hf]
  exact le_self_add

/-- When `f(X)` and `Y` are independent,
$I_{P,\mathrm{bits}}(X; Y \mid f(X)) = I_{P,\mathrm{bits}}(X; Y)$. -/
theorem bitMutualInfoRV_eq_bitCondMutualInfoRV_of_indepFun [MeasurableSpace Z] [Fintype Z]
    [MeasurableSingletonClass Z]
    {X_rv : Ω → X} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X_rv) (hY : Measurable Y_rv) {f : X → Z} (hf : Measurable f)
    (hind : (f ∘ X_rv) ⟂ᵢ[P] Y_rv) :
    bitMutualInfoRV X_rv Y_rv P = bitCondMutualInfoRV X_rv Y_rv (f ∘ X_rv) P := by
  rw [bitMutualInfoRV_eq_bitCondMutualInfoRV_add hX hY hf,
    (bitMutualInfoRV_eq_zero_iff_indepFun (hf.comp hX).aemeasurable hY.aemeasurable).mpr hind,
    add_zero]

end BitChainRules

end InformationTheory

end
