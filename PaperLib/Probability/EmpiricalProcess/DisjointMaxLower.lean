module

public import PaperLib.Probability.EmpiricalProcess.PoissonTiltingLower

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Empirical-Process Lower Bounds for Disjointly Supported Functions

This module establishes an asymptotic almost-sure lower bound for the maximum of empirical
deviations over finite families of `P`-almost-disjointly supported bounded measurable functions,
together with a concrete joint non-vacuity witness under the uniform distribution on `[0, 1]`.

## Main declarations

- `ProbabilityTheory.ae_eventually_max_empirical_sub_mean_ge_of_disjoint`
- `ProbabilityTheory.exists_nontrivial_disjointMaxLower_witness`

## References

* Cheikh Tidiane Seck, Salha Mamane, *Strong uniform convergence rates of the linear wavelet
  estimator of a multivariate copula density*, arXiv:2303.05627 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Disjoint empirical-process lower bound -/

private noncomputable def signedIntegral {S : Type*} [MeasurableSpace S]
    (f : S → ℝ) (η : Measure S) : ℝ :=
  (∫⁻ s, ENNReal.ofReal (f s) ∂η).toReal - (∫⁻ s, ENNReal.ofReal (-f s) ∂η).toReal

private theorem measurable_signedIntegral {S : Type*} [MeasurableSpace S]
    {f : S → ℝ} (hf : Measurable f) : Measurable (signedIntegral f) :=
  Measurable.sub
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).ennreal_toReal
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf.neg)).ennreal_toReal

private theorem measurableSet_forall_lt {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {u : ι → α → ℝ} (hu : ∀ i, Measurable (u i)) (c : ι → ℝ) :
    MeasurableSet {x : α | ∀ i, u i x < c i} := by
  rw [show {x : α | ∀ i, u i x < c i} = ⋂ i, {x : α | u i x < c i} by ext x; simp]
  exact MeasurableSet.iInter fun i => measurableSet_lt (hu i) measurable_const

private theorem lintegral_sum_dirac_restrict {S : Type*} [MeasurableSpace S]
    (y : ℕ → S) (A : Set S) (hA : MeasurableSet A) (u : S → ℝ≥0∞) (hu : Measurable u)
    (m : ℕ) :
    ∫⁻ s, u s ∂((∑ l ∈ Finset.range m, Measure.dirac (y l)).restrict A) =
      ∑ l ∈ Finset.range m, A.indicator u (y l) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Measure.restrict_add, lintegral_add_measure, ih,
      Finset.sum_range_succ, ← lintegral_indicator hA, lintegral_dirac' _ (hu.indicator hA)]

private theorem signedIntegral_sum_dirac_restrict {S : Type*} [MeasurableSpace S]
    (y : ℕ → S) (A : Set S) (hA : MeasurableSet A) (f : S → ℝ) (hf : Measurable f)
    (m : ℕ) :
    signedIntegral f ((∑ l ∈ Finset.range m, Measure.dirac (y l)).restrict A) =
      ∑ l ∈ Finset.range m, A.indicator f (y l) := by
  have hpos := lintegral_sum_dirac_restrict y A hA (fun s => ENNReal.ofReal (f s))
    (ENNReal.measurable_ofReal.comp hf) m
  have hneg := lintegral_sum_dirac_restrict y A hA (fun s => ENNReal.ofReal (-f s))
    (ENNReal.measurable_ofReal.comp hf.neg) m
  have hpos_ind (l : ℕ) : A.indicator (fun s => ENNReal.ofReal (f s)) (y l) =
      ENNReal.ofReal (A.indicator f (y l)) := by by_cases hl : y l ∈ A <;> simp [hl]
  have hneg_ind (l : ℕ) : A.indicator (fun s => ENNReal.ofReal (-f s)) (y l) =
      ENNReal.ofReal (-A.indicator f (y l)) := by by_cases hl : y l ∈ A <;> simp [hl]
  dsimp only [signedIntegral]
  rw [hpos, hneg]
  simp_rw [hpos_ind, hneg_ind]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases le_total (A.indicator f (y l)) 0 with hl | hl
  · rw [ENNReal.ofReal_eq_zero.mpr hl, ENNReal.toReal_zero, zero_sub,
      ENNReal.toReal_ofReal (neg_nonneg.mpr hl), neg_neg]
  · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hl), ENNReal.toReal_zero, sub_zero,
      ENNReal.toReal_ofReal hl]

private theorem pi_fail_real_le_of_disjoint {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {n K : ℕ} (hn : 1 ≤ n)
    {g : Fin K → S → ℝ} (hg_meas : ∀ i, Measurable (g i))
    (hdisj : ∀ i j : Fin K, i ≠ j → P {s | g i s ≠ 0 ∧ g j s ≠ 0} = 0)
    {B : ℝ} (hB : 0 < B) (hbdd : ∀ i s, |g i s| ≤ B)
    (hvar : ∀ i, 0 < Var[g i; P])
    {L ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hL : 0 < L) (hL_big : 200 / ε ^ 2 ≤ L)
    (hθB : ∀ i,
      (1 - ε / 2) * Real.sqrt (2 * L / ((n : ℝ) * ∫ s, (g i s) ^ 2 ∂P)) * B ≤ ε / 20) :
    (Measure.pi fun _ : Fin n => P).real
      {x : Fin n → S | ∀ i : Fin K,
        ∑ l : Fin n, g i (x l) - (n : ℝ) * ∫ s, g i s ∂P <
          (1 - ε) * Real.sqrt ((n : ℝ) * Var[g i; P] * (2 * L))} ≤
      8 * Real.sqrt (n : ℝ) *
        Real.exp (-((K : ℝ) * ((1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * L)))) := by
  let A : Fin K → Set S := fun i => {s | g i s ≠ 0 ∧ ∀ j : Fin K, j < i → g j s = 0}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i => by
    rw [show A i = {s | g i s = 0}ᶜ ∩ ⋂ j : Fin K, ⋂ (_ : j < i), {s | g j s = 0} by
      ext s; simp [A]]
    exact ((hg_meas i (measurableSet_singleton 0)).compl).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        hg_meas j (measurableSet_singleton 0))
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun i j hij =>
    Set.disjoint_left.2 fun s hsi hsj =>
      (lt_or_gt_of_ne hij).elim (fun hlt => hsi.1 (hsj.2 i hlt)) fun hlt => hsj.1 (hsi.2 j hlt)
  let h : Fin K → S → ℝ := fun i => (A i).indicator (g i)
  have hh_meas : ∀ i, Measurable (h i) := fun i => (hg_meas i).indicator (hA_meas i)
  have hh_ae : ∀ i, h i =ᵐ[P] g i := fun i => by
    change ∀ᵐ s ∂P, h i s = g i s
    rw [MeasureTheory.ae_iff]
    refine measure_mono_null (fun s hs => ?_)
      (measure_iUnion_null fun j : {j : Fin K // j < i} => hdisj i j.val j.property.ne')
    simp only [mem_ofPred_eq, h] at hs
    have hs_not : s ∉ A i := fun hmem => hs (Set.indicator_of_mem hmem (g i))
    have hgi0 : g i s ≠ 0 := fun hz => hs (by rw [Set.indicator_of_notMem hs_not, hz])
    simp only [A, mem_ofPred_eq, not_and, not_forall] at hs_not
    obtain ⟨j, hji, hgj⟩ := hs_not hgi0
    exact Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hgi0, hgj⟩
  let Z : Fin K → Measure S → ℝ := fun i ξ => signedIntegral (g i) (ξ.restrict (A i))
  have hrestrict_meas : ∀ i, Measurable (fun ξ : Measure S => ξ.restrict (A i)) := fun i =>
    Measure.measurable_measure.2 fun E hE => by
      simpa only [Measure.restrict_apply hE, Function.comp_def] using
        Measure.measurable_coe (hE.inter (hA_meas i))
  have hZ_meas : ∀ i, Measurable (Z i) := fun i =>
    (measurable_signedIntegral (hg_meas i)).comp (hrestrict_meas i)
  let P_pois : Measure (Measure S) := TauCeti.Probability.finitePoissonLaw (n : ℝ≥0) P
  have hZ_indep : iIndepFun Z P_pois :=
    ((TauCeti.Probability.isPoissonRandomMeasure_finitePoissonLaw
      (n : ℝ≥0) P).iIndepFun_restrict hA_meas hA_disj).comp
        (fun i => signedIntegral (g i)) (fun i => measurable_signedIntegral (hg_meas i))
  have hZ_law : ∀ i, HasLaw (Z i)
      (TauCeti.Probability.compoundPoissonMeasure (n : ℝ≥0) (P.map (h i))) P_pois := fun i => by
    refine ⟨(hZ_meas i).aemeasurable, ?_⟩
    have hm_sum : Measurable fun p : ℕ × (ℕ → S) =>
        ∑ l ∈ Finset.range p.1, Measure.dirac (p.2 l) :=
      measurable_from_prod_countable_right fun m => Finset.measurable_sum (Finset.range m)
        fun l _ => Measure.measurable_dirac.comp (measurable_pi_apply l)
    have hZ_sum (p : ℕ × (ℕ → S)) :
        Z i (∑ l ∈ Finset.range p.1, Measure.dirac (p.2 l)) =
          ∑ l ∈ Finset.range p.1, h i (p.2 l) :=
      signedIntegral_sum_dirac_restrict p.2 (A i) (hA_meas i) (g i) (hg_meas i) p.1
    dsimp only [P_pois]
    rw [TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi,
      Measure.map_map (hZ_meas i) hm_sum]
    simp_rw [Function.comp_def, hZ_sum]
    have hm_pi_h : Measurable (fun y : ℕ → S => fun l : ℕ => h i (y l)) :=
      measurable_pi_iff.2 fun l => (hh_meas i).comp (measurable_pi_apply l)
    have hm_sum_r : Measurable (fun z : ℕ × (ℕ → ℝ) => ∑ l ∈ Finset.range z.1, z.2 l) :=
      measurable_from_prod_countable_right fun m =>
        Finset.measurable_sum (Finset.range m) fun l _ => measurable_pi_apply l
    rw [show ((poissonMeasure (n : ℝ≥0)).prod (Measure.infinitePi fun _ : ℕ => P)).map
          (fun p : ℕ × (ℕ → S) => ∑ l ∈ Finset.range p.1, h i (p.2 l)) =
        (((poissonMeasure (n : ℝ≥0)).prod (Measure.infinitePi fun _ : ℕ => P)).map
          (Prod.map id (fun y l => h i (y l)))).map
          (fun z : ℕ × (ℕ → ℝ) => ∑ l ∈ Finset.range z.1, z.2 l) by
        rw [Measure.map_map hm_sum_r (measurable_id.prodMap hm_pi_h)]; rfl,
      ← Measure.map_prod_map _ _ measurable_id hm_pi_h, Measure.map_id,
      Measure.infinitePi_map_pi _ (fun _ => hh_meas i)]
    exact TauCeti.Probability.map_sum_range_prod_poissonMeasure (n : ℝ≥0) (P.map (h i))
  let E_fail : Set (Fin n → S) :=
    {x | ∀ i : Fin K, ∑ l : Fin n, g i (x l) - (n : ℝ) * ∫ s, g i s ∂P <
      (1 - ε) * Real.sqrt ((n : ℝ) * Var[g i; P] * (2 * L))}
  let E_fail_ind : Set (Fin n → S) :=
    {x | ∀ i : Fin K, ∑ l : Fin n, h i (x l) - (n : ℝ) * ∫ s, g i s ∂P <
      (1 - ε) * Real.sqrt ((n : ℝ) * Var[g i; P] * (2 * L))}
  have hE_congr : (Measure.pi fun _ : Fin n => P).real E_fail =
      (Measure.pi fun _ : Fin n => P).real E_fail_ind := by
    have hae_all : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P),
        ∀ (i : Fin K) (l : Fin n), h i (x l) = g i (x l) :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun l =>
        (measurePreserving_eval (fun _ : Fin n => P) l).quasiMeasurePreserving.ae (hh_ae i)
    refine measureReal_congr ?_
    filter_upwards [hae_all] with x hx
    simp only [E_fail, E_fail_ind, mem_ofPred_eq]
    exact forall_congr' fun i => by rw [Finset.sum_congr rfl fun l _ => (hx i l).symm]
  have hE_ind_meas : MeasurableSet E_fail_ind :=
    measurableSet_forall_lt (fun i => Measurable.sub (Finset.measurable_sum Finset.univ fun l _ =>
      (hh_meas i).comp (measurable_pi_apply l)) measurable_const) _
  let B_pois : Set (Measure S) :=
    {ξ | ∀ i : Fin K, Z i ξ - (n : ℝ) * ∫ s, g i s ∂P <
      (1 - ε) * Real.sqrt ((n : ℝ) * Var[g i; P] * (2 * L))}
  have hB_pois_meas : MeasurableSet B_pois :=
    measurableSet_forall_lt (fun i => (hZ_meas i).sub measurable_const) _
  have hpi_le_pois :
      (Measure.pi fun _ : Fin n => P).real E_fail_ind ≤
        8 * Real.sqrt (n : ℝ) * P_pois.real B_pois := by
    have hinf_eq :
        Measure.infinitePi (fun _ : ℕ => P)
            {y : ℕ → S | (∑ l ∈ Finset.range n, Measure.dirac (y l)) ∈ B_pois} =
          (Measure.pi fun _ : Fin n => P) E_fail_ind := by
      let φ : (ℕ → S) → (Fin n → S) := fun y l => y l.val
      have hφ_meas : Measurable φ := measurable_pi_iff.2 fun l => measurable_pi_apply l.val
      have hφ_law :
          (Measure.infinitePi fun _ : ℕ => P).map φ = Measure.pi fun _ : Fin n => P :=
        ((iIndepFun_infinitePi (fun _ : ℕ => measurable_id)).precomp Fin.val_injective).hasLaw_pi
          (fun (l : Fin n) =>
            (measurePreserving_eval_infinitePi (fun _ : ℕ => P) l.val).hasLaw) |>.map_eq
      have hpre : {y : ℕ → S | (∑ l ∈ Finset.range n, Measure.dirac (y l)) ∈ B_pois} =
          φ ⁻¹' E_fail_ind := by
        ext y
        simp only [B_pois, E_fail_ind, mem_preimage, mem_ofPred_eq]
        refine forall_congr' fun i => ?_
        dsimp only [Z, φ]
        rw [signedIntegral_sum_dirac_restrict y (A i) (hA_meas i) (g i) (hg_meas i) n,
          ← Fin.sum_univ_eq_sum_range (fun l => h i (y l)) n]
      rw [hpre, ← hφ_law, Measure.map_apply hφ_meas hE_ind_meas]
    have henn : poissonMeasure (n : ℝ≥0) {n} * (Measure.pi fun _ : Fin n => P) E_fail_ind ≤
        P_pois B_pois := by
      dsimp only [P_pois]
      rw [TauCeti.Probability.finitePoissonLaw_apply (n : ℝ≥0) P hB_pois_meas, ← hinf_eq]
      calc poissonMeasure (n : ℝ≥0) {n} * Measure.infinitePi (fun _ : ℕ => P)
              {y | (∑ l ∈ Finset.range n, Measure.dirac (y l)) ∈ B_pois}
        _ = ∫⁻ m in ({n} : Set ℕ), Measure.infinitePi (fun _ : ℕ => P)
              {y | (∑ l ∈ Finset.range m, Measure.dirac (y l)) ∈ B_pois}
              ∂poissonMeasure (n : ℝ≥0) := by
            rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
              smul_eq_mul, mul_comm]
        _ ≤ ∫⁻ m, Measure.infinitePi (fun _ : ℕ => P)
              {y | (∑ l ∈ Finset.range m, Measure.dirac (y l)) ∈ B_pois}
              ∂poissonMeasure (n : ℝ≥0) := setLIntegral_le_lintegral _ _
    have hreal : (poissonMeasure (n : ℝ≥0)).real {n} *
        (Measure.pi fun _ : Fin n => P).real E_fail_ind ≤ P_pois.real B_pois := by
      simpa only [measureReal_def, ENNReal.toReal_mul] using (ENNReal.toReal_le_toReal
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
        (measure_ne_top _ _)).mpr henn
    have hmul : (1 / (8 * Real.sqrt (n : ℝ))) *
        (Measure.pi fun _ : Fin n => P).real E_fail_ind ≤ P_pois.real B_pois :=
      (mul_le_mul_of_nonneg_right (poissonMeasure_self_ge_div_sqrt hn) measureReal_nonneg).trans
        hreal
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at hmul
    linarith
  have hm_eq (i : Fin K) :
      ∫ x, x ∂(P.map (h i)) = ∫ s, g i s ∂P ∧
        ∫ x, x ^ 2 ∂(P.map (h i)) = ∫ s, (g i s) ^ 2 ∂P :=
    ⟨(integral_map (hh_meas i).aemeasurable aestronglyMeasurable_id).trans
        (integral_congr_ae (hh_ae i)),
      (integral_map (hh_meas i).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable).trans
        (integral_congr_ae ((hh_ae i).mono fun s hs => by simp [hs]))⟩
  have hvar_le_m2 (i : Fin K) : Var[g i; P] ≤ ∫ x, x ^ 2 ∂(P.map (h i)) := by
    rw [(hm_eq i).2, variance_eq_sub (memLp_of_bounded
      (Filter.Eventually.of_forall fun s => abs_le.mp (hbdd i s))
      (hg_meas i).aestronglyMeasurable 2)]
    simpa [Pi.pow_apply] using sub_le_self (∫ s, (g i s) ^ 2 ∂P) (sq_nonneg _)
  let F : Fin K → Set (Measure S) := fun i =>
    {ξ | Z i ξ - (n : ℝ) * ∫ x, x ∂(P.map (h i)) <
      (1 - ε) * Real.sqrt (2 * (n : ℝ) * (∫ x, x ^ 2 ∂(P.map (h i))) * L)}
  have hB_sub_F : B_pois ⊆ ⋂ i : Fin K, F i := fun ξ hξ => Set.mem_iInter.2 fun i => by
    simp only [F, mem_ofPred_eq]; rw [(hm_eq i).1]
    have hsqrt : Real.sqrt ((n : ℝ) * Var[g i; P] * (2 * L)) ≤
        Real.sqrt (2 * (n : ℝ) * (∫ x, x ^ 2 ∂(P.map (h i))) * L) :=
      Real.sqrt_le_sqrt <| by
        have := hvar_le_m2 i
        calc (n : ℝ) * Var[g i; P] * (2 * L) = 2 * (n : ℝ) * Var[g i; P] * L := by ring
          _ ≤ 2 * (n : ℝ) * (∫ x, x ^ 2 ∂(P.map (h i))) * L := by gcongr
    exact (hξ i).trans_le (mul_le_mul_of_nonneg_left hsqrt (by linarith))
  have hF_meas_comap :
      ∀ i : Fin K, MeasurableSet[MeasurableSpace.comap (Z i) inferInstance] (F i) := fun i =>
    ⟨Iio ((1 - ε) * Real.sqrt (2 * (n : ℝ) * (∫ x, x ^ 2 ∂(P.map (h i))) * L) +
      (n : ℝ) * ∫ x, x ∂(P.map (h i))), measurableSet_Iio, by
        ext ξ; simp only [F, mem_preimage, mem_Iio, mem_ofPred_eq]; constructor <;> intro h <;>
          linarith⟩
  have hpois_prod : P_pois.real B_pois ≤ ∏ i : Fin K, P_pois.real (F i) :=
    (measureReal_mono hB_sub_F).trans_eq <| by
      simp only [measureReal_def, hZ_indep.meas_iInter hF_meas_comap, ENNReal.toReal_prod]
  have hFi_le (i : Fin K) :
      P_pois.real (F i) ≤ Real.exp (-((1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * L))) := by
    let ν := P.map (h i)
    have hν_bdd : ∀ᵐ x ∂ν, |x| ≤ B := by
      rw [ae_map_iff (hh_meas i).aemeasurable
        (measurableSet_le continuous_abs.measurable measurable_const)]
      exact Filter.Eventually.of_forall fun s => by
        dsimp only [h]
        by_cases hs : s ∈ A i <;> [simpa [hs] using hbdd i s; simpa [hs] using hB.le]
    have hm₂_pos : 0 < ∫ x, x ^ 2 ∂ν := lt_of_lt_of_le (hvar i) (hvar_le_m2 i)
    have hθB_i : (1 - ε / 2) * Real.sqrt (2 * L / ((n : ℝ) * ∫ x, x ^ 2 ∂ν)) * B ≤ ε / 20 := by
      rw [show ∫ x, x ^ 2 ∂ν = ∫ s, (g i s) ^ 2 ∂P from (hm_eq i).2]; exact hθB i
    let T : Set ℝ :=
      {s : ℝ | (1 - ε) * Real.sqrt (2 * (n : ℝ) * (∫ x, x ^ 2 ∂ν) * L) ≤
        s - (n : ℝ) * ∫ x, x ∂ν}
    have hcp : (1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * L) ≤
        (TauCeti.Probability.compoundPoissonMeasure (n : ℝ≥0) ν).real T := by
      simpa [T] using compoundPoissonMeasure_real_sub_ge_exp_lower (r := (n : ℝ≥0))
        (by exact_mod_cast hn) hB hν_bdd hm₂_pos hε0 hε1 hL hL_big hθB_i
    have hF_meas : MeasurableSet (F i) :=
      measurableSet_lt ((hZ_meas i).sub measurable_const) measurable_const
    have hcompl_eq :
        P_pois.real (F i)ᶜ = (TauCeti.Probability.compoundPoissonMeasure (n : ℝ≥0) ν).real T := by
      have hpre : (F i)ᶜ = (Z i) ⁻¹' T := by ext ξ; simp [F, T, ν, not_lt]
      rw [hpre, measureReal_def, ← Measure.map_apply (hZ_meas i)
        (measurableSet_le measurable_const (by fun_prop)), (hZ_law i).map_eq, measureReal_def]
    have hadd : P_pois.real (F i) + P_pois.real (F i)ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hF_meas]; simp [measureReal_def]
    exact (by linarith : P_pois.real (F i) ≤ 1 - (1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * L)).trans
      (by linarith [Real.add_one_le_exp (-((1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * L)))])
  have hprod_le : ∏ i : Fin K, P_pois.real (F i) ≤
      Real.exp (-((K : ℝ) * ((1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * L)))) :=
    (Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) fun i _ => hFi_le i).trans_eq <| by
      simp [← Real.exp_natCast_mul]
  calc (Measure.pi fun _ : Fin n => P).real E_fail
    _ = (Measure.pi fun _ : Fin n => P).real E_fail_ind := hE_congr
    _ ≤ 8 * Real.sqrt (n : ℝ) * P_pois.real B_pois := hpi_le_pois
    _ ≤ 8 * Real.sqrt (n : ℝ) *
          Real.exp (-((K : ℝ) * ((1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * L)))) := by
        gcongr; exact hpois_prod.trans hprod_le

private theorem ae_eventually_max_empirical_sub_mean_ge_of_disjoint_fixed
    {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → S} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ) (hX_law : ∀ i, μ.map (X i) = P)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto a atTop (𝓝 0))
    {k : ℕ → ℕ} {g : ∀ n, Fin (k n) → S → ℝ} (hg_meas : ∀ n i, Measurable (g n i))
    (hdisj : ∀ n (i j : Fin (k n)), i ≠ j → P {s | g n i s ≠ 0 ∧ g n j s ≠ 0} = 0)
    (hr : ∃ r > 0, Tendsto (fun n => a n * (k n : ℝ)) atTop (𝓝 r))
    (hvar : ∃ σ₁ > 0, ∀ᶠ n in atTop, ∀ i : Fin (k n), a n * σ₁ ^ 2 ≤ Var[g n i; P])
    (hbdd : ∃ B > 0, ∀ᶠ n in atTop, ∀ i : Fin (k n), ∀ s, |g n i s| ≤ B)
    (h_rate1 : Tendsto (fun n : ℕ => (n : ℝ) * a n / |Real.log (a n)|) atTop atTop)
    (h_rate2 : Tendsto (fun n : ℕ => |Real.log (a n)| / Real.log (Real.log (n : ℝ))) atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∃ i : Fin (k n),
      1 - ε ≤ (∑ l : Fin n, g n i (X l ω) - (n : ℝ) * ∫ s, g n i s ∂P) /
        Real.sqrt ((n : ℝ) * Var[g n i; P] * (2 * |Real.log (a n)|)) := by
  obtain ⟨r, hr_pos, hr_lim⟩ := hr
  obtain ⟨σ₁, hσ₁_pos, hvar_ev⟩ := hvar
  obtain ⟨B, hB_pos, hbdd_ev⟩ := hbdd
  let Bad : ℕ → Set Ω := fun n =>
    {ω | ¬ ∃ i : Fin (k n),
      1 - ε ≤ (∑ l : Fin n, g n i (X l ω) - (n : ℝ) * ∫ s, g n i s ∂P) /
        Real.sqrt ((n : ℝ) * Var[g n i; P] * (2 * |Real.log (a n)|))}
  have ha_small1 := ha_lim.eventually (Iic_mem_nhds (Real.exp_pos (-1)))
  have ha_small2 := ha_lim.eventually (Iic_mem_nhds (Real.exp_pos (-(200 / ε ^ 2))))
  have hk_ev := hr_lim.eventually (le_mem_nhds (by linarith : r / 2 < r))
  have hlog_n_ev : ∀ᶠ n : ℕ in atTop, 3 ≤ (r / 4) * Real.log (n : ℝ) :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)).eventually (Filter.eventually_ge_atTop 3)
  have hloglog_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log (n : ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (Filter.eventually_gt_atTop 0)
  have hr1_ev := h_rate1.eventually (Filter.eventually_ge_atTop
    (2 * B ^ 2 / (σ₁ ^ 2 * (ε / 20) ^ 2)))
  have hr2_ev := h_rate2.eventually (Filter.eventually_ge_atTop (4 / ε))
  have hev : ∀ᶠ n in atTop, μ.real (Bad n) ≤ 8 / (n : ℝ) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1, ha_small1, ha_small2, hk_ev, hvar_ev, hbdd_ev,
      hlog_n_ev, hloglog_pos_ev, hr1_ev, hr2_ev] with
      n hn1 ha1 ha2 hk hvar_n hbdd_n hlog_n hloglog hr1 hr2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have ha_pos_n : 0 < a n := ha_pos n
    have hlog_a_le1 : Real.log (a n) ≤ -1 := by
      simpa [Real.log_exp] using Real.log_le_log ha_pos_n ha1
    have habs_log : |Real.log (a n)| = -Real.log (a n) := abs_of_neg (by linarith)
    have hL_pos : 0 < |Real.log (a n)| := by linarith
    have hL_big : 200 / ε ^ 2 ≤ |Real.log (a n)| := by
      have h1 : Real.log (a n) ≤ -(200 / ε ^ 2) := by
        simpa [Real.log_exp] using Real.log_le_log ha_pos_n ha2
      linarith
    have hvar_pos : ∀ i : Fin (k n), 0 < Var[g n i; P] := fun i =>
      lt_of_lt_of_le (mul_pos ha_pos_n (sq_pos_of_pos hσ₁_pos)) (hvar_n i)
    have hθB : ∀ i : Fin (k n), (1 - ε / 2) * Real.sqrt
        (2 * |Real.log (a n)| / ((n : ℝ) * ∫ s, (g n i s) ^ 2 ∂P)) * B ≤ ε / 20 := fun i => by
      have hmem2 : MemLp (g n i) 2 P :=
        memLp_of_bounded (Filter.Eventually.of_forall fun s => abs_le.mp (hbdd_n i s))
          (hg_meas n i).aestronglyMeasurable 2
      have hm2_ge : a n * σ₁ ^ 2 ≤ ∫ s, (g n i s) ^ 2 ∂P := by
        refine (hvar_n i).trans ?_
        rw [variance_eq_sub hmem2]
        simpa [Pi.pow_apply] using sub_le_self (∫ s, (g n i s) ^ 2 ∂P) (sq_nonneg _)
      have hr1_mul :
          2 * B ^ 2 / (σ₁ ^ 2 * (ε / 20) ^ 2) * |Real.log (a n)| ≤ (n : ℝ) * a n :=
        (le_div_iff₀ hL_pos).mp hr1
      have hquot :
          2 * |Real.log (a n)| / ((n : ℝ) * ∫ s, (g n i s) ^ 2 ∂P) ≤ (ε / 20) ^ 2 / B ^ 2 := by
        have hden1 : 0 < (n : ℝ) * a n * σ₁ ^ 2 := by positivity
        have hden2 : 0 < (n : ℝ) * ∫ s, (g n i s) ^ 2 ∂P :=
          mul_pos hn_pos (lt_of_lt_of_le (mul_pos ha_pos_n (sq_pos_of_pos hσ₁_pos)) hm2_ge)
        have hstep1 : 2 * |Real.log (a n)| / ((n : ℝ) * ∫ s, (g n i s) ^ 2 ∂P) ≤
            2 * |Real.log (a n)| / ((n : ℝ) * (a n * σ₁ ^ 2)) := by gcongr
        refine hstep1.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 := mul_le_mul_of_nonneg_right hr1_mul
          (mul_nonneg (sq_nonneg σ₁) (sq_nonneg (ε / 20)))
        have halg : 2 * B ^ 2 / (σ₁ ^ 2 * (ε / 20) ^ 2) * |Real.log (a n)| *
              (σ₁ ^ 2 * (ε / 20) ^ 2) = 2 * B ^ 2 * |Real.log (a n)| := by
          field_simp [hσ₁_pos.ne', (by positivity : ε / 20 ≠ 0)]
        linarith
      have hsqrt_le : Real.sqrt
          (2 * |Real.log (a n)| / ((n : ℝ) * ∫ s, (g n i s) ^ 2 ∂P)) ≤ (ε / 20) / B :=
        (Real.sqrt_le_sqrt hquot).trans_eq (by rw [← div_pow, Real.sqrt_sq (by positivity)])
      calc (1 - ε / 2) *
              Real.sqrt (2 * |Real.log (a n)| / ((n : ℝ) * ∫ s, (g n i s) ^ 2 ∂P)) * B
        _ ≤ 1 * ((ε / 20) / B) * B := by gcongr; linarith
        _ = ε / 20 := by field_simp [hB_pos.ne']
    let φ : Ω → Fin n → S := fun ω l => X l.val ω
    have hφ_meas : Measurable φ := measurable_pi_iff.2 fun l => hX_meas l.val
    have hφ_law : μ.map φ = Measure.pi fun _ : Fin n => P :=
      (hX_indep.precomp Fin.val_injective).hasLaw_pi
        (fun (l : Fin n) => ⟨(hX_meas l.val).aemeasurable, hX_law l.val⟩) |>.map_eq
    let E_fail : Set (Fin n → S) :=
      {x | ∀ i : Fin (k n), ∑ l : Fin n, g n i (x l) - (n : ℝ) * ∫ s, g n i s ∂P <
        (1 - ε) * Real.sqrt ((n : ℝ) * Var[g n i; P] * (2 * |Real.log (a n)|))}
    have hE_meas : MeasurableSet E_fail :=
      measurableSet_forall_lt (fun i => Measurable.sub (Finset.measurable_sum Finset.univ
        fun l _ => (hg_meas n i).comp (measurable_pi_apply l)) measurable_const) _
    have hBad_eq : Bad n = φ ⁻¹' E_fail := by
      ext ω; simp only [Bad, E_fail, mem_preimage, mem_ofPred_eq, not_exists, not_le]
      exact forall_congr' fun i => div_lt_iff₀ <|
        Real.sqrt_pos.mpr (mul_pos (mul_pos hn_pos (hvar_pos i)) (by positivity))
    have hμ_Bad : μ.real (Bad n) = (Measure.pi fun _ : Fin n => P).real E_fail := by
      rw [hBad_eq, measureReal_def, ← Measure.map_apply hφ_meas hE_meas, hφ_law, measureReal_def]
    have hpi_bd := pi_fail_real_le_of_disjoint hn1 (hg_meas n) (hdisj n) hB_pos hbdd_n hvar_pos
      hε0 hε1 hL_pos hL_big hθB
    have hexp_sum_ge : 3 * Real.log (n : ℝ) ≤
        (k n : ℝ) * ((1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * |Real.log (a n)|)) := by
      have hexp_split :
          Real.exp (-(1 - ε / 2) * |Real.log (a n)|) =
            a n * Real.exp ((ε / 2) * |Real.log (a n)|) := by
        rw [show -(1 - ε / 2) * |Real.log (a n)| =
            -|Real.log (a n)| + (ε / 2) * |Real.log (a n)| by ring,
          Real.exp_add, habs_log, neg_neg, Real.exp_log ha_pos_n]
      have heps_ge : 2 * Real.log (Real.log (n : ℝ)) ≤ (ε / 2) * |Real.log (a n)| :=
        calc 2 * Real.log (Real.log (n : ℝ))
          _ = (ε / 2) * ((4 / ε) * Real.log (Real.log (n : ℝ))) := by
              field_simp [hε0.ne']; ring
          _ ≤ (ε / 2) * |Real.log (a n)| :=
              mul_le_mul_of_nonneg_left ((le_div_iff₀ hloglog).mp hr2) (by positivity)
      have hexp_eps_ge : (Real.log (n : ℝ)) ^ 2 ≤ Real.exp ((ε / 2) * |Real.log (a n)|) := by
        have hlog_pos : 0 < Real.log (n : ℝ) :=
          (mul_pos_iff_of_pos_left (by positivity)).mp
            (by linarith : 0 < (r / 4) * Real.log (n : ℝ))
        calc (Real.log (n : ℝ)) ^ 2
          _ = Real.exp (Real.log ((Real.log (n : ℝ)) ^ 2)) :=
              (Real.exp_log (sq_pos_of_pos hlog_pos)).symm
          _ = Real.exp (2 * Real.log (Real.log (n : ℝ))) := by rw [Real.log_pow]; norm_num
          _ ≤ Real.exp ((ε / 2) * |Real.log (a n)|) := Real.exp_le_exp.mpr heps_ge
      calc 3 * Real.log (n : ℝ)
        _ ≤ ((r / 4) * Real.log (n : ℝ)) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hlog_n (Real.log_nonneg (by exact_mod_cast hn1))
        _ = (r / 4) * (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ (r / 4) * Real.exp ((ε / 2) * |Real.log (a n)|) :=
            mul_le_mul_of_nonneg_left hexp_eps_ge (by positivity)
        _ = (r / 2) * (1 / 2 : ℝ) * Real.exp ((ε / 2) * |Real.log (a n)|) := by ring
        _ ≤ (a n * (k n : ℝ)) * (1 / 2 : ℝ) * Real.exp ((ε / 2) * |Real.log (a n)|) := by gcongr
        _ = (k n : ℝ) * ((1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * |Real.log (a n)|)) := by
            rw [hexp_split]; ring
    have hexp_tail_le : Real.exp
        (-((k n : ℝ) * ((1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * |Real.log (a n)|)))) ≤
        ((n : ℝ) ^ 3)⁻¹ :=
      (Real.exp_le_exp.mpr (neg_le_neg hexp_sum_ge)).trans_eq <| by
        rw [Real.exp_neg, show 3 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 3) by
          rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hn_pos 3)]
    have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        simpa [sq] using mul_le_mul_of_nonneg_left hn1_r hn_pos.le
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hn_pos.le)
    calc μ.real (Bad n)
      _ = (Measure.pi fun _ : Fin n => P).real E_fail := hμ_Bad
      _ ≤ 8 * Real.sqrt (n : ℝ) * Real.exp
            (-((k n : ℝ) * ((1 / 2 : ℝ) * Real.exp (-(1 - ε / 2) * |Real.log (a n)|)))) :=
          hpi_bd
      _ ≤ 8 * (n : ℝ) * ((n : ℝ) ^ 3)⁻¹ := by gcongr
      _ = 8 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hsum_tail : Summable (fun m : ℕ => μ.real (Bad (m + N))) := by
    have h0 : Summable (fun n : ℕ => 8 * ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)).mul_left 8
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun m => hN (m + N) (Nat.le_add_left N m))
      (by simpa only [div_eq_mul_inv, Function.comp_def] using
        h0.comp_injective (add_left_injective N))
  have hbc : ∀ᵐ ω ∂μ, ω ∉ limsup Bad atTop := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      measure_limsup_eq_zero_of_summable_measureReal ((summable_nat_add_iff N).mp hsum_tail)
  filter_upwards [hbc] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    not_forall, not_exists, not_and, exists_prop] at hω
  obtain ⟨M, hM⟩ := hω
  rw [Filter.eventually_atTop]
  exact ⟨M, fun n hn => by simpa only [Bad, mem_ofPred_eq, not_not] using hM n hn⟩

/-- **Disjoint empirical-process lower bound** (repaired Einmahl–Mason Proposition 2):
for an i.i.d. sequence `X` with law `P` and families `g n : Fin (k n) → S → ℝ` of
measurable bounded functions with `P`-almost-disjoint supports, lower-bounded variances
`Var[g n i; P] ≥ a n * σ₁ ^ 2`, `a n * k n → r > 0`, and rate conditions
`n * a n / |log (a n)| → ∞` and `|log (a n)| / log (log n) → ∞`, almost surely for every
`ε ∈ (0, 1)` the normalized maximum empirical deviation eventually exceeds `1 - ε`. -/
theorem ae_eventually_max_empirical_sub_mean_ge_of_disjoint
    {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → S} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ) (hX_law : ∀ i, μ.map (X i) = P)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto a atTop (𝓝 0))
    {k : ℕ → ℕ} {g : ∀ n, Fin (k n) → S → ℝ} (hg_meas : ∀ n i, Measurable (g n i))
    (hdisj : ∀ n (i j : Fin (k n)), i ≠ j → P {s | g n i s ≠ 0 ∧ g n j s ≠ 0} = 0)
    (hr : ∃ r > 0, Tendsto (fun n => a n * (k n : ℝ)) atTop (𝓝 r))
    (hvar : ∃ σ₁ > 0, ∀ᶠ n in atTop, ∀ i : Fin (k n), a n * σ₁ ^ 2 ≤ Var[g n i; P])
    (hbdd : ∃ B > 0, ∀ᶠ n in atTop, ∀ i : Fin (k n), ∀ s, |g n i s| ≤ B)
    (h_rate1 : Tendsto (fun n : ℕ => (n : ℝ) * a n / |Real.log (a n)|) atTop atTop)
    (h_rate2 : Tendsto (fun n : ℕ => |Real.log (a n)| / Real.log (Real.log (n : ℝ)))
      atTop atTop) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n in atTop, ∃ i : Fin (k n),
      1 - ε ≤ (∑ l : Fin n, g n i (X l ω) - (n : ℝ) * ∫ s, g n i s ∂P) /
        Real.sqrt ((n : ℝ) * Var[g n i; P] * (2 * |Real.log (a n)|)) := by
  have hall : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∃ i : Fin (k n),
      1 - ((m + 2 : ℝ)⁻¹) ≤ (∑ l : Fin n, g n i (X l ω) - (n : ℝ) * ∫ s, g n i s ∂P) /
        Real.sqrt ((n : ℝ) * Var[g n i; P] * (2 * |Real.log (a n)|)) := fun m =>
    ae_eventually_max_empirical_sub_mean_ge_of_disjoint_fixed hX_meas hX_indep hX_law
      ha_pos ha_lim hg_meas hdisj hr hvar hbdd h_rate1 h_rate2 (by positivity)
      (inv_lt_one_iff₀.mpr (Or.inr (by linarith)))
  filter_upwards [ae_all_iff.2 hall] with ω hω ε hε0 _hε1
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε0
  have hinv_le : (m + 2 : ℝ)⁻¹ ≤ ε :=
    (inv_anti₀ (by positivity) (by linarith : (m : ℝ) + 1 ≤ m + 2)).trans
      (by simpa [one_div] using hm.le)
  filter_upwards [hω m] with n ⟨i, hi⟩
  exact ⟨i, (by linarith : 1 - ε ≤ 1 - (m + 2 : ℝ)⁻¹).trans hi⟩

/-! ### Non-vacuity witness -/

private theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  calc Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt hx.le]; ring
    _ ≤ 2 * Real.sqrt x := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

private theorem log_le_four_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  calc Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt hx.le]; ring
    _ ≤ 2 * (2 * Real.sqrt (Real.sqrt x)) := by
        gcongr; exact log_le_two_sqrt (Real.sqrt_pos.mpr hx)
    _ = 4 * Real.sqrt (Real.sqrt x) := by ring

private theorem tendsto_witness_rate1 :
    let k : ℕ → ℕ := fun n => Nat.sqrt n + 2
    let a : ℕ → ℝ := fun n => (k n : ℝ)⁻¹
    Tendsto (fun n : ℕ => (n : ℝ) * a n / |Real.log (a n)|) atTop atTop := by
  intro k a
  have ht_lim : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n : ℝ)) / 16) atTop atTop :=
    (tendsto_atTop_atTop.2 fun b => ⟨Nat.ceil (max b 0) ^ 4, fun n hn => by
      have hbn : (max b 0) ^ 4 ≤ (n : ℝ) :=
        (pow_le_pow_left₀ (le_max_right _ _) (Nat.le_ceil _) 4).trans (by exact_mod_cast hn)
      have h3 : (max b 0) ^ 2 ≤ Real.sqrt (n : ℝ) :=
        (Real.le_sqrt (sq_nonneg _) (Nat.cast_nonneg n)).2 (by nlinarith [sq_nonneg (max b 0)])
      exact (le_max_left b 0).trans
        ((Real.le_sqrt (le_max_right _ _) (Real.sqrt_nonneg _)).2 h3)⟩).atTop_div_const
      (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ ht_lim
  filter_upwards [Filter.eventually_ge_atTop 16] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let t : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
  have ht2 : t ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht4 : t ^ 4 = (n : ℝ) := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2, Real.sq_sqrt hn_pos.le]
  have ht_ge2 : 2 ≤ t :=
    (Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)).2 <|
      (Real.le_sqrt (by norm_num) hn_pos.le).2 (by exact_mod_cast (by omega : 16 ≤ n))
  have hk_le : (k n : ℝ) ≤ 2 * t ^ 2 := by
    have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) :=
      (Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le).2 <| by
        exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : (Nat.sqrt n) ^ 2 ≤ n)
    have ht_sq_ge2 : 2 ≤ t ^ 2 := by
      linarith [mul_le_mul ht_ge2 ht_ge2 (by norm_num) (by positivity)]
    have hkn_eq : (k n : ℝ) = (Nat.sqrt n : ℝ) + 2 := by dsimp [k]; push_cast; ring
    rw [ht2] at ht_sq_ge2 ⊢; linarith
  have hk_ge2 : (2 : ℝ) ≤ k n := by
    dsimp [k]; exact_mod_cast (by omega : 2 ≤ Nat.sqrt n + 2)
  have hkn_pos : (0 : ℝ) < k n := by linarith
  have hlog_eq : |Real.log (a n)| = Real.log (k n : ℝ) := by
    dsimp only [a]; rw [Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
  have hsqrt_k_le : Real.sqrt (Real.sqrt (k n : ℝ)) ≤ 2 * t := by
    have h1 : Real.sqrt (k n : ℝ) ≤ 2 * t :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [hk_le, sq_nonneg t]⟩
    exact (Real.sqrt_le_sqrt h1).trans (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [ht_ge2]⟩)
  have hden_le : (k n : ℝ) * Real.log (k n : ℝ) ≤ 16 * t ^ 3 :=
    calc (k n : ℝ) * Real.log (k n : ℝ)
      _ ≤ (2 * t ^ 2) * (4 * (2 * t)) := by
          gcongr; exact (log_le_four_sqrt_sqrt hkn_pos).trans (by linarith)
      _ = 16 * t ^ 3 := by ring
  dsimp only [a]
  rw [hlog_eq, mul_comm (n : ℝ) ((k n : ℝ)⁻¹), inv_mul_eq_div, div_div,
    le_div_iff₀ (mul_pos hkn_pos (Real.log_pos (by linarith)))]
  calc t / 16 * ((k n : ℝ) * Real.log (k n : ℝ))
    _ ≤ (t / 16) * (16 * t ^ 3) := mul_le_mul_of_nonneg_left hden_le (by positivity)
    _ = (n : ℝ) := by linarith [ht4]

private theorem tendsto_witness_rate2 :
    let k : ℕ → ℕ := fun n => Nat.sqrt n + 2
    let a : ℕ → ℝ := fun n => (k n : ℝ)⁻¹
    Tendsto (fun n : ℕ => |Real.log (a n)| / Real.log (Real.log (n : ℝ))) atTop atTop := by
  intro k a
  have hlog_lim : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ)) / 4) atTop atTop :=
    (tendsto_atTop_atTop.2 fun b => by
      obtain ⟨N, hN⟩ := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop ((max b 0) ^ 2)) |>.exists_forall_of_atTop
      refine ⟨N, fun n hn => (le_max_left b 0).trans ?_⟩
      have hbn : (max b 0) ^ 2 ≤ Real.log (n : ℝ) := hN n hn
      exact (Real.le_sqrt (le_max_right _ _)
        (by linarith [sq_nonneg (max b 0), hbn])).2 hbn).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hlog_lim
  filter_upwards [Filter.eventually_ge_atTop 16] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_gt1 : 1 < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt hn_pos).mpr (by linarith [Real.exp_one_lt_three])
  have hk_gt_sqrt : Real.sqrt (n : ℝ) ≤ (k n : ℝ) := by
    have hle : Nat.sqrt n + 1 ≤ k n := by dsimp [k]; omega
    exact (Real.sqrt_le_iff).2 ⟨Nat.cast_nonneg _, by exact_mod_cast
      ((Nat.lt_succ_sqrt n).le.trans (Nat.mul_le_mul hle hle)).trans_eq (sq (k n)).symm⟩
  have hk_ge1 : (1 : ℝ) ≤ k n := by dsimp [k]; exact_mod_cast (by omega : 1 ≤ Nat.sqrt n + 2)
  have hlog_a_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ |Real.log (a n)| := by
    rw [show |Real.log (a n)| = Real.log (k n : ℝ) by
      dsimp only [a]; rw [Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg hk_ge1)]]
    calc (1 / 2 : ℝ) * Real.log (n : ℝ)
      _ = Real.log (Real.sqrt (n : ℝ)) := by rw [Real.log_sqrt hn_pos.le]; ring
      _ ≤ Real.log (k n : ℝ) := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hk_gt_sqrt
  rw [le_div_iff₀ (Real.log_pos hlog_gt1)]
  calc Real.sqrt (Real.log (n : ℝ)) / 4 * Real.log (Real.log (n : ℝ))
    _ ≤ (Real.sqrt (Real.log (n : ℝ)) / 4) * (2 * Real.sqrt (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (log_le_two_sqrt (by linarith)) (by positivity)
    _ = (1 / 2 : ℝ) * Real.log (n : ℝ) := by
        rw [show Real.sqrt (Real.log (n : ℝ)) / 4 * (2 * Real.sqrt (Real.log (n : ℝ))) =
          (1 / 2 : ℝ) * (Real.sqrt (Real.log (n : ℝ))) ^ 2 by ring, Real.sq_sqrt (by linarith)]
    _ ≤ |Real.log (a n)| := hlog_a_ge

/-- **Non-vacuity witness** for `ae_eventually_max_empirical_sub_mean_ge_of_disjoint` on `ℝ`
under the uniform law on `[0, 1]`, jointly inhabiting all standing and repaired rate
hypotheses together with bounded means, upper/lower variance bounds, and disjoint step
indicators summing to `1 / 2`. -/
theorem exists_nontrivial_disjointMaxLower_witness :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ)
      (X : ℕ → (ℕ → ℝ) → ℝ) (a : ℕ → ℝ) (k : ℕ → ℕ) (g : ∀ n, Fin (k n) → ℝ → ℝ),
      Nontrivial ℝ ∧ Nontrivial (ℕ → ℝ) ∧
        (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ (∀ i, μ.map (X i) = P) ∧
        (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
        (∀ n i, Measurable (g n i)) ∧
        (∀ n (i j : Fin (k n)), i ≠ j → P {s | g n i s ≠ 0 ∧ g n j s ≠ 0} = 0) ∧
        (∀ n, ∑ i : Fin (k n), P.real {s | g n i s ≠ 0} ≤ 1 / 2) ∧
        (∃ r > 0, Tendsto (fun n => a n * (k n : ℝ)) atTop (𝓝 r)) ∧
        (∃ μ₁ μ₂ : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (k n),
          a n * μ₁ ≤ ∫ s, g n i s ∂P ∧ ∫ s, g n i s ∂P ≤ a n * μ₂) ∧
        (∃ σ₁ σ₂ : ℝ, 0 < σ₁ ∧ σ₁ ≤ σ₂ ∧ ∀ᶠ n in atTop, ∀ i : Fin (k n),
          a n * σ₁ ^ 2 ≤ Var[g n i; P] ∧ Var[g n i; P] ≤ a n * σ₂ ^ 2) ∧
        (∃ B > 0, ∀ᶠ n in atTop, ∀ i : Fin (k n), ∀ s, |g n i s| ≤ B) ∧
        Tendsto (fun n : ℕ => (n : ℝ) * a n / |Real.log (a n)|) atTop atTop ∧
        Tendsto (fun n : ℕ => |Real.log (a n)| / Real.log (Real.log (n : ℝ))) atTop atTop ∧
        (∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n in atTop, ∃ i : Fin (k n),
          1 - ε ≤ (∑ l : Fin n, g n i (X l ω) - (n : ℝ) * ∫ s, g n i s ∂P) /
            Real.sqrt ((n : ℝ) * Var[g n i; P] * (2 * |Real.log (a n)|))) := by
  let P : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => P
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  let k : ℕ → ℕ := fun n => Nat.sqrt n + 2
  let a : ℕ → ℝ := fun n => ((k n : ℝ))⁻¹
  let I : ∀ n, Fin (k n) → Set ℝ := fun n i =>
    Set.Ioc ((i : ℝ) / (2 * (k n : ℝ))) (((i : ℝ) + 1) / (2 * (k n : ℝ)))
  let g : ∀ n, Fin (k n) → ℝ → ℝ := fun n i => (I n i).indicator (1 : ℝ → ℝ)
  have hX_meas : ∀ i, Measurable (X i) := fun i => measurable_pi_apply i
  have hX_indep : iIndepFun X μ := iIndepFun_infinitePi fun _ => measurable_id
  have hX_law : ∀ i, μ.map (X i) = P := fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).map_eq
  have hk_ge2 (n : ℕ) : (2 : ℝ) ≤ k n := by
    dsimp [k]; exact_mod_cast (by omega : 2 ≤ Nat.sqrt n + 2)
  have hkn_pos (n : ℕ) : (0 : ℝ) < k n := by linarith [hk_ge2 n]
  have ha_pos : ∀ n, 0 < a n := fun n => inv_pos.mpr (hkn_pos n)
  have ha_lim : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp <|
    tendsto_atTop_atTop.2 fun b => by
      obtain ⟨M, hM⟩ := exists_nat_ge b
      exact ⟨M * M, fun n hn =>
        hM.trans (by exact_mod_cast (by have := Nat.le_sqrt.mpr hn; dsimp [k]; omega : M ≤ k n))⟩
  have hg_meas : ∀ n i, Measurable (g n i) := fun _ _ =>
    measurable_one.indicator measurableSet_Ioc
  have hI_disj : ∀ n (i j : Fin (k n)), i ≠ j → Disjoint (I n i) (I n j) := fun n i j hij => by
    rw [Set.disjoint_left]
    intro s hsi hsj
    have hkn := hkn_pos n
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
    · have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      have := div_le_div_of_nonneg_right hij1 (by positivity : 0 ≤ 2 * (k n : ℝ))
      linarith [hsi.2, hsj.1]
    · have hji1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
      have := div_le_div_of_nonneg_right hji1 (by positivity : 0 ≤ 2 * (k n : ℝ))
      linarith [hsj.2, hsi.1]
  have hdisj : ∀ n (i j : Fin (k n)), i ≠ j → P {s | g n i s ≠ 0 ∧ g n j s ≠ 0} = 0 := by
    intro n i j hij
    rw [show {s | g n i s ≠ 0 ∧ g n j s ≠ 0} = ∅ by
      ext s; simp only [g, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hgi hgj
      exact Set.disjoint_left.mp (hI_disj n i j hij)
        (by_contra fun hc => hgi (Set.indicator_of_notMem hc _))
        (by_contra fun hc => hgj (Set.indicator_of_notMem hc _)), measure_empty]
  have hP_I : ∀ n (i : Fin (k n)), P.real (I n i) = a n / 2 := fun n i => by
    have hkn := hkn_pos n
    have hi1_le : (i : ℝ) + 1 ≤ (k n : ℝ) := by exact_mod_cast i.isLt
    have hsub : I n i ⊆ Set.Ioc 0 1 := fun s hs =>
      ⟨lt_of_le_of_lt (by positivity) hs.1,
        hs.2.trans ((div_le_one (by positivity)).mpr (by linarith))⟩
    have hP_eq : P (I n i) = volume (I n i) := by
      dsimp only [P]
      rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one,
        one_mul, Set.inter_eq_left.mpr hsub]
    rw [measureReal_def, hP_eq, Real.volume_Ioc, ENNReal.toReal_ofReal
      (sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity)))]
    dsimp only [a]; field_simp [hkn.ne']; ring
  have hprob : ∀ n, ∑ i : Fin (k n), P.real {s | g n i s ≠ 0} ≤ 1 / 2 := fun n => by
    simp_rw [show ∀ i : Fin (k n), {s | g n i s ≠ 0} = I n i from fun i => by
      ext s; by_cases hs : s ∈ I n i <;> simp [g, hs], hP_I]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [a]; field_simp [(hkn_pos n).ne']; norm_num
  have hr : ∃ r > 0, Tendsto (fun n => a n * (k n : ℝ)) atTop (𝓝 r) :=
    ⟨1, zero_lt_one, by
      rw [show (fun n => a n * (k n : ℝ)) = fun _ => (1 : ℝ) from
        funext fun n => inv_mul_cancel₀ (hkn_pos n).ne']
      exact tendsto_const_nhds⟩
  have hint_g : ∀ n i, ∫ s, g n i s ∂P = a n / 2 := fun n i => by
    dsimp only [g]; rw [integral_indicator_one measurableSet_Ioc, hP_I]
  have hmean : ∃ μ₁ μ₂ : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (k n),
      a n * μ₁ ≤ ∫ s, g n i s ∂P ∧ ∫ s, g n i s ∂P ≤ a n * μ₂ :=
    ⟨1 / 2, 1 / 2, Filter.Eventually.of_forall fun n i => by
      rw [hint_g, mul_comm (a n) (1 / 2), one_div, inv_mul_eq_div]; exact ⟨le_rfl, le_rfl⟩⟩
  have hvar : ∃ σ₁ σ₂ : ℝ, 0 < σ₁ ∧ σ₁ ≤ σ₂ ∧ ∀ᶠ n in atTop, ∀ i : Fin (k n),
      a n * σ₁ ^ 2 ≤ Var[g n i; P] ∧ Var[g n i; P] ≤ a n * σ₂ ^ 2 := by
    refine ⟨1 / 2, 1, by norm_num, by norm_num, Filter.Eventually.of_forall fun n i => ?_⟩
    have hmem2 : MemLp (g n i) 2 P :=
      memLp_of_bounded (a := 0) (b := 1) (Filter.Eventually.of_forall fun s => by
        dsimp only [g]; by_cases hs : s ∈ I n i <;> simp [hs])
        (hg_meas n i).aestronglyMeasurable 2
    rw [variance_eq_sub hmem2,
      show (g n i) ^ 2 = g n i by ext s; dsimp only [Pi.pow_apply, g]; by_cases hs : s ∈ I n i <;>
        simp [hs],
      hint_g]
    have ha_le_half : a n ≤ 1 / 2 := by
      dsimp only [a]; rw [inv_le_iff_one_le_mul₀ (hkn_pos n)]; linarith [hk_ge2 n]
    have hsq1 : (a n / 2) ^ 2 ≤ a n / 4 := by
      have h1 := mul_le_mul_of_nonneg_left ha_le_half (ha_pos n).le
      linarith [(ha_pos n).le, show (a n / 2) ^ 2 = a n * a n / 4 by ring]
    exact ⟨by linarith [hsq1], by linarith [sq_nonneg (a n / 2)]⟩
  have hbdd : ∃ B > 0, ∀ᶠ n in atTop, ∀ i : Fin (k n), ∀ s, |g n i s| ≤ B :=
    ⟨1, zero_lt_one, Filter.Eventually.of_forall fun n i s => by
      dsimp only [g]; by_cases hs : s ∈ I n i <;> simp [hs]⟩
  have hvar_lo : ∃ σ₁ > 0, ∀ᶠ n in atTop, ∀ i : Fin (k n), a n * σ₁ ^ 2 ≤ Var[g n i; P] := by
    obtain ⟨σ₁, _, hσ₁_pos, _, h⟩ := hvar
    exact ⟨σ₁, hσ₁_pos, h.mono fun n hn i => (hn i).1⟩
  exact ⟨P, inferInstance, μ, inferInstance, X, a, k, g, inferInstance, inferInstance,
    hX_meas, hX_indep, hX_law, ha_pos, ha_lim, hg_meas, hdisj, hprob, hr, hmean, hvar, hbdd,
    tendsto_witness_rate1, tendsto_witness_rate2,
    ae_eventually_max_empirical_sub_mean_ge_of_disjoint hX_meas hX_indep hX_law ha_pos ha_lim
      hg_meas hdisj hr hvar_lo hbdd tendsto_witness_rate1 tendsto_witness_rate2⟩

end ProbabilityTheory
