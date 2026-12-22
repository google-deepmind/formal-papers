module

public import PaperLib.Probability.StochasticDifferentialEquation.LipschitzPicard

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.UniformLimit

/-!
# Picard Iteration and $L^2$ Stability for Multidimensional Lipschitz SDEs

Continuing `PaperLib.Probability.StochasticDifferentialEquation.LipschitzPicard`, this module
establishes global existence, $L^2$ continuous dependence on initial data, and concrete Wiener-space
witnesses for autonomous multidimensional Itô stochastic differential equations
$$dX_t = b(X_t)\,dt + \sum_{k \in \kappa} \sigma_k(X_t)\,dB^{(k)}_t$$
in `EuclideanSpace ℝ ι` (`[Fintype ι]`) driven by a finite family `B` (`[Fintype κ]`) of mutually
independent filtered Brownian motions (`ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P`) on
general raw filtrations, under standard Lean axioms:

1. **Global $L^2$ Picard existence**:
   `exists_isStrongSDESolution_of_memLp` constructs a strong solution with square-integrable
   running supremum on `[0, T]` via Picard iteration on raw filtrations.
2. **Gronwall–Doob initial-data stability**:
   `IsStrongSDESolution.memLp_sSup_norm`, `integral_norm_sub_sq_le_of_lipschitz`, and
   `integral_sSup_norm_sub_sq_le_of_lipschitz` establish $L^2$ maximal bounds and continuous
   dependence on square-integrable initial data.
3. **General $\mathcal{F}_0$-measurable initial data**:
   `exists_isStrongSDESolution_of_lipschitz` and `existsUnique_isStrongSDESolution_of_lipschitz`
   remove all moment conditions on `X₀` by countable $\mathcal{F}_0$-partition patching.
4. **Concrete Wiener-space witnesses**:
   `exists_isStrongSDESolution_geometricBrownian` and `exists_not_isStrongSDESolution_wrong_drift`
   give explicit positive and Itô-drift sharpness witnesses on `MultiWienerSpace (Fin 1)`.

## Main declarations

* `ProbabilityTheory.exists_isStrongSDESolution_of_memLp`
* `ProbabilityTheory.IsStrongSDESolution.memLp_sSup_norm`,
  `ProbabilityTheory.integral_norm_sub_sq_le_of_lipschitz`,
  `ProbabilityTheory.integral_sSup_norm_sub_sq_le_of_lipschitz`
* `ProbabilityTheory.exists_isStrongSDESolution_of_lipschitz`,
  `ProbabilityTheory.existsUnique_isStrongSDESolution_of_lipschitz`
* `ProbabilityTheory.exists_isStrongSDESolution_geometricBrownian`,
  `ProbabilityTheory.exists_not_isStrongSDESolution_wrong_drift`

## References

* Parul Tiwari, Malavika Smitha, Hammed Olawale Fatoyinbo, *Stochastic Modelling and Analysis of
  Within-Farm Highly Pathogenic Avian Influenza Dynamics in Dairy Cattle*, arXiv:2512.15118
  (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Square-Integrable Picard Iteration and Gronwall–Doob Stability -/

section L2PicardAndStability

private lemma isStronglyPredictable_comp_coord {Ω ι : Type*} [Finite ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hX : IsStronglyPredictable ℱ X)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (i : ι) :
    IsStronglyPredictable ℱ (fun s ω ↦ g (X s ω) i) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.comp hg).comp
    hX.measurable).stronglyMeasurable

private lemma comap_volume_restrict_Ioc_eq_timeMeasure (T : ℝ≥0) :
    (volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ) = timeMeasure T := by
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, timeMeasure_def]

private lemma timeMeasure_eq_restrict_nnvolume (T : ℝ≥0) :
    timeMeasure T = nnvolume.restrict (Ioc 0 T) := by rw [timeMeasure_def, nnvolume_def]

private lemma Continuous.integrableOn_Ioc_nnvolume {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    IntegrableOn f (Ioc 0 t) nnvolume :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma norm_le_sSup_Icc {E : Type*} [SeminormedAddCommGroup E] {u : ℝ≥0 → E}
    (hu : Continuous u) {t T : ℝ≥0} (ht : t ≤ T) : ‖u t‖ ≤ sSup ((fun s ↦ ‖u s‖) '' Icc 0 T) :=
  le_csSup (isCompact_Icc.image (continuous_norm.comp hu)).bddAbove ⟨t, ⟨zero_le, ht⟩, rfl⟩

private lemma setIntegral_Ioc_pow_nnvolume (m : ℕ) (t : ℝ≥0) :
    (∫ s in Ioc 0 t, (s : ℝ) ^ m ∂nnvolume) = (t : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  have hint : (∫ s in Ioc 0 t, (s : ℝ) ^ m ∂nnvolume) = ∫ r in Ioc 0 (t : ℝ), r ^ m ∂volume := by
    change (∫ s, (fun r : ℝ ↦ r ^ m) (s : ℝ) ∂(nnvolume.restrict (Ioc 0 t))) = _
    rw [← timeMeasure_eq_restrict_nnvolume, ← integral_map NNReal.continuous_coe.aemeasurable
      (continuous_pow m).aestronglyMeasurable, map_coe_timeMeasure t]
  rw [hint, ← intervalIntegral.integral_of_le t.coe_nonneg, integral_pow]
  push_cast; simp [zero_pow (Nat.succ_ne_zero m)]

private lemma gronwall_Ioc_nnvolume {g : ℝ≥0 → ℝ} {T : ℝ≥0} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hg_nn : ∀ t ≤ T, 0 ≤ g t) (hg_int : IntegrableOn g (Ioc 0 T) nnvolume)
    (hstep : ∀ t ≤ T, g t ≤ A + C * ∫ s in Ioc 0 t, g s ∂nnvolume) :
    ∀ t ≤ T, g t ≤ A * Real.exp (C * (t : ℝ)) := by
  let K : ℝ := A + C * ∫ s in Ioc 0 T, g s ∂nnvolume
  have hK_le : ∀ t ≤ T, g t ≤ K := fun t ht ↦
    (hstep t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_left (setIntegral_mono_set hg_int
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs ↦ hg_nn s hs.2))
      (Ioc_subset_Ioc_right ht).eventuallySubset) hC) A)
  have hiter : ∀ (m : ℕ) ⦃t : ℝ≥0⦄, t ≤ T →
      g t ≤ A * (∑ k ∈ Finset.range m, (C * (t : ℝ)) ^ k / (k.factorial : ℝ)) +
        K * ((C * (t : ℝ)) ^ m / (m.factorial : ℝ)) := by
    intro m; induction m with
    | zero => intro t ht; simpa using hK_le t ht
    | succ m ih =>
      intro t ht
      let P_m : ℝ≥0 → ℝ := fun s ↦
        A * (∑ k ∈ Finset.range m, (C * (s : ℝ)) ^ k / (k.factorial : ℝ)) +
          K * ((C * (s : ℝ)) ^ m / (m.factorial : ℝ))
      have hmono : (∫ s in Ioc 0 t, g s ∂nnvolume) ≤ ∫ s in Ioc 0 t, P_m s ∂nnvolume :=
        setIntegral_mono_on (hg_int.mono_set (Ioc_subset_Ioc_right ht))
          ((by fun_prop : Continuous P_m).integrableOn_Ioc_nnvolume t) measurableSet_Ioc
          fun s hs ↦ ih (hs.2.trans ht)
      have hterm : ∀ k : ℕ, (∫ s in Ioc 0 t, (C * (s : ℝ)) ^ k / (k.factorial : ℝ) ∂nnvolume) =
          C ^ k / (k.factorial : ℝ) * ((t : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := fun k ↦ by
        rw [show (fun s : ℝ≥0 ↦ (C * (s : ℝ)) ^ k / (k.factorial : ℝ)) =
          fun s : ℝ≥0 ↦ (C ^ k / (k.factorial : ℝ)) * (s : ℝ) ^ k by ext s; rw [mul_pow]; ring,
          integral_const_mul, setIntegral_Ioc_pow_nnvolume]
      have hint_Pm : (∫ s in Ioc 0 t, P_m s ∂nnvolume) =
          A * (∑ k ∈ Finset.range m,
            C ^ k / (k.factorial : ℝ) * ((t : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) +
          K * (C ^ m / (m.factorial : ℝ) * ((t : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ))) := by
        have h1 : IntegrableOn
            (fun s : ℝ≥0 ↦ ∑ k ∈ Finset.range m, (C * (s : ℝ)) ^ k / (k.factorial : ℝ))
            (Ioc 0 t) nnvolume := (by fun_prop : Continuous _).integrableOn_Ioc_nnvolume t
        have h2 : IntegrableOn (fun s : ℝ≥0 ↦ (C * (s : ℝ)) ^ m / (m.factorial : ℝ))
            (Ioc 0 t) nnvolume := (by fun_prop : Continuous _).integrableOn_Ioc_nnvolume t
        simp only [P_m]; rw [integral_add (h1.const_mul A) (h2.const_mul K), integral_const_mul,
          integral_const_mul, hterm m, integral_finsetSum (Finset.range m) fun k _ ↦
            (by fun_prop : Continuous _).integrableOn_Ioc_nnvolume t]
        congr 2; exact Finset.sum_congr rfl fun k _ ↦ hterm k
      have hfac : ∀ k : ℕ,
          C * (C ^ k / (k.factorial : ℝ) * ((t : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
            (C * (t : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ) := fun k ↦ by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ']; ring
      have hsum_eq : C * (∑ k ∈ Finset.range m,
          C ^ k / (k.factorial : ℝ) * ((t : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
          ∑ k ∈ Finset.range m, (C * (t : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hfac k
      refine ((hstep t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_left hmono hC) A)).trans_eq
        ?_
      rw [hint_Pm, Finset.sum_range_succ', mul_add, mul_left_comm C A _, hsum_eq,
        mul_left_comm C K _, hfac m]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; ring
  intro t ht
  have htend : Tendsto (fun m : ℕ ↦ A * Real.exp (C * (t : ℝ)) +
      K * ((C * (t : ℝ)) ^ m / (m.factorial : ℝ))) atTop (𝓝 (A * Real.exp (C * (t : ℝ)))) := by
    simpa using tendsto_const_nhds.add
      ((FloorSemiring.tendsto_pow_div_factorial_atTop (C * (t : ℝ))).const_mul K)
  exact ge_of_tendsto' htend fun m ↦ (hiter m ht).trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg hC t.coe_nonneg) m) hA)
    le_rfl)

private lemma sq_setIntegral_Ioc_le_of_integrableOn {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : IntegrableOn f (Ioc 0 t) nnvolume)
    (hf2 : IntegrableOn (fun s ↦ (f s) ^ 2) (Ioc 0 t) nnvolume) :
    (∫ s in Ioc 0 t, f s ∂nnvolume) ^ 2 ≤ (t : ℝ) * ∫ s in Ioc 0 t, (f s) ^ 2 ∂nnvolume := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
  let I : ℝ := ∫ s in Ioc 0 t, f s ∂nnvolume; let c : ℝ := I / (t : ℝ)
  have hnonneg : 0 ≤ ∫ s in Ioc 0 t, (f s - c) ^ 2 ∂nnvolume := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : (∫ s in Ioc 0 t, (f s - c) ^ 2 ∂nnvolume) =
      ((∫ s in Ioc 0 t, (f s) ^ 2 ∂nnvolume) - (2 * c) * I) + (t : ℝ) * c ^ 2 := by
    have hs_i : IntegrableOn (fun s ↦ (f s) ^ 2 - (2 * c) * f s) (Ioc 0 t) nnvolume :=
      hf2.sub (hf.const_mul (2 * c))
    rw [setIntegral_congr_fun measurableSet_Ioc (fun s _ ↦ show (f s - c) ^ 2 =
        ((f s) ^ 2 - (2 * c) * f s) + c ^ 2 by ring),
      integral_add hs_i (integrableOn_const (C := c ^ 2) (by simp)),
      integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul, setIntegral_const,
      smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
  rw [h1] at hnonneg
  have halg : (t : ℝ) * ((2 * c) * I - (t : ℝ) * c ^ 2) = I ^ 2 := by
    dsimp only [c]; field_simp [ht_pos.ne']; ring
  nlinarith [mul_nonneg ht_pos.le hnonneg]

private lemma euclidean_norm_sq_eq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i : ι, (x i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma ae_prod_timeMeasure_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (T : ℝ≥0) : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ≤ T :=
  QuasiMeasurePreserving.ae (p := fun s : ℝ≥0 ↦ s ≤ T) Measure.quasiMeasurePreserving_fst <| by
    rw [timeMeasure_eq_restrict_nnvolume]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun _ hs ↦ hs.2)

private lemma aestronglyMeasurable_uncurry_of_isStronglyProgressive {Ω E : Type*}
    [TopologicalSpace E] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {U : ℝ≥0 → Ω → E} (hprog : IsStronglyProgressive ℱ U)
    (T : ℝ≥0) : AEStronglyMeasurable (Function.uncurry U) ((timeMeasure T).prod P) := by
  let clip : ℝ≥0 × Ω → Iic T × Ω := fun p ↦ (⟨min p.1 T, min_le_right _ _⟩, p.2)
  have hclip : @Measurable (ℝ≥0 × Ω) (Iic T × Ω) inferInstance
      (@Prod.instMeasurableSpace (Iic T) Ω inferInstance (ℱ T)) clip :=
    @Measurable.prodMk (ℝ≥0 × Ω) inferInstance (Iic T) Ω inferInstance (ℱ T) _ _
      ((measurable_fst.min measurable_const).subtype_mk) (measurable_snd.mono le_rfl (ℱ.le T))
  have hsm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ U (clip p).1.val (clip p).2) :=
    (hprog T).comp_measurable hclip
  refine hsm.aestronglyMeasurable.congr ((ae_prod_timeMeasure_le P T).mono fun p hp ↦ ?_)
  dsimp only [clip, Function.uncurry]; rw [min_eq_left hp]

private lemma integral_sq_indepMultiIto_eq {Ω κ : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {H : κ → ℝ≥0 → Ω → ℝ} (hH : ∀ k, BrownianIntegrable ℱ P (H k)) (t : ℝ≥0) :
    ∫ ω, (indepMultiIto hB H t ω) ^ 2 ∂P =
      ∑ k : κ, ∫ s in Ioc 0 t, (∫ ω, (H k s ω) ^ 2 ∂P) ∂nnvolume := by
  have := hB.isProbabilityMeasure
  rw [hB.integral_sq_indepMultiIto hc hH t]
  have hH2 : ∀ k : κ, Integrable (fun p : ℝ≥0 × Ω ↦ (H k p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
    fun k ↦ by
      have hmem := (hH k).memLp t; rw [comap_volume_restrict_Ioc_eq_timeMeasure t] at hmem
      exact hmem.integrable_sq
  rw [show multiItoQuadVar H t = fun ω ↦ ∑ k : κ, itoQuadVar (H k) t ω by
      ext; simp [multiItoQuadVar_apply],
    integral_finsetSum Finset.univ fun k _ ↦ by
      simpa only [itoQuadVar_def, timeMeasure_eq_restrict_nnvolume] using
        (hH2 k).integral_prod_right]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa only [itoQuadVar_apply, timeMeasure_eq_restrict_nnvolume] using
      (integral_prod_symm _ (hH2 k)).symm.trans (integral_prod _ (hH2 k))

private lemma sum_sq_setIntegral_Ioc_le {ι : Type*} [Fintype ι] {d : ι → ℝ≥0 → ℝ} {z : ℝ≥0 → ℝ}
    {T t : ℝ≥0} {c : ℝ} (ht : t ≤ T) (hc : 0 ≤ c) (hz_nn : ∀ s, 0 ≤ z s)
    (hz_int : IntegrableOn z (Ioc 0 t) nnvolume)
    (hd_int : ∀ i, IntegrableOn (d i) (Ioc 0 t) nnvolume)
    (hpt : ∀ s, ∑ i : ι, (d i s) ^ 2 ≤ c * z s) :
    (∑ i : ι, (∫ s in Ioc 0 t, d i s ∂nnvolume) ^ 2) ≤
      (T : ℝ) * c * ∫ s in Ioc 0 t, z s ∂nnvolume := by
  have hd2 : ∀ i, IntegrableOn (fun s ↦ (d i s) ^ 2) (Ioc 0 t) nnvolume := fun i ↦
    (hz_int.const_mul c).mono' ((hd_int i).aestronglyMeasurable.pow 2) (.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg (d j s)) (Finset.mem_univ i)).trans (hpt s))
  refine (Finset.sum_le_sum fun i _ ↦
    sq_setIntegral_Ioc_le_of_integrableOn (hd_int i) (hd2 i)).trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun i _ ↦ hd2 i]
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrable_finsetSum Finset.univ fun i _ ↦ hd2 i) (hz_int.const_mul c)
    measurableSet_Ioc fun s _ ↦ hpt s) t.coe_nonneg).trans ?_
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht)
    (mul_nonneg hc (integral_nonneg hz_nn))

private lemma sum_integral_sq_indepMultiIto_le {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {G : ι → κ → ℝ≥0 → Ω → ℝ} (hG_bi : ∀ i k, BrownianIntegrable ℱ P (G i k))
    {Z : ℝ≥0 → Ω → ℝ} (hZ_eval : ∀ s, Integrable (Z s) P) {T t : ℝ≥0} (ht : t ≤ T)
    (hg_int : IntegrableOn (fun s ↦ ∫ ω, Z s ω ∂P) (Ioc 0 T) nnvolume) {c : ℝ}
    (hpt : ∀ᵐ ω ∂P, ∀ s k, ∑ i : ι, (G i k s ω) ^ 2 ≤ c * Z s ω) :
    (∑ i : ι, ∫ ω, (indepMultiIto hB (G i) t ω) ^ 2 ∂P) ≤
      (Fintype.card κ : ℝ) * c * ∫ s in Ioc 0 t, (∫ ω, Z s ω ∂P) ∂nnvolume := by
  have := hB.isProbabilityMeasure
  simp_rw [integral_sq_indepMultiIto_eq hB hc (fun k ↦ hG_bi _ k) t]; rw [Finset.sum_comm]
  refine (Finset.sum_le_sum
    (g := fun _ : κ ↦ c * ∫ s in Ioc 0 t, (∫ ω, Z s ω ∂P) ∂nnvolume) fun k _ ↦ ?_).trans_eq
    (by simp [mul_assoc])
  have hk_int : ∀ i : ι, IntegrableOn (fun s ↦ ∫ ω, (G i k s ω) ^ 2 ∂P) (Ioc 0 t) nnvolume :=
    fun i ↦ by
      have hmem := (hG_bi i k).memLp t; rw [comap_volume_restrict_Ioc_eq_timeMeasure t] at hmem
      rw [IntegrableOn, ← timeMeasure_eq_restrict_nnvolume]
      exact hmem.integrable_sq.integral_prod_left
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hk_int i, ← integral_const_mul]
  refine setIntegral_mono_on (integrable_finsetSum Finset.univ fun i _ ↦ hk_int i)
    ((hg_int.mono_set (Ioc_subset_Ioc_right ht)).const_mul c) measurableSet_Ioc fun s _ ↦ ?_
  have hG2_ω : ∀ i : ι, Integrable (fun ω ↦ (G i k s ω) ^ 2) P := fun i ↦
    ((hZ_eval s).const_mul c).mono'
      ((((hG_bi i k).isStronglyPredictable.stronglyAdapted s).mono
        (ℱ.le s)).aestronglyMeasurable.pow 2)
      (hpt.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg (G j k s ω))
          (Finset.mem_univ i)).trans (hω s k))
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hG2_ω i, ← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hG2_ω i)
    ((hZ_eval s).const_mul c) (hpt.mono fun ω hω ↦ hω s k)

private lemma isStronglyPredictable_toLp {Ω ι : Type*} [Finite ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {f : ι → ℝ≥0 → Ω → ℝ} (hf : ∀ i, IsStronglyPredictable ℱ (f i)) :
    IsStronglyPredictable ℱ (fun t ω ↦ WithLp.toLp 2 fun i ↦ f i t ω) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (hf i).measurable)).stronglyMeasurable

private lemma aestronglyMeasurable_toLp {Ω ι : Type*} [Finite ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i, AEStronglyMeasurable (f i) P) :
    AEStronglyMeasurable (fun ω ↦ WithLp.toLp 2 fun i ↦ f i ω) P :=
  ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ (hf i).aemeasurable)).aestronglyMeasurable

private lemma aestronglyMeasurable_sSup_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : ℝ≥0 → Ω → ℝ} (hf_m : ∀ t, Measurable (f t))
    (hf_c : ∀ᵐ ω ∂P, Continuous (fun t ↦ f t ω)) (T : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun t ↦ f t ω) '' Icc 0 T)) P := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ≥0) T)
  let _ : Countable D := hD_cnt.to_subtype
  obtain ⟨d0, _, hd0⟩ := hD_dense.inter_open_nonempty univ isOpen_univ
    ⟨⟨0, ⟨le_rfl, zero_le⟩⟩, trivial⟩
  let _ : Nonempty D := ⟨⟨d0, hd0⟩⟩
  refine (Measurable.iSup fun d : D ↦
      hf_m d.val.val).stronglyMeasurable.aestronglyMeasurable.congr
    (hf_c.mono fun ω hc ↦ ?_)
  have hc_sub : Continuous (fun x : Icc (0 : ℝ≥0) T ↦ f x.val ω) := hc.comp continuous_subtypeVal
  have hbdd : BddAbove ((fun t ↦ f t ω) '' Icc 0 T) := (isCompact_Icc.image hc).bddAbove
  have hbdd_D : BddAbove (range fun d : D ↦ f d.val.val ω) :=
    ⟨sSup ((fun t ↦ f t ω) '' Icc 0 T),
      by rintro _ ⟨d, rfl⟩; exact le_csSup hbdd ⟨d.val.val, d.val.property, rfl⟩⟩
  refine le_antisymm (ciSup_le fun d ↦ le_csSup hbdd ⟨d.val.val, d.val.property, rfl⟩)
    (csSup_le ⟨f 0 ω, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_)
  rintro _ ⟨t, ht, rfl⟩; refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨x, hx_gt, hxD⟩ := hD_dense.inter_open_nonempty _
    (hc_sub.isOpen_preimage (Ioi (f t ω - ε)) isOpen_Ioi) ⟨⟨t, ht⟩, by simp [hε]⟩
  linarith [le_ciSup hbdd_D ⟨x, hxD⟩, mem_Ioi.mp hx_gt]

private lemma memLp_finsetSum {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_prod_of_memLp_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] {g : β → ℝ} (hg : MemLp g 2 ν) :
    MemLp (fun p : α × β ↦ g p.2) 2 (μ.prod ν) :=
  (memLp_two_iff_integrable_sq (f := fun p : α × β ↦ g p.2)
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mpr
    (by simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hg.integrable_sq)

private lemma memLp_two_norm_sq_eq {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {P : Measure Ω} {f : Ω → E} (hf : MemLp f 2 P) :
    ((eLpNorm f 2 P).toReal) ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  have h := hf.norm_toLp_sq; rwa [Lp.norm_toLp] at h

private lemma integral_add3 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f₁ f₂ f₃ : Ω → ℝ} (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) :
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω) ∂P = ∫ ω, f₁ ω ∂P + ∫ ω, f₂ ω ∂P + ∫ ω, f₃ ω ∂P :=
  (integral_add (f := fun ω ↦ f₁ ω + f₂ ω) (h₁.add h₂) h₃).trans (by rw [integral_add h₁ h₂])

private lemma meas_ge_le_ofReal_inv_sq_mul_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ f ω} ≤ ENNReal.ofReal ((ε ^ 2)⁻¹ * ∫ ω, (f ω) ^ 2 ∂P) := by
  have hmarkov := mul_meas_ge_le_lintegral₀
    (hf.aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal (ENNReal.ofReal (ε ^ 2))
  dsimp only [Pi.pow_apply] at hmarkov
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (.of_forall fun _ ↦ sq_nonneg _)] at hmarkov
  have hmul := mul_le_mul_right hmarkov (ENNReal.ofReal ((ε ^ 2)⁻¹))
  have hinv : ENNReal.ofReal ((ε ^ 2)⁻¹) * ENNReal.ofReal (ε ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [← mul_assoc, hinv, one_mul, ← ENNReal.ofReal_mul (by positivity)] at hmul
  exact (measure_mono fun _ hω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hω 2)).trans hmul

private structure IsL2MaxProcess {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) : Prop where
  pred : IsStronglyPredictable ℱ X
  ae_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)
  memLp_sup : ∀ T : ℝ≥0, MemLp (fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)) 2 P

private lemma IsL2MaxProcess.memLp_eval {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsL2MaxProcess ℱ P X) (t : ℝ≥0) : MemLp (X t) 2 P :=
  (hX.memLp_sup t).mono' (((hX.pred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable)
    (hX.ae_cont.mono fun _ hcX ↦ le_csSup
      (isCompact_Icc.image (continuous_norm.comp hcX)).bddAbove ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩)

private lemma IsL2MaxProcess.brownianIntegrable_lipschitz {Ω ι : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hX : IsL2MaxProcess ℱ P X) {L : ℝ≥0}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : LipschitzWith L g) (i : ι) :
    BrownianIntegrable ℱ P (fun s ω ↦ g (X s ω) i) := by
  have hp := isStronglyPredictable_comp_coord hX.pred hg.continuous.measurable i
  refine ⟨hp, fun T ↦ ?_⟩; rw [comap_volume_restrict_Ioc_eq_timeMeasure T]
  refine (memLp_prod_of_memLp_snd ((memLp_const ‖g 0‖).add
    ((hX.memLp_sup T).const_mul (L : ℝ)))).mono'
    (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
  filter_upwards [QuasiMeasurePreserving.ae (p := fun s : ℝ≥0 ↦ s ≤ T)
      Measure.quasiMeasurePreserving_fst (by rw [timeMeasure_eq_restrict_nnvolume]; exact
        (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun _ hs ↦ hs.2)),
    QuasiMeasurePreserving.ae (p := fun ω : Ω ↦ Continuous (fun u ↦ X u ω))
      Measure.quasiMeasurePreserving_snd hX.ae_cont] with p hp1 hcX
  have hsup := le_csSup (isCompact_Icc.image (continuous_norm.comp hcX)).bddAbove
    ⟨p.1, ⟨zero_le, hp1⟩, rfl⟩
  have hd : ‖g (X p.1 p.2) - g 0‖ ≤ (L : ℝ) * ‖X p.1 p.2‖ := by
    simpa [dist_eq_norm] using hg.dist_le_mul (X p.1 p.2) 0
  exact (PiLp.norm_apply_le _ i).trans ((by linarith [norm_sub_norm_le (g (X p.1 p.2)) (g 0)] :
    ‖g (X p.1 p.2)‖ ≤ ‖g 0‖ + (L : ℝ) * ‖X p.1 p.2‖).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hsup L.coe_nonneg) _))

private def picardStep {Ω ι κ : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X₀ : Ω → EuclideanSpace ℝ ι)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ X₀ ω i + (∫ s in Ioc 0 t, b (X s ω) i ∂nnvolume) +
    indepMultiIto hB (fun k s ω' ↦ σ k (X s ω') i) t ω

private lemma picardStep_isL2MaxProcess {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {L : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : LipschitzWith L b) (hσ : ∀ k, LipschitzWith L (σ k)) {X₀ : Ω → EuclideanSpace ℝ ι}
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hX : IsL2MaxProcess ℱ P X) :
    IsL2MaxProcess ℱ P (picardStep hB b σ X₀ X) := by
  have := hB.isProbabilityMeasure
  have hbi : ∀ i k, BrownianIntegrable ℱ P (fun s ω ↦ σ k (X s ω) i) :=
    fun i k ↦ hX.brownianIntegrable_lipschitz (hσ k) i
  have hX₀_i : ∀ i : ι, IsStronglyPredictable ℱ (fun _ ω ↦ X₀ ω i) := fun i ↦
    ((locallyBrownianIntegrable_const_iff (P := P)).mpr (by
      let _ : MeasurableSpace Ω := ℱ 0
      exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp_stronglyMeasurable
        hX₀_meas)).isStronglyPredictable
  have hpred : IsStronglyPredictable ℱ (picardStep hB b σ X₀ X) :=
    isStronglyPredictable_toLp fun i ↦ ((hX₀_i i).add (isStronglyPredictable_integral_Ioc
      (isStronglyPredictable_comp_coord hX.pred hb.continuous.measurable i))).add
      (hB.isStronglyPredictable_indepMultiIto hc (hbi i))
  have hae_c : ∀ᵐ ω ∂P, Continuous (fun t ↦ picardStep hB b σ X₀ X t ω) := by
    filter_upwards [hX.ae_cont, ae_all_iff.mpr fun i : ι ↦
      hB.ae_continuous_indepMultiIto hc (hbi i)] with ω hcX hcM
    refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    have hb_c := (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp (hb.continuous.comp hcX)
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable fun T ↦
      (hb_c.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)).add
      (hcM i)
  refine ⟨hpred, hae_c, fun T ↦ ?_⟩
  let S_X : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ ‖X u ω‖) '' Icc 0 T)
  let M_sup : ι → Ω → ℝ := fun i ω ↦
    sSup ((fun s ↦ |indepMultiIto hB (fun k u ω' ↦ σ k (X u ω') i) s ω|) '' Icc 0 T)
  refine (memLp_finsetSum Finset.univ fun i _ ↦
      ((hX₀_lp.norm.add (((memLp_const ‖b 0‖).add
        ((hX.memLp_sup T).const_mul (L : ℝ))).const_mul (T : ℝ))).add
        ((hB.martingale_indepMultiIto hc (hbi i)).memLp_sSup_abs_Icc
          (hB.ae_continuous_indepMultiIto hc (hbi i)) T
          (hB.memLp_indepMultiIto hc (hbi i) T)))).mono'
    (aestronglyMeasurable_sSup_Icc
      (fun t ↦ (((hpred.stronglyAdapted t).mono (ℱ.le t)).norm).measurable)
      (hae_c.mono fun _ hcP ↦ continuous_norm.comp hcP) T) ?_
  filter_upwards [hX.ae_cont, hae_c, ae_all_iff.mpr fun i : ι ↦
    hB.ae_continuous_indepMultiIto hc (hbi i)] with ω hcX hcP hcM
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity))]
  refine csSup_le ⟨‖picardStep hB b σ X₀ X 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have hl2_l1 : ‖picardStep hB b σ X₀ X t ω‖ ≤ ∑ i : ι, |picardStep hB b σ X₀ X t ω i| := by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [euclidean_norm_sq_eq]
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i : ι ↦ |picardStep hB b σ X₀ X t ω i|) fun _ _ ↦ abs_nonneg _
  refine hl2_l1.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  let Cω : ℝ := ‖b 0‖ + (L : ℝ) * S_X ω
  have hC_nn : 0 ≤ Cω := add_nonneg (norm_nonneg _)
    (mul_nonneg L.coe_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity)))
  have h2 : |∫ s in Ioc 0 t, b (X s ω) i ∂nnvolume| ≤ (T : ℝ) * Cω := by
    have hpt : ∀ s ∈ Ioc 0 t, ‖b (X s ω) i‖ ≤ Cω := fun s hs ↦ by
      have hsX := le_csSup (isCompact_Icc.image (continuous_norm.comp hcX)).bddAbove
        ⟨s, ⟨zero_le, hs.2.trans ht.2⟩, rfl⟩
      have hd : ‖b (X s ω) - b 0‖ ≤ (L : ℝ) * ‖X s ω‖ := by
        simpa [dist_eq_norm] using hb.dist_le_mul (X s ω) 0
      exact (PiLp.norm_apply_le _ i).trans ((by linarith [norm_sub_norm_le (b (X s ω)) (b 0)] :
        ‖b (X s ω)‖ ≤ ‖b 0‖ + (L : ℝ) * ‖X s ω‖).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hsX L.coe_nonneg) _))
    have hle := norm_setIntegral_le_of_norm_le_const (C := Cω)
      (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) hpt
    rw [Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, Real.norm_eq_abs] at hle
    exact (by linarith : |∫ s in Ioc 0 t, b (X s ω) i ∂nnvolume| ≤ (t : ℝ) * Cω).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht.2) hC_nn)
  have h1 : |X₀ ω i| ≤ ‖X₀ ω‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X₀ ω) i
  have h3 : |indepMultiIto hB (fun k u ω' ↦ σ k (X u ω') i) t ω| ≤ M_sup i ω :=
    le_csSup (isCompact_Icc.image (continuous_abs.comp (hcM i))).bddAbove ⟨t, ht, rfl⟩
  have htri : |X₀ ω i + (∫ s in Ioc 0 t, b (X s ω) i ∂nnvolume) +
      indepMultiIto hB (fun k u ω' ↦ σ k (X u ω') i) t ω| ≤ |X₀ ω i| +
      |∫ s in Ioc 0 t, b (X s ω) i ∂nnvolume| +
      |indepMultiIto hB (fun k u ω' ↦ σ k (X u ω') i) t ω| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  dsimp only [picardStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cω, S_X, M_sup] at *; linarith

private lemma picardStep_diff_bounds {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {L : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : LipschitzWith L b) (hσ : ∀ k, LipschitzWith L (σ k))
    {X₀ Y₀ : Ω → EuclideanSpace ℝ ι} (hX₀_lp : MemLp X₀ 2 P) (hY₀_lp : MemLp Y₀ 2 P)
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hX : IsL2MaxProcess ℱ P X)
    (hY : IsL2MaxProcess ℱ P Y) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ ∫ ω, ‖X s ω - Y s ω‖ ^ 2 ∂P) (Ioc 0 T) nnvolume ∧
    (∀ t ≤ T, ∫ ω, ‖picardStep hB b σ X₀ X t ω - picardStep hB b σ Y₀ Y t ω‖ ^ 2 ∂P ≤
      3 * (∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P) + 3 * ((T : ℝ) + Fintype.card κ) * (L : ℝ) ^ 2 *
        ∫ s in Ioc 0 t, (∫ ω, ‖X s ω - Y s ω‖ ^ 2 ∂P) ∂nnvolume) ∧
    (∫ ω, (sSup ((fun t ↦ ‖picardStep hB b σ X₀ X t ω -
        picardStep hB b σ Y₀ Y t ω‖) '' Icc 0 T)) ^ 2 ∂P ≤
      3 * (∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P) + 3 * ((T : ℝ) + 4 * Fintype.card κ) * (L : ℝ) ^ 2 *
        ∫ s in Ioc 0 T, (∫ ω, ‖X s ω - Y s ω‖ ^ 2 ∂P) ∂nnvolume) := by
  have := hB.isProbabilityMeasure
  let Z : ℝ≥0 → Ω → ℝ := fun s ω ↦ ‖X s ω - Y s ω‖ ^ 2
  have hZ_eval : ∀ s : ℝ≥0, Integrable (Z s) P :=
    fun s ↦ ((hX.memLp_eval s).sub (hY.memLp_eval s)).norm.integrable_sq
  have hZ_prod : ∀ U : ℝ≥0, Integrable (Function.uncurry Z) ((timeMeasure U).prod P) := fun U ↦ by
    refine ((memLp_prod_of_memLp_snd ((hX.memLp_sup U).add (hY.memLp_sup U))).mono'
      ((aestronglyMeasurable_uncurry_of_isStronglyProgressive hX.pred.isStronglyProgressive U).sub
        (aestronglyMeasurable_uncurry_of_isStronglyProgressive
          hY.pred.isStronglyProgressive U)) ?_).norm.integrable_sq
    filter_upwards [QuasiMeasurePreserving.ae (p := fun s : ℝ≥0 ↦ s ≤ U)
        Measure.quasiMeasurePreserving_fst (by rw [timeMeasure_eq_restrict_nnvolume]; exact
          (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun _ hs ↦ hs.2)),
      QuasiMeasurePreserving.ae
        (p := fun ω : Ω ↦ Continuous (fun u ↦ X u ω) ∧ Continuous (fun u ↦ Y u ω))
        Measure.quasiMeasurePreserving_snd (hX.ae_cont.and hY.ae_cont)] with p hp1 ⟨hcX, hcY⟩
    exact (norm_sub_le _ _).trans (add_le_add
      (le_csSup (isCompact_Icc.image (continuous_norm.comp hcX)).bddAbove
        ⟨p.1, ⟨zero_le, hp1⟩, rfl⟩)
      (le_csSup (isCompact_Icc.image (continuous_norm.comp hcY)).bddAbove
        ⟨p.1, ⟨zero_le, hp1⟩, rfl⟩))
  have hg_int : IntegrableOn (fun s ↦ ∫ ω, Z s ω ∂P) (Ioc 0 T) nnvolume := by
    rw [IntegrableOn, ← timeMeasure_eq_restrict_nnvolume]; exact (hZ_prod T).integral_prod_left
  let G : ι → κ → ℝ≥0 → Ω → ℝ := fun i k s ω ↦ σ k (X s ω) i - σ k (Y s ω) i
  have hbiX : ∀ i k, BrownianIntegrable ℱ P (fun s ω ↦ σ k (X s ω) i) :=
    fun i k ↦ hX.brownianIntegrable_lipschitz (hσ k) i
  have hbiY : ∀ i k, BrownianIntegrable ℱ P (fun s ω ↦ σ k (Y s ω) i) :=
    fun i k ↦ hY.brownianIntegrable_lipschitz (hσ k) i
  have hG_bi : ∀ i k, BrownianIntegrable ℱ P (G i k) := fun i k ↦ (hbiX i k).sub (hbiY i k)
  have hito_sub : ∀ i : ι,
      (fun t ω ↦ indepMultiIto hB (fun k s ω' ↦ σ k (X s ω') i) t ω -
        indepMultiIto hB (fun k s ω' ↦ σ k (Y s ω') i) t ω) ≡ᵐ[P] indepMultiIto hB (G i) :=
    fun i ↦ by
      filter_upwards [hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc (hbiX i),
        hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc (hbiY i),
        hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc (hG_bi i), ae_all_iff.mpr fun k : κ ↦
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_sub_indist (hc k)
            (hbiX i k).locallyBrownianIntegrable (hbiY i k).locallyBrownianIntegrable]
        with ω h1 h2 h3 hsub t
      rw [← h1 t, ← h2 t, ← h3 t]; simp only [multiLocalItoIntegral_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (hsub k t).symm
  have hito_bound : ∀ t ≤ T, (∑ i : ι, ∫ ω, (indepMultiIto hB (G i) t ω) ^ 2 ∂P) ≤
      (Fintype.card κ : ℝ) * (L : ℝ) ^ 2 * ∫ s in Ioc 0 t, (∫ ω, Z s ω ∂P) ∂nnvolume :=
    fun t ht ↦ sum_integral_sq_indepMultiIto_le hB hc hG_bi hZ_eval ht hg_int
      (.of_forall fun ω s k ↦ by
        have hlip : ‖σ k (X s ω) - σ k (Y s ω)‖ ≤ (L : ℝ) * ‖X s ω - Y s ω‖ := by
          simpa [dist_eq_norm] using (hσ k).dist_le_mul (X s ω) (Y s ω)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        rwa [mul_pow, euclidean_norm_sq_eq] at hsq)
  have hfub : ∀ t : ℝ≥0, (∫ ω, (∫ s in Ioc 0 t, Z s ω ∂nnvolume) ∂P) =
      ∫ s in Ioc 0 t, (∫ ω, Z s ω ∂P) ∂nnvolume := fun t ↦ by
    simpa only [Function.uncurry, timeMeasure_eq_restrict_nnvolume] using
      (integral_prod_symm _ (hZ_prod t)).symm.trans (integral_prod _ (hZ_prod t))
  have hpt_all : ∀ᵐ ω ∂P, ∀ t ≤ T,
      ‖picardStep hB b σ X₀ X t ω - picardStep hB b σ Y₀ Y t ω‖ ^ 2 ≤ 3 * ‖X₀ ω - Y₀ ω‖ ^ 2 +
        3 * (T : ℝ) * (L : ℝ) ^ 2 * (∫ s in Ioc 0 t, Z s ω ∂nnvolume) +
        3 * ∑ i : ι, (indepMultiIto hB (G i) t ω) ^ 2 := by
    filter_upwards [hX.ae_cont, hY.ae_cont, ae_all_iff.mpr hito_sub] with ω hcX hcY hsub t ht
    have hZi : IntegrableOn (fun s ↦ Z s ω) (Ioc 0 t) nnvolume :=
      ((((hcX.sub hcY).norm).pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hb_i : ∀ {U : ℝ≥0 → EuclideanSpace ℝ ι}, Continuous U → ∀ i : ι,
        IntegrableOn (fun s ↦ b (U s) i) (Ioc 0 t) nnvolume := fun hcU i ↦
      (((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp
        (hb.continuous.comp hcU)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hcs := sum_sq_setIntegral_Ioc_le (d := fun i s ↦ b (X s ω) i - b (Y s ω) i)
      (z := fun s ↦ Z s ω) ht (sq_nonneg (L : ℝ)) (fun _ ↦ sq_nonneg _) hZi
      (fun i ↦ (hb_i hcX i).sub (hb_i hcY i)) fun s ↦ by
        have hlip : ‖b (X s ω) - b (Y s ω)‖ ≤ (L : ℝ) * ‖X s ω - Y s ω‖ := by
          simpa [dist_eq_norm] using hb.dist_le_mul (X s ω) (Y s ω)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        rwa [mul_pow, euclidean_norm_sq_eq] at hsq
    have hcoord : ∀ i : ι, (picardStep hB b σ X₀ X t ω i - picardStep hB b σ Y₀ Y t ω i) ^ 2 ≤
        3 * (X₀ ω i - Y₀ ω i) ^ 2 +
          3 * (∫ s in Ioc 0 t, (b (X s ω) i - b (Y s ω) i) ∂nnvolume) ^ 2 +
          3 * (indepMultiIto hB (G i) t ω) ^ 2 := fun i ↦ by
      have heq_i : picardStep hB b σ X₀ X t ω i - picardStep hB b σ Y₀ Y t ω i =
          (X₀ ω i - Y₀ ω i) + (∫ s in Ioc 0 t, (b (X s ω) i - b (Y s ω) i) ∂nnvolume) +
            indepMultiIto hB (G i) t ω := by
        have hsub_b := integral_sub (hb_i hcX i) (hb_i hcY i); have hsub_m := hsub i t
        dsimp only [picardStep]; linarith
      rw [heq_i]
      let u := X₀ ω i - Y₀ ω i; let v := ∫ s in Ioc 0 t, (b (X s ω) i - b (Y s ω) i) ∂nnvolume
      let w := indepMultiIto hB (G i) t ω
      nlinarith [sq_nonneg (u - v), sq_nonneg (u - w), sq_nonneg (v - w)]
    rw [euclidean_norm_sq_eq]
    refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans ?_
    have h0_sq : ∑ i : ι, (X₀ ω i - Y₀ ω i) ^ 2 = ‖X₀ ω - Y₀ ω‖ ^ 2 :=
      (euclidean_norm_sq_eq (X₀ ω - Y₀ ω)).symm
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, h0_sq]
    linarith
  have h0_int : Integrable (fun ω ↦ ‖X₀ ω - Y₀ ω‖ ^ 2) P := (hX₀_lp.sub hY₀_lp).norm.integrable_sq
  have hZ_ω_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ ∫ s in Ioc 0 t, Z s ω ∂nnvolume) P := fun t ↦ by
    simpa only [Function.uncurry, timeMeasure_eq_restrict_nnvolume] using
      (hZ_prod t).integral_prod_right
  refine ⟨hg_int, fun t ht ↦ ?_, ?_⟩
  · have hM_int : ∀ i : ι, Integrable (fun ω ↦ (indepMultiIto hB (G i) t ω) ^ 2) P := fun i ↦
      (hB.memLp_indepMultiIto hc (hG_bi i) t).integrable_sq
    have h_aem : ∀ {U₀ : Ω → EuclideanSpace ℝ ι} {U : ℝ≥0 → Ω → EuclideanSpace ℝ ι},
        MemLp U₀ 2 P → IsL2MaxProcess ℱ P U →
        (∀ i k, BrownianIntegrable ℱ P (fun s ω ↦ σ k (U s ω) i)) →
        AEStronglyMeasurable (picardStep hB b σ U₀ U t) P := fun hU₀ hU hbiU ↦
      aestronglyMeasurable_toLp fun i ↦
        (((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp_aestronglyMeasurable
          hU₀.aestronglyMeasurable).add
          (((isStronglyPredictable_integral_Ioc (isStronglyPredictable_comp_coord hU.pred
            hb.continuous.measurable i)).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable).add
          (hB.memLp_indepMultiIto hc (hbiU i) t).aestronglyMeasurable
    have hrhs_int : Integrable (fun ω ↦ 3 * ‖X₀ ω - Y₀ ω‖ ^ 2 +
        3 * (T : ℝ) * (L : ℝ) ^ 2 * (∫ s in Ioc 0 t, Z s ω ∂nnvolume) +
        3 * ∑ i : ι, (indepMultiIto hB (G i) t ω) ^ 2) P :=
      ((h0_int.const_mul 3).add ((hZ_ω_int t).const_mul _)).add
        ((integrable_finsetSum Finset.univ fun i _ ↦ hM_int i).const_mul 3)
    have hlhs_int := hrhs_int.mono' (((h_aem hX₀_lp hX hbiX).sub (h_aem hY₀_lp hY hbiY)).norm.pow 2)
      (hpt_all.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω t ht)
    refine (integral_mono_ae hlhs_int hrhs_int (hpt_all.mono fun _ hω ↦ hω t ht)).trans ?_
    rw [integral_add3 (h0_int.const_mul 3) ((hZ_ω_int t).const_mul _)
      ((integrable_finsetSum Finset.univ fun i _ ↦ hM_int i).const_mul 3),
      integral_const_mul, integral_const_mul, integral_const_mul, hfub t,
      integral_finsetSum Finset.univ fun i _ ↦ hM_int i]
    linarith [hito_bound t ht]
  · let M_sup : ι → Ω → ℝ := fun i ω ↦
      sSup ((fun u ↦ |indepMultiIto hB (G i) u ω|) '' Icc 0 T)
    have hMsup_int : ∀ i : ι, Integrable (fun ω ↦ (M_sup i ω) ^ 2) P := fun i ↦
      ((hB.martingale_indepMultiIto hc (hG_bi i)).memLp_sSup_abs_Icc
        (hB.ae_continuous_indepMultiIto hc (hG_bi i)) T
        (hB.memLp_indepMultiIto hc (hG_bi i) T)).integrable_sq
    have hdoob : ∀ i : ι,
        ∫ ω, (M_sup i ω) ^ 2 ∂P ≤ 4 * ∫ ω, (indepMultiIto hB (G i) T ω) ^ 2 ∂P := fun i ↦
      (hB.martingale_indepMultiIto hc (hG_bi i)).integral_sq_sSup_abs_Icc_le
        (hB.ae_continuous_indepMultiIto hc (hG_bi i)) T
        (hB.memLp_indepMultiIto hc (hG_bi i) T)
    let R : Ω → ℝ := fun ω ↦ 3 * ‖X₀ ω - Y₀ ω‖ ^ 2 +
      3 * (T : ℝ) * (L : ℝ) ^ 2 * (∫ s in Ioc 0 T, Z s ω ∂nnvolume) + 3 * ∑ i : ι, (M_sup i ω) ^ 2
    have hR_int : Integrable R P := ((h0_int.const_mul 3).add ((hZ_ω_int T).const_mul _)).add
      ((integrable_finsetSum Finset.univ fun i _ ↦ hMsup_int i).const_mul 3)
    have hsup_le_R : ∀ᵐ ω ∂P, (sSup ((fun t ↦ ‖picardStep hB b σ X₀ X t ω -
        picardStep hB b σ Y₀ Y t ω‖) '' Icc 0 T)) ^ 2 ≤ R ω := by
      filter_upwards [hpt_all, hX.ae_cont, hY.ae_cont, ae_all_iff.mpr fun i : ι ↦
        hB.ae_continuous_indepMultiIto hc (hG_bi i)] with ω hpt hcX hcY hcM
      have hZi : IntegrableOn (fun s ↦ Z s ω) (Ioc 0 T) nnvolume :=
        ((((hcX.sub hcY).norm).pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      have hR_nn : 0 ≤ R ω := add_nonneg (add_nonneg (by positivity)
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hle_sqrt : sSup ((fun t ↦ ‖picardStep hB b σ X₀ X t ω -
          picardStep hB b σ Y₀ Y t ω‖) '' Icc 0 T) ≤ Real.sqrt (R ω) := by
        refine csSup_le ⟨‖picardStep hB b σ X₀ X 0 ω - picardStep hB b σ Y₀ Y 0 ω‖,
          0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
        rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [← Real.sqrt_sq (norm_nonneg _)]
        refine Real.sqrt_le_sqrt ((hpt t ht.2).trans ?_)
        have h1 := setIntegral_mono_set hZi
          ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun _ _ ↦ sq_nonneg _))
          (Ioc_subset_Ioc_right ht.2).eventuallySubset
        have h2 : ∑ i : ι, (indepMultiIto hB (G i) t ω) ^ 2 ≤ ∑ i : ι, (M_sup i ω) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (indepMultiIto hB (G i) t ω)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (le_csSup (isCompact_Icc.image (continuous_abs.comp (hcM i))).bddAbove ⟨t, ht, rfl⟩) 2
        dsimp only [R]; have hTL : 0 ≤ 3 * (T : ℝ) * (L : ℝ) ^ 2 := by positivity
        nlinarith
      exact (pow_le_pow_left₀ (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity))
        hle_sqrt 2).trans (by rw [Real.sq_sqrt hR_nn])
    by_cases hsup_int : Integrable (fun ω ↦ (sSup ((fun t ↦ ‖picardStep hB b σ X₀ X t ω -
        picardStep hB b σ Y₀ Y t ω‖) '' Icc 0 T)) ^ 2) P
    · refine (integral_mono_ae hsup_int hR_int hsup_le_R).trans ?_
      dsimp only [R]
      rw [integral_add3 (h0_int.const_mul 3) ((hZ_ω_int T).const_mul _)
        ((integrable_finsetSum Finset.univ fun i _ ↦ hMsup_int i).const_mul 3),
        integral_const_mul, integral_const_mul, integral_const_mul, hfub T,
        integral_finsetSum Finset.univ fun i _ ↦ hMsup_int i]
      have hsum_doob : ∑ i : ι, ∫ ω, (M_sup i ω) ^ 2 ∂P ≤
          4 * ∑ i : ι, ∫ ω, (indepMultiIto hB (G i) T ω) ^ 2 ∂P := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hdoob i
      linarith [hsum_doob, hito_bound T le_rfl]
    · rw [integral_undef hsup_int]
      exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))

/-- **Global `L²` Picard existence and maximal moment bound**: for globally `L`-Lipschitz drift
`b` and diffusions `σ k` and any `ℱ 0`-strongly measurable initial random vector `X₀ ∈ L²(P)`,
there exists a strong SDE solution `X` on the raw filtration `ℱ` whose running supremum on `[0, T]`
belongs to `L²(P)` for every `T : ℝ≥0`. -/
theorem exists_isStrongSDESolution_of_memLp
    {Ω ι κ : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {L : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : LipschitzWith L b) (hσ : ∀ k, LipschitzWith L (σ k)) {X₀ : Ω → EuclideanSpace ℝ ι}
    (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι, IsStrongSDESolution hB b σ X₀ X ∧
      ∀ T : ℝ≥0, MemLp (fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)) 2 P := by
  have := hB.isProbabilityMeasure
  let XIter : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ ι :=
    Nat.rec (fun _ ω ↦ X₀ ω) (fun _ Xn ↦ picardStep hB b σ X₀ Xn)
  have hIter_max : ∀ n, IsL2MaxProcess ℱ P (XIter n) := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨isStronglyPredictable_toLp fun i ↦ ((locallyBrownianIntegrable_const_iff (P := P)).mpr
        (by let _ : MeasurableSpace Ω := ℱ 0
            exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp_stronglyMeasurable
              hX₀_meas)).isStronglyPredictable, .of_forall fun _ ↦ continuous_const, fun T ↦ ?_⟩
      change MemLp (fun ω ↦ sSup ((fun _ : ℝ≥0 ↦ ‖X₀ ω‖) '' Icc 0 T)) 2 P
      rw [show (fun ω ↦ sSup ((fun _ : ℝ≥0 ↦ ‖X₀ ω‖) '' Icc 0 T)) = fun ω ↦ ‖X₀ ω‖ by
        ext ω; rw [(nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T)).image_const, csSup_singleton]]
      exact hX₀_lp.norm
    | succ _ ih => exact picardStep_isL2MaxProcess hB hc hb hσ hX₀_meas hX₀_lp ih
  let Δ : ℝ≥0 → ℕ → Ω → ℝ := fun T n ω ↦
    sSup ((fun t ↦ ‖XIter (n + 1) t ω - XIter n t ω‖) '' Icc 0 T)
  have hΔ_nn : ∀ T n ω, 0 ≤ Δ T n ω :=
    fun _ _ _ ↦ Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity)
  have hΔ_lp : ∀ T n, MemLp (Δ T n) 2 P := fun T n ↦ by
    refine (((hIter_max (n + 1)).memLp_sup T).add ((hIter_max n).memLp_sup T)).mono'
      (aestronglyMeasurable_sSup_Icc
        (fun t ↦ ((((hIter_max (n + 1)).pred.stronglyAdapted t).mono (ℱ.le t)).sub
          (((hIter_max n).pred.stronglyAdapted t).mono (ℱ.le t))).norm.measurable)
        (((hIter_max (n + 1)).ae_cont.and (hIter_max n).ae_cont).mono fun _ ⟨hc1, hc2⟩ ↦
          continuous_norm.comp (hc1.sub hc2)) T) ?_
    filter_upwards [(hIter_max (n + 1)).ae_cont, (hIter_max n).ae_cont] with ω hc1 hc2
    rw [Real.norm_eq_abs, abs_of_nonneg (hΔ_nn T n ω)]
    refine csSup_le ⟨‖XIter (n + 1) 0 ω - XIter n 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add
      (le_csSup (isCompact_Icc.image (continuous_norm.comp hc1)).bddAbove ⟨t, ht, rfl⟩)
      (le_csSup (isCompact_Icc.image (continuous_norm.comp hc2)).bddAbove ⟨t, ht, rfl⟩))
  have hΔ_est : ∀ T : ℝ≥0, (Summable fun n ↦ (4 : ℝ) ^ n * ∫ ω, (Δ T n ω) ^ 2 ∂P) ∧
      (Summable fun n ↦ (eLpNorm (Δ T n) 2 P).toReal) := fun T ↦ by
    let C₁ : ℝ := 3 * ((T : ℝ) + Fintype.card κ) * (L : ℝ) ^ 2
    let C₂ : ℝ := 3 * ((T : ℝ) + 4 * Fintype.card κ) * (L : ℝ) ^ 2
    let M₀ : ℝ := ∫ ω, (Δ T 0 ω) ^ 2 ∂P
    have hC₁_nn : 0 ≤ C₁ := by positivity
    have hC₂_nn : 0 ≤ C₂ := by positivity
    have hint_fac : ∀ (n : ℕ) {t : ℝ≥0} (ht : t ≤ T),
        (∀ s ∈ Ioc 0 t, ∫ ω, ‖XIter (n + 1) s ω - XIter n s ω‖ ^ 2 ∂P ≤
          M₀ * ((C₁ * (s : ℝ)) ^ n / (n.factorial : ℝ))) →
        IntegrableOn (fun s ↦ ∫ ω, ‖XIter (n + 1) s ω - XIter n s ω‖ ^ 2 ∂P) (Ioc 0 T) nnvolume →
        (∫ s in Ioc 0 t, (∫ ω, ‖XIter (n + 1) s ω - XIter n s ω‖ ^ 2 ∂P) ∂nnvolume) ≤
          M₀ * C₁ ^ n / (n.factorial : ℝ) * ((t : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) :=
      fun n {_} ht hle hi ↦ (setIntegral_mono_on (hi.mono_set (Ioc_subset_Ioc_right ht))
        (((Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self) measurableSet_Ioc hle).trans_eq <| by
        rw [show (fun s : ℝ≥0 ↦ M₀ * ((C₁ * (s : ℝ)) ^ n / (n.factorial : ℝ))) =
          fun s : ℝ≥0 ↦ (M₀ * C₁ ^ n / (n.factorial : ℝ)) * (s : ℝ) ^ n by
            ext s; rw [mul_pow]; ring, integral_const_mul, setIntegral_Ioc_pow_nnvolume]
    have hpt_fac : ∀ (n : ℕ) ⦃t : ℝ≥0⦄, t ≤ T → ∫ ω, ‖XIter (n + 1) t ω - XIter n t ω‖ ^ 2 ∂P ≤
        M₀ * ((C₁ * (t : ℝ)) ^ n / (n.factorial : ℝ)) := by
      intro n; induction n with
      | zero =>
        intro t ht; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
        refine integral_mono_ae
          (((hIter_max 1).memLp_eval t).sub ((hIter_max 0).memLp_eval t)).norm.integrable_sq
          (hΔ_lp T 0).integrable_sq
          (((hIter_max 1).ae_cont.and (hIter_max 0).ae_cont).mono fun _ ⟨hc1, hc0⟩ ↦
            pow_le_pow_left₀ (norm_nonneg _) (le_csSup
              (isCompact_Icc.image (continuous_norm.comp (hc1.sub hc0))).bddAbove
              ⟨t, ⟨zero_le, ht⟩, rfl⟩) 2)
      | succ n ih =>
        intro t ht
        have hbnds := picardStep_diff_bounds hB hc hb hσ hX₀_lp hX₀_lp
          (hIter_max (n + 1)) (hIter_max n) T
        have hstep := hbnds.2.1 t ht
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          integral_zero, mul_zero, zero_add] at hstep
        refine (hstep.trans (mul_le_mul_of_nonneg_left
          (hint_fac n ht (fun s hs ↦ ih (hs.2.trans ht)) hbnds.1) hC₁_nn)).trans_eq ?_
        rw [Nat.factorial_succ, Nat.cast_mul, mul_pow C₁ (t : ℝ), pow_succ']; ring
    have hΔ_succ : ∀ n : ℕ, ∫ ω, (Δ T (n + 1) ω) ^ 2 ∂P ≤
        (C₂ * M₀ * (T : ℝ)) * ((C₁ * (T : ℝ)) ^ n / (n.factorial : ℝ)) := fun n ↦ by
      have hbnds := picardStep_diff_bounds hB hc hb hσ hX₀_lp hX₀_lp
        (hIter_max (n + 1)) (hIter_max n) T
      have hsup := hbnds.2.2
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero, mul_zero, zero_add] at hsup
      have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun _ ↦ sq_nonneg _
      have hdiv_le : (T : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ (T : ℝ) ^ (n + 1) :=
        div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos n)
      refine (hsup.trans (mul_le_mul_of_nonneg_left
        (hint_fac n le_rfl (fun s hs ↦ hpt_fac n hs.2) hbnds.1) hC₂_nn)).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
          hC₂_nn).trans_eq ?_)
      rw [pow_succ (T : ℝ), mul_pow C₁ (T : ℝ)]; ring
    have hsum_geom_mul : ∀ r : ℝ, 0 ≤ r →
        Summable fun n ↦ r ^ n * ∫ ω, (Δ T n ω) ^ 2 ∂P := fun r hr ↦ by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (pow_nonneg hr _) (integral_nonneg fun _ ↦ sq_nonneg _)) (fun n ↦ ?_)
        ((Real.summable_pow_div_factorial (r * C₁ * (T : ℝ))).mul_left (r * C₂ * M₀ * (T : ℝ)))
      refine (mul_le_mul_of_nonneg_left (hΔ_succ n) (pow_nonneg hr _)).trans_eq ?_
      rw [pow_succ r n, mul_pow C₁ (T : ℝ), mul_pow (r * C₁) (T : ℝ) n, mul_pow r C₁ n]
      ring
    refine ⟨hsum_geom_mul 4 (by norm_num), Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg)
      (fun n ↦ ?_) (summable_geometric_two.add (hsum_geom_mul 2 (by norm_num)))⟩
    have hnorm_sq := memLp_two_norm_sq_eq (hΔ_lp T n)
    simp only [Real.norm_eq_abs, sq_abs] at hnorm_sq
    let a : ℝ := (eLpNorm (Δ T n) 2 P).toReal
    have hhalf : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hsq : 0 ≤ (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * a - 1) ^ 2 := by positivity
    have hexp : (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * a - 1) ^ 2 =
        (1 / 2 : ℝ) ^ n + (2 : ℝ) ^ n * a ^ 2 - 2 * a :=
      (show (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * a - 1) ^ 2 =
        (2 : ℝ) ^ n * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * a ^ 2 -
          2 * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * a + (1 / 2 : ℝ) ^ n by ring).trans
        (by rw [hhalf]; ring)
    have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
    dsimp only [a] at hsq hexp ha_nn; rw [hnorm_sq] at hexp; linarith
  obtain ⟨Y, hY_sa, hY_lim⟩ := exists_stronglyAdapted_tendstoUniformlyOn_of_summable
    (P := P) (u := fun n ↦ (1 / 2 : ℝ) ^ n) (fun n ↦ (hIter_max n).pred.stronglyAdapted)
    (fun n ↦ (hIter_max n).ae_cont) summable_geometric_two fun N ↦ by
      have hterm_le : ∀ n : ℕ,
          P {ω | ∃ t ≤ (N : ℝ≥0), (1 / 2 : ℝ) ^ n < ‖XIter (n + 1) t ω - XIter n t ω‖} ≤
            ENNReal.ofReal ((4 : ℝ) ^ n * ∫ ω, (Δ (N : ℝ≥0) n ω) ^ 2 ∂P) := fun n ↦ by
        have hsub : {ω | ∃ t ≤ (N : ℝ≥0), (1 / 2 : ℝ) ^ n < ‖XIter (n + 1) t ω - XIter n t ω‖} ≤ᵐ[P]
            {ω : Ω | (1 / 2 : ℝ) ^ n ≤ Δ (N : ℝ≥0) n ω} :=
          (((hIter_max (n + 1)).ae_cont.and (hIter_max n).ae_cont).mono
            fun _ ⟨hc1, hc2⟩ ⟨t, ht, hlt⟩ ↦ hlt.le.trans (le_csSup
              (isCompact_Icc.image (continuous_norm.comp (hc1.sub hc2))).bddAbove
              ⟨t, ⟨zero_le, ht⟩, rfl⟩))
        have hm := meas_ge_le_ofReal_inv_sq_mul_integral (hΔ_lp (N : ℝ≥0) n)
          (show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity)
        rw [show (((1 / 2 : ℝ) ^ n) ^ 2)⁻¹ = (4 : ℝ) ^ n by
          rw [pow_right_comm, ← inv_pow]; norm_num] at hm
        exact (measure_mono_ae hsub).trans hm
      refine ne_of_lt ((tsum_le_tsum hterm_le).trans_lt ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ sq_nonneg _)) (hΔ_est (N : ℝ≥0)).1]
      exact ENNReal.ofReal_lt_top
  obtain ⟨X, hX_pred, hXY⟩ := hY_sa.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
    (P := P) (hY_lim.mono fun _ hω ↦ hω.1.isLeftContinuous)
  have hX_lim : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧
      ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t ↦ XIter n t ω) (fun t ↦ X t ω) atTop (Iic T) := by
    filter_upwards [hY_lim, hXY] with ω hω hxy
    rwa [show (fun t ↦ X t ω) = fun t ↦ Y t ω from funext hxy]
  have hX_tail : ∀ (T : ℝ≥0) (n : ℕ),
      MemLp (fun ω ↦ sSup ((fun t ↦ ‖XIter n t ω - X t ω‖) '' Icc 0 T)) 2 P ∧
      ∫ ω, (sSup ((fun t ↦ ‖XIter n t ω - X t ω‖) '' Icc 0 T)) ^ 2 ∂P ≤
        (∑' j : ℕ, (eLpNorm (Δ T (j + n)) 2 P).toReal) ^ 2 := fun T n ↦ by
    let a : ℕ → ℝ := fun j ↦ (eLpNorm (Δ T (j + n)) 2 P).toReal
    have ha_sum : Summable a := (summable_nat_add_iff n).mpr (hΔ_est T).2
    let S_sum : ℝ := ∑' j : ℕ, a j
    have hS_nn : 0 ≤ S_sum := tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg
    let Sm : ℕ → Ω → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, Δ T (j + n) ω
    have hSm_nn : ∀ m ω, 0 ≤ Sm m ω := fun m ω ↦ Finset.sum_nonneg fun j _ ↦ hΔ_nn T (j + n) ω
    have hSm_lp : ∀ m, MemLp (Sm m) 2 P := fun m ↦
      memLp_finsetSum (Finset.range m) fun j _ ↦ hΔ_lp T (j + n)
    have hSm_sq_le : ∀ m, ∫ ω, (Sm m ω) ^ 2 ∂P ≤ S_sum ^ 2 := fun m ↦ by
      have h1 : eLpNorm (∑ j ∈ Finset.range m, Δ T (j + n)) 2 P ≤ ENNReal.ofReal S_sum := by
        refine (eLpNorm_sum_le (p := 2) (by norm_num)).trans ?_
        rw [show ∑ j ∈ Finset.range m, eLpNorm (Δ T (j + n)) 2 P =
            ENNReal.ofReal (∑ j ∈ Finset.range m, a j) by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
          exact Finset.sum_congr rfl fun j _ ↦
            (ENNReal.ofReal_toReal (hΔ_lp T (j + n)).eLpNorm_lt_top.ne).symm]
        exact ENNReal.ofReal_le_ofReal
          (ha_sum.sum_le_tsum (Finset.range m) fun _ _ ↦ ENNReal.toReal_nonneg)
      have h2 := memLp_two_norm_sq_eq (hSm_lp m); simp only [Real.norm_eq_abs, sq_abs] at h2
      have hle_toReal : (eLpNorm (Sm m) 2 P).toReal ≤ S_sum := by
        rw [show Sm m = ∑ j ∈ Finset.range m, Δ T (j + n) by ext ω; simp [Sm]]
        exact (ENNReal.toReal_le_toReal
          (by rw [show ∑ j ∈ Finset.range m, Δ T (j + n) = Sm m by ext ω; simp [Sm]]
              exact (hSm_lp m).eLpNorm_lt_top.ne) ENNReal.ofReal_ne_top).mpr h1 |>.trans_eq
          (ENNReal.toReal_ofReal hS_nn)
      rw [← h2]; exact pow_le_pow_left₀ ENNReal.toReal_nonneg hle_toReal 2
    let err : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ ‖XIter n t ω - X t ω‖) '' Icc 0 T)
    have herr_aem : AEStronglyMeasurable err P := aestronglyMeasurable_sSup_Icc
      (fun t ↦ ((((hIter_max n).pred.stronglyAdapted t).mono (ℱ.le t)).sub
        ((hX_pred.stronglyAdapted t).mono (ℱ.le t))).norm.measurable)
      (((hIter_max n).ae_cont.and hX_lim).mono fun _ ⟨hcn, hcX, _⟩ ↦
        continuous_norm.comp (hcn.sub hcX)) T
    have herr2_lint : ∫⁻ ω, ENNReal.ofReal ((err ω) ^ 2) ∂P ≤ ENNReal.ofReal (S_sum ^ 2) := by
      have hae_le : ∀ᵐ ω ∂P,
          ENNReal.ofReal ((err ω) ^ 2) ≤ ⨆ m : ℕ, ENNReal.ofReal ((Sm m ω) ^ 2) := by
        filter_upwards [(hIter_max n).ae_cont, hX_lim,
          ae_all_iff.mpr fun m : ℕ ↦ (hIter_max m).ae_cont] with ω hcn ⟨hcX, hunif⟩ hcall
        obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
          (nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T))
          (continuous_norm.comp (hcn.sub hcX)).continuousOn
        have herr_le : err ω ≤ ‖XIter n t₀ ω - X t₀ ω‖ :=
          csSup_le ⟨‖XIter n 0 ω - X 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩
            (by rintro _ ⟨t, ht, rfl⟩; exact hmax ht)
        have htend_t : Tendsto
            (fun m : ℕ ↦ ENNReal.ofReal (‖XIter n t₀ ω - XIter (m + n) t₀ ω‖ ^ 2))
            atTop (𝓝 (ENNReal.ofReal (‖XIter n t₀ ω - X t₀ ω‖ ^ 2))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (((tendsto_const_nhds.sub (((hunif T).tendsto_at ht₀.2).comp
              (tendsto_add_atTop_nat n))).norm).pow 2)
        refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
          (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity)) herr_le 2)).trans
          (le_of_tendsto' htend_t fun m ↦ ?_)
        have htel : ‖XIter n t₀ ω - XIter (m + n) t₀ ω‖ ≤ Sm m ω := by
          rw [norm_sub_rev]
          induction m with
          | zero => simp [Sm]
          | succ m ih =>
            have hstep_le : ‖XIter (m + 1 + n) t₀ ω - XIter (m + n) t₀ ω‖ ≤ Δ T (m + n) ω := by
              rw [Nat.add_right_comm m 1 n]
              exact le_csSup (isCompact_Icc.image (continuous_norm.comp
                ((hcall (m + n + 1)).sub (hcall (m + n))))).bddAbove ⟨t₀, ht₀, rfl⟩
            have htri := norm_add_le (XIter (m + 1 + n) t₀ ω - XIter (m + n) t₀ ω)
              (XIter (m + n) t₀ ω - XIter n t₀ ω)
            rw [sub_add_sub_cancel] at htri; dsimp only [Sm] at ih ⊢
            rw [Finset.sum_range_succ]; linarith
        exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) htel 2)).trans
          (le_iSup (fun k ↦ ENNReal.ofReal ((Sm k ω) ^ 2)) m)
      refine (lintegral_mono_ae hae_le).trans ?_
      rw [lintegral_iSup' (f := fun m ω ↦ ENNReal.ofReal ((Sm m ω) ^ 2))
        (fun m ↦ ((hSm_lp m).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal)
        (.of_forall fun ω i j hij ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hSm_nn i ω)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
            fun k _ _ ↦ hΔ_nn T (k + n) ω) 2))]
      refine iSup_le fun m ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hSm_lp m).integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hSm_sq_le m)
    have herr2_int : Integrable (fun ω ↦ (err ω) ^ 2) P := ⟨herr_aem.pow 2,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
        (herr2_lint.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨(memLp_two_iff_integrable_sq herr_aem).mpr herr2_int, ?_⟩
    rwa [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg S_sum),
      ofReal_integral_eq_lintegral_ofReal herr2_int (.of_forall fun _ ↦ sq_nonneg _)]
  have hX_max : IsL2MaxProcess ℱ P X := by
    refine ⟨hX_pred, hX_lim.mono fun _ h ↦ h.1, fun T ↦ (hX₀_lp.norm.add (hX_tail T 0).1).mono'
      (aestronglyMeasurable_sSup_Icc
        (fun t ↦ ((hX_pred.stronglyAdapted t).mono (ℱ.le t)).norm.measurable)
        (hX_lim.mono fun _ h ↦ continuous_norm.comp h.1) T) ?_⟩
    filter_upwards [hX_lim] with ω ⟨hcX, _⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity))]
    refine csSup_le ⟨‖X 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_; rintro _ ⟨t, ht, rfl⟩
    exact (by simpa using norm_sub_le (X₀ ω) (X₀ ω - X t ω) :
      ‖X t ω‖ ≤ ‖X₀ ω‖ + ‖X₀ ω - X t ω‖).trans (add_le_add_right
        (le_csSup (isCompact_Icc.image (continuous_norm.comp (continuous_const.sub hcX))).bddAbove
          ⟨t, ht, rfl⟩) _)
  refine ⟨X, ⟨hX_pred, hX_max.ae_cont, fun i ↦ hX_max.ae_cont.mono fun _ hcX _ ↦
      (((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp
        (hb.continuous.comp hcX)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self,
    fun i k ↦ (hX_max.brownianIntegrable_lipschitz (hσ k) i).locallyBrownianIntegrable,
    fun i ↦ ?_⟩, hX_max.memLp_sup⟩
  have hP_max := picardStep_isL2MaxProcess hB hc hb hσ hX₀_meas hX₀_lp hX_max
  have heq_t : ∀ t : ℝ≥0, X t =ᵐ[P] picardStep hB b σ X₀ X t := fun t ↦ by
    let D_lim : Ω → ℝ := fun ω ↦ ‖X t ω - picardStep hB b σ X₀ X t ω‖ ^ 2
    have hD_int : Integrable D_lim P :=
      ((hX_max.memLp_eval t).sub (hP_max.memLp_eval t)).norm.integrable_sq
    have hint_zero : ∫ ω, D_lim ω ∂P = 0 := by
      let C₁ : ℝ := 3 * ((t : ℝ) + Fintype.card κ) * (L : ℝ) ^ 2
      let tail_sq : ℕ → ℝ := fun n ↦ (∑' j : ℕ, (eLpNorm (Δ t (j + n)) 2 P).toReal) ^ 2
      have htail_zero : Tendsto tail_sq atTop (𝓝 0) := by
        simpa using (tendsto_sum_nat_add fun k ↦ (eLpNorm (Δ t k) 2 P).toReal).pow 2
      have hbound_n : ∀ n : ℕ, ∫ ω, D_lim ω ∂P ≤
          2 * tail_sq (n + 1) + 2 * (C₁ * (t : ℝ)) * tail_sq n := fun n ↦ by
        have hbnds := picardStep_diff_bounds hB hc hb hσ hX₀_lp hX₀_lp (hIter_max n) hX_max t
        have hstep := hbnds.2.1 t le_rfl
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, integral_zero, mul_zero, zero_add] at hstep
        have hpt_le_tail : ∀ m ⦃s : ℝ≥0⦄, s ≤ t →
            ∫ ω, ‖XIter m s ω - X s ω‖ ^ 2 ∂P ≤ tail_sq m := fun m s hs ↦
          (integral_mono_ae
            (((hIter_max m).memLp_eval s).sub (hX_max.memLp_eval s)).norm.integrable_sq
            (hX_tail t m).1.integrable_sq
            (((hIter_max m).ae_cont.and hX_max.ae_cont).mono fun _ ⟨hcm, hcX⟩ ↦
              pow_le_pow_left₀ (norm_nonneg _) (le_csSup (isCompact_Icc.image
                (continuous_norm.comp (hcm.sub hcX))).bddAbove ⟨s, ⟨zero_le, hs⟩, rfl⟩) 2)).trans
            (hX_tail t m).2
        have hint_s : (∫ s in Ioc 0 t, (∫ ω, ‖XIter n s ω - X s ω‖ ^ 2 ∂P) ∂nnvolume) ≤
            (t : ℝ) * tail_sq n := by
          refine (setIntegral_mono_on hbnds.1 (integrableOn_const (C := tail_sq n) (by simp))
            measurableSet_Ioc fun s hs ↦ hpt_le_tail n hs.2).trans_eq ?_
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal]
        have h1_int : Integrable (fun ω ↦ ‖X t ω - XIter (n + 1) t ω‖ ^ 2) P :=
          ((hX_max.memLp_eval t).sub ((hIter_max (n + 1)).memLp_eval t)).norm.integrable_sq
        have h2_int : Integrable (fun ω ↦ ‖XIter (n + 1) t ω - picardStep hB b σ X₀ X t ω‖ ^ 2) P :=
          (((hIter_max (n + 1)).memLp_eval t).sub (hP_max.memLp_eval t)).norm.integrable_sq
        have h1_le : ∫ ω, ‖X t ω - XIter (n + 1) t ω‖ ^ 2 ∂P ≤ tail_sq (n + 1) := by
          simpa only [norm_sub_rev] using hpt_le_tail (n + 1) le_rfl
        have hC₁_nn : 0 ≤ C₁ := by positivity
        refine (integral_mono (g := fun ω ↦ 2 * ‖X t ω - XIter (n + 1) t ω‖ ^ 2 +
            2 * ‖XIter (n + 1) t ω - picardStep hB b σ X₀ X t ω‖ ^ 2) hD_int
          ((h1_int.const_mul 2).add (h2_int.const_mul 2)) fun ω ↦ ?_).trans ?_
        · have htri : ‖X t ω - picardStep hB b σ X₀ X t ω‖ ≤ ‖X t ω - XIter (n + 1) t ω‖ +
              ‖XIter (n + 1) t ω - picardStep hB b σ X₀ X t ω‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (X t ω - XIter (n + 1) t ω)
              (XIter (n + 1) t ω - picardStep hB b σ X₀ X t ω)
          dsimp only [D_lim]
          nlinarith [norm_nonneg (X t ω - picardStep hB b σ X₀ X t ω),
            sq_nonneg (‖X t ω - XIter (n + 1) t ω‖ -
              ‖XIter (n + 1) t ω - picardStep hB b σ X₀ X t ω‖)]
        · rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2), integral_const_mul,
            integral_const_mul]
          linarith [h1_le, hstep.trans (mul_le_mul_of_nonneg_left hint_s hC₁_nn)]
      have htend_rhs : Tendsto
          (fun n ↦ 2 * tail_sq (n + 1) + 2 * (C₁ * (t : ℝ)) * tail_sq n) atTop (𝓝 0) := by
        simpa using ((htail_zero.comp (tendsto_add_atTop_nat 1)).const_mul 2).add
          (htail_zero.const_mul (2 * (C₁ * (t : ℝ))))
      exact le_antisymm (ge_of_tendsto' htend_rhs hbound_n) (integral_nonneg fun _ ↦ sq_nonneg _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun _ ↦ sq_nonneg _) hD_int).mp hint_zero] with ω hω
    simpa only [D_lim, Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] using hω
  filter_upwards [(indist_iff_forall_ae_eq hX_max.ae_cont hP_max.ae_cont).mpr heq_t,
    hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc
      (fun k ↦ hX_max.brownianIntegrable_lipschitz (hσ k) i)] with ω h1 h2 t
  rw [h1 t]; dsimp only [picardStep]; rw [h2 t]

/-- **Running supremum `L²` integrability** for any strong SDE solution with globally `L`-Lipschitz
coefficients and square-integrable initial data `X₀ ∈ L²(P)`. -/
theorem IsStrongSDESolution.memLp_sSup_norm {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P} (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {L : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : LipschitzWith L b) (hσ : ∀ k, LipschitzWith L (σ k))
    {X₀ : Ω → EuclideanSpace ℝ ι} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsStrongSDESolution hB b σ X₀ X) (hX₀_lp : MemLp X₀ 2 P) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)) 2 P := by
  have hX0_ae : X 0 =ᵐ[P] X₀ := hX.zero_ae_eq hc
  obtain ⟨X_pic, hX_pic, hmax_pic⟩ := exists_isStrongSDESolution_of_memLp hB hc hb hσ
    (hX.isStronglyPredictable_X.stronglyAdapted 0) (hX₀_lp.ae_eq hX0_ae.symm)
  refine (hmax_pic T).ae_eq
    ((hX.indist_of_lipschitz hc hb hσ hX_pic hX0_ae.symm).mono fun _ hω ↦ ?_)
  dsimp only; congr 1; exact Set.image_congr fun t _ ↦ by rw [hω t]

private lemma IsStrongSDESolution.toIsL2MaxProcess_and_indist_picardStep
    {Ω ι κ : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) {L : ℝ≥0}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : LipschitzWith L b) (hσ : ∀ k, LipschitzWith L (σ k))
    {X₀ : Ω → EuclideanSpace ℝ ι} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsStrongSDESolution hB b σ X₀ X) (hX₀_lp : MemLp X₀ 2 P) :
    IsL2MaxProcess ℱ P X ∧ X ≡ᵐ[P] picardStep hB b σ X₀ X := by
  have := hB.isProbabilityMeasure
  have hmax : IsL2MaxProcess ℱ P X :=
    ⟨hX.isStronglyPredictable_X, hX.ae_continuous_X, hX.memLp_sSup_norm hc hb hσ hX₀_lp⟩
  refine ⟨hmax, ?_⟩
  filter_upwards [ae_all_iff.mpr hX.eq_indist, ae_all_iff.mpr fun i : ι ↦
    hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc
      (fun k ↦ hmax.brownianIntegrable_lipschitz (hσ k) i)] with ω heq hmi t
  ext i; rw [heq i t, hmi i t]; rfl

/-- **Fixed-time `L²` Gronwall initial-data stability** for strong SDE solutions with globally
`L`-Lipschitz coefficients and `X₀, Y₀ ∈ L²(P)`. -/
theorem integral_norm_sub_sq_le_of_lipschitz {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {L : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : LipschitzWith L b) (hσ : ∀ k, LipschitzWith L (σ k))
    {X₀ Y₀ : Ω → EuclideanSpace ℝ ι} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsStrongSDESolution hB b σ X₀ X) (hY : IsStrongSDESolution hB b σ Y₀ Y)
    (hX₀_lp : MemLp X₀ 2 P) (hY₀_lp : MemLp Y₀ 2 P) {T t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂P ≤
      3 * Real.exp (3 * ((T : ℝ) + Fintype.card κ) * (L : ℝ) ^ 2 * (t : ℝ)) *
        ∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P := by
  obtain ⟨hX_max, hX_eq⟩ := hX.toIsL2MaxProcess_and_indist_picardStep hc hb hσ hX₀_lp
  obtain ⟨hY_max, hY_eq⟩ := hY.toIsL2MaxProcess_and_indist_picardStep hc hb hσ hY₀_lp
  have hbnds := picardStep_diff_bounds hB hc hb hσ hX₀_lp hY₀_lp hX_max hY_max T
  let g : ℝ≥0 → ℝ := fun s ↦ ∫ ω, ‖X s ω - Y s ω‖ ^ 2 ∂P
  have hstep : ∀ s ≤ T, g s ≤ 3 * (∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P) +
      (3 * ((T : ℝ) + Fintype.card κ) * (L : ℝ) ^ 2) * ∫ u in Ioc 0 s, g u ∂nnvolume :=
    fun s hs ↦ by
      rw [show g s = ∫ ω, ‖picardStep hB b σ X₀ X s ω - picardStep hB b σ Y₀ Y s ω‖ ^ 2 ∂P from
        integral_congr_ae ((hX_eq.and hY_eq).mono fun _ ⟨hx, hy⟩ ↦ by dsimp [g]; rw [hx s, hy s])]
      exact hbnds.2.1 s hs
  linarith [gronwall_Ioc_nnvolume (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
    (by positivity) (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbnds.1 hstep t ht]

/-- **Running-supremum Doob maximal `L²` initial-data stability** on `[0, T]` for strong SDE
solutions with globally `L`-Lipschitz coefficients and `X₀, Y₀ ∈ L²(P)`. -/
theorem integral_sSup_norm_sub_sq_le_of_lipschitz {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {L : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : LipschitzWith L b) (hσ : ∀ k, LipschitzWith L (σ k))
    {X₀ Y₀ : Ω → EuclideanSpace ℝ ι} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hX : IsStrongSDESolution hB b σ X₀ X) (hY : IsStrongSDESolution hB b σ Y₀ Y)
    (hX₀_lp : MemLp X₀ 2 P) (hY₀_lp : MemLp Y₀ 2 P) (T : ℝ≥0) :
    ∫ ω, (sSup ((fun t ↦ ‖X t ω - Y t ω‖) '' Icc 0 T)) ^ 2 ∂P ≤
      3 * (1 + 3 * ((T : ℝ) + 4 * Fintype.card κ) * (L : ℝ) ^ 2 * (T : ℝ) *
        Real.exp (3 * ((T : ℝ) + Fintype.card κ) * (L : ℝ) ^ 2 * (T : ℝ))) *
        ∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P := by
  have := hB.isProbabilityMeasure
  obtain ⟨hX_max, hX_eq⟩ := hX.toIsL2MaxProcess_and_indist_picardStep hc hb hσ hX₀_lp
  obtain ⟨hY_max, hY_eq⟩ := hY.toIsL2MaxProcess_and_indist_picardStep hc hb hσ hY₀_lp
  have hbnds := picardStep_diff_bounds hB hc hb hσ hX₀_lp hY₀_lp hX_max hY_max T
  rw [show ∫ ω, (sSup ((fun t ↦ ‖X t ω - Y t ω‖) '' Icc 0 T)) ^ 2 ∂P =
      ∫ ω, (sSup ((fun t ↦ ‖picardStep hB b σ X₀ X t ω -
        picardStep hB b σ Y₀ Y t ω‖) '' Icc 0 T)) ^ 2 ∂P from
    integral_congr_ae ((hX_eq.and hY_eq).mono fun _ ⟨hx, hy⟩ ↦ by
      dsimp only; congr 2; exact Set.image_congr fun t _ ↦ by rw [hx t, hy t])]
  let C₁ : ℝ := 3 * ((T : ℝ) + Fintype.card κ) * (L : ℝ) ^ 2
  let C₂ : ℝ := 3 * ((T : ℝ) + 4 * Fintype.card κ) * (L : ℝ) ^ 2
  let I₀ : ℝ := ∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hint_le : (∫ s in Ioc 0 T, (∫ ω, ‖X s ω - Y s ω‖ ^ 2 ∂P) ∂nnvolume) ≤
      (T : ℝ) * (3 * Real.exp (C₁ * (T : ℝ)) * I₀) :=
    (setIntegral_mono_on hbnds.1
      (integrableOn_const (C := 3 * Real.exp (C₁ * (T : ℝ)) * I₀) (by simp)) measurableSet_Ioc
      fun s hs ↦ (integral_norm_sub_sq_le_of_lipschitz hB hc hb hσ hX hY hX₀_lp hY₀_lp hs.2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hC₁_nn))
          (by positivity)) hI₀_nn)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal])
  exact (hbnds.2.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hint_le hC₂_nn) _)).trans_eq
    (by dsimp only [C₁, C₂, I₀]; ring)

end L2PicardAndStability

/-! ### 6. General `ℱ 0`-Measurable Initial Data Without Moment Conditions -/

/-- **Global strong SDE existence** for arbitrary `ℱ 0`-strongly measurable initial data `X₀`
(with no moment assumption) and globally `L`-Lipschitz drift `b` and diffusions `σ k`. -/
theorem exists_isStrongSDESolution_of_lipschitz {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {L : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : LipschitzWith L b) (hσ : ∀ k, LipschitzWith L (σ k))
    {X₀ : Ω → EuclideanSpace ℝ ι} (hX₀ : StronglyMeasurable[ℱ 0] X₀) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι, IsStrongSDESolution hB b σ X₀ X := by
  classical
  have := hB.isProbabilityMeasure
  let S : ℕ → Set Ω := fun m ↦ {ω | ‖X₀ ω‖ ≤ (m : ℝ)}
  have hS_meas : ∀ m, MeasurableSet[ℱ 0] (S m) := fun _ ↦ by
    let _ : MeasurableSpace Ω := ℱ 0; exact measurableSet_Iic.preimage hX₀.norm.measurable
  choose Y hY using fun m ↦ exists_isStrongSDESolution_of_memLp hB hc hb hσ
    (hX₀.indicator (hS_meas m)) (MemLp.of_bound
      (((hX₀.indicator (hS_meas m)).mono (ℱ.le 0)).aestronglyMeasurable) (m : ℝ) (.of_forall
        fun ω ↦ by by_cases h : ω ∈ S m
                   · simpa [S, indicator_of_mem h] using h
                   · simp [indicator_of_notMem h]))
  let idx : Ω → ℕ := fun ω ↦ ⌈‖X₀ ω‖⌉₊
  let E : ℕ → Set Ω := fun m ↦ {ω | idx ω = m}
  have hE_meas : ∀ m, MeasurableSet[ℱ 0] (E m) := fun m ↦ by
    cases m with
    | zero => rw [show E 0 = S 0 by ext ω; simp [E, idx, S]]; exact hS_meas 0
    | succ m =>
      rw [show E (m + 1) = S (m + 1) \ S m by
        ext ω; simp only [E, S, Set.mem_sdiff, Set.mem_ofPred, ← Nat.ceil_le]
        change idx ω = m + 1 ↔ idx ω ≤ m + 1 ∧ ¬ idx ω ≤ m; omega]
      exact (hS_meas (m + 1)).diff (hS_meas m)
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun t ω ↦ Y (idx ω) t ω
  have hX_pred : IsStronglyPredictable ℱ X := by
    let indE : ℕ → Ω → ℝ := fun m ↦ (E m).indicator 1
    have hindE_p : ∀ m, IsStronglyPredictable ℱ (fun _ ω ↦ indE m ω) := fun m ↦
      ((locallyBrownianIntegrable_const_iff (P := P)).mpr
        (stronglyMeasurable_const.indicator (hE_meas m))).isStronglyPredictable
    let XM : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ ι := fun M t ω ↦
      WithLp.toLp 2 fun i ↦ ∑ m ∈ Finset.range M, indE m ω * Y m t ω i
    have hXM_p : ∀ M, IsStronglyPredictable ℱ (XM M) := fun M ↦ isStronglyPredictable_toLp
      fun i ↦ by
        induction M with
        | zero =>
          rw [show (fun t ω ↦ ∑ m ∈ Finset.range 0, indE m ω * Y m t ω i) = 0 by ext; simp]
          exact stronglyMeasurable_zero
        | succ M ih =>
          rw [show (fun t ω ↦ ∑ m ∈ Finset.range (M + 1), indE m ω * Y m t ω i) = fun t ω ↦
            (∑ m ∈ Finset.range M, indE m ω * Y m t ω i) + indE M ω * Y M t ω i by
              ext; exact Finset.sum_range_succ _ M]
          exact ih.add ((hindE_p M).mul
            (isStronglyPredictable_comp_coord (hY M).1.isStronglyPredictable_X measurable_id i))
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    refine stronglyMeasurable_of_tendsto atTop hXM_p (tendsto_pi_nhds.mpr fun p ↦
      tendsto_atTop_of_eventually_const (i₀ := idx p.2 + 1) fun M hM ↦ ?_)
    ext i; dsimp only [Function.uncurry, XM, X]; rw [Finset.sum_eq_single (idx p.2)]
    · simp [indE, E]
    · intro m _ hm; simp [indE, E, hm.symm]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr hM) hnot
  have hcX : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
    (ae_all_iff.mpr fun m : ℕ ↦ (hY m).1.ae_continuous_X).mono fun ω hω ↦ hω (idx ω)
  have hdX : ∀ i : ι, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ b (X s ω) i) (Ioc 0 T) nnvolume := fun i ↦
    (ae_all_iff.mpr fun m : ℕ ↦ (hY m).1.ae_integrableOn_drift i).mono fun ω hω T ↦ hω (idx ω) T
  have hdiffX : ∀ i k, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ k (X s ω) i) := fun i k ↦
    ⟨isStronglyPredictable_comp_coord hX_pred (hσ k).continuous.measurable i,
      (ae_all_iff.mpr fun m : ℕ ↦
        ((hY m).1.locallyBrownianIntegrable_diff i k).ae_memLp).mono fun ω hω T ↦ hω (idx ω) T⟩
  refine ⟨X, hX_pred, hcX, hdX, hdiffX, fun i ↦ ?_⟩
  have hrhs_c : ∀ᵐ ω ∂P, Continuous (fun t ↦ X₀ ω i + (∫ s in Ioc 0 t, b (X s ω) i ∂nnvolume) +
      multiLocalItoIntegral hB (fun k s ω' ↦ σ k (X s ω') i) t ω) :=
    ((hdX i).and (hB.ae_continuous_multiLocalItoIntegral hc (hdiffX i))).mono fun _ ⟨hd, hm⟩ ↦
      (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hd)).add hm
  refine (indist_iff_forall_ae_eq
    (hcX.mono fun _ hcω ↦ (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp hcω) hrhs_c).mpr
    fun t ↦ ?_
  filter_upwards [ae_all_iff.mpr fun m : ℕ ↦ ((hY m).1.eq_indist i).ae_eq_eval t,
    ae_all_iff.mpr fun m : ℕ ↦ ae_all_iff.mpr fun k : κ ↦
      ((hB.coord_isFilteredPreBrownianReal k).localItoIntegral_sub_indist (hc k)
        (hdiffX i k) ((hY m).1.locallyBrownianIntegrable_diff i k)).ae_eq_eval t,
    ae_all_iff.mpr fun m : ℕ ↦ ae_all_iff.mpr fun k : κ ↦
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_zero_on_event_ae (hc k)
        ((hdiffX i k).sub ((hY m).1.locallyBrownianIntegrable_diff i k)) t] with ω heqY hsub hm0
  let m := idx ω
  have hmi_eq : multiLocalItoIntegral hB (fun k s ω' ↦ σ k (X s ω') i) t ω =
      multiLocalItoIntegral hB (fun k s ω' ↦ σ k (Y m s ω') i) t ω := by
    simp only [multiLocalItoIntegral_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hz := hm0 m k fun _ _ ↦ sub_self _
    have hs := hsub m k; dsimp only [Pi.sub_apply] at hs; linarith
  have hy := heqY m; rw [indicator_of_mem (Nat.le_ceil ‖X₀ ω‖) X₀] at hy
  dsimp only [Function.comp_apply, X]; rw [hy, hmi_eq]

/-- **Global strong SDE existence and pathwise uniqueness** for arbitrary `ℱ 0`-strongly measurable
initial data `X₀` and globally `L`-Lipschitz drift `b` and diffusions `σ k`. -/
theorem existsUnique_isStrongSDESolution_of_lipschitz {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {L : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : LipschitzWith L b) (hσ : ∀ k, LipschitzWith L (σ k))
    {X₀ : Ω → EuclideanSpace ℝ ι} (hX₀ : StronglyMeasurable[ℱ 0] X₀) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι, IsStrongSDESolution hB b σ X₀ X ∧
      ∀ Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι, IsStrongSDESolution hB b σ X₀ Y → Y ≡ᵐ[P] X := by
  obtain ⟨X, hX⟩ := exists_isStrongSDESolution_of_lipschitz hB hc hb hσ hX₀
  exact ⟨X, hX, fun Y hY ↦ hY.indist_of_lipschitz hc hb hσ hX EventuallyEq.rfl⟩

/-! ### 7. Concrete Geometric Brownian Motion and Itô-Drift Sharpness Witnesses -/

private def gbmWiener (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ Real.exp (multiWienerCoord 0 t ω + (t : ℝ) / 2)

private lemma isStrongSDESolution_gbmWiener :
    IsStrongSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 1))
      id (fun _ ↦ id) (fun _ ↦ WithLp.toLp 2 fun _ ↦ 1) gbmWiener := by
  let P₁ := multiWienerMeasure (Fin 1); let ℱ₁ := multiWienerFiltration (Fin 1)
  let W := multiWienerCoord (0 : Fin 1)
  let hW :=
    (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 1)).coord_isFilteredPreBrownianReal 0
  have hcW : ∀ ω, Continuous (fun t ↦ W t ω) := continuous_multiWienerCoord 0
  let Y : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ := fun t ω ↦ W t ω + (t : ℝ) / 2
  have hcY : ∀ ω, Continuous (fun t ↦ Y t ω) :=
    fun ω ↦ (hcW ω).add (NNReal.continuous_coe.div_const 2)
  have hY_pred : IsStronglyPredictable ℱ₁ Y :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun t ↦ by
      let _ : MeasurableSpace _ := ℱ₁ t
      exact ((adapted_multiWienerCoord 0 t).add_const _).stronglyMeasurable) hcY
  have hexp_pred : IsStronglyPredictable ℱ₁ (fun t ω ↦ Real.exp (Y t ω)) := by
    let _ : MeasurableSpace (ℝ≥0 × MultiWienerSpace (Fin 1)) := ℱ₁.predictable
    exact (Real.continuous_exp.measurable.comp hY_pred.measurable).stronglyMeasurable
  have hdiff : ∀ (i k : Fin 1),
      LocallyBrownianIntegrable ℱ₁ P₁ (fun s ω ↦ gbmWiener s ω i) := fun _ _ ↦ by
    refine ⟨hexp_pred, .of_forall fun ω T ↦ ?_⟩; rw [comap_volume_restrict_Ioc_eq_timeMeasure T]
    exact MemLp.of_bound (Real.continuous_exp.comp (hcY ω)).aestronglyMeasurable
      (sSup ((fun s ↦ ‖Real.exp (Y s ω)‖) '' Icc 0 T)) (by
        rw [timeMeasure_eq_restrict_nnvolume]
        exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs ↦
          norm_le_sSup_Icc (Real.continuous_exp.comp (hcY ω)) hs.2))
  refine ⟨isStronglyPredictable_toLp fun _ ↦ hexp_pred, .of_forall fun ω ↦
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ Real.continuous_exp.comp (hcY ω)),
    fun _ ↦ .of_forall fun ω T ↦
      (Real.continuous_exp.comp (hcY ω)).integrableOn_Ioc_nnvolume T, hdiff, fun i ↦ ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have hIic_eq : ∀ {f : ℝ≥0 → ℝ} (t : ℝ≥0),
      ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := fun t ↦ by
    rw [show (Iic t : Set ℝ≥0) = Icc 0 t by ext s; simp]
    exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
  have hY_ito : ∀ᵐ ω ∂P₁, ∀ t : ℝ≥0,
      Y t ω = Y 0 ω + hW.localItoIntegral 1 t ω + ∫ s in Iic t, (1 / 2 : ℝ) ∂nnvolume := by
    filter_upwards [hW.localItoIntegral_one_indist (.of_forall hcW)] with ω h1 t
    rw [h1 t, hIic_eq t, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
      tsub_zero, ENNReal.coe_toReal]
    dsimp only [Y, W]; rw [multiWienerCoord_zero 0 ω, NNReal.coe_zero]; ring
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦
    hW.ito_formula_contDiff_predictable (.of_forall hcW) Real.contDiff_exp hY_pred
      (.of_forall hcY) ((locallyBrownianIntegrable_const_iff (P := P₁)).mpr
        stronglyMeasurable_const)
      (.of_forall fun _ ↦ by
        rw [show (Iic (N : ℝ≥0) : Set ℝ≥0) = Icc 0 (N : ℝ≥0) by ext s; simp]
        exact continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
      (hY_ito.mono fun _ h t _ ↦ h t)] with ω hω t
  obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
  have ht := hω N t (NNReal.coe_le_coe.mp hN)
  simp only [Real.deriv_exp] at ht
  change Real.exp (Y t ω) - Real.exp (Y 0 ω) =
    hW.localItoIntegral (fun s ω' ↦ Real.exp (Y s ω') * 1) t ω +
      ∫ s in Iic t, (Real.exp (Y s ω) * (1 / 2) +
        (1 / 2) * Real.exp (Y s ω) * (1 : ℝ) ^ 2) ∂nnvolume at ht
  rw [hIic_eq t, setIntegral_congr_fun (g := fun s ↦ Real.exp (Y s ω)) measurableSet_Ioc
    fun _ _ ↦ by ring, show Real.exp (Y 0 ω) = 1 by
      dsimp [Y, W]; rw [multiWienerCoord_zero 0 ω]; norm_num] at ht
  dsimp only [gbmWiener, id_eq]; rw [multiLocalItoIntegral_apply, Fin.sum_univ_one]
  change Real.exp (Y t ω) = 1 + (∫ s in Ioc 0 t, Real.exp (Y s ω) ∂nnvolume) +
    hW.localItoIntegral (fun s ω' ↦ Real.exp (Y s ω')) t ω
  simp only [mul_one] at ht; linarith

/-- **Concrete geometric Brownian motion witness**: on nontrivial one-dimensional canonical Wiener
space `MultiWienerSpace (Fin 1)`, `X_t(ω) = exp(W_t(ω) + t / 2)` is a strictly positive strong
solution of `dX_t = X_t dt + X_t dW_t`, `X_0 = 1`. -/
theorem exists_isStrongSDESolution_geometricBrownian :
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1), (∀ t ω, 0 < X t ω 0) ∧
      IsStrongSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 1))
        id (fun _ ↦ id) (fun _ ↦ WithLp.toLp 2 fun _ ↦ 1) X :=
  ⟨gbmWiener, fun _ _ ↦ Real.exp_pos _, isStrongSDESolution_gbmWiener⟩

/-- **Itô-drift sharpness witness**: on `MultiWienerSpace (Fin 1)`, geometric Brownian motion
`exp(W_t + t / 2)` solves `dX_t = X_t dt + X_t dW_t` with `X_0 = 1`, but is **not** a strong
solution for zero drift `b = 0` and the same diffusion `σ_0 = id`. -/
theorem exists_not_isStrongSDESolution_wrong_drift :
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1),
      IsStrongSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 1))
        id (fun _ ↦ id) (fun _ ↦ WithLp.toLp 2 fun _ ↦ 1) X ∧
      ¬ IsStrongSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 1))
        0 (fun _ ↦ id) (fun _ ↦ WithLp.toLp 2 fun _ ↦ 1) X := by
  refine ⟨gbmWiener, isStrongSDESolution_gbmWiener, fun hwrong ↦ ?_⟩
  have hae_zero : ∀ᵐ ω ∂(multiWienerMeasure (Fin 1)),
      ∫ s in Ioc (0 : ℝ≥0) 1, gbmWiener s ω 0 ∂nnvolume = 0 := by
    filter_upwards [(isStrongSDESolution_gbmWiener.eq_indist 0).ae_eq_eval 1,
      (hwrong.eq_indist 0).ae_eq_eval 1] with ω hw1 hw2
    simp only [Pi.zero_apply, WithLp.ofLp_zero, integral_zero, add_zero, id_eq] at hw1 hw2; linarith
  obtain ⟨ω, hω0⟩ := hae_zero.exists
  have hint : IntegrableOn (fun s ↦ gbmWiener s ω 0) (Ioc 0 1) nnvolume :=
    (Real.continuous_exp.comp ((continuous_multiWienerCoord 0 ω).add
      (NNReal.continuous_coe.div_const 2))).integrableOn_Ioc_nnvolume 1
  have hpos : 0 < ∫ s in Ioc (0 : ℝ≥0) 1, gbmWiener s ω 0 ∂nnvolume := by
    dsimp only [gbmWiener] at hint ⊢
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le) hint,
      inter_eq_right.mpr fun _ _ ↦ (Real.exp_pos _).ne', nnvolume_Ioc]; simp
  linarith

end ProbabilityTheory
