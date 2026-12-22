module

public import PaperLib.Statistics.Survival.KaplanMeier.StuteRecursion

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Cdf

/-!
# Envelope Sandwich Bounds for Stute's Kaplan–Meier Prefix Weights

Upper and lower envelope inequalities for Stute's recursive prefix-weight expectation
`stuteEnvelopeU`, culminating in `stuteEnvelopeU_tendsto_bounds`: for independent event and
censoring laws `μX, μY` whose minimum `μZ` has continuous cumulative distribution function,
$1 - G(t)\,H(t)^m \le (1 - G(t))\,\mathbb{E}[\gamma_m(t; \mathbf{X})] \le 1$.

## Main declarations

- `ProbabilityTheory.stutePhi`, `ProbabilityTheory.stuteTheta`: auxiliary envelope kernels
  $\Phi_m(z) = (1 - G(z))(1 - H(z))^m$ and $\Theta_m(t, z) = (G(t) - G(z))(H(t) - H(z))^m$.
- `ProbabilityTheory.stuteEnvelopeU_bounds`: inductive sandwich bound
  $\Phi_m(b) - \Theta_m(t, b) \le (1 - G(t))\,U_m(t, b) \le \Phi_m(b)$ for $b \le t$.
- `ProbabilityTheory.stuteEnvelopeU_tendsto_bounds`: limiting $b \to -\infty$ sandwich bound for the
  untrimmed prefix-weight expectation $\mathbb{E}[\gamma_m(t; \mathbf{X})]$.

## References

* Taiki Miyagawa, Akinori F. Ebihara, *Accurate Evaluation of Quickest Changepoint Detectors via
  Non-parametric Survival Analysis*, arXiv:2605.18798 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Stute envelope kernels and sub-distribution identities -/

section EnvelopeKernels

/-- Upper envelope kernel $\Phi_m(z) = (1 - G(z))(1 - H(z))^m$ in Stute's (1994) inductive bias
estimate. -/
noncomputable def stutePhi (μY μZ : Measure ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  (1 - cdf μY z) * (1 - cdf μZ z) ^ m

/-- Definitional expansion of `stutePhi`. -/
theorem stutePhi_def (μY μZ : Measure ℝ) (m : ℕ) (z : ℝ) :
    stutePhi μY μZ m z = (1 - cdf μY z) * (1 - cdf μZ z) ^ m := by
  rfl

/-- Lower-correction kernel $\Theta_m(t, z) = (G(t) - G(z))(H(t) - H(z))^m$ in Stute's (1994)
inductive bias estimate. -/
noncomputable def stuteTheta (μY μZ : Measure ℝ) (m : ℕ) (t z : ℝ) : ℝ :=
  (cdf μY t - cdf μY z) * (cdf μZ t - cdf μZ z) ^ m

/-- Definitional expansion of `stuteTheta`. -/
theorem stuteTheta_def (μY μZ : Measure ℝ) (m : ℕ) (t z : ℝ) :
    stuteTheta μY μZ m t z = (cdf μY t - cdf μY z) * (cdf μZ t - cdf μZ z) ^ m := by
  rfl

private lemma isProbabilityMeasure_map_min (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] :
    IsProbabilityMeasure ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_fst.min measurable_snd).aemeasurable).mpr
    inferInstance

private lemma nullSingletonClass_of_continuous_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) : NullSingletonClass μ :=
  ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩

private lemma measurable_cdf' (μ : Measure ℝ) : Measurable (fun x : ℝ ↦ (cdf μ x : ℝ)) :=
  (monotone_cdf μ).measurable

private lemma measurable_measure_Ici (μ : Measure ℝ) :
    Measurable fun y : ℝ ↦ μ (Set.Ici y) :=
  Antitone.measurable fun _ _ h ↦ measure_mono (Set.Ici_subset_Ici.mpr h)

private lemma measurable_stutePhi (μY μZ : Measure ℝ) (m : ℕ) :
    Measurable (fun z ↦ stutePhi μY μZ m z) :=
  (measurable_const.sub (measurable_cdf' μY)).mul
    ((measurable_const.sub (measurable_cdf' μZ)).pow_const m)

private lemma measurable_stuteTheta (μY μZ : Measure ℝ) (m : ℕ) (t : ℝ) :
    Measurable (fun z ↦ stuteTheta μY μZ m t z) :=
  (measurable_const.sub (measurable_cdf' μY)).mul
    ((measurable_const.sub (measurable_cdf' μZ)).pow_const m)

private lemma integrableOn_stutePhi_Ioo (μY μZ : Measure ℝ) (m : ℕ) (b t : ℝ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IntegrableOn (fun z ↦ stutePhi μY μZ m z) (Set.Ioo b t) ν :=
  (Integrable.of_bound (measurable_stutePhi μY μZ m).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z ↦ by
      have hY0 : 0 ≤ 1 - cdf μY z := sub_nonneg.mpr (cdf_le_one _ _)
      have hZ0 : 0 ≤ 1 - cdf μZ z := sub_nonneg.mpr (cdf_le_one _ _)
      rw [stutePhi_def, Real.norm_of_nonneg (mul_nonneg hY0 (pow_nonneg hZ0 _))]
      exact Bound.mul_le_one (sub_le_self _ (cdf_nonneg _ _))
        (pow_le_one₀ hZ0 (sub_le_self _ (cdf_nonneg _ _)))
        (Or.inr (pow_nonneg hZ0 _)))).integrableOn

private lemma integrableOn_stuteTheta_Ioo (μY μZ : Measure ℝ) (m : ℕ) (b t : ℝ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IntegrableOn (fun z ↦ stuteTheta μY μZ m t z) (Set.Ioo b t) ν :=
  (Integrable.of_bound (measurable_stuteTheta μY μZ m t).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z ↦ by
      rw [stuteTheta_def, Real.norm_eq_abs, abs_mul, abs_pow]
      have hY1 : |cdf μY t - cdf μY z| ≤ 1 := abs_le.mpr ⟨by
        linarith [cdf_nonneg μY t, cdf_le_one μY z], by
        linarith [cdf_le_one μY t, cdf_nonneg μY z]⟩
      have hZ1 : |cdf μZ t - cdf μZ z| ≤ 1 := abs_le.mpr ⟨by
        linarith [cdf_nonneg μZ t, cdf_le_one μZ z], by
        linarith [cdf_le_one μZ t, cdf_nonneg μZ z]⟩
      exact Bound.mul_le_one hY1 (pow_le_one₀ (abs_nonneg _) hZ1)
        (Or.inr (pow_nonneg (abs_nonneg _) _)))).integrableOn

private lemma measureReal_singleton_mul_one_sub_cdf_eq_zero {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2))) (t : ℝ) :
    μY.real {t} * (1 - cdf μX t) = 0 := by
  let μZ := (μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  have _ : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff hmin.aemeasurable).mpr inferInstance
  have hZ_t : μZ {t} = 0 := (nullSingletonClass_of_continuous_cdf hZ).measure_singleton t
  have hsub : (Set.Ici t) ×ˢ ({t} : Set ℝ) ⊆ (fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' {t} := by
    intro p ⟨h1, h2⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [Set.mem_singleton_iff] at h2; rw [h2, min_eq_right (h2 ▸ h1)]
  have hzero : (μX.prod μY) ((Set.Ici t) ×ˢ ({t} : Set ℝ)) = 0 :=
    le_antisymm ((measure_mono hsub).trans_eq (by
      rwa [← Measure.map_apply hmin (measurableSet_singleton t)])) bot_le
  rw [Measure.prod_prod, mul_eq_zero] at hzero
  rcases hzero with hX0 | hY0
  · have hIoi0 : μX (Set.Ioi t) = 0 :=
      le_antisymm ((measure_mono Set.Ioi_subset_Ici_self).trans_eq hX0) bot_le
    have h1sub : 1 - cdf μX t = 0 := by
      rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.real, hIoi0, ENNReal.toReal_zero]
    rw [h1sub, mul_zero]
  · rw [Measure.real, hY0, ENNReal.toReal_zero, zero_mul]

private lemma ae_measureReal_Ici_eq_one_sub_cdf {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY]
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2))) :
    ∀ᵐ y ∂μY, (μX (Set.Ici y)).toReal = 1 - cdf μX y := by
  let μZ := (μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  have _ : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff hmin.aemeasurable).mpr inferInstance
  have hZ_nsc : NullSingletonClass μZ := nullSingletonClass_of_continuous_cdf hZ
  refine ae_iff.mpr ?_
  let A : Set ℝ := {y : ℝ | μX {y} ≠ 0}
  have hA_cnt : A.Countable := (monotone_cdf μX).countable_not_continuousAt.mono
    (show A ⊆ {y | ¬ ContinuousAt (cdf μX) y} from fun y hy hc ↦
      hy ((Measure.continuousAt_cdf_iff μX y).mp hc))
  have hsub : {y : ℝ | ¬ (μX (Set.Ici y)).toReal = 1 - cdf μX y} ⊆ A := by
    intro y hy; by_contra hyA; apply hy
    rw [show (Set.Ici y) = Set.Ioi y ∪ {y} by ext x; simp [le_iff_lt_or_eq],
      measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_Ioi.mp h1).ne' h2)
        (measurableSet_singleton y),
      not_not.mp hyA, add_zero, ← Measure.real_def, Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hA_null : μY A = 0 := by
    rw [← Set.biUnion_of_singleton A, measure_biUnion_null_iff hA_cnt]
    intro y hy; by_contra hyY
    have hsub_pt : ({y} : Set ℝ) ×ˢ ({y} : Set ℝ) ⊆ (fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' {y} := by
      intro p ⟨h1', h2'⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1' h2' ⊢
      rw [h1', h2', min_self]
    have hzero : (μX.prod μY) (({y} : Set ℝ) ×ˢ ({y} : Set ℝ)) = 0 :=
      le_antisymm ((measure_mono hsub_pt).trans_eq (by
        rw [← Measure.map_apply hmin (measurableSet_singleton y)]
        exact hZ_nsc.measure_singleton y)) bot_le
    rw [Measure.prod_prod, mul_eq_zero] at hzero
    exact hzero.elim hy hyY
  exact measure_mono_null hsub hA_null

private noncomputable def swapProdPiMeasEquivAt (m : ℕ) (j : Fin (m + 1)) :
    (ℝ × (Fin (m + 1) → ℝ)) ≃ᵐ (ℝ × (ℝ × (Fin m → ℝ))) :=
  ((((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j)).trans
    (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := Fin m → ℝ)).symm).trans
    ((MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).prodCongr
      (MeasurableEquiv.refl (Fin m → ℝ)))).trans
    (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := Fin m → ℝ))

private lemma swapProdPiMeasEquivAt_apply (m : ℕ) (j : Fin (m + 1))
    (q : ℝ × (Fin (m + 1) → ℝ)) :
    swapProdPiMeasEquivAt m j q = (q.2 j, (q.1, fun k ↦ q.2 (j.succAbove k))) := rfl

private lemma measurePreserving_swapProdPiMeasEquivAt (μY ν : Measure ℝ)
    [IsProbabilityMeasure μY] [IsProbabilityMeasure ν] (m : ℕ) (j : Fin (m + 1)) :
    MeasurePreserving (swapProdPiMeasEquivAt m j)
      (μY.prod (Measure.pi fun _ : Fin (m + 1) ↦ ν))
      (ν.prod (μY.prod (Measure.pi fun _ : Fin m ↦ ν))) := by
  have h1 := ((MeasurePreserving.id μY).prod
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) j))
  have h2 := (measurePreserving_prodAssoc μY ν (Measure.pi fun _ : Fin m ↦ ν)).symm
  have h3 := (Measure.measurePreserving_swap (μ := μY) (ν := ν)).prod
    (MeasurePreserving.id (Measure.pi fun _ : Fin m ↦ ν))
  have h4 := measurePreserving_prodAssoc ν μY (Measure.pi fun _ : Fin m ↦ ν)
  exact h4.comp (h3.comp (h2.comp h1))

private lemma measurableSet_forall_countable {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (p : ι → α → Prop) (hp : ∀ j, MeasurableSet {a | p j a}) :
    MeasurableSet {a | ∀ j, p j a} := by
  rw [show {a | ∀ j, p j a} = ⋂ j, {a | p j a} from Set.ext fun a ↦ by simp]
  exact MeasurableSet.iInter hp

private lemma measurableSet_forall_ne_countable {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (j : ι) (p : ι → α → Prop) (hp : ∀ j', j' ≠ j → MeasurableSet {a | p j' a}) :
    MeasurableSet {a | ∀ j' ≠ j, p j' a} := by
  rw [show {a | ∀ j' ≠ j, p j' a} = ⋂ j' : {j' : ι // j' ≠ j}, {a | p j'.val a} from
    Set.ext fun a ↦ by simp]
  exact MeasurableSet.iInter fun j' ↦ hp j'.val j'.property

private lemma stute_prod_Ioi_identity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (μY : Measure ℝ) [IsProbabilityMeasure μY]
    (m : ℕ) (b t : ℝ) (hbt : b ≤ t) :
    (1 - cdf μY b) * (1 - cdf ν b) ^ (m + 1) - (1 - cdf μY t) * (1 - cdf ν t) ^ (m + 1) =
      (∫ y in Set.Ioc b t, (1 - cdf ν y) ^ (m + 1) ∂μY) +
      (m + 1 : ℝ) * ∫ z in Set.Ioo b t, (1 - cdf μY z) * (1 - cdf ν z) ^ m ∂ν := by
  let νY : Measure (ℝ × (Fin (m + 1) → ℝ)) := μY.prod (Measure.pi fun _ : Fin (m + 1) ↦ ν)
  have hphi_eq : ∀ u : ℝ, (1 - cdf μY u) * (1 - cdf ν u) ^ (m + 1) =
      νY.real {q : ℝ × (Fin (m + 1) → ℝ) | u < q.1 ∧ ∀ j : Fin (m + 1), u < q.2 j} := fun u ↦ by
    rw [show {q : ℝ × (Fin (m + 1) → ℝ) | u < q.1 ∧ ∀ j : Fin (m + 1), u < q.2 j} =
        (Set.Ioi u) ×ˢ (Set.univ.pi fun _ ↦ Set.Ioi u) by ext q; simp [Set.mem_prod],
      Measure.real_def, Measure.prod_prod, Measure.pi_pi, ENNReal.toReal_mul, ENNReal.toReal_prod,
      Finset.prod_const, Finset.card_fin, ← Measure.real_def, ← Measure.real_def,
      Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf]
  let B_all : Set (ℝ × (Fin (m + 1) → ℝ)) :=
    {q | b < q.1 ∧ (∀ j : Fin (m + 1), b < q.2 j) ∧ ¬ (t < q.1 ∧ ∀ j : Fin (m + 1), t < q.2 j)}
  let E_y : Set (ℝ × (Fin (m + 1) → ℝ)) :=
    {q | b < q.1 ∧ q.1 ≤ t ∧ ∀ j : Fin (m + 1), q.1 < q.2 j}
  let E_z : Fin (m + 1) → Set (ℝ × (Fin (m + 1) → ℝ)) := fun j ↦
    {q | b < q.2 j ∧ q.2 j < t ∧ q.2 j < q.1 ∧ ∀ j' : Fin (m + 1), j' ≠ j → q.2 j < q.2 j'}
  have hq2 : ∀ j : Fin (m + 1), Measurable fun q : ℝ × (Fin (m + 1) → ℝ) ↦ q.2 j :=
    fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hm_gt : ∀ u : ℝ, MeasurableSet {q : ℝ × (Fin (m + 1) → ℝ) | u < q.1 ∧ ∀ j, u < q.2 j} :=
    fun u ↦ (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_forall_countable _ fun j ↦ measurableSet_lt measurable_const (hq2 j))
  have hEym : MeasurableSet E_y :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_forall_countable _ fun j ↦ measurableSet_lt measurable_fst (hq2 j)))
  have hEzm : ∀ j, MeasurableSet (E_z j) := fun j ↦
    (measurableSet_lt measurable_const (hq2 j)).inter
      ((measurableSet_lt (hq2 j) measurable_const).inter
        ((measurableSet_lt (hq2 j) measurable_fst).inter
          (measurableSet_forall_ne_countable j
            (fun j' (q : ℝ × (Fin (m + 1) → ℝ)) ↦ q.2 j < q.2 j')
            fun j' _ ↦ measurableSet_lt (hq2 j) (hq2 j'))))
  have hae_diff : B_all =ᵐ[νY] E_y ∪ ⋃ j : Fin (m + 1), E_z j := by
    have hae_inj : ∀ᵐ q : ℝ × (Fin (m + 1) → ℝ) ∂νY, Function.Injective q.2 := by
      have hp : ∀ j₁ j₂ : Fin (m + 1), j₁ ≠ j₂ →
          ∀ᵐ q : ℝ × (Fin (m + 1) → ℝ) ∂νY, q.2 j₁ ≠ q.2 j₂ := fun j₁ j₂ hne ↦ by
        have hmp := (TauCeti.measurePreserving_eval_pair (μ := fun _ : Fin (m + 1) ↦ ν) hne).comp
          (measurePreserving_snd (μ := μY) (ν := Measure.pi fun _ : Fin (m + 1) ↦ ν))
        have hdiag := prod_measure_diag_eq_zero (μX := ν) (μY := ν)
          fun x ↦ Or.inl (NullSingletonClass.measure_singleton (μ := ν) x)
        have h1 : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p.1 ≠ p.2 := by
          rw [ae_iff]; simpa only [ne_eq, not_not] using hdiag
        exact hmp.quasiMeasurePreserving.ae h1
      filter_upwards [ae_all_iff.mpr fun p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2} ↦
        hp p.val.1 p.val.2 p.property] with q hq j₁ j₂ hij
      by_contra hne; exact hq ⟨(j₁, j₂), hne⟩ hij
    have hae_neq : ∀ᵐ q : ℝ × (Fin (m + 1) → ℝ) ∂νY, ∀ j : Fin (m + 1), q.1 ≠ q.2 j := by
      rw [ae_all_iff]; intro j
      have hmp :=
        (MeasurePreserving.id μY).prod (measurePreserving_eval (fun _ : Fin (m + 1) ↦ ν) j)
      have hdiag := prod_measure_diag_eq_zero (μX := μY) (μY := ν)
        fun x ↦ Or.inr (‹NullSingletonClass ν›.measure_singleton x)
      have h1 : ∀ᵐ p : ℝ × ℝ ∂(μY.prod ν), p.1 ≠ p.2 :=
        ae_iff.mpr (by convert hdiag using 2; ext p; simp)
      exact hmp.quasiMeasurePreserving.ae h1
    have hae_net : ∀ᵐ q : ℝ × (Fin (m + 1) → ℝ) ∂νY, ∀ j : Fin (m + 1), q.2 j ≠ t :=
      measurePreserving_snd.quasiMeasurePreserving.ae (ae_forall_pi_ne (m + 1) t)
    filter_upwards [hae_inj, hae_neq, hae_net] with q hq_inj hq_neq hq_net
    constructor
    · rintro ⟨hb1, hb2, hnot⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q.2
      have hj₀_le : ∀ j', q.2 j₀ ≤ q.2 j' := fun j' ↦ hj₀ ▸ Finset.inf'_le q.2 (Finset.mem_univ j')
      rcases lt_or_gt_of_ne (hq_neq j₀) with hlt | hgt
      · have hq1_le : q.1 ≤ t := by
          by_contra hgt_t; push Not at hgt_t
          exact hnot ⟨hgt_t, fun j' ↦ hgt_t.trans (hlt.trans_le (hj₀_le j'))⟩
        exact Or.inl ⟨hb1, hq1_le, fun j' ↦ hlt.trans_le (hj₀_le j')⟩
      · have hj₀_t : q.2 j₀ < t := by
          by_contra hge_t; push Not at hge_t
          have hgt_t := lt_of_le_of_ne hge_t (hq_net j₀).symm
          exact hnot ⟨hgt_t.trans hgt, fun j' ↦ hgt_t.trans_le (hj₀_le j')⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨j₀, hb2 j₀, hj₀_t, hgt, fun j' hj' ↦
          lt_of_le_of_ne (hj₀_le j') fun heq ↦ hj' (hq_inj heq.symm)⟩)
    · rintro (⟨hb1, hq1, hall⟩ | hmem)
      · exact ⟨hb1, fun j ↦ hb1.trans (hall j), fun ⟨hgt, _⟩ ↦ hq1.not_gt hgt⟩
      · obtain ⟨j, hj1, hj2, hj3, hj4⟩ := Set.mem_iUnion.mp hmem
        refine ⟨hj1.trans hj3, fun j' ↦ ?_, fun ⟨_, hall⟩ ↦ (hall j).not_gt hj2⟩
        rcases eq_or_ne j' j with rfl | hne
        · exact hj1
        · exact hj1.trans (hj4 j' hne)
  have hB_meas_eq : νY.real B_all =
      (1 - cdf μY b) * (1 - cdf ν b) ^ (m + 1) - (1 - cdf μY t) * (1 - cdf ν t) ^ (m + 1) := by
    rw [hphi_eq b, hphi_eq t, Measure.real_def, Measure.real_def, Measure.real_def]
    have hsub : {q : ℝ × (Fin (m + 1) → ℝ) | t < q.1 ∧ ∀ j, t < q.2 j} ⊆
        {q | b < q.1 ∧ ∀ j, b < q.2 j} :=
      fun q ⟨h1, h2⟩ ↦ ⟨hbt.trans_lt h1, fun j ↦ hbt.trans_lt (h2 j)⟩
    rw [show B_all = {q | b < q.1 ∧ ∀ j, b < q.2 j} \ {q | t < q.1 ∧ ∀ j, t < q.2 j} from
        Set.ext fun q ↦ by simp [B_all, and_assoc],
      measure_sdiff hsub (hm_gt t).nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]
  have hB_split : νY.real B_all = νY.real E_y + ∑ j : Fin (m + 1), νY.real (E_z j) := by
    rw [Measure.real, measure_congr hae_diff,
      measure_union (Set.disjoint_iUnion_right.mpr fun j ↦
        Set.disjoint_left.mpr fun _ hy hz ↦ (hy.2.2 j).not_gt hz.2.2.1) (MeasurableSet.iUnion hEzm),
      measure_iUnion (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        (h1.2.2.2 _ hne.symm).not_gt (h2.2.2.2 _ hne)) hEzm,
      tsum_fintype, ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.sum_ne_top.mpr fun _ _ ↦
        measure_ne_top _ _), ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  have hEy_eq : νY.real E_y = ∫ y in Set.Ioc b t, (1 - cdf ν y) ^ (m + 1) ∂μY := by
    have h1 : νY E_y = ∫⁻ y in Set.Ioc b t, ENNReal.ofReal ((1 - cdf ν y) ^ (m + 1)) ∂μY := by
      rw [Measure.prod_apply hEym, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
      by_cases hy : y ∈ Set.Ioc b t
      · rw [Set.indicator_of_mem hy, show Prod.mk y ⁻¹' E_y = Set.univ.pi fun _ ↦ Set.Ioi y by
          ext q; simp only [Set.mem_preimage, E_y, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioi]
          exact ⟨fun h _ ↦ h.2.2 _, fun h ↦ ⟨hy.1, hy.2, h⟩⟩,
          Measure.pi_pi, Finset.prod_const, Finset.card_fin,
          show ν (Set.Ioi y) = ENNReal.ofReal (1 - cdf ν y) by
            rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.real,
              ENNReal.ofReal_toReal (measure_ne_top _ _)],
          ← ENNReal.ofReal_pow (sub_nonneg.mpr (cdf_le_one _ _))]
      · rw [Set.indicator_of_notMem hy, show Prod.mk y ⁻¹' E_y = ∅ by
          ext q; simp only [Set.mem_preimage, E_y, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]; rintro ⟨h1, h2, _⟩; exact hy ⟨h1, h2⟩, measure_empty]
    rw [Measure.real, h1, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun y ↦ pow_nonneg (sub_nonneg.mpr (cdf_le_one _ _)) _)
      ((measurable_const.sub (measurable_cdf' ν)).pow_const _).aestronglyMeasurable]
  have hEz_eq : ∀ j : Fin (m + 1),
      νY.real (E_z j) = ∫ z in Set.Ioo b t, (1 - cdf μY z) * (1 - cdf ν z) ^ m ∂ν := fun j ↦ by
    have hmp := measurePreserving_swapProdPiMeasEquivAt μY ν m j
    have h_ind : νY (E_z j) = ∫⁻ z in Set.Ioo b t,
        ENNReal.ofReal ((1 - cdf μY z) * (1 - cdf ν z) ^ m) ∂ν := by
      let S_z : Set (ℝ × (ℝ × (Fin m → ℝ))) :=
        {r | b < r.1 ∧ r.1 < t ∧ r.1 < r.2.1 ∧ ∀ k : Fin m, r.1 < r.2.2 k}
      have hSm : MeasurableSet S_z :=
        (measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_lt measurable_fst measurable_const).inter
            ((measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
              (measurableSet_forall_countable _ fun k ↦ measurableSet_lt measurable_fst
                ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))))
      have hpre : swapProdPiMeasEquivAt m j ⁻¹' S_z = E_z j := by
        ext q
        simp only [Set.mem_preimage, S_z, E_z, Set.mem_ofPred_eq, swapProdPiMeasEquivAt_apply]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨h1, h2, h3, fun j' hne ↦ ?_⟩
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne; exact h4 k
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨h1, h2, h3, fun k ↦ h4 (j.succAbove k) (Fin.succAbove_ne j k)⟩
      rw [← hpre, hmp.measure_preimage hSm.nullMeasurableSet, Measure.prod_apply hSm,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only
      by_cases hz : z ∈ Set.Ioo b t
      · rw [Set.indicator_of_mem hz,
          show Prod.mk z ⁻¹' S_z = (Set.Ioi z) ×ˢ (Set.univ.pi fun _ : Fin m ↦ Set.Ioi z) by
            ext r; simp only [Set.mem_preimage, S_z, Set.mem_ofPred_eq, Set.mem_prod,
              Set.mem_Ioi, Set.mem_univ_pi]
            exact ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨hz.1, hz.2, h.1, h.2⟩⟩,
          Measure.prod_prod, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
          show μY (Set.Ioi z) = ENNReal.ofReal (1 - cdf μY z) by
            rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.real,
              ENNReal.ofReal_toReal (measure_ne_top _ _)],
          show ν (Set.Ioi z) = ENNReal.ofReal (1 - cdf ν z) by
            rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.real,
              ENNReal.ofReal_toReal (measure_ne_top _ _)],
          ← ENNReal.ofReal_pow (sub_nonneg.mpr (cdf_le_one _ _)),
          ← ENNReal.ofReal_mul (sub_nonneg.mpr (cdf_le_one _ _))]
      · rw [Set.indicator_of_notMem hz, show Prod.mk z ⁻¹' S_z = ∅ by
          ext r; simp only [Set.mem_preimage, S_z, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]; rintro ⟨h1, h2, _⟩; exact hz ⟨h1, h2⟩, measure_empty]
    rw [Measure.real, h_ind, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z ↦ mul_nonneg (sub_nonneg.mpr (cdf_le_one _ _))
        (pow_nonneg (sub_nonneg.mpr (cdf_le_one _ _)) _))
      ((measurable_const.sub (measurable_cdf' μY)).mul
        ((measurable_const.sub (measurable_cdf' ν)).pow_const _)).aestronglyMeasurable]
  rw [hB_meas_eq] at hB_split
  rw [hB_split, hEy_eq]
  simp_rw [hEz_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private lemma stutePhi_eq_add_setIntegral {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY]
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (m : ℕ) (b t : ℝ) (hbt : b ≤ t) :
    stutePhi μY ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) (m + 1) b =
      stutePhi μY ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) (m + 1) t +
      ∫ z in Set.Ioo b t,
        stutePhi μY ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) m z
          ∂stuteWeightMeasure μX μY m := by
  let μZ := (μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  have _ : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff hmin.aemeasurable).mpr inferInstance
  have _ : NullSingletonClass μZ := nullSingletonClass_of_continuous_cdf hZ
  have _ := isFiniteMeasure_stuteCensoredSubMeasure μX μY
  have hprod := stute_prod_Ioi_identity μY m b t hbt (ν := μZ)
  have hI_eq : μY.real {t} * (1 - cdf μZ t) ^ (m + 1) = 0 := by
    have h1 : 1 - cdf μZ t = (1 - cdf μX t) * (1 - cdf μY t) := by rw [cdf_map_min_prod]; ring
    rw [h1, mul_pow]
    calc μY.real {t} * ((1 - cdf μX t) ^ (m + 1) * (1 - cdf μY t) ^ (m + 1))
        = (μY.real {t} * (1 - cdf μX t)) *
            ((1 - cdf μX t) ^ m * (1 - cdf μY t) ^ (m + 1)) := by ring
      _ = 0 := by rw [measureReal_singleton_mul_one_sub_cdf_eq_zero hZ t, zero_mul]
  have hIoc_to_Ioo : ∫ y in Set.Ioc b t, (1 - cdf μZ y) ^ (m + 1) ∂μY =
      ∫ y in Set.Ioo b t, (1 - cdf μZ y) ^ (m + 1) ∂μY := by
    rcases eq_or_lt_of_le hbt with rfl | hbt_lt
    · simp
    · have hint : IntegrableOn (fun y ↦ (1 - cdf μZ y) ^ (m + 1)) (Set.Ioc b t) μY :=
        (Integrable.of_bound
          ((measurable_const.sub (measurable_cdf' μZ)).pow_const _).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun y ↦ by
            have h0 : 0 ≤ 1 - cdf μZ y := sub_nonneg.mpr (cdf_le_one _ _)
            change ‖(1 - cdf μZ y) ^ (m + 1)‖ ≤ 1
            rw [Real.norm_of_nonneg (pow_nonneg h0 _)]
            exact pow_le_one₀ h0 (sub_le_self _ (cdf_nonneg _ _)))).integrableOn
      have hsp : Set.Ioc b t = Set.Ioo b t ∪ {t} := by
        ext y; simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ h2.lt_or_eq.imp (fun hlt ↦ ⟨h1, hlt⟩) id,
          fun h ↦ h.elim (fun h' ↦ ⟨h'.1, h'.2.le⟩) fun h' ↦ ⟨h'.symm ▸ hbt_lt, h'.le⟩⟩
      rw [hsp, setIntegral_union
          (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioo b t) h2 ↦ h1.2.ne h2)
          (measurableSet_singleton t) (hint.mono_set fun _ (h : _ ∈ Set.Ioo b t) ↦ ⟨h.1, h.2.le⟩)
          (hint.mono_set (Set.singleton_subset_iff.mpr ⟨hbt_lt, le_rfl⟩)),
        Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
        ← Measure.real_def, hI_eq, add_zero]
  have hwd : ∫ y in Set.Ioo b t, (1 - cdf μZ y) ^ (m + 1) ∂μY =
      ∫ z in Set.Ioo b t, stutePhi μY μZ m z ∂stuteCensoredSubMeasure μX μY := by
    rw [stuteCensoredSubMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (measurable_measure_Ici μX) (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)
      (stutePhi μY μZ m) measurableSet_Ioo]
    refine (setIntegral_congr_ae measurableSet_Ioo ?_).symm
    filter_upwards [ae_measureReal_Ici_eq_one_sub_cdf hZ] with y hy _
    rw [hy, smul_eq_mul, stutePhi_def]
    have h1 : 1 - cdf μZ y = (1 - cdf μX y) * (1 - cdf μY y) := by rw [cdf_map_min_prod]; ring
    rw [h1]; ring
  have hrhs_expand : ∫ z in Set.Ioo b t, stutePhi μY μZ m z ∂stuteWeightMeasure μX μY m =
      (m + 1 : ℝ) * (∫ z in Set.Ioo b t, stutePhi μY μZ m z ∂μZ) +
      ∫ z in Set.Ioo b t, stutePhi μY μZ m z ∂stuteCensoredSubMeasure μX μY := by
    rw [stuteWeightMeasure_def, Measure.restrict_add, Measure.restrict_smul, integral_add_measure
        (((integrableOn_stutePhi_Ioo μY μZ m b t μZ).integrable).smul_measure
          (ENNReal.natCast_ne_top _))
        (integrableOn_stutePhi_Ioo μY μZ m b t (stuteCensoredSubMeasure μX μY)).integrable,
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_natCast]
    norm_cast
  rw [hrhs_expand, ← hwd, ← hIoc_to_Ioo]
  change stutePhi μY μZ (m + 1) b = stutePhi μY μZ (m + 1) t + _
  simp only [stutePhi_def] at hprod ⊢
  linarith

private lemma stuteTheta_ge_setIntegral {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY]
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (m : ℕ) (b t : ℝ) (hbt : b ≤ t) :
    ∫ z in Set.Ioo b t,
        stuteTheta μY ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) m t z
          ∂stuteWeightMeasure μX μY m ≤
      stuteTheta μY ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) (m + 1) t b := by
  let μZ := (μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  have _ : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff hmin.aemeasurable).mpr inferInstance
  have _ := isFiniteMeasure_stuteCensoredSubMeasure μX μY
  let νZ : Measure (ℝ × (Fin (m + 1) → ℝ)) := μY.prod (Measure.pi fun _ : Fin (m + 1) ↦ μZ)
  have htheta_eq : ∀ u : ℝ, u ≤ t → stuteTheta μY μZ (m + 1) t u =
      νZ.real {q : ℝ × (Fin (m + 1) → ℝ) |
        u < q.1 ∧ q.1 ≤ t ∧ ∀ j : Fin (m + 1), u < q.2 j ∧ q.2 j ≤ t} := fun u hut ↦ by
    have hset : {q : ℝ × (Fin (m + 1) → ℝ) |
          u < q.1 ∧ q.1 ≤ t ∧ ∀ j : Fin (m + 1), u < q.2 j ∧ q.2 j ≤ t} =
        (Set.Ioc u t) ×ˢ (Set.univ.pi fun _ ↦ Set.Ioc u t) := by
      ext q; simp [Set.mem_prod, and_assoc]
    rw [hset, Measure.real_def, Measure.prod_prod, Measure.pi_pi, ENNReal.toReal_mul,
      ENNReal.toReal_prod, Finset.prod_const, Finset.card_fin, ← Measure.real_def,
      ← Measure.real_def, Measure.measureReal_Ioc_eq_cdf_sub _ hut,
      Measure.measureReal_Ioc_eq_cdf_sub _ hut]
    rfl
  let E_y : Set (ℝ × (Fin (m + 1) → ℝ)) :=
    {q | b < q.1 ∧ q.1 ≤ t ∧ ∀ j : Fin (m + 1), q.1 < q.2 j ∧ q.2 j ≤ t}
  let E_z : Fin (m + 1) → Set (ℝ × (Fin (m + 1) → ℝ)) := fun j ↦
    {q | b < q.2 j ∧ q.2 j < t ∧ q.2 j < q.1 ∧ q.1 ≤ t ∧
      ∀ j' : Fin (m + 1), j' ≠ j → q.2 j < q.2 j' ∧ q.2 j' ≤ t}
  have hq2 : ∀ j : Fin (m + 1), Measurable fun q : ℝ × (Fin (m + 1) → ℝ) ↦ q.2 j :=
    fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hEym : MeasurableSet E_y :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_forall_countable _ fun j ↦
          (measurableSet_lt measurable_fst (hq2 j)).inter
            (measurableSet_le (hq2 j) measurable_const)))
  have hEzm : ∀ j, MeasurableSet (E_z j) := fun j ↦
    (measurableSet_lt measurable_const (hq2 j)).inter
      ((measurableSet_lt (hq2 j) measurable_const).inter
        ((measurableSet_lt (hq2 j) measurable_fst).inter
          ((measurableSet_le measurable_fst measurable_const).inter
            (measurableSet_forall_ne_countable j
              (fun j' (q : ℝ × (Fin (m + 1) → ℝ)) ↦ q.2 j < q.2 j' ∧ q.2 j' ≤ t)
              fun j' _ ↦ (measurableSet_lt (hq2 j) (hq2 j')).inter
                (measurableSet_le (hq2 j') measurable_const)))))
  have hae_sub : E_y ∪ ⋃ j : Fin (m + 1), E_z j ≤ᵐ[νZ]
      {q : ℝ × (Fin (m + 1) → ℝ) |
        b < q.1 ∧ q.1 ≤ t ∧ ∀ j : Fin (m + 1), b < q.2 j ∧ q.2 j ≤ t} :=
    Filter.Eventually.of_forall fun q hq ↦ by
      rcases hq with (⟨h1, h2, h3⟩ | hmem)
      · exact ⟨h1, h2, fun j ↦ ⟨h1.trans (h3 j).1, (h3 j).2⟩⟩
      · obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := Set.mem_iUnion.mp hmem
        refine ⟨hj1.trans hj3, hj4, fun j' ↦ ?_⟩
        rcases eq_or_ne j' j with rfl | hne
        · exact ⟨hj1, hj2.le⟩
        · exact ⟨hj1.trans (hj5 j' hne).1, (hj5 j' hne).2⟩
  have hB_ge : νZ.real E_y + ∑ j : Fin (m + 1), νZ.real (E_z j) ≤
      stuteTheta μY μZ (m + 1) t b := by
    rw [htheta_eq b hbt]
    have hdisj_y : ∀ j, Disjoint E_y (E_z j) := fun j ↦
      Set.disjoint_left.mpr fun _ hy hz ↦ (hy.2.2 j).1.not_gt hz.2.2.1
    have hdisj_z : Pairwise (fun j₁ j₂ ↦ Disjoint (E_z j₁) (E_z j₂)) := fun _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.2.2.2 _ hne.symm).1.not_gt (h2.2.2.2.2 _ hne).1
    have hm_le : νZ (E_y ∪ ⋃ j : Fin (m + 1), E_z j) ≤
        νZ {q | b < q.1 ∧ q.1 ≤ t ∧ ∀ j, b < q.2 j ∧ q.2 j ≤ t} := measure_mono_ae hae_sub
    rw [measure_union (Set.disjoint_iUnion_right.mpr hdisj_y) (MeasurableSet.iUnion hEzm),
      measure_iUnion hdisj_z hEzm, tsum_fintype] at hm_le
    rw [Measure.real, Measure.real]
    have hto := ENNReal.toReal_mono (measure_ne_top _ _) hm_le
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.sum_ne_top.mpr fun _ _ ↦
        measure_ne_top _ _), ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at hto
  have hEy_eq : νZ.real E_y = ∫ y in Set.Ioo b t, (cdf μZ t - cdf μZ y) ^ (m + 1) ∂μY := by
    have h1 : νZ E_y =
        ∫⁻ y in Set.Ioo b t, ENNReal.ofReal ((cdf μZ t - cdf μZ y) ^ (m + 1)) ∂μY := by
      rw [Measure.prod_apply hEym, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
      by_cases hy : y ∈ Set.Ioo b t
      · rw [Set.indicator_of_mem hy, show Prod.mk y ⁻¹' E_y = Set.univ.pi fun _ ↦ Set.Ioc y t by
          ext q; simp only [Set.mem_preimage, E_y, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioc]
          exact ⟨fun h _ ↦ h.2.2 _, fun h ↦ ⟨hy.1, hy.2.le, h⟩⟩,
          Measure.pi_pi, Finset.prod_const, Finset.card_fin,
          show μZ (Set.Ioc y t) = ENNReal.ofReal (cdf μZ t - cdf μZ y) by
            rw [← Measure.measureReal_Ioc_eq_cdf_sub _ hy.2.le, Measure.real,
              ENNReal.ofReal_toReal (measure_ne_top _ _)],
          ← ENNReal.ofReal_pow (sub_nonneg.mpr (monotone_cdf μZ hy.2.le))]
      · by_cases hyt : y = t
        · subst hyt
          have hsub : Prod.mk y ⁻¹' E_y = ∅ := by
            ext q; simp only [Set.mem_preimage, E_y, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false]; rintro ⟨_, _, hall⟩; exact (hall 0).1.not_ge (hall 0).2
          rw [Set.indicator_of_notMem hy, hsub, measure_empty]
        · have hemp : Prod.mk y ⁻¹' E_y = ∅ := by
            ext q; simp only [Set.mem_preimage, E_y, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false]; rintro ⟨h1, h2, _⟩; exact hy ⟨h1, lt_of_le_of_ne h2 hyt⟩
          rw [Set.indicator_of_notMem hy, hemp, measure_empty]
    rw [Measure.real, h1, ← integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦
        pow_nonneg (sub_nonneg.mpr (monotone_cdf μZ hy.2.le)) _)
      ((measurable_const.sub (measurable_cdf' μZ)).pow_const _).aestronglyMeasurable.restrict]
  have hEz_eq : ∀ j : Fin (m + 1),
      νZ.real (E_z j) = ∫ z in Set.Ioo b t, stuteTheta μY μZ m t z ∂μZ := fun j ↦ by
    have hmp := measurePreserving_swapProdPiMeasEquivAt μY μZ m j
    have h_ind : νZ (E_z j) = ∫⁻ z in Set.Ioo b t,
        ENNReal.ofReal (stuteTheta μY μZ m t z) ∂μZ := by
      let S_z : Set (ℝ × (ℝ × (Fin m → ℝ))) :=
        {r | b < r.1 ∧ r.1 < t ∧ r.1 < r.2.1 ∧ r.2.1 ≤ t ∧
          ∀ k : Fin m, r.1 < r.2.2 k ∧ r.2.2 k ≤ t}
      have hSm : MeasurableSet S_z := by
        have hr2 : ∀ k : Fin m, Measurable fun r : ℝ × (ℝ × (Fin m → ℝ)) ↦ r.2.2 k := fun k ↦
          (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
        exact (measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_lt measurable_fst measurable_const).inter
            ((measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
              ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_const).inter
                (measurableSet_forall_countable _ fun k ↦
                  (measurableSet_lt measurable_fst (hr2 k)).inter
                    (measurableSet_le (hr2 k) measurable_const)))))
      have hpre : swapProdPiMeasEquivAt m j ⁻¹' S_z = E_z j := by
        ext q
        simp only [Set.mem_preimage, S_z, E_z, Set.mem_ofPred_eq, swapProdPiMeasEquivAt_apply]
        constructor
        · rintro ⟨h1, h2, h3, h4, h5⟩
          refine ⟨h1, h2, h3, h4, fun j' hne ↦ ?_⟩
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne; exact h5 k
        · rintro ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h1, h2, h3, h4, fun k ↦ h5 (j.succAbove k) (Fin.succAbove_ne j k)⟩
      rw [← hpre, hmp.measure_preimage hSm.nullMeasurableSet, Measure.prod_apply hSm,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only
      by_cases hz : z ∈ Set.Ioo b t
      · rw [Set.indicator_of_mem hz,
          show Prod.mk z ⁻¹' S_z = (Set.Ioc z t) ×ˢ (Set.univ.pi fun _ : Fin m ↦ Set.Ioc z t) by
            ext r; simp only [Set.mem_preimage, S_z, Set.mem_ofPred_eq, Set.mem_prod,
              Set.mem_Ioc, Set.mem_univ_pi]
            exact ⟨fun h ↦ ⟨⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩,
              fun h ↦ ⟨hz.1, hz.2, h.1.1, h.1.2, h.2⟩⟩,
          Measure.prod_prod, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
          show μY (Set.Ioc z t) = ENNReal.ofReal (cdf μY t - cdf μY z) by
            rw [← Measure.measureReal_Ioc_eq_cdf_sub _ hz.2.le, Measure.real,
              ENNReal.ofReal_toReal (measure_ne_top _ _)],
          show μZ (Set.Ioc z t) = ENNReal.ofReal (cdf μZ t - cdf μZ z) by
            rw [← Measure.measureReal_Ioc_eq_cdf_sub _ hz.2.le, Measure.real,
              ENNReal.ofReal_toReal (measure_ne_top _ _)],
          ← ENNReal.ofReal_pow (sub_nonneg.mpr (monotone_cdf μZ hz.2.le)),
          ← ENNReal.ofReal_mul (sub_nonneg.mpr (monotone_cdf μY hz.2.le))]
        rfl
      · rw [Set.indicator_of_notMem hz, show Prod.mk z ⁻¹' S_z = ∅ by
          ext r; simp only [Set.mem_preimage, S_z, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]; rintro ⟨h1, h2, _⟩; exact hz ⟨h1, h2⟩, measure_empty]
    have heq_int := (integral_eq_lintegral_of_nonneg_ae (μ := μZ.restrict (Set.Ioo b t))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦
        mul_nonneg (sub_nonneg.mpr (monotone_cdf μY hz.2.le))
          (pow_nonneg (sub_nonneg.mpr (monotone_cdf μZ hz.2.le)) _))
      (measurable_stuteTheta μY μZ m t).aestronglyMeasurable.restrict).symm
    simp only [stuteTheta_def] at h_ind heq_int ⊢
    rw [Measure.real, h_ind, ← heq_int]
  have h_cens_le : ∫ z in Set.Ioo b t, stuteTheta μY μZ m t z ∂stuteCensoredSubMeasure μX μY ≤
      ∫ y in Set.Ioo b t, (cdf μZ t - cdf μZ y) ^ (m + 1) ∂μY := by
    have hwd : ∫ z in Set.Ioo b t, stuteTheta μY μZ m t z ∂stuteCensoredSubMeasure μX μY =
        ∫ y in Set.Ioo b t, (1 - cdf μX y) * stuteTheta μY μZ m t y ∂μY := by
      rw [stuteCensoredSubMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul
        (measurable_measure_Ici μX) (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)
        (stuteTheta μY μZ m t) measurableSet_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [ae_measureReal_Ici_eq_one_sub_cdf hZ] with y hy _
      rw [hy, smul_eq_mul]
    rw [hwd]
    refine setIntegral_mono_on
      ((Integrable.of_bound ((measurable_const.sub (measurable_cdf' μX)).mul
        (measurable_stuteTheta μY μZ m t)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y ↦ by
          change |(1 - cdf μX y) * stuteTheta μY μZ m t y| ≤ 1
          rw [abs_mul, stuteTheta_def, abs_mul, abs_pow]
          have hX1 : |1 - cdf μX y| ≤ 1 := abs_le.mpr ⟨by
            linarith [cdf_le_one μX y], by linarith [cdf_nonneg μX y]⟩
          have hY1 : |cdf μY t - cdf μY y| ≤ 1 := abs_le.mpr ⟨by
            linarith [cdf_nonneg μY t, cdf_le_one μY y], by
            linarith [cdf_le_one μY t, cdf_nonneg μY y]⟩
          have hZ1 : |cdf μZ t - cdf μZ y| ≤ 1 := abs_le.mpr ⟨by
            linarith [cdf_nonneg μZ t, cdf_le_one μZ y], by
            linarith [cdf_le_one μZ t, cdf_nonneg μZ y]⟩
          exact Bound.mul_le_one hX1
            (Bound.mul_le_one hY1 (pow_le_one₀ (abs_nonneg _) hZ1)
              (Or.inr (pow_nonneg (abs_nonneg _) _)))
            (Or.inr (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))))).integrableOn)
      ((Integrable.of_bound
        ((measurable_const.sub (measurable_cdf' μZ)).pow_const _).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          have h1 : |cdf μZ t - cdf μZ y| ≤ 1 := abs_le.mpr ⟨by
            linarith [cdf_nonneg μZ t, cdf_le_one μZ y], by
            linarith [cdf_le_one μZ t, cdf_nonneg μZ y]⟩
          exact pow_le_one₀ (abs_nonneg _) h1)).integrableOn)
      measurableSet_Ioo fun y hy ↦ ?_
    have hkey : (1 - cdf μX y) * (cdf μY t - cdf μY y) ≤ cdf μZ t - cdf μZ y := by
      have hZt : cdf μZ t = 1 - (1 - cdf μX t) * (1 - cdf μY t) := cdf_map_min_prod μX μY t
      have hZy : cdf μZ y = 1 - (1 - cdf μX y) * (1 - cdf μY y) := cdf_map_min_prod μX μY y
      have hX_le : cdf μX y ≤ cdf μX t := monotone_cdf μX hy.2.le
      have h1Y_nn : 0 ≤ 1 - cdf μY t := sub_nonneg.mpr (cdf_le_one μY t)
      rw [hZt, hZy]; nlinarith
    have hZpow_nn : 0 ≤ (cdf μZ t - cdf μZ y) ^ m :=
      pow_nonneg (sub_nonneg.mpr (monotone_cdf μZ hy.2.le)) _
    calc (1 - cdf μX y) * stuteTheta μY μZ m t y
        = ((1 - cdf μX y) * (cdf μY t - cdf μY y)) * (cdf μZ t - cdf μZ y) ^ m := by
          dsimp only [stuteTheta]; ring
      _ ≤ (cdf μZ t - cdf μZ y) * (cdf μZ t - cdf μZ y) ^ m :=
          mul_le_mul_of_nonneg_right hkey hZpow_nn
      _ = (cdf μZ t - cdf μZ y) ^ (m + 1) := by rw [pow_succ']
  have hlhs_expand : ∫ z in Set.Ioo b t, stuteTheta μY μZ m t z ∂stuteWeightMeasure μX μY m =
      (m + 1 : ℝ) * (∫ z in Set.Ioo b t, stuteTheta μY μZ m t z ∂μZ) +
      ∫ z in Set.Ioo b t, stuteTheta μY μZ m t z ∂stuteCensoredSubMeasure μX μY := by
    rw [stuteWeightMeasure_def, Measure.restrict_add, Measure.restrict_smul, integral_add_measure
        (((integrableOn_stuteTheta_Ioo μY μZ m b t μZ).integrable).smul_measure
          (ENNReal.natCast_ne_top _))
        (integrableOn_stuteTheta_Ioo μY μZ m b t (stuteCensoredSubMeasure μX μY)).integrable,
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_natCast]
    norm_cast
  rw [hlhs_expand]
  simp_rw [hEz_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    at hB_ge
  linarith [hEy_eq, h_cens_le, hB_ge]

end EnvelopeKernels

/-! ### Inductive and limiting sandwich bounds for `stuteEnvelopeU` -/

section EnvelopeSandwich

/-- **Inductive Stute envelope sandwich bound**: when the observed-minimum CDF `cdf μZ` is
continuous and `b ≤ t`, `(1 - cdf μY t) * stuteEnvelopeU μX μY m t b` is sandwiched between
`stutePhi μY μZ m b - stuteTheta μY μZ m t b` and `stutePhi μY μZ m b`. -/
theorem stuteEnvelopeU_bounds {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY]
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (m : ℕ) (t b : ℝ) (hbt : b ≤ t) :
    stutePhi μY ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) m b -
        stuteTheta μY ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) m t b ≤
      (1 - cdf μY t) * stuteEnvelopeU μX μY m t b ∧
      (1 - cdf μY t) * stuteEnvelopeU μX μY m t b ≤
        stutePhi μY ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) m b := by
  let μZ := (μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  have _ : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff hmin.aemeasurable).mpr inferInstance
  induction m generalizing b with
  | zero =>
    rw [stutePhi_def, stuteTheta_def, stuteEnvelopeU_zero]
    simp only [pow_zero, mul_one]
    exact ⟨by linarith, by linarith [monotone_cdf μY hbt]⟩
  | succ m ih =>
    have h1Yt_nn : 0 ≤ 1 - cdf μY t := sub_nonneg.mpr (cdf_le_one _ _)
    have _ := isFiniteMeasure_stuteWeightMeasure μX μY m
    have hU_int : IntegrableOn (fun z ↦ (1 - cdf μY t) * stuteEnvelopeU μX μY m t z) (Set.Ioo b t)
        (stuteWeightMeasure μX μY m) := by
      obtain ⟨C, _, hC⟩ := stuteEnvelopeU_bdd μX μY m t
      have hm_meas := measurable_stuteEnvelopeU μX μY m t
      exact (Integrable.of_bound (measurable_const.mul hm_meas).aestronglyMeasurable
        (|1 - cdf μY t| * C) (Filter.Eventually.of_forall fun z ↦ by
          change |(1 - cdf μY t) * stuteEnvelopeU μX μY m t z| ≤ |1 - cdf μY t| * C
          rw [abs_mul, abs_of_nonneg (stuteEnvelopeU_nonneg _ _ _ _ _)]
          exact mul_le_mul_of_nonneg_left (hC z) (abs_nonneg _))).integrableOn
    have h_int_bounds :
        (∫ z in Set.Ioo b t, (stutePhi μY μZ m z - stuteTheta μY μZ m t z)
          ∂stuteWeightMeasure μX μY m) ≤
          (∫ z in Set.Ioo b t, (1 - cdf μY t) * stuteEnvelopeU μX μY m t z
            ∂stuteWeightMeasure μX μY m) ∧
        (∫ z in Set.Ioo b t, (1 - cdf μY t) * stuteEnvelopeU μX μY m t z
            ∂stuteWeightMeasure μX μY m) ≤
          ∫ z in Set.Ioo b t, stutePhi μY μZ m z ∂stuteWeightMeasure μX μY m := by
      refine ⟨setIntegral_mono_on
          ((integrableOn_stutePhi_Ioo μY μZ m b t _).sub
            (integrableOn_stuteTheta_Ioo μY μZ m b t _)) hU_int measurableSet_Ioo
          fun z hz ↦ (ih z hz.2.le).1,
        setIntegral_mono_on hU_int (integrableOn_stutePhi_Ioo μY μZ m b t _) measurableSet_Ioo
          fun z hz ↦ (ih z hz.2.le).2⟩
    have hΦ := stutePhi_eq_add_setIntegral hZ m b t hbt
    have hΘ := stuteTheta_ge_setIntegral hZ m b t hbt
    have hΦ_t : stutePhi μY μZ (m + 1) t = (1 - cdf μY t) * survivalFun μZ t ^ (m + 1) := by
      rw [stutePhi_def, survivalFun_def]
    have hU_eq : (1 - cdf μY t) * stuteEnvelopeU μX μY (m + 1) t b =
        (1 - cdf μY t) * survivalFun μZ t ^ (m + 1) +
          ∫ z in Set.Ioo b t, (1 - cdf μY t) * stuteEnvelopeU μX μY m t z
            ∂stuteWeightMeasure μX μY m := by
      rw [stuteEnvelopeU_succ, mul_add, ← integral_const_mul]
    have hsub : ∫ z in Set.Ioo b t, (stutePhi μY μZ m z - stuteTheta μY μZ m t z)
        ∂stuteWeightMeasure μX μY m =
        (∫ z in Set.Ioo b t, stutePhi μY μZ m z ∂stuteWeightMeasure μX μY m) -
        (∫ z in Set.Ioo b t, stuteTheta μY μZ m t z ∂stuteWeightMeasure μX μY m) :=
      integral_sub (integrableOn_stutePhi_Ioo μY μZ m b t _)
        (integrableOn_stuteTheta_Ioo μY μZ m b t _)
    change stutePhi μY μZ (m + 1) b - stuteTheta μY μZ (m + 1) t b ≤
        (1 - cdf μY t) * stuteEnvelopeU μX μY (m + 1) t b ∧
      (1 - cdf μY t) * stuteEnvelopeU μX μY (m + 1) t b ≤ stutePhi μY μZ (m + 1) b
    rw [hU_eq]
    constructor <;> linarith [h_int_bounds.1, h_int_bounds.2, hΦ, hΘ, hΦ_t, hsub]

/-- **Limiting Stute prefix-weight expectation bounds**: taking `b = -(n : ℝ) → -∞` in
`stuteEnvelopeU_bounds` yields
$1 - G(t)\,H(t)^m \le (1 - G(t))\,\mathbb{E}[\gamma_m(t; \mathbf{X})] \le 1$. -/
theorem stuteEnvelopeU_tendsto_bounds {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY]
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (δFn : ℝ → ℝ → Bool) (hδm : Measurable (Function.uncurry δFn))
    (hδ_ae : ∀ᵐ p ∂(μX.prod μY), δFn p.1 p.2 = decide (p.1 < p.2)) (m : ℕ) (t : ℝ) :
    1 - cdf μY t * cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ m ≤
        (1 - cdf μY t) *
          (∫ x : Fin m → ℝ × ℝ, kaplanMeierPrefixWeightFull m t x δFn
            ∂(Measure.pi fun _ : Fin m ↦ μX.prod μY)) ∧
      (1 - cdf μY t) *
          (∫ x : Fin m → ℝ × ℝ, kaplanMeierPrefixWeightFull m t x δFn
            ∂(Measure.pi fun _ : Fin m ↦ μX.prod μY)) ≤ 1 := by
  let ν := μX.prod μY
  let μZ := ν.map fun p : ℝ × ℝ ↦ min p.1 p.2
  have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  have _ : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff hmin.aemeasurable).mpr inferInstance
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ x : Fin m → ℝ × ℝ,
      kaplanMeierPrefixWeight m (-(n : ℝ)) t x δFn ∂(Measure.pi fun _ : Fin m ↦ ν))
      atTop (𝓝 (∫ x : Fin m → ℝ × ℝ, kaplanMeierPrefixWeightFull m t x δFn
        ∂(Measure.pi fun _ : Fin m ↦ ν))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (m + 1 : ℝ))
      (fun n ↦ (measurable_kaplanMeierPrefixWeight m (-(n : ℝ)) t δFn hδm).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (kaplanMeierPrefixWeight_nonneg _ _ _ _ _)]
        exact kaplanMeierPrefixWeight_le_succ _ _ _ _ _)
      (Filter.Eventually.of_forall fun x ↦ tendsto_kaplanMeierPrefixWeight_atBot m t x δFn)
  have hneg : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hphi_lim : Tendsto (fun n : ℕ ↦ stutePhi μY μZ m (-(n : ℝ))) atTop (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_cdf_atBot μY).comp hneg)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_cdf_atBot μZ).comp hneg)).pow m)
    simpa [stutePhi_def] using h1
  have htheta_lim : Tendsto (fun n : ℕ ↦ stuteTheta μY μZ m t (-(n : ℝ))) atTop
      (𝓝 (cdf μY t * cdf μZ t ^ m)) := by
    have h1 := ((tendsto_const_nhds (x := cdf μY t)).sub ((tendsto_cdf_atBot μY).comp hneg)).mul
      (((tendsto_const_nhds (x := cdf μZ t)).sub ((tendsto_cdf_atBot μZ).comp hneg)).pow m)
    simpa [stuteTheta_def] using h1
  obtain ⟨N, hN⟩ := exists_nat_gt (-t)
  have hev_le : ∀ᶠ n : ℕ in atTop, -(n : ℝ) ≤ t := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hev_bnd : ∀ᶠ n : ℕ in atTop,
      stutePhi μY μZ m (-(n : ℝ)) - stuteTheta μY μZ m t (-(n : ℝ)) ≤
        (1 - cdf μY t) * (∫ x : Fin m → ℝ × ℝ, kaplanMeierPrefixWeight m (-(n : ℝ)) t x δFn
          ∂(Measure.pi fun _ : Fin m ↦ ν)) ∧
      (1 - cdf μY t) * (∫ x : Fin m → ℝ × ℝ, kaplanMeierPrefixWeight m (-(n : ℝ)) t x δFn
          ∂(Measure.pi fun _ : Fin m ↦ ν)) ≤
        stutePhi μY μZ m (-(n : ℝ)) := by
    filter_upwards [hev_le] with n hnt
    rw [integral_kaplanMeierPrefixWeight_eq_stuteEnvelopeU hZ δFn hδm hδ_ae m t (-(n : ℝ)) hnt]
    exact stuteEnvelopeU_bounds hZ m t (-(n : ℝ)) hnt
  exact ⟨le_of_tendsto_of_tendsto (hphi_lim.sub htheta_lim) (hlim_int.const_mul _)
      (hev_bnd.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto (hlim_int.const_mul _) hphi_lim (hev_bnd.mono fun _ h ↦ h.2)⟩

end EnvelopeSandwich

end ProbabilityTheory
