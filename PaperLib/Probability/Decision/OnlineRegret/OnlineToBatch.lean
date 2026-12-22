module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Causal Schedules and Online-to-Batch Risk Conversion

This module formalizes causal (predictable) decision schedules, population risk under an i.i.d.
sampling law, Cesàro-averaged decisions, and the Cesa-Bianchi--Conconi--Gentile online-to-batch
excess population risk conversion theorem.

## Main declarations

- `ProbabilityTheory.IsCausalSchedule`, `ProbabilityTheory.exists_nontrivial_isCausalSchedule`,
  `ProbabilityTheory.exists_nontrivial_not_isCausalSchedule`: causal (predictable) decision
  schedules and nontrivial positive/negative witnesses.
- `ProbabilityTheory.populationRisk`, `ProbabilityTheory.cesaroDecision`,
  `ProbabilityTheory.cesaroDecision_mem`: population risk and Cesàro average decision.
- `ProbabilityTheory.online_to_batch_excess_risk_le_of_measurable`,
  `ProbabilityTheory.online_to_batch_excess_risk_le_of_measurable_cesaro`,
  `ProbabilityTheory.online_to_batch_excess_risk_le`: Cesa-Bianchi--Conconi--Gentile
  online-to-batch risk conversion inequalities.

## Source correspondence

- Section Theorem:
  `ProbabilityTheory.IsCausalSchedule`, `ProbabilityTheory.exists_nontrivial_isCausalSchedule`,
  `ProbabilityTheory.exists_nontrivial_not_isCausalSchedule`, `ProbabilityTheory.populationRisk`,
  `ProbabilityTheory.cesaroDecision`,
  `ProbabilityTheory.online_to_batch_excess_risk_le_of_measurable`,
  `ProbabilityTheory.online_to_batch_excess_risk_le`,
  `ProbabilityTheory.online_to_batch_excess_risk_le_of_measurable_cesaro`.

## References

* Ryan Martin, *Valid and efficient imprecise-probabilistic inference with partial priors, III.
  Marginalization*, arXiv:2309.13454 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open MeasureTheory

namespace ProbabilityTheory

/-! ### Causal Schedules and Cesa-Bianchi--Conconi--Gentile Online-to-Batch Conversion -/

section OnlineToBatch

/-- A decision schedule $w : \mathrm{Fin}\,T \to (\mathrm{Fin}\,T \to Z) \to W$ is *causal*
(predictable) if at each round $t$ the chosen decision $w_t(z)$ depends only on strictly prior
observations $(z_s)_{s < t}$. -/
def IsCausalSchedule {Z W : Type*} {T : ℕ} (w : Fin T → (Fin T → Z) → W) : Prop :=
  ∀ (t : Fin T) (z z' : Fin T → Z), (∀ s : Fin T, s < t → z s = z' s) → w t z = w t z'

/-- Definitional equality for `ProbabilityTheory.IsCausalSchedule`. -/
lemma isCausalSchedule_def {Z W : Type*} {T : ℕ} (w : Fin T → (Fin T → Z) → W) :
    IsCausalSchedule w =
      (∀ (t : Fin T) (z z' : Fin T → Z), (∀ s : Fin T, s < t → z s = z' s) → w t z = w t z') := by
  rfl

/-- Equivalence characterization of `ProbabilityTheory.IsCausalSchedule`. -/
@[simp, grind =]
lemma isCausalSchedule_iff {Z W : Type*} {T : ℕ} {w : Fin T → (Fin T → Z) → W} :
    IsCausalSchedule w ↔
      ∀ (t : Fin T) (z z' : Fin T → Z), (∀ s : Fin T, s < t → z s = z' s) → w t z = w t z' := by
  rw [isCausalSchedule_def]

/-- Any deterministic open-loop schedule independent of observations is causal. -/
lemma isCausalSchedule_const {Z W : Type*} {T : ℕ} (u : Fin T → W) :
    IsCausalSchedule (fun t (_ : Fin T → Z) ↦ u t) := fun _ _ _ _ ↦ rfl

/-- Nontrivial positive witness: a causal schedule on `Bool` over horizon $2$ whose round-$1$ action
actively depends on the round-$0$ observation. -/
lemma exists_nontrivial_isCausalSchedule :
    ∃ (Z W : Type) (_ : Nontrivial Z) (_ : Nontrivial W) (w : Fin 2 → (Fin 2 → Z) → W),
      IsCausalSchedule w ∧ ¬ ∀ z z', w 1 z = w 1 z' := by
  refine ⟨Bool, Bool, inferInstance, inferInstance, fun t z ↦ if t = 0 then false else z 0, ?_, ?_⟩
  · rw [isCausalSchedule_iff]; intro t z z' h; fin_cases t
    · simp
    · simpa using h 0 (by decide)
  · push Not; exact ⟨fun _ ↦ false, fun _ ↦ true, by decide⟩

/-- Nontrivial negative witness: a non-causal schedule on `Bool` over horizon $2$ that peeks at the
current round's observation $z_t$. -/
lemma exists_nontrivial_not_isCausalSchedule :
    ∃ (Z W : Type) (_ : Nontrivial Z) (_ : Nontrivial W) (w : Fin 2 → (Fin 2 → Z) → W),
      ¬ IsCausalSchedule w := by
  refine ⟨Bool, Bool, inferInstance, inferInstance, fun t z ↦ z t, ?_⟩
  rw [isCausalSchedule_iff]; push Not
  exact ⟨0, fun _ ↦ false, fun _ ↦ true, fun s hs ↦ (Fin.not_lt_zero s hs).elim, by decide⟩

/-- Population risk $\mathcal{R}(v) = \int_Z f(v, \zeta)\,d\nu(\zeta)$ of decision $v \in V$ under
sampling law $\nu$. -/
noncomputable def populationRisk {V Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    (f : V → Z → ℝ) (v : V) : ℝ := ∫ ζ, f v ζ ∂ν

/-- Definitional equality for `ProbabilityTheory.populationRisk`. -/
lemma populationRisk_def {V Z : Type*} [MeasurableSpace Z] (ν : Measure Z) (f : V → Z → ℝ) :
    populationRisk ν f = fun v ↦ ∫ ζ, f v ζ ∂ν := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.populationRisk`. -/
@[simp, grind =]
lemma populationRisk_apply {V Z : Type*} [MeasurableSpace Z] (ν : Measure Z) (f : V → Z → ℝ)
    (v : V) : populationRisk ν f v = ∫ ζ, f v ζ ∂ν := by rfl

/-- Cesàro average decision $\bar{w}_T(z) = T^{-1} \sum_{t = 0}^{T - 1} w_t(z)$ over horizon $T$. -/
noncomputable def cesaroDecision {V Z : Type*} [AddCommGroup V] [Module ℝ V] {T : ℕ}
    (w : Fin T → (Fin T → Z) → V) (z : Fin T → Z) : V := (T : ℝ)⁻¹ • ∑ t : Fin T, w t z

/-- Definitional equality for `ProbabilityTheory.cesaroDecision`. -/
lemma cesaroDecision_def {V Z : Type*} [AddCommGroup V] [Module ℝ V] {T : ℕ}
    (w : Fin T → (Fin T → Z) → V) : cesaroDecision w = fun z ↦ (T : ℝ)⁻¹ • ∑ t : Fin T, w t z := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.cesaroDecision`. -/
@[simp, grind =]
lemma cesaroDecision_apply {V Z : Type*} [AddCommGroup V] [Module ℝ V] {T : ℕ}
    (w : Fin T → (Fin T → Z) → V) (z : Fin T → Z) :
    cesaroDecision w z = (T : ℝ)⁻¹ • ∑ t : Fin T, w t z := by rfl

/-- For horizon $T \ge 1$, the Cesàro average of decisions lying in a convex set $C$ remains in
$C$. -/
lemma cesaroDecision_mem {V Z : Type*} [AddCommGroup V] [Module ℝ V] {C : Set V}
    (hC : Convex ℝ C) {T : ℕ} (hT : 1 ≤ T) {w : Fin T → (Fin T → Z) → V}
    (hw : ∀ t z, w t z ∈ C) (z : Fin T → Z) : cesaroDecision w z ∈ C := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  rw [cesaroDecision_apply, Finset.smul_sum]
  refine hC.sum_mem (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) ?_ (fun t _ ↦ hw t z)
  simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']

private lemma convexOn_populationRisk {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν] {C : Set V} (hC : Convex ℝ C)
    {f : V → Z → ℝ} {M : ℝ} (hf_conv : ∀ ζ : Z, ConvexOn ℝ C (fun v ↦ f v ζ))
    (hf_bdd : ∀ v ∈ C, ∀ ζ : Z, |f v ζ| ≤ M) (hf_slice : ∀ v ∈ C, Measurable (fun ζ ↦ f v ζ)) :
    ConvexOn ℝ C (populationRisk ν f) := by
  refine ⟨hC, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hint : ∀ x ∈ C, Integrable (fun ζ ↦ f x ζ) ν := fun x hx ↦
    Integrable.of_bound (hf_slice x hx).aestronglyMeasurable M
      (ae_of_all _ fun ζ ↦ (Real.norm_eq_abs _).trans_le (hf_bdd x hx ζ))
  simp only [populationRisk_apply, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint u hu).const_mul a) ((hint v hv).const_mul b)]
  exact integral_mono (hint _ (hC hu hv ha hb hab))
    (((hint u hu).const_mul a).add ((hint v hv).const_mul b)) fun ζ ↦ (hf_conv ζ).2 hu hv ha hb hab

private lemma integral_causal_eq_integral_populationRisk {V Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] {T : ℕ} (hT : 1 ≤ T)
    {C : Set V} {f : V → Z → ℝ} {M : ℝ} (hf_bdd : ∀ v ∈ C, ∀ ζ : Z, |f v ζ| ≤ M)
    {w : Fin T → (Fin T → Z) → V} (hw_mem : ∀ t z, w t z ∈ C)
    (hw_causal : IsCausalSchedule w) (t : Fin T)
    (hw_meas : Measurable (fun p : (Fin T → Z) × Z ↦ f (w t p.1) p.2)) :
    ∫ z, f (w t z) (z t) ∂Measure.pi (fun _ : Fin T ↦ ν) =
      ∫ z, populationRisk ν f (w t z) ∂Measure.pi (fun _ : Fin T ↦ ν) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  obtain ⟨ζ₀⟩ : Nonempty Z := nonempty_of_isProbabilityMeasure ν
  let μn : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n ↦ ν)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z) t
  have hmp : MeasurePreserving e.symm (ν.prod μn) (Measure.pi (fun _ : Fin (n + 1) ↦ ν)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) t).symm
  have hcausal_symm : ∀ (ζ : Z) (y : Fin n → Z), w t (e.symm (ζ, y)) = w t (e.symm (ζ₀, y)) := by
    intro ζ y; refine hw_causal t _ _ fun s hs ↦ ?_
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hs.ne
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  let g : Z × (Fin n → Z) → ℝ := fun q ↦ f (w t (e.symm (ζ₀, q.2))) q.1
  have hg_meas : Measurable g :=
    hw_meas.comp ((e.symm.measurable.comp (measurable_const.prodMk measurable_snd)).prodMk
      measurable_fst)
  have hg_int : Integrable g (ν.prod μn) := Integrable.of_bound hg_meas.aestronglyMeasurable M
    (ae_of_all _ fun q ↦ (Real.norm_eq_abs _).trans_le (hf_bdd _ (hw_mem _ _) _))
  have hlhs : ∫ z, f (w t z) (z t) ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν) =
      ∫ q, g q ∂(ν.prod μn) := by
    rw [← hmp.integral_comp' (g := fun z ↦ f (w t z) (z t))]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    have hzt : e.symm q t = q.1 := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [g, hzt, hcausal_symm q.1 q.2]
  have hrhs : ∫ z, populationRisk ν f (w t z) ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν) =
      ∫ y, populationRisk ν f (w t (e.symm (ζ₀, y))) ∂μn := by
    rw [← hmp.integral_comp' (g := fun z ↦ populationRisk ν f (w t z))]
    have hcomp : (fun q : Z × (Fin n → Z) ↦ populationRisk ν f (w t (e.symm q))) =
        fun q ↦ (1 : ℝ) * populationRisk ν f (w t (e.symm (ζ₀, q.2))) := by
      ext ⟨ζ, y⟩; simp [hcausal_symm ζ y]
    rw [hcomp, integral_prod_mul (f := fun _ : Z ↦ (1 : ℝ))
      (g := fun y : Fin n → Z ↦ populationRisk ν f (w t (e.symm (ζ₀, y))))]; simp
  rw [hlhs, hrhs, integral_prod_symm g hg_int]; rfl

/-- **Cesa-Bianchi--Conconi--Gentile online-to-batch risk conversion** (composition-measurability
form, requiring no topology or measurable structure on $V$): under bounded convex losses on
$C \subseteq V$ and independent sampling $\nu^{\otimes T}$, expected excess population risk of the
Cesàro average of a causal schedule $w$ is bounded by its expected time-averaged regret. -/
theorem online_to_batch_excess_risk_le_of_measurable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    {C : Set V} (hC : Convex ℝ C) [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {T : ℕ} (hT : 1 ≤ T) {f : V → Z → ℝ} {M : ℝ} (hf_conv : ∀ ζ : Z, ConvexOn ℝ C (fun v ↦ f v ζ))
    (hf_bdd : ∀ v ∈ C, ∀ ζ : Z, |f v ζ| ≤ M) (hf_slice : ∀ v ∈ C, Measurable (fun ζ ↦ f v ζ))
    {w : Fin T → (Fin T → Z) → V} (hw_mem : ∀ t z, w t z ∈ C) (hw_causal : IsCausalSchedule w)
    (hw_meas : ∀ t : Fin T, Measurable (fun p : (Fin T → Z) × Z ↦ f (w t p.1) p.2))
    (hces_meas : Measurable (fun p : (Fin T → Z) × Z ↦ f (cesaroDecision w p.1) p.2))
    {w_star : V} (hw_star : w_star ∈ C) :
    ∫ z, populationRisk ν f (cesaroDecision w z) ∂Measure.pi (fun _ : Fin T ↦ ν) -
        populationRisk ν f w_star ≤
      (T : ℝ)⁻¹ * ∫ z, ((∑ t : Fin T, f (w t z) (z t)) - ∑ t : Fin T, f w_star (z t))
        ∂Measure.pi (fun _ : Fin T ↦ ν) := by
  set μT : Measure (Fin T → Z) := Measure.pi (fun _ : Fin T ↦ ν)
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hR_bdd : ∀ v ∈ C, ‖populationRisk ν f v‖ ≤ M := fun v hv ↦ by
    calc
      ‖∫ ζ, f v ζ ∂ν‖ ≤ ∫ ζ, ‖f v ζ‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Z, M ∂ν := integral_mono ((Integrable.of_bound (hf_slice v hv).aestronglyMeasurable
          M (ae_of_all _ fun ζ ↦ (Real.norm_eq_abs _).trans_le (hf_bdd v hv ζ))).norm)
          (integrable_const M) fun ζ ↦ (Real.norm_eq_abs _).trans_le (hf_bdd v hv ζ)
      _ = M := by simp
  have hR_conv := convexOn_populationRisk ν hC hf_conv hf_bdd hf_slice
  have hjensen : ∀ z : Fin T → Z, populationRisk ν f (cesaroDecision w z) ≤
      (T : ℝ)⁻¹ * ∑ t : Fin T, populationRisk ν f (w t z) := fun z ↦ by
    rw [cesaroDecision_apply, Finset.smul_sum, Finset.mul_sum]
    simpa [smul_eq_mul] using hR_conv.map_sum_le
      (t := Finset.univ) (w := fun _ : Fin T ↦ (T : ℝ)⁻¹) (p := fun t ↦ w t z)
      (fun _ _ ↦ inv_nonneg.mpr hT_pos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']) (fun t _ ↦ hw_mem t z)
  have hces_R_int : Integrable (fun z ↦ populationRisk ν f (cesaroDecision w z)) μT := by
    have hm : Measurable (fun z ↦ populationRisk ν f (cesaroDecision w z)) := by
      simpa [populationRisk_def] using hces_meas.stronglyMeasurable.integral_prod_right'.measurable
    exact Integrable.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ fun z ↦ hR_bdd _ (cesaroDecision_mem hC hT hw_mem z))
  have hwt_R_int : ∀ t : Fin T, Integrable (fun z ↦ populationRisk ν f (w t z)) μT := fun t ↦ by
    have hm : Measurable (fun z ↦ populationRisk ν f (w t z)) := by
      simpa [populationRisk_def] using
        (hw_meas t).stronglyMeasurable.integral_prod_right'.measurable
    exact Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun z ↦ hR_bdd _ (hw_mem t z))
  have hwt_f_int : ∀ t : Fin T, Integrable (fun z ↦ f (w t z) (z t)) μT := fun t ↦
    have hm : Measurable (fun z : Fin T → Z ↦ f (w t z) (z t)) :=
      (hw_meas t).comp (measurable_id.prodMk (measurable_pi_apply t))
    Integrable.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hf_bdd _ (hw_mem t z) _))
  have hstar_f_int : ∀ t : Fin T, Integrable (fun z : Fin T → Z ↦ f w_star (z t)) μT := fun t ↦
    have hm : Measurable (fun z : Fin T → Z ↦ f w_star (z t)) :=
      (hf_slice w_star hw_star).comp (measurable_pi_apply t)
    Integrable.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hf_bdd w_star hw_star (z t)))
  have hstep1 : ∫ z, populationRisk ν f (cesaroDecision w z) ∂μT ≤
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ z, populationRisk ν f (w t z) ∂μT := by
    calc
      ∫ z, populationRisk ν f (cesaroDecision w z) ∂μT ≤
          ∫ z, ((T : ℝ)⁻¹ * ∑ t : Fin T, populationRisk ν f (w t z)) ∂μT :=
        integral_mono hces_R_int
          ((integrable_finsetSum Finset.univ fun t _ ↦ hwt_R_int t).const_mul _) hjensen
      _ = (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ z, populationRisk ν f (w t z) ∂μT := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun t _ ↦ hwt_R_int t]
  have hstep2 : ∀ t : Fin T, ∫ z, populationRisk ν f (w t z) ∂μT = ∫ z, f (w t z) (z t) ∂μT :=
    fun t ↦ (integral_causal_eq_integral_populationRisk ν hT hf_bdd hw_mem hw_causal t
      (hw_meas t)).symm
  have hstep3 : ∀ t : Fin T, populationRisk ν f w_star = ∫ z, f w_star (z t) ∂μT := fun t ↦ by
    simpa using (integral_causal_eq_integral_populationRisk ν hT hf_bdd
      (w := fun _ _ ↦ w_star) (fun _ _ ↦ hw_star) (isCausalSchedule_const fun _ ↦ w_star) t
      ((hf_slice w_star hw_star).comp measurable_snd)).symm
  have hstar_avg :
      populationRisk ν f w_star = (T : ℝ)⁻¹ * ∑ t : Fin T, ∫ z, f w_star (z t) ∂μT := by
    simp_rw [← hstep3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hT_pos.ne']
  rw [integral_sub (integrable_finsetSum Finset.univ fun t _ ↦ hwt_f_int t)
      (integrable_finsetSum Finset.univ fun t _ ↦ hstar_f_int t),
    integral_finsetSum Finset.univ fun t _ ↦ hwt_f_int t,
    integral_finsetSum Finset.univ fun t _ ↦ hstar_f_int t]
  simp_rw [hstep2] at hstep1
  linarith [mul_sub (T : ℝ)⁻¹ (∑ t : Fin T, ∫ z, f (w t z) (z t) ∂μT)
    (∑ t : Fin T, ∫ z, f w_star (z t) ∂μT)]

/-- **Cesa-Bianchi--Conconi--Gentile online-to-batch risk conversion** under joint measurability of
$(v, \zeta) \mapsto f(v, \zeta)$ and measurable Cesàro decision map (without requiring
`MeasurableAdd₂ V`). -/
theorem online_to_batch_excess_risk_le_of_measurable_cesaro {V Z : Type*} [AddCommGroup V]
    [Module ℝ V] [MeasurableSpace V] {C : Set V} (hC : Convex ℝ C) [MeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] {T : ℕ} (hT : 1 ≤ T) {f : V → Z → ℝ} {M : ℝ}
    (hf_conv : ∀ ζ : Z, ConvexOn ℝ C (fun v ↦ f v ζ)) (hf_bdd : ∀ v ∈ C, ∀ ζ : Z, |f v ζ| ≤ M)
    (hf_meas : Measurable (Function.uncurry f)) {w : Fin T → (Fin T → Z) → V}
    (hw_mem : ∀ t z, w t z ∈ C) (hw_meas : ∀ t : Fin T, Measurable (w t))
    (hw_causal : IsCausalSchedule w) (hces : Measurable (cesaroDecision w))
    {w_star : V} (hw_star : w_star ∈ C) :
    ∫ z, populationRisk ν f (cesaroDecision w z) ∂Measure.pi (fun _ : Fin T ↦ ν) -
        populationRisk ν f w_star ≤
      (T : ℝ)⁻¹ * ∫ z, ((∑ t : Fin T, f (w t z) (z t)) - ∑ t : Fin T, f w_star (z t))
        ∂Measure.pi (fun _ : Fin T ↦ ν) :=
  online_to_batch_excess_risk_le_of_measurable hC ν hT hf_conv hf_bdd
    (fun _ _ ↦ hf_meas.of_uncurry_left) hw_mem hw_causal
    (fun t ↦ hf_meas.comp (((hw_meas t).comp measurable_fst).prodMk measurable_snd))
    (hf_meas.comp ((hces.comp measurable_fst).prodMk measurable_snd)) hw_star

/-- **Cesa-Bianchi--Conconi--Gentile online-to-batch risk conversion**: for jointly measurable
bounded convex losses $f : V \times Z \to \mathbb{R}$ on a convex set $C \subseteq V$ and causal
measurable iterates $w_t : Z^T \to C$, expected excess population risk of $\bar{w}_T$ is at most
$T^{-1}$ times expected cumulative regret. -/
theorem online_to_batch_excess_risk_le {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [MeasurableSpace V] [MeasurableAdd₂ V] [MeasurableSMul ℝ V] {C : Set V} (hC : Convex ℝ C)
    [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν] {T : ℕ} (hT : 1 ≤ T)
    {f : V → Z → ℝ} {M : ℝ} (hf_conv : ∀ ζ : Z, ConvexOn ℝ C (fun v ↦ f v ζ))
    (hf_bdd : ∀ v ∈ C, ∀ ζ : Z, |f v ζ| ≤ M) (hf_meas : Measurable (Function.uncurry f))
    {w : Fin T → (Fin T → Z) → V} (hw_mem : ∀ t z, w t z ∈ C)
    (hw_meas : ∀ t : Fin T, Measurable (w t)) (hw_causal : IsCausalSchedule w)
    {w_star : V} (hw_star : w_star ∈ C) :
    ∫ z, populationRisk ν f (cesaroDecision w z) ∂Measure.pi (fun _ : Fin T ↦ ν) -
        populationRisk ν f w_star ≤
      (T : ℝ)⁻¹ * ∫ z, ((∑ t : Fin T, f (w t z) (z t)) - ∑ t : Fin T, f w_star (z t))
        ∂Measure.pi (fun _ : Fin T ↦ ν) := by
  refine online_to_batch_excess_risk_le_of_measurable_cesaro hC ν hT hf_conv hf_bdd hf_meas
    hw_mem hw_meas hw_causal ?_ hw_star
  rw [cesaroDecision_def]
  exact (Finset.measurable_sum Finset.univ fun t _ ↦ hw_meas t).const_smul _

end OnlineToBatch

end ProbabilityTheory
