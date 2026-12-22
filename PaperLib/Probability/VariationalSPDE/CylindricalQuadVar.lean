module

public import PaperLib.Probability.VariationalSPDE.CylindricalInner

import Mathlib.Probability.Independence.Integration

/-!
# Cylindrical Quadratic Variation

Builds on `CylindricalInner` to establish:

1. `IsCylindricalHSWienerIntegral.norm_sub_sq_eq`: increment Itô isometry
   `E[‖I_b - I_a‖^2] = E[∫_a^b ‖Φ_s‖_HS^2 ds]`.
2. `isCylindricalHSWienerIntegral_hsStepApprox`: elementary step integrands satisfy
   `IsCylindricalHSWienerIntegral`.
3. `IsCylindricalHSWienerIntegral.tendsto_dyadic_quadVar`: $L^1(P)$ convergence of dyadic
   quadratic variation `∑_{k < 2^m} ‖I(t_{k+1}) - I(t_k)‖^2` to `∫_0^t ‖Φ_s‖_HS^2 ds`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### Increment isometry and elementary Wiener integrals -/

section GaussianAndElem

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma memLp_sub_four {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β P)
    (k : κ) {a b : ℝ≥0} (hab : a ≤ b) :
    MemLp (fun ω ↦ β k b ω - β k a ω) 4 P := by
  have hlaw := (hβ.isCylindricalPreBrownian.isPreBrownianReal k).hasLaw_sub_of_le hab
  exact hlaw.memLp (memLp_id_gaussianReal 4)

/-- **Increment Itô isometry** for cylindrical Hilbert–Schmidt Wiener integrals:
for `a ≤ b ≤ T`, `E[‖I b - I a‖^2] = E[∫_a^b ‖Φ_s‖_HS^2 ds]`. -/
theorem IsCylindricalHSWienerIntegral.norm_sub_sq_eq
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T a b : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    {I : ℝ≥0 → Ω → H} (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    ∫ ω, ‖I b ω - I a ω‖ ^ 2 ∂P =
      ∫ ω, (∫ s in Ioc (a : ℝ) (b : ℝ),
        (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  have hind := hI.indicator_Ioc_comp_left hβ hab hbT
    (L := fun _ ↦ ContinuousLinearMap.id ℝ H) stronglyMeasurable_const
    (C := 1) zero_le_one (fun _ ↦ ContinuousLinearMap.norm_id_le)
  have hsq := hind.integral_norm_sq_eq hbT
  have hlhs : (fun ω ↦
      ‖(ContinuousLinearMap.id ℝ H) (I (min (max b a) b) ω - I a ω)‖ ^ 2) =
      fun ω ↦ ‖I b ω - I a ω‖ ^ 2 := by
    funext ω; simp [max_eq_left hab]
  rw [hlhs] at hsq
  refine hsq.trans (integral_congr_ae
    (hI.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω _ ↦ ?_))
  dsimp only
  rw [integral_Icc_eq_integral_Ioc]
  have heq : ∫ s in Ioc (0 : ℝ) (b : ℝ),
      (if s.toNNReal ∈ Ioc a b then (ContinuousLinearMap.id ℝ H).comp (Φ s.toNNReal ω)
        else 0).hilbertSchmidtNorm ^ 2 =
      ∫ s in Ioc (0 : ℝ) (b : ℝ),
        (Ioc (a : ℝ) (b : ℝ)).indicator
          (fun r : ℝ ↦ (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) s := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hiff : s.toNNReal ∈ Ioc a b ↔ s ∈ Ioc (a : ℝ) (b : ℝ) := by
      constructor
      · rintro ⟨h1, h2⟩
        have hs0 : 0 ≤ s := hs.1.le
        exact ⟨by simpa [Real.coe_toNNReal s hs0] using NNReal.coe_lt_coe.mpr h1,
          by simpa [Real.coe_toNNReal s hs0] using NNReal.coe_le_coe.mpr h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Real.lt_toNNReal_iff_coe_lt.mpr h1, Real.toNNReal_le_iff_le_coe.mpr h2⟩
    by_cases hmem : s ∈ Ioc (a : ℝ) (b : ℝ)
    · simp [hiff.mpr hmem, hmem]
    · simp [show s.toNNReal ∉ Ioc a b from fun h ↦ hmem (hiff.mp h), hmem]
  have hinter : Ioc (0 : ℝ) (b : ℝ) ∩ Ioc (a : ℝ) (b : ℝ) = Ioc (a : ℝ) (b : ℝ) :=
    inter_eq_self_of_subset_right (Ioc_subset_Ioc_left a.val_nonneg)
  rw [heq, setIntegral_indicator measurableSet_Ioc, hinter]

omit [TopologicalSpace.SeparableSpace U] in
/-- An elementary step integrand `hsStepApprox e F τ Ψ n` has `cylindricalElemIntegral` as its
cylindrical Hilbert–Schmidt Wiener integral on `[0, T]`. -/
theorem isCylindricalHSWienerIntegral_hsStepApprox
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {n : ℕ} {F : Finset κ} {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Iic n))
    {Ψ : ℕ → Ω → (U →L[ℝ] H)}
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)))
    (hΨ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun r : ℝ≥0 ↦ hsStepApprox e F τ Ψ n (r : ℝ))
      (fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ F n ω) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Φs : ℝ≥0 → Ω → (U →L[ℝ] H) := fun r ↦ hsStepApprox e F τ Ψ n (r : ℝ)
  let E : ℝ≥0 → Ω → H :=
    fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ F n ω
  have hΦs_prog : IsStronglyProgressiveOn ℱ T Φs := by
    intro t _
    have hfun : (fun p : Iic t × Ω ↦ Φs p.1 p.2) = fun p : Iic t × Ω ↦
        ∑ i ∈ Finset.range n,
          {q : Iic t × Ω | (q.1 : ℝ≥0) ∈ Ioc (τ i) (τ (i + 1))}.indicator
            (fun q ↦ ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ i q.2 (e k))) p := by
      funext ⟨⟨s, _⟩, ω⟩
      simp only [Φs, hsStepApprox_def, Set.indicator_apply, Set.mem_ofPred_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : ((s : ℝ≥0) : ℝ) ∈ Ioc (τ i : ℝ) (τ (i + 1) : ℝ) ↔
          s ∈ Ioc (τ i) (τ (i + 1)) := by
        simp [Set.mem_Ioc]
      simp only [hiff]
    rw [hfun]
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    by_cases hτi : τ i ≤ t
    · have hmeas_set : MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)]
          {q : Iic t × Ω | (q.1 : ℝ≥0) ∈ Ioc (τ i) (τ (i + 1))} :=
        (measurable_subtypeVal.comp (@measurable_fst (Iic t) Ω _ (ℱ t))) measurableSet_Ioc
      refine StronglyMeasurable.indicator ?_ hmeas_set
      refine Finset.stronglyMeasurable_fun_sum F fun k hk ↦ ?_
      have hcont : Continuous (fun v : H ↦ (innerSL ℝ (e k)).smulRight v) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ U H (innerSL ℝ (e k))).continuous
      exact hcont.comp_stronglyMeasurable
        (((hΨm i hi_lt k hk).mono (ℱ.mono hτi)).comp_measurable
          (@measurable_snd (Iic t) Ω _ (ℱ t)))
    · have hzero : ({q : Iic t × Ω | (q.1 : ℝ≥0) ∈ Ioc (τ i) (τ (i + 1))}.indicator
          (fun q ↦ ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ i q.2 (e k)))) = 0 := by
        funext ⟨⟨s, hs⟩, ω⟩
        have hnot : (⟨⟨s, hs⟩, ω⟩ : Iic t × Ω) ∉
            {q : Iic t × Ω | (q.1 : ℝ≥0) ∈ Ioc (τ i) (τ (i + 1))} := fun h ↦
          hτi (h.1.le.trans hs)
        exact Set.indicator_of_notMem hnot _
      rw [hzero]; exact stronglyMeasurable_const
  have hΦs_hs (t : ℝ≥0) (_ : t ≤ T) (ω : Ω) : (Φs t ω).IsHilbertSchmidt :=
    hsStepApprox_isHilbertSchmidt e F τ Ψ n (t : ℝ) ω
  have hΦs_ae_eq (ω : Ω) : EqOn
      (fun s : ℝ ↦ (Φs s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (fun s : ℝ ↦ (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) :=
    fun s hs ↦ by simp only [Φs, Real.coe_toNNReal s hs.1]
  have hΦs_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φs s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T) :=
    Eventually.of_forall fun ω ↦
      (integrableOn_hilbertSchmidtNorm_sq_hsStepApprox e F τ Ψ n T ω).congr_fun
        (hΦs_ae_eq ω).symm measurableSet_Icc
  have hΦs_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φs s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have heq :
        (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φs s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
        fun ω ↦
          ∫ s in Icc (0 : ℝ) T, (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2 :=
      funext fun ω ↦ setIntegral_congr_fun measurableSet_Icc (hΦs_ae_eq ω)
    rw [heq]
    simp_rw [integral_hilbertSchmidtNorm_sq_hsStepApprox e F hτ Ψ T]
    refine integrable_finsetSum _ fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    exact (integrable_finsetSum F fun k hk ↦ (hΨ₂ i hi_lt k hk).norm.integrable_sq).const_mul _
  have hmart := hβ.martingale_cylindricalElemIntegral_min e T hτ hΨm hΨ₂
  have hE_eq {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
      E t ω = cylindricalElemIntegral e β (fun i ↦ min (τ i) (min t T)) Ψ F n ω := by
    simp [E, min_eq_left ht]
  have hE_sup : HasContinuousSupMoment ℱ P T 2 E := by
    refine ⟨fun t ht ↦ ?_, fun ω ↦ ?_, ?_⟩
    · have heq : E t = fun ω ↦
          cylindricalElemIntegral e β (fun i ↦ min (τ i) (min t T)) Ψ F n ω :=
        funext (hE_eq ht)
      rw [heq]; exact hmart.1.stronglyAdapted t
    · exact (hmart.2 ω).continuousOn.congr fun t ht ↦ hE_eq ht ω
    · have hMT : MemLp (fun ω ↦
          cylindricalElemIntegral e β (fun i ↦ min (τ i) (min T T)) Ψ F n ω) 2 P := by
        have hmin : (fun ω ↦
            cylindricalElemIntegral e β (fun i ↦ min (τ i) (min T T)) Ψ F n ω) =
            cylindricalElemIntegral e β (fun i ↦ min (τ i) T) Ψ F n := by
          simp only [min_self]
        rw [hmin]
        exact (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min
          e T hτ hΨm hΨ₂).1
      have hdoob := (memLp_and_integral_sq_sSup_norm_Iic_le_of_martingale T hmart.1
        (fun ω ↦ (hmart.2 ω).continuousOn) hMT).1
      have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖E t ω‖) '' Iic T)) =
          fun ω ↦ sSup ((fun t : ℝ≥0 ↦
            ‖cylindricalElemIntegral e β (fun i ↦ min (τ i) (min t T)) Ψ F n ω‖) ''
            Iic T) := by
        funext ω; congr 1; ext r
        exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by dsimp only at h ⊢; rwa [← hE_eq ht ω]⟩,
          fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by dsimp only at h ⊢; rwa [hE_eq ht ω]⟩⟩
      rwa [heq]
  have hE_zero (ω : Ω) : E 0 ω = 0 := by
    simp [E, cylindricalElemIntegral_apply]
  have hE_mean (t : ℝ≥0) (_ : t ≤ T) : ∫ ω, E t ω ∂P = 0 :=
    (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min
      e t hτ hΨm hΨ₂).2
  have hE_iso (t : ℝ≥0) (_ : t ≤ T) : ∫ ω, ‖E t ω‖ ^ 2 ∂P =
      ∫ ω, (∫ s in Icc (0 : ℝ) t, (Φs s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
    have h0 := hβ.isCylindricalPreBrownian.integral_norm_sub_sq_cylindricalElemIntegral
      e t hτ (n₂ := 0) (F₂ := ∅) (τ₂ := fun _ ↦ 0) (fun _ _ _ _ _ ↦ le_rfl)
      (Ψ₁ := Ψ) (Ψ₂ := fun _ _ ↦ 0) hΨm hΨ₂
      (fun _ h ↦ (Nat.not_lt_zero _ h).elim) (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
    have h0' : ∫ ω, ‖E t ω‖ ^ 2 ∂P = ∫ ω, (∫ s in Icc (0 : ℝ) t,
        (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) ∂P := by
      simpa [E, cylindricalElemIntegral_zero, hsStepApprox_def] using h0
    refine h0'.trans (integral_congr_ae (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_))
    simp only [Φs, Real.coe_toNNReal s hs.1]
  refine ⟨hΦs_prog, hΦs_hs, hΦs_ae, hΦs_int, hE_sup, hE_zero, hE_mean, hE_iso, ?_⟩
  intro t _ n' F' τ' Ψ' hτ' hΨ'm hΨ'₂ hlim
  have heq (m : ℕ) :
      ∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ' m i) t) (Ψ' m) (F' m) (n' m) ω -
        E t ω‖ ^ 2 ∂P =
      ∫ ω, (∫ s in Icc (0 : ℝ) t,
        (Φs s.toNNReal ω -
          hsStepApprox e (F' m) (τ' m) (Ψ' m) (n' m) s ω).hilbertSchmidtNorm ^ 2) ∂P := by
    rw [hβ.isCylindricalPreBrownian.integral_norm_sub_sq_cylindricalElemIntegral
      e t (hτ' m) hτ (hΨ'm m) (hΨ'₂ m) hΨm hΨ₂]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ setIntegral_congr_fun
      measurableSet_Icc fun s hs ↦ ?_)
    have hcoe : Φs s.toNNReal ω = hsStepApprox e F τ Ψ n s ω := by
      simp only [Φs, Real.coe_toNNReal s hs.1]
    rw [hcoe]
    have hneg : hsStepApprox e (F' m) (τ' m) (Ψ' m) (n' m) s ω - hsStepApprox e F τ Ψ n s ω =
        -(hsStepApprox e F τ Ψ n s ω - hsStepApprox e (F' m) (τ' m) (Ψ' m) (n' m) s ω) := by
      abel
    rw [hneg, ContinuousLinearMap.hilbertSchmidtNorm_neg]
  exact hlim.congr fun m ↦ (heq m).symm

end GaussianAndElem

/-! ### Dyadic quadratic variation in $L^1(P)$ -/

section QuadraticVariation

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma integral_abs_le_sqrt_integral_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have h1 : Integrable (fun ω ↦ |f ω|) P :=
    ((hf.mono_exponent one_le_two).integrable le_rfl).abs
  have h2 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have hnn : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  set c : ℝ := Real.sqrt (∫ ω, f ω ^ 2 ∂P)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcsq : c ^ 2 = ∫ ω, f ω ^ 2 ∂P := Real.sq_sqrt hnn
  have hint_sq : 0 ≤ ∫ ω, (|f ω| - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (|f ω| - c) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * c * |f ω| + c ^ 2 := by
    funext ω; rw [sub_sq, sq_abs]; ring
  have h2sub : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * |f ω|) P :=
    h2.sub (h1.const_mul (2 * c))
  rw [hexp, integral_add h2sub (integrable_const (c ^ 2)),
    integral_sub h2 (h1.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hint_sq
  rcases hc.eq_or_lt with hc0 | hcpos
  · have h20 : ∫ ω, f ω ^ 2 ∂P = 0 := by rw [← hcsq, ← hc0]; norm_num
    have hae : ∀ᵐ ω ∂P, f ω ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) h2).mp h20
    have h0 : ∫ ω, |f ω| ∂P = 0 :=
      integral_eq_zero_of_ae (hae.mono fun ω hω ↦ by simp [sq_eq_zero_iff.mp hω])
    rw [h0, ← hc0]
  · nlinarith

private lemma setIntegral_Icc_dyadic_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ≥0) (m : ℕ) {g : ℝ → E} (hg : IntegrableOn g (Icc (0 : ℝ) t)) :
    ∫ r in Icc (0 : ℝ) t, g r =
      ∑ k ∈ Finset.range (2 ^ m),
        ∫ r in Ioc ((((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * t : ℝ≥0) : ℝ)
          ((((k + 1 : ℕ) / (2 ^ m : ℝ≥0)) * t : ℝ≥0) : ℝ), g r := by
  let s : ℕ → ℝ := fun k ↦ (((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * t : ℝ≥0)
  have hs_mono : Monotone s := fun a b hab ↦ by
    dsimp only [s]
    exact NNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) zero_le) zero_le)
  have hs0 : s 0 = 0 := by simp [s]
  have hsN : s (2 ^ m) = (t : ℝ) := by simp [s]
  have hg_Ioc : IntegrableOn g (Ioc (0 : ℝ) t) := hg.mono_set Ioc_subset_Icc_self
  have hrec : ∀ N ≤ 2 ^ m, ∫ r in Ioc (0 : ℝ) (s N), g r =
      ∑ k ∈ Finset.range N, ∫ r in Ioc (s k) (s (k + 1)), g r := by
    intro N hN
    induction N with
    | zero => simp [hs0]
    | succ N ih =>
      have hNle : N ≤ 2 ^ m := Nat.le_of_succ_le hN
      have hs0N : 0 ≤ s N := hs0 ▸ hs_mono (Nat.zero_le N)
      have hsN1 : s N ≤ s (N + 1) := hs_mono (Nat.le_succ N)
      have hsub1 : Ioc (0 : ℝ) (s N) ⊆ Ioc (0 : ℝ) t :=
        Ioc_subset_Ioc_right (hsN ▸ hs_mono hNle)
      have hsub2 : Ioc (s N) (s (N + 1)) ⊆ Ioc (0 : ℝ) t :=
        Ioc_subset_Ioc hs0N (hsN ▸ hs_mono hN)
      have hunion : Ioc (0 : ℝ) (s (N + 1)) = Ioc (0 : ℝ) (s N) ∪ Ioc (s N) (s (N + 1)) :=
        (Ioc_union_Ioc_eq_Ioc hs0N hsN1).symm
      rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hg_Ioc.mono_set hsub1) (hg_Ioc.mono_set hsub2), Finset.sum_range_succ, ih hNle]
  rw [integral_Icc_eq_integral_Ioc, ← hsN]
  exact hrec (2 ^ m) le_rfl

private lemma abs_sq_sub_le_amgm {a b d η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdiff : |a - b| ≤ d) (hη : 0 < η) :
    |a ^ 2 - b ^ 2| ≤ (1 / (2 * η)) * d ^ 2 + η * (a ^ 2 + b ^ 2) := by
  have hab : 0 ≤ a + b := add_nonneg ha hb
  have hfact : |a ^ 2 - b ^ 2| ≤ d * (a + b) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg hab]
    exact mul_le_mul_of_nonneg_right hdiff hab
  have hne : η ≠ 0 := hη.ne'
  have hmul : 2 * η * (d * (a + b)) ≤ d ^ 2 + η ^ 2 * (a + b) ^ 2 := by
    nlinarith [sq_nonneg (d - η * (a + b))]
  have hamgm : d * (a + b) ≤ (1 / (2 * η)) * d ^ 2 + (η / 2) * (a + b) ^ 2 := by
    calc d * (a + b) = (2 * η * (d * (a + b))) / (2 * η) := by field_simp [hne]
      _ ≤ (d ^ 2 + η ^ 2 * (a + b) ^ 2) / (2 * η) :=
          div_le_div_of_nonneg_right hmul (by positivity)
      _ = (1 / (2 * η)) * d ^ 2 + (η / 2) * (a + b) ^ 2 := by field_simp [hne]
  nlinarith [sq_nonneg (a - b)]

private lemma integrable_setIntegral_Icc_hs
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {T t : ℝ≥0} (ht : t ≤ T)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    Integrable
      (fun ω ↦ ∫ r in Icc (0 : ℝ) t, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
  have hprog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e
    hI.isStronglyProgressiveOn (fun _ ht' ↦ hI.isHilbertSchmidt ht')
  have hsm := (hprog.stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t)
  refine hI.integrable_integral_hilbertSchmidtNorm_sq.mono' hsm.aestronglyMeasurable ?_
  filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
  exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ hr ↦ ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr ht)⟩)

private lemma integrable_setIntegral_Ioc_hs
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    Integrable (fun ω ↦
      ∫ r in Ioc (a : ℝ) (b : ℝ), (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
  have hprog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e
    hI.isStronglyProgressiveOn (fun _ ht' ↦ hI.isHilbertSchmidt ht')
  have h1 := (hprog.stronglyMeasurable_setIntegral_Icc hbT).mono (ℱ.le _)
  have h2 := (hprog.stronglyMeasurable_setIntegral_Icc (hab.trans hbT)).mono (ℱ.le _)
  refine hI.integrable_integral_hilbertSchmidtNorm_sq.mono'
    ((h1.sub h2).aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
    dsimp only [Pi.sub_apply]
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
    have hIoc := hω.mono_set (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hbT)))
    have hunion : Ioc (0 : ℝ) (b : ℝ) = Ioc (0 : ℝ) (a : ℝ) ∪ Ioc (a : ℝ) (b : ℝ) :=
      (Ioc_union_Ioc_eq_Ioc a.val_nonneg (NNReal.coe_le_coe.mpr hab)).symm
    rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hIoc.mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hab)))
      (hIoc.mono_set (Ioc_subset_Ioc_left a.val_nonneg))]
    ring
  · filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]
    exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hr ↦
        ⟨a.val_nonneg.trans hr.1.le, hr.2.trans (NNReal.coe_le_coe.mpr hbT)⟩)

private lemma sum_integral_dyadic_inc_sq_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T t : ℝ≥0}
    (ht : t ≤ T) (m : ℕ) {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    ∑ k ∈ Finset.range (2 ^ m),
        ∫ ω, ‖I (((k + 1 : ℕ) / (2 ^ m : ℝ≥0)) * t) ω -
          I (((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * t) ω‖ ^ 2 ∂P ≤
      ∫ ω, (∫ r in Icc (0 : ℝ) T, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  let s : ℕ → ℝ≥0 := fun k ↦ ((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * t
  have hs_le {a b : ℕ} (hab : a ≤ b) : s a ≤ s b :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) zero_le)
      zero_le
  have hs_le_t {k : ℕ} (hk : k ≤ 2 ^ m) : s k ≤ t := by
    calc s k ≤ s (2 ^ m) := hs_le hk
      _ = t := by simp [s]
  have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
      ∫ ω, ‖I (s (k + 1)) ω - I (s k) ω‖ ^ 2 ∂P =
        ∫ ω, (∫ r in Ioc (s k : ℝ) (s (k + 1) : ℝ),
          (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
    hI.norm_sub_sq_eq hβ (hs_le (Nat.le_succ k))
      ((hs_le_t (Finset.mem_range.mp hk)).trans ht)
  have hint_k (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
      Integrable (fun ω ↦ ∫ r in Ioc (s k : ℝ) (s (k + 1) : ℝ),
        (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
    integrable_setIntegral_Ioc_hs (hs_le (Nat.le_succ k))
      ((hs_le_t (Finset.mem_range.mp hk)).trans ht) hI
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ hint_k]
  refine integral_mono_ae (integrable_finsetSum _ hint_k)
    hI.integrable_integral_hilbertSchmidtNorm_sq ?_
  filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
  rw [← setIntegral_Icc_dyadic_sum t m
    (hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)))]
  exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ hr ↦ ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr ht)⟩)

omit [TopologicalSpace.SeparableSpace U] in
private lemma hilbertSchmidtNorm_sq_hsStepApprox_of_mem
    (e : HilbertBasis κ ℝ U) (F : Finset κ) {n : ℕ} {τ : ℕ → ℝ≥0}
    (hτ : MonotoneOn τ (Iic n)) (Ψ : ℕ → Ω → (U →L[ℝ] H)) {i : ℕ} (hi : i < n)
    {r : ℝ≥0} (hr : r ∈ Ioc (τ i) (τ (i + 1))) (ω : Ω) :
    (hsStepApprox e F τ Ψ n (r : ℝ) ω).hilbertSchmidtNorm ^ 2 =
      ∑ l ∈ F, ‖Ψ i ω (e l)‖ ^ 2 := by
  classical
  have huniq : ∀ j ∈ Finset.range n, j ≠ i →
      (r : ℝ) ∉ Ioc (τ j : ℝ) (τ (j + 1) : ℝ) := by
    intro j hj hji hrj
    have hrj' : r ∈ Ioc (τ j) (τ (j + 1)) :=
      ⟨NNReal.coe_lt_coe.mp hrj.1, NNReal.coe_le_coe.mp hrj.2⟩
    have hj_lt : j < n := Finset.mem_range.mp hj
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have hle : τ (j + 1) ≤ τ i :=
        hτ (mem_Iic.mpr (Nat.succ_le_of_lt hlt |>.trans hi.le))
          (mem_Iic.mpr hi.le) (Nat.succ_le_of_lt hlt)
      exact not_lt_of_ge (hrj'.2.trans hle) hr.1
    · have hle : τ (i + 1) ≤ τ j :=
        hτ (mem_Iic.mpr (Nat.succ_le_of_lt hgt |>.trans hj_lt.le))
          (mem_Iic.mpr hj_lt.le) (Nat.succ_le_of_lt hgt)
      exact not_lt_of_ge (hr.2.trans hle) hrj'.1
  have hr_coe : (r : ℝ) ∈ Ioc (τ i : ℝ) (τ (i + 1) : ℝ) :=
    ⟨NNReal.coe_lt_coe.mpr hr.1, NNReal.coe_le_coe.mpr hr.2⟩
  have heq_op : hsStepApprox e F τ Ψ n (r : ℝ) ω =
      ∑ l ∈ F, (innerSL ℝ (e l)).smulRight (Ψ i ω (e l)) := by
    simp only [hsStepApprox_def]
    rw [Finset.sum_eq_single i
      (fun j hj hji ↦ Set.indicator_of_notMem (huniq j hj hji) _)
      (fun h ↦ (h (Finset.mem_range.mpr hi)).elim)]
    exact Set.indicator_of_mem hr_coe _
  have hhs := hsStepApprox_isHilbertSchmidt e F τ Ψ n (r : ℝ) ω
  rw [← hhs.tsum_norm_sq_apply e, tsum_eq_sum (s := F)]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have happ : hsStepApprox e F τ Ψ n (r : ℝ) ω (e l) = Ψ i ω (e l) := by
      rw [heq_op, sum_apply]
      rw [Finset.sum_eq_single l (fun j _ hjl ↦ by
        simp [ContinuousLinearMap.smulRight_apply, e.orthonormal.2 hjl])
        (fun h ↦ (h hl).elim)]
      simp [ContinuousLinearMap.smulRight_apply, e.orthonormal.1 l]
    rw [happ]
  · intro l hl
    have happ : hsStepApprox e F τ Ψ n (r : ℝ) ω (e l) = 0 := by
      rw [heq_op, sum_apply]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hjl : j ≠ l := fun h ↦ hl (h ▸ hj)
        simp [ContinuousLinearMap.smulRight_apply, e.orthonormal.2 hjl]
    simp [happ]

private lemma tendsto_dyadic_quadVar_elem
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) {T t : ℝ≥0}
    (ht : t ≤ T) {n : ℕ} {F : Finset κ} {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Iic n))
    {Ψ : ℕ → Ω → (U →L[ℝ] H)}
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)))
    (hΨ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P)
    {R : ℝ} (hR0 : 0 ≤ R) (hRbd : ∀ i < n, ∀ k ∈ F, ∀ ω, ‖Ψ i ω (e k)‖ ≤ R) :
    let E : ℝ≥0 → Ω → H :=
      fun s ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) s) Ψ F n ω
    let Φs : ℝ≥0 → Ω → (U →L[ℝ] H) := fun r ↦ hsStepApprox e F τ Ψ n (r : ℝ)
    Tendsto (fun m : ℕ ↦ ∫ ω,
      |(∑ k ∈ Finset.range (2 ^ m),
          ‖E (((k + 1 : ℕ) / (2 ^ m : ℝ≥0)) * t) ω -
            E (((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * t) ω‖ ^ 2) -
        (∫ s in Icc (0 : ℝ) t, (Φs s.toNNReal ω).hilbertSchmidtNorm ^ 2)| ∂P)
      atTop (𝓝 0) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro E Φs
  rcases eq_or_ne t 0 with rfl | ht0
  · have h0 : ∀ m : ℕ, ∫ ω, |(∑ k ∈ Finset.range (2 ^ m),
        ‖E (((k + 1 : ℕ) / (2 ^ m : ℝ≥0)) * 0) ω -
          E (((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * 0) ω‖ ^ 2) -
        (∫ s in Icc (0 : ℝ) (0 : ℝ≥0),
          (Φs s.toNNReal ω).hilbertSchmidtNorm ^ 2)| ∂P = 0 := by
      intro m; simp
    simp_rw [h0]; exact tendsto_const_nhds
  have htpos : (0 : ℝ≥0) < t := pos_iff_ne_zero.mpr ht0
  have hE_wiener := isCylindricalHSWienerIntegral_hsStepApprox hβ e T hτ hΨm hΨ₂
  have hΦs_int_on (b : ℝ≥0) (ω : Ω) :
      IntegrableOn (fun r : ℝ ↦ (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) b) :=
    (integrableOn_hilbertSchmidtNorm_sq_hsStepApprox e F τ Ψ n b ω).congr_fun
      (fun r hr ↦ by simp only [Φs, Real.coe_toNNReal r hr.1]) measurableSet_Icc
  let s : ℕ → ℕ → ℝ≥0 := fun m k ↦ ((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * t
  have hs_lt {m a b : ℕ} (hab : a < b) : s m a < s m b := by
    have hpos : (0 : ℝ≥0) < (2 ^ m : ℝ≥0) := pow_pos (by norm_num) m
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hpos) htpos
  have hs_le {m a b : ℕ} (hab : a ≤ b) : s m a ≤ s m b :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) zero_le)
      zero_le
  have hs_le_t {m k : ℕ} (hk : k ≤ 2 ^ m) : s m k ≤ t := by
    calc s m k ≤ s m (2 ^ m) := hs_le hk
      _ = t := by simp [s]
  have hs_step (m k : ℕ) : (s m (k + 1) : ℝ) - (s m k : ℝ) = (t : ℝ) / (2 : ℝ) ^ m := by
    simp only [s, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
    ring
  have hΦs_bd (r : ℝ≥0) (ω : Ω) :
      (Φs r ω).hilbertSchmidtNorm ^ 2 ≤ (F.card : ℝ) * R ^ 2 := by
    by_cases hmem : ∃ i < n, r ∈ Ioc (τ i) (τ (i + 1))
    · obtain ⟨i, hi, hri⟩ := hmem
      rw [hilbertSchmidtNorm_sq_hsStepApprox_of_mem e F hτ Ψ hi hri ω]
      calc ∑ l ∈ F, ‖Ψ i ω (e l)‖ ^ 2
          ≤ ∑ _l ∈ F, R ^ 2 := Finset.sum_le_sum fun l hl ↦
            pow_le_pow_left₀ (norm_nonneg _) (hRbd i hi l hl ω) 2
        _ = (F.card : ℝ) * R ^ 2 := by simp
    · push Not at hmem
      have hzero : Φs r ω = 0 := by
        simp only [Φs, hsStepApprox_def]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot : (r : ℝ) ∉ Ioc (τ i : ℝ) (τ (i + 1) : ℝ) := fun hr ↦
          hmem i (Finset.mem_range.mp hi) ⟨NNReal.coe_lt_coe.mp hr.1, NNReal.coe_le_coe.mp hr.2⟩
        exact Set.indicator_of_notMem hnot _
      rw [hzero, ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero]
      positivity
  let Z : ℕ → ℕ → Ω → ℝ := fun m k ω ↦
    ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2 -
      ∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2
  let Bad : ℕ → Finset ℕ := fun m ↦
    (Finset.range (2 ^ m)).filter fun k ↦ ∃ i ≤ n, s m k < τ i ∧ τ i < s m (k + 1)
  let Good : ℕ → Finset ℕ := fun m ↦
    (Finset.range (2 ^ m)).filter fun k ↦ ¬ ∃ i ≤ n, s m k < τ i ∧ τ i < s m (k + 1)
  have hBad_card (m : ℕ) : (Bad m).card ≤ n + 1 := by
    let f : ℕ → ℕ := fun k ↦
      if h : ∃ i ≤ n, s m k < τ i ∧ τ i < s m (k + 1) then Classical.choose h else 0
    have hmaps : MapsTo f (Bad m) (Finset.range (n + 1)) := by
      intro k hk
      have hcond : ∃ i ≤ n, s m k < τ i ∧ τ i < s m (k + 1) := (Finset.mem_filter.mp hk).2
      have hspec := Classical.choose_spec hcond
      simp only [f, hcond, ↓reduceDIte, Finset.mem_coe, Finset.mem_range]
      omega
    have hinj : InjOn f (Bad m) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hc₁ := (Finset.mem_filter.mp hk₁).2
      have hc₂ := (Finset.mem_filter.mp hk₂).2
      have hs₁ := Classical.choose_spec hc₁
      have hs₂ := Classical.choose_spec hc₂
      have hf1 : f k₁ = Classical.choose hc₁ := by simp only [f, hc₁, ↓reduceDIte]
      have hf2 : f k₂ = Classical.choose hc₂ := by simp only [f, hc₂, ↓reduceDIte]
      have hτeq : τ (Classical.choose hc₁) = τ (Classical.choose hc₂) := by
        rw [← hf1, ← hf2, heq]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : s m (k₁ + 1) ≤ s m k₂ := hs_le (Nat.succ_le_of_lt hlt)
        exact not_lt_of_ge hle (hs₂.2.1.trans (hτeq.symm ▸ hs₁.2.2))
      · have hle : s m (k₂ + 1) ≤ s m k₁ := hs_le (Nat.succ_le_of_lt hgt)
        exact not_lt_of_ge hle (hs₁.2.1.trans (hτeq ▸ hs₂.2.2))
    simpa using Finset.card_le_card_of_injOn f hmaps hinj
  have hQ_inc_le (m k : ℕ) (ω : Ω) :
      ∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
        (F.card : ℝ) * R ^ 2 * ((t : ℝ) / 2 ^ m) := by
    calc ∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
            (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2
        ≤ ∫ _r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ), ((F.card : ℝ) * R ^ 2) :=
          setIntegral_mono_on
            ((hΦs_int_on (s m (k + 1)) ω).mono_set
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (s m k).val_nonneg)))
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun r _ ↦ hΦs_bd r.toNNReal ω
      _ = (F.card : ℝ) * R ^ 2 * ((t : ℝ) / 2 ^ m) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal
              (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hs_le (Nat.le_succ k)))),
            smul_eq_mul, hs_step, mul_comm]
  have hZ_int (m k : ℕ) (hk : k < 2 ^ m) : Integrable (Z m k) P := by
    have h1 : Integrable (fun ω ↦ ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2) P :=
      ((hE_wiener.hasContinuousSupMoment.memLp_eval ((hs_le_t hk).trans ht)).sub
        (hE_wiener.hasContinuousSupMoment.memLp_eval ((hs_le_t hk.le).trans ht))).norm.integrable_sq
    have h2 := integrable_setIntegral_Ioc_hs (hs_le (Nat.le_succ k))
      ((hs_le_t hk).trans ht) hE_wiener
    exact h1.sub h2
  have hBad_int_le (m k : ℕ) (hk : k < 2 ^ m) :
      ∫ ω, |Z m k ω| ∂P ≤ 2 * (F.card : ℝ) * R ^ 2 * ((t : ℝ) / 2 ^ m) := by
    have h1 : Integrable (fun ω ↦ ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2) P :=
      ((hE_wiener.hasContinuousSupMoment.memLp_eval ((hs_le_t hk).trans ht)).sub
        (hE_wiener.hasContinuousSupMoment.memLp_eval ((hs_le_t hk.le).trans ht))).norm.integrable_sq
    have h2 := integrable_setIntegral_Ioc_hs (hs_le (Nat.le_succ k))
      ((hs_le_t hk).trans ht) hE_wiener
    have hle_pt (ω : Ω) : |Z m k ω| ≤
        ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2 +
          ∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
            (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
      have hnn1 : 0 ≤ ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ ∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
          (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
      rw [abs_le]; constructor <;> linarith
    have hiso := hE_wiener.norm_sub_sq_eq hβ (hs_le (Nat.le_succ k))
      ((hs_le_t hk).trans ht)
    have hbound2 : ∫ ω, (∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
        (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤
        (F.card : ℝ) * R ^ 2 * ((t : ℝ) / 2 ^ m) := by
      calc ∫ ω, (∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
              (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P
          ≤ ∫ _ω, ((F.card : ℝ) * R ^ 2 * ((t : ℝ) / 2 ^ m)) ∂P :=
            integral_mono h2 (integrable_const _) (hQ_inc_le m k)
        _ = (F.card : ℝ) * R ^ 2 * ((t : ℝ) / 2 ^ m) := by
            rw [integral_const, probReal_univ, one_smul]
    calc ∫ ω, |Z m k ω| ∂P
        ≤ ∫ ω, (‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2 +
            ∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
              (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
          integral_mono (hZ_int m k hk).abs (h1.fun_add h2) hle_pt
      _ = (∫ ω, ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2 ∂P) +
          (∫ ω, (∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
            (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) := integral_add h1 h2
      _ = 2 * ∫ ω, (∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
            (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by rw [hiso]; ring
      _ ≤ 2 * ((F.card : ℝ) * R ^ 2 * ((t : ℝ) / 2 ^ m)) := by linarith
      _ = 2 * (F.card : ℝ) * R ^ 2 * ((t : ℝ) / 2 ^ m) := by ring
  have hGood_repr (m k : ℕ) (hk : k ∈ Good m) :
      (∃ i < n, τ i ≤ s m k ∧ s m (k + 1) ≤ τ (i + 1) ∧
        ∀ ω, Z m k ω = ∑ l₁ ∈ F, ∑ l₂ ∈ F,
          ((β l₁ (s m (k + 1)) ω - β l₁ (s m k) ω) *
            (β l₂ (s m (k + 1)) ω - β l₂ (s m k) ω) -
            (if l₁ = l₂ then (s m (k + 1) : ℝ) - (s m k : ℝ) else 0)) *
          ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ) ∨
      (∀ ω, Z m k ω = 0) := by
    have hno : ∀ i ≤ n, ¬ (s m k < τ i ∧ τ i < s m (k + 1)) := by
      have h := (Finset.mem_filter.mp hk).2
      push Not at h; intro i hi hlt; exact (h i hi hlt.1).not_gt hlt.2
    have hlt_ab : s m k < s m (k + 1) := hs_lt (Nat.lt_succ_self k)
    have hterm_zero (i : ℕ) (hi : i < n)
        (hnot : ¬ (τ i ≤ s m k ∧ s m (k + 1) ≤ τ (i + 1))) :
        ∀ l ω, (β l (min (τ (i + 1)) (s m (k + 1))) ω - β l (min (τ i) (s m (k + 1))) ω) -
          (β l (min (τ (i + 1)) (s m k)) ω - β l (min (τ i) (s m k)) ω) = 0 := by
      intro l ω
      have hcase1 : τ (i + 1) ≤ s m k ∨ s m (k + 1) ≤ τ i := by
        by_contra hc
        push Not at hc
        have h1 : τ i ≤ s m k := le_of_not_gt fun hgt ↦ hno i hi.le ⟨hgt, hc.2⟩
        have h2 : s m (k + 1) ≤ τ (i + 1) :=
          le_of_not_gt fun hlt ↦ hno (i + 1) (Nat.succ_le_of_lt hi) ⟨hc.1, hlt⟩
        exact hnot ⟨h1, h2⟩
      rcases hcase1 with hle | hge
      · have hτi_le : τ i ≤ s m k :=
          (hτ (mem_Iic.mpr hi.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)).trans hle
        rw [min_eq_left (hle.trans hlt_ab.le), min_eq_left (hτi_le.trans hlt_ab.le),
          min_eq_left hle, min_eq_left hτi_le, sub_self]
      · have hτi1_ge : s m (k + 1) ≤ τ (i + 1) :=
          hge.trans (hτ (mem_Iic.mpr hi.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i))
        rw [min_eq_right hτi1_ge, min_eq_right hge,
          min_eq_right (hlt_ab.le.trans hτi1_ge), min_eq_right (hlt_ab.le.trans hge)]
        ring
    by_cases hex : ∃ i < n, τ i ≤ s m k ∧ s m (k + 1) ≤ τ (i + 1)
    · left
      obtain ⟨i, hi, hle1, hle2⟩ := hex
      refine ⟨i, hi, hle1, hle2, fun ω ↦ ?_⟩
      have huniq : ∀ j < n, j ≠ i → ¬ (τ j ≤ s m k ∧ s m (k + 1) ≤ τ (j + 1)) := by
        intro j hj hji ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hle : τ (j + 1) ≤ τ i :=
            hτ (mem_Iic.mpr (Nat.succ_le_of_lt hlt |>.trans hi.le))
              (mem_Iic.mpr hi.le) (Nat.succ_le_of_lt hlt)
          exact not_lt_of_ge (h2.trans (hle.trans hle1)) hlt_ab
        · have hle : τ (i + 1) ≤ τ j :=
            hτ (mem_Iic.mpr (Nat.succ_le_of_lt hgt |>.trans hj.le))
              (mem_Iic.mpr hj.le) (Nat.succ_le_of_lt hgt)
          exact not_lt_of_ge (hle2.trans (hle.trans h1)) hlt_ab
      have hE_diff : E (s m (k + 1)) ω - E (s m k) ω =
          ∑ l ∈ F, (β l (s m (k + 1)) ω - β l (s m k) ω) • Ψ i ω (e l) := by
        simp only [E, cylindricalElemIntegral_apply, ← Finset.sum_sub_distrib, ← sub_smul]
        rw [Finset.sum_eq_single i (fun j hj hji ↦ Finset.sum_eq_zero fun l _ ↦ by
            rw [hterm_zero j (Finset.mem_range.mp hj)
              (huniq j (Finset.mem_range.mp hj) hji) l ω, zero_smul])
          (fun h ↦ (h (Finset.mem_range.mpr hi)).elim)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [min_eq_right hle2, min_eq_left (hle1.trans hlt_ab.le),
          min_eq_right (hlt_ab.le.trans hle2), min_eq_left hle1]
        congr 1; ring
      have hQ_eq : ∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
          (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2 =
          ((s m (k + 1) : ℝ) - (s m k : ℝ)) * ∑ l ∈ F, ‖Ψ i ω (e l)‖ ^ 2 := by
        have hconst : ∀ r ∈ Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
            (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2 = ∑ l ∈ F, ‖Ψ i ω (e l)‖ ^ 2 := by
          intro r hr
          exact hilbertSchmidtNorm_sq_hsStepApprox_of_mem e F hτ Ψ hi
            ⟨hle1.trans_lt (Real.lt_toNNReal_iff_coe_lt.mpr hr.1),
              (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hle2⟩ ω
        rw [setIntegral_congr_fun measurableSet_Ioc hconst, setIntegral_const, Measure.real,
          Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hlt_ab.le)), smul_eq_mul]
      dsimp only [Z]
      rw [hE_diff, hQ_eq, ← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hQ_dbl : ((s m (k + 1) : ℝ) - (s m k : ℝ)) * ∑ l ∈ F, ‖Ψ i ω (e l)‖ ^ 2 =
          ∑ l₁ ∈ F, ∑ l₂ ∈ F,
            (if l₁ = l₂ then (s m (k + 1) : ℝ) - (s m k : ℝ) else 0) *
              ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
        rw [Finset.sum_eq_single l₁ (fun l₂ _ hne ↦ by simp [hne.symm])
          (fun h ↦ (h hl₁).elim)]
        simp
      rw [hQ_dbl, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l₂ _ ↦ by ring
    · right
      push Not at hex
      intro ω
      have hE_zero : E (s m (k + 1)) ω - E (s m k) ω = 0 := by
        simp only [E, cylindricalElemIntegral_apply, ← Finset.sum_sub_distrib, ← sub_smul]
        exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun l _ ↦ by
          have hnot : ¬ (τ i ≤ s m k ∧ s m (k + 1) ≤ τ (i + 1)) :=
            fun ⟨h1, h2⟩ ↦ (hex i (Finset.mem_range.mp hi) h1).not_ge h2
          rw [hterm_zero i (Finset.mem_range.mp hi) hnot l ω, zero_smul]
      have hQ_zero : ∫ r in Ioc (s m k : ℝ) (s m (k + 1) : ℝ),
          (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2 = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
        have hzero_op : Φs r.toNNReal ω = 0 := by
          simp only [Φs, hsStepApprox_def]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi_lt : i < n := Finset.mem_range.mp hi
          have hnot : (r.toNNReal : ℝ) ∉ Ioc (τ i : ℝ) (τ (i + 1) : ℝ) := by
            rintro ⟨h1, h2⟩
            have h1' : τ i < r.toNNReal := NNReal.coe_lt_coe.mp h1
            have h2' : r.toNNReal ≤ τ (i + 1) := NNReal.coe_le_coe.mp h2
            have hle1 : τ i ≤ s m k := le_of_not_gt fun hgt ↦
              hno i hi_lt.le ⟨hgt, h1'.trans_le (Real.toNNReal_le_iff_le_coe.mpr hr.2)⟩
            have hle2 : s m (k + 1) ≤ τ (i + 1) := le_of_not_gt fun hlt ↦
              hno (i + 1) (Nat.succ_le_of_lt hi_lt)
                ⟨(Real.lt_toNNReal_iff_coe_lt.mpr hr.1).trans_le h2', hlt⟩
            exact (hex i hi_lt hle1).not_ge hle2
          exact Set.indicator_of_notMem hnot _
        simp [hzero_op]
      simp [Z, hE_zero, hQ_zero]
  let C_elem : ℝ := (6 * (F.card : ℝ) ^ 4 + 2 * (F.card : ℝ) ^ 2) * R ^ 4
  have hC_elem_nn : 0 ≤ C_elem := by positivity
  have hGood_meas (m k : ℕ) (hk : k ∈ Good m) :
      StronglyMeasurable[ℱ (s m (k + 1))] (Z m k) := by
    rcases hGood_repr m k hk with ⟨i, hi, hle1, _, hrepr⟩ | hzero
    · have hfun : Z m k = fun ω ↦ ∑ l₁ ∈ F, ∑ l₂ ∈ F,
          ((β l₁ (s m (k + 1)) ω - β l₁ (s m k) ω) *
            (β l₂ (s m (k + 1)) ω - β l₂ (s m k) ω) -
            (if l₁ = l₂ then (s m (k + 1) : ℝ) - (s m k : ℝ) else 0)) *
          ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ := funext hrepr
      rw [hfun]
      refine Finset.stronglyMeasurable_fun_sum F fun l₁ hl₁ ↦
        Finset.stronglyMeasurable_fun_sum F fun l₂ hl₂ ↦ ?_
      have hb1 : StronglyMeasurable[ℱ (s m (k + 1))]
          (fun ω ↦ β l₁ (s m (k + 1)) ω - β l₁ (s m k) ω) :=
        (hβ.isCylindricalPreBrownian.stronglyAdapted l₁ (s m (k + 1))).sub
          ((hβ.isCylindricalPreBrownian.stronglyAdapted l₁ (s m k)).mono
            (ℱ.mono (hs_le (Nat.le_succ k))))
      have hb2 : StronglyMeasurable[ℱ (s m (k + 1))]
          (fun ω ↦ β l₂ (s m (k + 1)) ω - β l₂ (s m k) ω) :=
        (hβ.isCylindricalPreBrownian.stronglyAdapted l₂ (s m (k + 1))).sub
          ((hβ.isCylindricalPreBrownian.stronglyAdapted l₂ (s m k)).mono
            (ℱ.mono (hs_le (Nat.le_succ k))))
      have hψ1 := (hΨm i hi l₁ hl₁).mono (ℱ.mono (hle1.trans (hs_le (Nat.le_succ k))))
      have hψ2 := (hΨm i hi l₂ hl₂).mono (ℱ.mono (hle1.trans (hs_le (Nat.le_succ k))))
      exact ((hb1.mul hb2).sub stronglyMeasurable_const).mul (hψ1.inner hψ2)
    · have : Z m k = 0 := funext hzero
      rw [this]; exact stronglyMeasurable_const
  have hinner_bd {i : ℕ} (hi : i < n) {l₁ l₂ : κ} (hl₁ : l₁ ∈ F) (hl₂ : l₂ ∈ F) :
      MemLp (fun ω ↦ ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ) ∞ P := by
    have hsm : AEStronglyMeasurable (fun ω ↦ ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ) P :=
      (((hΨm i hi l₁ hl₁).mono (ℱ.le _)).inner
        ((hΨm i hi l₂ hl₂).mono (ℱ.le _))).aestronglyMeasurable
    exact memLp_top_of_bound hsm (R ^ 2) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      calc |⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ|
          ≤ ‖Ψ i ω (e l₁)‖ * ‖Ψ i ω (e l₂)‖ := abs_real_inner_le_norm _ _
        _ ≤ R * R :=
            mul_le_mul (hRbd i hi l₁ hl₁ ω) (hRbd i hi l₂ hl₂ ω) (norm_nonneg _) hR0
        _ = R ^ 2 := by ring)
  have h442 : ENNReal.HolderTriple 4 4 2 := ⟨by
    change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ =
      ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
    congr 1; apply NNReal.coe_injective; push_cast; norm_num⟩
  have hGood_memLp (m k : ℕ) (hk : k ∈ Good m) : MemLp (Z m k) 2 P := by
    rcases hGood_repr m k hk with ⟨i, hi, _, _, hrepr⟩ | hzero
    · have hfun : Z m k = fun ω ↦ ∑ l₁ ∈ F, ∑ l₂ ∈ F,
          ((β l₁ (s m (k + 1)) ω - β l₁ (s m k) ω) *
            (β l₂ (s m (k + 1)) ω - β l₂ (s m k) ω) -
            (if l₁ = l₂ then (s m (k + 1) : ℝ) - (s m k : ℝ) else 0)) *
          ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ := funext hrepr
      rw [hfun]
      refine memLp_finsetSum F fun l₁ hl₁ ↦ memLp_finsetSum F fun l₂ hl₂ ↦ ?_
      have hb1 := memLp_sub_four hβ l₁ (hs_le (m := m) (Nat.le_succ k))
      have hb2 := memLp_sub_four hβ l₂ (hs_le (m := m) (Nat.le_succ k))
      have hprod : MemLp (fun ω ↦ (β l₁ (s m (k + 1)) ω - β l₁ (s m k) ω) *
          (β l₂ (s m (k + 1)) ω - β l₂ (s m k) ω)) 2 P :=
        hb1.fun_mul hb2 (hpqr := h442)
      have hη : MemLp (fun ω ↦ (β l₁ (s m (k + 1)) ω - β l₁ (s m k) ω) *
          (β l₂ (s m (k + 1)) ω - β l₂ (s m k) ω) -
          (if l₁ = l₂ then (s m (k + 1) : ℝ) - (s m k : ℝ) else 0)) 2 P :=
        hprod.sub (memLp_const _)
      exact hη.fun_mul (hinner_bd hi hl₁ hl₂) (hpqr := ⟨by simp⟩)
    · have : Z m k = 0 := funext hzero
      rw [this]; exact MemLp.zero
  have hGood_sq_le (m k : ℕ) (hk : k ∈ Good m) :
      ∫ ω, Z m k ω ^ 2 ∂P ≤ C_elem * ((t : ℝ) / (2 : ℝ) ^ m) ^ 2 := by
    rcases hGood_repr m k hk with ⟨i, hi, _, _, hrepr⟩ | hzero
    · have hpt (ω : Ω) : Z m k ω ^ 2 ≤
          2 * R ^ 4 * (F.card : ℝ) ^ 3 *
            (∑ l ∈ F, (β l (s m (k + 1)) ω - β l (s m k) ω) ^ 4) +
          2 * (F.card : ℝ) ^ 2 * R ^ 4 * ((t : ℝ) / (2 : ℝ) ^ m) ^ 2 := by
        let c : κ → ℝ := fun l ↦ β l (s m (k + 1)) ω - β l (s m k) ω
        set S₁ : ℝ := ∑ l₁ ∈ F, ∑ l₂ ∈ F,
          (c l₁ * c l₂) * ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ
        set S₂ : ℝ := ∑ l₁ ∈ F, ∑ l₂ ∈ F,
          (if l₁ = l₂ then (s m (k + 1) : ℝ) - (s m k : ℝ) else 0) *
            ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ
        have h1 : |S₁| ≤ R ^ 2 * (∑ l ∈ F, |c l|) ^ 2 := by
          calc |S₁|
              ≤ ∑ l₁ ∈ F, |∑ l₂ ∈ F,
                  (c l₁ * c l₂) * ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ l₁ ∈ F, ∑ l₂ ∈ F,
                  |(c l₁ * c l₂) * ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ| :=
                Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ l₁ ∈ F, ∑ l₂ ∈ F, (|c l₁| * |c l₂|) * R ^ 2 := by
                refine Finset.sum_le_sum fun l₁ hl₁ ↦ Finset.sum_le_sum fun l₂ hl₂ ↦ ?_
                rw [abs_mul, abs_mul]
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                calc |⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ|
                    ≤ ‖Ψ i ω (e l₁)‖ * ‖Ψ i ω (e l₂)‖ :=
                      abs_real_inner_le_norm _ _
                  _ ≤ R * R := mul_le_mul (hRbd i hi l₁ hl₁ ω) (hRbd i hi l₂ hl₂ ω)
                      (norm_nonneg _) hR0
                  _ = R ^ 2 := by ring
            _ = R ^ 2 * (∑ l ∈ F, |c l|) ^ 2 := by
                rw [sq (∑ l ∈ F, |c l|), Finset.sum_mul]
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun l₁ _ ↦
                  Finset.sum_congr rfl fun l₂ _ ↦ by ring
        have h2 : |S₂| ≤ (F.card : ℝ) * R ^ 2 * ((t : ℝ) / (2 : ℝ) ^ m) := by
          have heq : S₂ = ((t : ℝ) / (2 : ℝ) ^ m) * ∑ l ∈ F, ‖Ψ i ω (e l)‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
            rw [Finset.sum_eq_single l₁ (fun l₂ _ hne ↦ by simp [hne.symm])
              (fun h ↦ (h hl₁).elim)]
            simp [hs_step]
          rw [heq, abs_of_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
          calc ((t : ℝ) / (2 : ℝ) ^ m) * ∑ l ∈ F, ‖Ψ i ω (e l)‖ ^ 2
              ≤ ((t : ℝ) / (2 : ℝ) ^ m) * ∑ _l ∈ F, R ^ 2 :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl ↦
                  pow_le_pow_left₀ (norm_nonneg _) (hRbd i hi l hl ω) 2) (by positivity)
            _ = (F.card : ℝ) * R ^ 2 * ((t : ℝ) / (2 : ℝ) ^ m) := by simp; ring
        have hZsplit : Z m k ω = S₁ - S₂ := by
          rw [hrepr ω]
          dsimp only [S₁, S₂]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l₂ _ ↦ by ring
        have h4 : (∑ l ∈ F, |c l|) ^ 4 ≤ (F.card : ℝ) ^ 3 * ∑ l ∈ F, c l ^ 4 := by
          have ha : (∑ l ∈ F, |c l|) ^ 2 ≤ (F.card : ℝ) * ∑ l ∈ F, c l ^ 2 := by
            simpa [sq_abs] using sq_sum_le_card_mul_sum_sq (s := F) (f := fun l ↦ |c l|)
          have hb : (∑ l ∈ F, c l ^ 2) ^ 2 ≤ (F.card : ℝ) * ∑ l ∈ F, c l ^ 4 := by
            have h := sq_sum_le_card_mul_sum_sq (s := F) (f := fun l ↦ c l ^ 2)
            simp_rw [show ∀ l : κ, (c l ^ 2) ^ 2 = c l ^ 4 from fun l ↦ by ring] at h; exact h
          calc (∑ l ∈ F, |c l|) ^ 4
              = ((∑ l ∈ F, |c l|) ^ 2) ^ 2 := by ring
            _ ≤ ((F.card : ℝ) * ∑ l ∈ F, c l ^ 2) ^ 2 :=
                pow_le_pow_left₀ (sq_nonneg _) ha 2
            _ = (F.card : ℝ) ^ 2 * (∑ l ∈ F, c l ^ 2) ^ 2 := by ring
            _ ≤ (F.card : ℝ) ^ 2 * ((F.card : ℝ) * ∑ l ∈ F, c l ^ 4) :=
                mul_le_mul_of_nonneg_left hb (sq_nonneg _)
            _ = (F.card : ℝ) ^ 3 * ∑ l ∈ F, c l ^ 4 := by ring
        have h1sq : S₁ ^ 2 ≤ R ^ 4 * (F.card : ℝ) ^ 3 * ∑ l ∈ F, c l ^ 4 := by
          have hsq1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at hsq1
          calc S₁ ^ 2 ≤ (R ^ 2 * (∑ l ∈ F, |c l|) ^ 2) ^ 2 := hsq1
            _ = R ^ 4 * (∑ l ∈ F, |c l|) ^ 4 := by ring
            _ ≤ R ^ 4 * ((F.card : ℝ) ^ 3 * ∑ l ∈ F, c l ^ 4) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = R ^ 4 * (F.card : ℝ) ^ 3 * ∑ l ∈ F, c l ^ 4 := by ring
        have h2sq : S₂ ^ 2 ≤ (F.card : ℝ) ^ 2 * R ^ 4 * ((t : ℝ) / (2 : ℝ) ^ m) ^ 2 := by
          have hsq2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
          rw [sq_abs] at hsq2
          calc S₂ ^ 2 ≤ ((F.card : ℝ) * R ^ 2 * ((t : ℝ) / (2 : ℝ) ^ m)) ^ 2 := hsq2
            _ = (F.card : ℝ) ^ 2 * R ^ 4 * ((t : ℝ) / (2 : ℝ) ^ m) ^ 2 := by ring
        rw [hZsplit]
        nlinarith [sq_nonneg (S₁ + S₂)]
      have hpow4_int (l : κ) :
          Integrable (fun ω ↦ (β l (s m (k + 1)) ω - β l (s m k) ω) ^ 4) P :=
        (memLp_sub_four hβ l (hs_le (m := m) (Nat.le_succ k))).integrable_norm_pow
            (by norm_num) |>.congr (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_eq_abs]; exact (by decide : Even 4).pow_abs _)
      have hrhs_int : Integrable (fun ω ↦
          2 * R ^ 4 * (F.card : ℝ) ^ 3 *
            (∑ l ∈ F, (β l (s m (k + 1)) ω - β l (s m k) ω) ^ 4) +
          2 * (F.card : ℝ) ^ 2 * R ^ 4 * ((t : ℝ) / (2 : ℝ) ^ m) ^ 2) P :=
        ((integrable_finsetSum F fun l _ ↦ hpow4_int l).const_mul _).fun_add (integrable_const _)
      calc ∫ ω, Z m k ω ^ 2 ∂P
          ≤ ∫ ω, (2 * R ^ 4 * (F.card : ℝ) ^ 3 *
              (∑ l ∈ F, (β l (s m (k + 1)) ω - β l (s m k) ω) ^ 4) +
            2 * (F.card : ℝ) ^ 2 * R ^ 4 * ((t : ℝ) / (2 : ℝ) ^ m) ^ 2) ∂P :=
            integral_mono (hGood_memLp m k hk).integrable_sq hrhs_int hpt
        _ = 2 * R ^ 4 * (F.card : ℝ) ^ 3 *
              (∑ l ∈ F, ∫ ω, (β l (s m (k + 1)) ω - β l (s m k) ω) ^ 4 ∂P) +
            2 * (F.card : ℝ) ^ 2 * R ^ 4 * ((t : ℝ) / (2 : ℝ) ^ m) ^ 2 := by
            rw [integral_add ((integrable_finsetSum F fun l _ ↦ hpow4_int l).const_mul _)
              (integrable_const _), integral_const_mul,
              integral_finsetSum F fun l _ ↦ hpow4_int l,
              integral_const, probReal_univ, one_smul]
        _ = C_elem * ((t : ℝ) / (2 : ℝ) ^ m) ^ 2 := by
            simp_rw [fun l ↦
              (hβ.isCylindricalPreBrownian.isPreBrownianReal l).integral_pow_four_sub
                (s m k) (s m (k + 1)), hs_step, Finset.sum_const, nsmul_eq_mul]
            dsimp only [C_elem]; ring
    · simp_rw [hzero, zero_pow two_ne_zero, integral_zero]
      exact mul_nonneg hC_elem_nn (sq_nonneg _)
  have hGood_orth (m k₁ k₂ : ℕ) (hk₁ : k₁ ∈ Good m) (hk₂ : k₂ ∈ Good m)
      (hlt : k₁ < k₂) : ∫ ω, Z m k₁ ω * Z m k₂ ω ∂P = 0 := by
    rcases hGood_repr m k₂ hk₂ with ⟨i, hi, hle1, _, hrepr⟩ | hzero
    · have hfun :
          (fun ω ↦ Z m k₁ ω * Z m k₂ ω) = fun ω ↦ ∑ l₁ ∈ F, ∑ l₂ ∈ F,
          ((β l₁ (s m (k₂ + 1)) ω - β l₁ (s m k₂) ω) *
            (β l₂ (s m (k₂ + 1)) ω - β l₂ (s m k₂) ω) -
            (if l₁ = l₂ then (s m (k₂ + 1) : ℝ) - (s m k₂ : ℝ) else 0)) *
          (Z m k₁ ω * ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ) := by
        funext ω; rw [hrepr ω, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l₂ _ ↦ by ring
      rw [hfun]
      have hterm_int (l₁ l₂ : κ) (hl₁ : l₁ ∈ F) (hl₂ : l₂ ∈ F) :
          Integrable (fun ω ↦
            ((β l₁ (s m (k₂ + 1)) ω - β l₁ (s m k₂) ω) *
              (β l₂ (s m (k₂ + 1)) ω - β l₂ (s m k₂) ω) -
              (if l₁ = l₂ then (s m (k₂ + 1) : ℝ) - (s m k₂ : ℝ) else 0)) *
            (Z m k₁ ω * ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ)) P := by
        have hη : MemLp (fun ω ↦ (β l₁ (s m (k₂ + 1)) ω - β l₁ (s m k₂) ω) *
            (β l₂ (s m (k₂ + 1)) ω - β l₂ (s m k₂) ω) -
            (if l₁ = l₂ then (s m (k₂ + 1) : ℝ) - (s m k₂ : ℝ) else 0)) 2 P :=
          ((memLp_sub_four hβ l₁ (hs_le (m := m) (Nat.le_succ k₂))).fun_mul
            (memLp_sub_four hβ l₂ (hs_le (m := m) (Nat.le_succ k₂)))
            (hpqr := h442)).sub (memLp_const _)
        have hZ1_mul :
            MemLp (fun ω ↦ Z m k₁ ω * ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ) 2 P :=
          (hGood_memLp m k₁ hk₁).fun_mul (hinner_bd hi hl₁ hl₂) (hpqr := ⟨by simp⟩)
        exact hη.integrable_mul hZ1_mul
      rw [integral_finsetSum F fun l₁ hl₁ ↦
        integrable_finsetSum F fun l₂ hl₂ ↦ hterm_int l₁ l₂ hl₁ hl₂]
      refine Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_
      rw [integral_finsetSum F fun l₂ hl₂ ↦ hterm_int l₁ l₂ hl₁ hl₂]
      refine Finset.sum_eq_zero fun l₂ hl₂ ↦ ?_
      have hindep_pi :=
        hβ.isCylindricalPreBrownian.indep_pi_sub (hs_le (m := m) (Nat.le_succ k₂))
      let φ : (κ → ℝ) → ℝ := fun g ↦
        g l₁ * g l₂ - (if l₁ = l₂ then (s m (k₂ + 1) : ℝ) - (s m k₂ : ℝ) else 0)
      have hφ_meas : Measurable φ :=
        ((measurable_pi_apply l₁).mul (measurable_pi_apply l₂)).sub measurable_const
      have hg_meas : Measurable[ℱ (s m k₂)]
          (fun ω ↦ Z m k₁ ω * ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ) := by
        have hZ1_m := (hGood_meas m k₁ hk₁).mono (ℱ.mono (hs_le (Nat.succ_le_of_lt hlt)))
        have hψ1_m := (hΨm i hi l₁ hl₁).mono (ℱ.mono hle1)
        have hψ2_m := (hΨm i hi l₂ hl₂).mono (ℱ.mono hle1)
        exact (hZ1_m.mul (hψ1_m.inner hψ2_m)).measurable
      have hindep_fun : IndepFun
          (fun ω ↦ (β l₁ (s m (k₂ + 1)) ω - β l₁ (s m k₂) ω) *
            (β l₂ (s m (k₂ + 1)) ω - β l₂ (s m k₂) ω) -
            (if l₁ = l₂ then (s m (k₂ + 1) : ℝ) - (s m k₂ : ℝ) else 0))
          (fun ω ↦ Z m k₁ ω * ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ) P := by
        have h1 : IndepFun (fun ω ↦ fun l ↦ β l (s m (k₂ + 1)) ω - β l (s m k₂) ω)
            (fun ω ↦ Z m k₁ ω * ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ) P :=
          (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right hindep_pi hg_meas.comap_le)
        exact h1.comp hφ_meas measurable_id
      have hsm_b (l : κ) :
          AEStronglyMeasurable (fun ω ↦ β l (s m (k₂ + 1)) ω - β l (s m k₂) ω) P := by
        have hm1 : Measurable (β l (s m (k₂ + 1))) :=
          (hβ.isCylindricalPreBrownian.adapted l (s m (k₂ + 1))).mono (ℱ.le _) le_rfl
        have hm2 : Measurable (β l (s m k₂)) :=
          (hβ.isCylindricalPreBrownian.adapted l (s m k₂)).mono (ℱ.le _) le_rfl
        exact (hm1.sub hm2).aestronglyMeasurable
      have hη_sm : AEStronglyMeasurable
          (fun ω ↦ (β l₁ (s m (k₂ + 1)) ω - β l₁ (s m k₂) ω) *
            (β l₂ (s m (k₂ + 1)) ω - β l₂ (s m k₂) ω) -
            (if l₁ = l₂ then (s m (k₂ + 1) : ℝ) - (s m k₂ : ℝ) else 0)) P :=
        ((hsm_b l₁).mul (hsm_b l₂)).sub aestronglyMeasurable_const
      have hg_sm : AEStronglyMeasurable
          (fun ω ↦ Z m k₁ ω * ⟪Ψ i ω (e l₁), Ψ i ω (e l₂)⟫_ℝ) P :=
        (hg_meas.mono (ℱ.le _) le_rfl).aestronglyMeasurable
      rw [hindep_fun.integral_fun_mul_eq_mul_integral hη_sm hg_sm]
      have hmean0 : ∫ ω, ((β l₁ (s m (k₂ + 1)) ω - β l₁ (s m k₂) ω) *
          (β l₂ (s m (k₂ + 1)) ω - β l₂ (s m k₂) ω) -
          (if l₁ = l₂ then (s m (k₂ + 1) : ℝ) - (s m k₂ : ℝ) else 0)) ∂P = 0 := by
        have hprod_int : Integrable (fun ω ↦
            (β l₁ (s m (k₂ + 1)) ω - β l₁ (s m k₂) ω) *
            (β l₂ (s m (k₂ + 1)) ω - β l₂ (s m k₂) ω)) P :=
          ((memLp_sub_four hβ l₁ (hs_le (m := m) (Nat.le_succ k₂))).fun_mul
            (memLp_sub_four hβ l₂ (hs_le (m := m) (Nat.le_succ k₂)))
            (hpqr := h442)).integrable one_le_two
        rw [integral_sub hprod_int (integrable_const _), integral_const, probReal_univ, one_smul]
        by_cases heq : l₁ = l₂
        · subst heq
          simp only [↓reduceIte, ← sq]
          rw [(hβ.isCylindricalPreBrownian.isPreBrownianReal l₁).integral_sq_sub_of_le
            (hs_le (Nat.le_succ k₂)), sub_self]
        · simp only [heq, ↓reduceIte, sub_zero]
          have hmul := (hβ.isCylindricalPreBrownian.indepFun_sub_of_ne heq
            (hs_le (m := m) (Nat.le_succ k₂))).integral_fun_mul_eq_mul_integral
            (hsm_b l₁) (hsm_b l₂)
          dsimp only [Pi.sub_apply] at hmul; rw [hmul]
          have hm1 : ∫ ω, (β l₁ (s m (k₂ + 1)) ω - β l₁ (s m k₂) ω) ∂P = 0 :=
            ((hβ.isCylindricalPreBrownian.isPreBrownianReal l₁).hasLaw_sub_of_le
              (hs_le (Nat.le_succ k₂))).integral_eq.trans integral_id_gaussianReal
          rw [hm1, zero_mul]
      rw [hmean0, zero_mul]
    · simp [hzero]
  have hGood_L1 (m : ℕ) :
      ∫ ω, |∑ k ∈ Good m, Z m k ω| ∂P ≤
        Real.sqrt (C_elem * (t : ℝ) ^ 2 / (2 : ℝ) ^ m) := by
    have hsum_mem : MemLp (fun ω ↦ ∑ k ∈ Good m, Z m k ω) 2 P :=
      memLp_finsetSum (Good m) fun k hk ↦ hGood_memLp m k hk
    refine (integral_abs_le_sqrt_integral_sq hsum_mem).trans (Real.sqrt_le_sqrt ?_)
    have hexp : (fun ω ↦ (∑ k ∈ Good m, Z m k ω) ^ 2) =
        fun ω ↦ ∑ k₁ ∈ Good m, ∑ k₂ ∈ Good m, Z m k₁ ω * Z m k₂ ω := by
      funext ω; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hmul_int {k₁ k₂} (hk₁ : k₁ ∈ Good m) (hk₂ : k₂ ∈ Good m) :
        Integrable (fun ω ↦ Z m k₁ ω * Z m k₂ ω) P :=
      (hGood_memLp m k₁ hk₁).integrable_mul (hGood_memLp m k₂ hk₂)
    rw [hexp, integral_finsetSum (Good m) fun k₁ hk₁ ↦
      integrable_finsetSum (Good m) fun k₂ hk₂ ↦ hmul_int hk₁ hk₂]
    have hdiag :
        ∑ k₁ ∈ Good m, ∫ ω, (∑ k₂ ∈ Good m, Z m k₁ ω * Z m k₂ ω) ∂P =
        ∑ k ∈ Good m, ∫ ω, Z m k ω ^ 2 ∂P := by
      refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
      rw [integral_finsetSum (Good m) fun k₂ hk₂ ↦ hmul_int hk₁ hk₂]
      rw [Finset.sum_eq_single k₁]
      · simp_rw [sq]
      · intro k₂ hk₂ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [show (fun ω ↦ Z m k₁ ω * Z m k₂ ω) =
            fun ω ↦ Z m k₂ ω * Z m k₁ ω from funext fun ω ↦ mul_comm _ _]
          exact hGood_orth m k₂ k₁ hk₂ hk₁ hlt
        · exact hGood_orth m k₁ k₂ hk₁ hk₂ hgt
      · intro h; exact (h hk₁).elim
    rw [hdiag]
    calc ∑ k ∈ Good m, ∫ ω, Z m k ω ^ 2 ∂P
        ≤ ∑ _k ∈ Good m, (C_elem * ((t : ℝ) / (2 : ℝ) ^ m) ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ hGood_sq_le m k hk
      _ = ((Good m).card : ℝ) * (C_elem * ((t : ℝ) / (2 : ℝ) ^ m) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ m : ℕ) : ℝ) * (C_elem * ((t : ℝ) / (2 : ℝ) ^ m) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC_elem_nn (sq_nonneg _))
          exact Nat.cast_le.mpr
            ((Finset.card_filter_le (Finset.range (2 ^ m)) _).trans_eq (Finset.card_range (2 ^ m)))
      _ = C_elem * (t : ℝ) ^ 2 / (2 : ℝ) ^ m := by
          have hne : ((2 : ℝ) ^ m) ≠ 0 := pow_ne_zero m two_ne_zero
          rw [Nat.cast_pow, Nat.cast_ofNat]
          field_simp [hne]
  have hmain_le (m : ℕ) :
      ∫ ω, |(∑ k ∈ Finset.range (2 ^ m), ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2) -
          (∫ r in Icc (0 : ℝ) t, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2)| ∂P ≤
        Real.sqrt (C_elem * (t : ℝ) ^ 2 / (2 : ℝ) ^ m) +
          ((n + 1 : ℕ) : ℝ) * (2 * (F.card : ℝ) * R ^ 2 * ((t : ℝ) / (2 : ℝ) ^ m)) := by
    have hsplit_fn : (fun ω ↦
        |(∑ k ∈ Finset.range (2 ^ m), ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2) -
          (∫ r in Icc (0 : ℝ) t, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2)|) =
        fun ω ↦ |(∑ k ∈ Good m, Z m k ω) + (∑ k ∈ Bad m, Z m k ω)| := by
      funext ω
      rw [setIntegral_Icc_dyadic_sum t m (hΦs_int_on t ω), ← Finset.sum_sub_distrib]
      congr 1
      have := (Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ m))
        (fun k ↦ ∃ i ≤ n, s m k < τ i ∧ τ i < s m (k + 1)) (fun k ↦ Z m k ω)).symm
      rw [add_comm] at this
      exact this
    rw [hsplit_fn]
    have hint_good : Integrable (fun ω ↦ |∑ k ∈ Good m, Z m k ω|) P :=
      (integrable_finsetSum (Good m) fun k hk ↦
        hZ_int m k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)).abs
    have hint_bad : Integrable (fun ω ↦ ∑ k ∈ Bad m, |Z m k ω|) P :=
      integrable_finsetSum (Bad m) fun k hk ↦
        (hZ_int m k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)).abs
    have hint_lhs :
        Integrable (fun ω ↦ |(∑ k ∈ Good m, Z m k ω) + ∑ k ∈ Bad m, Z m k ω|) P :=
      ((integrable_finsetSum (Good m) fun k hk ↦
        hZ_int m k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)).fun_add
        (integrable_finsetSum (Bad m) fun k hk ↦
          hZ_int m k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))).abs
    calc ∫ ω, |(∑ k ∈ Good m, Z m k ω) + ∑ k ∈ Bad m, Z m k ω| ∂P
        ≤ ∫ ω, (|∑ k ∈ Good m, Z m k ω| + ∑ k ∈ Bad m, |Z m k ω|) ∂P :=
          integral_mono hint_lhs (hint_good.fun_add hint_bad) fun ω ↦
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ = (∫ ω, |∑ k ∈ Good m, Z m k ω| ∂P) +
            ∑ k ∈ Bad m, ∫ ω, |Z m k ω| ∂P := by
          rw [integral_add hint_good hint_bad, integral_finsetSum (Bad m) fun k hk ↦
            (hZ_int m k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)).abs]
      _ ≤ Real.sqrt (C_elem * (t : ℝ) ^ 2 / (2 : ℝ) ^ m) +
            ∑ _k ∈ Bad m, (2 * (F.card : ℝ) * R ^ 2 * ((t : ℝ) / (2 : ℝ) ^ m)) :=
          add_le_add (hGood_L1 m) (Finset.sum_le_sum fun k hk ↦
            hBad_int_le m k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
      _ = Real.sqrt (C_elem * (t : ℝ) ^ 2 / (2 : ℝ) ^ m) +
            ((Bad m).card : ℝ) * (2 * (F.card : ℝ) * R ^ 2 * ((t : ℝ) / (2 : ℝ) ^ m)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.sqrt (C_elem * (t : ℝ) ^ 2 / (2 : ℝ) ^ m) +
            ((n + 1 : ℕ) : ℝ) * (2 * (F.card : ℝ) * R ^ 2 * ((t : ℝ) / (2 : ℝ) ^ m)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hBad_card m))
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _))
              (div_nonneg t.val_nonneg (pow_nonneg (by norm_num) _))))
  have hpow0 : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
  have hrhs0 : Tendsto (fun m : ℕ ↦
      Real.sqrt (C_elem * (t : ℝ) ^ 2 / (2 : ℝ) ^ m) +
        ((n + 1 : ℕ) : ℝ) * (2 * (F.card : ℝ) * R ^ 2 * ((t : ℝ) / (2 : ℝ) ^ m)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ Real.sqrt (C_elem * (t : ℝ) ^ 2 / (2 : ℝ) ^ m))
        atTop (𝓝 0) := by
      have ha : Tendsto (fun m : ℕ ↦ C_elem * (t : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hpow0.const_mul (C_elem * (t : ℝ) ^ 2)
      simpa only [Function.comp_def, div_eq_mul_inv, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp ha
    have h2 : Tendsto (fun m : ℕ ↦
        ((n + 1 : ℕ) : ℝ) * (2 * (F.card : ℝ) * R ^ 2 * ((t : ℝ) / (2 : ℝ) ^ m)))
        atTop (𝓝 0) := by
      have ha : Tendsto (fun m : ℕ ↦
          ((n + 1 : ℕ) : ℝ) * (2 * (F.card : ℝ) * R ^ 2 * (t : ℝ)) * ((2 : ℝ) ^ m)⁻¹)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hpow0.const_mul
          (((n + 1 : ℕ) : ℝ) * (2 * (F.card : ℝ) * R ^ 2 * (t : ℝ)))
      refine ha.congr fun m ↦ by ring
    simpa only [add_zero] using h1.add h2
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hmain_le hrhs0

/-- **$L^1(P)$ convergence of dyadic quadratic variation** for any cylindrical Hilbert–Schmidt
Wiener integral `I` of `Φ` on `[0, T]`. -/
theorem IsCylindricalHSWienerIntegral.tendsto_dyadic_quadVar
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T t : ℝ≥0}
    (ht : t ≤ T) {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    Tendsto (fun m : ℕ ↦ ∫ ω,
      |(∑ k ∈ Finset.range (2 ^ m),
          ‖I (((k + 1 : ℕ) / (2 ^ m : ℝ≥0)) * t) ω -
            I (((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * t) ω‖ ^ 2) -
        (∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)| ∂P)
      atTop (𝓝 0) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let s : ℕ → ℕ → ℝ≥0 := fun m k ↦ ((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * t
  have hs_le {m a b : ℕ} (hab : a ≤ b) : s m a ≤ s m b :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) zero_le)
      zero_le
  have hs_le_t {m k : ℕ} (hk : k ≤ 2 ^ m) : s m k ≤ t := by
    calc s m k ≤ s m (2 ^ m) := hs_le hk
      _ = t := by simp [s]
  have hQ_int := integrable_setIntegral_Icc_hs ht hI
  have hMΦ :
      0 ≤ ∫ ω, (∫ r in Icc (0 : ℝ) T, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
    integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  set M₀ : ℝ :=
    ∫ ω, (∫ r in Icc (0 : ℝ) T, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P
  obtain ⟨nseq, Fseq, τseq, Ψseq, hτseq, _, hΨseq_m, hΨseq_2, hRseq, hlim_step⟩ :=
    hβ.exists_hsStepApprox_tendsto e T hI.isStronglyProgressiveOn
      (fun _ ht' ↦ hI.isHilbertSchmidt ht')
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (12 * (M₀ + 1))
  have hη : 0 < η := by positivity
  let δ : ℝ := min (η * ε / 12) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : (1 / (2 * η)) * δ ≤ ε / 24 := by
    calc (1 / (2 * η)) * δ ≤ (1 / (2 * η)) * (η * ε / 12) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = ε / 24 := by field_simp [hη.ne']; ring
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have hη_bd : η * (M₀ + (2 * M₀ + 2 * δ)) ≤ ε / 4 := by
    have hsum : M₀ + (2 * M₀ + 2 * δ) ≤ 3 * (M₀ + 1) := by linarith
    calc η * (M₀ + (2 * M₀ + 2 * δ)) ≤ η * (3 * (M₀ + 1)) :=
          mul_le_mul_of_nonneg_left hsum hη.le
      _ = ε / 4 := by
          dsimp only [η]; have hne : M₀ + 1 ≠ 0 := by linarith
          field_simp [hne]; ring
  obtain ⟨j, hj⟩ := (Metric.tendsto_atTop.mp hlim_step) δ hδ
  let Φs : ℝ≥0 → Ω → (U →L[ℝ] H) :=
    fun r ↦ hsStepApprox e (Fseq j) (τseq j) (Ψseq j) (nseq j) (r : ℝ)
  have herr_lt : ∫ ω, (∫ r in Icc (0 : ℝ) T,
      (Φ r.toNNReal ω - Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P < δ := by
    have h1 := hj j le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)] at h1
    have heq : (fun ω ↦ ∫ r in Icc (0 : ℝ) T,
          (Φ r.toNNReal ω - Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) =
        fun ω ↦ ∫ r in Icc (0 : ℝ) T,
          (Φ r.toNNReal ω -
            hsStepApprox e (Fseq j) (τseq j) (Ψseq j) (nseq j) r ω).hilbertSchmidtNorm ^ 2 :=
      funext fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun r hr ↦ by
        simp only [Φs, Real.coe_toNNReal r hr.1]
    rwa [heq]
  let E : ℝ≥0 → Ω → H := fun r ω ↦
    cylindricalElemIntegral e β (fun i ↦ min (τseq j i) r) (Ψseq j) (Fseq j) (nseq j) ω
  have hE := isCylindricalHSWienerIntegral_hsStepApprox hβ e T (hτseq j) (hΨseq_m j) (hΨseq_2 j)
  have hsub := hI.wSub hβ hE
  have hQ_E_int := integrable_setIntegral_Icc_hs ht hE
  have hsub_t_int := integrable_setIntegral_Icc_hs ht hsub
  obtain ⟨R, hR0, hRbd⟩ := hRseq j
  have hlim_E := tendsto_dyadic_quadVar_elem hβ e ht (hτseq j) (hΨseq_m j) (hΨseq_2 j) hR0 hRbd
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim_E) (ε / 3) (by positivity)
  have hE_norm_le :
      ∫ ω, (∫ r in Icc (0 : ℝ) T, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤
        2 * M₀ + 2 * δ := by
    have hpt : ∀ᵐ ω ∂P,
        ∫ r in Icc (0 : ℝ) T, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
          2 * (∫ r in Icc (0 : ℝ) T, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) +
          2 * (∫ r in Icc (0 : ℝ) T,
            (Φ r.toNNReal ω - Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) := by
      filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq,
        hE.ae_integrableOn_hilbertSchmidtNorm_sq,
        hsub.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hΦω hEω hsubω
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hΦω.const_mul 2) (hsubω.const_mul 2)]
      refine setIntegral_mono_on hEω ((hΦω.const_mul 2).add (hsubω.const_mul 2))
        measurableSet_Icc fun r hr ↦ ?_
      have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have htri := hilbertSchmidtNorm_add_sq_le e (hI.isHilbertSchmidt hrT ω)
        (hsub.isHilbertSchmidt hrT ω).neg
      have hrew : Φ r.toNNReal ω + -(Φ r.toNNReal ω - Φs r.toNNReal ω) =
          Φs r.toNNReal ω := by abel
      rw [hrew, ContinuousLinearMap.hilbertSchmidtNorm_neg] at htri
      exact htri
    calc ∫ ω, (∫ r in Icc (0 : ℝ) T, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P
        ≤ ∫ ω, (2 * (∫ r in Icc (0 : ℝ) T, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) +
            2 * (∫ r in Icc (0 : ℝ) T,
              (Φ r.toNNReal ω - Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2)) ∂P :=
          integral_mono_ae hE.integrable_integral_hilbertSchmidtNorm_sq
            ((hI.integrable_integral_hilbertSchmidtNorm_sq.const_mul 2).fun_add
              (hsub.integrable_integral_hilbertSchmidtNorm_sq.const_mul 2)) hpt
      _ = 2 * M₀ + 2 * ∫ ω, (∫ r in Icc (0 : ℝ) T,
            (Φ r.toNNReal ω - Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
          rw [integral_add (hI.integrable_integral_hilbertSchmidtNorm_sq.const_mul 2)
            (hsub.integrable_integral_hilbertSchmidtNorm_sq.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * M₀ + 2 * δ := by linarith
  have hsub_t_le :
      ∫ ω, (∫ r in Icc (0 : ℝ) t,
        (Φ r.toNNReal ω - Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤ δ := by
    refine (integral_mono_ae hsub_t_int hsub.integrable_integral_hilbertSchmidtNorm_sq ?_).trans
      herr_lt.le
    filter_upwards [hsub.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
    exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hr ↦ ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr ht)⟩)
  have hQ_diff :
      ∫ ω, |(∫ r in Icc (0 : ℝ) t, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) -
          (∫ r in Icc (0 : ℝ) t, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2)| ∂P ≤
        ε / 3 := by
    have hpt : ∀ᵐ ω ∂P,
        |(∫ r in Icc (0 : ℝ) t, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) -
          (∫ r in Icc (0 : ℝ) t, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2)| ≤
        (1 / (2 * η)) * (∫ r in Icc (0 : ℝ) t,
          (Φ r.toNNReal ω - Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) +
        η * ((∫ r in Icc (0 : ℝ) T, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) +
          (∫ r in Icc (0 : ℝ) T, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2)) := by
      filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq,
        hE.ae_integrableOn_hilbertSchmidtNorm_sq,
        hsub.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hΦω hEω hsubω
      have hsub_t := hsubω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
      have hΦ_t := hΦω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
      have hE_t := hEω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
      rw [← integral_sub hΦ_t hE_t]
      calc |∫ r in Icc (0 : ℝ) t,
              ((Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2 -
                (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2)|
          ≤ ∫ r in Icc (0 : ℝ) t,
              |(Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2 -
                (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2| := abs_integral_le_integral_abs
        _ ≤ ∫ r in Icc (0 : ℝ) t,
              ((1 / (2 * η)) * (Φ r.toNNReal ω - Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2 +
                η * ((Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2 +
                  (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2)) := by
            refine setIntegral_mono_on (hΦ_t.sub hE_t).abs
              ((hsub_t.const_mul _).fun_add ((hΦ_t.fun_add hE_t).const_mul _)) measurableSet_Icc
              fun r hr ↦ ?_
            have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr
              (hr.2.trans (NNReal.coe_le_coe.mpr ht))
            refine abs_sq_sub_le_amgm (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
              (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) ?_ hη
            have h1 := hilbertSchmidtNorm_add_le e (hE.isHilbertSchmidt hrT ω)
              (hsub.isHilbertSchmidt hrT ω)
            have h2 := hilbertSchmidtNorm_add_le e (hI.isHilbertSchmidt hrT ω)
              (hsub.isHilbertSchmidt hrT ω).neg
            have hrew : Φ r.toNNReal ω + -(Φ r.toNNReal ω - Φs r.toNNReal ω) =
                Φs r.toNNReal ω := by abel
            rw [hrew, ContinuousLinearMap.hilbertSchmidtNorm_neg] at h2
            rw [add_sub_cancel] at h1
            rw [abs_le]; constructor <;> linarith
        _ = (1 / (2 * η)) * (∫ r in Icc (0 : ℝ) t,
              (Φ r.toNNReal ω - Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) +
            η * ((∫ r in Icc (0 : ℝ) t, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) +
              (∫ r in Icc (0 : ℝ) t, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2)) := by
            rw [integral_add (hsub_t.const_mul _) ((hΦ_t.fun_add hE_t).const_mul _),
              integral_const_mul, integral_const_mul, integral_add hΦ_t hE_t]
        _ ≤ (1 / (2 * η)) * (∫ r in Icc (0 : ℝ) t,
              (Φ r.toNNReal ω - Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) +
            η * ((∫ r in Icc (0 : ℝ) T, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) +
              (∫ r in Icc (0 : ℝ) T, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2)) := by
            have hsub_set : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
              Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hη.le)
            · exact setIntegral_mono_set hΦω (Eventually.of_forall fun _ ↦ sq_nonneg _)
                (Eventually.of_forall fun _ hr ↦ hsub_set hr)
            · exact setIntegral_mono_set hEω (Eventually.of_forall fun _ ↦ sq_nonneg _)
                (Eventually.of_forall fun _ hr ↦ hsub_set hr)
    have hQE_sub : Integrable (fun ω ↦
        |(∫ r in Icc (0 : ℝ) t, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) -
          (∫ r in Icc (0 : ℝ) t, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2)|) P :=
      (hQ_int.sub hQ_E_int).abs
    have hrhs_int : Integrable (fun ω ↦
        (1 / (2 * η)) * (∫ r in Icc (0 : ℝ) t,
          (Φ r.toNNReal ω - Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) +
        η * ((∫ r in Icc (0 : ℝ) T, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) +
          (∫ r in Icc (0 : ℝ) T, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2))) P :=
      (hsub_t_int.const_mul (1 / (2 * η))).fun_add
        ((hI.integrable_integral_hilbertSchmidtNorm_sq.fun_add
          hE.integrable_integral_hilbertSchmidtNorm_sq).const_mul η)
    have hbound1 := integral_mono_ae hQE_sub hrhs_int hpt
    rw [integral_add (hsub_t_int.const_mul _) ((hI.integrable_integral_hilbertSchmidtNorm_sq.fun_add
      hE.integrable_integral_hilbertSchmidtNorm_sq).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add hI.integrable_integral_hilbertSchmidtNorm_sq
        hE.integrable_integral_hilbertSchmidtNorm_sq] at hbound1
    calc ∫ ω, |(∫ r in Icc (0 : ℝ) t, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) -
            (∫ r in Icc (0 : ℝ) t, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2)| ∂P
        ≤ (1 / (2 * η)) * (∫ ω, (∫ r in Icc (0 : ℝ) t,
            (Φ r.toNNReal ω - Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) +
          η * (M₀ + ∫ ω, (∫ r in Icc (0 : ℝ) T,
            (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) := hbound1
      _ ≤ (1 / (2 * η)) * δ + η * (M₀ + (2 * M₀ + 2 * δ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hsub_t_le (by positivity))
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hE_norm_le) hη.le)
      _ ≤ ε / 24 + ε / 4 := add_le_add hδ1 hη_bd
      _ ≤ ε / 3 := by linarith
  refine ⟨M, fun m hm ↦ ?_⟩
  have hEm :
      ∫ ω, |(∑ k ∈ Finset.range (2 ^ m), ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2) -
        (∫ r in Icc (0 : ℝ) t, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2)| ∂P < ε / 3 := by
    have h1 := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h1
    exact h1
  have hI_inc (k : ℕ) (hk : k < 2 ^ m) :
      Integrable (fun ω ↦ ‖I (s m (k + 1)) ω - I (s m k) ω‖ ^ 2) P :=
    ((hI.hasContinuousSupMoment.memLp_eval ((hs_le_t hk).trans ht)).sub
      (hI.hasContinuousSupMoment.memLp_eval ((hs_le_t hk.le).trans ht))).norm.integrable_sq
  have hE_inc (k : ℕ) (hk : k < 2 ^ m) :
      Integrable (fun ω ↦ ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2) P :=
    ((hE.hasContinuousSupMoment.memLp_eval ((hs_le_t hk).trans ht)).sub
      (hE.hasContinuousSupMoment.memLp_eval ((hs_le_t hk.le).trans ht))).norm.integrable_sq
  have hI_sum_int : Integrable
      (fun ω ↦ ∑ k ∈ Finset.range (2 ^ m), ‖I (s m (k + 1)) ω - I (s m k) ω‖ ^ 2) P :=
    integrable_finsetSum _ fun k hk ↦ hI_inc k (Finset.mem_range.mp hk)
  have hE_sum_int : Integrable
      (fun ω ↦ ∑ k ∈ Finset.range (2 ^ m), ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2) P :=
    integrable_finsetSum _ fun k hk ↦ hE_inc k (Finset.mem_range.mp hk)
  have hQV_diff :
      ∫ ω, |(∑ k ∈ Finset.range (2 ^ m), ‖I (s m (k + 1)) ω - I (s m k) ω‖ ^ 2) -
          (∑ k ∈ Finset.range (2 ^ m), ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2)| ∂P ≤
        ε / 3 := by
    have hD_inc (k : ℕ) (hk : k < 2 ^ m) :
        Integrable (fun ω ↦ ‖(I (s m (k + 1)) ω - E (s m (k + 1)) ω) -
          (I (s m k) ω - E (s m k) ω)‖ ^ 2) P :=
      ((hsub.hasContinuousSupMoment.memLp_eval ((hs_le_t hk).trans ht)).sub
        (hsub.hasContinuousSupMoment.memLp_eval ((hs_le_t hk.le).trans ht))).norm.integrable_sq
    have hpt (ω : Ω) :
        |(∑ k ∈ Finset.range (2 ^ m), ‖I (s m (k + 1)) ω - I (s m k) ω‖ ^ 2) -
          (∑ k ∈ Finset.range (2 ^ m), ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2)| ≤
        ∑ k ∈ Finset.range (2 ^ m),
          ((1 / (2 * η)) * ‖(I (s m (k + 1)) ω - E (s m (k + 1)) ω) -
              (I (s m k) ω - E (s m k) ω)‖ ^ 2 +
            η * (‖I (s m (k + 1)) ω - I (s m k) ω‖ ^ 2 +
              ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      set x := I (s m (k + 1)) ω - I (s m k) ω
      set y := E (s m (k + 1)) ω - E (s m k) ω
      have hxy : x - y = (I (s m (k + 1)) ω - E (s m (k + 1)) ω) -
          (I (s m k) ω - E (s m k) ω) := by dsimp only [x, y]; abel
      rw [← hxy]
      exact abs_sq_sub_le_amgm (norm_nonneg x) (norm_nonneg y) (abs_norm_sub_norm_le x y) hη
    have hrhs_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        ((1 / (2 * η)) * ‖(I (s m (k + 1)) ω - E (s m (k + 1)) ω) -
            (I (s m k) ω - E (s m k) ω)‖ ^ 2 +
          η * (‖I (s m (k + 1)) ω - I (s m k) ω‖ ^ 2 +
            ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2))) P :=
      integrable_finsetSum _ fun k hk ↦
        ((hD_inc k (Finset.mem_range.mp hk)).const_mul _).fun_add
          (((hI_inc k (Finset.mem_range.mp hk)).fun_add
            (hE_inc k (Finset.mem_range.mp hk))).const_mul _)
    have hsum_I := sum_integral_dyadic_inc_sq_le hβ ht m hI
    have hsum_E := (sum_integral_dyadic_inc_sq_le hβ ht m hE).trans hE_norm_le
    have hsum_D := (sum_integral_dyadic_inc_sq_le hβ ht m hsub).trans herr_lt.le
    calc ∫ ω, |(∑ k ∈ Finset.range (2 ^ m), ‖I (s m (k + 1)) ω - I (s m k) ω‖ ^ 2) -
            (∑ k ∈ Finset.range (2 ^ m), ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2)| ∂P
        ≤ ∫ ω, ∑ k ∈ Finset.range (2 ^ m),
            ((1 / (2 * η)) * ‖(I (s m (k + 1)) ω - E (s m (k + 1)) ω) -
                (I (s m k) ω - E (s m k) ω)‖ ^ 2 +
              η * (‖I (s m (k + 1)) ω - I (s m k) ω‖ ^ 2 +
                ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2)) ∂P :=
          integral_mono (hI_sum_int.sub hE_sum_int).abs hrhs_int hpt
      _ = (1 / (2 * η)) * (∑ k ∈ Finset.range (2 ^ m),
            ∫ ω, ‖(I (s m (k + 1)) ω - E (s m (k + 1)) ω) -
              (I (s m k) ω - E (s m k) ω)‖ ^ 2 ∂P) +
          η * ((∑ k ∈ Finset.range (2 ^ m),
              ∫ ω, ‖I (s m (k + 1)) ω - I (s m k) ω‖ ^ 2 ∂P) +
            (∑ k ∈ Finset.range (2 ^ m),
              ∫ ω, ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2 ∂P)) := by
          rw [integral_finsetSum _ fun k hk ↦
            ((hD_inc k (Finset.mem_range.mp hk)).const_mul _).fun_add
              (((hI_inc k (Finset.mem_range.mp hk)).fun_add
                (hE_inc k (Finset.mem_range.mp hk))).const_mul _), mul_add]
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [integral_add ((hD_inc k (Finset.mem_range.mp hk)).const_mul _)
            (((hI_inc k (Finset.mem_range.mp hk)).fun_add
              (hE_inc k (Finset.mem_range.mp hk))).const_mul _),
            integral_const_mul, integral_const_mul,
            integral_add (hI_inc k (Finset.mem_range.mp hk)) (hE_inc k (Finset.mem_range.mp hk))]
          ring
      _ ≤ (1 / (2 * η)) * δ + η * (M₀ + (2 * M₀ + 2 * δ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_D (by positivity))
            (mul_le_mul_of_nonneg_left (add_le_add hsum_I hsum_E) hη.le)
      _ ≤ ε / 24 + ε / 4 := add_le_add hδ1 hη_bd
      _ ≤ ε / 3 := by linarith
  let A : Ω → ℝ := fun ω ↦
    ∑ k ∈ Finset.range (2 ^ m), ‖I (s m (k + 1)) ω - I (s m k) ω‖ ^ 2
  let B : Ω → ℝ := fun ω ↦
    ∑ k ∈ Finset.range (2 ^ m), ‖E (s m (k + 1)) ω - E (s m k) ω‖ ^ 2
  let C : Ω → ℝ := fun ω ↦
    ∫ r in Icc (0 : ℝ) t, (Φs r.toNNReal ω).hilbertSchmidtNorm ^ 2
  let D : Ω → ℝ := fun ω ↦
    ∫ r in Icc (0 : ℝ) t, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2
  have h1_int : Integrable (fun ω ↦ |A ω - B ω|) P := (hI_sum_int.sub hE_sum_int).abs
  have h2_int : Integrable (fun ω ↦ |B ω - C ω|) P := (hE_sum_int.sub hQ_E_int).abs
  have h3_int : Integrable (fun ω ↦ |D ω - C ω|) P := (hQ_int.sub hQ_E_int).abs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have htri : ∫ ω, |A ω - D ω| ∂P ≤ (∫ ω, |A ω - B ω| ∂P) +
      (∫ ω, |B ω - C ω| ∂P) + (∫ ω, |D ω - C ω| ∂P) := by
    rw [← integral_add h1_int h2_int, ← integral_add (h1_int.fun_add h2_int) h3_int]
    refine integral_mono (hI_sum_int.sub hQ_int).abs ((h1_int.fun_add h2_int).fun_add h3_int)
      fun ω ↦ ?_
    have h2 := (abs_add_le ((A ω - B ω) + (B ω - C ω)) (C ω - D ω)).trans
      (add_le_add (abs_add_le (A ω - B ω) (B ω - C ω)) le_rfl)
    rw [show A ω - D ω = (A ω - B ω) + (B ω - C ω) + (C ω - D ω) by ring]
    rwa [abs_sub_comm (C ω) (D ω)] at h2
  linarith

end QuadraticVariation

end ProbabilityTheory
