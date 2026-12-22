module

public import PaperLib.Probability.VariationalSPDE.CylindricalAlgebra

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Process.HittingTime

/-!
# Cylindrical Stochastic Calculus: Quadratic Variation, BDG-$1$, and Inner Integrals

This module completes the stochastic calculus for cylindrical Hilbert–Schmidt Wiener integrals
on `[0, T]`:
1. **Scalar quadratic variation martingale**:
   `IsCylindricalHSWienerIntegral.martingale_sq_sub_energy`
   constructs a continuous, monotone, adapted process `Q` agreeing a.s. with
   `∫_0^{min t T} ‖Φ_s‖_HS^2 ds` such that `I (min t T) ^ 2 - Q t` is an `ℱ`-martingale.
2. **Burkholder–Davis–Gundy $p = 1$ maximal inequality**:
   `IsCylindricalHSWienerIntegral.integral_sSup_abs_le` establishes
   `E[sup_{t ≤ T} |I_t|] ≤ 9 E[(∫_0^T ‖Φ_s‖_HS^2 ds)^{1/2}]` via hitting times,
   continuous-time optional stopping, Doob's $L^2$ maximal inequality, and the layer-cake formula.
3. **Existence of cylindrical scalar inner stochastic integrals**:
   `exists_isCylindricalInnerIntegral` constructs `M_t = ∫_0^t ⟪X_s, Φ_s dW_s⟫_H` satisfying
   `IsCylindricalInnerIntegral` via radial ball clamping and BDG-$1$ Cauchy convergence.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Clamping and improper-integral helpers -/

section BDGHelpers

private lemma isCompact_Iic_nnreal (T : ℝ≥0) : IsCompact (Set.Iic T) := by
  rw [← Set.Icc_bot]; exact isCompact_Icc

/-- Radial ball clamping does not increase norms for nonnegative radii. -/
theorem norm_clampBall_le_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {r : ℝ} (hr : 0 ≤ r) (x : H) : ‖clampBall r x‖ ≤ ‖x‖ := by
  rw [clampBall_def]
  split_ifs with h
  · exact le_rfl
  · have hpos : 0 < ‖x‖ := hr.trans_lt (lt_of_not_ge h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hpos.le),
      div_mul_cancel₀ r hpos.ne']
    exact le_of_not_ge h

/-- Radial ball clamping bounds the norm by the radius `r ≥ 0`. -/
theorem norm_clampBall_le_radius {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {r : ℝ} (hr : 0 ≤ r) (x : H) : ‖clampBall r x‖ ≤ r := by
  rw [clampBall_def]
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖x‖ := hr.trans_lt (lt_of_not_ge h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hpos.le),
      div_mul_cancel₀ r hpos.ne']

/-- Radial ball clamping is the identity on the closed ball of radius `r`. -/
theorem clampBall_eq_self_of_norm_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {r : ℝ} {x : H} (hx : ‖x‖ ≤ r) : clampBall r x = x := by
  simp only [clampBall_def, hx, ↓reduceIte]

private lemma lintegral_min_div_sq_Ioi {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (min a (x ^ 2) / x ^ 2) =
      ENNReal.ofReal (2 * Real.sqrt a) := by
  rcases ha.eq_or_lt with rfl | hpos
  · have hzero : ∀ x ∈ Set.Ioi (0 : ℝ), min (0 : ℝ) (x ^ 2) / x ^ 2 = 0 := fun x _ ↦ by
      rw [min_eq_left (sq_nonneg x), zero_div]
    rw [setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [hzero x hx, ENNReal.ofReal_zero]]
    simp
  · set c : ℝ := Real.sqrt a
    have hc : 0 < c := Real.sqrt_pos.mpr hpos
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 c ∪ Set.Ioi c := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx
        rcases le_or_gt x c with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr h
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact hc.trans hx
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) c) (Set.Ioi c) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy
    rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
    have hpart1 : ∫⁻ x in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (min a (x ^ 2) / x ^ 2) =
        ENNReal.ofReal c := by
      have h1 : ∀ x ∈ Set.Ioc (0 : ℝ) c,
          ENNReal.ofReal (min a (x ^ 2) / x ^ 2) = 1 := fun x hx ↦ by
        have hx2 : x ^ 2 ≤ a := by
          calc x ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hx.1.le hx.2 2
            _ = a := Real.sq_sqrt ha
        rw [min_eq_right hx2, div_self (pow_ne_zero 2 hx.1.ne'), ENNReal.ofReal_one]
      rw [setLIntegral_congr_fun measurableSet_Ioc h1, setLIntegral_one, Real.volume_Ioc, sub_zero]
    have hpart2 : ∫⁻ x in Set.Ioi c, ENNReal.ofReal (min a (x ^ 2) / x ^ 2) =
        ENNReal.ofReal c := by
      have h2 : ∀ x ∈ Set.Ioi c, min a (x ^ 2) / x ^ 2 = a * x ^ (-2 : ℝ) := fun x hx ↦ by
        have hx_pos : 0 < x := hc.trans hx
        have hx2 : a ≤ x ^ 2 := by
          calc a = c ^ 2 := (Real.sq_sqrt ha).symm
            _ ≤ x ^ 2 := pow_le_pow_left₀ hc.le hx.le 2
        rw [min_eq_left hx2, div_eq_mul_inv]
        congr 1
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le,
          Real.rpow_natCast]
      have hint : IntegrableOn (fun x : ℝ ↦ a * x ^ (-2 : ℝ)) (Set.Ioi c) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul a
      have hcalc : ∫ x in Set.Ioi c, a * x ^ (-2 : ℝ) = c := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hc]
        have hpow : c ^ (-2 + 1 : ℝ) = c⁻¹ := by
          rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        rw [hpow]
        have hc2 : c * c = a := Real.mul_self_sqrt ha
        field_simp [hc.ne']
        linarith
      rw [setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [h2 x hx],
        ← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
            mul_nonneg ha (Real.rpow_nonneg (hc.trans hx).le _)), hcalc]
    rw [hpart1, hpart2, ← ENNReal.ofReal_add hc.le hc.le, two_mul]

end BDGHelpers

/-! ### Section 1: Scalar quadratic variation martingale -/

section ScalarQuadraticVariation

variable {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
  {e : HilbertBasis κ ℝ U} {T : ℝ≥0}

/-- For a real-valued cylindrical Hilbert–Schmidt Wiener integral `I` on `[0, T]`, there exists a
continuous, monotone, adapted quadratic-variation process `Q` agreeing a.s. with
`∫_0^{min t T} ‖Φ_s‖_HS^2 ds` such that `t ↦ I (min t T) ^ 2 - Q t` is an
`ℱ`-martingale. -/
theorem IsCylindricalHSWienerIntegral.martingale_sq_sub_energy
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {I : ℝ≥0 → Ω → ℝ}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    ∃ Q : ℝ≥0 → Ω → ℝ,
      StronglyAdapted ℱ Q ∧
      (∀ ω, Continuous (fun t ↦ Q t ω)) ∧
      (∀ ω, Monotone (fun t ↦ Q t ω)) ∧
      (∀ ω, Q 0 ω = 0) ∧
      (∀ t ω, 0 ≤ Q t ω) ∧
      (∀ t ω, Q t ω = Q (min t T) ω) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, Q t ω = ∫ s in Set.Icc (0 : ℝ) t,
        (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∧
      Martingale (fun t ω ↦ I (min t T) ω ^ 2 - Q t ω) ℱ P := by
  classical
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let N₀ : Set Ω := toMeasurable P {ω | ¬ IntegrableOn
    (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T)}
  have hN₀_null : P N₀ = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp hI.ae_integrableOn_hilbertSchmidtNorm_sq
  have hN₀_mΩ : MeasurableSet[mΩ] N₀ := measurableSet_toMeasurable P _
  have hN₀_F0 : MeasurableSet[ℱ 0] N₀ := hβ.measurableSet_zero_of_null hN₀_mΩ hN₀_null
  have hN₀_int {ω : Ω} (hω : ω ∉ N₀) :
      IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T) := by
    by_contra h
    exact hω (subset_toMeasurable P _ h)
  let Q (t : ℝ≥0) (ω : Ω) : ℝ :=
    if ω ∈ N₀ then 0 else ∫ s in Set.Icc (0 : ℝ) (min t T : ℝ≥0),
      (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hQ_min (t : ℝ≥0) (ω : Ω) : Q t ω = Q (min t T) ω := by
    dsimp only [Q]; rw [min_eq_left (min_le_right t T)]
  have hQ_zero (ω : Ω) : Q 0 ω = 0 := by
    dsimp only [Q]; split_ifs <;> simp
  have hQ_nn (t : ℝ≥0) (ω : Ω) : 0 ≤ Q t ω := by
    dsimp only [Q]; split_ifs
    · exact le_rfl
    · exact setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hQ_mono (ω : Ω) : Monotone (fun t ↦ Q t ω) := by
    intro s t hst
    dsimp only [Q]
    split_ifs with hω
    · exact le_rfl
    · exact setIntegral_mono_set
        ((hN₀_int hω).mono_set
          (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_right t T))))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr
          (min_le_min_right T hst))))
  have hQ_cont (ω : Ω) : Continuous (fun t ↦ Q t ω) := by
    by_cases hω : ω ∈ N₀
    · simp only [Q, hω, ↓reduceIte]; exact continuous_const
    · simp only [Q, hω, ↓reduceIte]
      have hc1 : ContinuousOn (fun x : ℝ ↦ ∫ s in Set.Icc (0 : ℝ) x,
          (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T) :=
        intervalIntegral.continuousOn_primitive_Icc (hN₀_int hω)
      have hc2 : Continuous (fun t : ℝ≥0 ↦ ((min t T : ℝ≥0) : ℝ)) :=
        NNReal.continuous_coe.comp (continuous_id.min continuous_const)
      exact hc1.comp_continuous hc2 fun t ↦
        ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (min_le_right t T)⟩
  have hQ_ae : ∀ᵐ ω ∂P, ∀ t ≤ T, Q t ω = ∫ s in Set.Icc (0 : ℝ) t,
      (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    filter_upwards [compl_mem_ae_iff.mpr hN₀_null] with ω hω t ht
    have hω' : ω ∉ N₀ := hω
    simp only [Q, hω', ↓reduceIte, min_eq_left ht]
  have hQ_sa : StronglyAdapted ℱ Q := by
    intro t
    let t' : ℝ≥0 := min t T
    have ht' : t' ≤ T := min_le_right t T
    have hf_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ (Φ s ω).hilbertSchmidtNorm ^ 2) :=
      hs_norm_sq_isStronglyProgressiveOn e hI.isStronglyProgressiveOn
        (fun s hs ω ↦ hI.isHilbertSchmidt hs ω)
    have hprod_sm : @StronglyMeasurable (Ω × ℝ) ℝ _ ((ℱ t').prod inferInstance)
        (fun q : Ω × ℝ ↦ (Φ (min q.2.toNNReal t') q.1).hilbertSchmidtNorm ^ 2) := by
      let φ : Ω × ℝ → Set.Iic t' × Ω :=
        fun q ↦ (⟨min q.2.toNNReal t', min_le_right _ _⟩, q.1)
      have hφ : @Measurable (Ω × ℝ) (Set.Iic t' × Ω) ((ℱ t').prod inferInstance)
          (Subtype.instMeasurableSpace.prod (ℱ t')) φ := by
        refine Measurable.prodMk ?_ (@measurable_fst Ω ℝ (ℱ t') inferInstance)
        exact ((continuous_real_toNNReal.min continuous_const).measurable.comp
          (@measurable_snd Ω ℝ (ℱ t') inferInstance)).subtype_mk
      exact (hf_prog t' ht').comp_measurable hφ
    have hint_sm : StronglyMeasurable[ℱ t'] (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t',
        (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) := by
      have h1 : StronglyMeasurable[ℱ t'] (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t',
          (Φ (min s.toNNReal t') ω).hilbertSchmidtNorm ^ 2) :=
        @StronglyMeasurable.integral_prod_right' Ω ℝ ℝ (ℱ t') inferInstance
          (volume.restrict (Set.Icc (0 : ℝ) t')) _ _ _ _ hprod_sm
      have heq : (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t',
          (Φ (min s.toNNReal t') ω).hilbertSchmidtNorm ^ 2) =
          fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t', (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
        ext ω
        exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
      exact heq ▸ h1
    have hN₀_t : MeasurableSet[ℱ t] N₀ :=
      ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) N₀ hN₀_F0
    exact stronglyMeasurable_zero.piecewise hN₀_t (hint_sm.mono (ℱ.mono (min_le_left t T)))
  have hQ_int (t : ℝ≥0) : Integrable (Q t) P := by
    refine hI.integrable_integral_hilbertSchmidtNorm_sq.mono'
      ((hQ_sa t).mono (ℱ.le t)).aestronglyMeasurable ?_
    filter_upwards [hQ_ae, hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω1 hω2
    rw [Real.norm_of_nonneg (hQ_nn t ω), hQ_min t ω, hω1 (min t T) (min_le_right t T)]
    exact setIntegral_mono_set hω2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_right t T))))
  let M (t : ℝ≥0) (ω : Ω) : ℝ := I (min t T) ω ^ 2 - Q t ω
  have hM_sa : StronglyAdapted ℱ M := fun t ↦
    (((hI.hasContinuousSupMoment.stronglyAdapted (min_le_right t T)).mono
      (ℱ.mono (min_le_left t T))).pow 2).sub (hQ_sa t)
  have hM_int (t : ℝ≥0) : Integrable (M t) P :=
    (hI.hasContinuousSupMoment.memLp_eval (min_le_right t T)).integrable_sq.sub (hQ_int t)
  refine ⟨Q, hQ_sa, hQ_cont, hQ_mono, hQ_zero, hQ_nn, hQ_min, hQ_ae, hM_sa, fun {s t} hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hM_int t)
    (fun A _ _ ↦ (hM_int s).integrableOn) (fun A hA _ ↦ ?_)
    (hM_sa s).aestronglyMeasurable).symm
  by_cases hsT : T ≤ s
  · have h1 : min s T = T := min_eq_right hsT
    have h2 : min t T = T := min_eq_right (hsT.trans hst)
    have hEq : M s = M t := by ext ω; simp [M, h1, h2, hQ_min s ω, hQ_min t ω]
    rw [hEq]
  · have hs : s ≤ T := (lt_of_not_ge hsT).le
    set t' : ℝ≥0 := min t T
    have hst' : s ≤ t' := le_min hst hs
    have ht' : t' ≤ T := min_le_right t T
    have hMs_eq : M s = fun ω ↦ I s ω ^ 2 - Q s ω := by ext ω; simp [M, min_eq_left hs]
    have hMt_eq : M t = fun ω ↦ I t' ω ^ 2 - Q t' ω := by
      ext ω; simp [M, t', hQ_min t ω]
    rw [hMs_eq, hMt_eq, integral_sub
        (hI.hasContinuousSupMoment.memLp_eval hs).integrable_sq.integrableOn
        (hQ_int s).integrableOn,
      integral_sub
        (hI.hasContinuousSupMoment.memLp_eval ht').integrable_sq.integrableOn
        (hQ_int t').integrableOn]
    suffices hkey : ∫ ω in A, I t' ω ^ 2 ∂P - ∫ ω in A, I s ω ^ 2 ∂P =
        ∫ ω in A, Q t' ω ∂P - ∫ ω in A, Q s ω ∂P by linarith
    obtain ⟨n, F, τ, Ψ, -, hτ, hΨm, hΨ_bd, hΨ₂, hlim⟩ := exists_hsStepApprox_tendsto e T
      hI.isStronglyProgressiveOn (fun r hr ω ↦ hI.isHilbertSchmidt hr ω)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
    let S (m : ℕ) (r : ℝ) (ω : Ω) : U →L[ℝ] ℝ :=
      hsStepApprox e (F m) (τ m) (Ψ m) (n m) r ω
    let E (m : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ :=
      cylindricalElemIntegral e β (fun i ↦ min (τ m i) u) (Ψ m) (F m) (n m) ω
    let Qm (m : ℕ) (u : ℝ≥0) (ω : Ω) : ℝ :=
      ∫ r in Set.Icc (0 : ℝ) u, (S m r ω).hilbertSchmidtNorm ^ 2
    have hE_mem (m : ℕ) (u : ℝ≥0) : MemLp (E m u) 2 P :=
      memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ m).monotoneOn
        (hΨm m) (hΨ₂ m) u
    have hQm_int (m : ℕ) (u : ℝ≥0) : Integrable (Qm m u) P := by
      simpa only [Qm, S, integral_hilbertSchmidtNorm_sq_hsStepApprox e (F m) (hτ m).monotoneOn
          (Ψ m) u] using
        integrable_finsetSum (Finset.range (n m)) fun i hi ↦
          (integrable_finsetSum (F m) fun k hk ↦
            (hΨ₂ m i (Finset.mem_range.mp hi) k hk).norm.integrable_sq).const_mul _
    have hstep_eq (m : ℕ) :
        ∫ ω in A, E m t' ω ^ 2 ∂P - ∫ ω in A, E m s ω ^ 2 ∂P =
          ∫ ω in A, Qm m t' ω ∂P - ∫ ω in A, Qm m s ω ∂P := by
      obtain ⟨Cm, hCm⟩ := hΨ_bd m
      have hstep (i : ℕ) (hi : i < n m) : τ m i ≤ τ m (i + 1) :=
        (hτ m).monotoneOn (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi))
          (Nat.le_succ i)
      let τ' : ℕ → ℝ≥0 := fun i ↦ max s (min (τ m i) t')
      let Ψ' : ℕ → Ω → (U →L[ℝ] ℝ) :=
        fun i ω ↦ if τ m i ≤ t' then Ψ m i ω else 0
      let Ψ'' : ℕ → Ω → (U →L[ℝ] ℝ) :=
        fun i ω ↦ if ω ∈ A ∧ τ m i ≤ t' then Ψ m i ω else 0
      have hτ' : MonotoneOn τ' (Set.Iic (n m)) := fun i hi j hj hij ↦
        max_le_max_left s (min_le_min_right t' ((hτ m).monotoneOn hi hj hij))
      have hΨ'm (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
          StronglyMeasurable[ℱ (τ' i)] (fun ω ↦ Ψ' i ω (e k)) := by
        by_cases hle : τ m i ≤ t'
        · simp only [Ψ', hle, ↓reduceIte]
          exact (hΨm m i hi k hk).mono (ℱ.mono ((le_min le_rfl hle).trans (le_max_right _ _)))
        · simp only [Ψ', hle, ↓reduceIte, zero_apply]
          exact stronglyMeasurable_zero
      have hΨ''m (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
          StronglyMeasurable[ℱ (τ' i)] (fun ω ↦ Ψ'' i ω (e k)) := by
        have hA' : MeasurableSet[ℱ (τ' i)] A := ℱ.mono (le_max_left _ _) A hA
        have heq : (fun ω ↦ Ψ'' i ω (e k)) = A.indicator (fun ω ↦ Ψ' i ω (e k)) := by
          ext ω
          by_cases hω : ω ∈ A <;> by_cases hle : τ m i ≤ t' <;> simp [Ψ'', Ψ', hω, hle]
        rw [heq]; exact (hΨ'm i hi k hk).indicator hA'
      have hΨ''₂ (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
          MemLp (fun ω ↦ Ψ'' i ω (e k)) 2 P := by
        have heq : (fun ω ↦ Ψ'' i ω (e k)) =
            A.indicator (fun ω ↦ if τ m i ≤ t' then Ψ m i ω (e k) else 0) := by
          ext ω; by_cases hω : ω ∈ A <;> by_cases hle : τ m i ≤ t' <;> simp [Ψ'', hω, hle]
        rw [heq]
        refine MemLp.indicator (ℱ.le s A hA).nullMeasurableSet ?_
        by_cases hle : τ m i ≤ t'
        · simpa only [hle, ↓reduceIte] using hΨ₂ m i hi k hk
        · simp only [hle, ↓reduceIte]; exact MemLp.zero
      have hE_diff (ω : Ω) :
          E m t' ω - E m s ω = cylindricalElemIntegral e β τ' Ψ' (F m) (n m) ω := by
        simp only [E, cylindricalElemIntegral_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hi' := Finset.mem_range.mp hi
        rw [← sub_smul, sub_min_eq_sub_max_min (f := fun r ↦ β k r ω) (hstep i hi') hst']
        by_cases hle : τ m i ≤ t'
        · simp only [τ', Ψ', hle, ↓reduceIte]
        · have hgt : t' ≤ τ m i := le_of_not_ge hle
          have h1 : τ' i = t' := by dsimp only [τ']; rw [min_eq_right hgt, max_eq_right hst']
          have h2 : τ' (i + 1) = t' := by
            dsimp only [τ']; rw [min_eq_right (hgt.trans (hstep i hi')), max_eq_right hst']
          simp only [τ', h1, h2, sub_self, zero_smul]
      have hE_ind (ω : Ω) :
          A.indicator (fun ω ↦ (E m t' ω - E m s ω) ^ 2) ω =
            ‖cylindricalElemIntegral e β τ' Ψ'' (F m) (n m) ω‖ ^ 2 := by
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, sq_abs, hE_diff ω]
          congr 1
          simp only [cylindricalElemIntegral_apply]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hle : τ m i ≤ t' <;> simp [Ψ', Ψ'', hω, hle]
        · rw [Set.indicator_of_notMem hω]
          have h0 : cylindricalElemIntegral e β τ' Ψ'' (F m) (n m) ω = 0 := by
            simp only [cylindricalElemIntegral_apply]
            exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
              simp [Ψ'', hω]
          rw [h0, norm_zero, zero_pow two_ne_zero]
      have hEs_sm : StronglyMeasurable[ℱ s] (E m s) := by
        simp only [E, cylindricalElemIntegral_def]
        refine Finset.stronglyMeasurable_fun_sum (Finset.range (n m)) fun i hi ↦
          Finset.stronglyMeasurable_fun_sum (F m) fun k hk ↦ ?_
        have hi' := Finset.mem_range.mp hi
        by_cases hle : τ m i ≤ s
        · have hβ_sm : StronglyMeasurable[ℱ s] (fun ω ↦
              β k (min (τ m (i + 1)) s) ω - β k (min (τ m i) s) ω) :=
            ((hβ.isCylindricalPreBrownian.adapted k (min (τ m (i + 1)) s)).mono
              (ℱ.mono (min_le_right _ _)) le_rfl).stronglyMeasurable.sub
              ((hβ.isCylindricalPreBrownian.adapted k (min (τ m i) s)).mono
                (ℱ.mono (min_le_right _ _)) le_rfl).stronglyMeasurable
          exact hβ_sm.smul ((hΨm m i hi' k hk).mono (ℱ.mono hle))
        · have hgt : s ≤ τ m i := le_of_not_ge hle
          have hzero : (fun ω ↦ (β k (min (τ m (i + 1)) s) ω - β k (min (τ m i) s) ω) •
              Ψ m i ω (e k)) = 0 := by
            ext ω; simp [min_eq_right hgt, min_eq_right (hgt.trans (hstep i hi'))]
          rw [hzero]; exact stronglyMeasurable_zero
      have hcross : ∫ ω in A, E m s ω * (E m t' ω - E m s ω) ∂P = 0 := by
        have hrew : (fun ω ↦ E m s ω * (E m t' ω - E m s ω)) = fun ω ↦
            ∑ i ∈ Finset.range (n m), ∑ k ∈ F m,
              (β k (τ' (i + 1)) ω - β k (τ' i) ω) • (E m s ω * Ψ' i ω (e k)) := by
          ext ω; rw [hE_diff ω, cylindricalElemIntegral_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [smul_eq_mul]; ring
        have hterm_mem (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
            MemLp (fun ω ↦ E m s ω * Ψ' i ω (e k)) 2 P := by
          refine ((hE_mem m s).norm.const_mul (max 0 Cm)).mono'
            (((hEs_sm.mono (ℱ.le s)).mul
              ((hΨ'm i hi k hk).mono (ℱ.le _))).aestronglyMeasurable)
            (Eventually.of_forall fun ω ↦ ?_)
          rw [norm_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          by_cases hle : τ m i ≤ t'
          · simp only [Ψ', hle, ↓reduceIte]
            exact (hCm i hi k hk ω).trans (le_max_right _ _)
          · simp only [Ψ', hle, ↓reduceIte, zero_apply, norm_zero]
            exact le_max_left _ _
        have hterm_int (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
            IntegrableOn (fun ω ↦ (β k (τ' (i + 1)) ω - β k (τ' i) ω) •
              (E m s ω * Ψ' i ω (e k))) A P :=
          (hβ.isCylindricalPreBrownian.memLp_smul_sub k
            (hτ' (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i))
            ((hEs_sm.mono (ℱ.mono (le_max_left _ _))).mul (hΨ'm i hi k hk))
            (hterm_mem i hi k hk)).integrable one_le_two |>.integrableOn
        rw [hrew, integral_finsetSum (Finset.range (n m)) fun i hi ↦
            integrable_finsetSum (F m) fun k hk ↦ hterm_int i (Finset.mem_range.mp hi) k hk]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        rw [integral_finsetSum (F m) fun k hk ↦ hterm_int i hi' k hk]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        exact hβ.isCylindricalPreBrownian.setIntegral_smul_sub_eq_zero k
          (hτ' (Set.mem_Iic.mpr hi'.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi')) (Nat.le_succ i))
          ((hEs_sm.mono (ℱ.mono (le_max_left _ _))).mul (hΨ'm i hi' k hk))
          (hterm_mem i hi' k hk) (ℱ.mono (le_max_left _ _) A hA)
      have hsq_term : ∫ ω in A, (E m t' ω - E m s ω) ^ 2 ∂P =
          ∫ ω in A, Qm m t' ω ∂P - ∫ ω in A, Qm m s ω ∂P := by
        rw [← integral_indicator (ℱ.le s A hA),
          integral_congr_ae (Eventually.of_forall hE_ind),
          hβ.isCylindricalPreBrownian.integral_norm_sq_cylindricalElemIntegral
            e hτ' hΨ''m hΨ''₂,
          ← integral_sub (hQm_int m t').integrableOn (hQm_int m s).integrableOn]
        have hrhs_eq (ω : Ω) : Qm m t' ω - Qm m s ω =
            ∑ i ∈ Finset.range (n m), ((τ' (i + 1) : ℝ) - (τ' i : ℝ)) *
              ∑ k ∈ F m, ‖Ψ' i ω (e k)‖ ^ 2 := by
          simp only [Qm, S, integral_hilbertSchmidtNorm_sq_hsStepApprox e (F m) (hτ m).monotoneOn
            (Ψ m), ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := Finset.mem_range.mp hi
          rw [← sub_mul]
          simp_rw [← NNReal.coe_min]
          rw [sub_min_eq_sub_max_min (f := NNReal.toReal) (hstep i hi') hst']
          by_cases hle : τ m i ≤ t'
          · simp only [τ', Ψ', hle, ↓reduceIte]
          · have hgt : t' ≤ τ m i := le_of_not_ge hle
            have h1 : τ' i = t' := by dsimp only [τ']; rw [min_eq_right hgt, max_eq_right hst']
            have h2 : τ' (i + 1) = t' := by
              dsimp only [τ']; rw [min_eq_right (hgt.trans (hstep i hi')), max_eq_right hst']
            simp only [τ', h1, h2, sub_self, zero_mul]
        rw [integral_congr_ae (Eventually.of_forall hrhs_eq),
          integral_finsetSum (Finset.range (n m)) fun i hi ↦
            (integrable_finsetSum (F m) fun k hk ↦ by
              by_cases hle : τ m i ≤ t'
              · have heq : (fun ω ↦ ‖Ψ' i ω (e k)‖ ^ 2) =
                    fun ω ↦ ‖Ψ m i ω (e k)‖ ^ 2 := by
                  ext ω; simp only [Ψ', hle, ↓reduceIte]
                rw [heq]
                exact (hΨ₂ m i (Finset.mem_range.mp hi) k hk).norm.integrable_sq.integrableOn
              · simp [Ψ', hle]).const_mul _]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [integral_const_mul, ← integral_indicator (ℱ.le s A hA)]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hle : τ m i ≤ t' <;> simp [Ψ', Ψ'', hω, hle]
        · rw [Set.indicator_of_notMem hω]
          exact (Finset.sum_eq_zero fun k _ ↦ by simp [Ψ'', hω])
      have hdecomp : ∫ ω in A, E m t' ω ^ 2 ∂P - ∫ ω in A, E m s ω ^ 2 ∂P =
          ∫ ω in A, (E m t' ω - E m s ω) ^ 2 ∂P +
            2 * ∫ ω in A, E m s ω * (E m t' ω - E m s ω) ∂P := by
        have hsq_diff : IntegrableOn (fun ω ↦ (E m t' ω - E m s ω) ^ 2) A P :=
          ((hE_mem m t').sub (hE_mem m s)).integrable_sq.integrableOn
        have hmul_int : IntegrableOn (fun ω ↦ E m s ω * (E m t' ω - E m s ω)) A P :=
          ((hE_mem m s).integrable_mul ((hE_mem m t').sub (hE_mem m s))).integrableOn
        rw [← integral_sub (hE_mem m t').integrable_sq.integrableOn
            (hE_mem m s).integrable_sq.integrableOn,
          ← integral_const_mul, ← integral_add hsq_diff (hmul_int.const_mul 2)]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
      rw [hdecomp, hcross, mul_zero, add_zero, hsq_term]
    have hE_lim (u : ℝ≥0) (hu : u ≤ T) :
        Tendsto (fun m ↦ ∫ ω in A, E m u ω ^ 2 ∂P) atTop
          (𝓝 (∫ ω in A, I u ω ^ 2 ∂P)) := by
      have h := tendsto_setIntegral_norm_sq_of_tendsto_L2 (fun m ↦ hE_mem m u)
        (hI.hasContinuousSupMoment.memLp_eval hu)
        (hI.tendsto_elemIntegral hu (fun m ↦ (hτ m).monotoneOn) hΨm hΨ₂
          (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
              setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
            (fun m ↦ integral_hs_diff_Icc_le e T hI.isStronglyProgressiveOn
              (fun r hr ω ↦ hI.isHilbertSchmidt hr ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
              hI.integrable_integral_hilbertSchmidtNorm_sq (hτ m).monotoneOn
              (hΨm m) (hΨ₂ m) hu)
            hlim))
        (A := A)
      simpa only [Real.norm_eq_abs, sq_abs] using h
    have hQ_lim (u : ℝ≥0) (hu : u ≤ T) :
        Tendsto (fun m ↦ ∫ ω in A, Qm m u ω ∂P) atTop
          (𝓝 (∫ ω in A, Q u ω ∂P)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set B : ℝ :=
        ∫ ω, (∫ r in Set.Icc (0 : ℝ) T, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P
      have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
      set δ : ℝ := ε / (2 * (B + 1))
      have hδ : 0 < δ := by positivity
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / (2 * (1 + 1 / δ))) (by positivity)
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, ← integral_sub (hQm_int m u).integrableOn (hQ_int u).integrableOn]
      have hd := integrable_hs_sub_step_norm_sq e T hI.isStronglyProgressiveOn
        (fun r hr ω ↦ hI.isHilbertSchmidt hr ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
        hI.integrable_integral_hilbertSchmidtNorm_sq (hτ m).monotoneOn (hΨm m) (hΨ₂ m)
      have hsub : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) T :=
        Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hu)
      have h1 : |∫ ω in A, (Qm m u ω - Q u ω) ∂P| ≤
          δ * B + (1 + 1 / δ) * ∫ ω, (∫ r in Set.Icc (0 : ℝ) T,
            (Φ r.toNNReal ω - S m r ω).hilbertSchmidtNorm ^ 2) ∂P := by
        refine abs_integral_le_integral_abs.trans ?_
        refine (setIntegral_mono_set (f := fun ω ↦ |Qm m u ω - Q u ω|)
          ((hQm_int m u).sub (hQ_int u)).abs.integrableOn
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun _ _ ↦ Set.mem_univ _)).trans ?_
        rw [Measure.restrict_univ, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (hI.integrable_integral_hilbertSchmidtNorm_sq.const_mul δ)
            (hd.2.const_mul (1 + 1 / δ))]
        refine integral_mono_ae ((hQm_int m u).sub (hQ_int u)).abs
          ((hI.integrable_integral_hilbertSchmidtNorm_sq.const_mul δ).add
            (hd.2.const_mul (1 + 1 / δ))) ?_
        filter_upwards [hQ_ae, hI.ae_integrableOn_hilbertSchmidtNorm_sq, hd.1]
          with ω hωQ hωΦ hωd
        have hSm_int : IntegrableOn (fun r : ℝ ↦ (S m r ω).hilbertSchmidtNorm ^ 2)
            (Set.Icc 0 u) :=
          (integrable_hsStepApprox_norm_sq (ℱ := ℱ) (P := P) e hu (hτ m).monotoneOn
            (hΨm m) (hΨ₂ m)).1 ω
        dsimp only [Pi.sub_apply, Qm, Pi.add_apply]
        rw [hωQ u hu, ← integral_sub hSm_int (hωΦ.mono_set hsub)]
        refine abs_integral_le_integral_abs.trans ?_
        have hrhs_s : IntegrableOn (fun r : ℝ ↦
            δ * (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2 +
            (1 + 1 / δ) * (Φ r.toNNReal ω - S m r ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T) :=
          (hωΦ.const_mul δ).add (hωd.const_mul (1 + 1 / δ))
        refine (setIntegral_mono_on (hSm_int.sub (hωΦ.mono_set hsub)).abs (hrhs_s.mono_set hsub)
            measurableSet_Icc fun r hr ↦ ?_).trans ?_
        · dsimp only [Pi.sub_apply]
          have hrT : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hu
          have habs : |(Φ r.toNNReal ω).hilbertSchmidtNorm - (S m r ω).hilbertSchmidtNorm| ≤
              (Φ r.toNNReal ω - S m r ω).hilbertSchmidtNorm :=
            abs_hilbertSchmidtNorm_sub_le (hI.isHilbertSchmidt hrT ω)
              (isHilbertSchmidt_hsStepApprox e (F m) (τ m) (Ψ m) (n m) r ω)
          rw [abs_sub_comm]
          exact abs_sq_sub_sq_le_young (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
            (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) habs hδ
        · refine (setIntegral_mono_set hrhs_s (Eventually.of_forall fun _ ↦ by positivity)
              (Eventually.of_forall hsub)).trans ?_
          rw [integral_add (hωΦ.const_mul δ) (hωd.const_mul _),
            integral_const_mul, integral_const_mul]
      have h2 : δ * B < ε / 2 := by
        have hpos : 0 < B + 1 := by linarith
        dsimp only [δ]
        rw [show ε / (2 * (B + 1)) * B = (ε / 2) * (B / (B + 1)) by field_simp]
        exact mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one hpos).mpr (by linarith))
      have h3 : (1 + 1 / δ) * ∫ ω, (∫ r in Set.Icc (0 : ℝ) T,
          (Φ r.toNNReal ω - S m r ω).hilbertSchmidtNorm ^ 2) ∂P < ε / 2 := by
        have hlt := hN m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
          setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)] at hlt
        have hpos : 0 < 1 + 1 / δ := by positivity
        have hmul := mul_lt_mul_of_pos_left hlt hpos
        have hrhs : (1 + 1 / δ) * (ε / (2 * (1 + 1 / δ))) = ε / 2 := by field_simp
        linarith
      linarith
    exact tendsto_nhds_unique ((hE_lim t' ht').sub (hE_lim s hs))
      (((hQ_lim t' ht').sub (hQ_lim s hs)).congr fun m ↦ (hstep_eq m).symm)

end ScalarQuadraticVariation

/-! ### Section 2: Burkholder–Davis–Gundy $p = 1$ maximal inequality -/

section BDGOne

variable {Ω κ U : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
  {e : HilbertBasis κ ℝ U} {T : ℝ≥0}

/-- **Burkholder–Davis–Gundy $p = 1$ maximal inequality** for real-valued cylindrical
Hilbert–Schmidt Wiener integrals on `[0, T]`:
`∫ ω, sup_{t ≤ T} |I t ω| ∂P ≤ 9 * ∫ ω, √(∫_0^T ‖Φ_s ω‖_HS^2 ds) ∂P`. -/
theorem IsCylindricalHSWienerIntegral.integral_sSup_abs_le
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {I : ℝ≥0 → Ω → ℝ}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    ∫ ω, sSup ((fun t : ℝ≥0 ↦ |I t ω|) '' Set.Iic T) ∂P ≤
      9 * ∫ ω, Real.sqrt (∫ s in Set.Icc (0 : ℝ) T,
        (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let N (t : ℝ≥0) (ω : Ω) : ℝ := I (min t T) ω
  have hN_mart : Martingale N ℱ P := hI.martingale_min hβ
  have hN_cont (ω : Ω) : Continuous (fun t ↦ N t ω) :=
    (hI.hasContinuousSupMoment.continuousOn_path ω).comp_continuous
      (continuous_id.min continuous_const) (fun t ↦ min_le_right t T)
  obtain ⟨Q, hQ_sa, hQ_cont, hQ_mono, hQ_zero, hQ_nn, _, hQ_ae, hM_mart⟩ :=
    hI.martingale_sq_sub_energy hβ
  let M (t : ℝ≥0) (ω : Ω) : ℝ := N t ω ^ 2 - Q t ω
  have hM_cont (ω : Ω) : Continuous (fun t ↦ M t ω) := ((hN_cont ω).pow 2).sub (hQ_cont ω)
  have hM_zero (ω : Ω) : M 0 ω = 0 := by
    simp [M, N, hI.eval_zero ω, hQ_zero ω]
  let Nstar (ω : Ω) : ℝ := sSup ((fun t : ℝ≥0 ↦ |I t ω|) '' Set.Iic T)
  have hNstar_eq (ω : Ω) : Nstar ω = sSup ((fun t : ℝ≥0 ↦ |N t ω|) '' Set.Icc 0 T) := by
    dsimp only [Nstar]
    rw [← NNReal.bot_eq_zero, Set.Icc_bot]
    congr 1; ext y; simp only [Set.mem_image, Set.mem_Iic]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by simp [N, min_eq_left ht]⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by simp [N, min_eq_left ht]⟩
  have hNstar_nn (ω : Ω) : 0 ≤ Nstar ω :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  have hNstar_int : Integrable Nstar P :=
    (hI.hasContinuousSupMoment.memLp_sSup_norm.integrable one_le_two).congr
      (Eventually.of_forall fun ω ↦ by simp [Nstar, Real.norm_eq_abs])
  have hsqrt_meas : Measurable (fun ω ↦ Real.sqrt (Q T ω)) :=
    Real.continuous_sqrt.measurable.comp ((hQ_sa T).mono (ℱ.le T)).measurable
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (Q T ω)) P := by
    have hQ_intT : Integrable (Q T) P := hI.integrable_integral_hilbertSchmidtNorm_sq.congr
      (hQ_ae.mono fun ω hω ↦ (hω T le_rfl).symm)
    refine ((integrable_const (1 : ℝ)).add hQ_intT).mono' hsqrt_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    dsimp only [Pi.add_apply]
    have hnn := hQ_nn T ω
    nlinarith [sq_nonneg (Real.sqrt (Q T ω) - 1), Real.sq_sqrt hnn]
  have htail (lam : ℝ) (hlam : 0 < lam) :
      P {ω | lam < Nstar ω} ≤
        P {ω | lam ≤ Real.sqrt (Q T ω)} +
          4 * ∫⁻ ω, ENNReal.ofReal (min (Q T ω) (lam ^ 2) / lam ^ 2) ∂P := by
    let σ : Ω → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (Q · ω) (Set.Ici (lam ^ 2)) 0
    have hσ : IsStoppingTime ℱ σ :=
      hQ_sa.adapted.isStoppingTime_hittingAfter_of_isClosed hQ_cont isClosed_Ici 0
    have hNσ_mart : Martingale (stoppedProcess N σ) ℱ P :=
      hN_mart.stoppedProcess_of_continuous hN_cont hσ
    have hMσ_mart : Martingale (stoppedProcess M σ) ℱ P :=
      hM_mart.stoppedProcess_of_continuous hM_cont hσ
    have hNσ_cont (ω : Ω) : Continuous (fun t ↦ stoppedProcess N σ t ω) := by
      cases h : σ ω with
      | top =>
        have heq : (fun t ↦ stoppedProcess N σ t ω) = fun t ↦ N t ω := by
          ext t; exact stoppedProcess_eq_of_le (h ▸ le_top)
        rw [heq]; exact hN_cont ω
      | coe u =>
        have heq : (fun t ↦ stoppedProcess N σ t ω) = fun t ↦ N (min t u) ω := by
          ext t
          rcases le_total t u with htu | hut
          · rw [min_eq_left htu]; exact stoppedProcess_eq_of_le (h ▸ WithTop.coe_le_coe.mpr htu)
          · rw [min_eq_right hut, stoppedProcess_eq_of_ge (h ▸ WithTop.coe_le_coe.mpr hut),
              h, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
        rw [heq]; exact (hN_cont ω).comp (continuous_id.min continuous_const)
    have hQσ_eq (ω : Ω) : stoppedProcess Q σ T ω = min (Q T ω) (lam ^ 2) := by
      by_cases hlt : Q T ω < lam ^ 2
      · have hnot : ¬ σ ω ≤ T := by
          rw [isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous (hQ_cont ω).isRightContinuous]
          rintro ⟨u, hu, hmem⟩
          exact not_lt_of_ge ((hQ_mono ω hu.2).trans' hmem) hlt
        rw [stoppedProcess_eq_of_le (le_of_not_ge hnot), min_eq_left hlt.le]
      · have hge : lam ^ 2 ≤ Q T ω := le_of_not_gt hlt
        have hle : σ ω ≤ T :=
          (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
            (hQ_cont ω).isRightContinuous).mpr ⟨T, ⟨zero_le, le_rfl⟩, hge⟩
        obtain ⟨u, hu_eq, _, hu_mem⟩ :=
          isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous (hQ_cont ω).isRightContinuous
            (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
        have hu_le : Q u ω ≤ lam ^ 2 :=
          (hQ_cont ω).le_of_le_hittingAfter_Ici zero_le
            (by rw [hQ_zero ω]; exact sq_nonneg lam) hu_eq.ge
        have hQu : Q u ω = lam ^ 2 := le_antisymm hu_le hu_mem
        rw [stoppedProcess_eq_of_ge hle, min_eq_right hge]
        dsimp only [σ]
        rw [hu_eq, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, hQu]
    have hMσ_split (ω : Ω) :
        stoppedProcess M σ T ω = stoppedProcess N σ T ω ^ 2 - stoppedProcess Q σ T ω := by
      cases h : σ ω with
      | top =>
        rw [stoppedProcess_eq_of_le (h ▸ le_top), stoppedProcess_eq_of_le (h ▸ le_top),
          stoppedProcess_eq_of_le (h ▸ le_top)]
      | coe u =>
        rcases le_total T u with hTu | huT
        · rw [stoppedProcess_eq_of_le (h ▸ WithTop.coe_le_coe.mpr hTu),
            stoppedProcess_eq_of_le (h ▸ WithTop.coe_le_coe.mpr hTu),
            stoppedProcess_eq_of_le (h ▸ WithTop.coe_le_coe.mpr hTu)]
        · rw [stoppedProcess_eq_of_ge (h ▸ WithTop.coe_le_coe.mpr huT),
            stoppedProcess_eq_of_ge (h ▸ WithTop.coe_le_coe.mpr huT),
            stoppedProcess_eq_of_ge (h ▸ WithTop.coe_le_coe.mpr huT)]
    have hQσ_int : Integrable (stoppedProcess Q σ T) P := by
      have hsm : StronglyMeasurable (fun ω ↦ min (Q T ω) (lam ^ 2)) :=
        (((hQ_sa T).mono (ℱ.le T)).measurable.min measurable_const).stronglyMeasurable
      refine (integrable_const (lam ^ 2)).mono'
        (hsm.aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦ (hQσ_eq ω).symm))
        (Eventually.of_forall fun ω ↦ ?_)
      rw [hQσ_eq ω, Real.norm_of_nonneg (le_min (hQ_nn T ω) (sq_nonneg lam))]
      exact min_le_right _ _
    have hNσ_sq_int : Integrable (fun ω ↦ stoppedProcess N σ T ω ^ 2) P := by
      have heq : (fun ω ↦ stoppedProcess N σ T ω ^ 2) =
          fun ω ↦ stoppedProcess M σ T ω + stoppedProcess Q σ T ω := by
        ext ω; linarith [hMσ_split ω]
      rw [heq]; exact (hMσ_mart.integrable T).add hQσ_int
    have hNσ_mem : MemLp (stoppedProcess N σ T) 2 P :=
      (memLp_two_iff_integrable_sq
        ((hNσ_mart.stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable).mpr hNσ_sq_int
    have hMσ_mean : ∫ ω, stoppedProcess M σ T ω ∂P = 0 := by
      have h0 : ∫ ω in Set.univ, stoppedProcess M σ 0 ω ∂P =
          ∫ ω in Set.univ, stoppedProcess M σ T ω ∂P :=
        hMσ_mart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
      simp only [Measure.restrict_univ] at h0
      rw [← h0]
      have hzero : ∀ ω, stoppedProcess M σ 0 ω = 0 := fun ω ↦ by
        have hle0 : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ σ ω :=
          WithTop.coe_zero (α := ℝ≥0) ▸ bot_le
        rw [stoppedProcess_eq_of_le hle0]; exact hM_zero ω
      simp [hzero]
    have hNσ_sq_eq : ∫ ω, stoppedProcess N σ T ω ^ 2 ∂P =
        ∫ ω, min (Q T ω) (lam ^ 2) ∂P := by
      have heq : (fun ω ↦ stoppedProcess N σ T ω ^ 2) =
          fun ω ↦ stoppedProcess M σ T ω + stoppedProcess Q σ T ω := by
        ext ω; linarith [hMσ_split ω]
      rw [heq, integral_add (hMσ_mart.integrable T) hQσ_int, hMσ_mean, zero_add]
      exact integral_congr_ae (Eventually.of_forall hQσ_eq)
    let Nσstar (ω : Ω) : ℝ :=
      sSup ((fun t : ℝ≥0 ↦ |stoppedProcess N σ t ω|) '' Set.Icc 0 T)
    have hDoob : ∫ ω, Nσstar ω ^ 2 ∂P ≤ 4 * ∫ ω, min (Q T ω) (lam ^ 2) ∂P := by
      rw [← hNσ_sq_eq]
      exact hNσ_mart.integral_sq_sSup_abs_Icc_le (Eventually.of_forall hNσ_cont) T hNσ_mem
    have hNσstar_mem : MemLp Nσstar 2 P :=
      hNσ_mart.memLp_sSup_abs_Icc (Eventually.of_forall hNσ_cont) T hNσ_mem
    have hsub_ev : {ω | lam < Nstar ω} ⊆
        {ω | lam ≤ Real.sqrt (Q T ω)} ∪ {ω | lam < Nσstar ω} := by
      intro ω hω
      by_cases hq : lam ≤ Real.sqrt (Q T ω)
      · exact Or.inl hq
      · right
        have hq' : Q T ω < lam ^ 2 := by
          have h1 : Real.sqrt (Q T ω) < lam := lt_of_not_ge hq
          calc Q T ω = Real.sqrt (Q T ω) ^ 2 := (Real.sq_sqrt (hQ_nn T ω)).symm
            _ < lam ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
        have hnot : ¬ σ ω ≤ T := by
          rw [isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous (hQ_cont ω).isRightContinuous]
          rintro ⟨u, hu, hmem⟩
          exact not_lt_of_ge ((hQ_mono ω hu.2).trans' hmem) hq'
        have hT_le : (T : WithTop ℝ≥0) ≤ σ ω := le_of_not_ge hnot
        have hNσ_eq : Nσstar ω = Nstar ω := by
          rw [hNstar_eq ω]; dsimp only [Nσstar]
          congr 1; ext y; simp only [Set.mem_image, Set.mem_Icc]
          constructor
          · rintro ⟨t, ht, rfl⟩
            exact ⟨t, ht, by
              rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr ht.2).trans hT_le)]⟩
          · rintro ⟨t, ht, rfl⟩
            exact ⟨t, ht, by
              rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr ht.2).trans hT_le)]⟩
        change lam < Nσstar ω
        rwa [hNσ_eq]
    refine (measure_mono hsub_ev).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    have hsub_sq : {ω | lam < Nσstar ω} ⊆
        {ω | ENNReal.ofReal (lam ^ 2) ≤ ENNReal.ofReal (Nσstar ω ^ 2)} := fun ω hω ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hlam.le (le_of_lt hω) 2)
    have hcheb : ENNReal.ofReal (lam ^ 2) * P {ω | lam < Nσstar ω} ≤
        ∫⁻ ω, ENNReal.ofReal (Nσstar ω ^ 2) ∂P := by
      refine (mul_le_mul' le_rfl (measure_mono hsub_sq)).trans ?_
      exact mul_meas_ge_le_lintegral₀ (hNσstar_mem.integrable_sq.aemeasurable.ennreal_ofReal) _
    have hlint_le : ∫⁻ ω, ENNReal.ofReal (Nσstar ω ^ 2) ∂P ≤
        ENNReal.ofReal (4 * ∫ ω, min (Q T ω) (lam ^ 2) ∂P) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hNσstar_mem.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hDoob
    have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
    have hlam2_ne0 : ENNReal.ofReal (lam ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hlam2_pos).ne'
    have hmul_inv := mul_le_mul' (le_refl (ENNReal.ofReal (lam ^ 2))⁻¹) (hcheb.trans hlint_le)
    rw [← mul_assoc, ENNReal.inv_mul_cancel hlam2_ne0 ENNReal.ofReal_ne_top, one_mul] at hmul_inv
    refine hmul_inv.trans_eq ?_
    have hmin_int : Integrable (fun ω ↦ min (Q T ω) (lam ^ 2)) P :=
      hQσ_int.congr (Eventually.of_forall hQσ_eq)
    rw [← ENNReal.ofReal_inv_of_pos hlam2_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam2_pos.le),
      show (lam ^ 2)⁻¹ * (4 * ∫ ω, min (Q T ω) (lam ^ 2) ∂P) =
        4 * ∫ ω, min (Q T ω) (lam ^ 2) / lam ^ 2 ∂P by
        simp_rw [div_eq_inv_mul, integral_const_mul]; ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ofReal_integral_eq_lintegral_ofReal (hmin_int.div_const _)
        (Eventually.of_forall fun ω ↦
          div_nonneg (le_min (hQ_nn T ω) hlam2_pos.le) hlam2_pos.le)]
    simp
  have hmeas_min : Measurable (Function.uncurry fun (lam : ℝ) (ω : Ω) ↦
      ENNReal.ofReal (min (Q T ω) (lam ^ 2) / lam ^ 2)) :=
    ((((((hQ_sa T).mono (ℱ.le T)).measurable.comp measurable_snd).min
      (measurable_fst.pow_const 2)).div (measurable_fst.pow_const 2))).ennreal_ofReal
  have hmain_lint : ∫⁻ ω, ENNReal.ofReal (Nstar ω) ∂P ≤
      9 * ∫⁻ ω, ENNReal.ofReal (Real.sqrt (Q T ω)) ∂P := by
    rw [lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hNstar_nn) hNstar_int.aemeasurable]
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun lam hlam ↦
      htail lam hlam)).trans_eq ?_
    rw [lintegral_add_right _ (hmeas_min.lintegral_prod_right.const_mul 4),
      ← lintegral_eq_lintegral_meas_le P (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
        hsqrt_int.aemeasurable,
      lintegral_const_mul _ hmeas_min.lintegral_prod_right,
      lintegral_lintegral_swap hmeas_min.aemeasurable]
    have hswap : ∫⁻ ω, (∫⁻ lam in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (min (Q T ω) (lam ^ 2) / lam ^ 2)) ∂P =
        2 * ∫⁻ ω, ENNReal.ofReal (Real.sqrt (Q T ω)) ∂P := by
      simp_rw [fun ω ↦ lintegral_min_div_sq_Ioi (hQ_nn T ω),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      exact lintegral_const_mul 2 hsqrt_meas.ennreal_ofReal
    rw [hswap, ← mul_assoc]
    set S : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (Real.sqrt (Q T ω)) ∂P
    calc S + (4 * 2) * S = 1 * S + 8 * S := by rw [one_mul]; norm_num
      _ = (1 + 8) * S := (add_mul 1 8 S).symm
      _ = 9 * S := by norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal hNstar_int (Eventually.of_forall hNstar_nn),
    ← ofReal_integral_eq_lintegral_ofReal hsqrt_int
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
    show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)] at hmain_lint
  have hle : ∫ ω, Nstar ω ∂P ≤ 9 * ∫ ω, Real.sqrt (Q T ω) ∂P :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
      (integral_nonneg fun _ ↦ Real.sqrt_nonneg _))).mp hmain_lint
  refine hle.trans_eq ?_
  congr 1
  exact integral_congr_ae (hQ_ae.mono fun ω hω ↦ by dsimp only; rw [hω T le_rfl])

end BDGOne

/-! ### Section 3: Existence of cylindrical scalar inner stochastic integrals -/

section InnerIntegralExistence

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}

private lemma innerIntegral_approx_cauchy
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → H} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hX : HasContinuousSupMoment ℱ P T 2 X)
    (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt)
    (hΦ_int_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
      (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P)
    {Mn : ℕ → ℝ≥0 → Ω → ℝ}
    (hMn : ∀ n : ℕ, IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ (innerSL ℝ (clampBall (n : ℝ) (X s ω))).comp (Φ s ω)) (Mn n))
    (k : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn m t ω - Mn n t ω|) '' Set.Iic T) ∂P <
        (1 / 2 : ℝ) ^ k := by
  let _ := ‹CompleteSpace H›
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Ψ (n : ℕ) (s : ℝ≥0) (ω : Ω) : U →L[ℝ] ℝ :=
    (innerSL ℝ (clampBall (n : ℝ) (X s ω))).comp (Φ s ω)
  let Xstar (ω : Ω) : ℝ := sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T)
  have hXstar_meas : Measurable Xstar := measurable_sSup_norm_image_Iic
    (fun t ht ↦ (hX.stronglyAdapted ht).mono (ℱ.le t)) hX.continuousOn_path
  have hXstar_nn (ω : Ω) : 0 ≤ Xstar ω :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  have hX_le_star {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) : ‖X t ω‖ ≤ Xstar ω := by
    have hbdd := ((isCompact_Iic_nnreal T).image_of_continuousOn
      (continuous_norm.comp_continuousOn (hX.continuousOn_path ω))).bddAbove
    exact le_csSup hbdd (Set.mem_image_of_mem _ ht)
  let QΦ (ω : Ω) : ℝ := ∫ s in Set.Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hQΦ_nn (ω : Ω) : 0 ≤ QΦ ω :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  let G (ω : Ω) : ℝ := 9 * (Xstar ω ^ 2 + QΦ ω)
  have hG_nn (ω : Ω) : 0 ≤ G ω :=
    mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (hQΦ_nn ω))
  have hG_int : Integrable G P := (hX.memLp_sSup_norm.integrable_sq.add hΦ_int).const_mul 9
  have hD_bound (N m n : ℕ) (hm : N ≤ m) (hn : N ≤ n) :
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn m t ω - Mn n t ω|) '' Set.Iic T) ∂P ≤
        ∫ ω, {ω | (N : ℝ) < Xstar ω}.indicator G ω ∂P := by
    have hsub := (hMn m).sub hβ (hMn n)
    have hbdg := hsub.integral_sSup_abs_le hβ
    refine hbdg.trans ?_
    have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (∫ s in Set.Icc (0 : ℝ) T,
        (Ψ m s.toNNReal ω - Ψ n s.toNNReal ω).hilbertSchmidtNorm ^ 2)) P := by
      refine ((integrable_const (1 : ℝ)).add hsub.integrable_integral_hilbertSchmidtNorm_sq).mono'
        (Real.continuous_sqrt.comp_aestronglyMeasurable
          hsub.integrable_integral_hilbertSchmidtNorm_sq.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ ∫ s in Set.Icc (0 : ℝ) T,
          (Ψ m s.toNNReal ω - Ψ n s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (Real.sqrt (∫ s in Set.Icc (0 : ℝ) T,
        (Ψ m s.toNNReal ω - Ψ n s.toNNReal ω).hilbertSchmidtNorm ^ 2) - 1), Real.sq_sqrt hnn]
    rw [← integral_const_mul]
    refine integral_mono_ae (hsqrt_int.const_mul 9)
      (hG_int.indicator (measurableSet_lt measurable_const hXstar_meas)) ?_
    filter_upwards [hΦ_int_ae, hsub.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hωΦ hωd
    by_cases hgt : (N : ℝ) < Xstar ω
    · rw [Set.indicator_of_mem hgt]
      have hle_int : ∫ s in Set.Icc (0 : ℝ) T,
          (Ψ m s.toNNReal ω - Ψ n s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
          (2 * Xstar ω) ^ 2 * QΦ ω := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hωd (hωΦ.const_mul _) measurableSet_Icc fun s hs ↦ ?_
        have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
        have hrew : Ψ m s.toNNReal ω - Ψ n s.toNNReal ω =
            (innerSL ℝ (clampBall (m : ℝ) (X s.toNNReal ω) -
              clampBall (n : ℝ) (X s.toNNReal ω))).comp (Φ s.toNNReal ω) := by
          ext u; simp [Ψ]
        rw [hrew, ← mul_pow]
        refine pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) ?_ 2
        refine (hilbertSchmidtNorm_comp_left_le (hΦ_hs s.toNNReal hsT ω) _).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        refine (norm_innerSL_le _).trans ((norm_sub_le _ _).trans ?_)
        have h1 := norm_clampBall_le_norm (Nat.cast_nonneg m) (X s.toNNReal ω)
        have h2 := norm_clampBall_le_norm (Nat.cast_nonneg n) (X s.toNNReal ω)
        have h3 := hX_le_star hsT ω
        linarith
      have hsqrt_le : Real.sqrt (∫ s in Set.Icc (0 : ℝ) T,
          (Ψ m s.toNNReal ω - Ψ n s.toNNReal ω).hilbertSchmidtNorm ^ 2) ≤
          Xstar ω ^ 2 + QΦ ω := by
        calc Real.sqrt (∫ s in Set.Icc (0 : ℝ) T,
              (Ψ m s.toNNReal ω - Ψ n s.toNNReal ω).hilbertSchmidtNorm ^ 2)
            ≤ Real.sqrt ((2 * Xstar ω) ^ 2 * QΦ ω) := Real.sqrt_le_sqrt hle_int
          _ = 2 * Xstar ω * Real.sqrt (QΦ ω) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hXstar_nn ω])]
          _ ≤ Xstar ω ^ 2 + QΦ ω := by
              nlinarith [sq_nonneg (Xstar ω - Real.sqrt (QΦ ω)), Real.sq_sqrt (hQΦ_nn ω)]
      dsimp only [G]; linarith
    · rw [Set.indicator_of_notMem hgt]
      have hleN : Xstar ω ≤ (N : ℝ) := le_of_not_gt hgt
      have hzero : ∫ s in Set.Icc (0 : ℝ) T,
          (Ψ m s.toNNReal ω - Ψ n s.toNNReal ω).hilbertSchmidtNorm ^ 2 = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
        have hxm : ‖X s.toNNReal ω‖ ≤ (m : ℝ) :=
          (hX_le_star hsT ω).trans (hleN.trans (Nat.cast_le.mpr hm))
        have hxn : ‖X s.toNNReal ω‖ ≤ (n : ℝ) :=
          (hX_le_star hsT ω).trans (hleN.trans (Nat.cast_le.mpr hn))
        simp [Ψ, clampBall_eq_self_of_norm_le hxm, clampBall_eq_self_of_norm_le hxn]
      rw [hzero, Real.sqrt_zero, mul_zero]
  have htail_lim : Tendsto (fun N : ℕ ↦ ∫ ω, {ω | (N : ℝ) < Xstar ω}.indicator G ω ∂P)
      atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence G
      (F := fun N : ℕ ↦ {ω | (N : ℝ) < Xstar ω}.indicator G) (f := fun _ ↦ (0 : ℝ))
      (fun N ↦
        (hG_int.indicator (measurableSet_lt measurable_const hXstar_meas)).aestronglyMeasurable)
      hG_int (fun N ↦ Eventually.of_forall fun ω ↦ by
        by_cases hω : (N : ℝ) < Xstar ω
        · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (hG_nn ω)]
        · rw [Set.indicator_of_notMem hω, norm_zero]; exact hG_nn ω)
      (Eventually.of_forall fun ω ↦ by
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Xstar ω)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
        have hnot : ¬ (N : ℝ) < Xstar ω := not_lt_of_ge (hN₀.trans (Nat.cast_le.mpr hN))
        rw [Set.indicator_of_notMem hnot])
    simpa only [integral_zero] using hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_lim ((1 / 2 : ℝ) ^ k) (by positivity)
  refine ⟨N, fun m hm n hn ↦ (hD_bound N m n hm hn).trans_lt ?_⟩
  have hlt := hN N le_rfl
  have hnn : 0 ≤ ∫ ω, {ω | (N : ℝ) < Xstar ω}.indicator G ω ∂P :=
    integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hG_nn _) ω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
  exact hlt

private lemma innerIntegral_limit_from_seq
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {Ψ : ℕ → ℝ≥0 → Ω → (U →L[ℝ] ℝ)} {Mn : ℕ → ℝ≥0 → Ω → ℝ}
    (hMn : ∀ n : ℕ, IsCylindricalHSWienerIntegral ℱ P β e T (Ψ n) (Mn n))
    (hN_ex : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn m t ω - Mn n t ω|) '' Set.Iic T) ∂P <
        (1 / 2 : ℝ) ^ k) :
    ∃ M : ℝ≥0 → Ω → ℝ,
      HasContinuousSupMoment ℱ P T 1 M ∧
      (∀ ω, M 0 ω = 0) ∧
      (∀ t ≤ T, ∫ ω, M t ω ∂P = 0) ∧
      Tendsto (fun n ↦
          ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Set.Iic T) ∂P)
        atTop (𝓝 0) := by
  classical
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let D (m n : ℕ) (ω : Ω) : ℝ :=
    sSup ((fun t : ℝ≥0 ↦ |Mn m t ω - Mn n t ω|) '' Set.Iic T)
  have hD_nn (m n : ℕ) (ω : Ω) : 0 ≤ D m n ω :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  have hD_meas (m n : ℕ) : Measurable (D m n) := by
    have heq : D m n = fun ω ↦
        sSup ((fun t : ℝ≥0 ↦ ‖Mn m t ω - Mn n t ω‖) '' Set.Iic T) := by
      ext ω; simp [D, Real.norm_eq_abs]
    rw [heq]
    exact measurable_sSup_norm_image_Iic
      (fun t ht ↦
        (((hMn m).sub hβ (hMn n)).hasContinuousSupMoment.stronglyAdapted ht).mono (ℱ.le t))
      ((hMn m).sub hβ (hMn n)).hasContinuousSupMoment.continuousOn_path
  have hD_int (m n : ℕ) : Integrable (D m n) P :=
    (((hMn m).sub hβ (hMn n)).hasContinuousSupMoment.memLp_sSup_norm.integrable one_le_two).congr
      (Eventually.of_forall fun ω ↦ by simp [D, Real.norm_eq_abs])
  have hD_le_sSup (m n : ℕ) (ω : Ω) {t : ℝ≥0} (ht : t ≤ T) :
      |Mn m t ω - Mn n t ω| ≤ D m n ω := by
    have hcont := ((hMn m).sub hβ (hMn n)).hasContinuousSupMoment.continuousOn_path ω
    have hbdd := ((isCompact_Iic_nnreal T).image_of_continuousOn
      (continuous_abs.comp_continuousOn hcont)).bddAbove
    exact le_csSup hbdd (Set.mem_image_of_mem _ ht)
  obtain ⟨φ, hφ_strict, hD_lt⟩ :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ k m n, φ k ≤ m → φ k ≤ n → ∫ ω, D m n ω ∂P < (1 / 2 : ℝ) ^ k := by
    let φ₀ : ℕ → ℕ :=
      Nat.rec (hN_ex 0).choose fun k prev ↦ max (prev + 1) (hN_ex (k + 1)).choose
    refine ⟨φ₀, strictMono_nat_of_lt_succ fun k ↦
        lt_of_lt_of_le (Nat.lt_succ_self (φ₀ k)) (le_max_left _ _), fun k m n hm hn ↦ ?_⟩
    have hge : (hN_ex k).choose ≤ φ₀ k := by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    exact (hN_ex k).choose_spec m (hge.trans hm) n (hge.trans hn)
  let S (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
    ∑' j : ℕ, ENNReal.ofReal (D (φ (k + j + 1)) (φ (k + j)) ω)
  have hS_meas (k : ℕ) : Measurable (S k) :=
    Measurable.tsum fun j ↦ (hD_meas _ _).ennreal_ofReal
  have hS_lint (k : ℕ) : ∫⁻ ω, S k ω ∂P ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by
    rw [lintegral_tsum fun j ↦ (hD_meas _ _).ennreal_ofReal.aemeasurable]
    have hterm (j : ℕ) : ∫⁻ ω, ENNReal.ofReal (D (φ (k + j + 1)) (φ (k + j)) ω) ∂P ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * (2⁻¹ : ℝ≥0∞) ^ j := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hD_int _ _) (Eventually.of_forall (hD_nn _ _))]
      have hlt : ∫ ω, D (φ (k + j + 1)) (φ (k + j)) ω ∂P ≤ (1 / 2 : ℝ) ^ (k + j) :=
        (hD_lt (k + j) (φ (k + j + 1)) (φ (k + j))
          (hφ_strict.monotone (Nat.le_succ _)) le_rfl).le
      refine (ENNReal.ofReal_le_ofReal hlt).trans_eq ?_
      rw [pow_add, ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [ENNReal.ofReal_pow (by positivity), one_div,
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    refine (tsum_le_tsum hterm).trans_eq ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h2 : (1 - (2⁻¹ : ℝ≥0∞))⁻¹ = 2 := by
      have h1 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
        have hne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.inv_ne_top.mpr (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        rw [ENNReal.sub_eq_of_eq_add hne]
        simpa only [two_mul] using
          (ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).symm
      rw [h1, inv_inv]
    rw [h2, mul_comm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  let tail (k : ℕ) (ω : Ω) : ℝ := (S k ω).toReal
  have htail_nn (k : ℕ) (ω : Ω) : 0 ≤ tail k ω := ENNReal.toReal_nonneg
  have htail_int (k : ℕ) : Integrable (tail k) P :=
    integrable_toReal_of_lintegral_ne_top (hS_meas k).aemeasurable
      ((hS_lint k).trans_lt ENNReal.ofReal_lt_top).ne
  have htail_le (k : ℕ) : ∫ ω, tail k ω ∂P ≤ 2 * (1 / 2 : ℝ) ^ k := by
    have hae_ne : ∀ᵐ ω ∂P, S k ω ≠ ⊤ :=
      (ae_lt_top (hS_meas k) ((hS_lint k).trans_lt ENNReal.ofReal_lt_top).ne).mono fun _ h ↦ h.ne
    have hlint : ∫⁻ ω, ENNReal.ofReal (tail k ω) ∂P = ∫⁻ ω, S k ω ∂P :=
      lintegral_congr_ae (hae_ne.mono fun ω hω ↦ ENNReal.ofReal_toReal hω)
    rw [← ofReal_integral_eq_lintegral_ofReal (htail_int k) (Eventually.of_forall (htail_nn k))]
      at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlint.le.trans (hS_lint k))
  let N_bad : Set Ω := toMeasurable P {ω | S 0 ω = ⊤}
  have hN_null : P N_bad = 0 := by
    have hne : ∀ᵐ ω ∂P, S 0 ω ≠ ⊤ :=
      (ae_lt_top (hS_meas 0) ((hS_lint 0).trans_lt ENNReal.ofReal_lt_top).ne).mono fun _ h ↦ h.ne
    rw [measure_toMeasurable]
    simpa only [not_not] using ae_iff.mp hne
  have hN_F0 : MeasurableSet[ℱ 0] N_bad :=
    hβ.measurableSet_zero_of_null (measurableSet_toMeasurable P _) hN_null
  have hS_lt_top {ω : Ω} (hω : ω ∉ N_bad) (k : ℕ) : S k ω < ⊤ := by
    have h0 : S 0 ω < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
      hω (subset_toMeasurable P _ htop)
    have hle : S k ω ≤ S 0 ω := by
      let a : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (D (φ (j + 1)) (φ j) ω)
      dsimp only [S]
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      calc ∑ j ∈ s, ENNReal.ofReal (D (φ (k + j + 1)) (φ (k + j)) ω)
          = ∑ j ∈ s, a (k + j) := rfl
        _ = ∑ i ∈ s.image (fun j ↦ k + j), a i :=
              (Finset.sum_image fun _ _ _ _ h ↦ Nat.add_left_cancel h).symm
        _ ≤ ∑' i, a i := sum_le_tsum _
        _ = ∑' j, ENNReal.ofReal (D (φ (0 + j + 1)) (φ (0 + j)) ω) := by
              simp only [a, zero_add]
    exact lt_of_le_of_lt hle h0
  have hD_summable {ω : Ω} (hω : ω ∉ N_bad) (k : ℕ) :
      Summable (fun j ↦ D (φ (k + j + 1)) (φ (k + j)) ω) := by
    have hsum := ENNReal.summable_toReal (hS_lt_top hω k).ne
    refine hsum.congr fun j ↦ ENNReal.toReal_ofReal (hD_nn _ _ ω)
  have htsum_eq {ω : Ω} (hω : ω ∉ N_bad) (k : ℕ) :
      ∑' j : ℕ, D (φ (k + j + 1)) (φ (k + j)) ω = tail k ω := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hD_nn _ _ ω) (hD_summable hω k)
    have h2 : ENNReal.ofReal (∑' j : ℕ, D (φ (k + j + 1)) (φ (k + j)) ω) = S k ω := h1
    dsimp only [tail]
    rw [← h2, ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ hD_nn _ _ ω)]
  let M (t : ℝ≥0) (ω : Ω) : ℝ :=
    if ω ∈ N_bad then 0 else limUnder atTop (fun k ↦ Mn (φ k) t ω)
  have hM_zero (ω : Ω) : M 0 ω = 0 := by
    dsimp only [M]; split_ifs
    · rfl
    · simp_rw [fun k ↦ (hMn (φ k)).eval_zero ω]; exact tendsto_const_nhds.limUnder_eq
  have hM_tendsto {ω : Ω} (hω : ω ∉ N_bad) {t : ℝ≥0} (ht : t ≤ T) :
      Tendsto (fun k ↦ Mn (φ k) t ω) atTop (𝓝 (M t ω)) := by
    have hcauchy : CauchySeq (fun k ↦ Mn (φ k) t ω) := by
      refine cauchySeq_of_summable_dist ?_
      refine (hD_summable hω 0).of_nonneg_of_le (fun _ ↦ dist_nonneg) fun k ↦ ?_
      rw [Real.dist_eq, abs_sub_comm, zero_add]
      exact hD_le_sSup (φ (k + 1)) (φ k) ω ht
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hlim : limUnder atTop (fun k ↦ Mn (φ k) t ω) = y := hy.limUnder_eq
    simpa only [M, hω, ↓reduceIte, hlim] using hy
  have hM_sub_le {ω : Ω} (hω : ω ∉ N_bad) (k : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
      |Mn (φ k) t ω - M t ω| ≤ tail k ω := by
    have hstep_le (m : ℕ) : |Mn (φ (k + m)) t ω - Mn (φ k) t ω| ≤
        ∑ j ∈ Finset.range m, D (φ (k + j + 1)) (φ (k + j)) ω := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have htri : |Mn (φ (k + (m + 1))) t ω - Mn (φ k) t ω| ≤
            |Mn (φ (k + m + 1)) t ω - Mn (φ (k + m)) t ω| +
            |Mn (φ (k + m)) t ω - Mn (φ k) t ω| := by
          have hrew : Mn (φ (k + (m + 1))) t ω - Mn (φ k) t ω =
              (Mn (φ (k + m + 1)) t ω - Mn (φ (k + m)) t ω) +
              (Mn (φ (k + m)) t ω - Mn (φ k) t ω) := by rw [← add_assoc]; ring
          rw [hrew]; exact abs_add_le _ _
        have hlast := hD_le_sSup (φ (k + m + 1)) (φ (k + m)) ω ht
        linarith
    have hle_tail (m : ℕ) : |Mn (φ (k + m)) t ω - Mn (φ k) t ω| ≤ tail k ω := by
      rw [← htsum_eq hω k]
      exact (hstep_le m).trans
        ((hD_summable hω k).sum_le_tsum (Finset.range m) fun j _ ↦ hD_nn _ _ ω)
    have hshift : Tendsto (fun m ↦ k + m) atTop atTop := by
      simpa only [add_comm] using tendsto_add_atTop_nat k
    have hlim : Tendsto (fun m ↦ |Mn (φ (k + m)) t ω - Mn (φ k) t ω|) atTop
        (𝓝 |M t ω - Mn (φ k) t ω|) :=
      ((hM_tendsto hω ht).comp hshift).sub_const _ |>.abs
    rw [abs_sub_comm]
    exact le_of_tendsto hlim (Eventually.of_forall hle_tail)
  have hM_cont (ω : Ω) : ContinuousOn (fun t : ℝ≥0 ↦ M t ω) (Set.Iic T) := by
    by_cases hω : ω ∈ N_bad
    · have heq : (fun t : ℝ≥0 ↦ M t ω) = fun _ ↦ (0 : ℝ) := by
        ext t; simp only [M, hω, ↓reduceIte]
      rw [heq]; exact continuousOn_const
    · have hunif : TendstoUniformlyOn (fun k (t : ℝ≥0) ↦ Mn (φ k) t ω) (fun t ↦ M t ω)
          atTop (Set.Iic T) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        have hsum0 : Summable (fun j ↦ D (φ (j + 1)) (φ j) ω) := by
          simpa only [zero_add] using hD_summable hω 0
        have htail_lim_ω : Tendsto (fun k ↦ tail k ω) atTop (𝓝 0) := by
          have h1 := hsum0.hasSum.tendsto_sum_nat
          have h2 : Tendsto (fun k ↦ (∑' j, D (φ (j + 1)) (φ j) ω) -
              ∑ j ∈ Finset.range k, D (φ (j + 1)) (φ j) ω) atTop (𝓝 0) := by
            simpa only [sub_self] using
              (tendsto_const_nhds (x := ∑' j, D (φ (j + 1)) (φ j) ω)).sub h1
          refine h2.congr fun k ↦ ?_
          rw [← htsum_eq hω k]
          have hsplit := hsum0.sum_add_tsum_nat_add k
          have hrew : (fun j ↦ D (φ ((j + k) + 1)) (φ (j + k)) ω) =
              fun j ↦ D (φ (k + j + 1)) (φ (k + j)) ω := by
            ext j; rw [add_comm j k]
          rw [hrew] at hsplit
          linarith
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail_lim_ω ε hε)
        refine Filter.eventually_atTop.mpr ⟨K, fun k hk t ht ↦ ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        have hlt := hK k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (htail_nn k ω)] at hlt
        exact (hM_sub_le hω k ht).trans_lt hlt
      exact hunif.continuousOn
        (Eventually.of_forall fun k ↦
          (hMn (φ k)).hasContinuousSupMoment.continuousOn_path ω).frequently
  have hM_adapt {t : ℝ≥0} (ht : t ≤ T) : StronglyMeasurable[ℱ t] (M t) := by
    have hNt : MeasurableSet[ℱ t] N_bad := ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) N_bad hN_F0
    have hseq (k : ℕ) : StronglyMeasurable[ℱ t] (N_badᶜ.indicator (Mn (φ k) t)) :=
      ((hMn (φ k)).hasContinuousSupMoment.stronglyAdapted ht).indicator hNt.compl
    refine @stronglyMeasurable_of_tendsto Ω ℝ ℕ (ℱ t) _ _ atTop _ _
      (fun k ↦ N_badᶜ.indicator (Mn (φ k) t)) (M t) hseq ?_
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ N_bad
    · have hzero : (fun k ↦ N_badᶜ.indicator (Mn (φ k) t) ω) = fun _ ↦ (0 : ℝ) := by
        ext k; simp [Set.indicator_of_notMem (show ω ∉ N_badᶜ from not_not.mpr hω)]
      rw [hzero]; simp only [M, hω, ↓reduceIte]; exact tendsto_const_nhds
    · have hEq : (fun k ↦ N_badᶜ.indicator (Mn (φ k) t) ω) = fun k ↦ Mn (φ k) t ω := by
        ext k; exact Set.indicator_of_mem hω _
      rw [hEq]; exact hM_tendsto hω ht
  have hM_sup_mem :
      MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Set.Iic T)) 1 P := by
    have hmeas := measurable_sSup_norm_image_Iic (T := T)
      (fun t ht ↦ (hM_adapt ht).mono (ℱ.le t)) hM_cont
    have hdom : Integrable (fun ω ↦
        sSup ((fun t : ℝ≥0 ↦ ‖Mn (φ 0) t ω‖) '' Set.Iic T) + tail 0 ω) P :=
      ((hMn (φ 0)).hasContinuousSupMoment.memLp_sSup_norm.integrable one_le_two).add (htail_int 0)
    rw [memLp_one_iff_integrable]
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω
    have hω' : ω ∉ N_bad := hω
    have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖M t ω‖) '' Set.Iic T) :=
      Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    refine csSup_le ((Set.nonempty_Iic (a := T)).image _) fun _ ⟨t, ht, hr⟩ ↦ ?_
    subst hr
    have hbdd := ((isCompact_Iic_nnreal T).image_of_continuousOn
      (continuous_norm.comp_continuousOn
        ((hMn (φ 0)).hasContinuousSupMoment.continuousOn_path ω))).bddAbove
    have h0 : ‖Mn (φ 0) t ω‖ ≤
        sSup ((fun t : ℝ≥0 ↦ ‖Mn (φ 0) t ω‖) '' Set.Iic T) :=
      le_csSup hbdd (Set.mem_image_of_mem _ ht)
    have h1 : |Mn (φ 0) t ω - M t ω| ≤ tail 0 ω := hM_sub_le hω' 0 ht
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs] at h0 ⊢
    have htri := abs_sub_abs_le_abs_sub (M t ω) (Mn (φ 0) t ω)
    rw [abs_sub_comm] at htri
    linarith
  have hM_sup : HasContinuousSupMoment ℱ P T 1 M :=
    ⟨fun _ ht ↦ hM_adapt ht, hM_cont, hM_sup_mem⟩
  have hdiff_pt (n k : ℕ) {ω : Ω} (hω : ω ∉ N_bad) :
      sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Set.Iic T) ≤
        D n (φ k) ω + tail k ω := by
    refine csSup_le ((Set.nonempty_Iic (a := T)).image _) fun _ ⟨t, ht, hr⟩ ↦ ?_
    subst hr
    have h1 := hD_le_sSup n (φ k) ω ht
    have h2 : |Mn (φ k) t ω - M t ω| ≤ tail k ω := hM_sub_le hω k ht
    have htri : |Mn n t ω - M t ω| ≤
        |Mn n t ω - Mn (φ k) t ω| + |Mn (φ k) t ω - M t ω| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (Mn n t ω - Mn (φ k) t ω) (Mn (φ k) t ω - M t ω)
    linarith
  have hMn_tendsto :
      Tendsto (fun n ↦
          ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Set.Iic T) ∂P)
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 3 * (1 / 2 : ℝ) ^ k < ε := by
      have hlim : Tendsto (fun k : ℕ ↦ 3 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
            (by norm_num) (by norm_num)).const_mul 3
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hlim ε hε
      refine ⟨k, ?_⟩
      have hlt := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact hlt
    refine ⟨φ k, fun n hn ↦ ?_⟩
    have hnn : 0 ≤ ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Set.Iic T) ∂P :=
      integral_nonneg fun ω ↦ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hdiff_int : Integrable (fun ω ↦
        sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Set.Iic T)) P := by
      have hmeas : Measurable (fun ω ↦
          sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Set.Iic T)) := by
        have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Set.Iic T)) =
            fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Mn n t ω - M t ω‖) '' Set.Iic T) := by
          ext ω; simp [Real.norm_eq_abs]
        rw [heq]
        exact measurable_sSup_norm_image_Iic
          (fun t ht ↦ (((hMn n).hasContinuousSupMoment.stronglyAdapted ht).sub
            (hM_adapt ht)).mono (ℱ.le t))
          (fun ω ↦ ((hMn n).hasContinuousSupMoment.continuousOn_path ω).sub (hM_cont ω))
      refine ((hD_int n (φ k)).add (htail_int k)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω
      have hnnω : 0 ≤ sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Set.Iic T) :=
        Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
      rw [Real.norm_of_nonneg hnnω]
      exact hdiff_pt n k hω
    have hle : ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn n t ω - M t ω|) '' Set.Iic T) ∂P ≤
        ∫ ω, D n (φ k) ω ∂P + ∫ ω, tail k ω ∂P := by
      rw [← integral_add (hD_int n (φ k)) (htail_int k)]
      refine integral_mono_ae hdiff_int ((hD_int n (φ k)).add (htail_int k)) ?_
      filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω
      exact hdiff_pt n k hω
    have h1 := hD_lt k n (φ k) hn le_rfl
    have h2 := htail_le k
    linarith
  have hM_mean (t : ℝ≥0) (ht : t ≤ T) : ∫ ω, M t ω ∂P = 0 := by
    have hle (n : ℕ) : |∫ ω, M t ω ∂P| ≤
        ∫ ω, sSup ((fun s : ℝ≥0 ↦ |Mn n s ω - M s ω|) '' Set.Iic T) ∂P := by
      have hsub_eq : ∫ ω, M t ω ∂P = -(∫ ω, (Mn n t ω - M t ω) ∂P) := by
        rw [integral_sub ((hMn n).hasContinuousSupMoment.memLp_eval ht |>.integrable one_le_two)
          ((hM_sup.memLp_eval ht).integrable le_rfl),
          (hMn n).integral_eq_zero ht, zero_sub, neg_neg]
      rw [hsub_eq, abs_neg]
      refine abs_integral_le_integral_abs.trans ?_
      have hsup_int : Integrable (fun ω ↦
          sSup ((fun s : ℝ≥0 ↦ |Mn n s ω - M s ω|) '' Set.Iic T)) P := by
        have hmeas : Measurable (fun ω ↦
            sSup ((fun s : ℝ≥0 ↦ |Mn n s ω - M s ω|) '' Set.Iic T)) := by
          have heq : (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ |Mn n s ω - M s ω|) '' Set.Iic T)) =
              fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖Mn n s ω - M s ω‖) '' Set.Iic T) := by
            ext ω; simp [Real.norm_eq_abs]
          rw [heq]
          exact measurable_sSup_norm_image_Iic
            (fun s hs ↦ (((hMn n).hasContinuousSupMoment.stronglyAdapted hs).sub
              (hM_adapt hs)).mono (ℱ.le s))
            (fun ω ↦ ((hMn n).hasContinuousSupMoment.continuousOn_path ω).sub (hM_cont ω))
        refine (((hMn n).hasContinuousSupMoment.memLp_sSup_norm.integrable one_le_two).add
          (hM_sup_mem.integrable le_rfl)).mono' hmeas.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        have hnnω : 0 ≤ sSup ((fun s : ℝ≥0 ↦ |Mn n s ω - M s ω|) '' Set.Iic T) :=
          Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
        rw [Real.norm_of_nonneg hnnω]
        refine csSup_le ((Set.nonempty_Iic (a := T)).image _) fun _ ⟨s, hs, hr⟩ ↦ ?_
        subst hr
        have hbdd1 := ((isCompact_Iic_nnreal T).image_of_continuousOn
          (continuous_norm.comp_continuousOn
            ((hMn n).hasContinuousSupMoment.continuousOn_path ω))).bddAbove
        have hbdd2 := ((isCompact_Iic_nnreal T).image_of_continuousOn
          (continuous_norm.comp_continuousOn (hM_cont ω))).bddAbove
        have ha : ‖Mn n s ω‖ ≤ sSup ((fun s : ℝ≥0 ↦ ‖Mn n s ω‖) '' Set.Iic T) :=
          le_csSup hbdd1 (Set.mem_image_of_mem _ hs)
        have hb : ‖M s ω‖ ≤ sSup ((fun s : ℝ≥0 ↦ ‖M s ω‖) '' Set.Iic T) :=
          le_csSup hbdd2 (Set.mem_image_of_mem _ hs)
        rw [Real.norm_eq_abs] at ha hb
        dsimp only [Pi.add_apply]
        linarith [abs_sub (Mn n s ω) (M s ω)]
      refine integral_mono (((hMn n).hasContinuousSupMoment.memLp_eval ht |>.integrable
          one_le_two).sub ((hM_sup.memLp_eval ht).integrable le_rfl)).abs hsup_int fun ω ↦ ?_
      have hbdd := ((isCompact_Iic_nnreal T).image_of_continuousOn
        (continuous_abs.comp_continuousOn
          (((hMn n).hasContinuousSupMoment.continuousOn_path ω).sub (hM_cont ω)))).bddAbove
      exact le_csSup hbdd (Set.mem_image_of_mem _ ht)
    have h0 : |∫ ω, M t ω ∂P| ≤ 0 := ge_of_tendsto hMn_tendsto (Eventually.of_forall hle)
    exact abs_nonpos_iff.mp h0
  exact ⟨M, hM_sup, hM_zero, hM_mean, hMn_tendsto⟩

/-- Existence of a cylindrical scalar inner stochastic integral
`M_t = ∫_0^t ⟪X_s, Φ_s dW_s⟫_H` for any continuous $L^2$-supremum adapted process `X` and
square-integrable strongly progressive Hilbert–Schmidt process `Φ`. -/
theorem exists_isCylindricalInnerIntegral
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → H} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hX : HasContinuousSupMoment ℱ P T 2 X)
    (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt)
    (hΦ_int_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
      (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsCylindricalInnerIntegral ℱ P β e T X Φ M := by
  classical
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Ψ (n : ℕ) (s : ℝ≥0) (ω : Ω) : U →L[ℝ] ℝ :=
    (innerSL ℝ (clampBall (n : ℝ) (X s ω))).comp (Φ s ω)
  have hΨ_prog (n : ℕ) : IsStronglyProgressiveOn ℱ T (Ψ n) := by
    intro t ht
    have h1 : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
        (fun p : Set.Iic t × Ω ↦ innerSL ℝ (clampBall (n : ℝ) (X p.1.val p.2))) :=
      (innerSL ℝ).continuous.comp_stronglyMeasurable
        ((continuous_clampBall (Nat.cast_nonneg n)).comp_stronglyMeasurable
          (hX.isStronglyProgressiveOn t ht))
    exact (ContinuousLinearMap.compL ℝ U H ℝ).isBoundedBilinearMap.continuous
      |>.comp_stronglyMeasurable (h1.prodMk (hΦ_prog t ht))
  have hΨ_hs (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : (Ψ n t ω).IsHilbertSchmidt :=
    (hΦ_hs t ht ω).comp_left _
  have hΨ_pt (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
      (Ψ n t ω).hilbertSchmidtNorm ^ 2 ≤ (n : ℝ) ^ 2 * (Φ t ω).hilbertSchmidtNorm ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) ?_ 2
    exact (hilbertSchmidtNorm_comp_left_le (hΦ_hs t ht ω) _).trans
      (mul_le_mul_of_nonneg_right
        ((norm_innerSL_le _).trans (norm_clampBall_le_radius (Nat.cast_nonneg n) _))
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
  have hΨ_int (n : ℕ) := integrable_setIntegral_Icc_of_isStronglyProgressiveOn (P := P) (T := T)
    le_rfl (hs_norm_sq_isStronglyProgressiveOn e (hΨ_prog n) (hΨ_hs n))
    (fun _ _ _ ↦ sq_nonneg _)
    (g := fun s ω ↦ (n : ℝ) ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
    (hΦ_int_ae.mono fun _ hω ↦ hω.const_mul ((n : ℝ) ^ 2))
    ((hΦ_int.const_mul ((n : ℝ) ^ 2)).congr
      (Eventually.of_forall fun _ ↦ (integral_const_mul _ _).symm))
    (Eventually.of_forall fun ω s hs ↦
      hΨ_pt n s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
  have hex (n : ℕ) := exists_isCylindricalHSWienerIntegral hβ e T (hΨ_prog n) (hΨ_hs n)
    (hΨ_int n).1 (hΨ_int n).2
  choose Mn hMn using hex
  have hN_ex (k : ℕ) : ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn m t ω - Mn n t ω|) '' Set.Iic T) ∂P <
        (1 / 2 : ℝ) ^ k :=
    innerIntegral_approx_cauchy hβ e T hX hΦ_hs hΦ_int_ae hΦ_int hMn k
  obtain ⟨M, hM_sup, hM_zero, hM_mean, hMn_tendsto⟩ :=
    innerIntegral_limit_from_seq hβ e T hMn hN_ex
  exact ⟨M, hX, hΦ_prog, hΦ_hs, hΦ_int_ae, hΦ_int, hM_sup, hM_zero, hM_mean,
    Mn, hMn, hMn_tendsto⟩

end InnerIntegralExistence

end ProbabilityTheory
