module

public import PaperLib.Analysis.Semigroups.PseudospectralAbscissa

import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Semigroups.Orbit.Algebra

/-!
# Wei's Quantitative Contraction Semigroup Decay Theorem

This module formalizes Wei's parameter-free quantitative decay bound for complex-linear
contraction semigroups on complex Hilbert spaces (`Wei 2021, Sci. China Math. 64(3), 507–518,
Theorem 1.3`) together with optimality of the exponential decay rate `-Ψ(A)` on `ℂ`, proved
under standard Lean axioms.

Given a complex-linear contraction `C₀`-semigroup `S` on a complex Hilbert space `H` with complex
infinitesimal generator `A` and pseudospectral abscissa `Ψ(A) = A.pseudospectralAbscissa`, Wei's
theorem establishes `‖S(t)‖ ≤ exp (-t * Ψ(A) + π / 2)` for all `t ≥ 0` via a compactly supported
Bochner–Plancherel variational inequality and a regularized Prüfer–Riccati `arctan` phase
comparison.

## Main declarations

* `norm_realOperator_le_exp_neg_mul_pseudospectralAbscissa_add_pi_div_two`
  and `norm_realOperator_le_exp_neg_mul_pseudospectralAbscissa_neg_add_pi_div_two` — Wei's
  quantitative contraction semigroup decay bound `‖S(t)‖ ≤ exp (-t * Ψ + π / 2)` in dissipative
  (`A`) and accretive (`-A`) forms.
* `norm_realOperator_apply_le_exp_neg_mul_pseudospectralAbscissa_add_pi_div_two`,
  `norm_realOperator_apply_le_exp_neg_mul_pseudospectralAbscissa_neg_add_pi_div_two`,
  `norm_le_exp_neg_mul_pseudospectralAbscissa_add_pi_div_two`, and
  `norm_le_exp_neg_mul_pseudospectralAbscissa_neg_add_pi_div_two` — pointwise orbit and native
  `ℝ≥0`-time operator-norm forms.
* `OperatorSemigroup.norm_dampedScalar_realOperator_eq` and
  `OperatorSemigroup.not_exists_exponential_decay_faster_than_pseudospectralAbscissa` — exact
  norm evaluation and decay-rate optimality on `ℂ`.

## References

* Te Li, Le Zhang, *Enhanced dissipation and Taylor dispersion by a parallel shear flow in an
  infinite cylinder with unbounded cross section*, arXiv:2510.13097 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal Topology InnerProductSpace

/-! ### Section 1: Wei's quantitative contraction semigroup decay bound -/

namespace TauCeti.Semigroups.ContractionSemigroup

section WeiDecay

private lemma indicator_Ioo_integrable {E : Type*} [NormedAddCommGroup E]
    {φ : ℝ → E} (hφ : Continuous φ) {t₁ : ℝ} :
    Integrable (Set.indicator (Set.Ioo 0 t₁) φ) :=
  (integrable_indicator_iff measurableSet_Ioo).mpr
    (hφ.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)

private lemma indicator_Ioo_memLp_two {E : Type*} [NormedAddCommGroup E]
    {φ : ℝ → E} (hφ : Continuous φ) {t₁ : ℝ} :
    MemLp (Set.indicator (Set.Ioo 0 t₁) φ) 2 volume := by
  have hmeas : AEStronglyMeasurable (Set.indicator (Set.Ioo 0 t₁) φ) volume :=
    hφ.aestronglyMeasurable.indicator measurableSet_Ioo
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have heq : (fun s : ℝ ↦ ‖Set.indicator (Set.Ioo 0 t₁) φ s‖ ^ 2) =
      Set.indicator (Set.Ioo 0 t₁) (fun s ↦ ‖φ s‖ ^ 2) := by
    ext s; by_cases hs : s ∈ Set.Ioo 0 t₁ <;> simp [hs]
  rw [heq]; exact indicator_Ioo_integrable (hφ.norm.pow 2)

private lemma integral_indicator_Ioo_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    (∫ s : ℝ, Set.indicator (Set.Ioo 0 t₁) φ s) = ∫ s in (0 : ℝ)..t₁, φ s := by
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le ht₁,
    integral_Ioc_eq_integral_Ioo]

private lemma hasDerivAt_integral_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} (hg : Continuous g) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, g r) (g s) s :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
    (hg.stronglyMeasurableAtFilter volume (𝓝 s)) hg.continuousAt

private lemma intervalIntegral_pos_of_continuous_nonneg {g : ℝ → ℝ} (hg : Continuous g)
    (hnn : ∀ s : ℝ, 0 ≤ g s) {t₁ s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo 0 t₁) (hne : g s₀ ≠ 0) :
    0 < ∫ s in (0 : ℝ)..t₁, g s := by
  have hpos : 0 < g s₀ := lt_of_le_of_ne (hnn s₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (hg.continuousAt (x := s₀)) (g s₀ / 2) (half_pos hpos)
  set a := max 0 (s₀ - δ / 2)
  set b := min t₁ (s₀ + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨hs₀.1.trans hs₀.2, by linarith [hs₀.2]⟩, ⟨by linarith [hs₀.1], by linarith⟩⟩
  have hlow : ∀ s ∈ Set.Icc a b, g s₀ / 2 ≤ g s := fun s hs ↦ by
    have hdist : dist s s₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right 0 (s₀ - δ / 2)).trans hs.1],
        by linarith [hs.2.trans (min_le_right t₁ (s₀ + δ / 2))]⟩
    have hlt := hball hdist
    rw [Real.dist_eq, abs_lt] at hlt; linarith
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 a) (hg.intervalIntegrable a b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 b) (hg.intervalIntegrable b t₁)
  have hint_0a : 0 ≤ ∫ s in (0 : ℝ)..a, g s :=
    intervalIntegral.integral_nonneg (le_max_left _ _) fun s _ ↦ hnn s
  have hint_bt₁ : 0 ≤ ∫ s in b..t₁, g s :=
    intervalIntegral.integral_nonneg (min_le_left _ _) fun s _ ↦ hnn s
  have hint_ab : (b - a) * (g s₀ / 2) ≤ ∫ s in a..b, g s := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hg.intervalIntegrable a b) hlow
  linarith [mul_pos (sub_pos.mpr hab) (half_pos hpos)]

private lemma exists_linear_ode_solution {Ψ L : ℝ} (hΨ : 0 < Ψ) (hL : 0 < L)
    {fReg : ℝ → ℝ} (hfReg_cont : Continuous fReg) (hfReg_pos : ∀ s : ℝ, 0 < fReg s) :
    ∃ (y z y' z' : ℝ → ℝ),
      Continuous y' ∧ Continuous z' ∧
      (∀ s : ℝ, HasDerivAt y (y' s) s) ∧ (∀ s : ℝ, HasDerivAt z (z' s) s) ∧
      y 0 = 0 ∧ z 0 = fReg 0 ∧
      (∀ s ∈ Set.Icc 0 L, y' s = (Ψ / fReg s) * z s ∧ z' s = -Ψ * fReg s * y s) := by
  set I := Set.Icc (0 : ℝ) L
  have hI_ne : I.Nonempty := ⟨0, Set.left_mem_Icc.mpr hL.le⟩
  obtain ⟨s_min, -, hs_min⟩ := isCompact_Icc.exists_isMinOn hI_ne hfReg_cont.continuousOn
  obtain ⟨s_max, -, hs_max⟩ := isCompact_Icc.exists_isMaxOn hI_ne hfReg_cont.continuousOn
  set m₀ : ℝ := fReg s_min
  set M₀ : ℝ := fReg s_max
  have hm₀_pos : 0 < m₀ := hfReg_pos s_min
  set clamp : ℝ → I := fun r ↦ ⟨max 0 (min L r), ⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hclamp_id : ∀ s : I, clamp (s : ℝ) = s := fun ⟨s, hs⟩ ↦
    Subtype.ext (by simp [clamp, min_eq_right hs.2, max_eq_right hs.1])
  set φ : ℝ → ℝ := fun r ↦ fReg (clamp r)
  have hφ_cont : Continuous φ := hfReg_cont.comp (continuous_subtypeVal.comp hclamp_cont)
  have hφ_bounds : ∀ r : ℝ, m₀ ≤ φ r ∧ φ r ≤ M₀ :=
      fun r ↦ ⟨hs_min (clamp r).property, hs_max (clamp r).property⟩
  set F : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun r p ↦ ((Ψ / φ r) * p.2, -Ψ * φ r * p.1)
  set C_F : ℝ := max (Ψ / m₀) (Ψ * M₀)
  have hCF_pos : 0 < C_F := lt_of_lt_of_le (div_pos hΨ hm₀_pos) (le_max_left _ _)
  have hF_lip : ∀ (r : ℝ) (p q : ℝ × ℝ), ‖F r p - F r q‖ ≤ C_F * ‖p - q‖ := fun r p q ↦ by
    have hφ_pos : 0 < φ r := lt_of_lt_of_le hm₀_pos (hφ_bounds r).1
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    simp only [F, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · rw [← mul_sub, abs_mul, abs_of_pos (div_pos hΨ hφ_pos)]
      exact mul_le_mul ((div_le_div_of_nonneg_left hΨ.le hm₀_pos (hφ_bounds r).1).trans
        (le_max_left _ _)) (le_max_right _ _) (abs_nonneg _) hCF_pos.le
    · rw [show -Ψ * φ r * p.1 - (-Ψ * φ r * q.1) = -(Ψ * φ r * (p.1 - q.1)) by ring,
        abs_neg, abs_mul, abs_of_pos (mul_pos hΨ hφ_pos)]
      exact mul_le_mul ((mul_le_mul_of_nonneg_left (hφ_bounds r).2 hΨ.le).trans (le_max_right _ _))
        (le_max_left _ _) (abs_nonneg _) hCF_pos.le
  set K : ℝ := 2 * C_F
  have hK_pos : 0 < K := by positivity
  set v₀ : ℝ × ℝ := (0, fReg 0)
  let stepFun : ContinuousMap I (ℝ × ℝ) → ℝ → (ℝ × ℝ) := fun w r ↦
    Real.exp (K * r) • F r (w (clamp r))
  have hstep_cont : ∀ w : ContinuousMap I (ℝ × ℝ), Continuous (stepFun w) := fun w ↦ by
    have hw : Continuous (fun r : ℝ ↦ w (clamp r)) := w.continuous.comp hclamp_cont
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (((continuous_const.div hφ_cont fun r ↦ (lt_of_lt_of_le hm₀_pos (hφ_bounds r).1).ne').mul
        (continuous_snd.comp hw)).prodMk ((continuous_const.mul hφ_cont).mul
          (continuous_fst.comp hw)))
  let Φ : ContinuousMap I (ℝ × ℝ) → ContinuousMap I (ℝ × ℝ) := fun w ↦
    ⟨fun s ↦ Real.exp (-K * (s : ℝ)) • (v₀ + ∫ r in (0 : ℝ)..(s : ℝ), stepFun w r),
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).smul
        (continuous_const.add ((continuous_iff_continuousAt.mpr fun t ↦
          (hasDerivAt_integral_of_continuous (hstep_cont w) t).continuousAt).comp
            continuous_subtypeVal))⟩
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_two]
    refine (ContinuousMap.dist_le (by positivity)).mpr fun s ↦ ?_
    rw [dist_eq_norm]
    change ‖Real.exp (-K * (s : ℝ)) • (v₀ + ∫ r in (0 : ℝ)..(s : ℝ), stepFun w₁ r) -
      Real.exp (-K * (s : ℝ)) • (v₀ + ∫ r in (0 : ℝ)..(s : ℝ), stepFun w₂ r)‖ ≤ 1 / 2 * dist w₁ w₂
    rw [← smul_sub, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub ((hstep_cont w₁).intervalIntegrable 0 s)
        ((hstep_cont w₂).intervalIntegrable 0 s),
      norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hint_norm : ‖∫ r in (0 : ℝ)..(s : ℝ), (stepFun w₁ r - stepFun w₂ r)‖ ≤
        ∫ r in (0 : ℝ)..(s : ℝ), Real.exp (K * r) * (C_F * dist w₁ w₂) :=
      intervalIntegral.norm_integral_le_of_norm_le s.property.1 (.of_forall fun r _ ↦ by
        dsimp only [stepFun]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_left ((hF_lip r _ _).trans (mul_le_mul_of_nonneg_left
          (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist (clamp r))
          hCF_pos.le)) (Real.exp_nonneg _))
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).intervalIntegrable 0 s)
    have hexp_int : ∫ r in (0 : ℝ)..(s : ℝ), Real.exp (K * r) * (C_F * dist w₁ w₂) ≤
        Real.exp (K * (s : ℝ)) * (1 / 2 * dist w₁ w₂) := by
      have hderiv_exp : ∀ r ∈ Set.uIcc (0 : ℝ) (s : ℝ),
          HasDerivAt (fun t : ℝ ↦ Real.exp (K * t) / K) (Real.exp (K * r)) r := fun r _ ↦ by
        simpa [mul_one, mul_div_cancel_right₀ _ hK_pos.ne'] using
          ((hasDerivAt_id r).const_mul K).exp.div_const K
      have hexp_intble : IntervalIntegrable (fun r : ℝ ↦ Real.exp (K * r)) volume 0 s :=
        (by fun_prop : Continuous _).intervalIntegrable 0 s
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_exp hexp_intble,
        mul_zero, Real.exp_zero]
      have hsub_le : Real.exp (K * (s : ℝ)) / K - 1 / K ≤ Real.exp (K * (s : ℝ)) / K := by
        linarith [show 0 ≤ 1 / K by positivity]
      calc (Real.exp (K * (s : ℝ)) / K - 1 / K) * (C_F * dist w₁ w₂)
          ≤ (Real.exp (K * (s : ℝ)) / K) * (C_F * dist w₁ w₂) :=
            mul_le_mul_of_nonneg_right hsub_le (mul_nonneg hCF_pos.le dist_nonneg)
        _ = Real.exp (K * (s : ℝ)) * (1 / 2 * dist w₁ w₂) := by
            dsimp only [K]; field_simp [hCF_pos.ne']
    calc Real.exp (-K * (s : ℝ)) * ‖∫ r in (0 : ℝ)..(s : ℝ), (stepFun w₁ r - stepFun w₂ r)‖
        ≤ Real.exp (-K * (s : ℝ)) * (Real.exp (K * (s : ℝ)) * (1 / 2 * dist w₁ w₂)) :=
          mul_le_mul_of_nonneg_left (hint_norm.trans hexp_int) (Real.exp_nonneg _)
      _ = 1 / 2 * dist w₁ w₂ := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  obtain ⟨w, hw, -, -⟩ := hcontract.exists_fixedPoint 0 (edist_ne_top _ _)
  let V' : ℝ → ℝ × ℝ := stepFun w
  have hV'_cont : Continuous V' := hstep_cont w
  let V : ℝ → ℝ × ℝ := fun s ↦ v₀ + ∫ r in (0 : ℝ)..s, V' r
  have hV_deriv : ∀ s : ℝ, HasDerivAt V (V' s) s := fun s ↦ by
    simpa only [zero_add] using (hasDerivAt_const s v₀).fun_add
      (hasDerivAt_integral_of_continuous hV'_cont s)
  have hV'_I : ∀ s ∈ I, V' s = F s (V s) := fun s hs ↦ by
    have hfix : Real.exp (-K * s) • V s = w ⟨s, hs⟩ := congrArg (fun f ↦ f ⟨s, hs⟩) hw
    have hVs : V s = Real.exp (K * s) • w ⟨s, hs⟩ := by
      rw [← hfix, smul_smul, ← Real.exp_add, ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero,
        one_smul]
    dsimp only [V', stepFun, F]
    rw [hclamp_id ⟨s, hs⟩, hVs]; ext <;> simp <;> ring
  refine ⟨fun s ↦ (V s).1, fun s ↦ (V s).2, fun s ↦ (V' s).1, fun s ↦ (V' s).2,
    continuous_fst.comp hV'_cont, continuous_snd.comp hV'_cont,
    fun s ↦ (hV_deriv s).fst, fun s ↦ (hV_deriv s).snd,
    by simp [V, v₀], by simp [V, v₀], fun s hs ↦ ?_⟩
  have hFs : φ s = fReg s := by dsimp only [φ]; rw [hclamp_id ⟨s, hs⟩]
  dsimp only
  rw [hV'_I s hs]; dsimp only [F]; rw [hFs]; exact ⟨rfl, rfl⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma bochnerPlancherel_variational_le (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hΨ : 0 < (S.toStronglyContinuousSemigroup.complexGenerator hS).pseudospectralAbscissa)
    {u u' : ℝ → H} (hu_cont : Continuous u) (hu_deriv : ∀ s : ℝ, HasDerivAt u (u' s) s)
    (hu_nonneg : ∀ s : ℝ, 0 ≤ s →
      ∃ hm : u s ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
        S.toStronglyContinuousSemigroup.complexGenerator hS ⟨u s, hm⟩ = u' s)
    {t₁ : ℝ} (ht₁ : 0 < t₁) {y y' : ℝ → ℝ} (hy_cont : Continuous y) (hy'_cont : Continuous y')
    (hy_deriv : ∀ s : ℝ, HasDerivAt y (y' s) s) (hy0 : y 0 = 0) (hyt₁ : y t₁ = 0) :
    (S.toStronglyContinuousSemigroup.complexGenerator hS).pseudospectralAbscissa ^ 2 *
        ∫ s in (0 : ℝ)..t₁, y s ^ 2 * ‖u s‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..t₁, y' s ^ 2 * ‖u s‖ ^ 2 := by
  set A := S.toStronglyContinuousSemigroup.complexGenerator hS
  set Ψ := A.pseudospectralAbscissa
  let g : ℝ → H := Set.indicator (Set.Ioo 0 t₁) (fun s ↦ (y s : ℂ) • u s)
  let h : ℝ → H := Set.indicator (Set.Ioo 0 t₁) (fun s ↦ (y' s : ℂ) • u s)
  have hgu_cont : Continuous (fun s : ℝ ↦ (y s : ℂ) • u s) :=
    (Complex.continuous_ofReal.comp hy_cont).smul hu_cont
  have hhu_cont : Continuous (fun s : ℝ ↦ (y' s : ℂ) • u s) :=
    (Complex.continuous_ofReal.comp hy'_cont).smul hu_cont
  have hg_int : Integrable g := indicator_Ioo_integrable hgu_cont
  have hg₂ : MemLp g 2 volume := indicator_Ioo_memLp_two hgu_cont
  have hh_int : Integrable h := indicator_Ioo_integrable hhu_cont
  have hh₂ : MemLp h 2 volume := indicator_Ioo_memLp_two hhu_cont
  have hpoint : ∀ ω : ℝ,
      bochnerFourier g ω = A.resolvent ((ω : ℂ) * Complex.I) (bochnerFourier h ω) := by
    intro ω
    set lam : ℂ := (ω : ℂ) * Complex.I
    set R : H →L[ℂ] H := A.resolvent lam
    have hlam := A.mem_resolventSet_imag_of_pseudospectralAbscissa_pos hΨ ω
    let e : ℝ → ℂ := fun s ↦ Complex.exp (-((s : ℂ) * lam))
    have he_deriv : ∀ s : ℝ, HasDerivAt e (e s * (-lam)) s := fun s ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * lam) lam s :=
        ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const lam).congr_deriv (by simp)
      exact h1.fun_neg.cexp
    let α : ℝ → ℂ := fun s ↦ e s * (y s : ℂ)
    let α' : ℝ → ℂ := fun s ↦ e s * (-lam) * (y s : ℂ) + e s * (y' s : ℂ)
    have hα_deriv : ∀ s : ℝ, HasDerivAt α (α' s) s := fun s ↦
      (he_deriv s).mul (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hy_deriv s))
    let Φ : ℝ → H := fun s ↦ R (α s • u s)
    let Φ' : ℝ → H := fun s ↦ R (α s • u' s + α' s • u s)
    have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (Φ' s) s := fun s ↦
      (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s ((hα_deriv s).smul (hu_deriv s))
    have hΦ'_eq : ∀ s ∈ Set.uIcc 0 t₁,
        Φ' s = R (e s • ((y' s : ℂ) • u s)) - e s • ((y s : ℂ) • u s) := fun s hs ↦ by
      rw [Set.uIcc_of_le ht₁.le] at hs
      obtain ⟨hm, hAu⟩ := hu_nonneg s hs.1
      have hsmul_mem : (y s : ℂ) • u s ∈ A.domain := A.domain.smul_mem (y s : ℂ) hm
      have hAsmul : A ⟨(y s : ℂ) • u s, hsmul_mem⟩ = (y s : ℂ) • u' s := by
        change A ((y s : ℂ) • ⟨u s, hm⟩) = _; rw [A.map_smul, hAu]
      have halg : α s • u' s + α' s • u s =
          e s • ((y' s : ℂ) • u s) - e s • (lam • ((y s : ℂ) • u s) - (y s : ℂ) • u' s) := by
        dsimp only [α, α']; rw [add_smul, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
        module
      dsimp only [Φ']
      rw [halg, map_sub, R.map_smul (e s) ((y' s : ℂ) • u s), R.map_smul (e s) _]
      dsimp only [R]
      rw [← hAsmul, LinearPMap.resolvent_smul_sub_apply hlam ⟨(y s : ℂ) • u s, hsmul_mem⟩]
    have he_cont : Continuous e := by fun_prop
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ R (e s • ((y' s : ℂ) • u s))) volume 0 t₁ :=
      (R.continuous.comp (he_cont.smul hhu_cont)).intervalIntegrable 0 t₁
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ e s • ((y s : ℂ) • u s)) volume 0 t₁ :=
      (he_cont.smul hgu_cont).intervalIntegrable 0 t₁
    have hftc : ∫ s in (0 : ℝ)..t₁,
        (R (e s • ((y' s : ℂ) • u s)) - e s • ((y s : ℂ) • u s)) = Φ t₁ - Φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hΦ'_eq s hs ▸ hΦ_deriv s) (hint1.sub hint2)
    rw [show Φ t₁ - Φ 0 = 0 by simp [Φ, α, hy0, hyt₁],
      intervalIntegral.integral_sub hint1 hint2, sub_eq_zero] at hftc
    have hexp_eq : ∀ s : ℝ, Complex.exp (-(⟪s, ω⟫_ℝ : ℂ) * Complex.I) = e s := fun s ↦ by
      simp only [e, lam, RCLike.inner_apply, conj_trivial]; congr 1; push_cast; ring
    have hg_int_eq : (∫ s : ℝ, Complex.exp (-(⟪s, ω⟫_ℝ : ℂ) * Complex.I) • g s) =
        ∫ s in (0 : ℝ)..t₁, e s • ((y s : ℂ) • u s) := by
      have hfn : (fun s : ℝ ↦ Complex.exp (-(⟪s, ω⟫_ℝ : ℂ) * Complex.I) • g s) =
          Set.indicator (Set.Ioo 0 t₁) (fun s ↦ e s • ((y s : ℂ) • u s)) := by
        ext s
        by_cases hs : s ∈ Set.Ioo 0 t₁
        · simp only [g, Set.indicator_of_mem hs, hexp_eq s]
        · simp [g, Set.indicator_of_notMem hs]
      rw [hfn, integral_indicator_Ioo_eq _ ht₁.le]
    have hh_int_eq : (∫ s : ℝ, Complex.exp (-(⟪s, ω⟫_ℝ : ℂ) * Complex.I) • h s) =
        ∫ s in (0 : ℝ)..t₁, e s • ((y' s : ℂ) • u s) := by
      have hfn : (fun s : ℝ ↦ Complex.exp (-(⟪s, ω⟫_ℝ : ℂ) * Complex.I) • h s) =
          Set.indicator (Set.Ioo 0 t₁) (fun s ↦ e s • ((y' s : ℂ) • u s)) := by
        ext s
        by_cases hs : s ∈ Set.Ioo 0 t₁
        · simp only [h, Set.indicator_of_mem hs, hexp_eq s]
        · simp [h, Set.indicator_of_notMem hs]
      rw [hfn, integral_indicator_Ioo_eq _ ht₁.le]
    have hR_comm : R (∫ s in (0 : ℝ)..t₁, e s • ((y' s : ℂ) • u s)) =
        ∫ s in (0 : ℝ)..t₁, R (e s • ((y' s : ℂ) • u s)) := by
      rw [intervalIntegral.integral_of_le ht₁.le, intervalIntegral.integral_of_le ht₁.le]
      exact ((R.restrictScalars ℝ).integral_comp_comm
        ((he_cont.smul hhu_cont).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self)).symm
    have hR_real : ∀ (c : ℝ) (v : H), R (c • v) = c • R v := fun c v ↦
      (R.restrictScalars ℝ).map_smul c v
    rw [bochnerFourier_def, bochnerFourier_def, hg_int_eq, hh_int_eq,
      hR_real, hR_comm, hftc]
  have hnorm_le : ∀ ω : ℝ, ‖bochnerFourier g ω‖ ^ 2 ≤ (Ψ⁻¹) ^ 2 * ‖bochnerFourier h ω‖ ^ 2 :=
    fun ω ↦ by
      rw [hpoint ω, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (((A.resolvent _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (A.norm_resolvent_imag_le_inv_pseudospectralAbscissa hΨ ω)
          (norm_nonneg _))) 2
  have hint_planch : ∫ s : ℝ, ‖g s‖ ^ 2 ≤ (Ψ⁻¹) ^ 2 * ∫ s : ℝ, ‖h s‖ ^ 2 := by
    rw [← hg_int.integral_norm_sq_bochnerFourier_eq hg₂,
      ← hh_int.integral_norm_sq_bochnerFourier_eq hh₂, ← integral_const_mul]
    exact integral_mono (hg_int.memLp_bochnerFourier_two hg₂).norm.integrable_sq
      ((hh_int.memLp_bochnerFourier_two hh₂).norm.integrable_sq.const_mul _) hnorm_le
  have hg_sq : ∫ s : ℝ, ‖g s‖ ^ 2 = ∫ s in (0 : ℝ)..t₁, y s ^ 2 * ‖u s‖ ^ 2 := by
    have heq : (fun s : ℝ ↦ ‖g s‖ ^ 2) =
        Set.indicator (Set.Ioo 0 t₁) (fun s ↦ y s ^ 2 * ‖u s‖ ^ 2) := by
      ext s; by_cases hs : s ∈ Set.Ioo 0 t₁ <;> simp [g, hs, norm_smul, mul_pow]
    rw [heq, integral_indicator_Ioo_eq _ ht₁.le]
  have hh_sq : ∫ s : ℝ, ‖h s‖ ^ 2 = ∫ s in (0 : ℝ)..t₁, y' s ^ 2 * ‖u s‖ ^ 2 := by
    have heq : (fun s : ℝ ↦ ‖h s‖ ^ 2) =
        Set.indicator (Set.Ioo 0 t₁) (fun s ↦ y' s ^ 2 * ‖u s‖ ^ 2) := by
      ext s; by_cases hs : s ∈ Set.Ioo 0 t₁ <;> simp [h, hs, norm_smul, mul_pow]
    rw [heq, integral_indicator_Ioo_eq _ ht₁.le]
  rw [hg_sq, hh_sq] at hint_planch
  calc Ψ ^ 2 * ∫ s in (0 : ℝ)..t₁, y s ^ 2 * ‖u s‖ ^ 2
      ≤ Ψ ^ 2 * ((Ψ⁻¹) ^ 2 * ∫ s in (0 : ℝ)..t₁, y' s ^ 2 * ‖u s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hint_planch (sq_nonneg Ψ)
    _ = ∫ s in (0 : ℝ)..t₁, y' s ^ 2 * ‖u s‖ ^ 2 := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hΨ.ne', one_pow, one_mul]

private lemma regularized_variational_pos {Ψ ε t₁ : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf_cont : Continuous f) {y y' : ℝ → ℝ} (hy_cont : Continuous y) (hy'_cont : Continuous y')
    (hy_deriv : ∀ s : ℝ, HasDerivAt y (y' s) s) (hy0 : y 0 = 0) (hyt₁ : y t₁ = 0)
    (hvar : Ψ ^ 2 * ∫ s in (0 : ℝ)..t₁, y s ^ 2 * f s ≤ ∫ s in (0 : ℝ)..t₁, y' s ^ 2 * f s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo 0 t₁) (hne : y s₀ ≠ 0) :
    0 < ∫ s in (0 : ℝ)..t₁,
      (y' s ^ 2 - Ψ ^ 2 * y s ^ 2) * (f s + ε * Real.exp (-2 * Ψ * s)) := by
  let η : ℝ → ℝ := fun s ↦ Real.exp (-Ψ * s) * y s
  let η' : ℝ → ℝ := fun s ↦ Real.exp (-Ψ * s) * (y' s - Ψ * y s)
  have hη_deriv : ∀ s : ℝ, HasDerivAt η (η' s) s := fun s ↦
    (((hasDerivAt_id' s).const_mul (-Ψ)).exp.mul (hy_deriv s)).congr_deriv
      (by dsimp only [η']; ring)
  have hη'_cont : Continuous η' := by fun_prop
  have hη'_ne : ∃ s₁ ∈ Set.Ioo 0 t₁, η' s₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have hftc : η s₀ - η 0 = ∫ r in (0 : ℝ)..s₀, η' r :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hη_deriv r)
        (hη'_cont.intervalIntegrable 0 s₀)).symm
    have hint_zero : ∫ r in (0 : ℝ)..s₀, η' r = 0 := by
      rw [intervalIntegral.integral_of_le hs₀.1.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ hall r ⟨hr.1, hr.2.trans hs₀.2⟩
    rw [hint_zero, show η 0 = 0 by simp [η, hy0], sub_zero] at hftc
    exact hne ((mul_eq_zero.mp hftc).resolve_left (Real.exp_ne_zero _))
  obtain ⟨s₁, hs₁, hη's₁⟩ := hη'_ne
  have hsq_pos : 0 < ∫ s in (0 : ℝ)..t₁, η' s ^ 2 :=
    intervalIntegral_pos_of_continuous_nonneg (hη'_cont.pow 2) (fun _ ↦ sq_nonneg _) hs₁
      (pow_ne_zero 2 hη's₁)
  let B : ℝ → ℝ := fun s ↦ Ψ * Real.exp (-2 * Ψ * s) * y s ^ 2
  let B' : ℝ → ℝ := fun s ↦
    Ψ * (-2 * Ψ * Real.exp (-2 * Ψ * s)) * y s ^ 2 + Ψ * Real.exp (-2 * Ψ * s) * (2 * y s * y' s)
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (B' s) s := fun s ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * Ψ * r))
        (-2 * Ψ * Real.exp (-2 * Ψ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-2 * Ψ)).exp
    have hysq : HasDerivAt (fun r : ℝ ↦ y r ^ 2) (2 * y s * y' s) s := by
      simpa [pow_one] using (hy_deriv s).fun_pow 2
    exact (hexp.const_mul Ψ).mul hysq
  have hB'_cont : Continuous B' := by fun_prop
  have hB_int : ∫ s in (0 : ℝ)..t₁, B' s = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hB_deriv s)
      (hB'_cont.intervalIntegrable 0 t₁)]
    simp [B, hy0, hyt₁]
  have halg_exp : ∀ s : ℝ,
      (y' s ^ 2 - Ψ ^ 2 * y s ^ 2) * Real.exp (-2 * Ψ * s) = η' s ^ 2 + B' s := fun s ↦ by
    have hexp2 : Real.exp (-Ψ * s) ^ 2 = Real.exp (-2 * Ψ * s) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    dsimp only [η', B']; rw [mul_pow, hexp2]; ring
  have hexp_int : ∫ s in (0 : ℝ)..t₁,
      (y' s ^ 2 - Ψ ^ 2 * y s ^ 2) * Real.exp (-2 * Ψ * s) = ∫ s in (0 : ℝ)..t₁, η' s ^ 2 := by
    simp_rw [halg_exp]
    rw [intervalIntegral.integral_add (μ := volume)
      ((by fun_prop : Continuous fun s ↦ η' s ^ 2).intervalIntegrable 0 t₁)
      (hB'_cont.intervalIntegrable 0 t₁), hB_int, add_zero]
  have hsplit : ∀ s : ℝ,
      (y' s ^ 2 - Ψ ^ 2 * y s ^ 2) * (f s + ε * Real.exp (-2 * Ψ * s)) =
        (y' s ^ 2 * f s - Ψ ^ 2 * (y s ^ 2 * f s)) +
          ε * ((y' s ^ 2 - Ψ ^ 2 * y s ^ 2) * Real.exp (-2 * Ψ * s)) := fun _ ↦ by ring
  have hint_f1 : IntervalIntegrable (fun s : ℝ ↦ y' s ^ 2 * f s) volume 0 t₁ :=
    ((hy'_cont.pow 2).mul hf_cont).intervalIntegrable 0 t₁
  have hint_f2 : IntervalIntegrable (fun s : ℝ ↦ y s ^ 2 * f s) volume 0 t₁ :=
    ((hy_cont.pow 2).mul hf_cont).intervalIntegrable 0 t₁
  have hint_e : IntervalIntegrable
      (fun s : ℝ ↦ (y' s ^ 2 - Ψ ^ 2 * y s ^ 2) * Real.exp (-2 * Ψ * s)) volume 0 t₁ :=
    (by fun_prop : Continuous _).intervalIntegrable 0 t₁
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add (μ := volume) (hint_f1.sub (hint_f2.const_mul _))
      (hint_e.const_mul ε),
    intervalIntegral.integral_sub (μ := volume) hint_f1 (hint_f2.const_mul _),
    intervalIntegral.integral_const_mul (Ψ ^ 2), intervalIntegral.integral_const_mul ε, hexp_int]
  linarith [mul_pos hε hsq_pos]

private lemma ode_first_component_pos {Ψ L ε : ℝ} (hΨ : 0 < Ψ) (hL : 0 < L) (hε : 0 < ε)
    {f fReg : ℝ → ℝ} (hf_cont : Continuous f) (hfReg_cont : Continuous fReg)
    (hfReg_eq : ∀ s : ℝ, fReg s = f s + ε * Real.exp (-2 * Ψ * s))
    (hfReg_pos : ∀ s : ℝ, 0 < fReg s)
    {y z y' z' : ℝ → ℝ} (hy_cont : Continuous y) (hy'_cont : Continuous y')
    (hy_deriv : ∀ s : ℝ, HasDerivAt y (y' s) s)
    (hz_deriv : ∀ s : ℝ, HasDerivAt z (z' s) s) (hy0 : y 0 = 0) (hz0 : z 0 = fReg 0)
    (hode : ∀ s ∈ Set.Icc 0 L, y' s = (Ψ / fReg s) * z s ∧ z' s = -Ψ * fReg s * y s)
    (hvar : ∀ (t₁ : ℝ), 0 < t₁ → ∀ (w w' : ℝ → ℝ),
      Continuous w → Continuous w' → (∀ s : ℝ, HasDerivAt w (w' s) s) →
      w 0 = 0 → w t₁ = 0 →
      Ψ ^ 2 * ∫ s in (0 : ℝ)..t₁, w s ^ 2 * f s ≤ ∫ s in (0 : ℝ)..t₁, w' s ^ 2 * f s) :
    ∀ s ∈ Set.Ioc 0 L, 0 < y s := by
  have hy'0 : y' 0 = Ψ := by
    rw [(hode 0 ⟨le_rfl, hL.le⟩).1, hz0, div_mul_cancel₀ _ (hfReg_pos 0).ne']
  have hslope : Tendsto (slope y 0) (𝓝[>] 0) (𝓝 Ψ) := by
    have hd := hy_deriv 0; rw [hy'0, hasDerivAt_iff_tendsto_slope] at hd
    exact hd.mono_left (nhdsGT_le_nhdsNE 0)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope (Ψ / 2) (half_pos hΨ)
  have hy_pos_small : ∀ s ∈ Set.Ioo 0 δ₁, 0 < y s := fun s hs ↦ by
    have hsl := hball hs.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2)
    rw [slope_def_field, hy0, sub_zero, sub_zero, Real.dist_eq, abs_lt] at hsl
    exact (div_pos_iff_of_pos_right hs.1).mp (by linarith)
  by_contra hnot_all; push Not at hnot_all
  obtain ⟨s_bad, hs_bad_mem, hs_bad_le⟩ := hnot_all
  set a₀ : ℝ := min (δ₁ / 2) L
  have ha₀_pos : 0 < a₀ := lt_min (half_pos hδ₁) hL
  have hs_bad_ge : a₀ ≤ s_bad := by
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge hs_bad_le (hy_pos_small s_bad
      ⟨hs_bad_mem.1, (lt_of_lt_of_le hlt (min_le_left _ _)).trans (half_lt_self hδ₁)⟩)
  let Z : Set ℝ := Set.Icc a₀ L ∩ {s | y s ≤ 0}
  have hZ_comp : IsCompact Z := isCompact_Icc.inter_right (isClosed_le hy_cont continuous_const)
  have hZ_ne : Z.Nonempty := ⟨s_bad, ⟨hs_bad_ge, hs_bad_mem.2⟩, hs_bad_le⟩
  set t₁ : ℝ := sInf Z
  obtain ⟨⟨ht₁_ge, ht₁_le_L⟩, hyt₁_le⟩ := hZ_comp.sInf_mem hZ_ne
  have ht₁_pos : 0 < t₁ := ha₀_pos.trans_le ht₁_ge
  have hy_pos_before : ∀ s ∈ Set.Ioo 0 t₁, 0 < y s := fun s hs ↦ by
    by_contra hle; push Not at hle
    rcases lt_or_ge s a₀ with hsa₀ | hsa₀
    · exact not_lt_of_ge hle (hy_pos_small s
        ⟨hs.1, (lt_of_lt_of_le hsa₀ (min_le_left _ _)).trans (half_lt_self hδ₁)⟩)
    · exact hs.2.not_ge (csInf_le hZ_comp.bddBelow ⟨⟨hsa₀, hs.2.le.trans ht₁_le_L⟩, hle⟩)
  have hyt₁_ge : 0 ≤ y t₁ := by
    refine ge_of_tendsto
      (hy_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio t₁))) ?_
    filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs using (hy_pos_before s hs).le
  have hyt₁ : y t₁ = 0 := le_antisymm hyt₁_le hyt₁_ge
  have hs_mid : t₁ / 2 ∈ Set.Ioo 0 t₁ := ⟨half_pos ht₁_pos, half_lt_self ht₁_pos⟩
  have hstrict := regularized_variational_pos hε hf_cont hy_cont hy'_cont hy_deriv
    hy0 hyt₁ (hvar t₁ ht₁_pos y y' hy_cont hy'_cont hy_deriv hy0 hyt₁) hs_mid
    (hy_pos_before _ hs_mid).ne'
  simp_rw [← hfReg_eq] at hstrict
  have hprod_deriv : ∀ s ∈ Set.uIcc 0 t₁,
      HasDerivAt (fun r : ℝ ↦ y r * z r) (Ψ⁻¹ * ((y' s ^ 2 - Ψ ^ 2 * y s ^ 2) * fReg s)) s :=
    fun s hs ↦ by
      rw [Set.uIcc_of_le ht₁_pos.le] at hs
      obtain ⟨hy's, hz's⟩ := hode s ⟨hs.1, hs.2.trans ht₁_le_L⟩
      have hzs : z s = (fReg s / Ψ) * y' s := by rw [hy's]; field_simp [hΨ.ne', (hfReg_pos s).ne']
      exact ((hy_deriv s).mul (hz_deriv s)).congr_deriv
        (by rw [hz's, hzs]; field_simp [hΨ.ne']; ring)
  have hprod_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv
    ((by fun_prop : Continuous _).intervalIntegrable 0 t₁ (μ := volume))
  simp only [hy0, hyt₁, zero_mul, sub_zero, intervalIntegral.integral_const_mul] at hprod_int
  linarith [mul_pos (inv_pos.mpr hΨ) hstrict]

private lemma ode_second_component_pos {Ψ T : ℝ} (hΨ : 0 < Ψ)
    {fReg fReg' : ℝ → ℝ} (hfReg_cont : Continuous fReg) (hfReg'_cont : Continuous fReg')
    (hfReg_pos : ∀ s : ℝ, 0 < fReg s) (hfReg_deriv : ∀ s : ℝ, HasDerivAt fReg (fReg' s) s)
    (hfReg'_nonpos : ∀ s : ℝ, 0 ≤ s → fReg' s ≤ 0)
    {y z y' z' : ℝ → ℝ} (hy_cont : Continuous y) (hz_cont : Continuous z) (hz'_cont : Continuous z')
    (hy_deriv : ∀ s : ℝ, HasDerivAt y (y' s) s) (hz_deriv : ∀ s : ℝ, HasDerivAt z (z' s) s)
    (hz0 : z 0 = fReg 0)
    (hode : ∀ s ∈ Set.Icc 0 (T + Real.pi / Ψ),
      y' s = (Ψ / fReg s) * z s ∧ z' s = -Ψ * fReg s * y s)
    (hy_pos : ∀ s ∈ Set.Ioc 0 (T + Real.pi / Ψ), 0 < y s) :
    ∀ s ∈ Set.Icc 0 T, 0 < z s := by
  set L : ℝ := T + Real.pi / Ψ
  by_contra hnot_all; push Not at hnot_all
  obtain ⟨s_bad, hs_bad_mem, hs_bad_le⟩ := hnot_all
  have hz0_pos : 0 < z 0 := hz0 ▸ hfReg_pos 0
  obtain ⟨s₀, hs₀_mem, hzs₀⟩ := intermediate_value_Icc' hs_bad_mem.1 hz_cont.continuousOn
    ⟨hs_bad_le, hz0_pos.le⟩
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 fun h ↦ by rw [← h] at hzs₀; linarith
  set s₁ : ℝ := s₀ + Real.pi / (2 * Ψ)
  have hs₀_lt_s₁ : s₀ < s₁ := lt_add_of_pos_right s₀ (div_pos Real.pi_pos (by positivity))
  have hs₁_le_L : s₁ ≤ L := by
    have hhalf : Real.pi / (2 * Ψ) ≤ Real.pi / Ψ :=
      div_le_div_of_nonneg_left Real.pi_pos.le hΨ (by linarith)
    dsimp only [s₁, L]; linarith [hs₀_mem.2.trans hs_bad_mem.2]
  have hz_nonpos : ∀ s ∈ Set.Icc s₀ s₁, z s ≤ 0 := fun s hs ↦ by
    have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hz_deriv r)
      (hz'_cont.intervalIntegrable s₀ s (μ := volume))).symm
    have hint_le : ∫ r in s₀..s, z' r ≤ 0 := by
      have hm := intervalIntegral.integral_mono_on hs.1
        (hz'_cont.intervalIntegrable s₀ s (μ := volume))
        (intervalIntegrable_const (c := (0 : ℝ)) (μ := volume)) fun r hr ↦ by
          have hr_Ioc : r ∈ Set.Ioc 0 L := ⟨hs₀_pos.trans_le hr.1, hr.2.trans (hs.2.trans hs₁_le_L)⟩
          rw [(hode r ⟨hr_Ioc.1.le, hr_Ioc.2⟩).2]
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hfReg_pos r).le) (hy_pos r hr_Ioc).le
      simpa using hm
    linarith
  let q : ℝ → ℝ := fun s ↦ -z s / (fReg s * y s)
  let φ_ang : ℝ → ℝ := fun s ↦ Real.arctan (q s)
  let φ_ang' : ℝ → ℝ := fun s ↦ Ψ + (fReg' s * y s * z s) / ((fReg s * y s) ^ 2 + z s ^ 2)
  have hφ_deriv : ∀ s ∈ Set.uIcc s₀ s₁, HasDerivAt φ_ang (φ_ang' s) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hs₀_lt_s₁.le] at hs
    have hs_Ioc : s ∈ Set.Ioc 0 L := ⟨hs₀_pos.trans_le hs.1, hs.2.trans hs₁_le_L⟩
    have hden_ne : fReg s * y s ≠ 0 := (mul_pos (hfReg_pos s) (hy_pos s hs_Ioc)).ne'
    have hsum_pos : 0 < (fReg s * y s) ^ 2 + z s ^ 2 :=
      add_pos_of_pos_of_nonneg
        (sq_pos_of_pos (mul_pos (hfReg_pos s) (hy_pos s hs_Ioc))) (sq_nonneg _)
    have hsum2 : fReg s ^ 2 * y s ^ 2 + z s ^ 2 ≠ 0 := by
      rw [← mul_pow]; exact hsum_pos.ne'
    obtain ⟨hy's, hz's⟩ := hode s ⟨hs_Ioc.1.le, hs_Ioc.2⟩
    have hq_deriv := (hz_deriv s).fun_neg.div ((hfReg_deriv s).mul (hy_deriv s)) hden_ne
    refine ((Real.hasDerivAt_arctan (q s)).comp s hq_deriv).congr_deriv ?_
    have hfy' : fReg s * y' s = Ψ * z s := by rw [hy's]; field_simp [(hfReg_pos s).ne']
    simp only [q, φ_ang', Pi.mul_apply]
    rw [hz's, hfy']
    field_simp [(hfReg_pos s).ne', (hy_pos s hs_Ioc).ne', hsum_pos.ne', hsum2]
    ring
  have hφ'_cont : ContinuousOn φ_ang' (Set.uIcc s₀ s₁) := by
    rw [Set.uIcc_of_le hs₀_lt_s₁.le]
    refine continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_)
    have hs_Ioc : s ∈ Set.Ioc 0 L := ⟨hs₀_pos.trans_le hs.1, hs.2.trans hs₁_le_L⟩
    exact (add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (mul_pos (hfReg_pos s) (hy_pos s hs_Ioc))) (sq_nonneg _)).ne'
  have hφ_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv
    (hφ'_cont.intervalIntegrable (μ := volume))
  have hφ_low : Real.pi / 2 ≤ ∫ s in s₀..s₁, φ_ang' s := by
    have hconst : ∫ _s in s₀..s₁, Ψ = Real.pi / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [s₁]; field_simp [hΨ.ne']; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hs₀_lt_s₁.le intervalIntegrable_const
      hφ'_cont.intervalIntegrable fun s hs ↦ ?_
    have hs_Ioc : s ∈ Set.Ioc 0 L := ⟨hs₀_pos.trans_le hs.1, hs.2.trans hs₁_le_L⟩
    have hnum_nonneg : 0 ≤ fReg' s * y s * z s := mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (hfReg'_nonpos s hs_Ioc.1.le) (hy_pos s hs_Ioc).le)
      (hz_nonpos s hs)
    have hden_pos : 0 < (fReg s * y s) ^ 2 + z s ^ 2 :=
      add_pos_of_pos_of_nonneg
        (sq_pos_of_pos (mul_pos (hfReg_pos s) (hy_pos s hs_Ioc))) (sq_nonneg _)
    dsimp only [φ_ang']; linarith [div_nonneg hnum_nonneg hden_pos.le]
  have hφs₀ : φ_ang s₀ = 0 := by simp [φ_ang, q, hzs₀]
  linarith [Real.arctan_lt_pi_div_two (q s₁)]

private lemma prufer_riccati_bound {Ψ T ε : ℝ} (hΨ : 0 < Ψ) (hT : 0 < T) (hε : 0 < ε)
    {f f' : ℝ → ℝ} (hf_cont : Continuous f) (hf'_cont : Continuous f')
    (hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s) (hf_nonneg : ∀ s : ℝ, 0 ≤ f s)
    (hf'_nonpos : ∀ s : ℝ, 0 ≤ s → f' s ≤ 0)
    (hvar : ∀ (t₁ : ℝ), 0 < t₁ → ∀ (y y' : ℝ → ℝ),
      Continuous y → Continuous y' → (∀ s : ℝ, HasDerivAt y (y' s) s) →
      y 0 = 0 → y t₁ = 0 →
      Ψ ^ 2 * ∫ s in (0 : ℝ)..t₁, y s ^ 2 * f s ≤ ∫ s in (0 : ℝ)..t₁, y' s ^ 2 * f s) :
    f T + ε * Real.exp (-2 * Ψ * T) ≤ Real.exp (-2 * T * Ψ + Real.pi) * (f 0 + ε) := by
  let fReg : ℝ → ℝ := fun s ↦ f s + ε * Real.exp (-2 * Ψ * s)
  let fReg' : ℝ → ℝ := fun s ↦ f' s + ε * (-2 * Ψ * Real.exp (-2 * Ψ * s))
  have hfReg_cont : Continuous fReg := by fun_prop
  have hfReg'_cont : Continuous fReg' := by fun_prop
  have hfReg_pos : ∀ s : ℝ, 0 < fReg s := fun s ↦
    add_pos_of_nonneg_of_pos (hf_nonneg s) (mul_pos hε (Real.exp_pos _))
  have hfReg_deriv : ∀ s : ℝ, HasDerivAt fReg (fReg' s) s := fun s ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * Ψ * r))
        (-2 * Ψ * Real.exp (-2 * Ψ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-2 * Ψ)).exp
    exact (hf_deriv s).fun_add (hexp.const_mul ε)
  have hfReg'_nonpos : ∀ s : ℝ, 0 ≤ s → fReg' s ≤ 0 := fun s hs ↦ by
    have h2 : ε * (-2 * Ψ * Real.exp (-2 * Ψ * s)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _))
    linarith [hf'_nonpos s hs]
  set L : ℝ := T + Real.pi / Ψ
  have hL : 0 < L := add_pos hT (div_pos Real.pi_pos hΨ)
  obtain ⟨y, z, y', z', hy'_cont, hz'_cont, hy_deriv, hz_deriv, hy0, hz0, hode⟩ :=
    exists_linear_ode_solution hΨ hL hfReg_cont hfReg_pos
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun s ↦ (hy_deriv s).continuousAt
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun s ↦ (hz_deriv s).continuousAt
  have hy_pos := ode_first_component_pos hΨ hL hε hf_cont hfReg_cont (fun _ ↦ rfl) hfReg_pos
    hy_cont hy'_cont hy_deriv hz_deriv hy0 hz0 hode hvar
  have hz_pos := ode_second_component_pos hΨ hfReg_cont hfReg'_cont hfReg_pos hfReg_deriv
    hfReg'_nonpos hy_cont hz_cont hz'_cont hy_deriv hz_deriv hz0 hode hy_pos
  let r : ℝ → ℝ := fun s ↦ (fReg s * y s) / z s
  let θ : ℝ → ℝ := fun s ↦ Real.arctan (r s)
  let θ' : ℝ → ℝ := fun s ↦ Ψ + (fReg' s * y s * z s) / (z s ^ 2 + (fReg s * y s) ^ 2)
  have hθ_deriv : ∀ s ∈ Set.uIcc 0 T, HasDerivAt θ (θ' s) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hT.le] at hs
    have hzs_pos : 0 < z s := hz_pos s hs
    have hsum_pos : 0 < z s ^ 2 + (fReg s * y s) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hzs_pos) (sq_nonneg _)
    obtain ⟨hy's, hz's⟩ := hode s ⟨hs.1, hs.2.trans (by linarith [div_pos Real.pi_pos hΨ])⟩
    have hr_deriv := ((hfReg_deriv s).mul (hy_deriv s)).div (hz_deriv s) hzs_pos.ne'
    refine ((Real.hasDerivAt_arctan (r s)).comp s hr_deriv).congr_deriv ?_
    have hfy' : fReg s * y' s = Ψ * z s := by rw [hy's]; field_simp [(hfReg_pos s).ne']
    simp only [r, θ', Pi.mul_apply]; rw [hz's, hfy']; field_simp [hzs_pos.ne', hsum_pos.ne']; ring
  have hθ'_cont : ContinuousOn θ' (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT.le]
    refine continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_)
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hz_pos s hs)) (sq_nonneg _)).ne'
  let ψ : ℝ → ℝ := fun s ↦ Ψ * s + (1 / 2) * Real.log (fReg s)
  let ψ' : ℝ → ℝ := fun s ↦ Ψ + fReg' s / (2 * fReg s)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Ψ * t) Ψ s := by simpa using (hasDerivAt_id' s).const_mul Ψ
    exact (h1.fun_add (((hfReg_deriv s).log (hfReg_pos s).ne').const_mul (1 / 2))).congr_deriv
      (by dsimp only [ψ']; field_simp [(hfReg_pos s).ne'])
  have hψ'_cont : Continuous ψ' :=
    continuous_const.add (hfReg'_cont.div (continuous_const.mul hfReg_cont) fun s ↦
      (mul_pos two_pos (hfReg_pos s)).ne')
  have hψ_le_θ : ∀ s ∈ Set.Icc 0 T, ψ' s ≤ θ' s := fun s hs ↦ by
    have hsum_pos : 0 < z s ^ 2 + (fReg s * y s) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos (hz_pos s hs)) (sq_nonneg _)
    have hamgm : 2 * fReg s * y s * z s ≤ z s ^ 2 + (fReg s * y s) ^ 2 := by
      nlinarith [sq_nonneg (z s - fReg s * y s)]
    have hdiv :
        fReg' s / (2 * fReg s) ≤ (fReg' s * y s * z s) / (z s ^ 2 + (fReg s * y s) ^ 2) := by
      rw [div_le_div_iff₀ (mul_pos two_pos (hfReg_pos s)) hsum_pos]
      linarith [mul_le_mul_of_nonpos_left hamgm (hfReg'_nonpos s hs.1)]
    dsimp only [ψ', θ']; linarith
  have hmono : ψ T - ψ 0 ≤ θ T - θ 0 := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hψ_deriv s)
        (hψ'_cont.intervalIntegrable 0 T (μ := volume)),
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt hθ_deriv
        (hθ'_cont.intervalIntegrable (μ := volume))]
    exact intervalIntegral.integral_mono_on hT.le (hψ'_cont.intervalIntegrable 0 T)
      hθ'_cont.intervalIntegrable hψ_le_θ
  have hθ0 : θ 0 = 0 := by simp [θ, r, hy0]
  have hlog_lt : Real.log (fReg T / fReg 0) < -2 * T * Ψ + Real.pi := by
    rw [Real.log_div (hfReg_pos T).ne' (hfReg_pos 0).ne']
    dsimp only [ψ] at hmono
    linarith [Real.arctan_lt_pi_div_two (r T)]
  have hdiv_le : fReg T / fReg 0 ≤ Real.exp (-2 * T * Ψ + Real.pi) := by
    rw [← Real.exp_log (div_pos (hfReg_pos T) (hfReg_pos 0))]
    exact Real.exp_le_exp.mpr hlog_lt.le
  simpa [fReg] using (div_le_iff₀ (hfReg_pos 0)).mp hdiv_le

/-- **Wei's Quantitative Semigroup Decay Theorem** (`Wei 2021, Theorem 1.3`): for any
complex-linear contraction semigroup `S` on a complex Hilbert space `H` with complex generator
`A` and any `t ≥ 0`,
`‖S(t)‖ ≤ exp (-t * A.pseudospectralAbscissa + π / 2)`. -/
theorem norm_realOperator_le_exp_neg_mul_pseudospectralAbscissa_add_pi_div_two
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖S.toStronglyContinuousSemigroup.realOperator t‖ ≤
      Real.exp (-t * (S.toStronglyContinuousSemigroup.complexGenerator hS).pseudospectralAbscissa +
        Real.pi / 2) := by
  set S₀ := S.toStronglyContinuousSemigroup
  set A := S₀.complexGenerator hS
  set Ψ := A.pseudospectralAbscissa
  have hΨ_nn : 0 ≤ Ψ := A.pseudospectralAbscissa_nonneg
  rcases hΨ_nn.eq_or_lt with hΨ0 | hΨ
  · rw [← hΨ0, mul_zero, zero_add]
    have h1 := S.hasGrowthBound.bound t ht; rw [zero_mul, Real.exp_zero, mul_one] at h1
    exact h1.trans (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity))
  rcases ht.eq_or_lt with rfl | hT
  · rw [neg_zero, zero_mul, zero_add]
    have h1 := S.hasGrowthBound.bound 0 le_rfl; rw [zero_mul, Real.exp_zero, mul_one] at h1
    exact h1.trans (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity))
  have hdom_sq : ∀ x₀ : A.domain,
      ‖S₀.realOperator t (x₀ : H)‖ ^ 2 ≤ Real.exp (-2 * t * Ψ + Real.pi) * ‖(x₀ : H)‖ ^ 2 := by
    intro x₀
    let v₀ : H := (x₀ : H)
    have hx₀S : v₀ ∈ S₀.domain := by
      have hp : v₀ ∈ (S₀.complexGenerator hS).domain := x₀.property
      rwa [S₀.complexGenerator_domain hS, S₀.mem_complexDomain_iff hS] at hp
    let z₀ : H := A x₀
    let u' : ℝ → H := fun s ↦ S₀.realOperator s z₀
    have hu'_cont : Continuous u' := S₀.continuous_realOperator_apply z₀
    let u : ℝ → H := fun s ↦ v₀ + ∫ r in (0 : ℝ)..s, u' r
    have hu_deriv : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦ by
      simpa only [zero_add] using (hasDerivAt_const s v₀).fun_add
        (hasDerivAt_integral_of_continuous hu'_cont s)
    have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun s ↦ (hu_deriv s).continuousAt
    have hu_eq : ∀ s : ℝ, 0 ≤ s → u s = S₀.realOperator s v₀ := fun s hs ↦ by
      have hz₀_eq : z₀ = S₀.generator ⟨v₀, by rw [S₀.generator_domain]; exact hx₀S⟩ :=
        S₀.complexGenerator_apply hS x₀
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
        ((S₀.realOperator_continuousOn_Ici v₀).mono Set.Icc_subset_Ici_self)
        (fun r hr ↦ (S₀.realOperator_hasDerivWithinAt_map_generator ⟨v₀, hx₀S⟩ hr.1.le).mono
          Set.Ioi_subset_Ici_self)
        (by simpa only [u', hz₀_eq] using hu'_cont.intervalIntegrable 0 s (μ := volume))
      dsimp only [u, u']; rw [hz₀_eq, hftc, S₀.realOperator_zero_apply]; abel
    have hu_nonneg : ∀ s : ℝ, 0 ≤ s → ∃ hm : u s ∈ A.domain, A ⟨u s, hm⟩ = u' s := fun s hs ↦ by
      rw [hu_eq s hs]
      let ws : H := S₀.realOperator s v₀
      have hmS : ws ∈ S₀.domain := S₀.realOperator_mem_domain hx₀S
      have hmA : ws ∈ (S₀.complexGenerator hS).domain := by
        rwa [S₀.complexGenerator_domain hS, S₀.mem_complexDomain_iff hS]
      refine ⟨hmA, ?_⟩
      dsimp only [A, u', z₀, ws]
      rw [S₀.complexGenerator_apply hS, S₀.complexGenerator_apply hS,
        ← S₀.realOperator_generator_map ⟨v₀, hx₀S⟩]
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    let f : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2
    let f' : ℝ → ℝ := fun s ↦ 2 * ⟪u s, u' s⟫_ℝ
    have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ (hu_deriv s).norm_sq
    have hf_cont : Continuous f := hu_cont.norm.pow 2
    have hf'_cont : Continuous f' := continuous_const.mul (hu_cont.inner hu'_cont)
    have hf'_nonpos : ∀ s : ℝ, 0 ≤ s → f' s ≤ 0 := fun s hs ↦ by
      obtain ⟨hm, hAu⟩ := hu_nonneg s hs
      dsimp only [f']
      rw [← hAu, real_inner_eq_re_inner, RCLike.re_to_complex]
      linarith [S.re_inner_self_complexGenerator_nonpos hS ⟨u s, hm⟩]
    have h_eps : ∀ ε : ℝ, 0 < ε → f t ≤ Real.exp (-2 * t * Ψ + Real.pi) * (f 0 + ε) :=
      fun ε hε ↦ by
        have hpr := prufer_riccati_bound hΨ hT hε hf_cont hf'_cont hf_deriv (fun _ ↦ sq_nonneg _)
          hf'_nonpos (fun t₁ ht₁ y y' hy hy' hyd hy0 hyt₁ ↦
            bochnerPlancherel_variational_le S hS hΨ hu_cont hu_deriv hu_nonneg
              ht₁ hy hy' hyd hy0 hyt₁)
        linarith [mul_pos hε (Real.exp_pos (-2 * Ψ * t))]
    have hf_le : f t ≤ Real.exp (-2 * t * Ψ + Real.pi) * f 0 := by
      set C := Real.exp (-2 * t * Ψ + Real.pi)
      have hC : 0 < C := Real.exp_pos _
      by_contra hgt; push Not at hgt
      have h1 := h_eps ((f t - C * f 0) / (2 * C)) (div_pos (sub_pos.mpr hgt) (by positivity))
      have h2 : C * (f 0 + (f t - C * f 0) / (2 * C)) = C * f 0 + (f t - C * f 0) / 2 := by
        field_simp [hC.ne']
      linarith
    have hf0 : f 0 = ‖v₀‖ ^ 2 := by simp [f, u]
    have hft : f t = ‖S₀.realOperator t v₀‖ ^ 2 := by simp [f, hu_eq t hT.le]
    rwa [hf0, hft] at hf_le
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
  have hclosed : IsClosed {y : H | ‖S₀.realOperator t y‖ ^ 2 ≤
      Real.exp (-2 * t * Ψ + Real.pi) * ‖y‖ ^ 2} :=
    isClosed_le (((S₀.realOperator t).continuous.norm).pow 2)
      (continuous_const.mul (continuous_norm.pow 2))
  have hdense : Dense (A.domain : Set H) := by
    rw [S₀.complexGenerator_domain hS]; exact S₀.dense_complexDomain hS
  have hmem_all : x ∈ {y : H | ‖S₀.realOperator t y‖ ^ 2 ≤
      Real.exp (-2 * t * Ψ + Real.pi) * ‖y‖ ^ 2} :=
    closure_minimal (fun y hy ↦ hdom_sq ⟨y, hy⟩) hclosed
      (by rw [hdense.closure_eq]; exact Set.mem_univ x)
  have hexp_sq : Real.exp (-t * Ψ + Real.pi / 2) ^ 2 = Real.exp (-2 * t * Ψ + Real.pi) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (by rw [mul_pow, hexp_sq]; exact hmem_all)

/-- Accretive (`-A`) form of Wei's quantitative semigroup decay theorem:
`‖S(t)‖ ≤ exp (-t * (-A).pseudospectralAbscissa + π / 2)` for `t ≥ 0`. -/
theorem norm_realOperator_le_exp_neg_mul_pseudospectralAbscissa_neg_add_pi_div_two
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖S.toStronglyContinuousSemigroup.realOperator t‖ ≤
      Real.exp
        (-t * (-S.toStronglyContinuousSemigroup.complexGenerator hS).pseudospectralAbscissa +
          Real.pi / 2) := by
  rw [LinearPMap.pseudospectralAbscissa_neg]
  exact S.norm_realOperator_le_exp_neg_mul_pseudospectralAbscissa_add_pi_div_two hS ht

/-- Pointwise orbit form of Wei's quantitative semigroup decay bound (`A` form). -/
theorem norm_realOperator_apply_le_exp_neg_mul_pseudospectralAbscissa_add_pi_div_two
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    {t : ℝ} (ht : 0 ≤ t) (x : H) :
    ‖S.toStronglyContinuousSemigroup.realOperator t x‖ ≤
      Real.exp (-t * (S.toStronglyContinuousSemigroup.complexGenerator hS).pseudospectralAbscissa +
        Real.pi / 2) * ‖x‖ :=
  ((S.toStronglyContinuousSemigroup.realOperator t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right
      (S.norm_realOperator_le_exp_neg_mul_pseudospectralAbscissa_add_pi_div_two hS ht)
      (norm_nonneg x))

/-- Pointwise orbit form of Wei's quantitative semigroup decay bound (`-A` accretive form). -/
theorem norm_realOperator_apply_le_exp_neg_mul_pseudospectralAbscissa_neg_add_pi_div_two
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    {t : ℝ} (ht : 0 ≤ t) (x : H) :
    ‖S.toStronglyContinuousSemigroup.realOperator t x‖ ≤
      Real.exp
        (-t * (-S.toStronglyContinuousSemigroup.complexGenerator hS).pseudospectralAbscissa +
          Real.pi / 2) * ‖x‖ := by
  rw [LinearPMap.pseudospectralAbscissa_neg]
  exact S.norm_realOperator_apply_le_exp_neg_mul_pseudospectralAbscissa_add_pi_div_two hS ht x

/-- Native `ℝ≥0`-time operator-norm form of Wei's quantitative semigroup decay bound (`A` form). -/
theorem norm_le_exp_neg_mul_pseudospectralAbscissa_add_pi_div_two
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (t : ℝ≥0) :
    ‖S t‖ ≤
      Real.exp
        (-(t : ℝ) * (S.toStronglyContinuousSemigroup.complexGenerator hS).pseudospectralAbscissa +
          Real.pi / 2) := by
  change ‖S.toStronglyContinuousSemigroup t‖ ≤ _
  rw [← S.toStronglyContinuousSemigroup.realOperator_coe t]
  exact S.norm_realOperator_le_exp_neg_mul_pseudospectralAbscissa_add_pi_div_two hS t.val_nonneg

/-- Native `ℝ≥0`-time operator-norm form of Wei's quantitative semigroup decay bound
(`-A` accretive form). -/
theorem norm_le_exp_neg_mul_pseudospectralAbscissa_neg_add_pi_div_two
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (t : ℝ≥0) :
    ‖S t‖ ≤
      Real.exp
        (-(t : ℝ) *
            (-S.toStronglyContinuousSemigroup.complexGenerator hS).pseudospectralAbscissa +
          Real.pi / 2) := by
  rw [LinearPMap.pseudospectralAbscissa_neg]
  exact S.norm_le_exp_neg_mul_pseudospectralAbscissa_add_pi_div_two hS t

end WeiDecay

end TauCeti.Semigroups.ContractionSemigroup

/-! ### Section 2: Decay-rate sharpness witness on `ℂ` -/

namespace OperatorSemigroup

open TauCeti.Semigroups

/-- **Decay-rate evaluation on `ℂ`**: for `α ≥ 0` and `t ≥ 0`,
`‖S_α(t)‖ = exp (-α t)` for `dampedScalarContractionSemigroup α hα`. -/
theorem norm_dampedScalar_realOperator_eq {α : ℝ} (hα : 0 ≤ α) {t : ℝ} (ht : 0 ≤ t) :
    ‖(dampedScalarContractionSemigroup α hα).toStronglyContinuousSemigroup.realOperator t‖ =
      Real.exp (-α * t) := by
  rw [dampedScalarContractionSemigroup_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.expShift_realOperator_of_nonneg _ α t ht,
    StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply,
    norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ContinuousLinearMap.norm_id, mul_one,
    neg_mul]

/-- **Sharpness of the exponential decay rate `-Ψ(A)`**: for any `α > 0` and any `β > α = Ψ(A_α)`,
there is no constant `M > 0` such that `‖S_α(t)‖ ≤ M * exp (-β * t)` for all `t ≥ 0`. -/
theorem not_exists_exponential_decay_faster_than_pseudospectralAbscissa
    {α β : ℝ} (hα : 0 < α) (hβ : α < β) :
    ¬ ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t →
      ‖(dampedScalarContractionSemigroup α hα.le).toStronglyContinuousSemigroup.realOperator t‖ ≤
        M * Real.exp (-β * t) := by
  rintro ⟨M, hM, hbound⟩
  set t : ℝ := (max 0 (Real.log M) + 1) / (β - α)
  have hβα : 0 < β - α := sub_pos.mpr hβ
  have ht : 0 ≤ t := div_nonneg (by positivity) hβα.le
  have hle := hbound t ht
  rw [norm_dampedScalar_realOperator_eq hα.le ht, ← Real.exp_log hM, ← Real.exp_add,
    Real.exp_le_exp] at hle
  have hdiff : (β - α) * t = max 0 (Real.log M) + 1 := mul_div_cancel₀ _ hβα.ne'
  have hlog_le : Real.log M ≤ max 0 (Real.log M) := le_max_right 0 (Real.log M)
  linarith

end OperatorSemigroup

end
