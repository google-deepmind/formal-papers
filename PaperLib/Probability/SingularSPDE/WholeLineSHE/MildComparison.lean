module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildSemiflow
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.TrotterError
import PaperLib.Probability.SingularSPDE.WholeLineSHE.TrotterGrid
import PaperLib.Probability.SingularSPDE.WholeLineSHE.TrotterIntegrand
import PaperLib.Probability.SingularSPDE.WholeLineSHE.TrotterSplitting
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

/-!
# Comparison Principle and Nonnegativity for Whole-Line Mild SHE

This module proves the nonnegativity, comparison principle, linearity under subtraction / bounded
$\mathcal{F}_0$-measurable multipliers, and propagated second-moment growth bounds for
random-initial and deterministic-initial mild solutions of the 1D whole-line multiplicative
stochastic heat equation (SHE), by passing to the $N \to \infty$ limit of the nonnegative
exponential Trotter splitting scheme constructed in `TrotterSplitting`.

## Main declarations

* `randomInitMildShe_nonneg_and_bound`: for any `IsRandomInitMildSheSolution` with a.s.
  nonnegative initial profile satisfying $\mathbb{E}[Z(0, y)^2] \le C_0 e^{c_0 |y|}$,
  $Z(t, x) \ge 0$ everywhere a.s. and $\mathbb{E}[Z(t, x)^2] \le B e^{c_0 |x|}$ uniformly on
  $[0, T] \times \mathbb{R}$.
* `randomInitMildShe_nonneg`: a.s. everywhere nonnegativity from a.s. nonnegative initial data.
* `IsRandomInitMildSheSolution.sub`, `IsRandomInitMildSheSolution.smul`,
  `IsRandomInitMildSheSolution.mul_bdd_F0`: linear and $\mathcal{F}_0$-multiplier operations.
* `randomInitMildShe_comparison`: comparison principle $Z_1(0) \le Z_2(0) \implies Z_1 \le Z_2$.
* `wholeLineMildShe_nonneg`, `wholeLineMildShe_comparison`, `wholeLineMildShe_bdd_second_moment`:
  deterministic-initial specializations.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section TrotterConvergence

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma trotter_weighted_diff_le {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsRandomInitMildSheSolution μ ℱ T J α lam Z)
    {C c c₀ Cunif Crem : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hc₀ : c₀ ≤ c)
    (hCunif : 0 ≤ Cunif) (hCrem : 0 ≤ Crem)
    (hZ_bd : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun om ↦ Z om t x) 2 μ ∧
      ∫ om, Z om t x ^ 2 ∂μ ≤ C * Real.exp (c * |x|))
    {U₀ : Ω × ℝ → ℝ} (hU₀_eq : ∀ᵐ om ∂μ, ∀ y : ℝ, U₀ (om, y) = Z om ⟨0, ⟨le_rfl, hT.le⟩⟩ y)
    {N : ℕ} {U : ℕ → Ω × ℝ → ℝ}
    (hU_m : ∀ k ≤ N + 1, @Measurable (Ω × ℝ) ℝ
      ((ℱ (trotterTime T N k)).prod inferInstance) inferInstance (U k))
    (hU0 : U 0 = U₀)
    (hU_bd : ∀ k ≤ N + 1, ∀ x : ℝ, MemLp (fun om ↦ U k (om, x)) 2 μ ∧
      ∫ om, U k (om, x) ^ 2 ∂μ ≤ Cunif * Real.exp (c₀ * |x|))
    (hU_eq : ∀ m ≤ N + 1, 1 ≤ m → ∀ x : ℝ,
      let Hdisc := trotterWalshIntegrand T α lam N m U x
      ∃ Rem : Ω → ℝ,
        IsLinePredictableWalshIntegrand μ ℱ T Hdisc ∧
        MemLp Rem 2 μ ∧
        ∫ om, Rem om ^ 2 ∂μ ≤ Crem * trotterSigmaSq lam T N * Real.exp (c₀ * |x|) ∧
        (fun om ↦ U m (om, x)) =ᵐ[μ] fun om ↦
          lineHeatPropagator α (trotterTime T N m) (fun y ↦ U₀ (om, y)) x +
            J Hdisc om + Rem om)
    {η : ℝ} (hη : 0 < η)
    (herr : ∀ m ≤ N + 1, 1 ≤ m → ∀ x : ℝ,
      let K_w : ℝ := Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)
      let β₁ : ℝ := (40 * lam ^ 2 * K_w + 1) ^ 2
      let Zgrid : ℕ → Ω × ℝ → ℝ := fun r p ↦ Z p.1 (trotterIdxTime hT N r) p.2
      let HZdisc := trotterWalshIntegrand T α lam N m Zgrid x
      let Hcont := lineSheMildIntegrand α lam Z (trotterIdxTime hT N m) x
      ENNReal.ofReal (Real.exp (-β₁ * trotterTime T N m - (c + 1) * |x|)) *
        ∫⁻ p, ENNReal.ofReal ((HZdisc p.1 p.2 - Hcont p.1 p.2) ^ 2)
          ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤ ENNReal.ofReal η) :
    let K_w : ℝ := Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)
    let β₁ : ℝ := (40 * lam ^ 2 * K_w + 1) ^ 2
    ∀ m ≤ N + 1, ∀ x : ℝ,
      Real.exp (-β₁ * trotterTime T N m - (c + 1) * |x|) *
        ∫ om, (U m (om, x) - Z om (trotterIdxTime hT N m) x) ^ 2 ∂μ ≤
        8 * η + 4 * Crem * trotterSigmaSq lam T N := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  intro K_w β₁
  have hKw_pos : 0 < K_w := by positivity
  have hβ₁_pos : 0 < β₁ := by positivity
  have hβ₁_sqrt : √β₁ = 40 * lam ^ 2 * K_w + 1 := Real.sqrt_sq (by positivity)
  let w : ℝ := c + 1
  have hw_nn : 0 ≤ w := by positivity
  let Zgrid : ℕ → Ω × ℝ → ℝ := fun r p ↦ Z p.1 (trotterIdxTime hT N r) p.2
  let D : ℕ → Ω × ℝ → ℝ := fun r p ↦ U r p - Zgrid r p
  let Δt : ℝ := trotterDt T N
  have hdt_pos : 0 < Δt := trotterDt_pos hT N
  have hσ_nn : 0 ≤ trotterSigmaSq lam T N := by
    rw [trotterSigmaSq_def]; exact mul_nonneg (sq_nonneg _) (trotterH_pos hT N).le
  have hZgrid_m : ∀ k, Measurable (Zgrid k) := fun k ↦
    (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
      ((((continuous_eval_const (trotterIdxTime hT N k)).measurable.comp hZ.measurable).comp
        measurable_fst).prodMk measurable_snd)
  have hU_m_amb : ∀ k ≤ N + 1, Measurable (U k) := fun k hk ↦
    (hU_m k hk).mono (MeasurableSpace.prod_mono (ℱ.le _) le_rfl) le_rfl
  have hD_lp : ∀ k ≤ N + 1, ∀ x : ℝ, MemLp (fun om ↦ D k (om, x)) 2 μ := fun k hk x ↦
    (hU_bd k hk x).1.sub (hZ_bd (trotterIdxTime hT N k) x).1
  -- Weighted sup M_N
  let val : Fin (N + 2) → ℝ → ℝ := fun m x ↦
    Real.exp (-β₁ * trotterTime T N m.val - w * |x|) * ∫ om, D m.val (om, x) ^ 2 ∂μ
  let S : Set ℝ := {r : ℝ | ∃ m : Fin (N + 2), ∃ x : ℝ, r = val m x}
  have hS_ne : S.Nonempty := ⟨val ⟨0, Nat.zero_lt_succ _⟩ 0, ⟨⟨0, _⟩, 0, rfl⟩⟩
  have hval_bd : ∀ (m : Fin (N + 2)) (x : ℝ), val m x ≤ 2 * Cunif + 2 * C := fun m x ↦ by
    have hm : m.val ≤ N + 1 := Nat.lt_succ_iff.mp m.isLt
    have hsq : ∫ om, D m.val (om, x) ^ 2 ∂μ ≤
        2 * Cunif * Real.exp (c₀ * |x|) + 2 * C * Real.exp (c * |x|) := by
      have hint_u : Integrable (fun om ↦ 2 * U m.val (om, x) ^ 2) μ :=
        (hU_bd m.val hm x).1.integrable_sq.const_mul 2
      have hint_z : Integrable (fun om ↦ 2 * Zgrid m.val (om, x) ^ 2) μ :=
        (hZ_bd _ x).1.integrable_sq.const_mul 2
      have h1 : ∫ om, D m.val (om, x) ^ 2 ∂μ ≤
          ∫ om, (2 * U m.val (om, x) ^ 2 + 2 * Zgrid m.val (om, x) ^ 2) ∂μ :=
        integral_mono (hD_lp m.val hm x).integrable_sq (hint_u.add hint_z) fun om ↦ by
          dsimp only [D]
          have h0 : 0 ≤ (U m.val (om, x) + Zgrid m.val (om, x)) ^ 2 := sq_nonneg _
          have hid : (U m.val (om, x) - Zgrid m.val (om, x)) ^ 2 +
              (U m.val (om, x) + Zgrid m.val (om, x)) ^ 2 =
              2 * U m.val (om, x) ^ 2 + 2 * Zgrid m.val (om, x) ^ 2 := by ring
          linarith
      rw [integral_add hint_u hint_z, integral_const_mul, integral_const_mul] at h1
      linarith [(hU_bd m.val hm x).2, (hZ_bd (trotterIdxTime hT N m.val) x).2]
    have hsum : 2 * Cunif * Real.exp (c₀ * |x|) + 2 * C * Real.exp (c * |x|) ≤
        (2 * Cunif + 2 * C) * Real.exp (w * |x|) := by
      have e1 : Real.exp (c₀ * |x|) ≤ Real.exp (w * |x|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x))
      have e2 : Real.exp (c * |x|) ≤ Real.exp (w * |x|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x))
      calc 2 * Cunif * Real.exp (c₀ * |x|) + 2 * C * Real.exp (c * |x|)
          ≤ 2 * Cunif * Real.exp (w * |x|) + 2 * C * Real.exp (w * |x|) :=
            add_le_add (mul_le_mul_of_nonneg_left e1 (by positivity))
              (mul_le_mul_of_nonneg_left e2 (by positivity))
        _ = (2 * Cunif + 2 * C) * Real.exp (w * |x|) := by ring
    have hexp_mul : Real.exp (-β₁ * trotterTime T N m.val - w * |x|) * Real.exp (w * |x|) ≤ 1 := by
      rw [← Real.exp_add]
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ β₁ * trotterTime T N m.val := mul_nonneg hβ₁_pos.le (trotterTime_nonneg hT N m.val)
      linarith
    dsimp only [val]
    calc Real.exp (-β₁ * trotterTime T N m.val - w * |x|) * ∫ om, D m.val (om, x) ^ 2 ∂μ
        ≤ Real.exp (-β₁ * trotterTime T N m.val - w * |x|) *
            ((2 * Cunif + 2 * C) * Real.exp (w * |x|)) :=
          mul_le_mul_of_nonneg_left (hsq.trans hsum) (Real.exp_pos _).le
      _ = (2 * Cunif + 2 * C) * (Real.exp (-β₁ * trotterTime T N m.val - w * |x|) *
            Real.exp (w * |x|)) := by ring
      _ ≤ (2 * Cunif + 2 * C) * 1 := mul_le_mul_of_nonneg_left hexp_mul (by positivity)
      _ = 2 * Cunif + 2 * C := mul_one _
  have hS_bdd : BddAbove S := ⟨2 * Cunif + 2 * C, fun r ⟨m, x, hr⟩ ↦ hr ▸ hval_bd m x⟩
  let M : ℝ := sSup S
  have hval_le_M : ∀ (m : Fin (N + 2)) (x : ℝ), val m x ≤ M := fun m x ↦
    le_csSup hS_bdd ⟨m, x, rfl⟩
  have hM_nn : 0 ≤ M := le_trans (mul_nonneg (Real.exp_pos _).le
    (integral_nonneg fun _ ↦ sq_nonneg _)) (hval_le_M ⟨0, Nat.zero_lt_succ _⟩ 0)
  have hD_M_bd : ∀ k (hk : k ≤ N + 1) (y : ℝ),
      ∫ om, D k (om, y) ^ 2 ∂μ ≤
        (M * Real.exp (β₁ * trotterTime T N k)) * Real.exp (w * |y|) := fun k hk y ↦ by
    have h1 : val ⟨k, Nat.lt_succ_of_le hk⟩ y ≤ M := hval_le_M ⟨k, Nat.lt_succ_of_le hk⟩ y
    dsimp only [val] at h1
    have hprod : Real.exp (β₁ * trotterTime T N k + w * |y|) *
        Real.exp (-β₁ * trotterTime T N k - w * |y|) = 1 := by
      rw [← Real.exp_add, show β₁ * trotterTime T N k + w * |y| +
        (-β₁ * trotterTime T N k - w * |y|) = 0 by ring, Real.exp_zero]
    calc ∫ om, D k (om, y) ^ 2 ∂μ
        = Real.exp (β₁ * trotterTime T N k + w * |y|) *
            (Real.exp (-β₁ * trotterTime T N k - w * |y|) * ∫ om, D k (om, y) ^ 2 ∂μ) := by
          rw [← mul_assoc, hprod, one_mul]
      _ ≤ Real.exp (β₁ * trotterTime T N k + w * |y|) * M :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (M * Real.exp (β₁ * trotterTime T N k)) * Real.exp (w * |y|) := by
          rw [Real.exp_add]; ring
  -- Show val m x ≤ (1/2) * M + 4 * η + 2 * Crem * σ² for all m, x
  have hstep_all : ∀ (m : Fin (N + 2)) (x : ℝ),
      val m x ≤ (1 / 2 : ℝ) * M + 4 * η + 2 * Crem * trotterSigmaSq lam T N := by
    intro m x
    have hmT : m.val ≤ N + 1 := Nat.lt_succ_iff.mp m.isLt
    rcases Nat.eq_zero_or_pos m.val with hm0 | hm_pos
    · have hae0 : ∀ᵐ om ∂μ, D m.val (om, x) = 0 := by
        filter_upwards [hU₀_eq] with om hom
        dsimp only [D, Zgrid]
        have hidx : trotterIdxTime hT N 0 = ⟨0, ⟨le_rfl, hT.le⟩⟩ := by
          ext; rw [trotterIdxTime_val hT (Nat.zero_le _), trotterTime_zero]
        rw [hm0, hU0, hidx, hom x, sub_self]
      have hint0 : ∫ om, D m.val (om, x) ^ 2 ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae0] with om hom
        rw [hom, zero_pow two_ne_zero]; rfl
      dsimp only [val]; rw [hint0, mul_zero]; positivity
    · let tm : Icc (0 : ℝ) T := trotterIdxTime hT N m.val
      have htm_val : tm.val = trotterTime T N m.val := trotterIdxTime_val hT hmT
      have htm_pos : 0 < tm.val := by
        rw [htm_val, trotterTime_def]; exact mul_pos (Nat.cast_pos.mpr hm_pos) hdt_pos
      let Hdisc := trotterWalshIntegrand T α lam N m.val U x
      let HZdisc := trotterWalshIntegrand T α lam N m.val Zgrid x
      let Hcont := lineSheMildIntegrand α lam Z tm x
      obtain ⟨Rem, hpred_disc, hRem_lp, hRem_bd, hUm_ae⟩ := hU_eq m.val hmT hm_pos x
      obtain ⟨hpred_cont, hZm_ae⟩ := hZ.mild_eq tm htm_pos x
      have hpred_sub : IsLinePredictableWalshIntegrand μ ℱ T (Hdisc - Hcont) :=
        hpred_disc.sub hpred_cont
      have hJsub : J (Hdisc - Hcont) =ᵐ[μ] J Hdisc - J Hcont :=
        hJ.map_sub hpred_disc hpred_cont
      have hD_eq : ∀ᵐ om ∂μ, D m.val (om, x) = (J Hdisc om - J Hcont om) + Rem om := by
        filter_upwards [hUm_ae, hZm_ae, hU₀_eq] with om h1 h2 h0
        have hP_eq : lineHeatPropagator α (trotterTime T N m.val) (fun y ↦ U₀ (om, y)) x =
            lineHeatPropagator α tm.val (Z om ⟨0, ⟨le_rfl, tm.property.1.trans tm.property.2⟩⟩) x :=
          congrArg₂ (fun r f ↦ lineHeatPropagator α r f x) htm_val.symm (funext fun y ↦ h0 y)
        dsimp only [D, Zgrid] at *
        have h1' : U m.val (om, x) = lineHeatPropagator α (trotterTime T N m.val)
            (fun y ↦ U₀ (om, y)) x + J Hdisc om + Rem om := h1
        have h2' : Z om tm x = lineHeatPropagator α tm.val
            (Z om ⟨0, ⟨le_rfl, tm.property.1.trans tm.property.2⟩⟩) x + J Hcont om := h2
        linarith
      have hJdiff_lp : MemLp (fun om ↦ J Hdisc om - J Hcont om) 2 μ :=
        (hJ.isometry _ hpred_disc).1.sub (hJ.isometry _ hpred_cont).1
      have hD_split : ∫ om, D m.val (om, x) ^ 2 ∂μ ≤
          2 * (∫ om, (J Hdisc om - J Hcont om) ^ 2 ∂μ) + 2 * ∫ om, Rem om ^ 2 ∂μ := by
        have hint1 : Integrable (fun om ↦ 2 * (J Hdisc om - J Hcont om) ^ 2) μ :=
          hJdiff_lp.integrable_sq.const_mul 2
        have hint2 : Integrable (fun om ↦ 2 * Rem om ^ 2) μ := hRem_lp.integrable_sq.const_mul 2
        have hle : ∫ om, D m.val (om, x) ^ 2 ∂μ ≤
            ∫ om, (2 * (J Hdisc om - J Hcont om) ^ 2 + 2 * Rem om ^ 2) ∂μ :=
          integral_mono_ae (hD_lp m.val hmT x).integrable_sq (hint1.add hint2)
            (hD_eq.mono fun om hom ↦ by
              dsimp only [Pi.add_apply]
              rw [hom]
              have h0 : 0 ≤ ((J Hdisc om - J Hcont om) - Rem om) ^ 2 := sq_nonneg _
              have hid : ((J Hdisc om - J Hcont om) + Rem om) ^ 2 +
                  ((J Hdisc om - J Hcont om) - Rem om) ^ 2 =
                  2 * (J Hdisc om - J Hcont om) ^ 2 + 2 * Rem om ^ 2 := by ring
              linarith)
        rwa [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hle
      -- Identify ∫ om, (J Hdisc - J Hcont)^2 = ∫ p, (Hdisc - Hcont)^2
      have hJ_isom : ENNReal.ofReal (∫ om, (J Hdisc om - J Hcont om) ^ 2 ∂μ) =
          ∫⁻ p, ENNReal.ofReal ((Hdisc p.1 p.2 - Hcont p.1 p.2) ^ 2)
            ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
        have hcongr : ∫ om, (J Hdisc om - J Hcont om) ^ 2 ∂μ =
            ∫ om, (J (Hdisc - Hcont) om) ^ 2 ∂μ :=
          integral_congr_ae (hJsub.mono fun om hom ↦ by
            dsimp only
            have : J (Hdisc - Hcont) om = J Hdisc om - J Hcont om := hom
            rw [this])
        rw [hcongr, (hJ.isometry _ hpred_sub).2.2]
        have hint : Integrable (fun p : (ℝ × ℝ) × Ω ↦ (Hdisc p.1 p.2 - Hcont p.1 p.2) ^ 2)
            (posHalfLineSpaceTimeMeasure.prod μ) := by
          have h1 := hpred_sub.memLp.integrable_sq
          exact h1.congr (.of_forall fun p ↦ rfl)
        exact ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)
      -- Measurability of Hdisc, HZdisc, Hcont
      have hHdisc_m : Measurable (Function.uncurry Hdisc) :=
        measurable_trotterWalshIntegrand N m.val (fun k hk ↦ hU_m_amb k (hk.le.trans hmT)) x
      have hHZdisc_m : Measurable (Function.uncurry HZdisc) :=
        measurable_trotterWalshIntegrand N m.val (fun k _ ↦ hZgrid_m k) x
      have hHcont_m : Measurable (Function.uncurry Hcont) :=
        measurable_lineSheMildIntegrand α lam hZ.measurable tm x
      -- Split (Hdisc - Hcont)^2 ≤ 2 * (Hdisc - HZdisc)^2 + 2 * (HZdisc - Hcont)^2
      have hsplit_lint : ∫⁻ p, ENNReal.ofReal ((Hdisc p.1 p.2 - Hcont p.1 p.2) ^ 2)
            ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
          2 * (∫⁻ p, ENNReal.ofReal ((Hdisc p.1 p.2 - HZdisc p.1 p.2) ^ 2)
            ∂(posHalfLineSpaceTimeMeasure.prod μ)) +
          2 * (∫⁻ p, ENNReal.ofReal ((HZdisc p.1 p.2 - Hcont p.1 p.2) ^ 2)
            ∂(posHalfLineSpaceTimeMeasure.prod μ)) := by
        have m1 : Measurable (fun p : (ℝ × ℝ) × Ω ↦
            ENNReal.ofReal ((Hdisc p.1 p.2 - HZdisc p.1 p.2) ^ 2)) :=
          ((hHdisc_m.sub hHZdisc_m).pow_const 2).ennreal_ofReal
        have m2 : Measurable (fun p : (ℝ × ℝ) × Ω ↦
            ENNReal.ofReal ((HZdisc p.1 p.2 - Hcont p.1 p.2) ^ 2)) :=
          ((hHZdisc_m.sub hHcont_m).pow_const 2).ennreal_ofReal
        have m12 : Measurable (fun p : (ℝ × ℝ) × Ω ↦
            2 * ENNReal.ofReal ((Hdisc p.1 p.2 - HZdisc p.1 p.2) ^ 2)) :=
          measurable_const.mul m1
        calc _ ≤ ∫⁻ p, (2 * ENNReal.ofReal ((Hdisc p.1 p.2 - HZdisc p.1 p.2) ^ 2) +
                2 * ENNReal.ofReal ((HZdisc p.1 p.2 - Hcont p.1 p.2) ^ 2))
                ∂(posHalfLineSpaceTimeMeasure.prod μ) :=
              lintegral_mono fun p ↦ by
                rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
                  ← ENNReal.ofReal_mul zero_le_two,
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                set a := Hdisc p.1 p.2 - HZdisc p.1 p.2
                set b := HZdisc p.1 p.2 - Hcont p.1 p.2
                have : Hdisc p.1 p.2 - Hcont p.1 p.2 = a + b := by dsimp only [a, b]; ring
                rw [this]
                have h0 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
                have hid : (a + b) ^ 2 + (a - b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by ring
                linarith
          _ = _ := by
                rw [lintegral_add_left m12, lintegral_const_mul _ m1, lintegral_const_mul _ m2]
      -- Identify Hdisc - HZdisc = trotterWalshIntegrand D a.e. in om
      have hae_intU : ∀ᵐ om ∂μ, ∀ k ∈ Finset.range m.val, ∀ j : Fin (2 * (N + 1)),
          IntegrableOn (fun y' ↦
            lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y') *
              U k (om, y')) (trotterCell T N j) := by
        simp_rw [← Finset.mem_coe]
        rw [ae_ball_iff (Finset.countable_toSet _)]
        intro k hk
        rw [Finset.mem_coe] at hk
        rw [ae_all_iff]
        intro j
        have hkm : k < m.val := Finset.mem_range.mp hk
        have hkT : k ≤ N + 1 := hkm.le.trans hmT
        have hr : 0 < trotterTime T N m.val - trotterTime T N k := by
          rw [trotterTime_sub N m.val k hkm.le]
          exact mul_pos (Nat.cast_pos.mpr (by omega)) hdt_pos
        have hKm : Measurable (fun p : Ω × ℝ ↦
            lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - p.2) * U k p) :=
          ((measurable_lineHeatKernel_sub_const x).comp measurable_snd).mul (hU_m_amb k hkT)
        have hfin_int : ∫⁻ om, (∫⁻ y' in trotterCell T N j, ENNReal.ofReal
            ((lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y') *
              U k (om, y')) ^ 2)) ∂μ < ∞ := by
          rw [lintegral_lintegral_swap (hKm.pow_const 2).ennreal_ofReal.aemeasurable]
          have hin : ∀ y' : ℝ, ∫⁻ om, ENNReal.ofReal
              ((lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y') *
                U k (om, y')) ^ 2) ∂μ ≤
              ENNReal.ofReal (lineHeatKernel α (trotterTime T N m.val - trotterTime T N k)
                (x - y') ^ 2 * (Cunif * Real.exp (c₀ * |y'|))) := fun y' ↦ by
            have hcongr : (∫⁻ om, ENNReal.ofReal
                ((lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y') *
                  U k (om, y')) ^ 2) ∂μ) =
                ∫⁻ om, ENNReal.ofReal
                  (lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y') ^ 2 *
                    U k (om, y') ^ 2) ∂μ := lintegral_congr fun _ ↦ by congr 1; ring
            rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
              ((hU_bd k hkT y').1.integrable_sq.const_mul _) (.of_forall fun _ ↦ by positivity),
              integral_const_mul]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (hU_bd k hkT y').2 (sq_nonneg _))
          calc _ ≤ ∫⁻ y' : ℝ, ENNReal.ofReal
                (lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y') ^ 2 *
                  (Cunif * Real.exp (c₀ * |y'|))) :=
              (setLIntegral_mono_ae' (by rw [trotterCell_def]; exact measurableSet_Ioc)
                (.of_forall fun y' _ ↦ hin y')).trans (setLIntegral_le_lintegral _ _)
            _ = ENNReal.ofReal (∫ y' : ℝ,
                  lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y') ^ 2 *
                    (Cunif * Real.exp (c₀ * |y'|))) := by
                have hint : Integrable (fun y' : ℝ ↦
                    lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y') ^ 2 *
                      (Cunif * Real.exp (c₀ * |y'|))) :=
                  ((integrable_lineHeatKernel_sq_mul_exp_abs hα hr c₀ x).const_mul Cunif).congr
                    (.of_forall fun _ ↦ by ring)
                exact (ofReal_integral_eq_lintegral_ofReal hint
                  (.of_forall fun _ ↦ by positivity)).symm
            _ < ∞ := ENNReal.ofReal_lt_top
        filter_upwards [ae_lt_top (Measurable.lintegral_prod_right'
          (hKm.pow_const 2).ennreal_ofReal) hfin_int.ne] with om hfin
        have hsq_int : IntegrableOn (fun y' ↦
            (lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y') *
              U k (om, y')) ^ 2) (trotterCell T N j) := by
          refine ⟨((hKm.pow_const 2).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
          exact hfin
        have hh_pos : 0 < trotterH T N := trotterH_pos hT N
        have hf_meas : AEStronglyMeasurable (fun y' ↦
            lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y') *
              U k (om, y')) (volume.restrict (Ioc (trotterCellLeft T N j)
                (trotterCellLeft T N j + trotterH T N))) :=
          (hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        have hcs := (sq_setIntegral_Ioc_le (a := trotterCellLeft T N j)
          (b := trotterCellLeft T N j + trotterH T N) (by linarith) hf_meas
          (by simpa only [trotterCell_def] using hsq_int)).1
        simpa only [trotterCell_def] using hcs
      have hae_sub_eq : ∀ᵐ om ∂μ, ∀ z : ℝ × ℝ,
          Hdisc z om - HZdisc z om = trotterWalshIntegrand T α lam N m.val D x z om := by
        filter_upwards [hae_intU] with om hom z
        change (∑ k ∈ Finset.range m.val, ∑ j : Fin (2 * (N + 1)),
            trotterKernel T N k j z * ((lam / trotterH T N) *
              ∫ y in trotterCell T N j,
                lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y) *
                  U k (om, y))) -
          (∑ k ∈ Finset.range m.val, ∑ j : Fin (2 * (N + 1)),
            trotterKernel T N k j z * ((lam / trotterH T N) *
              ∫ y in trotterCell T N j,
                lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y) *
                  Zgrid k (om, y))) =
          ∑ k ∈ Finset.range m.val, ∑ j : Fin (2 * (N + 1)),
            trotterKernel T N k j z * ((lam / trotterH T N) *
              ∫ y in trotterCell T N j,
                lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y) *
                  D k (om, y))
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hkm : k < m.val := Finset.mem_range.mp hk
        have hr : 0 < trotterTime T N m.val - trotterTime T N k := by
          rw [trotterTime_sub N m.val k hkm.le]
          exact mul_pos (Nat.cast_pos.mpr (by omega)) hdt_pos
        have hintZ : IntegrableOn (fun y' ↦
            lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y') *
              Zgrid k (om, y')) (trotterCell T N j) := by
          have hc : Continuous (fun y' ↦
              lineHeatKernel α (trotterTime T N m.val - trotterTime T N k) (x - y') *
                Z om (trotterIdxTime hT N k) y') :=
            (continuous_lineHeatKernel_sub_const hα hr x).mul
              (Z om (trotterIdxTime hT N k)).continuous
          rw [trotterCell_def]
          exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
        rw [← mul_sub, ← mul_sub, ← integral_sub (hom k hk j) hintZ]
        congr 1; congr 1
        refine integral_congr_ae (.of_forall fun y' ↦ ?_)
        dsimp only [D]; ring
      -- Bound ∫⁻ (Hdisc - HZdisc)^2 via trotterWalshIntegrand_step_le on D
      have hdisc_diff_bd : ENNReal.ofReal (Real.exp (-β₁ * trotterTime T N m.val - w * |x|)) *
            ∫⁻ p, ENNReal.ofReal ((Hdisc p.1 p.2 - HZdisc p.1 p.2) ^ 2)
              ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
          ENNReal.ofReal (M * (lam ^ 2 * K_w * (5 / √β₁))) := by
        have hpart := lintegral_time_partition_eq (μ := μ)
          (D := fun z om ↦ Hdisc z om - HZdisc z om) hT
          (hHdisc_m.sub hHZdisc_m) fun s hs hnot y om ↦ by
            have hgt : trotterTime T N m.val < s := by
              by_contra hle; exact hnot ⟨hs, le_of_not_gt hle⟩
            dsimp only [Hdisc, HZdisc]
            rw [trotterWalshIntegrand_eq_zero_of_gt hT N m.val U x hgt y om,
              trotterWalshIntegrand_eq_zero_of_gt hT N m.val Zgrid x hgt y om, sub_zero]
        rw [hpart]
        have hterm : ∀ k ∈ Finset.range m.val,
            ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)), ∫⁻ y : ℝ, ∫⁻ om,
                ENNReal.ofReal ((Hdisc (s, y) om - HZdisc (s, y) om) ^ 2) ∂μ ≤
            ENNReal.ofReal (lam ^ 2 * (M * Real.exp (β₁ * trotterTime T N k)) * K_w *
              Real.exp (w * |x|) * (Δt / √(trotterTime T N m.val - trotterTime T N k))) := by
          intro k hk
          have hkm : k < m.val := Finset.mem_range.mp hk
          have hkT : k ≤ N + 1 := hkm.le.trans hmT
          have heq_om : ∀ s y, ∫⁻ om, ENNReal.ofReal ((Hdisc (s, y) om - HZdisc (s, y) om) ^ 2) ∂μ =
              ∫⁻ om, ENNReal.ofReal
                (trotterWalshIntegrand T α lam N m.val D x (s, y) om ^ 2) ∂μ := fun s y ↦
            lintegral_congr_ae (hae_sub_eq.mono fun om hom ↦ by dsimp only; rw [hom (s, y)])
          simp_rw [heq_om]
          have hstep := trotterWalshIntegrand_step_le (lam := lam) hα hT hmT hkm
            ((hU_m_amb k hkT).sub (hZgrid_m k)) x hw_nn
            (mul_nonneg hM_nn (Real.exp_pos _).le) (S_y := Set.univ)
            (fun _ _ y' _ ↦ ⟨hD_lp k hkT y', hD_M_bd k hkT y'⟩)
          simpa only [Measure.restrict_univ] using hstep
        have hsum_le : ∑ k ∈ Finset.range m.val,
              ∫⁻ s in Ioc (trotterTime T N k) (trotterTime T N (k + 1)), ∫⁻ y : ℝ, ∫⁻ om,
                ENNReal.ofReal ((Hdisc (s, y) om - HZdisc (s, y) om) ^ 2) ∂μ ≤
            ENNReal.ofReal (∑ k ∈ Finset.range m.val,
              lam ^ 2 * (M * Real.exp (β₁ * trotterTime T N k)) * K_w *
                Real.exp (w * |x|) * (Δt / √(trotterTime T N m.val - trotterTime T N k))) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
          exact Finset.sum_le_sum hterm
        calc ENNReal.ofReal (Real.exp (-β₁ * trotterTime T N m.val - w * |x|)) * _
            ≤ ENNReal.ofReal (Real.exp (-β₁ * trotterTime T N m.val - w * |x|)) *
                ENNReal.ofReal (∑ k ∈ Finset.range m.val,
                  lam ^ 2 * (M * Real.exp (β₁ * trotterTime T N k)) * K_w *
                    Real.exp (w * |x|) * (Δt / √(trotterTime T N m.val - trotterTime T N k))) :=
              mul_le_mul_of_nonneg_left hsum_le zero_le
          _ = ENNReal.ofReal (Real.exp (-β₁ * trotterTime T N m.val - w * |x|) *
                ∑ k ∈ Finset.range m.val,
                  lam ^ 2 * (M * Real.exp (β₁ * trotterTime T N k)) * K_w *
                    Real.exp (w * |x|) * (Δt / √(trotterTime T N m.val - trotterTime T N k))) :=
              (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
          _ ≤ ENNReal.ofReal (M * (lam ^ 2 * K_w * (5 / √β₁))) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [Finset.mul_sum]
              have hterm_eq : ∑ k ∈ Finset.range m.val,
                  Real.exp (-β₁ * trotterTime T N m.val - w * |x|) *
                    (lam ^ 2 * (M * Real.exp (β₁ * trotterTime T N k)) * K_w *
                      Real.exp (w * |x|) * (Δt / √(trotterTime T N m.val - trotterTime T N k))) =
                  (M * (lam ^ 2 * K_w)) * ∑ k ∈ Finset.range m.val,
                    Δt * (Real.exp (-β₁ * (trotterTime T N m.val - trotterTime T N k)) /
                      √(trotterTime T N m.val - trotterTime T N k)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hexp : Real.exp (-β₁ * trotterTime T N m.val - w * |x|) *
                    Real.exp (β₁ * trotterTime T N k) * Real.exp (w * |x|) =
                    Real.exp (-β₁ * (trotterTime T N m.val - trotterTime T N k)) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                calc _ = (M * (lam ^ 2 * K_w)) *
                      ((Real.exp (-β₁ * trotterTime T N m.val - w * |x|) *
                        Real.exp (β₁ * trotterTime T N k) * Real.exp (w * |x|)) *
                        (Δt / √(trotterTime T N m.val - trotterTime T N k))) := by ring
                  _ = _ := by rw [hexp]; ring
              rw [hterm_eq]
              have hreindex : ∑ k ∈ Finset.range m.val,
                    Δt * (Real.exp (-β₁ * (trotterTime T N m.val - trotterTime T N k)) /
                      √(trotterTime T N m.val - trotterTime T N k)) =
                  ∑ r ∈ Finset.Icc 1 m.val,
                    Δt * (Real.exp (-β₁ * ((r : ℝ) * Δt)) / √((r : ℝ) * Δt)) := by
                refine Finset.sum_bij (fun k _ ↦ m.val - k)
                  (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega,
                    Nat.sub_le _ _⟩)
                  (fun k₁ hk₁ k₂ hk₂ heq ↦ by
                    have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
                  (fun r hr ↦ ⟨m.val - r, Finset.mem_range.mpr (by
                    rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩; omega), by
                    rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩; omega⟩)
                  (fun k hk ↦ by rw [trotterTime_sub N m.val k (Finset.mem_range.mp hk).le])
              rw [hreindex]
              calc (M * (lam ^ 2 * K_w)) * ∑ r ∈ Finset.Icc 1 m.val,
                    Δt * (Real.exp (-β₁ * ((r : ℝ) * Δt)) / √((r : ℝ) * Δt))
                  ≤ (M * (lam ^ 2 * K_w)) * (5 / √β₁) :=
                    mul_le_mul_of_nonneg_left
                      (trotter_riemann_sum_exp_inv_sqrt_le hdt_pos hβ₁_pos m.val) (by positivity)
                _ = M * (lam ^ 2 * K_w * (5 / √β₁)) := by ring
      -- Combine all three pieces
      have hJ_wt_enn : ENNReal.ofReal (Real.exp (-β₁ * trotterTime T N m.val - w * |x|) *
            ∫ om, (J Hdisc om - J Hcont om) ^ 2 ∂μ) ≤
          ENNReal.ofReal (2 * M * (lam ^ 2 * K_w * (5 / √β₁)) + 2 * η) := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hJ_isom]
        calc _ ≤ ENNReal.ofReal (Real.exp (-β₁ * trotterTime T N m.val - w * |x|)) *
              (2 * (∫⁻ p, ENNReal.ofReal ((Hdisc p.1 p.2 - HZdisc p.1 p.2) ^ 2)
                  ∂(posHalfLineSpaceTimeMeasure.prod μ)) +
                2 * (∫⁻ p, ENNReal.ofReal ((HZdisc p.1 p.2 - Hcont p.1 p.2) ^ 2)
                  ∂(posHalfLineSpaceTimeMeasure.prod μ))) :=
              mul_le_mul_of_nonneg_left hsplit_lint zero_le
          _ = 2 * (ENNReal.ofReal (Real.exp (-β₁ * trotterTime T N m.val - w * |x|)) *
                ∫⁻ p, ENNReal.ofReal ((Hdisc p.1 p.2 - HZdisc p.1 p.2) ^ 2)
                  ∂(posHalfLineSpaceTimeMeasure.prod μ)) +
              2 * (ENNReal.ofReal (Real.exp (-β₁ * trotterTime T N m.val - w * |x|)) *
                ∫⁻ p, ENNReal.ofReal ((HZdisc p.1 p.2 - Hcont p.1 p.2) ^ 2)
                  ∂(posHalfLineSpaceTimeMeasure.prod μ)) := by rw [mul_add]; ring
          _ ≤ 2 * ENNReal.ofReal (M * (lam ^ 2 * K_w * (5 / √β₁))) + 2 * ENNReal.ofReal η :=
              add_le_add (mul_le_mul_of_nonneg_left hdisc_diff_bd zero_le)
                (mul_le_mul_of_nonneg_left (herr m.val hmT hm_pos x) zero_le)
          _ = ENNReal.ofReal (2 * M * (lam ^ 2 * K_w * (5 / √β₁)) + 2 * η) := by
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
                ← ENNReal.ofReal_mul zero_le_two,
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      have hJ_wt : Real.exp (-β₁ * trotterTime T N m.val - w * |x|) *
            ∫ om, (J Hdisc om - J Hcont om) ^ 2 ∂μ ≤
          2 * M * (lam ^ 2 * K_w * (5 / √β₁)) + 2 * η :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hJ_wt_enn
      have hRem_wt : Real.exp (-β₁ * trotterTime T N m.val - w * |x|) *
            ∫ om, Rem om ^ 2 ∂μ ≤ Crem * trotterSigmaSq lam T N := by
        have hexp_le :
            Real.exp (-β₁ * trotterTime T N m.val - w * |x|) * Real.exp (c₀ * |x|) ≤ 1 := by
          rw [← Real.exp_add]
          refine Real.exp_le_one_iff.mpr ?_
          have h1 : 0 ≤ β₁ * trotterTime T N m.val := mul_nonneg hβ₁_pos.le
            (trotterTime_nonneg hT N m.val)
          have h2 : c₀ * |x| ≤ w * |x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
          linarith
        calc _ ≤ Real.exp (-β₁ * trotterTime T N m.val - w * |x|) *
              (Crem * trotterSigmaSq lam T N * Real.exp (c₀ * |x|)) :=
              mul_le_mul_of_nonneg_left hRem_bd (Real.exp_pos _).le
          _ = (Crem * trotterSigmaSq lam T N) *
                (Real.exp (-β₁ * trotterTime T N m.val - w * |x|) * Real.exp (c₀ * |x|)) := by ring
          _ ≤ (Crem * trotterSigmaSq lam T N) * 1 :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = Crem * trotterSigmaSq lam T N := mul_one _
      have hcoef : 4 * (lam ^ 2 * K_w * (5 / √β₁)) ≤ (1 / 2 : ℝ) := by
        rw [hβ₁_sqrt]
        have hpos : (0 : ℝ) < 40 * lam ^ 2 * K_w + 1 := by positivity
        rw [show 4 * (lam ^ 2 * K_w * (5 / (40 * lam ^ 2 * K_w + 1))) =
          (20 * lam ^ 2 * K_w) / (40 * lam ^ 2 * K_w + 1) by ring, div_le_iff₀ hpos]
        linarith
      dsimp only [val]
      calc Real.exp (-β₁ * trotterTime T N m.val - w * |x|) * ∫ om, D m.val (om, x) ^ 2 ∂μ
          ≤ Real.exp (-β₁ * trotterTime T N m.val - w * |x|) *
              (2 * (∫ om, (J Hdisc om - J Hcont om) ^ 2 ∂μ) + 2 * ∫ om, Rem om ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_left hD_split (Real.exp_pos _).le
        _ = 2 * (Real.exp (-β₁ * trotterTime T N m.val - w * |x|) *
              ∫ om, (J Hdisc om - J Hcont om) ^ 2 ∂μ) +
            2 * (Real.exp (-β₁ * trotterTime T N m.val - w * |x|) * ∫ om, Rem om ^ 2 ∂μ) := by ring
        _ ≤ 2 * (2 * M * (lam ^ 2 * K_w * (5 / √β₁)) + 2 * η) +
              2 * (Crem * trotterSigmaSq lam T N) := by linarith
        _ = (4 * (lam ^ 2 * K_w * (5 / √β₁))) * M + 4 * η +
              2 * Crem * trotterSigmaSq lam T N := by ring
        _ ≤ (1 / 2 : ℝ) * M + 4 * η + 2 * Crem * trotterSigmaSq lam T N := by
            have := mul_le_mul_of_nonneg_right hcoef hM_nn; linarith
  have hM_le : M ≤ (1 / 2 : ℝ) * M + 4 * η + 2 * Crem * trotterSigmaSq lam T N :=
    csSup_le hS_ne fun r ⟨m, x, hr⟩ ↦ hr ▸ hstep_all m x
  intro m hm x
  have h1 := hval_le_M ⟨m, Nat.lt_succ_of_le hm⟩ x
  dsimp only [val, D, Zgrid] at h1
  linarith

private lemma add_sq_le_weighted {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + r) * a ^ 2 + (1 + r⁻¹) * b ^ 2 := by
  have h0 : 0 ≤ (r * a - b) ^ 2 := sq_nonneg _
  have hid : r * ((1 + r) * a ^ 2 + (1 + r⁻¹) * b ^ 2 - (a + b) ^ 2) = (r * a - b) ^ 2 := by
    field_simp [hr.ne']; ring
  have hnn : 0 ≤ (1 + r) * a ^ 2 + (1 + r⁻¹) * b ^ 2 - (a + b) ^ 2 :=
    nonneg_of_mul_nonneg_right (hid.symm ▸ h0) hr
  linarith

private lemma dyadic_time_mem {T : ℝ} (hT : 0 < T) (q p : ℕ) (hp : p ≤ 2 ^ q) :
    (p : ℝ) / (2 : ℝ) ^ q * T ∈ Icc (0 : ℝ) T := by
  refine ⟨by positivity, ?_⟩
  have h1 : (p : ℝ) / (2 : ℝ) ^ q ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hp
  calc (p : ℝ) / (2 : ℝ) ^ q * T ≤ 1 * T := mul_le_mul_of_nonneg_right h1 hT.le
    _ = T := one_mul T

private lemma tendsto_dyadic_time {T : ℝ} (hT : 0 < T) (t : Icc (0 : ℝ) T) :
    let p : ℕ → ℕ := fun n ↦ min (2 ^ n) ⌊(t.val / T) * (2 : ℝ) ^ n⌋₊
    let tn : ℕ → Icc (0 : ℝ) T := fun n ↦
      ⟨(p n : ℝ) / (2 : ℝ) ^ n * T, dyadic_time_mem hT n (p n) (min_le_left _ _)⟩
    Tendsto tn atTop (𝓝 t) := by
  intro p tn
  rw [tendsto_subtype_rng, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (T / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have ht01 : 0 ≤ t.val / T ∧ t.val / T ≤ 1 :=
    ⟨div_nonneg t.property.1 hT.le, (div_le_one hT).mpr t.property.2⟩
  have hu_nn : 0 ≤ (t.val / T) * (2 : ℝ) ^ n := mul_nonneg ht01.1 hpos2.le
  have hu_le : (t.val / T) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by
    calc (t.val / T) * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right ht01.2 hpos2.le
      _ = (2 : ℝ) ^ n := one_mul _
  have hp_le : p n = ⌊(t.val / T) * (2 : ℝ) ^ n⌋₊ := by
    refine min_eq_right (Nat.floor_le_of_le ?_)
    exact_mod_cast hu_le
  have hfl_le : (p n : ℝ) ≤ (t.val / T) * (2 : ℝ) ^ n := by
    rw [hp_le]; exact Nat.floor_le hu_nn
  have hfl_gt : (t.val / T) * (2 : ℝ) ^ n - 1 < (p n : ℝ) := by
    rw [hp_le]; linarith [Nat.lt_floor_add_one ((t.val / T) * (2 : ℝ) ^ n)]
  have hlo : (tn n).val ≤ t.val := by
    change (p n : ℝ) / (2 : ℝ) ^ n * T ≤ t.val
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos2]
    have h1 := mul_le_mul_of_nonneg_right hfl_le hT.le
    calc (p n : ℝ) * T ≤ (t.val / T) * (2 : ℝ) ^ n * T := h1
      _ = t.val * (2 : ℝ) ^ n := by field_simp [hT.ne']
  have hhi : t.val - (tn n).val < T / (2 : ℝ) ^ n := by
    change t.val - (p n : ℝ) / (2 : ℝ) ^ n * T < T / (2 : ℝ) ^ n
    have h1 : (t.val / T) * (2 : ℝ) ^ n - (p n : ℝ) < 1 := by linarith
    have h2 : (t.val / T - (p n : ℝ) / (2 : ℝ) ^ n) < 1 / (2 : ℝ) ^ n := by
      calc t.val / T - (p n : ℝ) / (2 : ℝ) ^ n
          = ((t.val / T) * (2 : ℝ) ^ n - (p n : ℝ)) / (2 : ℝ) ^ n := by field_simp [hpos2.ne']
        _ < 1 / (2 : ℝ) ^ n := div_lt_div_of_pos_right h1 hpos2
    have h3 := mul_lt_mul_of_pos_right h2 hT
    calc t.val - (p n : ℝ) / (2 : ℝ) ^ n * T
        = (t.val / T - (p n : ℝ) / (2 : ℝ) ^ n) * T := by field_simp [hT.ne']
      _ < 1 / (2 : ℝ) ^ n * T := h3
      _ = T / (2 : ℝ) ^ n := by ring
  have h2n_gt : T / ε < (2 : ℝ) ^ n := by
    have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    linarith
  have hTdiv : T / (2 : ℝ) ^ n < ε := by
    rw [div_lt_iff₀ hpos2]
    have h1 := (div_lt_iff₀ hε).mp h2n_gt
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub]
  exact hhi.trans hTdiv

/-- Nonnegativity and propagated second-moment growth bound for any random-initial mild SHE
solution whose initial profile is a.s. nonnegative with $\mathbb{E}[Z(0, y)^2] \le C_0 e^{c_0 |y|}$.
-/
public theorem randomInitMildShe_nonneg_and_bound {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsRandomInitMildSheSolution μ ℱ T J α lam Z)
    {C₀ c₀ : ℝ} (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀)
    (hZ₀_bd : ∀ y : ℝ, MemLp (fun om ↦ Z om ⟨0, ⟨le_rfl, hT.le⟩⟩ y) 2 μ ∧
      ∫ om, Z om ⟨0, ⟨le_rfl, hT.le⟩⟩ y ^ 2 ∂μ ≤ C₀ * Real.exp (c₀ * |y|))
    (hZ₀_nn : ∀ y : ℝ, ∀ᵐ om ∂μ, 0 ≤ Z om ⟨0, ⟨le_rfl, hT.le⟩⟩ y) :
    (∀ᵐ om ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ Z om t x) ∧
    ∃ B ≥ (0 : ℝ), ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      ∫ om, Z om t x ^ 2 ∂μ ≤ B * Real.exp (c₀ * |x|) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨C, hC, c', hc', hZ_bd'⟩ := hZ.growth
  let c : ℝ := max c' c₀
  have hc : 0 ≤ c := le_trans hc' (le_max_left _ _)
  have hc₀_le : c₀ ≤ c := le_max_right _ _
  have hZ_bd : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun om ↦ Z om t x) 2 μ ∧
      ∫ om, Z om t x ^ 2 ∂μ ≤ C * Real.exp (c * |x|) := fun t x ↦
    ⟨(hZ_bd' t x).1, (hZ_bd' t x).2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg x))) hC)⟩
  let t0 : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  obtain ⟨U₀, hU₀_m, hU₀_nn, hU₀_eq, hU₀_bd⟩ :=
    exists_jointlyMeasurable_nonneg_init (Z₀ := fun om ↦ Z om t0)
      (hZ.adapted t0) hZ₀_bd hZ₀_nn
  obtain ⟨Cunif, Crem, hCunif, hCrem, hTrot⟩ :=
    exists_trotterSplitting hα hT hC₀ hc₀ hJ hU₀_m hU₀_nn hU₀_bd
  let K_w : ℝ := Real.exp ((c + 1) ^ 2 * α * T / 4) / √(Real.pi * α)
  let β₁ : ℝ := (40 * lam ^ 2 * K_w + 1) ^ 2
  have hβ₁_pos : 0 < β₁ := by positivity
  -- Core dyadic approximation: arbitrary L² precision by a nonnegative random variable
  -- with second moment ≤ Cunif * exp(c₀ * |x|).
  have happrox : ∀ (q p : ℕ) (hp : p ≤ 2 ^ q) (x : ℝ) {δ : ℝ} (_hδ : 0 < δ),
      let tpq : Icc (0 : ℝ) T := ⟨(p : ℝ) / (2 : ℝ) ^ q * T, dyadic_time_mem hT q p hp⟩
      ∃ V : Ω → ℝ, (∀ om, 0 ≤ V om) ∧ MemLp V 2 μ ∧
        ∫ om, V om ^ 2 ∂μ ≤ Cunif * Real.exp (c₀ * |x|) ∧
        ∫ om, (V om - Z om tpq x) ^ 2 ∂μ ≤ δ := by
    intro q p hp x δ hδ tpq
    let w_inv : ℝ := Real.exp (β₁ * T + (c + 1) * |x|)
    have hwinv_pos : 0 < w_inv := Real.exp_pos _
    let η : ℝ := δ / (16 * w_inv)
    have hη_pos : 0 < η := by positivity
    obtain ⟨N₀, hN₀⟩ := trotter_hzdisc_err_small hα hT hJ hZ hC hc hZ_bd hβ₁_pos hη_pos
    let γ_req : ℝ := min 1 (δ / (8 * (Crem + 1) * w_inv))
    have hγ_pos : 0 < γ_req := lt_min zero_lt_one (by positivity)
    let M_req : ℕ := max N₀ ⌈T * ((lam ^ 2 + 1) / γ_req) ^ 2⌉₊
    let n : ℕ := max (max q 1) (M_req + 1)
    have hqn : q ≤ n := le_trans (le_max_left q 1) (le_max_left _ _)
    have h1n : 1 ≤ n := le_trans (le_max_right q 1) (le_max_left _ _)
    have hM_lt : M_req < n := lt_of_lt_of_le (Nat.lt_succ_self M_req) (le_max_right _ _)
    let N : ℕ := 2 ^ n - 1
    have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have hN1 : N + 1 = 2 ^ n := Nat.sub_add_cancel h2n_pos
    have hN_ge : N₀ ≤ N := by
      have h1 : n < 2 ^ n := Nat.lt_two_pow_self
      have : N₀ ≤ M_req := le_max_left _ _
      omega
    have hN1_ge_req : T * ((lam ^ 2 + 1) / γ_req) ^ 2 ≤ (N : ℝ) + 1 := by
      have hceil : ⌈T * ((lam ^ 2 + 1) / γ_req) ^ 2⌉₊ ≤ M_req := le_max_right _ _
      have hlt : n < 2 ^ n := Nat.lt_two_pow_self
      have hnat : ⌈T * ((lam ^ 2 + 1) / γ_req) ^ 2⌉₊ ≤ N + 1 := by omega
      have hr : (⌈T * ((lam ^ 2 + 1) / γ_req) ^ 2⌉₊ : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast hnat
      exact (Nat.le_ceil _).trans hr
    have hh_le : trotterH T N ≤ γ_req / (lam ^ 2 + 1) := by
      have hsq : trotterDt T N ≤ (γ_req / (lam ^ 2 + 1)) ^ 2 := by
        rw [trotterDt_def, div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
        have h1 : T ≤ ((N : ℝ) + 1) * (γ_req / (lam ^ 2 + 1)) ^ 2 := by
          have h2 : T * ((lam ^ 2 + 1) / γ_req) ^ 2 * (γ_req / (lam ^ 2 + 1)) ^ 2 = T := by
            have hne1 : lam ^ 2 + 1 ≠ 0 := by positivity
            have hne2 : γ_req ≠ 0 := hγ_pos.ne'
            field_simp [hne1, hne2]
          calc T = T * ((lam ^ 2 + 1) / γ_req) ^ 2 * (γ_req / (lam ^ 2 + 1)) ^ 2 := h2.symm
            _ ≤ ((N : ℝ) + 1) * (γ_req / (lam ^ 2 + 1)) ^ 2 :=
                mul_le_mul_of_nonneg_right hN1_ge_req (sq_nonneg _)
        linarith
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hσ_le : trotterSigmaSq lam T N ≤ γ_req := by
      rw [trotterSigmaSq_def]
      calc lam ^ 2 * trotterH T N
          ≤ (lam ^ 2 + 1) * (γ_req / (lam ^ 2 + 1)) :=
            mul_le_mul (by linarith) hh_le (trotterH_pos hT N).le (by positivity)
        _ = γ_req := by field_simp [show lam ^ 2 + 1 ≠ 0 by positivity]
    obtain ⟨U, hU_m, hU_nn, hU0, hU_bd, hU_eq⟩ :=
      hTrot N (hσ_le.trans (min_le_left _ _))
    have hdiff := trotter_weighted_diff_le hα hT hJ hZ hC hc hc₀_le hCunif hCrem hZ_bd
      hU₀_eq hU_m hU0 hU_bd hU_eq hη_pos (fun m hmT hm_pos x' ↦ hN₀ N hN_ge m hmT hm_pos x')
    let m : ℕ := p * 2 ^ (n - q)
    have hmT : m ≤ N + 1 := by
      rw [hN1]
      calc p * 2 ^ (n - q) ≤ 2 ^ q * 2 ^ (n - q) := Nat.mul_le_mul_right _ hp
        _ = 2 ^ (q + (n - q)) := (pow_add 2 q (n - q)).symm
        _ = 2 ^ n := by rw [Nat.add_sub_cancel' hqn]
    have htm_eq : trotterTime T N m = tpq.val := by
      rw [trotterTime_def, trotterDt_def]
      have hN1_r : (N : ℝ) + 1 = (2 : ℝ) ^ n := by exact_mod_cast hN1
      have hpow : (2 : ℝ) ^ q * (2 : ℝ) ^ (n - q) = (2 : ℝ) ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hqn]
      change ((p * 2 ^ (n - q) : ℕ) : ℝ) * (T / ((N : ℝ) + 1)) = (p : ℝ) / (2 : ℝ) ^ q * T
      rw [hN1_r, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h2q_ne : (2 : ℝ) ^ q ≠ 0 := by positivity
      rw [← hpow]
      field_simp [h2q_ne, show (2 : ℝ) ^ (n - q) ≠ 0 by positivity]
    have hidx_eq : trotterIdxTime hT N m = tpq := Subtype.ext (by
      rw [trotterIdxTime_val hT hmT, htm_eq])
    have hbd_m := hdiff m hmT x
    rw [hidx_eq] at hbd_m
    have hrem_le : 4 * Crem * trotterSigmaSq lam T N ≤ δ / (2 * w_inv) := by
      have hσ2 : trotterSigmaSq lam T N ≤ δ / (8 * (Crem + 1) * w_inv) :=
        hσ_le.trans (min_le_right _ _)
      calc 4 * Crem * trotterSigmaSq lam T N
          ≤ 4 * (Crem + 1) * (δ / (8 * (Crem + 1) * w_inv)) :=
            mul_le_mul (by linarith) hσ2
              (by rw [trotterSigmaSq_def]; exact mul_nonneg (sq_nonneg _) (trotterH_pos hT N).le)
              (by positivity)
        _ = δ / (2 * w_inv) := by
            field_simp [show Crem + 1 ≠ 0 by positivity, hwinv_pos.ne']; ring
    have h8η : 8 * η = δ / (2 * w_inv) := by
      dsimp only [η]; field_simp [hwinv_pos.ne']; ring
    have hwt_le : Real.exp (β₁ * trotterTime T N m + (c + 1) * |x|) ≤ w_inv := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (trotterTime_le_T hT hmT) hβ₁_pos.le
      linarith
    have hL2 : ∫ om, (U m (om, x) - Z om tpq x) ^ 2 ∂μ ≤ δ := by
      have hcancel : Real.exp (β₁ * trotterTime T N m + (c + 1) * |x|) *
          Real.exp (-β₁ * trotterTime T N m - (c + 1) * |x|) = 1 := by
        rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
      have hsum_δ : δ / (2 * w_inv) + δ / (2 * w_inv) = δ / w_inv := by ring
      calc ∫ om, (U m (om, x) - Z om tpq x) ^ 2 ∂μ
          = Real.exp (β₁ * trotterTime T N m + (c + 1) * |x|) *
              (Real.exp (-β₁ * trotterTime T N m - (c + 1) * |x|) *
                ∫ om, (U m (om, x) - Z om tpq x) ^ 2 ∂μ) := by
              rw [← mul_assoc, hcancel, one_mul]
        _ ≤ w_inv * (δ / w_inv) :=
              mul_le_mul hwt_le (by linarith)
                (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _))
                hwinv_pos.le
        _ = δ := by field_simp [hwinv_pos.ne']
    exact ⟨fun om ↦ U m (om, x), fun om ↦ hU_nn m hmT (om, x),
      (hU_bd m hmT x).1, (hU_bd m hmT x).2, hL2⟩
  -- 1. Dyadic a.s. nonnegativity and second-moment bound
  have hdyad_nn : ∀ (q : ℕ) (p : Fin (2 ^ q + 1)) (x : ℝ),
      let tpq : Icc (0 : ℝ) T :=
        ⟨(p.val : ℝ) / (2 : ℝ) ^ q * T, dyadic_time_mem hT q p.val (Nat.lt_succ_iff.mp p.isLt)⟩
      ∀ᵐ om ∂μ, 0 ≤ Z om tpq x := by
    intro q p x tpq
    let f : Ω → ℝ := fun om ↦ max (-Z om tpq x) 0
    have hf_meas : AEStronglyMeasurable f μ :=
      ((hZ_bd tpq x).1.aestronglyMeasurable.neg).sup aestronglyMeasurable_const
    have hf_sq_int : Integrable (fun om ↦ f om ^ 2) μ := by
      refine (hZ_bd tpq x).1.integrable_sq.mono' (hf_meas.pow 2) (.of_forall fun om ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases h : Z om tpq x ≤ 0
      · simp [f, max_eq_left (neg_nonneg.mpr h)]
      · simp [f, max_eq_right (neg_nonpos.mpr (le_of_not_ge h)), sq_nonneg]
    have hint_le : ∀ δ > 0, ∫ om, f om ^ 2 ∂μ ≤ δ := fun δ hδ ↦ by
      obtain ⟨V, hV_nn, hV_lp, _, hV_diff⟩ := happrox q p.val (Nat.lt_succ_iff.mp p.isLt) x hδ
      have hpt : ∀ om, f om ^ 2 ≤ (V om - Z om tpq x) ^ 2 := fun om ↦ by
        have hf_nn : 0 ≤ f om := le_max_right _ _
        have hle : f om ≤ |V om - Z om tpq x| := by
          refine max_le ?_ (abs_nonneg _)
          calc -Z om tpq x ≤ V om - Z om tpq x := by linarith [hV_nn om]
            _ ≤ |V om - Z om tpq x| := le_abs_self _
        calc f om ^ 2 ≤ |V om - Z om tpq x| ^ 2 := pow_le_pow_left₀ hf_nn hle 2
          _ = (V om - Z om tpq x) ^ 2 := sq_abs _
      exact (integral_mono hf_sq_int (hV_lp.sub (hZ_bd tpq x).1).integrable_sq hpt).trans hV_diff
    have hint_zero : ∫ om, f om ^ 2 ∂μ = 0 := le_antisymm
      (le_of_forall_pos_le_add fun δ hδ ↦ by simpa using hint_le δ hδ)
      (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae0 : (fun om ↦ f om ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf_sq_int).mp hint_zero
    filter_upwards [hae0] with om hom
    have h0 : f om = 0 := sq_eq_zero_iff.mp hom
    have : -Z om tpq x ≤ 0 := (le_max_left (-Z om tpq x) 0).trans_eq h0
    linarith
  have hdyad_bd : ∀ (q : ℕ) (p : Fin (2 ^ q + 1)) (x : ℝ),
      let tpq : Icc (0 : ℝ) T :=
        ⟨(p.val : ℝ) / (2 : ℝ) ^ q * T, dyadic_time_mem hT q p.val (Nat.lt_succ_iff.mp p.isLt)⟩
      ∫ om, Z om tpq x ^ 2 ∂μ ≤ Cunif * Real.exp (c₀ * |x|) := by
    intro q p x tpq
    set A : ℝ := Cunif * Real.exp (c₀ * |x|)
    have hA_nn : 0 ≤ A := by positivity
    refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
    let r : ℝ := γ / (2 * (A + 1))
    have hr_pos : 0 < r := by positivity
    let δ : ℝ := γ / (2 * (1 + r⁻¹))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨V, _, hV_lp, hV_bd, hV_diff⟩ := happrox q p.val (Nat.lt_succ_iff.mp p.isLt) x hδ_pos
    have hint1 : Integrable (fun om ↦ (1 + r) * V om ^ 2) μ := hV_lp.integrable_sq.const_mul _
    have hint2 : Integrable (fun om ↦ (1 + r⁻¹) * (V om - Z om tpq x) ^ 2) μ :=
      (hV_lp.sub (hZ_bd tpq x).1).integrable_sq.const_mul _
    have hmono : ∫ om, Z om tpq x ^ 2 ∂μ ≤
        ∫ om, ((1 + r) * V om ^ 2 + (1 + r⁻¹) * (V om - Z om tpq x) ^ 2) ∂μ :=
      integral_mono (hZ_bd tpq x).1.integrable_sq (hint1.add hint2) fun om ↦ by
        have h1 := add_sq_le_weighted hr_pos (V om) (Z om tpq x - V om)
        have h2 : V om + (Z om tpq x - V om) = Z om tpq x := by ring
        have h3 : (Z om tpq x - V om) ^ 2 = (V om - Z om tpq x) ^ 2 := by ring
        rwa [h2, h3] at h1
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hmono
    have hrA : r * A ≤ γ / 2 := by
      calc r * A ≤ r * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
        _ = γ / 2 := by dsimp only [r]; field_simp [show A + 1 ≠ 0 by positivity]
    have hδr : (1 + r⁻¹) * δ = γ / 2 := by
      dsimp only [δ]; field_simp [show 1 + r⁻¹ ≠ 0 by positivity]
    have hterm1 : (1 + r) * ∫ om, V om ^ 2 ∂μ ≤ A + γ / 2 := by
      calc (1 + r) * ∫ om, V om ^ 2 ∂μ ≤ (1 + r) * A :=
            mul_le_mul_of_nonneg_left hV_bd (by positivity)
        _ = A + r * A := by ring
        _ ≤ A + γ / 2 := by linarith
    have hterm2 : (1 + r⁻¹) * ∫ om, (V om - Z om tpq x) ^ 2 ∂μ ≤ γ / 2 := by
      calc (1 + r⁻¹) * ∫ om, (V om - Z om tpq x) ^ 2 ∂μ ≤ (1 + r⁻¹) * δ :=
            mul_le_mul_of_nonneg_left hV_diff (by positivity)
        _ = γ / 2 := hδr
    linarith
  -- 2. Extend nonnegativity to all (t, x) by continuity, and moment bound by Fatou
  refine ⟨?_, ⟨Cunif, hCunif, ?_⟩⟩
  · have hae_all : ∀ᵐ om ∂μ, ∀ (q : ℕ) (p : Fin (2 ^ q + 1)) (r : ℚ),
        0 ≤ Z om ⟨(p.val : ℝ) / (2 : ℝ) ^ q * T,
          dyadic_time_mem hT q p.val (Nat.lt_succ_iff.mp p.isLt)⟩ (r : ℝ) := by
      rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro p; rw [ae_all_iff]; intro r
      exact hdyad_nn q p (r : ℝ)
    filter_upwards [hae_all] with om hom t x
    have hdyad_x : ∀ (q : ℕ) (p : Fin (2 ^ q + 1)),
        0 ≤ Z om ⟨(p.val : ℝ) / (2 : ℝ) ^ q * T,
          dyadic_time_mem hT q p.val (Nat.lt_succ_iff.mp p.isLt)⟩ x := fun q p ↦ by
      let tpq : Icc (0 : ℝ) T :=
        ⟨(p.val : ℝ) / (2 : ℝ) ^ q * T, dyadic_time_mem hT q p.val (Nat.lt_succ_iff.mp p.isLt)⟩
      have hseq : ∀ n : ℕ, ∃ r : ℚ, x < (r : ℝ) ∧ (r : ℝ) < x + 1 / ((n : ℝ) + 1) := fun n ↦
        exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      choose r hr_lo hr_hi using hseq
      have hrtend : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hr_lo n))]
        have h1 : 1 / ((n : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 : 1 / ε < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have h3 := (div_lt_iff₀ hε).mp h2
          linarith
        linarith [hr_hi n]
      exact ge_of_tendsto (((Z om tpq).continuous.tendsto x).comp hrtend)
        (Eventually.of_forall fun n ↦ hom q p (r n))
    let p_seq : ℕ → ℕ := fun n ↦ min (2 ^ n) ⌊(t.val / T) * (2 : ℝ) ^ n⌋₊
    let tn : ℕ → Icc (0 : ℝ) T := fun n ↦
      ⟨(p_seq n : ℝ) / (2 : ℝ) ^ n * T, dyadic_time_mem hT n (p_seq n) (min_le_left _ _)⟩
    have htn_tend : Tendsto tn atTop (𝓝 t) := tendsto_dyadic_time hT t
    have hcont_t : Continuous (fun s : Icc (0 : ℝ) T ↦ Z om s x) :=
      (continuous_eval_const x).comp (Z om).continuous
    exact ge_of_tendsto ((hcont_t.tendsto t).comp htn_tend)
      (Eventually.of_forall fun n ↦ hdyad_x n ⟨p_seq n, Nat.lt_succ_of_le (min_le_left _ _)⟩)
  · intro t x
    let p_seq : ℕ → ℕ := fun n ↦ min (2 ^ n) ⌊(t.val / T) * (2 : ℝ) ^ n⌋₊
    let tn : ℕ → Icc (0 : ℝ) T := fun n ↦
      ⟨(p_seq n : ℝ) / (2 : ℝ) ^ n * T, dyadic_time_mem hT n (p_seq n) (min_le_left _ _)⟩
    have htn_tend : Tendsto tn atTop (𝓝 t) := tendsto_dyadic_time hT t
    have hfn_m : ∀ n, Measurable (fun om ↦ ENNReal.ofReal (Z om (tn n) x ^ 2)) := fun n ↦
      (((continuous_eval_const x).comp (continuous_eval_const (tn n))).measurable.comp
        hZ.measurable |>.pow_const 2).ennreal_ofReal
    have hlim_eq : ∀ om, ENNReal.ofReal (Z om t x ^ 2) =
        liminf (fun n ↦ ENNReal.ofReal (Z om (tn n) x ^ 2)) atTop := fun om ↦ by
      have hcont : Continuous (fun s : Icc (0 : ℝ) T ↦ ENNReal.ofReal (Z om s x ^ 2)) :=
        ENNReal.continuous_ofReal.comp
          (((continuous_eval_const x).comp (Z om).continuous).pow 2)
      exact ((hcont.tendsto t).comp htn_tend).liminf_eq.symm
    have hfatou : ∫⁻ om, ENNReal.ofReal (Z om t x ^ 2) ∂μ ≤
        ENNReal.ofReal (Cunif * Real.exp (c₀ * |x|)) := by
      calc ∫⁻ om, ENNReal.ofReal (Z om t x ^ 2) ∂μ
          = ∫⁻ om, liminf (fun n ↦ ENNReal.ofReal (Z om (tn n) x ^ 2)) atTop ∂μ := by
              simp_rw [hlim_eq]
        _ ≤ liminf (fun n ↦ ∫⁻ om, ENNReal.ofReal (Z om (tn n) x ^ 2) ∂μ) atTop :=
              lintegral_liminf_le hfn_m
        _ ≤ ENNReal.ofReal (Cunif * Real.exp (c₀ * |x|)) := by
              refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
              rw [← ofReal_integral_eq_lintegral_ofReal (hZ_bd (tn n) x).1.integrable_sq
                (.of_forall fun _ ↦ sq_nonneg _)]
              exact ENNReal.ofReal_le_ofReal
                (hdyad_bd n ⟨p_seq n, Nat.lt_succ_of_le (min_le_left _ _)⟩ x)
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ_bd t x).1.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfatou

/-- Every random-initial mild SHE solution with a.s. nonnegative initial profile is a.s.
nonnegative everywhere on $[0, T] \times \mathbb{R}$. -/
public theorem randomInitMildShe_nonneg {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsRandomInitMildSheSolution μ ℱ T J α lam Z)
    (hZ₀_nn : ∀ y : ℝ, ∀ᵐ om ∂μ, 0 ≤ Z om ⟨0, ⟨le_rfl, hT.le⟩⟩ y) :
    ∀ᵐ om ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ Z om t x := by
  obtain ⟨C, hC, c, hc, hbd⟩ := hZ.growth
  exact (randomInitMildShe_nonneg_and_bound hα hT hJ hZ hC hc
    (fun y ↦ hbd ⟨0, ⟨le_rfl, hT.le⟩⟩ y) hZ₀_nn).1

private lemma ae_integrable_lineHeatKernel_mul_randomInit {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T α : ℝ} (hα : 0 < α) (hT : 0 < T) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZm : Measurable Z) (hgrowth : HasExpGrowthBound μ T Z) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∀ᵐ om ∂μ, Integrable (fun y : ℝ ↦
      lineHeatKernel α t (x - y) * Z om ⟨0, ⟨le_rfl, hT.le⟩⟩ y) := by
  obtain ⟨C, hC, c, hc, hbd⟩ := hgrowth
  let t0 : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  have hZ0m : Measurable (fun p : Ω × ℝ ↦ Z p.1 t0 p.2) :=
    (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
      ((((continuous_eval_const t0).measurable.comp hZm).comp measurable_fst).prodMk measurable_snd)
  have hfm : Measurable (fun p : Ω × ℝ ↦ lineHeatKernel α t (x - p.2) * Z p.1 t0 p.2) :=
    ((measurable_lineHeatKernel_sub_const x).comp measurable_snd).mul hZ0m
  have hdom_int : Integrable (fun y : ℝ ↦
      lineHeatKernel α t (x - y) * (1 + C * Real.exp (c * |y|))) := by
    have h1 : Integrable (fun y : ℝ ↦ lineHeatKernel α t (x - y)) :=
      ((integrable_lineHeatKernel hα ht).comp_sub_right x).congr
        (.of_forall fun y ↦ by dsimp only; rw [← lineHeatKernel_neg, neg_sub])
    have h2 : Integrable (fun y : ℝ ↦ C * (lineHeatKernel α t (x - y) * Real.exp (c * |y|))) :=
      (integrable_lineHeatKernel_mul_exp_abs hα ht c x).const_mul C
    exact (h1.add h2).congr (.of_forall fun y ↦ by dsimp only [Pi.add_apply]; ring)
  have htot_lt : ∫⁻ om, ∫⁻ y : ℝ,
      ENNReal.ofReal |lineHeatKernel α t (x - y) * Z om t0 y| ∂volume ∂μ < ⊤ := by
    have hswap : (∫⁻ om, ∫⁻ y : ℝ,
          ENNReal.ofReal |lineHeatKernel α t (x - y) * Z om t0 y| ∂volume ∂μ) =
        ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal |lineHeatKernel α t (x - y) * Z om t0 y| ∂μ :=
      lintegral_lintegral_swap
        ((continuous_abs.measurable.comp hfm).ennreal_ofReal).aemeasurable
    rw [hswap]
    have hinner : ∀ y : ℝ,
        ∫⁻ om, ENNReal.ofReal |lineHeatKernel α t (x - y) * Z om t0 y| ∂μ ≤
        ENNReal.ofReal (lineHeatKernel α t (x - y) * (1 + C * Real.exp (c * |y|))) := fun y ↦ by
      have hKnn : 0 ≤ lineHeatKernel α t (x - y) := lineHeatKernel_nonneg _ _ _
      have habs : ∀ om, ENNReal.ofReal |lineHeatKernel α t (x - y) * Z om t0 y| =
          ENNReal.ofReal (lineHeatKernel α t (x - y)) * ENNReal.ofReal |Z om t0 y| := fun om ↦ by
        rw [abs_mul, abs_of_nonneg hKnn, ENNReal.ofReal_mul hKnn]
      simp_rw [habs]
      have hZy_m : Measurable (fun om ↦ ENNReal.ofReal |Z om t0 y|) :=
        (continuous_abs.measurable.comp
          (((continuous_eval_const y).comp (continuous_eval_const t0)).measurable.comp
            hZm)).ennreal_ofReal
      rw [lintegral_const_mul _ hZy_m, ENNReal.ofReal_mul hKnn]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hpt : ∀ om, ENNReal.ofReal |Z om t0 y| ≤
          ENNReal.ofReal (1 + Z om t0 y ^ 2) := fun om ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        have h0 : 0 ≤ (|Z om t0 y| - 1) ^ 2 := sq_nonneg _
        have hid : (|Z om t0 y| - 1) ^ 2 = Z om t0 y ^ 2 - 2 * |Z om t0 y| + 1 := by
          rw [sub_sq, sq_abs]; ring
        linarith [abs_nonneg (Z om t0 y)]
      have hint : Integrable (fun om ↦ 1 + Z om t0 y ^ 2) μ :=
        (integrable_const (1 : ℝ)).add (hbd t0 y).1.integrable_sq
      calc ∫⁻ om, ENNReal.ofReal |Z om t0 y| ∂μ
          ≤ ∫⁻ om, ENNReal.ofReal (1 + Z om t0 y ^ 2) ∂μ := lintegral_mono hpt
        _ = ENNReal.ofReal (∫ om, (1 + Z om t0 y ^ 2) ∂μ) :=
            (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)).symm
        _ ≤ ENNReal.ofReal (1 + C * Real.exp (c * |y|)) := by
            rw [integral_add (integrable_const (1 : ℝ)) (hbd t0 y).1.integrable_sq,
              integral_const, probReal_univ, smul_eq_mul, one_mul]
            exact ENNReal.ofReal_le_ofReal (by linarith [(hbd t0 y).2])
    calc ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal |lineHeatKernel α t (x - y) * Z om t0 y| ∂μ
        ≤ ∫⁻ y : ℝ, ENNReal.ofReal (lineHeatKernel α t (x - y) * (1 + C * Real.exp (c * |y|))) :=
          lintegral_mono hinner
      _ = ENNReal.ofReal (∫ y : ℝ, lineHeatKernel α t (x - y) * (1 + C * Real.exp (c * |y|))) :=
          (ofReal_integral_eq_lintegral_ofReal hdom_int
            (.of_forall fun y ↦ mul_nonneg (lineHeatKernel_nonneg _ _ _) (by positivity))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hm_outer : Measurable (fun om ↦ ∫⁻ y : ℝ,
      ENNReal.ofReal |lineHeatKernel α t (x - y) * Z om t0 y| ∂volume) :=
    Measurable.lintegral_prod_right' ((continuous_abs.measurable.comp hfm).ennreal_ofReal)
  filter_upwards [ae_lt_top hm_outer htot_lt.ne] with om hfin
  refine ⟨(hfm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (le_of_eq ?_) hfin
  refine lintegral_congr fun y ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs]

/-- The difference of two random-initial mild SHE solutions driven by the same Walsh integral
is again a random-initial mild SHE solution. -/
public theorem IsRandomInitMildSheSolution.sub {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsRandomInitMildSheSolution μ ℱ T J α lam Z₁)
    (hZ₂ : IsRandomInitMildSheSolution μ ℱ T J α lam Z₂) :
    IsRandomInitMildSheSolution μ ℱ T J α lam (fun om ↦ Z₁ om - Z₂ om) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ContinuousMap.measurable_iff_eval.mpr fun t ↦
      ContinuousMap.measurable_iff_eval.mpr fun x ↦ ?_
    exact (((continuous_eval_const x).comp (continuous_eval_const t)).measurable.comp
      hZ₁.measurable).sub
      (((continuous_eval_const x).comp (continuous_eval_const t)).measurable.comp hZ₂.measurable)
  · intro t x
    obtain ⟨Y₁, hY₁m, hY₁ae⟩ := hZ₁.adapted t x
    obtain ⟨Y₂, hY₂m, hY₂ae⟩ := hZ₂.adapted t x
    refine ⟨Y₁ - Y₂, hY₁m.sub hY₂m, ?_⟩
    filter_upwards [hY₁ae, hY₂ae] with om h1 h2
    exact congrArg₂ (· - ·) h1 h2
  · obtain ⟨C₁, hC₁, c₁, hc₁, hbd₁⟩ := hZ₁.growth
    obtain ⟨C₂, hC₂, c₂, hc₂, hbd₂⟩ := hZ₂.growth
    refine ⟨2 * (C₁ + C₂), by positivity, max c₁ c₂, le_trans hc₁ (le_max_left _ _), fun t x ↦ ?_⟩
    refine ⟨(hbd₁ t x).1.sub (hbd₂ t x).1, ?_⟩
    have hint1 : Integrable (fun om ↦ 2 * Z₁ om t x ^ 2) μ := (hbd₁ t x).1.integrable_sq.const_mul 2
    have hint2 : Integrable (fun om ↦ 2 * Z₂ om t x ^ 2) μ := (hbd₂ t x).1.integrable_sq.const_mul 2
    have hmono : ∫ om, (Z₁ om t x - Z₂ om t x) ^ 2 ∂μ ≤
        ∫ om, (2 * Z₁ om t x ^ 2 + 2 * Z₂ om t x ^ 2) ∂μ :=
      integral_mono ((hbd₁ t x).1.sub (hbd₂ t x).1).integrable_sq (hint1.add hint2) fun om ↦ by
        have h0 : 0 ≤ (Z₁ om t x + Z₂ om t x) ^ 2 := sq_nonneg _
        have hid : (Z₁ om t x - Z₂ om t x) ^ 2 + (Z₁ om t x + Z₂ om t x) ^ 2 =
            2 * Z₁ om t x ^ 2 + 2 * Z₂ om t x ^ 2 := by ring
        linarith
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hmono
    have he1 : Real.exp (c₁ * |x|) ≤ Real.exp (max c₁ c₂ * |x|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg x))
    have he2 : Real.exp (c₂ * |x|) ≤ Real.exp (max c₁ c₂ * |x|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg x))
    have hb1 : ∫ om, Z₁ om t x ^ 2 ∂μ ≤ C₁ * Real.exp (max c₁ c₂ * |x|) :=
      (hbd₁ t x).2.trans (mul_le_mul_of_nonneg_left he1 hC₁)
    have hb2 : ∫ om, Z₂ om t x ^ 2 ∂μ ≤ C₂ * Real.exp (max c₁ c₂ * |x|) :=
      (hbd₂ t x).2.trans (mul_le_mul_of_nonneg_left he2 hC₂)
    change ∫ om, (Z₁ om t x - Z₂ om t x) ^ 2 ∂μ ≤ _
    linarith
  · intro t ht x
    obtain ⟨hpred₁, hae₁⟩ := hZ₁.mild_eq t ht x
    obtain ⟨hpred₂, hae₂⟩ := hZ₂.mild_eq t ht x
    have hHeq : lineSheMildIntegrand α lam (fun om ↦ Z₁ om - Z₂ om) t x =
        lineSheMildIntegrand α lam Z₁ t x - lineSheMildIntegrand α lam Z₂ t x := by
      ext z om
      simp only [Pi.sub_apply, lineSheMildIntegrand_def]
      split_ifs
      · change lam * lineHeatKernel α (t.val - z.1) (x - z.2) * (Z₁ om _ z.2 - Z₂ om _ z.2) = _
        ring
      · ring
    have hpred_sub : IsLinePredictableWalshIntegrand μ ℱ T
        (lineSheMildIntegrand α lam (fun om ↦ Z₁ om - Z₂ om) t x) := by
      rw [hHeq]; exact hpred₁.sub hpred₂
    refine ⟨hpred_sub, ?_⟩
    have hJsub : J (lineSheMildIntegrand α lam (fun om ↦ Z₁ om - Z₂ om) t x) =ᵐ[μ]
        fun om ↦ J (lineSheMildIntegrand α lam Z₁ t x) om -
          J (lineSheMildIntegrand α lam Z₂ t x) om := by
      rw [hHeq]; exact hJ.map_sub hpred₁ hpred₂
    have hi1 := ae_integrable_lineHeatKernel_mul_randomInit hα hT hZ₁.measurable hZ₁.growth ht x
    have hi2 := ae_integrable_lineHeatKernel_mul_randomInit hα hT hZ₂.measurable hZ₂.growth ht x
    filter_upwards [hae₁, hae₂, hJsub, hi1, hi2] with om h1 h2 hJs hint1 hint2
    have hPsub : lineHeatPropagator α t.val
          (fun y ↦ Z₁ om ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩ y -
            Z₂ om ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩ y) x =
        lineHeatPropagator α t.val (Z₁ om ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩) x -
          lineHeatPropagator α t.val (Z₂ om ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩) x := by
      rw [lineHeatPropagator_def, lineHeatPropagator_def, lineHeatPropagator_def,
        ← integral_sub hint1 hint2]
      refine integral_congr_ae (.of_forall fun y ↦ by ring)
    change Z₁ om t x - Z₂ om t x =
      lineHeatPropagator α t.val ((Z₁ om -
          Z₂ om) ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩) x +
        J (lineSheMildIntegrand α lam (fun om ↦ Z₁ om - Z₂ om) t x) om
    have h1' : Z₁ om t x =
        lineHeatPropagator α t.val (Z₁ om ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩) x +
        J (lineSheMildIntegrand α lam Z₁ t x) om := h1
    have h2' : Z₂ om t x =
        lineHeatPropagator α t.val (Z₂ om ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩) x +
        J (lineSheMildIntegrand α lam Z₂ t x) om := h2
    have hJs' : J (lineSheMildIntegrand α lam (fun om ↦ Z₁ om - Z₂ om) t x) om =
        J (lineSheMildIntegrand α lam Z₁ t x) om - J (lineSheMildIntegrand α lam Z₂ t x) om := hJs
    have hPeq : lineHeatPropagator α t.val ((Z₁ om -
        Z₂ om) ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩) x =
        lineHeatPropagator α t.val (Z₁ om ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩) x -
          lineHeatPropagator α t.val (Z₂ om ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩) x :=
              hPsub
    linarith

/-- Multiplying a random-initial mild SHE solution by a bounded $\mathcal{F}_0$-measurable
random variable produces another random-initial mild SHE solution. -/
public theorem IsRandomInitMildSheSolution.mul_bdd_F0 {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsRandomInitMildSheSolution μ ℱ T J α lam Z)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ 0] Y) {M : ℝ} (hYbd : ∀ om, |Y om| ≤ M) :
    IsRandomInitMildSheSolution μ ℱ T J α lam (fun om ↦ Y om • Z om) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hYm_amb : Measurable Y := hYm.mono (ℱ.le 0) le_rfl
  have hYinf : MemLp Y ⊤ μ := memLp_top_of_bound hYm_amb.aestronglyMeasurable M
    (.of_forall fun om ↦ by simpa [Real.norm_eq_abs] using hYbd om)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ContinuousMap.measurable_iff_eval.mpr fun t ↦
      ContinuousMap.measurable_iff_eval.mpr fun x ↦ ?_
    exact hYm_amb.mul
      (((continuous_eval_const x).comp (continuous_eval_const t)).measurable.comp hZ.measurable)
  · intro t x
    obtain ⟨Yz, hYzm, hYzae⟩ := hZ.adapted t x
    have hYm_t : Measurable[ℱ t.val] Y := hYm.mono (ℱ.mono t.property.1) le_rfl
    refine ⟨fun om ↦ Y om * Yz om, hYm_t.mul hYzm, ?_⟩
    filter_upwards [hYzae] with om h
    change Y om * Z om t x = Y om * Yz om
    exact congrArg (Y om * ·) h
  · obtain ⟨C, hC, c, hc, hbd⟩ := hZ.growth
    refine ⟨M ^ 2 * C, by positivity, c, hc, fun t x ↦ ?_⟩
    have hlp : MemLp (fun om ↦ Y om * Z om t x) 2 μ := by
      refine ((hbd t x).1.norm.const_mul M).mono'
        (hYm_amb.aestronglyMeasurable.mul (hbd t x).1.aestronglyMeasurable)
        (.of_forall fun om ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hYbd om) (abs_nonneg _)
    refine ⟨hlp, ?_⟩
    have hpt : ∀ om, (Y om * Z om t x) ^ 2 ≤ M ^ 2 * Z om t x ^ 2 := fun om ↦ by
      rw [mul_pow, ← sq_abs (Y om)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hYbd om) 2) (sq_nonneg _)
    have hmono : ∫ om, (Y om * Z om t x) ^ 2 ∂μ ≤ ∫ om, M ^ 2 * Z om t x ^ 2 ∂μ :=
      integral_mono hlp.integrable_sq ((hbd t x).1.integrable_sq.const_mul (M ^ 2)) hpt
    rw [integral_const_mul] at hmono
    calc ∫ om, (Y om • Z om) t x ^ 2 ∂μ
        ≤ M ^ 2 * ∫ om, Z om t x ^ 2 ∂μ := hmono
      _ ≤ M ^ 2 * (C * Real.exp (c * |x|)) := mul_le_mul_of_nonneg_left (hbd t x).2 (sq_nonneg M)
      _ = M ^ 2 * C * Real.exp (c * |x|) := by ring
  · intro t ht x
    obtain ⟨hpred, hae⟩ := hZ.mild_eq t ht x
    have hHeq : lineSheMildIntegrand α lam (fun om ↦ Y om • Z om) t x =
        fun z om ↦ if (0 : ℝ) < z.1 then Y om * lineSheMildIntegrand α lam Z t x z om else 0 := by
      ext z om
      rw [lineSheMildIntegrand_def, lineSheMildIntegrand_def]
      by_cases h1 : 0 < z.1 ∧ z.1 ≤ t.val
      · rw [dite_eq_left h1, dite_eq_left h1, ite_eq_left h1.1]
        change lam * lineHeatKernel α (t.val - z.1) (x - z.2) * (Y om * Z om _ z.2) = _
        ring
      · rw [dite_eq_right h1, dite_eq_right h1, mul_zero, ite_self]
    have hpred_mul : IsLinePredictableWalshIntegrand μ ℱ T
        (lineSheMildIntegrand α lam (fun om ↦ Y om • Z om) t x) := by
      rw [hHeq]
      exact isLinePredictableWalshIntegrand_mul_future_bounded le_rfl hYm hYinf hpred
    have hrest_eq : (fun z om ↦
          if (0 : ℝ) < z.1 then lineSheMildIntegrand α lam Z t x z om else 0) =
        lineSheMildIntegrand α lam Z t x := by
      ext z om
      rw [lineSheMildIntegrand_def]
      by_cases h1 : 0 < z.1 ∧ z.1 ≤ t.val
      · simp [h1]
      · simp [h1]
    have hJmul : J (lineSheMildIntegrand α lam (fun om ↦ Y om • Z om) t x) =ᵐ[μ]
        fun om ↦ Y om * J (lineSheMildIntegrand α lam Z t x) om := by
      rw [hHeq]
      have h := hJ.mul_future_bounded_ae_eq le_rfl hYm hYinf hpred
      rwa [hrest_eq] at h
    refine ⟨hpred_mul, ?_⟩
    filter_upwards [hae, hJmul] with om h1 hJm
    have hPmul : lineHeatPropagator α t.val
        ((Y om • Z om) ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩) x =
        Y om * lineHeatPropagator α t.val
            (Z om ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩) x := by
      rw [lineHeatPropagator_def, lineHeatPropagator_def, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      change lineHeatKernel α t.val (x - y) * (Y om * Z om _ y) =
        Y om * (lineHeatKernel α t.val (x - y) * Z om _ y)
      ring
    have h1' : Z om t x =
        lineHeatPropagator α t.val (Z om ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩) x +
        J (lineSheMildIntegrand α lam Z t x) om := h1
    have hJm' : J (lineSheMildIntegrand α lam (fun om ↦ Y om • Z om) t x) om =
        Y om * J (lineSheMildIntegrand α lam Z t x) om := hJm
    change Y om * Z om t x =
      lineHeatPropagator α t.val ((Y om • Z om) ⟨0, ⟨le_rfl, t.property.1.trans t.property.2⟩⟩) x +
        J (lineSheMildIntegrand α lam (fun om ↦ Y om • Z om) t x) om
    rw [hPmul, hJm', h1']; ring

/-- Scaling a random-initial mild SHE solution by a deterministic constant yields another
random-initial mild SHE solution. -/
public theorem IsRandomInitMildSheSolution.smul {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsRandomInitMildSheSolution μ ℱ T J α lam Z) (a : ℝ) :
    IsRandomInitMildSheSolution μ ℱ T J α lam (fun om ↦ a • Z om) :=
  hZ.mul_bdd_F0 hJ (Y := fun _ ↦ a) measurable_const (M := |a|) (fun _ ↦ le_rfl)

/-- Comparison principle for random-initial mild SHE solutions: if $Z_1(0, y) \le Z_2(0, y)$ a.s.
for every $y \in \mathbb{R}$, then $Z_1(t, x) \le Z_2(t, x)$ for all $(t, x)$ simultaneously a.s. -/
public theorem randomInitMildShe_comparison {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsRandomInitMildSheSolution μ ℱ T J α lam Z₁)
    (hZ₂ : IsRandomInitMildSheSolution μ ℱ T J α lam Z₂)
    (hinit : ∀ y : ℝ, ∀ᵐ om ∂μ,
      Z₁ om ⟨0, ⟨le_rfl, hT.le⟩⟩ y ≤ Z₂ om ⟨0, ⟨le_rfl, hT.le⟩⟩ y) :
    ∀ᵐ om ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), Z₁ om t x ≤ Z₂ om t x := by
  have hsub := hZ₂.sub hα hT hJ hZ₁
  have hnn : ∀ᵐ om ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ (Z₂ om - Z₁ om) t x :=
    randomInitMildShe_nonneg hα hT hJ hsub fun y ↦ (hinit y).mono fun om h ↦ sub_nonneg.mpr h
  filter_upwards [hnn] with om hom t x
  exact sub_nonneg.mp (hom t x)

/-- Nonnegativity of deterministic-initial whole-line mild SHE solutions with $z_0 \ge 0$. -/
public theorem wholeLineMildShe_nonneg {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀ : ∀ x : ℝ, 0 ≤ z₀ x)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) :
    ∀ᵐ om ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ Z om t x :=
  randomInitMildShe_nonneg hα hT hJ hZ.toRandomInit fun y ↦ .of_forall fun om ↦ by
    rw [hZ.init ⟨le_rfl, hT.le⟩ om y]; exact hz₀ y

/-- Comparison principle for deterministic-initial whole-line mild SHE solutions. -/
public theorem wholeLineMildShe_comparison {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₁ z₂ : C(ℝ, ℝ)} (hz : ∀ x : ℝ, z₁ x ≤ z₂ x)
    {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineMildSheSolution μ ℱ T J α lam z₁ Z₁)
    (hZ₂ : IsWholeLineMildSheSolution μ ℱ T J α lam z₂ Z₂) :
    ∀ᵐ om ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), Z₁ om t x ≤ Z₂ om t x :=
  randomInitMildShe_comparison hα hT hJ hZ₁.toRandomInit hZ₂.toRandomInit fun y ↦
    .of_forall fun om ↦ by
      rw [hZ₁.init ⟨le_rfl, hT.le⟩ om y, hZ₂.init ⟨le_rfl, hT.le⟩ om y]; exact hz y

/-- Uniform second-moment bound for a deterministic-initial mild SHE solution with bounded
nonnegative initial data $0 \le z_0 \le M$. -/
public theorem wholeLineMildShe_bdd_second_moment {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} {M : ℝ} (hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x)
    (hz₀_le : ∀ x : ℝ, z₀ x ≤ M)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) :
    ∃ B ≥ (0 : ℝ), ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∫ om, Z om t x ^ 2 ∂μ ≤ B := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨_, B, hB, hbd⟩ := randomInitMildShe_nonneg_and_bound hα hT hJ hZ.toRandomInit
    (C₀ := M ^ 2) (c₀ := 0) (sq_nonneg M) le_rfl
    (fun y ↦ by
      simp_rw [hZ.init ⟨le_rfl, hT.le⟩]
      refine ⟨memLp_const _, ?_⟩
      simp only [zero_mul, Real.exp_zero, mul_one, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
      exact pow_le_pow_left₀ (hz₀_nn y) (hz₀_le y) 2)
    (fun y ↦ .of_forall fun om ↦ by rw [hZ.init ⟨le_rfl, hT.le⟩ om y]; exact hz₀_nn y)
  refine ⟨B, hB, fun t x ↦ by simpa using hbd t x⟩

end TrotterConvergence

end ProbabilityTheory
