module

public import PaperLib.Analysis.PDE.ParabolicCapacity.CriticalCutoffs
public import PaperLib.Analysis.PDE.ParabolicCapacity.Witnesses

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Positive-Mass Nonexistence for Global Weak Semilinear Heat Solutions

Nonexistence of global weak solutions $u \in L^p_{\mathrm{loc}}((0, \infty) \times E)$ to
$$\partial_t u - \Delta_x u = |u|^p + w(x) \qquad \text{in } (0, \infty) \times E$$
via the Mitidieri--Pohozaev parabolic capacity method, establishing sharpness of the Fujita-type
critical threshold $p_c(N) = N / (N - 2)$ for $N \ge 3$ and unconditional nonexistence for
$\dim E \le 2$ or constant positive forcing:

1. **Subcritical positive-mass nonexistence**: when $w \in L^1(E)$ has $\int_E w > 0$,
   $p > 1$, and $N < 2p'$, testing with $\eta_{R^2} \otimes \theta_R$ yields
   $\int_E w \theta_R \le C_* R^{N - 2p'} \to 0$, contradicting
   $\int_E w \theta_R \to \int_E w > 0$.
2. **Critical positive-mass nonexistence**: when $N \ge 3$, $p = N / (N - 2)$ ($2p' = N$), and
   $w \in L^1(E)$ has $\int_E w > 0$, testing with $\eta_{R^2 \ln R} \otimes \bar{\theta}_R$ for
   $R \ge e$ yields
   $\int_E w \bar{\theta}_R \le C_1 (\ln R)^{-p'} + C_2 (\ln R)^{1 - p'} \to 0$,
   contradicting $\int_E w \bar{\theta}_R \to \int_E w > 0$.
3. **Unified positive-mass nonexistence**: combines the subcritical and critical regimes when
   either $\dim E \le 2$ with $p > 1$, or $\dim E \ge 3$ with $1 < p \le \dim E / (\dim E - 2)$.
4. **Constant positive forcing nonexistence**: on any finite-dimensional real inner product space
   $E$, for $p > 1$ and $c > 0$, the infinite-mass constant forcing $w \equiv c$ admits no global
   weak solution.

## Main declarations

* `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_of_integral_pos_subcritical`: nonexistence for
  integrable positive-mass forcing when $p > 1$ and $\dim E < 2p'$.
* `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_of_integral_pos_critical`: nonexistence for
  integrable positive-mass forcing at the critical exponent $p = N / (N - 2)$ ($N \ge 3$).
* `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_of_integral_pos`: unified positive-mass
  nonexistence theorem when $\dim E \le 2$ with $p > 1$, or $\dim E \ge 3$ with
  $1 < p \le \dim E / (\dim E - 2)$.
* `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_const_pos`: nonexistence for constant positive
  forcing $w \equiv c > 0$ on any finite-dimensional real inner product space $E$ for $p > 1$.

## References

* Mohamed Jleli, Bessem Samet, *On the Zero-Mass Problem of Bandle, Levine, and Zhang*,
  arXiv:2609.22458 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

namespace TauCeti.PDE

section CapacityHelpers

private lemma timePowerCutoff_cap_ratio {p : ℝ} (hp : 1 < p) {k : ℕ}
    (hkp : Real.conjExponent p < k) :
    ∃ m C : ℝ, 0 < m ∧ 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      0 < timeProfileCapI0 (timePowerCutoff parabolicCapBumpUnit k T) ∧
      timeProfileCapI1 p (timePowerCutoff parabolicCapBumpUnit k T) < ⊤ ∧
      (timeProfileCapI1 p (timePowerCutoff parabolicCapBumpUnit k T)).toReal /
        timeProfileCapI0 (timePowerCutoff parabolicCapBumpUnit k T) =
          (C / m) * T ^ (-Real.conjExponent p) := by
  have hq1 : 1 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.lt
  have hq0 : 0 < Real.conjExponent p := zero_lt_one.trans hq1
  have hk_pos : 0 < k := by
    have hk_real : (0 : ℝ) < k := hq0.trans hkp
    exact_mod_cast hk_real
  let η : ℝ → ℝ := parabolicCapBumpUnit
  let m : ℝ := ∫ s in Set.Ioo (1 : ℝ) 2, η s ^ k
  let C : ℝ := (k : ℝ) ^ Real.conjExponent p *
    ∫ s in Set.Ioo (1 : ℝ) 2,
      η s ^ ((k : ℝ) - Real.conjExponent p) * |deriv η s| ^ Real.conjExponent p
  have hm_pos : 0 < m :=
    setIntegral_Ioo_pow_pos (contDiff_parabolicCapBumpUnit (n := 0)).continuous
      parabolicCapBumpUnit_nonneg parabolicCapBumpUnit_ne_zero
      tsupport_parabolicCapBumpUnit_subset_Ioo k
  have hC_nn : 0 ≤ C := by
    refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) ?_
    refine setIntegral_nonneg measurableSet_Ioo fun s _ ↦ mul_nonneg ?_ ?_
    · exact Real.rpow_nonneg (parabolicCapBumpUnit_nonneg s) _
    · exact Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨m, C, hm_pos, hC_nn, fun T hT ↦ ?_⟩
  have hI0_eq : timeProfileCapI0 (timePowerCutoff η k T) = m * T :=
    timeProfileCapI0_timePowerCutoff tsupport_parabolicCapBumpUnit_subset_Ioo hk_pos hT
  have hI0_pos : 0 < timeProfileCapI0 (timePowerCutoff η k T) := by
    rw [hI0_eq]
    exact mul_pos hm_pos hT
  have hI1_eq := timeProfileCapI1_timePowerCutoff hp contDiff_parabolicCapBumpUnit
    parabolicCapBumpUnit_nonneg tsupport_parabolicCapBumpUnit_subset_Ioo hkp hT
  have hI1_lt : timeProfileCapI1 p (timePowerCutoff η k T) < ⊤ :=
    timeProfileCapI1_timePowerCutoff_lt_top hp contDiff_parabolicCapBumpUnit
      parabolicCapBumpUnit_nonneg tsupport_parabolicCapBumpUnit_subset_Ioo hkp hT
  have hI1_toReal : (timeProfileCapI1 p (timePowerCutoff η k T)).toReal =
      C * T ^ (1 - Real.conjExponent p) := by
    rw [hI1_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hT.le _)]
  have hT_pow : T ^ (1 - Real.conjExponent p) / T = T ^ (-Real.conjExponent p) := by
    rw [Real.rpow_sub hT, Real.rpow_one, Real.rpow_neg hT.le]
    field_simp [hT.ne']
  refine ⟨hI0_pos, hI1_lt, ?_⟩
  rw [hI1_toReal, hI0_eq]
  calc
    C * T ^ (1 - Real.conjExponent p) / (m * T)
        = (C / m) * (T ^ (1 - Real.conjExponent p) / T) := by ring
    _ = (C / m) * T ^ (-Real.conjExponent p) := by rw [hT_pow]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_forcing_subcritical_le {p : ℝ} (hp : 1 < p) {w : E → ℝ} {u : ℝ × E → ℝ}
    (hu : IsGlobalWeakSemilinearHeat p w u) {k : ℕ} (hkp : 2 * Real.conjExponent p < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∫ x : E, w x * subcriticalRadialCutoff radialCutoffProfile k R x ≤
        C * R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p) := by
  have hq0 : 0 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.pos
  have hkp1 : Real.conjExponent p < k := by linarith
  have hk_pos : 0 < k := by
    have hk_real : (0 : ℝ) < k := hq0.trans hkp1
    exact_mod_cast hk_real
  obtain ⟨mη, Cη, hmη, hCη, hη_ratio⟩ := timePowerCutoff_cap_ratio hp hkp1
  let ξ : ℝ → ℝ := radialCutoffProfile
  let θ₁ : E → ℝ := subcriticalRadialCutoff ξ k 1
  let mξ : ℝ := spaceProfileCapK0 θ₁
  let Cξ : ℝ := (spaceProfileCapK2 p θ₁).toReal
  have hmξ_nn : 0 ≤ mξ := by
    dsimp [mξ]
    rw [spaceProfileCapK0_def]
    exact integral_nonneg (subcriticalRadialCutoff_nonneg radialCutoffProfile_nonneg k 1)
  have hCξ_nn : 0 ≤ Cξ := ENNReal.toReal_nonneg
  let Cstar : ℝ := youngCapacityConst p * (Cη / mη * mξ + Cξ)
  have hcp_nn : 0 ≤ youngCapacityConst p := (youngCapacityConst_pos hp).le
  have hCstar_nn : 0 ≤ Cstar := by
    dsimp [Cstar]
    exact mul_nonneg hcp_nn (add_nonneg (mul_nonneg (div_nonneg hCη hmη.le) hmξ_nn) hCξ_nn)
  refine ⟨Cstar, hCstar_nn, fun R hR ↦ ?_⟩
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  let ηT : ℝ → ℝ := timePowerCutoff parabolicCapBumpUnit k (R ^ 2)
  let θR : E → ℝ := subcriticalRadialCutoff ξ k R
  obtain ⟨hI0_pos, hI1_lt, hratio⟩ := hη_ratio (R ^ 2) hR2
  have hK2_lt : spaceProfileCapK2 p θR < ⊤ :=
    spaceProfileCapK2_subcriticalRadialCutoff_lt_top hp contDiff_radialCutoffProfile
      radialCutoffProfile_nonneg (fun _ h ↦ radialCutoffProfile_eq_zero_of_ge h) hkp hR
  have hbound := hu.integral_forcing_mul_le_separable
    (contDiff_timePowerCutoff contDiff_parabolicCapBumpUnit k (R ^ 2))
    (hasCompactSupport_timePowerCutoff hasCompactSupport_parabolicCapBumpUnit hk_pos hR2.ne')
    (tsupport_timePowerCutoff_subset_Ioi tsupport_parabolicCapBumpUnit_subset_Ioo hk_pos hR2)
    (timePowerCutoff_nonneg parabolicCapBumpUnit_nonneg k (R ^ 2))
    (contDiff_subcriticalRadialCutoff contDiff_radialCutoffProfile k R)
    (hasCompactSupport_subcriticalRadialCutoff
      (fun _ h ↦ radialCutoffProfile_eq_zero_of_ge h) hk_pos hR)
    (subcriticalRadialCutoff_nonneg radialCutoffProfile_nonneg k R)
    hI0_pos hI1_lt hK2_lt
  have hK0_eq : spaceProfileCapK0 θR = mξ * R ^ Module.finrank ℝ E :=
    spaceProfileCapK0_subcriticalRadialCutoff ξ k hR
  have hK2_eq : (spaceProfileCapK2 p θR).toReal =
      Cξ * R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p) := by
    dsimp [θR, Cξ, θ₁]
    rw [spaceProfileCapK2_subcriticalRadialCutoff hp ξ k hR, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]
  have hR2_pow : (R ^ 2) ^ (-Real.conjExponent p) * R ^ Module.finrank ℝ E =
      R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le,
      ← Real.rpow_natCast R (Module.finrank ℝ E), ← Real.rpow_add hR]
    congr 1
    ring
  refine hbound.trans_eq ?_
  rw [hratio, hK0_eq, hK2_eq]
  calc
    youngCapacityConst p *
        ((Cη / mη) * (R ^ 2) ^ (-Real.conjExponent p) * (mξ * R ^ Module.finrank ℝ E) +
          Cξ * R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p))
        = youngCapacityConst p *
            ((Cη / mη * mξ) * ((R ^ 2) ^ (-Real.conjExponent p) * R ^ Module.finrank ℝ E) +
              Cξ * R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p)) := by ring
    _ = Cstar * R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p) := by
      rw [hR2_pow]
      dsimp [Cstar]
      ring

end CapacityHelpers

/-! ### 1. Positive-Mass Nonexistence (Subcritical, Critical, Unified) -/

section PositiveMassNonexistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Subcritical positive-mass nonexistence**: if $1 < p$, $\dim E < 2p'$, and
$w \in L^1(E)$ satisfies $\int_E w > 0$, then $\partial_t u - \Delta_x u = |u|^p + w(x)$ admits
no global weak solution in $(0, \infty) \times E$. -/
theorem not_isGlobalWeakSemilinearHeat_of_integral_pos_subcritical
    {p : ℝ} (hp : 1 < p) (hsub : (Module.finrank ℝ E : ℝ) < 2 * Real.conjExponent p)
    {w : E → ℝ} (hw_int : Integrable w) (hw_pos : 0 < ∫ x : E, w x)
    (u : ℝ × E → ℝ) : ¬ IsGlobalWeakSemilinearHeat p w u := by
  intro hu
  obtain ⟨k, hkp⟩ := exists_nat_gt (2 * Real.conjExponent p)
  obtain ⟨C, _, hbound⟩ := integral_forcing_subcritical_le hp hu hkp
  let F : ℝ → E → ℝ := fun R x ↦ w x * subcriticalRadialCutoff radialCutoffProfile k R x
  have hF_meas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (F R) (volume : Measure E) := by
    refine Filter.Eventually.of_forall fun R ↦ ?_
    have hθ_cont : Continuous (subcriticalRadialCutoff (E := E) radialCutoffProfile k R) :=
      (contDiff_subcriticalRadialCutoff contDiff_radialCutoffProfile k R (n := 0)).continuous
    exact hw_int.aestronglyMeasurable.mul hθ_cont.aestronglyMeasurable
  have hF_bound : ∀ᶠ R : ℝ in atTop, ∀ᵐ x : E, ‖F R x‖ ≤ ‖w x‖ := by
    refine Filter.Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ ?_
    have h0 : 0 ≤ subcriticalRadialCutoff radialCutoffProfile k R x :=
      subcriticalRadialCutoff_nonneg radialCutoffProfile_nonneg k R x
    have h1 : subcriticalRadialCutoff radialCutoffProfile k R x ≤ 1 :=
      subcriticalRadialCutoff_le_one radialCutoffProfile_nonneg radialCutoffProfile_le_one k R x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hF_lim : ∀ᵐ x : E, Tendsto (fun R : ℝ ↦ F R x) atTop (𝓝 (w x)) := by
    refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop (max ‖x‖ 1)] with R hR
    have hR_pos : 0 < R := zero_lt_one.trans_le ((le_max_right _ _).trans hR)
    have hx_le : ‖x‖ ≤ R := (le_max_left _ _).trans hR
    have hθ1 := subcriticalRadialCutoff_eq_one_of_norm_le
      (fun _ hs ↦ radialCutoffProfile_eq_one_of_le hs) k hR_pos hx_le
    dsimp only [F]
    rw [hθ1, mul_one]
  have h_lhs : Tendsto (fun R : ℝ ↦ ∫ x : E, F R x) atTop (𝓝 (∫ x : E, w x)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖w x‖) hF_meas hF_bound
      hw_int.norm hF_lim
  have hexp_pos : 0 < 2 * Real.conjExponent p - (Module.finrank ℝ E : ℝ) := sub_pos.mpr hsub
  have h_pow : Tendsto (fun R : ℝ ↦ R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p))
      atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop hexp_pos
  have h_rhs : Tendsto (fun R : ℝ ↦ C * R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h_pow
  have hle_ev : ∀ᶠ R : ℝ in atTop,
      ∫ x : E, F R x ≤ C * R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
    exact hbound R hR
  have hle : ∫ x : E, w x ≤ 0 := le_of_tendsto_of_tendsto h_lhs h_rhs hle_ev
  exact hw_pos.not_ge hle

/-- **Critical positive-mass nonexistence**: if $N = \dim E \ge 3$, $p = N / (N - 2)$, and
$w \in L^1(E)$ satisfies $\int_E w > 0$, then $\partial_t u - \Delta_x u = |u|^p + w(x)$ admits
no global weak solution in $(0, \infty) \times E$. -/
theorem not_isGlobalWeakSemilinearHeat_of_integral_pos_critical
    (hN : 3 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : p = (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {w : E → ℝ} (hw_int : Integrable w) (hw_pos : 0 < ∫ x : E, w x)
    (u : ℝ × E → ℝ) : ¬ IsGlobalWeakSemilinearHeat p w u := by
  intro hu
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN3 : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN2 : 0 < N - 2 := by linarith
  have hp1 : 1 < p := by
    rw [hp, one_lt_div hN2]
    linarith
  have hq : Real.conjExponent p = N / 2 := by
    rw [Real.conjExponent, hp]
    field_simp [hN2.ne']
    ring
  have hq1 : 1 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp1).symm.lt
  have hq0 : 0 < Real.conjExponent p := zero_lt_one.trans hq1
  have hq_sub : 0 < Real.conjExponent p - 1 := sub_pos.mpr hq1
  obtain ⟨k, hk_gt⟩ := exists_nat_gt N
  have hkp1 : Real.conjExponent p < k := by linarith [hq]
  have hk_pos : 0 < k := by
    have hk_real : (0 : ℝ) < k := hq0.trans hkp1
    exact_mod_cast hk_real
  obtain ⟨mη, Cη, hmη, hCη, hη_ratio⟩ := timePowerCutoff_cap_ratio hp1 hkp1
  obtain ⟨Clog, hClog, hlog_bound⟩ := exists_spaceProfileCapK2_criticalLogRadialCutoff_le_of_exp_le
    (E := E) hN hp hk_gt contDiff_logCutoffProfile logCutoffProfile_nonneg
    logCutoffProfile_le_one (fun _ h ↦ logCutoffProfile_eq_one_of_le h)
    (fun _ h ↦ logCutoffProfile_eq_zero_of_ge h)
  let ωN : ℝ := (volume : Measure E).real (Metric.ball (0 : E) 1)
  have hωN_nn : 0 ≤ ωN := ENNReal.toReal_nonneg
  let ζ : ℝ → ℝ := logCutoffProfile
  have h_bound_ev : ∀ᶠ R : ℝ in atTop,
      ∫ x : E, w x * criticalLogRadialCutoff ζ k R x ≤
        youngCapacityConst p *
          ((Cη / mη * ωN) * Real.log R ^ (-Real.conjExponent p) +
            Clog * Real.log R ^ (1 - Real.conjExponent p)) := by
    filter_upwards [Ici_mem_atTop (Real.exp 1)] with R hR
    have h1_lt_R : 1 < R := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hR
    have hR_pos : 0 < R := zero_lt_one.trans h1_lt_R
    have hlogR : 0 < Real.log R := Real.log_pos h1_lt_R
    let T : ℝ := R ^ 2 * Real.log R
    have hT : 0 < T := mul_pos (sq_pos_of_pos hR_pos) hlogR
    let ηT : ℝ → ℝ := timePowerCutoff parabolicCapBumpUnit k T
    let θR : E → ℝ := criticalLogRadialCutoff ζ k R
    obtain ⟨hI0_pos, hI1_lt, hratio⟩ := hη_ratio T hT
    have hK2_lt : spaceProfileCapK2 p θR < ⊤ :=
      spaceProfileCapK2_criticalLogRadialCutoff_lt_top (E := E) hN hp hk_gt
        contDiff_logCutoffProfile logCutoffProfile_nonneg logCutoffProfile_le_one
        (fun _ h ↦ logCutoffProfile_eq_one_of_le h)
        (fun _ h ↦ logCutoffProfile_eq_zero_of_ge h) h1_lt_R
    have hsep := hu.integral_forcing_mul_le_separable
      (contDiff_timePowerCutoff contDiff_parabolicCapBumpUnit k T)
      (hasCompactSupport_timePowerCutoff hasCompactSupport_parabolicCapBumpUnit hk_pos hT.ne')
      (tsupport_timePowerCutoff_subset_Ioi tsupport_parabolicCapBumpUnit_subset_Ioo hk_pos hT)
      (timePowerCutoff_nonneg parabolicCapBumpUnit_nonneg k T)
      (contDiff_criticalLogRadialCutoff contDiff_logCutoffProfile
        (fun _ h ↦ logCutoffProfile_eq_one_of_le h) k h1_lt_R)
      (hasCompactSupport_criticalLogRadialCutoff
        (fun _ h ↦ logCutoffProfile_eq_zero_of_ge h) hk_pos h1_lt_R)
      (criticalLogRadialCutoff_nonneg logCutoffProfile_nonneg k R)
      hI0_pos hI1_lt hK2_lt
    have hK0_le : spaceProfileCapK0 θR ≤ ωN * R ^ Module.finrank ℝ E :=
      spaceProfileCapK0_criticalLogRadialCutoff_le
        (contDiff_logCutoffProfile (n := 0)).continuous
        logCutoffProfile_nonneg logCutoffProfile_le_one
        (fun _ h ↦ logCutoffProfile_eq_one_of_le h)
        (fun _ h ↦ logCutoffProfile_eq_zero_of_ge h) hk_pos h1_lt_R
    have hK2_le : (spaceProfileCapK2 p θR).toReal ≤
        Clog * Real.log R ^ (1 - Real.conjExponent p) :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hClog (Real.rpow_nonneg hlogR.le _))
        (hlog_bound R hR)
    have hT_pow : T ^ (-Real.conjExponent p) * R ^ Module.finrank ℝ E =
        Real.log R ^ (-Real.conjExponent p) := by
      dsimp [T]
      rw [Real.mul_rpow (sq_nonneg R) hlogR.le, ← Real.rpow_natCast R 2,
        ← Real.rpow_mul hR_pos.le, ← Real.rpow_natCast R (Module.finrank ℝ E)]
      have h2q : (2 : ℝ) * (-Real.conjExponent p) = -(Module.finrank ℝ E : ℝ) := by
        rw [hq]
        dsimp [N]
        ring
      rw [Nat.cast_ofNat, h2q, mul_comm (R ^ (-(Module.finrank ℝ E : ℝ))), mul_assoc,
        ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    have hcp_nn : 0 ≤ youngCapacityConst p := (youngCapacityConst_pos hp1).le
    have hratio_nn : 0 ≤ (timeProfileCapI1 p ηT).toReal / timeProfileCapI0 ηT := by
      rw [hratio]
      exact mul_nonneg (div_nonneg hCη hmη.le) (Real.rpow_nonneg hT.le _)
    calc
      ∫ x : E, w x * θR x
          ≤ youngCapacityConst p *
              ((timeProfileCapI1 p ηT).toReal / timeProfileCapI0 ηT * spaceProfileCapK0 θR +
                (spaceProfileCapK2 p θR).toReal) := hsep
      _ ≤ youngCapacityConst p *
            ((timeProfileCapI1 p ηT).toReal / timeProfileCapI0 ηT *
                (ωN * R ^ Module.finrank ℝ E) +
              Clog * Real.log R ^ (1 - Real.conjExponent p)) := by
          gcongr
      _ = youngCapacityConst p *
            ((Cη / mη * ωN) * (T ^ (-Real.conjExponent p) * R ^ Module.finrank ℝ E) +
              Clog * Real.log R ^ (1 - Real.conjExponent p)) := by
          rw [hratio]
          ring
      _ = youngCapacityConst p *
            ((Cη / mη * ωN) * Real.log R ^ (-Real.conjExponent p) +
              Clog * Real.log R ^ (1 - Real.conjExponent p)) := by
          rw [hT_pow]
  let F : ℝ → E → ℝ := fun R x ↦ w x * criticalLogRadialCutoff ζ k R x
  have hF_meas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (F R) (volume : Measure E) := by
    filter_upwards [Ioi_mem_atTop (1 : ℝ)] with R hR
    have hθ_cont : Continuous (criticalLogRadialCutoff (E := E) ζ k R) :=
      (contDiff_criticalLogRadialCutoff contDiff_logCutoffProfile
        (fun _ h ↦ logCutoffProfile_eq_one_of_le h) k hR (n := 0)).continuous
    exact hw_int.aestronglyMeasurable.mul hθ_cont.aestronglyMeasurable
  have hF_bound : ∀ᶠ R : ℝ in atTop, ∀ᵐ x : E, ‖F R x‖ ≤ ‖w x‖ := by
    refine Filter.Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ ?_
    have h0 : 0 ≤ criticalLogRadialCutoff ζ k R x :=
      criticalLogRadialCutoff_nonneg logCutoffProfile_nonneg k R x
    have h1 : criticalLogRadialCutoff ζ k R x ≤ 1 :=
      criticalLogRadialCutoff_le_one logCutoffProfile_nonneg logCutoffProfile_le_one k R x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hF_lim : ∀ᵐ x : E, Tendsto (fun R : ℝ ↦ F R x) atTop (𝓝 (w x)) := by
    refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop (max (Real.exp 1) (‖x‖ ^ 2))] with R hR
    have hR_nonneg : 0 ≤ R := (Real.exp_pos 1).le.trans ((le_max_left _ _).trans hR)
    have hsq : ‖x‖ ^ 2 ≤ R := (le_max_right _ _).trans hR
    have hx_le : ‖x‖ ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq (norm_nonneg x)]
      exact Real.sqrt_le_sqrt hsq
    have hθ1 := criticalLogRadialCutoff_eq_one_of_norm_le_sqrt ζ k hR_nonneg hx_le
    dsimp only [F]
    rw [hθ1, mul_one]
  have h_lhs : Tendsto (fun R : ℝ ↦ ∫ x : E, F R x) atTop (𝓝 (∫ x : E, w x)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖w x‖) hF_meas hF_bound
      hw_int.norm hF_lim
  have hlog_p1 : Tendsto (fun R : ℝ ↦ Real.log R ^ (-Real.conjExponent p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hq0).comp Real.tendsto_log_atTop
  have hlog_p2 : Tendsto (fun R : ℝ ↦ Real.log R ^ (1 - Real.conjExponent p)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hq_sub).comp Real.tendsto_log_atTop
    simpa only [Function.comp_def, neg_sub] using h
  have h_rhs : Tendsto (fun R : ℝ ↦
      youngCapacityConst p *
        ((Cη / mη * ωN) * Real.log R ^ (-Real.conjExponent p) +
          Clog * Real.log R ^ (1 - Real.conjExponent p))) atTop (𝓝 0) := by
    have hsum : Tendsto (fun R : ℝ ↦
        (Cη / mη * ωN) * Real.log R ^ (-Real.conjExponent p) +
          Clog * Real.log R ^ (1 - Real.conjExponent p)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hlog_p1).add (tendsto_const_nhds.mul hlog_p2)
    simpa using tendsto_const_nhds.mul hsum
  exact hw_pos.not_ge (le_of_tendsto_of_tendsto h_lhs h_rhs h_bound_ev)

/-- **Positive-mass nonexistence**: if $w \in L^1(E)$ satisfies $\int_E w > 0$, and either
$\dim E \le 2$ with $p > 1$, or $\dim E \ge 3$ with $1 < p \le \dim E / (\dim E - 2)$, then
$\partial_t u - \Delta_x u = |u|^p + w(x)$ admits no global weak solution in $(0, \infty) \times E$.
-/
theorem not_isGlobalWeakSemilinearHeat_of_integral_pos
    {p : ℝ} {w : E → ℝ} (hw_int : Integrable w) (hw_pos : 0 < ∫ x : E, w x)
    (hcrit : Module.finrank ℝ E ≤ 2 ∧ 1 < p ∨
      3 ≤ Module.finrank ℝ E ∧ 1 < p ∧
        p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    (u : ℝ × E → ℝ) : ¬ IsGlobalWeakSemilinearHeat p w u := by
  rcases hcrit with ⟨hN2, hp⟩ | ⟨hN3, hp, hp_le⟩
  · have hq1 : 1 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.lt
    have hN2_real : (Module.finrank ℝ E : ℝ) ≤ 2 := by exact_mod_cast hN2
    have hsub : (Module.finrank ℝ E : ℝ) < 2 * Real.conjExponent p := by linarith
    exact not_isGlobalWeakSemilinearHeat_of_integral_pos_subcritical hp hsub hw_int hw_pos u
  · rcases lt_or_eq_of_le hp_le with hp_lt | hp_eq
    · have hN3_real : (3 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hN3
      have hN_sub : 0 < (Module.finrank ℝ E : ℝ) - 2 := by linarith
      have hp_mul : p * ((Module.finrank ℝ E : ℝ) - 2) < (Module.finrank ℝ E : ℝ) :=
        (lt_div_iff₀ hN_sub).mp hp_lt
      have hp_sub : 0 < p - 1 := sub_pos.mpr hp
      have hsub : (Module.finrank ℝ E : ℝ) < 2 * Real.conjExponent p := by
        rw [Real.conjExponent, mul_div_assoc', lt_div_iff₀ hp_sub]
        linarith
      exact not_isGlobalWeakSemilinearHeat_of_integral_pos_subcritical hp hsub hw_int hw_pos u
    · exact not_isGlobalWeakSemilinearHeat_of_integral_pos_critical hN3 hp_eq hw_int hw_pos u

/-- **Constant positive forcing nonexistence**: on any finite-dimensional real inner product
space `E`, if $p > 1$ and $c > 0$, then $\partial_t u - \Delta_x u = |u|^p + c$ admits no global
weak solution in $(0, \infty) \times E$. -/
theorem not_isGlobalWeakSemilinearHeat_const_pos
    {p c : ℝ} (hp : 1 < p) (hc : 0 < c) (u : ℝ × E → ℝ) :
    ¬ IsGlobalWeakSemilinearHeat (E := E) p (fun _ : E ↦ c) u := by
  intro hu
  obtain ⟨k, hkp⟩ := exists_nat_gt (2 * Real.conjExponent p)
  have hq0 : 0 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.pos
  have hk_pos : 0 < k := by
    have hk_real : (0 : ℝ) < k := by linarith
    exact_mod_cast hk_real
  obtain ⟨C, _, hbound⟩ := integral_forcing_subcritical_le hp hu hkp
  let ωN : ℝ := (volume : Measure E).real (Metric.ball (0 : E) 1)
  have hball_pos_meas : (volume : Measure E) (Metric.ball (0 : E) 1) ≠ 0 :=
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
  have hωN_pos : 0 < ωN := ENNReal.toReal_pos hball_pos_meas measure_ball_lt_top.ne
  have h_le_ev : ∀ᶠ R : ℝ in atTop,
      c ≤ (C / ωN) * R ^ (-2 * Real.conjExponent p) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
    let θR : E → ℝ := subcriticalRadialCutoff radialCutoffProfile k R
    have hK0_lb : ωN * R ^ Module.finrank ℝ E ≤ spaceProfileCapK0 θR :=
      volume_ball_one_le_spaceProfileCapK0_subcriticalRadialCutoff
        (contDiff_radialCutoffProfile (n := 0)).continuous radialCutoffProfile_nonneg
        (fun _ h ↦ radialCutoffProfile_eq_one_of_le h)
        (fun _ h ↦ radialCutoffProfile_eq_zero_of_ge h) hk_pos hR
    have h_int_eq : ∫ x : E, c * θR x = c * spaceProfileCapK0 θR := by
      rw [integral_const_mul, spaceProfileCapK0_def]
    have h_chain : c * (ωN * R ^ Module.finrank ℝ E) ≤
        C * R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p) := by
      calc
        c * (ωN * R ^ Module.finrank ℝ E)
            ≤ c * spaceProfileCapK0 θR := mul_le_mul_of_nonneg_left hK0_lb hc.le
        _ = ∫ x : E, c * θR x := h_int_eq.symm
        _ ≤ C * R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p) := hbound R hR
    have hdiv_pos : 0 < ωN * R ^ Module.finrank ℝ E := mul_pos hωN_pos (pow_pos hR _)
    have h_div : c ≤ (C * R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p)) /
        (ωN * R ^ Module.finrank ℝ E) :=
      (le_div_iff₀ hdiv_pos).mpr (by linarith)
    have hR_pow : R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p) /
        R ^ Module.finrank ℝ E = R ^ (-2 * Real.conjExponent p) := by
      rw [← Real.rpow_natCast R (Module.finrank ℝ E), ← Real.rpow_sub hR]
      congr 1
      ring
    refine h_div.trans_eq ?_
    calc
      C * R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p) /
          (ωN * R ^ Module.finrank ℝ E)
          = (C / ωN) * (R ^ ((Module.finrank ℝ E : ℝ) - 2 * Real.conjExponent p) /
              R ^ Module.finrank ℝ E) := by ring
      _ = (C / ωN) * R ^ (-2 * Real.conjExponent p) := by rw [hR_pow]
  have hpow_lim : Tendsto (fun R : ℝ ↦ R ^ (-2 * Real.conjExponent p)) atTop (𝓝 0) := by
    have h2q : 0 < 2 * Real.conjExponent p := mul_pos two_pos hq0
    simpa only [neg_mul] using tendsto_rpow_neg_atTop h2q
  have hrhs_lim : Tendsto (fun R : ℝ ↦ (C / ωN) * R ^ (-2 * Real.conjExponent p))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hpow_lim
  have hc_le : c ≤ 0 := ge_of_tendsto hrhs_lim h_le_ev
  exact hc.not_ge hc_le

end PositiveMassNonexistence

end TauCeti.PDE
