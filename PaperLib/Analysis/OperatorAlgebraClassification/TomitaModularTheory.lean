module

public import PaperLib.Analysis.OperatorAlgebraClassification.KCETomitaRes

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
import TauCeti.MeasureTheory.Function.BoundedBorel.Exponential

/-!
# Tomita–Takesaki Modular Theory

Completes the Tomita–Takesaki fundamental theorem for a von Neumann algebra `M` on a complex Hilbert
space `K` with a cyclic and separating vector `Ω`.

## Main declarations

- `VonNeumannAlgebra.tomitaDeltaPowSym`, `VonNeumannAlgebra.tomitaDeltaPow`: modular unitary group
  $\Delta^{it}$ defined via bounded Borel functional calculus of $H = 1 + P - Q$, with group,
  norm, strong-continuity, and $\Omega$-invariance API (`tomitaDeltaPow_zero`,
  `tomitaDeltaPow_add`, `tomitaDeltaPow_star`, `tomitaDeltaPow_mul_neg`, `tomitaDeltaPow_neg_mul`,
  `tomitaDeltaPow_norm_le`, `tomitaDeltaPow_continuous_apply`, `tomitaDeltaPow_omega`).
- `VonNeumannAlgebra.tomita_conjugation_commutant_mem`,
  `VonNeumannAlgebra.tomita_conjugation_mem_commutant`,
  `VonNeumannAlgebra.tomita_conjugation_mem_commutant_iff`: modular conjugation $J M J = M'$.
- `VonNeumannAlgebra.tomita_modular_conj_commutant_mem`,
  `VonNeumannAlgebra.tomita_modular_group_mem`, `VonNeumannAlgebra.tomita_modular_group_mem_iff`:
  modular automorphism group $\Delta^{it} M \Delta^{-it} = M$.
- `VonNeumannAlgebra.tomita_takesaki_theorem`: bundled Tomita–Takesaki fundamental theorem.
-/

@[expose] public section
noncomputable section
open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology FourierTransform
open Filter MeasureTheory NormedSpace TauCeti
namespace VonNeumannAlgebra
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### Section 1: Modular Unitary Group `Δ^{it}` and Spectral Cutoff Projections -/

/-- Self-adjointness of `tomitaH` yields a local `IsStarNormal` instance for Borel calculus. -/
local instance tomitaH_isStarNormal (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω) :
    IsStarNormal (tomitaH M Ω hΩ_cyc hΩ_sep) :=
  (tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep).isStarNormal

section ModularGroup
variable (M : VonNeumannAlgebra K) (Ω : K)
  (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω)
private lemma tomitaH_spectrum_complex_bounds {z : ℂ}
    (hz : z ∈ spectrum ℂ (tomitaH M Ω hΩ_cyc hΩ_sep)) : z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 2 :=
  have hsa := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
  ⟨hsa.mem_spectrum_eq_re hz ▸ Complex.ofReal_im _, tomitaH_spectrum_subset M Ω hΩ_cyc hΩ_sep
    ((spectrum.algebraMap_mem_iff ℝ).mp (hsa.mem_spectrum_eq_re hz ▸ hz))⟩
/-- The bounded Borel symbol `z ↦ exp(i t log((2 - Re z) / Re z))` on `spectrum ℂ (tomitaH ...)`.
At the endpoints `Re z = 0` and `Re z = 2`, `Real.log 0 = 0`, so this automatically equals `1`. -/
def tomitaDeltaPowSym (t : ℝ) : BoundedBorelFunction (spectrum ℂ (tomitaH M Ω hΩ_cyc hΩ_sep)) :=
  let hre : Measurable (fun z : spectrum ℂ (tomitaH M Ω hΩ_cyc hΩ_sep) ↦ z.val.re) :=
    Complex.continuous_re.measurable.comp continuous_subtypeVal.measurable
  BoundedBorelFunction.ofFunction
    (fun z ↦ Complex.exp (↑(t * Real.log ((2 - z.val.re) / z.val.re)) * Complex.I))
    (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (Real.measurable_log.comp ((measurable_const.sub hre).div hre)))).mul
      measurable_const))
    ⟨1, zero_le_one, fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le⟩

private lemma tomitaH_re_measurable :
    Measurable (fun z : spectrum ℂ (tomitaH M Ω hΩ_cyc hΩ_sep) ↦ z.val.re) :=
  Complex.continuous_re.measurable.comp continuous_subtypeVal.measurable

/-- The modular unitary operator $\Delta^{it} = ((2 - H) H^{-1})^{it}$ for $t \in \mathbb{R}$,
defined via the bounded Borel functional calculus of $H = \mathrm{tomitaH}$. -/
def tomitaDeltaPow (t : ℝ) : K →L[ℂ] K :=
  (tomitaH M Ω hΩ_cyc hΩ_sep).borelCalculus (tomitaDeltaPowSym M Ω hΩ_cyc hΩ_sep t)

/-- Identity element of the modular unitary group: $\Delta^{i \cdot 0} = 1$. -/
lemma tomitaDeltaPow_zero : tomitaDeltaPow M Ω hΩ_cyc hΩ_sep 0 = 1 := by
  rw [tomitaDeltaPow, ← map_one (tomitaH M Ω hΩ_cyc hΩ_sep).borelCalculus]
  congr 1; ext z; simp [tomitaDeltaPowSym]

/-- One-parameter group law $\Delta^{i(s+t)} = \Delta^{is} \Delta^{it}$. -/
lemma tomitaDeltaPow_add (s t : ℝ) : tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (s + t) =
    tomitaDeltaPow M Ω hΩ_cyc hΩ_sep s * tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t := by
  rw [tomitaDeltaPow, tomitaDeltaPow, tomitaDeltaPow,
    ← map_mul (tomitaH M Ω hΩ_cyc hΩ_sep).borelCalculus]
  congr 1; ext z; simp only [mul_apply, tomitaDeltaPowSym,
    BoundedBorelFunction.ofFunction_apply]; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Adjoint law $(\Delta^{it})^* = \Delta^{-it}$. -/
lemma tomitaDeltaPow_star (t : ℝ) :
    star (tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t) = tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-t) := by
  rw [tomitaDeltaPow, tomitaDeltaPow, ← map_star (tomitaH M Ω hΩ_cyc hΩ_sep).borelCalculus]
  congr 1; ext z; simp only [BoundedBorelFunction.star_apply, tomitaDeltaPowSym,
    BoundedBorelFunction.ofFunction_apply]
  rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I, Complex.conj_ofReal]

/-- Right inverse identity $\Delta^{it} \Delta^{-it} = 1$. -/
lemma tomitaDeltaPow_mul_neg (t : ℝ) :
    tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t * tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-t) = 1 := by
  rw [← tomitaDeltaPow_add, add_neg_cancel, tomitaDeltaPow_zero]

/-- Left inverse identity $\Delta^{-it} \Delta^{it} = 1$. -/
lemma tomitaDeltaPow_neg_mul (t : ℝ) :
    tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-t) * tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t = 1 := by
  rw [← tomitaDeltaPow_add, neg_add_cancel, tomitaDeltaPow_zero]

/-- Contractivity bound $\|\Delta^{it}\| \le 1$ for all $t \in \mathbb{R}$. -/
lemma tomitaDeltaPow_norm_le (t : ℝ) : ‖tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t‖ ≤ 1 :=
  (tomitaH M Ω hΩ_cyc hΩ_sep).norm_borelCalculus_le zero_le_one fun _ ↦ by
    simp only [tomitaDeltaPowSym, BoundedBorelFunction.ofFunction_apply]
    exact (Complex.norm_exp_ofReal_mul_I _).le

/-- Strong continuity of the modular unitary group $t \mapsto \Delta^{it} v$. -/
lemma tomitaDeltaPow_continuous_apply (v : K) :
    Continuous (fun t : ℝ ↦ tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t v) := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep; rw [continuous_iff_continuousAt]; intro t₀
  have hlim := H.spectralPVM.tendsto_integral_apply_filter_of_dominated_convergence (M := 1)
    (l := 𝓝 t₀) (F := tomitaDeltaPowSym M Ω hΩ_cyc hΩ_sep)
    (f := tomitaDeltaPowSym M Ω hΩ_cyc hΩ_sep t₀) v
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
      simp only [tomitaDeltaPowSym, BoundedBorelFunction.ofFunction_apply]
      exact (Complex.norm_exp_ofReal_mul_I _).le)
    (Eventually.of_forall fun z ↦ by
      simp only [tomitaDeltaPowSym, BoundedBorelFunction.ofFunction_apply]
      exact (by fun_prop : Continuous (fun t : ℝ ↦
        Complex.exp (↑(t * Real.log ((2 - z.val.re) / z.val.re)) * Complex.I))).continuousAt)
  change Tendsto (fun t : ℝ ↦ (H.borelCalculus (tomitaDeltaPowSym M Ω hΩ_cyc hΩ_sep t)) v)
    (𝓝 t₀) (𝓝 ((H.borelCalculus (tomitaDeltaPowSym M Ω hΩ_cyc hΩ_sep t₀)) v))
  simpa only [H.integral_spectralPVM] using hlim

/-- The modular unitary group fixes the cyclic separating vector: $\Delta^{it}\Omega = \Omega$. -/
lemma tomitaDeltaPow_omega (t : ℝ) : tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t Ω = Ω := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  have hnorm : ‖(tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t - 1) Ω‖ ^ 2 = 0 := by
    rw [show (tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t - 1) Ω =
          H.borelCalculus (tomitaDeltaPowSym M Ω hΩ_cyc hΩ_sep t - 1) Ω by
        rw [map_sub H.borelCalculus, map_one H.borelCalculus]; rfl, H.norm_sq_borelCalculus_apply]
    have hH_diag : ∫ z : spectrum ℂ H, ‖z.val - 1‖ ^ 2 ∂(H.diagMeasure Ω) = 0 := by
      have h2 : ‖H.borelCalculus (H.spectrumId - 1) Ω‖ ^ 2 = 0 := by
        rw [map_sub H.borelCalculus, map_one H.borelCalculus, H.borelCalculus_spectrumId,
          sub_apply, one_apply_eq_self, tomitaH_omega, sub_self, norm_zero, sq, mul_zero]
      rw [H.norm_sq_borelCalculus_apply] at h2
      simpa [ContinuousLinearMap.spectrumId_apply] using h2
    have hae : ∀ᵐ z ∂(H.diagMeasure Ω), z.val = 1 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        ((by fun_prop : Continuous fun z : spectrum ℂ H ↦ ‖z.val - (1 : ℂ)‖ ^ 2
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hH_diag] with
        z hz
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
    refine integral_eq_zero_of_ae ?_; filter_upwards [hae] with z hz
    simp only [sub_apply, one_apply, tomitaDeltaPowSym, BoundedBorelFunction.ofFunction_apply,
      hz, Complex.one_re]; norm_num
  have hdiff := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hdiff; exact hdiff
private lemma tomitaH_proj_endpoints_zero :
    ∀ᶠ z in (tomitaH M Ω hΩ_cyc hΩ_sep).spectralPVM.ae, 0 < z.val.re ∧ z.val.re < 2 := by
  classical
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  let Z0 : Set (spectrum ℂ H) := {z | z.val.re = 0}; let Z2 : Set (spectrum ℂ H) :=
      {z | z.val.re = 2}
  have hZ0_m : MeasurableSet Z0 :=
    measurableSet_eq_fun (tomitaH_re_measurable M Ω hΩ_cyc hΩ_sep) measurable_const
  have hZ2_m : MeasurableSet Z2 :=
    measurableSet_eq_fun (tomitaH_re_measurable M Ω hΩ_cyc hΩ_sep) measurable_const
  have hZ0_zero : H.spectralPVM.proj Z0 hZ0_m = 0 := by
    have hmul : H * H.spectralPVM.proj Z0 hZ0_m = 0 := by
      rw [show H * H.spectralPVM.proj Z0 hZ0_m =
            H.borelCalculus (H.spectrumId * BoundedBorelFunction.indicator Z0 hZ0_m 1) by
          rw [map_mul H.borelCalculus, H.borelCalculus_spectrumId, H.borelCalculus_indicator],
        ← map_zero H.borelCalculus]
      congr 1; ext z; by_cases hz : z ∈ Z0
      · have hz0 : z.val = 0 :=
          Complex.ext hz (tomitaH_spectrum_complex_bounds M Ω hΩ_cyc hΩ_sep z.property).1
        simp [ContinuousLinearMap.spectrumId_apply, hz, hz0]
      · simp [hz]
    ext1 u; refine tomitaH_injective M Ω hΩ_cyc hΩ_sep ?_
    change H (H.spectralPVM.proj Z0 hZ0_m u) = H (0 : K); rw [map_zero]; exact congr($hmul u)
  have hZ2_zero : H.spectralPVM.proj Z2 hZ2_m = 0 := by
    have hmul : ((2 : ℝ) • (1 : K →L[ℂ] K) - H) * H.spectralPVM.proj Z2 hZ2_m = 0 := by
      rw [show (2 : ℝ) • (1 : K →L[ℂ] K) - H = H.borelCalculus ((2 : ℂ) • 1 - H.spectrumId) by
            rw [map_sub H.borelCalculus, map_smul H.borelCalculus, map_one H.borelCalculus,
              H.borelCalculus_spectrumId]; rfl,
          ← H.borelCalculus_indicator hZ2_m, ← map_mul H.borelCalculus, ← map_zero H.borelCalculus]
      congr 1; ext z; by_cases hz : z ∈ Z2
      · have hz2 : z.val = 2 :=
          Complex.ext hz (tomitaH_spectrum_complex_bounds M Ω hΩ_cyc hΩ_sep z.property).1
        simp [ContinuousLinearMap.spectrumId_apply, hz, hz2]
      · simp [hz]
    ext1 u; refine two_sub_tomitaH_injective M Ω hΩ_cyc hΩ_sep ?_
    change ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (H.spectralPVM.proj Z2 hZ2_m u) =
      ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (0 : K); rw [map_zero]; exact congr($hmul u)
  filter_upwards [(H.spectralPVM.proj_eq_zero_iff_compl_mem_ae Z0 hZ0_m).mp hZ0_zero,
    (H.spectralPVM.proj_eq_zero_iff_compl_mem_ae Z2 hZ2_m).mp hZ2_zero] with z h0 h2
  have ⟨_, hge0, hle2⟩ := tomitaH_spectrum_complex_bounds M Ω hΩ_cyc hΩ_sep z.property
  exact ⟨lt_of_le_of_ne hge0 (Ne.symm h0), lt_of_le_of_ne hle2 h2⟩
private def tomitaCutoffSet (n : ℕ) : Set (spectrum ℂ (tomitaH M Ω hΩ_cyc hΩ_sep)) :=
  {z | (1 : ℝ) / (n + 1 : ℝ) ≤ z.val.re ∧ z.val.re ≤ 2 - (1 : ℝ) / (n + 1 : ℝ)}
private lemma measurableSet_cutoff (n : ℕ) :
    MeasurableSet (tomitaCutoffSet M Ω hΩ_cyc hΩ_sep n) :=
  (measurableSet_le measurable_const (tomitaH_re_measurable M Ω hΩ_cyc hΩ_sep)).inter
    (measurableSet_le (tomitaH_re_measurable M Ω hΩ_cyc hΩ_sep) measurable_const)
private def tomitaCutoffProj (n : ℕ) : K →L[ℂ] K :=
  (tomitaH M Ω hΩ_cyc hΩ_sep).spectralPVM.proj (tomitaCutoffSet M Ω hΩ_cyc hΩ_sep n)
    (measurableSet_cutoff M Ω hΩ_cyc hΩ_sep n)
private lemma tomitaSpecProj_tendsto_self (v : K) :
    Tendsto (fun n : ℕ ↦ tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n v) atTop (𝓝 v) := by
  classical
  let H := tomitaH M Ω hΩ_cyc hΩ_sep; let I := tomitaCutoffSet M Ω hΩ_cyc hΩ_sep
  have hlim : Tendsto (fun n : ℕ ↦ H.spectralPVM.integral
      (BoundedBorelFunction.indicator (I n) (measurableSet_cutoff M Ω hΩ_cyc hΩ_sep n) 1) v)
      atTop (𝓝 (H.spectralPVM.integral 1 v)) := by
    refine H.spectralPVM.tendsto_integral_apply_filter_of_dominated_convergence (M := 1) v
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ by
        rw [BoundedBorelFunction.indicator_apply]; by_cases hz : z ∈ I n <;> simp [hz]) ?_
    filter_upwards [H.spectralPVM.ae_diag_of_ae v
      (tomitaH_proj_endpoints_zero M Ω hΩ_cyc hΩ_sep)] with z ⟨hz0, hz2⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hz0 (sub_pos.mpr hz2))
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hlt : (1 : ℝ) / (n + 1 : ℝ) < min z.val.re (2 - z.val.re) :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
    rw [BoundedBorelFunction.indicator_apply, Set.indicator_of_mem
      (⟨(hlt.trans_le (min_le_left _ _)).le, by linarith [hlt.trans_le (min_le_right _ _)]⟩ :
        z ∈ I n)]
  rw [H.integral_spectralPVM, map_one H.borelCalculus, one_apply_eq_self] at hlim
  exact hlim.congr fun n ↦ by rw [H.borelCalculus_indicator]; rfl

end ModularGroup

/-! ### Section 2: Sylvester Uniqueness and Contour Integral Identity -/

section ContourSylvester

private lemma clm_exp_add {X Y : K →L[ℂ] K} (h : Commute X Y) : exp (X + Y) = exp X * exp Y :=
  exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    ((expSeries_radius_eq_top ℂ (K →L[ℂ] K)).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℂ (K →L[ℂ] K)).symm ▸ edist_lt_top _ _)
private lemma clm_norm_exp_le (X : K →L[ℂ] K) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  have hterm (n : ℕ) : ‖((n.factorial : ℂ)⁻¹) • X ^ n‖ ≤ ‖X‖ ^ n / (n.factorial : ℝ) := by
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    cases n with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := K)
    | succ k => exact norm_pow_le' X (Nat.succ_pos k)
  have hs_r := Real.summable_pow_div_factorial ‖X‖
  have hs_n := hs_r.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc ‖exp X‖ = ‖∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • X ^ n‖ :=
        congrArg norm (exp_series_hasSum_exp' (𝕂 := ℂ) X).tsum_eq.symm
    _ ≤ ∑' n : ℕ, ‖((n.factorial : ℂ)⁻¹) • X ^ n‖ := norm_tsum_le_tsum_norm hs_n
    _ ≤ ∑' n : ℕ, ‖X‖ ^ n / (n.factorial : ℝ) := hs_n.tsum_le_tsum hterm hs_r
    _ = Real.exp ‖X‖ := by rw [Real.exp_eq_exp_ℝ, exp_eq_tsum_div]
private lemma sylvester_unique_of_exp_neg_decay {P Q Z : K →L[ℂ] K} {c : ℝ} (hc : 0 < c)
    (hP : ∀ t : ℝ, 0 ≤ t → ‖exp ((-t : ℝ) • P)‖ ≤ Real.exp (-c * t))
    (hQ : ∀ t : ℝ, 0 ≤ t → ‖exp ((-t : ℝ) • Q)‖ ≤ Real.exp (-c * t))
    (hPQ : P * Z + Z * Q = 0) : Z = 0 := by
  let f : ℝ → K →L[ℂ] K := fun t ↦ exp ((-t : ℝ) • P) * Z * exp ((-t : ℝ) • Q)
  have hderiv (t : ℝ) : HasDerivAt f 0 t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ exp ((-r : ℝ) • P)) (exp ((-t : ℝ) • P) * (-P)) t := by
      simpa only [smul_neg, neg_smul] using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-P) t
    have h2 : HasDerivAt (fun r : ℝ ↦ exp ((-r : ℝ) • Q)) ((-Q) * exp ((-t : ℝ) • Q)) t := by
      simpa only [smul_neg, neg_smul] using hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-Q) t
    exact (show exp ((-t : ℝ) • P) * (-P) * Z * exp ((-t : ℝ) • Q) +
        exp ((-t : ℝ) • P) * Z * ((-Q) * exp ((-t : ℝ) • Q)) = 0 by
      calc _ = -(exp ((-t : ℝ) • P) * (P * Z + Z * Q) * exp ((-t : ℝ) • Q)) := by noncomm_ring
        _ = 0 := by rw [hPQ, mul_zero, zero_mul, neg_zero]) ▸ ((h1.mul_const Z).mul h2)
  have hconst (t : ℝ) : f t = Z := by
    simpa [f] using is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
      (fun r ↦ (hderiv r).deriv) t 0
  have hnorm_le (t : ℝ) (ht : 0 ≤ t) : ‖Z‖ ≤ Real.exp (-2 * c * t) * ‖Z‖ :=
    calc ‖Z‖ = ‖f t‖ := congrArg norm (hconst t).symm
      _ ≤ (‖exp ((-t : ℝ) • P)‖ * ‖Z‖) * ‖exp ((-t : ℝ) • Q)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (Real.exp (-c * t) * ‖Z‖) * Real.exp (-c * t) := mul_le_mul
          (mul_le_mul_of_nonneg_right (hP t ht) (norm_nonneg _)) (hQ t ht) (norm_nonneg _)
          (by positivity)
      _ = Real.exp (-2 * c * t) * ‖Z‖ := by
          rw [mul_right_comm, ← Real.exp_add, show -c * t + -c * t = -2 * c * t by ring]
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-2 * c * t) * ‖Z‖) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by linarith : -2 * c < 0) tendsto_id)).mul_const ‖Z‖
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto hlim
    ((eventually_ge_atTop (0 : ℝ)).mono hnorm_le)) (norm_nonneg Z))
private lemma norm_exp_I_mul_sa_le_one {A : K →L[ℂ] K} (hA_sa : IsSelfAdjoint A) (r : ℝ) :
    ‖exp ((Complex.I * (r : ℂ)) • A)‖ ≤ 1 := by
  let W : K →L[ℂ] K := exp ((Complex.I * (r : ℂ)) • A)
  have hstar : star W = exp ((-(Complex.I * (r : ℂ))) • A) := by
    refine ((exp_series_hasSum_exp' (𝕂 := ℂ) ((Complex.I * (r : ℂ)) • A)).map
      (starAddEquiv : (K →L[ℂ] K) ≃+ (K →L[ℂ] K)) continuous_star).unique
      ((exp_series_hasSum_exp' (𝕂 := ℂ) ((-(Complex.I * (r : ℂ))) • A)).congr_fun fun n ↦ ?_)
    change star (((n.factorial : ℂ)⁻¹) • ((Complex.I * (r : ℂ)) • A) ^ n) = _
    rw [star_smul, star_pow, star_smul, hA_sa.star_eq, RCLike.star_def, map_inv₀, map_natCast,
      map_mul, Complex.conj_I, Complex.conj_ofReal,
      show -Complex.I * (r : ℂ) = -(Complex.I * (r : ℂ)) by ring]
  have hsq : ‖W‖ * ‖W‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, hstar,
      ← clm_exp_add ((Commute.refl A).smul_left _ |>.smul_right _), ← add_smul, neg_add_cancel,
      zero_smul, exp_zero]; exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg W]
private lemma norm_exp_I_mul_sa_strip {A : K →L[ℂ] K} (hA_sa : IsSelfAdjoint A) {w : ℂ}
    (him : |w.im| ≤ 1 / 2) : ‖exp ((Complex.I * w) • A)‖ ≤ Real.exp ((1 / 2) * ‖A‖) := by
  rw [show (Complex.I * w) • A = (Complex.I * (w.re : ℂ)) • A + ((-w.im : ℝ) : ℂ) • A by
      rw [← add_smul]; congr 1; apply Complex.ext <;> simp,
    clm_exp_add ((Commute.refl A).smul_left _ |>.smul_right _)]
  have hreal : ‖exp (((-w.im : ℝ) : ℂ) • A)‖ ≤ Real.exp ((1 / 2) * ‖A‖) :=
    (clm_norm_exp_le _).trans (Real.exp_le_exp.mpr (by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      exact mul_le_mul_of_nonneg_right him (norm_nonneg A)))
  exact (norm_mul_le _ _).trans ((mul_le_mul (norm_exp_I_mul_sa_le_one hA_sa w.re) hreal
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
private lemma complex_sinh_ne_zero_of_abs_im_le_half {w : ℂ} (hw : w ≠ 0)
    (him : |w.im| ≤ 1 / 2) : Complex.sinh (Real.pi * w) ≠ 0 := by
  intro h0; rw [Complex.sinh, div_eq_zero_iff] at h0
  rcases h0 with hsub | h2
  · have hexp : Complex.exp (2 * (Real.pi * w)) = 1 := by
      calc Complex.exp (2 * (Real.pi * w))
        _ = Complex.exp (Real.pi * w) * Complex.exp (Real.pi * w) := by
            rw [← Complex.exp_add]; ring_nf
        _ = Complex.exp (-(Real.pi * w)) * Complex.exp (Real.pi * w) := by rw [sub_eq_zero.mp hsub]
        _ = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rcases Complex.exp_eq_one_iff.mp hexp with ⟨k, hk⟩
    have hre := congrArg Complex.re hk; have him' := congrArg Complex.im hk
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, sub_zero, zero_mul, add_zero, mul_one] at hre him'
    have hwim : w.im = k := by nlinarith [Real.pi_pos]
    rw [hwim] at him
    have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast (by linarith : |(k : ℝ)| < 1))
    rw [hk0, Int.cast_zero] at hwim
    exact hw (Complex.ext (by simp; nlinarith [Real.pi_pos]) (by simpa using hwim))
  · norm_num at h2
private lemma complex_norm_sinh_ge_real_sinh (x y : ℝ) :
    Real.sinh |x| ≤ ‖Complex.sinh ((x : ℂ) + y * Complex.I)‖ := by
  rw [Complex.sinh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, Real.sinh_eq]
  have hrev := abs_norm_sub_norm_le (Complex.exp ((x : ℂ) + y * Complex.I))
    (Complex.exp (-((x : ℂ) + y * Complex.I)))
  rw [Complex.norm_exp, Complex.norm_exp] at hrev; simp only [Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
    add_zero, Complex.neg_re] at hrev
  exact (show Real.exp |x| - Real.exp (-|x|) = |Real.exp x - Real.exp (-x)| by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    · rw [abs_of_nonpos hx, neg_neg,
        abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))), neg_sub]) ▸
    div_le_div_of_nonneg_right hrev (by norm_num)
private def tomitaKernel (s τ : ℝ) : ℂ :=
  Complex.exp (-(2 * s : ℂ) * Complex.I * τ) / (2 * (Real.cosh (Real.pi * τ) : ℂ))
private lemma norm_exp_div_two_cosh (s τ : ℝ) :
    ‖Complex.exp (-(2 * s : ℂ) * Complex.I * τ) / (2 * (Real.cosh (Real.pi * τ) : ℂ))‖ =
      (2 * Real.cosh (Real.pi * τ))⁻¹ := by
  rw [norm_div, show -(2 * s : ℂ) * Complex.I * τ = ↑(-(2 * s * τ)) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos _).le, one_div]
private lemma continuous_exp_div_two_cosh (s : ℝ) : Continuous (tomitaKernel s) :=
  (Complex.continuous_exp.comp (by fun_prop)).div (by fun_prop) fun τ ↦
    mul_ne_zero two_ne_zero (by exact_mod_cast (Real.cosh_pos _).ne')
private lemma integrable_inv_two_cosh_pi :
    Integrable (fun τ : ℝ ↦ (2 * Real.cosh (Real.pi * τ))⁻¹) := by
  have hint_pos : Integrable ((Set.Ici (0 : ℝ)).indicator (fun τ : ℝ ↦ Real.exp (-Real.pi * τ))) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (μ := volume)).mpr
      (integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos])
        (0 : ℝ))).integrable_indicator measurableSet_Ici
  refine (hint_pos.add hint_pos.comp_neg).mono' (Continuous.aestronglyMeasurable
    (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity)) (Eventually.of_forall fun τ ↦ ?_)
  have hpos : 0 < 2 * Real.cosh (Real.pi * τ) := by positivity
  have hnn (t : ℝ) := Set.indicator_nonneg (s := Set.Ici (0 : ℝ))
    (f := fun r : ℝ ↦ Real.exp (-Real.pi * r)) (fun _ _ ↦ (Real.exp_pos _).le) t
  have h1 : ‖(2 * Real.cosh (Real.pi * τ))⁻¹‖ ≤ Real.exp (-Real.pi * |τ|) := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_le_comm₀ hpos (Real.exp_pos _),
      ← Real.exp_neg, neg_mul, neg_neg, Real.cosh_eq]
    rcases le_total 0 τ with hτ | hτ
    · rw [abs_of_nonneg hτ]; linarith [Real.exp_pos (-(Real.pi * τ))]
    · rw [abs_of_nonpos hτ, mul_neg]; linarith [Real.exp_pos (Real.pi * τ)]
  refine h1.trans ?_; rw [Pi.add_apply]
  rcases le_total 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ, Set.indicator_of_mem (Set.mem_Ici.mpr hτ)]; linarith [hnn (-τ)]
  · rw [abs_of_nonpos hτ, Set.indicator_of_mem (Set.mem_Ici.mpr (neg_nonneg.mpr hτ))]
    linarith [hnn τ]
private lemma integral_inv_rect_tendsto :
    Tendsto (fun R : ℝ ↦
      ((∫ x : ℝ in (-R)..R, ((x : ℂ) + (-1 / 2 : ℝ) * Complex.I)⁻¹) -
        (∫ x : ℝ in (-R)..R, ((x : ℂ) + (1 / 2 : ℝ) * Complex.I)⁻¹)) +
      Complex.I • (∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((R : ℂ) + y * Complex.I)⁻¹) -
      Complex.I • (∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (((-R : ℝ) : ℂ) + y * Complex.I)⁻¹))
      atTop (𝓝 (2 * Real.pi * Complex.I)) := by
  have hhoriz : Tendsto (fun R : ℝ ↦ (∫ x : ℝ in (-R)..R, ((x : ℂ) + (-1 / 2 : ℝ) * Complex.I)⁻¹) -
      (∫ x : ℝ in (-R)..R, ((x : ℂ) + (1 / 2 : ℝ) * Complex.I)⁻¹))
      atTop (𝓝 (2 * Real.pi * Complex.I)) := by
    have heq (R : ℝ) : (∫ x : ℝ in (-R)..R, ((x : ℂ) + (-1 / 2 : ℝ) * Complex.I)⁻¹) -
        (∫ x : ℝ in (-R)..R, ((x : ℂ) + (1 / 2 : ℝ) * Complex.I)⁻¹) =
        (2 * Complex.I) * ((Real.arctan (2 * R) - Real.arctan (-(2 * R)) : ℝ) : ℂ) := by
      have hint (c₀ : ℝ) (hc₀ : c₀ ≠ 0) :
          IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) + (c₀ : ℂ) * Complex.I)⁻¹) volume (-R) R :=
        (Continuous.inv₀ (by fun_prop) fun x h0 ↦ hc₀ (by
          have := congrArg Complex.im h0; simpa using this)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub (hint (-1 / 2) (by norm_num))
        (hint (1 / 2) (by norm_num))]
      have hsub (x : ℝ) : ((x : ℂ) + (-1 / 2 : ℝ) * Complex.I)⁻¹ -
          ((x : ℂ) + (1 / 2 : ℝ) * Complex.I)⁻¹ =
          (2 * Complex.I) * (((2 : ℝ) * (1 + (2 * x) ^ 2)⁻¹ : ℝ) : ℂ) := by
        have hden : ((1 + (2 * x) ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : 0 < 1 + (2 * x) ^ 2).ne'
        rw [inv_sub_inv (a := (x : ℂ) + (-1 / 2 : ℝ) * Complex.I)
            (b := (x : ℂ) + (1 / 2 : ℝ) * Complex.I)
            (fun h0 ↦ by have := congrArg Complex.im h0; simp at this)
            (fun h0 ↦ by have := congrArg Complex.im h0; simp at this),
          show ((x : ℂ) + (-1 / 2 : ℝ) * Complex.I) * ((x : ℂ) + (1 / 2 : ℝ) * Complex.I) =
            ((1 + (2 * x) ^ 2 : ℝ) : ℂ) / 4 by push_cast; ring_nf; simp [Complex.I_sq]; ring,
          show ((x : ℂ) + (1 / 2 : ℝ) * Complex.I) - ((x : ℂ) + (-1 / 2 : ℝ) * Complex.I) =
            Complex.I by push_cast; ring]
        push_cast; field_simp [hden]; ring
      simp_rw [hsub]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      congr 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ Real.arctan (2 * t))
        (f' := fun x : ℝ ↦ (2 : ℝ) * (1 + (2 * x) ^ 2)⁻¹)
        (fun x _ ↦ (show 1 / (1 + (2 * x) ^ 2) * (2 * 1) = (2 : ℝ) * (1 + (2 * x) ^ 2)⁻¹ by ring) ▸
          (Real.hasDerivAt_arctan (2 * x)).comp x ((hasDerivAt_id x).const_mul 2))
        ((continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x ↦ by
          positivity)).intervalIntegrable _ _)]; simp [mul_neg]
    simp_rw [heq]
    exact (show (2 * Complex.I) * (Real.pi : ℂ) = 2 * Real.pi * Complex.I by ring) ▸
      ((Complex.continuous_ofReal.tendsto _).comp
        ((show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring) ▸
          ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
            (Tendsto.const_mul_atTop zero_lt_two tendsto_id)).sub
          ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
            (tendsto_neg_atTop_atBot.comp
              (Tendsto.const_mul_atTop zero_lt_two tendsto_id))))).const_mul (2 * Complex.I)
  have hvert (ε : ℝ) (hε : |ε| = 1) : Tendsto (fun R : ℝ ↦
      Complex.I • ∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (((ε * R : ℝ) : ℂ) + y * Complex.I)⁻¹)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ R⁻¹) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [norm_smul, Complex.norm_I, one_mul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := R⁻¹)
      (f := fun y : ℝ ↦ (((ε * R : ℝ) : ℂ) + y * Complex.I)⁻¹) (a := -1 / 2) (b := 1 / 2)
      fun y _ ↦ by
        rw [norm_inv]; refine inv_anti₀ hR ?_
        calc R = |(((ε * R : ℝ) : ℂ) + y * Complex.I).re| := by simp [abs_mul, hε, abs_of_pos hR]
          _ ≤ ‖(((ε * R : ℝ) : ℂ) + y * Complex.I)‖ := Complex.abs_re_le_norm _
    rwa [show |(1 / 2 : ℝ) - -1 / 2| = 1 by norm_num, mul_one] at hle
  simpa using (hhoriz.add (by simpa using hvert 1 (by norm_num) : Tendsto (fun R : ℝ ↦
    Complex.I • ∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((R : ℂ) + y * Complex.I)⁻¹) atTop (𝓝 0))).sub
    (by simpa using hvert (-1) (by norm_num) : Tendsto (fun R : ℝ ↦
      Complex.I • ∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (((-R : ℝ) : ℂ) + y * Complex.I)⁻¹)
      atTop (𝓝 0))
private lemma tendsto_sinh_pi_rem :
    Tendsto (fun w : ℂ ↦ (Real.pi * w - Complex.sinh (Real.pi * w)) / (w ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
  have hbound (w : ℂ) (hw : ‖w‖ ≤ (2 * Real.pi)⁻¹) :
      ‖Complex.sinh (Real.pi * w) - Real.pi * w‖ ≤ ‖Real.pi * w‖ ^ 3 * Real.exp 1 := by
    let z := Real.pi * w
    have hz1 : ‖z‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have := mul_le_mul_of_nonneg_left hw Real.pi_pos.le
      have : Real.pi * (2 * Real.pi)⁻¹ = 1 / 2 := by field_simp [Real.pi_ne_zero]
      linarith
    have hshift : HasSum (fun n : ℕ ↦ z ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℂ))
        (Complex.sinh z - z) := by simpa using (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_sinh z)
    have hterm (n : ℕ) : ‖z ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℂ)‖ ≤
        ‖z‖ ^ 3 * (n.factorial : ℝ)⁻¹ := by
      rw [norm_div, norm_pow, Complex.norm_natCast, div_eq_mul_inv]
      exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hz1 (by omega))
        (inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (by omega)))
        (by positivity) (by positivity)
    have hs_exp : Summable (fun n : ℕ ↦ ‖z‖ ^ 3 * (n.factorial : ℝ)⁻¹) :=
      ((Real.summable_pow_div_factorial 1).mul_left (‖z‖ ^ 3)).congr fun _ ↦ by
        simp [div_eq_mul_inv]
    have hs_norm := hs_exp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    rw [← hshift.tsum_eq]
    exact ((norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hterm hs_exp)).trans_eq
      (by rw [tsum_mul_left, Real.exp_eq_exp_ℝ, exp_eq_tsum_div]; simp [div_eq_mul_inv, z,
        abs_of_pos Real.pi_pos])
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0
    (by positivity : 0 < min ((2 * Real.pi)⁻¹) (ε / (Real.pi ^ 3 * Real.exp 1 + 1)))),
    self_mem_nhdsWithin] with w hw hwne
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hwne; rw [Metric.mem_ball, dist_zero_right] at hw
  rw [dist_zero_right, norm_div, norm_pow, norm_sub_rev]
  have h2 := hbound w (hw.trans_le (min_le_left _ _)).le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_pow] at h2
  have hdiv : ‖Complex.sinh (Real.pi * w) - Real.pi * w‖ / ‖w‖ ^ 2 ≤
      Real.pi ^ 3 * Real.exp 1 * ‖w‖ := by
    rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hwne))]; linarith [h2]
  have hden : (0 : ℝ) < Real.pi ^ 3 * Real.exp 1 + 1 := by positivity
  have hlt := mul_lt_mul_of_pos_left (hw.trans_le (min_le_right _ _)) hden
  rw [mul_div_cancel₀ _ hden.ne'] at hlt; nlinarith [norm_nonneg w]
private lemma contour_sylvester_identity {A B : K →L[ℂ] K} (hA_sa : IsSelfAdjoint A) (s : ℝ)
    (u v : K) :
    (Real.exp s : ℂ) * (∫ τ : ℝ, tomitaKernel s τ *
      ⟪u, (exp ((-1 / 2 : ℂ) • A) * exp ((Complex.I * τ) • A) * B *
        exp ((Complex.I * (-τ)) • A) * exp ((1 / 2 : ℂ) • A)) v⟫_ℂ) +
    (Real.exp (-s) : ℂ) * (∫ τ : ℝ, tomitaKernel s τ *
      ⟪u, (exp ((1 / 2 : ℂ) • A) * exp ((Complex.I * τ) • A) * B *
        exp ((Complex.I * (-τ)) • A) * exp ((-1 / 2 : ℂ) • A)) v⟫_ℂ) = ⟪u, B v⟫_ℂ := by
  let U : ℂ → K →L[ℂ] K := fun w ↦ exp ((Complex.I * w) • A)
  let Φ : ℂ → ℂ := fun w ↦ Complex.exp (-(2 * s : ℂ) * Complex.I * w) * ⟪u, (U w * B * U (-w)) v⟫_ℂ
  have hU_diff : Differentiable ℂ U :=
    (show U = fun w : ℂ ↦ exp (w • (Complex.I • A)) by
      ext1 w; simp only [U, smul_smul, mul_comm w Complex.I]) ▸
      differentiable_exp_smul_const ℂ (Complex.I • A)
  have hΦ_diff : Differentiable ℂ Φ :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).mul
      (((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ K v)).differentiable.comp
        ((hU_diff.mul_const B).mul (hU_diff.comp differentiable_neg)))
  have hΦ0 : Φ 0 = ⟪u, B v⟫_ℂ := by simp [Φ, U]
  let G : ℂ → ℂ := fun w ↦ Φ w / Complex.sinh (Real.pi * w); let c : ℂ := ⟪u, B v⟫_ℂ
  let Hhol : ℂ → ℂ := fun w ↦ if w = 0 then deriv Φ 0 / Real.pi else G w - c / (Real.pi * w)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hHhol_cont0 : ContinuousAt Hhol 0 := by
    have hslope_Φ : Tendsto (fun w : ℂ ↦ (Φ w - Φ 0) / w) (𝓝[≠] 0) (𝓝 (deriv Φ 0)) := by
      simpa [slope_def_field, smul_eq_mul, div_eq_inv_mul] using
        (hΦ_diff 0).hasDerivAt.tendsto_slope_zero
    have hslope_sh : Tendsto (fun w : ℂ ↦ Complex.sinh (Real.pi * w) / w) (𝓝[≠] 0) (𝓝 Real.pi) := by
      have hd : HasDerivAt (fun w : ℂ ↦ Complex.sinh ((Real.pi : ℂ) * w)) (Real.pi : ℂ) 0 := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_sinh ((Real.pi : ℂ) * (0 : ℂ))).comp
          (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ))
      simpa [slope_def_field, smul_eq_mul, div_eq_inv_mul, Complex.sinh_zero] using
        hd.tendsto_slope_zero
    have htend : Tendsto Hhol (𝓝[≠] 0) (𝓝 (deriv Φ 0 / Real.pi)) := by
      refine (show Tendsto (fun w : ℂ ↦ ((Φ w - Φ 0) / w) / (Complex.sinh (Real.pi * w) / w) +
          (c / Real.pi) * ((Real.pi * w - Complex.sinh (Real.pi * w)) / w ^ 2) /
            (Complex.sinh (Real.pi * w) / w)) (𝓝[≠] 0) (𝓝 (deriv Φ 0 / Real.pi)) by
        simpa using (hslope_Φ.div hslope_sh hpi).add
          ((tendsto_sinh_pi_rem.const_mul (c / Real.pi)).div hslope_sh hpi)).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with w hw hwne
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hwne
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hsh :=
        complex_sinh_ne_zero_of_abs_im_le_half hwne ((Complex.abs_im_le_norm w).trans hw.le)
      have hsh' : Complex.sinh (w * Real.pi) ≠ 0 := by rwa [mul_comm]
      simp only [Hhol, hwne, ↓reduceIte, G, hΦ0]
      change ((Φ w - c) / w) / (Complex.sinh (Real.pi * w) / w) +
          (c / Real.pi) * ((Real.pi * w - Complex.sinh (Real.pi * w)) / w ^ 2) /
            (Complex.sinh (Real.pi * w) / w) = Φ w / Complex.sinh (Real.pi * w) - c / (Real.pi * w)
      field_simp [hsh, hsh', hpi, hwne]; ring
    rw [Metric.continuousAt_iff']; intro ε hε
    filter_upwards [eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp htend) ε hε)] with w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [Hhol, hε]
    · simpa [Hhol] using hw hw0
  have hHhol_diff {w : ℂ} (hw0 : w ≠ 0) (him : |w.im| ≤ 1 / 2) : DifferentiableAt ℂ Hhol w :=
    (((hΦ_diff w).div (((Complex.hasDerivAt_sinh ((Real.pi : ℂ) * w)).comp w
        ((hasDerivAt_id w).const_mul (Real.pi : ℂ))).differentiableAt)
        (complex_sinh_ne_zero_of_abs_im_le_half hw0 him)).sub
      ((differentiableAt_const c).div ((differentiable_id.const_mul (Real.pi : ℂ)) w)
        (mul_ne_zero hpi hw0))).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ne.mem_nhds hw0] with z hz; simp [Hhol, G, hz])
  let M_const : ℝ := Real.exp ‖A‖ * ‖B‖ * ‖u‖ * ‖v‖
  have hinner_strip {w : ℂ} (him : |w.im| ≤ 1 / 2) : ‖⟪u, (U w * B * U (-w)) v⟫_ℂ‖ ≤ M_const :=
    calc ‖⟪u, (U w * B * U (-w)) v⟫_ℂ‖ ≤ ‖u‖ * (‖U w * B * U (-w)‖ * ‖v‖) :=
          (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ ‖u‖ * ((Real.exp ((1 / 2) * ‖A‖) * ‖B‖ * Real.exp ((1 / 2) * ‖A‖)) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
            (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              (norm_exp_I_mul_sa_strip hA_sa him) (norm_nonneg _)))
              (norm_exp_I_mul_sa_strip hA_sa (by simpa using him)) (norm_nonneg _)
              (by positivity))) (norm_nonneg _)) (norm_nonneg _)
      _ = M_const := by
          dsimp only [M_const]; rw [mul_right_comm (Real.exp _), ← Real.exp_add]; ring_nf
  let rectInt : (ℂ → ℂ) → ℝ → ℂ := fun f R ↦
    ((∫ x : ℝ in (-R)..R, f ((x : ℂ) + (-1 / 2 : ℝ) * Complex.I)) -
      (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (1 / 2 : ℝ) * Complex.I))) +
    Complex.I • (∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f ((R : ℂ) + y * Complex.I)) -
    Complex.I • (∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f (((-R : ℝ) : ℂ) + y * Complex.I))
  have hseg_split {a b : ℝ} (γ : ℝ → ℂ) (hγ_cont : Continuous γ)
      (hγ_ne : ∀ t ∈ Set.uIcc a b, γ t ≠ 0) (hγ_im : ∀ t ∈ Set.uIcc a b, |(γ t).im| ≤ 1 / 2) :
      ∫ t : ℝ in a..b, Hhol (γ t) =
        (∫ t : ℝ in a..b, G (γ t)) - (c / Real.pi) * (∫ t : ℝ in a..b, (γ t)⁻¹) := by
    rw [intervalIntegral.integral_congr (fun t ht ↦ by simp [Hhol, hγ_ne t ht] :
          Set.EqOn (fun t ↦ Hhol (γ t)) (fun t ↦ G (γ t) - c / (Real.pi * γ t)) (Set.uIcc a b)),
      intervalIntegral.integral_sub (f := fun t ↦ G (γ t)) (g := fun t ↦ c / (Real.pi * γ t))
        (ContinuousOn.intervalIntegrable fun t ht ↦
          ((hΦ_diff.continuous.comp hγ_cont).continuousAt.div
            (Complex.continuous_sinh.comp (continuous_const.mul hγ_cont)).continuousAt
            (complex_sinh_ne_zero_of_abs_im_le_half (hγ_ne t ht) (hγ_im t ht))).continuousWithinAt)
        (ContinuousOn.intervalIntegrable fun t ht ↦ (continuousAt_const.div
          ((continuous_const.mul hγ_cont).continuousAt)
          (mul_ne_zero hpi (hγ_ne t ht))).continuousWithinAt),
      ← intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hsplit (R : ℝ) (hR : 0 < R) : rectInt G R = (c / Real.pi) * rectInt Inv.inv R := by
    let z0 : ℂ := (-R : ℝ) + (-1 / 2 : ℝ) * Complex.I
    let w0 : ℂ := (R : ℝ) + (1 / 2 : ℝ) * Complex.I
    have ⟨hz_im, hw_im⟩ : z0.im = -1 / 2 ∧ w0.im = 1 / 2 := by simp [z0, w0]
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      Hhol z0 w0 {0} (Set.countable_singleton 0)
      (fun w hw ↦ by
        by_cases hw0 : w = 0
        · subst hw0; exact hHhol_cont0.continuousWithinAt
        · have h := hw.2; rw [hz_im, hw_im, Set.uIcc_of_le (by norm_num)] at h
          exact (hHhol_diff hw0
            (abs_le.mpr ⟨by linarith [h.1], h.2⟩)).continuousAt.continuousWithinAt)
      (fun w ⟨hw, hwne⟩ ↦ by
        have h := hw.2
        rw [hz_im, hw_im, min_eq_left (by norm_num), max_eq_right (by norm_num)] at h
        exact hHhol_diff (Set.mem_singleton_iff.not.mp hwne)
          (abs_le.mpr ⟨by linarith [h.1], h.2.le⟩))
    rw [show z0.re = -R by simp [z0], show w0.re = R by simp [w0], hz_im, hw_im] at h0
    have him_y : ∀ y ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ), |y| ≤ 1 / 2 := fun y hy ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hy; exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    rw [hseg_split (fun x : ℝ ↦ (x : ℂ) + (-1 / 2 : ℝ) * Complex.I) (by fun_prop)
          (fun x _ h ↦ by have := congrArg Complex.im h; simp at this)
          (fun x _ ↦ by simp; norm_num),
        hseg_split (fun x : ℝ ↦ (x : ℂ) + (1 / 2 : ℝ) * Complex.I) (by fun_prop)
          (fun x _ h ↦ by have := congrArg Complex.im h; simp at this) (fun x _ ↦ by simp),
        hseg_split (fun y : ℝ ↦ (R : ℂ) + y * Complex.I) (by fun_prop)
          (fun y _ h ↦ hR.ne' (by have := congrArg Complex.re h; simpa using this))
          (fun y hy ↦ by simpa using him_y y hy),
        hseg_split (fun y : ℝ ↦ ((-R : ℝ) : ℂ) + y * Complex.I) (by fun_prop)
          (fun y _ h ↦ hR.ne' (by have := congrArg Complex.re h; simpa using this))
          (fun y hy ↦ by simpa using him_y y hy)] at h0
    dsimp only [rectInt]; simp only [smul_eq_mul] at h0 ⊢; linear_combination h0
  let F_edge : ℝ → ℝ → ℂ := fun σ τ ↦ tomitaKernel s τ *
    ⟪u, (exp (((-σ / 2 : ℝ) : ℂ) • A) * exp ((Complex.I * τ) • A) * B *
      exp ((Complex.I * (-τ)) • A) * exp (((σ / 2 : ℝ) : ℂ) • A)) v⟫_ℂ
  have hU_shift (σ τ : ℝ) :
      U ((τ : ℂ) + (σ / 2 : ℝ) * Complex.I) =
        exp (((-σ / 2 : ℝ) : ℂ) • A) * exp ((Complex.I * τ) • A) ∧
      U (-((τ : ℂ) + (σ / 2 : ℝ) * Complex.I)) =
        exp ((Complex.I * (-τ)) • A) * exp (((σ / 2 : ℝ) : ℂ) • A) := by
    refine ⟨?_, ?_⟩
    · dsimp only [U]; rw [← clm_exp_add ((Commute.refl A).smul_left _ |>.smul_right _), ← add_smul]
      congr 2; apply Complex.ext <;> simp; ring
    · dsimp only [U]; rw [← clm_exp_add ((Commute.refl A).smul_left _ |>.smul_right _), ← add_smul]
      congr 2; apply Complex.ext <;> simp
  have hG_edge (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (τ : ℝ) :
      G ((τ : ℂ) + (σ / 2 : ℝ) * Complex.I) =
      (-σ * (2 * Complex.I)) * (Real.exp (σ * s) : ℂ) * F_edge σ τ := by
    have hsh : Complex.sinh (Real.pi * ((τ : ℂ) + (σ / 2 : ℝ) * Complex.I)) =
        (σ : ℂ) * Complex.I * (Real.cosh (Real.pi * τ) : ℂ) := by
      rcases hσ with rfl | rfl
      · rw [show (Real.pi : ℂ) * ((τ : ℂ) + (1 / 2 : ℝ) * Complex.I) =
            ((Real.pi * τ : ℝ) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring,
          Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, Complex.sin_pi_div_two,
          Complex.cos_pi_div_two, Complex.ofReal_cosh]; push_cast; ring
      · rw [show (Real.pi : ℂ) * ((τ : ℂ) + (-1 / 2 : ℝ) * Complex.I) =
            ((Real.pi * τ : ℝ) : ℂ) - (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring,
          Complex.sinh_sub, Complex.sinh_mul_I, Complex.cosh_mul_I, Complex.sin_pi_div_two,
          Complex.cos_pi_div_two, Complex.ofReal_cosh]; push_cast; ring
    have hexp : Complex.exp (-(2 * s : ℂ) * Complex.I * ((τ : ℂ) + (σ / 2 : ℝ) * Complex.I)) =
        (Real.exp (σ * s) : ℂ) * Complex.exp (-(2 * s : ℂ) * Complex.I * τ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; apply Complex.ext <;> simp; ring
    dsimp only [G, Φ, F_edge, tomitaKernel]; rw [hsh, hexp, (hU_shift σ τ).1, (hU_shift σ τ).2]
    have hch : (Real.cosh (Real.pi * τ) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
    have hσ_ne : (σ : ℂ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ_sq : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    simp only [mul_assoc]; field_simp [hch, Complex.I_ne_zero, hσ_ne]; ring_nf
    simp [Complex.I_sq, hσ_sq]
  have hF_edge_int (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : Integrable (F_edge σ) := by
    have hU_cont : Continuous (fun τ : ℝ ↦ exp ((Complex.I * (τ : ℂ)) • A)) :=
      hU_diff.continuous.comp Complex.continuous_ofReal
    have hU_neg : Continuous (fun τ : ℝ ↦ exp ((Complex.I * -(τ : ℂ)) • A)) := by
      simpa only [Function.comp_def, Complex.ofReal_neg] using hU_cont.comp continuous_neg
    refine (integrable_inv_two_cosh_pi.const_mul M_const).mono'
      ((continuous_exp_div_two_cosh s).mul (continuous_const.inner (((((continuous_const.mul
        hU_cont).mul continuous_const).mul hU_neg).mul continuous_const).clm_apply
        continuous_const))).aestronglyMeasurable (Eventually.of_forall fun τ ↦ ?_)
    have hσ_abs : |σ / 2| ≤ 1 / 2 := by rcases hσ with rfl | rfl <;> norm_num
    have hUeq : exp (((-σ / 2 : ℝ) : ℂ) • A) * exp ((Complex.I * τ) • A) * B *
        exp ((Complex.I * (-τ)) • A) * exp (((σ / 2 : ℝ) : ℂ) • A) =
        U ((τ : ℂ) + (σ / 2 : ℝ) * Complex.I) * B * U (-((τ : ℂ) + (σ / 2 : ℝ) * Complex.I)) := by
      rw [(hU_shift σ τ).1, (hU_shift σ τ).2]; noncomm_ring
    dsimp only [F_edge, tomitaKernel]
    rw [hUeq, norm_mul, norm_exp_div_two_cosh, mul_comm M_const]
    exact mul_le_mul_of_nonneg_left (hinner_strip (by simpa using hσ_abs)) (by positivity)
  have hG_vert_zero (ε : ℝ) (hε : |ε| = 1) : Tendsto (fun R : ℝ ↦
      Complex.I • ∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G (((ε * R : ℝ) : ℂ) + y * Complex.I))
      atTop (𝓝 0) := by
    have hsinh_inv : Tendsto (fun R : ℝ ↦ (Real.exp |s| * M_const) / Real.sinh (Real.pi * R))
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono' atTop ?_
        (((Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop Real.pi_pos tendsto_id)).atTop_add
          (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_div_const zero_lt_two))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      simp only [Function.comp_def, id_eq, Real.sinh_eq]
      linarith [Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos] : -(Real.pi * R) ≤ 0)]
    refine squeeze_zero_norm' ?_ hsinh_inv
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [norm_smul, Complex.norm_I, one_mul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (Real.exp |s| * M_const) / Real.sinh (Real.pi * R))
      (f := fun y : ℝ ↦ G (((ε * R : ℝ) : ℂ) + y * Complex.I)) (a := -1 / 2) (b := 1 / 2)
      fun y hy ↦ by
        rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hy
        have hyabs : |y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
        have hsh_ge : Real.sinh (Real.pi * R) ≤
            ‖Complex.sinh (Real.pi * (((ε * R : ℝ) : ℂ) + y * Complex.I))‖ := by
          rw [show (Real.pi : ℂ) * (((ε * R : ℝ) : ℂ) + y * Complex.I) =
              ((Real.pi * (ε * R) : ℝ) : ℂ) + (Real.pi * y : ℝ) * Complex.I by push_cast; ring]
          exact (show |Real.pi * (ε * R)| = Real.pi * R by
            rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, hε, one_mul, abs_of_pos hR]) ▸
            complex_norm_sinh_ge_real_sinh (Real.pi * (ε * R)) (Real.pi * y)
        have hexp_le : ‖Complex.exp (-(2 * s : ℂ) * Complex.I *
            (((ε * R : ℝ) : ℂ) + y * Complex.I))‖ ≤ Real.exp |s| := by
          rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
          rw [show (-(2 * s : ℂ) * Complex.I * (((ε * R : ℝ) : ℂ) + y * Complex.I)).re =
              2 * s * y by simp]
          have := mul_le_mul_of_nonneg_left hyabs (by positivity : 0 ≤ 2 * |s|)
          have hle2 : 2 * s * y ≤ 2 * |s| * |y| := (le_abs_self _).trans_eq (by
            rw [abs_mul, abs_mul, abs_of_pos zero_lt_two])
          linarith
        dsimp only [G, Φ]; rw [norm_div, norm_mul]
        exact div_le_div₀ (by positivity) (mul_le_mul hexp_le (hinner_strip (by simpa using hyabs))
          (norm_nonneg _) (Real.exp_pos _).le) (Real.sinh_pos_iff.mpr (by positivity)) hsh_ge
    rwa [show |(1 / 2 : ℝ) - -1 / 2| = 1 by norm_num, mul_one] at hle
  have hG_horiz (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R, G ((x : ℂ) + (σ / 2 : ℝ) * Complex.I))
        atTop (𝓝 ((-σ * (2 * Complex.I)) * (Real.exp (σ * s) : ℂ) * ∫ τ : ℝ, F_edge σ τ)) := by
    simp_rw [hG_edge σ hσ, intervalIntegral.integral_const_mul]
    exact (intervalIntegral_tendsto_integral (hF_edge_int σ hσ)
      tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have hLHS_lim : Tendsto (rectInt G) atTop (𝓝 ((2 * Complex.I) *
      ((Real.exp s : ℂ) * (∫ τ : ℝ, F_edge 1 τ) +
        (Real.exp (-s) : ℂ) * (∫ τ : ℝ, F_edge (-1) τ)))) :=
    (show (((-(-1 : ℝ) * (2 * Complex.I) * (Real.exp ((-1 : ℝ) * s) : ℂ) *
          (∫ τ : ℝ, F_edge (-1) τ)) - (-(1 : ℝ) * (2 * Complex.I) * (Real.exp ((1 : ℝ) * s) : ℂ) *
          (∫ τ : ℝ, F_edge 1 τ))) + 0 - 0) = (2 * Complex.I) * ((Real.exp s : ℂ) *
          (∫ τ : ℝ, F_edge 1 τ) + (Real.exp (-s) : ℂ) * (∫ τ : ℝ, F_edge (-1) τ)) by
      simp only [one_mul, neg_one_mul]; push_cast; ring) ▸
    ((((hG_horiz (-1) (Or.inr rfl)).sub (hG_horiz 1 (Or.inl rfl))).add
      (by simpa using hG_vert_zero 1 (by norm_num) : Tendsto (fun R : ℝ ↦ Complex.I •
        ∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G ((R : ℂ) + y * Complex.I)) atTop (𝓝 0))).sub
      (by simpa using hG_vert_zero (-1) (by norm_num) : Tendsto (fun R : ℝ ↦ Complex.I •
        ∫ y : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G (((-R : ℝ) : ℂ) + y * Complex.I)) atTop (𝓝 0)))
  have hRHS_lim : Tendsto (fun R : ℝ ↦ (c / Real.pi) * rectInt Inv.inv R)
      atTop (𝓝 ((2 * Complex.I) * c)) :=
    (show (c / Real.pi) * (2 * Real.pi * Complex.I) = (2 * Complex.I) * c by field_simp [hpi]) ▸
      integral_inv_rect_tendsto.const_mul (c / Real.pi)
  have heq_lim := tendsto_nhds_unique hLHS_lim
    (hRHS_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ (hsplit R hR).symm))
  simpa [F_edge, c] using mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) heq_lim

end ContourSylvester

/-! ### Section 3: Integral Representation, Fourier Uniqueness, and Main Theorems -/

section MainTheorems

private lemma borelCalculus_exp_eq {T : K →L[ℂ] K} [IsStarNormal T]
    (a_sym : BoundedBorelFunction (spectrum ℂ T)) (w : ℂ)
    (e_sym : BoundedBorelFunction (spectrum ℂ T))
    (he : ∀ z : spectrum ℂ T, e_sym z = Complex.exp (w * a_sym z)) :
    exp (w • T.borelCalculus a_sym) = T.borelCalculus e_sym := by
  rw [← map_smul T.borelCalculus, ← T.borelCalculus_exp]
  congr 1; ext z; rw [BoundedBorelFunction.exp_apply, smul_apply, smul_eq_mul, he z]
private lemma nonneg_sq_eq_imp_eq {S₁ S₂ : K →L[ℂ] K} (h1 : 0 ≤ S₁) (h2 : 0 ≤ S₂)
    (hsq : S₁ * S₁ = S₂ * S₂) : S₁ = S₂ := by
  have hsqrt {S : K →L[ℂ] K} (hS : 0 ≤ S) : cfc Real.sqrt (S * S) = S := by
    have _ : IsSelfAdjoint S := hS.isSelfAdjoint
    rw [show S * S = cfc (fun t : ℝ ↦ t * t) S by
      rw [cfc_mul (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ t) S, cfc_id' ℝ S],
      ← cfc_comp (g := Real.sqrt) (f := fun t : ℝ ↦ t * t) S]
    exact (cfc_congr fun t ht ↦ Real.sqrt_mul_self (spectrum_nonneg_of_nonneg (𝕜 := ℝ) hS ht)).trans
      (cfc_id' ℝ S)
  rw [← hsqrt h1, hsq, hsqrt h2]
private lemma borelCalculus_mul_comm {T : K →L[ℂ] K} [IsStarNormal T]
    (f g : BoundedBorelFunction (spectrum ℂ T)) :
    T.borelCalculus f * T.borelCalculus g = T.borelCalculus g * T.borelCalculus f := by
  rw [← map_mul T.borelCalculus, ← map_mul T.borelCalculus]; congr 1; ext z; exact mul_comm _ _
private lemma real_sqrt_inv_mul_eq_exp_half_log {x : ℝ} (hx : 0 < x) (h2x : 0 < 2 - x) :
    (Real.sqrt (x * (2 - x)))⁻¹ * x = Real.exp ((-1 / 2 : ℝ) * Real.log ((2 - x) / x)) ∧
    (Real.sqrt (x * (2 - x)))⁻¹ * (2 - x) = Real.exp ((1 / 2 : ℝ) * Real.log ((2 - x) / x)) := by
  constructor
  · rw [show (-1 / 2 : ℝ) * Real.log ((2 - x) / x) = Real.log (x / (2 - x)) * (1 / 2 : ℝ) by
        rw [Real.log_div hx.ne' h2x.ne', Real.log_div h2x.ne' hx.ne']; ring,
      ← Real.rpow_def_of_pos (div_pos hx h2x), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hx.le, Real.sqrt_div hx.le]
    have hsq := Real.mul_self_sqrt hx.le; field_simp [(Real.sqrt_pos.mpr hx).ne']; linarith
  · rw [mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos (div_pos h2x hx), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hx.le, Real.sqrt_div h2x.le]
    have hsq := Real.mul_self_sqrt h2x.le; field_simp [(Real.sqrt_pos.mpr h2x).ne']; linarith

variable (M : VonNeumannAlgebra K) (Ω : K)
  (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω)

private lemma tomita_delta_conj_norm_le (A_op : K →L[ℂ] K) (τ : ℝ) :
    ‖tomitaDeltaPow M Ω hΩ_cyc hΩ_sep τ * A_op * tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-τ)‖ ≤
      ‖A_op‖ :=
  calc _ ≤ (‖tomitaDeltaPow M Ω hΩ_cyc hΩ_sep τ‖ * ‖A_op‖) *
        ‖tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-τ)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 * ‖A_op‖) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_right (tomitaDeltaPow_norm_le M Ω hΩ_cyc hΩ_sep τ) (norm_nonneg _))
        (tomitaDeltaPow_norm_le M Ω hΩ_cyc hΩ_sep (-τ)) (norm_nonneg _) (by positivity)
    _ = ‖A_op‖ := by ring
private lemma tomita_delta_conj_continuous (A_op : K →L[ℂ] K) (w₁ w₂ : K) :
    Continuous (fun τ : ℝ ↦ ⟪w₁, (tomitaDeltaPow M Ω hΩ_cyc hΩ_sep τ * A_op *
      tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-τ)) w₂⟫_ℂ) := by
  have heq (τ : ℝ) : ⟪w₁, (tomitaDeltaPow M Ω hΩ_cyc hΩ_sep τ * A_op *
        tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-τ)) w₂⟫_ℂ =
      ⟪tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-τ) w₁,
        A_op (tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-τ) w₂)⟫_ℂ := by
    change ⟪w₁, tomitaDeltaPow M Ω hΩ_cyc hΩ_sep τ _⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      tomitaDeltaPow_star]; rfl
  simp_rw [heq]
  exact ((tomitaDeltaPow_continuous_apply M Ω hΩ_cyc hΩ_sep w₁).comp continuous_neg).inner
    (A_op.continuous.comp
      ((tomitaDeltaPow_continuous_apply M Ω hΩ_cyc hΩ_sep w₂).comp continuous_neg))
private lemma tomita_delta_conj_integrable (A_op : K →L[ℂ] K) (s : ℝ) (w₁ w₂ : K) :
    Integrable (fun τ : ℝ ↦ tomitaKernel s τ *
      ⟪w₁, (tomitaDeltaPow M Ω hΩ_cyc hΩ_sep τ * A_op *
        tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-τ)) w₂⟫_ℂ) := by
  refine (integrable_inv_two_cosh_pi.const_mul (‖A_op‖ * ‖w₁‖ * ‖w₂‖)).mono'
    ((continuous_exp_div_two_cosh s).mul
      (tomita_delta_conj_continuous M Ω hΩ_cyc hΩ_sep A_op w₁ w₂)).aestronglyMeasurable
    (Eventually.of_forall fun τ ↦ ?_)
  have hle : ‖⟪w₁, (tomitaDeltaPow M Ω hΩ_cyc hΩ_sep τ * A_op *
      tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-τ)) w₂⟫_ℂ‖ ≤ ‖A_op‖ * ‖w₁‖ * ‖w₂‖ :=
    calc ‖⟪_, _⟫_ℂ‖ ≤ ‖w₁‖ * (‖tomitaDeltaPow M Ω hΩ_cyc hΩ_sep τ * A_op *
            tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-τ)‖ * ‖w₂‖) := (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ ‖w₁‖ * (‖A_op‖ * ‖w₂‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (tomita_delta_conj_norm_le M Ω hΩ_cyc hΩ_sep A_op τ) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖A_op‖ * ‖w₁‖ * ‖w₂‖ := by ring
  rw [norm_mul, tomitaKernel, norm_exp_div_two_cosh, mul_comm (‖A_op‖ * ‖w₁‖ * ‖w₂‖)]
  exact mul_le_mul_of_nonneg_left hle (by positivity)
private lemma tomitaR_eq_borelCalculus :
    tomitaR M Ω hΩ_cyc hΩ_sep = (tomitaH M Ω hΩ_cyc hΩ_sep).borelCalculus
      (BoundedBorelFunction.ofContinuousMap (ContinuousMap.restrict
        (spectrum ℂ (tomitaH M Ω hΩ_cyc hΩ_sep))
        ⟨fun z : ℂ ↦ (Real.sqrt (z.re * (2 - z.re)) : ℂ), by fun_prop⟩)) := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  let f_sym : BoundedBorelFunction (spectrum ℂ H) := BoundedBorelFunction.ofContinuousMap
    (ContinuousMap.restrict (spectrum ℂ H)
      ⟨fun z : ℂ ↦ (Real.sqrt (z.re * (2 - z.re)) : ℂ), by fun_prop⟩)
  have hsq_f : H.borelCalculus f_sym * H.borelCalculus f_sym = H * ((2 : ℝ) • 1 - H) := by
    rw [show H * ((2 : ℝ) • (1 : K →L[ℂ] K) - H) =
          H.borelCalculus (H.spectrumId * ((2 : ℂ) • 1 - H.spectrumId)) by
        rw [map_mul H.borelCalculus, map_sub H.borelCalculus, map_smul H.borelCalculus,
          map_one H.borelCalculus, H.borelCalculus_spectrumId]; rfl, ← map_mul H.borelCalculus]
    congr 1; ext z; have ⟨him, h0, h2⟩ :=
        tomitaH_spectrum_complex_bounds M Ω hΩ_cyc hΩ_sep z.property
    simp only [mul_apply, sub_apply, smul_apply, one_apply, smul_eq_mul,
      ContinuousLinearMap.spectrumId_apply, BoundedBorelFunction.ofContinuousMap_apply,
      ContinuousMap.restrict_apply, ContinuousMap.coe_mk, f_sym, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (mul_nonneg h0 (sub_nonneg.mpr h2)), mul_one]
    push_cast; rw [(Complex.ext rfl (by simp [him]) : (z.val.re : ℂ) = z.val)]
  have hf_nn : 0 ≤ H.borelCalculus f_sym := by
    let q_sym : BoundedBorelFunction (spectrum ℂ H) := BoundedBorelFunction.ofContinuousMap
      (ContinuousMap.restrict (spectrum ℂ H)
        ⟨fun z : ℂ ↦ (Real.sqrt (Real.sqrt (z.re * (2 - z.re))) : ℂ), by fun_prop⟩)
    rw [show f_sym = star q_sym * q_sym by
      ext z; simp only [mul_apply, BoundedBorelFunction.star_apply,
        BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
        ContinuousMap.coe_mk, f_sym, q_sym, RCLike.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (Real.sqrt_nonneg _)],
      map_mul H.borelCalculus, map_star H.borelCalculus]; exact star_mul_self_nonneg _
  exact nonneg_sq_eq_imp_eq (tomitaR_nonneg M Ω hΩ_cyc hΩ_sep) hf_nn
    ((tomitaR_sq M Ω hΩ_cyc hΩ_sep).trans hsq_f.symm)
private lemma tomitaCutoff_bounds (n : ℕ)
    {z : spectrum ℂ (tomitaH M Ω hΩ_cyc hΩ_sep)} (hz : z ∈ tomitaCutoffSet M Ω hΩ_cyc hΩ_sep n) :
    let c_n : ℝ := (1 : ℝ) / (n + 1 : ℝ)
    0 < z.val.re ∧ 0 < 2 - z.val.re ∧ c_n / 2 ≤ (2 - z.val.re) / z.val.re ∧
      (2 - z.val.re) / z.val.re ≤ 2 / c_n ∧
      |Real.log ((2 - z.val.re) / z.val.re)| ≤ |Real.log (c_n / 2)| + |Real.log (2 / c_n)| := by
  have hc : (0 : ℝ) < (1 : ℝ) / (n + 1 : ℝ) := by positivity
  have h1 : 0 < z.val.re := lt_of_lt_of_le hc hz.1; have h2 : 0 < 2 - z.val.re := by
      linarith [hz.2, hc]
  have hlo := div_le_div₀ h2.le (by linarith [hz.2] : ((1 : ℝ) / (n + 1 : ℝ)) ≤ 2 - z.val.re) h1
    (by linarith [hz.2, hc] : z.val.re ≤ 2)
  have hhi := div_le_div₀ zero_le_two (by linarith [hz.1, hc] : 2 - z.val.re ≤ 2) hc hz.1
  refine ⟨h1, h2, hlo, hhi, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith [Real.log_le_log (by positivity) hlo, Real.log_le_log (by positivity) hhi,
      neg_abs_le (Real.log (((1 : ℝ) / (n + 1 : ℝ)) / 2)),
      le_abs_self (Real.log (2 / ((1 : ℝ) / (n + 1 : ℝ)))),
      abs_nonneg (Real.log (((1 : ℝ) / (n + 1 : ℝ)) / 2)),
      abs_nonneg (Real.log (2 / ((1 : ℝ) / (n + 1 : ℝ))))]
private def tomitaCutoffLogSym (n : ℕ) :
    BoundedBorelFunction (spectrum ℂ (tomitaH M Ω hΩ_cyc hΩ_sep)) := by
  classical
  let c_n : ℝ := (1 : ℝ) / (n + 1 : ℝ); have hre := tomitaH_re_measurable M Ω hΩ_cyc hΩ_sep
  exact BoundedBorelFunction.ofFunction
    (fun z ↦ if z ∈ tomitaCutoffSet M Ω hΩ_cyc hΩ_sep n then
      (Real.log ((2 - z.val.re) / z.val.re) : ℂ) else 0)
    (Measurable.ite (measurableSet_cutoff M Ω hΩ_cyc hΩ_sep n)
      (Complex.continuous_ofReal.measurable.comp
        (Real.measurable_log.comp ((measurable_const.sub hre).div hre))) measurable_const)
    ⟨|Real.log (c_n / 2)| + |Real.log (2 / c_n)|, by positivity, fun z ↦ by
      split_ifs with hz
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact (tomitaCutoff_bounds M Ω hΩ_cyc hΩ_sep n hz).2.2.2.2
      · rw [norm_zero]; positivity⟩
private def tomitaCutoffLog (n : ℕ) : K →L[ℂ] K :=
  (tomitaH M Ω hΩ_cyc hΩ_sep).borelCalculus (tomitaCutoffLogSym M Ω hΩ_cyc hΩ_sep n)

private def tomitaCutoffExpSym (n : ℕ) (η : ℝ) :
    BoundedBorelFunction (spectrum ℂ (tomitaH M Ω hΩ_cyc hΩ_sep)) := by
  classical
  let c_n : ℝ := (1 : ℝ) / (n + 1 : ℝ); have hre := tomitaH_re_measurable M Ω hΩ_cyc hΩ_sep
  exact BoundedBorelFunction.ofFunction
    (fun z ↦ if z ∈ tomitaCutoffSet M Ω hΩ_cyc hΩ_sep n then
      (Real.exp (η * Real.log ((2 - z.val.re) / z.val.re)) : ℂ) else 1)
    (Measurable.ite (measurableSet_cutoff M Ω hΩ_cyc hΩ_sep n)
      (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Real.measurable_log.comp ((measurable_const.sub hre).div hre)))))
      measurable_const)
    ⟨Real.exp (|η| * (|Real.log (c_n / 2)| + |Real.log (2 / c_n)|)) + 1, by positivity, fun z ↦ by
      split_ifs with hz
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        dsimp only [c_n]
        linarith [Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left
            (tomitaCutoff_bounds M Ω hΩ_cyc hΩ_sep n hz).2.2.2.2 (abs_nonneg η))))]
      · rw [norm_one, le_add_iff_nonneg_left]; positivity⟩
private lemma tomitaCutoff_exp_real (n : ℕ) (η : ℝ) :
    exp ((η : ℂ) • tomitaCutoffLog M Ω hΩ_cyc hΩ_sep n) =
    (tomitaH M Ω hΩ_cyc hΩ_sep).borelCalculus (tomitaCutoffExpSym M Ω hΩ_cyc hΩ_sep n η) := by
  classical
  refine borelCalculus_exp_eq _ (η : ℂ) _ fun z ↦ ?_
  simp only [tomitaCutoffExpSym, tomitaCutoffLogSym, BoundedBorelFunction.ofFunction_apply]
  split_ifs <;> simp [← Complex.ofReal_mul, ← Complex.ofReal_exp]
private def tomitaCutoffRinvSym (n : ℕ) :
    BoundedBorelFunction (spectrum ℂ (tomitaH M Ω hΩ_cyc hΩ_sep)) := by
  classical
  let c_n : ℝ := (1 : ℝ) / (n + 1 : ℝ); have hc : 0 < c_n := by positivity
  have hre := tomitaH_re_measurable M Ω hΩ_cyc hΩ_sep
  exact BoundedBorelFunction.ofFunction
    (fun z ↦ if z ∈ tomitaCutoffSet M Ω hΩ_cyc hΩ_sep n then
      (((Real.sqrt (z.val.re * (2 - z.val.re)))⁻¹ : ℝ) : ℂ) else 0)
    (Measurable.ite (measurableSet_cutoff M Ω hΩ_cyc hΩ_sep n)
      (Complex.continuous_ofReal.measurable.comp (Measurable.inv
        (Real.continuous_sqrt.measurable.comp (hre.mul (measurable_const.sub hre)))))
      measurable_const)
    ⟨c_n⁻¹, inv_nonneg.mpr hc.le, fun z ↦ by
      split_ifs with hz
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact inv_anti₀ hc ((Real.sqrt_sq hc.le).symm.trans_le
          (Real.sqrt_le_sqrt (by nlinarith [hz.1, hz.2])))
      · rw [norm_zero]; exact inv_nonneg.mpr hc.le⟩
private def tomitaCutoffRinv (n : ℕ) : K →L[ℂ] K :=
  (tomitaH M Ω hΩ_cyc hΩ_sep).borelCalculus (tomitaCutoffRinvSym M Ω hΩ_cyc hΩ_sep n)

private lemma tomitaCutoff_sa_comm (n : ℕ) :
    IsSelfAdjoint (tomitaCutoffLog M Ω hΩ_cyc hΩ_sep n) ∧
    IsSelfAdjoint (tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n) ∧
    (∀ w : ℂ, exp (w • tomitaCutoffLog M Ω hΩ_cyc hΩ_sep n) *
      tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n = tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n *
        exp (w • tomitaCutoffLog M Ω hΩ_cyc hΩ_sep n)) := by
  classical
  let H := tomitaH M Ω hΩ_cyc hΩ_sep; let I_n := tomitaCutoffSet M Ω hΩ_cyc hΩ_sep n
  have hEn : tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n = H.borelCalculus (BoundedBorelFunction.indicator
      I_n (measurableSet_cutoff M Ω hΩ_cyc hΩ_sep n) 1) := (H.borelCalculus_indicator _).symm
  refine ⟨?_, ?_, fun w ↦ ((show Commute (tomitaCutoffLog M Ω hΩ_cyc hΩ_sep n)
      (tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n) by rw [hEn]; exact borelCalculus_mul_comm _ _
    ).smul_left w).exp_left.eq⟩
  · change star (H.borelCalculus _) = H.borelCalculus _
    rw [← map_star H.borelCalculus]; congr 1; ext z
    simp only [BoundedBorelFunction.star_apply, tomitaCutoffLogSym,
      BoundedBorelFunction.ofFunction_apply]; split_ifs <;> simp
  · change star (tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n) = _
    rw [hEn, ← map_star H.borelCalculus]; congr 1; ext z
    rw [BoundedBorelFunction.star_apply, BoundedBorelFunction.indicator_apply]
    by_cases hz : z ∈ I_n <;> simp [hz]
private lemma tomitaCutoffRinv_mul_borel (n : ℕ) (η : ℝ)
    (g : BoundedBorelFunction (spectrum ℂ (tomitaH M Ω hΩ_cyc hΩ_sep)))
    (hg : ∀ z ∈ tomitaCutoffSet M Ω hΩ_cyc hΩ_sep n,
      (((Real.sqrt (z.val.re * (2 - z.val.re)))⁻¹ : ℝ) : ℂ) * g z =
        (Real.exp (η * Real.log ((2 - z.val.re) / z.val.re)) : ℂ)) :
    tomitaCutoffRinv M Ω hΩ_cyc hΩ_sep n * (tomitaH M Ω hΩ_cyc hΩ_sep).borelCalculus g =
      exp ((η : ℂ) • tomitaCutoffLog M Ω hΩ_cyc hΩ_sep n) * tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n ∧
    (tomitaH M Ω hΩ_cyc hΩ_sep).borelCalculus g * tomitaCutoffRinv M Ω hΩ_cyc hΩ_sep n =
      tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n *
        exp ((η : ℂ) • tomitaCutoffLog M Ω hΩ_cyc hΩ_sep n) := by
  classical
  let H := tomitaH M Ω hΩ_cyc hΩ_sep; let I_n := tomitaCutoffSet M Ω hΩ_cyc hΩ_sep n
  have h1 : tomitaCutoffRinv M Ω hΩ_cyc hΩ_sep n * H.borelCalculus g =
      exp ((η : ℂ) • tomitaCutoffLog M Ω hΩ_cyc hΩ_sep n) *
        tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n := by
    rw [tomitaCutoff_exp_real, tomitaCutoffProj, ← H.borelCalculus_indicator, tomitaCutoffRinv,
      ← map_mul H.borelCalculus, ← map_mul H.borelCalculus]
    congr 1; ext z
    simp only [mul_apply, tomitaCutoffRinvSym, tomitaCutoffExpSym,
      BoundedBorelFunction.ofFunction_apply, BoundedBorelFunction.indicator_apply]
    by_cases hz : z ∈ I_n
    · simp only [hz, ↓reduceIte, Set.indicator_of_mem, one_apply, mul_one, I_n]
      exact hg z hz
    · simp only [hz, ↓reduceIte, zero_mul, Set.indicator_of_notMem, not_false_eq_true, mul_zero,
        I_n]
  exact ⟨h1, ((show H.borelCalculus g * tomitaCutoffRinv M Ω hΩ_cyc hΩ_sep n =
      tomitaCutoffRinv M Ω hΩ_cyc hΩ_sep n * H.borelCalculus g by
    rw [tomitaCutoffRinv]; exact borelCalculus_mul_comm _ _).trans h1).trans
    ((tomitaCutoff_sa_comm M Ω hΩ_cyc hΩ_sep n).2.2 _)⟩
private lemma tomitaCutoffRinv_eqs (n : ℕ) :
    let R_inv := tomitaCutoffRinv M Ω hΩ_cyc hΩ_sep n
    let E_n := tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n; let A_n := tomitaCutoffLog M Ω hΩ_cyc hΩ_sep n
    R_inv * tomitaR M Ω hΩ_cyc hΩ_sep = E_n ∧ tomitaR M Ω hΩ_cyc hΩ_sep * R_inv = E_n ∧
    R_inv * tomitaH M Ω hΩ_cyc hΩ_sep = exp ((-1 / 2 : ℂ) • A_n) * E_n ∧
    tomitaH M Ω hΩ_cyc hΩ_sep * R_inv = E_n * exp ((-1 / 2 : ℂ) • A_n) ∧
    R_inv * ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) =
      exp ((1 / 2 : ℂ) • A_n) * E_n ∧
    ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) * R_inv =
      E_n * exp ((1 / 2 : ℂ) • A_n) := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  let R_sym : BoundedBorelFunction (spectrum ℂ H) := BoundedBorelFunction.ofContinuousMap
    (ContinuousMap.restrict (spectrum ℂ H)
      ⟨fun z : ℂ ↦ (Real.sqrt (z.re * (2 - z.re)) : ℂ), by fun_prop⟩)
  have hzr (z : spectrum ℂ H) : z.val = (z.val.re : ℂ) :=
    Complex.ext rfl (by simp [(tomitaH_spectrum_complex_bounds M Ω hΩ_cyc hΩ_sep z.property).1])
  have hR := tomitaCutoffRinv_mul_borel M Ω hΩ_cyc hΩ_sep n 0 R_sym fun z hz ↦ by
    have ⟨h1, h2, _⟩ := tomitaCutoff_bounds M Ω hΩ_cyc hΩ_sep n hz
    simp only [R_sym, BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
      ContinuousMap.coe_mk, zero_mul, Real.exp_zero, Complex.ofReal_one]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (mul_pos h1 h2)).ne',
      Complex.ofReal_one]
  rw [← tomitaR_eq_borelCalculus, Complex.ofReal_zero, zero_smul, exp_zero, one_mul, mul_one] at hR
  have hH := tomitaCutoffRinv_mul_borel M Ω hΩ_cyc hΩ_sep n (-1 / 2) H.spectrumId fun z hz ↦ by
    have ⟨h1, h2, _⟩ := tomitaCutoff_bounds M Ω hΩ_cyc hΩ_sep n hz
    simp only [ContinuousLinearMap.spectrumId_apply]
    rw [show (((Real.sqrt (z.val.re * (2 - z.val.re)))⁻¹ : ℝ) : ℂ) * z.val =
        (((Real.sqrt (z.val.re * (2 - z.val.re)))⁻¹ * z.val.re : ℝ) : ℂ) by
          rw [Complex.ofReal_mul]; exact congrArg (_ * ·) (hzr z),
      (real_sqrt_inv_mul_eq_exp_half_log h1 h2).1]
  rw [H.borelCalculus_spectrumId, show ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) by push_cast; rfl] at hH
  have h2H := tomitaCutoffRinv_mul_borel M Ω hΩ_cyc hΩ_sep n (1 / 2) ((2 : ℂ) • 1 - H.spectrumId)
    fun z hz ↦ by
      have ⟨h1, h2, _⟩ := tomitaCutoff_bounds M Ω hΩ_cyc hΩ_sep n hz
      simp only [sub_apply, smul_apply, one_apply, smul_eq_mul,
        ContinuousLinearMap.spectrumId_apply, mul_one]
      rw [show (2 : ℂ) - z.val = ((2 - z.val.re : ℝ) : ℂ) by
          rw [congrArg ((2 : ℂ) - ·) (hzr z)]; push_cast; ring,
        ← Complex.ofReal_mul, (real_sqrt_inv_mul_eq_exp_half_log h1 h2).2]
  rw [show H.borelCalculus ((2 : ℂ) • 1 - H.spectrumId) = (2 : ℝ) • (1 : K →L[ℂ] K) - H by
        rw [map_sub H.borelCalculus, map_smul H.borelCalculus, map_one H.borelCalculus,
          H.borelCalculus_spectrumId]; rfl,
      show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl] at h2H
  exact ⟨hR.1, hR.2, hH.1, hH.2, h2H.1, h2H.2⟩
private lemma tomitaCutoff_exp_it (n : ℕ) (τ : ℝ) :
    exp ((Complex.I * τ) • tomitaCutoffLog M Ω hΩ_cyc hΩ_sep n) *
      tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n =
        tomitaDeltaPow M Ω hΩ_cyc hΩ_sep τ * tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n ∧
    tomitaDeltaPow M Ω hΩ_cyc hΩ_sep τ * tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n =
      tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n * tomitaDeltaPow M Ω hΩ_cyc hΩ_sep τ := by
  classical
  let H := tomitaH M Ω hΩ_cyc hΩ_sep; let I_n := tomitaCutoffSet M Ω hΩ_cyc hΩ_sep n
  let u_sym : BoundedBorelFunction (spectrum ℂ H) := BoundedBorelFunction.ofFunction
    (fun z ↦ if z ∈ I_n then tomitaDeltaPowSym M Ω hΩ_cyc hΩ_sep τ z else 1)
    (Measurable.ite (measurableSet_cutoff M Ω hΩ_cyc hΩ_sep n)
      (tomitaDeltaPowSym M Ω hΩ_cyc hΩ_sep τ).measurable measurable_const)
    ⟨1, zero_le_one, fun z ↦ by
      split_ifs
      · simp only [tomitaDeltaPowSym, BoundedBorelFunction.ofFunction_apply]
        exact (Complex.norm_exp_ofReal_mul_I _).le
      · simp⟩
  have he : exp ((Complex.I * τ) • tomitaCutoffLog M Ω hΩ_cyc hΩ_sep n) = H.borelCalculus u_sym :=
    borelCalculus_exp_eq _ (Complex.I * τ) u_sym fun z ↦ by
      simp only [u_sym, tomitaCutoffLogSym, tomitaDeltaPowSym,
        BoundedBorelFunction.ofFunction_apply, I_n]
      split_ifs
      · congr 1; push_cast; ring
      · simp
  refine ⟨?_, (by rw [tomitaDeltaPow, tomitaCutoffProj, ← H.borelCalculus_indicator]
                  exact borelCalculus_mul_comm _ _)⟩
  rw [he, tomitaCutoffProj, tomitaDeltaPow, ← H.borelCalculus_indicator, ← map_mul H.borelCalculus,
    ← map_mul H.borelCalculus]
  congr 1; ext z
  simp only [mul_apply, u_sym, BoundedBorelFunction.ofFunction_apply,
    BoundedBorelFunction.indicator_apply]
  by_cases hz : z ∈ I_n <;> simp [hz, I_n]
private lemma tomitaCutoff_exp_decay (n : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (α : ℝ), 0 < α → ∀ t : ℝ, 0 ≤ t →
      ‖exp ((-t : ℝ) • (α • exp ((1 : ℂ) • tomitaCutoffLog M Ω hΩ_cyc hΩ_sep n)))‖ ≤
        Real.exp (-(α * c₀) * t) := by
  classical
  let H := tomitaH M Ω hΩ_cyc hΩ_sep; let c_n : ℝ := (1 : ℝ) / (n + 1 : ℝ)
  refine ⟨min (c_n / 2) 1, by positivity, fun α hα t ht ↦ ?_⟩
  have hta : 0 ≤ t * α := mul_nonneg ht hα.le
  rw [show (-t : ℝ) • (α • exp ((1 : ℂ) • tomitaCutoffLog M Ω hΩ_cyc hΩ_sep n)) =
      ((-t * α : ℝ) : ℂ) • H.borelCalculus (tomitaCutoffExpSym M Ω hΩ_cyc hΩ_sep n 1) by
        rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, tomitaCutoff_exp_real, smul_smul,
          ← Complex.coe_smul]]
  let e_sym : BoundedBorelFunction (spectrum ℂ H) := BoundedBorelFunction.ofFunction
    (fun z ↦ Complex.exp (((-t * α : ℝ) : ℂ) * tomitaCutoffExpSym M Ω hΩ_cyc hΩ_sep n 1 z))
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (tomitaCutoffExpSym M Ω hΩ_cyc hΩ_sep n 1).measurable))
    ⟨1, zero_le_one, fun z ↦ by
      simp only [tomitaCutoffExpSym, BoundedBorelFunction.ofFunction_apply]; split_ifs
      · rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr
          (by nlinarith [Real.exp_pos (1 * Real.log ((2 - z.val.re) / z.val.re))])
      · rw [mul_one, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr (by nlinarith)⟩
  rw [borelCalculus_exp_eq _ ((-t * α : ℝ) : ℂ) e_sym fun _ ↦
    BoundedBorelFunction.ofFunction_apply ..]
  refine H.norm_borelCalculus_le (Real.exp_pos _).le fun z ↦ ?_
  simp only [e_sym, tomitaCutoffExpSym, BoundedBorelFunction.ofFunction_apply]; split_ifs with hz
  · have ⟨h1, h2, hlo, _⟩ := tomitaCutoff_bounds M Ω hΩ_cyc hΩ_sep n hz
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, Real.exp_log (div_pos h2 h1)]
    exact Real.exp_le_exp.mpr (by nlinarith [(min_le_left (c_n / 2) 1).trans hlo])
  · rw [mul_one, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by nlinarith [min_le_right (c_n / 2) 1])
private lemma tomita_resolvent_on_cutoff {a' : K →L[ℂ] K} (ha' : a' ∈ M.commutant)
    (ha'_sa : IsSelfAdjoint a') (s : ℝ) {x : K →L[ℂ] K} (hx : x ∈ M)
    (hid : ∀ b ∈ M, Real.exp s * ⟪x Ω, (star b) Ω⟫_ℂ +
      (Real.exp s)⁻¹ * ⟪b Ω, (star x) Ω⟫_ℂ = ⟪b Ω, a' Ω⟫_ℂ) (n : ℕ) (u v : K) :
    let E_n := tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n
    ⟪E_n u, x (E_n v)⟫_ℂ = ∫ τ : ℝ, tomitaKernel s τ *
      ⟪E_n u, (tomitaDeltaPow M Ω hΩ_cyc hΩ_sep τ * tomitaConjByJ M Ω hΩ_cyc hΩ_sep a' *
        tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-τ)) (E_n v)⟫_ℂ := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep; let A_op := tomitaConjByJ M Ω hΩ_cyc hΩ_sep a'
  let Δ := tomitaDeltaPow M Ω hΩ_cyc hΩ_sep; let A_n := tomitaCutoffLog M Ω hΩ_cyc hΩ_sep n
  let E_n := tomitaCutoffProj M Ω hΩ_cyc hΩ_sep n; let R_inv := tomitaCutoffRinv M Ω hΩ_cyc hΩ_sep n
  obtain ⟨hRinv_R, hR_Rinv, hRinv_H, hH_Rinv, hRinv_2H, h2H_Rinv⟩ :=
    tomitaCutoffRinv_eqs M Ω hΩ_cyc hΩ_sep n
  obtain ⟨hAn_sa, hEn_sa, hEn_comm_exp⟩ := tomitaCutoff_sa_comm M Ω hΩ_cyc hΩ_sep n
  obtain ⟨c₀, hc₀, hdecay⟩ := tomitaCutoff_exp_decay M Ω hΩ_cyc hΩ_sep n
  let B : K →L[ℂ] K := E_n * A_op * E_n
  let Ep : K →L[ℂ] K := exp ((1 / 2 : ℂ) • A_n); let Em : K →L[ℂ] K := exp ((-1 / 2 : ℂ) • A_n)
  have hbound_vec (w : K) (τ : ℝ) :
      ‖tomitaKernel s τ • (exp ((Complex.I * τ) • A_n) * B * exp ((Complex.I * (-τ)) • A_n)) w‖ ≤
      (‖B‖ * ‖w‖) * (2 * Real.cosh (Real.pi * τ))⁻¹ := by
    have hvec : ‖(exp ((Complex.I * τ) • A_n) * B * exp ((Complex.I * (-τ)) • A_n)) w‖ ≤
        ‖B‖ * ‖w‖ :=
      calc ‖_‖ ≤ (‖exp ((Complex.I * τ) • A_n)‖ * ‖B‖ * ‖exp ((Complex.I * (-τ)) • A_n)‖) * ‖w‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
              ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg _))) (norm_nonneg _))
        _ ≤ (1 * ‖B‖ * 1) * ‖w‖ := mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_right (norm_exp_I_mul_sa_le_one hAn_sa τ) (norm_nonneg _))
            (by simpa using norm_exp_I_mul_sa_le_one hAn_sa (-τ)) (norm_nonneg _) (by positivity))
            (norm_nonneg _)
        _ = ‖B‖ * ‖w‖ := by ring
    rw [norm_smul, tomitaKernel, norm_exp_div_two_cosh, mul_comm (‖B‖ * ‖w‖)]
    exact mul_le_mul_of_nonneg_left hvec (by positivity)
  have hint_vec (w : K) : Integrable (fun τ : ℝ ↦
      tomitaKernel s τ • (exp ((Complex.I * τ) • A_n) * B * exp ((Complex.I * (-τ)) • A_n)) w) := by
    have hU_cont : Continuous (fun τ : ℝ ↦ exp ((Complex.I * (τ : ℂ)) • A_n)) :=
      (show (fun τ : ℝ ↦ exp ((Complex.I * (τ : ℂ)) • A_n)) =
        (fun t : ℂ ↦ exp (t • (Complex.I • A_n))) ∘ Complex.ofReal by
          funext τ; simp only [Function.comp_def, smul_smul, mul_comm Complex.I]) ▸
        (differentiable_exp_smul_const ℂ (Complex.I • A_n)).continuous.comp
          Complex.continuous_ofReal
    exact (integrable_inv_two_cosh_pi.const_mul (‖B‖ * ‖w‖)).mono'
      ((continuous_exp_div_two_cosh s).smul (((hU_cont.mul continuous_const).mul
        (by simpa only [Function.comp_def, Complex.ofReal_neg] using
          hU_cont.comp continuous_neg)).clm_apply continuous_const)).aestronglyMeasurable
      (Eventually.of_forall (hbound_vec w))
  let Z_n : K →L[ℂ] K := LinearMap.mkContinuous
    { toFun := fun w ↦ ∫ τ : ℝ, tomitaKernel s τ •
        (exp ((Complex.I * τ) • A_n) * B * exp ((Complex.I * (-τ)) • A_n)) w
      map_add' := fun w₁ w₂ ↦ by
        simp_rw [map_add, smul_add]; exact integral_add (hint_vec w₁) (hint_vec w₂)
      map_smul' := fun c w ↦ by
        simp_rw [map_smul, smul_comm (tomitaKernel s _) c]; exact integral_smul c _ }
    (‖B‖ * ∫ τ : ℝ, (2 * Real.cosh (Real.pi * τ))⁻¹) fun w ↦
      calc ‖∫ τ : ℝ, _‖ ≤ ∫ τ : ℝ, ‖tomitaKernel s τ • (exp ((Complex.I * τ) • A_n) * B *
            exp ((Complex.I * (-τ)) • A_n)) w‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ τ : ℝ, (‖B‖ * ‖w‖) * (2 * Real.cosh (Real.pi * τ))⁻¹ :=
            integral_mono (hint_vec w).norm (integrable_inv_two_cosh_pi.const_mul _) (hbound_vec w)
        _ = ‖B‖ * (∫ τ : ℝ, (2 * Real.cosh (Real.pi * τ))⁻¹) * ‖w‖ := by
            rw [integral_const_mul]; ring
  have hZn_sylv : Real.exp s • (Em * Z_n * Ep) + Real.exp (-s) • (Ep * Z_n * Em) = B := by
    ext1 w₂; apply ext_inner_left ℂ; intro w₁
    rw [add_apply, smul_apply, smul_apply, show Real.exp s • _ = (Real.exp s : ℂ) • _ from rfl,
      show Real.exp (-s) • _ = (Real.exp (-s) : ℂ) • _ from rfl,
      inner_add_right, inner_smul_right, inner_smul_right]
    have hpull (a b : ℂ) : ⟪w₁, (exp (a • A_n) * Z_n * exp (b • A_n)) w₂⟫_ℂ =
        ∫ τ : ℝ, tomitaKernel s τ * ⟪w₁, (exp (a • A_n) * exp ((Complex.I * τ) • A_n) * B *
          exp ((Complex.I * (-τ)) • A_n) * exp (b • A_n)) w₂⟫_ℂ := by
      let L : K →L[ℂ] ℂ := (innerSL ℂ w₁).comp (exp (a • A_n))
      change L (∫ τ : ℝ, _) = _; rw [← L.integral_comp_comm (hint_vec _)]
      congr 1; funext τ; simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        map_smul, mul_assoc]; rfl
    dsimp only [Ep, Em]; rw [hpull (-1 / 2) (1 / 2), hpull (1 / 2) (-1 / 2)]
    simpa only [smul_eq_mul] using contour_sylvester_identity (B := B) hAn_sa s w₁ w₂
  have hExE_sylv : Real.exp s • (Em * (E_n * x * E_n) * Ep) +
      Real.exp (-s) • (Ep * (E_n * x * E_n) * Em) = B := by
    have hmul : R_inv * (tomitaR M Ω hΩ_cyc hΩ_sep * A_op * tomitaR M Ω hΩ_cyc hΩ_sep) * R_inv =
        R_inv * (Real.exp s • (H * x * ((2 : ℝ) • (1 : K →L[ℂ] K) - H)) +
          (Real.exp s)⁻¹ • (((2 : ℝ) • (1 : K →L[ℂ] K) - H) * x * H)) * R_inv :=
      congrArg (fun T ↦ R_inv * T * R_inv)
        (tomita_bounded_operator_eq M Ω hΩ_cyc hΩ_sep ha' ha'_sa hx hid)
    rw [(show R_inv * (tomitaR M Ω hΩ_cyc hΩ_sep * A_op * tomitaR M Ω hΩ_cyc hΩ_sep) * R_inv = B by
          rw [show R_inv * (tomitaR M Ω hΩ_cyc hΩ_sep * A_op * tomitaR M Ω hΩ_cyc hΩ_sep) * R_inv =
            (R_inv * tomitaR M Ω hΩ_cyc hΩ_sep) * A_op * (tomitaR M Ω hΩ_cyc hΩ_sep * R_inv) by
              noncomm_ring, hRinv_R, hR_Rinv]),
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      (show R_inv * (H * x * ((2 : ℝ) • (1 : K →L[ℂ] K) - H)) * R_inv = Em * (E_n * x * E_n) * Ep by
        calc _ = (R_inv * H) * x * (((2 : ℝ) • (1 : K →L[ℂ] K) - H) * R_inv) := by noncomm_ring
          _ = (Em * E_n) * x * (E_n * Ep) := by rw [hRinv_H, h2H_Rinv]
          _ = _ := by noncomm_ring),
      (show R_inv * (((2 : ℝ) • (1 : K →L[ℂ] K) - H) * x * H) * R_inv = Ep * (E_n * x * E_n) * Em by
        calc _ = (R_inv * ((2 : ℝ) • (1 : K →L[ℂ] K) - H)) * x * (H * R_inv) := by noncomm_ring
          _ = (Ep * E_n) * x * (E_n * Em) := by rw [hRinv_2H, hH_Rinv]
          _ = _ := by noncomm_ring), ← Real.exp_neg] at hmul; exact hmul.symm
  have hEq_op : E_n * x * E_n = Z_n := by
    let W : K →L[ℂ] K := E_n * x * E_n - Z_n
    let P : K →L[ℂ] K := Real.exp (-s) • exp ((1 : ℂ) • A_n)
    let Q : K →L[ℂ] K := Real.exp s • exp ((1 : ℂ) • A_n)
    have hW_eq : Real.exp s • (Em * W * Ep) + Real.exp (-s) • (Ep * W * Em) = 0 := by
      have h : (Real.exp s • (Em * (E_n * x * E_n) * Ep) +
          Real.exp (-s) • (Ep * (E_n * x * E_n) * Em)) -
          (Real.exp s • (Em * Z_n * Ep) + Real.exp (-s) • (Ep * Z_n * Em)) = 0 := by
        rw [hExE_sylv, hZn_sylv, sub_self]
      convert h using 1; dsimp only [W]; simp only [mul_sub, sub_mul, smul_sub]; abel
    have hPQ : P * W + W * Q = 0 := by
      have hmul := congrArg (fun T ↦ Ep * T * Ep) hW_eq; rw [mul_zero, zero_mul] at hmul
      have hadd (a b : ℂ) : exp (a • A_n) * exp (b • A_n) = exp ((a + b) • A_n) := by
        rw [← clm_exp_add ((Commute.refl A_n).smul_left _ |>.smul_right _), add_smul]
      have h01 : Ep * Em = 1 := by
        dsimp only [Ep, Em]; rw [hadd, show (1 / 2 : ℂ) + (-1 / 2 : ℂ) = 0 by ring, zero_smul,
          exp_zero]
      have h10 : Em * Ep = 1 := by
        dsimp only [Ep, Em]; rw [hadd, show (-1 / 2 : ℂ) + (1 / 2 : ℂ) = 0 by ring, zero_smul,
          exp_zero]
      have h11 : Ep * Ep = exp ((1 : ℂ) • A_n) := by dsimp only [Ep]; rw [hadd]; congr 1; norm_num
      rw [(show Ep * (Real.exp s • (Em * W * Ep) + Real.exp (-s) • (Ep * W * Em)) * Ep =
          W * Q + P * W by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, P, Q]; congr 1
        · congr 1; calc _ = (Ep * Em) * W * (Ep * Ep) := by noncomm_ring
            _ = _ := by rw [h01, h11, one_mul]
        · congr 1; calc _ = (Ep * Ep) * W * (Em * Ep) := by noncomm_ring
            _ = _ := by rw [h10, h11, mul_one]), add_comm] at hmul; exact hmul
    exact sub_eq_zero.mp (sylvester_unique_of_exp_neg_decay
      (c := min (Real.exp (-s)) (Real.exp s) * c₀) (by positivity)
      (fun t ht ↦ (hdecay (Real.exp (-s)) (Real.exp_pos _) t ht).trans (Real.exp_le_exp.mpr
        (by rw [neg_mul, neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hc₀.le) ht))))
      (fun t ht ↦ (hdecay (Real.exp s) (Real.exp_pos _) t ht).trans (Real.exp_le_exp.mpr
        (by rw [neg_mul, neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hc₀.le) ht)))) hPQ)
  have hZn_v : ⟪u, Z_n v⟫_ℂ = ∫ τ : ℝ, tomitaKernel s τ *
      ⟪u, (exp ((Complex.I * τ) • A_n) * B * exp ((Complex.I * (-τ)) • A_n)) v⟫_ℂ := by
    change (innerSL ℂ u) (∫ τ : ℝ, _) = _
    rw [← (innerSL ℂ u).integral_comp_comm (hint_vec v)]; congr 1; funext τ; simp
  change ⟪E_n u, x (E_n v)⟫_ℂ = ∫ τ : ℝ, tomitaKernel s τ * ⟪E_n u, (Δ τ * A_op * Δ (-τ)) (E_n v)⟫_ℂ
  rw [show ⟪E_n u, x (E_n v)⟫_ℂ = ⟪u, Z_n v⟫_ℂ by rw [← hEq_op]; exact hEn_sa.isSymmetric u _,
    hZn_v]
  congr 1; funext τ; congr 1
  have hU_match : exp ((Complex.I * τ) • A_n) * B * exp ((Complex.I * (-τ)) • A_n) =
      E_n * (Δ τ * A_op * Δ (-τ)) * E_n :=
    calc _ = (exp ((Complex.I * τ) • A_n) * E_n) * A_op * (E_n * exp ((Complex.I * (-τ)) • A_n)) :=
          by noncomm_ring
      _ = (Δ τ * E_n) * A_op * (exp ((Complex.I * (-τ)) • A_n) * E_n) := by
          rw [(tomitaCutoff_exp_it M Ω hΩ_cyc hΩ_sep n τ).1, hEn_comm_exp]
      _ = (E_n * Δ τ) * A_op * (Δ (-τ) * E_n) := by
          rw [(tomitaCutoff_exp_it M Ω hΩ_cyc hΩ_sep n τ).2, ← Complex.ofReal_neg,
            (tomitaCutoff_exp_it M Ω hΩ_cyc hΩ_sep n (-τ)).1]
      _ = E_n * (Δ τ * A_op * Δ (-τ)) * E_n := by noncomm_ring
  rw [congr($hU_match v)]; exact (hEn_sa.isSymmetric u _).symm
private lemma tomita_resolvent_integral_rep {a' : K →L[ℂ] K} (ha' : a' ∈ M.commutant)
    (ha'_sa : IsSelfAdjoint a') (s : ℝ) {x : K →L[ℂ] K} (hx : x ∈ M)
    (hid : ∀ b ∈ M, Real.exp s * ⟪x Ω, (star b) Ω⟫_ℂ +
      (Real.exp s)⁻¹ * ⟪b Ω, (star x) Ω⟫_ℂ = ⟪b Ω, a' Ω⟫_ℂ) (u v : K) :
    ⟪u, x v⟫_ℂ = ∫ τ : ℝ, tomitaKernel s τ *
      ⟪u, (tomitaDeltaPow M Ω hΩ_cyc hΩ_sep τ * tomitaConjByJ M Ω hΩ_cyc hΩ_sep a' *
        tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-τ)) v⟫_ℂ := by
  classical
  let H := tomitaH M Ω hΩ_cyc hΩ_sep; let A_op := tomitaConjByJ M Ω hΩ_cyc hΩ_sep a'
  let Δ := tomitaDeltaPow M Ω hΩ_cyc hΩ_sep; let E := tomitaCutoffProj M Ω hΩ_cyc hΩ_sep
  have hEn_norm (n : ℕ) : ‖E n‖ ≤ 1 := by
    change ‖H.spectralPVM.proj _ _‖ ≤ 1; rw [← H.borelCalculus_indicator]
    refine H.norm_borelCalculus_le zero_le_one fun z ↦ ?_
    rw [BoundedBorelFunction.indicator_apply]
    by_cases hz : z ∈ tomitaCutoffSet M Ω hΩ_cyc hΩ_sep n <;> simp [hz]
  have hRHS_tend : Tendsto (fun n : ℕ ↦ ∫ τ : ℝ, tomitaKernel s τ *
      ⟪E n u, (Δ τ * A_op * Δ (-τ)) (E n v)⟫_ℂ) atTop (𝓝 (∫ τ : ℝ, tomitaKernel s τ *
        ⟪u, (Δ τ * A_op * Δ (-τ)) v⟫_ℂ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun τ : ℝ ↦ (‖A_op‖ * ‖u‖ * ‖v‖) * (2 * Real.cosh (Real.pi * τ))⁻¹)
      (fun n ↦ (tomita_delta_conj_integrable M Ω hΩ_cyc hΩ_sep A_op s (E n u)
        (E n v)).aestronglyMeasurable)
      (integrable_inv_two_cosh_pi.const_mul _) (fun n ↦ Eventually.of_forall fun τ ↦ ?_)
      (Eventually.of_forall fun τ ↦ Tendsto.const_mul _
        ((tomitaSpecProj_tendsto_self M Ω hΩ_cyc hΩ_sep u).inner
          ((Δ τ * A_op * Δ (-τ)).continuous.continuousAt.tendsto.comp
            (tomitaSpecProj_tendsto_self M Ω hΩ_cyc hΩ_sep v))))
    have hEu : ‖E n u‖ ≤ ‖u‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by nlinarith [hEn_norm n, norm_nonneg u])
    have hEv : ‖E n v‖ ≤ ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by nlinarith [hEn_norm n, norm_nonneg v])
    rw [norm_mul, tomitaKernel, norm_exp_div_two_cosh, mul_comm (‖A_op‖ * ‖u‖ * ‖v‖)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖⟪_, _⟫_ℂ‖ ≤ ‖u‖ * (‖Δ τ * A_op * Δ (-τ)‖ * ‖E n v‖) := (norm_inner_le_norm _ _).trans
          (mul_le_mul hEu (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (norm_nonneg _))
      _ ≤ ‖u‖ * (‖A_op‖ * ‖v‖) := mul_le_mul_of_nonneg_left (mul_le_mul
          (tomita_delta_conj_norm_le M Ω hΩ_cyc hΩ_sep A_op τ) hEv (norm_nonneg _)
          (norm_nonneg _)) (norm_nonneg _)
      _ = ‖A_op‖ * ‖u‖ * ‖v‖ := by ring
  exact tendsto_nhds_unique ((tomitaSpecProj_tendsto_self M Ω hΩ_cyc hΩ_sep u).inner
      (x.continuous.continuousAt.tendsto.comp (tomitaSpecProj_tendsto_self M Ω hΩ_cyc hΩ_sep v)))
    (hRHS_tend.congr fun n ↦
      (tomita_resolvent_on_cutoff M Ω hΩ_cyc hΩ_sep ha' ha'_sa s hx hid n u v).symm)
private lemma tomita_modular_conj_sa_mem {a' : K →L[ℂ] K} (ha' : a' ∈ M.commutant)
    (ha'_sa : IsSelfAdjoint a') (t : ℝ) :
    tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t * tomitaConjByJ M Ω hΩ_cyc hΩ_sep a' *
      tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-t) ∈ M := by
  let A_op := tomitaConjByJ M Ω hΩ_cyc hΩ_sep a'; let Δ := tomitaDeltaPow M Ω hΩ_cyc hΩ_sep
  have hmem : Δ t * A_op * Δ (-t) ∈ M.commutant.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]; intro b' hb'
    ext1 v; apply ext_inner_left ℂ; intro u
    let ϕ : ℝ → ℂ := fun τ ↦ (2 * (Real.cosh (Real.pi * τ) : ℂ))⁻¹ *
      (⟪u, (Δ τ * A_op * Δ (-τ)) (b' v)⟫_ℂ - ⟪(star b') u, (Δ τ * A_op * Δ (-τ)) v⟫_ℂ)
    have hϕ_cont : Continuous ϕ := (Continuous.inv₀ (by fun_prop) fun τ ↦
      mul_ne_zero two_ne_zero (by exact_mod_cast (Real.cosh_pos _).ne')).mul
      ((tomita_delta_conj_continuous M Ω hΩ_cyc hΩ_sep A_op u (b' v)).sub
        (tomita_delta_conj_continuous M Ω hΩ_cyc hΩ_sep A_op ((star b') u) v))
    have hϕ_int : Integrable ϕ :=
      ((tomita_delta_conj_integrable M Ω hΩ_cyc hΩ_sep A_op 0 u (b' v)).sub
        (tomita_delta_conj_integrable M Ω hΩ_cyc hΩ_sep A_op 0 ((star b') u) v)).congr
        (Eventually.of_forall fun τ ↦ by simp [ϕ, Δ, tomitaKernel, div_eq_inv_mul, mul_sub])
    have hF_zero : 𝓕 ϕ = 0 := by
      ext ξ; rw [Real.fourier_eq', Pi.zero_apply]; let s : ℝ := Real.pi * ξ
      obtain ⟨x, hx, -, -, -, hid⟩ :=
        exists_tomita_resolvent_element M Ω hΩ_cyc hΩ_sep ha' ha'_sa (Real.exp_pos s)
      have hdiff0 : (∫ τ : ℝ, tomitaKernel s τ * ⟪u, (Δ τ * A_op * Δ (-τ)) (b' v)⟫_ℂ) -
          (∫ τ : ℝ, tomitaKernel s τ * ⟪(star b') u, (Δ τ * A_op * Δ (-τ)) v⟫_ℂ) = 0 := by
        rw [← tomita_resolvent_integral_rep M Ω hΩ_cyc hΩ_sep ha' ha'_sa s hx hid u (b' v),
          ← tomita_resolvent_integral_rep M Ω hΩ_cyc hΩ_sep ha' ha'_sa s hx hid ((star b') u) v,
          show ⟪u, x (b' v)⟫_ℂ = ⟪(star b') u, x v⟫_ℂ by
            rw [show x (b' v) = b' (x v) from congr($(M.mem_commutant_iff.mp hb' x hx) v),
              ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left],
          sub_self]
      rw [← integral_sub (tomita_delta_conj_integrable M Ω hΩ_cyc hΩ_sep A_op s u (b' v))
        (tomita_delta_conj_integrable M Ω hΩ_cyc hΩ_sep A_op s ((star b') u) v)] at hdiff0
      convert hdiff0 using 1; congr 1; funext τ
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, ϕ, s, tomitaKernel]
      rw [show Complex.exp (↑(-2 * Real.pi * (ξ * τ)) * Complex.I) =
        Complex.exp (-(2 * ↑(Real.pi * ξ)) * Complex.I * ↑τ) by congr 1; push_cast; ring,
        div_eq_mul_inv]; dsimp only [Δ]; ring
    have hϕ_zero : ϕ = 0 := by
      have hinv := hϕ_cont.fourierInv_fourier_eq hϕ_int (hF_zero ▸ integrable_zero _ _ _)
      rw [hF_zero, show 𝓕⁻ (0 : ℝ → ℂ) = 0 by ext τ; rw [Real.fourierInv_eq]; simp] at hinv
      exact hinv.symm
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp (congrFun hϕ_zero t)).resolve_left
      (inv_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast (Real.cosh_pos _).ne'))))
    change ⟪u, b' ((Δ t * A_op * Δ (-t)) v)⟫_ℂ = ⟪u, (Δ t * A_op * Δ (-t)) (b' v)⟫_ℂ
    rw [heq, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rwa [M.commutant_commutant] at hmem
private lemma tomitaJ_commutant_eq :
    tomitaJ M.commutant Ω hΩ_sep (by rwa [M.commutant_commutant]) =
      tomitaJ M Ω hΩ_cyc hΩ_sep := by
  have hΩ_cyc' : M.commutant.commutant.IsCyclicVector Ω := by rwa [M.commutant_commutant]
  have hT_eq : ∀ x : K, tomitaT M.commutant Ω x = tomitaT M Ω x := fun x ↦ by
    rw [tomitaT_apply, tomitaT_apply, tomitaQ_commutant M Ω,
      show tomitaP M.commutant Ω = tomitaQ M Ω by
        have h := tomitaQ_commutant M.commutant Ω; rw [M.commutant_commutant] at h; exact h.symm,
      add_comm]
  have hR_eq : tomitaR M.commutant Ω hΩ_sep hΩ_cyc' = tomitaR M Ω hΩ_cyc hΩ_sep := by
    refine nonneg_sq_eq_imp_eq (tomitaR_nonneg M.commutant Ω hΩ_sep hΩ_cyc')
      (tomitaR_nonneg M Ω hΩ_cyc hΩ_sep) ?_
    rw [tomitaR_sq, tomitaR_sq, ← two_sub_tomitaH_eq_commutant M Ω hΩ_cyc hΩ_sep, sub_sub_cancel]
    noncomm_ring
  ext1 v
  refine (closure_minimal ?_ (isClosed_eq (tomitaJ M.commutant Ω hΩ_sep hΩ_cyc').continuous
    (tomitaJ M Ω hΩ_cyc hΩ_sep).continuous)) (tomitaR_denseRange M Ω hΩ_cyc hΩ_sep v)
  rintro _ ⟨x, rfl⟩; change tomitaJ M.commutant Ω hΩ_sep hΩ_cyc' (tomitaR M Ω hΩ_cyc hΩ_sep x) = _
  rw [← hR_eq, tomitaJ_R, hT_eq, hR_eq, tomitaJ_R]

/-- For every `a' ∈ M'` and `t : ℝ`, $\Delta^{it} (J a' J) \Delta^{-it} \in M$. -/
theorem tomita_modular_conj_commutant_mem {a' : K →L[ℂ] K} (ha' : a' ∈ M.commutant) (t : ℝ) :
    tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t * tomitaConjByJ M Ω hΩ_cyc hΩ_sep a' *
      tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-t) ∈ M := by
  obtain ⟨a₁, a₂, ha₁, ha₂, hsa₁, hsa₂, rfl, -⟩ := sa_decomp M.commutant ha'
  rw [map_add, tomitaConjByJ_smul_complex, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    RCLike.star_def, Complex.conj_I]
  exact M.add_mem (tomita_modular_conj_sa_mem M Ω hΩ_cyc hΩ_sep ha₁ hsa₁ t)
    (M.smul_mem (tomita_modular_conj_sa_mem M Ω hΩ_cyc hΩ_sep ha₂ hsa₂ t) (-Complex.I))

/-- **Tomita–Takesaki Modular Conjugation (Commutant to Algebra)**: $J M' J \subseteq M$. -/
theorem tomita_conjugation_commutant_mem {a' : K →L[ℂ] K} (ha' : a' ∈ M.commutant) :
    tomitaConjByJ M Ω hΩ_cyc hΩ_sep a' ∈ M := by
  simpa [tomitaDeltaPow_zero] using tomita_modular_conj_commutant_mem M Ω hΩ_cyc hΩ_sep ha' 0

/-- **Tomita–Takesaki Modular Conjugation (Algebra to Commutant)**: $J M J \subseteq M'$. -/
theorem tomita_conjugation_mem_commutant {a : K →L[ℂ] K} (ha : a ∈ M) :
    tomitaConjByJ M Ω hΩ_cyc hΩ_sep a ∈ M.commutant := by
  have hΩ_cyc' : M.commutant.commutant.IsCyclicVector Ω := by rwa [M.commutant_commutant]
  have h := tomita_conjugation_commutant_mem M.commutant Ω hΩ_sep hΩ_cyc'
    (by rwa [M.commutant_commutant] : a ∈ M.commutant.commutant)
  rwa [show tomitaConjByJ M.commutant Ω hΩ_sep hΩ_cyc' a = tomitaConjByJ M Ω hΩ_cyc hΩ_sep a by
    ext1 v; rw [tomitaConjByJ_apply, tomitaConjByJ_apply, tomitaJ_commutant_eq]] at h

/-- **Tomita–Takesaki Modular Conjugation Characterization**: $J a J \in M' \iff a \in M$. -/
theorem tomita_conjugation_mem_commutant_iff (a : K →L[ℂ] K) :
    tomitaConjByJ M Ω hΩ_cyc hΩ_sep a ∈ M.commutant ↔ a ∈ M :=
  ⟨fun h ↦ by simpa [tomitaConjByJ_involutive] using
      tomita_conjugation_commutant_mem M Ω hΩ_cyc hΩ_sep h,
    tomita_conjugation_mem_commutant M Ω hΩ_cyc hΩ_sep⟩

/-- **Tomita–Takesaki Modular Automorphism Group**: $\Delta^{it} M \Delta^{-it} \subseteq M$. -/
theorem tomita_modular_group_mem (t : ℝ) {a : K →L[ℂ] K} (ha : a ∈ M) :
    tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t * a * tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-t) ∈ M := by
  simpa [tomitaConjByJ_involutive] using tomita_modular_conj_commutant_mem M Ω hΩ_cyc hΩ_sep
    (tomita_conjugation_mem_commutant M Ω hΩ_cyc hΩ_sep ha) t

/-- **Tomita–Takesaki Modular Group**: $\Delta^{it} a \Delta^{-it} \in M \iff a \in M$. -/
theorem tomita_modular_group_mem_iff (t : ℝ) (a : K →L[ℂ] K) :
    tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t * a * tomitaDeltaPow M Ω hΩ_cyc hΩ_sep (-t) ∈ M ↔
      a ∈ M := by
  refine ⟨fun h ↦ ?_, tomita_modular_group_mem M Ω hΩ_cyc hΩ_sep t⟩
  have h2 := tomita_modular_group_mem M Ω hΩ_cyc hΩ_sep (-t) h
  let Δ := tomitaDeltaPow M Ω hΩ_cyc hΩ_sep
  rwa [show Δ (-t) * (Δ t * a * Δ (-t)) * Δ (- -t) = a by
    rw [neg_neg, show Δ (-t) * (Δ t * a * Δ (-t)) * Δ t = (Δ (-t) * Δ t) * a * (Δ (-t) * Δ t) by
      noncomm_ring, tomitaDeltaPow_neg_mul, one_mul, mul_one]] at h2

/-- **Tomita–Takesaki Fundamental Theorem**: `J` is an antiunitary involution fixing `Ω` with
$J M J = M'$, and $\Delta^{it}$ is a strongly continuous unitary group fixing `Ω` with
$\Delta^{it} M \Delta^{-it} = M$. -/
theorem tomita_takesaki_theorem :
    let J := tomitaJ M Ω hΩ_cyc hΩ_sep; let Δ := tomitaDeltaPow M Ω hΩ_cyc hΩ_sep
    (∀ x, J (J x) = x) ∧ (∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) ∧ (J Ω = Ω) ∧
    (∀ a : K →L[ℂ] K, tomitaConjByJ M Ω hΩ_cyc hΩ_sep a ∈ M.commutant ↔ a ∈ M) ∧
    (Δ 0 = 1) ∧ (∀ s t, Δ (s + t) = Δ s * Δ t) ∧ (∀ t, star (Δ t) = Δ (-t)) ∧ (∀ t, Δ t Ω = Ω) ∧
    (∀ v, Continuous (fun t ↦ Δ t v)) ∧ (∀ t (a : K →L[ℂ] K), Δ t * a * Δ (-t) ∈ M ↔ a ∈ M) :=
  ⟨tomitaJ_involutive M Ω hΩ_cyc hΩ_sep, tomitaJ_inner M Ω hΩ_cyc hΩ_sep,
   tomitaJ_omega M Ω hΩ_cyc hΩ_sep, tomita_conjugation_mem_commutant_iff M Ω hΩ_cyc hΩ_sep,
   tomitaDeltaPow_zero M Ω hΩ_cyc hΩ_sep, tomitaDeltaPow_add M Ω hΩ_cyc hΩ_sep,
   tomitaDeltaPow_star M Ω hΩ_cyc hΩ_sep, tomitaDeltaPow_omega M Ω hΩ_cyc hΩ_sep,
   tomitaDeltaPow_continuous_apply M Ω hΩ_cyc hΩ_sep,
   tomita_modular_group_mem_iff M Ω hΩ_cyc hΩ_sep⟩
end MainTheorems
end VonNeumannAlgebra
