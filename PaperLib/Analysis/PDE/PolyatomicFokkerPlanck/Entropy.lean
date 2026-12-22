module

public import PaperLib.Analysis.PDE.PolyatomicFokkerPlanck.Operator
public import TauCeti.MeasureTheory.Integral.Entropy.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Polyatomic Fokker–Planck Entropy, Fisher Information, and Dissipation Inequalities

Analytic entropy calculus on `KineticTheory.PhaseSpace d l = ℝ^d × ℝ^l` for linear polyatomic
Fokker–Planck operators: Maxwellian entropy, Fisher information, entropy regularity classes,
logarithmic IBP, Fisher defects, shifted Cramér–Rao, score rigidity, and one-species dissipation.

## Main declarations

* `KineticTheory.maxwellian_eq_mul_one`, `KineticTheory.integrable_maxwellian_mul_log`,
  `KineticTheory.integral_maxwellian_mul_log`, `KineticTheory.entropy_maxwellian`: scaling and
  entropy of polyatomic Maxwellians.
* `KineticTheory.velFisherInfo`, `KineticTheory.etaFisherInfo`,
  `KineticTheory.velFisherInfo_maxwellian`, `KineticTheory.etaFisherInfo_maxwellian`: Fisher
  information functionals and Maxwellian values.
* `KineticTheory.IsVelEntropyRegular`, `KineticTheory.IsEtaEntropyRegular`,
  `KineticTheory.isVelEntropyRegular_maxwellian`, `KineticTheory.isEtaEntropyRegular_maxwellian`:
  entropy regularity classes.
* `KineticTheory.integral_fpVelOp_mul_log`, `KineticTheory.integral_fpEtaOp_mul_log`,
  `KineticTheory.integral_fpVelDivOp_maxwellian_mul_log`,
  `KineticTheory.integral_fpEtaDivOp_maxwellian_mul_log`: logarithmic IBP.
* `KineticTheory.velFisherInfo_defect_eq`, `KineticTheory.etaFisherInfo_defect_eq`,
  `KineticTheory.integral_fpVelOp_mul_log_le`, `KineticTheory.integral_fpEtaOp_mul_log_le`,
  `KineticTheory.cramerRao_vel`, `KineticTheory.cramerRao_eta`,
  `KineticTheory.eq_maxwellian_of_score_eq`, `KineticTheory.integral_fpVelOp_mul_log_eq_iff`,
  `KineticTheory.integral_fpEtaOp_mul_log_eq_iff`,
  `KineticTheory.eq_maxwellian_of_fpOp_mul_log_eq`:
  defects, Cramér–Rao, and Maxwellian rigidity.
* `KineticTheory.polyatomic_temperature_coupling_le_zero`,
  `KineticTheory.polyatomic_temperature_coupling_eq_zero_iff`,
  `KineticTheory.polyatomic_one_species_dissipation_le_zero`,
  `KineticTheory.polyatomic_one_species_dissipation_eq_iff`: temperature coupling and one-species
  dissipation inequality.

## References

* Marlies Pirner, *A consistent non-linear Fokker-Planck model for a gas mixture of polyatomic
  molecules*, arXiv:2501.04029 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace KineticTheory

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace Topology

private lemma integral_finset_sum_aux {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hs_ih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    refine ⟨hfun ▸ ha_int.add hs_ih.1, ?_⟩
    rw [hfun, integral_add ha_int hs_ih.1, hs_ih.2, Finset.sum_insert ha]

private lemma vel_norm_sq_eq_sum {d l : ℕ} (z : PhaseSpace d l) (u : EuclideanSpace ℝ (Fin d)) :
    ‖z.1 - u‖ ^ 2 = ∑ i : Fin d, (z.1 i - u i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.sub_apply]

private lemma eta_norm_sq_eq_sum {d l : ℕ} (z : PhaseSpace d l) :
    ‖z.2‖ ^ 2 = ∑ j : Fin l, z.2 j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma coord_abs_le_vel {d l : ℕ} (z : PhaseSpace d l) (i : Fin d) : |z.1 i| ≤ ‖z.1‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 i

private lemma coord_abs_le_eta {d l : ℕ} (z : PhaseSpace d l) (j : Fin l) : |z.2 j| ≤ ‖z.2‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.2 j

private lemma integrable_mul_coord_pow {d l : ℕ} {g : PhaseSpace d l → ℝ} (hg : Integrable g)
    {w : PhaseSpace d l → ℝ} (hw : Continuous w) {bound : PhaseSpace d l → ℝ}
    (hb_int : Integrable bound) (hb : ∀ z, |w z * g z| ≤ |bound z|) :
    Integrable (fun z ↦ w z * g z) :=
  hb_int.norm.mono' (hw.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hb z)

private lemma integral_norm_sq_div_mass {E : Type*} [NormedAddCommGroup E] {d l : ℕ}
    {m : ℝ} (hm : 0 < m) {φ : PhaseSpace d l → E} {f : PhaseSpace d l → ℝ} {rhs : ℝ}
    (heq : ∫ z, m * ‖φ z‖ ^ 2 * f z = rhs) : ∫ z, ‖φ z‖ ^ 2 * f z = rhs / m := by
  rw [show (fun z : PhaseSpace d l ↦ m * ‖φ z‖ ^ 2 * f z) =
    fun z ↦ m * (‖φ z‖ ^ 2 * f z) from funext fun _ ↦ mul_assoc _ _ _, integral_const_mul] at heq
  simpa [hm.ne'] using congrArg (· / m) heq

/-! ### 1. Polyatomic Maxwellian scaling and entropy -/

section MaxwellianEntropy

/-- Factoring out total number density `n` from a polyatomic Maxwellian. -/
theorem maxwellian_eq_mul_one {d l : ℕ} (n m : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (Λ Θ : ℝ) (z : PhaseSpace d l) :
    maxwellian d l n m u Λ Θ z = n * maxwellian d l 1 m u Λ Θ z := by
  rw [maxwellian_apply, maxwellian_apply]; ring

private lemma log_maxwellian_eq {d l : ℕ} {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ)
    (z : PhaseSpace d l) :
    Real.log (maxwellian d l n m u Λ Θ z) =
      (Real.log n - ((d : ℝ) / 2) * Real.log (2 * π * (Λ / m)) -
        if l = 0 then 0 else ((l : ℝ) / 2) * Real.log (2 * π * (Θ / m))) -
        ‖z.1 - u‖ ^ 2 / (2 * (Λ / m)) -
        (if l = 0 then 0 else ‖z.2‖ ^ 2 / (2 * (Θ / m))) := by
  have hΛm : 0 < 2 * π * (Λ / m) := by positivity
  have hc : 0 < n * (2 * π * (Λ / m)) ^ (-(d : ℝ) / 2) *
      (if l = 0 then (1 : ℝ) else (2 * π * (Θ / m)) ^ (-(l : ℝ) / 2)) := by
    by_cases hl : l = 0
    · simp only [hl, ite_true, mul_one]; positivity
    · have := hΘ.resolve_left hl; simp only [hl, ite_false]; positivity
  rw [maxwellian_eq_exp hm u hΛ hΘ z, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  by_cases hl : l = 0
  · simp only [hl, ite_true, mul_one]
    rw [Real.log_mul hn.ne' (Real.rpow_pos_of_pos hΛm _).ne', Real.log_rpow hΛm]; ring
  · have hΘm : 0 < 2 * π * (Θ / m) := by have := hΘ.resolve_left hl; positivity
    simp only [hl, ite_false]
    rw [Real.log_mul (mul_pos hn (Real.rpow_pos_of_pos hΛm _)).ne'
        (Real.rpow_pos_of_pos hΘm _).ne',
      Real.log_mul hn.ne' (Real.rpow_pos_of_pos hΛm _).ne', Real.log_rpow hΛm,
      Real.log_rpow hΘm]; ring

private lemma maxwellian_mul_log_decomp {d l : ℕ} {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    let M := maxwellian d l n m u Λ Θ
    let c₀ : ℝ := Real.log n - ((d : ℝ) / 2) * Real.log (2 * π * (Λ / m)) -
      if l = 0 then 0 else ((l : ℝ) / 2) * Real.log (2 * π * (Θ / m))
    Integrable (fun z ↦ c₀ * M z) ∧
      Integrable (fun z ↦ (1 / (2 * (Λ / m))) * (‖z.1 - u‖ ^ 2 * M z)) ∧
      Integrable (fun z : PhaseSpace d l ↦
        if l = 0 then (0 : ℝ) else (1 / (2 * (Θ / m))) * (‖z.2‖ ^ 2 * M z)) ∧
      (fun z : PhaseSpace d l ↦ M z * Real.log (M z)) =
        fun z ↦ c₀ * M z - (1 / (2 * (Λ / m))) * (‖z.1 - u‖ ^ 2 * M z) -
          (if l = 0 then 0 else (1 / (2 * (Θ / m))) * (‖z.2‖ ^ 2 * M z)) := by
  intro M c₀
  refine ⟨(integrable_maxwellian n m u Λ Θ).const_mul c₀,
    (integrable_vel_norm_sub_pow_mul_maxwellian n hm u hΛ Θ 2).const_mul _, ?_, funext fun z ↦ ?_⟩
  · by_cases hl : l = 0
    · simp [hl]
    · simp only [hl, ite_false]
      exact (integrable_eta_norm_pow_mul_maxwellian n hm u Λ hΘ 2).const_mul _
  · rw [show M z = maxwellian d l n m u Λ Θ z from rfl, log_maxwellian_eq hn hm u hΛ hΘ z]
    by_cases hl : l = 0
    · simp [c₀, hl]; field_simp [hm.ne', hΛ.ne']
    · have hΘpos := hΘ.resolve_left hl; simp [c₀, hl]; field_simp [hm.ne', hΛ.ne', hΘpos.ne']

/-- Integrability of `M * log M` for a nondegenerate polyatomic Maxwellian `M`. -/
theorem integrable_maxwellian_mul_log {d l : ℕ} {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    Integrable (fun z ↦ maxwellian d l n m u Λ Θ z * Real.log (maxwellian d l n m u Λ Θ z)) := by
  obtain ⟨h1, h2, h3, hrew⟩ := maxwellian_mul_log_decomp hn hm u hΛ hΘ
  exact hrew ▸ (h1.sub h2).sub h3

/-- Exact value of `∫ M * log M` for a nondegenerate polyatomic Maxwellian `M`. -/
theorem integral_maxwellian_mul_log {d l : ℕ} {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    ∫ z, maxwellian d l n m u Λ Θ z * Real.log (maxwellian d l n m u Λ Θ z) =
      n * Real.log n - ((d : ℝ) / 2) * n * Real.log (2 * π * Real.exp 1 * (Λ / m)) -
        if l = 0 then 0 else ((l : ℝ) / 2) * n * Real.log (2 * π * Real.exp 1 * (Θ / m)) := by
  obtain ⟨h1, h2, h3, hrew⟩ := maxwellian_mul_log_decomp hn hm u hΛ hΘ
  have hv_mom : ∫ z, ‖z.1 - u‖ ^ 2 * maxwellian d l n m u Λ Θ z = (d : ℝ) * n * (Λ / m) := by
    rw [integral_norm_sq_div_mass hm (integral_vel_sub_norm_sq_mul_maxwellian n hm u hΛ hΘ)]; ring
  have hlog_exp : ∀ {x : ℝ},
      0 < x → Real.log (2 * π * Real.exp 1 * x) = Real.log (2 * π * x) + 1 := fun {x} hx ↦ by
    rw [show 2 * π * Real.exp 1 * x = (2 * π * x) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  have h12 : Integrable (fun z : PhaseSpace d l ↦
      (Real.log n - ((d : ℝ) / 2) * Real.log (2 * π * (Λ / m)) -
        if l = 0 then 0 else ((l : ℝ) / 2) * Real.log (2 * π * (Θ / m))) *
        maxwellian d l n m u Λ Θ z -
        (1 / (2 * (Λ / m))) * (‖z.1 - u‖ ^ 2 * maxwellian d l n m u Λ Θ z)) := h1.sub h2
  rw [hrew, integral_sub h12 h3, integral_sub h1 h2, integral_const_mul,
    integral_const_mul, integral_maxwellian n hm u hΛ hΘ, hv_mom, hlog_exp (div_pos hΛ hm)]
  by_cases hl : l = 0
  · simp only [hl, ite_true, integral_zero, sub_zero]; field_simp [hm.ne', hΛ.ne']; ring
  · have hΘpos := hΘ.resolve_left hl
    have hη_mom : ∫ z, ‖z.2‖ ^ 2 * maxwellian d l n m u Λ Θ z = (l : ℝ) * n * (Θ / m) := by
      rw [integral_norm_sq_div_mass hm (integral_eta_norm_sq_mul_maxwellian n hm u hΛ hΘ)]; ring
    simp only [hl, ite_false, integral_const_mul, hη_mom, hlog_exp (div_pos hΘpos hm)]
    field_simp [hm.ne', hΛ.ne', hΘpos.ne']; ring

/-- Exact functional entropy `Measure.entropy volume M` of a nondegenerate polyatomic Maxwellian,
canceling the `n * log n` mass term. -/
theorem entropy_maxwellian {d l : ℕ} {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    Measure.entropy volume (maxwellian d l n m u Λ Θ) =
      -((d : ℝ) / 2) * n * Real.log (2 * π * Real.exp 1 * (Λ / m)) -
        if l = 0 then 0 else ((l : ℝ) / 2) * n * Real.log (2 * π * Real.exp 1 * (Θ / m)) := by
  rw [Measure.entropy_def, integral_maxwellian_mul_log hn hm u hΛ hΘ,
    integral_maxwellian n hm u hΛ hΘ]; ring

end MaxwellianEntropy

/-! ### 2. Velocity and internal-energy Fisher information -/

section FisherInformation

/-- Translational velocity Fisher information `∫ ∑ i, (∂_{v_i} f)² / f dv dη`. -/
noncomputable def velFisherInfo {d l : ℕ} (f : PhaseSpace d l → ℝ) : ℝ :=
  ∫ z, ∑ i : Fin d, coordDerivVel f i z ^ 2 / f z

/-- Defining formula for `velFisherInfo`. -/
theorem velFisherInfo_def (d l : ℕ) :
    velFisherInfo (d := d) (l := l) =
      fun f ↦ ∫ z, ∑ i : Fin d, coordDerivVel f i z ^ 2 / f z := (rfl)

/-- Pointwise evaluation formula for `velFisherInfo`. -/
@[simp]
theorem velFisherInfo_apply {d l : ℕ} (f : PhaseSpace d l → ℝ) :
    velFisherInfo f = ∫ z, ∑ i : Fin d, coordDerivVel f i z ^ 2 / f z := (rfl)

/-- Nonnegativity of `velFisherInfo` for nonnegative densities. -/
theorem velFisherInfo_nonneg {d l : ℕ} {f : PhaseSpace d l → ℝ} (hf : ∀ z, 0 ≤ f z) :
    0 ≤ velFisherInfo f := by
  rw [velFisherInfo_apply]
  exact integral_nonneg fun z ↦ Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hf z)

/-- Zero-translational-dimension vanishing of `velFisherInfo`. -/
theorem velFisherInfo_zero_dim {l : ℕ} (f : PhaseSpace 0 l → ℝ) : velFisherInfo f = 0 := by
  simp [velFisherInfo_apply]

/-- Internal-energy Fisher information `∫ ∑ j, (∂_{η_j} f)² / f dv dη`. -/
noncomputable def etaFisherInfo {d l : ℕ} (f : PhaseSpace d l → ℝ) : ℝ :=
  ∫ z, ∑ j : Fin l, coordDerivEta f j z ^ 2 / f z

/-- Defining formula for `etaFisherInfo`. -/
theorem etaFisherInfo_def (d l : ℕ) :
    etaFisherInfo (d := d) (l := l) =
      fun f ↦ ∫ z, ∑ j : Fin l, coordDerivEta f j z ^ 2 / f z := (rfl)

/-- Pointwise evaluation formula for `etaFisherInfo`. -/
@[simp]
theorem etaFisherInfo_apply {d l : ℕ} (f : PhaseSpace d l → ℝ) :
    etaFisherInfo f = ∫ z, ∑ j : Fin l, coordDerivEta f j z ^ 2 / f z := (rfl)

/-- Nonnegativity of `etaFisherInfo` for nonnegative densities. -/
theorem etaFisherInfo_nonneg {d l : ℕ} {f : PhaseSpace d l → ℝ} (hf : ∀ z, 0 ≤ f z) :
    0 ≤ etaFisherInfo f := by
  rw [etaFisherInfo_apply]
  exact integral_nonneg fun z ↦ Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hf z)

/-- Zero-internal-dimension (monoatomic) vanishing of `etaFisherInfo`. -/
theorem etaFisherInfo_zero_dim {d : ℕ} (f : PhaseSpace d 0 → ℝ) : etaFisherInfo f = 0 := by
  simp [etaFisherInfo_apply]

/-- Velocity Fisher information of a nondegenerate polyatomic Maxwellian:
`I_v(M) = d * n * m / Λ`. -/
theorem velFisherInfo_maxwellian {d l : ℕ} {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    velFisherInfo (maxwellian d l n m u Λ Θ) = (d : ℝ) * n * m / Λ := by
  let M := maxwellian d l n m u Λ Θ
  have hpt : (fun z : PhaseSpace d l ↦ ∑ i : Fin d, coordDerivVel M i z ^ 2 / M z) =
      fun z ↦ (m / Λ ^ 2) * (m * ‖z.1 - u‖ ^ 2 * M z) := funext fun z ↦ by
    have hM0 := (maxwellian_pos (d := d) (l := l) hn hm u hΛ hΘ z).ne'
    have hterm : ∀ i : Fin d, coordDerivVel M i z ^ 2 / M z =
        (m / Λ ^ 2) * m * M z * (z.1 i - u i) ^ 2 := fun i ↦ by
      dsimp only [M]; rw [coordDerivVel_maxwellian hm u hΛ Θ i z]
      field_simp [hM0, hm.ne', hΛ.ne']
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, ← vel_norm_sq_eq_sum]; ring
  rw [velFisherInfo_apply, hpt, integral_const_mul,
    integral_vel_sub_norm_sq_mul_maxwellian n hm u hΛ hΘ]; field_simp [hΛ.ne']

/-- Internal-energy Fisher information of a nondegenerate polyatomic Maxwellian:
`I_η(M) = l * n * m / Θ` (automatically `0` when `l = 0`). -/
theorem etaFisherInfo_maxwellian {d l : ℕ} {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    etaFisherInfo (maxwellian d l n m u Λ Θ) = (l : ℝ) * n * m / Θ := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  · have hΘpos := hΘ.resolve_left hl
    let M := maxwellian d l n m u Λ Θ
    have hpt : (fun z : PhaseSpace d l ↦ ∑ j : Fin l, coordDerivEta M j z ^ 2 / M z) =
        fun z ↦ (m / Θ ^ 2) * (m * ‖z.2‖ ^ 2 * M z) := funext fun z ↦ by
      have hM0 := (maxwellian_pos (d := d) (l := l) hn hm u hΛ hΘ z).ne'
      have hterm : ∀ j : Fin l, coordDerivEta M j z ^ 2 / M z =
          (m / Θ ^ 2) * m * M z * z.2 j ^ 2 := fun j ↦ by
        dsimp only [M]; rw [coordDerivEta_maxwellian hm u Λ hΘ j z]
        field_simp [hM0, hm.ne', hΘpos.ne']
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, ← eta_norm_sq_eq_sum]; ring
    rw [etaFisherInfo_apply, hpt, integral_const_mul,
      integral_eta_norm_sq_mul_maxwellian n hm u hΛ hΘ]; field_simp [hΘpos.ne']

end FisherInformation

/-! ### 3. Entropy regularity classes and Maxwellian instances -/

section EntropyRegularity

/-- Velocity entropy regularity class ensuring validity of logarithmic integration by parts,
finite Fisher information, and defect identities for `fpVelOp`. -/
structure IsVelEntropyRegular {d l : ℕ} (f : PhaseSpace d l → ℝ) : Prop where
  pos : ∀ z : PhaseSpace d l, 0 < f z
  fpRegular : IsVelFPRegular f
  integrable_fisher : ∀ i : Fin d, Integrable (fun z ↦ coordDerivVel f i z ^ 2 / f z)
  integrable_log_mul : Integrable (fun z ↦ Real.log (f z) * f z)
  integrable_log_mul_vel_coord : ∀ i, Integrable (fun z ↦ Real.log (f z) * (z.1 i * f z))
  integrable_log_mul_deriv : ∀ i, Integrable (fun z ↦ Real.log (f z) * coordDerivVel f i z)
  integrable_log_mul_vel_coord_deriv : ∀ i : Fin d,
    Integrable (fun z ↦ Real.log (f z) * (z.1 i * coordDerivVel f i z))
  integrable_log_mul_deriv2 : ∀ i : Fin d,
    Integrable (fun z ↦ Real.log (f z) * coordDerivVel (coordDerivVel f i) i z)

/-- Internal-energy entropy regularity class ensuring validity of logarithmic integration by
parts, finite Fisher information, and defect identities for `fpEtaOp`. -/
structure IsEtaEntropyRegular {d l : ℕ} (f : PhaseSpace d l → ℝ) : Prop where
  pos : ∀ z : PhaseSpace d l, 0 < f z
  fpRegular : IsEtaFPRegular f
  integrable_fisher : ∀ j : Fin l, Integrable (fun z ↦ coordDerivEta f j z ^ 2 / f z)
  integrable_log_mul : Integrable (fun z ↦ Real.log (f z) * f z)
  integrable_log_mul_eta_coord : ∀ j, Integrable (fun z ↦ Real.log (f z) * (z.2 j * f z))
  integrable_log_mul_deriv : ∀ j, Integrable (fun z ↦ Real.log (f z) * coordDerivEta f j z)
  integrable_log_mul_eta_coord_deriv : ∀ j : Fin l,
    Integrable (fun z ↦ Real.log (f z) * (z.2 j * coordDerivEta f j z))
  integrable_log_mul_deriv2 : ∀ j : Fin l,
    Integrable (fun z ↦ Real.log (f z) * coordDerivEta (coordDerivEta f j) j z)

private lemma integrable_vel_eta_pow_mul_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) (p q : ℕ) :
    Integrable (fun z : PhaseSpace d l ↦
      ‖z.1‖ ^ p * ‖z.2‖ ^ q * maxwellian d l n m u Λ Θ z) := by
  have hv := (integrable_norm_pow_mul_shiftedGaussian u (div_pos hΛ hm) p).const_mul n
  have hη_var : 0 < (if l = 0 then (1 : ℝ) else Θ / m) := by
    by_cases hl : l = 0 <;> [simp [hl]; simp [hl, div_pos (hΘ.resolve_left hl) hm]]
  have hη : Integrable (fun η : EuclideanSpace ℝ (Fin l) ↦ ‖η‖ ^ q * etaGaussian l m Θ η) := by
    rw [etaGaussian_def]; exact integrable_norm_pow_mul_shiftedGaussian 0 hη_var q
  refine (hv.mul_prod hη).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [maxwellian_apply]; ring

private lemma abs_log_maxwellian_le {d l : ℕ} {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : PhaseSpace d l,
      |Real.log (maxwellian d l n m u Λ Θ z)| ≤ C * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
  let ac : ℝ := |Real.log n - ((d : ℝ) / 2) * Real.log (2 * π * (Λ / m)) -
    if l = 0 then 0 else ((l : ℝ) / 2) * Real.log (2 * π * (Θ / m))|
  let aᵥ : ℝ := 1 / (2 * (Λ / m))
  let aη : ℝ := if l = 0 then 0 else 1 / (2 * (Θ / m))
  have haᵥ : 0 ≤ aᵥ := by positivity
  have haη : 0 ≤ aη := by
    by_cases hl : l = 0
    · simp only [aη, hl, ite_true, le_refl]
    · have := hΘ.resolve_left hl; simp only [aη, hl, ite_false]; positivity
  refine ⟨ac + 2 * aᵥ * ‖u‖ ^ 2 + 2 * aᵥ + aη, by positivity, fun z ↦ ?_⟩
  have htri : ‖z.1 - u‖ ^ 2 ≤ 2 * ‖z.1‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z.1 u) 2
    nlinarith [sq_nonneg (‖z.1‖ - ‖u‖)]
  rw [log_maxwellian_eq hn hm u hΛ hΘ z]
  have h3 : |‖z.1 - u‖ ^ 2 / (2 * (Λ / m))| = aᵥ * ‖z.1 - u‖ ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; ring
  have h4 : |if l = 0 then (0 : ℝ) else ‖z.2‖ ^ 2 / (2 * (Θ / m))| = aη * ‖z.2‖ ^ 2 := by
    by_cases hl : l = 0 <;> [simp [aη, hl];
      (have := hΘ.resolve_left hl; simp only [aη, hl, ite_false];
        rw [abs_of_nonneg (by positivity)]; ring)]
  refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl h3.le))
    h4.le)).trans ?_
  have hdiff : (ac + 2 * aᵥ * ‖u‖ ^ 2 + 2 * aᵥ + aη) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) -
      (ac + aᵥ * (2 * ‖z.1‖ ^ 2 + 2 * ‖u‖ ^ 2) + aη * ‖z.2‖ ^ 2) =
      (ac + 2 * aᵥ * ‖u‖ ^ 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) + 2 * aᵥ * (1 + ‖z.2‖ ^ 2) +
        aη * (1 + ‖z.1‖ ^ 2) := by ring
  have hpos : 0 ≤ (ac + 2 * aᵥ * ‖u‖ ^ 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) +
      2 * aᵥ * (1 + ‖z.2‖ ^ 2) + aη * (1 + ‖z.1‖ ^ 2) := by
    have : 0 ≤ ac := abs_nonneg _; positivity
  linarith [mul_le_mul_of_nonneg_left htri haᵥ]

private lemma integrable_log_maxwellian_mul_of_bound {d l : ℕ} {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ)
    {g : PhaseSpace d l → ℝ} (hg_cont : Continuous g) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ z, |g z| ≤ B * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * maxwellian d l n m u Λ Θ z) :
    Integrable (fun z ↦ Real.log (maxwellian d l n m u Λ Θ z) * g z) := by
  let M := maxwellian d l n m u Λ Θ
  obtain ⟨C, hC, hlog⟩ := abs_log_maxwellian_le (d := d) (l := l) hn hm u hΛ hΘ
  have hpow := integrable_vel_eta_pow_mul_maxwellian n hm u hΛ hΘ
  have hdom := (((integrable_maxwellian n m u Λ Θ).add (by simpa using hpow 4 0)).add
    (by simpa using hpow 0 4)).const_mul (3 * C * B)
  have hlog_meas : AEStronglyMeasurable (fun z : PhaseSpace d l ↦ Real.log (M z)) volume :=
    ((contDiff_maxwellian d l n m u Λ Θ (k := 0)).continuous.log
      fun z ↦ (maxwellian_pos hn hm u hΛ hΘ z).ne').aestronglyMeasurable
  refine hdom.mono' (hlog_meas.mul hg_cont.aestronglyMeasurable) (Filter.Eventually.of_forall
    fun z ↦ ?_)
  have hMpos := (maxwellian_pos hn hm u hΛ hΘ z).le
  have hsq : (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ 2 ≤ 3 * (1 + ‖z.1‖ ^ 4 + ‖z.2‖ ^ 4) := by
    nlinarith [sq_nonneg (‖z.1‖ ^ 2 - 1), sq_nonneg (‖z.2‖ ^ 2 - 1),
      sq_nonneg (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2)]
  rw [Real.norm_eq_abs, abs_mul]
  calc |Real.log (M z)| * |g z|
      ≤ (C * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * (B * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * M z) :=
        mul_le_mul (hlog z) (hg z) (abs_nonneg _) (mul_nonneg hC (by positivity))
    _ ≤ C * B * (3 * (1 + ‖z.1‖ ^ 4 + ‖z.2‖ ^ 4) * M z) := by
        rw [show C * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * (B * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * M z) =
          C * B * ((1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ 2 * M z) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hMpos) (mul_nonneg hC hB)
    _ = (3 * C * B) * (M z + ‖z.1‖ ^ 4 * M z + ‖z.2‖ ^ 4 * M z) := by ring

private lemma abs_vel_sub_poly_bounds {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (z : PhaseSpace d l) :
    |z.1 i| ≤ 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ∧
    |z.1 i - u i| ≤ (1 + ‖u‖) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∧
    |z.1 i| * |z.1 i - u i| ≤ (1 + ‖u‖) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∧
    (z.1 i - u i) ^ 2 ≤ 2 * (1 + ‖u‖ ^ 2) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
  have hi := coord_abs_le_vel z i
  have hu : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hsub : |z.1 i - u i| ≤ ‖z.1‖ + ‖u‖ := (abs_sub _ _).trans (add_le_add hi hu)
  have hmul := mul_le_mul hi hsub (abs_nonneg _) (norm_nonneg _)
  have hsq : (z.1 i - u i) ^ 2 ≤ (‖z.1‖ + ‖u‖) ^ 2 := by
    nlinarith [sq_abs (z.1 i - u i), abs_nonneg (z.1 i - u i), norm_nonneg z.1, norm_nonneg u]
  refine ⟨?_, hsub.trans ?_, hmul.trans ?_, hsq.trans ?_⟩ <;>
    nlinarith [sq_nonneg (‖z.1‖ - 1), sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖, sq_nonneg ‖u‖,
      sq_nonneg (‖z.1‖ - ‖u‖), norm_nonneg z.1, norm_nonneg u,
      mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖z.1‖)]

private lemma abs_eta_poly_bounds {d l : ℕ} (j : Fin l) (z : PhaseSpace d l) :
    |z.2 j| ≤ 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ∧ z.2 j ^ 2 ≤ 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  have hj := coord_abs_le_eta z j
  exact ⟨by nlinarith [sq_nonneg (‖z.2‖ - 1), sq_nonneg ‖z.1‖],
    by nlinarith [sq_abs (z.2 j), abs_nonneg (z.2 j), sq_nonneg ‖z.1‖]⟩

/-- Every nondegenerate polyatomic Maxwellian is velocity entropy regular. -/
theorem isVelEntropyRegular_maxwellian {d l : ℕ} {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    IsVelEntropyRegular (maxwellian d l n m u Λ Θ) := by
  let M := maxwellian d l n m u Λ Θ
  have hMcd : ContDiff ℝ 2 M := contDiff_maxwellian d l n m u Λ Θ
  have hMpos : ∀ z, 0 < M z := maxwellian_pos hn hm u hΛ hΘ
  have hcd_abs : ∀ i z, |coordDerivVel M i z| = (m / Λ) * |z.1 i - u i| * M z := fun i z ↦ by
    rw [coordDerivVel_maxwellian hm u hΛ Θ i z, abs_mul, abs_neg, abs_div, abs_mul,
      abs_of_pos hm, abs_of_pos hΛ, abs_of_nonneg (hMpos z).le]; ring
  have hproj : ∀ i : Fin d, Continuous (fun z : PhaseSpace d l ↦ z.1 i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
  have hbd : ∀ {g : PhaseSpace d l → ℝ}, Continuous g →
      ∀ (B : ℝ), 0 ≤ B → (∀ z, |g z| ≤ B * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * M z) →
      Integrable (fun z ↦ Real.log (M z) * g z) := fun hg _ hB hbound ↦
    integrable_log_maxwellian_mul_of_bound hn hm u hΛ hΘ hg hB hbound
  refine ⟨hMpos, isVelFPRegular_maxwellian n hm u hΛ hΘ, ?_,
    (integrable_maxwellian_mul_log hn hm u hΛ hΘ).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _), ?_, ?_, ?_, ?_⟩
  · refine fun i ↦ ((integrable_vel_norm_sub_pow_mul_maxwellian (l := l) n hm u hΛ Θ 2).const_mul
        ((m / Λ) ^ 2)).mono' ((((continuous_coordDerivVel (hMcd.of_le (by decide)) i).pow 2).div
        hMcd.continuous fun z ↦ (hMpos z).ne').aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hMpos z).le),
      coordDerivVel_maxwellian hm u hΛ Θ i z, show (-(m * (z.1 i - u i) / Λ) * M z) ^ 2 / M z =
        (m / Λ) ^ 2 * ((z.1 i - u i) ^ 2 * M z) by field_simp [(hMpos z).ne', hΛ.ne']]
    have hle : |z.1 i - u i| ≤ ‖z.1 - u‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (z.1 - u) i
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_abs (z.1 i - u i), abs_nonneg (z.1 i - u i)]) (hMpos z).le) (sq_nonneg _)
  · exact fun i ↦ hbd ((hproj i).mul hMcd.continuous) 1 zero_le_one fun z ↦ by
      rw [abs_mul, abs_of_nonneg (hMpos z).le, one_mul]
      exact mul_le_mul_of_nonneg_right (abs_vel_sub_poly_bounds u i z).1 (hMpos z).le
  · exact fun i ↦ hbd (continuous_coordDerivVel (hMcd.of_le (by decide)) i)
      ((m / Λ) * (1 + ‖u‖)) (by positivity) fun z ↦ by
        rw [hcd_abs i z]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (abs_vel_sub_poly_bounds u i z).2.1 (div_nonneg hm.le hΛ.le))
          (hMpos z).le).trans_eq (by ring)
  · exact fun i ↦ hbd ((hproj i).mul (continuous_coordDerivVel (hMcd.of_le (by decide)) i))
      ((m / Λ) * (1 + ‖u‖)) (by positivity) fun z ↦ by
        rw [abs_mul, hcd_abs i z, show |z.1 i| * (m / Λ * |z.1 i - u i| * M z) =
          (m / Λ * (|z.1 i| * |z.1 i - u i|)) * M z by ring]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (abs_vel_sub_poly_bounds u i z).2.2.1 (div_nonneg hm.le hΛ.le))
          (hMpos z).le).trans_eq (by ring)
  · exact fun i ↦ hbd (continuous_coordDerivVel (contDiff_coordDerivVel (k := 1) hMcd i) i)
      (2 * (m / Λ) ^ 2 * (1 + ‖u‖ ^ 2) + m / Λ) (by positivity) fun z ↦ by
        rw [coordDerivVel_maxwellian_second hm u hΛ Θ i z, abs_mul, abs_of_nonneg (hMpos z).le]
        have hsub : |(m * (z.1 i - u i) / Λ) ^ 2 - m / Λ| ≤
            (m / Λ) ^ 2 * (z.1 i - u i) ^ 2 + m / Λ := (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]; ring)
        have hmul := mul_le_mul_of_nonneg_left (abs_vel_sub_poly_bounds u i z).2.2.2
          (sq_nonneg (m / Λ))
        exact mul_le_mul_of_nonneg_right (hsub.trans (by
          nlinarith [div_pos hm hΛ, sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖])) (hMpos z).le

/-- Every nondegenerate polyatomic Maxwellian is internal-energy entropy regular. -/
theorem isEtaEntropyRegular_maxwellian {d l : ℕ} {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    IsEtaEntropyRegular (maxwellian d l n m u Λ Θ) := by
  let M := maxwellian d l n m u Λ Θ
  have hMcd : ContDiff ℝ 2 M := contDiff_maxwellian d l n m u Λ Θ
  have hMpos : ∀ z, 0 < M z := maxwellian_pos hn hm u hΛ hΘ
  have hlog : Integrable (fun z ↦ Real.log (M z) * M z) :=
    (integrable_maxwellian_mul_log hn hm u hΛ hΘ).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rcases eq_or_ne l 0 with rfl | hl
  · exact ⟨hMpos, isEtaFPRegular_maxwellian n hm u hΛ hΘ, fun j ↦ Fin.elim0 j, hlog,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  · have hΘpos := hΘ.resolve_left hl
    have hcd_abs : ∀ j z, |coordDerivEta M j z| = (m / Θ) * |z.2 j| * M z := fun j z ↦ by
      rw [coordDerivEta_maxwellian hm u Λ hΘ j z, abs_mul, abs_neg, abs_div, abs_mul,
        abs_of_pos hm, abs_of_pos hΘpos, abs_of_nonneg (hMpos z).le]; ring
    have hproj : ∀ j : Fin l, Continuous (fun z : PhaseSpace d l ↦ z.2 j) := fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
    have hbd : ∀ {g : PhaseSpace d l → ℝ}, Continuous g →
        ∀ (B : ℝ), 0 ≤ B → (∀ z, |g z| ≤ B * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * M z) →
        Integrable (fun z ↦ Real.log (M z) * g z) := fun hg _ hB hbound ↦
      integrable_log_maxwellian_mul_of_bound hn hm u hΛ hΘ hg hB hbound
    refine ⟨hMpos, isEtaFPRegular_maxwellian n hm u hΛ hΘ, ?_, hlog, ?_, ?_, ?_, ?_⟩
    · refine fun j ↦ ((integrable_eta_norm_pow_mul_maxwellian (d := d) n hm u Λ hΘ 2).const_mul
          ((m / Θ) ^ 2)).mono' ((((continuous_coordDerivEta (hMcd.of_le (by decide)) j).pow 2).div
          hMcd.continuous fun z ↦ (hMpos z).ne').aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hMpos z).le),
        coordDerivEta_maxwellian hm u Λ hΘ j z, show (-(m * z.2 j / Θ) * M z) ^ 2 / M z =
          (m / Θ) ^ 2 * (z.2 j ^ 2 * M z) by field_simp [(hMpos z).ne', hΘpos.ne']]
      have hle := coord_abs_le_eta z j
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by nlinarith [sq_abs (z.2 j), abs_nonneg (z.2 j)]) (hMpos z).le) (sq_nonneg _)
    · exact fun j ↦ hbd ((hproj j).mul hMcd.continuous) 1 zero_le_one fun z ↦ by
        rw [abs_mul, abs_of_nonneg (hMpos z).le, one_mul]
        exact mul_le_mul_of_nonneg_right (abs_eta_poly_bounds j z).1 (hMpos z).le
    · exact fun j ↦ hbd (continuous_coordDerivEta (hMcd.of_le (by decide)) j) (m / Θ)
        (by positivity) fun z ↦ by
          rw [hcd_abs j z]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (abs_eta_poly_bounds j z).1 (div_nonneg hm.le hΘpos.le)) (hMpos z).le
    · exact fun j ↦ hbd ((hproj j).mul (continuous_coordDerivEta (hMcd.of_le (by decide)) j))
        (m / Θ) (by positivity) fun z ↦ by
          rw [abs_mul, hcd_abs j z,
            show |z.2 j| * (m / Θ * |z.2 j| * M z) = (m / Θ) * |z.2 j| ^ 2 * M z by ring, sq_abs]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (abs_eta_poly_bounds j z).2 (div_nonneg hm.le hΘpos.le)) (hMpos z).le
    · exact fun j ↦ hbd (continuous_coordDerivEta (contDiff_coordDerivEta (k := 1) hMcd j) j)
        ((m / Θ) ^ 2 + m / Θ) (by positivity) fun z ↦ by
          rw [coordDerivEta_maxwellian_second hm u Λ hΘ j z, abs_mul, abs_of_nonneg (hMpos z).le]
          have hsub : |(m * z.2 j / Θ) ^ 2 - m / Θ| ≤ (m / Θ) ^ 2 * z.2 j ^ 2 + m / Θ :=
            (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]; ring)
          have hmul := mul_le_mul_of_nonneg_left (abs_eta_poly_bounds j z).2 (sq_nonneg (m / Θ))
          exact mul_le_mul_of_nonneg_right (hsub.trans (by
            nlinarith [div_pos hm hΘpos, sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖])) (hMpos z).le

end EntropyRegularity

/-! ### 4. Logarithmic integration by parts, defects, Cramér–Rao, and rigidity -/

section DissipationAndRigidity

private lemma IsVelEntropyRegular.diffVel {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsVelEntropyRegular f) (z : PhaseSpace d l) :
    DifferentiableAt ℝ (fun v ↦ f (v, z.2)) z.1 :=
  (hf.fpRegular.contDiffVel z).differentiableAt (by decide)

private lemma IsVelEntropyRegular.diffDerivVel {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsVelEntropyRegular f) (i : Fin d) (z : PhaseSpace d l) :
    DifferentiableAt ℝ (fun v ↦ coordDerivVel f i (v, z.2)) z.1 :=
  ((((hf.fpRegular.contDiffVel z).fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ (coordDerivVel_def f i (v, z.2)).symm)

private lemma IsEtaEntropyRegular.diffEta {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsEtaEntropyRegular f) (z : PhaseSpace d l) :
    DifferentiableAt ℝ (fun η ↦ f (z.1, η)) z.2 :=
  (hf.fpRegular.contDiffEta z).differentiableAt (by decide)

private lemma IsEtaEntropyRegular.diffDerivEta {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsEtaEntropyRegular f) (j : Fin l) (z : PhaseSpace d l) :
    DifferentiableAt ℝ (fun η ↦ coordDerivEta f j (z.1, η)) z.2 :=
  ((((hf.fpRegular.contDiffEta z).fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun η ↦ (coordDerivEta_def f j (z.1, η)).symm)

private lemma IsVelEntropyRegular.integrable_base {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsVelEntropyRegular f) : Integrable f := by
  simpa using hf.fpRegular.integrable_mul 0 0 (by decide) (by decide)

private lemma IsVelEntropyRegular.integrable_vel_coord {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsVelEntropyRegular f) (i : Fin d) : Integrable (fun z ↦ z.1 i * f z) :=
  integrable_mul_coord_pow (w := fun z : PhaseSpace d l ↦ z.1 i) hf.integrable_base
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst)
    (by simpa using hf.fpRegular.integrable_mul 1 0 (by decide) (by decide)) fun z ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg z.1), abs_of_pos (hf.pos z)]
      exact mul_le_mul_of_nonneg_right (coord_abs_le_vel z i) (hf.pos z).le

private lemma IsVelEntropyRegular.integral_coord_sub_mul_deriv {d l : ℕ}
    {f : PhaseSpace d l → ℝ} (hf : IsVelEntropyRegular f) (u' : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    Integrable (fun z ↦ (z.1 i - u' i) * coordDerivVel f i z) ∧
      ∫ z, (z.1 i - u' i) * coordDerivVel f i z = -∫ z, f z := by
  have hd0 : Integrable (coordDerivVel f i) := by
    simpa using hf.fpRegular.integrable_deriv i 0 0 (by decide) (by decide)
  have hzd := integrable_mul_coord_pow (w := fun z : PhaseSpace d l ↦ z.1 i) hd0
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst)
    (by simpa using hf.fpRegular.integrable_deriv i 1 0 (by decide) (by decide)) fun z ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg z.1)]
      exact mul_le_mul_of_nonneg_right (coord_abs_le_vel z i) (abs_nonneg _)
  have hfg' : Integrable (fun z ↦ (z.1 i - u' i) * coordDerivVel f i z) :=
    (hzd.sub (hd0.const_mul (u' i))).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hfg : Integrable (fun z ↦ (z.1 i - u' i) * f z) :=
    ((hf.integrable_vel_coord i).sub (hf.integrable_base.const_mul (u' i))).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hibp := integral_mul_coordDerivVel_eq_neg i
    (by simpa [coordDerivVel_coord_sub] using hf.integrable_base) hfg' hfg
    (fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.sub_const _) hf.diffVel
  simp only [coordDerivVel_coord_sub, ite_true, one_mul] at hibp; exact ⟨hfg', hibp⟩

private lemma IsEtaEntropyRegular.integrable_base {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsEtaEntropyRegular f) : Integrable f := by
  simpa using hf.fpRegular.integrable_mul 0 0 (by decide) (by decide)

private lemma IsEtaEntropyRegular.integral_coord_mul_deriv {d l : ℕ}
    {f : PhaseSpace d l → ℝ} (hf : IsEtaEntropyRegular f) (j : Fin l) :
    Integrable (fun z ↦ z.2 j * coordDerivEta f j z) ∧
      ∫ z, z.2 j * coordDerivEta f j z = -∫ z, f z := by
  have hd0 : Integrable (coordDerivEta f j) := by
    simpa using hf.fpRegular.integrable_deriv j 0 0 (by decide) (by decide)
  have hproj : Continuous (fun z : PhaseSpace d l ↦ z.2 j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
  have hfg := integrable_mul_coord_pow (w := fun z : PhaseSpace d l ↦ z.2 j) hf.integrable_base
    hproj (by simpa using hf.fpRegular.integrable_mul 0 1 (by decide) (by decide)) fun z ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg z.2), abs_of_pos (hf.pos z)]
      exact mul_le_mul_of_nonneg_right (coord_abs_le_eta z j) (hf.pos z).le
  have hfg' := integrable_mul_coord_pow (w := fun z : PhaseSpace d l ↦ z.2 j) hd0 hproj
    (by simpa using hf.fpRegular.integrable_deriv j 0 1 (by decide) (by decide)) fun z ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg z.2)]
      exact mul_le_mul_of_nonneg_right (coord_abs_le_eta z j) (abs_nonneg _)
  have hibp := integral_mul_coordDerivEta_eq_neg j
    (by simpa [coordDerivEta_coord] using hf.integrable_base) hfg' hfg
    (fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt) hf.diffEta
  simp only [coordDerivEta_coord, ite_true, one_mul] at hibp; exact ⟨hfg', hibp⟩

/-- Logarithmic integration-by-parts identity for the velocity Fokker–Planck operator:
`∫ fpVelOp u σ f * log f = d * ∫ f - σ * velFisherInfo f` (independent of `u`). -/
theorem integral_fpVelOp_mul_log {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {f : PhaseSpace d l → ℝ} (hf : IsVelEntropyRegular f) :
    ∫ z, fpVelOp u σ f z * Real.log (f z) = (d : ℝ) * (∫ z, f z) - σ * velFisherInfo f := by
  let flux : Fin d → PhaseSpace d l → ℝ := fun i w ↦ (w.1 i - u i) * f w + σ * coordDerivVel f i w
  have hterm : ∀ i : Fin d, Integrable (fun z ↦ Real.log (f z) * coordDerivVel (flux i) i z) ∧
      ∫ z, Real.log (f z) * coordDerivVel (flux i) i z =
        (∫ z, f z) - σ * ∫ z, coordDerivVel f i z ^ 2 / f z := fun i ↦ by
    have hfg : Integrable (fun z ↦ Real.log (f z) * flux i z) :=
      (((hf.integrable_log_mul_vel_coord i).sub (hf.integrable_log_mul.const_mul (u i))).add
        ((hf.integrable_log_mul_deriv i).const_mul σ)).congr
        (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only [flux, Pi.add_apply, Pi.sub_apply]; ring)
    have hfg' : Integrable (fun z ↦ Real.log (f z) * coordDerivVel (flux i) i z) :=
      ((hf.integrable_log_mul.add ((hf.integrable_log_mul_vel_coord_deriv i).sub
        ((hf.integrable_log_mul_deriv i).const_mul (u i)))).add
        ((hf.integrable_log_mul_deriv2 i).const_mul σ)).congr
        (Filter.Eventually.of_forall fun z ↦ by
          have hlin :=
            ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt (x := z.1)).sub_const (u i)
          dsimp only [flux, Pi.add_apply, Pi.sub_apply]
          rw [coordDerivVel_add i z (hlin.mul (hf.diffVel z)) ((hf.diffDerivVel i z).const_mul σ),
            coordDerivVel_mul i z hlin (hf.diffVel z), coordDerivVel_coord_sub u i i z,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
            coordDerivVel_const_mul σ (coordDerivVel f i) i z]; ring)
    obtain ⟨hcs_int, hcs_val⟩ := hf.integral_coord_sub_mul_deriv u i
    have hf'g : (fun z ↦ coordDerivVel (fun w ↦ Real.log (f w)) i z * flux i z) =
        fun z ↦ (z.1 i - u i) * coordDerivVel f i z + σ * (coordDerivVel f i z ^ 2 / f z) :=
      funext fun z ↦ by
        dsimp only [flux]
        rw [coordDerivVel_log i z (hf.diffVel z) (hf.pos z).ne']; field_simp [(hf.pos z).ne']
    have hibp := integral_mul_coordDerivVel_eq_neg i
      ((hcs_int.add ((hf.integrable_fisher i).const_mul σ)).congr
        (Filter.Eventually.of_forall fun z ↦ (congrFun hf'g z).symm))
      hfg' hfg (fun z ↦ (hf.diffVel z).log (hf.pos z).ne') fun z ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.sub_const _).mul
          (hf.diffVel z)).add ((hf.diffDerivVel i z).const_mul σ)
    rw [hf'g, integral_add hcs_int ((hf.integrable_fisher i).const_mul σ),
      integral_const_mul, hcs_val] at hibp
    exact ⟨hfg', by linarith⟩
  have hsum : (fun z ↦ fpVelOp u σ f z * Real.log (f z)) =
      fun z ↦ ∑ i : Fin d, Real.log (f z) * coordDerivVel (flux i) i z := funext fun z ↦ by
    simp only [fpVelOp_def, Finset.sum_mul, flux]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hsum, (integral_finset_sum_aux Finset.univ fun i _ ↦ (hterm i).1).2,
    Finset.sum_congr rfl fun i _ ↦ (hterm i).2, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, velFisherInfo_apply,
    (integral_finset_sum_aux Finset.univ fun i _ ↦ hf.integrable_fisher i).2]

/-- Logarithmic integration-by-parts identity for the internal-energy Fokker–Planck operator:
`∫ fpEtaOp σ f * log f = l * ∫ f - σ * etaFisherInfo f`. -/
theorem integral_fpEtaOp_mul_log {d l : ℕ} (σ : ℝ) {f : PhaseSpace d l → ℝ}
    (hf : IsEtaEntropyRegular f) :
    ∫ z, fpEtaOp σ f z * Real.log (f z) = (l : ℝ) * (∫ z, f z) - σ * etaFisherInfo f := by
  let flux : Fin l → PhaseSpace d l → ℝ := fun j w ↦ w.2 j * f w + σ * coordDerivEta f j w
  have hterm : ∀ j : Fin l, Integrable (fun z ↦ Real.log (f z) * coordDerivEta (flux j) j z) ∧
      ∫ z, Real.log (f z) * coordDerivEta (flux j) j z =
        (∫ z, f z) - σ * ∫ z, coordDerivEta f j z ^ 2 / f z := fun j ↦ by
    have hfg : Integrable (fun z ↦ Real.log (f z) * flux j z) :=
      ((hf.integrable_log_mul_eta_coord j).add
        ((hf.integrable_log_mul_deriv j).const_mul σ)).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only [flux, Pi.add_apply]; ring)
    have hfg' : Integrable (fun z ↦ Real.log (f z) * coordDerivEta (flux j) j z) :=
      ((hf.integrable_log_mul.add (hf.integrable_log_mul_eta_coord_deriv j)).add
        ((hf.integrable_log_mul_deriv2 j).const_mul σ)).congr
        (Filter.Eventually.of_forall fun z ↦ by
          have hlin := (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt (x := z.2)
          dsimp only [flux, Pi.add_apply]
          rw [coordDerivEta_add j z (hlin.mul (hf.diffEta z)) ((hf.diffDerivEta j z).const_mul σ),
            coordDerivEta_mul j z hlin (hf.diffEta z), coordDerivEta_coord j j z,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
            coordDerivEta_const_mul σ (coordDerivEta f j) j z]; ring)
    obtain ⟨hcs_int, hcs_val⟩ := hf.integral_coord_mul_deriv j
    have hf'g : (fun z ↦ coordDerivEta (fun w ↦ Real.log (f w)) j z * flux j z) =
        fun z ↦ z.2 j * coordDerivEta f j z + σ * (coordDerivEta f j z ^ 2 / f z) :=
      funext fun z ↦ by
        dsimp only [flux]
        rw [coordDerivEta_log j z (hf.diffEta z) (hf.pos z).ne']; field_simp [(hf.pos z).ne']
    have hibp := integral_mul_coordDerivEta_eq_neg j
      ((hcs_int.add ((hf.integrable_fisher j).const_mul σ)).congr
        (Filter.Eventually.of_forall fun z ↦ (congrFun hf'g z).symm))
      hfg' hfg (fun z ↦ (hf.diffEta z).log (hf.pos z).ne') fun z ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.mul (hf.diffEta z)).add
          ((hf.diffDerivEta j z).const_mul σ)
    rw [hf'g, integral_add hcs_int ((hf.integrable_fisher j).const_mul σ),
      integral_const_mul, hcs_val] at hibp
    exact ⟨hfg', by linarith⟩
  have hsum : (fun z ↦ fpEtaOp σ f z * Real.log (f z)) =
      fun z ↦ ∑ j : Fin l, Real.log (f z) * coordDerivEta (flux j) j z := funext fun z ↦ by
    simp only [fpEtaOp_def, Finset.sum_mul, flux]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hsum, (integral_finset_sum_aux Finset.univ fun j _ ↦ (hterm j).1).2,
    Finset.sum_congr rfl fun j _ ↦ (hterm j).2, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, etaFisherInfo_apply,
    (integral_finset_sum_aux Finset.univ fun j _ ↦ hf.integrable_fisher j).2]

/-- Logarithmic integration-by-parts identity for the divergence-form velocity Fokker–Planck
operator around a polyatomic Maxwellian. -/
theorem integral_fpVelDivOp_maxwellian_mul_log {d l : ℕ} {n m : ℝ} (hn : n ≠ 0) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ)
    {f : PhaseSpace d l → ℝ} (hf : IsVelEntropyRegular f) :
    ∫ z, fpVelDivOp (Λ / m) (maxwellian d l n m u Λ Θ) f z * Real.log (f z) =
      (d : ℝ) * (∫ z, f z) - (Λ / m) * velFisherInfo f := by
  have hcongr : (fun z : PhaseSpace d l ↦
      fpVelDivOp (Λ / m) (maxwellian d l n m u Λ Θ) f z * Real.log (f z)) =
      fun z ↦ fpVelOp u (Λ / m) f z * Real.log (f z) := funext fun z ↦ by
    rw [fpVelDivOp_maxwellian hn hm u hΛ hΘ (hf.fpRegular.contDiffVel z)]
  rw [hcongr, integral_fpVelOp_mul_log u (Λ / m) hf]

/-- Logarithmic integration-by-parts identity for the divergence-form internal-energy
Fokker–Planck operator around a polyatomic Maxwellian. -/
theorem integral_fpEtaDivOp_maxwellian_mul_log {d l : ℕ} {n m : ℝ} (hn : n ≠ 0) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ)
    {f : PhaseSpace d l → ℝ} (hf : IsEtaEntropyRegular f) :
    ∫ z, fpEtaDivOp (Θ / m) (maxwellian d l n m u Λ Θ) f z * Real.log (f z) =
      (l : ℝ) * (∫ z, f z) - (Θ / m) * etaFisherInfo f := by
  have hcongr : (fun z : PhaseSpace d l ↦
      fpEtaDivOp (Θ / m) (maxwellian d l n m u Λ Θ) f z * Real.log (f z)) =
      fun z ↦ fpEtaOp (Θ / m) f z * Real.log (f z) := funext fun z ↦ by
    rw [fpEtaDivOp_maxwellian hn hm u hΛ hΘ (hf.fpRegular.contDiffEta z)]
  rw [hcongr, integral_fpEtaOp_mul_log (Θ / m) hf]

private lemma integrable_vel_norm_sub_sq_mul {d l : ℕ} (u' : EuclideanSpace ℝ (Fin d))
    {f : PhaseSpace d l → ℝ} (hf : IsVelEntropyRegular f) :
    Integrable (fun z : PhaseSpace d l ↦ ‖z.1 - u'‖ ^ 2 * f z) := by
  have h2 : Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ 2 * f z) := by
    simpa using hf.fpRegular.integrable_mul 2 0 (by decide) (by decide)
  refine ((h2.const_mul 2).add (hf.integrable_base.const_mul (2 * ‖u'‖ ^ 2))).mono'
    (((continuous_fst.sub continuous_const).norm.pow 2).aestronglyMeasurable.mul
      hf.integrable_base.aestronglyMeasurable) (Filter.Eventually.of_forall fun z ↦ ?_)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z.1 u') 2
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.pos z).le)]
  dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖z.1‖ - ‖u'‖), (hf.pos z).le]

private lemma integrable_vel_score_sq_div {d l : ℕ} (u' : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) {f : PhaseSpace d l → ℝ} (hf : IsVelEntropyRegular f) :
    Integrable (fun z : PhaseSpace d l ↦
      ∑ i : Fin d, ((z.1 i - u' i) / σ * f z + coordDerivVel f i z) ^ 2 / f z) := by
  have h20 : Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ 2 * f z) := by
    simpa using hf.fpRegular.integrable_mul 2 0 (by decide) (by decide)
  refine (integral_finset_sum_aux Finset.univ fun i _ ↦ ?_).1
  have h2 := integrable_mul_coord_pow (w := fun z : PhaseSpace d l ↦ z.1 i ^ 2)
    hf.integrable_base (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst).pow 2)
    h20 fun z ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (hf.pos z), abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)]
      have := coord_abs_le_vel z i
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (z.1 i), abs_nonneg (z.1 i)])
        (hf.pos z).le
  have hsq : Integrable (fun z : PhaseSpace d l ↦ (z.1 i - u' i) ^ 2 * f z) :=
    ((h2.sub ((hf.integrable_vel_coord i).const_mul (2 * u' i))).add
      (hf.integrable_base.const_mul (u' i ^ 2))).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  refine (((hsq.const_mul (σ ^ 2)⁻¹).add ((hf.integral_coord_sub_mul_deriv u' i).1.const_mul
    (2 / σ))).add (hf.integrable_fisher i)).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.add_apply]; field_simp [(hf.pos z).ne', hσ.ne']; ring

private lemma integrable_eta_score_sq_div {d l : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {f : PhaseSpace d l → ℝ} (hf : IsEtaEntropyRegular f) :
    Integrable (fun z : PhaseSpace d l ↦
      ∑ j : Fin l, (z.2 j / σ * f z + coordDerivEta f j z) ^ 2 / f z) := by
  have h20 : Integrable (fun z : PhaseSpace d l ↦ ‖z.2‖ ^ 2 * f z) := by
    simpa using hf.fpRegular.integrable_mul 0 2 (by decide) (by decide)
  refine (integral_finset_sum_aux Finset.univ fun j _ ↦ ?_).1
  have hsq := integrable_mul_coord_pow (w := fun z : PhaseSpace d l ↦ z.2 j ^ 2)
    hf.integrable_base (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd).pow 2)
    h20 fun z ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (hf.pos z), abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)]
      have := coord_abs_le_eta z j
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (z.2 j), abs_nonneg (z.2 j)])
        (hf.pos z).le
  refine (((hsq.const_mul (σ ^ 2)⁻¹).add ((hf.integral_coord_mul_deriv j).1.const_mul
    (2 / σ))).add (hf.integrable_fisher j)).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.add_apply]; field_simp [(hf.pos z).ne', hσ.ne']; ring

/-- Velocity Fisher information defect identity: completing the square between the centered
second moment and the velocity Fisher information. -/
theorem velFisherInfo_defect_eq {d l : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (u' : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ} (hf : IsVelEntropyRegular f) :
    σ * ∫ z, (∑ i : Fin d, ((z.1 i - u' i) / σ * f z + coordDerivVel f i z) ^ 2 / f z) =
      (σ⁻¹ * (∫ z, ‖z.1 - u'‖ ^ 2 * f z) - (d : ℝ) * (∫ z, f z)) -
        ((d : ℝ) * (∫ z, f z) - σ * velFisherInfo f) := by
  have hsum_pt : (fun z : PhaseSpace d l ↦
      σ * ∑ i : Fin d, ((z.1 i - u' i) / σ * f z + coordDerivVel f i z) ^ 2 / f z) =
      fun z ↦ σ⁻¹ * (‖z.1 - u'‖ ^ 2 * f z) +
        (∑ i : Fin d, 2 * ((z.1 i - u' i) * coordDerivVel f i z)) +
        σ * (∑ i : Fin d, coordDerivVel f i z ^ 2 / f z) := funext fun z ↦ by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ (by
        field_simp [(hf.pos z).ne', hσ.ne']; ring :
        σ * (((z.1 i - u' i) / σ * f z + coordDerivVel f i z) ^ 2 / f z) =
          σ⁻¹ * f z * (z.1 i - u' i) ^ 2 + 2 * ((z.1 i - u' i) * coordDerivVel f i z) +
            σ * (coordDerivVel f i z ^ 2 / f z)),
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      show ∑ i : Fin d, σ⁻¹ * f z * (z.1 i - u' i) ^ 2 =
        σ⁻¹ * (‖z.1 - u'‖ ^ 2 * f z) by rw [← Finset.mul_sum, ← vel_norm_sq_eq_sum]; ring]
    congr 1; rw [← Finset.mul_sum]
  have hA := (integrable_vel_norm_sub_sq_mul u' hf).const_mul σ⁻¹
  have hB := integral_finset_sum_aux Finset.univ fun i _ ↦
    (hf.integral_coord_sub_mul_deriv u' i).1.const_mul 2
  have hC := (integral_finset_sum_aux Finset.univ fun i _ ↦ hf.integrable_fisher i).1.const_mul σ
  have hadd1 := integral_add (hA.add hB.1) hC; have hadd2 := integral_add hA hB.1
  dsimp only [Pi.add_apply] at hadd1 hadd2
  rw [← integral_const_mul, hsum_pt, hadd1, hadd2, integral_const_mul, hB.2, integral_const_mul,
    ← velFisherInfo_apply, Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_const_mul, (hf.integral_coord_sub_mul_deriv u' i).2],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Internal-energy Fisher information defect identity: completing the square between the
internal second moment and the internal-energy Fisher information. -/
theorem etaFisherInfo_defect_eq {d l : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {f : PhaseSpace d l → ℝ} (hf : IsEtaEntropyRegular f) :
    σ * ∫ z, (∑ j : Fin l, (z.2 j / σ * f z + coordDerivEta f j z) ^ 2 / f z) =
      (σ⁻¹ * (∫ z, ‖z.2‖ ^ 2 * f z) - (l : ℝ) * (∫ z, f z)) -
        ((l : ℝ) * (∫ z, f z) - σ * etaFisherInfo f) := by
  have hsum_pt : (fun z : PhaseSpace d l ↦
      σ * ∑ j : Fin l, (z.2 j / σ * f z + coordDerivEta f j z) ^ 2 / f z) =
      fun z ↦ σ⁻¹ * (‖z.2‖ ^ 2 * f z) + (∑ j : Fin l, 2 * (z.2 j * coordDerivEta f j z)) +
        σ * (∑ j : Fin l, coordDerivEta f j z ^ 2 / f z) := funext fun z ↦ by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ (by
        field_simp [(hf.pos z).ne', hσ.ne']; ring :
        σ * ((z.2 j / σ * f z + coordDerivEta f j z) ^ 2 / f z) =
          σ⁻¹ * f z * z.2 j ^ 2 + 2 * (z.2 j * coordDerivEta f j z) +
            σ * (coordDerivEta f j z ^ 2 / f z)),
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      show ∑ j : Fin l, σ⁻¹ * f z * z.2 j ^ 2 =
        σ⁻¹ * (‖z.2‖ ^ 2 * f z) by rw [← Finset.mul_sum, ← eta_norm_sq_eq_sum]; ring]
    congr 1; rw [← Finset.mul_sum]
  have hA : Integrable (fun z : PhaseSpace d l ↦ σ⁻¹ * (‖z.2‖ ^ 2 * f z)) := by
    simpa using (hf.fpRegular.integrable_mul 0 2 (by decide) (by decide)).const_mul σ⁻¹
  have hB := integral_finset_sum_aux Finset.univ fun j _ ↦
    (hf.integral_coord_mul_deriv j).1.const_mul 2
  have hC := (integral_finset_sum_aux Finset.univ fun j _ ↦ hf.integrable_fisher j).1.const_mul σ
  have hadd1 := integral_add (hA.add hB.1) hC; have hadd2 := integral_add hA hB.1
  dsimp only [Pi.add_apply] at hadd1 hadd2
  rw [← integral_const_mul, hsum_pt, hadd1, hadd2, integral_const_mul, hB.2, integral_const_mul,
    ← etaFisherInfo_apply, Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, (hf.integral_coord_mul_deriv j).2],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Shifted velocity entropy-dissipation bound:
`∫ fpVelOp u σ f * log f ≤ σ⁻¹ ∫ ‖v - u'‖² f - d ∫ f` for any `u, u'` and `σ > 0`. -/
theorem integral_fpVelOp_mul_log_le {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) {σ : ℝ}
    (hσ : 0 < σ) (u' : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ}
    (hf : IsVelEntropyRegular f) :
    ∫ z, fpVelOp u σ f z * Real.log (f z) ≤
      σ⁻¹ * (∫ z, ‖z.1 - u'‖ ^ 2 * f z) - (d : ℝ) * (∫ z, f z) := by
  have hdef := velFisherInfo_defect_eq hσ u' hf
  have hnn : 0 ≤ σ * ∫ z, (∑ i : Fin d,
      ((z.1 i - u' i) / σ * f z + coordDerivVel f i z) ^ 2 / f z) :=
    mul_nonneg hσ.le (integral_nonneg fun z ↦ Finset.sum_nonneg fun i _ ↦
      div_nonneg (sq_nonneg _) (hf.pos z).le)
  rw [integral_fpVelOp_mul_log u σ hf]; linarith

/-- Shifted internal-energy entropy-dissipation bound:
`∫ fpEtaOp σ f * log f ≤ σ⁻¹ ∫ ‖η‖² f - l ∫ f` for `σ > 0`. -/
theorem integral_fpEtaOp_mul_log_le {d l : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {f : PhaseSpace d l → ℝ} (hf : IsEtaEntropyRegular f) :
    ∫ z, fpEtaOp σ f z * Real.log (f z) ≤
      σ⁻¹ * (∫ z, ‖z.2‖ ^ 2 * f z) - (l : ℝ) * (∫ z, f z) := by
  have hdef := etaFisherInfo_defect_eq hσ hf
  have hnn : 0 ≤ σ * ∫ z, (∑ j : Fin l,
      (z.2 j / σ * f z + coordDerivEta f j z) ^ 2 / f z) :=
    mul_nonneg hσ.le (integral_nonneg fun z ↦ Finset.sum_nonneg fun j _ ↦
      div_nonneg (sq_nonneg _) (hf.pos z).le)
  rw [integral_fpEtaOp_mul_log σ hf]; linarith

private lemma quad_discriminant_le {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ σ : ℝ, 0 < σ → 2 * B ≤ σ⁻¹ * C + σ * A) : B ^ 2 ≤ C * A := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · suffices B = 0 by simp [this]
    by_contra hne
    have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hne)
    have h1 := h ((C + 1) / B) (div_pos (by linarith) hBpos)
    rw [mul_zero, add_zero, inv_div] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ C + 1)
    have h3 : B / (C + 1) * C * (C + 1) = B * C := by field_simp [(by linarith : C + 1 ≠ 0)]
    nlinarith
  · rcases hC.eq_or_lt with rfl | hC_pos
    · suffices B = 0 by simp [this]
      by_contra hne
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hne)
      have h1 := h (B / A) (div_pos hBpos hA_pos)
      rw [mul_zero, zero_add, div_mul_cancel₀ _ hA_pos.ne'] at h1; linarith
    · have h1 := h (Real.sqrt (C / A)) (Real.sqrt_pos.mpr (div_pos hC_pos hA_pos))
      have hsq : Real.sqrt (C / A) ^ 2 = C / A := Real.sq_sqrt (div_pos hC_pos hA_pos).le
      have hs1 : (Real.sqrt (C / A))⁻¹ * C = Real.sqrt (C * A) :=
        (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp (by
          rw [mul_pow, inv_pow, hsq, Real.sq_sqrt (mul_nonneg hC hA)]; field_simp [hA_pos.ne'])
      have hs2 : Real.sqrt (C / A) * A = Real.sqrt (C * A) :=
        (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp (by
          rw [mul_pow, hsq, Real.sq_sqrt (mul_nonneg hC hA)]; field_simp [hA_pos.ne'])
      rw [hs1, hs2] at h1
      calc B ^ 2 ≤ (Real.sqrt (C * A)) ^ 2 := pow_le_pow_left₀ hB (by linarith) 2
        _ = C * A := Real.sq_sqrt (mul_nonneg hC hA)

/-- Shifted velocity Cramér–Rao inequality:
`d² (∫ f)² ≤ (∫ ‖v - u'‖² f) * velFisherInfo f`. -/
theorem cramerRao_vel {d l : ℕ} (u' : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ}
    (hf : IsVelEntropyRegular f) :
    (d : ℝ) ^ 2 * (∫ z, f z) ^ 2 ≤ (∫ z, ‖z.1 - u'‖ ^ 2 * f z) * velFisherInfo f := by
  simpa [mul_pow] using quad_discriminant_le (velFisherInfo_nonneg fun z ↦ (hf.pos z).le)
    (mul_nonneg (Nat.cast_nonneg d) (integral_nonneg fun z ↦ (hf.pos z).le))
    (integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hf.pos z).le) fun σ hσ ↦ by
      have hle := integral_fpVelOp_mul_log_le 0 hσ u' hf
      rw [integral_fpVelOp_mul_log 0 σ hf] at hle; linarith

/-- Internal-energy Cramér–Rao inequality:
`l² (∫ f)² ≤ (∫ ‖η‖² f) * etaFisherInfo f`. -/
theorem cramerRao_eta {d l : ℕ} {f : PhaseSpace d l → ℝ} (hf : IsEtaEntropyRegular f) :
    (l : ℝ) ^ 2 * (∫ z, f z) ^ 2 ≤ (∫ z, ‖z.2‖ ^ 2 * f z) * etaFisherInfo f := by
  simpa [mul_pow] using quad_discriminant_le (etaFisherInfo_nonneg fun z ↦ (hf.pos z).le)
    (mul_nonneg (Nat.cast_nonneg l) (integral_nonneg fun z ↦ (hf.pos z).le))
    (integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hf.pos z).le) fun σ hσ ↦ by
      have hle := integral_fpEtaOp_mul_log_le hσ hf
      rw [integral_fpEtaOp_mul_log σ hf] at hle; linarith

private lemma slice_eq_mul_shiftedGaussian {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (u : EuclideanSpace ℝ (Fin k)) {g : EuclideanSpace ℝ (Fin k) → ℝ}
    (hg : ∀ x, DifferentiableAt ℝ g x)
    (hscore : ∀ i : Fin k, ∀ x, (x i - u i) / σ * g x +
      fderiv ℝ g x (EuclideanSpace.single i 1) = 0) (x : EuclideanSpace ℝ (Fin k)) :
    g x = (g u / shiftedGaussian k u σ u) * shiftedGaussian k u σ x := by
  let G := shiftedGaussian k u σ
  have hGpos : ∀ w, 0 < G w := shiftedGaussian_pos hσ
  have hGdiff : ∀ w, DifferentiableAt ℝ G w := fun w ↦
    (hasFDerivAt_shiftedGaussian hσ w).differentiableAt
  have hqfd : ∀ w, fderiv ℝ (fun w ↦ g w / G w) w = 0 := fun w ↦ by
    ext v
    have hv : v = ∑ i : Fin k, v i • EuclideanSpace.single i 1 := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin k) ℝ).sum_repr v).symm
    have hcoord : ∀ i : Fin k, fderiv ℝ (fun w ↦ g w / G w) w (EuclideanSpace.single i 1) = 0 :=
      fun i ↦ by
        have hcd := coordDerivVel_div (d := k) (l := 0) (f := fun z ↦ g z.1)
          (g := fun z ↦ G z.1) i (w, 0) (hg w) (hGdiff w) (hGpos w).ne'
        have hGcd : coordDerivVel (fun z : PhaseSpace k 0 ↦ G z.1) i (w, 0) =
            -((w i - u i) / σ) * G w := fderiv_shiftedGaussian_single hσ w i
        change fderiv ℝ (fun w ↦ g w / G w) w (EuclideanSpace.single i 1) =
          (fderiv ℝ g w (EuclideanSpace.single i 1) * G w -
            g w * coordDerivVel (fun z : PhaseSpace k 0 ↦ G z.1) i (w, 0)) / G w ^ 2 at hcd
        rw [hcd, hGcd, show fderiv ℝ g w (EuclideanSpace.single i 1) * G w -
            g w * (-((w i - u i) / σ) * G w) =
            G w * ((w i - u i) / σ * g w + fderiv ℝ g w (EuclideanSpace.single i 1)) by ring,
          hscore i w, mul_zero, zero_div]
    rw [hv, map_sum]; simp [hcoord]
  have hconst := is_const_of_fderiv_eq_zero (fun w ↦ by
    simpa only [div_eq_mul_inv] using (hg w).fun_mul ((hGdiff w).fun_inv (hGpos w).ne')) hqfd x u
  calc g x = (g x / G x) * G x := (div_mul_cancel₀ _ (hGpos x).ne').symm
    _ = (g u / G u) * G x := by rw [hconst]

private lemma vel_const_of_score_zero {d l : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (u' : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ}
    (hf_diff : ∀ z : PhaseSpace d l, DifferentiableAt ℝ (fun v ↦ f (v, z.2)) z.1)
    (hscore : ∀ i : Fin d, ∀ z : PhaseSpace d l,
      (z.1 i - u' i) / σ * f z + coordDerivVel f i z = 0)
    (η : EuclideanSpace ℝ (Fin l)) (v : EuclideanSpace ℝ (Fin d)) :
    f (v, η) = (f (u', η) / shiftedGaussian d u' σ u') * shiftedGaussian d u' σ v :=
  slice_eq_mul_shiftedGaussian hσ u' (fun w ↦ hf_diff (w, η))
    (fun i w ↦ by simpa [coordDerivVel_def] using hscore i (w, η)) v

private lemma eta_const_of_score_zero {d l : ℕ} {m Θ : ℝ} (hm : 0 < m)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ}
    (hf_diff : ∀ z : PhaseSpace d l, DifferentiableAt ℝ (fun η ↦ f (z.1, η)) z.2)
    (hscore : ∀ j : Fin l, ∀ z : PhaseSpace d l,
      z.2 j / (Θ / m) * f z + coordDerivEta f j z = 0)
    (v : EuclideanSpace ℝ (Fin d)) (η : EuclideanSpace ℝ (Fin l)) :
    f (v, η) = (f (v, 0) / etaGaussian l m Θ 0) * etaGaussian l m Θ η := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [Subsingleton.elim η 0, etaGaussian_zero_dim, div_one, mul_one]
  · simp_rw [etaGaussian_of_ne_zero hl]
    exact slice_eq_mul_shiftedGaussian (div_pos (hΘ.resolve_left hl) hm) 0
      (fun w ↦ hf_diff (v, w))
      (fun j w ↦ by simpa [coordDerivEta_def] using hscore j (v, w)) η

private lemma maxwellian_of_factors {d l : ℕ} {n m : ℝ} (hm : 0 < m)
    (u' : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ)
    {f : PhaseSpace d l → ℝ} (hn : ∫ z, f z = n)
    (hfac_v : ∀ v η, f (v, η) = (f (u', η) / shiftedGaussian d u' (Λ / m) u') *
      shiftedGaussian d u' (Λ / m) v)
    (hfac_η : ∀ v η, f (v, η) = (f (v, 0) / etaGaussian l m Θ 0) * etaGaussian l m Θ η) :
    f = maxwellian d l n m u' Λ Θ := by
  let c : ℝ := f (u', 0) / (shiftedGaussian d u' (Λ / m) u' * etaGaussian l m Θ 0)
  have hGv0 : shiftedGaussian d u' (Λ / m) u' ≠ 0 := (shiftedGaussian_pos (div_pos hΛ hm) u').ne'
  have hGη0 : etaGaussian l m Θ 0 ≠ 0 := by
    by_cases hl : l = 0
    · rw [etaGaussian_def, ite_eq_left_iff.mpr fun h ↦ absurd hl h]
      exact (shiftedGaussian_pos one_pos 0).ne'
    · rw [etaGaussian_of_ne_zero hl]
      exact (shiftedGaussian_pos (div_pos (hΘ.resolve_left hl) hm) 0).ne'
  have hpt : ∀ z : PhaseSpace d l, f z = c * maxwellian d l 1 m u' Λ Θ z := fun z ↦ by
    have hv := hfac_v z.1 z.2; have hη := hfac_η u' z.2
    rw [← Prod.mk.eta (p := z), hv, hη, maxwellian_apply, one_mul]
    dsimp only [c]; field_simp [hGv0, hGη0]
  have hc : c = n := by
    rw [← hn, show f = fun z ↦ c * maxwellian d l 1 m u' Λ Θ z from funext hpt,
      integral_const_mul, integral_maxwellian 1 hm u' hΛ hΘ, mul_one]
  funext z; rw [hpt z, hc, ← maxwellian_eq_mul_one]

/-- Gaussian score rigidity: any separately differentiable density whose velocity and
internal-energy scores vanish everywhere is a polyatomic Maxwellian. -/
theorem eq_maxwellian_of_score_eq {d l : ℕ} {n m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ)
    {f : PhaseSpace d l → ℝ}
    (hf_vel : ∀ z : PhaseSpace d l, DifferentiableAt ℝ (fun v ↦ f (v, z.2)) z.1)
    (hf_eta : ∀ z : PhaseSpace d l, DifferentiableAt ℝ (fun η ↦ f (z.1, η)) z.2)
    (hn : ∫ z, f z = n)
    (hv_score : ∀ i : Fin d, ∀ z : PhaseSpace d l,
      (z.1 i - u i) / (Λ / m) * f z + coordDerivVel f i z = 0)
    (hη_score : ∀ j : Fin l, ∀ z : PhaseSpace d l,
      z.2 j / (Θ / m) * f z + coordDerivEta f j z = 0) : f = maxwellian d l n m u Λ Θ :=
  maxwellian_of_factors hm u hΛ hΘ hn
    (fun v η ↦ vel_const_of_score_zero (div_pos hΛ hm) u hf_vel hv_score η v)
    (fun v η ↦ eta_const_of_score_zero hm hΘ hf_eta hη_score v η)

private lemma ae_zero_of_integral_sum_sq_div {d l m : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : ∀ z, 0 < f z) {g : Fin m → PhaseSpace d l → ℝ}
    (hg_int : Integrable (fun z ↦ ∑ k : Fin m, g k z ^ 2 / f z))
    (hg_zero : ∫ z, ∑ k : Fin m, g k z ^ 2 / f z = 0) :
    ∀ᵐ z : PhaseSpace d l, ∀ k : Fin m, g k z = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun z ↦ Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hf z).le) hg_int).mp hg_zero
  filter_upwards [hae] with z hz k
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ div_nonneg (sq_nonneg _) (hf z).le)).mp hz k (Finset.mem_univ k)
  exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hk0).resolve_right (hf z).ne')

private lemma vel_factor_of_defect_eq_zero {d l : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (u' : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ} (hf : IsVelEntropyRegular f)
    (hcont_eta : ∀ v : EuclideanSpace ℝ (Fin d), Continuous (fun η ↦ f (v, η)))
    (heq : ∫ z, fpVelOp u' σ f z * Real.log (f z) =
      σ⁻¹ * (∫ z, ‖z.1 - u'‖ ^ 2 * f z) - (d : ℝ) * (∫ z, f z)) :
    ∀ v η, f (v, η) = (f (u', η) / shiftedGaussian d u' σ u') * shiftedGaussian d u' σ v := by
  have hmul : σ * ∫ z, ∑ i : Fin d,
      ((z.1 i - u' i) / σ * f z + coordDerivVel f i z) ^ 2 / f z = 0 := by
    rw [velFisherInfo_defect_eq hσ u' hf, ← integral_fpVelOp_mul_log u' σ hf, heq, sub_self]
  have hae := ae_zero_of_integral_sum_sq_div hf.pos (integrable_vel_score_sq_div u' hσ hf)
    ((mul_eq_zero.mp hmul).resolve_left hσ.ne')
  have hslice : ∀ᵐ η : EuclideanSpace ℝ (Fin l), ∀ v : EuclideanSpace ℝ (Fin d),
      f (v, η) = (f (u', η) / shiftedGaussian d u' σ u') * shiftedGaussian d u' σ v := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae)] with η hη v
    have hcd : ContDiff ℝ 2 (fun w ↦ f (w, η)) :=
      contDiff_iff_contDiffAt.mpr fun w ↦ hf.fpRegular.contDiffVel (w, η)
    refine vel_const_of_score_zero (d := d) (l := 0) hσ u' (f := fun z ↦ f (z.1, η))
      (fun z ↦ hf.diffVel (z.1, η)) (fun i z ↦ congrFun (Measure.eq_of_ae_eq
        (hη.mono fun w hw ↦ hw i) ?_ continuous_zero) z.1) 0 v
    simp_rw [coordDerivVel_def]
    exact ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).div_const σ).mul
      hcd.continuous).add (((hcd.fderiv_right (m := 1) (by decide)).continuous).clm_apply
      continuous_const)
  exact fun v η ↦ congrFun (Measure.eq_of_ae_eq (hslice.mono fun ζ hζ ↦ hζ v)
    (hcont_eta v) (((hcont_eta u').div_const _).mul_const _)) η

private lemma eta_factor_of_defect_eq_zero {d l : ℕ} {m Θ : ℝ} (hm : 0 < m) (hΘ : 0 < Θ)
    {f : PhaseSpace d l → ℝ} (hf : IsEtaEntropyRegular f)
    (hcont_vel : ∀ η : EuclideanSpace ℝ (Fin l), Continuous (fun v ↦ f (v, η)))
    (heq : ∫ z, fpEtaOp (Θ / m) f z * Real.log (f z) =
      (Θ / m)⁻¹ * (∫ z, ‖z.2‖ ^ 2 * f z) - (l : ℝ) * (∫ z, f z)) :
    ∀ v η, f (v, η) = (f (v, 0) / etaGaussian l m Θ 0) * etaGaussian l m Θ η := by
  have hσ : 0 < Θ / m := div_pos hΘ hm
  have hmul : (Θ / m) * ∫ z, ∑ j : Fin l,
      (z.2 j / (Θ / m) * f z + coordDerivEta f j z) ^ 2 / f z = 0 := by
    rw [etaFisherInfo_defect_eq hσ hf, ← integral_fpEtaOp_mul_log (Θ / m) hf, heq, sub_self]
  have hae := ae_zero_of_integral_sum_sq_div hf.pos (integrable_eta_score_sq_div hσ hf)
    ((mul_eq_zero.mp hmul).resolve_left hσ.ne')
  have hslice : ∀ᵐ v : EuclideanSpace ℝ (Fin d), ∀ η : EuclideanSpace ℝ (Fin l),
      f (v, η) = (f (v, 0) / etaGaussian l m Θ 0) * etaGaussian l m Θ η := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae] with v hv η
    have hcd : ContDiff ℝ 2 (fun ζ ↦ f (v, ζ)) :=
      contDiff_iff_contDiffAt.mpr fun ζ ↦ hf.fpRegular.contDiffEta (v, ζ)
    refine eta_const_of_score_zero (d := 0) (l := l) hm (Or.inr hΘ) (f := fun z ↦ f (v, z.2))
      (fun z ↦ hf.diffEta (v, z.2)) (fun j z ↦ congrFun (Measure.eq_of_ae_eq
        (hv.mono fun ζ hζ ↦ hζ j) ?_ continuous_zero) z.2) 0 η
    simp_rw [coordDerivEta_def]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.div_const _).mul hcd.continuous).add
      (((hcd.fderiv_right (m := 1) (by decide)).continuous).clm_apply continuous_const)
  exact fun v η ↦ congrFun (Measure.eq_of_ae_eq (hslice.mono fun w hw ↦ hw η)
    (hcont_vel η) (((hcont_vel 0).div_const _).mul_const _)) v

/-- Equality characterization in `integral_fpVelOp_mul_log_le` for continuous velocity-regular
densities: equality holds if and only if the shifted velocity score vanishes everywhere. -/
theorem integral_fpVelOp_mul_log_eq_iff {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) {σ : ℝ}
    (hσ : 0 < σ) (u' : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ}
    (hf : IsVelEntropyRegular f) (hcont : Continuous f) :
    ∫ z, fpVelOp u σ f z * Real.log (f z) =
        σ⁻¹ * (∫ z, ‖z.1 - u'‖ ^ 2 * f z) - (d : ℝ) * (∫ z, f z) ↔
      ∀ (i : Fin d) (z : PhaseSpace d l), (z.1 i - u' i) / σ * f z + coordDerivVel f i z = 0 := by
  refine ⟨fun heq i z ↦ ?_, fun hscore ↦ ?_⟩
  · have heq' : ∫ z, fpVelOp u' σ f z * Real.log (f z) =
        σ⁻¹ * (∫ z, ‖z.1 - u'‖ ^ 2 * f z) - (d : ℝ) * (∫ z, f z) := by
      rw [integral_fpVelOp_mul_log u' σ hf, ← integral_fpVelOp_mul_log u σ hf, heq]
    have hfac := vel_factor_of_defect_eq_zero hσ u' hf
      (fun v ↦ hcont.comp (continuous_const.prodMk continuous_id)) heq'
    have hslice : (fun v ↦ f (v, z.2)) =
        (f (u', z.2) / shiftedGaussian d u' σ u') • shiftedGaussian d u' σ :=
      funext fun v ↦ by simp [Pi.smul_apply, smul_eq_mul, hfac v z.2]
    rw [coordDerivVel_def, hslice, fderiv_const_smul_field]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      fderiv_shiftedGaussian_single hσ z.1 i]
    rw [show f z = f (u', z.2) / shiftedGaussian d u' σ u' * shiftedGaussian d u' σ z.1 by
      simpa [Prod.mk.eta] using hfac z.1 z.2]; ring
  · have hz : ∫ z, ∑ i : Fin d,
        ((z.1 i - u' i) / σ * f z + coordDerivVel f i z) ^ 2 / f z = 0 := by
      simp [fun z i ↦ hscore i z]
    have hdef := velFisherInfo_defect_eq hσ u' hf
    rw [hz, mul_zero] at hdef; rw [integral_fpVelOp_mul_log u σ hf]; linarith

/-- Equality characterization in `integral_fpEtaOp_mul_log_le` for continuous internal-regular
densities: equality holds if and only if the internal-energy score vanishes everywhere. -/
theorem integral_fpEtaOp_mul_log_eq_iff {d l : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {f : PhaseSpace d l → ℝ} (hf : IsEtaEntropyRegular f) (hcont : Continuous f) :
    ∫ z, fpEtaOp σ f z * Real.log (f z) =
        σ⁻¹ * (∫ z, ‖z.2‖ ^ 2 * f z) - (l : ℝ) * (∫ z, f z) ↔
      ∀ (j : Fin l) (z : PhaseSpace d l), z.2 j / σ * f z + coordDerivEta f j z = 0 := by
  refine ⟨fun heq j z ↦ ?_, fun hscore ↦ ?_⟩
  · rcases eq_or_ne l 0 with rfl | hl
    · exact Fin.elim0 j
    · have hfac := eta_factor_of_defect_eq_zero (m := 1) (Θ := σ) one_pos hσ hf
        (fun η ↦ hcont.comp (continuous_id.prodMk continuous_const)) (by simpa using heq)
      have hslice : (fun η ↦ f (z.1, η)) =
          (f (z.1, 0) / etaGaussian l 1 σ 0) • shiftedGaussian l 0 σ :=
        funext fun η ↦ by simp [Pi.smul_apply, smul_eq_mul, hfac z.1 η, etaGaussian_of_ne_zero hl]
      rw [coordDerivEta_def, hslice, fderiv_const_smul_field]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        fderiv_shiftedGaussian_single hσ z.2 j, PiLp.zero_apply, sub_zero]
      rw [show f z = f (z.1, 0) / etaGaussian l 1 σ 0 * shiftedGaussian l 0 σ z.2 by
        simpa [Prod.mk.eta, etaGaussian_of_ne_zero hl] using hfac z.1 z.2]; ring
  · have hz : ∫ z, ∑ j : Fin l, (z.2 j / σ * f z + coordDerivEta f j z) ^ 2 / f z = 0 := by
      simp [fun z j ↦ hscore j z]
    have hdef := etaFisherInfo_defect_eq hσ hf
    rw [hz, mul_zero] at hdef; rw [integral_fpEtaOp_mul_log σ hf]; linarith

/-- Combined Maxwellian rigidity: if both the velocity and internal-energy entropy-dissipation
bounds are saturated by `f`, then `f` equals the corresponding polyatomic Maxwellian everywhere.
-/
theorem eq_maxwellian_of_fpOp_mul_log_eq {d l : ℕ} {n m : ℝ} (hm : 0 < m)
    (u u' : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ)
    {f : PhaseSpace d l → ℝ} (hfv : IsVelEntropyRegular f) (hfη : IsEtaEntropyRegular f)
    (hn : ∫ z, f z = n)
    (hv_eq : ∫ z, fpVelOp u (Λ / m) f z * Real.log (f z) =
      (Λ / m)⁻¹ * (∫ z, ‖z.1 - u'‖ ^ 2 * f z) - (d : ℝ) * (∫ z, f z))
    (hη_eq : ∫ z, fpEtaOp (Θ / m) f z * Real.log (f z) =
      (Θ / m)⁻¹ * (∫ z, ‖z.2‖ ^ 2 * f z) - (l : ℝ) * (∫ z, f z)) :
    f = maxwellian d l n m u' Λ Θ := by
  have hv_eq' : ∫ z, fpVelOp u' (Λ / m) f z * Real.log (f z) =
      (Λ / m)⁻¹ * (∫ z, ‖z.1 - u'‖ ^ 2 * f z) - (d : ℝ) * (∫ z, f z) := by
    rw [integral_fpVelOp_mul_log u' (Λ / m) hfv, ← integral_fpVelOp_mul_log u (Λ / m) hfv, hv_eq]
  refine maxwellian_of_factors hm u' hΛ hΘ hn
    (vel_factor_of_defect_eq_zero (div_pos hΛ hm) u' hfv
      (fun v ↦ (contDiff_iff_contDiffAt.mpr fun η ↦ hfη.fpRegular.contDiffEta (v, η)).continuous)
      hv_eq') ?_
  rcases eq_or_ne l 0 with rfl | hl
  · intro v η; rw [Subsingleton.elim η 0, etaGaussian_zero_dim, div_one, mul_one]
  · exact eta_factor_of_defect_eq_zero hm (hΘ.resolve_left hl) hfη
      (fun η ↦ (contDiff_iff_contDiffAt.mpr fun v ↦ hfv.fpRegular.contDiffVel (v, η)).continuous)
      hη_eq

end DissipationAndRigidity

/-! ### 5. Polyatomic one-species temperature coupling and dissipation kernel -/

section OneSpeciesDissipation

private lemma unit_sum_eq_one {p q x y : ℝ} (hpq : p + q = 1) (h : p * x + q * y = 1)
    (hxy : x = y) : y = 1 := by
  rw [hxy, ← add_mul, hpq, one_mul] at h; exact h

private lemma coupling_cubic_poly_nonneg {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (ht : 0 < t) :
    1 ≤ (p * t + q) ^ 2 * (p / t ^ 2 + q) ∧
      ((p * t + q) ^ 2 * (p / t ^ 2 + q) = 1 ↔ t = 1) := by
  have hid : (p * t + q) ^ 2 * (p / t ^ 2 + q) - 1 =
      p ^ 2 * q * ((t - 1) ^ 2 * (t + 2) / t) +
        p * q ^ 2 * ((t - 1) ^ 2 * (2 * t + 1) / t ^ 2) := by
    have hq1 : q = 1 - p := by linarith
    subst hq1; field_simp [ht.ne']; ring
  have h1 : 0 ≤ p ^ 2 * q * ((t - 1) ^ 2 * (t + 2) / t) := by positivity
  have h2 : 0 ≤ p * q ^ 2 * ((t - 1) ^ 2 * (2 * t + 1) / t ^ 2) := by positivity
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ht1 ↦ ?_⟩⟩
  · have hzero : (p ^ 2 * q * ((t + 2) / t)) * (t - 1) ^ 2 = 0 := by
      rw [show (p ^ 2 * q * ((t + 2) / t)) * (t - 1) ^ 2 =
        p ^ 2 * q * ((t - 1) ^ 2 * (t + 2) / t) by ring]; linarith
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left (by positivity))]
  · subst ht1; rw [show (p * 1 + q) ^ 2 * (p / 1 ^ 2 + q) = (p + q) ^ 3 by ring, hpq, one_pow]

private lemma coupling_sq_aux {p q u v x y : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y)
    (huv : p * u ^ 2 + q * v ^ 2 = 1) (hxy : p * x + q * y = 1) :
    2 ≤ p * (u ^ 2 / x) + q * (v ^ 2 / y) + (p / u ^ 2 + q / v ^ 2) ∧
      (p * (u ^ 2 / x) + q * (v ^ 2 / y) + (p / u ^ 2 + q / v ^ 2) = 2 ↔
        u ^ 2 = v ^ 2 ∧ u ^ 2 = x ∧ v ^ 2 = y) := by
  let X : ℝ := p * (u ^ 2 / x) + q * (v ^ 2 / y)
  let Y : ℝ := p / u ^ 2 + q / v ^ 2; let Z : ℝ := (p * u + q * v) ^ 2
  have hCS : X - Z = (p * q / (x * y)) * (x * v - y * u) ^ 2 := by
    rw [show X = (p * x + q * y) * X by rw [hxy, one_mul]]
    dsimp only [X, Z]; field_simp [hx.ne', hy.ne']; ring
  have hCS_nn : 0 ≤ X - Z := by rw [hCS]; positivity
  have hZY_eq : Z * Y = (p * (u / v) + q) ^ 2 * (p / (u / v) ^ 2 + q) := by
    dsimp only [Z, Y]; field_simp [hu.ne', hv.ne']
  obtain ⟨hpoly_le, hpoly_iff⟩ := coupling_cubic_poly_nonneg hp hq hpq (div_pos hu hv)
  have hsqrtZY : 1 ≤ Real.sqrt (Z * Y) := by
    simpa using Real.sqrt_le_sqrt (by rwa [hZY_eq] : 1 ≤ Z * Y)
  have hAM_nn : 0 ≤ (Real.sqrt Z - Real.sqrt Y) ^ 2 := sq_nonneg _
  have hdecomp : X + Y - 2 =
      (X - Z) + (Real.sqrt Z - Real.sqrt Y) ^ 2 + 2 * (Real.sqrt (Z * Y) - 1) := by
    have h1 : (Real.sqrt Z - Real.sqrt Y) ^ 2 = Z - 2 * Real.sqrt (Z * Y) + Y := by
      rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sqrt_mul (by positivity)]; ring
    linarith only [h1]
  refine ⟨by change 2 ≤ X + Y; linarith only [hCS_nn, hAM_nn, hsqrtZY, hdecomp],
    ⟨fun heq ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩⟩
  · change X + Y = 2 at heq
    have hCS_0 : X - Z = 0 := by linarith only [heq, hCS_nn, hAM_nn, hsqrtZY, hdecomp]
    have hsqrt_eq : Real.sqrt (Z * Y) = 1 := by
      linarith only [heq, hCS_nn, hAM_nn, hsqrtZY, hdecomp]
    have hZY_1 : Z * Y = 1 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ Z * Y), hsqrt_eq, one_pow]
    have huv_eq : u = v := (div_eq_one_iff_eq hv.ne').mp (hpoly_iff.mp (by rwa [← hZY_eq]))
    have hsq_uv : u ^ 2 = v ^ 2 := by rw [huv_eq]
    have hv2_1 := unit_sum_eq_one hpq huv hsq_uv
    rw [hCS, mul_eq_zero] at hCS_0
    have hxy0 := sq_eq_zero_iff.mp
      (hCS_0.resolve_left (by positivity : (p * q / (x * y)) ≠ 0))
    have hxy_eq : x = y := by
      rw [← huv_eq] at hxy0; exact mul_right_cancel₀ hu.ne' (sub_eq_zero.mp hxy0)
    have hy_1 := unit_sum_eq_one hpq hxy hxy_eq
    exact ⟨hsq_uv, by linarith only [hsq_uv, hv2_1, hxy_eq, hy_1], by linarith only [hv2_1, hy_1]⟩
  · have hv2_1 := unit_sum_eq_one hpq huv h1
    rw [← h1, ← h2, ← h3, h1, hv2_1]; simp only [div_one, mul_one]; linarith only [hpq]

private lemma normalized_coupling_ineq {p q a b x y : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hab : p * a + q * b = 1) (hxy : p * x + q * y = 1) :
    2 ≤ p * (a / x) + q * (b / y) + (p / a + q / b) ∧
      (p * (a / x) + q * (b / y) + (p / a + q / b) = 2 ↔ a = b ∧ a = x ∧ b = y) := by
  have huv : p * Real.sqrt a ^ 2 + q * Real.sqrt b ^ 2 = 1 := by
    rwa [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  simpa [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] using coupling_sq_aux hp hq hpq
    (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb) hx hy huv hxy

private lemma polyatomic_temperature_coupling_aux {d l : ℕ} (hd : 0 < d) (hl : 0 < l)
    {Λ Θ T_t T_r T : ℝ} (hΛ : 0 < Λ) (hΘ : 0 < Θ) (hTt : 0 < T_t) (hTr : 0 < T_r)
    (hT : 0 < T) (h1 : (d : ℝ) * Λ + l * Θ = ((d + l : ℕ) : ℝ) * T)
    (h2 : (d : ℝ) * T_t + l * T_r = ((d + l : ℕ) : ℝ) * T) :
    ((d : ℝ) * (1 - Λ / T_t) + l * (1 - Θ / T_r) + (d : ℝ) * (1 - T / Λ) +
        l * (1 - T / Θ) ≤ 0) ∧
      ((d : ℝ) * (1 - Λ / T_t) + l * (1 - Θ / T_r) + (d : ℝ) * (1 - T / Λ) +
          l * (1 - T / Θ) = 0 ↔ Λ = Θ ∧ Λ = T_t ∧ Θ = T_r) := by
  let S : ℝ := ((d + l : ℕ) : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hdl_pos : 0 < S := by positivity
  have hS_eq : S = (d : ℝ) + l := by simp [S, Nat.cast_add]
  let p : ℝ := (d : ℝ) / S; let q : ℝ := (l : ℝ) / S
  have hpq : p + q = 1 := by dsimp only [p, q]; rw [← add_div, ← hS_eq, div_self hdl_pos.ne']
  have hab : p * (Λ / T) + q * (Θ / T) = 1 := by
    dsimp only [p, q]
    rw [show d / S * (Λ / T) + l / S * (Θ / T) = (d * Λ + l * Θ) / (S * T) by ring, h1,
      div_self (mul_pos hdl_pos hT).ne']
  have hxy : p * (T_t / T) + q * (T_r / T) = 1 := by
    dsimp only [p, q]
    rw [show d / S * (T_t / T) + l / S * (T_r / T) = (d * T_t + l * T_r) / (S * T) by ring, h2,
      div_self (mul_pos hdl_pos hT).ne']
  obtain ⟨hineq, hiff⟩ := normalized_coupling_ineq (div_pos hd_pos hdl_pos)
    (div_pos hl_pos hdl_pos) hpq (div_pos hΛ hT) (div_pos hΘ hT) (div_pos hTt hT)
    (div_pos hTr hT) hab hxy
  rw [show (d : ℝ) * (1 - Λ / T_t) + l * (1 - Θ / T_r) + (d : ℝ) * (1 - T / Λ) +
      l * (1 - T / Θ) = S * (2 - (p * ((Λ / T) / (T_t / T)) + q * ((Θ / T) / (T_r / T)) +
      (p / (Λ / T) + q / (Θ / T)))) by
    dsimp only [p, q]; rw [hS_eq]
    field_simp [hdl_pos.ne', hT.ne', hΛ.ne', hΘ.ne', hTt.ne', hTr.ne']; ring]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos hdl_pos.le (by linarith only [hineq]), ?_⟩
  rw [mul_eq_zero, or_iff_right hdl_pos.ne', sub_eq_zero, eq_comm (a := (2 : ℝ)), hiff]
  exact ⟨fun ⟨a1, a2, a3⟩ ↦ ⟨(div_left_inj₀ hT.ne').mp a1, (div_left_inj₀ hT.ne').mp a2,
      (div_left_inj₀ hT.ne').mp a3⟩,
    fun ⟨a1, a2, a3⟩ ↦ ⟨congrArg (· / T) a1, congrArg (· / T) a2, congrArg (· / T) a3⟩⟩

/-- Polyatomic temperature coupling inequality: for `d, l > 0` and positive temperatures
`Λ, Θ, T_t, T_r, T` satisfying `(d + l) T = d Λ + l Θ = d T_t + l T_r`,
`d (1 - Λ / T_t) + l (1 - Θ / T_r) + d (1 - T / Λ) + l (1 - T / Θ) ≤ 0`. -/
theorem polyatomic_temperature_coupling_le_zero {d l : ℕ} (hd : 0 < d) (hl : 0 < l)
    {Λ Θ T_t T_r T : ℝ} (hΛ : 0 < Λ) (hΘ : 0 < Θ) (hTt : 0 < T_t) (hTr : 0 < T_r)
    (hT : 0 < T) (h1 : (d : ℝ) * Λ + l * Θ = ((d + l : ℕ) : ℝ) * T)
    (h2 : (d : ℝ) * T_t + l * T_r = ((d + l : ℕ) : ℝ) * T) :
    (d : ℝ) * (1 - Λ / T_t) + l * (1 - Θ / T_r) + (d : ℝ) * (1 - T / Λ) + l * (1 - T / Θ) ≤ 0 :=
  (polyatomic_temperature_coupling_aux hd hl hΛ hΘ hTt hTr hT h1 h2).1

/-- Exact equality characterization in `polyatomic_temperature_coupling_le_zero`:
equality holds if and only if `Λ = Θ`, `Λ = T_t`, and `Θ = T_r`. -/
theorem polyatomic_temperature_coupling_eq_zero_iff {d l : ℕ} (hd : 0 < d) (hl : 0 < l)
    {Λ Θ T_t T_r T : ℝ} (hΛ : 0 < Λ) (hΘ : 0 < Θ) (hTt : 0 < T_t) (hTr : 0 < T_r)
    (hT : 0 < T) (h1 : (d : ℝ) * Λ + l * Θ = ((d + l : ℕ) : ℝ) * T)
    (h2 : (d : ℝ) * T_t + l * T_r = ((d + l : ℕ) : ℝ) * T) :
    (d : ℝ) * (1 - Λ / T_t) + l * (1 - Θ / T_r) + (d : ℝ) * (1 - T / Λ) + l * (1 - T / Θ) = 0 ↔
      Λ = Θ ∧ Λ = T_t ∧ Θ = T_r :=
  (polyatomic_temperature_coupling_aux hd hl hΛ hΘ hTt hTr hT h1 h2).2

private lemma fisher_lb_of_cramerRao {k n m T I : ℝ} (hk : 0 < k) (hn : 0 < n) (hm : 0 < m)
    (hT : 0 < T) (hcr : k ^ 2 * n ^ 2 ≤ (k * n * T / m) * I) : k * n * m / T ≤ I := by
  rw [div_le_iff₀ hT]
  have h1 : k ^ 2 * n ^ 2 * m ≤ k * n * (I * T) :=
    (mul_le_mul_of_nonneg_right hcr hm.le).trans_eq (by field_simp [hm.ne'])
  exact le_of_mul_le_mul_left (by linarith) (mul_pos hk hn)

private lemma vel_dissipation_le_coupling {d l : ℕ} (hd : 0 < d) {n m : ℝ} (hn : 0 < n)
    (hm : 0 < m) (u : EuclideanSpace ℝ (Fin d)) {Λ T_t : ℝ} (hΛ : 0 < Λ) (hTt : 0 < T_t)
    {f : PhaseSpace d l → ℝ} (hfv : IsVelEntropyRegular f) (hn_eq : ∫ z, f z = n)
    (hTt_eq : ∫ z, m * ‖z.1 - u‖ ^ 2 * f z = (d : ℝ) * n * T_t) :
    ∫ z, fpVelOp u (Λ / m) f z * Real.log (f z) ≤ (d : ℝ) * n * (1 - Λ / T_t) := by
  have hcr := cramerRao_vel u hfv
  rw [hn_eq, integral_norm_sq_div_mass hm (φ := fun z : PhaseSpace d l ↦ z.1 - u) hTt_eq] at hcr
  have hmul := mul_le_mul_of_nonneg_left
    (fisher_lb_of_cramerRao (Nat.cast_pos.mpr hd) hn hm hTt hcr) (div_pos hΛ hm).le
  rw [show (Λ / m) * ((d : ℝ) * n * m / T_t) = (d : ℝ) * n * (Λ / T_t) by
    field_simp [hm.ne', hTt.ne']] at hmul
  rw [integral_fpVelOp_mul_log u (Λ / m) hfv, hn_eq]; linarith

private lemma eta_dissipation_le_coupling {d l : ℕ} (hl : 0 < l) {n m : ℝ} (hn : 0 < n)
    (hm : 0 < m) {Θ T_r : ℝ} (hΘ : 0 < Θ) (hTr : 0 < T_r)
    {f : PhaseSpace d l → ℝ} (hfη : IsEtaEntropyRegular f) (hn_eq : ∫ z, f z = n)
    (hTr_eq : ∫ z, m * ‖z.2‖ ^ 2 * f z = (l : ℝ) * n * T_r) :
    ∫ z, fpEtaOp (Θ / m) f z * Real.log (f z) ≤ (l : ℝ) * n * (1 - Θ / T_r) := by
  have hcr := cramerRao_eta hfη
  rw [hn_eq, integral_norm_sq_div_mass hm (φ := fun z : PhaseSpace d l ↦ z.2) hTr_eq] at hcr
  have hmul := mul_le_mul_of_nonneg_left
    (fisher_lb_of_cramerRao (Nat.cast_pos.mpr hl) hn hm hTr hcr) (div_pos hΘ hm).le
  rw [show (Θ / m) * ((l : ℝ) * n * m / T_r) = (l : ℝ) * n * (Θ / T_r) by
    field_simp [hm.ne', hTr.ne']] at hmul
  rw [integral_fpEtaOp_mul_log (Θ / m) hfη, hn_eq]; linarith

private lemma polyatomic_one_species_dissipation_aux {d l : ℕ} (hd : 0 < d)
    {n m : ℝ} (hn : 0 < n) (hm : 0 < m) (u : EuclideanSpace ℝ (Fin d))
    {Λ Θ T_t T_r T : ℝ} (hΛ : 0 < Λ) (hTt : 0 < T_t) (hΘr : l = 0 ∨ 0 < Θ ∧ 0 < T_r)
    (hbal : (d : ℝ) * Λ + l * Θ = (d : ℝ) * T_t + l * T_r)
    (hT : T = ((d : ℝ) * Λ + l * Θ) / ((d + l : ℕ) : ℝ))
    {f : PhaseSpace d l → ℝ} (hfv : IsVelEntropyRegular f) (hfη : IsEtaEntropyRegular f)
    (hn_eq : ∫ z, f z = n) (hTt_eq : ∫ z, m * ‖z.1 - u‖ ^ 2 * f z = (d : ℝ) * n * T_t)
    (hTr_eq : ∫ z, m * ‖z.2‖ ^ 2 * f z = (l : ℝ) * n * T_r) :
    let M := maxwellian d l n m u Λ Θ
    let D := (∫ z, fpVelOp u (Λ / m) f z * Real.log (f z)) +
      (∫ z, fpEtaOp (Θ / m) f z * Real.log (f z)) +
      (∫ z, fpVelOp u (T / m) M z * Real.log (M z)) +
      (∫ z, fpEtaOp (T / m) M z * Real.log (M z))
    D ≤ 0 ∧ (D = 0 ↔ f = M ∧ (l = 0 ∨ Λ = Θ ∧ Λ = T_t ∧ Θ = T_r)) := by
  intro M D
  have hΘ : l = 0 ∨ 0 < Θ := hΘr.imp_right And.left
  have hM_vel : ∫ z, fpVelOp u (T / m) M z * Real.log (M z) = (d : ℝ) * n * (1 - T / Λ) := by
    rw [integral_fpVelOp_mul_log u (T / m) (isVelEntropyRegular_maxwellian hn hm u hΛ hΘ),
      integral_maxwellian n hm u hΛ hΘ, velFisherInfo_maxwellian hn hm u hΛ hΘ]
    field_simp [hm.ne', hΛ.ne']
  have h1 := vel_dissipation_le_coupling hd hn hm u hΛ hTt hfv hn_eq hTt_eq
  have hv0 : ∫ z, fpVelOp u (Λ / m) M z * Real.log (M z) = 0 := by
    simp [M, fpVelOp_maxwellian_eq_zero n hm u hΛ Θ]
  rcases eq_or_ne l 0 with rfl | hl
  · have hTt_eq_Λ : T_t = Λ := by
      simp only [Nat.cast_zero, zero_mul, add_zero] at hbal
      exact (mul_left_cancel₀ (Nat.cast_pos.mpr hd).ne' hbal).symm
    have hT_eq_Λ : T = Λ := by
      simp only [Nat.cast_zero, zero_mul, add_zero] at hT
      rw [hT, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hd).ne']
    rw [show D = ∫ z, fpVelOp u (Λ / m) f z * Real.log (f z) by
      dsimp only [D]; rw [hM_vel, hT_eq_Λ, div_self hΛ.ne', sub_self, mul_zero]
      simp only [fpEtaOp_zero_dim, zero_mul, integral_zero, add_zero]]
    rw [hTt_eq_Λ, div_self hΛ.ne', sub_self, mul_zero] at h1
    refine ⟨h1, ⟨fun heq ↦ ?_, fun ⟨hf_eq, _⟩ ↦ by rw [hf_eq, hv0]⟩⟩
    have hnorm_v := integral_norm_sq_div_mass hm (φ := fun z : PhaseSpace d 0 ↦ z.1 - u) hTt_eq
    rw [hTt_eq_Λ] at hnorm_v
    refine ⟨eq_maxwellian_of_fpOp_mul_log_eq hm u u hΛ hΘ hfv hfη hn_eq ?_ ?_, Or.inl rfl⟩
    · rw [heq, hnorm_v, hn_eq]; field_simp [hm.ne', hΛ.ne']; ring
    · simp [show (fun z : PhaseSpace d 0 ↦ ‖z.2‖ ^ 2 * f z) = fun _ ↦ 0 from
        funext fun z ↦ by rw [Subsingleton.elim z.2 0, norm_zero]; ring]
  · have hl_pos := Nat.pos_of_ne_zero hl; obtain ⟨hΘpos, hTrpos⟩ := hΘr.resolve_left hl
    have hT_pos : 0 < T := by rw [hT]; positivity
    have h1_T : (d : ℝ) * Λ + l * Θ = ((d + l : ℕ) : ℝ) * T := by
      rw [hT, mul_div_cancel₀ _ (by positivity : ((d + l : ℕ) : ℝ) ≠ 0)]
    have h2_T : (d : ℝ) * T_t + l * T_r = ((d + l : ℕ) : ℝ) * T := by linarith
    have h2 := eta_dissipation_le_coupling hl_pos hn hm hΘpos hTrpos hfη hn_eq hTr_eq
    have hM_eta : ∫ z, fpEtaOp (T / m) M z * Real.log (M z) = (l : ℝ) * n * (1 - T / Θ) := by
      rw [integral_fpEtaOp_mul_log (T / m) (isEtaEntropyRegular_maxwellian hn hm u hΛ hΘ),
        integral_maxwellian n hm u hΛ hΘ, etaFisherInfo_maxwellian hn hm u hΛ hΘ]
      field_simp [hm.ne', hΘpos.ne']
    have hncoup := mul_nonpos_of_nonneg_of_nonpos hn.le (polyatomic_temperature_coupling_le_zero
      hd hl_pos hΛ hΘpos hTt hTrpos hT_pos h1_T h2_T)
    have hD_rhs : D = (∫ z, fpVelOp u (Λ / m) f z * Real.log (f z)) +
        (∫ z, fpEtaOp (Θ / m) f z * Real.log (f z)) +
        (d : ℝ) * n * (1 - T / Λ) + (l : ℝ) * n * (1 - T / Θ) := by
      dsimp only [D]; rw [hM_vel, hM_eta]
    refine ⟨by rw [hD_rhs]; linarith, ⟨fun heq ↦ ?_, fun ⟨hf_eq, hc⟩ ↦ ?_⟩⟩
    · rw [hD_rhs] at heq
      have h1_eq : ∫ z, fpVelOp u (Λ / m) f z * Real.log (f z) =
          (d : ℝ) * n * (1 - Λ / T_t) := by linarith
      have h2_eq : ∫ z, fpEtaOp (Θ / m) f z * Real.log (f z) =
          (l : ℝ) * n * (1 - Θ / T_r) := by linarith
      obtain ⟨hΛΘ, hΛTt, hΘTr⟩ := (polyatomic_temperature_coupling_eq_zero_iff hd hl_pos hΛ hΘpos
        hTt hTrpos hT_pos h1_T h2_T).mp ((mul_eq_zero.mp (by
          linarith : n * ((d : ℝ) * (1 - Λ / T_t) + l * (1 - Θ / T_r) +
            (d : ℝ) * (1 - T / Λ) + l * (1 - T / Θ)) = 0)).resolve_left hn.ne')
      have hnorm_v := integral_norm_sq_div_mass hm (φ := fun z : PhaseSpace d l ↦ z.1 - u) hTt_eq
      have hnorm_η := integral_norm_sq_div_mass hm (φ := fun z : PhaseSpace d l ↦ z.2) hTr_eq
      refine ⟨eq_maxwellian_of_fpOp_mul_log_eq hm u u hΛ hΘ hfv hfη hn_eq ?_ ?_,
        Or.inr ⟨hΛΘ, hΛTt, hΘTr⟩⟩
      · rw [h1_eq, hnorm_v, hn_eq, ← hΛTt]; field_simp [hm.ne', hΛ.ne']
      · rw [h2_eq, hnorm_η, hn_eq, ← hΘTr]; field_simp [hm.ne', hΘpos.ne']
    · have hΛΘ := (hc.resolve_left hl).1
      have hT_eq_Λ : T = Λ := by
        rw [hT, ← hΛΘ, Nat.cast_add, show (d : ℝ) * Λ + l * Λ = ((d : ℝ) + l) * Λ by ring,
          mul_div_cancel_left₀ _ (by positivity)]
      have hη0 : ∫ z, fpEtaOp (Θ / m) M z * Real.log (M z) = 0 := by
        simp [M, fpEtaOp_maxwellian_eq_zero n hm u Λ hΘ]
      dsimp only [D]; rw [hf_eq]
      change (∫ z, fpVelOp u (Λ / m) M z * Real.log (M z)) +
        (∫ z, fpEtaOp (Θ / m) M z * Real.log (M z)) +
        (∫ z, fpVelOp u (T / m) M z * Real.log (M z)) +
        (∫ z, fpEtaOp (T / m) M z * Real.log (M z)) = 0
      rw [hT_eq_Λ, hv0, hΛΘ, hη0]; ring

/-- Unconditional one-species polyatomic Fokker–Planck entropy dissipation inequality on
`PhaseSpace d l` (`0 < d`, general `l : ℕ`, including the monoatomic boundary `l = 0`). -/
theorem polyatomic_one_species_dissipation_le_zero {d l : ℕ} (hd : 0 < d) {n m : ℝ} (hn : 0 < n)
    (hm : 0 < m) (u : EuclideanSpace ℝ (Fin d)) {Λ Θ T_t T_r T : ℝ} (hΛ : 0 < Λ) (hTt : 0 < T_t)
    (hΘr : l = 0 ∨ 0 < Θ ∧ 0 < T_r) (hbal : (d : ℝ) * Λ + l * Θ = (d : ℝ) * T_t + l * T_r)
    (hT : T = ((d : ℝ) * Λ + l * Θ) / ((d + l : ℕ) : ℝ)) {f : PhaseSpace d l → ℝ}
    (hfv : IsVelEntropyRegular f) (hfη : IsEtaEntropyRegular f) (hn_eq : ∫ z, f z = n)
    (hTt_eq : ∫ z, m * ‖z.1 - u‖ ^ 2 * f z = (d : ℝ) * n * T_t)
    (hTr_eq : ∫ z, m * ‖z.2‖ ^ 2 * f z = (l : ℝ) * n * T_r) :
    (∫ z, fpVelOp u (Λ / m) f z * Real.log (f z)) +
      (∫ z, fpEtaOp (Θ / m) f z * Real.log (f z)) +
      (∫ z, fpVelOp u (T / m) (maxwellian d l n m u Λ Θ) z *
        Real.log (maxwellian d l n m u Λ Θ z)) +
      (∫ z, fpEtaOp (T / m) (maxwellian d l n m u Λ Θ) z *
        Real.log (maxwellian d l n m u Λ Θ z)) ≤ 0 :=
  (polyatomic_one_species_dissipation_aux hd hn hm u hΛ hTt hΘr hbal hT hfv hfη
    hn_eq hTt_eq hTr_eq).1

/-- Exact equilibrium characterization for `polyatomic_one_species_dissipation_le_zero`:
the total dissipation vanishes if and only if `f = maxwellian d l n m u Λ Θ` and (when `l ≠ 0`)
`Λ = Θ = T_t = T_r`. -/
theorem polyatomic_one_species_dissipation_eq_iff {d l : ℕ} (hd : 0 < d) {n m : ℝ} (hn : 0 < n)
    (hm : 0 < m) (u : EuclideanSpace ℝ (Fin d)) {Λ Θ T_t T_r T : ℝ} (hΛ : 0 < Λ) (hTt : 0 < T_t)
    (hΘr : l = 0 ∨ 0 < Θ ∧ 0 < T_r) (hbal : (d : ℝ) * Λ + l * Θ = (d : ℝ) * T_t + l * T_r)
    (hT : T = ((d : ℝ) * Λ + l * Θ) / ((d + l : ℕ) : ℝ)) {f : PhaseSpace d l → ℝ}
    (hfv : IsVelEntropyRegular f) (hfη : IsEtaEntropyRegular f) (hn_eq : ∫ z, f z = n)
    (hTt_eq : ∫ z, m * ‖z.1 - u‖ ^ 2 * f z = (d : ℝ) * n * T_t)
    (hTr_eq : ∫ z, m * ‖z.2‖ ^ 2 * f z = (l : ℝ) * n * T_r) :
    (∫ z, fpVelOp u (Λ / m) f z * Real.log (f z)) +
        (∫ z, fpEtaOp (Θ / m) f z * Real.log (f z)) +
        (∫ z, fpVelOp u (T / m) (maxwellian d l n m u Λ Θ) z *
          Real.log (maxwellian d l n m u Λ Θ z)) +
        (∫ z, fpEtaOp (T / m) (maxwellian d l n m u Λ Θ) z *
          Real.log (maxwellian d l n m u Λ Θ z)) = 0 ↔
      f = maxwellian d l n m u Λ Θ ∧ (l = 0 ∨ Λ = Θ ∧ Λ = T_t ∧ Θ = T_r) :=
  (polyatomic_one_species_dissipation_aux hd hn hm u hΛ hTt hΘr hbal hT hfv hfη
    hn_eq hTt_eq hTr_eq).2
end OneSpeciesDissipation
end KineticTheory
