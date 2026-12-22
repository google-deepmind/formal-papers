module

public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Intertwining

/-!
# Riesz–Dunford Holomorphic Functional Calculus for Bounded Operators

For a bounded linear operator `T : E →L[ℂ] E` on a complex Banach space `E`, this module develops
the single-variable Riesz–Dunford holomorphic functional calculus `ContinuousLinearMap.holoCalc`
via Dunford–Riesz contour integration of `T.toLinearMap.toPMap ⊤` (`LinearPMap.rieszIntegral`).

## Main declarations

* `ContinuousLinearMap.exists_isSpectralCycle_spectrum`, `ContinuousLinearMap.holoCalc`,
  `ContinuousLinearMap.holoCalc_def`, `ContinuousLinearMap.holoCalc_eq_rieszIntegral`,
  `ContinuousLinearMap.holoCalc_congr`, `ContinuousLinearMap.holoCalc_domain_indep`: spectral
  cycles, definition, cycle independence, and open-domain independence.
* `ContinuousLinearMap.holoCalc_one`, `ContinuousLinearMap.holoCalc_const`,
  `ContinuousLinearMap.holoCalc_id`, `ContinuousLinearMap.holoCalc_add`,
  `ContinuousLinearMap.holoCalc_sub`, `ContinuousLinearMap.holoCalc_smul`,
  `ContinuousLinearMap.holoCalc_mul`, `ContinuousLinearMap.holoCalc_fun_pow`,
  `ContinuousLinearMap.holoCalc_pow`, `ContinuousLinearMap.holoCalc_polynomial`: unital algebra
  homomorphism laws.
* `ContinuousLinearMap.holoCalc_sub_inv`, `ContinuousLinearMap.holoCalc_inv`,
  `ContinuousLinearMap.holoCalc_const_div`, `ContinuousLinearMap.holoCalc_comm`,
  `ContinuousLinearMap.holoCalc_conj`, `ContinuousLinearMap.holoCalc_apply_eigenvector`,
  `ContinuousLinearMap.holoCalc_restrict`, `ContinuousLinearMap.norm_holoCalc_restrict_le`:
  resolvent, commutation, similarity, eigenvector, and invariant-subspace formulas.
* `ContinuousLinearMap.norm_holoCalc_le_of_isSpectralCycle`,
  `ContinuousLinearMap.tendsto_holoCalc_of_tendstoUniformlyOn`,
  `ContinuousLinearMap.continuousAt_holoCalc`, `ContinuousLinearMap.tendsto_holoCalc_smul_right`,
  `ContinuousLinearMap.holoCalc_hasSum_pow`, `ContinuousLinearMap.spectrum_holoCalc`,
  `ContinuousLinearMap.holoCalc_comp`: continuity, power series, spectral mapping, and composition.
* `ContinuousLinearMap.holoCalc_diagTwoOp`, `ContinuousLinearMap.spectrum_holoCalc_diagTwoOp`,
  `ContinuousLinearMap.holoCalc_jordanTwoOp`, `ContinuousLinearMap.holoCalc_jordanTwoOp_id_ne_zero`:
  concrete witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* Jim Agler, Zinaida A. Lykova, N. J. Young, *On the Operators with Numerical Range in an
  Ellipse*, arXiv:2311.00680 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Topology TauCeti.Contour
open scoped Interval Real Polynomial

namespace ContinuousLinearMap

/-! ## Spectral cycles, definition, and domain independence -/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem isSpectralCycle_spectrum_of_isIn {T : E →L[ℂ] E} {U : Set ℂ} {C : Cycle}
    (hC : C.IsIn (U \ spectrum ℂ T)) (hw : ∀ z ∈ spectrum ℂ T, Cycle.windingNumber z C = 1) :
    (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T) C where
  isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦ by
    rw [T.mem_continuousResolventSet_toPMap_top_iff, _root_.spectrum.mem_resolventSet_iff,
      ← _root_.spectrum.notMem_iff]; exact (Cycle.isIn_iff.mp hC hz).2
  subset_spectrum := by rw [T.spectrum_toPMap_top]
  isCompact := _root_.spectrum.isCompact ℂ T
  isClosed_sdiff := by rw [T.spectrum_toPMap_top, Set.sdiff_self]; exact isClosed_empty
  windingNumber_eq_one := hw
  windingNumber_eq_zero s hs := by rw [T.spectrum_toPMap_top, Set.sdiff_self] at hs; exact hs.elim

/-- Every bounded linear operator `T` on a complex Banach space admits a spectral cycle around
`spectrum ℂ T` inside any open neighborhood `U ⊇ spectrum ℂ T` that is null-homologous in `U`. -/
theorem exists_isSpectralCycle_spectrum {T : E →L[ℂ] E} {U : Set ℂ}
    (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) :
    ∃ C : Cycle, (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T) C ∧
      C.IsIn U ∧ C.IsNullHomologous U := by
  obtain ⟨C, hCin, hnull, hw⟩ :=
    (_root_.spectrum.isCompact ℂ T).exists_cycle_windingNumber_eq_one hU hTU
  exact ⟨C, isSpectralCycle_spectrum_of_isIn hCin hw,
    Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hCin).trans sdiff_subset), hnull⟩

private theorem isSpectralCycle_circleCycle_spectrum {T : E →L[ℂ] E} {R : ℝ} (hR : ‖T‖ < R) :
    (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T) (circleCycle 0 R) := by
  have hnorm : ∀ z ∈ spectrum ℂ T, ‖z‖ ≤ ‖T‖ := fun _ hz ↦
    _root_.spectrum.norm_le_norm_of_mem hz
  refine isSpectralCycle_spectrum_of_isIn (U := univ) ?_ fun z hz ↦
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
      (by simpa [dist_zero_right] using (hnorm z hz).trans_lt hR)
  rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos ((norm_nonneg T).trans_lt hR)]
  exact fun z hz ↦ ⟨mem_univ z, fun hs ↦ by
    have := hnorm z hs; rw [mem_sphere, dist_zero_right] at hz; linarith⟩

/-- The **Riesz–Dunford holomorphic functional calculus** `φ(T)` of `T : E →L[ℂ] E` on a complex
Banach space, defined for `φ` holomorphic on an open neighborhood `U ⊇ spectrum ℂ T` via contour
integration `(2πi)⁻¹ ∮_C φ(s) (s I - T)⁻¹ ds` (and `0` otherwise). -/
def holoCalc (U : Set ℂ) (φ : ℂ → ℂ) (T : E →L[ℂ] E) : E →L[ℂ] E :=
  @dite _ (IsOpen U ∧ spectrum ℂ T ⊆ U) (Classical.propDecidable _)
    (fun h ↦ (T.toLinearMap.toPMap ⊤).rieszIntegral φ
      (exists_isSpectralCycle_spectrum h.1 h.2).choose) (fun _ ↦ 0)

/-- Unfolding lemma for `ContinuousLinearMap.holoCalc`. -/
theorem holoCalc_def (U : Set ℂ) (φ : ℂ → ℂ) (T : E →L[ℂ] E) :
    holoCalc U φ T = @dite _ (IsOpen U ∧ spectrum ℂ T ⊆ U) (Classical.propDecidable _)
      (fun h ↦ (T.toLinearMap.toPMap ⊤).rieszIntegral φ
        (exists_isSpectralCycle_spectrum h.1 h.2).choose) (fun _ ↦ 0) := by rw [holoCalc]

private theorem holoCalc_eq_choose {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E}
    (h : IsOpen U ∧ spectrum ℂ T ⊆ U) :
    holoCalc U φ T = (T.toLinearMap.toPMap ⊤).rieszIntegral φ
      (exists_isSpectralCycle_spectrum h.1 h.2).choose := by rw [holoCalc, dite_eq_left h]

/-- **Cycle independence:** `holoCalc U φ T` equals `(T.toLinearMap.toPMap ⊤).rieszIntegral φ C`
for any spectral cycle `C` isolating `spectrum ℂ T` inside `U` that is null-homologous in `U`. -/
theorem holoCalc_eq_rieszIntegral {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E} {C : Cycle}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T) C)
    (hCU : C.IsIn U) (hnull : C.IsNullHomologous U) :
    holoCalc U φ T = (T.toLinearMap.toPMap ⊤).rieszIntegral φ C := by
  have hTU : spectrum ℂ T ⊆ U := fun s hs ↦ by
    by_contra hsU; exact one_ne_zero
      (hC.windingNumber_eq_one s hs ▸ Cycle.isNullHomologous_iff.mp hnull s hsU)
  rw [holoCalc_eq_choose ⟨hU, hTU⟩]
  obtain ⟨hC₀, hC₀U, hnull₀⟩ := (exists_isSpectralCycle_spectrum hU hTU).choose_spec
  exact LinearPMap.rieszIntegral_eq_of_isSpectralCycle hU hφ hC₀ hC hC₀U hCU hnull₀ hnull

/-- `holoCalc U φ T` depends only on the values of `φ` on `U`. -/
theorem holoCalc_congr {U : Set ℂ} {φ ψ : ℂ → ℂ} {T : E →L[ℂ] E}
    (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) (h : Set.EqOn φ ψ U) :
    holoCalc U φ T = holoCalc U ψ T := by
  rw [holoCalc_eq_choose ⟨hU, hTU⟩, holoCalc_eq_choose ⟨hU, hTU⟩]
  exact LinearPMap.rieszIntegral_congr
    (h.mono (Cycle.isIn_iff.mp (exists_isSpectralCycle_spectrum hU hTU).choose_spec.2.1))

/-- **Open-domain independence:** if `φ` is holomorphic on two open neighborhoods `U₁, U₂` of
`spectrum ℂ T`, then `holoCalc U₁ φ T = holoCalc U₂ φ T`. -/
theorem holoCalc_domain_indep {U₁ U₂ : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hTU₁ : spectrum ℂ T ⊆ U₁) (hTU₂ : spectrum ℂ T ⊆ U₂)
    (hφ₁ : DifferentiableOn ℂ φ U₁) (hφ₂ : DifferentiableOn ℂ φ U₂) :
    holoCalc U₁ φ T = holoCalc U₂ φ T := by
  obtain ⟨C, hC, hCU, hnull⟩ :=
    exists_isSpectralCycle_spectrum (hU₁.inter hU₂) (subset_inter hTU₁ hTU₂)
  rw [holoCalc_eq_rieszIntegral hU₁ hφ₁ hC
      (Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hCU).trans inter_subset_left))
      (hnull.mono inter_subset_left),
    holoCalc_eq_rieszIntegral hU₂ hφ₂ hC
      (Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hCU).trans inter_subset_right))
      (hnull.mono inter_subset_right)]

end Definition

/-! ## Unital algebra homomorphism laws and operator identities -/

section AlgebraHomomorphism

private theorem inverse_eq_of_mul_eq_one {A : Type*} [MonoidWithZero A] {a b : A}
    (ha : IsUnit a) (h : a * b = 1) : Ring.inverse a = b := by
  rw [← mul_one (Ring.inverse a), ← h, ← mul_assoc, Ring.inverse_mul_cancel a ha, one_mul]

private theorem norm_inv_two_pi_I_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • A‖ = (2 * Real.pi)⁻¹ * ‖A‖ := by
  rw [norm_smul, norm_inv, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

private theorem smul_resolvent_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {s : ℂ} (hsR : s ∈ _root_.resolventSet ℂ T) :
    s • _root_.resolvent T s = 1 + T * _root_.resolvent T s := by
  have hsU : IsUnit (s • (1 : E →L[ℂ] E) - T) := by
    simpa [Algebra.algebraMap_eq_smul_one] using _root_.spectrum.mem_resolventSet_iff.mp hsR
  have h1 : (s • (1 : E →L[ℂ] E) - T) * _root_.resolvent T s = 1 := by
    rw [_root_.resolvent, Algebra.algebraMap_eq_smul_one]; exact Ring.mul_inverse_cancel _ hsU
  rwa [sub_mul, smul_mul_assoc, one_mul, sub_eq_iff_eq_add] at h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem integrand_continuousOn_trace {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E} {C : Cycle}
    (hφ : DifferentiableOn ℂ φ U) (hCU : C.IsIn U)
    (hCR : C.IsIn (T.toLinearMap.toPMap ⊤).continuousResolventSet) :
    ContinuousOn (fun s ↦ φ s • (T.toLinearMap.toPMap ⊤).resolvent s) C.trace :=
  (hφ.continuousOn.mono (Cycle.isIn_iff.mp hCU)).smul
    ((T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono (Cycle.isIn_iff.mp hCR))

private theorem norm_resolvent_le_of_norm_gt {T : E →L[ℂ] E} {s : ℂ} (hT : ‖T‖ < ‖s‖) :
    ‖_root_.resolvent T s‖ ≤ (‖s‖ - ‖T‖)⁻¹ := by
  have hsR : s ∈ _root_.resolventSet ℂ T := _root_.mem_resolventSet_of_norm_lt hT
  have h1 : ‖s‖ * ‖_root_.resolvent T s‖ ≤ 1 + ‖T‖ * ‖_root_.resolvent T s‖ := by
    rw [← norm_smul, smul_resolvent_eq hsR]
    exact (norm_add_le _ _).trans (add_le_add norm_id_le (norm_mul_le _ _))
  rw [inv_eq_one_div, le_div_iff₀ (sub_pos.mpr hT)]; linarith

/-- `holoCalc` maps the constant function `1` to the identity operator `1`. -/
theorem holoCalc_one {U : Set ℂ} {T : E →L[ℂ] E} (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) :
    holoCalc U (fun _ ↦ 1) T = 1 := by
  rw [holoCalc_domain_indep hU isOpen_univ hTU (subset_univ _)
    (differentiableOn_const 1) (differentiableOn_const 1), ← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ‖T‖ + 1 + ‖T‖ / ε := ⟨_, rfl⟩
  have hTR : ‖T‖ < R := by
    have : 0 ≤ ‖T‖ / ε := div_nonneg (norm_nonneg T) hε.le; rw [hRdef]; linarith
  have hR0 : 0 < R := (norm_nonneg T).trans_lt hTR
  have htr : ∀ s ∈ sphere (0 : ℂ) R, s ∈ _root_.resolventSet ℂ T ∧ s ≠ 0 := fun s hs ↦ by
    have hns : ‖s‖ = R := by simpa [mem_sphere, dist_zero_right] using hs
    exact ⟨_root_.mem_resolventSet_of_norm_lt (hns ▸ hTR),
      norm_ne_zero_iff.mp (hns ▸ hR0.ne')⟩
  have hRcont : ContinuousOn (fun s ↦ _root_.resolvent T s) (sphere (0 : ℂ) R) :=
    ((T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono fun s hs ↦
      (T.mem_continuousResolventSet_toPMap_top_iff s).mpr (htr s hs).1).congr
      fun s hs ↦ (T.resolvent_toPMap_top (htr s hs).1).symm
  rw [holoCalc_eq_rieszIntegral isOpen_univ (differentiableOn_const 1)
      (isSpectralCycle_circleCycle_spectrum hTR) (Cycle.isIn_iff.mpr (subset_univ _))
      (Cycle.isNullHomologous_univ _), LinearPMap.rieszIntegral_def, Cycle.integral_circleCycle]
  have hcongr : (∮ s in C(0, R), (1 : ℂ) • (T.toLinearMap.toPMap ⊤).resolvent s) =
      ∮ s in C(0, R), (s⁻¹ • (1 : E →L[ℂ] E) + s⁻¹ • (T * _root_.resolvent T s)) :=
    circleIntegral.integral_congr hR0.le fun s hs ↦ by
      obtain ⟨hsR, hs0⟩ := htr s hs; rw [one_smul, T.resolvent_toPMap_top hsR]
      simpa [smul_smul, inv_mul_cancel₀ hs0, smul_add] using
        congrArg (s⁻¹ • ·) (smul_resolvent_eq hsR)
  have hsinv : ContinuousOn (fun s : ℂ ↦ s⁻¹) (sphere (0 : ℂ) R) :=
    continuousOn_id.inv₀ fun s hs ↦ (htr s hs).2
  have hc1 : CircleIntegrable (fun s : ℂ ↦ s⁻¹ • (1 : E →L[ℂ] E)) 0 R :=
    (hsinv.smul continuousOn_const).circleIntegrable hR0.le
  have hc2 : CircleIntegrable (fun s : ℂ ↦ s⁻¹ • (T * _root_.resolvent T s)) 0 R :=
    (hsinv.smul (continuousOn_const.mul hRcont)).circleIntegrable hR0.le
  have hI1 : (∮ s in C(0, R), s⁻¹ • (1 : E →L[ℂ] E)) = (2 * (Real.pi : ℂ) * Complex.I) • 1 := by
    rw [circleIntegral.integral_smul_const]
    simpa only [sub_zero] using congrArg (· • (1 : E →L[ℂ] E))
      (circleIntegral.integral_sub_center_inv (0 : ℂ) hR0.ne')
  rw [hcongr, circleIntegral.integral_add hc1 hc2, hI1, smul_add, smul_smul,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul, add_sub_cancel_left,
    norm_inv_two_pi_I_smul]
  have hbound : ∀ s ∈ sphere (0 : ℂ) R,
      ‖s⁻¹ • (T * _root_.resolvent T s)‖ ≤ R⁻¹ * ‖T‖ * (R - ‖T‖)⁻¹ := fun s hs ↦ by
    have hns : ‖s‖ = R := by simpa [mem_sphere, dist_zero_right] using hs
    rw [norm_smul, norm_inv, hns, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (hns ▸ norm_resolvent_le_of_norm_gt (hns ▸ hTR)) (norm_nonneg T))) (inv_nonneg.mpr hR0.le)
  calc (2 * Real.pi)⁻¹ * ‖∮ s in C(0, R), s⁻¹ • (T * _root_.resolvent T s)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (R⁻¹ * ‖T‖ * (R - ‖T‖)⁻¹)) :=
        mul_le_mul_of_nonneg_left (circleIntegral.norm_integral_le_of_norm_le_const hR0.le hbound)
          (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = ‖T‖ / (R - ‖T‖) := by field_simp [Real.two_pi_pos.ne', hR0.ne']
    _ ≤ ε := by
        rw [div_le_iff₀ (sub_pos.mpr hTR), show R - ‖T‖ = 1 + ‖T‖ / ε by rw [hRdef]; ring,
          mul_add, mul_div_cancel₀ _ hε.ne']; linarith [norm_nonneg T]

/-- Scalar multiplication law for `holoCalc`. -/
theorem holoCalc_smul (U : Set ℂ) (c : ℂ) (φ : ℂ → ℂ) (T : E →L[ℂ] E) :
    holoCalc U (fun z ↦ c * φ z) T = c • holoCalc U φ T := by
  by_cases h : IsOpen U ∧ spectrum ℂ T ⊆ U
  · rw [holoCalc_eq_choose h, holoCalc_eq_choose h, LinearPMap.rieszIntegral_const_smul]
  · rw [holoCalc, dite_eq_right h]; rw [holoCalc, dite_eq_right h, smul_zero]

/-- `holoCalc` maps a constant function `c` to `c • 1`. -/
theorem holoCalc_const {U : Set ℂ} (c : ℂ) {T : E →L[ℂ] E} (hU : IsOpen U)
    (hTU : spectrum ℂ T ⊆ U) : holoCalc U (fun _ ↦ c) T = c • 1 := by
  simpa only [mul_one, holoCalc_one hU hTU] using holoCalc_smul U c (fun _ ↦ 1) T

/-- `holoCalc` maps the identity function `id` to `T`. -/
theorem holoCalc_id {U : Set ℂ} {T : E →L[ℂ] E} (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) :
    holoCalc U id T = T := by
  obtain ⟨C, hC, hCU, hnull⟩ := exists_isSpectralCycle_spectrum hU hTU; ext x
  have h1 : (T.toLinearMap.toPMap ⊤).rieszProjection C x = x := by
    rw [LinearPMap.rieszProjection_def,
      ← holoCalc_eq_rieszIntegral hU (differentiableOn_const 1) hC hCU hnull, holoCalc_one hU hTU]
    rfl
  rw [holoCalc_eq_rieszIntegral hU differentiableOn_id hC hCU hnull,
    ← LinearPMap.apply_rieszProjection hC.isIn_resolventSet x]; simp [h1]

/-- Additivity of `holoCalc` in the holomorphic weight function. -/
theorem holoCalc_add {U : Set ℂ} {φ ψ : ℂ → ℂ} {T : E →L[ℂ] E} (hU : IsOpen U)
    (hTU : spectrum ℂ T ⊆ U) (hφ : DifferentiableOn ℂ φ U) (hψ : DifferentiableOn ℂ ψ U) :
    holoCalc U (fun z ↦ φ z + ψ z) T = holoCalc U φ T + holoCalc U ψ T := by
  rw [holoCalc_eq_choose ⟨hU, hTU⟩, holoCalc_eq_choose ⟨hU, hTU⟩, holoCalc_eq_choose ⟨hU, hTU⟩]
  obtain ⟨hC, hCU, _⟩ := (exists_isSpectralCycle_spectrum hU hTU).choose_spec
  exact LinearPMap.rieszIntegral_add hC.isIn_resolventSet
    (hφ.continuousOn.mono (Cycle.isIn_iff.mp hCU)) (hψ.continuousOn.mono (Cycle.isIn_iff.mp hCU))

/-- Subtractivity of `holoCalc` in the holomorphic weight function. -/
theorem holoCalc_sub {U : Set ℂ} {φ ψ : ℂ → ℂ} {T : E →L[ℂ] E} (hU : IsOpen U)
    (hTU : spectrum ℂ T ⊆ U) (hφ : DifferentiableOn ℂ φ U) (hψ : DifferentiableOn ℂ ψ U) :
    holoCalc U (fun z ↦ φ z - ψ z) T = holoCalc U φ T - holoCalc U ψ T := by
  rw [holoCalc_eq_choose ⟨hU, hTU⟩, holoCalc_eq_choose ⟨hU, hTU⟩, holoCalc_eq_choose ⟨hU, hTU⟩]
  obtain ⟨hC, hCU, _⟩ := (exists_isSpectralCycle_spectrum hU hTU).choose_spec
  exact LinearPMap.rieszIntegral_sub hC.isIn_resolventSet
    (hφ.continuousOn.mono (Cycle.isIn_iff.mp hCU)) (hψ.continuousOn.mono (Cycle.isIn_iff.mp hCU))

/-- **Multiplicativity of the Riesz–Dunford holomorphic functional calculus.** -/
theorem holoCalc_mul {U : Set ℂ} {φ ψ : ℂ → ℂ} {T : E →L[ℂ] E} (hU : IsOpen U)
    (hTU : spectrum ℂ T ⊆ U) (hφ : DifferentiableOn ℂ φ U) (hψ : DifferentiableOn ℂ ψ U) :
    holoCalc U (fun z ↦ φ z * ψ z) T = holoCalc U φ T * holoCalc U ψ T := by
  rw [holoCalc_eq_choose ⟨hU, hTU⟩, holoCalc_eq_choose ⟨hU, hTU⟩, holoCalc_eq_choose ⟨hU, hTU⟩]
  obtain ⟨hC, hCU, hnull⟩ := (exists_isSpectralCycle_spectrum hU hTU).choose_spec
  exact (LinearPMap.rieszIntegral_mul_rieszIntegral hU hφ hψ hC hCU hnull).symm

/-- `holoCalc` maps `z ↦ φ z ^ n` to `(holoCalc U φ T) ^ n`. -/
theorem holoCalc_fun_pow {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E}
    (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) (hφ : DifferentiableOn ℂ φ U) (n : ℕ) :
    holoCalc U (fun z ↦ φ z ^ n) T = holoCalc U φ T ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using holoCalc_one hU hTU
  | succ n ih => simpa only [pow_succ, ih] using (holoCalc_mul hU hTU (hφ.fun_pow n) hφ : _)

/-- `holoCalc` maps the monomial `z ↦ z ^ n` to `T ^ n`. -/
theorem holoCalc_pow {U : Set ℂ} {T : E →L[ℂ] E} (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U)
    (n : ℕ) : holoCalc U (fun z ↦ z ^ n) T = T ^ n := by
  simpa only [id_eq, holoCalc_id hU hTU] using holoCalc_fun_pow hU hTU differentiableOn_id n

/-- `holoCalc` agrees with `Polynomial.aeval T` on polynomials. -/
theorem holoCalc_polynomial {U : Set ℂ} {T : E →L[ℂ] E} (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U)
    (p : ℂ[X]) : holoCalc U (fun z ↦ p.eval z) T = Polynomial.aeval T p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, map_add]
    rw [holoCalc_add hU hTU p.differentiable.differentiableOn q.differentiable.differentiableOn,
      hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [holoCalc_smul, holoCalc_pow hU hTU n, smul_mul_assoc, one_mul]

private theorem isUnit_sub_holoCalc_of_ne {V : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E} {w : ℂ}
    (hV : IsOpen V) (hTV : spectrum ℂ T ⊆ V) (hφ : DifferentiableOn ℂ φ V)
    (hne : ∀ z ∈ V, w - φ z ≠ 0) :
    (w • (1 : E →L[ℂ] E) - holoCalc V φ T) * holoCalc V (fun z ↦ (w - φ z)⁻¹) T = 1 ∧
      holoCalc V (fun z ↦ (w - φ z)⁻¹) T * (w • (1 : E →L[ℂ] E) - holoCalc V φ T) = 1 := by
  have hsub : DifferentiableOn ℂ (fun z ↦ w - φ z) V := (differentiableOn_const w).fun_sub hφ
  have hsub_calc : holoCalc V (fun z ↦ w - φ z) T = w • 1 - holoCalc V φ T := by
    rw [holoCalc_sub hV hTV (differentiableOn_const w) hφ, holoCalc_const w hV hTV]
  refine ⟨?_, ?_⟩
  · rw [← hsub_calc, ← holoCalc_mul hV hTV hsub (hsub.fun_inv hne)]
    exact (holoCalc_congr hV hTV fun z hz ↦ mul_inv_cancel₀ (hne z hz)).trans (holoCalc_one hV hTV)
  · rw [← hsub_calc, ← holoCalc_mul hV hTV (hsub.fun_inv hne) hsub]
    exact (holoCalc_congr hV hTV fun z hz ↦ inv_mul_cancel₀ (hne z hz)).trans (holoCalc_one hV hTV)

/-- For `w ∉ U`, `w • 1 - T` is a unit and `holoCalc U (fun z ↦ (w - z)⁻¹) T` is its inverse. -/
theorem holoCalc_sub_inv {U : Set ℂ} {w : ℂ} {T : E →L[ℂ] E} (hU : IsOpen U)
    (hTU : spectrum ℂ T ⊆ U) (hw : w ∉ U) :
    IsUnit (w • 1 - T) ∧ holoCalc U (fun z ↦ (w - z)⁻¹) T = Ring.inverse (w • 1 - T) := by
  have hw_unit : IsUnit (w • 1 - T) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← _root_.spectrum.notMem_iff]; exact fun h ↦ hw (hTU h)
  have h1 := (isUnit_sub_holoCalc_of_ne (φ := fun z ↦ z) (w := w) hU hTU differentiableOn_id
    fun _ hz h0 ↦ hw (sub_eq_zero.mp h0 ▸ hz)).1
  change (w • 1 - holoCalc U id T) * holoCalc U (fun z ↦ (w - z)⁻¹) T = 1 at h1
  rw [holoCalc_id hU hTU] at h1; exact ⟨hw_unit, (inverse_eq_of_mul_eq_one hw_unit h1).symm⟩

/-- If `0 ∉ U`, then `T` is invertible and `holoCalc U (·⁻¹) T = Ring.inverse T`. -/
theorem holoCalc_inv {U : Set ℂ} {T : E →L[ℂ] E} (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U)
    (h0 : (0 : ℂ) ∉ U) : IsUnit T ∧ holoCalc U (·⁻¹) T = Ring.inverse T := by
  have hT : IsUnit T := (_root_.spectrum.zero_notMem_iff ℂ).mp fun hmem ↦ h0 (hTU hmem)
  have hm := holoCalc_mul hU hTU differentiableOn_id
    (differentiableOn_id.fun_inv fun _ hz h ↦ h0 (h ▸ hz))
  simp only [id_eq, holoCalc_id hU hTU] at hm
  exact ⟨hT, (inverse_eq_of_mul_eq_one hT (hm.symm.trans ((holoCalc_congr hU hTU fun _ hz ↦
    mul_inv_cancel₀ fun h ↦ h0 (h ▸ hz)).trans (holoCalc_one hU hTU)))).symm⟩

/-- If `0 ∉ U`, then `holoCalc U (fun z ↦ c / z) T = c • Ring.inverse T`. -/
theorem holoCalc_const_div {U : Set ℂ} (c : ℂ) {T : E →L[ℂ] E} (hU : IsOpen U)
    (hTU : spectrum ℂ T ⊆ U) (h0 : (0 : ℂ) ∉ U) :
    holoCalc U (fun z ↦ c / z) T = c • Ring.inverse T := by
  simpa only [div_eq_mul_inv, holoCalc_smul] using congrArg (c • ·) (holoCalc_inv hU hTU h0).2

/-- Any bounded operator commuting with `T` commutes with `holoCalc U φ T`. -/
theorem holoCalc_comm {U : Set ℂ} {φ : ℂ → ℂ} {S T : E →L[ℂ] E} (hU : IsOpen U)
    (hTU : spectrum ℂ T ⊆ U) (hφ : DifferentiableOn ℂ φ U) (hST : S ∘L T = T ∘L S) :
    S ∘L holoCalc U φ T = holoCalc U φ T ∘L S := by
  rw [holoCalc_eq_choose ⟨hU, hTU⟩]
  set C := (exists_isSpectralCycle_spectrum hU hTU).choose
  obtain ⟨hC, hCU, _⟩ := (exists_isSpectralCycle_spectrum hU hTU).choose_spec
  have hint : (T.toLinearMap.toPMap ⊤).Intertwines (T.toLinearMap.toPMap ⊤) S :=
    ⟨fun _ ↦ Submodule.mem_top, fun x ↦ DFunLike.congr_fun hST (x : E)⟩
  have hcont := integrand_continuousOn_trace hφ hCU hC.isIn_resolventSet
  have hl := Cycle.integral_comp_comm (f := fun s ↦ φ s • (T.toLinearMap.toPMap ⊤).resolvent s)
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ) (mul ℂ (E →L[ℂ] E) S)
  have hr := Cycle.integral_comp_comm (f := fun s ↦ φ s • (T.toLinearMap.toPMap ⊤).resolvent s)
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ) ((mul ℂ (E →L[ℂ] E)).flip S)
  simp only [mul_apply', flip_apply] at hl hr
  change S * (T.toLinearMap.toPMap ⊤).rieszIntegral φ C =
    (T.toLinearMap.toPMap ⊤).rieszIntegral φ C * S
  rw [LinearPMap.rieszIntegral_def, mul_smul_comm, smul_mul_assoc, ← hl, ← hr]; congr 1
  refine Cycle.integral_congr fun s hs ↦ ?_
  have hsR := Cycle.isIn_iff.mp hC.isIn_resolventSet hs; rw [mul_smul_comm, smul_mul_assoc]; congr 1
  exact hint.comp_eq_of_isResolventAt (LinearPMap.isResolventAt_resolvent hsR)
    (LinearPMap.isResolventAt_resolvent hsR)

/-- **Similarity equivariance:** conjugating `T` by `S : E ≃L[ℂ] F` conjugates `holoCalc U φ T`. -/
theorem holoCalc_conj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E} (S : E ≃L[ℂ] F)
    (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) (hφ : DifferentiableOn ℂ φ U) :
    holoCalc U φ (S.toContinuousLinearMap ∘L T ∘L S.symm.toContinuousLinearMap) =
      S.toContinuousLinearMap ∘L holoCalc U φ T ∘L S.symm.toContinuousLinearMap := by
  let e := S.conjContinuousAlgEquiv
  have hspec : spectrum ℂ (e T) = spectrum ℂ T := AlgEquiv.spectrum_eq e.toAlgEquiv T
  obtain ⟨C, hC, hCU, hnull⟩ := exists_isSpectralCycle_spectrum hU hTU
  have hC' : ((e T).toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ (e T)) C :=
    isSpectralCycle_spectrum_of_isIn (U := U) (by
      rw [Cycle.isIn_iff, hspec]
      exact fun z hz ↦ ⟨Cycle.isIn_iff.mp hCU hz, fun hmem ↦ _root_.spectrum.mem_iff.mp hmem
        ((T.mem_continuousResolventSet_toPMap_top_iff z).mp
          (Cycle.isIn_iff.mp hC.isIn_resolventSet hz))⟩)
      fun z hz ↦ hC.windingNumber_eq_one z (hspec ▸ hz)
  change holoCalc U φ (e T) = e (holoCalc U φ T)
  rw [holoCalc_eq_rieszIntegral hU hφ hC' hCU hnull, holoCalc_eq_rieszIntegral hU hφ hC hCU hnull]
  have hcont := integrand_continuousOn_trace hφ hCU hC.isIn_resolventSet
  have hcomm := Cycle.integral_comp_comm (f := fun s ↦ φ s • (T.toLinearMap.toPMap ⊤).resolvent s)
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
    (S.arrowCongr S).toContinuousLinearMap
  have he_eq : ∀ A : E →L[ℂ] E, (S.arrowCongr S).toContinuousLinearMap A = e A := fun _ ↦ rfl
  rw [LinearPMap.rieszIntegral_def, LinearPMap.rieszIntegral_def, map_smul, ← he_eq
      (Cycle.integral (fun s ↦ φ s • (T.toLinearMap.toPMap ⊤).resolvent s) C), ← hcomm]
  congr 1; refine Cycle.integral_congr fun s hs ↦ ?_
  have hsR := (T.mem_continuousResolventSet_toPMap_top_iff s).mp
    (Cycle.isIn_iff.mp hC.isIn_resolventSet hs)
  have hsR' : s ∈ _root_.resolventSet ℂ (e T) := _root_.spectrum.mem_resolventSet_iff.mpr
    ((_root_.spectrum.notMem_iff).mp (hspec ▸ (_root_.spectrum.notMem_iff).mpr hsR))
  rw [T.resolvent_toPMap_top hsR, (e T).resolvent_toPMap_top hsR', map_smul, he_eq]
  congr 1; rw [_root_.resolvent]; refine inverse_eq_of_mul_eq_one hsR' ?_
  rw [Algebra.algebraMap_eq_smul_one, ← map_one e, ← map_smul, ← map_sub, ← map_mul,
    ← Algebra.algebraMap_eq_smul_one, _root_.resolvent, Ring.mul_inverse_cancel _ hsR, map_one]

/-- **Eigenvector action:** if `T v = μ • v`, then `holoCalc U φ T v = φ μ • v`. -/
theorem holoCalc_apply_eigenvector {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E} {μ : ℂ} {v : E}
    (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) (hφ : DifferentiableOn ℂ φ U) (hv : T v = μ • v) :
    holoCalc U φ T v = φ μ • v := by
  by_cases hv0 : v = 0; · simp [hv0]
  have hμ_spec : μ ∈ spectrum ℂ T := by
    rw [← T.spectrum_toPMap_top, LinearPMap.mem_spectrum_iff]; intro hres
    exact hv0 (congrArg Subtype.val
      (LinearPMap.eq_zero_of_apply_eq_smul hres ⟨v, Submodule.mem_top⟩ (by simpa using hv)))
  obtain ⟨C, hC, hCU, hnull⟩ := exists_isSpectralCycle_spectrum hU hTU
  rw [holoCalc_eq_rieszIntegral hU hφ hC hCU hnull, LinearPMap.rieszIntegral_apply
    hC.isIn_resolventSet (hφ.continuousOn.mono (Cycle.isIn_iff.mp hCU))]
  have hcongr : Cycle.integral (fun s ↦ φ s • (T.toLinearMap.toPMap ⊤).resolvent s v) C =
      Cycle.integral (fun s ↦ (φ s / (s - μ)) • v) C := Cycle.integral_congr fun s hs ↦ by
    have hres := LinearPMap.resolvent_apply_of_apply_eq_smul
      (Cycle.isIn_iff.mp hC.isIn_resolventSet hs) ⟨v, Submodule.mem_top⟩ (by simpa using hv)
    change φ s • (T.toLinearMap.toPMap ⊤).resolvent s v = (φ s / (s - μ)) • v
    rw [hres, smul_smul, div_eq_mul_inv]
  have hμ_not_tr : μ ∉ C.trace := fun htr ↦ _root_.spectrum.mem_iff.mp hμ_spec
    ((T.mem_continuousResolventSet_toPMap_top_iff μ).mp
      (Cycle.isIn_iff.mp hC.isIn_resolventSet htr))
  rw [hcongr, Cycle.integral_smul_const,
    Cycle.cauchyIntegralFormula_nullHomologous hU hφ hCU hnull hμ_not_tr,
    hC.windingNumber_eq_one μ hμ_spec, mul_one, smul_smul,
    inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])]

/-- **Invariant-subspace restriction:** if `M` is closed and `T`-invariant with
`spectrum ℂ (T.restrict hM) ⊆ U`, `holoCalc U φ T` restricts to `holoCalc U φ (T.restrict hM)`. -/
theorem holoCalc_restrict {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E} {M : Submodule ℂ E}
    (hM_closed : _root_.IsClosed (M : Set E)) (hM : ∀ x ∈ M, T x ∈ M)
    (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) (hTMU : spectrum ℂ (T.restrict hM) ⊆ U)
    (hφ : DifferentiableOn ℂ φ U) (x : M) :
    holoCalc U φ T (x : E) = (holoCalc U φ (T.restrict hM) x : E) := by
  have : CompleteSpace M := hM_closed.completeSpace_coe; let T_M := T.restrict hM
  obtain ⟨C, hCin, hnull, hw⟩ := ((_root_.spectrum.isCompact ℂ T).union
    (_root_.spectrum.isCompact ℂ T_M)).exists_cycle_windingNumber_eq_one hU (union_subset hTU hTMU)
  have hCU : C.IsIn U := Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hCin).trans sdiff_subset)
  have hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T) C :=
    isSpectralCycle_spectrum_of_isIn (Cycle.isIn_iff.mpr fun z hz ↦
      ⟨Cycle.isIn_iff.mp hCU hz, fun hmem ↦ (Cycle.isIn_iff.mp hCin hz).2 (Or.inl hmem)⟩)
      fun z hz ↦ hw z (Or.inl hz)
  have hCM : (T_M.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T_M) C :=
    isSpectralCycle_spectrum_of_isIn (Cycle.isIn_iff.mpr fun z hz ↦
      ⟨Cycle.isIn_iff.mp hCU hz, fun hmem ↦ (Cycle.isIn_iff.mp hCin hz).2 (Or.inr hmem)⟩)
      fun z hz ↦ hw z (Or.inr hz)
  have hφC := hφ.continuousOn.mono (Cycle.isIn_iff.mp hCU)
  rw [holoCalc_eq_rieszIntegral hU hφ hC hCU hnull, holoCalc_eq_rieszIntegral hU hφ hCM hCU hnull,
    LinearPMap.rieszIntegral_apply hC.isIn_resolventSet hφC,
    LinearPMap.rieszIntegral_apply hCM.isIn_resolventSet hφC]
  have hint : LinearPMap.Intertwines (T_M.toLinearMap.toPMap ⊤) (T.toLinearMap.toPMap ⊤)
      M.subtypeL := ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ rfl⟩
  have hcontM := (apply ℂ M x).continuous.comp_continuousOn
    (integrand_continuousOn_trace hφ hCU hCM.isIn_resolventSet)
  have hcomm := Cycle.integral_comp_comm
    (f := fun s ↦ φ s • (T_M.toLinearMap.toPMap ⊤).resolvent s x)
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcontM hγ) M.subtypeL
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • _ = M.subtypeL ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • _)
  rw [map_smul, ← hcomm]; congr 1; refine Cycle.integral_congr fun s hs ↦ ?_
  have hres_pt := DFunLike.congr_fun (hint.comp_eq_of_isResolventAt
    (LinearPMap.isResolventAt_resolvent (Cycle.isIn_iff.mp hCM.isIn_resolventSet hs))
    (LinearPMap.isResolventAt_resolvent (Cycle.isIn_iff.mp hC.isIn_resolventSet hs))) x
  change φ s • ((T.toLinearMap.toPMap ⊤).resolvent s ∘L M.subtypeL) x =
    M.subtypeL (φ s • (T_M.toLinearMap.toPMap ⊤).resolvent s x)
  rw [map_smul, ← hres_pt]; rfl

/-- Norm bound for the restriction of `holoCalc U φ T` to a closed `T`-invariant subspace. -/
theorem norm_holoCalc_restrict_le {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E} {M : Submodule ℂ E}
    (hM_closed : _root_.IsClosed (M : Set E)) (hM : ∀ x ∈ M, T x ∈ M)
    (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) (hTMU : spectrum ℂ (T.restrict hM) ⊆ U)
    (hφ : DifferentiableOn ℂ φ U) :
    ‖holoCalc U φ (T.restrict hM)‖ ≤ ‖holoCalc U φ T‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
    change ‖(holoCalc U φ (T.restrict hM) x : E)‖ ≤ ‖holoCalc U φ T‖ * ‖(x : E)‖
    rw [← holoCalc_restrict hM_closed hM hU hTU hTMU hφ x]; exact le_opNorm _ _

end AlgebraHomomorphism

/-! ## Norm estimates, continuity, and power-series expansion -/

section ContinuityAndPowerSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem resolvent_continuousOn_trace {T : E →L[ℂ] E} {C : Cycle}
    (hC : C.IsIn (T.toLinearMap.toPMap ⊤).continuousResolventSet) :
    ContinuousOn (fun s ↦ _root_.resolvent T s) C.trace :=
  ((T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono (Cycle.isIn_iff.mp hC)).congr
    fun s hs ↦ (T.resolvent_toPMap_top
      ((T.mem_continuousResolventSet_toPMap_top_iff s).mp (Cycle.isIn_iff.mp hC hs))).symm

private theorem isOpen_windingNumber_one_fiber (C : Cycle) :
    IsOpen (Subtype.val '' {z : {z : ℂ // z ∉ C.trace} | Cycle.windingNumber z C = 1}) :=
  (Cycle.isCompact_trace C).isClosed.isOpen_compl.isOpenMap_subtypeVal _
    ((Cycle.isLocallyConstant_windingNumber C).isOpen_fiber 1)

/-- **Contour norm estimate** for `holoCalc U φ T` along an admissible spectral cycle `C`. -/
theorem norm_holoCalc_le_of_isSpectralCycle {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E} {C : Cycle}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T) C)
    (hCU : C.IsIn U) (hnull : C.IsNullHomologous U) {M : ℝ}
    (hM : ∀ s ∈ C.trace, ‖φ s‖ * ‖_root_.resolvent T s‖ ≤ M) :
    ‖holoCalc U φ T‖ ≤ (2 * Real.pi)⁻¹ *
      (∑ γ ∈ FreeAddCommGroup.support C,
        |(FreeAddCommGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖) * M := by
  rw [holoCalc_eq_rieszIntegral hU hφ hC hCU hnull, LinearPMap.rieszIntegral_def,
    norm_inv_two_pi_I_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (Cycle.norm_integral_le_of_norm_le_const fun s hs ↦ ?_)
    (inv_nonneg.mpr Real.two_pi_pos.le)
  have hsR := (T.mem_continuousResolventSet_toPMap_top_iff s).mp
    (Cycle.isIn_iff.mp hC.isIn_resolventSet hs)
  rw [T.resolvent_toPMap_top hsR, norm_smul]; exact hM s hs

/-- **Uniform convergence on compact subsets:** if `Φ i → φ` uniformly on compact subsets of `U`,
then `holoCalc U (Φ i) T → holoCalc U φ T` in operator norm. -/
theorem tendsto_holoCalc_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} {U : Set ℂ}
    {Φ : ι → ℂ → ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E} (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U)
    (hΦ : ∀ᶠ i in l, DifferentiableOn ℂ (Φ i) U) (hφ : DifferentiableOn ℂ φ U)
    (hconv : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn Φ φ l K) :
    Filter.Tendsto (fun i ↦ holoCalc U (Φ i) T) l (𝓝 (holoCalc U φ T)) := by
  obtain ⟨C, hC, hCU, hnull⟩ := exists_isSpectralCycle_spectrum hU hTU
  obtain ⟨MR, hMR⟩ := (Cycle.isCompact_trace C).exists_bound_of_continuousOn
    (resolvent_continuousOn_trace hC.isIn_resolventSet)
  set MR' : ℝ := max MR 0
  set L : ℝ := (2 * Real.pi)⁻¹ * (∑ γ ∈ FreeAddCommGroup.support C,
    |(FreeAddCommGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖)
  have hL0 : 0 ≤ L := mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (setIntegral_nonneg measurableSet_uIoc fun _ _ ↦ norm_nonneg _))
  have hden_pos : 0 < L * MR' + 1 := by have : 0 ≤ MR' := le_max_right _ _; positivity
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp
      (hconv C.trace (Cycle.isIn_iff.mp hCU) (Cycle.isCompact_trace C)))
      (ε / (L * MR' + 1)) (div_pos hε hden_pos), hΦ] with i hi hΦi
  rw [dist_eq_norm, ← holoCalc_sub hU hTU hΦi hφ]
  have hnorm := norm_holoCalc_le_of_isSpectralCycle hU (hΦi.sub hφ) hC hCU hnull
    (M := (ε / (L * MR' + 1)) * MR') fun s hs ↦ mul_le_mul
      (by simpa [dist_eq_norm, norm_sub_rev] using (hi s hs).le)
      ((hMR s hs).trans (le_max_left _ _)) (norm_nonneg _) (div_nonneg hε.le hden_pos.le)
  change ‖holoCalc U (fun z ↦ Φ i z - φ z) T‖ ≤ L * ((ε / (L * MR' + 1)) * MR') at hnorm
  refine hnorm.trans_lt (calc
    L * ((ε / (L * MR' + 1)) * MR') = ε * ((L * MR') / (L * MR' + 1)) := by ring
    _ < ε := by simpa using mul_lt_mul_of_pos_left ((div_lt_one hden_pos).mpr (by linarith)) hε)

/-- **Norm continuity of the holomorphic functional calculus:** for fixed `φ` holomorphic on `U`,
`S ↦ holoCalc U φ S` is continuous at `T` whenever `spectrum ℂ T ⊆ U`. -/
theorem continuousAt_holoCalc {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E}
    (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) (hφ : DifferentiableOn ℂ φ U) :
    ContinuousAt (fun S : E →L[ℂ] E ↦ holoCalc U φ S) T := by
  obtain ⟨C, hC, hCU, hnull⟩ := exists_isSpectralCycle_spectrum hU hTU
  let W : Set ℂ := U ∩ Subtype.val '' {z : {z : ℂ // z ∉ C.trace} | Cycle.windingNumber z C = 1}
  have hTW : spectrum ℂ T ⊆ W := fun z hz ↦
    ⟨hTU hz, ⟨⟨z, fun htr ↦ _root_.spectrum.mem_iff.mp hz
      ((T.mem_continuousResolventSet_toPMap_top_iff z).mp
        (Cycle.isIn_iff.mp hC.isIn_resolventSet htr))⟩, hC.windingNumber_eq_one z hz, rfl⟩⟩
  have hev_spec : ∀ᶠ S : E →L[ℂ] E in 𝓝 T, spectrum ℂ S ⊆ W :=
    (_root_.upperHemicontinuous_spectrum ℂ (E →L[ℂ] E) T W
      ((hU.inter (isOpen_windingNumber_one_fiber C)).mem_nhdsSet.mpr hTW)).mono
      fun _ hS ↦ subset_of_mem_nhdsSet hS
  obtain ⟨MR, hMR⟩ := (Cycle.isCompact_trace C).exists_bound_of_continuousOn
    (resolvent_continuousOn_trace hC.isIn_resolventSet)
  obtain ⟨Mφ, hMφ⟩ := (Cycle.isCompact_trace C).exists_bound_of_continuousOn
    (hφ.continuousOn.mono (Cycle.isIn_iff.mp hCU))
  set MR' : ℝ := max MR 1; set Mφ' : ℝ := max Mφ 0
  have hMR'_pos : 0 < MR' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set L : ℝ := (2 * Real.pi)⁻¹ * (∑ γ ∈ FreeAddCommGroup.support C,
    |(FreeAddCommGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖)
  have hev_ball : ∀ᶠ S : E →L[ℂ] E in 𝓝 T, ‖S - T‖ < (2 * MR')⁻¹ :=
    (continuous_id.sub continuous_const).norm.continuousAt.tendsto.eventually_lt_const
      (by simpa using inv_pos.mpr (by positivity : 0 < 2 * MR'))
  have hbound_near : ∀ᶠ S : E →L[ℂ] E in 𝓝 T,
      ‖holoCalc U φ S - holoCalc U φ T‖ ≤ 2 * L * Mφ' * MR' ^ 2 * ‖S - T‖ := by
    filter_upwards [hev_spec, hev_ball] with S hSW hSball
    have hCS : (S.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ S) C := by
      refine isSpectralCycle_spectrum_of_isIn (Cycle.isIn_iff.mpr fun z hz ↦
        ⟨Cycle.isIn_iff.mp hCU hz, fun hzS ↦ ?_⟩) fun z hz ↦ ?_
      · obtain ⟨_, w, _, hw_eq⟩ := hSW hzS; exact w.property (hw_eq.symm ▸ hz)
      · obtain ⟨_, w, hw, hw_eq⟩ := hSW hz; exact hw_eq ▸ hw
    rw [holoCalc_eq_rieszIntegral hU hφ hCS hCU hnull,
      holoCalc_eq_rieszIntegral hU hφ hC hCU hnull, LinearPMap.rieszIntegral_def,
      LinearPMap.rieszIntegral_def, ← smul_sub, ← Cycle.integral_sub
        (integrand_continuousOn_trace hφ hCU hCS.isIn_resolventSet)
        (integrand_continuousOn_trace hφ hCU hC.isIn_resolventSet), norm_inv_two_pi_I_smul]
    have hpt : ∀ s ∈ C.trace, ‖φ s • (S.toLinearMap.toPMap ⊤).resolvent s -
        φ s • (T.toLinearMap.toPMap ⊤).resolvent s‖ ≤ 2 * Mφ' * MR' ^ 2 * ‖S - T‖ := fun s hs ↦ by
      have hsRS := (S.mem_continuousResolventSet_toPMap_top_iff s).mp
        (Cycle.isIn_iff.mp hCS.isIn_resolventSet hs)
      have hsRT := (T.mem_continuousResolventSet_toPMap_top_iff s).mp
        (Cycle.isIn_iff.mp hC.isIn_resolventSet hs)
      rw [S.resolvent_toPMap_top hsRS, T.resolvent_toPMap_top hsRT, ← smul_sub, norm_smul]
      have hdiff_id := _root_.spectrum.resolvent_sub_resolvent hsRS hsRT
      have hRT_le : ‖_root_.resolvent T s‖ ≤ MR' := (hMR s hs).trans (le_max_left _ _)
      have hprod_le : ‖_root_.resolvent S s * (S - T) * _root_.resolvent T s‖ ≤
          ‖_root_.resolvent S s‖ * ‖S - T‖ * ‖_root_.resolvent T s‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      have hRS_le : ‖_root_.resolvent S s‖ ≤ 2 * MR' := by
        have h1 := (norm_sub_norm_le _ _).trans (hdiff_id ▸ hprod_le)
        have hst : ‖S - T‖ * ‖_root_.resolvent T s‖ ≤ 1 / 2 :=
          (mul_le_mul hSball.le hRT_le (norm_nonneg _) (by positivity)).trans_eq
            (by field_simp [hMR'_pos.ne'])
        have h2 : ‖_root_.resolvent S s‖ * ‖S - T‖ * ‖_root_.resolvent T s‖ ≤
            (1 / 2) * ‖_root_.resolvent S s‖ := by
          rw [mul_assoc, mul_comm (1 / 2)]; exact mul_le_mul_of_nonneg_left hst (norm_nonneg _)
        linarith
      refine (mul_le_mul ((hMφ s hs).trans (le_max_left _ _)) ((hdiff_id ▸ hprod_le).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right hRS_le (norm_nonneg _)) hRT_le
          (norm_nonneg _) (by positivity))) (norm_nonneg _) (le_max_right _ _)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (Cycle.norm_integral_le_of_norm_le_const hpt)
      (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq (by simp only [L]; ring)
  rw [Metric.continuousAt_iff]; intro ε hε
  have h0 : ContinuousAt (fun S : E →L[ℂ] E ↦ 2 * L * Mφ' * MR' ^ 2 * ‖S - T‖) T :=
    (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (hbound_near.and (h0.tendsto.eventually_lt_const (by simpa using hε)))
  exact ⟨δ, hδ, fun {S} hS ↦ by rw [dist_eq_norm]; exact (hδ_ball hS).1.trans_lt (hδ_ball hS).2⟩

/-- Radial left-continuity at `1`: `holoCalc U φ ((s : ℂ) • T) → holoCalc U φ T` as `s → 1⁻`. -/
theorem tendsto_holoCalc_smul_right {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E}
    (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) (hφ : DifferentiableOn ℂ φ U) :
    Filter.Tendsto (fun s : ℝ ↦ holoCalc U φ ((s : ℂ) • T)) (𝓝[≤] (1 : ℝ))
      (𝓝 (holoCalc U φ T)) := by
  refine ((continuousAt_holoCalc hU hTU hφ).tendsto.comp ?_).mono_left nhdsWithin_le_nhds
  simpa only [Complex.ofReal_one, one_smul] using
    (Complex.continuous_ofReal.tendsto (1 : ℝ)).smul_const T

private theorem coeff_norm_bound_of_hasSum {φ : ℂ → ℂ} {c : ℕ → ℂ} {R r : ℝ} (hr0 : 0 < r)
    (hrR : r < R) (hsum : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ c n * z ^ n) (φ z)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖c n‖ * r ^ n ≤ M := by
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hr0.le] using hrR
  obtain ⟨M, hM⟩ :=
    (hsum (r : ℂ) hr_ball).summable.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
  have hMb : ∀ n : ℕ, ‖c n‖ * r ^ n ≤ M := fun n ↦ by
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] using hM ⟨n, rfl⟩
  exact ⟨M, (mul_nonneg (norm_nonneg (c 0)) (pow_nonneg hr0.le 0)).trans (hMb 0), hMb⟩

private theorem tendstoUniformlyOn_pow_series {φ : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ c n * z ^ n) (φ z))
    {K : Set ℂ} (hKU : K ⊆ Metric.ball (0 : ℂ) R) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n z ↦ ∑ k ∈ Finset.range n, c k * z ^ k) φ Filter.atTop K := by
  by_cases hKne : K.Nonempty
  · obtain ⟨w, hwK, hwmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    have hrK_lt : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hKU hwK
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = (‖w‖ + R) / 2 := ⟨_, rfl⟩
    have hr₀_gt : ‖w‖ < r₀ := by rw [hr₀]; linarith
    have hr₀_pos : 0 < r₀ := (norm_nonneg w).trans_lt hr₀_gt
    obtain ⟨M, hM0, hM_bound⟩ := coeff_norm_bound_of_hasSum hr₀_pos (by rw [hr₀]; linarith) hsum
    set q : ℝ := max (‖w‖ / r₀) 0
    have hgeom : Summable (fun n : ℕ ↦ M * q ^ n) :=
      (summable_geometric_of_lt_one (le_max_right _ _)
        (max_lt ((div_lt_one hr₀_pos).mpr hr₀_gt) zero_lt_one)).mul_left M
    refine (tendstoUniformlyOn_tsum_nat hgeom fun n z hzK ↦ ?_).congr_right
      fun z hzK ↦ (hsum z (hKU hzK)).tsum_eq
    rw [norm_mul, norm_pow]
    refine ((mul_le_mul ((le_div_iff₀ (pow_pos hr₀_pos n)).mpr (hM_bound n))
      (pow_le_pow_left₀ (norm_nonneg z) (hwmax hzK) n) (pow_nonneg (norm_nonneg _) _)
      (div_nonneg hM0 (pow_nonneg hr₀_pos.le _))).trans_eq
      (by rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; ring)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (norm_nonneg w) hr₀_pos.le) (le_max_left _ _) n) hM0)
  · rw [not_nonempty_iff_eq_empty] at hKne; subst hKne; simp [TendstoUniformlyOn]

/-- **Power-series expansion:** if `Metric.ball 0 R ⊆ U` contains `spectrum ℂ T` and
`HasSum (fun n ↦ c n * z ^ n) (φ z)` on `Metric.ball 0 R`, then
`HasSum (fun n ↦ c n • T ^ n) (holoCalc U φ T)`. -/
theorem holoCalc_hasSum_pow {U : Set ℂ} {R : ℝ} {φ : ℂ → ℂ} {c : ℕ → ℂ} {T : E →L[ℂ] E}
    (hU : IsOpen U) (hR : Metric.ball (0 : ℂ) R ⊆ U)
    (hTR : spectrum ℂ T ⊆ Metric.ball (0 : ℂ) R) (hφ : DifferentiableOn ℂ φ U)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ c n * z ^ n) (φ z)) :
    HasSum (fun n ↦ c n • T ^ n) (holoCalc U φ T) := by
  by_cases hE : Subsingleton E
  · have : Subsingleton (E →L[ℂ] E) := inferInstance
    rw [Subsingleton.elim (holoCalc U φ T) 0]; convert hasSum_zero
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
  obtain ⟨z₀, hz₀, hz₀_rad⟩ := spectrum.exists_eNorm_eq_spectralRadius T
  have hz₀_lt : ‖z₀‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hTR hz₀
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = (‖z₀‖ + R) / 2 := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r₂ : ℝ, r₂ = (r₁ + R) / 2 := ⟨_, rfl⟩
  have hr₁_gt : ‖z₀‖ < r₁ := by rw [hr₁]; linarith
  have hr₁_lt : r₁ < r₂ := by rw [hr₂, hr₁]; linarith
  have hr₁_pos : 0 < r₁ := (norm_nonneg z₀).trans_lt hr₁_gt
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt
  have hsummable : Summable (fun n ↦ c n • T ^ n) := by
    obtain ⟨M, hM0, hM_bound⟩ :=
      coeff_norm_bound_of_hasSum hr₂_pos (by rw [hr₂, hr₁]; linarith) hsum
    have hlt_enn : spectralRadius ℂ T < ENNReal.ofReal r₁ := by
      rw [← hz₀_rad, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mpr hr₁_gt
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((_root_.spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T).eventually_lt_const
        hlt_enn)
    refine .of_norm_bounded_eventually_nat ((summable_geometric_of_lt_one
      (div_nonneg hr₁_pos.le hr₂_pos.le) ((div_lt_one hr₂_pos).mpr hr₁_lt)).mul_left M) ?_
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
    have hroot := (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mp (hN n ((le_max_left N 1).trans hn))
    have hpow_le : ‖T ^ n‖ ≤ r₁ ^ n := calc
      ‖T ^ n‖ = (‖T ^ n‖ ^ (1 / n : ℝ)) ^ (n : ℝ) := by
        rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one]
      _ ≤ r₁ ^ n := (Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hroot.le
          hn_pos.le).trans_eq (Real.rpow_natCast r₁ n)
    rw [norm_smul]
    exact (mul_le_mul ((le_div_iff₀ (pow_pos hr₂_pos n)).mpr (hM_bound n)) hpow_le
      (norm_nonneg _) (div_nonneg hM0 (pow_nonneg hr₂_pos.le _))).trans_eq
      (by rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; ring)
  have hpart_tend : Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, c k • T ^ k)
      Filter.atTop (𝓝 (holoCalc U φ T)) := by
    rw [holoCalc_domain_indep hU isOpen_ball (hTR.trans hR) hTR hφ (hφ.mono hR)]
    have hΦ_diff : ∀ᶠ n in Filter.atTop,
        DifferentiableOn ℂ (fun z ↦ ∑ k ∈ Finset.range n, c k * z ^ k) (Metric.ball 0 R) :=
      Filter.Eventually.of_forall fun _ ↦
        (Differentiable.fun_sum fun k _ ↦ (differentiable_pow k).const_mul (c k)).differentiableOn
    refine (tendsto_holoCalc_of_tendstoUniformlyOn isOpen_ball hTR hΦ_diff (hφ.mono hR)
      (fun _ hK ↦ tendstoUniformlyOn_pow_series hsum hK)).congr fun n ↦ ?_
    let p : ℂ[X] := ∑ k ∈ Finset.range n, Polynomial.C (c k) * Polynomial.X ^ k
    have hp_eval : ∀ z : ℂ, p.eval z = ∑ k ∈ Finset.range n, c k * z ^ k := fun z ↦ by
      change (Polynomial.evalRingHom z) p = _; simp [p, map_sum]
    rw [holoCalc_congr isOpen_ball hTR (fun z _ ↦ (hp_eval z).symm),
      holoCalc_polynomial isOpen_ball hTR p]
    simp [p, map_sum, Algebra.algebraMap_eq_smul_one]
  exact (tendsto_nhds_unique hsummable.hasSum.tendsto_sum_nat hpart_tend) ▸ hsummable.hasSum

end ContinuityAndPowerSeries

/-! ## Spectral mapping theorem and composition law -/

section SpectralMappingAndComposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Spectral Mapping Theorem:** `spectrum ℂ (holoCalc U φ T) = φ '' spectrum ℂ T` for any `φ`
holomorphic on an open neighborhood `U` of `spectrum ℂ T`. -/
theorem spectrum_holoCalc {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E}
    (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) (hφ : DifferentiableOn ℂ φ U) :
    spectrum ℂ (holoCalc U φ T) = φ '' spectrum ℂ T := by
  ext lam; constructor
  · intro hlam; by_contra hnot
    let V : Set ℂ := U ∩ (φ ⁻¹' {lam}ᶜ)
    have hV : IsOpen V := hφ.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
    have hTV : spectrum ℂ T ⊆ V := fun z hz ↦ ⟨hTU hz, fun heq ↦ hnot ⟨z, hz, heq⟩⟩
    obtain ⟨h1, h2⟩ := isUnit_sub_holoCalc_of_ne hV hTV (hφ.mono inter_subset_left)
      (fun _ hz h0 ↦ hz.2 (sub_eq_zero.mp h0).symm)
    rw [holoCalc_domain_indep hV hU hTV hTU (hφ.mono inter_subset_left) hφ] at h1 h2
    exact hlam ⟨⟨lam • 1 - holoCalc U φ T, holoCalc V (fun z ↦ (lam - φ z)⁻¹) T, h1, h2⟩,
      by rw [Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨μ, hμ, rfl⟩ ⟨u, hu⟩
    let g : ℂ → ℂ := dslope φ μ
    have hg : DifferentiableOn ℂ g U :=
      (Complex.differentiableOn_dslope (hU.mem_nhds (hTU hμ))).mpr hφ
    have hg_eq : ∀ z ∈ U, φ μ - φ z = (μ - z) * g z := fun z _ ↦ by
      have h : (z - μ) * g z = φ z - φ μ := sub_smul_dslope φ μ z; linear_combination h
    have hnum : holoCalc U (fun z ↦ φ μ - φ z) T =
        algebraMap ℂ (E →L[ℂ] E) (φ μ) - holoCalc U φ T := by
      rw [Algebra.algebraMap_eq_smul_one,
        holoCalc_sub hU hTU (differentiableOn_const _) hφ, holoCalc_const (φ μ) hU hTU]
    have hden_d : DifferentiableOn ℂ (fun z ↦ μ - z) U :=
      (differentiableOn_const μ).fun_sub differentiableOn_id
    have hden : holoCalc U (fun z ↦ μ - z) T = algebraMap ℂ (E →L[ℂ] E) μ - T := by
      simpa only [id_eq, Algebra.algebraMap_eq_smul_one, holoCalc_const μ hU hTU,
        holoCalc_id hU hTU] using holoCalc_sub hU hTU (differentiableOn_const μ) differentiableOn_id
    have hfac1 : algebraMap ℂ (E →L[ℂ] E) (φ μ) - holoCalc U φ T =
        (algebraMap ℂ (E →L[ℂ] E) μ - T) * holoCalc U g T := by
      rw [← hnum, ← hden, ← holoCalc_mul hU hTU hden_d hg]; exact holoCalc_congr hU hTU hg_eq
    have hfac2 : algebraMap ℂ (E →L[ℂ] E) (φ μ) - holoCalc U φ T =
        holoCalc U g T * (algebraMap ℂ (E →L[ℂ] E) μ - T) := by
      rw [← hnum, ← hden, ← holoCalc_mul hU hTU hg hden_d]
      exact holoCalc_congr hU hTU fun z hz ↦ by rw [mul_comm, hg_eq z hz]
    exact hμ (_root_.spectrum.mem_resolventSet_of_left_right_inverse
      (b := holoCalc U g T * ↑u⁻¹) (c := ↑u⁻¹ * holoCalc U g T)
      (by rw [← mul_assoc, ← hfac1, ← hu, Units.mul_inv])
      (by rw [mul_assoc, ← hfac2, ← hu, Units.inv_mul]))

/-- **Composition Theorem:** if `ψ` is holomorphic on `U ⊇ spectrum ℂ T` with `ψ(U) ⊆ V` and `φ` is
holomorphic on open `V`, then `spectrum ℂ (holoCalc U ψ T) ⊆ V` and
`holoCalc U (φ ∘ ψ) T = holoCalc V φ (holoCalc U ψ T)`. -/
theorem holoCalc_comp {U V : Set ℂ} {φ ψ : ℂ → ℂ} {T : E →L[ℂ] E}
    (hU : IsOpen U) (hV : IsOpen V) (hTU : spectrum ℂ T ⊆ U)
    (hψ : DifferentiableOn ℂ ψ U) (hUV : Set.MapsTo ψ U V) (hφ : DifferentiableOn ℂ φ V) :
    spectrum ℂ (holoCalc U ψ T) ⊆ V ∧
      holoCalc U (φ ∘ ψ) T = holoCalc V φ (holoCalc U ψ T) := by
  set S : E →L[ℂ] E := holoCalc U ψ T
  have hSV : spectrum ℂ S ⊆ V := by
    rw [spectrum_holoCalc hU hTU hψ]; exact (Set.image_mono hTU).trans hUV.image_subset
  refine ⟨hSV, ?_⟩
  obtain ⟨Γ, hΓ, hΓV, hΓnull⟩ := exists_isSpectralCycle_spectrum hV hSV
  let W : Set ℂ := U ∩ ψ ⁻¹' (Subtype.val ''
    {w : {w : ℂ // w ∉ Γ.trace} | Cycle.windingNumber w Γ = 1})
  have hW_open : IsOpen W :=
    hψ.continuousOn.isOpen_inter_preimage hU (isOpen_windingNumber_one_fiber Γ)
  have hTW : spectrum ℂ T ⊆ W := fun z hz ↦ by
    have hψz : ψ z ∈ spectrum ℂ S := by rw [spectrum_holoCalc hU hTU hψ]; exact ⟨z, hz, rfl⟩
    exact ⟨hTU hz, ⟨⟨ψ z, fun htr ↦ _root_.spectrum.mem_iff.mp hψz
      ((S.mem_continuousResolventSet_toPMap_top_iff (ψ z)).mp
        (Cycle.isIn_iff.mp hΓ.isIn_resolventSet htr))⟩, hΓ.windingNumber_eq_one (ψ z) hψz, rfl⟩⟩
  obtain ⟨C, hC, hCW, hCnull⟩ := exists_isSpectralCycle_spectrum hW_open hTW
  have hCU : C.IsIn U := Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hCW).trans inter_subset_left)
  have hC_avoid : ∀ z ∈ C.trace, ψ z ∉ Γ.trace ∧ Cycle.windingNumber (ψ z) Γ = 1 := fun z hz ↦ by
    obtain ⟨_, w, hw, hw_eq⟩ := Cycle.isIn_iff.mp hCW hz; exact ⟨hw_eq ▸ w.property, hw_eq ▸ hw⟩
  have hne_prod : ∀ p ∈ Γ.trace ×ˢ C.trace, p.1 - ψ p.2 ≠ 0 := fun p hp h0 ↦
    (hC_avoid p.2 (mem_prod.mp hp).2).1 (sub_eq_zero.mp h0 ▸ (mem_prod.mp hp).1)
  have hres_S : ∀ w ∈ Γ.trace, (S.toLinearMap.toPMap ⊤).resolvent w =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun z ↦ (w - ψ z)⁻¹ • (T.toLinearMap.toPMap ⊤).resolvent z) C :=
    fun w hw ↦ by
      have hwS := (S.mem_continuousResolventSet_toPMap_top_iff w).mp
        (Cycle.isIn_iff.mp hΓ.isIn_resolventSet hw)
      have hsub_ne : ∀ z ∈ W, w - ψ z ≠ 0 := fun z hz h0 ↦ by
        obtain ⟨_, u, _, hu⟩ := hz; exact u.property ((hu.trans (sub_eq_zero.mp h0).symm) ▸ hw)
      have hψW : DifferentiableOn ℂ ψ W := hψ.mono inter_subset_left
      have hmul : (algebraMap ℂ (E →L[ℂ] E) w - S) * holoCalc W (fun z ↦ (w - ψ z)⁻¹) T = 1 := by
        rw [Algebra.algebraMap_eq_smul_one]
        have h1 := (isUnit_sub_holoCalc_of_ne hW_open hTW hψW hsub_ne).1
        rwa [holoCalc_domain_indep hW_open hU hTW hTU hψW hψ] at h1
      rw [S.resolvent_toPMap_top hwS, _root_.resolvent, inverse_eq_of_mul_eq_one hwS hmul,
        holoCalc_eq_rieszIntegral hW_open (((differentiableOn_const w).fun_sub hψW).fun_inv hsub_ne)
          hC hCW hCnull, LinearPMap.rieszIntegral_def]
  rw [holoCalc_eq_rieszIntegral hU (hφ.comp hψ hUV) hC hCU (hCnull.mono inter_subset_left),
    holoCalc_eq_rieszIntegral hV hφ hΓ hΓV hΓnull,
    LinearPMap.rieszIntegral_def, LinearPMap.rieszIntegral_def]
  have hF_cont : ContinuousOn
      (Function.uncurry fun w z ↦ (φ w / (w - ψ z)) • (T.toLinearMap.toPMap ⊤).resolvent z)
      (Γ.trace ×ˢ C.trace) :=
    (((hφ.continuousOn.mono (Cycle.isIn_iff.mp hΓV)).comp continuousOn_fst
        fun _ hp ↦ (mem_prod.mp hp).1).div
      (continuousOn_fst.sub ((hψ.continuousOn.mono (Cycle.isIn_iff.mp hCU)).comp
        continuousOn_snd fun _ hp ↦ (mem_prod.mp hp).2)) hne_prod).smul
      (((T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
        (Cycle.isIn_iff.mp hC.isIn_resolventSet)).comp continuousOn_snd
        fun _ hp ↦ (mem_prod.mp hp).2)
  have hLHS_eq : Cycle.integral (fun w ↦ φ w • (S.toLinearMap.toPMap ⊤).resolvent w) Γ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral (fun w ↦ Cycle.integral
        (fun z ↦ (φ w / (w - ψ z)) • (T.toLinearMap.toPMap ⊤).resolvent z) C) Γ := by
    rw [← Cycle.integral_smul (2 * (Real.pi : ℂ) * Complex.I)⁻¹]
    refine Cycle.integral_congr fun w hw ↦ ?_; rw [hres_S w hw, smul_comm, ← Cycle.integral_smul]
    congr 1; exact Cycle.integral_congr fun z _ ↦ by rw [div_eq_mul_inv, smul_smul]
  rw [hLHS_eq, Cycle.integral_integral_swap hF_cont]
  have hinner : Cycle.integral (fun z ↦ Cycle.integral
      (fun w ↦ (φ w / (w - ψ z)) • (T.toLinearMap.toPMap ⊤).resolvent z) Γ) C =
      (2 * (Real.pi : ℂ) * Complex.I) •
        Cycle.integral (fun z ↦ (φ ∘ ψ) z • (T.toLinearMap.toPMap ⊤).resolvent z) C := by
    rw [← Cycle.integral_smul (2 * (Real.pi : ℂ) * Complex.I)]
    refine Cycle.integral_congr fun z hz ↦ ?_
    rw [Cycle.integral_smul_const,
      Cycle.cauchyIntegralFormula_nullHomologous hV hφ hΓV hΓnull (hC_avoid z hz).1,
      (hC_avoid z hz).2, mul_one, Function.comp_apply, smul_smul, mul_comm]
  rw [hinner, smul_smul, smul_smul, mul_assoc ((2 * (Real.pi : ℂ) * Complex.I)⁻¹),
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), mul_one]

end SpectralMappingAndComposition

/-! ## Concrete witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- **Positive witness on a diagonalizable operator:** on `EuclideanSpace ℂ (Fin 2)`,
`holoCalc U φ (LinearPMap.diagTwoOp c₀ c₁) = LinearPMap.diagTwoOp (φ c₀) (φ c₁)`. -/
theorem holoCalc_diagTwoOp {U : Set ℂ} {φ : ℂ → ℂ} {c₀ c₁ : ℂ}
    (hU : IsOpen U) (hc₀ : c₀ ∈ U) (hc₁ : c₁ ∈ U) (hφ : DifferentiableOn ℂ φ U) :
    holoCalc U φ (LinearPMap.diagTwoOp c₀ c₁) = LinearPMap.diagTwoOp (φ c₀) (φ c₁) := by
  have hTU : spectrum ℂ (LinearPMap.diagTwoOp c₀ c₁) ⊆ U := by
    rw [← (LinearPMap.diagTwoOp c₀ c₁).spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp]
    exact insert_subset hc₀ (singleton_subset_iff.mpr hc₁)
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h₀ := holoCalc_apply_eigenvector hU hTU hφ (v := e₀) (μ := c₀)
    (by ext i; fin_cases i <;> simp [e₀])
  have h₁ := holoCalc_apply_eigenvector hU hTU hφ (v := e₁) (μ := c₁)
    (by ext i; fin_cases i <;> simp [e₁])
  ext x i; have hx : x = x 0 • e₀ + x 1 • e₁ := by ext j; fin_cases j <;> simp [e₀, e₁]
  conv_lhs => rw [hx, map_add, map_smul, map_smul, h₀, h₁]
  fin_cases i <;> simp [e₀, e₁, mul_comm]

/-- Spectral mapping witness: `spectrum ℂ (holoCalc U φ (diagTwoOp c₀ c₁)) = {φ c₀, φ c₁}`. -/
theorem spectrum_holoCalc_diagTwoOp {U : Set ℂ} {φ : ℂ → ℂ} {c₀ c₁ : ℂ}
    (hU : IsOpen U) (hc₀ : c₀ ∈ U) (hc₁ : c₁ ∈ U) (hφ : DifferentiableOn ℂ φ U) :
    spectrum ℂ (holoCalc U φ (LinearPMap.diagTwoOp c₀ c₁)) = {φ c₀, φ c₁} := by
  have hTU : spectrum ℂ (LinearPMap.diagTwoOp c₀ c₁) ⊆ U := by
    rw [← (LinearPMap.diagTwoOp c₀ c₁).spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp]
    exact insert_subset hc₀ (singleton_subset_iff.mpr hc₁)
  rw [spectrum_holoCalc hU hTU hφ, ← (LinearPMap.diagTwoOp c₀ c₁).spectrum_toPMap_top,
    LinearPMap.spectrum_diagTwoOp, Set.image_insert_eq, Set.image_singleton]

/-- **Non-diagonalizable Jordan-block witness:** on `EuclideanSpace ℂ (Fin 2)`,
`holoCalc U φ LinearPMap.jordanTwoOp = φ 0 • 1 + deriv φ 0 • LinearPMap.jordanTwoOp`. -/
theorem holoCalc_jordanTwoOp {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hφ : DifferentiableOn ℂ φ U) :
    holoCalc U φ LinearPMap.jordanTwoOp = φ 0 • 1 + deriv φ 0 • LinearPMap.jordanTwoOp := by
  let J := LinearPMap.jordanTwoOp
  have hJU : spectrum ℂ J ⊆ U := by
    rw [← J.spectrum_toPMap_top, LinearPMap.spectrum_jordanTwoOp, singleton_subset_iff]; exact h0
  have hJ2 : J ^ 2 = 0 := by ext x i; fin_cases i <;> simp [J, sq, mul_def]
  have hd₁ : DifferentiableOn ℂ (dslope φ 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0)).mpr hφ
  have hd₂ : DifferentiableOn ℂ (dslope (dslope φ 0) 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0)).mpr hd₁
  have hexp : Set.EqOn φ (fun z ↦ (φ 0 + deriv φ 0 * id z) + z ^ 2 * dslope (dslope φ 0) 0 z) U :=
    fun z _ ↦ by
      have h1 := sub_smul_dslope φ 0 z; have h2 := sub_smul_dslope (dslope φ 0) 0 z
      simp only [sub_zero, smul_eq_mul, dslope_same, id_eq] at h1 h2 ⊢
      linear_combination -h1 - z * h2
  have hlin : DifferentiableOn ℂ (fun z : ℂ ↦ φ 0 + deriv φ 0 * id z) U :=
    (differentiableOn_const _).fun_add (differentiableOn_id.const_mul _)
  have hsq : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2) U := (differentiable_pow 2).differentiableOn
  rw [holoCalc_congr hU hJU hexp, holoCalc_add hU hJU hlin (hsq.fun_mul hd₂),
    holoCalc_add hU hJU (differentiableOn_const _) (differentiableOn_id.const_mul _),
    holoCalc_const (φ 0) hU hJU, holoCalc_smul, holoCalc_id hU hJU,
    holoCalc_mul hU hJU hsq hd₂, holoCalc_pow hU hJU 2, hJ2, zero_mul, add_zero]

/-- **Negative witness:** `holoCalc univ id LinearPMap.jordanTwoOp ≠ 0`, even though `id 0 = 0`
on `spectrum ℂ LinearPMap.jordanTwoOp = {0}`. -/
theorem holoCalc_jordanTwoOp_id_ne_zero :
    holoCalc Set.univ id LinearPMap.jordanTwoOp ≠ 0 := by
  rw [holoCalc_jordanTwoOp isOpen_univ (mem_univ 0) differentiableOn_id, id_eq, zero_smul,
    zero_add, deriv_id (0 : ℂ), one_smul]
  intro h0
  have hcoord := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T (WithLp.toLp 2 ![0, 1]) 0) h0
  simp at hcoord

end Witnesses

end ContinuousLinearMap

end
