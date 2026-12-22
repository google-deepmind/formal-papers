module

public import PaperLib.Analysis.Complex.ExteriorHerglotz.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Exterior Herglotz Transform: Higher Regularity, Interior Counterpart, and Dirichlet Bounds

Higher `C^{κ, α}` regularity for the exterior Herglotz transform (tangential differentiation
commutation, continuous extension of complex derivatives of order `≤ κ`, and uniform `C^{κ, α}`
boundary bounds), the interior Herglotz/Schwarz counterpart on `Metric.ball 0 1` obtained via
inversion `z ↦ z⁻¹`, and the `O(log (M + 2))` supremum bound for Laurent polynomials via the
one-sided Dirichlet kernel.

## Main declarations

- `Complex.tangentialDeriv_comp_exp`, `Complex.tangentialDeriv_iterate_comp_exp`,
  `Complex.tangentialDeriv_exteriorHerglotz`, `Complex.tangentialDeriv_exteriorHerglotzBdry`,
  `Complex.exists_continuousOn_iteratedDeriv_exteriorHerglotz`,
  `Complex.exteriorHerglotzBdry_higher_holder`: tangential commutation, continuous extension of
  complex derivatives of order `≤ κ`, and `C^{κ, α}` boundary estimates.
- `Complex.interiorHerglotz_eq_exteriorHerglotz_inv`,
  `Complex.interiorHerglotzBdry_eq_exteriorHerglotzBdry_inv`,
  `Complex.differentiableOn_interiorHerglotz`, `Complex.analyticOnNhd_interiorHerglotz`,
  `Complex.continuousOn_interiorHerglotzExt`, `Complex.re_interiorHerglotzBdry_eq`,
  `Complex.exists_continuousOn_iteratedDeriv_interiorHerglotz`,
  `Complex.interiorHerglotzBdry_higher_holder`: interior Herglotz counterparts on `Metric.ball 0 1`.
- `Complex.exists_integral_norm_oneSidedDirichletKernel_le`,
  `Complex.exteriorHerglotzBdry_laurentPoly_eq_conv`,
  `Complex.exists_norm_laurentPoly_exteriorHerglotz_le`: `L¹` bound for the one-sided Dirichlet
  kernel and logarithmic supremum estimate for Laurent polynomials.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped Real

namespace Complex

/-! ### Small Shared Helpers -/

section Helpers

private lemma norm_exp_I_mul' (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_mul_mem_sphere' (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_exp_I_mul']

private lemma continuous_exp_I_mul' :
    Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma hasDerivAt_exp_I_mul (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
  simpa [mul_comm] using h1.cexp

private lemma continuous_sum' {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum' {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {t : Set X} {f : ι → X → E}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum' {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {l : Filter α} {f : ι → α → E} {c : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum' {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ θ in a..b, (∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    have hcs := continuous_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add ((hf c (Finset.mem_insert_self c s)).intervalIntegrable a b)
      (hcs.intervalIntegrable a b), ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma circleIntegrable_of_holder {g : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hgH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖g ζ - g η‖ ≤ H * ‖ζ - η‖ ^ α) :
    CircleIntegrable g 0 1 := by
  have hH0 : 0 ≤ H := by
    have := hgH 1 (by simp) (-1) (by simp)
    have hn : (0 : ℝ) < ‖(1 : ℂ) - (-1)‖ ^ α := by
      rw [show (1 : ℂ) - (-1) = 2 by ring, Complex.norm_ofNat]; positivity
    nlinarith [norm_nonneg (g 1 - g (-1))]
  have hc : ContinuousOn g (sphere 0 1) := by
    rw [Metric.continuousOn_iff]
    intro η hη ε hε
    refine ⟨(ε / (H + 1)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun ζ hζ hd ↦ ?_⟩
    rw [dist_eq_norm] at hd ⊢
    calc ‖g ζ - g η‖ ≤ (H + 1) * ‖ζ - η‖ ^ α :=
          (hgH ζ hζ η hη).trans (by gcongr; linarith)
      _ < (H + 1) * ((ε / (H + 1)) ^ (1 / α)) ^ α :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hd hα) (by linarith)
      _ = ε := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
          field_simp [(by linarith : (0 : ℝ) < H + 1).ne']
  exact hc.circleIntegrable (by norm_num)

private lemma contDiff_one_iteratedDeriv {φ : ℝ → ℂ} {κ m : ℕ} (hφ : ContDiff ℝ κ φ)
    (hm : m + 1 ≤ κ) : ContDiff ℝ 1 (iteratedDeriv m φ) := by
  have h1 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) φ := hφ.of_le (Nat.cast_le.mpr hm)
  rw [contDiff_nat_iff_iteratedDeriv] at h1
  exact contDiff_one_iff_deriv.mpr ⟨h1.2 m (by omega), by
    rw [← iteratedDeriv_succ]; exact h1.1 (m + 1) le_rfl⟩

private lemma exp_I_mul_rep_Icc {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ t ∈ Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (t : ℂ)) = ζ := by
  obtain ⟨φ, hφ⟩ := exp_arg_eq_of_mem_sphere hζ
  let q : ℤ := ⌊φ / (2 * Real.pi)⌋
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨φ - q * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · have := (le_div_iff₀ h2pi).mp (Int.floor_le (φ / (2 * Real.pi))); linarith
  · have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (φ / (2 * Real.pi))); linarith
  · rw [← hφ, show φ - q * (2 * Real.pi) = φ + (-q : ℤ) * (2 * Real.pi) by push_cast; ring]
    simpa using (periodic_exp_I_mul_comp (id : ℂ → ℂ)).int_mul (-q) φ

end Helpers

/-! ### Higher Regularity and Tangential Differentiation -/

section HigherReg

/-- For `ζ = e^{iθ}`, the tangential derivative `tangentialDeriv f (e^{iθ})` agrees with the
angular derivative `deriv (fun s : ℝ ↦ f (e^{is})) θ`. -/
theorem tangentialDeriv_comp_exp (f : ℂ → ℂ) (θ : ℝ) :
    tangentialDeriv f (Complex.exp (Complex.I * θ)) =
      deriv (fun s : ℝ ↦ f (Complex.exp (Complex.I * s))) θ := by
  rw [tangentialDeriv_def]
  have hfun : (fun t : ℝ ↦ f (Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * t))) =
      fun t : ℝ ↦ (fun s : ℝ ↦ f (Complex.exp (Complex.I * s))) (t + θ) := by
    ext t; rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, add_comm]
  rw [hfun, deriv_comp_add_const (fun s : ℝ ↦ f (Complex.exp (Complex.I * s))) θ 0, zero_add]

/-- Iterated tangential differentiation on the unit circle matches iterated angular
differentiation: `(tangentialDeriv^[m] f) (e^{iθ}) = iteratedDeriv m (fun s ↦ f (e^{is})) θ`. -/
theorem tangentialDeriv_iterate_comp_exp (f : ℂ → ℂ) (m : ℕ) (θ : ℝ) :
    (tangentialDeriv^[m] f) (Complex.exp (Complex.I * θ)) =
      iteratedDeriv m (fun s : ℝ ↦ f (Complex.exp (Complex.I * s))) θ := by
  induction m generalizing θ with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ, tangentialDeriv_comp_exp]
    congr 1; ext s; exact ih s

private lemma holder_of_contDiff_one_sphere {g : ℂ → ℂ} {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hg : ContDiff ℝ 1 (fun θ : ℝ ↦ g (Complex.exp (Complex.I * θ))))
    {M : ℝ} (hM : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖tangentialDeriv g ζ‖ ≤ M) :
    ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖g ζ - g η‖ ≤ (M * ((Real.pi / 2) * (2 : ℝ) ^ (1 - α))) * ‖ζ - η‖ ^ α := by
  intro ζ hζ η hη
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ g (Complex.exp (Complex.I * s))) :=
    (contDiff_one_iff_deriv.mp hg).1
  have hM_all : ∀ s : ℝ, ‖deriv (fun θ : ℝ ↦ g (Complex.exp (Complex.I * θ))) s‖ ≤ M := fun s ↦ by
    rw [← tangentialDeriv_comp_exp g s]; exact hM _ (exp_I_mul_mem_sphere' s)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 (by simp))
  obtain ⟨φ, hφ⟩ := exp_arg_eq_of_mem_sphere hη
  obtain ⟨ψ, hψ⟩ := exp_arg_eq_of_mem_sphere hζ
  let q : ℤ := ⌊(ψ - φ + Real.pi) / (2 * Real.pi)⌋
  let t : ℝ := ψ - φ - q * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have ht_lo : -Real.pi ≤ t := by
    have hq_le : (q : ℝ) * (2 * Real.pi) ≤ ψ - φ + Real.pi :=
      (le_div_iff₀ h2pi).mp (Int.floor_le ((ψ - φ + Real.pi) / (2 * Real.pi)))
    simp only [t]; linarith
  have ht_hi : t ≤ Real.pi := by
    have hlt : ψ - φ + Real.pi < ((q : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((ψ - φ + Real.pi) / (2 * Real.pi)))
    simp only [t]; linarith
  have hζ_eq : Complex.exp (Complex.I * ((φ + t : ℝ) : ℂ)) = ζ := by
    rw [← hψ, show φ + t = ψ + (-q : ℤ) * (2 * Real.pi) by simp only [t]; push_cast; ring]
    simpa using (periodic_exp_I_mul_comp (id : ℂ → ℂ)).int_mul (-q) ψ
  have hdist_lo : (2 / Real.pi) * |t| ≤ ‖ζ - η‖ := by
    rw [← hζ_eq, ← hφ, Complex.ofReal_add, mul_add, Complex.exp_add, ← mul_sub_one, norm_mul,
      norm_exp_I_mul', one_mul]
    exact two_div_pi_mul_abs_le_norm_exp_sub_one (abs_le.mpr ⟨ht_lo, ht_hi⟩)
  have ht_le : |t| ≤ (Real.pi / 2) * ‖ζ - η‖ := by
    calc |t| = (Real.pi / 2) * ((2 / Real.pi) * |t|) := by field_simp [Real.pi_pos.ne']
      _ ≤ (Real.pi / 2) * ‖ζ - η‖ := by gcongr
  have hlip : ‖g ζ - g η‖ ≤ M * |t| := by
    rw [← hζ_eq, ← hφ]
    simpa [add_sub_cancel_left] using Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun s : ℝ ↦ g (Complex.exp (Complex.I * s)))
      (fun s _ ↦ hdiff s) (fun s _ ↦ hM_all s) convex_univ (mem_univ φ) (mem_univ (φ + t))
  have hle2 : ‖ζ - η‖ ≤ 2 := by
    have := norm_sub_le ζ η
    rw [mem_sphere_zero_iff_norm.mp hζ, mem_sphere_zero_iff_norm.mp hη] at this; linarith
  have h1a : 0 ≤ 1 - α := by linarith
  have hpow : ‖ζ - η‖ ≤ (2 : ℝ) ^ (1 - α) * ‖ζ - η‖ ^ α := by
    by_cases h0 : ‖ζ - η‖ = 0
    · rw [h0, Real.zero_rpow hα.ne', mul_zero]
    · have hpos : 0 < ‖ζ - η‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hrp : ‖ζ - η‖ ^ (1 - α) ≤ (2 : ℝ) ^ (1 - α) := Real.rpow_le_rpow hpos.le hle2 h1a
      calc ‖ζ - η‖ = ‖ζ - η‖ ^ (1 - α) * ‖ζ - η‖ ^ α := by
            rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        _ ≤ (2 : ℝ) ^ (1 - α) * ‖ζ - η‖ ^ α := by gcongr
  calc ‖g ζ - g η‖ ≤ M * |t| := hlip
    _ ≤ M * ((Real.pi / 2) * ‖ζ - η‖) := by gcongr
    _ ≤ M * ((Real.pi / 2) * ((2 : ℝ) ^ (1 - α) * ‖ζ - η‖ ^ α)) := by gcongr
    _ = (M * ((Real.pi / 2) * (2 : ℝ) ^ (1 - α))) * ‖ζ - η‖ ^ α := by ring

private lemma exists_holder_of_contDiff_one {g : ℂ → ℂ} {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hg : ContDiff ℝ 1 (fun θ : ℝ ↦ g (Complex.exp (Complex.I * θ)))) :
    ∃ H : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖g ζ - g η‖ ≤ H * ‖ζ - η‖ ^ α := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) (contDiff_one_iff_deriv.mp hg).2.continuousOn
  refine ⟨M * ((Real.pi / 2) * (2 : ℝ) ^ (1 - α)),
    holder_of_contDiff_one_sphere hα hα1 hg (M := M) fun ζ hζ ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := exp_I_mul_rep_Icc hζ
  rw [tangentialDeriv_comp_exp]; exact hM t ht

private lemma holder_iterate_of_contDiff {f : ℂ → ℂ} {κ : ℕ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hf : ContDiff ℝ κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))))
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖(tangentialDeriv^[κ] f) ζ - (tangentialDeriv^[κ] f) η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ∀ m ≤ κ, ∃ Hm : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖(tangentialDeriv^[m] f) ζ - (tangentialDeriv^[m] f) η‖ ≤ Hm * ‖ζ - η‖ ^ α := by
  intro m hm
  by_cases hEq : m = κ
  · subst hEq; exact ⟨H, hfH⟩
  · refine exists_holder_of_contDiff_one hα hα1 ?_
    rw [show (fun θ : ℝ ↦ (tangentialDeriv^[m] f) (Complex.exp (Complex.I * θ))) =
      iteratedDeriv m (fun s : ℝ ↦ f (Complex.exp (Complex.I * s))) from
      funext (tangentialDeriv_iterate_comp_exp f m)]
    exact contDiff_one_iteratedDeriv hf (by omega)

private lemma exteriorHerglotz_mul_exp (f : ℂ → ℂ) (z : ℂ) (t : ℝ) :
    exteriorHerglotz f (z * Complex.exp (Complex.I * t)) =
      exteriorHerglotz (fun ζ ↦ f (ζ * Complex.exp (Complex.I * t))) z := by
  simp only [exteriorHerglotz_def]
  congr 1
  let integrand : ℝ → ℂ := fun θ ↦ f (Complex.exp (Complex.I * θ)) *
    ((z * Complex.exp (Complex.I * t) + Complex.exp (Complex.I * θ)) /
      (z * Complex.exp (Complex.I * t) - Complex.exp (Complex.I * θ)))
  have hper : Function.Periodic integrand (2 * Real.pi) :=
    periodic_exp_I_mul_comp fun ζ ↦ f ζ * ((z * Complex.exp (Complex.I * t) + ζ) /
      (z * Complex.exp (Complex.I * t) - ζ))
  have hshift := (hper.intervalIntegral_add_eq t 0).symm
  rw [zero_add] at hshift
  have hcomp := intervalIntegral.integral_comp_add_left integrand t (a := 0) (b := 2 * Real.pi)
  rw [add_zero] at hcomp
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), integrand θ = _
  rw [hshift, ← hcomp]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [integrand]
  rw [show Complex.exp (Complex.I * ((t + θ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * t) by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]]
  congr 1
  rw [← add_mul, ← sub_mul, mul_div_mul_right _ _ (Complex.exp_ne_zero _)]

/-- **Tangential commutation on `(Metric.closedBall 0 1)ᶜ`**: if `θ ↦ f (e^{iθ})` is `C¹`, then
`tangentialDeriv (exteriorHerglotz f) z = exteriorHerglotz (tangentialDeriv f) z` for `1 < ‖z‖`. -/
theorem tangentialDeriv_exteriorHerglotz {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))))
    {z : ℂ} (hz : 1 < ‖z‖) :
    tangentialDeriv (exteriorHerglotz f) z = exteriorHerglotz (tangentialDeriv f) z := by
  rw [tangentialDeriv_def]
  have hfun : (fun t : ℝ ↦ exteriorHerglotz f (z * Complex.exp (Complex.I * t))) =
      fun t : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Complex.exp (Complex.I * ((θ + t : ℝ) : ℂ))) *
          ((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))) := by
    ext t; rw [exteriorHerglotz_mul_exp, exteriorHerglotz_def]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [hfun]
  let φ : ℝ → ℂ := fun s ↦ f (Complex.exp (Complex.I * s))
  let K : ℝ → ℂ := fun θ ↦ (z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))
  obtain ⟨hφ_diff, hφ'_cont⟩ := contDiff_one_iff_deriv.mp hf
  have hK_cont : Continuous K :=
    (continuous_const.add continuous_exp_I_mul').div
      (continuous_const.sub continuous_exp_I_mul') fun θ h ↦ by
        have h2 : ‖z‖ = 1 := by rw [sub_eq_zero.mp h, norm_exp_I_mul']
        linarith
  obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hK_cont.continuousOn
  obtain ⟨MD, hMD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) (2 * Real.pi + 1)) hφ'_cont.continuousOn
  have hMD0 : 0 ≤ MD := le_trans (norm_nonneg _) (hMD 0 ⟨by norm_num, by linarith [Real.pi_pos]⟩)
  let F : ℝ → ℝ → ℂ := fun t θ ↦ φ (θ + t) * K θ
  let F' : ℝ → ℝ → ℂ := fun t θ ↦ deriv φ (θ + t) * K θ
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi) (x₀ := (0 : ℝ))
    (s := Ioo (-1 : ℝ) 1) (F := F) (F' := F') (bound := fun _ ↦ MD * MK)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t ↦
      ((hφ_diff.continuous.comp
        (continuous_id.add continuous_const)).mul hK_cont).aestronglyMeasurable)
    (((hφ_diff.continuous.comp (continuous_id.add continuous_const)).mul
      hK_cont).intervalIntegrable _ _)
    ((hφ'_cont.comp (continuous_id.add continuous_const)).mul hK_cont).aestronglyMeasurable
    (Eventually.of_forall fun θ hθ t ht ↦ by
      rw [uIoc_of_le (by positivity)] at hθ
      rw [norm_mul]
      exact mul_le_mul (hMD _ ⟨by linarith [hθ.1, ht.1], by linarith [hθ.2, ht.2]⟩)
        (hMK _ ⟨hθ.1.le, hθ.2⟩) (norm_nonneg _) hMD0)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ t _ ↦ by
      have h2 : HasDerivAt (fun s : ℝ ↦ φ (θ + s)) (deriv φ (θ + t)) t := by
        simpa [φ] using (hφ_diff (θ + t)).hasDerivAt.comp_const_add θ t
      simpa [F, F'] using h2.mul_const (K θ))
  rw [(hdom.2.const_mul (2 * Real.pi : ℂ)⁻¹).deriv, exteriorHerglotz_def]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [F', add_zero, K, φ, ← tangentialDeriv_comp_exp f θ]

private lemma hasDerivAt_comp_circle {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    HasDerivAt (fun t : ℝ ↦ g (z * Complex.exp (Complex.I * (t : ℂ))))
      (Complex.I * z * deriv g z) 0 := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ z * Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * z) 0 := by
    convert (hasDerivAt_exp_I_mul 0).const_mul z using 1; simp [mul_comm]
  have hg' : HasDerivAt g (deriv g z) (z * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) := by
    simpa using hg.hasDerivAt
  have h := HasDerivAt.scomp (0 : ℝ) hg' hcomp
  simpa [Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm] using h

/-- **Tangential commutation on `Metric.sphere 0 1`**: if `θ ↦ f (e^{iθ})` is `C¹` and its
angular derivative is `α`-Hölder on `Metric.sphere 0 1` (`α ∈ (0, 1)`), then
`θ ↦ exteriorHerglotzBdry f (e^{iθ})` is differentiable everywhere with derivative
`exteriorHerglotzBdry (tangentialDeriv f) (e^{iθ})`. -/
theorem tangentialDeriv_exteriorHerglotzBdry {f : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hf : ContDiff ℝ 1 (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))))
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖tangentialDeriv f ζ - tangentialDeriv f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    (∀ θ : ℝ, HasDerivAt (fun s : ℝ ↦ exteriorHerglotzBdry f (Complex.exp (Complex.I * s)))
      (exteriorHerglotzBdry (tangentialDeriv f) (Complex.exp (Complex.I * θ))) θ) ∧
      ∀ η ∈ sphere (0 : ℂ) 1,
        tangentialDeriv (exteriorHerglotzBdry f) η =
          exteriorHerglotzBdry (tangentialDeriv f) η := by
  obtain ⟨H₀, hfH₀⟩ := exists_holder_of_contDiff_one hα hα1 hf
  obtain ⟨C₀, hC₀, hnt⟩ := norm_exteriorHerglotz_sub_bdry_le hα hα1
  have hH₀0 : 0 ≤ H₀ := by
    have := hfH₀ 1 (by simp) (-1) (by simp)
    have hn : (0 : ℝ) < ‖(1 : ℂ) - (-1)‖ ^ α := by
      rw [show (1 : ℂ) - (-1) = 2 by ring, Complex.norm_ofNat]; positivity
    nlinarith [norm_nonneg (f 1 - f (-1))]
  have hH0 : 0 ≤ H := by
    have := hfH 1 (by simp) (-1) (by simp)
    have hn : (0 : ℝ) < ‖(1 : ℂ) - (-1)‖ ^ α := by
      rw [show (1 : ℂ) - (-1) = 2 by ring, Complex.norm_ofNat]; positivity
    nlinarith [norm_nonneg (tangentialDeriv f 1 - tangentialDeriv f (-1))]
  have hci_f : CircleIntegrable f 0 1 := circleIntegrable_of_holder hα hfH₀
  have hci_dt : CircleIntegrable (tangentialDeriv f) 0 1 := circleIntegrable_of_holder hα hfH
  have hcont_r : ∀ r : ℝ, 1 < r → Continuous (fun θ : ℝ ↦
      exteriorHerglotz (tangentialDeriv f) ((r : ℂ) * Complex.exp (Complex.I * θ))) := fun r hr ↦
    (differentiableOn_exteriorHerglotz hci_dt).continuousOn.comp_continuous
      (continuous_const.mul continuous_exp_I_mul') fun θ ↦ by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), norm_exp_I_mul', mul_one]
        exact hr
  have hFTC_r : ∀ r : ℝ, 1 < r → ∀ a b : ℝ,
      exteriorHerglotz f ((r : ℂ) * Complex.exp (Complex.I * b)) -
        exteriorHerglotz f ((r : ℂ) * Complex.exp (Complex.I * a)) =
      ∫ θ in a..b,
        exteriorHerglotz (tangentialDeriv f) ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
    intro r hr a b
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ ↦ exteriorHerglotz f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
      (fun θ _ ↦ ?_) ((hcont_r r hr).intervalIntegrable a b)).symm
    set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) with hz_def
    have hz1 : 1 < ‖z‖ := by
      rw [hz_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_exp_I_mul',
        mul_one]
      exact hr
    have hdiff_z : DifferentiableAt ℂ (exteriorHerglotz f) z :=
      (differentiableOn_exteriorHerglotz hci_f).differentiableAt
        (isClosed_closedBall.isOpen_compl.mem_nhds
          (by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hz1))
    have hcomp : HasDerivAt (fun s : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (s : ℂ)))
        (Complex.I * z) θ := by
      convert (hasDerivAt_exp_I_mul θ).const_mul (r : ℂ) using 1; rw [hz_def]; ring
    have hchain := HasDerivAt.scomp θ hdiff_z.hasDerivAt hcomp
    have hval : Complex.I * z * deriv (exteriorHerglotz f) z =
        exteriorHerglotz (tangentialDeriv f) z := by
      rw [← tangentialDeriv_exteriorHerglotz hf hz1, tangentialDeriv_def,
        (hasDerivAt_comp_circle hdiff_z).deriv]
    rw [← hval]
    simpa [Function.comp_def, smul_eq_mul] using hchain
  have hcont_bdry_dt : Continuous (fun θ : ℝ ↦
      exteriorHerglotzBdry (tangentialDeriv f) (Complex.exp (Complex.I * θ))) := by
    rw [show (fun θ : ℝ ↦ exteriorHerglotzBdry (tangentialDeriv f) (Complex.exp (Complex.I * θ))) =
      fun θ : ℝ ↦ exteriorHerglotzExt (tangentialDeriv f) (Complex.exp (Complex.I * θ)) by
        ext θ; rw [exteriorHerglotzExt_of_norm_le_one _ (norm_exp_I_mul' θ).le]]
    exact (continuousOn_exteriorHerglotzExt hα hα1 hfH).comp_continuous continuous_exp_I_mul'
      fun θ ↦ by rw [mem_compl_iff, mem_ball_zero_iff, not_lt, norm_exp_I_mul']
  have hFTC_bdry : ∀ a b : ℝ,
      exteriorHerglotzBdry f (Complex.exp (Complex.I * b)) -
        exteriorHerglotzBdry f (Complex.exp (Complex.I * a)) =
      ∫ θ in a..b, exteriorHerglotzBdry (tangentialDeriv f) (Complex.exp (Complex.I * θ)) := by
    intro a b
    let r : ℕ → ℝ := fun n ↦ 1 + (1 : ℝ) / ((n : ℝ) + 1)
    have hr1 : ∀ n, 1 < r n := fun n ↦ by
      simp only [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hr_sub : ∀ (n : ℕ) (θ : ℝ),
        ‖(r n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))‖ =
          1 / ((n : ℝ) + 1) := fun n θ ↦ by
      rw [show (r n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ)) =
        (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) by
        simp only [r]; push_cast; ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_exp_I_mul', mul_one]
    have hr_norm : ∀ (n : ℕ) (θ : ℝ),
        ‖(r n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r n := fun n θ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr1 n]), norm_exp_I_mul',
        mul_one]
    have hpow_zero : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) ^ α) atTop (nhds 0) := by
      have h1 := ((Real.continuous_rpow_const hα.le).tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def, Real.zero_rpow hα.ne'] using h1
    have htend_pt : ∀ θ : ℝ, Tendsto (fun n : ℕ ↦
        exteriorHerglotz f ((r n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) atTop
        (nhds (exteriorHerglotzBdry f (Complex.exp (Complex.I * (θ : ℂ))))) := fun θ ↦ by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hmul : Tendsto (fun n : ℕ ↦ C₀ * H₀ * ((1 : ℝ) / ((n : ℝ) + 1)) ^ α) atTop (nhds 0) := by
        simpa using hpow_zero.const_mul (C₀ * H₀)
      filter_upwards [(Metric.tendsto_nhds.mp hmul) ε hε] with n hn
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hn
      rw [dist_eq_norm]
      have h1 := hnt f H₀ hfH₀ _ (exp_I_mul_mem_sphere' θ) _
        (by rw [hr_norm n θ]; exact hr1 n)
        (by rw [hr_sub n θ, hr_norm n θ]; simp only [r]
            linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      rw [hr_sub n θ] at h1; exact h1.trans_lt hn
    have htend_rhs : Tendsto (fun n : ℕ ↦ ∫ θ in a..b,
        exteriorHerglotz (tangentialDeriv f) ((r n : ℂ) * Complex.exp (Complex.I * θ))) atTop
        (nhds (∫ θ in a..b,
          exteriorHerglotzBdry (tangentialDeriv f) (Complex.exp (Complex.I * θ)))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hmul : Tendsto (fun n : ℕ ↦ |b - a| * (C₀ * H * ((1 : ℝ) / ((n : ℝ) + 1)) ^ α))
          atTop (nhds 0) := by simpa using (hpow_zero.const_mul (C₀ * H)).const_mul |b - a|
      filter_upwards [(Metric.tendsto_nhds.mp hmul) ε hε] with n hn
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hn
      rw [dist_eq_norm, ← intervalIntegral.integral_sub
        ((hcont_r (r n) (hr1 n)).intervalIntegrable a b)
        (hcont_bdry_dt.intervalIntegrable a b)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (C := C₀ * H * ((1 : ℝ) / ((n : ℝ) + 1)) ^ α) fun θ _ ↦ by
          have h1 := hnt (tangentialDeriv f) H hfH _ (exp_I_mul_mem_sphere' θ) _
            (by rw [hr_norm n θ]; exact hr1 n)
            (by rw [hr_sub n θ, hr_norm n θ]; simp only [r]
                linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
          rwa [hr_sub n θ] at h1
      rw [mul_comm] at hbd; exact hbd.trans_lt hn
    have htend_lhs := (htend_pt b).sub (htend_pt a)
    rw [show (fun n : ℕ ↦ exteriorHerglotz f ((r n : ℂ) * Complex.exp (Complex.I * b)) -
        exteriorHerglotz f ((r n : ℂ) * Complex.exp (Complex.I * a))) =
        fun n ↦ ∫ θ in a..b,
          exteriorHerglotz (tangentialDeriv f) ((r n : ℂ) * Complex.exp (Complex.I * θ)) from
      funext fun n ↦ hFTC_r (r n) (hr1 n) a b] at htend_lhs
    exact tendsto_nhds_unique htend_lhs htend_rhs
  have hhasDeriv : ∀ θ : ℝ, HasDerivAt
      (fun s : ℝ ↦ exteriorHerglotzBdry f (Complex.exp (Complex.I * s)))
      (exteriorHerglotzBdry (tangentialDeriv f) (Complex.exp (Complex.I * θ))) θ := fun θ ↦ by
    rw [show (fun s : ℝ ↦ exteriorHerglotzBdry f (Complex.exp (Complex.I * s))) =
      fun s ↦ exteriorHerglotzBdry f (Complex.exp (Complex.I * (0 : ℝ))) +
        ∫ t in (0 : ℝ)..s, exteriorHerglotzBdry (tangentialDeriv f) (Complex.exp (Complex.I * t)) by
      ext s; rw [← hFTC_bdry 0 s]; ring]
    exact (intervalIntegral.integral_hasDerivAt_right (hcont_bdry_dt.intervalIntegrable 0 θ)
      (hcont_bdry_dt.stronglyMeasurableAtFilter _ _) hcont_bdry_dt.continuousAt).const_add _
  refine ⟨hhasDeriv, fun η hη ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := exp_arg_eq_of_mem_sphere hη
  rw [← hφ, tangentialDeriv_comp_exp, (hhasDeriv φ).deriv]

private lemma tangentialDeriv_of_analyticOnNhd {g : ℂ → ℂ} {U : Set ℂ}
    (hg : AnalyticOnNhd ℂ g U) {z : ℂ} (hz : z ∈ U) :
    tangentialDeriv g z = Complex.I * z * deriv g z :=
  (hasDerivAt_comp_circle (hg z hz).differentiableAt).deriv

private lemma analyticOnNhd_tangentialDeriv {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : AnalyticOnNhd ℂ g U) : AnalyticOnNhd ℂ (tangentialDeriv g) U := fun z hz ↦
  (((analyticOnNhd_const.mul analyticOnNhd_id).mul (hg.deriv_of_isOpen hU)) z hz).congr
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hz,
      fun _ hw ↦ (tangentialDeriv_of_analyticOnNhd hg hw).symm⟩)

private lemma iteratedDeriv_eq_sum_tangentialDeriv (j : ℕ) :
    ∃ c : ℕ → ℂ, ∀ {U : Set ℂ} (_hU : IsOpen U) (_h0 : (0 : ℂ) ∉ U) {g : ℂ → ℂ}
      (_hg : AnalyticOnNhd ℂ g U) {z : ℂ} (_hz : z ∈ U),
      iteratedDeriv j g z =
        z ^ (-(j : ℤ)) * ∑ m ∈ Finset.range (j + 1), c m * (tangentialDeriv^[m] g) z := by
  induction j with
  | zero => exact ⟨fun _ ↦ 1, fun _ _ _ _ ↦ by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    let d : ℕ → ℂ := fun m ↦
      (if m ≤ j then (-(j : ℤ) : ℂ) * c m else 0) +
      (if 1 ≤ m then (-Complex.I) * c (m - 1) else 0)
    refine ⟨d, fun {U} hU h0 {g} hg {z} hz ↦ ?_⟩
    have hana_it : ∀ m : ℕ, AnalyticOnNhd ℂ (tangentialDeriv^[m] g) U := fun m ↦ by
      induction m with
      | zero => simpa using hg
      | succ m ihm => rw [Function.iterate_succ']; exact analyticOnNhd_tangentialDeriv hU ihm
    have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hz)
    have hprod := (hasDerivAt_zpow (-(j : ℤ)) z (Or.inl hz0)).mul
      (HasDerivAt.fun_sum (u := Finset.range (j + 1)) fun m _ ↦
        ((hana_it m z hz).differentiableAt.hasDerivAt).const_mul (c m))
    have hprod' : HasDerivAt
        (fun w ↦ w ^ (-(j : ℤ)) * ∑ m ∈ Finset.range (j + 1), c m * (tangentialDeriv^[m] g) w)
        ((-(j : ℤ) : ℂ) * z ^ (-(j : ℤ) - 1) *
            ∑ m ∈ Finset.range (j + 1), c m * (tangentialDeriv^[m] g) z +
          z ^ (-(j : ℤ)) *
            ∑ m ∈ Finset.range (j + 1), c m * deriv (tangentialDeriv^[m] g) z) z := by
      convert hprod using 1; simp
    have hev : iteratedDeriv j g =ᶠ[nhds z]
        fun w ↦ w ^ (-(j : ℤ)) * ∑ m ∈ Finset.range (j + 1), c m * (tangentialDeriv^[m] g) w :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hz, fun _ hw ↦ hc hU h0 hg hw⟩
    rw [iteratedDeriv_succ, hev.deriv_eq, hprod'.deriv]
    have hdt_eq : ∀ m, deriv (tangentialDeriv^[m] g) z =
        (-Complex.I) * z⁻¹ * (tangentialDeriv^[m + 1] g) z := fun m ↦ by
      rw [Function.iterate_succ_apply', tangentialDeriv_of_analyticOnNhd (hana_it m) hz,
        show (-Complex.I) * z⁻¹ * (Complex.I * z * deriv (tangentialDeriv^[m] g) z) =
          (-(Complex.I * Complex.I)) * (z⁻¹ * z) * deriv (tangentialDeriv^[m] g) z by ring,
        Complex.I_mul_I, neg_neg, inv_mul_cancel₀ hz0, one_mul, one_mul]
    simp_rw [hdt_eq]
    have hexp1 : z ^ (-(j : ℤ) - 1) = z ^ (-((j + 1 : ℕ) : ℤ)) := by push_cast; ring_nf
    have hexp2 : z ^ (-(j : ℤ)) * z⁻¹ = z ^ (-((j + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hz0]; push_cast; ring_nf
    rw [hexp1, show (-(j : ℤ) : ℂ) * z ^ (-((j + 1 : ℕ) : ℤ)) *
        (∑ m ∈ Finset.range (j + 1), c m * (tangentialDeriv^[m] g) z) =
        z ^ (-((j + 1 : ℕ) : ℤ)) *
          ∑ m ∈ Finset.range (j + 1), (-(j : ℤ) : ℂ) * c m * (tangentialDeriv^[m] g) z by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring,
      show z ^ (-(j : ℤ)) * ∑ m ∈ Finset.range (j + 1),
        c m * ((-Complex.I) * z⁻¹ * (tangentialDeriv^[m + 1] g) z) =
        z ^ (-((j + 1 : ℕ) : ℤ)) *
          ∑ m ∈ Finset.range (j + 1), (-Complex.I) * c m * (tangentialDeriv^[m + 1] g) z by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by rw [← hexp2]; ring,
      ← mul_add]
    congr 1
    simp_rw [d, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ (n := j + 1), ite_eq_right (by omega), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    · rw [Finset.sum_range_succ' (n := j + 1), ite_eq_right (by omega), zero_mul, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [ite_eq_left (by omega : 1 ≤ m + 1), Nat.add_sub_cancel]

private lemma tangentialDeriv_iterate_exteriorHerglotz {f : ℂ → ℂ} {κ : ℕ}
    (hf : ContDiff ℝ κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)))) :
    ∀ m ≤ κ, ∀ z : ℂ, 1 < ‖z‖ →
      (tangentialDeriv^[m] (exteriorHerglotz f)) z =
        exteriorHerglotz (tangentialDeriv^[m] f) z := by
  intro m hm
  induction m with
  | zero => intro z _; simp
  | succ m ih =>
    intro z hz
    have hmem : z * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) ∈ (closedBall (0 : ℂ) 1)ᶜ := by
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        mem_compl_iff, mem_closedBall_zero_iff, not_le]
      exact hz
    have htd_eq : tangentialDeriv (tangentialDeriv^[m] (exteriorHerglotz f)) z =
        tangentialDeriv (exteriorHerglotz (tangentialDeriv^[m] f)) z := by
      simp only [tangentialDeriv_def]
      refine Filter.EventuallyEq.deriv_eq ?_
      have hcont : Continuous (fun t : ℝ ↦ z * Complex.exp (Complex.I * (t : ℂ))) :=
        continuous_const.mul continuous_exp_I_mul'
      have hnhds := (hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (isClosed_closedBall.isOpen_compl.mem_nhds hmem)
      filter_upwards [hnhds] with t ht
      rw [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, not_le] at ht
      exact ih (Nat.le_of_succ_le hm) _ ht
    rw [Function.iterate_succ_apply', htd_eq, Function.iterate_succ_apply']
    refine tangentialDeriv_exteriorHerglotz ?_ hz
    rw [show (fun θ : ℝ ↦ (tangentialDeriv^[m] f) (Complex.exp (Complex.I * θ))) =
      iteratedDeriv m (fun s : ℝ ↦ f (Complex.exp (Complex.I * s))) from
      funext (tangentialDeriv_iterate_comp_exp f m)]
    exact contDiff_one_iteratedDeriv hf hm

/-- **Continuous extension of higher complex derivatives** (`app:herglotz`): if `f` has `C^κ`
angular restriction with `α`-Hölder `κ`-th tangential derivative (`α ∈ (0, 1)`), then for every
`0 ≤ j ≤ κ`, the `j`-th complex derivative `iteratedDeriv j (exteriorHerglotz f)` extends
continuously to `(Metric.ball 0 1)ᶜ`. -/
theorem exists_continuousOn_iteratedDeriv_exteriorHerglotz {f : ℂ → ℂ} {κ : ℕ} {α H : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (hf : ContDiff ℝ κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))))
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖(tangentialDeriv^[κ] f) ζ - (tangentialDeriv^[κ] f) η‖ ≤ H * ‖ζ - η‖ ^ α)
    {j : ℕ} (hj : j ≤ κ) :
    ∃ F : ℂ → ℂ, ContinuousOn F (ball (0 : ℂ) 1)ᶜ ∧
      ∀ z : ℂ, 1 < ‖z‖ → F z = iteratedDeriv j (exteriorHerglotz f) z := by
  obtain ⟨c, hc⟩ := iteratedDeriv_eq_sum_tangentialDeriv j
  refine ⟨fun z ↦ z ^ (-(j : ℤ)) * ∑ m ∈ Finset.range (j + 1),
      c m * exteriorHerglotzExt (tangentialDeriv^[m] f) z, ?_, ?_⟩
  · refine (continuousOn_id.zpow₀ _ fun z hz ↦ Or.inl (by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
      exact norm_pos_iff.mp (by dsimp only [id]; linarith))).mul
      (continuousOn_sum' _ fun m hm ↦ ?_)
    obtain ⟨Hm, hHm⟩ := holder_iterate_of_contDiff hα hα1 hf hfH m
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hj)
    exact continuousOn_const.mul (continuousOn_exteriorHerglotzExt hα hα1 hHm)
  · intro z hz
    have hci : CircleIntegrable f 0 1 :=
      (hf.continuous.intervalIntegrable 0 (2 * Real.pi)).congr fun _ _ ↦ by
        simp [circleMap, mul_comm]
    rw [hc isClosed_closedBall.isOpen_compl (by simp) (analyticOnNhd_exteriorHerglotz hci)
      (by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hz)]
    dsimp only
    congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [exteriorHerglotzExt_of_one_lt_norm _ hz, tangentialDeriv_iterate_exteriorHerglotz hf m
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hj) z hz]

/-- **Higher `C^{κ, α}` boundary regularity and uniform operator bound** (`eq:herglotz-estimate0`):
for `κ : ℕ` and `α ∈ (0, 1)`, there exists `C > 0` depending only on `κ` and `α` such that for any
`f` with `ContDiff ℝ κ (fun θ ↦ f (e^{iθ}))` satisfying `‖D_τ^s f(ζ)‖ ≤ M s` for `s ≤ κ` and
`‖D_τ^κ f(ζ) - D_τ^κ f(η)‖ ≤ H ‖ζ - η‖^α`, `exteriorHerglotzBdry f` has `ContDiff ℝ κ` angular
restriction, commutes with `D_τ^j` (`j ≤ κ`), and satisfies the `C^{κ, α}` norm bound with
constant `C`. -/
theorem exteriorHerglotzBdry_higher_holder (κ : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : ℂ → ℂ) (M : ℕ → ℝ) (H : ℝ),
      ContDiff ℝ κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) →
      (∀ s ≤ κ, ∀ ζ ∈ sphere (0 : ℂ) 1, ‖(tangentialDeriv^[s] f) ζ‖ ≤ M s) →
      (∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
        ‖(tangentialDeriv^[κ] f) ζ - (tangentialDeriv^[κ] f) η‖ ≤ H * ‖ζ - η‖ ^ α) →
      ContDiff ℝ κ (fun θ : ℝ ↦ exteriorHerglotzBdry f (Complex.exp (Complex.I * θ))) ∧
      (∀ j ≤ κ, ∀ η ∈ sphere (0 : ℂ) 1,
        (tangentialDeriv^[j] (exteriorHerglotzBdry f)) η =
          exteriorHerglotzBdry (tangentialDeriv^[j] f) η) ∧
      (∀ s ≤ κ, ∀ η ∈ sphere (0 : ℂ) 1,
        ‖(tangentialDeriv^[s] (exteriorHerglotzBdry f)) η‖ ≤
          C * ((∑ j ∈ Finset.range (κ + 1), M j) + H)) ∧
      (∀ η ∈ sphere (0 : ℂ) 1, ∀ μ ∈ sphere (0 : ℂ) 1,
        ‖(tangentialDeriv^[κ] (exteriorHerglotzBdry f)) η -
          (tangentialDeriv^[κ] (exteriorHerglotzBdry f)) μ‖ ≤
          C * ((∑ j ∈ Finset.range (κ + 1), M j) + H) * ‖η - μ‖ ^ α) := by
  obtain ⟨C₁, hC₁, hsup⟩ := norm_exteriorHerglotzBdry_le hα hα1
  obtain ⟨C₂, hC₂, hhol⟩ := norm_exteriorHerglotzBdry_sub_le hα hα1
  let L : ℝ := (Real.pi / 2) * (2 : ℝ) ^ (1 - α)
  let C : ℝ := max (max 1 (C₁ * max 1 L)) C₂
  have hCpos : 0 < C :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_max_left _ _)
  refine ⟨C, hCpos, fun f M H hf hM hfH ↦ ?_⟩
  have hM0 : ∀ s ≤ κ, 0 ≤ M s := fun s hs ↦ le_trans (norm_nonneg _) (hM s hs 1 (by simp))
  have hH0 : 0 ≤ H := by
    have := hfH 1 (by simp) (-1) (by simp)
    have hn : (0 : ℝ) < ‖(1 : ℂ) - (-1)‖ ^ α := by
      rw [show (1 : ℂ) - (-1) = 2 by ring, Complex.norm_ofNat]; positivity
    nlinarith [norm_nonneg ((tangentialDeriv^[κ] f) 1 - (tangentialDeriv^[κ] f) (-1))]
  have hsumM0 : 0 ≤ ∑ j ∈ Finset.range (κ + 1), M j :=
    Finset.sum_nonneg fun j hj ↦ hM0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hfj1 : ∀ m : ℕ, m + 1 ≤ κ →
      ContDiff ℝ 1 (fun θ : ℝ ↦ (tangentialDeriv^[m] f) (Complex.exp (Complex.I * θ))) :=
    fun m hm ↦ by
      rw [show (fun θ : ℝ ↦ (tangentialDeriv^[m] f) (Complex.exp (Complex.I * θ))) =
        iteratedDeriv m (fun s : ℝ ↦ f (Complex.exp (Complex.I * s))) from
        funext (tangentialDeriv_iterate_comp_exp f m)]
      exact contDiff_one_iteratedDeriv hf hm
  have hcont_m : ∀ m ≤ κ, Continuous
      (fun s : ℝ ↦ exteriorHerglotzBdry (tangentialDeriv^[m] f) (Complex.exp (Complex.I * s))) :=
    fun m hm ↦ by
      obtain ⟨Hm, hHm⟩ := holder_iterate_of_contDiff hα hα1 hf hfH m hm
      rw [show (fun s : ℝ ↦
          exteriorHerglotzBdry (tangentialDeriv^[m] f) (Complex.exp (Complex.I * s))) =
        fun s : ℝ ↦ exteriorHerglotzExt (tangentialDeriv^[m] f) (Complex.exp (Complex.I * s)) by
        ext s; rw [exteriorHerglotzExt_of_norm_le_one _ (norm_exp_I_mul' s).le]]
      exact (continuousOn_exteriorHerglotzExt hα hα1 hHm).comp_continuous continuous_exp_I_mul'
        fun s ↦ by rw [mem_compl_iff, mem_ball_zero_iff, not_lt, norm_exp_I_mul']
  have hdiff_m : ∀ m : ℕ, m + 1 ≤ κ → ∀ θ : ℝ, HasDerivAt
      (fun s : ℝ ↦ exteriorHerglotzBdry (tangentialDeriv^[m] f) (Complex.exp (Complex.I * s)))
      (exteriorHerglotzBdry (tangentialDeriv^[m + 1] f) (Complex.exp (Complex.I * θ))) θ :=
    fun m hm θ ↦ by
      obtain ⟨Hm1, hHm1⟩ := holder_iterate_of_contDiff hα hα1 hf hfH (m + 1) hm
      rw [Function.iterate_succ_apply']
      exact (tangentialDeriv_exteriorHerglotzBdry hα hα1 (hfj1 m hm)
        (by simpa [Function.iterate_succ_apply'] using hHm1)).1 θ
  have heq_it : ∀ j ≤ κ, ∀ θ : ℝ,
      iteratedDeriv j (fun s : ℝ ↦ exteriorHerglotzBdry f (Complex.exp (Complex.I * s))) θ =
        exteriorHerglotzBdry (tangentialDeriv^[j] f) (Complex.exp (Complex.I * θ)) := by
    intro j hj
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro θ
      rw [iteratedDeriv_succ, show iteratedDeriv j
          (fun s : ℝ ↦ exteriorHerglotzBdry f (Complex.exp (Complex.I * s))) =
        fun s : ℝ ↦ exteriorHerglotzBdry (tangentialDeriv^[j] f) (Complex.exp (Complex.I * s)) from
        funext (ih (Nat.le_of_succ_le hj)), (hdiff_m j hj θ).deriv]
  have hCD : ContDiff ℝ κ (fun θ : ℝ ↦ exteriorHerglotzBdry f (Complex.exp (Complex.I * θ))) := by
    refine contDiff_nat_iff_iteratedDeriv.mpr ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · rw [funext (heq_it m hm)]; exact hcont_m m hm
    · rw [funext (heq_it m hm.le)]; exact fun θ ↦ (hdiff_m m hm θ).differentiableAt
  have hcomm : ∀ j ≤ κ, ∀ η ∈ sphere (0 : ℂ) 1,
      (tangentialDeriv^[j] (exteriorHerglotzBdry f)) η =
        exteriorHerglotzBdry (tangentialDeriv^[j] f) η := fun j hj η hη ↦ by
    obtain ⟨φ, hφ⟩ := exp_arg_eq_of_mem_sphere hη
    rw [← hφ, tangentialDeriv_iterate_comp_exp, heq_it j hj φ]
  refine ⟨hCD, hcomm, ?_, ?_⟩
  · intro s hs η hη
    rw [hcomm s hs η hη]
    have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    by_cases hEq : s = κ
    · have hMs_le : M κ ≤ ∑ j ∈ Finset.range (κ + 1), M j :=
        Finset.single_le_sum (fun j hj ↦ hM0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.lt_succ_self κ))
      have h1 := hsup (tangentialDeriv^[κ] f) H (M κ) hfH (hM κ le_rfl) η hη
      have hCC1 : C₁ ≤ C :=
        (le_mul_of_one_le_right hC₁.le (le_max_left 1 L)).trans
          ((le_max_right 1 _).trans (le_max_left _ _))
      rw [hEq]
      nlinarith [hM0 κ le_rfl]
    · have hs1 : s + 1 ≤ κ := by omega
      have hHs := holder_of_contDiff_one_sphere hα hα1 (hfj1 s hs1)
        (by simpa [Function.iterate_succ_apply'] using hM (s + 1) hs1)
      have h1 := hsup (tangentialDeriv^[s] f) (M (s + 1) * L) (M s) hHs (hM s hs) η hη
      have hpair : M s + M (s + 1) ≤ ∑ j ∈ Finset.range (κ + 1), M j := by
        have hsub : ({s, s + 1} : Finset ℕ) ⊆ Finset.range (κ + 1) := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]; omega
        simpa [Finset.sum_pair (by omega : s ≠ s + 1)] using
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun j hj _ ↦ hM0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      have hCL : C₁ * L ≤ C :=
        (mul_le_mul_of_nonneg_left (le_max_right 1 L) hC₁.le).trans
          ((le_max_right 1 _).trans (le_max_left _ _))
      nlinarith [hM0 s hs, hM0 (s + 1) hs1]
  · intro η hη μ hμ
    rw [hcomm κ le_rfl η hη, hcomm κ le_rfl μ hμ]
    have h1 := hhol (tangentialDeriv^[κ] f) H hfH η hη μ hμ
    have hC2 : C₂ ≤ C := le_max_right _ _
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))

end HigherReg

/-! ### Interior Herglotz Counterpart on `Metric.ball 0 1` -/

section Interior

/-- For `z ≠ 0`, the interior Herglotz transform of `f` at `z` equals the exterior Herglotz
transform of `ζ ↦ f ζ⁻¹` at `z⁻¹`. -/
theorem interiorHerglotz_eq_exteriorHerglotz_inv (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    interiorHerglotz f z = exteriorHerglotz (fun ζ ↦ f ζ⁻¹) z⁻¹ := by
  rw [interiorHerglotz_def, exteriorHerglotz_def]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)) *
      ((Complex.exp (Complex.I * θ) + z) / (Complex.exp (Complex.I * θ) - z)))
    (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  rw [sub_zero, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * θ))⁻¹ by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, one_div]]
  congr 1
  set ζ : ℂ := Complex.exp (Complex.I * θ)
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  by_cases hEq : ζ⁻¹ = z
  · simp [hEq, show z⁻¹ = ζ by rw [← hEq, inv_inv]]
  · have h1 : ζ⁻¹ - z ≠ 0 := sub_ne_zero.mpr hEq
    have h2 : z⁻¹ - ζ ≠ 0 := fun h ↦ hEq (by rw [← sub_eq_zero.mp h, inv_inv])
    field_simp [hz, hζ0, h1, h2]

/-- For `η ∈ Metric.sphere 0 1`, `interiorHerglotzBdry f η` equals
`exteriorHerglotzBdry (fun ζ ↦ f ζ⁻¹) η⁻¹`. -/
theorem interiorHerglotzBdry_eq_exteriorHerglotzBdry_inv (f : ℂ → ℂ) {η : ℂ}
    (hη : η ∈ sphere (0 : ℂ) 1) :
    interiorHerglotzBdry f η = exteriorHerglotzBdry (fun ζ ↦ f ζ⁻¹) η⁻¹ := by
  have hη0 : η ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hη]; exact zero_lt_one)
  rw [interiorHerglotzBdry_def, exteriorHerglotzBdry_def, inv_inv]
  congr 2
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ (f (Complex.exp (Complex.I * θ)) - f η) *
      ((Complex.exp (Complex.I * θ) + η) / (Complex.exp (Complex.I * θ) - η)))
    (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  rw [sub_zero, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * θ))⁻¹ by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, one_div]]
  congr 1
  set ζ : ℂ := Complex.exp (Complex.I * θ)
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  by_cases hEq : ζ⁻¹ = η
  · simp [hEq, show η⁻¹ = ζ by rw [← hEq, inv_inv]]
  · have h1 : ζ⁻¹ - η ≠ 0 := sub_ne_zero.mpr hEq
    have h2 : η⁻¹ - ζ ≠ 0 := fun h ↦ hEq (by rw [← sub_eq_zero.mp h, inv_inv])
    field_simp [hη0, hζ0, h1, h2]

/-- The interior Herglotz transform of a circle-integrable function is complex differentiable on
`Metric.ball 0 1`. -/
theorem differentiableOn_interiorHerglotz {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1) :
    DifferentiableOn ℂ (interiorHerglotz f) (ball (0 : ℂ) 1) := by
  rw [funext (interiorHerglotz_eq_circleAverage f)]
  refine (differentiableOn_circleAverage_herglotzRieszKernel_smul hf).mono fun z hz hzs ↦ ?_
  rw [mem_ball_zero_iff] at hz; rw [abs_one, mem_sphere_zero_iff_norm] at hzs; linarith

/-- The interior Herglotz transform of a circle-integrable function is analytic on
`Metric.ball 0 1`. -/
theorem analyticOnNhd_interiorHerglotz {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1) :
    AnalyticOnNhd ℂ (interiorHerglotz f) (ball (0 : ℂ) 1) :=
  (differentiableOn_interiorHerglotz hf).analyticOnNhd isOpen_ball

private lemma norm_inv_sub_inv_sphere {ζ η : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hη : η ∈ sphere (0 : ℂ) 1) : ‖ζ⁻¹ - η⁻¹‖ = ‖ζ - η‖ := by
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact zero_lt_one)
  have hη0 : η ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hη]; exact zero_lt_one)
  rw [show ζ⁻¹ - η⁻¹ = (η - ζ) / (ζ * η) by field_simp [hζ0, hη0], norm_div, norm_mul,
    norm_sub_rev, mem_sphere_zero_iff_norm.mp hζ, mem_sphere_zero_iff_norm.mp hη, mul_one, div_one]

private lemma inv_mem_sphere {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) : ζ⁻¹ ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_inv, mem_sphere_zero_iff_norm.mp hζ, inv_one]

private lemma holder_comp_inv_sphere {f : ℂ → ℂ} {α H : ℝ}
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ⁻¹ - f η⁻¹‖ ≤ H * ‖ζ - η‖ ^ α :=
  fun ζ hζ η hη ↦ by
    simpa [norm_inv_sub_inv_sphere hζ hη] using hfH ζ⁻¹ (inv_mem_sphere hζ) η⁻¹ (inv_mem_sphere hη)

private lemma continuousWithinAt_of_sdiff_zero {F G : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hzne : z ≠ 0)
    (hG : ContinuousOn G (closedBall (0 : ℂ) 1 \ {0}))
    (hEq : Set.EqOn F G (closedBall (0 : ℂ) 1 \ {0})) :
    ContinuousWithinAt F (closedBall (0 : ℂ) 1) z := by
  have hmem : z ∈ closedBall (0 : ℂ) 1 \ {0} := ⟨hz, hzne⟩
  have hcw : ContinuousWithinAt F (closedBall (0 : ℂ) 1 \ {0}) z :=
    (hG z hmem).congr (fun w hw ↦ hEq hw) (hEq hmem)
  rwa [ContinuousWithinAt, hzne.nhdsWithin_sdiff_singleton] at hcw

/-- **Continuous extension of the interior Herglotz transform**: for `α ∈ (0, 1)` and `α`-Hölder
`f` on `Metric.sphere 0 1`, `interiorHerglotzExt f` is continuous on `Metric.closedBall 0 1`. -/
theorem continuousOn_interiorHerglotzExt {f : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ContinuousOn (interiorHerglotzExt f) (closedBall (0 : ℂ) 1) := by
  intro z hz
  by_cases hz0 : ‖z‖ < 1
  · have hmem : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz0
    have hdiff :=
      (differentiableOn_interiorHerglotz (circleIntegrable_of_holder hα hfH)).differentiableAt
        (isOpen_ball.mem_nhds hmem)
    refine (hdiff.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [isOpen_ball.mem_nhds hmem] with w hw
    exact (interiorHerglotzExt_of_norm_lt_one f (mem_ball_zero_iff.mp hw)).symm
  · have hzn : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hz) (not_lt.mp hz0)
    refine continuousWithinAt_of_sdiff_zero hz (norm_pos_iff.mp (by linarith))
      ((continuousOn_exteriorHerglotzExt hα hα1 (holder_comp_inv_sphere hfH)).comp
        (continuousOn_inv₀.mono fun _ hw ↦ hw.2) fun w hw ↦ by
          rw [mem_compl_iff, mem_ball_zero_iff, not_lt, norm_inv]
          exact (one_le_inv₀ (norm_pos_iff.mpr hw.2)).mpr (mem_closedBall_zero_iff.mp hw.1))
      fun w hw ↦ ?_
    change interiorHerglotzExt f w = exteriorHerglotzExt (fun ζ ↦ f ζ⁻¹) w⁻¹
    rcases (mem_closedBall_zero_iff.mp hw.1).lt_or_eq with hwlt | hweq
    · rw [interiorHerglotzExt_of_norm_lt_one f hwlt, exteriorHerglotzExt_of_one_lt_norm _
        (by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hw.2)).mpr hwlt),
        interiorHerglotz_eq_exteriorHerglotz_inv f hw.2]
    · rw [interiorHerglotzExt_of_one_le_norm f hweq.ge,
        exteriorHerglotzExt_of_norm_le_one _ (by rw [norm_inv, hweq, inv_one]),
        interiorHerglotzBdry_eq_exteriorHerglotzBdry_inv f (mem_sphere_zero_iff_norm.mpr hweq)]

/-- **Real-part recovery for the interior Herglotz transform**: if `f` is real-valued and `α`-Hölder
on `Metric.sphere 0 1`, then `(interiorHerglotzBdry f η).re = (f η).re` on `Metric.sphere 0 1`. -/
theorem re_interiorHerglotzBdry_eq {f : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hfR : ∀ ζ ∈ sphere (0 : ℂ) 1, (f ζ).im = 0) {η : ℂ} (hη : η ∈ sphere (0 : ℂ) 1) :
    (interiorHerglotzBdry f η).re = (f η).re := by
  rw [interiorHerglotzBdry_eq_exteriorHerglotzBdry_inv f hη]
  simpa [inv_inv] using re_exteriorHerglotzBdry_eq hα hα1 (holder_comp_inv_sphere hfH)
    (fun _ hζ ↦ hfR _ (inv_mem_sphere hζ)) (inv_mem_sphere hη)

private lemma tangentialDeriv_comp_inv_sphere (f : ℂ → ℂ) (m : ℕ) (θ : ℝ) :
    (tangentialDeriv^[m] (fun ζ ↦ f ζ⁻¹)) (Complex.exp (Complex.I * θ)) =
      (-1 : ℂ) ^ m * (tangentialDeriv^[m] f) (Complex.exp (Complex.I * (-θ : ℝ))) := by
  rw [tangentialDeriv_iterate_comp_exp, tangentialDeriv_iterate_comp_exp]
  let φ : ℝ → ℂ := fun t ↦ f (Complex.exp (Complex.I * t))
  have hfun : (fun s : ℝ ↦ f (Complex.exp (Complex.I * s))⁻¹) = fun s ↦ φ (-s) := by
    ext s; simp only [φ]; rw [← Complex.exp_neg]; congr 2; push_cast; ring
  rw [hfun, iteratedDeriv_comp_neg m φ θ]
  simp [φ, Complex.real_smul]

private lemma tangentialDeriv_interiorHerglotz {f : ℂ → ℂ}
    (hf : ContDiff ℝ 1 (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))))
    {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    tangentialDeriv (interiorHerglotz f) z = interiorHerglotz (tangentialDeriv f) z := by
  have hinv_cd : ContDiff ℝ 1 (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))⁻¹) := by
    rw [show (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))⁻¹) =
      fun θ ↦ (fun s : ℝ ↦ f (Complex.exp (Complex.I * s))) (-θ) by
      ext θ; rw [← Complex.exp_neg]; congr 2; push_cast; ring]
    exact hf.comp contDiff_neg
  have hzinv : 1 < ‖z⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hz
  let χ : ℝ → ℂ := fun s ↦ exteriorHerglotz (fun ζ ↦ f ζ⁻¹) (z⁻¹ * Complex.exp (Complex.I * s))
  have h1 : tangentialDeriv (interiorHerglotz f) z =
      -tangentialDeriv (exteriorHerglotz (fun ζ ↦ f ζ⁻¹)) z⁻¹ := by
    rw [tangentialDeriv_def, tangentialDeriv_def,
      show (fun t : ℝ ↦ interiorHerglotz f (z * Complex.exp (Complex.I * t))) = fun t ↦ χ (-t) by
        ext t
        simp only [χ]
        rw [interiorHerglotz_eq_exteriorHerglotz_inv f (mul_ne_zero hz0 (Complex.exp_ne_zero _)),
          mul_inv, ← Complex.exp_neg]; congr 3; push_cast; ring,
      deriv_comp_neg (f := χ), neg_zero]
  rw [h1, tangentialDeriv_exteriorHerglotz hinv_cd hzinv,
    interiorHerglotz_eq_exteriorHerglotz_inv _ hz0, neg_eq_neg_one_mul, ← exteriorHerglotz_smul]
  simp only [exteriorHerglotz_def]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have h2 := tangentialDeriv_comp_inv_sphere f 1 θ
  simp only [Function.iterate_one, pow_one, neg_one_mul] at h2
  rw [show Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) = (Complex.exp (Complex.I * θ))⁻¹ by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring] at h2
  rw [h2]; ring

/-- **Continuous extension of higher complex derivatives of `interiorHerglotz`**: if `f` has `C^κ`
angular restriction with `α`-Hölder `κ`-th tangential derivative (`α ∈ (0, 1)`), then for every
`0 ≤ j ≤ κ`, `iteratedDeriv j (interiorHerglotz f)` extends continuously to
`Metric.closedBall 0 1`. -/
theorem exists_continuousOn_iteratedDeriv_interiorHerglotz {f : ℂ → ℂ} {κ : ℕ} {α H : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (hf : ContDiff ℝ κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))))
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖(tangentialDeriv^[κ] f) ζ - (tangentialDeriv^[κ] f) η‖ ≤ H * ‖ζ - η‖ ^ α)
    {j : ℕ} (hj : j ≤ κ) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall (0 : ℂ) 1) ∧
      ∀ z : ℂ, ‖z‖ < 1 → F z = iteratedDeriv j (interiorHerglotz f) z := by
  have hci : CircleIntegrable f 0 1 :=
    (hf.continuous.intervalIntegrable 0 (2 * Real.pi)).congr fun _ _ ↦ by simp [circleMap, mul_comm]
  have hana_ball := analyticOnNhd_interiorHerglotz hci
  have hana_it : ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k (interiorHerglotz f)) (ball (0 : ℂ) 1) :=
    fun k ↦ by
      induction k with
      | zero => simpa using hana_ball
      | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv_of_isOpen isOpen_ball
  obtain ⟨c, hc⟩ := iteratedDeriv_eq_sum_tangentialDeriv j
  let G : ℂ → ℂ := fun z ↦ z ^ (-(j : ℤ)) * ∑ m ∈ Finset.range (j + 1),
    c m * interiorHerglotzExt (tangentialDeriv^[m] f) z
  have htd_it : ∀ m ≤ κ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
      (tangentialDeriv^[m] (interiorHerglotz f)) z =
        interiorHerglotz (tangentialDeriv^[m] f) z := by
    intro m hm
    induction m with
    | zero => intro _ _ _; simp
    | succ m ih =>
      intro z hz0 hz
      have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
      have hmem : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨mem_ball_zero_iff.mpr hz, hz0⟩
      have htd_eq : tangentialDeriv (tangentialDeriv^[m] (interiorHerglotz f)) z =
          tangentialDeriv (interiorHerglotz (tangentialDeriv^[m] f)) z := by
        simp only [tangentialDeriv_def]
        refine Filter.EventuallyEq.deriv_eq ?_
        have hcont : Continuous (fun t : ℝ ↦ z * Complex.exp (Complex.I * (t : ℂ))) :=
          continuous_const.mul continuous_exp_I_mul'
        have hnhds := (hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
          (hopen.mem_nhds (by simpa using hmem))
        filter_upwards [hnhds] with t ht
        exact ih (Nat.le_of_succ_le hm) _ ht.2 (mem_ball_zero_iff.mp ht.1)
      rw [Function.iterate_succ_apply', htd_eq, Function.iterate_succ_apply']
      refine tangentialDeriv_interiorHerglotz ?_ hz0 hz
      rw [show (fun θ : ℝ ↦ (tangentialDeriv^[m] f) (Complex.exp (Complex.I * θ))) =
        iteratedDeriv m (fun s : ℝ ↦ f (Complex.exp (Complex.I * s))) from
        funext (tangentialDeriv_iterate_comp_exp f m)]
      exact contDiff_one_iteratedDeriv hf hm
  have hG_eq : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → G z = iteratedDeriv j (interiorHerglotz f) z := by
    intro z hz0 hz
    rw [hc (isOpen_ball.sdiff isClosed_singleton) (fun h ↦ h.2 rfl)
      (hana_ball.mono fun _ hw ↦ hw.1) ⟨mem_ball_zero_iff.mpr hz, hz0⟩]
    simp only [G]
    congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [interiorHerglotzExt_of_norm_lt_one _ hz,
      htd_it m ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hj) z hz0 hz]
  let F : ℂ → ℂ := fun z ↦ if ‖z‖ < 1 then iteratedDeriv j (interiorHerglotz f) z else G z
  refine ⟨F, fun z hz ↦ ?_, fun z hz ↦ ite_eq_left hz⟩
  by_cases hzlt : ‖z‖ < 1
  · have hmem : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hzlt
    refine ((hana_it j z hmem).continuousAt.congr ?_).continuousWithinAt
    filter_upwards [isOpen_ball.mem_nhds hmem] with w hw
    exact (ite_eq_left (mem_ball_zero_iff.mp hw)).symm
  · have hzn : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hz) (not_lt.mp hzlt)
    have hG_cont : ContinuousOn G (closedBall (0 : ℂ) 1 \ {0}) := by
      refine (continuousOn_id.zpow₀ _ fun _ (hw : _ ∈ closedBall (0 : ℂ) 1 \ {0}) ↦
        Or.inl hw.2).mul (continuousOn_sum' _ fun m hm ↦ ?_)
      obtain ⟨Hm, hHm⟩ := holder_iterate_of_contDiff hα hα1 hf hfH m
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hj)
      exact continuousOn_const.mul
        ((continuousOn_interiorHerglotzExt hα hα1 hHm).mono fun _ hw ↦ hw.1)
    refine continuousWithinAt_of_sdiff_zero hz (norm_pos_iff.mp (by linarith)) hG_cont
      fun w hw ↦ ?_
    by_cases hlt : ‖w‖ < 1
    · simp only [F, ite_eq_left hlt]; exact (hG_eq w hw.2 hlt).symm
    · simp only [F, ite_eq_right hlt]

/-- **Higher `C^{κ, α}` boundary regularity for `interiorHerglotzBdry`**: the exact counterpart of
`exteriorHerglotzBdry_higher_holder` on `Metric.sphere 0 1`. -/
theorem interiorHerglotzBdry_higher_holder (κ : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : ℂ → ℂ) (M : ℕ → ℝ) (H : ℝ),
      ContDiff ℝ κ (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) →
      (∀ s ≤ κ, ∀ ζ ∈ sphere (0 : ℂ) 1, ‖(tangentialDeriv^[s] f) ζ‖ ≤ M s) →
      (∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
        ‖(tangentialDeriv^[κ] f) ζ - (tangentialDeriv^[κ] f) η‖ ≤ H * ‖ζ - η‖ ^ α) →
      ContDiff ℝ κ (fun θ : ℝ ↦ interiorHerglotzBdry f (Complex.exp (Complex.I * θ))) ∧
      (∀ s ≤ κ, ∀ η ∈ sphere (0 : ℂ) 1,
        ‖(tangentialDeriv^[s] (interiorHerglotzBdry f)) η‖ ≤
          C * ((∑ j ∈ Finset.range (κ + 1), M j) + H)) ∧
      (∀ η ∈ sphere (0 : ℂ) 1, ∀ μ ∈ sphere (0 : ℂ) 1,
        ‖(tangentialDeriv^[κ] (interiorHerglotzBdry f)) η -
          (tangentialDeriv^[κ] (interiorHerglotzBdry f)) μ‖ ≤
          C * ((∑ j ∈ Finset.range (κ + 1), M j) + H) * ‖η - μ‖ ^ α) := by
  obtain ⟨C, hC, hext⟩ := exteriorHerglotzBdry_higher_holder κ hα hα1
  refine ⟨C, hC, fun f M H hf hM hfH ↦ ?_⟩
  let g : ℂ → ℂ := fun ζ ↦ f ζ⁻¹
  have hexp_inv : ∀ θ : ℝ, Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ := fun θ ↦ by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hg_cd : ContDiff ℝ κ (fun θ : ℝ ↦ g (Complex.exp (Complex.I * θ))) := by
    rw [show (fun θ : ℝ ↦ g (Complex.exp (Complex.I * θ))) =
      fun θ ↦ (fun s : ℝ ↦ f (Complex.exp (Complex.I * s))) (-θ) by
      ext θ; simp only [g, hexp_inv]]
    exact hf.comp contDiff_neg
  have hg_M : ∀ s ≤ κ, ∀ ζ ∈ sphere (0 : ℂ) 1, ‖(tangentialDeriv^[s] g) ζ‖ ≤ M s :=
    fun s hs ζ hζ ↦ by
      obtain ⟨φ, hφ⟩ := exp_arg_eq_of_mem_sphere hζ
      rw [← hφ, tangentialDeriv_comp_inv_sphere f s φ, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul]
      exact hM s hs _ (exp_I_mul_mem_sphere' (-φ))
  have hg_H : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖(tangentialDeriv^[κ] g) ζ - (tangentialDeriv^[κ] g) η‖ ≤ H * ‖ζ - η‖ ^ α :=
    fun ζ hζ η hη ↦ by
      obtain ⟨φ, hφ⟩ := exp_arg_eq_of_mem_sphere hη
      obtain ⟨ψ, hψ⟩ := exp_arg_eq_of_mem_sphere hζ
      have h1 := holder_comp_inv_sphere hfH ζ hζ η hη
      rw [← hψ, ← hφ, tangentialDeriv_comp_inv_sphere f κ ψ, tangentialDeriv_comp_inv_sphere f κ φ,
        ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hexp_inv, hexp_inv,
        hψ, hφ]
      exact h1
  obtain ⟨hCD_g, _, hsup_g, hhol_g⟩ := hext g M H hg_cd hg_M hg_H
  let ψG : ℝ → ℂ := fun s ↦ exteriorHerglotzBdry g (Complex.exp (Complex.I * s))
  have hfun_eq : (fun θ : ℝ ↦ interiorHerglotzBdry f (Complex.exp (Complex.I * θ))) =
      fun θ ↦ ψG (-θ) := by
    ext θ; simp only [ψG, hexp_inv]
    exact interiorHerglotzBdry_eq_exteriorHerglotzBdry_inv f (exp_I_mul_mem_sphere' θ)
  have htd_eq : ∀ (s : ℕ) (θ : ℝ),
      (tangentialDeriv^[s] (interiorHerglotzBdry f)) (Complex.exp (Complex.I * θ)) =
        (-1 : ℂ) ^ s *
          (tangentialDeriv^[s] (exteriorHerglotzBdry g)) (Complex.exp (Complex.I * (-θ : ℝ))) :=
    fun s θ ↦ by
      rw [tangentialDeriv_iterate_comp_exp, tangentialDeriv_iterate_comp_exp, hfun_eq,
        iteratedDeriv_comp_neg s ψG θ]
      simp [ψG, Complex.real_smul]
  refine ⟨hfun_eq ▸ hCD_g.comp contDiff_neg, fun s hs η hη ↦ ?_, fun η hη μ hμ ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := exp_arg_eq_of_mem_sphere hη
    rw [← hφ, htd_eq s φ, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hsup_g s hs _ (exp_I_mul_mem_sphere' (-φ))
  · obtain ⟨φ, hφ⟩ := exp_arg_eq_of_mem_sphere hη
    obtain ⟨ψ, hψ⟩ := exp_arg_eq_of_mem_sphere hμ
    rw [← hφ, ← hψ, htd_eq κ φ, htd_eq κ ψ, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    have h1 := hhol_g _ (exp_I_mul_mem_sphere' (-φ)) _ (exp_I_mul_mem_sphere' (-ψ))
    have hinv_norm : ‖Complex.exp (Complex.I * (-φ : ℝ)) - Complex.exp (Complex.I * (-ψ : ℝ))‖ =
        ‖Complex.exp (Complex.I * (φ : ℝ)) - Complex.exp (Complex.I * (ψ : ℝ))‖ := by
      simpa only [← hexp_inv] using
        norm_inv_sub_inv_sphere (exp_I_mul_mem_sphere' φ) (exp_I_mul_mem_sphere' ψ)
    rwa [hinv_norm] at h1

end Interior

/-! ### One-Sided Dirichlet Kernel and Laurent Polynomial Bound -/

section Dirichlet

/-- **Logarithmic `L¹` bound for the one-sided Dirichlet kernel**: there exists `C > 0` such that
`∫_0^{2π} ‖oneSidedDirichletKernel M (e^{iθ})‖ dθ ≤ C * Real.log (M + 2)` for all `M : ℕ`. -/
theorem exists_integral_norm_oneSidedDirichletKernel_le :
    ∃ C > 0, ∀ M : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖oneSidedDirichletKernel M (Complex.exp (Complex.I * θ))‖ ≤ C * Real.log (M + 2) := by
  let C : ℝ := (10 * Real.pi + 4) / Real.log 2 + 4 * Real.pi
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, by positivity, fun M ↦ ?_⟩
  let g : ℝ → ℝ := fun θ ↦ ‖oneSidedDirichletKernel M (Complex.exp (Complex.I * θ))‖
  have hg_cont : Continuous g :=
    Continuous.norm (continuous_const.add (continuous_const.mul
      (continuous_sum' _ fun _ _ ↦
        continuous_exp_I_mul'.zpow₀ _ fun _ ↦ Or.inl (Complex.exp_ne_zero _))))
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = ∫ t in (-Real.pi)..Real.pi, g t := by
    simpa [zero_add] using integral_periodic_eq_neg_pi_pi g
      (periodic_exp_I_mul_comp fun ζ ↦ ‖oneSidedDirichletKernel M ζ‖) 0
  have heven : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
    simp only [g, oneSidedDirichletKernel_def]
    have hconj : starRingEnd ℂ (1 + 2 * ∑ k ∈ Finset.Icc 1 M,
        (Complex.exp (Complex.I * (t : ℂ))) ^ (-(k : ℤ))) =
        1 + 2 * ∑ k ∈ Finset.Icc 1 M, (Complex.exp (Complex.I * ((-t : ℝ) : ℂ))) ^ (-(k : ℤ)) := by
      rw [map_add, map_one, map_mul, map_ofNat, map_sum]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_zpow₀, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 2; push_cast; ring
    rw [← hconj, Complex.norm_conj]
  have h2x : ∫ t in (-Real.pi)..Real.pi, g t = 2 * ∫ t in (0 : ℝ)..Real.pi, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi)]
    have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := -Real.pi) (b := 0)
    simp only [heven, neg_zero, neg_neg] at hcomp; rw [hcomp]; ring
  let a : ℝ := (1 : ℝ) / ((M : ℝ) + 1)
  have ha0 : 0 < a := by positivity
  have ha_le1 : a ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hapi : a ≤ Real.pi := ha_le1.trans (by linarith [Real.pi_gt_three])
  have hpt1 : ∀ t : ℝ, g t ≤ 1 + 2 * (M : ℝ) := fun t ↦ by
    simp only [g, oneSidedDirichletKernel_def]
    refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
    rw [norm_mul, Complex.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by norm_num)
    have hsum : ∑ k ∈ Finset.Icc 1 M, ‖(Complex.exp (Complex.I * (t : ℂ))) ^ (-(k : ℤ))‖ = M := by
      rw [Finset.sum_congr rfl fun k _ ↦ by rw [norm_zpow, norm_exp_I_mul', one_zpow]]
      simp
    exact hsum.le
  have hpt2 : ∀ t : ℝ, 0 < t → t ≤ Real.pi → g t ≤ 1 + 2 * Real.pi / t := fun t ht0 htpi ↦ by
    simp only [g, oneSidedDirichletKernel_def]
    refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
    rw [norm_mul, Complex.norm_ofNat]
    set w : ℂ := Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) with hw_def
    have hwnorm : ‖w‖ = 1 := norm_exp_I_mul' (-t)
    have hdist_lo : (2 / Real.pi) * t ≤ ‖w - 1‖ := by
      have h1 : ‖w - 1‖ = ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ := by
        rw [hw_def, show Complex.I * ((-t : ℝ) : ℂ) = -(Complex.I * (t : ℂ)) by push_cast; ring,
          Complex.exp_neg, show (Complex.exp (Complex.I * (t : ℂ)))⁻¹ - 1 =
            -(Complex.exp (Complex.I * (t : ℂ)))⁻¹ * (Complex.exp (Complex.I * (t : ℂ)) - 1) by
            field_simp [Complex.exp_ne_zero _]; ring, norm_mul, norm_neg, norm_inv,
          norm_exp_I_mul', inv_one, one_mul]
      have h2 := two_div_pi_mul_abs_le_norm_exp_sub_one (t := t)
        (by rw [abs_of_pos ht0]; exact htpi)
      rwa [abs_of_pos ht0, ← h1] at h2
    have hw_ne : w ≠ 1 := fun h ↦ by
      rw [h, sub_self, norm_zero] at hdist_lo; linarith [show 0 < (2 / Real.pi) * t by positivity]
    have hsum_eq : ∑ k ∈ Finset.Icc 1 M, (Complex.exp (Complex.I * (t : ℂ))) ^ (-(k : ℤ)) =
        w * ((w ^ M - 1) / (w - 1)) := by
      rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) from rfl,
        Finset.sum_Ico_eq_sum_range, show M + 1 - 1 = M by omega,
        show (∑ k ∈ Finset.range M, (Complex.exp (Complex.I * (t : ℂ))) ^ (-((1 + k : ℕ) : ℤ))) =
          ∑ k ∈ Finset.range M, w * w ^ k from Finset.sum_congr rfl fun k _ ↦ by
          rw [show (1 + k : ℕ) = k + 1 by omega, zpow_neg, zpow_natCast, ← inv_pow,
            show (Complex.exp (Complex.I * (t : ℂ)))⁻¹ = w by
              rw [hw_def, ← Complex.exp_neg]; congr 1; push_cast; ring, pow_succ'],
        ← Finset.mul_sum, geom_sum_eq hw_ne M]
    have hsum_bd : ‖∑ k ∈ Finset.Icc 1 M, (Complex.exp (Complex.I * (t : ℂ))) ^ (-(k : ℤ))‖ ≤
        Real.pi / t := by
      rw [hsum_eq, norm_mul, hwnorm, one_mul, norm_div]
      have hnum : ‖w ^ M - 1‖ ≤ 2 := by
        have := norm_sub_le (w ^ M) 1; rw [norm_pow, hwnorm, one_pow, norm_one] at this; linarith
      calc ‖w ^ M - 1‖ / ‖w - 1‖ ≤ 2 / ((2 / Real.pi) * t) := by gcongr
        _ = Real.pi / t := by field_simp [Real.pi_pos.ne', ht0.ne']
    calc 2 * ‖∑ k ∈ Finset.Icc 1 M, (Complex.exp (Complex.I * (t : ℂ))) ^ (-(k : ℤ))‖
        ≤ 2 * (Real.pi / t) := by gcongr
      _ = 2 * Real.pi / t := by ring
  have hI1 : ∫ t in (0 : ℝ)..a, g t ≤ 2 := by
    calc ∫ t in (0 : ℝ)..a, g t ≤ ∫ _ in (0 : ℝ)..a, (1 + 2 * (M : ℝ)) :=
          intervalIntegral.integral_mono_on ha0.le (hg_cont.intervalIntegrable 0 a)
            intervalIntegrable_const fun t _ ↦ hpt1 t
      _ = a * (1 + 2 * (M : ℝ)) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ 2 := by simp only [a]; rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  have hinv_on : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc a Real.pi) :=
    continuousOn_inv₀.mono fun t ht ↦ by
      rw [uIcc_of_le hapi] at ht
      exact ne_of_gt (ha0.trans_le ht.1)
  have hI2 : ∫ t in a..Real.pi, g t ≤ Real.pi + 2 * Real.pi * Real.log Real.pi +
      2 * Real.pi * Real.log (M + 2) := by
    calc ∫ t in a..Real.pi, g t ≤ ∫ t in a..Real.pi, (1 + 2 * Real.pi * t⁻¹) :=
          intervalIntegral.integral_mono_on hapi (hg_cont.intervalIntegrable a Real.pi)
            ((continuousOn_const.add (continuousOn_const.mul hinv_on)).intervalIntegrable)
            fun t ht ↦ by simpa [div_eq_mul_inv] using hpt2 t (ha0.trans_le ht.1) ht.2
      _ = (Real.pi - a) + 2 * Real.pi * Real.log (Real.pi / a) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            (hinv_on.intervalIntegrable.const_mul _),
            intervalIntegral.integral_const, smul_eq_mul, mul_one,
            intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 Real.pi_pos]
      _ ≤ Real.pi + 2 * Real.pi * Real.log (Real.pi * ((M : ℝ) + 2)) := by
          rw [show Real.pi / a = Real.pi * ((M : ℝ) + 1) by
            simp only [a]; field_simp [(by positivity : (0 : ℝ) < (M : ℝ) + 1).ne']]
          have := Real.log_le_log (by positivity)
            (by nlinarith [Real.pi_pos] : Real.pi * ((M : ℝ) + 1) ≤ Real.pi * ((M : ℝ) + 2))
          nlinarith [Real.pi_pos]
      _ = Real.pi + 2 * Real.pi * Real.log Real.pi + 2 * Real.pi * Real.log (M + 2) := by
          rw [Real.log_mul Real.pi_pos.ne' (by positivity)]; ring
  have hlogpi : Real.log Real.pi ≤ 2 := by
    refine (Real.log_le_iff_le_exp Real.pi_pos).mpr ?_
    have he : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.pi_lt_four]
  have hlogM : Real.log 2 ≤ Real.log ((M : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith)
  have h2 : (10 * Real.pi + 4) ≤ ((10 * Real.pi + 4) / Real.log 2) * Real.log ((M : ℝ) + 2) := by
    calc (10 * Real.pi + 4) = ((10 * Real.pi + 4) / Real.log 2) * Real.log 2 := by
          field_simp [hlog2.ne']
      _ ≤ ((10 * Real.pi + 4) / Real.log 2) * Real.log ((M : ℝ) + 2) := by gcongr
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ≤ _
  rw [hshift, h2x, ← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable 0 a) (hg_cont.intervalIntegrable a Real.pi)]
  set I1 := ∫ t in (0 : ℝ)..a, g t
  set I2 := ∫ t in a..Real.pi, g t
  have h1 : 2 * (I1 + I2) ≤ (10 * Real.pi + 4) + 4 * Real.pi * Real.log ((M : ℝ) + 2) := by
    nlinarith [Real.pi_pos, hlogpi]
  calc 2 * (I1 + I2) ≤ (10 * Real.pi + 4) + 4 * Real.pi * Real.log ((M : ℝ) + 2) := h1
    _ ≤ ((10 * Real.pi + 4) / Real.log 2) * Real.log ((M : ℝ) + 2) +
          4 * Real.pi * Real.log ((M : ℝ) + 2) := by linarith
    _ = C * Real.log ((M : ℝ) + 2) := by simp only [C]; ring

/-- **Convolution representation on `Metric.sphere 0 1` for Laurent polynomials**: for any Laurent
polynomial `P(ζ) = ∑_{k=-M}^M a_k ζ^k` and `η ∈ Metric.sphere 0 1`, `exteriorHerglotzBdry P η`
equals both `a_0 + 2 ∑_{k=1}^M a_{-k} η^{-k}` and the convolution
`(2π)⁻¹ ∫_0^{2π} P(η e^{-iθ}) oneSidedDirichletKernel M (e^{iθ}) dθ`. -/
theorem exteriorHerglotzBdry_laurentPoly_eq_conv (M : ℕ) (a : ℤ → ℂ) {η : ℂ}
    (hη : η ∈ sphere (0 : ℂ) 1) :
    exteriorHerglotzBdry (fun ζ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ζ ^ k) η =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          a k * (η * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) ^ k) *
          oneSidedDirichletKernel M (Complex.exp (Complex.I * θ)) ∧
    exteriorHerglotzBdry (fun ζ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ζ ^ k) η =
      a 0 + 2 * ∑ k ∈ Finset.Icc 1 M, a (-(k : ℤ)) * η ^ (-(k : ℤ)) := by
  let P : ℂ → ℂ := fun ζ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ζ ^ k
  have hη0 : η ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hη]; exact zero_lt_one)
  have hP_cd : ContDiff ℝ 1 (fun θ : ℝ ↦ P (Complex.exp (Complex.I * θ))) := by
    refine ContDiff.sum fun k _ ↦ contDiff_const.mul ?_
    rw [show (fun θ : ℝ ↦ (Complex.exp (Complex.I * θ)) ^ k) =
      fun θ : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * θ) by
      ext θ; rw [← exp_intCast_mul]; congr 1; ring]
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  obtain ⟨H_P, hHP⟩ := exists_holder_of_contDiff_one (α := (1 : ℝ) / 2)
    (by norm_num) (by norm_num) hP_cd
  have hbdry_eq : exteriorHerglotzBdry P η =
      a 0 + 2 * ∑ k ∈ Finset.Icc 1 M, a (-(k : ℤ)) * η ^ (-(k : ℤ)) := by
    let r : ℕ → ℝ := fun n ↦ 1 + (1 : ℝ) / ((n : ℝ) + 1)
    have hr1 : ∀ n, 1 < r n := fun n ↦ by
      simp only [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hr_tend_r : Tendsto r atTop (nhds (1 : ℝ)) := by
      simpa [r] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hr_tend : Tendsto (fun n : ℕ ↦ ((r n : ℝ) : ℂ) * η) atTop (nhds η) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp hr_tend_r).mul_const η
    have hgt : ∀ n, 1 < ‖((r n : ℝ) : ℂ) * η‖ := fun n ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr1 n]),
        mem_sphere_zero_iff_norm.mp hη, mul_one]; exact hr1 n
    have hcw := continuousOn_exteriorHerglotzExt (α := (1 : ℝ) / 2) (by norm_num) (by norm_num)
      hHP η (by rw [mem_compl_iff, mem_ball_zero_iff, not_lt, mem_sphere_zero_iff_norm.mp hη])
    have hlhs : Tendsto (fun n : ℕ ↦ exteriorHerglotzExt P (((r n : ℝ) : ℂ) * η)) atTop
        (nhds (exteriorHerglotzBdry P η)) := by
      have ht := hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hr_tend (Eventually.of_forall fun n ↦ by
          rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact (hgt n).le))
      rwa [exteriorHerglotzExt_of_norm_le_one P (mem_sphere_zero_iff_norm.mp hη).le] at ht
    have hlhs' : Tendsto (fun n : ℕ ↦
        a 0 + 2 * ∑ k ∈ Finset.Icc 1 M, a (-(k : ℤ)) * (((r n : ℝ) : ℂ) * η) ^ (-(k : ℤ)))
        atTop (nhds (exteriorHerglotzBdry P η)) :=
      hlhs.congr fun n ↦ (exteriorHerglotzExt_of_one_lt_norm P (hgt n)).trans
        (exteriorHerglotz_laurentPoly M a (hgt n))
    refine tendsto_nhds_unique hlhs' (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_sum' _ fun k _ ↦ tendsto_const_nhds.mul
        ((continuousAt_zpow₀ η _ (Or.inl hη0)).tendsto.comp hr_tend))))
  have hconv : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        a k * (η * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) ^ k) *
        oneSidedDirichletKernel M (Complex.exp (Complex.I * θ)) =
      a 0 + 2 * ∑ k ∈ Finset.Icc 1 M, a (-(k : ℤ)) * η ^ (-(k : ℤ)) := by
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    let F1 : ℝ → ℂ := fun θ ↦
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, (a k * η ^ k) * (Complex.exp (Complex.I * θ)) ^ (-k)
    let F2 : ℝ → ℂ := fun θ ↦
      (2 : ℂ) * ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        (a k * η ^ k) * (Complex.exp (Complex.I * θ)) ^ (-k - (j : ℤ))
    have hfun : (fun θ : ℝ ↦ (∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        a k * (η * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) ^ k) *
        oneSidedDirichletKernel M (Complex.exp (Complex.I * θ))) =
        fun θ : ℝ ↦ F1 θ + F2 θ := by
      ext θ
      simp only [F1, F2, oneSidedDirichletKernel_def, mul_add, mul_one]
      have hterm : ∀ k : ℤ, a k * (η * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) ^ k =
          (a k * η ^ k) * (Complex.exp (Complex.I * θ)) ^ (-k) := fun k ↦ by
        rw [mul_zpow, show Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) =
          (Complex.exp (Complex.I * θ))⁻¹ by rw [← Complex.exp_neg]; congr 1; push_cast; ring,
          inv_zpow, ← zpow_neg]; ring
      simp_rw [hterm]
      congr 1
      rw [← mul_assoc, mul_comm _ (2 : ℂ), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, ← zpow_add₀ (Complex.exp_ne_zero _), sub_eq_add_neg]
    have hcont1 : Continuous F1 :=
      continuous_sum' _ fun _ _ ↦ continuous_const.mul
        (continuous_exp_I_mul'.zpow₀ _ fun _ ↦ Or.inl (Complex.exp_ne_zero _))
    have hcont_j : ∀ j : ℕ, Continuous (fun θ : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        (a k * η ^ k) * (Complex.exp (Complex.I * θ)) ^ (-k - (j : ℤ))) := fun _ ↦
      continuous_sum' _ fun _ _ ↦ continuous_const.mul
        (continuous_exp_I_mul'.zpow₀ _ fun _ ↦ Or.inl (Complex.exp_ne_zero _))
    have hcont2 : Continuous F2 :=
      continuous_const.mul (continuous_sum' _ fun j _ ↦ hcont_j j)
    rw [hfun, intervalIntegral.integral_add (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _)]
    simp only [F1, F2]
    have hmul_c : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 : ℂ) * ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          (a k * η ^ k) * (Complex.exp (Complex.I * θ)) ^ (-k - (j : ℤ)) =
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          (a k * η ^ k) * (Complex.exp (Complex.I * θ)) ^ (-k - (j : ℤ)) :=
      intervalIntegral.integral_const_mul _ _
    rw [hmul_c, integral_sum' _ (fun j _ ↦ hcont_j j)]
    simp_rw [integral_finset_sum_zpow, intervalIntegral.integral_const_mul, integral_exp_I_mul_zpow]
    have hpart1 : ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        a k * η ^ k * (if -k = 0 then (2 * Real.pi : ℂ) else 0) = a 0 * (2 * Real.pi : ℂ) := by
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro k _ hk0; simp [neg_ne_zero.mpr hk0]
      · exact fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h
    have hpart2 : ∀ j ∈ Finset.Icc 1 M,
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          a k * η ^ k * (if -k - (j : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
        a (-(j : ℤ)) * η ^ (-(j : ℤ)) * (2 * Real.pi : ℂ) := fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj
      rw [Finset.sum_eq_single (-(j : ℤ))]
      · simp
      · intro k _ hkj; rw [ite_eq_right (by omega : -k - (j : ℤ) ≠ 0), mul_zero]
      · exact fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h
    rw [hpart1, Finset.sum_congr rfl hpart2, ← Finset.sum_mul, mul_add]
    field_simp [h2pi]
  exact ⟨hbdry_eq.trans hconv.symm, hbdry_eq⟩

/-- **Logarithmic supremum bound for Laurent polynomials** (`eq:herglotz-estimate1`): there exists
a universal constant `C > 0` such that for any degree `M : ℕ`, any coefficients `a : ℤ → ℂ`, and
any `B : ℝ` bounding `‖∑_{k=-M}^M a_k η^k‖ ≤ B` on `Metric.sphere 0 1`,
`‖a_0 + 2 ∑_{k=1}^M a_{-k} ζ^{-k}‖ ≤ C * Real.log (M + 2) * B` for all `ζ ∈ Metric.sphere 0 1`. -/
theorem exists_norm_laurentPoly_exteriorHerglotz_le :
    ∃ C > 0, ∀ (M : ℕ) (a : ℤ → ℂ) (B : ℝ),
      (∀ η ∈ sphere (0 : ℂ) 1, ‖∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * η ^ k‖ ≤ B) →
      ∀ ζ ∈ sphere (0 : ℂ) 1,
        ‖a 0 + 2 * ∑ k ∈ Finset.Icc 1 M, a (-(k : ℤ)) * ζ ^ (-(k : ℤ))‖ ≤
          C * Real.log (M + 2) * B := by
  obtain ⟨C₀, hC₀, hK⟩ := exists_integral_norm_oneSidedDirichletKernel_le
  refine ⟨C₀ / (2 * Real.pi), by positivity, fun M a B hB ζ hζ ↦ ?_⟩
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 1 (by simp))
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact zero_lt_one)
  have ⟨hconv, hbdry⟩ := exteriorHerglotzBdry_laurentPoly_eq_conv M a hζ
  rw [← hbdry, hconv, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hcontK : Continuous (fun θ : ℝ ↦
      oneSidedDirichletKernel M (Complex.exp (Complex.I * θ))) :=
    continuous_const.add (continuous_const.mul (continuous_sum' _ fun _ _ ↦
      continuous_exp_I_mul'.zpow₀ _ fun _ ↦ Or.inl (Complex.exp_ne_zero _)))
  have hcontP : Continuous (fun θ : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      a k * (ζ * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) ^ k) :=
    continuous_sum' _ fun k _ ↦ continuous_const.mul
      ((continuous_const.mul (continuous_exp_I_mul'.comp continuous_neg)).zpow₀ k fun _ ↦
        Or.inl (mul_ne_zero hζ0 (Complex.exp_ne_zero _)))
  have hint_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          a k * (ζ * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) ^ k) *
          oneSidedDirichletKernel M (Complex.exp (Complex.I * θ))‖ ≤
      B * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖oneSidedDirichletKernel M (Complex.exp (Complex.I * θ))‖ := by
    calc _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖(∑ k ∈ Finset.Icc (-(M : ℤ)) M,
              a k * (ζ * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) ^ k) *
            oneSidedDirichletKernel M (Complex.exp (Complex.I * θ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          B * ‖oneSidedDirichletKernel M (Complex.exp (Complex.I * θ))‖ :=
          intervalIntegral.integral_mono_on (by positivity)
            ((hcontP.mul hcontK).norm.intervalIntegrable _ _)
            ((continuous_const.mul hcontK.norm).intervalIntegrable _ _) fun θ _ ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hB _ (by
                rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp hζ,
                  norm_exp_I_mul', mul_one])) (norm_nonneg _)
      _ = B * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖oneSidedDirichletKernel M (Complex.exp (Complex.I * θ))‖ :=
          intervalIntegral.integral_const_mul _ _
  calc (2 * Real.pi)⁻¹ * _
      ≤ (2 * Real.pi)⁻¹ * (B * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖oneSidedDirichletKernel M (Complex.exp (Complex.I * θ))‖) := by gcongr
    _ ≤ (2 * Real.pi)⁻¹ * (B * (C₀ * Real.log (M + 2))) := by have := hK M; gcongr
    _ = C₀ / (2 * Real.pi) * Real.log (M + 2) * B := by ring

end Dirichlet

end Complex
