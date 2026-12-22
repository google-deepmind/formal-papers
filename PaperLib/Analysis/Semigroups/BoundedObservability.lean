module

public import TauCeti.Analysis.Semigroups.Group.Stone.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Arbitrary-Time Schrödinger and Heat Observability for Bounded Self-Adjoint Generators

This module develops two bounded self-adjoint observability principles in complex Hilbert spaces
`X` and `Y`:

1. **Schrödinger time-independence (`SemigroupObservability.forall_obs_ofBoundedExp_of_exists`)**:
   if `A : X →L[ℂ] X` is self-adjoint and the unitary Schrödinger evolution `e^{-i t A}` is
   observable through `C : X →L[ℂ] Y` at some time `T₀ > 0`, then it is observable at every time
   `T > 0`, proved via Montel's normal-families theorem applied to the entire maps
   `z ↦ ⟪x_j, e^{i z A} C^* C e^{-i z A} x_j⟫` and the analytic identity principle.
2. **Schrödinger-to-heat comparison (`SemigroupObservability.forall_heat_obs_of_schr_obs`)**:
   for any bounded `A : X →L[ℂ] X`, Schrödinger observability of `e^{-i t A}` at some time `T₀ > 0`
   implies heat observability of `e^{-t A}` at every time `T > 0`, proved via uniform `C^k`
   Landau-type derivative interpolation on `[0, T]` and Taylor truncation of `NormedSpace.exp`.
3. **Finite-dimensional witnesses**: observability at arbitrary times `T > 0` for `diag(0, 1)` on
   `EuclideanSpace ℂ (Fin 2)` with sum observation `x₀ + x₁` versus failure for `x₀`.

## Main declarations

* `SemigroupObservability.forall_obs_ofBoundedExp_of_exists`: observability of `e^{-i t A}` at
  one positive time implies observability at every positive time.
* `SemigroupObservability.forall_heat_obs_of_schr_obs`: Schrödinger observability at some time
  implies heat observability of `e^{-t A}` at every positive time.
* `SemigroupObservability.witness_bounded_schr_heat_pos`,
  `SemigroupObservability.witness_bounded_heat_neg`: concrete witnesses on
  `EuclideanSpace ℂ (Fin 2)`.

## References

* Zhiqiang Wan, Heng Zhang, *Observable sets for Schrödinger equations on combinatorial graphs*,
  arXiv:2511.10358 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti.Semigroups
open scoped InnerProductSpace Real

namespace SemigroupObservability

section BoundedObservability

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

private lemma tendsto_intervalIntegral_re_of_tendstoUniformlyOn
    {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {φ : ℕ → ℕ} {T : ℝ} (hT : 0 ≤ T)
    (hF_cont : ∀ k, Continuous fun t : ℝ ↦ (F (φ k) (t : ℂ)).re)
    (hg_cont : Continuous fun t : ℝ ↦ (g (t : ℂ)).re)
    (hconv : TendstoUniformlyOn (fun k (t : ℝ) ↦ F (φ k) (t : ℂ)) (fun t : ℝ ↦ g (t : ℂ))
      atTop (Set.Icc 0 T)) :
    Tendsto (fun k ↦ ∫ t in (0 : ℝ)..T, (F (φ k) (t : ℂ)).re)
      atTop (𝓝 (∫ t in (0 : ℝ)..T, (g (t : ℂ)).re)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos : 0 < T + 1 := by positivity
  have hconv' := (Metric.tendstoUniformlyOn_iff.mp hconv) (ε / (T + 1)) (div_pos hε hpos)
  rw [Filter.eventually_atTop] at hconv'
  obtain ⟨K, hK⟩ := hconv'
  refine ⟨K, fun k hk ↦ ?_⟩
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) T,
      ‖(F (φ k) (t : ℂ)).re - (g (t : ℂ)).re‖ ≤ ε / (T + 1) := fun t ht ↦ by
    rw [Set.uIoc_of_le hT] at ht
    have h1 := hK k hk t ⟨ht.1.le, ht.2⟩
    rw [dist_comm, dist_eq_norm] at h1
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h1.le
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_sub
    ((hF_cont k).intervalIntegrable (μ := volume) 0 T)
    (hg_cont.intervalIntegrable (μ := volume) 0 T)]
  have hni := (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans_eq (by
    rw [sub_zero, abs_of_nonneg hT])
  calc ‖∫ t in (0 : ℝ)..T, ((F (φ k) (t : ℂ)).re - (g (t : ℂ)).re)‖
      ≤ (ε / (T + 1)) * T := hni
    _ < (ε / (T + 1)) * (T + 1) := mul_lt_mul_of_pos_left (lt_add_one T) (div_pos hε hpos)
    _ = ε := div_mul_cancel₀ _ hpos.ne'

private lemma clm_norm_pow_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (B : Z →L[ℂ] Z) (n : ℕ) : ‖B ^ n‖ ≤ ‖B‖ ^ n := by
  cases n with
  | zero =>
      calc ‖B ^ 0‖ = ‖(1 : Z →L[ℂ] Z)‖ := rfl
        _ = ‖ContinuousLinearMap.id ℂ Z‖ := by rw [ContinuousLinearMap.one_def]
        _ ≤ 1 := ContinuousLinearMap.norm_id_le
        _ = ‖B‖ ^ 0 := (pow_zero _).symm
  | succ m => exact norm_pow_le' B m.succ_pos

/-- **Time-independence of Schrödinger observability for bounded self-adjoint generators**:
if `A : X →L[ℂ] X` is self-adjoint and `e^{-i t A}` is observable through `C : X →L[ℂ] Y` at some
time `T₀ > 0`, then it is observable at every time `T > 0`. -/
theorem forall_obs_ofBoundedExp_of_exists {A : X →L[ℂ] X} (hA : IsSelfAdjoint A)
    (C : X →L[ℂ] Y) {T₀ c₀ : ℝ} (hT₀ : 0 < T₀) (hc₀ : 0 < c₀)
    (hobs : ∀ x : X, c₀ * ‖x‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T₀, ‖C (StronglyContinuousGroup.ofBoundedExp (-A) t x)‖ ^ 2) :
    ∀ T : ℝ, 0 < T → ∃ c_T : ℝ, 0 < c_T ∧ ∀ x : X, c_T * ‖x‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖C (StronglyContinuousGroup.ofBoundedExp (-A) t x)‖ ^ 2 := by
  intro T hT
  rcases le_or_gt T₀ T with hle | _
  · refine ⟨c₀, hc₀, fun x ↦ ?_⟩
    have hcont : Continuous fun t : ℝ ↦
        ‖C (StronglyContinuousGroup.ofBoundedExp (-A) t x)‖ ^ 2 :=
      (C.continuous.comp
        ((StronglyContinuousGroup.ofBoundedExp (-A)).continuous_orbit x)).norm.pow 2
    exact (hobs x).trans (intervalIntegral.integral_mono_interval le_rfl hT₀.le hle
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hcont.intervalIntegrable (μ := volume) 0 T))
  · by_contra hno
    push Not at hno
    have hfail : ∀ j : ℕ, ∃ x : X, ‖x‖ = 1 ∧
        ∫ t in (0 : ℝ)..T, ‖C (StronglyContinuousGroup.ofBoundedExp (-A) t x)‖ ^ 2 <
          (1 / ((j + 1 : ℕ) : ℝ)) := by
      intro j
      obtain ⟨x, hx⟩ := hno (1 / ((j + 1 : ℕ) : ℝ)) (by positivity)
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          map_zero, intervalIntegral.integral_zero] at hx
        exact hx.not_ge le_rfl
      have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      refine ⟨(‖x‖⁻¹ : ℝ) • x, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_cancel₀ hnpos.ne']
      · have hscale : (fun t : ℝ ↦
            ‖C (StronglyContinuousGroup.ofBoundedExp (-A) t ((‖x‖⁻¹ : ℝ) • x))‖ ^ 2) =
            fun t : ℝ ↦ (‖x‖ ^ 2)⁻¹ *
              ‖C (StronglyContinuousGroup.ofBoundedExp (-A) t x)‖ ^ 2 := by
          ext t
          rw [(StronglyContinuousGroup.ofBoundedExp (-A) t).map_smul_of_tower (‖x‖⁻¹ : ℝ) x,
            C.map_smul_of_tower (‖x‖⁻¹ : ℝ), norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), mul_pow, inv_pow]
        rw [hscale, intervalIntegral.integral_const_mul]
        calc (‖x‖ ^ 2)⁻¹ *
              ∫ t in (0 : ℝ)..T, ‖C (StronglyContinuousGroup.ofBoundedExp (-A) t x)‖ ^ 2
            = (∫ t in (0 : ℝ)..T, ‖C (StronglyContinuousGroup.ofBoundedExp (-A) t x)‖ ^ 2) /
                ‖x‖ ^ 2 := inv_mul_eq_div _ _
          _ < (1 / ((j + 1 : ℕ) : ℝ) * ‖x‖ ^ 2) / ‖x‖ ^ 2 :=
              div_lt_div_of_pos_right hx (sq_pos_of_pos hnpos)
          _ = 1 / ((j + 1 : ℕ) : ℝ) := mul_div_cancel_right₀ _ (sq_pos_of_pos hnpos).ne'
    choose x hx_norm hx_int using hfail
    let Q : X →L[ℂ] X := ContinuousLinearMap.adjoint C ∘L C
    let F : ℕ → ℂ → ℂ := fun j z ↦
      ⟪x j, NormedSpace.exp ((Complex.I * z) • A)
        (Q (NormedSpace.exp ((-Complex.I * z) • A) (x j)))⟫_ℂ
    have hF_diff : ∀ j : ℕ, Differentiable ℂ (F j) := fun j ↦ by
      have h1 : Differentiable ℂ (fun z : ℂ ↦ NormedSpace.exp ((-Complex.I * z) • A)) :=
        (_root_.differentiable_exp_smul_const ℂ A).comp
          (differentiable_id.const_mul (-Complex.I))
      have h2 : Differentiable ℂ (fun z : ℂ ↦ NormedSpace.exp ((Complex.I * z) • A)) :=
        (_root_.differentiable_exp_smul_const ℂ A).comp
          (differentiable_id.const_mul Complex.I)
      have hQ : Differentiable ℂ (fun z : ℂ ↦
          Q (NormedSpace.exp ((-Complex.I * z) • A) (x j))) :=
        Q.differentiable.comp (h1.clm_apply (differentiable_const _))
      have hcomp : Differentiable ℂ (fun z : ℂ ↦
          NormedSpace.exp ((Complex.I * z) • A)
            (Q (NormedSpace.exp ((-Complex.I * z) • A) (x j)))) :=
        h2.clm_apply hQ
      exact (innerSL ℂ (x j)).differentiable.comp hcomp
    have hF_bd : TauCeti.IsLocallyBoundedOn F Set.univ := by
      rw [TauCeti.isLocallyBoundedOn_def]
      intro K _ hK
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      refine ⟨‖Q‖ * Real.exp (2 * R * ‖A‖), fun j z hz ↦ ?_⟩
      have hz_norm : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hR hz)
      have he1 : ‖NormedSpace.exp ((Complex.I * z) • A)‖ ≤ Real.exp (R * ‖A‖) := by
        refine (TauCeti.norm_exp_smul_le
          (by rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le) A _).trans
          (Real.exp_le_exp.mpr ?_)
        rw [norm_mul, Complex.norm_I, one_mul, mul_comm ‖A‖ ‖z‖]
        exact mul_le_mul_of_nonneg_right hz_norm (norm_nonneg A)
      have he2 : ‖NormedSpace.exp ((-Complex.I * z) • A)‖ ≤ Real.exp (R * ‖A‖) := by
        refine (TauCeti.norm_exp_smul_le
          (by rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le) A _).trans
          (Real.exp_le_exp.mpr ?_)
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, mul_comm ‖A‖ ‖z‖]
        exact mul_le_mul_of_nonneg_right hz_norm (norm_nonneg A)
      have hinn : ‖F j z‖ ≤ ‖x j‖ * ‖NormedSpace.exp ((Complex.I * z) • A)
          (Q (NormedSpace.exp ((-Complex.I * z) • A) (x j)))‖ :=
        norm_inner_le_norm _ _
      have hbody : ‖NormedSpace.exp ((Complex.I * z) • A)
            (Q (NormedSpace.exp ((-Complex.I * z) • A) (x j)))‖ ≤
          Real.exp (R * ‖A‖) * (‖Q‖ * (Real.exp (R * ‖A‖) * ‖x j‖)) := by
        refine ((NormedSpace.exp ((Complex.I * z) • A)).le_opNorm _).trans ?_
        refine mul_le_mul he1 ?_ (norm_nonneg _) (Real.exp_pos _).le
        exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (((NormedSpace.exp ((-Complex.I * z) • A)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right he2 (norm_nonneg _))) (norm_nonneg Q))
      calc ‖F j z‖ ≤ Real.exp (R * ‖A‖) * (‖Q‖ * Real.exp (R * ‖A‖)) := by
            have h := hinn.trans (mul_le_mul_of_nonneg_left hbody (norm_nonneg _))
            rwa [hx_norm j, one_mul, mul_one] at h
        _ = ‖Q‖ * Real.exp (2 * R * ‖A‖) := by
            rw [mul_left_comm, ← Real.exp_add]; ring_nf
    obtain ⟨φ, g, hφ_mono, hg_diff, hconv⟩ :=
      TauCeti.montel isOpen_univ (fun j ↦ (hF_diff j).differentiableOn) hF_bd
    have hF_real : ∀ (j : ℕ) (t : ℝ),
        F j (t : ℂ) = ((‖C (StronglyContinuousGroup.ofBoundedExp (-A) t (x j))‖ ^ 2 : ℝ) : ℂ) := by
      intro j t
      have hU_un := StronglyContinuousGroup.isUnitary_ofBoundedExp (-A) hA.neg
      have h_adj : ∀ u v : X,
          ⟪u, NormedSpace.exp ((Complex.I * (t : ℂ)) • A) v⟫_ℂ =
            ⟪NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) u, v⟫_ℂ := by
        intro u v
        have hu1 := hU_un.inner_map_map t u (NormedSpace.exp ((Complex.I * (t : ℂ)) • A) v)
        have hstep1 : StronglyContinuousGroup.ofBoundedExp (-A) t
            (NormedSpace.exp ((Complex.I * (t : ℂ)) • A) v) = v := by
          rw [StronglyContinuousGroup.ofBoundedExp_apply]
          change (NormedSpace.exp ((t : ℂ) • (Complex.I • (-A))))
            (NormedSpace.exp ((Complex.I * (t : ℂ)) • A) v) = v
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
            show (t : ℂ) • (Complex.I • (-A)) = -((Complex.I * (t : ℂ)) • A) by
              simp only [smul_neg, smul_smul, mul_comm (t : ℂ) Complex.I]]
          let +nondep : NormedAlgebra ℚ (X →L[ℂ] X) := .restrictScalars ℚ ℂ _
          have hc := NormedSpace.exp_add_of_commute
            ((Commute.refl ((Complex.I * (t : ℂ)) • A)).neg_left)
          rw [← hc, neg_add_cancel, NormedSpace.exp_zero]
          rfl
        have hstep2 : StronglyContinuousGroup.ofBoundedExp (-A) t u =
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) u := by
          rw [StronglyContinuousGroup.ofBoundedExp_apply]
          change (NormedSpace.exp ((t : ℂ) • (Complex.I • (-A)))) u = _
          congr 2
          rw [smul_neg, ← neg_smul, smul_smul, mul_comm (t : ℂ), neg_mul]
        rw [hstep1, hstep2] at hu1
        exact hu1.symm
      rw [show F j (t : ℂ) = ⟪x j, NormedSpace.exp ((Complex.I * (t : ℂ)) • A)
          (Q (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) (x j)))⟫_ℂ from rfl, h_adj]
      have heq_e : NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) (x j) =
          StronglyContinuousGroup.ofBoundedExp (-A) t (x j) := by
        rw [StronglyContinuousGroup.ofBoundedExp_apply]
        change _ = (NormedSpace.exp ((t : ℂ) • (Complex.I • (-A)))) (x j)
        congr 2
        rw [smul_neg, ← neg_smul, smul_smul, mul_comm (t : ℂ), neg_mul]
      rw [heq_e]
      dsimp only [Q]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      norm_cast
    have hg_cont : Continuous g := continuousOn_univ.mp hg_diff.continuousOn
    have hconv_unif : ∀ R : ℝ, 0 ≤ R →
        TendstoUniformlyOn (fun k (t : ℝ) ↦ F (φ k) (t : ℂ)) (fun t : ℝ ↦ g (t : ℂ))
          atTop (Set.Icc 0 R) := by
      intro R _
      have hkc : IsCompact ((fun t : ℝ ↦ (t : ℂ)) '' Set.Icc 0 R) :=
        isCompact_Icc.image Complex.continuous_ofReal
      have htu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hconv _
        (Set.subset_univ _) hkc
      rw [Metric.tendstoUniformlyOn_iff] at htu ⊢
      intro ε hε
      filter_upwards [htu ε hε] with k hk t ht
      exact hk (t : ℂ) ⟨t, ht, rfl⟩
    have hg_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ (g (t : ℂ)).re ∧ (g (t : ℂ)).im = 0 := by
      intro t ht
      have hlim : Tendsto (fun k ↦ F (φ k) (t : ℂ)) atTop (𝓝 (g (t : ℂ))) :=
        (hconv_unif t ht).tendsto_at ⟨ht, le_rfl⟩
      have hre : Tendsto (fun k ↦ (F (φ k) (t : ℂ)).re) atTop (𝓝 (g (t : ℂ)).re) :=
        Complex.continuous_re.continuousAt.tendsto.comp hlim
      have him : Tendsto (fun k ↦ (F (φ k) (t : ℂ)).im) atTop (𝓝 (g (t : ℂ)).im) :=
        Complex.continuous_im.continuousAt.tendsto.comp hlim
      refine ⟨ge_of_tendsto hre (Filter.Eventually.of_forall fun k ↦ ?_),
        tendsto_nhds_unique him (tendsto_const_nhds.congr fun k ↦ ?_)⟩
      · rw [hF_real, Complex.ofReal_re]; positivity
      · rw [hF_real, Complex.ofReal_im]
    have hg_int_zero : ∫ t in (0 : ℝ)..T, (g (t : ℂ)).re = 0 := by
      have hlim_int : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..T, (F (φ k) (t : ℂ)).re)
          atTop (𝓝 (∫ t in (0 : ℝ)..T, (g (t : ℂ)).re)) :=
        tendsto_intervalIntegral_re_of_tendstoUniformlyOn hT.le
          (fun k ↦ Complex.continuous_re.comp
            ((hF_diff (φ k)).continuous.comp Complex.continuous_ofReal))
          (Complex.continuous_re.comp (hg_cont.comp Complex.continuous_ofReal))
          (hconv_unif T hT.le)
      have hlim_zero :
          Tendsto (fun k ↦ ∫ t in (0 : ℝ)..T, (F (φ k) (t : ℂ)).re) atTop (𝓝 0) := by
        refine squeeze_zero (g := fun k : ℕ ↦ 1 / ((φ k + 1 : ℕ) : ℝ))
          (fun k ↦ intervalIntegral.integral_nonneg hT.le fun t _ ↦ ?_)
          (fun k ↦ ?_) ?_
        · rw [hF_real, Complex.ofReal_re]; positivity
        · have heq : (fun t : ℝ ↦ (F (φ k) (t : ℂ)).re) =
              fun t : ℝ ↦ ‖C (StronglyContinuousGroup.ofBoundedExp (-A) t (x (φ k)))‖ ^ 2 := by
            ext t; rw [hF_real]; rfl
          rw [heq]
          exact (hx_int (φ k)).le
        · have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.comp
                (Filter.tendsto_atTop_mono (fun k ↦ Nat.le_succ (φ k)) hφ_mono.tendsto_atTop))
          simpa using hdiv
      exact tendsto_nhds_unique hlim_int hlim_zero
    have hg_zero_on : ∀ t ∈ Set.Icc (0 : ℝ) T, g (t : ℂ) = 0 := by
      have hre_zero : ∀ t ∈ Set.Icc (0 : ℝ) T, (g (t : ℂ)).re = 0 := by
        intro t ht
        by_contra hne
        have hpos : 0 < (g (t : ℂ)).re := lt_of_le_of_ne (hg_nonneg t ht.1).1 (Ne.symm hne)
        have hint_pos := intervalIntegral.integral_pos hT
          ((Complex.continuous_re.comp (hg_cont.comp Complex.continuous_ofReal)).continuousOn)
          (fun s hs ↦ (hg_nonneg s hs.1.le).1) ⟨t, ht, hpos⟩
        change 0 < ∫ s in (0 : ℝ)..T, (g (s : ℂ)).re at hint_pos
        linarith
      intro t ht
      exact Complex.ext (hre_zero t ht) (hg_nonneg t ht.1).2
    have hg_all : ∀ z : ℂ, g z = 0 := by
      have han : AnalyticOnNhd ℂ g Set.univ := hg_diff.analyticOnNhd isOpen_univ
      have hfreq : ∃ᶠ z in 𝓝[≠] (T / 2 : ℂ), g z = 0 := by
        rw [Filter.frequently_iff]
        intro U hU
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
        obtain ⟨V, hV, hVU⟩ := hU
        obtain ⟨r, _, hball⟩ := Metric.mem_nhds_iff.mp hV
        let δt := min (r / 2) (T / 4)
        have hδt_pos : 0 < δt := lt_min (by positivity) (by positivity)
        have hmem_Icc : T / 2 + δt ∈ Set.Icc (0 : ℝ) T :=
          ⟨by linarith [min_le_right (r / 2) (T / 4)], by linarith [min_le_right (r / 2) (T / 4)]⟩
        have hmem_V : ((T / 2 + δt : ℝ) : ℂ) ∈ V := by
          refine hball ?_
          rw [Metric.mem_ball, dist_eq_norm, show ((T / 2 + δt : ℝ) : ℂ) - (T / 2 : ℂ) =
            (δt : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hδt_pos.le]
          linarith [min_le_left (r / 2) (T / 4)]
        have hne : ((T / 2 + δt : ℝ) : ℂ) ≠ (T / 2 : ℂ) := by
          intro h
          have := congrArg Complex.re h
          simp at this
          linarith
        exact ⟨_, hVU ⟨hmem_V, hne⟩, hg_zero_on _ hmem_Icc⟩
      exact fun z ↦ AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero han
        isPreconnected_univ (Set.mem_univ _) hfreq (Set.mem_univ z)
    have hT0_lim : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..T₀, (F (φ k) (t : ℂ)).re)
        atTop (𝓝 (∫ t in (0 : ℝ)..T₀, (g (t : ℂ)).re)) :=
      tendsto_intervalIntegral_re_of_tendstoUniformlyOn hT₀.le
        (fun k ↦ Complex.continuous_re.comp
          ((hF_diff (φ k)).continuous.comp Complex.continuous_ofReal))
        (Complex.continuous_re.comp (hg_cont.comp Complex.continuous_ofReal))
        (hconv_unif T₀ hT₀.le)
    have hlim0 : ∫ t in (0 : ℝ)..T₀, (g (t : ℂ)).re = 0 := by simp [hg_all]
    rw [hlim0] at hT0_lim
    have hge_c0 : ∀ k : ℕ, c₀ ≤ ∫ t in (0 : ℝ)..T₀, (F (φ k) (t : ℂ)).re := fun k ↦ by
      have h := hobs (x (φ k))
      rw [hx_norm (φ k), one_pow, mul_one] at h
      have heq : (fun t : ℝ ↦ (F (φ k) (t : ℂ)).re) =
          fun t : ℝ ↦ ‖C (StronglyContinuousGroup.ofBoundedExp (-A) t (x (φ k)))‖ ^ 2 := by
        ext t; rw [hF_real]; rfl
      rwa [heq]
    have hc0_le := ge_of_tendsto hT0_lim (Filter.Eventually.of_forall hge_c0)
    linarith

/-- **Schrödinger observability implies heat observability for bounded operators**:
if `A : X →L[ℂ] X` is a bounded linear operator and `e^{-i t A}` is observable through
`C : X →L[ℂ] Y` at some time `T₀ > 0`, then the heat evolution `e^{-t A}` is observable through `C`
at every time `T > 0`. -/
theorem forall_heat_obs_of_schr_obs (A : X →L[ℂ] X)
    (C : X →L[ℂ] Y) {T₀ c₀ : ℝ} (hT₀ : 0 < T₀) (hc₀ : 0 < c₀)
    (hobs : ∀ x : X, c₀ * ‖x‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T₀, ‖C (StronglyContinuousGroup.ofBoundedExp (-A) t x)‖ ^ 2) :
    ∀ T : ℝ, 0 < T → ∃ c_T : ℝ, 0 < c_T ∧ ∀ x : X, c_T * ‖x‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..T, ‖C (NormedSpace.exp (-(t : ℂ) • A) x)‖ ^ 2 := by
  intro T hT
  by_contra hno
  push Not at hno
  have hfail : ∀ j : ℕ, ∃ x : X, ‖x‖ = 1 ∧
      ∫ t in (0 : ℝ)..T, ‖C (NormedSpace.exp (-(t : ℂ) • A) x)‖ ^ 2 <
        (1 / ((j + 1 : ℕ) : ℝ)) := by
    intro j
    obtain ⟨x, hx⟩ := hno (1 / ((j + 1 : ℕ) : ℝ)) (by positivity)
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        map_zero, intervalIntegral.integral_zero] at hx
      exact hx.not_ge le_rfl
    have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    refine ⟨(‖x‖⁻¹ : ℝ) • x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_cancel₀ hnpos.ne']
    · have hscale : (fun t : ℝ ↦ ‖C (NormedSpace.exp (-(t : ℂ) • A) ((‖x‖⁻¹ : ℝ) • x))‖ ^ 2) =
          fun t : ℝ ↦ (‖x‖ ^ 2)⁻¹ * ‖C (NormedSpace.exp (-(t : ℂ) • A) x)‖ ^ 2 := by
        ext t
        rw [(NormedSpace.exp (-(t : ℂ) • A)).map_smul_of_tower (‖x‖⁻¹ : ℝ) x,
          C.map_smul_of_tower (‖x‖⁻¹ : ℝ), norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), mul_pow, inv_pow]
      rw [hscale, intervalIntegral.integral_const_mul]
      calc (‖x‖ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T, ‖C (NormedSpace.exp (-(t : ℂ) • A) x)‖ ^ 2
          = (∫ t in (0 : ℝ)..T, ‖C (NormedSpace.exp (-(t : ℂ) • A) x)‖ ^ 2) / ‖x‖ ^ 2 :=
            inv_mul_eq_div _ _
        _ < (1 / ((j + 1 : ℕ) : ℝ) * ‖x‖ ^ 2) / ‖x‖ ^ 2 :=
            div_lt_div_of_pos_right hx (sq_pos_of_pos hnpos)
        _ = 1 / ((j + 1 : ℕ) : ℝ) := mul_div_cancel_right₀ _ (sq_pos_of_pos hnpos).ne'
  choose x hx_norm hx_int using hfail
  let F : ℕ → ℕ → ℝ → Y := fun k j t ↦ C ((A ^ k) (NormedSpace.exp (-(t : ℂ) • A) (x j)))
  have hF_cont : ∀ k j : ℕ, Continuous (F k j) := fun k j ↦ by
    let +nondep : NormedAlgebra ℚ (X →L[ℂ] X) := .restrictScalars ℚ ℂ _
    exact C.continuous.comp ((A ^ k).continuous.comp
      (((NormedSpace.exp_continuous.comp
        ((Complex.continuous_ofReal.neg).smul continuous_const))).clm_apply continuous_const))
  have hF_deriv : ∀ (k j : ℕ) (t : ℝ),
      HasDerivAt (F k j) (-F (k + 1) j t) t := fun k j t ↦ by
    have hexp_d : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (-(r : ℂ) • A))
        ((-1 : ℂ) • (A * NormedSpace.exp (-(t : ℂ) • A))) t := by
      have h0 := ((_root_.hasDerivAt_exp_smul_const' A (-(t : ℂ))).hasFDerivAt.restrictScalars
        ℝ).comp_hasDerivAt t (Complex.ofRealCLM.hasDerivAt.neg)
      convert h0 using 1
      · ext r; simp [neg_smul]
      · change (-1 : ℂ) • (A * NormedSpace.exp (-(t : ℂ) • A)) =
          (-Complex.ofRealCLM 1) • (A * NormedSpace.exp (-(t : ℂ) • A))
        simp [Complex.ofRealCLM_apply]
    have hcomp := (((C.comp (A ^ k)).comp (ContinuousLinearMap.apply ℂ X (x j))).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt t hexp_d
    convert hcomp using 1
    · ext r; rfl
    · change -F (k + 1) j t =
        C ((A ^ k) (((-1 : ℂ) • (A * NormedSpace.exp (-(t : ℂ) • A))) (x j)))
      rw [neg_one_smul, neg_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        map_neg, map_neg]
      change -C ((A ^ (k + 1)) (NormedSpace.exp (-(t : ℂ) • A) (x j))) =
        -C ((A ^ k) (A (NormedSpace.exp (-(t : ℂ) • A) (x j))))
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  let M_bd : ℕ → ℝ := fun k ↦ ‖C‖ * ‖A‖ ^ k * Real.exp (T * ‖A‖)
  have hM_nonneg : ∀ k : ℕ, 0 ≤ M_bd k := fun k ↦ by positivity
  have hF_bound : ∀ (k j : ℕ) (t : ℝ), t ∈ Set.Icc 0 T → ‖F k j t‖ ≤ M_bd k := fun k j t ht ↦ by
    have he1 : ‖NormedSpace.exp (-(t : ℂ) • A)‖ ≤ Real.exp (T * ‖A‖) := by
      refine (TauCeti.norm_exp_smul_le
        (by rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le) A _).trans
        (Real.exp_le_exp.mpr ?_)
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1, mul_comm T ‖A‖]
      exact mul_le_mul_of_nonneg_left ht.2 (norm_nonneg A)
    calc ‖C ((A ^ k) (NormedSpace.exp (-(t : ℂ) • A) (x j)))‖
        ≤ ‖C‖ * ‖(A ^ k) (NormedSpace.exp (-(t : ℂ) • A) (x j))‖ := C.le_opNorm _
      _ ≤ ‖C‖ * (‖A ^ k‖ * ‖NormedSpace.exp (-(t : ℂ) • A) (x j)‖) :=
          mul_le_mul_of_nonneg_left ((A ^ k).le_opNorm _) (norm_nonneg C)
      _ ≤ ‖C‖ * (‖A‖ ^ k * (Real.exp (T * ‖A‖) * 1)) := by
          gcongr
          · exact clm_norm_pow_le A k
          · exact ((NormedSpace.exp (-(t : ℂ) • A)).le_opNorm (x j)).trans
              (by rw [hx_norm j]; exact mul_le_mul_of_nonneg_right he1 zero_le_one)
      _ = M_bd k := by dsimp only [M_bd]; ring
  have hF_unif : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ t ∈ Set.Icc (0 : ℝ) T, ‖F k j t‖ < ε := by
    intro k
    induction k with
    | zero =>
        intro ε hε
        let h : ℝ := min (T / 2) (ε / (2 * (M_bd 1 + 1)))
        have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
        have hT_half : h ≤ T / 2 := min_le_left _ _
        have hM1_h : M_bd 1 * h ≤ ε / 2 := by
          have hle : h ≤ ε / (2 * (M_bd 1 + 1)) := min_le_right _ _
          have hden : 0 < 2 * (M_bd 1 + 1) := by positivity [hM_nonneg 1]
          calc M_bd 1 * h
              ≤ M_bd 1 * (ε / (2 * (M_bd 1 + 1))) := mul_le_mul_of_nonneg_left hle (hM_nonneg 1)
            _ ≤ (M_bd 1 + 1) * (ε / (2 * (M_bd 1 + 1))) := by gcongr; linarith
            _ = ε / 2 := by
                have hne : M_bd 1 + 1 ≠ 0 := by positivity
                field_simp [hne]
        let δ : ℝ := h * ε ^ 2 / 4
        have hδ_pos : 0 < δ := by positivity
        obtain ⟨J, hJ⟩ := exists_nat_gt (1 / δ)
        refine ⟨J, fun j hj t ht ↦ ?_⟩
        have hl2_lt : ∫ s in (0 : ℝ)..T, ‖F 0 j s‖ ^ 2 < δ := by
          have hlt1 := hx_int j
          have hj1 : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ δ := by
            rw [div_le_iff₀ (by positivity)]
            have : 1 / δ < ((j + 1 : ℕ) : ℝ) :=
              hJ.trans_le (by exact_mod_cast Nat.le_succ_of_le hj)
            nlinarith [(div_lt_iff₀ hδ_pos).mp this]
          simpa [F, pow_zero] using hlt1.trans_le hj1
        let a : ℝ := if t ≤ T / 2 then t else t - h
        let b : ℝ := if t ≤ T / 2 then t + h else t
        have ha0 : 0 ≤ a := by
          dsimp only [a]; split_ifs with hle <;> linarith [ht.1, hT_half]
        have hbT : b ≤ T := by
          dsimp only [b]; split_ifs with hle <;> linarith [ht.2, hT_half]
        have hba : b - a = h := by
          dsimp only [a, b]; split_ifs <;> ring
        have hab : a ≤ b := by linarith
        have ht_ab : t ∈ Set.Icc a b := by
          dsimp only [a, b]; split_ifs <;> constructor <;> linarith [hh_pos]
        have hsub_Icc : Set.Icc a b ⊆ Set.Icc (0 : ℝ) T := fun r hr ↦
          ⟨ha0.trans hr.1, hr.2.trans hbT⟩
        have hpt : ∀ r ∈ Set.Icc a b,
            ‖F 0 j t‖ ^ 2 ≤ 2 * ‖F 0 j r‖ ^ 2 + 2 * (M_bd 1 * h) ^ 2 := fun r hr ↦ by
          have hmv : ‖F 0 j r - F 0 j t‖ ≤ M_bd 1 * h := by
            have hmv0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun s _ ↦ (hF_deriv 0 j s).hasDerivWithinAt)
              (fun s hs ↦ by simpa using hF_bound 1 j s (hsub_Icc hs))
              (convex_Icc a b) ht_ab hr
            have hdist : ‖r - t‖ ≤ h := by
              rw [Real.norm_eq_abs, abs_sub_le_iff]
              constructor <;> linarith [hr.1, hr.2, ht_ab.1, ht_ab.2, hba]
            exact hmv0.trans (mul_le_mul_of_nonneg_left hdist (hM_nonneg 1))
          have htri : ‖F 0 j t‖ ≤ ‖F 0 j r‖ + M_bd 1 * h := by
            have h1 : ‖F 0 j t‖ ≤ ‖F 0 j r‖ + ‖F 0 j r - F 0 j t‖ := by
              simpa [norm_sub_rev] using norm_le_norm_add_norm_sub (F 0 j r) (F 0 j t)
            linarith
          have hsq : (‖F 0 j r‖ + M_bd 1 * h) ^ 2 ≤
              2 * ‖F 0 j r‖ ^ 2 + 2 * (M_bd 1 * h) ^ 2 := by
            nlinarith [sq_nonneg (‖F 0 j r‖ - M_bd 1 * h)]
          exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
        have hint_ab :
            h * ‖F 0 j t‖ ^ 2 ≤
              (2 * ∫ r in a..b, ‖F 0 j r‖ ^ 2) + h * (2 * (M_bd 1 * h) ^ 2) := by
          have hmono := intervalIntegral.integral_mono_on hab
            intervalIntegrable_const
            (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun r : ℝ ↦
              2 * ‖F 0 j r‖ ^ 2 + 2 * (M_bd 1 * h) ^ 2) a b)
            hpt
          have hlhs : ∫ _ in a..b, ‖F 0 j t‖ ^ 2 = h * ‖F 0 j t‖ ^ 2 := by
            simp [hba]
          have hrhs :
              ∫ r in a..b, (2 * ‖F 0 j r‖ ^ 2 + 2 * (M_bd 1 * h) ^ 2) =
                (2 * ∫ r in a..b, ‖F 0 j r‖ ^ 2) + h * (2 * (M_bd 1 * h) ^ 2) := by
            rw [intervalIntegral.integral_add (f := fun r : ℝ ↦ 2 * ‖F 0 j r‖ ^ 2)
              (g := fun _ : ℝ ↦ 2 * (M_bd 1 * h) ^ 2)
              (Continuous.intervalIntegrable (by fun_prop) a b)
              intervalIntegrable_const, intervalIntegral.integral_const_mul]
            simp [hba]; ring
          linarith
        have hint_le_T : ∫ r in a..b, ‖F 0 j r‖ ^ 2 ≤ ∫ r in (0 : ℝ)..T, ‖F 0 j r‖ ^ 2 :=
          intervalIntegral.integral_mono_interval ha0 hab hbT
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (((hF_cont 0 j).norm.pow 2).intervalIntegrable (μ := volume) 0 T)
        have hlt_h : h * ‖F 0 j t‖ ^ 2 < 2 * δ + h * (2 * (M_bd 1 * h) ^ 2) := by
          have h2 := mul_lt_mul_of_pos_left (hint_le_T.trans_lt hl2_lt) two_pos
          linarith [hint_ab, h2]
        have hlt_sq : ‖F 0 j t‖ ^ 2 < ε ^ 2 := by
          have hdiv := (lt_div_iff₀' hh_pos).mpr hlt_h
          have hid : (2 * δ + h * (2 * (M_bd 1 * h) ^ 2)) / h =
              ε ^ 2 / 2 + 2 * (M_bd 1 * h) ^ 2 := by
            dsimp only [δ]; field_simp [hh_pos.ne']; ring
          have h2 : 2 * (M_bd 1 * h) ^ 2 ≤ ε ^ 2 / 2 := by
            calc 2 * (M_bd 1 * h) ^ 2
                ≤ 2 * (ε / 2) ^ 2 := by gcongr
              _ = ε ^ 2 / 2 := by ring
          linarith
        exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt_sq
    | succ k ih =>
        intro ε hε
        let h : ℝ := min (T / 2) (ε / (2 * (M_bd (k + 2) + 1)))
        have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
        have hT_half : h ≤ T / 2 := min_le_left _ _
        have hMk_h : M_bd (k + 2) * h ≤ ε / 2 := by
          have hle : h ≤ ε / (2 * (M_bd (k + 2) + 1)) := min_le_right _ _
          have hden : 0 < 2 * (M_bd (k + 2) + 1) := by positivity [hM_nonneg (k + 2)]
          calc M_bd (k + 2) * h
              ≤ M_bd (k + 2) * (ε / (2 * (M_bd (k + 2) + 1))) :=
                mul_le_mul_of_nonneg_left hle (hM_nonneg (k + 2))
            _ ≤ (M_bd (k + 2) + 1) * (ε / (2 * (M_bd (k + 2) + 1))) := by gcongr; linarith
            _ = ε / 2 := by
                have hne : M_bd (k + 2) + 1 ≠ 0 := by positivity
                field_simp [hne]
        let η : ℝ := h * ε / 4
        have hη_pos : 0 < η := by positivity
        obtain ⟨J, hJ⟩ := ih η hη_pos
        refine ⟨J, fun j hj t ht ↦ ?_⟩
        let a : ℝ := if t ≤ T / 2 then t else t - h
        let b : ℝ := if t ≤ T / 2 then t + h else t
        have ha0 : 0 ≤ a := by
          dsimp only [a]; split_ifs with hle <;> linarith [ht.1, hT_half]
        have hbT : b ≤ T := by
          dsimp only [b]; split_ifs with hle <;> linarith [ht.2, hT_half]
        have hba : b - a = h := by
          dsimp only [a, b]; split_ifs <;> ring
        have hab : a ≤ b := by linarith
        have ht_ab : t ∈ Set.Icc a b := by
          dsimp only [a, b]; split_ifs <;> constructor <;> linarith [hh_pos]
        have hsub_Icc : Set.Icc a b ⊆ Set.Icc (0 : ℝ) T := fun r hr ↦
          ⟨ha0.trans hr.1, hr.2.trans hbT⟩
        have hftc : F k j b - F k j a = ∫ r in a..b, (-F (k + 1) j r) :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun r _ ↦ hF_deriv k j r)
            ((hF_cont (k + 1) j).neg.intervalIntegrable (μ := volume) a b)).symm
        have hconst : h • F (k + 1) j t = ∫ _ in a..b, F (k + 1) j t := by
          simp [intervalIntegral.integral_const, hba]
        have hid : h • F (k + 1) j t =
            (∫ r in a..b, (F (k + 1) j t - F (k + 1) j r)) - (F k j b - F k j a) := by
          rw [hftc, hconst, intervalIntegral.integral_sub intervalIntegrable_const
            ((hF_cont (k + 1) j).intervalIntegrable (μ := volume) a b),
            intervalIntegral.integral_neg]
          abel
        have hpt_bd : ∀ r ∈ Set.Icc a b, ‖F (k + 1) j t - F (k + 1) j r‖ ≤ M_bd (k + 2) * h := by
          intro r hr
          have hmv0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun s _ ↦ (hF_deriv (k + 1) j s).hasDerivWithinAt)
            (fun s hs ↦ by simpa using hF_bound (k + 2) j s (hsub_Icc hs))
            (convex_Icc a b) hr ht_ab
          have hdist : ‖t - r‖ ≤ h := by
            rw [Real.norm_eq_abs, abs_sub_le_iff]
            constructor <;> linarith [hr.1, hr.2, ht_ab.1, ht_ab.2, hba]
          exact hmv0.trans (mul_le_mul_of_nonneg_left hdist (hM_nonneg (k + 2)))
        have hint_norm :
            ‖∫ r in a..b, (F (k + 1) j t - F (k + 1) j r)‖ ≤ h * (M_bd (k + 2) * h) := by
          calc ‖∫ r in a..b, (F (k + 1) j t - F (k + 1) j r)‖
              ≤ (M_bd (k + 2) * h) * |b - a| :=
                intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
                  rw [Set.uIoc_of_le hab] at hr
                  exact hpt_bd r ⟨hr.1.le, hr.2⟩
            _ = h * (M_bd (k + 2) * h) := by
                rw [hba, abs_of_pos hh_pos, mul_comm]
        have hFa : ‖F k j a‖ < η := hJ j hj a ⟨ha0, hab.trans hbT⟩
        have hFb : ‖F k j b‖ < η := hJ j hj b ⟨ha0.trans hab, hbT⟩
        have hFba : ‖F k j b - F k j a‖ < 2 * η := by
          calc ‖F k j b - F k j a‖ ≤ ‖F k j b‖ + ‖F k j a‖ := norm_sub_le _ _
            _ < 2 * η := by linarith
        have hsmul_lt : h * ‖F (k + 1) j t‖ < h * (M_bd (k + 2) * h) + 2 * η := by
          have h1 : ‖h • F (k + 1) j t‖ ≤
              ‖∫ r in a..b, (F (k + 1) j t - F (k + 1) j r)‖ + ‖F k j b - F k j a‖ := by
            rw [hid]
            exact norm_sub_le _ _
          rw [norm_smul, Real.norm_of_nonneg hh_pos.le] at h1
          linarith
        have hdiv : ‖F (k + 1) j t‖ < M_bd (k + 2) * h + 2 * η / h := by
          calc ‖F (k + 1) j t‖ = (h * ‖F (k + 1) j t‖) / h := by field_simp [hh_pos.ne']
            _ < (h * (M_bd (k + 2) * h) + 2 * η) / h := div_lt_div_of_pos_right hsmul_lt hh_pos
            _ = M_bd (k + 2) * h + 2 * η / h := by field_simp [hh_pos.ne']
        have hη_eq : 2 * η / h = ε / 2 := by
          dsimp only [η]; field_simp [hh_pos.ne']; ring
        linarith
  have hF0 : ∀ k : ℕ, Tendsto (fun j ↦ C ((A ^ k) (x j))) atTop (𝓝 0) := fun k ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := hF_unif k ε hε
    refine ⟨J, fun j hj ↦ ?_⟩
    simpa [F, dist_zero_right] using hJ j hj 0 ⟨le_rfl, hT.le⟩
  let ε : ℝ := Real.sqrt (c₀ / (2 * T₀))
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hexp_hasSum :
      HasSum (fun k : ℕ ↦ (T₀ * ‖A‖) ^ k / (k.factorial : ℝ)) (Real.exp (T₀ * ‖A‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (T₀ * ‖A‖)
  have htail_lim :
      Tendsto (fun N : ℕ ↦ ‖C‖ * (Real.exp (T₀ * ‖A‖) -
        ∑ k ∈ Finset.range N, (T₀ * ‖A‖) ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ Real.exp (T₀ * ‖A‖) -
        ∑ k ∈ Finset.range N, (T₀ * ‖A‖) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Real.exp (T₀ * ‖A‖))).sub hexp_hasSum.tendsto_sum_nat
    simpa using h0.const_mul ‖C‖
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (by positivity)
  have hN_bd : ‖C‖ * (Real.exp (T₀ * ‖A‖) -
      ∑ k ∈ Finset.range N, (T₀ * ‖A‖) ^ k / (k.factorial : ℝ)) < ε / 2 := by
    have := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg C)
      (sub_nonneg.mpr ((hexp_hasSum.summable.sum_le_tsum (Finset.range N)
        (fun _ _ ↦ by positivity)).trans_eq hexp_hasSum.tsum_eq)))] at this
  let S_T0 : ℝ := ∑ k ∈ Finset.range N, T₀ ^ k / (k.factorial : ℝ) + 1
  have hS_pos : 0 < S_T0 := by positivity
  have hJ_fin : ∃ J : ℕ, ∀ j ≥ J, ∀ k < N, ‖C ((A ^ k) (x j))‖ < ε / (2 * S_T0) := by
    have hfin : ∀ k < N, ∃ Jk : ℕ, ∀ j ≥ Jk, ‖C ((A ^ k) (x j))‖ < ε / (2 * S_T0) := by
      intro k _
      obtain ⟨Jk, hJk⟩ := (Metric.tendsto_atTop.mp (hF0 k)) (ε / (2 * S_T0)) (by positivity)
      exact ⟨Jk, fun j hj ↦ by simpa [dist_zero_right] using hJk j hj⟩
    choose Jk hJk using hfin
    refine ⟨(Finset.range N).sup (fun k ↦ if hk : k < N then Jk k hk else 0),
      fun j hj k hk ↦ hJk k hk j ?_⟩
    have hle : Jk k hk ≤ (Finset.range N).sup (fun m ↦ if hm : m < N then Jk m hm else 0) := by
      have hm : k ∈ Finset.range N := Finset.mem_range.mpr hk
      have hsup := Finset.le_sup (f := fun m ↦ if hm : m < N then Jk m hm else 0) hm
      simpa [hk] using hsup
    exact hle.trans hj
  obtain ⟨J, hJ⟩ := hJ_fin
  have h_unif_schr : ∀ t ∈ Set.Icc (0 : ℝ) T₀,
      ‖C (StronglyContinuousGroup.ofBoundedExp (-A) t (x J))‖ < ε := by
    intro t ht
    let B : X →L[ℂ] X := (-Complex.I * (t : ℂ)) • A
    have hB_norm : ‖B‖ ≤ T₀ * ‖A‖ := by
      dsimp only [B]
      rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg A)
    have hexp_eq : StronglyContinuousGroup.ofBoundedExp (-A) t (x J) = NormedSpace.exp B (x J) := by
      rw [StronglyContinuousGroup.ofBoundedExp_apply]
      change (NormedSpace.exp ((t : ℂ) • (Complex.I • (-A)))) (x J) = _
      congr 2
      dsimp only [B]
      rw [smul_neg, ← neg_smul, smul_smul]
      congr 1
      ring
    let +nondep : NormedAlgebra ℚ (X →L[ℂ] X) := .restrictScalars ℚ ℂ _
    have hhas : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • B ^ k) (NormedSpace.exp B) :=
      NormedSpace.exp_series_hasSum_exp' B
    have hsplit : NormedSpace.exp B =
        ∑ k ∈ Finset.range N, (k.factorial⁻¹ : ℂ) • B ^ k +
          ∑' k : ℕ, (((k + N).factorial⁻¹ : ℂ) • B ^ (k + N)) := by
      have hsum := hhas.summable.sum_add_tsum_nat_add N
      rw [hhas.tsum_eq] at hsum
      exact hsum.symm
    let R_N : X →L[ℂ] X := ∑' k : ℕ, (((k + N).factorial⁻¹ : ℂ) • B ^ (k + N))
    have hR_sum : Summable (fun k : ℕ ↦ (T₀ * ‖A‖) ^ (k + N) / ((k + N).factorial : ℝ)) :=
      (hexp_hasSum.summable).comp_injective (add_left_injective N)
    have hR_norm_sum : Summable (fun k : ℕ ↦ ‖(((k + N).factorial⁻¹ : ℂ) • B ^ (k + N))‖) := by
      refine hR_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      have hp : ‖B ^ (k + N)‖ ≤ (T₀ * ‖A‖) ^ (k + N) :=
        (clm_norm_pow_le B (k + N)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hB_norm (k + N))
      simpa [div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hR_norm : ‖R_N‖ ≤ ∑' k : ℕ, (T₀ * ‖A‖) ^ (k + N) / ((k + N).factorial : ℝ) := by
      refine (norm_tsum_le_tsum_norm hR_norm_sum).trans ?_
      refine hR_norm_sum.tsum_mono hR_sum fun k ↦ ?_
      dsimp only
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      have hp : ‖B ^ (k + N)‖ ≤ (T₀ * ‖A‖) ^ (k + N) :=
        (clm_norm_pow_le B (k + N)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hB_norm (k + N))
      simpa [div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (Nat.cast_nonneg _))
    have htail_eq :
        ∑' k : ℕ, (T₀ * ‖A‖) ^ (k + N) / ((k + N).factorial : ℝ) =
          Real.exp (T₀ * ‖A‖) - ∑ k ∈ Finset.range N, (T₀ * ‖A‖) ^ k / (k.factorial : ℝ) := by
      have hs := hexp_hasSum.summable.sum_add_tsum_nat_add N
      rw [hexp_hasSum.tsum_eq] at hs
      linarith
    have hC_R : ‖C (R_N (x J))‖ < ε / 2 := by
      calc ‖C (R_N (x J))‖ ≤ ‖C‖ * ‖R_N (x J)‖ := C.le_opNorm _
        _ ≤ ‖C‖ * (‖R_N‖ * ‖x J‖) := mul_le_mul_of_nonneg_left (R_N.le_opNorm _) (norm_nonneg C)
        _ ≤ ‖C‖ * (Real.exp (T₀ * ‖A‖) -
            ∑ k ∈ Finset.range N, (T₀ * ‖A‖) ^ k / (k.factorial : ℝ)) := by
            rw [hx_norm J, mul_one, ← htail_eq]
            exact mul_le_mul_of_nonneg_left hR_norm (norm_nonneg C)
        _ < ε / 2 := hN_bd
    have hsum_bd :
        ‖C ((∑ k ∈ Finset.range N, (k.factorial⁻¹ : ℂ) • B ^ k) (x J))‖ < ε / 2 := by
      have hrew : C ((∑ k ∈ Finset.range N, (k.factorial⁻¹ : ℂ) • B ^ k) (x J)) =
          ∑ k ∈ Finset.range N,
            ((k.factorial⁻¹ : ℂ) * (-Complex.I * (t : ℂ)) ^ k) • C ((A ^ k) (x J)) := by
        simp only [sum_apply, map_sum, smul_apply, map_smul, B, smul_pow, smul_smul]
      rw [hrew]
      calc ‖∑ k ∈ Finset.range N,
              ((k.factorial⁻¹ : ℂ) * (-Complex.I * (t : ℂ)) ^ k) • C ((A ^ k) (x J))‖
          ≤ ∑ k ∈ Finset.range N,
              ‖((k.factorial⁻¹ : ℂ) * (-Complex.I * (t : ℂ)) ^ k) • C ((A ^ k) (x J))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, (T₀ ^ k / (k.factorial : ℝ)) * (ε / (2 * S_T0)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_mul,
              norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
            have hk_lt : k < N := Finset.mem_range.mp hk
            have hpow : t ^ k ≤ T₀ ^ k := pow_le_pow_left₀ ht.1 ht.2 k
            have hck : ‖C ((A ^ k) (x J))‖ ≤ ε / (2 * S_T0) := (hJ J le_rfl k hk_lt).le
            simpa [div_eq_mul_inv, mul_comm] using
              mul_le_mul (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Nat.cast_nonneg _)))
                hck (norm_nonneg _) (by positivity)
        _ = (∑ k ∈ Finset.range N, T₀ ^ k / (k.factorial : ℝ)) * (ε / (2 * S_T0)) := by
            rw [← Finset.sum_mul]
        _ < S_T0 * (ε / (2 * S_T0)) := by
            gcongr
            linarith
        _ = ε / 2 := by field_simp [hS_pos.ne']
    rw [hexp_eq, hsplit, add_apply, map_add]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hint_contr :
      ∫ t in (0 : ℝ)..T₀, ‖C (StronglyContinuousGroup.ofBoundedExp (-A) t (x J))‖ ^ 2 ≤
        T₀ * ε ^ 2 := by
    calc ∫ t in (0 : ℝ)..T₀, ‖C (StronglyContinuousGroup.ofBoundedExp (-A) t (x J))‖ ^ 2
        ≤ ∫ _ in (0 : ℝ)..T₀, ε ^ 2 :=
          intervalIntegral.integral_mono_on hT₀.le
            ((C.continuous.comp ((StronglyContinuousGroup.ofBoundedExp (-A)).continuous_orbit
              (x J))).norm.pow 2 |>.intervalIntegrable (μ := volume) 0 T₀)
            intervalIntegrable_const fun t ht ↦
              pow_le_pow_left₀ (norm_nonneg _) (h_unif_schr t ht).le 2
      _ = T₀ * ε ^ 2 := by simp [sub_zero]
  have hobsJ := hobs (x J)
  rw [hx_norm J, one_pow, mul_one] at hobsJ
  have hsq_eps : T₀ * ε ^ 2 = c₀ / 2 := by
    dsimp only [ε]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hT₀.ne']
  linarith

end BoundedObservability

/-! ### 5. Concrete witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Positive witness: `A = diag(0, 1)` on `EuclideanSpace ℂ (Fin 2)` with observation `x₀ + x₁`
is both Schrödinger observable and heat observable at every time `T > 0`. -/
theorem witness_bounded_schr_heat_pos :
    let diag2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else x i)
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
    let sum2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ x 0 + x 1
          map_add' := fun x y ↦ by simp; ring
          map_smul' := fun c x ↦ by simp; ring }
    (∀ T : ℝ, 0 < T → ∃ c_T : ℝ, 0 < c_T ∧ ∀ x : EuclideanSpace ℂ (Fin 2),
      c_T * ‖x‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T,
          ‖sum2 (StronglyContinuousGroup.ofBoundedExp (-diag2) t x)‖ ^ 2) ∧
    (∀ T : ℝ, 0 < T → ∃ c_T : ℝ, 0 < c_T ∧ ∀ x : EuclideanSpace ℂ (Fin 2),
      c_T * ‖x‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T, ‖sum2 (NormedSpace.exp (-(t : ℂ) • diag2) x)‖ ^ 2) := by
  intro diag2 sum2
  have hdiag_apply : ∀ (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2),
      diag2 x i = if i = 0 then 0 else x i := fun _ _ ↦ rfl
  have hsa : IsSelfAdjoint diag2 := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, diag2]
  have hobs_2pi : ∀ x : EuclideanSpace ℂ (Fin 2), (Real.pi / 2) * ‖x‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖sum2 (StronglyContinuousGroup.ofBoundedExp (-diag2) t x)‖ ^ 2 := by
    intro x
    have hnorm : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have horb : ∀ t : ℝ,
        sum2 (StronglyContinuousGroup.ofBoundedExp (-diag2) t x) =
          x 0 + Complex.exp (-(t : ℂ) * Complex.I) * x 1 := by
      intro t
      rw [StronglyContinuousGroup.ofBoundedExp_apply]
      change sum2 (NormedSpace.exp ((t : ℂ) • (Complex.I • (-diag2))) x) = _
      let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![x 0, 0]
      let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, x 1]
      have hx_split : x = e0 + e1 := by ext i; fin_cases i <;> simp [e0, e1]
      have he0 : ((t : ℂ) • (Complex.I • (-diag2))) e0 = 0 := by
        ext i; fin_cases i <;> simp [e0, hdiag_apply]
      have he1 : ((t : ℂ) • (Complex.I • (-diag2))) e1 = (-(t : ℂ) * Complex.I) • e1 := by
        ext i; fin_cases i <;> simp [e1, hdiag_apply]; ring
      rw [hx_split, map_add, ContinuousLinearMap.exp_apply_of_apply_eq_zero he0,
        ContinuousLinearMap.exp_apply_of_apply_eq_smul _ he1, Complex.exp_eq_exp_ℂ,
        map_add, map_smul]
      simp [sum2, e0, e1]
    have hexp_sq : ∀ t : ℝ,
        ‖x 0 + Complex.exp (-(t : ℂ) * Complex.I) * x 1‖ ^ 2 =
          ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 +
            2 * (star (x 0) * (Complex.exp (-(t : ℂ) * Complex.I) * x 1)).re := fun t ↦ by
      have hne : ‖Complex.exp (-(t : ℂ) * Complex.I) * x 1‖ = ‖x 1‖ := by
        rw [norm_mul, Complex.norm_exp]
        simp [Complex.mul_re]
      rw [norm_add_sq (𝕜 := ℂ), hne, RCLike.inner_apply, RCLike.re_to_complex]
      simp [Complex.mul_re]
      ring
    simp_rw [horb, hexp_sq]
    have hint_cos : ∫ t in (0 : ℝ)..(2 * Real.pi),
        (star (x 0) * (Complex.exp (-(t : ℂ) * Complex.I) * x 1)).re = 0 := by
      have hrew : ∀ t : ℝ,
          (star (x 0) * (Complex.exp (-(t : ℂ) * Complex.I) * x 1)).re =
            ((star (x 0) * x 1).re) * Real.cos t +
              ((star (x 0) * x 1).im) * Real.sin t := fun t ↦ by
        rw [show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
        ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_add
        ((Real.continuous_cos.const_mul _).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
        ((Real.continuous_sin.const_mul _).intervalIntegrable (μ := volume) 0 (2 * Real.pi)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp [integral_cos, integral_sin]
    rw [intervalIntegral.integral_add (f := fun _ : ℝ ↦ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
      (g := fun t : ℝ ↦ 2 * (star (x 0) * (Complex.exp (-(t : ℂ) * Complex.I) * x 1)).re)
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
      intervalIntegral.integral_const_mul, hint_cos]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_zero, add_zero, hnorm]
    nlinarith [Real.pi_pos, sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  refine ⟨forall_obs_ofBoundedExp_of_exists hsa sum2 (by positivity) (by positivity) hobs_2pi,
    forall_heat_obs_of_schr_obs diag2 sum2 (by positivity) (by positivity) hobs_2pi⟩

/-- Negative witness: `A = diag(0, 1)` observed via `C₁ x = x₀` fails heat observability at
`T = 1` on the eigenvector `(0, 1)`. -/
theorem witness_bounded_heat_neg :
    let diag2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else x i)
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
    let fst2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ x 0
          map_add' := fun x y ↦ by simp
          map_smul' := fun c x ↦ by simp }
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℂ (Fin 2),
      c * ‖x‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..1, ‖fst2 (NormedSpace.exp (-(t : ℂ) • diag2) x)‖ ^ 2 := by
  intro diag2 fst2 ⟨c, hc, h⟩
  let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hx := h e1
  have hnorm : ‖e1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [e1, Fin.sum_univ_two]
  have hker : ∀ t : ℝ, fst2 (NormedSpace.exp (-(t : ℂ) • diag2) e1) = 0 := fun t ↦ by
    have heig : (-(t : ℂ) • diag2) e1 = (-(t : ℂ)) • e1 := by
      ext i; fin_cases i <;> simp [e1, diag2]
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig, map_smul,
      show fst2 e1 = 0 by simp [fst2, e1], smul_zero]
  simp_rw [hker, norm_zero, zero_pow two_ne_zero, intervalIntegral.integral_zero, hnorm,
    mul_one] at hx
  linarith

end Witnesses

end SemigroupObservability

end
