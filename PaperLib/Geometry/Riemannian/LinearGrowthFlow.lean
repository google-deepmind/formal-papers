module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Completeness of Linear-Growth Vector Fields on Complete Riemannian Manifolds

Let `M` be a boundaryless `C¹` Riemannian manifold modeled on a Banach space `E`, whose metric
space structure is complete and coincides with the intrinsic Riemannian distance
(`[IsRiemannianManifold I M]`, `[CompleteSpace M]`). This module proves that `C¹` autonomous and
time-dependent vector fields whose Riemannian norms grow at most linearly with distance from a base
point are complete.

The proof bypasses the geodesic exponential map and finite dimensionality altogether:

1. Along any `C¹` curve `γ` on an open interval `Ioo a b` containing `0` whose Riemannian speed
   satisfies `‖γ'(t)‖ ≤ A * dist p (γ t) + B`, the path-length bound
   `edist (γ 0) (γ t) ≤ pathELength I γ 0 t` and the triangle inequality yield the integral
   inequality `dist p (γ t) ≤ dist p (γ 0) + ∫ s in 0..t, (A * dist p (γ s) + B)` for `0 ≤ t < b`
   (and symmetrically for `a < t ≤ 0` via time reversal `s ↦ γ (-s)`). An elementary integral
   Grönwall estimate bounds `dist p (γ t)` exponentially on `Ioo a b`.
2. On any bounded open subinterval `Ioo a b` containing `0`, the distance bound bounds the speed
   `‖γ'(t)‖` uniformly by a constant `K`, so `γ` is `K`-Lipschitz on `Ioo a b` by
   `TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le`. Hence `γ '' Ioo a b` is
   totally bounded and its closure is compact by `[CompleteSpace M]`.
3. For a `C¹` autonomous field `V` (or the suspension `timeDependentSuspensionField X` of a jointly
   `C¹` time-dependent field `X`), this compact confinement on every bounded subinterval straddling
   `0` contradicts the escape lemma at any finite right or left endpoint of the maximal interval of
   existence (`eventually_notMem_nhdsLT_maximalIntegralCurve`,
   `eventually_notMem_nhdsGT_maximalIntegralCurve`), forcing the maximal interval to be all of `ℝ`.

In particular, every theorem applies automatically to smooth finite-dimensional complete Riemannian
manifolds (where `[FiniteDimensional ℝ E]`, `[I.Boundaryless]`, and `[IsManifold I ∞ M]` supply
`[CompleteSpace E]`, `[BoundarylessManifold I M]`, and `[IsManifold I 1 M]`).

## Main declarations

* `RiemannianGeometry.dist_le_of_norm_curveVelocity_le_linear` (with alias
  `RiemannianGeometry.dist_le_of_isMIntegralCurveOn_norm_le_linear`): exponential distance bound
  `(dist p (γ 0) + B / max A 1) * Real.exp (max A 1 * |t|)` along a `C¹` curve with linearly
  bounded Riemannian speed on `Ioo a b` containing `0`.
* `RiemannianGeometry.dist_le_mul_exp_of_norm_curveVelocity_le_linear`: sharp `A ≥ 0` distance
  bound `(dist p (γ 0) + B * |t|) * Real.exp (A * |t|)` along a `C¹` curve with linearly bounded
  Riemannian speed.
* `RiemannianGeometry.isCompleteVectorField_of_norm_le_linear`: completeness of any `C¹` autonomous
  vector field satisfying `‖V x‖ ≤ A * dist p x + B` on a complete Riemannian manifold.
* `RiemannianGeometry.isCompleteVectorField_of_norm_le_mul_dist`: homogeneous linear-growth
  corollary (`B = 0`).
* `RiemannianGeometry.isCompleteVectorField_of_norm_le_const`: bounded-norm corollary (`A = 0`, no
  base point required).
* `RiemannianGeometry.isCompleteVectorField_timeDependentSuspensionField_of_local_linear`:
  completeness of the suspension of a jointly `C¹` time-dependent vector field with locally-in-time
  linear spatial growth.
* `RiemannianGeometry.isCompleteVectorField_timeDependentSuspensionField_of_norm_le_linear`:
  completeness of the suspension of a jointly `C¹` time-dependent vector field with uniform linear
  growth `‖X t x‖ ≤ A * dist p x + B`.
* `RiemannianGeometry.isCompleteVectorField_timeDependentSuspensionField_of_norm_le_mul_dist`,
  `RiemannianGeometry.isCompleteVectorField_timeDependentSuspensionField_of_norm_le_const`, and
  `RiemannianGeometry.timeDependentFlowDomain_eq_univ_of_norm_le_linear`: homogeneous, bounded, and
  global-domain corollaries for time-dependent vector fields.
* `RiemannianGeometry.isCompleteVectorField_linear_real` and
  `RiemannianGeometry.not_isCompleteVectorField_sq_real`: linear-growth example `x ↦ x`
  and quadratic-growth sharpness counterexample `x ↦ x ^ 2` on `ℝ`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218, 2012, Chapter 9,
  Theorem 9.16, Lemma 9.19, and Theorem 9.48.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018, Chapter 6,
  Theorem 6.19.
* Dan Cristofaro-Gardiner, *The symplectic Hadamard question*, arXiv:2607.12940 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace RiemannianGeometry

/-! ### Section 1: Elementary integral Grönwall bounds -/

/-- Continuity on `[0, T]` and interior derivative on `(0, T)` for the shifted primitive
`t ↦ C₀ + ∫ s in 0..t, f s` of a continuous function `f` on `[0, T]`. -/
private theorem continuousOn_and_hasDerivAt_const_add_integral {f : ℝ → ℝ} {T C₀ : ℝ}
    (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun t ↦ C₀ + ∫ s in (0 : ℝ)..t, f s) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun r ↦ C₀ + ∫ s in (0 : ℝ)..r, f s) (f t) t := by
  refine ⟨continuousOn_const.add ?_, fun t ht ↦ ?_⟩
  · have hint : IntegrableOn f (uIcc 0 T) volume := by
      rw [uIcc_of_le hT]
      exact hf.integrableOn_compact isCompact_Icc
    simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hint
  · have hsub : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1.le]
      exact Icc_subset_Icc_right ht.2.le
    have hint : IntervalIntegrable f volume 0 t := (hf.mono hsub).intervalIntegrable
    have hf_at : ContinuousAt f t := hf.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume := by
      rw [← nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)]
      exact hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hf_at).const_add C₀

/-- Elementary integral Grönwall inequality for a strictly positive linear rate `A > 0`: if `u` is
continuous on `[0, T]` and satisfies `u t ≤ C₀ + ∫ s in 0..t, (A * u s + B)` with `B ≥ 0`, then
`u T ≤ (C₀ + B / A) * Real.exp (A * T)`. -/
private theorem integral_gronwall_of_pos {u : ℝ → ℝ} {T C₀ A B : ℝ}
    (hT : 0 ≤ T) (hA : 0 < A) (hB : 0 ≤ B)
    (hu : ContinuousOn u (Icc 0 T))
    (hle : ∀ t ∈ Icc 0 T, u t ≤ C₀ + ∫ s in (0 : ℝ)..t, (A * u s + B)) :
    u T ≤ (C₀ + B / A) * Real.exp (A * T) := by
  let f : ℝ → ℝ := fun s ↦ A * u s + B
  let w : ℝ → ℝ := fun t ↦ C₀ + ∫ s in (0 : ℝ)..t, f s
  let g : ℝ → ℝ := fun t ↦ Real.exp (-A * t) * (w t + B / A)
  have hf_cont : ContinuousOn f (Icc 0 T) := (continuousOn_const.mul hu).add continuousOn_const
  obtain ⟨hw_cont, hw_d⟩ := continuousOn_and_hasDerivAt_const_add_integral (C₀ := C₀) hT hf_cont
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hw_cont.add continuousOn_const)
  have hg_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt g (Real.exp (-A * t) * (A * (u t - w t))) t := fun t ht ↦ by
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (-A * r)) (Real.exp (-A * t) * (-A)) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-A)).exp)
    refine (hexp_d.mul ((hw_d t ht).add_const (B / A))).congr_deriv ?_
    have hAne : A ≠ 0 := hA.ne'
    dsimp only [f]
    field_simp
    ring
  have hg_anti : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hg_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg_deriv t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr (hle t (Ioo_subset_Icc_self ht))))
  have hgT : g T ≤ C₀ + B / A := by
    simpa [g, w] using hg_anti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have hwT : w T + B / A ≤ (C₀ + B / A) * Real.exp (A * T) := by
    have hmul := mul_le_mul_of_nonneg_right hgT (Real.exp_nonneg (A * T))
    have hexp : Real.exp (-A * T) * Real.exp (A * T) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc w T + B / A
        = (Real.exp (-A * T) * (w T + B / A)) * Real.exp (A * T) := by
          rw [mul_right_comm, hexp, one_mul]
      _ ≤ (C₀ + B / A) * Real.exp (A * T) := hmul
  have hBA : 0 ≤ B / A := div_nonneg hB hA.le
  linarith [hle T (right_mem_Icc.mpr hT)]

/-- Elementary integral Grönwall inequality for any nonnegative linear rate `A ≥ 0`: if `u` is
continuous on `[0, T]` and satisfies `u t ≤ C₀ + ∫ s in 0..t, (A * u s + B)` with `B ≥ 0`, then
`u T ≤ (C₀ + B * T) * Real.exp (A * T)`. -/
private theorem integral_gronwall_of_nonneg {u : ℝ → ℝ} {T C₀ A B : ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ContinuousOn u (Icc 0 T))
    (hle : ∀ t ∈ Icc 0 T, u t ≤ C₀ + ∫ s in (0 : ℝ)..t, (A * u s + B)) :
    u T ≤ (C₀ + B * T) * Real.exp (A * T) := by
  let f : ℝ → ℝ := fun s ↦ A * u s + B
  let w : ℝ → ℝ := fun t ↦ C₀ + ∫ s in (0 : ℝ)..t, f s
  let h : ℝ → ℝ := fun t ↦ Real.exp (-A * t) * w t - B * t
  have hf_cont : ContinuousOn f (Icc 0 T) := (continuousOn_const.mul hu).add continuousOn_const
  obtain ⟨hw_cont, hw_d⟩ := continuousOn_and_hasDerivAt_const_add_integral (C₀ := C₀) hT hf_cont
  have hh_cont : ContinuousOn h (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hw_cont).sub
      (continuousOn_const.mul continuousOn_id)
  have hh_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt h (Real.exp (-A * t) * (A * (u t - w t)) + B * (Real.exp (-A * t) - 1)) t :=
    fun t ht ↦ by
      have hexp_d : HasDerivAt (fun r ↦ Real.exp (-A * r)) (Real.exp (-A * t) * (-A)) t := by
        simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-A)).exp)
      have hlin_d : HasDerivAt (fun r ↦ B * r) B t := by
        simpa using (hasDerivAt_id t).const_mul B
      refine ((hexp_d.mul (hw_d t ht)).sub hlin_d).congr_deriv ?_
      dsimp only [f]
      ring
  have hh_anti : AntitoneOn h (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hh_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hh_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hh_deriv t ht).deriv]
      have h1 : Real.exp (-A * t) * (A * (u t - w t)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
          (mul_nonpos_of_nonneg_of_nonpos hA (sub_nonpos.mpr (hle t (Ioo_subset_Icc_self ht))))
      have h2 : B * (Real.exp (-A * t) - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hB
          (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])))
      linarith
  have hhT : Real.exp (-A * T) * w T ≤ C₀ + B * T := by
    have := hh_anti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
    simp only [h, mul_zero, Real.exp_zero, one_mul, sub_zero] at this
    have hw0 : w 0 = C₀ := by simp [w]
    rw [hw0] at this
    linarith
  have hexp : Real.exp (-A * T) * Real.exp (A * T) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hwT : w T ≤ (C₀ + B * T) * Real.exp (A * T) := by
    calc w T = (Real.exp (-A * T) * w T) * Real.exp (A * T) := by
          rw [mul_right_comm, hexp, one_mul]
      _ ≤ (C₀ + B * T) * Real.exp (A * T) :=
          mul_le_mul_of_nonneg_right hhT (Real.exp_nonneg (A * T))
  exact (hle T (right_mem_Icc.mpr hT)).trans hwT

/-! ### Section 2: Distance bounds along `C¹` curves with linear speed growth -/

section DistanceBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Along a `C¹` curve on `Ioo a b` containing `0` whose Riemannian speed is bounded linearly by
`A * dist p (γ t) + B`, the distance to `p` satisfies the forward integral Grönwall inequality on
`[0, t]` for every `t ∈ [0, b)`. -/
private theorem dist_le_add_integral_of_norm_curveVelocity_le_linear
    {γ : ℝ → M} {a b : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Ioo a b))
    {p : M} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ s ∈ Ioo a b, ‖TauCeti.Manifold.curveVelocity I γ s‖ ≤ A * dist p (γ s) + B)
    {t : ℝ} (ht0 : 0 ≤ t) (htb : t < b) :
    dist p (γ t) ≤ dist p (γ 0) + ∫ s in (0 : ℝ)..t, (A * dist p (γ s) + B) := by
  have hsub : Icc 0 t ⊆ Ioo a b := fun s hs ↦ ⟨h0.1.trans_le hs.1, hs.2.trans_lt htb⟩
  have hdist_cont : ContinuousOn (fun s ↦ dist p (γ s)) (Icc 0 t) :=
    (continuous_dist.comp (continuous_const.prodMk continuous_id)).comp_continuousOn
      (hγ.continuousOn.mono hsub)
  have hf_cont : ContinuousOn (fun s ↦ A * dist p (γ s) + B) (Icc 0 t) :=
    (continuousOn_const.mul hdist_cont).add continuousOn_const
  have hf_nonneg : ∀ s, 0 ≤ A * dist p (γ s) + B := fun s ↦ by positivity
  have hint : IntegrableOn (fun s ↦ A * dist p (γ s) + B) (Ioo 0 t) :=
    (hf_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hedist : edist (γ 0) (γ t) ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..t, (A * dist p (γ s) + B)) := by
    calc edist (γ 0) (γ t)
        ≤ Manifold.pathELength I γ 0 t :=
          TauCeti.IsRiemannianManifold.edist_le_pathELength (hγ.mono hsub) ht0
      _ = ∫⁻ s in Ioo 0 t, ‖mfderiv 𝓘(ℝ, ℝ) I γ s 1‖ₑ :=
          Manifold.pathELength_eq_lintegral_mfderiv_Ioo
      _ ≤ ∫⁻ s in Ioo 0 t, ENNReal.ofReal (A * dist p (γ s) + B) := by
          refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
          have hvel : ‖mfderiv 𝓘(ℝ, ℝ) I γ s 1‖ₑ =
              ENNReal.ofReal ‖TauCeti.Manifold.curveVelocity I γ s‖ := by
            rw [ofReal_norm, TauCeti.Manifold.curveVelocity_apply]
            rfl
          rw [hvel]
          exact ENNReal.ofReal_le_ofReal (hbound s (hsub (Ioo_subset_Icc_self hs)))
      _ = ENNReal.ofReal (∫ s in (0 : ℝ)..t, (A * dist p (γ s) + B)) := by
          rw [intervalIntegral.integral_of_le ht0, integral_Ioc_eq_integral_Ioo,
            ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf_nonneg)]
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (A * dist p (γ s) + B) :=
    intervalIntegral.integral_nonneg ht0 (fun s _ ↦ hf_nonneg s)
  have hdist0t : dist (γ 0) (γ t) ≤ ∫ s in (0 : ℝ)..t, (A * dist p (γ s) + B) := by
    rw [edist_dist] at hedist
    exact (ENNReal.ofReal_le_ofReal_iff hint_nonneg).mp hedist
  linarith [dist_triangle p (γ 0) (γ t)]

omit [IsRiemannianManifold I M] in
/-- Reversing the time parameter `s ↦ γ (-s)` preserves `C¹` regularity and the linear Riemannian
speed bound on the reflected open interval `Ioo (-b) (-a)`. -/
private theorem rev_curve_contMDiffOn_and_speed_bound
    {γ : ℝ → M} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Ioo a b))
    {p : M} {A B : ℝ}
    (hbound : ∀ s ∈ Ioo a b, ‖TauCeti.Manifold.curveVelocity I γ s‖ ≤ A * dist p (γ s) + B) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun s ↦ γ (-s)) (Ioo (-b) (-a)) ∧
      ∀ s ∈ Ioo (-b) (-a),
        ‖TauCeti.Manifold.curveVelocity I (fun r ↦ γ (-r)) s‖ ≤ A * dist p (γ (-s)) + B := by
  have hmaps : MapsTo (fun s : ℝ ↦ -s) (Ioo (-b) (-a)) (Ioo a b) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hneg : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s : ℝ ↦ -s) (Ioo (-b) (-a)) :=
    (contMDiff_iff_contDiff.mpr contDiff_neg).contMDiffOn
  refine ⟨hγ.comp hneg hmaps, fun s hs ↦ ?_⟩
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (-s) :=
    (hγ.mdifferentiableOn one_ne_zero).mdifferentiableAt (Ioo_mem_nhds (hmaps hs).1 (hmaps hs).2)
  have hvel : TauCeti.Manifold.curveVelocity I (fun r ↦ γ (-r)) s =
      (-1 : ℝ) • TauCeti.Manifold.curveVelocity I γ (-s) :=
    TauCeti.Manifold.curveVelocity_comp (φ := fun r : ℝ ↦ -r) (c := -1) (hasDerivAt_id' s).neg hmd
  rw [hvel, norm_smul, norm_neg, norm_one, one_mul]
  exact hbound (-s) (hmaps hs)

/-- Two-sided reduction of a forward integral Grönwall estimate on `[0, r]` to any `t ∈ Ioo a b`
containing `0` via time reversal `s ↦ γ (-s)`. -/
private theorem dist_le_of_integral_gronwall_bound
    {γ : ℝ → M} {a b : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Ioo a b))
    {p : M} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ s ∈ Ioo a b, ‖TauCeti.Manifold.curveVelocity I γ s‖ ≤ A * dist p (γ s) + B)
    {Φ : ℝ → ℝ → ℝ}
    (hgron : ∀ {u : ℝ → ℝ} {r C₀ : ℝ}, 0 ≤ r → ContinuousOn u (Icc 0 r) →
      (∀ s ∈ Icc 0 r, u s ≤ C₀ + ∫ τ in (0 : ℝ)..s, (A * u τ + B)) → u r ≤ Φ C₀ r)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    dist p (γ t) ≤ Φ (dist p (γ 0)) |t| := by
  have hnonneg : ∀ {γ' : ℝ → M} {a' b' : ℝ},
      (0 : ℝ) ∈ Ioo a' b' →
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ' (Ioo a' b') →
      (∀ s ∈ Ioo a' b', ‖TauCeti.Manifold.curveVelocity I γ' s‖ ≤ A * dist p (γ' s) + B) →
      ∀ {r : ℝ}, 0 ≤ r → r < b' → dist p (γ' r) ≤ Φ (dist p (γ' 0)) r := by
    intro γ' a' b' h0' hγ' hbd' r hr0 hrb'
    have hsub : Icc 0 r ⊆ Ioo a' b' := fun s hs ↦ ⟨h0'.1.trans_le hs.1, hs.2.trans_lt hrb'⟩
    have hu_cont : ContinuousOn (fun s ↦ dist p (γ' s)) (Icc 0 r) :=
      (continuous_dist.comp (continuous_const.prodMk continuous_id)).comp_continuousOn
        (hγ'.continuousOn.mono hsub)
    exact hgron hr0 hu_cont fun s hs ↦
      dist_le_add_integral_of_norm_curveVelocity_le_linear h0' hγ' hA hB hbd' hs.1
        (hs.2.trans_lt hrb')
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0]
    exact hnonneg h0 hγ hbound ht0 ht.2
  · rw [abs_of_neg ht0]
    obtain ⟨hσ, hσbd⟩ := rev_curve_contMDiffOn_and_speed_bound hγ hbound
    have h0rev : (0 : ℝ) ∈ Ioo (-b) (-a) := ⟨by linarith [h0.2], by linarith [h0.1]⟩
    simpa only [neg_neg, neg_zero] using
      hnonneg h0rev hσ hσbd (r := -t) (by linarith) (by linarith [ht.1])

/-- **Exponential distance bound along a `C¹` curve with linearly bounded Riemannian speed.**
Along any `C¹` curve `γ` on an open interval `Ioo a b` containing `0` whose Riemannian speed
satisfies `‖γ'(s)‖ ≤ A * dist p (γ s) + B` (with `A : ℝ` arbitrary and `0 ≤ B`), the distance
from `p` satisfies `dist p (γ t) ≤ (dist p (γ 0) + B / max A 1) * Real.exp (max A 1 * |t|)` for
all `t ∈ Ioo a b`. -/
theorem dist_le_of_norm_curveVelocity_le_linear
    {γ : ℝ → M} {a b : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Ioo a b))
    {p : M} {A B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ s ∈ Ioo a b, ‖TauCeti.Manifold.curveVelocity I γ s‖ ≤ A * dist p (γ s) + B)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    dist p (γ t) ≤ (dist p (γ 0) + B / max A 1) * Real.exp (max A 1 * |t|) := by
  have hA' : 0 < max A 1 := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  have hAA' : A ≤ max A 1 := le_max_left A 1
  have hbound' : ∀ s ∈ Ioo a b,
      ‖TauCeti.Manifold.curveVelocity I γ s‖ ≤ max A 1 * dist p (γ s) + B := fun s hs ↦
    (hbound s hs).trans (by gcongr)
  exact dist_le_of_integral_gronwall_bound h0 hγ hA'.le hB hbound'
    (fun hr0 hu hle ↦ integral_gronwall_of_pos hr0 hA' hB hu hle) ht

/-- Alias for `dist_le_of_norm_curveVelocity_le_linear`. -/
theorem dist_le_of_isMIntegralCurveOn_norm_le_linear
    {γ : ℝ → M} {a b : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Ioo a b))
    {p : M} {A B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ s ∈ Ioo a b, ‖TauCeti.Manifold.curveVelocity I γ s‖ ≤ A * dist p (γ s) + B)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    dist p (γ t) ≤ (dist p (γ 0) + B / max A 1) * Real.exp (max A 1 * |t|) :=
  dist_le_of_norm_curveVelocity_le_linear h0 hγ hB hbound ht

/-- **Sharp exponential distance bound along a `C¹` curve with linearly bounded Riemannian speed.**
For any `0 ≤ A` and `0 ≤ B` (including `A = 0`), a `C¹` curve `γ` on `Ioo a b` containing `0`
satisfying `‖γ'(s)‖ ≤ A * dist p (γ s) + B` satisfies
`dist p (γ t) ≤ (dist p (γ 0) + B * |t|) * Real.exp (A * |t|)` for all `t ∈ Ioo a b`. -/
theorem dist_le_mul_exp_of_norm_curveVelocity_le_linear
    {γ : ℝ → M} {a b : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Ioo a b))
    {p : M} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ s ∈ Ioo a b, ‖TauCeti.Manifold.curveVelocity I γ s‖ ≤ A * dist p (γ s) + B)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    dist p (γ t) ≤ (dist p (γ 0) + B * |t|) * Real.exp (A * |t|) :=
  dist_le_of_integral_gronwall_bound h0 hγ hA hB hbound
    (fun hr0 hu hle ↦ integral_gronwall_of_nonneg hr0 hA hB hu hle) ht

/-- On a complete Riemannian manifold, the image of a bounded open interval `Ioo a b` containing `0`
under a `C¹` curve with linearly bounded Riemannian speed has compact closure. -/
private theorem isCompact_closure_image_Ioo_of_norm_curveVelocity_le_linear [CompleteSpace M]
    {γ : ℝ → M} {a b : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Ioo a b))
    {p : M} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ s ∈ Ioo a b, ‖TauCeti.Manifold.curveVelocity I γ s‖ ≤ A * dist p (γ s) + B) :
    IsCompact (closure (γ '' Ioo a b)) := by
  let M_t : ℝ := max |a| |b|
  let R : ℝ := (dist p (γ 0) + B / max A 1) * Real.exp (max A 1 * M_t)
  have hA' : 0 ≤ max A 1 := le_trans zero_le_one (le_max_right A 1)
  have hC₀ : 0 ≤ dist p (γ 0) + B / max A 1 := add_nonneg dist_nonneg (div_nonneg hB hA')
  let K : ℝ≥0 := ⟨A * R + B, add_nonneg (mul_nonneg hA (mul_nonneg hC₀ (Real.exp_nonneg _))) hB⟩
  have hspeed : ∀ t ∈ Ioo a b, ‖TauCeti.Manifold.curveVelocity I γ t‖ ≤ K := fun t ht ↦ by
    have habs : |t| ≤ M_t := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
        by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩
    have hdist : dist p (γ t) ≤ R :=
      (dist_le_of_norm_curveVelocity_le_linear h0 hγ hB hbound ht).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hA')) hC₀)
    exact (hbound t ht).trans (by change A * dist p (γ t) + B ≤ A * R + B; gcongr)
  have hlip : LipschitzOnWith K γ (Ioo a b) :=
    TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le ordConnected_Ioo
      (fun t ht ↦ hγ.contMDiffAt (Ioo_mem_nhds ht.1 ht.2)) hspeed
  have htb : TotallyBounded (γ '' Ioo a b) := by
    have huniv : TotallyBounded (univ : Set (Ioo a b)) := by
      simpa using totallyBounded_preimage
        (f := (Subtype.val : Ioo a b → ℝ)) isUniformEmbedding_subtypeVal.isUniformInducing
        ((isCompact_Icc (a := a) (b := b)).totallyBounded.subset Ioo_subset_Icc_self)
    simpa using huniv.image hlip.to_restrict.uniformContinuous
  exact isCompact_iff_totallyBounded_isComplete.2 ⟨htb.closure, isClosed_closure.isComplete⟩

end DistanceBounds

/-- If every bounded open subinterval of `maximalIntegralCurveInterval V x` containing `0` is
confined to a compact set, then `maximalIntegralCurveInterval V x = univ`. -/
private theorem maximalIntegralCurveInterval_eq_univ_of_forall_Ioo_exists_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold I 1 M] [BoundarylessManifold I M]
    {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, V x⟩ : TangentBundle I M))) (x : M)
    (hconfine : ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      Ioo a b ⊆ maximalIntegralCurveInterval V x →
      ∃ K : Set M, IsCompact K ∧ ∀ t ∈ Ioo a b, maximalIntegralCurve V x t ∈ K) :
    maximalIntegralCurveInterval V x = univ := by
  have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval V x :=
    zero_mem_maximalIntegralCurveInterval hV.contMDiffAt
  refine maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow ?_ ?_
  · intro hbdd
    have hlub := isLUB_csSup ⟨0, h0⟩ hbdd
    obtain ⟨a, ha, hb0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
    obtain ⟨K, hK, hmem⟩ := hconfine ⟨ha, hb0⟩ hsub
    obtain ⟨t, ht1, ht2⟩ := ((eventually_notMem_nhdsLT_maximalIntegralCurve hV hlub hK).and
      (Filter.eventually_iff.2 (Ioo_mem_nhdsLT (ha.trans hb0)))).exists
    exact ht1 (hmem t ht2)
  · intro hbdd
    have hglb := isGLB_csInf ⟨0, h0⟩ hbdd
    obtain ⟨b, hb, ha0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB hglb
    obtain ⟨K, hK, hmem⟩ := hconfine ⟨ha0, hb⟩ hsub
    obtain ⟨t, ht1, ht2⟩ := ((eventually_notMem_nhdsGT_maximalIntegralCurve hV hglb hK).and
      (Filter.eventually_iff.2 (Ioo_mem_nhdsGT (ha0.trans hb)))).exists
    exact ht1 (hmem t ht2)

/-! ### Section 3: Completeness of autonomous linear-growth vector fields -/

section Autonomous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [BoundarylessManifold I M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

omit [CompleteSpace E] [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
/-- An integral curve of a `C¹` vector field on an open interval `Ioo a b` is `C¹` on `Ioo a b`
and its `curveVelocity` equals the vector field along the curve. -/
private theorem contMDiffOn_and_curveVelocity_of_isMIntegralCurveOn
    {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)))
    {γ : ℝ → M} {a b : ℝ} (hγ : IsMIntegralCurveOn γ V (Ioo a b)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Ioo a b) ∧
      ∀ t ∈ Ioo a b, TauCeti.Manifold.curveVelocity I γ t = V (γ t) := by
  have _ : IsManifold I ((0 + 1 : ℕ) : ℕ∞ω) M := IsManifold.of_le (n := 1) (by norm_cast)
  have hc1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Ioo a b) := by
    simpa using TauCeti.Manifold.contMDiffOn_succ_of_isMIntegralCurveOn 0
      hγ (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
      (fun _ _ ↦ (hV.of_le zero_le_one).contMDiffAt)
  refine ⟨hc1, fun t ht ↦ ?_⟩
  have hd := (hγ.isMIntegralCurveAt (Ioo_mem_nhds ht.1 ht.2)).hasMFDerivAt
  simpa only [TauCeti.Manifold.curveVelocityWithin_univ] using
    TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt hd.hasMFDerivWithinAt
      uniqueDiffWithinAt_univ

/-- **Completeness of linear-growth autonomous vector fields.** On a complete boundaryless `C¹`
Riemannian manifold, every `C¹` vector field `V` whose Riemannian norm satisfies
`‖V x‖ ≤ A * dist p x + B` (with `0 ≤ A`, `0 ≤ B`) for some base point `p` is complete. -/
theorem isCompleteVectorField_of_norm_le_linear
    {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)))
    {p : M} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ x : M, ‖V x‖ ≤ A * dist p x + B) :
    TauCeti.IsCompleteVectorField V := by
  rw [TauCeti.isCompleteVectorField_iff_maximalIntegralCurveInterval]
  intro x
  refine maximalIntegralCurveInterval_eq_univ_of_forall_Ioo_exists_isCompact hV x fun h0ab hsub ↦ ?_
  obtain ⟨hc1, hvel⟩ := contMDiffOn_and_curveVelocity_of_isMIntegralCurveOn hV
    ((isMIntegralCurveOn_maximalIntegralCurve hV).mono hsub)
  refine ⟨closure (maximalIntegralCurve V x '' Ioo _ _),
    isCompact_closure_image_Ioo_of_norm_curveVelocity_le_linear (p := p) h0ab hc1 hA hB
      (fun s hs ↦ by rw [hvel s hs]; exact hbound _),
    fun t ht ↦ subset_closure (mem_image_of_mem _ ht)⟩

/-- **Homogeneous linear-growth completeness.** On a complete boundaryless `C¹` Riemannian manifold,
every `C¹` vector field `V` satisfying `‖V x‖ ≤ A * dist p x` (`0 ≤ A`) is complete. -/
theorem isCompleteVectorField_of_norm_le_mul_dist
    {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)))
    {p : M} {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x : M, ‖V x‖ ≤ A * dist p x) :
    TauCeti.IsCompleteVectorField V :=
  isCompleteVectorField_of_norm_le_linear hV hA le_rfl (fun x ↦ by simpa using hbound x)

/-- **Bounded-norm completeness.** On a complete boundaryless `C¹` Riemannian manifold, every `C¹`
vector field `V` with uniformly bounded Riemannian norm `‖V x‖ ≤ B` is complete. -/
theorem isCompleteVectorField_of_norm_le_const
    {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)))
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x : M, ‖V x‖ ≤ B) :
    TauCeti.IsCompleteVectorField V := by
  rcases isEmpty_or_nonempty M with hM | hM
  · rw [TauCeti.isCompleteVectorField_iff_maximalIntegralCurveInterval]
    exact fun x ↦ isEmptyElim x
  · obtain ⟨p⟩ := hM
    exact isCompleteVectorField_of_norm_le_linear hV (p := p) le_rfl hB
      (fun x ↦ by simpa using hbound x)

end Autonomous

/-! ### Section 4: Completeness of time-dependent linear-growth vector fields -/

section TimeDependent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [BoundarylessManifold I M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Completeness of time-dependent vector fields with locally-in-time linear spatial growth.**
If `X` is a jointly `C¹` time-dependent vector field on a complete boundaryless `C¹` Riemannian
manifold such that on every compact time interval `[t₁, t₂]` there exist `A ≥ 0` and `B ≥ 0` with
`‖X t x‖ ≤ A * dist p x + B` for all `t ∈ [t₁, t₂]` and `x ∈ M`, then its suspension field
`TauCeti.timeDependentSuspensionField X` is complete. -/
theorem isCompleteVectorField_timeDependentSuspensionField_of_local_linear
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)))
    {p : M}
    (hbound : ∀ t₁ t₂ : ℝ, ∃ A ≥ 0, ∃ B ≥ 0,
      ∀ t ∈ Icc t₁ t₂, ∀ x : M, ‖X t x‖ ≤ A * dist p x + B) :
    TauCeti.IsCompleteVectorField (TauCeti.timeDependentSuspensionField X) := by
  have hW := TauCeti.contMDiff_timeDependentSuspensionField hX
  rw [TauCeti.isCompleteVectorField_iff_maximalIntegralCurveInterval]
  rintro ⟨t₀, x₀⟩
  set W := TauCeti.timeDependentSuspensionField X
  set c : ℝ → ℝ × M := maximalIntegralCurve W (t₀, x₀)
  refine maximalIntegralCurveInterval_eq_univ_of_forall_Ioo_exists_isCompact hW (t₀, x₀) ?_
  intro a b h0ab hsub
  have hc_int : IsMIntegralCurveOn c W (Ioo a b) :=
    (isMIntegralCurveOn_maximalIntegralCurve hW).mono hsub
  have _ : IsManifold (𝓘(ℝ, ℝ).prod I) ((0 + 1 : ℕ) : ℕ∞ω) (ℝ × M) :=
    IsManifold.of_le (n := 1) (by norm_cast)
  have hc_c1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) 1 c (Ioo a b) := by
    simpa using TauCeti.Manifold.contMDiffOn_succ_of_isMIntegralCurveOn 0
      hc_int (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
      (fun _ _ ↦ (hW.of_le zero_le_one).contMDiffAt)
  have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (Prod.snd ∘ c) (Ioo a b) :=
    contMDiff_snd.comp_contMDiffOn hc_c1
  have hfst : ∀ s ∈ Ioo a b, (c s).1 = t₀ + s := fun s hs ↦ by
    have hdom : (s, (t₀, x₀)) ∈ TauCeti.flowDomain W := TauCeti.mem_flowDomain.2 (hsub hs)
    simpa [c, TauCeti.flowOf_apply] using TauCeti.fst_flowOf_timeDependentSuspensionField hdom
  obtain ⟨A, hA, B, hB, hAB⟩ := hbound (t₀ + a) (t₀ + b)
  have hspeed : ∀ s ∈ Ioo a b,
      ‖TauCeti.Manifold.curveVelocity I (Prod.snd ∘ c) s‖ ≤
        A * dist p ((Prod.snd ∘ c) s) + B := fun s hs ↦ by
    have hd := (hc_int.isMIntegralCurveAt (Ioo_mem_nhds hs.1 hs.2)).hasMFDerivAt.snd_curve
    have hvel : TauCeti.Manifold.curveVelocity I (Prod.snd ∘ c) s = X (c s).1 (c s).2 := by
      simpa only [W, TauCeti.Manifold.curveVelocityWithin_univ,
        TauCeti.timeDependentSuspensionField_snd] using
        TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt hd.hasMFDerivWithinAt
          uniqueDiffWithinAt_univ
    rw [hvel, Function.comp_apply, hfst s hs]
    exact hAB (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (c s).2
  have hKγ : IsCompact (closure ((Prod.snd ∘ c) '' Ioo a b)) :=
    isCompact_closure_image_Ioo_of_norm_curveVelocity_le_linear (p := p) h0ab hγ_c1 hA hB hspeed
  refine ⟨Icc (t₀ + a) (t₀ + b) ×ˢ closure ((Prod.snd ∘ c) '' Ioo a b),
    isCompact_Icc.prod hKγ, fun s hs ↦ ?_⟩
  exact ⟨by rw [hfst s hs]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    subset_closure (mem_image_of_mem (Prod.snd ∘ c) hs)⟩

/-- **Completeness of linear-growth time-dependent vector fields.** If `X` is a jointly `C¹`
time-dependent vector field on a complete boundaryless `C¹` Riemannian manifold satisfying
`‖X t x‖ ≤ A * dist p x + B` (with `0 ≤ A`, `0 ≤ B`) for all `t : ℝ` and `x : M`, then its
suspension field `TauCeti.timeDependentSuspensionField X` is complete. -/
theorem isCompleteVectorField_timeDependentSuspensionField_of_norm_le_linear
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)))
    {p : M} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ (t : ℝ) (x : M), ‖X t x‖ ≤ A * dist p x + B) :
    TauCeti.IsCompleteVectorField (TauCeti.timeDependentSuspensionField X) :=
  isCompleteVectorField_timeDependentSuspensionField_of_local_linear hX (p := p)
    fun _ _ ↦ ⟨A, hA, B, hB, fun t _ x ↦ hbound t x⟩

/-- **Homogeneous linear-growth completeness for time-dependent vector fields.** -/
theorem isCompleteVectorField_timeDependentSuspensionField_of_norm_le_mul_dist
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)))
    {p : M} {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ (t : ℝ) (x : M), ‖X t x‖ ≤ A * dist p x) :
    TauCeti.IsCompleteVectorField (TauCeti.timeDependentSuspensionField X) :=
  isCompleteVectorField_timeDependentSuspensionField_of_norm_le_linear hX hA le_rfl
    fun t x ↦ by simpa using hbound t x

/-- **Bounded-norm completeness for time-dependent vector fields.** Every jointly `C¹`
time-dependent vector field with uniformly bounded Riemannian norm `‖X t x‖ ≤ B` on a complete
boundaryless `C¹` Riemannian manifold has a complete suspension. -/
theorem isCompleteVectorField_timeDependentSuspensionField_of_norm_le_const
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)))
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (t : ℝ) (x : M), ‖X t x‖ ≤ B) :
    TauCeti.IsCompleteVectorField (TauCeti.timeDependentSuspensionField X) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · rw [TauCeti.isCompleteVectorField_iff_maximalIntegralCurveInterval]
    exact fun q ↦ isEmptyElim q.2
  · obtain ⟨p⟩ := hM
    exact isCompleteVectorField_timeDependentSuspensionField_of_norm_le_linear hX (p := p) le_rfl
      hB fun t x ↦ by simpa using hbound t x

/-- Under uniform linear growth `‖X t x‖ ≤ A * dist p x + B`, the maximal time-dependent flow of a
jointly `C¹` field `X` is defined for all initial times, final times, and initial points. -/
theorem timeDependentFlowDomain_eq_univ_of_norm_le_linear
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)))
    {p : M} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ (t : ℝ) (x : M), ‖X t x‖ ≤ A * dist p x + B) :
    TauCeti.timeDependentFlowDomain X = univ :=
  TauCeti.timeDependentFlowDomain_eq_univ
    (isCompleteVectorField_timeDependentSuspensionField_of_norm_le_linear hX hA hB hbound)

end TimeDependent

/-! ### Section 5: Examples and sharpness on `ℝ` -/

section RealExamples

/-- **Linear-growth example on `ℝ`.** The linear vector field `x ↦ x` on `ℝ` satisfies
`‖V x‖ = 1 * dist 0 x` and is therefore complete by `isCompleteVectorField_of_norm_le_mul_dist`. -/
theorem isCompleteVectorField_linear_real :
    TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ (x : TangentSpace 𝓘(ℝ, ℝ) x)) := by
  have hV : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1
      (fun x : ℝ ↦ (⟨x, (x : TangentSpace 𝓘(ℝ, ℝ) x)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_id
  refine isCompleteVectorField_of_norm_le_mul_dist (p := (0 : ℝ)) (A := 1) hV zero_le_one
    fun x ↦ ?_
  rw [one_mul, Real.dist_eq, zero_sub, abs_neg, ← Real.norm_eq_abs]
  exact le_of_eq (norm_tangentSpace_vectorSpace (F := ℝ))

/-- **Quadratic-growth sharpness counterexample on `ℝ`.** The `C¹` vector field `x ↦ x ^ 2` on `ℝ`
is not complete: its integral curve `t ↦ (1 - t)⁻¹` starting at `1` blows up as `t → 1⁻`, showing
that the linear growth hypothesis cannot be relaxed to superlinear polynomial growth. -/
theorem not_isCompleteVectorField_sq_real :
    ¬ TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, ℝ))
      (fun x : ℝ ↦ (x ^ 2 : TangentSpace 𝓘(ℝ, ℝ) x)) := by
  set V : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x := fun x ↦ x ^ 2
  have hV : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1
      (fun x : ℝ ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 (contDiff_id.pow 2)
  intro hcomp
  have hglobal : IsMIntegralCurve (maximalIntegralCurve V 1) V :=
    TauCeti.isMIntegralCurve_maximalIntegralCurve_of_eq_univ hV
      (hcomp.maximalIntegralCurveInterval_eq_univ 1)
  have hcont : Continuous (maximalIntegralCurve V 1) :=
    continuousOn_univ.mp (isMIntegralCurve_iff_isMIntegralCurveOn.mp hglobal).continuousOn
  let δ : ℝ → ℝ := fun t ↦ (1 - t)⁻¹
  have hδ : IsMIntegralCurveOn δ V (Ioo (-1) 1) := fun t ht ↦ by
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    have hd : HasDerivAt δ (δ t ^ 2) t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      refine (h1.inv hne).congr_deriv ?_
      dsimp only [δ]
      field_simp
    exact (hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt).hasMFDerivWithinAt
  have heq : EqOn (maximalIntegralCurve V 1) δ (Ioo (-1) 1) :=
    hδ.eqOn_maximalIntegralCurve hV (by constructor <;> norm_num) (by simp [δ])
  have hlim : Tendsto (maximalIntegralCurve V 1) (𝓝[<] (1 : ℝ))
      (𝓝 (maximalIntegralCurve V 1 1)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      maximalIntegralCurve V 1 t < maximalIntegralCurve V 1 1 + 1 :=
    hlim.eventually (Iio_mem_nhds (lt_add_one _))
  let M₀ : ℝ := max (maximalIntegralCurve V 1 1 + 1) 1
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnear : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (max (-1) (1 - (M₀ + 1)⁻¹)) 1 :=
    Ioo_mem_nhdsLT (max_lt (by norm_num) (by linarith [inv_pos.mpr (by linarith : 0 < M₀ + 1)]))
  obtain ⟨t, htlt, htmem⟩ := (hbound.and hnear).exists
  have htIoo : t ∈ Ioo (-1) 1 := ⟨lt_of_le_of_lt (le_max_left _ _) htmem.1, htmem.2⟩
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr htmem.2
  have h1mt_lt : 1 - t < (M₀ + 1)⁻¹ := by
    have := lt_of_le_of_lt (le_max_right (-1) (1 - (M₀ + 1)⁻¹)) htmem.1
    linarith
  have hδ_gt : M₀ + 1 < δ t := by
    dsimp only [δ]
    rw [lt_inv_comm₀ (by linarith) h1mt_pos]
    exact h1mt_lt
  rw [heq htIoo] at htlt
  linarith [le_max_left (maximalIntegralCurve V 1 1 + 1) 1]

end RealExamples

end RiemannianGeometry

end
