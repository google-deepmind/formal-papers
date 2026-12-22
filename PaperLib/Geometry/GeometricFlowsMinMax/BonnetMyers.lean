module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
public import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Bonnet-Myers Geodesic Length Bound and Gradient Integration

This module establishes the classical second-variation machinery and Bonnet-Myers bound on a
compact boundaryless Riemannian manifold `M`:
1. **Parallel transport along an all-time geodesic** (`exists_parallel_along_maximalGeodesic`) by
   inductively patching `IsNormalDomain.radialParallelLinearMap` using a uniform normal radius.
2. **Second variation of energy for an exponential variation**
   (`hasDerivAt_deriv_energy_exponentialVariation_compact`).
3. **Myers' minimizing geodesic length bound** (`minimizing_geodesic_length_le_of_ricci_ge`):
   along a minimizing geodesic segment `γ(t) = exp_p(t v)` (`t ∈ [0, 1]`), if
   `Ric(γ'(t), γ'(t)) ≥ (n - 1) k ‖γ'(t)‖²` (`n ≥ 2`, `k > 0`) for all `t ∈ [0, 1]`, then
   `‖v‖ ≤ π / √k`.
4. **Global Bonnet-Myers diameter bound** (`riemannianEDist_le_pi_div_sqrt_of_ricci_ge`) and
   **gradient integration along geodesics** (`abs_sub_le_mul_norm_of_mgradient_le`).
-/

public noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold
  MeasureTheory Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Real RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

section BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### 1. Parallel Transport Along a Maximal Geodesic on a Compact Manifold -/

/-- Speed constancy along an all-time maximal geodesic on a compact boundaryless manifold. -/
private theorem norm_curveVelocity_maximalGeodesic_of_compactSpace [CompactSpace M]
    (p : M) (v : TangentSpace I p) (t : ℝ) :
    ‖curveVelocity I (maximalGeodesic I M p v) t‖ = ‖v‖ := by
  have hgeo_int : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace p, preimage_univ]
  have hsq := inner_curveVelocity_maximalGeodesic_self (I := I) (M := M) (p := p) (v := v)
    (t := t) (by rw [hgeo_int]; trivial)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Differentiability of an all-time maximal geodesic on a compact boundaryless manifold. -/
private theorem mdiffAt_maximalGeodesic_of_compactSpace [CompactSpace M]
    (p : M) (v : TangentSpace I p) (t : ℝ) :
    MDiffAt (maximalGeodesic I M p v) t :=
  ((isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace p v
    ).isGeodesicCurveOn.contMDiffOn.contMDiffAt univ_mem).mdifferentiableAt (by norm_num)

omit [I.Boundaryless] [T2Space M] in
/-- Auxiliary transport of an existential parallel-field statement across equality of curves. -/
private theorem exists_parallel_congr {γ₁ γ₂ : ℝ → M} (hγ : γ₁ = γ₂) {s : Set ℝ} {t₀ : ℝ}
    {q : M} (u : TangentSpace I q)
    (h : ∃ U : ∀ t, TangentSpace I (γ₁ t),
      (∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ₁ r) (U r)) t) ∧
      (∀ t ∈ s, alongCurve (leviCivitaConnection I M) γ₁ U t = 0) ∧
      TotalSpace.mk' E (γ₁ t₀) (U t₀) = TotalSpace.mk' E q u) :
    ∃ U : ∀ t, TangentSpace I (γ₂ t),
      (∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ₂ r) (U r)) t) ∧
      (∀ t ∈ s, alongCurve (leviCivitaConnection I M) γ₂ U t = 0) ∧
      TotalSpace.mk' E (γ₂ t₀) (U t₀) = TotalSpace.mk' E q u := by
  subst hγ; exact h

/-- Local parallel transport along a maximal geodesic `γ` near `t₁` inside a normal ball of radius
`r` around `γ t₁`. -/
private theorem exists_parallel_near_point [CompactSpace M]
    {p : M} {v : TangentSpace I p} {r : ℝ}
    (hnorm : ∀ q : M, IsNormalDomain I M q (Metric.ball 0 r))
    {t₁ a b : ℝ} (ha : a ≤ t₁) (hb : t₁ ≤ b)
    (hstep : ∀ s ∈ Icc (a - t₁) (b - t₁), ‖s • curveVelocity I (maximalGeodesic I M p v) t₁‖ < r)
    (u : TangentSpace I (maximalGeodesic I M p v t₁)) :
    ∃ U : ∀ t, TangentSpace I (maximalGeodesic I M p v t),
      (∀ t ∈ Ioo a b, ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun s ↦ TotalSpace.mk' E (maximalGeodesic I M p v s) (U s)) t) ∧
      (∀ t ∈ Ioo a b,
        alongCurve (leviCivitaConnection I M) (maximalGeodesic I M p v) U t = 0) ∧
      U t₁ = u := by
  let γ := maximalGeodesic I M p v
  let q := γ t₁
  let w := curveVelocity I γ t₁
  have hgeo_int : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace p, preimage_univ]
  have hγ_shift : (fun s : ℝ ↦ riemannianExp I M q ((s - t₁) • w)) = maximalGeodesic I M p v := by
    funext s
    rw [riemannianExp_smul q w (s - t₁)]
    have hadd := maximalGeodesic_add (I := I) (M := M) (p := p) (v := v)
      (t := t₁) (s := s - t₁) (by rw [hgeo_int]; trivial) (by rw [hgeo_int]; trivial)
    rw [add_sub_cancel, hgeo_int, curveVelocityWithin_univ] at hadd
    exact hadd.symm
  have hnq : IsNormalDomain I M q (Metric.ball 0 r) := hnorm q
  let bq : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I q) :=
    stdOrthonormalBasis ℝ (TangentSpace I q)
  have hlr : a - t₁ ≤ b - t₁ := by linarith
  have hseg : ∀ s ∈ Icc (a - t₁) (b - t₁), s • w ∈ Metric.ball 0 r :=
    fun s hs ↦ mem_ball_zero_iff.mpr (hstep s hs)
  let P_loc : ∀ s, TangentSpace I (riemannianExp I M q (s • w)) :=
    fun s ↦ hnq.radialParallelLinearMap bq w hlr hseg s u
  have hγ_loc_sm : ∀ s ∈ Icc (a - t₁) (b - t₁),
      MDiffAt (fun τ : ℝ ↦ riemannianExp I M q (τ • w)) s := fun s hs ↦ by
    have hlin : ContDiff ℝ ∞ (fun τ : ℝ ↦ τ • w) := contDiff_id.smul contDiff_const
    exact ((contMDiffAt_riemannianExp (hnq.subset_expDomain (hseg s hs))).comp s
      hlin.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hP_sm (s : ℝ) (hs : s ∈ Icc (a - t₁) (b - t₁)) :
      ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun τ ↦ TotalSpace.mk' E (riemannianExp I M q (τ • w)) (P_loc τ)) s :=
    hnq.contMDiffAt_radialParallelLinearMap_apply bq w hlr hseg u (hseg s hs)
  have hP_par (s : ℝ) (hs : s ∈ Icc (a - t₁) (b - t₁)) :
      alongCurve (leviCivitaConnection I M)
        (fun τ : ℝ ↦ riemannianExp I M q (τ • w)) P_loc s = 0 := by
    have hexp : P_loc = fun τ ↦ bq.normalFrameExpansion (U := Metric.ball 0 r)
        (riemannianExp I M q (τ • w))
        (hnq.radialParallelCoefficients bq w hlr hseg τ u) :=
      funext fun τ ↦ hnq.radialParallelLinearMap_apply bq w hlr hseg τ u
    rw [hexp]
    exact hnq.alongCurve_radialParallel_eq_zero bq w hlr hseg u hs
  have hmain : ∃ U : ∀ t, TangentSpace I (riemannianExp I M q ((t - t₁) • w)),
      (∀ t ∈ Ioo a b, ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun s ↦ TotalSpace.mk' E (riemannianExp I M q ((s - t₁) • w)) (U s)) t) ∧
      (∀ t ∈ Ioo a b, alongCurve (leviCivitaConnection I M)
        (fun s ↦ riemannianExp I M q ((s - t₁) • w)) U t = 0) ∧
      TotalSpace.mk' E (riemannianExp I M q ((t₁ - t₁) • w)) (U t₁) = TotalSpace.mk' E q u := by
    refine ⟨fun t ↦ P_loc (t - t₁), fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
    · have ht' : t - t₁ ∈ Icc (a - t₁) (b - t₁) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hP_sm (t - t₁) ht').comp t (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
    · have ht' : t - t₁ ∈ Icc (a - t₁) (b - t₁) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hφ : DifferentiableAt ℝ (fun s : ℝ ↦ s - t₁) t :=
        differentiableAt_id.sub (differentiableAt_const t₁)
      have hγc : DifferentiableAt ℝ
          (extChartAt I (riemannianExp I M q ((t - t₁) • w)) ∘
            fun τ : ℝ ↦ riemannianExp I M q (τ • w)) (t - t₁) :=
        ((mdifferentiableAt_extChartAt (I := I)
          (mem_chart_source H _)).comp (t - t₁) (hγ_loc_sm (t - t₁) ht')).differentiableAt
      have hVc : DifferentiableAt ℝ
          (sectionCoord ℝ (F := E) (fun τ : ℝ ↦ riemannianExp I M q (τ • w)) P_loc
            (riemannianExp I M q ((t - t₁) • w))) (t - t₁) :=
        differentiableAt_sectionCoord _ P_loc ((hP_sm (t - t₁) ht').mdifferentiableAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
      have hcomp := alongCurve_comp (leviCivitaConnection I M)
        (fun τ : ℝ ↦ riemannianExp I M q (τ • w)) P_loc (fun s : ℝ ↦ s - t₁) hφ hγc hVc
      change alongCurve (leviCivitaConnection I M)
        ((fun τ : ℝ ↦ riemannianExp I M q (τ • w)) ∘ fun s : ℝ ↦ s - t₁)
        (fun s ↦ P_loc (s - t₁)) t = 0
      rw [hcomp, hP_par (t - t₁) ht', smul_zero]
    · have h0 : P_loc 0 = u := hnq.radialParallelLinearMap_apply_zero bq w hlr hseg u
      have hsub : t₁ - t₁ = 0 := sub_self t₁
      have h0eq : TotalSpace.mk' E (riemannianExp I M q ((t₁ - t₁) • w)) (P_loc (t₁ - t₁)) =
          TotalSpace.mk' E (riemannianExp I M q ((0 : ℝ) • w)) (P_loc 0) := by
        rw [hsub]
      rw [h0eq]
      have hq0 : riemannianExp I M q ((0 : ℝ) • w) = q := by rw [zero_smul, riemannianExp_zero]
      exact TotalSpace.ext hq0 (by rw [h0]; exact HEq.rfl)
  obtain ⟨U, hU1, hU2, hU3⟩ := exists_parallel_congr hγ_shift u hmain
  exact ⟨U, hU1, hU2, TotalSpace.mk_inj.mp hU3⟩

/-- **Parallel transport along a maximal geodesic on a compact Riemannian manifold**:
for any `p : M` and `v, u : TangentSpace I p`, there exist `δ > 0` and a smooth parallel tangent
field `U` along `γ = maximalGeodesic I M p v` on `Ioo (-δ) (1 + δ)` with `U 0 = u`. -/
theorem exists_parallel_along_maximalGeodesic [CompactSpace M]
    (p : M) (v u : TangentSpace I p) :
    ∃ (δ : ℝ), 0 < δ ∧ ∃ U : ∀ t, TangentSpace I (maximalGeodesic I M p v t),
      (∀ t ∈ Ioo (-δ) (1 + δ), ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun s ↦ TotalSpace.mk' E (maximalGeodesic I M p v s) (U s)) t) ∧
      (∀ t ∈ Ioo (-δ) (1 + δ),
        alongCurve (leviCivitaConnection I M) (maximalGeodesic I M p v) U t = 0) ∧
      TotalSpace.mk' E (maximalGeodesic I M p v 0) (U 0) = TotalSpace.mk' E p u := by
  obtain ⟨r, hr, U, -, hU, hnorm⟩ :=
    (isCompact_univ (X := M)).exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I)
  have hnorm' : ∀ q : M, IsNormalDomain I M q (Metric.ball 0 r) :=
    fun q ↦ hnorm q (hU (mem_univ q))
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * ‖v‖ / r)
  let m : ℕ := N + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let h : ℝ := 1 / (m : ℝ)
  have hh_pos : 0 < h := by positivity
  have h3h : 3 * h * ‖v‖ < r := by
    have hNlt : 3 * ‖v‖ / r < (m : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ N)
    rw [div_lt_iff₀ hr] at hNlt
    dsimp [h]
    calc 3 * (1 / (m : ℝ)) * ‖v‖ = (3 * ‖v‖) / (m : ℝ) := by ring
      _ < r := (div_lt_iff₀ hm_pos).mpr (by linarith)
  let γ := maximalGeodesic I M p v
  have hγ_mdiff (t : ℝ) : MDiffAt γ t := mdiffAt_maximalGeodesic_of_compactSpace p v t
  have hspeed (t : ℝ) : ‖curveVelocity I γ t‖ = ‖v‖ :=
    norm_curveVelocity_maximalGeodesic_of_compactSpace p v t
  have hind : ∀ n : ℕ, ∃ U : ∀ t, TangentSpace I (γ t),
      (∀ t ∈ Ioo (-h) ((n : ℝ) * h + h), ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun s ↦ TotalSpace.mk' E (γ s) (U s)) t) ∧
      (∀ t ∈ Ioo (-h) ((n : ℝ) * h + h),
        alongCurve (leviCivitaConnection I M) γ U t = 0) ∧
      TotalSpace.mk' E (γ 0) (U 0) = TotalSpace.mk' E p u := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_add]
      have hstep0 : ∀ s ∈ Icc (-h - 0) (h - 0), ‖s • curveVelocity I γ 0‖ < r := fun s hs ↦ by
        rw [norm_smul, Real.norm_eq_abs, hspeed 0]
        have habs : |s| ≤ h := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        nlinarith [norm_nonneg v]
      let u0 : TangentSpace I (maximalGeodesic I M p v 0) :=
        (maximalGeodesic_zero (I := I) (M := M) p v).symm ▸ u
      obtain ⟨U, hU1, hU2, hU3⟩ := exists_parallel_near_point hnorm' (t₁ := 0) (a := -h) (b := h)
        (by linarith) (by linarith) hstep0 u0
      refine ⟨U, hU1, hU2, ?_⟩
      rw [hU3]
      refine TotalSpace.ext (maximalGeodesic_zero (I := I) (M := M) p v) ?_
      dsimp only [u0]
      exact eqRec_heq _ u
    | succ n ih =>
      obtain ⟨U, hU_sm, hU_par, hU0⟩ := ih
      let t₁ : ℝ := (n : ℝ) * h + h / 2
      have hstep_n : ∀ s ∈ Icc ((n : ℝ) * h - t₁) (((n + 1 : ℕ) : ℝ) * h + h - t₁),
          ‖s • curveVelocity I γ t₁‖ < r := fun s hs ↦ by
        rw [norm_smul, Real.norm_eq_abs, hspeed t₁]
        have habs : |s| ≤ 3 * h := by
          refine abs_le.mpr ⟨?_, ?_⟩
          · dsimp [t₁] at hs; linarith [hs.1]
          · dsimp [t₁] at hs; push_cast at hs; linarith [hs.2]
        nlinarith [norm_nonneg v]
      obtain ⟨V, hV_sm, hV_par, hVt₁⟩ :=
        exists_parallel_near_point hnorm' (t₁ := t₁)
          (a := (n : ℝ) * h) (b := ((n + 1 : ℕ) : ℝ) * h + h)
          (by dsimp [t₁]; linarith) (by dsimp [t₁]; push_cast; linarith) hstep_n (U t₁)
      have h_ov_eq : ∀ t ∈ Ioo ((n : ℝ) * h) ((n : ℝ) * h + h), U t = V t := by
        intro t ht
        have hsub1 : Ioo ((n : ℝ) * h) ((n : ℝ) * h + h) ⊆ Ioo (-h) ((n : ℝ) * h + h) :=
          fun s hs ↦ ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) n, hs.1], hs.2⟩
        have hsub2 : Ioo ((n : ℝ) * h) ((n : ℝ) * h + h) ⊆
            Ioo ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h + h) :=
          fun s hs ↦ ⟨hs.1, by push_cast; linarith [hs.2]⟩
        exact (isMetricCompatible_leviCivitaConnection I).eq_of_alongCurve_eq_zero
          isPreconnected_Ioo (fun s _ ↦ hγ_mdiff s)
          (fun s hs ↦ differentiableAt_sectionCoord γ U
            ((hU_sm s (hsub1 hs)).mdifferentiableAt (by simp))
            (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
          (fun s hs ↦ differentiableAt_sectionCoord γ V
            ((hV_sm s (hsub2 hs)).mdifferentiableAt (by simp))
            (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
          (fun s hs ↦ hU_par s (hsub1 hs))
          (fun s hs ↦ hV_par s (hsub2 hs))
          ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩ ht hVt₁.symm
      let W : ∀ t, TangentSpace I (γ t) := fun t ↦ if t < t₁ then U t else V t
      have hW_left : ∀ t ∈ Ioo (-h) ((n : ℝ) * h + h), W t = U t := fun t ht ↦ by
        dsimp only [W]
        split_ifs with hlt
        · rfl
        · exact (h_ov_eq t ⟨by dsimp [t₁] at hlt; linarith, ht.2⟩).symm
      have hW_right : ∀ t ∈ Ioo ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h + h), W t = V t :=
        fun t ht ↦ by
          dsimp only [W]
          split_ifs with hlt
          · exact h_ov_eq t ⟨ht.1, by dsimp [t₁] at hlt; linarith⟩
          · rfl
      refine ⟨W, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
      · by_cases hlt : t < (n : ℝ) * h + h
        · have hmem : t ∈ Ioo (-h) ((n : ℝ) * h + h) := ⟨ht.1, hlt⟩
          refine (hU_sm t hmem).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
          rw [hW_left s hs]
        · have hmem : t ∈ Ioo ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h + h) :=
            ⟨by linarith, ht.2⟩
          refine (hV_sm t hmem).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
          rw [hW_right s hs]
      · by_cases hlt : t < (n : ℝ) * h + h
        · have hmem : t ∈ Ioo (-h) ((n : ℝ) * h + h) := ⟨ht.1, hlt⟩
          rw [alongCurve_congr (leviCivitaConnection I M) γ W
            (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem) fun s hs ↦ hW_left s hs)]
          exact hU_par t hmem
        · have hmem : t ∈ Ioo ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h + h) :=
            ⟨by linarith, ht.2⟩
          rw [alongCurve_congr (leviCivitaConnection I M) γ W
            (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem) fun s hs ↦ hW_right s hs)]
          exact hV_par t hmem
      · have h0lt : (0 : ℝ) < t₁ := by dsimp [t₁]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        dsimp only [W]
        simp only [h0lt, ↓reduceIte, hU0]
  obtain ⟨U, hU_sm, hU_par, hU0⟩ := hind m
  have hmh : (m : ℝ) * h = 1 := mul_one_div_cancel hm_pos.ne'
  rw [hmh] at hU_sm hU_par
  exact ⟨h, hh_pos, U, hU_sm, hU_par, hU0⟩

/-! ### 2. Second Variation of Energy for an Exponential Variation -/

omit [I.Boundaryless] in
/-- For a `C²` vector field `W` along a surface `f : ℝ → ℝ → M`, the section
`q ↦ D_r W(q, v)` has differentiable coordinate reading at `q = u`. -/
private theorem differentiableAt_sectionCoord_alongCurve_surface
    {f : ℝ → ℝ → M} {W : ∀ q r, TangentSpace I (f q r)} {u v : ℝ}
    (hW : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (f z.1 z.2) (W z.1 z.2)) (u, v)) :
    DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun q ↦ f q v)
        (fun q ↦ alongCurve (leviCivitaConnection I M) (f q) (W q) v) (f u v)) u := by
  let cov := leviCivitaConnection I M
  set e := trivializationAt E (TangentSpace I) (f u v)
  have hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  set Γ := christoffelMap (finBasis ℝ E) hcov
  have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov e.open_baseSet
  have : IsManifold I (∞ + 1 + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hbase : f u v ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _
  have hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ f z.1 z.2) (u, v) :=
    (contMDiff_proj (TangentSpace I)).contMDiffAt.comp (u, v) hW
  set φ : ℝ × ℝ → E := fun z ↦ extChartAt I (f u v) (f z.1 z.2)
  set w : ℝ × ℝ → E := fun z ↦ e.continuousLinearMapAt ℝ (f z.1 z.2) (W z.1 z.2)
  have hslice : ∀ᶠ q in 𝓝 u, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (f z.1 z.2) (W z.1 z.2)) (q, v) ∧ f q v ∈ e.baseSet :=
    ((continuous_id.prodMk continuous_const).tendsto u).eventually
      (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hW).and
        (hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase)))
  have hinner : sectionCoord ℝ (F := E) (fun q ↦ f q v) (fun q ↦ alongCurve cov (f q) (W q) v)
      (f u v) =ᶠ[𝓝 u]
      fun q ↦ deriv (fun r ↦ w (q, r)) v + Γ (f q v) (w (q, v)) (deriv (fun r ↦ φ (q, r)) v) := by
    filter_upwards [hslice] with q ⟨hq, hqb⟩
    have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
        (fun r ↦ TotalSpace.mk' E (f q r) (W q r)) v :=
      hq.comp v (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 2) q)).contMDiffAt
    have hfq : MDifferentiableAt 𝓘(ℝ, ℝ) I (f q) v :=
      ((contMDiff_proj (TangentSpace I)).contMDiffAt.comp v hcurve).mdifferentiableAt (by norm_num)
    have hVq : DifferentiableAt ℝ (sectionCoord ℝ (F := E) (f q) (W q) (f q v)) v :=
      differentiableAt_sectionCoord (f q) (W q) (hcurve.mdifferentiableAt (by norm_num))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hcoordq : sectionCoord ℝ (F := E) (f q) (W q) (f u v) = fun r ↦ w (q, r) :=
      funext fun r ↦ sectionCoord_apply (𝕜 := ℝ) (F := E) (f q) (W q) (f u v) r
    rw [sectionCoord_apply, ← alongCurveWithin_univ,
      ← symmL_alongCurveInChartWithin cov (f q) (W q) hqb
        hfq.mdifferentiableWithinAt hVq.differentiableWithinAt,
      e.continuousLinearMapAt_symmL (R := ℝ) hqb, alongCurveInChartWithin_apply,
      derivWithin_univ, derivWithin_univ, Function.comp_def, hcoordq]
  have hΓ : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) Γ (f u v) :=
    ((contMDiffOn_christoffelMap (n := ∞) (finBasis ℝ E) hcov).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
  have hφ : ContDiffAt ℝ 2 φ (u, v) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (mem_chart_source H (f u v))).comp (u, v) hf)
  have hw : ContDiffAt ℝ 2 w (u, v) := hW.contDiffAt_continuousLinearMapAt_trivializationAt
  have hfu : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun q ↦ f q v) u :=
    (hf.comp u (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 2) v)).contMDiffAt)
      |>.mdifferentiableAt (by norm_num)
  have hΓq : DifferentiableAt ℝ (fun q ↦ Γ (f q v)) u :=
    (hasDerivAt_comp_curve (γ := fun q ↦ f q v) hΓ
      (hasMFDerivAt_curveVelocity hfu)).differentiableAt
  have hw₁ : DifferentiableAt ℝ (fun q ↦ w (q, v)) u :=
    DifferentiableAt.comp (g := w) (f := fun q : ℝ ↦ (q, v)) u
      (hw.differentiableAt (by norm_num)) (differentiableAt_id.prodMk (differentiableAt_const v))
  exact (hw.differentiableAt_deriv_snd.add
    ((hΓq.clm_apply hw₁).clm_apply hφ.differentiableAt_deriv_snd)).congr_of_eventuallyEq hinner

/-- **Second variation of energy for an exponential variation**:
for a smooth variation field `V` along `γ` on `[0, 1]`, the energy
`s ↦ energy I (exponentialVariation I γ V s) 0 1` is differentiable near `0`, its second-variation
integrand is interval integrable on `[0, 1]`, and its derivative has derivative at `0` equal to
`∫ t in 0..1, (‖D_t V(t)‖² - ⟪V(t), R(V(t), γ'(t)) γ'(t)⟫)`. -/
theorem hasDerivAt_deriv_energy_exponentialVariation_compact
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hV : ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (V r)) t) :
    let F := exponentialVariation I γ V
    (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r ↦ energy I (F r) 0 1) s) ∧
    IntervalIntegrable (fun t ↦
      ‖alongCurve (leviCivitaConnection I M) γ V t‖ ^ 2 -
        inner ℝ (V t) ((leviCivitaConnection I M).curvatureTensor (γ t) (V t)
          (curveVelocity I γ t) (curveVelocity I γ t))) volume 0 1 ∧
    HasDerivAt (fun s ↦ deriv (fun r ↦ energy I (F r) 0 1) s)
      (∫ t in (0 : ℝ)..1,
        (‖alongCurve (leviCivitaConnection I M) γ V t‖ ^ 2 -
          inner ℝ (V t) ((leviCivitaConnection I M).curvatureTensor (γ t) (V t)
            (curveVelocity I γ t) (curveVelocity I γ t)))) 0 := by
  let F := exponentialVariation I γ V
  have hF0 : ∀ t ∈ uIcc (0 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact (contMDiffAt_exponentialVariation_zero γ V (hV t ht)).of_le (by simp)
  obtain ⟨U, W, hUo, hWo, h0U, hW, hFUW⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (by simp) hF0
  have hUWo : IsOpen (U ×ˢ W) := hUo.prod hWo
  have hsurf : ∀ {s t : ℝ}, s ∈ U → t ∈ W →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t) :=
    fun hs ht ↦ hFUW.contMDiffAt (hUWo.mem_nhds ⟨hs, ht⟩)
  set G : ℝ × ℝ → ℝ := fun z ↦
    inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ)))
  have hG : ContDiffOn ℝ 2 G (U ×ˢ W) :=
    hFUW.contDiffOn_inner_mfderiv (m := 2) (by norm_num) hUWo (0, 1) (0, 1)
  set H : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ G z (1, 0)
  have hH : ContDiffOn ℝ 1 H (U ×ˢ W) :=
    (hG.fderiv_of_isOpen hUWo (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hGeq {s t : ℝ} (hs : s ∈ U) (ht : t ∈ W) : G (s, t) = ‖curveVelocity I (F s) t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      curveVelocity_eq_mfderiv_snd ((hsurf hs ht).mdifferentiableAt (by simp))]
  have hE_eq : ∀ s ∈ U, energy I (F s) 0 1 = (∫ t in (0 : ℝ)..1, G (s, t)) / 2 := fun s hs ↦ by
    rw [energy_def]
    congr 1
    exact intervalIntegral.integral_congr fun t ht ↦ (hGeq hs (hW ht)).symm
  have hE_deriv (s : ℝ) (hs : s ∈ U) :
      HasDerivAt (fun r ↦ energy I (F r) 0 1) ((∫ t in (0 : ℝ)..1, H (s, t)) / 2) s := by
    have hev : (fun r ↦ energy I (F r) 0 1) =ᶠ[𝓝 s] fun r ↦ (∫ t in (0 : ℝ)..1, G (r, t)) / 2 :=
      Filter.mem_of_superset (hUo.mem_nhds hs) fun r hr ↦ hE_eq r hr
    obtain ⟨_, hGd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hUWo
      (hG.of_le (by norm_num)) (prod_mono (singleton_subset_iff.mpr hs) hW)
    exact (hGd.div_const 2).congr_of_eventuallyEq hev
  have hEv_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r ↦ energy I (F r) 0 1) s :=
    Filter.mem_of_superset (hUo.mem_nhds h0U) fun s hs ↦ (hE_deriv s hs).differentiableAt
  have hderiv_ev : (fun s ↦ deriv (fun r ↦ energy I (F r) 0 1) s) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ (∫ t in (0 : ℝ)..1, H (s, t)) / 2 :=
    Filter.mem_of_superset (hUo.mem_nhds h0U) fun s hs ↦ (hE_deriv s hs).deriv
  obtain ⟨hHint, hHd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hUWo hH
    (prod_mono (singleton_subset_iff.mpr h0U) hW)
  have hH_pt (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      fderiv ℝ H (0, t) (1, 0) / 2 =
        ‖alongCurve (leviCivitaConnection I M) γ V t‖ ^ 2 -
          inner ℝ (V t) ((leviCivitaConnection I M).curvatureTensor (γ t) (V t)
            (curveVelocity I γ t) (curveVelocity I γ t)) := by
    have htW : t ∈ W := hW ht
    have hHz : HasFDerivAt H (fderiv ℝ H (0, t)) (0, t) :=
      ((hH.differentiableOn one_ne_zero (0, t) ⟨h0U, htW⟩).differentiableAt
        (hUWo.mem_nhds ⟨h0U, htW⟩)).hasFDerivAt
    have hHs : HasDerivAt (fun s ↦ H (s, t)) (fderiv ℝ H (0, t) (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, t)) (0 : ℝ) hHz
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
    let cov := leviCivitaConnection I M
    have htor : cov.IsTorsionFree :=
      (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
    let Wf : ∀ q r, TangentSpace I (F q r) := fun q r ↦ curveVelocity I (fun s ↦ F s r) q
    have hH_ev : (fun s ↦ H (s, t)) =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦ 2 * inner ℝ (alongCurve cov (F s) (Wf s) t) (curveVelocity I (F s) t) := by
      filter_upwards [hUo.mem_nhds h0U] with s hs
      have hGz : HasFDerivAt G (fderiv ℝ G (s, t)) (s, t) :=
        ((hG.differentiableOn (by norm_num) (s, t) ⟨hs, htW⟩).differentiableAt
          (hUWo.mem_nhds ⟨hs, htW⟩)).hasFDerivAt
      have hGs : HasDerivAt (fun q ↦ G (q, t)) (H (s, t)) s :=
        HasFDerivAt.comp_hasDerivAt (f := fun q : ℝ ↦ (q, t)) s hGz
          ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
      have hGev : (fun q ↦ G (q, t)) =ᶠ[𝓝 s] fun q ↦ ‖curveVelocity I (F q) t‖ ^ 2 := by
        filter_upwards [hUo.mem_nhds hs] with q hq
        exact hGeq hq htW
      have hnorm_d := (hasDerivAt_norm_sq_curveVelocity (F := F)
        ((hsurf hs htW).of_le (by norm_num))).congr_of_eventuallyEq hGev
      exact hGs.unique hnorm_d
    have hWf_sm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
        (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.1 z.2) (Wf z.1 z.2)) (0, t) := by
      have hswap : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.2 z.1) (t, 0) :=
        (hsurf h0U htW).comp (t, 0) (contMDiff_iff_contDiff.mpr
          (by fun_prop : ContDiff ℝ 3 fun z : ℝ × ℝ ↦ (z.2, z.1))).contMDiffAt
      have hcs := hswap.contMDiffAt_curveVelocity_snd (m := 2) (f := fun a b ↦ F b a) (by norm_num)
      exact hcs.comp (0, t) (contMDiff_iff_contDiff.mpr
        (by fun_prop : ContDiff ℝ 2 fun z : ℝ × ℝ ↦ (z.2, z.1))).contMDiffAt
    have hF0t_md : MDiffAt (fun s ↦ F s t) 0 :=
      ((hsurf h0U htW).comp (0 : ℝ)
        (contDiff_prodMk_left t).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    have hD1 : DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) (fun s ↦ F s t) (fun s ↦ alongCurve cov (F s) (Wf s) t) (F 0 t))
        0 := differentiableAt_sectionCoord_alongCurve_surface hWf_sm
    have hD2 : DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) (fun s ↦ F s t) (fun s ↦ curveVelocity I (F s) t) (F 0 t)) 0 :=
      ((hsurf h0U htW).of_le (by norm_num)).differentiableAt_sectionCoord_curveVelocity_snd
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hprod := ((isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
      hF0t_md hD1 hD2).const_mul 2
    have huniq := (hHs.congr_of_eventuallyEq hH_ev.symm).unique hprod
    have hF0_eq : F 0 = γ := exponentialVariation_zero γ V
    have hWf0 : ∀ r, Wf 0 r = V r := fun r ↦ by
      dsimp only [Wf]; rw [← variationField_apply]; exact variationField_exponentialVariation γ V r
    have hcomm := alongCurve_alongCurve_sub_alongCurve_alongCurve cov (f := F) (W := Wf) hWf_sm
    have hDsW_zero : ∀ r, alongCurve cov (fun q ↦ F q r) (fun q ↦ Wf q r) 0 = 0 := fun r ↦ by
      have hgeod_r : (fun q ↦ F q r) = maximalGeodesic I M (γ r) (V r) :=
        funext fun q ↦ by
          dsimp only [F]; rw [exponentialVariation_apply]; exact riemannianExp_smul (γ r) (V r) q
      dsimp only [Wf]
      rw [← acceleration_def, hgeod_r]
      exact acceleration_maximalGeodesic_eq_zero zero_mem_geodesicInterval
    have hDtDsW_zero : alongCurve cov (F 0)
        (fun r ↦ alongCurve cov (fun q ↦ F q r) (fun q ↦ Wf q r) 0) t = 0 := by
      have h0 : (fun r ↦ alongCurve cov (fun q ↦ F q r) (fun q ↦ Wf q r) 0) = fun _ ↦ 0 :=
        funext hDsW_zero
      rw [h0]; exact alongCurve_zero cov (F 0) t
    rw [hDtDsW_zero, sub_zero] at hcomm
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have hsym := alongCurve_curveVelocity_comm cov htor (f := F) (u := 0) (v := t)
      ((hsurf h0U htW).of_le (by norm_num))
    have hrew_curv : ∀ (c : ℝ → M) (_ : c = γ) (w₁ w₂ : TangentSpace I (c t)),
        HEq w₁ (V t) → HEq w₂ (V t) →
        -inner ℝ w₁ (cov.curvatureTensor (c t) w₂ (curveVelocity I c t) (curveVelocity I c t)) =
        -inner ℝ (V t) (cov.curvatureTensor (γ t) (V t)
          (curveVelocity I γ t) (curveVelocity I γ t)) := by
      rintro c rfl w₁ w₂ rfl rfl; rfl
    have hterm1 : inner ℝ (alongCurve cov (fun s ↦ F s t)
          (fun s ↦ alongCurve cov (F s) (Wf s) t) 0) (curveVelocity I (F 0) t) =
        -inner ℝ (V t) (cov.curvatureTensor (γ t) (V t)
          (curveVelocity I γ t) (curveVelocity I γ t)) := by
      rw [hcomm, (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg]
      exact hrew_curv (F 0) hF0_eq (Wf 0 t) (curveVelocity I (fun q ↦ F q t) 0)
        (by rw [hWf0 t]; exact HEq.rfl)
        (by change HEq (Wf 0 t) (V t); rw [hWf0 t]; exact HEq.rfl)
    have hrew_norm : ∀ (c : ℝ → M) (_ : c = γ) (U : ∀ r, TangentSpace I (c r)),
        HEq U V → ‖cov.alongCurve c U t‖ ^ 2 = ‖cov.alongCurve γ V t‖ ^ 2 := by
      rintro c rfl U rfl; rfl
    have hterm2 : inner ℝ (alongCurve cov (F 0) (Wf 0) t)
          (alongCurve cov (fun s ↦ F s t) (fun s ↦ curveVelocity I (F s) t) 0) =
        ‖alongCurve cov γ V t‖ ^ 2 := by
      rw [← hsym]
      change inner ℝ (alongCurve cov (F 0) (Wf 0) t) (alongCurve cov (F 0) (Wf 0) t) = _
      rw [real_inner_self_eq_norm_sq]
      exact hrew_norm (F 0) hF0_eq (Wf 0) (by
        have hwf_heq : ∀ (c : ℝ → M) (hc : c = γ) (U : ∀ r, TangentSpace I (c r)),
            (∀ r, HEq (U r) (V r)) → HEq U V := by
          rintro c rfl U hU; exact heq_of_eq (funext fun r ↦ eq_of_heq (hU r))
        exact hwf_heq (F 0) hF0_eq (Wf 0) fun r ↦ by rw [hWf0 r]; exact HEq.rfl)
    rw [huniq, hterm1, hterm2]; ring
  have hint_main : IntervalIntegrable (fun t ↦
      ‖alongCurve (leviCivitaConnection I M) γ V t‖ ^ 2 -
        inner ℝ (V t) ((leviCivitaConnection I M).curvatureTensor (γ t) (V t)
          (curveVelocity I γ t) (curveVelocity I γ t))) volume 0 1 := by
    refine (hHint.div_const 2).congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le zero_le_one] at ht
    exact hH_pt t (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht)
  refine ⟨hEv_diff, hint_main, ((hHd.div_const 2).congr_of_eventuallyEq hderiv_ev).congr_deriv ?_⟩
  rw [← intervalIntegral.integral_div 2]
  exact intervalIntegral.integral_congr hH_pt

/-! ### 3. Second-Derivative Test & Energy-Length Inequality -/

/-- A function with a local minimum at `0` that is differentiable near `0` and twice differentiable
at `0` has nonnegative second derivative at `0`. -/
private theorem nonneg_second_deriv_of_isLocalMin {f : ℝ → ℝ} {d₂ : ℝ}
    (hmin : ∀ᶠ s in 𝓝 (0 : ℝ), f 0 ≤ f s)
    (hdiff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s)
    (hd2 : HasDerivAt (deriv f) d₂ 0) : 0 ≤ d₂ := by
  by_contra hneg
  push Not at hneg
  have h0 : deriv f 0 = 0 := IsLocalMin.deriv_eq_zero hmin
  have hslope := hd2.tendsto_slope_zero_right
  have hlt_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (deriv f (0 + s) - deriv f 0) < 0 :=
    hslope.eventually (gt_mem_nhds hneg)
  have hderiv_neg : ∀ᶠ s in 𝓝[>] (0 : ℝ), deriv f s < 0 := by
    filter_upwards [hlt_ev, self_mem_nhdsWithin] with s hs hs_pos
    rw [zero_add, h0, sub_zero, smul_eq_mul] at hs
    have : 0 < s := hs_pos
    nlinarith [inv_pos.mpr this, mul_inv_cancel₀ this.ne']
  have hall : ∀ᶠ s in 𝓝[>] (0 : ℝ), f 0 ≤ f s ∧ DifferentiableAt ℝ f s ∧ deriv f s < 0 :=
    (hmin.filter_mono nhdsWithin_le_nhds).and
      ((hdiff.filter_mono nhdsWithin_le_nhds).and hderiv_neg)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hall
  have hε_half : 0 < ε / 2 := half_pos hε_pos
  have hmem_ball {s : ℝ} (hs1 : 0 < s) (hs2 : s ≤ ε / 2) :
      s ∈ Metric.ball (0 : ℝ) ε ∩ Ioi (0 : ℝ) :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs1]; linarith, hs1⟩
  have hcont : ContinuousOn f (Icc 0 (ε / 2)) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; exact (hdiff.self_of_nhds).continuousAt.continuousWithinAt
    · exact (hε (hmem_ball (lt_of_le_of_ne hs.1 (Ne.symm hs0)) hs.2)).2.1.continuousAt
        |>.continuousWithinAt
  have hdiff_oo : ∀ s ∈ Ioo 0 (ε / 2), HasDerivAt f (deriv f s) s := fun s hs ↦
    (hε (hmem_ball hs.1 hs.2.le)).2.1.hasDerivAt
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hε_half hcont hdiff_oo
  have hfc_neg : deriv f c < 0 := (hε (hmem_ball hc.1 hc.2.le)).2.2
  have hf_ge : f 0 ≤ f (ε / 2) := (hε (hmem_ball hε_half le_rfl)).1
  have hslope_nn : 0 ≤ (f (ε / 2) - f 0) / (ε / 2 - 0) :=
    div_nonneg (sub_nonneg.mpr hf_ge) (by linarith)
  linarith

/-- Cauchy-Schwarz inequality on `[0, 1]`: `(∫_0^1 φ)² ≤ ∫_0^1 φ²`. -/
private theorem sq_integral_le_integral_sq {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, φ t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, φ t ^ 2 := by
  let c := ∫ t in (0 : ℝ)..1, φ t
  have h1 : IntervalIntegrable (fun t ↦ φ t ^ 2) volume 0 1 :=
    (hφ.pow 2).intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable (fun t ↦ 2 * c * φ t) volume 0 1 :=
    (continuousOn_const.mul hφ).intervalIntegrable_of_Icc zero_le_one
  have h3 : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) volume 0 1 := intervalIntegrable_const
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (φ t - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hexp : ∫ t in (0 : ℝ)..1, (φ t - c) ^ 2 =
      (∫ t in (0 : ℝ)..1, φ t ^ 2) - 2 * c * (∫ t in (0 : ℝ)..1, φ t) + c ^ 2 := by
    have hpt : (fun t ↦ (φ t - c) ^ 2) = fun t ↦ (φ t ^ 2 - 2 * c * φ t) + c ^ 2 := by
      ext t; ring
    rw [hpt, intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hexp] at hnn
  dsimp only [c] at hnn
  linarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Energy lower bound from Riemannian distance on `[0, 1]`: for any `C¹` curve `c` from `p` to `q`
whose endpoints have finite distance `L`, `L² / 2 ≤ energy I c 0 1`. -/
private theorem half_sq_dist_le_energy {c : ℝ → M} {p q : M} {L : ℝ}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Icc 0 1)) (hc0 : c 0 = p) (hc1 : c 1 = q)
    (hL : 0 ≤ L) (hdist : ENNReal.ofReal L = riemannianEDist I p q) :
    L ^ 2 / 2 ≤ energy I c 0 1 := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hlen : riemannianEDist I p q ≤ pathELength I c 0 1 :=
    Manifold.riemannianEDist_le_pathELength hc hc0 hc1 zero_le_one
  have hu : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) := (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  rw [hc.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl,
    ← hdist] at hlen
  have hcont : ContinuousOn (fun t ↦ ‖curveVelocityWithin I c (Icc 0 1) t‖) (Icc 0 1) :=
    hc.continuousOn_norm_curveVelocityWithin hu
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖curveVelocityWithin I c (Icc 0 1) t‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  have hL_le : L ≤ ∫ t in (0 : ℝ)..1, ‖curveVelocityWithin I c (Icc 0 1) t‖ := by
    rwa [ENNReal.ofReal_le_ofReal_iff hint_nn] at hlen
  have hcs := sq_integral_le_integral_sq hcont
  have hsq : L ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖curveVelocityWithin I c (Icc 0 1) t‖ ^ 2 :=
    le_trans (pow_le_pow_left₀ hL hL_le 2) hcs
  rw [energy_eq_integral_curveVelocityWithin c (by rw [uIcc_of_le zero_le_one])]
  linarith

/-- Elementary integrals `∫_0^1 sin(π t)² dt = 1 / 2` and `∫_0^1 cos(π t)² dt = 1 / 2`. -/
private theorem integral_sin_pi_sq_and_cos_pi_sq :
    (∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) ^ 2 = 1 / 2) ∧
    (∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) ^ 2 = 1 / 2) := by
  have hdiff : ∫ t in (0 : ℝ)..1,
      (Real.cos (Real.pi * t) ^ 2 - Real.sin (Real.pi * t) ^ 2) = 0 := by
    have hpt : ∀ t : ℝ, Real.cos (Real.pi * t) ^ 2 - Real.sin (Real.pi * t) ^ 2 =
        Real.cos (2 * Real.pi * t) := fun t ↦ by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul']
    simp_rw [hpt]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Real.sin (2 * Real.pi * t) / (2 * Real.pi))
      (f' := fun t ↦ Real.cos (2 * Real.pi * t))
      (fun t _ ↦ by
        have hd := ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
          ((hasDerivAt_id' t).const_mul (2 * Real.pi))).div_const (2 * Real.pi)
        refine hd.congr_deriv ?_
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hpi])
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    rw [hFTC]
    simp [Real.sin_two_mul]
  have hsum : ∫ t in (0 : ℝ)..1, (Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2) = 1 := by
    have hpt : ∀ t : ℝ, Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2 = 1 := fun t ↦ by
      rw [add_comm]; exact Real.sin_sq_add_cos_sq (Real.pi * t)
    simp_rw [hpt]
    simp
  have hci : IntervalIntegrable (fun t ↦ Real.cos (Real.pi * t) ^ 2) volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 1
  have hsi : IntervalIntegrable (fun t ↦ Real.sin (Real.pi * t) ^ 2) volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hci hsi] at hdiff
  rw [intervalIntegral.integral_add hci hsi] at hsum
  constructor <;> linarith

/-- Finite-sum linearity for interval integrals. -/
private theorem intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hsum : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
      rw [show (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i by ext t; simp]
      exact IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j s)) hsum,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 4. Myers' Minimizing Geodesic Bound & Global Bonnet-Myers Theorem -/

/-- **Myers' length bound along a minimizing geodesic**:
on a compact boundaryless smooth Riemannian manifold of dimension `n ≥ 2`, if `v : T_p M` is a
minimizing direction (`‖v‖ₑ = riemannianEDist I p (exp_p v)`) and along the geodesic
`γ(t) = maximalGeodesic I M p v t` (`t ∈ [0, 1]`) we have
`Ric(γ'(t), γ'(t)) ≥ (n - 1) * k * ‖γ'(t)‖²` (`k > 0`), then `‖v‖ ≤ π / √k`. -/
theorem minimizing_geodesic_length_le_of_ricci_ge [CompactSpace M]
    (hdim : 2 ≤ finrank ℝ E) {p : M} {v : TangentSpace I p}
    (hmin : ‖v‖ₑ = riemannianEDist I p (riemannianExp I M p v))
    {k : ℝ} (hk : 0 < k)
    (hRic : ∀ t ∈ Icc (0 : ℝ) 1,
      ((finrank ℝ E : ℝ) - 1) * k * ‖curveVelocity I (maximalGeodesic I M p v) t‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor (maximalGeodesic I M p v t)
          (curveVelocity I (maximalGeodesic I M p v) t)
          (curveVelocity I (maximalGeodesic I M p v) t)) :
    ‖v‖ ≤ Real.pi / Real.sqrt k := by
  by_cases hv : v = 0
  · subst hv; rw [norm_zero]; positivity
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let γ := maximalGeodesic I M p v
  have hgeo_int : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace p, preimage_univ]
  have hgeo : IsGeodesicCurveOnFrom I γ univ p v :=
    isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace p v
  have hγ_mdiff (t : ℝ) : MDiffAt γ t := mdiffAt_maximalGeodesic_of_compactSpace p v t
  have hspeed (t : ℝ) : ‖curveVelocity I γ t‖ = ‖v‖ :=
    norm_curveVelocity_maximalGeodesic_of_compactSpace p v t
  let i₀ : Fin (finrank ℝ E) := ⟨0, by omega⟩
  have hne_fin : (Finset.univ : Finset (Fin (finrank ℝ E))).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  have he0_norm : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  have hcard : finrank ℝ (TangentSpace I p) = Fintype.card (Fin (finrank ℝ E)) := by
    rw [Fintype.card_fin, finrank_tangentSpace]
  have hortho_single :
      Orthonormal ℝ (({i₀} : Set (Fin (finrank ℝ E))).domRestrict
        (fun _ : Fin (finrank ℝ E) ↦ ‖v‖⁻¹ • v)) := by
    rw [orthonormal_iff_ite]
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have hab : (⟨a, ha⟩ : ({i₀} : Set (Fin (finrank ℝ E)))) = ⟨b, hb⟩ :=
      Subtype.ext ((show a = i₀ from ha).trans (show b = i₀ from hb).symm)
    simp only [hab, ↓reduceIte, Set.domRestrict_apply, real_inner_self_eq_norm_sq, he0_norm,
      one_pow]
  obtain ⟨b₀, hb₀⟩ := hortho_single.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb₀0 : b₀ i₀ = ‖v‖⁻¹ • v := hb₀ i₀ rfl
  have hex (i : Fin (finrank ℝ E)) := exists_parallel_along_maximalGeodesic p v (b₀ i)
  choose δ hδ_pos U hU_sm hU_par hU0 using hex
  let δ₀ : ℝ := Finset.univ.inf' hne_fin δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne_fin).mpr fun i _ ↦ hδ_pos i
  have hU_sm' (i : Fin (finrank ℝ E)) (t : ℝ) (ht : t ∈ Ioo (-δ₀) (1 + δ₀)) :
      ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (U i s)) t :=
    hU_sm i t ⟨by linarith [Finset.inf'_le δ (Finset.mem_univ i), ht.1],
      by linarith [Finset.inf'_le δ (Finset.mem_univ i), ht.2]⟩
  have hU_par' (i : Fin (finrank ℝ E)) (t : ℝ) (ht : t ∈ Ioo (-δ₀) (1 + δ₀)) :
      alongCurve (leviCivitaConnection I M) γ (U i) t = 0 :=
    hU_par i t ⟨by linarith [Finset.inf'_le δ (Finset.mem_univ i), ht.1],
      by linarith [Finset.inf'_le δ (Finset.mem_univ i), ht.2]⟩
  have hU_inner (i j : Fin (finrank ℝ E)) (t : ℝ) (ht : t ∈ Ioo (-δ₀) (1 + δ₀)) :
      inner ℝ (U i t) (U j t) = if i = j then 1 else 0 := by
    have h0mem : (0 : ℝ) ∈ Ioo (-δ₀) (1 + δ₀) := ⟨by linarith, by linarith⟩
    have hconst := (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
      isPreconnected_Ioo (fun s _ ↦ (hγ_mdiff s).mdifferentiableWithinAt)
      (fun s hs ↦ (differentiableAt_sectionCoord γ (U i)
        ((hU_sm' i s hs).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s hs ↦ (differentiableAt_sectionCoord γ (U j)
        ((hU_sm' j s hs).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s hs ↦ by
        rw [alongCurveWithin_of_mem_nhds _ _ _ (isOpen_Ioo.mem_nhds hs)]; exact hU_par' i s hs)
      (fun s hs ↦ by
        rw [alongCurveWithin_of_mem_nhds _ _ _ (isOpen_Ioo.mem_nhds hs)]; exact hU_par' j s hs)
      ht h0mem
    rw [hconst]
    have hinner_mk : ∀ {x y : M} {a₁ a₂ : TangentSpace I x} {b₁ b₂ : TangentSpace I y},
        TotalSpace.mk' E x a₁ = TotalSpace.mk' E y b₁ →
        TotalSpace.mk' E x a₂ = TotalSpace.mk' E y b₂ →
        inner ℝ a₁ a₂ = inner ℝ b₁ b₂ := by
      intro x y a₁ a₂ b₁ b₂ h1 h2
      have hxy : x = y := congrArg TotalSpace.proj h1
      subst hxy
      rw [TotalSpace.mk_inj.mp h1, TotalSpace.mk_inj.mp h2]
    rw [hinner_mk (hU0 i) (hU0 j)]
    exact orthonormal_iff_ite.mp b₀.orthonormal i j
  have hU_tan (t : ℝ) (ht : t ∈ Ioo (-δ₀) (1 + δ₀)) :
      U i₀ t = ‖v‖⁻¹ • curveVelocity I γ t := by
    have h0mem : (0 : ℝ) ∈ Ioo (-δ₀) (1 + δ₀) := ⟨by linarith, by linarith⟩
    have hvel_coord (s : ℝ) :
        DifferentiableAt ℝ
          (sectionCoord ℝ (F := E) γ (fun r ↦ ‖v‖⁻¹ • curveVelocity I γ r) (γ s)) s := by
      have h1 : sectionCoord ℝ (F := E) γ (fun r ↦ ‖v‖⁻¹ • curveVelocity I γ r) (γ s) =
          fun r ↦ ‖v‖⁻¹ • sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ s) r :=
        funext fun r ↦ by simp [sectionCoord_apply]
      rw [h1]
      exact (differentiableAt_sectionCoord_curveVelocity (γ := γ) hgeo.isGeodesicCurveOn.contMDiffOn
        isOpen_univ (mem_univ s)).const_smul _
    have hvel_par (s : ℝ) :
        alongCurve (leviCivitaConnection I M) γ (fun r ↦ ‖v‖⁻¹ • curveVelocity I γ r) s = 0 := by
      rw [← alongCurveWithin_univ, alongCurveWithin_const_smul, alongCurveWithin_univ,
        ← acceleration_def, acceleration_maximalGeodesic_eq_zero (by rw [hgeo_int]; trivial),
        smul_zero]
    have hinit : U i₀ 0 = ‖v‖⁻¹ • curveVelocity I γ 0 := by
      have h0eq := hgeo.initial_eq
      rw [curveVelocityWithin_univ] at h0eq
      have hsmul_mk : ∀ {x y : M} {a₁ a₂ : TangentSpace I x} {b₁ b₂ : TangentSpace I y} (c : ℝ),
          TotalSpace.mk' E x a₁ = TotalSpace.mk' E y (c • b₂) →
          TotalSpace.mk' E x a₂ = TotalSpace.mk' E y b₂ →
          a₁ = c • a₂ := by
        intro x y a₁ a₂ _ b₂ c h1 h2
        have hxy : x = y := congrArg TotalSpace.proj h1
        subst hxy
        rw [TotalSpace.mk_inj.mp h1, TotalSpace.mk_inj.mp h2]
      exact hsmul_mk (b₁ := ‖v‖⁻¹ • v) (b₂ := v) ‖v‖⁻¹ (hb₀0 ▸ hU0 i₀) h0eq
    exact (isMetricCompatible_leviCivitaConnection I).eq_of_alongCurve_eq_zero
      isPreconnected_Ioo (fun s _ ↦ hγ_mdiff s)
      (fun s hs ↦ differentiableAt_sectionCoord γ (U i₀)
        ((hU_sm' i₀ s hs).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
      (fun s _ ↦ hvel_coord s)
      (fun s hs ↦ hU_par' i₀ s hs) (fun s _ ↦ hvel_par s) h0mem ht hinit
  -- Second variation for `V_i(t) = sin(π t) • U i t` gives both integrability and nonnegativity.
  have h2nd_full (i : Fin (finrank ℝ E)) :
      IntervalIntegrable (fun t ↦
        Real.pi ^ 2 * Real.cos (Real.pi * t) ^ 2 -
          Real.sin (Real.pi * t) ^ 2 *
            inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
              (curveVelocity I γ t) (curveVelocity I γ t))) volume 0 1 ∧
      0 ≤ ∫ t in (0 : ℝ)..1,
        (Real.pi ^ 2 * Real.cos (Real.pi * t) ^ 2 -
          Real.sin (Real.pi * t) ^ 2 *
            inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
              (curveVelocity I γ t) (curveVelocity I γ t))) := by
    let Vi : ∀ t, TangentSpace I (γ t) := fun t ↦ Real.sin (Real.pi * t) • U i t
    have hVi_sm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (Vi s)) t := by
      have ht' : t ∈ Ioo (-δ₀) (1 + δ₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt
        ).smul_totalSpace (hU_sm' i t ht')
    obtain ⟨hdiff, hint_Vi, hd2⟩ := hasDerivAt_deriv_energy_exponentialVariation_compact hVi_sm
    let F := exponentialVariation I γ Vi
    have hF_min : ∀ s : ℝ, energy I (F 0) 0 1 ≤ energy I (F s) 0 1 := fun s ↦ by
      have hF0_en : energy I (F 0) 0 1 = ‖v‖ ^ 2 / 2 := by
        dsimp only [F]
        rw [exponentialVariation_zero, energy_maximalGeodesic (by rw [hgeo_int]; trivial)
          (by rw [hgeo_int]; trivial)]
        ring
      rw [hF0_en]
      have hFs_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (F s) (Icc 0 1) := by
        intro t ht
        have hVi_1 : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent (1 : ℕ∞)
            (fun r ↦ TotalSpace.mk' E (γ r) (Vi r)) t :=
          (hVi_sm t ht).of_le (by simp)
        have hFst : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (1 : ℕ∞)
            (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t) :=
          contMDiffAt_exponentialVariation γ Vi hVi_1
            (by rw [expDomain_eq_univ_of_compactSpace]; trivial)
        exact (hFst.comp t
          (contDiff_prodMk_right (n := (1 : ℕ∞)) s).contMDiff.contMDiffAt).contMDiffWithinAt
      have hFs0 : F s 0 = p := by
        simp only [F, exponentialVariation_apply, Vi, mul_zero, Real.sin_zero, zero_smul,
          smul_zero, riemannianExp_zero]
        exact maximalGeodesic_zero (I := I) (M := M) p v
      have hFs1 : F s 1 = riemannianExp I M p v := by
        simp only [F, exponentialVariation_apply, Vi, mul_one, Real.sin_pi, zero_smul,
          smul_zero, riemannianExp_zero]
        exact (riemannianExp_def p v).symm
      exact half_sq_dist_le_energy hFs_c1 hFs0 hFs1 (norm_nonneg v)
        (by rw [ofReal_norm]; exact hmin)
    have hpt (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        ‖alongCurve (leviCivitaConnection I M) γ Vi t‖ ^ 2 -
          inner ℝ (Vi t) ((leviCivitaConnection I M).curvatureTensor (γ t) (Vi t)
            (curveVelocity I γ t) (curveVelocity I γ t)) =
        Real.pi ^ 2 * Real.cos (Real.pi * t) ^ 2 -
          Real.sin (Real.pi * t) ^ 2 *
            inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
              (curveVelocity I γ t) (curveVelocity I γ t)) := by
      rw [uIcc_of_le zero_le_one] at ht
      have ht' : t ∈ Ioo (-δ₀) (1 + δ₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hUcoord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (U i) (γ t)) t :=
        differentiableAt_sectionCoord γ (U i) ((hU_sm' i t ht').mdifferentiableAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
      have hsin_d : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * r))
          (Real.pi * Real.cos (Real.pi * t)) t := by
        have h := (Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id' t).const_mul Real.pi)
        refine h.congr_deriv ?_; ring
      have hDt : alongCurve (leviCivitaConnection I M) γ Vi t =
          (Real.pi * Real.cos (Real.pi * t)) • U i t := by
        dsimp only [Vi]
        rw [alongCurve_smul (leviCivitaConnection I M) γ (U i) _ hsin_d.differentiableAt hUcoord,
          hsin_d.deriv, hU_par' i t ht', smul_zero, add_zero]
      have hUnorm : ‖U i t‖ = 1 := by
        have hsq : ‖U i t‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, hU_inner i i t ht']; simp
        nlinarith [norm_nonneg (U i t)]
      rw [hDt, norm_smul, Real.norm_eq_abs, hUnorm, mul_one, sq_abs, mul_pow]
      simp only [Vi, map_smul, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        conj_trivial]
      ring
    have h0le := nonneg_second_deriv_of_isLocalMin (Eventually.of_forall hF_min) hdiff hd2
    refine ⟨hint_Vi.congr_uIoo fun t ht ↦ by
      rw [uIoo_of_le zero_le_one] at ht
      exact hpt t (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht),
      le_trans h0le (le_of_eq (intervalIntegral.integral_congr hpt))⟩
  -- Sum over `i ∈ Finset.univ.erase i₀` and identify the trace with `Ric(γ', γ')`.
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀,
      ∫ t in (0 : ℝ)..1,
        (Real.pi ^ 2 * Real.cos (Real.pi * t) ^ 2 -
          Real.sin (Real.pi * t) ^ 2 *
            inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
              (curveVelocity I γ t) (curveVelocity I γ t))) :=
    Finset.sum_nonneg fun i _ ↦ (h2nd_full i).2
  rw [← intervalIntegral_sum _ _ fun i _ ↦ (h2nd_full i).1] at hsum_nn
  have hcard_erase : ((Finset.univ.erase i₀).card : ℝ) = (finrank ℝ E : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ finrank ℝ E := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hpt_le (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∑ i ∈ Finset.univ.erase i₀,
        (Real.pi ^ 2 * Real.cos (Real.pi * t) ^ 2 -
          Real.sin (Real.pi * t) ^ 2 *
            inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
              (curveVelocity I γ t) (curveVelocity I γ t))) ≤
      ((finrank ℝ E : ℝ) - 1) *
        (Real.pi ^ 2 * Real.cos (Real.pi * t) ^ 2 -
          k * ‖v‖ ^ 2 * Real.sin (Real.pi * t) ^ 2) := by
    have ht' : t ∈ Ioo (-δ₀) (1 + δ₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hUt_ortho : Orthonormal ℝ (fun i : Fin (finrank ℝ E) ↦ U i t) :=
      orthonormal_iff_ite.mpr fun i j ↦ hU_inner i j t ht'
    let bt : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I (γ t)) :=
      OrthonormalBasis.mk hUt_ortho
        (hUt_ortho.linearIndependent.span_eq_top_of_card_eq_finrank'
          (by rw [Fintype.card_fin, finrank_tangentSpace])).ge
    have hbt (i : Fin (finrank ℝ E)) : bt i = U i t := by simp [bt, OrthonormalBasis.coe_mk]
    have hR0 : inner ℝ (U i₀ t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i₀ t)
        (curveVelocity I γ t) (curveVelocity I γ t)) = 0 := by
      have hself : (leviCivitaConnection I M).curvatureTensor (γ t) (curveVelocity I γ t)
          (curveVelocity I γ t) (curveVelocity I γ t) = 0 := by
        have hanti := congrArg (fun L : TangentSpace I (γ t) →ₗ[ℝ] TangentSpace I (γ t) ↦
          L (curveVelocity I γ t))
          ((leviCivitaConnection I M).curvatureTensor_antisymm (γ t)
            (curveVelocity I γ t) (curveVelocity I γ t))
        simp only [LinearMap.neg_apply] at hanti
        have h2 : (2 : ℝ) • ((leviCivitaConnection I M).curvatureTensor (γ t)
            (curveVelocity I γ t) (curveVelocity I γ t) (curveVelocity I γ t)) = 0 := by
          rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hanti
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [hU_tan t ht', map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hself,
        smul_zero, inner_zero_right]
    have htrace : ∑ i ∈ Finset.univ.erase i₀,
        inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
          (curveVelocity I γ t) (curveVelocity I γ t)) =
        (leviCivitaConnection I M).ricciTensor (γ t)
          (curveVelocity I γ t) (curveVelocity I γ t) := by
      rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner (γ t) bt,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp_rw [hbt]
      rw [hR0, zero_add]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase,
      ← Finset.mul_sum, htrace]
    have hRt := hRic t ht
    rw [hspeed t] at hRt
    have hsin_nn : 0 ≤ Real.sin (Real.pi * t) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hRt hsin_nn]
  have hint_lhs : IntervalIntegrable (fun t ↦ ∑ i ∈ Finset.univ.erase i₀,
      (Real.pi ^ 2 * Real.cos (Real.pi * t) ^ 2 -
        Real.sin (Real.pi * t) ^ 2 *
          inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
            (curveVelocity I γ t) (curveVelocity I γ t)))) volume 0 1 := by
    rw [show (fun t ↦ ∑ i ∈ Finset.univ.erase i₀,
          (Real.pi ^ 2 * Real.cos (Real.pi * t) ^ 2 -
            Real.sin (Real.pi * t) ^ 2 *
              inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
                (curveVelocity I γ t) (curveVelocity I γ t)))) =
        ∑ i ∈ Finset.univ.erase i₀, fun t ↦
          Real.pi ^ 2 * Real.cos (Real.pi * t) ^ 2 -
            Real.sin (Real.pi * t) ^ 2 *
              inner ℝ (U i t) ((leviCivitaConnection I M).curvatureTensor (γ t) (U i t)
                (curveVelocity I γ t) (curveVelocity I γ t)) by ext t; simp]
    exact IntervalIntegrable.sum (Finset.univ.erase i₀) fun i _ ↦ (h2nd_full i).1
  have hint_rhs : IntervalIntegrable (fun t ↦
      ((finrank ℝ E : ℝ) - 1) *
        (Real.pi ^ 2 * Real.cos (Real.pi * t) ^ 2 -
          k * ‖v‖ ^ 2 * Real.sin (Real.pi * t) ^ 2)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hle_int := intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hpt_le
  have hcomp_rhs : ∫ t in (0 : ℝ)..1,
      ((finrank ℝ E : ℝ) - 1) *
        (Real.pi ^ 2 * Real.cos (Real.pi * t) ^ 2 -
          k * ‖v‖ ^ 2 * Real.sin (Real.pi * t) ^ 2) =
      ((finrank ℝ E : ℝ) - 1) / 2 * (Real.pi ^ 2 - k * ‖v‖ ^ 2) := by
    obtain ⟨hsin_int, hcos_int⟩ := integral_sin_pi_sq_and_cos_pi_sq
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((Continuous.intervalIntegrable (by fun_prop) 0 1))
        ((Continuous.intervalIntegrable (by fun_prop) 0 1)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos_int, hsin_int]
    ring
  have hfinal : 0 ≤ ((finrank ℝ E : ℝ) - 1) / 2 * (Real.pi ^ 2 - k * ‖v‖ ^ 2) := by
    linarith [hsum_nn, hle_int, hcomp_rhs]
  have hn1 : (0 : ℝ) < ((finrank ℝ E : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hdim
    linarith
  have hk_sq : k * ‖v‖ ^ 2 ≤ Real.pi ^ 2 := by nlinarith
  have hsq_le : ‖v‖ ^ 2 ≤ (Real.pi / Real.sqrt k) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hk.le, le_div_iff₀ hk]; linarith
  have hrhs_nn : 0 ≤ Real.pi / Real.sqrt k := by positivity
  nlinarith [norm_nonneg v]

/-- **Global Bonnet-Myers diameter theorem**:
on a compact preconnected boundaryless smooth Riemannian manifold of dimension `n ≥ 2` with
`Ric(v, v) ≥ (n - 1) k ‖v‖²` (`k > 0`), any two points `p, q : M` satisfy
`riemannianEDist I p q ≤ ENNReal.ofReal (π / √k)`. -/
theorem riemannianEDist_le_pi_div_sqrt_of_ricci_ge [CompactSpace M] [PreconnectedSpace M]
    (hdim : 2 ≤ finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (p q : M) :
    riemannianEDist I p q ≤ ENNReal.ofReal (Real.pi / Real.sqrt k) := by
  obtain ⟨v, hvq, hvn⟩ :=
    exists_riemannianExp_eq_and_enorm_eq_riemannianEDist_of_compactSpace (I := I) p q
  rw [← hvn, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (minimizing_geodesic_length_le_of_ricci_ge hdim (hvq ▸ hvn) hk
    fun t _ ↦ hRic _ _)

/-- Any initial subsegment `[0, s₀]` (`0 ≤ s₀ ≤ 1`) of a minimizing geodesic `exp_p(t v)` is
itself minimizing: `‖s₀ • v‖ₑ = riemannianEDist I p (exp_p (s₀ • v))`. -/
theorem enorm_smul_eq_riemannianEDist_of_minimizing [CompactSpace M]
    {p : M} {v : TangentSpace I p}
    (hmin : ‖v‖ₑ = riemannianEDist I p (riemannianExp I M p v))
    {s₀ : ℝ} (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1) :
    ‖s₀ • v‖ₑ = riemannianEDist I p (riemannianExp I M p (s₀ • v)) := by
  let γ := maximalGeodesic I M p v
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace p v
  have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ univ :=
    hgeo.isGeodesicCurveOn.contMDiffOn.of_le (by simp)
  have hspeed (t : ℝ) : ‖curveVelocity I γ t‖ = ‖v‖ :=
    norm_curveVelocity_maximalGeodesic_of_compactSpace p v t
  have hγ0 : γ 0 = p := maximalGeodesic_zero (I := I) (M := M) p v
  have hγs : γ s₀ = riemannianExp I M p (s₀ • v) := (riemannianExp_smul p v s₀).symm
  have hγ1 : γ 1 = riemannianExp I M p v := (riemannianExp_def p v).symm
  have hd1 : riemannianEDist I p (γ s₀) ≤ ENNReal.ofReal (s₀ * ‖v‖) := by
    have h := Manifold.riemannianEDist_le_pathELength (hγ_c1.mono (subset_univ _)) hγ0 rfl hs0
    rw [pathELength_eq_of_norm_curveVelocity_eq (fun t _ ↦ hspeed t), sub_zero,
      ← ENNReal.ofReal_mul (norm_nonneg v), mul_comm] at h
    exact h
  have hd2 : riemannianEDist I (γ s₀) (γ 1) ≤ ENNReal.ofReal ((1 - s₀) * ‖v‖) := by
    have h := Manifold.riemannianEDist_le_pathELength (hγ_c1.mono (subset_univ _)) rfl rfl hs1
    rw [pathELength_eq_of_norm_curveVelocity_eq (fun t _ ↦ hspeed t),
      ← ENNReal.ofReal_mul (norm_nonneg v), mul_comm] at h
    exact h
  have htri : ENNReal.ofReal ‖v‖ ≤
      riemannianEDist I p (γ s₀) + riemannianEDist I (γ s₀) (γ 1) := by
    rw [ofReal_norm, hmin, ← hγ1]; exact Manifold.riemannianEDist_triangle
  have hsum : ENNReal.ofReal (s₀ * ‖v‖) + ENNReal.ofReal ((1 - s₀) * ‖v‖) =
      ENNReal.ofReal ‖v‖ := by
    rw [← ENNReal.ofReal_add (by positivity) (by nlinarith [norm_nonneg v])]
    congr 1; ring
  have hle1 : ENNReal.ofReal (s₀ * ‖v‖) ≤ riemannianEDist I p (γ s₀) := by
    have h1 : ENNReal.ofReal (s₀ * ‖v‖) + ENNReal.ofReal ((1 - s₀) * ‖v‖) ≤
        riemannianEDist I p (γ s₀) + ENNReal.ofReal ((1 - s₀) * ‖v‖) :=
      le_trans (hsum ▸ htri) (add_le_add le_rfl hd2)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1
  have hnorm_smul : ‖s₀ • v‖ₑ = ENNReal.ofReal (s₀ * ‖v‖) := by
    rw [← ofReal_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
  rw [hnorm_smul, ← hγs]
  exact le_antisymm hle1 hd1

/-! ### 5. Gradient Integration Along Geodesics -/

/-- **Gradient integration along a maximal geodesic**:
if `f : M → ℝ` is smooth on a compact boundaryless Riemannian manifold and
`‖mgradient I f (maximalGeodesic I M p v t)‖ ≤ K` for all `t ∈ [0, 1]`, then
`|f (riemannianExp I M p v) - f p| ≤ K * ‖v‖`. -/
theorem abs_sub_le_mul_norm_of_mgradient_le [CompactSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {p : M} {v : TangentSpace I p} {K : ℝ}
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ‖mgradient I f (maximalGeodesic I M p v t)‖ ≤ K) :
    |f (riemannianExp I M p v) - f p| ≤ K * ‖v‖ := by
  let γ := maximalGeodesic I M p v
  have hγ_mdiff (t : ℝ) : MDiffAt γ t := mdiffAt_maximalGeodesic_of_compactSpace p v t
  have hspeed (t : ℝ) : ‖curveVelocity I γ t‖ = ‖v‖ :=
    norm_curveVelocity_maximalGeodesic_of_compactSpace p v t
  have hd (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (f ∘ γ) (inner ℝ (mgradient I f (γ t)) (curveVelocity I γ t))
        (Icc 0 1) t := by
    have h1 := hasDerivAt_comp_curve ((hf (γ t)).mdifferentiableAt (by simp))
      (hasMFDerivAt_curveVelocity (hγ_mdiff t))
    rw [← inner_mgradient] at h1
    exact h1.hasDerivWithinAt
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖inner ℝ (mgradient I f (γ t)) (curveVelocity I γ t)‖ ≤ K * ‖v‖ := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    calc |inner ℝ (mgradient I f (γ t)) (curveVelocity I γ t)|
        ≤ ‖mgradient I f (γ t)‖ * ‖curveVelocity I γ t‖ := abs_real_inner_le_norm _ _
      _ ≤ K * ‖v‖ := by
          rw [hspeed t]; exact mul_le_mul_of_nonneg_right (hgrad t ht) (norm_nonneg v)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbound (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [Function.comp_apply, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  have hγ0 : γ 0 = p := maximalGeodesic_zero (I := I) (M := M) p v
  have hγ1 : γ 1 = riemannianExp I M p v := (riemannianExp_def p v).symm
  rwa [hγ0, hγ1] at hmvt

end BonnetMyers

end TauCeti.Manifold
