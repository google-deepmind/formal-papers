module

public import PaperLib.Geometry.Complex.LempertManifold
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure

import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Kobayashi Isometries, Anti-Holomorphic Maps, and the Gaussier–Seshadri Conjecture

Distance and infinitesimal metric isometries for the Kobayashi and Carathéodory structures on
complex manifolds, `C^1` differentiation of invariant distances along chart curves,
anti-holomorphic maps and their equivalence with `(J_M, -J_N)`-pseudoholomorphicity, Kobayashi
hyperbolicity and biholomorphism invariance, product decomposability, and the open
Gaussier–Seshadri isometry rigidity conjecture, developed under standard Lean axioms.

## Main declarations

* `Complex.IsKobayashiDistIsometry`, `Complex.isKobayashiDistIsometry_def`,
  `Complex.isKobayashiDistIsometry_iff`, `Complex.IsKobayashiMetricIsometry`,
  `Complex.isKobayashiMetricIsometry_def`, `Complex.isKobayashiMetricIsometry_iff`:
  Kobayashi distance and `C^1` Kobayashi–Royden metric isometries.
* `Complex.tendsto_caratheodoryDist_div_abs`,
  `Complex.tendsto_caratheodoryPoincareDist_div_abs`,
  `Complex.caratheodoryReiffen_eq_of_caratheodoryDist_eq`,
  `Complex.caratheodoryReiffen_eq_of_caratheodoryPoincareDist_eq`,
  `Complex.isKobayashiMetricIsometry_of_isKobayashiDistIsometry`: infinitesimal differentiation of
  Carathéodory distances and passage from `C^1` Kobayashi distance isometries to metric
  isometries on Lempert manifolds.
* `Complex.IsAntiholomorphicAt`, `Complex.isAntiholomorphicAt_def`,
  `Complex.isAntiholomorphicAt_iff`, `Complex.IsAntiholomorphic`, `Complex.isAntiholomorphic_def`,
  `Complex.isAntiholomorphic_iff`, `Complex.isAntiholomorphicAt_iff_isPseudoholomorphicAt`,
  `Complex.isAntiholomorphic_iff_isPseudoholomorphic`, `Complex.isAntiholomorphicAt_opens_iff`:
  anti-holomorphic maps on complex manifolds, chart criterion on open subsets, and equivalence
  with `(J_M, -J_N)`-pseudoholomorphic maps.
* `Complex.IsKobayashiHyperbolic`, `Complex.isKobayashiHyperbolic_def`,
  `Complex.isKobayashiHyperbolic_iff`, `Complex.isKobayashiHyperbolic_of_diffeomorph`,
  `Complex.IsBiholomorphicToProduct`, `Complex.isBiholomorphicToProduct_def`,
  `Complex.isBiholomorphicToProduct_iff`, `Complex.GaussierSeshadriConjectureFor`,
  `Complex.gaussierSeshadriConjectureFor_def`, `Complex.gaussierSeshadriConjectureFor_iff`,
  `Complex.GaussierSeshadriConjecture`, `Complex.gaussierSeshadriConjecture_def`,
  `Complex.not_isBiholomorphicToProduct_of_finrank_le_one`: Kobayashi hyperbolicity, product
  irreducibility, dimension-one irreducibility, and the Gaussier–Seshadri conjecture.

## References

* Anand Chavan, *Rigidity of Kobayashi isometries of a class of 2-dimensional Lempert
  manifolds*, arXiv:2509.05480 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set TopologicalSpace Topology TauCeti
open scoped ComplexConjugate ContDiff ENNReal Manifold TauCeti.ComplexManifold

namespace Complex

/-! ### 1. Kobayashi distance and metric isometries and `C^1` differentiation -/

section KobayashiIsometries

variable (E M E' N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace N] [ChartedSpace E' N]

/-- `F : M → N` is a **Kobayashi distance isometry** if `k_M(z, w) = k_N(F z, F w)` for all
`z, w : M`. -/
def IsKobayashiDistIsometry (F : M → N) : Prop :=
  ∀ z w : M, kobayashiManifoldDist E M z w = kobayashiManifoldDist E' N (F z) (F w)

/-- Definitional unfolding of `Complex.IsKobayashiDistIsometry`. -/
theorem isKobayashiDistIsometry_def (F : M → N) :
    IsKobayashiDistIsometry E M E' N F =
      (∀ z w : M, kobayashiManifoldDist E M z w = kobayashiManifoldDist E' N (F z) (F w)) := by
  rfl

/-- `F : M → N` is a **`C^1` Kobayashi metric isometry** if `F` is `C^1`-smooth over `ℝ` and
preserves `kobayashiRoyden` under the real manifold differential
`mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F`. -/
def IsKobayashiMetricIsometry (F : M → N) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 F ∧
    ∀ (z : M) (X : TangentSpace 𝓘(ℝ, E) z),
      kobayashiRoyden E M z
        (RestrictScalars.addEquiv ℝ ℂ _
          ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) z).symm X)) =
      kobayashiRoyden E' N (F z)
        (RestrictScalars.addEquiv ℝ ℂ _
          ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) (F z)).symm
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F z X)))

/-- Definitional unfolding of `Complex.IsKobayashiMetricIsometry`. -/
theorem isKobayashiMetricIsometry_def (F : M → N) :
    IsKobayashiMetricIsometry E M E' N F =
      (ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 F ∧
        ∀ (z : M) (X : TangentSpace 𝓘(ℝ, E) z),
          kobayashiRoyden E M z
            (RestrictScalars.addEquiv ℝ ℂ _
              ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) z).symm X)) =
          kobayashiRoyden E' N (F z)
            (RestrictScalars.addEquiv ℝ ℂ _
              ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) (F z)).symm
                (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F z X)))) := by rfl

variable {E M E' N}

/-- Characterization of `Complex.IsKobayashiDistIsometry`. -/
@[simp, grind =]
theorem isKobayashiDistIsometry_iff {F : M → N} :
    IsKobayashiDistIsometry E M E' N F ↔
      ∀ z w : M, kobayashiManifoldDist E M z w = kobayashiManifoldDist E' N (F z) (F w) := by
  rfl

/-- Characterization of `Complex.IsKobayashiMetricIsometry`. -/
@[simp, grind =]
theorem isKobayashiMetricIsometry_iff {F : M → N} :
    IsKobayashiMetricIsometry E M E' N F ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 F ∧
        ∀ (z : M) (X : TangentSpace 𝓘(ℝ, E) z),
          kobayashiRoyden E M z
            (RestrictScalars.addEquiv ℝ ℂ _
              ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) z).symm X)) =
          kobayashiRoyden E' N (F z)
            (RestrictScalars.addEquiv ℝ ℂ _
              ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) (F z)).symm
                (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F z X))) := by rfl

/-- Infinitesimal differentiation of `caratheodoryDist` along a curve `σ : ℝ → M` through `z` with
chart derivative `tangentSpaceCastModel 𝓘(ℝ, E) z X`: `caratheodoryDist E M z (σ t) / |t|` tends
to `caratheodoryReiffen` at `(z, X)` as `t → 0` (`t ≠ 0`). -/
theorem tendsto_caratheodoryDist_div_abs [IsManifold 𝓘(ℂ, E) 1 M] {z : M}
    {X : TangentSpace 𝓘(ℝ, E) z} {σ : ℝ → M} (hσ0 : σ 0 = z) (hσ_cont : ContinuousAt σ 0)
    (hσ_deriv : HasDerivAt (chartAt E z ∘ σ) (tangentSpaceCastModel 𝓘(ℝ, E) z X) 0) :
    Tendsto (fun t : ℝ ↦ caratheodoryDist E M z (σ t) / |t|) (𝓝[≠] 0)
      (𝓝 (caratheodoryReiffen E M z
        (RestrictScalars.addEquiv ℝ ℂ _
          ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) z).symm X)))) := by
  let V : TangentSpace 𝓘(ℂ, E) z :=
    RestrictScalars.addEquiv ℝ ℂ _
      ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) z).symm X)
  let v : E := tangentSpaceCastModel 𝓘(ℝ, E) z X
  have hvV : tangentSpaceCastModel 𝓘(ℂ, E) z V = v := by simp [V, v]
  let e := chartAt E z
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp e.open_target (e z)
    (e.map_source (mem_chart_source E z))
  have he_cont : ContinuousAt (e ∘ σ) 0 := hσ_deriv.continuousAt
  have hev_src : ∀ᶠ t : ℝ in 𝓝 0, σ t ∈ e.source :=
    hσ_cont.preimage_mem_nhds (e.open_source.mem_nhds (hσ0 ▸ mem_chart_source E z))
  have hev_ball : ∀ᶠ t : ℝ in 𝓝 0, e (σ t) ∈ Metric.ball (e z) R := by
    have h0 : (e ∘ σ) 0 ∈ Metric.ball (e z) R := by
      simp [Function.comp_apply, hσ0, mem_ball_self hR]
    exact he_cont.preimage_mem_nhds (isOpen_ball.mem_nhds h0)
  let err : ℝ → ℝ := fun t ↦
    (1 / R) * (‖e (σ t) - e z - t • v‖ / |t|) +
      (2 / R ^ 2) * (‖e (σ t) - e z‖ / |t|) * ‖e (σ t) - e z‖
  have hub_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      caratheodoryDist E M z (σ t) / |t| ≤ caratheodoryReiffen E M z V + err t := by
    filter_upwards [nhdsWithin_le_nhds hev_src, nhdsWithin_le_nhds hev_ball,
      self_mem_nhdsWithin] with t ht_s ht_b ht_ne
    have ht_abs : 0 < |t| := abs_pos.mpr ht_ne
    rw [caratheodoryDist_comm z (σ t), caratheodoryDist_eq_sSup_zero (σ t) z,
      div_le_iff₀ ht_abs]
    refine csSup_le ⟨0, fun _ ↦ 0, mdifferentiable_const,
      fun _ ↦ mem_ball_self zero_lt_one, rfl, by simp⟩ ?_
    rintro _ ⟨g, hg, hmaps, hgz, rfl⟩
    let h : E → ℂ := g ∘ e.symm
    have hh_diff : DifferentiableOn ℂ h (Metric.ball (e z) R) := fun w hw ↦ by
      have hsymm : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm w :=
        ((contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := z)).mdifferentiableOn
          one_ne_zero).mdifferentiableAt (e.open_target.mem_nhds (hball hw))
      exact (mdifferentiableAt_iff_differentiableAt.mp
        ((hg (e.symm w)).comp w hsymm)).differentiableWithinAt
    have hhz : h (e z) = 0 := by
      simp [h, e, (chartAt E z).left_inv (mem_chart_source E z), hgz]
    have hh_cl : MapsTo h (Metric.ball (e z) R) (Metric.closedBall (h (e z)) 1) := by
      rw [hhz]; exact fun w _ ↦ ball_subset_closedBall (hmaps (e.symm w))
    have hfd_norm : ‖fderiv ℂ h (e z)‖ ≤ 1 / R :=
      _root_.Complex.norm_fderiv_le_div_of_mapsTo_ball hh_diff hh_cl hR
    let H : E → ℂ := fun w ↦ h w - fderiv ℂ h (e z) (w - e z)
    have hH_diff : DifferentiableOn ℂ H (Metric.ball (e z) R) :=
      hh_diff.sub (((fderiv ℂ h (e z)).differentiable.comp
        (differentiable_id.sub (differentiable_const (e z)))).differentiableOn)
    have hHz : H (e z) = 0 := by simp [H, hhz]
    have hH_maps : MapsTo H (Metric.ball (e z) R) (Metric.closedBall (H (e z)) 2) := by
      rw [hHz]; intro w hw; rw [mem_closedBall_zero_iff]
      have hw_norm : ‖w - e z‖ < R := by simpa [dist_eq_norm] using mem_ball.mp hw
      calc ‖h w - fderiv ℂ h (e z) (w - e z)‖
          ≤ ‖h w‖ + ‖fderiv ℂ h (e z) (w - e z)‖ := norm_sub_le _ _
        _ ≤ 1 + ‖fderiv ℂ h (e z)‖ * ‖w - e z‖ :=
            add_le_add (mem_ball_zero_iff.mp (hmaps _)).le
              (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ 1 + (1 / R) * R := add_le_add le_rfl
            (mul_le_mul hfd_norm hw_norm.le (norm_nonneg _) (by positivity))
        _ = 2 := by field_simp [hR.ne']; norm_num
    have hH_o : (H · - H (e z)) =o[𝓝 (e z)] (fun w ↦ ‖w - e z‖ ^ 1) := by
      have hd_ez :=
        (hh_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasFDerivAt
      simpa [H, hhz, pow_one] using hd_ez.isLittleO
    have hquad :=
      _root_.Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hH_diff hH_maps hH_o ht_b
    rw [hHz, dist_zero_right, dist_eq_norm, pow_two] at hquad
    have hgst : g (σ t) = h (e (σ t)) := by
      dsimp only [h]; rw [Function.comp_apply, e.left_inv ht_s]
    have hmv : fderiv ℂ h (e z) v = mvfderiv 𝓘(ℂ, E) g z V := by
      rw [← hvV]
      simpa [mvfderiv, NormedSpace.fromTangentSpace, writtenInExtChartAt, h, e] using
        ((hg z).tangentSpaceCastModel_mfderiv_apply V).symm
    have hvec : e (σ t) - e z = (t : ℂ) • v + (e (σ t) - e z - t • v) := by
      rw [_root_.Complex.coe_smul]; abel
    have hsplit : h (e (σ t)) =
        (t : ℂ) * mvfderiv 𝓘(ℂ, E) g z V +
          fderiv ℂ h (e z) (e (σ t) - e z - t • v) + H (e (σ t)) := by
      have hlin : fderiv ℂ h (e z) (e (σ t) - e z) =
          (t : ℂ) * mvfderiv 𝓘(ℂ, E) g z V + fderiv ℂ h (e z) (e (σ t) - e z - t • v) := by
        calc fderiv ℂ h (e z) (e (σ t) - e z)
            = fderiv ℂ h (e z) ((t : ℂ) • v + (e (σ t) - e z - t • v)) := congrArg _ hvec
          _ = (t : ℂ) * mvfderiv 𝓘(ℂ, E) g z V +
                fderiv ℂ h (e z) (e (σ t) - e z - t • v) := by
              rw [map_add, map_smul, hmv, smul_eq_mul]
      dsimp only [H]; rw [hlin]; ring
    have ht1 : ‖fderiv ℂ h (e z) (e (σ t) - e z - t • v)‖ ≤
        (1 / R) * ‖e (σ t) - e z - t • v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hfd_norm (norm_nonneg _))
    have hreiff : ‖mvfderiv 𝓘(ℂ, E) g z V‖ ≤ caratheodoryReiffen E M z V :=
      le_caratheodoryReiffen z V hg hmaps hgz
    have hquad_norm : ‖H (e (σ t))‖ ≤ 2 * ((‖e (σ t) - e z‖ / R) * (‖e (σ t) - e z‖ / R)) := by
      simpa [H, hhz] using hquad
    rw [hgst, hsplit]
    calc ‖(t : ℂ) * mvfderiv 𝓘(ℂ, E) g z V +
            fderiv ℂ h (e z) (e (σ t) - e z - t • v) + H (e (σ t))‖
        ≤ ‖(t : ℂ) * mvfderiv 𝓘(ℂ, E) g z V +
            fderiv ℂ h (e z) (e (σ t) - e z - t • v)‖ + ‖H (e (σ t))‖ := norm_add_le _ _
      _ ≤ ‖(t : ℂ) * mvfderiv 𝓘(ℂ, E) g z V‖ + ‖fderiv ℂ h (e z) (e (σ t) - e z - t • v)‖ +
            ‖H (e (σ t))‖ := by gcongr; exact norm_add_le _ _
      _ ≤ |t| * caratheodoryReiffen E M z V + (1 / R) * ‖e (σ t) - e z - t • v‖ +
            2 * ((‖e (σ t) - e z‖ / R) * (‖e (σ t) - e z‖ / R)) := by
          rw [norm_mul, _root_.Complex.norm_real, Real.norm_eq_abs]
          gcongr
      _ = (caratheodoryReiffen E M z V + err t) * |t| := by
          dsimp only [err]; field_simp [ht_abs.ne', hR.ne']; ring
  have herr_lim : Tendsto err (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ ‖e (σ t) - e z - t • v‖ / |t|) (𝓝[≠] 0) (𝓝 0) := by
      have ht0 := (hasDerivAt_iff_tendsto.mp hσ_deriv).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      refine ht0.congr fun t ↦ ?_
      change ‖t - 0‖⁻¹ * ‖e (σ t) - (e ∘ σ) 0 - (t - 0) • v‖ = _
      simp [Function.comp_apply, hσ0, Real.norm_eq_abs, inv_mul_eq_div]
    have h2 : Tendsto (fun t : ℝ ↦ ‖e (σ t) - e z‖ / |t|) (𝓝[≠] 0) (𝓝 ‖v‖) := by
      have hsl := hσ_deriv.tendsto_slope.norm
      refine hsl.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
      rw [slope_def_module, Function.comp_apply, Function.comp_apply, hσ0, sub_zero, norm_smul,
        norm_inv, Real.norm_eq_abs, inv_mul_eq_div]
    have h3 : Tendsto (fun t : ℝ ↦ ‖e (σ t) - e z‖) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ ↦ ‖(e ∘ σ) t - e z‖) (𝓝 0) (𝓝 ‖(e ∘ σ) 0 - e z‖) :=
        (he_cont.sub continuousAt_const).norm
      simpa [Function.comp_apply, hσ0] using hc.mono_left nhdsWithin_le_nhds
    have htot := ((tendsto_const_nhds (x := 1 / R)).mul h1).add
      (((tendsto_const_nhds (x := 2 / R ^ 2)).mul h2).mul h3)
    simpa [err] using htot
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hne : {r : ℝ | ∃ f : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f ∧
      (∀ p : M, f p ∈ Metric.ball (0 : ℂ) 1) ∧ f z = 0 ∧
      r = ‖mvfderiv 𝓘(ℂ, E) f z V‖}.Nonempty :=
    ⟨0, fun _ ↦ 0, mdifferentiable_const, fun _ ↦ mem_ball_self zero_lt_one, rfl,
      by simp [mvfderiv_const]⟩
  obtain ⟨_, ⟨g, hg, hmaps, hgz, rfl⟩, hg_lt⟩ := exists_lt_of_lt_csSup hne
    (show caratheodoryReiffen E M z V - ε / 2 < _ by
      rw [← caratheodoryReiffen_def]; linarith)
  have hgσ_deriv : HasDerivAt (g ∘ σ) (mvfderiv 𝓘(ℂ, E) g z V) 0 := by
    let h : E → ℂ := g ∘ e.symm
    have hh_at : DifferentiableAt ℂ h (e z) := by
      have hsymm : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (e z) :=
        ((contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := z)).mdifferentiableOn
          one_ne_zero).mdifferentiableAt
          (e.open_target.mem_nhds (e.map_source (mem_chart_source E z)))
      exact mdifferentiableAt_iff_differentiableAt.mp ((hg (e.symm (e z))).comp (e z) hsymm)
    have hmv : fderiv ℂ h (e z) v = mvfderiv 𝓘(ℂ, E) g z V := by
      rw [← hvV]
      simpa [mvfderiv, NormedSpace.fromTangentSpace, writtenInExtChartAt, h, e] using
        ((hg z).tangentSpaceCastModel_mfderiv_apply V).symm
    have hcomp : HasDerivAt (h ∘ (e ∘ σ)) (mvfderiv 𝓘(ℂ, E) g z V) 0 := by
      rw [← hmv]
      have hd0 : (e ∘ σ) 0 = e z := by simp [Function.comp_apply, hσ0]
      have hh_at0 : HasFDerivAt h (fderiv ℂ h (e z)) ((e ∘ σ) 0) := hd0 ▸ hh_at.hasFDerivAt
      simpa [ContinuousLinearMap.coe_restrictScalars'] using
        (hh_at0.restrictScalars ℝ).comp_hasDerivAt 0 hσ_deriv
    refine hcomp.congr_of_eventuallyEq (hev_src.mono fun t ht ↦ ?_)
    dsimp only [h, Function.comp_apply]
    rw [e.left_inv ht]
  have hgσ_lim :
      Tendsto (fun t : ℝ ↦ ‖g (σ t)‖ / |t|) (𝓝[≠] 0) (𝓝 ‖mvfderiv 𝓘(ℂ, E) g z V‖) := by
    refine hgσ_deriv.tendsto_slope.norm.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    rw [slope_def_module, Function.comp_apply, Function.comp_apply, hσ0, hgz, sub_zero, sub_zero,
      norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_eq_div]
  filter_upwards [hub_ev, Metric.tendsto_nhds.mp herr_lim (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hgσ_lim (ε / 2) (half_pos hε), self_mem_nhdsWithin]
    with t hub herr_t hlow_t ht_ne
  have ht_abs : 0 < |t| := abs_pos.mpr ht_ne
  have herr_le : err t < ε / 2 := by
    rw [Real.dist_eq, sub_zero] at herr_t
    exact (le_abs_self _).trans_lt herr_t
  have hlow_g : ‖g (σ t)‖ / |t| ≤ caratheodoryDist E M z (σ t) / |t| := by
    refine div_le_div_of_nonneg_right ?_ ht_abs.le
    simpa [hgz] using le_caratheodoryDist z (σ t) hg hmaps
  have hg_close : ‖mvfderiv 𝓘(ℂ, E) g z V‖ - ε / 2 < ‖g (σ t)‖ / |t| := by
    rw [Real.dist_eq, abs_lt] at hlow_t
    linarith [hlow_t.1]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Infinitesimal differentiation of `caratheodoryPoincareDist` along a curve `σ : ℝ → M` through
`z` with chart derivative `tangentSpaceCastModel 𝓘(ℝ, E) z X`. -/
theorem tendsto_caratheodoryPoincareDist_div_abs [IsManifold 𝓘(ℂ, E) 1 M] {z : M}
    {X : TangentSpace 𝓘(ℝ, E) z} {σ : ℝ → M} (hσ0 : σ 0 = z) (hσ_cont : ContinuousAt σ 0)
    (hσ_deriv : HasDerivAt (chartAt E z ∘ σ) (tangentSpaceCastModel 𝓘(ℝ, E) z X) 0) :
    Tendsto (fun t : ℝ ↦ (caratheodoryPoincareDist E M z (σ t)).toReal / |t|) (𝓝[≠] 0)
      (𝓝 (caratheodoryReiffen E M z
        (RestrictScalars.addEquiv ℝ ℂ _
          ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) z).symm X)))) := by
  let γ := caratheodoryReiffen E M z
    (RestrictScalars.addEquiv ℝ ℂ _
      ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) z).symm X))
  have hc_div : Tendsto (fun t : ℝ ↦ caratheodoryDist E M z (σ t) / |t|) (𝓝[≠] 0) (𝓝 γ) :=
    tendsto_caratheodoryDist_div_abs hσ0 hσ_cont hσ_deriv
  have habs0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) :=
    (continuous_abs.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp)
  have hc0 : Tendsto (fun t : ℝ ↦ caratheodoryDist E M z (σ t)) (𝓝[≠] 0) (𝓝 0) := by
    have hmul := hc_div.mul habs0
    rw [mul_zero] at hmul
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have ht_ne : |t| ≠ 0 := abs_ne_zero.mpr ht
    exact div_mul_cancel₀ _ ht_ne
  have hev_lt1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, caratheodoryDist E M z (σ t) < 1 / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hc0 (1 / 2) (by norm_num)] with t ht
    rw [Real.dist_eq, sub_zero] at ht
    exact (le_abs_self _).trans_lt ht
  have hden_lim : Tendsto (fun t : ℝ ↦ (caratheodoryDist E M z (σ t) / |t|) /
      (1 - caratheodoryDist E M z (σ t) ^ 2)) (𝓝[≠] 0) (𝓝 γ) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - caratheodoryDist E M z (σ t) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hc0.pow 2)
    have hdiv := hc_div.div h1 one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc_div hden_lim ?_ ?_
  · filter_upwards [hev_lt1] with t ht
    have hlt1 : caratheodoryDist E M z (σ t) < 1 := ht.trans (by norm_num)
    have hnn := caratheodoryDist_nonneg (E := E) (M := M) z (σ t)
    rw [caratheodoryPoincareDist_eq_ofReal_artanh (E := E) (M := M) hlt1,
      ENNReal.toReal_ofReal (Real.artanh_nonneg hnn)]
    exact div_le_div_of_nonneg_right (Real.self_le_artanh hnn hlt1) (abs_nonneg t)
  · filter_upwards [hev_lt1] with t ht
    have hlt1 : caratheodoryDist E M z (σ t) < 1 := ht.trans (by norm_num)
    have hnn := caratheodoryDist_nonneg (E := E) (M := M) z (σ t)
    rw [caratheodoryPoincareDist_eq_ofReal_artanh (E := E) (M := M) hlt1,
      ENNReal.toReal_ofReal (Real.artanh_nonneg hnn), div_right_comm]
    exact div_le_div_of_nonneg_right (Real.artanh_le_self_div_one_sub_sq hnn hlt1) (abs_nonneg t)

/-- Existence of a local chart curve through `z` realizing any real tangent vector `X`. -/
private lemma exists_chart_curve_for_tangent (z : M)
    (X : TangentSpace 𝓘(ℝ, E) z) :
    ∃ σ : ℝ → M, σ 0 = z ∧ ContinuousAt σ 0 ∧
      HasDerivAt (chartAt E z ∘ σ) (tangentSpaceCastModel 𝓘(ℝ, E) z X) 0 := by
  let e := chartAt E z
  let u : E := tangentSpaceCastModel 𝓘(ℝ, E) z X
  let γ : ℝ → E := fun t ↦ e z + t • u
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = e z := by simp [γ]
  let σ : ℝ → M := e.symm ∘ γ
  have hσ0 : σ 0 = z := by simp [σ, γ, e, (chartAt E z).left_inv (mem_chart_source E z)]
  have hσ_cont : ContinuousAt σ 0 :=
    (e.continuousAt_symm (hγ0 ▸ e.map_source (mem_chart_source E z))).comp hγ_cont.continuousAt
  have hev_t : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ e.target :=
    hγ_cont.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (hγ0 ▸ e.map_source (mem_chart_source E z)))
  have hγ_deriv : HasDerivAt γ u 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ e z + t • u) (0 + (1 : ℝ) • u) 0 :=
      (hasDerivAt_const (0 : ℝ) (e z)).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
    simpa only [zero_add, one_smul] using h1
  have hσ_deriv : HasDerivAt (e ∘ σ) u 0 :=
    hγ_deriv.congr_of_eventuallyEq (hev_t.mono fun t ht ↦ e.right_inv ht)
  exact ⟨σ, hσ0, hσ_cont, hσ_deriv⟩

/-- Pushforward of a chart curve along `MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') F z`. -/
private lemma hasDerivAt_chart_comp_map {z : M} {X : TangentSpace 𝓘(ℝ, E) z} {σ : ℝ → M}
    (hσ0 : σ 0 = z) (hσ_cont : ContinuousAt σ 0)
    (hσ_deriv : HasDerivAt (chartAt E z ∘ σ) (tangentSpaceCastModel 𝓘(ℝ, E) z X) 0)
    {F : M → N} (hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') F z) :
    (F ∘ σ) 0 = F z ∧ ContinuousAt (F ∘ σ) 0 ∧
      HasDerivAt (chartAt E' (F z) ∘ (F ∘ σ))
        (tangentSpaceCastModel 𝓘(ℝ, E') (F z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F z X)) 0 := by
  refine ⟨by simp [hσ0], (hσ0 ▸ hF.continuousAt : ContinuousAt F (σ 0)).comp hσ_cont, ?_⟩
  have hw_diff :
      DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E') z F) (chartAt E z z) :=
    hF.differentiableAt_writtenInExtChartAt
  have hmv := hF.tangentSpaceCastModel_mfderiv_apply X
  have hd0 : (chartAt E z ∘ σ) 0 = chartAt E z z := by simp [Function.comp_apply, hσ0]
  have hcomp : HasDerivAt (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E') z F ∘ (chartAt E z ∘ σ))
      (tangentSpaceCastModel 𝓘(ℝ, E') (F z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F z X)) 0 := by
    rw [hmv]
    have h1 := (hd0 ▸ hw_diff.hasFDerivAt).comp_hasDerivAt 0 hσ_deriv
    rw [hd0] at h1
    exact h1
  have hev_src : ∀ᶠ t : ℝ in 𝓝 0, σ t ∈ (chartAt E z).source :=
    hσ_cont.preimage_mem_nhds ((chartAt E z).open_source.mem_nhds (hσ0 ▸ mem_chart_source E z))
  refine hcomp.congr_of_eventuallyEq (hev_src.mono fun t ht ↦ ?_)
  change chartAt E' (F z) (F (σ t)) =
    (extChartAt 𝓘(ℝ, E') (F z)) (F ((extChartAt 𝓘(ℝ, E) z).symm (chartAt E z (σ t))))
  have ht' : σ t ∈ (extChartAt 𝓘(ℝ, E) z).source := by simpa [extChartAt_source] using ht
  have hL : (extChartAt 𝓘(ℝ, E) z).symm (chartAt E z (σ t)) = σ t :=
    (extChartAt 𝓘(ℝ, E) z).left_inv ht'
  rw [hL]; rfl

/-- **Every `C^1` Möbius-Carathéodory distance isometry between complex manifolds is a
Carathéodory–Reiffen metric isometry**. -/
theorem caratheodoryReiffen_eq_of_caratheodoryDist_eq [IsManifold 𝓘(ℂ, E) 1 M]
    [IsManifold 𝓘(ℂ, E') 1 N] {F : M → N} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 F)
    (hisom : ∀ z w : M, caratheodoryDist E M z w = caratheodoryDist E' N (F z) (F w))
    (z : M) (X : TangentSpace 𝓘(ℝ, E) z) :
    caratheodoryReiffen E M z
        (RestrictScalars.addEquiv ℝ ℂ _
          ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) z).symm X)) =
      caratheodoryReiffen E' N (F z)
        (RestrictScalars.addEquiv ℝ ℂ _
          ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) (F z)).symm
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F z X))) := by
  obtain ⟨σ, hσ0, hσ_cont, hσ_deriv⟩ := exists_chart_curve_for_tangent z X
  obtain ⟨hFσ0, hFσ_cont, hFσ_deriv⟩ :=
    hasDerivAt_chart_comp_map hσ0 hσ_cont hσ_deriv (hF.mdifferentiable one_ne_zero z)
  exact tendsto_nhds_unique
    ((tendsto_caratheodoryDist_div_abs hσ0 hσ_cont hσ_deriv).congr fun t ↦ by
      rw [Function.comp_apply, hisom z (σ t)])
    (tendsto_caratheodoryDist_div_abs hFσ0 hFσ_cont hFσ_deriv)

/-- **Every `C^1` Poincaré-Carathéodory distance isometry between complex manifolds is a
Carathéodory–Reiffen metric isometry**. -/
theorem caratheodoryReiffen_eq_of_caratheodoryPoincareDist_eq [IsManifold 𝓘(ℂ, E) 1 M]
    [IsManifold 𝓘(ℂ, E') 1 N] {F : M → N} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 F)
    (hisom : ∀ z w : M,
      caratheodoryPoincareDist E M z w = caratheodoryPoincareDist E' N (F z) (F w))
    (z : M) (X : TangentSpace 𝓘(ℝ, E) z) :
    caratheodoryReiffen E M z
        (RestrictScalars.addEquiv ℝ ℂ _
          ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) z).symm X)) =
      caratheodoryReiffen E' N (F z)
        (RestrictScalars.addEquiv ℝ ℂ _
          ((tangentSpaceRestrictScalarsSelfLinearEquiv ℝ (A := ℂ) (F z)).symm
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F z X))) := by
  obtain ⟨σ, hσ0, hσ_cont, hσ_deriv⟩ := exists_chart_curve_for_tangent z X
  obtain ⟨hFσ0, hFσ_cont, hFσ_deriv⟩ :=
    hasDerivAt_chart_comp_map hσ0 hσ_cont hσ_deriv (hF.mdifferentiable one_ne_zero z)
  exact tendsto_nhds_unique
    ((tendsto_caratheodoryPoincareDist_div_abs hσ0 hσ_cont hσ_deriv).congr fun t ↦ by
      rw [Function.comp_apply, hisom z (σ t)])
    (tendsto_caratheodoryPoincareDist_div_abs hFσ0 hFσ_cont hFσ_deriv)

/-- **Every `C^1` Kobayashi distance isometry between Lempert manifolds is a Kobayashi metric
isometry** (`IsKobayashiMetricIsometry`). -/
theorem isKobayashiMetricIsometry_of_isKobayashiDistIsometry [IsManifold 𝓘(ℂ, E) 1 M]
    [IsManifold 𝓘(ℂ, E') 1 N] (hM : IsLempertManifold E M) (hN : IsLempertManifold E' N)
    {F : M → N} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 F)
    (hisom : IsKobayashiDistIsometry E M E' N F) :
    IsKobayashiMetricIsometry E M E' N F := by
  rw [isLempertManifold_iff] at hM hN
  rw [isKobayashiDistIsometry_iff] at hisom
  rw [isKobayashiMetricIsometry_iff]
  refine ⟨hF, fun z X ↦ ?_⟩
  rw [hM.2.2 z _, hN.2.2 (F z) _]
  refine caratheodoryReiffen_eq_of_caratheodoryPoincareDist_eq hF (fun p q ↦ ?_) z X
  rw [← (hM.2.1 p q).2, ← (hN.2.1 (F p) (F q)).2, hisom p q]

end KobayashiIsometries

/-! ### 2. Anti-holomorphic maps and the Gaussier–Seshadri conjecture -/

section AntiholomorphicMaps

variable (E M E' N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace N] [ChartedSpace E' N]

/-- A map `F : M → N` between complex manifolds is **anti-holomorphic at `x`**
(`IsAntiholomorphicAt E M E' N F x`) if it is `ℝ`-differentiable at `x` and its real differential
anti-commutes with multiplication by `I` in model coordinates. -/
def IsAntiholomorphicAt (F : M → N) (x : M) : Prop :=
  MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') F x ∧
    ∀ v : TangentSpace 𝓘(ℝ, E) x,
      tangentSpaceCastModel 𝓘(ℝ, E') (F x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F x
          ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm
            (_root_.Complex.I • tangentSpaceCastModel 𝓘(ℝ, E) x v))) =
      -(_root_.Complex.I •
        tangentSpaceCastModel 𝓘(ℝ, E') (F x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F x v))

/-- Definitional unfolding of `Complex.IsAntiholomorphicAt`. -/
theorem isAntiholomorphicAt_def (F : M → N) (x : M) :
    IsAntiholomorphicAt E M E' N F x =
      (MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') F x ∧
        ∀ v : TangentSpace 𝓘(ℝ, E) x,
          tangentSpaceCastModel 𝓘(ℝ, E') (F x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F x
              ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm
                (_root_.Complex.I • tangentSpaceCastModel 𝓘(ℝ, E) x v))) =
          -(_root_.Complex.I •
            tangentSpaceCastModel 𝓘(ℝ, E') (F x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F x v))) := by rfl

/-- A map `F : M → N` between complex manifolds is **anti-holomorphic** if it is anti-holomorphic
at every point of `M`. -/
def IsAntiholomorphic (F : M → N) : Prop :=
  ∀ x : M, IsAntiholomorphicAt E M E' N F x

/-- Definitional unfolding of `Complex.IsAntiholomorphic`. -/
theorem isAntiholomorphic_def (F : M → N) :
    IsAntiholomorphic E M E' N F = ∀ x : M, IsAntiholomorphicAt E M E' N F x := by rfl

variable {E M E' N}

/-- Characterization of `Complex.IsAntiholomorphicAt`. -/
@[simp, grind =]
theorem isAntiholomorphicAt_iff {F : M → N} {x : M} :
    IsAntiholomorphicAt E M E' N F x ↔
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') F x ∧
        ∀ v : TangentSpace 𝓘(ℝ, E) x,
          tangentSpaceCastModel 𝓘(ℝ, E') (F x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F x
              ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm
                (_root_.Complex.I • tangentSpaceCastModel 𝓘(ℝ, E) x v))) =
          -(_root_.Complex.I •
            tangentSpaceCastModel 𝓘(ℝ, E') (F x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F x v)) := by rfl

/-- Characterization of `Complex.IsAntiholomorphic`. -/
@[simp, grind =]
theorem isAntiholomorphic_iff {F : M → N} :
    IsAntiholomorphic E M E' N F ↔ ∀ x : M, IsAntiholomorphicAt E M E' N F x := by rfl

/-- On smooth complex manifolds, `IsAntiholomorphicAt` is equivalent to `(J_M, -J_N)`-
pseudoholomorphicity (`IsPseudoholomorphicAt (ofComplexManifold E M) (-ofComplexManifold E' N)`).
-/
theorem isAntiholomorphicAt_iff_isPseudoholomorphicAt [IsManifold 𝓘(ℂ, E) ∞ M]
    [IsManifold 𝓘(ℂ, E') ∞ N] {F : M → N} {x : M} :
    IsAntiholomorphicAt E M E' N F x ↔
      IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold E M)
        (-SmoothAlmostComplexStructure.ofComplexManifold E' N) F x := by
  rw [isAntiholomorphicAt_iff, isPseudoholomorphicAt_iff_mfderiv]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  have hL : ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm
      (_root_.Complex.I • tangentSpaceCastModel 𝓘(ℝ, E) x v)) =
      SmoothAlmostComplexStructure.ofComplexManifold E M x v :=
    (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x v).symm
  have hR : -(_root_.Complex.I •
      tangentSpaceCastModel 𝓘(ℝ, E') (F x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F x v)) =
      tangentSpaceCastModel 𝓘(ℝ, E') (F x)
        ((-SmoothAlmostComplexStructure.ofComplexManifold E' N) (F x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F x v)) := by
    rw [SmoothAlmostComplexStructure.neg_apply, map_neg]
    exact congrArg Neg.neg
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E') (M := N) (F x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F x v)).symm
  rw [hL, hR]
  exact (tangentSpaceCastModel 𝓘(ℝ, E') (F x)).injective.eq_iff

/-- Global equivalence between `IsAntiholomorphic` and
`IsPseudoholomorphic (ofComplexManifold E M) (-ofComplexManifold E' N)`. -/
theorem isAntiholomorphic_iff_isPseudoholomorphic [IsManifold 𝓘(ℂ, E) ∞ M]
    [IsManifold 𝓘(ℂ, E') ∞ N] {F : M → N} :
    IsAntiholomorphic E M E' N F ↔
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold E M)
        (-SmoothAlmostComplexStructure.ofComplexManifold E' N) F := by
  rw [isAntiholomorphic_iff, isPseudoholomorphic_iff]
  exact forall_congr' fun _ ↦ isAntiholomorphicAt_iff_isPseudoholomorphicAt

/-- Chart characterization of `IsAntiholomorphicAt` for open subsets of complex normed spaces. -/
theorem isAntiholomorphicAt_opens_iff {U : Opens E} {V : Opens E'} {F : U → V} {x : U}
    {g : E → E'} (hfg : ∀ᶠ y : E in 𝓝 (x : E), ∀ hy : y ∈ U, (F ⟨y, hy⟩ : E') = g y) :
    IsAntiholomorphicAt E U E' V F x ↔
      DifferentiableAt ℝ g (x : E) ∧
        ∀ v : E, fderiv ℝ g (x : E) (_root_.Complex.I • v) =
          -(_root_.Complex.I • fderiv ℝ g (x : E) v) := by
  have hev_sub : ((Subtype.val : V → E') ∘ F) =ᶠ[𝓝 x] g ∘ (Subtype.val : U → E) :=
    (continuous_subtypeVal.continuousAt (x := x) |>.eventually hfg).mono fun y hy ↦ hy y.property
  have hmd_iff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') F x ↔ DifferentiableAt ℝ g (x : E) := by
    rw [← Manifold.mdifferentiableAt_subtype_val_comp_iff,
      hev_sub.mdifferentiableAt_iff, Manifold.mdifferentiableAt_comp_subtype_val_iff,
      mdifferentiableAt_iff_differentiableAt]
  have hmfd : ∀ w : TangentSpace 𝓘(ℝ, E) x,
      tangentSpaceCastModel 𝓘(ℝ, E') (F x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') F x w) =
        fderiv ℝ g (x : E) (tangentSpaceCastModel 𝓘(ℝ, E) x w) := fun w ↦ by
    have h1 := (Manifold.mfderiv_subtype_val_comp_apply (I := 𝓘(ℝ, E')) (J := 𝓘(ℝ, E))
      (f := F) (x := x) w).symm
    have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ((Subtype.val : V → E') ∘ F) x w =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (g ∘ (Subtype.val : U → E)) x w :=
      DFunLike.congr_fun (hev_sub.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E'))) w
    have h3 := Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, E')) (J := 𝓘(ℝ, E))
      (f := g) (x := x) w
    have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g (x : E) w =
        fderiv ℝ g (x : E) (tangentSpaceCastModel 𝓘(ℝ, E) x w) := by
      rw [mfderiv_eq_fderiv]; rfl
    exact ((h1.trans h2).trans h3).trans h4
  refine ⟨fun ⟨hmd, hanti⟩ ↦ ⟨hmd_iff.mp hmd, fun v ↦ ?_⟩,
    fun ⟨hd, hanti⟩ ↦ ⟨hmd_iff.mpr hd, fun v ↦ ?_⟩⟩
  · have hv := hanti ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm v)
    rwa [ContinuousLinearEquiv.apply_symm_apply, hmfd, hmfd,
      ContinuousLinearEquiv.apply_symm_apply] at hv
  · rw [hmfd, hmfd, ContinuousLinearEquiv.apply_symm_apply]
    exact hanti (tangentSpaceCastModel 𝓘(ℝ, E) x v)

end AntiholomorphicMaps

section GaussierSeshadriDefs

universe u

/-- A complex manifold `M` is **Kobayashi hyperbolic** (`IsKobayashiHyperbolic E M`) if its
Kobayashi pseudodistance `kobayashiManifoldDist E M` separates distinct points. -/
def IsKobayashiHyperbolic (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] : Prop :=
  ∀ x y : M, kobayashiManifoldDist E M x y = 0 → x = y

/-- Definitional unfolding of `Complex.IsKobayashiHyperbolic`. -/
theorem isKobayashiHyperbolic_def (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] :
    IsKobayashiHyperbolic E M = (∀ x y : M, kobayashiManifoldDist E M x y = 0 → x = y) := by rfl

/-- Characterization of `Complex.IsKobayashiHyperbolic`. -/
@[simp, grind =]
theorem isKobayashiHyperbolic_iff {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] :
    IsKobayashiHyperbolic E M ↔ ∀ x y : M, kobayashiManifoldDist E M x y = 0 → x = y := by rfl

/-- **Biholomorphism invariance of Kobayashi hyperbolicity**: if
`Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N` and `M` is Kobayashi hyperbolic, then `N` is Kobayashi
hyperbolic. -/
theorem isKobayashiHyperbolic_of_diffeomorph {E E' M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace M]
    [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]
    (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) (hM : IsKobayashiHyperbolic E M) :
    IsKobayashiHyperbolic E' N := by
  rw [isKobayashiHyperbolic_iff] at hM ⊢
  intro x y hxy
  rw [← Φ.apply_symm_apply x, ← Φ.apply_symm_apply y]
  exact congrArg Φ
    (hM (Φ.symm x) (Φ.symm y) (by rwa [kobayashiManifoldDist_of_diffeomorph Φ.symm]))

/-- A complex manifold `M` is **biholomorphic to a nontrivial product of complex manifolds**
(`IsBiholomorphicToProduct E M`) if there exist positive-dimensional complex manifolds `M₁, M₂`
and a biholomorphism `M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)⟯ (M₁ × M₂)`. -/
def IsBiholomorphicToProduct (E M : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] : Prop :=
  ∃ (E₁ M₁ E₂ M₂ : Type u) (_ : NormedAddCommGroup E₁) (_ : NormedSpace ℂ E₁)
    (_ : FiniteDimensional ℂ E₁) (_ : TopologicalSpace M₁) (_ : ChartedSpace E₁ M₁)
    (_ : IsManifold 𝓘(ℂ, E₁) ∞ M₁) (_ : NormedAddCommGroup E₂) (_ : NormedSpace ℂ E₂)
    (_ : FiniteDimensional ℂ E₂) (_ : TopologicalSpace M₂) (_ : ChartedSpace E₂ M₂)
    (_ : IsManifold 𝓘(ℂ, E₂) ∞ M₂),
    0 < Module.finrank ℂ E₁ ∧ 0 < Module.finrank ℂ E₂ ∧
    Nonempty (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)⟯ (M₁ × M₂))

/-- Definitional unfolding of `Complex.IsBiholomorphicToProduct`. -/
theorem isBiholomorphicToProduct_def (E M : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] :
    IsBiholomorphicToProduct E M =
      (∃ (E₁ M₁ E₂ M₂ : Type u) (_ : NormedAddCommGroup E₁) (_ : NormedSpace ℂ E₁)
        (_ : FiniteDimensional ℂ E₁) (_ : TopologicalSpace M₁) (_ : ChartedSpace E₁ M₁)
        (_ : IsManifold 𝓘(ℂ, E₁) ∞ M₁) (_ : NormedAddCommGroup E₂) (_ : NormedSpace ℂ E₂)
        (_ : FiniteDimensional ℂ E₂) (_ : TopologicalSpace M₂) (_ : ChartedSpace E₂ M₂)
        (_ : IsManifold 𝓘(ℂ, E₂) ∞ M₂),
        0 < Module.finrank ℂ E₁ ∧ 0 < Module.finrank ℂ E₂ ∧
        Nonempty (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)⟯ (M₁ × M₂))) := by rfl

/-- Characterization of `Complex.IsBiholomorphicToProduct`. -/
theorem isBiholomorphicToProduct_iff {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] :
    IsBiholomorphicToProduct E M ↔
      ∃ (E₁ M₁ E₂ M₂ : Type u) (_ : NormedAddCommGroup E₁) (_ : NormedSpace ℂ E₁)
        (_ : FiniteDimensional ℂ E₁) (_ : TopologicalSpace M₁) (_ : ChartedSpace E₁ M₁)
        (_ : IsManifold 𝓘(ℂ, E₁) ∞ M₁) (_ : NormedAddCommGroup E₂) (_ : NormedSpace ℂ E₂)
        (_ : FiniteDimensional ℂ E₂) (_ : TopologicalSpace M₂) (_ : ChartedSpace E₂ M₂)
        (_ : IsManifold 𝓘(ℂ, E₂) ∞ M₂),
        0 < Module.finrank ℂ E₁ ∧ 0 < Module.finrank ℂ E₂ ∧
        Nonempty (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)⟯ (M₁ × M₂)) := by rfl

/-- Object-wise **Gaussier–Seshadri Conjecture** (`GaussierSeshadriConjectureFor E M E' M'`) for a
pair of complex manifolds `(M, M')`: if `M` and `M'` are connected Kobayashi-hyperbolic complex
manifolds that are not biholomorphic to nontrivial products of complex manifolds, then every
bijective Kobayashi distance isometry `f : M → M'` is holomorphic or anti-holomorphic. -/
def GaussierSeshadriConjectureFor (E M E' M' : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace M'] [ChartedSpace E' M'] : Prop :=
  ConnectedSpace M → ConnectedSpace M' →
    IsKobayashiHyperbolic E M → IsKobayashiHyperbolic E' M' →
    ¬ IsBiholomorphicToProduct E M → ¬ IsBiholomorphicToProduct E' M' →
    ∀ f : M → M', Function.Bijective f → IsKobayashiDistIsometry E M E' M' f →
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f ∨ IsAntiholomorphic E M E' M' f

/-- Definitional unfolding of `Complex.GaussierSeshadriConjectureFor`. -/
theorem gaussierSeshadriConjectureFor_def (E M E' M' : Type u) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [TopologicalSpace M'] [ChartedSpace E' M'] :
    GaussierSeshadriConjectureFor E M E' M' =
      (ConnectedSpace M → ConnectedSpace M' →
        IsKobayashiHyperbolic E M → IsKobayashiHyperbolic E' M' →
        ¬ IsBiholomorphicToProduct E M → ¬ IsBiholomorphicToProduct E' M' →
        ∀ f : M → M', Function.Bijective f → IsKobayashiDistIsometry E M E' M' f →
          MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f ∨ IsAntiholomorphic E M E' M' f) := by rfl

/-- Characterization of `Complex.GaussierSeshadriConjectureFor`. -/
@[simp, grind =]
theorem gaussierSeshadriConjectureFor_iff {E M E' M' : Type u} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [TopologicalSpace M'] [ChartedSpace E' M'] :
    GaussierSeshadriConjectureFor E M E' M' ↔
      (ConnectedSpace M → ConnectedSpace M' →
        IsKobayashiHyperbolic E M → IsKobayashiHyperbolic E' M' →
        ¬ IsBiholomorphicToProduct E M → ¬ IsBiholomorphicToProduct E' M' →
        ∀ f : M → M', Function.Bijective f → IsKobayashiDistIsometry E M E' M' f →
          MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f ∨ IsAntiholomorphic E M E' M' f) := by rfl

/-- Global equidimensional **Gaussier–Seshadri Conjecture** across finite-dimensional Hausdorff
complex manifolds in universe `u`. -/
def GaussierSeshadriConjecture : Prop :=
  ∀ (E M E' M' : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [TopologicalSpace M'] [T2Space M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M'],
    Module.finrank ℂ E = Module.finrank ℂ E' → GaussierSeshadriConjectureFor E M E' M'

/-- Definitional unfolding of `Complex.GaussierSeshadriConjecture`. -/
theorem gaussierSeshadriConjecture_def :
    GaussierSeshadriConjecture.{u} =
      (∀ (E M E' M' : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
        [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
        [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
        [TopologicalSpace M'] [T2Space M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M'],
        Module.finrank ℂ E = Module.finrank ℂ E' → GaussierSeshadriConjectureFor E M E' M') := by
  rfl

/-- Any complex manifold of complex dimension `≤ 1` cannot be biholomorphic to a nontrivial
product of positive-dimensional complex manifolds. -/
theorem not_isBiholomorphicToProduct_of_finrank_le_one {E M : Type u} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [Nonempty M] (hdim : Module.finrank ℂ E ≤ 1) :
    ¬ IsBiholomorphicToProduct E M := by
  intro hprod
  rw [isBiholomorphicToProduct_iff] at hprod
  rcases hprod with ⟨E₁, M₁, E₂, M₂, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, ⟨Φ⟩⟩
  obtain ⟨p⟩ := ‹Nonempty M›
  let e : TangentSpace 𝓘(ℂ, E) p ≃L[ℂ] TangentSpace (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) (Φ p) :=
    Φ.mfderivToContinuousLinearEquiv (by simp) p
  let eqv : E ≃ₗ[ℂ] E₁ × E₂ :=
    (tangentSpaceCastModel 𝓘(ℂ, E) p).symm.toLinearEquiv.trans
      (e.toLinearEquiv.trans
        (tangentSpaceCastModel (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) (Φ p)).toLinearEquiv)
  have hrank : Module.finrank ℂ E = Module.finrank ℂ E₁ + Module.finrank ℂ E₂ := by
    rw [eqv.finrank_eq, Module.finrank_prod]
  omega

end GaussierSeshadriDefs

end Complex
