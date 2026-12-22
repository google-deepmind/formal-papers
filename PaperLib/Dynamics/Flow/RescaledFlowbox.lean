module

public import PaperLib.Dynamics.Flow.CompactManifoldFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Uniform Rescaled Flowbox Theorem on Compact Riemannian Manifolds

Let `(M, g)` be a compact boundaryless smooth Riemannian manifold and `X` a `C¹` vector field on
`M` generating the complete global flow `ϕ : Flow ℝ M`. At each regular point `x ∈ M` with
`X x ≠ 0`, combining the Riemannian exponential map on the orthogonal hyperplane
`normalSubspace X x := {v : T_x M | inner ℝ v (X x) = 0}` with the flow `ϕ` produces the rescaled
flowbox map
`rescaledFlowboxMap I X hX x (v + t • X x) = ϕ t (exp_x v)`
on the rescaled domain
`rescaledFlowboxDomain X x r := {v + t • X x | v ⊥ X x, ‖v‖ ≤ r * ‖X x‖, |t| ≤ r}`.

## Main Definitions

* `Dynamics.normalSubspace`: the hyperplane `X(x)⊥ ⊆ T_x M` orthogonal to `X x`.
* `Dynamics.rescaledFlowboxDomain`: the rescaled tangent cylinder of transverse radius `r * ‖X x‖`
  and flow-time radius `r`.
* `Dynamics.rescaledFlowboxMap`: the map `p ↦ ϕ (inner ℝ p (X x) / ‖X x‖²) (exp_x (π_x p))` from
  `T_x M` to `M`.

## Main Results

* `Dynamics.exists_uniform_rescaledFlowbox`: there exists a uniform radius `r₀ > 0` such that at
  every regular point `x` with `X x ≠ 0`, `rescaledFlowboxMap I X hX x` is `C¹` on an open
  neighborhood of `rescaledFlowboxDomain X x r₀`, injective and a topological embedding on
  `rescaledFlowboxDomain X x r₀`, satisfies uniform derivative bounds `[1/3, 3]` and bi-Lipschitz
  distance bounds `[1/4, 4]`, and covers `Metric.ball x ((r₀ / 4) * ‖X x‖)`.

## References

* X. Wen and L. Wen, *A rescaled expansiveness for flows*, Trans. Amer. Math. Soc. **371** (2019),
  3179–3207, Proposition 2.2.
* Meijie Zhao, Xiao Wen, *Topological and Metric Pressure for Singular Flows*, arXiv:2510.27216
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff Manifold NNReal

namespace Dynamics

/-! ### Normal Subspaces and Rescaled Flowbox Domains -/

section Domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The normal subspace `X(x)⊥ ⊆ T_x M` orthogonal to a vector field `X` at `x : M`. -/
def normalSubspace (X : (x : M) → TangentSpace I x) (x : M) : Set (TangentSpace I x) :=
  {v | inner ℝ v (X x) = 0}

@[simp]
theorem mem_normalSubspace_iff (X : (x : M) → TangentSpace I x) (x : M)
    {v : TangentSpace I x} :
    v ∈ normalSubspace X x ↔ inner ℝ v (X x) = 0 :=
  Iff.rfl

/-- `0` always lies in the normal subspace `normalSubspace X x`. -/
theorem zero_mem_normalSubspace (X : (x : M) → TangentSpace I x) (x : M) :
    (0 : TangentSpace I x) ∈ normalSubspace X x :=
  inner_zero_left (X x)

/-- The rescaled flowbox domain at `x : M` of radius `r`:
`{v + t • X x | v ∈ normalSubspace X x, ‖v‖ ≤ r * ‖X x‖, |t| ≤ r}`. -/
def rescaledFlowboxDomain (X : (x : M) → TangentSpace I x) (x : M) (r : ℝ) :
    Set (TangentSpace I x) :=
  {p | ∃ v ∈ normalSubspace X x, ∃ t : ℝ, ‖v‖ ≤ r * ‖X x‖ ∧ |t| ≤ r ∧ p = v + t • X x}

theorem mem_rescaledFlowboxDomain_iff (X : (x : M) → TangentSpace I x) (x : M) (r : ℝ)
    {p : TangentSpace I x} :
    p ∈ rescaledFlowboxDomain X x r ↔
      ∃ v ∈ normalSubspace X x, ∃ t : ℝ, ‖v‖ ≤ r * ‖X x‖ ∧ |t| ≤ r ∧ p = v + t • X x :=
  Iff.rfl

/-- The origin lies in `rescaledFlowboxDomain X x r` whenever `0 ≤ r`. -/
theorem zero_mem_rescaledFlowboxDomain (X : (x : M) → TangentSpace I x) (x : M)
    {r : ℝ} (hr : 0 ≤ r) :
    (0 : TangentSpace I x) ∈ rescaledFlowboxDomain X x r :=
  ⟨0, zero_mem_normalSubspace X x, 0, by simp [mul_nonneg hr (norm_nonneg _)], by simpa using hr,
    by simp⟩

/-- The rescaled flowbox domain `rescaledFlowboxDomain X x r` is convex whenever `0 ≤ r`. -/
theorem convex_rescaledFlowboxDomain (X : (x : M) → TangentSpace I x) (x : M)
    {r : ℝ} (_hr : 0 ≤ r) :
    Convex ℝ (rescaledFlowboxDomain X x r) := by
  rintro _ ⟨v₁, hv₁, t₁, hnv₁, ht₁, rfl⟩ _ ⟨v₂, hv₂, t₂, hnv₂, ht₂, rfl⟩ a b ha hb hab
  refine ⟨a • v₁ + b • v₂, ?_, a * t₁ + b * t₂, ?_, ?_, ?_⟩
  · rw [mem_normalSubspace_iff, inner_add_left, inner_smul_left, inner_smul_left]
    rw [mem_normalSubspace_iff] at hv₁ hv₂
    simp [hv₁, hv₂]
  · calc ‖a • v₁ + b • v₂‖ ≤ ‖a • v₁‖ + ‖b • v₂‖ := norm_add_le _ _
      _ = a * ‖v₁‖ + b * ‖v₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (r * ‖X x‖) + b * (r * ‖X x‖) := by gcongr
      _ = (a + b) * (r * ‖X x‖) := by ring
      _ = r * ‖X x‖ := by rw [hab, one_mul]
  · calc |a * t₁ + b * t₂| ≤ |a * t₁| + |b * t₂| := abs_add_le _ _
      _ = a * |t₁| + b * |t₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * r + b * r := by gcongr
      _ = (a + b) * r := by ring
      _ = r := by rw [hab, one_mul]
  · rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
    abel

/-- Every point of `rescaledFlowboxDomain X x r` has norm at most `2 * r * ‖X x‖`. -/
theorem norm_le_of_mem_rescaledFlowboxDomain {X : (x : M) → TangentSpace I x} {x : M} {r : ℝ}
    {p : TangentSpace I x} (hp : p ∈ rescaledFlowboxDomain X x r) :
    ‖p‖ ≤ 2 * r * ‖X x‖ := by
  obtain ⟨v, _, t, hnv, ht, rfl⟩ := hp
  calc ‖v + t • X x‖ ≤ ‖v‖ + ‖t • X x‖ := norm_add_le _ _
    _ = ‖v‖ + |t| * ‖X x‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ r * ‖X x‖ + r * ‖X x‖ := by gcongr
    _ = 2 * r * ‖X x‖ := by ring

/-- At a regular point `X x ≠ 0`, the closed tangent ball `closedBall 0 (r * ‖X x‖)` is contained
in `rescaledFlowboxDomain X x r`. -/
theorem closedBall_subset_rescaledFlowboxDomain {X : (x : M) → TangentSpace I x} {x : M}
    (hx : X x ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall (0 : TangentSpace I x) (r * ‖X x‖) ⊆ rescaledFlowboxDomain X x r := by
  intro p hp
  rw [mem_closedBall_zero_iff] at hp
  have hXpos : 0 < ‖X x‖ := norm_pos_iff.mpr hx
  let t : ℝ := inner ℝ p (X x) / ‖X x‖ ^ 2
  let v : TangentSpace I x := p - t • X x
  have hv_orth : inner ℝ v (X x) = 0 := by
    dsimp only [v, t]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    field_simp [hXpos.ne']
    ring
  have hp_eq : p = v + t • X x := (sub_add_cancel p (t • X x)).symm
  have hpyth : ‖p‖ ^ 2 = ‖v‖ ^ 2 + ‖t • X x‖ ^ 2 := by
    conv_lhs => rw [hp_eq]
    rw [norm_add_sq_real, inner_smul_right, hv_orth]
    ring
  have hnv : ‖v‖ ≤ r * ‖X x‖ := by
    have hsq : ‖v‖ ^ 2 ≤ (r * ‖X x‖) ^ 2 := by
      have : ‖v‖ ^ 2 ≤ ‖p‖ ^ 2 := by linarith [sq_nonneg ‖t • X x‖]
      exact this.trans (pow_le_pow_left₀ (norm_nonneg p) hp 2)
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (mul_nonneg hr hXpos.le)] at hrt
  have ht : |t| ≤ r := by
    have hsq : (|t| * ‖X x‖) ^ 2 ≤ (r * ‖X x‖) ^ 2 := by
      have h1 : ‖t • X x‖ ^ 2 ≤ ‖p‖ ^ 2 := by linarith [sq_nonneg ‖v‖]
      rw [norm_smul, Real.norm_eq_abs] at h1
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg p) hp 2)
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (mul_nonneg (abs_nonneg t) hXpos.le),
      Real.sqrt_sq (mul_nonneg hr hXpos.le)] at hrt
    exact le_of_mul_le_mul_right hrt hXpos
  exact ⟨v, hv_orth, t, hnv, ht, hp_eq⟩

end Domain

/-! ### Rescaled Flowbox Map -/

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **rescaled flowbox map** at `x : M` for a `C¹` vector field `X`:
`p ↦ ϕ (inner ℝ p (X x) / ‖X x‖²) (exp_x (p - (inner ℝ p (X x) / ‖X x‖²) • X x))`. -/
noncomputable def rescaledFlowboxMap
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (x : M) (p : TangentSpace I x) : M :=
  TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX)
    (inner ℝ p (X x) / ‖X x‖ ^ 2)
    (TauCeti.Manifold.riemannianExp I M x (p - (inner ℝ p (X x) / ‖X x‖ ^ 2) • X x))

theorem rescaledFlowboxMap_def (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (x : M) (p : TangentSpace I x) :
    rescaledFlowboxMap I X hX x p =
      TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX)
        (inner ℝ p (X x) / ‖X x‖ ^ 2)
        (TauCeti.Manifold.riemannianExp I M x (p - (inner ℝ p (X x) / ‖X x‖ ^ 2) • X x)) := by
  unfold rescaledFlowboxMap
  rfl

@[simp]
theorem rescaledFlowboxMap_zero (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (x : M) :
    rescaledFlowboxMap I X hX x 0 = x := by
  simp [rescaledFlowboxMap_def, TauCeti.Manifold.riemannianExp_zero]

@[simp]
theorem rescaledFlowboxMap_add_smul {X : (x : M) → TangentSpace I x}
    {hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))}
    {x : M} {v : TangentSpace I x} {t : ℝ} (hx : X x ≠ 0) (hv : v ∈ normalSubspace X x) :
    rescaledFlowboxMap I X hX x (v + t • X x) =
      TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX) t
        (TauCeti.Manifold.riemannianExp I M x v) := by
  have hXpos : 0 < ‖X x‖ := norm_pos_iff.mpr hx
  have hτ : inner ℝ (v + t • X x) (X x) / ‖X x‖ ^ 2 = t := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, (mem_normalSubspace_iff X x).mp hv,
      zero_add, real_inner_self_eq_norm_sq]
    field_simp [hXpos.ne']
  rw [rescaledFlowboxMap_def, hτ, add_sub_cancel_right]

end Map

/-! ### Uniform Rescaled Flowbox Theorem -/

section UniformFlowbox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Every `C¹` map on an open set `U` between normed spaces is Lipschitz on every compact convex
subset `K ⊆ U`. -/
private lemma exists_lipschitz_on_of_contDiffOn {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {f : F₁ → F₂} {U K : Set F₁} (hU : IsOpen U) (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    ∃ C ≥ 0, ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  have hcont : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKU)
  refine ⟨max C₀ 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  have hdiff : ∀ z ∈ K, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.contDiffAt (hU.mem_nhds (hKU hz))).differentiableAt one_ne_zero
  exact hKconv.norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ hdiff z hz)
    (fun z hz ↦ (hC₀ z hz).trans (le_max_left _ _)) hy hx

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Displacement bound along a `C¹` flow orbit from an exponential speed bound. -/
private lemma dist_globalFlow_le_of_speed_bound
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {L : ℝ} (hL : 0 < L)
    (hspeed : ∀ t : ℝ, ∀ y : M,
      ‖X (TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX) t y)‖ ≤
        Real.exp (L * |t|) * ‖X y‖)
    (y : M) (t : ℝ) :
    dist y (TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX) t y) ≤
      |t| * Real.exp (L * |t|) * ‖X y‖ := by
  set hcomp := TauCeti.isCompleteVectorField_of_compactSpace hX
  set ϕ := TauCeti.globalFlow X hX hcomp
  let γ : ℝ → M := fun s ↦ ϕ s y
  have hγ_c1 : ∀ s ∈ segment ℝ (0 : ℝ) t, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ s := fun s _ ↦
    ((TauCeti.contMDiff_globalFlow_uncurry hcomp le_rfl hX).comp
      (contMDiff_id.prodMk contMDiff_const)).contMDiffAt
  have hγ_bound : ∀ s ∈ segment ℝ (0 : ℝ) t,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ s (t - (0 : ℝ))‖ ≤ |t| * Real.exp (L * |t|) * ‖X y‖ := by
    intro s hs
    have hder := (TauCeti.isMIntegralCurve_globalFlow hX hcomp y s).mfderiv
    have hsmul : mfderiv 𝓘(ℝ, ℝ) I γ s (t - (0 : ℝ)) = t • X (ϕ s y) := by
      dsimp only [γ]
      rw [hder]
      change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X (ϕ s y))) (t - 0) = t • X (ϕ s y)
      simp
    rw [hsmul, norm_smul, Real.norm_eq_abs]
    have hs_abs : |s| ≤ |t| := by
      rw [segment_eq_image] at hs
      obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hs
      dsimp only
      have hsimp : (1 - θ) • (0 : ℝ) + θ • t = θ * t := by simp
      rw [hsimp, abs_mul, abs_of_nonneg hθ0]
      exact mul_le_of_le_one_left (abs_nonneg t) hθ1
    calc |t| * ‖X (ϕ s y)‖ ≤ |t| * (Real.exp (L * |s|) * ‖X y‖) := by
          gcongr
          exact hspeed s y
      _ ≤ |t| * (Real.exp (L * |t|) * ‖X y‖) := by gcongr
      _ = |t| * Real.exp (L * |t|) * ‖X y‖ := by ring
  have hed := TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le (I := I)
    hγ_c1 hγ_bound
  have h0 : γ 0 = y := Flow.map_zero_apply ϕ y
  rw [h0] at hed
  rw [dist_edist]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hed

omit [IsRiemannianManifold I M] in
/-- Local normal chart and `C¹` flow-out map
`Θ (t, z, ξ) = log_{p₀} (ϕ_t (exp_{exp_{p₀} z} (d exp_{p₀} ξ)))` around a base point `p₀ : M`,
together with uniform `C¹` perturbation bounds on `closedBall 0 (R / 8)`. -/
private lemma exists_local_flowout_chart
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (p₀ : M) :
    ∃ R > 0, TauCeti.Manifold.IsNormalDomain I M p₀ (Metric.ball 0 R) ∧
      (∀ v ∈ Metric.ball (0 : TangentSpace I p₀) R, ∀ w : TangentSpace I p₀,
        (11 / 10 : ℝ)⁻¹ * ‖w‖ ≤
          ‖mfderiv 𝓘(ℝ, TangentSpace I p₀) I (TauCeti.Manifold.riemannianExp I M p₀) v w‖ ∧
        ‖mfderiv 𝓘(ℝ, TangentSpace I p₀) I (TauCeti.Manifold.riemannianExp I M p₀) v w‖ ≤
          (11 / 10 : ℝ) * ‖w‖) ∧
      (∀ q ∈ TauCeti.Manifold.riemannianExp I M p₀ '' Metric.ball (0 : TangentSpace I p₀) R,
        ∀ w : TangentSpace I q,
        (11 / 10 : ℝ)⁻¹ * ‖w‖ ≤
          ‖mfderiv I 𝓘(ℝ, TangentSpace I p₀)
            (TauCeti.Manifold.riemannianLog I M p₀ (Metric.ball 0 R)) q w‖ ∧
        ‖mfderiv I 𝓘(ℝ, TangentSpace I p₀)
            (TauCeti.Manifold.riemannianLog I M p₀ (Metric.ball 0 R)) q w‖ ≤
          (11 / 10 : ℝ) * ‖w‖) ∧
      (∃ K_V ≥ 0, ∀ z₁ ∈ Metric.closedBall (0 : TangentSpace I p₀) (R / 2),
        ∀ z₂ ∈ Metric.closedBall (0 : TangentSpace I p₀) (R / 2),
        ‖mvfderiv I (TauCeti.Manifold.riemannianLog I M p₀ (Metric.ball 0 R))
            (TauCeti.Manifold.riemannianExp I M p₀ z₁)
            (X (TauCeti.Manifold.riemannianExp I M p₀ z₁)) -
          mvfderiv I (TauCeti.Manifold.riemannianLog I M p₀ (Metric.ball 0 R))
            (TauCeti.Manifold.riemannianExp I M p₀ z₂)
            (X (TauCeti.Manifold.riemannianExp I M p₀ z₂))‖ ≤ K_V * ‖z₁ - z₂‖) ∧
      (∃ W : Set (ℝ × (TangentSpace I p₀ × TangentSpace I p₀)),
        ∃ Θ : ℝ × (TangentSpace I p₀ × TangentSpace I p₀) → TangentSpace I p₀,
        IsOpen W ∧ ContDiffOn ℝ 1 Θ W ∧
        (∀ t : ℝ, ∀ z ∈ Metric.ball (0 : TangentSpace I p₀) R, ∀ ξ : TangentSpace I p₀,
          Θ (t, (z, ξ)) =
            TauCeti.Manifold.riemannianLog I M p₀ (Metric.ball 0 R)
              (TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX) t
                (TauCeti.Manifold.riemannianExp I M (TauCeti.Manifold.riemannianExp I M p₀ z)
                  (mfderiv 𝓘(ℝ, TangentSpace I p₀) I
                    (TauCeti.Manifold.riemannianExp I M p₀) z ξ)))) ∧
        (∀ q ∈ W, q.2.1 ∈ Metric.ball (0 : TangentSpace I p₀) R →
          fderiv ℝ Θ q (1, (0, 0)) =
            mvfderiv I (TauCeti.Manifold.riemannianLog I M p₀ (Metric.ball 0 R))
              (TauCeti.Manifold.riemannianExp I M p₀ (Θ q))
              (X (TauCeti.Manifold.riemannianExp I M p₀ (Θ q)))) ∧
        (∃ ε > 0, ∀ y ∈ Metric.ball ((0 : ℝ), (0 : TangentSpace I p₀)) ε,
          ∀ z ∈ Metric.closedBall (0 : TangentSpace I p₀) (R / 8),
            (y.1, (z, y.2)) ∈ W ∧
            ‖(fderiv ℝ Θ (y.1, (z, y.2))).comp
              ((ContinuousLinearMap.inr ℝ ℝ (TangentSpace I p₀ × TangentSpace I p₀)).comp
                (ContinuousLinearMap.inr ℝ (TangentSpace I p₀) (TangentSpace I p₀))) -
              ContinuousLinearMap.id ℝ (TangentSpace I p₀)‖ < (1 / 16 : ℝ))) := by
  set hcomp := TauCeti.isCompleteVectorField_of_compactSpace hX
  set ϕ := TauCeti.globalFlow X hX hcomp
  obtain ⟨R, hR, hnorm, hexp_b, hlog_b⟩ :=
    TauCeti.Manifold.exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) (M := M) p₀
      (c := 11 / 10) (by norm_num)
  let B : Set (TangentSpace I p₀) := Metric.ball 0 R
  let expP := TauCeti.Manifold.riemannianExp I M p₀
  let logP := TauCeti.Manifold.riemannianLog I M p₀ B
  let V : TangentSpace I p₀ → TangentSpace I p₀ :=
    fun z ↦ mvfderiv I logP (expP z) (X (expP z))
  have hV_c1 : ContDiffOn ℝ 1 V B := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hlogV : ContMDiffOn I 𝓘(ℝ, TangentSpace I p₀) 1
        (fun q ↦ mvfderiv I logP q (X q)) (expP '' B) :=
      hnorm.contMDiffOn_riemannianLog.contMDiffOn_mvfderiv_apply hnorm.isOpen_image
        hX.contMDiffOn (by simp)
    exact hlogV.comp ((TauCeti.Manifold.contMDiffOn_riemannianExp p₀).mono hnorm.subset_expDomain
      |>.of_le (by simp)) (fun z hz ↦ mem_image_of_mem expP hz)
  obtain ⟨K_V, hKV_nonneg, hV_lip⟩ := exists_lipschitz_on_of_contDiffOn
    Metric.isOpen_ball (isCompact_closedBall 0 (R / 2)) (convex_closedBall 0 (R / 2))
    (Metric.closedBall_subset_ball (by linarith)) hV_c1
  let lift : TangentSpace I p₀ × TangentSpace I p₀ → TangentBundle I M :=
    fun p ↦ tangentMapWithin 𝓘(ℝ, TangentSpace I p₀) I expP B
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, TangentSpace I p₀)).symm p)
  have hlift_eq : ∀ z ∈ B, ∀ ξ : TangentSpace I p₀,
      lift (z, ξ) = ⟨expP z, mfderiv 𝓘(ℝ, TangentSpace I p₀) I expP z ξ⟩ := by
    intro z hz ξ
    dsimp only [lift, tangentMapWithin]
    have hsymm : (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, TangentSpace I p₀)).symm (z, ξ) =
        ⟨z, ξ⟩ := rfl
    rw [hsymm]
    congr 1
    exact DFunLike.congr_fun
      (mfderivWithin_eq_mfderiv (Metric.isOpen_ball.uniqueMDiffWithinAt hz)
        ((TauCeti.Manifold.contMDiffAt_riemannianExp (hnorm.subset_expDomain hz)).mdifferentiableAt
          (by simp))) ξ
  have hlift_c : ContMDiffOn 𝓘(ℝ, TangentSpace I p₀ × TangentSpace I p₀) I.tangent ∞
      lift (B ×ˢ univ) := by
    have htm : ContMDiffOn (𝓘(ℝ, TangentSpace I p₀)).tangent I.tangent ∞
        (tangentMapWithin 𝓘(ℝ, TangentSpace I p₀) I expP B)
        (Bundle.TotalSpace.proj ⁻¹' B) :=
      ((TauCeti.Manifold.contMDiffOn_riemannianExp p₀).mono
        hnorm.subset_expDomain).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
        Metric.isOpen_ball.uniqueMDiffOn
    have htb : ContMDiff 𝓘(ℝ, TangentSpace I p₀ × TangentSpace I p₀)
        (𝓘(ℝ, TangentSpace I p₀)).tangent ∞
        (fun p : TangentSpace I p₀ × TangentSpace I p₀ ↦
          (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, TangentSpace I p₀)).symm p) := by
      have hid : ContMDiff (𝓘(ℝ, TangentSpace I p₀).prod 𝓘(ℝ, TangentSpace I p₀))
          (𝓘(ℝ, TangentSpace I p₀)).tangent ∞
          (fun p : TangentSpace I p₀ × TangentSpace I p₀ ↦ p) :=
        contMDiff_fst.prodMk contMDiff_snd
      rw [chartedSpaceSelf_prod, ← modelWithCornersSelf_prod] at hid
      exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hid
    exact htm.comp htb.contMDiffOn fun p hp ↦ hp.1
  let E_open : Set (TangentSpace I p₀ × TangentSpace I p₀) :=
    (B ×ˢ univ) ∩ lift ⁻¹' {v : TangentBundle I M | v.snd ∈ TauCeti.Manifold.expDomain I M v.proj}
  have hE_open : IsOpen E_open :=
    hlift_c.continuousOn.isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ)
      TauCeti.Manifold.isOpen_setOfPred_mem_expDomain
  let Ψ : ℝ × (TangentSpace I p₀ × TangentSpace I p₀) → M :=
    fun q ↦ ϕ q.1 (TauCeti.Manifold.riemannianExp I M (lift q.2).proj (lift q.2).snd)
  have hΨ_c1 : ContMDiffOn 𝓘(ℝ, ℝ × (TangentSpace I p₀ × TangentSpace I p₀)) I 1
      Ψ (univ ×ˢ E_open) := by
    have hexp_lift : ContMDiffOn 𝓘(ℝ, TangentSpace I p₀ × TangentSpace I p₀) I ∞
        (fun p ↦ TauCeti.Manifold.riemannianExp I M (lift p).proj (lift p).snd) E_open :=
      TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle.comp
        (hlift_c.mono inter_subset_left) (fun p hp ↦ hp.2)
    have hpair : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, TangentSpace I p₀ × TangentSpace I p₀))
        (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × (TangentSpace I p₀ × TangentSpace I p₀) ↦
          (q.1, TauCeti.Manifold.riemannianExp I M (lift q.2).proj (lift q.2).snd))
        (univ ×ˢ E_open) :=
      contMDiffOn_fst.prodMk (hexp_lift.comp contMDiffOn_snd fun _ hq ↦ hq.2)
    have hcomp1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, TangentSpace I p₀ × TangentSpace I p₀)) I 1
        Ψ (univ ×ˢ E_open) :=
      (TauCeti.contMDiff_globalFlow_uncurry hcomp le_rfl hX).comp_contMDiffOn
        (hpair.of_le (by simp))
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  let W : Set (ℝ × (TangentSpace I p₀ × TangentSpace I p₀)) :=
    (univ ×ˢ E_open) ∩ Ψ ⁻¹' (expP '' B)
  have hW_open : IsOpen W :=
    hΨ_c1.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hE_open) hnorm.isOpen_image
  have hzero_mem_W : ∀ z ∈ B, ((0 : ℝ), (z, (0 : TangentSpace I p₀))) ∈ W := by
    intro z hz
    have hlift0 : lift (z, 0) = ⟨expP z, 0⟩ := by
      rw [hlift_eq z hz 0]
      congr 1
      exact map_zero (mfderiv 𝓘(ℝ, TangentSpace I p₀) I expP z)
    have hmemE : (z, (0 : TangentSpace I p₀)) ∈ E_open := by
      refine ⟨⟨hz, trivial⟩, ?_⟩
      change (lift (z, 0)).snd ∈ TauCeti.Manifold.expDomain I M (lift (z, 0)).proj
      rw [hlift0]
      exact TauCeti.Manifold.zero_mem_expDomain (expP z)
    refine ⟨⟨trivial, hmemE⟩, ?_⟩
    change ϕ 0 (TauCeti.Manifold.riemannianExp I M (lift (z, 0)).proj (lift (z, 0)).snd) ∈ expP '' B
    rw [hlift0, TauCeti.Manifold.riemannianExp_zero, Flow.map_zero_apply]
    exact mem_image_of_mem expP hz
  let Θ : ℝ × (TangentSpace I p₀ × TangentSpace I p₀) → TangentSpace I p₀ := fun q ↦ logP (Ψ q)
  have hΘ_c1 : ContDiffOn ℝ 1 Θ W := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (hnorm.contMDiffOn_riemannianLog.of_le (by simp)).comp
      (hΨ_c1.mono inter_subset_left) (fun q hq ↦ hq.2)
  have hΘ_eval : ∀ t : ℝ, ∀ z ∈ B, ∀ ξ : TangentSpace I p₀,
      Θ (t, (z, ξ)) = logP (ϕ t (TauCeti.Manifold.riemannianExp I M (expP z)
        (mfderiv 𝓘(ℝ, TangentSpace I p₀) I expP z ξ))) := by
    intro t z hz ξ
    dsimp only [Θ, Ψ]
    rw [hlift_eq z hz ξ]
  let ι₃ : TangentSpace I p₀ →L[ℝ] ℝ × (TangentSpace I p₀ × TangentSpace I p₀) :=
    (ContinuousLinearMap.inr ℝ ℝ (TangentSpace I p₀ × TangentSpace I p₀)).comp
      (ContinuousLinearMap.inr ℝ (TangentSpace I p₀) (TangentSpace I p₀))
  let Dξ : ℝ × (TangentSpace I p₀ × TangentSpace I p₀) →
      (TangentSpace I p₀ →L[ℝ] TangentSpace I p₀) :=
    fun q ↦ (fderiv ℝ Θ q).comp ι₃
  have hDξ_cont : ContinuousOn Dξ W := by
    have hfcont : ContinuousOn (fderiv ℝ Θ) W := hΘ_c1.continuousOn_fderiv_of_isOpen hW_open le_rfl
    exact ((ContinuousLinearMap.compL ℝ (TangentSpace I p₀)
      (ℝ × (TangentSpace I p₀ × TangentSpace I p₀))
      (TangentSpace I p₀)).flip ι₃).continuous.comp_continuousOn hfcont
  have hDξ_zero : ∀ z ∈ B, Dξ (0, (z, 0)) = ContinuousLinearMap.id ℝ (TangentSpace I p₀) := by
    intro z hz
    let γ : TangentSpace I p₀ → ℝ × (TangentSpace I p₀ × TangentSpace I p₀) :=
      fun ξ ↦ (0, (z, ξ))
    have hγ_fd : HasFDerivAt γ ι₃ 0 := by
      have h1 : HasFDerivAt (fun _ : TangentSpace I p₀ ↦ (0 : ℝ))
          (0 : TangentSpace I p₀ →L[ℝ] ℝ) 0 := hasFDerivAt_const _ _
      have h2 : HasFDerivAt (fun _ : TangentSpace I p₀ ↦ z)
          (0 : TangentSpace I p₀ →L[ℝ] TangentSpace I p₀) 0 := hasFDerivAt_const _ _
      have h3 : HasFDerivAt (fun ξ : TangentSpace I p₀ ↦ ξ)
          (ContinuousLinearMap.id ℝ (TangentSpace I p₀)) 0 := hasFDerivAt_id 0
      convert h1.prodMk (h2.prodMk h3) using 1
      ext ξ <;> simp [ι₃]
    have hΘ_fd : HasFDerivAt Θ (fderiv ℝ Θ (0, (z, 0))) (0, (z, 0)) :=
      ((hΘ_c1.contDiffAt (hW_open.mem_nhds (hzero_mem_W z hz))).differentiableAt
        one_ne_zero).hasFDerivAt
    have hcomp1 : HasFDerivAt (Θ ∘ γ) (Dξ (0, (z, 0))) 0 := hΘ_fd.comp 0 hγ_fd
    let Lz : TangentSpace I p₀ →L[ℝ] TangentSpace I (expP z) :=
      mfderiv 𝓘(ℝ, TangentSpace I p₀) I expP z
    have hcomp_eq : Θ ∘ γ = fun ξ ↦ logP (TauCeti.Manifold.riemannianExp I M (expP z) (Lz ξ)) := by
      funext ξ
      dsimp only [Function.comp_apply, Θ, Ψ, γ]
      rw [hlift_eq z hz ξ, Flow.map_zero_apply]
      rfl
    have hL_mfd : HasMFDerivAt 𝓘(ℝ, TangentSpace I p₀) 𝓘(ℝ, TangentSpace I (expP z)) Lz 0 Lz :=
      hasMFDerivAt_iff_hasFDerivAt.mpr Lz.hasFDerivAt
    have hexp_mfd : HasMFDerivAt 𝓘(ℝ, TangentSpace I (expP z)) I
        (TauCeti.Manifold.riemannianExp I M (expP z)) (Lz 0)
        (ContinuousLinearMap.id ℝ (TangentSpace I (expP z))) := by
      rw [map_zero]
      exact TauCeti.Manifold.hasMFDerivAt_riemannianExp_zero (expP z)
    have hlog_mfd : HasMFDerivAt I 𝓘(ℝ, TangentSpace I p₀) logP
        (TauCeti.Manifold.riemannianExp I M (expP z) (Lz 0))
        (mfderiv I 𝓘(ℝ, TangentSpace I p₀) logP (expP z)) := by
      rw [map_zero, TauCeti.Manifold.riemannianExp_zero]
      exact (hnorm.mdifferentiableAt_riemannianLog (mem_image_of_mem expP hz)).hasMFDerivAt
    have hcomp2_mfd := hlog_mfd.comp 0 (hexp_mfd.comp 0 hL_mfd)
    have hcomp2_id : (mfderiv I 𝓘(ℝ, TangentSpace I p₀) logP (expP z)).comp
        ((ContinuousLinearMap.id ℝ (TangentSpace I (expP z))).comp Lz) =
        ContinuousLinearMap.id ℝ (TangentSpace I p₀) := by
      rw [ContinuousLinearMap.id_comp]
      exact hnorm.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hz
    have hcomp2 : HasFDerivAt (Θ ∘ γ) (ContinuousLinearMap.id ℝ (TangentSpace I p₀)) 0 := by
      rw [hcomp_eq]
      have hfd := hasMFDerivAt_iff_hasFDerivAt.mp hcomp2_mfd
      rwa [← hcomp2_id]
    exact hcomp1.unique hcomp2
  have hDt : ∀ q ∈ W, q.2.1 ∈ B → fderiv ℝ Θ q (1, (0, 0)) = V (Θ q) := by
    rintro ⟨t, z, ξ⟩ hq hzB
    let γ : ℝ → ℝ × (TangentSpace I p₀ × TangentSpace I p₀) := fun s ↦ (s, (z, ξ))
    have hγ_d : HasDerivAt γ (1, ((0 : TangentSpace I p₀), (0 : TangentSpace I p₀))) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t (z, ξ))
    have hΘ_fd : HasFDerivAt Θ (fderiv ℝ Θ (t, (z, ξ))) (t, (z, ξ)) :=
      ((hΘ_c1.contDiffAt (hW_open.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
    have hd1 : HasDerivAt (fun s ↦ Θ (s, (z, ξ))) (fderiv ℝ Θ (t, (z, ξ)) (1, (0, 0))) t := by
      simpa only [Function.comp_def] using hΘ_fd.comp_hasDerivAt t hγ_d
    have hyB : Ψ (t, (z, ξ)) ∈ expP '' B := hq.2
    have hlogd : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p₀) logP (Ψ (t, (z, ξ))) :=
      hnorm.mdifferentiableAt_riemannianLog hyB
    have hd2 := TauCeti.Manifold.hasDerivAt_comp_curve hlogd
      (TauCeti.isMIntegralCurve_globalFlow hX hcomp
        (TauCeti.Manifold.riemannianExp I M (lift (z, ξ)).proj (lift (z, ξ)).snd) t)
    have huniq := hd1.unique hd2
    have hexp_eq : expP (logP (Ψ (t, (z, ξ)))) = Ψ (t, (z, ξ)) :=
      TauCeti.Manifold.riemannianExp_riemannianLog hyB
    rw [huniq]
    dsimp only [V, Θ]
    rw [hexp_eq]
  let K₈ : Set (TangentSpace I p₀) := Metric.closedBall 0 (R / 8)
  have hK₈_sub : K₈ ⊆ B := Metric.closedBall_subset_ball (by linarith)
  have hev_eps : ∀ᶠ p : ℝ × TangentSpace I p₀ in 𝓝 (0, 0), ∀ z ∈ K₈,
      (p.1, (z, p.2)) ∈ W ∧ ‖Dξ (p.1, (z, p.2)) - ContinuousLinearMap.id ℝ (TangentSpace I p₀)‖ <
        (1 / 16 : ℝ) := by
    have hK₈_comp : IsCompact K₈ := isCompact_closedBall 0 (R / 8)
    apply hK₈_comp.eventually_forall_of_forall_eventually
    intro z hz
    have hzW : ((0 : ℝ), (z, (0 : TangentSpace I p₀))) ∈ W := hzero_mem_W z (hK₈_sub hz)
    let G : Set (ℝ × (TangentSpace I p₀ × TangentSpace I p₀)) :=
      W ∩ {q | ‖Dξ q - ContinuousLinearMap.id ℝ (TangentSpace I p₀)‖ < (1 / 16 : ℝ)}
    have hG_open : IsOpen G := by
      have hcont_norm : ContinuousOn
          (fun q ↦ ‖Dξ q - ContinuousLinearMap.id ℝ (TangentSpace I p₀)‖) W :=
        (hDξ_cont.sub continuousOn_const).norm
      exact hcont_norm.isOpen_inter_preimage hW_open isOpen_Iio
    have hzG : ((0 : ℝ), (z, (0 : TangentSpace I p₀))) ∈ G := by
      refine ⟨hzW, ?_⟩
      change ‖Dξ (0, (z, 0)) - ContinuousLinearMap.id ℝ (TangentSpace I p₀)‖ < 1 / 16
      rw [hDξ_zero z (hK₈_sub hz), sub_self, norm_zero]
      norm_num
    have hswap : Continuous (fun a : (ℝ × TangentSpace I p₀) × TangentSpace I p₀ ↦
        (a.1.1, (a.2, a.1.2))) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    exact hswap.continuousAt.preimage_mem_nhds (hG_open.mem_nhds hzG)
  obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff_ball.mp hev_eps
  exact ⟨R, hR, hnorm, hexp_b, hlog_b, ⟨K_V, hKV_nonneg, hV_lip⟩,
    ⟨W, Θ, hW_open, hΘ_c1, hΘ_eval, hDt, ⟨ε, hεpos, hε⟩⟩⟩

/-- Local chart version of the uniform rescaled flowbox theorem on an open neighborhood of `p₀`. -/
private lemma exists_local_uniform_rescaledFlowbox
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {L c_rat M_X ρ_unif : ℝ} (hL : 0 < L) (hc_rat : 0 < c_rat) (hMX_nonneg : 0 ≤ M_X)
    (hρ_unif : 0 < ρ_unif)
    (hspeed : ∀ t : ℝ, ∀ y : M,
      ‖X (TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX) t y)‖ ≤
        Real.exp (L * |t|) * ‖X y‖)
    (hratio : ∀ x y : M, X x ≠ 0 → dist x y < c_rat * ‖X x‖ → ‖X y‖ ≤ 2 * ‖X x‖)
    (hMX : ∀ y : M, ‖X y‖ ≤ M_X)
    (hnormal_unif : ∀ y : M, TauCeti.Manifold.IsNormalDomain I M y (Metric.ball 0 ρ_unif))
    (p₀ : M) :
    ∃ U₀ : Set M, IsOpen U₀ ∧ p₀ ∈ U₀ ∧ ∃ r_p > 0, ∀ r ∈ Ioc 0 r_p, ∀ x ∈ U₀, X x ≠ 0 →
      (∃ U : Set (TangentSpace I x), IsOpen U ∧ rescaledFlowboxDomain X x r ⊆ U ∧
        ContMDiffOn 𝓘(ℝ, TangentSpace I x) I 1 (rescaledFlowboxMap I X hX x) U) ∧
      Set.InjOn (rescaledFlowboxMap I X hX x) (rescaledFlowboxDomain X x r) ∧
      Topology.IsEmbedding
        ((rescaledFlowboxDomain X x r).domRestrict (rescaledFlowboxMap I X hX x)) ∧
      (∀ p ∈ rescaledFlowboxDomain X x r, ∀ w : TangentSpace I x,
        (1 / 3 : ℝ) * ‖w‖ ≤
          ‖mfderiv 𝓘(ℝ, TangentSpace I x) I (rescaledFlowboxMap I X hX x) p w‖ ∧
        ‖mfderiv 𝓘(ℝ, TangentSpace I x) I (rescaledFlowboxMap I X hX x) p w‖ ≤ 3 * ‖w‖) ∧
      (∀ p₁ ∈ rescaledFlowboxDomain X x r, ∀ p₂ ∈ rescaledFlowboxDomain X x r,
        (1 / 4 : ℝ) * ‖p₁ - p₂‖ ≤
          dist (rescaledFlowboxMap I X hX x p₁) (rescaledFlowboxMap I X hX x p₂) ∧
        dist (rescaledFlowboxMap I X hX x p₁) (rescaledFlowboxMap I X hX x p₂) ≤
          4 * ‖p₁ - p₂‖) ∧
      Metric.ball x ((r / 4) * ‖X x‖) ⊆
        rescaledFlowboxMap I X hX x '' rescaledFlowboxDomain X x r := by
  set hcomp := TauCeti.isCompleteVectorField_of_compactSpace hX
  set ϕ := TauCeti.globalFlow X hX hcomp
  obtain ⟨R, hR, hnorm, hexp_b, hlog_b, ⟨K_V, hKV_nonneg, hV_lip⟩,
      ⟨W, Θ, hW_open, hΘ_c1, hΘ_eval, hDt, ⟨ε, hεpos, hε⟩⟩⟩ :=
    exists_local_flowout_chart (I := I) (M := M) X hX p₀
  let B : Set (TangentSpace I p₀) := Metric.ball 0 R
  let expP := TauCeti.Manifold.riemannianExp I M p₀
  let logP := TauCeti.Manifold.riemannianLog I M p₀ B
  let V : TangentSpace I p₀ → TangentSpace I p₀ :=
    fun z ↦ mvfderiv I logP (expP z) (X (expP z))
  let ι₃ : TangentSpace I p₀ →L[ℝ] ℝ × (TangentSpace I p₀ × TangentSpace I p₀) :=
    (ContinuousLinearMap.inr ℝ ℝ (TangentSpace I p₀ × TangentSpace I p₀)).comp
      (ContinuousLinearMap.inr ℝ (TangentSpace I p₀) (TangentSpace I p₀))
  let Dξ : ℝ × (TangentSpace I p₀ × TangentSpace I p₀) →
      (TangentSpace I p₀ →L[ℝ] TangentSpace I p₀) :=
    fun q ↦ (fderiv ℝ Θ q).comp ι₃
  have hnorm_8 : TauCeti.Manifold.IsNormalDomain I M p₀ (Metric.ball 0 (R / 8)) :=
    hnorm.ball (Metric.ball_subset_ball (by linarith)) (by positivity)
  let C_disp : ℝ := 1 + 2 * Real.exp L
  have hC_disp_pos : 0 < C_disp := by positivity
  let r_p : ℝ := min (min (min 1 (c_rat / 2)) (ε / 2))
    (min (min (ρ_unif / (2 * (M_X + 1))) (5 * ε / (11 * (M_X + 1))))
      (min (R / (16 * C_disp * (M_X + 1)))
        (1 / (8 * (121 / 100) * (K_V + 1) * C_disp))))
  have hrp_pos : 0 < r_p := by
    dsimp only [r_p]
    have hMX1 : 0 < M_X + 1 := by linarith
    have hKV1 : 0 < K_V + 1 := by linarith
    positivity
  refine ⟨expP '' Metric.ball 0 (R / 8), hnorm_8.isOpen_image, hnorm_8.self_mem_image,
    r_p, hrp_pos, ?_⟩
  intro r hr x hxU hx_ne
  have hr_pos : 0 < r := hr.1
  have hr_le : r ≤ r_p := hr.2
  have hXpos : 0 < ‖X x‖ := norm_pos_iff.mpr hx_ne
  have hXle : ‖X x‖ < M_X + 1 := by linarith [hMX x]
  have hr_le_one : r ≤ 1 := hr_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hr_le_crat : r ≤ c_rat / 2 := hr_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hr_le_eps : r ≤ ε / 2 := hr_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_rho : r * ‖X x‖ < ρ_unif := by
    have h1 : r ≤ ρ_unif / (2 * (M_X + 1)) :=
      hr_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hMX1 : 0 < M_X + 1 := by linarith
    have h2 : r * (M_X + 1) ≤ ρ_unif / 2 := by
      calc r * (M_X + 1) ≤ (ρ_unif / (2 * (M_X + 1))) * (M_X + 1) := by gcongr
        _ = ρ_unif / 2 := by field_simp [hMX1.ne']
    have h3 : r * ‖X x‖ < r * (M_X + 1) := mul_lt_mul_of_pos_left hXle hr_pos
    linarith
  have hr_eps_v : (11 / 10 : ℝ) * (r * ‖X x‖) < ε := by
    have h1 : r ≤ 5 * ε / (11 * (M_X + 1)) :=
      hr_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hMX1 : 0 < M_X + 1 := by linarith
    have h2 : (11 / 10 : ℝ) * (r * (M_X + 1)) ≤ ε / 2 := by
      calc (11 / 10 : ℝ) * (r * (M_X + 1))
          ≤ (11 / 10 : ℝ) * ((5 * ε / (11 * (M_X + 1))) * (M_X + 1)) := by gcongr
        _ = ε / 2 := by field_simp [hMX1.ne']; ring
    have h3 : (11 / 10 : ℝ) * (r * ‖X x‖) < (11 / 10 : ℝ) * (r * (M_X + 1)) := by gcongr
    linarith
  have hr_disp : C_disp * r * ‖X x‖ < R / 8 := by
    have h1 : r ≤ R / (16 * C_disp * (M_X + 1)) :=
      hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hMX1 : 0 < M_X + 1 := by linarith
    have h2 : C_disp * r * (M_X + 1) ≤ R / 16 := by
      calc C_disp * r * (M_X + 1)
          ≤ C_disp * (R / (16 * C_disp * (M_X + 1))) * (M_X + 1) := by gcongr
        _ = R / 16 := by field_simp [hC_disp_pos.ne', hMX1.ne']
    have h3 : C_disp * r * ‖X x‖ < C_disp * r * (M_X + 1) := by gcongr
    linarith
  have hr_KV : (121 / 100 : ℝ) * K_V * C_disp * r ≤ 1 / 8 := by
    have h1 : r ≤ 1 / (8 * (121 / 100) * (K_V + 1) * C_disp) :=
      hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hKV1 : 0 < K_V + 1 := by linarith
    calc (121 / 100 : ℝ) * K_V * C_disp * r
        ≤ (121 / 100 : ℝ) * (K_V + 1) * C_disp *
            (1 / (8 * (121 / 100) * (K_V + 1) * C_disp)) := by
          gcongr
          linarith
      _ = 1 / 8 := by field_simp [hKV1.ne', hC_disp_pos.ne']
  obtain ⟨z, hz8, rfl⟩ := hxU
  have hzK₈ : z ∈ Metric.closedBall (0 : TangentSpace I p₀) (R / 8) :=
    Metric.ball_subset_closedBall hz8
  have hzB : z ∈ B := Metric.ball_subset_ball (by linarith) hz8
  have hz4 : z ∈ Metric.ball (0 : TangentSpace I p₀) (R / 4) :=
    Metric.ball_subset_ball (by linarith) hz8
  have hlogx : logP (expP z) = z := hnorm.riemannianLog_riemannianExp hzB
  -- Orthogonal projections `τL` and `πL` as continuous linear maps on `T_x M`.
  let τL : TangentSpace I (expP z) →L[ℝ] ℝ := (‖X (expP z)‖ ^ 2)⁻¹ • innerSL ℝ (X (expP z))
  let πL : TangentSpace I (expP z) →L[ℝ] TangentSpace I (expP z) :=
    ContinuousLinearMap.id ℝ (TangentSpace I (expP z)) - τL.smulRight (X (expP z))
  have hτL_apply : ∀ q : TangentSpace I (expP z),
      τL q = inner ℝ q (X (expP z)) / ‖X (expP z)‖ ^ 2 := by
    intro q
    simp [τL, div_eq_inv_mul, real_inner_comm]
  have hπL_apply : ∀ q : TangentSpace I (expP z),
      πL q = q - (inner ℝ q (X (expP z)) / ‖X (expP z)‖ ^ 2) • X (expP z) := by
    intro q
    simp [πL, hτL_apply]
  have hτL_norm : ∀ w : TangentSpace I (expP z), |τL w| * ‖X (expP z)‖ ≤ ‖w‖ := by
    intro w
    rw [hτL_apply, abs_div, abs_of_pos (sq_pos_of_pos hXpos)]
    have hcs : |inner ℝ w (X (expP z))| ≤ ‖w‖ * ‖X (expP z)‖ :=
      abs_real_inner_le_norm w (X (expP z))
    calc |inner ℝ w (X (expP z))| / ‖X (expP z)‖ ^ 2 * ‖X (expP z)‖
        ≤ (‖w‖ * ‖X (expP z)‖) / ‖X (expP z)‖ ^ 2 * ‖X (expP z)‖ := by gcongr
      _ = ‖w‖ := by field_simp [hXpos.ne']
  have hπL_orth : ∀ w : TangentSpace I (expP z), inner ℝ (πL w) (X (expP z)) = 0 := by
    intro w
    rw [hπL_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    field_simp [hXpos.ne']
    ring
  have hπL_norm : ∀ w : TangentSpace I (expP z), ‖πL w‖ ≤ ‖w‖ := by
    intro w
    have hdecomp : w = πL w + (τL w) • X (expP z) := by
      rw [hπL_apply, hτL_apply, sub_add_cancel]
    have hpyth : ‖w‖ ^ 2 = ‖πL w‖ ^ 2 + ‖(τL w) • X (expP z)‖ ^ 2 := by
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, inner_smul_right, hπL_orth w]
      ring
    have hsq : ‖πL w‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith [sq_nonneg ‖(τL w) • X (expP z)‖]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt
  have hdom_πτ : ∀ q ∈ rescaledFlowboxDomain X (expP z) r,
      ‖πL q‖ ≤ r * ‖X (expP z)‖ ∧ |τL q| ≤ r ∧
      rescaledFlowboxMap I X hX (expP z) q =
        ϕ (τL q) (TauCeti.Manifold.riemannianExp I M (expP z) (πL q)) := by
    rintro q ⟨v, hv, t, hnv, ht, rfl⟩
    have hτq : τL (v + t • X (expP z)) = t := by
      rw [hτL_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        (mem_normalSubspace_iff X (expP z)).mp hv, zero_add, real_inner_self_eq_norm_sq]
      field_simp [hXpos.ne']
    have hπq : πL (v + t • X (expP z)) = v := by
      rw [hπL_apply, ← hτL_apply, hτq, add_sub_cancel_right]
    refine ⟨by rwa [hπq], by rwa [hτq], ?_⟩
    rw [hπq, hτq]
    exact rescaledFlowboxMap_add_smul hx_ne hv
  -- Part (1): Open neighborhood `U := πL ⁻¹' expDomain (expP z)` on which `F` is `C¹`.
  let F := rescaledFlowboxMap I X hX (expP z)
  let U : Set (TangentSpace I (expP z)) := πL ⁻¹' TauCeti.Manifold.expDomain I M (expP z)
  have hU_open : IsOpen U := (TauCeti.Manifold.isOpen_expDomain (expP z)).preimage πL.continuous
  have hdom_sub_U : rescaledFlowboxDomain X (expP z) r ⊆ U := by
    intro q hq
    exact (hnormal_unif (expP z)).subset_expDomain
      (mem_ball_zero_iff.mpr ((hdom_πτ q hq).1.trans_lt hr_rho))
  have hF_c1 : ContMDiffOn 𝓘(ℝ, TangentSpace I (expP z)) I 1 F U := by
    have hF_eq : F = fun q ↦ ϕ (τL q) (TauCeti.Manifold.riemannianExp I M (expP z) (πL q)) := by
      funext q
      dsimp only [F]
      rw [rescaledFlowboxMap_def, ← hπL_apply, ← hτL_apply]
    rw [hF_eq]
    have hτ_c : ContMDiff 𝓘(ℝ, TangentSpace I (expP z)) 𝓘(ℝ, ℝ) ∞ τL :=
      contMDiff_iff_contDiff.mpr τL.contDiff
    have hπ_c : ContMDiff 𝓘(ℝ, TangentSpace I (expP z)) 𝓘(ℝ, TangentSpace I (expP z)) ∞ πL :=
      contMDiff_iff_contDiff.mpr πL.contDiff
    have hexp_c : ContMDiffOn 𝓘(ℝ, TangentSpace I (expP z)) I ∞
        (fun q ↦ TauCeti.Manifold.riemannianExp I M (expP z) (πL q)) U :=
      (TauCeti.Manifold.contMDiffOn_riemannianExp (expP z)).comp hπ_c.contMDiffOn fun _ hq ↦ hq
    exact (TauCeti.contMDiff_globalFlow_uncurry hcomp le_rfl hX).comp_contMDiffOn
      ((hτ_c.contMDiffOn.prodMk hexp_c).of_le (by simp))
  -- Distance & normal-ball containment bounds for `F q`.
  have hF_dist : ∀ q ∈ rescaledFlowboxDomain X (expP z) r,
      dist (expP z) (F q) ≤ C_disp * r * ‖X (expP z)‖ := by
    intro q hq
    obtain ⟨hπ, hτ, hFq⟩ := hdom_πτ q hq
    dsimp only [F]
    rw [hFq]
    have hd1 : dist (expP z) (TauCeti.Manifold.riemannianExp I M (expP z) (πL q)) ≤
        r * ‖X (expP z)‖ :=
      (TauCeti.Manifold.dist_riemannianExp_le (expP z) (πL q)).trans hπ
    have hr_lt_crat : r < c_rat := by linarith
    have hspeed_v : ‖X (TauCeti.Manifold.riemannianExp I M (expP z) (πL q))‖ ≤
        2 * ‖X (expP z)‖ :=
      hratio (expP z) _ hx_ne (hd1.trans_lt (mul_lt_mul_of_pos_right hr_lt_crat hXpos))
    have hd2 : dist (TauCeti.Manifold.riemannianExp I M (expP z) (πL q))
        (ϕ (τL q) (TauCeti.Manifold.riemannianExp I M (expP z) (πL q))) ≤
        2 * Real.exp L * r * ‖X (expP z)‖ := by
      have h1 := dist_globalFlow_le_of_speed_bound X hX hL hspeed
        (TauCeti.Manifold.riemannianExp I M (expP z) (πL q)) (τL q)
      have hτ1 : |τL q| ≤ 1 := hτ.trans hr_le_one
      calc dist (TauCeti.Manifold.riemannianExp I M (expP z) (πL q))
            (ϕ (τL q) (TauCeti.Manifold.riemannianExp I M (expP z) (πL q)))
          ≤ |τL q| * Real.exp (L * |τL q|) *
              ‖X (TauCeti.Manifold.riemannianExp I M (expP z) (πL q))‖ := h1
        _ ≤ r * Real.exp (L * 1) * (2 * ‖X (expP z)‖) := by gcongr
        _ = 2 * Real.exp L * r * ‖X (expP z)‖ := by rw [mul_one]; ring
    calc dist (expP z) (ϕ (τL q) (TauCeti.Manifold.riemannianExp I M (expP z) (πL q)))
        ≤ dist (expP z) (TauCeti.Manifold.riemannianExp I M (expP z) (πL q)) +
          dist (TauCeti.Manifold.riemannianExp I M (expP z) (πL q))
            (ϕ (τL q) (TauCeti.Manifold.riemannianExp I M (expP z) (πL q))) := dist_triangle _ _ _
      _ ≤ r * ‖X (expP z)‖ + 2 * Real.exp L * r * ‖X (expP z)‖ := add_le_add hd1 hd2
      _ = C_disp * r * ‖X (expP z)‖ := by dsimp only [C_disp]; ring
  have hball4_mem : ∀ y : M, dist (expP z) y < R / 8 →
      y ∈ expP '' Metric.ball 0 (R / 4) ∧ logP y ∈ Metric.ball 0 (R / 4) ∧ expP (logP y) = y := by
    intro y hy
    have hd_p₀ : dist p₀ y < R / 4 := by
      have hdx : dist p₀ (expP z) < R / 8 := by
        rw [hnorm.dist_riemannianExp_eq_of_mem_ball Subset.rfl hzB]
        exact mem_ball_zero_iff.mp hz8
      calc dist p₀ y ≤ dist p₀ (expP z) + dist (expP z) y := dist_triangle _ _ _
        _ < R / 8 + R / 8 := add_lt_add hdx hy
        _ = R / 4 := by ring
    have hy4 : y ∈ expP '' Metric.ball 0 (R / 4) := by
      dsimp only [expP]
      rw [hnorm.image_riemannianExp_ball (Metric.ball_subset_ball (by linarith)), mem_eball',
        edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hd_p₀
    obtain ⟨w, hw4, rfl⟩ := hy4
    have hwB : w ∈ B := Metric.ball_subset_ball (by linarith) hw4
    have hlw : logP (expP w) = w := hnorm.riemannianLog_riemannianExp hwB
    exact ⟨mem_image_of_mem expP hw4, by rwa [hlw], by rw [hlw]⟩
  have hF_in_4 : ∀ q ∈ rescaledFlowboxDomain X (expP z) r,
      F q ∈ expP '' Metric.ball 0 (R / 4) ∧
      logP (F q) ∈ Metric.ball 0 (R / 4) ∧
      expP (logP (F q)) = F q := fun q hq ↦
    hball4_mem (F q) ((hF_dist q hq).trans_lt hr_disp)
  -- Linear chart identifications `Ax = d(logP)_x` and `AxInv = d(expP)_z`.
  let Ax : TangentSpace I (expP z) →L[ℝ] TangentSpace I p₀ :=
    mfderiv I 𝓘(ℝ, TangentSpace I p₀) logP (expP z)
  let AxInv : TangentSpace I p₀ →L[ℝ] TangentSpace I (expP z) :=
    mfderiv 𝓘(ℝ, TangentSpace I p₀) I expP z
  have hAx_inv_right : ∀ u : TangentSpace I (expP z), AxInv (Ax u) = u := fun u ↦
    DFunLike.congr_fun (hnorm.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hzB) u
  have hAx_inv_left : ∀ v : TangentSpace I p₀, Ax (AxInv v) = v := fun v ↦
    DFunLike.congr_fun (hnorm.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hzB) v
  have hAx_le : ∀ u : TangentSpace I (expP z), ‖Ax u‖ ≤ (11 / 10 : ℝ) * ‖u‖ := fun u ↦
    (hlog_b (expP z) (mem_image_of_mem expP hzB) u).2
  have hAx_ge : ∀ u : TangentSpace I (expP z), (11 / 10 : ℝ)⁻¹ * ‖u‖ ≤ ‖Ax u‖ := fun u ↦
    (hlog_b (expP z) (mem_image_of_mem expP hzB) u).1
  have hAxInv_le : ∀ v : TangentSpace I p₀, ‖AxInv v‖ ≤ (11 / 10 : ℝ) * ‖v‖ := fun v ↦
    (hexp_b z hzB v).2
  have hAxInv_ge : ∀ v : TangentSpace I p₀, (11 / 10 : ℝ)⁻¹ * ‖v‖ ≤ ‖AxInv v‖ := fun v ↦
    (hexp_b z hzB v).1
  -- Normalized chart map `h q := AxInv (logP (F q) - z)` and its derivative estimate.
  let h : TangentSpace I (expP z) → TangentSpace I (expP z) := fun q ↦ AxInv (logP (F q) - z)
  have hlogF_eq_Θ : ∀ q : TangentSpace I (expP z), logP (F q) = Θ (τL q, (z, Ax (πL q))) := by
    intro q
    rw [hΘ_eval (τL q) z hzB (Ax (πL q))]
    have hAx_π : mfderiv 𝓘(ℝ, TangentSpace I p₀) I (TauCeti.Manifold.riemannianExp I M p₀) z
        (Ax (πL q)) = πL q := hAx_inv_right (πL q)
    have h1 : inner ℝ q (X (expP z)) / ‖X (expP z)‖ ^ 2 = τL q := (hτL_apply q).symm
    have h2 : q - (inner ℝ q (X (expP z)) / ‖X (expP z)‖ ^ 2) • X (expP z) = πL q :=
      (hπL_apply q).symm
    dsimp only [F, logP, B]
    rw [rescaledFlowboxMap_def, h2, h1]
    change TauCeti.Manifold.riemannianLog I M p₀ (Metric.ball 0 R)
      (TauCeti.globalFlow X hX hcomp (τL q) (TauCeti.Manifold.riemannianExp I M (expP z) (πL q))) =
      TauCeti.Manifold.riemannianLog I M p₀ (Metric.ball 0 R)
      (TauCeti.globalFlow X hX hcomp (τL q) (TauCeti.Manifold.riemannianExp I M (expP z)
        (mfderiv 𝓘(ℝ, TangentSpace I p₀) I (TauCeti.Manifold.riemannianExp I M p₀) z (Ax (πL q)))))
    rw [hAx_π]
  have hΘ_mem_W : ∀ q ∈ rescaledFlowboxDomain X (expP z) r,
      (τL q, (z, Ax (πL q))) ∈ W ∧
      ‖Dξ (τL q, (z, Ax (πL q))) - ContinuousLinearMap.id ℝ (TangentSpace I p₀)‖ ≤ 1 / 16 := by
    intro q hq
    obtain ⟨hπ, hτ, _⟩ := hdom_πτ q hq
    have hdist_lt : dist (τL q, Ax (πL q)) ((0 : ℝ), (0 : TangentSpace I p₀)) < ε := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs, max_lt_iff]
      refine ⟨hτ.trans_lt (by linarith), ?_⟩
      exact ((hAx_le (πL q)).trans (by gcongr)).trans_lt hr_eps_v
    have hmem := hε (τL q, Ax (πL q)) (mem_ball.mpr hdist_lt) z hzK₈
    exact ⟨hmem.1, hmem.2.le⟩
  have hlogF_diff : ∀ q ∈ rescaledFlowboxDomain X (expP z) r,
      DifferentiableAt ℝ (fun q' ↦ logP (F q')) q := by
    intro q hq
    have haff : DifferentiableAt ℝ
        (fun q' : TangentSpace I (expP z) ↦ (τL q', (z, Ax (πL q')))) q :=
      τL.differentiableAt.prodMk ((differentiableAt_const z).prodMk (Ax.comp πL).differentiableAt)
    have hΘd : DifferentiableAt ℝ Θ (τL q, (z, Ax (πL q))) :=
      (hΘ_c1.contDiffAt (hW_open.mem_nhds (hΘ_mem_W q hq).1)).differentiableAt one_ne_zero
    have hfun : (fun q' ↦ logP (F q')) = Θ ∘ (fun q' ↦ (τL q', (z, Ax (πL q')))) :=
      funext hlogF_eq_Θ
    rw [hfun]
    exact hΘd.comp q haff
  have hh_diff : ∀ q ∈ rescaledFlowboxDomain X (expP z) r, DifferentiableAt ℝ h q := fun q hq ↦
    AxInv.differentiableAt.comp q ((hlogF_diff q hq).sub (differentiableAt_const z))
  have hh_deriv_bound : ∀ q ∈ rescaledFlowboxDomain X (expP z) r,
      ∀ w : TangentSpace I (expP z), ‖fderiv ℝ h q w - w‖ ≤ (1 / 4 : ℝ) * ‖w‖ := by
    intro q hq w
    let ψ_aff : TangentSpace I (expP z) → ℝ × (TangentSpace I p₀ × TangentSpace I p₀) :=
      fun q' ↦ (τL q', (z, Ax (πL q')))
    let L_aff : TangentSpace I (expP z) →L[ℝ] ℝ × (TangentSpace I p₀ × TangentSpace I p₀) :=
      τL.prod ((0 : TangentSpace I (expP z) →L[ℝ] TangentSpace I p₀).prod (Ax.comp πL))
    have hψ_fd : HasFDerivAt ψ_aff L_aff q :=
      τL.hasFDerivAt.prodMk ((hasFDerivAt_const z q).prodMk (Ax.comp πL).hasFDerivAt)
    have hΘ_fd : HasFDerivAt Θ (fderiv ℝ Θ (ψ_aff q)) (ψ_aff q) :=
      ((hΘ_c1.contDiffAt (hW_open.mem_nhds (hΘ_mem_W q hq).1)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hlogF_fd : HasFDerivAt (fun q' ↦ logP (F q'))
        ((fderiv ℝ Θ (ψ_aff q)).comp L_aff) q := by
      have hfun : (fun q' ↦ logP (F q')) = Θ ∘ ψ_aff := funext hlogF_eq_Θ
      rw [hfun]
      exact hΘ_fd.comp q hψ_fd
    have hh_fd : HasFDerivAt h (AxInv.comp ((fderiv ℝ Θ (ψ_aff q)).comp L_aff)) q :=
      AxInv.hasFDerivAt.comp q (hlogF_fd.sub_const z)
    have hsplit : L_aff w = (τL w) • ((1 : ℝ), ((0 : TangentSpace I p₀), (0 : TangentSpace I p₀))) +
        ι₃ (Ax (πL w)) := by
      ext <;> simp [L_aff, ι₃]
    have hfd_w : fderiv ℝ h q w =
        (τL w) • AxInv (V (logP (F q))) + AxInv (Dξ (ψ_aff q) (Ax (πL w))) := by
      rw [hh_fd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, hsplit, map_add, map_smul]
      rw [hDt (ψ_aff q) (hΘ_mem_W q hq).1 hzB, ← hlogF_eq_Θ q]
      rfl
    have hVX : AxInv (V z) = X (expP z) := by
      dsimp only [V]
      exact hAx_inv_right (X (expP z))
    have hw_decomp : w = (τL w) • AxInv (V z) + AxInv (Ax (πL w)) := by
      rw [hVX, hAx_inv_right, hπL_apply, hτL_apply]
      abel
    have hdiff_eq : fderiv ℝ h q w - w =
        (τL w) • AxInv (V (logP (F q)) - V z) +
          AxInv ((Dξ (ψ_aff q) - ContinuousLinearMap.id ℝ (TangentSpace I p₀)) (Ax (πL w))) := by
      rw [hfd_w]
      conv_lhs => rhs; rw [hw_decomp]
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, map_sub, smul_sub]
      abel
    rw [hdiff_eq]
    have hterm1 : ‖(τL w) • AxInv (V (logP (F q)) - V z)‖ ≤ (1 / 8 : ℝ) * ‖w‖ := by
      have hlogF4 : logP (F q) ∈ Metric.ball (0 : TangentSpace I p₀) (R / 4) := (hF_in_4 q hq).2.1
      have hlogF_K₂ : logP (F q) ∈ Metric.closedBall (0 : TangentSpace I p₀) (R / 2) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hlogF4)
      have hz_K₂ : z ∈ Metric.closedBall (0 : TangentSpace I p₀) (R / 2) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz4)
      have hlog_dist : ‖logP (F q) - z‖ ≤ (11 / 10 : ℝ) * dist (F q) (expP z) := by
        have h1 := norm_riemannianLog_sub_le_mul_dist hnorm (by norm_num)
          (fun q' hq' u ↦ (hlog_b q' hq' u).2) hlogF4 hz4
        have h2 : TauCeti.Manifold.riemannianExp I M p₀ (logP (F q)) = F q := (hF_in_4 q hq).2.2
        rwa [h2] at h1
      have hlog_dist' : ‖logP (F q) - z‖ ≤ (11 / 10 : ℝ) * (C_disp * r * ‖X (expP z)‖) := by
        rw [dist_comm] at hlog_dist
        exact hlog_dist.trans (mul_le_mul_of_nonneg_left (hF_dist q hq) (by norm_num))
      rw [norm_smul, Real.norm_eq_abs]
      calc |τL w| * ‖AxInv (V (logP (F q)) - V z)‖
          ≤ |τL w| * ((11 / 10 : ℝ) * ‖V (logP (F q)) - V z‖) := by
            gcongr; exact hAxInv_le _
        _ ≤ |τL w| * ((11 / 10 : ℝ) * (K_V * ‖logP (F q) - z‖)) := by
            gcongr; exact hV_lip _ hlogF_K₂ _ hz_K₂
        _ ≤ |τL w| * ((11 / 10 : ℝ) * (K_V * ((11 / 10 : ℝ) * (C_disp * r * ‖X (expP z)‖)))) := by
            gcongr
        _ = ((121 / 100 : ℝ) * K_V * C_disp * r) * (|τL w| * ‖X (expP z)‖) := by ring
        _ ≤ (1 / 8 : ℝ) * ‖w‖ := by
            exact mul_le_mul hr_KV (hτL_norm w) (by positivity) (by norm_num)
    have hterm2 :
        ‖AxInv ((Dξ (ψ_aff q) - ContinuousLinearMap.id ℝ (TangentSpace I p₀)) (Ax (πL w)))‖ ≤
          (1 / 8 : ℝ) * ‖w‖ := by
      calc ‖AxInv ((Dξ (ψ_aff q) - ContinuousLinearMap.id ℝ (TangentSpace I p₀)) (Ax (πL w)))‖
          ≤ (11 / 10 : ℝ) *
              ‖(Dξ (ψ_aff q) - ContinuousLinearMap.id ℝ (TangentSpace I p₀)) (Ax (πL w))‖ :=
            hAxInv_le _
        _ ≤ (11 / 10 : ℝ) *
              (‖Dξ (ψ_aff q) - ContinuousLinearMap.id ℝ (TangentSpace I p₀)‖ * ‖Ax (πL w)‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (11 / 10 : ℝ) * ((1 / 16 : ℝ) * ((11 / 10 : ℝ) * ‖πL w‖)) := by
            gcongr
            · exact (hΘ_mem_W q hq).2
            · exact hAx_le (πL w)
        _ ≤ (11 / 10 : ℝ) * ((1 / 16 : ℝ) * ((11 / 10 : ℝ) * ‖w‖)) := by
            gcongr; exact hπL_norm w
        _ = (121 / 1600 : ℝ) * ‖w‖ := by ring
        _ ≤ (1 / 8 : ℝ) * ‖w‖ := by
            exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg w)
    calc ‖(τL w) • AxInv (V (logP (F q)) - V z) +
          AxInv ((Dξ (ψ_aff q) - ContinuousLinearMap.id ℝ (TangentSpace I p₀)) (Ax (πL w)))‖
        ≤ ‖(τL w) • AxInv (V (logP (F q)) - V z)‖ +
          ‖AxInv ((Dξ (ψ_aff q) - ContinuousLinearMap.id ℝ (TangentSpace I p₀)) (Ax (πL w)))‖ :=
          norm_add_le _ _
      _ ≤ (1 / 8 : ℝ) * ‖w‖ + (1 / 8 : ℝ) * ‖w‖ := add_le_add hterm1 hterm2
      _ = (1 / 4 : ℝ) * ‖w‖ := by ring
  -- Part (3): Derivative bounds `(1/3) * ‖w‖ ≤ ‖d(F)_q w‖ ≤ 3 * ‖w‖`.
  have hpart3 : ∀ q ∈ rescaledFlowboxDomain X (expP z) r, ∀ w : TangentSpace I (expP z),
      (1 / 3 : ℝ) * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I (expP z)) I F q w‖ ∧
      ‖mfderiv 𝓘(ℝ, TangentSpace I (expP z)) I F q w‖ ≤ 3 * ‖w‖ := by
    intro q hq w
    have hh_low : (3 / 4 : ℝ) * ‖w‖ ≤ ‖fderiv ℝ h q w‖ := by
      have h1 := hh_deriv_bound q hq w
      have h2 := norm_sub_norm_le w (fderiv ℝ h q w)
      rw [norm_sub_rev] at h2
      linarith
    have hh_high : ‖fderiv ℝ h q w‖ ≤ (5 / 4 : ℝ) * ‖w‖ := by
      have h1 := hh_deriv_bound q hq w
      have h2 := norm_sub_norm_le (fderiv ℝ h q w) w
      linarith
    have hlogF_fd : fderiv ℝ (fun q' ↦ logP (F q')) q w = Ax (fderiv ℝ h q w) := by
      have h1 : fderiv ℝ h q = AxInv.comp (fderiv ℝ (fun q' ↦ logP (F q')) q) := by
        have hfd := AxInv.hasFDerivAt.comp q ((hlogF_diff q hq).hasFDerivAt.sub_const z)
        exact hfd.fderiv
      rw [h1, ContinuousLinearMap.comp_apply, hAx_inv_left]
    have hlogF_B : logP (F q) ∈ B := Metric.ball_subset_ball (by linarith) (hF_in_4 q hq).2.1
    have hF_eq_comp : F =ᶠ[𝓝 q] expP ∘ (fun q' ↦ logP (F q')) := by
      have hF_cont : ContinuousAt F q :=
        hF_c1.continuousOn.continuousAt (hU_open.mem_nhds (hdom_sub_U hq))
      have hmem_nhds : ∀ᶠ q' in 𝓝 q, F q' ∈ expP '' B :=
        hF_cont.preimage_mem_nhds
          (hnorm.isOpen_image.mem_nhds (image_mono (Metric.ball_subset_ball (by linarith))
            (hF_in_4 q hq).1))
      filter_upwards [hmem_nhds] with q' hq'
      exact (TauCeti.Manifold.riemannianExp_riemannianLog hq').symm
    have hmf_eq : (@Eq E (mfderiv 𝓘(ℝ, TangentSpace I (expP z)) I F q w)
        (mfderiv 𝓘(ℝ, TangentSpace I p₀) I expP (logP (F q))
          (fderiv ℝ (fun q' ↦ logP (F q')) q w))) := by
      rw [hF_eq_comp.mfderiv_eq]
      change mfderiv 𝓘(ℝ, TangentSpace I (expP z)) I (expP ∘ (fun q' ↦ logP (F q'))) q w = _
      have hexpd : MDifferentiableAt 𝓘(ℝ, TangentSpace I p₀) I expP (logP (F q)) :=
        (TauCeti.Manifold.contMDiffAt_riemannianExp
          (hnorm.subset_expDomain hlogF_B)).mdifferentiableAt (by simp)
      have hlogFd : MDifferentiableAt 𝓘(ℝ, TangentSpace I (expP z)) 𝓘(ℝ, TangentSpace I p₀)
          (fun q' ↦ logP (F q')) q := mdifferentiableAt_iff_differentiableAt.mpr (hlogF_diff q hq)
      rw [mfderiv_comp_apply q hexpd hlogFd w]
      congr 1
      exact DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℝ)
        (E := TangentSpace I (expP z)) (E' := TangentSpace I p₀)
        (f := fun q' ↦ logP (F q')) (x := q)) w
    have hnorm_eq : ‖mfderiv 𝓘(ℝ, TangentSpace I (expP z)) I F q w‖ =
        ‖mfderiv 𝓘(ℝ, TangentSpace I p₀) I expP (logP (F q)) (Ax (fderiv ℝ h q w))‖ := by
      have htr : ∀ {y : M} (_ : expP (logP (F q)) = y)
          (u₁ : TangentSpace I y) (u₂ : TangentSpace I (expP (logP (F q)))),
          (@Eq E u₁ u₂) → ‖u₁‖ = ‖u₂‖ := by
        rintro y rfl u₁ u₂ h_eq
        exact congrArg norm h_eq
      rw [← hlogF_fd]
      exact htr (hF_in_4 q hq).2.2 _ _ hmf_eq
    rw [hnorm_eq]
    constructor
    · calc (1 / 3 : ℝ) * ‖w‖
          ≤ ((11 / 10 : ℝ)⁻¹ * ((11 / 10 : ℝ)⁻¹ * (3 / 4 : ℝ))) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg w)
        _ = (11 / 10 : ℝ)⁻¹ * ((11 / 10 : ℝ)⁻¹ * ((3 / 4 : ℝ) * ‖w‖)) := by ring
        _ ≤ (11 / 10 : ℝ)⁻¹ * ((11 / 10 : ℝ)⁻¹ * ‖fderiv ℝ h q w‖) := by gcongr
        _ ≤ (11 / 10 : ℝ)⁻¹ * ‖Ax (fderiv ℝ h q w)‖ := by gcongr; exact hAx_ge _
        _ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p₀) I expP (logP (F q)) (Ax (fderiv ℝ h q w))‖ :=
            (hexp_b _ hlogF_B _).1
    · calc ‖mfderiv 𝓘(ℝ, TangentSpace I p₀) I expP (logP (F q)) (Ax (fderiv ℝ h q w))‖
          ≤ (11 / 10 : ℝ) * ‖Ax (fderiv ℝ h q w)‖ := (hexp_b _ hlogF_B _).2
        _ ≤ (11 / 10 : ℝ) * ((11 / 10 : ℝ) * ‖fderiv ℝ h q w‖) := by gcongr; exact hAx_le _
        _ ≤ (11 / 10 : ℝ) * ((11 / 10 : ℝ) * ((5 / 4 : ℝ) * ‖w‖)) := by gcongr
        _ = ((11 / 10 : ℝ) * ((11 / 10 : ℝ) * (5 / 4 : ℝ))) * ‖w‖ := by ring
        _ ≤ 3 * ‖w‖ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg w)
  -- Contraction estimate on `h - id` over convex `rescaledFlowboxDomain X (expP z) r`.
  have hh_sub_id_lip : ∀ p₁ ∈ rescaledFlowboxDomain X (expP z) r,
      ∀ p₂ ∈ rescaledFlowboxDomain X (expP z) r,
      ‖(h p₁ - p₁) - (h p₂ - p₂)‖ ≤ (1 / 4 : ℝ) * ‖p₁ - p₂‖ := by
    intro p₁ hp₁ p₂ hp₂
    have hdiff : ∀ q ∈ rescaledFlowboxDomain X (expP z) r,
        DifferentiableAt ℝ (fun q' ↦ h q' - q') q := fun q hq ↦
      (hh_diff q hq).sub differentiableAt_id
    have hbound : ∀ q ∈ rescaledFlowboxDomain X (expP z) r,
        ‖fderiv ℝ (fun q' ↦ h q' - q') q‖ ≤ (1 / 4 : ℝ) := by
      intro q hq
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro w
      have hfd := ((hh_diff q hq).hasFDerivAt.sub (hasFDerivAt_id q)).fderiv
      change ‖fderiv ℝ (h - id) q w‖ ≤ (1 / 4 : ℝ) * ‖w‖
      rw [hfd]
      simpa only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply] using
        hh_deriv_bound q hq w
    exact (convex_rescaledFlowboxDomain X (expP z) hr_pos.le).norm_image_sub_le_of_norm_fderiv_le
      hdiff hbound hp₂ hp₁
  -- Part (4a): Quantitative bi-Lipschitz distance bounds `[1/4, 4]`.
  have hpart4a : ∀ p₁ ∈ rescaledFlowboxDomain X (expP z) r,
      ∀ p₂ ∈ rescaledFlowboxDomain X (expP z) r,
      (1 / 4 : ℝ) * ‖p₁ - p₂‖ ≤ dist (F p₁) (F p₂) ∧ dist (F p₁) (F p₂) ≤ 4 * ‖p₁ - p₂‖ := by
    intro p₁ hp₁ p₂ hp₂
    have hsub := hh_sub_id_lip p₁ hp₁ p₂ hp₂
    have hh_low : (3 / 4 : ℝ) * ‖p₁ - p₂‖ ≤ ‖h p₁ - h p₂‖ := by
      have h1 : ‖p₁ - p₂‖ - ‖h p₁ - h p₂‖ ≤ ‖(p₁ - p₂) - (h p₁ - h p₂)‖ := norm_sub_norm_le _ _
      have h2 : (p₁ - p₂) - (h p₁ - h p₂) = -((h p₁ - p₁) - (h p₂ - p₂)) := by abel
      rw [h2, norm_neg] at h1
      linarith
    have hh_high : ‖h p₁ - h p₂‖ ≤ (5 / 4 : ℝ) * ‖p₁ - p₂‖ := by
      have h1 : ‖h p₁ - h p₂‖ - ‖p₁ - p₂‖ ≤ ‖(h p₁ - h p₂) - (p₁ - p₂)‖ := norm_sub_norm_le _ _
      have h2 : (h p₁ - h p₂) - (p₁ - p₂) = (h p₁ - p₁) - (h p₂ - p₂) := by abel
      rw [h2] at h1
      linarith
    have hlog_eq : h p₁ - h p₂ = AxInv (logP (F p₁) - logP (F p₂)) := by
      dsimp only [h]
      rw [← map_sub, sub_sub_sub_cancel_right]
    have h10 : (0 : ℝ) < 11 / 10 := by norm_num
    have hlog_low : (11 / 10 : ℝ)⁻¹ * ‖h p₁ - h p₂‖ ≤ ‖logP (F p₁) - logP (F p₂)‖ := by
      have h1 := hAxInv_le (logP (F p₁) - logP (F p₂))
      rw [← hlog_eq] at h1
      exact (inv_mul_le_iff₀ h10).mpr h1
    have hlog_high : ‖logP (F p₁) - logP (F p₂)‖ ≤ (11 / 10 : ℝ) * ‖h p₁ - h p₂‖ := by
      have h1 := hAxInv_ge (logP (F p₁) - logP (F p₂))
      rw [← hlog_eq] at h1
      exact (inv_mul_le_iff₀ h10).mp h1
    have hp₁_4 := hF_in_4 p₁ hp₁
    have hp₂_4 := hF_in_4 p₂ hp₂
    have hp₁_eq : TauCeti.Manifold.riemannianExp I M p₀ (logP (F p₁)) = F p₁ := hp₁_4.2.2
    have hp₂_eq : TauCeti.Manifold.riemannianExp I M p₀ (logP (F p₂)) = F p₂ := hp₂_4.2.2
    constructor
    · have hdist_low := norm_riemannianLog_sub_le_mul_dist hnorm (by norm_num)
        (fun q' hq' u ↦ (hlog_b q' hq' u).2) hp₁_4.2.1 hp₂_4.2.1
      rw [hp₁_eq, hp₂_eq] at hdist_low
      have h1 : (11 / 10 : ℝ)⁻¹ * ((3 / 4 : ℝ) * ‖p₁ - p₂‖) ≤
          (11 / 10 : ℝ) * dist (F p₁) (F p₂) := by
        calc (11 / 10 : ℝ)⁻¹ * ((3 / 4 : ℝ) * ‖p₁ - p₂‖)
            ≤ (11 / 10 : ℝ)⁻¹ * ‖h p₁ - h p₂‖ := by gcongr
          _ ≤ ‖logP (F p₁) - logP (F p₂)‖ := hlog_low
          _ ≤ (11 / 10 : ℝ) * dist (F p₁) (F p₂) := hdist_low
      have h2 : (11 / 10 : ℝ) * ((1 / 4 : ℝ) * ‖p₁ - p₂‖) ≤
          (11 / 10 : ℝ)⁻¹ * ((3 / 4 : ℝ) * ‖p₁ - p₂‖) := by
        have hnum : (11 / 10 : ℝ) * (1 / 4 : ℝ) ≤ (11 / 10 : ℝ)⁻¹ * (3 / 4 : ℝ) := by norm_num
        calc (11 / 10 : ℝ) * ((1 / 4 : ℝ) * ‖p₁ - p₂‖)
            = ((11 / 10 : ℝ) * (1 / 4 : ℝ)) * ‖p₁ - p₂‖ := by ring
          _ ≤ ((11 / 10 : ℝ)⁻¹ * (3 / 4 : ℝ)) * ‖p₁ - p₂‖ :=
              mul_le_mul_of_nonneg_right hnum (norm_nonneg _)
          _ = (11 / 10 : ℝ)⁻¹ * ((3 / 4 : ℝ) * ‖p₁ - p₂‖) := by ring
      exact le_of_mul_le_mul_left (h2.trans h1) h10
    · have hdist_high := dist_le_mul_norm_riemannianLog_sub hnorm (by norm_num)
        (fun v hv u ↦ (hexp_b v hv u).2)
        (Metric.ball_subset_ball (by linarith) hp₁_4.2.1)
        (Metric.ball_subset_ball (by linarith) hp₂_4.2.1)
      rw [hp₁_eq, hp₂_eq] at hdist_high
      calc dist (F p₁) (F p₂) ≤ (11 / 10 : ℝ) * ‖logP (F p₁) - logP (F p₂)‖ := hdist_high
        _ ≤ (11 / 10 : ℝ) * ((11 / 10 : ℝ) * ‖h p₁ - h p₂‖) := by gcongr
        _ ≤ (11 / 10 : ℝ) * ((11 / 10 : ℝ) * ((5 / 4 : ℝ) * ‖p₁ - p₂‖)) := by gcongr
        _ = ((11 / 10 : ℝ) * ((11 / 10 : ℝ) * (5 / 4 : ℝ))) * ‖p₁ - p₂‖ := by ring
        _ ≤ 4 * ‖p₁ - p₂‖ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  -- Part (2): Injectivity and `Topology.IsEmbedding` on `rescaledFlowboxDomain X (expP z) r`.
  have hpart2_inj : Set.InjOn F (rescaledFlowboxDomain X (expP z) r) := by
    intro p₁ hp₁ p₂ hp₂ hfeq
    have hlow := (hpart4a p₁ hp₁ p₂ hp₂).1
    rw [hfeq, dist_self] at hlow
    have h0 : ‖p₁ - p₂‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hpart2_emb : Topology.IsEmbedding ((rescaledFlowboxDomain X (expP z) r).domRestrict F) := by
    have hlip : LipschitzWith 4 ((rescaledFlowboxDomain X (expP z) r).domRestrict F) := by
      rw [lipschitzWith_iff_dist_le_mul]
      rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
      simpa only [domRestrict_apply, Subtype.dist_eq, dist_eq_norm, NNReal.coe_ofNat] using
        (hpart4a p₁ hp₁ p₂ hp₂).2
    have hanti : AntilipschitzWith 4 ((rescaledFlowboxDomain X (expP z) r).domRestrict F) := by
      rw [antilipschitzWith_iff_le_mul_dist]
      rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
      have hlow := (hpart4a p₁ hp₁ p₂ hp₂).1
      simpa only [domRestrict_apply, Subtype.dist_eq, dist_eq_norm, NNReal.coe_ofNat] using
        (show ‖p₁ - p₂‖ ≤ 4 * dist (F p₁) (F p₂) by linarith)
    exact (hanti.isUniformEmbedding hlip.uniformContinuous).isEmbedding
  -- Part (4b): Ball covering `ball (expP z) ((r / 4) * ‖X (expP z)‖) ⊆ F '' rescaledFlowboxDomain`.
  have hpart4b : Metric.ball (expP z) ((r / 4) * ‖X (expP z)‖) ⊆
      F '' rescaledFlowboxDomain X (expP z) r := by
    intro y hy
    have hdy_lt : dist (expP z) y < (r / 4) * ‖X (expP z)‖ := mem_ball'.mp hy
    have hdy_R8 : dist (expP z) y < R / 8 := by
      have h1 : (r / 4) * ‖X (expP z)‖ ≤ C_disp * r * ‖X (expP z)‖ := by
        have hC1 : (1 / 4 : ℝ) ≤ C_disp := by
          dsimp only [C_disp]
          linarith [Real.exp_pos L]
        calc (r / 4) * ‖X (expP z)‖ = (1 / 4 : ℝ) * (r * ‖X (expP z)‖) := by ring
          _ ≤ C_disp * (r * ‖X (expP z)‖) :=
              mul_le_mul_of_nonneg_right hC1 (mul_nonneg hr_pos.le hXpos.le)
          _ = C_disp * r * ‖X (expP z)‖ := by ring
      exact (hdy_lt.trans_le h1).trans hr_disp
    have hy4 := hball4_mem y hdy_R8
    let u_y : TangentSpace I (expP z) := AxInv (logP y - z)
    have huy_lt : ‖u_y‖ < (121 / 400 : ℝ) * (r * ‖X (expP z)‖) := by
      have hlog_y := norm_riemannianLog_sub_le_mul_dist hnorm (by norm_num)
        (fun q' hq' u ↦ (hlog_b q' hq' u).2) hy4.2.1 hz4
      have hy_eq : TauCeti.Manifold.riemannianExp I M p₀ (logP y) = y := hy4.2.2
      rw [hy_eq, dist_comm] at hlog_y
      calc ‖u_y‖ ≤ (11 / 10 : ℝ) * ‖logP y - z‖ := hAxInv_le _
        _ ≤ (11 / 10 : ℝ) * ((11 / 10 : ℝ) * dist (expP z) y) := by gcongr
        _ < (11 / 10 : ℝ) * ((11 / 10 : ℝ) * ((r / 4) * ‖X (expP z)‖)) := by gcongr
        _ = (121 / 400 : ℝ) * (r * ‖X (expP z)‖) := by ring
    let s : Set (TangentSpace I (expP z)) := Metric.closedBall 0 (r * ‖X (expP z)‖)
    have hs_sub : s ⊆ rescaledFlowboxDomain X (expP z) r :=
      closedBall_subset_rescaledFlowboxDomain hx_ne hr_pos.le
    have hs_comp : IsComplete s := (isCompact_closedBall 0 (r * ‖X (expP z)‖)).isComplete
    let T_y : TangentSpace I (expP z) → TangentSpace I (expP z) := fun q ↦ q - h q + u_y
    have hh0 : h 0 = 0 := by
      dsimp only [h, F]
      rw [rescaledFlowboxMap_zero, hlogx, sub_self, map_zero]
    have hT0 : T_y 0 = u_y := by
      dsimp only [T_y]
      rw [hh0, sub_zero, zero_add]
    have hT_dist : ∀ q₁ ∈ s, ∀ q₂ ∈ s, ‖T_y q₁ - T_y q₂‖ ≤ (1 / 4 : ℝ) * ‖q₁ - q₂‖ := by
      intro q₁ hq₁ q₂ hq₂
      have heq : T_y q₁ - T_y q₂ = -((h q₁ - q₁) - (h q₂ - q₂)) := by
        dsimp only [T_y]
        abel
      rw [heq, norm_neg]
      exact hh_sub_id_lip q₁ (hs_sub hq₁) q₂ (hs_sub hq₂)
    have hT_maps : MapsTo T_y s s := by
      intro q hq
      have hqn : ‖q‖ ≤ r * ‖X (expP z)‖ := mem_closedBall_zero_iff.mp hq
      rw [mem_closedBall_zero_iff]
      have h0s : (0 : TangentSpace I (expP z)) ∈ s :=
        mem_closedBall_zero_iff.mpr (by rw [norm_zero]; positivity)
      calc ‖T_y q‖ = ‖(T_y q - T_y 0) + u_y‖ := by rw [hT0, sub_add_cancel]
        _ ≤ ‖T_y q - T_y 0‖ + ‖u_y‖ := norm_add_le _ _
        _ ≤ (1 / 4 : ℝ) * ‖q - 0‖ + (121 / 400 : ℝ) * (r * ‖X (expP z)‖) :=
            add_le_add (hT_dist q hq 0 h0s) huy_lt.le
        _ ≤ (1 / 4 : ℝ) * (r * ‖X (expP z)‖) + (121 / 400 : ℝ) * (r * ‖X (expP z)‖) := by
            rw [sub_zero]; gcongr
        _ = (221 / 400 : ℝ) * (r * ‖X (expP z)‖) := by ring
        _ ≤ 1 * (r * ‖X (expP z)‖) :=
            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hr_pos.le hXpos.le)
        _ = r * ‖X (expP z)‖ := one_mul _
    have hT_contr : ContractingWith (1 / 4 : ℝ≥0) (hT_maps.restrict T_y s s) := by
      refine ⟨by norm_num, ?_⟩
      rw [lipschitzWith_iff_dist_le_mul]
      rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
      simpa only [MapsTo.val_restrict_apply, Subtype.dist_eq, dist_eq_norm, NNReal.coe_div,
        NNReal.coe_one, NNReal.coe_ofNat] using hT_dist q₁ hq₁ q₂ hq₂
    have h0s : (0 : TangentSpace I (expP z)) ∈ s :=
      mem_closedBall_zero_iff.mpr (by rw [norm_zero]; positivity)
    obtain ⟨q, hqs, hfix, -, -⟩ :=
      hT_contr.exists_fixedPoint' hs_comp hT_maps h0s (edist_ne_top _ _)
    have hhq : h q = u_y := by
      have h1 : q - h q + u_y = q := hfix
      have h2 : u_y - h q = 0 := by
        have := congrArg (fun v ↦ v - q) h1
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      exact (sub_eq_zero.mp h2).symm
    have hlog_eq : logP (F q) = logP y := by
      have h1 := congrArg Ax hhq
      dsimp only [h, u_y] at h1
      rw [hAx_inv_left, hAx_inv_left] at h1
      exact sub_left_inj.mp h1
    have hFq : F q = y := by
      rw [← (hF_in_4 q (hs_sub hqs)).2.2, hlog_eq, hy4.2.2]
    exact ⟨q, hs_sub hqs, hFq⟩
  exact ⟨⟨U, hU_open, hdom_sub_U, hF_c1⟩, hpart2_inj, hpart2_emb, hpart3, hpart4a, hpart4b⟩

/-- **Uniform Rescaled Flowbox Theorem** on a compact boundaryless smooth Riemannian manifold.
For any `C¹` vector field `X`, there exists a uniform radius `r₀ > 0` such that at every regular
point `x : M` (`X x ≠ 0`), the rescaled flowbox map `rescaledFlowboxMap I X hX x` is:
1. `C¹` on an open neighborhood of `rescaledFlowboxDomain X x r₀`;
2. injective and a topological embedding on `rescaledFlowboxDomain X x r₀`;
3. uniformly bounded in differential between `1/3` and `3`;
4. quantitatively `[1/4, 4]`-bi-Lipschitz on `rescaledFlowboxDomain X x r₀`, with image covering
   the metric ball `Metric.ball x ((r₀ / 4) * ‖X x‖)`. -/
theorem exists_uniform_rescaledFlowbox
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ r₀ > 0, ∀ x : M, X x ≠ 0 →
      (∃ U : Set (TangentSpace I x), IsOpen U ∧ rescaledFlowboxDomain X x r₀ ⊆ U ∧
        ContMDiffOn 𝓘(ℝ, TangentSpace I x) I 1 (rescaledFlowboxMap I X hX x) U) ∧
      Set.InjOn (rescaledFlowboxMap I X hX x) (rescaledFlowboxDomain X x r₀) ∧
      Topology.IsEmbedding
        ((rescaledFlowboxDomain X x r₀).domRestrict (rescaledFlowboxMap I X hX x)) ∧
      (∀ p ∈ rescaledFlowboxDomain X x r₀, ∀ w : TangentSpace I x,
        (1 / 3 : ℝ) * ‖w‖ ≤
          ‖mfderiv 𝓘(ℝ, TangentSpace I x) I (rescaledFlowboxMap I X hX x) p w‖ ∧
        ‖mfderiv 𝓘(ℝ, TangentSpace I x) I (rescaledFlowboxMap I X hX x) p w‖ ≤ 3 * ‖w‖) ∧
      (∀ p₁ ∈ rescaledFlowboxDomain X x r₀, ∀ p₂ ∈ rescaledFlowboxDomain X x r₀,
        (1 / 4 : ℝ) * ‖p₁ - p₂‖ ≤
          dist (rescaledFlowboxMap I X hX x p₁) (rescaledFlowboxMap I X hX x p₂) ∧
        dist (rescaledFlowboxMap I X hX x p₁) (rescaledFlowboxMap I X hX x p₂) ≤
          4 * ‖p₁ - p₂‖) ∧
      Metric.ball x ((r₀ / 4) * ‖X x‖) ⊆
        rescaledFlowboxMap I X hX x '' rescaledFlowboxDomain X x r₀ := by
  classical
  obtain ⟨L, hL, -, hspeed⟩ := exists_flow_lipschitz_and_speed_bound (I := I) (M := M) X hX
  obtain ⟨c_rat, hc_rat, hratio⟩ := exists_vectorField_norm_ratio_radius (I := I) (M := M) X hX
  obtain ⟨K_X, hKX_nonneg, hX_lip⟩ := exists_vectorField_norm_lipschitz (I := I) (M := M) X hX
  have hnorm_cont : Continuous (fun y : M ↦ ‖X y‖) := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε / (K_X + 1), div_pos hε (by linarith), fun z hz ↦ ?_⟩
    rw [Real.dist_eq]
    calc |‖X z‖ - ‖X y‖| ≤ K_X * dist z y := hX_lip z y
      _ ≤ (K_X + 1) * dist z y := by gcongr; linarith
      _ < (K_X + 1) * (ε / (K_X + 1)) := by gcongr
      _ = ε := by field_simp [(show K_X + 1 ≠ 0 by linarith)]
  obtain ⟨M_X₀, hMX₀⟩ := isCompact_univ.exists_bound_of_continuousOn hnorm_cont.continuousOn
  let M_X : ℝ := max M_X₀ 0
  have hMX_nonneg : 0 ≤ M_X := le_max_right _ _
  have hMX : ∀ y : M, ‖X y‖ ≤ M_X := fun y ↦ by
    have h := hMX₀ y (mem_univ y)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  obtain ⟨ρ_unif, hρ_unif, U_unif, _, hU_unif, hnormal_unif⟩ :=
    isCompact_univ.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I) (M := M)
  choose U_loc hU_open hpU r_loc hr_pos hloc using
    exists_local_uniform_rescaledFlowbox (I := I) (M := M) X hX hL hc_rat hMX_nonneg hρ_unif
      (fun t y ↦ (hspeed t y).2) (fun x y hx hxy ↦ (hratio x y hx hxy).2) hMX
      (fun y ↦ hnormal_unif y (hU_unif (mem_univ y)))
  obtain ⟨K, hKcov⟩ := isCompact_univ.elim_finite_subcover U_loc hU_open
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hpU x⟩)
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1, one_pos, fun x _ ↦ ?_⟩
    exact False.elim (by simpa using hKcov (mem_univ x))
  let r₀ : ℝ := K.inf' hKne r_loc
  have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff hKne).mpr fun p _ ↦ hr_pos p
  refine ⟨r₀, hr₀_pos, fun x hx ↦ ?_⟩
  obtain ⟨p, hpK, hxp⟩ := mem_iUnion₂.mp (hKcov (mem_univ x))
  exact hloc p r₀ ⟨hr₀_pos, Finset.inf'_le r_loc hpK⟩ x hxp hx

end UniformFlowbox

end Dynamics
