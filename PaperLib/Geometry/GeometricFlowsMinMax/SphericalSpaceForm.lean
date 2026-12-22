module

public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Ext
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Classification
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Jets
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Schur
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.FiberBundle.Separation

/-!
# Killing–Hopf Classification for Compact Constant Positive Curvature Manifolds

Proves the positive-curvature Killing–Hopf theorem for compact connected smooth Riemannian
manifolds of constant curvature `1` in dimension `n ≥ 2`, and its 3-dimensional specialization
for positive Einstein metrics (`Ric = c g`, `c > 0`).

## Main results

* `TauCeti.IsLocalRiemannianIsometry.eqOn_connectedComponent_of_mfderiv_eq`: two local Riemannian
  isometries agreeing in value and differential at a point agree on its connected component.
* `TauCeti.Manifold.exists_spherical_covering_of_isConstantCurvatureTensor`: every compact,
  connected, boundaryless, Hausdorff smooth `n`-manifold (`2 ≤ n`) with a smooth metric `g` of
  constant curvature `1` admits a surjective local Riemannian isometry covering `p : Sⁿ → M`
  whose fibers are the orbits of a finite freely acting subgroup `Γ ≤ Isom(Sⁿ)`.
* `TauCeti.Manifold.exists_spherical_covering_of_einstein_pos_three`: every compact, connected,
  boundaryless, Hausdorff smooth 3-manifold admitting a smooth metric `g` with `Ric_g = c g`
  (`c > 0`) carries a rescaled smooth metric of constant curvature `1` witnessing the spherical
  space form covering.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti

/-! ### 1. Uniqueness of Local Riemannian Isometries by First-Order Data -/

section LocalIsometryUniqueness

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Two local Riemannian isometries with the same value and differential at `p` agree on a
neighbourhood of `p`. -/
theorem IsLocalRiemannianIsometry.eventuallyEq_of_mfderiv_eq {f g : M → N}
    (hf : IsLocalRiemannianIsometry I J f) (hg : IsLocalRiemannianIsometry I J g) {p : M}
    (hp : f p = g p) (hd : mfderiv I J f p = mfderiv I J g p) :
    f =ᶠ[𝓝 p] g := by
  obtain ⟨r, -, hr⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  filter_upwards [hr.image_mem_nhds] with q hq
  obtain ⟨v, hv, rfl⟩ := hq
  have hvdom : v ∈ expDomain I M p := hr.subset_expDomain hv
  rw [← hf.riemannianExp_mfderiv_of_mem hvdom,
    ← hg.riemannianExp_mfderiv_of_mem hvdom, hp, hd]

/-- Two local Riemannian isometries with the same value and differential at `p` agree on the
connected component of `p`. -/
theorem IsLocalRiemannianIsometry.eqOn_connectedComponent_of_mfderiv_eq {f g : M → N}
    (hf : IsLocalRiemannianIsometry I J f) (hg : IsLocalRiemannianIsometry I J g) {p : M}
    (hp : f p = g p) (hd : mfderiv I J f p = mfderiv I J g p) :
    EqOn f g (connectedComponent p) := by
  classical
  let S : Set M := {x | ∀ v : TangentSpace I x,
    tangentMap I J f ⟨x, v⟩ = tangentMap I J g ⟨x, v⟩}
  have hdata : ∀ x ∈ S, f x = g x ∧ mfderiv I J f x = mfderiv I J g x := by
    intro x hx
    refine ⟨congrArg TotalSpace.proj (hx 0), ?_⟩
    ext v
    exact congrArg (fun z : TangentBundle J N ↦ (z.snd : F)) (hx v)
  have hmem : ∀ x, f x = g x → mfderiv I J f x = mfderiv I J g x → x ∈ S := by
    intro x hx hxd v
    exact TotalSpace.ext hx (heq_of_eq (DFunLike.congr_fun hxd v))
  have hclosed : IsClosed S := by
    have hcompl : Sᶜ = Bundle.TotalSpace.proj ''
        {z : TangentBundle I M | tangentMap I J f z ≠ tangentMap I J g z} := by
      ext x
      simp only [S, mem_compl_iff, mem_ofPred_eq, not_forall, mem_image]
      constructor
      · rintro ⟨v, hv⟩
        exact ⟨⟨x, v⟩, hv, rfl⟩
      · rintro ⟨⟨y, v⟩, hv, rfl⟩
        exact ⟨v, hv⟩
    rw [← isOpen_compl_iff, hcompl]
    exact FiberBundle.isOpenMap_proj E (TangentSpace I) _
      (isClosed_eq (hf.contMDiff.continuous_tangentMap (by simp))
        (hg.contMDiff.continuous_tangentMap (by simp))).isOpen_compl
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
    obtain ⟨hxv, hxd⟩ := hdata x hx
    have heq := hf.eventuallyEq_of_mfderiv_eq hg hxv hxd
    filter_upwards [eventually_eventually_nhds.2 heq] with y hy
    have hlocal : f =ᶠ[𝓝 y] g := hy
    apply hmem y hlocal.eq_of_nhds
    ext v
    exact DFunLike.congr_fun (hlocal.mfderiv_eq (I := I) (I' := J)) v
  have hS : connectedComponent p ⊆ S :=
    IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ (hmem p hp hd)
  exact fun x hx ↦ (hdata x (hS hx)).1

/-- On a preconnected manifold, two local Riemannian isometries agreeing in value and differential
at a point are equal everywhere. -/
theorem IsLocalRiemannianIsometry.eq_of_mfderiv_eq [PreconnectedSpace M] {f g : M → N}
    (hf : IsLocalRiemannianIsometry I J f) (hg : IsLocalRiemannianIsometry I J g) {p : M}
    (hp : f p = g p) (hd : mfderiv I J f p = mfderiv I J g p) : f = g := by
  funext x
  exact hf.eqOn_connectedComponent_of_mfderiv_eq hg hp hd
    (by simp only [PreconnectedSpace.connectedComponent_eq_univ, mem_univ])

end LocalIsometryUniqueness

/-! ### 2. Round-Sphere Exponential Diffeomorphism `B(0, π) ≃ Sⁿ \ {-q₀}` -/

namespace Manifold

section SphereExpDiffeo

variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] {n : ℕ}
  [Fact (finrank ℝ E₀ = n + 1)]

private abbrev sphereComplNeg (q₀ : sphere (0 : E₀) 1) : Opens (sphere (0 : E₀) 1) :=
  ⟨{-q₀}ᶜ, isOpen_compl_singleton⟩

private abbrev tangentBallPi (q₀ : sphere (0 : E₀) 1) : Opens (TangentSpace (𝓡 n) q₀) :=
  ⟨ball 0 Real.pi, isOpen_ball⟩

private theorem riemannianExp_sphere_ne_neg (q₀ : sphere (0 : E₀) 1)
    {v : TangentSpace (𝓡 n) q₀} (hv : ‖v‖ < Real.pi) :
    riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀ v ≠ -q₀ := by
  intro heq
  have hcoe := congrArg (fun x : sphere (0 : E₀) 1 ↦ ⟪(q₀ : E₀), (x : E₀)⟫_ℝ) heq
  rw [coe_riemannianExp_sphere, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere q₀, one_pow, mul_one] at hcoe
  have hrhs : ⟪(q₀ : E₀), ((-q₀ : sphere (0 : E₀) 1) : E₀)⟫_ℝ = -1 := by
    change ⟪(q₀ : E₀), -(q₀ : E₀)⟫_ℝ = -1
    rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q₀, one_pow]
  rw [hrhs] at hcoe
  have hlt : Real.cos Real.pi < Real.cos ‖v‖ :=
    Real.strictAntiOn_cos ⟨norm_nonneg v, hv.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hv
  rw [Real.cos_pi, hcoe] at hlt
  exact lt_irrefl (-1 : ℝ) hlt

private theorem riemannianExp_sphere_injOn_ball (q₀ : sphere (0 : E₀) 1) :
    InjOn (riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀) (ball 0 Real.pi) := by
  intro v₁ hv₁ v₂ hv₂ heq
  rw [mem_ball_zero_iff] at hv₁ hv₂
  have hinner (v : TangentSpace (𝓡 n) q₀) :
      ⟪(q₀ : E₀), (riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀ v : E₀)⟫_ℝ = Real.cos ‖v‖ := by
    rw [coe_riemannianExp_sphere, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere q₀, one_pow, mul_one]
  have hcos : Real.cos ‖v₁‖ = Real.cos ‖v₂‖ := by
    rw [← hinner v₁, ← hinner v₂, heq]
  have hnorm : ‖v₁‖ = ‖v₂‖ :=
    Real.injOn_cos ⟨norm_nonneg v₁, hv₁.le⟩ ⟨norm_nonneg v₂, hv₂.le⟩ hcos
  rcases eq_or_lt_of_le (norm_nonneg v₁) with h0 | hpos
  · have hv₁0 : v₁ = 0 := norm_eq_zero.mp h0.symm
    have hv₂0 : v₂ = 0 := norm_eq_zero.mp (hnorm.symm.trans h0.symm)
    rw [hv₁0, hv₂0]
  · have hsin : 0 < Real.sin ‖v₁‖ := Real.sin_pos_of_pos_of_lt_pi hpos hv₁
    have hcoeff : Real.sin ‖v₁‖ / ‖v₁‖ ≠ 0 := div_ne_zero hsin.ne' hpos.ne'
    have hcoe := congrArg Subtype.val heq
    rw [coe_riemannianExp_sphere, coe_riemannianExp_sphere, ← hnorm] at hcoe
    have hsmul := add_left_cancel hcoe
    exact injective_mvfderiv_subtypeVal_sphere q₀ (smul_right_injective E₀ hcoeff hsmul)

private theorem riemannianExp_sphere_surjOn_compl_neg (q₀ : sphere (0 : E₀) 1)
    {x : sphere (0 : E₀) 1} (hx : x ≠ -q₀) :
    ∃ v ∈ ball (0 : TangentSpace (𝓡 n) q₀) Real.pi,
      riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀ v = x := by
  set c : ℝ := ⟪(q₀ : E₀), (x : E₀)⟫_ℝ with hc_def
  have hq0 : ‖(q₀ : E₀)‖ = 1 := norm_eq_of_mem_sphere q₀
  have hx1 : ‖(x : E₀)‖ = 1 := norm_eq_of_mem_sphere x
  have hc_abs : |c| ≤ 1 := by
    have := abs_real_inner_le_norm (q₀ : E₀) (x : E₀)
    rwa [hq0, hx1, mul_one] at this
  have hc_le : c ≤ 1 := (abs_le.mp hc_abs).2
  have hc_ge : -1 ≤ c := (abs_le.mp hc_abs).1
  have hc_gt : -1 < c := by
    refine lt_of_le_of_ne hc_ge fun hneg ↦ hx ?_
    have hnsq : ‖(x : E₀) + (q₀ : E₀)‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hx1, hq0, real_inner_comm, ← hc_def, ← hneg]
      ring
    have hsum : (x : E₀) + (q₀ : E₀) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
    exact Subtype.ext (eq_neg_of_add_eq_zero_left hsum)
  let θ : ℝ := Real.arccos c
  have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg c
  have hθ_lt : θ < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos (by linarith) hc_gt hc_le
  have hcosθ : Real.cos θ = c := Real.cos_arccos hc_ge hc_le
  rcases eq_or_lt_of_le hθ_nonneg with hθ0 | hθpos
  · refine ⟨0, by simp [Real.pi_pos], ?_⟩
    rw [riemannianExp_zero]
    have hc1 : c = 1 := by rw [← hcosθ, ← hθ0, Real.cos_zero]
    have hnsq : ‖(q₀ : E₀) - (x : E₀)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hq0, hx1, ← hc_def, hc1]; ring
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)))
  · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθ_lt
    let wE : E₀ := (x : E₀) - c • (q₀ : E₀)
    have hw_orth : wE ∈ (ℝ ∙ (q₀ : E₀))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [wE, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hq0,
        one_pow, mul_one, c, sub_self]
    have hw_norm_sq : ‖wE‖ ^ 2 = Real.sin θ ^ 2 := by
      simp only [wE, norm_sub_sq_real, hx1, norm_smul, Real.norm_eq_abs, hq0, mul_one,
        real_inner_smul_right, sq_abs, one_pow]
      rw [real_inner_comm (q₀ : E₀) (x : E₀), ← hc_def]
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [hcosθ] at hsc
      nlinarith
    have hw_norm : ‖wE‖ = Real.sin θ :=
      (sq_eq_sq₀ (norm_nonneg wE) hsin_pos.le).mp hw_norm_sq
    let uE : (ℝ ∙ (q₀ : E₀))ᗮ := ⟨(θ / Real.sin θ) • wE, Submodule.smul_mem _ _ hw_orth⟩
    let v : TangentSpace (𝓡 n) q₀ := (sphereTangentEquiv q₀).symm uE
    have hv_norm : ‖v‖ = θ := by
      rw [LinearIsometryEquiv.norm_map]
      change ‖(θ / Real.sin θ) • wE‖ = θ
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hθpos hsin_pos), hw_norm,
        div_mul_cancel₀ _ hsin_pos.ne']
    refine ⟨v, by rwa [mem_ball_zero_iff, hv_norm], Subtype.ext ?_⟩
    rw [coe_riemannianExp_sphere, hv_norm, hcosθ]
    have hdv : mvfderiv (𝓡 n) ((↑) : sphere (0 : E₀) 1 → E₀) q₀ v =
        (θ / Real.sin θ) • wE := by
      rw [mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv]
      simp only [v, LinearIsometryEquiv.apply_symm_apply, uE]
    rw [hdv, smul_smul, show (Real.sin θ / θ) * (θ / Real.sin θ) = 1 by
      field_simp [hθpos.ne', hsin_pos.ne'], one_smul]
    simp [wE]

private theorem curvatureSine_norm_sq_pos {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi) :
    0 < curvatureSine (1 * r ^ 2) 1 := by
  rw [one_mul]
  rcases eq_or_lt_of_le hr0 with rfl | hpos
  · simp
  · rw [curvatureSine_of_pos (sq_pos_of_pos hpos), Real.sqrt_sq hr0, mul_one]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos hr) hpos

private theorem isInvertible_mfderiv_riemannianExp_sphere (q₀ : sphere (0 : E₀) 1)
    {v : TangentSpace (𝓡 n) q₀} (hv : ‖v‖ < Real.pi) :
    (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) q₀) (𝓡 n)
      (riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀) v).IsInvertible := by
  have hfin : FiniteDimensional ℝ E₀ := .of_fact_finrank_eq_succ n
  have hdom : v ∈ expDomain (𝓡 n) (sphere (0 : E₀) 1) q₀ := by
    rw [expDomain_eq_univ_of_compactSpace]; exact mem_univ _
  have hK : ∀ t ∈ Icc (0 : ℝ) 1,
      (leviCivitaConnection (𝓡 n) (sphere (0 : E₀) 1)).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection (𝓡 n))
        (riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀ (t • v)) 1 :=
    fun _ _ ↦ (hasConstantSectionalCurvature_sphere (E := E₀) (n := n)).hasSectionalCurvatureAt _
  have hinj : Injective (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) q₀) (𝓡 n)
      (riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀) v) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let w₀ : TangentSpace (𝓡 n) q₀ := w
    have hinner := inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt hdom hK w₀ w₀
    rw [hw, inner_zero_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
    have hspos : 0 < curvatureSine (1 * ‖v‖ ^ 2) 1 :=
      curvatureSine_norm_sq_pos (norm_nonneg v) hv
    have h1 : ‖(ℝ ∙ v).starProjection w₀‖ ^ 2 = 0 := by
      have : 0 ≤ curvatureSine (1 * ‖v‖ ^ 2) 1 ^ 2 * ‖w₀ - (ℝ ∙ v).starProjection w₀‖ ^ 2 := by
        positivity
      nlinarith [sq_nonneg ‖(ℝ ∙ v).starProjection w₀‖]
    have h2 : ‖w₀ - (ℝ ∙ v).starProjection w₀‖ ^ 2 = 0 := by
      rw [h1, zero_add] at hinner
      have hsq : curvatureSine (1 * ‖v‖ ^ 2) 1 ^ 2 ≠ 0 := pow_ne_zero 2 hspos.ne'
      exact (mul_eq_zero.mp hinner.symm).resolve_left hsq
    have hp0 : (ℝ ∙ v).starProjection w₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hq0 : w₀ - (ℝ ∙ v).starProjection w₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    rw [hp0, sub_zero] at hq0
    exact hq0
  have heq : finrank ℝ (TangentSpace 𝓘(ℝ, TangentSpace (𝓡 n) q₀) v) =
      finrank ℝ (TangentSpace (𝓡 n) (riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀ v)) := by
    rw [finrank_tangentSpace, finrank_tangentSpace, finrank_tangentSpace]
  have hbij : Bijective (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) q₀) (𝓡 n)
      (riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀) v).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq |>.mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, rfl⟩

/-- The smooth diffeomorphism `B(0, π) ≃ Sⁿ \ {-q₀}` given by the round-sphere exponential map. -/
private def sphereExpBallDiffeomorph (q₀ : sphere (0 : E₀) 1) :
    tangentBallPi (n := n) q₀ ≃ₘ^∞⟮𝓘(ℝ, TangentSpace (𝓡 n) q₀), 𝓡 n⟯
      sphereComplNeg q₀ := by
  have hfin : FiniteDimensional ℝ E₀ := .of_fact_finrank_eq_succ n
  let f : tangentBallPi (n := n) q₀ → sphereComplNeg q₀ := fun v ↦
    ⟨riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀ v.val,
      riemannianExp_sphere_ne_neg q₀ (mem_ball_zero_iff.mp v.property)⟩
  have hexp : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) q₀) (𝓡 n) ∞
      (riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀) := by
    rw [← contMDiffOn_univ,
      ← expDomain_eq_univ_of_compactSpace (I := 𝓡 n) (M := sphere (0 : E₀) 1) q₀]
    exact contMDiffOn_riemannianExp q₀
  have hf_smooth : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) q₀) (𝓡 n) ∞ f := by
    have hval : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) q₀) (𝓡 n) ∞ (Subtype.val ∘ f) :=
      hexp.comp contMDiff_subtypeVal
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff (sphereComplNeg q₀) f).mp hval
  have hf_inv : ∀ v : tangentBallPi (n := n) q₀,
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) q₀) (𝓡 n) f v).IsInvertible := by
    intro v
    have hcomp : Subtype.val ∘ f =
        (riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀) ∘ Subtype.val := rfl
    have hexp_diff : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 n) q₀) (𝓡 n)
        (riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀) v.val :=
      hexp.mdifferentiableAt (by simp)
    have h1 := mfderiv_comp v ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp))
      (hf_smooth.mdifferentiableAt (by simp))
    have h2 := mfderiv_comp v hexp_diff
      ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp))
    rw [hcomp] at h1
    have hEq := h1.symm.trans h2
    rw [Manifold.mfderiv_subtype_val, Manifold.mfderiv_subtype_val] at hEq
    obtain ⟨A, hA⟩ := isInvertible_mfderiv_riemannianExp_sphere q₀ (mem_ball_zero_iff.mp v.property)
    refine ⟨((Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, TangentSpace (𝓡 n) q₀)) v).trans A).trans
      (Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) (f v)).symm, ?_⟩
    ext u
    apply (Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) (f v)).injective
    have hu := DFunLike.congr_fun hEq u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply] at hu ⊢
    rw [hu, ← hA]; rfl
  have hf_bij : Bijective f := by
    refine ⟨fun v₁ v₂ h ↦ Subtype.ext <|
      riemannianExp_sphere_injOn_ball q₀ v₁.property v₂.property
          (congrArg Subtype.val h), fun y ↦ ?_⟩
    obtain ⟨v, hv, hvy⟩ := riemannianExp_sphere_surjOn_compl_neg (n := n) q₀ y.property
    exact ⟨⟨v, hv⟩, Subtype.ext hvy⟩
  exact (isLocalDiffeomorph_of_mfderiv_eq hf_smooth
    (WithTop.coe_le_coe.mpr le_top) hf_inv).diffeomorphOfBijective hf_bij

private theorem sphereExpBallDiffeomorph_apply (q₀ : sphere (0 : E₀) 1)
    (v : tangentBallPi (n := n) q₀) :
    ((sphereExpBallDiffeomorph (n := n) q₀ v : sphereComplNeg q₀) : sphere (0 : E₀) 1) =
      riemannianExp (𝓡 n) (sphere (0 : E₀) 1) q₀ v.val := by
  dsimp only [sphereExpBallDiffeomorph]
  exact congrArg Subtype.val (congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _) v)

private theorem sphereExpBallDiffeomorph_symm_self (q₀ : sphere (0 : E₀) 1) :
    ((sphereExpBallDiffeomorph (n := n) q₀).symm
      ⟨q₀, (ne_neg_of_mem_unit_sphere ℝ q₀)⟩ : tangentBallPi (n := n) q₀).val = 0 := by
  have h0 : sphereExpBallDiffeomorph (n := n) q₀ ⟨0, by simp [Real.pi_pos]⟩ =
      ⟨q₀, ne_neg_of_mem_unit_sphere ℝ q₀⟩ := by
    apply Subtype.ext
    simpa only [sphereExpBallDiffeomorph_apply] using riemannianExp_zero (I := 𝓡 n) q₀
  have h := congrArg (fun z : tangentBallPi (n := n) q₀ ↦ z.val)
    ((sphereExpBallDiffeomorph (n := n) q₀).symm_apply_eq.mpr h0.symm)
  exact h

end SphereExpDiffeo

/-! ### 3. Local Isometric Developing Charts and Global Killing–Hopf Covering -/

section KillingHopf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [CompactSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private theorem mfderiv_clm_comp
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (L : E₁ →L[ℝ] E₂) (f : N → E₁) (y : N)
    (hf : MDifferentiableAt J 𝓘(ℝ, E₁) f y) :
    mfderiv J 𝓘(ℝ, E₂) (L ∘ f) y = L.comp (mfderiv J 𝓘(ℝ, E₁) f y) :=
  (L.hasMFDerivAt.comp y hf.hasMFDerivAt).mfderiv

private theorem mfderiv_apply_of_eq
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {f g : M₁ → M₂} (h : f = g) (x : M₁) (v : TangentSpace I₁ x) :
    (mfderiv I₁ I₂ f x v : E₂) = (mfderiv I₁ I₂ g x v : E₂) := by
  subst h; rfl

private theorem inner_mfderiv_riemannianExp_eq_of_constCurv
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁] [CompactSpace M₁]
    [IsManifold I₁ ∞ M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    (hK₁ : (leviCivitaConnection I₁ M₁).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I₁) 1)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 1)
    (q₀ : M₁) (x₀ : M) (A : TangentSpace I₁ q₀ ≃ₗᵢ[ℝ] TangentSpace I x₀)
    (v u' w' : TangentSpace I₁ q₀) :
    ⟪mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (A v) (A u'),
      mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (A v) (A w')⟫_ℝ =
    ⟪mfderiv 𝓘(ℝ, TangentSpace I₁ q₀) I₁ (riemannianExp I₁ M₁ q₀) v u',
      mfderiv 𝓘(ℝ, TangentSpace I₁ q₀) I₁ (riemannianExp I₁ M₁ q₀) v w'⟫_ℝ := by
  have hM := inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt (I := I) (M := M)
    (p := x₀) (v := A v) (κ := 1)
    (by rw [expDomain_eq_univ_of_compactSpace]; exact mem_univ _)
    (fun _ _ ↦ hK.hasSectionalCurvatureAt _) (A u') (A w')
  have hS := inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt (I := I₁) (M := M₁)
    (p := q₀) (v := v) (κ := 1)
    (by rw [expDomain_eq_univ_of_compactSpace]; exact mem_univ _)
    (fun _ _ ↦ hK₁.hasSectionalCurvatureAt _) u' w'
  have hproj (z : TangentSpace I₁ q₀) :
      (ℝ ∙ A v).starProjection (A z) = A ((ℝ ∙ v).starProjection z) := by
    simp only [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq,
      LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map, map_smul]
  rw [hM, hproj u', hproj w', ← map_sub A, ← map_sub A,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.norm_map, ← hS]

/-- Abstract developing-map construction: if `Φ : B ≃ₘ^∞ U` is an exponential diffeomorphism on
a compact constant-curvature-`1` manifold `M₁`, then `exp_{x₀} ∘ A ∘ Φ⁻¹ : U → M` is a local
Riemannian isometry into any compact constant-curvature-`1` manifold `M`. -/
private theorem exists_localIsometry_of_expDiffeomorph
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁] [CompactSpace M₁]
    [IsManifold I₁ ∞ M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    (hK₁ : (leviCivitaConnection I₁ M₁).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I₁) 1)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 1)
    (q₀ : M₁) {B : Opens (TangentSpace I₁ q₀)} {U : Opens M₁} (hq₀ : q₀ ∈ U)
    (Φ : Diffeomorph 𝓘(ℝ, TangentSpace I₁ q₀) I₁ B U ∞)
    (hΦ_apply : ∀ z : B, (Φ z).val = riemannianExp I₁ M₁ q₀ z.val)
    (hΦ_symm0 : (Φ.symm ⟨q₀, hq₀⟩).val = 0)
    (x₀ : M) (A : TangentSpace I₁ q₀ ≃ₗᵢ[ℝ] TangentSpace I x₀) :
    ∃ p : U → M,
      IsLocalRiemannianIsometry I₁ I p ∧
      p ⟨q₀, hq₀⟩ = x₀ ∧
      ∀ u : TangentSpace I₁ (⟨q₀, hq₀⟩ : U),
        mfderiv I₁ I p ⟨q₀, hq₀⟩ u =
          A (Manifold.tangentSpaceOpenEquiv (I := I₁) ⟨q₀, hq₀⟩ u) := by
  let A_clm : TangentSpace I₁ q₀ →L[ℝ] TangentSpace I x₀ :=
    A.toContinuousLinearEquiv.toContinuousLinearMap
  let gA : U → TangentSpace I x₀ := fun y ↦ A (Φ.symm y).val
  let p : U → M := riemannianExp I M x₀ ∘ gA
  have hgA_eq : gA = (A_clm : TangentSpace I₁ q₀ → TangentSpace I x₀) ∘
      ((Subtype.val : B → TangentSpace I₁ q₀) ∘ Φ.symm) := rfl
  have hexpM : ContMDiff 𝓘(ℝ, TangentSpace I x₀) I ∞ (riemannianExp I M x₀) := by
    rw [← contMDiffOn_univ, ← expDomain_eq_univ_of_compactSpace (I := I) (M := M) x₀]
    exact contMDiffOn_riemannianExp x₀
  have hexpS : ContMDiff 𝓘(ℝ, TangentSpace I₁ q₀) I₁ ∞ (riemannianExp I₁ M₁ q₀) := by
    rw [← contMDiffOn_univ, ← expDomain_eq_univ_of_compactSpace (I := I₁) (M := M₁) q₀]
    exact contMDiffOn_riemannianExp q₀
  have hvalΦ : ContMDiff I₁ 𝓘(ℝ, TangentSpace I₁ q₀) ∞
      ((Subtype.val : B → TangentSpace I₁ q₀) ∘ Φ.symm) :=
    (contMDiff_subtypeVal (n := ∞)).comp Φ.symm.contMDiff
  have hgA_smooth : ContMDiff I₁ 𝓘(ℝ, TangentSpace I x₀) ∞ gA := by
    rw [hgA_eq]
    exact (A_clm.contDiff (n := ∞)).contMDiff.comp hvalΦ
  have hp_smooth : ContMDiff I₁ I ∞ p := hexpM.comp hgA_smooth
  have hdp_eq (y : U) (u : TangentSpace I₁ y) :
      mfderiv I₁ I p y u =
        mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (A (Φ.symm y).val)
          (A (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, TangentSpace I₁ q₀)) (Φ.symm y)
            (mfderiv I₁ 𝓘(ℝ, TangentSpace I₁ q₀) Φ.symm y u))) := by
    have h1 := mfderiv_comp_apply y
      (hexpM.mdifferentiableAt (by simp)) (hgA_smooth.mdifferentiableAt (by simp)) u
    have h2 := mfderiv_clm_comp A_clm ((Subtype.val : B → TangentSpace I₁ q₀) ∘ Φ.symm) y
      (hvalΦ.mdifferentiableAt (by simp))
    have h3 := mfderiv_comp y
      ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp))
      (Φ.symm.contMDiff.mdifferentiableAt (by simp))
    rw [Manifold.mfderiv_subtype_val] at h3
    have h2' : mfderiv I₁ 𝓘(ℝ, TangentSpace I x₀) gA y u =
        A (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, TangentSpace I₁ q₀)) (Φ.symm y)
          (mfderiv I₁ 𝓘(ℝ, TangentSpace I₁ q₀) Φ.symm y u)) := by
      exact (DFunLike.congr_fun h2 u).trans (congrArg A_clm (DFunLike.congr_fun h3 u))
    exact h1.trans (congrArg _ h2')
  have hdS_eq (y : U) (u : TangentSpace I₁ y) :
      (Manifold.tangentSpaceOpenEquiv (I := I₁) y u : E₁) =
        (mfderiv 𝓘(ℝ, TangentSpace I₁ q₀) I₁ (riemannianExp I₁ M₁ q₀) (Φ.symm y).val
          (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, TangentSpace I₁ q₀)) (Φ.symm y)
            (mfderiv I₁ 𝓘(ℝ, TangentSpace I₁ q₀) Φ.symm y u)) : E₁) := by
    have hcomp2 : (Subtype.val : U → M₁) ∘ Φ = riemannianExp I₁ M₁ q₀ ∘ Subtype.val :=
      funext hΦ_apply
    let w := mfderiv I₁ 𝓘(ℝ, TangentSpace I₁ q₀) Φ.symm y u
    have h1 := mfderiv_comp_apply (Φ.symm y)
      ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (by simp)) w
    have h2 := mfderiv_comp_apply (Φ.symm y)
      (hexpS.mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp)) w
    have h12 := mfderiv_apply_of_eq (I₁ := 𝓘(ℝ, TangentSpace I₁ q₀)) (I₂ := I₁)
      hcomp2 (Φ.symm y) w
    have hΦu : (mfderiv 𝓘(ℝ, TangentSpace I₁ q₀) I₁ Φ (Φ.symm y) w : E₁) = (u : E₁) := by
      have ha := mfderiv_comp_apply (I := I₁) (I' := 𝓘(ℝ, TangentSpace I₁ q₀)) (I'' := I₁) y
        (Φ.contMDiff.mdifferentiableAt (by simp))
        (Φ.symm.contMDiff.mdifferentiableAt (by simp)) u
      have hb := mfderiv_apply_of_eq (I₁ := I₁) (I₂ := I₁)
        (funext Φ.apply_symm_apply : (Φ : B → U) ∘ Φ.symm = id) y u
      rw [mfderiv_id] at hb
      exact ha.symm.trans hb
    have h4 : (mfderiv I₁ I₁ (Subtype.val : U → M₁) (Φ (Φ.symm y))
          (mfderiv 𝓘(ℝ, TangentSpace I₁ q₀) I₁ Φ (Φ.symm y) w) : E₁) =
        (mfderiv 𝓘(ℝ, TangentSpace I₁ q₀) I₁ (riemannianExp I₁ M₁ q₀) (Φ.symm y).val
          (mfderiv 𝓘(ℝ, TangentSpace I₁ q₀) 𝓘(ℝ, TangentSpace I₁ q₀)
            (Subtype.val : B → TangentSpace I₁ q₀) (Φ.symm y) w) : E₁) :=
      h1.symm.trans (h12.trans h2)
    rw [Manifold.mfderiv_subtype_val, Manifold.mfderiv_subtype_val] at h4
    rw [ContinuousLinearEquiv.coe_coe, Manifold.tangentSpaceOpenEquiv_apply] at h4
    rw [Manifold.tangentSpaceOpenEquiv_apply]
    exact hΦu.symm.trans h4
  have hinner_eq (y : U) (u w : TangentSpace I₁ y) :
      ⟪mfderiv I₁ I p y u, mfderiv I₁ I p y w⟫_ℝ = ⟪u, w⟫_ℝ := by
    let v : TangentSpace I₁ q₀ := (Φ.symm y).val
    let u' : TangentSpace I₁ q₀ :=
      Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, TangentSpace I₁ q₀)) (Φ.symm y)
        (mfderiv I₁ 𝓘(ℝ, TangentSpace I₁ q₀) Φ.symm y u)
    let w' : TangentSpace I₁ q₀ :=
      Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, TangentSpace I₁ q₀)) (Φ.symm y)
        (mfderiv I₁ 𝓘(ℝ, TangentSpace I₁ q₀) Φ.symm y w)
    have hstep1 : ⟪mfderiv I₁ I p y u, mfderiv I₁ I p y w⟫_ℝ =
        ⟪mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (A v) (A u'),
          mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (A v) (A w')⟫_ℝ :=
      congrArg₂ (⟪·, ·⟫_ℝ) (hdp_eq y u) (hdp_eq y w)
    have hstep2 := inner_mfderiv_riemannianExp_eq_of_constCurv hK₁ hK q₀ x₀ A v u' w'
    have hstep3 :
        ⟪mfderiv 𝓘(ℝ, TangentSpace I₁ q₀) I₁ (riemannianExp I₁ M₁ q₀) v u',
          mfderiv 𝓘(ℝ, TangentSpace I₁ q₀) I₁ (riemannianExp I₁ M₁ q₀) v w'⟫_ℝ =
        ⟪Manifold.tangentSpaceOpenEquiv (I := I₁) y u,
          Manifold.tangentSpaceOpenEquiv (I := I₁) y w⟫_ℝ := by
      have heq_y : riemannianExp I₁ M₁ q₀ v = y.val := by
        simpa only [v, hΦ_apply] using congrArg Subtype.val (Φ.apply_symm_apply y)
      have hinner_eq_pt :
          ∀ a b : TangentSpace I₁ (riemannianExp I₁ M₁ q₀ v),
          ∀ a' b' : TangentSpace I₁ y.val,
            (a : E₁) = a' → (b : E₁) = b' → ⟪a, b⟫_ℝ = ⟪a', b'⟫_ℝ := by
        intro a b a' b' ha hb
        generalize hq : riemannianExp I₁ M₁ q₀ v = q at a b ha hb heq_y
        subst heq_y
        rw [show a = a' from ha, show b = b' from hb]
      exact hinner_eq_pt _ _ _ _ (hdS_eq y u).symm (hdS_eq y w).symm
    exact hstep1.trans (hstep2.trans (hstep3.trans
      (Manifold.inner_tangentSpace_open (I := I₁) U y u w).symm))
  refine ⟨p, ?_, ?_, ?_⟩
  · refine ⟨hp_smooth, fun y ↦ ?_, hinner_eq⟩
    have hinj : Injective (mfderiv I₁ I p y) := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h0 := hinner_eq y u u
      rw [hu, inner_zero_left] at h0
      exact inner_self_eq_zero.mp h0.symm
    have hdim : finrank ℝ (TangentSpace I₁ y) = finrank ℝ (TangentSpace I (p y)) := by
      have hA := A.toLinearEquiv.finrank_eq
      rw [finrank_tangentSpace, finrank_tangentSpace] at hA ⊢
      exact hA
    have hbij : Bijective (mfderiv I₁ I p y).toLinearMap :=
      ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim |>.mp hinj⟩
    exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, rfl⟩
  · change riemannianExp I M x₀ (A (Φ.symm ⟨q₀, hq₀⟩).val) = x₀
    rw [hΦ_symm0, map_zero, riemannianExp_zero]
  · intro u
    have hdp := hdp_eq ⟨q₀, hq₀⟩ u
    have hdS := hdS_eq ⟨q₀, hq₀⟩ u
    rw [hΦ_symm0, map_zero, mfderiv_riemannianExp_zero (I := I) (M := M) x₀] at hdp
    rw [hΦ_symm0, mfderiv_riemannianExp_zero (I := I₁) (M := M₁) q₀] at hdS
    have hdS' : Manifold.tangentSpaceOpenEquiv (I := I₁) ⟨q₀, hq₀⟩ u =
        Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, TangentSpace I₁ q₀)) (Φ.symm ⟨q₀, hq₀⟩)
          (mfderiv I₁ 𝓘(ℝ, TangentSpace I₁ q₀) Φ.symm ⟨q₀, hq₀⟩ u) := hdS
    exact hdp.trans (congrArg A hdS'.symm)

/-- Given a compact manifold `M` of constant sectional curvature `1` and dimension `n`,
a basepoint `q₀ ∈ Sⁿ`, a target point `x₀ ∈ M`, and a linear isometry `A : T_{q₀} Sⁿ ≃ₗᵢ T_{x₀} M`,
the developing map `exp_{x₀} ∘ A ∘ (exp_{q₀}|_{B(0,π)})⁻¹ : Sⁿ \ {-q₀} → M` is a local Riemannian
isometry sending `q₀` to `x₀` with differential `A`. -/
private theorem exists_localIsometry_sphereComplNeg {n : ℕ}
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 1)
    (q₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (x₀ : M)
    (A : TangentSpace (𝓡 n) q₀ ≃ₗᵢ[ℝ] TangentSpace I x₀) :
    ∃ p : sphereComplNeg q₀ → M,
      IsLocalRiemannianIsometry (𝓡 n) I p ∧
      p ⟨q₀, ne_neg_of_mem_unit_sphere ℝ q₀⟩ = x₀ ∧
      ∀ u : TangentSpace (𝓡 n) (⟨q₀, ne_neg_of_mem_unit_sphere ℝ q₀⟩ :
          sphereComplNeg q₀),
        mfderiv (𝓡 n) I p ⟨q₀, ne_neg_of_mem_unit_sphere ℝ q₀⟩ u =
          A (Manifold.tangentSpaceOpenEquiv (I := 𝓡 n)
            ⟨q₀, ne_neg_of_mem_unit_sphere ℝ q₀⟩ u) :=
  exists_localIsometry_of_expDiffeomorph
    (hasConstantSectionalCurvature_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n))
    hK q₀ (ne_neg_of_mem_unit_sphere ℝ q₀) (sphereExpBallDiffeomorph (n := n) q₀)
    (sphereExpBallDiffeomorph_apply (n := n) q₀)
    (sphereExpBallDiffeomorph_symm_self (n := n) q₀) x₀ A

private theorem isConnected_compl_two_points_sphere {n : ℕ} (hn : 2 ≤ n)
    (a b : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hab : a ≠ b) :
    IsConnected ({a}ᶜ ∩ {b}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  let e := stereographic' n a
  have hb_src : b ∈ e.source := by
    simp only [e, stereographic'_source, mem_compl_singleton_iff]
    exact hab.symm
  have himg : e.symm '' ({e b}ᶜ : Set (EuclideanSpace ℝ (Fin n))) = {a}ᶜ ∩ {b}ᶜ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hsrc : e.symm z ∈ e.source := e.map_target (by simp [e])
      refine ⟨by simpa only [e, stereographic'_source] using hsrc, fun hxb ↦ hz ?_⟩
      change e.symm z = b at hxb
      rw [← hxb, e.right_inv (by simp [e])]
      exact mem_singleton z
    · rintro ⟨hxa, hxb⟩
      have hx_src : x ∈ e.source := by simpa only [e, stereographic'_source] using hxa
      refine ⟨e x, fun hex ↦ hxb ?_, e.left_inv hx_src⟩
      change x = b
      rw [← e.left_inv hx_src, ← e.left_inv hb_src, hex]
  rw [← himg]
  have hconn : IsConnected ({e b}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    isConnected_compl_singleton_of_one_lt_rank
      (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < n))
      (e b)
  exact hconn.image e.symm (e.continuousOn_invFun.mono (by simp [e]))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- If a map `p : N → M` agrees on an open submanifold `U ⊆ N` with a local Riemannian isometry
`q : U → M`, then `p` is smooth with invertible isometric differential at every point of `U`. -/
private theorem isLocalRiemannianIsometryAt_of_restrictOpen
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {p : N → M} {U : Opens N} {q : U → M}
    (hq_isom : IsLocalRiemannianIsometry J I q)
    (heq : ∀ z : U, p z.val = q z) (y : N) (hy : y ∈ U) :
    ContMDiffAt J I ∞ p y ∧ (mfderiv J I p y).IsInvertible ∧
    ∀ v w : TangentSpace J y,
      ⟪mfderiv J I p y v, mfderiv J I p y w⟫_ℝ = ⟪v, w⟫_ℝ := by
  have hq_eq : q = p ∘ (Subtype.val : U → N) := (funext heq).symm
  subst hq_eq
  let yU : U := ⟨y, hy⟩
  have hp_sm : ContMDiffAt J I ∞ p y :=
    (contMDiffAt_subtype_iff (U := U) (f := p) (x := yU)).mp hq_isom.contMDiff.contMDiffAt
  have hmf := mfderiv_comp yU (hp_sm.mdifferentiableAt (by simp))
    ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_subtype_val] at hmf
  have hmf_p : mfderiv J I p y =
      (mfderiv J I (p ∘ (Subtype.val : U → N)) yU).comp
        (Manifold.tangentSpaceOpenEquiv (I := J) yU).symm.toContinuousLinearMap := by
    ext v
    have hv := DFunLike.congr_fun hmf
      ((Manifold.tangentSpaceOpenEquiv (I := J) yU).symm v)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hv ⊢
    exact hv.symm
  refine ⟨hp_sm, ?_, fun v w ↦ ?_⟩
  · rw [hmf_p]
    exact (hq_isom.isInvertible_mfderiv yU).comp
      ⟨(Manifold.tangentSpaceOpenEquiv (I := J) yU).symm, rfl⟩
  · rw [hmf_p]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [hq_isom.inner_mfderiv yU, Manifold.inner_tangentSpace_open (I := J) U yU,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    rfl

omit [CompactSpace M] in
/-- Any local Riemannian isometry `p : Sⁿ → M` (`n ≥ 1`) to a compact connected Hausdorff smooth
manifold `M` is a surjective Riemannian covering whose fibers are the orbits of a finite freely
acting deck subgroup `Γ ≤ Isom(Sⁿ)`. -/
private theorem exists_deck_subgroup_of_sphere_localIsometry [ConnectedSpace M]
    {n : ℕ} (hn : 1 ≤ n)
    {p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M}
    (hp_isom : IsLocalRiemannianIsometry (𝓡 n) I p) :
    ∃ Γ : Subgroup (Isom (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)),
      Finite Γ ∧
      IsCancelSMul Γ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      IsCoveringMap p ∧ Surjective p ∧
      (∀ x y, p x = p y ↔
        MulAction.orbitRel Γ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x y) := by
  let E₀ := EuclideanSpace ℝ (Fin (n + 1))
  let S := sphere (0 : E₀) 1
  let bS := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let q₀ : S := ⟨bS ⟨0, by omega⟩, mem_sphere_zero_iff_norm.mpr (bS.orthonormal.1 ⟨0, by omega⟩)⟩
  have hloc : IsLocalDiffeomorph (𝓡 n) I ∞ p :=
    isLocalDiffeomorph_of_mfderiv_eq hp_isom.contMDiff (WithTop.coe_le_coe.mpr le_top)
      hp_isom.isInvertible_mfderiv
  have hcov : IsCoveringMap p := isLocalHomeomorph_iff_isCoveringMap.mp hloc.isLocalHomeomorph
  have hS_nonempty : Nonempty S := ⟨q₀⟩
  have hsurj : Surjective p := hcov.surjective
  have hS_conn : PreconnectedSpace S :=
    Subtype.preconnectedSpace
      (TauCeti.isConnected_sphere_of_one_le
        (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) hn).isPreconnected
  let Γ : Subgroup (Isom (𝓡 n) S) :=
    { carrier := {γ : Isom (𝓡 n) S | ∀ y, p (γ y) = p y}
      one_mem' := fun y ↦ by rw [RiemannianIsometry.one_apply]
      mul_mem' := fun {γ₁ γ₂} h₁ h₂ y ↦ by
        rw [RiemannianIsometry.mul_apply, h₁, h₂]
      inv_mem' := fun {γ} h y ↦ (h (γ⁻¹ y)).symm.trans (by
        rw [← RiemannianIsometry.mul_apply, mul_inv_cancel, RiemannianIsometry.one_apply]) }
  have hcancel : IsCancelSMul Γ S := by
    refine ⟨fun γ₁ γ₂ y h ↦ ?_⟩
    let g : Isom (𝓡 n) S := γ₂.val⁻¹ * γ₁.val
    have hfix : g y = y := by
      have h' : γ₁.val y = γ₂.val y := h
      dsimp only [g]
      rw [RiemannianIsometry.mul_apply, h', ← RiemannianIsometry.mul_apply, inv_mul_cancel,
        RiemannianIsometry.one_apply]
    have hfix1 : g y = (1 : Isom (𝓡 n) S) y := by
      rw [hfix, RiemannianIsometry.one_apply]
    have hmem : ∀ z, p (g z) = p z := (γ₂⁻¹ * γ₁).property
    have hcomp : p ∘ g = p := funext hmem
    have hmf_one : mfderiv (𝓡 n) (𝓡 n) (1 : Isom (𝓡 n) S) y =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) y) := by
      have h1 : (⇑(1 : Isom (𝓡 n) S) : S → S) = id := funext RiemannianIsometry.one_apply
      rw [h1, mfderiv_id]
    have hmf_eq : mfderiv (𝓡 n) (𝓡 n) g y = mfderiv (𝓡 n) (𝓡 n) (1 : Isom (𝓡 n) S) y := by
      ext v
      apply hp_isom.mfderiv_injective y
      have h1 := mfderiv_comp_apply y (hp_isom.mdifferentiableAt (g y))
        (g.isLocalRiemannianIsometry.mdifferentiableAt y) v
      rw [hcomp] at h1
      have hgy : mfderiv (𝓡 n) I p (g y) (mfderiv (𝓡 n) (𝓡 n) g y v) =
          mfderiv (𝓡 n) I p y (mfderiv (𝓡 n) (𝓡 n) g y v) := by
        generalize (mfderiv (𝓡 n) (𝓡 n) g y v) = w
        rw [hfix]
      rw [← hgy, ← h1, hmf_one]
      rfl
    have heq1 : γ₂.val⁻¹ * γ₁.val = 1 :=
      RiemannianIsometry.ext_of_mfderiv_eq g 1 hfix1 hmf_eq
    exact Subtype.ext (eq_of_inv_mul_eq_one heq1).symm
  have hfib : ∀ x y : S, p x = p y ↔ MulAction.orbitRel Γ S x y := by
    intro x y
    constructor
    · intro hpxy
      obtain ⟨ex, hex⟩ := hp_isom.exists_linearIsometryEquiv_eq_mfderiv x
      obtain ⟨ey, hey⟩ := hp_isom.exists_linearIsometryEquiv_eq_mfderiv y
      have hex' : ∀ u, mfderiv (𝓡 n) I p x u = ex u := fun u ↦ (hex u).symm
      have hey' : ∀ u, mfderiv (𝓡 n) I p y u = ey u := fun u ↦ (hey u).symm
      generalize hzx : p x = zx at ex hex hex' hpxy
      generalize hzy : p y = zy at ey hey hey' hpxy
      subst hpxy
      let e : TangentSpace (𝓡 n) y ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) x := ey.trans ex.symm
      let f : E₀ ≃ₗᵢ[ℝ] E₀ := e.extendSphereTangent
      let γ : Isom (𝓡 n) S := LinearIsometryEquiv.unitSphereIsomHom f
      have hγ_coe : (⇑γ : S → S) = f.unitSphereEquiv := by
        dsimp only [γ]
        rw [LinearIsometryEquiv.unitSphereIsomHom_apply,
          LinearIsometryEquiv.coe_unitSphereRiemannianIsometry]
      have hγy : γ y = x := by
        rw [hγ_coe]
        exact LinearIsometryEquiv.unitSphereEquiv_extendSphereTangent_apply_self e
      have hγ_mf : mfderiv (𝓡 n) (𝓡 n) γ y = e.toContinuousLinearEquiv.toContinuousLinearMap := by
        rw [hγ_coe]
        exact LinearIsometryEquiv.mfderiv_unitSphereEquiv_extendSphereTangent e
      have hcomp_eq : p ∘ γ = p := by
        apply (hp_isom.comp γ.isLocalRiemannianIsometry).eq_of_mfderiv_eq hp_isom
          (show p (γ y) = p y by rw [hγy, hzx, hzy])
        have h1 := mfderiv_comp y (hp_isom.mdifferentiableAt (γ y))
          (γ.isLocalRiemannianIsometry.mdifferentiableAt y)
        rw [h1, hγ_mf]
        ext v
        have h2 : (mfderiv (𝓡 n) I p (γ y) (e v) : E) = (mfderiv (𝓡 n) I p x (e v) : E) := by
          generalize (e v) = w
          rw [hγy]
        have h3 : (mfderiv (𝓡 n) I p x (e v) : E) = (ey v : E) := by
          have := hex' (e v)
          simp only [e, LinearIsometryEquiv.trans_apply,
            LinearIsometryEquiv.apply_symm_apply] at this
          exact this
        exact h2.trans (h3.trans (hey' v).symm)
      refine ⟨⟨γ, fun z ↦ congrFun hcomp_eq z⟩, hγy⟩
    · rintro ⟨⟨γ, hγ⟩, rfl⟩
      exact hγ y
  have hΓfin : Finite Γ := by
    classical
    let F : Set S := p ⁻¹' {p q₀}
    have hF_closed : IsClosed F := isClosed_singleton.preimage hcov.continuous
    have hF_compact : IsCompact F := hF_closed.isCompact
    have hF_finite : F.Finite := by
      have hopen_sing : ∀ z : S, ∃ U : Set S, IsOpen U ∧ (z ∈ F → z ∈ U ∧ U ∩ F = {z}) := by
        intro z
        obtain ⟨e, he_src, he_eq⟩ := hloc.isLocalHomeomorph z
        refine ⟨e.source, e.open_source, fun hz ↦ ⟨he_src, ?_⟩⟩
        ext w
        simp only [mem_inter_iff, mem_singleton_iff]
        constructor
        · rintro ⟨hwU, hwF⟩
          exact e.injOn hwU he_src (by rw [← he_eq]; exact hwF.trans hz.symm)
        · rintro rfl
          exact ⟨he_src, hz⟩
      choose U hUo hUF using hopen_sing
      have hcovF : F ⊆ ⋃ z ∈ F, U z := fun z hz ↦ mem_biUnion hz (hUF z hz).1
      obtain ⟨t, htF, htfin, htcov⟩ :=
        hF_compact.elim_finite_subcover_image (fun z _ ↦ hUo z) hcovF
      refine htfin.subset fun w hw ↦ ?_
      obtain ⟨z, hz, hwU⟩ := mem_iUnion₂.mp (htcov hw)
      have hwz : w ∈ U z ∩ F := ⟨hwU, hw⟩
      rw [(hUF z (htF hz)).2, mem_singleton_iff] at hwz
      rwa [hwz]
    have hinj : Injective (fun γ : Γ ↦ (⟨γ • q₀, γ.property q₀⟩ : F)) := fun γ₁ γ₂ h ↦
      IsCancelSMul.right_cancel γ₁ γ₂ q₀ (congrArg Subtype.val h)
    have : Finite F := hF_finite.to_subtype
    exact Finite.of_injective _ hinj
  exact ⟨Γ, hΓfin, hcancel, hcov, hsurj, hfib⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Positive-curvature Killing–Hopf theorem**: every compact, connected, boundaryless,
Hausdorff smooth `n`-manifold (`2 ≤ n`) carrying a smooth Riemannian metric `g` of constant
curvature `1` admits a surjective Riemannian covering `p : Sⁿ → M` whose fibers are the orbits
of a finite freely acting subgroup `Γ ≤ Isom(Sⁿ)`. -/
theorem exists_spherical_covering_of_isConstantCurvatureTensor [ConnectedSpace M]
    {n : ℕ} (hn : 2 ≤ n) (hdim : finrank ℝ E = n)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : g.IsConstantCurvatureTensor 1) :
    ∃ (Γ : Subgroup (Isom (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
      (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M),
      Finite Γ ∧
      IsCancelSMul Γ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      IsCoveringMap p ∧ Surjective p ∧
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        IsLocalRiemannianIsometry (𝓡 n) I p) ∧
      (∀ x y, p x = p y ↔
        MulAction.orbitRel Γ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x y) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 1 :=
    (leviCivitaConnection I M).hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_inner_sub
      (isMetricCompatible_leviCivitaConnection I) 1 (hg.curvatureTensor_eq g 1)
  let E₀ := EuclideanSpace ℝ (Fin (n + 1))
  let S := sphere (0 : E₀) 1
  -- Pick two orthogonal unit vectors `q₀, q₁ ∈ Sⁿ`.
  let bS := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  let e0 : E₀ := bS i0
  let e1 : E₀ := bS i1
  have he0 : ‖e0‖ = 1 := bS.orthonormal.1 i0
  have he1 : ‖e1‖ = 1 := bS.orthonormal.1 i1
  let q₀ : S := ⟨e0, mem_sphere_zero_iff_norm.mpr he0⟩
  let q₁ : S := ⟨e1, mem_sphere_zero_iff_norm.mpr he1⟩
  have hq1_ne_neg_q0 : q₁ ≠ -q₀ := by
    intro h
    have hval : (q₁ : E₀) = -(q₀ : E₀) := congrArg Subtype.val h
    have h0 := congrArg (fun z : E₀ ↦ ⟪z, e0⟫_ℝ) hval
    have h01 : ⟪e1, e0⟫_ℝ = 0 := bS.orthonormal.2 (by simp [i0, i1])
    have h00 : ⟪e0, e0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he0, one_pow]
    simp only [q₀, q₁, inner_neg_left, h01, h00] at h0
    norm_num at h0
  have hneg_ne : -q₀ ≠ -q₁ := by
    intro h
    have hval : -(q₀ : E₀) = -(q₁ : E₀) := congrArg Subtype.val h
    have h0 := congrArg (fun z : E₀ ↦ ⟪z, e0⟫_ℝ) hval
    have h01 : ⟪e1, e0⟫_ℝ = 0 := bS.orthonormal.2 (by simp [i0, i1])
    have h00 : ⟪e0, e0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he0, one_pow]
    simp only [q₀, q₁, inner_neg_left, h01, h00] at h0
    norm_num at h0
  -- Pick a basepoint `x₀ : M` and a linear isometry `A₀ : T_{q₀} Sⁿ ≃ₗᵢ T_{x₀} M`.
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  have hdim_eq : finrank ℝ (TangentSpace (𝓡 n) q₀) = finrank ℝ (TangentSpace I x₀) := by
    rw [finrank_tangentSpace, finrank_tangentSpace, finrank_euclideanSpace_fin, hdim]
  let A₀ : TangentSpace (𝓡 n) q₀ ≃ₗᵢ[ℝ] TangentSpace I x₀ :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) q₀)).repr.trans
      ((stdOrthonormalBasis ℝ (TangentSpace I x₀)).reindex (finCongr hdim_eq.symm)).repr.symm
  -- Build local isometric chart `p₀ : U₀ → M` centered at `q₀`.
  let U₀ := sphereComplNeg q₀
  let U₁ := sphereComplNeg q₁
  obtain ⟨p₀, hp₀_isom, -, -⟩ := exists_localIsometry_sphereComplNeg (I := I) hK q₀ x₀ A₀
  -- Match `p₁ : U₁ → M` to `p₀` at `q₁ ∈ U₀`.
  let q₁U₀ : U₀ := ⟨q₁, hq1_ne_neg_q0⟩
  let x₁ : M := p₀ q₁U₀
  obtain ⟨e₁, he₁⟩ := hp₀_isom.exists_linearIsometryEquiv_eq_mfderiv q₁U₀
  let A₁ : TangentSpace (𝓡 n) q₁ ≃ₗᵢ[ℝ] TangentSpace I x₁ :=
    (LinearEquiv.isometryOfInner
      (Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) q₁U₀).symm.toLinearEquiv
      fun v w ↦ by
        rw [Manifold.inner_tangentSpace_open (I := 𝓡 n) U₀ q₁U₀,
          ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply]
        rfl).trans e₁
  obtain ⟨p₁, hp₁_isom, hp₁_val, hp₁_deriv⟩ :=
    exists_localIsometry_sphereComplNeg (I := I) hK q₁ x₁ A₁
  -- Show `p₀ = p₁` on the connected overlap `W = U₀ ∩ U₁`.
  let W : Opens S := ⟨{-q₀}ᶜ ∩ {-q₁}ᶜ, isOpen_compl_singleton.inter isOpen_compl_singleton⟩
  have hW_conn : ConnectedSpace W :=
    isConnected_iff_connectedSpace.mp (isConnected_compl_two_points_sphere hn (-q₀) (-q₁) hneg_ne)
  let ι₀ : W → U₀ := fun y ↦ ⟨y.val, y.property.1⟩
  let ι₁ : W → U₁ := fun y ↦ ⟨y.val, y.property.2⟩
  have hagree : ∀ y : W, p₀ (ι₀ y) = p₁ (ι₁ y) := by
    have hf₀ : IsLocalRiemannianIsometry (𝓡 n) I (p₀ ∘ ι₀) :=
      hp₀_isom.comp (IsLocalRiemannianIsometry.inclusion (I := 𝓡 n) (U := W) (V := U₀)
        inter_subset_left)
    have hf₁ : IsLocalRiemannianIsometry (𝓡 n) I (p₁ ∘ ι₁) :=
      hp₁_isom.comp (IsLocalRiemannianIsometry.inclusion (I := 𝓡 n) (U := W) (V := U₁)
        inter_subset_right)
    let q₁W : W := ⟨q₁, hq1_ne_neg_q0, ne_neg_of_mem_unit_sphere ℝ q₁⟩
    have hval : (p₀ ∘ ι₀) q₁W = (p₁ ∘ ι₁) q₁W := hp₁_val.symm
    have hder : mfderiv (𝓡 n) I (p₀ ∘ ι₀) q₁W = mfderiv (𝓡 n) I (p₁ ∘ ι₁) q₁W := by
      ext u
      have hι₀_s : ContMDiff (𝓡 n) (𝓡 n) ∞ ι₀ :=
        (TauCeti.ContMDiff.subtypeVal_comp_iff U₀ ι₀).mp contMDiff_subtypeVal
      have hι₁_s : ContMDiff (𝓡 n) (𝓡 n) ∞ ι₁ :=
        (TauCeti.ContMDiff.subtypeVal_comp_iff U₁ ι₁).mp contMDiff_subtypeVal
      have hd0 := mfderiv_comp_apply q₁W
        (hp₀_isom.contMDiff.mdifferentiableAt (by simp))
        (hι₀_s.mdifferentiableAt (by simp)) u
      have hd1 := mfderiv_comp_apply q₁W
        (hp₁_isom.contMDiff.mdifferentiableAt (by simp))
        (hι₁_s.mdifferentiableAt (by simp)) u
      have hι0_mf : Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) (ι₀ q₁W)
          (mfderiv (𝓡 n) (𝓡 n) ι₀ q₁W u) =
          Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) q₁W u := by
        have hc := mfderiv_comp_apply q₁W
          ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp))
          (hι₀_s.mdifferentiableAt (by simp)) u
        change mfderiv (𝓡 n) (𝓡 n) (Subtype.val : W → S) q₁W u =
          mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U₀ → S) (ι₀ q₁W)
            (mfderiv (𝓡 n) (𝓡 n) ι₀ q₁W u) at hc
        rw [Manifold.mfderiv_subtype_val, Manifold.mfderiv_subtype_val] at hc
        exact hc.symm
      have hι1_mf : Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) (ι₁ q₁W)
          (mfderiv (𝓡 n) (𝓡 n) ι₁ q₁W u) =
          Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) q₁W u := by
        have hc := mfderiv_comp_apply q₁W
          ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp))
          (hι₁_s.mdifferentiableAt (by simp)) u
        change mfderiv (𝓡 n) (𝓡 n) (Subtype.val : W → S) q₁W u =
          mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U₁ → S) (ι₁ q₁W)
            (mfderiv (𝓡 n) (𝓡 n) ι₁ q₁W u) at hc
        rw [Manifold.mfderiv_subtype_val, Manifold.mfderiv_subtype_val] at hc
        exact hc.symm
      have hmid : mfderiv (𝓡 n) I p₀ (ι₀ q₁W) (mfderiv (𝓡 n) (𝓡 n) ι₀ q₁W u) =
          mfderiv (𝓡 n) I p₁ (ι₁ q₁W) (mfderiv (𝓡 n) (𝓡 n) ι₁ q₁W u) := by
        change mfderiv (𝓡 n) I p₀ q₁U₀ (mfderiv (𝓡 n) (𝓡 n) ι₀ q₁W u) =
          mfderiv (𝓡 n) I p₁ ⟨q₁, ne_neg_of_mem_unit_sphere ℝ q₁⟩
            (mfderiv (𝓡 n) (𝓡 n) ι₁ q₁W u)
        rw [hp₁_deriv, hι1_mf, ← hι0_mf]
        simp only [A₁, LinearIsometryEquiv.trans_apply, LinearEquiv.coe_isometryOfInner,
          ContinuousLinearEquiv.coe_toLinearEquiv]
        change mfderiv (𝓡 n) I p₀ q₁U₀ (mfderiv (𝓡 n) (𝓡 n) ι₀ q₁W u) =
          e₁ ((Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) q₁U₀).symm
            (Manifold.tangentSpaceOpenEquiv (I := 𝓡 n) q₁U₀ (mfderiv (𝓡 n) (𝓡 n) ι₀ q₁W u)))
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact (he₁ _).symm
      exact (hd0.trans hmid).trans hd1.symm
    exact congrFun (hf₀.eq_of_mfderiv_eq hf₁ hval hder)
  -- Glue `p₀` and `p₁` into a global map `p : Sⁿ → M`.
  classical
  let p : S → M := fun y ↦
    if h : y ≠ -q₀ then p₀ ⟨y, h⟩
    else p₁ ⟨y, by intro h1; exact hneg_ne ((not_ne_iff.mp h).symm.trans h1)⟩
  have hp_eq_p0 : ∀ y : U₀, p y.val = p₀ y := fun y ↦ by
    dsimp only [p]
    exact dite_eq_left y.property
  have hp_eq_p1 : ∀ y : U₁, p y.val = p₁ y := by
    intro y
    dsimp only [p]
    by_cases h0 : y.val ≠ -q₀
    · rw [dite_eq_left h0]
      exact hagree ⟨y.val, h0, y.property⟩
    · exact dite_eq_right h0
  -- Verify `p : Sⁿ → M` is a global `IsLocalRiemannianIsometry`.
  have hp_isom : IsLocalRiemannianIsometry (𝓡 n) I p := by
    have hall : ∀ y : S,
        ContMDiffAt (𝓡 n) I ∞ p y ∧ (mfderiv (𝓡 n) I p y).IsInvertible ∧
        ∀ v w : TangentSpace (𝓡 n) y,
          ⟪mfderiv (𝓡 n) I p y v, mfderiv (𝓡 n) I p y w⟫_ℝ = ⟪v, w⟫_ℝ := by
      intro y
      by_cases h0 : y ≠ -q₀
      · exact isLocalRiemannianIsometryAt_of_restrictOpen hp₀_isom hp_eq_p0 y h0
      · have h1 : y ≠ -q₁ := fun hy1 ↦ hneg_ne ((not_ne_iff.mp h0).symm.trans hy1)
        exact isLocalRiemannianIsometryAt_of_restrictOpen hp₁_isom hp_eq_p1 y h1
    exact ⟨fun y ↦ (hall y).1, fun y ↦ (hall y).2.1, fun y ↦ (hall y).2.2⟩
  obtain ⟨Γ, hΓfin, hcancel, hcov, hsurj, hfib⟩ :=
    exists_deck_subgroup_of_sphere_localIsometry (by omega) hp_isom
  exact ⟨Γ, p, hΓfin, hcancel, hcov, hsurj, hp_isom, hfib⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **3-dimensional positive Einstein Killing–Hopf theorem**: if a compact, connected,
boundaryless, Hausdorff smooth 3-manifold carries a smooth metric `g` satisfying `Ric_g = c g`
with `c > 0`, then rescaling `g` by `c / 2` gives a smooth metric of constant curvature `1` and a
smooth spherical space form covering `p : S³ → M`. -/
theorem exists_spherical_covering_of_einstein_pos_three [ConnectedSpace M]
    (hdim : finrank ℝ E = 3)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c)
    (hRic : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      ∀ (x : M) (u v : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x u v = c * ⟪u, v⟫_ℝ) :
    ∃ (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      (Γ : Subgroup (Isom (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
      (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      g₁.IsConstantCurvatureTensor 1 ∧ Finite Γ ∧
      IsCancelSMul Γ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      IsCoveringMap p ∧ Surjective p ∧
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩;
        IsLocalRiemannianIsometry (𝓡 3) I p) ∧
      (∀ x y, p x = p y ↔
        MulAction.orbitRel Γ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x y) := by
  have hg_const : g.IsConstantCurvatureTensor (c / 2) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle g
    let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    have ht : (leviCivitaConnection I M).torsion = 0 :=
      (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion
    have hK_pt : ∀ x : M,
        (leviCivitaConnection I M).HasSectionalCurvatureAt hcov x (c / 2) := by
      intro x
      have hdim_x : finrank ℝ (TangentSpace I x) = 3 := by rw [finrank_tangentSpace, hdim]
      have hW : (leviCivitaConnection I M).weylTensor x = 0 :=
        CovariantDerivative.IsMetricCompatible.weylTensor_eq_zero_of_finrank_eq_three
          (cov := leviCivitaConnection I M) hcov x hdim_x
      have hE : (leviCivitaConnection I M).IsEinsteinAt x := by
        rw [(leviCivitaConnection I M).isEinsteinAt_iff_exists_ricciTensor_eq_smul x (by omega)]
        refine ⟨c, ?_⟩
        ext u v
        exact hRic x u v
      have hR : (leviCivitaConnection I M).scalarCurvature x = 3 * c := by
        let b := stdOrthonormalBasis ℝ (TangentSpace I x)
        rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b]
        simp only [hRic x, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdim_x,
          Nat.cast_ofNat]
      have hsec :=
        ((leviCivitaConnection I M).hasSectionalCurvatureAt_iff_weylTensor_eq_zero_and_isEinsteinAt
          hcov ht x (by omega)).mpr ⟨hW, hE⟩
      rwa [hR, hdim_x, show (3 * c) / ((3 : ℕ) * ((3 : ℕ) - 1) : ℝ) = c / 2 by norm_num; ring]
        at hsec
    have hK_glob : (leviCivitaConnection I M).HasConstantSectionalCurvature hcov (c / 2) :=
      ((leviCivitaConnection I M).hasConstantSectionalCurvature_iff hcov (c / 2)).2 hK_pt
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff]
    exact fun x ↦ (hK_glob.hasSectionalCurvatureAt x).curvatureTensor_eq_smul_inner_sub ht
  let g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    g.rescale (fun _ ↦ c / 2) contMDiff_const (fun _ ↦ by positivity)
  have hg₁ : g₁.IsConstantCurvatureTensor 1 := by
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_rescale_const_iff g (by positivity) 1,
      mul_one]
    exact hg_const
  obtain ⟨Γ, p, hΓfin, hcancel, hcov, hsurj, hp_isom, hfib⟩ :=
    exists_spherical_covering_of_isConstantCurvatureTensor (by decide) hdim g₁ hg₁
  exact ⟨g₁, Γ, p, hg₁, hΓfin, hcancel, hcov, hsurj, hp_isom, hfib⟩

end KillingHopf

end Manifold

end TauCeti

end
