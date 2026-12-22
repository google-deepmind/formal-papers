module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.AlongCurve.Acceleration
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Ambient Second Fundamental Form, Mean Curvature, and Closed Minimal Submanifolds

Theory (under standard Lean axioms) of the diagonal ambient second fundamental form and ambient mean
curvature vector
for smooth maps and isometric immersions between finite-dimensional Riemannian manifolds, built on
`TauCeti.Manifold.maximalGeodesic` and `CovariantDerivative.acceleration` for the ambient
Levi-Civita connection.

## Main declarations

- `immersionSecondFundamentalFormDiag`, `immersionMeanCurvature`
  and their `_def`, orthogonality, zero, and constant map API lemmas.
- `immersionSecondFundamentalFormDiag_comp_isometry`,
  `immersionMeanCurvature_comp_isometry`,
  `immersionSecondFundamentalFormDiag_eq_zero_of_reflection`,
  `immersionMeanCurvature_eq_zero_of_reflection`,
  `immersionSecondFundamentalFormDiag_eq_zero_of_reflection_codim_one`,
  `immersionMeanCurvature_eq_zero_of_reflection_codim_one`.
- `immersionSecondFundamentalFormDiag_euclidean`,
  `not_forall_immersionMeanCurvature_eq_zero_euclidean`.
- `IsClosedMinimalSubmanifold`,
  `IsClosedConnectedMinimalSubmanifold` with `_iff`, `_of_isIsometricEmbedding`,
  `.isClosedMinimalSubmanifold`, `.isCompact`, `.isClosed`, `.nonempty`, `.isConnected`,
  `.image_isometry`, and `not_isClosedMinimalSubmanifold_euclidean`.
- `equatorSet`, `isClosedConnectedMinimalSubmanifold_equatorSet`,
  `not_isClosedMinimalSubmanifold_sphere_euclideanSpace`,
  `exists_immersionMeanCurvature_ne_zero_sphere_euclideanSpace`.
-/

public section

universe u

open Bundle CovariantDerivative Filter Function Manifold Metric Set Topology
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

open TauCeti TauCeti.Manifold

namespace PaperLib.Geometry.MinimalSurface

/-! ### 1. Ambient second fundamental form diagonal and mean curvature vector -/

section BasicDefs

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I_N x)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun x : N ↦ TangentSpace I_N x)]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M 2 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
  [IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y)]

/-- The **diagonal ambient second fundamental form** $\mathrm{II}_f(x)(u, u)$ of `f : N → M` at
`x : N` in direction `u ∈ T_x N`: the normal projection onto $(df_x(T_x N))^\perp$ of the ambient
Levi-Civita covariant acceleration at $t = 0$ of $f \circ \gamma_{x, u}$. -/
def immersionSecondFundamentalFormDiag (f : N → M) (x : N) (u : TangentSpace I_N x) :
    TangentSpace I_M (f x) :=
  (LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ.starProjection
    (acceleration (leviCivitaConnection I_M M) (f ∘ maximalGeodesic I_N N x u) 0)

theorem immersionSecondFundamentalFormDiag_def (f : N → M) (x : N) (u : TangentSpace I_N x) :
    immersionSecondFundamentalFormDiag I_N I_M f x u =
      (LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ.starProjection
        (acceleration (leviCivitaConnection I_M M) (f ∘ maximalGeodesic I_N N x u) 0) := by
  rfl

/-- The **ambient mean curvature vector** $H_f(x) \in (df_x(T_x N))^\perp$ of `f : N → M` at
`x : N`, defined as the trace of `immersionSecondFundamentalFormDiag` over the standard
orthonormal basis of $T_x N$. -/
def immersionMeanCurvature (f : N → M) (x : N) : TangentSpace I_M (f x) :=
  ∑ i, immersionSecondFundamentalFormDiag I_N I_M f x
    (stdOrthonormalBasis ℝ (TangentSpace I_N x) i)

theorem immersionMeanCurvature_def (f : N → M) (x : N) :
    immersionMeanCurvature I_N I_M f x =
      ∑ i, immersionSecondFundamentalFormDiag I_N I_M f x
        (stdOrthonormalBasis ℝ (TangentSpace I_N x) i) := by
  rfl

/-- The diagonal ambient second fundamental form lies in the normal space
$(df_x(T_x N))^\perp$. -/
theorem immersionSecondFundamentalFormDiag_mem_orthogonal (f : N → M) (x : N)
    (u : TangentSpace I_N x) :
    immersionSecondFundamentalFormDiag I_N I_M f x u ∈
      (LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ :=
  Submodule.starProjection_apply_mem _ _

/-- The ambient mean curvature vector lies in the normal space $(df_x(T_x N))^\perp$. -/
theorem immersionMeanCurvature_mem_orthogonal (f : N → M) (x : N) :
    immersionMeanCurvature I_N I_M f x ∈
      (LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ := by
  rw [immersionMeanCurvature_def]
  exact Submodule.sum_mem _ fun i _ ↦
    immersionSecondFundamentalFormDiag_mem_orthogonal I_N I_M f x _

@[simp]
theorem inner_immersionSecondFundamentalFormDiag_mfderiv_eq_zero (f : N → M) (x : N)
    (u w : TangentSpace I_N x) :
    inner ℝ (immersionSecondFundamentalFormDiag I_N I_M f x u) (mfderiv I_N I_M f x w) = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ w)
    (immersionSecondFundamentalFormDiag_mem_orthogonal I_N I_M f x u)

@[simp]
theorem inner_immersionMeanCurvature_mfderiv_eq_zero (f : N → M) (x : N)
    (w : TangentSpace I_N x) :
    inner ℝ (immersionMeanCurvature I_N I_M f x) (mfderiv I_N I_M f x w) = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ w)
    (immersionMeanCurvature_mem_orthogonal I_N I_M f x)

@[simp]
theorem immersionSecondFundamentalFormDiag_zero [I_N.Boundaryless] [T2Space N]
    (f : N → M) (x : N) :
    immersionSecondFundamentalFormDiag I_N I_M f x 0 = 0 := by
  rw [immersionSecondFundamentalFormDiag_def]
  have hconst : f ∘ maximalGeodesic I_N N x (0 : TangentSpace I_N x) = fun _ : ℝ ↦ f x :=
    funext fun t ↦ by simp [maximalGeodesic_zero_velocity]
  have hacc :
      acceleration (leviCivitaConnection I_M M)
        (f ∘ maximalGeodesic I_N N x (0 : TangentSpace I_N x)) 0 =
        (0 : TangentSpace I_M (f x)) := by
    rw [hconst]
    exact acceleration_const (leviCivitaConnection I_M M) (f x) (0 : ℝ)
  rw [hacc, map_zero]

@[simp]
theorem immersionSecondFundamentalFormDiag_const (p : M) (x : N) (u : TangentSpace I_N x) :
    immersionSecondFundamentalFormDiag I_N I_M (fun _ : N ↦ p) x u = 0 := by
  rw [immersionSecondFundamentalFormDiag_def]
  change (LinearMap.range (mfderiv I_N I_M (fun _ : N ↦ p) x).toLinearMap)ᗮ.starProjection
    (acceleration (leviCivitaConnection I_M M) (fun _ : ℝ ↦ p) 0) = 0
  rw [acceleration_const, map_zero]

@[simp]
theorem immersionMeanCurvature_const (p : M) (x : N) :
    immersionMeanCurvature I_N I_M (fun _ : N ↦ p) x = 0 := by
  rw [immersionMeanCurvature_def]
  simp [immersionSecondFundamentalFormDiag_const]

end BasicDefs

/-! ### 2. Local Riemannian isometry equivariance and reflection minimality -/

section IsometryAndReflection

private theorem starProjection_orthogonal_map_linearIsometryEquiv
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (K : Submodule ℝ V) (v : V) :
    (K.map e.toLinearMap)ᗮ.starProjection (e v) = e (Kᗮ.starProjection v) := by
  have hdecomp : v = K.starProjection v + Kᗮ.starProjection v :=
    (Submodule.starProjection_add_starProjection_orthogonal v).symm
  have htan : e (K.starProjection v) ∈ K.map e.toLinearMap :=
    ⟨K.starProjection v, Submodule.starProjection_apply_mem K v, rfl⟩
  have hnor : e (Kᗮ.starProjection v) ∈ (K.map e.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨k, hk, rfl⟩
    change inner ℝ (e k) (e (Kᗮ.starProjection v)) = 0
    rw [e.inner_map_map]
    exact Submodule.inner_right_of_mem_orthogonal hk (Submodule.starProjection_apply_mem Kᗮ v)
  conv_lhs => rw [hdecomp, map_add, map_add]
  rw [Submodule.starProjection_orthogonal_apply_eq_zero htan, zero_add,
    Submodule.starProjection_eq_self_iff.mpr hnor]

private theorem starProjection_orthogonal_congr
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {K₁ K₂ : Submodule ℝ W} (hK : K₁ = K₂) (w : W) :
    K₁ᗮ.starProjection w = K₂ᗮ.starProjection w := by
  subst hK
  rfl

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [I_N.Boundaryless] [T2Space N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun x : N ↦ TangentSpace I_N x)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun x : N ↦ TangentSpace I_N x)]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M 2 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
  [IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y)]

section Equivariance

variable {E_M' : Type*} [NormedAddCommGroup E_M'] [NormedSpace ℝ E_M']
  [FiniteDimensional ℝ E_M'] {H_M' : Type*} [TopologicalSpace H_M']
  (I_M' : ModelWithCorners ℝ E_M' H_M') {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H_M' M'] [IsManifold I_M' 2 M']
  [RiemannianBundle (fun z : M' ↦ TangentSpace I_M' z)]
  [IsContMDiffRiemannianBundle I_M' 1 E_M' (fun z : M' ↦ TangentSpace I_M' z)]

/-- **Local Riemannian isometry equivariance of the diagonal second fundamental form.**
If `Φ : M → M'` is a local Riemannian isometry and `f : N → M` is `C^2`, then
$\mathrm{II}_{\Phi \circ f}(x)(u, u) = d\Phi_{f(x)}(\mathrm{II}_f(x)(u, u))$. -/
theorem immersionSecondFundamentalFormDiag_comp_isometry {Φ : M → M'}
    (hΦ : IsLocalRiemannianIsometry I_M I_M' Φ) {f : N → M} (hf : ContMDiff I_N I_M 2 f)
    (x : N) (u : TangentSpace I_N x) :
    immersionSecondFundamentalFormDiag I_N I_M' (Φ ∘ f) x u =
      mfderiv I_M I_M' Φ (f x) (immersionSecondFundamentalFormDiag I_N I_M f x u) := by
  set γ := maximalGeodesic I_N N x u
  set s := geodesicInterval I_N N x u
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I_N 2 γ s :=
    (isGeodesicCurveOnFrom_maximalGeodesic x u).isGeodesicCurveOn.contMDiffOn
  let a : TangentSpace I_M (f x) := acceleration (leviCivitaConnection I_M M) (f ∘ γ) 0
  have hacc_eq :
      mfderiv I_M I_M' Φ (f x) a =
        acceleration (leviCivitaConnection I_M' M') ((Φ ∘ f) ∘ γ) 0 := by
    have haccW := hΦ.mfderiv_accelerationWithin isOpen_geodesicInterval.uniqueDiffOn
      (hf.comp_contMDiffOn hγ) zero_mem_geodesicInterval
    rw [accelerationWithin_of_mem_nhds _ _ hs_nhds,
      accelerationWithin_of_mem_nhds _ _ hs_nhds] at haccW
    have hbase : (f ∘ γ) 0 = f x := by simp [γ]
    rwa [hbase] at haccW
  obtain ⟨e, he⟩ := hΦ.exists_linearIsometryEquiv_eq_mfderiv (f x)
  have hrange : LinearMap.range (mfderiv I_N I_M' (Φ ∘ f) x).toLinearMap =
      (LinearMap.range (mfderiv I_N I_M f x).toLinearMap).map e.toLinearMap := by
    have hcomp : mfderiv I_N I_M' (Φ ∘ f) x =
        (mfderiv I_M I_M' Φ (f x)).comp (mfderiv I_N I_M f x) :=
      mfderiv_comp x (hΦ.mdifferentiableAt (f x)) (hf.mdifferentiable (by norm_num) x)
    ext w
    simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe, hcomp,
      ContinuousLinearMap.comp_apply]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨mfderiv I_N I_M f x v, ⟨v, rfl⟩, ?_⟩,
      fun ⟨_, ⟨v, rfl⟩, hv⟩ ↦ ⟨v, ?_⟩⟩
    · change e (mfderiv I_N I_M f x v) = w; rwa [he]
    · change e (mfderiv I_N I_M f x v) = w at hv; rwa [he] at hv
  rw [immersionSecondFundamentalFormDiag_def, immersionSecondFundamentalFormDiag_def]
  change (LinearMap.range (mfderiv I_N I_M' (Φ ∘ f) x).toLinearMap)ᗮ.starProjection
      (acceleration (leviCivitaConnection I_M' M') ((Φ ∘ f) ∘ γ) 0) =
    mfderiv I_M I_M' Φ (f x) ((LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ.starProjection a)
  rw [← hacc_eq, ← he a, ← he]
  exact (starProjection_orthogonal_congr hrange _).trans
    (starProjection_orthogonal_map_linearIsometryEquiv e _ a)

/-- **Local Riemannian isometry equivariance of the ambient mean curvature vector.**
If `Φ : M → M'` is a local Riemannian isometry and `f : N → M` is `C^2`, then
$H_{\Phi \circ f}(x) = d\Phi_{f(x)}(H_f(x))$. -/
theorem immersionMeanCurvature_comp_isometry {Φ : M → M'}
    (hΦ : IsLocalRiemannianIsometry I_M I_M' Φ) {f : N → M} (hf : ContMDiff I_N I_M 2 f)
    (x : N) :
    immersionMeanCurvature I_N I_M' (Φ ∘ f) x =
      mfderiv I_M I_M' Φ (f x) (immersionMeanCurvature I_N I_M f x) := by
  rw [immersionMeanCurvature_def, immersionMeanCurvature_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    immersionSecondFundamentalFormDiag_comp_isometry I_N I_M I_M' hΦ hf x _

end Equivariance

/-- **Involutive reflection totally-geodesic lemma.** If a local Riemannian isometry `Φ : M → M`
fixes `f : N → M` pointwise and reverses every normal vector in $(df_x(T_x N))^\perp$, then the
diagonal ambient second fundamental form of `f` vanishes at `x` in every direction `u`. -/
theorem immersionSecondFundamentalFormDiag_eq_zero_of_reflection {Φ : M → M}
    (hΦ : IsLocalRiemannianIsometry I_M I_M Φ) {f : N → M} (hf : ContMDiff I_N I_M 2 f)
    (hfix : ∀ y, Φ (f y) = f y) {x : N}
    (hneg : ∀ ν ∈ (LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ,
      mfderiv I_M I_M Φ (f x) ν = -ν)
    (u : TangentSpace I_N x) :
    immersionSecondFundamentalFormDiag I_N I_M f x u = 0 := by
  have heq := immersionSecondFundamentalFormDiag_comp_isometry I_N I_M I_M hΦ hf x u
  rw [show Φ ∘ f = f from funext hfix] at heq
  have hself := heq.trans (hneg _ (immersionSecondFundamentalFormDiag_mem_orthogonal I_N I_M f x u))
  have h2 : (2 : ℝ) • immersionSecondFundamentalFormDiag I_N I_M f x u = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hself
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Involutive reflection minimal lemma.** If a local Riemannian isometry `Φ : M → M` fixes
`f : N → M` pointwise and reverses every normal vector in $(df_x(T_x N))^\perp$, then the ambient
mean curvature vector of `f` vanishes at `x`. -/
theorem immersionMeanCurvature_eq_zero_of_reflection {Φ : M → M}
    (hΦ : IsLocalRiemannianIsometry I_M I_M Φ) {f : N → M} (hf : ContMDiff I_N I_M 2 f)
    (hfix : ∀ y, Φ (f y) = f y) {x : N}
    (hneg : ∀ ν ∈ (LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ,
      mfderiv I_M I_M Φ (f x) ν = -ν) :
    immersionMeanCurvature I_N I_M f x = 0 := by
  rw [immersionMeanCurvature_def]
  exact Finset.sum_eq_zero fun i _ ↦
    immersionSecondFundamentalFormDiag_eq_zero_of_reflection I_N I_M hΦ hf hfix hneg _

/-- **Codimension-one reflection totally-geodesic lemma.** In codimension one
($\dim M = \dim N + 1$), if `mfderiv I_N I_M f x` is injective and a local Riemannian isometry
`Φ : M → M` fixing `f` reverses one nonzero normal vector `ν₀ ∈ (range df_x)ᗮ`, then `dΦ` negates
the entire normal line and the diagonal second fundamental form vanishes at `x`. -/
theorem immersionSecondFundamentalFormDiag_eq_zero_of_reflection_codim_one {Φ : M → M}
    (hΦ : IsLocalRiemannianIsometry I_M I_M Φ) {f : N → M} (hf : ContMDiff I_N I_M 2 f)
    (hfix : ∀ y, Φ (f y) = f y) {x : N}
    (hinj : Injective (mfderiv I_N I_M f x))
    (hcodim : Module.finrank ℝ E_M = Module.finrank ℝ E_N + 1)
    {ν₀ : TangentSpace I_M (f x)}
    (hν₀_mem : ν₀ ∈ (LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ)
    (hν₀_ne : ν₀ ≠ 0) (hν₀_neg : mfderiv I_M I_M Φ (f x) ν₀ = -ν₀)
    (u : TangentSpace I_N x) :
    immersionSecondFundamentalFormDiag I_N I_M f x u = 0 := by
  let K := LinearMap.range (mfderiv I_N I_M f x).toLinearMap
  have hKorth_dim : Module.finrank ℝ Kᗮ = 1 := by
    have hK_dim : Module.finrank ℝ K = Module.finrank ℝ E_N := LinearMap.finrank_range_of_inj hinj
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    change Module.finrank ℝ K + Module.finrank ℝ Kᗮ = Module.finrank ℝ E_M at hsum
    omega
  have htop : (ℝ ∙ (⟨ν₀, hν₀_mem⟩ : Kᗮ)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_singleton (fun h ↦ hν₀_ne (congrArg Subtype.val h)), hKorth_dim]
  refine immersionSecondFundamentalFormDiag_eq_zero_of_reflection I_N I_M hΦ hf hfix
    (fun ν hν ↦ ?_) u
  obtain ⟨c, hc⟩ :=
    Submodule.mem_span_singleton.mp (show (⟨ν, hν⟩ : Kᗮ) ∈ _ by rw [htop]; trivial)
  have hν_eq : ν = c • ν₀ := (congrArg Subtype.val hc).symm
  rw [hν_eq, map_smul]
  exact (congrArg (fun v : TangentSpace I_M (f x) ↦ c • v) hν₀_neg).trans (smul_neg c ν₀)

/-- **Codimension-one reflection minimal lemma.** Under the hypotheses of
`immersionSecondFundamentalFormDiag_eq_zero_of_reflection_codim_one`, the ambient mean curvature
vector of `f` vanishes at `x`. -/
theorem immersionMeanCurvature_eq_zero_of_reflection_codim_one {Φ : M → M}
    (hΦ : IsLocalRiemannianIsometry I_M I_M Φ) {f : N → M} (hf : ContMDiff I_N I_M 2 f)
    (hfix : ∀ y, Φ (f y) = f y) {x : N}
    (hinj : Injective (mfderiv I_N I_M f x))
    (hcodim : Module.finrank ℝ E_M = Module.finrank ℝ E_N + 1)
    {ν₀ : TangentSpace I_M (f x)}
    (hν₀_mem : ν₀ ∈ (LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ)
    (hν₀_ne : ν₀ ≠ 0) (hν₀_neg : mfderiv I_M I_M Φ (f x) ν₀ = -ν₀) :
    immersionMeanCurvature I_N I_M f x = 0 := by
  rw [immersionMeanCurvature_def]
  exact Finset.sum_eq_zero fun i _ ↦
    immersionSecondFundamentalFormDiag_eq_zero_of_reflection_codim_one I_N I_M hΦ hf hfix
      hinj hcodim hν₀_mem hν₀_ne hν₀_neg _

end IsometryAndReflection

/-! ### 3. Euclidean ambient formula and closed-submanifold maximum principle -/

section EuclideanMaximumPrinciple

private theorem deriv_deriv_nonpos_of_isLocalMax {h : ℝ → ℝ} (hmax : IsLocalMax h 0)
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ h t)
    (hdiff2 : DifferentiableAt ℝ (deriv h) 0) :
    deriv (deriv h) 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hslope : Tendsto (fun t : ℝ ↦ (t - 0)⁻¹ • (deriv h t - deriv h 0)) (𝓝[≠] 0)
      (𝓝 (deriv (deriv h) 0)) :=
    hasDerivAt_iff_tendsto_slope.mp hdiff2.hasDerivAt
  have hpos_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < (t - 0)⁻¹ * deriv h t := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds hlt)] with t ht
    simpa [hmax.deriv_eq_zero, smul_eq_mul] using ht
  rw [eventually_nhdsWithin_iff] at hpos_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hmax.and (hdiff.and hpos_ev))
  let t := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_lt : t < δ := half_lt_self hδ_pos
  have hcont : ContinuousOn h (Set.Icc 0 t) := fun r hr ↦
    (hδ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2])).2.1.continuousAt
      |>.continuousWithinAt
  have hderivOn : ∀ r ∈ Set.Ioo 0 t, HasDerivAt h (deriv h r) r := fun r hr ↦
    (hδ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1.le]; linarith [hr.2])).2.1.hasDerivAt
  obtain ⟨c, hc, hslope_c⟩ := exists_hasDerivAt_eq_slope h (deriv h) ht_pos hcont hderivOn
  have hc_pos : 0 < deriv h c := by
    have hmul := (hδ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.1.le]; linarith [hc.2])).2.2
      hc.1.ne'
    rw [sub_zero] at hmul
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hc.1)).mp hmul
  have hht_le : h t ≤ h 0 :=
    (hδ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht_pos.le]; exact ht_lt)).1
  have hslope_nonpos : (h t - h 0) / (t - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hht_le) (by linarith)
  linarith

private theorem acceleration_model_space_eq_deriv_deriv
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {γ : ℝ → F} {s : Set ℝ} (hs_open : IsOpen s) (h0 : (0 : ℝ) ∈ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 2 γ s) :
    acceleration (leviCivitaConnection 𝓘(ℝ, F) F) γ 0 = deriv (deriv γ) 0 := by
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := hs_open.mem_nhds h0
  rw [← accelerationWithin_of_mem_nhds _ _ hs_nhds,
    accelerationWithin_eq_symmL _ _ hs_open.uniqueDiffOn hγ h0
      (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace 𝓘(ℝ, F)) (γ 0))]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp,
    christoffelMap_leviCivita_model_space, zero_apply, add_zero, TangentBundle.symmL_model_space]
  have hderiv_eq : derivWithin γ s =ᶠ[𝓝 (0 : ℝ)] deriv γ :=
    Filter.eventually_of_mem hs_nhds fun _ hr ↦ derivWithin_of_isOpen hs_open hr
  rw [derivWithin_of_isOpen hs_open h0, hderiv_eq.deriv_eq]
  rfl

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [I_N.Boundaryless] [T2Space N]
  [IsManifold I_N ∞ N] [RiemannianBundle (fun x : N ↦ TangentSpace I_N x)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun x : N ↦ TangentSpace I_N x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Euclidean formula for the diagonal ambient second fundamental form.** For a `C^2` map
`f : N → F` into a finite-dimensional real inner product space, $\mathrm{II}_f(x)(u, u)$ is the
normal projection of the Euclidean second derivative $(f \circ \gamma_{x, u})''(0)$. -/
theorem immersionSecondFundamentalFormDiag_euclidean {f : N → F}
    (hf : ContMDiff I_N 𝓘(ℝ, F) 2 f) (x : N) (u : TangentSpace I_N x) :
    immersionSecondFundamentalFormDiag I_N 𝓘(ℝ, F) f x u =
      (LinearMap.range (mfderiv I_N 𝓘(ℝ, F) f x).toLinearMap)ᗮ.starProjection
        (deriv (deriv (f ∘ maximalGeodesic I_N N x u)) 0) := by
  rw [immersionSecondFundamentalFormDiag_def]
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I_N 2
      (maximalGeodesic I_N N x u) (geodesicInterval I_N N x u) :=
    (isGeodesicCurveOnFrom_maximalGeodesic x u).isGeodesicCurveOn.contMDiffOn
  exact congrArg
    (fun v : TangentSpace 𝓘(ℝ, F) (f x) ↦
      (LinearMap.range (mfderiv I_N 𝓘(ℝ, F) f x).toLinearMap)ᗮ.starProjection v)
    (acceleration_model_space_eq_deriv_deriv isOpen_geodesicInterval zero_mem_geodesicInterval
      (hf.comp_contMDiffOn hγ))

/-- **Euclidean closed-submanifold maximum principle.** No compact nonempty boundaryless
positive-dimensional smooth Riemannian manifold admits a `C^2` isometric immersion into a
finite-dimensional real inner product space with identically vanishing ambient mean curvature
vector. -/
theorem not_forall_immersionMeanCurvature_eq_zero_euclidean [CompactSpace N] [Nonempty N]
    (hdim : 1 ≤ Module.finrank ℝ E_N) {f : N → F}
    (hf : IsIsometricImmersion I_N 𝓘(ℝ, F) 2 f) :
    ∃ x₀ : N, immersionMeanCurvature I_N 𝓘(ℝ, F) f x₀ ≠ 0 := by
  let φ : N → ℝ := fun x ↦ (1 / 2 : ℝ) * inner ℝ (f x) (f x)
  have hφ_cont : Continuous φ :=
    continuous_const.mul (hf.contMDiff.continuous.inner hf.contMDiff.continuous)
  obtain ⟨x₀, -, hx₀_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hφ_cont.continuousOn
  have hf2 : ContMDiff I_N 𝓘(ℝ, F) 2 f := hf.contMDiff
  let p₀ : TangentSpace 𝓘(ℝ, F) (f x₀) := f x₀
  have hcurve (u : TangentSpace I_N x₀) :
      inner ℝ (mfderiv I_N 𝓘(ℝ, F) f x₀ u) p₀ = 0 ∧
      inner ℝ
          (deriv (deriv (f ∘ maximalGeodesic I_N N x₀ u)) 0 : TangentSpace 𝓘(ℝ, F) (f x₀)) p₀ +
        ‖u‖ ^ 2 ≤ 0 := by
    set γ := maximalGeodesic I_N N x₀ u
    set s := geodesicInterval I_N N x₀ u
    set c : ℝ → F := f ∘ γ
    have hs_open : IsOpen s := isOpen_geodesicInterval
    have hs_nhds : s ∈ 𝓝 (0 : ℝ) := hs_open.mem_nhds zero_mem_geodesicInterval
    have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x₀ u
    have hc_C2 : ContDiffOn ℝ 2 c s :=
      contMDiffOn_iff_contDiffOn.mp (hf2.comp_contMDiffOn hgeo.isGeodesicCurveOn.contMDiffOn)
    have hc0 : c 0 = f x₀ := by simp [c, γ]
    let v : F := NormedSpace.fromTangentSpace (f x₀) (mfderiv I_N 𝓘(ℝ, F) f x₀ u)
    have hc_deriv0 : HasDerivAt c v 0 := by
      rw [hasDerivAt_iff_hasFDerivAt]
      have hf_md : HasMFDerivAt I_N 𝓘(ℝ, F) f (γ 0) (mfderiv I_N 𝓘(ℝ, F) f x₀) :=
        (maximalGeodesic_zero x₀ u).symm ▸ (hf.mdifferentiableAt (by norm_num) x₀).hasMFDerivAt
      have hfd : HasFDerivAt c
          ((mfderiv I_N 𝓘(ℝ, F) f x₀).comp ((1 : ℝ →L[ℝ] ℝ).smulRight u) : ℝ →L[ℝ] F) 0 :=
        (hf_md.comp 0 (hgeo.hasMFDerivAt_zero hs_nhds)).hasFDerivAt
      have hL : ((mfderiv I_N 𝓘(ℝ, F) f x₀).comp ((1 : ℝ →L[ℝ] ℝ).smulRight u) : ℝ →L[ℝ] F) =
          (1 : ℝ →L[ℝ] ℝ).smulRight v :=
        ContinuousLinearMap.ext fun t ↦ by
          change mfderiv I_N 𝓘(ℝ, F) f x₀ (t • u) = t • mfderiv I_N 𝓘(ℝ, F) f x₀ u
          exact map_smul _ t u
      rwa [hL] at hfd
    have hc_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ c t :=
      Filter.eventually_of_mem hs_nhds fun t ht ↦
        (hc_C2.differentiableOn (by norm_num)).differentiableAt (hs_open.mem_nhds ht)
    have hc'_diff : DifferentiableAt ℝ (deriv c) 0 :=
      (((hc_C2.derivWithin hs_open.uniqueDiffOn (m := 1) (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt hs_nhds).congr_of_eventuallyEq
        (Filter.eventually_of_mem hs_nhds fun _ ht ↦ (derivWithin_of_isOpen hs_open ht).symm)
    let h : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * inner ℝ (c t) (c t)
    have hh_max : IsLocalMax h 0 := Filter.Eventually.of_forall fun t ↦ by
      change (1 / 2 : ℝ) * inner ℝ (c t) (c t) ≤ (1 / 2 : ℝ) * inner ℝ (c 0) (c 0)
      rw [hc0]
      exact hx₀_max (Set.mem_univ (γ t))
    have hh_hasDeriv :
        ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt h (inner ℝ (deriv c t) (c t)) t := by
      filter_upwards [hc_diff_ev] with t ht
      have hd := (ht.hasDerivAt.inner ℝ ht.hasDerivAt).const_mul (1 / 2 : ℝ)
      have hval : (1 / 2 : ℝ) * (inner ℝ (c t) (deriv c t) + inner ℝ (deriv c t) (c t)) =
          inner ℝ (deriv c t) (c t) := by rw [real_inner_comm (c t) (deriv c t)]; ring
      rwa [hval] at hd
    have hh_deriv_ev : deriv h =ᶠ[𝓝 (0 : ℝ)] fun t ↦ inner ℝ (deriv c t) (c t) :=
      hh_hasDeriv.mono fun _ ht ↦ ht.deriv
    have hfirst : inner ℝ (mfderiv I_N 𝓘(ℝ, F) f x₀ u) p₀ = 0 := by
      have hdh0 : deriv h 0 = 0 := hh_max.deriv_eq_zero
      rw [hh_deriv_ev.eq_of_nhds, hc_deriv0.deriv, hc0] at hdh0
      exact hdh0
    have hdh_hasDeriv : HasDerivAt (deriv h)
        (inner ℝ (deriv (deriv c) 0) (c 0) + inner ℝ (deriv c 0) (deriv c 0)) 0 := by
      have hprod := hc'_diff.hasDerivAt.inner ℝ hc_diff_ev.self_of_nhds.hasDerivAt
      rw [add_comm] at hprod
      exact hprod.congr_of_eventuallyEq hh_deriv_ev
    have hsecond_le := deriv_deriv_nonpos_of_isLocalMax hh_max
      (hh_hasDeriv.mono fun _ ht ↦ ht.differentiableAt) hdh_hasDeriv.differentiableAt
    rw [hdh_hasDeriv.deriv, hc0, hc_deriv0.deriv] at hsecond_le
    change inner ℝ (deriv (deriv c) 0 : TangentSpace 𝓘(ℝ, F) (f x₀)) p₀ +
      inner ℝ (mfderiv I_N 𝓘(ℝ, F) f x₀ u) (mfderiv I_N 𝓘(ℝ, F) f x₀ u) ≤ 0 at hsecond_le
    rw [hf.inner_mfderiv x₀ u u, real_inner_self_eq_norm_sq] at hsecond_le
    exact ⟨hfirst, hsecond_le⟩
  have hfx₀_orth : p₀ ∈ (LinearMap.range (mfderiv I_N 𝓘(ℝ, F) f x₀).toLinearMap)ᗮ :=
    Submodule.mem_orthogonal _ _ |>.mpr fun _ ⟨u, hu⟩ ↦ hu ▸ (hcurve u).1
  refine ⟨x₀, fun hH ↦ ?_⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I_N x₀)
  have hsum :
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I_N x₀)),
        (inner ℝ (immersionSecondFundamentalFormDiag I_N 𝓘(ℝ, F) f x₀ (b i)) p₀ + 1) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have h1 : inner ℝ
          (deriv (deriv (f ∘ maximalGeodesic I_N N x₀ (b i))) 0 :
            TangentSpace 𝓘(ℝ, F) (f x₀)) p₀ =
        inner ℝ (immersionSecondFundamentalFormDiag I_N 𝓘(ℝ, F) f x₀ (b i)) p₀ := by
      rw [immersionSecondFundamentalFormDiag_euclidean I_N hf2 x₀ (b i),
        Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hfx₀_orth]
    have h2 := (hcurve (b i)).2
    rwa [b.orthonormal.1 i, one_pow, h1] at h2
  rw [Finset.sum_add_distrib, ← sum_inner, ← immersionMeanCurvature_def, hH, inner_zero_left,
    zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hfin : Module.finrank ℝ (TangentSpace I_N x₀) = Module.finrank ℝ E_N := rfl
  rw [hfin] at hsum
  have hpos : (1 : ℝ) ≤ (Module.finrank ℝ E_N : ℝ) := Nat.one_le_cast.mpr hdim
  linarith

end EuclideanMaximumPrinciple

/-! ### 4. Canonical closed minimal submanifold predicates -/

private theorem isIsometricEmbedding_comp_riemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin k)) X]
    [IsManifold (𝓡 k) ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 k) x)]
    {f : X → M} (hf : IsIsometricEmbedding (𝓡 k) I ∞ f)
    (Φ : RiemannianIsometry I J M N) :
    IsIsometricEmbedding (𝓡 k) J ∞ (Φ ∘ f) := by
  rw [isIsometricEmbedding_iff]
  refine ⟨Φ.toDiffeomorph.isSmoothEmbedding_comp (by simp) hf.isSmoothEmbedding, fun x v w ↦ ?_⟩
  rw [mfderiv_comp_apply x (Φ.mdifferentiableAt (f x)) (hf.contMDiff.mdifferentiableAt (by simp)),
    mfderiv_comp_apply x (Φ.mdifferentiableAt (f x)) (hf.contMDiff.mdifferentiableAt (by simp)),
    Φ.inner_mfderiv, hf.inner_mfderiv]

section ClosedMinimalSubmanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A subset `S : Set M` is a **closed $k$-dimensional minimal submanifold** of `(M, I)` if it is
the image of a compact nonempty Hausdorff smooth $k$-dimensional Riemannian manifold `X` under a
`C^∞` isometric embedding `f : X → M` with identically vanishing ambient mean curvature vector. -/
def IsClosedMinimalSubmanifold (k : ℕ) (S : Set M) : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
    (_ : Nonempty X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) X)
    (_ : IsManifold (𝓡 k) ∞ X)
    (_ : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 k) x))
    (_ : IsContMDiffRiemannianBundle (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun x : X ↦ TangentSpace (𝓡 k) x))
    (f : X → M),
    IsIsometricEmbedding (𝓡 k) I ∞ f ∧ Set.range f = S ∧
      ∀ x : X, immersionMeanCurvature (𝓡 k) I f x = 0

/-- A subset `S : Set M` is a **closed connected $k$-dimensional minimal submanifold** of
`(M, I)` if it is the image of a compact connected nonempty Hausdorff smooth $k$-dimensional
Riemannian manifold `X` under a `C^∞` isometric embedding `f : X → M` with identically vanishing
ambient mean curvature vector. -/
def IsClosedConnectedMinimalSubmanifold (k : ℕ) (S : Set M) : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
    (_ : ConnectedSpace X) (_ : Nonempty X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) X)
    (_ : IsManifold (𝓡 k) ∞ X)
    (_ : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 k) x))
    (_ : IsContMDiffRiemannianBundle (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun x : X ↦ TangentSpace (𝓡 k) x))
    (f : X → M),
    IsIsometricEmbedding (𝓡 k) I ∞ f ∧ Set.range f = S ∧
      ∀ x : X, immersionMeanCurvature (𝓡 k) I f x = 0

variable {I M}

/-- Definitional unfolding of `IsClosedMinimalSubmanifold`. -/
theorem isClosedMinimalSubmanifold_iff {k : ℕ} {S : Set M} :
    IsClosedMinimalSubmanifold I M k S ↔
      ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
        (_ : Nonempty X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) X)
        (_ : IsManifold (𝓡 k) ∞ X)
        (_ : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 k) x))
        (_ : IsContMDiffRiemannianBundle (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
          (fun x : X ↦ TangentSpace (𝓡 k) x))
        (f : X → M),
        IsIsometricEmbedding (𝓡 k) I ∞ f ∧ Set.range f = S ∧
          ∀ x : X, immersionMeanCurvature (𝓡 k) I f x = 0 :=
  Iff.rfl

/-- Definitional unfolding of `IsClosedConnectedMinimalSubmanifold`. -/
theorem isClosedConnectedMinimalSubmanifold_iff {k : ℕ} {S : Set M} :
    IsClosedConnectedMinimalSubmanifold I M k S ↔
      ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
        (_ : ConnectedSpace X) (_ : Nonempty X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) X)
        (_ : IsManifold (𝓡 k) ∞ X)
        (_ : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 k) x))
        (_ : IsContMDiffRiemannianBundle (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
          (fun x : X ↦ TangentSpace (𝓡 k) x))
        (f : X → M),
        IsIsometricEmbedding (𝓡 k) I ∞ f ∧ Set.range f = S ∧
          ∀ x : X, immersionMeanCurvature (𝓡 k) I f x = 0 :=
  Iff.rfl

/-- Constructor for `IsClosedMinimalSubmanifold` from an explicit compact Riemannian manifold `X`
and minimal smooth isometric embedding `f : X → M`. -/
theorem isClosedMinimalSubmanifold_of_isIsometricEmbedding {k : ℕ}
    {X : Type u} [hTop : TopologicalSpace X] [hT2 : T2Space X] [hComp : CompactSpace X]
    [hNe : Nonempty X] [hChart : ChartedSpace (EuclideanSpace ℝ (Fin k)) X]
    [hMan : IsManifold (𝓡 k) ∞ X]
    [hRiem : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 k) x)]
    [hSmooth : IsContMDiffRiemannianBundle (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun x : X ↦ TangentSpace (𝓡 k) x)]
    {f : X → M} {S : Set M}
    (hf : IsIsometricEmbedding (𝓡 k) I ∞ f) (hrange : Set.range f = S)
    (hH : ∀ x : X, immersionMeanCurvature (𝓡 k) I f x = 0) :
    IsClosedMinimalSubmanifold I M k S :=
  ⟨X, hTop, hT2, hComp, hNe, hChart, hMan, hRiem, hSmooth, f, hf, hrange, hH⟩

/-- Constructor for `IsClosedConnectedMinimalSubmanifold` from an explicit compact connected
Riemannian manifold `X` and minimal smooth isometric embedding `f : X → M`. -/
theorem isClosedConnectedMinimalSubmanifold_of_isIsometricEmbedding {k : ℕ}
    {X : Type u} [hTop : TopologicalSpace X] [hT2 : T2Space X] [hComp : CompactSpace X]
    [hConn : ConnectedSpace X] [hNe : Nonempty X]
    [hChart : ChartedSpace (EuclideanSpace ℝ (Fin k)) X] [hMan : IsManifold (𝓡 k) ∞ X]
    [hRiem : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 k) x)]
    [hSmooth : IsContMDiffRiemannianBundle (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun x : X ↦ TangentSpace (𝓡 k) x)]
    {f : X → M} {S : Set M}
    (hf : IsIsometricEmbedding (𝓡 k) I ∞ f) (hrange : Set.range f = S)
    (hH : ∀ x : X, immersionMeanCurvature (𝓡 k) I f x = 0) :
    IsClosedConnectedMinimalSubmanifold I M k S :=
  ⟨X, hTop, hT2, hComp, hConn, hNe, hChart, hMan, hRiem, hSmooth, f, hf, hrange, hH⟩

/-- Every closed connected minimal submanifold is a closed minimal submanifold. -/
theorem IsClosedConnectedMinimalSubmanifold.isClosedMinimalSubmanifold {k : ℕ} {S : Set M}
    (hS : IsClosedConnectedMinimalSubmanifold I M k S) :
    IsClosedMinimalSubmanifold I M k S := by
  rcases hS with ⟨X, hTop, hT2, hComp, _, hNe, hChart, hMan, hRiem, hSmooth, f, hf, hrange, hH⟩
  exact ⟨X, hTop, hT2, hComp, hNe, hChart, hMan, hRiem, hSmooth, f, hf, hrange, hH⟩

/-- Every closed minimal submanifold is compact. -/
theorem IsClosedMinimalSubmanifold.isCompact {k : ℕ} {S : Set M}
    (hS : IsClosedMinimalSubmanifold I M k S) : IsCompact S := by
  rcases hS with ⟨X, _, _, _, _, _, _, _, _, f, hf, rfl, _⟩
  exact isCompact_range hf.contMDiff.continuous

/-- Every closed minimal submanifold in a Hausdorff manifold is closed. -/
theorem IsClosedMinimalSubmanifold.isClosed [T2Space M] {k : ℕ} {S : Set M}
    (hS : IsClosedMinimalSubmanifold I M k S) : IsClosed S :=
  hS.isCompact.isClosed

/-- Every closed minimal submanifold is nonempty. -/
theorem IsClosedMinimalSubmanifold.nonempty {k : ℕ} {S : Set M}
    (hS : IsClosedMinimalSubmanifold I M k S) : S.Nonempty := by
  rcases hS with ⟨X, _, _, _, _, _, _, _, _, f, _, rfl, _⟩
  exact Set.range_nonempty f

/-- Every closed connected minimal submanifold is connected. -/
theorem IsClosedConnectedMinimalSubmanifold.isConnected {k : ℕ} {S : Set M}
    (hS : IsClosedConnectedMinimalSubmanifold I M k S) : IsConnected S := by
  rcases hS with ⟨X, _, _, _, _, _, _, _, _, _, f, hf, rfl, _⟩
  exact isConnected_range hf.contMDiff.continuous

/-- The image of a closed minimal submanifold under a global Riemannian isometry is a closed
minimal submanifold. -/
theorem IsClosedMinimalSubmanifold.image_isometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    {N : Type u} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 E' (fun y : N ↦ TangentSpace J y)]
    {k : ℕ} {S : Set M} (hS : IsClosedMinimalSubmanifold I M k S)
    (Φ : RiemannianIsometry I J M N) :
    IsClosedMinimalSubmanifold J N k (Φ '' S) := by
  rcases hS with ⟨X, hTop, hT2, hComp, hNe, hChart, hMan, hRiem, hSmooth, f, hf, rfl, hH⟩
  refine ⟨X, hTop, hT2, hComp, hNe, hChart, hMan, hRiem, hSmooth, Φ ∘ f,
    isIsometricEmbedding_comp_riemannianIsometry hf Φ, Set.range_comp Φ f, fun x ↦ ?_⟩
  rw [immersionMeanCurvature_comp_isometry (𝓡 k) I J Φ.isLocalRiemannianIsometry
    (hf.contMDiff.of_le (by simp)) x, hH x, map_zero]

/-- The image of a closed connected minimal submanifold under a global Riemannian isometry is a
closed connected minimal submanifold. -/
theorem IsClosedConnectedMinimalSubmanifold.image_isometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    {N : Type u} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 E' (fun y : N ↦ TangentSpace J y)]
    {k : ℕ} {S : Set M} (hS : IsClosedConnectedMinimalSubmanifold I M k S)
    (Φ : RiemannianIsometry I J M N) :
    IsClosedConnectedMinimalSubmanifold J N k (Φ '' S) := by
  rcases hS with ⟨X, hTop, hT2, hComp, hConn, hNe, hChart, hMan, hRiem, hSmooth, f, hf, rfl, hH⟩
  refine ⟨X, hTop, hT2, hComp, hConn, hNe, hChart, hMan, hRiem, hSmooth, Φ ∘ f,
    isIsometricEmbedding_comp_riemannianIsometry hf Φ, Set.range_comp Φ f, fun x ↦ ?_⟩
  rw [immersionMeanCurvature_comp_isometry (𝓡 k) I J Φ.isLocalRiemannianIsometry
    (hf.contMDiff.of_le (by simp)) x, hH x, map_zero]

/-- **Non-existence of closed minimal submanifolds in Euclidean space.** No finite-dimensional
real inner product space contains a closed $k$-dimensional minimal submanifold for $k \ge 1$. -/
theorem not_isClosedMinimalSubmanifold_euclidean
    {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} (hk : 1 ≤ k) (S : Set F) :
    ¬ IsClosedMinimalSubmanifold 𝓘(ℝ, F) F k S := by
  rintro ⟨X, _, _, _, _, _, _, _, _, f, hf, -, hH⟩
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    simpa [finrank_euclideanSpace_fin] using hk
  obtain ⟨x₀, hx₀⟩ :=
    not_forall_immersionMeanCurvature_eq_zero_euclidean (𝓡 k) hdim
      (hf.isIsometricImmersion.of_le (by simp))
  exact hx₀ (hH x₀)

end ClosedMinimalSubmanifold

/-! ### 5. Positive and negative concrete witnesses: equatorial spheres and Euclidean spheres -/

section ConcreteWitnesses

/-- The **equatorial hypersphere** orthogonal to `v` inside the unit sphere
$S^{n+1} \subset \mathbb{R}^{n+2}$. -/
def equatorSet {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 2))) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
  {p | inner ℝ (p : EuclideanSpace ℝ (Fin (n + 2))) v = 0}

@[simp, grind =]
theorem mem_equatorSet_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 2))}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1} :
    p ∈ equatorSet v ↔ inner ℝ (p : EuclideanSpace ℝ (Fin (n + 2))) v = 0 :=
  Iff.rfl

private theorem isIsometricEmbedding_sphere_of_linearIsometry {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) :
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
      fun p ↦ ⟨L (p : EuclideanSpace ℝ (Fin (n + 1))), by
        rw [mem_sphere_zero_iff_norm, L.norm_map, mem_sphere_zero_iff_norm.mp p.property]⟩
    IsIsometricEmbedding (𝓡 n) (𝓡 (n + 1)) ∞ f ∧
      ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (w : TangentSpace (𝓡 n) p),
        mvfderiv (𝓡 (n + 1)) Subtype.val (f p) (mfderiv (𝓡 n) (𝓡 (n + 1)) f p w) =
          L (mvfderiv (𝓡 n) Subtype.val p w) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  intro f
  have hf_cmd : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ f :=
    ((L.toContinuousLinearMap.contDiff.comp_contMDiff contMDiff_coe_sphere).codRestrict_sphere
      (n := n + 1) fun p ↦ (f p).property).of_le le_top
  have hf_mvf (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (w : TangentSpace (𝓡 n) p) :
      mvfderiv (𝓡 (n + 1)) Subtype.val (f p) (mfderiv (𝓡 n) (𝓡 (n + 1)) f p w) =
        L (mvfderiv (𝓡 n) Subtype.val p w) := by
    rw [← mvfderiv_comp_apply p (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero)
      (hf_cmd.mdifferentiableAt (by simp))]
    change mvfderiv (𝓡 n) (L.toContinuousLinearMap ∘ Subtype.val) p w = _
    rw [mvfderiv_comp_hasFDerivAt L.toContinuousLinearMap.hasFDerivAt
      (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero) w]
    rfl
  have hf_iso : IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) ∞ f := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨hf_cmd, fun p w₁ w₂ ↦ ?_⟩
    rw [TauCeti.inner_tangentSpace_sphere, TauCeti.inner_tangentSpace_sphere,
      hf_mvf p w₁, hf_mvf p w₂, L.inner_map_map]
  have hf_inj : Injective f := fun _ _ h ↦ Subtype.ext <|
    L.injective (congrArg Subtype.val h)
  exact ⟨isIsometricEmbedding_of_isIsometricImmersion_of_injective hf_iso hf_inj, hf_mvf⟩

/-- **Positive witness under standard Lean axioms.** For every `n ≥ 1` and every unit vector `v ∈
ℝ^{n+2}`, the
equatorial hypersphere `equatorSet v` is a closed connected `n`-dimensional minimal submanifold of
the round unit sphere `S^{n+1}`. -/
theorem isClosedConnectedMinimalSubmanifold_equatorSet {n : ℕ} (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : ‖v‖ = 1) :
    IsClosedConnectedMinimalSubmanifold (𝓡 (n + 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) n (equatorSet v) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hv_ne : v ≠ 0 := by intro h; simp [h] at hv
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 2))) := (ℝ ∙ v)ᗮ
  have hK_dim : Module.finrank ℝ K = n + 1 := by
    have hspan : Module.finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton hv_ne
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_euclideanSpace_fin] at hsum
    change Module.finrank ℝ (ℝ ∙ v) + Module.finrank ℝ K = n + 2 at hsum
    omega
  let eK : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] K :=
    ((stdOrthonormalBasis ℝ K).reindex (finCongr hK_dim)).repr.symm
  let L : EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
    K.subtypeₗᵢ.comp eK.toLinearIsometry
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
    fun p ↦ ⟨L (p : EuclideanSpace ℝ (Fin (n + 1))), by
      rw [mem_sphere_zero_iff_norm, L.norm_map, mem_sphere_zero_iff_norm.mp p.property]⟩
  obtain ⟨hf_emb, hf_mvf⟩ := isIsometricEmbedding_sphere_of_linearIsometry L
  have hf_range : Set.range f = equatorSet v := by
    ext q
    simp only [Set.mem_range]
    constructor
    · rintro ⟨p, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (eK (p : _)).property
    · intro hq
      have hqK : (q : EuclideanSpace ℝ (Fin (n + 2))) ∈ K :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hq
      let x : EuclideanSpace ℝ (Fin (n + 1)) := eK.symm ⟨(q : _), hqK⟩
      refine ⟨⟨x, by rw [mem_sphere_zero_iff_norm]; simp [x]⟩, Subtype.ext ?_⟩
      change (eK (eK.symm ⟨(q : EuclideanSpace ℝ (Fin (n + 2))), hqK⟩) :
        EuclideanSpace ℝ (Fin (n + 2))) = (q : EuclideanSpace ℝ (Fin (n + 2)))
      simp
  have hconn : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n + 1)
    exact isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 zero_le_one)
  let R := K.reflection
  let Φ := LinearIsometryEquiv.unitSphereRiemannianIsometry (n := n + 1) (k := n + 1) R
  have hΦ_fix (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : Φ (f p) = f p :=
    Subtype.ext <| by
      rw [LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply]
      exact Submodule.reflection_mem_subspace_eq_self (eK (p : _)).property
  have hH (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      immersionMeanCurvature (𝓡 n) (𝓡 (n + 1)) f p = 0 := by
    have hv_orth_fp : v ∈ (ℝ ∙ (f p : EuclideanSpace ℝ (Fin (n + 2))))ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (eK (p : _)).property)
    let ν₀ : TangentSpace (𝓡 (n + 1)) (f p) :=
      (TauCeti.sphereTangentEquiv (f p)).symm ⟨v, hv_orth_fp⟩
    have hν₀_mvf : mvfderiv (𝓡 (n + 1)) Subtype.val (f p) ν₀ = v := by
      have h1 := TauCeti.coe_sphereTangentEquiv_apply (f p) ν₀
      rw [show (TauCeti.sphereTangentEquiv (f p)) ν₀ = ⟨v, hv_orth_fp⟩ from
        LinearIsometryEquiv.apply_symm_apply _ _] at h1
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
        ← h1]
    have hν₀_ne : ν₀ ≠ 0 := fun h0 ↦ hv_ne (by rw [← hν₀_mvf, h0, map_zero])
    have hν₀_mem : ν₀ ∈ (LinearMap.range (mfderiv (𝓡 n) (𝓡 (n + 1)) f p).toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨w, rfl⟩
      change inner ℝ (mfderiv (𝓡 n) (𝓡 (n + 1)) f p w) ν₀ = 0
      rw [TauCeti.inner_tangentSpace_sphere, hf_mvf p w, hν₀_mvf]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp
        (eK (mvfderiv (𝓡 n) Subtype.val p w)).property
    have hν₀_neg : mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) Φ (f p) ν₀ = -ν₀ := by
      apply injective_mvfderiv_subtypeVal_sphere (f p)
      have hstep := LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv
        (n := n + 1) (k := n + 1) R (f p) ν₀
      rw [← LinearIsometryEquiv.coe_unitSphereRiemannianIsometry (n := n + 1) (k := n + 1) R,
        hΦ_fix p, hν₀_mvf] at hstep
      have hRv : R v = -v := Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg
        (Submodule.mem_span_singleton_self v)
      exact hstep.trans (by rw [hRv, map_neg, hν₀_mvf])
    exact immersionMeanCurvature_eq_zero_of_reflection_codim_one (𝓡 n) (𝓡 (n + 1))
      Φ.isLocalRiemannianIsometry (hf_emb.contMDiff.of_le (by simp)) hΦ_fix
      (hf_emb.isIsometricImmersion.mfderiv_injective p) (by simp) hν₀_mem hν₀_ne hν₀_neg
  exact ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, inferInstance, inferInstance,
    inferInstance, hconn, hconn.toNonempty, inferInstance, inferInstance, inferInstance,
    inferInstance, f, hf_emb, hf_range, hH⟩

/-- **Negative witness under standard Lean axioms (predicate form).** For every `n ≥ 1`, the unit
sphere
$S^n \subset \mathbb{R}^{n+1}$ is not a closed minimal submanifold of $\mathbb{R}^{n+1}$. -/
theorem not_isClosedMinimalSubmanifold_sphere_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsClosedMinimalSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) n
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  not_isClosedMinimalSubmanifold_euclidean hn _

/-- **Negative witness under standard Lean axioms (immersion form).** For every `n ≥ 1`, the
canonical isometric
embedding of the round unit sphere $S^n \hookrightarrow \mathbb{R}^{n+1}$ has nonvanishing ambient
mean curvature vector at some point. -/
theorem exists_immersionMeanCurvature_ne_zero_sphere_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      immersionMeanCurvature (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) p ≠ 0 := by
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n + 1)
    exact (isConnected_sphere hrank 0 zero_le_one).nonempty.to_subtype
  exact not_forall_immersionMeanCurvature_eq_zero_euclidean (𝓡 n) hdim
    ((isIsometricEmbedding_coe_sphere_euclideanSpace n).of_le (by simp)).isIsometricImmersion

end ConcreteWitnesses

end PaperLib.Geometry.MinimalSurface

end
