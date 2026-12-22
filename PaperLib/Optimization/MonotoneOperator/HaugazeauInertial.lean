module

public import PaperLib.Geometry.Euclidean.MedialAxis
public import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
public import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
public import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
public import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Scaled Hilbert Spaces, Haugazeau Outer Approximation, and Double-Inertial Convergence

Scaled real inner product and Hilbert spaces `WithScaledInner γ E`, explicit metric projections onto
affine sublevel half-spaces, Haugazeau's outer-approximation projection method onto intersections of
separating cuts with `haugazeauHalfspace`, unconditionally bounded double-inertial extrapolation
(`inertialHat`, `inertialTilde`, `inertialOmega`) with $\ell^2$ residual summability, weak-cluster
upgrading to strong convergence toward `Metric.nearestPointProj S (p 0)`, and nontrivial witnesses.

## Main declarations

- Scaled Hilbert space: `WithScaledInner`, `scaledLinearEquiv`, `withScaledInner_norm`,
  `withScaledInner_norm_sq`, `isUniformEmbedding_toScaled`, `completeSpace_withScaledInner_iff`,
  `withScaledInner_inner`, `scaledCLE`, `withScaledInner_riesz_repr`, `tendsto_toScaled_iff`,
  `tendsto_toWeakSpace_toScaled_iff`.
- Affine sublevel half-spaces: `affineSublevel`, `div_norm_le_norm_sub_of_mem_affineSublevel`,
  `mem_metricProjSet_and_unpSet_affineSublevel`, `nearestPointProj_affineSublevel`,
  `norm_nearestPointProj_affineSublevel_sub_of_nonneg`.
- Haugazeau & double-inertial extrapolation: `haugazeauHalfspace`,
  `nearestPointProj_haugazeauHalfspace_init`, `haugazeau_subset_inter`,
  `haugazeau_norm_sub_init_le_infDist`, `haugazeau_summable_norm_succ_sub_sq`, `inertialHat`,
  `inertialTilde`, `inertialOmega`, `summable_and_tsum_inertialTilde_le_of_norm_sub_sq`,
  `haugazeau_summable_and_tsum_inertialTilde_le`, `haugazeau_tendsto_nearestPointProj`.
- Witnesses: `withScaledInner_norm_ne_norm_witness`, `nearestPointProj_affineSublevel_two_smul`,
  `exists_nontrivial_haugazeau_tendsto_nearestPointProj`,
  `haugazeau_sharpness_without_anchor_bound`, `haugazeau_sharpness_without_weak_cluster`.

## References

* M. Marques Alves, J. E. Navarro Caballero, R. T. Marcavillaca, *An inexact inertial projective
  splitting algorithm with strong convergence*, arXiv:2507.05382 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### 1. Scaled Real Inner-Product and Hilbert Spaces -/

/-- Type wrapper equipping `E` with the scaled real inner product
$\langle x, y \rangle_{\gamma} = \gamma \langle x, y \rangle_E$ and induced norm
$\|x\|_{\gamma} = \sqrt{\gamma}\,\|x\|_E$ for $\gamma > 0$. -/
@[ext] structure WithScaledInner (γ : ℝ) (E : Type*) where
  /-- Wrap an element of `E` into `WithScaledInner γ E`. -/
  toScaled ::
  /-- Extract the underlying element of `E` from `WithScaledInner γ E`. -/
  ofScaled : E

section WithScaledInnerAlgebra
variable {γ : ℝ} {S E : Type*}

@[simp] theorem ofScaled_toScaled (x : E) :
    (WithScaledInner.toScaled x : WithScaledInner γ E).ofScaled = x := rfl

@[simp] theorem toScaled_ofScaled (x : WithScaledInner γ E) :
    WithScaledInner.toScaled x.ofScaled = x := rfl

/-- Zero element of `WithScaledInner γ E`. -/
instance instZeroWithScaledInner [Zero E] : Zero (WithScaledInner γ E) := ⟨⟨0⟩⟩

/-- Addition on `WithScaledInner γ E`. -/
instance instAddWithScaledInner [Add E] : Add (WithScaledInner γ E) :=
  ⟨fun x y ↦ ⟨x.ofScaled + y.ofScaled⟩⟩

/-- Negation on `WithScaledInner γ E`. -/
instance instNegWithScaledInner [Neg E] : Neg (WithScaledInner γ E) := ⟨fun x ↦ ⟨-x.ofScaled⟩⟩

/-- Subtraction on `WithScaledInner γ E`. -/
instance instSubWithScaledInner [Sub E] : Sub (WithScaledInner γ E) :=
  ⟨fun x y ↦ ⟨x.ofScaled - y.ofScaled⟩⟩

/-- Scalar multiplication on `WithScaledInner γ E`. -/
instance instSMulWithScaledInner [SMul S E] : SMul S (WithScaledInner γ E) :=
  ⟨fun c x ↦ ⟨c • x.ofScaled⟩⟩

@[simp] theorem ofScaled_zero [Zero E] : (0 : WithScaledInner γ E).ofScaled = 0 := rfl

@[simp] theorem ofScaled_add [Add E] (x y : WithScaledInner γ E) :
    (x + y).ofScaled = x.ofScaled + y.ofScaled := rfl

@[simp] theorem ofScaled_sub [Sub E] (x y : WithScaledInner γ E) :
    (x - y).ofScaled = x.ofScaled - y.ofScaled := rfl

@[simp] theorem ofScaled_neg [Neg E] (x : WithScaledInner γ E) : (-x).ofScaled = -x.ofScaled := rfl

@[simp] theorem ofScaled_smul [SMul S E] (c : S) (x : WithScaledInner γ E) :
    (c • x).ofScaled = c • x.ofScaled := rfl

@[simp] theorem toScaled_zero [Zero E] : (.toScaled (0 : E) : WithScaledInner γ E) = 0 := rfl

@[simp] theorem toScaled_add [Add E] (x y : E) :
    (.toScaled (x + y) : WithScaledInner γ E) = .toScaled x + .toScaled y := rfl

@[simp] theorem toScaled_sub [Sub E] (x y : E) :
    (.toScaled (x - y) : WithScaledInner γ E) = .toScaled x - .toScaled y := rfl

@[simp] theorem toScaled_neg [Neg E] (x : E) :
    (.toScaled (-x) : WithScaledInner γ E) = -.toScaled x := rfl

@[simp] theorem toScaled_smul [SMul S E] (c : S) (x : E) :
    (.toScaled (c • x) : WithScaledInner γ E) = c • .toScaled x := rfl

/-- Additive commutative monoid structure on `WithScaledInner γ E`. -/
instance instAddCommMonoidWithScaledInner [AddCommMonoid E] : AddCommMonoid (WithScaledInner γ E) :=
  Function.Injective.addCommMonoid WithScaledInner.ofScaled (fun _ _ ↦ WithScaledInner.ext) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive commutative group structure on `WithScaledInner γ E`. -/
instance instAddCommGroupWithScaledInner [AddCommGroup E] : AddCommGroup (WithScaledInner γ E) :=
  Function.Injective.addCommGroup WithScaledInner.ofScaled (fun _ _ ↦ WithScaledInner.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `WithScaledInner γ E`. -/
instance instModuleWithScaledInner [AddCommMonoid E] [Module ℝ E] :
    Module ℝ (WithScaledInner γ E) :=
  Function.Injective.module ℝ ⟨⟨WithScaledInner.ofScaled, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ WithScaledInner.ext) (fun _ _ ↦ rfl)

/-- `WithScaledInner γ E` is nontrivial whenever `E` is nontrivial. -/
instance instNontrivialWithScaledInner [Nontrivial E] : Nontrivial (WithScaledInner γ E) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne E; ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg (·.ofScaled) h)⟩⟩

/-- `WithScaledInner γ E` is a subsingleton whenever `E` is a subsingleton. -/
instance instSubsingletonWithScaledInner [Subsingleton E] : Subsingleton (WithScaledInner γ E) :=
  ⟨fun _ _ ↦ WithScaledInner.ext (Subsingleton.elim _ _)⟩
end WithScaledInnerAlgebra

/-- Canonical ℝ-linear equivalence between `E` and `WithScaledInner γ E`. -/
def scaledLinearEquiv (γ : ℝ) (E : Type*) [AddCommGroup E] [Module ℝ E] :
    E ≃ₗ[ℝ] WithScaledInner γ E where
  toFun := WithScaledInner.toScaled; invFun := WithScaledInner.ofScaled
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem scaledLinearEquiv_apply {γ : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : E) : scaledLinearEquiv γ E x = WithScaledInner.toScaled x := rfl

@[simp] theorem scaledLinearEquiv_symm_apply {γ : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : WithScaledInner γ E) : (scaledLinearEquiv γ E).symm x = x.ofScaled := rfl

section WithScaledInnerNormed
variable {γ : ℝ} [hγ : Fact (0 < γ)] {E : Type*} [NormedAddCommGroup E]

/-- Normed additive commutative group structure on `WithScaledInner γ E` with norm
$\|x\|_{\gamma} = \sqrt{\gamma}\,\|x\|_E$ and distance $\sqrt{\gamma}\,d_E(x, y)$ ($\gamma > 0$). -/
noncomputable instance instNormedAddCommGroupWithScaledInner :
    NormedAddCommGroup (WithScaledInner γ E) where
  norm x := Real.sqrt γ * ‖x.ofScaled‖
  dist x y := Real.sqrt γ * dist x.ofScaled y.ofScaled
  dist_self x := by simp [dist_self]
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (Real.sqrt_nonneg γ)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero h := WithScaledInner.ext <|
    eq_of_dist_eq_zero ((mul_eq_zero.mp h).resolve_left (Real.sqrt_pos.mpr hγ.out).ne')
  dist_eq _ _ := by simp [dist_eq_norm_neg_add]

/-- The norm on `WithScaledInner γ E` is `√γ * ‖x.ofScaled‖`. -/
@[simp] theorem withScaledInner_norm (x : WithScaledInner γ E) : ‖x‖ = Real.sqrt γ * ‖x.ofScaled‖ :=
  rfl

/-- The squared norm on `WithScaledInner γ E` is `γ * ‖x.ofScaled‖ ^ 2`. -/
theorem withScaledInner_norm_sq (x : WithScaledInner γ E) : ‖x‖ ^ 2 = γ * ‖x.ofScaled‖ ^ 2 := by
  rw [withScaledInner_norm, mul_pow, Real.sq_sqrt hγ.out.le]

/-- The distance on `WithScaledInner γ E` is `√γ * dist x.ofScaled y.ofScaled`. -/
theorem withScaledInner_dist (x y : WithScaledInner γ E) :
    dist x y = Real.sqrt γ * dist x.ofScaled y.ofScaled := rfl

/-- For `γ > 0`, wrapping into `WithScaledInner γ E` via `WithScaledInner.toScaled` is a uniform
embedding. -/
theorem isUniformEmbedding_toScaled :
    IsUniformEmbedding (WithScaledInner.toScaled : E → WithScaledInner γ E) := by
  have hlip : LipschitzWith (Real.toNNReal (Real.sqrt γ))
      (WithScaledInner.toScaled : E → WithScaledInner γ E) :=
    LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.sqrt γ)) fun _ _ ↦ by
      rw [withScaledInner_dist, Real.coe_toNNReal _ (Real.sqrt_nonneg γ)]
  have hanti : AntilipschitzWith (Real.toNNReal (Real.sqrt γ)⁻¹)
      (WithScaledInner.toScaled : E → WithScaledInner γ E) :=
    AntilipschitzWith.of_le_mul_dist (K := Real.toNNReal (Real.sqrt γ)⁻¹) fun _ _ ↦ by
      have hpos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ.out
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hpos.le), withScaledInner_dist,
        inv_mul_cancel_left₀ hpos.ne']
  exact hanti.isUniformEmbedding hlip.uniformContinuous

/-- For `γ > 0`, `WithScaledInner γ E` is complete if and only if `E` is complete. -/
theorem completeSpace_withScaledInner_iff :
    CompleteSpace (WithScaledInner γ E) ↔ CompleteSpace E :=
  (completeSpace_congr
    (e := ⟨WithScaledInner.toScaled, WithScaledInner.ofScaled, fun _ ↦ rfl, fun _ ↦ rfl⟩)
    isUniformEmbedding_toScaled).symm

/-- Completeness transfers from `E` to `WithScaledInner γ E` for `γ > 0`. -/
instance instCompleteSpaceWithScaledInner [CompleteSpace E] : CompleteSpace (WithScaledInner γ E) :=
  completeSpace_withScaledInner_iff.mpr ‹_›

/-- Strong convergence in `WithScaledInner γ E` via `toScaled` is equivalent to strong convergence
in `E`. -/
theorem tendsto_toScaled_iff {α : Type*} {l : Filter α} {u : α → E} {x : E} :
    Tendsto (fun n ↦ (WithScaledInner.toScaled (u n) : WithScaledInner γ E)) l
        (𝓝 (WithScaledInner.toScaled x)) ↔ Tendsto u l (𝓝 x) :=
  isUniformEmbedding_toScaled.isEmbedding.tendsto_nhds_iff.symm

/-- Strong convergence in `E` via `ofScaled` is equivalent to strong convergence in
`WithScaledInner γ E`. -/
theorem tendsto_ofScaled_iff {α : Type*} {l : Filter α} {u : α → WithScaledInner γ E}
    {x : WithScaledInner γ E} :
    Tendsto (fun n ↦ (u n).ofScaled) l (𝓝 x.ofScaled) ↔ Tendsto u l (𝓝 x) :=
  (tendsto_toScaled_iff (γ := γ) (u := fun n ↦ (u n).ofScaled) (x := x.ofScaled)).symm
end WithScaledInnerNormed

/-- Continuous ℝ-linear equivalence between `E` and `WithScaledInner γ E` for `γ > 0`. -/
noncomputable def scaledCLE (γ : ℝ) [hγ : Fact (0 < γ)] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] : E ≃L[ℝ] WithScaledInner γ E where
  toLinearEquiv := scaledLinearEquiv γ E
  continuous_toFun := isUniformEmbedding_toScaled.isEmbedding.continuous
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.sqrt γ)⁻¹) fun _ _ ↦ by
      have hpos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ.out
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hpos.le), withScaledInner_dist,
        inv_mul_cancel_left₀ hpos.ne']; rfl).continuous

section WithScaledInnerHilbert
variable {γ : ℝ} [hγ : Fact (0 < γ)] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Real inner product space structure on `WithScaledInner γ E` with inner product
$\langle x, y \rangle_{\gamma} = \gamma \langle x, y \rangle_E$ for $\gamma > 0$. -/
noncomputable instance instInnerProductSpaceWithScaledInner :
    InnerProductSpace ℝ (WithScaledInner γ E) where
  norm_smul_le c x := by
    rw [withScaledInner_norm, ofScaled_smul, norm_smul, withScaledInner_norm]
    exact le_of_eq (by ring)
  inner x y := γ * ⟪x.ofScaled, y.ofScaled⟫_ℝ
  norm_sq_eq_re_inner x := by
    change ‖x‖ ^ 2 = γ * ⟪x.ofScaled, x.ofScaled⟫_ℝ
    rw [withScaledInner_norm_sq, real_inner_self_eq_norm_sq]
  conj_inner_symm x y := by
    change γ * ⟪y.ofScaled, x.ofScaled⟫_ℝ = γ * ⟪x.ofScaled, y.ofScaled⟫_ℝ; rw [real_inner_comm]
  add_left x y z := by
    change γ * ⟪(x + y).ofScaled, z.ofScaled⟫_ℝ =
      γ * ⟪x.ofScaled, z.ofScaled⟫_ℝ + γ * ⟪y.ofScaled, z.ofScaled⟫_ℝ
    rw [ofScaled_add, inner_add_left, mul_add]
  smul_left x y r := by
    change γ * ⟪(r • x).ofScaled, y.ofScaled⟫_ℝ = r * (γ * ⟪x.ofScaled, y.ofScaled⟫_ℝ)
    rw [ofScaled_smul, real_inner_smul_left]; ring

/-- The real inner product on `WithScaledInner γ E` is `γ * ⟪x.ofScaled, y.ofScaled⟫_ℝ`. -/
@[simp] theorem withScaledInner_inner (x y : WithScaledInner γ E) :
    ⟪x, y⟫_ℝ = γ * ⟪x.ofScaled, y.ofScaled⟫_ℝ := rfl

@[simp] theorem scaledCLE_apply (x : E) : scaledCLE γ E x = WithScaledInner.toScaled x := rfl

@[simp] theorem scaledCLE_symm_apply (x : WithScaledInner γ E) :
    (scaledCLE γ E).symm x = x.ofScaled := rfl

/-- Weak convergence in `WithScaledInner γ E` via `toScaled` is equivalent to weak convergence in
`E`. -/
theorem tendsto_toWeakSpace_toScaled_iff {α : Type*} {l : Filter α} {u : α → E} {x : E} :
    Tendsto (fun n ↦ toWeakSpace ℝ (WithScaledInner γ E) (WithScaledInner.toScaled (u n))) l
        (𝓝 (toWeakSpace ℝ (WithScaledInner γ E) (WithScaledInner.toScaled x))) ↔
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) l (𝓝 (toWeakSpace ℝ E x)) := by
  simp only [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  exact ⟨fun h f ↦ by simpa using h (f.comp (scaledCLE γ E).symm.toContinuousLinearMap),
    fun h g ↦ by simpa using h (g.comp (scaledCLE γ E).toContinuousLinearMap)⟩

/-- Weak convergence in `E` via `ofScaled` is equivalent to weak convergence in
`WithScaledInner γ E`. -/
theorem tendsto_toWeakSpace_ofScaled_iff {α : Type*} {l : Filter α}
    {u : α → WithScaledInner γ E} {x : WithScaledInner γ E} :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n).ofScaled) l (𝓝 (toWeakSpace ℝ E x.ofScaled)) ↔
      Tendsto (fun n ↦ toWeakSpace ℝ (WithScaledInner γ E) (u n)) l
        (𝓝 (toWeakSpace ℝ (WithScaledInner γ E) x)) :=
  (tendsto_toWeakSpace_toScaled_iff (γ := γ)).symm

/-- Riesz representation rescaling on `WithScaledInner γ E` for `γ > 0`: the functional
`x ↦ ⟪x, g⟫_ℝ` is represented in `WithScaledInner γ E` by `toScaled (γ⁻¹ • g)` with squared
scaled norm `γ⁻¹ * ‖g‖ ^ 2`. -/
theorem withScaledInner_riesz_repr (x g : E) :
    ⟪(WithScaledInner.toScaled x : WithScaledInner γ E),
        WithScaledInner.toScaled (γ⁻¹ • g)⟫_ℝ = ⟪x, g⟫_ℝ ∧
      ‖(WithScaledInner.toScaled (γ⁻¹ • g) : WithScaledInner γ E)‖ ^ 2 = γ⁻¹ * ‖g‖ ^ 2 := by
  have hγ0 : γ ≠ 0 := hγ.out.ne'
  refine ⟨by rw [withScaledInner_inner, ofScaled_toScaled, ofScaled_toScaled,
    real_inner_smul_right, mul_inv_cancel_left₀ hγ0], ?_⟩
  rw [withScaledInner_norm_sq, ofScaled_toScaled, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hγ.out.le), mul_pow]; field_simp [hγ0]
end WithScaledInnerHilbert

/-! ### 2. Affine Sublevel Half-Spaces and Nearest-Point Projection -/

section AffineSublevel
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed affine sublevel half-space $\{p \in H \mid \langle p, g \rangle + c_0 \le 0\}$. -/
def affineSublevel (g : H) (c₀ : ℝ) : Set H := {p | ⟪p, g⟫_ℝ + c₀ ≤ 0}

/-- Definitional unfolding of `MonotoneOperator.affineSublevel`. -/
theorem affineSublevel_def (g : H) (c₀ : ℝ) : affineSublevel g c₀ = {p | ⟪p, g⟫_ℝ + c₀ ≤ 0} := rfl

@[simp, grind =] theorem mem_affineSublevel_iff {g : H} {c₀ : ℝ} {p : H} :
    p ∈ affineSublevel g c₀ ↔ ⟪p, g⟫_ℝ + c₀ ≤ 0 := Iff.rfl

/-- Every affine sublevel half-space `affineSublevel g c₀` is closed. -/
theorem isClosed_affineSublevel (g : H) (c₀ : ℝ) : IsClosed (affineSublevel g c₀) :=
  isClosed_le ((continuous_id.inner continuous_const).add continuous_const) continuous_const

/-- Every affine sublevel half-space `affineSublevel g c₀` is convex. -/
theorem convex_affineSublevel (g : H) (c₀ : ℝ) : Convex ℝ (affineSublevel g c₀) := by
  intro x hx y hy a b ha hb hab; rw [mem_affineSublevel_iff] at hx hy ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hc₀ : c₀ = a * c₀ + b * c₀ := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- Whenever `g ≠ 0`, the affine sublevel half-space `affineSublevel g c₀` is nonempty. -/
theorem nonempty_affineSublevel_of_ne_zero {g : H} (hg : g ≠ 0) (c₀ : ℝ) :
    (affineSublevel g c₀).Nonempty := by
  have hg2 : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  refine ⟨-(c₀ / ‖g‖ ^ 2) • g, ?_⟩
  rw [mem_affineSublevel_iff, real_inner_smul_left, real_inner_self_eq_norm_sq, neg_mul,
    div_mul_cancel₀ _ hg2, neg_add_cancel]

/-- For `g = 0` and `c₀ ≤ 0`, `affineSublevel 0 c₀` equals `Set.univ`. -/
theorem affineSublevel_zero_of_nonpos {c₀ : ℝ} (hc₀ : c₀ ≤ 0) :
    affineSublevel (0 : H) c₀ = Set.univ := by ext p; simp [hc₀]

/-- Lower bound on distance to `affineSublevel g c₀`: if `g ≠ 0` and `q ∈ affineSublevel g c₀`,
then `(⟪p, g⟫_ℝ + c₀) / ‖g‖ ≤ ‖q - p‖` for every `p : H`. -/
theorem div_norm_le_norm_sub_of_mem_affineSublevel {g p q : H} {c₀ : ℝ}
    (hg : g ≠ 0) (hq : q ∈ affineSublevel g c₀) : (⟪p, g⟫_ℝ + c₀) / ‖g‖ ≤ ‖q - p‖ := by
  rw [div_le_iff₀ (norm_pos_iff.mpr hg)]; have hq' : ⟪q, g⟫_ℝ + c₀ ≤ 0 := hq
  calc ⟪p, g⟫_ℝ + c₀ ≤ ⟪p, g⟫_ℝ - ⟪q, g⟫_ℝ := by linarith
    _ = ⟪p - q, g⟫_ℝ := (inner_sub_left p q g).symm
    _ ≤ ‖p - q‖ * ‖g‖ := real_inner_le_norm (p - q) g
    _ = ‖q - p‖ * ‖g‖ := by rw [norm_sub_rev]

/-- Obtuse-angle variational characterization, metric-projection membership, and unique
nearest-point property for `affineSublevel g c₀` when `g ≠ 0` on a real inner product space. -/
theorem mem_metricProjSet_and_unpSet_affineSublevel {g : H} (hg : g ≠ 0) (c₀ : ℝ) (p : H) :
    let q := p - (max 0 (⟪p, g⟫_ℝ + c₀) / ‖g‖ ^ 2) • g
    q ∈ affineSublevel g c₀ ∧ (∀ z ∈ affineSublevel g c₀, ⟪p - q, z - q⟫_ℝ ≤ 0) ∧
      q ∈ Metric.metricProjSet (affineSublevel g c₀) p ∧
      p ∈ Metric.unpSet (affineSublevel g c₀) := by
  intro q
  have hvi : q ∈ affineSublevel g c₀ ∧ ∀ z ∈ affineSublevel g c₀, ⟪p - q, z - q⟫_ℝ ≤ 0 := by
    rcases le_total (⟪p, g⟫_ℝ + c₀) 0 with hle | hge
    · have hq : q = p := by dsimp only [q]; rw [max_eq_left hle, zero_div, zero_smul, sub_zero]
      rw [hq]; exact ⟨hle, fun _ _ ↦ by rw [sub_self, inner_zero_left]⟩
    · set t : ℝ := (⟪p, g⟫_ℝ + c₀) / ‖g‖ ^ 2
      have hq : q = p - t • g := by dsimp only [q, t]; rw [max_eq_right hge]
      have hg2 : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
      have hbdry : ⟪p - t • g, g⟫_ℝ + c₀ = 0 := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        dsimp only [t]; rw [div_mul_cancel₀ _ hg2]; ring
      rw [hq]; refine ⟨le_of_eq hbdry, fun z hz ↦ ?_⟩; have hz' : ⟪z, g⟫_ℝ + c₀ ≤ 0 := hz
      rw [sub_sub_cancel, real_inner_smul_left, real_inner_comm _ g, inner_sub_left]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hge (sq_nonneg ‖g‖)) (by linarith)
  have hproj : q ∈ Metric.metricProjSet (affineSublevel g c₀) p :=
    (Metric.mem_metricProjSet_iff_inner_le_zero (convex_affineSublevel g c₀)).mpr hvi
  exact ⟨hvi.1, hvi.2, hproj, Metric.mem_unpSet_iff.mpr <| Metric.hasUniqueNearestPoint_iff.mpr
    ⟨q, hproj, fun _ hr ↦
      Metric.subsingleton_metricProjSet_of_convex (convex_affineSublevel g c₀) p hr hproj⟩⟩

/-- Explicit closed-form formula for `Metric.nearestPointProj` onto `affineSublevel g c₀` when
`g ≠ 0`: $P_C(p) = p - \frac{\max(0, \langle p, g \rangle + c_0)}{\|g\|^2} g$. -/
theorem nearestPointProj_affineSublevel {g : H} (hg : g ≠ 0) (c₀ : ℝ) (p : H) :
    Metric.nearestPointProj (affineSublevel g c₀) p =
      p - (max 0 (⟪p, g⟫_ℝ + c₀) / ‖g‖ ^ 2) • g := by
  obtain ⟨-, -, hproj, hunp⟩ := mem_metricProjSet_and_unpSet_affineSublevel hg c₀ p
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hproj).symm

/-- Exact projection displacement norm onto `affineSublevel g c₀` when `g ≠ 0` and
`0 ≤ ⟪p, g⟫_ℝ + c₀`. -/
theorem norm_nearestPointProj_affineSublevel_sub_of_nonneg {g p : H} {c₀ : ℝ}
    (hg : g ≠ 0) (hp : 0 ≤ ⟪p, g⟫_ℝ + c₀) :
    ‖Metric.nearestPointProj (affineSublevel g c₀) p - p‖ = (⟪p, g⟫_ℝ + c₀) / ‖g‖ := by
  have hg_ne : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [nearestPointProj_affineSublevel hg c₀ p, max_eq_right hp, sub_sub_cancel_left, norm_neg,
    norm_smul, Real.norm_of_nonneg (div_nonneg hp (sq_nonneg ‖g‖))]
  field_simp [hg_ne]
end AffineSublevel

/-! ### 3. Haugazeau Outer Approximation, Double-Inertial Extrapolation, and Strong Convergence -/

section HaugazeauHalfspace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Haugazeau outer-approximation half-space
$H(p_0, p_k) = \{p \in H \mid \langle p_0 - p_k, p - p_k \rangle \le 0\}$. -/
def haugazeauHalfspace (p₀ pₖ : H) : Set H := {p | ⟪p₀ - pₖ, p - pₖ⟫_ℝ ≤ 0}

/-- Definitional unfolding of `MonotoneOperator.haugazeauHalfspace`. -/
theorem haugazeauHalfspace_def (p₀ pₖ : H) :
    haugazeauHalfspace p₀ pₖ = {p | ⟪p₀ - pₖ, p - pₖ⟫_ℝ ≤ 0} := rfl

@[simp, grind =] theorem mem_haugazeauHalfspace_iff {p₀ pₖ p : H} :
    p ∈ haugazeauHalfspace p₀ pₖ ↔ ⟪p₀ - pₖ, p - pₖ⟫_ℝ ≤ 0 := Iff.rfl

/-- Every Haugazeau half-space `haugazeauHalfspace p₀ pₖ` is closed. -/
theorem isClosed_haugazeauHalfspace (p₀ pₖ : H) : IsClosed (haugazeauHalfspace p₀ pₖ) :=
  isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const

/-- Every Haugazeau half-space `haugazeauHalfspace p₀ pₖ` is convex. -/
theorem convex_haugazeauHalfspace (p₀ pₖ : H) : Convex ℝ (haugazeauHalfspace p₀ pₖ) := by
  intro x hx y hy a b ha hb hab; rw [mem_haugazeauHalfspace_iff] at hx hy ⊢
  have hcomb : a • x + b • y - pₖ = a • (x - pₖ) + b • (y - pₖ) := by
    calc a • x + b • y - pₖ = a • x + b • y - (a + b) • pₖ := by rw [hab, one_smul]
      _ = a • (x - pₖ) + b • (y - pₖ) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)

/-- The base point `pₖ` belongs to `haugazeauHalfspace p₀ pₖ`. -/
theorem self_mem_haugazeauHalfspace (p₀ pₖ : H) : pₖ ∈ haugazeauHalfspace p₀ pₖ := by simp

/-- When `pₖ = p₀`, `haugazeauHalfspace p₀ p₀` is the entire space `Set.univ`. -/
@[simp] theorem haugazeauHalfspace_self (p₀ : H) : haugazeauHalfspace p₀ p₀ = Set.univ := by
  ext p; simp

/-- In any real inner product space, the nearest-point projection of `p₀` onto
`haugazeauHalfspace p₀ pₖ` is `pₖ`. -/
theorem nearestPointProj_haugazeauHalfspace_init (p₀ pₖ : H) :
    Metric.nearestPointProj (haugazeauHalfspace p₀ pₖ) p₀ = pₖ := by
  have hproj : pₖ ∈ Metric.metricProjSet (haugazeauHalfspace p₀ pₖ) p₀ :=
    (Metric.mem_metricProjSet_iff_inner_le_zero (convex_haugazeauHalfspace p₀ pₖ)).mpr
      ⟨self_mem_haugazeauHalfspace p₀ pₖ, fun _ hq ↦ hq⟩
  have hunp : p₀ ∈ Metric.unpSet (haugazeauHalfspace p₀ pₖ) :=
    Metric.mem_unpSet_iff.mpr <| Metric.hasUniqueNearestPoint_iff.mpr
      ⟨pₖ, hproj, fun _ hr ↦
        Metric.subsingleton_metricProjSet_of_convex (convex_haugazeauHalfspace p₀ pₖ) p₀ hr hproj⟩
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hproj).symm
end HaugazeauHalfspace

private lemma tendsto_zero_of_norm_sq_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} (h : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp h

section HaugazeauOuterApprox
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma mem_unpSet_inter_haugazeau {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {p₀ pₖ : H} (hne : (C ∩ haugazeauHalfspace p₀ pₖ).Nonempty) :
    p₀ ∈ Metric.unpSet (C ∩ haugazeauHalfspace p₀ pₖ) := by
  rw [Metric.unpSet_eq_univ_of_isClosed_convex hne
    (hC_closed.inter (isClosed_haugazeauHalfspace p₀ pₖ))
    (hC_conv.inter (convex_haugazeauHalfspace p₀ pₖ))]; trivial

/-- Inductive invariance of Haugazeau outer-approximation intersections: if `S` is nonempty and
contained in closed convex cuts `H_cut k`, and `p (k + 1)` is the projection of `p 0` onto
`H_cut k ∩ haugazeauHalfspace (p 0) (p k)`, then at every step `k` the intersection contains `S`,
is nonempty, and `S ⊆ haugazeauHalfspace (p 0) (p (k + 1))`. -/
theorem haugazeau_subset_inter {S : Set H} (hS_ne : S.Nonempty)
    {H_cut : ℕ → Set H} (hH_closed : ∀ k, IsClosed (H_cut k)) (hH_conv : ∀ k, Convex ℝ (H_cut k))
    (hS_sub : ∀ k, S ⊆ H_cut k) {p : ℕ → H}
    (hstep : ∀ k, p (k + 1) =
      Metric.nearestPointProj (H_cut k ∩ haugazeauHalfspace (p 0) (p k)) (p 0)) :
    ∀ k, S ⊆ H_cut k ∩ haugazeauHalfspace (p 0) (p k) ∧
      (H_cut k ∩ haugazeauHalfspace (p 0) (p k)).Nonempty ∧
      S ⊆ haugazeauHalfspace (p 0) (p (k + 1)) := by
  have hsub_half : ∀ k, S ⊆ haugazeauHalfspace (p 0) (p k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hSK : S ⊆ H_cut k ∩ haugazeauHalfspace (p 0) (p k) := Set.subset_inter (hS_sub k) ih
      have hunp := mem_unpSet_inter_haugazeau (hH_closed k) (hH_conv k) (hS_ne.mono hSK)
      have hproj := hstep k ▸ Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
      have hvi := ((Metric.mem_metricProjSet_iff_inner_le_zero
        ((hH_conv k).inter (convex_haugazeauHalfspace (p 0) (p k)))).mp hproj).2
      exact fun q hq ↦ hvi q (hSK hq)
  intro k; have hSK := Set.subset_inter (hS_sub k) (hsub_half k)
  exact ⟨hSK, hS_ne.mono hSK, hsub_half (k + 1)⟩

/-- Obtuse-angle inequality $\langle p_0 - p_k, p_{k+1} - p_k \rangle \le 0$ for Haugazeau outer
approximation. -/
theorem haugazeau_inner_le_zero {S : Set H} (hS_ne : S.Nonempty)
    {H_cut : ℕ → Set H} (hH_closed : ∀ k, IsClosed (H_cut k)) (hH_conv : ∀ k, Convex ℝ (H_cut k))
    (hS_sub : ∀ k, S ⊆ H_cut k) {p : ℕ → H}
    (hstep : ∀ k, p (k + 1) =
      Metric.nearestPointProj (H_cut k ∩ haugazeauHalfspace (p 0) (p k)) (p 0)) (k : ℕ) :
    ⟪p 0 - p k, p (k + 1) - p k⟫_ℝ ≤ 0 := by
  have hunp := mem_unpSet_inter_haugazeau (hH_closed k) (hH_conv k)
    (haugazeau_subset_inter hS_ne hH_closed hH_conv hS_sub hstep k).2.1
  rw [hstep k]; exact (Metric.nearestPointProj_mem_of_mem_unpSet hunp).2

/-- Superadditive anchor-distance growth $\|p_k - p_0\|^2 + \|p_{k+1} - p_k\|^2 \le
\|p_{k+1} - p_0\|^2$ for Haugazeau outer approximation. -/
theorem haugazeau_norm_sub_init_sq_ge {S : Set H} (hS_ne : S.Nonempty)
    {H_cut : ℕ → Set H} (hH_closed : ∀ k, IsClosed (H_cut k)) (hH_conv : ∀ k, Convex ℝ (H_cut k))
    (hS_sub : ∀ k, S ⊆ H_cut k) {p : ℕ → H}
    (hstep : ∀ k, p (k + 1) =
      Metric.nearestPointProj (H_cut k ∩ haugazeauHalfspace (p 0) (p k)) (p 0)) (k : ℕ) :
    ‖p k - p 0‖ ^ 2 + ‖p (k + 1) - p k‖ ^ 2 ≤ ‖p (k + 1) - p 0‖ ^ 2 := by
  have hinner := haugazeau_inner_le_zero hS_ne hH_closed hH_conv hS_sub hstep k
  have hexp : ‖p (k + 1) - p 0‖ ^ 2 =
      ‖p k - p 0‖ ^ 2 + 2 * ⟪p k - p 0, p (k + 1) - p k⟫_ℝ + ‖p (k + 1) - p k‖ ^ 2 := by
    rw [show p (k + 1) - p 0 = (p k - p 0) + (p (k + 1) - p k) by abel, norm_add_sq_real]
  have hneg : ⟪p k - p 0, p (k + 1) - p k⟫_ℝ = -⟪p 0 - p k, p (k + 1) - p k⟫_ℝ := by
    rw [show p k - p 0 = -(p 0 - p k) by abel, inner_neg_left]
  linarith

/-- Anchor-distance bound $\|p_k - p_0\| \le d(p_0, S)$ for Haugazeau outer approximation. -/
theorem haugazeau_norm_sub_init_le_infDist {S : Set H} (hS_ne : S.Nonempty)
    {H_cut : ℕ → Set H} (hH_closed : ∀ k, IsClosed (H_cut k)) (hH_conv : ∀ k, Convex ℝ (H_cut k))
    (hS_sub : ∀ k, S ⊆ H_cut k) {p : ℕ → H}
    (hstep : ∀ k, p (k + 1) =
      Metric.nearestPointProj (H_cut k ∩ haugazeauHalfspace (p 0) (p k)) (p 0)) (k : ℕ) :
    ‖p k - p 0‖ ≤ Metric.infDist (p 0) S := by
  cases k with
  | zero => rw [sub_self, norm_zero]; exact Metric.infDist_nonneg
  | succ k =>
    obtain ⟨hSK, hK_ne, -⟩ := haugazeau_subset_inter hS_ne hH_closed hH_conv hS_sub hstep k
    have hunp := mem_unpSet_inter_haugazeau (hH_closed k) (hH_conv k) hK_ne
    have hproj := hstep k ▸ Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
    refine (Metric.le_infDist hS_ne).mpr fun q hq ↦ ?_
    rw [norm_sub_rev, ← dist_eq_norm]; exact (Metric.mem_metricProjSet_iff.mp hproj).2 q (hSK hq)

/-- Uniform projection-distance bound $\|p_k - p_0\| \le \|P_S(p_0) - p_0\|$ when `S` is nonempty,
closed, and convex. -/
theorem haugazeau_norm_sub_init_le_nearestPointProj {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {H_cut : ℕ → Set H} (hH_closed : ∀ k, IsClosed (H_cut k)) (hH_conv : ∀ k, Convex ℝ (H_cut k))
    (hS_sub : ∀ k, S ⊆ H_cut k) {p : ℕ → H}
    (hstep : ∀ k, p (k + 1) =
      Metric.nearestPointProj (H_cut k ∩ haugazeauHalfspace (p 0) (p k)) (p 0)) (k : ℕ) :
    ‖p k - p 0‖ ≤ ‖Metric.nearestPointProj S (p 0) - p 0‖ := by
  have hunp : p 0 ∈ Metric.unpSet S :=
    Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv ▸ mem_univ _
  rw [norm_sub_rev (Metric.nearestPointProj S (p 0)), ← dist_eq_norm (p 0),
    Metric.dist_nearestPointProj_of_mem_unpSet hunp]
  exact haugazeau_norm_sub_init_le_infDist hS_ne hH_closed hH_conv hS_sub hstep k

/-- Finite telescopic partial-sum bound $\sum_{k < n} \|p_{k+1} - p_k\|^2 \le d(p_0, S)^2$. -/
theorem haugazeau_sum_norm_succ_sub_sq_le {S : Set H} (hS_ne : S.Nonempty)
    {H_cut : ℕ → Set H} (hH_closed : ∀ k, IsClosed (H_cut k)) (hH_conv : ∀ k, Convex ℝ (H_cut k))
    (hS_sub : ∀ k, S ⊆ H_cut k) {p : ℕ → H}
    (hstep : ∀ k, p (k + 1) =
      Metric.nearestPointProj (H_cut k ∩ haugazeauHalfspace (p 0) (p k)) (p 0)) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖p (k + 1) - p k‖ ^ 2 ≤ Metric.infDist (p 0) S ^ 2 := by
  have htel : ∀ m, ∑ k ∈ Finset.range m, ‖p (k + 1) - p k‖ ^ 2 ≤ ‖p m - p 0‖ ^ 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      exact (add_le_add_left ih _).trans
        (haugazeau_norm_sub_init_sq_ge hS_ne hH_closed hH_conv hS_sub hstep m)
  exact (htel n).trans <| pow_le_pow_left₀ (norm_nonneg _)
    (haugazeau_norm_sub_init_le_infDist hS_ne hH_closed hH_conv hS_sub hstep n) 2

/-- Square-summability and total series bound $\sum_{k=0}^{\infty} \|p_{k+1} - p_k\|^2 \le
d(p_0, S)^2$ for Haugazeau outer approximation. -/
theorem haugazeau_summable_norm_succ_sub_sq {S : Set H} (hS_ne : S.Nonempty)
    {H_cut : ℕ → Set H} (hH_closed : ∀ k, IsClosed (H_cut k)) (hH_conv : ∀ k, Convex ℝ (H_cut k))
    (hS_sub : ∀ k, S ⊆ H_cut k) {p : ℕ → H}
    (hstep : ∀ k, p (k + 1) =
      Metric.nearestPointProj (H_cut k ∩ haugazeauHalfspace (p 0) (p k)) (p 0)) :
    Summable (fun k ↦ ‖p (k + 1) - p k‖ ^ 2) ∧
      ∑' k, ‖p (k + 1) - p k‖ ^ 2 ≤ Metric.infDist (p 0) S ^ 2 := by
  have hsum := haugazeau_sum_norm_succ_sub_sq_le hS_ne hH_closed hH_conv hS_sub hstep
  exact ⟨summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum,
    Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum⟩

/-- Asymptotic regularity $p_{k+1} - p_k \to 0$ for Haugazeau outer approximation. -/
theorem haugazeau_tendsto_succ_sub_zero {S : Set H} (hS_ne : S.Nonempty)
    {H_cut : ℕ → Set H} (hH_closed : ∀ k, IsClosed (H_cut k)) (hH_conv : ∀ k, Convex ℝ (H_cut k))
    (hS_sub : ∀ k, S ⊆ H_cut k) {p : ℕ → H}
    (hstep : ∀ k, p (k + 1) =
      Metric.nearestPointProj (H_cut k ∩ haugazeauHalfspace (p 0) (p k)) (p 0)) :
    Tendsto (fun k ↦ p (k + 1) - p k) atTop (𝓝 0) :=
  tendsto_zero_of_norm_sq_tendsto_zero
    (haugazeau_summable_norm_succ_sub_sq hS_ne hH_closed hH_conv hS_sub hstep).1.tendsto_atTop_zero
end HaugazeauOuterApprox

section DoubleInertial
section ExtrapolationDefs
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- First-stage Polyak inertial extrapolation $\hat{p}_k = p_k + \alpha_k (p_k - p_{k-1})$ with
convention $p_{-1} = p_0$ (realized via `k - 1` on `ℕ`). -/
def inertialHat (α : ℕ → ℝ) (p : ℕ → E) (k : ℕ) : E := p k + α k • (p k - p (k - 1))

/-- Definitional unfolding of `MonotoneOperator.inertialHat`. -/
theorem inertialHat_def (α : ℕ → ℝ) (p : ℕ → E) (k : ℕ) :
    inertialHat α p k = p k + α k • (p k - p (k - 1)) := rfl

@[simp] theorem inertialHat_zero (α : ℕ → ℝ) (p : ℕ → E) : inertialHat α p 0 = p 0 := by
  simp [inertialHat]

@[simp] theorem inertialHat_succ (α : ℕ → ℝ) (p : ℕ → E) (k : ℕ) :
    inertialHat α p (k + 1) = p (k + 1) + α (k + 1) • (p (k + 1) - p k) := rfl

/-- Second-stage anchored double-inertial extrapolation
$\tilde{p}_k = \hat{p}_k + \beta_k (\hat{p}_k - p_0)$. -/
def inertialTilde (α β : ℕ → ℝ) (p : ℕ → E) (k : ℕ) : E :=
  inertialHat α p k + β k • (inertialHat α p k - p 0)

/-- Definitional unfolding of `MonotoneOperator.inertialTilde` in terms of `inertialHat`. -/
theorem inertialTilde_def (α β : ℕ → ℝ) (p : ℕ → E) (k : ℕ) :
    inertialTilde α β p k = inertialHat α p k + β k • (inertialHat α p k - p 0) := rfl

@[simp] theorem inertialTilde_zero (α β : ℕ → ℝ) (p : ℕ → E) : inertialTilde α β p 0 = p 0 := by
  simp [inertialTilde]

theorem inertialTilde_apply (α β : ℕ → ℝ) (p : ℕ → E) (k : ℕ) :
    inertialTilde α β p k =
      (p k + α k • (p k - p (k - 1))) + β k • ((p k + α k • (p k - p (k - 1))) - p 0) := rfl
end ExtrapolationDefs
/-- Universal amplification constant $\Omega(\alpha, \beta) = (1 + \bar{\alpha})\bigl((1 +
\bar{\beta})(1 + \bar{\alpha}(1 + \bar{\beta})) + \sum_{k=0}^\infty \beta_k^2\bigr)$. -/
noncomputable def inertialOmega (α β : ℕ → ℝ) : ℝ :=
  (1 + ⨆ k, α k) * ((1 + ⨆ k, β k) * (1 + (⨆ k, α k) * (1 + ⨆ k, β k)) + ∑' k, (β k) ^ 2)

/-- Definitional unfolding of `MonotoneOperator.inertialOmega`. -/
theorem inertialOmega_def (α β : ℕ → ℝ) : inertialOmega α β =
    (1 + ⨆ k, α k) * ((1 + ⨆ k, β k) * (1 + (⨆ k, α k) * (1 + ⨆ k, β k)) + ∑' k, (β k) ^ 2) := rfl

/-- Any nonnegative square-summable sequence `β : ℕ → ℝ` converges to `0`. -/
theorem tendsto_zero_of_nonneg_of_summable_sq {β : ℕ → ℝ}
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_sum : Summable (fun k ↦ (β k) ^ 2)) : Tendsto β atTop (𝓝 0) := by
  have hcomp := (Real.continuous_sqrt.tendsto 0).comp hβ_sum.tendsto_atTop_zero
  rw [Real.sqrt_zero] at hcomp; exact hcomp.congr fun k ↦ Real.sqrt_sq (hβ_nn k)

/-- Any nonnegative square-summable sequence `β : ℕ → ℝ` has bounded-above range. -/
theorem bddAbove_range_of_nonneg_of_summable_sq {β : ℕ → ℝ}
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_sum : Summable (fun k ↦ (β k) ^ 2)) : BddAbove (Set.range β) := by
  refine ⟨Real.sqrt (∑' j, (β j) ^ 2), ?_⟩; rintro _ ⟨k, rfl⟩; rw [← Real.sqrt_sq (hβ_nn k)]
  exact Real.sqrt_le_sqrt (hβ_sum.le_tsum k fun _ _ ↦ sq_nonneg _)

/-- For any bounded-above nonnegative sequence `γ : ℕ → ℝ`, `0 ≤ ⨆ k, γ k`. -/
theorem iSup_nonneg_of_nonneg {γ : ℕ → ℝ} (hγ_nn : ∀ k, 0 ≤ γ k)
    (hγ_bdd : BddAbove (Set.range γ)) : 0 ≤ ⨆ k, γ k := (hγ_nn 0).trans (le_ciSup hγ_bdd 0)

/-- Under `0 ≤ α k`, `BddAbove (Set.range α)`, `0 ≤ β k`, and `Summable (fun k ↦ (β k) ^ 2)`, the
amplification factor satisfies `1 ≤ inertialOmega α β`. -/
theorem one_le_inertialOmega {α β : ℕ → ℝ} (hα_nn : ∀ k, 0 ≤ α k) (hα_bdd : BddAbove (Set.range α))
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_sum : Summable (fun k ↦ (β k) ^ 2)) : 1 ≤ inertialOmega α β := by
  have hα_sup : 0 ≤ ⨆ k, α k := iSup_nonneg_of_nonneg hα_nn hα_bdd
  have hβ_sup : 0 ≤ ⨆ k, β k :=
    iSup_nonneg_of_nonneg hβ_nn (bddAbove_range_of_nonneg_of_summable_sq hβ_nn hβ_sum)
  have hs_nn : 0 ≤ ∑' k, (β k) ^ 2 :=
    (sq_nonneg (β 0)).trans (hβ_sum.le_tsum 0 fun _ _ ↦ sq_nonneg _)
  rw [inertialOmega_def]
  nlinarith [mul_nonneg hα_sup (by linarith : 0 ≤ 1 + ⨆ k, β k)]

/-- Under `0 ≤ α k`, `BddAbove (Set.range α)`, `0 ≤ β k`, and `Summable (fun k ↦ (β k) ^ 2)`, the
amplification factor `inertialOmega α β` is strictly positive. -/
theorem inertialOmega_pos {α β : ℕ → ℝ} (hα_nn : ∀ k, 0 ≤ α k) (hα_bdd : BddAbove (Set.range α))
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_sum : Summable (fun k ↦ (β k) ^ 2)) : 0 < inertialOmega α β :=
  lt_of_lt_of_le zero_lt_one (one_le_inertialOmega hα_nn hα_bdd hβ_nn hβ_sum)

private lemma norm_sub_smul_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : ℝ} (ha : 0 ≤ a) (X Z : H) :
    ‖X - a • Z‖ ^ 2 ≤ (1 + a) * ‖X‖ ^ 2 + a * (1 + a) * ‖Z‖ ^ 2 := by
  have hsub : ‖X - a • Z‖ ^ 2 = ‖X‖ ^ 2 - 2 * a * ⟪X, Z⟫_ℝ + a ^ 2 * ‖Z‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ha, mul_pow]; ring
  have hadd : 0 ≤ a * ‖X + Z‖ ^ 2 := mul_nonneg ha (sq_nonneg _)
  rw [norm_add_sq_real] at hadd; nlinarith
section InnerProductDoubleInertial
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Double-inertial extrapolation summability bound**: in any real inner product space, if a
sequence `(p k)` satisfies `‖p k - p 0‖ ≤ d₀` (`0 ≤ d₀`) and superadditive anchor-distance growth
`‖p k - p 0‖ ^ 2 + ‖p (k + 1) - p k‖ ^ 2 ≤ ‖p (k + 1) - p 0‖ ^ 2`, while `0 ≤ α k ≤ αBar`,
`0 ≤ β k ≤ βBar`, and `∑' k, (β k) ^ 2 ≤ sBar` (`Summable (fun k ↦ (β k) ^ 2)`), then the
double-inertial displacements `p (k + 1) - inertialTilde α β p k` are square-summable with explicit
partial-sum and total-series bound. -/
theorem summable_and_tsum_inertialTilde_le_of_norm_sub_sq {p : ℕ → H} {d₀ αBar βBar sBar : ℝ}
    {α β : ℕ → ℝ} (hd₀ : 0 ≤ d₀) (hbound : ∀ k, ‖p k - p 0‖ ≤ d₀)
    (hpyth : ∀ k, ‖p k - p 0‖ ^ 2 + ‖p (k + 1) - p k‖ ^ 2 ≤ ‖p (k + 1) - p 0‖ ^ 2)
    (hα_nn : ∀ k, 0 ≤ α k) (hα_le : ∀ k, α k ≤ αBar)
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ βBar)
    (hβ_sum : Summable (fun k ↦ (β k) ^ 2)) (hsBar : ∑' k, (β k) ^ 2 ≤ sBar) :
    Summable (fun k ↦ ‖p (k + 1) - inertialTilde α β p k‖ ^ 2) ∧
      ∑' k, ‖p (k + 1) - inertialTilde α β p k‖ ^ 2 ≤
        (1 + αBar) * ((1 + βBar) * (1 + αBar * (1 + βBar)) + sBar) * d₀ ^ 2 ∧
      ∀ k, ∑ j ∈ Finset.range (k + 1), ‖p (j + 1) - inertialTilde α β p j‖ ^ 2 ≤
        (1 + αBar) * ((1 + βBar) * (1 + αBar * (1 + βBar)) + sBar) * d₀ ^ 2 := by
  have hd₀_sq : 0 ≤ d₀ ^ 2 := pow_nonneg hd₀ 2
  have hαBar_nn := (hα_nn 0).trans (hα_le 0); have hβBar_nn := (hβ_nn 0).trans (hβ_le 0)
  let u : ℕ → H := fun j ↦ p (j + 1) - p j; let v : ℕ → H := fun j ↦ p j - p (j - 1)
  let r : ℕ → H := fun j ↦ p j - p 0
  have hsum_u : ∀ N, ∑ j ∈ Finset.range N, ‖u j‖ ^ 2 ≤ d₀ ^ 2 := fun N ↦ by
    have htel : ∀ m, ∑ j ∈ Finset.range m, ‖u j‖ ^ 2 ≤ ‖p m - p 0‖ ^ 2 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ]; exact (add_le_add_left ih _).trans (hpyth m)
    exact (htel N).trans (pow_le_pow_left₀ (norm_nonneg _) (hbound N) 2)
  have hpt : ∀ j, ‖p (j + 1) - inertialTilde α β p j‖ ^ 2 ≤
      (1 + αBar) * (‖u j‖ ^ 2 + (β j) ^ 2 * d₀ ^ 2) +
        αBar * (1 + αBar) * (1 + βBar) ^ 2 * ‖v j‖ ^ 2 := fun j ↦ by
    let X : H := u j - β j • r j; let Z : H := (1 + β j) • v j
    have hdecomp : p (j + 1) - inertialTilde α β p j = X - α j • Z := by
      have hsub1 : (p j + α j • v j) - p 0 = r j + α j • v j := by dsimp only [r]; abel
      change p (j + 1) - ((p j + α j • v j) + β j • ((p j + α j • v j) - p 0)) =
        (u j - β j • r j) - α j • ((1 + β j) • v j)
      rw [hsub1, smul_add, smul_smul, smul_smul,
        show α j * (1 + β j) = α j + β j * α j by ring, add_smul]
      dsimp only [u]; abel
    have hZ_sq : ‖Z‖ ^ 2 ≤ (1 + βBar) ^ 2 * ‖v j‖ ^ 2 := by
      dsimp only [Z]; rw [norm_smul, Real.norm_of_nonneg (by linarith [hβ_nn j]), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith [hβ_nn j]) (by linarith [hβ_le j]) 2) (sq_nonneg _)
    have hX_sq : ‖X‖ ^ 2 ≤ ‖u j‖ ^ 2 + (β j) ^ 2 * d₀ ^ 2 := by
      dsimp only [X]; rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (hβ_nn j), mul_pow]
      have hur_nn : 0 ≤ ⟪u j, r j⟫_ℝ := by
        have hexp : ‖p (j + 1) - p 0‖ ^ 2 = ‖u j‖ ^ 2 + 2 * ⟪u j, r j⟫_ℝ + ‖r j‖ ^ 2 := by
          rw [show p (j + 1) - p 0 = u j + r j by dsimp only [u, r]; abel, norm_add_sq_real]
        dsimp only [u, r] at hexp ⊢; linarith [hpyth j]
      have hr_le : ‖r j‖ ^ 2 ≤ d₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbound j) 2
      linarith [mul_nonneg zero_le_two (mul_nonneg (hβ_nn j) hur_nn),
        mul_le_mul_of_nonneg_left hr_le (sq_nonneg (β j))]
    have hbase := norm_sub_smul_sq_le (hα_nn j) X Z
    have h1 : (1 + α j) * ‖X‖ ^ 2 ≤ (1 + αBar) * (‖u j‖ ^ 2 + (β j) ^ 2 * d₀ ^ 2) :=
      (mul_le_mul_of_nonneg_right (by linarith [hα_le j]) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hX_sq (by linarith))
    have h2 : α j * (1 + α j) * ‖Z‖ ^ 2 ≤ αBar * (1 + αBar) * ((1 + βBar) ^ 2 * ‖v j‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (hα_le j) (by linarith [hα_le j]) (by linarith [hα_nn j]) (by linarith))
        (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hZ_sq (by positivity))
    rw [hdecomp]; linarith
  have hsum_v : ∀ N, ∑ j ∈ Finset.range N, ‖v j‖ ^ 2 ≤ d₀ ^ 2 := fun N ↦ by
    cases N with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; exact hd₀_sq
    | succ m =>
      rw [Finset.sum_range_succ']; have hv0 : ‖v 0‖ ^ 2 = 0 := by simp [v]
      have hv_succ : ∀ j, v (j + 1) = u j := fun _ ↦ rfl
      simp only [hv0, hv_succ, add_zero]; exact hsum_u m
  set Ω₀ : ℝ := (1 + αBar) * ((1 + βBar) * (1 + αBar * (1 + βBar)) + sBar)
  have hsum_N : ∀ N, ∑ j ∈ Finset.range N, ‖p (j + 1) - inertialTilde α β p j‖ ^ 2 ≤
      Ω₀ * d₀ ^ 2 := fun N ↦ by
    have hle_sum : ∑ j ∈ Finset.range N, ‖p (j + 1) - inertialTilde α β p j‖ ^ 2 ≤
        (1 + αBar) * ((∑ j ∈ Finset.range N, ‖u j‖ ^ 2) +
          (∑ j ∈ Finset.range N, (β j) ^ 2) * d₀ ^ 2) +
        αBar * (1 + αBar) * (1 + βBar) ^ 2 * (∑ j ∈ Finset.range N, ‖v j‖ ^ 2) := by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] using
        Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) ↦ hpt j
    have hβ_part : ∑ j ∈ Finset.range N, (β j) ^ 2 ≤ sBar :=
      (hβ_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _).trans hsBar
    have h1 : (1 + αBar) * ((∑ j ∈ Finset.range N, ‖u j‖ ^ 2) +
          (∑ j ∈ Finset.range N, (β j) ^ 2) * d₀ ^ 2) ≤ (1 + αBar) * (d₀ ^ 2 + sBar * d₀ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (hsum_u N) (mul_le_mul_of_nonneg_right hβ_part hd₀_sq)) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left (hsum_v N)
      (by positivity : 0 ≤ αBar * (1 + αBar) * (1 + βBar) ^ 2)
    have hconst : (1 + αBar) * (1 + αBar * (1 + βBar) ^ 2 + sBar) ≤ Ω₀ := by
      dsimp only [Ω₀]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    calc ∑ j ∈ Finset.range N, ‖p (j + 1) - inertialTilde α β p j‖ ^ 2
        ≤ (1 + αBar) * (d₀ ^ 2 + sBar * d₀ ^ 2) +
            αBar * (1 + αBar) * (1 + βBar) ^ 2 * d₀ ^ 2 := by linarith
      _ = (1 + αBar) * (1 + αBar * (1 + βBar) ^ 2 + sBar) * d₀ ^ 2 := by ring
      _ ≤ Ω₀ * d₀ ^ 2 := mul_le_mul_of_nonneg_right hconst hd₀_sq
  exact ⟨summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_N,
    Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_N, fun k ↦ hsum_N (k + 1)⟩
end InnerProductDoubleInertial
section HilbertDoubleInertial
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Double-inertial Haugazeau summability theorem**: for any Haugazeau outer-approximation
trajectory $(p_k)$ with nonempty target $S \subseteq \bigcap_k H_k$, bounded nonnegative Polyak
parameters $(\alpha_k)$, and nonnegative square-summable anchoring parameters $(\beta_k)$, the
double-inertial displacements $p_{k+1} - \tilde{p}_k$ are square-summable with uniform partial-sum
and total-series upper bound $\Omega(\alpha, \beta)\,d(p_0, S)^2$. -/
theorem haugazeau_summable_and_tsum_inertialTilde_le {S : Set H} (hS_ne : S.Nonempty)
    {H_cut : ℕ → Set H} (hH_closed : ∀ k, IsClosed (H_cut k)) (hH_conv : ∀ k, Convex ℝ (H_cut k))
    (hS_sub : ∀ k, S ⊆ H_cut k) {p : ℕ → H}
    (hstep : ∀ k, p (k + 1) =
      Metric.nearestPointProj (H_cut k ∩ haugazeauHalfspace (p 0) (p k)) (p 0))
    {α β : ℕ → ℝ} (hα_nn : ∀ k, 0 ≤ α k) (hα_bdd : BddAbove (Set.range α))
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_sum : Summable (fun k ↦ (β k) ^ 2)) :
    Summable (fun k ↦ ‖p (k + 1) - inertialTilde α β p k‖ ^ 2) ∧
      ∑' k, ‖p (k + 1) - inertialTilde α β p k‖ ^ 2 ≤
        inertialOmega α β * Metric.infDist (p 0) S ^ 2 ∧
      ∀ k, ∑ j ∈ Finset.range (k + 1), ‖p (j + 1) - inertialTilde α β p j‖ ^ 2 ≤
        inertialOmega α β * Metric.infDist (p 0) S ^ 2 := by
  have hβ_bdd : BddAbove (Set.range β) := bddAbove_range_of_nonneg_of_summable_sq hβ_nn hβ_sum
  simpa only [← inertialOmega_def] using
    summable_and_tsum_inertialTilde_le_of_norm_sub_sq Metric.infDist_nonneg
      (haugazeau_norm_sub_init_le_infDist hS_ne hH_closed hH_conv hS_sub hstep)
      (haugazeau_norm_sub_init_sq_ge hS_ne hH_closed hH_conv hS_sub hstep)
      hα_nn (le_ciSup hα_bdd) hβ_nn (le_ciSup hβ_bdd) hβ_sum le_rfl

/-- Asymptotic vanishing $p_{k+1} - \tilde{p}_k \to 0$ of double-inertial Haugazeau residuals. -/
theorem haugazeau_tendsto_sub_inertialTilde_zero {S : Set H} (hS_ne : S.Nonempty)
    {H_cut : ℕ → Set H} (hH_closed : ∀ k, IsClosed (H_cut k)) (hH_conv : ∀ k, Convex ℝ (H_cut k))
    (hS_sub : ∀ k, S ⊆ H_cut k) {p : ℕ → H}
    (hstep : ∀ k, p (k + 1) =
      Metric.nearestPointProj (H_cut k ∩ haugazeauHalfspace (p 0) (p k)) (p 0))
    {α β : ℕ → ℝ} (hα_nn : ∀ k, 0 ≤ α k) (hα_bdd : BddAbove (Set.range α))
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_sum : Summable (fun k ↦ (β k) ^ 2)) :
    Tendsto (fun k ↦ p (k + 1) - inertialTilde α β p k) atTop (𝓝 0) :=
  tendsto_zero_of_norm_sq_tendsto_zero (haugazeau_summable_and_tsum_inertialTilde_le
    hS_ne hH_closed hH_conv hS_sub hstep hα_nn hα_bdd hβ_nn hβ_sum).1.tendsto_atTop_zero
end HilbertDoubleInertial
end DoubleInertial

section HaugazeauStrongConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Haugazeau weak-cluster-to-strong convergence theorem**: in a real Hilbert space, if $S$ is
nonempty, closed, and convex, $\|p_k - p_0\| \le d(p_0, S)$ for all $k$, and every sequential weak
cluster point of $(p_k)$ belongs to $S$, then $(p_k)$ converges both strongly and weakly to the
nearest-point projection $P_S(p_0)$. -/
theorem haugazeau_tendsto_nearestPointProj {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {p : ℕ → H}
    (hbound : ∀ k, ‖p k - p 0‖ ≤ Metric.infDist (p 0) S)
    (hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ pBar : H,
      Tendsto (fun j ↦ toWeakSpace ℝ H (p (φ j))) atTop (𝓝 (toWeakSpace ℝ H pBar)) → pBar ∈ S) :
    Tendsto p atTop (𝓝 (Metric.nearestPointProj S (p 0))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (p k)) atTop
        (𝓝 (toWeakSpace ℝ H (Metric.nearestPointProj S (p 0)))) := by
  set pStar : H := Metric.nearestPointProj S (p 0)
  have hunp : p 0 ∈ Metric.unpSet S :=
    Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv ▸ mem_univ _
  have hpStar_dist : ‖pStar - p 0‖ = Metric.infDist (p 0) S := by
    rw [← Metric.dist_nearestPointProj_of_mem_unpSet hunp, dist_eq_norm, norm_sub_rev]
  have hbdd_range : Bornology.IsBounded (Set.range p) := by
    rw [isBounded_iff_forall_norm_le]; refine ⟨Metric.infDist (p 0) S + ‖p 0‖, ?_⟩
    rintro _ ⟨k, rfl⟩; rw [show p k = (p k - p 0) + p 0 by abel]
    exact (norm_add_le _ _).trans (add_le_add_left (hbound k) _)
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range p)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hbdd_range
  have hsubseq_strong : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ pBar : H,
      Tendsto (fun j ↦ toWeakSpace ℝ H (p (φ j))) atTop (𝓝 (toWeakSpace ℝ H pBar)) →
      Tendsto (fun j ↦ p (φ j)) atTop (𝓝 pStar) := fun φ hφ pBar hweak ↦ by
    have hpBar_mem : pBar ∈ S := hcluster φ hφ pBar hweak
    have hinner_lim : Tendsto (fun j ↦ ⟪p (φ j) - p 0, pBar - p 0⟫_ℝ) atTop
        (𝓝 (‖pBar - p 0‖ ^ 2)) := by
      have hsub := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak)
        (innerSL ℝ (pBar - p 0))).sub (tendsto_const_nhds (x := ⟪pBar - p 0, p 0⟫_ℝ))
      rw [innerSL_apply_apply, ← inner_sub_right, real_inner_self_eq_norm_sq] at hsub
      exact hsub.congr fun j ↦ by rw [innerSL_apply_apply, ← inner_sub_right, real_inner_comm]
    have hsq_id : ∀ z : H, ‖z - pBar‖ ^ 2 =
        ‖z - p 0‖ ^ 2 - 2 * ⟪z - p 0, pBar - p 0⟫_ℝ + ‖pBar - p 0‖ ^ 2 := fun z ↦ by
      rw [show z - pBar = (z - p 0) - (pBar - p 0) by abel, norm_sub_sq_real]
    have hpBar_norm_sq : ‖pBar - p 0‖ ^ 2 ≤ Metric.infDist (p 0) S ^ 2 := by
      have h1 := (hinner_lim.const_mul 2).sub (tendsto_const_nhds (x := ‖pBar - p 0‖ ^ 2))
      rw [show 2 * ‖pBar - p 0‖ ^ 2 - ‖pBar - p 0‖ ^ 2 = ‖pBar - p 0‖ ^ 2 by ring] at h1
      refine le_of_tendsto h1 (Eventually.of_forall fun j ↦ ?_)
      have hbd_j := pow_le_pow_left₀ (norm_nonneg _) (hbound (φ j)) 2
      have hnn_j : 0 ≤ ‖p (φ j) - pBar‖ ^ 2 := sq_nonneg _
      rw [hsq_id (p (φ j))] at hnn_j; linarith
    have hpBar_dist : dist (p 0) pBar ≤ Metric.infDist (p 0) S := by
      rw [dist_eq_norm, norm_sub_rev]
      nlinarith [norm_nonneg (pBar - p 0), Metric.infDist_nonneg (x := p 0) (s := S)]
    have hpBar_eq : pBar = pStar := Metric.eq_nearestPointProj_of_mem_unpSet hunp <|
      Metric.mem_metricProjSet_iff_dist_eq_infDist.mpr
        ⟨hpBar_mem, le_antisymm hpBar_dist (Metric.infDist_le_dist_of_mem hpBar_mem)⟩
    subst hpBar_eq
    have hub_lim := ((tendsto_const_nhds (x := ‖pStar - p 0‖ ^ 2)).sub hinner_lim).const_mul 2
    rw [sub_self, mul_zero] at hub_lim
    have hsq_zero : Tendsto (fun j ↦ ‖p (φ j) - pStar‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun j ↦ by
        have hbd_j : ‖p (φ j) - p 0‖ ^ 2 ≤ ‖pStar - p 0‖ ^ 2 := by
          rw [hpStar_dist]; exact pow_le_pow_left₀ (norm_nonneg _) (hbound (φ j)) 2
        rw [hsq_id (p (φ j))]; linarith) hub_lim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_zero_of_norm_sq_tendsto_zero hsq_zero)
  have hp_strong : Tendsto p atTop (𝓝 pStar) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨pBar, τ, hτ, hweak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
      (u := fun j ↦ p (ν (σ j))) fun _ ↦ mem_range_self _
    exact ⟨fun j ↦ σ (τ j), hsubseq_strong (fun j ↦ ν (σ (τ j))) (hνσ.comp hτ) pBar hweak⟩
  exact ⟨hp_strong, ((toWeakSpaceCLM ℝ H).continuous.tendsto pStar).comp hp_strong⟩
end HaugazeauStrongConvergence

/-! ### 4. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Nontrivial scaling witness: on any nontrivial real normed space and any `γ > 0` with
`γ ≠ 1`, `WithScaledInner γ H` rescales every nonzero vector's norm (`‖toScaled v‖ ≠ ‖v‖`). -/
theorem withScaledInner_norm_ne_norm_witness (H : Type*) [NormedAddCommGroup H]
    [Nontrivial H] {γ : ℝ} [hγ : Fact (0 < γ)] (hγ1 : γ ≠ 1) :
    ∃ v : H, v ≠ 0 ∧ ‖(WithScaledInner.toScaled v : WithScaledInner γ H)‖ = Real.sqrt γ * ‖v‖ ∧
      ‖(WithScaledInner.toScaled v : WithScaledInner γ H)‖ ≠ ‖v‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨v, hv, by rw [withScaledInner_norm, ofScaled_toScaled], fun heq ↦ hγ1 ?_⟩
  rw [withScaledInner_norm, ofScaled_toScaled] at heq
  have hs1 : Real.sqrt γ = 1 :=
    mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (heq.trans (one_mul ‖v‖).symm)
  rw [← Real.sq_sqrt hγ.out.le, hs1, one_pow]

/-- Nontrivial affine half-space separation and projection witness on any real inner product space:
for `v ≠ 0` and `C = affineSublevel v (-‖v‖ ^ 2)`, the point `2 • v` lies strictly outside `C` and
projects onto `v ∈ C` at positive distance `‖v‖`. -/
theorem nearestPointProj_affineSublevel_two_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : H} (hv : v ≠ 0) :
    0 < ⟪(2 : ℝ) • v, v⟫_ℝ - ‖v‖ ^ 2 ∧ (2 : ℝ) • v ∉ affineSublevel v (-‖v‖ ^ 2) ∧
      Metric.nearestPointProj (affineSublevel v (-‖v‖ ^ 2)) ((2 : ℝ) • v) = v ∧
      v ∈ affineSublevel v (-‖v‖ ^ 2) ∧
      ‖Metric.nearestPointProj (affineSublevel v (-‖v‖ ^ 2)) ((2 : ℝ) • v) -
        (2 : ℝ) • v‖ = ‖v‖ ∧ 0 < ‖v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv; have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
  have hval : ⟪(2 : ℝ) • v, v⟫_ℝ - ‖v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hproj : Metric.nearestPointProj (affineSublevel v (-‖v‖ ^ 2)) ((2 : ℝ) • v) = v := by
    rw [nearestPointProj_affineSublevel hv (-‖v‖ ^ 2) ((2 : ℝ) • v), ← sub_eq_add_neg, hval,
      max_eq_right hv_sq.le, div_self hv_sq.ne', one_smul, two_smul, add_sub_cancel_right]
  refine ⟨by rw [hval]; exact hv_sq, ?_, hproj, ?_, ?_, hv_pos⟩
  · rw [mem_affineSublevel_iff, ← sub_eq_add_neg, hval]; exact not_le_of_gt hv_sq
  · rw [mem_affineSublevel_iff, real_inner_self_eq_norm_sq, add_neg_cancel]
  · rw [hproj, two_smul, sub_add_cancel_left, norm_neg]

/-- Concrete nontrivial witness for Haugazeau outer approximation and strong convergence on any
nontrivial real Hilbert space: starting strictly outside a closed convex half-space `S` (`p 0 ∉ S`),
the exact Haugazeau iteration satisfies all outer-approximation and weak-cluster hypotheses and
converges strongly to `Metric.nearestPointProj S (p 0) ≠ p 0`. -/
theorem exists_nontrivial_haugazeau_tendsto_nearestPointProj (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (S : Set H) (H_cut : ℕ → Set H) (p : ℕ → H),
      S.Nonempty ∧ IsClosed S ∧ Convex ℝ S ∧ p 0 ∉ S ∧
      (∀ k, IsClosed (H_cut k)) ∧ (∀ k, Convex ℝ (H_cut k)) ∧ (∀ k, S ⊆ H_cut k) ∧
      (∀ k, p (k + 1) =
        Metric.nearestPointProj (H_cut k ∩ haugazeauHalfspace (p 0) (p k)) (p 0)) ∧
      Metric.nearestPointProj S (p 0) ≠ p 0 ∧
      Tendsto p atTop (𝓝 (Metric.nearestPointProj S (p 0))) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let S : Set H := affineSublevel v 0; let H_cut : ℕ → Set H := fun _ ↦ S
  let p : ℕ → H := fun k ↦ match k with | 0 => v | _ + 1 => 0
  have hS_ne := nonempty_affineSublevel_of_ne_zero hv 0
  have hS_closed := isClosed_affineSublevel v 0
  have hS_conv := convex_affineSublevel v 0; have hv_pos := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hp0_notMem : p 0 ∉ S := by
    change ¬ (⟪v, v⟫_ℝ + 0 ≤ 0); rw [add_zero, real_inner_self_eq_norm_sq]; linarith
  have hproj_S : Metric.nearestPointProj S v = 0 := by
    rw [nearestPointProj_affineSublevel hv 0 v, add_zero, real_inner_self_eq_norm_sq,
      max_eq_right hv_pos.le, div_self hv_pos.ne', one_smul, sub_self]
  have hstep : ∀ k, p (k + 1) =
      Metric.nearestPointProj (H_cut k ∩ haugazeauHalfspace (p 0) (p k)) (p 0) := fun k ↦ by
    cases k with
    | zero => change (0 : H) = _; rw [haugazeauHalfspace_self, Set.inter_univ, hproj_S]
    | succ k =>
      have hhalf_eq : haugazeauHalfspace v 0 = S := by
        ext q; simp [haugazeauHalfspace, S, affineSublevel, real_inner_comm]
      change (0 : H) = _; rw [hhalf_eq, Set.inter_self, hproj_S]
  have hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ pBar : H,
      Tendsto (fun j ↦ toWeakSpace ℝ H (p (φ j))) atTop (𝓝 (toWeakSpace ℝ H pBar)) →
      pBar ∈ S := fun φ hφ pBar hweak ↦ by
    have hshift : Tendsto (fun _ : ℕ ↦ toWeakSpace ℝ H 0) atTop (𝓝 (toWeakSpace ℝ H pBar)) :=
      (hweak.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left 1 j).trans (hφ.id_le (j + 1)))
        change toWeakSpace ℝ H (p (φ (j + 1))) = toWeakSpace ℝ H 0; rw [hm]
    have hpBar_zero := (toWeakSpace ℝ H).injective (tendsto_nhds_unique hshift tendsto_const_nhds)
    subst hpBar_zero; simp [S, affineSublevel]
  have hconv := (haugazeau_tendsto_nearestPointProj hS_ne hS_closed hS_conv
    (haugazeau_norm_sub_init_le_infDist hS_ne (fun _ ↦ hS_closed) (fun _ ↦ hS_conv)
      (fun _ ↦ Subset.rfl) hstep) hcluster).1
  refine ⟨S, H_cut, p, hS_ne, hS_closed, hS_conv, hp0_notMem, fun _ ↦ hS_closed,
    fun _ ↦ hS_conv, fun _ ↦ Subset.rfl, hstep, ?_, hconv⟩
  change Metric.nearestPointProj S v ≠ v; rw [hproj_S]; exact hv.symm

/-- Hypothesis-sharpness witness for `haugazeau_tendsto_nearestPointProj`: on `ℝ` with
`S = Set.Icc 0 1` and anchor `p₀ = 2`, the constant sequence `p = fun _ ↦ 0` satisfies the
weak-cluster hypothesis in `S`, yet violates `‖p k - p₀‖ ≤ Metric.infDist p₀ S` and fails to
converge to `Metric.nearestPointProj S p₀ = 1`. -/
theorem haugazeau_sharpness_without_anchor_bound :
    let S : Set ℝ := Set.Icc (0 : ℝ) 1; let p₀ : ℝ := 2; let p : ℕ → ℝ := fun _ ↦ 0
    S.Nonempty ∧ IsClosed S ∧ Convex ℝ S ∧ Metric.nearestPointProj S p₀ = 1 ∧
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ pBar : ℝ,
        Tendsto (fun j ↦ toWeakSpace ℝ ℝ (p (φ j))) atTop (𝓝 (toWeakSpace ℝ ℝ pBar)) →
          pBar ∈ S) ∧
      (∀ k, ‖p k - p₀‖ = 2) ∧ ‖Metric.nearestPointProj S p₀ - p₀‖ = 1 ∧
      ¬ (∀ k, ‖p k - p₀‖ ≤ Metric.infDist p₀ S) ∧
      ¬ Tendsto p atTop (𝓝 (Metric.nearestPointProj S p₀)) := by
  intro S p₀ p
  have hS_ne : S.Nonempty := ⟨0, by norm_num [S]⟩; have hS_closed : IsClosed S := isClosed_Icc
  have hS_conv : Convex ℝ S := convex_Icc 0 1
  have hunp : p₀ ∈ Metric.unpSet S :=
    Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv ▸ mem_univ _
  have hmem_proj : (1 : ℝ) ∈ Metric.metricProjSet S p₀ := by
    rw [Metric.mem_metricProjSet_iff]; refine ⟨by norm_num [S], fun q hq ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by norm_num [p₀]),
      abs_of_nonneg (by linarith [hq.2])]; dsimp only [p₀]; linarith [hq.2]
  have hproj : Metric.nearestPointProj S p₀ = 1 :=
    (Metric.eq_nearestPointProj_of_mem_unpSet hunp hmem_proj).symm
  have hinf : Metric.infDist p₀ S = 1 := by
    rw [← Metric.dist_nearestPointProj_of_mem_unpSet hunp, hproj, Real.dist_eq]; norm_num [p₀]
  have hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ pBar : ℝ,
      Tendsto (fun j ↦ toWeakSpace ℝ ℝ (p (φ j))) atTop (𝓝 (toWeakSpace ℝ ℝ pBar)) →
      pBar ∈ S := fun _ _ pBar hweak ↦ by
    have hpBar : pBar = 0 :=
      (toWeakSpace ℝ ℝ).injective (tendsto_nhds_unique hweak tendsto_const_nhds)
    rw [hpBar]; norm_num [S]
  refine ⟨hS_ne, hS_closed, hS_conv, hproj, hcluster, fun _ ↦ by norm_num [p, p₀],
    by rw [hproj]; norm_num [p₀], fun hbd ↦ ?_, ?_⟩
  · have h0 := hbd 0; rw [hinf] at h0; norm_num [p, p₀] at h0
  · rw [hproj]; intro hconv
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hconv; norm_num at h01

/-- Hypothesis-sharpness witness for `haugazeau_tendsto_nearestPointProj`: dropping the weak-cluster
condition (`H_cut k = Set.univ`, `p 0 ∉ S`) gives a stationary Haugazeau sequence failing to
converge to `Metric.nearestPointProj S (p 0)`. -/
theorem haugazeau_sharpness_without_weak_cluster (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (S : Set H) (H_cut : ℕ → Set H) (p : ℕ → H),
      S.Nonempty ∧ IsClosed S ∧ Convex ℝ S ∧ p 0 ∉ S ∧
      (∀ k, IsClosed (H_cut k)) ∧ (∀ k, Convex ℝ (H_cut k)) ∧ (∀ k, S ⊆ H_cut k) ∧
      (∀ k, p (k + 1) =
        Metric.nearestPointProj (H_cut k ∩ haugazeauHalfspace (p 0) (p k)) (p 0)) ∧
      (∀ k, ‖p k - p 0‖ ≤ Metric.infDist (p 0) S) ∧
      ¬ Tendsto p atTop (𝓝 (Metric.nearestPointProj S (p 0))) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let S : Set H := {(0 : H)}; let H_cut : ℕ → Set H := fun _ ↦ Set.univ; let p : ℕ → H := fun _ ↦ v
  have hS_ne : S.Nonempty := ⟨0, rfl⟩
  have hS_closed : IsClosed S := isClosed_singleton; have hS_conv : Convex ℝ S := convex_singleton 0
  have hstep : ∀ k, p (k + 1) =
      Metric.nearestPointProj (H_cut k ∩ haugazeauHalfspace (p 0) (p k)) (p 0) := fun _ ↦ by
    change v = Metric.nearestPointProj (Set.univ ∩ haugazeauHalfspace v v) v
    rw [haugazeauHalfspace_self, Set.inter_univ, Metric.nearestPointProj_of_mem (mem_univ v)]
  refine ⟨S, H_cut, p, hS_ne, hS_closed, hS_conv, hv, fun _ ↦ isClosed_univ,
    fun _ ↦ convex_univ, fun _ ↦ subset_univ S, hstep,
    haugazeau_norm_sub_init_le_infDist hS_ne (fun _ ↦ isClosed_univ) (fun _ ↦ convex_univ)
      (fun _ ↦ subset_univ S) hstep, fun hconv ↦ ?_⟩
  have hunp : v ∈ Metric.unpSet S :=
    Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv ▸ mem_univ _
  have hproj_zero : Metric.nearestPointProj S v = 0 :=
    (Metric.eq_nearestPointProj_of_mem_unpSet hunp (by simp [S])).symm
  change Tendsto (fun _ : ℕ ↦ v) atTop (𝓝 (Metric.nearestPointProj S v)) at hconv
  rw [hproj_zero] at hconv; exact hv (tendsto_nhds_unique tendsto_const_nhds hconv)
end Witnesses
end MonotoneOperator
