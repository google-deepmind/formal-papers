module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.Cocompact.Order
import PaperLib.Topology.ContinuousMap.Ideals.Basic
import PaperLib.Topology.ContinuousMap.Ideals.GelfandKolmogorov
import PaperLib.Topology.ContinuousMap.Multiplier
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Extreme Points of Function-Space Unit Balls and the Arens–Kelley Theorem

For $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, this module characterizes the real extreme points
of primal and dual closed unit balls of continuous function spaces:

1. **Primal unit-ball extreme points and non-isomorphicity**: On any topological space $X$ (with no
   separation or compactness assumptions), $f \in C_b(X, \mathbb{K})$ is a real extreme point of
   the closed unit ball if and only if $\|f(x)\| = 1$ for all $x \in X$; this specializes to
   $C(X, \mathbb{K})$ on compact spaces and to $\{1, -1\}$ on preconnected compact spaces over
   $\mathbb{R}$. On any noncompact locally compact Hausdorff space $X$, the closed unit ball of
   $C_0(X, \mathbb{K})$ has no real extreme points, so $C_0(X, \mathbb{K})$ is never
   $\mathbb{R}$-linearly or $\mathbb{K}$-linearly isometric to $C(K, \mathbb{K})$ for compact $K$.
2. **Arens–Kelley theorem for dual unit balls**: On any nonempty locally compact Hausdorff space
   $X$, the real extreme points of the closed unit ball of $C_0(X, \mathbb{K})^*$ are the
   unimodular multiples $\zeta \, \mathrm{ev}_x$ ($x \in X$, $\|\zeta\| = 1$), specializing to
   $C(X, \mathbb{K})^*$ when $X$ is compact Hausdorff.

## Main declarations

- `LinearIsometryEquiv.mem_extremePoints_closedBall_iff`,
  `LinearIsometryEquiv.dualReal`,
  `ContinuousMap.liftZeroAtInftyLinearIsometryEquiv`
- `BoundedContinuousFunction.mem_extremePoints_closedBall_one_iff`,
  `BoundedContinuousFunction.extremePoints_closedBall_one_eq`,
  `ContinuousMap.mem_extremePoints_closedBall_one_iff`,
  `ContinuousMap.extremePoints_closedBall_one_eq`,
  `ContinuousMap.extremePoints_closedBall_one_real_of_preconnected`
- `ZeroAtInftyContinuousMap.extremePoints_closedBall_one_eq_empty`,
  `ZeroAtInftyContinuousMap.isEmpty_linearIsometryEquiv_continuousMap_real`,
  `ZeroAtInftyContinuousMap.isEmpty_linearIsometryEquiv_continuousMap`,
  `ZeroAtInftyContinuousMap.isEmpty_linearIsometryEquiv_real_Icc`
- `ZeroAtInftyContinuousMap.mem_extremePoints_dual_closedBall_one_iff`,
  `ZeroAtInftyContinuousMap.extremePoints_dual_closedBall_one_eq`,
  `ContinuousMap.mem_extremePoints_dual_closedBall_one_iff`,
  `ContinuousMap.extremePoints_dual_closedBall_one_eq`

## References

* Tomasz Kobos, Grzegorz Lewicki, *$2$-strong uniqueness of a best approximation and of minimal
  projections in complex polytope norms and their duals*, arXiv:2504.03542 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology ZeroAtInfty CompactlySupported BoundedContinuousFunction

/-! ### Linear-isometry extreme-point, dual-adjoint, and compact-lifting API -/

private instance instNormSMulClassStrongDual {E 𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜]
    [NormedField 𝕜'] [NormedSpace 𝕜' 𝕜] [SMulCommClass 𝕜 𝕜' 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    NormSMulClass 𝕜' (StrongDual 𝕜 E) :=
  NormedSpace.toNormSMulClass

namespace LinearIsometryEquiv

/-- A surjective `ℝ`-linear isometry preserves membership in the real extreme points of any closed
ball centered at `0`. -/
@[simp]
theorem mem_extremePoints_closedBall_iff {E F : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] [SeminormedAddCommGroup F] [Module ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {x : E} {r : ℝ} :
    e x ∈ Set.extremePoints ℝ (Metric.closedBall (0 : F) r) ↔
      x ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E) r) := by
  rw [← e.injective.mem_set_image, image_extremePoints, e.image_closedBall, map_zero]

/-- The real-linear isometric dual adjoint `StrongDual 𝕜 F ≃ₗᵢ[ℝ] StrongDual 𝕜 E` induced by a
surjective `𝕜`-linear isometry `e : E ≃ₗᵢ[𝕜] F` via precomposition `φ ↦ φ.comp e`. -/
noncomputable def dualReal {E F 𝕜 : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) : StrongDual 𝕜 F ≃ₗᵢ[ℝ] StrongDual 𝕜 E where
  toFun φ := φ.comp (e : E →L[𝕜] F)
  invFun ψ := ψ.comp (e.symm : F →L[𝕜] E)
  left_inv φ := by ext y; exact congrArg φ (e.apply_symm_apply y)
  right_inv ψ := by ext x; exact congrArg ψ (e.symm_apply_apply x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' φ := φ.opNorm_comp_linearIsometryEquiv e

/-- Forward evaluation of `LinearIsometryEquiv.dualReal`. -/
@[simp, grind =]
theorem dualReal_apply {E F 𝕜 : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (φ : StrongDual 𝕜 F) (x : E) :
    e.dualReal φ x = φ (e x) :=
  rfl

/-- Inverse evaluation of `LinearIsometryEquiv.dualReal`. -/
@[simp, grind =]
theorem dualReal_symm_apply {E F 𝕜 : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (ψ : StrongDual 𝕜 E) (y : F) :
    e.dualReal.symm ψ y = ψ (e.symm y) :=
  rfl

end LinearIsometryEquiv

namespace ContinuousMap

/-- On a compact space `X`, the canonical identification `C(X, E) ≃ C₀(X, E)` upgraded to a
surjective `𝕜`-linear isometry `C(X, E) ≃ₗᵢ[𝕜] C₀(X, E)`. -/
noncomputable def liftZeroAtInftyLinearIsometryEquiv (X E 𝕜 : Type*) [TopologicalSpace X]
    [CompactSpace X] [SeminormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E] :
    C(X, E) ≃ₗᵢ[𝕜] C₀(X, E) where
  toFun f := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f
  invFun f := f.toContinuousMap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := le_antisymm
    ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun x ↦ f.norm_coe_le_norm x)
    ((ContinuousMap.norm_le _
      (norm_nonneg (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f))).mpr fun x ↦
        ZeroAtInftyContinuousMap.norm_coe_le_norm
          (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f) x)

/-- Forward evaluation of `ContinuousMap.liftZeroAtInftyLinearIsometryEquiv`. -/
@[simp, grind =]
theorem liftZeroAtInftyLinearIsometryEquiv_apply {X E 𝕜 : Type*} [TopologicalSpace X]
    [CompactSpace X] [SeminormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E]
    (f : C(X, E)) (x : X) :
    liftZeroAtInftyLinearIsometryEquiv X E 𝕜 f x = f x :=
  rfl

/-- Inverse evaluation of `ContinuousMap.liftZeroAtInftyLinearIsometryEquiv`. -/
@[simp, grind =]
theorem liftZeroAtInftyLinearIsometryEquiv_symm_apply {X E 𝕜 : Type*} [TopologicalSpace X]
    [CompactSpace X] [SeminormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E]
    (f : C₀(X, E)) (x : X) :
    (liftZeroAtInftyLinearIsometryEquiv X E 𝕜).symm f x = f x :=
  rfl

end ContinuousMap

/-! ### Extreme points of primal unit balls and non-isomorphicity -/

namespace BoundedContinuousFunction

section PrimalExtremePoints

variable {X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜]

/-- For any topological space `X` (with no separation or compactness assumptions) and `RCLike 𝕜`, a
bounded continuous function `f : X →ᵇ 𝕜` is a real extreme point of the closed unit ball if and
only if `‖f x‖ = 1` for every `x : X`. -/
theorem mem_extremePoints_closedBall_one_iff {f : X →ᵇ 𝕜} :
    f ∈ Set.extremePoints ℝ (Metric.closedBall (0 : X →ᵇ 𝕜) 1) ↔ ∀ x : X, ‖f x‖ = 1 := by
  constructor
  · intro hf x
    have hf_le : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf.1
    have hd_nonneg : ∀ y : X, 0 ≤ 1 - ‖f y‖ := fun y ↦
      sub_nonneg.mpr ((f.norm_coe_le_norm y).trans hf_le)
    let d : X →ᵇ 𝕜 :=
      ofNormedAddCommGroup (fun y ↦ ((1 - ‖f y‖ : ℝ) : 𝕜))
        (RCLike.continuous_ofReal.comp (continuous_const.sub f.continuous.norm)) 1 fun y ↦ by
          rw [RCLike.norm_ofReal, abs_of_nonneg (hd_nonneg y)]
          exact sub_le_self 1 (norm_nonneg (f y))
    have hpm : f - d ∈ Metric.closedBall (0 : X →ᵇ 𝕜) 1 ∧
        f + d ∈ Metric.closedBall (0 : X →ᵇ 𝕜) 1 := by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
      refine ⟨(norm_le zero_le_one).mpr fun y ↦ ?_, (norm_le zero_le_one).mpr fun y ↦ ?_⟩
      · refine (norm_sub_le (f y) (d y)).trans ?_
        change ‖f y‖ + ‖((1 - ‖f y‖ : ℝ) : 𝕜)‖ ≤ 1
        rw [RCLike.norm_ofReal, abs_of_nonneg (hd_nonneg y), add_sub_cancel]
      · refine (norm_add_le (f y) (d y)).trans ?_
        change ‖f y‖ + ‖((1 - ‖f y‖ : ℝ) : 𝕜)‖ ≤ 1
        rw [RCLike.norm_ofReal, abs_of_nonneg (hd_nonneg y), add_sub_cancel]
    have hd0 : d = 0 := sub_eq_self.mp (hf.2 hpm.1 hpm.2 (mem_openSegment_sub_add f d))
    have hdx : ((1 - ‖f x‖ : ℝ) : 𝕜) = 0 := congr($hd0 x)
    exact (sub_eq_zero.mp (RCLike.ofReal_eq_zero.mp hdx)).symm
  · intro hf
    refine mem_extremePoints_iff_left.mpr
      ⟨mem_closedBall_zero_iff.mpr ((norm_le zero_le_one).mpr fun x ↦ (hf x).le), ?_⟩
    rintro g hg h hh ⟨a, b, ha, hb, hab, hcomb⟩
    ext x
    have hfx_ext : f x ∈ Set.extremePoints ℝ (Metric.closedBall (0 : 𝕜) 1) := by
      rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere, mem_sphere_zero_iff_norm]
      exact hf x
    exact hfx_ext.2
      (mem_closedBall_zero_iff.mpr ((g.norm_coe_le_norm x).trans (mem_closedBall_zero_iff.mp hg)))
      (mem_closedBall_zero_iff.mpr ((h.norm_coe_le_norm x).trans (mem_closedBall_zero_iff.mp hh)))
      ⟨a, b, ha, hb, hab, by simpa using congr($hcomb x)⟩

/-- Set-equality form of `BoundedContinuousFunction.mem_extremePoints_closedBall_one_iff`. -/
theorem extremePoints_closedBall_one_eq :
    Set.extremePoints ℝ (Metric.closedBall (0 : X →ᵇ 𝕜) 1) =
      {f : X →ᵇ 𝕜 | ∀ x : X, ‖f x‖ = 1} :=
  Set.ext fun _ ↦ mem_extremePoints_closedBall_one_iff

end PrimalExtremePoints

end BoundedContinuousFunction

namespace ContinuousMap

section PrimalExtremePoints

variable {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [RCLike 𝕜]

/-- On a compact space `X`, a continuous map `f : C(X, 𝕜)` is a real extreme point of the closed
unit ball if and only if `‖f x‖ = 1` for every `x : X`. -/
theorem mem_extremePoints_closedBall_one_iff {f : C(X, 𝕜)} :
    f ∈ Set.extremePoints ℝ (Metric.closedBall (0 : C(X, 𝕜)) 1) ↔ ∀ x : X, ‖f x‖ = 1 := by
  rw [← (linearIsometryBoundedOfCompact X 𝕜 ℝ).mem_extremePoints_closedBall_iff,
    BoundedContinuousFunction.mem_extremePoints_closedBall_one_iff]
  rfl

/-- Set-equality form of `ContinuousMap.mem_extremePoints_closedBall_one_iff`. -/
theorem extremePoints_closedBall_one_eq :
    Set.extremePoints ℝ (Metric.closedBall (0 : C(X, 𝕜)) 1) =
      {f : C(X, 𝕜) | ∀ x : X, ‖f x‖ = 1} :=
  Set.ext fun _ ↦ mem_extremePoints_closedBall_one_iff

end PrimalExtremePoints

/-- On a compact preconnected space `X`, the real extreme points of the closed unit ball of
`C(X, ℝ)` are `{1, -1}`. -/
theorem extremePoints_closedBall_one_real_of_preconnected {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [PreconnectedSpace X] :
    Set.extremePoints ℝ (Metric.closedBall (0 : C(X, ℝ)) 1) = {1, -1} := by
  ext f
  rw [mem_extremePoints_closedBall_one_iff]
  refine ⟨fun hf ↦ ?_, by rintro (rfl | rfl) x <;> simp⟩
  have hpm : ∀ x : X, f x = 1 ∨ f x = -1 := fun x ↦
    (abs_eq zero_le_one).mp (by simpa only [Real.norm_eq_abs] using hf x)
  have hU_eq : {x : X | f x = 1} = {x : X | 0 < f x} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ by linarith, fun hx ↦ (hpm x).resolve_right (by linarith)⟩
  have hU_clopen : IsClopen {x : X | f x = 1} :=
    ⟨isClosed_eq f.continuous continuous_const, hU_eq ▸ isOpen_lt continuous_const f.continuous⟩
  rcases isClopen_iff.mp hU_clopen with hU_empty | hU_univ
  · right
    ext x
    have hx : x ∉ {x : X | f x = 1} := by rw [hU_empty]; exact notMem_empty x
    exact (hpm x).resolve_left hx
  · left
    ext x
    have hx : x ∈ {x : X | f x = 1} := by rw [hU_univ]; exact mem_univ x
    exact hx

/-- Non-vacuity and non-tautology witness on `[0, 1]`: `1` is an extreme point of the closed unit
ball of `C([0, 1], ℝ)` whereas `0` is not. -/
theorem exists_mem_and_notMem_extremePoints_closedBall_Icc :
    ∃ f g : C(Set.Icc (0 : ℝ) 1, ℝ),
      f ∈ Set.extremePoints ℝ (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1) ∧
        g ∈ Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1 ∧
        g ∉ Set.extremePoints ℝ (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1) := by
  refine ⟨1, 0, mem_extremePoints_closedBall_one_iff.mpr fun _ ↦ by simp, by simp, ?_⟩
  rw [mem_extremePoints_closedBall_one_iff]
  intro h
  have h0 := h ⟨0, left_mem_Icc.mpr zero_le_one⟩
  norm_num at h0

end ContinuousMap

namespace ZeroAtInftyContinuousMap

section NoncompactPrimal

variable {X 𝕜 : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [RCLike 𝕜]

/-- On a noncompact locally compact Hausdorff space `X`, the closed unit ball of `C₀(X, 𝕜)` has no
real extreme points. -/
theorem extremePoints_closedBall_one_eq_empty (hX : ¬ CompactSpace X) :
    Set.extremePoints ℝ (Metric.closedBall (0 : C₀(X, 𝕜)) 1) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ ?_
  have hf_le : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf.1
  have hhalf : (0 : ℝ) < 1 / 2 := by positivity
  obtain ⟨L, hL_comp, hL_sub⟩ :=
    mem_cocompact.mp (zero_at_infty f (Metric.ball_mem_nhds (0 : 𝕜) hhalf))
  have hL_ne_univ : L ≠ Set.univ := fun hL_univ ↦ hX (isCompact_univ_iff.mp (hL_univ ▸ hL_comp))
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_compl.mpr hL_ne_univ
  obtain ⟨u_real, hux₀, hu_supp, hu_Icc⟩ :=
    exists_apply_eq_one_of_isOpen hL_comp.isClosed.isOpen_compl hx₀
  let u : C₀(X, 𝕜) := (1 / 2 : ℝ) • ofRealLI X 𝕜 u_real
  have hu_bound : ∀ x : X, ‖(f - u) x‖ ≤ 1 ∧ ‖(f + u) x‖ ≤ 1 := fun x ↦ by
    by_cases hxL : x ∈ L
    · have hux : u x = 0 := by
        simp [u, hu_supp x (not_notMem.mpr hxL)]
      simpa only [_root_.sub_apply, _root_.add_apply, hux, sub_zero, add_zero, and_self] using
        (norm_coe_le_norm f x).trans hf_le
    · have hfx_lt : ‖f x‖ < 1 / 2 := by
        simpa only [mem_preimage, mem_ball_zero_iff] using hL_sub hxL
      have hux_le : ‖u x‖ ≤ 1 / 2 := by
        rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hhalf.le,
          ofRealLI_apply, RCLike.norm_ofReal, abs_of_nonneg (hu_Icc x).1]
        linarith [(hu_Icc x).2]
      exact ⟨(norm_sub_le (f x) (u x)).trans (by linarith),
        (norm_add_le (f x) (u x)).trans (by linarith)⟩
  have hsub : f - u ∈ Metric.closedBall (0 : C₀(X, 𝕜)) 1 :=
    mem_closedBall_zero_iff.mpr ((norm_le zero_le_one).mpr fun x ↦ (hu_bound x).1)
  have hadd : f + u ∈ Metric.closedBall (0 : C₀(X, 𝕜)) 1 :=
    mem_closedBall_zero_iff.mpr ((norm_le zero_le_one).mpr fun x ↦ (hu_bound x).2)
  have hu0 : u = 0 := sub_eq_self.mp (hf.2 hsub hadd (mem_openSegment_sub_add f u))
  have hof0 : ofRealLI X 𝕜 u_real = 0 := (smul_eq_zero.mp hu0).resolve_left (by positivity)
  have h10 : ((u_real x₀ : ℝ) : 𝕜) = 0 := by
    simpa only [ofRealLI_apply, zero_apply] using DFunLike.congr_fun hof0 x₀
  rw [hux₀, RCLike.ofReal_one] at h10
  exact one_ne_zero h10

/-- For any noncompact locally compact Hausdorff space `X` and any compact space `K`, there exists
no surjective `ℝ`-linear isometry between `C₀(X, 𝕜)` and `C(K, 𝕜)`. -/
theorem isEmpty_linearIsometryEquiv_continuousMap_real {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (hX : ¬ CompactSpace X) :
    IsEmpty (C₀(X, 𝕜) ≃ₗᵢ[ℝ] C(K, 𝕜)) := by
  refine ⟨fun e ↦ ?_⟩
  have hone : (1 : C(K, 𝕜)) ∈ Set.extremePoints ℝ (Metric.closedBall (0 : C(K, 𝕜)) 1) :=
    ContinuousMap.mem_extremePoints_closedBall_one_iff.mpr fun _ ↦ by simp
  have hpre : e.symm 1 ∈ Set.extremePoints ℝ (Metric.closedBall (0 : C₀(X, 𝕜)) 1) :=
    e.symm.mem_extremePoints_closedBall_iff.mpr hone
  rw [extremePoints_closedBall_one_eq_empty hX] at hpre
  exact hpre

/-- For any noncompact locally compact Hausdorff space `X` and any compact space `K`, there exists
no surjective `𝕜`-linear isometry between `C₀(X, 𝕜)` and `C(K, 𝕜)`. -/
theorem isEmpty_linearIsometryEquiv_continuousMap {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (hX : ¬ CompactSpace X) :
    IsEmpty (C₀(X, 𝕜) ≃ₗᵢ[𝕜] C(K, 𝕜)) :=
  ⟨fun e ↦ (isEmpty_linearIsometryEquiv_continuousMap_real hX).false
    ⟨e.toLinearEquiv.restrictScalars ℝ, e.norm_map⟩⟩

end NoncompactPrimal

/-- Concrete non-isomorphicity witness: `C₀(ℝ, ℝ)` and `C([0, 1], ℝ)` are not `ℝ`-linearly
isometric. -/
theorem isEmpty_linearIsometryEquiv_real_Icc :
    IsEmpty (C₀(ℝ, ℝ) ≃ₗᵢ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ)) := by
  refine isEmpty_linearIsometryEquiv_continuousMap_real fun hcomp ↦ ?_
  obtain ⟨B, hB⟩ := hcomp.isCompact_univ.bddAbove
  linarith [hB (Set.mem_univ (B + 1))]

end ZeroAtInftyContinuousMap

/-! ### Arens–Kelley theorem for dual unit balls -/

namespace ZeroAtInftyContinuousMap

section ArensKelleyGeneralHelpers

variable {X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜]

private lemma apply_bump_eq_one_of_combo_evalCLM {x : X}
    {ψ₁ ψ₂ : StrongDual 𝕜 C₀(X, 𝕜)} (hψ₁ : ‖ψ₁‖ ≤ 1) (hψ₂ : ‖ψ₂‖ ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hcomb : a • ψ₁ + b • ψ₂ = evalCLM 𝕜 x)
    {u : C₀(X, ℝ)} (hu_Icc : ∀ z : X, u z ∈ Set.Icc (0 : ℝ) 1) (hux : u x = 1) :
    ψ₁ (ofRealLI X 𝕜 u) = 1 := by
  let u_𝕜 : C₀(X, 𝕜) := ofRealLI X 𝕜 u
  have hu_norm : ‖u_𝕜‖ ≤ 1 := by
    rw [LinearIsometry.norm_map]
    exact (norm_le zero_le_one).mpr fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu_Icc z).1]; exact (hu_Icc z).2
  have h1_mem : ψ₁ u_𝕜 ∈ Metric.closedBall (0 : 𝕜) 1 :=
    mem_closedBall_zero_iff.mpr
      ((ψ₁.le_opNorm u_𝕜).trans (by nlinarith [norm_nonneg u_𝕜]))
  have h2_mem : ψ₂ u_𝕜 ∈ Metric.closedBall (0 : 𝕜) 1 :=
    mem_closedBall_zero_iff.mpr
      ((ψ₂.le_opNorm u_𝕜).trans (by nlinarith [norm_nonneg u_𝕜]))
  have hone_ext : (1 : 𝕜) ∈ Set.extremePoints ℝ (Metric.closedBall (0 : 𝕜) 1) := by
    rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere, mem_sphere_zero_iff_norm, norm_one]
  have hval : a • ψ₁ u_𝕜 + b • ψ₂ u_𝕜 = 1 := by
    have hc := congr($hcomb u_𝕜)
    simpa only [_root_.add_apply, _root_.smul_apply, evalCLM_apply, u_𝕜, ofRealLI_apply, hux,
      RCLike.ofReal_one] using hc
  exact hone_ext.2 h1_mem h2_mem ⟨a, b, ha, hb, hab, hval⟩

private lemma opNorm_add_opNorm_mulZeroAtInfty_le_one {φ : StrongDual 𝕜 C₀(X, 𝕜)}
    (hφ_norm : ‖φ‖ = 1) {u : X →ᵇ ℝ} (hu : ∀ z : X, 0 ≤ u z ∧ u z ≤ 1) :
    ‖φ.comp (BoundedContinuousFunction.mulZeroAtInftyCLM
        ((RCLike.ofRealCLM (K := 𝕜)).compLeftContinuousBounded X u))‖ +
      ‖φ.comp (BoundedContinuousFunction.mulZeroAtInftyCLM
        ((RCLike.ofRealCLM (K := 𝕜)).compLeftContinuousBounded X (1 - u)))‖ ≤ 1 := by
  let ofRealBCF : (X →ᵇ ℝ) →L[ℝ] X →ᵇ 𝕜 :=
    (RCLike.ofRealCLM (K := 𝕜)).compLeftContinuousBounded X
  set ψ₁ := φ.comp (BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF u))
  set ψ₂ := φ.comp (BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF (1 - u)))
  have hunit : ∀ f₁ f₂ : C₀(X, 𝕜), ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 → ‖ψ₁ f₁‖ + ‖ψ₂ f₂‖ ≤ 1 := by
    intro f₁ f₂ hf₁ hf₂
    obtain ⟨α₁, hα₁_norm, hα₁_mul⟩ := RCLike.exists_norm_eq_mul_self (ψ₁ f₁)
    obtain ⟨α₂, hα₂_norm, hα₂_mul⟩ := RCLike.exists_norm_eq_mul_self (ψ₂ f₂)
    let h : C₀(X, 𝕜) :=
      α₁ • BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF u) f₁ +
        α₂ • BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF (1 - u)) f₂
    have hh_norm : ‖h‖ ≤ 1 := (norm_le zero_le_one).mpr fun z ↦ by
      refine (norm_add_le _ _).trans ?_
      change ‖α₁ * ((u z : 𝕜) * f₁ z)‖ + ‖α₂ * (((1 - u z : ℝ) : 𝕜) * f₂ z)‖ ≤ 1
      rw [norm_mul, norm_mul, hα₁_norm, one_mul, RCLike.norm_ofReal, abs_of_nonneg (hu z).1,
        norm_mul, norm_mul, hα₂_norm, one_mul, RCLike.norm_ofReal,
        abs_of_nonneg (sub_nonneg.mpr (hu z).2)]
      nlinarith [(norm_coe_le_norm f₁ z).trans hf₁, (norm_coe_le_norm f₂ z).trans hf₂,
        (hu z).1, (hu z).2]
    have hφh : φ h = ((‖ψ₁ f₁‖ + ‖ψ₂ f₂‖ : ℝ) : 𝕜) := by
      change φ (α₁ • BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF u) f₁ +
        α₂ • BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF (1 - u)) f₂) = _
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change α₁ * ψ₁ f₁ + α₂ * ψ₂ f₂ = _
      rw [← hα₁_mul, ← hα₂_mul, RCLike.ofReal_add]
    have hle : ‖φ h‖ ≤ 1 := (φ.le_opNorm h).trans (by rw [hφ_norm, one_mul]; exact hh_norm)
    rwa [hφh, RCLike.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hle
  have hψ₁_le : ∀ f₂ : C₀(X, 𝕜), ‖f₂‖ ≤ 1 → ‖ψ₁‖ ≤ 1 - ‖ψ₂ f₂‖ := fun f₂ hf₂ ↦
    ContinuousLinearMap.opNorm_le_of_unit_norm (by simpa using hunit 0 f₂ (by simp) hf₂)
      fun f₁ hf₁ ↦ le_sub_iff_add_le.mpr (hunit f₁ f₂ hf₁.le hf₂)
  have hψ₂_le : ‖ψ₂‖ ≤ 1 - ‖ψ₁‖ :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (by simpa using hψ₁_le 0 (by simp))
      fun f₂ hf₂ ↦ le_sub_comm.mp (hψ₁_le f₂ hf₂.le)
  linarith

private lemma exists_smul_of_mem_extremePoints_dual_of_Icc {φ : StrongDual 𝕜 C₀(X, 𝕜)}
    (hφ : φ ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 C₀(X, 𝕜)) 1))
    (hφ_norm : ‖φ‖ = 1) {u : X →ᵇ ℝ} (hu : ∀ z : X, 0 ≤ u z ∧ u z ≤ 1) :
    ∃ c : 𝕜, ∀ f : C₀(X, 𝕜),
      φ (BoundedContinuousFunction.mulZeroAtInftyCLM
        ((RCLike.ofRealCLM (K := 𝕜)).compLeftContinuousBounded X u) f) = c * φ f := by
  let ofRealBCF : (X →ᵇ ℝ) →L[ℝ] X →ᵇ 𝕜 :=
    (RCLike.ofRealCLM (K := 𝕜)).compLeftContinuousBounded X
  set ψ₁ := φ.comp (BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF u))
  set ψ₂ := φ.comp (BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF (1 - u)))
  have hsum : ψ₁ + ψ₂ = φ := by
    ext f
    change φ (BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF u) f) +
      φ (BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF (1 - u)) f) = φ f
    rw [← map_add]
    congr 1
    ext z
    simp [ofRealBCF, RCLike.ofRealCLM_apply, sub_mul]
  have hnorm_sum : ‖ψ₁‖ + ‖ψ₂‖ = 1 :=
    le_antisymm (opNorm_add_opNorm_mulZeroAtInfty_le_one hφ_norm hu)
      (by calc 1 = ‖ψ₁ + ψ₂‖ := by rw [hsum, hφ_norm]
               _ ≤ ‖ψ₁‖ + ‖ψ₂‖ := norm_add_le ψ₁ ψ₂)
  suffices ∃ c : 𝕜, ψ₁ = c • φ by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, fun f ↦ by
      simpa only [ψ₁, ContinuousLinearMap.comp_apply, _root_.smul_apply,
        smul_eq_mul] using DFunLike.congr_fun hc f⟩
  set t : ℝ := ‖ψ₁‖
  by_cases ht0 : t = 0
  · have hψ₁0 : ψ₁ = 0 := (ContinuousLinearMap.opNorm_zero_iff ψ₁).1 ht0
    exact ⟨0, by rw [hψ₁0]; symm; exact zero_smul 𝕜 φ⟩
  · by_cases ht1 : t = 1
    · have hψ₂_norm : ‖ψ₂‖ = 0 := by linarith
      have hψ₂0 : ψ₂ = 0 := (ContinuousLinearMap.opNorm_zero_iff ψ₂).1 hψ₂_norm
      exact ⟨1, by rw [one_smul, ← hsum, hψ₂0, add_zero]⟩
    · have ht_pos : 0 < t := lt_of_le_of_ne (norm_nonneg ψ₁) (Ne.symm ht0)
      have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne (by linarith [norm_nonneg ψ₂]) ht1)
      let η₁ : StrongDual 𝕜 C₀(X, 𝕜) := t⁻¹ • ψ₁
      let η₂ : StrongDual 𝕜 C₀(X, 𝕜) := (1 - t)⁻¹ • ψ₂
      have hη₁_mem : η₁ ∈ Metric.closedBall (0 : StrongDual 𝕜 C₀(X, 𝕜)) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr ht_pos), inv_mul_cancel₀ ht0]
      have hη₂_mem : η₂ ∈ Metric.closedBall (0 : StrongDual 𝕜 C₀(X, 𝕜)) 1 := by
        have hψ₂_eq : ‖ψ₂‖ = 1 - t := by linarith
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr h1t_pos), hψ₂_eq, inv_mul_cancel₀ h1t_pos.ne']
      have hseg : φ ∈ openSegment ℝ η₁ η₂ :=
        ⟨t, 1 - t, ht_pos, h1t_pos, add_sub_cancel t 1, by
          simp only [η₁, η₂, smul_smul, mul_inv_cancel₀ ht0, mul_inv_cancel₀ h1t_pos.ne',
            one_smul, hsum]⟩
      have hη₁_eq : η₁ = φ := hφ.2 hη₁_mem hη₂_mem hseg
      refine ⟨(t : 𝕜), ?_⟩
      calc
        ψ₁ = t • η₁ := by simp [η₁, smul_smul, ht0]
        _ = (t : 𝕜) • φ := by rw [hη₁_eq]; ext f; exact (RCLike.real_smul_eq_coe_mul t (φ f))

private lemma exists_smul_of_mem_extremePoints_dual_bcf {φ : StrongDual 𝕜 C₀(X, 𝕜)}
    (hφ : φ ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 C₀(X, 𝕜)) 1))
    (hφ_norm : ‖φ‖ = 1) (m : X →ᵇ 𝕜) :
    ∃ c : 𝕜, ∀ f : C₀(X, 𝕜), φ (BoundedContinuousFunction.mulZeroAtInftyCLM m f) = c * φ f := by
  let ofRealBCF : (X →ᵇ ℝ) →L[ℝ] X →ᵇ 𝕜 :=
    (RCLike.ofRealCLM (K := 𝕜)).compLeftContinuousBounded X
  have hnonneg : ∀ v : X →ᵇ ℝ, (∀ z : X, 0 ≤ v z) → ∃ c : 𝕜, ∀ f : C₀(X, 𝕜),
      φ (BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF v) f) = c * φ f := by
    intro v hv
    by_cases hv0 : ‖v‖ = 0
    · refine ⟨0, fun f ↦ ?_⟩
      simp [norm_eq_zero.mp hv0]
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      let u : X →ᵇ ℝ := ‖v‖⁻¹ • v
      have hu : ∀ z : X, 0 ≤ u z ∧ u z ≤ 1 := fun z ↦
        ⟨mul_nonneg (inv_nonneg.mpr hv_pos.le) (hv z),
          (mul_le_mul_of_nonneg_left ((le_abs_self (v z)).trans (v.norm_coe_le_norm z))
            (inv_nonneg.mpr hv_pos.le)).trans_eq (inv_mul_cancel₀ hv0)⟩
      obtain ⟨c, hc⟩ := exists_smul_of_mem_extremePoints_dual_of_Icc hφ hφ_norm hu
      refine ⟨(‖v‖ : 𝕜) * c, fun f ↦ ?_⟩
      have hmul : BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF v) f =
          (‖v‖ : 𝕜) • BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF u) f := by
        ext z
        change (v z : 𝕜) * f z = (‖v‖ : 𝕜) * (((‖v‖⁻¹ * v z : ℝ) : 𝕜) * f z)
        rw [← mul_assoc, ← RCLike.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hv0, one_mul]
      rw [hmul, map_smul, hc f, smul_eq_mul, mul_assoc]
  have hreal : ∀ v : X →ᵇ ℝ, ∃ c : 𝕜, ∀ f : C₀(X, 𝕜),
      φ (BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF v) f) = c * φ f := by
    intro v
    let v_shift : X →ᵇ ℝ := v + ‖v‖ • (1 : X →ᵇ ℝ)
    have hv_shift_nonneg : ∀ z : X, 0 ≤ v_shift z := fun z ↦ by
      have hvz : |v z| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using v.norm_coe_le_norm z
      change 0 ≤ v z + ‖v‖ * 1
      linarith [neg_abs_le (v z)]
    obtain ⟨c₁, hc₁⟩ := hnonneg v_shift hv_shift_nonneg
    refine ⟨c₁ - (‖v‖ : 𝕜), fun f ↦ ?_⟩
    have hsplit : BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF v) f =
        BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF v_shift) f -
          (‖v‖ : 𝕜) • f := by
      ext z
      change (v z : 𝕜) * f z = ((v z + ‖v‖ * 1 : ℝ) : 𝕜) * f z - (‖v‖ : 𝕜) * f z
      push_cast
      ring
    rw [hsplit, map_sub, map_smul, hc₁ f, smul_eq_mul, sub_mul]
  let m_re : X →ᵇ ℝ := RCLike.reCLM.compLeftContinuousBounded X m
  let m_im : X →ᵇ ℝ := RCLike.imCLM.compLeftContinuousBounded X m
  obtain ⟨c₁, hc₁⟩ := hreal m_re
  obtain ⟨c₂, hc₂⟩ := hreal m_im
  refine ⟨c₁ + RCLike.I * c₂, fun f ↦ ?_⟩
  have hsplit : BoundedContinuousFunction.mulZeroAtInftyCLM m f =
      BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF m_re) f +
        (RCLike.I : 𝕜) • BoundedContinuousFunction.mulZeroAtInftyCLM (ofRealBCF m_im) f := by
    ext z
    change m z * f z =
      (RCLike.re (m z) : 𝕜) * f z + RCLike.I * ((RCLike.im (m z) : 𝕜) * f z)
    rw [← mul_assoc, mul_comm RCLike.I, ← add_mul, RCLike.re_add_im]
  rw [hsplit, map_add, map_smul, hc₁ f, hc₂ f, smul_eq_mul, add_mul, mul_assoc]

end ArensKelleyGeneralHelpers

section ArensKelleyLCHHelpers

variable {X 𝕜 : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [RCLike 𝕜]

private lemma apply_eq_zero_of_combo_evalCLM_of_norm_le_one {x : X}
    {ψ₁ ψ₂ : StrongDual 𝕜 C₀(X, 𝕜)} (hψ₁ : ‖ψ₁‖ ≤ 1) (hψ₂ : ‖ψ₂‖ ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hcomb : a • ψ₁ + b • ψ₂ = evalCLM 𝕜 x)
    {f : C₀(X, 𝕜)} (hfx : f x = 0) (hf_norm : ‖f‖ ≤ 1) :
    ψ₁ f = 0 := by
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  let U : Set X := {z : X | ‖f z‖ < ε}
  obtain ⟨u, hux, hu_supp, hu_Icc⟩ :=
    exists_apply_eq_one_of_isOpen (isOpen_lt (map_continuous f).norm continuous_const)
      (show x ∈ U by simp [U, hfx, hε])
  let u_𝕜 : C₀(X, 𝕜) := ofRealLI X 𝕜 u
  have hψ₁_u : ψ₁ u_𝕜 = 1 :=
    apply_bump_eq_one_of_combo_evalCLM hψ₁ hψ₂ ha hb hab hcomb hu_Icc hux
  let g : C₀(X, 𝕜) := f - u_𝕜 * f
  have hpm_norm : ‖u_𝕜 + g‖ ≤ 1 ∧ ‖u_𝕜 - g‖ ≤ 1 := by
    have hpt : ∀ z : X, ‖(u_𝕜 + g) z‖ ≤ 1 ∧ ‖(u_𝕜 - g) z‖ ≤ 1 := fun z ↦ by
      have h1u_nonneg : 0 ≤ 1 - u z := sub_nonneg.mpr (hu_Icc z).2
      have hgz_norm : ‖g z‖ ≤ 1 - u z := by
        have hgz : g z = ((1 - u z : ℝ) : 𝕜) * f z := by
          change f z - (u z : 𝕜) * f z = ((1 - u z : ℝ) : 𝕜) * f z
          rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_mul, one_mul]
        rw [hgz, norm_mul, RCLike.norm_ofReal, abs_of_nonneg h1u_nonneg]
        exact mul_le_of_le_one_right h1u_nonneg ((norm_coe_le_norm f z).trans hf_norm)
      have huz_norm : ‖u_𝕜 z‖ = u z := by
        rw [ofRealLI_apply, RCLike.norm_ofReal, abs_of_nonneg (hu_Icc z).1]
      exact ⟨(norm_add_le (u_𝕜 z) (g z)).trans (by linarith),
        (norm_sub_le (u_𝕜 z) (g z)).trans (by linarith)⟩
    exact ⟨(norm_le zero_le_one).mpr fun z ↦ (hpt z).1,
      (norm_le zero_le_one).mpr fun z ↦ (hpt z).2⟩
  let w : 𝕜 := ψ₁ g
  have hw_add : ‖(1 : 𝕜) + w‖ ≤ 1 := by
    have heq : (1 : 𝕜) + w = ψ₁ (u_𝕜 + g) := by rw [map_add, hψ₁_u]
    rw [heq]
    exact (ψ₁.le_opNorm (u_𝕜 + g)).trans (by nlinarith [norm_nonneg (u_𝕜 + g), hpm_norm.1])
  have hw_sub : ‖(1 : 𝕜) - w‖ ≤ 1 := by
    have heq : (1 : 𝕜) - w = ψ₁ (u_𝕜 - g) := by rw [map_sub, hψ₁_u]
    rw [heq]
    exact (ψ₁.le_opNorm (u_𝕜 - g)).trans (by nlinarith [norm_nonneg (u_𝕜 - g), hpm_norm.2])
  have hw_zero : w = 0 := by
    have hpar := parallelogram_law_with_norm ℝ (1 : 𝕜) w
    rw [norm_one] at hpar
    have hadd_sq : ‖(1 : 𝕜) + w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((1 : 𝕜) + w)]
    have hsub_sq : ‖(1 : 𝕜) - w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((1 : 𝕜) - w)]
    have hw_sq : ‖w‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg ‖w‖)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq)
  have huf_norm : ‖u_𝕜 * f‖ ≤ ε := (norm_le hε.le).mpr fun z ↦ by
    rw [_root_.mul_apply, ofRealLI_apply, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hu_Icc z).1]
    by_cases hzU : z ∈ U
    · have hfz : ‖f z‖ ≤ ε := le_of_lt hzU
      exact (mul_le_mul_of_nonneg_right (hu_Icc z).2 (norm_nonneg _)).trans (by linarith)
    · rw [hu_supp z hzU, zero_mul]
      exact hε.le
  have hf_split : ψ₁ f = ψ₁ (u_𝕜 * f) := by
    have hfg : f = g + u_𝕜 * f := by simp [g]
    conv_lhs => rw [hfg]
    rw [map_add, show ψ₁ g = 0 from hw_zero, zero_add]
  rw [hf_split]
  exact (ψ₁.le_opNorm (u_𝕜 * f)).trans (by nlinarith [norm_nonneg (u_𝕜 * f)])

private lemma evalCLM_mem_extremePoints_dual_closedBall_one (x : X) :
    (evalCLM 𝕜 x : StrongDual 𝕜 C₀(X, 𝕜)) ∈
      Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 C₀(X, 𝕜)) 1) := by
  refine mem_extremePoints_iff_left.mpr ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_evalCLM]
  · rintro ψ₁ hψ₁ ψ₂ hψ₂ ⟨a, b, ha, hb, hab, hcomb⟩
    rw [mem_closedBall_zero_iff] at hψ₁ hψ₂
    have hker : ∀ k : C₀(X, 𝕜), k x = 0 → ψ₁ k = 0 := fun k hkx ↦ by
      by_cases hk0 : ‖k‖ = 0
      · rw [norm_eq_zero.mp hk0, map_zero]
      · have hk_pos : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg k) (Ne.symm hk0)
        let k' : C₀(X, 𝕜) := (‖k‖⁻¹ : ℝ) • k
        have hk'_norm : ‖k'‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos), inv_mul_cancel₀ hk0]
        have hψ₁k' : ψ₁ k' = 0 :=
          apply_eq_zero_of_combo_evalCLM_of_norm_le_one hψ₁ hψ₂ ha hb hab hcomb
            (by simp [k', hkx]) hk'_norm
        have hk_eq : k = ‖k‖ • k' := by simp [k', smul_smul, hk0]
        rw [hk_eq, ψ₁.map_smul_of_tower, hψ₁k', smul_zero]
    obtain ⟨u, hux, -, hu_Icc⟩ := exists_apply_eq_one_of_isOpen isOpen_univ (Set.mem_univ x)
    let u_𝕜 : C₀(X, 𝕜) := ofRealLI X 𝕜 u
    have hψ₁_u : ψ₁ u_𝕜 = 1 :=
      apply_bump_eq_one_of_combo_evalCLM hψ₁ hψ₂ ha hb hab hcomb hu_Icc hux
    ext h
    have hhx : (h - h x • u_𝕜) x = 0 := by simp [u_𝕜, hux]
    have hzero := hker (h - h x • u_𝕜) hhx
    rw [map_sub, map_smul, hψ₁_u, smul_eq_mul, mul_one, sub_eq_zero] at hzero
    rw [evalCLM_apply]
    exact hzero

private lemma smul_evalCLM_mem_extremePoints_dual_closedBall_one (x : X) {ζ : 𝕜}
    (hζ : ‖ζ‖ = 1) :
    ζ • (evalCLM 𝕜 x : StrongDual 𝕜 C₀(X, 𝕜)) ∈
      Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 C₀(X, 𝕜)) 1) := by
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  let scaleLIE : StrongDual 𝕜 C₀(X, 𝕜) ≃ₗᵢ[ℝ] StrongDual 𝕜 C₀(X, 𝕜) :=
    { toFun := fun ψ ↦ ζ • ψ
      invFun := fun ψ ↦ ζ⁻¹ • ψ
      left_inv := fun ψ ↦ inv_smul_smul₀ hζ_ne ψ
      right_inv := fun ψ ↦ smul_inv_smul₀ hζ_ne ψ
      map_add' := fun ψ₁ ψ₂ ↦ smul_add ζ ψ₁ ψ₂
      map_smul' := fun r ψ ↦ by rw [RingHom.id_apply, smul_comm ζ r ψ]
      norm_map' := fun ψ ↦ by change ‖ζ • ψ‖ = ‖ψ‖; rw [norm_smul, hζ, one_mul] }
  exact scaleLIE.mem_extremePoints_closedBall_iff.mpr
    (evalCLM_mem_extremePoints_dual_closedBall_one x)

private noncomputable def charOfExtremeDual (φ : StrongDual 𝕜 C₀(X, 𝕜)) {f₀ : C₀(X, 𝕜)}
    (hf₀ : φ f₀ ≠ 0)
    (hmult : ∀ g f : C₀(X, 𝕜), φ (g * f) = (φ (g * f₀) * (φ f₀)⁻¹) * φ f) :
    C₀(X, 𝕜) →ₙₐ[𝕜] 𝕜 where
  toFun g := φ (g * f₀) * (φ f₀)⁻¹
  map_smul' r g := by
    simp only [MonoidHom.id_apply, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
  map_zero' := by simp
  map_add' g₁ g₂ := by simp [add_mul, map_add]
  map_mul' g₁ g₂ := mul_right_cancel₀ hf₀ <| by
    calc
      (φ ((g₁ * g₂) * f₀) * (φ f₀)⁻¹) * φ f₀
          = φ (g₁ * (g₂ * f₀)) := by rw [inv_mul_cancel_right₀ hf₀, mul_assoc]
      _ = (φ (g₁ * f₀) * (φ f₀)⁻¹) * φ (g₂ * f₀) := hmult g₁ (g₂ * f₀)
      _ = ((φ (g₁ * f₀) * (φ f₀)⁻¹) * (φ (g₂ * f₀) * (φ f₀)⁻¹)) * φ f₀ := by
          rw [mul_assoc ((φ (g₁ * f₀) * (φ f₀)⁻¹)), inv_mul_cancel_right₀ hf₀]

private lemma charOfExtremeDual_ne_zero {φ : StrongDual 𝕜 C₀(X, 𝕜)} (hφ_norm : ‖φ‖ = 1)
    {f₀ : C₀(X, 𝕜)} (hf₀ : φ f₀ ≠ 0)
    (hmult : ∀ g f : C₀(X, 𝕜), φ (g * f) = (φ (g * f₀) * (φ f₀)⁻¹) * φ f) :
    charOfExtremeDual φ hf₀ hmult ≠ 0 := by
  intro hψ0
  obtain ⟨h, hh⟩ :=
    Metric.denseRange_iff.mp CompactlySupportedContinuousMap.denseRange_toZeroAtInfty
      f₀ ‖φ f₀‖ (norm_pos_iff.mpr hf₀)
  obtain ⟨e₀, he₀_one, -, -⟩ :=
    exists_eqOn_one_of_isCompact_subset_isOpen h.hasCompactSupport
      isOpen_univ (Set.subset_univ _)
  let e : C₀(X, 𝕜) := ofRealLI X 𝕜 e₀
  have heh : e * h.toZeroAtInfty = h.toZeroAtInfty := by
    ext z
    change (e₀ z : 𝕜) * h z = h z
    by_cases hhz : h z = 0
    · simp [hhz]
    · rw [he₀_one (subset_tsupport h hhz), Pi.one_apply, RCLike.ofReal_one, one_mul]
  have hφh_zero : φ h.toZeroAtInfty = 0 := by
    have hm : φ (e * h.toZeroAtInfty) = charOfExtremeDual φ hf₀ hmult e * φ h.toZeroAtInfty :=
      hmult e _
    rw [← heh, hm, hψ0, NonUnitalAlgHom.zero_apply, zero_mul]
  have hlt : ‖φ f₀‖ < ‖φ f₀‖ := by
    calc
      ‖φ f₀‖ = ‖φ (f₀ - h.toZeroAtInfty)‖ := by rw [map_sub, hφh_zero, sub_zero]
      _ ≤ ‖φ‖ * ‖f₀ - h.toZeroAtInfty‖ := φ.le_opNorm _
      _ = dist f₀ h.toZeroAtInfty := by rw [hφ_norm, one_mul, dist_eq_norm]
      _ < ‖φ f₀‖ := hh
  exact lt_irrefl _ hlt

end ArensKelleyLCHHelpers

section ArensKelley

variable {X 𝕜 : Type*} [TopologicalSpace X] [Nonempty X] [LocallyCompactSpace X] [T2Space X]
  [RCLike 𝕜]

private lemma norm_eq_one_of_mem_extremePoints_dual {φ : StrongDual 𝕜 C₀(X, 𝕜)}
    (hφ : φ ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 C₀(X, 𝕜)) 1)) :
    ‖φ‖ = 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hφ_le : ‖φ‖ ≤ 1 := mem_closedBall_zero_iff.mp hφ.1
  by_contra hne
  have h1_pos : 0 < 1 - ‖φ‖ := sub_pos.mpr (lt_of_le_of_ne hφ_le hne)
  let δ : StrongDual 𝕜 C₀(X, 𝕜) := (1 - ‖φ‖) • evalCLM 𝕜 x₀
  have hδ_norm : ‖δ‖ = 1 - ‖φ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1_pos, norm_evalCLM, mul_one]
  have hsub : φ - δ ∈ Metric.closedBall (0 : StrongDual 𝕜 C₀(X, 𝕜)) 1 :=
    mem_closedBall_zero_iff.mpr ((norm_sub_le φ δ).trans (by linarith))
  have hadd : φ + δ ∈ Metric.closedBall (0 : StrongDual 𝕜 C₀(X, 𝕜)) 1 :=
    mem_closedBall_zero_iff.mpr ((norm_add_le φ δ).trans (by linarith))
  have hseg : φ ∈ openSegment ℝ (φ - δ) (φ + δ) :=
    ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, by
      ext g
      rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, _root_.sub_apply,
        _root_.add_apply, ← smul_add, sub_add_add_cancel, ← two_smul ℝ (φ g), smul_smul]
      norm_num⟩
  have heq : φ - δ = φ := (mem_extremePoints_iff_left.mp hφ).2 (φ - δ) hsub (φ + δ) hadd hseg
  have hδ0 : δ = 0 := by
    ext g
    have hg := DFunLike.congr_fun heq g
    rw [_root_.sub_apply] at hg
    exact sub_eq_self.mp hg
  rw [hδ0, ContinuousLinearMap.opNorm_zero] at hδ_norm
  linarith

/-- **Arens–Kelley theorem for $C_0(X, \mathbb{K})^*$.** On a nonempty locally compact Hausdorff
space `X` over `RCLike 𝕜`, a continuous linear functional `φ : StrongDual 𝕜 C₀(X, 𝕜)` is a real
extreme point of the closed unit ball if and only if `φ = ζ • evalCLM 𝕜 x` for some `x : X` and
`ζ : 𝕜` with `‖ζ‖ = 1`. -/
theorem mem_extremePoints_dual_closedBall_one_iff {φ : StrongDual 𝕜 C₀(X, 𝕜)} :
    φ ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 C₀(X, 𝕜)) 1) ↔
      ∃ (x : X) (ζ : 𝕜), ‖ζ‖ = 1 ∧ φ = ζ • evalCLM 𝕜 x := by
  constructor
  · intro hφ
    have hφ_norm : ‖φ‖ = 1 := norm_eq_one_of_mem_extremePoints_dual hφ
    obtain ⟨f₀, hf₀⟩ : ∃ f₀ : C₀(X, 𝕜), φ f₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : φ = 0 := ContinuousLinearMap.ext hall
      rw [h0, ContinuousLinearMap.opNorm_zero] at hφ_norm
      exact zero_ne_one hφ_norm
    have hmult : ∀ g f : C₀(X, 𝕜), φ (g * f) = (φ (g * f₀) * (φ f₀)⁻¹) * φ f := by
      intro g f
      obtain ⟨c, hc⟩ := exists_smul_of_mem_extremePoints_dual_bcf hφ hφ_norm g.toBCF
      have hgf : ∀ h : C₀(X, 𝕜), BoundedContinuousFunction.mulZeroAtInftyCLM g.toBCF h = g * h :=
        fun _ ↦ by ext; rfl
      have hcf : φ (g * f) = c * φ f := by rw [← hgf f, hc f]
      have hcf₀ : φ (g * f₀) = c * φ f₀ := by rw [← hgf f₀, hc f₀]
      have hc_eq : c = φ (g * f₀) * (φ f₀)⁻¹ := by
        rw [hcf₀, mul_assoc, mul_inv_cancel₀ hf₀, mul_one]
      rw [hcf, hc_eq]
    let ψ : C₀(X, 𝕜) →ₙₐ[𝕜] 𝕜 := charOfExtremeDual φ hf₀ hmult
    obtain ⟨x, hx, -⟩ :=
      existsUnique_eval_of_nonUnitalAlgHom (charOfExtremeDual_ne_zero hφ_norm hf₀ hmult)
    obtain ⟨V, u₀, -, hxV, hu₀V, -⟩ :=
      BoundedContinuousFunction.exists_zeroAtInfty_eq_one_on_nhds (𝕜 := 𝕜) x
    let ζ : 𝕜 := φ u₀
    have hφ_eq : φ = ζ • evalCLM 𝕜 x := by
      ext f
      rw [_root_.smul_apply, evalCLM_apply, smul_eq_mul]
      calc
        φ f = 1 * φ f := (one_mul _).symm
        _ = u₀ x * φ f := by rw [hu₀V x hxV]
        _ = ψ u₀ * φ f := by rw [hx u₀]
        _ = φ (u₀ * f) := (hmult u₀ f).symm
        _ = φ (f * u₀) := by rw [mul_comm]
        _ = ψ f * φ u₀ := hmult f u₀
        _ = ζ * f x := by rw [hx f, mul_comm]
    have hζ_norm : ‖ζ‖ = 1 := by
      have hn : ‖ζ • (evalCLM 𝕜 x : StrongDual 𝕜 C₀(X, 𝕜))‖ = 1 := by rw [← hφ_eq, hφ_norm]
      rwa [norm_smul, norm_evalCLM, mul_one] at hn
    exact ⟨x, ζ, hζ_norm, hφ_eq⟩
  · rintro ⟨x, ζ, hζ, rfl⟩
    exact smul_evalCLM_mem_extremePoints_dual_closedBall_one x hζ

/-- Set-equality form of `ZeroAtInftyContinuousMap.mem_extremePoints_dual_closedBall_one_iff`. -/
theorem extremePoints_dual_closedBall_one_eq :
    Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 C₀(X, 𝕜)) 1) =
      {φ : StrongDual 𝕜 C₀(X, 𝕜) | ∃ (x : X) (ζ : 𝕜), ‖ζ‖ = 1 ∧ φ = ζ • evalCLM 𝕜 x} :=
  Set.ext fun _ ↦ mem_extremePoints_dual_closedBall_one_iff

end ArensKelley

end ZeroAtInftyContinuousMap

namespace ContinuousMap

section ArensKelley

variable {X 𝕜 : Type*} [TopologicalSpace X] [Nonempty X] [CompactSpace X] [T2Space X] [RCLike 𝕜]

/-- **Arens–Kelley theorem for $C(X, \mathbb{K})^*$.** On a nonempty compact Hausdorff space `X`
over `RCLike 𝕜`, a continuous linear functional `φ : StrongDual 𝕜 C(X, 𝕜)` is a real extreme point
of the closed unit ball if and only if `φ = ζ • ContinuousMap.evalCLM 𝕜 x` for some `x : X` and
`ζ : 𝕜` with `‖ζ‖ = 1`. -/
theorem mem_extremePoints_dual_closedBall_one_iff {φ : StrongDual 𝕜 C(X, 𝕜)} :
    φ ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 C(X, 𝕜)) 1) ↔
      ∃ (x : X) (ζ : 𝕜), ‖ζ‖ = 1 ∧ φ = ζ • ContinuousMap.evalCLM 𝕜 x := by
  let e : C(X, 𝕜) ≃ₗᵢ[𝕜] C₀(X, 𝕜) := liftZeroAtInftyLinearIsometryEquiv X 𝕜 𝕜
  rw [← e.dualReal.symm.mem_extremePoints_closedBall_iff,
    ZeroAtInftyContinuousMap.mem_extremePoints_dual_closedBall_one_iff]
  refine exists_congr fun x ↦ exists_congr fun ζ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    ext f
    have hf := DFunLike.congr_fun h (e f)
    rw [LinearIsometryEquiv.dualReal_symm_apply, e.symm_apply_apply, _root_.smul_apply,
      ZeroAtInftyContinuousMap.evalCLM_apply] at hf
    rw [_root_.smul_apply, ContinuousMap.evalCLM_apply]
    exact hf
  · rintro rfl
    ext g
    rw [LinearIsometryEquiv.dualReal_symm_apply, _root_.smul_apply, ContinuousMap.evalCLM_apply,
      _root_.smul_apply, ZeroAtInftyContinuousMap.evalCLM_apply]
    rfl

/-- Set-equality form of `ContinuousMap.mem_extremePoints_dual_closedBall_one_iff`. -/
theorem extremePoints_dual_closedBall_one_eq :
    Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 C(X, 𝕜)) 1) =
      {φ : StrongDual 𝕜 C(X, 𝕜) |
        ∃ (x : X) (ζ : 𝕜), ‖ζ‖ = 1 ∧ φ = ζ • ContinuousMap.evalCLM 𝕜 x} :=
  Set.ext fun _ ↦ mem_extremePoints_dual_closedBall_one_iff

end ArensKelley

end ContinuousMap
