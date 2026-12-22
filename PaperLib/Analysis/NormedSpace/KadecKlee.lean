module

public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Local Uniform Convexity and the Kadec–Klee Property

This module develops locally uniformly convex spaces and the Kadec–Klee (Radon–Riesz) property on
seminormed and normed spaces, establishing the convexity hierarchy, sequential weak lower
semicontinuity of the norm, the Vyborny–Megginson theorem, and sharpness/separation counterexamples.

## Main declarations

* `NormedSpace.IsLocallyUniformlyConvex`: local uniform convexity of a seminormed group `E` on its
  unit sphere.
* `NormedSpace.exists_forall_sphere_norm_add_le_two_sub`: unit-sphere midpoint bound for locally
  uniformly convex spaces.
* `NormedSpace.exists_forall_closedBall_norm_add_le_two_sub`: closed-ball strengthening of local
  uniform convexity over `ℝ`.
* `NormedSpace.isLocallyUniformlyConvex_iff_tendsto`: sequential characterization of local uniform
  convexity on normed groups.
* `UniformConvexSpace.toIsLocallyUniformlyConvex`, `IsLocallyUniformlyConvex.toStrictConvexSpace`:
  the convexity hierarchy `UniformConvexSpace → IsLocallyUniformlyConvex → StrictConvexSpace`.
* `Submodule.isLocallyUniformlyConvex`, `LinearIsometryEquiv.isLocallyUniformlyConvex_iff`:
  subspace inheritance and linear isometric invariance of local uniform convexity.
* `NormedSpace.HasKadecKlee`: sequential weak-plus-norm convergence implies norm convergence.
* `NormedSpace.tendsto_iff_tendsto_weak_and_tendsto_norm`: equivalence between norm convergence and
  joint weak and norm-value convergence under `HasKadecKlee`.
* `Submodule.hasKadecKlee`, `LinearIsometryEquiv.hasKadecKlee_iff`: subspace inheritance and linear
  isometric invariance of the Kadec–Klee property.
* `NormedSpace.norm_le_liminf_of_tendsto_weak`: sequential weak lower semicontinuity of the norm
  over `ℝ` or `ℂ` (combining with `Filter.Tendsto.isBounded_range_of_toWeakSpace` from `TauCeti`).
* `NormedSpace.IsLocallyUniformlyConvex.hasKadecKlee`: the Vyborny–Megginson theorem that every
  locally uniformly convex normed space over `ℝ` or `ℂ` has the Kadec–Klee property.
* `NormedSpace.isLocallyUniformlyConvex_real`: positive non-vacuity witness on `ℝ`.
* `lp.hasKadecKlee_one`, `NormedSpace.not_strictConvexSpace_lp_one`,
  `NormedSpace.not_isLocallyUniformlyConvex_lp_one`: separation of `HasKadecKlee` from strict and
  local uniform convexity via `ℓ¹`.
* `NormedSpace.not_hasKadecKlee_lp_two_prod_real`: failure of the Kadec–Klee property on the
  supremum-norm product `ℓ²(ℕ; ℝ) × ℝ`.
-/

public section

open Bornology Filter Metric Set
open scoped Topology ENNReal

namespace NormedSpace

/-- A seminormed group `E` is *locally uniformly convex* if for every unit vector `x` and every
`ε > 0`, there exists `δ > 0` such that every unit vector `y` at distance at least `ε` from `x`
satisfies `‖x + y‖ ≤ 2 - δ`. -/
class IsLocallyUniformlyConvex (E : Type*) [SeminormedAddCommGroup E] : Prop where
  /-- Pointwise uniform midpoint strictness on the unit sphere at each anchor `x` with `‖x‖ = 1`. -/
  locally_uniform_convex :
    ∀ ⦃x : E⦄, ‖x‖ = 1 → ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃y : E⦄, ‖y‖ = 1 → ε ≤ ‖x - y‖ → ‖x + y‖ ≤ 2 - δ

section LocallyUniformConvexSeminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Defining characterization of `IsLocallyUniformlyConvex`. -/
@[grind =]
theorem isLocallyUniformlyConvex_iff :
    IsLocallyUniformlyConvex E ↔
      ∀ ⦃x : E⦄, ‖x‖ = 1 → ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃y : E⦄, ‖y‖ = 1 → ε ≤ ‖x - y‖ → ‖x + y‖ ≤ 2 - δ :=
  ⟨fun h ↦ h.locally_uniform_convex, fun h ↦ ⟨h⟩⟩

/-- In a locally uniformly convex seminormed space, for every `x` on the unit sphere and `ε > 0`,
there exists `δ > 0` such that `‖x + y‖ ≤ 2 - δ` for all `y` on the unit sphere with
`ε ≤ ‖x - y‖`. -/
theorem exists_forall_sphere_norm_add_le_two_sub [IsLocallyUniformlyConvex E]
    {x : E} (hx : ‖x‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃y : E⦄, ‖y‖ = 1 → ε ≤ ‖x - y‖ → ‖x + y‖ ≤ 2 - δ :=
  IsLocallyUniformlyConvex.locally_uniform_convex hx hε

/-- **Closed-ball strengthening of local uniform convexity**: in a locally uniformly convex real
seminormed space, for every `x` with `‖x‖ = 1` and `ε > 0`, there exists `δ > 0` such that
`‖x + y‖ ≤ 2 - δ` for every `y` in the closed unit ball `‖y‖ ≤ 1` satisfying `ε ≤ ‖x - y‖`. -/
theorem exists_forall_closedBall_norm_add_le_two_sub [NormedSpace ℝ E] [IsLocallyUniformlyConvex E]
    {x : E} (hx : ‖x‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃y : E⦄, ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖x + y‖ ≤ 2 - δ := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, h⟩ := exists_forall_sphere_norm_add_le_two_sub hx hε2
  set δ' := min (1 / 2) (min (ε / 2) (δ / 2))
  have hδ'pos : 0 < δ' := lt_min one_half_pos (lt_min hε2 (half_pos hδ))
  refine ⟨δ', hδ'pos, fun y hy hxy ↦ ?_⟩
  obtain hy' | hy' := le_or_gt ‖y‖ (1 - δ')
  · calc
      ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
      _ ≤ 1 + (1 - δ') := by linarith
      _ = 2 - δ' := by ring
  · have h1δ' : 0 < 1 - δ' := by
      have : δ' ≤ 1 / 2 := min_le_left _ _
      linarith
    have hy_pos : 0 < ‖y‖ := h1δ'.trans hy'
    set y' := ‖y‖⁻¹ • y
    have hy'_norm : ‖y'‖ = 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.2 hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
    have hy'_dist : ‖y' - y‖ ≤ δ' := by
      have hsub : y' - y = (‖y‖⁻¹ - 1) • y := by
        rw [sub_smul, one_smul]
      have hinv : 1 ≤ ‖y‖⁻¹ := (one_le_inv₀ hy_pos).2 hy
      rw [hsub, norm_smul_of_nonneg (sub_nonneg.2 hinv), sub_mul, inv_mul_cancel₀ hy_pos.ne',
        one_mul]
      linarith
    have hδ'ε : δ' ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ'δ : δ' ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hxy' : ε / 2 ≤ ‖x - y'‖ := by
      have htri : ‖x - y‖ ≤ ‖x - y'‖ + ‖y' - y‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (x - y') (y' - y)
      linarith
    have hsum : ‖x + y'‖ ≤ 2 - δ := h hy'_norm hxy'
    have htri2 : ‖x + y‖ ≤ ‖x + y'‖ + ‖y' - y‖ := by
      have heq : x + y = (x + y') - (y' - y) := by abel
      rw [heq]
      exact norm_sub_le (x + y') (y' - y)
    linarith

end LocallyUniformConvexSeminormed

section LocallyUniformConvexNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- **Sequential criterion for local uniform convexity**: a normed group `E` is locally uniformly
convex if and only if for every unit vector `x` and every sequence `u` on the unit sphere
satisfying `‖x + u n‖ → 2`, one has `u n → x` in norm. -/
theorem isLocallyUniformlyConvex_iff_tendsto :
    IsLocallyUniformlyConvex E ↔
      ∀ x : E, ‖x‖ = 1 → ∀ u : ℕ → E, (∀ n, ‖u n‖ = 1) →
        Tendsto (fun n ↦ ‖x + u n‖) atTop (𝓝 2) → Tendsto u atTop (𝓝 x) := by
  constructor
  · intro hluc x hx u hu hsum
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hconv⟩ := exists_forall_sphere_norm_add_le_two_sub hx hε
    have hev : ∀ᶠ n in atTop, 2 - δ < ‖x + u n‖ :=
      hsum.eventually (Ioi_mem_nhds (sub_lt_self 2 hδ))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    by_contra! hge
    exact (hN n hn).not_ge (hconv (hu n) hge)
  · intro hseq
    refine ⟨fun x hx ε hε ↦ ?_⟩
    by_contra! hbad
    have hex (n : ℕ) : ∃ y : E, ‖y‖ = 1 ∧ ε ≤ ‖x - y‖ ∧ 2 - 1 / ((n : ℝ) + 1) < ‖x + y‖ :=
      hbad (1 / ((n : ℝ) + 1)) (by positivity)
    choose u hu_norm hu_sep hu_add using hex
    have hsum_tendsto : Tendsto (fun n ↦ ‖x + u n‖) atTop (𝓝 2) := by
      have hlow : Tendsto (fun n : ℕ ↦ 2 - 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n ↦ (hu_add n).le) (fun n ↦ ?_)
      calc
        ‖x + u n‖ ≤ ‖x‖ + ‖u n‖ := norm_add_le x (u n)
        _ = 2 := by rw [hx, hu_norm n]; norm_num
    have hutend : Tendsto u atTop (𝓝 x) := hseq x hx u hu_norm hsum_tendsto
    have hclose : ∀ᶠ n in atTop, dist (u n) x < ε :=
      Metric.tendsto_nhds.1 hutend ε hε
    obtain ⟨n, hn⟩ := hclose.exists
    rw [dist_comm, dist_eq_norm] at hn
    exact hn.not_ge (hu_sep n)

/-- Every locally uniformly convex real normed space is strictly convex. -/
instance (priority := 100) IsLocallyUniformlyConvex.toStrictConvexSpace
    [NormedSpace ℝ E] [IsLocallyUniformlyConvex E] : StrictConvexSpace ℝ E :=
  StrictConvexSpace.of_norm_add_ne_two fun _ _ hx hy hxy ↦
    let ⟨_, hδ, h⟩ := exists_forall_sphere_norm_add_le_two_sub hx (norm_sub_pos_iff.2 hxy)
    ((h hy le_rfl).trans_lt (sub_lt_self 2 hδ)).ne

end LocallyUniformConvexNormed

end NormedSpace

namespace UniformConvexSpace

/-- Every uniformly convex seminormed space is locally uniformly convex. -/
instance (priority := 100) toIsLocallyUniformlyConvex
    {E : Type*} [SeminormedAddCommGroup E] [UniformConvexSpace E] :
    NormedSpace.IsLocallyUniformlyConvex E where
  locally_uniform_convex x hx ε hε := by
    obtain ⟨δ, hδ, h⟩ := exists_forall_sphere_dist_add_le_two_sub E hε
    exact ⟨δ, hδ, fun y hy hxy ↦ h hx hy hxy⟩

end UniformConvexSpace

private theorem isLocallyUniformlyConvex_of_linearIsometry {R S E F : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [Module R E] [Module S F] (f : E →ₛₗᵢ[σ] F) [NormedSpace.IsLocallyUniformlyConvex F] :
    NormedSpace.IsLocallyUniformlyConvex E where
  locally_uniform_convex x hx ε hε := by
    obtain ⟨δ, hδ, h⟩ := NormedSpace.exists_forall_sphere_norm_add_le_two_sub
      ((f.norm_map x).trans hx) hε
    refine ⟨δ, hδ, fun y hy hxy ↦ ?_⟩
    simpa only [← map_add, f.norm_map] using
      h ((f.norm_map y).trans hy) (by rwa [← map_sub, f.norm_map])

namespace Submodule

/-- Every submodule of a locally uniformly convex seminormed space is locally uniformly convex with
the induced seminorm. -/
instance isLocallyUniformlyConvex {R E : Type*} [Ring R] [SeminormedAddCommGroup E] [Module R E]
    [NormedSpace.IsLocallyUniformlyConvex E] (s : Submodule R E) :
    NormedSpace.IsLocallyUniformlyConvex s :=
  isLocallyUniformlyConvex_of_linearIsometry s.subtypeₗᵢ

end Submodule

namespace LinearIsometryEquiv

/-- Local uniform convexity is invariant under linear isometric equivalence. -/
theorem isLocallyUniformlyConvex_iff {R S E F : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
    {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module S F]
    (e : E ≃ₛₗᵢ[σ] F) :
    NormedSpace.IsLocallyUniformlyConvex E ↔ NormedSpace.IsLocallyUniformlyConvex F :=
  ⟨fun _ ↦ isLocallyUniformlyConvex_of_linearIsometry e.symm.toLinearIsometry,
    fun _ ↦ isLocallyUniformlyConvex_of_linearIsometry e.toLinearIsometry⟩

end LinearIsometryEquiv

namespace NormedSpace

/-- A seminormed space `E` over a nontrivially normed field `𝕜` has the *Kadec–Klee property*
(or *Radon–Riesz property*) if sequential weak convergence together with convergence of norms
implies norm convergence. -/
class HasKadecKlee (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop where
  /-- Sequential weak convergence plus norm-value convergence implies norm convergence. -/
  tendsto_of_tendsto_weak_of_tendsto_norm :
    ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄,
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) →
      Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖x‖) →
      Tendsto u atTop (𝓝 x)

section KadecKleeGeneral

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Defining characterization of `HasKadecKlee`. -/
@[grind =]
theorem hasKadecKlee_iff :
    HasKadecKlee 𝕜 E ↔
      ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄,
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) →
        Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖x‖) →
        Tendsto u atTop (𝓝 x) :=
  ⟨fun h ↦ h.tendsto_of_tendsto_weak_of_tendsto_norm, fun h ↦ ⟨h⟩⟩

/-- In a space with the Kadec–Klee property over `𝕜`, a sequence converges in norm to `x` if and
only if it converges weakly to `x` and its norms converge to `‖x‖`. -/
theorem tendsto_iff_tendsto_weak_and_tendsto_norm [HasKadecKlee 𝕜 E] {u : ℕ → E} {x : E} :
    Tendsto u atTop (𝓝 x) ↔
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) ∧
        Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖x‖) :=
  ⟨fun h ↦ ⟨((toWeakSpaceCLM 𝕜 E).continuous.tendsto x).comp h, h.norm⟩,
   fun ⟨hw, hn⟩ ↦ HasKadecKlee.tendsto_of_tendsto_weak_of_tendsto_norm hw hn⟩

end KadecKleeGeneral

end NormedSpace

private theorem hasKadecKlee_of_linearIsometry {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (f : E →ₗᵢ[𝕜] F) [NormedSpace.HasKadecKlee 𝕜 F] :
    NormedSpace.HasKadecKlee 𝕜 E where
  tendsto_of_tendsto_weak_of_tendsto_norm u x hweak hnorm := by
    have hfweak : Tendsto (fun n ↦ toWeakSpace 𝕜 F (f (u n))) atTop
        (𝓝 (toWeakSpace 𝕜 F (f x))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak ⊢
      intro g
      exact hweak (g.comp f.toContinuousLinearMap)
    have hfnorm : Tendsto (fun n ↦ ‖f (u n)‖) atTop (𝓝 ‖f x‖) := by
      simpa only [f.norm_map] using hnorm
    have hftend := NormedSpace.HasKadecKlee.tendsto_of_tendsto_weak_of_tendsto_norm hfweak hfnorm
    rw [tendsto_iff_norm_sub_tendsto_zero] at hftend ⊢
    simpa only [← map_sub, f.norm_map] using hftend

namespace LinearIsometryEquiv

/-- The Kadec–Klee property is invariant under `𝕜`-linear isometric equivalence. -/
theorem hasKadecKlee_iff {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) :
    NormedSpace.HasKadecKlee 𝕜 E ↔ NormedSpace.HasKadecKlee 𝕜 F :=
  ⟨fun _ ↦ hasKadecKlee_of_linearIsometry e.symm.toLinearIsometry,
    fun _ ↦ hasKadecKlee_of_linearIsometry e.toLinearIsometry⟩

end LinearIsometryEquiv

namespace Submodule

/-- Every submodule of a space with the Kadec–Klee property inherits the Kadec–Klee property via
its canonical isometric inclusion `M.subtypeₗᵢ`. -/
instance hasKadecKlee {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace.HasKadecKlee 𝕜 E] (M : Submodule 𝕜 E) :
    NormedSpace.HasKadecKlee 𝕜 M :=
  hasKadecKlee_of_linearIsometry M.subtypeₗᵢ

end Submodule

namespace NormedSpace

section WeakLowerSemicontinuity

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Sequential weak lower semicontinuity of the norm**: if `u n` converges weakly to `x` in a
seminormed space over `ℝ` or `ℂ`, then `‖x‖ ≤ liminf (fun n ↦ ‖u n‖) atTop`. -/
theorem norm_le_liminf_of_tendsto_weak {u : ℕ → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x))) :
    ‖x‖ ≤ liminf (fun n ↦ ‖u n‖) atTop := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu.isBounded_range_of_toWeakSpace
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) :=
    (Filter.isBoundedUnder_of ⟨C, fun n ↦ hC (u n) (mem_range_self n)⟩).isCobounded_ge
  obtain ⟨f, hf_norm, hfx⟩ := exists_dual_vector'' 𝕜 x
  have hf_eval : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu f
  have hre_tendsto : Tendsto (fun n ↦ RCLike.re (f (u n))) atTop (𝓝 ‖x‖) := by
    have hre := (RCLike.continuous_re.tendsto (f x)).comp hf_eval
    rwa [hfx, RCLike.ofReal_re] at hre
  have hre_le (n : ℕ) : RCLike.re (f (u n)) ≤ ‖u n‖ :=
    (RCLike.re_le_norm (f (u n))).trans
      ((f.le_opNorm (u n)).trans (mul_le_of_le_one_left (norm_nonneg (u n)) hf_norm))
  have hre_bdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ RCLike.re (f (u n))) :=
    hre_tendsto.isBoundedUnder_ge
  calc
    ‖x‖ = liminf (fun n ↦ RCLike.re (f (u n))) atTop := hre_tendsto.liminf_eq.symm
    _ ≤ liminf (fun n ↦ ‖u n‖) atTop :=
      liminf_le_liminf (Eventually.of_forall hre_le) hre_bdd hcobdd

end WeakLowerSemicontinuity

section VybornyMegginson

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Vyborny–Megginson theorem**: every locally uniformly convex normed space over `ℝ` or `ℂ`
has the Kadec–Klee property. -/
instance (priority := 100) IsLocallyUniformlyConvex.hasKadecKlee
    [IsLocallyUniformlyConvex E] : HasKadecKlee 𝕜 E where
  tendsto_of_tendsto_weak_of_tendsto_norm u x hweak hnorm := by
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [norm_zero] at hnorm
      exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      set w : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      have hev_pos : ∀ᶠ n in atTop, 0 < ‖u n‖ :=
        hnorm.eventually (Ioi_mem_nhds hx_pos)
      classical
      let v : ℕ → E := fun n ↦ if 0 < ‖u n‖ then ((‖u n‖⁻¹ : ℝ) : 𝕜) • u n else w
      have hv_norm (n : ℕ) : ‖v n‖ = 1 := by
        dsimp only [v]
        split_ifs with hn
        · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hn.le),
            inv_mul_cancel₀ hn.ne']
        · exact hw_norm
      have hv_eq : v =ᶠ[atTop] fun n ↦ ((‖u n‖⁻¹ : ℝ) : 𝕜) • u n :=
        hev_pos.mono fun n hn ↦ ite_eq_left hn
      have hinv_tendsto : Tendsto (fun n ↦ ((‖u n‖⁻¹ : ℝ) : 𝕜)) atTop (𝓝 ((‖x‖⁻¹ : ℝ) : 𝕜)) :=
        (RCLike.continuous_ofReal.tendsto ‖x‖⁻¹).comp (hnorm.inv₀ hx_pos.ne')
      have hv_weak : ∀ g : StrongDual 𝕜 E, Tendsto (fun n ↦ g (v n)) atTop (𝓝 (g w)) := by
        intro g
        have hg_u : Tendsto (fun n ↦ g (u n)) atTop (𝓝 (g x)) :=
          TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak g
        have hg_smul : Tendsto (fun n ↦ g (((‖u n‖⁻¹ : ℝ) : 𝕜) • u n)) atTop (𝓝 (g w)) := by
          simpa only [map_smul, smul_eq_mul, w] using hinv_tendsto.mul hg_u
        exact hg_smul.congr' (hv_eq.symm.mono fun n hn ↦ congrArg g hn)
      obtain ⟨f, hf_norm, hfw⟩ := exists_dual_vector 𝕜 w (by rw [hw_norm]; exact one_ne_zero)
      rw [hw_norm, RCLike.ofReal_one] at hfw
      have hre_sum : Tendsto (fun n ↦ RCLike.re (f (w + v n))) atTop (𝓝 2) := by
        have hfeval : Tendsto (fun n ↦ f (w + v n)) atTop (𝓝 (f w + f w)) := by
          simpa only [map_add] using tendsto_const_nhds.add (hv_weak f)
        have hre := (RCLike.continuous_re.tendsto (f w + f w)).comp hfeval
        have htwo : RCLike.re (f w + f w) = 2 := by
          rw [hfw]
          norm_num
        rwa [htwo] at hre
      have hnorm_sum : Tendsto (fun n ↦ ‖w + v n‖) atTop (𝓝 2) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hre_sum tendsto_const_nhds
          (fun n ↦ ?_) (fun n ↦ ?_)
        · exact (RCLike.re_le_norm (f (w + v n))).trans
            ((f.le_opNorm (w + v n)).trans (by rw [hf_norm, one_mul]))
        · calc
            ‖w + v n‖ ≤ ‖w‖ + ‖v n‖ := norm_add_le w (v n)
            _ = 2 := by rw [hw_norm, hv_norm n]; norm_num
      have hv_tendsto : Tendsto v atTop (𝓝 w) :=
        isLocallyUniformlyConvex_iff_tendsto.1 inferInstance w hw_norm v hv_norm hnorm_sum
      have hnorm_K : Tendsto (fun n ↦ (‖u n‖ : 𝕜)) atTop (𝓝 (‖x‖ : 𝕜)) :=
        (RCLike.continuous_ofReal.tendsto ‖x‖).comp hnorm
      have hsmul_tendsto : Tendsto (fun n ↦ (‖u n‖ : 𝕜) • v n) atTop (𝓝 ((‖x‖ : 𝕜) • w)) :=
        hnorm_K.smul hv_tendsto
      have hw_back : (‖x‖ : 𝕜) • w = x := by
        dsimp only [w]
        rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hx_pos.ne', RCLike.ofReal_one,
          one_smul]
      rw [hw_back] at hsmul_tendsto
      refine hsmul_tendsto.congr' (hev_pos.mono fun n hn ↦ ?_)
      dsimp only [v]
      rw [ite_eq_left hn, smul_smul, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ hn.ne', RCLike.ofReal_one, one_smul]

end VybornyMegginson

/-- Positive non-vacuity witness on `ℝ`: the real line is locally uniformly convex and satisfies
the Kadec–Klee property over `ℝ`. -/
theorem isLocallyUniformlyConvex_real : IsLocallyUniformlyConvex ℝ :=
  UniformConvexSpace.toIsLocallyUniformlyConvex

end NormedSpace

namespace lp

/-- **Schur implies Kadec–Klee on `ℓ¹`**: for any index set `ι` and `𝕜 ∈ {ℝ, ℂ}`, the space
`ℓ¹(ι; 𝕜)` has the Kadec–Klee property over `𝕜`. -/
instance hasKadecKlee_one {𝕜 ι : Type*} [RCLike 𝕜] :
    NormedSpace.HasKadecKlee 𝕜 (lp (fun _ : ι ↦ 𝕜) 1) where
  tendsto_of_tendsto_weak_of_tendsto_norm _ _ hweak _ :=
    lp.tendsto_of_tendsto_toWeakSpace_one hweak

end lp

namespace NormedSpace

/-- The real sequence space `ℓ¹(ℕ; ℝ)` is not strictly convex: the distinct unit vectors `e₀` and
`e₁` satisfy `‖e₀ + e₁‖₁ = 2`. -/
theorem not_strictConvexSpace_lp_one :
    ¬ StrictConvexSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
  intro hsc
  let e0 : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
  let e1 : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 1 (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have hne : e0 ≠ e1 := by
    intro h
    have h0 : e0 0 = e1 0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 1 ↦ f 0) h
    simp [e0, e1] at h0
  have hsum : ‖e0 + e1‖ = 2 := by
    have h1 := lp.hasSum_norm_one (e0 + e1)
    have h2 : HasSum (fun i : ℕ ↦ ‖(e0 + e1) i‖) (∑ i ∈ ({0, 1} : Finset ℕ), ‖(e0 + e1) i‖) := by
      refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [e0, e1, hi.1, hi.2]
    have heq := h1.unique h2
    rw [heq, Finset.sum_pair zero_ne_one]
    simp [e0, e1]
    norm_num
  have hlt : ‖(1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1‖ < 1 := by
    have hball := (strictConvex_closedBall ℝ (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1)
      (mem_closedBall_zero_iff.2 he0.le) (mem_closedBall_zero_iff.2 he1.le) hne
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by positivity) (by positivity) (by norm_num)
    rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hball
  have hcombo : ‖(1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1‖ = 1 := by
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by positivity), hsum]
    norm_num
  exact hlt.ne hcombo

/-- The real sequence space `ℓ¹(ℕ; ℝ)` is not locally uniformly convex. -/
theorem not_isLocallyUniformlyConvex_lp_one :
    ¬ IsLocallyUniformlyConvex (lp (fun _ : ℕ ↦ ℝ) 1) :=
  fun h ↦ not_strictConvexSpace_lp_one h.toStrictConvexSpace

/-- **Failure of the Kadec–Klee property on `ℓ²(ℕ; ℝ) × ℝ` with the supremum norm**: the sequence
`u n = (e_n, 1)` converges weakly to `x = (0, 1)` and satisfies `‖u n‖ = 1 = ‖x‖` for every `n`,
yet `‖u n - x‖ = 1` does not tend to `0`. -/
theorem not_hasKadecKlee_lp_two_prod_real :
    ¬ HasKadecKlee ℝ (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) := by
  intro hkk
  let u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 × ℝ := fun n ↦ (lp.single 2 n (1 : ℝ), (1 : ℝ))
  let x : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ := (0, 1)
  have hu_norm (n : ℕ) : ‖u n‖ = 1 := by
    simp [u, Prod.norm_def]
  have hx_norm : ‖x‖ = 1 := by
    simp [x, Prod.norm_def]
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) x)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro F
    let g : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      F.comp (ContinuousLinearMap.inl ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℝ)
    have hsumm : Summable (fun n : ℕ ↦ ‖g (lp.single 2 n (1 : ℝ))‖ ^ (2 : ℝ)) := by
      refine summable_of_sum_le (c := ‖g‖ ^ (2 : ℝ)) (fun n ↦ by positivity) (fun s ↦ ?_)
      simpa using g.sum_norm_lp_single_rpow_le (p := 2) (by simp) s
    have hsq0 : Tendsto (fun n : ℕ ↦ ‖g (lp.single 2 n (1 : ℝ))‖ ^ (2 : ℝ)) atTop (𝓝 0) :=
      hsumm.tendsto_atTop_zero
    have hg0 : Tendsto (fun n : ℕ ↦ g (lp.single 2 n (1 : ℝ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun n ↦ ?_
      rw [Function.comp_apply, Real.rpow_two, Real.sqrt_sq (norm_nonneg _)]
    have hdecomp (n : ℕ) : F (u n) = g (lp.single 2 n (1 : ℝ)) + F x := by
      have heq : u n = (lp.single 2 n (1 : ℝ), (0 : ℝ)) + x := by
        ext <;> simp [u, x]
      rw [heq, map_add]
      rfl
    simpa only [hdecomp, zero_add] using hg0.add tendsto_const_nhds
  have hnorm_tendsto : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖x‖) := by
    simp only [hu_norm, hx_norm]
    exact tendsto_const_nhds
  have hutend : Tendsto u atTop (𝓝 x) :=
    HasKadecKlee.tendsto_of_tendsto_weak_of_tendsto_norm hweak hnorm_tendsto
  have hdist0 : Tendsto (fun n ↦ ‖u n - x‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_sub_nhds_zero_iff.2 hutend)
  have hdist1 (n : ℕ) : ‖u n - x‖ = 1 := by
    have hsub : u n - x = (lp.single 2 n (1 : ℝ), (0 : ℝ)) := by
      ext <;> simp [u, x]
    rw [hsub, Prod.norm_def]
    simp
  simp only [hdist1] at hdist0
  exact zero_ne_one (tendsto_nhds_unique hdist0 (tendsto_const_nhds (x := (1 : ℝ))))

end NormedSpace
