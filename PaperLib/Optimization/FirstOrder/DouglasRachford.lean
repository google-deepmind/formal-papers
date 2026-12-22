/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConvexProjection

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Douglas--Rachford Feasibility Splitting and Relative Inexact Perturbations

Reusable Hilbert and Euclidean Douglas--Rachford convex feasibility splitting infrastructure built
directly on `PaperLib.Optimization.convexProj`, `PaperLib.Optimization.convexReflect`,
`PaperLib.Optimization.inexactProjSet`, `PaperLib.Optimization.inexactReflectSet`,
`IsFirmlyNonexpansive`, `IsAveraged`, `krasnoselskiiMann`, `Metric.IsFejerMonotone`, and
`quasi_fejer_additive`:

1. **Exact Douglas--Rachford operator**: `Optimization.douglasRachfordOp`, reflection-composition
   and projection-update equivalences, $(1/2)$-averagedness, firm nonexpansiveness, $1$-Lipschitz
   continuity, fixed-point and feasibility characterizations, Krasnoselskii--Mann bridge, general
   Hilbert weak convergence via Opial's principle and Browder's demiclosedness, and proper-space
   strong convergence of both iterates and $A$-projections.
2. **Relative inexact Douglas--Rachford operator and quasi-Fejér descent**:
   `Optimization.inexactDouglasRachfordSet`, reflection-set representation, nonemptiness for
   nonnegative tolerances, exact singleton collapse at `(ε, δ) = (0, 0)`, and the one-step
   quasi-Fejér squared-distance inequality relative to any fixed point of `douglasRachfordOp`.
3. **Approximate Douglas--Rachford (`ApDR`) trajectories and global convergence**:
   `Optimization.IsInexactDRSeq`, feasibility invariants, existence from arbitrary feasible anchor
   pairs `(yA₀, yB₀)` and starting vector `x₁`, asymptotic vanishing of anchor gaps and exact
   Douglas--Rachford residuals in general Hilbert spaces, and global strong convergence in
   `[ProperSpace H]` when `2 * (ε (k + 1) + δ (k + 1)) ≤ εbar < 1`.
4. **Two-dimensional Euclidean witnesses**: closed unit disk and intersecting/tangent half-spaces,
   strictly inexact step witness, anisotropic coercive ellipse trajectory witness, and infeasible
   strict separation witness with empty fixed-point set.

## Main declarations

- **Exact Douglas--Rachford operator**: `Optimization.douglasRachfordOp`,
  `Optimization.douglasRachfordOp_def`, `Optimization.douglasRachfordOp_eq_half_comp`,
  `Optimization.douglasRachfordOp_eq_add_sub`, `Optimization.mem_fixedPoints_douglasRachfordOp_iff`,
  `Optimization.fixedPoints_convexReflect_comp_eq_fixedPoints_douglasRachfordOp`,
  `Optimization.mem_fixedPoints_douglasRachfordOp_of_mem_inter`,
  `Optimization.iterate_douglasRachfordOp_eq_krasnoselskiiMann`,
  `Optimization.isAveraged_one_half_douglasRachfordOp`,
  `Optimization.isFirmlyNonexpansive_douglasRachfordOp`,
  `Optimization.lipschitzWith_one_douglasRachfordOp`, `Optimization.continuous_douglasRachfordOp`,
  `Optimization.convexProj_mem_inter_of_mem_fixedPoints_douglasRachfordOp`,
  `Optimization.mem_inter_iff_mem_fixedPoints_douglasRachfordOp_self`,
  `Optimization.nonempty_inter_iff_nonempty_fixedPoints_douglasRachfordOp`,
  `Optimization.existsUnique_tendsto_toWeakSpace_iterate_douglasRachfordOp`,
  `Optimization.exists_mem_fixedPoints_tendsto_iterate_douglasRachfordOp`.
- **Inexact Douglas--Rachford & quasi-Fejér descent**: `Optimization.inexactDouglasRachfordSet`,
  `Optimization.inexactDouglasRachfordSet_def`, `Optimization.mem_inexactDouglasRachfordSet_iff`,
  `Optimization.inexactDouglasRachfordSet_eq_reflect`,
  `Optimization.douglasRachfordOp_mem_inexactDouglasRachfordSet`,
  `Optimization.inexactDouglasRachfordSet_nonempty`,
  `Optimization.inexactDouglasRachfordSet_zero_eq_singleton`,
  `Optimization.norm_sub_sq_le_of_mem_inexactProjSet_douglasRachford`.
- **Approximate Douglas--Rachford (`ApDR`) trajectories**: `Optimization.IsInexactDRSeq`,
  `Optimization.isInexactDRSeq_def`, `Optimization.isInexactDRSeq_iff`,
  `Optimization.IsInexactDRSeq.yA_mem`, `Optimization.IsInexactDRSeq.yB_mem`,
  `Optimization.IsInexactDRSeq.x_succ_mem_inexactDouglasRachfordSet`,
  `Optimization.exists_isInexactDRSeq`,
  `Optimization.tendsto_sub_douglasRachfordOp_zero_of_isInexactDRSeq`,
  `Optimization.exists_tendsto_of_isInexactDRSeq_of_isClosed`,
  `Optimization.exists_tendsto_of_isInexactDRSeq`.
- **Euclidean witnesses**: `Optimization.douglasRachfordOp_closedBall_closedHalfSpace_fin2_witness`,
  `Optimization.douglasRachfordOp_tangent_fixedPoint_and_inexact_fin2_witness`,
  `Optimization.apdr_ellipse_closedHalfSpace_fin2_witness`,
  `Optimization.fixedPoints_douglasRachfordOp_empty_fin2_witness`.

## References

* R. Díaz Millán, O. P. Ferreira, J. Ugon, *Approximate Douglas-Rachford algorithm for two-sets
  convex feasibility problems*, arXiv:2105.13005 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set Topology
open PaperLib.Optimization (closedHalfSpace continuous_convexProj convexProj
  convexProj_closedHalfSpace convexProj_eq_self_of_mem convexProj_mem convexProj_mem_inexactProjSet
  convexReflect convexReflect_apply convexReflect_eq_self_of_mem convex_closedHalfSpace
  convex_quadLevelSet eq_convexProj_iff_inner_le_zero inexactProjSet
  inexactProjSet_zero_eq_singleton inexactReflectSet isClosed_closedHalfSpace
  isCompact_quadLevelSet lipschitzWith_one_convexProj lipschitzWith_one_convexReflect
  mem_closedHalfSpace_iff mem_inexactProjSet_iff mem_inexactReflectSet_iff mem_quadLevelSet_iff
  nonempty_closedHalfSpace nonempty_quadLevelSet norm_sub_convexProj_le_of_mem_inexactProjSet
  norm_sub_convexReflect_sq_le_of_mem_inexactProjSet quadLevelSet)
open scoped InnerProductSpace NNReal

namespace Optimization

/-! ### Exact Douglas--Rachford operator -/

section DouglasRachfordAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The exact Douglas--Rachford splitting operator
`T_{A, B}(u) = (1 / 2) • (convexReflect B (convexReflect A u) + u)` associated with subsets
`A, B : Set H`. -/
noncomputable def douglasRachfordOp (A B : Set H) (u : H) : H :=
  (1 / 2 : ℝ) • (convexReflect B (convexReflect A u) + u)

/-- Definitional formula for `Optimization.douglasRachfordOp`. -/
lemma douglasRachfordOp_def (A B : Set H) (u : H) :
    douglasRachfordOp A B u = (1 / 2 : ℝ) • (convexReflect B (convexReflect A u) + u) := rfl

/-- Functional composition form `douglasRachfordOp A B = (1 / 2) • (R_B ∘ R_A + id)`. -/
theorem douglasRachfordOp_eq_half_comp (A B : Set H) :
    douglasRachfordOp A B = (1 / 2 : ℝ) • (convexReflect B ∘ convexReflect A + id) := by
  ext u
  rfl

/-- Equivalent projection-update form
`douglasRachfordOp A B u = u + convexProj B (convexReflect A u) - convexProj A u`. -/
theorem douglasRachfordOp_eq_add_sub (A B : Set H) (u : H) :
    douglasRachfordOp A B u = u + convexProj B (convexReflect A u) - convexProj A u := by
  rw [douglasRachfordOp_def, convexReflect_apply B (convexReflect A u), convexReflect_apply A u]
  have hlin :
      ((2 : ℝ) • convexProj B ((2 : ℝ) • convexProj A u - u) - ((2 : ℝ) • convexProj A u - u)) +
        u =
      (2 : ℝ) • (u + convexProj B ((2 : ℝ) • convexProj A u - u) - convexProj A u) := by
    rw [two_smul, two_smul, two_smul]
    abel
  rw [hlin, smul_smul]
  norm_num

/-- Fixed-point characterization of `Optimization.douglasRachfordOp`:
`u ∈ Function.fixedPoints (douglasRachfordOp A B) ↔
  convexProj A u = convexProj B (convexReflect A u)`. -/
theorem mem_fixedPoints_douglasRachfordOp_iff {A B : Set H} {u : H} :
    u ∈ Function.fixedPoints (douglasRachfordOp A B) ↔
      convexProj A u = convexProj B (convexReflect A u) := by
  change douglasRachfordOp A B u = u ↔ convexProj A u = convexProj B (convexReflect A u)
  rw [douglasRachfordOp_eq_add_sub]
  constructor
  · intro h
    have h1 := congrArg (fun z ↦ z - u) h
    rw [sub_self] at h1
    have hzero : convexProj B (convexReflect A u) - convexProj A u = 0 := by
      calc convexProj B (convexReflect A u) - convexProj A u
          = (u + convexProj B (convexReflect A u) - convexProj A u) - u := by abel
        _ = 0 := h1
    exact (sub_eq_zero.mp hzero).symm
  · intro h
    rw [← h, add_sub_cancel_right]

/-- The fixed-point set of `convexReflect B ∘ convexReflect A` coincides with the fixed-point set
of `douglasRachfordOp A B`. -/
theorem fixedPoints_convexReflect_comp_eq_fixedPoints_douglasRachfordOp (A B : Set H) :
    Function.fixedPoints (convexReflect B ∘ convexReflect A) =
      Function.fixedPoints (douglasRachfordOp A B) := by
  ext u
  change convexReflect B (convexReflect A u) = u ↔ douglasRachfordOp A B u = u
  rw [douglasRachfordOp_def]
  constructor
  · intro h
    rw [h, ← two_smul ℝ u, smul_smul]
    norm_num
  · intro h
    have h2 : convexReflect B (convexReflect A u) + u = (2 : ℝ) • u := by
      have h' := congrArg (fun z ↦ (2 : ℝ) • z) h
      rwa [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] at h'
    rw [← sub_eq_zero]
    calc convexReflect B (convexReflect A u) - u
        = (convexReflect B (convexReflect A u) + u) - (2 : ℝ) • u := by rw [two_smul]; abel
      _ = 0 := sub_eq_zero.mpr h2

/-- Every point `x ∈ A ∩ B` of two convex sets `A, B` is a fixed point of `douglasRachfordOp A B`.
-/
theorem mem_fixedPoints_douglasRachfordOp_of_mem_inter {A B : Set H} (hAc : Convex ℝ A)
    (hBc : Convex ℝ B) {x : H} (hx : x ∈ A ∩ B) :
    x ∈ Function.fixedPoints (douglasRachfordOp A B) := by
  rw [mem_fixedPoints_douglasRachfordOp_iff, convexProj_eq_self_of_mem hAc hx.1,
    convexReflect_eq_self_of_mem hAc hx.1, convexProj_eq_self_of_mem hBc hx.2]

/-- Exact Douglas--Rachford iteration `(douglasRachfordOp A B)^[k] x₀` coincides with the
Krasnoselskii--Mann iteration of `convexReflect B ∘ convexReflect A` with constant weight `1 / 2`.
-/
theorem iterate_douglasRachfordOp_eq_krasnoselskiiMann (A B : Set H) (x₀ : H) (k : ℕ) :
    (douglasRachfordOp A B)^[k] x₀ =
      krasnoselskiiMann (convexReflect B ∘ convexReflect A) (fun _ ↦ (1 / 2 : ℝ)) x₀ k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, krasnoselskiiMann_succ, douglasRachfordOp_def,
      Function.comp_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← smul_add, add_comm]

end DouglasRachfordAlgebra

section DouglasRachfordComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For nonempty closed convex sets `A, B`, `douglasRachfordOp A B` is `(1 / 2)`-averaged. -/
theorem isAveraged_one_half_douglasRachfordOp {A B : Set H} (hAne : A.Nonempty) (hAcl : IsClosed A)
    (hAc : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B) (hBc : Convex ℝ B) :
    IsAveraged (1 / 2 : ℝ) (douglasRachfordOp A B) := by
  rw [isAveraged_iff]
  have hN : LipschitzWith 1 (convexReflect B ∘ convexReflect A) := by
    simpa only [mul_one] using (lipschitzWith_one_convexReflect hBne hBcl hBc).comp
      (lipschitzWith_one_convexReflect hAne hAcl hAc)
  refine ⟨by norm_num, convexReflect B ∘ convexReflect A, hN, fun x ↦ ?_⟩
  rw [douglasRachfordOp_def, Function.comp_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← smul_add, add_comm]

/-- For nonempty closed convex sets `A, B`, `douglasRachfordOp A B` is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_douglasRachfordOp {A B : Set H} (hAne : A.Nonempty)
    (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B)
    (hBc : Convex ℝ B) :
    IsFirmlyNonexpansive (douglasRachfordOp A B) :=
  isFirmlyNonexpansive_iff_isAveraged_one_half.mpr
    (isAveraged_one_half_douglasRachfordOp hAne hAcl hAc hBne hBcl hBc)

/-- For nonempty closed convex sets `A, B`, `douglasRachfordOp A B` is `1`-Lipschitz. -/
theorem lipschitzWith_one_douglasRachfordOp {A B : Set H} (hAne : A.Nonempty) (hAcl : IsClosed A)
    (hAc : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B) (hBc : Convex ℝ B) :
    LipschitzWith 1 (douglasRachfordOp A B) :=
  (isFirmlyNonexpansive_douglasRachfordOp hAne hAcl hAc hBne hBcl hBc).lipschitzWith_one

/-- For nonempty closed convex sets `A, B`, `douglasRachfordOp A B` is continuous. -/
theorem continuous_douglasRachfordOp {A B : Set H} (hAne : A.Nonempty) (hAcl : IsClosed A)
    (hAc : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B) (hBc : Convex ℝ B) :
    Continuous (douglasRachfordOp A B) :=
  (lipschitzWith_one_douglasRachfordOp hAne hAcl hAc hBne hBcl hBc).continuous

/-- For any fixed point `u ∈ Function.fixedPoints (douglasRachfordOp A B)`, the shadow projection
`convexProj A u` lies in the intersection `A ∩ B`. -/
theorem convexProj_mem_inter_of_mem_fixedPoints_douglasRachfordOp {A B : Set H}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBne : B.Nonempty)
    (hBcl : IsClosed B) (hBc : Convex ℝ B) {u : H}
    (hu : u ∈ Function.fixedPoints (douglasRachfordOp A B)) :
    convexProj A u ∈ A ∩ B := by
  refine ⟨convexProj_mem hAne hAcl hAc u, ?_⟩
  rw [mem_fixedPoints_douglasRachfordOp_iff.mp hu]
  exact convexProj_mem hBne hBcl hBc (convexReflect A u)

/-- A point `x` lies in `A ∩ B` if and only if `convexProj A x = x` and
`x ∈ Function.fixedPoints (douglasRachfordOp A B)`. -/
theorem mem_inter_iff_mem_fixedPoints_douglasRachfordOp_self {A B : Set H}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBne : B.Nonempty)
    (hBcl : IsClosed B) (hBc : Convex ℝ B) {x : H} :
    x ∈ A ∩ B ↔ convexProj A x = x ∧ x ∈ Function.fixedPoints (douglasRachfordOp A B) := by
  constructor
  · intro hx
    exact ⟨convexProj_eq_self_of_mem hAc hx.1,
      mem_fixedPoints_douglasRachfordOp_of_mem_inter hAc hBc hx⟩
  · rintro ⟨hproj, hfix⟩
    rw [← hproj]
    exact convexProj_mem_inter_of_mem_fixedPoints_douglasRachfordOp hAne hAcl hAc hBne hBcl hBc hfix

/-- Feasibility equivalence for Douglas--Rachford splitting: `A ∩ B` is nonempty if and only if
`douglasRachfordOp A B` has a fixed point. -/
theorem nonempty_inter_iff_nonempty_fixedPoints_douglasRachfordOp {A B : Set H}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBne : B.Nonempty)
    (hBcl : IsClosed B) (hBc : Convex ℝ B) :
    (A ∩ B).Nonempty ↔ (Function.fixedPoints (douglasRachfordOp A B)).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, mem_fixedPoints_douglasRachfordOp_of_mem_inter hAc hBc hx⟩
  · rintro ⟨u, hu⟩
    exact ⟨convexProj A u,
      convexProj_mem_inter_of_mem_fixedPoints_douglasRachfordOp hAne hAcl hAc hBne hBcl hBc hu⟩

/-- Weak convergence of exact Douglas--Rachford iterates in an arbitrary real Hilbert space via
Krasnoselskii--Mann asymptotic regularity, Browder demiclosedness, and Opial's principle. -/
theorem existsUnique_tendsto_toWeakSpace_iterate_douglasRachfordOp {A B : Set H}
    (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    (hAB : (A ∩ B).Nonempty) (x₀ : H) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints (douglasRachfordOp A B) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H ((douglasRachfordOp A B)^[k] x₀))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hAne : A.Nonempty := hAB.mono Set.inter_subset_left
  have hBne : B.Nonempty := hAB.mono Set.inter_subset_right
  set N : H → H := convexReflect B ∘ convexReflect A
  set μ : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hN : LipschitzWith 1 N := by
    simpa only [mul_one] using (lipschitzWith_one_convexReflect hBne hBcl hBc).comp
      (lipschitzWith_one_convexReflect hAne hAcl hAc)
  have hfixDR : (Function.fixedPoints (douglasRachfordOp A B)).Nonempty :=
    (nonempty_inter_iff_nonempty_fixedPoints_douglasRachfordOp hAne hAcl hAc hBne hBcl hBc).mp hAB
  have hfixN : (Function.fixedPoints N).Nonempty := by
    rwa [fixedPoints_convexReflect_comp_eq_fixedPoints_douglasRachfordOp]
  have hμ0 : ∀ n, 0 ≤ μ n := fun _ ↦ by norm_num
  have hμ1 : ∀ n, μ n ≤ 1 := fun _ ↦ by norm_num
  have hdiv : ¬ Summable (fun n ↦ μ n * (1 - μ n)) := by
    intro hsum
    have htend : Tendsto (fun _ : ℕ ↦ (1 / 4 : ℝ)) atTop (𝓝 0) := by
      simpa only [μ, show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num] using
        hsum.tendsto_atTop_zero
    have hneq : (1 / 4 : ℝ) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds (x := (1 / 4 : ℝ))) htend
    norm_num at hneq
  have hfejer : Metric.IsFejerMonotone (Function.fixedPoints N) (krasnoselskiiMann N μ x₀) :=
    isFejerMonotone_fixedPoints_krasnoselskiiMann hN hμ0 hμ1 x₀
  have hres :
      Tendsto (fun n ↦ krasnoselskiiMann N μ x₀ n - N (krasnoselskiiMann N μ x₀ n))
        atTop (𝓝 0) :=
    tendsto_sub_krasnoselskiiMann_zero hN hμ0 hμ1 hdiv x₀ hfixN
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (krasnoselskiiMann N μ x₀ (φ k)))
        atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ Function.fixedPoints N := by
    intro φ hφ z hz
    have hres_sub :
        Tendsto (fun k ↦ krasnoselskiiMann N μ x₀ (φ k) - N (krasnoselskiiMann N μ x₀ (φ k)))
          atTop (𝓝 0) := hres.comp hφ.tendsto_atTop
    have hfix_z : z - N z = 0 := browder_demiclosed hN hz hres_sub
    exact (sub_eq_zero.mp hfix_z).symm
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_lim⟩, huniq⟩ :=
    hfejer.existsUnique_mem_and_tendsto_toWeakSpace hfixN hcluster
  have hkm : ∀ k : ℕ, (douglasRachfordOp A B)^[k] x₀ = krasnoselskiiMann N μ x₀ k :=
    iterate_douglasRachfordOp_eq_krasnoselskiiMann A B x₀
  rw [fixedPoints_convexReflect_comp_eq_fixedPoints_douglasRachfordOp] at hxStar_mem
  refine ⟨xStar, ⟨hxStar_mem, hxStar_lim.congr fun k ↦ by rw [hkm k]⟩, ?_⟩
  rintro y ⟨hy_mem, hy_lim⟩
  refine huniq y ⟨?_, hy_lim.congr fun k ↦ by rw [hkm k]⟩
  rwa [fixedPoints_convexReflect_comp_eq_fixedPoints_douglasRachfordOp]

end DouglasRachfordComplete

section DouglasRachfordProper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- Strong convergence of exact Douglas--Rachford iterates and their `A`-projections in any proper
(in particular, finite-dimensional) real inner product space. -/
theorem exists_mem_fixedPoints_tendsto_iterate_douglasRachfordOp {A B : Set H}
    (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    (hAB : (A ∩ B).Nonempty) (x₀ : H) :
    ∃ xStar ∈ Function.fixedPoints (douglasRachfordOp A B),
      Tendsto (fun k ↦ (douglasRachfordOp A B)^[k] x₀) atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ convexProj A ((douglasRachfordOp A B)^[k] x₀))
        atTop (𝓝 (convexProj A xStar)) ∧
      convexProj A xStar ∈ A ∩ B := by
  have hAne : A.Nonempty := hAB.mono Set.inter_subset_left
  have hBne : B.Nonempty := hAB.mono Set.inter_subset_right
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_weak⟩, _⟩ :=
    existsUnique_tendsto_toWeakSpace_iterate_douglasRachfordOp hAcl hAc hBcl hBc hAB x₀
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.mp hxStar_weak.isBounded_range_of_toWeakSpace
  have hxStar_strong : Tendsto (fun k ↦ (douglasRachfordOp A B)^[k] x₀) atTop (𝓝 xStar) :=
    TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (isCompact_closedBall (0 : H) C)
      (Eventually.of_forall fun k ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hC _ (Set.mem_range_self k))
      hxStar_weak
  have hproj_lim :
      Tendsto (fun k ↦ convexProj A ((douglasRachfordOp A B)^[k] x₀))
        atTop (𝓝 (convexProj A xStar)) :=
    ((continuous_convexProj hAne hAcl hAc).tendsto xStar).comp hxStar_strong
  have hproj_mem : convexProj A xStar ∈ A ∩ B :=
    convexProj_mem_inter_of_mem_fixedPoints_douglasRachfordOp hAne hAcl hAc hBne hBcl hBc hxStar_mem
  exact ⟨xStar, hxStar_mem, hxStar_strong, hproj_lim, hproj_mem⟩

end DouglasRachfordProper

/-! ### Relative inexact Douglas--Rachford operator and quasi-Fejér descent -/

section InexactDouglasRachfordAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The relative feasible inexact Douglas--Rachford operator set
`{w | ∃ yAPlus ∈ inexactProjSet A (ε * ‖yA - yB‖ ^ 2) u,
  ∃ yBPlus ∈ inexactProjSet B (δ * ‖yB - yA‖ ^ 2) (2 • yAPlus - u), u + yBPlus - yAPlus = w}`. -/
def inexactDouglasRachfordSet (A B : Set H) (ε δ : ℝ) (yA yB u : H) : Set H :=
  {w | ∃ yAPlus ∈ inexactProjSet A (ε * ‖yA - yB‖ ^ 2) u,
    ∃ yBPlus ∈ inexactProjSet B (δ * ‖yB - yA‖ ^ 2) ((2 : ℝ) • yAPlus - u),
    u + yBPlus - yAPlus = w}

/-- Definitional formula for `Optimization.inexactDouglasRachfordSet`. -/
lemma inexactDouglasRachfordSet_def (A B : Set H) (ε δ : ℝ) (yA yB u : H) :
    inexactDouglasRachfordSet A B ε δ yA yB u =
      {w | ∃ yAPlus ∈ inexactProjSet A (ε * ‖yA - yB‖ ^ 2) u,
        ∃ yBPlus ∈ inexactProjSet B (δ * ‖yB - yA‖ ^ 2) ((2 : ℝ) • yAPlus - u),
        u + yBPlus - yAPlus = w} := rfl

/-- Membership characterization for `Optimization.inexactDouglasRachfordSet`. -/
@[simp, grind =]
theorem mem_inexactDouglasRachfordSet_iff {A B : Set H} {ε δ : ℝ} {yA yB u w : H} :
    w ∈ inexactDouglasRachfordSet A B ε δ yA yB u ↔
      ∃ yAPlus ∈ inexactProjSet A (ε * ‖yA - yB‖ ^ 2) u,
        ∃ yBPlus ∈ inexactProjSet B (δ * ‖yB - yA‖ ^ 2) ((2 : ℝ) • yAPlus - u),
        u + yBPlus - yAPlus = w := Iff.rfl

/-- Reflection-set representation of `Optimization.inexactDouglasRachfordSet`. -/
theorem inexactDouglasRachfordSet_eq_reflect (A B : Set H) (ε δ : ℝ) (yA yB u : H) :
    inexactDouglasRachfordSet A B ε δ yA yB u =
      (fun z ↦ (1 / 2 : ℝ) • (z + u)) ''
        ⋃ r ∈ inexactReflectSet A (ε * ‖yA - yB‖ ^ 2) u,
          inexactReflectSet B (δ * ‖yB - yA‖ ^ 2) r := by
  ext w
  rw [mem_inexactDouglasRachfordSet_iff, Set.mem_image]
  constructor
  · rintro ⟨yAPlus, hyAPlus, yBPlus, hyBPlus, rfl⟩
    refine ⟨(2 : ℝ) • yBPlus - ((2 : ℝ) • yAPlus - u), ?_, ?_⟩
    · rw [Set.mem_iUnion₂]
      refine ⟨(2 : ℝ) • yAPlus - u, (mem_inexactReflectSet_iff).mpr ⟨yAPlus, hyAPlus, rfl⟩,
        (mem_inexactReflectSet_iff).mpr ⟨yBPlus, hyBPlus, rfl⟩⟩
    · have hlin : ((2 : ℝ) • yBPlus - ((2 : ℝ) • yAPlus - u)) + u =
          (2 : ℝ) • (u + yBPlus - yAPlus) := by
        rw [two_smul, two_smul, two_smul]
        abel
      rw [hlin, smul_smul]
      norm_num
  · rintro ⟨z, hz, rfl⟩
    rw [Set.mem_iUnion₂] at hz
    rcases hz with ⟨r, hr, hzr⟩
    rcases mem_inexactReflectSet_iff.mp hr with ⟨yAPlus, hyAPlus, rfl⟩
    rcases mem_inexactReflectSet_iff.mp hzr with ⟨yBPlus, hyBPlus, rfl⟩
    refine ⟨yAPlus, hyAPlus, yBPlus, hyBPlus, ?_⟩
    have hlin : ((2 : ℝ) • yBPlus - ((2 : ℝ) • yAPlus - u)) + u =
        (2 : ℝ) • (u + yBPlus - yAPlus) := by
      rw [two_smul, two_smul, two_smul]
      abel
    rw [hlin, smul_smul]
    norm_num

end InexactDouglasRachfordAlgebra

section InexactDouglasRachfordComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Whenever `0 ≤ ε` and `0 ≤ δ` and `A, B` are nonempty closed convex sets, the exact
Douglas--Rachford output `douglasRachfordOp A B u` lies in
`inexactDouglasRachfordSet A B ε δ yA yB u`. -/
theorem douglasRachfordOp_mem_inexactDouglasRachfordSet {A B : Set H}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBne : B.Nonempty)
    (hBcl : IsClosed B) (hBc : Convex ℝ B) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (yA yB u : H) :
    douglasRachfordOp A B u ∈ inexactDouglasRachfordSet A B ε δ yA yB u := by
  rw [mem_inexactDouglasRachfordSet_iff]
  refine ⟨convexProj A u, convexProj_mem_inexactProjSet hAne hAcl hAc
      (mul_nonneg hε (sq_nonneg _)) u,
    convexProj B (convexReflect A u), ?_, (douglasRachfordOp_eq_add_sub A B u).symm⟩
  rw [← convexReflect_apply A u]
  exact convexProj_mem_inexactProjSet hBne hBcl hBc
    (mul_nonneg hδ (sq_nonneg _)) (convexReflect A u)

/-- Whenever `0 ≤ ε` and `0 ≤ δ` and `A, B` are nonempty closed convex sets,
`inexactDouglasRachfordSet A B ε δ yA yB u` is nonempty. -/
theorem inexactDouglasRachfordSet_nonempty {A B : Set H} (hAne : A.Nonempty) (hAcl : IsClosed A)
    (hAc : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (yA yB u : H) :
    (inexactDouglasRachfordSet A B ε δ yA yB u).Nonempty :=
  ⟨douglasRachfordOp A B u,
    douglasRachfordOp_mem_inexactDouglasRachfordSet hAne hAcl hAc hBne hBcl hBc hε hδ yA yB u⟩

/-- At zero tolerances `ε = 0` and `δ = 0`, `inexactDouglasRachfordSet A B 0 0 yA yB u` collapses to
the exact singleton `{douglasRachfordOp A B u}`. -/
theorem inexactDouglasRachfordSet_zero_eq_singleton {A B : Set H} (hAne : A.Nonempty)
    (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBne : B.Nonempty) (hBcl : IsClosed B)
    (hBc : Convex ℝ B) (yA yB u : H) :
    inexactDouglasRachfordSet A B 0 0 yA yB u = {douglasRachfordOp A B u} := by
  ext w
  rw [mem_inexactDouglasRachfordSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨yAPlus, hyAPlus, yBPlus, hyBPlus, rfl⟩
    rw [zero_mul, inexactProjSet_zero_eq_singleton hAne hAcl hAc,
      Set.mem_singleton_iff] at hyAPlus
    subst hyAPlus
    rw [zero_mul, ← convexReflect_apply A u, inexactProjSet_zero_eq_singleton hBne hBcl hBc,
      Set.mem_singleton_iff] at hyBPlus
    subst hyBPlus
    exact (douglasRachfordOp_eq_add_sub A B u).symm
  · rintro rfl
    exact mem_inexactDouglasRachfordSet_iff.mp
      (douglasRachfordOp_mem_inexactDouglasRachfordSet hAne hAcl hAc hBne hBcl hBc
        le_rfl le_rfl yA yB u)

/-- **One-step quasi-Fejér descent for relative inexact Douglas--Rachford**: for nonempty closed
convex sets `A, B` and any `xbar ∈ Function.fixedPoints (douglasRachfordOp A B)`, every inexact
step `xPlus = x + yBPlus - yAPlus` satisfies
`‖xPlus - xbar‖ ^ 2 ≤ ‖x - xbar‖ ^ 2 - ‖x - xPlus‖ ^ 2 + 2 * (ε + δ) * ‖yA - yB‖ ^ 2`. -/
theorem norm_sub_sq_le_of_mem_inexactProjSet_douglasRachford {A B : Set H}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBne : B.Nonempty)
    (hBcl : IsClosed B) (hBc : Convex ℝ B) {ε δ : ℝ}
    {yA yB x xbar yAPlus yBPlus xPlus : H}
    (hxbar : xbar ∈ Function.fixedPoints (douglasRachfordOp A B))
    (hyAPlus : yAPlus ∈ inexactProjSet A (ε * ‖yA - yB‖ ^ 2) x)
    (hyBPlus : yBPlus ∈ inexactProjSet B (δ * ‖yB - yA‖ ^ 2) ((2 : ℝ) • yAPlus - x))
    (hxPlus : xPlus = x + yBPlus - yAPlus) :
    ‖xPlus - xbar‖ ^ 2 ≤ ‖x - xbar‖ ^ 2 - ‖x - xPlus‖ ^ 2 + 2 * (ε + δ) * ‖yA - yB‖ ^ 2 := by
  have hA := norm_sub_convexReflect_sq_le_of_mem_inexactProjSet hAne hAcl hAc (wbar := xbar) hyAPlus
  have hB := norm_sub_convexReflect_sq_le_of_mem_inexactProjSet hBne hBcl hBc
    (wbar := convexReflect A xbar) hyBPlus
  have hfixR : convexReflect B (convexReflect A xbar) = xbar := by
    rwa [← fixedPoints_convexReflect_comp_eq_fixedPoints_douglasRachfordOp] at hxbar
  have hrB : (2 : ℝ) • yBPlus - ((2 : ℝ) • yAPlus - x) = (2 : ℝ) • xPlus - x := by
    rw [hxPlus, two_smul, two_smul, two_smul]
    abel
  rw [hfixR, hrB, norm_sub_rev yB yA] at hB
  set a : H := xPlus - xbar
  set b : H := x - xPlus
  have hid_plus : a + b = x - xbar := by
    dsimp only [a, b]
    abel
  have hid_minus : a - b = (2 : ℝ) • xPlus - x - xbar := by
    dsimp only [a, b]
    rw [two_smul]
    abel
  have hpar : ‖a - b‖ ^ 2 + ‖a + b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    ring
  rw [hid_minus, hid_plus] at hpar
  dsimp only [a, b] at hpar
  have hsum_eq :
      4 * (ε * ‖yA - yB‖ ^ 2) + 4 * (δ * ‖yA - yB‖ ^ 2) =
        2 * (2 * (ε + δ) * ‖yA - yB‖ ^ 2) := by
    ring
  linarith

end InexactDouglasRachfordComplete

/-! ### Approximate Douglas--Rachford (`ApDR`) trajectories and global convergence -/

section InexactDRSeqAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Predicate characterizing an Approximate Douglas--Rachford (`ApDR`) sequence triple `(x, yA, yB)`
with relative tolerance schedules `(ε, δ)`. -/
def IsInexactDRSeq (A B : Set H) (ε δ : ℕ → ℝ) (x yA yB : ℕ → H) : Prop :=
  yA 0 ∈ A ∧ yB 0 ∈ B ∧ ∀ k : ℕ,
    yA (k + 1) ∈ inexactProjSet A (ε (k + 1) * ‖yA k - yB k‖ ^ 2) (x (k + 1)) ∧
    yB (k + 1) ∈
      inexactProjSet B (δ (k + 1) * ‖yB k - yA k‖ ^ 2) ((2 : ℝ) • yA (k + 1) - x (k + 1)) ∧
    x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1)

/-- Definitional formula for `Optimization.IsInexactDRSeq`. -/
lemma isInexactDRSeq_def (A B : Set H) (ε δ : ℕ → ℝ) (x yA yB : ℕ → H) :
    IsInexactDRSeq A B ε δ x yA yB =
      (yA 0 ∈ A ∧ yB 0 ∈ B ∧ ∀ k : ℕ,
        yA (k + 1) ∈ inexactProjSet A (ε (k + 1) * ‖yA k - yB k‖ ^ 2) (x (k + 1)) ∧
        yB (k + 1) ∈
          inexactProjSet B (δ (k + 1) * ‖yB k - yA k‖ ^ 2) ((2 : ℝ) • yA (k + 1) - x (k + 1)) ∧
        x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1)) := rfl

/-- Characterization of `Optimization.IsInexactDRSeq`. -/
@[simp, grind =]
theorem isInexactDRSeq_iff {A B : Set H} {ε δ : ℕ → ℝ} {x yA yB : ℕ → H} :
    IsInexactDRSeq A B ε δ x yA yB ↔
      yA 0 ∈ A ∧ yB 0 ∈ B ∧ ∀ k : ℕ,
        yA (k + 1) ∈ inexactProjSet A (ε (k + 1) * ‖yA k - yB k‖ ^ 2) (x (k + 1)) ∧
        yB (k + 1) ∈
          inexactProjSet B (δ (k + 1) * ‖yB k - yA k‖ ^ 2) ((2 : ℝ) • yA (k + 1) - x (k + 1)) ∧
        x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1) := Iff.rfl

/-- Feasibility invariance for `yA` along any `IsInexactDRSeq` trajectory. -/
theorem IsInexactDRSeq.yA_mem {A B : Set H} {ε δ : ℕ → ℝ} {x yA yB : ℕ → H}
    (hseq : IsInexactDRSeq A B ε δ x yA yB) : ∀ k : ℕ, yA k ∈ A
  | 0 => hseq.1
  | k + 1 => (mem_inexactProjSet_iff.mp (hseq.2.2 k).1).1

/-- Feasibility invariance for `yB` along any `IsInexactDRSeq` trajectory. -/
theorem IsInexactDRSeq.yB_mem {A B : Set H} {ε δ : ℕ → ℝ} {x yA yB : ℕ → H}
    (hseq : IsInexactDRSeq A B ε δ x yA yB) : ∀ k : ℕ, yB k ∈ B
  | 0 => hseq.2.1
  | k + 1 => (mem_inexactProjSet_iff.mp (hseq.2.2 k).2.1).1

/-- Every update step `x (k + 2)` of an `IsInexactDRSeq` trajectory lies in
`inexactDouglasRachfordSet A B (ε (k + 1)) (δ (k + 1)) (yA k) (yB k) (x (k + 1))`. -/
theorem IsInexactDRSeq.x_succ_mem_inexactDouglasRachfordSet {A B : Set H} {ε δ : ℕ → ℝ}
    {x yA yB : ℕ → H} (hseq : IsInexactDRSeq A B ε δ x yA yB) (k : ℕ) :
    x (k + 2) ∈ inexactDouglasRachfordSet A B (ε (k + 1)) (δ (k + 1)) (yA k) (yB k) (x (k + 1)) :=
  mem_inexactDouglasRachfordSet_iff.mpr
    ⟨yA (k + 1), (hseq.2.2 k).1, yB (k + 1), (hseq.2.2 k).2.1, (hseq.2.2 k).2.2.symm⟩

end InexactDRSeqAlgebra

section InexactDRSeqComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Existence of an `IsInexactDRSeq` trajectory for any closed convex sets `A, B`, nonnegative
tolerance schedules `ε, δ`, initial feasible anchors `yA₀ ∈ A`, `yB₀ ∈ B`, and initial point
`x₁ : H`. -/
theorem exists_isInexactDRSeq {A B : Set H} (hAcl : IsClosed A) (hAc : Convex ℝ A)
    (hBcl : IsClosed B) (hBc : Convex ℝ B) {ε δ : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k)
    (hδ : ∀ k, 0 ≤ δ k) {yA₀ yB₀ : H} (hyA₀ : yA₀ ∈ A) (hyB₀ : yB₀ ∈ B) (x₁ : H) :
    ∃ x yA yB : ℕ → H, yA 0 = yA₀ ∧ yB 0 = yB₀ ∧ x 1 = x₁ ∧ IsInexactDRSeq A B ε δ x yA yB := by
  have hAne : A.Nonempty := ⟨yA₀, hyA₀⟩
  have hBne : B.Nonempty := ⟨yB₀, hyB₀⟩
  let state : ℕ → H × H × H := Nat.rec (x₁, yA₀, yB₀) fun _ cur ↦
    let yAPlus := convexProj A cur.1
    let yBPlus := convexProj B ((2 : ℝ) • yAPlus - cur.1)
    (cur.1 + yBPlus - yAPlus, yAPlus, yBPlus)
  let x : ℕ → H := fun
    | 0 => x₁
    | k + 1 => (state k).1
  let yA : ℕ → H := fun k ↦ (state k).2.1
  let yB : ℕ → H := fun k ↦ (state k).2.2
  refine ⟨x, yA, yB, rfl, rfl, rfl, hyA₀, hyB₀, fun k ↦ ?_⟩
  have hyA_step : yA (k + 1) = convexProj A (x (k + 1)) := rfl
  have hyB_step : yB (k + 1) = convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1)) := rfl
  have hx_step : x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1) := rfl
  refine ⟨?_, ?_, hx_step⟩
  · rw [hyA_step]
    exact convexProj_mem_inexactProjSet hAne hAcl hAc
      (mul_nonneg (hε (k + 1)) (sq_nonneg _)) (x (k + 1))
  · rw [hyB_step]
    exact convexProj_mem_inexactProjSet hBne hBcl hBc
      (mul_nonneg (hδ (k + 1)) (sq_nonneg _)) ((2 : ℝ) • yA (k + 1) - x (k + 1))

private lemma lyapunov_step_of_isInexactDRSeq {A B : Set H}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBne : B.Nonempty)
    (hBcl : IsClosed B) (hBc : Convex ℝ B) {ε δ : ℕ → ℝ} {εbar : ℝ}
    (hsum_le : ∀ k, 2 * (ε (k + 1) + δ (k + 1)) ≤ εbar) {x yA yB : ℕ → H}
    (hseq : IsInexactDRSeq A B ε δ x yA yB) {xbar : H}
    (hxbar : xbar ∈ Function.fixedPoints (douglasRachfordOp A B)) (k : ℕ) :
    ‖x (k + 2) - xbar‖ ^ 2 + εbar * ‖yA (k + 1) - yB (k + 1)‖ ^ 2 ≤
      (‖x (k + 1) - xbar‖ ^ 2 + εbar * ‖yA k - yB k‖ ^ 2) -
        (1 - εbar) * ‖yA (k + 1) - yB (k + 1)‖ ^ 2 := by
  have hfejer := norm_sub_sq_le_of_mem_inexactProjSet_douglasRachford hAne hAcl hAc hBne hBcl hBc
    hxbar (hseq.2.2 k).1 (hseq.2.2 k).2.1 (hseq.2.2 k).2.2
  have hdiff : x (k + 1) - x (k + 2) = yA (k + 1) - yB (k + 1) := by
    rw [(hseq.2.2 k).2.2]
    abel
  have hmul : 2 * (ε (k + 1) + δ (k + 1)) * ‖yA k - yB k‖ ^ 2 ≤ εbar * ‖yA k - yB k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hsum_le k) (sq_nonneg _)
  rw [hdiff] at hfejer
  linarith

/-- Residual vanishing, square-summability of anchor gaps, and anchor-distance convergence for any
`IsInexactDRSeq` trajectory in a general real Hilbert space when
`2 * (ε (k + 1) + δ (k + 1)) ≤ εbar < 1`. -/
theorem tendsto_sub_douglasRachfordOp_zero_of_isInexactDRSeq {A B : Set H}
    (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    (hAB : (A ∩ B).Nonempty) {ε δ : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k) (hδ : ∀ k, 0 ≤ δ k)
    {εbar : ℝ} (hsum_le : ∀ k, 2 * (ε (k + 1) + δ (k + 1)) ≤ εbar) (hεbar : εbar < 1)
    {x yA yB : ℕ → H} (hseq : IsInexactDRSeq A B ε δ x yA yB) :
    Summable (fun k ↦ ‖yA (k + 1) - yB (k + 1)‖ ^ 2) ∧
      Tendsto (fun k ↦ yA k - yB k) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ x (k + 1) - douglasRachfordOp A B (x (k + 1))) atTop (𝓝 0) ∧
      ∀ xbar ∈ Function.fixedPoints (douglasRachfordOp A B),
        ∃ L ≥ 0, Tendsto (fun k ↦ ‖x (k + 1) - xbar‖) atTop (𝓝 L) := by
  have hAne : A.Nonempty := hAB.mono Set.inter_subset_left
  have hBne : B.Nonempty := hAB.mono Set.inter_subset_right
  have hεbar_nn : 0 ≤ εbar := by
    have h0 := hsum_le 0
    have h1 := hε 1
    have h2 := hδ 1
    linarith
  have h1m_pos : 0 < 1 - εbar := sub_pos.mpr hεbar
  have hV_prop : ∀ xbar ∈ Function.fixedPoints (douglasRachfordOp A B),
      Summable (fun k ↦ (1 - εbar) * ‖yA (k + 1) - yB (k + 1)‖ ^ 2) ∧
      Tendsto (fun k ↦ (1 - εbar) * ‖yA (k + 1) - yB (k + 1)‖ ^ 2) atTop (𝓝 0) ∧
      ∃ l ≥ 0, Tendsto (fun k ↦ ‖x (k + 1) - xbar‖ ^ 2 + εbar * ‖yA k - yB k‖ ^ 2)
        atTop (𝓝 l) := fun xbar hxbar ↦
    quasi_fejer_additive
      (u := fun k ↦ ‖x (k + 1) - xbar‖ ^ 2 + εbar * ‖yA k - yB k‖ ^ 2)
      (b := fun k ↦ (1 - εbar) * ‖yA (k + 1) - yB (k + 1)‖ ^ 2)
      (ε := fun _ ↦ 0)
      (fun _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg hεbar_nn (sq_nonneg _)))
      (fun _ ↦ mul_nonneg h1m_pos.le (sq_nonneg _))
      (fun _ ↦ le_rfl)
      (fun k ↦ by
        simpa only [add_zero] using
          lyapunov_step_of_isInexactDRSeq hAne hAcl hAc hBne hBcl hBc hsum_le hseq hxbar k)
      summable_zero
  obtain ⟨xbar₀, hxbar₀⟩ :=
    (nonempty_inter_iff_nonempty_fixedPoints_douglasRachfordOp hAne hAcl hAc hBne hBcl hBc).mp hAB
  obtain ⟨hb_sum, hb_lim, -⟩ := hV_prop xbar₀ hxbar₀
  have hsq_sum : Summable (fun k ↦ ‖yA (k + 1) - yB (k + 1)‖ ^ 2) := by
    have hscaled := hb_sum.mul_left (1 - εbar)⁻¹
    refine hscaled.congr fun k ↦ ?_
    field_simp [h1m_pos.ne']
  have hsq_lim : Tendsto (fun k ↦ ‖yA (k + 1) - yB (k + 1)‖ ^ 2) atTop (𝓝 0) :=
    hsq_sum.tendsto_atTop_zero
  have hnorm_succ : Tendsto (fun k ↦ ‖yA (k + 1) - yB (k + 1)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  have hgap_norm : Tendsto (fun k ↦ ‖yA k - yB k‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hnorm_succ
  have hgap_lim : Tendsto (fun k ↦ yA k - yB k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hgap_norm
  have hgap_succ : Tendsto (fun k ↦ yA (k + 1) - yB (k + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hgap_lim
  have hdist_conv : ∀ xbar ∈ Function.fixedPoints (douglasRachfordOp A B),
      ∃ L ≥ 0, Tendsto (fun k ↦ ‖x (k + 1) - xbar‖) atTop (𝓝 L) := by
    intro xbar hxbar
    obtain ⟨-, -, l, hl0, hl_lim⟩ := hV_prop xbar hxbar
    have heps_sq : Tendsto (fun k ↦ εbar * ‖yA k - yB k‖ ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_pow two_ne_zero] using (hgap_norm.pow 2).const_mul εbar
    have hxsq_lim : Tendsto (fun k ↦ ‖x (k + 1) - xbar‖ ^ 2) atTop (𝓝 l) := by
      simpa only [add_sub_cancel_right, sub_zero] using hl_lim.sub heps_sq
    refine ⟨Real.sqrt l, Real.sqrt_nonneg l, ?_⟩
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto l).comp hxsq_lim
  have hyA_err : Tendsto (fun k ↦ ‖yA (k + 1) - convexProj A (x (k + 1))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hgap_norm.const_mul (Real.sqrt εbar))
    have hle : ε (k + 1) ≤ εbar := by linarith [hsum_le k, hε (k + 1), hδ (k + 1)]
    calc ‖yA (k + 1) - convexProj A (x (k + 1))‖
        ≤ Real.sqrt (ε (k + 1) * ‖yA k - yB k‖ ^ 2) :=
          norm_sub_convexProj_le_of_mem_inexactProjSet hAne hAcl hAc (hseq.2.2 k).1
      _ = Real.sqrt (ε (k + 1)) * ‖yA k - yB k‖ := by
          rw [Real.sqrt_mul (hε (k + 1)), Real.sqrt_sq (norm_nonneg _)]
      _ ≤ Real.sqrt εbar * ‖yA k - yB k‖ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (norm_nonneg _)
  have hyB_err : Tendsto (fun k ↦ ‖yB (k + 1) - convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1))‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hgap_norm.const_mul (Real.sqrt εbar))
    have hle : δ (k + 1) ≤ εbar := by linarith [hsum_le k, hε (k + 1), hδ (k + 1)]
    calc ‖yB (k + 1) - convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1))‖
        ≤ Real.sqrt (δ (k + 1) * ‖yB k - yA k‖ ^ 2) :=
          norm_sub_convexProj_le_of_mem_inexactProjSet hBne hBcl hBc (hseq.2.2 k).2.1
      _ = Real.sqrt (δ (k + 1)) * ‖yA k - yB k‖ := by
          rw [Real.sqrt_mul (hδ (k + 1)), Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
      _ ≤ Real.sqrt εbar * ‖yA k - yB k‖ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (norm_nonneg _)
  have hPB_lip : Tendsto
      (fun k ↦ ‖convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1)) -
        convexProj B (convexReflect A (x (k + 1)))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hyA_err.const_mul 2)
    rw [convexReflect_apply A (x (k + 1))]
    have hL := (lipschitzWith_one_convexProj hBne hBcl hBc).dist_le_mul
      ((2 : ℝ) • yA (k + 1) - x (k + 1)) ((2 : ℝ) • convexProj A (x (k + 1)) - x (k + 1))
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      show ((2 : ℝ) • yA (k + 1) - x (k + 1)) - ((2 : ℝ) • convexProj A (x (k + 1)) - x (k + 1)) =
        (2 : ℝ) • (yA (k + 1) - convexProj A (x (k + 1))) by rw [smul_sub]; abel,
      norm_smul, Real.norm_ofNat] at hL
    exact hL
  have hDR_res : Tendsto (fun k ↦ x (k + 1) - douglasRachfordOp A B (x (k + 1))) atTop (𝓝 0) := by
    have hsum_vec : Tendsto
        (fun k ↦ (convexProj A (x (k + 1)) - yA (k + 1)) + (yA (k + 1) - yB (k + 1)) +
          (yB (k + 1) - convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1))) +
          (convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1)) -
            convexProj B (convexReflect A (x (k + 1))))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ convexProj A (x (k + 1)) - yA (k + 1)) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        simpa only [norm_sub_rev] using hyA_err
      have h3 : Tendsto (fun k ↦ yB (k + 1) - convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1)))
          atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hyB_err
      have h4 : Tendsto
          (fun k ↦ convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1)) -
            convexProj B (convexReflect A (x (k + 1)))) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hPB_lip
      simpa only [add_zero] using ((h1.add hgap_succ).add h3).add h4
    refine hsum_vec.congr fun k ↦ ?_
    rw [douglasRachfordOp_eq_add_sub]
    abel
  exact ⟨hsq_sum, hgap_lim, hDR_res, hdist_conv⟩

end InexactDRSeqComplete

section InexactDRSeqProper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- Global strong convergence of any `IsInexactDRSeq` trajectory in a proper real inner product
space for closed convex `A, B` with `(A ∩ B).Nonempty` and relative tolerances satisfying
`2 * (ε (k + 1) + δ (k + 1)) ≤ εbar < 1`. -/
theorem exists_tendsto_of_isInexactDRSeq_of_isClosed {A B : Set H}
    (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    (hAB : (A ∩ B).Nonempty) {ε δ : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k) (hδ : ∀ k, 0 ≤ δ k)
    {εbar : ℝ} (hsum_le : ∀ k, 2 * (ε (k + 1) + δ (k + 1)) ≤ εbar) (hεbar : εbar < 1)
    {x yA yB : ℕ → H} (hseq : IsInexactDRSeq A B ε δ x yA yB) :
    ∃ xStar ∈ Function.fixedPoints (douglasRachfordOp A B),
      Tendsto x atTop (𝓝 xStar) ∧
      Tendsto yA atTop (𝓝 (convexProj A xStar)) ∧
      convexProj A xStar ∈ A ∩ B := by
  have hAne : A.Nonempty := hAB.mono Set.inter_subset_left
  have hBne : B.Nonempty := hAB.mono Set.inter_subset_right
  obtain ⟨_, hgap_lim, hDR_res, hdist_conv⟩ :=
    tendsto_sub_douglasRachfordOp_zero_of_isInexactDRSeq
      hAcl hAc hBcl hBc hAB hε hδ hsum_le hεbar hseq
  obtain ⟨xbar₀, hxbar₀⟩ :=
    (nonempty_inter_iff_nonempty_fixedPoints_douglasRachfordOp hAne hAcl hAc hBne hBcl hBc).mp hAB
  obtain ⟨L₀, -, hL₀⟩ := hdist_conv xbar₀ hxbar₀
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hL₀ 1 zero_lt_one
  have hbdd_seq : ∃ R : ℝ, ∀ k : ℕ, x (k + 1) ∈ Metric.closedBall (0 : H) R := by
    let B₀ : ℝ :=
      (Finset.range (R₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        (fun k ↦ ‖x (k + 1) - xbar₀‖)
    refine ⟨max B₀ (L₀ + 1) + ‖xbar₀‖, fun k ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hkx : ‖x (k + 1) - xbar₀‖ ≤ max B₀ (L₀ + 1) := by
      by_cases hk : k < R₀ + 1
      · exact (Finset.le_sup' (fun j ↦ ‖x (j + 1) - xbar₀‖) (Finset.mem_range.mpr hk)).trans
          (le_max_left _ _)
      · push Not at hk
        have hlt := hR₀ k (Nat.le_of_succ_le hk)
        rw [Real.dist_eq, abs_lt] at hlt
        exact (by linarith : ‖x (k + 1) - xbar₀‖ ≤ L₀ + 1).trans (le_max_right _ _)
    calc ‖x (k + 1)‖ = ‖(x (k + 1) - xbar₀) + xbar₀‖ := by abel_nf
      _ ≤ ‖x (k + 1) - xbar₀‖ + ‖xbar₀‖ := norm_add_le _ _
      _ ≤ max B₀ (L₀ + 1) + ‖xbar₀‖ := add_le_add_left hkx ‖xbar₀‖
  obtain ⟨R, hR⟩ := hbdd_seq
  obtain ⟨xStar, -, φ, hφ, hxφ⟩ := (isCompact_closedBall (0 : H) R).isSeqCompact hR
  have hcont_DR : Continuous (douglasRachfordOp A B) :=
    continuous_douglasRachfordOp hAne hAcl hAc hBne hBcl hBc
  have hsub_lim :
      Tendsto (fun k ↦ x (φ k + 1) - douglasRachfordOp A B (x (φ k + 1)))
        atTop (𝓝 (xStar - douglasRachfordOp A B xStar)) :=
    hxφ.sub ((hcont_DR.tendsto xStar).comp hxφ)
  have hsub_zero :
      Tendsto (fun k ↦ x (φ k + 1) - douglasRachfordOp A B (x (φ k + 1))) atTop (𝓝 0) :=
    hDR_res.comp hφ.tendsto_atTop
  have hxStar_fix : xStar ∈ Function.fixedPoints (douglasRachfordOp A B) :=
    (sub_eq_zero.mp (tendsto_nhds_unique hsub_lim hsub_zero)).symm
  obtain ⟨L, hL_nn, hL_lim⟩ := hdist_conv xStar hxStar_fix
  have hL_sub : Tendsto (fun k ↦ ‖x (φ k + 1) - xStar‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, norm_zero] using
      (hxφ.sub (tendsto_const_nhds (x := xStar))).norm
  have hL_zero : L = 0 := tendsto_nhds_unique (hL_lim.comp hφ.tendsto_atTop) hL_sub
  rw [hL_zero] at hL_lim
  have hx_succ_lim : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 xStar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hL_lim
  have hx_lim : Tendsto x atTop (𝓝 xStar) := (tendsto_add_atTop_iff_nat 1).mp hx_succ_lim
  have hgap_norm : Tendsto (fun k ↦ ‖yA k - yB k‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hgap_lim.norm
  have hyA_err_norm : Tendsto (fun k ↦ ‖yA (k + 1) - convexProj A (x (k + 1))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hgap_norm.const_mul (Real.sqrt εbar))
    have hle : ε (k + 1) ≤ εbar := by linarith [hsum_le k, hε (k + 1), hδ (k + 1)]
    have hbound := norm_sub_convexProj_le_of_mem_inexactProjSet hAne hAcl hAc (hseq.2.2 k).1
    rw [Real.sqrt_mul (hε (k + 1)), Real.sqrt_sq (norm_nonneg _)] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (norm_nonneg _))
  have hyA_err : Tendsto (fun k ↦ yA (k + 1) - convexProj A (x (k + 1))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hyA_err_norm
  have hproj_lim :
      Tendsto (fun k ↦ convexProj A (x (k + 1))) atTop (𝓝 (convexProj A xStar)) :=
    ((continuous_convexProj hAne hAcl hAc).tendsto xStar).comp hx_succ_lim
  have hyA_succ_lim : Tendsto (fun k ↦ yA (k + 1)) atTop (𝓝 (convexProj A xStar)) := by
    simpa only [sub_add_cancel, zero_add] using hyA_err.add hproj_lim
  have hyA_lim : Tendsto yA atTop (𝓝 (convexProj A xStar)) :=
    (tendsto_add_atTop_iff_nat 1).mp hyA_succ_lim
  have hproj_mem : convexProj A xStar ∈ A ∩ B :=
    convexProj_mem_inter_of_mem_fixedPoints_douglasRachfordOp hAne hAcl hAc hBne hBcl hBc hxStar_fix
  exact ⟨xStar, hxStar_fix, hx_lim, hyA_lim, hproj_mem⟩

/-- Global strong convergence of any `IsInexactDRSeq` trajectory in a proper real inner product
space when `A` is compact convex, `B` is closed convex, `(A ∩ B).Nonempty`, and
`2 * (ε (k + 1) + δ (k + 1)) ≤ εbar < 1`. -/
theorem exists_tendsto_of_isInexactDRSeq {A B : Set H}
    (hAcmp : IsCompact A) (hAc : Convex ℝ A) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    (hAB : (A ∩ B).Nonempty) {ε δ : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k) (hδ : ∀ k, 0 ≤ δ k)
    {εbar : ℝ} (hsum_le : ∀ k, 2 * (ε (k + 1) + δ (k + 1)) ≤ εbar) (hεbar : εbar < 1)
    {x yA yB : ℕ → H} (hseq : IsInexactDRSeq A B ε δ x yA yB) :
    ∃ xStar ∈ Function.fixedPoints (douglasRachfordOp A B),
      Tendsto x atTop (𝓝 xStar) ∧
      Tendsto yA atTop (𝓝 (convexProj A xStar)) ∧
      convexProj A xStar ∈ A ∩ B :=
  exists_tendsto_of_isInexactDRSeq_of_isClosed hAcmp.isClosed hAc hBcl hBc hAB hε hδ hsum_le hεbar
    hseq

end InexactDRSeqProper

/-! ### Euclidean `Fin 2` witnesses and infeasible separation -/

section Witnesses

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma e0_ne_zero_fin2 :
    (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  simp at h0

private lemma norm_sq_e0_fin2 :
    ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
  rw [norm_sq_fin2]
  norm_num

/-- Positive Euclidean witness on the closed unit disk `Metric.closedBall 0 1` and intersecting
closed half-space `closedHalfSpace e₀ (1 / 2)` in `EuclideanSpace ℝ (Fin 2)`: `(1 / 2, 0)` lies in
`A ∩ B` and in `Function.fixedPoints (douglasRachfordOp A B)` with `convexProj A (1 / 2, 0)` in
`A ∩ B`, and `douglasRachfordOp A B 0 = (1 / 2, 0)`. -/
theorem douglasRachfordOp_closedBall_closedHalfSpace_fin2_witness :
    let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let B := closedHalfSpace e₀ (1 / 2)
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    p ∈ A ∩ B ∧
      p ∈ Function.fixedPoints (douglasRachfordOp A B) ∧
      convexProj A p = p ∧
      convexProj A p ∈ A ∩ B ∧
      douglasRachfordOp A B 0 = p := by
  intro A e₀ B p
  have hAc : Convex ℝ A := convex_closedBall 0 1
  have hBc : Convex ℝ B := convex_closedHalfSpace e₀ (1 / 2)
  have hpA : p ∈ A := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [norm_sq_fin2]; simp [p]
    nlinarith [norm_nonneg p]
  have hpB : p ∈ B := by
    rw [mem_closedHalfSpace_iff, inner_fin2]
    simp [e₀, p]
  have hp_inter : p ∈ A ∩ B := ⟨hpA, hpB⟩
  have hp_fix : p ∈ Function.fixedPoints (douglasRachfordOp A B) :=
    mem_fixedPoints_douglasRachfordOp_of_mem_inter hAc hBc hp_inter
  have hp_proj : convexProj A p = p := convexProj_eq_self_of_mem hAc hpA
  have h0A : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A := Metric.mem_closedBall_self zero_le_one
  have hDR0 : douglasRachfordOp A B 0 = p := by
    rw [douglasRachfordOp_eq_add_sub, convexProj_eq_self_of_mem hAc h0A,
      convexReflect_eq_self_of_mem hAc h0A, zero_add, sub_zero,
      convexProj_closedHalfSpace e0_ne_zero_fin2 (1 / 2) 0, norm_sq_e0_fin2]
    ext i
    fin_cases i <;> simp [p]
  exact ⟨hp_inter, hp_fix, hp_proj, by rw [hp_proj]; exact hp_inter, hDR0⟩

/-- Positive Euclidean witnesses for a fixed point of `douglasRachfordOp` outside `A ∩ B` (on the
closed unit disk and tangent half-space `closedHalfSpace e₀ 1`) and a strictly inexact step in
`inexactDouglasRachfordSet` differing from `douglasRachfordOp`. -/
theorem douglasRachfordOp_tangent_fixedPoint_and_inexact_fin2_witness :
    let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let Btan := closedHalfSpace e₀ 1
    let B := closedHalfSpace e₀ (1 / 2)
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let yA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let xPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 4, 0]
    (u ∉ A ∧ u ∈ Function.fixedPoints (douglasRachfordOp A Btan) ∧
      convexProj A u ∈ A ∩ Btan) ∧
      (xPlus ∈ inexactDouglasRachfordSet A B 1 0 yA 0 u ∧ xPlus ≠ douglasRachfordOp A B u) := by
  intro A e₀ Btan B u yA xPlus
  have hu_not_A : u ∉ A := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖u‖ ^ 2 = 4 := by rw [norm_sq_fin2]; simp [u]; norm_num
    intro hle
    nlinarith [norm_nonneg u]
  have hAne : A.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hAcl : IsClosed A := Metric.isClosed_closedBall
  have hAc : Convex ℝ A := convex_closedBall 0 1
  have hmem_le_one : ∀ y ∈ A, y 0 ≤ 1 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hsq : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by rw [← norm_sq_fin2]; nlinarith [norm_nonneg y]
    nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1)]
  have he₀_A : e₀ ∈ A := by
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg e₀, norm_sq_e0_fin2]
  have hu_projA : convexProj A u = e₀ := by
    symm
    rw [eq_convexProj_iff_inner_le_zero hAne hAcl hAc]
    refine ⟨he₀_A, fun y hy ↦ ?_⟩
    have hy0 := hmem_le_one y hy
    rw [inner_fin2]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, u, e₀]
    linarith
  have hu_reflA : convexReflect A u = 0 := by
    rw [convexReflect_apply, hu_projA]
    ext i
    fin_cases i <;> simp [e₀, u]
  have h0_projBtan : convexProj Btan 0 = e₀ := by
    rw [convexProj_closedHalfSpace e0_ne_zero_fin2 1 0, norm_sq_e0_fin2]
    ext i
    fin_cases i <;> simp [e₀]
  have hu_fix : u ∈ Function.fixedPoints (douglasRachfordOp A Btan) := by
    rw [mem_fixedPoints_douglasRachfordOp_iff, hu_projA, hu_reflA, h0_projBtan]
  have he₀_Btan : e₀ ∈ Btan := by
    rw [mem_closedHalfSpace_iff, real_inner_self_eq_norm_sq, norm_sq_e0_fin2]
  have hyA_tol : (1 : ℝ) * ‖yA - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [one_mul, sub_zero, norm_sq_fin2]
    simp [yA]
  have hyAPlus : (WithLp.toLp 2 ![3 / 4, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      inexactProjSet A (1 * ‖yA - 0‖ ^ 2) u := by
    rw [hyA_tol, mem_inexactProjSet_iff]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 ![3 / 4, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          (3 / 4 : ℝ) ^ 2 := by
        rw [norm_sq_fin2]
        simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![3 / 4, 0] : EuclideanSpace ℝ (Fin 2))]
    · have hz0 := hmem_le_one z hz
      rw [inner_fin2]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, u]
      linarith
  have hrA_eq : (2 : ℝ) • (WithLp.toLp 2 ![3 / 4, 0] : EuclideanSpace ℝ (Fin 2)) - u =
      WithLp.toLp 2 ![-1 / 2, 0] := by
    ext i
    fin_cases i <;> simp [u]; norm_num
  have hB_in : ⟪e₀, (WithLp.toLp 2 ![-1 / 2, 0] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = -1 / 2 := by
    rw [inner_fin2]
    simp [e₀]
  have hyBPlus_proj :
      convexProj B (WithLp.toLp 2 ![-1 / 2, 0]) = WithLp.toLp 2 ![1 / 2, 0] := by
    rw [convexProj_closedHalfSpace e0_ne_zero_fin2 (1 / 2) _, hB_in, norm_sq_e0_fin2]
    ext i
    fin_cases i <;> simp; norm_num
  have hyBPlus : (WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      inexactProjSet B (0 * ‖(0 : EuclideanSpace ℝ (Fin 2)) - yA‖ ^ 2)
        ((2 : ℝ) • WithLp.toLp 2 ![3 / 4, 0] - u) := by
    rw [zero_mul, hrA_eq, ← hyBPlus_proj]
    exact convexProj_mem_inexactProjSet (nonempty_closedHalfSpace e0_ne_zero_fin2 _)
      (isClosed_closedHalfSpace e₀ _) (convex_closedHalfSpace e₀ _) le_rfl _
  have hxPlus_mem : xPlus ∈ inexactDouglasRachfordSet A B 1 0 yA 0 u := by
    refine mem_inexactDouglasRachfordSet_iff.mpr
      ⟨WithLp.toLp 2 ![3 / 4, 0], hyAPlus, WithLp.toLp 2 ![1 / 2, 0], hyBPlus, ?_⟩
    ext i
    fin_cases i <;> simp [u, xPlus]; norm_num
  have hxPlus_ne : xPlus ≠ douglasRachfordOp A B u := by
    intro heq
    have hDRu : douglasRachfordOp A B u = WithLp.toLp 2 ![3 / 2, 0] := by
      rw [douglasRachfordOp_eq_add_sub, hu_projA, hu_reflA,
        convexProj_closedHalfSpace e0_ne_zero_fin2 (1 / 2) 0, norm_sq_e0_fin2]
      ext i
      fin_cases i <;> simp [u, e₀]; norm_num
    rw [hDRu] at heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    simp [xPlus] at h0
    norm_num at h0
  exact ⟨⟨hu_not_A, hu_fix, hu_projA ▸ ⟨he₀_A, he₀_Btan⟩⟩, hxPlus_mem, hxPlus_ne⟩

/-- Non-vacuity witness for `exists_isInexactDRSeq` and `exists_tendsto_of_isInexactDRSeq` on an
anisotropic coercive quadratic sublevel ellipse and intersecting closed half-space
`closedHalfSpace e₀ (1 / 2)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem apdr_ellipse_closedHalfSpace_fin2_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (3 : ℝ) • (innerSL ℝ e₁).smulRight e₁
    let E := quadLevelSet M 0 1
    let B := closedHalfSpace e₀ (1 / 2)
    IsCompact E ∧ Convex ℝ E ∧ IsClosed B ∧ Convex ℝ B ∧ (E ∩ B).Nonempty ∧
      ∃ x yA yB : ℕ → EuclideanSpace ℝ (Fin 2),
        IsInexactDRSeq E B (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8) x yA yB ∧
        ∃ xStar ∈ Function.fixedPoints (douglasRachfordOp E B),
          Tendsto x atTop (𝓝 xStar) ∧
          Tendsto yA atTop (𝓝 (convexProj E xStar)) ∧
          convexProj E xStar ∈ E ∩ B := by
  intro e₀ e₁ M E B
  have hM_apply : ∀ v : EuclideanSpace ℝ (Fin 2), M v = v + (3 * v 1) • e₁ := by
    intro v
    have hin : ⟪e₁, v⟫_ℝ = v 1 := by
      rw [inner_fin2]
      simp [e₁]
    change v + (3 : ℝ) • (⟪e₁, v⟫_ℝ • e₁) = v + (3 * v 1) • e₁
    rw [hin, smul_smul]
  have hMsym : M.toLinearMap.IsSymmetric := by
    intro u v
    change ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ
    rw [hM_apply u, hM_apply v, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    have h1 : ⟪e₁, v⟫_ℝ = v 1 := by rw [inner_fin2]; simp [e₁]
    have h2 : ⟪u, e₁⟫_ℝ = u 1 := by rw [inner_fin2]; simp [e₁]
    rw [h1, h2]
    ring
  have hMcoer : ∀ y : EuclideanSpace ℝ (Fin 2), 1 * ‖y‖ ^ 2 ≤ ⟪y, M y⟫_ℝ := by
    intro y
    rw [one_mul, hM_apply y, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h1 : ⟪y, e₁⟫_ℝ = y 1 := by rw [inner_fin2]; simp [e₁]
    rw [h1]
    nlinarith [sq_nonneg (y 1)]
  have hMpsd : ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪y, M y⟫_ℝ := fun y ↦
    (mul_nonneg zero_le_one (sq_nonneg ‖y‖)).trans (hMcoer y)
  have hEcmp : IsCompact E := isCompact_quadLevelSet zero_lt_one hMcoer 0 1
  have hEc : Convex ℝ E := convex_quadLevelSet hMsym hMpsd 0 1
  have hBcl : IsClosed B := isClosed_closedHalfSpace e₀ (1 / 2)
  have hBc : Convex ℝ B := convex_closedHalfSpace e₀ (1 / 2)
  have hpE : (WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ E := by
    rw [mem_quadLevelSet_iff, sub_zero, hM_apply]
    have hp1 : (WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp
    rw [hp1, mul_zero, zero_smul, add_zero, real_inner_self_eq_norm_sq, norm_sq_fin2]
    norm_num
  have hpB : (WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ B := by
    rw [mem_closedHalfSpace_iff, inner_fin2]
    simp [e₀]
  have hEB : (E ∩ B).Nonempty := ⟨WithLp.toLp 2 ![1 / 2, 0], hpE, hpB⟩
  obtain ⟨x, yA, yB, -, -, -, hseq⟩ :=
    exists_isInexactDRSeq hEcmp.isClosed hEc hBcl hBc
      (ε := fun _ ↦ 1 / 8) (δ := fun _ ↦ 1 / 8)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (nonempty_quadLevelSet M 0 zero_le_one).some_mem
      (nonempty_closedHalfSpace e0_ne_zero_fin2 _).some_mem 0
  have hconv := exists_tendsto_of_isInexactDRSeq hEcmp hEc hBcl hBc hEB
    (ε := fun _ ↦ 1 / 8) (δ := fun _ ↦ 1 / 8) (εbar := 1 / 2)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num) hseq
  exact ⟨hEcmp, hEc, hBcl, hBc, hEB, x, yA, yB, hseq, hconv⟩

/-- Negative infeasible witness: on `EuclideanSpace ℝ (Fin 2)`, the closed unit disk
`Metric.closedBall 0 1` and the separated closed half-space `closedHalfSpace e₀ 2` are nonempty,
closed/compact, and convex with `A ∩ B = ∅`, and `Function.fixedPoints (douglasRachfordOp A B) = ∅`.
-/
theorem fixedPoints_douglasRachfordOp_empty_fin2_witness :
    let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let B := closedHalfSpace e₀ 2
    IsCompact A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ A.Nonempty ∧ B.Nonempty ∧
      A ∩ B = ∅ ∧ Function.fixedPoints (douglasRachfordOp A B) = ∅ := by
  intro A e₀ B
  have hAcmp : IsCompact A := isCompact_closedBall 0 1
  have hAc : Convex ℝ A := convex_closedBall 0 1
  have hBcl : IsClosed B := isClosed_closedHalfSpace e₀ 2
  have hBc : Convex ℝ B := convex_closedHalfSpace e₀ 2
  have hAne : A.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hBne : B.Nonempty := nonempty_closedHalfSpace e0_ne_zero_fin2 2
  have hAB : A ∩ B = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxA, hxB⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hxA
    have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
      rw [← norm_sq_fin2]
      nlinarith [norm_nonneg x]
    have hx0 : x 0 ≤ 1 := by nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1)]
    rw [mem_closedHalfSpace_iff, inner_fin2] at hxB
    simp only [e₀, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero] at hxB
    linarith
  have hfix : Function.fixedPoints (douglasRachfordOp A B) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro u hu
    have hne : (Function.fixedPoints (douglasRachfordOp A B)).Nonempty := ⟨u, hu⟩
    have hne_inter :=
      (nonempty_inter_iff_nonempty_fixedPoints_douglasRachfordOp
        hAne hAcmp.isClosed hAc hBne hBcl hBc).mpr hne
    rw [hAB] at hne_inter
    exact Set.not_nonempty_empty hne_inter
  exact ⟨hAcmp, hAc, hBcl, hBc, hAne, hBne, hAB, hfix⟩

end Witnesses

end Optimization
