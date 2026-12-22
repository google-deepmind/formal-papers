module

public import PaperLib.Optimization.Control.PolynomialControl.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Fast-Steerable Directions and Odd-Degree Drift Generation for Polynomial Control Systems

This module develops the analytic fast-steering submodule
`PaperLib.Dynamics.fastSteerableSubmodule` and odd-degree homogeneous drift generation for
continuous-time polynomial control-affine systems $\dot{x}(t) = P_{\mathcal{A}}(x(t)) + B u(t)$
on $\mathbb{R}^n$, proved under standard Lean axioms:

1. **Endpoint-vanishing trajectory concatenation and fast-steerable directions**:
   `PaperLib.Dynamics.concatControlAffine` glues adjacent control-affine trajectories whose
   controls vanish at the junction, and `PaperLib.Dynamics.IsFastSteerable` characterizes vectors
   $v \in \mathbb{R}^n$ whose scaled translations $x \mapsto x + s v$ ($s \in [-1, 1]$) can be
   uniformly approximated on arbitrary compact balls in arbitrarily small positive time by
   endpoint-vanishing continuous controls with continuous terminal state dependence.
2. **Input initialization and $\mathbb{R}$-submodule closure**:
   direct input vectors $B w$ belong to `PaperLib.Dynamics.IsFastSteerable` via smooth bubble
   pulses and weighted Picard contraction on truncated drift fields, and
   `PaperLib.Dynamics.fastSteerableSubmodule` forms an $\mathbb{R}$-submodule via trajectory
   concatenation and dyadic scalar rescaling.
3. **Odd-degree homogeneous drift generation and symmetric polarization**:
   when $d$ is odd, conjugation of a short free-drift interval of duration $R^{-d}$ between fast
   translations $\pm \sigma_d(s) R v$ ($\sigma_d(s)^d = s$) places $P_{\mathcal{A}}(v)$ inside
   `PaperLib.Dynamics.fastSteerableSubmodule` whenever $v$ belongs to it. Closed-subspace
   directional differentiation of `PaperLib.Dynamics.iterConstLieBracket` polarizes
   `PaperLib.Dynamics.polyHomogDrift` to `PaperLib.Dynamics.polyMultilinearEval`, yielding
   `PaperLib.Dynamics.polyReachableSubmodule 𝒜 B ≤ PaperLib.Dynamics.fastSteerableSubmodule 𝒜 B`.

## Main declarations

- `PaperLib.Dynamics.concatControlAffine`,
  `PaperLib.Dynamics.isControlAffineTrajectoryOn_concatControlAffine`.
- `PaperLib.Dynamics.IsFastSteerable`, `PaperLib.Dynamics.fastSteerableSubmodule`,
  `PaperLib.Dynamics.mulVec_mem_isFastSteerable`,
  `PaperLib.Dynamics.range_mulVecLin_le_fastSteerableSubmodule`.
- `PaperLib.Dynamics.IsFastSteerable.add`, `PaperLib.Dynamics.IsFastSteerable.smul`,
  `PaperLib.Dynamics.IsFastSteerable.polyHomogDrift_of_odd`.
- `PaperLib.Dynamics.polyMultilinearEval_mem_of_polyHomogDrift_mem`,
  `PaperLib.Dynamics.polyReachableSubmodule_le_fastSteerableSubmodule_of_odd`.

## References

- V. Jurdjevic and I. Kupka, *Polynomial control systems*, Math. Ann. 272 (1985), 361–368,
  `doi:10.1007/bf01455564`.
- G. Stefani, U. Boscain, J.-P. Gauthier, A. Sarychev, and M. Sigalotti,
  *Geometric Control Theory and Sub-Riemannian Geometry*, Springer, 2014,
  `doi:10.1007/978-3-319-02132-4`.
- G. Conte, C. H. Moog, and A. M. Perdon, *Nonlinear Control Systems*, Springer, 1999,
  `doi:10.1007/bfb0109765`.
* Xin Mao, Anqi Dong, Ziqin He, Yidan Mei, Shenghan Mei, et al., *Tensor-based homogeneous
  polynomial dynamical system analysis from data*, arXiv:2503.17774 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff Matrix NNReal Topology

namespace PaperLib.Dynamics

/-! ### 1. Fast-steerable directions and internal ODE / concatenation primitives -/

section FastSteerableFoundations

/-- Time-concatenation of two curves `f₁` on `(-∞, T₁]` and `f₂(· - T₁)` on `(T₁, ∞)`. -/
@[expose] noncomputable def concatControlAffine {α : Type*} (T₁ : ℝ) (f₁ f₂ : ℝ → α) (t : ℝ) :
    α :=
  if t ≤ T₁ then f₁ t else f₂ (t - T₁)

/-- Definitional equality for `PaperLib.Dynamics.concatControlAffine`. -/
theorem concatControlAffine_def {α : Type*} (T₁ : ℝ) (f₁ f₂ : ℝ → α) (t : ℝ) :
    concatControlAffine T₁ f₁ f₂ t = if t ≤ T₁ then f₁ t else f₂ (t - T₁) := by
  rfl

@[simp, grind =]
lemma concatControlAffine_of_le {α : Type*} {T₁ t : ℝ} (ht : t ≤ T₁) (f₁ f₂ : ℝ → α) :
    concatControlAffine T₁ f₁ f₂ t = f₁ t :=
  ite_eq_left ht

@[simp, grind =]
lemma concatControlAffine_of_gt {α : Type*} {T₁ t : ℝ} (ht : T₁ < t) (f₁ f₂ : ℝ → α) :
    concatControlAffine T₁ f₁ f₂ t = f₂ (t - T₁) :=
  ite_eq_right (not_le.mpr ht)

/-- Joint continuity of parameterized time-concatenated curves when they agree at `t = T₁`. -/
theorem continuous_concatControlAffine_param {P α : Type*} [TopologicalSpace P]
    [TopologicalSpace α] (T₁ : ℝ) {u₁ u₂ : P × ℝ → α} (hu₁ : Continuous u₁)
    (hu₂ : Continuous u₂) (hmatch : ∀ p : P, u₁ (p, T₁) = u₂ (p, 0)) :
    Continuous (fun q : P × ℝ ↦
      concatControlAffine T₁ (fun t ↦ u₁ (q.1, t)) (fun t ↦ u₂ (q.1, t)) q.2) := by
  have heq : (fun q : P × ℝ ↦
      concatControlAffine T₁ (fun t ↦ u₁ (q.1, t)) (fun t ↦ u₂ (q.1, t)) q.2) =
      fun q : P × ℝ ↦ if q.2 ≤ T₁ then u₁ q else u₂ (q.1, q.2 - T₁) := by
    ext q; rfl
  rw [heq]
  refine Continuous.if_le hu₁
    (hu₂.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)))
    continuous_snd continuous_const ?_
  rintro ⟨p, t⟩ ht
  dsimp at ht
  rw [ht, sub_self, hmatch p]

/-- Gluing two control-affine trajectories `(x₁, u₁)` on `[0, T₁]` and `(x₂, u₂)` on `[0, T₂]`
whose states match (`x₁ T₁ = x₂ 0`) and whose controls vanish at the junction
(`u₁ T₁ = 0`, `u₂ 0 = 0`) produces a control-affine trajectory on `[0, T₁ + T₂]`. -/
theorem isControlAffineTrajectoryOn_concatControlAffine {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {B : Matrix (Fin n) (Fin m) ℝ}
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {x₁ x₂ : ℝ → Fin n → ℝ} {u₁ u₂ : ℝ → Fin m → ℝ}
    (htraj₁ : IsControlAffineTrajectoryOn f B x₁ u₁ 0 T₁)
    (htraj₂ : IsControlAffineTrajectoryOn f B x₂ u₂ 0 T₂)
    (hx_match : x₁ T₁ = x₂ 0) (hu₁_end : u₁ T₁ = 0) (hu₂_start : u₂ 0 = 0) :
    IsControlAffineTrajectoryOn f B (concatControlAffine T₁ x₁ x₂)
      (concatControlAffine T₁ u₁ u₂) 0 (T₁ + T₂) := by
  have hIcc_union : Set.Icc 0 (T₁ + T₂) = Set.Icc 0 T₁ ∪ Set.Icc T₁ (T₁ + T₂) :=
    (Set.Icc_union_Icc_eq_Icc hT₁.le (by linarith)).symm
  have hx_eq1 : Set.EqOn (concatControlAffine T₁ x₁ x₂) x₁ (Set.Icc 0 T₁) :=
    fun t ht ↦ concatControlAffine_of_le ht.2 x₁ x₂
  have hx_eq2 : Set.EqOn (concatControlAffine T₁ x₁ x₂) (fun t ↦ x₂ (t - T₁))
      (Set.Icc T₁ (T₁ + T₂)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · dsimp; rw [concatControlAffine_of_le le_rfl, sub_self, hx_match]
    · exact concatControlAffine_of_gt hgt x₁ x₂
  have hu_eq1 : Set.EqOn (concatControlAffine T₁ u₁ u₂) u₁ (Set.Icc 0 T₁) :=
    fun t ht ↦ concatControlAffine_of_le ht.2 u₁ u₂
  have hu_eq2 : Set.EqOn (concatControlAffine T₁ u₁ u₂) (fun t ↦ u₂ (t - T₁))
      (Set.Icc T₁ (T₁ + T₂)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · dsimp; rw [concatControlAffine_of_le le_rfl, sub_self, hu₁_end, hu₂_start]
    · exact concatControlAffine_of_gt hgt u₁ u₂
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [hIcc_union, continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨htraj₁.1.congr hu_eq1, ?_⟩
    have hshift : ContinuousOn (fun t : ℝ ↦ u₂ (t - T₁)) (Set.Icc T₁ (T₁ + T₂)) :=
      htraj₂.1.comp (continuous_id.sub continuous_const).continuousOn
        fun r hr ↦ ⟨sub_nonneg.mpr hr.1, by linarith [hr.2]⟩
    exact hshift.congr hu_eq2
  · have hd_left : ∀ r ∈ Set.Icc 0 T₁,
        HasDerivWithinAt (concatControlAffine T₁ x₁ x₂)
          (f (concatControlAffine T₁ x₁ x₂ r) + B *ᵥ concatControlAffine T₁ u₁ u₂ r)
          (Set.Icc 0 T₁) r := by
      intro r hr
      have hd1 := (htraj₁.2 r hr).congr hx_eq1 (hx_eq1 hr)
      rwa [← hx_eq1 hr, ← hu_eq1 hr] at hd1
    have hd_right : ∀ r ∈ Set.Icc T₁ (T₁ + T₂),
        HasDerivWithinAt (concatControlAffine T₁ x₁ x₂)
          (f (concatControlAffine T₁ x₁ x₂ r) + B *ᵥ concatControlAffine T₁ u₁ u₂ r)
          (Set.Icc T₁ (T₁ + T₂)) r := by
      intro r hr
      have hr' : r - T₁ ∈ Set.Icc 0 T₂ := ⟨sub_nonneg.mpr hr.1, by linarith [hr.2]⟩
      have hsub : HasDerivWithinAt (fun τ : ℝ ↦ τ - T₁) 1 (Set.Icc T₁ (T₁ + T₂)) r :=
        ((hasDerivAt_id r).sub_const T₁).hasDerivWithinAt
      have hmaps : Set.MapsTo (fun τ : ℝ ↦ τ - T₁) (Set.Icc T₁ (T₁ + T₂)) (Set.Icc 0 T₂) :=
        fun τ hτ ↦ ⟨sub_nonneg.mpr hτ.1, by linarith [hτ.2]⟩
      have hd_comp := (htraj₂.2 (r - T₁) hr').scomp r hsub hmaps
      rw [one_smul] at hd_comp
      have hd2 := hd_comp.congr hx_eq2 (hx_eq2 hr)
      change HasDerivWithinAt (concatControlAffine T₁ x₁ x₂)
        (f (x₂ (r - T₁)) + B *ᵥ u₂ (r - T₁)) (Set.Icc T₁ (T₁ + T₂)) r at hd2
      rw [hx_eq2 hr, hu_eq2 hr]
      exact hd2
    rcases lt_trichotomy t T₁ with hlt | heq | hgt
    · have hnhds : Set.Icc 0 T₁ ∈ nhdsWithin t (Set.Icc 0 (T₁ + T₂)) := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Iio T₁, isOpen_Iio, hlt, fun r hr ↦ ⟨hr.2.1, hr.1.le⟩⟩
      exact (hd_left t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hnhds
    · rw [heq, hIcc_union]
      exact (hd_left T₁ ⟨hT₁.le, le_rfl⟩).union (hd_right T₁ ⟨le_rfl, by linarith⟩)
    · have hnhds : Set.Icc T₁ (T₁ + T₂) ∈ nhdsWithin t (Set.Icc 0 (T₁ + T₂)) := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Ioi T₁, isOpen_Ioi, hgt, fun r hr ↦ ⟨hr.1.le, hr.2.2⟩⟩
      exact (hd_right t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hnhds

/-- A vector `v : Fin n → ℝ` is *fast-steerable* for `(polyHomogDrift 𝒜, B)` if for every state
ball radius `M ≥ 0`, error tolerance `ε > 0`, and horizon budget `T_max > 0`, there exist a
duration `T ∈ (0, T_max]`, a globally continuous control family `u : ℝ × ℝ → Fin m → ℝ` vanishing at
`t = 0` and `t = T`, and a state family `φ : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ` whose terminal map
`(x, s) ↦ φ x s T` is continuous on `closedBall 0 M ×ˢ Icc (-1) 1`, such that for every
`x ∈ closedBall 0 M` and `s ∈ Icc (-1) 1`, `(φ x s, fun t ↦ u (s, t))` is a trajectory of
`(polyHomogDrift 𝒜, B)` on `[0, T]` starting at `x` with `‖φ x s T - (x + s • v)‖ ≤ ε`. -/
@[expose] def IsFastSteerable {d n m : ℕ} (𝒜 : (Fin (d + 1) → Fin n) → ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (v : Fin n → ℝ) : Prop :=
  ∀ ⦃M ε T_max : ℝ⦄, 0 ≤ M → 0 < ε → 0 < T_max →
    ∃ T ∈ Set.Ioc 0 T_max,
      ∃ (u : ℝ × ℝ → Fin m → ℝ) (φ : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ),
        Continuous u ∧
        (∀ s : ℝ, u (s, 0) = 0 ∧ u (s, T) = 0) ∧
        ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ φ p.1 p.2 T)
          (Metric.closedBall 0 M ×ˢ Set.Icc (-1 : ℝ) 1) ∧
        ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) M, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
          φ x s 0 = x ∧
          IsControlAffineTrajectoryOn (polyHomogDrift 𝒜) B (φ x s) (fun t ↦ u (s, t)) 0 T ∧
          ‖φ x s T - (x + s • v)‖ ≤ ε

/-- Definitional equality for `PaperLib.Dynamics.IsFastSteerable`. -/
theorem isFastSteerable_def {d n m : ℕ} (𝒜 : (Fin (d + 1) → Fin n) → ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (v : Fin n → ℝ) :
    IsFastSteerable 𝒜 B v =
      (∀ ⦃M ε T_max : ℝ⦄, 0 ≤ M → 0 < ε → 0 < T_max →
        ∃ T ∈ Set.Ioc 0 T_max,
          ∃ (u : ℝ × ℝ → Fin m → ℝ) (φ : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ),
            Continuous u ∧
            (∀ s : ℝ, u (s, 0) = 0 ∧ u (s, T) = 0) ∧
            ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ φ p.1 p.2 T)
              (Metric.closedBall 0 M ×ˢ Set.Icc (-1 : ℝ) 1) ∧
            ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) M, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
              φ x s 0 = x ∧
              IsControlAffineTrajectoryOn (polyHomogDrift 𝒜) B (φ x s) (fun t ↦ u (s, t)) 0 T ∧
              ‖φ x s T - (x + s • v)‖ ≤ ε) := by
  rfl

@[grind =]
lemma isFastSteerable_iff {d n m : ℕ} {𝒜 : (Fin (d + 1) → Fin n) → ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {v : Fin n → ℝ} :
    IsFastSteerable 𝒜 B v ↔
      ∀ ⦃M ε T_max : ℝ⦄, 0 ≤ M → 0 < ε → 0 < T_max →
        ∃ T ∈ Set.Ioc 0 T_max,
          ∃ (u : ℝ × ℝ → Fin m → ℝ) (φ : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ),
            Continuous u ∧
            (∀ s : ℝ, u (s, 0) = 0 ∧ u (s, T) = 0) ∧
            ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ φ p.1 p.2 T)
              (Metric.closedBall 0 M ×ˢ Set.Icc (-1 : ℝ) 1) ∧
            ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) M, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
              φ x s 0 = x ∧
              IsControlAffineTrajectoryOn (polyHomogDrift 𝒜) B (φ x s) (fun t ↦ u (s, t)) 0 T ∧
              ‖φ x s T - (x + s • v)‖ ≤ ε :=
  Iff.rfl

private def clampVec {n : ℕ} (R : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ max (-R) (min R (x i))

private lemma clampVec_mem_closedBall {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : Fin n → ℝ) :
    clampVec R x ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampVec_eq_self {n : ℕ} {R : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) R) :
    clampVec R x = x := by
  have hR : 0 ≤ R := (norm_nonneg x).trans (by simpa [Metric.mem_closedBall] using hx)
  have hx' : ∀ i, ‖x i‖ ≤ R :=
    (pi_norm_le_iff_of_nonneg hR).mp (by simpa [Metric.mem_closedBall] using hx)
  ext i
  obtain ⟨h1, h2⟩ := abs_le.mp (by simpa [Real.norm_eq_abs] using hx' i)
  simp [clampVec, min_eq_right h2, max_eq_right h1]

private lemma lipschitzWith_clampVec {n : ℕ} (R : ℝ) :
    LipschitzWith 1 (clampVec R : (Fin n → ℝ) → (Fin n → ℝ)) := by
  have hcoord : LipschitzWith 1 (fun r : ℝ ↦ max (-R) (min R r)) :=
    (LipschitzWith.id.const_min R).const_max (-R)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  refine (hcoord.dist_le_mul (x i) (y i)).trans ?_
  rw [NNReal.coe_one, one_mul]
  exact dist_le_pi_dist x y i

private noncomputable def wCurve {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (k : ℝ) (x : Fin n → ℝ)
    (w : C(Set.Icc 0 T, Fin n → ℝ)) (t : ℝ) : Fin n → ℝ :=
  x + Real.exp (2 * k * t) • w (Set.projIcc 0 T hT t)

private lemma continuous_wCurve {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (k : ℝ) (x : Fin n → ℝ)
    (w : C(Set.Icc 0 T, Fin n → ℝ)) :
    Continuous (wCurve hT k x w) := by
  unfold wCurve
  have _hw : Continuous fun t : ℝ ↦ w (Set.projIcc 0 T hT t) :=
    w.continuous.comp continuous_projIcc
  fun_prop

private noncomputable def wOp {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {V : (Fin n → ℝ) → (Fin n → ℝ)}
    (hVc : Continuous V) {h : ℝ → Fin n → ℝ} (hh : Continuous h) (k : ℝ)
    (x : Fin n → ℝ) (s : ℝ) (w : C(Set.Icc 0 T, Fin n → ℝ)) :
    C(Set.Icc 0 T, Fin n → ℝ) where
  toFun t := Real.exp (-2 * k * t.val) •
    ∫ τ in (0 : ℝ)..t.val, (V (wCurve hT k x w τ) + s • h τ)
  continuous_toFun := by
    have hint_cont : Continuous fun τ : ℝ ↦ V (wCurve hT k x w τ) + s • h τ :=
      (hVc.comp (continuous_wCurve hT k x w)).add (hh.const_smul s)
    have hprim : Continuous fun r : ℝ ↦
        ∫ τ in (0 : ℝ)..r, (V (wCurve hT k x w τ) + s • h τ) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hint_cont.intervalIntegrable a b) 0
    exact (Real.continuous_exp.comp (by fun_prop)).smul (hprim.comp continuous_subtypeVal)

private lemma integral_exp_bound {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, k * Real.exp (2 * k * τ) = (Real.exp (2 * k * t) - 1) / 2 := by
  have hderiv : ∀ τ ∈ Set.uIcc 0 t,
      HasDerivAt (fun r : ℝ ↦ Real.exp (2 * k * r) / 2) (k * Real.exp (2 * k * τ)) τ := by
    intro τ _
    have hd := (((hasDerivAt_id τ).const_mul (2 * k)).exp).div_const 2
    refine hd.congr_deriv ?_
    dsimp; ring
  have hint : IntervalIntegrable (fun τ : ℝ ↦ k * Real.exp (2 * k * τ)) volume 0 t :=
    (by fun_prop : Continuous fun τ : ℝ ↦ k * Real.exp (2 * k * τ)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have _ := hk; have _ := ht
  simp [sub_div]

private lemma contractingWith_wOp {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {V : (Fin n → ℝ) → (Fin n → ℝ)} {K : ℝ≥0} (hV : LipschitzWith K V)
    {h : ℝ → Fin n → ℝ} (hh : Continuous h) (x : Fin n → ℝ) (s : ℝ) :
    ContractingWith (1 / 2 : ℝ≥0)
      (wOp hT hV.continuous hh ((K : ℝ) + 1) x s) := by
  let k : ℝ := (K : ℝ) + 1
  have hk : 0 < k := by positivity
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
  refine (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ ?_
  have hc1 : Continuous fun τ : ℝ ↦ V (wCurve hT k x w₁ τ) + s • h τ :=
    (hV.continuous.comp (continuous_wCurve hT k x w₁)).add (hh.const_smul s)
  have hc2 : Continuous fun τ : ℝ ↦ V (wCurve hT k x w₂ τ) + s • h τ :=
    (hV.continuous.comp (continuous_wCurve hT k x w₂)).add (hh.const_smul s)
  have hsub :
      (∫ τ in (0 : ℝ)..t.val, (V (wCurve hT k x w₁ τ) + s • h τ)) -
        (∫ τ in (0 : ℝ)..t.val, (V (wCurve hT k x w₂ τ) + s • h τ)) =
      ∫ τ in (0 : ℝ)..t.val, (V (wCurve hT k x w₁ τ) - V (wCurve hT k x w₂ τ)) := by
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t.val)
      (hc2.intervalIntegrable 0 t.val)]
    exact intervalIntegral.integral_congr fun τ _ ↦ by abel
  change dist (wOp hT hV.continuous hh k x s w₁ t)
    (wOp hT hV.continuous hh k x s w₂ t) ≤ 1 / 2 * dist w₁ w₂
  rw [dist_eq_norm]
  dsimp [wOp]
  rw [← smul_sub, hsub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpt : ∀ τ ∈ Set.Icc 0 t.val,
      ‖V (wCurve hT k x w₁ τ) - V (wCurve hT k x w₂ τ)‖ ≤
        (k * Real.exp (2 * k * τ)) * dist w₁ w₂ := by
    intro τ hτ
    have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans t.property.2⟩
    calc
      ‖V (wCurve hT k x w₁ τ) - V (wCurve hT k x w₂ τ)‖
        = dist (V (wCurve hT k x w₁ τ)) (V (wCurve hT k x w₂ τ)) := (dist_eq_norm _ _).symm
      _ ≤ (K : ℝ) * dist (wCurve hT k x w₁ τ) (wCurve hT k x w₂ τ) := hV.dist_le_mul _ _
      _ ≤ k * dist (wCurve hT k x w₁ τ) (wCurve hT k x w₂ τ) := by gcongr; dsimp [k]; linarith
      _ = k * (Real.exp (2 * k * τ) * dist (w₁ ⟨τ, hτT⟩) (w₂ ⟨τ, hτT⟩)) := by
          rw [dist_eq_norm, wCurve, wCurve, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
            Real.norm_of_nonneg (Real.exp_pos _).le, Set.projIcc_of_mem hT hτT, ← dist_eq_norm]
      _ ≤ (k * Real.exp (2 * k * τ)) * dist w₁ w₂ := by
          rw [← mul_assoc]
          gcongr
          exact ContinuousMap.dist_apply_le_dist (f := w₁) (g := w₂) ⟨τ, hτT⟩
  have hint_bound :
      ‖∫ τ in (0 : ℝ)..t.val, (V (wCurve hT k x w₁ τ) - V (wCurve hT k x w₂ τ))‖ ≤
        ∫ τ in (0 : ℝ)..t.val, (k * Real.exp (2 * k * τ)) * dist w₁ w₂ :=
    intervalIntegral.norm_integral_le_of_norm_le t.property.1
      (Filter.Eventually.of_forall fun τ hτ ↦ hpt τ ⟨hτ.1.le, hτ.2⟩)
      ((by fun_prop : Continuous fun τ : ℝ ↦
        (k * Real.exp (2 * k * τ)) * dist w₁ w₂).intervalIntegrable 0 t.val)
  calc
    Real.exp (-2 * k * t.val) *
        ‖∫ τ in (0 : ℝ)..t.val, (V (wCurve hT k x w₁ τ) - V (wCurve hT k x w₂ τ))‖
      ≤ Real.exp (-2 * k * t.val) *
          ∫ τ in (0 : ℝ)..t.val, (k * Real.exp (2 * k * τ)) * dist w₁ w₂ := by gcongr
    _ = Real.exp (-2 * k * t.val) * (((Real.exp (2 * k * t.val) - 1) / 2) * dist w₁ w₂) := by
        rw [intervalIntegral.integral_mul_const, integral_exp_bound hk t.property.1]
    _ ≤ Real.exp (-2 * k * t.val) * ((Real.exp (2 * k * t.val) / 2) * dist w₁ w₂) := by
        have := dist_nonneg (x := w₁) (y := w₂)
        gcongr; linarith
    _ = 1 / 2 * dist w₁ w₂ := by
        have hexp : Real.exp (-2 * k * t.val) * Real.exp (2 * k * t.val) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc
          Real.exp (-2 * k * t.val) * (Real.exp (2 * k * t.val) / 2 * dist w₁ w₂)
            = (Real.exp (-2 * k * t.val) * Real.exp (2 * k * t.val)) * (1 / 2 * dist w₁ w₂) := by
                ring
          _ = 1 / 2 * dist w₁ w₂ := by rw [hexp, one_mul]

/-- Global primitive solution of $\dot{z}(t) = V(z(t)) + s \cdot h(t)$ with $z(0) = x$ on $[0, T]$
for globally Lipschitz $V$ and continuous $h$. -/
private noncomputable def forcedGlobalSol {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {V : (Fin n → ℝ) → (Fin n → ℝ)} {K : ℝ≥0} (hV : LipschitzWith K V)
    {h : ℝ → Fin n → ℝ} (hh : Continuous h) (x : Fin n → ℝ) (s : ℝ) (t : ℝ) : Fin n → ℝ :=
  let k : ℝ := (K : ℝ) + 1
  let wFix := ContractingWith.fixedPoint _ (contractingWith_wOp hT hV hh x s)
  x + ∫ τ in (0 : ℝ)..t, (V (wCurve hT k x wFix τ) + s • h τ)

private lemma forcedGlobalSol_eq_wCurve_on_Icc {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {V : (Fin n → ℝ) → (Fin n → ℝ)} {K : ℝ≥0} (hV : LipschitzWith K V)
    {h : ℝ → Fin n → ℝ} (hh : Continuous h) (x : Fin n → ℝ) (s : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    forcedGlobalSol hT hV hh x s t =
      wCurve hT ((K : ℝ) + 1) x
        (ContractingWith.fixedPoint _ (contractingWith_wOp hT hV hh x s)) t := by
  let k : ℝ := (K : ℝ) + 1
  let wFix := ContractingWith.fixedPoint _ (contractingWith_wOp hT hV hh x s)
  have hfp : wOp hT hV.continuous hh k x s wFix = wFix :=
    ContractingWith.fixedPoint_isFixedPt _
  have hpt := congrArg (fun f : C(Set.Icc 0 T, Fin n → ℝ) ↦ f ⟨t, ht⟩) hfp
  dsimp [wOp] at hpt
  rw [forcedGlobalSol, wCurve, Set.projIcc_of_mem hT ht, ← hpt, smul_smul, ← Real.exp_add]
  have hzero : 2 * k * t + -2 * k * t = 0 := by ring
  rw [hzero, Real.exp_zero, one_smul]

private lemma forcedGlobalSol_zero {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {V : (Fin n → ℝ) → (Fin n → ℝ)} {K : ℝ≥0} (hV : LipschitzWith K V)
    {h : ℝ → Fin n → ℝ} (hh : Continuous h) (x : Fin n → ℝ) (s : ℝ) :
    forcedGlobalSol hT hV hh x s 0 = x := by
  simp [forcedGlobalSol]

private lemma hasDerivWithinAt_forcedGlobalSol {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {V : (Fin n → ℝ) → (Fin n → ℝ)} {K : ℝ≥0} (hV : LipschitzWith K V)
    {h : ℝ → Fin n → ℝ} (hh : Continuous h) (x : Fin n → ℝ) (s : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (forcedGlobalSol hT hV hh x s)
      (V (forcedGlobalSol hT hV hh x s t) + s • h t) (Set.Icc 0 T) t := by
  let k : ℝ := (K : ℝ) + 1
  let wFix := ContractingWith.fixedPoint _ (contractingWith_wOp hT hV hh x s)
  have hint_cont : Continuous fun τ : ℝ ↦ V (wCurve hT k x wFix τ) + s • h τ :=
    (hV.continuous.comp (continuous_wCurve hT k x wFix)).add (hh.const_smul s)
  have hd : HasDerivAt (forcedGlobalSol hT hV hh x s)
      (V (wCurve hT k x wFix t) + s • h t) t := by
    unfold forcedGlobalSol
    exact (intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 t)
      (hint_cont.stronglyMeasurableAtFilter volume (nhds t)) hint_cont.continuousAt).const_add x
  rw [← forcedGlobalSol_eq_wCurve_on_Icc hT hV hh x s ht] at hd
  exact hd.hasDerivWithinAt

private lemma forcedGlobalSol_dev_bound {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {V : (Fin n → ℝ) → (Fin n → ℝ)} {K : ℝ≥0} (hV : LipschitzWith K V)
    {L : ℝ} (hL : 0 ≤ L) (hVb : ∀ y : Fin n → ℝ, ‖V y‖ ≤ L)
    {h : ℝ → Fin n → ℝ} (hh : Continuous h) (x : Fin n → ℝ) (s : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    ‖forcedGlobalSol hT hV hh x s t - (x + ∫ τ in (0 : ℝ)..t, s • h τ)‖ ≤ T * L := by
  dsimp only [forcedGlobalSol]
  let wFix := ContractingWith.fixedPoint _ (contractingWith_wOp hT hV hh x s)
  have hc_v : Continuous fun τ : ℝ ↦ V (wCurve hT ((K : ℝ) + 1) x wFix τ) :=
    hV.continuous.comp (continuous_wCurve hT _ x wFix)
  have hc_h : Continuous fun τ : ℝ ↦ s • h τ := hh.const_smul s
  rw [intervalIntegral.integral_add (hc_v.intervalIntegrable 0 t) (hc_h.intervalIntegrable 0 t),
    add_sub_add_left_eq_sub, add_sub_cancel_right]
  calc
    ‖∫ τ in (0 : ℝ)..t, V (wCurve hT ((K : ℝ) + 1) x wFix τ)‖
      ≤ L * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hVb _
    _ = t * L := by rw [sub_zero, abs_of_nonneg ht.1, mul_comm]
    _ ≤ T * L := mul_le_mul_of_nonneg_right ht.2 hL

private lemma continuous_forcedGlobalSol_end {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {V : (Fin n → ℝ) → (Fin n → ℝ)} {K : ℝ≥0} (hV : LipschitzWith K V)
    {h : ℝ → Fin n → ℝ} (hh : Continuous h) :
    Continuous fun p : (Fin n → ℝ) × ℝ ↦ forcedGlobalSol hT hV hh p.1 p.2 T := by
  let k : ℝ := (K : ℝ) + 1
  let wFix : (Fin n → ℝ) × ℝ → C(Set.Icc 0 T, Fin n → ℝ) :=
    fun p ↦ ContractingWith.fixedPoint _ (contractingWith_wOp hT hV hh p.1 p.2)
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hh.continuousOn (s := Set.Icc 0 T))
  let Mh : ℝ := max M₀ 0
  have hMh_nonneg : 0 ≤ Mh := le_max_right M₀ 0
  have hMh : ∀ τ ∈ Set.Icc 0 T, ‖h τ‖ ≤ Mh := fun τ hτ ↦ (hM₀ τ hτ).trans (le_max_left M₀ 0)
  have hwFix_cont : Continuous wFix := by
    rw [Metric.continuous_iff]
    intro p₀ ε hε
    let Lparam : ℝ := T * ((K : ℝ) + Mh) + 1
    have hLp : 0 < Lparam := by positivity
    refine ⟨ε / (4 * Lparam), by positivity, fun p hp ↦ ?_⟩
    have hdist_op : ∀ w : C(Set.Icc 0 T, Fin n → ℝ),
        dist (wOp hT hV.continuous hh k p.1 p.2 w)
          (wOp hT hV.continuous hh k p₀.1 p₀.2 w) ≤
            T * ((K : ℝ) * dist p.1 p₀.1 + Mh * dist p.2 p₀.2) := by
      intro w
      refine (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ ?_
      have hc1 : Continuous fun τ : ℝ ↦ V (wCurve hT k p.1 w τ) + p.2 • h τ :=
        (hV.continuous.comp (continuous_wCurve hT k p.1 w)).add (hh.const_smul p.2)
      have hc2 : Continuous fun τ : ℝ ↦ V (wCurve hT k p₀.1 w τ) + p₀.2 • h τ :=
        (hV.continuous.comp (continuous_wCurve hT k p₀.1 w)).add (hh.const_smul p₀.2)
      rw [dist_eq_norm]
      dsimp [wOp]
      rw [← smul_sub,
        ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t.val)
          (hc2.intervalIntegrable 0 t.val),
        norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le : Real.exp (-2 * k * t.val) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have hk0 : 0 ≤ k := by dsimp [k]; positivity
        nlinarith [t.property.1]
      have hint_le :
          ‖∫ τ in (0 : ℝ)..t.val, ((V (wCurve hT k p.1 w τ) + p.2 • h τ) -
              (V (wCurve hT k p₀.1 w τ) + p₀.2 • h τ))‖ ≤
            ((K : ℝ) * dist p.1 p₀.1 + Mh * dist p.2 p₀.2) * |t.val - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
        have hτT : τ ∈ Set.Icc 0 T :=
          Set.uIoc_subset_uIcc hτ |> Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ t.property
        have hsplit : (V (wCurve hT k p.1 w τ) + p.2 • h τ) -
            (V (wCurve hT k p₀.1 w τ) + p₀.2 • h τ) =
            (V (wCurve hT k p.1 w τ) - V (wCurve hT k p₀.1 w τ)) +
              (p.2 - p₀.2) • h τ := by
          rw [sub_smul]
          abel
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [← dist_eq_norm]
          refine (hV.dist_le_mul _ _).trans ?_
          have hw_sub : dist (wCurve hT k p.1 w τ) (wCurve hT k p₀.1 w τ) = dist p.1 p₀.1 := by
            simp [wCurve, dist_eq_norm, add_sub_add_right_eq_sub]
          rw [hw_sub]
        · rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq, mul_comm]
          exact mul_le_mul_of_nonneg_right (hMh τ hτT) dist_nonneg
      calc
        Real.exp (-2 * k * t.val) *
            ‖∫ τ in (0 : ℝ)..t.val, ((V (wCurve hT k p.1 w τ) + p.2 • h τ) -
              (V (wCurve hT k p₀.1 w τ) + p₀.2 • h τ))‖
          ≤ 1 * (((K : ℝ) * dist p.1 p₀.1 + Mh * dist p.2 p₀.2) * |t.val - 0|) :=
            mul_le_mul hexp_le hint_le (norm_nonneg _) zero_le_one
        _ = ((K : ℝ) * dist p.1 p₀.1 + Mh * dist p.2 p₀.2) * t.val := by
            rw [one_mul, sub_zero, abs_of_nonneg t.property.1]
        _ ≤ T * ((K : ℝ) * dist p.1 p₀.1 + Mh * dist p.2 p₀.2) := by
            rw [mul_comm T]; gcongr; exact t.property.2
    have hfp_lip := (contractingWith_wOp hT hV hh p.1 p.2).fixedPoint_lipschitz_in_map
      (contractingWith_wOp hT hV hh p₀.1 p₀.2) hdist_op
    have hd1 : dist p.1 p₀.1 ≤ dist p p₀ := by rw [Prod.dist_eq]; exact le_max_left _ _
    have hd2 : dist p.2 p₀.2 ≤ dist p p₀ := by rw [Prod.dist_eq]; exact le_max_right _ _
    have hnum : T * ((K : ℝ) * dist p.1 p₀.1 + Mh * dist p.2 p₀.2) ≤ Lparam * dist p p₀ := by
      have hsum_d : (K : ℝ) * dist p.1 p₀.1 + Mh * dist p.2 p₀.2 ≤
          ((K : ℝ) + Mh) * dist p p₀ := by
        nlinarith [NNReal.coe_nonneg K, hMh_nonneg, hd1, hd2]
      have hmul_T := mul_le_mul_of_nonneg_left hsum_d hT
      dsimp [Lparam]
      linarith [dist_nonneg (x := p) (y := p₀)]
    have h12 : (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    change dist (wFix p) (wFix p₀) < ε
    dsimp [wFix]
    rw [h12] at hfp_lip
    have hle2 : dist (ContractingWith.fixedPoint _ (contractingWith_wOp hT hV hh p.1 p.2))
        (ContractingWith.fixedPoint _ (contractingWith_wOp hT hV hh p₀.1 p₀.2)) ≤
          2 * (Lparam * dist p p₀) := by linarith
    have hlt2 : 2 * (Lparam * dist p p₀) < ε := by
      have hp' : Lparam * dist p p₀ < Lparam * (ε / (4 * Lparam)) :=
        mul_lt_mul_of_pos_left hp hLp
      have hsimp : Lparam * (ε / (4 * Lparam)) = ε / 4 := by field_simp [hLp.ne']
      linarith
    exact hle2.trans_lt hlt2
  have heq : (fun p : (Fin n → ℝ) × ℝ ↦ forcedGlobalSol hT hV hh p.1 p.2 T) =
      fun p : (Fin n → ℝ) × ℝ ↦ p.1 + Real.exp (2 * k * T) • wFix p ⟨T, ⟨hT, le_rfl⟩⟩ := by
    ext p i
    rw [forcedGlobalSol_eq_wCurve_on_Icc hT hV hh p.1 p.2 ⟨hT, le_rfl⟩]
    dsimp [wCurve, wFix, k]
    rw [Set.projIcc_of_mem hT ⟨hT, le_rfl⟩]
  rw [heq]
  have heval_map : Continuous fun f : C(Set.Icc 0 T, Fin n → ℝ) ↦ f ⟨T, ⟨hT, le_rfl⟩⟩ :=
    Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hgf ↦
      (ContinuousMap.dist_apply_le_dist (f := g) (g := f) ⟨T, ⟨hT, le_rfl⟩⟩).trans_lt hgf⟩
  have heval : Continuous fun p : (Fin n → ℝ) × ℝ ↦ wFix p ⟨T, ⟨hT, le_rfl⟩⟩ :=
    heval_map.comp hwFix_cont
  exact continuous_fst.add (heval.const_smul (Real.exp (2 * k * T)))

/-! ### 2. Bubble input pulses and the fast-steerable submodule -/

private noncomputable def unitBubble (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if r ≤ 1 then 6 * r * (1 - r) else 0

private lemma continuous_unitBubble : Continuous unitBubble := by
  unfold unitBubble
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const (fun r hr ↦ ?_)
  · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
      (fun r hr ↦ ?_)
    have hr' : r = 1 := hr
    rw [hr']; ring
  · have hr' : r = 0 := hr
    rw [hr']; simp

private lemma unitBubble_nonneg (r : ℝ) : 0 ≤ unitBubble r := by
  unfold unitBubble
  split_ifs with h1 h2
  · exact le_rfl
  · have _hr0 : 0 < r := not_le.mp h1
    nlinarith
  · exact le_rfl

private lemma integral_unitBubble_one : ∫ r in (0 : ℝ)..1, unitBubble r = 1 := by
  have heq : Set.EqOn unitBubble (fun r : ℝ ↦ 6 * r * (1 - r)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro r hr
    unfold unitBubble
    rcases eq_or_lt_of_le hr.1 with rfl | hpos
    · simp
    · simp [not_le.mpr hpos, hr.2]
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ 3 * τ ^ 2 - 2 * τ ^ 3) (6 * r * (1 - r)) r := by
    intro r _
    have hd1 : HasDerivAt (fun τ : ℝ ↦ 3 * τ ^ 2) (6 * r) r :=
      ((hasDerivAt_pow 2 r).const_mul 3).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun τ : ℝ ↦ 2 * τ ^ 3) (6 * r ^ 2) r :=
      ((hasDerivAt_pow 3 r).const_mul 2).congr_deriv (by ring)
    exact (hd1.sub hd2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun r : ℝ ↦ 6 * r * (1 - r)).intervalIntegrable 0 1)]
  norm_num

private lemma integral_scaled_unitBubble_eq_one {T : ℝ} (hT : 0 < T) :
    ∫ τ in (0 : ℝ)..T, T⁻¹ * unitBubble (τ / T) = 1 := by
  have hchg := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := T)
    unitBubble (inv_ne_zero hT.ne')
  simp only [zero_mul, mul_inv_cancel₀ hT.ne', inv_inv, smul_eq_mul] at hchg
  calc
    (∫ τ in (0 : ℝ)..T, T⁻¹ * unitBubble (τ / T))
      = T⁻¹ * ∫ τ in (0 : ℝ)..T, unitBubble (τ * T⁻¹) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun τ _ ↦ by rw [div_eq_mul_inv]
    _ = T⁻¹ * (T * ∫ r in (0 : ℝ)..1, unitBubble r) := by rw [hchg]
    _ = 1 := by rw [inv_mul_cancel_left₀ hT.ne', integral_unitBubble_one]

private lemma integral_scaled_unitBubble_le_one {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc 0 T) :
    0 ≤ ∫ τ in (0 : ℝ)..t, T⁻¹ * unitBubble (τ / T) ∧
      (∫ τ in (0 : ℝ)..t, T⁻¹ * unitBubble (τ / T)) ≤ 1 := by
  have hf_cont : Continuous fun τ : ℝ ↦ T⁻¹ * unitBubble (τ / T) :=
    continuous_const.mul (continuous_unitBubble.comp (continuous_id.div_const T))
  have hf_nonneg : ∀ τ : ℝ, 0 ≤ T⁻¹ * unitBubble (τ / T) :=
    fun τ ↦ mul_nonneg (inv_nonneg.mpr hT.le) (unitBubble_nonneg _)
  refine ⟨intervalIntegral.integral_nonneg ht.1 fun τ _ ↦ hf_nonneg τ, ?_⟩
  rw [← integral_scaled_unitBubble_eq_one hT,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 t) (hf_cont.intervalIntegrable t T)]
  have hrem : 0 ≤ ∫ τ in t..T, T⁻¹ * unitBubble (τ / T) :=
    intervalIntegral.integral_nonneg ht.2 fun τ _ ↦ hf_nonneg τ
  linarith

/-- Every direct input vector $B w \in \mathrm{im}(B)$ is fast-steerable for
`(polyHomogDrift 𝒜, B)`. -/
theorem mulVec_mem_isFastSteerable {d n m : ℕ} (𝒜 : (Fin (d + 1) → Fin n) → ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (w : Fin m → ℝ) :
    IsFastSteerable 𝒜 B (B *ᵥ w) := by
  intro M ε T_max hM hε hT_max
  let v : Fin n → ℝ := B *ᵥ w
  let R : ℝ := M + ‖v‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨K_R, hK_R⟩ := (contDiff_polyHomogDrift (m := 1) 𝒜).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).exists_bound_of_continuousOn
    (contDiff_polyHomogDrift (m := 1) 𝒜).continuous.continuousOn
  let L_R : ℝ := max L₀ 0
  have hL_R_nonneg : 0 ≤ L_R := le_max_right L₀ 0
  let PR : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ polyHomogDrift 𝒜 (clampVec R y)
  have hPR_lip : LipschitzWith K_R PR := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    exact (hK_R.dist_le_mul _ (clampVec_mem_closedBall hR y₁) _
      (clampVec_mem_closedBall hR y₂)).trans
      (mul_le_mul_of_nonneg_left
        ((lipschitzWith_clampVec R).dist_le_mul y₁ y₂ |>.trans (by simp)) (NNReal.coe_nonneg K_R))
  have hPR_bound : ∀ y : Fin n → ℝ, ‖PR y‖ ≤ L_R :=
    fun y ↦ (hL₀ _ (clampVec_mem_closedBall hR y)).trans (le_max_left L₀ 0)
  let T : ℝ := min T_max (min 1 ε / (L_R + 1))
  have hT_pos : 0 < T := lt_min hT_max (div_pos (lt_min zero_lt_one hε) (by positivity))
  have hTL : T * L_R ≤ min 1 ε := by
    calc
      T * L_R ≤ (min 1 ε / (L_R + 1)) * L_R :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hL_R_nonneg
      _ = min 1 ε * (L_R / (L_R + 1)) := by ring
      _ ≤ min 1 ε * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = min 1 ε := mul_one _
  let h : ℝ → Fin n → ℝ := fun τ ↦ (T⁻¹ * unitBubble (τ / T)) • v
  have hh_cont : Continuous h :=
    (continuous_const.mul (continuous_unitBubble.comp (continuous_id.div_const T))).smul
      continuous_const
  let u : ℝ × ℝ → Fin m → ℝ := fun p ↦ (p.1 * (T⁻¹ * unitBubble (p.2 / T))) • w
  have hu_cont : Continuous u :=
    (continuous_fst.mul
      (continuous_const.mul (continuous_unitBubble.comp (continuous_snd.div_const T)))).smul
      continuous_const
  let φ : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun x s t ↦ forcedGlobalSol hT_pos.le hPR_lip hh_cont x s t
  refine ⟨T, ⟨hT_pos, min_le_left _ _⟩, u, φ, hu_cont, ?_, ?_, ?_⟩
  · intro s
    have hb0 : unitBubble 0 = 0 := by simp [unitBubble]
    have hb1 : unitBubble (T / T) = 0 := by rw [div_self hT_pos.ne']; simp [unitBubble]
    simp [u, hb0, hb1]
  · exact (continuous_forcedGlobalSol_end hT_pos.le hPR_lip hh_cont).continuousOn
  · intro x hx s hs
    have hs_abs : |s| ≤ 1 := abs_le.mpr hs
    have hx_norm : ‖x‖ ≤ M := by simpa [Metric.mem_closedBall] using hx
    have hBu_eq : ∀ τ : ℝ, B *ᵥ u (s, τ) = s • h τ := by
      intro τ; dsimp [u, h, v]; rw [Matrix.mulVec_smul, smul_smul]
    have hint_h : ∀ t ∈ Set.Icc 0 T,
        ∫ τ in (0 : ℝ)..t, s • h τ =
          (s * ∫ τ in (0 : ℝ)..t, T⁻¹ * unitBubble (τ / T)) • v := by
      intro t _
      dsimp [h]
      have hsc : Continuous fun τ : ℝ ↦ s * (T⁻¹ * unitBubble (τ / T)) :=
        continuous_const.mul
          (continuous_const.mul (continuous_unitBubble.comp (continuous_id.div_const T)))
      have hcongr : (fun τ : ℝ ↦ s • ((T⁻¹ * unitBubble (τ / T)) • v)) =
          fun τ : ℝ ↦ (s * (T⁻¹ * unitBubble (τ / T))) • v := by ext τ i; simp [mul_assoc]
      rw [hcongr]
      let smulV : ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
      change (∫ τ in (0 : ℝ)..t, smulV (s * (T⁻¹ * unitBubble (τ / T)))) =
        smulV (s * ∫ τ in (0 : ℝ)..t, T⁻¹ * unitBubble (τ / T))
      rw [smulV.intervalIntegral_comp_comm (hsc.intervalIntegrable 0 t),
        intervalIntegral.integral_const_mul]
    have hdev : ∀ t ∈ Set.Icc 0 T,
        ‖φ x s t - (x + ∫ τ in (0 : ℝ)..t, s • h τ)‖ ≤ T * L_R :=
      fun t ht ↦ forcedGlobalSol_dev_bound hT_pos.le hPR_lip hL_R_nonneg hPR_bound hh_cont x s ht
    have hstay : ∀ t ∈ Set.Icc 0 T, φ x s t ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨hb_nonneg, hb_le⟩ := integral_scaled_unitBubble_le_one hT_pos ht
      have hnorm_int : ‖∫ τ in (0 : ℝ)..t, s • h τ‖ ≤ ‖v‖ := by
        rw [hint_h t ht, norm_smul, Real.norm_eq_abs, abs_mul]
        calc
          |s| * |∫ τ in (0 : ℝ)..t, T⁻¹ * unitBubble (τ / T)| * ‖v‖
            ≤ 1 * 1 * ‖v‖ := by gcongr; rw [abs_of_nonneg hb_nonneg]; exact hb_le
          _ = ‖v‖ := by ring
      have h1 := hdev t ht
      have h3 : ‖φ x s t‖ ≤ ‖x‖ + ‖∫ τ in (0 : ℝ)..t, s • h τ‖ +
          ‖φ x s t - (x + ∫ τ in (0 : ℝ)..t, s • h τ)‖ := by
        calc
          ‖φ x s t‖ = ‖(x + ∫ τ in (0 : ℝ)..t, s • h τ) +
              (φ x s t - (x + ∫ τ in (0 : ℝ)..t, s • h τ))‖ := by abel_nf
          _ ≤ ‖x + ∫ τ in (0 : ℝ)..t, s • h τ‖ +
              ‖φ x s t - (x + ∫ τ in (0 : ℝ)..t, s • h τ)‖ := norm_add_le _ _
          _ ≤ ‖x‖ + ‖∫ τ in (0 : ℝ)..t, s • h τ‖ +
              ‖φ x s t - (x + ∫ τ in (0 : ℝ)..t, s • h τ)‖ := by gcongr; exact norm_add_le _ _
      have hTL1 : T * L_R ≤ 1 := hTL.trans (min_le_left 1 ε)
      dsimp [R]; linarith
    refine ⟨forcedGlobalSol_zero hT_pos.le hPR_lip hh_cont x s, ⟨?_, fun t ht ↦ ?_⟩, ?_⟩
    · exact (hu_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    · have hd := hasDerivWithinAt_forcedGlobalSol hT_pos.le hPR_lip hh_cont x s ht
      have hPR_eq : PR (φ x s t) = polyHomogDrift 𝒜 (φ x s t) := by
        dsimp [PR]; rw [clampVec_eq_self (hstay t ht)]
      change HasDerivWithinAt (φ x s) (PR (φ x s t) + s • h t) (Set.Icc 0 T) t at hd
      rw [hPR_eq, ← hBu_eq t] at hd
      exact hd
    · have hT_mem : T ∈ Set.Icc 0 T := ⟨hT_pos.le, le_rfl⟩
      have hint_end : ∫ τ in (0 : ℝ)..T, s • h τ = s • v := by
        rw [hint_h T hT_mem, integral_scaled_unitBubble_eq_one hT_pos, mul_one]
      rw [← hint_end]
      exact (hdev T hT_mem).trans (hTL.trans (min_le_right 1 ε))

/-- The zero vector is fast-steerable for every homogeneous polynomial control-affine system. -/
theorem isFastSteerable_zero {d n m : ℕ} (𝒜 : (Fin (d + 1) → Fin n) → ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    IsFastSteerable 𝒜 B 0 := by
  simpa using mulVec_mem_isFastSteerable 𝒜 B 0

/-- Fast-steerable directions are closed under vector addition via trajectory concatenation. -/
theorem IsFastSteerable.add {d n m : ℕ} {𝒜 : (Fin (d + 1) → Fin n) → ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {v₁ v₂ : Fin n → ℝ}
    (hv₁ : IsFastSteerable 𝒜 B v₁) (hv₂ : IsFastSteerable 𝒜 B v₂) :
    IsFastSteerable 𝒜 B (v₁ + v₂) := by
  intro M ε T_max hM hε hT_max
  let M₂ : ℝ := M + ‖v₁‖ + ε / 2
  have hM₂ : 0 ≤ M₂ := by dsimp [M₂]; positivity
  obtain ⟨T₁, hT₁, u₁, φ₁, hu₁_cont, hu₁_end, hφ₁_cont, hφ₁_spec⟩ :=
    hv₁ hM (half_pos hε) (half_pos hT_max)
  obtain ⟨T₂, hT₂, u₂, φ₂, hu₂_cont, hu₂_end, hφ₂_cont, hφ₂_spec⟩ :=
    hv₂ hM₂ (half_pos hε) (half_pos hT_max)
  let u : ℝ × ℝ → Fin m → ℝ :=
    fun p ↦ concatControlAffine T₁ (fun t ↦ u₁ (p.1, t)) (fun t ↦ u₂ (p.1, t)) p.2
  let φ : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun x s t ↦ concatControlAffine T₁ (φ₁ x s) (φ₂ (φ₁ x s T₁) s) t
  have hu_cont : Continuous u :=
    continuous_concatControlAffine_param T₁ hu₁_cont hu₂_cont
      fun s ↦ (hu₁_end s).2.trans (hu₂_end s).1.symm
  have hmaps_mid : Set.MapsTo (fun p : (Fin n → ℝ) × ℝ ↦ (φ₁ p.1 p.2 T₁, p.2))
      (Metric.closedBall 0 M ×ˢ Set.Icc (-1 : ℝ) 1)
      (Metric.closedBall 0 M₂ ×ˢ Set.Icc (-1 : ℝ) 1) := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    refine ⟨?_, hs⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_norm : ‖x‖ ≤ M := by simpa [Metric.mem_closedBall] using hx
    have hs_abs : |s| ≤ 1 := abs_le.mpr hs
    have h1 := (hφ₁_spec x hx s hs).2.2
    have h2 : ‖x + s • v₁‖ ≤ M + ‖v₁‖ := by
      calc
        ‖x + s • v₁‖ ≤ ‖x‖ + ‖s • v₁‖ := norm_add_le _ _
        _ = ‖x‖ + |s| * ‖v₁‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M + 1 * ‖v₁‖ := by gcongr
        _ = M + ‖v₁‖ := by ring
    calc
      ‖φ₁ x s T₁‖ = ‖(x + s • v₁) + (φ₁ x s T₁ - (x + s • v₁))‖ := by abel_nf
      _ ≤ ‖x + s • v₁‖ + ‖φ₁ x s T₁ - (x + s • v₁)‖ := norm_add_le _ _
      _ ≤ M + ‖v₁‖ + ε / 2 := add_le_add h2 h1
  refine ⟨T₁ + T₂, ⟨by linarith [hT₁.1, hT₂.1], by linarith [hT₁.2, hT₂.2]⟩, u, φ, hu_cont,
    ?_, ?_, ?_⟩
  · intro s
    have hgt : T₁ < T₁ + T₂ := by linarith [hT₂.1]
    simp [u, hT₁.1.le, hgt, (hu₁_end s).1, (hu₂_end s).2]
  · have hgt : T₁ < T₁ + T₂ := by linarith [hT₂.1]
    have heq : (fun p : (Fin n → ℝ) × ℝ ↦ φ p.1 p.2 (T₁ + T₂)) =
        fun p : (Fin n → ℝ) × ℝ ↦ φ₂ (φ₁ p.1 p.2 T₁) p.2 T₂ := by
      ext p i; simp [φ, hgt]
    rw [heq]
    exact hφ₂_cont.comp (hφ₁_cont.prodMk continuousOn_snd) hmaps_mid
  · intro x hx s hs
    obtain ⟨hφ₁_0, htraj₁, herr₁⟩ := hφ₁_spec x hx s hs
    have hy_mem : φ₁ x s T₁ ∈ Metric.closedBall (0 : Fin n → ℝ) M₂ := (@hmaps_mid (x, s) ⟨hx, hs⟩).1
    obtain ⟨hφ₂_0, htraj₂, herr₂⟩ := hφ₂_spec (φ₁ x s T₁) hy_mem s hs
    have hgt : T₁ < T₁ + T₂ := by linarith [hT₂.1]
    refine ⟨by simp [φ, hT₁.1.le, hφ₁_0],
      isControlAffineTrajectoryOn_concatControlAffine hT₁.1 hT₂.1 htraj₁ htraj₂ hφ₂_0.symm
        (hu₁_end s).2 (hu₂_end s).1, ?_⟩
    have hend : φ x s (T₁ + T₂) = φ₂ (φ₁ x s T₁) s T₂ := by simp [φ, hgt]
    rw [hend]
    calc
      ‖φ₂ (φ₁ x s T₁) s T₂ - (x + s • (v₁ + v₂))‖
        = ‖(φ₂ (φ₁ x s T₁) s T₂ - (φ₁ x s T₁ + s • v₂)) +
            (φ₁ x s T₁ - (x + s • v₁))‖ := by rw [smul_add]; abel_nf
      _ ≤ ‖φ₂ (φ₁ x s T₁) s T₂ - (φ₁ x s T₁ + s • v₂)‖ +
            ‖φ₁ x s T₁ - (x + s • v₁)‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add herr₂ herr₁
      _ = ε := add_halves ε

private lemma isFastSteerable_smul_of_abs_le_one {d n m : ℕ} {𝒜 : (Fin (d + 1) → Fin n) → ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {c : ℝ} (hc : |c| ≤ 1) {v : Fin n → ℝ}
    (hv : IsFastSteerable 𝒜 B v) :
    IsFastSteerable 𝒜 B (c • v) := by
  intro M ε T_max hM hε hT_max
  obtain ⟨T, hT, u, φ, hu_cont, hu_end, hφ_cont, hφ_spec⟩ := hv hM hε hT_max
  let u' : ℝ × ℝ → Fin m → ℝ := fun p ↦ u (c * p.1, p.2)
  let φ' : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ := fun x s t ↦ φ x (c * s) t
  have hmaps : Set.MapsTo (fun p : (Fin n → ℝ) × ℝ ↦ (p.1, c * p.2))
      (Metric.closedBall 0 M ×ˢ Set.Icc (-1 : ℝ) 1)
      (Metric.closedBall 0 M ×ˢ Set.Icc (-1 : ℝ) 1) := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    refine ⟨hx, abs_le.mp ?_⟩
    rw [abs_mul]
    nlinarith [abs_nonneg c, abs_nonneg s, abs_le.mpr hs]
  refine ⟨T, hT, u', φ', hu_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd),
    fun s ↦ hu_end (c * s),
    hφ_cont.comp (continuousOn_fst.prodMk (continuousOn_const.mul continuousOn_snd)) hmaps,
    fun x hx s hs ↦ ?_⟩
  have hcs : c * s ∈ Set.Icc (-1 : ℝ) 1 := (@hmaps (x, s) ⟨hx, hs⟩).2
  obtain ⟨h0, htraj, herr⟩ := hφ_spec x hx (c * s) hcs
  exact ⟨h0, htraj, by simpa [φ', smul_smul, mul_comm c s] using herr⟩

/-- Fast-steerable directions are closed under arbitrary real scalar multiplication. -/
theorem IsFastSteerable.smul {d n m : ℕ} {𝒜 : (Fin (d + 1) → Fin n) → ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (c : ℝ) {v : Fin n → ℝ}
    (hv : IsFastSteerable 𝒜 B v) :
    IsFastSteerable 𝒜 B (c • v) := by
  have hpow : ∀ k : ℕ, IsFastSteerable 𝒜 B ((2 ^ k : ℝ) • v) := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      have h2 := ih.add ih
      rwa [← add_smul, show (2 : ℝ) ^ k + (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) by ring] at h2
  obtain ⟨k, hk⟩ := exists_nat_gt |c|
  have hle_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  have hc_div : |c / (2 : ℝ) ^ k| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ k), div_le_one (by positivity)]
    exact hk.le.trans hle_pow
  have hres := isFastSteerable_smul_of_abs_le_one hc_div (hpow k)
  rwa [smul_smul, div_mul_cancel₀ _ (by positivity)] at hres

/-- The $\mathbb{R}$-submodule of fast-steerable state directions for `(polyHomogDrift 𝒜, B)`. -/
@[expose] def fastSteerableSubmodule {d n m : ℕ} (𝒜 : (Fin (d + 1) → Fin n) → ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | IsFastSteerable 𝒜 B v}
  zero_mem' := isFastSteerable_zero 𝒜 B
  add_mem' := IsFastSteerable.add
  smul_mem' c _ hv := hv.smul c

/-- Definitional carrier identity for `PaperLib.Dynamics.fastSteerableSubmodule`. -/
theorem fastSteerableSubmodule_def {d n m : ℕ} (𝒜 : (Fin (d + 1) → Fin n) → ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (fastSteerableSubmodule 𝒜 B : Set (Fin n → ℝ)) = {v | IsFastSteerable 𝒜 B v} := by
  rfl

@[simp, grind =]
lemma mem_fastSteerableSubmodule_iff {d n m : ℕ} {𝒜 : (Fin (d + 1) → Fin n) → ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {v : Fin n → ℝ} :
    v ∈ fastSteerableSubmodule 𝒜 B ↔ IsFastSteerable 𝒜 B v :=
  Iff.rfl

/-- The input image $\mathrm{im}(B)$ lies inside `PaperLib.Dynamics.fastSteerableSubmodule`. -/
theorem range_mulVecLin_le_fastSteerableSubmodule {d n m : ℕ} (𝒜 : (Fin (d + 1) → Fin n) → ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    LinearMap.range B.mulVecLin ≤ fastSteerableSubmodule 𝒜 B := by
  rintro _ ⟨w, rfl⟩
  exact mulVec_mem_isFastSteerable 𝒜 B w

end FastSteerableFoundations

/-! ### 3. Odd-degree homogeneous drift closure and symmetric multilinear polarization -/

section OddDriftAndPolarization

private noncomputable def oddRoot (d : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 0 then -((-s) ^ ((1 : ℝ) / (d : ℝ))) else s ^ ((1 : ℝ) / (d : ℝ))

private lemma continuous_oddRoot {d : ℕ} (hd : Odd d) : Continuous (oddRoot d) := by
  have hd_pos : 0 < d := by rcases hd with ⟨q, rfl⟩; omega
  have hexp_pos : 0 < (1 : ℝ) / (d : ℝ) := by positivity
  unfold oddRoot
  refine Continuous.if_le
    ((continuous_neg.rpow_const fun _ ↦ Or.inr hexp_pos.le).neg)
    (continuous_id.rpow_const fun _ ↦ Or.inr hexp_pos.le)
    continuous_id continuous_const fun s hs ↦ ?_
  have hs' : s = 0 := hs
  rw [hs', neg_zero, Real.zero_rpow hexp_pos.ne', neg_zero]

private lemma oddRoot_mem_Icc {d : ℕ} (hd : Odd d) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    oddRoot d s ∈ Set.Icc (-1 : ℝ) 1 := by
  have hd_pos : 0 < d := by rcases hd with ⟨q, rfl⟩; omega
  have hexp_pos : 0 < (1 : ℝ) / (d : ℝ) := by positivity
  unfold oddRoot
  split_ifs with hle
  · have hns0 : 0 ≤ -s := by linarith [hle]
    have hns1 : -s ≤ 1 := by linarith [hs.1]
    have hr0 : 0 ≤ (-s) ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_nonneg hns0 _
    have hr1 : (-s) ^ ((1 : ℝ) / (d : ℝ)) ≤ 1 :=
      (Real.rpow_le_rpow hns0 hns1 hexp_pos.le).trans_eq (Real.one_rpow _)
    exact ⟨by linarith, by linarith⟩
  · have hs0 : 0 ≤ s := by linarith [not_le.mp hle]
    have hr0 : 0 ≤ s ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_nonneg hs0 _
    have hr1 : s ^ ((1 : ℝ) / (d : ℝ)) ≤ 1 :=
      (Real.rpow_le_rpow hs0 hs.2 hexp_pos.le).trans_eq (Real.one_rpow _)
    exact ⟨by linarith, hr1⟩

private lemma neg_oddRoot_mem_Icc {d : ℕ} (hd : Odd d) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    -oddRoot d s ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := oddRoot_mem_Icc hd hs
  exact ⟨by linarith, by linarith⟩

private lemma oddRoot_pow {d : ℕ} (hd : Odd d) (s : ℝ) : (oddRoot d s) ^ d = s := by
  have hd_pos : 0 < d := by rcases hd with ⟨q, rfl⟩; omega
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  unfold oddRoot
  split_ifs with hle
  · have hns0 : 0 ≤ -s := by linarith [hle]
    calc
      (-((-s) ^ ((1 : ℝ) / (d : ℝ)))) ^ d
        = (-1 : ℝ) ^ d * ((-s) ^ ((1 : ℝ) / (d : ℝ))) ^ d := by
            rw [show -((-s) ^ ((1 : ℝ) / (d : ℝ))) =
              (-1 : ℝ) * ((-s) ^ ((1 : ℝ) / (d : ℝ))) by ring, mul_pow]
      _ = -1 * (-s) ^ (((1 : ℝ) / (d : ℝ)) * (d : ℝ)) := by
            rw [hd.neg_one_pow, ← Real.rpow_natCast, ← Real.rpow_mul hns0]
      _ = s := by rw [one_div_mul_cancel hd_ne, Real.rpow_one]; ring
  · have hs0 : 0 ≤ s := by linarith [not_le.mp hle]
    calc
      (s ^ ((1 : ℝ) / (d : ℝ))) ^ d
        = s ^ (((1 : ℝ) / (d : ℝ)) * (d : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hs0]
      _ = s := by rw [one_div_mul_cancel hd_ne, Real.rpow_one]

/-- **Odd-degree homogeneous drift generation**: when $d$ is odd and $v$ is fast-steerable for
`(polyHomogDrift 𝒜, B)`, the homogeneous drift evaluation `polyHomogDrift 𝒜 v` is also
fast-steerable. -/
theorem IsFastSteerable.polyHomogDrift_of_odd {d n m : ℕ} (hd : Odd d)
    {𝒜 : (Fin (d + 1) → Fin n) → ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {v : Fin n → ℝ}
    (hv : IsFastSteerable 𝒜 B v) :
    IsFastSteerable 𝒜 B (polyHomogDrift 𝒜 v) := by
  intro M ε T_max hM hε hT_max
  have hd1 : 1 ≤ d := by rcases hd with ⟨q, rfl⟩; omega
  let C₀ : ℝ := ‖v‖ + M + 2
  have _hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  obtain ⟨K₁, hK₁⟩ := (contDiff_polyHomogDrift (m := 1) 𝒜).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall 0 C₀) (isCompact_closedBall 0 C₀)
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : Fin n → ℝ) C₀).exists_bound_of_continuousOn
    (contDiff_polyHomogDrift (m := 1) 𝒜).continuous.continuousOn
  let L₁ : ℝ := max L₀ 0
  have _hL₁_nonneg : 0 ≤ L₁ := le_max_right L₀ 0
  have hP_C0_bound : ∀ w ∈ Metric.closedBall (0 : Fin n → ℝ) C₀, ‖polyHomogDrift 𝒜 w‖ ≤ L₁ :=
    fun w hw ↦ (hL₀ w hw).trans (le_max_left L₀ 0)
  let R : ℝ := max (max 1 (L₁ + 1)) (max (3 / T_max) (3 * ((K₁ : ℝ) * (M + 1 + L₁) + 1) / ε))
  have hR_ge_one : 1 ≤ R := (le_max_left 1 (L₁ + 1)).trans (le_max_left _ _)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
  have hR_L1 : L₁ + 1 ≤ R := (le_max_right 1 (L₁ + 1)).trans (le_max_left _ _)
  have hR_pow_ge : R ≤ R ^ d := le_self_pow₀ hR_ge_one (by omega)
  have hRd_pos : 0 < R ^ d := pow_pos hR_pos d
  let θ : ℝ := (R ^ d)⁻¹
  have hθ_pos : 0 < θ := inv_pos.mpr hRd_pos
  have hθ_le : θ ≤ T_max / 3 := by
    have h3T : 3 / T_max ≤ R ^ d :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hR_pow_ge
    have hinv := inv_anti₀ (by positivity : 0 < 3 / T_max) h3T
    rwa [inv_div] at hinv
  have herr_R : ((K₁ : ℝ) * (M + 1 + L₁)) / R ≤ ε / 3 := by
    have hbig : 3 * ((K₁ : ℝ) * (M + 1 + L₁) + 1) / ε ≤ R :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hmul : 3 * ((K₁ : ℝ) * (M + 1 + L₁) + 1) ≤ R * ε := (div_le_iff₀ hε).mp hbig
    rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  let δ₁ : ℝ := min 1 (ε / 3)
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  obtain ⟨T₁, hT₁, u₁_raw, φ₁_raw, hu₁_raw_c, hu₁_raw_e, hφ₁_raw_c, hφ₁_raw_s⟩ :=
    (hv.smul R) hM hδ₁_pos (by positivity : 0 < T_max / 3)
  let u₁ : ℝ × ℝ → Fin m → ℝ := fun p ↦ u₁_raw (oddRoot d p.1, p.2)
  let φ₁ : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ := fun x s t ↦ φ₁_raw x (oddRoot d s) t
  have hu₁_cont : Continuous u₁ :=
    hu₁_raw_c.comp (((continuous_oddRoot hd).comp continuous_fst).prodMk continuous_snd)
  let R_cut : ℝ := C₀ * R
  have hR_cut_nonneg : 0 ≤ R_cut := by positivity
  have hP_scale_bound : ∀ z ∈ Metric.closedBall (0 : Fin n → ℝ) R_cut,
      ‖polyHomogDrift 𝒜 z‖ ≤ R ^ d * L₁ := by
    intro z hz
    have hz_inv : R⁻¹ • z ∈ Metric.closedBall (0 : Fin n → ℝ) C₀ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      have hz' : ‖z‖ ≤ C₀ * R := by simpa [Metric.mem_closedBall, R_cut] using hz
      exact (inv_mul_le_iff₀ hR_pos).mpr (by linarith)
    have hz_eq : z = R • (R⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    rw [hz_eq, polyHomogDrift_smul, norm_smul, Real.norm_of_nonneg hRd_pos.le]
    exact mul_le_mul_of_nonneg_left (hP_C0_bound _ hz_inv) hRd_pos.le
  have hP_scale_lip : ∀ z₁ ∈ Metric.closedBall (0 : Fin n → ℝ) R_cut,
      ∀ z₂ ∈ Metric.closedBall (0 : Fin n → ℝ) R_cut,
      dist (polyHomogDrift 𝒜 z₁) (polyHomogDrift 𝒜 z₂) ≤
        ((K₁ : ℝ) * R ^ (d - 1)) * dist z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂
    have hmem_inv : ∀ z ∈ Metric.closedBall (0 : Fin n → ℝ) R_cut,
        R⁻¹ • z ∈ Metric.closedBall (0 : Fin n → ℝ) C₀ := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      have hz' : ‖z‖ ≤ C₀ * R := by simpa [Metric.mem_closedBall, R_cut] using hz
      exact (inv_mul_le_iff₀ hR_pos).mpr (by linarith)
    have hz₁_eq : z₁ = R • (R⁻¹ • z₁) := by rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    have hz₂_eq : z₂ = R • (R⁻¹ • z₂) := by rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    have hpow_split : R ^ d * R⁻¹ = R ^ (d - 1) := by
      have hd_eq : d = d - 1 + 1 := by omega
      nth_rw 1 [hd_eq]
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hR_pos.ne', mul_one]
    calc
      dist (polyHomogDrift 𝒜 z₁) (polyHomogDrift 𝒜 z₂)
        = ‖R ^ d • polyHomogDrift 𝒜 (R⁻¹ • z₁) - R ^ d • polyHomogDrift 𝒜 (R⁻¹ • z₂)‖ := by
            rw [dist_eq_norm, ← polyHomogDrift_smul, ← polyHomogDrift_smul, ← hz₁_eq, ← hz₂_eq]
      _ = R ^ d * dist (polyHomogDrift 𝒜 (R⁻¹ • z₁)) (polyHomogDrift 𝒜 (R⁻¹ • z₂)) := by
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg hRd_pos.le, dist_eq_norm]
      _ ≤ R ^ d * ((K₁ : ℝ) * dist (R⁻¹ • z₁) (R⁻¹ • z₂)) :=
            mul_le_mul_of_nonneg_left (hK₁.dist_le_mul _ (hmem_inv z₁ hz₁) _ (hmem_inv z₂ hz₂))
              hRd_pos.le
      _ = ((K₁ : ℝ) * R ^ (d - 1)) * dist z₁ z₂ := by
            rw [dist_eq_norm, ← smul_sub, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), ← dist_eq_norm]
            calc
              R ^ d * ((K₁ : ℝ) * (R⁻¹ * dist z₁ z₂))
                = (K₁ : ℝ) * (R ^ d * R⁻¹) * dist z₁ z₂ := by ring
              _ = ((K₁ : ℝ) * R ^ (d - 1)) * dist z₁ z₂ := by rw [hpow_split]
  let K₂ : ℝ≥0 := ⟨(K₁ : ℝ) * R ^ (d - 1), by positivity⟩
  let PR2 : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ polyHomogDrift 𝒜 (clampVec R_cut y)
  have hPR2_lip : LipschitzWith K₂ PR2 := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    exact (hP_scale_lip _ (clampVec_mem_closedBall hR_cut_nonneg y₁) _
      (clampVec_mem_closedBall hR_cut_nonneg y₂)).trans
      (mul_le_mul_of_nonneg_left
        ((lipschitzWith_clampVec R_cut).dist_le_mul y₁ y₂ |>.trans (by simp))
        (NNReal.coe_nonneg K₂))
  have hPR2_bound : ∀ y : Fin n → ℝ, ‖PR2 y‖ ≤ R ^ d * L₁ :=
    fun y ↦ hP_scale_bound _ (clampVec_mem_closedBall hR_cut_nonneg y)
  let h_zero : ℝ → Fin n → ℝ := fun _ ↦ 0
  have hh_zero_cont : Continuous h_zero := continuous_const
  let φ₂ : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun y s t ↦ forcedGlobalSol hθ_pos.le hPR2_lip hh_zero_cont y s t
  obtain ⟨T₃, hT₃, u₃_raw, φ₃_raw, hu₃_raw_c, hu₃_raw_e, hφ₃_raw_c, hφ₃_raw_s⟩ :=
    (hv.smul R) hR_cut_nonneg (by positivity : 0 < ε / 3) (by positivity : 0 < T_max / 3)
  let u₃ : ℝ × ℝ → Fin m → ℝ := fun p ↦ u₃_raw (-oddRoot d p.1, p.2)
  let φ₃ : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ := fun y s t ↦ φ₃_raw y (-oddRoot d s) t
  have hu₃_cont : Continuous u₃ :=
    hu₃_raw_c.comp ((((continuous_oddRoot hd).comp continuous_fst).neg).prodMk continuous_snd)
  let u₁₂ : ℝ × ℝ → Fin m → ℝ :=
    fun p ↦ concatControlAffine T₁ (fun t ↦ u₁ (p.1, t)) (fun _ ↦ 0) p.2
  have hu₁₂_cont : Continuous u₁₂ :=
    continuous_concatControlAffine_param T₁ hu₁_cont continuous_const
      fun s ↦ (hu₁_raw_e (oddRoot d s)).2
  let u : ℝ × ℝ → Fin m → ℝ :=
    fun p ↦ concatControlAffine (T₁ + θ) (fun t ↦ u₁₂ (p.1, t)) (fun t ↦ u₃ (p.1, t)) p.2
  have hu₁₂_end : ∀ s : ℝ, u₁₂ (s, T₁ + θ) = 0 := by
    intro s
    have hgt : T₁ < T₁ + θ := by linarith [hθ_pos]
    simp [u₁₂, hgt]
  have hu_cont : Continuous u :=
    continuous_concatControlAffine_param (T₁ + θ) hu₁₂_cont hu₃_cont fun s ↦
      (hu₁₂_end s).trans (hu₃_raw_e (-oddRoot d s)).1.symm
  let φ₁₂ : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun x s t ↦ concatControlAffine T₁ (φ₁ x s) (φ₂ (φ₁ x s T₁) s) t
  let φ : (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun x s t ↦ concatControlAffine (T₁ + θ) (φ₁₂ x s) (φ₃ (φ₁₂ x s (T₁ + θ)) s) t
  have hy₁_bound : ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) M, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      ‖φ₁ x s T₁ - (x + oddRoot d s • (R • v))‖ ≤ δ₁ ∧ ‖φ₁ x s T₁‖ ≤ (C₀ - 1) * R := by
    intro x hx s hs
    have hroot_mem := oddRoot_mem_Icc hd hs
    have herr1 := (hφ₁_raw_s x hx (oddRoot d s) hroot_mem).2.2
    refine ⟨herr1, ?_⟩
    have hx_norm : ‖x‖ ≤ M := by simpa [Metric.mem_closedBall] using hx
    have hr_abs : |oddRoot d s| ≤ 1 := abs_le.mpr hroot_mem
    have hδ₁_le1 : δ₁ ≤ 1 := min_le_left 1 (ε / 3)
    have hbase : ‖x + oddRoot d s • (R • v)‖ ≤ M + R * ‖v‖ := by
      calc
        ‖x + oddRoot d s • (R • v)‖ ≤ ‖x‖ + ‖oddRoot d s • (R • v)‖ := norm_add_le _ _
        _ = ‖x‖ + |oddRoot d s| * (R * ‖v‖) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hR_pos.le]
        _ ≤ M + 1 * (R * ‖v‖) := by gcongr
        _ = M + R * ‖v‖ := by ring
    calc
      ‖φ₁ x s T₁‖ = ‖(x + oddRoot d s • (R • v)) +
          (φ₁ x s T₁ - (x + oddRoot d s • (R • v)))‖ := by abel_nf
      _ ≤ ‖x + oddRoot d s • (R • v)‖ +
          ‖φ₁ x s T₁ - (x + oddRoot d s • (R • v))‖ := norm_add_le _ _
      _ ≤ (M + R * ‖v‖) + 1 := add_le_add hbase (herr1.trans hδ₁_le1)
      _ ≤ (C₀ - 1) * R := by dsimp [C₀]; nlinarith [hR_ge_one, hM]
  have hy₂_stay : ∀ y₁ : Fin n → ℝ, ‖y₁‖ ≤ (C₀ - 1) * R → ∀ s : ℝ, ∀ t ∈ Set.Icc 0 θ,
      ‖φ₂ y₁ s t - y₁‖ ≤ L₁ ∧ φ₂ y₁ s t ∈ Metric.closedBall (0 : Fin n → ℝ) R_cut := by
    intro y₁ hy₁ s t ht
    have hdev := forcedGlobalSol_dev_bound hθ_pos.le hPR2_lip (by positivity : 0 ≤ R ^ d * L₁)
      hPR2_bound hh_zero_cont y₁ s ht
    simp only [h_zero, smul_zero, intervalIntegral.integral_zero, add_zero] at hdev
    have hθRd : θ * (R ^ d * L₁) = L₁ := by
      dsimp [θ]; rw [← mul_assoc, inv_mul_cancel₀ hRd_pos.ne', one_mul]
    rw [hθRd] at hdev
    refine ⟨hdev, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖φ₂ y₁ s t‖ ≤ ‖y₁‖ + ‖φ₂ y₁ s t - y₁‖ := by
      calc
        ‖φ₂ y₁ s t‖ = ‖y₁ + (φ₂ y₁ s t - y₁)‖ := by abel_nf
        _ ≤ ‖y₁‖ + ‖φ₂ y₁ s t - y₁‖ := norm_add_le _ _
    dsimp [R_cut]; linarith [hR_L1]
  refine ⟨T₁ + θ + T₃, ⟨by linarith [hT₁.1, hθ_pos, hT₃.1],
    by linarith [hT₁.2, hθ_le, hT₃.2]⟩, u, φ, hu_cont, ?_, ?_, ?_⟩
  · intro s
    have hgt1 : T₁ + θ < T₁ + θ + T₃ := by linarith [hT₃.1]
    have h0_le : (0 : ℝ) ≤ T₁ + θ := by linarith [hT₁.1, hθ_pos]
    have h0_le1 : (0 : ℝ) ≤ T₁ := hT₁.1.le
    simp [u, u₁₂, u₁, u₃, h0_le, h0_le1, hgt1,
      (hu₁_raw_e (oddRoot d s)).1, (hu₃_raw_e (-oddRoot d s)).2]
  · have hgt1 : T₁ + θ < T₁ + θ + T₃ := by linarith [hT₃.1]
    have hgt2 : T₁ < T₁ + θ := by linarith [hθ_pos]
    have heq_end : (fun p : (Fin n → ℝ) × ℝ ↦ φ p.1 p.2 (T₁ + θ + T₃)) =
        fun p : (Fin n → ℝ) × ℝ ↦ φ₃_raw (φ₂ (φ₁ p.1 p.2 T₁) p.2 θ) (-oddRoot d p.2) T₃ := by
      ext p i; simp [φ, φ₁₂, φ₃, hgt1, hgt2]
    rw [heq_end]
    have hmaps1 : Set.MapsTo (fun p : (Fin n → ℝ) × ℝ ↦ (p.1, oddRoot d p.2))
        (Metric.closedBall 0 M ×ˢ Set.Icc (-1 : ℝ) 1)
        (Metric.closedBall 0 M ×ˢ Set.Icc (-1 : ℝ) 1) :=
      fun p hp ↦ ⟨hp.1, oddRoot_mem_Icc hd hp.2⟩
    have hc1 : ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ φ₁ p.1 p.2 T₁)
        (Metric.closedBall 0 M ×ˢ Set.Icc (-1 : ℝ) 1) :=
      hφ₁_raw_c.comp
        (continuousOn_fst.prodMk (((continuous_oddRoot hd).comp continuous_snd).continuousOn))
        hmaps1
    have hc2 : ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ φ₂ (φ₁ p.1 p.2 T₁) p.2 θ)
        (Metric.closedBall 0 M ×ˢ Set.Icc (-1 : ℝ) 1) :=
      ((continuous_forcedGlobalSol_end hθ_pos.le hPR2_lip hh_zero_cont).comp_continuousOn
        (hc1.prodMk continuousOn_snd))
    have hmaps3 : Set.MapsTo
        (fun p : (Fin n → ℝ) × ℝ ↦ (φ₂ (φ₁ p.1 p.2 T₁) p.2 θ, -oddRoot d p.2))
        (Metric.closedBall 0 M ×ˢ Set.Icc (-1 : ℝ) 1)
        (Metric.closedBall 0 R_cut ×ˢ Set.Icc (-1 : ℝ) 1) := by
      rintro ⟨x, s⟩ ⟨hx, hs⟩
      exact ⟨(hy₂_stay (φ₁ x s T₁) (hy₁_bound x hx s hs).2 s θ ⟨hθ_pos.le, le_rfl⟩).2,
        neg_oddRoot_mem_Icc hd hs⟩
    exact hφ₃_raw_c.comp
      (hc2.prodMk ((((continuous_oddRoot hd).comp continuous_snd).neg).continuousOn)) hmaps3
  · intro x hx s hs
    have hroot_mem := oddRoot_mem_Icc hd hs
    have hnroot_mem := neg_oddRoot_mem_Icc hd hs
    obtain ⟨hφ₁_0, htraj₁, herr₁⟩ := hφ₁_raw_s x hx (oddRoot d s) hroot_mem
    let y₁ := φ₁ x s T₁
    have hy₁_norm : ‖y₁‖ ≤ (C₀ - 1) * R := (hy₁_bound x hx s hs).2
    have htraj₂ : IsControlAffineTrajectoryOn (polyHomogDrift 𝒜) B (φ₂ y₁ s) (fun _ ↦ 0) 0 θ := by
      refine ⟨continuousOn_const, fun t ht ↦ ?_⟩
      have hd_sol := hasDerivWithinAt_forcedGlobalSol hθ_pos.le hPR2_lip hh_zero_cont y₁ s ht
      have hPR2_eq : PR2 (φ₂ y₁ s t) = polyHomogDrift 𝒜 (φ₂ y₁ s t) := by
        dsimp [PR2]; rw [clampVec_eq_self (hy₂_stay y₁ hy₁_norm s t ht).2]
      change HasDerivWithinAt (φ₂ y₁ s) (PR2 (φ₂ y₁ s t) + s • h_zero t) (Set.Icc 0 θ) t at hd_sol
      rw [hPR2_eq] at hd_sol
      simpa [h_zero] using hd_sol
    have hφ₂_0 : φ₂ y₁ s 0 = y₁ := forcedGlobalSol_zero hθ_pos.le hPR2_lip hh_zero_cont y₁ s
    have htraj₁₂ : IsControlAffineTrajectoryOn (polyHomogDrift 𝒜) B (φ₁₂ x s)
        (fun t ↦ u₁₂ (s, t)) 0 (T₁ + θ) :=
      isControlAffineTrajectoryOn_concatControlAffine hT₁.1 hθ_pos htraj₁ htraj₂ hφ₂_0.symm
        (hu₁_raw_e (oddRoot d s)).2 rfl
    have hgt2 : T₁ < T₁ + θ := by linarith [hθ_pos]
    have hy₂_eq : φ₁₂ x s (T₁ + θ) = φ₂ y₁ s θ := by simp [φ₁₂, y₁, hgt2]
    let y₂ := φ₂ y₁ s θ
    have hy₂_mem : y₂ ∈ Metric.closedBall (0 : Fin n → ℝ) R_cut :=
      (hy₂_stay y₁ hy₁_norm s θ ⟨hθ_pos.le, le_rfl⟩).2
    obtain ⟨hφ₃_0, htraj₃, herr₃⟩ := hφ₃_raw_s y₂ hy₂_mem (-oddRoot d s) hnroot_mem
    have htraj₃' : IsControlAffineTrajectoryOn (polyHomogDrift 𝒜) B
        (φ₃ (φ₁₂ x s (T₁ + θ)) s) (fun t ↦ u₃ (s, t)) 0 T₃ := by
      dsimp [φ₃, u₃]
      rwa [hy₂_eq]
    have hφ₃_0' : φ₁₂ x s (T₁ + θ) = φ₃ (φ₁₂ x s (T₁ + θ)) s 0 := by
      dsimp [φ₃]
      rw [hy₂_eq]
      exact hφ₃_0.symm
    have htraj₁₂₃ : IsControlAffineTrajectoryOn (polyHomogDrift 𝒜) B (φ x s)
        (fun t ↦ u (s, t)) 0 (T₁ + θ + T₃) :=
      isControlAffineTrajectoryOn_concatControlAffine (by linarith [hT₁.1, hθ_pos]) hT₃.1
        htraj₁₂ htraj₃' hφ₃_0' (hu₁₂_end s) (hu₃_raw_e (-oddRoot d s)).1
    have h0_le : (0 : ℝ) ≤ T₁ + θ := by linarith [hT₁.1, hθ_pos]
    have h0_le1 : (0 : ℝ) ≤ T₁ := hT₁.1.le
    have hφ_0 : φ x s 0 = x := by simp [φ, φ₁₂, φ₁, h0_le, h0_le1, hφ₁_0]
    refine ⟨hφ_0, htraj₁₂₃, ?_⟩
    have hy₂_int : y₂ - y₁ = ∫ τ in (0 : ℝ)..θ, polyHomogDrift 𝒜 (φ₂ y₁ s τ) := by
      change forcedGlobalSol hθ_pos.le hPR2_lip hh_zero_cont y₁ s θ - y₁ =
        ∫ τ in (0 : ℝ)..θ, polyHomogDrift 𝒜 (φ₂ y₁ s τ)
      dsimp only [forcedGlobalSol]
      let wFix := ContractingWith.fixedPoint _
        (contractingWith_wOp hθ_pos.le hPR2_lip hh_zero_cont y₁ s)
      rw [add_sub_cancel_left]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ_mem : τ ∈ Set.Icc 0 θ :=
        Set.uIcc_subset_Icc ⟨le_rfl, hθ_pos.le⟩ ⟨hθ_pos.le, le_rfl⟩ hτ
      have hwc : wCurve hθ_pos.le ((K₂ : ℝ) + 1) y₁ wFix τ = φ₂ y₁ s τ :=
        (forcedGlobalSol_eq_wCurve_on_Icc hθ_pos.le hPR2_lip hh_zero_cont y₁ s hτ_mem).symm
      rw [hwc]
      have hPR2_eq : PR2 (φ₂ y₁ s τ) = polyHomogDrift 𝒜 (φ₂ y₁ s τ) := by
        dsimp [PR2]; rw [clampVec_eq_self (hy₂_stay y₁ hy₁_norm s τ hτ_mem).2]
      simp [h_zero, hPR2_eq]
    have hcont_Pφ₂ : ContinuousOn (fun τ : ℝ ↦ polyHomogDrift 𝒜 (φ₂ y₁ s τ)) (Set.Icc 0 θ) :=
      (contDiff_polyHomogDrift (m := 1) 𝒜).continuous.comp_continuousOn htraj₂.continuousOn_state
    have hint_diff : (y₂ - y₁) - θ • polyHomogDrift 𝒜 y₁ =
        ∫ τ in (0 : ℝ)..θ, (polyHomogDrift 𝒜 (φ₂ y₁ s τ) - polyHomogDrift 𝒜 y₁) := by
      have hc_int : θ • polyHomogDrift 𝒜 y₁ = ∫ _ in (0 : ℝ)..θ, polyHomogDrift 𝒜 y₁ := by
        simp [intervalIntegral.integral_const]
      rw [hy₂_int, hc_int,
        ← intervalIntegral.integral_sub (hcont_Pφ₂.intervalIntegrable_of_Icc hθ_pos.le)
          intervalIntegrable_const]
    have herr₂_var : ‖(y₂ - y₁) - θ • polyHomogDrift 𝒜 y₁‖ ≤ (K₁ : ℝ) * L₁ / R := by
      rw [hint_diff]
      have hpt : ∀ τ ∈ Set.uIoc 0 θ,
          ‖polyHomogDrift 𝒜 (φ₂ y₁ s τ) - polyHomogDrift 𝒜 y₁‖ ≤
            ((K₁ : ℝ) * R ^ (d - 1)) * L₁ := by
        intro τ hτ
        have hτ_mem : τ ∈ Set.Icc 0 θ :=
          Set.uIoc_subset_uIcc hτ |> Set.uIcc_subset_Icc ⟨le_rfl, hθ_pos.le⟩ ⟨hθ_pos.le, le_rfl⟩
        have hy₁_mem : y₁ ∈ Metric.closedBall (0 : Fin n → ℝ) R_cut := by
          rw [Metric.mem_closedBall, dist_zero_right]; dsimp [R_cut]; linarith [hy₁_norm, hR_pos]
        obtain ⟨hdev_τ, hφ₂_mem⟩ := hy₂_stay y₁ hy₁_norm s τ hτ_mem
        rw [← dist_eq_norm]
        exact (hP_scale_lip _ hφ₂_mem _ hy₁_mem).trans
          (mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm]) (by positivity))
      have hpow_θ : θ * R ^ (d - 1) = R⁻¹ := by
        dsimp [θ]
        have hd_eq : d = d - 1 + 1 := by omega
        nth_rw 1 [hd_eq]
        rw [pow_succ, mul_inv, mul_comm (R ^ (d - 1))⁻¹, mul_assoc,
          inv_mul_cancel₀ (pow_pos hR_pos (d - 1)).ne', mul_one]
      calc
        ‖∫ τ in (0 : ℝ)..θ, (polyHomogDrift 𝒜 (φ₂ y₁ s τ) - polyHomogDrift 𝒜 y₁)‖
          ≤ (((K₁ : ℝ) * R ^ (d - 1)) * L₁) * |θ - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ = (K₁ : ℝ) * (θ * R ^ (d - 1)) * L₁ := by rw [sub_zero, abs_of_nonneg hθ_pos.le]; ring
        _ = (K₁ : ℝ) * L₁ / R := by rw [hpow_θ]; ring
    have herr₂_main : ‖θ • polyHomogDrift 𝒜 y₁ - s • polyHomogDrift 𝒜 v‖ ≤
        (K₁ : ℝ) * (M + 1) / R := by
      have hθ_smul : θ • polyHomogDrift 𝒜 y₁ = polyHomogDrift 𝒜 (R⁻¹ • y₁) := by
        dsimp [θ]; rw [← inv_pow, ← polyHomogDrift_smul]
      have hs_smul : s • polyHomogDrift 𝒜 v = polyHomogDrift 𝒜 (oddRoot d s • v) := by
        rw [polyHomogDrift_smul, oddRoot_pow hd s]
      have hy₁_inv_mem : R⁻¹ • y₁ ∈ Metric.closedBall (0 : Fin n → ℝ) C₀ := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        exact (inv_mul_le_iff₀ hR_pos).mpr (by linarith [hy₁_norm, hR_pos])
      have hrv_mem : oddRoot d s • v ∈ Metric.closedBall (0 : Fin n → ℝ) C₀ := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
        have hr_abs : |oddRoot d s| ≤ 1 := abs_le.mpr hroot_mem
        have h1 : |oddRoot d s| * ‖v‖ ≤ 1 * ‖v‖ := by gcongr
        dsimp [C₀]; linarith [hM]
      have hdiff_y₁ : ‖y₁ - oddRoot d s • (R • v)‖ ≤ M + 1 := by
        have hx_norm : ‖x‖ ≤ M := by simpa [Metric.mem_closedBall] using hx
        have hδ₁_le1 : δ₁ ≤ 1 := min_le_left 1 (ε / 3)
        calc
          ‖y₁ - oddRoot d s • (R • v)‖
            = ‖(y₁ - (x + oddRoot d s • (R • v))) + x‖ := by abel_nf
          _ ≤ ‖y₁ - (x + oddRoot d s • (R • v))‖ + ‖x‖ := norm_add_le _ _
          _ ≤ 1 + M := add_le_add (herr₁.trans hδ₁_le1) hx_norm
          _ = M + 1 := add_comm 1 M
      rw [hθ_smul, hs_smul, ← dist_eq_norm]
      calc
        dist (polyHomogDrift 𝒜 (R⁻¹ • y₁)) (polyHomogDrift 𝒜 (oddRoot d s • v))
          ≤ (K₁ : ℝ) * dist (R⁻¹ • y₁) (oddRoot d s • v) :=
              hK₁.dist_le_mul _ hy₁_inv_mem _ hrv_mem
        _ = (K₁ : ℝ) * (R⁻¹ * ‖y₁ - oddRoot d s • (R • v)‖) := by
              rw [dist_eq_norm]
              have hfactor : R⁻¹ • y₁ - oddRoot d s • v =
                  R⁻¹ • (y₁ - oddRoot d s • (R • v)) := by
                ext i
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                field_simp [hR_pos.ne']
              rw [hfactor, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
        _ ≤ (K₁ : ℝ) * (R⁻¹ * (M + 1)) := by gcongr
        _ = (K₁ : ℝ) * (M + 1) / R := by ring
    have herr₂_tot : ‖(y₂ - y₁) - s • polyHomogDrift 𝒜 v‖ ≤ ε / 3 := by
      calc
        ‖(y₂ - y₁) - s • polyHomogDrift 𝒜 v‖
          = ‖((y₂ - y₁) - θ • polyHomogDrift 𝒜 y₁) +
              (θ • polyHomogDrift 𝒜 y₁ - s • polyHomogDrift 𝒜 v)‖ := by abel_nf
        _ ≤ ‖(y₂ - y₁) - θ • polyHomogDrift 𝒜 y₁‖ +
              ‖θ • polyHomogDrift 𝒜 y₁ - s • polyHomogDrift 𝒜 v‖ := norm_add_le _ _
        _ ≤ (K₁ : ℝ) * L₁ / R + (K₁ : ℝ) * (M + 1) / R := add_le_add herr₂_var herr₂_main
        _ = ((K₁ : ℝ) * (M + 1 + L₁)) / R := by ring
        _ ≤ ε / 3 := herr_R
    have hgt1 : T₁ + θ < T₁ + θ + T₃ := by linarith [hT₃.1]
    have hend : φ x s (T₁ + θ + T₃) = φ₃_raw y₂ (-oddRoot d s) T₃ := by
      simp only [φ, concatControlAffine_of_gt hgt1, hy₂_eq]
      dsimp [φ₃, y₂]
      rw [add_sub_cancel_left]
    rw [hend]
    have hδ₁_le : δ₁ ≤ ε / 3 := min_le_right 1 (ε / 3)
    have hsplit_end : φ₃_raw y₂ (-oddRoot d s) T₃ - (x + s • polyHomogDrift 𝒜 v) =
        (φ₃_raw y₂ (-oddRoot d s) T₃ - (y₂ + (-oddRoot d s) • (R • v))) +
        ((y₂ - y₁) - s • polyHomogDrift 𝒜 v) +
        (y₁ - (x + oddRoot d s • (R • v))) := by
      rw [neg_smul]; abel
    rw [hsplit_end]
    calc
      ‖(φ₃_raw y₂ (-oddRoot d s) T₃ - (y₂ + (-oddRoot d s) • (R • v))) +
          ((y₂ - y₁) - s • polyHomogDrift 𝒜 v) +
          (y₁ - (x + oddRoot d s • (R • v)))‖
        ≤ ‖(φ₃_raw y₂ (-oddRoot d s) T₃ - (y₂ + (-oddRoot d s) • (R • v))) +
            ((y₂ - y₁) - s • polyHomogDrift 𝒜 v)‖ +
            ‖y₁ - (x + oddRoot d s • (R • v))‖ := norm_add_le _ _
      _ ≤ ‖φ₃_raw y₂ (-oddRoot d s) T₃ - (y₂ + (-oddRoot d s) • (R • v))‖ +
            ‖(y₂ - y₁) - s • polyHomogDrift 𝒜 v‖ +
            ‖y₁ - (x + oddRoot d s • (R • v))‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add herr₃ herr₂_tot) (herr₁.trans hδ₁_le)
      _ = ε := by ring

private lemma contDiff_iterConstLieBracket_polyHomogDrift {d k n : ℕ}
    (𝒜 : (Fin (d + 1) → Fin n) → ℝ) (v : Fin k → Fin n → ℝ) :
    ContDiff ℝ ∞ (iterConstLieBracket v (polyHomogDrift 𝒜)) := by
  induction k with
  | zero => exact contDiff_polyHomogDrift 𝒜
  | succ k ih =>
    have heq : iterConstLieBracket v (polyHomogDrift 𝒜) =
        fun x ↦ (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (v 0))
          (fderiv ℝ (iterConstLieBracket (Fin.tail v) (polyHomogDrift 𝒜)) x) := by
      ext x i; rw [iterConstLieBracket_succ_apply]; rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (v 0)).contDiff.comp
      ((ih (Fin.tail v)).fderiv_right (by simp))

private lemma fderiv_mem_submodule_of_mapsTo {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {x w : Fin n → ℝ} (hg : DifferentiableAt ℝ g x)
    (hW : ∀ y ∈ W, g y ∈ W) (hx : x ∈ W) (hw : w ∈ W) :
    fderiv ℝ g x w ∈ W := by
  have hd_line : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hd_comp : HasDerivAt (fun t : ℝ ↦ g (x + t • w)) (fderiv ℝ g x w) 0 := by
    have hx0 : x + (0 : ℝ) • w = x := by simp
    have hf : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • w) := by
      rw [hx0]; exact hg.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hd_line
  have htend := hasDerivAt_iff_tendsto_slope_zero.mp hd_comp
  refine W.isClosed_of_finiteDimensional.mem_of_tendsto htend
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [zero_smul, add_zero, zero_add]
  exact W.smul_mem t⁻¹ (W.sub_mem (hW _ (W.add_mem hx (W.smul_mem t hw))) (hW x hx))

/-- **Symmetric multilinear polarization**: if `𝒜` is input-symmetric and a submodule
`W : Submodule ℝ (Fin n → ℝ)` is closed under `polyHomogDrift 𝒜`, then `W` is closed under full
multilinear evaluation `polyMultilinearEval 𝒜`. -/
theorem polyMultilinearEval_mem_of_polyHomogDrift_mem {d n : ℕ}
    {𝒜 : (Fin (d + 1) → Fin n) → ℝ} (h𝒜 : IsInputSymmetricTensor 𝒜)
    {W : Submodule ℝ (Fin n → ℝ)} (hP : ∀ x ∈ W, polyHomogDrift 𝒜 x ∈ W)
    {v : Fin d → Fin n → ℝ} (hv : ∀ p, v p ∈ W) :
    polyMultilinearEval 𝒜 v ∈ W := by
  have hbr : ∀ (k : ℕ) (u : Fin k → Fin n → ℝ), (∀ p, u p ∈ W) →
      ∀ x ∈ W, iterConstLieBracket u (polyHomogDrift 𝒜) x ∈ W := by
    intro k
    induction k with
    | zero => intro u _ x hx; simpa using hP x hx
    | succ k ih =>
      intro u hu x hx
      rw [iterConstLieBracket_succ_apply]
      have hcd := contDiff_iterConstLieBracket_polyHomogDrift 𝒜 (Fin.tail u)
      exact fderiv_mem_submodule_of_mapsTo (hcd.differentiable (by simp) x)
        (ih (Fin.tail u) (fun p ↦ hu p.succ)) hx (hu 0)
  have hmem := hbr d v hv 0 W.zero_mem
  rw [iterConstLieBracket_polyHomogDrift_eq_factorial_smul h𝒜 v 0] at hmem
  have hfac_ne : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hscaled := W.smul_mem (Nat.factorial d : ℝ)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hfac_ne, one_smul] at hscaled

/-- **Multilinear reachability inclusion for odd degree**: when $d$ is odd and `𝒜` is
input-symmetric, `PaperLib.Dynamics.polyReachableSubmodule 𝒜 B` is contained in
`PaperLib.Dynamics.fastSteerableSubmodule 𝒜 B`. -/
theorem polyReachableSubmodule_le_fastSteerableSubmodule_of_odd {d n m : ℕ} (hd : Odd d)
    {𝒜 : (Fin (d + 1) → Fin n) → ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (h𝒜 : IsInputSymmetricTensor 𝒜) :
    polyReachableSubmodule 𝒜 B ≤ fastSteerableSubmodule 𝒜 B :=
  polyReachableSubmodule_le_of_mulVec_of_eval (range_mulVecLin_le_fastSteerableSubmodule 𝒜 B)
    fun _ hv ↦ polyMultilinearEval_mem_of_polyHomogDrift_mem h𝒜
      (fun _ hx ↦ (mem_fastSteerableSubmodule_iff.mp hx).polyHomogDrift_of_odd hd) hv

end OddDriftAndPolarization

end PaperLib.Dynamics
