module

public import PaperLib.Analysis.NestAlgebra.SubspaceLattice
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic
public import TauCeti.MeasureTheory.Function.BoundedBorel.Basic
public import TauCeti.MeasureTheory.Function.BoundedBorel.Exponential

import PaperLib.Analysis.OperatorDilation.OperatorMeasure
import Mathlib.Algebra.Order.Star.Orthogonal
import Mathlib.Algebra.Star.Orthogonal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Projection Order, Self-Adjoint Real Spectral PVMs, and Finite-Additive Constructors

This module provides three foundational bridges in Hilbert-space spectral theory and operator
algebras:

1. **Loewner and range order for orthogonal projections** (`StarProjection`): bridges Mathlib's
   Loewner order `p ≤ q` on `H →L[𝕜] H`, algebraic projection order `StarProjection.ProjLe p q`,
   subspace inclusion `p.range ≤ q.range`, norm inequality `‖p x‖ ≤ ‖q x‖`, finite sums of
   pairwise orthogonal projections, and arbitrary projection infima `projInf` and `projSInf`.
2. **Real cutoff identity and uniqueness for bounded self-adjoint spectral measures**
   (`ContinuousLinearMap`): defines the bounded Borel cutoff `realIdCutoff R`, identifies
   `(T.realSpectralPVM hT).integral (realIdCutoff R) = T` when `‖T‖ ≤ R`, and proves via
   Weierstrass polynomial approximation and Riesz–Markov–Kakutani uniqueness that a Borel PVM `P`
   supported on `[-R, R]` is uniquely recovered as the real spectral PVM of
   `P.integral (realIdCutoff R)`.
3. **Weak-limit PVM constructor** (`OperatorDilation`): upgrades a finitely additive family of
   orthogonal projections satisfying sequential strong tail decay `P(⋃ i, f (n + i)) ξ → 0` to a
   `TauCeti.ProjValMeasure X H`.

## Main declarations

- **Projection order and infima (`StarProjection`)**: `le_iff_projLe`, `le_iff_mul_eq_left`,
  `le_iff_mul_eq_right`, `le_iff_range_le`, `le_iff_norm_apply_le`,
  `add_le_of_mul_eq_zero`, `sum_le_of_pairwise_mul_eq_zero`,
  `projInf`, `projSInf`, `isGLB_projInf`, `isGLB_projSInf`, `exists_nonCommuting_projInf_fin2`.
- **Real cutoff and spectral PVM uniqueness (`ContinuousLinearMap`)**: `realIdCutoff`,
  `realSpectralPVM_proj_compl_Icc_norm_eq_zero`, `integral_realSpectralPVM_realIdCutoff`,
  `isSelfAdjoint_integral_realIdCutoff`, `norm_integral_realIdCutoff_le`,
  `realSpectralPVM_integral_realIdCutoff_eq`, `integral_realIdCutoff_congr_of_proj_compl_eq_zero`.
- **Weak-limit PVM constructor (`OperatorDilation`)**: `projValMeasureOfFiniteAdditive`,
  `projValMeasureOfFiniteAdditive_proj`.

## References

* Shen Jun, Wu Junde, *Spectral representation of infimum of bounded quantum observables*,
  arXiv:0906.1028 (2009) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Polynomial ComplexOrder

/-! ### Loewner Order, Orthogonal Sums, and Infima of Hilbert-Space Projections -/

namespace StarProjection

section HilbertProjections

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma starProjection_eq_closedSubmodule_proj {p : H →L[𝕜] H} (hp : IsStarProjection p) :
    (ClosedSubmodule.ofStarProjection ⟨p, hp⟩).proj = p :=
  ClosedSubmodule.proj_ofStarProjection ⟨p, hp⟩

private lemma closedSubmodule_proj_le_proj {P Q : ClosedSubmodule 𝕜 H} :
    P.proj ≤ Q.proj ↔ P ≤ Q := by
  rw [ClosedSubmodule.proj_def, ClosedSubmodule.proj_def,
    Submodule.starProjection_le_starProjection_iff, ClosedSubmodule.toSubmodule_le_toSubmodule]

/-- Between orthogonal projections on a complete inner product space, the Loewner order `p ≤ q`
coincides with algebraic projection range order `ProjLe p q`. -/
theorem le_iff_projLe {p q : H →L[𝕜] H} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p ≤ q ↔ ProjLe p q := by
  rw [← starProjection_eq_closedSubmodule_proj hp, ← starProjection_eq_closedSubmodule_proj hq,
    closedSubmodule_proj_le_proj, ClosedSubmodule.proj_le_iff_mul_eq_left,
    starProjection_eq_closedSubmodule_proj hp, starProjection_eq_closedSubmodule_proj hq,
    projLe_iff]

/-- Between orthogonal projections `p, q`, `p ≤ q` is equivalent to `p * q = p`. -/
theorem le_iff_mul_eq_left {p q : H →L[𝕜] H} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p ≤ q ↔ p * q = p :=
  (le_iff_projLe hp hq).trans projLe_iff

/-- Between orthogonal projections `p, q`, `p ≤ q` is equivalent to `q * p = p`. -/
theorem le_iff_mul_eq_right {p q : H →L[𝕜] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : p ≤ q ↔ q * p = p :=
  (le_iff_projLe hp hq).trans (projLe_iff_mul_eq_right hp hq)

/-- Between orthogonal projections `p, q`, `p ≤ q` is equivalent to range inclusion
`p.range ≤ q.range`. -/
theorem le_iff_range_le {p q : H →L[𝕜] H} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p ≤ q ↔ p.range ≤ q.range := by
  rw [← starProjection_eq_closedSubmodule_proj hp, ← starProjection_eq_closedSubmodule_proj hq,
    closedSubmodule_proj_le_proj, ← ClosedSubmodule.toSubmodule_le_toSubmodule,
    ClosedSubmodule.proj_range, ClosedSubmodule.proj_range]

/-- Between orthogonal projections `p, q`, `p ≤ q` is equivalent to `∀ x, ‖p x‖ ≤ ‖q x‖`. -/
theorem le_iff_norm_apply_le {p q : H →L[𝕜] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : p ≤ q ↔ ∀ x : H, ‖p x‖ ≤ ‖q x‖ := by
  rw [← starProjection_eq_closedSubmodule_proj hp, ← starProjection_eq_closedSubmodule_proj hq,
    closedSubmodule_proj_le_proj, ClosedSubmodule.proj_le_iff_norm_apply_le,
    starProjection_eq_closedSubmodule_proj hp, starProjection_eq_closedSubmodule_proj hq]

/-- If `p ≤ q` are orthogonal projections, then `‖p x‖ ≤ ‖q x‖` for every `x : H`. -/
theorem norm_apply_le_of_le {p q : H →L[𝕜] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : p ≤ q) (x : H) : ‖p x‖ ≤ ‖q x‖ :=
  (le_iff_norm_apply_le hp hq).mp h x

/-- If `p ≤ q` are orthogonal projections, then `p * q = p`. -/
theorem mul_eq_self_of_le {p q : H →L[𝕜] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : p ≤ q) : p * q = p :=
  (le_iff_mul_eq_left hp hq).mp h

/-- If `p ≤ q` are orthogonal projections, then `q * p = p`. -/
theorem mul_eq_self_right_of_le {p q : H →L[𝕜] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : p ≤ q) : q * p = p :=
  (le_iff_mul_eq_right hp hq).mp h

/-- If `p ≤ q` are orthogonal projections and `p x = x`, then `q x = x`. -/
theorem apply_eq_self_of_le {p q : H →L[𝕜] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : p ≤ q) {x : H} (hx : p x = x) : q x = x := by
  calc q x = q (p x) := by rw [hx]
    _ = (q * p) x := rfl
    _ = x := by rw [mul_eq_self_right_of_le hp hq h, hx]

/-- If `p ≤ q` are orthogonal projections, then `q - p` is an orthogonal projection. -/
theorem isStarProjection_sub_of_le {p q : H →L[𝕜] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : p ≤ q) : IsStarProjection (q - p) :=
  ProjLe.isStarProjection_sub hp hq ((le_iff_projLe hp hq).mp h)

/-- If `p, q, r` are orthogonal projections with `p * q = 0`, `p ≤ r`, and `q ≤ r`, then
`p + q ≤ r`. -/
theorem add_le_of_mul_eq_zero {p q r : H →L[𝕜] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hr : IsStarProjection r) (hpq : p * q = 0)
    (hpr : p ≤ r) (hqr : q ≤ r) : p + q ≤ r := by
  rw [le_iff_mul_eq_left (hp.add hq hpq) hr, add_mul, mul_eq_self_of_le hp hr hpr,
    mul_eq_self_of_le hq hr hqr]

/-- If `(p i)_{i ∈ s}` are pairwise orthogonal projections each satisfying `p i ≤ r`, then
`∑ i ∈ s, p i ≤ r`. -/
theorem sum_le_of_pairwise_mul_eq_zero {ι : Type*} (s : Finset ι) (p : ι → (H →L[𝕜] H))
    (r : H →L[𝕜] H) (hp : ∀ i ∈ s, IsStarProjection (p i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0)
    (hr : IsStarProjection r) (hle : ∀ i ∈ s, p i ≤ r) :
    ∑ i ∈ s, p i ≤ r := by
  have hsum : IsStarProjection (∑ i ∈ s, p i) :=
    IsStarProjection.sum hp fun i hi j hj hij ↦
      ((hp i hi).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (hp j hj).isSelfAdjoint).mpr
        (horth i hi j hj hij)
  rw [le_iff_mul_eq_left hsum hr, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi ↦ mul_eq_self_of_le (hp i hi) hr (hle i hi)

/-- The infimum orthogonal projection of an indexed family of orthogonal projections, projecting
onto the intersection of their closed ranges. -/
def projInf {ι : Sort*} (p : ι → (H →L[𝕜] H)) (hp : ∀ i, IsStarProjection (p i)) :
    H →L[𝕜] H :=
  (⨅ i, ClosedSubmodule.ofStarProjection ⟨p i, hp i⟩).proj

/-- Definitional unfolding of `StarProjection.projInf`. -/
theorem projInf_def {ι : Sort*} (p : ι → (H →L[𝕜] H)) (hp : ∀ i, IsStarProjection (p i)) :
    projInf p hp = (⨅ i, ClosedSubmodule.ofStarProjection ⟨p i, hp i⟩).proj := by rfl

/-- The operator `projInf p hp` is an orthogonal projection. -/
@[simp]
theorem isStarProjection_projInf {ι : Sort*} (p : ι → (H →L[𝕜] H))
    (hp : ∀ i, IsStarProjection (p i)) : IsStarProjection (projInf p hp) := by
  rw [projInf_def]; exact ClosedSubmodule.isStarProjection_proj _

/-- Every member `p i` dominates `projInf p hp` in the Loewner order. -/
theorem projInf_le {ι : Sort*} (p : ι → (H →L[𝕜] H)) (hp : ∀ i, IsStarProjection (p i))
    (i : ι) : projInf p hp ≤ p i := by
  rw [projInf_def, ← starProjection_eq_closedSubmodule_proj (hp i), closedSubmodule_proj_le_proj]
  exact iInf_le _ i

/-- An orthogonal projection `q` below every `p i` satisfies `q ≤ projInf p hp`. -/
theorem le_projInf {ι : Sort*} (p : ι → (H →L[𝕜] H)) (hp : ∀ i, IsStarProjection (p i))
    {q : H →L[𝕜] H} (hq : IsStarProjection q) (h : ∀ i, q ≤ p i) :
    q ≤ projInf p hp := by
  rw [projInf_def, ← starProjection_eq_closedSubmodule_proj hq, closedSubmodule_proj_le_proj]
  refine le_iInf fun i ↦ closedSubmodule_proj_le_proj.mp ?_
  rw [starProjection_eq_closedSubmodule_proj hq, starProjection_eq_closedSubmodule_proj (hp i)]
  exact h i

/-- A vector `x` is fixed by `projInf p hp` if and only if it is fixed by every `p i`. -/
theorem projInf_apply_eq_self_iff {ι : Sort*} (p : ι → (H →L[𝕜] H))
    (hp : ∀ i, IsStarProjection (p i)) (x : H) :
    projInf p hp x = x ↔ ∀ i, p i x = x := by
  rw [projInf_def, ClosedSubmodule.proj_apply_eq_self_iff, ClosedSubmodule.mem_iInf]
  refine forall_congr' fun i ↦ ?_
  rw [← ClosedSubmodule.proj_apply_eq_self_iff, starProjection_eq_closedSubmodule_proj (hp i)]

/-- If some member `p i` vanishes, then `projInf p hp = 0`. -/
theorem projInf_eq_zero_of_eq_zero {ι : Sort*} (p : ι → (H →L[𝕜] H))
    (hp : ∀ i, IsStarProjection (p i)) (h : ∃ i, p i = 0) :
    projInf p hp = 0 := by
  obtain ⟨i, hi⟩ := h
  refine le_antisymm ?_ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.IsPositive.of_isStarProjection (isStarProjection_projInf p hp)))
  simpa only [hi] using projInf_le p hp i

/-- `projInf p hp` is the greatest lower bound of the range of `p` in `starProjectionSet` with
respect to `starProjectionPartialOrder`. -/
theorem isGLB_projInf {ι : Sort*} (p : ι → (H →L[𝕜] H)) (hp : ∀ i, IsStarProjection (p i)) :
    @IsGLB (starProjectionSet (H →L[𝕜] H)) (starProjectionPartialOrder (H →L[𝕜] H)).toLE
      (Set.range fun i ↦ (⟨p i, hp i⟩ : starProjectionSet (H →L[𝕜] H)))
      ⟨projInf p hp, isStarProjection_projInf p hp⟩ := by
  let _ : Preorder (starProjectionSet (H →L[𝕜] H)) :=
    (starProjectionPartialOrder (H →L[𝕜] H)).toPreorder
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (le_iff_projLe (isStarProjection_projInf p hp) (hp i)).mp (projInf_le p hp i)
  · rintro ⟨q, hq⟩ hqlb
    exact (le_iff_projLe hq (isStarProjection_projInf p hp)).mp
      (le_projInf p hp hq fun i ↦ (le_iff_projLe hq (hp i)).mpr (hqlb ⟨i, rfl⟩))

/-- `projInf p hp` is the greatest lower bound of the range of `p` in `starProjectionSet` with
respect to the induced Loewner `Subtype.partialOrder`. -/
theorem isGLB_projInf_subtype {ι : Sort*} (p : ι → (H →L[𝕜] H))
    (hp : ∀ i, IsStarProjection (p i)) :
    IsGLB (Set.range fun i ↦ (⟨p i, hp i⟩ : starProjectionSet (H →L[𝕜] H)))
      ⟨projInf p hp, isStarProjection_projInf p hp⟩ :=
  ⟨by rintro _ ⟨i, rfl⟩; exact projInf_le p hp i,
    fun ⟨_, hq⟩ hqlb ↦ le_projInf p hp hq fun i ↦ hqlb ⟨i, rfl⟩⟩

/-- The infimum orthogonal projection of a set of orthogonal projections. -/
def projSInf (s : Set (H →L[𝕜] H)) (hs : ∀ p ∈ s, IsStarProjection p) : H →L[𝕜] H :=
  projInf (fun p : s ↦ (p : H →L[𝕜] H)) (fun p ↦ hs p.val p.property)

/-- Definitional unfolding of `StarProjection.projSInf`. -/
theorem projSInf_def (s : Set (H →L[𝕜] H)) (hs : ∀ p ∈ s, IsStarProjection p) :
    projSInf s hs = projInf (fun p : s ↦ (p : H →L[𝕜] H)) (fun p ↦ hs p.val p.property) := by rfl

/-- The operator `projSInf s hs` is an orthogonal projection. -/
@[simp]
theorem isStarProjection_projSInf (s : Set (H →L[𝕜] H))
    (hs : ∀ p ∈ s, IsStarProjection p) : IsStarProjection (projSInf s hs) :=
  isStarProjection_projInf _ _

/-- Every member `p ∈ s` dominates `projSInf s hs` in the Loewner order. -/
theorem projSInf_le {s : Set (H →L[𝕜] H)} (hs : ∀ p ∈ s, IsStarProjection p)
    {p : H →L[𝕜] H} (hp : p ∈ s) : projSInf s hs ≤ p :=
  projInf_le (fun q : s ↦ (q : H →L[𝕜] H)) (fun q ↦ hs q.val q.property) ⟨p, hp⟩

/-- An orthogonal projection `q` below every `p ∈ s` satisfies `q ≤ projSInf s hs`. -/
theorem le_projSInf {s : Set (H →L[𝕜] H)} (hs : ∀ p ∈ s, IsStarProjection p)
    {q : H →L[𝕜] H} (hq : IsStarProjection q) (h : ∀ p ∈ s, q ≤ p) :
    q ≤ projSInf s hs :=
  le_projInf (fun p : s ↦ (p : H →L[𝕜] H))
      (fun p ↦ hs p.val p.property) hq fun p ↦ h p.val p.property

/-- A vector `x` is fixed by `projSInf s hs` if and only if it is fixed by every `p ∈ s`. -/
theorem projSInf_apply_eq_self_iff {s : Set (H →L[𝕜] H)} (hs : ∀ p ∈ s, IsStarProjection p)
    (x : H) : projSInf s hs x = x ↔ ∀ p ∈ s, p x = x :=
  (projInf_apply_eq_self_iff (fun p : s ↦ (p : H →L[𝕜] H)) (fun p ↦ hs p.val p.property) x).trans
    Subtype.forall

private lemma starProjectionSet_range_mem (s : Set (H →L[𝕜] H))
    (hs : ∀ p ∈ s, IsStarProjection p) :
    (Set.range fun p : s ↦ (⟨p.val, hs p.val p.property⟩ : starProjectionSet (H →L[𝕜] H))) =
      {q : starProjectionSet (H →L[𝕜] H) | (q : H →L[𝕜] H) ∈ s} := by
  ext ⟨q, hq⟩
  refine ⟨?_, fun hq' ↦ ⟨⟨q, hq'⟩, rfl⟩⟩
  rintro ⟨⟨a, ha⟩, h⟩
  obtain rfl : a = q := congrArg Subtype.val h
  exact ha

/-- `projSInf s hs` is the greatest lower bound of `s` in `starProjectionSet` with respect to
`starProjectionPartialOrder`. -/
theorem isGLB_projSInf (s : Set (H →L[𝕜] H)) (hs : ∀ p ∈ s, IsStarProjection p) :
    @IsGLB (starProjectionSet (H →L[𝕜] H)) (starProjectionPartialOrder (H →L[𝕜] H)).toLE
      {q : starProjectionSet (H →L[𝕜] H) | (q : H →L[𝕜] H) ∈ s}
      ⟨projSInf s hs, isStarProjection_projSInf s hs⟩ := by
  let _ : Preorder (starProjectionSet (H →L[𝕜] H)) :=
    (starProjectionPartialOrder (H →L[𝕜] H)).toPreorder
  rw [show (⟨projSInf s hs, isStarProjection_projSInf s hs⟩ : starProjectionSet (H →L[𝕜] H)) =
    ⟨projInf (fun p : s ↦ (p : H →L[𝕜] H))
        (fun p ↦ hs p.val p.property), isStarProjection_projInf _ _⟩
    from Subtype.ext (projSInf_def s hs), ← starProjectionSet_range_mem s hs]
  exact isGLB_projInf (fun p : s ↦ (p : H →L[𝕜] H)) (fun p ↦ hs p.val p.property)

/-- `projSInf s hs` is the greatest lower bound of `s` in `starProjectionSet` with respect to
the induced Loewner `Subtype.partialOrder`. -/
theorem isGLB_projSInf_subtype (s : Set (H →L[𝕜] H)) (hs : ∀ p ∈ s, IsStarProjection p) :
    IsGLB {q : starProjectionSet (H →L[𝕜] H) | (q : H →L[𝕜] H) ∈ s}
      ⟨projSInf s hs, isStarProjection_projSInf s hs⟩ := by
  rw [show (⟨projSInf s hs, isStarProjection_projSInf s hs⟩ : starProjectionSet (H →L[𝕜] H)) =
    ⟨projInf (fun p : s ↦ (p : H →L[𝕜] H))
        (fun p ↦ hs p.val p.property), isStarProjection_projInf _ _⟩
    from Subtype.ext (projSInf_def s hs), ← starProjectionSet_range_mem s hs]
  exact isGLB_projInf_subtype (fun p : s ↦ (p : H →L[𝕜] H)) (fun p ↦ hs p.val p.property)

end HilbertProjections

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: two noncommuting rank-one orthogonal
projections whose infimum projection is `0`, while the infimum of two copies of the first is
nonzero. -/
theorem exists_nonCommuting_projInf_fin2 :
    ∃ (p q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (hp : IsStarProjection p) (hq : IsStarProjection q),
      p * q ≠ q * p ∧
      projInf (fun b : Bool ↦ if b then p else q) (fun b ↦ by cases b <;> assumption) = 0 ∧
      projInf (fun _ : Fin 2 ↦ p) (fun _ ↦ hp) ≠ 0 := by
  let v₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let p := InnerProductSpace.rankOne ℂ v₁ v₁
  let q := (1 / 2 : ℂ) • InnerProductSpace.rankOne ℂ v₂ v₂
  have hv₁ : ⟪v₁, v₁⟫_ℂ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v₁]
  have hv₂ : ⟪v₂, v₂⟫_ℂ = 2 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v₂]; norm_num
  have hv₁₂ : ⟪v₂, v₁⟫_ℂ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v₁, v₂]
  have hp : IsStarProjection p := by
    refine ⟨?_, (InnerProductSpace.isPositive_rankOne_self v₁).isSelfAdjoint⟩
    ext x i
    change p (p x) i = p x i
    simp only [p, InnerProductSpace.rankOne_apply, inner_smul_right, hv₁, mul_one]
  have hq : IsStarProjection q := by
    have hc : (0 : ℂ) ≤ (1 / 2 : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
    refine ⟨?_, ((InnerProductSpace.isPositive_rankOne_self v₂).smul_of_nonneg hc).isSelfAdjoint⟩
    ext x i
    change q (q x) i = q x i
    simp only [q, smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right, hv₂,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hnc : p * q ≠ q * p := by
    intro h
    have hcoord := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (T v₁) 1) h
    have hpq1 : ((p * q) v₁) 1 = 0 := by
      change (p (q v₁)) 1 = 0; simp [p, InnerProductSpace.rankOne_apply, v₁]
    have hqp1 : ((q * p) v₁) 1 = (1 / 2 : ℂ) := by
      change (q (p v₁)) 1 = (1 / 2 : ℂ)
      simp only [p, q, smul_apply, InnerProductSpace.rankOne_apply, hv₁, one_smul, hv₁₂,
        PiLp.smul_apply, smul_eq_mul, v₂, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
    rw [hpq1, hqp1] at hcoord; norm_num at hcoord
  have hinf0 :
      projInf (fun b : Bool ↦ if b then p else q) (fun b ↦ by cases b <;> assumption) = 0 := by
    let r := projInf (fun b : Bool ↦ if b then p else q) (fun b ↦ by cases b <;> assumption)
    have hr : IsStarProjection r := isStarProjection_projInf _ _
    have hfix : ∀ x, r (r x) = r x := fun x ↦ DFunLike.congr_fun hr.isIdempotentElem.eq x
    ext x i
    have hp_fix := apply_eq_self_of_le hr hp (projInf_le _ _ true) (hfix x)
    have hq_fix := apply_eq_self_of_le hr hq (projInf_le _ _ false) (hfix x)
    have hr1 : (r x) 1 = 0 := by
      simpa [p, InnerProductSpace.rankOne_apply, v₁] using
        (congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hp_fix).symm
    have hr0 : (r x) 0 = 0 := by
      have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hq_fix
      have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hq_fix
      simp only [q, smul_apply, InnerProductSpace.rankOne_apply, PiLp.smul_apply, smul_eq_mul,
        v₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at h0 h1
      rw [← h0, h1, hr1]
    fin_cases i
    · exact hr0
    · exact hr1
  have hinf_ne : projInf (fun _ : Fin 2 ↦ p) (fun _ ↦ hp) ≠ 0 := by
    intro h0
    have hfix : projInf (fun _ : Fin 2 ↦ p) (fun _ ↦ hp) v₁ = v₁ :=
      (projInf_apply_eq_self_iff (fun _ : Fin 2 ↦ p) (fun _ ↦ hp) v₁).mpr fun _ ↦ by
        simp only [p, InnerProductSpace.rankOne_apply, hv₁, one_smul]
    rw [h0, zero_apply] at hfix
    simpa [v₁] using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hfix
  exact ⟨p, q, hp, hq, hnc, hinf0, hinf_ne⟩

end Witnesses

end StarProjection

/-! ### Bounded Real Identity Cutoff and Uniqueness of Self-Adjoint Real Spectral Measures -/

namespace ContinuousLinearMap

private lemma norm_indicator_Icc_le (R x : ℝ) :
    ‖(Set.Icc (-R) R).indicator (fun t : ℝ ↦ (t : ℂ)) x‖ ≤ max R 0 := by
  by_cases hx : x ∈ Set.Icc (-R) R
  · simp only [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.2 hx).trans (le_max_left R 0)
  · simp [Set.indicator_of_notMem hx]

section RealSpectralPVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded Borel function on `ℝ` equal to `(x : ℂ)` on `[-R, R]` and `0` elsewhere. -/
def realIdCutoff (R : ℝ) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    ((Set.Icc (-R) R).indicator fun x : ℝ ↦ (x : ℂ))
    (Complex.continuous_ofReal.measurable.indicator measurableSet_Icc)
    ⟨max R 0, le_max_right R 0, norm_indicator_Icc_le R⟩

/-- Definitional unfolding of `ContinuousLinearMap.realIdCutoff`. -/
theorem realIdCutoff_def (R : ℝ) :
    ⇑(realIdCutoff R) = (Set.Icc (-R) R).indicator fun x : ℝ ↦ (x : ℂ) := by
  ext x; exact TauCeti.BoundedBorelFunction.ofFunction_apply _ _ _ x

/-- Pointwise evaluation of `realIdCutoff R`. -/
@[simp]
theorem realIdCutoff_apply (R x : ℝ) :
    realIdCutoff R x = (Set.Icc (-R) R).indicator (fun t : ℝ ↦ (t : ℂ)) x :=
  TauCeti.BoundedBorelFunction.ofFunction_apply _ _ _ x

/-- `realIdCutoff R` is self-adjoint in `TauCeti.BoundedBorelFunction ℝ`. -/
@[simp]
theorem star_realIdCutoff (R : ℝ) : star (realIdCutoff R) = realIdCutoff R := by
  ext x
  simp only [TauCeti.BoundedBorelFunction.star_apply, realIdCutoff_apply]
  by_cases hx : x ∈ Set.Icc (-R) R <;> simp [hx]

/-- Uniform pointwise norm bound `‖realIdCutoff R x‖ ≤ max R 0`. -/
theorem norm_realIdCutoff_le (R x : ℝ) : ‖realIdCutoff R x‖ ≤ max R 0 := by
  rw [realIdCutoff_apply]; exact norm_indicator_Icc_le R x

private lemma preimage_re_compl_Icc_eq_empty (T : H →L[ℂ] H) {R : ℝ} (hR : ‖T‖ ≤ R) :
    ((fun z : spectrum ℂ T ↦ (z : ℂ).re) ⁻¹' (Set.Icc (-R) R)ᶜ) = ∅ := by
  ext z
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
    iff_false, not_not]
  by_cases hH : Nontrivial H
  · exact abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans
      ((spectrum.norm_le_norm_of_mem z.property).trans hR))
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.1 hH
    exact False.elim (by simpa [spectrum.of_subsingleton] using z.property)

private lemma measure_compl_Icc_eq_zero_of_proj_compl_eq_zero (P : TauCeti.ProjValMeasure ℝ H)
    {R : ℝ} (hsupp : P.proj (Set.Icc (-R) R)ᶜ measurableSet_Icc.compl = 0) (ξ : H) :
    (P.diag ξ) (Set.Icc (-R) R)ᶜ = 0 := by
  have hinner := P.inner_proj (Set.Icc (-R) R)ᶜ measurableSet_Icc.compl ξ
  rw [hsupp, zero_apply, inner_zero_right] at hinner
  have htoReal : ((P.diag ξ) (Set.Icc (-R) R)ᶜ).toReal = 0 := by exact_mod_cast hinner.symm
  exact (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right
    (measure_ne_top (P.diag ξ) (Set.Icc (-R) R)ᶜ)

/-- If `T` is bounded self-adjoint and `‖T‖ ≤ R`, then `(T.realSpectralPVM hT).proj` vanishes on
`(Set.Icc (-R) R)ᶜ`. -/
theorem realSpectralPVM_proj_compl_Icc_norm_eq_zero (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {R : ℝ} (hR : ‖T‖ ≤ R) :
    (T.realSpectralPVM hT).proj (Set.Icc (-R) R)ᶜ measurableSet_Icc.compl = 0 := by
  have := hT.isStarNormal
  rw [realSpectralPVM_proj T hT,
    T.spectralPVM.proj_congr (preimage_re_compl_Icc_eq_empty T hR) _ MeasurableSet.empty,
    T.spectralPVM.proj_empty]

/-- If `T` is bounded self-adjoint and `‖T‖ ≤ R`, then each diagonal measure
`(T.realSpectralPVM hT).diag ξ` gives measure zero to `(Set.Icc (-R) R)ᶜ`. -/
theorem realSpectralPVM_diag_compl_Icc_norm_eq_zero (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {R : ℝ} (hR : ‖T‖ ≤ R) (ξ : H) :
    ((T.realSpectralPVM hT).diag ξ) (Set.Icc (-R) R)ᶜ = 0 :=
  measure_compl_Icc_eq_zero_of_proj_compl_eq_zero (T.realSpectralPVM hT)
    (realSpectralPVM_proj_compl_Icc_norm_eq_zero T hT hR) ξ

/-- Integrating `realIdCutoff R` against `T.realSpectralPVM hT` recovers `T` whenever
`‖T‖ ≤ R`. -/
theorem integral_realSpectralPVM_realIdCutoff (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {R : ℝ} (hR : ‖T‖ ≤ R) :
    (T.realSpectralPVM hT).integral (realIdCutoff R) = T := by
  have := hT.isStarNormal
  rw [T.integral_realSpectralPVM hT (realIdCutoff R)]
  have hcomp :
      TauCeti.BoundedBorelFunction.compStarAlgHom'
          (fun z : spectrum ℂ T ↦ (z : ℂ).re)
          (Complex.continuous_re.measurable.comp measurable_subtypeVal) (realIdCutoff R) =
        T.spectrumId := by
    ext z
    rw [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply, T.spectrumId_apply, realIdCutoff_apply]
    by_cases hH : Nontrivial H
    · have hzIcc : (z : ℂ).re ∈ Set.Icc (-R) R := abs_le.1
        ((Complex.abs_re_le_norm (z : ℂ)).trans
            ((spectrum.norm_le_norm_of_mem z.property).trans hR))
      simpa only [Set.indicator_of_mem hzIcc] using (hT.mem_spectrum_eq_re z.property).symm
    · have : Subsingleton H := not_nontrivial_iff_subsingleton.1 hH
      exact False.elim (by simpa [spectrum.of_subsingleton] using z.property)
  rw [hcomp, T.borelCalculus_spectrumId]

/-- Integrating `realIdCutoff R` against any Borel PVM on `ℝ` produces a self-adjoint
operator. -/
theorem isSelfAdjoint_integral_realIdCutoff (P : TauCeti.ProjValMeasure ℝ H) (R : ℝ) :
    IsSelfAdjoint (P.integral (realIdCutoff R)) := by
  change star (P.integral (realIdCutoff R)) = P.integral (realIdCutoff R)
  rw [← map_star, star_realIdCutoff]

/-- For `0 ≤ R`, `‖P.integral (realIdCutoff R)‖ ≤ R`. -/
theorem norm_integral_realIdCutoff_le (P : TauCeti.ProjValMeasure ℝ H) {R : ℝ} (hR : 0 ≤ R) :
    ‖P.integral (realIdCutoff R)‖ ≤ R :=
  P.norm_integral_le hR fun x ↦ (norm_realIdCutoff_le R x).trans_eq (max_eq_left hR)

private lemma integrable_of_continuousOn_Icc (μ : Measure ℝ) [IsFiniteMeasure μ]
    {R : ℝ} (hcompl : μ (Set.Icc (-R) R)ᶜ = 0) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-R) R)) : Integrable g μ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (Integrable.of_bound ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
    (hg.aestronglyMeasurable measurableSet_Icc)) (max M 0) ?_).congr ?_
  · filter_upwards with x
    by_cases hx : x ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hx]; exact (hM x hx).trans (le_max_left M 0)
    · simp [hx]
  · filter_upwards [ae_iff.mpr hcompl] with x hx; exact Set.indicator_of_mem hx g

private lemma ae_realIdCutoff_pow_eq (μ : Measure ℝ) {R : ℝ} (hcompl : μ (Set.Icc (-R) R)ᶜ = 0)
    (n : ℕ) : (fun x : ℝ ↦ ((x ^ n : ℝ) : ℂ)) =ᵐ[μ] fun x ↦ (realIdCutoff R ^ n) x := by
  filter_upwards [ae_iff.mpr hcompl] with x hx
  rw [pow_apply, realIdCutoff_apply, Set.indicator_of_mem hx, Complex.ofReal_pow]

private lemma abs_integral_sub_le_of_compl_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    {R δ : ℝ} (hcompl : μ (Set.Icc (-R) R)ᶜ = 0) {g h : ℝ → ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ)
    (hbound : ∀ x ∈ Set.Icc (-R) R, |h x - g x| ≤ δ) :
    |∫ x, (g x - h x) ∂μ| ≤ δ * μ.real Set.univ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (hg.sub hh).norm (integrable_const δ) ?_).trans_eq (by simp [mul_comm])
  filter_upwards [ae_iff.mpr hcompl] with x hx
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm]
  exact hbound x hx

/-- Uniqueness of compactly supported real Borel PVMs: if `P.proj (Set.Icc (-R) R)ᶜ = 0` for
some `0 ≤ R`, then `P` is the real spectral PVM of `P.integral (realIdCutoff R)`. -/
theorem realSpectralPVM_integral_realIdCutoff_eq (P : TauCeti.ProjValMeasure ℝ H)
    {R : ℝ} (hR : 0 ≤ R)
    (hsupp : P.proj (Set.Icc (-R) R)ᶜ measurableSet_Icc.compl = 0) :
    (P.integral (realIdCutoff R)).realSpectralPVM (isSelfAdjoint_integral_realIdCutoff P R) =
      P := by
  let C : H →L[ℂ] H := P.integral (realIdCutoff R)
  have hC : IsSelfAdjoint C := isSelfAdjoint_integral_realIdCutoff P R
  let P₁ : TauCeti.ProjValMeasure ℝ H := C.realSpectralPVM hC
  have hCnorm : ‖C‖ ≤ R := norm_integral_realIdCutoff_le P hR
  refine TauCeti.ProjValMeasure.ext_of_diag fun ξ ↦ ?_
  let μ₁ := P₁.diag ξ; let μ₂ := P.diag ξ
  have hμ₁_compl : μ₁ (Set.Icc (-R) R)ᶜ = 0 :=
    realSpectralPVM_diag_compl_Icc_norm_eq_zero C hC hCnorm ξ
  have hμ₂_compl : μ₂ (Set.Icc (-R) R)ᶜ = 0 :=
    measure_compl_Icc_eq_zero_of_proj_compl_eq_zero P hsupp ξ
  have hmom_C : ∀ n : ℕ,
      ∫ x, (realIdCutoff R ^ n) x ∂μ₁ = ∫ x, (realIdCutoff R ^ n) x ∂μ₂ := fun n ↦ by
    rw [P₁.integral_diag_eq_inner_integral, P.integral_diag_eq_inner_integral,
      map_pow, map_pow, integral_realSpectralPVM_realIdCutoff C hC hCnorm]
  have hmom_R : ∀ n : ℕ, ∫ x, x ^ n ∂μ₁ = ∫ x, x ^ n ∂μ₂ := fun n ↦ by
    have hCeq : ∫ x, ((x ^ n : ℝ) : ℂ) ∂μ₁ = ∫ x, ((x ^ n : ℝ) : ℂ) ∂μ₂ := by
      rw [MeasureTheory.integral_congr_ae (ae_realIdCutoff_pow_eq μ₁ hμ₁_compl n),
        MeasureTheory.integral_congr_ae (ae_realIdCutoff_pow_eq μ₂ hμ₂_compl n), hmom_C n]
    simpa only [integral_complex_ofReal, Complex.ofReal_inj] using hCeq
  have hpoly : ∀ p : ℝ[X], ∫ x, p.eval x ∂μ₁ = ∫ x, p.eval x ∂μ₂ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [Polynomial.eval_add] using
        (integral_add (integrable_of_continuousOn_Icc μ₁ hμ₁_compl p.continuous.continuousOn)
          (integrable_of_continuousOn_Icc μ₁ hμ₁_compl q.continuous.continuousOn)).trans
          ((congrArg₂ (· + ·) hp hq).trans
            (integral_add (integrable_of_continuousOn_Icc μ₂ hμ₂_compl p.continuous.continuousOn)
              (integrable_of_continuousOn_Icc μ₂ hμ₂_compl q.continuous.continuousOn)).symm)
    | monomial n a =>
      simp only [Polynomial.eval_monomial, ← smul_eq_mul, integral_smul, hmom_R n]
  refine MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let M : ℝ := μ₁.real Set.univ + μ₂.real Set.univ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hM)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R f f.continuous.continuousOn δ hδ
  have hf₁ := integrable_of_continuousOn_Icc μ₁ hμ₁_compl f.continuous.continuousOn
  have hf₂ := integrable_of_continuousOn_Icc μ₂ hμ₂_compl f.continuous.continuousOn
  have hp₁ := integrable_of_continuousOn_Icc μ₁ hμ₁_compl p.continuous.continuousOn
  have hp₂ := integrable_of_continuousOn_Icc μ₂ hμ₂_compl p.continuous.continuousOn
  have h₁ : ∫ x, (f x - p.eval x) ∂μ₁ = ∫ x, f x ∂μ₁ - ∫ x, p.eval x ∂μ₁ := integral_sub hf₁ hp₁
  have h₂ : ∫ x, (f x - p.eval x) ∂μ₂ = ∫ x, f x ∂μ₂ - ∫ x, p.eval x ∂μ₂ := integral_sub hf₂ hp₂
  have hbd₁ := abs_integral_sub_le_of_compl_eq_zero μ₁ hμ₁_compl hf₁ hp₁ fun x hx ↦ (hp x hx).le
  have hbd₂ := abs_integral_sub_le_of_compl_eq_zero μ₂ hμ₂_compl hf₂ hp₂ fun x hx ↦ (hp x hx).le
  calc |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂|
      = |∫ x, (f x - p.eval x) ∂μ₁ - ∫ x, (f x - p.eval x) ∂μ₂| := by
        rw [h₁, h₂, hpoly p]; ring_nf
    _ ≤ |∫ x, (f x - p.eval x) ∂μ₁| + |∫ x, (f x - p.eval x) ∂μ₂| := abs_sub _ _
    _ ≤ δ * μ₁.real Set.univ + δ * μ₂.real Set.univ := add_le_add hbd₁ hbd₂
    _ ≤ δ * M := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = ε / 2 := by dsimp [δ]; field_simp
    _ ≤ ε := by linarith

/-- The integral `P.integral (realIdCutoff R)` is independent of the cutoff radius `R` once
`P.proj (Set.Icc (-R) R)ᶜ = 0`. -/
theorem integral_realIdCutoff_congr_of_proj_compl_eq_zero (P : TauCeti.ProjValMeasure ℝ H)
    {R₁ R₂ : ℝ} (h₁ : P.proj (Set.Icc (-R₁) R₁)ᶜ measurableSet_Icc.compl = 0)
    (h₂ : P.proj (Set.Icc (-R₂) R₂)ᶜ measurableSet_Icc.compl = 0) :
    P.integral (realIdCutoff R₁) = P.integral (realIdCutoff R₂) := by
  apply ContinuousLinearMap.eq_of_diagonal
  intro ξ
  rw [← P.integral_diag_eq_inner_integral, ← P.integral_diag_eq_inner_integral]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (measure_compl_Icc_eq_zero_of_proj_compl_eq_zero P h₁ ξ),
    ae_iff.mpr (measure_compl_Icc_eq_zero_of_proj_compl_eq_zero P h₂ ξ)] with x hx₁ hx₂
  rw [realIdCutoff_apply, Set.indicator_of_mem hx₁, realIdCutoff_apply, Set.indicator_of_mem hx₂]

end RealSpectralPVM

end ContinuousLinearMap

/-! ### Projection-Valued Measures from Finitely Additive Projections with Tail Decay -/

namespace OperatorDilation

section FiniteAdditivePVM

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma proj_inter_of_finiteAdditive
    (proj : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (isStarProjection_proj : ∀ B hB, IsStarProjection (proj B hB))
    (proj_union : ∀ B₁ B₂ hB₁ hB₂, Disjoint B₁ B₂ →
      proj (B₁ ∪ B₂) (hB₁.union hB₂) = proj B₁ hB₁ + proj B₂ hB₂)
    (B₁ B₂ : Set X) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    proj B₁ hB₁ * proj B₂ hB₂ = proj (B₁ ∩ B₂) (hB₁.inter hB₂) := by
  have hcongr : ∀ {A B : Set X} (h : A = B) (hA : MeasurableSet A) (hB : MeasurableSet B),
      proj A hA = proj B hB := by rintro A B rfl _ _; rfl
  have hdisj : ∀ {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B),
      Disjoint A B → proj A hA * proj B hB = 0 := fun hA hB hAB ↦
    ((isStarProjection_proj _ hA).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero
      (isStarProjection_proj _ hB).isSelfAdjoint).mp <|
      (isStarProjection_add_iff (isStarProjection_proj _ hA) (isStarProjection_proj _ hB)).mp
        (by rw [← proj_union _ _ hA hB hAB]; exact isStarProjection_proj _ _)
  have h₁₂ := hB₁.inter hB₂; have h₁d := hB₁.diff hB₂; have h₂d := hB₂.diff hB₁
  have hB₁_eq : proj B₁ hB₁ = proj (B₁ ∩ B₂) h₁₂ + proj (B₁ \ B₂) h₁d := by
    rw [hcongr (Set.inter_union_sdiff B₁ B₂).symm hB₁ (h₁₂.union h₁d)]
    exact proj_union _ _ h₁₂ h₁d (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
  have hB₂_eq : proj B₂ hB₂ = proj (B₁ ∩ B₂) h₁₂ + proj (B₂ \ B₁) h₂d := by
    rw [hcongr (by rw [Set.inter_comm, Set.inter_union_sdiff] : B₂ = (B₁ ∩ B₂) ∪ (B₂ \ B₁))
      hB₂ (h₁₂.union h₂d)]
    exact proj_union _ _ h₁₂ h₂d (disjoint_sdiff_self_right.mono_left Set.inter_subset_left)
  have h01 := hdisj h₁₂ h₂d (disjoint_sdiff_self_right.mono_left Set.inter_subset_left)
  have h02 := hdisj h₁d h₁₂ (disjoint_sdiff_self_left.mono_right Set.inter_subset_right)
  have h03 := hdisj h₁d h₂d disjoint_sdiff_sdiff
  rw [hB₁_eq, hB₂_eq, add_mul, mul_add, mul_add,
    (isStarProjection_proj _ h₁₂).isIdempotentElem.eq, h01, h02, h03, add_zero, zero_add,
    add_zero]

private lemma hasSum_inner_proj_of_finiteAdditive
    (proj : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (isStarProjection_proj : ∀ B hB, IsStarProjection (proj B hB))
    (proj_union : ∀ B₁ B₂ hB₁ hB₂, Disjoint B₁ B₂ →
      proj (B₁ ∪ B₂) (hB₁.union hB₂) = proj B₁ hB₁ + proj B₂ hB₂)
    (tendsto_proj_iUnion_tail : ∀ (f : ℕ → Set X) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Function.onFun Disjoint f) → ∀ ξ : H,
        Filter.Tendsto
          (fun n ↦ proj (⋃ i, f (n + i)) (MeasurableSet.iUnion fun i ↦ hf (n + i)) ξ)
          Filter.atTop (nhds 0))
    (f : ℕ → Set X) (hf : ∀ n, MeasurableSet (f n))
    (hdisj : Pairwise (Function.onFun Disjoint f)) (ξ : H) :
    HasSum (fun n ↦ ⟪ξ, proj (f n) (hf n) ξ⟫_ℂ)
      ⟪ξ, proj (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ := by
  have hcongr : ∀ {A B : Set X} (h : A = B) (hA : MeasurableSet A) (hB : MeasurableSet B),
      proj A hA = proj B hB := by rintro A B rfl _ _; rfl
  have proj_empty : proj ∅ MeasurableSet.empty = 0 := by
    have h := proj_union ∅ ∅ MeasurableSet.empty MeasurableSet.empty disjoint_bot_left
    rw [hcongr (Set.empty_union ∅) _ MeasurableSet.empty] at h
    exact left_eq_add.mp h
  have hpart : ∀ n : ℕ, proj (⋃ k ∈ Finset.range n, f k)
      (Finset.measurableSet_biUnion (Finset.range n) fun k _ ↦ hf k) =
      ∑ k ∈ Finset.range n, proj (f k) (hf k) := by
    intro n; induction n with
    | zero => rw [Finset.sum_range_zero, hcongr (by simp) _ MeasurableSet.empty]; exact proj_empty
    | succ n ih =>
      have hS := Finset.measurableSet_biUnion (Finset.range n) fun k _ ↦ hf k
      have hdisj_step : Disjoint (⋃ k ∈ Finset.range n, f k) (f n) := by
        rw [Set.disjoint_iUnion_left]; intro k; rw [Set.disjoint_iUnion_left]; intro hk
        exact hdisj (Nat.ne_of_lt (Finset.mem_range.mp hk))
      have hunion : (⋃ k ∈ Finset.range (n + 1), f k) = (⋃ k ∈ Finset.range n, f k) ∪ f n := by
        ext x; simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, Set.mem_union]
        exact ⟨fun ⟨k, hk, hxk⟩ ↦ (eq_or_lt_of_le hk).elim (fun h ↦ Or.inr (h ▸ hxk))
          fun h ↦ Or.inl ⟨k, h, hxk⟩,
          fun h ↦ h.elim (fun ⟨k, hk, hxk⟩ ↦ ⟨k, hk.le, hxk⟩) fun hxn ↦ ⟨n, le_rfl, hxn⟩⟩
      rw [hcongr hunion _ (hS.union (hf n)), proj_union _ (f n) hS (hf n) hdisj_step,
        ih, Finset.sum_range_succ]
  have hsplit : ∀ n : ℕ, proj (⋃ k, f k) (MeasurableSet.iUnion hf) =
      (∑ k ∈ Finset.range n, proj (f k) (hf k)) +
        proj (⋃ i, f (n + i)) (MeasurableSet.iUnion fun i ↦ hf (n + i)) := by
    intro n
    have hS := Finset.measurableSet_biUnion (Finset.range n) fun k _ ↦ hf k
    have hT := MeasurableSet.iUnion fun i ↦ hf (n + i)
    have hunion : (⋃ k, f k) = (⋃ k ∈ Finset.range n, f k) ∪ (⋃ i, f (n + i)) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range]
      refine ⟨fun ⟨m, hxm⟩ ↦ ?_,
        fun h ↦ h.elim (fun ⟨k, _, hxk⟩ ↦ ⟨k, hxk⟩) fun ⟨i, hxi⟩ ↦ ⟨n + i, hxi⟩⟩
      rcases lt_or_ge m n with hm | hm
      · exact Or.inl ⟨m, hm, hxm⟩
      · exact Or.inr ⟨m - n, by simpa [Nat.add_sub_of_le hm] using hxm⟩
    have hdisj_ST : Disjoint (⋃ k ∈ Finset.range n, f k) (⋃ i, f (n + i)) := by
      rw [Set.disjoint_iUnion_left]; intro k; rw [Set.disjoint_iUnion_left]; intro hk
      rw [Set.disjoint_iUnion_right]; intro i
      exact hdisj (Nat.ne_of_lt
        (Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.le_add_right n i)))
    rw [hcongr hunion _ (hS.union hT), proj_union _ _ hS hT hdisj_ST, hpart n]
  have htend_inner : Filter.Tendsto
      (fun n ↦ ⟪ξ, proj (⋃ i, f (n + i)) (MeasurableSet.iUnion fun i ↦ hf (n + i)) ξ⟫_ℂ)
      Filter.atTop (nhds 0) := by
    simpa only [inner_zero_right] using
      (tendsto_const_nhds (x := ξ)).inner (tendsto_proj_iUnion_tail f hf hdisj ξ)
  have htend_sum : Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.range n, ⟪ξ, proj (f k) (hf k) ξ⟫_ℂ)
      Filter.atTop (nhds ⟪ξ, proj (⋃ k, f k) (MeasurableSet.iUnion hf) ξ⟫_ℂ) := by
    have hsub : (fun n ↦ ∑ k ∈ Finset.range n, ⟪ξ, proj (f k) (hf k) ξ⟫_ℂ) =
        fun n ↦ ⟪ξ, proj (⋃ k, f k) (MeasurableSet.iUnion hf) ξ⟫_ℂ -
          ⟪ξ, proj (⋃ i, f (n + i)) (MeasurableSet.iUnion fun i ↦ hf (n + i)) ξ⟫_ℂ := by
      ext n
      have hs := congrArg (fun T : H →L[ℂ] H ↦ ⟪ξ, T ξ⟫_ℂ) (hsplit n)
      rw [add_apply, inner_add_right, sum_apply, inner_sum] at hs
      exact eq_sub_of_add_eq hs.symm
    rw [hsub]; simpa only [sub_zero] using tendsto_const_nhds.sub htend_inner
  have hsq : ∀ B (hB : MeasurableSet B), ⟪ξ, proj B hB ξ⟫_ℂ = ((‖proj B hB ξ‖ ^ 2 : ℝ) : ℂ) := by
    intro B hB; have hT := isStarProjection_proj B hB
    calc ⟪ξ, proj B hB ξ⟫_ℂ
        = ⟪ξ, (proj B hB * proj B hB) ξ⟫_ℂ := by rw [hT.isIdempotentElem.eq]
      _ = ⟪proj B hB ξ, proj B hB ξ⟫_ℂ := (hT.isSelfAdjoint.isSymmetric _ _).symm
      _ = ((‖proj B hB ξ‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  simp only [hsq] at htend_sum ⊢
  have htend_re : Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ‖proj (f k) (hf k) ξ‖ ^ 2)
      Filter.atTop (nhds (‖proj (⋃ k, f k) (MeasurableSet.iUnion hf) ξ‖ ^ 2)) := by
    simpa only [Function.comp_def, Complex.re_sum, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp htend_sum
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    ((hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ sq_nonneg _) _).mpr htend_re).map
      Complex.ofRealCLM Complex.continuous_ofReal

/-- Constructs a `TauCeti.ProjValMeasure X H` from a finitely additive family of orthogonal
projections normalized on `Set.univ` whose disjoint countable-union tails tend strongly to `0`. -/
def projValMeasureOfFiniteAdditive
    (proj : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (isStarProjection_proj : ∀ B hB, IsStarProjection (proj B hB))
    (proj_univ : proj Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H)
    (proj_union : ∀ B₁ B₂ hB₁ hB₂, Disjoint B₁ B₂ →
      proj (B₁ ∪ B₂) (hB₁.union hB₂) = proj B₁ hB₁ + proj B₂ hB₂)
    (tendsto_proj_iUnion_tail : ∀ (f : ℕ → Set X) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Function.onFun Disjoint f) → ∀ ξ : H,
        Filter.Tendsto
          (fun n ↦ proj (⋃ i, f (n + i)) (MeasurableSet.iUnion fun i ↦ hf (n + i)) ξ)
          Filter.atTop (nhds 0)) :
    TauCeti.ProjValMeasure X H :=
  projValMeasureOfWeakCountablyAdditive proj proj_univ
    (proj_inter_of_finiteAdditive proj isStarProjection_proj proj_union)
    (fun B hB ↦ (isStarProjection_proj B hB).isSelfAdjoint)
    (hasSum_inner_proj_of_finiteAdditive proj isStarProjection_proj proj_union
      tendsto_proj_iUnion_tail)

/-- Evaluation of `projValMeasureOfFiniteAdditive` on measurable sets recovers `proj`. -/
@[simp]
theorem projValMeasureOfFiniteAdditive_proj
    (proj : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (isStarProjection_proj : ∀ B hB, IsStarProjection (proj B hB))
    (proj_univ : proj Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H)
    (proj_union : ∀ B₁ B₂ hB₁ hB₂, Disjoint B₁ B₂ →
      proj (B₁ ∪ B₂) (hB₁.union hB₂) = proj B₁ hB₁ + proj B₂ hB₂)
    (tendsto_proj_iUnion_tail : ∀ (f : ℕ → Set X) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Function.onFun Disjoint f) → ∀ ξ : H,
        Filter.Tendsto
          (fun n ↦ proj (⋃ i, f (n + i)) (MeasurableSet.iUnion fun i ↦ hf (n + i)) ξ)
          Filter.atTop (nhds 0))
    (B : Set X) (hB : MeasurableSet B) :
    (projValMeasureOfFiniteAdditive proj isStarProjection_proj proj_univ proj_union
      tendsto_proj_iUnion_tail).proj B hB = proj B hB := by
  dsimp only [projValMeasureOfFiniteAdditive]
  exact projValMeasureOfWeakCountablyAdditive_proj proj proj_univ _ _ _ B hB

end FiniteAdditivePVM

end OperatorDilation

end
