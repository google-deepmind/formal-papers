/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Normed.Module.Dual.Adjoint

import PaperLib.Optimization.FirstOrder.DescentRecurrence
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.LocallyConvex.Transpose
import TauCeti.Analysis.Normed.Module.Quotient

/-!
# Quotient-Space Gradient Method, Bilinear Optimality, and Kantorovich Rates

Infinite-dimensional real Hilbert-space and Banach-space theory underlying primal-dual projection
(PDP) and quotient-space preconditioned steepest descent methods for linearly constrained quadratic
optimization (Schiela–Stöcklein–Weiser):

1. **Bilinear quadratic energy and affine subspace optimality**: `Optimization.bilinQuadratic`,
   second-order Taylor expansion, Fréchet derivative, constrained affine optimality, annihilator
   multiplier invariance, and Lax–Milgram existence/uniqueness on closed coercive subspaces.
2. **Continuous idempotent projections and dual projection**: closedness of `range P`, adjoint
   kernel/range annihilator identities, and the dual multiplier update `Optimization.dualProj`.
3. **Quotient surrogate form**: coset slice `Optimization.quotientSlice`, nonemptiness under
   `W ⊔ Vt = ⊤`, continuous minimal representative `Optimization.quotientRep` via Banach's bounded
   inverse theorem and Lax–Milgram, and coercive symmetric `Optimization.quotientSurrogateForm`.
4. **Infinite-dimensional Kantorovich steepest descent and consecutive step contraction**:
   `Optimization.bilinGrad`, guarded line search `Optimization.bilinLineStep`, steepest descent
   iterates `Optimization.bilinSteepestNext` and `Optimization.bilinSteepestSeq`, Pythagoras,
   Kantorovich one-step contraction, geometric energy rate, and consecutive step-difference
   contraction, proved without `FiniteDimensional` or `CFC.sqrt`.
5. **Witnesses and sharpness**: sharp `EuclideanSpace ℝ (Fin 2)` witness attaining `4 / 5`,
   infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2` witness, and empty-slice sharpness witness.

## Main declarations

- `Optimization.bilinQuadratic`, `Optimization.bilinQuadratic_def`,
  `Optimization.bilinQuadratic_zero`, `Optimization.bilinQuadratic_add`,
  `Optimization.hasFDerivAt_bilinQuadratic`, `Optimization.isMinOn_bilinQuadratic_affine_iff`,
  `Optimization.mem_and_isMinOn_bilinQuadratic_affine_iff`,
  `Optimization.isMinOn_bilinQuadratic_affine_iff_mem_orthogonal`,
  `Optimization.isMinOn_bilinQuadratic_add_annihilator_iff`,
  `Optimization.existsUnique_isMinOn_bilinQuadratic_affine`.
- `Optimization.isClosed_range_of_proj`, `Optimization.ker_precomp_proj_eq_orthogonal_range`,
  `Optimization.range_precomp_proj_eq_orthogonal_ker`, `Optimization.dualProj*`,
  `Optimization.add_dualProj_eq_precomp`, `Optimization.add_dualProj_mem_annihilator_ker`.
- `Optimization.sup_eq_top_of_range_proj_le`, `Optimization.quotientSlice*`,
  `Optimization.quotientSlice_nonempty`, `Optimization.quotientRep`,
  `Optimization.quotientRep_mem`, `Optimization.mkQ_quotientRep`, `Optimization.quotientRep_orth`,
  `Optimization.isMinOn_quotientRep`, `Optimization.eq_quotientRep_of_orth`,
  `Optimization.quotientSurrogateForm*`, `Optimization.isCoercive_quotientSurrogateForm`.
- `Optimization.bilinGrad*`, `Optimization.bilinLineStep*`, `Optimization.bilinSteepestNext*`,
  `Optimization.bilinSteepestSeq*`, `Optimization.apply_bilinSteepestNext_bilinGrad`,
  `Optimization.bilin_pythagoras_bilinSteepestNext`,
  `Optimization.bilin_bilinSteepestNext_le_kantorovich`,
  `Optimization.sqrt_bilin_bilinSteepestSeq_le`,
  `Optimization.bilin_stepDiff_succ_le_kantorovich`.
- `Optimization.exists_kantorovich_sharp_fin_two`,
  `Optimization.exists_quotientSurrogateForm_lp_two_witness`,
  `Optimization.exists_quotientSlice_empty_without_span_witness`.

## References

* Anton Schiela, Matthias Stöcklein, Martin Weiser, *A primal dual projection algorithm for
  efficient constraint preconditioning*, arXiv:2012.01848 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Optimization

section BilinearQuadratic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Bilinear quadratic energy, optimality, and multiplier invariance -/

/-- The bilinear quadratic energy `q(x) = q₀ + ℓ x + (1 / 2 : ℝ) * b x x` on `X`. -/
noncomputable def bilinQuadratic (q₀ : ℝ) (ℓ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (x : X) : ℝ :=
  q₀ + ℓ x + (1 / 2 : ℝ) * b x x

/-- Definitional unfolding of `bilinQuadratic`. -/
theorem bilinQuadratic_def (q₀ : ℝ) (ℓ : StrongDual ℝ X) (b : X →L[ℝ] X →L[ℝ] ℝ) (x : X) :
    bilinQuadratic q₀ ℓ b x = q₀ + ℓ x + (1 / 2 : ℝ) * b x x := rfl

@[simp, grind =]
theorem bilinQuadratic_zero (q₀ : ℝ) (ℓ : StrongDual ℝ X) (b : X →L[ℝ] X →L[ℝ] ℝ) :
    bilinQuadratic q₀ ℓ b 0 = q₀ := by simp [bilinQuadratic_def]

/-- Exact second-order Taylor expansion of `bilinQuadratic q₀ ℓ b` for symmetric `b`. -/
theorem bilinQuadratic_add (q₀ : ℝ) (ℓ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u) (x d : X) :
    bilinQuadratic q₀ ℓ b (x + d) =
      bilinQuadratic q₀ ℓ b x + (ℓ d + b x d) + (1 / 2 : ℝ) * b d d := by
  simp only [bilinQuadratic_def, map_add, add_apply]; rw [hb d x]; ring

/-- Exact Fréchet derivative of `bilinQuadratic q₀ ℓ b` at `x` for symmetric `b`: `ℓ + b x`. -/
theorem hasFDerivAt_bilinQuadratic (q₀ : ℝ) (ℓ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u) (x : X) :
    HasFDerivAt (bilinQuadratic q₀ ℓ b) (ℓ + b x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hden : 0 < ‖b‖ + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds x (div_pos (mul_pos two_pos hc) hden)] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hdiff : bilinQuadratic q₀ ℓ b y - bilinQuadratic q₀ ℓ b x - (ℓ + b x) (y - x) =
      (1 / 2 : ℝ) * b (y - x) (y - x) := by
    have h1 : bilinQuadratic q₀ ℓ b y = bilinQuadratic q₀ ℓ b (x + (y - x)) := by
      rw [add_sub_cancel]
    rw [h1, bilinQuadratic_add q₀ ℓ hb x (y - x), add_apply]; ring
  rw [hdiff]
  have hnorm : ‖(1 / 2 : ℝ) * b (y - x) (y - x)‖ ≤ (1 / 2 : ℝ) * ‖b‖ * ‖y - x‖ * ‖y - x‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hbh : |b (y - x) (y - x)| ≤ ‖b‖ * ‖y - x‖ * ‖y - x‖ := by
      simpa [Real.norm_eq_abs, mul_assoc] using b.le_opNorm₂ (y - x) (y - x)
    nlinarith
  have hmul : (1 / 2 : ℝ) * ‖b‖ * ‖y - x‖ ≤ c := by
    have h1 : ‖b‖ * ‖y - x‖ ≤ (‖b‖ + 1) * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 : (‖b‖ + 1) * ‖y - x‖ ≤ 2 * c :=
      (mul_le_mul_of_nonneg_left hy.le hden.le).trans_eq (mul_div_cancel₀ _ hden.ne')
    linarith
  calc ‖(1 / 2 : ℝ) * b (y - x) (y - x)‖
      ≤ ((1 / 2 : ℝ) * ‖b‖ * ‖y - x‖) * ‖y - x‖ := by simpa [mul_assoc] using hnorm
    _ ≤ c * ‖y - x‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)

/-- First-order constrained optimality characterization on an affine subspace `x₀ + V` at a
feasible point `xStar` (`xStar - x₀ ∈ V`), when `b` is symmetric and PSD on `V`. -/
theorem isMinOn_bilinQuadratic_affine_iff (q₀ : ℝ) (ℓ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u)
    {V : Submodule ℝ X} (hpsd : ∀ v ∈ V, 0 ≤ b v v) {x₀ xStar : X}
    (hx : xStar - x₀ ∈ V) :
    IsMinOn (bilinQuadratic q₀ ℓ b) {x | x - x₀ ∈ V} xStar ↔ ∀ v ∈ V, ℓ v + b xStar v = 0 := by
  refine ⟨fun hmin ↦ ?_, fun hstat x hx' ↦ ?_⟩
  · have hnonneg : ∀ v ∈ V, 0 ≤ ℓ v + b xStar v := by
      intro v hv
      have hpos : ∀ t : ℝ, 0 ≤ t * (ℓ v + b xStar v) + (1 / 2 : ℝ) * t ^ 2 * b v v := fun t ↦ by
        have hmem : xStar + t • v ∈ {x | x - x₀ ∈ V} := by
          change (xStar + t • v) - x₀ ∈ V
          rw [show xStar + t • v - x₀ = (xStar - x₀) + t • v by abel]
          exact V.add_mem hx (V.smul_mem t hv)
        have hle : bilinQuadratic q₀ ℓ b xStar ≤ bilinQuadratic q₀ ℓ b (xStar + t • v) := hmin hmem
        rw [bilinQuadratic_add q₀ ℓ hb xStar (t • v)] at hle
        simp only [map_smul, smul_eq_mul, smul_apply] at hle; linarith
      by_contra hneg; push Not at hneg
      rcases eq_or_lt_of_le (hpsd v hv) with hb0 | hbpos
      · have := hpos 1; rw [← hb0] at this; linarith
      · have ht := hpos (-(ℓ v + b xStar v) / b v v)
        have hcalc : (-(ℓ v + b xStar v) / b v v) * (ℓ v + b xStar v) +
            (1 / 2 : ℝ) * (-(ℓ v + b xStar v) / b v v) ^ 2 * b v v =
            -((ℓ v + b xStar v) ^ 2) / (2 * b v v) := by field_simp [hbpos.ne']; ring
        have hlt : -((ℓ v + b xStar v) ^ 2) / (2 * b v v) < 0 :=
          div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hneg.ne)) (by linarith)
        linarith
    intro v hv; have h1 := hnonneg v hv
    have h2 : 0 ≤ ℓ (-v) + b xStar (-v) := hnonneg (-v) (V.neg_mem hv)
    simp only [map_neg] at h2; linarith
  · have hx'_mem : x - xStar ∈ V := by
      rw [show x - xStar = (x - x₀) - (xStar - x₀) by abel]; exact V.sub_mem hx' hx
    change bilinQuadratic q₀ ℓ b xStar ≤ bilinQuadratic q₀ ℓ b x
    rw [show x = xStar + (x - xStar) by abel, bilinQuadratic_add q₀ ℓ hb xStar (x - xStar),
      hstat (x - xStar) hx'_mem, add_zero]
    linarith [hpsd (x - xStar) hx'_mem]

/-- Joint feasibility and optimality characterization on `x₀ + V` for
`bilinQuadratic q₀ ℓ b`. -/
theorem mem_and_isMinOn_bilinQuadratic_affine_iff (q₀ : ℝ) (ℓ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u)
    {V : Submodule ℝ X} (hpsd : ∀ v ∈ V, 0 ≤ b v v) (x₀ xStar : X) :
    (xStar - x₀ ∈ V ∧ IsMinOn (bilinQuadratic q₀ ℓ b) {x | x - x₀ ∈ V} xStar) ↔
      (xStar - x₀ ∈ V ∧ ∀ v ∈ V, ℓ v + b xStar v = 0) :=
  ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, (isMinOn_bilinQuadratic_affine_iff q₀ ℓ hb hpsd hx).mp hmin⟩,
   fun ⟨hx, hstat⟩ ↦ ⟨hx, (isMinOn_bilinQuadratic_affine_iff q₀ ℓ hb hpsd hx).mpr hstat⟩⟩

/-- Annihilator formulation of constrained affine optimality: at a feasible point `xStar`,
`IsMinOn (bilinQuadratic q₀ ℓ b) {x | x - x₀ ∈ V} xStar` holds iff `ℓ + b xStar` lies in
`V.orthogonalBilin (topDualPairing ℝ X).flip`. -/
theorem isMinOn_bilinQuadratic_affine_iff_mem_orthogonal (q₀ : ℝ) (ℓ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u)
    {V : Submodule ℝ X} (hpsd : ∀ v ∈ V, 0 ≤ b v v) {x₀ xStar : X}
    (hx : xStar - x₀ ∈ V) :
    IsMinOn (bilinQuadratic q₀ ℓ b) {x | x - x₀ ∈ V} xStar ↔
      ℓ + b xStar ∈ V.orthogonalBilin (topDualPairing ℝ X).flip := by
  rw [isMinOn_bilinQuadratic_affine_iff q₀ ℓ hb hpsd hx, Submodule.mem_orthogonalBilin]
  simp [LinearMap.flip_apply, topDualPairing_apply]

/-- Adding any Lagrange multiplier `lam ∈ V.orthogonalBilin (topDualPairing ℝ X).flip` to `ℓ`
preserves constrained minimizers on `{x | x - x₀ ∈ V}`. -/
theorem isMinOn_bilinQuadratic_add_annihilator_iff (q₀ : ℝ) (ℓ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) {V : Submodule ℝ X}
    {lam : StrongDual ℝ X} (hlam : lam ∈ V.orthogonalBilin (topDualPairing ℝ X).flip)
    {x₀ xStar : X} (hx : xStar - x₀ ∈ V) :
    IsMinOn (bilinQuadratic q₀ (ℓ + lam) b) {x | x - x₀ ∈ V} xStar ↔
      IsMinOn (bilinQuadratic q₀ ℓ b) {x | x - x₀ ∈ V} xStar := by
  have hlam_eq : ∀ x, x - x₀ ∈ V → lam x = lam xStar := fun x hx' ↦ by
    have hdiff : x - xStar ∈ V := by
      rw [show x - xStar = (x - x₀) - (xStar - x₀) by abel]; exact V.sub_mem hx' hx
    have h0 : lam (x - xStar) = 0 := by
      simpa [LinearMap.flip_apply, topDualPairing_apply] using hlam (x - xStar) hdiff
    rwa [map_sub, sub_eq_zero] at h0
  constructor <;> intro hmin x hx'
  · have hle := hmin hx'
    change bilinQuadratic q₀ (ℓ + lam) b xStar ≤ bilinQuadratic q₀ (ℓ + lam) b x at hle
    change bilinQuadratic q₀ ℓ b xStar ≤ bilinQuadratic q₀ ℓ b x
    simp only [bilinQuadratic_def, add_apply] at hle ⊢; rw [hlam_eq x hx'] at hle; linarith
  · have hle := hmin hx'
    change bilinQuadratic q₀ ℓ b xStar ≤ bilinQuadratic q₀ ℓ b x at hle
    change bilinQuadratic q₀ (ℓ + lam) b xStar ≤ bilinQuadratic q₀ (ℓ + lam) b x
    simp only [bilinQuadratic_def, add_apply] at hle ⊢; rw [hlam_eq x hx']; linarith

end BilinearQuadratic

section BilinearExistence

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Existence and uniqueness of the constrained minimizer of `bilinQuadratic q₀ ℓ b` on
`{x | x - x₀ ∈ V}` for a closed subspace `V ≤ X` on which symmetric `b` is coercive. -/
theorem existsUnique_isMinOn_bilinQuadratic_affine (q₀ : ℝ) (ℓ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u)
    {V : Submodule ℝ X} (hV : IsClosed (V : Set X))
    (hbV : IsCoercive (b.bilinearComp V.subtypeL V.subtypeL)) (x₀ : X) :
    ∃! xStar : X,
      xStar - x₀ ∈ V ∧ IsMinOn (bilinQuadratic q₀ ℓ b) {x | x - x₀ ∈ V} xStar := by
  have hcomplete : CompleteSpace V := hV.completeSpace_coe
  let bV : V →L[ℝ] V →L[ℝ] ℝ := b.bilinearComp V.subtypeL V.subtypeL
  have hpsd : ∀ v ∈ V, 0 ≤ b v v := fun v hv ↦ by
    simpa [bV, ContinuousLinearMap.bilinearComp_apply] using hbV.apply_self_nonneg ⟨v, hv⟩
  let rhs : StrongDual ℝ V := -((ℓ + b x₀).comp V.subtypeL)
  obtain ⟨vStar, hvStar, hv_uniq⟩ := hbV.existsUnique_forall_eq rhs
  refine ⟨x₀ + vStar, ?_, ?_⟩
  · have hx_mem : (x₀ + (vStar : X)) - x₀ ∈ V := by simp [add_sub_cancel_left]
    refine ⟨hx_mem, (isMinOn_bilinQuadratic_affine_iff q₀ ℓ hb hpsd hx_mem).mpr fun v hv ↦ ?_⟩
    have hveq := hvStar ⟨v, hv⟩
    simp only [rhs, ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, neg_apply, ContinuousLinearMap.comp_apply, add_apply] at hveq
    rw [map_add, add_apply]; linarith
  · rintro y ⟨hy_mem, hy_min⟩
    have hy_stat := (isMinOn_bilinQuadratic_affine_iff q₀ ℓ hb hpsd hy_mem).mp hy_min
    let dy : V := ⟨y - x₀, hy_mem⟩
    have hdy : ∀ v : V, bV dy v = rhs v := fun v ↦ by
      have hst := hy_stat v v.property
      simp only [bV, rhs, ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, neg_apply, ContinuousLinearMap.comp_apply, add_apply, dy]
      rw [show y = x₀ + (y - x₀) by abel, map_add, add_apply] at hst; linarith
    have hval : y - x₀ = (vStar : X) := congrArg Subtype.val (hv_uniq dy hdy)
    calc y = x₀ + (y - x₀) := by abel
      _ = x₀ + (vStar : X) := by rw [hval]

end BilinearExistence

section ProjectionAndDualProj

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Continuous idempotent projections, annihilators, and dual projection -/

/-- The range of a continuous idempotent projection `P : X →L[ℝ] X` (`P.comp P = P`) is closed. -/
theorem isClosed_range_of_proj {P : X →L[ℝ] X} (hP : P.comp P = P) :
    IsClosed ((LinearMap.range P.toLinearMap : Submodule ℝ X) : Set X) := by
  have hEq : (LinearMap.range P.toLinearMap : Submodule ℝ X) =
      LinearMap.ker (ContinuousLinearMap.id ℝ X - P).toLinearMap := by
    ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
      sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    exact ⟨fun ⟨u, hu⟩ ↦ by simpa [← hu] using (DFunLike.congr_fun hP u).symm,
      fun hx ↦ ⟨x, hx.symm⟩⟩
  rw [hEq]; exact ContinuousLinearMap.isClosed_ker (ContinuousLinearMap.id ℝ X - P)

/-- The kernel of the Banach transpose `P.precomp ℝ` equals the annihilator of `range P`. -/
theorem ker_precomp_proj_eq_orthogonal_range (P : X →L[ℝ] X) :
    LinearMap.ker (P.precomp ℝ : StrongDual ℝ X →L[ℝ] StrongDual ℝ X).toLinearMap =
      (LinearMap.range P.toLinearMap).orthogonalBilin (topDualPairing ℝ X).flip :=
  ContinuousLinearMap.ker_precomp_eq_orthogonalBilin_range P

/-- For any continuous idempotent projection `P : X →L[ℝ] X`, the range of `P.precomp ℝ` equals
the annihilator of `ker P`. -/
theorem range_precomp_proj_eq_orthogonal_ker {P : X →L[ℝ] X} (hP : P.comp P = P) :
    LinearMap.range (P.precomp ℝ : StrongDual ℝ X →L[ℝ] StrongDual ℝ X).toLinearMap =
      (LinearMap.ker P.toLinearMap).orthogonalBilin (topDualPairing ℝ X).flip := by
  refine le_antisymm (ContinuousLinearMap.range_precomp_le_orthogonalBilin_ker P) fun f hf ↦ ?_
  refine ⟨f, ContinuousLinearMap.ext fun x ↦ ?_⟩
  have hxker : x - P x ∈ LinearMap.ker P.toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
      ← ContinuousLinearMap.comp_apply, hP, sub_self]
  have h0 : f (x - P x) = 0 := by
    simpa [LinearMap.flip_apply, topDualPairing_apply] using hf (x - P x) hxker
  rw [map_sub, sub_eq_zero] at h0
  simpa using h0.symm

/-- The dual projection multiplier update `dualProj P φ = P.precomp ℝ φ - φ`. -/
noncomputable def dualProj (P : X →L[ℝ] X) (φ : StrongDual ℝ X) : StrongDual ℝ X :=
  P.precomp ℝ φ - φ

/-- Definitional unfolding of `dualProj`. -/
theorem dualProj_def (P : X →L[ℝ] X) (φ : StrongDual ℝ X) :
    dualProj P φ = P.precomp ℝ φ - φ := rfl

@[simp, grind =] theorem dualProj_apply (P : X →L[ℝ] X) (φ : StrongDual ℝ X) (x : X) :
    dualProj P φ x = φ (P x) - φ x := rfl

/-- For an idempotent projection `P`, `dualProj P φ` annihilates `range P`. -/
theorem dualProj_mem_annihilator_range {P : X →L[ℝ] X} (hP : P.comp P = P) (φ : StrongDual ℝ X) :
    dualProj P φ ∈ (LinearMap.range P.toLinearMap).orthogonalBilin (topDualPairing ℝ X).flip := by
  rw [Submodule.mem_orthogonalBilin]; rintro v ⟨u, rfl⟩
  have hPu : P (P u) = P u := DFunLike.congr_fun hP u
  simp [LinearMap.flip_apply, topDualPairing_apply, dualProj_apply, hPu]

/-- Adding `dualProj P φ` to `φ` recovers `P.precomp ℝ φ`. -/
theorem add_dualProj_eq_precomp (P : X →L[ℝ] X) (φ : StrongDual ℝ X) :
    φ + dualProj P φ = P.precomp ℝ φ := by ext x; simp [dualProj_apply]

/-- Adding `dualProj P φ` to `φ` eliminates the action on `ker P`. -/
theorem add_dualProj_mem_annihilator_ker (P : X →L[ℝ] X) (φ : StrongDual ℝ X) :
    φ + dualProj P φ ∈
      (LinearMap.ker P.toLinearMap).orthogonalBilin (topDualPairing ℝ X).flip := by
  rw [add_dualProj_eq_precomp, Submodule.mem_orthogonalBilin]; intro w hw
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
  simp [LinearMap.flip_apply, topDualPairing_apply, hw]

end ProjectionAndDualProj

section QuotientSliceBase

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Spanning criterion and coset slices -/

/-- For an idempotent projection `P`, `range P ≤ ker P ⊔ Vt` implies `ker P ⊔ Vt = ⊤`. -/
theorem sup_eq_top_of_range_proj_le {P : X →L[ℝ] X} (hP : P.comp P = P) {Vt : Submodule ℝ X}
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt) :
    LinearMap.ker P.toLinearMap ⊔ Vt = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hker : x - P x ∈ LinearMap.ker P.toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
      ← ContinuousLinearMap.comp_apply, hP, sub_self]
  rw [← sub_add_cancel x (P x)]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hker) (hsub ⟨x, rfl⟩)

/-- The coset slice `{w ∈ Vt | W.mkQ w = W.mkQ v}` intersecting `[v]` in `X ⧸ W` with `Vt`. -/
def quotientSlice (W Vt : Submodule ℝ X) (v : X) : Set X := {w ∈ Vt | W.mkQ w = W.mkQ v}

/-- Definitional unfolding of `quotientSlice`. -/
theorem quotientSlice_def (W Vt : Submodule ℝ X) (v : X) :
    quotientSlice W Vt v = {w ∈ Vt | W.mkQ w = W.mkQ v} := rfl

@[simp, grind =] theorem mem_quotientSlice_iff (W Vt : Submodule ℝ X) (v w : X) :
    w ∈ quotientSlice W Vt v ↔ w ∈ Vt ∧ W.mkQ w = W.mkQ v := Iff.rfl

/-- Under `W ⊔ Vt = ⊤`, every coset slice `quotientSlice W Vt v` is nonempty. -/
theorem quotientSlice_nonempty {W Vt : Submodule ℝ X} (hspan : W ⊔ Vt = ⊤) (v : X) :
    (quotientSlice W Vt v).Nonempty := by
  have hv : v ∈ W ⊔ Vt := hspan.symm ▸ Submodule.mem_top
  obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp hv
  refine ⟨u, hu, ?_⟩
  have hu_eq : u = v - w := by rw [← hwu]; abel
  rw [hu_eq, map_sub]
  simp only [W.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw, sub_zero]

end QuotientSliceBase

section QuotientSurrogate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-! ### Quotient surrogate form and minimal coset representative -/

/-- The unique `bt`-minimal representative map `(X ⧸ W) →L[ℝ] X` sending each coset `q : X ⧸ W`
to the unique element `r ∈ [q] ∩ Vt` satisfying `∀ u ∈ W ⊓ Vt, bt r u = 0`. -/
noncomputable def quotientRep (W Vt : Submodule ℝ X) (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) :
    (X ⧸ W) →L[ℝ] X :=
  have : IsClosed (W : Set X) := hW
  let I : Submodule ℝ X := W ⊓ Vt
  have hI : IsClosed (I : Set X) := hW.inter hVt
  have hIComp : CompleteSpace I := hI.completeSpace_coe
  let incl : I →L[ℝ] Vt := I.subtypeL.codRestrict Vt (fun u ↦ u.property.2)
  let btI : I →L[ℝ] I →L[ℝ] ℝ := bt.bilinearComp I.subtypeL I.subtypeL
  have hbtI : IsCoercive btI :=
    ⟨hbt.choose, hbt.choose_spec.1, fun u ↦ hbt.choose_spec.2 ⟨u, u.property.2⟩⟩
  let projK : Vt →L[ℝ] Vt :=
    incl.comp (hbtI.solutionOfFunctional.comp ((I.subtypeL.precomp ℝ).comp (bt.comp Vt.subtypeL)))
  let liftV : Vt →L[ℝ] Vt := ContinuousLinearMap.id ℝ Vt - projK
  let K : Submodule ℝ Vt := I.comap Vt.subtype
  have : IsClosed (K : Set Vt) := (hW.inter hVt).preimage Vt.subtypeL.continuous
  have hker_liftV : K ≤ liftV.ker := fun u hu ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hsol : (⟨u, hu⟩ : I) =
        hbtI.solutionOfFunctional ((I.subtypeL.precomp ℝ) (bt (u : X))) :=
      hbtI.eq_solutionOfFunctional (fun _ ↦ rfl)
    have hproj : projK u = u := Subtype.ext (congrArg (fun k : I ↦ (k : X)) hsol).symm
    simp [liftV, hproj]
  let φ : (Vt ⧸ K) →L[ℝ] (X ⧸ W) :=
    K.liftQL (W.mkQL.comp Vt.subtypeL) (fun u hu ↦ by
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        Submodule.mkQL_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
      exact (Submodule.Quotient.mk_eq_zero W).mpr ((Submodule.mem_comap.mp hu).1))
  have hker_φ : φ.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]; intro a b hab
    obtain ⟨u, rfl⟩ := K.mkQ_surjective a; obtain ⟨v, rfl⟩ := K.mkQ_surjective b
    have hmk : W.mkQ ((u - v : Vt) : X) = 0 := by
      simpa [φ, Submodule.liftQL_apply] using (by rw [map_sub]; exact sub_eq_zero.mpr hab :
        φ (K.mkQ (u - v)) = 0)
    have hmkK : K.mkQ (u - v) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr
      (Submodule.mem_comap.mpr ⟨(Submodule.Quotient.mk_eq_zero W).mp hmk, (u - v).property⟩)
    rwa [map_sub, sub_eq_zero] at hmkK
  have hrange_φ : φ.range = ⊤ := by
    rw [eq_top_iff]; intro q _; obtain ⟨v, rfl⟩ := W.mkQ_surjective q
    obtain ⟨w, hwVt, hwmk⟩ := quotientSlice_nonempty hspan v
    exact ⟨K.mkQ ⟨w, hwVt⟩, by simpa [φ, Submodule.liftQL_apply] using hwmk⟩
  let e : (Vt ⧸ K) ≃L[ℝ] (X ⧸ W) := ContinuousLinearEquiv.ofBijective φ hker_φ hrange_φ
  Vt.subtypeL.comp ((K.liftQL liftV hker_liftV).comp e.symm.toContinuousLinearMap)

private lemma quotientRep_spec (W Vt : Submodule ℝ X) (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (q : X ⧸ W) :
    quotientRep W Vt bt hW hVt hspan hbt q ∈ Vt ∧
      W.mkQ (quotientRep W Vt bt hW hVt hspan hbt q) = q ∧
      ∀ u ∈ W ⊓ Vt, bt (quotientRep W Vt bt hW hVt hspan hbt q) u = 0 := by
  have : IsClosed (W : Set X) := hW
  let I : Submodule ℝ X := W ⊓ Vt
  have hI : IsClosed (I : Set X) := hW.inter hVt
  have hIComp : CompleteSpace I := hI.completeSpace_coe
  let incl : I →L[ℝ] Vt := I.subtypeL.codRestrict Vt (fun u ↦ u.property.2)
  let btI : I →L[ℝ] I →L[ℝ] ℝ := bt.bilinearComp I.subtypeL I.subtypeL
  have hbtI : IsCoercive btI :=
    ⟨hbt.choose, hbt.choose_spec.1, fun u ↦ hbt.choose_spec.2 ⟨u, u.property.2⟩⟩
  let projK : Vt →L[ℝ] Vt :=
    incl.comp (hbtI.solutionOfFunctional.comp ((I.subtypeL.precomp ℝ).comp (bt.comp Vt.subtypeL)))
  let liftV : Vt →L[ℝ] Vt := ContinuousLinearMap.id ℝ Vt - projK
  let K : Submodule ℝ Vt := I.comap Vt.subtype
  have : IsClosed (K : Set Vt) := (hW.inter hVt).preimage Vt.subtypeL.continuous
  have hker_liftV : K ≤ liftV.ker := fun u hu ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hsol : (⟨u, hu⟩ : I) =
        hbtI.solutionOfFunctional ((I.subtypeL.precomp ℝ) (bt (u : X))) :=
      hbtI.eq_solutionOfFunctional (fun _ ↦ rfl)
    have hproj : projK u = u := Subtype.ext (congrArg (fun k : I ↦ (k : X)) hsol).symm
    simp [liftV, hproj]
  let φ : (Vt ⧸ K) →L[ℝ] (X ⧸ W) :=
    K.liftQL (W.mkQL.comp Vt.subtypeL) (fun u hu ↦ by
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        Submodule.mkQL_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
      exact (Submodule.Quotient.mk_eq_zero W).mpr ((Submodule.mem_comap.mp hu).1))
  have hker_φ : φ.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]; intro a b hab
    obtain ⟨u, rfl⟩ := K.mkQ_surjective a; obtain ⟨v, rfl⟩ := K.mkQ_surjective b
    have hmk : W.mkQ ((u - v : Vt) : X) = 0 := by
      simpa [φ, Submodule.liftQL_apply] using (by rw [map_sub]; exact sub_eq_zero.mpr hab :
        φ (K.mkQ (u - v)) = 0)
    have hmkK : K.mkQ (u - v) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr
      (Submodule.mem_comap.mpr ⟨(Submodule.Quotient.mk_eq_zero W).mp hmk, (u - v).property⟩)
    rwa [map_sub, sub_eq_zero] at hmkK
  have hrange_φ : φ.range = ⊤ := by
    rw [eq_top_iff]; intro q' _; obtain ⟨v, rfl⟩ := W.mkQ_surjective q'
    obtain ⟨w, hwVt, hwmk⟩ := quotientSlice_nonempty hspan v
    exact ⟨K.mkQ ⟨w, hwVt⟩, by simpa [φ, Submodule.liftQL_apply] using hwmk⟩
  let e : (Vt ⧸ K) ≃L[ℝ] (X ⧸ W) := ContinuousLinearEquiv.ofBijective φ hker_φ hrange_φ
  have hrep_def : quotientRep W Vt bt hW hVt hspan hbt q =
      Vt.subtypeL ((K.liftQL liftV hker_liftV) (e.symm q)) := rfl
  obtain ⟨v, hv⟩ := K.mkQ_surjective (e.symm q)
  have hrep_eq : quotientRep W Vt bt hW hVt hspan hbt q = ((liftV v : Vt) : X) := by
    rw [hrep_def, ← hv, Submodule.liftQL_apply]; rfl
  refine ⟨by rw [hrep_def]; exact SetLike.coe_mem _, ?_, ?_⟩
  · have hq : φ (K.mkQ v) = q :=
      (hv ▸ ContinuousLinearEquiv.apply_symm_apply e q : e (K.mkQ v) = q)
    have hmk : W.mkQ (v : X) = q := by simpa [φ, Submodule.liftQL_apply] using hq
    rw [hrep_eq]
    have hmemW : ((v : X) - ((liftV v : Vt) : X)) ∈ W := by
      rw [← Submodule.coe_sub, show v - liftV v = projK v by simp [liftV]]
      exact (SetLike.coe_mem (hbtI.solutionOfFunctional
        ((I.subtypeL.precomp ℝ) (bt (v : X))))).1
    have hmk_diff : W.mkQ ((v : X) - ((liftV v : Vt) : X)) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr hmemW
    rw [map_sub, sub_eq_zero] at hmk_diff; exact hmk_diff.symm.trans hmk
  · intro u hu; rw [hrep_eq]
    let uI : I := ⟨u, hu⟩
    have h1 : bt ((v : Vt) : X) u =
        btI (hbtI.solutionOfFunctional ((I.subtypeL.precomp ℝ) (bt (v : X)))) uI :=
      (hbtI.apply_solutionOfFunctional_eq ((I.subtypeL.precomp ℝ) (bt (v : X))) uI).symm
    have h2 : bt ((projK v : Vt) : X) u =
        btI (hbtI.solutionOfFunctional ((I.subtypeL.precomp ℝ) (bt (v : X)))) uI := rfl
    change bt (((v - projK v : Vt) : X)) u = 0
    rw [Submodule.coe_sub, map_sub, sub_apply, h1, h2, sub_self]

/-- Every value of `quotientRep` lies in the surrogate subspace `Vt`. -/
theorem quotientRep_mem (W Vt : Submodule ℝ X) (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (q : X ⧸ W) :
    quotientRep W Vt bt hW hVt hspan hbt q ∈ Vt :=
  (quotientRep_spec W Vt bt hW hVt hspan hbt q).1

/-- `quotientRep` is a right inverse to the quotient map `W.mkQ`. -/
theorem mkQ_quotientRep (W Vt : Submodule ℝ X) (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (q : X ⧸ W) :
    W.mkQ (quotientRep W Vt bt hW hVt hspan hbt q) = q :=
  (quotientRep_spec W Vt bt hW hVt hspan hbt q).2.1

/-- Simp-normal quotient projection identity for `quotientRep`. -/
@[simp, grind =]
theorem mk_quotientRep (W Vt : Submodule ℝ X) (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (q : X ⧸ W) :
    (Submodule.Quotient.mk (quotientRep W Vt bt hW hVt hspan hbt q) : X ⧸ W) = q := by
  simpa [Submodule.mkQ_apply] using mkQ_quotientRep W Vt bt hW hVt hspan hbt q

/-- `quotientRep` is `bt`-orthogonal to `W ⊓ Vt`. -/
theorem quotientRep_orth (W Vt : Submodule ℝ X) (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (q : X ⧸ W)
    {u : X} (hu : u ∈ W ⊓ Vt) :
    bt (quotientRep W Vt bt hW hVt hspan hbt q) u = 0 :=
  (quotientRep_spec W Vt bt hW hVt hspan hbt q).2.2 u hu

/-- Minimality of `quotientRep` on the coset slice `quotientSlice W Vt v`. -/
theorem isMinOn_quotientRep (W Vt : Submodule ℝ X) {bt : X →L[ℝ] X →L[ℝ] ℝ}
    (hbt_symm : ∀ u v : X, bt u v = bt v u)
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (v : X) :
    IsMinOn (fun w : X ↦ bt w w) (quotientSlice W Vt v)
      (quotientRep W Vt bt hW hVt hspan hbt (W.mkQ v)) := by
  intro w hw
  set r := quotientRep W Vt bt hW hVt hspan hbt (W.mkQ v)
  have hr_mem : r ∈ Vt := quotientRep_mem W Vt bt hW hVt hspan hbt (W.mkQ v)
  have hr_mkQ : W.mkQ r = W.mkQ v := mkQ_quotientRep W Vt bt hW hVt hspan hbt (W.mkQ v)
  have hdiff_mem : w - r ∈ W ⊓ Vt := by
    refine ⟨(Submodule.Quotient.mk_eq_zero W).mp ?_, Vt.sub_mem hw.1 hr_mem⟩
    rw [← W.mkQ_apply, map_sub, hw.2, hr_mkQ, sub_self]
  have horth : bt r (w - r) = 0 :=
    quotientRep_orth W Vt bt hW hVt hspan hbt (W.mkQ v) hdiff_mem
  have hpsd : 0 ≤ bt (w - r) (w - r) := by
    simpa [ContinuousLinearMap.bilinearComp_apply] using hbt.apply_self_nonneg ⟨w - r, hdiff_mem.2⟩
  change bt r r ≤ bt w w
  calc bt r r ≤ bt r r + 2 * bt r (w - r) + bt (w - r) (w - r) := by linarith
    _ = bt (r + (w - r)) (r + (w - r)) := by
        simp only [map_add, add_apply, hbt_symm (w - r) r]; ring
    _ = bt w w := by rw [add_sub_cancel]

/-- Uniqueness of the `bt`-orthogonal representative in `[q] ∩ Vt`. -/
theorem eq_quotientRep_of_orth (W Vt : Submodule ℝ X) {bt : X →L[ℝ] X →L[ℝ] ℝ}
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) {q : X ⧸ W} {w : X}
    (hwVt : w ∈ Vt) (hwq : W.mkQ w = q) (horth : ∀ u ∈ W ⊓ Vt, bt w u = 0) :
    w = quotientRep W Vt bt hW hVt hspan hbt q := by
  set r := quotientRep W Vt bt hW hVt hspan hbt q
  have hr_mem : r ∈ Vt := quotientRep_mem W Vt bt hW hVt hspan hbt q
  have hr_mkQ : W.mkQ r = q := mkQ_quotientRep W Vt bt hW hVt hspan hbt q
  have hdiff : w - r ∈ W ⊓ Vt := by
    refine ⟨(Submodule.Quotient.mk_eq_zero W).mp ?_, Vt.sub_mem hwVt hr_mem⟩
    rw [← W.mkQ_apply, map_sub, hwq, hr_mkQ, sub_self]
  have h0 : bt (w - r) (w - r) = 0 := by
    have hsub : bt (w - r) = bt w - bt r := map_sub bt w r
    rw [hsub, sub_apply, horth _ hdiff, quotientRep_orth W Vt bt hW hVt hspan hbt q hdiff, sub_zero]
  have hnorm : hbt.choose * ‖w - r‖ * ‖w - r‖ ≤ 0 :=
    (hbt.choose_spec.2 ⟨w - r, hdiff.2⟩).trans_eq (by
      simpa [ContinuousLinearMap.bilinearComp_apply] using h0)
  have hC := hbt.choose_spec.1
  have hsq : ‖w - r‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- The quotient surrogate bilinear form `(q₁, q₂) ↦ bt (quotientRep q₁) (quotientRep q₂)`. -/
noncomputable def quotientSurrogateForm (W Vt : Submodule ℝ X) (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) :
    (X ⧸ W) →L[ℝ] (X ⧸ W) →L[ℝ] ℝ :=
  let R := quotientRep W Vt bt hW hVt hspan hbt
  bt.bilinearComp R R

/-- Definitional unfolding of `quotientSurrogateForm`. -/
theorem quotientSurrogateForm_def (W Vt : Submodule ℝ X) (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) :
    quotientSurrogateForm W Vt bt hW hVt hspan hbt =
      bt.bilinearComp (quotientRep W Vt bt hW hVt hspan hbt)
        (quotientRep W Vt bt hW hVt hspan hbt) := rfl

@[simp, grind =]
theorem quotientSurrogateForm_apply (W Vt : Submodule ℝ X) (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (q₁ q₂ : X ⧸ W) :
    quotientSurrogateForm W Vt bt hW hVt hspan hbt q₁ q₂ =
      bt (quotientRep W Vt bt hW hVt hspan hbt q₁)
        (quotientRep W Vt bt hW hVt hspan hbt q₂) := rfl

/-- Symmetry of `quotientSurrogateForm` when `bt` is symmetric. -/
theorem quotientSurrogateForm_symm (W Vt : Submodule ℝ X) {bt : X →L[ℝ] X →L[ℝ] ℝ}
    (hbt_symm : ∀ u v : X, bt u v = bt v u)
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (q₁ q₂ : X ⧸ W) :
    quotientSurrogateForm W Vt bt hW hVt hspan hbt q₁ q₂ =
      quotientSurrogateForm W Vt bt hW hVt hspan hbt q₂ q₁ := hbt_symm _ _

/-- Exact variational characterization:
`quotientSurrogateForm W Vt bt ... (W.mkQ v) (W.mkQ v) = inf_{w ∈ [v] ∩ Vt} bt w w`. -/
theorem quotientSurrogateForm_self_eq_sInf (W Vt : Submodule ℝ X) {bt : X →L[ℝ] X →L[ℝ] ℝ}
    (hbt_symm : ∀ u v : X, bt u v = bt v u)
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (v : X) :
    quotientSurrogateForm W Vt bt hW hVt hspan hbt (W.mkQ v) (W.mkQ v) =
      sInf ((fun w : X ↦ bt w w) '' quotientSlice W Vt v) := by
  set r := quotientRep W Vt bt hW hVt hspan hbt (W.mkQ v)
  have hr_slice : r ∈ quotientSlice W Vt v :=
    ⟨quotientRep_mem W Vt bt hW hVt hspan hbt (W.mkQ v),
     mkQ_quotientRep W Vt bt hW hVt hspan hbt (W.mkQ v)⟩
  have hmin := isMinOn_quotientRep W Vt hbt_symm hW hVt hspan hbt v
  apply le_antisymm
  · refine le_csInf ⟨bt r r, r, hr_slice, rfl⟩ ?_; rintro y ⟨w, hw, rfl⟩; exact hmin hw
  · exact csInf_le ⟨bt r r, by rintro y ⟨w, hw, rfl⟩; exact hmin hw⟩ ⟨r, hr_slice, rfl⟩

/-- Coercivity of `quotientSurrogateForm` on `X ⧸ W`. -/
theorem isCoercive_quotientSurrogateForm (W Vt : Submodule ℝ X) (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hW : IsClosed (W : Set X)) (hVt : IsClosed (Vt : Set X)) (hspan : W ⊔ Vt = ⊤)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) :
    IsCoercive (quotientSurrogateForm W Vt bt hW hVt hspan hbt) := by
  refine ⟨hbt.choose, hbt.choose_spec.1, fun q ↦ ?_⟩
  set r := quotientRep W Vt bt hW hVt hspan hbt q
  have hnorm_le : ‖q‖ ≤ ‖r‖ := by
    rw [← mkQ_quotientRep W Vt bt hW hVt hspan hbt q]; exact Submodule.Quotient.norm_mk_le W r
  have hle_r := hbt.choose_spec.2 ⟨r, quotientRep_mem W Vt bt hW hVt hspan hbt q⟩
  have hC : 0 < hbt.choose := hbt.choose_spec.1
  calc hbt.choose * ‖q‖ * ‖q‖ ≤ hbt.choose * ‖r‖ * ‖r‖ := by gcongr
    _ ≤ bt r r := hle_r
    _ = quotientSurrogateForm W Vt bt hW hVt hspan hbt q q := rfl

end QuotientSurrogate

section BilinearCauchySchwarz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isCoercive_apply_pos {Bt : H →L[ℝ] H →L[ℝ] ℝ} (hBt : IsCoercive Bt)
    {u : H} (hu : u ≠ 0) : 0 < Bt u u := by
  have hC := hBt.choose_spec.1; have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  exact lt_of_lt_of_le (by positivity) (hBt.choose_spec.2 u)

private lemma cauchy_schwarz_of_symm_nonneg {Q : H →L[ℝ] H →L[ℝ] ℝ}
    (hQ_symm : ∀ u v : H, Q u v = Q v u) (hQ_nn : ∀ u : H, 0 ≤ Q u u) (u v : H) :
    Q u v ^ 2 ≤ Q u u * Q v v := by
  rcases eq_or_lt_of_le (hQ_nn v) with hvv0 | hvvpos
  · have hquad : ∀ t : ℝ, 0 ≤ Q u u + 2 * t * Q u v := fun t ↦ by
      have hnn := hQ_nn (u + t • v)
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hQ_symm v u, ← hvv0,
        mul_zero, add_zero] at hnn; linarith
    have h0 : Q u v = 0 := by
      by_contra hne
      have := hquad ((-Q u u - 1) / (2 * Q u v))
      have hcalc : Q u u + 2 * ((-Q u u - 1) / (2 * Q u v)) * Q u v = -1 := by
        field_simp [hne]; ring
      linarith
    rw [h0, ← hvv0]; simp
  · have hnn := hQ_nn (Q v v • u - Q u v • v)
    have hexp : Q (Q v v • u - Q u v • v) (Q v v • u - Q u v • v) =
        Q v v * (Q u u * Q v v - Q u v ^ 2) := by
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hQ_symm v u]; ring
    rw [hexp] at hnn; linarith [nonneg_of_mul_nonneg_right hnn hvvpos]

private lemma self_adjoint_quad_bound {Q : H →L[ℝ] H →L[ℝ] ℝ}
    (hQ_symm : ∀ u v : H, Q u v = Q v u) (hQ_nn : ∀ u : H, 0 ≤ Q u u)
    {T : H →L[ℝ] H} (hT_symm : ∀ u v : H, Q (T u) v = Q u (T v))
    {r : ℝ} (hr : 0 ≤ r) (hT : ∀ v : H, |Q (T v) v| ≤ r * Q v v) (u : H) :
    Q (T u) (T u) ≤ r ^ 2 * Q u u := by
  set w := T u
  rcases eq_or_lt_of_le (hQ_nn w) with hw0 | hwpos
  · rw [← hw0]; exact mul_nonneg (sq_nonneg r) (hQ_nn u)
  · rcases eq_or_lt_of_le (hQ_nn u) with hu0 | hupos
    · have hcs := cauchy_schwarz_of_symm_nonneg hQ_symm hQ_nn u (T w)
      rw [← hT_symm u w, ← hu0, zero_mul] at hcs
      linarith [sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))]
    · set α := Real.sqrt (Q w w); set β := Real.sqrt (Q u u)
      have hα2 : α ^ 2 = Q w w := Real.sq_sqrt hwpos.le
      have hβ2 : β ^ 2 = Q u u := Real.sq_sqrt hupos.le
      have hplus := (le_abs_self _).trans (hT (α • u + β • w))
      have hminus := (neg_le_abs _).trans (hT (α • u - β • w))
      have hlhs : Q (T (α • u + β • w)) (α • u + β • w) -
          Q (T (α • u - β • w)) (α • u - β • w) = 4 * α * β * Q w w := by
        simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
        have h1 : Q (T u) w = Q w w := rfl
        have h2 : Q (T w) u = Q w w := by rw [hT_symm, hQ_symm]
        rw [h1, h2]; ring
      have hrhs : r * Q (α • u + β • w) (α • u + β • w) +
          r * Q (α • u - β • w) (α • u - β • w) =
          2 * r * (α ^ 2 * Q u u + β ^ 2 * Q w w) := by
        simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
          hQ_symm w u]; ring
      have h1 : 4 * (α * β) * Q w w ≤ 2 * r * (α ^ 2 * Q u u + β ^ 2 * Q w w) := by linarith
      have h2 : α ^ 2 * Q u u + β ^ 2 * Q w w = 2 * (α ^ 2 * β ^ 2) := by
        rw [← hα2, ← hβ2]; ring
      have hcomb : 4 * (α * β) * Q w w ≤ 4 * (α * β) * (r * α * β) := by
        rw [h2] at h1; linarith
      have hαβpos : 0 < α * β := mul_pos (Real.sqrt_pos.mpr hwpos) (Real.sqrt_pos.mpr hupos)
      have hle : Q w w ≤ r * α * β := le_of_mul_le_mul_left hcomb (by positivity)
      have hsq_le : Q w w ^ 2 ≤ (r * α * β) ^ 2 := by nlinarith [hwpos.le, mul_nonneg hr hαβpos.le]
      have hsq_eq : (r * α * β) ^ 2 = r ^ 2 * Q w w * Q u u := by
        calc (r * α * β) ^ 2 = r ^ 2 * α ^ 2 * β ^ 2 := by ring
          _ = r ^ 2 * Q w w * Q u u := by rw [hα2, hβ2]
      rw [hsq_eq] at hsq_le; exact le_of_mul_le_mul_left (by nlinarith) hwpos

end BilinearCauchySchwarz

section KantorovichSteepest

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Infinite-dimensional Kantorovich steepest descent and consecutive step contraction -/

/-- The `Bt`-preconditioned gradient solving `∀ u, Bt (bilinGrad B Bt hBt e) u = B e u`. -/
noncomputable def bilinGrad (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt) (e : H) : H :=
  hBt.solutionOfFunctional (B e)

/-- Definitional unfolding of `bilinGrad`. -/
theorem bilinGrad_def (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt) (e : H) :
    bilinGrad B Bt hBt e = hBt.solutionOfFunctional (B e) := rfl

@[simp, grind =] theorem apply_bilinGrad (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt)
    (e u : H) : Bt (bilinGrad B Bt hBt e) u = B e u := hBt.apply_solutionOfFunctional_eq (B e) u

@[simp, grind =] theorem bilinGrad_zero (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt) :
    bilinGrad B Bt hBt 0 = 0 := by simp [bilinGrad_def]

@[simp, grind =] theorem bilinGrad_add (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt)
    (e₁ e₂ : H) :
    bilinGrad B Bt hBt (e₁ + e₂) = bilinGrad B Bt hBt e₁ + bilinGrad B Bt hBt e₂ := by
  simp [bilinGrad_def]

@[simp, grind =] theorem bilinGrad_neg (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt) (e : H) :
    bilinGrad B Bt hBt (-e) = -bilinGrad B Bt hBt e := by simp [bilinGrad_def]

@[simp, grind =] theorem bilinGrad_smul (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt)
    (c : ℝ) (e : H) : bilinGrad B Bt hBt (c • e) = c • bilinGrad B Bt hBt e := by
  simp [bilinGrad_def]

/-- Vanishing characterization of `bilinGrad` when `B` dominates a positive multiple of `Bt`. -/
theorem bilinGrad_eq_zero_iff {B Bt : H →L[ℝ] H →L[ℝ] ℝ} (hBt : IsCoercive Bt)
    {γ : ℝ} (hγ : 0 < γ) (hlow : ∀ u : H, γ * Bt u u ≤ B u u) (e : H) :
    bilinGrad B Bt hBt e = 0 ↔ e = 0 := by
  constructor
  · intro hg
    have hBee0 : B e e = 0 := by rw [← apply_bilinGrad B Bt hBt e e, hg, map_zero, zero_apply]
    have hBt_le : Bt e e ≤ 0 := by nlinarith [hlow e]
    have hnorm : hBt.choose * ‖e‖ * ‖e‖ ≤ 0 := (hBt.choose_spec.2 e).trans hBt_le
    have hC := hBt.choose_spec.1; have hsq : ‖e‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · rintro rfl; exact bilinGrad_zero B Bt hBt

/-- Guarded exact energy line-search step size for preconditioned steepest descent. -/
noncomputable def bilinLineStep (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt) (e : H) : ℝ := by
  classical
  exact if bilinGrad B Bt hBt e = 0 then 0
    else Bt (bilinGrad B Bt hBt e) (bilinGrad B Bt hBt e) /
      B (bilinGrad B Bt hBt e) (bilinGrad B Bt hBt e)

/-- Definitional unfolding of `bilinLineStep`. -/
theorem bilinLineStep_def (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt) (e : H) :
    bilinLineStep B Bt hBt e = by
      classical
      exact if bilinGrad B Bt hBt e = 0 then 0
        else Bt (bilinGrad B Bt hBt e) (bilinGrad B Bt hBt e) /
          B (bilinGrad B Bt hBt e) (bilinGrad B Bt hBt e) := rfl

/-- Nonnegativity of `bilinLineStep`. -/
theorem bilinLineStep_nonneg {B Bt : H →L[ℝ] H →L[ℝ] ℝ} (hBt : IsCoercive Bt)
    {γ : ℝ} (hγ : 0 < γ) (hlow : ∀ u : H, γ * Bt u u ≤ B u u) (e : H) :
    0 ≤ bilinLineStep B Bt hBt e := by
  rw [bilinLineStep_def]; split_ifs with hg
  · exact le_rfl
  · have hBt_nn := hBt.apply_self_nonneg (bilinGrad B Bt hBt e)
    have hB_nn : 0 ≤ B (bilinGrad B Bt hBt e) (bilinGrad B Bt hBt e) := by
      nlinarith [hlow (bilinGrad B Bt hBt e)]
    exact div_nonneg hBt_nn hB_nn

/-- One preconditioned steepest descent step `e - ω • bilinGrad B Bt hBt e`. -/
noncomputable def bilinSteepestNext (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt) (e : H) : H :=
  e - bilinLineStep B Bt hBt e • bilinGrad B Bt hBt e

/-- Definitional unfolding of `bilinSteepestNext`. -/
theorem bilinSteepestNext_def (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt) (e : H) :
    bilinSteepestNext B Bt hBt e = e - bilinLineStep B Bt hBt e • bilinGrad B Bt hBt e := rfl

/-- Iterated preconditioned steepest descent sequence starting at `e₀`. -/
noncomputable def bilinSteepestSeq (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt) (e₀ : H) :
    ℕ → H
  | 0 => e₀
  | k + 1 => bilinSteepestNext B Bt hBt (bilinSteepestSeq B Bt hBt e₀ k)

@[simp, grind =] theorem bilinSteepestSeq_zero (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt)
    (e₀ : H) : bilinSteepestSeq B Bt hBt e₀ 0 = e₀ := rfl

@[simp, grind =] theorem bilinSteepestSeq_succ (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt)
    (e₀ : H) (k : ℕ) :
    bilinSteepestSeq B Bt hBt e₀ (k + 1) =
      bilinSteepestNext B Bt hBt (bilinSteepestSeq B Bt hBt e₀ k) := rfl

/-- Exact energy orthogonality `B (bilinSteepestNext B Bt hBt e) (bilinGrad B Bt hBt e) = 0`. -/
theorem apply_bilinSteepestNext_bilinGrad {B Bt : H →L[ℝ] H →L[ℝ] ℝ} (hBt : IsCoercive Bt)
    {γ : ℝ} (hγ : 0 < γ) (hlow : ∀ u : H, γ * Bt u u ≤ B u u) (e : H) :
    B (bilinSteepestNext B Bt hBt e) (bilinGrad B Bt hBt e) = 0 := by
  set g := bilinGrad B Bt hBt e
  rw [bilinSteepestNext_def, bilinLineStep_def]; split_ifs with hg
  · simp [g, hg]
  · have hBt_pos : 0 < Bt g g := isCoercive_apply_pos hBt hg
    have hB_pos : 0 < B g g := lt_of_lt_of_le (mul_pos hγ hBt_pos) (hlow g)
    change B (e - (Bt g g / B g g) • g) g = 0
    rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, ← apply_bilinGrad B Bt hBt e g]
    field_simp [hB_pos.ne']; ring

/-- Energy Pythagoras identity: `B e e = B eNext eNext + B (eNext - e) (eNext - e)`. -/
theorem bilin_pythagoras_bilinSteepestNext {B Bt : H →L[ℝ] H →L[ℝ] ℝ}
    (hB_symm : ∀ u v : H, B u v = B v u) (hBt : IsCoercive Bt)
    {γ : ℝ} (hγ : 0 < γ) (hlow : ∀ u : H, γ * Bt u u ≤ B u u) (e : H) :
    B e e =
      B (bilinSteepestNext B Bt hBt e) (bilinSteepestNext B Bt hBt e) +
        B (bilinSteepestNext B Bt hBt e - e) (bilinSteepestNext B Bt hBt e - e) := by
  set eNext := bilinSteepestNext B Bt hBt e
  set g := bilinGrad B Bt hBt e
  set ω := bilinLineStep B Bt hBt e
  have horth : B eNext g = 0 := apply_bilinSteepestNext_bilinGrad hBt hγ hlow e
  have hdiff : eNext - e = -(ω • g) := by simp only [eNext, bilinSteepestNext_def, ω, g]; abel
  have horth_diff : B eNext (eNext - e) = 0 := by
    simp only [hdiff, map_neg, map_smul, smul_eq_mul, horth, mul_zero, neg_zero]
  have hexp : ∀ a b : H, B (a - b) (a - b) = B a a - 2 * B a b + B b b := fun a b ↦ by
    have h1 : B (a - b) = B a - B b := map_sub B a b
    rw [h1, sub_apply, map_sub, map_sub, hB_symm b a]; ring
  calc B e e = B (eNext - (eNext - e)) (eNext - (eNext - e)) := by rw [sub_sub_cancel]
    _ = B eNext eNext - 2 * B eNext (eNext - e) + B (eNext - e) (eNext - e) := hexp _ _
    _ = B eNext eNext + B (eNext - e) (eNext - e) := by rw [horth_diff]; ring

private noncomputable def bilinGradCLM (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt) :
    H →L[ℝ] H := hBt.solutionOfFunctional.comp B

private lemma bilinGradCLM_apply (B Bt : H →L[ℝ] H →L[ℝ] ℝ) (hBt : IsCoercive Bt) (e : H) :
    bilinGradCLM B Bt hBt e = bilinGrad B Bt hBt e := rfl

private lemma bilinGradCLM_Bt_symm {B Bt : H →L[ℝ] H →L[ℝ] ℝ}
    (hB_symm : ∀ u v : H, B u v = B v u) (hBt_symm : ∀ u v : H, Bt u v = Bt v u)
    (hBt : IsCoercive Bt) (u v : H) :
    Bt (bilinGradCLM B Bt hBt u) v = Bt u (bilinGradCLM B Bt hBt v) := by
  rw [bilinGradCLM_apply, bilinGradCLM_apply, apply_bilinGrad, hBt_symm u, apply_bilinGrad,
    hB_symm]

private lemma bilinGradCLM_B_symm {B Bt : H →L[ℝ] H →L[ℝ] ℝ}
    (hB_symm : ∀ u v : H, B u v = B v u) (hBt_symm : ∀ u v : H, Bt u v = Bt v u)
    (hBt : IsCoercive Bt) (u v : H) :
    B (bilinGradCLM B Bt hBt u) v = B u (bilinGradCLM B Bt hBt v) := by
  calc B (bilinGradCLM B Bt hBt u) v = B v (bilinGradCLM B Bt hBt u) := hB_symm _ _
    _ = Bt (bilinGrad B Bt hBt v) (bilinGradCLM B Bt hBt u) := (apply_bilinGrad B Bt hBt v _).symm
    _ = Bt (bilinGradCLM B Bt hBt u) (bilinGrad B Bt hBt v) := hBt_symm _ _
    _ = B u (bilinGrad B Bt hBt v) := apply_bilinGrad B Bt hBt u _
    _ = B u (bilinGradCLM B Bt hBt v) := rfl

private lemma bilinGrad_rayleigh_bounds {B Bt : H →L[ℝ] H →L[ℝ] ℝ}
    (hB_symm : ∀ u v : H, B u v = B v u) (hBt_symm : ∀ u v : H, Bt u v = Bt v u)
    (hBt : IsCoercive Bt) {γ Γ : ℝ} (hγ : 0 < γ) (hΓ : γ ≤ Γ)
    (hbound : ∀ u : H, γ * Bt u u ≤ B u u ∧ B u u ≤ Γ * Bt u u) (v : H) :
    γ * B v v ≤ B (bilinGrad B Bt hBt v) v ∧ B (bilinGrad B Bt hBt v) v ≤ Γ * B v v := by
  set g := bilinGrad B Bt hBt v
  have hB_nn : ∀ u : H, 0 ≤ B u u := fun u ↦ by
    have := hBt.apply_self_nonneg u; nlinarith [(hbound u).1]
  have hBt_nn : ∀ u : H, 0 ≤ Bt u u := hBt.apply_self_nonneg
  have hBvg : B v g = Bt g g := (apply_bilinGrad B Bt hBt v g).symm
  have hBgv : B g v = Bt g g := (hB_symm v g).symm.trans hBvg
  have hBvv : B v v = Bt g v := (apply_bilinGrad B Bt hBt v v).symm
  constructor
  · rcases eq_or_lt_of_le (hB_nn v) with hv0 | hvpos
    · rw [← hv0, mul_zero, hBgv]; exact hBt_nn g
    · have hcs := cauchy_schwarz_of_symm_nonneg hBt_symm hBt_nn g v
      rw [← hBvv] at hcs
      have hmul : B v v * (γ * B v v) ≤ B v v * Bt g g := by
        have h1 : γ * Bt v v ≤ B v v := (hbound v).1
        have h2 : γ * (B v v) ^ 2 ≤ Bt g g * (γ * Bt v v) := by nlinarith [hBt_nn g]
        have h3 : Bt g g * (γ * Bt v v) ≤ Bt g g * B v v :=
          mul_le_mul_of_nonneg_left h1 (hBt_nn g)
        nlinarith
      rw [hBgv]; exact le_of_mul_le_mul_left hmul hvpos
  · rcases eq_or_lt_of_le (hBt_nn g) with hg0 | hgpos
    · rw [hBgv, ← hg0]; exact mul_nonneg (hγ.le.trans hΓ) (hB_nn v)
    · have hcs := cauchy_schwarz_of_symm_nonneg hB_symm hB_nn v g
      rw [hBvg] at hcs
      have hmul : Bt g g * Bt g g ≤ Bt g g * (Γ * B v v) := by
        have h1 : B g g ≤ Γ * Bt g g := (hbound g).2
        have h2 : B v v * B g g ≤ B v v * (Γ * Bt g g) := mul_le_mul_of_nonneg_left h1 (hB_nn v)
        linarith
      rw [hBgv]; exact le_of_mul_le_mul_left hmul hgpos

private lemma bilinGrad_Bt_variance_bound {B Bt : H →L[ℝ] H →L[ℝ] ℝ}
    (hB_symm : ∀ u v : H, B u v = B v u) (hBt_symm : ∀ u v : H, Bt u v = Bt v u)
    (hBt : IsCoercive Bt) {γ Γ : ℝ} (hΓ : γ ≤ Γ)
    (hbound : ∀ u : H, γ * Bt u u ≤ B u u ∧ B u u ≤ Γ * Bt u u) (g : H) :
    B (bilinGrad B Bt hBt g) g - (γ + Γ) * B g g + γ * Γ * Bt g g ≤ 0 := by
  let c : ℝ := (γ + Γ) / 2; let r : ℝ := (Γ - γ) / 2
  let T : H →L[ℝ] H := bilinGradCLM B Bt hBt - c • ContinuousLinearMap.id ℝ H
  have hr : 0 ≤ r := by simp only [r]; linarith
  have hT_symm : ∀ u v : H, Bt (T u) v = Bt u (T v) := fun u v ↦ by
    simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
      smul_eq_mul, bilinGradCLM_Bt_symm hB_symm hBt_symm hBt, hBt_symm u v]
  have hT_bound : ∀ v : H, |Bt (T v) v| ≤ r * Bt v v := fun v ↦ by
    have hval : Bt (T v) v = B v v - c * Bt v v := by
      simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
        smul_eq_mul, bilinGradCLM_apply, apply_bilinGrad]
    rw [hval, abs_le]; have hb := hbound v; simp only [c, r]; constructor <;> linarith
  have hq := self_adjoint_quad_bound hBt_symm hBt.apply_self_nonneg hT_symm hr hT_bound g
  have hTg : Bt (T g) (T g) = B (bilinGrad B Bt hBt g) g - 2 * c * B g g + c ^ 2 * Bt g g := by
    simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
      smul_eq_mul, bilinGradCLM_apply, apply_bilinGrad, hBt_symm g (bilinGrad B Bt hBt g),
      hB_symm g (bilinGrad B Bt hBt g)]; ring
  rw [hTg] at hq
  have hc2 : 2 * c = γ + Γ := by simp only [c]; ring
  have hcr : c ^ 2 - r ^ 2 = γ * Γ := by simp only [c, r]; ring
  have hid : B (bilinGrad B Bt hBt g) g - (γ + Γ) * B g g + (c ^ 2 - r ^ 2) * Bt g g =
      (B (bilinGrad B Bt hBt g) g - 2 * c * B g g + c ^ 2 * Bt g g) - r ^ 2 * Bt g g := by
    rw [← hc2]; ring
  rw [← hcr, hid]; linarith

/-- **Kantorovich one-step contraction** on an arbitrary real Hilbert space `H`:
`B (bilinSteepestNext B Bt hBt e) (bilinSteepestNext B Bt hBt e) ≤ ((Γ - γ) / (Γ + γ)) ^ 2 * B e e`.
Proved completely elementarily without `FiniteDimensional` or `CFC.sqrt`. -/
theorem bilin_bilinSteepestNext_le_kantorovich {B Bt : H →L[ℝ] H →L[ℝ] ℝ}
    (hB_symm : ∀ u v : H, B u v = B v u) (hBt_symm : ∀ u v : H, Bt u v = Bt v u)
    (hBt : IsCoercive Bt) {γ Γ : ℝ} (hγ : 0 < γ) (hΓ : γ ≤ Γ)
    (hbound : ∀ u : H, γ * Bt u u ≤ B u u ∧ B u u ≤ Γ * Bt u u) (e : H) :
    B (bilinSteepestNext B Bt hBt e) (bilinSteepestNext B Bt hBt e) ≤
      ((Γ - γ) / (Γ + γ)) ^ 2 * B e e := by
  have hB_nn : ∀ u : H, 0 ≤ B u u := fun u ↦ by
    have := hBt.apply_self_nonneg u; nlinarith [(hbound u).1]
  set g := bilinGrad B Bt hBt e
  by_cases hg : g = 0
  · have he0 : e = 0 := (bilinGrad_eq_zero_iff hBt hγ (fun u ↦ (hbound u).1) e).mp hg
    simp [he0, bilinSteepestNext_def, bilinLineStep_def]
  · have hBt_pos : 0 < Bt g g := isCoercive_apply_pos hBt hg
    have hB_pos : 0 < B g g := lt_of_lt_of_le (mul_pos hγ hBt_pos) (hbound g).1
    let c : ℝ := (γ + Γ) / 2; let r : ℝ := (Γ - γ) / 2
    let T : H →L[ℝ] H := bilinGradCLM B Bt hBt - c • ContinuousLinearMap.id ℝ H
    have hr : 0 ≤ r := by simp only [r]; linarith
    have hT_symm : ∀ u v : H, B (T u) v = B u (T v) := fun u v ↦ by
      simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
        smul_eq_mul, bilinGradCLM_B_symm hB_symm hBt_symm hBt, hB_symm u v]
    have hT_bound : ∀ v : H, |B (T v) v| ≤ r * B v v := fun v ↦ by
      have hval : B (T v) v = B (bilinGrad B Bt hBt v) v - c * B v v := by
        simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul,
          smul_eq_mul, bilinGradCLM_apply]
      rw [hval, abs_le]
      have hray := bilinGrad_rayleigh_bounds hB_symm hBt_symm hBt hγ hΓ hbound v
      simp only [c, r]; constructor <;> linarith
    have hq := self_adjoint_quad_bound hB_symm hB_nn hT_symm hr hT_bound e
    have hBeg : B e g = Bt g g := (apply_bilinGrad B Bt hBt e g).symm
    have hTe_eq : T e = g - c • e := rfl
    have hTe : B (T e) (T e) = B g g - 2 * c * Bt g g + c ^ 2 * B e e := by
      have hsub : B (g - c • e) = B g - c • B e := by rw [map_sub, map_smul]
      rw [hTe_eq, hsub, sub_apply, smul_apply, smul_eq_mul, map_sub, map_sub, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, hB_symm g e, hBeg]; ring
    rw [hTe] at hq
    have hc2 : 2 * c = γ + Γ := by simp only [c]; ring
    have hcr : c ^ 2 - r ^ 2 = γ * Γ := by simp only [c, r]; ring
    have hsum_le : B g g + γ * Γ * B e e ≤ (γ + Γ) * Bt g g := by
      have hid : B g g - (γ + Γ) * Bt g g + (c ^ 2 - r ^ 2) * B e e =
          (B g g - 2 * c * Bt g g + c ^ 2 * B e e) - r ^ 2 * B e e := by rw [← hc2]; ring
      rw [← hcr]; linarith
    have hamgm : 4 * γ * Γ * B e e * B g g ≤ (γ + Γ) ^ 2 * (Bt g g) ^ 2 := by
      have hpos1 : 0 ≤ B g g + γ * Γ * B e e :=
        add_nonneg hB_pos.le (mul_nonneg (mul_nonneg hγ.le (hγ.le.trans hΓ)) (hB_nn e))
      have hpos2 : 0 ≤ (γ + Γ) * Bt g g := mul_nonneg (by linarith) hBt_pos.le
      nlinarith [sq_nonneg (B g g - γ * Γ * B e e)]
    have hstep_eq : B (bilinSteepestNext B Bt hBt e) (bilinSteepestNext B Bt hBt e) =
        B e e - (Bt g g) ^ 2 / B g g := by
      rw [bilinSteepestNext_def, bilinLineStep_def]; split_ifs with hgt
      · exact absurd hgt hg
      · change B (e - (Bt g g / B g g) • g) (e - (Bt g g / B g g) • g) =
            B e e - (Bt g g) ^ 2 / B g g
        simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hB_symm g e, hBeg]
        field_simp [hB_pos.ne']; ring
    rw [hstep_eq]
    have hgp : 0 < Γ + γ := by linarith
    have hdiv_le : 4 * γ * Γ / (Γ + γ) ^ 2 * B e e ≤ (Bt g g) ^ 2 / B g g := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hB_pos]; nlinarith
    have h1sub : 1 - ((Γ - γ) / (Γ + γ)) ^ 2 = 4 * γ * Γ / (Γ + γ) ^ 2 := by
      field_simp [hgp.ne']; ring
    rw [← h1sub] at hdiv_le; linarith

/-- **Iterated Kantorovich geometric energy rate** via `Optimization.linear_descent_le_pow`:
`Real.sqrt (B (e_k) (e_k)) ≤ ((Γ - γ) / (Γ + γ)) ^ k * Real.sqrt (B e₀ e₀)`. -/
theorem sqrt_bilin_bilinSteepestSeq_le {B Bt : H →L[ℝ] H →L[ℝ] ℝ}
    (hB_symm : ∀ u v : H, B u v = B v u) (hBt_symm : ∀ u v : H, Bt u v = Bt v u)
    (hBt : IsCoercive Bt) {γ Γ : ℝ} (hγ : 0 < γ) (hΓ : γ ≤ Γ)
    (hbound : ∀ u : H, γ * Bt u u ≤ B u u ∧ B u u ≤ Γ * Bt u u) (e₀ : H) (k : ℕ) :
    Real.sqrt (B (bilinSteepestSeq B Bt hBt e₀ k) (bilinSteepestSeq B Bt hBt e₀ k)) ≤
      ((Γ - γ) / (Γ + γ)) ^ k * Real.sqrt (B e₀ e₀) := by
  let Δ : ℕ → ℝ := fun j ↦ B (bilinSteepestSeq B Bt hBt e₀ j) (bilinSteepestSeq B Bt hBt e₀ j)
  let θ : ℝ := (Γ - γ) / (Γ + γ)
  have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hΓ) (by linarith)
  have hΔ_nn : ∀ j ≥ 0, 0 ≤ Δ j := fun j _ ↦ by
    have := hBt.apply_self_nonneg (bilinSteepestSeq B Bt hBt e₀ j)
    nlinarith [(hbound (bilinSteepestSeq B Bt hBt e₀ j)).1]
  have hstep : ∀ j ≥ 0, (1 - θ ^ 2) * Δ j ≤ Δ j - Δ (j + 1) := fun j _ ↦ by
    have hk := bilin_bilinSteepestNext_le_kantorovich hB_symm hBt_symm hBt hγ hΓ hbound
      (bilinSteepestSeq B Bt hBt e₀ j)
    change Δ (j + 1) ≤ θ ^ 2 * Δ j at hk; linarith
  have hpow := linear_descent_le_pow hΔ_nn hstep (Nat.zero_le k)
  simp only [Nat.sub_zero, sub_sub_cancel] at hpow
  have hpow' : Δ k ≤ (θ ^ k) ^ 2 * Δ 0 := by rwa [← pow_mul, mul_comm 2 k, pow_mul] at hpow
  have hsqrt := Real.sqrt_le_sqrt hpow'
  rwa [Real.sqrt_mul (sq_nonneg (θ ^ k)), Real.sqrt_sq (pow_nonneg hθ_nn k)] at hsqrt

private lemma stepDiff_poly_ineq {γ Γ u₂ u₃ u₄ u₅ : ℝ}
    (hγ : 0 < γ) (hΓ : γ ≤ Γ) (hu₂ : 0 < u₂)
    (hx_bounds : γ * u₂ ≤ u₃ ∧ u₃ ≤ Γ * u₂) (hcs : u₃ ^ 2 ≤ u₂ * u₄)
    (hvar : u₄ - (γ + Γ) * u₃ + γ * Γ * u₂ ≤ 0)
    (hquadB : 0 ≤ u₃ ^ 3 - 2 * u₂ * u₃ * u₄ + u₂ ^ 2 * u₅)
    (hcubic : ∀ c : ℝ,
      0 ≤ (u₅ - 2 * c * u₄ + c ^ 2 * u₃) - γ * (u₄ - 2 * c * u₃ + c ^ 2 * u₂)) :
    (u₃ ^ 2 - u₂ * u₄) ^ 2 ≤
      ((Γ - γ) / (Γ + γ)) ^ 2 * u₃ * (u₃ ^ 3 - 2 * u₂ * u₃ * u₄ + u₂ ^ 2 * u₅) := by
  let x : ℝ := u₃ / u₂; let y : ℝ := u₄ / u₂; let z : ℝ := u₅ / u₂
  let θ : ℝ := (Γ - γ) / (Γ + γ)
  have hx1 : γ ≤ x := (le_div_iff₀ hu₂).mpr hx_bounds.1
  have hx2 : x ≤ Γ := (div_le_iff₀ hu₂).mpr hx_bounds.2
  have hy1 : x ^ 2 ≤ y := by rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hu₂) hu₂]; nlinarith
  have hy2 : y ≤ (γ + Γ) * x - γ * Γ := by
    rw [le_sub_iff_add_le]
    have hsum : y + γ * Γ = (u₄ + γ * Γ * u₂) / u₂ := by simp only [y]; field_simp [hu₂.ne']
    have hmul : (γ + Γ) * x = ((γ + Γ) * u₃) / u₂ := by simp only [x]; ring
    rw [hsum, hmul, div_le_div_iff_of_pos_right hu₂]; linarith
  have hz_all : ∀ c : ℝ, (2 * c + γ) * y - (c ^ 2 + 2 * c * γ) * x + γ * c ^ 2 ≤ z := fun c ↦ by
    have hdiv : 0 ≤ ((u₅ - 2 * c * u₄ + c ^ 2 * u₃) -
        γ * (u₄ - 2 * c * u₃ + c ^ 2 * u₂)) / u₂ := div_nonneg (hcubic c) hu₂.le
    have heq : ((u₅ - 2 * c * u₄ + c ^ 2 * u₃) -
        γ * (u₄ - 2 * c * u₃ + c ^ 2 * u₂)) / u₂ =
        z - ((2 * c + γ) * y - (c ^ 2 + 2 * c * γ) * x + γ * c ^ 2) := by
      simp only [x, y, z]; field_simp [hu₂.ne']; ring
    linarith
  have hx_pos : 0 < x := hγ.trans_le hx1; have hΓpos : 0 < Γ := hγ.trans_le hΓ
  have hθ_nn : 0 ≤ θ ^ 2 := sq_nonneg θ; have hgp : 0 < Γ + γ := by linarith
  have hmain_norm : (x ^ 2 - y) ^ 2 ≤ θ ^ 2 * x * (x ^ 3 - 2 * x * y + z) := by
    rcases eq_or_lt_of_le hx1 with hxeq | hxgt
    · have hy_le : y ≤ x ^ 2 := by
        have : (γ + Γ) * x - γ * Γ = x ^ 2 := by rw [← hxeq]; ring
        linarith
      have hy_eq : y = x ^ 2 := le_antisymm hy_le hy1
      rw [hy_eq, sub_self, zero_pow two_ne_zero]
      have hquad_norm : 0 ≤ x ^ 3 - 2 * x * y + z := by
        have hdiv : 0 ≤ (u₃ ^ 3 - 2 * u₂ * u₃ * u₄ + u₂ ^ 2 * u₅) / u₂ ^ 3 :=
          div_nonneg hquadB (pow_nonneg hu₂.le 3)
        have heq : (u₃ ^ 3 - 2 * u₂ * u₃ * u₄ + u₂ ^ 2 * u₅) / u₂ ^ 3 = x ^ 3 - 2 * x * y + z := by
          simp only [x, y, z]; field_simp [hu₂.ne']
        rwa [heq] at hdiv
      rw [← hy_eq]; exact mul_nonneg (mul_nonneg hθ_nn hx_pos.le) hquad_norm
    · have hdx : 0 < x - γ := sub_pos.mpr hxgt
      let c : ℝ := (y - γ * x) / (x - γ)
      have hz_lb : x ^ 3 - 2 * x * y + z ≥ (y - x ^ 2) ^ 2 / (x - γ) + γ * (y - x ^ 2) := by
        have hzc := hz_all c
        have hid : x ^ 3 - 2 * x * y + ((2 * c + γ) * y - (c ^ 2 + 2 * c * γ) * x + γ * c ^ 2) =
            (y - x ^ 2) ^ 2 / (x - γ) + γ * (y - x ^ 2) := by
          simp only [c]; field_simp [hdx.ne']; ring
        linarith
      let v : ℝ := y - x ^ 2; have hv0 : 0 ≤ v := sub_nonneg.mpr hy1
      have hv_up : v ≤ (x - γ) * (Γ - x) := by
        have : (γ + Γ) * x - γ * Γ - x ^ 2 = (x - γ) * (Γ - x) := by ring
        linarith
      have hbrack : 0 ≤ θ ^ 2 * γ * x * (x - γ) - ((x - γ) - θ ^ 2 * x) * v := by
        by_cases hcoef : (x - γ) - θ ^ 2 * x ≤ 0
        · have h1 : 0 ≤ θ ^ 2 * γ * x * (x - γ) := by positivity
          have h2 : 0 ≤ -((x - γ) - θ ^ 2 * x) * v := mul_nonneg (neg_nonneg.mpr hcoef) hv0
          linarith
        · push Not at hcoef
          have hstep : ((x - γ) - θ ^ 2 * x) * v ≤
              ((x - γ) - θ ^ 2 * x) * ((x - γ) * (Γ - x)) :=
            mul_le_mul_of_nonneg_left hv_up hcoef.le
          have hval : θ ^ 2 * γ * x * (x - γ) -
              ((x - γ) - θ ^ 2 * x) * ((x - γ) * (Γ - x)) =
              (x - γ) * ((4 * γ * Γ / (Γ + γ) ^ 2) * (x - (γ + Γ) / 2) ^ 2) := by
            simp only [θ]; field_simp [hgp.ne']; ring
          have hpos_val : 0 ≤ (x - γ) * ((4 * γ * Γ / (Γ + γ) ^ 2) * (x - (γ + Γ) / 2) ^ 2) := by
            positivity
          linarith
      have hv_ineq : (x - γ) * v ^ 2 ≤ θ ^ 2 * x * (v ^ 2 + γ * (x - γ) * v) := by
        have hid : θ ^ 2 * x * (v ^ 2 + γ * (x - γ) * v) - (x - γ) * v ^ 2 =
            v * (θ ^ 2 * γ * x * (x - γ) - ((x - γ) - θ ^ 2 * x) * v) := by ring
        linarith [mul_nonneg hv0 hbrack]
      have hdiv_ineq : v ^ 2 ≤ θ ^ 2 * x * (v ^ 2 / (x - γ) + γ * v) := by
        have hid : θ ^ 2 * x * (v ^ 2 / (x - γ) + γ * v) =
            (θ ^ 2 * x * (v ^ 2 + γ * (x - γ) * v)) / (x - γ) := by field_simp [hdx.ne']
        rw [hid, le_div_iff₀ hdx]; linarith
      have hmul_z : θ ^ 2 * x * (v ^ 2 / (x - γ) + γ * v) ≤ θ ^ 2 * x * (x ^ 3 - 2 * x * y + z) :=
        mul_le_mul_of_nonneg_left hz_lb (mul_nonneg hθ_nn hx_pos.le)
      rw [show (x ^ 2 - y) ^ 2 = v ^ 2 by simp only [v]; ring]; exact hdiv_ineq.trans hmul_z
  have hscale : (u₃ ^ 2 - u₂ * u₄) ^ 2 = u₂ ^ 4 * (x ^ 2 - y) ^ 2 := by
    simp only [x, y]; field_simp [hu₂.ne']
  have hscale_rhs : θ ^ 2 * u₃ * (u₃ ^ 3 - 2 * u₂ * u₃ * u₄ + u₂ ^ 2 * u₅) =
      u₂ ^ 4 * (θ ^ 2 * x * (x ^ 3 - 2 * x * y + z)) := by
    simp only [x, y, z]; field_simp [hu₂.ne']
  rw [hscale, hscale_rhs]; exact mul_le_mul_of_nonneg_left hmain_norm (pow_nonneg hu₂.le 4)

/-- **Consecutive step-difference contraction** in an arbitrary real Hilbert space `H`:
for `dx k := e_{k+1} - e_k`,
`B (dx (k + 1)) (dx (k + 1)) ≤ ((Γ - γ) / (Γ + γ)) ^ 2 * B (dx k) (dx k)`. -/
theorem bilin_stepDiff_succ_le_kantorovich {B Bt : H →L[ℝ] H →L[ℝ] ℝ}
    (hB_symm : ∀ u v : H, B u v = B v u) (hBt_symm : ∀ u v : H, Bt u v = Bt v u)
    (hBt : IsCoercive Bt) {γ Γ : ℝ} (hγ : 0 < γ) (hΓ : γ ≤ Γ)
    (hbound : ∀ u : H, γ * Bt u u ≤ B u u ∧ B u u ≤ Γ * Bt u u) (e₀ : H) (k : ℕ) :
    let dx := fun j : ℕ ↦
      bilinSteepestSeq B Bt hBt e₀ (j + 1) - bilinSteepestSeq B Bt hBt e₀ j
    B (dx (k + 1)) (dx (k + 1)) ≤ ((Γ - γ) / (Γ + γ)) ^ 2 * B (dx k) (dx k) := by
  dsimp only
  set e := bilinSteepestSeq B Bt hBt e₀ k; set eNext := bilinSteepestSeq B Bt hBt e₀ (k + 1)
  have heNext : eNext = bilinSteepestNext B Bt hBt e := rfl
  have he2 : bilinSteepestSeq B Bt hBt e₀ (k + 2) = bilinSteepestNext B Bt hBt eNext := rfl
  rw [he2]
  set g := bilinGrad B Bt hBt e; set gNext := bilinGrad B Bt hBt eNext
  set ω := bilinLineStep B Bt hBt e
  have hB_nn : ∀ u : H, 0 ≤ B u u := fun u ↦ by
    have := hBt.apply_self_nonneg u; nlinarith [(hbound u).1]
  by_cases hg : g = 0
  · have hdx0 : eNext - e = 0 := by
      rw [heNext, bilinSteepestNext_def, bilinLineStep_def]; split_ifs with hgt
      · simp
      · exact absurd hg hgt
    have heNext_eq : eNext = e := sub_eq_zero.mp hdx0
    have hgNext0 : gNext = 0 := by
      rw [show gNext = bilinGrad B Bt hBt eNext from rfl, heNext_eq]; exact hg
    have hdx1 : bilinSteepestNext B Bt hBt eNext - eNext = 0 := by
      rw [bilinSteepestNext_def, bilinLineStep_def]; split_ifs with hgt
      · simp
      · exact absurd hgNext0 hgt
    simp only [hdx1, hdx0, map_zero, mul_zero, le_rfl]
  · by_cases hgNext : gNext = 0
    · have hdx1 : bilinSteepestNext B Bt hBt eNext - eNext = 0 := by
        rw [bilinSteepestNext_def, bilinLineStep_def]; split_ifs with hgt
        · simp
        · exact absurd hgNext hgt
      simp only [hdx1, map_zero]; exact mul_nonneg (sq_nonneg _) (hB_nn _)
    · have hBt_g : 0 < Bt g g := isCoercive_apply_pos hBt hg
      have hB_g : 0 < B g g := lt_of_lt_of_le (mul_pos hγ hBt_g) (hbound g).1
      have hBt_gNext : 0 < Bt gNext gNext := isCoercive_apply_pos hBt hgNext
      have hB_gNext : 0 < B gNext gNext := lt_of_lt_of_le (mul_pos hγ hBt_gNext) (hbound gNext).1
      have hgNext_eq : gNext = g - ω • bilinGrad B Bt hBt g := by
        change bilinGrad B Bt hBt (bilinSteepestNext B Bt hBt e) = g - ω • bilinGrad B Bt hBt g
        rw [bilinSteepestNext_def, sub_eq_add_neg, bilinGrad_add, bilinGrad_neg, bilinGrad_smul]
        abel
      have horth_eNext : B eNext g = 0 :=
        apply_bilinSteepestNext_bilinGrad hBt hγ (fun u ↦ (hbound u).1) e
      have hBt_gNext_eq : Bt gNext gNext = -ω * B gNext g := by
        have h1 : Bt gNext gNext = B eNext gNext := apply_bilinGrad B Bt hBt eNext gNext
        have hsym : B eNext (bilinGrad B Bt hBt g) = B gNext g :=
          (bilinGradCLM_B_symm hB_symm hBt_symm hBt eNext g).symm
        calc Bt gNext gNext = B eNext (g - ω • bilinGrad B Bt hBt g) := by rw [h1, hgNext_eq]
          _ = B eNext g - ω * B eNext (bilinGrad B Bt hBt g) := by
              rw [map_sub, map_smul, smul_eq_mul]
          _ = -ω * B gNext g := by rw [horth_eNext, hsym]; ring
      have hdx0_val : B (eNext - e) (eNext - e) = ω ^ 2 * B g g := by
        have hdiff : eNext - e = -(ω • g) := by rw [heNext, bilinSteepestNext_def]; abel
        rw [hdiff]; simp only [map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul]; ring
      have hdx1_val : B (bilinSteepestNext B Bt hBt eNext - eNext)
          (bilinSteepestNext B Bt hBt eNext - eNext) = ω ^ 2 * (B gNext g) ^ 2 / B gNext gNext := by
        have hdiff : bilinSteepestNext B Bt hBt eNext - eNext =
            -(bilinLineStep B Bt hBt eNext • gNext) := by rw [bilinSteepestNext_def]; abel
        rw [hdiff]
        simp only [map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul, mul_neg, neg_neg]
        rw [bilinLineStep_def]; split_ifs with hgt
        · exact absurd hgt hgNext
        · change (Bt gNext gNext / B gNext gNext) *
              ((Bt gNext gNext / B gNext gNext) * B gNext gNext) =
              ω ^ 2 * (B gNext g) ^ 2 / B gNext gNext
          have hsq : (Bt gNext gNext) ^ 2 = ω ^ 2 * (B gNext g) ^ 2 := by rw [hBt_gNext_eq]; ring
          field_simp [hB_gNext.ne']; rw [hsq]
      set Ag := bilinGrad B Bt hBt g
      set u₂ := Bt g g; set u₃ := B g g; set u₄ := B Ag g; set u₅ := B Ag Ag
      have hω_eq : ω = u₂ / u₃ := by
        simp only [ω, bilinLineStep_def, u₂, u₃, g]; split_ifs with hgt
        · exact absurd hgt hg
        · rfl
      have hBgNext_g : B gNext g = u₃ - ω * u₄ := by
        rw [hgNext_eq, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
      have hBgNext_gNext : B gNext gNext = u₃ - 2 * ω * u₄ + ω ^ 2 * u₅ := by
        rw [hgNext_eq]
        simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hB_symm g Ag]; ring
      have hcs : u₃ ^ 2 ≤ u₂ * u₄ := by
        have hcs' := cauchy_schwarz_of_symm_nonneg hBt_symm hBt.apply_self_nonneg Ag g
        have h1 : Bt Ag g = u₃ := apply_bilinGrad B Bt hBt g g
        have h2 : Bt Ag Ag = u₄ := (apply_bilinGrad B Bt hBt g Ag).trans (hB_symm g Ag)
        rw [h1, h2, mul_comm] at hcs'; exact hcs'
      have hvar : u₄ - (γ + Γ) * u₃ + γ * Γ * u₂ ≤ 0 :=
        bilinGrad_Bt_variance_bound hB_symm hBt_symm hBt hΓ hbound g
      have hden_eq : u₃ ^ 2 * B gNext gNext = u₃ ^ 3 - 2 * u₂ * u₃ * u₄ + u₂ ^ 2 * u₅ := by
        rw [hBgNext_gNext, hω_eq]; field_simp [hB_g.ne']
      have hquadB : 0 ≤ u₃ ^ 3 - 2 * u₂ * u₃ * u₄ + u₂ ^ 2 * u₅ := by
        rw [← hden_eq]; exact mul_nonneg (sq_nonneg u₃) hB_gNext.le
      have hcubic : ∀ c : ℝ,
          0 ≤ (u₅ - 2 * c * u₄ + c ^ 2 * u₃) - γ * (u₄ - 2 * c * u₃ + c ^ 2 * u₂) := fun c ↦ by
        have hw := (hbound (Ag - c • g)).1
        have hB_w : B (Ag - c • g) (Ag - c • g) = u₅ - 2 * c * u₄ + c ^ 2 * u₃ := by
          simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hB_symm g Ag]; ring
        have hBt_w : Bt (Ag - c • g) (Ag - c • g) = u₄ - 2 * c * u₃ + c ^ 2 * u₂ := by
          have h1 : Bt Ag g = u₃ := apply_bilinGrad B Bt hBt g g
          have h2 : Bt g Ag = u₃ := (hBt_symm Ag g).symm.trans h1
          have h3 : Bt Ag Ag = u₄ := (apply_bilinGrad B Bt hBt g Ag).trans (hB_symm g Ag)
          simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, h1, h2, h3]; ring
        rw [hB_w, hBt_w] at hw; linarith
      have hpoly := stepDiff_poly_ineq hγ hΓ hBt_g (hbound g) hcs hvar hquadB hcubic
      have hnum_eq : u₃ ^ 2 * (B gNext g) ^ 2 = (u₃ ^ 2 - u₂ * u₄) ^ 2 := by
        rw [hBgNext_g, hω_eq]; field_simp [hB_g.ne']
      have hfrac : (B gNext g) ^ 2 / B gNext gNext ≤ ((Γ - γ) / (Γ + γ)) ^ 2 * u₃ := by
        rw [div_le_iff₀ hB_gNext]
        have hmul : u₃ ^ 2 * (B gNext g) ^ 2 ≤
            u₃ ^ 2 * (((Γ - γ) / (Γ + γ)) ^ 2 * u₃ * B gNext gNext) := by
          calc u₃ ^ 2 * (B gNext g) ^ 2 = (u₃ ^ 2 - u₂ * u₄) ^ 2 := hnum_eq
            _ ≤ ((Γ - γ) / (Γ + γ)) ^ 2 * u₃ * (u₃ ^ 3 - 2 * u₂ * u₃ * u₄ + u₂ ^ 2 * u₅) := hpoly
            _ = u₃ ^ 2 * (((Γ - γ) / (Γ + γ)) ^ 2 * u₃ * B gNext gNext) := by rw [← hden_eq]; ring
        exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hB_g)
      rw [hdx1_val, hdx0_val]
      have hmulω : ω ^ 2 * ((B gNext g) ^ 2 / B gNext gNext) ≤
          ω ^ 2 * (((Γ - γ) / (Γ + γ)) ^ 2 * u₃) := mul_le_mul_of_nonneg_left hfrac (sq_nonneg ω)
      simpa [mul_div_assoc', mul_left_comm, mul_assoc] using hmulω

end KantorovichSteepest

section Witnesses

/-! ### Sharpness and infinite-dimensional witnesses -/

/-- Sharp finite-dimensional witness on `EuclideanSpace ℝ (Fin 2)`:
with `Bt = innerSL ℝ`, `B u v = u 0 * v 0 + 9 * u 1 * v 1` (`γ = 1`, `Γ = 9`), and `e₀ = (9, 1)`,
both Kantorovich contractions attain exact equality with factor `16 / 25`. -/
theorem exists_kantorovich_sharp_fin_two :
    ∃ (B Bt : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (hBt : IsCoercive Bt) (e₀ : EuclideanSpace ℝ (Fin 2)),
      (∀ u v, B u v = B v u) ∧ (∀ u v, Bt u v = Bt v u) ∧
      (∀ u, 1 * Bt u u ≤ B u u ∧ B u u ≤ 9 * Bt u u) ∧
      0 < B e₀ e₀ ∧
      B (bilinSteepestNext B Bt hBt e₀) (bilinSteepestNext B Bt hBt e₀) =
        ((9 - 1) / (9 + 1 : ℝ)) ^ 2 * B e₀ e₀ ∧
      let dx := fun j : ℕ ↦
        bilinSteepestSeq B Bt hBt e₀ (j + 1) - bilinSteepestSeq B Bt hBt e₀ j
      0 < B (dx 0) (dx 0) ∧
      B (dx 1) (dx 1) = ((9 - 1) / (9 + 1 : ℝ)) ^ 2 * B (dx 0) (dx 0) := by
  let Bt : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
  let diagCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ if i = 0 then u 0 else 9 * u 1
        map_add' := fun u v ↦ PiLp.ext fun i ↦ by fin_cases i <;> [simp; (simp; ring)]
        map_smul' := fun c u ↦ PiLp.ext fun i ↦ by
          fin_cases i <;> [simp; (simp; ring)] } 9 fun u ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq, mul_pow,
        ← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
        Fin.sum_univ_two]
      change u 0 * u 0 + (9 * u 1) * (9 * u 1) ≤ 9 ^ 2 * (u 0 * u 0 + u 1 * u 1)
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    Bt.bilinearComp diagCLM (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
  have hBt : IsCoercive Bt := ⟨1, one_pos, fun u ↦ by
    dsimp only [Bt]; rw [one_mul, ← sq, innerSL_apply_apply, real_inner_self_eq_norm_sq]⟩
  have hBt_symm : ∀ u v : EuclideanSpace ℝ (Fin 2), Bt u v = Bt v u := fun u v ↦ real_inner_comm v u
  have hBt_apply : ∀ u v : EuclideanSpace ℝ (Fin 2), Bt u v = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    dsimp only [Bt]; rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, conj_trivial]; ring
  have hB_apply : ∀ u v : EuclideanSpace ℝ (Fin 2), B u v = u 0 * v 0 + 9 * (u 1 * v 1) :=
    fun u v ↦ by
      dsimp only [B]
      rw [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply, hBt_apply]
      simp only [diagCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      norm_num; ring
  have hB_symm : ∀ u v : EuclideanSpace ℝ (Fin 2), B u v = B v u := fun u v ↦ by
    rw [hB_apply, hB_apply]; ring
  have hbound : ∀ u : EuclideanSpace ℝ (Fin 2), 1 * Bt u u ≤ B u u ∧ B u u ≤ 9 * Bt u u :=
    fun u ↦ by
      rw [hB_apply, hBt_apply]; constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 9 else 1
  have he₀_0 : e₀ 0 = 9 := rfl; have he₀_1 : e₀ 1 = 1 := rfl
  have hg₀ : bilinGrad B Bt hBt e₀ = WithLp.toLp 2 fun _ ↦ (9 : ℝ) := by
    symm; refine hBt.eq_solutionOfFunctional (fun v ↦ ?_)
    rw [hBt_apply, hB_apply, he₀_0, he₀_1]; simp only [Fin.isValue]; norm_num
  have hg₀_ne : bilinGrad B Bt hBt e₀ ≠ 0 := by
    intro h0; have hval := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    rw [hg₀] at hval; simp at hval
  have hstep₀ : bilinLineStep B Bt hBt e₀ = 1 / 5 := by
    rw [bilinLineStep_def]; split_ifs with hgt
    · exact absurd hgt hg₀_ne
    · rw [hg₀, hBt_apply, hB_apply]; norm_num
  have he₁ : bilinSteepestNext B Bt hBt e₀ =
      WithLp.toLp 2 fun i ↦ if i = 0 then 36 / 5 else -4 / 5 :=
    PiLp.ext fun i ↦ by
      rw [bilinSteepestNext_def, hstep₀, hg₀]
      fin_cases i <;> simp [e₀] <;> norm_num
  have hg₁ : bilinGrad B Bt hBt (bilinSteepestNext B Bt hBt e₀) =
      WithLp.toLp 2 fun i ↦ if i = 0 then 36 / 5 else -36 / 5 := by
    symm; refine hBt.eq_solutionOfFunctional (fun v ↦ ?_)
    rw [hBt_apply, hB_apply, he₁]; simp only [Fin.isValue]; norm_num; ring
  have hg₁_ne : bilinGrad B Bt hBt (bilinSteepestNext B Bt hBt e₀) ≠ 0 := by
    intro h0; have hval := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    rw [hg₁] at hval; simp at hval
  have hstep₁ : bilinLineStep B Bt hBt (bilinSteepestNext B Bt hBt e₀) = 1 / 5 := by
    rw [bilinLineStep_def]; split_ifs with hgt
    · exact absurd hgt hg₁_ne
    · rw [hg₁, hBt_apply, hB_apply]; norm_num
  refine ⟨B, Bt, hBt, e₀, hB_symm, hBt_symm, hbound, ?_, ?_, ?_⟩
  · rw [hB_apply, he₀_0, he₀_1]; norm_num
  · rw [he₁, hB_apply, hB_apply, he₀_0, he₀_1]; norm_num
  · dsimp only
    have hdx0 : bilinSteepestSeq B Bt hBt e₀ 1 - bilinSteepestSeq B Bt hBt e₀ 0 =
        -(1 / 5 : ℝ) • bilinGrad B Bt hBt e₀ := by
      rw [bilinSteepestSeq_succ, bilinSteepestSeq_zero, bilinSteepestNext_def, hstep₀]
      simp [neg_smul]
    have hdx1 : bilinSteepestSeq B Bt hBt e₀ 2 - bilinSteepestSeq B Bt hBt e₀ 1 =
        -(1 / 5 : ℝ) • bilinGrad B Bt hBt (bilinSteepestNext B Bt hBt e₀) := by
      rw [bilinSteepestSeq_succ, bilinSteepestSeq_succ, bilinSteepestSeq_zero,
        bilinSteepestNext_def, hstep₁]; simp [neg_smul]
    rw [hdx1, hdx0]
    simp only [map_smul, smul_apply, smul_eq_mul, neg_mul, mul_neg, neg_neg, hg₁, hg₀, hB_apply]
    norm_num

private noncomputable def lpTwoBasis (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n (1 : ℝ)

private lemma inner_lpTwoBasis_left (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪lpTwoBasis n, x⟫_ℝ = x n := by
  rw [lp.inner_eq_tsum]; refine (HasSum.tsum_eq ?_)
  have heq : (fun k : ℕ ↦ ⟪(lpTwoBasis n k : ℝ), x k⟫_ℝ) = fun k : ℕ ↦ if k = n then x n else 0 :=
    funext fun k ↦ by by_cases hk : k = n <;> simp [lpTwoBasis, hk]
  rw [heq]; exact hasSum_ite_eq n (x n)

private lemma inner_lpTwoBasis_self (n m : ℕ) :
    ⟪lpTwoBasis n, lpTwoBasis m⟫_ℝ = if n = m then 1 else 0 := by
  rw [inner_lpTwoBasis_left]; by_cases h : n = m <;> simp [lpTwoBasis, h]

/-- Genuine infinite-dimensional Hilbert-space witness on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem exists_quotientSurrogateForm_lp_two_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (P : H →L[ℝ] H) (Vt : Submodule ℝ H) (B Bt : H →L[ℝ] H →L[ℝ] ℝ)
      (hW : IsClosed ((LinearMap.ker P.toLinearMap : Submodule ℝ H) : Set H))
      (hVt : IsClosed (Vt : Set H)) (hspan : LinearMap.ker P.toLinearMap ⊔ Vt = ⊤)
      (hBtV : IsCoercive (Bt.bilinearComp Vt.subtypeL Vt.subtypeL)),
      ¬ FiniteDimensional ℝ H ∧ IsCoercive Bt ∧ P.comp P = P ∧
      LinearMap.ker P.toLinearMap ≠ ⊥ ∧ LinearMap.ker P.toLinearMap ≠ ⊤ ∧
      Vt ≠ LinearMap.range P.toLinearMap ∧ (LinearMap.ker P.toLinearMap ⊓ Vt) ≠ ⊥ ∧
      (∀ u v, B u v = B v u) ∧ (∀ u v, Bt u v = Bt v u) ∧
      (∀ u, 1 * Bt u u ≤ B u u ∧ B u u ≤ 3 * Bt u u) ∧
      IsCoercive (quotientSurrogateForm (LinearMap.ker P.toLinearMap) Vt Bt hW hVt hspan hBtV) := by
  dsimp only
  let e₀ := lpTwoBasis 0; let e₁ := lpTwoBasis 1; let e₂ := lpTwoBasis 2
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := inner_lpTwoBasis_self 0 0
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := inner_lpTwoBasis_self 0 1
  have h02 : ⟪e₀, e₂⟫_ℝ = 0 := inner_lpTwoBasis_self 0 2
  have h20 : ⟪e₂, e₀⟫_ℝ = 0 := inner_lpTwoBasis_self 2 0
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := inner_lpTwoBasis_self 2 1
  have h22 : ⟪e₂, e₂⟫_ℝ = 1 := inner_lpTwoBasis_self 2 2
  let P : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) -
      (innerSL ℝ e₀).smulRight e₀ - (innerSL ℝ e₂).smulRight e₂
  let W : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := LinearMap.ker P.toLinearMap
  let Vt : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := LinearMap.ker (innerSL ℝ (e₀ - e₁)).toLinearMap
  have hP : P.comp P = P := ContinuousLinearMap.ext fun x ↦ by
    simp only [ContinuousLinearMap.comp_apply, P, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_right, inner_smul_right,
      h00, h02, h20, h22]; module
  have hW : IsClosed (W : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := ContinuousLinearMap.isClosed_ker P
  have hVt : IsClosed (Vt : Set (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    ContinuousLinearMap.isClosed_ker (innerSL ℝ (e₀ - e₁))
  have he₀_W : e₀ ∈ W := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hn : ‖e₀‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq e₀).symm.trans h00
    simp [P, h20, hn]
  have he₂_W : e₂ ∈ W := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hn : ‖e₂‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq e₂).symm.trans h22
    simp [P, h02, hn]
  have hspan : W ⊔ Vt = ⊤ := by
    rw [eq_top_iff]; intro x _; let α : ℝ := ⟪e₀ - e₁, x⟫_ℝ
    have he₀1 : ⟪e₀ - e₁, e₀⟫_ℝ = 1 := by rw [inner_sub_left, h00, real_inner_comm, h01, sub_zero]
    have hremVt : x - α • e₀ ∈ Vt := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_right,
        inner_smul_right, he₀1, mul_one, sub_self]
    rw [← add_sub_cancel (α • e₀) x]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (W.smul_mem α he₀_W))
      (Submodule.mem_sup_right hremVt)
  let Bt : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := innerSL ℝ
  let B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ :=
    Bt + (2 : ℝ) • ((innerSL ℝ e₀).smulRight (innerSL ℝ e₀))
  have hBt : IsCoercive Bt := ⟨1, one_pos, fun u ↦ by
    dsimp only [Bt]; rw [one_mul, ← sq, innerSL_apply_apply, real_inner_self_eq_norm_sq]⟩
  have hBtV : IsCoercive (Bt.bilinearComp Vt.subtypeL Vt.subtypeL) := ⟨1, one_pos, fun u ↦ by
    dsimp only [Bt]; rw [one_mul, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, ← sq,
      ← real_inner_self_eq_norm_sq]; rfl⟩
  have hinf : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun hfd ↦ by
    have horth : Orthonormal ℝ lpTwoBasis := by
      rw [orthonormal_iff_ite]; exact inner_lpTwoBasis_self
    have hle : Cardinal.aleph0 ≤ Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
      simpa using horth.linearIndependent.cardinal_le_rank
    exact not_lt_of_ge hle (Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
  refine ⟨P, Vt, B, Bt, hW, hVt, hspan, hBtV, hinf, hBt, hP, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    isCoercive_quotientSurrogateForm W Vt Bt hW hVt hspan hBtV⟩
  · intro hbot; have hmem : e₀ ∈ (⊥ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := hbot ▸ he₀_W
    rw [Submodule.mem_bot] at hmem
    have h1 := congr_arg (fun w : lp (fun _ : ℕ ↦ ℝ) 2 ↦ w 0) hmem; simp [e₀, lpTwoBasis] at h1
  · intro htop
    have he₁_W : e₁ ∈ W := by change e₁ ∈ LinearMap.ker P.toLinearMap; rw [htop]; trivial
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at he₁_W
    have he₁_0 : e₁ = 0 := by simpa [P, h01, h21] using he₁_W
    have hval := congr_arg (fun w : lp (fun _ : ℕ ↦ ℝ) 2 ↦ w 1) he₁_0
    simp [e₁, lpTwoBasis] at hval
  · intro heq
    have he₁_range : e₁ ∈ LinearMap.range P.toLinearMap := ⟨e₁, by simp [P, h01, h21]⟩
    have he₁_Vt : e₁ ∈ Vt := heq.symm ▸ he₁_range
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_left,
      h01, inner_lpTwoBasis_self 1 1] at he₁_Vt; norm_num at he₁_Vt
  · intro hbot
    have he₂_Vt : e₂ ∈ Vt := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_left,
        h02, inner_lpTwoBasis_self 1 2]; norm_num
    have hmem : e₂ ∈ (⊥ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := hbot ▸ ⟨he₂_W, he₂_Vt⟩
    rw [Submodule.mem_bot] at hmem
    have hval := congr_arg (fun w : lp (fun _ : ℕ ↦ ℝ) 2 ↦ w 2) hmem; simp [e₂, lpTwoBasis] at hval
  · intro u v; dsimp only [B, Bt]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    change ⟪u, v⟫_ℝ + 2 * (⟪e₀, u⟫_ℝ * ⟪e₀, v⟫_ℝ) = ⟪v, u⟫_ℝ + 2 * (⟪e₀, v⟫_ℝ * ⟪e₀, u⟫_ℝ)
    rw [real_inner_comm v u]; ring
  · intro u v; exact real_inner_comm v u
  · intro u; dsimp only [B, Bt]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    have hcs : ⟪e₀, u⟫_ℝ ^ 2 ≤ ‖e₀‖ ^ 2 * ‖u‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm e₀ u
      have h2 : |⟪e₀, u⟫_ℝ| ^ 2 ≤ (‖e₀‖ * ‖u‖) ^ 2 := by nlinarith [abs_nonneg ⟪e₀, u⟫_ℝ]
      rw [sq_abs] at h2; linarith [show (‖e₀‖ * ‖u‖) ^ 2 = ‖e₀‖ ^ 2 * ‖u‖ ^ 2 by ring]
    have he₀_norm : ‖e₀‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq e₀).symm.trans h00
    rw [he₀_norm, one_mul, ← real_inner_self_eq_norm_sq u] at hcs
    change 1 * ⟪u, u⟫_ℝ ≤ ⟪u, u⟫_ℝ + 2 * (⟪e₀, u⟫_ℝ * ⟪e₀, u⟫_ℝ) ∧
      ⟪u, u⟫_ℝ + 2 * (⟪e₀, u⟫_ℝ * ⟪e₀, u⟫_ℝ) ≤ 3 * ⟪u, u⟫_ℝ
    have hsq : ⟪e₀, u⟫_ℝ * ⟪e₀, u⟫_ℝ = ⟪e₀, u⟫_ℝ ^ 2 := by ring
    have hnn : 0 ≤ ⟪e₀, u⟫_ℝ ^ 2 := sq_nonneg _
    rw [hsq]; constructor <;> linarith

/-- Sharpness witness: without `W ⊔ Vt = ⊤`, `quotientSlice W Vt v` can be empty. -/
theorem exists_quotientSlice_empty_without_span_witness :
    ∃ (W Vt : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)),
      W ⊔ Vt ≠ ⊤ ∧ quotientSlice W Vt v = ∅ := by
  let H := EuclideanSpace ℝ (Fin 2)
  let e₀ : H := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
  let v : H := WithLp.toLp 2 fun i ↦ if i = 1 then 1 else 0
  let W : Submodule ℝ H := Submodule.span ℝ {e₀}
  refine ⟨W, W, v, ?_, ?_⟩
  · intro htop; have hv : v ∈ W ⊔ W := htop.symm ▸ Submodule.mem_top; rw [sup_idem] at hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
    have h1 : c * e₀ 1 = v 1 := congr_arg (fun w : H ↦ w 1) hc; simp [e₀, v] at h1
  · ext w; simp only [mem_quotientSlice_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hwW hmk
    have hvW : v ∈ W := (Submodule.Quotient.mk_eq_zero W).mp
      (hmk.symm.trans ((Submodule.Quotient.mk_eq_zero W).mpr hwW))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvW
    have h1 : c * e₀ 1 = v 1 := congr_arg (fun u : H ↦ u 1) hc; simp [e₀, v] at h1

end Witnesses

end Optimization
