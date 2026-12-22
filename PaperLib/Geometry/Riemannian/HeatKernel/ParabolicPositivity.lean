/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Strict Positivity for Solutions of the Heat Equation on Riemannian Manifolds

This module proves strict positivity of nonnegative smooth solutions of the heat equation
`∂_t u = Δ u` on connected smooth boundaryless Riemannian manifolds of dimension at least `1`,
under standard Lean axioms only.

## Main results

* `PaperLib.RiemannianGeometry.parabolic_cone_nonneg`: weak minimum principle for non-divergence
  parabolic supersolutions on a compact growing Euclidean space-time cone.
* `PaperLib.RiemannianGeometry.parabolic_cone_pos_of_pos_on_subBall`: one-ball strict positivity
  propagation for non-divergence parabolic equations via an explicit exponential growing-cone
  barrier.
* `PaperLib.RiemannianGeometry.pos_of_heat_eq_of_pos_at_time`: if a nonnegative smooth solution of
  the heat equation is strictly positive at a single space-time point `(x₀, t₀)` with `t₀ > 0`,
  then it is strictly positive everywhere on `M × (t₀, ∞)`.
* `PaperLib.RiemannianGeometry.pos_of_heat_eq_of_forall_pos_exists`: if a nonnegative smooth
  solution of the heat equation is strictly positive at some point at every time `t > 0`, then it
  is strictly positive everywhere on `M × (0, ∞)`.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

noncomputable section
public section

open Bundle FiberBundle Filter Matrix Metric Riemannian.Tensor Set Topology
open TauCeti TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Manifold Matrix RealInnerProductSpace Topology

namespace PaperLib.RiemannianGeometry

/-! ### 1. Parabolic minimum principle on a compact growing cone -/

section GrowingCone

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At an interior local minimum of a `C²` function, the second-order operator
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ f + ∂_v f` is nonnegative whenever `A` has a nonnegative quadratic form. -/
private theorem sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isLocalMin {A : Matrix ι ι ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ A.toQuadraticForm' ξ)
    {f : EuclideanSpace ℝ ι → ℝ} {x v : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) :
    0 ≤ ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ f x v := by
  have hneg := sum_mul_fderiv_fderiv_nonpos_of_isLocalMax (f := -f) hA hf.neg hmin.neg
  have hlin := sum_mul_fderiv_fderiv_add_fderiv_neg A f x v
  have hgrad : fderiv ℝ f x v = 0 := by
    rw [hmin.fderiv_eq_zero, _root_.zero_apply]
  have hgrad_neg : fderiv ℝ (-f) x v = 0 := by
    rw [fderiv_neg, _root_.neg_apply, hgrad, neg_zero]
  rw [hgrad, add_zero]
  rw [hgrad_neg, add_zero] at hlin
  linarith

omit [DecidableEq ι] in
/-- Compactness and ball containment of the growing Euclidean space-time cone. -/
private theorem isCompact_parabolicCone {t₁ t₂ r₀ R : ℝ} (ht : t₁ < t₂)
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (z₀ : EuclideanSpace ℝ ι) :
    let D : Set (ℝ × EuclideanSpace ℝ ι) :=
      {p | p.1 ∈ Icc t₁ t₂ ∧
        ‖p.2 - z₀‖ ^ 2 ≤ r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (p.1 - t₁)}
    IsCompact D ∧ D ⊆ Icc t₁ t₂ ×ˢ closedBall z₀ R := by
  intro D
  have hR : 0 < R := hr₀.trans hrR
  have hdt : 0 < t₂ - t₁ := sub_pos.mpr ht
  have hslope : 0 < (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) :=
    div_pos (sub_pos.mpr (sq_lt_sq' (by linarith) hrR)) hdt
  have hD_sub : D ⊆ Icc t₁ t₂ ×ˢ closedBall z₀ R := fun p hp ↦ by
    refine ⟨hp.1, ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    have hmul : (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (p.1 - t₁) ≤ R ^ 2 - r₀ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hp.1.2 t₁) hslope.le
      rwa [div_mul_cancel₀ _ hdt.ne'] at h1
    have hsq : ‖p.2 - z₀‖ ^ 2 ≤ R ^ 2 := by linarith [hp.2]
    exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖p.2 - z₀‖]) hR.le).2 |>.trans_eq rfl
      |> fun _ ↦ by
        rw [← Real.sqrt_sq (norm_nonneg (p.2 - z₀)), ← Real.sqrt_sq hR.le]
        exact Real.sqrt_le_sqrt hsq
  have hσ_cont : Continuous (fun t : ℝ ↦ r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁)) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hD_closed : IsClosed D :=
    (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le (((continuous_snd.sub continuous_const).norm).pow 2)
        (hσ_cont.comp continuous_fst))
  exact ⟨(isCompact_Icc.prod (isCompact_closedBall z₀ R)).of_isClosed_subset hD_closed hD_sub,
    hD_sub⟩

/-- **Parabolic minimum principle on a compact growing cone.**
Let `D = {(t, z) | t ∈ [t₁, t₂] ∧ ‖z - z₀‖² ≤ σ(t)}` where `σ(t)` grows linearly from `r₀²` at
`t₁` to `R²` at `t₂`. Suppose `a(z)` has nonnegative quadratic form on `closedBall z₀ R`, and `v`
is continuous on `D`, differentiable in `t` and `C²` in `z` on the interior and top
`{(t, z) | t ∈ (t₁, t₂] ∧ ‖z - z₀‖² < σ(t)}`, satisfies `v ≥ 0` on the bottom `{t₁} × B̄(z₀, r₀)`
and lateral boundary `‖z - z₀‖² = σ(t)`, and is a parabolic supersolution
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ v + ∂_b v ≤ ∂_t v` on the interior and top. Then `0 ≤ v` on all of `D`. -/
theorem parabolic_cone_nonneg {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    {z₀ : EuclideanSpace ℝ ι} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ha : ∀ z ∈ closedBall z₀ R, ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ (a z).toQuadraticForm' ξ)
    {v : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn (Function.uncurry v)
      {p : ℝ × EuclideanSpace ℝ ι |
        p.1 ∈ Icc t₁ t₂ ∧
          ‖p.2 - z₀‖ ^ 2 ≤ r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (p.1 - t₁)})
    (hdiff : ∀ t z, t ∈ Ioc t₁ t₂ →
      ‖z - z₀‖ ^ 2 < r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁) →
      DifferentiableAt ℝ (fun s ↦ v s z) t)
    (hcd : ∀ t z, t ∈ Ioc t₁ t₂ →
      ‖z - z₀‖ ^ 2 < r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁) →
      ContDiffAt ℝ 2 (v t) z)
    (hinit : ∀ z, ‖z - z₀‖ ^ 2 ≤ r₀ ^ 2 → 0 ≤ v t₁ z)
    (hlat : ∀ t z, t ∈ Icc t₁ t₂ →
      ‖z - z₀‖ ^ 2 = r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁) → 0 ≤ v t z)
    (hsuper : ∀ t z, t ∈ Ioc t₁ t₂ →
      ‖z - z₀‖ ^ 2 < r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁) →
      ∑ i, ∑ j, a z i j * fderiv ℝ (fderiv ℝ (v t)) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (v t) z (b z) ≤ deriv (fun s ↦ v s z) t) :
    ∀ t z, t ∈ Icc t₁ t₂ →
      ‖z - z₀‖ ^ 2 ≤ r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁) →
      0 ≤ v t z := by
  let σ : ℝ → ℝ := fun t ↦ r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁)
  let D : Set (ℝ × EuclideanSpace ℝ ι) := {p | p.1 ∈ Icc t₁ t₂ ∧ ‖p.2 - z₀‖ ^ 2 ≤ σ p.1}
  obtain ⟨hD_comp, hD_sub⟩ := isCompact_parabolicCone ht hr₀ hrR z₀
  have hdt : 0 < t₂ - t₁ := sub_pos.mpr ht
  have hσ_cont : Continuous σ :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  intro t z ht_mem hz_mem
  by_contra hlt
  push Not at hlt
  let η : ℝ := (-v t z) / (2 * (t₂ - t₁))
  have hη : 0 < η := div_pos (neg_pos.mpr hlt) (mul_pos two_pos hdt)
  let w : ℝ × EuclideanSpace ℝ ι → ℝ := fun p ↦ Function.uncurry v p + η * (p.1 - t₁)
  have hw_cont : ContinuousOn w D :=
    hcont.add (continuousOn_const.mul (continuousOn_fst.sub continuousOn_const))
  have hw_neg : w (t, z) < 0 := by
    have hmul : η * (t - t₁) ≤ η * (t₂ - t₁) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right ht_mem.2 t₁) hη.le
    have hcalc : η * (t₂ - t₁) = (-v t z) / 2 := by
      dsimp only [η]
      field_simp [hdt.ne']
    change v t z + η * (t - t₁) < 0
    linarith only [hmul, hcalc, hlt]
  have htz_mem : (t, z) ∈ D := ⟨ht_mem, hz_mem⟩
  obtain ⟨⟨t_star, z_star⟩, hmem_star, hmin_star⟩ :=
    hD_comp.exists_isMinOn ⟨(t, z), htz_mem⟩ hw_cont
  have hw_star_neg : w (t_star, z_star) < 0 :=
    (hmin_star htz_mem).trans_lt hw_neg
  have ht_star_gt : t₁ < t_star := by
    rcases hmem_star.1.1.eq_or_lt with h0 | hgt
    · exfalso
      have ht0 : t_star = t₁ := h0.symm
      have hz0 : ‖z_star - z₀‖ ^ 2 ≤ r₀ ^ 2 := by
        have h : ‖z_star - z₀‖ ^ 2 ≤ σ t_star := hmem_star.2
        rw [ht0] at h
        simpa only [σ, sub_self, mul_zero, add_zero] using h
      have hv0 := hinit z_star hz0
      have hw0 : w (t_star, z_star) = v t₁ z_star := by
        change v t_star z_star + η * (t_star - t₁) = v t₁ z_star
        rw [ht0, sub_self, mul_zero, add_zero]
      linarith only [hv0, hw0, hw_star_neg]
    · exact hgt
  have ht_star_Ioc : t_star ∈ Ioc t₁ t₂ := ⟨ht_star_gt, hmem_star.1.2⟩
  have hz_star_lt : ‖z_star - z₀‖ ^ 2 < σ t_star := by
    rcases hmem_star.2.eq_or_lt with heq | hlt'
    · exfalso
      have hv0 := hlat t_star z_star hmem_star.1 heq
      have hterm : 0 ≤ η * (t_star - t₁) :=
        mul_nonneg hη.le (sub_nonneg.mpr hmem_star.1.1)
      have hw_star_neg' : v t_star z_star + η * (t_star - t₁) < 0 := hw_star_neg
      linarith only [hv0, hterm, hw_star_neg']
    · exact hlt'
  have hloc_z : IsLocalMin (v t_star) z_star := by
    have hopen : IsOpen {y : EuclideanSpace ℝ ι | ‖y - z₀‖ ^ 2 < σ t_star} :=
      isOpen_lt (((continuous_id.sub continuous_const).norm).pow 2) continuous_const
    filter_upwards [hopen.mem_nhds hz_star_lt] with y hy
    have hmem_y : (t_star, y) ∈ D := ⟨hmem_star.1, hy.le⟩
    have hmin_y : w (t_star, z_star) ≤ w (t_star, y) := hmin_star hmem_y
    have hmin_y' : v t_star z_star + η * (t_star - t₁) ≤ v t_star y + η * (t_star - t₁) := hmin_y
    linarith only [hmin_y']
  have hL_nn : 0 ≤ ∑ i, ∑ j, a z_star i j * fderiv ℝ (fderiv ℝ (v t_star)) z_star
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (v t_star) z_star (b z_star) :=
    sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isLocalMin (ha z_star (hD_sub hmem_star).2)
      (hcd t_star z_star ht_star_Ioc hz_star_lt) hloc_z
  have hloc_t : IsLocalMinOn (fun s ↦ v s z_star + η * (s - t₁)) (Iic t_star) t_star := by
    have hopen_t : IsOpen {s : ℝ | ‖z_star - z₀‖ ^ 2 < σ s} :=
      isOpen_lt continuous_const hσ_cont
    have hnhds1 : Icc t₁ t_star ∈ 𝓝[Iic t_star] t_star := Icc_mem_nhdsLE ht_star_gt
    have hnhds2 : {s : ℝ | ‖z_star - z₀‖ ^ 2 < σ s} ∈ 𝓝[Iic t_star] t_star :=
      nhdsWithin_le_nhds (hopen_t.mem_nhds hz_star_lt)
    filter_upwards [hnhds1, hnhds2] with s hs1 hs2
    have hmem_s : (s, z_star) ∈ D := ⟨⟨hs1.1, hs1.2.trans hmem_star.1.2⟩, hs2.le⟩
    exact hmin_star hmem_s
  have hderiv_t : HasDerivAt (fun s ↦ v s z_star + η * (s - t₁))
      (deriv (fun s ↦ v s z_star) t_star + η) t_star := by
    have hd1 := (hdiff t_star z_star ht_star_Ioc hz_star_lt).hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ η * (s - t₁)) η t_star := by
      simpa only [mul_one] using ((hasDerivAt_id' t_star).sub_const t₁).const_mul η
    exact hd1.fun_add hd2
  have hdt_le : deriv (fun s ↦ v s z_star) t_star + η ≤ 0 :=
    hloc_t.hasDerivWithinAt_Iic_nonpos hderiv_t.hasDerivWithinAt
  have hsup := hsuper t_star z_star ht_star_Ioc hz_star_lt
  linarith only [hL_nn, hsup, hdt_le, hη]

/-! ### 2. Explicit growing-cone barrier and 1-ball positivity propagation -/

omit [DecidableEq ι] in
/-- Time derivative of the growing-cone barrier. -/
private theorem coneBarrier_deriv_t (t₁ r₀ σ' α K t : ℝ) (z₀ z : EuclideanSpace ℝ ι) :
    deriv (fun s ↦ Real.exp (-K * (s - t₁)) *
        (Real.exp (α * (r₀ ^ 2 + σ' * (s - t₁) - ‖z - z₀‖ ^ 2)) - 1)) t =
      Real.exp (-K * (t - t₁)) *
        (α * σ' * Real.exp (α * (r₀ ^ 2 + σ' * (t - t₁) - ‖z - z₀‖ ^ 2)) -
          K * (Real.exp (α * (r₀ ^ 2 + σ' * (t - t₁) - ‖z - z₀‖ ^ 2)) - 1)) := by
  set C : ℝ := Real.exp (-K * (t - t₁))
  set E : ℝ := Real.exp (α * (r₀ ^ 2 + σ' * (t - t₁) - ‖z - z₀‖ ^ 2))
  have hdC : HasDerivAt (fun s ↦ Real.exp (-K * (s - t₁))) (-K * C) t := by
    have hlin : HasDerivAt (fun s ↦ -K * (s - t₁)) (-K) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).sub_const t₁).const_mul (-K)
    simpa only [C, mul_comm] using hlin.exp
  have hdE : HasDerivAt
      (fun s ↦ Real.exp (α * (r₀ ^ 2 + σ' * (s - t₁) - ‖z - z₀‖ ^ 2)) - 1) (α * σ' * E) t := by
    have hσ_d : HasDerivAt (fun s ↦ r₀ ^ 2 + σ' * (s - t₁)) σ' t := by
      have hlin : HasDerivAt (fun s ↦ σ' * (s - t₁)) σ' t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).sub_const t₁).const_mul σ'
      exact hlin.const_add (r₀ ^ 2)
    have harg : HasDerivAt (fun s ↦ α * (r₀ ^ 2 + σ' * (s - t₁) - ‖z - z₀‖ ^ 2)) (α * σ') t :=
      (hσ_d.sub_const _).const_mul α
    simpa only [E, mul_comm] using harg.exp.sub_const 1
  rw [(hdC.fun_mul hdE).deriv]
  ring

/-- Spatial elliptic operator applied to a fixed-time slice of the growing-cone barrier. -/
private theorem coneBarrier_elliptic (A : Matrix ι ι ℝ) (b z₀ z : EuclideanSpace ℝ ι)
    (C α s_val : ℝ) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun y ↦ C * (Real.exp (α * (s_val - ‖y - z₀‖ ^ 2)) - 1)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun y ↦ C * (Real.exp (α * (s_val - ‖y - z₀‖ ^ 2)) - 1)) z b =
      C * Real.exp (α * (s_val - ‖z - z₀‖ ^ 2)) *
        (4 * α ^ 2 * A.toQuadraticForm' (z - z₀) - 2 * α * A.trace - 2 * α * ⟪z - z₀, b⟫) := by
  let w : EuclideanSpace ℝ ι → ℝ := fun y ↦ C * (Real.exp (α * (s_val - ‖y - z₀‖ ^ 2)) - 1)
  change ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ w) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
    fderiv ℝ w z b = _
  set M_t : ℝ := C * Real.exp (α * s_val)
  set g : EuclideanSpace ℝ ι → ℝ := fun y ↦ Real.exp (-α * ‖y - z₀‖ ^ 2)
  have hwt : w = (fun _ ↦ -C) + M_t • g := by
    funext y
    simp only [w, M_t, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    have harg : α * s_val + -α * ‖y - z₀‖ ^ 2 = α * (s_val - ‖y - z₀‖ ^ 2) := by ring
    rw [harg]
    ring
  have hg_cd : ContDiffAt ℝ 2 g z :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp.contDiffAt
  rw [hwt, sum_mul_fderiv_fderiv_add_fderiv_add_smul contDiffAt_const hg_cd]
  simp only [fderiv_fun_const, _root_.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rw [sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq]
  have hME : M_t * Real.exp (-α * ‖z - z₀‖ ^ 2) = C * Real.exp (α * (s_val - ‖z - z₀‖ ^ 2)) := by
    dsimp only [M_t]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  calc M_t * ((4 * α ^ 2 * A.toQuadraticForm' (z - z₀) -
          2 * α * A.trace - 2 * α * ⟪z - z₀, b⟫) * Real.exp (-α * ‖z - z₀‖ ^ 2))
      = (M_t * Real.exp (-α * ‖z - z₀‖ ^ 2)) *
          (4 * α ^ 2 * A.toQuadraticForm' (z - z₀) - 2 * α * A.trace - 2 * α * ⟪z - z₀, b⟫) := by
        ring
    _ = _ := by rw [hME]

/-- Pure scalar inequality ensuring `∂_t w ≤ L w` in both the outer and inner radial zones. -/
private theorem coneBarrier_algebra {σ' B α K lam r₀ d s_val Q tr ip : ℝ}
    (hB : 0 < B) (hlam : 0 < lam) (hr₀ : 0 < r₀) (hd : 0 ≤ d)
    (hs_ge : r₀ ^ 2 ≤ s_val) (hd_lt : d ^ 2 < s_val)
    (hα_lo : 2 / r₀ ^ 2 ≤ α) (hα_hi : B / (lam * r₀ ^ 2) ≤ α) (hK : 2 * α * B ≤ K)
    (hlin : σ' + 2 * tr + 2 * ip ≤ B) (hQ : lam * d ^ 2 ≤ Q) :
    let E : ℝ := Real.exp (α * (s_val - d ^ 2))
    α * σ' * E - K * (E - 1) ≤ E * (4 * α ^ 2 * Q - 2 * α * tr - 2 * α * ip) := by
  intro E
  have hα : 0 < α := lt_of_lt_of_le (div_pos two_pos (sq_pos_of_pos hr₀)) hα_lo
  have hK_nn : 0 ≤ K := le_trans (mul_nonneg (mul_nonneg zero_le_two hα.le) hB.le) hK
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr (mul_pos hα (sub_pos.mpr hd_lt))
  have hlin_α : α * (σ' + 2 * tr + 2 * ip) ≤ α * B := mul_le_mul_of_nonneg_left hlin hα.le
  by_cases hrad : r₀ / 2 ≤ d
  · have hsq_ge : r₀ ^ 2 / 4 ≤ d ^ 2 := by
      have h1 : (r₀ / 2) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (half_pos hr₀).le hrad 2
      linarith only [h1]
    have hαB : B ≤ α * (lam * r₀ ^ 2) := (div_le_iff₀ (mul_pos hlam (sq_pos_of_pos hr₀))).mp hα_hi
    have hQ1 : lam * (r₀ ^ 2 / 4) ≤ Q :=
      (mul_le_mul_of_nonneg_left hsq_ge hlam.le).trans hQ
    have hQ2 : 4 * α ^ 2 * (lam * (r₀ ^ 2 / 4)) ≤ 4 * α ^ 2 * Q :=
      mul_le_mul_of_nonneg_left hQ1 (by positivity)
    have hQ3 : α * B ≤ 4 * α ^ 2 * (lam * (r₀ ^ 2 / 4)) := by
      have h1 := mul_le_mul_of_nonneg_left hαB hα.le
      linarith only [h1]
    have hdom : α * (σ' + 2 * tr + 2 * ip) ≤ 4 * α ^ 2 * Q :=
      hlin_α.trans (hQ3.trans hQ2)
    have hEdom : E * (α * (σ' + 2 * tr + 2 * ip)) ≤ E * (4 * α ^ 2 * Q) :=
      mul_le_mul_of_nonneg_left hdom hE_pos.le
    have hK_term : 0 ≤ K * (E - 1) := mul_nonneg hK_nn (sub_nonneg.mpr hE_gt1.le)
    linarith only [hEdom, hK_term]
  · push Not at hrad
    have hsq_lt : d ^ 2 ≤ r₀ ^ 2 / 2 := by
      have h1 : d ^ 2 ≤ (r₀ / 2) ^ 2 := pow_le_pow_left₀ hd hrad.le 2
      have h2 : (r₀ / 2) ^ 2 = r₀ ^ 2 / 4 := by ring
      have h3 : 0 ≤ r₀ ^ 2 := sq_nonneg r₀
      linarith only [h1, h2, h3]
    have hαr : 2 ≤ α * r₀ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hr₀)).mp hα_lo
    have harg_ge : 1 ≤ α * (s_val - d ^ 2) := by
      have h1 : r₀ ^ 2 / 2 ≤ s_val - d ^ 2 := by linarith only [hs_ge, hsq_lt]
      have h2 := mul_le_mul_of_nonneg_left h1 hα.le
      linarith only [h2, hαr]
    have hE_ge2 : 2 ≤ E := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      exact h2e.trans (Real.exp_le_exp.mpr harg_ge)
    have hK_dom : α * B * E ≤ K * (E - 1) := by
      have h1 : E ≤ 2 * (E - 1) := by linarith only [hE_ge2]
      have h2 : α * B * E ≤ (2 * α * B) * (E - 1) := by
        have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hα.le hB.le)
        linarith only [h3]
      exact h2.trans (mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr hE_gt1.le))
    have hQ_nn : 0 ≤ 4 * α ^ 2 * Q :=
      mul_nonneg (by positivity) ((mul_nonneg hlam.le (sq_nonneg d)).trans hQ)
    have hEQ_nn : 0 ≤ E * (4 * α ^ 2 * Q) := mul_nonneg hE_pos.le hQ_nn
    have hElin : E * (α * (σ' + 2 * tr + 2 * ip)) ≤ E * (α * B) :=
      mul_le_mul_of_nonneg_left hlin_α hE_pos.le
    linarith only [hK_dom, hEQ_nn, hElin]

/-- The explicit growing-cone exponential barrier
`w(t, z) = e^{-K(t - t₁)} (e^{α(σ(t) - ‖z - z₀‖²)} - 1)` is a parabolic subsolution
`∂_t w ≤ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ w + ∂_b w` on the interior and top of the growing cone whenever `α` and `K`
are chosen sufficiently large. -/
private theorem coneBarrier_subsolution {t₁ t₂ r₀ R lam Λ β : ℝ}
    (ht : t₁ < t₂) (hr₀ : 0 < r₀) (hrR : r₀ < R) (hlam : 0 < lam)
    {z₀ : EuclideanSpace ℝ ι}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ha : ∀ z ∈ closedBall z₀ R, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a z).toQuadraticForm' ξ)
    (htr : ∀ z ∈ closedBall z₀ R, (a z).trace ≤ Λ)
    (hb : ∀ z ∈ closedBall z₀ R, ‖b z‖ ≤ β)
    {α K : ℝ} (hα_lo : 2 / r₀ ^ 2 ≤ α)
    (hα_hi : ((R ^ 2 - r₀ ^ 2) / (t₂ - t₁) + 2 * |Λ| + 2 * R * |β|) / (lam * r₀ ^ 2) ≤ α)
    (hK : 2 * α * ((R ^ 2 - r₀ ^ 2) / (t₂ - t₁) + 2 * |Λ| + 2 * R * |β|) ≤ K)
    {t : ℝ} {z : EuclideanSpace ℝ ι} (ht_mem : t ∈ Ioc t₁ t₂)
    (hz_lt : ‖z - z₀‖ ^ 2 < r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁)) :
    deriv (fun s ↦ Real.exp (-K * (s - t₁)) *
        (Real.exp (α * (r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (s - t₁) -
          ‖z - z₀‖ ^ 2)) - 1)) t ≤
      ∑ i, ∑ j, a z i j * fderiv ℝ (fderiv ℝ fun y ↦ Real.exp (-K * (t - t₁)) *
          (Real.exp (α * (r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁) -
            ‖y - z₀‖ ^ 2)) - 1)) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (fun y ↦ Real.exp (-K * (t - t₁)) *
          (Real.exp (α * (r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁) -
            ‖y - z₀‖ ^ 2)) - 1)) z (b z) := by
  have hR : 0 < R := hr₀.trans hrR
  have hdt : 0 < t₂ - t₁ := sub_pos.mpr ht
  have hσ'_pos : 0 < (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) :=
    div_pos (sub_pos.mpr (sq_lt_sq' (by linarith only [hr₀, hrR]) hrR)) hdt
  have hB_pos : 0 < (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) + 2 * |Λ| + 2 * R * |β| := by positivity
  have hσ_ge : r₀ ^ 2 ≤ r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁) :=
    le_add_of_nonneg_right (mul_nonneg hσ'_pos.le (sub_nonneg.mpr ht_mem.1.le))
  have hz_ball : z ∈ closedBall z₀ R := by
    have hmul : (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁) ≤ R ^ 2 - r₀ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right ht_mem.2 t₁) hσ'_pos.le
      rwa [div_mul_cancel₀ _ hdt.ne'] at h1
    have hsq : ‖z - z₀‖ ^ 2 ≤ R ^ 2 := by linarith only [hz_lt, hmul]
    rw [mem_closedBall, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (z - z₀)), ← Real.sqrt_sq hR.le]
    exact Real.sqrt_le_sqrt hsq
  have htr_le : (a z).trace ≤ |Λ| := (htr z hz_ball).trans (le_abs_self Λ)
  have hinner_le : ⟪z - z₀, b z⟫ ≤ R * |β| := by
    have hnorm_le : ‖z - z₀‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz_ball
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul hnorm_le ((hb z hz_ball).trans (le_abs_self β)) (norm_nonneg _) hR.le)
  have h1 := coneBarrier_deriv_t t₁ r₀ ((R ^ 2 - r₀ ^ 2) / (t₂ - t₁)) α K t z₀ z
  have h2 := coneBarrier_elliptic (a z) (b z) z₀ z (Real.exp (-K * (t - t₁))) α
    (r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁))
  have hlin : (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) + 2 * (a z).trace + 2 * ⟪z - z₀, b z⟫ ≤
      (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) + 2 * |Λ| + 2 * R * |β| := by
    linarith only [htr_le, hinner_le]
  have hbr := coneBarrier_algebra hB_pos hlam hr₀ (norm_nonneg (z - z₀)) hσ_ge hz_lt
    hα_lo hα_hi hK hlin (ha z hz_ball (z - z₀))
  have hmul := mul_le_mul_of_nonneg_left hbr (Real.exp_pos (-K * (t - t₁))).le
  rw [← mul_assoc] at hmul
  exact h1.trans_le (hmul.trans_eq h2.symm)

/-- **Euclidean growing-cone positivity propagation.**
A nonnegative solution `u` of `∂_t u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ u + ∂_b u` on the compact growing cone with
uniformly elliptic coefficients `(a, b)` that is bounded below by `c₀ > 0` on `closedBall z₀ r₀`
at time `t₁` is strictly positive on `ball z₀ R` at time `t₂`. -/
theorem parabolic_cone_pos_of_pos_on_subBall {t₁ t₂ r₀ R lam Λ β c₀ : ℝ}
    (ht : t₁ < t₂) (hr₀ : 0 < r₀) (hrR : r₀ < R) (hlam : 0 < lam) (hc₀ : 0 < c₀)
    {z₀ : EuclideanSpace ℝ ι}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ha : ∀ z ∈ closedBall z₀ R, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a z).toQuadraticForm' ξ)
    (htr : ∀ z ∈ closedBall z₀ R, (a z).trace ≤ Λ)
    (hb : ∀ z ∈ closedBall z₀ R, ‖b z‖ ≤ β)
    {u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn (Function.uncurry u)
      {p : ℝ × EuclideanSpace ℝ ι |
        p.1 ∈ Icc t₁ t₂ ∧
          ‖p.2 - z₀‖ ^ 2 ≤ r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (p.1 - t₁)})
    (hdiff : ∀ t z, t ∈ Ioc t₁ t₂ →
      ‖z - z₀‖ ^ 2 < r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁) →
      DifferentiableAt ℝ (fun s ↦ u s z) t)
    (hcd : ∀ t z, t ∈ Ioc t₁ t₂ →
      ‖z - z₀‖ ^ 2 < r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁) →
      ContDiffAt ℝ 2 (u t) z)
    (hnn : ∀ t z, t ∈ Icc t₁ t₂ →
      ‖z - z₀‖ ^ 2 ≤ r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁) →
      0 ≤ u t z)
    (hinit : ∀ z ∈ closedBall z₀ r₀, c₀ ≤ u t₁ z)
    (hpde : ∀ t z, t ∈ Ioc t₁ t₂ →
      ‖z - z₀‖ ^ 2 < r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (t - t₁) →
      deriv (fun s ↦ u s z) t =
        ∑ i, ∑ j, a z i j * fderiv ℝ (fderiv ℝ (u t)) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (u t) z (b z)) :
    ∀ z ∈ ball z₀ R, 0 < u t₂ z := by
  have hR : 0 < R := hr₀.trans hrR
  have hdt : 0 < t₂ - t₁ := sub_pos.mpr ht
  set σ : ℝ → ℝ := fun s ↦ r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (s - t₁)
  set B : ℝ := (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) + 2 * |Λ| + 2 * R * |β|
  set α : ℝ := max (2 / r₀ ^ 2) (B / (lam * r₀ ^ 2))
  have hα_lo : 2 / r₀ ^ 2 ≤ α := le_max_left _ _
  have hα_hi : B / (lam * r₀ ^ 2) ≤ α := le_max_right _ _
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  set K : ℝ := 2 * α * B
  set ε : ℝ := c₀ * Real.exp (-α * r₀ ^ 2)
  have hε_pos : 0 < ε := mul_pos hc₀ (Real.exp_pos _)
  set w : ℝ → EuclideanSpace ℝ ι → ℝ :=
    fun s y ↦ Real.exp (-K * (s - t₁)) * (Real.exp (α * (σ s - ‖y - z₀‖ ^ 2)) - 1)
  set v : ℝ → EuclideanSpace ℝ ι → ℝ := fun s y ↦ u s y - ε * w s y
  have hσ_cont : Continuous σ :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hw_cont : Continuous (Function.uncurry w) := by
    have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦ Real.exp (-K * (p.1 - t₁))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))
    have h2 : Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦
        Real.exp (α * (σ p.1 - ‖p.2 - z₀‖ ^ 2)) - 1) :=
      (Real.continuous_exp.comp (continuous_const.mul ((hσ_cont.comp continuous_fst).sub
        (((continuous_snd.sub continuous_const).norm).pow 2)))).sub continuous_const
    exact h1.mul h2
  have hw_diff_t : ∀ t z, DifferentiableAt ℝ (fun s ↦ w s z) t := fun t z ↦ by
    have hd1 : DifferentiableAt ℝ (fun s ↦ Real.exp (-K * (s - t₁))) t :=
      (((differentiableAt_id.sub_const t₁).const_mul (-K)).exp)
    have hσ_d : DifferentiableAt ℝ σ t :=
      ((differentiableAt_id.sub_const t₁).const_mul _).const_add _
    have hd2 : DifferentiableAt ℝ (fun s ↦ Real.exp (α * (σ s - ‖z - z₀‖ ^ 2)) - 1) t :=
      (((hσ_d.sub_const _).const_mul α).exp).sub_const 1
    exact hd1.mul hd2
  have hw_cd_z : ∀ t z, ContDiffAt ℝ 2 (w t) z := fun t z ↦ by
    have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ ι ↦
        Real.exp (α * (σ t - ‖y - z₀‖ ^ 2)) - 1) :=
      ((contDiff_const.mul (contDiff_const.sub
        ((contDiff_id.sub contDiff_const).norm_sq ℝ))).exp).sub contDiff_const
    exact (contDiff_const.mul h1).contDiffAt
  have hv_nn := parabolic_cone_nonneg ht hr₀ hrR
    (fun z hz ξ ↦ (mul_nonneg hlam.le (sq_nonneg ‖ξ‖)).trans (ha z hz ξ))
    (v := v) (b := b)
    (hcont.sub (continuousOn_const.mul hw_cont.continuousOn))
    (fun t z ht' hz' ↦ (hdiff t z ht' hz').sub ((hw_diff_t t z).const_mul ε))
    (fun t z ht' hz' ↦ (hcd t z ht' hz').sub (contDiffAt_const.mul (hw_cd_z t z)))
    (fun z hz ↦ by
      have hz_cb : z ∈ closedBall z₀ r₀ := by
        rw [mem_closedBall, dist_eq_norm]
        nlinarith [norm_nonneg (z - z₀)]
      have hw_le : w t₁ z ≤ Real.exp (α * r₀ ^ 2) := by
        dsimp only [w, σ]
        simp only [sub_self, mul_zero, add_zero, Real.exp_zero, one_mul]
        have hexp : Real.exp (α * (r₀ ^ 2 - ‖z - z₀‖ ^ 2)) ≤ Real.exp (α * r₀ ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖z - z₀‖])
        linarith
      have hεw : ε * w t₁ z ≤ c₀ := by
        have h1 : ε * w t₁ z ≤ ε * Real.exp (α * r₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hw_le hε_pos.le
        have h2 : ε * Real.exp (α * r₀ ^ 2) = c₀ := by
          dsimp only [ε]
          rw [mul_assoc, ← Real.exp_add]
          simp
        linarith
      have hu0 := hinit z hz_cb
      dsimp only [v]
      linarith)
    (fun t z ht' heq ↦ by
      have hw0 : w t z = 0 := by
        dsimp only [w, σ]
        rw [← heq, sub_self, mul_zero, Real.exp_zero, sub_self, mul_zero]
      dsimp only [v]
      rw [hw0, mul_zero, sub_zero]
      exact hnn t z ht' heq.le)
    (fun t z ht' hz' ↦ by
      have hvt : v t = u t + (-ε) • w t := by
        funext y
        simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hvt, sum_mul_fderiv_fderiv_add_fderiv_add_smul (hcd t z ht' hz') (hw_cd_z t z)]
      have hdv : deriv (fun s ↦ v s z) t =
          deriv (fun s ↦ u s z) t - ε * deriv (fun s ↦ w s z) t := by
        have hsub_d := (hdiff t z ht' hz').hasDerivAt.fun_sub
          ((hw_diff_t t z).hasDerivAt.const_mul ε)
        exact hsub_d.deriv
      rw [hdv, hpde t z ht' hz']
      have hbar := coneBarrier_subsolution ht hr₀ hrR hlam ha htr hb hα_lo hα_hi le_rfl ht' hz'
      nlinarith [mul_le_mul_of_nonneg_left hbar hε_pos.le])
  intro z hz_ball
  have hz_lt : ‖z - z₀‖ ^ 2 < R ^ 2 := by
    rw [mem_ball, dist_eq_norm] at hz_ball
    nlinarith [norm_nonneg (z - z₀)]
  have hσ_t₂ : σ t₂ = R ^ 2 := by
    dsimp only [σ]
    rw [div_mul_cancel₀ _ hdt.ne']
    ring
  have hv_pos := hv_nn t₂ z ⟨ht.le, le_rfl⟩ (by
    change ‖z - z₀‖ ^ 2 ≤ σ t₂
    rw [hσ_t₂]
    exact hz_lt.le)
  have hw_pos : 0 < w t₂ z := by
    dsimp only [w]
    rw [hσ_t₂]
    refine mul_pos (Real.exp_pos _) (sub_pos.mpr ?_)
    exact Real.one_lt_exp_iff.mpr (mul_pos hα_pos (sub_pos.mpr hz_lt))
  dsimp only [v] at hv_pos
  nlinarith [mul_pos hε_pos hw_pos]

end GrowingCone

/-! ### 3. Local coordinate non-divergence representation of `laplaceBeltrami` -/

section ChartCoordinates

private theorem posDef_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A⁻¹.PosDef := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hsymm : A⁻¹ᴴ = A⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hA.isHermitian.eq]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
  set y : ι → ℝ := A⁻¹ *ᵥ x
  have hAy : A *ᵥ y = x := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, hmul, one_mulVec]
  have hy : y ≠ 0 := fun h0 ↦ hx (by rw [← hAy, h0, Matrix.mulVec_zero])
  have heq : star x ⬝ᵥ (A⁻¹ *ᵥ x) = star y ⬝ᵥ (A *ᵥ y) := by
    change star x ⬝ᵥ y = star y ⬝ᵥ (A *ᵥ y)
    rw [← hAy, star_trivial, star_trivial, dotProduct_comm (A *ᵥ y) y]
  rw [heq]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hy

private theorem posDef_submatrix_of_posDef {ι ι' : Type*} [Finite ι] [Finite ι']
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (e : ι' ≃ ι) :
    (A.submatrix e e).PosDef := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype ι' := Fintype.ofFinite ι'
  have hsymm : (A.submatrix e e)ᴴ = A.submatrix e e := by
    ext i j
    have h := congrFun (congrFun hA.isHermitian.eq (e i)) (e j)
    simpa [Matrix.conjTranspose_apply] using h
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
  set y : ι → ℝ := x ∘ e.symm
  have hy : y ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by
    have := congrFun h0 (e i)
    simpa [y] using this)
  have heq : star x ⬝ᵥ ((A.submatrix e e) *ᵥ x) = star y ⬝ᵥ (A *ᵥ y) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [y, Function.comp_apply, Equiv.symm_apply_apply]
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
  rw [heq]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hy

private theorem exists_lower_ellipticity_on_compact {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hcont : ∀ i j, ContinuousOn (fun z ↦ a z i j) K)
    (hpos : ∀ z ∈ K, (a z).PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ K, ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a z).toQuadraticForm' ξ := by
  by_cases hKne : K.Nonempty
  · let q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
      fun p ↦ (WithLp.ofLp p.2) ⬝ᵥ (a p.1 *ᵥ WithLp.ofLp p.2)
    have hq_cont : ContinuousOn q (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1) := by
      have heq : q = fun p ↦ ∑ i, ∑ j, p.2 i * (a p.1 i j * p.2 j) := by
        funext p
        simp only [q, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [heq]
      refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
      have hcoord : ∀ k, ContinuousOn
          (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2 k)
          (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1) := fun k ↦
        ((EuclideanSpace.proj k).continuous.comp continuous_snd).continuousOn
      have ha_ij : ContinuousOn
          (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ a p.1 i j)
          (K ×ˢ sphere (0 : EuclideanSpace ℝ ι) 1) :=
        (hcont i j).comp continuousOn_fst (fun _ hp ↦ hp.1)
      exact (hcoord i).mul (ha_ij.mul (hcoord j))
    obtain ⟨⟨z₀, ξ₀⟩, hmem₀, hmin⟩ := (hK.prod (isCompact_sphere 0 1)).exists_isMinOn
      (hKne.prod (NormedSpace.sphere_nonempty.mpr zero_le_one)) hq_cont
    refine ⟨q (z₀, ξ₀), ?_, fun z hz ξ ↦ ?_⟩
    · have hξ₀_ne : (WithLp.ofLp ξ₀ : ι → ℝ) ≠ 0 := by
        intro h0
        have hnorm : ‖ξ₀‖ = 1 := by simpa using hmem₀.2
        have hξ0 : ξ₀ = 0 := WithLp.ofLp_injective 2 h0
        rw [hξ0, norm_zero] at hnorm
        exact zero_ne_one hnorm
      simpa only [q, star_trivial] using
        (Matrix.posDef_iff_dotProduct_mulVec.mp (hpos z₀ hmem₀.1)).2 hξ₀_ne
    · by_cases hξ : ξ = 0
      · subst hξ; simp
      · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        set u : EuclideanSpace ℝ ι := ‖ξ‖⁻¹ • ξ
        have hu_mem : u ∈ sphere (0 : EuclideanSpace ℝ ι) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hnorm_pos.ne']
        have hscale : q (z, ξ) = ‖ξ‖ ^ 2 * q (z, u) := by
          have hξu : ξ = ‖ξ‖ • u := by
            dsimp only [u]
            rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
          dsimp only [q]
          conv_lhs => rw [hξu]
          rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, smul_eq_mul]
          ring
        rw [Matrix.toQuadraticForm'_apply]
        change q (z₀, ξ₀) * ‖ξ‖ ^ 2 ≤ q (z, ξ)
        rw [hscale, mul_comm (q (z₀, ξ₀))]
        exact mul_le_mul_of_nonneg_left (hmin ⟨hz, hu_mem⟩) (sq_nonneg ‖ξ‖)
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨1, zero_lt_one, fun _ h ↦ h.elim⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {n : ℕ}

private def chartEucEquiv (hdim : Module.finrank ℝ E = n + 1) :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (((Module.finBasis ℝ E).reindex (finCongr hdim)).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm).toContinuousLinearEquiv

private theorem chartEucEquiv_symm_single (hdim : Module.finrank ℝ E = n + 1) (i : Fin (n + 1)) :
    (chartEucEquiv hdim).symm (EuclideanSpace.single i 1) =
      Module.finBasis ℝ E ((finCongr hdim).symm i) := by
  apply (chartEucEquiv hdim).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have hre : Module.finBasis ℝ E ((finCongr hdim).symm i) =
      ((Module.finBasis ℝ E).reindex (finCongr hdim)) i := by
    simp [Module.Basis.reindex_apply]
  ext j
  rw [hre]
  change (EuclideanSpace.single i (1 : ℝ)) j =
    (((Module.finBasis ℝ E).reindex (finCongr hdim)).equivFun
      (((Module.finBasis ℝ E).reindex (finCongr hdim)) i)) j
  rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply,
    PiLp.single_apply]

variable (I) in
private def toEuc (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    M → EuclideanSpace ℝ (Fin (n + 1)) :=
  chartEucEquiv hdim ∘ extChartAt I α

variable (I) in
private def fromEuc (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    EuclideanSpace ℝ (Fin (n + 1)) → M :=
  (extChartAt I α).symm ∘ (chartEucEquiv hdim).symm

variable (I) in
private def eucTarget (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  (chartEucEquiv hdim).symm ⁻¹' (extChartAt I α).target

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem isOpen_eucTarget (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    IsOpen (eucTarget I hdim α) :=
  (isOpen_extChartAt_target (I := I) α).preimage (chartEucEquiv hdim).symm.continuous

omit [I.Boundaryless] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem toEuc_mem_eucTarget (hdim : Module.finrank ℝ E = n + 1) {α y : M}
    (hy : y ∈ (chartAt H α).source) :
    toEuc I hdim α y ∈ eucTarget I hdim α := by
  change (chartEucEquiv hdim).symm (chartEucEquiv hdim (extChartAt I α y)) ∈
    (extChartAt I α).target
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I α).map_source (by rwa [extChartAt_source])

omit [I.Boundaryless] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem fromEuc_mem_chart_source (hdim : Module.finrank ℝ E = n + 1) {α : M}
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ eucTarget I hdim α) :
    fromEuc I hdim α z ∈ (chartAt H α).source := by
  have hmem := (extChartAt I α).map_target hz
  rwa [extChartAt_source] at hmem

omit [I.Boundaryless] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem fromEuc_toEuc (hdim : Module.finrank ℝ E = n + 1) {α y : M}
    (hy : y ∈ (chartAt H α).source) :
    fromEuc I hdim α (toEuc I hdim α y) = y := by
  change (extChartAt I α).symm ((chartEucEquiv hdim).symm
    (chartEucEquiv hdim (extChartAt I α y))) = y
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I α).left_inv (by rwa [extChartAt_source])

omit [I.Boundaryless] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem toEuc_fromEuc (hdim : Module.finrank ℝ E = n + 1) {α : M}
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ eucTarget I hdim α) :
    toEuc I hdim α (fromEuc I hdim α z) = z := by
  change chartEucEquiv hdim (extChartAt I α ((extChartAt I α).symm
    ((chartEucEquiv hdim).symm z))) = z
  rw [(extChartAt I α).right_inv hz, ContinuousLinearEquiv.apply_symm_apply]

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiffOn_toEuc (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (toEuc I hdim α) (chartAt H α).source :=
  (chartEucEquiv hdim).contDiff.contMDiff.comp_contMDiffOn
    (by simpa only [extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := α))

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiffOn_fromEuc (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞
      (fromEuc I hdim α) (eucTarget I hdim α) :=
  (contMDiffOn_extChartAt_symm (I := I) α).comp
    (chartEucEquiv hdim).symm.contDiff.contMDiff.contMDiffOn (fun _ hz ↦ hz)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contDiffAt_comp_fromEuc (hdim : Module.finrank ℝ E = n + 1) {α : M}
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ eucTarget I hdim α)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f (fromEuc I hdim α z)) :
    ContDiffAt ℝ 2 (f ∘ fromEuc I hdim α) z :=
  contMDiffAt_iff_contDiffAt.mp <| hf.comp z
    (((contMDiffOn_fromEuc hdim α).of_le (by simp)).contMDiffAt
      ((isOpen_eucTarget hdim α).mem_nhds hz))

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mvfderiv_chartLocalFrame_fromEuc (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {y : M} (hy : y ∈ (chartAt H α).source) {f : M → ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ) f y) (i : Fin (n + 1)) :
    mvfderiv I f y (chartLocalFrame (I := I) α ((finCongr hdim).symm i) y) =
      fderiv ℝ (f ∘ fromEuc I hdim α) (toEuc I hdim α y) (EuclideanSpace.single i 1) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [chartLocalFrame_def,
    (Module.finBasis ℝ E).mvfderiv_localFrame_trivializationAt_eq_fderivWithin α hy f,
    I.range_eq_univ, fderivWithin_univ]
  have hsymm_eq : (chartEucEquiv hdim).symm (toEuc I hdim α y) = extChartAt I α y :=
    (chartEucEquiv hdim).symm_apply_apply _
  have hdiff_ext : DifferentiableAt ℝ (f ∘ (extChartAt I α).symm)
      ((chartEucEquiv hdim).symm (toEuc I hdim α y)) := by
    rw [hsymm_eq]
    have hmem : extChartAt I α y ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source (by rwa [extChartAt_source])
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I α).symm (extChartAt I α y) := by
      have h := mdifferentiableWithinAt_extChartAt_symm (I := I) hmem
      rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
    have hy' : (extChartAt I α).symm (extChartAt I α y) = y :=
      (extChartAt I α).left_inv (by rwa [extChartAt_source])
    exact mdifferentiableAt_iff_differentiableAt.mp ((hy'.symm ▸ hf).comp _ hsymm)
  have hcomp := (hdiff_ext.hasFDerivAt.comp (toEuc I hdim α y)
    (chartEucEquiv hdim).symm.hasFDerivAt).fderiv
  rw [hsymm_eq] at hcomp
  have hfun : (f ∘ (extChartAt I α).symm) ∘ (chartEucEquiv hdim).symm = f ∘ fromEuc I hdim α := rfl
  rw [hfun] at hcomp
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    chartEucEquiv_symm_single]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem localFrameCoeff_mgradient (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    {f : M → ℝ} (k : Fin (Module.finrank ℝ E)) :
    (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
        (mgradient I f y) =
      ∑ j, chartInvGramMatrix (I := I) α y k j *
        mvfderiv I f y (chartLocalFrame (I := I) α j y) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  have hexp := (sum_inner_chartDualFrame_smul (I := I) α hy (mgradient I f y)).1
  conv_lhs => rw [← hexp]
  rw [map_sum]
  have hcoeff : ∀ j,
      (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
        (inner ℝ (chartDualFrame (I := I) α j y) (mgradient I f y) •
          chartLocalFrame (I := I) α j y) =
      if k = j then inner ℝ (chartDualFrame (I := I) α j y) (mgradient I f y) else 0 :=
    fun j ↦ by
      rw [map_smul, chartLocalFrame_def, localFrameCoeff_localFrame (Module.finBasis ℝ E) hy_base]
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]; exact mul_one _
      · simp only [hkj, ↓reduceIte]; exact mul_zero _
  simp_rw [hcoeff]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, chartDualFrame_apply,
    sum_inner, real_inner_smul_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, inner_mgradient]

variable (I) in
private def eucMetricInv (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (chartInvGramMatrix (I := I) α (fromEuc I hdim α z)).submatrix
    (finCongr hdim).symm (finCongr hdim).symm

variable (I) in
private def eucDensity (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  chartVolumeDensity (I := I) α (fromEuc I hdim α z)

variable (I) in
private def eucDivMatrix (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  eucDensity I hdim α z • eucMetricInv I hdim α z

variable (I) in
private def eucDrift (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ∑ j, ((eucDensity I hdim α z)⁻¹ *
    ∑ i, fderiv ℝ (fun w ↦ eucDivMatrix I hdim α w i j) z (EuclideanSpace.single i 1)) •
      EuclideanSpace.single j 1

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem eucDensity_pos (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ eucTarget I hdim α) :
    0 < eucDensity I hdim α z :=
  chartVolumeDensity_pos (I := I) α (by
    simpa only [TangentBundle.trivializationAt_baseSet] using fromEuc_mem_chart_source hdim hz)

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem posDef_eucMetricInv (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ eucTarget I hdim α) :
    (eucMetricInv I hdim α z).PosDef := by
  have hbase : fromEuc I hdim α z ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using fromEuc_mem_chart_source hdim hz
  dsimp only [eucMetricInv]
  rw [chartInvGramMatrix_def]
  exact posDef_submatrix_of_posDef
    (posDef_inv_of_posDef (posDef_chartGramMatrix (I := I) α hbase)) (finCongr hdim).symm

omit [I.Boundaryless] in
private theorem contDiffOn_eucMetricInv_entry (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (i j : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun z ↦ eucMetricInv I hdim α z i j) (eucTarget I hdim α) := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hinv := contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) α
    ((finCongr hdim).symm i) ((finCongr hdim).symm j)
  refine contMDiffOn_iff_contDiffOn.mp ?_
  exact hinv.comp (contMDiffOn_fromEuc hdim α) fun z hz ↦
    show fromEuc I hdim α z ∈ (trivializationAt E (TangentSpace I) α).baseSet by
      simpa only [TangentBundle.trivializationAt_baseSet] using fromEuc_mem_chart_source hdim hz

omit [I.Boundaryless] in
private theorem contDiffOn_eucDensity (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    ContDiffOn ℝ ∞ (eucDensity I hdim α) (eucTarget I hdim α) := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hρ := contMDiffOn_chartVolumeDensity (I := I) (n := ∞) α
  refine contMDiffOn_iff_contDiffOn.mp ?_
  exact hρ.comp (contMDiffOn_fromEuc hdim α) fun z hz ↦
    show fromEuc I hdim α z ∈ (trivializationAt E (TangentSpace I) α).baseSet by
      simpa only [TangentBundle.trivializationAt_baseSet] using fromEuc_mem_chart_source hdim hz

omit [I.Boundaryless] in
private theorem contDiffOn_eucDivMatrix_entry (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (i j : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun z ↦ eucDivMatrix I hdim α z i j) (eucTarget I hdim α) :=
  (contDiffOn_eucDensity hdim α).mul (contDiffOn_eucMetricInv_entry hdim α i j)

private theorem continuousOn_eucDrift (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    ContinuousOn (eucDrift I hdim α) (eucTarget I hdim α) := by
  refine continuousOn_finsetSum _ fun j _ ↦ ?_
  have hinv : ContinuousOn (fun z ↦ (eucDensity I hdim α z)⁻¹) (eucTarget I hdim α) :=
    (contDiffOn_eucDensity hdim α).continuousOn.inv₀ fun z hz ↦ (eucDensity_pos hdim α hz).ne'
  have hsum : ContinuousOn (fun z ↦ ∑ i, fderiv ℝ (fun w ↦ eucDivMatrix I hdim α w i j) z
      (EuclideanSpace.single i 1)) (eucTarget I hdim α) := by
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    have hd : ContDiffOn ℝ 1 (fun z ↦ eucDivMatrix I hdim α z i j) (eucTarget I hdim α) :=
      (contDiffOn_eucDivMatrix_entry hdim α i j).of_le (by simp)
    have hfd : ContinuousOn (fderiv ℝ (fun z ↦ eucDivMatrix I hdim α z i j))
        (eucTarget I hdim α) :=
      hd.continuousOn_fderiv_of_isOpen (isOpen_eucTarget hdim α) le_rfl
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i 1)).continuous.comp_continuousOn hfd
  exact (hinv.mul hsum).smul continuousOn_const

private theorem exists_euc_bounds_on_compact (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    (hKsub : K ⊆ eucTarget I hdim α) :
    ∃ (lam Λ β : ℝ), 0 < lam ∧
      (∀ z ∈ K, ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)),
        lam * ‖ξ‖ ^ 2 ≤ (eucMetricInv I hdim α z).toQuadraticForm' ξ) ∧
      (∀ z ∈ K, (eucMetricInv I hdim α z).trace ≤ Λ) ∧
      (∀ z ∈ K, ‖eucDrift I hdim α z‖ ≤ β) := by
  obtain ⟨lam, hlam, hA⟩ := exists_lower_ellipticity_on_compact hK
    (fun i j ↦ ((contDiffOn_eucMetricInv_entry hdim α i j).mono hKsub).continuousOn)
    (fun _ hz ↦ posDef_eucMetricInv hdim α (hKsub hz))
  have htr_cont : ContinuousOn (fun z ↦ (eucMetricInv I hdim α z).trace) K := by
    have hfun : (fun z ↦ (eucMetricInv I hdim α z).trace) =
        fun z ↦ ∑ i, eucMetricInv I hdim α z i i := funext fun _ ↦ rfl
    rw [hfun]
    exact continuousOn_finsetSum _ fun i _ ↦
      ((contDiffOn_eucMetricInv_entry hdim α i i).mono hKsub).continuousOn
  have hb_cont : ContinuousOn (fun z ↦ ‖eucDrift I hdim α z‖) K :=
    ((continuousOn_eucDrift hdim α).mono hKsub).norm
  by_cases hKne : K.Nonempty
  · obtain ⟨z₁, -, hz₁⟩ := hK.exists_isMaxOn hKne htr_cont
    obtain ⟨z₂, -, hz₂⟩ := hK.exists_isMaxOn hKne hb_cont
    exact ⟨lam, (eucMetricInv I hdim α z₁).trace, ‖eucDrift I hdim α z₂‖, hlam,
      hA, fun _ hz ↦ hz₁ hz, fun _ hz ↦ hz₂ hz⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨lam, 0, 0, hlam, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

private theorem laplaceBeltrami_eq_euc_nondivergence (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {y : M} (hy : y ∈ (chartAt H α).source) {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f y) :
    laplaceBeltrami I f y =
      ∑ i, ∑ j, eucMetricInv I hdim α (toEuc I hdim α y) i j *
          fderiv ℝ (fderiv ℝ (f ∘ fromEuc I hdim α)) (toEuc I hdim α y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (f ∘ fromEuc I hdim α) (toEuc I hdim α y)
          (eucDrift I hdim α (toEuc I hdim α y)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set z₀ := toEuc I hdim α y
  have hz₀ : z₀ ∈ eucTarget I hdim α := toEuc_mem_eucTarget hdim hy
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  have hgrad_c1 : ContMDiffAt I I.tangent 1
      (fun x ↦ TotalSpace.mk' E x (mgradient I f x)) y :=
    contMDiffAt_mgradient (I := I) (f := f) (x := y) (n := 1)
      (by simpa only [one_add_one_eq_two] using hf)
  have hgrad_mdiff : MDiffAt (T% (mgradient I f)) y := hgrad_c1.mdifferentiableAt one_ne_zero
  have hu_c2 : ContDiffAt ℝ 2 (f ∘ fromEuc I hdim α) z₀ :=
    contDiffAt_comp_fromEuc hdim hz₀ (by simpa only [z₀, fromEuc_toEuc hdim hy] using hf)
  have hdu_diff : DifferentiableAt ℝ (fderiv ℝ (f ∘ fromEuc I hdim α)) z₀ :=
    (hu_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ha_diff : ∀ i j, DifferentiableAt ℝ (fun w ↦ eucDivMatrix I hdim α w i j) z₀ :=
    fun i j ↦ ((contDiffOn_eucDivMatrix_entry hdim α i j).contDiffAt
      ((isOpen_eucTarget hdim α).mem_nhds hz₀)).differentiableAt (by simp)
  have hdiv : chartVolumeDensity (I := I) α y * laplaceBeltrami I f y =
      ∑ i, ∑ j, (fderiv ℝ (fun w ↦ eucDivMatrix I hdim α w i j) z₀ (EuclideanSpace.single i 1) *
          fderiv ℝ (f ∘ fromEuc I hdim α) z₀ (EuclideanSpace.single j 1) +
        eucDivMatrix I hdim α z₀ i j * fderiv ℝ (fderiv ℝ (f ∘ fromEuc I hdim α)) z₀
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    rw [laplaceBeltrami_def, chartVolumeDensity_mul_divergence α hy_base hgrad_mdiff,
      ← (finCongr hdim).symm.sum_comp]
    have hf_ev : ∀ᶠ x in 𝓝 y, MDifferentiableAt I 𝓘(ℝ) f x :=
      hf.eventually_mdifferentiableAt two_ne_zero
    have hsrc_ev : ∀ᶠ x in 𝓝 y, x ∈ (chartAt H α).source := (chartAt H α).open_source.mem_nhds hy
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set ψ_i : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun w ↦
      ∑ j, eucDivMatrix I hdim α w i j *
        fderiv ℝ (f ∘ fromEuc I hdim α) w (EuclideanSpace.single j 1)
    have hψ_eq_ev : (fun x ↦ chartVolumeDensity (I := I) α x *
        (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E)
          ((finCongr hdim).symm i) x (mgradient I f x)) =ᶠ[𝓝 y] ψ_i ∘ toEuc I hdim α := by
      filter_upwards [hf_ev, hsrc_ev] with x hfx hx
      dsimp only [ψ_i, Function.comp_apply]
      rw [localFrameCoeff_mgradient α hx, ← (finCongr hdim).symm.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mvfderiv_chartLocalFrame_fromEuc hdim α hx hfx j]
      dsimp only [eucDivMatrix, eucDensity, eucMetricInv]
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, fromEuc_toEuc hdim hx]
      ring
    have hd_j : ∀ j, DifferentiableAt ℝ
        (fun w ↦ fderiv ℝ (f ∘ fromEuc I hdim α) w (EuclideanSpace.single j 1)) z₀ :=
      fun j ↦ hdu_diff.clm_apply (differentiableAt_const _)
    have hd_prod : ∀ j, DifferentiableAt ℝ (fun w ↦ eucDivMatrix I hdim α w i j *
        fderiv ℝ (f ∘ fromEuc I hdim α) w (EuclideanSpace.single j 1)) z₀ :=
      fun j ↦ (ha_diff i j).mul (hd_j j)
    have hψ_diff : DifferentiableAt ℝ ψ_i z₀ := DifferentiableAt.fun_sum fun j _ ↦ hd_prod j
    have hψ_comp_mdiff : MDifferentiableAt I 𝓘(ℝ) (ψ_i ∘ toEuc I hdim α) y :=
      hψ_diff.mdifferentiableAt.comp y (((contMDiffOn_toEuc hdim α).contMDiffAt
        ((chartAt H α).open_source.mem_nhds hy)).mdifferentiableAt (by simp))
    rw [hψ_eq_ev.mvfderiv_eq, mvfderiv_chartLocalFrame_fromEuc hdim α hy hψ_comp_mdiff i]
    have hcomp_ev : (ψ_i ∘ toEuc I hdim α) ∘ fromEuc I hdim α =ᶠ[𝓝 z₀] ψ_i := by
      filter_upwards [(isOpen_eucTarget hdim α).mem_nhds hz₀] with w hw
      simp only [Function.comp_apply, toEuc_fromEuc hdim hw]
    rw [hcomp_ev.fderiv_eq]
    dsimp only [ψ_i]
    rw [fderiv_fun_sum fun j _ ↦ hd_prod j, _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fun_mul (ha_diff i j) (hd_j j), _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      fderiv_clm_apply_const_apply hdu_diff]
    ring
  have hρ_eq : eucDensity I hdim α z₀ = chartVolumeDensity (I := I) α y := by
    dsimp only [eucDensity, z₀]
    rw [fromEuc_toEuc hdim hy]
  have hρ_pos : 0 < chartVolumeDensity (I := I) α y := by
    rw [← hρ_eq]; exact eucDensity_pos hdim α hz₀
  apply mul_left_cancel₀ hρ_pos.ne'
  rw [hdiv, ← hρ_eq]
  have hdrift : fderiv ℝ (f ∘ fromEuc I hdim α) z₀ (eucDrift I hdim α z₀) =
      (eucDensity I hdim α z₀)⁻¹ *
        ∑ j, (∑ i, fderiv ℝ (fun w ↦ eucDivMatrix I hdim α w i j) z₀
          (EuclideanSpace.single i 1)) *
          fderiv ℝ (f ∘ fromEuc I hdim α) z₀ (EuclideanSpace.single j 1) := by
    dsimp only [eucDrift]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_assoc]
  rw [hdrift, mul_add, ← mul_assoc, mul_inv_cancel₀ (eucDensity_pos hdim α hz₀).ne', one_mul]
  simp_rw [Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [eucDivMatrix]
    rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]

end ChartCoordinates

/-! ### 4. Strict positivity on connected smooth boundaryless Riemannian manifolds -/

section ManifoldPositivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- One-ball positivity propagation in a Riemannian chart. -/
private theorem heat_pos_on_chartBall_of_pos_on_subBall
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {u : M → ℝ → ℝ}
    (hu_smooth : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ u q.1 q.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    (hu_nn : ∀ x t, 0 < t → 0 ≤ u x t)
    (hu_heat : ∀ x t, 0 < t →
      deriv (fun s ↦ u x s) t = laplaceBeltrami I (fun z ↦ u z t) x)
    (α : M) {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₀ R t₁ t₂ c₀ : ℝ}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hsub : closedBall z₀ R ⊆ eucTarget I hdim α)
    (ht₁ : 0 < t₁) (ht : t₁ < t₂) (hc₀ : 0 < c₀)
    (hinit : ∀ z ∈ closedBall z₀ r₀, c₀ ≤ u (fromEuc I hdim α z) t₁) :
    ∀ z ∈ ball z₀ R, 0 < u (fromEuc I hdim α z) t₂ := by
  have hR : 0 < R := hr₀.trans hrR
  have hdt : 0 < t₂ - t₁ := sub_pos.mpr ht
  obtain ⟨lam, Λ, β, hlam, hA, htr, hb⟩ :=
    exists_euc_bounds_on_compact hdim α (isCompact_closedBall z₀ R) hsub
  set u_coord : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun t z ↦ u (fromEuc I hdim α z) t
  set σ : ℝ → ℝ := fun s ↦ r₀ ^ 2 + (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) * (s - t₁)
  set D : Set (ℝ × EuclideanSpace ℝ (Fin (n + 1))) :=
    {p | p.1 ∈ Icc t₁ t₂ ∧ ‖p.2 - z₀‖ ^ 2 ≤ σ p.1}
  have hσ_le : ∀ t ∈ Icc t₁ t₂, σ t ≤ R ^ 2 := fun t ht' ↦ by
    have hslope : 0 ≤ (R ^ 2 - r₀ ^ 2) / (t₂ - t₁) := div_nonneg (by nlinarith) hdt.le
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right ht'.2 t₁) hslope
    rw [div_mul_cancel₀ _ hdt.ne'] at hmul
    dsimp only [σ]
    linarith
  have hD_ball : ∀ p ∈ D, p.2 ∈ closedBall z₀ R := fun p hp ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have hsq : ‖p.2 - z₀‖ ^ 2 ≤ R ^ 2 := hp.2.trans (hσ_le p.1 hp.1)
    nlinarith [norm_nonneg (p.2 - z₀)]
  have hcont : ContinuousOn (Function.uncurry u_coord) D := by
    have hmap : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦ (fromEuc I hdim α p.2, p.1)) D :=
      ((contMDiffOn_fromEuc hdim α).continuousOn.comp continuousOn_snd
        (fun p hp ↦ hsub (hD_ball p hp))).prodMk continuousOn_fst
    exact hu_smooth.continuousOn.comp hmap fun p hp ↦
      ⟨mem_univ _, ht₁.trans_le hp.1.1⟩
  have hu_at : ∀ x t, 0 < t →
      ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ u q.1 q.2) (x, t) :=
    fun x t ht0 ↦ hu_smooth.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ x, ht0⟩)
  have hdiff : ∀ t z, t ∈ Ioc t₁ t₂ → ‖z - z₀‖ ^ 2 < σ t →
      DifferentiableAt ℝ (fun s ↦ u_coord s z) t := fun t z ht' _ ↦ by
    have hslice : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s ↦ u (fromEuc I hdim α z) s) t :=
      (hu_at (fromEuc I hdim α z) t (ht₁.trans ht'.1)).comp t
        (contMDiffAt_const.prodMk contMDiffAt_id)
    exact (contMDiffAt_iff_contDiffAt.mp hslice).differentiableAt (by simp)
  have hcd_m : ∀ t z, t ∈ Ioc t₁ t₂ → ‖z - z₀‖ ^ 2 < σ t →
      ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ u y t) (fromEuc I hdim α z) := fun t z ht' _ ↦ by
    have hslice : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ u y t) (fromEuc I hdim α z) :=
      (hu_at (fromEuc I hdim α z) t (ht₁.trans ht'.1)).comp (fromEuc I hdim α z)
        (contMDiffAt_id.prodMk contMDiffAt_const)
    exact hslice.of_le (by simp)
  have hcd : ∀ t z, t ∈ Ioc t₁ t₂ → ‖z - z₀‖ ^ 2 < σ t → ContDiffAt ℝ 2 (u_coord t) z :=
    fun t z ht' hz' ↦
      contDiffAt_comp_fromEuc hdim (hsub (hD_ball (t, z) ⟨⟨ht'.1.le, ht'.2⟩, hz'.le⟩))
        (hcd_m t z ht' hz')
  have hnn : ∀ t z, t ∈ Icc t₁ t₂ → ‖z - z₀‖ ^ 2 ≤ σ t → 0 ≤ u_coord t z :=
    fun t z ht' _ ↦ hu_nn _ t (ht₁.trans_le ht'.1)
  have hpde : ∀ t z, t ∈ Ioc t₁ t₂ → ‖z - z₀‖ ^ 2 < σ t →
      deriv (fun s ↦ u_coord s z) t =
        ∑ i, ∑ j, eucMetricInv I hdim α z i j *
            fderiv ℝ (fderiv ℝ (u_coord t)) z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (u_coord t) z (eucDrift I hdim α z) := fun t z ht' hz' ↦ by
    have hz_tgt : z ∈ eucTarget I hdim α :=
      hsub (hD_ball (t, z) ⟨⟨ht'.1.le, ht'.2⟩, hz'.le⟩)
    have hy_src : fromEuc I hdim α z ∈ (chartAt H α).source :=
      fromEuc_mem_chart_source hdim hz_tgt
    have h1 := hu_heat (fromEuc I hdim α z) t (ht₁.trans ht'.1)
    rw [laplaceBeltrami_eq_euc_nondivergence hdim α hy_src (hcd_m t z ht' hz'),
      toEuc_fromEuc hdim hz_tgt] at h1
    exact h1
  exact parabolic_cone_pos_of_pos_on_subBall ht hr₀ hrR hlam hc₀ hA htr hb
    hcont hdiff hcd hnn hinit hpde

/-- Propagate strict positivity from the center point of a coordinate ball at time `t₁` to the
entire open coordinate ball at any later time `t₂ > t₁`. -/
private theorem heat_pos_on_chartBall_of_pos_at_center
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {u : M → ℝ → ℝ}
    (hu_smooth : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ u q.1 q.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    (hu_nn : ∀ x t, 0 < t → 0 ≤ u x t)
    (hu_heat : ∀ x t, 0 < t →
      deriv (fun s ↦ u x s) t = laplaceBeltrami I (fun z ↦ u z t) x)
    (α : M) {y : M} (hy : y ∈ (chartAt H α).source) {R t₁ t₂ : ℝ}
    (hR : 0 < R) (hsub : closedBall (toEuc I hdim α y) R ⊆ eucTarget I hdim α)
    (ht₁ : 0 < t₁) (ht : t₁ < t₂) (hpos : 0 < u y t₁) :
    ∀ z ∈ ball (toEuc I hdim α y) R, 0 < u (fromEuc I hdim α z) t₂ := by
  set z₀ := toEuc I hdim α y
  have hz₀_tgt : z₀ ∈ eucTarget I hdim α := toEuc_mem_eucTarget hdim hy
  have hslice_cont : ContinuousAt (fun z ↦ u (fromEuc I hdim α z) t₁) z₀ := by
    have h1 : ContinuousAt (fun q : M × ℝ ↦ u q.1 q.2) (fromEuc I hdim α z₀, t₁) := by
      rw [show fromEuc I hdim α z₀ = y from fromEuc_toEuc hdim hy]
      exact (hu_smooth.contMDiffAt
        ((isOpen_univ.prod isOpen_Ioi).mem_nhds (x := (y, t₁)) ⟨mem_univ y, ht₁⟩)).continuousAt
    have h2 : ContinuousAt (fun z ↦ (fromEuc I hdim α z, t₁)) z₀ :=
      ((contMDiffOn_fromEuc hdim α).continuousOn.continuousAt
        ((isOpen_eucTarget hdim α).mem_nhds hz₀_tgt)).prodMk continuousAt_const
    exact ContinuousAt.comp (f := fun z ↦ (fromEuc I hdim α z, t₁))
      (g := fun q : M × ℝ ↦ u q.1 q.2) h1 h2
  have hnhds : ∀ᶠ z in 𝓝 z₀, u y t₁ / 2 < u (fromEuc I hdim α z) t₁ :=
    hslice_cont.eventually (Ioi_mem_nhds (by
      dsimp only
      rw [show fromEuc I hdim α z₀ = y from fromEuc_toEuc hdim hy]
      linarith))
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  set r₀ : ℝ := min (R / 2) (δ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀_lt_R : r₀ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hinit : ∀ z ∈ closedBall z₀ r₀, u y t₁ / 2 ≤ u (fromEuc I hdim α z) t₁ :=
    fun z hz ↦ by
      have hz_ball : z ∈ ball z₀ δ := by
        rw [mem_ball]
        rw [mem_closedBall] at hz
        have : r₀ ≤ δ / 2 := min_le_right _ _
        linarith
      exact (hδ_prop z hz_ball).le
  exact heat_pos_on_chartBall_of_pos_on_subBall hdim hu_smooth hu_nn hu_heat α
    hr₀_pos hr₀_lt_R hsub ht₁ ht (half_pos hpos) hinit

/-- **Strict positivity of nonnegative solutions of the heat equation from a single positive
point.**
On a connected smooth boundaryless Riemannian manifold of dimension at least `1`, if a smooth
nonnegative solution `u` of `∂_t u = Δ u` on `M × (0, ∞)` satisfies `0 < u x₀ t₀` at some
`x₀ : M` and `t₀ > 0`, then `0 < u x t` for every `x : M` and every `t > t₀`. -/
theorem pos_of_heat_eq_of_pos_at_time [ConnectedSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E)
    {u : M → ℝ → ℝ}
    (hu_smooth : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ u q.1 q.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    (hu_nn : ∀ x t, 0 < t → 0 ≤ u x t)
    (hu_heat : ∀ x t, 0 < t →
      deriv (fun s ↦ u x s) t = laplaceBeltrami I (fun z ↦ u z t) x)
    {x₀ : M} {t₀ : ℝ} (ht₀ : 0 < t₀) (hpos : 0 < u x₀ t₀) :
    ∀ x : M, ∀ t : ℝ, t₀ < t → 0 < u x t := by
  set n : ℕ := Module.finrank ℝ E - 1
  have hdim' : Module.finrank ℝ E = n + 1 := by omega
  set S : Set M := {y : M | ∀ s : ℝ, t₀ < s → 0 < u y s}
  -- First show `x₀ ∈ S` using one-ball propagation in the chart at `x₀`.
  have hx₀_mem : x₀ ∈ S := by
    intro s hs
    have hx₀_src : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hz₀_tgt : toEuc I hdim' x₀ x₀ ∈ eucTarget I hdim' x₀ :=
      toEuc_mem_eucTarget hdim' hx₀_src
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_eucTarget hdim' x₀) _ hz₀_tgt
    have hcb_sub : closedBall (toEuc I hdim' x₀ x₀) (δ / 2) ⊆ eucTarget I hdim' x₀ :=
      (closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
    have hres := heat_pos_on_chartBall_of_pos_at_center hdim' hu_smooth hu_nn hu_heat x₀
      hx₀_src (half_pos hδ_pos) hcb_sub ht₀ hs hpos
      (toEuc I hdim' x₀ x₀) (mem_ball_self (half_pos hδ_pos))
    simpa only [fromEuc_toEuc hdim' hx₀_src] using hres
  -- Every point `p` has an open neighborhood `U` that is either contained in `S` or disjoint
  -- from `S`.
  have hloc_dichotomy : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ((∃ q ∈ U, q ∈ S) → U ⊆ S) := fun p ↦ by
    have hp_src : p ∈ (chartAt H p).source := mem_chart_source H p
    set z_p := toEuc I hdim' p p
    have hzp_tgt : z_p ∈ eucTarget I hdim' p := toEuc_mem_eucTarget hdim' hp_src
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_eucTarget hdim' p) z_p hzp_tgt
    set r : ℝ := δ / 2
    have hr_pos : 0 < r := half_pos hδ_pos
    have hcb_p : closedBall z_p r ⊆ eucTarget I hdim' p :=
      (closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
    set U : Set M := (chartAt H p).source ∩ toEuc I hdim' p ⁻¹' ball z_p (r / 3)
    have hU_open : IsOpen U :=
      (contMDiffOn_toEuc hdim' p).continuousOn.isOpen_inter_preimage
        (chartAt H p).open_source isOpen_ball
    have hp_U : p ∈ U := ⟨hp_src, mem_ball_self (by positivity)⟩
    refine ⟨U, hU_open, hp_U, ?_⟩
    rintro ⟨q, hq_U, hq_S⟩ x hx_U t ht
    set t₁ : ℝ := (t₀ + t) / 2
    have ht₀_t₁ : t₀ < t₁ := by dsimp only [t₁]; linarith
    have ht₁_t : t₁ < t := by dsimp only [t₁]; linarith
    have ht₁_pos : 0 < t₁ := ht₀.trans ht₀_t₁
    have hq_pos : 0 < u q t₁ := hq_S t₁ ht₀_t₁
    have hcb_q : closedBall (toEuc I hdim' p q) (2 * r / 3) ⊆ eucTarget I hdim' p := by
      intro z hz
      apply hcb_p
      rw [mem_closedBall] at hz ⊢
      have hqp : dist (toEuc I hdim' p q) z_p < r / 3 := by
        simpa only [mem_preimage, mem_ball] using hq_U.2
      have htri := dist_triangle z (toEuc I hdim' p q) z_p
      linarith
    have hx_ball : toEuc I hdim' p x ∈ ball (toEuc I hdim' p q) (2 * r / 3) := by
      rw [mem_ball]
      have hxp : dist (toEuc I hdim' p x) z_p < r / 3 := by
        simpa only [mem_preimage, mem_ball] using hx_U.2
      have hqp : dist (toEuc I hdim' p q) z_p < r / 3 := by
        simpa only [mem_preimage, mem_ball] using hq_U.2
      have htri := dist_triangle (toEuc I hdim' p x) z_p (toEuc I hdim' p q)
      rw [dist_comm z_p (toEuc I hdim' p q)] at htri
      linarith
    have hres := heat_pos_on_chartBall_of_pos_at_center hdim' hu_smooth hu_nn hu_heat p
      hq_U.1 (by positivity : (0 : ℝ) < 2 * r / 3) hcb_q ht₁_pos ht₁_t hq_pos
      (toEuc I hdim' p x) hx_ball
    simpa only [fromEuc_toEuc hdim' hx_U.1] using hres
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    obtain ⟨U, hU_open, hp_U, hU_imp⟩ := hloc_dichotomy p
    exact ⟨U, hU_imp ⟨p, hp_U, hp⟩, hU_open, hp_U⟩
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro p hp
    obtain ⟨U, hU_open, hp_U, hU_imp⟩ := hloc_dichotomy p
    refine ⟨U, fun q hq_U hq_S ↦ hp (hU_imp ⟨q, hq_U, hq_S⟩ hp_U), hU_open, hp_U⟩
  have hS_univ : S = Set.univ := by
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with h0 | h1
    · exfalso
      rw [h0] at hx₀_mem
      exact hx₀_mem
    · exact h1
  intro x t ht
  have hx_S : x ∈ S := by rw [hS_univ]; exact mem_univ x
  exact hx_S t ht

/-- **Global strict positivity of nonnegative solutions of the heat equation.**
On a connected smooth boundaryless Riemannian manifold of dimension at least `1`, if a smooth
nonnegative solution `u` of `∂_t u = Δ u` on `M × (0, ∞)` is strictly positive at some spatial
point at every time `t > 0`, then `0 < u x t` for all `x : M` and all `t > 0`. -/
theorem pos_of_heat_eq_of_forall_pos_exists [ConnectedSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E)
    {u : M → ℝ → ℝ}
    (hu_smooth : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ ↦ u q.1 q.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    (hu_nn : ∀ x t, 0 < t → 0 ≤ u x t)
    (hu_heat : ∀ x t, 0 < t →
      deriv (fun s ↦ u x s) t = laplaceBeltrami I (fun z ↦ u z t) x)
    (hpos : ∀ t : ℝ, 0 < t → ∃ x₀ : M, 0 < u x₀ t) :
    ∀ x : M, ∀ t : ℝ, 0 < t → 0 < u x t := by
  intro x t ht
  obtain ⟨x₀, hx₀⟩ := hpos (t / 2) (half_pos ht)
  exact pos_of_heat_eq_of_pos_at_time hdim hu_smooth hu_nn hu_heat
    (half_pos ht) hx₀ x t (half_lt_self ht)

end ManifoldPositivity

end PaperLib.RiemannianGeometry

end
