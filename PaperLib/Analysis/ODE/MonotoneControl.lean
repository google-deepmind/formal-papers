/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.KamkeMuller

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Monotone Control Systems (Angeli–Sontag / Hirsch–Smith Characterization)

This module builds on `PaperLib.Analysis.ODE.KamkeMuller` to formalize monotone control
systems on `EuclideanSpace ℝ ι`:

1. **Monotone control definition** (`ODE.IsMonotoneControl`, `ODE.isMonotoneControl_def`):
   trajectory order preservation on all subintervals `[0, τ] ⊆ [0, T]` (`0 < τ`) for shared
   continuous controls `u : [0, τ] → U` and ordered continuous disturbance inputs `d₁ ≤ d₂` in `D`.
2. **Angeli–Sontag / Hirsch–Smith necessity and equivalence**:
   `ODE.ae_metzler_nonneg_of_isMonotoneControl` proves via local clamped Picard solutions and
   one-sided directional slopes that monotone control systems must have almost-everywhere Metzler
   state Jacobians and entrywise nonnegative input Jacobians on convex domains `X, U, D` with
   nonempty interiors; combining with `ODE.monotone_le_of_ae_metzler_nonneg` yields
   `ODE.isMonotoneControl_iff_ae_metzler_nonneg`.
3. **Non-vacuity and sharpness witnesses** on `EuclideanSpace ℝ (Fin 2)`:
   `ODE.cooperativeLinearField` provides a nontrivial cooperative monotone control system on
   `ODE.boxCube (Fin 2) (-1) 1` (`ODE.exists_isMonotoneControl_fin_two`), while
   `ODE.nonMetzlerLinearField` with matrix `![![0, -1], ![0, 0]]` witnesses sharpness when the
   Metzler condition fails (`ODE.exists_not_isMonotoneControl_fin_two`).

## Main declarations

- `ODE.IsMonotoneControl`, `ODE.isMonotoneControl_def`, `ODE.monotone_le_of_ae_metzler_nonneg`.
- `ODE.ae_metzler_nonneg_of_isMonotoneControl`, `ODE.isMonotoneControl_iff_ae_metzler_nonneg`.
- `ODE.cooperativeLinearField`, `ODE.cooperativeLinearField_def`,
  `ODE.cooperativeLinearField_apply_zero`, `ODE.cooperativeLinearField_apply_one`,
  `ODE.exists_isMonotoneControl_fin_two`.
- `ODE.nonMetzlerLinearField`, `ODE.nonMetzlerLinearField_def`,
  `ODE.nonMetzlerLinearField_apply_zero`, `ODE.nonMetzlerLinearField_apply_one`,
  `ODE.exists_not_isMonotoneControl_fin_two`.

## References

* Luke S. Baker, Saif R. Kazi, Anatoly Zlotnik, *Transitions from Monotonicity to Chaos in Gas
  Mixture Dynamics in Pipeline Networks*, arXiv:2303.17692 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal RealInnerProductSpace Topology

namespace ODE

/-! ## 1. Monotone Control Systems and Angeli–Sontag / Hirsch–Smith Characterization -/

section MonotoneControl

/-- A controlled system `x' = g(x, u, d)` is a **monotone control system** on `(X, U, D)` up to
horizon `T` if for every `τ ∈ (0, T]`, continuous control `u : [0, τ] → U`, ordered continuous
inputs `d₁ ≤ d₂` in `D`, and solutions `x₁, x₂ : [0, τ] → X` with `x₁ 0 ≤ x₂ 0`, one has
`x₁ t ≤ x₂ t` on `[0, τ]`. -/
def IsMonotoneControl {ι μ κ : Type*} [Fintype ι]
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (X : Set (EuclideanSpace ℝ ι)) (U : Set (EuclideanSpace ℝ μ))
    (D : Set (EuclideanSpace ℝ κ)) (T : ℝ) : Prop :=
  ∀ τ ∈ Ioc 0 T, ∀ u : ℝ → EuclideanSpace ℝ μ, ∀ d₁ d₂ : ℝ → EuclideanSpace ℝ κ,
    ∀ x₁ x₂ : ℝ → EuclideanSpace ℝ ι,
      ContinuousOn u (Icc 0 τ) → ContinuousOn d₁ (Icc 0 τ) → ContinuousOn d₂ (Icc 0 τ) →
      (∀ t ∈ Icc 0 τ, u t ∈ U) → (∀ t ∈ Icc 0 τ, d₁ t ∈ D) → (∀ t ∈ Icc 0 τ, d₂ t ∈ D) →
      (∀ t ∈ Icc 0 τ, d₁ t ≤ d₂ t) →
      ContinuousOn x₁ (Icc 0 τ) → ContinuousOn x₂ (Icc 0 τ) →
      (∀ t ∈ Icc 0 τ, x₁ t ∈ X) → (∀ t ∈ Icc 0 τ, x₂ t ∈ X) →
      (∀ t ∈ Ioo 0 τ, HasDerivAt x₁ (g (x₁ t) (u t) (d₁ t)) t) →
      (∀ t ∈ Ioo 0 τ, HasDerivAt x₂ (g (x₂ t) (u t) (d₂ t)) t) →
      x₁ 0 ≤ x₂ 0 → ∀ t ∈ Icc 0 τ, x₁ t ≤ x₂ t

/-- Defining equality for `ODE.IsMonotoneControl`. -/
theorem isMonotoneControl_def {ι μ κ : Type*} [Fintype ι]
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (X : Set (EuclideanSpace ℝ ι)) (U : Set (EuclideanSpace ℝ μ))
    (D : Set (EuclideanSpace ℝ κ)) (T : ℝ) :
    IsMonotoneControl g X U D T ↔
      ∀ τ ∈ Ioc 0 T, ∀ u : ℝ → EuclideanSpace ℝ μ, ∀ d₁ d₂ : ℝ → EuclideanSpace ℝ κ,
        ∀ x₁ x₂ : ℝ → EuclideanSpace ℝ ι,
          ContinuousOn u (Icc 0 τ) → ContinuousOn d₁ (Icc 0 τ) → ContinuousOn d₂ (Icc 0 τ) →
          (∀ t ∈ Icc 0 τ, u t ∈ U) → (∀ t ∈ Icc 0 τ, d₁ t ∈ D) → (∀ t ∈ Icc 0 τ, d₂ t ∈ D) →
          (∀ t ∈ Icc 0 τ, d₁ t ≤ d₂ t) →
          ContinuousOn x₁ (Icc 0 τ) → ContinuousOn x₂ (Icc 0 τ) →
          (∀ t ∈ Icc 0 τ, x₁ t ∈ X) → (∀ t ∈ Icc 0 τ, x₂ t ∈ X) →
          (∀ t ∈ Ioo 0 τ, HasDerivAt x₁ (g (x₁ t) (u t) (d₁ t)) t) →
          (∀ t ∈ Ioo 0 τ, HasDerivAt x₂ (g (x₂ t) (u t) (d₂ t)) t) →
          x₁ 0 ≤ x₂ 0 → ∀ t ∈ Icc 0 τ, x₁ t ≤ x₂ t :=
  Iff.rfl

private lemma posPart_inner_interior_good_u {ι μ κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [Fintype κ] [DecidableEq κ]
    {X : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ μ)} {D : Set (EuclideanSpace ℝ κ)}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {K : ℝ≥0} (hX_conv : Convex ℝ X) (hD_conv : Convex ℝ D)
    (hg_lip : LipschitzOnWith K
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ ↦
        g p.1 p.2.1 p.2.2) (X ×ˢ U ×ˢ D))
    {u' : EuclideanSpace ℝ μ} (hu' : u' ∈ interior U)
    (hxd_ae : ∀ᵐ q ∂(volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)),
      q ∈ interior X ×ˢ interior D →
        DifferentiableAt ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g p.1 u' p.2) q ∧
          (stateJacobian g q.1 u' q.2).IsMetzler ∧
            (inputJacobian g q.1 u' q.2).IsEntrywiseNonneg)
    {y₁ y₂ : EuclideanSpace ℝ ι} (hy₁ : y₁ ∈ interior X) (hy₂ : y₂ ∈ interior X)
    {w₁ w₂ : EuclideanSpace ℝ κ} (hw₁ : w₁ ∈ interior D) (hw₂ : w₂ ∈ interior D)
    (hw : ∀ k, w₁ k ≤ w₂ k) :
    let v := WithLp.toLp 2 (fun i ↦ max (y₁ i - y₂ i) 0)
    ∑ i, v i * (g y₁ u' w₁ i - g y₂ u' w₂ i) ≤ (K : ℝ) * ∑ i, (v i) ^ 2 := by
  intro v
  let F : EuclideanSpace ℝ ι → ℝ := fun z ↦ ⟪v, z⟫
  have hle := segment_ac_ineq_interior hX_conv hD_conv hg_lip hu' hxd_ae hy₂ hy₁ hw₂ hw₁
    F ⟨‖v‖₊, LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, ← inner_sub_right]
      exact (abs_real_inner_le_norm v (a - b)).trans (by simp)⟩
    (fun _ ↦ (innerSL ℝ v).differentiableAt) (B := (K : ℝ) * ∑ i, (v i) ^ 2)
    fun q hq hdiff hM hN ↦ by
      have hF_fd : HasFDerivAt F (innerSL ℝ v) (g q.1 u' q.2) := (innerSL ℝ v).hasFDerivAt
      rw [hF_fd.fderiv, innerSL_apply_apply]
      have hmap_q : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ ι ↦ (y, q.2)) q.1 :=
        ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)).differentiableAt
      have hdiff_q : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
          g p.1 u' p.2) (q.1, q.2) := hdiff
      have hstate_diff : DifferentiableAt ℝ (fun y ↦ g y u' q.2) q.1 := by
        simpa only [Function.comp_def] using hdiff_q.comp q.1 hmap_q
      have hstate_lip : LipschitzOnWith K (fun y ↦ g y u' q.2) X := fun a ha b hb ↦ by
        have h1 := hg_lip (x := (a, u', q.2)) ⟨ha, interior_subset hu', interior_subset hq.2⟩
          (y := (b, u', q.2)) ⟨hb, interior_subset hu', interior_subset hq.2⟩
        simp only [Prod.edist_eq, edist_self] at h1
        exact h1.trans_eq (by simp)
      have hnorm_fd := norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hq.1)
        hstate_lip
      have hterm_le : ∀ i : ι,
          v i * fderiv ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g p.1 u' p.2)
            q (y₁ - y₂, w₁ - w₂) i ≤
            v i * fderiv ℝ (fun y ↦ g y u' q.2) q.1 v i := fun i ↦ by
        rw [hasFDerivAt_state_input_apply_eq_sum hdiff.hasFDerivAt (y₁ - y₂) (w₁ - w₂) i,
          hasFDerivAt_state_apply_eq_sum hstate_diff.hasFDerivAt v i]
        rcases le_or_gt (y₁ i - y₂ i) 0 with hle0 | hgt0
        · simp [v, max_eq_right hle0]
        · refine mul_le_mul_of_nonneg_left ?_ (by simp [v, hgt0.le])
          have hinput_nonpos : ∑ k, inputJacobian g q.1 u' q.2 i k * (w₁ - w₂) k ≤ 0 :=
            Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hN i k)
              (by simp only [PiLp.sub_apply]; exact sub_nonpos.mpr (hw k))
          have hstate_le :
              ∑ j, stateJacobian g q.1 u' q.2 i j * (y₁ - y₂) j ≤
                ∑ j, stateJacobian g q.1 u' q.2 i j * v j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hij : i = j
            · subst hij; rw [show v i = (y₁ - y₂) i from max_eq_left hgt0.le]
            · exact mul_le_mul_of_nonneg_left
                (by simp only [v, PiLp.sub_apply]; exact le_max_left _ _) (hM i j hij)
          linarith
      calc ⟪v, fderiv ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g p.1 u' p.2)
            q (y₁ - y₂, w₁ - w₂)⟫
        _ = ∑ i, v i * fderiv ℝ (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ g p.1 u' p.2)
            q (y₁ - y₂, w₁ - w₂) i := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        _ ≤ ∑ i, v i * fderiv ℝ (fun y ↦ g y u' q.2) q.1 v i :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = ⟪v, fderiv ℝ (fun y ↦ g y u' q.2) q.1 v⟫ := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        _ ≤ ‖v‖ * ((K : ℝ) * ‖v‖) :=
            (real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
              (((fderiv ℝ (fun y ↦ g y u' q.2) q.1).le_opNorm v).trans
                (mul_le_mul_of_nonneg_right hnorm_fd (norm_nonneg _))) (norm_nonneg _)
        _ = (K : ℝ) * ∑ i, (v i) ^ 2 := by
            rw [← mul_assoc, mul_comm ‖v‖ K, mul_assoc, ← sq, EuclideanSpace.real_norm_sq_eq]
  have hsub : F (g y₁ u' w₁) - F (g y₂ u' w₂) = ∑ i, v i * (g y₁ u' w₁ i - g y₂ u' w₂ i) := by
    simp only [F, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rwa [hsub] at hle

private lemma posPart_inner_sub_le_of_ae_metzler_nonneg {ι μ κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [Fintype κ] [DecidableEq κ]
    {X : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ μ)} {D : Set (EuclideanSpace ℝ κ)}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {K : ℝ≥0}
    (hX_conv : Convex ℝ X) (hX_int : (interior X).Nonempty)
    (hU_conv : Convex ℝ U) (hU_int : (interior U).Nonempty)
    (hD_conv : Convex ℝ D) (hD_int : (interior D).Nonempty)
    (hg_lip : LipschitzOnWith K
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ ↦
        g p.1 p.2.1 p.2.2) (X ×ˢ U ×ˢ D))
    (hg_ae : ∀ᵐ p ∂(volume : Measure
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ)),
      p ∈ X ×ˢ U ×ˢ D →
        (stateJacobian g p.1 p.2.1 p.2.2).IsMetzler ∧
          (inputJacobian g p.1 p.2.1 p.2.2).IsEntrywiseNonneg)
    {u : EuclideanSpace ℝ μ} (hu : u ∈ U)
    {x₁ x₂ : EuclideanSpace ℝ ι} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    {d₁ d₂ : EuclideanSpace ℝ κ} (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) (hd : d₁ ≤ d₂) :
    ∑ i, max (x₁ i - x₂ i) 0 * (g x₁ u d₁ i - g x₂ u d₂ i) ≤
      (K : ℝ) * ∑ i, (max (x₁ i - x₂ i) 0) ^ 2 := by
  have hFub := ae_u_ae_xd_metzler_nonneg hX_conv hU_conv hD_conv hg_lip hg_ae
  have hint_all_u : ∀ y₁ ∈ interior X, ∀ y₂ ∈ interior X, ∀ w₁ ∈ interior D, ∀ w₂ ∈ interior D,
      (∀ k, w₁ k ≤ w₂ k) →
      let v := WithLp.toLp 2 (fun i ↦ max (y₁ i - y₂ i) 0)
      ∑ i, v i * (g y₁ u w₁ i - g y₂ u w₂ i) ≤ (K : ℝ) * ∑ i, (v i) ^ 2 := by
    intro y₁ hy₁ y₂ hy₂ w₁ hw₁ w₂ hw₂ hw v
    obtain ⟨un, hun, hun_lim⟩ := exists_seq_interior_ae hU_conv hU_int hFub hu
    have hL1 := tendsto_g_along_seq hg_lip tendsto_const_nhds hun_lim tendsto_const_nhds
      (fun _ ↦ interior_subset hy₁) (fun n ↦ interior_subset (hun n).1)
      (fun _ ↦ interior_subset hw₁) (interior_subset hy₁) hu (interior_subset hw₁)
    have hL2 := tendsto_g_along_seq hg_lip tendsto_const_nhds hun_lim tendsto_const_nhds
      (fun _ ↦ interior_subset hy₂) (fun n ↦ interior_subset (hun n).1)
      (fun _ ↦ interior_subset hw₂) (interior_subset hy₂) hu (interior_subset hw₂)
    have hlim : Tendsto (fun n ↦ ∑ i, v i * (g y₁ (un n) w₁ i - g y₂ (un n) w₂ i)) atTop
        (𝓝 (∑ i, v i * (g y₁ u w₁ i - g y₂ u w₂ i))) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hL1).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hL2))
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦
      posPart_inner_interior_good_u hX_conv hD_conv hg_lip (hun n).1 (hun n).2 hy₁ hy₂ hw₁ hw₂ hw)
  obtain ⟨x₀, hx₀⟩ := hX_int; obtain ⟨d₀, hd₀⟩ := hD_int
  obtain ⟨hx₁m, hx₁_lim⟩ := interiorSeq_mem_and_tendsto hX_conv hx₀ hx₁
  obtain ⟨hx₂m, hx₂_lim⟩ := interiorSeq_mem_and_tendsto hX_conv hx₀ hx₂
  obtain ⟨hd₁m, hd₁_lim⟩ := interiorSeq_mem_and_tendsto hD_conv hd₀ hd₁
  obtain ⟨hd₂m, hd₂_lim⟩ := interiorSeq_mem_and_tendsto hD_conv hd₀ hd₂
  have hg₁_lim := tendsto_g_along_seq hg_lip hx₁_lim tendsto_const_nhds hd₁_lim
    (fun n ↦ interior_subset (hx₁m n)) (fun _ ↦ hu) (fun n ↦ interior_subset (hd₁m n))
    hx₁ hu hd₁
  have hg₂_lim := tendsto_g_along_seq hg_lip hx₂_lim tendsto_const_nhds hd₂_lim
    (fun n ↦ interior_subset (hx₂m n)) (fun _ ↦ hu) (fun n ↦ interior_subset (hd₂m n))
    hx₂ hu hd₂
  have hLHS : Tendsto (fun n ↦ ∑ i, max (interiorSeq x₀ x₁ n i - interiorSeq x₀ x₂ n i) 0 *
      (g (interiorSeq x₀ x₁ n) u (interiorSeq d₀ d₁ n) i -
        g (interiorSeq x₀ x₂ n) u (interiorSeq d₀ d₂ n) i)) atTop
      (𝓝 (∑ i, max (x₁ i - x₂ i) 0 * (g x₁ u d₁ i - g x₂ u d₂ i))) :=
    tendsto_finsetSum _ fun i _ ↦ Tendsto.mul
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hx₁_lim).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hx₂_lim)).max
          tendsto_const_nhds)
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hg₁_lim).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hg₂_lim))
  have hRHS : Tendsto (fun n ↦ (K : ℝ) * ∑ i,
      (max (interiorSeq x₀ x₁ n i - interiorSeq x₀ x₂ n i) 0) ^ 2) atTop
      (𝓝 ((K : ℝ) * ∑ i, (max (x₁ i - x₂ i) 0) ^ 2)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ ↦
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hx₁_lim).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hx₂_lim)).max
          tendsto_const_nhds).pow 2)
  exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun n ↦
    hint_all_u _ (hx₁m n) _ (hx₂m n) _ (hd₁m n) _ (hd₂m n) (interiorSeq_le hd n))

/-- Direct trajectory comparison on `[a, b]` under almost-everywhere Metzler and entrywise
nonnegative Jacobians on convex domains `X, U, D` with nonempty interiors. -/
theorem monotone_le_of_ae_metzler_nonneg {ι μ κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [Fintype κ] [DecidableEq κ]
    {X : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ μ)} {D : Set (EuclideanSpace ℝ κ)}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {K : ℝ≥0}
    (hX_conv : Convex ℝ X) (hX_int : (interior X).Nonempty)
    (hU_conv : Convex ℝ U) (hU_int : (interior U).Nonempty)
    (hD_conv : Convex ℝ D) (hD_int : (interior D).Nonempty)
    (hg_lip : LipschitzOnWith K
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ ↦
        g p.1 p.2.1 p.2.2) (X ×ˢ U ×ˢ D))
    (hg_ae : ∀ᵐ p ∂(volume : Measure
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ)),
      p ∈ X ×ˢ U ×ˢ D →
        (stateJacobian g p.1 p.2.1 p.2.2).IsMetzler ∧
          (inputJacobian g p.1 p.2.1 p.2.2).IsEntrywiseNonneg)
    {a b : ℝ} {u : ℝ → EuclideanSpace ℝ μ} {d₁ d₂ : ℝ → EuclideanSpace ℝ κ}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ ι}
    (hu_mem : ∀ t ∈ Ioo a b, u t ∈ U)
    (hd₁_mem : ∀ t ∈ Ioo a b, d₁ t ∈ D) (hd₂_mem : ∀ t ∈ Ioo a b, d₂ t ∈ D)
    (hd_le : ∀ t ∈ Ioo a b, d₁ t ≤ d₂ t)
    (hx₁_cont : ContinuousOn x₁ (Icc a b)) (hx₂_cont : ContinuousOn x₂ (Icc a b))
    (hx₁_mem : ∀ t ∈ Ioo a b, x₁ t ∈ X) (hx₂_mem : ∀ t ∈ Ioo a b, x₂ t ∈ X)
    (hx₁_deriv : ∀ t ∈ Ioo a b, HasDerivAt x₁ (g (x₁ t) (u t) (d₁ t)) t)
    (hx₂_deriv : ∀ t ∈ Ioo a b, HasDerivAt x₂ (g (x₂ t) (u t) (d₂ t)) t)
    (hx_init : x₁ a ≤ x₂ a) :
    ∀ t ∈ Icc a b, x₁ t ≤ x₂ t :=
  le_on_Icc_of_posPart_ineq K hx₁_cont hx₂_cont hx₁_deriv hx₂_deriv
    (fun t ht ↦ posPart_inner_sub_le_of_ae_metzler_nonneg hX_conv hX_int hU_conv hU_int hD_conv
      hD_int hg_lip hg_ae (hu_mem t ht) (hx₁_mem t ht) (hx₂_mem t ht) (hd₁_mem t ht)
      (hd₂_mem t ht) (hd_le t ht))
    hx_init

private noncomputable def clampBall {ι : Type*} (x₀ : EuclideanSpace ℝ ι) {δ : ℝ}
    (hδ_neg : -δ ≤ δ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x₀ + clampCube hδ_neg (y - x₀)

private lemma clampBall_mem_ball {ι : Type*} [Fintype ι] (x₀ : EuclideanSpace ℝ ι) {rx δ : ℝ}
    (hδ : 0 < δ) (hδ_neg : -δ ≤ δ) (hcard : √(Fintype.card ι : ℝ) * δ < rx)
    (y : EuclideanSpace ℝ ι) : clampBall x₀ hδ_neg y ∈ ball x₀ rx := by
  rw [Metric.mem_ball, dist_eq_norm, clampBall, add_sub_cancel_left]
  have hsq : ‖clampCube hδ_neg (y - x₀)‖ ^ 2 ≤ (Fintype.card ι : ℝ) * δ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ j : ι, (clampCube hδ_neg (y - x₀) j) ^ 2
      _ ≤ ∑ _ : ι, δ ^ 2 := Finset.sum_le_sum fun j _ ↦
          sq_le_sq.mpr (by rw [abs_le, abs_of_pos hδ]; exact clampCube_mem_boxCube hδ_neg _ j)
      _ = (Fintype.card ι : ℝ) * δ ^ 2 := by simp
  have hnorm : ‖clampCube hδ_neg (y - x₀)‖ ≤ √(Fintype.card ι : ℝ) * δ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hsq
  exact hnorm.trans_lt hcard

private lemma clampBall_eq_self {ι : Type*} [Fintype ι] {x₀ : EuclideanSpace ℝ ι} {δ : ℝ}
    (hδ_neg : -δ ≤ δ) {y : EuclideanSpace ℝ ι} (hy : y ∈ ball x₀ δ) :
    clampBall x₀ hδ_neg y = y := by
  have hbox : y - x₀ ∈ boxCube ι (-δ) δ := fun j ↦ by
    have hj : |y j - x₀ j| ≤ ‖y - x₀‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - x₀) j
    have hlt : ‖y - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact abs_le.mp (hj.trans hlt.le)
  simp [clampBall, clampCube_eq_self hδ_neg hbox]

private lemma clampBall_lip {ι : Type*} [Fintype ι] (x₀ : EuclideanSpace ℝ ι) {δ : ℝ}
    (hδ_neg : -δ ≤ δ) : LipschitzWith 1 (clampBall x₀ hδ_neg) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, clampBall, clampBall, add_sub_add_left_eq_sub]
    simpa [dist_eq_norm] using (lipschitzWith_one_clampCube hδ_neg).dist_le_mul (y₁ - x₀) (y₂ - x₀)

private lemma sol_mem_ball_of_bound {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {K : ℝ≥0}
    {x₀ y₀ : EuclideanSpace ℝ ι} {δ τ M : ℝ} (hτ : 0 ≤ τ)
    (hv_lip : LipschitzWith K v) (hv_bound : ∀ y, ‖v y‖ ≤ M)
    (hy₀ : ‖y₀ - x₀‖ < δ / 2) (hMτ : M * τ ≤ δ / 2) (hM : 0 ≤ M) :
    ∃ x : ℝ → EuclideanSpace ℝ ι,
      ContinuousOn x (Icc 0 τ) ∧ x 0 = y₀ ∧
      (∀ t ∈ Icc 0 τ, x t ∈ ball x₀ δ) ∧
      (∀ t ∈ Icc 0 τ, HasDerivWithinAt x (v (x t)) (Icc 0 τ) t) ∧
      (∀ t ∈ Ioo 0 τ, HasDerivAt x (v (x t)) t) := by
  obtain ⟨x, hx_cont, hx_0, hx_dIcc, hx_dIoo, hx_pic, -⟩ :=
    existsUnique_sol_on_Icc_of_lipschitz (v := fun _ ↦ v) hτ (fun _ ↦ continuousOn_const)
      (fun _ _ ↦ hv_lip) y₀
  refine ⟨x, hx_cont, hx_0, fun t ht ↦ ?_, hx_dIcc, hx_dIoo⟩
  have hnorm_sub : ‖x t - y₀‖ ≤ M * t := by
    have hp := hx_pic t ht
    rw [picard_apply] at hp
    rw [hp, add_sub_cancel_left]
    have hint : IntervalIntegrable (fun s ↦ v (x s)) volume 0 t :=
      (hv_lip.continuous.comp_continuousOn
        (hx_cont.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    calc ‖∫ s in (0 : ℝ)..t, v (x s)‖
      _ ≤ ∫ s in (0 : ℝ)..t, ‖v (x s)‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ _ in (0 : ℝ)..t, M :=
          intervalIntegral.integral_mono_on ht.1 hint.norm intervalIntegrable_const
            fun s _ ↦ hv_bound (x s)
      _ = M * t := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hMt : M * t ≤ δ / 2 := (mul_le_mul_of_nonneg_left ht.2 hM).trans hMτ
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖x t - x₀‖ = ‖(x t - y₀) + (y₀ - x₀)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x t - y₀‖ + ‖y₀ - x₀‖ := norm_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt (hnorm_sub.trans hMt) hy₀
    _ = δ := add_halves δ

private lemma local_sol_in_ball_aux {ι μ κ : Type*} [Fintype ι] [Fintype μ] [Fintype κ]
    {X : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ μ)} {D : Set (EuclideanSpace ℝ κ)}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {K : ℝ≥0}
    (hg_lip : LipschitzOnWith K
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ ↦
        g p.1 p.2.1 p.2.2) (X ×ˢ U ×ˢ D))
    {x₀ : EuclideanSpace ℝ ι} {u₀ : EuclideanSpace ℝ μ} {d₀ : EuclideanSpace ℝ κ}
    {rx rd δ τ₀ M : ℝ} (hrx : 0 < rx) (hrd : 0 < rd) (hδ : 0 < δ) (hδ_neg : -δ ≤ δ)
    (hcard : √(Fintype.card ι : ℝ) * δ < rx)
    (hM_ge : ‖g x₀ u₀ d₀‖ + (K : ℝ) * max rx rd ≤ M) (hM : 0 < M) (hMτ₀ : M * τ₀ ≤ δ / 2)
    (hbx : ball x₀ rx ⊆ X) (hu₀ : u₀ ∈ U) (hbd : ball d₀ rd ⊆ D)
    {y₀ : EuclideanSpace ℝ ι} (hy₀ : y₀ ∈ ball x₀ (δ / 2))
    {w : EuclideanSpace ℝ κ} (hw : w ∈ ball d₀ rd) {τ : ℝ} (hτ : τ ∈ Ioc 0 τ₀) :
    ∃ x : ℝ → EuclideanSpace ℝ ι,
      ContinuousOn x (Icc 0 τ) ∧ x 0 = y₀ ∧
      (∀ t ∈ Icc 0 τ, x t ∈ ball x₀ δ) ∧
      (∀ t ∈ Icc 0 τ, HasDerivWithinAt x (g (x t) u₀ w) (Icc 0 τ) t) ∧
      (∀ t ∈ Ioo 0 τ, HasDerivAt x (g (x t) u₀ w) t) := by
  let v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y ↦ g (clampBall x₀ hδ_neg y) u₀ w
  have hv_lip : LipschitzWith K v := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    have hm₁ := clampBall_mem_ball x₀ hδ hδ_neg hcard y₁
    have hm₂ := clampBall_mem_ball x₀ hδ hδ_neg hcard y₂
    have h1 := hg_lip.dist_le_mul (clampBall x₀ hδ_neg y₁, u₀, w) ⟨hbx hm₁, hu₀, hbd hw⟩
      (clampBall x₀ hδ_neg y₂, u₀, w) ⟨hbx hm₂, hu₀, hbd hw⟩
    simp only [Prod.dist_eq, dist_self] at h1
    rw [max_eq_left dist_nonneg] at h1
    have hclip : dist (clampBall x₀ hδ_neg y₁) (clampBall x₀ hδ_neg y₂) ≤ dist y₁ y₂ := by
      simpa [NNReal.coe_one] using (clampBall_lip x₀ hδ_neg).dist_le_mul y₁ y₂
    exact h1.trans (mul_le_mul_of_nonneg_left hclip K.val_nonneg)
  have hv_bound : ∀ y, ‖v y‖ ≤ M := fun y ↦ by
    change ‖g (clampBall x₀ hδ_neg y) u₀ w‖ ≤ M
    have hmc := clampBall_mem_ball x₀ hδ hδ_neg hcard y
    have h1 := hg_lip.dist_le_mul (clampBall x₀ hδ_neg y, u₀, w) ⟨hbx hmc, hu₀, hbd hw⟩
      (x₀, u₀, d₀) ⟨hbx (mem_ball_self hrx), hu₀, hbd (mem_ball_self hrd)⟩
    have h2 : dist (clampBall x₀ hδ_neg y, u₀, w) (x₀, u₀, d₀) ≤ max rx rd := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, max_le_iff]
      exact ⟨(mem_ball.mp hmc).le.trans (le_max_left _ _),
        (mem_ball.mp hw).le.trans (le_max_right _ _)⟩
    have hnorm : ‖g (clampBall x₀ hδ_neg y) u₀ w‖ ≤
        ‖g x₀ u₀ d₀‖ + dist (g (clampBall x₀ hδ_neg y) u₀ w) (g x₀ u₀ d₀) := by
      rw [dist_eq_norm]
      have hadd := norm_add_le (g x₀ u₀ d₀) (g (clampBall x₀ hδ_neg y) u₀ w - g x₀ u₀ d₀)
      rwa [add_sub_cancel] at hadd
    have h3 : (K : ℝ) * dist (clampBall x₀ hδ_neg y, u₀, w) (x₀, u₀, d₀) ≤ (K : ℝ) * max rx rd :=
      mul_le_mul_of_nonneg_left h2 K.val_nonneg
    linarith only [hnorm, h1, h3, hM_ge]
  obtain ⟨x, hx_cont, hx_0, hx_ball, hx_dIcc, hx_dIoo⟩ :=
    sol_mem_ball_of_bound hτ.1.le hv_lip hv_bound
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy₀)
      ((mul_le_mul_of_nonneg_left hτ.2 hM.le).trans hMτ₀) hM.le
  have hv_eq : ∀ t ∈ Icc 0 τ, v (x t) = g (x t) u₀ w := fun t ht ↦ by
    dsimp only [v]; rw [clampBall_eq_self hδ_neg (hx_ball t ht)]
  exact ⟨x, hx_cont, hx_0, hx_ball,
    fun t ht ↦ (hv_eq t ht) ▸ hx_dIcc t ht,
    fun t ht ↦ (hv_eq t (Ioo_subset_Icc_self ht)) ▸ hx_dIoo t ht⟩

private lemma local_sol_in_ball {ι μ κ : Type*} [Fintype ι] [Fintype μ] [Fintype κ]
    {X : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ μ)} {D : Set (EuclideanSpace ℝ κ)}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {K : ℝ≥0}
    (hg_lip : LipschitzOnWith K
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ ↦
        g p.1 p.2.1 p.2.2) (X ×ˢ U ×ˢ D))
    {x₀ : EuclideanSpace ℝ ι} {u₀ : EuclideanSpace ℝ μ} {d₀ : EuclideanSpace ℝ κ}
    {rx rd : ℝ} (hrx : 0 < rx) (hrd : 0 < rd)
    (hbx : ball x₀ rx ⊆ X) (hu₀ : u₀ ∈ U) (hbd : ball d₀ rd ⊆ D) :
    ∃ δ τ₀ : ℝ, 0 < δ ∧ 0 < τ₀ ∧ ball x₀ δ ⊆ ball x₀ rx ∧
      ∀ y₀ ∈ ball x₀ (δ / 2), ∀ w ∈ ball d₀ rd, ∀ τ ∈ Ioc 0 τ₀,
        ∃ x : ℝ → EuclideanSpace ℝ ι,
          ContinuousOn x (Icc 0 τ) ∧ x 0 = y₀ ∧
          (∀ t ∈ Icc 0 τ, x t ∈ ball x₀ δ) ∧
          (∀ t ∈ Icc 0 τ, HasDerivWithinAt x (g (x t) u₀ w) (Icc 0 τ) t) ∧
          (∀ t ∈ Ioo 0 τ, HasDerivAt x (g (x t) u₀ w) t) := by
  let δ : ℝ := rx / (2 * √(Fintype.card ι : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  have hδ_lt_rx : δ < rx :=
    div_lt_self hrx (by linarith only [Real.sqrt_nonneg (Fintype.card ι)])
  have hcard : √(Fintype.card ι : ℝ) * δ < rx := by
    calc √(Fintype.card ι : ℝ) * δ
      _ < (2 * √(Fintype.card ι : ℝ) + 2) * δ :=
          mul_lt_mul_of_pos_right (by linarith only [Real.sqrt_nonneg (Fintype.card ι)]) hδ
      _ = rx := by dsimp only [δ]; rw [mul_div_cancel₀ _ (by positivity)]
  let M : ℝ := ‖g x₀ u₀ d₀‖ + (K : ℝ) * max rx rd + 1
  have hM : 0 < M := by positivity
  let τ₀ : ℝ := δ / (2 * M)
  have hτ₀ : 0 < τ₀ := by positivity
  have hMτ₀ : M * τ₀ ≤ δ / 2 := by
    have heq : M * (δ / (2 * M)) = δ / 2 := by field_simp
    exact heq.le
  exact ⟨δ, τ₀, hδ, hτ₀, ball_subset_ball hδ_lt_rx.le, fun y₀ hy₀ w hw τ hτ ↦
    local_sol_in_ball_aux hg_lip hrx hrd hδ (by linarith only [hδ]) hcard (by simp [M]) hM hMτ₀
      hbx hu₀ hbd hy₀ hw hτ⟩

private lemma deriv_right_nonneg_of_le {τ : ℝ} (hτ : 0 < τ) {f₁ f₂ : ℝ → ℝ} {v₁ v₂ : ℝ}
    (hf₁ : HasDerivWithinAt f₁ v₁ (Icc 0 τ) 0) (hf₂ : HasDerivWithinAt f₂ v₂ (Icc 0 τ) 0)
    (heq : f₁ 0 = f₂ 0) (hle : ∀ t ∈ Icc 0 τ, f₁ t ≤ f₂ t) : v₁ ≤ v₂ := by
  have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 τ \ {0}] 0 := by
    rw [nhdsWithin_le_iff]; filter_upwards [Ioo_mem_nhdsGT hτ] with t ht
    exact ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩
  have hnonneg : 0 ≤ v₂ - v₁ := by
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp (hf₂.sub hf₁)).mono_left hnhds) ?_
    filter_upwards [Ioo_mem_nhdsGT hτ] with t ht
    simp only [slope_def_field, Pi.sub_apply, sub_zero, heq, sub_self]
    exact div_nonneg (sub_nonneg.mpr (hle t (Ioo_subset_Icc_self ht))) ht.1.le
  linarith

private lemma slope_right_nonneg_of_hasDerivAt {r v : ℝ} (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : HasDerivAt φ v 0) (hle : ∀ ε ∈ Ioo 0 r, φ 0 ≤ φ ε) : 0 ≤ v := by
  refine ge_of_tendsto hφ.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  simpa [zero_add, smul_eq_mul] using
    mul_nonneg (inv_nonneg.mpr hε.1.le) (sub_nonneg.mpr (hle ε hε))

/-- **Necessity of almost-everywhere Metzler / nonnegative Jacobians** for monotone control systems
(Angeli–Sontag / Hirsch–Smith converse direction). -/
theorem ae_metzler_nonneg_of_isMonotoneControl {ι μ κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [Fintype κ] [DecidableEq κ]
    {X : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ μ)} {D : Set (EuclideanSpace ℝ κ)}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {K : ℝ≥0} {T : ℝ} (hT : 0 < T)
    (hX_conv : Convex ℝ X) (hU_conv : Convex ℝ U) (hD_conv : Convex ℝ D)
    (hg_lip : LipschitzOnWith K
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ ↦
        g p.1 p.2.1 p.2.2) (X ×ˢ U ×ˢ D))
    (hmono : IsMonotoneControl g X U D T) :
    ∀ᵐ p ∂(volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ)),
      p ∈ X ×ˢ U ×ˢ D →
        (stateJacobian g p.1 p.2.1 p.2.2).IsMetzler ∧
          (inputJacobian g p.1 p.2.1 p.2.2).IsEntrywiseNonneg := by
  filter_upwards [ae_differentiableAt_and_mem_interior_triple hX_conv hU_conv hD_conv hg_lip]
    with p hp_good hp_mem
  rcases p with ⟨x₀, u₀, d₀⟩; dsimp only
  obtain ⟨⟨hx₀_int, hu₀_int, hd₀_int⟩, hp_diff⟩ := hp_good hp_mem
  have hmap : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      (q.1, u₀, q.2)) (x₀, d₀) :=
    ((hasFDerivAt_fst (E := EuclideanSpace ℝ ι) (F := EuclideanSpace ℝ κ)).prodMk
      ((hasFDerivAt_const u₀ (x₀, d₀)).prodMk
        (hasFDerivAt_snd (E := EuclideanSpace ℝ ι) (F := EuclideanSpace ℝ κ)))).differentiableAt
  have hdiff : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      g q.1 u₀ q.2) (x₀, d₀) := by
    simpa only [Function.comp_def] using hp_diff.comp (x₀, d₀) hmap
  obtain ⟨rx, hrx, hbx⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
  obtain ⟨rd, hrd, hbd⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hd₀_int)
  obtain ⟨δ, τ₀, hδ, hτ₀, hδrx, hsol⟩ :=
    local_sol_in_ball hg_lip hrx hrd hbx (interior_subset hu₀_int) hbd
  let τ : ℝ := min T τ₀
  have hτ_pos : 0 < τ := lt_min hT hτ₀
  have hτ_mem : τ ∈ Ioc 0 T := ⟨hτ_pos, min_le_left _ _⟩
  have hτ_le : τ ∈ Ioc 0 τ₀ := ⟨hτ_pos, min_le_right _ _⟩
  refine ⟨fun i j hij ↦ ?_, fun i k ↦ ?_⟩
  · have hstate_diff : DifferentiableAt ℝ (fun y ↦ g y u₀ d₀) x₀ := by
      have hm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ ι ↦ (y, d₀)) x₀ :=
        ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const d₀ x₀)).differentiableAt
      simpa only [Function.comp_def] using hdiff.comp x₀ hm
    have hline : HasDerivAt (fun ε : ℝ ↦ g (x₀ + ε • EuclideanSpace.single j 1) u₀ d₀ i)
        (stateJacobian g x₀ u₀ d₀ i j) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ ↦ x₀ + ε • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j 1) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
          (EuclideanSpace.single j (1 : ℝ))).const_add x₀
      have h2 := ((PiLp.proj 2 (fun _ : ι ↦ ℝ) i).hasFDerivAt.comp (x₀ + (0 : ℝ) •
        EuclideanSpace.single j (1 : ℝ)) (by simpa using hstate_diff.hasFDerivAt)).comp_hasDerivAt
          0 h1
      change HasDerivAt (fun ε : ℝ ↦ g (x₀ + ε • EuclideanSpace.single j 1) u₀ d₀ i)
        ((fderiv ℝ (fun y ↦ g y u₀ d₀) x₀ (EuclideanSpace.single j 1)) i) 0 at h2
      simpa only [stateJacobian_apply] using h2
    refine slope_right_nonneg_of_hasDerivAt (half_pos hδ) hline fun ε hε ↦ ?_
    dsimp only; rw [zero_smul, add_zero]
    let y₀ := x₀ + ε • EuclideanSpace.single j (1 : ℝ)
    have hy₀_ball : y₀ ∈ ball x₀ (δ / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, show y₀ - x₀ = ε • EuclideanSpace.single j (1 : ℝ) by
        simp [y₀], norm_smul, Real.norm_eq_abs, abs_of_pos hε.1,
        PiLp.norm_single, norm_one, mul_one]
      exact hε.2
    obtain ⟨x₁, hx₁_c, hx₁_0, hx₁_b, hx₁_dIcc, hx₁_dIoo⟩ :=
      hsol x₀ (mem_ball_self (half_pos hδ)) d₀ (mem_ball_self hrd) τ hτ_le
    obtain ⟨x₂, hx₂_c, hx₂_0, hx₂_b, hx₂_dIcc, hx₂_dIoo⟩ :=
      hsol y₀ hy₀_ball d₀ (mem_ball_self hrd) τ hτ_le
    have hle := hmono τ hτ_mem (fun _ ↦ u₀) (fun _ ↦ d₀) (fun _ ↦ d₀) x₁ x₂
      continuousOn_const continuousOn_const continuousOn_const
      (fun _ _ ↦ interior_subset hu₀_int) (fun _ _ ↦ interior_subset hd₀_int)
      (fun _ _ ↦ interior_subset hd₀_int) (fun _ _ ↦ le_rfl)
      hx₁_c hx₂_c (fun t ht ↦ hbx (hδrx (hx₁_b t ht))) (fun t ht ↦ hbx (hδrx (hx₂_b t ht)))
      hx₁_dIoo hx₂_dIoo (fun m ↦ by
        rw [hx₁_0, hx₂_0]; change x₀ m ≤ x₀ m + (ε • EuclideanSpace.single j (1 : ℝ)) m
        rw [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]; split_ifs <;> linarith [hε.1])
    have hd₁ : HasDerivWithinAt (fun t ↦ x₁ t i) (g x₀ u₀ d₀ i) (Icc 0 τ) 0 :=
      (PiLp.proj 2 (fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt 0
        (hx₁_0 ▸ hx₁_dIcc 0 ⟨le_rfl, hτ_pos.le⟩)
    have hd₂ : HasDerivWithinAt (fun t ↦ x₂ t i) (g y₀ u₀ d₀ i) (Icc 0 τ) 0 :=
      (PiLp.proj 2 (fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt 0
        (hx₂_0 ▸ hx₂_dIcc 0 ⟨le_rfl, hτ_pos.le⟩)
    have heq0 : (fun t ↦ x₁ t i) 0 = (fun t ↦ x₂ t i) 0 := by
      dsimp only; rw [hx₁_0, hx₂_0]; change x₀ i = x₀ i + (ε • EuclideanSpace.single j (1 : ℝ)) i
      simp [hij]
    exact deriv_right_nonneg_of_le hτ_pos hd₁ hd₂ heq0 (fun t ht ↦ hle t ht i)
  · have hinput_diff : DifferentiableAt ℝ (fun w ↦ g x₀ u₀ w) d₀ := by
      have hm : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ κ ↦ (x₀, w)) d₀ :=
        ((hasFDerivAt_const x₀ d₀).prodMk (hasFDerivAt_id d₀)).differentiableAt
      simpa only [Function.comp_def] using hdiff.comp d₀ hm
    have hline : HasDerivAt (fun ε : ℝ ↦ g x₀ u₀ (d₀ + ε • EuclideanSpace.single k 1) i)
        (inputJacobian g x₀ u₀ d₀ i k) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ ↦ d₀ + ε • EuclideanSpace.single k (1 : ℝ))
          (EuclideanSpace.single k 1) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
          (EuclideanSpace.single k (1 : ℝ))).const_add d₀
      have h2 := ((PiLp.proj 2 (fun _ : ι ↦ ℝ) i).hasFDerivAt.comp (d₀ + (0 : ℝ) •
        EuclideanSpace.single k (1 : ℝ)) (by simpa using hinput_diff.hasFDerivAt)).comp_hasDerivAt
          0 h1
      change HasDerivAt (fun ε : ℝ ↦ g x₀ u₀ (d₀ + ε • EuclideanSpace.single k 1) i)
        ((fderiv ℝ (fun w ↦ g x₀ u₀ w) d₀ (EuclideanSpace.single k 1)) i) 0 at h2
      simpa only [inputJacobian_apply] using h2
    refine slope_right_nonneg_of_hasDerivAt hrd hline fun ε hε ↦ ?_
    dsimp only; rw [zero_smul, add_zero]
    let w := d₀ + ε • EuclideanSpace.single k (1 : ℝ)
    have hw_ball : w ∈ ball d₀ rd := by
      rw [Metric.mem_ball, dist_eq_norm, show w - d₀ = ε • EuclideanSpace.single k (1 : ℝ) by
        simp [w], norm_smul, Real.norm_eq_abs, abs_of_pos hε.1,
        PiLp.norm_single, norm_one, mul_one]
      exact hε.2
    obtain ⟨x₁, hx₁_c, hx₁_0, hx₁_b, hx₁_dIcc, hx₁_dIoo⟩ :=
      hsol x₀ (mem_ball_self (half_pos hδ)) d₀ (mem_ball_self hrd) τ hτ_le
    obtain ⟨x₂, hx₂_c, hx₂_0, hx₂_b, hx₂_dIcc, hx₂_dIoo⟩ :=
      hsol x₀ (mem_ball_self (half_pos hδ)) w hw_ball τ hτ_le
    have hle := hmono τ hτ_mem (fun _ ↦ u₀) (fun _ ↦ d₀) (fun _ ↦ w) x₁ x₂
      continuousOn_const continuousOn_const continuousOn_const
      (fun _ _ ↦ interior_subset hu₀_int) (fun _ _ ↦ interior_subset hd₀_int)
      (fun _ _ ↦ hbd hw_ball) (fun _ _ m ↦ by
        change d₀ m ≤ d₀ m + (ε • EuclideanSpace.single k (1 : ℝ)) m
        rw [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]; split_ifs <;> linarith [hε.1])
      hx₁_c hx₂_c (fun t ht ↦ hbx (hδrx (hx₁_b t ht))) (fun t ht ↦ hbx (hδrx (hx₂_b t ht)))
      hx₁_dIoo hx₂_dIoo (by rw [hx₁_0, hx₂_0])
    have hd₁ : HasDerivWithinAt (fun t ↦ x₁ t i) (g x₀ u₀ d₀ i) (Icc 0 τ) 0 :=
      (PiLp.proj 2 (fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt 0
        (hx₁_0 ▸ hx₁_dIcc 0 ⟨le_rfl, hτ_pos.le⟩)
    have hd₂ : HasDerivWithinAt (fun t ↦ x₂ t i) (g x₀ u₀ w i) (Icc 0 τ) 0 :=
      (PiLp.proj 2 (fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt 0
        (hx₂_0 ▸ hx₂_dIcc 0 ⟨le_rfl, hτ_pos.le⟩)
    have heq0 : (fun t ↦ x₁ t i) 0 = (fun t ↦ x₂ t i) 0 := by dsimp only; rw [hx₁_0, hx₂_0]
    exact deriv_right_nonneg_of_le hτ_pos hd₁ hd₂ heq0 (fun t ht ↦ hle t ht i)

/-- **Angeli–Sontag / Hirsch–Smith characterization of monotone control systems**. -/
theorem isMonotoneControl_iff_ae_metzler_nonneg {ι μ κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] [Fintype κ] [DecidableEq κ]
    {X : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ μ)} {D : Set (EuclideanSpace ℝ κ)}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {K : ℝ≥0} {T : ℝ} (hT : 0 < T)
    (hX_conv : Convex ℝ X) (hX_int : (interior X).Nonempty)
    (hU_conv : Convex ℝ U) (hU_int : (interior U).Nonempty)
    (hD_conv : Convex ℝ D) (hD_int : (interior D).Nonempty)
    (hg_lip : LipschitzOnWith K
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ ↦
        g p.1 p.2.1 p.2.2) (X ×ˢ U ×ˢ D)) :
    IsMonotoneControl g X U D T ↔
      ∀ᵐ p ∂(volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ)),
        p ∈ X ×ˢ U ×ˢ D →
          (stateJacobian g p.1 p.2.1 p.2.2).IsMetzler ∧
            (inputJacobian g p.1 p.2.1 p.2.2).IsEntrywiseNonneg := by
  refine ⟨ae_metzler_nonneg_of_isMonotoneControl hT hX_conv hU_conv hD_conv hg_lip, fun hg_ae ↦ ?_⟩
  intro τ _ u d₁ d₂ x₁ x₂ _ _ _ hu hd₁ hd₂ hd hx₁_c hx₂_c hx₁ hx₂ hx₁_d hx₂_d hinit
  exact monotone_le_of_ae_metzler_nonneg hX_conv hX_int hU_conv hU_int hD_conv hD_int hg_lip hg_ae
    (fun t ht ↦ hu t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hd₁ t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hd₂ t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hd t (Ioo_subset_Icc_self ht))
    hx₁_c hx₂_c
    (fun t ht ↦ hx₁ t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hx₂ t (Ioo_subset_Icc_self ht))
    hx₁_d hx₂_d hinit

end MonotoneControl

/-! ## 2. Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Concrete `2 × 2` Metzler cooperative control vector field on `EuclideanSpace ℝ (Fin 2)`. -/
def cooperativeLinearField (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (d : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2 * x 0 + x 1 + u 0 + d 0, x 0 - 3 * x 1 + 2 * d 1]

/-- Defining equality for `ODE.cooperativeLinearField`. -/
theorem cooperativeLinearField_def (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (d : EuclideanSpace ℝ (Fin 2)) :
    cooperativeLinearField x u d =
      WithLp.toLp 2 ![-2 * x 0 + x 1 + u 0 + d 0, x 0 - 3 * x 1 + 2 * d 1] := rfl

/-- Zeroth coordinate of `ODE.cooperativeLinearField`. -/
@[simp, grind =]
theorem cooperativeLinearField_apply_zero (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (d : EuclideanSpace ℝ (Fin 2)) :
    cooperativeLinearField x u d 0 = -2 * x 0 + x 1 + u 0 + d 0 := rfl

/-- First coordinate of `ODE.cooperativeLinearField`. -/
@[simp, grind =]
theorem cooperativeLinearField_apply_one (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (d : EuclideanSpace ℝ (Fin 2)) :
    cooperativeLinearField x u d 1 = x 0 - 3 * x 1 + 2 * d 1 := rfl

private lemma boxCube_interior_nonempty {ι : Type*} [Finite ι] {l u : ℝ} (hlu : l < u) :
    (interior (boxCube ι l u)).Nonempty := by
  have := Fintype.ofFinite ι
  let m : ℝ := (l + u) / 2
  let x₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ m)
  refine ⟨x₀, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨(u - l) / 2, by linarith, fun y hy i ↦ ?_⟩)⟩
  have h1 : |y i - m| ≤ ‖y - x₀‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - x₀) i
  have h2 : ‖y - x₀‖ < (u - l) / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  obtain ⟨hl, hu⟩ := abs_lt.mp (h1.trans_lt h2)
  exact ⟨by dsimp [m] at hl; linarith, by dsimp [m] at hu; linarith⟩

/-- Non-vacuity witness: `ODE.cooperativeLinearField` has Metzler state Jacobian
`Matrix.of ![![-2, 1], ![1, -3]]` (not entrywise nonnegative), entrywise nonnegative input Jacobian
`Matrix.of ![![1, 0], ![0, 2]]`, and satisfies `ODE.IsMonotoneControl` on
`boxCube (Fin 2) (-1) 1 ×ˢ boxCube (Fin 1) (-1) 1 ×ˢ boxCube (Fin 2) (-1) 1` up to `T = 1`. -/
theorem exists_isMonotoneControl_fin_two :
    IsMonotoneControl cooperativeLinearField (boxCube (Fin 2) (-1) 1)
      (boxCube (Fin 1) (-1) 1) (boxCube (Fin 2) (-1) 1) 1 ∧
      ∀ x u d,
        stateJacobian cooperativeLinearField x u d = Matrix.of ![![-2, 1], ![1, -3]] ∧
        (stateJacobian cooperativeLinearField x u d).IsMetzler ∧
        ¬ (stateJacobian cooperativeLinearField x u d).IsEntrywiseNonneg ∧
        inputJacobian cooperativeLinearField x u d = Matrix.of ![![1, 0], ![0, 2]] ∧
        (inputJacobian cooperativeLinearField x u d).IsEntrywiseNonneg := by
  have hjac : ∀ x u d,
      stateJacobian cooperativeLinearField x u d = Matrix.of ![![-2, 1], ![1, -3]] ∧
      inputJacobian cooperativeLinearField x u d = Matrix.of ![![1, 0], ![0, 2]] := by
    intro x u d
    let Lx : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ({ toFun := fun v ↦ WithLp.toLp 2 ![-2 * v 0 + v 1, v 0 - 3 * v 1]
         map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
         map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp <;> ring } :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearMap
    let Ld : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ({ toFun := fun w ↦ WithLp.toLp 2 ![w 0, 2 * w 1]
         map_add' := fun a b ↦ by ext i; fin_cases i <;> [simp; (simp; ring)]
         map_smul' := fun c a ↦ by ext i; fin_cases i <;> [simp; (simp; ring)] } :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearMap
    have hLx : HasFDerivAt (fun y ↦ cooperativeLinearField y u d) Lx x := by
      simpa only [zero_add] using
        ((hasFDerivAt_const (cooperativeLinearField 0 u d) x).add
          Lx.hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by ext i; fin_cases i <;> simp [Lx] <;> ring)
    have hLd : HasFDerivAt (fun w ↦ cooperativeLinearField x u w) Ld d := by
      simpa only [zero_add] using
        ((hasFDerivAt_const (cooperativeLinearField x u 0) d).add
          Ld.hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by ext i; fin_cases i <;> simp [Ld])
    refine ⟨?_, ?_⟩
    · ext i j; rw [stateJacobian_apply_eq_of_hasFDerivAt hLx i j]
      fin_cases i <;> fin_cases j <;> simp [Lx]
    · ext i k; rw [inputJacobian_apply_eq_of_hasFDerivAt hLd i k]
      fin_cases i <;> fin_cases k <;> simp [Ld]
  have hL : LipschitzWith 10
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
        cooperativeLinearField p.1 p.2.1 p.2.2) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat,
      ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, cooperativeLinearField_apply_zero, cooperativeLinearField_apply_one]
    have hx0 := (PiLp.norm_apply_le (p.1 - q.1) 0).trans (norm_fst_le (p - q))
    have hx1 := (PiLp.norm_apply_le (p.1 - q.1) 1).trans (norm_fst_le (p - q))
    have hu0 := (PiLp.norm_apply_le (p.2.1 - q.2.1) 0).trans
      ((norm_fst_le (p.2 - q.2)).trans (norm_snd_le (p - q)))
    have hd0 := (PiLp.norm_apply_le (p.2.2 - q.2.2) 0).trans
      ((norm_snd_le (p.2 - q.2)).trans (norm_snd_le (p - q)))
    have hd1 := (PiLp.norm_apply_le (p.2.2 - q.2.2) 1).trans
      ((norm_snd_le (p.2 - q.2)).trans (norm_snd_le (p - q)))
    rw [Real.norm_eq_abs, PiLp.sub_apply] at hx0 hx1 hu0 hd0 hd1
    obtain ⟨h0a, h0b⟩ := abs_le.mp hx0; obtain ⟨h1a, h1b⟩ := abs_le.mp hx1
    obtain ⟨hua, hub⟩ := abs_le.mp hu0; obtain ⟨hd0a, hd0b⟩ := abs_le.mp hd0
    obtain ⟨hd1a, hd1b⟩ := abs_le.mp hd1
    have hlo0 : -5 * ‖p - q‖ ≤ -2 * p.1 0 + p.1 1 + p.2.1 0 + p.2.2 0 -
        (-2 * q.1 0 + q.1 1 + q.2.1 0 + q.2.2 0) := by linarith
    have hhi0 : -2 * p.1 0 + p.1 1 + p.2.1 0 + p.2.2 0 -
        (-2 * q.1 0 + q.1 1 + q.2.1 0 + q.2.2 0) ≤ 5 * ‖p - q‖ := by linarith
    have hlo1 : -6 * ‖p - q‖ ≤ p.1 0 - 3 * p.1 1 + 2 * p.2.2 1 -
        (q.1 0 - 3 * q.1 1 + 2 * q.2.2 1) := by linarith
    have hhi1 : p.1 0 - 3 * p.1 1 + 2 * p.2.2 1 -
        (q.1 0 - 3 * q.1 1 + 2 * q.2.2 1) ≤ 6 * ‖p - q‖ := by linarith
    nlinarith [norm_nonneg (p - q)]
  have hMetz : ∀ x u d, (stateJacobian cooperativeLinearField x u d).IsMetzler ∧
      ¬ (stateJacobian cooperativeLinearField x u d).IsEntrywiseNonneg ∧
      (inputJacobian cooperativeLinearField x u d).IsEntrywiseNonneg := fun x u d ↦ by
    obtain ⟨hs, hi⟩ := hjac x u d
    refine ⟨?_, ?_, ?_⟩
    · rw [hs]; intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · rw [hs]; intro h
      have h00 : (0 : ℝ) ≤ -2 := by simpa using h 0 0
      linarith
    · rw [hi]; intro i k; fin_cases i <;> fin_cases k <;> norm_num
  refine ⟨(isMonotoneControl_iff_ae_metzler_nonneg (K := 10) zero_lt_one
    (convex_boxCube _ _ _) (boxCube_interior_nonempty (by norm_num))
    (convex_boxCube _ _ _) (boxCube_interior_nonempty (by norm_num))
    (convex_boxCube _ _ _) (boxCube_interior_nonempty (by norm_num))
    hL.lipschitzOnWith).mpr (Eventually.of_forall fun p _ ↦
      ⟨(hMetz p.1 p.2.1 p.2.2).1, (hMetz p.1 p.2.1 p.2.2).2.2⟩), fun x u d ↦ ?_⟩
  exact ⟨(hjac x u d).1, (hMetz x u d).1, (hMetz x u d).2.1, (hjac x u d).2, (hMetz x u d).2.2⟩

/-- Concrete `2 × 2` non-Metzler linear vector field `(x, u, d) ↦ (-x₁, 0)` with state Jacobian
`Matrix.of ![![0, -1], ![0, 0]]`, serving as a sharpness counterexample. -/
def nonMetzlerLinearField (x : EuclideanSpace ℝ (Fin 2)) (_ : EuclideanSpace ℝ (Fin 1))
    (_ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 1, 0]

/-- Defining equality for `ODE.nonMetzlerLinearField`. -/
theorem nonMetzlerLinearField_def (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (d : EuclideanSpace ℝ (Fin 1)) :
    nonMetzlerLinearField x u d = WithLp.toLp 2 ![-x 1, 0] := rfl

/-- Zeroth coordinate of `ODE.nonMetzlerLinearField`. -/
@[simp, grind =]
theorem nonMetzlerLinearField_apply_zero (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (d : EuclideanSpace ℝ (Fin 1)) :
    nonMetzlerLinearField x u d 0 = -x 1 := rfl

/-- First coordinate of `ODE.nonMetzlerLinearField`. -/
@[simp, grind =]
theorem nonMetzlerLinearField_apply_one (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (d : EuclideanSpace ℝ (Fin 1)) :
    nonMetzlerLinearField x u d 1 = 0 := rfl

/-- Sharpness counterexample: `ODE.nonMetzlerLinearField` with state Jacobian
`Matrix.of ![![0, -1], ![0, 0]]` fails the Metzler condition and fails `ODE.IsMonotoneControl` on
`boxCube (Fin 2) (-1) 1 ×ˢ boxCube (Fin 1) (-1) 1 ×ˢ boxCube (Fin 1) (-1) 1` at `T = 1`. -/
theorem exists_not_isMonotoneControl_fin_two :
    (∀ x u d, stateJacobian nonMetzlerLinearField x u d = Matrix.of ![![0, -1], ![0, 0]] ∧
      ¬ (stateJacobian nonMetzlerLinearField x u d).IsMetzler) ∧
    ¬ IsMonotoneControl nonMetzlerLinearField (boxCube (Fin 2) (-1) 1)
      (boxCube (Fin 1) (-1) 1) (boxCube (Fin 1) (-1) 1) 1 := by
  have hjac : ∀ x u d, stateJacobian nonMetzlerLinearField x u d =
      Matrix.of ![![0, -1], ![0, 0]] := fun x u d ↦ by
    let Lx : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ({ toFun := fun y ↦ WithLp.toLp 2 ![-y 1, 0]
         map_add' := fun a b ↦ by ext i; fin_cases i <;> simp [add_comm]
         map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp } :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearMap
    ext i j; rw [stateJacobian_apply_eq_of_hasFDerivAt Lx.hasFDerivAt i j]
    fin_cases i <;> fin_cases j <;> simp [Lx]
  refine ⟨fun x u d ↦ ⟨hjac x u d, fun hM ↦ ?_⟩, fun hmono ↦ ?_⟩
  · have h01 : (0 : ℝ) ≤ Matrix.of ![![0, -1], ![0, 0]] 0 1 :=
      hjac x u d ▸ hM 0 1 (by decide)
    norm_num at h01
  · let x₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let x₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-t, 1]
    have hx₂_d : ∀ t, HasDerivAt x₂ (nonMetzlerLinearField (x₂ t) 0 0) t := fun t ↦ by
      have hpi : HasDerivAt (fun s : ℝ ↦ ![-s, (1 : ℝ)]) ![-1, 0] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact (hasDerivAt_id' t).neg
        · exact hasDerivAt_const t (1 : ℝ)
      have heq : WithLp.toLp 2 ![-1, (0 : ℝ)] = nonMetzlerLinearField (x₂ t) 0 0 := by
        ext i; fin_cases i <;> simp [x₂]
      rw [← heq]
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
        t hpi
    have hle := hmono 1 ⟨zero_lt_one, le_rfl⟩ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) x₁ x₂
      continuousOn_const continuousOn_const continuousOn_const
      (fun _ _ i ↦ by fin_cases i; norm_num)
      (fun _ _ i ↦ by fin_cases i; norm_num)
      (fun _ _ i ↦ by fin_cases i; norm_num)
      (fun _ _ ↦ le_rfl)
      continuousOn_const
      (HasDerivAt.continuousOn fun t _ ↦ hx₂_d t)
      (fun _ _ i ↦ by fin_cases i <;> norm_num [x₁])
      (fun t ht i ↦ by
        fin_cases i
        · simp [x₂]; constructor <;> linarith [ht.1, ht.2]
        · simp [x₂])
      (fun t _ ↦ by
        have h0 : nonMetzlerLinearField (x₁ t) 0 0 = 0 := by
          ext i; fin_cases i <;> simp [x₁]
        simpa [h0] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)))
      (fun t _ ↦ hx₂_d t)
      (fun i ↦ by fin_cases i <;> norm_num [x₁, x₂])
      1 ⟨zero_le_one, le_rfl⟩ 0
    simp only [x₁, x₂] at hle
    norm_num at hle

end Witnesses

end ODE
