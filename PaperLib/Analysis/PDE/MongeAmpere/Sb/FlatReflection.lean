/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.OddReflection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry

/-!
# Odd/even reflection of Sobolev functions across a flat boundary

This module builds the geometric and Sobolev-space machinery for reflecting functions in
`H¹(B_r⁺)` and `W^{2,2}(B_r⁺)` across the hyperplane `{x 0 = 0}` onto the full ball `B_r`.

## Main declarations

* `TauCeti.PDE.MongeAmpere.ballOpen` and `TauCeti.PDE.halfBallOpen`: open ball and upper half-ball.
* `TauCeti.PDE.fold0` and `TauCeti.PDE.evenReflectMatrix`:
  1-Lipschitz folding across `{x 0 = 0}` and even matrix reflection.
* `TauCeti.PDE.oddReflectHalf`, `TauCeti.PDE.gradOddReflectHalf`, `TauCeti.PDE.evenReflectHalf`:
  odd and even reflections of scalar and vector fields from `B_r⁺` to `B_r`.
* `TauCeti.PDE.exists_oddReflect_w1p`: constructs the odd reflection `ũ ∈ H¹(B_r)` of a
  function `u ∈ H¹(B_r⁺)` vanishing on `{x 0 = 0}`.
* `TauCeti.PDE.exists_tangentialDeriv_oddReflect_w1p`: constructs `∂_γ ũ ∈ H¹(B_r)` (`γ ≠ 0`)
  from `W ∈ W^{2,2}(B_r⁺)`.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE
open MongeAmpere (reflect0 reflect0_apply_zero)
private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Open balls, half-balls, reflection, and folding -/

section Geometry
/-- Open ball of radius `r` centered at `0` in `ℝ^{m+1}` as an `Opens`. -/
@[expose] def MongeAmpere.ballOpen (m : ℕ) (r : ℝ) : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
  ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩
open MongeAmpere (ballOpen)
/-- Open upper half-ball `ball 0 r ∩ {z | 0 < z 0}` in `ℝ^{m+1}` as an `Opens`. -/
@[expose] def halfBallOpen (m : ℕ) (r : ℝ) : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
  ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∩ {z | 0 < z 0}, isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous)⟩

@[simp] theorem MongeAmpere.mem_ballOpen {m : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ ballOpen m r ↔ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r := Iff.rfl
open MongeAmpere (mem_ballOpen)
@[simp] theorem mem_halfBallOpen {m : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ halfBallOpen m r ↔ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∧ 0 < x 0 := Iff.rfl

theorem reflect0_apply_ne {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) {i : Fin (m + 1)}
    (hi : i ≠ 0) : reflect0 m x i = x i := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
  exact reflect0_apply_succ m x j

theorem measurePreserving_reflect0 (m : ℕ) : MeasurePreserving (reflect0 m) volume volume :=
  (reflect0 m).measurePreserving

theorem reflect0_mem_ball {m : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    reflect0 m x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ↔
      x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r := by
  simp only [mem_ball, dist_zero_right, (reflect0 m).norm_map]

theorem reflect0_single {m : ℕ} (i : Fin (m + 1)) :
    reflect0 m (EuclideanSpace.single i (1 : ℝ)) =
      if i = 0 then -EuclideanSpace.single (0 : Fin (m + 1)) 1
      else EuclideanSpace.single i 1 := by
  by_cases hi : i = 0
  · subst hi
    simp [reflect0_single_zero]
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    simp [reflect0_single_succ, Fin.succ_ne_zero]

theorem inner_reflect0_left {m : ℕ} (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪reflect0 m x, y⟫_ℝ = ⟪x, reflect0 m y⟫_ℝ := by
  calc ⟪reflect0 m x, y⟫_ℝ = ⟪reflect0 m x, reflect0 m (reflect0 m y)⟫_ℝ := by
          rw [reflect0_reflect0]
    _ = ⟪x, reflect0 m y⟫_ℝ := (reflect0 m).inner_map_map x (reflect0 m y)

/-- Fold `ℝ^{m+1}` into the closed upper half-space `{x | 0 ≤ x 0}` via `x ↦ (|x 0|, x')`. -/
@[expose]
def fold0 {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  if 0 ≤ x 0 then x else reflect0 m x

@[simp]
theorem fold0_of_nonneg {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : 0 ≤ x 0) :
    fold0 x = x := by
  simp [fold0, hx]

@[simp]
theorem fold0_of_neg {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x 0 < 0) :
    fold0 x = reflect0 m x := by
  simp [fold0, not_le.2 hx]

theorem fold0_zero_coord {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (fold0 x) 0 = |x 0| := by
  by_cases hx : 0 ≤ x 0
  · rw [fold0_of_nonneg hx, abs_of_nonneg hx]
  · rw [fold0_of_neg (lt_of_not_ge hx), reflect0_apply_zero, abs_of_neg (lt_of_not_ge hx)]

theorem fold0_ne_zero_coord {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) {i : Fin (m + 1)}
    (hi : i ≠ 0) : (fold0 x) i = x i := by
  by_cases hx : 0 ≤ x 0
  · rw [fold0_of_nonneg hx]
  · rw [fold0_of_neg (lt_of_not_ge hx), reflect0_apply_ne _ hi]

theorem fold0_nonneg {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) : 0 ≤ (fold0 x) 0 := by
  rw [fold0_zero_coord]; exact abs_nonneg _

theorem norm_fold0 {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) : ‖fold0 x‖ = ‖x‖ := by
  by_cases hx : 0 ≤ x 0
  · rw [fold0_of_nonneg hx]
  · rw [fold0_of_neg (lt_of_not_ge hx), (reflect0 m).norm_map]

theorem fold0_mem_ball {m : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r) :
    fold0 x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r := by
  simpa only [mem_ball, dist_zero_right, norm_fold0] using hx

theorem fold0_mem_closedBall {m : ℕ} {r : ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) :
    fold0 x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r := by
  simpa only [mem_closedBall, dist_zero_right, norm_fold0] using hx

theorem lipschitzWith_one_fold0 (m : ℕ) : LipschitzWith 1 (fold0 (m := m)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  by_cases hi : i = 0
  · subst hi
    simp only [PiLp.sub_apply, fold0_zero_coord, Real.norm_eq_abs, sq_abs]
    exact sq_le_sq.2 (by simpa only [abs_abs] using abs_abs_sub_abs_le_abs_sub (x 0) (y 0))
  · simp only [PiLp.sub_apply, fold0_ne_zero_coord _ hi, le_rfl]

theorem fold0_add_smul_tangential {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1)))
    {γ : Fin (m + 1)} (hγ : γ ≠ 0) (t : ℝ) :
    fold0 (x + t • EuclideanSpace.single γ (1 : ℝ)) =
      fold0 x + t • EuclideanSpace.single γ (1 : ℝ) := by
  ext i
  by_cases hi : i = 0
  · subst hi
    simp [fold0_zero_coord, EuclideanSpace.single, Ne.symm hγ]
  · simp [fold0_ne_zero_coord _ hi]

/-- Even reflection of a matrix field across `{x 0 = 0}`: `x ↦ a (fold0 x)`. -/
@[expose] def evenReflectMatrix {m : ℕ}
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  a (fold0 x)

@[simp]
theorem evenReflectMatrix_of_nonneg {m : ℕ}
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : 0 ≤ x 0) :
    evenReflectMatrix a x = a x := by
  simp [evenReflectMatrix, fold0_of_nonneg hx]

theorem evenReflectMatrix_reflect0 {m : ℕ}
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    evenReflectMatrix a (reflect0 m x) = evenReflectMatrix a x := by
  unfold evenReflectMatrix
  congr 1
  ext i
  by_cases hi : i = 0
  · subst hi; simp [fold0_zero_coord, reflect0_apply_zero]
  · simp [fold0_ne_zero_coord _ hi, reflect0_apply_ne _ hi]

theorem lineDeriv_evenReflectMatrix_tangential {m : ℕ} {R : ℝ}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (ha_d : ∀ i j, DifferentiableOn ℝ (fun y ↦ a y i j)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    {γ : Fin (m + 1)} (hγ : γ ≠ 0) (i j : Fin (m + 1)) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :
    lineDeriv ℝ (fun y ↦ evenReflectMatrix a y i j) x (EuclideanSpace.single γ (1 : ℝ)) =
      fderiv ℝ (fun y ↦ a y i j) (fold0 x) (EuclideanSpace.single γ (1 : ℝ)) := by
  have hfx : fold0 x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R := fold0_mem_ball hx
  have hfd : HasFDerivAt (fun y ↦ a y i j) (fderiv ℝ (fun y ↦ a y i j) (fold0 x)) (fold0 x) :=
    ((ha_d i j (fold0 x) hfx).differentiableAt (isOpen_ball.mem_nhds hfx)).hasFDerivAt
  have hderiv : HasDerivAt
      (fun t : ℝ ↦ evenReflectMatrix a (x + t • EuclideanSpace.single γ (1 : ℝ)) i j)
      (fderiv ℝ (fun y ↦ a y i j) (fold0 x) (EuclideanSpace.single γ (1 : ℝ))) 0 := by
    have hfun :
        (fun t : ℝ ↦ evenReflectMatrix a (x + t • EuclideanSpace.single γ (1 : ℝ)) i j) =
        (fun y ↦ a y i j) ∘
          (fun t : ℝ ↦ fold0 x + t • EuclideanSpace.single γ (1 : ℝ)) := by
      ext t; simp [evenReflectMatrix, fold0_add_smul_tangential x hγ t]
    rw [hfun]
    have hline : HasDerivAt (fun t : ℝ ↦ fold0 x + t • EuclideanSpace.single γ (1 : ℝ))
        (EuclideanSpace.single γ (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single γ (1 : ℝ))).const_add (fold0 x)
    have hfd0 : HasFDerivAt (fun y ↦ a y i j) (fderiv ℝ (fun y ↦ a y i j) (fold0 x))
        (fold0 x + (0 : ℝ) • EuclideanSpace.single γ (1 : ℝ)) := by
      simpa only [zero_smul, add_zero] using hfd
    exact hfd0.comp_hasDerivAt (0 : ℝ) hline
  rw [lineDeriv, hderiv.deriv]

theorem measure_hyperplane_zero (m : ℕ) :
    volume {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 = 0} = 0 := by
  let p0 : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).toLinearMap
  have heq : {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 = 0} = (p0.ker : Set _) := by
    ext x; simp [p0, LinearMap.mem_ker]
  rw [heq]
  exact Measure.addHaar_submodule volume _ (by
    intro htop
    have h1 : EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) ∈ p0.ker :=
      htop.symm ▸ Submodule.mem_top
    simp [p0, LinearMap.mem_ker, EuclideanSpace.single] at h1)

end Geometry

/-! ## Integration by parts on half-balls and reflected Sobolev functions -/

section SobolevReflection
open MongeAmpere (ballOpen mem_ballOpen)

/-- Integration by parts on a half-ball `B_r⁺` for `w ∈ H¹(B_r⁺)` that vanishes on the flat
boundary in the sense that `ψ w ∈ H¹₀(B_r⁺)` for all `ψ ∈ C_c^∞(B_r)`. -/
private theorem integral_lineDeriv_halfBall_of_hu0 {m : ℕ} {r : ℝ}
    {w : W1p volume (halfBallOpen m r) 2}
    (hw0 : ∀ ψ : Euc m → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : Euc m) r →
      ∃ v : W1p0 volume (halfBallOpen m r) 2,
        W1p.value (v : W1p volume (halfBallOpen m r) 2) =ᵐ[volume.restrict (halfBallOpen m r)]
          fun x ↦ ψ x * W1p.value w x)
    (v : Euc m) (φ : 𝓓(ballOpen m r, ℝ)) :
    ∫ x in halfBallOpen m r, lineDeriv ℝ (φ : Euc m → ℝ) x v * W1p.value w x =
      -∫ x in halfBallOpen m r, (φ : Euc m → ℝ) x * ⟪W1p.gradient w x, v⟫_ℝ := by
  -- Choose a smooth cutoff `ψ ∈ C_c^∞(B_r)` equal to `1` on a neighborhood of `tsupport φ`.
  obtain ⟨ψ, hψ_cd, -, hψ_one, hψ_cpt, hψ_supp⟩ :=
    φ.hasCompactSupport.isCompact.exists_contDiff_cutoff isOpen_ball φ.tsupport_subset
  obtain ⟨u₀, hu₀⟩ := hw0 ψ hψ_cd hψ_cpt hψ_supp
  -- On `B_r⁺`, `u₀` and `w` agree a.e. on `tsupport φ`, and so do their weak gradients.
  have hu₀_eq : ∀ᵐ x ∂volume.restrict (halfBallOpen m r),
      x ∈ tsupport (φ : Euc m → ℝ) → W1p.value (u₀ : W1p volume (halfBallOpen m r) 2) x =
        W1p.value w x := by
    filter_upwards [hu₀] with x hx hmem
    have h1 : ψ x = 1 := interior_subset (hψ_one hmem)
    rw [hx, h1, one_mul]
  have hgrad_eq : ∀ᵐ x ∂volume.restrict (halfBallOpen m r),
      x ∈ interior (ψ ⁻¹' {1}) → W1p.gradient (u₀ : W1p volume (halfBallOpen m r) 2) x =
        W1p.gradient w x := by
    let V : Opens (Euc m) := ⟨(halfBallOpen m r : Set (Euc m)) ∩ interior (ψ ⁻¹' {1}),
      (halfBallOpen m r).isOpen.inter isOpen_interior⟩
    have hV : V ≤ halfBallOpen m r := inter_subset_left
    have hvalV : W1p.value (W1p.restrictL hV (u₀ : W1p volume (halfBallOpen m r) 2) -
        W1p.restrictL hV w) =ᵐ[volume.restrict V] 0 := by
      have hsub := W1p.value_sub_ae (W1p.restrictL hV (u₀ : W1p volume (halfBallOpen m r) 2))
        (W1p.restrictL hV w)
      filter_upwards [hsub, W1p.value_restrictL_ae hV (u₀ : W1p volume (halfBallOpen m r) 2),
        W1p.value_restrictL_ae hV w,
        ae_restrict_of_ae_restrict_of_subset hV hu₀,
        ae_restrict_mem V.isOpen.measurableSet] with x h1 h2 h3 h4 hxV
      rw [h1, Pi.sub_apply, h2, h3, h4, show ψ x = 1 from interior_subset hxV.2, one_mul, sub_self]
      rfl
    have hgradV := W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (le_refl V) hvalV
    have hsubg := map_sub W1p.gradient (W1p.restrictL hV (u₀ : W1p volume (halfBallOpen m r) 2))
      (W1p.restrictL hV w)
    have hdiff : ∀ᵐ x ∂volume.restrict V,
        W1p.gradient (u₀ : W1p volume (halfBallOpen m r) 2) x = W1p.gradient w x := by
      filter_upwards [hgradV, Lp.coeFn_sub (W1p.gradient (W1p.restrictL hV
          (u₀ : W1p volume (halfBallOpen m r) 2))) (W1p.gradient (W1p.restrictL hV w)),
        W1p.gradient_restrictL_ae hV (u₀ : W1p volume (halfBallOpen m r) 2),
        W1p.gradient_restrictL_ae hV w] with x h1 h2 h3 h4
      rw [hsubg] at h1
      have h0 : W1p.gradient (W1p.restrictL hV (u₀ : W1p volume (halfBallOpen m r) 2)) x -
          W1p.gradient (W1p.restrictL hV w) x = 0 := by
        simpa [Pi.sub_apply] using h2.symm.trans h1
      rw [h3, h4] at h0
      exact sub_eq_zero.1 h0
    rw [ae_restrict_iff' (halfBallOpen m r).isOpen.measurableSet]
    have hV_iff := (ae_restrict_iff' V.isOpen.measurableSet).1 hdiff
    filter_upwards [hV_iff] with x hx hxH hxint
    exact hx ⟨hxH, hxint⟩
  -- Continuous linear functional `η ↦ ∫_{B_r⁺} (∂_v φ) η + ∫_{B_r⁺} φ ⟪∇η, v⟫` on `H¹`.
  let _ : IsFiniteMeasure (volume.restrict (halfBallOpen m r)) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
      (measure_ball_lt_top (x := (0 : Euc m)) (r := r)).ne
      (measure_mono (inter_subset_left : (halfBallOpen m r : Set (Euc m)) ⊆ ball 0 r)))
  let dφ : Euc m → ℝ := fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x v
  have hdφ_c : Continuous dφ :=
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).congr fun x ↦
      ((φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv).symm
  have hdφ_cpt : HasCompactSupport dφ := by
    have heq : dφ = (fun L : Euc m →L[ℝ] ℝ ↦ L v) ∘ fderiv ℝ (φ : Euc m → ℝ) :=
      funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [heq]
    exact (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left rfl
  have hdφ_mem : MemLp dφ 2 (volume.restrict (halfBallOpen m r)) := by
    obtain ⟨C, hC⟩ := hdφ_c.bounded_above_of_compact_support hdφ_cpt
    exact MemLp.of_bound hdφ_c.aestronglyMeasurable C (ae_of_all _ hC)
  have hφ_mem : MemLp (fun x ↦ (φ : Euc m → ℝ) x • v) 2
      (volume.restrict (halfBallOpen m r)) := by
    obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    refine MemLp.of_bound (φ.continuous.smul continuous_const).aestronglyMeasurable (C * ‖v‖)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  let L₁ : W1p volume (halfBallOpen m r) 2 →L[ℝ] ℝ :=
    (innerSL ℝ (hdφ_mem.toLp dφ)).comp W1p.value +
    (innerSL ℝ (hφ_mem.toLp (fun x ↦ (φ : Euc m → ℝ) x • v))).comp W1p.gradient
  have hL₁_apply : ∀ η : W1p volume (halfBallOpen m r) 2,
      L₁ η = (∫ x in halfBallOpen m r,
          lineDeriv ℝ (φ : Euc m → ℝ) x v * W1p.value η x) +
        (∫ x in halfBallOpen m r,
          (φ : Euc m → ℝ) x * ⟪W1p.gradient η x, v⟫_ℝ) := fun η ↦ by
    change innerSL ℝ (hdφ_mem.toLp dφ) (W1p.value η) +
      innerSL ℝ (hφ_mem.toLp (fun x ↦ (φ : Euc m → ℝ) x • v)) (W1p.gradient η) = _
    simp only [innerSL_apply_apply, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hdφ_mem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    · refine integral_congr_ae ?_
      filter_upwards [hφ_mem.coeFn_toLp] with x hx
      rw [hx, real_inner_smul_left, real_inner_comm]
  have hL₁_zero : L₁ (u₀ : W1p volume (halfBallOpen m r) 2) = 0 := by
    have hsub : (w1p0Submodule volume (halfBallOpen m r) 2 : Set _) ⊆ {η | L₁ η = 0} :=
      w1p0Submodule_subset_of_isClosed (isClosed_eq L₁.continuous continuous_const) fun θ ↦ by
        rw [mem_ofPred_eq, hL₁_apply]
        have h1 : ∫ x in halfBallOpen m r,
            lineDeriv ℝ (φ : Euc m → ℝ) x v * W1p.value (W1p.ofTestFunctionₗ volume
              (halfBallOpen m r) 2 θ) x =
            ∫ x, lineDeriv ℝ (φ : Euc m → ℝ) x v * (θ : Euc m → ℝ) x := by
          calc
            ∫ x in halfBallOpen m r, lineDeriv ℝ (φ : Euc m → ℝ) x v *
                W1p.value (W1p.ofTestFunctionₗ volume (halfBallOpen m r) 2 θ) x
                = ∫ x in halfBallOpen m r,
                    lineDeriv ℝ (φ : Euc m → ℝ) x v * (θ : Euc m → ℝ) x := by
                  refine integral_congr_ae ?_
                  filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) θ] with
                    x hx
                  rw [hx]
            _ = ∫ x, lineDeriv ℝ (φ : Euc m → ℝ) x v * (θ : Euc m → ℝ) x :=
                  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
                    simp [θ.zero_on_compl hx]
        have h2 : ∫ x in halfBallOpen m r,
            (φ : Euc m → ℝ) x * ⟪W1p.gradient (W1p.ofTestFunctionₗ volume
              (halfBallOpen m r) 2 θ) x, v⟫_ℝ =
            ∫ x, (φ : Euc m → ℝ) x * lineDeriv ℝ (θ : Euc m → ℝ) x v := by
          calc
            ∫ x in halfBallOpen m r, (φ : Euc m → ℝ) x *
                ⟪W1p.gradient (W1p.ofTestFunctionₗ volume (halfBallOpen m r) 2 θ) x, v⟫_ℝ
                = ∫ x in halfBallOpen m r,
                    (φ : Euc m → ℝ) x * lineDeriv ℝ (θ : Euc m → ℝ) x v := by
                  refine integral_congr_ae ?_
                  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 θ] with x hx
                  rw [W1p.gradient_ofTestFunctionₗ, hx, inner_gradient_left,
                    (θ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
            _ = ∫ x, (φ : Euc m → ℝ) x * lineDeriv ℝ (θ : Euc m → ℝ) x v :=
                  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
                    simp [lineDeriv_of_notMem_tsupport fun h ↦ hx (θ.tsupport_subset h)]
        rw [h1, h2]
        have hweak := (hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
          (Ω := (⊤ : Opens (Euc m)))
          (φ.contDiff.of_le (by simp)).contDiffOn).hasWeakLineDerivOn v
        let hθtop : 𝓓((⊤ : Opens (Euc m)), ℝ) :=
          ⟨θ, θ.contDiff, θ.hasCompactSupport, subset_univ _⟩
        have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul hθtop
        have heq1 : (∫ x, lineDeriv ℝ (θ : Euc m → ℝ) x v * (φ : Euc m → ℝ) x) =
            -∫ x, (θ : Euc m → ℝ) x * lineDeriv ℝ (φ : Euc m → ℝ) x v := by
          simpa only [hθtop, TestFunction.coe_mk, smul_eq_mul, innerSL_apply_apply,
            inner_gradient_left,
            (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv] using hibp
        have hcomm1 : (∫ x, lineDeriv ℝ (φ : Euc m → ℝ) x v * (θ : Euc m → ℝ) x) =
            ∫ x, (θ : Euc m → ℝ) x * lineDeriv ℝ (φ : Euc m → ℝ) x v := by
          congr 1; ext x; ring
        have hcomm2 : (∫ x, (φ : Euc m → ℝ) x * lineDeriv ℝ (θ : Euc m → ℝ) x v) =
            ∫ x, lineDeriv ℝ (θ : Euc m → ℝ) x v * (φ : Euc m → ℝ) x := by
          congr 1; ext x; ring
        linarith
    exact hsub u₀.property
  rw [hL₁_apply] at hL₁_zero
  have hi1 : ∫ x in halfBallOpen m r, lineDeriv ℝ (φ : Euc m → ℝ) x v *
      W1p.value (u₀ : W1p volume (halfBallOpen m r) 2) x =
      ∫ x in halfBallOpen m r, lineDeriv ℝ (φ : Euc m → ℝ) x v * W1p.value w x := by
    refine integral_congr_ae ?_
    filter_upwards [hu₀_eq] with x hx
    by_cases hmem : x ∈ tsupport (φ : Euc m → ℝ)
    · rw [hx hmem]
    · simp [lineDeriv_of_notMem_tsupport hmem]
  have hi2 : ∫ x in halfBallOpen m r, (φ : Euc m → ℝ) x *
      ⟪W1p.gradient (u₀ : W1p volume (halfBallOpen m r) 2) x, v⟫_ℝ =
      ∫ x in halfBallOpen m r, (φ : Euc m → ℝ) x * ⟪W1p.gradient w x, v⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hgrad_eq] with x hx
    by_cases hmem : x ∈ tsupport (φ : Euc m → ℝ)
    · rw [hx (hψ_one hmem)]
    · simp [image_eq_zero_of_notMem_tsupport hmem]
  linarith

/-- Integration by parts on `B_r⁺` against any smooth `ψ ∈ C_c^∞(B_r)` vanishing on
`{x 0 = 0}`, valid for EVERY `g ∈ H¹(B_r⁺)` without boundary assumptions on `g`. -/
private theorem integral_lineDeriv_halfBall_of_vanish_zero {m : ℕ} {r : ℝ}
    (g : W1p volume (halfBallOpen m r) 2) (v : Euc m)
    {ψ : Euc m → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ ball (0 : Euc m) r) (hψ_zero : ∀ x, x 0 = 0 → ψ x = 0) :
    ∫ x in halfBallOpen m r, lineDeriv ℝ ψ x v * W1p.value g x =
      -∫ x in halfBallOpen m r, ψ x * ⟪W1p.gradient g x, v⟫_ℝ := by
  let _ : IsFiniteMeasure (volume.restrict (halfBallOpen m r)) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
      (measure_ball_lt_top (x := (0 : Euc m)) (r := r)).ne
      (measure_mono (inter_subset_left : (halfBallOpen m r : Set (Euc m)) ⊆ ball 0 r)))
  have hψ_mem : MemLp ψ 2 (volume.restrict (halfBallOpen m r)) := by
    obtain ⟨C, hC⟩ := hψ_cd.continuous.bounded_above_of_compact_support hψ_cpt
    exact MemLp.of_bound hψ_cd.continuous.aestronglyMeasurable C (ae_of_all _ hC)
  have hgψ_mem : MemLp (∇ ψ) 2 (volume.restrict (halfBallOpen m r)) := by
    have hc : Continuous (∇ ψ) :=
      ((InnerProductSpace.toDual ℝ (Euc m)).symm.continuous).comp
        (hψ_cd.continuous_fderiv (by simp))
    have hcpt : HasCompactSupport (∇ ψ) :=
      (hψ_cpt.fderiv (𝕜 := ℝ)).comp_left (map_zero _)
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcpt
    exact MemLp.of_bound hc.aestronglyMeasurable C (ae_of_all _ hC)
  obtain ⟨uψ, huψ_val, huψ_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn (hψ_cd.of_le (by simp)).contDiffOn
      hψ_mem hgψ_mem
  have huψ0 : uψ ∈ w1p0Submodule volume (halfBallOpen m r) 2 := by
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
      (isBounded_ball.subset inter_subset_left) hψ_cd.continuous.continuousOn ?_ huψ_val
    intro x hx
    have hx_cl : x ∈ closure (ball (0 : Euc m) r ∩ {z : Euc m | 0 < z 0}) := hx.1
    have hx_nint : x ∉ ball (0 : Euc m) r ∩ {z : Euc m | 0 < z 0} := by
      simpa [(halfBallOpen m r).isOpen.interior_eq] using hx.2
    have hx_nn : 0 ≤ x 0 := by
      have hcl_sub : closure (ball (0 : Euc m) r ∩ {z : Euc m | 0 < z 0}) ⊆
          {z : Euc m | 0 ≤ z 0} :=
        closure_minimal (inter_subset_right.trans fun z hz ↦ le_of_lt (show 0 < z 0 from hz))
          (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous)
      exact hcl_sub hx_cl
    by_cases hx0 : x 0 = 0
    · exact hψ_zero x hx0
    · have hpos : 0 < x 0 := lt_of_le_of_ne hx_nn (Ne.symm hx0)
      have hnb : x ∉ ball (0 : Euc m) r := fun hb ↦ hx_nint ⟨hb, hpos⟩
      exact image_eq_zero_of_notMem_tsupport fun hs ↦ hnb (hψ_supp hs)
  -- The functional `η ↦ ∫_{B_r⁺} ⟪∇η, v⟫ * g + ∫_{B_r⁺} η * ⟪∇g, v⟫` vanishes on `H¹₀`.
  have hvg_mem : MemLp (fun x ↦ W1p.value g x • v) 2
      (volume.restrict (halfBallOpen m r : Set (Euc m))) :=
    (Lp.memLp (W1p.value g)).of_le_mul (c := ‖v‖)
      ((Lp.memLp (W1p.value g)).aestronglyMeasurable.smul aestronglyMeasurable_const)
      (ae_of_all _ fun x ↦ by rw [norm_smul, mul_comm])
  have hdg_mem : MemLp (fun x ↦ ⟪W1p.gradient g x, v⟫_ℝ) 2
      (volume.restrict (halfBallOpen m r : Set (Euc m))) :=
    MemLp.inner_const (Lp.memLp (W1p.gradient g)) v
  let vg : Lp (Euc m) 2 (volume.restrict (halfBallOpen m r : Set (Euc m))) := hvg_mem.toLp _
  let dg : Lp ℝ 2 (volume.restrict (halfBallOpen m r : Set (Euc m))) := hdg_mem.toLp _
  let L₂ : W1p volume (halfBallOpen m r) 2 →L[ℝ] ℝ :=
    (innerSL ℝ vg).comp W1p.gradient + (innerSL ℝ dg).comp W1p.value
  have hL₂_apply : ∀ η : W1p volume (halfBallOpen m r) 2,
      L₂ η = (∫ x in halfBallOpen m r, ⟪W1p.gradient η x, v⟫_ℝ * W1p.value g x) +
        (∫ x in halfBallOpen m r, W1p.value η x * ⟪W1p.gradient g x, v⟫_ℝ) := fun η ↦ by
    change innerSL ℝ vg (W1p.gradient η) + innerSL ℝ dg (W1p.value η) = _
    simp only [innerSL_apply_apply, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hvg_mem.coeFn_toLp] with x hx
      rw [hx, real_inner_smul_left, real_inner_comm, mul_comm]
    · refine integral_congr_ae ?_
      filter_upwards [hdg_mem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]
  have hL₂_zero : L₂ uψ = 0 := by
    have hsub : (w1p0Submodule volume (halfBallOpen m r) 2 : Set _) ⊆ {η | L₂ η = 0} :=
      w1p0Submodule_subset_of_isClosed (isClosed_eq L₂.continuous continuous_const) fun θ ↦ by
        rw [mem_ofPred_eq, hL₂_apply]
        have hweak := (W1p.hasWeakFDerivOn g).hasWeakLineDerivOn v
        have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul θ
        have h1 : ∫ x in halfBallOpen m r,
            ⟪W1p.gradient (W1p.ofTestFunctionₗ volume (halfBallOpen m r) 2 θ) x, v⟫_ℝ *
              W1p.value g x =
            ∫ x, lineDeriv ℝ (θ : Euc m → ℝ) x v * W1p.value g x := by
          calc
            ∫ x in halfBallOpen m r,
                ⟪W1p.gradient (W1p.ofTestFunctionₗ volume (halfBallOpen m r) 2 θ) x, v⟫_ℝ *
                  W1p.value g x
                = ∫ x in halfBallOpen m r,
                    lineDeriv ℝ (θ : Euc m → ℝ) x v * W1p.value g x := by
                  refine integral_congr_ae ?_
                  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 θ] with x hx
                  rw [W1p.gradient_ofTestFunctionₗ, hx, inner_gradient_left,
                    (θ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
            _ = ∫ x, lineDeriv ℝ (θ : Euc m → ℝ) x v * W1p.value g x :=
                  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
                    simp [lineDeriv_of_notMem_tsupport fun h ↦ hx (θ.tsupport_subset h)]
        have h2 : ∫ x in halfBallOpen m r,
            W1p.value (W1p.ofTestFunctionₗ volume (halfBallOpen m r) 2 θ) x *
              ⟪W1p.gradient g x, v⟫_ℝ =
            ∫ x, (θ : Euc m → ℝ) x * ⟪W1p.gradient g x, v⟫_ℝ := by
          calc
            ∫ x in halfBallOpen m r,
                W1p.value (W1p.ofTestFunctionₗ volume (halfBallOpen m r) 2 θ) x *
                  ⟪W1p.gradient g x, v⟫_ℝ
                = ∫ x in halfBallOpen m r,
                    (θ : Euc m → ℝ) x * ⟪W1p.gradient g x, v⟫_ℝ := by
                  refine integral_congr_ae ?_
                  filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) θ] with
                    x hx
                  rw [hx]
            _ = ∫ x, (θ : Euc m → ℝ) x * ⟪W1p.gradient g x, v⟫_ℝ :=
                  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
                    simp [θ.zero_on_compl hx]
        rw [h1, h2]
        simp only [smul_eq_mul, innerSL_apply_apply] at hibp
        linarith
    exact hsub huψ0
  rw [hL₂_apply] at hL₂_zero
  have hi1 : ∫ x in halfBallOpen m r, ⟪W1p.gradient uψ x, v⟫_ℝ * W1p.value g x =
      ∫ x in halfBallOpen m r, lineDeriv ℝ ψ x v * W1p.value g x := by
    refine integral_congr_ae ?_
    filter_upwards [huψ_grad] with x hx
    rw [hx, inner_gradient_left, (hψ_cd.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hi2 : ∫ x in halfBallOpen m r, W1p.value uψ x * ⟪W1p.gradient g x, v⟫_ℝ =
      ∫ x in halfBallOpen m r, ψ x * ⟪W1p.gradient g x, v⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [huψ_val] with x hx
    rw [hx]
  linarith

/-- Helper: product of a directional derivative of a test function with an `L¹` function is
integrable. -/
private theorem integrableOn_lineDeriv_mul {m : ℕ} {r : ℝ} {s : Set (Euc m)}
    (φ : 𝓓(ballOpen m r, ℝ)) (v : Euc m) {f : Euc m → ℝ} (hf : IntegrableOn f s volume) :
    IntegrableOn (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x v * f x) s volume := by
  have hd_c : Continuous (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x v) :=
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).congr fun x ↦
      ((φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv).symm
  have hd_cpt : HasCompactSupport (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x v) := by
    have heq : (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x v) =
        (fun L : Euc m →L[ℝ] ℝ ↦ L v) ∘ fderiv ℝ (φ : Euc m → ℝ) :=
      funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [heq]
    exact (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left rfl
  obtain ⟨C, hC⟩ := hd_c.bounded_above_of_compact_support hd_cpt
  exact Integrable.bdd_mul hf hd_c.aestronglyMeasurable (ae_of_all _ hC)

/-- Tangential integration by parts on `B_r⁺`: for ANY `g ∈ H¹(B_r⁺)`, `φ ∈ 𝓓(B_r, ℝ)`, and
tangential direction `e_γ` (`γ ≠ 0`), `∫_{B_r⁺} (∂_γ φ) g = -∫_{B_r⁺} φ ∂_γ g`. -/
private theorem integral_lineDeriv_halfBall_tangential {m : ℕ} {r : ℝ}
    (g : W1p volume (halfBallOpen m r) 2) {γ : Fin (m + 1)} (hγ : γ ≠ 0)
    (φ : 𝓓(ballOpen m r, ℝ)) :
    ∫ x in halfBallOpen m r,
        lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single γ 1) * W1p.value g x =
      -∫ x in halfBallOpen m r,
        (φ : Euc m → ℝ) x * ⟪W1p.gradient g x, EuclideanSpace.single γ 1⟫_ℝ := by
  -- Smooth 1D cutoff `η : ℝ → ℝ` with `η = 0` on `(-∞, 1/2]` and `η = 1` on `[1, ∞)`.
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let η : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else 1 - b t
  have hη_zero : ∀ t ≤ (1 / 2 : ℝ), η t = 0 := fun t ht ↦ by
    by_cases h0 : t ≤ 0
    · simp [η, h0]
    · push Not at h0
      simp only [η, not_le.2 h0, ite_false]
      have hmem : t ∈ closedBall (0 : ℝ) b.rIn := by
        rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos h0]
        exact ht
      rw [b.one_of_mem_closedBall hmem, sub_self]
  have hη_one : ∀ t ≥ (1 : ℝ), η t = 1 := fun t ht ↦ by
    have hpos : ¬t ≤ 0 := not_le.2 (by linarith)
    simp only [η, hpos, ite_false]
    have hdist : b.rOut ≤ dist t 0 := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact ht
    rw [b.zero_of_le_dist hdist]
    ring
  have hη_cd : ContDiff ℝ ∞ η := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t < 1 / 2
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact hη_zero s hs.le
    · push Not at ht
      have hpos : 0 < t := by linarith
      refine ((contDiff_const (c := (1 : ℝ))).sub b.contDiff).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      simp [η, not_le.2 hs]
  have hη_bdd : ∀ t, |η t| ≤ 1 := fun t ↦ by
    by_cases h0 : t ≤ 0
    · simp [η, h0]
    · simp only [η, h0, ite_false]
      have h1 : 0 ≤ b t := b.nonneg
      have h2 : b t ≤ 1 := b.le_one
      rw [abs_le]; constructor <;> linarith
  -- Apply `integral_lineDeriv_halfBall_of_vanish_zero` to `ψ_k(x) = η((k + 1) * x 0) * φ x`.
  let ψ : ℕ → Euc m → ℝ := fun k x ↦ η (((k : ℝ) + 1) * x 0) * (φ : Euc m → ℝ) x
  have hψ_ibp : ∀ k : ℕ,
      ∫ x in halfBallOpen m r,
          η (((k : ℝ) + 1) * x 0) *
            (lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single γ 1) * W1p.value g x) =
        -∫ x in halfBallOpen m r,
          η (((k : ℝ) + 1) * x 0) *
            ((φ : Euc m → ℝ) x *
              ⟪W1p.gradient g x, EuclideanSpace.single γ 1⟫_ℝ) := fun k ↦ by
    have hηk_cd : ContDiff ℝ ∞ (fun x : Euc m ↦ η (((k : ℝ) + 1) * x 0)) :=
      hη_cd.comp (contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))) : Euc m →L[ℝ] ℝ).contDiff)
    have hψ_cd : ContDiff ℝ ∞ (ψ k) := hηk_cd.mul φ.contDiff
    have hψ_cpt : HasCompactSupport (ψ k) := φ.hasCompactSupport.mul_left
    have hψ_supp : tsupport (ψ k) ⊆ ball (0 : Euc m) r :=
      (tsupport_mul_subset_right (f := fun x : Euc m ↦ η (((k : ℝ) + 1) * x 0))
        (g := (φ : Euc m → ℝ))).trans φ.tsupport_subset
    have hψ_zero : ∀ x, x 0 = 0 → ψ k x = 0 := fun x hx0 ↦ by
      simp [ψ, hx0, hη_zero 0 (by norm_num)]
    have hld : ∀ x, lineDeriv ℝ (ψ k) x (EuclideanSpace.single γ 1) =
        η (((k : ℝ) + 1) * x 0) *
          lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single γ 1) := fun x ↦ by
      have hconst : (fun t : ℝ ↦
            η (((k : ℝ) + 1) * ((x + t • EuclideanSpace.single γ (1 : ℝ)) : Euc m) 0)) =
          fun _ ↦ η (((k : ℝ) + 1) * x 0) := by
        ext t
        have h0 : ((x + t • EuclideanSpace.single γ (1 : ℝ)) : Euc m) 0 = x 0 := by
          simp [EuclideanSpace.single, Ne.symm hγ]
        rw [h0]
      have hfun : (fun t : ℝ ↦ ψ k (x + t • EuclideanSpace.single γ 1)) =
          fun t ↦ η (((k : ℝ) + 1) * x 0) *
            (φ : Euc m → ℝ) (x + t • EuclideanSpace.single γ 1) := by
        ext t
        simp only [ψ]
        exact congrArg (· * (φ : Euc m → ℝ) (x + t • EuclideanSpace.single γ 1))
          (congrFun hconst t)
      rw [lineDeriv, hfun, deriv_const_mul_field]
      rfl
    have hibp := integral_lineDeriv_halfBall_of_vanish_zero g (EuclideanSpace.single γ 1)
      hψ_cd hψ_cpt hψ_supp hψ_zero
    simpa only [hld, ψ, mul_assoc] using hibp
  -- Pass to the limit `k → ∞` by dominated convergence.
  let _ : IsFiniteMeasure (volume.restrict (halfBallOpen m r)) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
      (measure_ball_lt_top (x := (0 : Euc m)) (r := r)).ne
      (measure_mono (inter_subset_left : (halfBallOpen m r : Set (Euc m)) ⊆ ball 0 r)))
  have hint1 : IntegrableOn
      (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single γ 1) * W1p.value g x)
      (halfBallOpen m r) volume :=
    integrableOn_lineDeriv_mul φ (EuclideanSpace.single γ 1)
      (MemLp.integrable one_le_two (Lp.memLp (W1p.value g)))
  have hint2 : IntegrableOn
      (fun x ↦ (φ : Euc m → ℝ) x * ⟪W1p.gradient g x, EuclideanSpace.single γ 1⟫_ℝ)
      (halfBallOpen m r) volume := by
    obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    exact Integrable.bdd_mul
      (MemLp.integrable one_le_two (MemLp.inner_const (Lp.memLp (W1p.gradient g))
        (EuclideanSpace.single γ 1)))
      φ.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have ht1 : Tendsto (fun k : ℕ ↦ ∫ x in halfBallOpen m r,
      η (((k : ℝ) + 1) * x 0) *
        (lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single γ 1) * W1p.value g x))
      atTop (𝓝 (∫ x in halfBallOpen m r,
        lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single γ 1) * W1p.value g x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦
        ‖lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single γ 1) * W1p.value g x‖)
      (fun k ↦ ((hη_cd.continuous.comp (continuous_const.mul
        (EuclideanSpace.proj (0 : Fin (m + 1))).continuous)).aestronglyMeasurable).mul
        hint1.aestronglyMeasurable)
      hint1.norm (fun k ↦ ae_of_all _ fun x ↦ by
        change ‖η (((k : ℝ) + 1) * x 0) * _‖ ≤ _
        rw [norm_mul (η (((k : ℝ) + 1) * x 0)), Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hη_bdd _)) ?_
    filter_upwards [ae_restrict_mem (halfBallOpen m r).isOpen.measurableSet] with x hx
    have hx0 : 0 < x 0 := hx.2
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / x 0)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
    have hge : 1 ≤ ((k : ℝ) + 1) * x 0 := by
      have h1 : 1 / x 0 < (k : ℝ) + 1 := by
        have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact ((div_lt_iff₀ hx0).1 h1).le
    rw [hη_one _ hge, one_mul]
  have ht2 : Tendsto (fun k : ℕ ↦ -∫ x in halfBallOpen m r,
      η (((k : ℝ) + 1) * x 0) *
        ((φ : Euc m → ℝ) x * ⟪W1p.gradient g x, EuclideanSpace.single γ 1⟫_ℝ))
      atTop (𝓝 (-∫ x in halfBallOpen m r,
        (φ : Euc m → ℝ) x * ⟪W1p.gradient g x, EuclideanSpace.single γ 1⟫_ℝ)) := by
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence (fun x ↦
        ‖(φ : Euc m → ℝ) x * ⟪W1p.gradient g x, EuclideanSpace.single γ 1⟫_ℝ‖)
      (fun k ↦ ((hη_cd.continuous.comp (continuous_const.mul
        (EuclideanSpace.proj (0 : Fin (m + 1))).continuous)).aestronglyMeasurable).mul
        hint2.aestronglyMeasurable)
      hint2.norm (fun k ↦ ae_of_all _ fun x ↦ by
        change ‖η (((k : ℝ) + 1) * x 0) * _‖ ≤ _
        rw [norm_mul (η (((k : ℝ) + 1) * x 0)), Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hη_bdd _)) ?_
    filter_upwards [ae_restrict_mem (halfBallOpen m r).isOpen.measurableSet] with x hx
    have hx0 : 0 < x 0 := hx.2
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / x 0)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
    have hge : 1 ≤ ((k : ℝ) + 1) * x 0 := by
      have h1 : 1 / x 0 < (k : ℝ) + 1 := by
        have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact ((div_lt_iff₀ hx0).1 h1).le
    rw [hη_one _ hge, one_mul]
  exact tendsto_nhds_unique ht1 (ht2.congr fun k ↦ (hψ_ibp k).symm)

/-- Integral over `ball 0 r` splits into `B_r⁺` plus `B_r⁺` composed with `reflect0 m`. -/
theorem setIntegral_ball_eq_add_reflect0 {m : ℕ} {r : ℝ}
    {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hF : IntegrableOn F (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r) volume) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, F x =
      (∫ x in halfBallOpen m r, F x) + (∫ x in halfBallOpen m r, F (reflect0 m x)) := by
  let Bpos : Set (Euc m) := halfBallOpen m r
  let Bneg : Set (Euc m) := ball (0 : Euc m) r ∩ {z : Euc m | z 0 < 0}
  have hBpos_m : MeasurableSet Bpos := (halfBallOpen m r).isOpen.measurableSet
  have hBneg_m : MeasurableSet Bneg :=
    (isOpen_ball.inter (isOpen_lt (EuclideanSpace.proj (0 : Fin (m + 1))).continuous
      continuous_const)).measurableSet
  have hdisj : Disjoint Bpos Bneg := Set.disjoint_left.2 fun x hx1 hx2 ↦
    not_lt.2 (le_of_lt (show 0 < x 0 from hx1.2)) (show x 0 < 0 from hx2.2)
  have hae : (Bpos ∪ Bneg : Set (Euc m)) =ᵐ[volume] ball (0 : Euc m) r := by
    have hdiff : (ball (0 : Euc m) r \ (Bpos ∪ Bneg)) ⊆ {z : Euc m | z 0 = 0} := fun x hx ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hx.2 (Or.inr ⟨hx.1, hlt⟩)
      · exact hx.2 (Or.inl ⟨hx.1, hgt⟩)
    have hsub : Bpos ∪ Bneg ⊆ ball (0 : Euc m) r :=
      union_subset inter_subset_left inter_subset_left
    exact ae_eq_set.2 ⟨measure_mono_null (by simp [sdiff_eq_empty.2 hsub]) measure_empty,
      measure_mono_null hdiff (measure_hyperplane_zero m)⟩
  rw [← setIntegral_congr_set hae, setIntegral_union hdisj hBneg_m
    (hF.mono_set inter_subset_left) (hF.mono_set inter_subset_left)]
  congr 1
  have hpre : reflect0 m ⁻¹' Bneg = Bpos := by
    ext x
    simp only [mem_preimage, Bneg, Bpos, mem_inter_iff, reflect0_mem_ball,
      mem_ofPred_eq, reflect0_apply_zero, neg_lt_zero]
    rfl
  have hmp := measurePreserving_reflect0 m
  simpa [hpre] using (hmp.setIntegral_preimage_emb
    (reflect0 m).toHomeomorph.isOpenEmbedding.measurableEmbedding F Bneg).symm

/-- Odd reflection of a function `w` defined on `B_r⁺` to `B_r`: equals `w` on `B_r⁺`,
`-w ∘ reflect0 m` on `B_r⁻`, and `0` on `{x 0 = 0}`. -/
@[expose] def oddReflectHalf {m : ℕ} (r : ℝ) (f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))).indicator f x -
    (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))).indicator f (reflect0 m x)

/-- Odd-reflected gradient on `B_r`: equals `G` on `B_r⁺` and `-reflect0 m (G ∘ reflect0 m)` on
`B_r⁻`. -/
@[expose] def gradOddReflectHalf {m : ℕ} (r : ℝ)
    (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))).indicator G x -
    reflect0 m
      ((halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))).indicator G (reflect0 m x))

/-- Even reflection of a scalar function on `B_r⁺` to `B_r`: equals `g` on `B_r⁺` and
`g ∘ reflect0 m` on `B_r⁻`. -/
@[expose] def evenReflectHalf {m : ℕ} (r : ℝ) (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))).indicator g x +
    (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))).indicator g (reflect0 m x)

theorem lineDeriv_comp_reflect0 {m : ℕ} {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    lineDeriv ℝ (fun y ↦ φ (reflect0 m y)) x (EuclideanSpace.single i (1 : ℝ)) =
      (if i = 0 then -1 else 1) *
        lineDeriv ℝ φ (reflect0 m x) (EuclideanSpace.single i (1 : ℝ)) := by
  have hd : HasFDerivAt (fun y ↦ φ (reflect0 m y))
      ((fderiv ℝ φ (reflect0 m x)).comp (reflect0 m).toContinuousLinearMap) x :=
    ((hφ.differentiable (by simp) (reflect0 m x)).hasFDerivAt).comp x
      (reflect0 m).toContinuousLinearMap.hasFDerivAt
  rw [hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv, ContinuousLinearMap.comp_apply,
    (hφ.differentiable (by simp) (reflect0 m x)).lineDeriv_eq_fderiv]
  change fderiv ℝ φ (reflect0 m x) (reflect0 m (EuclideanSpace.single i (1 : ℝ))) = _
  rw [reflect0_single]
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

/-- Construct the odd reflection `ũ ∈ H¹(B_r)` of `u ∈ H¹(B_r⁺)` satisfying the homogeneous flat
boundary condition `hu0`. -/
theorem exists_oddReflect_w1p {m : ℕ} {r : ℝ}
    (u : W1p volume (halfBallOpen m r) 2)
    (hu0 : ∀ ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r →
      ∃ v : W1p0 volume (halfBallOpen m r) 2,
        W1p.value (v : W1p volume (halfBallOpen m r) 2) =ᵐ[volume.restrict (halfBallOpen m r)]
          fun x ↦ ψ x * W1p.value u x) :
    ∃ uT : W1p volume (ballOpen m r) 2,
      W1p.value uT =ᵐ[volume.restrict (ballOpen m r)] oddReflectHalf r (W1p.value u) ∧
      W1p.gradient uT =ᵐ[volume.restrict (ballOpen m r)]
        gradOddReflectHalf r (W1p.gradient u) := by
  have hS : MeasurableSet (halfBallOpen m r : Set (Euc m)) :=
    (halfBallOpen m r).isOpen.measurableSet
  have hmp := measurePreserving_reflect0 m
  have hu_mem : MemLp (oddReflectHalf r (W1p.value u)) 2 (volume.restrict (ballOpen m r)) := by
    have h1 : MemLp ((halfBallOpen m r : Set (Euc m)).indicator (W1p.value u)) 2 volume :=
      (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (Lp.memLp (W1p.value u))
    exact (h1.sub (h1.comp_measurePreserving hmp)).restrict _
  have hG_mem : MemLp (gradOddReflectHalf r (W1p.gradient u)) 2
      (volume.restrict (ballOpen m r)) := by
    have h1 : MemLp ((halfBallOpen m r : Set (Euc m)).indicator (W1p.gradient u)) 2 volume :=
      (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (Lp.memLp (W1p.gradient u))
    have h2 : MemLp (fun x ↦ reflect0 m ((halfBallOpen m r : Set (Euc m)).indicator
        (W1p.gradient u) (reflect0 m x))) 2 volume :=
      (reflect0 m).toContinuousLinearMap.comp_memLp' (h1.comp_measurePreserving hmp)
    exact (h1.sub h2).restrict _
  let _ : IsFiniteMeasure (volume.restrict (ballOpen m r : Set (Euc m))) :=
    isFiniteMeasure_restrict.2 (measure_ball_lt_top (μ := volume) (x := (0 : Euc m)) (r := r)).ne
  have hu_loc : LocallyIntegrableOn (oddReflectHalf r (W1p.value u)) (ballOpen m r) volume :=
    IntegrableOn.locallyIntegrableOn (hu_mem.integrable one_le_two)
  have hweak : HasWeakFDerivOn volume (ballOpen m r) (oddReflectHalf r (W1p.value u))
      (fun x ↦ innerSL ℝ (gradOddReflectHalf r (W1p.gradient u) x)) := by
    rw [hasWeakFDerivOn_iff]
    intro v
    have hbasis : ∀ i : Fin (m + 1),
        HasWeakLineDerivOn volume (ballOpen m r) (oddReflectHalf r (W1p.value u))
          (fun x ↦ ⟪gradOddReflectHalf r (W1p.gradient u) x, EuclideanSpace.single i 1⟫_ℝ)
          (EuclideanSpace.single i 1) := fun i ↦ by
      refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu_loc,
        IntegrableOn.locallyIntegrableOn
          ((hG_mem.inner_const (EuclideanSpace.single i 1)).integrable one_le_two),
        fun φ ↦ ?_⟩
      have hintL : IntegrableOn (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x
          (EuclideanSpace.single i 1) * oddReflectHalf r (W1p.value u) x)
          (ball (0 : Euc m) r) volume := by
        have hd_c : Continuous (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x
            (EuclideanSpace.single i 1)) :=
          ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).congr fun x ↦
            ((φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv).symm
        have hd_cpt : HasCompactSupport
            (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single i 1)) := by
          have heq : (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single i 1)) =
              (fun L : Euc m →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) ∘
                fderiv ℝ (φ : Euc m → ℝ) :=
            funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
          rw [heq]
          exact (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left rfl
        obtain ⟨C, hC⟩ := hd_c.bounded_above_of_compact_support hd_cpt
        exact Integrable.bdd_mul (hu_mem.integrable one_le_two)
          hd_c.aestronglyMeasurable (ae_of_all _ hC)
      have hintR : IntegrableOn (fun x ↦ (φ : Euc m → ℝ) x *
          ⟪gradOddReflectHalf r (W1p.gradient u) x, EuclideanSpace.single i 1⟫_ℝ)
          (ball (0 : Euc m) r) volume := by
        obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
        exact Integrable.bdd_mul
          ((hG_mem.inner_const (EuclideanSpace.single i 1)).integrable one_le_two)
          φ.continuous.aestronglyMeasurable (ae_of_all _ hC)
      have hsetL : (∫ x, lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single i 1) •
          oddReflectHalf r (W1p.value u) x) =
          ∫ x in ball (0 : Euc m) r, lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single i 1) *
            oddReflectHalf r (W1p.value u) x := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [lineDeriv_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]]
        rfl
      have hsetR : (∫ x, (φ : Euc m → ℝ) x •
          ⟪gradOddReflectHalf r (W1p.gradient u) x, EuclideanSpace.single i 1⟫_ℝ) =
          ∫ x in ball (0 : Euc m) r, (φ : Euc m → ℝ) x *
            ⟪gradOddReflectHalf r (W1p.gradient u) x, EuclideanSpace.single i 1⟫_ℝ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [φ.zero_on_compl hx]]
        rfl
      rw [hsetL, hsetR, setIntegral_ball_eq_add_reflect0 hintL,
        setIntegral_ball_eq_add_reflect0 hintR]
      -- Simplify `oddReflectHalf` and `gradOddReflectHalf` on `B_r⁺` and `reflect0 m '' B_r⁺`.
      have hon_pos : ∀ x ∈ (halfBallOpen m r : Set (Euc m)),
          oddReflectHalf r (W1p.value u) x = W1p.value u x ∧
          oddReflectHalf r (W1p.value u) (reflect0 m x) = -W1p.value u x ∧
          gradOddReflectHalf r (W1p.gradient u) x = W1p.gradient u x ∧
          gradOddReflectHalf r (W1p.gradient u) (reflect0 m x) =
            -reflect0 m (W1p.gradient u x) := by
        intro x hx
        have hnr : reflect0 m x ∉ (halfBallOpen m r : Set (Euc m)) := fun h ↦ by
          have : 0 < -x 0 := by simpa [reflect0_apply_zero] using h.2
          have hx0 : 0 < x 0 := hx.2; linarith
        simp [oddReflectHalf, gradOddReflectHalf, indicator_of_mem hx, indicator_of_notMem hnr,
          reflect0_reflect0]
      -- Define reflected test function `φR(x) = φ(reflect0 m x) ∈ 𝓓(B_r, ℝ)`.
      let φR : 𝓓(ballOpen m r, ℝ) :=
        ⟨fun x ↦ (φ : Euc m → ℝ) (reflect0 m x),
          φ.contDiff.comp (reflect0 m).toContinuousLinearEquiv.contDiff,
          φ.hasCompactSupport.comp_homeomorph (reflect0 m).toHomeomorph,
          by
            have hts : tsupport (fun x ↦ (φ : Euc m → ℝ) (reflect0 m x)) ⊆
                reflect0 m ⁻¹' tsupport (φ : Euc m → ℝ) :=
              tsupport_comp_subset_preimage (φ : Euc m → ℝ) (reflect0 m).continuous
            intro x hx
            exact reflect0_mem_ball.1 (φ.tsupport_subset (hts hx))⟩
      have h1 := integral_lineDeriv_halfBall_of_hu0 hu0 (EuclideanSpace.single i 1) φ
      have h2 := integral_lineDeriv_halfBall_of_hu0 hu0 (EuclideanSpace.single i 1) φR
      have hL1 : ∫ x in halfBallOpen m r,
          lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single i 1) *
            oddReflectHalf r (W1p.value u) x =
          ∫ x in halfBallOpen m r,
            lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single i 1) * W1p.value u x :=
        setIntegral_congr_fun hS fun x hx ↦ by rw [(hon_pos x hx).1]
      have hR1 : ∫ x in halfBallOpen m r, (φ : Euc m → ℝ) x *
          ⟪gradOddReflectHalf r (W1p.gradient u) x, EuclideanSpace.single i 1⟫_ℝ =
          ∫ x in halfBallOpen m r, (φ : Euc m → ℝ) x *
            ⟪W1p.gradient u x, EuclideanSpace.single i 1⟫_ℝ :=
        setIntegral_congr_fun hS fun x hx ↦ by rw [(hon_pos x hx).2.2.1]
      have hL2 : ∫ x in halfBallOpen m r,
          lineDeriv ℝ (φ : Euc m → ℝ) (reflect0 m x) (EuclideanSpace.single i 1) *
            oddReflectHalf r (W1p.value u) (reflect0 m x) =
          (if i = 0 then 1 else -1) * ∫ x in halfBallOpen m r,
            lineDeriv ℝ (φR : Euc m → ℝ) x (EuclideanSpace.single i 1) * W1p.value u x := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hS fun x hx ↦ ?_
        rw [(hon_pos x hx).2.1]
        have hld := lineDeriv_comp_reflect0 φ.contDiff x i
        change lineDeriv ℝ (φ : Euc m → ℝ) (reflect0 m x) (EuclideanSpace.single i 1) *
            (-W1p.value u x) =
          (if i = 0 then 1 else -1) *
            (lineDeriv ℝ (fun y ↦ (φ : Euc m → ℝ) (reflect0 m y)) x (EuclideanSpace.single i 1) *
              W1p.value u x)
        rw [hld]
        by_cases hi : i = 0 <;> simp [hi]
      have hR2 : ∫ x in halfBallOpen m r, (φ : Euc m → ℝ) (reflect0 m x) *
          ⟪gradOddReflectHalf r (W1p.gradient u) (reflect0 m x), EuclideanSpace.single i 1⟫_ℝ =
          (if i = 0 then 1 else -1) * ∫ x in halfBallOpen m r,
            (φR : Euc m → ℝ) x * ⟪W1p.gradient u x, EuclideanSpace.single i 1⟫_ℝ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hS fun x hx ↦ ?_
        rw [(hon_pos x hx).2.2.2, inner_neg_left, inner_reflect0_left, reflect0_single]
        change (φ : Euc m → ℝ) (reflect0 m x) *
            (-⟪W1p.gradient u x, if i = 0 then -EuclideanSpace.single 0 1
              else EuclideanSpace.single i 1⟫_ℝ) =
          (if i = 0 then 1 else -1) *
            ((φ : Euc m → ℝ) (reflect0 m x) * ⟪W1p.gradient u x, EuclideanSpace.single i 1⟫_ℝ)
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi]
      rw [hL1, hL2, hR1, hR2, h1, h2]
      ring
    -- Combine the basis directions into an arbitrary direction `v`.
    have hv_decomp : v = ∑ i : Fin (m + 1), v i • EuclideanSpace.single i (1 : ℝ) := by
      simpa [EuclideanSpace.inner_single_left] using
        ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr' v).symm
    have hsum := HasWeakLineDerivOn.sum_direction Finset.univ hu_loc
      (u' := fun i x ↦ v i • ⟪gradOddReflectHalf r (W1p.gradient u) x,
        EuclideanSpace.single i 1⟫_ℝ)
      (w := fun i : Fin (m + 1) ↦ v i • EuclideanSpace.single i (1 : ℝ))
      (fun i _ ↦ (hbasis i).smul_direction (v i))
    rw [← hv_decomp] at hsum
    refine hsum.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp only [innerSL_apply_apply, smul_eq_mul]
    conv_rhs => rw [hv_decomp]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right]
  refine ⟨W1p.mk (hu_mem.toLp _) (hG_mem.toLp _)
    ((hweak.congr_ae hu_mem.coeFn_toLp.symm).congr_ae_deriv ?_),
    by rw [W1p.value_mk]; exact hu_mem.coeFn_toLp,
    by rw [W1p.gradient_mk]; exact hG_mem.coeFn_toLp⟩
  filter_upwards [hG_mem.coeFn_toLp] with x hx
  rw [hx]

/-- Given `W ∈ W^{2,2}(B_r⁺)` whose first-order part `u` has odd reflection `ũ ∈ H¹(B_r)`, every
tangential derivative `∂_γ ũ` (`γ ≠ 0`) lies in `H¹(B_r)` with weak gradient agreeing a.e. on
`B_r⁺` with `Wkp.iteratedGradient 1 W · (e_γ)`. -/
theorem exists_tangentialDeriv_oddReflect_w1p {m : ℕ} {r : ℝ}
    (W : Wkp volume (halfBallOpen m r) 2 2)
    {uT : W1p volume (ballOpen m r) 2}
    (huT_grad : W1p.gradient uT =ᵐ[volume.restrict (ballOpen m r)]
      gradOddReflectHalf r (W1p.gradient (Wkp.firstOrder 1 W)))
    {γ : Fin (m + 1)} (hγ : γ ≠ 0) :
    ∃ d : W1p volume (ballOpen m r) 2,
      W1p.value d =ᵐ[volume.restrict (ballOpen m r)]
        (fun x ↦ ⟪W1p.gradient uT x, EuclideanSpace.single γ (1 : ℝ)⟫_ℝ) ∧
      HasWeakLineDerivOn volume (ballOpen m r) (W1p.value uT) (W1p.value d)
        (EuclideanSpace.single γ (1 : ℝ)) ∧
      ∀ᵐ x ∂volume.restrict (halfBallOpen m r),
        ∀ i : Fin (m + 1), ⟪W1p.gradient d x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
          ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i (1 : ℝ)),
            EuclideanSpace.single γ (1 : ℝ)⟫_ℝ := by
  have hS : MeasurableSet (halfBallOpen m r : Set (Euc m)) :=
    (halfBallOpen m r).isOpen.measurableSet
  have hmp := measurePreserving_reflect0 m
  let _ : IsFiniteMeasure (volume.restrict (ballOpen m r : Set (Euc m))) :=
    isFiniteMeasure_restrict.2 (measure_ball_lt_top (μ := volume) (x := (0 : Euc m)) (r := r)).ne
  let u := Wkp.firstOrder 1 W
  let D := Wkp.iteratedGradient 1 W
  -- Extract each partial derivative `g_k := ⟪∇u, e_k⟫ ∈ H¹(B_r⁺)` with weak gradient `D · e_k`.
  have hg_w1p : ∀ k : Fin (m + 1), ∃ gk : W1p volume (halfBallOpen m r) 2,
      W1p.value gk =ᵐ[volume.restrict (halfBallOpen m r)]
        (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.single k 1⟫_ℝ) ∧
      ∀ i : Fin (m + 1), ∀ᵐ x ∂volume.restrict (halfBallOpen m r),
        ⟪W1p.gradient gk x, EuclideanSpace.single i 1⟫_ℝ =
          ⟪D x (EuclideanSpace.single i 1), EuclideanSpace.single k 1⟫_ℝ := fun k ↦ by
    have hwk : HasWeakFDerivOn volume (halfBallOpen m r)
        (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.single k 1⟫_ℝ)
        (fun x ↦ (innerSL ℝ (EuclideanSpace.single k 1)).comp (D x)) := by
      have h1 := (Wkp.hasWeakFDerivOn_iteratedGradient 0 W).clm_comp
        (innerSL ℝ (EuclideanSpace.single k 1))
      refine h1.congr_ae (Eventually.of_forall fun x ↦ ?_)
      rw [Wkp.gradient_firstOrder_one W]
      simp [innerSL_apply_apply, real_inner_comm]
    have hval_mem : MemLp (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.single k 1⟫_ℝ) 2
        (volume.restrict (halfBallOpen m r)) :=
      MemLp.inner_const (Lp.memLp (W1p.gradient u)) _
    have hD_mem : MemLp (fun x ↦ (innerSL ℝ (EuclideanSpace.single k 1)).comp (D x)) 2
        (volume.restrict (halfBallOpen m r)) :=
      ((ContinuousLinearMap.compL ℝ (Euc m) (Euc m) ℝ)
        (innerSL ℝ (EuclideanSpace.single k 1))).comp_memLp' (Lp.memLp D)
    obtain ⟨gk, hgk_v, hgk_g⟩ :=
      W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hval_mem hD_mem hwk
    refine ⟨gk, hgk_v, fun i ↦ ?_⟩
    filter_upwards [hgk_g] with x hx
    rw [hx]
    have hd := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (y := (innerSL ℝ (EuclideanSpace.single k 1)).comp (D x)) (x := EuclideanSpace.single i 1)
    rw [hd]
    simp [innerSL_apply_apply, real_inner_comm]
  obtain ⟨g₀, hg₀_v, hg₀_g⟩ := hg_w1p 0
  obtain ⟨gγ, hgγ_v, hgγ_g⟩ := hg_w1p γ
  -- Step A: `evenReflectHalf r (W1p.value g₀)` has tangential weak derivative
  -- `evenReflectHalf r (⟪∇g₀, e_γ⟫)` in direction `e_γ`!
  have hg₀_even_tang : HasWeakLineDerivOn volume (ballOpen m r)
      (evenReflectHalf r (W1p.value g₀))
      (evenReflectHalf r (fun x ↦ ⟪W1p.gradient g₀ x, EuclideanSpace.single γ 1⟫_ℝ))
      (EuclideanSpace.single γ 1) := by
    have hv_mem : MemLp (evenReflectHalf r (W1p.value g₀)) 2 (volume.restrict (ballOpen m r)) := by
      have h1 : MemLp ((halfBallOpen m r : Set (Euc m)).indicator (W1p.value g₀)) 2 volume :=
        (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (Lp.memLp (W1p.value g₀))
      exact (h1.add (h1.comp_measurePreserving hmp)).restrict _
    have hd_mem : MemLp (evenReflectHalf r
        (fun x ↦ ⟪W1p.gradient g₀ x, EuclideanSpace.single γ 1⟫_ℝ)) 2
        (volume.restrict (ballOpen m r)) := by
      have h1 : MemLp ((halfBallOpen m r : Set (Euc m)).indicator
          (fun x ↦ ⟪W1p.gradient g₀ x, EuclideanSpace.single γ 1⟫_ℝ)) 2 volume :=
        (memLp_indicator_iff_restrict hS.nullMeasurableSet).2
          (MemLp.inner_const (Lp.memLp (W1p.gradient g₀)) _)
      exact (h1.add (h1.comp_measurePreserving hmp)).restrict _
    refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
      IntegrableOn.locallyIntegrableOn (hv_mem.integrable one_le_two),
      IntegrableOn.locallyIntegrableOn (hd_mem.integrable one_le_two), fun φ ↦ ?_⟩
    have hintL : IntegrableOn (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x
        (EuclideanSpace.single γ 1) * evenReflectHalf r (W1p.value g₀) x)
        (ball (0 : Euc m) r) volume := by
      have hd_c : Continuous (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x
          (EuclideanSpace.single γ 1)) :=
        ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).congr fun x ↦
          ((φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv).symm
      have hd_cpt : HasCompactSupport
          (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single γ 1)) := by
        have heq : (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single γ 1)) =
            (fun L : Euc m →L[ℝ] ℝ ↦ L (EuclideanSpace.single γ 1)) ∘
              fderiv ℝ (φ : Euc m → ℝ) :=
          funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
        rw [heq]
        exact (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left rfl
      obtain ⟨C, hC⟩ := hd_c.bounded_above_of_compact_support hd_cpt
      exact Integrable.bdd_mul (hv_mem.integrable one_le_two)
        hd_c.aestronglyMeasurable (ae_of_all _ hC)
    have hintR : IntegrableOn (fun x ↦ (φ : Euc m → ℝ) x * evenReflectHalf r
        (fun y ↦ ⟪W1p.gradient g₀ y, EuclideanSpace.single γ 1⟫_ℝ) x)
        (ball (0 : Euc m) r) volume := by
      obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
      exact Integrable.bdd_mul (hd_mem.integrable one_le_two)
        φ.continuous.aestronglyMeasurable (ae_of_all _ hC)
    have hsetL : (∫ x, lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single γ 1) •
        evenReflectHalf r (W1p.value g₀) x) =
        ∫ x in ball (0 : Euc m) r, lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single γ 1) *
          evenReflectHalf r (W1p.value g₀) x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [lineDeriv_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]]
      rfl
    have hsetR : (∫ x, (φ : Euc m → ℝ) x • evenReflectHalf r
        (fun y ↦ ⟪W1p.gradient g₀ y, EuclideanSpace.single γ 1⟫_ℝ) x) =
        ∫ x in ball (0 : Euc m) r, (φ : Euc m → ℝ) x * evenReflectHalf r
          (fun y ↦ ⟪W1p.gradient g₀ y, EuclideanSpace.single γ 1⟫_ℝ) x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [φ.zero_on_compl hx]]
      rfl
    rw [hsetL, hsetR, setIntegral_ball_eq_add_reflect0 hintL,
      setIntegral_ball_eq_add_reflect0 hintR]
    let φR : 𝓓(ballOpen m r, ℝ) :=
      ⟨fun x ↦ (φ : Euc m → ℝ) (reflect0 m x),
        φ.contDiff.comp (reflect0 m).toContinuousLinearEquiv.contDiff,
        φ.hasCompactSupport.comp_homeomorph (reflect0 m).toHomeomorph,
        fun x hx ↦ reflect0_mem_ball.1 (φ.tsupport_subset
          (tsupport_comp_subset_preimage (φ : Euc m → ℝ) (reflect0 m).continuous hx))⟩
    have h1 := integral_lineDeriv_halfBall_tangential g₀ hγ φ
    have h2 := integral_lineDeriv_halfBall_tangential g₀ hγ φR
    have hon : ∀ x ∈ (halfBallOpen m r : Set (Euc m)),
        (evenReflectHalf r (W1p.value g₀) x = W1p.value g₀ x ∧
         evenReflectHalf r (W1p.value g₀) (reflect0 m x) = W1p.value g₀ x) ∧
        (evenReflectHalf r (fun y ↦ ⟪W1p.gradient g₀ y, EuclideanSpace.single γ 1⟫_ℝ) x =
            ⟪W1p.gradient g₀ x, EuclideanSpace.single γ 1⟫_ℝ ∧
         evenReflectHalf r (fun y ↦ ⟪W1p.gradient g₀ y, EuclideanSpace.single γ 1⟫_ℝ)
           (reflect0 m x) = ⟪W1p.gradient g₀ x, EuclideanSpace.single γ 1⟫_ℝ) := fun x hx ↦ by
      have hnr : reflect0 m x ∉ (halfBallOpen m r : Set (Euc m)) := fun h ↦ by
        have : 0 < -x 0 := by simpa [reflect0_apply_zero] using h.2
        have hx0 : 0 < x 0 := hx.2; linarith
      simp [evenReflectHalf, indicator_of_mem hx, indicator_of_notMem hnr, reflect0_reflect0]
    have hL1 : ∫ x in halfBallOpen m r, lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single γ 1) *
        evenReflectHalf r (W1p.value g₀) x =
        ∫ x in halfBallOpen m r, lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single γ 1) *
          W1p.value g₀ x :=
      setIntegral_congr_fun hS fun x hx ↦ by rw [(hon x hx).1.1]
    have hL2 : ∫ x in halfBallOpen m r,
        lineDeriv ℝ (φ : Euc m → ℝ) (reflect0 m x) (EuclideanSpace.single γ 1) *
          evenReflectHalf r (W1p.value g₀) (reflect0 m x) =
        ∫ x in halfBallOpen m r, lineDeriv ℝ (φR : Euc m → ℝ) x (EuclideanSpace.single γ 1) *
          W1p.value g₀ x :=
      setIntegral_congr_fun hS fun x hx ↦ by
        rw [(hon x hx).1.2]
        have hld := lineDeriv_comp_reflect0 φ.contDiff x γ
        simp only [hγ, ite_false, one_mul] at hld
        change lineDeriv ℝ (φ : Euc m → ℝ) (reflect0 m x) (EuclideanSpace.single γ 1) * _ =
          lineDeriv ℝ (fun y ↦ (φ : Euc m → ℝ) (reflect0 m y)) x (EuclideanSpace.single γ 1) * _
        rw [hld]
    have hR1 : ∫ x in halfBallOpen m r, (φ : Euc m → ℝ) x * evenReflectHalf r
        (fun y ↦ ⟪W1p.gradient g₀ y, EuclideanSpace.single γ 1⟫_ℝ) x =
        ∫ x in halfBallOpen m r, (φ : Euc m → ℝ) x *
          ⟪W1p.gradient g₀ x, EuclideanSpace.single γ 1⟫_ℝ :=
      setIntegral_congr_fun hS fun x hx ↦ by rw [(hon x hx).2.1]
    have hR2 : ∫ x in halfBallOpen m r, (φ : Euc m → ℝ) (reflect0 m x) * evenReflectHalf r
        (fun y ↦ ⟪W1p.gradient g₀ y, EuclideanSpace.single γ 1⟫_ℝ) (reflect0 m x) =
        ∫ x in halfBallOpen m r, (φR : Euc m → ℝ) x *
          ⟪W1p.gradient g₀ x, EuclideanSpace.single γ 1⟫_ℝ :=
      setIntegral_congr_fun hS fun x hx ↦ by rw [(hon x hx).2.2]; rfl
    rw [hL1, hL2, hR1, hR2, h1, h2]
    ring
  -- Step B: By commutativity of weak derivatives, `∂_0 (oddReflectHalf gγ)` is
  -- `evenReflectHalf (⟪∇g₀, e_γ⟫)`!
  have hodd_normal : HasWeakLineDerivOn volume (ballOpen m r)
      (oddReflectHalf r (W1p.value gγ))
      (evenReflectHalf r (fun x ↦ ⟪W1p.gradient g₀ x, EuclideanSpace.single γ 1⟫_ℝ))
      (EuclideanSpace.single 0 1) := by
    have hdu0 : HasWeakLineDerivOn volume (ballOpen m r) (W1p.value uT)
        (evenReflectHalf r (W1p.value g₀)) (EuclideanSpace.single 0 1) := by
      refine ((W1p.hasWeakFDerivOn uT).hasWeakLineDerivOn
        (EuclideanSpace.single 0 1)).congr_ae_deriv ?_
      have hg₀_ext : ∀ᵐ x ∂volume.restrict (ballOpen m r),
          evenReflectHalf r (W1p.value g₀) x =
            evenReflectHalf r (fun y ↦ ⟪W1p.gradient u y, EuclideanSpace.single 0 1⟫_ℝ) x := by
        have h1 : (halfBallOpen m r : Set (Euc m)).indicator (W1p.value g₀) =ᵐ[volume]
            (halfBallOpen m r : Set (Euc m)).indicator
              (fun y ↦ ⟪W1p.gradient u y, EuclideanSpace.single 0 1⟫_ℝ) := by
          rw [EventuallyEq, ae_iff]
          have hsub : {x | (halfBallOpen m r : Set (Euc m)).indicator (W1p.value g₀) x ≠
              (halfBallOpen m r : Set (Euc m)).indicator
                (fun y ↦ ⟪W1p.gradient u y, EuclideanSpace.single 0 1⟫_ℝ) x} ⊆
              (halfBallOpen m r : Set (Euc m)) ∩
                {x | W1p.value g₀ x ≠ ⟪W1p.gradient u x, EuclideanSpace.single 0 1⟫_ℝ} := by
            intro x hx
            by_cases hm : x ∈ (halfBallOpen m r : Set (Euc m))
            · exact ⟨hm, by simpa [indicator_of_mem hm] using hx⟩
            · exact absurd (by simp [indicator_of_notMem hm]) hx
          refine measure_mono_null hsub ?_
          rw [inter_comm, ← Measure.restrict_apply' hS]
          exact ae_iff.1 hg₀_v
        have h2 := hmp.quasiMeasurePreserving.ae h1
        filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2] with x hx1 hx2
        simp only [evenReflectHalf, hx1, hx2]
      filter_upwards [huT_grad, hg₀_ext] with x hx hxe
      rw [innerSL_apply_apply, hx, hxe]
      simp only [gradOddReflectHalf, evenReflectHalf, inner_sub_left, inner_reflect0_left,
        reflect0_single, ite_true, inner_neg_right, sub_neg_eq_add]
      congr 1
      · by_cases hm : x ∈ (halfBallOpen m r : Set (Euc m)) <;>
          simp [u, indicator_of_mem, indicator_of_notMem, hm]
      · by_cases hm : reflect0 m x ∈ (halfBallOpen m r : Set (Euc m)) <;>
          simp [u, indicator_of_mem, indicator_of_notMem, hm]
    have hduγ : HasWeakLineDerivOn volume (ballOpen m r) (W1p.value uT)
        (oddReflectHalf r (W1p.value gγ)) (EuclideanSpace.single γ 1) := by
      refine ((W1p.hasWeakFDerivOn uT).hasWeakLineDerivOn
        (EuclideanSpace.single γ 1)).congr_ae_deriv ?_
      have hgγ_ext : ∀ᵐ x ∂volume.restrict (ballOpen m r),
          oddReflectHalf r (W1p.value gγ) x =
            oddReflectHalf r (fun y ↦ ⟪W1p.gradient u y, EuclideanSpace.single γ 1⟫_ℝ) x := by
        have h1 : (halfBallOpen m r : Set (Euc m)).indicator (W1p.value gγ) =ᵐ[volume]
            (halfBallOpen m r : Set (Euc m)).indicator
              (fun y ↦ ⟪W1p.gradient u y, EuclideanSpace.single γ 1⟫_ℝ) := by
          rw [EventuallyEq, ae_iff]
          have hsub : {x | (halfBallOpen m r : Set (Euc m)).indicator (W1p.value gγ) x ≠
              (halfBallOpen m r : Set (Euc m)).indicator
                (fun y ↦ ⟪W1p.gradient u y, EuclideanSpace.single γ 1⟫_ℝ) x} ⊆
              (halfBallOpen m r : Set (Euc m)) ∩
                {x | W1p.value gγ x ≠ ⟪W1p.gradient u x, EuclideanSpace.single γ 1⟫_ℝ} := by
            intro x hx
            by_cases hm : x ∈ (halfBallOpen m r : Set (Euc m))
            · exact ⟨hm, by simpa [indicator_of_mem hm] using hx⟩
            · exact absurd (by simp [indicator_of_notMem hm]) hx
          refine measure_mono_null hsub ?_
          rw [inter_comm, ← Measure.restrict_apply' hS]
          exact ae_iff.1 hgγ_v
        have h2 := hmp.quasiMeasurePreserving.ae h1
        filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2] with x hx1 hx2
        simp only [oddReflectHalf, hx1, hx2]
      filter_upwards [huT_grad, hgγ_ext] with x hx hxe
      rw [innerSL_apply_apply, hx, hxe]
      simp only [gradOddReflectHalf, oddReflectHalf, inner_sub_left, inner_reflect0_left,
        reflect0_single, hγ, ite_false]
      congr 1
      · by_cases hm : x ∈ (halfBallOpen m r : Set (Euc m)) <;>
          simp [u, indicator_of_mem, indicator_of_notMem, hm]
      · by_cases hm : reflect0 m x ∈ (halfBallOpen m r : Set (Euc m)) <;>
          simp [u, indicator_of_mem, indicator_of_notMem, hm]
    exact hdu0.comm hg₀_even_tang hduγ
  -- Step C: Tangential weak derivatives `∂_δ (oddReflectHalf gγ)` (`δ ≠ 0`).
  have hodd_tang : ∀ δ : Fin (m + 1), δ ≠ 0 →
      HasWeakLineDerivOn volume (ballOpen m r)
        (oddReflectHalf r (W1p.value gγ))
        (oddReflectHalf r (fun x ↦ ⟪W1p.gradient gγ x, EuclideanSpace.single δ 1⟫_ℝ))
        (EuclideanSpace.single δ 1) := fun δ hδ ↦ by
    have hv_mem : MemLp (oddReflectHalf r (W1p.value gγ)) 2 (volume.restrict (ballOpen m r)) := by
      have h1 : MemLp ((halfBallOpen m r : Set (Euc m)).indicator (W1p.value gγ)) 2 volume :=
        (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (Lp.memLp (W1p.value gγ))
      exact (h1.sub (h1.comp_measurePreserving hmp)).restrict _
    have hd_mem : MemLp (oddReflectHalf r
        (fun x ↦ ⟪W1p.gradient gγ x, EuclideanSpace.single δ 1⟫_ℝ)) 2
        (volume.restrict (ballOpen m r)) := by
      have h1 : MemLp ((halfBallOpen m r : Set (Euc m)).indicator
          (fun x ↦ ⟪W1p.gradient gγ x, EuclideanSpace.single δ 1⟫_ℝ)) 2 volume :=
        (memLp_indicator_iff_restrict hS.nullMeasurableSet).2
          (MemLp.inner_const (Lp.memLp (W1p.gradient gγ)) _)
      exact (h1.sub (h1.comp_measurePreserving hmp)).restrict _
    refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
      IntegrableOn.locallyIntegrableOn (hv_mem.integrable one_le_two),
      IntegrableOn.locallyIntegrableOn (hd_mem.integrable one_le_two), fun φ ↦ ?_⟩
    have hintL : IntegrableOn (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x
        (EuclideanSpace.single δ 1) * oddReflectHalf r (W1p.value gγ) x)
        (ball (0 : Euc m) r) volume := by
      have hd_c : Continuous (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x
          (EuclideanSpace.single δ 1)) :=
        ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).congr fun x ↦
          ((φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv).symm
      have hd_cpt : HasCompactSupport
          (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single δ 1)) := by
        have heq : (fun x ↦ lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single δ 1)) =
            (fun L : Euc m →L[ℝ] ℝ ↦ L (EuclideanSpace.single δ 1)) ∘
              fderiv ℝ (φ : Euc m → ℝ) :=
          funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
        rw [heq]
        exact (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left rfl
      obtain ⟨C, hC⟩ := hd_c.bounded_above_of_compact_support hd_cpt
      exact Integrable.bdd_mul (hv_mem.integrable one_le_two)
        hd_c.aestronglyMeasurable (ae_of_all _ hC)
    have hintR : IntegrableOn (fun x ↦ (φ : Euc m → ℝ) x * oddReflectHalf r
        (fun y ↦ ⟪W1p.gradient gγ y, EuclideanSpace.single δ 1⟫_ℝ) x)
        (ball (0 : Euc m) r) volume := by
      obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
      exact Integrable.bdd_mul (hd_mem.integrable one_le_two)
        φ.continuous.aestronglyMeasurable (ae_of_all _ hC)
    have hsetL : (∫ x, lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single δ 1) •
        oddReflectHalf r (W1p.value gγ) x) =
        ∫ x in ball (0 : Euc m) r, lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single δ 1) *
          oddReflectHalf r (W1p.value gγ) x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [lineDeriv_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]]
      rfl
    have hsetR : (∫ x, (φ : Euc m → ℝ) x • oddReflectHalf r
        (fun y ↦ ⟪W1p.gradient gγ y, EuclideanSpace.single δ 1⟫_ℝ) x) =
        ∫ x in ball (0 : Euc m) r, (φ : Euc m → ℝ) x * oddReflectHalf r
          (fun y ↦ ⟪W1p.gradient gγ y, EuclideanSpace.single δ 1⟫_ℝ) x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [φ.zero_on_compl hx]]
      rfl
    rw [hsetL, hsetR, setIntegral_ball_eq_add_reflect0 hintL,
      setIntegral_ball_eq_add_reflect0 hintR]
    let φR : 𝓓(ballOpen m r, ℝ) :=
      ⟨fun x ↦ (φ : Euc m → ℝ) (reflect0 m x),
        φ.contDiff.comp (reflect0 m).toContinuousLinearEquiv.contDiff,
        φ.hasCompactSupport.comp_homeomorph (reflect0 m).toHomeomorph,
        fun x hx ↦ reflect0_mem_ball.1 (φ.tsupport_subset
          (tsupport_comp_subset_preimage (φ : Euc m → ℝ) (reflect0 m).continuous hx))⟩
    have h1 := integral_lineDeriv_halfBall_tangential gγ hδ φ
    have h2 := integral_lineDeriv_halfBall_tangential gγ hδ φR
    have hon : ∀ x ∈ (halfBallOpen m r : Set (Euc m)),
        (oddReflectHalf r (W1p.value gγ) x = W1p.value gγ x ∧
         oddReflectHalf r (W1p.value gγ) (reflect0 m x) = -W1p.value gγ x) ∧
        (oddReflectHalf r (fun y ↦ ⟪W1p.gradient gγ y, EuclideanSpace.single δ 1⟫_ℝ) x =
            ⟪W1p.gradient gγ x, EuclideanSpace.single δ 1⟫_ℝ ∧
         oddReflectHalf r (fun y ↦ ⟪W1p.gradient gγ y, EuclideanSpace.single δ 1⟫_ℝ)
           (reflect0 m x) = -⟪W1p.gradient gγ x, EuclideanSpace.single δ 1⟫_ℝ) := fun x hx ↦ by
      have hnr : reflect0 m x ∉ (halfBallOpen m r : Set (Euc m)) := fun h ↦ by
        have : 0 < -x 0 := by simpa [reflect0_apply_zero] using h.2
        have hx0 : 0 < x 0 := hx.2; linarith
      simp [oddReflectHalf, indicator_of_mem hx, indicator_of_notMem hnr, reflect0_reflect0]
    have hL1 : ∫ x in halfBallOpen m r, lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single δ 1) *
        oddReflectHalf r (W1p.value gγ) x =
        ∫ x in halfBallOpen m r, lineDeriv ℝ (φ : Euc m → ℝ) x (EuclideanSpace.single δ 1) *
          W1p.value gγ x :=
      setIntegral_congr_fun hS fun x hx ↦ by rw [(hon x hx).1.1]
    have hL2 : ∫ x in halfBallOpen m r,
        lineDeriv ℝ (φ : Euc m → ℝ) (reflect0 m x) (EuclideanSpace.single δ 1) *
          oddReflectHalf r (W1p.value gγ) (reflect0 m x) =
        -∫ x in halfBallOpen m r, lineDeriv ℝ (φR : Euc m → ℝ) x (EuclideanSpace.single δ 1) *
          W1p.value gγ x := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hS fun x hx ↦ ?_
      rw [(hon x hx).1.2]
      have hld := lineDeriv_comp_reflect0 φ.contDiff x δ
      simp only [hδ, ite_false, one_mul] at hld
      change lineDeriv ℝ (φ : Euc m → ℝ) (reflect0 m x) (EuclideanSpace.single δ 1) * _ =
        -(lineDeriv ℝ (fun y ↦ (φ : Euc m → ℝ) (reflect0 m y)) x (EuclideanSpace.single δ 1) * _)
      rw [hld]; ring
    have hR1 : ∫ x in halfBallOpen m r, (φ : Euc m → ℝ) x * oddReflectHalf r
        (fun y ↦ ⟪W1p.gradient gγ y, EuclideanSpace.single δ 1⟫_ℝ) x =
        ∫ x in halfBallOpen m r, (φ : Euc m → ℝ) x *
          ⟪W1p.gradient gγ x, EuclideanSpace.single δ 1⟫_ℝ :=
      setIntegral_congr_fun hS fun x hx ↦ by rw [(hon x hx).2.1]
    have hR2 : ∫ x in halfBallOpen m r, (φ : Euc m → ℝ) (reflect0 m x) * oddReflectHalf r
        (fun y ↦ ⟪W1p.gradient gγ y, EuclideanSpace.single δ 1⟫_ℝ) (reflect0 m x) =
        -∫ x in halfBallOpen m r, (φR : Euc m → ℝ) x *
          ⟪W1p.gradient gγ x, EuclideanSpace.single δ 1⟫_ℝ := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hS fun x hx ↦ ?_
      rw [(hon x hx).2.2]
      change (φ : Euc m → ℝ) (reflect0 m x) * (-_) = -((φ : Euc m → ℝ) (reflect0 m x) * _)
      ring
    rw [hL1, hL2, hR1, hR2, h1, h2]
    ring
  -- Step D: Assemble all components into `d ∈ W1p volume (ballOpen m r) 2`.
  let dgrad : Euc m → Euc m := fun x ↦ WithLp.toLp 2 fun i : Fin (m + 1) ↦
    if i = 0 then evenReflectHalf r (fun y ↦ ⟪W1p.gradient g₀ y, EuclideanSpace.single γ 1⟫_ℝ) x
    else oddReflectHalf r (fun y ↦ ⟪W1p.gradient gγ y, EuclideanSpace.single i 1⟫_ℝ) x
  have hd_mem : MemLp (oddReflectHalf r (W1p.value gγ)) 2 (volume.restrict (ballOpen m r)) := by
    have h1 : MemLp ((halfBallOpen m r : Set (Euc m)).indicator (W1p.value gγ)) 2 volume :=
      (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (Lp.memLp (W1p.value gγ))
    exact (h1.sub (h1.comp_measurePreserving hmp)).restrict _
  have hdgrad_mem : MemLp dgrad 2 (volume.restrict (ballOpen m r)) := by
    have hcoord : ∀ i : Fin (m + 1), MemLp (fun x ↦ dgrad x i) 2
        (volume.restrict (ballOpen m r)) := fun i ↦ by
      by_cases hi : i = 0
      · subst hi
        have h1 : MemLp ((halfBallOpen m r : Set (Euc m)).indicator
            (fun y ↦ ⟪W1p.gradient g₀ y, EuclideanSpace.single γ 1⟫_ℝ)) 2 volume :=
          (memLp_indicator_iff_restrict hS.nullMeasurableSet).2
            (MemLp.inner_const (Lp.memLp (W1p.gradient g₀)) _)
        convert (h1.add (h1.comp_measurePreserving hmp)).restrict _ using 1
        ext x; simp [dgrad, evenReflectHalf]
      · have h1 : MemLp ((halfBallOpen m r : Set (Euc m)).indicator
            (fun y ↦ ⟪W1p.gradient gγ y, EuclideanSpace.single i 1⟫_ℝ)) 2 volume :=
          (memLp_indicator_iff_restrict hS.nullMeasurableSet).2
            (MemLp.inner_const (Lp.memLp (W1p.gradient gγ)) _)
        convert (h1.sub (h1.comp_measurePreserving hmp)).restrict _ using 1
        ext x; simp [dgrad, hi, oddReflectHalf]
    have hdecomp : dgrad = fun x ↦ ∑ i : Fin (m + 1),
        (dgrad x i) • EuclideanSpace.single i (1 : ℝ) :=
      funext fun x ↦ by
        simpa [EuclideanSpace.inner_single_left] using
          ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr' (dgrad x)).symm
    rw [hdecomp]
    exact memLp_finsetSum Finset.univ fun i _ ↦ (hcoord i).of_le_mul
      (c := ‖EuclideanSpace.single i (1 : ℝ)‖)
      ((hcoord i).aestronglyMeasurable.smul aestronglyMeasurable_const)
      (ae_of_all _ fun x ↦ by rw [norm_smul, mul_comm])
  have hd_weak : HasWeakFDerivOn volume (ballOpen m r) (oddReflectHalf r (W1p.value gγ))
      (fun x ↦ innerSL ℝ (dgrad x)) := by
    rw [hasWeakFDerivOn_iff]
    intro v
    have hbasis : ∀ i : Fin (m + 1), HasWeakLineDerivOn volume (ballOpen m r)
        (oddReflectHalf r (W1p.value gγ)) (fun x ↦ ⟪dgrad x, EuclideanSpace.single i 1⟫_ℝ)
        (EuclideanSpace.single i 1) := fun i ↦ by
      by_cases hi : i = 0
      · subst hi
        refine hodd_normal.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
        simp [dgrad, EuclideanSpace.inner_single_right]
      · refine (hodd_tang i hi).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
        simp [dgrad, hi, EuclideanSpace.inner_single_right]
    have hv_decomp : v = ∑ i : Fin (m + 1), v i • EuclideanSpace.single i (1 : ℝ) := by
      simpa [EuclideanSpace.inner_single_left] using
        ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr' v).symm
    have hsum := HasWeakLineDerivOn.sum_direction Finset.univ
      (IntegrableOn.locallyIntegrableOn (hd_mem.integrable one_le_two))
      (u' := fun i x ↦ v i • ⟪dgrad x, EuclideanSpace.single i 1⟫_ℝ)
      (w := fun i : Fin (m + 1) ↦ v i • EuclideanSpace.single i (1 : ℝ))
      (fun i _ ↦ (hbasis i).smul_direction (v i))
    rw [← hv_decomp] at hsum
    refine hsum.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp only [innerSL_apply_apply, smul_eq_mul]
    conv_rhs => rw [hv_decomp]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right]
  let d : W1p volume (ballOpen m r) 2 :=
    W1p.mk (hd_mem.toLp _) (hdgrad_mem.toLp _)
      ((hd_weak.congr_ae hd_mem.coeFn_toLp.symm).congr_ae_deriv (by
        filter_upwards [hdgrad_mem.coeFn_toLp] with x hx; rw [hx]))
  have hd_val : W1p.value d =ᵐ[volume.restrict (ballOpen m r)]
      (fun x ↦ ⟪W1p.gradient uT x, EuclideanSpace.single γ 1⟫_ℝ) := by
    have hgγ_ext : ∀ᵐ x ∂volume.restrict (ballOpen m r),
        oddReflectHalf r (W1p.value gγ) x =
          oddReflectHalf r (fun y ↦ ⟪W1p.gradient u y, EuclideanSpace.single γ 1⟫_ℝ) x := by
      have h1 : (halfBallOpen m r : Set (Euc m)).indicator (W1p.value gγ) =ᵐ[volume]
          (halfBallOpen m r : Set (Euc m)).indicator
            (fun y ↦ ⟪W1p.gradient u y, EuclideanSpace.single γ 1⟫_ℝ) := by
        rw [EventuallyEq, ae_iff]
        have hsub : {x | (halfBallOpen m r : Set (Euc m)).indicator (W1p.value gγ) x ≠
            (halfBallOpen m r : Set (Euc m)).indicator
              (fun y ↦ ⟪W1p.gradient u y, EuclideanSpace.single γ 1⟫_ℝ) x} ⊆
            (halfBallOpen m r : Set (Euc m)) ∩
              {x | W1p.value gγ x ≠ ⟪W1p.gradient u x, EuclideanSpace.single γ 1⟫_ℝ} := by
          intro x hx
          by_cases hm : x ∈ (halfBallOpen m r : Set (Euc m))
          · exact ⟨hm, by simpa [indicator_of_mem hm] using hx⟩
          · exact absurd (by simp [indicator_of_notMem hm]) hx
        refine measure_mono_null hsub ?_
        rw [inter_comm, ← Measure.restrict_apply' hS]
        exact ae_iff.1 hgγ_v
      have h2 := hmp.quasiMeasurePreserving.ae h1
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2] with x hx1 hx2
      simp only [oddReflectHalf, hx1, hx2]
    have hd_v : W1p.value d =ᵐ[volume.restrict (ballOpen m r)] oddReflectHalf r (W1p.value gγ) := by
      rw [W1p.value_mk]; exact hd_mem.coeFn_toLp
    filter_upwards [hd_v, huT_grad, hgγ_ext] with x h1 h2 h3
    rw [h1, h2, h3]
    simp only [gradOddReflectHalf, oddReflectHalf, inner_sub_left, inner_reflect0_left,
      reflect0_single, hγ, ite_false]
    congr 1
    · by_cases hm : x ∈ (halfBallOpen m r : Set (Euc m)) <;>
        simp [u, indicator_of_mem, indicator_of_notMem, hm]
    · by_cases hm : reflect0 m x ∈ (halfBallOpen m r : Set (Euc m)) <;>
        simp [u, indicator_of_mem, indicator_of_notMem, hm]
  -- Identify `W1p.gradient d` on `B_r⁺` with `D` using symmetry of weak Hessian!
  have hsymm_D : ∀ᵐ x ∂volume.restrict (halfBallOpen m r),
      ⟪D x (EuclideanSpace.single γ 1), EuclideanSpace.single 0 1⟫_ℝ =
        ⟪D x (EuclideanSpace.single 0 1), EuclideanSpace.single γ 1⟫_ℝ := by
    have h1 := ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn
      (EuclideanSpace.single 0 1)).congr_ae_deriv
      (Eventually.of_forall fun x ↦ innerSL_apply_apply ℝ _ _)
    have h2 := ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn
      (EuclideanSpace.single γ 1)).congr_ae_deriv
      (Eventually.of_forall fun x ↦ innerSL_apply_apply ℝ _ _)
    have h12 : HasWeakLineDerivOn volume (halfBallOpen m r)
        (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.single 0 1⟫_ℝ)
        (fun x ↦ ⟪D x (EuclideanSpace.single γ 1), EuclideanSpace.single 0 1⟫_ℝ)
        (EuclideanSpace.single γ 1) := by
      refine (((Wkp.hasWeakFDerivOn_iteratedGradient 0 W).clm_comp
        (innerSL ℝ (EuclideanSpace.single 0 1))).hasWeakLineDerivOn
        (EuclideanSpace.single γ 1)).congr_ae (Eventually.of_forall fun x ↦ ?_)
        |>.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      · rw [Wkp.gradient_firstOrder_one W]; simp [innerSL_apply_apply, real_inner_comm]
      · simp [innerSL_apply_apply, real_inner_comm]; rfl
    have h21 : HasWeakLineDerivOn volume (halfBallOpen m r)
        (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.single γ 1⟫_ℝ)
        (fun x ↦ ⟪D x (EuclideanSpace.single 0 1), EuclideanSpace.single γ 1⟫_ℝ)
        (EuclideanSpace.single 0 1) := by
      refine (((Wkp.hasWeakFDerivOn_iteratedGradient 0 W).clm_comp
        (innerSL ℝ (EuclideanSpace.single γ 1))).hasWeakLineDerivOn
        (EuclideanSpace.single 0 1)).congr_ae (Eventually.of_forall fun x ↦ ?_)
        |>.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      · rw [Wkp.gradient_firstOrder_one W]; simp [innerSL_apply_apply, real_inner_comm]
      · simp [innerSL_apply_apply, real_inner_comm]; rfl
    exact (h1.comm h12 h2).ae_eq h21
  refine ⟨d, hd_val, ((W1p.hasWeakFDerivOn uT).hasWeakLineDerivOn
    (EuclideanSpace.single γ 1)).congr_ae_deriv (by
      filter_upwards [hd_val] with x hx; rw [innerSL_apply_apply, hx]), ?_⟩
  have hd_g : W1p.gradient d =ᵐ[volume.restrict (halfBallOpen m r)] dgrad :=
    ae_restrict_of_ae_restrict_of_subset (inter_subset_left : (halfBallOpen m r : Set (Euc m)) ⊆
      ballOpen m r) (by rw [W1p.gradient_mk]; exact hdgrad_mem.coeFn_toLp)
  have hgi : ∀ᵐ x ∂volume.restrict (halfBallOpen m r), ∀ i : Fin (m + 1),
      ⟪W1p.gradient gγ x, EuclideanSpace.single i 1⟫_ℝ =
        ⟪D x (EuclideanSpace.single i 1), EuclideanSpace.single γ 1⟫_ℝ :=
    ae_all_iff.2 hgγ_g
  filter_upwards [hd_g, hg₀_g γ, hgi, hsymm_D, ae_restrict_mem hS] with x hxg h0 hgi_x hsymm hxS
  have hnr : reflect0 m x ∉ (halfBallOpen m r : Set (Euc m)) := fun h ↦ by
    have : 0 < -x 0 := by simpa [reflect0_apply_zero] using h.2
    have hx0 : 0 < x 0 := hxS.2; linarith
  intro i; rw [hxg, EuclideanSpace.inner_single_right]
  by_cases hi : i = 0
  · subst hi
    simp only [dgrad, ite_true, evenReflectHalf, indicator_of_mem hxS, indicator_of_notMem hnr,
      add_zero, RCLike.conj_to_real, one_mul]
    rw [h0, hsymm]
  · simp only [dgrad, hi, ite_false, oddReflectHalf, indicator_of_mem hxS, indicator_of_notMem hnr,
      sub_zero, RCLike.conj_to_real, one_mul]
    exact hgi_x i

end SobolevReflection

end TauCeti.PDE
