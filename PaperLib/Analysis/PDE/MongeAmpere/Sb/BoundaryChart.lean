/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.FlatReflection
public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Local boundary flattening and normal tubular charts for `C^k` uniformly convex domains

On a bounded uniformly convex `C^k` domain `Ω ⊆ ℝ^{m+1}`, this module constructs two local
boundary-flattening coordinate charts around any boundary point `x₀ ∈ frontier Ω`:

* `TauCeti.PDE.GraphBoundaryChart` and `TauCeti.PDE.exists_graphBoundaryChart`: a `C^k`
  diffeomorphism `Φ : ball 0 R → V` (with inverse `Ψ : V → ball 0 R`, `Φ 0 = x₀`) obtained by
  replacing the inward normal coordinate with the rescaled defining function, flattening `V ∩ Ω`
  to `halfBallOpen m R`.
* `TauCeti.PDE.NormalBoundaryChart` and `TauCeti.PDE.exists_normalBoundaryChart`: for `k = 5`, a
  `C^4` normal tubular chart `Φ(x) = z(x') + x₀ ν(z(x'))` whose pulled-back Laplacian principal
  symbol `a' = pullbackPrincipal Φ (fun _ ↦ 1)` is `C^3`, symmetric, uniformly elliptic, and
  block-diagonal (`a'_{0j} = a'_{j0} = 0` for `j ≠ 0`) by Gauss's Lemma.
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass isUniformlyConvexDomainOfClass_iff)
open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace TauCeti.PDE

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Local boundary chart structures and basic API -/

section Structures

/-- A local `C^k` boundary-flattening chart around `x₀ ∈ frontier Ω` mapping `ball 0 R`
diffeomorphically onto an open neighborhood `V` of `x₀`, sending `halfBallOpen m R` onto `V ∩ Ω`
with uniform derivative and Jacobian bounds on both directions. -/
structure GraphBoundaryChart (m : ℕ) (k : WithTop ℕ∞)
    (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) (x₀ : EuclideanSpace ℝ (Fin (m + 1))) where
  /-- Radius of the flat coordinate ball `ball 0 R`. -/
  R : ℝ
  /-- The chart radius is positive. -/
  R_pos : 0 < R
  /-- Open neighborhood of `x₀` in ambient coordinates. -/
  V : Set (EuclideanSpace ℝ (Fin (m + 1)))
  /-- `V` is open. -/
  isOpen_V : IsOpen V
  /-- The boundary basepoint lies in `V`. -/
  center_mem_V : x₀ ∈ V
  /-- Chart map from flat coordinates `ball 0 R` to ambient coordinates `V`. -/
  Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))
  /-- Inverse chart map from ambient coordinates `V` to flat coordinates `ball 0 R`. -/
  Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))
  /-- The origin maps to the boundary basepoint `x₀`. -/
  Φ_zero : Φ 0 = x₀
  /-- The boundary basepoint maps to the origin. -/
  Ψ_center : Ψ x₀ = 0
  /-- `Φ` maps `ball 0 R` into `V`. -/
  mapsTo_Φ : MapsTo Φ (ball 0 R) V
  /-- `Ψ` maps `V` into `ball 0 R`. -/
  mapsTo_Ψ : MapsTo Ψ V (ball 0 R)
  /-- `Ψ ∘ Φ = id` on `ball 0 R`. -/
  leftInvOn : LeftInvOn Ψ Φ (ball 0 R)
  /-- `Φ ∘ Ψ = id` on `V`. -/
  rightInvOn : RightInvOn Ψ Φ V
  /-- `Φ` is of class `C^k` on `ball 0 R`. -/
  contDiffOn_Φ : ContDiffOn ℝ k Φ (ball 0 R)
  /-- `Ψ` is of class `C^k` on `V`. -/
  contDiffOn_Ψ : ContDiffOn ℝ k Ψ V
  /-- Uniform derivative upper bound for `Φ` on `ball 0 R`. -/
  L : ℝ
  /-- Uniform Jacobian determinant lower bound for `Φ` on `ball 0 R`. -/
  c₀ : ℝ
  /-- Positivity of `c₀`. -/
  c₀_pos : 0 < c₀
  /-- `‖DΦ‖ ≤ L` on `ball 0 R`. -/
  norm_fderiv_Φ_le : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ‖fderiv ℝ Φ x‖ ≤ L
  /-- `c₀ ≤ |det DΦ|` on `ball 0 R`. -/
  abs_det_fderiv_Φ_ge :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, c₀ ≤ |(fderiv ℝ Φ x).det|
  /-- Uniform derivative upper bound for `Ψ` on `V`. -/
  L' : ℝ
  /-- Uniform Jacobian determinant lower bound for `Ψ` on `V`. -/
  c₁ : ℝ
  /-- Positivity of `c₁`. -/
  c₁_pos : 0 < c₁
  /-- `‖DΨ‖ ≤ L'` on `V`. -/
  norm_fderiv_Ψ_le : ∀ y ∈ V, ‖fderiv ℝ Ψ y‖ ≤ L'
  /-- `c₁ ≤ |det DΨ|` on `V`. -/
  abs_det_fderiv_Ψ_ge : ∀ y ∈ V, c₁ ≤ |(fderiv ℝ Ψ y).det|
  /-- Flat-boundary sign characterization: `Φ x ∈ Ω ↔ 0 < x 0` on `ball 0 R`. -/
  mem_Ω_iff : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, Φ x ∈ Ω ↔ 0 < x 0
  /-- Orthogonal rotation mapping the inward unit normal at `x₀` to `e₀`. -/
  rot : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))
  /-- Derivative of `Φ` at `0` is `rot.symm`. -/
  hasFDerivAt_Φ_zero : HasFDerivAt Φ rot.symm.toContinuousLinearMap 0
  /-- Derivative of `Ψ` at `x₀` is `rot`. -/
  hasFDerivAt_Ψ_center : HasFDerivAt Ψ rot.toContinuousLinearMap x₀

/-- A `C^4` normal tubular boundary chart around `x₀ ∈ frontier Ω` whose pulled-back Laplacian
principal matrix `pullbackPrincipal Φ (fun _ ↦ 1)` is `C^3`, symmetric, uniformly elliptic, and
block-diagonal on `ball 0 R`. -/
structure NormalBoundaryChart (m : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) (x₀ : EuclideanSpace ℝ (Fin (m + 1))) where
  /-- Underlying `C^4` boundary-flattening chart. -/
  toChart : GraphBoundaryChart m 4 Ω x₀
  /-- Lower uniform ellipticity constant of `pullbackPrincipal Φ (fun _ ↦ 1)`. -/
  lam : ℝ
  /-- Upper uniform ellipticity constant of `pullbackPrincipal Φ (fun _ ↦ 1)`. -/
  Lam : ℝ
  /-- `pullbackPrincipal Φ (fun _ ↦ 1)` is uniformly elliptic on `ball 0 R`. -/
  uniformlyElliptic_pullback :
    UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) toChart.R)
      (pullbackPrincipal toChart.Φ (fun _ ↦ 1)) lam Lam
  /-- `pullbackPrincipal Φ (fun _ ↦ 1)` is symmetric on `ball 0 R`. -/
  isSymm_pullback :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) toChart.R,
      (pullbackPrincipal toChart.Φ (fun _ ↦ 1) x).IsSymm
  /-- Entries of `pullbackPrincipal Φ (fun _ ↦ 1)` are `C^3` on `ball 0 R`. -/
  contDiffOn_pullback :
    ∀ i j : Fin (m + 1),
      ContDiffOn ℝ 3 (fun x ↦ pullbackPrincipal toChart.Φ (fun _ ↦ 1) x i j)
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) toChart.R)
  /-- Gauss's Lemma block-diagonality: off-diagonal `0`-row and `0`-column entries vanish. -/
  blockDiag_pullback :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) toChart.R, ∀ j : Fin (m + 1), j ≠ 0 →
      pullbackPrincipal toChart.Φ (fun _ ↦ 1) x 0 j = 0 ∧
      pullbackPrincipal toChart.Φ (fun _ ↦ 1) x j 0 = 0

namespace GraphBoundaryChart

variable {m : ℕ} {k : WithTop ℕ∞}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}

@[simp]
theorem apply_Φ_zero (c : GraphBoundaryChart m k Ω x₀) : c.Φ 0 = x₀ := c.Φ_zero

@[simp]
theorem apply_Ψ_center (c : GraphBoundaryChart m k Ω x₀) : c.Ψ x₀ = 0 := c.Ψ_center

theorem image_ball (c : GraphBoundaryChart m k Ω x₀) : c.Φ '' ball 0 c.R = c.V :=
  Subset.antisymm c.mapsTo_Φ.image_subset (c.rightInvOn.surjOn c.mapsTo_Ψ)

theorem image_V (c : GraphBoundaryChart m k Ω x₀) : c.Ψ '' c.V = ball 0 c.R :=
  Subset.antisymm c.mapsTo_Ψ.image_subset (c.leftInvOn.surjOn c.mapsTo_Φ)

theorem mapsTo_Φ_halfBallOpen (c : GraphBoundaryChart m k Ω x₀) :
    MapsTo c.Φ (halfBallOpen m c.R : Set (EuclideanSpace ℝ (Fin (m + 1)))) (c.V ∩ Ω) := fun x hx ↦
  ⟨c.mapsTo_Φ hx.1, (c.mem_Ω_iff x hx.1).2 hx.2⟩

theorem mapsTo_Ψ_inter (c : GraphBoundaryChart m k Ω x₀) :
    MapsTo c.Ψ (c.V ∩ Ω) (halfBallOpen m c.R : Set (EuclideanSpace ℝ (Fin (m + 1)))) := fun y hy ↦
  ⟨c.mapsTo_Ψ hy.1,
    (c.mem_Ω_iff (c.Ψ y) (c.mapsTo_Ψ hy.1)).1 (by rw [c.rightInvOn hy.1]; exact hy.2)⟩

theorem image_halfBallOpen (c : GraphBoundaryChart m k Ω x₀) :
    c.Φ '' (halfBallOpen m c.R : Set (EuclideanSpace ℝ (Fin (m + 1)))) = c.V ∩ Ω := by
  refine Subset.antisymm c.mapsTo_Φ_halfBallOpen.image_subset fun y hy ↦ ?_
  exact ⟨c.Ψ y, c.mapsTo_Ψ_inter hy, c.rightInvOn hy.1⟩

theorem isOpen_image_ball (c : GraphBoundaryChart m k Ω x₀) {r : ℝ} (hr : r ≤ c.R) :
    IsOpen (c.Φ '' ball 0 r) := by
  have heq : c.Φ '' ball 0 r = c.V ∩ c.Ψ ⁻¹' ball 0 r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxR : x ∈ ball 0 c.R := ball_subset_ball hr hx
      exact ⟨c.mapsTo_Φ hxR, by simpa [c.leftInvOn hxR] using hx⟩
    · rintro ⟨hyV, hyr⟩
      exact ⟨c.Ψ y, hyr, c.rightInvOn hyV⟩
  rw [heq]
  exact c.contDiffOn_Ψ.continuousOn.isOpen_inter_preimage c.isOpen_V isOpen_ball

theorem mem_closure_iff (c : GraphBoundaryChart m k Ω x₀)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R) :
    c.Φ x ∈ closure Ω ↔ 0 ≤ x 0 := by
  constructor
  · intro hcl
    by_contra hlt
    push Not at hlt
    let Uneg : Set (Euc m) := c.V ∩ c.Ψ ⁻¹' {z : Euc m | z 0 < 0}
    have hUneg_open : IsOpen Uneg :=
      c.contDiffOn_Ψ.continuousOn.isOpen_inter_preimage c.isOpen_V
        (isOpen_lt (EuclideanSpace.proj (0 : Fin (m + 1))).continuous continuous_const)
    have hxU : c.Φ x ∈ Uneg :=
      ⟨c.mapsTo_Φ hx, show (c.Ψ (c.Φ x)) 0 < 0 by rw [c.leftInvOn hx]; exact hlt⟩
    obtain ⟨y, hyU, hyΩ⟩ := _root_.mem_closure_iff.1 hcl Uneg hUneg_open hxU
    have hy0 : 0 < (c.Ψ y) 0 := (c.mapsTo_Ψ_inter ⟨hyU.1, hyΩ⟩).2
    exact (lt_asymm hy0 hyU.2).elim
  · intro hx0
    rcases hx0.eq_or_lt with h0 | hpos
    · rw [Metric.mem_closure_iff]
      intro ε hε
      have hcont : ContinuousAt c.Φ x :=
        c.contDiffOn_Φ.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)
      obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.1 hcont ε hε
      have hgap : 0 < c.R - ‖x‖ := sub_pos.2 (by simpa [mem_ball, dist_zero_right] using hx)
      let t : ℝ := min (δ / 2) ((c.R - ‖x‖) / 2)
      have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos hgap)
      let e₀ : Euc m := EuclideanSpace.single 0 (1 : ℝ)
      let x' : Euc m := x + t • e₀
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      have hx'_dist : dist x' x < δ := by
        rw [dist_eq_norm, show x' - x = t • e₀ by simp [x'], norm_smul, Real.norm_eq_abs,
          abs_of_pos ht_pos, he₀_norm, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hx'_ball : x' ∈ ball (0 : Euc m) c.R := by
        rw [mem_ball, dist_zero_right]
        have h1 : ‖x'‖ ≤ ‖x‖ + t := by
          calc ‖x + t • e₀‖ ≤ ‖x‖ + ‖t • e₀‖ := norm_add_le _ _
            _ = ‖x‖ + t := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀_norm, mul_one]
        have h2 : t < c.R - ‖x‖ := (min_le_right _ _).trans_lt (half_lt_self hgap)
        linarith
      have hx'_pos : 0 < x' 0 := by
        simp [x', e₀, ← h0, ht_pos]
      refine ⟨c.Φ x', (c.mem_Ω_iff x' hx'_ball).2 hx'_pos, ?_⟩
      rw [dist_comm]
      exact hδ_map hx'_dist
    · exact subset_closure ((c.mem_Ω_iff x hx).2 hpos)

theorem mem_frontier_iff (c : GraphBoundaryChart m k Ω x₀) (hΩ : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R) :
    c.Φ x ∈ frontier Ω ↔ x 0 = 0 := by
  change c.Φ x ∈ closure Ω \ interior Ω ↔ x 0 = 0
  rw [hΩ.interior_eq, Set.mem_sdiff, c.mem_closure_iff hx, c.mem_Ω_iff x hx]
  constructor
  · rintro ⟨hge, hngt⟩; exact le_antisymm (not_lt.1 hngt) hge
  · intro h0; exact ⟨h0.ge, by linarith⟩

theorem norm_le_mul_fderiv_Φ (c : GraphBoundaryChart m k Ω x₀)
    (hk : (1 : WithTop ℕ∞) ≤ k) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖v‖ ≤ c.L' * ‖fderiv ℝ c.Φ x v‖ := by
  let hU : Opens (Euc m) := ⟨ball 0 c.R, isOpen_ball⟩
  let hV : Opens (Euc m) := ⟨c.V, c.isOpen_V⟩
  have hid := fderiv_comp_fderiv_eq_id_of_invOn (U := hV) (V := hU)
    ((c.contDiffOn_Ψ.of_le hk).differentiableOn one_ne_zero) c.mapsTo_Ψ
    ((c.contDiffOn_Φ.of_le hk).differentiableOn one_ne_zero) c.leftInvOn c.rightInvOn
    (c.mapsTo_Φ hx)
  rw [c.leftInvOn hx] at hid
  have hv : fderiv ℝ c.Ψ (c.Φ x) (fderiv ℝ c.Φ x v) = v := by
    have := DFunLike.congr_fun hid v
    simpa using this
  calc ‖v‖ = ‖fderiv ℝ c.Ψ (c.Φ x) (fderiv ℝ c.Φ x v)‖ := by rw [hv]
    _ ≤ ‖fderiv ℝ c.Ψ (c.Φ x)‖ * ‖fderiv ℝ c.Φ x v‖ := (fderiv ℝ c.Ψ (c.Φ x)).le_opNorm _
    _ ≤ c.L' * ‖fderiv ℝ c.Φ x v‖ :=
        mul_le_mul_of_nonneg_right (c.norm_fderiv_Ψ_le (c.Φ x) (c.mapsTo_Φ hx)) (norm_nonneg _)

end GraphBoundaryChart

namespace NormalBoundaryChart

variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}

theorem apply_Φ_zero (c : NormalBoundaryChart m Ω x₀) : c.toChart.Φ 0 = x₀ := c.toChart.Φ_zero

theorem apply_Ψ_center (c : NormalBoundaryChart m Ω x₀) : c.toChart.Ψ x₀ = 0 := c.toChart.Ψ_center

end NormalBoundaryChart

end Structures

/-! ## Elementary linear-algebra and calculus helpers -/

section Helpers

/-- Householder orthogonal reflection mapping a unit vector `u` to a unit vector `w`. -/
private theorem exists_rot_map_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) : ∃ R : E ≃ₗᵢ[ℝ] E, R u = w := by
  by_cases huw : u = w
  · exact ⟨LinearIsometryEquiv.refl ℝ E, huw⟩
  let a : E := u - w
  have ha_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 huw)
  let f : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ x - (2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) • a
      map_add' := fun x y ↦ by rw [inner_add_right, mul_add, add_div, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, real_inner_smul_right, smul_sub, smul_smul]; congr 2; ring }
  have hinv : ∀ x : E, f (f x) = x := fun x ↦ by
    have hinner : ⟪a, f x⟫_ℝ = -⟪a, x⟫_ℝ := by
      change ⟪a, x - (2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) • a⟫_ℝ = -⟪a, x⟫_ℝ
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [ha_ne]; ring
    change f x - (2 * ⟪a, f x⟫_ℝ / ‖a‖ ^ 2) • a = x
    rw [hinner, show 2 * -⟪a, x⟫_ℝ / ‖a‖ ^ 2 = -(2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) by ring, neg_smul,
      sub_neg_eq_add]
    exact sub_add_cancel x _
  have hnorm : ∀ x : E, ‖f x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖x - (2 * ⟪a, x⟫_ℝ / ‖a‖ ^ 2) • a‖ ^ 2 = ‖x‖ ^ 2
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x a, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [ha_ne]; ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  refine ⟨LinearIsometryEquiv.mk
    { toLinearMap := f, invFun := f, left_inv := hinv, right_inv := hinv } hnorm, ?_⟩
  change u - (2 * ⟪a, u⟫_ℝ / ‖a‖ ^ 2) • a = w
  have hnum : 2 * ⟪a, u⟫_ℝ = ‖a‖ ^ 2 := by
    dsimp only [a]
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hu, hw, real_inner_comm w u]
    ring
  rw [hnum, div_self (pow_ne_zero 2 ha_ne), one_smul]; dsimp only [a]; abel

/-- Build a `GraphBoundaryChart` from a `C^k` local diffeomorphism whose inverse maps
`closedBall 0 R` into `U₀` once the flat-boundary sign condition is known on `ball 0 R`. -/
private def mk_graphBoundaryChart_of_openPartialHomeomorph {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (Euc m)} {x₀ : Euc m} (hk : (1 : WithTop ℕ∞) ≤ k)
    {Φ Ψ : Euc m → Euc m} {U₀ V₀ : Set (Euc m)} {R : ℝ}
    (hR : 0 < R) (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀)
    (hB_sub : closedBall (0 : Euc m) R ⊆ U₀)
    (hΦ_cd : ContDiffOn ℝ k Φ U₀) (hΨ_cd : ContDiffOn ℝ k Ψ V₀)
    (hΦ_maps_big : MapsTo Φ U₀ V₀)
    (hL_big : LeftInvOn Ψ Φ U₀) (hR_big : RightInvOn Ψ Φ V₀)
    (hΦ0 : Φ 0 = x₀) (hΨ0 : Ψ x₀ = 0)
    (hsign : ∀ x ∈ ball (0 : Euc m) R, Φ x ∈ Ω ↔ 0 < x 0)
    (rot : Euc m ≃ₗᵢ[ℝ] Euc m)
    (hDΦ0 : HasFDerivAt Φ rot.symm.toContinuousLinearMap 0)
    (hDΨ0 : HasFDerivAt Ψ rot.toContinuousLinearMap x₀) :
    GraphBoundaryChart m k Ω x₀ := by
  have hBR_U₀ : ball (0 : Euc m) R ⊆ U₀ := ball_subset_closedBall.trans hB_sub
  let V : Set (Euc m) := V₀ ∩ Ψ ⁻¹' ball (0 : Euc m) R
  have hV_open : IsOpen V := hΨ_cd.continuousOn.isOpen_inter_preimage hV₀ isOpen_ball
  have hx₀V : x₀ ∈ V := ⟨hΦ0 ▸ hΦ_maps_big (hBR_U₀ (mem_ball_self hR)), by simp [hΨ0, hR]⟩
  have hmapsΦ : MapsTo Φ (ball 0 R) V := fun x hx ↦
    ⟨hΦ_maps_big (hBR_U₀ hx), by simpa [hL_big (hBR_U₀ hx)] using hx⟩
  have hmapsΨ : MapsTo Ψ V (ball 0 R) := fun _ hy ↦ hy.2
  have hL : LeftInvOn Ψ Φ (ball 0 R) := hL_big.mono hBR_U₀
  have hR_inv : RightInvOn Ψ Φ V := hR_big.mono inter_subset_left
  have hKΦ_det : ∀ x ∈ closedBall (0 : Euc m) R, (fderiv ℝ Φ x).det ≠ 0 := fun x hx ↦ by
    have hid := fderiv_comp_fderiv_eq_id_of_invOn (U := ⟨U₀, hU₀⟩) (V := ⟨V₀, hV₀⟩)
      ((hΦ_cd.of_le hk).differentiableOn one_ne_zero) hΦ_maps_big
      ((hΨ_cd.of_le hk).differentiableOn one_ne_zero) hR_big hL_big (hB_sub hx)
    have hmul : (fderiv ℝ Φ x).det * (fderiv ℝ Ψ (Φ x)).det = 1 := by
      have h1 := congrArg ContinuousLinearMap.det hid
      simpa only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id] using h1
    exact left_ne_zero_of_mul_eq_one hmul
  have hΦ_b := exists_det_bounds_of_isCompact hU₀ (hΦ_cd.of_le hk)
    (isCompact_closedBall (0 : Euc m) R) hB_sub hKΦ_det
  let c₀ : ℝ := hΦ_b.choose
  let L : ℝ := hΦ_b.choose_spec.choose
  have hc₀ : 0 < c₀ := hΦ_b.choose_spec.choose_spec.1
  have hc₀_le : ∀ x ∈ closedBall (0 : Euc m) R, c₀ ≤ |(fderiv ℝ Φ x).det| :=
    hΦ_b.choose_spec.choose_spec.2.1
  have hL_le : ∀ x ∈ closedBall (0 : Euc m) R, ‖fderiv ℝ Φ x‖ ≤ L :=
    hΦ_b.choose_spec.choose_spec.2.2
  have hKV_cpt : IsCompact (Φ '' closedBall (0 : Euc m) R) :=
    (isCompact_closedBall (0 : Euc m) R).image_of_continuousOn (hΦ_cd.continuousOn.mono hB_sub)
  have hKV_sub : Φ '' closedBall (0 : Euc m) R ⊆ V₀ :=
    (image_mono hB_sub).trans hΦ_maps_big.image_subset
  have hV_sub_KV : V ⊆ Φ '' closedBall (0 : Euc m) R := fun y hy ↦
    ⟨Ψ y, ball_subset_closedBall hy.2, hR_inv hy⟩
  have hKV_det : ∀ y ∈ Φ '' closedBall (0 : Euc m) R, (fderiv ℝ Ψ y).det ≠ 0 := by
    rintro y ⟨x, hx, rfl⟩
    have hid := fderiv_comp_fderiv_eq_id_of_invOn (U := ⟨U₀, hU₀⟩) (V := ⟨V₀, hV₀⟩)
      ((hΦ_cd.of_le hk).differentiableOn one_ne_zero) hΦ_maps_big
      ((hΨ_cd.of_le hk).differentiableOn one_ne_zero) hR_big hL_big (hB_sub hx)
    have hmul : (fderiv ℝ Φ x).det * (fderiv ℝ Ψ (Φ x)).det = 1 := by
      have h1 := congrArg ContinuousLinearMap.det hid
      simpa only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id] using h1
    exact right_ne_zero_of_mul_eq_one hmul
  have hΨ_b := exists_det_bounds_of_isCompact hV₀ (hΨ_cd.of_le hk) hKV_cpt hKV_sub hKV_det
  let c₁ : ℝ := hΨ_b.choose
  let L' : ℝ := hΨ_b.choose_spec.choose
  have hc₁ : 0 < c₁ := hΨ_b.choose_spec.choose_spec.1
  have hc₁_le : ∀ y ∈ Φ '' closedBall (0 : Euc m) R, c₁ ≤ |(fderiv ℝ Ψ y).det| :=
    hΨ_b.choose_spec.choose_spec.2.1
  have hL'_le : ∀ y ∈ Φ '' closedBall (0 : Euc m) R, ‖fderiv ℝ Ψ y‖ ≤ L' :=
    hΨ_b.choose_spec.choose_spec.2.2
  exact
    { R := R
      R_pos := hR
      V := V
      isOpen_V := hV_open
      center_mem_V := hx₀V
      Φ := Φ
      Ψ := Ψ
      Φ_zero := hΦ0
      Ψ_center := hΨ0
      mapsTo_Φ := hmapsΦ
      mapsTo_Ψ := hmapsΨ
      leftInvOn := hL
      rightInvOn := hR_inv
      contDiffOn_Φ := hΦ_cd.mono hBR_U₀
      contDiffOn_Ψ := hΨ_cd.mono inter_subset_left
      L := L
      c₀ := c₀
      c₀_pos := hc₀
      norm_fderiv_Φ_le := fun x hx ↦ hL_le x (ball_subset_closedBall hx)
      abs_det_fderiv_Φ_ge := fun x hx ↦ hc₀_le x (ball_subset_closedBall hx)
      L' := L'
      c₁ := c₁
      c₁_pos := hc₁
      norm_fderiv_Ψ_le := fun y hy ↦ hL'_le y (hV_sub_KV hy)
      abs_det_fderiv_Ψ_ge := fun y hy ↦ hc₁_le y (hV_sub_KV hy)
      mem_Ω_iff := hsign
      rot := rot
      hasFDerivAt_Φ_zero := hDΦ0
      hasFDerivAt_Ψ_center := hDΨ0 }

/-- Matrix algebra step of Gauss's Lemma: if `M` is invertible and `⟪M e₀, M e₀⟫ = 1` while
`⟪M e₀, M e_j⟫ = 0` for `j ≠ 0`, then `A := M⁻¹ * M⁻¹ᵀ` has `A 0 j = A j 0 = 0` for `j ≠ 0`. -/
private theorem inv_mul_inv_transpose_blockDiag {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : M.det ≠ 0)
    (h00 : ⟪toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single 0 1),
      toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single 0 1)⟫_ℝ = 1)
    (h0j : ∀ j : Fin (m + 1), j ≠ 0 →
      ⟪toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single 0 1),
        toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single j 1)⟫_ℝ = 0) :
    ∀ j : Fin (m + 1), j ≠ 0 →
      (M⁻¹ * M⁻¹ᵀ) 0 j = 0 ∧ (M⁻¹ * M⁻¹ᵀ) j 0 = 0 := by
  let G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Mᵀ * M
  have hG_entry : ∀ i j : Fin (m + 1),
      G i j = ⟪toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single i 1),
        toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single j 1)⟫_ℝ := fun i j ↦ by
    have h1 : ⟪toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single i 1),
        toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single j 1)⟫_ℝ =
        ⟪EuclideanSpace.single i 1,
          toEuclideanCLM (𝕜 := ℝ) G (EuclideanSpace.single j 1)⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_toEuclideanCLM,
        conjTranspose_eq_transpose_of_trivial, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, ← map_mul]
    rw [h1, EuclideanSpace.inner_single_left, map_one, one_mul, toEuclideanCLM_apply_apply]
    simp [EuclideanSpace.single]
  have hG_det : G.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hM hM
  have hG_inv : G⁻¹ = M⁻¹ * M⁻¹ᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have hG_e0 : G *ᵥ (Pi.single 0 (1 : ℝ)) = Pi.single 0 (1 : ℝ) := by
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases hi : i = 0
    · subst hi
      rw [hG_entry 0 0, h00]
      simp
    · rw [hG_entry i 0, real_inner_comm, h0j i hi]
      simp [hi]
  have hGinv_e0 : G⁻¹ *ᵥ (Pi.single 0 (1 : ℝ)) = Pi.single 0 (1 : ℝ) := by
    have hmul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.2 hG_det)
    calc G⁻¹ *ᵥ (Pi.single 0 (1 : ℝ))
        = G⁻¹ *ᵥ (G *ᵥ (Pi.single 0 (1 : ℝ))) := by rw [hG_e0]
      _ = (G⁻¹ * G) *ᵥ (Pi.single 0 (1 : ℝ)) := by rw [Matrix.mulVec_mulVec]
      _ = Pi.single 0 (1 : ℝ) := by rw [hmul, Matrix.one_mulVec]
  have hGinv_symm : G⁻¹ᵀ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    simp [G, Matrix.transpose_mul]
  intro j hj
  have hj0 : G⁻¹ j 0 = 0 := by
    have h1 := congrFun hGinv_e0 j
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at h1
    simpa [Pi.single_apply, hj] using h1
  have h0j' : G⁻¹ 0 j = 0 := by
    have h1 := congrFun (congrFun hGinv_symm 0) j
    simpa [Matrix.transpose_apply, hj0] using h1.symm
  rw [← hG_inv]
  exact ⟨h0j', hj0⟩

end Helpers

/-! ## Existence of `GraphBoundaryChart` and `NormalBoundaryChart` -/

section Constructions

/-- Internal constructor of a `C^k` `GraphBoundaryChart` from a defining function `ρ` on `W`,
additionally recording `c.V ⊆ W` and `c.rot.symm e₀ = -(‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀)`. -/
private theorem exists_graphBoundaryChart_of_defFun {m : ℕ} {k : WithTop ℕ∞} {Ω W : Set (Euc m)}
    {ρ : Euc m → ℝ} {x₀ : Euc m} (hk : (1 : WithTop ℕ∞) ≤ k) (hk_ne : k ≠ (∞ : WithTop ℕ∞))
    (hW : IsOpen W) (hx₀W : x₀ ∈ W) (hρk : ContDiffOn ℝ k ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) (hρx₀ : ρ x₀ = 0) (hgrad_ne : ∇ ρ x₀ ≠ 0) :
    ∃ c : GraphBoundaryChart m k Ω x₀,
      c.V ⊆ W ∧
      c.rot.symm (EuclideanSpace.single 0 (1 : ℝ)) = -(‖∇ ρ x₀‖⁻¹ • ∇ ρ x₀) := by
  let g : Euc m := ∇ ρ x₀
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hgrad_ne
  let e₀ : Euc m := EuclideanSpace.single 0 (1 : ℝ)
  have hu_norm : ‖-(‖g‖⁻¹ • g)‖ = 1 := by
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg_pos.ne']
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨rot, hrot⟩ := exists_rot_map_unit hu_norm he₀_norm
  have hrot_symm : rot.symm e₀ = -(‖g‖⁻¹ • g) :=
    rot.injective (by rw [rot.apply_symm_apply, hrot])
  have hrot_coord : ∀ v : Euc m, rot v 0 = -(‖g‖⁻¹ * ⟪g, v⟫_ℝ) := fun v ↦ by
    have h1 : ⟪rot v, e₀⟫_ℝ = ⟪v, rot.symm e₀⟫_ℝ := by
      simpa [rot.apply_symm_apply] using rot.inner_map_map v (rot.symm e₀)
    rw [show rot v 0 = ⟪rot v, e₀⟫_ℝ by simp [e₀, EuclideanSpace.inner_single_right], h1,
      hrot_symm, inner_neg_right, real_inner_smul_right, real_inner_comm]
  let Ψ : Euc m → Euc m := fun x ↦ rot (x - x₀) + (-(‖g‖⁻¹ * ρ x) - rot (x - x₀) 0) • e₀
  let p₀ : Euc m →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (m + 1))
  have hΨ_cd : ContDiffOn ℝ k Ψ W := by
    have hlin : ContDiff ℝ ⊤ (fun x : Euc m ↦ rot (x - x₀)) :=
      rot.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
    have hsc : ContDiffOn ℝ k (fun x ↦ -(‖g‖⁻¹ * ρ x) - p₀ (rot (x - x₀))) W :=
      ((contDiffOn_const.mul hρk).neg).sub ((p₀.contDiff.comp hlin).of_le le_top).contDiffOn
    exact (hlin.of_le le_top).contDiffOn.add (hsc.smul contDiffOn_const)
  have hΨ_x₀ : Ψ x₀ = 0 := by simp [Ψ, hρx₀]
  have hΨ_at : ContDiffAt ℝ k Ψ x₀ := hΨ_cd.contDiffAt (hW.mem_nhds hx₀W)
  have hΨ_fderiv : HasFDerivAt Ψ rot.toContinuousLinearEquiv.toContinuousLinearMap x₀ := by
    have h1 : HasFDerivAt (fun x ↦ rot (x - x₀)) rot.toContinuousLinearMap x₀ :=
      (rot.toContinuousLinearMap.hasFDerivAt.comp x₀
        ((hasFDerivAt_id x₀).sub_const x₀)).congr_fderiv (ContinuousLinearMap.comp_id _)
    have h2 : HasFDerivAt (fun x ↦ -(‖g‖⁻¹ * ρ x))
        (-(‖g‖⁻¹ • (InnerProductSpace.toDual ℝ (Euc m) g))) x₀ := by
      have hρd := ((hρk.of_le hk).contDiffAt (hW.mem_nhds hx₀W)).differentiableAt one_ne_zero
      exact ((hasGradientAt_iff_hasFDerivAt.1 hρd.hasGradientAt).const_mul ‖g‖⁻¹).neg
    have hdiff0 : -(‖g‖⁻¹ • (InnerProductSpace.toDual ℝ (Euc m) g)) -
        p₀.comp rot.toContinuousLinearMap = 0 := by
      ext v
      simp only [sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        zero_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, p₀]
      change -(‖g‖⁻¹ * ⟪g, v⟫_ℝ) - rot v 0 = 0
      rw [hrot_coord v, sub_self]
    refine (h1.add ((h2.sub (p₀.hasFDerivAt.comp x₀ h1)).smul_const e₀)).congr_fderiv ?_
    ext v; simp [hdiff0]
  have hk0 : k ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : WithTop ℕ∞) < 1) hk).ne'
  let e := hΨ_at.toOpenPartialHomeomorph Ψ hΨ_fderiv hk0
  have hx₀_src : x₀ ∈ e.source := hΨ_at.mem_toOpenPartialHomeomorph_source hΨ_fderiv hk0
  have h0_tgt : (0 : Euc m) ∈ e.target := by
    rw [← hΨ_x₀]; exact hΨ_at.image_mem_toOpenPartialHomeomorph_target hΨ_fderiv hk0
  have hsymm_at : ContDiffAt ℝ k e.symm 0 := by
    rw [← hΨ_x₀]; exact hΨ_at.to_localInverse hΨ_fderiv hk0
  have hΦ0 : e.symm 0 = x₀ := by
    rw [← hΨ_x₀]; exact hΨ_at.localInverse_apply_image hΨ_fderiv hk0
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0_U₀⟩ := _root_.mem_nhds_iff.1
    (Filter.inter_mem
      (Filter.inter_mem (e.open_target.mem_nhds h0_tgt) (hsymm_at.eventually hk_ne))
      ((e.symm.continuousOn.continuousAt (e.open_target.mem_nhds h0_tgt)).preimage_mem_nhds
        ((hW.inter e.open_source).mem_nhds (by rw [hΦ0]; exact ⟨hx₀W, hx₀_src⟩))))
  have hΦ_cd : ContDiffOn ℝ k e.symm U₀ := fun y hy ↦ (hU₀_sub hy).1.2.contDiffWithinAt
  have hΦ_maps : MapsTo e.symm U₀ (W ∩ e.source) := fun y hy ↦ (hU₀_sub hy).2
  let V₀ : Set (Euc m) := (W ∩ e.source) ∩ Ψ ⁻¹' U₀
  have hV₀_open : IsOpen V₀ :=
    (hΨ_cd.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (hW.inter e.open_source) hU₀_open
  have hΦ_maps_V₀ : MapsTo e.symm U₀ V₀ := fun y hy ↦
    ⟨hΦ_maps hy, by
      have : Ψ (e.symm y) = y := e.right_inv (hU₀_sub hy).1.1
      simpa [mem_preimage, this] using hy⟩
  have hL_big : LeftInvOn Ψ e.symm U₀ := fun y hy ↦ e.right_inv (hU₀_sub hy).1.1
  have hR_big : RightInvOn Ψ e.symm V₀ := fun x hx ↦ e.left_inv hx.1.2
  obtain ⟨R_big, hR_big_pos, hB_big⟩ := Metric.isOpen_iff.1 hU₀_open 0 h0_U₀
  have hDΦ0 : HasFDerivAt e.symm rot.symm.toContinuousLinearMap 0 := by
    have hd := ((hΦ_cd.of_le hk).differentiableOn one_ne_zero 0 h0_U₀).differentiableAt
      (hU₀_open.mem_nhds h0_U₀)
    refine hd.hasFDerivAt.congr_fderiv ?_
    have hid := fderiv_comp_fderiv_eq_id_of_invOn (U := ⟨U₀, hU₀_open⟩) (V := ⟨V₀, hV₀_open⟩)
      ((hΦ_cd.of_le hk).differentiableOn one_ne_zero) hΦ_maps_V₀
      ((hΨ_cd.of_le hk).mono (inter_subset_left.trans inter_subset_left) |>.differentiableOn
        one_ne_zero) hR_big hL_big h0_U₀
    rw [hΦ0, hΨ_fderiv.fderiv] at hid
    apply ContinuousLinearMap.ext
    intro v
    have h1 := DFunLike.congr_fun hid (rot.symm v)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.apply_symm_apply] at h1
    exact h1
  let c := mk_graphBoundaryChart_of_openPartialHomeomorph hk (half_pos hR_big_pos)
    hU₀_open hV₀_open
    ((closedBall_subset_ball (half_lt_self hR_big_pos)).trans hB_big) hΦ_cd
    (hΨ_cd.mono (inter_subset_left.trans inter_subset_left)) hΦ_maps_V₀ hL_big hR_big
    hΦ0 hΨ_x₀ (fun y hy ↦ by
      have hyU : y ∈ U₀ := hB_big (ball_subset_ball (half_lt_self hR_big_pos).le hy)
      have hW_mem : e.symm y ∈ W := (hΦ_maps hyU).1
      have hy0 : y 0 = -(‖g‖⁻¹ * ρ (e.symm y)) := by
        have h1 := congrFun (congrArg WithLp.ofLp (hL_big hyU)) 0
        simpa [Ψ, e₀] using h1.symm
      rw [hsign (e.symm y) hW_mem, hy0, neg_pos]
      exact ⟨fun h ↦ mul_neg_of_pos_of_neg (inv_pos.2 hg_pos) h,
        fun h ↦ by nlinarith [inv_pos.2 hg_pos]⟩) rot hDΦ0 hΨ_fderiv
  refine ⟨c, ?_, hrot_symm⟩
  intro y hy
  have h1 : y ∈ V₀ := hy.1
  exact h1.1.1

/-- Every uniformly convex `C^k` domain `Ω ⊆ ℝ^{m+1}` (`1 ≤ k`, `k ≠ ∞`) admits a `C^k`
`GraphBoundaryChart` around every boundary point `x₀ ∈ frontier Ω`. -/
theorem exists_graphBoundaryChart {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass k Ω) (hk : (1 : WithTop ℕ∞) ≤ k)
    (hk_ne : k ≠ (∞ : WithTop ℕ∞))
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ frontier Ω) :
    Nonempty (GraphBoundaryChart m k Ω x₀) := by
  obtain ⟨-, -, -, -, -, W, ρ, -, hW, hcl, -, hρk, -, hsign, hfr, -⟩ :=
    (isUniformlyConvexDomainOfClass_iff k Ω).1 hΩ
  obtain ⟨c, -, -⟩ := exists_graphBoundaryChart_of_defFun hk hk_ne hW
    (hcl (frontier_subset_closure hx₀)) hρk hsign (hfr x₀ hx₀).1 (hfr x₀ hx₀).2
  exact ⟨c⟩

/-- Every uniformly convex `C⁵` domain `Ω ⊆ ℝ^{m+1}` admits a `C^4` `NormalBoundaryChart` around
every boundary point `x₀ ∈ frontier Ω`, with `C^3`, symmetric, uniformly elliptic, block-diagonal
pulled-back Laplacian principal matrix `pullbackPrincipal Φ (fun _ ↦ 1)`. -/
theorem exists_normalBoundaryChart {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ frontier Ω) :
    Nonempty (NormalBoundaryChart m Ω x₀) := by
  obtain ⟨-, hopen, -, -, -, W, ρ, -, hW, hcl, -, hρ5, -, hsign, hfr, -⟩ :=
    (isUniformlyConvexDomainOfClass_iff 5 Ω).1 hΩ
  have hx₀W : x₀ ∈ W := hcl (frontier_subset_closure hx₀)
  obtain ⟨hG, -, hG_rot_e0⟩ := exists_graphBoundaryChart_of_defFun (k := 5) (by norm_num)
    (by simp) hW hx₀W hρ5 hsign (hfr x₀ hx₀).1 (hfr x₀ hx₀).2
  let e₀ : Euc m := EuclideanSpace.single 0 (1 : ℝ)
  let p₀ : Euc m →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (m + 1))
  let P_tan : Euc m →L[ℝ] Euc m := ContinuousLinearMap.id ℝ (Euc m) - p₀.smulRight e₀
  have hP_zero : ∀ x : Euc m, P_tan x 0 = 0 := fun x ↦ by simp [P_tan, p₀, e₀]
  have hP_e0 : P_tan e₀ = 0 := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp [P_tan, p₀, e₀]
    · simp [P_tan, p₀, e₀, EuclideanSpace.single]
  have hP_norm : ∀ x : Euc m, ‖P_tan x‖ ≤ ‖x‖ := fun x ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    by_cases hi : i = 0
    · subst hi; rw [hP_zero x, norm_zero, zero_pow two_ne_zero]; positivity
    · simp [P_tan, p₀, e₀, EuclideanSpace.single, hi]
  have hP_ball : ∀ {r : ℝ} {x : Euc m}, x ∈ ball (0 : Euc m) r → P_tan x ∈ ball (0 : Euc m) r :=
    fun hx ↦ by
      rw [mem_ball, dist_zero_right] at hx ⊢
      exact (hP_norm _).trans_lt hx
  let W' : Set (Euc m) := W ∩ {p | ∇ ρ p ≠ 0}
  have hgrad_cd4 : ContDiffOn ℝ 4 (∇ ρ) W := by
    have hfd4 : ContDiffOn ℝ 4 (fderiv ℝ ρ) W := hρ5.fderiv_of_isOpen hW (by norm_num)
    have hgrad_eq : ∇ ρ = fun p ↦ (InnerProductSpace.toDual ℝ (Euc m)).symm (fderiv ℝ ρ p) := rfl
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ (Euc m)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      hfd4
  have hW'_open : IsOpen W' :=
    hgrad_cd4.continuousOn.isOpen_inter_preimage hW isOpen_ne
  let ν : Euc m → Euc m := fun p ↦ -(‖∇ ρ p‖⁻¹ • ∇ ρ p)
  have hν_cd4 : ContDiffOn ℝ 4 ν W' := by
    have hng : ContDiffOn ℝ 4 (fun p ↦ ‖∇ ρ p‖) W' :=
      (hgrad_cd4.mono inter_subset_left).norm ℝ fun _ hp ↦ hp.2
    have hinv : ContDiffOn ℝ 4 (fun p ↦ ‖∇ ρ p‖⁻¹) W' :=
      hng.inv fun _ hp ↦ norm_ne_zero_iff.2 hp.2
    exact (hinv.smul (hgrad_cd4.mono inter_subset_left)).neg
  have hν_norm : ∀ p ∈ W', ‖ν p‖ = 1 := fun p hp ↦ by
    have hpos : 0 < ‖∇ ρ p‖ := norm_pos_iff.2 hp.2
    simp [ν, norm_smul, inv_mul_cancel₀ hpos.ne']
  let z : Euc m → Euc m := fun x ↦ hG.Φ (P_tan x)
  have hz_cd5 : ContDiffOn ℝ 5 z (ball (0 : Euc m) hG.R) :=
    hG.contDiffOn_Φ.comp P_tan.contDiff.contDiffOn fun _ hx ↦ hP_ball hx
  have hz_fr : ∀ x ∈ ball (0 : Euc m) hG.R, z x ∈ frontier Ω := fun x hx ↦
    (hG.mem_frontier_iff hopen (hP_ball hx)).2 (hP_zero x)
  have hz_W' : MapsTo z (ball (0 : Euc m) hG.R) W' := fun x hx ↦
    ⟨hcl (frontier_subset_closure (hz_fr x hx)), (hfr (z x) (hz_fr x hx)).2⟩
  have hνz_cd4 : ContDiffOn ℝ 4 (fun x ↦ ν (z x)) (ball (0 : Euc m) hG.R) :=
    hν_cd4.comp (hz_cd5.of_le (by norm_num)) hz_W'
  let Φ : Euc m → Euc m := fun x ↦ z x + p₀ x • ν (z x)
  have hΦ_cd4 : ContDiffOn ℝ 4 Φ (ball (0 : Euc m) hG.R) :=
    (hz_cd5.of_le (by norm_num)).add (p₀.contDiff.contDiffOn.smul hνz_cd4)
  have hz0 : z 0 = x₀ := by simp [z, hG.Φ_zero]
  have hΦ0 : Φ 0 = x₀ := by simp [Φ, hz0, p₀]
  have hDΦ0 : HasFDerivAt Φ hG.rot.symm.toContinuousLinearMap 0 := by
    have hz_fd0 : HasFDerivAt z (hG.rot.symm.toContinuousLinearMap.comp P_tan) 0 := by
      have hG0 : HasFDerivAt hG.Φ hG.rot.symm.toContinuousLinearMap (P_tan 0) := by
        simpa [map_zero] using hG.hasFDerivAt_Φ_zero
      exact hG0.comp (0 : Euc m) P_tan.hasFDerivAt
    have hνz_fd0 : HasFDerivAt (fun x ↦ ν (z x)) (fderiv ℝ (fun x ↦ ν (z x)) 0) 0 :=
      ((hνz_cd4.of_le (by norm_num)).differentiableOn one_ne_zero 0 (mem_ball_self hG.R_pos)
        |>.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hG.R_pos))).hasFDerivAt
    have hsm_fd0 : HasFDerivAt (fun x ↦ p₀ x • ν (z x))
        (p₀ 0 • fderiv ℝ (fun x ↦ ν (z x)) 0 + p₀.smulRight (ν (z 0))) 0 :=
      p₀.hasFDerivAt.smul hνz_fd0
    refine (hz_fd0.add hsm_fd0).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    have hp0 : p₀ (0 : Euc m) = 0 := by simp [p₀]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, hp0, zero_smul, zero_add, hz0]
    have hνx₀ : ν x₀ = hG.rot.symm e₀ := hG_rot_e0.symm
    rw [hνx₀]
    change hG.rot.symm (v - p₀ v • e₀) + p₀ v • hG.rot.symm e₀ = hG.rot.symm v
    rw [map_sub, map_smul, sub_add_cancel]
  have hΦ_at : ContDiffAt ℝ 4 Φ 0 :=
    hΦ_cd4.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hG.R_pos))
  have hDΦ0_cle : HasFDerivAt Φ hG.rot.symm.toContinuousLinearEquiv.toContinuousLinearMap 0 :=
    hDΦ0
  let e := hΦ_at.toOpenPartialHomeomorph Φ hDΦ0_cle (by norm_num : (4 : WithTop ℕ∞) ≠ 0)
  have h0_src : (0 : Euc m) ∈ e.source :=
    hΦ_at.mem_toOpenPartialHomeomorph_source hDΦ0_cle (by norm_num)
  have hx₀_tgt : x₀ ∈ e.target := by
    rw [← hΦ0]; exact hΦ_at.image_mem_toOpenPartialHomeomorph_target hDΦ0_cle (by norm_num)
  have hsymm_at : ContDiffAt ℝ 4 e.symm x₀ := by
    rw [← hΦ0]; exact hΦ_at.to_localInverse hDΦ0_cle (by norm_num)
  have hΨx₀ : e.symm x₀ = 0 := by
    rw [← hΦ0]; exact hΦ_at.localInverse_apply_image hDΦ0_cle (by norm_num)
  obtain ⟨V₁, hV₁_sub, hV₁_open, hx₀_V₁⟩ := _root_.mem_nhds_iff.1
    (Filter.inter_mem
      (Filter.inter_mem (e.open_target.mem_nhds hx₀_tgt) (hsymm_at.eventually (by simp)))
      (hW.mem_nhds hx₀W))
  have hΨ_cd4 : ContDiffOn ℝ 4 e.symm V₁ := fun y hy ↦ (hV₁_sub hy).1.2.contDiffWithinAt
  let U₀ : Set (Euc m) := (ball (0 : Euc m) hG.R ∩ e.source) ∩ Φ ⁻¹' V₁
  have hU₀_open : IsOpen U₀ :=
    (hΦ_cd4.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (isOpen_ball.inter e.open_source) hV₁_open
  have h0_U₀ : (0 : Euc m) ∈ U₀ := ⟨⟨mem_ball_self hG.R_pos, h0_src⟩, by simpa [hΦ0] using hx₀_V₁⟩
  let V₀ : Set (Euc m) := V₁ ∩ e.symm ⁻¹' U₀
  have hV₀_open : IsOpen V₀ := hΨ_cd4.continuousOn.isOpen_inter_preimage hV₁_open hU₀_open
  have hΦ_maps_V₀ : MapsTo Φ U₀ V₀ := fun x hx ↦
    ⟨hx.2, by
      have : e.symm (Φ x) = x := e.left_inv hx.1.2
      simpa [mem_preimage, this] using hx⟩
  have hL_big : LeftInvOn e.symm Φ U₀ := fun x hx ↦ e.left_inv hx.1.2
  have hR_big : RightInvOn e.symm Φ V₀ := fun y hy ↦ e.right_inv (hV₁_sub hy.1).1.1
  have hDΨ0 : HasFDerivAt e.symm hG.rot.toContinuousLinearMap x₀ := by
    have hx₀_V₀ : x₀ ∈ V₀ := ⟨hx₀_V₁, by simpa [hΨx₀] using h0_U₀⟩
    have hd := ((hΨ_cd4.mono inter_subset_left |>.of_le (by norm_num)).differentiableOn one_ne_zero
      x₀ hx₀_V₀).differentiableAt (hV₀_open.mem_nhds hx₀_V₀)
    refine hd.hasFDerivAt.congr_fderiv ?_
    have hid := fderiv_comp_fderiv_eq_id_of_invOn (U := ⟨U₀, hU₀_open⟩) (V := ⟨V₀, hV₀_open⟩)
      ((hΦ_cd4.mono (inter_subset_left.trans inter_subset_left) |>.of_le (by norm_num))
        |>.differentiableOn one_ne_zero) hΦ_maps_V₀
      ((hΨ_cd4.mono inter_subset_left |>.of_le (by norm_num)).differentiableOn one_ne_zero)
      hR_big hL_big h0_U₀
    rw [hΦ0, hDΦ0.fderiv] at hid
    apply ContinuousLinearMap.ext
    intro v
    have h1 := DFunLike.congr_fun hid v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    exact hG.rot.symm.injective (by simpa [hG.rot.symm_apply_apply] using h1)
  -- Sign condition via 1D MVT along the normal coordinate `t ↦ ρ (Φ (P_tan x + t • e₀))`.
  have hρΦ_cd1 : ContDiffOn ℝ 1 (fun x ↦ ρ (Φ x)) U₀ :=
    (hρ5.of_le (by norm_num)).comp
      (hΦ_cd4.of_le (by norm_num) |>.mono (inter_subset_left.trans inter_subset_left))
      fun _ hx ↦ (hV₁_sub hx.2).2
  have hρΦ_d0 : fderiv ℝ (fun x ↦ ρ (Φ x)) 0 e₀ = -‖∇ ρ x₀‖ := by
    have hρd := ((hρ5.of_le (by norm_num)).contDiffAt (hW.mem_nhds hx₀W)).differentiableAt
      one_ne_zero
    have hc : HasFDerivAt (fun x ↦ ρ (Φ x))
        ((fderiv ℝ ρ x₀).comp hG.rot.symm.toContinuousLinearMap) 0 := by
      have hρ0 : HasFDerivAt ρ (fderiv ℝ ρ x₀) (Φ 0) := by rw [hΦ0]; exact hρd.hasFDerivAt
      exact hρ0.comp (0 : Euc m) hDΦ0
    rw [hc.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ ρ x₀ (hG.rot.symm e₀) = -‖∇ ρ x₀‖
    rw [hG_rot_e0, ← inner_gradient_left, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hg_ne : ‖∇ ρ x₀‖ ≠ 0 := norm_ne_zero_iff.2 (hfr x₀ hx₀).2
    field_simp [hg_ne]
  have hd_cont : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ ρ (Φ y)) x e₀) U₀ :=
    (hρΦ_cd1.continuousOn_fderiv_of_isOpen hU₀_open le_rfl).clm_apply continuousOn_const
  have hd_neg0 : fderiv ℝ (fun y ↦ ρ (Φ y)) 0 e₀ < 0 := by
    rw [hρΦ_d0, neg_lt_zero]
    exact norm_pos_iff.2 (hfr x₀ hx₀).2
  have hneg_open : IsOpen (U₀ ∩ {x | fderiv ℝ (fun y ↦ ρ (Φ y)) x e₀ < 0}) :=
    hd_cont.isOpen_inter_preimage hU₀_open isOpen_Iio
  obtain ⟨R_neg, hR_neg_pos, hB_neg⟩ := Metric.isOpen_iff.1 hneg_open 0 ⟨h0_U₀, hd_neg0⟩
  let R : ℝ := R_neg / 2
  have hR_pos : 0 < R := half_pos hR_neg_pos
  have hR_lt : R < R_neg := half_lt_self hR_neg_pos
  have hBR_neg : closedBall (0 : Euc m) R ⊆ U₀ :=
    (closedBall_subset_ball hR_lt).trans (hB_neg.trans inter_subset_left)
  have hsign_Φ : ∀ x ∈ ball (0 : Euc m) R, Φ x ∈ Ω ↔ 0 < x 0 := fun x hx ↦ by
    have hxU : x ∈ U₀ := hBR_neg (ball_subset_closedBall hx)
    rw [hsign (Φ x) (hV₁_sub hxU.2).2]
    let γ : ℝ → ℝ := fun t ↦ ρ (Φ (P_tan x + t • e₀))
    have hseg : ∀ t : ℝ, |t| ≤ |x 0| → P_tan x + t • e₀ ∈ ball (0 : Euc m) R_neg := fun t ht ↦ by
      rw [mem_ball, dist_zero_right]
      have hsq : ‖P_tan x + t • e₀‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i = 0
        · subst hi
          have h1 : (P_tan x + t • e₀) 0 = t := by simp [hP_zero x, e₀]
          rw [h1, Real.norm_eq_abs, Real.norm_eq_abs]
          exact sq_le_sq.2 (by simpa using ht)
        · have h1 : (P_tan x + t • e₀) i = x i := by
            simp [P_tan, p₀, e₀, EuclideanSpace.single, hi]
          rw [h1]
      have hle : ‖P_tan x + t • e₀‖ ≤ ‖x‖ :=
        le_of_sq_le_sq hsq (norm_nonneg x)
      have hx_norm : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using hx
      exact hle.trans_lt (hx_norm.trans hR_lt)
    have hγ_deriv : ∀ t : ℝ, |t| ≤ |x 0| →
        HasDerivAt γ (fderiv ℝ (fun y ↦ ρ (Φ y)) (P_tan x + t • e₀) e₀) t := fun t ht ↦ by
      have hmem := hB_neg (hseg t ht)
      have hline : HasDerivAt (fun s : ℝ ↦ P_tan x + s • e₀) e₀ t := by
        simpa using (hasDerivAt_id t |>.smul_const e₀).const_add (P_tan x)
      have hfd := (hρΦ_cd1.differentiableOn one_ne_zero _ hmem.1
        |>.differentiableAt (hU₀_open.mem_nhds hmem.1)).hasFDerivAt
      change HasDerivAt ((fun y ↦ ρ (Φ y)) ∘ fun s : ℝ ↦ P_tan x + s • e₀) _ t
      exact hfd.comp_hasDerivAt t hline
    have hγ_0 : γ 0 = 0 := by
      have hΦP : Φ (P_tan x) = z x := by
        simp [Φ, z, p₀, P_tan, e₀]
      have hz_mem : z x ∈ frontier Ω := hz_fr x (hxU.1.1)
      have : γ 0 = ρ (z x) := by simp [γ, hΦP]
      rw [this]
      exact (hfr (z x) hz_mem).1
    have hγ_x0 : γ (x 0) = ρ (Φ x) := by
      have hdecomp : P_tan x + x 0 • e₀ = x := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp [P_tan, p₀, e₀]
        · simp [P_tan, p₀, e₀, EuclideanSpace.single]
      simp [γ, hdecomp]
    rw [← hγ_x0]
    rcases lt_trichotomy (0 : ℝ) (x 0) with hpos | heq | hneg
    · have hcont : ContinuousOn γ (Icc 0 (x 0)) := fun t ht ↦
        (hγ_deriv t (by rw [abs_of_nonneg ht.1, abs_of_pos hpos]; exact ht.2)).continuousAt
          |>.continuousWithinAt
      have hdiff : ∀ t ∈ Ioo 0 (x 0),
          HasDerivAt γ (fderiv ℝ (fun y ↦ ρ (Φ y)) (P_tan x + t • e₀) e₀) t := fun t ht ↦
        hγ_deriv t (by rw [abs_of_pos ht.1, abs_of_pos hpos]; exact ht.2.le)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope γ _ hpos hcont hdiff
      have hc_neg : fderiv ℝ (fun y ↦ ρ (Φ y)) (P_tan x + c • e₀) e₀ < 0 :=
        (hB_neg (hseg c (by rw [abs_of_pos hc.1, abs_of_pos hpos]; exact hc.2.le))).2
      rw [hγ_0, sub_zero, sub_zero] at hslope
      have hlt : γ (x 0) / x 0 < 0 := hslope ▸ hc_neg
      rw [div_lt_iff₀ hpos, zero_mul] at hlt
      exact ⟨fun _ ↦ hpos, fun _ ↦ hlt⟩
    · rw [← heq, hγ_0]
    · have hcont : ContinuousOn γ (Icc (x 0) 0) := fun t ht ↦
        (hγ_deriv t (by rw [abs_of_nonpos ht.2, abs_of_neg hneg]; linarith [ht.1])).continuousAt
          |>.continuousWithinAt
      have hdiff : ∀ t ∈ Ioo (x 0) 0,
          HasDerivAt γ (fderiv ℝ (fun y ↦ ρ (Φ y)) (P_tan x + t • e₀) e₀) t := fun t ht ↦
        hγ_deriv t (by rw [abs_of_neg ht.2, abs_of_neg hneg]; linarith [ht.1])
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope γ _ hneg hcont hdiff
      have hc_neg : fderiv ℝ (fun y ↦ ρ (Φ y)) (P_tan x + c • e₀) e₀ < 0 :=
        (hB_neg (hseg c (by rw [abs_of_neg hc.2, abs_of_neg hneg]; linarith [hc.1]))).2
      have hpos_den : 0 < 0 - x 0 := by linarith
      rw [hγ_0, zero_sub] at hslope
      have hγ_pos : 0 < γ (x 0) := by
        have hlt : -γ (x 0) / (0 - x 0) < 0 := hslope ▸ hc_neg
        rw [div_lt_iff₀ hpos_den, zero_mul] at hlt
        linarith
      exact ⟨fun h ↦ (lt_asymm h hγ_pos).elim, fun h ↦ (lt_asymm h hneg).elim⟩
  let c : GraphBoundaryChart m 4 Ω x₀ :=
    mk_graphBoundaryChart_of_openPartialHomeomorph (k := 4) (by norm_num) hR_pos hU₀_open
      hV₀_open hBR_neg (hΦ_cd4.mono (inter_subset_left.trans inter_subset_left))
      (hΨ_cd4.mono inter_subset_left) hΦ_maps_V₀ hL_big hR_big hΦ0 hΨx₀ hsign_Φ hG.rot hDΦ0 hDΨ0
  have hue := UniformlyEllipticOn.pullbackPrincipal (uniformlyEllipticOn_const_one_one c.V)
    c.mapsTo_Φ ⟨0, mem_ball_self c.R_pos⟩ c.norm_fderiv_Φ_le
    (fun x hx v ↦ c.norm_le_mul_fderiv_Φ (by norm_num) hx v) c.c₀_pos c.abs_det_fderiv_Φ_ge
  have hsymm : ∀ x ∈ ball (0 : Euc m) c.R,
      (pullbackPrincipal c.Φ (fun _ ↦ 1) x).IsSymm := fun x _ ↦ by
    rw [Matrix.IsSymm, pullbackPrincipal_apply, Matrix.mul_one, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcd3 : ∀ i j : Fin (m + 1),
      ContDiffOn ℝ 3 (fun x ↦ pullbackPrincipal c.Φ (fun _ ↦ 1) x i j)
        (ball (0 : Euc m) c.R) := by
    have hDΦ_cd3 : ContDiffOn ℝ 3 (fderiv ℝ c.Φ) (ball (0 : Euc m) c.R) :=
      c.contDiffOn_Φ.fderiv_of_isOpen isOpen_ball (by norm_num)
    have hdet_cd3 : ContDiffOn ℝ 3 (fun x ↦ (fderiv ℝ c.Φ x).det) (ball (0 : Euc m) c.R) :=
      ContinuousLinearMap.contDiff_det.comp_contDiffOn hDΦ_cd3
    have habs_cd3 : ContDiffOn ℝ 3 (fun x ↦ |(fderiv ℝ c.Φ x).det|) (ball (0 : Euc m) c.R) := by
      have hne : ∀ x ∈ ball (0 : Euc m) c.R, (fderiv ℝ c.Φ x).det ≠ 0 := fun x hx ↦
        abs_pos.1 (c.c₀_pos.trans_le (c.abs_det_fderiv_Φ_ge x hx))
      simpa only [Real.norm_eq_abs] using hdet_cd3.norm ℝ hne
    have hDΨ_cd3 : ContDiffOn ℝ 3 (fderiv ℝ c.Ψ) c.V :=
      c.contDiffOn_Ψ.fderiv_of_isOpen c.isOpen_V (by norm_num)
    have hDΨΦ_cd3 : ContDiffOn ℝ 3 (fun x ↦ fderiv ℝ c.Ψ (c.Φ x)) (ball (0 : Euc m) c.R) :=
      hDΨ_cd3.comp (c.contDiffOn_Φ.of_le (by norm_num)) c.mapsTo_Φ
    have hB_entry : ∀ p q : Fin (m + 1), ContDiffOn ℝ 3
        (fun x ↦ (toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ c.Ψ (c.Φ x)) p q)
        (ball (0 : Euc m) c.R) := fun p q ↦ by
      have hlin : ContDiffOn ℝ 3
          (fun x ↦ EuclideanSpace.proj p (fderiv ℝ c.Ψ (c.Φ x) (EuclideanSpace.single q 1)))
          (ball (0 : Euc m) c.R) := by
        simpa [Function.comp_def] using
          ((EuclideanSpace.proj p).comp (ContinuousLinearMap.apply ℝ (Euc m)
            (EuclideanSpace.single q 1))).contDiff.comp_contDiffOn hDΨΦ_cd3
      refine hlin.congr fun x _ ↦ ?_
      have happly := toEuclideanCLM_apply_apply
        ((toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ c.Ψ (c.Φ x))) (EuclideanSpace.single q 1) p
      rw [StarAlgEquiv.apply_symm_apply] at happly
      simp [EuclideanSpace.single]
    have hinv_eq : ∀ x ∈ ball (0 : Euc m) c.R,
        ((toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ c.Φ x))⁻¹ =
          (toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ c.Ψ (c.Φ x)) := fun x hx ↦ by
      have hclm := toEuclideanCLM_inv_fderiv_of_invOn (U := ⟨ball 0 c.R, isOpen_ball⟩)
        (V := ⟨c.V, c.isOpen_V⟩)
        ((c.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero) c.mapsTo_Φ
        ((c.contDiffOn_Ψ.of_le (by norm_num)).differentiableOn one_ne_zero)
        c.rightInvOn c.leftInvOn hx
      exact (toEuclideanCLM (𝕜 := ℝ)).injective (by
        change toEuclideanCLM (𝕜 := ℝ) _ = toEuclideanCLM (𝕜 := ℝ) _
        rw [hclm, StarAlgEquiv.apply_symm_apply])
    intro i j
    have hcongr : EqOn (fun x ↦ pullbackPrincipal c.Φ (fun _ ↦ 1) x i j)
        (fun x ↦ |(fderiv ℝ c.Φ x).det| *
          ∑ k : Fin (m + 1),
            (toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ c.Ψ (c.Φ x)) i k *
              (toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ c.Ψ (c.Φ x)) j k)
        (ball (0 : Euc m) c.R) := fun x hx ↦ by
      dsimp only
      rw [pullbackPrincipal_apply, Matrix.mul_one, hinv_eq x hx]
      simp [Matrix.mul_apply]
    refine (habs_cd3.mul (ContDiffOn.sum fun k _ ↦ (hB_entry i k).mul (hB_entry j k))).congr
      hcongr
  have hdiag : ∀ x ∈ ball (0 : Euc m) c.R, ∀ j : Fin (m + 1), j ≠ 0 →
      pullbackPrincipal c.Φ (fun _ ↦ 1) x 0 j = 0 ∧
      pullbackPrincipal c.Φ (fun _ ↦ 1) x j 0 = 0 := by
    intro x hx
    have hxB : x ∈ ball (0 : Euc m) hG.R := (hBR_neg (ball_subset_closedBall hx)).1.1
    have hzd : DifferentiableAt ℝ z x :=
      ((hz_cd5.of_le (by norm_num)).differentiableOn one_ne_zero x hxB).differentiableAt
        (isOpen_ball.mem_nhds hxB)
    have hνzd : DifferentiableAt ℝ (fun y ↦ ν (z y)) x :=
      ((hνz_cd4.of_le (by norm_num)).differentiableOn one_ne_zero x hxB).differentiableAt
        (isOpen_ball.mem_nhds hxB)
    have hΦ_fd : HasFDerivAt Φ
        (fderiv ℝ z x + (p₀ x • fderiv ℝ (fun y ↦ ν (z y)) x + p₀.smulRight (ν (z x)))) x :=
      hzd.hasFDerivAt.add (p₀.hasFDerivAt.smul hνzd.hasFDerivAt)
    have hz_e0 : fderiv ℝ z x e₀ = 0 := by
      have h1 : HasFDerivAt z ((fderiv ℝ hG.Φ (P_tan x)).comp P_tan) x := by
        have hGd := ((hG.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero
          (P_tan x) (hP_ball hxB)).differentiableAt (isOpen_ball.mem_nhds (hP_ball hxB))
        exact hGd.hasFDerivAt.comp x P_tan.hasFDerivAt
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, hP_e0, map_zero]
    have hνz_e0 : fderiv ℝ (fun y ↦ ν (z y)) x e₀ = 0 := by
      have hνd := ((hν_cd4.of_le (by norm_num)).differentiableOn one_ne_zero (z x)
        (hz_W' hxB)).differentiableAt (hW'_open.mem_nhds (hz_W' hxB))
      have h1 : HasFDerivAt (fun y ↦ ν (z y)) ((fderiv ℝ ν (z x)).comp (fderiv ℝ z x)) x :=
        hνd.hasFDerivAt.comp x hzd.hasFDerivAt
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, hz_e0, map_zero]
    have hΦ_e0 : fderiv ℝ Φ x e₀ = ν (z x) := by
      rw [hΦ_fd.fderiv]
      simp [hz_e0, hνz_e0, p₀, e₀]
    have hΦ_ej : ∀ j : Fin (m + 1), j ≠ 0 →
        fderiv ℝ Φ x (EuclideanSpace.single j 1) =
          fderiv ℝ z x (EuclideanSpace.single j 1) +
            p₀ x • fderiv ℝ (fun y ↦ ν (z y)) x (EuclideanSpace.single j 1) := fun j hj ↦ by
      rw [hΦ_fd.fderiv]
      have hpj : p₀ (EuclideanSpace.single j (1 : ℝ)) = 0 := by
        simp [p₀, EuclideanSpace.single, hj.symm]
      simp [hpj]
    have horth1 : ∀ v : Euc m, ⟪ν (z x), fderiv ℝ z x v⟫_ℝ = 0 := fun v ↦ by
      have hρz0 : (fun y ↦ ρ (z y)) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hxB) fun y hy ↦ (hfr (z y) (hz_fr y hy)).1
      have hρd := ((hρ5.of_le (by norm_num)).differentiableOn one_ne_zero (z x)
        (hz_W' hxB).1).differentiableAt (hW.mem_nhds (hz_W' hxB).1)
      have hc : fderiv ℝ (fun y ↦ ρ (z y)) x = (fderiv ℝ ρ (z x)).comp (fderiv ℝ z x) :=
        (hρd.hasFDerivAt.comp x hzd.hasFDerivAt).fderiv
      have h0 : fderiv ℝ (fun y ↦ ρ (z y)) x = 0 := by
        rw [hρz0.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) x).fderiv
      have hv0 : fderiv ℝ ρ (z x) (fderiv ℝ z x v) = 0 := by
        have := DFunLike.congr_fun (hc.symm.trans h0) v
        simpa using this
      rw [← inner_gradient_left] at hv0
      simp only [ν, inner_neg_left, real_inner_smul_left, hv0, mul_zero, neg_zero]
    have horth2 : ∀ v : Euc m, ⟪ν (z x), fderiv ℝ (fun y ↦ ν (z y)) x v⟫_ℝ = 0 := fun v ↦ by
      have hnsq : (fun y ↦ ‖ν (z y)‖ ^ 2) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hxB) fun y hy ↦ by
          dsimp only
          rw [hν_norm (z y) (hz_W' hy), one_pow]
      have hcomp := (hasStrictFDerivAt_norm_sq (ν (z x))).hasFDerivAt.comp x hνzd.hasFDerivAt
      have hc : fderiv ℝ (fun y ↦ ‖ν (z y)‖ ^ 2) x =
          ((2 : ℕ) • innerSL ℝ (ν (z x))).comp (fderiv ℝ (fun y ↦ ν (z y)) x) :=
        (show HasFDerivAt (fun y ↦ ‖ν (z y)‖ ^ 2) _ x from hcomp).fderiv
      have h0 : fderiv ℝ (fun y ↦ ‖ν (z y)‖ ^ 2) x = 0 := by
        rw [hnsq.fderiv_eq]; exact (hasFDerivAt_const (1 : ℝ) x).fderiv
      have hv0 := DFunLike.congr_fun (hc.symm.trans h0) v
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        innerSL_apply_apply, zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv0
      linarith
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ c.Φ x)
    have hM_clm : toEuclideanCLM (𝕜 := ℝ) M = fderiv ℝ Φ x := StarAlgEquiv.apply_symm_apply _ _
    have hM_det : M.det ≠ 0 := by
      rw [← det_toEuclideanCLM, hM_clm]
      exact abs_pos.1 (c.c₀_pos.trans_le (c.abs_det_fderiv_Φ_ge x hx))
    have h00 : ⟪toEuclideanCLM (𝕜 := ℝ) M e₀, toEuclideanCLM (𝕜 := ℝ) M e₀⟫_ℝ = 1 := by
      rw [hM_clm, hΦ_e0, real_inner_self_eq_norm_sq, hν_norm (z x) (hz_W' hxB), one_pow]
    have h0j : ∀ j : Fin (m + 1), j ≠ 0 →
        ⟪toEuclideanCLM (𝕜 := ℝ) M e₀,
          toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single j 1)⟫_ℝ = 0 := fun j hj ↦ by
      rw [hM_clm, hΦ_e0, hΦ_ej j hj, inner_add_right, real_inner_smul_right,
        horth1, horth2, mul_zero, add_zero]
    have hblk := inv_mul_inv_transpose_blockDiag hM_det h00 h0j
    intro j hj
    have hpp : pullbackPrincipal c.Φ (fun _ ↦ 1) x = |(fderiv ℝ c.Φ x).det| • (M⁻¹ * M⁻¹ᵀ) := by
      rw [pullbackPrincipal_apply, Matrix.mul_one]
    rw [hpp]
    simp [(hblk j hj).1, (hblk j hj).2]
  exact ⟨{
    toChart := c
    lam := c.c₀ * 1 / c.L ^ 2
    Lam := c.L ^ Fintype.card (Fin (m + 1)) * c.L' ^ 2 * 1
    uniformlyElliptic_pullback := hue
    isSymm_pullback := hsymm
    contDiffOn_pullback := hcd3
    blockDiag_pullback := hdiag
  }⟩

end Constructions

end TauCeti.PDE

