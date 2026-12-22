module

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
public import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Hilbert Variational Inequalities and Gâteaux Argmax Sensitivity

This module develops existence, uniqueness, and Lipschitz stability results for variational
inequalities and Gâteaux-differentiable strongly concave maximization problems on real Hilbert
spaces under standard Lean axioms.

## Main declarations

- `GameTheory.bilinRieszOp`, `GameTheory.bilinRieszOp_def`, `GameTheory.inner_bilinRieszOp`,
  `GameTheory.isStronglyMonotoneOperatorOn_bilinRieszOp_sub`: Riesz representation of a bounded
  bilinear form `F : H →L[ℝ] H →L[ℝ] ℝ` as a bounded linear operator `H →L[ℝ] H` and strong
  monotonicity of the shifted operator `u ↦ bilinRieszOp F u - r`.
- `GameTheory.existsUnique_coercive_bilin_vi_sol`,
  `GameTheory.norm_sub_le_of_coercive_bilin_vi_sol`, `GameTheory.coerciveBilinVISol`,
  `GameTheory.coerciveBilinVISol_def`, `GameTheory.coerciveBilinVISol_mem`,
  `GameTheory.coerciveBilinVISol_vi`, `GameTheory.eq_coerciveBilinVISol_iff`,
  `GameTheory.lipschitzWith_coerciveBilinVISol`: Kinderlehrer–Stampacchia existence, uniqueness,
  and `(1 / α)`-Lipschitz sensitivity for coercive bilinear variational inequalities.
- `GameTheory.strongConcaveOn_iff_isStronglyMonotone_neg_gateauxGrad`,
  `GameTheory.isStronglyMonotone_neg_gateauxGrad_of_strongConcaveOn`,
  `GameTheory.inner_sub_nonpos_of_isMaxOn_gateaux`,
  `GameTheory.isMaxOn_iff_gateaux_vi_of_concaveOn`,
  `GameTheory.existsUnique_isMaxOn_of_strongConcaveOn_gateaux`,
  `GameTheory.norm_sub_le_of_isMaxOn_strongConcaveOn_gateaux`: Gâteaux first-order variational
  characterization, existence/uniqueness, and `(1 / α)`-Lipschitz argmax stability for strongly
  concave functions.
- `GameTheory.planarCoerciveOp`, `GameTheory.planarAsymBilin`,
  `GameTheory.existsUnique_planarAsymBilin_closedBall_witness`,
  `GameTheory.planarQuadObjective`, `GameTheory.planarQuadObjective_closedBall_witness`:
  non-degenerate planar witnesses on the closed unit ball of `EuclideanSpace ℝ (Fin 2)`.

## References

* Eyal Neuman, Sturmius Tuschmann, *Stochastic Graphon Games with Interventions*,
  arXiv:2507.00561 (2025) (source licensed under CC BY 4.0).
-/

open scoped InnerProductSpace Topology
open Filter Set

namespace GameTheory

public section

section CoerciveBilinearVI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The bounded linear operator representing a bounded bilinear form `F : H →L[ℝ] H →L[ℝ] ℝ` on a
real Hilbert space via the Riesz representation theorem, satisfying
`⟪bilinRieszOp F u, v⟫_ℝ = F u v`. -/
noncomputable def bilinRieszOp [CompleteSpace H] (F : H →L[ℝ] H →L[ℝ] ℝ) : H →L[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap.comp F

/-- Definitional unfolding of `GameTheory.bilinRieszOp`. -/
theorem bilinRieszOp_def [CompleteSpace H] (F : H →L[ℝ] H →L[ℝ] ℝ) :
    bilinRieszOp F =
      (InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap.comp F := by
  rfl

/-- Defining inner-product identity for `GameTheory.bilinRieszOp`. -/
@[simp]
theorem inner_bilinRieszOp [CompleteSpace H] (F : H →L[ℝ] H →L[ℝ] ℝ) (u v : H) :
    ⟪bilinRieszOp F u, v⟫_ℝ = F u v := by
  rw [bilinRieszOp_def, ContinuousLinearMap.comp_apply]
  exact InnerProductSpace.toDual_symm_apply

/-- A coercive bounded bilinear form induces a strongly monotone affine operator
`u ↦ bilinRieszOp F u - r`. -/
theorem isStronglyMonotoneOperatorOn_bilinRieszOp_sub [CompleteSpace H]
    {F : H →L[ℝ] H →L[ℝ] ℝ} {α : ℝ}
    (hcoerc : ∀ v : H, α * ‖v‖ ^ 2 ≤ F v v) (V : Set H) (r : H) :
    IsStronglyMonotoneOperatorOn V α (fun u ↦ bilinRieszOp F u - r) := by
  rw [isStronglyMonotoneOperatorOn_iff]
  intro x _ y _
  have hsub : (bilinRieszOp F x - r) - (bilinRieszOp F y - r) = bilinRieszOp F (x - y) := by
    rw [sub_sub_sub_cancel_right, map_sub]
  rw [hsub, inner_bilinRieszOp]
  exact hcoerc (x - y)

/-- **Kinderlehrer–Stampacchia theorem** for coercive bounded bilinear forms: if `V` is a nonempty
closed convex subset of a real Hilbert space `H` and `F : H →L[ℝ] H →L[ℝ] ℝ` is `α`-coercive with
`0 < α`, then for every `r : H` there is a unique `u ∈ V` such that
`∀ v ∈ V, ⟪r, v - u⟫_ℝ ≤ F u (v - u)`. -/
theorem existsUnique_coercive_bilin_vi_sol [CompleteSpace H]
    {F : H →L[ℝ] H →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : H, α * ‖v‖ ^ 2 ≤ F v v)
    {V : Set H} (hVne : V.Nonempty) (hVcl : IsClosed V) (hVconv : Convex ℝ V)
    (r : H) :
    ∃! u : H, u ∈ V ∧ ∀ v ∈ V, ⟪r, v - u⟫_ℝ ≤ F u (v - u) := by
  set A : H →L[ℝ] H := bilinRieszOp F
  set G : H → H := fun u ↦ A u - r
  set L : ℝ := max α ‖A‖
  have hL : α ≤ L := le_max_left α ‖A‖
  have hstrong : IsStronglyMonotoneOperatorOn V α G :=
    isStronglyMonotoneOperatorOn_bilinRieszOp_sub hcoerc V r
  have hlip : ∀ x ∈ V, ∀ y ∈ V, ‖G x - G y‖ ≤ L * ‖x - y‖ := by
    intro x _ y _
    have hsub : G x - G y = A (x - y) := by
      simp only [G, sub_sub_sub_cancel_right, map_sub]
    rw [hsub]
    calc ‖A (x - y)‖
        ≤ ‖A‖ * ‖x - y‖ := A.le_opNorm (x - y)
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_right α ‖A‖) (norm_nonneg _)
  have hvi := existsUnique_isVariationalInequalitySol_of_stronglyMonotone
    hVne hVcl.isComplete hVconv hα hL hstrong hlip
  have hequiv : ∀ u : H,
      IsVariationalInequalitySol V G u ↔
        (u ∈ V ∧ ∀ v ∈ V, ⟪r, v - u⟫_ℝ ≤ F u (v - u)) := by
    intro u
    rw [isVariationalInequalitySol_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
    simp only [G, inner_sub_left, sub_nonneg, A, inner_bilinRieszOp]
  simpa only [hequiv] using hvi

/-- `(1 / α)`-Lipschitz sensitivity of solutions to a coercive bilinear variational inequality with
respect to the linear datum `r`. Only algebraic bilinearity and coercivity are required. -/
theorem norm_sub_le_of_coercive_bilin_vi_sol
    {F : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : H, α * ‖v‖ ^ 2 ≤ F v v)
    {V : Set H} {r₁ r₂ u₁ u₂ : H}
    (hu₁V : u₁ ∈ V) (hu₂V : u₂ ∈ V)
    (hsol₁ : ∀ v ∈ V, ⟪r₁, v - u₁⟫_ℝ ≤ F u₁ (v - u₁))
    (hsol₂ : ∀ v ∈ V, ⟪r₂, v - u₂⟫_ℝ ≤ F u₂ (v - u₂)) :
    ‖u₁ - u₂‖ ≤ (1 / α) * ‖r₁ - r₂‖ := by
  by_cases h : u₁ = u₂
  · subst h
    rw [sub_self, norm_zero]
    exact mul_nonneg (div_nonneg zero_le_one hα.le) (norm_nonneg _)
  · have hnorm_pos : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have h₁ : ⟪r₁, u₂ - u₁⟫_ℝ ≤ F u₁ (u₂ - u₁) := hsol₁ u₂ hu₂V
    have h₂ : ⟪r₂, u₁ - u₂⟫_ℝ ≤ F u₂ (u₁ - u₂) := hsol₂ u₁ hu₁V
    have h₁' : F u₁ (u₁ - u₂) ≤ ⟪r₁, u₁ - u₂⟫_ℝ := by
      have hneg : u₂ - u₁ = -(u₁ - u₂) := by abel
      rw [hneg, inner_neg_right, map_neg] at h₁
      linarith
    have hbilin : F (u₁ - u₂) (u₁ - u₂) = F u₁ (u₁ - u₂) - F u₂ (u₁ - u₂) := by
      rw [map_sub F u₁ u₂, LinearMap.sub_apply]
    have hinner : ⟪r₁ - r₂, u₁ - u₂⟫_ℝ = ⟪r₁, u₁ - u₂⟫_ℝ - ⟪r₂, u₁ - u₂⟫_ℝ :=
      inner_sub_left r₁ r₂ (u₁ - u₂)
    have hcs : ⟪r₁ - r₂, u₁ - u₂⟫_ℝ ≤ ‖r₁ - r₂‖ * ‖u₁ - u₂‖ :=
      real_inner_le_norm (r₁ - r₂) (u₁ - u₂)
    have hquad : α * ‖u₁ - u₂‖ ^ 2 ≤ ‖r₁ - r₂‖ * ‖u₁ - u₂‖ := by
      calc α * ‖u₁ - u₂‖ ^ 2
          ≤ F (u₁ - u₂) (u₁ - u₂) := hcoerc (u₁ - u₂)
        _ = F u₁ (u₁ - u₂) - F u₂ (u₁ - u₂) := hbilin
        _ ≤ ⟪r₁, u₁ - u₂⟫_ℝ - ⟪r₂, u₁ - u₂⟫_ℝ := by linarith
        _ = ⟪r₁ - r₂, u₁ - u₂⟫_ℝ := hinner.symm
        _ ≤ ‖r₁ - r₂‖ * ‖u₁ - u₂‖ := hcs
    have hlin : α * ‖u₁ - u₂‖ ≤ ‖r₁ - r₂‖ := by
      nlinarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hα]
    exact hlin

/-- The unique solution map `r ↦ u(r)` for the coercive bounded bilinear variational inequality
on a nonempty closed convex set `V` in a real Hilbert space. -/
noncomputable def coerciveBilinVISol [CompleteSpace H]
    (F : H →L[ℝ] H →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : H, α * ‖v‖ ^ 2 ≤ F v v)
    (V : Set H) (hVne : V.Nonempty) (hVcl : IsClosed V) (hVconv : Convex ℝ V)
    (r : H) : H :=
  (existsUnique_coercive_bilin_vi_sol hα hcoerc hVne hVcl hVconv r).choose

/-- Definitional unfolding of `GameTheory.coerciveBilinVISol`. -/
theorem coerciveBilinVISol_def [CompleteSpace H]
    (F : H →L[ℝ] H →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : H, α * ‖v‖ ^ 2 ≤ F v v)
    (V : Set H) (hVne : V.Nonempty) (hVcl : IsClosed V) (hVconv : Convex ℝ V)
    (r : H) :
    coerciveBilinVISol F hα hcoerc V hVne hVcl hVconv r =
      (existsUnique_coercive_bilin_vi_sol hα hcoerc hVne hVcl hVconv r).choose := by
  rfl

/-- The solution `coerciveBilinVISol` belongs to the constraint set `V`. -/
theorem coerciveBilinVISol_mem [CompleteSpace H]
    (F : H →L[ℝ] H →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : H, α * ‖v‖ ^ 2 ≤ F v v)
    (V : Set H) (hVne : V.Nonempty) (hVcl : IsClosed V) (hVconv : Convex ℝ V)
    (r : H) :
    coerciveBilinVISol F hα hcoerc V hVne hVcl hVconv r ∈ V :=
  (existsUnique_coercive_bilin_vi_sol hα hcoerc hVne hVcl hVconv r).choose_spec.1.1

/-- The solution `coerciveBilinVISol` satisfies the defining bilinear variational inequality. -/
theorem coerciveBilinVISol_vi [CompleteSpace H]
    (F : H →L[ℝ] H →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : H, α * ‖v‖ ^ 2 ≤ F v v)
    (V : Set H) (hVne : V.Nonempty) (hVcl : IsClosed V) (hVconv : Convex ℝ V)
    (r : H) {v : H} (hv : v ∈ V) :
    ⟪r, v - coerciveBilinVISol F hα hcoerc V hVne hVcl hVconv r⟫_ℝ ≤
      F (coerciveBilinVISol F hα hcoerc V hVne hVcl hVconv r)
        (v - coerciveBilinVISol F hα hcoerc V hVne hVcl hVconv r) :=
  (existsUnique_coercive_bilin_vi_sol hα hcoerc hVne hVcl hVconv r).choose_spec.1.2 v hv

/-- Uniqueness characterization of `GameTheory.coerciveBilinVISol`. -/
theorem eq_coerciveBilinVISol_iff [CompleteSpace H]
    (F : H →L[ℝ] H →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : H, α * ‖v‖ ^ 2 ≤ F v v)
    (V : Set H) (hVne : V.Nonempty) (hVcl : IsClosed V) (hVconv : Convex ℝ V)
    (r u : H) :
    u = coerciveBilinVISol F hα hcoerc V hVne hVcl hVconv r ↔
      u ∈ V ∧ ∀ v ∈ V, ⟪r, v - u⟫_ℝ ≤ F u (v - u) := by
  constructor
  · rintro rfl
    exact ⟨coerciveBilinVISol_mem F hα hcoerc V hVne hVcl hVconv r,
      fun _ hv ↦ coerciveBilinVISol_vi F hα hcoerc V hVne hVcl hVconv r hv⟩
  · intro hu
    exact (existsUnique_coercive_bilin_vi_sol hα hcoerc hVne hVcl hVconv r).choose_spec.2 u hu

/-- The coercive bilinear variational inequality solution operator `r ↦ u(r)` is
`(1 / α)`-Lipschitz. -/
theorem lipschitzWith_coerciveBilinVISol [CompleteSpace H]
    (F : H →L[ℝ] H →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : H, α * ‖v‖ ^ 2 ≤ F v v)
    (V : Set H) (hVne : V.Nonempty) (hVcl : IsClosed V) (hVconv : Convex ℝ V) :
    LipschitzWith (Real.toNNReal (1 / α))
      (coerciveBilinVISol F hα hcoerc V hVne hVcl hVconv) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro r₁ r₂
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (div_nonneg zero_le_one hα.le)]
  let Fₗ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ (F u).toLinearMap
      map_add' := fun u₁ u₂ ↦ by ext v; simp
      map_smul' := fun c u ↦ by ext v; simp }
  exact norm_sub_le_of_coercive_bilin_vi_sol (F := Fₗ) hα hcoerc
    (coerciveBilinVISol_mem F hα hcoerc V hVne hVcl hVconv r₁)
    (coerciveBilinVISol_mem F hα hcoerc V hVne hVcl hVconv r₂)
    (fun _ hv ↦ coerciveBilinVISol_vi F hα hcoerc V hVne hVcl hVconv r₁ hv)
    (fun _ hv ↦ coerciveBilinVISol_vi F hα hcoerc V hVne hVcl hVconv r₂ hv)

end CoerciveBilinearVI

section GateauxStrongConcavity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem hasGateauxDerivAt_half_mul_norm_sq (α : ℝ) (x : H) :
    HasGateauxDerivAt (fun y : H ↦ (α / 2) * ‖y‖ ^ 2) (innerSL ℝ (α • x)) x := by
  have hsq : HasFDerivAt (fun y : H ↦ ‖y‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x := by
    simpa [ContinuousLinearMap.comp_id] using (hasFDerivAt_id x).norm_sq
  have hmul : HasFDerivAt (fun y : H ↦ (α / 2) * ‖y‖ ^ 2)
      ((α / 2) • ((2 : ℕ) • innerSL ℝ x)) x :=
    hsq.const_mul (α / 2)
  have heq : (α / 2) • ((2 : ℕ) • innerSL ℝ x) = innerSL ℝ (α • x) := by
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      inner_smul_left, RCLike.conj_to_real]
    ring
  rw [heq] at hmul
  exact hmul.hasGateauxDerivAt

/-- On a convex set `C`, a Gâteaux-differentiable function `f` with gradient `g` is `α`-strongly
concave if and only if `-g` is `α`-strongly monotone on `C`. -/
theorem strongConcaveOn_iff_isStronglyMonotone_neg_gateauxGrad
    {C : Set H} {α : ℝ} {f : H → ℝ} {g : H → H}
    (hC : Convex ℝ C)
    (hder : ∀ x ∈ C, HasGateauxDerivAt f (innerSL ℝ (g x)) x) :
    StrongConcaveOn C α f ↔ IsStronglyMonotoneOperatorOn C α (fun x ↦ -g x) := by
  rw [strongConcaveOn_iff_convex]
  let φ : H → ℝ := fun x ↦ -(f x + (α / 2) * ‖x‖ ^ 2)
  have hnegφ : -φ = fun x ↦ f x + (α / 2) * ‖x‖ ^ 2 := by
    ext x
    simp [φ]
  have hconc_iff : ConcaveOn ℝ C (fun x ↦ f x + (α / 2) * ‖x‖ ^ 2) ↔ ConvexOn ℝ C φ :=
    ⟨fun h ↦ h.neg, fun h ↦ hnegφ ▸ h.neg⟩
  rw [hconc_iff]
  have hφ_der : ∀ x ∈ C,
      HasGateauxDerivWithinAt φ (innerSL ℝ (-g x - α • x)) C x := by
    intro x hx
    have h₁ : HasGateauxDerivAt (fun y ↦ f y + (α / 2) * ‖y‖ ^ 2)
        (innerSL ℝ (g x) + innerSL ℝ (α • x)) x :=
      (hder x hx).add (hasGateauxDerivAt_half_mul_norm_sq α x)
    have h₂ : HasGateauxDerivAt φ (-(innerSL ℝ (g x) + innerSL ℝ (α • x))) x := h₁.neg
    have heq : -(innerSL ℝ (g x) + innerSL ℝ (α • x)) = innerSL ℝ (-g x - α • x) := by
      ext v
      simp only [neg_apply, add_apply, innerSL_apply_apply, inner_sub_left, inner_neg_left]
      ring
    rw [heq] at h₂
    exact h₂.hasGateauxDerivWithinAt C
  have hmono := hC.convexOn_iff_forall_hasGateauxDerivWithinAt_monotone hφ_der
  rw [hmono, isStronglyMonotoneOperatorOn_iff]
  constructor
  · intro h x hx y hy
    have hxy := h y hy x hx
    simp only [sub_apply, innerSL_apply_apply] at hxy
    have hcalc : ⟪-g x - α • x, x - y⟫_ℝ - ⟪-g y - α • y, x - y⟫_ℝ =
        ⟪-g x - -g y, x - y⟫_ℝ - α * ‖x - y‖ ^ 2 := by
      rw [← inner_sub_left, show (-g x - α • x) - (-g y - α • y) =
        (-g x - -g y) - α • (x - y) by rw [smul_sub]; abel,
        inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    linarith
  · intro h x hx y hy
    simp only [sub_apply, innerSL_apply_apply]
    have hyx := h y hy x hx
    have hcalc : ⟪-g y - α • y, y - x⟫_ℝ - ⟪-g x - α • x, y - x⟫_ℝ =
        ⟪-g y - -g x, y - x⟫_ℝ - α * ‖y - x‖ ^ 2 := by
      rw [← inner_sub_left, show (-g y - α • y) - (-g x - α • x) =
        (-g y - -g x) - α • (y - x) by rw [smul_sub]; abel,
        inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    linarith

/-- If `f` is `α`-strongly concave on a convex set `C` and has Gâteaux gradient `g` on `C`, then
`-g` is an `α`-strongly monotone operator on `C`. -/
theorem isStronglyMonotone_neg_gateauxGrad_of_strongConcaveOn
    {C : Set H} {α : ℝ} {f : H → ℝ} {g : H → H}
    (hC : Convex ℝ C) (hf : StrongConcaveOn C α f)
    (hder : ∀ x ∈ C, HasGateauxDerivAt f (innerSL ℝ (g x)) x) :
    IsStronglyMonotoneOperatorOn C α (fun x ↦ -g x) :=
  (strongConcaveOn_iff_isStronglyMonotone_neg_gateauxGrad hC hder).mp hf

/-- Necessary first-order Gâteaux variational inequality at a maximizer on a convex set. -/
theorem inner_sub_nonpos_of_isMaxOn_gateaux
    {C : Set H} {f : H → ℝ} {u gu : H}
    (hC : Convex ℝ C) (hu : u ∈ C) (hmax : IsMaxOn f C u)
    (hder : HasGateauxDerivAt f (innerSL ℝ gu) u) :
    ∀ v ∈ C, ⟪gu, v - u⟫_ℝ ≤ 0 := by
  intro v hv
  have hline : HasLineDerivAt ℝ f ⟪gu, v - u⟫_ℝ u (v - u) := by
    simpa [innerSL_apply_apply] using (hasGateauxDerivAt_iff.mp hder) (v - u)
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (u + t • (v - u)) - f u))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gu, v - u⟫_ℝ) :=
    (hasLineDerivAt_iff_tendsto_slope_zero.mp hline).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (f (u + t • (v - u)) - f u) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hmem : u + t • (v - u) ∈ C := by
      have hcomb : (1 - t) • u + t • v = u + t • (v - u) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [← hcomb]
      exact hC hu hv (by linarith [ht.2]) ht.1.le (by ring)
    have hle : f (u + t • (v - u)) ≤ f u := hmax hmem
    rw [smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr hle)
  exact le_of_tendsto htend hev

/-- First-order Gâteaux variational inequality characterization of maximizers of a concave
function on a convex set. -/
theorem isMaxOn_iff_gateaux_vi_of_concaveOn
    {C : Set H} {f : H → ℝ} {u gu : H}
    (hC : Convex ℝ C) (hf : ConcaveOn ℝ C f) (hu : u ∈ C)
    (hder : HasGateauxDerivAt f (innerSL ℝ gu) u) :
    IsMaxOn f C u ↔ ∀ v ∈ C, ⟪gu, v - u⟫_ℝ ≤ 0 := by
  constructor
  · exact fun hmax ↦ inner_sub_nonpos_of_isMaxOn_gateaux hC hu hmax hder
  · intro hvi v hv
    have hline : HasLineDerivAt ℝ f ⟪gu, v - u⟫_ℝ u (v - u) := by
      simpa [innerSL_apply_apply] using (hasGateauxDerivAt_iff.mp hder) (v - u)
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (u + t • (v - u)) - f u))
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪gu, v - u⟫_ℝ) :=
      (hasLineDerivAt_iff_tendsto_slope_zero.mp hline).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        f v - f u ≤ t⁻¹ • (f (u + t • (v - u)) - f u) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have hcomb : (1 - t) • u + t • v = u + t • (v - u) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hconc := hf.2 hu hv (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
      rw [smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ ht.1]
      linarith
    have hdiff : f v - f u ≤ ⟪gu, v - u⟫_ℝ := ge_of_tendsto htend hev
    change f v ≤ f u
    linarith [hvi v hv]

/-- Existence and uniqueness of a maximizer of a globally `α`-strongly concave function with
continuous Gâteaux gradient on a nonempty closed convex subset of a real Hilbert space. -/
theorem existsUnique_isMaxOn_of_strongConcaveOn_gateaux [CompleteSpace H]
    {C : Set H} {α : ℝ} {f : H → ℝ} {g : H → H}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    (hα : 0 < α) (hf : StrongConcaveOn Set.univ α f)
    (hder : ∀ x : H, HasGateauxDerivAt f (innerSL ℝ (g x)) x)
    (hcont : Continuous g) :
    ∃! u : H, u ∈ C ∧ IsMaxOn f C u := by
  have hcontL : Continuous (fun x : H ↦ innerSL ℝ (g x)) :=
    (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).continuous.comp hcont
  have hfcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    have hfd : HasFDerivAt f (innerSL ℝ (g x)) x :=
      hasFDerivAt_of_hasGateauxDerivAt_of_continuousAt
        (Filter.Eventually.of_forall hder) hcontL.continuousAt
    exact hfd.continuousAt
  have hfC : StrongConcaveOn C α f := by
    rw [strongConcaveOn_iff_convex] at hf ⊢
    exact hf.subset (Set.subset_univ C) hCconv
  exact Optimization.existsUnique_isMaxOn_of_strongConcaveOn
    hCne hCcl hfcont.continuousOn hfC hα

/-- `(1 / α)`-Lipschitz sensitivity of constrained maximizers under Gâteaux gradient perturbations:
if `f₁` is `α`-strongly concave on `C` (`α > 0`) with Gâteaux gradient `g₁`, and `u₁, u₂ ∈ C`
maximize `f₁` and `f₂` respectively (with `f₂` Gâteaux differentiable at `u₂` with gradient
`g₂ u₂`), then `‖u₁ - u₂‖ ≤ (1 / α) * ‖g₁ u₂ - g₂ u₂‖`. -/
theorem norm_sub_le_of_isMaxOn_strongConcaveOn_gateaux
    {C : Set H} {α : ℝ} {f₁ f₂ : H → ℝ} {g₁ g₂ : H → H} {u₁ u₂ : H}
    (hC : Convex ℝ C) (hα : 0 < α) (hf₁ : StrongConcaveOn C α f₁)
    (hder₁ : ∀ x ∈ C, HasGateauxDerivAt f₁ (innerSL ℝ (g₁ x)) x)
    (hder₂ : HasGateauxDerivAt f₂ (innerSL ℝ (g₂ u₂)) u₂)
    (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C)
    (hmax₁ : IsMaxOn f₁ C u₁) (hmax₂ : IsMaxOn f₂ C u₂) :
    ‖u₁ - u₂‖ ≤ (1 / α) * ‖g₁ u₂ - g₂ u₂‖ := by
  have hvi₁ : IsVariationalInequalitySol C (fun x ↦ -g₁ x) u₁ := by
    rw [isVariationalInequalitySol_iff]
    refine ⟨hu₁, fun v hv ↦ ?_⟩
    have hle := inner_sub_nonpos_of_isMaxOn_gateaux hC hu₁ hmax₁ (hder₁ u₁ hu₁) v hv
    rw [inner_neg_left, neg_nonneg]
    exact hle
  have hvi₂ : IsVariationalInequalitySol C (fun x ↦ -g₂ x) u₂ := by
    rw [isVariationalInequalitySol_iff]
    refine ⟨hu₂, fun v hv ↦ ?_⟩
    have hle := inner_sub_nonpos_of_isMaxOn_gateaux hC hu₂ hmax₂ hder₂ v hv
    rw [inner_neg_left, neg_nonneg]
    exact hle
  have hbound := norm_sub_le_of_isVariationalInequalitySol_of_stronglyMonotone
    hα hvi₁ hvi₂ (isStronglyMonotone_neg_gateauxGrad_of_strongConcaveOn hC hf₁ hder₁)
  have hdiff : -g₁ u₂ - -g₂ u₂ = -(g₁ u₂ - g₂ u₂) := by abel
  rw [hdiff, norm_neg, div_eq_inv_mul, ← one_div] at hbound
  exact hbound

end GateauxStrongConcavity

section PlanarWitnesses

/-- The bounded linear operator `x ↦ x + planarSkew x` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCoerciveOp :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x + planarSkew x
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;>
          simp [planarSkew_apply_zero, planarSkew_apply_one] <;> ring
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;>
          simp [planarSkew_apply_zero, planarSkew_apply_one] }

/-- Definitional application of `GameTheory.planarCoerciveOp`. -/
@[simp]
theorem planarCoerciveOp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarCoerciveOp x = x + planarSkew x := by
  rfl

/-- An asymmetric `1`-coercive bounded bilinear form on `EuclideanSpace ℝ (Fin 2)`:
`planarAsymBilin u v = ⟪u + planarSkew u, v⟫_ℝ`. -/
noncomputable def planarAsymBilin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp planarCoerciveOp

/-- Definitional unfolding of `GameTheory.planarAsymBilin`. -/
theorem planarAsymBilin_def :
    planarAsymBilin =
      (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp planarCoerciveOp := by
  rfl

/-- Evaluation formula for `GameTheory.planarAsymBilin`. -/
@[simp]
theorem planarAsymBilin_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    planarAsymBilin u v = ⟪u + planarSkew u, v⟫_ℝ := by
  rfl

/-- `planarAsymBilin` is `1`-coercive: `1 * ‖v‖ ^ 2 ≤ planarAsymBilin v v`. -/
theorem planarAsymBilin_coercive (v : EuclideanSpace ℝ (Fin 2)) :
    (1 : ℝ) * ‖v‖ ^ 2 ≤ planarAsymBilin v v := by
  have hskew : ⟪planarSkew v, v⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [planarSkew_apply_zero, planarSkew_apply_one]
    ring
  rw [planarAsymBilin_apply, inner_add_left, hskew, add_zero, one_mul,
    real_inner_self_eq_norm_sq]

/-- `planarAsymBilin` is genuinely asymmetric:
`planarAsymBilin e₀ e₁ ≠ planarAsymBilin e₁ e₀`. -/
theorem planarAsymBilin_not_symmetric :
    planarAsymBilin (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) ≠
      planarAsymBilin (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
  simp only [planarAsymBilin_apply, PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply,
    planarSkew_apply_zero, planarSkew_apply_one, EuclideanSpace.single, PiLp.single_apply]
  norm_num

/-- Non-degenerate Kinderlehrer–Stampacchia witness on the closed unit ball in
`EuclideanSpace ℝ (Fin 2)` for the asymmetric `1`-coercive bilinear form `planarAsymBilin`. -/
theorem existsUnique_planarAsymBilin_closedBall_witness (r : EuclideanSpace ℝ (Fin 2)) :
    ∃! u : EuclideanSpace ℝ (Fin 2),
      u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ⟪r, v - u⟫_ℝ ≤ planarAsymBilin u (v - u) :=
  existsUnique_coercive_bilin_vi_sol
    (α := 1) one_pos planarAsymBilin_coercive
    (Metric.nonempty_closedBall.mpr zero_le_one)
    Metric.isClosed_closedBall
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    r

/-- The planar strongly concave quadratic family `x ↦ -‖x‖ ^ 2 + ⟪r, x⟫_ℝ` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarQuadObjective (r x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -‖x‖ ^ 2 + ⟪r, x⟫_ℝ

/-- Definitional unfolding of `GameTheory.planarQuadObjective`. -/
theorem planarQuadObjective_def (r : EuclideanSpace ℝ (Fin 2)) :
    planarQuadObjective r = fun x ↦ -‖x‖ ^ 2 + ⟪r, x⟫_ℝ := by
  rfl

/-- Pointwise evaluation of `GameTheory.planarQuadObjective`. -/
@[simp]
theorem planarQuadObjective_apply (r x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadObjective r x = -‖x‖ ^ 2 + ⟪r, x⟫_ℝ := by
  rfl

/-- `planarQuadObjective r` is `2`-strongly concave on `Set.univ`. -/
theorem strongConcaveOn_planarQuadObjective (r : EuclideanSpace ℝ (Fin 2)) :
    StrongConcaveOn Set.univ (2 : ℝ) (planarQuadObjective r) := by
  rw [strongConcaveOn_iff_convex]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      planarQuadObjective r x + ((2 : ℝ) / 2) * ‖x‖ ^ 2) = fun x ↦ ⟪r, x⟫_ℝ := by
    ext x
    simp only [planarQuadObjective_apply]
    ring
  rw [hfun]
  exact (innerSL ℝ r).toLinearMap.concaveOn convex_univ

/-- Gâteaux differentiability of `planarQuadObjective r` with gradient `x ↦ r - 2 • x`. -/
theorem hasGateauxDerivAt_planarQuadObjective (r x : EuclideanSpace ℝ (Fin 2)) :
    HasGateauxDerivAt (planarQuadObjective r) (innerSL ℝ (r - (2 : ℝ) • x)) x := by
  have hsq0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x := by
    simpa [ContinuousLinearMap.comp_id] using (hasFDerivAt_id x).norm_sq
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -‖y‖ ^ 2)
      (-((2 : ℕ) • innerSL ℝ x)) x :=
    hsq0.neg
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪r, y⟫_ℝ)
      (innerSL ℝ r) x :=
    (innerSL ℝ r).hasFDerivAt
  have hsum : HasFDerivAt (planarQuadObjective r)
      (-((2 : ℕ) • innerSL ℝ x) + innerSL ℝ r) x :=
    hsq.add hlin
  have heq : -((2 : ℕ) • innerSL ℝ x) + innerSL ℝ r =
      innerSL ℝ (r - (2 : ℝ) • x) := by
    ext v
    simp only [add_apply, neg_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
      Nat.cast_ofNat, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    ring
  rw [heq] at hsum
  exact hsum.hasGateauxDerivAt

/-- Non-degenerate Gâteaux strongly concave maximization witness on the closed unit ball of
`EuclideanSpace ℝ (Fin 2)`: unique existence for every linear tilt `r`, exact interior maximizer
`(1 / 2 : ℝ) • r` when `‖r‖ ≤ 2`, and sharp attainment of the `1 / α = 1 / 2` Lipschitz bound. -/
theorem planarQuadObjective_closedBall_witness
    (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) (hr₁ : ‖r₁‖ ≤ 2) (hr₂ : ‖r₂‖ ≤ 2) :
    (∃! u : EuclideanSpace ℝ (Fin 2),
      u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      IsMaxOn (planarQuadObjective r₁) (Metric.closedBall 0 1) u) ∧
    IsMaxOn (planarQuadObjective r₁) (Metric.closedBall 0 1) ((1 / 2 : ℝ) • r₁) ∧
    IsMaxOn (planarQuadObjective r₂) (Metric.closedBall 0 1) ((1 / 2 : ℝ) • r₂) ∧
    ‖(1 / 2 : ℝ) • r₁ - (1 / 2 : ℝ) • r₂‖ = (1 / 2 : ℝ) * ‖r₁ - r₂‖ := by
  have hconv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    convex_closedBall 0 1
  have hmax : ∀ r : EuclideanSpace ℝ (Fin 2), ‖r‖ ≤ 2 →
      IsMaxOn (planarQuadObjective r) (Metric.closedBall 0 1) ((1 / 2 : ℝ) • r) := by
    intro r hr
    have hmem : (1 / 2 : ℝ) • r ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith
    have hconc : ConcaveOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (planarQuadObjective r) :=
      (strongConcaveOn_zero.mp
        ((strongConcaveOn_planarQuadObjective r).mono (by positivity))).subset
        (Set.subset_univ _) hconv
    rw [isMaxOn_iff_gateaux_vi_of_concaveOn hconv hconc hmem
      (hasGateauxDerivAt_planarQuadObjective r ((1 / 2 : ℝ) • r))]
    intro v _
    have hzero : r - (2 : ℝ) • ((1 / 2 : ℝ) • r) = 0 := by
      rw [smul_smul]
      norm_num
    rw [hzero, inner_zero_left]
  refine ⟨?_, hmax r₁ hr₁, hmax r₂ hr₂, ?_⟩
  · exact existsUnique_isMaxOn_of_strongConcaveOn_gateaux
      (Metric.nonempty_closedBall.mpr zero_le_one)
      Metric.isClosed_closedBall
      hconv
      (by positivity)
      (strongConcaveOn_planarQuadObjective r₁)
      (hasGateauxDerivAt_planarQuadObjective r₁)
      (continuous_const.sub (continuous_id.const_smul (2 : ℝ)))
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]

end PlanarWitnesses

end

end GameTheory
