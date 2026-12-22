/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Optimization.NaturalGradient.FenchelMirror
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.Subdifferential.Basic

/-!
# Open-Domain Convex Conjugates, Bregman Divergences, and Derivative Homeomorphisms

Foundational scalar convex analysis on open real domains, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- Extended-real domain restriction `Optimization.phiExt` and open-domain Legendre–Fenchel
  conjugate `Optimization.convexConj` via `TauCeti.fenchelConjugate`, together with extended-real
  and real-valued Fenchel–Young inequalities.
- Scalar Bregman divergence `Optimization.scalarBregmanDiv` instantiated from
  `Optimization.bregmanDiv`, together with first-order tangent bounds, nonnegativity, and strict
  positivity on open real domains.
- The standing contract-setting predicate `Optimization.IsContractSetting` on `(A, U, Θ, φ)` with
  open domain `A ⊆ ℝ`, positive type set `Θ ⊆ (0, ∞)`, dual domain `U ∈ {ℝ, (0, ∞)}`, and strictly
  convex differentiable potential `φ` with `deriv φ '' A = U`.
- Monotonicity, continuity, and bundled homeomorphism
  `Optimization.IsContractSetting.derivHomeomorph` between `A` and `U` via the inverse derivative
  `Optimization.derivInv`.
- Exact conjugate evaluation formulas, the conjugate-increment Bregman identity, monotonicity of
  the real-valued conjugate on nonnegative domains, first-order vanishing of Bregman quotients, and
  canonical quadratic and exponential witnesses.

## Main declarations

- `Optimization.phiExt`, `Optimization.phiExt_def`, `Optimization.phiExt_of_mem`,
  `Optimization.phiExt_of_notMem`, `Optimization.phiExt_ne_bot`: extended-real restriction by `⊤`
  outside `A ⊆ ℝ`.
- `Optimization.convexConj`, `Optimization.convexConj_def`, `Optimization.convexConj_apply`,
  `Optimization.fenchelYoung_le`, `Optimization.mul_le_add_toReal_convexConj`: Legendre–Fenchel
  conjugate on `A ⊆ ℝ` via `TauCeti.fenchelConjugate` and Fenchel–Young inequalities.
- `Optimization.scalarBregmanDiv`, `Optimization.scalarBregmanDiv_def`,
  `Optimization.scalarBregmanDiv_self`, `Optimization.scalarBregmanDiv_eq_of_differentiableAt`,
  `Optimization.add_deriv_mul_sub_le_of_convexOn`,
  `Optimization.add_deriv_mul_sub_lt_of_strictConvexOn`,
  `Optimization.scalarBregmanDiv_nonneg_of_convexOn`,
  `Optimization.scalarBregmanDiv_pos_of_strictConvexOn`: scalar Bregman divergence, first-order
  tangent lower bounds, and positivity on open real domains.
- `Optimization.IsContractSetting`, `Optimization.isContractSetting_def`,
  `Optimization.isContractSetting_iff`, `Optimization.derivInv`, `Optimization.derivInv_def`:
  structural assumptions on `(A, U, Θ, φ)` and inverse derivative `(φ')⁻¹`.
- `Optimization.IsContractSetting.convex_A`, `Optimization.IsContractSetting.ordConnected_A`,
  `Optimization.IsContractSetting.isOpen_U`, `Optimization.IsContractSetting.ordConnected_U`,
  `Optimization.IsContractSetting.one_mem_U`, `Optimization.IsContractSetting.nonempty_U`,
  `Optimization.IsContractSetting.nonempty_A`,
  `Optimization.IsContractSetting.differentiableAt_phi`,
  `Optimization.IsContractSetting.strictMonoOn_deriv`,
  `Optimization.IsContractSetting.injOn_deriv`, `Optimization.IsContractSetting.deriv_mem_U`,
  `Optimization.IsContractSetting.div_mem_U`, `Optimization.IsContractSetting.derivInv_mem_A`,
  `Optimization.IsContractSetting.deriv_derivInv`, `Optimization.IsContractSetting.derivInv_deriv`,
  `Optimization.IsContractSetting.strictMonoOn_derivInv`,
  `Optimization.IsContractSetting.derivInv_lt_derivInv_iff`,
  `Optimization.IsContractSetting.derivInv_le_derivInv_iff`,
  `Optimization.IsContractSetting.continuousOn_deriv`,
  `Optimization.IsContractSetting.continuousOn_derivInv`,
  `Optimization.IsContractSetting.derivHomeomorph`,
  `Optimization.IsContractSetting.derivHomeomorph_apply`,
  `Optimization.IsContractSetting.derivHomeomorph_symm_apply`: regularity, strict monotonicity, and
  homeomorphism `A ≃ₜ U`.
- `Optimization.IsContractSetting.convexConj_deriv`,
  `Optimization.IsContractSetting.convexConj_eq_of_mem`,
  `Optimization.IsContractSetting.convexConj_ne_top`,
  `Optimization.IsContractSetting.convexConj_ne_bot`,
  `Optimization.IsContractSetting.coe_toReal_convexConj`,
  `Optimization.IsContractSetting.toReal_convexConj_eq`,
  `Optimization.IsContractSetting.toReal_convexConj_deriv`,
  `Optimization.IsContractSetting.toReal_convexConj_sub_eq_scalarBregmanDiv`,
  `Optimization.IsContractSetting.mul_sub_le_toReal_convexConj_sub`,
  `Optimization.IsContractSetting.monotoneOn_toReal_convexConj_of_nonneg`,
  `Optimization.IsContractSetting.tendsto_scalarBregmanDiv_div_sub_zero`,
  `Optimization.IsContractSetting.tendsto_scalarBregmanDiv_symm_div_sub_zero`: conjugate
  evaluation, Bregman increment bridge, monotonicity, and first-order quotient limits.
- `Optimization.isContractSetting_halfSq_pos`, `Optimization.isContractSetting_halfSq_univ`,
  `Optimization.isContractSetting_exp`: canonical quadratic and exponential witnesses.

## References

* Munther A. Dahleh, Thibaut Horel, M. Umar B. Niazi, *Mitigating Information Asymmetry in
  Two-Stage Contracts with Non-Myopic Agents*, arXiv:2406.12648 (2024) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Extended-real restriction, convex conjugate, and scalar Bregman divergence -/

/-- Extended-real extension of `φ : ℝ → ℝ` by `⊤` outside `A ⊆ ℝ`. -/
def phiExt (A : Set ℝ) (φ : ℝ → ℝ) (a : ℝ) : EReal :=
  by classical exact if a ∈ A then (φ a : EReal) else ⊤

/-- Unfolding identity for `phiExt`. -/
theorem phiExt_def (A : Set ℝ) (φ : ℝ → ℝ) (a : ℝ) [DecidablePred (· ∈ A)] :
    phiExt A φ a = if a ∈ A then (φ a : EReal) else ⊤ := by
  classical
  simp only [phiExt]
  congr!

/-- On `A`, `phiExt A φ` agrees with the coercion of `φ`. -/
@[simp, grind =]
theorem phiExt_of_mem {A : Set ℝ} (φ : ℝ → ℝ) {a : ℝ} (ha : a ∈ A) :
    phiExt A φ a = (φ a : EReal) := by
  classical
  simp [phiExt, ha]

/-- Outside `A`, `phiExt A φ` takes the value `⊤`. -/
@[simp, grind =]
theorem phiExt_of_notMem {A : Set ℝ} (φ : ℝ → ℝ) {a : ℝ} (ha : a ∉ A) :
    phiExt A φ a = ⊤ := by
  classical
  simp [phiExt, ha]

/-- The extended-real restriction `phiExt A φ` never takes the value `⊥`. -/
@[simp]
theorem phiExt_ne_bot (A : Set ℝ) (φ : ℝ → ℝ) (a : ℝ) : phiExt A φ a ≠ ⊥ := by
  classical
  by_cases ha : a ∈ A <;> simp [ha]

/-- The convex conjugate (Legendre–Fenchel transform) of `φ` restricted to `A ⊆ ℝ`,
`φ⋆(u) = sup_{a ∈ A} [u * a - φ(a)]`, defined via `TauCeti.fenchelConjugate`. -/
def convexConj (A : Set ℝ) (φ : ℝ → ℝ) (u : ℝ) : EReal :=
  TauCeti.fenchelConjugate (innerₗ ℝ) (phiExt A φ) u

/-- Definitional identity for `convexConj`. -/
theorem convexConj_def (A : Set ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    convexConj A φ u = TauCeti.fenchelConjugate (innerₗ ℝ) (phiExt A φ) u := by
  rfl

/-- Supremum formula for `convexConj A φ u`. -/
theorem convexConj_apply (A : Set ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    convexConj A φ u = ⨆ a : ℝ, ((u * a : ℝ) : EReal) - phiExt A φ a := by
  simp [convexConj, TauCeti.fenchelConjugate_apply, RCLike.inner_apply]

/-- Fenchel–Young inequality on `A`: for every `a ∈ A` and `u : ℝ`,
`u * a ≤ φ a + convexConj A φ u` in `EReal`. -/
theorem fenchelYoung_le {A : Set ℝ} (φ : ℝ → ℝ) {a : ℝ} (ha : a ∈ A) (u : ℝ) :
    ((u * a : ℝ) : EReal) ≤ (φ a : EReal) + convexConj A φ u := by
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (phiExt A φ) a u
  simp only [innerₗ_apply_apply, RCLike.inner_apply, phiExt_of_mem φ ha] at hsub
  rw [add_comm]
  exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 hsub

/-- Real-valued Fenchel–Young inequality whenever `convexConj A φ u ≠ ⊤`. -/
theorem mul_le_add_toReal_convexConj {A : Set ℝ} (φ : ℝ → ℝ) {a : ℝ} (ha : a ∈ A) {u : ℝ}
    (hu : convexConj A φ u ≠ ⊤) :
    u * a ≤ φ a + (convexConj A φ u).toReal := by
  have hle := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ ℝ) (f := phiExt A φ)
    (x := a) (y := u) (by simp [ha]) hu
  simpa [convexConj_def, innerₗ_apply_apply, RCLike.inner_apply, ha] using hle

/-- Scalar Bregman divergence `D_φ(x, y) = φ x - φ y - fderiv ℝ φ y (x - y)` on `ℝ`, instantiated
from `Optimization.bregmanDiv` via the evaluation pairing and Fréchet derivative `fderiv ℝ φ`. -/
def scalarBregmanDiv (φ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  Optimization.bregmanDiv (ContinuousLinearMap.id ℝ (ℝ →L[ℝ] ℝ)).flip φ (fderiv ℝ φ) x y

/-- Unfolding identity for `scalarBregmanDiv`. -/
theorem scalarBregmanDiv_def (φ : ℝ → ℝ) (x y : ℝ) :
    scalarBregmanDiv φ x y = φ x - φ y - fderiv ℝ φ y (x - y) := by
  simp only [scalarBregmanDiv, Optimization.bregmanDiv_def, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply]

/-- The scalar Bregman divergence vanishes on the diagonal. -/
@[simp, grind =]
theorem scalarBregmanDiv_self (φ : ℝ → ℝ) (x : ℝ) :
    scalarBregmanDiv φ x x = 0 :=
  Optimization.bregmanDiv_self (ContinuousLinearMap.id ℝ (ℝ →L[ℝ] ℝ)).flip φ (fderiv ℝ φ) x

/-- Explicit scalar derivative formula for `scalarBregmanDiv φ x y` when `φ` is differentiable
at `y`. -/
theorem scalarBregmanDiv_eq_of_differentiableAt {φ : ℝ → ℝ} {y : ℝ}
    (hy : DifferentiableAt ℝ φ y) (x : ℝ) :
    scalarBregmanDiv φ x y = φ x - φ y - deriv φ y * (x - y) := by
  rw [scalarBregmanDiv_def, hy.hasDerivAt.hasFDerivAt.fderiv]
  simp [mul_comm]

/-- First-order tangent lower bound for a convex differentiable function on an open set `A ⊆ ℝ`. -/
theorem add_deriv_mul_sub_le_of_convexOn {A : Set ℝ} (hA : IsOpen A) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ A φ) (hdiff : DifferentiableOn ℝ φ A) {x y : ℝ}
    (hx : x ∈ A) (hy : y ∈ A) :
    φ y + deriv φ y * (x - y) ≤ φ x := by
  have hdy : DifferentiableAt ℝ φ y := (hdiff y hy).differentiableAt (hA.mem_nhds hy)
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hsl : deriv φ y ≤ slope φ y x :=
      hconv.le_slope_of_hasDerivWithinAt hy hx hyx hdy.hasDerivAt.hasDerivWithinAt
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hyx)] at hsl
    linarith
  · simp
  · have hsl : slope φ x y ≤ deriv φ y :=
      hconv.slope_le_of_hasDerivWithinAt hx hy hxy hdy.hasDerivAt.hasDerivWithinAt
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hxy)] at hsl
    linarith

/-- Strict first-order tangent lower bound for a strictly convex differentiable function on an
open set `A ⊆ ℝ`. -/
theorem add_deriv_mul_sub_lt_of_strictConvexOn {A : Set ℝ} (hA : IsOpen A) {φ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ A φ) (hdiff : DifferentiableOn ℝ φ A) {x y : ℝ}
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    φ y + deriv φ y * (x - y) < φ x := by
  have hdy : DifferentiableAt ℝ φ y := (hdiff y hy).differentiableAt (hA.mem_nhds hy)
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hsl : slope φ x y < deriv φ y :=
      hconv.slope_lt_deriv hx hy hxy hdy
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hxy)] at hsl
    linarith
  · have hsl : deriv φ y < slope φ y x :=
      hconv.deriv_lt_slope hy hx hyx hdy
    rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hyx)] at hsl
    linarith

/-- Nonnegativity of `scalarBregmanDiv φ x y` on an open set `A ⊆ ℝ` where `φ` is convex and
differentiable. -/
theorem scalarBregmanDiv_nonneg_of_convexOn {A : Set ℝ} (hA : IsOpen A) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ A φ) (hdiff : DifferentiableOn ℝ φ A) {x y : ℝ}
    (hx : x ∈ A) (hy : y ∈ A) :
    0 ≤ scalarBregmanDiv φ x y := by
  have hdy : DifferentiableAt ℝ φ y := (hdiff y hy).differentiableAt (hA.mem_nhds hy)
  rw [scalarBregmanDiv_eq_of_differentiableAt hdy]
  linarith [add_deriv_mul_sub_le_of_convexOn hA hconv hdiff hx hy]

/-- Strict positivity of `scalarBregmanDiv φ x y` for `x ≠ y` when `φ` is strictly convex and
differentiable on an open set `A ⊆ ℝ`. -/
theorem scalarBregmanDiv_pos_of_strictConvexOn {A : Set ℝ} (hA : IsOpen A) {φ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ A φ) (hdiff : DifferentiableOn ℝ φ A) {x y : ℝ}
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    0 < scalarBregmanDiv φ x y := by
  have hdy : DifferentiableAt ℝ φ y := (hdiff y hy).differentiableAt (hA.mem_nhds hy)
  rw [scalarBregmanDiv_eq_of_differentiableAt hdy]
  linarith [add_deriv_mul_sub_lt_of_strictConvexOn hA hconv hdiff hx hy hne]

/-! ### Standing structural assumptions and derivative homeomorphism -/

/-- Standing structural assumptions on action spaces `A, U ⊆ ℝ`, type space `Θ ⊆ ℝ`, and convex
potential `φ`: `A` is open, `Θ ⊆ (0, ∞)`, `U ∈ {ℝ, (0, ∞)}`, and `φ` is differentiable and strictly
convex on `A` with `deriv φ '' A = U`. -/
structure IsContractSetting (A U Θ : Set ℝ) (φ : ℝ → ℝ) : Prop where
  /-- The primal domain `A` is open in `ℝ`. -/
  isOpen_A : IsOpen A
  /-- Every type parameter in `Θ` is strictly positive. -/
  theta_pos : Θ ⊆ Set.Ioi 0
  /-- The dual domain `U` is either all of `ℝ` or the positive ray `(0, ∞)`. -/
  u_cases : U = Set.univ ∨ U = Set.Ioi 0
  /-- The potential `φ` is differentiable on `A`. -/
  diff_phi : DifferentiableOn ℝ φ A
  /-- The potential `φ` is strictly convex on `A`. -/
  strictConvex_phi : StrictConvexOn ℝ A φ
  /-- The derivative `deriv φ` maps `A` onto `U`. -/
  deriv_image : deriv φ '' A = U

/-- Unfolding characterization of `IsContractSetting`. -/
theorem isContractSetting_def (A U Θ : Set ℝ) (φ : ℝ → ℝ) :
    IsContractSetting A U Θ φ ↔
      IsOpen A ∧ Θ ⊆ Set.Ioi 0 ∧ (U = Set.univ ∨ U = Set.Ioi 0) ∧
        DifferentiableOn ℝ φ A ∧ StrictConvexOn ℝ A φ ∧ deriv φ '' A = U :=
  ⟨fun h ↦ ⟨h.isOpen_A, h.theta_pos, h.u_cases, h.diff_phi, h.strictConvex_phi, h.deriv_image⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- `simp`/`grind` characterization of `IsContractSetting`. -/
@[simp, grind =]
theorem isContractSetting_iff (A U Θ : Set ℝ) (φ : ℝ → ℝ) :
    IsContractSetting A U Θ φ ↔
      IsOpen A ∧ Θ ⊆ Set.Ioi 0 ∧ (U = Set.univ ∨ U = Set.Ioi 0) ∧
        DifferentiableOn ℝ φ A ∧ StrictConvexOn ℝ A φ ∧ deriv φ '' A = U :=
  isContractSetting_def A U Θ φ

/-- Inverse of `deriv φ` on `A`, mapping `U` onto `A`. -/
def derivInv (A : Set ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  by classical exact Function.invFunOn (deriv φ) A u

/-- Definitional identity for `derivInv`. -/
theorem derivInv_def (A : Set ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    derivInv A φ u = by classical exact Function.invFunOn (deriv φ) A u := by
  rfl

namespace IsContractSetting

/-- The primal domain `A` is convex. -/
theorem convex_A {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    Convex ℝ A :=
  h.strictConvex_phi.1

/-- The primal domain `A` is order-connected (an interval). -/
theorem ordConnected_A {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    A.OrdConnected :=
  h.convex_A.ordConnected

/-- The dual domain `U` is open in `ℝ`. -/
theorem isOpen_U {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    IsOpen U := by
  rcases h.u_cases with rfl | rfl
  · exact isOpen_univ
  · exact isOpen_Ioi

/-- The dual domain `U` is order-connected. -/
theorem ordConnected_U {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    U.OrdConnected := by
  rcases h.u_cases with rfl | rfl
  · exact Set.ordConnected_univ
  · exact Set.ordConnected_Ioi

/-- The unit scalar `1` belongs to `U`. -/
theorem one_mem_U {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    (1 : ℝ) ∈ U := by
  rcases h.u_cases with rfl | rfl
  · trivial
  · exact zero_lt_one

/-- The dual domain `U` is nonempty. -/
theorem nonempty_U {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    U.Nonempty :=
  ⟨1, h.one_mem_U⟩

/-- The primal domain `A` is nonempty. -/
theorem nonempty_A {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    A.Nonempty := by
  obtain ⟨a, ha, _⟩ := h.deriv_image.symm.subset h.one_mem_U
  exact ⟨a, ha⟩

/-- The potential `φ` is differentiable at every point of `A`. -/
theorem differentiableAt_phi {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {a : ℝ} (ha : a ∈ A) : DifferentiableAt ℝ φ a :=
  (h.diff_phi a ha).differentiableAt (h.isOpen_A.mem_nhds ha)

/-- The derivative `deriv φ` is strictly increasing on `A`. -/
theorem strictMonoOn_deriv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    StrictMonoOn (deriv φ) A :=
  h.strictConvex_phi.strictMonoOn_deriv fun _ ha ↦ h.differentiableAt_phi ha

/-- The derivative `deriv φ` is injective on `A`. -/
theorem injOn_deriv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    InjOn (deriv φ) A :=
  h.strictMonoOn_deriv.injOn

/-- The derivative `deriv φ a` belongs to `U` for every `a ∈ A`. -/
theorem deriv_mem_U {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {a : ℝ} (ha : a ∈ A) : deriv φ a ∈ U :=
  h.deriv_image ▸ mem_image_of_mem (deriv φ) ha

/-- The dual domain `U` is closed under division by positive type parameters `θ ∈ Θ`. -/
theorem div_mem_U {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u θ : ℝ} (hu : u ∈ U) (hθ : θ ∈ Θ) : u / θ ∈ U := by
  have hθpos : 0 < θ := h.theta_pos hθ
  rcases h.u_cases with rfl | rfl
  · trivial
  · exact div_pos hu hθpos

/-- For `u ∈ U`, the inverse derivative `derivInv A φ u` lies in `A`. -/
theorem derivInv_mem_A {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u : ℝ} (hu : u ∈ U) : derivInv A φ u ∈ A := by
  classical
  exact Function.invFunOn_mem (h.deriv_image.symm.subset hu)

/-- Right-inverse identity `deriv φ (derivInv A φ u) = u` on `U`. -/
theorem deriv_derivInv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u : ℝ} (hu : u ∈ U) : deriv φ (derivInv A φ u) = u := by
  classical
  exact Function.invFunOn_eq (h.deriv_image.symm.subset hu)

/-- Left-inverse identity `derivInv A φ (deriv φ a) = a` on `A`. -/
theorem derivInv_deriv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {a : ℝ} (ha : a ∈ A) : derivInv A φ (deriv φ a) = a := by
  classical
  exact h.injOn_deriv (h.derivInv_mem_A (h.deriv_mem_U ha)) ha
    (h.deriv_derivInv (h.deriv_mem_U ha))

/-- The inverse derivative `derivInv A φ` is strictly increasing on `U`. -/
theorem strictMonoOn_derivInv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    StrictMonoOn (derivInv A φ) U := by
  intro u₁ hu₁ u₂ hu₂ hlt
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have h1 := h.deriv_derivInv hu₁
    have h2 := h.deriv_derivInv hu₂
    rw [heq] at h2
    linarith
  · have hmono := h.strictMonoOn_deriv (h.derivInv_mem_A hu₂) (h.derivInv_mem_A hu₁) hgt
    rw [h.deriv_derivInv hu₂, h.deriv_derivInv hu₁] at hmono
    linarith

/-- Strict order equivalence for `derivInv A φ` on `U`. -/
theorem derivInv_lt_derivInv_iff {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    derivInv A φ u₁ < derivInv A φ u₂ ↔ u₁ < u₂ :=
  h.strictMonoOn_derivInv.lt_iff_lt hu₁ hu₂

/-- Non-strict order equivalence for `derivInv A φ` on `U`. -/
theorem derivInv_le_derivInv_iff {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    derivInv A φ u₁ ≤ derivInv A φ u₂ ↔ u₁ ≤ u₂ :=
  h.strictMonoOn_derivInv.le_iff_le hu₁ hu₂

/-- Continuity of `deriv φ` on `A`. -/
theorem continuousOn_deriv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    ContinuousOn (deriv φ) A := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 h.isOpen_U (deriv φ x) (h.deriv_mem_U hx)
  set η := min ε δ₁
  have hη : 0 < η := lt_min hε hδ₁
  have hm_mem : deriv φ x - η / 2 ∈ U :=
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, show deriv φ x - η / 2 - deriv φ x = -(η / 2) by ring,
        abs_neg, abs_of_pos (half_pos hη)]
      linarith [min_le_right ε δ₁])
  have hp_mem : deriv φ x + η / 2 ∈ U :=
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, show deriv φ x + η / 2 - deriv φ x = η / 2 by ring,
        abs_of_pos (half_pos hη)]
      linarith [min_le_right ε δ₁])
  obtain ⟨x₁, hx₁, hfx₁⟩ := h.deriv_image.symm.subset hm_mem
  obtain ⟨x₂, hx₂, hfx₂⟩ := h.deriv_image.symm.subset hp_mem
  have hx₁x : x₁ < x := (h.strictMonoOn_deriv.lt_iff_lt hx₁ hx).1 (by linarith)
  have hxx₂ : x < x₂ := (h.strictMonoOn_deriv.lt_iff_lt hx hx₂).1 (by linarith)
  refine ⟨min (x - x₁) (x₂ - x), lt_min (sub_pos.2 hx₁x) (sub_pos.2 hxx₂), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hy₁ : x₁ < y := by linarith [abs_lt.1 hdist, min_le_left (x - x₁) (x₂ - x)]
  have hy₂ : y < x₂ := by linarith [abs_lt.1 hdist, min_le_right (x - x₁) (x₂ - x)]
  have h1 := h.strictMonoOn_deriv hx₁ hy hy₁
  have h2 := h.strictMonoOn_deriv hy hx₂ hy₂
  rw [abs_lt]
  constructor <;> linarith [min_le_left ε δ₁]

/-- Continuity of `derivInv A φ` on `U`. -/
theorem continuousOn_derivInv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) :
    ContinuousOn (derivInv A φ) U := by
  intro u hu
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set x := derivInv A φ u
  have hx : x ∈ A := h.derivInv_mem_A hu
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 h.isOpen_A x hx
  set η := min ε δ₁
  have hη : 0 < η := lt_min hε hδ₁
  have hx₁ : x - η / 2 ∈ A :=
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x - η / 2 - x = -(η / 2) by ring, abs_neg,
        abs_of_pos (half_pos hη)]
      linarith [min_le_right ε δ₁])
  have hx₂ : x + η / 2 ∈ A :=
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x + η / 2 - x = η / 2 by ring,
        abs_of_pos (half_pos hη)]
      linarith [min_le_right ε δ₁])
  have hu₁ : deriv φ (x - η / 2) ∈ U := h.deriv_mem_U hx₁
  have hu₂ : deriv φ (x + η / 2) ∈ U := h.deriv_mem_U hx₂
  have hlt₁ : deriv φ (x - η / 2) < u := by
    simpa [x, h.deriv_derivInv hu] using h.strictMonoOn_deriv hx₁ hx (by linarith)
  have hlt₂ : u < deriv φ (x + η / 2) := by
    simpa [x, h.deriv_derivInv hu] using h.strictMonoOn_deriv hx hx₂ (by linarith)
  refine ⟨min (u - deriv φ (x - η / 2)) (deriv φ (x + η / 2) - u),
    lt_min (sub_pos.2 hlt₁) (sub_pos.2 hlt₂), fun v hv hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hv₁ : deriv φ (x - η / 2) < v := by
    linarith [abs_lt.1 hdist, min_le_left (u - deriv φ (x - η / 2)) (deriv φ (x + η / 2) - u)]
  have hv₂ : v < deriv φ (x + η / 2) := by
    linarith [abs_lt.1 hdist, min_le_right (u - deriv φ (x - η / 2)) (deriv φ (x + η / 2) - u)]
  have hy₁ := h.strictMonoOn_derivInv hu₁ hv hv₁
  have hy₂ := h.strictMonoOn_derivInv hv hu₂ hv₂
  rw [h.derivInv_deriv hx₁] at hy₁
  rw [h.derivInv_deriv hx₂] at hy₂
  rw [abs_lt]
  constructor <;> linarith [min_le_left ε δ₁]

/-- Bundled homeomorphism `A ≃ₜ U` induced by `deriv φ` and its inverse `derivInv A φ`. -/
def derivHomeomorph {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ) : A ≃ₜ U where
  toFun a := ⟨deriv φ a.val, h.deriv_mem_U a.property⟩
  invFun u := ⟨derivInv A φ u.val, h.derivInv_mem_A u.property⟩
  left_inv a := Subtype.ext (h.derivInv_deriv a.property)
  right_inv u := Subtype.ext (h.deriv_derivInv u.property)
  continuous_toFun :=
    continuousOn_iff_continuous_domRestrict.1 h.continuousOn_deriv |>.subtype_mk _
  continuous_invFun :=
    continuousOn_iff_continuous_domRestrict.1 h.continuousOn_derivInv |>.subtype_mk _

/-- Forward evaluation of `derivHomeomorph`. -/
@[simp]
theorem derivHomeomorph_apply {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    (a : A) : (h.derivHomeomorph a : ℝ) = deriv φ a.val := by
  rfl

/-- Inverse evaluation of `derivHomeomorph`. -/
@[simp]
theorem derivHomeomorph_symm_apply {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    (u : U) : (h.derivHomeomorph.symm u : ℝ) = derivInv A φ u.val := by
  rfl

/-! ### Convex conjugate evaluation and Bregman divergence identities -/

/-- Exact evaluation of `convexConj A φ` at `deriv φ a` for `a ∈ A`. -/
theorem convexConj_deriv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {a : ℝ} (ha : a ∈ A) :
    convexConj A φ (deriv φ a) = ((deriv φ a * a - φ a : ℝ) : EReal) := by
  classical
  have hsub : deriv φ a ∈ TauCeti.subdifferential (innerₗ ℝ) (phiExt A φ) a := by
    have h1 : deriv φ a ∈ TauCeti.subdifferential (innerₗ ℝ)
        (fun x ↦ if x ∈ A then (φ x : EReal) else ⊤) a := by
      rw [TauCeti.mem_subdifferential_ite_iff (innerₗ ℝ) ha]
      intro a' ha'
      simp only [innerₗ_apply_apply, RCLike.inner_apply]
      exact add_deriv_mul_sub_le_of_convexOn h.isOpen_A h.strictConvex_phi.convexOn
        h.diff_phi ha' ha
    have hfun : (fun x ↦ if x ∈ A then (φ x : EReal) else ⊤) = phiExt A φ := by
      ext x
      exact (phiExt_def A φ x).symm
    rwa [hfun] at h1
  have heq := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ ℝ) hsub
  simpa [convexConj_def, innerₗ_apply_apply, RCLike.inner_apply, phiExt_of_mem φ ha,
    EReal.coe_sub] using heq

/-- Exact evaluation of `convexConj A φ u` for every `u ∈ U`. -/
theorem convexConj_eq_of_mem {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u : ℝ} (hu : u ∈ U) :
    convexConj A φ u = ((u * derivInv A φ u - φ (derivInv A φ u) : ℝ) : EReal) := by
  have ha := h.derivInv_mem_A hu
  have hcon := h.convexConj_deriv ha
  rwa [h.deriv_derivInv hu] at hcon

/-- On `U`, the convex conjugate `convexConj A φ u` is never `⊤`. -/
theorem convexConj_ne_top {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u : ℝ} (hu : u ∈ U) : convexConj A φ u ≠ ⊤ := by
  rw [h.convexConj_eq_of_mem hu]
  exact EReal.coe_ne_top _

/-- The convex conjugate `convexConj A φ u` is never `⊥`. -/
theorem convexConj_ne_bot {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    (u : ℝ) : convexConj A φ u ≠ ⊥ := by
  obtain ⟨a, ha⟩ := h.nonempty_A
  exact TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) (x := a) (by simp [ha]) u

/-- On `U`, `convexConj A φ u` equals the coercion of its `toReal` value. -/
theorem coe_toReal_convexConj {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u : ℝ} (hu : u ∈ U) :
    ((convexConj A φ u).toReal : EReal) = convexConj A φ u :=
  EReal.coe_toReal (h.convexConj_ne_top hu) (h.convexConj_ne_bot u)

/-- Real-valued formula for `(convexConj A φ u).toReal` on `U`. -/
theorem toReal_convexConj_eq {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u : ℝ} (hu : u ∈ U) :
    (convexConj A φ u).toReal = u * derivInv A φ u - φ (derivInv A φ u) := by
  rw [h.convexConj_eq_of_mem hu, EReal.toReal_coe]

/-- Real-valued formula for `(convexConj A φ (deriv φ a)).toReal` on `A`. -/
theorem toReal_convexConj_deriv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {a : ℝ} (ha : a ∈ A) :
    (convexConj A φ (deriv φ a)).toReal = deriv φ a * a - φ a := by
  rw [h.convexConj_deriv ha, EReal.toReal_coe]

/-- Algebraic bridge between conjugate increments and Bregman divergence: for `u₁, u₂ ∈ U`
with `a₁ = derivInv A φ u₁` and `a₂ = derivInv A φ u₂`,
`(convexConj A φ u₂).toReal - (convexConj A φ u₁).toReal` equals
`a₁ * (u₂ - u₁) + scalarBregmanDiv φ a₁ a₂`. -/
theorem toReal_convexConj_sub_eq_scalarBregmanDiv {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    (convexConj A φ u₂).toReal - (convexConj A φ u₁).toReal =
      derivInv A φ u₁ * (u₂ - u₁) +
        scalarBregmanDiv φ (derivInv A φ u₁) (derivInv A φ u₂) := by
  set a₁ := derivInv A φ u₁
  set a₂ := derivInv A φ u₂
  have ha₂ : a₂ ∈ A := h.derivInv_mem_A hu₂
  rw [h.toReal_convexConj_eq hu₁, h.toReal_convexConj_eq hu₂,
    scalarBregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi ha₂), h.deriv_derivInv hu₂]
  ring

/-- Subgradient tangent lower bound for the real-valued conjugate on `U`. -/
theorem mul_sub_le_toReal_convexConj_sub {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    derivInv A φ u₁ * (u₂ - u₁) ≤
      (convexConj A φ u₂).toReal - (convexConj A φ u₁).toReal := by
  have hb := scalarBregmanDiv_nonneg_of_convexOn h.isOpen_A h.strictConvex_phi.convexOn h.diff_phi
    (h.derivInv_mem_A hu₁) (h.derivInv_mem_A hu₂)
  linarith [h.toReal_convexConj_sub_eq_scalarBregmanDiv hu₁ hu₂]

/-- Monotonicity of the real-valued convex conjugate on `U` when `A ⊆ [0, ∞)`. -/
theorem monotoneOn_toReal_convexConj_of_nonneg {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) (hAnonneg : A ⊆ Set.Ici 0) :
    MonotoneOn (fun u ↦ (convexConj A φ u).toReal) U := by
  intro u₁ hu₁ u₂ hu₂ hle
  have ha₁ : 0 ≤ derivInv A φ u₁ := hAnonneg (h.derivInv_mem_A hu₁)
  have hmul : 0 ≤ derivInv A φ u₁ * (u₂ - u₁) := mul_nonneg ha₁ (sub_nonneg.2 hle)
  linarith [h.mul_sub_le_toReal_convexConj_sub hu₁ hu₂]

/-- First-order vanishing of `x ↦ scalarBregmanDiv φ x a / (x - a)` as `x → a`. -/
theorem tendsto_scalarBregmanDiv_div_sub_zero {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {a : ℝ} (ha : a ∈ A) :
    Tendsto (fun x ↦ scalarBregmanDiv φ x a / (x - a)) (𝓝[≠] a) (𝓝 0) := by
  have hd : HasDerivAt φ (deriv φ a) a := (h.differentiableAt_phi ha).hasDerivAt
  have hsl : Tendsto (fun x ↦ (φ x - φ a) / (x - a)) (𝓝[≠] a) (𝓝 (deriv φ a)) :=
    hasDerivAt_iff_tendsto_slope.1 hd |>.congr fun x ↦ by simp [slope_def_field]
  have heq : (fun x ↦ scalarBregmanDiv φ x a / (x - a)) =ᶠ[𝓝[≠] a]
      fun x ↦ (φ x - φ a) / (x - a) - deriv φ a := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - a ≠ 0 := sub_ne_zero.2 hx
    rw [scalarBregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi ha)]
    field_simp
  rw [tendsto_congr' heq]
  simpa using hsl.sub_const (deriv φ a)

/-- First-order vanishing of the dual quotient `x ↦ scalarBregmanDiv φ a x / (x - a)`
as `x → a`. -/
theorem tendsto_scalarBregmanDiv_symm_div_sub_zero {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {a : ℝ} (ha : a ∈ A) :
    Tendsto (fun x ↦ scalarBregmanDiv φ a x / (x - a)) (𝓝[≠] a) (𝓝 0) := by
  have hd : HasDerivAt φ (deriv φ a) a := (h.differentiableAt_phi ha).hasDerivAt
  have hsl : Tendsto (fun x ↦ (φ x - φ a) / (x - a)) (𝓝[≠] a) (𝓝 (deriv φ a)) :=
    hasDerivAt_iff_tendsto_slope.1 hd |>.congr fun x ↦ by simp [slope_def_field]
  have hcont : ContinuousAt (deriv φ) a :=
    h.continuousOn_deriv.continuousAt (h.isOpen_A.mem_nhds ha)
  have hevA : ∀ᶠ x in 𝓝[≠] a, x ∈ A :=
    nhdsWithin_le_nhds (h.isOpen_A.mem_nhds ha)
  have heq : (fun x ↦ scalarBregmanDiv φ a x / (x - a)) =ᶠ[𝓝[≠] a]
      fun x ↦ deriv φ x - (φ x - φ a) / (x - a) := by
    filter_upwards [self_mem_nhdsWithin, hevA] with x hx hxA
    have hne : x - a ≠ 0 := sub_ne_zero.2 hx
    rw [scalarBregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi hxA)]
    field_simp
    ring
  rw [tendsto_congr' heq]
  simpa using hcont.continuousWithinAt.tendsto.sub hsl

end IsContractSetting

/-! ### Canonical potential witnesses -/

/-- Canonical quadratic potential `φ(a) = a ^ 2 / 2` on `A = (0, ∞)` with `U = (0, ∞)`. -/
theorem isContractSetting_halfSq_pos :
    IsContractSetting (Set.Ioi 0) (Set.Ioi 0) (Set.Ioi 0) (fun a ↦ a ^ 2 / 2) where
  isOpen_A := isOpen_Ioi
  theta_pos := Subset.rfl
  u_cases := Or.inr rfl
  diff_phi := by fun_prop
  strictConvex_phi := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) (by fun_prop) ?_
    intro x _ y _ hxy
    simp [hxy]
  deriv_image := by
    ext u
    simp

/-- Canonical quadratic potential `φ(a) = a ^ 2 / 2` on `A = ℝ` with `U = ℝ`. -/
theorem isContractSetting_halfSq_univ :
    IsContractSetting Set.univ Set.univ (Set.Ioi 0) (fun a ↦ a ^ 2 / 2) where
  isOpen_A := isOpen_univ
  theta_pos := Subset.rfl
  u_cases := Or.inl rfl
  diff_phi := by fun_prop
  strictConvex_phi := by
    refine StrictMono.strictConvexOn_univ_of_deriv (by fun_prop) ?_
    intro x y hxy
    simp [hxy]
  deriv_image := by
    ext u
    simp

/-- Canonical exponential potential `φ(a) = exp a` on `A = ℝ` with `U = (0, ∞)`. -/
theorem isContractSetting_exp :
    IsContractSetting Set.univ (Set.Ioi 0) (Set.Ioi 0) Real.exp where
  isOpen_A := isOpen_univ
  theta_pos := Subset.rfl
  u_cases := Or.inr rfl
  diff_phi := by fun_prop
  strictConvex_phi := strictConvexOn_exp
  deriv_image := by
    ext u
    simp [Real.deriv_exp]

end Optimization
