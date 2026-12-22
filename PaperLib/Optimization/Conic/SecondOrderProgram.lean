module

public import Mathlib.Analysis.Normed.Lp.PiLp

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.Minimax.SionMinimax

/-!
# Multi-Block Polyhedral–Second-Order Cone Programming and Refined Slater Duality

This module develops finite-dimensional multi-block polyhedral–second-order cone programming (SOCP)
and establishes refined Slater strong duality, exact threshold certificates, and dual attainment
requiring strict feasibility exclusively on the non-polyhedral second-order cone blocks while
allowing linear equalities and polyhedral linear inequalities to hold with equality:

1. **Primal–dual multi-block polyhedral–SOCP programs**: `Optimization.MixedSOCPProgram` and
   `Optimization.MixedSOCPDualVars` with genuine Euclidean `ℓ₂` norm constraints
   `‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x + P.m k)‖ ≤ P.d k ⬝ᵥ x + P.e k`, primal and dual feasibility
   predicates (`IsPrimalFeasible`, `IsDualFeasible`), extended-real optimal values (`primalOptVal`,
   `dualOptVal`), optimality predicates (`IsPrimalOptimal`, `IsDualOptimal`), and the refined Slater
   condition (`HasRefinedSlater`).
2. **Exact Lagrangian identity, weak duality, and zero-gap optimality**: stationarity-induced
   duality-gap identity (`dualObj_sub_primalObj_of_stationarity`), Euclidean Cauchy–Schwarz conic
   slack nonnegativity (`socSlack_nonneg`), unconditional pointwise and `EReal` weak duality
   (`weak_duality`, `primalOptVal_le_dualOptVal`), and zero-gap / complementary-slackness optimality
   equivalences (`isPrimalOptimal_and_isDualOptimal_and_eq_iff`, `complementary_slackness_iff`).
3. **Refined Slater strong duality and dual attainment**: core threshold certificate existence
   (`HasRefinedSlater.exists_dualObj_le_of_forall_primalObj_le`), bidirectional threshold
   equivalence (`HasRefinedSlater.forall_primalObj_le_iff_exists_dualObj_le`), dual attainment at
   the primal `sSup` (`HasRefinedSlater.exists_isDualOptimal_of_bddAbove`), and unconditional
   `EReal` strong duality (`HasRefinedSlater.primalOptVal_eq_dualOptVal`), proved via
   finite-dimensional disjoint-zero convex separation, noncompact–compact Sion minimax duality over
   the product of Euclidean closed balls, and the inhomogeneous affine Farkas lemma.
4. **Planar non-vacuity and sharpness witnesses**: a `Fin 2` program (`tightPolySOCPProgram`) with
   tight polyhedral equality and inequality constraints where strict polyhedral feasibility is
   impossible yet refined Slater and primal–dual attainment hold, paired with the `Fin 2` rotated
   parabola sharpness counterexample (`rotatedParabolaSOCPProgram`) where each block is individually
   strictly feasible and `primalOptVal = dualOptVal = 0`, yet refined Slater fails and every dual
   feasible tuple has strictly positive dual objective.

## Main declarations

- `Optimization.MixedSOCPProgram`, `Optimization.MixedSOCPDualVars`.
- `Optimization.MixedSOCPProgram.IsPrimalFeasible`,
  `Optimization.MixedSOCPProgram.HasRefinedSlater`,
  `Optimization.MixedSOCPProgram.dualObj`,
  `Optimization.MixedSOCPProgram.IsDualFeasible`,
  `Optimization.MixedSOCPProgram.IsPrimalOptimal`,
  `Optimization.MixedSOCPProgram.IsDualOptimal`,
  `Optimization.MixedSOCPProgram.primalOptVal`,
  `Optimization.MixedSOCPProgram.dualOptVal`.
- `Optimization.MixedSOCPProgram.dualObj_sub_primalObj_of_stationarity`,
  `Optimization.MixedSOCPProgram.weak_duality`,
  `Optimization.MixedSOCPProgram.primalOptVal_le_dualOptVal`,
  `Optimization.MixedSOCPProgram.isPrimalOptimal_and_isDualOptimal_and_eq_iff`,
  `Optimization.MixedSOCPProgram.complementary_slackness_iff`.
- `Optimization.MixedSOCPProgram.HasRefinedSlater.exists_dualObj_le_of_forall_primalObj_le`,
  `Optimization.MixedSOCPProgram.HasRefinedSlater.forall_primalObj_le_iff_exists_dualObj_le`,
  `Optimization.MixedSOCPProgram.HasRefinedSlater.exists_isDualOptimal_of_bddAbove`,
  `Optimization.MixedSOCPProgram.HasRefinedSlater.primalOptVal_eq_dualOptVal`.
- `Optimization.tightPolySOCPProgram`, `Optimization.tightPolySOCPDualOpt`,
  `Optimization.tightPolySOCPProgram_refinedSlater_and_attainment`,
  `Optimization.rotatedParabolaSOCPProgram`,
  `Optimization.rotatedParabolaSOCPProgram_sharpness`.

## References

* V Varagapriya, *Transition Uncertainties in Constrained Markov Decision Models: A Robust
  Optimization Approach*, arXiv:2503.12238 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix

namespace Optimization

/-! ### Pure-data primal–dual multi-block polyhedral–SOCP structures -/

/-- Multi-block polyhedral–second-order cone maximization program
`max { c ⬝ᵥ x | A *ᵥ x = b, G *ᵥ x ≤ h, ∀ k, ‖toLp 2 ((M k)ᵀ *ᵥ x + m k)‖ ≤ d k ⬝ᵥ x + e k }`. -/
@[ext]
structure MixedSOCPProgram (n mₑ mᵢ κ : Type*) (ℓ : κ → Type*) where
  /-- Linear objective vector `c` maximized via `c ⬝ᵥ x`. -/
  c : n → ℝ
  /-- Polyhedral equality constraint matrix `A` in `A *ᵥ x = b`. -/
  A : Matrix mₑ n ℝ
  /-- Polyhedral equality right-hand side vector `b` in `A *ᵥ x = b`. -/
  b : mₑ → ℝ
  /-- Polyhedral inequality constraint matrix `G` in `G *ᵥ x ≤ h`. -/
  G : Matrix mᵢ n ℝ
  /-- Polyhedral inequality right-hand side vector `h` in `G *ᵥ x ≤ h`. -/
  h : mᵢ → ℝ
  /-- Second-order cone linear map matrices `M k` (`x ↦ (M k)ᵀ *ᵥ x + m k`). -/
  M : ∀ k : κ, Matrix n (ℓ k) ℝ
  /-- Second-order cone affine shift vectors `m k`. -/
  m : ∀ k : κ, ℓ k → ℝ
  /-- Second-order cone scalar upper-bound linear vectors `d k` (`x ↦ d k ⬝ᵥ x + e k`). -/
  d : κ → n → ℝ
  /-- Second-order cone scalar upper-bound offsets `e k`. -/
  e : κ → ℝ

/-- Lagrangian dual multiplier tuple `(ν, β, μ, θ)` for a `MixedSOCPProgram`. -/
@[ext]
structure MixedSOCPDualVars (mₑ mᵢ κ : Type*) (ℓ : κ → Type*) where
  /-- Multiplier vector `ν` for the linear equality constraints `A *ᵥ x = b`. -/
  ν : mₑ → ℝ
  /-- Nonnegative multiplier vector `β` for the linear inequality constraints `G *ᵥ x ≤ h`. -/
  β : mᵢ → ℝ
  /-- Conic multiplier vectors `μ k` satisfying `‖WithLp.toLp 2 (μ k)‖ ≤ θ k`. -/
  μ : ∀ k : κ, ℓ k → ℝ
  /-- Conic scalar multipliers `θ k` bounding the Euclidean norm `‖WithLp.toLp 2 (μ k)‖`. -/
  θ : κ → ℝ

namespace MixedSOCPProgram

/-! ### Primal feasibility, refined Slater condition, and primal optimal value -/

section PolyhedralHelpers
variable {n mₑ mᵢ κ : Type*} {ℓ : κ → Type*} [Fintype n]

private lemma convex_polyhedralSlice (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) :
    Convex ℝ {x : n → ℝ | P.A *ᵥ x = P.b ∧ P.G *ᵥ x ≤ P.h} := by
  rintro x₁ ⟨hA₁, hG₁⟩ x₂ ⟨hA₂, hG₂⟩ a b ha hb hab
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hA₁, hA₂, ← add_smul, hab,
      one_smul]
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc a * (P.G *ᵥ x₁) i + b * (P.G *ᵥ x₂) i
        ≤ a * P.h i + b * P.h i :=
          add_le_add (mul_le_mul_of_nonneg_left (hG₁ i) ha) (mul_le_mul_of_nonneg_left (hG₂ i) hb)
      _ = (a + b) * P.h i := by ring
      _ = P.h i := by rw [hab, one_mul]

private lemma norm_toLp_affine_combo_le [∀ k, Fintype (ℓ k)] (P : MixedSOCPProgram n mₑ mᵢ κ ℓ)
    (k : κ) (x₁ x₂ : n → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ (a • x₁ + b • x₂) + P.m k)‖ ≤
      a * ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x₁ + P.m k)‖ +
        b * ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x₂ + P.m k)‖ := by
  have haff : (P.M k)ᵀ *ᵥ (a • x₁ + b • x₂) + P.m k =
      a • ((P.M k)ᵀ *ᵥ x₁ + P.m k) + b • ((P.M k)ᵀ *ᵥ x₂ + P.m k) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_add]
    calc a • ((P.M k)ᵀ *ᵥ x₁) + b • ((P.M k)ᵀ *ᵥ x₂) + P.m k
        = a • ((P.M k)ᵀ *ᵥ x₁) + b • ((P.M k)ᵀ *ᵥ x₂) + (a + b) • P.m k := by
          rw [hab, one_smul]
      _ = a • ((P.M k)ᵀ *ᵥ x₁) + a • P.m k + (b • ((P.M k)ᵀ *ᵥ x₂) + b • P.m k) := by
          rw [add_smul]; abel
  have hlp : WithLp.toLp 2 ((P.M k)ᵀ *ᵥ (a • x₁ + b • x₂) + P.m k) =
      a • WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x₁ + P.m k) +
        b • WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x₂ + P.m k) := by
    rw [haff]; rfl
  rw [hlp]
  calc ‖a • WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x₁ + P.m k) +
          b • WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x₂ + P.m k)‖
      ≤ ‖a • WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x₁ + P.m k)‖ +
          ‖b • WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x₂ + P.m k)‖ := norm_add_le _ _
    _ = a * ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x₁ + P.m k)‖ +
          b * ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x₂ + P.m k)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

end PolyhedralHelpers

section Primal
variable {n mₑ mᵢ κ : Type*} {ℓ : κ → Type*} [Fintype n] [∀ k, Fintype (ℓ k)]

/-- Primal feasibility for `P`: `A *ᵥ x = b`, `G *ᵥ x ≤ h`, and every block `k` satisfies the
Euclidean norm bound `‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x + P.m k)‖ ≤ P.d k ⬝ᵥ x + P.e k`. -/
def IsPrimalFeasible (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) (x : n → ℝ) : Prop :=
  P.A *ᵥ x = P.b ∧ P.G *ᵥ x ≤ P.h ∧
    ∀ k : κ, ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x + P.m k)‖ ≤ P.d k ⬝ᵥ x + P.e k

lemma isPrimalFeasible_def (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) (x : n → ℝ) :
    P.IsPrimalFeasible x = (P.A *ᵥ x = P.b ∧ P.G *ᵥ x ≤ P.h ∧
      ∀ k : κ, ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x + P.m k)‖ ≤ P.d k ⬝ᵥ x + P.e k) := rfl

@[simp, grind =]
lemma isPrimalFeasible_iff {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} {x : n → ℝ} :
    P.IsPrimalFeasible x ↔ P.A *ᵥ x = P.b ∧ P.G *ᵥ x ≤ P.h ∧
      ∀ k : κ, ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x + P.m k)‖ ≤ P.d k ⬝ᵥ x + P.e k := .rfl

/-- The primal feasible set `{x | P.IsPrimalFeasible x}` is convex. -/
theorem convex_setOf_isPrimalFeasible (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) :
    Convex ℝ {x : n → ℝ | P.IsPrimalFeasible x} := by
  rintro x₁ ⟨hA₁, hG₁, hM₁⟩ x₂ ⟨hA₂, hG₂, hM₂⟩ a b ha hb hab
  obtain ⟨hA, hG⟩ := P.convex_polyhedralSlice ⟨hA₁, hG₁⟩ ⟨hA₂, hG₂⟩ ha hb hab
  refine ⟨hA, hG, fun k ↦ ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ (a • x₁ + b • x₂) + P.m k)‖
      ≤ a * ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x₁ + P.m k)‖ +
          b * ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x₂ + P.m k)‖ :=
        P.norm_toLp_affine_combo_le k x₁ x₂ ha hb hab
    _ ≤ a * (P.d k ⬝ᵥ x₁ + P.e k) + b * (P.d k ⬝ᵥ x₂ + P.e k) :=
        add_le_add (mul_le_mul_of_nonneg_left (hM₁ k) ha) (mul_le_mul_of_nonneg_left (hM₂ k) hb)
    _ = a * (P.d k ⬝ᵥ x₁) + b * (P.d k ⬝ᵥ x₂) + (a + b) * P.e k := by ring
    _ = a * (P.d k ⬝ᵥ x₁) + b * (P.d k ⬝ᵥ x₂) + P.e k := by rw [hab, one_mul]

/-- The *refined Slater condition* holds for `P` if there exists `x₀` satisfying `P.A *ᵥ x₀ = P.b`
and `P.G *ᵥ x₀ ≤ P.h` non-strictly, and `‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x₀ + P.m k)‖ < P.d k ⬝ᵥ x₀ +
P.e k` strictly for all `k : κ`. -/
def HasRefinedSlater (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) : Prop :=
  ∃ x : n → ℝ, P.A *ᵥ x = P.b ∧ P.G *ᵥ x ≤ P.h ∧
    ∀ k : κ, ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x + P.m k)‖ < P.d k ⬝ᵥ x + P.e k

lemma hasRefinedSlater_def (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) :
    P.HasRefinedSlater = (∃ x : n → ℝ, P.A *ᵥ x = P.b ∧ P.G *ᵥ x ≤ P.h ∧
      ∀ k : κ, ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x + P.m k)‖ < P.d k ⬝ᵥ x + P.e k) := rfl

@[simp, grind =]
lemma hasRefinedSlater_iff {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} :
    P.HasRefinedSlater ↔ ∃ x : n → ℝ, P.A *ᵥ x = P.b ∧ P.G *ᵥ x ≤ P.h ∧
      ∀ k : κ, ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x + P.m k)‖ < P.d k ⬝ᵥ x + P.e k := .rfl

/-- Refined Slater strict conic feasibility implies primal feasibility. -/
theorem HasRefinedSlater.exists_isPrimalFeasible {P : MixedSOCPProgram n mₑ mᵢ κ ℓ}
    (hs : P.HasRefinedSlater) : ∃ x : n → ℝ, P.IsPrimalFeasible x :=
  let ⟨x, hA, hG, hM⟩ := hs; ⟨x, hA, hG, fun k ↦ (hM k).le⟩

/-- Primal optimality for `P`: `x` is primal feasible and maximizes `P.c ⬝ᵥ x`. -/
def IsPrimalOptimal (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) (x : n → ℝ) : Prop :=
  P.IsPrimalFeasible x ∧ ∀ x' : n → ℝ, P.IsPrimalFeasible x' → P.c ⬝ᵥ x' ≤ P.c ⬝ᵥ x

lemma isPrimalOptimal_def (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) (x : n → ℝ) :
    P.IsPrimalOptimal x =
      (P.IsPrimalFeasible x ∧ ∀ x' : n → ℝ, P.IsPrimalFeasible x' → P.c ⬝ᵥ x' ≤ P.c ⬝ᵥ x) := rfl

@[simp, grind =]
lemma isPrimalOptimal_iff {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} {x : n → ℝ} :
    P.IsPrimalOptimal x ↔
      P.IsPrimalFeasible x ∧ ∀ x' : n → ℝ, P.IsPrimalFeasible x' → P.c ⬝ᵥ x' ≤ P.c ⬝ᵥ x := .rfl

/-- Extended-real primal optimal value `⨆ x ∈ {x | P.IsPrimalFeasible x}, (P.c ⬝ᵥ x : EReal)`
(`⊥` when no primal feasible point exists). -/
noncomputable def primalOptVal (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) : EReal :=
  ⨆ x ∈ {x : n → ℝ | P.IsPrimalFeasible x}, ((P.c ⬝ᵥ x : ℝ) : EReal)

lemma primalOptVal_def (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) :
    P.primalOptVal = ⨆ x ∈ {x : n → ℝ | P.IsPrimalFeasible x}, ((P.c ⬝ᵥ x : ℝ) : EReal) := rfl

/-- Every primal feasible point lower-bounds `P.primalOptVal`. -/
theorem le_primalOptVal_of_isPrimalFeasible {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} {x : n → ℝ}
    (hx : P.IsPrimalFeasible x) : ((P.c ⬝ᵥ x : ℝ) : EReal) ≤ P.primalOptVal :=
  le_iSup₂_of_le x hx le_rfl

/-- Universal upper-bound characterization of `P.primalOptVal` in `EReal`. -/
theorem primalOptVal_le_iff {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} {v : EReal} :
    P.primalOptVal ≤ v ↔ ∀ x : n → ℝ, P.IsPrimalFeasible x → ((P.c ⬝ᵥ x : ℝ) : EReal) ≤ v :=
  iSup₂_le_iff

/-- Primal optimality is equivalent to primal feasibility plus attainment of `P.primalOptVal`. -/
theorem isPrimalOptimal_iff_primalOptVal_eq {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} {x : n → ℝ} :
    P.IsPrimalOptimal x ↔ P.IsPrimalFeasible x ∧ P.primalOptVal = ((P.c ⬝ᵥ x : ℝ) : EReal) := by
  rw [isPrimalOptimal_iff]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, le_antisymm
    (primalOptVal_le_iff.mpr fun x' hx' ↦ EReal.coe_le_coe_iff.mpr (hle x' hx'))
    (le_primalOptVal_of_isPrimalFeasible hx)⟩,
    fun ⟨hx, heq⟩ ↦ ⟨hx, fun x' hx' ↦
      EReal.coe_le_coe_iff.mp (heq ▸ le_primalOptVal_of_isPrimalFeasible hx')⟩⟩

end Primal

/-! ### Dual objective, dual feasibility, and dual optimal value -/

section Dual
variable {n mₑ mᵢ κ : Type*} {ℓ : κ → Type*}
  [Fintype mₑ] [Fintype mᵢ] [Fintype κ] [∀ k, Fintype (ℓ k)]

/-- Lagrangian dual objective `b ⬝ᵥ ν + h ⬝ᵥ β + ∑ k, (m k ⬝ᵥ μ k + e k * θ k)`. -/
def dualObj (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) (w : MixedSOCPDualVars mₑ mᵢ κ ℓ) : ℝ :=
  P.b ⬝ᵥ w.ν + P.h ⬝ᵥ w.β + ∑ k : κ, (P.m k ⬝ᵥ w.μ k + P.e k * w.θ k)

lemma dualObj_def (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) :
    P.dualObj = fun w ↦ P.b ⬝ᵥ w.ν + P.h ⬝ᵥ w.β + ∑ k : κ, (P.m k ⬝ᵥ w.μ k + P.e k * w.θ k) := rfl

@[simp, grind =]
lemma dualObj_apply (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) (w : MixedSOCPDualVars mₑ mᵢ κ ℓ) :
    P.dualObj w = P.b ⬝ᵥ w.ν + P.h ⬝ᵥ w.β + ∑ k : κ, (P.m k ⬝ᵥ w.μ k + P.e k * w.θ k) := rfl

/-- Dual feasibility for `P`: `0 ≤ β`, `‖WithLp.toLp 2 (μ k)‖ ≤ θ k` for every block `k`, and
exact Lagrangian stationarity `c - Aᵀ *ᵥ ν - Gᵀ *ᵥ β + ∑ k, (M k *ᵥ μ k + θ k • d k) = 0`. -/
def IsDualFeasible (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) (w : MixedSOCPDualVars mₑ mᵢ κ ℓ) : Prop :=
  0 ≤ w.β ∧ (∀ k : κ, ‖WithLp.toLp 2 (w.μ k)‖ ≤ w.θ k) ∧
    P.c - P.Aᵀ *ᵥ w.ν - P.Gᵀ *ᵥ w.β + ∑ k : κ, (P.M k *ᵥ w.μ k + w.θ k • P.d k) = 0

lemma isDualFeasible_def (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) (w : MixedSOCPDualVars mₑ mᵢ κ ℓ) :
    P.IsDualFeasible w = (0 ≤ w.β ∧ (∀ k : κ, ‖WithLp.toLp 2 (w.μ k)‖ ≤ w.θ k) ∧
      P.c - P.Aᵀ *ᵥ w.ν - P.Gᵀ *ᵥ w.β + ∑ k : κ, (P.M k *ᵥ w.μ k + w.θ k • P.d k) = 0) := rfl

@[simp, grind =]
lemma isDualFeasible_iff {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} {w : MixedSOCPDualVars mₑ mᵢ κ ℓ} :
    P.IsDualFeasible w ↔ 0 ≤ w.β ∧ (∀ k : κ, ‖WithLp.toLp 2 (w.μ k)‖ ≤ w.θ k) ∧
      P.c - P.Aᵀ *ᵥ w.ν - P.Gᵀ *ᵥ w.β + ∑ k : κ, (P.M k *ᵥ w.μ k + w.θ k • P.d k) = 0 := .rfl

/-- Every conic scalar multiplier `w.θ k` of a dual-feasible tuple `w` is nonnegative. -/
theorem IsDualFeasible.theta_nonneg {P : MixedSOCPProgram n mₑ mᵢ κ ℓ}
    {w : MixedSOCPDualVars mₑ mᵢ κ ℓ} (hw : P.IsDualFeasible w) (k : κ) : 0 ≤ w.θ k :=
  (norm_nonneg _).trans (hw.2.1 k)

/-- Dual optimality for `P`: `w` is dual feasible and minimizes `P.dualObj w`. -/
def IsDualOptimal (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) (w : MixedSOCPDualVars mₑ mᵢ κ ℓ) : Prop :=
  P.IsDualFeasible w ∧
    ∀ w' : MixedSOCPDualVars mₑ mᵢ κ ℓ, P.IsDualFeasible w' → P.dualObj w ≤ P.dualObj w'

lemma isDualOptimal_def (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) (w : MixedSOCPDualVars mₑ mᵢ κ ℓ) :
    P.IsDualOptimal w = (P.IsDualFeasible w ∧
      ∀ w' : MixedSOCPDualVars mₑ mᵢ κ ℓ, P.IsDualFeasible w' → P.dualObj w ≤ P.dualObj w') := rfl

@[simp, grind =]
lemma isDualOptimal_iff {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} {w : MixedSOCPDualVars mₑ mᵢ κ ℓ} :
    P.IsDualOptimal w ↔ P.IsDualFeasible w ∧
      ∀ w' : MixedSOCPDualVars mₑ mᵢ κ ℓ, P.IsDualFeasible w' → P.dualObj w ≤ P.dualObj w' := .rfl

/-- Extended-real dual optimal value `⨅ w ∈ {w | P.IsDualFeasible w}, (P.dualObj w : EReal)`
(`⊤` when no dual feasible tuple exists). -/
noncomputable def dualOptVal (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) : EReal :=
  ⨅ w ∈ {w : MixedSOCPDualVars mₑ mᵢ κ ℓ | P.IsDualFeasible w}, ((P.dualObj w : ℝ) : EReal)

lemma dualOptVal_def (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) :
    P.dualOptVal =
      ⨅ w ∈ {w : MixedSOCPDualVars mₑ mᵢ κ ℓ | P.IsDualFeasible w},
        ((P.dualObj w : ℝ) : EReal) := rfl

/-- Every dual feasible tuple upper-bounds `P.dualOptVal`. -/
theorem dualOptVal_le_of_isDualFeasible {P : MixedSOCPProgram n mₑ mᵢ κ ℓ}
    {w : MixedSOCPDualVars mₑ mᵢ κ ℓ} (hw : P.IsDualFeasible w) :
    P.dualOptVal ≤ ((P.dualObj w : ℝ) : EReal) :=
  iInf₂_le w hw

/-- Universal lower-bound characterization of `P.dualOptVal` in `EReal`. -/
theorem le_dualOptVal_iff {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} {v : EReal} :
    v ≤ P.dualOptVal ↔
      ∀ w : MixedSOCPDualVars mₑ mᵢ κ ℓ, P.IsDualFeasible w → v ≤ ((P.dualObj w : ℝ) : EReal) :=
  le_iInf₂_iff

/-- Dual optimality is equivalent to dual feasibility plus attainment of `P.dualOptVal`. -/
theorem isDualOptimal_iff_dualOptVal_eq {P : MixedSOCPProgram n mₑ mᵢ κ ℓ}
    {w : MixedSOCPDualVars mₑ mᵢ κ ℓ} :
    P.IsDualOptimal w ↔ P.IsDualFeasible w ∧ P.dualOptVal = ((P.dualObj w : ℝ) : EReal) := by
  rw [isDualOptimal_iff]
  refine ⟨fun ⟨hw, hle⟩ ↦ ⟨hw, le_antisymm (dualOptVal_le_of_isDualFeasible hw)
    (le_dualOptVal_iff.mpr fun w' hw' ↦ EReal.coe_le_coe_iff.mpr (hle w' hw'))⟩,
    fun ⟨hw, heq⟩ ↦ ⟨hw, fun w' hw' ↦
      EReal.coe_le_coe_iff.mp (heq ▸ dualOptVal_le_of_isDualFeasible hw')⟩⟩

end Dual

/-! ### Exact Lagrangian identity, weak duality, and zero-gap optimality -/

section WeakDuality
variable {n mₑ mᵢ κ : Type*} {ℓ : κ → Type*}
  [Fintype n] [Fintype mₑ] [Fintype mᵢ] [Fintype κ] [∀ k, Fintype (ℓ k)]

private lemma dotProduct_eq_inner_toLp {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    u ⬝ᵥ v = inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private lemma sum_dotProduct_univ {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) (x : β → ℝ) :
    (∑ a : α, f a) ⬝ᵥ x = ∑ a : α, f a ⬝ᵥ x := by
  simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- **Exact Lagrangian duality-gap identity**: whenever `w` satisfies dual stationarity,
`P.dualObj w - P.c ⬝ᵥ x` decomposes into the equality residual pairing, the polyhedral slack
pairing, and the sum of second-order cone slack pairings. -/
theorem dualObj_sub_primalObj_of_stationarity (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) (x : n → ℝ)
    (w : MixedSOCPDualVars mₑ mᵢ κ ℓ)
    (hstat : P.c - P.Aᵀ *ᵥ w.ν - P.Gᵀ *ᵥ w.β + ∑ k : κ, (P.M k *ᵥ w.μ k + w.θ k • P.d k) = 0) :
    P.dualObj w - P.c ⬝ᵥ x =
      (P.b - P.A *ᵥ x) ⬝ᵥ w.ν + (P.h - P.G *ᵥ x) ⬝ᵥ w.β +
        ∑ k : κ, (((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ w.μ k + (P.d k ⬝ᵥ x + P.e k) * w.θ k) := by
  have hc : P.c = P.Aᵀ *ᵥ w.ν + P.Gᵀ *ᵥ w.β - ∑ k : κ, (P.M k *ᵥ w.μ k + w.θ k • P.d k) := by
    have h0 := congrArg (· + (P.Aᵀ *ᵥ w.ν + P.Gᵀ *ᵥ w.β -
        ∑ k : κ, (P.M k *ᵥ w.μ k + w.θ k • P.d k))) hstat
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h0
  have hA : (P.Aᵀ *ᵥ w.ν) ⬝ᵥ x = (P.A *ᵥ x) ⬝ᵥ w.ν := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hG : (P.Gᵀ *ᵥ w.β) ⬝ᵥ x = (P.G *ᵥ x) ⬝ᵥ w.β := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hsum : (∑ k : κ, (P.M k *ᵥ w.μ k + w.θ k • P.d k)) ⬝ᵥ x =
      ∑ k : κ, (((P.M k)ᵀ *ᵥ x) ⬝ᵥ w.μ k + (P.d k ⬝ᵥ x) * w.θ k) := by
    rw [sum_dotProduct_univ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, mul_comm (w.θ k),
      dotProduct_comm (P.M k *ᵥ w.μ k), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hcx : P.c ⬝ᵥ x = (P.A *ᵥ x) ⬝ᵥ w.ν + (P.G *ᵥ x) ⬝ᵥ w.β -
      ∑ k : κ, (((P.M k)ᵀ *ᵥ x) ⬝ᵥ w.μ k + (P.d k ⬝ᵥ x) * w.θ k) := by
    rw [hc, sub_dotProduct, add_dotProduct, hA, hG, hsum]
  rw [dualObj_apply, hcx, sub_dotProduct, sub_dotProduct]
  have hcombine :
      (∑ k : κ, (P.m k ⬝ᵥ w.μ k + P.e k * w.θ k)) +
        ∑ k : κ, (((P.M k)ᵀ *ᵥ x) ⬝ᵥ w.μ k + (P.d k ⬝ᵥ x) * w.θ k) =
      ∑ k : κ, (((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ w.μ k + (P.d k ⬝ᵥ x + P.e k) * w.θ k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_dotProduct]
    ring
  linarith [hcombine]

/-- Simplified Lagrangian duality-gap identity when `P.A *ᵥ x = P.b` and `w` is dual feasible. -/
theorem dualObj_sub_primalObj_of_feasible {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} {x : n → ℝ}
    {w : MixedSOCPDualVars mₑ mᵢ κ ℓ} (hAx : P.A *ᵥ x = P.b) (hw : P.IsDualFeasible w) :
    P.dualObj w - P.c ⬝ᵥ x =
      (P.h - P.G *ᵥ x) ⬝ᵥ w.β +
        ∑ k : κ, (((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ w.μ k + (P.d k ⬝ᵥ x + P.e k) * w.θ k) := by
  rw [P.dualObj_sub_primalObj_of_stationarity x w hw.2.2, hAx, sub_self, zero_dotProduct, zero_add]

/-- Euclidean Cauchy–Schwarz nonnegativity for a primal–dual second-order cone pair `(r, q)` and
`(θ, μ)` satisfying `‖WithLp.toLp 2 q‖ ≤ r` and `‖WithLp.toLp 2 μ‖ ≤ θ`. -/
theorem socSlack_nonneg {ι : Type*} [Fintype ι] {q μ : ι → ℝ} {r θ : ℝ}
    (hq : ‖WithLp.toLp 2 q‖ ≤ r) (hμ : ‖WithLp.toLp 2 μ‖ ≤ θ) :
    0 ≤ q ⬝ᵥ μ + r * θ := by
  have hcs : -(q ⬝ᵥ μ) ≤ ‖WithLp.toLp 2 μ‖ * ‖WithLp.toLp 2 q‖ := by
    calc -(q ⬝ᵥ μ)
        = (-μ) ⬝ᵥ q := by rw [neg_dotProduct, dotProduct_comm]
      _ = inner ℝ (WithLp.toLp 2 (-μ)) (WithLp.toLp 2 q) := dotProduct_eq_inner_toLp (-μ) q
      _ ≤ ‖WithLp.toLp 2 (-μ)‖ * ‖WithLp.toLp 2 q‖ := real_inner_le_norm _ _
      _ = ‖WithLp.toLp 2 μ‖ * ‖WithLp.toLp 2 q‖ := by
          have hneg : WithLp.toLp 2 (-μ) = -WithLp.toLp 2 μ := rfl
          rw [hneg, norm_neg]
  have hmul : ‖WithLp.toLp 2 μ‖ * ‖WithLp.toLp 2 q‖ ≤ r * θ := by
    calc ‖WithLp.toLp 2 μ‖ * ‖WithLp.toLp 2 q‖
        ≤ θ * r := mul_le_mul hμ hq (norm_nonneg _) ((norm_nonneg _).trans hμ)
      _ = r * θ := mul_comm θ r
  linarith

/-- **Weak SOCP duality**: for any primal-feasible `x` and dual-feasible `w`,
`P.c ⬝ᵥ x ≤ P.dualObj w`. -/
theorem weak_duality {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} {x : n → ℝ}
    {w : MixedSOCPDualVars mₑ mᵢ κ ℓ} (hx : P.IsPrimalFeasible x) (hw : P.IsDualFeasible w) :
    P.c ⬝ᵥ x ≤ P.dualObj w := by
  suffices hnonneg : 0 ≤ P.dualObj w - P.c ⬝ᵥ x by linarith
  rw [P.dualObj_sub_primalObj_of_feasible hx.1 hw]
  have hpoly : 0 ≤ (P.h - P.G *ᵥ x) ⬝ᵥ w.β :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hx.2.1 i)) (hw.1 i)
  have hsoc : 0 ≤ ∑ k : κ, (((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ w.μ k + (P.d k ⬝ᵥ x + P.e k) * w.θ k) :=
    Finset.sum_nonneg fun k _ ↦ socSlack_nonneg (hx.2.2 k) (hw.2.1 k)
  exact add_nonneg hpoly hsoc

/-- **Unconditional `EReal` weak SOCP duality**: `P.primalOptVal ≤ P.dualOptVal`. -/
theorem primalOptVal_le_dualOptVal (P : MixedSOCPProgram n mₑ mᵢ κ ℓ) :
    P.primalOptVal ≤ P.dualOptVal :=
  primalOptVal_le_iff.mpr fun _ hx ↦
    le_dualOptVal_iff.mpr fun _ hw ↦ EReal.coe_le_coe_iff.mpr (P.weak_duality hx hw)

/-- Zero-gap optimality characterization: `x` is primal optimal, `w` is dual optimal, and
`P.primalOptVal = P.dualOptVal` if and only if `x` is primal feasible, `w` is dual feasible, and
`P.c ⬝ᵥ x = P.dualObj w`. -/
theorem isPrimalOptimal_and_isDualOptimal_and_eq_iff {P : MixedSOCPProgram n mₑ mᵢ κ ℓ}
    {x : n → ℝ} {w : MixedSOCPDualVars mₑ mᵢ κ ℓ} :
    (P.IsPrimalOptimal x ∧ P.IsDualOptimal w ∧ P.primalOptVal = P.dualOptVal) ↔
      (P.IsPrimalFeasible x ∧ P.IsDualFeasible w ∧ P.c ⬝ᵥ x = P.dualObj w) := by
  refine ⟨fun ⟨hxOpt, hwOpt, heq⟩ ↦ ?_, fun ⟨hx, hw, hval⟩ ↦ ?_⟩
  · obtain ⟨hx, hp⟩ := isPrimalOptimal_iff_primalOptVal_eq.mp hxOpt
    obtain ⟨hw, hd⟩ := isDualOptimal_iff_dualOptVal_eq.mp hwOpt
    exact ⟨hx, hw, EReal.coe_eq_coe_iff.mp (hp.symm.trans (heq.trans hd))⟩
  · have hxOpt : P.IsPrimalOptimal x :=
      ⟨hx, fun x' hx' ↦ hval.symm ▸ P.weak_duality hx' hw⟩
    have hwOpt : P.IsDualOptimal w :=
      ⟨hw, fun w' hw' ↦ hval ▸ P.weak_duality hx hw'⟩
    have hp := (isPrimalOptimal_iff_primalOptVal_eq.mp hxOpt).2
    have hd := (isDualOptimal_iff_dualOptVal_eq.mp hwOpt).2
    exact ⟨hxOpt, hwOpt, hp.trans ((congrArg Real.toEReal hval).trans hd.symm)⟩

/-- Complementary-slackness characterization of zero-gap primal–dual optimality. -/
theorem complementary_slackness_iff {P : MixedSOCPProgram n mₑ mᵢ κ ℓ}
    {x : n → ℝ} {w : MixedSOCPDualVars mₑ mᵢ κ ℓ} :
    (P.IsPrimalOptimal x ∧ P.IsDualOptimal w ∧ P.primalOptVal = P.dualOptVal) ↔
      (P.IsPrimalFeasible x ∧ P.IsDualFeasible w ∧ (P.h - P.G *ᵥ x) ⬝ᵥ w.β = 0 ∧
        ∀ k : κ, ((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ w.μ k + (P.d k ⬝ᵥ x + P.e k) * w.θ k = 0) := by
  rw [isPrimalOptimal_and_isDualOptimal_and_eq_iff]
  refine ⟨fun ⟨hx, hw, hval⟩ ↦ ?_, fun ⟨hx, hw, hpoly0, hsoc0⟩ ↦ ?_⟩
  · have hgap : P.dualObj w - P.c ⬝ᵥ x = 0 := by linarith
    rw [P.dualObj_sub_primalObj_of_feasible hx.1 hw] at hgap
    have hpoly_nn : 0 ≤ (P.h - P.G *ᵥ x) ⬝ᵥ w.β :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hx.2.1 i)) (hw.1 i)
    have hsoc_nn : ∀ k : κ,
        0 ≤ ((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ w.μ k + (P.d k ⬝ᵥ x + P.e k) * w.θ k :=
      fun k ↦ socSlack_nonneg (hx.2.2 k) (hw.2.1 k)
    have hsum_nn : 0 ≤ ∑ k : κ,
        (((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ w.μ k + (P.d k ⬝ᵥ x + P.e k) * w.θ k) :=
      Finset.sum_nonneg fun k _ ↦ hsoc_nn k
    have hpoly0 : (P.h - P.G *ᵥ x) ⬝ᵥ w.β = 0 := by linarith
    have hsum0 : ∑ k : κ,
        (((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ w.μ k + (P.d k ⬝ᵥ x + P.e k) * w.θ k) = 0 := by linarith
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hsoc_nn k).mp hsum0
    exact ⟨hx, hw, hpoly0, fun k ↦ hall0 k (Finset.mem_univ k)⟩
  · refine ⟨hx, hw, ?_⟩
    have hgap := P.dualObj_sub_primalObj_of_feasible hx.1 hw
    rw [hpoly0, zero_add, Finset.sum_eq_zero fun k _ ↦ hsoc0 k] at hgap
    linarith

end WeakDuality

/-! ### Refined Slater strong duality, threshold certificate, and dual attainment -/

section RefinedSlaterSteps
variable {n mₑ mᵢ κ : Type*} {ℓ : κ → Type*}
  [Fintype n] [Fintype κ] [∀ k, Fintype (ℓ k)]

private lemma continuous_finset_sum_aux {X α : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (fun y ↦ f a y)) :
    Continuous (fun y ↦ ∑ a ∈ s, f a y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma nonneg_of_forall_pos_add_mul_nonneg {a b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → 0 ≤ a + ε * b) : 0 ≤ a := by
  by_contra ha; push Not at ha
  have hb1 : 0 < |b| + 1 := by positivity
  let ε : ℝ := (-a / 2) / (|b| + 1)
  have hε : 0 < ε := div_pos (by linarith) hb1
  have hle : ε * b ≤ ε * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) hε.le
  have hlt : ε * (|b| + 1) = -a / 2 := div_mul_cancel₀ (-a / 2) hb1.ne'
  nlinarith [h ε hε, abs_nonneg b]

/-- Step A of refined Slater duality: disjoint-zero convex separation on the cone-epigraph set over
the polyhedral domain `{x | P.A *ᵥ x = P.b ∧ P.G *ᵥ x ≤ P.h}` produces nonnegative multipliers
`θ : κ → ℝ` penalizing the conic residuals uniformly on `{x | P.A *ᵥ x = P.b ∧ P.G *ᵥ x ≤ P.h}`. -/
private lemma stepA_exists_soc_multipliers {P : MixedSOCPProgram n mₑ mᵢ κ ℓ}
    (hs : P.HasRefinedSlater) {z : ℝ}
    (hbound : ∀ x : n → ℝ, P.IsPrimalFeasible x → P.c ⬝ᵥ x ≤ z) :
    ∃ θ : κ → ℝ, (∀ k : κ, 0 ≤ θ k) ∧
      ∀ x : n → ℝ, P.A *ᵥ x = P.b → P.G *ᵥ x ≤ P.h →
        0 ≤ z - P.c ⬝ᵥ x +
          ∑ k : κ, θ k * (‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x + P.m k)‖ - (P.d k ⬝ᵥ x + P.e k)) := by
  classical
  obtain ⟨x₀, hx₀A, hx₀G, hx₀M⟩ := hs
  let Poly : Set (n → ℝ) := {x | P.A *ᵥ x = P.b ∧ P.G *ᵥ x ≤ P.h}
  have hx₀Poly : x₀ ∈ Poly := ⟨hx₀A, hx₀G⟩
  let ϕ (k : κ) (x : n → ℝ) : ℝ :=
    ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x + P.m k)‖ - (P.d k ⬝ᵥ x + P.e k)
  have hϕ_conv (k : κ) (x₁ x₂ : n → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      ϕ k (a • x₁ + b • x₂) ≤ a * ϕ k x₁ + b * ϕ k x₂ := by
    have hnorm := P.norm_toLp_affine_combo_le k x₁ x₂ ha hb hab
    have hdot : P.d k ⬝ᵥ (a • x₁ + b • x₂) + P.e k =
        a * (P.d k ⬝ᵥ x₁ + P.e k) + b * (P.d k ⬝ᵥ x₂ + P.e k) := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      calc a * (P.d k ⬝ᵥ x₁) + b * (P.d k ⬝ᵥ x₂) + P.e k
          = a * (P.d k ⬝ᵥ x₁) + b * (P.d k ⬝ᵥ x₂) + (a + b) * P.e k := by rw [hab, one_mul]
        _ = a * (P.d k ⬝ᵥ x₁ + P.e k) + b * (P.d k ⬝ᵥ x₂ + P.e k) := by ring
    dsimp only [ϕ]; linarith
  let W : Set (EuclideanSpace ℝ (κ ⊕ Unit)) :=
    {w | ∃ (u : κ → ℝ) (t : ℝ), w = WithLp.toLp 2 (Sum.elim u (fun _ ↦ t)) ∧
      ∃ x ∈ Poly, (∀ k : κ, ϕ k x ≤ u k) ∧ z - P.c ⬝ᵥ x < t}
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨u₁, t₁, rfl, x₁, hx₁, hu₁, ht₁⟩ _ ⟨u₂, t₂, rfl, x₂, hx₂, hu₂, ht₂⟩ a b ha hb hab
    refine ⟨a • u₁ + b • u₂, a * t₁ + b * t₂, ?_, a • x₁ + b • x₂,
      P.convex_polyhedralSlice hx₁ hx₂ ha hb hab, fun k ↦ ?_, ?_⟩
    · ext j; cases j <;> simp
    · exact (hϕ_conv k x₁ x₂ ha hb hab).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hu₁ k) ha) (mul_le_mul_of_nonneg_left (hu₂ k) hb))
    · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hz_eq : z - (a * (P.c ⬝ᵥ x₁) + b * (P.c ⬝ᵥ x₂)) =
          a * (z - P.c ⬝ᵥ x₁) + b * (z - P.c ⬝ᵥ x₂) := by
        calc z - (a * (P.c ⬝ᵥ x₁) + b * (P.c ⬝ᵥ x₂))
            = (a + b) * z - (a * (P.c ⬝ᵥ x₁) + b * (P.c ⬝ᵥ x₂)) := by rw [hab, one_mul]
          _ = a * (z - P.c ⬝ᵥ x₁) + b * (z - P.c ⬝ᵥ x₂) := by ring
      rw [hz_eq]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_add] at hab; subst hab; linarith
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht₁ ha')
          (mul_le_mul_of_nonneg_left ht₂.le hb)
  have hW_ne : W.Nonempty :=
    ⟨WithLp.toLp 2 (Sum.elim (fun k ↦ ϕ k x₀) (fun _ ↦ z - P.c ⬝ᵥ x₀ + 1)),
      fun k ↦ ϕ k x₀, z - P.c ⬝ᵥ x₀ + 1, rfl, x₀, hx₀Poly, fun _ ↦ le_rfl, by linarith⟩
  have h0_notMem : (0 : EuclideanSpace ℝ (κ ⊕ Unit)) ∉ W := by
    rintro ⟨u, t, heq, x, ⟨hxA, hxG⟩, hu, ht⟩
    have hu0 : ∀ k : κ, u k = 0 := fun k ↦ by
      have hk := congrArg (fun v : EuclideanSpace ℝ (κ ⊕ Unit) ↦ v.ofLp (Sum.inl k)) heq.symm
      simpa using hk
    have ht0 : t = 0 := by
      have hunit := congrArg (fun v : EuclideanSpace ℝ (κ ⊕ Unit) ↦ v.ofLp (Sum.inr ())) heq.symm
      simpa using hunit
    have hxFeas : P.IsPrimalFeasible x := ⟨hxA, hxG, fun k ↦ by
      have hk := hu k; rw [hu0 k] at hk; dsimp only [ϕ] at hk; linarith⟩
    linarith [hbound x hxFeas]
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_notMem
  let θ₀ : κ → ℝ := fun k ↦ v.ofLp (Sum.inl k)
  let τ : ℝ := v.ofLp (Sum.inr ())
  have hsep {u : κ → ℝ} {t : ℝ} {x : n → ℝ} (hx : x ∈ Poly)
      (hu : ∀ k : κ, ϕ k x ≤ u k) (ht : z - P.c ⬝ᵥ x < t) :
      0 ≤ (∑ k : κ, θ₀ k * u k) + τ * t := by
    have hmem : WithLp.toLp 2 (Sum.elim u (fun _ ↦ t)) ∈ W := ⟨u, t, rfl, x, hx, hu, ht⟩
    have hle := hvW _ hmem
    rw [PiLp.inner_apply, Fintype.sum_sum_type] at hle
    simpa [θ₀, τ, mul_comm] using hle
  have hθ₀_nonneg (k₀ : κ) : 0 ≤ θ₀ k₀ := by
    by_contra hneg; push Not at hneg
    let B : ℝ := (∑ k : κ, θ₀ k * ϕ k x₀) + τ * (z - P.c ⬝ᵥ x₀ + 1)
    let s : ℝ := (|B| + 1) / (-θ₀ k₀)
    have hs_pos : 0 < s := div_pos (by positivity) (neg_pos.mpr hneg)
    have hle := hsep (u := fun k ↦ ϕ k x₀ + if k = k₀ then s else 0)
      (t := z - P.c ⬝ᵥ x₀ + 1) hx₀Poly
      (fun k ↦ by split_ifs <;> linarith) (by linarith)
    have hsum_add : (∑ k : κ, θ₀ k * (ϕ k x₀ + if k = k₀ then s else 0)) =
        (∑ k : κ, θ₀ k * ϕ k x₀) + θ₀ k₀ * s := by
      simp [mul_add, Finset.sum_add_distrib, mul_ite]
    have hcancel : θ₀ k₀ * s = -(|B| + 1) := by
      have hne : θ₀ k₀ ≠ 0 := hneg.ne
      dsimp only [s]; field_simp
    linarith [le_abs_self B]
  have hτ_nonneg : 0 ≤ τ := by
    by_contra hneg; push Not at hneg
    let B : ℝ := (∑ k : κ, θ₀ k * ϕ k x₀) + τ * (z - P.c ⬝ᵥ x₀ + 1)
    let s : ℝ := (|B| + 1) / (-τ)
    have hs_pos : 0 < s := div_pos (by positivity) (neg_pos.mpr hneg)
    have hle := hsep (u := fun k ↦ ϕ k x₀) (t := z - P.c ⬝ᵥ x₀ + 1 + s)
      hx₀Poly (fun _ ↦ le_rfl) (by linarith)
    have hcancel : τ * s = -(|B| + 1) := by
      have hne : τ ≠ 0 := hneg.ne
      dsimp only [s]; field_simp
    linarith [le_abs_self B]
  have hpen (x : n → ℝ) (hx : x ∈ Poly) :
      0 ≤ (∑ k : κ, θ₀ k * ϕ k x) + τ * (z - P.c ⬝ᵥ x) :=
    nonneg_of_forall_pos_add_mul_nonneg (b := τ) fun ε hε ↦ by
      have hle := hsep (u := fun k ↦ ϕ k x) (t := z - P.c ⬝ᵥ x + ε) hx
        (fun _ ↦ le_rfl) (by linarith)
      linarith
  have hτ_pos : 0 < τ := by
    refine lt_of_le_of_ne hτ_nonneg fun hτ0 ↦ ?_
    have h0_le : 0 ≤ ∑ k : κ, θ₀ k * ϕ k x₀ := by
      simpa [← hτ0] using hpen x₀ hx₀Poly
    have hterm_nonpos (k : κ) : θ₀ k * ϕ k x₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hθ₀_nonneg k) (sub_lt_zero.mpr (hx₀M k)).le
    have hterm_zero : ∀ k : κ, θ₀ k = 0 := fun k ↦ by
      have hneg_all : ∑ j : κ, -(θ₀ j * ϕ j x₀) = 0 := by
        rw [Finset.sum_neg_distrib, neg_eq_zero]
        exact le_antisymm (Finset.sum_nonpos fun j _ ↦ hterm_nonpos j) h0_le
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ neg_nonneg.mpr (hterm_nonpos j)).mp
        hneg_all k (Finset.mem_univ k)
      have hmul0 : θ₀ k * ϕ k x₀ = 0 := neg_eq_zero.mp hj0
      exact (mul_eq_zero.mp hmul0).resolve_right (sub_lt_zero.mpr (hx₀M k)).ne
    apply hv0
    ext j
    rcases j with k | ⟨⟩
    · exact hterm_zero k
    · exact hτ0.symm
  refine ⟨fun k ↦ τ⁻¹ * θ₀ k, fun k ↦ mul_nonneg (inv_nonneg.mpr hτ_pos.le) (hθ₀_nonneg k),
    fun x hAx hGx ↦ ?_⟩
  have hp := mul_nonneg (inv_nonneg.mpr hτ_pos.le) (hpen x ⟨hAx, hGx⟩)
  have hrewrite : τ⁻¹ * ((∑ k : κ, θ₀ k * ϕ k x) + τ * (z - P.c ⬝ᵥ x)) =
      z - P.c ⬝ᵥ x + ∑ k : κ, (τ⁻¹ * θ₀ k) * ϕ k x := by
    rw [mul_add, Finset.mul_sum, inv_mul_cancel_left₀ hτ_pos.ne', add_comm]
    refine congrArg (z - P.c ⬝ᵥ x + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
  rwa [hrewrite] at hp

/-- Dual norm attainment in `EuclideanSpace ℝ ι`: for `0 ≤ θ` and any `q : ι → ℝ`, there exists
`u` in the closed Euclidean ball of radius `θ` achieving `-q ⬝ᵥ u = θ * ‖WithLp.toLp 2 q‖`. -/
private lemma exists_dual_ball_maximizer {ι : Type*} [Fintype ι] (q : ι → ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ ≤ θ ∧ -(q ⬝ᵥ u.ofLp) = θ * ‖WithLp.toLp 2 q‖ := by
  let qLp : EuclideanSpace ℝ ι := WithLp.toLp 2 q
  by_cases hq : qLp = 0
  · refine ⟨0, by simpa using hθ, ?_⟩
    have hnorm : ‖qLp‖ = 0 := by rw [hq, norm_zero]
    simp [qLp, hnorm]
  · have hq_pos : 0 < ‖qLp‖ := norm_pos_iff.mpr hq
    refine ⟨(-(θ / ‖qLp‖)) • qLp, ?_, ?_⟩
    · rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hθ hq_pos.le),
        div_mul_cancel₀ θ hq_pos.ne']
    · have hdot : q ⬝ᵥ ((-(θ / ‖qLp‖)) • qLp).ofLp = -(θ / ‖qLp‖) * ‖qLp‖ ^ 2 := by
        rw [dotProduct_eq_inner_toLp,
          show WithLp.toLp 2 ((-(θ / ‖qLp‖)) • qLp).ofLp = (-(θ / ‖qLp‖)) • qLp from rfl]
        change inner ℝ qLp ((-(θ / ‖qLp‖)) • qLp) = -(θ / ‖qLp‖) * ‖qLp‖ ^ 2
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hdot]; field_simp [hq_pos.ne']; ring

/-- Step B of refined Slater duality: Sion's minimax quantifier swap over the polyhedral domain and
the compact product of closed Euclidean balls yields a uniform conic multiplier family `μ`. -/
private lemma stepB_exists_uniform_conic_dual {P : MixedSOCPProgram n mₑ mᵢ κ ℓ}
    {θ : κ → ℝ} (hθ : ∀ k : κ, 0 ≤ θ k) {z : ℝ}
    (hpen : ∀ x : n → ℝ, P.A *ᵥ x = P.b → P.G *ᵥ x ≤ P.h →
      0 ≤ z - P.c ⬝ᵥ x +
        ∑ k : κ, θ k * (‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x + P.m k)‖ - (P.d k ⬝ᵥ x + P.e k))) :
    ∃ μ : ∀ k : κ, ℓ k → ℝ, (∀ k : κ, ‖WithLp.toLp 2 (μ k)‖ ≤ θ k) ∧
      ∀ x : n → ℝ, P.A *ᵥ x = P.b → P.G *ᵥ x ≤ P.h →
        (P.c + ∑ k : κ, (P.M k *ᵥ μ k + θ k • P.d k)) ⬝ᵥ x ≤
          z - ∑ k : κ, (P.m k ⬝ᵥ μ k + P.e k * θ k) := by
  let Poly : Set (n → ℝ) := {x | P.A *ᵥ x = P.b ∧ P.G *ᵥ x ≤ P.h}
  let Y : Set (∀ k : κ, EuclideanSpace ℝ (ℓ k)) :=
    Set.pi Set.univ fun k : κ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (ℓ k)) (θ k)
  let L (x : n → ℝ) (u : ∀ k : κ, EuclideanSpace ℝ (ℓ k)) : ℝ :=
    z - P.c ⬝ᵥ x +
      ∑ k : κ, (-(((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ (u k).ofLp) - θ k * (P.d k ⬝ᵥ x + P.e k))
  have hY_ne : Y.Nonempty := ⟨0, fun k _ ↦ by simpa using hθ k⟩
  have hY_conv : Convex ℝ Y := convex_pi fun k _ ↦ convex_closedBall 0 (θ k)
  have hY_comp : IsCompact Y := isCompact_univ_pi fun k ↦ isCompact_closedBall 0 (θ k)
  have hL_x_eq (u : ∀ k : κ, EuclideanSpace ℝ (ℓ k)) (x : n → ℝ) :
      L x u = (z - ∑ k : κ, (P.m k ⬝ᵥ (u k).ofLp + P.e k * θ k)) -
        (P.c + ∑ k : κ, (P.M k *ᵥ (u k).ofLp + θ k • P.d k)) ⬝ᵥ x := by
    have hsum : (∑ k : κ, (P.M k *ᵥ (u k).ofLp + θ k • P.d k)) ⬝ᵥ x =
        ∑ k : κ, (((P.M k)ᵀ *ᵥ x) ⬝ᵥ (u k).ofLp + θ k * (P.d k ⬝ᵥ x)) := by
      rw [sum_dotProduct_univ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul,
        dotProduct_comm (P.M k *ᵥ (u k).ofLp), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [add_dotProduct, hsum]
    dsimp only [L]
    have hcomb : -(∑ k : κ, (P.m k ⬝ᵥ (u k).ofLp + P.e k * θ k)) -
          ∑ k : κ, (((P.M k)ᵀ *ᵥ x) ⬝ᵥ (u k).ofLp + θ k * (P.d k ⬝ᵥ x)) =
        ∑ k : κ, (-(((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ (u k).ofLp) -
          θ k * (P.d k ⬝ᵥ x + P.e k)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_dotProduct]; ring
    linarith [hcomb]
  have hcont_x (u : ∀ k : κ, EuclideanSpace ℝ (ℓ k)) (_ : u ∈ Y) :
      ContinuousOn (fun x ↦ L x u) Poly := by
    have hcont : Continuous (fun x : n → ℝ ↦ L x u) := by
      simp_rw [hL_x_eq u, dotProduct]
      refine continuous_const.sub ?_
      exact continuous_finset_sum_aux (X := n → ℝ) Finset.univ
        (fun i x ↦ (P.c + ∑ k : κ, (P.M k *ᵥ (u k).ofLp + θ k • P.d k)) i * x i)
        fun i _ ↦ continuous_const.mul (continuous_apply i)
    exact hcont.continuousOn
  have hconv_x (u : ∀ k : κ, EuclideanSpace ℝ (ℓ k)) (_ : u ∈ Y) :
      ConvexOn ℝ Poly (fun x ↦ L x u) := by
    refine ⟨P.convex_polyhedralSlice, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [hL_x_eq u, smul_eq_mul, dotProduct_add, dotProduct_smul]
    calc z - ∑ k : κ, (P.m k ⬝ᵥ (u k).ofLp + P.e k * θ k) -
          (a * ((P.c + ∑ k : κ, (P.M k *ᵥ (u k).ofLp + θ k • P.d k)) ⬝ᵥ x₁) +
            b * ((P.c + ∑ k : κ, (P.M k *ᵥ (u k).ofLp + θ k • P.d k)) ⬝ᵥ x₂))
        = (a + b) * (z - ∑ k : κ, (P.m k ⬝ᵥ (u k).ofLp + P.e k * θ k)) -
          (a * ((P.c + ∑ k : κ, (P.M k *ᵥ (u k).ofLp + θ k • P.d k)) ⬝ᵥ x₁) +
            b * ((P.c + ∑ k : κ, (P.M k *ᵥ (u k).ofLp + θ k • P.d k)) ⬝ᵥ x₂)) := by
          rw [hab, one_mul]
      _ ≤ a * (z - ∑ k : κ, (P.m k ⬝ᵥ (u k).ofLp + P.e k * θ k) -
            (P.c + ∑ k : κ, (P.M k *ᵥ (u k).ofLp + θ k • P.d k)) ⬝ᵥ x₁) +
          b * (z - ∑ k : κ, (P.m k ⬝ᵥ (u k).ofLp + P.e k * θ k) -
            (P.c + ∑ k : κ, (P.M k *ᵥ (u k).ofLp + θ k • P.d k)) ⬝ᵥ x₂) := by linarith
  have hcont_y (x : n → ℝ) (_ : x ∈ Poly) : ContinuousOn (fun u ↦ L x u) Y := by
    have hcont : Continuous (fun u : ∀ k : κ, EuclideanSpace ℝ (ℓ k) ↦ L x u) := by
      refine continuous_const.add (continuous_finset_sum_aux
        (X := ∀ k : κ, EuclideanSpace ℝ (ℓ k)) Finset.univ
        (fun k u ↦ -(((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ (u k).ofLp) - θ k * (P.d k ⬝ᵥ x + P.e k))
        fun k _ ↦ ?_)
      refine (Continuous.neg ?_).sub continuous_const
      have hcoord : ∀ j : ℓ k,
          Continuous (fun u : ∀ k : κ, EuclideanSpace ℝ (ℓ k) ↦ (u k).ofLp j) := fun j ↦
        (PiLp.continuous_apply 2 (fun _ : ℓ k ↦ ℝ) j).comp (continuous_apply k)
      simp_rw [dotProduct]
      exact continuous_finset_sum_aux (X := ∀ k : κ, EuclideanSpace ℝ (ℓ k)) Finset.univ
        (fun j u ↦ ((P.M k)ᵀ *ᵥ x + P.m k) j * (u k).ofLp j)
        fun j _ ↦ continuous_const.mul (hcoord j)
    exact hcont.continuousOn
  have hconc_y (x : n → ℝ) (_ : x ∈ Poly) : ConcaveOn ℝ Y (fun u ↦ L x u) := by
    refine ⟨hY_conv, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only [L]
    have hlin : ∑ k : κ, (-(((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ ((a • u₁ + b • u₂) k).ofLp) -
          θ k * (P.d k ⬝ᵥ x + P.e k)) =
        a * ∑ k : κ, (-(((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ (u₁ k).ofLp) -
            θ k * (P.d k ⬝ᵥ x + P.e k)) +
          b * ∑ k : κ, (-(((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ (u₂ k).ofLp) -
            θ k * (P.d k ⬝ᵥ x + P.e k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change -(((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ (a • (u₁ k).ofLp + b • (u₂ k).ofLp)) -
          θ k * (P.d k ⬝ᵥ x + P.e k) = _
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      calc -(a * (((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ (u₁ k).ofLp) +
              b * (((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ (u₂ k).ofLp)) -
            θ k * (P.d k ⬝ᵥ x + P.e k)
          = -(a * (((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ (u₁ k).ofLp) +
              b * (((P.M k)ᵀ *ᵥ x + P.m k) ⬝ᵥ (u₂ k).ofLp)) -
            (a + b) * (θ k * (P.d k ⬝ᵥ x + P.e k)) := by rw [hab, one_mul]
        _ = _ := by ring
    simp only [smul_eq_mul]
    linarith [show z - P.c ⬝ᵥ x = (a + b) * (z - P.c ⬝ᵥ x) by rw [hab, one_mul], hlin]
  have hforall_exists : ∀ x ∈ Poly, ∃ u ∈ Y, (0 : ℝ) ≤ L x u := by
    rintro x ⟨hAx, hGx⟩
    choose u hu_norm hu_eq using fun k : κ ↦
      exists_dual_ball_maximizer ((P.M k)ᵀ *ᵥ x + P.m k) (hθ k)
    refine ⟨u, fun k _ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hu_norm k, ?_⟩
    have hL_val : L x u = z - P.c ⬝ᵥ x +
        ∑ k : κ, θ k * (‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x + P.m k)‖ - (P.d k ⬝ᵥ x + P.e k)) := by
      dsimp only [L]
      refine congrArg (z - P.c ⬝ᵥ x + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [hu_eq k]; ring
    rw [hL_val]
    exact hpen x hAx hGx
  obtain ⟨uStar, huStarY, hLuStar⟩ :=
    (forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
      hY_ne hY_conv hY_comp hcont_x hconv_x hcont_y hconc_y).mp hforall_exists
  refine ⟨fun k ↦ (uStar k).ofLp, fun k ↦ ?_, fun x hAx hGx ↦ ?_⟩
  · have hk := huStarY k (Set.mem_univ k)
    simpa [Metric.mem_closedBall, dist_zero_right] using hk
  · have h0 := hLuStar x ⟨hAx, hGx⟩
    rw [hL_x_eq uStar x] at h0
    linarith

end RefinedSlaterSteps

section RefinedSlater
variable {n mₑ mᵢ κ : Type*} {ℓ : κ → Type*}
  [Fintype n] [Fintype mₑ] [Fintype mᵢ] [Fintype κ] [∀ k, Fintype (ℓ k)]

/-- Step C of refined Slater duality: splitting `A *ᵥ x = b` into `A *ᵥ x ≤ b` and `-A *ᵥ x ≤ -b`
alongside `G *ᵥ x ≤ h` and applying `Matrix.farkas_affine` extracts `(ν, β)` with `0 ≤ β`. -/
private lemma stepC_polyhedral_farkas {A : Matrix mₑ n ℝ} {b : mₑ → ℝ}
    {G : Matrix mᵢ n ℝ} {h : mᵢ → ℝ}
    (hfeas : ∃ x : n → ℝ, A *ᵥ x = b ∧ G *ᵥ x ≤ h) (cTil : n → ℝ) (δ : ℝ)
    (hvalid : ∀ x : n → ℝ, A *ᵥ x = b → G *ᵥ x ≤ h → cTil ⬝ᵥ x ≤ δ) :
    ∃ (ν : mₑ → ℝ) (β : mᵢ → ℝ), 0 ≤ β ∧ Aᵀ *ᵥ ν + Gᵀ *ᵥ β = cTil ∧ b ⬝ᵥ ν + h ⬝ᵥ β ≤ δ := by
  let Apoly : Matrix ((mₑ ⊕ mₑ) ⊕ mᵢ) n ℝ :=
    Matrix.of fun r j ↦
      match r with
      | Sum.inl (Sum.inl i) => A i j
      | Sum.inl (Sum.inr i) => -A i j
      | Sum.inr i => G i j
  let bpoly : (mₑ ⊕ mₑ) ⊕ mᵢ → ℝ :=
    Sum.elim (Sum.elim b (-b)) h
  have hmem_iff (x : n → ℝ) : Apoly *ᵥ x ≤ bpoly ↔ A *ᵥ x = b ∧ G *ᵥ x ≤ h := by
    refine ⟨fun hx ↦ ⟨funext fun i ↦ ?_, fun k ↦ hx (Sum.inr k)⟩, fun ⟨hAx, hGx⟩ r ↦ ?_⟩
    · have h₁ : (A *ᵥ x) i ≤ b i := by
        simpa [Apoly, bpoly, Matrix.mulVec] using hx (Sum.inl (Sum.inl i))
      have h₂ : -((A *ᵥ x) i) ≤ -b i := by
        simpa [Apoly, bpoly, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] using
          hx (Sum.inl (Sum.inr i))
      linarith
    · rcases r with (i | i) | k
      · have hi := congrFun hAx i
        simpa [Apoly, bpoly, Matrix.mulVec] using hi.le
      · have hi := congrFun hAx i
        have hneg : -(A *ᵥ x) i ≤ -b i := by linarith
        simpa [Apoly, bpoly, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] using hneg
      · exact hGx k
  obtain ⟨x₀, hx₀A, hx₀G⟩ := hfeas
  have hne_poly : ∃ x : n → ℝ, Apoly *ᵥ x ≤ bpoly := ⟨x₀, (hmem_iff x₀).mpr ⟨hx₀A, hx₀G⟩⟩
  have himp : ∀ x : n → ℝ, Apoly *ᵥ x ≤ bpoly → cTil ⬝ᵥ x ≤ δ := fun x hx ↦
    let ⟨hAx, hGx⟩ := (hmem_iff x).mp hx
    hvalid x hAx hGx
  obtain ⟨u, hu_nonneg, hu_eq, hu_le⟩ := (Matrix.farkas_affine hne_poly cTil δ).mp himp
  let uPos : mₑ → ℝ := fun i ↦ u (Sum.inl (Sum.inl i))
  let uNeg : mₑ → ℝ := fun i ↦ u (Sum.inl (Sum.inr i))
  let β : mᵢ → ℝ := fun k ↦ u (Sum.inr k)
  refine ⟨uPos - uNeg, β, fun k ↦ hu_nonneg (Sum.inr k), ?_, ?_⟩
  · ext j
    have hj := congrFun hu_eq j
    simp only [Apoly, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      Matrix.of_apply, Pi.add_apply, Pi.sub_apply, mul_sub, neg_mul, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib] at hj ⊢
    dsimp only [uPos, uNeg, β]
    linarith
  · simp only [bpoly, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hu_le
    have hsplit : b ⬝ᵥ (uPos - uNeg) + h ⬝ᵥ β =
        (∑ i : mₑ, uPos i * b i) - (∑ i : mₑ, uNeg i * b i) + ∑ k : mᵢ, β k * h k := by
      simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have h₁ : (∑ i : mₑ, b i * uPos i) = ∑ i : mₑ, uPos i * b i :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h₂ : (∑ i : mₑ, b i * uNeg i) = ∑ i : mₑ, uNeg i * b i :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h₃ : (∑ k : mᵢ, h k * β k) = ∑ k : mᵢ, β k * h k :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    linarith

/-- **Core refined Slater threshold certificate theorem**: under `P.HasRefinedSlater`, any real
upper bound `z` valid on all primal-feasible points is certified by a dual-feasible tuple `w` with
`P.dualObj w ≤ z`. -/
theorem HasRefinedSlater.exists_dualObj_le_of_forall_primalObj_le
    {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} (hs : P.HasRefinedSlater) {z : ℝ}
    (hbound : ∀ x : n → ℝ, P.IsPrimalFeasible x → P.c ⬝ᵥ x ≤ z) :
    ∃ w : MixedSOCPDualVars mₑ mᵢ κ ℓ, P.IsDualFeasible w ∧ P.dualObj w ≤ z := by
  obtain ⟨θ, hθ_nn, hpen⟩ := stepA_exists_soc_multipliers hs hbound
  obtain ⟨μ, hμ_norm, hvalid⟩ := stepB_exists_uniform_conic_dual hθ_nn hpen
  obtain ⟨x₀, hx₀A, hx₀G, _⟩ := hs
  obtain ⟨ν, β, hβ_nn, hstat_eq, hobj_le⟩ :=
    stepC_polyhedral_farkas ⟨x₀, hx₀A, hx₀G⟩
      (P.c + ∑ k : κ, (P.M k *ᵥ μ k + θ k • P.d k))
      (z - ∑ k : κ, (P.m k ⬝ᵥ μ k + P.e k * θ k)) hvalid
  refine ⟨⟨ν, β, μ, θ⟩, ⟨hβ_nn, hμ_norm, ?_⟩, ?_⟩
  · ext j
    have hj := congrFun hstat_eq j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hj ⊢
    linarith
  · rw [dualObj_apply]; linarith

/-- **Refined Slater bidirectional threshold equivalence**: for every real threshold `z : ℝ`,
`P.c ⬝ᵥ x ≤ z` holds on all primal-feasible `x` if and only if some dual-feasible `w` satisfies
`P.dualObj w ≤ z`. -/
theorem HasRefinedSlater.forall_primalObj_le_iff_exists_dualObj_le
    {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} (hs : P.HasRefinedSlater) (z : ℝ) :
    (∀ x : n → ℝ, P.IsPrimalFeasible x → P.c ⬝ᵥ x ≤ z) ↔
      ∃ w : MixedSOCPDualVars mₑ mᵢ κ ℓ, P.IsDualFeasible w ∧ P.dualObj w ≤ z :=
  ⟨hs.exists_dualObj_le_of_forall_primalObj_le,
    fun ⟨_, hw, hwz⟩ _ hx ↦ (P.weak_duality hx hw).trans hwz⟩

/-- **Refined Slater dual attainment**: when the primal objective image is bounded above, there
exists a dual-optimal tuple `w` attaining
`P.dualObj w = sSup ((P.c ⬝ᵥ ·) '' {x | P.IsPrimalFeasible x})`. -/
theorem HasRefinedSlater.exists_isDualOptimal_of_bddAbove
    {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} (hs : P.HasRefinedSlater)
    (hbdd : BddAbove ((P.c ⬝ᵥ ·) '' {x : n → ℝ | P.IsPrimalFeasible x})) :
    ∃ w : MixedSOCPDualVars mₑ mᵢ κ ℓ, P.IsDualOptimal w ∧
      P.dualObj w = sSup ((P.c ⬝ᵥ ·) '' {x : n → ℝ | P.IsPrimalFeasible x}) := by
  let S : Set ℝ := (P.c ⬝ᵥ ·) '' {x : n → ℝ | P.IsPrimalFeasible x}
  obtain ⟨x₀, hx₀⟩ := hs.exists_isPrimalFeasible
  have hS_ne : S.Nonempty := ⟨P.c ⬝ᵥ x₀, x₀, hx₀, rfl⟩
  let z : ℝ := sSup S
  have hbound : ∀ x : n → ℝ, P.IsPrimalFeasible x → P.c ⬝ᵥ x ≤ z :=
    fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩
  obtain ⟨w, hwFeas, hwLe⟩ := hs.exists_dualObj_le_of_forall_primalObj_le hbound
  have hz_le_dual : ∀ w' : MixedSOCPDualVars mₑ mᵢ κ ℓ, P.IsDualFeasible w' → z ≤ P.dualObj w' :=
    fun w' hw' ↦ csSup_le hS_ne (by rintro _ ⟨x, hx, rfl⟩; exact P.weak_duality hx hw')
  have hwEq : P.dualObj w = z := le_antisymm hwLe (hz_le_dual w hwFeas)
  exact ⟨w, ⟨hwFeas, fun w' hw' ↦ hwEq ▸ hz_le_dual w' hw'⟩, hwEq⟩

/-- **Refined Slater strong SOCP duality in `EReal`**: unconditionally, `P.primalOptVal =
P.dualOptVal`. -/
theorem HasRefinedSlater.primalOptVal_eq_dualOptVal
    {P : MixedSOCPProgram n mₑ mᵢ κ ℓ} (hs : P.HasRefinedSlater) :
    P.primalOptVal = P.dualOptVal := by
  refine le_antisymm P.primalOptVal_le_dualOptVal ?_
  rcases eq_top_or_lt_top P.primalOptVal with htop | hfin
  · exact htop ▸ le_top
  · obtain ⟨x₀, hx₀⟩ := hs.exists_isPrimalFeasible
    have hbot : ⊥ < P.primalOptVal :=
      (EReal.bot_lt_coe (P.c ⬝ᵥ x₀)).trans_le (le_primalOptVal_of_isPrimalFeasible hx₀)
    let z : ℝ := P.primalOptVal.toReal
    have hz : P.primalOptVal = (z : EReal) := (EReal.coe_toReal hfin.ne hbot.ne').symm
    have hbound : ∀ x : n → ℝ, P.IsPrimalFeasible x → P.c ⬝ᵥ x ≤ z := fun x hx ↦
      EReal.coe_le_coe_iff.mp (hz ▸ le_primalOptVal_of_isPrimalFeasible hx)
    obtain ⟨w, hwFeas, hwLe⟩ := hs.exists_dualObj_le_of_forall_primalObj_le hbound
    exact (dualOptVal_le_of_isDualFeasible hwFeas).trans
      ((EReal.coe_le_coe_iff.mpr hwLe).trans_eq hz.symm)

end RefinedSlater

end MixedSOCPProgram

/-! ### Planar positive witness (tight polyhedral equality) and sharpness counterexample -/

section Witnesses

/-- Planar `Fin 2` SOCP program maximizing `x 0` subject to the tight polyhedral equality `x 1 = 0`,
tight polyhedral inequality `x 1 ≤ 0`, and unit Euclidean ball bound `‖WithLp.toLp 2 x‖ ≤ 1`. -/
def tightPolySOCPProgram : MixedSOCPProgram (Fin 2) (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) where
  c := fun i ↦ if i = 0 then 1 else 0
  A := Matrix.of fun _ j ↦ if j = 0 then 0 else 1
  b := 0
  G := Matrix.of fun _ j ↦ if j = 0 then 0 else 1
  h := 0
  M := fun _ ↦ 1
  m := fun _ ↦ 0
  d := fun _ ↦ 0
  e := fun _ ↦ 1

/-- Explicit dual-optimal multiplier tuple `(0, 0, (-1, 0), 1)` for `tightPolySOCPProgram`. -/
def tightPolySOCPDualOpt : MixedSOCPDualVars (Fin 1) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) where
  ν := 0
  β := 0
  μ := fun _ i ↦ if i = 0 then -1 else 0
  θ := fun _ ↦ 1

/-- **Tight-polyhedral positive witness**: `tightPolySOCPProgram` admits no point satisfying its
equality and strict polyhedral inequality `G *ᵥ x < h`, yet `HasRefinedSlater` holds at `0`,
`(1, 0)` is primal optimal, `tightPolySOCPDualOpt` is dual optimal, and
`primalOptVal = dualOptVal = 1`. -/
theorem tightPolySOCPProgram_refinedSlater_and_attainment :
    (¬ ∃ x : Fin 2 → ℝ, tightPolySOCPProgram.A *ᵥ x = tightPolySOCPProgram.b ∧
        ∀ i : Fin 1, (tightPolySOCPProgram.G *ᵥ x) i < tightPolySOCPProgram.h i) ∧
      tightPolySOCPProgram.HasRefinedSlater ∧
      tightPolySOCPProgram.IsPrimalOptimal (fun i ↦ if i = 0 then 1 else 0) ∧
      tightPolySOCPProgram.IsDualOptimal tightPolySOCPDualOpt ∧
      tightPolySOCPProgram.primalOptVal = 1 ∧
      tightPolySOCPProgram.dualOptVal = 1 := by
  let P := tightPolySOCPProgram
  let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let wStar := tightPolySOCPDualOpt
  have hno_strict : ¬ ∃ x : Fin 2 → ℝ, P.A *ᵥ x = P.b ∧
      ∀ i : Fin 1, (P.G *ᵥ x) i < P.h i := by
    rintro ⟨x, hAx, hGx⟩
    have hx1 : x 1 = 0 := by
      simpa [P, tightPolySOCPProgram, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hAx 0
    have hlt := hGx 0
    simp [P, tightPolySOCPProgram, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx1] at hlt
  have hslater : P.HasRefinedSlater := by
    refine ⟨0, by simp [P, tightPolySOCPProgram], by simp [P, tightPolySOCPProgram], fun k ↦ ?_⟩
    rw [Subsingleton.elim k 0]
    have hzero : (P.M 0)ᵀ *ᵥ (0 : Fin 2 → ℝ) + P.m 0 = 0 := by
      simp [P, tightPolySOCPProgram]
    rw [hzero]
    have hnorm0 : ‖WithLp.toLp 2 (0 : Fin 2 → ℝ)‖ = 0 := norm_zero
    rw [hnorm0]
    simp [P, tightPolySOCPProgram]
  have hxFeas : P.IsPrimalFeasible xStar := by
    refine ⟨?_, ?_, fun k ↦ ?_⟩
    · ext i; fin_cases i
      simp [P, tightPolySOCPProgram, xStar, Matrix.mulVec, dotProduct]
    · intro i; fin_cases i
      simp [P, tightPolySOCPProgram, xStar, Matrix.mulVec, dotProduct]
    · rw [Subsingleton.elim k 0]
      have hMx : (P.M 0)ᵀ *ᵥ xStar + P.m 0 = xStar := by
        simp [P, tightPolySOCPProgram]
      rw [hMx, EuclideanSpace.norm_eq]
      simp [P, tightPolySOCPProgram, xStar]
  have hwFeas : P.IsDualFeasible wStar := by
    refine ⟨fun _ ↦ le_rfl, fun _ ↦ ?_, ?_⟩
    · rw [EuclideanSpace.norm_eq]
      simp [wStar, tightPolySOCPDualOpt]
    · ext j; fin_cases j <;>
        simp [P, tightPolySOCPProgram, wStar, tightPolySOCPDualOpt]
  have hcx : P.c ⬝ᵥ xStar = 1 := by
    simp [P, tightPolySOCPProgram, xStar, dotProduct]
  have hdw : P.dualObj wStar = 1 := by
    simp [P, tightPolySOCPProgram, wStar, tightPolySOCPDualOpt, MixedSOCPProgram.dualObj_apply,
      dotProduct]
  obtain ⟨hxOpt, hwOpt, heqVal⟩ :=
    P.isPrimalOptimal_and_isDualOptimal_and_eq_iff.mpr ⟨hxFeas, hwFeas, hcx.trans hdw.symm⟩
  have hpVal : P.primalOptVal = 1 := by
    rw [(MixedSOCPProgram.isPrimalOptimal_iff_primalOptVal_eq.mp hxOpt).2, hcx]; rfl
  exact ⟨hno_strict, hslater, hxOpt, hwOpt, hpVal, heqVal.symm.trans hpVal⟩

/-- Planar `Fin 2` sharpness counterexample maximizing `x 0` subject to `x 1 ≤ 0` and the rotated
parabola second-order cone constraint `‖WithLp.toLp 2 (2 * x 0, x 1 - 1)‖ ≤ x 1 + 1`. -/
def rotatedParabolaSOCPProgram :
    MixedSOCPProgram (Fin 2) (Fin 0) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) where
  c := fun i ↦ if i = 0 then 1 else 0
  A := 0
  b := 0
  G := Matrix.of fun _ j ↦ if j = 0 then 0 else 1
  h := 0
  M := fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  m := fun _ j ↦ if j = 0 then 0 else -1
  d := fun _ j ↦ if j = 0 then 0 else 1
  e := fun _ ↦ 1

private lemma rotatedParabola_norm_sq (x : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 ((rotatedParabolaSOCPProgram.M 0)ᵀ *ᵥ x +
      rotatedParabolaSOCPProgram.m 0)‖ ^ 2 = (2 * x 0) ^ 2 + (x 1 - 1) ^ 2 := by
  have hvec : (rotatedParabolaSOCPProgram.M 0)ᵀ *ᵥ x + rotatedParabolaSOCPProgram.m 0 =
      fun j : Fin 2 ↦ if j = 0 then 2 * x 0 else x 1 - 1 := by
    ext j; fin_cases j <;>
      simp [rotatedParabolaSOCPProgram, Matrix.mulVec, dotProduct, sub_eq_add_neg]
  rw [hvec, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Fin.sum_univ_two]

private lemma rotatedParabola_primalFeasible_eq :
    {x : Fin 2 → ℝ | rotatedParabolaSOCPProgram.IsPrimalFeasible x} = {0} := by
  let P := rotatedParabolaSOCPProgram
  have hrhs (x : Fin 2 → ℝ) : P.d 0 ⬝ᵥ x + P.e 0 = x 1 + 1 := by
    simp [P, rotatedParabolaSOCPProgram, dotProduct]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hxG, hxM⟩ ↦ ?_, fun hx0 ↦ ?_⟩
  · have hx1_le : x 1 ≤ 0 := by
      simpa [P, rotatedParabolaSOCPProgram, Matrix.mulVec, dotProduct] using hxG 0
    have hle := hxM 0
    rw [hrhs x] at hle
    have hsq_le : ‖WithLp.toLp 2 ((P.M 0)ᵀ *ᵥ x + P.m 0)‖ ^ 2 ≤ (x 1 + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [rotatedParabola_norm_sq x] at hsq_le
    have hx1_0 : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    have hx0_0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
    ext j; fin_cases j <;> assumption
  · subst hx0
    refine ⟨by simp [rotatedParabolaSOCPProgram],
      by simp [rotatedParabolaSOCPProgram], fun k ↦ ?_⟩
    rw [Subsingleton.elim k 0, show rotatedParabolaSOCPProgram.d 0 ⬝ᵥ 0 +
      rotatedParabolaSOCPProgram.e 0 = 0 + 1 from hrhs 0]
    have hsq : ‖WithLp.toLp 2 ((rotatedParabolaSOCPProgram.M 0)ᵀ *ᵥ (0 : Fin 2 → ℝ) +
        rotatedParabolaSOCPProgram.m 0)‖ ^ 2 = 1 := by
      simpa using rotatedParabola_norm_sq 0
    have hn : ‖WithLp.toLp 2 ((rotatedParabolaSOCPProgram.M 0)ᵀ *ᵥ (0 : Fin 2 → ℝ) +
        rotatedParabolaSOCPProgram.m 0)‖ = 1 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ((rotatedParabolaSOCPProgram.M 0)ᵀ *ᵥ (0 : Fin 2 → ℝ) +
        rotatedParabolaSOCPProgram.m 0)), hsq]
    rw [hn]; norm_num

private lemma rotatedParabola_dualObj_pos
    (w : MixedSOCPDualVars (Fin 0) (Fin 1) (Fin 1) (fun _ ↦ Fin 2))
    (hw : rotatedParabolaSOCPProgram.IsDualFeasible w) :
    0 < rotatedParabolaSOCPProgram.dualObj w := by
  let P := rotatedParabolaSOCPProgram
  obtain ⟨_, hwNorm, hwStat⟩ := hw
  have hstat0 := congrFun hwStat 0
  simp [rotatedParabolaSOCPProgram, Matrix.mulVec, dotProduct] at hstat0
  have hu0 : w.μ 0 0 = -(1 / 2 : ℝ) := by linarith
  have hn_le : ‖WithLp.toLp 2 (w.μ 0)‖ ≤ w.θ 0 := hwNorm 0
  have hθ_nn : 0 ≤ w.θ 0 := (norm_nonneg _).trans hn_le
  have hsq_le : (w.μ 0 0) ^ 2 + (w.μ 0 1) ^ 2 ≤ (w.θ 0) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hn_le 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two] at h1
    simpa using h1
  have hobj_eq : P.dualObj w = w.θ 0 - w.μ 0 1 := by
    simp [P, rotatedParabolaSOCPProgram, MixedSOCPProgram.dualObj_apply, dotProduct,
      Fin.sum_univ_two]
    ring
  rw [hobj_eq]
  rw [hu0] at hsq_le
  by_cases hu1 : w.μ 0 1 ≤ 0
  · have hθ_pos : 0 < w.θ 0 := by nlinarith [sq_nonneg (w.μ 0 1)]
    linarith
  · push Not at hu1
    nlinarith

private lemma rotatedParabola_exists_dualObj_le {ε : ℝ} (hε : 0 < ε) :
    ∃ w : MixedSOCPDualVars (Fin 0) (Fin 1) (Fin 1) (fun _ ↦ Fin 2),
      rotatedParabolaSOCPProgram.IsDualFeasible w ∧ rotatedParabolaSOCPProgram.dualObj w ≤ ε := by
  let P := rotatedParabolaSOCPProgram
  let t : ℝ := 1 / (4 * ε)
  have ht_pos : 0 < t := by positivity
  let θt : ℝ := Real.sqrt (t ^ 2 + 1 / 4)
  have hθt_sq : θt ^ 2 = t ^ 2 + 1 / 4 := Real.sq_sqrt (by positivity)
  have hθt_pos : 0 < θt := Real.sqrt_pos.mpr (by positivity)
  let wt : MixedSOCPDualVars (Fin 0) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) :=
    { ν := 0
      β := fun _ ↦ t + θt
      μ := fun _ j ↦ if j = 0 then -(1 / 2 : ℝ) else t
      θ := fun _ ↦ θt }
  have hwt_feas : P.IsDualFeasible wt := by
    refine ⟨fun _ ↦ by dsimp [wt]; positivity, fun k ↦ ?_, ?_⟩
    · rw [Subsingleton.elim k 0, EuclideanSpace.norm_eq]
      have hsum : (∑ j : Fin 2, ‖wt.μ 0 j‖ ^ 2) = t ^ 2 + 1 / 4 := by
        simp [wt, Fin.sum_univ_two]
        ring
      rw [hsum]
    · ext j; fin_cases j <;>
        simp [P, rotatedParabolaSOCPProgram, wt, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hwt_obj : P.dualObj wt ≤ ε := by
    have hobj_eq : P.dualObj wt = θt - t := by
      simp [P, rotatedParabolaSOCPProgram, wt, MixedSOCPProgram.dualObj_apply, dotProduct,
        Fin.sum_univ_two]
      ring
    rw [hobj_eq]
    have hprod : (θt - t) * (θt + t) = 1 / 4 := by nlinarith [hθt_sq]
    have hsum_ge : 1 / (4 * ε) ≤ θt + t := by dsimp [t]; linarith [hθt_pos]
    have hmul_le : (θt - t) * (1 / (4 * ε)) ≤ 1 / 4 := by
      have hsub_nn : 0 ≤ θt - t := by nlinarith [hθt_sq, hθt_pos, ht_pos]
      exact (mul_le_mul_of_nonneg_left hsum_ge hsub_nn).trans_eq hprod
    have hε4 : (0 : ℝ) < 4 * ε := by positivity
    calc θt - t
        = ((θt - t) * (1 / (4 * ε))) * (4 * ε) := by field_simp [hε.ne']
      _ ≤ (1 / 4) * (4 * ε) := mul_le_mul_of_nonneg_right hmul_le hε4.le
      _ = ε := by ring
  exact ⟨wt, hwt_feas, hwt_obj⟩

/-- **Sharpness of refined Slater**: for `rotatedParabolaSOCPProgram`, both the linear inequality
block alone and the second-order cone block alone are strictly feasible, `{x | IsPrimalFeasible x}
= {0}` (so `0` is primal optimal with `primalOptVal = dualOptVal = 0`), yet `HasRefinedSlater`
fails and every dual-feasible tuple `w` satisfies `0 < dualObj w`; in particular, no dual-feasible
tuple achieves `dualObj w ≤ 0` and no dual-optimal solution exists. -/
theorem rotatedParabolaSOCPProgram_sharpness :
    let P := rotatedParabolaSOCPProgram
    (∃ x : Fin 2 → ℝ, ∀ i : Fin 1, (P.G *ᵥ x) i < P.h i) ∧
      (∃ x : Fin 2 → ℝ,
        ∀ k : Fin 1, ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x + P.m k)‖ < P.d k ⬝ᵥ x + P.e k) ∧
      ¬ P.HasRefinedSlater ∧
      {x : Fin 2 → ℝ | P.IsPrimalFeasible x} = {0} ∧
      P.IsPrimalOptimal 0 ∧
      P.primalOptVal = 0 ∧
      P.dualOptVal = 0 ∧
      (∀ w : MixedSOCPDualVars (Fin 0) (Fin 1) (Fin 1) (fun _ ↦ Fin 2),
        P.IsDualFeasible w → 0 < P.dualObj w) ∧
      (¬ ∃ w : MixedSOCPDualVars (Fin 0) (Fin 1) (Fin 1) (fun _ ↦ Fin 2),
        P.IsDualFeasible w ∧ P.dualObj w ≤ 0) ∧
      (¬ ∃ w : MixedSOCPDualVars (Fin 0) (Fin 1) (Fin 1) (fun _ ↦ Fin 2), P.IsDualOptimal w) := by
  intro P
  have hpoly_strict : ∃ x : Fin 2 → ℝ, ∀ i : Fin 1, (P.G *ᵥ x) i < P.h i := by
    refine ⟨fun j ↦ if j = 0 then 0 else -1, fun i ↦ ?_⟩
    fin_cases i
    simp [P, rotatedParabolaSOCPProgram, Matrix.mulVec, dotProduct]
  have hsoc_strict : ∃ x : Fin 2 → ℝ,
      ∀ k : Fin 1, ‖WithLp.toLp 2 ((P.M k)ᵀ *ᵥ x + P.m k)‖ < P.d k ⬝ᵥ x + P.e k := by
    refine ⟨fun j ↦ if j = 0 then 0 else 1, fun k ↦ ?_⟩
    rw [Subsingleton.elim k 0]
    have hvec : (P.M 0)ᵀ *ᵥ (fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else 1) + P.m 0 = 0 := by
      ext j; fin_cases j <;>
        simp [P, rotatedParabolaSOCPProgram, Matrix.mulVec, dotProduct, Function.swap]
    rw [hvec]
    have hnorm0 : ‖WithLp.toLp 2 (0 : Fin 2 → ℝ)‖ = 0 := norm_zero
    rw [hnorm0]
    norm_num [P, rotatedParabolaSOCPProgram, dotProduct, Fin.sum_univ_two]
  have hno_slater : ¬ P.HasRefinedSlater := by
    rintro ⟨x, -, hxG, hxM⟩
    have hx1_le : x 1 ≤ 0 := by
      simpa [P, rotatedParabolaSOCPProgram, Matrix.mulVec, dotProduct] using hxG 0
    have hlt := hxM 0
    have hrhs : P.d 0 ⬝ᵥ x + P.e 0 = x 1 + 1 := by
      simp [P, rotatedParabolaSOCPProgram, dotProduct]
    rw [hrhs] at hlt
    have hsq_lt : ‖WithLp.toLp 2 ((P.M 0)ᵀ *ᵥ x + P.m 0)‖ ^ 2 < (x 1 + 1) ^ 2 :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)
    rw [rotatedParabola_norm_sq x] at hsq_lt
    nlinarith [sq_nonneg (x 0)]
  have hfeas_eq := rotatedParabola_primalFeasible_eq
  have h0_feas : P.IsPrimalFeasible 0 := by
    change (0 : Fin 2 → ℝ) ∈ {x : Fin 2 → ℝ | rotatedParabolaSOCPProgram.IsPrimalFeasible x}
    rw [hfeas_eq]
    rfl
  have h0_opt : P.IsPrimalOptimal 0 := ⟨h0_feas, fun x hx ↦ by
    have hx0 : x = 0 := by
      have hmem : x ∈ {y : Fin 2 → ℝ | rotatedParabolaSOCPProgram.IsPrimalFeasible y} := hx
      rwa [hfeas_eq, Set.mem_singleton_iff] at hmem
    rw [hx0]⟩
  have hpVal : P.primalOptVal = 0 := by
    rw [(MixedSOCPProgram.isPrimalOptimal_iff_primalOptVal_eq.mp h0_opt).2, dotProduct_zero]
    rfl
  have hdVal : P.dualOptVal = 0 := by
    refine le_antisymm ?_ (hpVal ▸ P.primalOptVal_le_dualOptVal)
    by_contra hgt; push Not at hgt
    rcases eq_top_or_lt_top P.dualOptVal with htop | hfin
    · obtain ⟨w, hw, _⟩ := rotatedParabola_exists_dualObj_le zero_lt_one
      have hlt : P.dualOptVal < ⊤ :=
        (MixedSOCPProgram.dualOptVal_le_of_isDualFeasible hw).trans_lt (EReal.coe_lt_top _)
      exact hlt.ne htop
    · have hbot : ⊥ < P.dualOptVal := (EReal.bot_lt_coe 0).trans hgt
      let r : ℝ := P.dualOptVal.toReal
      have hr : P.dualOptVal = (r : EReal) := (EReal.coe_toReal hfin.ne hbot.ne').symm
      have hr_pos : 0 < r := EReal.coe_lt_coe_iff.mp (hr ▸ hgt)
      obtain ⟨w, hw, hw_le⟩ := rotatedParabola_exists_dualObj_le (half_pos hr_pos)
      have hr_le : r ≤ P.dualObj w :=
        EReal.coe_le_coe_iff.mp (hr ▸ MixedSOCPProgram.dualOptVal_le_of_isDualFeasible hw)
      linarith
  have hno_le_zero : ¬ ∃ w : MixedSOCPDualVars (Fin 0) (Fin 1) (Fin 1) (fun _ ↦ Fin 2),
      P.IsDualFeasible w ∧ P.dualObj w ≤ 0 := by
    rintro ⟨w, hw, hle⟩
    linarith [rotatedParabola_dualObj_pos w hw]
  have hno_dualOpt : ¬ ∃ w : MixedSOCPDualVars (Fin 0) (Fin 1) (Fin 1) (fun _ ↦ Fin 2),
      P.IsDualOptimal w := by
    rintro ⟨w, hwOpt⟩
    obtain ⟨hwFeas, hwEq⟩ := MixedSOCPProgram.isDualOptimal_iff_dualOptVal_eq.mp hwOpt
    rw [hdVal] at hwEq
    have h0 : P.dualObj w = 0 := EReal.coe_eq_coe_iff.mp hwEq.symm
    linarith [rotatedParabola_dualObj_pos w hwFeas]
  exact ⟨hpoly_strict, hsoc_strict, hno_slater, hfeas_eq, h0_opt, hpVal, hdVal,
    rotatedParabola_dualObj_pos, hno_le_zero, hno_dualOpt⟩

end Witnesses

end Optimization
