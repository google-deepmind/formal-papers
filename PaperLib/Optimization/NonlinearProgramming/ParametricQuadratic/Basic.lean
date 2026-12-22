module

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Multiparametric Quadratic Programming: Foundations, Polyhedrality, and Value Convexity

Foundational theory of finite-dimensional multiparametric quadratic programs (mpQP) indexed by
decision coordinates `ιz`, parameter coordinates `ιx`, and inequality constraints `ιq`:
$$\min_{z \in \mathbb{R}^{\iota_z}} \; \tfrac{1}{2} z^\top P z + (F x + c)^\top z
  + \tfrac{1}{2} x^\top Y x \qquad \text{subject to} \qquad G z \le W + S x.$$

1. **Core mpQP definitions & APIs**: parametric objective `PaperLib.Optimization.mpqpObj` with
   block-matrix identity (`mpqpObj_eq_fromBlocks`) and joint continuity
   (`continuous_mpqpObj_uncurry`), feasibility `PaperLib.Optimization.IsMPQPFeasible` (including
   joint `(x, z)` convex combinations), feasible fiber `PaperLib.Optimization.mpqpFeasibleSet`,
   feasible parameter domain `PaperLib.Optimization.mpqpFeasibleParams`, primal optimality
   `PaperLib.Optimization.IsMPQPOpt` with strict-convex existence and uniqueness
   (`existsUnique_isMPQPOpt_of_posDef`), canonical optimizer selector
   `PaperLib.Optimization.mpqpOptSol`, and optimal value function `PaperLib.Optimization.mpqpVal`.
2. **Feasible parameter polyhedron**: when `ιq` is finite, Fourier–Motzkin duality and finite cone
   generation (`PointedCone.DualFG.fg`) show that `mpqpFeasibleParams G W S` is a
   `TauCeti.IsConvexPolyhedron` (`isConvexPolyhedron_mpqpFeasibleParams`), hence convex and closed.
3. **Piecewise quadratic functions**: `PaperLib.Optimization.quadFormFun` and
   `PaperLib.Optimization.IsPiecewiseQuadraticOn` over finite convex polyhedral covers, with subset
   monotonicity, congruence, finite-type constructors, and pasting continuity
   (`IsPiecewiseQuadraticOn.continuousOn`).
4. **Value-function convexity and sharpness**: joint convexity of `mpqpObj` and convexity of
   `mpqpVal` on `mpqpFeasibleParams` when `P.PosDef` and `(Matrix.fromBlocks P F Fᵀ Y).PosSemidef`
   (`convexOn_mpqpObj_uncurry_of_posSemidef`, `convexOn_mpqpVal_of_posSemidef`), together with a
   concrete `Fin 2` counterexample showing that replacing the off-diagonal block `(F, Fᵀ)` by its
   transpose `(Fᵀ, F)` falsifies convexity of `mpqpVal`
   (`not_convexOn_mpqpVal_of_transposed_cross_block_fin2`).

## Main declarations

- `PaperLib.Optimization.mpqpObj`, `mpqpObj_def`, `mpqpObj_zero`, `mpqpObj_eq_qpObj_add`,
  `mpqpObj_eq_fromBlocks`, `continuous_mpqpObj_uncurry`, `continuous_mpqpObj_right`.
- `PaperLib.Optimization.IsMPQPFeasible`, `isMPQPFeasible_def`, `isMPQPFeasible_iff`,
  `IsMPQPFeasible.convex_comb`, `PaperLib.Optimization.mpqpFeasibleSet`, `mpqpFeasibleSet_def`,
  `mem_mpqpFeasibleSet_iff`, `PaperLib.Optimization.mpqpFeasibleParams`, `mpqpFeasibleParams_def`,
  `mem_mpqpFeasibleParams_iff`.
- `PaperLib.Optimization.IsMPQPOpt`, `isMPQPOpt_def`, `isMPQPOpt_iff`,
  `isMPQPOpt_iff_isQPPrimalOpt`, `IsMPQPOpt.feasible`, `IsMPQPOpt.le_of_feasible`,
  `existsUnique_isMPQPOpt_of_posDef`.
- `PaperLib.Optimization.mpqpOptSol`, `mpqpOptSol_def`, `isQPPrimalOpt_mpqpOptSol`,
  `isMPQPOpt_mpqpOptSol`, `isMPQPFeasible_mpqpOptSol`, `eq_mpqpOptSol_of_isMPQPOpt`,
  `mpqpOptSol_eq_of_isMPQPOpt`, `PaperLib.Optimization.mpqpVal`, `mpqpVal_def`,
  `mpqpVal_le_of_isMPQPFeasible`, `mpqpVal_eq_of_isMPQPOpt`.
- `PaperLib.Optimization.isConvexPolyhedron_mpqpFeasibleParams`,
  `PaperLib.Optimization.convex_mpqpFeasibleParams`,
  `PaperLib.Optimization.isClosed_mpqpFeasibleParams`.
- `PaperLib.Optimization.quadFormFun`, `quadFormFun_def`, `quadFormFun_apply`,
  `continuous_quadFormFun`, `PaperLib.Optimization.IsPiecewiseQuadraticOn`,
  `isPiecewiseQuadraticOn_def`, `isPiecewiseQuadraticOn_iff`, `isPiecewiseQuadraticOn_of_finite`,
  `IsPiecewiseQuadraticOn.mono`, `IsPiecewiseQuadraticOn.congr`,
  `IsPiecewiseQuadraticOn.continuousOn`.
- `PaperLib.Optimization.convexOn_mpqpObj_uncurry_of_posSemidef`,
  `PaperLib.Optimization.convexOn_mpqpVal_of_posSemidef`,
  `PaperLib.Optimization.not_convexOn_mpqpVal_of_transposed_cross_block_fin2`.

## References

- A. Bemporad, M. Morari, V. Dua, E. N. Pistikopoulos, *The explicit linear quadratic regulator for
  constrained systems*, Automatica **38** (2002), no. 1, 3–20,
  DOI `10.1016/S0005-1098(01)00174-1`.
- F. Borrelli, A. Bemporad, M. Morari, *Predictive Control for Linear and Hybrid Systems*,
  Cambridge University Press, 2017, DOI `10.1017/9781139061759`.
- S. Boyd, L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/CBO9780511804441`.
* Marsalis Gibson, Yiling You, Alexandre Bayen, *Parallel Network Flow Allocation in Repeated
  Routing Games via LQR Optimal Control*, arXiv:2112.14888 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Matrix Set
open scoped Topology BigOperators

namespace PaperLib.Optimization

open _root_.Optimization

/-! ### Core Multiparametric Quadratic Programming Definitions and APIs -/

section CoreMPQP

variable {ιz ιx ιq : Type*} [Fintype ιz] [Fintype ιx]

/-- Objective function
$J(x, z) = \tfrac{1}{2} z^\top P z + (F x + c)^\top z + \tfrac{1}{2} x^\top Y x$
of a multiparametric quadratic program with parameter `x` and decision variable `z`. -/
noncomputable def mpqpObj (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (Y : Matrix ιx ιx ℝ) (x : ιx → ℝ) (z : ιz → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (P *ᵥ z)) + (F *ᵥ x + c) ⬝ᵥ z + (1 / 2 : ℝ) * (x ⬝ᵥ (Y *ᵥ x))

/-- Definitional unfolding of `PaperLib.Optimization.mpqpObj`. -/
lemma mpqpObj_def (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (Y : Matrix ιx ιx ℝ) (x : ιx → ℝ) (z : ιz → ℝ) :
    mpqpObj P F c Y x z =
      (1 / 2 : ℝ) * (z ⬝ᵥ (P *ᵥ z)) + (F *ᵥ x + c) ⬝ᵥ z + (1 / 2 : ℝ) * (x ⬝ᵥ (Y *ᵥ x)) := by
  rfl

@[simp, grind =]
lemma mpqpObj_zero (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (Y : Matrix ιx ιx ℝ) (x : ιx → ℝ) :
    mpqpObj P F c Y x 0 = (1 / 2 : ℝ) * (x ⬝ᵥ (Y *ᵥ x)) := by
  simp [mpqpObj_def]

/-- Relation between `PaperLib.Optimization.mpqpObj` and `Optimization.qpObj` at fixed parameter
`x`. -/
theorem mpqpObj_eq_qpObj_add (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (Y : Matrix ιx ιx ℝ) (x : ιx → ℝ) (z : ιz → ℝ) :
    mpqpObj P F c Y x z = qpObj P (F *ᵥ x + c) z + (1 / 2 : ℝ) * (x ⬝ᵥ (Y *ᵥ x)) := by
  rw [mpqpObj_def, qpObj_def]; ring

private lemma transpose_mulVec_dotProduct_mpqp {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

/-- Exact block-matrix identity expressing `PaperLib.Optimization.mpqpObj` via
`Matrix.fromBlocks P F Fᵀ Y` on `Sum.elim z x`. -/
theorem mpqpObj_eq_fromBlocks (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (Y : Matrix ιx ιx ℝ) (x : ιx → ℝ) (z : ιz → ℝ) :
    mpqpObj P F c Y x z =
      (1 / 2 : ℝ) * (Sum.elim z x ⬝ᵥ (Matrix.fromBlocks P F Fᵀ Y *ᵥ Sum.elim z x)) +
        c ⬝ᵥ z := by
  rw [fromBlocks_mulVec, dotProduct_block]
  have hcomp_inl : Sum.elim z x ∘ Sum.inl = z := by rfl
  have hcomp_inr : Sum.elim z x ∘ Sum.inr = x := by rfl
  have h1 : (Sum.elim (P *ᵥ z + F *ᵥ x) (Fᵀ *ᵥ z + Y *ᵥ x)) ∘ Sum.inl = P *ᵥ z + F *ᵥ x := by rfl
  have h2 : (Sum.elim (P *ᵥ z + F *ᵥ x) (Fᵀ *ᵥ z + Y *ᵥ x)) ∘ Sum.inr = Fᵀ *ᵥ z + Y *ᵥ x := by rfl
  rw [hcomp_inl, hcomp_inr, h1, h2, dotProduct_add, dotProduct_add]
  have hcross : x ⬝ᵥ (Fᵀ *ᵥ z) = (F *ᵥ x) ⬝ᵥ z := by
    rw [dotProduct_comm, transpose_mulVec_dotProduct_mpqp, dotProduct_comm z (F *ᵥ x)]
  rw [mpqpObj_def, add_dotProduct, hcross, dotProduct_comm z (F *ᵥ x)]
  ring

private lemma continuous_mulVec_apply_comp {α β γ : Type*} [Fintype β] [TopologicalSpace γ]
    (A : Matrix α β ℝ) {g : γ → β → ℝ} (hg : Continuous g) (i : α) :
    Continuous fun p : γ ↦ (A *ᵥ g p) i :=
  continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((continuous_apply j).comp hg)

/-- Joint continuity of `PaperLib.Optimization.mpqpObj` in `(x, z)`. -/
theorem continuous_mpqpObj_uncurry (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (Y : Matrix ιx ιx ℝ) :
    Continuous fun p : (ιx → ℝ) × (ιz → ℝ) ↦ mpqpObj P F c Y p.1 p.2 := by
  have heq : (fun p : (ιx → ℝ) × (ιz → ℝ) ↦ mpqpObj P F c Y p.1 p.2) =
      fun p ↦ (1 / 2 : ℝ) * (p.2 ⬝ᵥ (P *ᵥ p.2)) + (F *ᵥ p.1 + c) ⬝ᵥ p.2 +
        (1 / 2 : ℝ) * (p.1 ⬝ᵥ (Y *ᵥ p.1)) :=
    funext fun p ↦ mpqpObj_def P F c Y p.1 p.2
  rw [heq]
  have hq : Continuous fun p : (ιx → ℝ) × (ιz → ℝ) ↦ p.2 ⬝ᵥ (P *ᵥ p.2) :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_snd).mul
        (continuous_mulVec_apply_comp P continuous_snd i)
  have hl : Continuous fun p : (ιx → ℝ) × (ιz → ℝ) ↦ (F *ᵥ p.1 + c) ⬝ᵥ p.2 :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_mulVec_apply_comp F continuous_fst i).add continuous_const).mul
        ((continuous_apply i).comp continuous_snd)
  have hy : Continuous fun p : (ιx → ℝ) × (ιz → ℝ) ↦ p.1 ⬝ᵥ (Y *ᵥ p.1) :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).mul
        (continuous_mulVec_apply_comp Y continuous_fst i)
  exact ((continuous_const.mul hq).add hl).add (continuous_const.mul hy)

/-- Continuity of `PaperLib.Optimization.mpqpObj P F c Y x` as a function of the decision
variable `z`. -/
theorem continuous_mpqpObj_right (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (Y : Matrix ιx ιx ℝ) (x : ιx → ℝ) :
    Continuous (mpqpObj P F c Y x) :=
  (continuous_mpqpObj_uncurry P F c Y).comp (continuous_const.prodMk continuous_id)

/-- Primal feasibility of `(x, z)` for the mpQP constraint system $G z \le W + S x$. -/
def IsMPQPFeasible (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ)
    (x : ιx → ℝ) (z : ιz → ℝ) : Prop :=
  IsQPFeasible G (W + S *ᵥ x) z

/-- Definitional unfolding of `PaperLib.Optimization.IsMPQPFeasible`. -/
lemma isMPQPFeasible_def (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ)
    (x : ιx → ℝ) (z : ιz → ℝ) :
    IsMPQPFeasible G W S x z = IsQPFeasible G (W + S *ᵥ x) z := by rfl

@[grind =]
lemma isMPQPFeasible_iff {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ}
    {x : ιx → ℝ} {z : ιz → ℝ} :
    IsMPQPFeasible G W S x z ↔ ∀ i, (G *ᵥ z) i ≤ W i + (S *ᵥ x) i := by
  rw [isMPQPFeasible_def, isQPFeasible_iff]
  rfl

/-- Joint convexity of `PaperLib.Optimization.IsMPQPFeasible` in `(x, z)`. -/
theorem IsMPQPFeasible.convex_comb {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ}
    {x₁ x₂ : ιx → ℝ} {z₁ z₂ : ιz → ℝ}
    (h₁ : IsMPQPFeasible G W S x₁ z₁) (h₂ : IsMPQPFeasible G W S x₂ z₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsMPQPFeasible G W S (a • x₁ + b • x₂) (a • z₁ + b • z₂) := by
  rw [isMPQPFeasible_iff] at h₁ h₂ ⊢
  intro i
  calc (G *ᵥ (a • z₁ + b • z₂)) i
      = a * (G *ᵥ z₁) i + b * (G *ᵥ z₂) i := by simp [mulVec_add, mulVec_smul]
    _ ≤ a * (W i + (S *ᵥ x₁) i) + b * (W i + (S *ᵥ x₂) i) :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ i) ha) (mul_le_mul_of_nonneg_left (h₂ i) hb)
    _ = (a + b) * W i + (a * (S *ᵥ x₁) i + b * (S *ᵥ x₂) i) := by ring
    _ = W i + (S *ᵥ (a • x₁ + b • x₂)) i := by rw [hab, one_mul]; simp [mulVec_add, mulVec_smul]

/-- Feasible decision set $\{z \in \mathbb{R}^{\iota_z} \mid G z \le W + S x\}$ at parameter `x`. -/
def mpqpFeasibleSet (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ)
    (x : ιx → ℝ) : Set (ιz → ℝ) :=
  qpFeasibleSet G (W + S *ᵥ x)

/-- Definitional unfolding of `PaperLib.Optimization.mpqpFeasibleSet`. -/
lemma mpqpFeasibleSet_def (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ)
    (x : ιx → ℝ) :
    mpqpFeasibleSet G W S x = qpFeasibleSet G (W + S *ᵥ x) := by rfl

@[simp, grind =]
lemma mem_mpqpFeasibleSet_iff {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ}
    {x : ιx → ℝ} {z : ιz → ℝ} :
    z ∈ mpqpFeasibleSet G W S x ↔ IsMPQPFeasible G W S x z := by
  rw [mpqpFeasibleSet_def, mem_qpFeasibleSet_iff, isMPQPFeasible_def]

/-- Set of feasible parameters
$\{x \in \mathbb{R}^{\iota_x} \mid \exists z,\; G z \le W + S x\}$. -/
def mpqpFeasibleParams (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) :
    Set (ιx → ℝ) :=
  {x | ∃ z, IsMPQPFeasible G W S x z}

/-- Definitional unfolding of `PaperLib.Optimization.mpqpFeasibleParams`. -/
lemma mpqpFeasibleParams_def (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) :
    mpqpFeasibleParams G W S = {x | ∃ z, IsMPQPFeasible G W S x z} := by rfl

@[grind =]
lemma mem_mpqpFeasibleParams_iff {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ}
    {x : ιx → ℝ} :
    x ∈ mpqpFeasibleParams G W S ↔ ∃ z, IsMPQPFeasible G W S x z := Iff.rfl

/-- Global primal optimality predicate for the mpQP at parameter `x` and decision `z`. -/
def IsMPQPOpt (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (Y : Matrix ιx ιx ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (x : ιx → ℝ) (z : ιz → ℝ) : Prop :=
  IsMPQPFeasible G W S x z ∧
    ∀ w, IsMPQPFeasible G W S x w → mpqpObj P F c Y x z ≤ mpqpObj P F c Y x w

/-- Definitional unfolding of `PaperLib.Optimization.IsMPQPOpt`. -/
lemma isMPQPOpt_def (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (Y : Matrix ιx ιx ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (x : ιx → ℝ) (z : ιz → ℝ) :
    IsMPQPOpt P F c Y G W S x z =
      (IsMPQPFeasible G W S x z ∧
        ∀ w, IsMPQPFeasible G W S x w → mpqpObj P F c Y x z ≤ mpqpObj P F c Y x w) := by rfl

section OptAPI

variable {P : Matrix ιz ιz ℝ} {F : Matrix ιz ιx ℝ} {c : ιz → ℝ} {Y : Matrix ιx ιx ℝ}
  {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ} {x : ιx → ℝ} {z w : ιz → ℝ}

@[grind =]
lemma isMPQPOpt_iff :
    IsMPQPOpt P F c Y G W S x z ↔
      IsMPQPFeasible G W S x z ∧
        ∀ w, IsMPQPFeasible G W S x w → mpqpObj P F c Y x z ≤ mpqpObj P F c Y x w :=
  Iff.rfl

/-- Equivalence between `PaperLib.Optimization.IsMPQPOpt` and `Optimization.IsQPPrimalOpt` at
parameter `x`. -/
theorem isMPQPOpt_iff_isQPPrimalOpt :
    IsMPQPOpt P F c Y G W S x z ↔ IsQPPrimalOpt P (F *ᵥ x + c) G (W + S *ᵥ x) z := by
  rw [isMPQPOpt_iff, isQPPrimalOpt_iff]
  simp only [isMPQPFeasible_def, mpqpObj_eq_qpObj_add, add_le_add_iff_right]

/-- Primal feasibility projection from `PaperLib.Optimization.IsMPQPOpt`. -/
theorem IsMPQPOpt.feasible (h : IsMPQPOpt P F c Y G W S x z) : IsMPQPFeasible G W S x z := h.1

/-- Optimality inequality projection from `PaperLib.Optimization.IsMPQPOpt`. -/
theorem IsMPQPOpt.le_of_feasible (h : IsMPQPOpt P F c Y G W S x z)
    (hw : IsMPQPFeasible G W S x w) : mpqpObj P F c Y x z ≤ mpqpObj P F c Y x w :=
  h.2 w hw

end OptAPI

/-- Existence and uniqueness of the primal optimizer of a strictly convex mpQP (`P.PosDef`) at
every feasible parameter `x ∈ mpqpFeasibleParams G W S`. -/
theorem existsUnique_isMPQPOpt_of_posDef {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (Y : Matrix ιx ιx ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ)
    {x : ιx → ℝ} (hx : x ∈ mpqpFeasibleParams G W S) :
    ∃! z : ιz → ℝ, IsMPQPOpt P F c Y G W S x z := by
  obtain ⟨z, hz, huniq⟩ :=
    existsUnique_isQPPrimalOpt_of_posDef hP (F *ᵥ x + c) G (W + S *ᵥ x) hx
  exact ⟨z, isMPQPOpt_iff_isQPPrimalOpt.mpr hz,
    fun w hw ↦ huniq w (isMPQPOpt_iff_isQPPrimalOpt.mp hw)⟩

/-- Canonical optimizer selector for an mpQP at parameter `x`: chooses a primal minimizer of
`IsQPPrimalOpt P (F *ᵥ x + c) G (W + S *ᵥ x)` when one exists, and defaults to `0` otherwise. -/
noncomputable def mpqpOptSol (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (x : ιx → ℝ) : ιz → ℝ :=
  @dite (ιz → ℝ) (∃ z, IsQPPrimalOpt P (F *ᵥ x + c) G (W + S *ᵥ x) z)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional unfolding of `PaperLib.Optimization.mpqpOptSol`. -/
lemma mpqpOptSol_def (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (x : ιx → ℝ) :
    mpqpOptSol P F c G W S x =
      @dite (ιz → ℝ) (∃ z, IsQPPrimalOpt P (F *ᵥ x + c) G (W + S *ᵥ x) z)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

private lemma isQPPrimalOpt_mpqpOptSol_of_exists {P : Matrix ιz ιz ℝ} {F : Matrix ιz ιx ℝ}
    {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ} {x : ιx → ℝ}
    (hex : ∃ z, IsQPPrimalOpt P (F *ᵥ x + c) G (W + S *ᵥ x) z) :
    IsQPPrimalOpt P (F *ᵥ x + c) G (W + S *ᵥ x) (mpqpOptSol P F c G W S x) := by
  rw [mpqpOptSol_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Under `P.PosDef`, `mpqpOptSol P F c G W S x` satisfies `IsQPPrimalOpt` at every feasible
parameter `x ∈ mpqpFeasibleParams G W S`. -/
theorem isQPPrimalOpt_mpqpOptSol {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ)
    {x : ιx → ℝ} (hx : x ∈ mpqpFeasibleParams G W S) :
    IsQPPrimalOpt P (F *ᵥ x + c) G (W + S *ᵥ x) (mpqpOptSol P F c G W S x) :=
  isQPPrimalOpt_mpqpOptSol_of_exists
    (exists_isQPPrimalOpt_of_posDef hP (F *ᵥ x + c) G (W + S *ᵥ x) hx)

/-- Under `P.PosDef`, `mpqpOptSol P F c G W S x` satisfies `IsMPQPOpt` at every feasible
parameter `x ∈ mpqpFeasibleParams G W S`. -/
theorem isMPQPOpt_mpqpOptSol {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (Y : Matrix ιx ιx ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ)
    {x : ιx → ℝ} (hx : x ∈ mpqpFeasibleParams G W S) :
    IsMPQPOpt P F c Y G W S x (mpqpOptSol P F c G W S x) :=
  isMPQPOpt_iff_isQPPrimalOpt.mpr (isQPPrimalOpt_mpqpOptSol hP F c G W S hx)

/-- Under `P.PosDef`, `mpqpOptSol P F c G W S x` is feasible at every
`x ∈ mpqpFeasibleParams G W S`. -/
theorem isMPQPFeasible_mpqpOptSol {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ)
    {x : ιx → ℝ} (hx : x ∈ mpqpFeasibleParams G W S) :
    IsMPQPFeasible G W S x (mpqpOptSol P F c G W S x) :=
  (isQPPrimalOpt_mpqpOptSol hP F c G W S hx).feasible

/-- Under `P.PosDef`, any optimal decision `z` coincides with `mpqpOptSol P F c G W S x`. -/
theorem eq_mpqpOptSol_of_isMPQPOpt {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    {F : Matrix ιz ιx ℝ} {c : ιz → ℝ} {Y : Matrix ιx ιx ℝ}
    {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ} {x : ιx → ℝ} {z : ιz → ℝ}
    (hz : IsMPQPOpt P F c Y G W S x z) :
    z = mpqpOptSol P F c G W S x := by
  have hz' := isMPQPOpt_iff_isQPPrimalOpt.mp hz
  exact eq_of_isQPPrimalOpt_of_posDef hP hz' (isQPPrimalOpt_mpqpOptSol_of_exists ⟨z, hz'⟩)

/-- Under `P.PosDef`, `mpqpOptSol P F c G W S x` equals any optimal decision `z`. -/
theorem mpqpOptSol_eq_of_isMPQPOpt {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    {F : Matrix ιz ιx ℝ} {c : ιz → ℝ} {Y : Matrix ιx ιx ℝ}
    {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ} {x : ιx → ℝ} {z : ιz → ℝ}
    (hz : IsMPQPOpt P F c Y G W S x z) :
    mpqpOptSol P F c G W S x = z :=
  (eq_mpqpOptSol_of_isMPQPOpt hP hz).symm

/-- Optimal value function $V^*(x) = J(x, z^*(x))$ of a multiparametric quadratic program. -/
noncomputable def mpqpVal (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (Y : Matrix ιx ιx ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ)
    (x : ιx → ℝ) : ℝ :=
  mpqpObj P F c Y x (mpqpOptSol P F c G W S x)

/-- Definitional unfolding of `PaperLib.Optimization.mpqpVal`. -/
lemma mpqpVal_def (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (Y : Matrix ιx ιx ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ)
    (x : ιx → ℝ) :
    mpqpVal P F c Y G W S x = mpqpObj P F c Y x (mpqpOptSol P F c G W S x) := by rfl

/-- Under `P.PosDef`, the value function `mpqpVal` bounds the objective at any feasible decision
from below. -/
theorem mpqpVal_le_of_isMPQPFeasible {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (Y : Matrix ιx ιx ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ)
    {x : ιx → ℝ} {z : ιz → ℝ} (hz : IsMPQPFeasible G W S x z) :
    mpqpVal P F c Y G W S x ≤ mpqpObj P F c Y x z :=
  (isMPQPOpt_mpqpOptSol hP F c Y G W S ⟨z, hz⟩).le_of_feasible hz

/-- At any optimal decision `z`, `mpqpVal` equals `mpqpObj P F c Y x z`. -/
theorem mpqpVal_eq_of_isMPQPOpt {P : Matrix ιz ιz ℝ} {F : Matrix ιz ιx ℝ} {c : ιz → ℝ}
    {Y : Matrix ιx ιx ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ}
    {x : ιx → ℝ} {z : ιz → ℝ} (hz : IsMPQPOpt P F c Y G W S x z) :
    mpqpVal P F c Y G W S x = mpqpObj P F c Y x z := by
  have hz' : IsQPPrimalOpt P (F *ᵥ x + c) G (W + S *ᵥ x) z := isMPQPOpt_iff_isQPPrimalOpt.mp hz
  have hsol : IsMPQPOpt P F c Y G W S x (mpqpOptSol P F c G W S x) :=
    isMPQPOpt_iff_isQPPrimalOpt.mpr (isQPPrimalOpt_mpqpOptSol_of_exists ⟨z, hz'⟩)
  exact le_antisymm (hsol.le_of_feasible hz.feasible) (hz.le_of_feasible hsol.feasible)

end CoreMPQP

/-! ### Polyhedrality of the Feasible Parameter Set -/

section FeasiblePolyhedron

variable {ιz ιx ιq : Type*} [Fintype ιz] [Fintype ιx]

/-- For finite index types, the set `mpqpFeasibleParams G W S` of parameters admitting a feasible
decision is a convex polyhedron (`TauCeti.IsConvexPolyhedron`), obtained by Fourier–Motzkin duality
(`Matrix.exists_mulVec_le_iff_not_exists_dual`) and Minkowski–Weyl finite cone generation
(`PointedCone.DualFG.fg`). -/
theorem isConvexPolyhedron_mpqpFeasibleParams [Finite ιq] (G : Matrix ιq ιz ℝ) (W : ιq → ℝ)
    (S : Matrix ιq ιx ℝ) :
    TauCeti.IsConvexPolyhedron (mpqpFeasibleParams G W S) := by
  classical
  let _ := Fintype.ofFinite ιq
  let φ : ιq ⊕ ιz ⊕ ιz → Module.Dual ℝ (ιq → ℝ) :=
    Sum.elim (fun i ↦ (LinearMap.proj i : Module.Dual ℝ (ιq → ℝ)))
      (Sum.elim (fun j ↦ (LinearMap.proj j : Module.Dual ℝ (ιz → ℝ)) ∘ₗ Gᵀ.mulVecLin)
        (fun j ↦ -((LinearMap.proj j : Module.Dual ℝ (ιz → ℝ)) ∘ₗ Gᵀ.mulVecLin)))
  let K : PointedCone ℝ (ιq → ℝ) := PointedCone.dual LinearMap.id (Set.range φ)
  have hK_mem : ∀ lam : ιq → ℝ, lam ∈ K ↔ (∀ i, 0 ≤ lam i) ∧ Gᵀ *ᵥ lam = 0 := by
    intro lam
    rw [PointedCone.mem_dual]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, funext fun j ↦ le_antisymm ?_ ?_⟩
      · simpa [φ] using h ⟨Sum.inl i, rfl⟩
      · simpa [φ, mulVec_transpose] using h ⟨Sum.inr (Sum.inr j), rfl⟩
      · simpa [φ, mulVec_transpose] using h ⟨Sum.inr (Sum.inl j), rfl⟩
    · rintro ⟨hnn, hG⟩ _ ⟨i | (j | j), rfl⟩
      · exact hnn i
      · simp [φ, ← mulVec_transpose, hG]
      · simp [φ, ← mulVec_transpose, hG]
  have hK_dfg : K.DualFG (LinearMap.id : Module.Dual ℝ (ιq → ℝ) →ₗ[ℝ] Module.Dual ℝ (ιq → ℝ)) :=
    PointedCone.DualFG.dual_of_finite LinearMap.id (Set.finite_range φ)
  obtain ⟨R, hR⟩ := hK_dfg.fg
  have hdual_alt : ∀ x : ιx → ℝ, x ∈ mpqpFeasibleParams G W S ↔
      ∀ lam : ιq → ℝ, (∀ i, 0 ≤ lam i) → Gᵀ *ᵥ lam = 0 → 0 ≤ lam ⬝ᵥ (W + S *ᵥ x) := by
    intro x
    rw [mem_mpqpFeasibleParams_iff]
    have hfeas_eq : (∃ z : ιz → ℝ, IsMPQPFeasible G W S x z) ↔ ∃ z : ιz → ℝ, G *ᵥ z ≤ W + S *ᵥ x :=
      exists_congr fun z ↦ by rw [isMPQPFeasible_iff, Pi.le_def]; rfl
    rw [hfeas_eq, G.exists_mulVec_le_iff_not_exists_dual (W + S *ᵥ x)]
    push Not
    rfl
  have hgen : ∀ x : ιx → ℝ, x ∈ mpqpFeasibleParams G W S ↔
      ∀ lam ∈ R, -(lam ⬝ᵥ (W + S *ᵥ x)) ≤ 0 := by
    intro x
    rw [hdual_alt x]
    refine ⟨fun h lam hlam ↦ neg_nonpos.mpr ?_, fun h lam hnonneg hG ↦ ?_⟩
    · have hlamK : lam ∈ K := by rw [← hR]; exact Submodule.subset_span hlam
      obtain ⟨h1, h2⟩ := (hK_mem lam).mp hlamK
      exact h lam h1 h2
    · have hlamK : lam ∈ Submodule.span (Nonneg ℝ) (R : Set (ιq → ℝ)) := by
        rw [hR]
        exact (hK_mem lam).mpr ⟨hnonneg, hG⟩
      refine Submodule.span_induction (p := fun y _ ↦ 0 ≤ y ⬝ᵥ (W + S *ᵥ x))
        (fun y hy ↦ neg_nonpos.mp (h y hy)) (by simp) (fun y₁ y₂ _ _ ih₁ ih₂ ↦ ?_)
        (fun t y _ ih ↦ ?_) hlamK
      · rw [add_dotProduct]; exact add_nonneg ih₁ ih₂
      · rw [← Nonneg.coe_smul, smul_dotProduct, smul_eq_mul]; exact mul_nonneg t.val_nonneg ih
  let ℓ (lam : ιq → ℝ) : (ιx → ℝ) →L[ℝ] ℝ :=
    ∑ j : ιx, (-(Sᵀ *ᵥ lam) j) • ContinuousLinearMap.proj j
  let g (r : R) : (ιx → ℝ) →ᴬ[ℝ] ℝ :=
    (ℓ r.val).toContinuousAffineMap - ContinuousAffineMap.const ℝ (ιx → ℝ) (r.val ⬝ᵥ W)
  have hg_apply : ∀ (r : R) (x : ιx → ℝ), g r x = -(r.val ⬝ᵥ (W + S *ᵥ x)) := fun r x ↦ by
    have hdot : (ℓ r.val) x = -(r.val ⬝ᵥ (S *ᵥ x)) := by
      have h1 : (ℓ r.val) x = -(Sᵀ *ᵥ r.val) ⬝ᵥ x := by
        simp [ℓ, dotProduct, mul_comm]
      rw [h1, neg_dotProduct, transpose_mulVec_dotProduct_mpqp]
    change (ℓ r.val) x - r.val ⬝ᵥ W = _
    rw [hdot, dotProduct_add]
    ring
  have hset : mpqpFeasibleParams G W S = {x : ιx → ℝ | ∀ r : R, g r x ≤ 0} := by
    ext x
    rw [hgen x, Set.mem_ofPred_eq, Subtype.forall]
    exact forall₂_congr fun lam _ ↦ by
      change -(lam ⬝ᵥ (W + S *ᵥ x)) ≤ 0 ↔ g ⟨lam, _⟩ x ≤ 0
      rw [hg_apply]
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- The feasible parameter set `PaperLib.Optimization.mpqpFeasibleParams G W S` is closed when
`ιq` is finite. -/
theorem isClosed_mpqpFeasibleParams [Finite ιq] (G : Matrix ιq ιz ℝ) (W : ιq → ℝ)
    (S : Matrix ιq ιx ℝ) :
    IsClosed (mpqpFeasibleParams G W S) :=
  (isConvexPolyhedron_mpqpFeasibleParams G W S).isClosed

/-- The feasible parameter set `PaperLib.Optimization.mpqpFeasibleParams G W S` is convex. -/
theorem convex_mpqpFeasibleParams (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) :
    Convex ℝ (mpqpFeasibleParams G W S) := by
  rintro x₁ ⟨z₁, hz₁⟩ x₂ ⟨z₂, hz₂⟩ a b ha hb hab
  exact ⟨a • z₁ + b • z₂, hz₁.convex_comb hz₂ ha hb hab⟩

end FeasiblePolyhedron

/-! ### Piecewise Quadratic Functions over Convex Polyhedral Covers -/

section PiecewiseQuadratic

variable {ιx : Type*} [Fintype ιx]

/-- Standard quadratic form function $x \mapsto \tfrac{1}{2} x^\top H x + q^\top x + d$ on
$\mathbb{R}^{\iota_x}$. -/
noncomputable def quadFormFun (H : Matrix ιx ιx ℝ) (q : ιx → ℝ) (d : ℝ) (x : ιx → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (H *ᵥ x)) + q ⬝ᵥ x + d

/-- Definitional unfolding of `PaperLib.Optimization.quadFormFun`. -/
lemma quadFormFun_def (H : Matrix ιx ιx ℝ) (q : ιx → ℝ) (d : ℝ) :
    quadFormFun H q d = fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (H *ᵥ x)) + q ⬝ᵥ x + d := by rfl

@[simp, grind =]
lemma quadFormFun_apply (H : Matrix ιx ιx ℝ) (q : ιx → ℝ) (d : ℝ) (x : ιx → ℝ) :
    quadFormFun H q d x = (1 / 2 : ℝ) * (x ⬝ᵥ (H *ᵥ x)) + q ⬝ᵥ x + d := by rfl

/-- Every `PaperLib.Optimization.quadFormFun H q d` is continuous on `ιx → ℝ`. -/
theorem continuous_quadFormFun (H : Matrix ιx ιx ℝ) (q : ιx → ℝ) (d : ℝ) :
    Continuous (quadFormFun H q d) := by
  have heq : quadFormFun H q d = fun x ↦ qpObj H q x + d :=
    funext fun x ↦ by rw [quadFormFun_apply, qpObj_def]; ring
  rw [heq]
  exact (continuous_qpObj H q).add continuous_const

/-- Predicate asserting that `f : (ιx → ℝ) → ℝ` is piecewise quadratic on `V`: `V` is covered by
finitely many convex polyhedra (`TauCeti.IsConvexPolyhedron`) on each of which `f` agrees with a
quadratic form `quadFormFun (H i) (q i) (d i)`. -/
def IsPiecewiseQuadraticOn (f : (ιx → ℝ) → ℝ) (V : Set (ιx → ℝ)) : Prop :=
  ∃ (n : ℕ) (C : Fin n → Set (ιx → ℝ)) (H : Fin n → Matrix ιx ιx ℝ)
    (q : Fin n → ιx → ℝ) (d : Fin n → ℝ),
    (∀ i, TauCeti.IsConvexPolyhedron (C i)) ∧
      V ⊆ ⋃ i, C i ∧
      ∀ i, Set.EqOn f (quadFormFun (H i) (q i) (d i)) (V ∩ C i)

/-- Definitional unfolding of `PaperLib.Optimization.IsPiecewiseQuadraticOn`. -/
lemma isPiecewiseQuadraticOn_def (f : (ιx → ℝ) → ℝ) (V : Set (ιx → ℝ)) :
    IsPiecewiseQuadraticOn f V =
      (∃ (n : ℕ) (C : Fin n → Set (ιx → ℝ)) (H : Fin n → Matrix ιx ιx ℝ)
        (q : Fin n → ιx → ℝ) (d : Fin n → ℝ),
        (∀ i, TauCeti.IsConvexPolyhedron (C i)) ∧
          V ⊆ ⋃ i, C i ∧
          ∀ i, Set.EqOn f (quadFormFun (H i) (q i) (d i)) (V ∩ C i)) := by rfl

/-- Characterization of `PaperLib.Optimization.IsPiecewiseQuadraticOn` by a finite polyhedral
cover. -/
theorem isPiecewiseQuadraticOn_iff {f : (ιx → ℝ) → ℝ} {V : Set (ιx → ℝ)} :
    IsPiecewiseQuadraticOn f V ↔
      ∃ (n : ℕ) (C : Fin n → Set (ιx → ℝ)) (H : Fin n → Matrix ιx ιx ℝ)
        (q : Fin n → ιx → ℝ) (d : Fin n → ℝ),
        (∀ i, TauCeti.IsConvexPolyhedron (C i)) ∧
          V ⊆ ⋃ i, C i ∧
          ∀ i, Set.EqOn f (quadFormFun (H i) (q i) (d i)) (V ∩ C i) :=
  Iff.rfl

/-- Constructor for `PaperLib.Optimization.IsPiecewiseQuadraticOn` from a cover indexed by an
arbitrary finite type `α`. -/
theorem isPiecewiseQuadraticOn_of_finite {α : Type*} [Finite α]
    {f : (ιx → ℝ) → ℝ} {V : Set (ιx → ℝ)} {C : α → Set (ιx → ℝ)}
    {H : α → Matrix ιx ιx ℝ} {q : α → ιx → ℝ} {d : α → ℝ}
    (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i)) (hcov : V ⊆ ⋃ i, C i)
    (heq : ∀ i, Set.EqOn f (quadFormFun (H i) (q i) (d i)) (V ∩ C i)) :
    IsPiecewiseQuadraticOn f V := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  refine ⟨n, fun k ↦ C (e.symm k), fun k ↦ H (e.symm k), fun k ↦ q (e.symm k),
    fun k ↦ d (e.symm k), fun k ↦ hC _, ?_, fun k ↦ heq _⟩
  rwa [e.symm.surjective.iUnion_comp fun i ↦ C i]

/-- Restriction of `PaperLib.Optimization.IsPiecewiseQuadraticOn` to a subset `W ⊆ V`. -/
theorem IsPiecewiseQuadraticOn.mono {f : (ιx → ℝ) → ℝ} {V W : Set (ιx → ℝ)}
    (h : IsPiecewiseQuadraticOn f V) (hWV : W ⊆ V) : IsPiecewiseQuadraticOn f W := by
  obtain ⟨n, C, H, q, d, hC, hcov, heq⟩ := h
  exact ⟨n, C, H, q, d, hC, hWV.trans hcov, fun i ↦ (heq i).mono (inter_subset_inter_left _ hWV)⟩

/-- Congruence of `PaperLib.Optimization.IsPiecewiseQuadraticOn` under agreement on `V`. -/
theorem IsPiecewiseQuadraticOn.congr {f f' : (ιx → ℝ) → ℝ} {V : Set (ιx → ℝ)}
    (h : IsPiecewiseQuadraticOn f V) (hf' : Set.EqOn f' f V) :
    IsPiecewiseQuadraticOn f' V := by
  obtain ⟨n, C, H, q, d, hC, hcov, heq⟩ := h
  exact ⟨n, C, H, q, d, hC, hcov, fun i ↦ (hf'.mono inter_subset_left).trans (heq i)⟩

/-- Any piecewise quadratic function on `V` is continuous on `V`, by pasting across the finitely
many closed convex polyhedral cells covering `V`. -/
theorem IsPiecewiseQuadraticOn.continuousOn {f : (ιx → ℝ) → ℝ} {V : Set (ιx → ℝ)}
    (h : IsPiecewiseQuadraticOn f V) : ContinuousOn f V := by
  obtain ⟨n, C, H, q, d, hC, hcov, heq⟩ := h
  intro x hx
  have hVeq : V = ⋃ i, V ∩ C i := by
    rw [← inter_iUnion]
    exact (inter_eq_self_of_subset_left hcov).symm
  have hfilter : 𝓝[V] x = ⨆ i, 𝓝[V ∩ C i] x := by
    conv_lhs => rw [hVeq]
    exact nhdsWithin_iUnion _ _
  rw [ContinuousWithinAt, hfilter, Filter.tendsto_iSup]
  intro i
  by_cases hxi : x ∈ C i
  · exact (continuous_quadFormFun (H i) (q i) (d i)).continuousWithinAt.congr
      (heq i) (heq i ⟨hx, hxi⟩)
  · have hcl : x ∉ closure (V ∩ C i) := fun hmem ↦
      hxi ((hC i).isClosed.closure_subset (closure_mono inter_subset_right hmem))
    rw [mem_closure_iff_nhdsWithin_neBot, Filter.not_neBot] at hcl
    rw [hcl]
    exact Filter.tendsto_bot

end PiecewiseQuadratic

/-! ### Value-Function Convexity and Transposed-Cross-Block Counterexample -/

section ValueConvexity

variable {ιz ιx ιq : Type*} [Fintype ιz] [Fintype ιx]

/-- If the joint Hessian block matrix `Matrix.fromBlocks P F Fᵀ Y` is positive semidefinite, then
the mpQP objective `mpqpObj P F c Y` is jointly convex in `(x, z)` on `Set.univ`. -/
theorem convexOn_mpqpObj_uncurry_of_posSemidef {P : Matrix ιz ιz ℝ} {F : Matrix ιz ιx ℝ}
    {Y : Matrix ιx ιx ℝ} (hM : (Matrix.fromBlocks P F Fᵀ Y).PosSemidef) (c : ιz → ℝ) :
    ConvexOn ℝ Set.univ (fun p : (ιx → ℝ) × (ιz → ℝ) ↦ mpqpObj P F c Y p.1 p.2) := by
  let M : Matrix (ιz ⊕ ιx) (ιz ⊕ ιx) ℝ := Matrix.fromBlocks P F Fᵀ Y
  have hconv : ConvexOn ℝ Set.univ (qpObj M (Sum.elim c 0)) :=
    convexOn_qpObj_of_posSemidef hM (Sum.elim c 0)
  have heq : ∀ p : (ιx → ℝ) × (ιz → ℝ),
      mpqpObj P F c Y p.1 p.2 = qpObj M (Sum.elim c 0) (Sum.elim p.2 p.1) := fun p ↦ by
    rw [mpqpObj_eq_fromBlocks, qpObj_def]
    have hlin : Sum.elim c (0 : ιx → ℝ) ⬝ᵥ Sum.elim p.2 p.1 = c ⬝ᵥ p.2 := by
      rw [dotProduct_block]
      have h1 : Sum.elim c (0 : ιx → ℝ) ∘ Sum.inl = c := by rfl
      have h2 : Sum.elim c (0 : ιx → ℝ) ∘ Sum.inr = 0 := by rfl
      have h3 : Sum.elim p.2 p.1 ∘ Sum.inl = p.2 := by rfl
      have h4 : Sum.elim p.2 p.1 ∘ Sum.inr = p.1 := by rfl
      rw [h1, h2, h3, h4, zero_dotProduct, add_zero]
    rw [hlin]
    change (1 / 2 : ℝ) * (Sum.elim p.2 p.1 ⬝ᵥ (M *ᵥ Sum.elim p.2 p.1)) + c ⬝ᵥ p.2 =
      c ⬝ᵥ p.2 + (1 / 2 : ℝ) * (Sum.elim p.2 p.1 ⬝ᵥ (M *ᵥ Sum.elim p.2 p.1))
    ring
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [heq, heq, heq]
  have hlin : Sum.elim (a • p₁ + b • p₂).2 (a • p₁ + b • p₂).1 =
      a • Sum.elim p₁.2 p₁.1 + b • Sum.elim p₂.2 p₂.1 := by
    ext (i | j) <;> simp
  rw [hlin]
  exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- If `P` is positive definite and the joint Hessian block matrix `Matrix.fromBlocks P F Fᵀ Y` is
positive semidefinite, then the mpQP optimal value function `mpqpVal P F c Y G W S` is convex on
`mpqpFeasibleParams G W S`. -/
theorem convexOn_mpqpVal_of_posSemidef {P : Matrix ιz ιz ℝ} {F : Matrix ιz ιx ℝ}
    {Y : Matrix ιx ιx ℝ} (hP : P.PosDef) (hM : (Matrix.fromBlocks P F Fᵀ Y).PosSemidef)
    (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) :
    ConvexOn ℝ (mpqpFeasibleParams G W S) (mpqpVal P F c Y G W S) := by
  refine ⟨convex_mpqpFeasibleParams G W S, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  let z₁ := mpqpOptSol P F c G W S x₁
  let z₂ := mpqpOptSol P F c G W S x₂
  have hz₁ : IsMPQPFeasible G W S x₁ z₁ := isMPQPFeasible_mpqpOptSol hP F c G W S hx₁
  have hz₂ : IsMPQPFeasible G W S x₂ z₂ := isMPQPFeasible_mpqpOptSol hP F c G W S hx₂
  have hzc : IsMPQPFeasible G W S (a • x₁ + b • x₂) (a • z₁ + b • z₂) :=
    hz₁.convex_comb hz₂ ha hb hab
  have hval : mpqpVal P F c Y G W S (a • x₁ + b • x₂) ≤
      mpqpObj P F c Y (a • x₁ + b • x₂) (a • z₁ + b • z₂) :=
    mpqpVal_le_of_isMPQPFeasible hP F c Y G W S hzc
  have hobj := (convexOn_mpqpObj_uncurry_of_posSemidef hM c).2
    (Set.mem_univ (x₁, z₁)) (Set.mem_univ (x₂, z₂)) ha hb hab
  change mpqpObj P F c Y (a • x₁ + b • x₂) (a • z₁ + b • z₂) ≤
      a * mpqpObj P F c Y x₁ z₁ + b * mpqpObj P F c Y x₂ z₂ at hobj
  rw [← mpqpVal_def P F c Y G W S x₁, ← mpqpVal_def P F c Y G W S x₂] at hobj
  exact hval.trans hobj

/-- Sharpness counterexample on `Fin 2`: replacing the off-diagonal cross-block `(F, Fᵀ)` in
`Matrix.fromBlocks P F Fᵀ Y` by its transpose `(Fᵀ, F)` makes `Matrix.fromBlocks P Fᵀ F Y`
positive semidefinite (with `P = 1` positive definite and `mpqpFeasibleParams = Set.univ`), while
the resulting value function $V^*(x) = \tfrac{1}{2} x_0^2 - \tfrac{1}{2} x_1^2$ is not convex on
`Set.univ`. -/
theorem not_convexOn_mpqpVal_of_transposed_cross_block_fin2 :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let F : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
    let Y : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0
    let G : Matrix (Fin 0) (Fin 2) ℝ := 0
    let W : Fin 0 → ℝ := 0
    let S : Matrix (Fin 0) (Fin 2) ℝ := 0
    P.PosDef ∧ (Matrix.fromBlocks P Fᵀ F Y).PosSemidef ∧
      mpqpFeasibleParams G W S = Set.univ ∧
      ¬ ConvexOn ℝ Set.univ (mpqpVal P F 0 Y G W S) := by
  intro P F Y G W S
  have hP : P.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    have hquad : star x ⬝ᵥ (P *ᵥ x) = (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [P, dotProduct, Fin.sum_univ_two]; ring
    rw [hquad]
    rcases hne with h0 | h1 <;> positivity
  have hM : (Matrix.fromBlocks P Fᵀ F Y).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [P, F, Y, Matrix.conjTranspose]
    · let z : Fin 2 → ℝ := u ∘ Sum.inl
      let x : Fin 2 → ℝ := u ∘ Sum.inr
      have hquad : star u ⬝ᵥ (Matrix.fromBlocks P Fᵀ F Y *ᵥ u) =
          (z 0) ^ 2 + (z 1 + x 0) ^ 2 := by
        rw [star_trivial, fromBlocks_mulVec, dotProduct_block]
        change z ⬝ᵥ (P *ᵥ z + Fᵀ *ᵥ x) + x ⬝ᵥ (F *ᵥ z + Y *ᵥ x) = _
        simp [P, F, Y, dotProduct, mulVec, Fin.sum_univ_two, z, x]
        ring
      rw [hquad]
      positivity
  have hfeas : mpqpFeasibleParams G W S = Set.univ := by
    ext x
    simp only [mem_mpqpFeasibleParams_iff, isMPQPFeasible_iff, Set.mem_univ, iff_true]
    exact ⟨0, fun i ↦ Fin.elim0 i⟩
  have hval : ∀ x : Fin 2 → ℝ,
      mpqpVal P F 0 Y G W S x = (1 / 2 : ℝ) * (x 0) ^ 2 - (1 / 2 : ℝ) * (x 1) ^ 2 := by
    intro x
    let zStar : Fin 2 → ℝ := fun i ↦ if i = 0 then -x 1 else 0
    have hzStar_obj : mpqpObj P F 0 Y x zStar =
        (1 / 2 : ℝ) * (x 0) ^ 2 - (1 / 2 : ℝ) * (x 1) ^ 2 := by
      simp [mpqpObj_def, P, F, Y, zStar, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    have hzStar_opt : IsMPQPOpt P F 0 Y G W S x zStar := by
      refine ⟨fun i ↦ Fin.elim0 i, fun w _ ↦ ?_⟩
      have hdiff : mpqpObj P F 0 Y x w - mpqpObj P F 0 Y x zStar =
          (1 / 2 : ℝ) * (w 0 + x 1) ^ 2 + (1 / 2 : ℝ) * (w 1) ^ 2 := by
        rw [hzStar_obj, mpqpObj_def]
        simp [P, F, Y, dotProduct, mulVec, Fin.sum_univ_two]
        ring
      have hnn : 0 ≤ (1 / 2 : ℝ) * (w 0 + x 1) ^ 2 + (1 / 2 : ℝ) * (w 1) ^ 2 := by positivity
      linarith
    rw [mpqpVal_eq_of_isMPQPOpt hzStar_opt, hzStar_obj]
  refine ⟨hP, hM, hfeas, fun hconv ↦ ?_⟩
  let x₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -1
  let x₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = 0 := by
    ext i; fin_cases i <;> simp [x₁, x₂]
  have hineq := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hineq
  simp only [smul_eq_mul, hval] at hineq
  norm_num [x₁, x₂] at hineq

end ValueConvexity

end PaperLib.Optimization

