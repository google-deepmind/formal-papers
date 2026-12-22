module

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Deriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Parametric Linear and Convex Matrix-Perturbation Sensitivity

This module develops parametric sensitivity analysis under linear coefficient-matrix perturbations
$A(\alpha) = A + \alpha G$ inside `namespace LinearProgramming`:

1. **Convex differentiable matrix-perturbation envelope theorem**: KKT optimality predicates
   (`PerturbedConvexPrimalFeasible`, `PerturbedConvexKKT`), strong-duality-to-KKT bridge, exact
   convex-tangent difference-quotient sandwich inequalities, directional right/left envelope
   derivatives from convergent multiplier sequences (`hasDerivWithinAt_of_perturbedConvexKKT`),
   and two-sided envelope derivatives (`hasDerivAt_of_perturbedConvexKKT`).
2. **Freund postoptimal LP matrix-perturbation sensitivity**: exact finite-difference sandwich
   bounds (`freund_diff_lower`, `freund_diff_upper`, `freund_quot_mem_Icc_of_lt`,
   `freund_quot_mem_Icc_of_gt`), directional and two-sided derivative characterizations, and local
   smoothness and exact derivative formula at any nondegenerate optimal LP basis
   (`IsNondegenerateOptimalBasis`, `hasDerivAt_perturbedLP_of_isNondegenerateOptimalBasis`).
3. **Nontrivial `Fin 2` witnesses and hypothesis sharpness**: a concrete `Fin 2` LP perturbation
   witness verifying the exact Freund derivative and a `Fin 2` kink counterexample demonstrating
   that two-sided differentiability fails without uniqueness or differentiability hypotheses.

## Main declarations

- `LinearProgramming.PerturbedConvexPrimalFeasible`, `LinearProgramming.PerturbedConvexKKT`,
  `LinearProgramming.perturbedConvexKKT_of_strongDuality`,
  `LinearProgramming.perturbedConvexKKT_diff_sandwich_of_lt`,
  `LinearProgramming.derivWithin_eq_of_perturbedConvexKKT_right`,
  `LinearProgramming.derivWithin_eq_of_perturbedConvexKKT_left`,
  `LinearProgramming.hasDerivWithinAt_right_of_perturbedConvexKKT`,
  `LinearProgramming.hasDerivAt_of_perturbedConvexKKT`.
- `LinearProgramming.freund_diff_lower`, `LinearProgramming.freund_diff_upper`,
  `LinearProgramming.freund_quot_mem_Icc_of_lt`,
  `LinearProgramming.freund_quot_mem_Icc_of_gt`,
  `LinearProgramming.deriv_eq_neg_dotProduct_mulVec_of_hasDerivAt`,
  `LinearProgramming.IsNondegenerateOptimalBasis`,
  `LinearProgramming.hasDerivAt_perturbedLP_of_isNondegenerateOptimalBasis`.

## References

* Luc Cote, Andy Sun, *On Locational Marginal Emissions in Electricity Markets: A Two-Layered
  Dispatch Mechanism and Its Fundamental Theorems*, arXiv:2603.19530 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace LinearProgramming

/-! ### Convex differentiable matrix-perturbation envelope theorem -/

section ConvexMatrixEnvelope

section FeasibilityDefs

variable {m n : Type*} [Fintype n]

/-- Primal feasibility for the matrix-perturbed problem `(A + α • G) *ᵥ x = b`, `x ≥ 0`. -/
def PerturbedConvexPrimalFeasible (A G : Matrix m n ℝ) (b : m → ℝ) (α : ℝ) (x : n → ℝ) :
    Prop :=
  IsPrimalFeasible (A + α • G) b x

lemma perturbedConvexPrimalFeasible_def (A G : Matrix m n ℝ) (b : m → ℝ) (α : ℝ) (x : n → ℝ) :
    PerturbedConvexPrimalFeasible A G b α x = IsPrimalFeasible (A + α • G) b x := rfl

@[simp, grind =]
lemma perturbedConvexPrimalFeasible_iff {A G : Matrix m n ℝ} {b : m → ℝ} {α : ℝ} {x : n → ℝ} :
    PerturbedConvexPrimalFeasible A G b α x ↔ (A + α • G) *ᵥ x = b ∧ ∀ j, 0 ≤ x j :=
  Iff.rfl

end FeasibilityDefs

variable {m n : Type*} [Fintype m] [Fintype n]

/-- KKT conditions for `min { c x : (A + α • G) *ᵥ x = b, x ≥ 0 }` with gradient map `grad`,
equality multiplier `p : m → ℝ`, and orthant multiplier `lam : n → ℝ`. -/
def PerturbedConvexKKT (A G : Matrix m n ℝ) (b : m → ℝ) (grad : (n → ℝ) → (n → ℝ))
    (α : ℝ) (x : n → ℝ) (p : m → ℝ) (lam : n → ℝ) : Prop :=
  PerturbedConvexPrimalFeasible A G b α x ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * x j = 0) ∧
    grad x = (A + α • G)ᵀ *ᵥ p + lam

lemma perturbedConvexKKT_def (A G : Matrix m n ℝ) (b : m → ℝ) (grad : (n → ℝ) → (n → ℝ))
    (α : ℝ) (x : n → ℝ) (p : m → ℝ) (lam : n → ℝ) :
    PerturbedConvexKKT A G b grad α x p lam =
      (PerturbedConvexPrimalFeasible A G b α x ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * x j = 0) ∧
        grad x = (A + α • G)ᵀ *ᵥ p + lam) := rfl

@[simp, grind =]
lemma perturbedConvexKKT_iff {A G : Matrix m n ℝ} {b : m → ℝ} {grad : (n → ℝ) → (n → ℝ)}
    {α : ℝ} {x : n → ℝ} {p : m → ℝ} {lam : n → ℝ} :
    PerturbedConvexKKT A G b grad α x p lam ↔
      PerturbedConvexPrimalFeasible A G b α x ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * x j = 0) ∧
        grad x = (A + α • G)ᵀ *ᵥ p + lam :=
  Iff.rfl

/-- Primal feasibility projection from `PerturbedConvexKKT`. -/
theorem PerturbedConvexKKT.primalFeasible {A G : Matrix m n ℝ} {b : m → ℝ}
    {grad : (n → ℝ) → (n → ℝ)} {α : ℝ} {x : n → ℝ} {p : m → ℝ} {lam : n → ℝ}
    (h : PerturbedConvexKKT A G b grad α x p lam) :
    PerturbedConvexPrimalFeasible A G b α x := h.1

/-- Orthant multiplier nonnegativity from `PerturbedConvexKKT`. -/
theorem PerturbedConvexKKT.lam_nonneg {A G : Matrix m n ℝ} {b : m → ℝ}
    {grad : (n → ℝ) → (n → ℝ)} {α : ℝ} {x : n → ℝ} {p : m → ℝ} {lam : n → ℝ}
    (h : PerturbedConvexKKT A G b grad α x p lam) (j : n) : 0 ≤ lam j := h.2.1 j

/-- Complementary slackness from `PerturbedConvexKKT`. -/
theorem PerturbedConvexKKT.compSlack {A G : Matrix m n ℝ} {b : m → ℝ}
    {grad : (n → ℝ) → (n → ℝ)} {α : ℝ} {x : n → ℝ} {p : m → ℝ} {lam : n → ℝ}
    (h : PerturbedConvexKKT A G b grad α x p lam) (j : n) : lam j * x j = 0 := h.2.2.1 j

/-- Stationarity equation from `PerturbedConvexKKT`. -/
theorem PerturbedConvexKKT.stationarity {A G : Matrix m n ℝ} {b : m → ℝ}
    {grad : (n → ℝ) → (n → ℝ)} {α : ℝ} {x : n → ℝ} {p : m → ℝ} {lam : n → ℝ}
    (h : PerturbedConvexKKT A G b grad α x p lam) :
    grad x = (A + α • G)ᵀ *ᵥ p + lam := h.2.2.2

/-- Linear functional induced by `v ⬝ᵥ ·` as a continuous linear map `(n → ℝ) →L[ℝ] ℝ`. -/
noncomputable def dotCLM (v : n → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ v ⬝ᵥ y
      map_add' := dotProduct_add v
      map_smul' := fun r y ↦ by simp [dotProduct_smul] }

@[simp]
lemma dotCLM_apply (v y : n → ℝ) : dotCLM v y = v ⬝ᵥ y := rfl

/-- First-order convexity tangent inequality on `(n → ℝ) → ℝ`: if `c` is convex and Fréchet
differentiable at `x` with gradient `grad x`, then `grad x ⬝ᵥ (y - x) ≤ c y - c x` for all `y`.
-/
theorem dotProduct_sub_le_sub_of_convexOn {c : (n → ℝ) → ℝ} {grad : (n → ℝ) → (n → ℝ)}
    {x : n → ℝ} (hc : ConvexOn ℝ univ c) (hderiv : HasFDerivAt c (dotCLM (grad x)) x)
    (y : n → ℝ) : grad x ⬝ᵥ (y - x) ≤ c y - c x := by
  have hslope : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (c (x + t • (y - x)) - c x) / t ≤ c y - c x := fun t ht ↦ by
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by ext j; simp; ring
    have hconv := hc.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    rw [← hpt] at hconv
    have hle : c (x + t • (y - x)) - c x ≤ t * (c y - c x) := by
      simp only [smul_eq_mul] at hconv
      linarith
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  let g : ℝ → ℝ := fun t ↦ c (x + t • (y - x))
  have hg : HasDerivAt g (grad x ⬝ᵥ (y - x)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have h0 : x + (0 : ℝ) • (y - x) = x := by simp
    have hderiv0 : HasFDerivAt c (dotCLM (grad x)) (x + (0 : ℝ) • (y - x)) := by
      simpa [h0] using hderiv
    have hcomp := hderiv0.comp_hasDerivAt 0 hline
    simpa only [Function.comp_def, dotCLM_apply] using hcomp
  have hlim : Tendsto (fun t : ℝ ↦ (c (x + t • (y - x)) - c x) / t)
      (𝓝[>] 0) (𝓝 (grad x ⬝ᵥ (y - x))) := by
    have hdt := hg.tendsto_slope_zero_right
    simpa [g, slope_def_field, div_eq_inv_mul] using hdt
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (c (x + t • (y - x)) - c x) / t ≤ c y - c x := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with t ht
    exact hslope t ht
  exact le_of_tendsto hlim hev

/-- **Strong duality to KKT bridge**: if `x` is primal feasible at `α`, `lam ≥ 0`, and `(x, p, lam)`
satisfies zero Lagrangian duality gap `c x ≤ c y - p ⬝ᵥ ((A + α • G) *ᵥ y - b) - lam ⬝ᵥ y` for
all `y : n → ℝ`, then `(x, p, lam)` satisfies `PerturbedConvexKKT`. -/
theorem perturbedConvexKKT_of_strongDuality {A G : Matrix m n ℝ} {b : m → ℝ}
    {c : (n → ℝ) → ℝ} {grad : (n → ℝ) → (n → ℝ)} {α : ℝ} {x : n → ℝ} {p : m → ℝ}
    {lam : n → ℝ} (hx : PerturbedConvexPrimalFeasible A G b α x) (hlam : ∀ j, 0 ≤ lam j)
    (hderiv : HasFDerivAt c (dotCLM (grad x)) x)
    (hsaddle : ∀ y : n → ℝ, c x ≤ c y - p ⬝ᵥ ((A + α • G) *ᵥ y - b) - lam ⬝ᵥ y) :
    PerturbedConvexKKT A G b grad α x p lam := by
  classical
  have hlamx0 : lam ⬝ᵥ x = 0 := by
    have hs := hsaddle x
    rw [hx.1, sub_self, dotProduct_zero, sub_zero] at hs
    have hnn : 0 ≤ lam ⬝ᵥ x := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (hx.2 j)
    linarith
  have hcomp : ∀ j, lam j * x j = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hlam k) (hx.2 k)).mp
      hlamx0 j (Finset.mem_univ j)
  let L : (n → ℝ) → ℝ := fun y ↦ c y - p ⬝ᵥ ((A + α • G) *ᵥ y - b) - lam ⬝ᵥ y
  have hmin : IsLocalMin L x := Filter.Eventually.of_forall fun y ↦ by
    have h1 := hsaddle y
    have h2 : L x = c x := by simp [L, hx.1, hlamx0]
    simpa only [L, h2] using h1
  have hLderiv : HasFDerivAt L (dotCLM (grad x - ((A + α • G)ᵀ *ᵥ p + lam))) x := by
    have hlin1 : HasFDerivAt (fun y : n → ℝ ↦ p ⬝ᵥ ((A + α • G) *ᵥ y - b))
        (dotCLM ((A + α • G)ᵀ *ᵥ p)) x := by
      have heq : (fun y : n → ℝ ↦ p ⬝ᵥ ((A + α • G) *ᵥ y - b)) =
          fun y ↦ dotCLM ((A + α • G)ᵀ *ᵥ p) y - p ⬝ᵥ b := by
        ext y
        rw [dotProduct_sub, dotCLM_apply, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
          dotProduct_comm]
      rw [heq]
      exact (dotCLM _).hasFDerivAt.sub_const _
    have hlin2 : HasFDerivAt (fun y : n → ℝ ↦ lam ⬝ᵥ y) (dotCLM lam) x :=
      (dotCLM lam).hasFDerivAt
    have hsub := (hderiv.sub hlin1).sub hlin2
    have hclm : dotCLM (grad x) - dotCLM ((A + α • G)ᵀ *ᵥ p) - dotCLM lam =
        dotCLM (grad x - ((A + α • G)ᵀ *ᵥ p + lam)) := by
      ext y; simp [dotCLM_apply, sub_dotProduct, add_dotProduct]; ring
    rwa [hclm] at hsub
  have hzero : dotCLM (grad x - ((A + α • G)ᵀ *ᵥ p + lam)) = 0 :=
    hLderiv.fderiv ▸ hmin.fderiv_eq_zero
  have hgrad : grad x = (A + α • G)ᵀ *ᵥ p + lam := sub_eq_zero.mp <| funext fun j ↦ by
    have h0 := congrArg (fun T : (n → ℝ) →L[ℝ] ℝ ↦ T (Pi.single j 1)) hzero
    simpa [dotCLM_apply] using h0
  exact ⟨hx, hlam, hcomp, hgrad⟩

omit [Fintype m] in
private lemma perturbedConvex_feas_step {A G : Matrix m n ℝ} {b : m → ℝ}
    {α₁ α₂ : ℝ} {x₁ x₂ : n → ℝ}
    (h1 : PerturbedConvexPrimalFeasible A G b α₁ x₁)
    (h2 : PerturbedConvexPrimalFeasible A G b α₂ x₂) :
    (A + α₁ • G) *ᵥ (x₂ - x₁) = -(α₂ - α₁) • (G *ᵥ x₂) := by
  have heq : (A + α₂ • G) *ᵥ x₂ = (A + α₁ • G) *ᵥ x₁ := h2.1.trans h1.1.symm
  have hsplit : (A + α₂ • G) *ᵥ x₂ = (A + α₁ • G) *ᵥ x₂ + (α₂ - α₁) • (G *ᵥ x₂) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Matrix.mulVec_sub]
  ext i
  have hi := congrFun (hsplit.symm.trans heq) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
  linarith

/-- **Convex-tangent sandwich bounds** under matrix perturbations: if `c` is convex and Fréchet
differentiable at `x₁` and `x₂`, `(x₁, p₁, lam₁)` satisfies KKT at `α₁`, `(x₂, p₂, lam₂)` satisfies
KKT at `α₂`, and `α₁ < α₂`, then
`-(p₁ ⬝ᵥ (G *ᵥ x₂)) ≤ (c x₂ - c x₁) / (α₂ - α₁) ≤ -(p₂ ⬝ᵥ (G *ᵥ x₁))`. -/
theorem perturbedConvexKKT_diff_sandwich_of_lt {A G : Matrix m n ℝ} {b : m → ℝ}
    {c : (n → ℝ) → ℝ} {grad : (n → ℝ) → (n → ℝ)} {α₁ α₂ : ℝ}
    {x₁ x₂ : n → ℝ} {p₁ p₂ : m → ℝ} {lam₁ lam₂ : n → ℝ}
    (hc : ConvexOn ℝ univ c)
    (hd₁ : HasFDerivAt c (dotCLM (grad x₁)) x₁)
    (hd₂ : HasFDerivAt c (dotCLM (grad x₂)) x₂)
    (hk₁ : PerturbedConvexKKT A G b grad α₁ x₁ p₁ lam₁)
    (hk₂ : PerturbedConvexKKT A G b grad α₂ x₂ p₂ lam₂)
    (hlt : α₁ < α₂) :
    -(p₁ ⬝ᵥ (G *ᵥ x₂)) ≤ (c x₂ - c x₁) / (α₂ - α₁) ∧
      (c x₂ - c x₁) / (α₂ - α₁) ≤ -(p₂ ⬝ᵥ (G *ᵥ x₁)) := by
  have hpos : 0 < α₂ - α₁ := sub_pos.mpr hlt
  have hlow_raw : grad x₁ ⬝ᵥ (x₂ - x₁) ≤ c x₂ - c x₁ :=
    dotProduct_sub_le_sub_of_convexOn hc hd₁ x₂
  have hhigh_raw : c x₂ - c x₁ ≤ grad x₂ ⬝ᵥ (x₂ - x₁) := by
    have h := dotProduct_sub_le_sub_of_convexOn hc hd₂ x₁
    rw [← neg_sub x₂ x₁, dotProduct_neg] at h
    linarith
  have hstep1 := perturbedConvex_feas_step hk₁.primalFeasible hk₂.primalFeasible
  have hstep2 := perturbedConvex_feas_step hk₂.primalFeasible hk₁.primalFeasible
  have hlhs_eq : grad x₁ ⬝ᵥ (x₂ - x₁) =
      -(α₂ - α₁) * (p₁ ⬝ᵥ (G *ᵥ x₂)) + lam₁ ⬝ᵥ x₂ := by
    rw [hk₁.stationarity, add_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      hstep1, dotProduct_smul, smul_eq_mul]
    have hlam1 : lam₁ ⬝ᵥ x₁ = 0 := Finset.sum_eq_zero fun j _ ↦ hk₁.compSlack j
    rw [dotProduct_sub, hlam1, sub_zero]
  have hrhs_eq : grad x₂ ⬝ᵥ (x₂ - x₁) =
      -(α₂ - α₁) * (p₂ ⬝ᵥ (G *ᵥ x₁)) - lam₂ ⬝ᵥ x₁ := by
    have hswap : grad x₂ ⬝ᵥ (x₂ - x₁) = -(grad x₂ ⬝ᵥ (x₁ - x₂)) := by
      rw [← dotProduct_neg, neg_sub]
    rw [hswap, hk₂.stationarity, add_dotProduct, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, hstep2, dotProduct_smul, smul_eq_mul]
    have hlam2 : lam₂ ⬝ᵥ x₂ = 0 := Finset.sum_eq_zero fun j _ ↦ hk₂.compSlack j
    rw [dotProduct_sub, hlam2, sub_zero]
    ring
  have hnn1 : 0 ≤ lam₁ ⬝ᵥ x₂ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hk₁.lam_nonneg j) (hk₂.primalFeasible.2 j)
  have hnn2 : 0 ≤ lam₂ ⬝ᵥ x₁ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hk₂.lam_nonneg j) (hk₁.primalFeasible.2 j)
  constructor
  · rw [le_div_iff₀ hpos]
    nlinarith
  · rw [div_le_iff₀ hpos]
    nlinarith

/-- **Envelope theorem for matrix-perturbed convex programs (right derivative identity)**:
under convexity and differentiability of `c`, KKT optimality at `α`, right differentiability of
the value function `z` at `α`, and a right-approaching sequence `αs k > α` with KKT points
`(xs k, ps k, lams k)` where `ps k → p`, the right derivative equals `-p ⬝ᵥ (G *ᵥ x)`. (Notice
no `o(‖x^{(i)} - x‖) / (α^{(i)} - α) → 0` assumption is needed thanks to the convex-tangent
sandwich!) -/
theorem derivWithin_eq_of_perturbedConvexKKT_right {A G : Matrix m n ℝ} {b : m → ℝ}
    {c : (n → ℝ) → ℝ} {grad : (n → ℝ) → (n → ℝ)} {z : ℝ → ℝ} {α d : ℝ}
    {x : n → ℝ} {p : m → ℝ} {lam : n → ℝ}
    {αs : ℕ → ℝ} {xs : ℕ → n → ℝ} {ps : ℕ → m → ℝ} {lams : ℕ → n → ℝ}
    (hc : ConvexOn ℝ univ c)
    (hd : ∀ y, HasFDerivAt c (dotCLM (grad y)) y)
    (hk : PerturbedConvexKKT A G b grad α x p lam) (hzα : z α = c x)
    (hz : HasDerivWithinAt z d (Ici α) α)
    (hα_gt : ∀ k, α < αs k) (hα_lim : Tendsto αs atTop (𝓝 α))
    (hk_seq : ∀ k, PerturbedConvexKKT A G b grad (αs k) (xs k) (ps k) (lams k))
    (hz_seq : ∀ k, z (αs k) = c (xs k))
    (hx_lim : Tendsto xs atTop (𝓝 x)) (hp_lim : Tendsto ps atTop (𝓝 p)) :
    d = -(p ⬝ᵥ (G *ᵥ x)) := by
  have hslope : Tendsto (fun k ↦ (c (xs k) - c x) / (αs k - α)) atTop (𝓝 d) := by
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp hz
    have hsub : Tendsto αs atTop (𝓝[Ici α \ {α}] α) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα_lim
        (Filter.Eventually.of_forall fun k ↦ ⟨(hα_gt k).le, (hα_gt k).ne'⟩)
    have hcomp := ht.comp hsub
    refine hcomp.congr fun k ↦ ?_
    simp [slope_def_field, hz_seq k, hzα]
  have hlow : ∀ k, -(p ⬝ᵥ (G *ᵥ xs k)) ≤ (c (xs k) - c x) / (αs k - α) := fun k ↦
    (perturbedConvexKKT_diff_sandwich_of_lt hc (hd x) (hd (xs k)) hk (hk_seq k) (hα_gt k)).1
  have hhigh : ∀ k, (c (xs k) - c x) / (αs k - α) ≤ -(ps k ⬝ᵥ (G *ᵥ x)) := fun k ↦
    (perturbedConvexKKT_diff_sandwich_of_lt hc (hd x) (hd (xs k)) hk (hk_seq k) (hα_gt k)).2
  have hlow_lim : Tendsto (fun k ↦ -(p ⬝ᵥ (G *ᵥ xs k))) atTop (𝓝 (-(p ⬝ᵥ (G *ᵥ x)))) := by
    have hcont : Continuous (fun y : n → ℝ ↦ -(p ⬝ᵥ (G *ᵥ y))) := by fun_prop
    exact (hcont.tendsto x).comp hx_lim
  have hhigh_lim : Tendsto (fun k ↦ -(ps k ⬝ᵥ (G *ᵥ x))) atTop (𝓝 (-(p ⬝ᵥ (G *ᵥ x)))) := by
    have hcont : Continuous (fun q : m → ℝ ↦ -(q ⬝ᵥ (G *ᵥ x))) := by fun_prop
    exact (hcont.tendsto p).comp hp_lim
  exact le_antisymm (le_of_tendsto_of_tendsto hslope hhigh_lim (Eventually.of_forall hhigh))
    (le_of_tendsto_of_tendsto hlow_lim hslope (Eventually.of_forall hlow))

/-- Symmetric left-sided envelope derivative identity from a left-approaching sequence `αs k < α`.
-/
theorem derivWithin_eq_of_perturbedConvexKKT_left {A G : Matrix m n ℝ} {b : m → ℝ}
    {c : (n → ℝ) → ℝ} {grad : (n → ℝ) → (n → ℝ)} {z : ℝ → ℝ} {α d : ℝ}
    {x : n → ℝ} {p : m → ℝ} {lam : n → ℝ}
    {αs : ℕ → ℝ} {xs : ℕ → n → ℝ} {ps : ℕ → m → ℝ} {lams : ℕ → n → ℝ}
    (hc : ConvexOn ℝ univ c)
    (hd : ∀ y, HasFDerivAt c (dotCLM (grad y)) y)
    (hk : PerturbedConvexKKT A G b grad α x p lam) (hzα : z α = c x)
    (hz : HasDerivWithinAt z d (Iic α) α)
    (hα_lt : ∀ k, αs k < α) (hα_lim : Tendsto αs atTop (𝓝 α))
    (hk_seq : ∀ k, PerturbedConvexKKT A G b grad (αs k) (xs k) (ps k) (lams k))
    (hz_seq : ∀ k, z (αs k) = c (xs k))
    (hx_lim : Tendsto xs atTop (𝓝 x)) (hp_lim : Tendsto ps atTop (𝓝 p)) :
    d = -(p ⬝ᵥ (G *ᵥ x)) := by
  have hslope : Tendsto (fun k ↦ (c (xs k) - c x) / (αs k - α)) atTop (𝓝 d) := by
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp hz
    have hsub : Tendsto αs atTop (𝓝[Iic α \ {α}] α) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα_lim
        (Filter.Eventually.of_forall fun k ↦ ⟨(hα_lt k).le, (hα_lt k).ne⟩)
    have hcomp := ht.comp hsub
    refine hcomp.congr fun k ↦ ?_
    simp [slope_def_field, hz_seq k, hzα]
  have hlow : ∀ k, -(ps k ⬝ᵥ (G *ᵥ x)) ≤ (c (xs k) - c x) / (αs k - α) := fun k ↦ by
    have hs := perturbedConvexKKT_diff_sandwich_of_lt hc (hd (xs k)) (hd x) (hk_seq k) hk
      (hα_lt k)
    have heq : (c (xs k) - c x) / (αs k - α) = (c x - c (xs k)) / (α - αs k) := by
      have hne : α - αs k ≠ 0 := (sub_pos.mpr (hα_lt k)).ne'
      have hne' : αs k - α ≠ 0 := (sub_ne_zero.mpr (hα_lt k).ne)
      field_simp
      ring
    rw [heq]; exact hs.1
  have hhigh : ∀ k, (c (xs k) - c x) / (αs k - α) ≤ -(p ⬝ᵥ (G *ᵥ xs k)) := fun k ↦ by
    have hs := perturbedConvexKKT_diff_sandwich_of_lt hc (hd (xs k)) (hd x) (hk_seq k) hk
      (hα_lt k)
    have heq : (c (xs k) - c x) / (αs k - α) = (c x - c (xs k)) / (α - αs k) := by
      have hne : α - αs k ≠ 0 := (sub_pos.mpr (hα_lt k)).ne'
      have hne' : αs k - α ≠ 0 := (sub_ne_zero.mpr (hα_lt k).ne)
      field_simp
      ring
    rw [heq]; exact hs.2
  have hlow_lim : Tendsto (fun k ↦ -(ps k ⬝ᵥ (G *ᵥ x))) atTop (𝓝 (-(p ⬝ᵥ (G *ᵥ x)))) := by
    have hcont : Continuous (fun q : m → ℝ ↦ -(q ⬝ᵥ (G *ᵥ x))) := by fun_prop
    exact (hcont.tendsto p).comp hp_lim
  have hhigh_lim : Tendsto (fun k ↦ -(p ⬝ᵥ (G *ᵥ xs k))) atTop (𝓝 (-(p ⬝ᵥ (G *ᵥ x)))) := by
    have hcont : Continuous (fun y : n → ℝ ↦ -(p ⬝ᵥ (G *ᵥ y))) := by fun_prop
    exact (hcont.tendsto x).comp hx_lim
  exact le_antisymm (le_of_tendsto_of_tendsto hslope hhigh_lim (Eventually.of_forall hhigh))
    (le_of_tendsto_of_tendsto hlow_lim hslope (Eventually.of_forall hlow))

/-- Right-sided `HasDerivWithinAt` inferred directly from convergent KKT selectors on `𝓝[>] α`
(without pre-assuming differentiability of `z`). -/
theorem hasDerivWithinAt_right_of_perturbedConvexKKT {A G : Matrix m n ℝ} {b : m → ℝ}
    {c : (n → ℝ) → ℝ} {grad : (n → ℝ) → (n → ℝ)} {z : ℝ → ℝ} {α : ℝ}
    {x : n → ℝ} {p : m → ℝ} {lam : n → ℝ}
    {xs : ℝ → n → ℝ} {ps : ℝ → m → ℝ} {lams : ℝ → n → ℝ}
    (hc : ConvexOn ℝ univ c) (hd : ∀ y, HasFDerivAt c (dotCLM (grad y)) y)
    (hk : PerturbedConvexKKT A G b grad α x p lam) (hzα : z α = c x)
    (hk_nhds : ∀ᶠ α' in 𝓝[>] α,
      PerturbedConvexKKT A G b grad α' (xs α') (ps α') (lams α') ∧ z α' = c (xs α'))
    (hx_lim : Tendsto xs (𝓝[>] α) (𝓝 x)) (hp_lim : Tendsto ps (𝓝[>] α) (𝓝 p)) :
    HasDerivWithinAt z (-(p ⬝ᵥ (G *ᵥ x))) (Ici α) α := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope]
  have hsub : 𝓝[Ioi α \ {α}] α ≤ 𝓝[>] α := nhdsWithin_mono _ Set.sdiff_subset
  have hlow_ev : ∀ᶠ α' in 𝓝[Ioi α \ {α}] α, -(p ⬝ᵥ (G *ᵥ xs α')) ≤ slope z α α' := by
    filter_upwards [hsub hk_nhds, self_mem_nhdsWithin] with α' ⟨hk', hz'⟩ hmem
    have hs := (perturbedConvexKKT_diff_sandwich_of_lt hc (hd x) (hd (xs α')) hk hk' hmem.1).1
    simpa [slope_def_field, hz', hzα] using hs
  have hhigh_ev : ∀ᶠ α' in 𝓝[Ioi α \ {α}] α, slope z α α' ≤ -(ps α' ⬝ᵥ (G *ᵥ x)) := by
    filter_upwards [hsub hk_nhds, self_mem_nhdsWithin] with α' ⟨hk', hz'⟩ hmem
    have hs := (perturbedConvexKKT_diff_sandwich_of_lt hc (hd x) (hd (xs α')) hk hk' hmem.1).2
    simpa [slope_def_field, hz', hzα] using hs
  have hlow_lim : Tendsto (fun α' ↦ -(p ⬝ᵥ (G *ᵥ xs α'))) (𝓝[Ioi α \ {α}] α)
      (𝓝 (-(p ⬝ᵥ (G *ᵥ x)))) := by
    have hcont : Continuous (fun y : n → ℝ ↦ -(p ⬝ᵥ (G *ᵥ y))) := by fun_prop
    exact ((hcont.tendsto x).comp hx_lim).mono_left hsub
  have hhigh_lim : Tendsto (fun α' ↦ -(ps α' ⬝ᵥ (G *ᵥ x))) (𝓝[Ioi α \ {α}] α)
      (𝓝 (-(p ⬝ᵥ (G *ᵥ x)))) := by
    have hcont : Continuous (fun q : m → ℝ ↦ -(q ⬝ᵥ (G *ᵥ x))) := by fun_prop
    exact ((hcont.tendsto p).comp hp_lim).mono_left hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim hlow_ev hhigh_ev

/-- Two-sided `HasDerivAt` for a matrix-perturbed convex program when continuous KKT selectors
exist on a neighborhood of `α`. -/
theorem hasDerivAt_of_perturbedConvexKKT {A G : Matrix m n ℝ} {b : m → ℝ}
    {c : (n → ℝ) → ℝ} {grad : (n → ℝ) → (n → ℝ)} {z : ℝ → ℝ} {α : ℝ}
    {x : n → ℝ} {p : m → ℝ} {lam : n → ℝ}
    {xs : ℝ → n → ℝ} {ps : ℝ → m → ℝ} {lams : ℝ → n → ℝ}
    (hc : ConvexOn ℝ univ c) (hd : ∀ y, HasFDerivAt c (dotCLM (grad y)) y)
    (hk : PerturbedConvexKKT A G b grad α x p lam) (hzα : z α = c x)
    (hk_nhds : ∀ᶠ α' in 𝓝[≠] α,
      PerturbedConvexKKT A G b grad α' (xs α') (ps α') (lams α') ∧ z α' = c (xs α'))
    (hx_lim : Tendsto xs (𝓝[≠] α) (𝓝 x)) (hp_lim : Tendsto ps (𝓝[≠] α) (𝓝 p)) :
    HasDerivAt z (-(p ⬝ᵥ (G *ᵥ x))) α := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlow_ev : ∀ᶠ α' in 𝓝[≠] α,
      min (-(p ⬝ᵥ (G *ᵥ xs α'))) (-(ps α' ⬝ᵥ (G *ᵥ x))) ≤ slope z α α' := by
    filter_upwards [hk_nhds, self_mem_nhdsWithin] with α' ⟨hk', hz'⟩ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs := (perturbedConvexKKT_diff_sandwich_of_lt hc (hd (xs α')) (hd x) hk' hk hlt).1
      have heq : slope z α α' = (c x - c (xs α')) / (α - α') := by
        have hne' : α - α' ≠ 0 := (sub_pos.mpr hlt).ne'
        have hne'' : α' - α ≠ 0 := (sub_ne_zero.mpr hlt.ne)
        rw [slope_def_field, hz', hzα]
        field_simp
        ring
      rw [heq]; exact min_le_of_right_le hs
    · have hs := (perturbedConvexKKT_diff_sandwich_of_lt hc (hd x) (hd (xs α')) hk hk' hgt).1
      have heq : slope z α α' = (c (xs α') - c x) / (α' - α) := by
        rw [slope_def_field, hz', hzα]
      rw [heq]; exact min_le_of_left_le hs
  have hhigh_ev : ∀ᶠ α' in 𝓝[≠] α,
      slope z α α' ≤ max (-(p ⬝ᵥ (G *ᵥ xs α'))) (-(ps α' ⬝ᵥ (G *ᵥ x))) := by
    filter_upwards [hk_nhds, self_mem_nhdsWithin] with α' ⟨hk', hz'⟩ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs := (perturbedConvexKKT_diff_sandwich_of_lt hc (hd (xs α')) (hd x) hk' hk hlt).2
      have heq : slope z α α' = (c x - c (xs α')) / (α - α') := by
        have hne' : α - α' ≠ 0 := (sub_pos.mpr hlt).ne'
        have hne'' : α' - α ≠ 0 := (sub_ne_zero.mpr hlt.ne)
        rw [slope_def_field, hz', hzα]
        field_simp
        ring
      rw [heq]; exact le_max_of_le_left hs
    · have hs := (perturbedConvexKKT_diff_sandwich_of_lt hc (hd x) (hd (xs α')) hk hk' hgt).2
      have heq : slope z α α' = (c (xs α') - c x) / (α' - α) := by
        rw [slope_def_field, hz', hzα]
      rw [heq]; exact le_max_of_le_right hs
  have h1_lim : Tendsto (fun α' ↦ -(p ⬝ᵥ (G *ᵥ xs α'))) (𝓝[≠] α)
      (𝓝 (-(p ⬝ᵥ (G *ᵥ x)))) := by
    have hcont : Continuous (fun y : n → ℝ ↦ -(p ⬝ᵥ (G *ᵥ y))) := by fun_prop
    exact (hcont.tendsto x).comp hx_lim
  have h2_lim : Tendsto (fun α' ↦ -(ps α' ⬝ᵥ (G *ᵥ x))) (𝓝[≠] α)
      (𝓝 (-(p ⬝ᵥ (G *ᵥ x)))) := by
    have hcont : Continuous (fun q : m → ℝ ↦ -(q ⬝ᵥ (G *ᵥ x))) := by fun_prop
    exact (hcont.tendsto p).comp hp_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h1_lim.min h2_lim) (by simpa using h1_lim.max h2_lim) hlow_ev hhigh_ev

end ConvexMatrixEnvelope

/-! ### Freund postoptimal LP coefficient-matrix perturbation sensitivity -/

section FreundLPSensitivity

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Freund LP perturbation lower difference bound**: if `(x₁, p₁)` is primal-dual optimal at `α₁`
and `(x₂, p₂)` is primal-dual optimal at `α₂`, then
`-(α₂ - α₁) * (p₁ ⬝ᵥ (G *ᵥ x₂)) ≤ c ⬝ᵥ x₂ - c ⬝ᵥ x₁`. -/
theorem freund_diff_lower {A G : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {α₁ α₂ : ℝ}
    {x₁ x₂ : n → ℝ} {p₁ : m → ℝ}
    (hx₁ : IsPrimalOptimal (A + α₁ • G) b c x₁) (hp₁ : IsDualOptimal (A + α₁ • G) b c p₁)
    (hx₂ : IsPrimalOptimal (A + α₂ • G) b c x₂) :
    -(α₂ - α₁) * (p₁ ⬝ᵥ (G *ᵥ x₂)) ≤ c ⬝ᵥ x₂ - c ⬝ᵥ x₁ := by
  have hgap : c ⬝ᵥ x₁ = b ⬝ᵥ p₁ := by
    obtain ⟨y, hy, hEq⟩ := exists_isDualFeasible_of_isPrimalOptimal hx₁
    have hy_opt : IsDualOptimal (A + α₁ • G) b c y :=
      ⟨hy, fun _ hy' ↦ (weak_duality hx₁.isPrimalFeasible hy').trans_eq hEq.symm⟩
    have hb : b ⬝ᵥ y = b ⬝ᵥ p₁ :=
      le_antisymm (hp₁.dotProduct_le hy) (hy_opt.dotProduct_le hp₁.isDualFeasible)
    linarith
  have hstep : (A + α₁ • G) *ᵥ x₂ = b - (α₂ - α₁) • (G *ᵥ x₂) := by
    have h2 := hx₂.isPrimalFeasible.mulVec_eq
    ext i
    have hi := congrFun h2 i
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.sub_apply, Pi.smul_apply] at hi ⊢
    have hsplit : ∑ j : n, (A i j + α₂ * G i j) * x₂ j =
        ∑ j : n, (A i j + α₁ * G i j) * x₂ j +
          (α₂ - α₁) * ∑ j : n, G i j * x₂ j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hweak : ((A + α₁ • G)ᵀ *ᵥ p₁) ⬝ᵥ x₂ ≤ c ⬝ᵥ x₂ :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (hp₁.isDualFeasible.le j) (hx₂.isPrimalFeasible.nonneg j)
  have hswap : ((A + α₁ • G)ᵀ *ᵥ p₁) ⬝ᵥ x₂ = p₁ ⬝ᵥ ((A + α₁ • G) *ᵥ x₂) := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [hswap, hstep, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm p₁ b,
    ← hgap] at hweak
  linarith

/-- **Freund LP perturbation upper difference bound**: if `(x₁, p₁)` is primal-dual optimal at `α₁`
and `(x₂, p₂)` is primal-dual optimal at `α₂`, then
`c ⬝ᵥ x₂ - c ⬝ᵥ x₁ ≤ -(α₂ - α₁) * (p₂ ⬝ᵥ (G *ᵥ x₁))`. -/
theorem freund_diff_upper {A G : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {α₁ α₂ : ℝ}
    {x₁ x₂ : n → ℝ} {p₂ : m → ℝ}
    (hx₁ : IsPrimalOptimal (A + α₁ • G) b c x₁)
    (hx₂ : IsPrimalOptimal (A + α₂ • G) b c x₂) (hp₂ : IsDualOptimal (A + α₂ • G) b c p₂) :
    c ⬝ᵥ x₂ - c ⬝ᵥ x₁ ≤ -(α₂ - α₁) * (p₂ ⬝ᵥ (G *ᵥ x₁)) := by
  have h := freund_diff_lower hx₂ hp₂ hx₁
  linarith

/-- **Freund LP difference-quotient sandwich for `α₁ < α₂`**. -/
theorem freund_quot_mem_Icc_of_lt {A G : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {α₁ α₂ : ℝ}
    {x₁ x₂ : n → ℝ} {p₁ p₂ : m → ℝ}
    (hx₁ : IsPrimalOptimal (A + α₁ • G) b c x₁) (hp₁ : IsDualOptimal (A + α₁ • G) b c p₁)
    (hx₂ : IsPrimalOptimal (A + α₂ • G) b c x₂) (hp₂ : IsDualOptimal (A + α₂ • G) b c p₂)
    (hlt : α₁ < α₂) :
    (c ⬝ᵥ x₂ - c ⬝ᵥ x₁) / (α₂ - α₁) ∈
      Set.Icc (-(p₁ ⬝ᵥ (G *ᵥ x₂))) (-(p₂ ⬝ᵥ (G *ᵥ x₁))) := by
  have hpos : 0 < α₂ - α₁ := sub_pos.mpr hlt
  refine ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩
  · have h := freund_diff_lower hx₁ hp₁ hx₂
    linarith
  · have h := freund_diff_upper hx₁ hx₂ hp₂
    linarith

/-- **Freund LP difference-quotient sandwich for `α₂ < α₁`**. -/
theorem freund_quot_mem_Icc_of_gt {A G : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {α₁ α₂ : ℝ}
    {x₁ x₂ : n → ℝ} {p₁ p₂ : m → ℝ}
    (hx₁ : IsPrimalOptimal (A + α₁ • G) b c x₁) (hp₁ : IsDualOptimal (A + α₁ • G) b c p₁)
    (hx₂ : IsPrimalOptimal (A + α₂ • G) b c x₂) (hp₂ : IsDualOptimal (A + α₂ • G) b c p₂)
    (hlt : α₂ < α₁) :
    (c ⬝ᵥ x₂ - c ⬝ᵥ x₁) / (α₂ - α₁) ∈
      Set.Icc (-(p₂ ⬝ᵥ (G *ᵥ x₁))) (-(p₁ ⬝ᵥ (G *ᵥ x₂))) := by
  have hs := freund_quot_mem_Icc_of_lt hx₂ hp₂ hx₁ hp₁ hlt
  have heq : (c ⬝ᵥ x₂ - c ⬝ᵥ x₁) / (α₂ - α₁) = (c ⬝ᵥ x₁ - c ⬝ᵥ x₂) / (α₁ - α₂) := by
    have hne : α₁ - α₂ ≠ 0 := (sub_pos.mpr hlt).ne'
    have hne' : α₂ - α₁ ≠ 0 := (sub_ne_zero.mpr hlt.ne)
    field_simp
    ring
  rwa [heq]

/-- **Freund derivative formula under differentiability and selector convergence**: if `z` has
derivative `d` at `α`, and right/left sequences of primal-dual optimal solutions converge to
`(x, p)`, then `d = -(p ⬝ᵥ (G *ᵥ x))`. -/
theorem deriv_eq_neg_dotProduct_mulVec_of_hasDerivAt {A G : Matrix m n ℝ} {b : m → ℝ}
    {c : (n → ℝ)} {z : ℝ → ℝ} {α d : ℝ} {x : n → ℝ} {p : m → ℝ}
    {αs : ℕ → ℝ} {xs : ℕ → n → ℝ} {ps : ℕ → m → ℝ}
    (hx : IsPrimalOptimal (A + α • G) b c x) (hp : IsDualOptimal (A + α • G) b c p)
    (hzα : z α = c ⬝ᵥ x) (hz : HasDerivAt z d α)
    (hα_ne : ∀ k, αs k ≠ α) (hα_lim : Tendsto αs atTop (𝓝 α))
    (hx_seq : ∀ k, IsPrimalOptimal (A + αs k • G) b c (xs k))
    (hp_seq : ∀ k, IsDualOptimal (A + αs k • G) b c (ps k))
    (hz_seq : ∀ k, z (αs k) = c ⬝ᵥ xs k)
    (hx_lim : Tendsto xs atTop (𝓝 x)) (hp_lim : Tendsto ps atTop (𝓝 p)) :
    d = -(p ⬝ᵥ (G *ᵥ x)) := by
  have hslope : Tendsto (fun k ↦ (c ⬝ᵥ xs k - c ⬝ᵥ x) / (αs k - α)) atTop (𝓝 d) := by
    have ht := hz.tendsto_slope
    have hsub : Tendsto αs atTop (𝓝[≠] α) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα_lim
        (Eventually.of_forall hα_ne)
    refine (ht.comp hsub).congr fun k ↦ ?_
    simp [slope_def_field, hz_seq k, hzα]
  have hlow : ∀ k, min (-(p ⬝ᵥ (G *ᵥ xs k))) (-(ps k ⬝ᵥ (G *ᵥ x))) ≤
      (c ⬝ᵥ xs k - c ⬝ᵥ x) / (αs k - α) := fun k ↦ by
    rcases lt_or_gt_of_ne (hα_ne k) with hlt | hgt
    · exact min_le_of_right_le
        (freund_quot_mem_Icc_of_gt hx hp (hx_seq k) (hp_seq k) hlt).1
    · exact min_le_of_left_le
        (freund_quot_mem_Icc_of_lt hx hp (hx_seq k) (hp_seq k) hgt).1
  have hhigh : ∀ k, (c ⬝ᵥ xs k - c ⬝ᵥ x) / (αs k - α) ≤
      max (-(p ⬝ᵥ (G *ᵥ xs k))) (-(ps k ⬝ᵥ (G *ᵥ x))) := fun k ↦ by
    rcases lt_or_gt_of_ne (hα_ne k) with hlt | hgt
    · exact le_max_of_le_left
        (freund_quot_mem_Icc_of_gt hx hp (hx_seq k) (hp_seq k) hlt).2
    · exact le_max_of_le_right
        (freund_quot_mem_Icc_of_lt hx hp (hx_seq k) (hp_seq k) hgt).2
  have h1_lim : Tendsto (fun k ↦ -(p ⬝ᵥ (G *ᵥ xs k))) atTop (𝓝 (-(p ⬝ᵥ (G *ᵥ x)))) := by
    have hcont : Continuous (fun y : n → ℝ ↦ -(p ⬝ᵥ (G *ᵥ y))) := by fun_prop
    exact (hcont.tendsto x).comp hx_lim
  have h2_lim : Tendsto (fun k ↦ -(ps k ⬝ᵥ (G *ᵥ x))) atTop (𝓝 (-(p ⬝ᵥ (G *ᵥ x)))) := by
    have hcont : Continuous (fun q : m → ℝ ↦ -(q ⬝ᵥ (G *ᵥ x))) := by fun_prop
    exact (hcont.tendsto p).comp hp_lim
  exact le_antisymm
    (le_of_tendsto_of_tendsto hslope
      (by simpa using h1_lim.max h2_lim) (Eventually.of_forall hhigh))
    (le_of_tendsto_of_tendsto
      (by simpa using h1_lim.min h2_lim) hslope (Eventually.of_forall hlow))

/-- A column-basis `B : m ↪ n` is a **nondegenerate optimal basis** for `(A + α • G, b, c)` if
`A_B(α)` is invertible, every basic primal coordinate is strictly positive, and every non-basic dual
slack is strictly positive. -/
def IsNondegenerateOptimalBasis [DecidableEq m] (A G : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (α : ℝ) (B : m ↪ n) : Prop :=
  let AB := (A + α • G).submatrix id B
  let xB := AB⁻¹ *ᵥ b
  let pB := (ABᵀ)⁻¹ *ᵥ (c ∘ B)
  IsUnit AB.det ∧ (∀ i : m, 0 < xB i) ∧
    (∀ j : n, j ∉ Set.range B → ((A + α • G)ᵀ *ᵥ pB) j < c j)

omit [Fintype n] in
lemma isNondegenerateOptimalBasis_def [DecidableEq m] (A G : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (α : ℝ) (B : m ↪ n) :
    IsNondegenerateOptimalBasis A G b c α B =
      (IsUnit ((A + α • G).submatrix id B).det ∧
        (∀ i : m, 0 < (((A + α • G).submatrix id B)⁻¹ *ᵥ b) i) ∧
        (∀ j : n, j ∉ Set.range B →
          ((A + α • G)ᵀ *ᵥ ((((A + α • G).submatrix id B)ᵀ)⁻¹ *ᵥ (c ∘ B))) j < c j)) := rfl

end FreundLPSensitivity

section BasisHelpers

variable {m n : Type*}

/-- Basic primal vector supported on `range B` induced by `xB : m → ℝ`. -/
noncomputable def basisPrimalVec (B : m ↪ n) (xB : m → ℝ) : n → ℝ := by
  classical
  exact fun j ↦ if h : ∃ i, B i = j then xB h.choose else 0

@[simp]
lemma basisPrimalVec_apply_basis (B : m ↪ n) (xB : m → ℝ) (i : m) :
    basisPrimalVec B xB (B i) = xB i := by
  classical
  have hex : ∃ i', B i' = B i := ⟨i, rfl⟩
  simp only [basisPrimalVec]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg xB (B.injective hex.choose_spec)

lemma basisPrimalVec_apply_not_mem (B : m ↪ n) (xB : m → ℝ) {j : n} (hj : j ∉ Set.range B) :
    basisPrimalVec B xB j = 0 := by
  classical
  have hne : ¬ ∃ i, B i = j := by simpa [Set.mem_range] using hj
  simp [basisPrimalVec, hne]

end BasisHelpers

section FreundLPSensitivity2

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma mulVec_basisPrimalVec (M : Matrix m n ℝ) (B : m ↪ n) (xB : m → ℝ) :
    M *ᵥ basisPrimalVec B xB = M.submatrix id B *ᵥ xB := by
  classical
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j ↦ j ∈ Set.range B)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ Set.range B),
      M i j * basisPrimalVec B xB j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := (Finset.mem_filter.mp hj).2
    rw [basisPrimalVec_apply_not_mem B xB hj', mul_zero]
  rw [hzero, add_zero]
  refine (Finset.sum_bij (fun i' _ ↦ B i') (fun i' _ ↦ by simp)
    (fun _ _ _ _ h ↦ B.injective h)
    (fun j hj ↦ ?_) (fun i' _ ↦ by rw [basisPrimalVec_apply_basis])).symm
  obtain ⟨i', rfl⟩ := Set.mem_range.mp (Finset.mem_filter.mp hj).2
  exact ⟨i', Finset.mem_univ i', rfl⟩

omit [Fintype n] in
private lemma basisDual_mulVec_eq {R : Type*} [CommRing R] (M : Matrix m n R) (B : m ↪ n)
    (p : m → R) (i : m) :
    (Mᵀ *ᵥ p) (B i) = ((M.submatrix id B)ᵀ *ᵥ p) i := by
  simp [Matrix.mulVec, dotProduct]

omit [Fintype n] in
private lemma continuous_det_submatrix [DecidableEq m] (A G : Matrix m n ℝ) (B : m ↪ n) :
    Continuous (fun α : ℝ ↦ ((A + α • G).submatrix id B).det) := by
  rw [funext fun α ↦ Matrix.det_apply ((A + α • G).submatrix id B)]
  refine continuous_finsetSum _ fun σ _ ↦
    Continuous.const_smul (continuous_finsetProd _ fun i _ ↦ ?_) _
  simp only [Matrix.submatrix_apply, id_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact continuous_const.add (continuous_id.mul continuous_const)

omit [Fintype n] in
private lemma continuousAt_inv_submatrix [DecidableEq m] (A G : Matrix m n ℝ) (B : m ↪ n) {α₀ : ℝ}
    (hdet : ((A + α₀ • G).submatrix id B).det ≠ 0) :
    ContinuousAt (fun α : ℝ ↦ ((A + α • G).submatrix id B)⁻¹) α₀ := by
  have hinv_eq : ∀ᶠ α in 𝓝 α₀,
      ((A + α • G).submatrix id B)⁻¹ =
        (((A + α • G).submatrix id B).det)⁻¹ • ((A + α • G).submatrix id B).adjugate := by
    filter_upwards [(continuous_det_submatrix A G B).continuousAt.eventually_ne hdet] with α _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hadj : Continuous (fun α : ℝ ↦ ((A + α • G).submatrix id B).adjugate) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hfun : (fun α : ℝ ↦ ((A + α • G).submatrix id B).adjugate i j) =
        fun α : ℝ ↦ ∑ σ : Equiv.Perm m,
          Equiv.Perm.sign σ • ∏ k : m,
            (if σ k = j then (1 : Matrix m m ℝ) i k
              else ((A + α • G).submatrix id B) (σ k) k) := by
      ext α
      simp only [Matrix.adjugate_apply, Matrix.updateRow_apply, Matrix.det_apply,
        Pi.single_apply, Matrix.one_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg (Equiv.Perm.sign σ • ·)
        (Finset.prod_congr rfl fun k _ ↦ ?_)
      by_cases hkj : σ k = j <;> simp [hkj, eq_comm]
    rw [hfun]
    refine continuous_finsetSum _ fun σ _ ↦
      Continuous.const_smul (continuous_finsetProd _ fun k _ ↦ ?_) (Equiv.Perm.sign σ)
    by_cases hkj : σ k = j
    · simp only [hkj, ↓reduceIte]; exact continuous_const
    · simp only [hkj, ↓reduceIte, Matrix.submatrix_apply, id_eq, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact continuous_const.add (continuous_id.mul continuous_const)
  exact ((continuous_det_submatrix A G B).continuousAt.inv₀ hdet |>.smul
    hadj.continuousAt).congr (hinv_eq.mono fun _ h ↦ h.symm)

/-- **Freund LP derivative formula at a nondegenerate optimal basis**: if `B` is a nondegenerate
optimal basis of `(A + α₀ • G, b, c)` with basic primal `x₀` and dual `p₀`, then `z` is
differentiable at `α₀` with `HasDerivAt z (-(p₀ ⬝ᵥ (G *ᵥ x₀))) α₀`. -/
theorem hasDerivAt_perturbedLP_of_isNondegenerateOptimalBasis [DecidableEq m]
    {A G : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {z : ℝ → ℝ} {α₀ : ℝ} {B : m ↪ n}
    (hB : IsNondegenerateOptimalBasis A G b c α₀ B)
    (hz : ∀ᶠ α in 𝓝 α₀, ∀ x, IsPrimalOptimal (A + α • G) b c x → z α = c ⬝ᵥ x) :
    let x₀ := basisPrimalVec B (((A + α₀ • G).submatrix id B)⁻¹ *ᵥ b)
    let p₀ := (((A + α₀ • G).submatrix id B)ᵀ)⁻¹ *ᵥ (c ∘ B)
    HasDerivAt z (-(p₀ ⬝ᵥ (G *ᵥ x₀))) α₀ := by
  classical
  dsimp only
  rcases hB with ⟨hdet0, hx0_pos, hslack0⟩
  have hdet_ne0 : ((A + α₀ • G).submatrix id B).det ≠ 0 := isUnit_iff_ne_zero.mp hdet0
  let xs : ℝ → n → ℝ := fun α ↦ basisPrimalVec B (((A + α • G).submatrix id B)⁻¹ *ᵥ b)
  let ps : ℝ → m → ℝ := fun α ↦ (((A + α • G).submatrix id B)ᵀ)⁻¹ *ᵥ (c ∘ B)
  have hinv_cont : ContinuousAt (fun α ↦ ((A + α • G).submatrix id B)⁻¹) α₀ :=
    continuousAt_inv_submatrix A G B hdet_ne0
  have hinv_entry : ∀ i k,
      ContinuousAt (fun α ↦ ((A + α • G).submatrix id B)⁻¹ i k) α₀ :=
    fun i k ↦ (continuousAt_pi.mp ((continuousAt_pi.mp hinv_cont) i)) k
  have hxB_cont : ContinuousAt (fun α ↦ ((A + α • G).submatrix id B)⁻¹ *ᵥ b) α₀ := by
    rw [continuousAt_pi]; intro i
    exact tendsto_finsetSum _ fun k _ ↦ (hinv_entry i k).mul tendsto_const_nhds
  have hp_cont : ContinuousAt ps α₀ := by
    rw [continuousAt_pi]; intro i
    have hinvT : ∀ α : ℝ,
        (((A + α • G).submatrix id B)ᵀ)⁻¹ = (((A + α • G).submatrix id B)⁻¹)ᵀ :=
      fun α ↦ (Matrix.transpose_nonsing_inv ((A + α • G).submatrix id B)).symm
    have hps_eq : (fun α : ℝ ↦ ps α i) =
        fun α ↦ ∑ k : m, ((A + α • G).submatrix id B)⁻¹ k i * c (B k) := by
      ext α; dsimp only [ps]; rw [hinvT α]; simp [Matrix.mulVec, dotProduct]
    rw [hps_eq]
    exact tendsto_finsetSum _ fun k _ ↦ (hinv_entry k i).mul tendsto_const_nhds
  have hx_cont : ContinuousAt xs α₀ := by
    rw [continuousAt_pi]; intro j
    by_cases hj : ∃ i, B i = j
    · obtain ⟨i, rfl⟩ := hj
      have hfun : (fun α ↦ xs α (B i)) =
          fun α ↦ (((A + α • G).submatrix id B)⁻¹ *ᵥ b) i := by
        ext α; exact basisPrimalVec_apply_basis B _ i
      rw [hfun]
      exact continuousAt_pi.mp hxB_cont i
    · have hfun : (fun α ↦ xs α j) = fun _ ↦ (0 : ℝ) := by
        ext α; exact basisPrimalVec_apply_not_mem B _ (by simpa [Set.mem_range] using hj)
      rw [hfun]
      exact continuousAt_const
  have hopt_ev : ∀ᶠ α in 𝓝 α₀,
      IsPrimalOptimal (A + α • G) b c (xs α) ∧ IsDualOptimal (A + α • G) b c (ps α) := by
    have hdet_ev := (continuous_det_submatrix A G B).continuousAt.eventually_ne hdet_ne0
    have hpos_ev : ∀ᶠ α in 𝓝 α₀, ∀ i : m, 0 < (((A + α • G).submatrix id B)⁻¹ *ᵥ b) i :=
      eventually_all.mpr fun i ↦
        (continuousAt_pi.mp hxB_cont i).eventually (lt_mem_nhds (hx0_pos i))
    have hslack_ev : ∀ᶠ α in 𝓝 α₀, ∀ j : n, j ∉ Set.range B →
        ((A + α • G)ᵀ *ᵥ ps α) j < c j := by
      refine eventually_all.mpr fun j ↦ ?_
      by_cases hj : j ∈ Set.range B
      · exact Eventually.of_forall fun _ h ↦ absurd hj h
      · have hcont_j : ContinuousAt (fun α ↦ ((A + α • G)ᵀ *ᵥ ps α) j) α₀ := by
          refine tendsto_finsetSum _ fun i _ ↦ ?_
          have hm : ContinuousAt (fun α ↦ (A + α • G)ᵀ j i) α₀ := by
            simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
          exact hm.mul (continuousAt_pi.mp hp_cont i)
        exact Eventually.mono (hcont_j.eventually (gt_mem_nhds (hslack0 j hj))) fun α h _ ↦ h
    filter_upwards [hdet_ev, hpos_ev, hslack_ev] with α hdet hxB_pos hslack
    have hunit : IsUnit ((A + α • G).submatrix id B).det := isUnit_iff_ne_zero.mpr hdet
    have hunitT : IsUnit ((A + α • G).submatrix id B)ᵀ.det := by
      rwa [Matrix.det_transpose]
    have hfeasP : IsPrimalFeasible (A + α • G) b (xs α) := by
      refine ⟨?_, fun j ↦ ?_⟩
      · dsimp only [xs]
        rw [mulVec_basisPrimalVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
          Matrix.one_mulVec]
      · by_cases hj : ∃ i, B i = j
        · obtain ⟨i, rfl⟩ := hj; dsimp only [xs]; rw [basisPrimalVec_apply_basis]
          exact (hxB_pos i).le
        · dsimp only [xs]
          rw [basisPrimalVec_apply_not_mem B _ (by simpa [Set.mem_range] using hj)]
    have hfeasD : IsDualFeasible (A + α • G) c (ps α) := fun j ↦ by
      by_cases hj : j ∈ Set.range B
      · obtain ⟨i, rfl⟩ := hj
        rw [basisDual_mulVec_eq]
        have heq : ((A + α • G).submatrix id B)ᵀ *ᵥ ps α = c ∘ B := by
          dsimp only [ps]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunitT, Matrix.one_mulVec]
        rw [heq]; rfl
      · exact (hslack j hj).le
    have hcs : ∀ j, dualSlack (A + α • G) c (ps α) j * xs α j = 0 := fun j ↦ by
      by_cases hj : j ∈ Set.range B
      · obtain ⟨i, rfl⟩ := hj
        have heq : ((A + α • G).submatrix id B)ᵀ *ᵥ ps α = c ∘ B := by
          dsimp only [ps]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunitT, Matrix.one_mulVec]
        have h0 : dualSlack (A + α • G) c (ps α) (B i) = 0 := by
          rw [dualSlack_apply, basisDual_mulVec_eq, heq]; simp
        rw [h0, zero_mul]
      · dsimp only [xs]; rw [basisPrimalVec_apply_not_mem B _ hj, mul_zero]
    exact ⟨isPrimalOptimal_of_complementary_slackness hfeasP hfeasD hcs,
      isDualOptimal_of_complementary_slackness hfeasP hfeasD hcs⟩
  have hopt0 : IsPrimalOptimal (A + α₀ • G) b c (xs α₀) ∧
      IsDualOptimal (A + α₀ • G) b c (ps α₀) := hopt_ev.self_of_nhds
  have hz0 : z α₀ = c ⬝ᵥ xs α₀ := hz.self_of_nhds (xs α₀) hopt0.1
  rw [hasDerivAt_iff_tendsto_slope]
  have hlow_ev : ∀ᶠ α in 𝓝[≠] α₀,
      min (-(ps α₀ ⬝ᵥ (G *ᵥ xs α))) (-(ps α ⬝ᵥ (G *ᵥ xs α₀))) ≤ slope z α₀ α := by
    have hnh := nhdsWithin_le_nhds (a := α₀) (s := {α₀}ᶜ)
    filter_upwards [hnh hopt_ev, hnh hz, self_mem_nhdsWithin] with α ⟨hP, hD⟩ hzx hne
    have hzx' : z α = c ⬝ᵥ xs α := hzx (xs α) hP
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs := (freund_quot_mem_Icc_of_gt hopt0.1 hopt0.2 hP hD hlt).1
      rw [slope_def_field, hzx', hz0]; exact min_le_of_right_le hs
    · have hs := (freund_quot_mem_Icc_of_lt hopt0.1 hopt0.2 hP hD hgt).1
      rw [slope_def_field, hzx', hz0]; exact min_le_of_left_le hs
  have hhigh_ev : ∀ᶠ α in 𝓝[≠] α₀,
      slope z α₀ α ≤ max (-(ps α₀ ⬝ᵥ (G *ᵥ xs α))) (-(ps α ⬝ᵥ (G *ᵥ xs α₀))) := by
    have hnh := nhdsWithin_le_nhds (a := α₀) (s := {α₀}ᶜ)
    filter_upwards [hnh hopt_ev, hnh hz, self_mem_nhdsWithin] with α ⟨hP, hD⟩ hzx hne
    have hzx' : z α = c ⬝ᵥ xs α := hzx (xs α) hP
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs := (freund_quot_mem_Icc_of_gt hopt0.1 hopt0.2 hP hD hlt).2
      rw [slope_def_field, hzx', hz0]; exact le_max_of_le_left hs
    · have hs := (freund_quot_mem_Icc_of_lt hopt0.1 hopt0.2 hP hD hgt).2
      rw [slope_def_field, hzx', hz0]; exact le_max_of_le_right hs
  have h1_lim : Tendsto (fun α ↦ -(ps α₀ ⬝ᵥ (G *ᵥ xs α))) (𝓝[≠] α₀)
      (𝓝 (-(ps α₀ ⬝ᵥ (G *ᵥ xs α₀)))) := by
    have hcont : Continuous (fun y : n → ℝ ↦ -(ps α₀ ⬝ᵥ (G *ᵥ y))) := by fun_prop
    exact (hcont.tendsto (xs α₀)).comp (hx_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have h2_lim : Tendsto (fun α ↦ -(ps α ⬝ᵥ (G *ᵥ xs α₀))) (𝓝[≠] α₀)
      (𝓝 (-(ps α₀ ⬝ᵥ (G *ᵥ xs α₀)))) := by
    have hcont : Continuous (fun q : m → ℝ ↦ -(q ⬝ᵥ (G *ᵥ xs α₀))) := by fun_prop
    exact (hcont.tendsto (ps α₀)).comp (hp_cont.tendsto.mono_left nhdsWithin_le_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using h1_lim.min h2_lim)
    (by simpa only [max_self] using h1_lim.max h2_lim) hlow_ev hhigh_ev

end FreundLPSensitivity2

/-! ### Nontrivial `Fin 2` witness and kink sharpness counterexample -/

section Witnesses

/-- Positive `Fin 2` Freund LP perturbation witness:
`min x₀ + 2 x₁` s.t. `(1 + α) x₀ + x₁ = 1, x ≥ 0` has nondegenerate optimal basis `{0}` at
`α = 0`, `x₀* = (1, 0)`, `p₀* = (1)`, `z(α) = (1 + α)⁻¹`, and `z'(0) = -1 = -(p₀* ⬝ᵥ G *ᵥ x₀*)`. -/
theorem exists_freund_nondegenerate_witness_fin2 :
    ∃ (A G : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c : Fin 2 → ℝ) (B : Fin 1 ↪ Fin 2),
      IsNondegenerateOptimalBasis A G b c 0 B ∧
        HasDerivAt (fun α ↦ (1 + α)⁻¹)
          (-((((A + 0 • G).submatrix id B)ᵀ)⁻¹ *ᵥ (c ∘ B) ⬝ᵥ
            (G *ᵥ basisPrimalVec B (((A + 0 • G).submatrix id B)⁻¹ *ᵥ b)))) 0 := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 1
  let G : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then (1 : ℝ) else 2
  let B : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun i₁ i₂ _ ↦ Subsingleton.elim i₁ i₂⟩
  have hB0 : B 0 = 0 := rfl
  have hdet : ((A + (0 : ℝ) • G).submatrix id B) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [A, G, hB0]
  have hB : IsNondegenerateOptimalBasis A G b c 0 B := by
    rw [isNondegenerateOptimalBasis_def, hdet, Matrix.det_one, inv_one, Matrix.transpose_one,
      inv_one, Matrix.one_mulVec, Matrix.one_mulVec]
    refine ⟨isUnit_one, fun i ↦ by simp [b], fun j hj ↦ ?_⟩
    fin_cases j
    · exact absurd ⟨0, rfl⟩ hj
    · simp only [A, G, c, Matrix.mulVec, dotProduct, Fin.isValue, Function.comp_apply,
        Fin.sum_univ_one, hB0]
      norm_num
  refine ⟨A, G, b, c, B, hB, ?_⟩
  have h1mem : (1 : Fin 2) ∉ Set.range B := by
    rintro ⟨i, hi⟩; fin_cases i; simp [hB0] at hi
  have hval : (-((((A + (0 : ℝ) • G).submatrix id B)ᵀ)⁻¹ *ᵥ (c ∘ B) ⬝ᵥ
      (G *ᵥ basisPrimalVec B (((A + (0 : ℝ) • G).submatrix id B)⁻¹ *ᵥ b)))) = -1 := by
    rw [hdet, Matrix.transpose_one, inv_one, Matrix.one_mulVec, Matrix.one_mulVec]
    simp only [G, c, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Function.comp_apply, Fin.sum_univ_one,
      basisPrimalVec_apply_not_mem B _ h1mem]
    rw [← hB0, basisPrimalVec_apply_basis, hB0]
    norm_num
  have hd := HasDerivAt.inv ((hasDerivAt_id (0 : ℝ)).const_add 1) (by norm_num)
  exact hd.congr_deriv (by simpa [zero_smul] using hval.symm)

/-- Sharpness counterexample for Freund matrix-perturbation sensitivity: without uniqueness or
differentiability, `min x₀ + x₁` s.t. `(1 + α) x₀ + x₁ = 1, x ≥ 0` has `z(α) = (1 + α)⁻¹` for
`α ≥ 0` (right slope `-1`) and `z(α) = 1` for `-1 < α ≤ 0` (left slope `0`), so `z` is not
differentiable at `0`. -/
theorem exists_freund_kink_not_differentiableAt_fin2 :
    ∃ (A G : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c : Fin 2 → ℝ) (z : ℝ → ℝ),
      (∀ α ∈ Set.Ioi (-1 : ℝ),
        (∃ x, IsPrimalOptimal (A + α • G) b c x ∧ z α = c ⬝ᵥ x)) ∧
      ¬ DifferentiableAt ℝ z 0 := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let G : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let c : Fin 2 → ℝ := fun _ ↦ 1
  let z : ℝ → ℝ := fun α ↦ if 0 ≤ α then (1 + α)⁻¹ else 1
  refine ⟨A, G, b, c, z, fun α hα ↦ ?_, fun hdiff ↦ ?_⟩
  · by_cases h0 : 0 ≤ α
    · refine ⟨fun j ↦ if j = 0 then (1 + α)⁻¹ else 0, ⟨⟨funext fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩, ?_⟩
      · fin_cases i
        have hpos : (1 + α) ≠ 0 := by linarith
        simp [A, G, b, Matrix.mulVec, dotProduct, hpos]
      · fin_cases j <;> positivity
      · intro x' ⟨hx', hx'0⟩
        have hi := congrFun hx' 0
        simp only [A, G, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, b] at hi
        have hpos : 0 < 1 + α := by linarith
        have hle : x' 0 + x' 1 ≥ (1 + α)⁻¹ := by
          have h1 : (1 + α) * (x' 0 + x' 1) ≥ 1 := by
            have : (1 + α) * x' 0 + x' 1 = 1 := by simpa [add_mul] using hi
            nlinarith [hx'0 1]
          exact (inv_le_iff_one_le_mul₀' hpos).mpr h1
        simpa [c, dotProduct, Fin.sum_univ_two] using hle
      · simp [z, h0, c, dotProduct]
    · push Not at h0
      refine ⟨fun j ↦ if j = 1 then 1 else 0, ⟨⟨funext fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩, ?_⟩
      · fin_cases i; simp [A, G, Matrix.mulVec, dotProduct, b]
      · fin_cases j <;> norm_num
      · intro x' ⟨hx', hx'0⟩
        have hi := congrFun hx' 0
        simp only [A, G, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue, b] at hi
        norm_num at hi
        have hle : 1 ≤ x' 0 + x' 1 := by
          have hneg : α * x' 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le (hx'0 0)
          linarith
        simpa [c, dotProduct, Fin.sum_univ_two] using hle
      · simp [z, not_le.mpr h0, c, dotProduct]
  · have hR : HasDerivWithinAt z (-1) (Ici 0) 0 := by
      have hd := HasDerivAt.inv ((hasDerivAt_id (0 : ℝ)).const_add 1) (by norm_num)
      have hcongr : ∀ᶠ t in 𝓝[≥] (0 : ℝ), z t = (1 + t)⁻¹ := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
        simp [z, ht]
      exact (hd.hasDerivWithinAt.congr_of_eventuallyEq hcongr (by simp [z])).congr_deriv
        (by norm_num)
    have hL : HasDerivWithinAt z 0 (Iic 0) 0 := by
      have hd := hasDerivAt_const (0 : ℝ) (1 : ℝ)
      have hcongr : ∀ᶠ t in 𝓝[≤] (0 : ℝ), z t = 1 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rcases eq_or_lt_of_le ht with rfl | hlt
        · simp [z]
        · simp [z, not_le.mpr hlt]
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq hcongr (by simp [z])
    have h1 := hR.derivWithin (uniqueDiffWithinAt_Ici 0)
    have h2 := hL.derivWithin (uniqueDiffWithinAt_Iic 0)
    have h1' := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
    have h2' := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
    linarith

end Witnesses

end LinearProgramming
