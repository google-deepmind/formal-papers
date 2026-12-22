module

public import PaperLib.Optimization.GeometricProgramming.Defs
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Monomials, Posynomials, and Standard-Form Geometric Programs

Bundled geometric programming structures and log-space convexification over an arbitrary finite
index type `ι` (`[Fintype ι]`), built atop the canonical positive-orthant, log/exp, and
monomial/posynomial hierarchy in `PaperLib.Optimization.GeometricProgramming.Defs`:

1. **Positive orthant and coordinatewise log/exp**: `Optimization.positiveOrthant`,
   `Optimization.coordExp`, and `Optimization.coordLog` (factored onto `StrictPosOrthant`,
   `expVec`, and `logVec`), together with bijectivity between `ι → ℝ` and
   `Optimization.positiveOrthant ι`.
2. **Monomials and posynomials**: `Optimization.Monomial`, `Optimization.Posynomial`, evaluation
   (`Monomial.eval`, `Posynomial.eval` factored onto `evalMonomial`), bridge lemmas to
   `IsMonomialFun`, `IsPosynomialFun`, and `IsStrictPosynomialFun`, strict positivity on
   `positiveOrthant ι`, and exact log-space affine and log-sum-exp formulas
   (`Monomial.log_eval_coordExp`, `Posynomial.log_eval_coordExp`).
3. **Convexity of transformed posynomials and geometric programs**: global convexity of
   `y ↦ Real.log (p.eval (coordExp y))` (`Posynomial.convexOn_univ_log_eval_coordExp`), convexity
   of sublevel sets (`Posynomial.convex_sublevel_log_eval_coordExp`), affine hyperplane/half-space
   convexity for monomials, `Optimization.GeometricProgram`, primal/log-space feasibility and
   optimality equivalence (`GeometricProgram.isFeasible_coordExp_iff`,
   `GeometricProgram.isPrimalOpt_coordExp_iff`), and convexity of the transformed GP feasible set
   (`GeometricProgram.convex_logFeasibleSet`).
4. **Concrete `Fin 2` witness**: primal non-convexity of a posynomial sublevel set whose
   log-transformed sublevel set is convex.

## Main declarations

- `Optimization.positiveOrthant`, `Optimization.positiveOrthant_def`,
  `Optimization.mem_positiveOrthant_iff`, `Optimization.coordExp`, `Optimization.coordExp_def`,
  `Optimization.coordExp_apply`, `Optimization.coordExp_mem_positiveOrthant`,
  `Optimization.coordLog`, `Optimization.coordLog_def`, `Optimization.coordLog_apply`,
  `Optimization.coordLog_coordExp`, `Optimization.coordExp_coordLog`,
  `Optimization.coordExp_injective`.
- `Optimization.Monomial`, `Optimization.Monomial.eval`, `Optimization.Monomial.eval_def`,
  `Optimization.Monomial.isMonomialFun`, `Optimization.Monomial.eval_pos`,
  `Optimization.Monomial.eval_coordExp`, `Optimization.Monomial.log_eval_coordExp`,
  `Optimization.Monomial.eval_coordExp_eq_one_iff`,
  `Optimization.Monomial.eval_coordExp_le_one_iff`,
  `Optimization.Monomial.convex_logEqZeroSet`, `Optimization.Monomial.convex_logLeZeroSet`.
- `Optimization.Posynomial`, `Optimization.Posynomial.eval`, `Optimization.Posynomial.eval_def`,
  `Optimization.Posynomial.isPosynomialFun`, `Optimization.Posynomial.isStrictPosynomialFun`,
  `Optimization.Posynomial.eval_pos`, `Optimization.Posynomial.eval_coordExp`,
  `Optimization.Posynomial.log_eval_coordExp`, `Optimization.Posynomial.log_eval_coordExp_le_iff`,
  `Optimization.Posynomial.convexOn_univ_log_eval_coordExp`,
  `Optimization.Posynomial.convex_sublevel_log_eval_coordExp`.
- `Optimization.GeometricProgram`, `Optimization.GeometricProgram.IsFeasible`,
  `Optimization.GeometricProgram.IsLogFeasible`, `Optimization.GeometricProgram.logFeasibleSet`,
  `Optimization.GeometricProgram.isFeasible_coordExp_iff`,
  `Optimization.GeometricProgram.convex_logFeasibleSet`,
  `Optimization.GeometricProgram.IsPrimalOpt`, `Optimization.GeometricProgram.IsLogOpt`,
  `Optimization.GeometricProgram.isPrimalOpt_coordExp_iff`.
- `Optimization.exists_nonconvex_primal_posynomial_sublevel_fin2`.

## References

* Cody Karcher, Robert Haimes, *A Method of Sequential Log-Convex Programming for Engineering
  Design*, arXiv:2201.08436 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set BigOperators

namespace Optimization

/-! ### 1. Positive Orthant and Coordinatewise Exponential / Logarithm -/

section CoordExpLog

variable {ι : Type*}

/-- The open positive orthant $\{x : \iota \to \mathbb{R} \mid \forall i,\, 0 < x_i\}$. -/
@[expose] def positiveOrthant (ι : Type*) : Set (ι → ℝ) :=
  StrictPosOrthant ι

/-- Definitional unfolding of `Optimization.positiveOrthant`. -/
lemma positiveOrthant_def : positiveOrthant ι = {x : ι → ℝ | ∀ i, 0 < x i} := rfl

@[simp, grind =]
lemma mem_positiveOrthant_iff {x : ι → ℝ} :
    x ∈ positiveOrthant ι ↔ ∀ i, 0 < x i := Iff.rfl

/-- Componentwise exponential map `y ↦ (fun i ↦ Real.exp (y i))`. -/
@[expose] noncomputable def coordExp (y : ι → ℝ) : ι → ℝ :=
  expVec y

/-- Definitional unfolding of `Optimization.coordExp`. -/
lemma coordExp_def (y : ι → ℝ) : coordExp y = fun i ↦ Real.exp (y i) := rfl

@[simp, grind =]
lemma coordExp_apply (y : ι → ℝ) (i : ι) : coordExp y i = Real.exp (y i) := rfl

/-- Componentwise logarithm map `x ↦ (fun i ↦ Real.log (x i))`. -/
@[expose] noncomputable def coordLog (x : ι → ℝ) : ι → ℝ :=
  logVec x

/-- Definitional unfolding of `Optimization.coordLog`. -/
lemma coordLog_def (x : ι → ℝ) : coordLog x = fun i ↦ Real.log (x i) := rfl

@[simp, grind =]
lemma coordLog_apply (x : ι → ℝ) (i : ι) : coordLog x i = Real.log (x i) := rfl

/-- Every image point `coordExp y` lies in `positiveOrthant ι`. -/
theorem coordExp_mem_positiveOrthant (y : ι → ℝ) : coordExp y ∈ positiveOrthant ι :=
  expVec_mem_strictPosOrthant y

/-- Left inverse identity `coordLog (coordExp y) = y`. -/
@[simp, grind =]
theorem coordLog_coordExp (y : ι → ℝ) : coordLog (coordExp y) = y :=
  logVec_expVec y

/-- Right inverse identity `coordExp (coordLog x) = x` on `positiveOrthant ι`. -/
theorem coordExp_coordLog {x : ι → ℝ} (hx : x ∈ positiveOrthant ι) :
    coordExp (coordLog x) = x :=
  expVec_logVec hx

/-- `coordExp` is injective on `ι → ℝ`. -/
theorem coordExp_injective : Function.Injective (coordExp (ι := ι)) :=
  expVec_injective

/-- `coordExp` maps `0` to the all-ones vector `1`. -/
@[simp, grind =]
theorem coordExp_zero : coordExp (0 : ι → ℝ) = 1 :=
  expVec_zero

/-- `coordLog` maps `1` to `0`. -/
@[simp, grind =]
theorem coordLog_one : coordLog (1 : ι → ℝ) = 0 :=
  logVec_one

/-- Componentwise product identity `coordExp (y + d) i = coordExp y i * coordExp d i`. -/
theorem coordExp_add_apply (y d : ι → ℝ) (i : ι) :
    coordExp (y + d) i = coordExp y i * coordExp d i :=
  expVec_add_apply y d i

end CoordExpLog

/-! ### 2. Monomials and Posynomials -/

/-- A geometric-programming **monomial** $m(x) = c \prod_{i \in \iota} x_i^{a_i}$ with leading
coefficient `coeff > 0` and real exponent vector `exp : ι → ℝ`. -/
@[ext]
structure Monomial (ι : Type*) where
  /-- Strictly positive leading coefficient $c > 0$. -/
  coeff : ℝ
  /-- Proof that `coeff` is strictly positive. -/
  coeff_pos : 0 < coeff
  /-- Real exponent vector $a : \iota \to \mathbb{R}$. -/
  exp : ι → ℝ

namespace Monomial

variable {ι : Type*} [Fintype ι]

/-- Evaluation of a monomial $m(x) = c \prod_{i \in \iota} x_i^{a_i}$. -/
@[expose] noncomputable def eval (m : Monomial ι) (x : ι → ℝ) : ℝ :=
  evalMonomial m.coeff m.exp x

/-- Definitional unfolding of `Monomial.eval`. -/
lemma eval_def (m : Monomial ι) (x : ι → ℝ) :
    m.eval x = m.coeff * ∏ i : ι, (x i) ^ (m.exp i) := rfl

/-- Every bundled `Monomial` defines a generalized monomial function `IsMonomialFun m.eval`. -/
theorem isMonomialFun (m : Monomial ι) : IsMonomialFun m.eval :=
  isMonomialFun_evalMonomial m.coeff_pos m.exp

/-- On `positiveOrthant ι`, every monomial takes strictly positive values. -/
theorem eval_pos (m : Monomial ι) {x : ι → ℝ} (hx : x ∈ positiveOrthant ι) :
    0 < m.eval x :=
  evalMonomial_pos m.coeff_pos m.exp hx

/-- Exponential form of a monomial in log-space:
`m.eval (coordExp y) = Real.exp (m.exp ⬝ᵥ y + Real.log m.coeff)`. -/
theorem eval_coordExp (m : Monomial ι) (y : ι → ℝ) :
    m.eval (coordExp y) = Real.exp (m.exp ⬝ᵥ y + Real.log m.coeff) := by
  simpa [eval, coordExp, dotProduct, add_comm] using
    evalMonomial_expVec_eq_exp m.coeff_pos m.exp y

/-- Affine identity for the log-transformed monomial:
`Real.log (m.eval (coordExp y)) = m.exp ⬝ᵥ y + Real.log m.coeff`. -/
@[simp, grind =]
theorem log_eval_coordExp (m : Monomial ι) (y : ι → ℝ) :
    Real.log (m.eval (coordExp y)) = m.exp ⬝ᵥ y + Real.log m.coeff := by
  rw [eval_coordExp, Real.log_exp]

/-- Equivalence `m.eval (coordExp y) = 1 ↔ m.exp ⬝ᵥ y + Real.log m.coeff = 0`. -/
theorem eval_coordExp_eq_one_iff (m : Monomial ι) (y : ι → ℝ) :
    m.eval (coordExp y) = 1 ↔ m.exp ⬝ᵥ y + Real.log m.coeff = 0 := by
  rw [eval_coordExp, Real.exp_eq_one_iff]

/-- Equivalence `m.eval (coordExp y) ≤ 1 ↔ m.exp ⬝ᵥ y + Real.log m.coeff ≤ 0`. -/
theorem eval_coordExp_le_one_iff (m : Monomial ι) (y : ι → ℝ) :
    m.eval (coordExp y) ≤ 1 ↔ m.exp ⬝ᵥ y + Real.log m.coeff ≤ 0 := by
  rw [eval_coordExp, Real.exp_le_one_iff]

/-- The log-space equality constraint set `{y | Real.log (m.eval (coordExp y)) = 0}` is convex. -/
theorem convex_logEqZeroSet (m : Monomial ι) :
    Convex ℝ {y : ι → ℝ | Real.log (m.eval (coordExp y)) = 0} := by
  intro y₁ hy₁ y₂ hy₂ a b _ _ hab
  simp only [Set.mem_ofPred_eq, log_eval_coordExp] at hy₁ hy₂ ⊢
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 : m.exp ⬝ᵥ y₁ = -Real.log m.coeff := by linarith
  have h2 : m.exp ⬝ᵥ y₂ = -Real.log m.coeff := by linarith
  rw [h1, h2]
  calc
    a * -Real.log m.coeff + b * -Real.log m.coeff + Real.log m.coeff
      = (1 - (a + b)) * Real.log m.coeff := by ring
    _ = 0 := by rw [hab]; ring

/-- The log-space inequality constraint set `{y | Real.log (m.eval (coordExp y)) ≤ 0}` is
convex. -/
theorem convex_logLeZeroSet (m : Monomial ι) :
    Convex ℝ {y : ι → ℝ | Real.log (m.eval (coordExp y)) ≤ 0} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, log_eval_coordExp] at hy₁ hy₂ ⊢
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 : a * (m.exp ⬝ᵥ y₁ + Real.log m.coeff) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha hy₁
  have h2 : b * (m.exp ⬝ᵥ y₂ + Real.log m.coeff) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb hy₂
  have hcomb : a * (m.exp ⬝ᵥ y₁) + b * (m.exp ⬝ᵥ y₂) + Real.log m.coeff =
      a * (m.exp ⬝ᵥ y₁ + Real.log m.coeff) + b * (m.exp ⬝ᵥ y₂ + Real.log m.coeff) := by
    calc
      a * (m.exp ⬝ᵥ y₁) + b * (m.exp ⬝ᵥ y₂) + Real.log m.coeff
        = a * (m.exp ⬝ᵥ y₁) + b * (m.exp ⬝ᵥ y₂) + (a + b) * Real.log m.coeff := by
          rw [hab, one_mul]
      _ = _ := by ring
  linarith

end Monomial

/-- A geometric-programming **posynomial** $p(x) = \sum_{k \in \kappa} m_k(x)$ over a finite
monomial index type `κ`. -/
@[ext]
structure Posynomial (ι κ : Type*) where
  /-- Family of component monomials. -/
  terms : κ → Monomial ι

namespace Posynomial

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Evaluation of a posynomial $p(x) = \sum_{k \in \kappa} m_k(x)$. -/
@[expose] noncomputable def eval (p : Posynomial ι κ) (x : ι → ℝ) : ℝ :=
  ∑ k : κ, (p.terms k).eval x

/-- Definitional unfolding of `Posynomial.eval`. -/
lemma eval_def (p : Posynomial ι κ) (x : ι → ℝ) :
    p.eval x = ∑ k : κ, (p.terms k).eval x := rfl

/-- Every bundled `Posynomial` defines a posynomial function `IsPosynomialFun p.eval`. -/
theorem isPosynomialFun (p : Posynomial ι κ) : IsPosynomialFun p.eval := by
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun t ↦ (p.terms (e.symm t)).coeff,
    fun t ↦ (p.terms (e.symm t)).exp, fun t ↦ (p.terms (e.symm t)).coeff_pos.le,
    fun x _ ↦ ?_⟩
  exact (Equiv.sum_comp e.symm (fun k ↦ (p.terms k).eval x)).symm

/-- Every bundled `Posynomial` with nonempty term index `κ` satisfies
`IsStrictPosynomialFun p.eval`. -/
theorem isStrictPosynomialFun [Nonempty κ] (p : Posynomial ι κ) :
    IsStrictPosynomialFun p.eval := by
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun t ↦ (p.terms (e.symm t)).coeff,
    fun t ↦ (p.terms (e.symm t)).exp, Fintype.card_pos,
    fun t ↦ (p.terms (e.symm t)).coeff_pos, fun x _ ↦ ?_⟩
  exact (Equiv.sum_comp e.symm (fun k ↦ (p.terms k).eval x)).symm

/-- On `positiveOrthant ι`, every posynomial with nonempty term index `κ` is strictly
positive. -/
theorem eval_pos [Nonempty κ] (p : Posynomial ι κ) {x : ι → ℝ}
    (hx : x ∈ positiveOrthant ι) :
    0 < p.eval x :=
  p.isStrictPosynomialFun.pos hx

/-- Exponential sum representation of a posynomial in log-space. -/
theorem eval_coordExp (p : Posynomial ι κ) (y : ι → ℝ) :
    p.eval (coordExp y) =
      ∑ k : κ, Real.exp ((p.terms k).exp ⬝ᵥ y + Real.log (p.terms k).coeff) := by
  rw [eval_def]
  exact Finset.sum_congr rfl fun k _ ↦ (p.terms k).eval_coordExp y

/-- Log-sum-exp representation of a log-transformed posynomial:
`Real.log (p.eval (coordExp y))` equals `Finset.univ.logSumExp` of the affine exponents. -/
theorem log_eval_coordExp (p : Posynomial ι κ) (y : ι → ℝ) :
    Real.log (p.eval (coordExp y)) =
      (Finset.univ : Finset κ).logSumExp
        (fun k ↦ (p.terms k).exp ⬝ᵥ y + Real.log (p.terms k).coeff) := by
  rw [eval_coordExp, Finset.logSumExp_def]

/-- Equivalence `p.eval (coordExp y) ≤ Real.exp t ↔ Real.log (p.eval (coordExp y)) ≤ t` for
nonempty `κ`. -/
theorem log_eval_coordExp_le_iff [Nonempty κ] (p : Posynomial ι κ) (y : ι → ℝ) (t : ℝ) :
    Real.log (p.eval (coordExp y)) ≤ t ↔ p.eval (coordExp y) ≤ Real.exp t :=
  Real.log_le_iff_le_exp (p.eval_pos (coordExp_mem_positiveOrthant y))

/-- Equivalence `p.eval (coordExp y) ≤ 1 ↔ Real.log (p.eval (coordExp y)) ≤ 0` for nonempty
`κ`. -/
theorem eval_coordExp_le_one_iff [Nonempty κ] (p : Posynomial ι κ) (y : ι → ℝ) :
    p.eval (coordExp y) ≤ 1 ↔ Real.log (p.eval (coordExp y)) ≤ 0 := by
  simpa only [Real.exp_zero] using (p.log_eval_coordExp_le_iff y 0).symm

/-- **Global convexity of log-transformed posynomials**: for any nonempty finite index type `κ`,
`y ↦ Real.log (p.eval (coordExp y))` is convex on `Set.univ`. -/
theorem convexOn_univ_log_eval_coordExp [Nonempty κ] (p : Posynomial ι κ) :
    ConvexOn ℝ Set.univ (fun y : ι → ℝ ↦ Real.log (p.eval (coordExp y))) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [log_eval_coordExp]
  have haff :
      (fun k : κ ↦
        (p.terms k).exp ⬝ᵥ (a • y₁ + b • y₂) + Real.log (p.terms k).coeff) =
      a • (fun k : κ ↦ (p.terms k).exp ⬝ᵥ y₁ + Real.log (p.terms k).coeff) +
        b • (fun k : κ ↦ (p.terms k).exp ⬝ᵥ y₂ + Real.log (p.terms k).coeff) := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct_add, dotProduct_smul]
    calc
      a * ((p.terms k).exp ⬝ᵥ y₁) + b * ((p.terms k).exp ⬝ᵥ y₂) +
          Real.log (p.terms k).coeff
        = a * ((p.terms k).exp ⬝ᵥ y₁) + b * ((p.terms k).exp ⬝ᵥ y₂) +
            (a + b) * Real.log (p.terms k).coeff := by rw [hab, one_mul]
      _ = a * ((p.terms k).exp ⬝ᵥ y₁ + Real.log (p.terms k).coeff) +
            b * ((p.terms k).exp ⬝ᵥ y₂ + Real.log (p.terms k).coeff) := by ring
  rw [haff]
  exact (Finset.convexOn_univ_logSumExp (Finset.univ_nonempty (α := κ))).2
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Every sublevel set `{y | Real.log (p.eval (coordExp y)) ≤ t}` of a log-transformed posynomial
is convex. -/
theorem convex_sublevel_log_eval_coordExp [Nonempty κ] (p : Posynomial ι κ) (t : ℝ) :
    Convex ℝ {y : ι → ℝ | Real.log (p.eval (coordExp y)) ≤ t} := by
  simpa using (p.convexOn_univ_log_eval_coordExp).convex_le t

end Posynomial

/-! ### 3. Standard-Form Geometric Programs -/

/-- A **standard-form Geometric Program** on `positiveOrthant ι`:
minimize `obj.eval x` subject to monomial equalities `eqCon i |>.eval x = 1` (`i : ιEq`) and
posynomial inequalities `(ineqCon j).eval x ≤ 1` (`j : ιIneq`). -/
@[ext]
structure GeometricProgram (ι κ₀ ιEq ιIneq : Type*) (κIneq : ιIneq → Type*) where
  /-- Posynomial objective function $p_0(x)$. -/
  obj : Posynomial ι κ₀
  /-- Monomial equality constraints $m_i(x) = 1$. -/
  eqCon : ιEq → Monomial ι
  /-- Posynomial inequality constraints $p_j(x) \le 1$. -/
  ineqCon : (j : ιIneq) → Posynomial ι (κIneq j)

namespace GeometricProgram

section Feasibility

variable {ι κ₀ ιEq ιIneq : Type*} {κIneq : ιIneq → Type*}
variable [Fintype ι] [∀ j, Fintype (κIneq j)]

/-- Primal feasibility of `x : ι → ℝ` for a geometric program `G`:
`x ∈ positiveOrthant ι`, every monomial equality equals `1`, and every posynomial inequality
is at most `1`. -/
@[expose] def IsFeasible
    (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) (x : ι → ℝ) : Prop :=
  x ∈ positiveOrthant ι ∧
    (∀ i, (G.eqCon i).eval x = 1) ∧
    (∀ j, (G.ineqCon j).eval x ≤ 1)

/-- Definitional unfolding of `GeometricProgram.IsFeasible`. -/
lemma isFeasible_def (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) (x : ι → ℝ) :
    G.IsFeasible x =
      (x ∈ positiveOrthant ι ∧
        (∀ i, (G.eqCon i).eval x = 1) ∧
        (∀ j, (G.ineqCon j).eval x ≤ 1)) := rfl

@[simp, grind =]
lemma isFeasible_iff (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) (x : ι → ℝ) :
    G.IsFeasible x ↔
      x ∈ positiveOrthant ι ∧
        (∀ i, (G.eqCon i).eval x = 1) ∧
        (∀ j, (G.ineqCon j).eval x ≤ 1) := Iff.rfl

/-- Log-space feasibility of `y : ι → ℝ` for the convexified geometric program:
`Real.log ((G.eqCon i).eval (coordExp y)) = 0` and
`Real.log ((G.ineqCon j).eval (coordExp y)) ≤ 0`. -/
@[expose] def IsLogFeasible
    (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) (y : ι → ℝ) : Prop :=
  (∀ i, Real.log ((G.eqCon i).eval (coordExp y)) = 0) ∧
    (∀ j, Real.log ((G.ineqCon j).eval (coordExp y)) ≤ 0)

/-- Definitional unfolding of `GeometricProgram.IsLogFeasible`. -/
lemma isLogFeasible_def (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) (y : ι → ℝ) :
    G.IsLogFeasible y =
      ((∀ i, Real.log ((G.eqCon i).eval (coordExp y)) = 0) ∧
        (∀ j, Real.log ((G.ineqCon j).eval (coordExp y)) ≤ 0)) := rfl

@[simp, grind =]
lemma isLogFeasible_iff (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) (y : ι → ℝ) :
    G.IsLogFeasible y ↔
      (∀ i, Real.log ((G.eqCon i).eval (coordExp y)) = 0) ∧
        (∀ j, Real.log ((G.ineqCon j).eval (coordExp y)) ≤ 0) := Iff.rfl

/-- The log-space feasible set `{y | G.IsLogFeasible y}`. -/
@[expose] def logFeasibleSet
    (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) : Set (ι → ℝ) :=
  {y | G.IsLogFeasible y}

/-- Definitional unfolding of `GeometricProgram.logFeasibleSet`. -/
lemma logFeasibleSet_def (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) :
    G.logFeasibleSet = {y | G.IsLogFeasible y} := rfl

@[simp, grind =]
lemma mem_logFeasibleSet_iff (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) {y : ι → ℝ} :
    y ∈ G.logFeasibleSet ↔ G.IsLogFeasible y := Iff.rfl

/-- Primal feasibility at `coordExp y` is equivalent to log-space feasibility at `y` whenever
every posynomial inequality has nonempty term index. -/
theorem isFeasible_coordExp_iff [∀ j, Nonempty (κIneq j)]
    (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) (y : ι → ℝ) :
    G.IsFeasible (coordExp y) ↔ G.IsLogFeasible y := by
  simp only [isFeasible_iff, isLogFeasible_iff, coordExp_mem_positiveOrthant, true_and]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨fun i ↦ by rw [heq i, Real.log_one], fun j ↦ ?_⟩
    exact (G.ineqCon j).eval_coordExp_le_one_iff y |>.mp (hineq j)
  · rintro ⟨heq, hineq⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have h := heq i
      rw [Monomial.log_eval_coordExp] at h
      exact (G.eqCon i).eval_coordExp_eq_one_iff y |>.mpr h
    · exact (G.ineqCon j).eval_coordExp_le_one_iff y |>.mpr (hineq j)

/-- **Convexity of the log-transformed GP feasible set**: when every posynomial inequality has a
nonempty term index type, `G.logFeasibleSet` is convex. -/
theorem convex_logFeasibleSet [∀ j, Nonempty (κIneq j)]
    (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) :
    Convex ℝ G.logFeasibleSet := by
  have heq_set :
      G.logFeasibleSet =
        (⋂ i : ιEq, {y : ι → ℝ | Real.log ((G.eqCon i).eval (coordExp y)) = 0}) ∩
        (⋂ j : ιIneq, {y : ι → ℝ | Real.log ((G.ineqCon j).eval (coordExp y)) ≤ 0}) := by
    ext y
    simp [mem_logFeasibleSet_iff, isLogFeasible_iff]
  rw [heq_set]
  exact (convex_iInter fun i ↦ (G.eqCon i).convex_logEqZeroSet).inter
    (convex_iInter fun j ↦ (G.ineqCon j).convex_sublevel_log_eval_coordExp 0)

end Feasibility

section Optimality

variable {ι κ₀ ιEq ιIneq : Type*} {κIneq : ιIneq → Type*}
variable [Fintype ι] [Fintype κ₀] [∀ j, Fintype (κIneq j)]

/-- Primal global optimality of `x` for a geometric program `G`. -/
@[expose] def IsPrimalOpt
    (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) (x : ι → ℝ) : Prop :=
  G.IsFeasible x ∧ ∀ x', G.IsFeasible x' → G.obj.eval x ≤ G.obj.eval x'

/-- Definitional unfolding of `GeometricProgram.IsPrimalOpt`. -/
lemma isPrimalOpt_def (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) (x : ι → ℝ) :
    G.IsPrimalOpt x =
      (G.IsFeasible x ∧ ∀ x', G.IsFeasible x' → G.obj.eval x ≤ G.obj.eval x') := rfl

@[simp, grind =]
lemma isPrimalOpt_iff (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) (x : ι → ℝ) :
    G.IsPrimalOpt x ↔
      G.IsFeasible x ∧ ∀ x', G.IsFeasible x' → G.obj.eval x ≤ G.obj.eval x' := Iff.rfl

/-- Log-space global optimality of `y` for the convexified geometric program. -/
@[expose] def IsLogOpt (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) (y : ι → ℝ) : Prop :=
  G.IsLogFeasible y ∧
    ∀ y', G.IsLogFeasible y' →
      Real.log (G.obj.eval (coordExp y)) ≤ Real.log (G.obj.eval (coordExp y'))

/-- Definitional unfolding of `GeometricProgram.IsLogOpt`. -/
lemma isLogOpt_def (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) (y : ι → ℝ) :
    G.IsLogOpt y =
      (G.IsLogFeasible y ∧
        ∀ y', G.IsLogFeasible y' →
          Real.log (G.obj.eval (coordExp y)) ≤ Real.log (G.obj.eval (coordExp y'))) := rfl

@[simp, grind =]
lemma isLogOpt_iff (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) (y : ι → ℝ) :
    G.IsLogOpt y ↔
      G.IsLogFeasible y ∧
        ∀ y', G.IsLogFeasible y' →
          Real.log (G.obj.eval (coordExp y)) ≤ Real.log (G.obj.eval (coordExp y')) := Iff.rfl

/-- **Primal/log-space optimality equivalence**: `coordExp y` is primal optimal for `G` if and
only if `y` is optimal for the convex log-transformed program. -/
theorem isPrimalOpt_coordExp_iff [Nonempty κ₀] [∀ j, Nonempty (κIneq j)]
    (G : GeometricProgram ι κ₀ ιEq ιIneq κIneq) (y : ι → ℝ) :
    G.IsPrimalOpt (coordExp y) ↔ G.IsLogOpt y := by
  simp only [isPrimalOpt_iff, isLogOpt_iff, G.isFeasible_coordExp_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y' hy' ↦ ?_, fun h x' hx' ↦ ?_⟩
  · exact Real.log_le_log (G.obj.eval_pos (coordExp_mem_positiveOrthant y))
      (h (coordExp y') ((G.isFeasible_coordExp_iff y').mpr hy'))
  · have hx'pos : x' ∈ positiveOrthant ι := hx'.1
    have hlog_feas : G.IsLogFeasible (coordLog x') := by
      rw [← G.isFeasible_coordExp_iff, coordExp_coordLog hx'pos]
      exact hx'
    have hlog_le := h (coordLog x') hlog_feas
    rw [coordExp_coordLog hx'pos] at hlog_le
    exact (Real.log_le_log_iff (G.obj.eval_pos (coordExp_mem_positiveOrthant y))
      (G.obj.eval_pos hx'pos)).mp hlog_le

end Optimality

end GeometricProgram

/-! ### 4. Concrete `Fin 2` Witnesses -/

section ConcreteWitnesses

/-- Concrete `Fin 2` witness showing that a posynomial sublevel set `{x > 0 | p(x) ≤ 1}` can be
non-convex in primal coordinates while its log-transformed sublevel set is convex: for
$p(x_0, x_1) = x_0 x_1$, the points $(1/4, 4)$ and $(4, 1/4)$ satisfy $p(x) = 1$, while their
midpoint $(17/8, 17/8)$ has $p(17/8, 17/8) = 289/64 > 1$. -/
theorem exists_nonconvex_primal_posynomial_sublevel_fin2 :
    ∃ p : Posynomial (Fin 2) (Fin 1),
      ¬ Convex ℝ {x : Fin 2 → ℝ | x ∈ positiveOrthant (Fin 2) ∧ p.eval x ≤ 1} ∧
      Convex ℝ {y : Fin 2 → ℝ | Real.log (p.eval (coordExp y)) ≤ 0} := by
  let m : Monomial (Fin 2) := ⟨1, zero_lt_one, ![1, 1]⟩
  let p : Posynomial (Fin 2) (Fin 1) := ⟨fun _ ↦ m⟩
  refine ⟨p, ?_, p.convex_sublevel_log_eval_coordExp 0⟩
  intro hconv
  let x₁ : Fin 2 → ℝ := ![1 / 4, 4]
  let x₂ : Fin 2 → ℝ := ![4, 1 / 4]
  have hx₁_pos : x₁ ∈ positiveOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [x₁]
  have hx₂_pos : x₂ ∈ positiveOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [x₂]
  have hx₁_eval : p.eval x₁ = 1 := by
    simp [p, m, Posynomial.eval_def, Monomial.eval_def, Fin.prod_univ_two, x₁]
  have hx₂_eval : p.eval x₂ = 1 := by
    simp [p, m, Posynomial.eval_def, Monomial.eval_def, Fin.prod_univ_two, x₂]
  have hmid := hconv ⟨hx₁_pos, hx₁_eval.le⟩ ⟨hx₂_pos, hx₂_eval.le⟩
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hmid_val : p.eval ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) = 289 / 64 := by
    simp only [p, m, Posynomial.eval_def, Monomial.eval_def, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.rpow_one, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      x₁, x₂]
    norm_num
  linarith [hmid.2]

/-- Concrete `Fin 2` geometric-program witness verifying convexity of the log-space objective and
feasible set together with explicit feasibility and optimality equivalence. -/
private theorem exists_convex_log_gp_witness_fin2 :
    ∃ G : GeometricProgram (Fin 2) (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2),
      ConvexOn ℝ Set.univ (fun y ↦ Real.log (G.obj.eval (coordExp y))) ∧
      Convex ℝ G.logFeasibleSet ∧
      G.IsFeasible ![1, 1] ∧
      G.IsLogFeasible ![0, 0] := by
  let obj : Posynomial (Fin 2) (Fin 2) :=
    ⟨![⟨1, zero_lt_one, ![1, 0]⟩, ⟨1, zero_lt_one, ![0, 1]⟩]⟩
  let eqC : Fin 1 → Monomial (Fin 2) := fun _ ↦ ⟨1, zero_lt_one, ![1, -1]⟩
  let ineqC : (j : Fin 1) → Posynomial (Fin 2) (Fin 2) :=
    fun _ ↦ ⟨![⟨1 / 2, by norm_num, ![-1, 0]⟩, ⟨1 / 2, by norm_num, ![0, -1]⟩]⟩
  let G : GeometricProgram (Fin 2) (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) :=
    ⟨obj, eqC, ineqC⟩
  have hfeas0 : G.IsLogFeasible ![0, 0] := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      simp [G, eqC, Monomial.log_eval_coordExp, dotProduct, Fin.sum_univ_two]
    · fin_cases j
      rw [← (G.ineqCon 0).eval_coordExp_le_one_iff]
      simp only [G, ineqC, Posynomial.eval_coordExp, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, dotProduct]
      norm_num [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
  have hfeas1 : G.IsFeasible ![1, 1] := by
    have hce : coordExp (![0, 0] : Fin 2 → ℝ) = ![1, 1] := by
      ext i
      fin_cases i <;> simp [coordExp_apply]
    rw [← hce, G.isFeasible_coordExp_iff]
    exact hfeas0
  exact ⟨G, obj.convexOn_univ_log_eval_coordExp, G.convex_logFeasibleSet, hfeas1, hfeas0⟩

end ConcreteWitnesses

end Optimization
