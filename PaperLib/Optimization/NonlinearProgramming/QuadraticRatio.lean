module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concave Minorants and Convex Majorants for Logarithmic Ratios and Bilinear Products

Surrogate optimization functions over `ℝ` for successive convex approximation (SCA) and
difference-of-convex (DC) programming:

1. **Quadratic-transform concave minorant for logarithmic ratios**
   (`Optimization.logRatioMinorant`): the global concave minorant of
   `(x, y) ↦ log (1 + x ^ 2 / y)` on `ℝ × (0, ∞)` anchored at `(x₀, y₀)` with `y₀ > 0`,
   together with exact tangency at `(x₀, y₀)`, global minorization via
   `Real.log_le_sub_one_of_pos` and an explicit nonnegative square remainder, and global concavity
   on `ℝ × ℝ`.
2. **Difference-of-squares convex majorants for bilinear products**
   (`Optimization.quadProdMajorant`, `Optimization.negQuadProdMajorant`): convex majorants for
   `x * y` and `-(x * y)` on `ℝ × ℝ` obtained by linearizing the concave term in the polarization
   identities `4 * x * y = (x + y) ^ 2 - (x - y) ^ 2` and
   `-4 * x * y = (x - y) ^ 2 - (x + y) ^ 2`.
3. **Affine majorant and DC penalty characterization for binary variables**
   (`Optimization.subSqMajorant`): tangent affine majorant for the concave function `x ↦ x - x ^ 2`,
   nonnegativity of `x - x ^ 2` on `[0, 1]`, root characterization, and exact equivalence between
   `x ∈ {0, 1}` and `x ∈ [0, 1] ∧ x - x ^ 2 ≤ 0`.
4. **Sharpness and benchmark evaluations**: explicit evaluations and strict inequalities at
   `(x₀, y₀) = (1, 1)`, `(x, y) = (2, 1)`, and fractional points `x = 1 / 2`, together with a
   counterexample showing `y₀ ≠ 0` alone does not suffice for self-tangency when `x₀ ^ 2 + y₀ = 0`.

## Main declarations

- **Logarithmic-ratio concave minorant**: `Optimization.logRatioMinorant`,
  `Optimization.logRatioMinorant_def`, `Optimization.logRatioMinorant_self_of_ne`,
  `Optimization.logRatioMinorant_self`, `Optimization.logRatioMinorant_le_log`,
  `Optimization.concaveOn_logRatioMinorant`.
- **Bilinear product convex majorants**: `Optimization.quadProdMajorant`,
  `Optimization.quadProdMajorant_def`, `Optimization.quadProdMajorant_self`,
  `Optimization.mul_le_quadProdMajorant`, `Optimization.convexOn_quadProdMajorant`,
  `Optimization.negQuadProdMajorant`, `Optimization.negQuadProdMajorant_def`,
  `Optimization.negQuadProdMajorant_self`, `Optimization.neg_mul_le_negQuadProdMajorant`,
  `Optimization.convexOn_negQuadProdMajorant`.
- **Binary DC majorant & penalty equivalence**: `Optimization.subSqMajorant`,
  `Optimization.subSqMajorant_def`, `Optimization.subSqMajorant_self`,
  `Optimization.sub_sq_le_subSqMajorant`, `Optimization.convexOn_subSqMajorant`,
  `Optimization.sub_sq_nonneg_of_mem_Icc`, `Optimization.sub_sq_eq_zero_iff`,
  `Optimization.binary_iff_mem_Icc_and_sub_sq_le_zero`.
- **Sharpness & benchmark evaluations**: `Optimization.logRatioMinorant_eval_one_two`,
  `Optimization.logRatioMinorant_strict_lt_one_two`, `Optimization.quadProdMajorant_eval_one_two`,
  `Optimization.negQuadProdMajorant_eval_one_two`, `Optimization.subSqMajorant_eval_half_quarter`,
  `Optimization.not_logRatioMinorant_self_of_neg`.

## Formalization notes

None.

## References

* Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, Michail Matthaiou, *Network-Assisted
  Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies*, arXiv:2304.07161 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

private lemma sq_convex_combo {a b u v : ℝ} (hab : a + b = 1) :
    (a * u + b * v) ^ 2 = a * u ^ 2 + b * v ^ 2 - a * b * (u - v) ^ 2 := by
  calc
    (a * u + b * v) ^ 2
        = (a + b) * (a * u ^ 2 + b * v ^ 2) - a * b * (u - v) ^ 2 := by ring
    _ = a * u ^ 2 + b * v ^ 2 - a * b * (u - v) ^ 2 := by rw [hab, one_mul]

/-! ### 1. Quadratic-transform concave minorant for logarithmic ratios -/

section LogRatioMinorant

/-- Quadratic-transform concave minorant of `(x, y) ↦ log (1 + x ^ 2 / y)` anchored at
`(x₀, y₀)`. -/
noncomputable def logRatioMinorant (x₀ y₀ x y : ℝ) : ℝ :=
  Real.log (1 + x₀ ^ 2 / y₀) - x₀ ^ 2 / y₀ + 2 * (x₀ * x / y₀) -
    x₀ ^ 2 * (x ^ 2 + y) / (y₀ * (x₀ ^ 2 + y₀))

/-- Definitional unfolding of `Optimization.logRatioMinorant`. -/
theorem logRatioMinorant_def (x₀ y₀ x y : ℝ) :
    logRatioMinorant x₀ y₀ x y =
      Real.log (1 + x₀ ^ 2 / y₀) - x₀ ^ 2 / y₀ + 2 * (x₀ * x / y₀) -
        x₀ ^ 2 * (x ^ 2 + y) / (y₀ * (x₀ ^ 2 + y₀)) := by
  rfl

/-- Self-tangency of `Optimization.logRatioMinorant` whenever both `y₀` and `x₀ ^ 2 + y₀` are
nonzero. -/
theorem logRatioMinorant_self_of_ne {x₀ y₀ : ℝ} (hy₀ : y₀ ≠ 0) (hxy : x₀ ^ 2 + y₀ ≠ 0) :
    logRatioMinorant x₀ y₀ x₀ y₀ = Real.log (1 + x₀ ^ 2 / y₀) := by
  rw [logRatioMinorant_def]
  field_simp
  ring

/-- Self-tangency of `Optimization.logRatioMinorant` at the anchor `(x₀, y₀)` for `y₀ > 0`. -/
@[simp]
theorem logRatioMinorant_self {x₀ y₀ : ℝ} (hy₀ : 0 < y₀) :
    logRatioMinorant x₀ y₀ x₀ y₀ = Real.log (1 + x₀ ^ 2 / y₀) :=
  logRatioMinorant_self_of_ne hy₀.ne' (by positivity)

/-- Global minorization of `(x, y) ↦ log (1 + x ^ 2 / y)` by `Optimization.logRatioMinorant` on
`ℝ × (0, ∞)`. -/
theorem logRatioMinorant_le_log {x₀ y₀ x y : ℝ} (hy₀ : 0 < y₀) (hy : 0 < y) :
    logRatioMinorant x₀ y₀ x y ≤ Real.log (1 + x ^ 2 / y) := by
  have h1 : 0 < 1 + x₀ ^ 2 / y₀ := by positivity
  have h2 : 0 < 1 + x ^ 2 / y := by positivity
  have hu_pos : 0 < (y * (x₀ ^ 2 + y₀)) / (y₀ * (x ^ 2 + y)) := by positivity
  have hlog :
      Real.log ((y * (x₀ ^ 2 + y₀)) / (y₀ * (x ^ 2 + y))) ≤
        (y * (x₀ ^ 2 + y₀)) / (y₀ * (x ^ 2 + y)) - 1 :=
    Real.log_le_sub_one_of_pos hu_pos
  have hu_eq :
      (y * (x₀ ^ 2 + y₀)) / (y₀ * (x ^ 2 + y)) = (1 + x₀ ^ 2 / y₀) / (1 + x ^ 2 / y) := by
    field_simp
    ring
  rw [hu_eq, Real.log_div h1.ne' h2.ne'] at hlog
  have hrem :
      Real.log (1 + x₀ ^ 2 / y₀) + (1 - (y * (x₀ ^ 2 + y₀)) / (y₀ * (x ^ 2 + y))) -
          logRatioMinorant x₀ y₀ x y =
        (x * (x₀ ^ 2 + y₀) - x₀ * (x ^ 2 + y)) ^ 2 / (y₀ * (x ^ 2 + y) * (x₀ ^ 2 + y₀)) := by
    rw [logRatioMinorant_def]
    field_simp
    ring
  have hrem_nonneg :
      0 ≤ (x * (x₀ ^ 2 + y₀) - x₀ * (x ^ 2 + y)) ^ 2 / (y₀ * (x ^ 2 + y) * (x₀ ^ 2 + y₀)) := by
    positivity
  linarith

/-- Global concavity of `p ↦ logRatioMinorant x₀ y₀ p.1 p.2` on `ℝ × ℝ` whenever `y₀ > 0`. -/
theorem concaveOn_logRatioMinorant {x₀ y₀ : ℝ} (hy₀ : 0 < y₀) :
    ConcaveOn ℝ Set.univ (fun p : ℝ × ℝ ↦ logRatioMinorant x₀ y₀ p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  have hdiff :
      logRatioMinorant x₀ y₀ (a * p.1 + b * q.1) (a * p.2 + b * q.2) -
          (a * logRatioMinorant x₀ y₀ p.1 p.2 + b * logRatioMinorant x₀ y₀ q.1 q.2) =
        (x₀ ^ 2 / (y₀ * (x₀ ^ 2 + y₀))) * a * b * (p.1 - q.1) ^ 2 := by
    calc
      logRatioMinorant x₀ y₀ (a * p.1 + b * q.1) (a * p.2 + b * q.2) -
          (a * logRatioMinorant x₀ y₀ p.1 p.2 + b * logRatioMinorant x₀ y₀ q.1 q.2)
          = (1 - (a + b)) * (Real.log (1 + x₀ ^ 2 / y₀) - x₀ ^ 2 / y₀) +
              (x₀ ^ 2 / (y₀ * (x₀ ^ 2 + y₀))) *
                (a * p.1 ^ 2 + b * q.1 ^ 2 - (a * p.1 + b * q.1) ^ 2) := by
            rw [logRatioMinorant_def, logRatioMinorant_def, logRatioMinorant_def]
            ring
      _ = (x₀ ^ 2 / (y₀ * (x₀ ^ 2 + y₀))) * a * b * (p.1 - q.1) ^ 2 := by
            rw [sq_convex_combo (u := p.1) (v := q.1) hab, hab, sub_self, zero_mul, zero_add]
            ring
  have hnonneg : 0 ≤ (x₀ ^ 2 / (y₀ * (x₀ ^ 2 + y₀))) * a * b * (p.1 - q.1) ^ 2 := by
    positivity
  linarith

end LogRatioMinorant

/-! ### 2. Difference-of-squares convex majorants for bilinear products -/

section BilinearMajorants

/-- Difference-of-squares convex majorant of `(x, y) ↦ x * y` anchored at `(x₀, y₀)`. -/
noncomputable def quadProdMajorant (x₀ y₀ x y : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ((x + y) ^ 2 - 2 * (x₀ - y₀) * (x - y) + (x₀ - y₀) ^ 2)

/-- Definitional unfolding of `Optimization.quadProdMajorant`. -/
theorem quadProdMajorant_def (x₀ y₀ x y : ℝ) :
    quadProdMajorant x₀ y₀ x y =
      (1 / 4 : ℝ) * ((x + y) ^ 2 - 2 * (x₀ - y₀) * (x - y) + (x₀ - y₀) ^ 2) := by
  rfl

/-- Self-tangency of `Optimization.quadProdMajorant` at `(x₀, y₀)`. -/
@[simp]
theorem quadProdMajorant_self (x₀ y₀ : ℝ) :
    quadProdMajorant x₀ y₀ x₀ y₀ = x₀ * y₀ := by
  rw [quadProdMajorant_def]
  ring

/-- Global majorization of `(x, y) ↦ x * y` by `Optimization.quadProdMajorant`. -/
theorem mul_le_quadProdMajorant (x₀ y₀ x y : ℝ) :
    x * y ≤ quadProdMajorant x₀ y₀ x y := by
  have hdiff : quadProdMajorant x₀ y₀ x y - x * y = (1 / 4 : ℝ) * ((x - y) - (x₀ - y₀)) ^ 2 := by
    rw [quadProdMajorant_def]
    ring
  have hnonneg : 0 ≤ (1 / 4 : ℝ) * ((x - y) - (x₀ - y₀)) ^ 2 := by positivity
  linarith

/-- Global convexity of `p ↦ quadProdMajorant x₀ y₀ p.1 p.2` on `ℝ × ℝ`. -/
theorem convexOn_quadProdMajorant (x₀ y₀ : ℝ) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ quadProdMajorant x₀ y₀ p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  have hlin : (a * p.1 + b * q.1) + (a * p.2 + b * q.2) = a * (p.1 + p.2) + b * (q.1 + q.2) := by
    ring
  have hdiff :
      a * quadProdMajorant x₀ y₀ p.1 p.2 + b * quadProdMajorant x₀ y₀ q.1 q.2 -
          quadProdMajorant x₀ y₀ (a * p.1 + b * q.1) (a * p.2 + b * q.2) =
        (1 / 4 : ℝ) * a * b * ((p.1 + p.2) - (q.1 + q.2)) ^ 2 := by
    calc
      a * quadProdMajorant x₀ y₀ p.1 p.2 + b * quadProdMajorant x₀ y₀ q.1 q.2 -
          quadProdMajorant x₀ y₀ (a * p.1 + b * q.1) (a * p.2 + b * q.2)
          = (1 / 4 : ℝ) *
              (a * (p.1 + p.2) ^ 2 + b * (q.1 + q.2) ^ 2 -
                ((a * p.1 + b * q.1) + (a * p.2 + b * q.2)) ^ 2 +
                (a + b - 1) * (x₀ - y₀) ^ 2) := by
            rw [quadProdMajorant_def, quadProdMajorant_def, quadProdMajorant_def]
            ring
      _ = (1 / 4 : ℝ) * a * b * ((p.1 + p.2) - (q.1 + q.2)) ^ 2 := by
            rw [hlin, sq_convex_combo (u := p.1 + p.2) (v := q.1 + q.2) hab, hab, sub_self,
              zero_mul, add_zero]
            ring
  have hnonneg : 0 ≤ (1 / 4 : ℝ) * a * b * ((p.1 + p.2) - (q.1 + q.2)) ^ 2 := by positivity
  linarith

/-- Difference-of-squares convex majorant of `(x, y) ↦ -(x * y)` anchored at `(x₀, y₀)`. -/
noncomputable def negQuadProdMajorant (x₀ y₀ x y : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ((x - y) ^ 2 - 2 * (x₀ + y₀) * (x + y) + (x₀ + y₀) ^ 2)

/-- Definitional unfolding of `Optimization.negQuadProdMajorant`. -/
theorem negQuadProdMajorant_def (x₀ y₀ x y : ℝ) :
    negQuadProdMajorant x₀ y₀ x y =
      (1 / 4 : ℝ) * ((x - y) ^ 2 - 2 * (x₀ + y₀) * (x + y) + (x₀ + y₀) ^ 2) := by
  rfl

/-- Self-tangency of `Optimization.negQuadProdMajorant` at `(x₀, y₀)`. -/
@[simp]
theorem negQuadProdMajorant_self (x₀ y₀ : ℝ) :
    negQuadProdMajorant x₀ y₀ x₀ y₀ = -(x₀ * y₀) := by
  rw [negQuadProdMajorant_def]
  ring

/-- Global majorization of `(x, y) ↦ -(x * y)` by `Optimization.negQuadProdMajorant`. -/
theorem neg_mul_le_negQuadProdMajorant (x₀ y₀ x y : ℝ) :
    -(x * y) ≤ negQuadProdMajorant x₀ y₀ x y := by
  have hdiff :
      negQuadProdMajorant x₀ y₀ x y - (-(x * y)) = (1 / 4 : ℝ) * ((x + y) - (x₀ + y₀)) ^ 2 := by
    rw [negQuadProdMajorant_def]
    ring
  have hnonneg : 0 ≤ (1 / 4 : ℝ) * ((x + y) - (x₀ + y₀)) ^ 2 := by positivity
  linarith

/-- Global convexity of `p ↦ negQuadProdMajorant x₀ y₀ p.1 p.2` on `ℝ × ℝ`. -/
theorem convexOn_negQuadProdMajorant (x₀ y₀ : ℝ) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ negQuadProdMajorant x₀ y₀ p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  have hlin : (a * p.1 + b * q.1) - (a * p.2 + b * q.2) = a * (p.1 - p.2) + b * (q.1 - q.2) := by
    ring
  have hdiff :
      a * negQuadProdMajorant x₀ y₀ p.1 p.2 + b * negQuadProdMajorant x₀ y₀ q.1 q.2 -
          negQuadProdMajorant x₀ y₀ (a * p.1 + b * q.1) (a * p.2 + b * q.2) =
        (1 / 4 : ℝ) * a * b * ((p.1 - p.2) - (q.1 - q.2)) ^ 2 := by
    calc
      a * negQuadProdMajorant x₀ y₀ p.1 p.2 + b * negQuadProdMajorant x₀ y₀ q.1 q.2 -
          negQuadProdMajorant x₀ y₀ (a * p.1 + b * q.1) (a * p.2 + b * q.2)
          = (1 / 4 : ℝ) *
              (a * (p.1 - p.2) ^ 2 + b * (q.1 - q.2) ^ 2 -
                ((a * p.1 + b * q.1) - (a * p.2 + b * q.2)) ^ 2 +
                (a + b - 1) * (x₀ + y₀) ^ 2) := by
            rw [negQuadProdMajorant_def, negQuadProdMajorant_def, negQuadProdMajorant_def]
            ring
      _ = (1 / 4 : ℝ) * a * b * ((p.1 - p.2) - (q.1 - q.2)) ^ 2 := by
            rw [hlin, sq_convex_combo (u := p.1 - p.2) (v := q.1 - q.2) hab, hab, sub_self,
              zero_mul, add_zero]
            ring
  have hnonneg : 0 ≤ (1 / 4 : ℝ) * a * b * ((p.1 - p.2) - (q.1 - q.2)) ^ 2 := by positivity
  linarith

end BilinearMajorants

/-! ### 3. Affine majorant and DC penalty characterization for binary variables -/

section BinaryMajorant

/-- Tangent affine majorant of the concave quadratic function `x ↦ x - x ^ 2` anchored at `x₀`. -/
def subSqMajorant (x₀ x : ℝ) : ℝ :=
  x - 2 * x₀ * x + x₀ ^ 2

/-- Definitional unfolding of `Optimization.subSqMajorant`. -/
theorem subSqMajorant_def (x₀ x : ℝ) :
    subSqMajorant x₀ x = x - 2 * x₀ * x + x₀ ^ 2 := by
  rfl

/-- Self-tangency of `Optimization.subSqMajorant` at `x₀`. -/
@[simp]
theorem subSqMajorant_self (x₀ : ℝ) :
    subSqMajorant x₀ x₀ = x₀ - x₀ ^ 2 := by
  rw [subSqMajorant_def]
  ring

/-- Global majorization of `x ↦ x - x ^ 2` by `Optimization.subSqMajorant`. -/
theorem sub_sq_le_subSqMajorant (x₀ x : ℝ) :
    x - x ^ 2 ≤ subSqMajorant x₀ x := by
  have hdiff : subSqMajorant x₀ x - (x - x ^ 2) = (x - x₀) ^ 2 := by
    rw [subSqMajorant_def]
    ring
  have hnonneg : 0 ≤ (x - x₀) ^ 2 := sq_nonneg (x - x₀)
  linarith

/-- Global convexity of `subSqMajorant x₀` on `ℝ`. -/
theorem convexOn_subSqMajorant (x₀ : ℝ) :
    ConvexOn ℝ Set.univ (subSqMajorant x₀) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid :
      a * subSqMajorant x₀ x + b * subSqMajorant x₀ y - subSqMajorant x₀ (a * x + b * y) = 0 := by
    calc
      a * subSqMajorant x₀ x + b * subSqMajorant x₀ y - subSqMajorant x₀ (a * x + b * y)
          = (a + b - 1) * x₀ ^ 2 := by
            rw [subSqMajorant_def, subSqMajorant_def, subSqMajorant_def]
            ring
      _ = 0 := by rw [hab, sub_self, zero_mul]
  linarith

/-- Nonnegativity of `x - x ^ 2` on the unit interval `[0, 1]`. -/
theorem sub_sq_nonneg_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ x - x ^ 2 := by
  have hprod : x - x ^ 2 = x * (1 - x) := by ring
  rw [hprod]
  exact mul_nonneg hx.1 (sub_nonneg.mpr hx.2)

/-- Root characterization `x - x ^ 2 = 0 ↔ x = 0 ∨ x = 1`. -/
theorem sub_sq_eq_zero_iff {x : ℝ} :
    x - x ^ 2 = 0 ↔ x = 0 ∨ x = 1 := by
  have hprod : x - x ^ 2 = x * (1 - x) := by ring
  rw [hprod, mul_eq_zero, sub_eq_zero]
  exact or_congr_right eq_comm

/-- Exact DC penalty characterization of binary membership `x ∈ {0, 1}` as
`x ∈ [0, 1] ∧ x - x ^ 2 ≤ 0`. -/
theorem binary_iff_mem_Icc_and_sub_sq_le_zero {x : ℝ} :
    (x = 0 ∨ x = 1) ↔ (0 ≤ x ∧ x ≤ 1) ∧ x - x ^ 2 ≤ 0 := by
  constructor
  · rintro (rfl | rfl)
    · norm_num
    · norm_num
  · rintro ⟨⟨hx0, hx1⟩, hle⟩
    have hge : 0 ≤ x - x ^ 2 := sub_sq_nonneg_of_mem_Icc ⟨hx0, hx1⟩
    exact sub_sq_eq_zero_iff.mp (le_antisymm hle hge)

end BinaryMajorant

/-! ### 4. Concrete benchmark and sharpness evaluations -/

section Sharpness

/-- Concrete evaluation of `Optimization.logRatioMinorant` at `(x₀, y₀) = (1, 1)` and
`(x, y) = (2, 1)`. -/
theorem logRatioMinorant_eval_one_two :
    logRatioMinorant 1 1 2 1 = Real.log 2 + 1 / 2 := by
  rw [logRatioMinorant_def]
  have h2 : (1 + (1 : ℝ) ^ 2 / 1 : ℝ) = 2 := by norm_num
  rw [h2]
  ring

/-- Strict gap evaluation for `Optimization.logRatioMinorant` at `(x₀, y₀) = (1, 1)` and
`(x, y) = (2, 1)`. -/
theorem logRatioMinorant_strict_lt_one_two :
    logRatioMinorant 1 1 2 1 < Real.log (1 + (2 : ℝ) ^ 2 / 1) := by
  rw [logRatioMinorant_eval_one_two]
  have hlog : Real.log ((2 : ℝ) / 5) ≤ (2 : ℝ) / 5 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hdiv : Real.log ((2 : ℝ) / 5) = Real.log 2 - Real.log 5 :=
    Real.log_div (by norm_num) (by norm_num)
  have h5 : (1 + (2 : ℝ) ^ 2 / 1 : ℝ) = 5 := by norm_num
  rw [h5]
  linarith

/-- Concrete evaluation and strict majorization gap for `Optimization.quadProdMajorant` at
`(x₀, y₀) = (1, 1)` and `(x, y) = (2, 1)`. -/
theorem quadProdMajorant_eval_one_two :
    (2 : ℝ) * 1 < quadProdMajorant 1 1 2 1 ∧ quadProdMajorant 1 1 2 1 = 9 / 4 := by
  rw [quadProdMajorant_def]
  norm_num

/-- Concrete evaluation and strict majorization gap for `Optimization.negQuadProdMajorant` at
`(x₀, y₀) = (1, 1)` and `(x, y) = (2, 1)`. -/
theorem negQuadProdMajorant_eval_one_two :
    -((2 : ℝ) * 1) < negQuadProdMajorant 1 1 2 1 ∧ negQuadProdMajorant 1 1 2 1 = -7 / 4 := by
  rw [negQuadProdMajorant_def]
  norm_num

/-- Concrete evaluation and strict fractional penalty gap for `Optimization.subSqMajorant` at
`x₀ = 1 / 2` and `x = 1 / 4`. -/
theorem subSqMajorant_eval_half_quarter :
    (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 2 < subSqMajorant (1 / 2) (1 / 4) ∧
      subSqMajorant (1 / 2) (1 / 4) = 1 / 4 ∧
      (0 : ℝ) < (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2 := by
  rw [subSqMajorant_def]
  norm_num

/-- Sharpness evaluation showing `y₀ ≠ 0` alone does not suffice for self-tangency of
`Optimization.logRatioMinorant` when `x₀ ^ 2 + y₀ = 0` (at `(x₀, y₀) = (1, -1)`). -/
theorem not_logRatioMinorant_self_of_neg :
    (-1 : ℝ) ≠ 0 ∧ logRatioMinorant 1 (-1) 1 (-1) ≠ Real.log (1 + (1 : ℝ) ^ 2 / (-1)) := by
  rw [logRatioMinorant_def]
  norm_num

end Sharpness

end Optimization
