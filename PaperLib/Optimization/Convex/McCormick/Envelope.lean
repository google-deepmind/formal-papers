module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.CharP.Invertible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Bilinear and Univariate Quadratic McCormick Envelopes

Reusable continuous McCormick polyhedral relaxations for bilinear products $w = x y$ on boxes
$[\alpha_1, \beta_1] \times [\alpha_2, \beta_2] \subseteq \mathbb{R}^2$ and univariate squares
$w = z^2$ on intervals $[\alpha, \beta] \subseteq \mathbb{R}$.

## Main definitions

- `PaperLib.Optimization.mccormickLower₁` (`PaperLib.Optimization.mccormickLower₁_def`,
  `PaperLib.Optimization.mccormickLower₁_apply`), `PaperLib.Optimization.mccormickLower₂`
  (`PaperLib.Optimization.mccormickLower₂_def`, `PaperLib.Optimization.mccormickLower₂_apply`),
  `PaperLib.Optimization.mccormickUpper₁` (`PaperLib.Optimization.mccormickUpper₁_def`,
  `PaperLib.Optimization.mccormickUpper₁_apply`), and `PaperLib.Optimization.mccormickUpper₂`
  (`PaperLib.Optimization.mccormickUpper₂_def`, `PaperLib.Optimization.mccormickUpper₂_apply`):
  the four affine McCormick underestimators and overestimators of $x y$.
- `PaperLib.Optimization.InBilinearMcCormick` (`PaperLib.Optimization.inBilinearMcCormick_def`,
  `PaperLib.Optimization.inBilinearMcCormick_iff`) and `PaperLib.Optimization.bilinearMcCormickSet`
  (`PaperLib.Optimization.bilinearMcCormickSet_def`,
  `PaperLib.Optimization.mem_bilinearMcCormickSet_iff`): membership predicate and feasible
  polyhedron for the bilinear McCormick envelope.
- `PaperLib.Optimization.mccormickSqLower` (`PaperLib.Optimization.mccormickSqLower_def`,
  `PaperLib.Optimization.mccormickSqLower_apply`) and `PaperLib.Optimization.mccormickSqUpper`
  (`PaperLib.Optimization.mccormickSqUpper_def`, `PaperLib.Optimization.mccormickSqUpper_apply`):
  tangent underestimator and secant overestimator of $z^2$.
- `PaperLib.Optimization.InSquareMcCormick` (`PaperLib.Optimization.inSquareMcCormick_def`,
  `PaperLib.Optimization.inSquareMcCormick_iff`) and `PaperLib.Optimization.squareMcCormickSet`
  (`PaperLib.Optimization.squareMcCormickSet_def`,
  `PaperLib.Optimization.mem_squareMcCormickSet_iff`): membership predicate and feasible
  polyhedron for the univariate square McCormick envelope.

## Main results

- **Bilinear remainder identities, box recovery, exactness, gap, and geometry**:
  `PaperLib.Optimization.mul_sub_mccormickLower₁`, `PaperLib.Optimization.mul_sub_mccormickLower₂`,
  `PaperLib.Optimization.mccormickUpper₁_sub_mul`, `PaperLib.Optimization.mccormickUpper₂_sub_mul`,
  `PaperLib.Optimization.inBilinearMcCormick_mul_of_mem_Icc`,
  `PaperLib.Optimization.mem_Icc_of_inBilinearMcCormick`,
  `PaperLib.Optimization.max_mccormickLower_eq_mul_iff`,
  `PaperLib.Optimization.min_mccormickUpper_eq_mul_iff`,
  `PaperLib.Optimization.eq_mul_of_inBilinearMcCormick_boundary`,
  `PaperLib.Optimization.eq_mul_of_inBilinearMcCormick_corner`,
  `PaperLib.Optimization.min_mccormickUpper_sub_mul_le`,
  `PaperLib.Optimization.mul_sub_max_mccormickLower_le`,
  `PaperLib.Optimization.convex_bilinearMcCormickSet`,
  `PaperLib.Optimization.isClosed_bilinearMcCormickSet`.
- **Univariate square properties, concave envelope optimality, and sharpness**:
  `PaperLib.Optimization.inBilinearMcCormick_diag_iff`,
  `PaperLib.Optimization.sq_sub_mccormickSqLower`, `PaperLib.Optimization.mccormickSqLower_le_sq`,
  `PaperLib.Optimization.mccormickSqUpper_sub_sq`, `PaperLib.Optimization.sq_le_mccormickSqUpper`,
  `PaperLib.Optimization.inSquareMcCormick_sq_of_mem_Icc`,
  `PaperLib.Optimization.mem_Icc_of_inSquareMcCormick`,
  `PaperLib.Optimization.mul_le_of_inSquareMcCormick`,
  `PaperLib.Optimization.min_sq_mul_le_of_inSquareMcCormick`,
  `PaperLib.Optimization.min_mul_zero_le_of_inSquareMcCormick`,
  `PaperLib.Optimization.le_max_sq_of_inSquareMcCormick`,
  `PaperLib.Optimization.mccormickSqUpper_eq_sq_iff`,
  `PaperLib.Optimization.eq_sq_of_inSquareMcCormick_endpoint`,
  `PaperLib.Optimization.mccormickSqUpper_sub_sq_le`,
  `PaperLib.Optimization.mccormickSqUpper_sub_sq_eq_max_iff`,
  `PaperLib.Optimization.le_sq_add_quarter_sq_of_inSquareMcCormick`,
  `PaperLib.Optimization.concaveOn_mccormickSqUpper`,
  `PaperLib.Optimization.mccormickSqUpper_le_of_concaveOn`,
  `PaperLib.Optimization.convex_squareMcCormickSet`,
  `PaperLib.Optimization.isClosed_squareMcCormickSet`,
  `PaperLib.Optimization.inSquareMcCormick_neg_one_one_iff`,
  `PaperLib.Optimization.mem_Icc_neg_one_one_of_inSquareMcCormick`,
  `PaperLib.Optimization.not_le_beta_inSquareMcCormick_zero_two`,
  `PaperLib.Optimization.exists_max_mccormickLower_eq_mul_not_corner`,
  `PaperLib.Optimization.exists_min_mccormickUpper_eq_mul_not_corner`,
  `PaperLib.Optimization.exists_inSquareMcCormick_lt_mul`.

## References

- Garth P. McCormick, *Computability of global solutions to factorable nonconvex programs:
  Part I - Convex underestimating problems*, Mathematical Programming (1976),
  DOI: `10.1007/bf01580665`.
- Mohit Tawarmalani and Nikolaos V. Sahinidis, *Convexification and Global Optimization in
  Continuous and Mixed-Integer Nonlinear Programming*, Springer (2002),
  DOI: `10.1007/978-1-4757-3532-1`.
* Bodhibrata Mukhopadhyay, Sajid Ahmed, Mohamed-Slim Alouini, *MJSAC: McCormick Relaxation-based
  Waveform Design for Joint Sensing and Communication*, arXiv:2606.11351 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

/-! ### Private algebraic helpers -/

section Helpers

private lemma four_mul_min_mul_le {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    4 * min (a * d) (b * c) ≤ (a + b) * (c + d) := by
  set m := min (a * d) (b * c)
  have hm0 : 0 ≤ m := le_min (mul_nonneg ha hd) (mul_nonneg hb hc)
  have hmsq : (4 * m) ^ 2 ≤ ((a + b) * (c + d)) ^ 2 := by
    have h1 : m * m ≤ (a * d) * (b * c) :=
      mul_le_mul (min_le_left _ _) (min_le_right _ _) hm0 (mul_nonneg ha hd)
    have h2 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have h3 : 4 * (c * d) ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg (c - d)]
    have h4 : (4 * (a * b)) * (4 * (c * d)) ≤ (a + b) ^ 2 * (c + d) ^ 2 :=
      mul_le_mul h2 h3 (by positivity) (by positivity)
    linarith
  exact (abs_le_of_sq_le_sq' hmsq (by positivity)).2

end Helpers

/-! ### Bilinear McCormick Envelope -/

section BilinearMcCormick

/-- First affine McCormick underestimator
$\ell_1(x, y) = \alpha_1 y + \alpha_2 x - \alpha_1 \alpha_2$ of $x y$ on
$[\alpha_1, \beta_1] \times [\alpha_2, \beta_2]$. -/
def mccormickLower₁ (α₁ α₂ x y : ℝ) : ℝ :=
  α₁ * y + α₂ * x - α₁ * α₂

lemma mccormickLower₁_def (α₁ α₂ x y : ℝ) :
    mccormickLower₁ α₁ α₂ x y = α₁ * y + α₂ * x - α₁ * α₂ := by rfl

@[simp, grind =]
lemma mccormickLower₁_apply (α₁ α₂ x y : ℝ) :
    mccormickLower₁ α₁ α₂ x y = α₁ * y + α₂ * x - α₁ * α₂ := by rfl

/-- Second affine McCormick underestimator $\ell_2(x, y) = \beta_1 y + \beta_2 x - \beta_1 \beta_2$
of $x y$ on $[\alpha_1, \beta_1] \times [\alpha_2, \beta_2]$. -/
def mccormickLower₂ (β₁ β₂ x y : ℝ) : ℝ :=
  β₁ * y + β₂ * x - β₁ * β₂

lemma mccormickLower₂_def (β₁ β₂ x y : ℝ) :
    mccormickLower₂ β₁ β₂ x y = β₁ * y + β₂ * x - β₁ * β₂ := by rfl

@[simp, grind =]
lemma mccormickLower₂_apply (β₁ β₂ x y : ℝ) :
    mccormickLower₂ β₁ β₂ x y = β₁ * y + β₂ * x - β₁ * β₂ := by rfl

/-- First affine McCormick overestimator $u_1(x, y) = \alpha_1 y + \beta_2 x - \alpha_1 \beta_2$
of $x y$ on $[\alpha_1, \beta_1] \times [\alpha_2, \beta_2]$. -/
def mccormickUpper₁ (α₁ β₂ x y : ℝ) : ℝ :=
  α₁ * y + β₂ * x - α₁ * β₂

lemma mccormickUpper₁_def (α₁ β₂ x y : ℝ) :
    mccormickUpper₁ α₁ β₂ x y = α₁ * y + β₂ * x - α₁ * β₂ := by rfl

@[simp, grind =]
lemma mccormickUpper₁_apply (α₁ β₂ x y : ℝ) :
    mccormickUpper₁ α₁ β₂ x y = α₁ * y + β₂ * x - α₁ * β₂ := by rfl

/-- Second affine McCormick overestimator $u_2(x, y) = \beta_1 y + \alpha_2 x - \beta_1 \alpha_2$
of $x y$ on $[\alpha_1, \beta_1] \times [\alpha_2, \beta_2]$. -/
def mccormickUpper₂ (β₁ α₂ x y : ℝ) : ℝ :=
  β₁ * y + α₂ * x - β₁ * α₂

lemma mccormickUpper₂_def (β₁ α₂ x y : ℝ) :
    mccormickUpper₂ β₁ α₂ x y = β₁ * y + α₂ * x - β₁ * α₂ := by rfl

@[simp, grind =]
lemma mccormickUpper₂_apply (β₁ α₂ x y : ℝ) :
    mccormickUpper₂ β₁ α₂ x y = β₁ * y + α₂ * x - β₁ * α₂ := by rfl

/-- Membership predicate asserting that `(x, y, w)` belongs to the continuous bilinear McCormick
envelope $\mathcal{M}_{[\alpha_1, \beta_1] \times [\alpha_2, \beta_2]}$. -/
def InBilinearMcCormick (α₁ β₁ α₂ β₂ x y w : ℝ) : Prop :=
  mccormickLower₁ α₁ α₂ x y ≤ w ∧ mccormickLower₂ β₁ β₂ x y ≤ w ∧
    w ≤ mccormickUpper₁ α₁ β₂ x y ∧ w ≤ mccormickUpper₂ β₁ α₂ x y

lemma inBilinearMcCormick_def (α₁ β₁ α₂ β₂ x y w : ℝ) :
    InBilinearMcCormick α₁ β₁ α₂ β₂ x y w =
      (mccormickLower₁ α₁ α₂ x y ≤ w ∧ mccormickLower₂ β₁ β₂ x y ≤ w ∧
        w ≤ mccormickUpper₁ α₁ β₂ x y ∧ w ≤ mccormickUpper₂ β₁ α₂ x y) := by rfl

@[grind =]
lemma inBilinearMcCormick_iff (α₁ β₁ α₂ β₂ x y w : ℝ) :
    InBilinearMcCormick α₁ β₁ α₂ β₂ x y w ↔
      mccormickLower₁ α₁ α₂ x y ≤ w ∧ mccormickLower₂ β₁ β₂ x y ≤ w ∧
        w ≤ mccormickUpper₁ α₁ β₂ x y ∧ w ≤ mccormickUpper₂ β₁ α₂ x y := Iff.rfl

/-- The bilinear McCormick envelope $\mathcal{M}_{[\alpha_1, \beta_1] \times [\alpha_2, \beta_2]}$
as a subset of `ℝ × ℝ × ℝ`. -/
def bilinearMcCormickSet (α₁ β₁ α₂ β₂ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | InBilinearMcCormick α₁ β₁ α₂ β₂ p.1 p.2.1 p.2.2}

lemma bilinearMcCormickSet_def (α₁ β₁ α₂ β₂ : ℝ) :
    bilinearMcCormickSet α₁ β₁ α₂ β₂ =
      {p | InBilinearMcCormick α₁ β₁ α₂ β₂ p.1 p.2.1 p.2.2} := by rfl

@[simp, grind =]
lemma mem_bilinearMcCormickSet_iff (α₁ β₁ α₂ β₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    p ∈ bilinearMcCormickSet α₁ β₁ α₂ β₂ ↔
      InBilinearMcCormick α₁ β₁ α₂ β₂ p.1 p.2.1 p.2.2 := Iff.rfl

/-- Exact algebraic remainder identity for the first bilinear McCormick underestimator:
`x * y - mccormickLower₁ α₁ α₂ x y = (x - α₁) * (y - α₂)`. -/
theorem mul_sub_mccormickLower₁ (α₁ α₂ x y : ℝ) :
    x * y - mccormickLower₁ α₁ α₂ x y = (x - α₁) * (y - α₂) := by
  simp only [mccormickLower₁_apply]
  ring

/-- Exact algebraic remainder identity for the second bilinear McCormick underestimator:
`x * y - mccormickLower₂ β₁ β₂ x y = (β₁ - x) * (β₂ - y)`. -/
theorem mul_sub_mccormickLower₂ (β₁ β₂ x y : ℝ) :
    x * y - mccormickLower₂ β₁ β₂ x y = (β₁ - x) * (β₂ - y) := by
  simp only [mccormickLower₂_apply]
  ring

/-- Exact algebraic remainder identity for the first bilinear McCormick overestimator:
`mccormickUpper₁ α₁ β₂ x y - x * y = (x - α₁) * (β₂ - y)`. -/
theorem mccormickUpper₁_sub_mul (α₁ β₂ x y : ℝ) :
    mccormickUpper₁ α₁ β₂ x y - x * y = (x - α₁) * (β₂ - y) := by
  simp only [mccormickUpper₁_apply]
  ring

/-- Exact algebraic remainder identity for the second bilinear McCormick overestimator:
`mccormickUpper₂ β₁ α₂ x y - x * y = (β₁ - x) * (y - α₂)`. -/
theorem mccormickUpper₂_sub_mul (β₁ α₂ x y : ℝ) :
    mccormickUpper₂ β₁ α₂ x y - x * y = (β₁ - x) * (y - α₂) := by
  simp only [mccormickUpper₂_apply]
  ring

/-- Relaxation validity: whenever `(x, y) ∈ [α₁, β₁] × [α₂, β₂]`, the product triple
`(x, y, x * y)` satisfies `InBilinearMcCormick α₁ β₁ α₂ β₂`. -/
theorem inBilinearMcCormick_mul_of_mem_Icc {α₁ β₁ α₂ β₂ x y : ℝ}
    (hx₁ : α₁ ≤ x) (hx₂ : x ≤ β₁) (hy₁ : α₂ ≤ y) (hy₂ : y ≤ β₂) :
    InBilinearMcCormick α₁ β₁ α₂ β₂ x y (x * y) := by
  rw [inBilinearMcCormick_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_sub_mccormickLower₁ α₁ α₂ x y]
  · nlinarith [mul_sub_mccormickLower₂ β₁ β₂ x y]
  · nlinarith [mccormickUpper₁_sub_mul α₁ β₂ x y]
  · nlinarith [mccormickUpper₂_sub_mul β₁ α₂ x y]

/-- Automatic box recovery: if `α₁ < β₁` and `α₂ < β₂`, any triple `(x, y, w)` in the bilinear
McCormick envelope automatically satisfies `α₁ ≤ x ≤ β₁` and `α₂ ≤ y ≤ β₂`. -/
theorem mem_Icc_of_inBilinearMcCormick {α₁ β₁ α₂ β₂ x y w : ℝ}
    (h₁ : α₁ < β₁) (h₂ : α₂ < β₂) (h : InBilinearMcCormick α₁ β₁ α₂ β₂ x y w) :
    (α₁ ≤ x ∧ x ≤ β₁) ∧ (α₂ ≤ y ∧ y ≤ β₂) := by
  rw [inBilinearMcCormick_iff] at h
  rcases h with ⟨hl₁, hl₂, hu₁, hu₂⟩
  have hdx : 0 < β₁ - α₁ := sub_pos.mpr h₁
  have hdy : 0 < β₂ - α₂ := sub_pos.mpr h₂
  have hx₁ : 0 ≤ (β₂ - α₂) * (x - α₁) := by
    have heq : (β₂ - α₂) * (x - α₁) =
        mccormickUpper₁ α₁ β₂ x y - mccormickLower₁ α₁ α₂ x y := by
      simp only [mccormickUpper₁_apply, mccormickLower₁_apply]; ring
    linarith
  have hx₂ : 0 ≤ (β₂ - α₂) * (β₁ - x) := by
    have heq : (β₂ - α₂) * (β₁ - x) =
        mccormickUpper₂ β₁ α₂ x y - mccormickLower₂ β₁ β₂ x y := by
      simp only [mccormickUpper₂_apply, mccormickLower₂_apply]; ring
    linarith
  have hy₁ : 0 ≤ (β₁ - α₁) * (y - α₂) := by
    have heq : (β₁ - α₁) * (y - α₂) =
        mccormickUpper₂ β₁ α₂ x y - mccormickLower₁ α₁ α₂ x y := by
      simp only [mccormickUpper₂_apply, mccormickLower₁_apply]; ring
    linarith
  have hy₂ : 0 ≤ (β₁ - α₁) * (β₂ - y) := by
    have heq : (β₁ - α₁) * (β₂ - y) =
        mccormickUpper₁ α₁ β₂ x y - mccormickLower₂ β₁ β₂ x y := by
      simp only [mccormickUpper₁_apply, mccormickLower₂_apply]; ring
    linarith
  refine ⟨⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hx₁ hdy),
      sub_nonneg.mp (nonneg_of_mul_nonneg_right hx₂ hdy)⟩,
    ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hy₁ hdx),
      sub_nonneg.mp (nonneg_of_mul_nonneg_right hy₂ hdx)⟩⟩

/-- Boundary exactness of the bilinear lower envelope on `[α₁, β₁] × [α₂, β₂]`:
`max (mccormickLower₁ α₁ α₂ x y) (mccormickLower₂ β₁ β₂ x y) = x * y` if and only if
`(x = α₁ ∨ y = α₂) ∨ (x = β₁ ∨ y = β₂)`. -/
theorem max_mccormickLower_eq_mul_iff {α₁ β₁ α₂ β₂ x y : ℝ}
    (hx₁ : α₁ ≤ x) (hx₂ : x ≤ β₁) (hy₁ : α₂ ≤ y) (hy₂ : y ≤ β₂) :
    max (mccormickLower₁ α₁ α₂ x y) (mccormickLower₂ β₁ β₂ x y) = x * y ↔
      (x = α₁ ∨ y = α₂) ∨ (x = β₁ ∨ y = β₂) := by
  have h₁ : mccormickLower₁ α₁ α₂ x y ≤ x * y := by
    nlinarith [mul_sub_mccormickLower₁ α₁ α₂ x y]
  have h₂ : mccormickLower₂ β₁ β₂ x y ≤ x * y := by
    nlinarith [mul_sub_mccormickLower₂ β₁ β₂ x y]
  have hmax : max (mccormickLower₁ α₁ α₂ x y) (mccormickLower₂ β₁ β₂ x y) = x * y ↔
      mccormickLower₁ α₁ α₂ x y = x * y ∨ mccormickLower₂ β₁ β₂ x y = x * y := by
    constructor
    · intro h
      rcases le_total (mccormickLower₁ α₁ α₂ x y) (mccormickLower₂ β₁ β₂ x y) with hle | hle
      · right; rwa [max_eq_right hle] at h
      · left; rwa [max_eq_left hle] at h
    · rintro (h | h)
      · exact le_antisymm (max_le h₁ h₂) (h ▸ le_max_left _ _)
      · exact le_antisymm (max_le h₁ h₂) (h ▸ le_max_right _ _)
  rw [hmax]
  have heq₁ : mccormickLower₁ α₁ α₂ x y = x * y ↔ x = α₁ ∨ y = α₂ := by
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, mul_sub_mccormickLower₁, mul_eq_zero,
      sub_eq_zero, sub_eq_zero]
  have heq₂ : mccormickLower₂ β₁ β₂ x y = x * y ↔ x = β₁ ∨ y = β₂ := by
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, mul_sub_mccormickLower₂, mul_eq_zero,
      sub_eq_zero, sub_eq_zero, eq_comm (a := β₁), eq_comm (a := β₂)]
  rw [heq₁, heq₂]

/-- Boundary exactness of the bilinear upper envelope on `[α₁, β₁] × [α₂, β₂]`:
`min (mccormickUpper₁ α₁ β₂ x y) (mccormickUpper₂ β₁ α₂ x y) = x * y` if and only if
`(x = α₁ ∨ y = β₂) ∨ (x = β₁ ∨ y = α₂)`. -/
theorem min_mccormickUpper_eq_mul_iff {α₁ β₁ α₂ β₂ x y : ℝ}
    (hx₁ : α₁ ≤ x) (hx₂ : x ≤ β₁) (hy₁ : α₂ ≤ y) (hy₂ : y ≤ β₂) :
    min (mccormickUpper₁ α₁ β₂ x y) (mccormickUpper₂ β₁ α₂ x y) = x * y ↔
      (x = α₁ ∨ y = β₂) ∨ (x = β₁ ∨ y = α₂) := by
  have h₁ : x * y ≤ mccormickUpper₁ α₁ β₂ x y := by
    nlinarith [mccormickUpper₁_sub_mul α₁ β₂ x y]
  have h₂ : x * y ≤ mccormickUpper₂ β₁ α₂ x y := by
    nlinarith [mccormickUpper₂_sub_mul β₁ α₂ x y]
  have hmin : min (mccormickUpper₁ α₁ β₂ x y) (mccormickUpper₂ β₁ α₂ x y) = x * y ↔
      mccormickUpper₁ α₁ β₂ x y = x * y ∨ mccormickUpper₂ β₁ α₂ x y = x * y := by
    constructor
    · intro h
      rcases le_total (mccormickUpper₁ α₁ β₂ x y) (mccormickUpper₂ β₁ α₂ x y) with hle | hle
      · left; rwa [min_eq_left hle] at h
      · right; rwa [min_eq_right hle] at h
    · rintro (h | h)
      · exact le_antisymm (h ▸ min_le_left _ _) (le_min h₁ h₂)
      · exact le_antisymm (h ▸ min_le_right _ _) (le_min h₁ h₂)
  rw [hmin]
  have heq₁ : mccormickUpper₁ α₁ β₂ x y = x * y ↔ x = α₁ ∨ y = β₂ := by
    rw [← sub_eq_zero, mccormickUpper₁_sub_mul, mul_eq_zero, sub_eq_zero, sub_eq_zero,
      eq_comm (a := β₂)]
  have heq₂ : mccormickUpper₂ β₁ α₂ x y = x * y ↔ x = β₁ ∨ y = α₂ := by
    rw [← sub_eq_zero, mccormickUpper₂_sub_mul, mul_eq_zero, sub_eq_zero, sub_eq_zero,
      eq_comm (a := β₁)]
  rw [heq₁, heq₂]

/-- Full boundary exactness: on any boundary point of `[α₁, β₁] × [α₂, β₂]`, every witness `w`
in `InBilinearMcCormick α₁ β₁ α₂ β₂ x y w` equals `x * y`. -/
theorem eq_mul_of_inBilinearMcCormick_boundary {α₁ β₁ α₂ β₂ x y w : ℝ}
    (hx₁ : α₁ ≤ x) (hx₂ : x ≤ β₁) (hy₁ : α₂ ≤ y) (hy₂ : y ≤ β₂)
    (hb : (x = α₁ ∨ x = β₁) ∨ (y = α₂ ∨ y = β₂))
    (h : InBilinearMcCormick α₁ β₁ α₂ β₂ x y w) : w = x * y := by
  rw [inBilinearMcCormick_iff] at h
  have hlow : max (mccormickLower₁ α₁ α₂ x y) (mccormickLower₂ β₁ β₂ x y) = x * y := by
    rw [max_mccormickLower_eq_mul_iff hx₁ hx₂ hy₁ hy₂]
    tauto
  have hupp : min (mccormickUpper₁ α₁ β₂ x y) (mccormickUpper₂ β₁ α₂ x y) = x * y := by
    rw [min_mccormickUpper_eq_mul_iff hx₁ hx₂ hy₁ hy₂]
    tauto
  have hge : x * y ≤ w := hlow ▸ max_le h.1 h.2.1
  have hle : w ≤ x * y := hupp ▸ le_min h.2.2.1 h.2.2.2
  exact le_antisymm hle hge

/-- Corner exactness: at every corner `(x, y) ∈ {α₁, β₁} × {α₂, β₂}` of a nonempty box
`α₁ ≤ β₁`, `α₂ ≤ β₂`, every `w` satisfying `InBilinearMcCormick α₁ β₁ α₂ β₂ x y w` equals
`x * y`. -/
theorem eq_mul_of_inBilinearMcCormick_corner {α₁ β₁ α₂ β₂ x y w : ℝ}
    (hx : x = α₁ ∨ x = β₁) (hy : y = α₂ ∨ y = β₂) (h₁ : α₁ ≤ β₁) (h₂ : α₂ ≤ β₂)
    (h : InBilinearMcCormick α₁ β₁ α₂ β₂ x y w) : w = x * y := by
  have hx₁ : α₁ ≤ x := by rcases hx with rfl | rfl <;> [exact le_rfl; exact h₁]
  have hx₂ : x ≤ β₁ := by rcases hx with rfl | rfl <;> [exact h₁; exact le_rfl]
  have hy₁ : α₂ ≤ y := by rcases hy with rfl | rfl <;> [exact le_rfl; exact h₂]
  have hy₂ : y ≤ β₂ := by rcases hy with rfl | rfl <;> [exact h₂; exact le_rfl]
  exact eq_mul_of_inBilinearMcCormick_boundary hx₁ hx₂ hy₁ hy₂ (Or.inl hx) h

/-- Worst-case overestimation gap bound for the bilinear McCormick upper envelope on
`[α₁, β₁] × [α₂, β₂]`. -/
theorem min_mccormickUpper_sub_mul_le {α₁ β₁ α₂ β₂ x y : ℝ}
    (hx₁ : α₁ ≤ x) (hx₂ : x ≤ β₁) (hy₁ : α₂ ≤ y) (hy₂ : y ≤ β₂) :
    min (mccormickUpper₁ α₁ β₂ x y) (mccormickUpper₂ β₁ α₂ x y) - x * y ≤
      (β₁ - α₁) * (β₂ - α₂) / 4 := by
  have h4 := four_mul_min_mul_le (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hx₂)
    (sub_nonneg.mpr hy₁) (sub_nonneg.mpr hy₂)
  rw [← mccormickUpper₁_sub_mul α₁ β₂ x y, ← mccormickUpper₂_sub_mul β₁ α₂ x y] at h4
  have hsum : (x - α₁ + (β₁ - x)) * (y - α₂ + (β₂ - y)) = (β₁ - α₁) * (β₂ - α₂) := by ring
  rw [hsum] at h4
  have hmin : min (mccormickUpper₁ α₁ β₂ x y) (mccormickUpper₂ β₁ α₂ x y) - x * y =
      min (mccormickUpper₁ α₁ β₂ x y - x * y) (mccormickUpper₂ β₁ α₂ x y - x * y) := by
    rcases le_total (mccormickUpper₁ α₁ β₂ x y) (mccormickUpper₂ β₁ α₂ x y) with hle | hle
    · rw [min_eq_left hle, min_eq_left (sub_le_sub_right hle _)]
    · rw [min_eq_right hle, min_eq_right (sub_le_sub_right hle _)]
  linarith

/-- Worst-case underestimation gap bound for the bilinear McCormick lower envelope on
`[α₁, β₁] × [α₂, β₂]`. -/
theorem mul_sub_max_mccormickLower_le {α₁ β₁ α₂ β₂ x y : ℝ}
    (hx₁ : α₁ ≤ x) (hx₂ : x ≤ β₁) (hy₁ : α₂ ≤ y) (hy₂ : y ≤ β₂) :
    x * y - max (mccormickLower₁ α₁ α₂ x y) (mccormickLower₂ β₁ β₂ x y) ≤
      (β₁ - α₁) * (β₂ - α₂) / 4 := by
  have h4 := four_mul_min_mul_le (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hx₂)
    (sub_nonneg.mpr hy₂) (sub_nonneg.mpr hy₁)
  rw [← mul_sub_mccormickLower₁ α₁ α₂ x y, ← mul_sub_mccormickLower₂ β₁ β₂ x y] at h4
  have hsum : (x - α₁ + (β₁ - x)) * (β₂ - y + (y - α₂)) = (β₁ - α₁) * (β₂ - α₂) := by ring
  rw [hsum] at h4
  have hmax : x * y - max (mccormickLower₁ α₁ α₂ x y) (mccormickLower₂ β₁ β₂ x y) =
      min (x * y - mccormickLower₁ α₁ α₂ x y) (x * y - mccormickLower₂ β₁ β₂ x y) := by
    rcases le_total (mccormickLower₁ α₁ α₂ x y) (mccormickLower₂ β₁ β₂ x y) with hle | hle
    · rw [max_eq_right hle, min_eq_right (sub_le_sub_left hle _)]
    · rw [max_eq_left hle, min_eq_left (sub_le_sub_left hle _)]
  linarith

/-- Convexity of the bilinear McCormick polyhedron `bilinearMcCormickSet α₁ β₁ α₂ β₂`
in `ℝ × ℝ × ℝ`. -/
theorem convex_bilinearMcCormickSet (α₁ β₁ α₂ β₂ : ℝ) :
    Convex ℝ (bilinearMcCormickSet α₁ β₁ α₂ β₂) := by
  intro p hp q hq a b ha hb hab
  rw [mem_bilinearMcCormickSet_iff, inBilinearMcCormick_iff] at hp hq ⊢
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    mccormickLower₁_apply, mccormickLower₂_apply, mccormickUpper₁_apply,
    mccormickUpper₂_apply] at hp hq ⊢
  have h1a := mul_le_mul_of_nonneg_left hp.1 ha
  have h1b := mul_le_mul_of_nonneg_left hq.1 hb
  have hc1 : a * (α₁ * α₂) + b * (α₁ * α₂) = α₁ * α₂ := by linear_combination (α₁ * α₂) * hab
  have h2a := mul_le_mul_of_nonneg_left hp.2.1 ha
  have h2b := mul_le_mul_of_nonneg_left hq.2.1 hb
  have hc2 : a * (β₁ * β₂) + b * (β₁ * β₂) = β₁ * β₂ := by linear_combination (β₁ * β₂) * hab
  have h3a := mul_le_mul_of_nonneg_left hp.2.2.1 ha
  have h3b := mul_le_mul_of_nonneg_left hq.2.2.1 hb
  have hc3 : a * (α₁ * β₂) + b * (α₁ * β₂) = α₁ * β₂ := by linear_combination (α₁ * β₂) * hab
  have h4a := mul_le_mul_of_nonneg_left hp.2.2.2 ha
  have h4b := mul_le_mul_of_nonneg_left hq.2.2.2 hb
  have hc4 : a * (β₁ * α₂) + b * (β₁ * α₂) = β₁ * α₂ := by linear_combination (β₁ * α₂) * hab
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Topological closedness of `bilinearMcCormickSet α₁ β₁ α₂ β₂` in `ℝ × ℝ × ℝ`. -/
theorem isClosed_bilinearMcCormickSet (α₁ β₁ α₂ β₂ : ℝ) :
    IsClosed (bilinearMcCormickSet α₁ β₁ α₂ β₂) := by
  have hEq : bilinearMcCormickSet α₁ β₁ α₂ β₂ =
      {p : ℝ × ℝ × ℝ | mccormickLower₁ α₁ α₂ p.1 p.2.1 ≤ p.2.2} ∩
      {p : ℝ × ℝ × ℝ | mccormickLower₂ β₁ β₂ p.1 p.2.1 ≤ p.2.2} ∩
      {p : ℝ × ℝ × ℝ | p.2.2 ≤ mccormickUpper₁ α₁ β₂ p.1 p.2.1} ∩
      {p : ℝ × ℝ × ℝ | p.2.2 ≤ mccormickUpper₂ β₁ α₂ p.1 p.2.1} := by
    ext p
    simp only [mem_bilinearMcCormickSet_iff, inBilinearMcCormick_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    tauto
  have hx : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
  have hy : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hw : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
  have haff : ∀ c₁ c₂ c₀ : ℝ,
      Continuous (fun p : ℝ × ℝ × ℝ ↦ c₁ * p.2.1 + c₂ * p.1 - c₀) := fun c₁ c₂ c₀ ↦
    ((continuous_const.mul hy).add (continuous_const.mul hx)).sub continuous_const
  rw [hEq]
  simp only [mccormickLower₁_apply, mccormickLower₂_apply, mccormickUpper₁_apply,
    mccormickUpper₂_apply]
  exact (((isClosed_le (haff α₁ α₂ (α₁ * α₂)) hw).inter
    (isClosed_le (haff β₁ β₂ (β₁ * β₂)) hw)).inter
    (isClosed_le hw (haff α₁ β₂ (α₁ * β₂)))).inter
    (isClosed_le hw (haff β₁ α₂ (β₁ * α₂)))

end BilinearMcCormick

/-! ### Univariate Quadratic McCormick Envelope -/

section SquareMcCormick

/-- Tangent affine underestimator $\ell_a(z) = 2 a z - a^2$ of $z^2$ at basepoint $a$. -/
def mccormickSqLower (a z : ℝ) : ℝ :=
  2 * a * z - a ^ 2

lemma mccormickSqLower_def (a z : ℝ) :
    mccormickSqLower a z = 2 * a * z - a ^ 2 := by rfl

@[simp, grind =]
lemma mccormickSqLower_apply (a z : ℝ) :
    mccormickSqLower a z = 2 * a * z - a ^ 2 := by rfl

/-- Secant affine overestimator $u_{\alpha, \beta}(z) = (\alpha + \beta) z - \alpha \beta$ of
$z^2$ on $[\alpha, \beta]$. -/
def mccormickSqUpper (α β z : ℝ) : ℝ :=
  (α + β) * z - α * β

lemma mccormickSqUpper_def (α β z : ℝ) :
    mccormickSqUpper α β z = (α + β) * z - α * β := by rfl

@[simp, grind =]
lemma mccormickSqUpper_apply (α β z : ℝ) :
    mccormickSqUpper α β z = (α + β) * z - α * β := by rfl

/-- Membership predicate asserting that `(z, w)` lies in the univariate square McCormick
envelope $\mathcal{M}^{\mathrm{sq}}_{[\alpha, \beta]}$. -/
def InSquareMcCormick (α β z w : ℝ) : Prop :=
  mccormickSqLower α z ≤ w ∧ mccormickSqLower β z ≤ w ∧ w ≤ mccormickSqUpper α β z

lemma inSquareMcCormick_def (α β z w : ℝ) :
    InSquareMcCormick α β z w =
      (mccormickSqLower α z ≤ w ∧ mccormickSqLower β z ≤ w ∧
        w ≤ mccormickSqUpper α β z) := by rfl

@[grind =]
lemma inSquareMcCormick_iff (α β z w : ℝ) :
    InSquareMcCormick α β z w ↔
      mccormickSqLower α z ≤ w ∧ mccormickSqLower β z ≤ w ∧
        w ≤ mccormickSqUpper α β z := Iff.rfl

/-- The univariate square McCormick envelope $\mathcal{M}^{\mathrm{sq}}_{[\alpha, \beta]}$
as a subset of `ℝ × ℝ`. -/
def squareMcCormickSet (α β : ℝ) : Set (ℝ × ℝ) :=
  {p | InSquareMcCormick α β p.1 p.2}

lemma squareMcCormickSet_def (α β : ℝ) :
    squareMcCormickSet α β = {p | InSquareMcCormick α β p.1 p.2} := by rfl

@[simp, grind =]
lemma mem_squareMcCormickSet_iff (α β : ℝ) (p : ℝ × ℝ) :
    p ∈ squareMcCormickSet α β ↔ InSquareMcCormick α β p.1 p.2 := Iff.rfl

/-- Diagonal specialization equivalence: `(z, w)` belongs to `InSquareMcCormick α β z w` if and
only if `(z, z, w)` belongs to `InBilinearMcCormick α β α β z z w`. -/
theorem inBilinearMcCormick_diag_iff (α β z w : ℝ) :
    InBilinearMcCormick α β α β z z w ↔ InSquareMcCormick α β z w := by
  simp only [inBilinearMcCormick_iff, inSquareMcCormick_iff, mccormickLower₁_apply,
    mccormickLower₂_apply, mccormickUpper₁_apply, mccormickUpper₂_apply, mccormickSqLower_apply,
    mccormickSqUpper_apply]
  have hl₁ : α * z + α * z - α * α = 2 * α * z - α ^ 2 := by ring
  have hl₂ : β * z + β * z - β * β = 2 * β * z - β ^ 2 := by ring
  have hu₁ : α * z + β * z - α * β = (α + β) * z - α * β := by ring
  have hu₂ : β * z + α * z - β * α = (α + β) * z - α * β := by ring
  rw [hl₁, hl₂, hu₁, hu₂]
  tauto

/-- Exact tangent remainder identity: `z ^ 2 - mccormickSqLower a z = (z - a) ^ 2`. -/
theorem sq_sub_mccormickSqLower (a z : ℝ) :
    z ^ 2 - mccormickSqLower a z = (z - a) ^ 2 := by
  simp only [mccormickSqLower_apply]
  ring

/-- Global validity of every tangent underestimator: `mccormickSqLower a z ≤ z ^ 2`
for all `a, z : ℝ`. -/
theorem mccormickSqLower_le_sq (a z : ℝ) :
    mccormickSqLower a z ≤ z ^ 2 := by
  nlinarith [sq_sub_mccormickSqLower a z, sq_nonneg (z - a)]

/-- Exact secant remainder identity:
`mccormickSqUpper α β z - z ^ 2 = (z - α) * (β - z)`. -/
theorem mccormickSqUpper_sub_sq (α β z : ℝ) :
    mccormickSqUpper α β z - z ^ 2 = (z - α) * (β - z) := by
  simp only [mccormickSqUpper_apply]
  ring

/-- Interval validity of the secant overestimator: `z ^ 2 ≤ mccormickSqUpper α β z`
whenever `α ≤ z ≤ β`. -/
theorem sq_le_mccormickSqUpper {α β z : ℝ} (h₁ : α ≤ z) (h₂ : z ≤ β) :
    z ^ 2 ≤ mccormickSqUpper α β z := by
  nlinarith [mccormickSqUpper_sub_sq α β z]

/-- Relaxation validity: whenever `α ≤ z ≤ β`, `(z, z ^ 2)` belongs to
`InSquareMcCormick α β`. -/
theorem inSquareMcCormick_sq_of_mem_Icc {α β z : ℝ} (h₁ : α ≤ z) (h₂ : z ≤ β) :
    InSquareMcCormick α β z (z ^ 2) :=
  ⟨mccormickSqLower_le_sq α z, mccormickSqLower_le_sq β z, sq_le_mccormickSqUpper h₁ h₂⟩

/-- Automatic interval recovery: if `α < β` and `InSquareMcCormick α β z w`, then
`α ≤ z ∧ z ≤ β`. -/
theorem mem_Icc_of_inSquareMcCormick {α β z w : ℝ} (hαβ : α < β)
    (h : InSquareMcCormick α β z w) : α ≤ z ∧ z ≤ β := by
  rw [inSquareMcCormick_iff] at h
  have hden : 0 < β - α := sub_pos.mpr hαβ
  have hz₁ : 0 ≤ (β - α) * (z - α) := by
    have heq : (β - α) * (z - α) = mccormickSqUpper α β z - mccormickSqLower α z := by
      simp only [mccormickSqUpper_apply, mccormickSqLower_apply]; ring
    linarith [h.1, h.2.2]
  have hz₂ : 0 ≤ (β - α) * (β - z) := by
    have heq : (β - α) * (β - z) = mccormickSqUpper α β z - mccormickSqLower β z := by
      simp only [mccormickSqUpper_apply, mccormickSqLower_apply]; ring
    linarith [h.2.1, h.2.2]
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hz₁ hden),
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hz₂ hden)⟩

/-- Lifted-variable lower bound on zero-straddling intervals: whenever `α ≤ 0` and `0 ≤ β`,
any pair `(z, w)` in `InSquareMcCormick α β z w` satisfies `α * β ≤ w`. -/
theorem mul_le_of_inSquareMcCormick {α β z w : ℝ} (hα : α ≤ 0) (hβ : 0 ≤ β)
    (h : InSquareMcCormick α β z w) : α * β ≤ w := by
  rw [inSquareMcCormick_iff] at h
  simp only [mccormickSqLower_apply] at h
  rcases le_total (2 * z) (α + β) with hz | hz
  · have hnonneg : 0 ≤ α * (2 * z - α - β) :=
      mul_nonneg_of_nonpos_of_nonpos hα (by linarith)
    linarith [h.1]
  · have hnonneg : 0 ≤ β * (2 * z - α - β) :=
      mul_nonneg hβ (by linarith)
    linarith [h.2.1]

/-- Sharp unconditional lower bound on `w` for any `α < β`: whenever
`InSquareMcCormick α β z w` with `α < β`, we have
`min (α ^ 2) (min (α * β) (β ^ 2)) ≤ w`. -/
theorem min_sq_mul_le_of_inSquareMcCormick {α β z w : ℝ} (hαβ : α < β)
    (h : InSquareMcCormick α β z w) :
    min (α ^ 2) (min (α * β) (β ^ 2)) ≤ w := by
  obtain ⟨hz₁, hz₂⟩ := mem_Icc_of_inSquareMcCormick hαβ h
  rcases le_or_gt α 0 with hα | hα
  · rcases le_or_gt 0 β with hβ | hβ
    · exact (min_le_right _ _).trans
        ((min_le_left _ _).trans (mul_le_of_inSquareMcCormick hα hβ h))
    · have hsub : β ^ 2 ≤ mccormickSqLower β z := by
        simp only [mccormickSqLower_apply]
        nlinarith
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (hsub.trans h.2.1))
  · have hsub : α ^ 2 ≤ mccormickSqLower α z := by
      simp only [mccormickSqLower_apply]
      nlinarith
    exact (min_le_left _ _).trans (hsub.trans h.1)

/-- Unconditional lower bound `min (α * β) 0 ≤ w` for any `α < β` and
`InSquareMcCormick α β z w`. -/
theorem min_mul_zero_le_of_inSquareMcCormick {α β z w : ℝ} (hαβ : α < β)
    (h : InSquareMcCormick α β z w) : min (α * β) 0 ≤ w := by
  refine le_trans ?_ (min_sq_mul_le_of_inSquareMcCormick hαβ h)
  exact le_min (min_le_of_right_le (sq_nonneg α))
    (le_min (min_le_left _ _) (min_le_of_right_le (sq_nonneg β)))

/-- Lifted-variable upper bound: whenever `α < β` and `InSquareMcCormick α β z w`, we have
`w ≤ max (α ^ 2) (β ^ 2)`. -/
theorem le_max_sq_of_inSquareMcCormick {α β z w : ℝ} (hαβ : α < β)
    (h : InSquareMcCormick α β z w) : w ≤ max (α ^ 2) (β ^ 2) := by
  obtain ⟨hz₁, hz₂⟩ := mem_Icc_of_inSquareMcCormick hαβ h
  rw [inSquareMcCormick_iff] at h
  have hden : 0 < β - α := sub_pos.mpr hαβ
  have hm₁ : (β - z) * α ^ 2 ≤ (β - z) * max (α ^ 2) (β ^ 2) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hz₂)
  have hm₂ : (z - α) * β ^ 2 ≤ (z - α) * max (α ^ 2) (β ^ 2) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hz₁)
  have hid : mccormickSqUpper α β z * (β - α) = (β - z) * α ^ 2 + (z - α) * β ^ 2 := by
    simp only [mccormickSqUpper_apply]; ring
  have hmul : mccormickSqUpper α β z * (β - α) ≤ max (α ^ 2) (β ^ 2) * (β - α) := by
    linarith
  exact h.2.2.trans (le_of_mul_le_mul_right hmul hden)

/-- Secant endpoint exactness: `mccormickSqUpper α β z = z ^ 2` if and only if
`z = α ∨ z = β`. -/
theorem mccormickSqUpper_eq_sq_iff (α β z : ℝ) :
    mccormickSqUpper α β z = z ^ 2 ↔ z = α ∨ z = β := by
  rw [← sub_eq_zero, mccormickSqUpper_sub_sq, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    eq_comm (a := β)]

/-- Endpoint exactness of `InSquareMcCormick`: whenever `α ≤ β` and `z ∈ {α, β}`, any `w`
satisfying `InSquareMcCormick α β z w` equals `z ^ 2`. -/
theorem eq_sq_of_inSquareMcCormick_endpoint {α β z w : ℝ} (hαβ : α ≤ β)
    (hz : z = α ∨ z = β) (h : InSquareMcCormick α β z w) : w = z ^ 2 := by
  simpa [sq] using eq_mul_of_inBilinearMcCormick_corner hz hz hαβ hαβ
    ((inBilinearMcCormick_diag_iff α β z w).mpr h)

/-- Global secant overestimation bound: `mccormickSqUpper α β z - z ^ 2 ≤ (β - α) ^ 2 / 4`
for all `α, β, z : ℝ`. -/
theorem mccormickSqUpper_sub_sq_le (α β z : ℝ) :
    mccormickSqUpper α β z - z ^ 2 ≤ (β - α) ^ 2 / 4 := by
  have hid : (β - α) ^ 2 / 4 - (mccormickSqUpper α β z - z ^ 2) =
      (z - (α + β) / 2) ^ 2 := by
    simp only [mccormickSqUpper_apply]; ring
  nlinarith [sq_nonneg (z - (α + β) / 2)]

/-- Midpoint equality characterization for the secant overestimation bound:
`mccormickSqUpper α β z - z ^ 2 = (β - α) ^ 2 / 4` if and only if `z = (α + β) / 2`. -/
theorem mccormickSqUpper_sub_sq_eq_max_iff (α β z : ℝ) :
    mccormickSqUpper α β z - z ^ 2 = (β - α) ^ 2 / 4 ↔ z = (α + β) / 2 := by
  have hid : (β - α) ^ 2 / 4 - (mccormickSqUpper α β z - z ^ 2) =
      (z - (α + β) / 2) ^ 2 := by
    simp only [mccormickSqUpper_apply]; ring
  have h0 : (β - α) ^ 2 / 4 - (mccormickSqUpper α β z - z ^ 2) = 0 ↔
      mccormickSqUpper α β z - z ^ 2 = (β - α) ^ 2 / 4 := by
    rw [sub_eq_zero, eq_comm]
  rw [← h0, hid, sq_eq_zero_iff, sub_eq_zero]

/-- Envelope overestimation bound: any `(z, w)` in `InSquareMcCormick α β z w` satisfies
`w ≤ z ^ 2 + (β - α) ^ 2 / 4`. -/
theorem le_sq_add_quarter_sq_of_inSquareMcCormick {α β z w : ℝ}
    (h : InSquareMcCormick α β z w) : w ≤ z ^ 2 + (β - α) ^ 2 / 4 := by
  linarith [h.2.2, mccormickSqUpper_sub_sq_le α β z]

/-- Global concavity of the secant overestimator `mccormickSqUpper α β` on `ℝ`. -/
theorem concaveOn_mccormickSqUpper (α β : ℝ) :
    ConcaveOn ℝ Set.univ (mccormickSqUpper α β) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, mccormickSqUpper_apply]
  have hconst : a * (α * β) + b * (α * β) = α * β := by linear_combination (α * β) * hab
  linarith

/-- Concave envelope optimality: on any nonempty interval `α ≤ β`, `mccormickSqUpper α β` is
pointwise at most every concave majorant `g` of `y ↦ y ^ 2` on `Set.Icc α β`. -/
theorem mccormickSqUpper_le_of_concaveOn {α β : ℝ} (hαβ : α ≤ β) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Icc α β) g) (hle : ∀ y ∈ Set.Icc α β, y ^ 2 ≤ g y) :
    ∀ z ∈ Set.Icc α β, mccormickSqUpper α β z ≤ g z := by
  intro z hz
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · have hza : z = α := le_antisymm hz.2 hz.1
    subst hza
    have hsq : mccormickSqUpper z z z = z ^ 2 := by
      simp only [mccormickSqUpper_apply]; ring
    rw [hsq]
    exact hle z hz
  · set t := (z - α) / (β - α)
    have hden : 0 < β - α := sub_pos.mpr hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz.1) hden.le
    have ht1 : 0 ≤ 1 - t := by
      have h1t : 1 - t = (β - z) / (β - α) := by
        dsimp [t]; field_simp; ring
      rw [h1t]
      exact div_nonneg (sub_nonneg.mpr hz.2) hden.le
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hcomb : (1 - t) • α + t • β = z := by
      simp only [smul_eq_mul, t]
      field_simp
      ring
    have hconc : (1 - t) • g α + t • g β ≤ g z := by
      rw [← hcomb]
      exact hg.2 ⟨le_rfl, hαβ⟩ ⟨hαβ, le_rfl⟩ ht1 ht0 hsum
    have hm1 : (1 - t) * α ^ 2 ≤ (1 - t) * g α :=
      mul_le_mul_of_nonneg_left (hle α ⟨le_rfl, hαβ⟩) ht1
    have hm2 : t * β ^ 2 ≤ t * g β :=
      mul_le_mul_of_nonneg_left (hle β ⟨hαβ, le_rfl⟩) ht0
    have hval : mccormickSqUpper α β z = (1 - t) * α ^ 2 + t * β ^ 2 := by
      simp only [mccormickSqUpper_apply, t]
      field_simp
      ring
    rw [hval]
    simp only [smul_eq_mul] at hconc
    linarith

/-- Convexity of the univariate square McCormick set `squareMcCormickSet α β` in `ℝ × ℝ`. -/
theorem convex_squareMcCormickSet (α β : ℝ) :
    Convex ℝ (squareMcCormickSet α β) := by
  intro p hp q hq a b ha hb hab
  rw [mem_squareMcCormickSet_iff, inSquareMcCormick_iff] at hp hq ⊢
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    mccormickSqLower_apply, mccormickSqUpper_apply] at hp hq ⊢
  have h1a := mul_le_mul_of_nonneg_left hp.1 ha
  have h1b := mul_le_mul_of_nonneg_left hq.1 hb
  have hc1 : a * α ^ 2 + b * α ^ 2 = α ^ 2 := by linear_combination α ^ 2 * hab
  have h2a := mul_le_mul_of_nonneg_left hp.2.1 ha
  have h2b := mul_le_mul_of_nonneg_left hq.2.1 hb
  have hc2 : a * β ^ 2 + b * β ^ 2 = β ^ 2 := by linear_combination β ^ 2 * hab
  have h3a := mul_le_mul_of_nonneg_left hp.2.2 ha
  have h3b := mul_le_mul_of_nonneg_left hq.2.2 hb
  have hc3 : a * (α * β) + b * (α * β) = α * β := by linear_combination (α * β) * hab
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Topological closedness of `squareMcCormickSet α β` in `ℝ × ℝ`. -/
theorem isClosed_squareMcCormickSet (α β : ℝ) :
    IsClosed (squareMcCormickSet α β) := by
  have hEq : squareMcCormickSet α β =
      {p : ℝ × ℝ | mccormickSqLower α p.1 ≤ p.2} ∩
      {p : ℝ × ℝ | mccormickSqLower β p.1 ≤ p.2} ∩
      {p : ℝ × ℝ | p.2 ≤ mccormickSqUpper α β p.1} := by
    ext p
    simp only [mem_squareMcCormickSet_iff, inSquareMcCormick_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    tauto
  have haff : ∀ c₁ c₀ : ℝ, Continuous (fun p : ℝ × ℝ ↦ c₁ * p.1 - c₀) := fun c₁ c₀ ↦
    (continuous_const.mul continuous_fst).sub continuous_const
  rw [hEq]
  simp only [mccormickSqLower_apply, mccormickSqUpper_apply]
  exact ((isClosed_le (haff (2 * α) (α ^ 2)) continuous_snd).inter
    (isClosed_le (haff (2 * β) (β ^ 2)) continuous_snd)).inter
    (isClosed_le continuous_snd (haff (α + β) (α * β)))

/-! ### Specialization Witnesses and Sharpness Counterexamples -/

/-- Explicit characterization of the symmetric unit-interval square McCormick envelope
`InSquareMcCormick (-1) 1 z w`. -/
theorem inSquareMcCormick_neg_one_one_iff (z w : ℝ) :
    InSquareMcCormick (-1) 1 z w ↔ -2 * z - 1 ≤ w ∧ 2 * z - 1 ≤ w ∧ w ≤ 1 := by
  simp only [inSquareMcCormick_iff, mccormickSqLower_apply, mccormickSqUpper_apply]
  have h1 : 2 * (-1 : ℝ) * z - (-1 : ℝ) ^ 2 = -2 * z - 1 := by ring
  have h2 : 2 * (1 : ℝ) * z - (1 : ℝ) ^ 2 = 2 * z - 1 := by ring
  have h3 : ((-1 : ℝ) + 1) * z - (-1 : ℝ) * 1 = 1 := by ring
  rw [h1, h2, h3]

/-- Symmetric unit-interval box recovery: `InSquareMcCormick (-1) 1 z w` implies both
`-1 ≤ z ≤ 1` and `-1 ≤ w ≤ 1`. -/
theorem mem_Icc_neg_one_one_of_inSquareMcCormick {z w : ℝ}
    (h : InSquareMcCormick (-1) 1 z w) : (-1 ≤ z ∧ z ≤ 1) ∧ (-1 ≤ w ∧ w ≤ 1) := by
  rw [inSquareMcCormick_neg_one_one_iff] at h
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h.2.2⟩⟩

/-- Non-unit upper-bound witness: on `[0, 2]`, the valid square pair `(2, 4)` satisfies
`InSquareMcCormick 0 2 2 4` while `¬ (4 ≤ (2 : ℝ))`. -/
theorem not_le_beta_inSquareMcCormick_zero_two :
    InSquareMcCormick 0 2 2 4 ∧ ¬ (4 ≤ (2 : ℝ)) := by
  refine ⟨?_, by norm_num⟩
  rw [inSquareMcCormick_iff]
  norm_num

/-- Counterexample witnessing that
`max (mccormickLower₁ α₁ α₂ x y) (mccormickLower₂ β₁ β₂ x y) = x * y` on
`[α₁, β₁] × [α₂, β₂]` holds along non-corner boundary edges such as `(0, 1/2)` on `[0, 1]^2`. -/
theorem exists_max_mccormickLower_eq_mul_not_corner :
    ∃ α₁ β₁ α₂ β₂ x y : ℝ, α₁ ≤ x ∧ x ≤ β₁ ∧ α₂ ≤ y ∧ y ≤ β₂ ∧
      max (mccormickLower₁ α₁ α₂ x y) (mccormickLower₂ β₁ β₂ x y) = x * y ∧
      ¬ ((x = α₁ ∧ y = α₂) ∨ (x = β₁ ∧ y = β₂)) :=
  ⟨0, 1, 0, 1, 0, 1 / 2, by norm_num⟩

/-- Counterexample witnessing that
`min (mccormickUpper₁ α₁ β₂ x y) (mccormickUpper₂ β₁ α₂ x y) = x * y` on
`[α₁, β₁] × [α₂, β₂]` holds along non-corner boundary edges such as `(0, 1/2)` on `[0, 1]^2`. -/
theorem exists_min_mccormickUpper_eq_mul_not_corner :
    ∃ α₁ β₁ α₂ β₂ x y : ℝ, α₁ ≤ x ∧ x ≤ β₁ ∧ α₂ ≤ y ∧ y ≤ β₂ ∧
      min (mccormickUpper₁ α₁ β₂ x y) (mccormickUpper₂ β₁ α₂ x y) = x * y ∧
      ¬ ((x = α₁ ∧ y = β₂) ∨ (x = β₁ ∧ y = α₂)) :=
  ⟨0, 1, 0, 1, 0, 1 / 2, by norm_num⟩

/-- Counterexample witnessing that `α * β ≤ w` can fail in `InSquareMcCormick α β z w` when
`0 < α < β`, exemplified by `[α, β] = [1, 2]` and `(z, w) = (1, 1)`. -/
theorem exists_inSquareMcCormick_lt_mul :
    ∃ α β z w : ℝ, α < β ∧ α ≤ z ∧ z ≤ β ∧ InSquareMcCormick α β z w ∧ ¬ (α * β ≤ w) :=
  ⟨1, 2, 1, 1, by norm_num [inSquareMcCormick_iff]⟩

end SquareMcCormick

end PaperLib.Optimization
