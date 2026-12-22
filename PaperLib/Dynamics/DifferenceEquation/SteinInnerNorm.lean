module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Stein-Adapted Inner-Product Norms, Ellipsoids, Contraction, and Operator Norms

This module develops quadratic inner-product norms $\|x\|_P = \sqrt{x^\top P x}$ induced by
positive-definite real matrices $P \in M_\iota(\mathbb{R})$, together with their open and closed
ellipsoidal balls, induced operator norms, and strict contraction properties for Schur-stable
matrices:

1. **Stein-adapted quadratic seminorm and norm** (`Matrix.steinInnerNorm`): nonnegativity,
   homogeneity, triangle and reverse triangle inequalities for positive-semidefinite $P$,
   continuity, coincidence with the Euclidean $\ell^2$ norm at $P = I$, and norm equivalence with
   both the Euclidean and supremum norms on $\mathbb{R}^\iota$ when $P$ is positive definite.
2. **Ellipsoidal balls** (`Matrix.steinInnerBall`, `Matrix.steinInnerClosedBall`): openness,
   closedness, compactness for positive-definite $P$, convexity over $\mathbb{R}$ for
   positive-semidefinite $P$, and exact topological interior
   $\mathrm{int}(\overline{B}_P(x_0, \delta)) = B_P(x_0, \delta)$ for $\delta > 0$.
3. **Stein contraction and induced operator norm**
   (`Matrix.IsSchurStable.exists_steinInnerNorm_contraction`, `Matrix.steinOpNorm`,
   `Matrix.IsSchurStable.steinOpNorm_lt_one`): strict contraction of a Schur-stable matrix $A$ in
   the Stein series norm $P = \sum_{k=0}^\infty (A^\top)^k A^k$, basic normed-algebra properties of
   `Matrix.steinOpNorm`, equivalence with the canonical operator norm on $(\mathbb{R}^\iota,
   \|\cdot\|_\infty)$, continuity, and strict operator contraction $\|A\|_P < 1$.
4. **Domain-authentic witness**: `Matrix.steinOpNorm_half_one_finTwo_lt_one` certifying strict
   Stein operator contraction for $\frac{1}{2} I_2$.

## Main declarations

- `Matrix.steinInnerNorm`, `Matrix.steinInnerNorm_def`, `Matrix.steinInnerNorm_nonneg`,
  `Matrix.steinInnerNorm_zero`, `Matrix.steinInnerNorm_neg`, `Matrix.steinInnerNorm_smul`,
  `Matrix.steinInnerNorm_sub_comm`, `Matrix.steinInnerNorm_sq`,
  `Matrix.steinInnerNorm_pos_of_ne_zero`, `Matrix.steinInnerNorm_eq_zero_iff`,
  `Matrix.steinInnerNorm_add_le`, `Matrix.steinInnerNorm_sub_le`,
  `Matrix.abs_steinInnerNorm_sub_le`, `Matrix.continuous_steinInnerNorm`,
  `Matrix.steinInnerNorm_one`, `Matrix.exists_steinInnerNorm_equiv_euclidean`,
  `Matrix.exists_steinInnerNorm_equiv_norm`.
- `Matrix.steinInnerBall`, `Matrix.steinInnerClosedBall`, `Matrix.isOpen_steinInnerBall`,
  `Matrix.isClosed_steinInnerClosedBall`, `Matrix.isCompact_steinInnerClosedBall`,
  `Matrix.convex_steinInnerBall`, `Matrix.convex_steinInnerClosedBall`,
  `Matrix.interior_steinInnerClosedBall`.
- `Matrix.IsSchurStable.exists_steinInnerNorm_contraction`, `Matrix.steinOpNorm`,
  `Matrix.steinInnerNorm_mulVec_le`, `Matrix.steinOpNorm_le_of_forall`,
  `Matrix.steinOpNorm_le_iff`, `Matrix.steinOpNorm_add_le`, `Matrix.steinOpNorm_smul`,
  `Matrix.steinOpNorm_mul_le`, `Matrix.steinOpNorm_one_le`, `Matrix.steinOpNorm_one`,
  `Matrix.steinOpNorm_pow_le`, `Matrix.steinOpNorm_eq_zero_iff`,
  `Matrix.exists_steinOpNorm_equiv_opNorm`, `Matrix.continuous_steinOpNorm`,
  `Matrix.IsSchurStable.steinOpNorm_lt_one`, `Matrix.steinOpNorm_half_one_finTwo_lt_one`.

## References

* Luis Sanz, Rafael Bravo de la Parra, Marcos Marvá, Eva Sánchez, *Non-linear population
  discrete models with two time scales: re-scaling of part of the slow process*,
  arXiv:2402.04803 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology Matrix

namespace Matrix

section SteinInnerNorm

variable {ι : Type*} [Fintype ι]

/-- Quadratic inner-product norm $\sqrt{x^\top P x}$ associated with a real matrix `P`. For a
symmetric positive-definite matrix `P`, this defines a genuine norm on `ι → ℝ` equivalent to both
the supremum and Euclidean norms. -/
@[expose]
noncomputable def steinInnerNorm (P : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  Real.sqrt (x ⬝ᵥ (P *ᵥ x))

/-- Definitional unfolding of `Matrix.steinInnerNorm`. -/
theorem steinInnerNorm_def (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    steinInnerNorm P x = Real.sqrt (x ⬝ᵥ (P *ᵥ x)) := rfl

/-- `steinInnerNorm P x` is always nonnegative. -/
theorem steinInnerNorm_nonneg (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    0 ≤ steinInnerNorm P x :=
  Real.sqrt_nonneg _

/-- `steinInnerNorm P 0 = 0`. -/
@[simp, grind =]
theorem steinInnerNorm_zero (P : Matrix ι ι ℝ) :
    steinInnerNorm P 0 = 0 := by
  simp [steinInnerNorm_def]

/-- `steinInnerNorm P` is even: `steinInnerNorm P (-x) = steinInnerNorm P x`. -/
@[simp, grind =]
theorem steinInnerNorm_neg (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    steinInnerNorm P (-x) = steinInnerNorm P x := by
  rw [steinInnerNorm_def, steinInnerNorm_def, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- Absolute homogeneity of `steinInnerNorm P`:
`steinInnerNorm P (c • x) = |c| * steinInnerNorm P x`. -/
@[simp, grind =]
theorem steinInnerNorm_smul (P : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    steinInnerNorm P (c • x) = |c| * steinInnerNorm P x := by
  rw [steinInnerNorm_def, steinInnerNorm_def, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- Symmetry of `steinInnerNorm P` on vector differences. -/
theorem steinInnerNorm_sub_comm (P : Matrix ι ι ℝ) (x y : ι → ℝ) :
    steinInnerNorm P (x - y) = steinInnerNorm P (y - x) := by
  rw [← steinInnerNorm_neg P (x - y), neg_sub]

/-- For a positive-semidefinite matrix `P`, `(steinInnerNorm P x) ^ 2 = x ⬝ᵥ (P *ᵥ x)`. -/
theorem steinInnerNorm_sq {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (x : ι → ℝ) :
    steinInnerNorm P x ^ 2 = x ⬝ᵥ (P *ᵥ x) := by
  rw [steinInnerNorm_def]
  exact Real.sq_sqrt (by simpa using hP.dotProduct_mulVec_nonneg x)

/-- For a positive-definite matrix `P`, `steinInnerNorm P x` is strictly positive for
`x ≠ 0`. -/
theorem steinInnerNorm_pos_of_ne_zero {P : Matrix ι ι ℝ} (hP : P.PosDef) {x : ι → ℝ}
    (hx : x ≠ 0) : 0 < steinInnerNorm P x :=
  Real.sqrt_pos.mpr (by simpa using hP.dotProduct_mulVec_pos hx)

/-- Definiteness of `steinInnerNorm P` for a positive-definite matrix `P`. -/
theorem steinInnerNorm_eq_zero_iff {P : Matrix ι ι ℝ} (hP : P.PosDef) {x : ι → ℝ} :
    steinInnerNorm P x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, steinInnerNorm_zero]⟩
  by_contra hx
  exact (steinInnerNorm_pos_of_ne_zero hP hx).ne' h

private lemma dotProduct_mulVec_cauchy_schwarz {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (x y : ι → ℝ) :
    x ⬝ᵥ (P *ᵥ y) ≤ steinInnerNorm P x * steinInnerNorm P y := by
  have hPs : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  have hsymm : y ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPs.eq, dotProduct_comm]
  set a : ℝ := x ⬝ᵥ (P *ᵥ x)
  set b : ℝ := x ⬝ᵥ (P *ᵥ y)
  set c : ℝ := y ⬝ᵥ (P *ᵥ y)
  have ha : 0 ≤ a := by simpa [a] using hP.dotProduct_mulVec_nonneg x
  have hc : 0 ≤ c := by simpa [c] using hP.dotProduct_mulVec_nonneg y
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := fun t ↦ by
    have hnn : 0 ≤ (t • x + y) ⬝ᵥ (P *ᵥ (t • x + y)) := by
      simpa using hP.dotProduct_mulVec_nonneg (t • x + y)
    have hexp : (t • x + y) ⬝ᵥ (P *ᵥ (t • x + y)) = a * t ^ 2 + 2 * b * t + c := by
      rw [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
        dotProduct_add, dotProduct_smul, dotProduct_smul]
      simp only [smul_eq_mul, hsymm, a, b, c]
      ring
    linarith
  have hdisc : b ^ 2 ≤ a * c := by
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · have hb0 : b = 0 := by
        by_contra hb
        have h1 := hquad (-(c + 1) / (2 * b))
        rw [← ha0] at h1
        have hcalc : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
          field_simp [hb]
          ring
        linarith
      rw [hb0, ← ha0]
      norm_num
    · have h1 := hquad (-b / a)
      have hcalc : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
        field_simp [ha_pos.ne']
        ring
      rw [hcalc] at h1
      have hnum : 0 ≤ a * c - b ^ 2 := by
        have := mul_nonneg h1 ha_pos.le
        rwa [div_mul_cancel₀ _ ha_pos.ne'] at this
      linarith
  have hsq : b ^ 2 ≤ (Real.sqrt a * Real.sqrt c) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hc]
    exact hdisc
  have hle := le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  simpa [steinInnerNorm_def, a, b, c] using hle

/-- Triangle inequality for `steinInnerNorm P` when `P` is positive semidefinite. -/
theorem steinInnerNorm_add_le {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (x y : ι → ℝ) :
    steinInnerNorm P (x + y) ≤ steinInnerNorm P x + steinInnerNorm P y := by
  have hPs : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  have hsymm : y ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPs.eq, dotProduct_comm]
  have hcs := dotProduct_mulVec_cauchy_schwarz hP x y
  have hexp : (x + y) ⬝ᵥ (P *ᵥ (x + y)) =
      x ⬝ᵥ (P *ᵥ x) + 2 * (x ⬝ᵥ (P *ᵥ y)) + y ⬝ᵥ (P *ᵥ y) := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]
    ring
  have hsq : steinInnerNorm P (x + y) ^ 2 ≤ (steinInnerNorm P x + steinInnerNorm P y) ^ 2 := by
    rw [steinInnerNorm_sq hP (x + y), hexp, add_sq, steinInnerNorm_sq hP x,
      steinInnerNorm_sq hP y]
    linarith
  exact le_of_sq_le_sq hsq (add_nonneg (steinInnerNorm_nonneg P x) (steinInnerNorm_nonneg P y))

/-- Triangle inequality for differences under `steinInnerNorm P`. -/
theorem steinInnerNorm_sub_le {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (x y : ι → ℝ) :
    steinInnerNorm P (x - y) ≤ steinInnerNorm P x + steinInnerNorm P y := by
  rw [sub_eq_add_neg]
  exact (steinInnerNorm_add_le hP x (-y)).trans_eq (by rw [steinInnerNorm_neg])

/-- Reverse triangle inequality for `steinInnerNorm P` when `P` is positive semidefinite. -/
theorem abs_steinInnerNorm_sub_le {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (x y : ι → ℝ) :
    |steinInnerNorm P x - steinInnerNorm P y| ≤ steinInnerNorm P (x - y) := by
  have h1 : steinInnerNorm P x ≤ steinInnerNorm P y + steinInnerNorm P (x - y) := by
    have := steinInnerNorm_add_le hP y (x - y)
    rwa [add_sub_cancel] at this
  have h2 : steinInnerNorm P y ≤ steinInnerNorm P x + steinInnerNorm P (x - y) := by
    have := steinInnerNorm_add_le hP x (y - x)
    rw [add_sub_cancel, steinInnerNorm_sub_comm] at this
    exact this
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Continuity of `x ↦ steinInnerNorm P x` for any matrix `P : Matrix ι ι ℝ`. -/
theorem continuous_steinInnerNorm (P : Matrix ι ι ℝ) :
    Continuous (steinInnerNorm P) := by
  have hdot : Continuous (fun x : ι → ℝ ↦ x ⬝ᵥ (P *ᵥ x)) := by
    simp only [dotProduct, mulVec]
    fun_prop
  exact Real.continuous_sqrt.comp hdot

/-- For the identity matrix, `steinInnerNorm 1 x` coincides with the Euclidean `ℓ²` norm of `x`. -/
theorem steinInnerNorm_one [DecidableEq ι] (x : ι → ℝ) :
    steinInnerNorm (1 : Matrix ι ι ℝ) x = ‖WithLp.toLp 2 x‖ := by
  rw [steinInnerNorm_def, one_mulVec]
  simpa [dotProduct, sq] using (EuclideanSpace.norm_eq (WithLp.toLp 2 x)).symm

/-- Equivalence of `steinInnerNorm P` with the Euclidean `ℓ²` norm on `ι → ℝ` for any
positive-definite matrix `P`. -/
theorem exists_steinInnerNorm_equiv_euclidean {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : ι → ℝ,
      c₁ * ‖WithLp.toLp 2 x‖ ≤ steinInnerNorm P x ∧
        steinInnerNorm P x ≤ c₂ * ‖WithLp.toLp 2 x‖ := by
  classical
  obtain ⟨α, β, hα, hβ, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  refine ⟨Real.sqrt α, Real.sqrt_pos.mpr hα, Real.sqrt β, Real.sqrt_pos.mpr hβ, fun x ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbds () (WithLp.toLp 2 x)
  rw [Matrix.toQuadraticForm'_apply] at hlo hhi
  have hlo' : Real.sqrt (α * ‖WithLp.toLp 2 x‖ ^ 2) ≤ steinInnerNorm P x :=
    Real.sqrt_le_sqrt hlo
  have hhi' : steinInnerNorm P x ≤ Real.sqrt (β * ‖WithLp.toLp 2 x‖ ^ 2) :=
    Real.sqrt_le_sqrt hhi
  rw [Real.sqrt_mul hα.le, Real.sqrt_sq (norm_nonneg _)] at hlo'
  rw [Real.sqrt_mul hβ.le, Real.sqrt_sq (norm_nonneg _)] at hhi'
  exact ⟨hlo', hhi'⟩

/-- Equivalence of `steinInnerNorm P` with the supremum norm `‖x‖` on `ι → ℝ` for any
positive-definite matrix `P`. -/
theorem exists_steinInnerNorm_equiv_norm {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : ι → ℝ,
      c₁ * ‖x‖ ≤ steinInnerNorm P x ∧ steinInnerNorm P x ≤ c₂ * ‖x‖ := by
  obtain ⟨e₁, he₁, e₂, he₂, hequiv⟩ := exists_steinInnerNorm_equiv_euclidean hP
  let k : ℝ := Real.sqrt ((Fintype.card ι : ℝ) + 1)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by positivity)
  refine ⟨e₁, he₁, e₂ * k, mul_pos he₂ hk_pos, fun x ↦ ?_⟩
  have hnorm_le_l2 : ‖x‖ ≤ ‖WithLp.toLp 2 x‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    simpa using PiLp.norm_apply_le (WithLp.toLp 2 x) i
  have hl2_le_norm : ‖WithLp.toLp 2 x‖ ≤ k * ‖x‖ := by
    have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (k * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ) + 1)]
      calc ∑ i : ι, (x i) ^ 2
          ≤ ∑ _i : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hxi : |x i| ≤ ‖x‖ := by
              simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
            have := sq_le_sq' (by linarith [abs_nonneg (x i)]) hxi
            simpa [sq_abs] using this
        _ = (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by simp
        _ ≤ ((Fintype.card ι : ℝ) + 1) * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
    exact le_of_sq_le_sq hsq (mul_nonneg hk_pos.le (norm_nonneg x))
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hnorm_le_l2 he₁.le).trans (hequiv x).1
  · exact (hequiv x).2.trans
      ((mul_le_mul_of_nonneg_left hl2_le_norm he₂.le).trans_eq (mul_assoc _ _ _).symm)

/-! #### Ellipsoidal balls for `steinInnerNorm` -/

/-- Open ellipsoid `{x | steinInnerNorm P (x - x₀) < δ}` centered at `x₀` of radius `δ`. -/
@[expose]
def steinInnerBall (P : Matrix ι ι ℝ) (x₀ : ι → ℝ) (δ : ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | steinInnerNorm P (x - x₀) < δ}

/-- Definitional unfolding of `Matrix.steinInnerBall`. -/
theorem steinInnerBall_def (P : Matrix ι ι ℝ) (x₀ : ι → ℝ) (δ : ℝ) :
    steinInnerBall P x₀ δ = {x : ι → ℝ | steinInnerNorm P (x - x₀) < δ} := rfl

/-- Membership characterization for `Matrix.steinInnerBall`. -/
@[simp, grind =]
theorem mem_steinInnerBall {P : Matrix ι ι ℝ} {x₀ x : ι → ℝ} {δ : ℝ} :
    x ∈ steinInnerBall P x₀ δ ↔ steinInnerNorm P (x - x₀) < δ := Iff.rfl

/-- Closed ellipsoid `{x | steinInnerNorm P (x - x₀) ≤ δ}` centered at `x₀` of radius `δ`. -/
@[expose]
def steinInnerClosedBall (P : Matrix ι ι ℝ) (x₀ : ι → ℝ) (δ : ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | steinInnerNorm P (x - x₀) ≤ δ}

/-- Definitional unfolding of `Matrix.steinInnerClosedBall`. -/
theorem steinInnerClosedBall_def (P : Matrix ι ι ℝ) (x₀ : ι → ℝ) (δ : ℝ) :
    steinInnerClosedBall P x₀ δ = {x : ι → ℝ | steinInnerNorm P (x - x₀) ≤ δ} := rfl

/-- Membership characterization for `Matrix.steinInnerClosedBall`. -/
@[simp, grind =]
theorem mem_steinInnerClosedBall {P : Matrix ι ι ℝ} {x₀ x : ι → ℝ} {δ : ℝ} :
    x ∈ steinInnerClosedBall P x₀ δ ↔ steinInnerNorm P (x - x₀) ≤ δ := Iff.rfl

/-- Every open Stein ellipsoid `steinInnerBall P x₀ δ` is open. -/
theorem isOpen_steinInnerBall (P : Matrix ι ι ℝ) (x₀ : ι → ℝ) (δ : ℝ) :
    IsOpen (steinInnerBall P x₀ δ) :=
  isOpen_lt ((continuous_steinInnerNorm P).comp (continuous_id.sub continuous_const))
    continuous_const

/-- Every closed Stein ellipsoid `steinInnerClosedBall P x₀ δ` is closed. -/
theorem isClosed_steinInnerClosedBall (P : Matrix ι ι ℝ) (x₀ : ι → ℝ) (δ : ℝ) :
    IsClosed (steinInnerClosedBall P x₀ δ) :=
  isClosed_le ((continuous_steinInnerNorm P).comp (continuous_id.sub continuous_const))
    continuous_const

/-- For positive-definite `P`, every closed Stein ellipsoid `steinInnerClosedBall P x₀ δ` is
compact. -/
theorem isCompact_steinInnerClosedBall {P : Matrix ι ι ℝ} (hP : P.PosDef) (x₀ : ι → ℝ) (δ : ℝ) :
    IsCompact (steinInnerClosedBall P x₀ δ) := by
  obtain ⟨c₁, hc₁, _, _, hequiv⟩ := exists_steinInnerNorm_equiv_norm hP
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_steinInnerClosedBall P x₀ δ) ?_
  refine (Metric.isBounded_closedBall (x := x₀) (r := δ / c₁)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  rw [mem_steinInnerClosedBall] at hx
  exact (le_div_iff₀ hc₁).mpr ((mul_comm _ _).trans_le ((hequiv (x - x₀)).1.trans hx))

/-- For positive-semidefinite `P`, every open Stein ellipsoid `steinInnerBall P x₀ δ` is convex. -/
theorem convex_steinInnerBall {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (x₀ : ι → ℝ) (δ : ℝ) :
    Convex ℝ (steinInnerBall P x₀ δ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_steinInnerBall] at hx hy ⊢
  have hdecomp : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hdecomp]
  calc steinInnerNorm P (a • (x - x₀) + b • (y - x₀))
      ≤ steinInnerNorm P (a • (x - x₀)) + steinInnerNorm P (b • (y - x₀)) :=
        steinInnerNorm_add_le hP _ _
    _ = a * steinInnerNorm P (x - x₀) + b * steinInnerNorm P (y - x₀) := by
        rw [steinInnerNorm_smul, steinInnerNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * δ + b * δ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha_pos)
            (mul_le_mul_of_nonneg_left hy.le hb)
    _ = δ := by rw [← add_mul, hab, one_mul]

/-- For positive-semidefinite `P`, every closed Stein ellipsoid `steinInnerClosedBall P x₀ δ` is
convex. -/
theorem convex_steinInnerClosedBall {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (x₀ : ι → ℝ) (δ : ℝ) :
    Convex ℝ (steinInnerClosedBall P x₀ δ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_steinInnerClosedBall] at hx hy ⊢
  have hdecomp : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hdecomp]
  calc steinInnerNorm P (a • (x - x₀) + b • (y - x₀))
      ≤ steinInnerNorm P (a • (x - x₀)) + steinInnerNorm P (b • (y - x₀)) :=
        steinInnerNorm_add_le hP _ _
    _ = a * steinInnerNorm P (x - x₀) + b * steinInnerNorm P (y - x₀) := by
        rw [steinInnerNorm_smul, steinInnerNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * δ + b * δ := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = δ := by rw [← add_mul, hab, one_mul]

/-- For `δ > 0`, the topological interior of the closed Stein ellipsoid
`steinInnerClosedBall P x₀ δ` is precisely the open Stein ellipsoid `steinInnerBall P x₀ δ`. -/
theorem interior_steinInnerClosedBall (P : Matrix ι ι ℝ) (x₀ : ι → ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    interior (steinInnerClosedBall P x₀ δ) = steinInnerBall P x₀ δ := by
  refine subset_antisymm ?_
    (interior_maximal
      (fun x hx ↦ mem_steinInnerClosedBall.mpr (le_of_lt (mem_steinInnerBall.mp hx)))
      (isOpen_steinInnerBall P x₀ δ))
  intro x hx
  have hxle : steinInnerNorm P (x - x₀) ≤ δ := interior_subset hx
  rw [mem_steinInnerBall]
  refine lt_of_le_of_ne hxle fun heq ↦ ?_
  have hnhds : steinInnerClosedBall P x₀ δ ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hsub_ne : x - x₀ ≠ 0 := by
    intro h0
    rw [h0, steinInnerNorm_zero] at heq
    exact hδ.ne heq
  have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr hsub_ne
  let t : ℝ := r / (2 * ‖x - x₀‖)
  have ht_pos : 0 < t := div_pos hr_pos (by positivity)
  let y : ι → ℝ := x + t • (x - x₀)
  have hy_dist : dist y x < r := by
    rw [dist_eq_norm, show y - x = t • (x - x₀) by simp [y], norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hcalc : t * ‖x - x₀‖ = r / 2 := by dsimp only [t]; field_simp [hnorm_pos.ne']
    linarith
  have hy_mem : y ∈ steinInnerClosedBall P x₀ δ := hball hy_dist
  rw [mem_steinInnerClosedBall] at hy_mem
  have hy_sub : y - x₀ = (1 + t) • (x - x₀) := by
    simp only [y, add_smul, one_smul]
    abel
  rw [hy_sub, steinInnerNorm_smul, abs_of_pos (by linarith), heq] at hy_mem
  nlinarith

/-! #### Stein contraction for Schur-stable matrices -/

/-- **Stein contraction theorem**: if `A : Matrix ι ι ℝ` is Schur stable and `P := steinSeries A 1`,
then `A` is a strict contraction in `steinInnerNorm P`, with some factor `θ ∈ (0, 1)`. -/
theorem IsSchurStable.exists_steinInnerNorm_contraction [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSchurStable) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ι → ℝ,
      steinInnerNorm (steinSeries A 1) (A *ᵥ x) ≤ θ * steinInnerNorm (steinSeries A 1) x := by
  let P : Matrix ι ι ℝ := steinSeries A 1
  have hP_posDef : P.PosDef := hA.posDef_steinSeries Matrix.PosDef.one
  have hP_stein : steinLinearMap A P = 1 := hA.steinLinearMap_steinSeries 1
  let c₂ : ℝ := 2 + ∑ i : ι, ∑ j : ι, |P i j|
  have hc₂_ge_two : 2 ≤ c₂ := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hc₂_pos : 0 < c₂ := by linarith
  let q : ℝ := 1 - 1 / c₂
  have hq_pos : 0 < q := by
    have : 1 / c₂ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hc₂_pos zero_lt_two]
      linarith
    dsimp only [q]
    linarith
  have hq_lt_one : q < 1 := by
    dsimp only [q]
    linarith [div_pos zero_lt_one hc₂_pos]
  let θ : ℝ := Real.sqrt q
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hq_pos, (Real.sqrt_lt_sqrt hq_pos.le hq_lt_one).trans_eq Real.sqrt_one⟩
  refine ⟨θ, hθ_mem, fun x ↦ ?_⟩
  have hpi_le_dot : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
    have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (x j)
    have hle : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (by simpa [dotProduct, sq] using
          Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i))
    calc ‖x‖ ^ 2 ≤ Real.sqrt (x ⬝ᵥ x) ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hle
      _ = x ⬝ᵥ x := Real.sq_sqrt hnn
  have hquad_le : x ⬝ᵥ (P *ᵥ x) ≤ c₂ * (x ⬝ᵥ x) := by
    have hsum : x ⬝ᵥ (P *ᵥ x) ≤ (∑ i : ι, ∑ j : ι, |P i j|) * ‖x‖ ^ 2 := by
      simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hxi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
      have hxj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
      calc x i * (P i j * x j)
          ≤ |x i * (P i j * x j)| := le_abs_self _
        _ = |P i j| * (|x i| * |x j|) := by rw [abs_mul, abs_mul]; ring
        _ ≤ |P i j| * (‖x‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hxi hxj (abs_nonneg _) (norm_nonneg x)) (abs_nonneg _)
        _ = |P i j| * ‖x‖ ^ 2 := by ring
    have hsum_nn : 0 ≤ ∑ i : ι, ∑ j : ι, |P i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc x ⬝ᵥ (P *ᵥ x)
        ≤ (∑ i : ι, ∑ j : ι, |P i j|) * ‖x‖ ^ 2 := hsum
      _ ≤ c₂ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [c₂]; linarith) (sq_nonneg _)
      _ ≤ c₂ * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left hpi_le_dot hc₂_pos.le
  have hstein_step : (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) = x ⬝ᵥ (P *ᵥ x) - x ⬝ᵥ x := by
    have hst := dotProduct_steinLinearMap_mulVec A P x
    rw [hP_stein, one_mulVec] at hst
    linarith
  have hdiv : (1 / c₂) * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ x := by
    have hmul := mul_le_mul_of_nonneg_left hquad_le (div_nonneg zero_le_one hc₂_pos.le)
    have hcancel : (1 / c₂) * (c₂ * (x ⬝ᵥ x)) = x ⬝ᵥ x := by field_simp [hc₂_pos.ne']
    rwa [hcancel] at hmul
  have hstep_le : (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) ≤ q * (x ⬝ᵥ (P *ᵥ x)) := by
    dsimp only [q]; linarith
  have hsqrt := Real.sqrt_le_sqrt hstep_le
  rw [Real.sqrt_mul hq_pos.le] at hsqrt
  exact hsqrt

/-! #### Stein induced operator norm -/

/-- Operator norm of `B : Matrix ι ι ℝ` induced by `steinInnerNorm P`:
$\|B\|_P = \sup \{ \|B x\|_P : \|x\|_P \le 1 \}$. -/
@[expose]
noncomputable def steinOpNorm (P B : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun x : ι → ℝ ↦ steinInnerNorm P (B *ᵥ x)) '' steinInnerClosedBall P 0 1)

/-- Definitional unfolding of `Matrix.steinOpNorm`. -/
theorem steinOpNorm_def (P B : Matrix ι ι ℝ) :
    steinOpNorm P B =
      sSup ((fun x : ι → ℝ ↦ steinInnerNorm P (B *ᵥ x)) '' steinInnerClosedBall P 0 1) := rfl

private lemma steinOpNorm_image_nonempty (P B : Matrix ι ι ℝ) :
    ((fun x : ι → ℝ ↦ steinInnerNorm P (B *ᵥ x)) '' steinInnerClosedBall P 0 1).Nonempty :=
  ⟨0, 0, by simp [mem_steinInnerClosedBall], by simp⟩

private lemma steinOpNorm_image_bddAbove {P : Matrix ι ι ℝ} (hP : P.PosDef) (B : Matrix ι ι ℝ) :
    BddAbove ((fun x : ι → ℝ ↦ steinInnerNorm P (B *ᵥ x)) '' steinInnerClosedBall P 0 1) := by
  have hcomp : IsCompact
      ((fun x : ι → ℝ ↦ steinInnerNorm P (B *ᵥ x)) '' steinInnerClosedBall P 0 1) :=
    (isCompact_steinInnerClosedBall hP 0 1).image
      ((continuous_steinInnerNorm P).comp
        (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin B)))
  exact hcomp.bddAbove

/-- `steinOpNorm P B` is always nonnegative. -/
theorem steinOpNorm_nonneg (P B : Matrix ι ι ℝ) :
    0 ≤ steinOpNorm P B := by
  rw [steinOpNorm_def]
  exact Real.sSup_nonneg fun r ⟨x, _, hx⟩ ↦ hx ▸ steinInnerNorm_nonneg P (B *ᵥ x)

/-- `steinOpNorm P 0 = 0`. -/
@[simp, grind =]
theorem steinOpNorm_zero (P : Matrix ι ι ℝ) :
    steinOpNorm P 0 = 0 := by
  rw [steinOpNorm_def]
  have himg : ((fun x : ι → ℝ ↦ steinInnerNorm P ((0 : Matrix ι ι ℝ) *ᵥ x)) ''
      steinInnerClosedBall P 0 1) = {0} := by
    ext r
    simp only [Set.mem_image, zero_mulVec, steinInnerNorm_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, by simp, hr.symm⟩⟩
  rw [himg, csSup_singleton]

/-- `steinOpNorm P` is even: `steinOpNorm P (-B) = steinOpNorm P B`. -/
@[simp, grind =]
theorem steinOpNorm_neg (P B : Matrix ι ι ℝ) :
    steinOpNorm P (-B) = steinOpNorm P B := by
  simp only [steinOpNorm_def, neg_mulVec, steinInnerNorm_neg]

/-- Fundamental operator-norm inequality: `steinInnerNorm P (B *ᵥ x) ≤ steinOpNorm P B *
steinInnerNorm P x` for positive-definite `P`. -/
theorem steinInnerNorm_mulVec_le {P : Matrix ι ι ℝ} (hP : P.PosDef) (B : Matrix ι ι ℝ)
    (x : ι → ℝ) :
    steinInnerNorm P (B *ᵥ x) ≤ steinOpNorm P B * steinInnerNorm P x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : 0 < steinInnerNorm P x := steinInnerNorm_pos_of_ne_zero hP hx
    let u : ι → ℝ := (steinInnerNorm P x)⁻¹ • x
    have hu_norm : steinInnerNorm P u = 1 := by
      rw [steinInnerNorm_smul, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
    have hu_mem : u ∈ steinInnerClosedBall P 0 1 := by
      simp [mem_steinInnerClosedBall, hu_norm]
    have hle : steinInnerNorm P (B *ᵥ u) ≤ steinOpNorm P B :=
      le_csSup (steinOpNorm_image_bddAbove hP B) ⟨u, hu_mem, rfl⟩
    have hmul := mul_le_mul_of_nonneg_right hle hnx.le
    have hlhs : steinInnerNorm P (B *ᵥ u) * steinInnerNorm P x = steinInnerNorm P (B *ᵥ x) := by
      dsimp only [u]
      rw [mulVec_smul, steinInnerNorm_smul, abs_of_pos (inv_pos.mpr hnx), mul_right_comm,
        inv_mul_cancel₀ hnx.ne', one_mul]
    rwa [hlhs] at hmul

/-- Upper bound criterion for `steinOpNorm P B`: any nonnegative `C` bounding
`steinInnerNorm P (B *ᵥ x) ≤ C * steinInnerNorm P x` for all `x` satisfies `steinOpNorm P B ≤ C`. -/
theorem steinOpNorm_le_of_forall {P B : Matrix ι ι ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ x : ι → ℝ, steinInnerNorm P (B *ᵥ x) ≤ C * steinInnerNorm P x) :
    steinOpNorm P B ≤ C := by
  rw [steinOpNorm_def]
  refine csSup_le (steinOpNorm_image_nonempty P B) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_steinInnerClosedBall, sub_zero] at hx
  exact (hbound x).trans (by nlinarith)

/-- Equivalence characterizing `steinOpNorm P B ≤ C` for positive-definite `P` and `0 ≤ C`. -/
theorem steinOpNorm_le_iff {P : Matrix ι ι ℝ} (hP : P.PosDef) {B : Matrix ι ι ℝ} {C : ℝ}
    (hC : 0 ≤ C) :
    steinOpNorm P B ≤ C ↔ ∀ x : ι → ℝ, steinInnerNorm P (B *ᵥ x) ≤ C * steinInnerNorm P x :=
  ⟨fun h x ↦ (steinInnerNorm_mulVec_le hP B x).trans
      (mul_le_mul_of_nonneg_right h (steinInnerNorm_nonneg P x)),
    steinOpNorm_le_of_forall hC⟩

/-- Triangle inequality for `steinOpNorm P` when `P` is positive definite. -/
theorem steinOpNorm_add_le {P : Matrix ι ι ℝ} (hP : P.PosDef) (B₁ B₂ : Matrix ι ι ℝ) :
    steinOpNorm P (B₁ + B₂) ≤ steinOpNorm P B₁ + steinOpNorm P B₂ := by
  refine steinOpNorm_le_of_forall
    (add_nonneg (steinOpNorm_nonneg P B₁) (steinOpNorm_nonneg P B₂)) fun x ↦ ?_
  rw [add_mulVec, add_mul]
  exact (steinInnerNorm_add_le hP.posSemidef _ _).trans
    (add_le_add (steinInnerNorm_mulVec_le hP B₁ x) (steinInnerNorm_mulVec_le hP B₂ x))

/-- Absolute homogeneity of `steinOpNorm P` when `P` is positive definite. -/
theorem steinOpNorm_smul {P : Matrix ι ι ℝ} (hP : P.PosDef) (c : ℝ) (B : Matrix ι ι ℝ) :
    steinOpNorm P (c • B) = |c| * steinOpNorm P B := by
  refine le_antisymm ?_ ?_
  · refine steinOpNorm_le_of_forall (mul_nonneg (abs_nonneg c) (steinOpNorm_nonneg P B)) fun x ↦ ?_
    rw [smul_mulVec, steinInnerNorm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (steinInnerNorm_mulVec_le hP B x) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hinv : steinOpNorm P B ≤ |c|⁻¹ * steinOpNorm P (c • B) := by
        refine steinOpNorm_le_of_forall
          (mul_nonneg (inv_nonneg.mpr (abs_nonneg c)) (steinOpNorm_nonneg P (c • B))) fun x ↦ ?_
        have h1 := steinInnerNorm_mulVec_le hP (c • B) x
        rw [smul_mulVec, steinInnerNorm_smul] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg c))
        rwa [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hc), one_mul, ← mul_assoc] at h2
      have hmul := mul_le_mul_of_nonneg_left hinv (abs_nonneg c)
      rwa [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul] at hmul

/-- Submultiplicativity of `steinOpNorm P` when `P` is positive definite. -/
theorem steinOpNorm_mul_le {P : Matrix ι ι ℝ} (hP : P.PosDef) (B₁ B₂ : Matrix ι ι ℝ) :
    steinOpNorm P (B₁ * B₂) ≤ steinOpNorm P B₁ * steinOpNorm P B₂ := by
  refine steinOpNorm_le_of_forall
    (mul_nonneg (steinOpNorm_nonneg P B₁) (steinOpNorm_nonneg P B₂)) fun x ↦ ?_
  rw [← mulVec_mulVec, mul_assoc]
  exact (steinInnerNorm_mulVec_le hP B₁ (B₂ *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (steinInnerNorm_mulVec_le hP B₂ x) (steinOpNorm_nonneg P B₁))

/-- `steinOpNorm P 1 ≤ 1` for every matrix `P`. -/
theorem steinOpNorm_one_le [DecidableEq ι] (P : Matrix ι ι ℝ) :
    steinOpNorm P (1 : Matrix ι ι ℝ) ≤ 1 :=
  steinOpNorm_le_of_forall zero_le_one fun x ↦ by simp

/-- On a nonempty finite index type, `steinOpNorm P 1 = 1` for positive-definite `P`. -/
theorem steinOpNorm_one [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    steinOpNorm P (1 : Matrix ι ι ℝ) = 1 := by
  refine le_antisymm (steinOpNorm_one_le P) ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : ι → ℝ := Pi.single i₀ 1
  have he_ne : e ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e] using congr_fun h0 i₀)
  have hne : 0 < steinInnerNorm P e := steinInnerNorm_pos_of_ne_zero hP he_ne
  have h1 := steinInnerNorm_mulVec_le hP (1 : Matrix ι ι ℝ) e
  rw [one_mulVec] at h1
  exact (le_mul_iff_one_le_left hne).mp (by simpa [mul_comm] using h1)

/-- Power submultiplicativity `steinOpNorm P (B ^ n) ≤ steinOpNorm P B ^ n` for positive-definite
`P`. -/
theorem steinOpNorm_pow_le [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (B : Matrix ι ι ℝ) (n : ℕ) :
    steinOpNorm P (B ^ n) ≤ steinOpNorm P B ^ n := by
  induction n with
  | zero => simpa using steinOpNorm_one_le P
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (steinOpNorm_mul_le hP B (B ^ n)).trans
      (mul_le_mul_of_nonneg_left ih (steinOpNorm_nonneg P B))

/-- Definiteness of `steinOpNorm P` for positive-definite `P`. -/
theorem steinOpNorm_eq_zero_iff {P : Matrix ι ι ℝ} (hP : P.PosDef) {B : Matrix ι ι ℝ} :
    steinOpNorm P B = 0 ↔ B = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, steinOpNorm_zero]⟩
  ext i j
  have hle := steinInnerNorm_mulVec_le hP B (Pi.single j 1)
  rw [h, zero_mul] at hle
  have hzero : steinInnerNorm P (B *ᵥ Pi.single j 1) = 0 :=
    le_antisymm hle (steinInnerNorm_nonneg P _)
  have hcol : B *ᵥ Pi.single j 1 = 0 := (steinInnerNorm_eq_zero_iff hP).mp hzero
  simpa using congr_fun hcol i

/-- Equivalence of `steinOpNorm P` with the canonical operator norm
`‖(Matrix.mulVecLin B).toContinuousLinearMap‖` on `ι → ℝ` for positive-definite `P`. -/
theorem exists_steinOpNorm_equiv_opNorm {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ B : Matrix ι ι ℝ,
      C₁ * ‖(Matrix.mulVecLin B).toContinuousLinearMap‖ ≤ steinOpNorm P B ∧
        steinOpNorm P B ≤ C₂ * ‖(Matrix.mulVecLin B).toContinuousLinearMap‖ := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hequiv⟩ := exists_steinInnerNorm_equiv_norm hP
  refine ⟨c₁ / c₂, div_pos hc₁ hc₂, c₂ / c₁, div_pos hc₂ hc₁, fun B ↦ ⟨?_, ?_⟩⟩
  · have hop : ‖(Matrix.mulVecLin B).toContinuousLinearMap‖ ≤ (c₂ / c₁) * steinOpNorm P B := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (div_nonneg hc₂.le hc₁.le) (steinOpNorm_nonneg P B)) fun x ↦ ?_
      have h1 : c₁ * ‖B *ᵥ x‖ ≤ steinOpNorm P B * (c₂ * ‖x‖) :=
        (hequiv (B *ᵥ x)).1.trans ((steinInnerNorm_mulVec_le hP B x).trans
          (mul_le_mul_of_nonneg_left (hequiv x).2 (steinOpNorm_nonneg P B)))
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁.le)
      have hlhs : c₁⁻¹ * (c₁ * ‖B *ᵥ x‖) = ‖B *ᵥ x‖ := by field_simp [hc₁.ne']
      have hrhs : c₁⁻¹ * (steinOpNorm P B * (c₂ * ‖x‖)) = (c₂ / c₁) * steinOpNorm P B * ‖x‖ := by
        field_simp [hc₁.ne']
      simpa [hlhs, hrhs] using h2
    have hmul := mul_le_mul_of_nonneg_left hop (div_nonneg hc₁.le hc₂.le)
    have hcancel : (c₁ / c₂) * ((c₂ / c₁) * steinOpNorm P B) = steinOpNorm P B := by
      field_simp [hc₁.ne', hc₂.ne']
    rwa [hcancel] at hmul
  · refine steinOpNorm_le_of_forall (mul_nonneg (div_nonneg hc₂.le hc₁.le) (norm_nonneg _))
      fun x ↦ ?_
    have h1 :
        steinInnerNorm P (B *ᵥ x) ≤ c₂ * (‖(Matrix.mulVecLin B).toContinuousLinearMap‖ * ‖x‖) :=
      (hequiv (B *ᵥ x)).2.trans (mul_le_mul_of_nonneg_left
        ((Matrix.mulVecLin B).toContinuousLinearMap.le_opNorm x) hc₂.le)
    have h2 : ‖x‖ ≤ c₁⁻¹ * steinInnerNorm P x := by
      have := mul_le_mul_of_nonneg_left (hequiv x).1 (inv_nonneg.mpr hc₁.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul] at this
    calc steinInnerNorm P (B *ᵥ x)
        ≤ c₂ * (‖(Matrix.mulVecLin B).toContinuousLinearMap‖ * ‖x‖) := h1
      _ ≤ c₂ * (‖(Matrix.mulVecLin B).toContinuousLinearMap‖ * (c₁⁻¹ * steinInnerNorm P x)) := by
          gcongr
      _ = (c₂ / c₁) * ‖(Matrix.mulVecLin B).toContinuousLinearMap‖ * steinInnerNorm P x := by
          field_simp [hc₁.ne']

/-- Continuity of `B ↦ steinOpNorm P B` for positive-definite `P`. -/
theorem continuous_steinOpNorm {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    Continuous (steinOpNorm P) := by
  obtain ⟨_, _, C₂, hC₂, hequiv⟩ := exists_steinOpNorm_equiv_opNorm hP
  let φ : Matrix ι ι ℝ →ₗ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    { toFun := fun B ↦ (Matrix.mulVecLin B).toContinuousLinearMap
      map_add' := fun B₁ B₂ ↦ by ext x i; simp
      map_smul' := fun c B ↦ by ext x i; simp }
  have hφ_cont : Continuous φ := LinearMap.continuous_of_finiteDimensional φ
  refine continuous_iff_continuousAt.mpr fun B₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hpre : {B : Matrix ι ι ℝ | dist (φ B) (φ B₀) < ε / C₂} ∈ 𝓝 B₀ :=
    (isOpen_lt (hφ_cont.dist continuous_const) continuous_const).mem_nhds
      (by simp [div_pos hε hC₂])
  filter_upwards [hpre] with B hB
  rw [Real.dist_eq]
  have h1 : steinOpNorm P B - steinOpNorm P B₀ ≤ steinOpNorm P (B - B₀) := by
    have := steinOpNorm_add_le hP B₀ (B - B₀)
    rw [add_sub_cancel] at this
    linarith
  have h2 : steinOpNorm P B₀ - steinOpNorm P B ≤ steinOpNorm P (B - B₀) := by
    have := steinOpNorm_add_le hP B (B₀ - B)
    rw [add_sub_cancel, ← neg_sub B B₀, steinOpNorm_neg] at this
    linarith
  have habs : |steinOpNorm P B - steinOpNorm P B₀| ≤ steinOpNorm P (B - B₀) :=
    abs_le.mpr ⟨by linarith, h1⟩
  have hφ_sub : φ (B - B₀) = φ B - φ B₀ := map_sub φ B B₀
  calc |steinOpNorm P B - steinOpNorm P B₀|
      ≤ steinOpNorm P (B - B₀) := habs
    _ ≤ C₂ * ‖φ (B - B₀)‖ := (hequiv (B - B₀)).2
    _ = C₂ * dist (φ B) (φ B₀) := by rw [hφ_sub, dist_eq_norm]
    _ < C₂ * (ε / C₂) := mul_lt_mul_of_pos_left hB hC₂
    _ = ε := mul_div_cancel₀ ε hC₂.ne'

/-- For any Schur-stable real matrix `A`, the Stein induced operator norm of `A` with respect to
`steinSeries A 1` is strictly less than `1`. -/
theorem IsSchurStable.steinOpNorm_lt_one [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSchurStable) :
    steinOpNorm (steinSeries A 1) A < 1 := by
  obtain ⟨θ, hθ, hbound⟩ := hA.exists_steinInnerNorm_contraction
  exact (steinOpNorm_le_of_forall hθ.1.le hbound).trans_lt hθ.2

/-- Positive Stein operator-norm contraction witness on `Fin 2`: the Schur-stable scalar matrix
`(1 / 2 : ℝ) • 1` has Stein operator norm strictly less than `1`. -/
theorem steinOpNorm_half_one_finTwo_lt_one :
    steinOpNorm (steinSeries ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1)
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) < 1 :=
  (isSchurStable_smul_one (n := Fin 2) (by norm_num)).steinOpNorm_lt_one

end SteinInnerNorm

end Matrix
