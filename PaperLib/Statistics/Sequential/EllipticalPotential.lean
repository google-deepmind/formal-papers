module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Ridge Design Precision Matrices and the Elliptical Potential Lemma

This module formalizes the sequential ridge precision update and the classical elliptical potential
lemma (Abbasi-Yadkori, Pál, and Szepesvári 2011, Lemma 11; Lattimore and Szepesvári 2020,
Lemma 19.4) over finite-dimensional real Euclidean spaces `EuclideanSpace ℝ ι`:

1. **Sequential ridge design precision and elliptical variance**:
   `ProbabilityTheory.ridgeDesignPrecision` defines
   $V_t = \eta I + \sigma^{-2} \sum_{s = 0}^{t - 1} x_s x_s^\top$ and
   `ProbabilityTheory.ellipticalVariance` defines the predictive variance $y^\top V_t^{-1} y$,
   establishing symmetry, positive definiteness for $\eta > 0$, nonnegativity, and the rank-one
   matrix determinant identity $\det(V_{t + 1}) = \det(V_t) (1 + s_t^2(x_t) / \sigma^2)$.
2. **Elliptical potential and log-determinant information gain bounds**:
   the elementary inequality $\min(1, u) \le 2 \log(1 + u)$ for $u \ge 0$, the AM-GM
   determinant-trace bound $\log(\det(V_T) / \det(V_0)) \le d \log(1 + T B^2 / (\eta \sigma^2 d))$
   for feature vectors with $\|x_t\|_2 \le B$, and the elliptical potential inequality
   $\sum_{t = 0}^{T - 1} \min(1, s_t^2(x_t) / \sigma^2) \le 2 d \log(1 + T B^2 / (\eta \sigma^2 d))$
   together with its unit-ball specialization ($B = 1$).
3. **Non-vacuity and sharpness witnesses on `Fin 2`**:
   a concrete non-orthogonal feature sequence witnessing strict inequality and positive potential,
   failure of positive definiteness at $\eta = 0$, and failure of the potential bound when the
   feature norm bound $B$ is dropped.

## Main declarations

- `ProbabilityTheory.ridgeDesignPrecision`, `ProbabilityTheory.ellipticalVariance`,
  `ProbabilityTheory.ellipticalPotentialSum`, `ProbabilityTheory.ellipticalInformationGain`.
- `ProbabilityTheory.ridgeDesignPrecision_posDef`, `ProbabilityTheory.ellipticalVariance_nonneg`,
  `ProbabilityTheory.det_ridgeDesignPrecision_succ`.
- `ProbabilityTheory.min_one_le_two_mul_log_one_add`,
  `ProbabilityTheory.log_det_ridgeDesignPrecision_le`,
  `ProbabilityTheory.sum_min_one_ellipticalVariance_le`,
  `ProbabilityTheory.sum_min_one_ellipticalVariance_le_of_norm_le_one`.
- `ProbabilityTheory.exists_ellipticalPotential_nontrivial_witness`,
  `ProbabilityTheory.exists_not_posDef_ridgeDesignPrecision_zero_reg`,
  `ProbabilityTheory.exists_ellipticalPotential_norm_bound_sharp`.

## Source correspondence

- Reference: Y. Abbasi-Yadkori, D. Pál, and Cs. Szepesvári (2011), *Improved Algorithms for
  Linear Stochastic Bandits*, Adv. Neural Inf. Process. Syst. 24, Lemma 11; T. Lattimore and
  Cs. Szepesvári (2020), *Bandit Algorithms*, Cambridge University Press, Lemma 19.4.

## References

* Ian Osband, *Delightful Exploration*, arXiv:2605.13287 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix Real
open scoped BigOperators MatrixOrder

namespace ProbabilityTheory

section Definitions

section Precision

variable {ι : Type*} [DecidableEq ι]

/-- Sequential ridge precision matrix $V_t = \eta I + \sigma^{-2} \sum_{s=0}^{t-1} x_s x_s^\top$
for a sequence of feature vectors $x : \mathbb{N} \to \mathbb{R}^\iota$, prior precision
$\eta > 0$, and observation noise scale $\sigma$. -/
noncomputable def ridgeDesignPrecision (η σ : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    Matrix ι ι ℝ :=
  η • (1 : Matrix ι ι ℝ) +
    (σ⁻¹ ^ 2) • ∑ s ∈ Finset.range t, Matrix.vecMulVec (x s).ofLp (x s).ofLp

/-- Unfolding formula for `ProbabilityTheory.ridgeDesignPrecision`. -/
lemma ridgeDesignPrecision_def (η σ : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    ridgeDesignPrecision η σ x t =
      η • (1 : Matrix ι ι ℝ) +
        (σ⁻¹ ^ 2) • ∑ s ∈ Finset.range t, Matrix.vecMulVec (x s).ofLp (x s).ofLp :=
  rfl

/-- At $t = 0$, the ridge precision matrix equals $\eta I$. -/
@[simp, grind =]
lemma ridgeDesignPrecision_zero (η σ : ℝ) (x : ℕ → EuclideanSpace ℝ ι) :
    ridgeDesignPrecision η σ x 0 = η • (1 : Matrix ι ι ℝ) := by
  simp [ridgeDesignPrecision_def]

/-- One-step rank-one update of `ProbabilityTheory.ridgeDesignPrecision`. -/
lemma ridgeDesignPrecision_succ (η σ : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    ridgeDesignPrecision η σ x (t + 1) =
      ridgeDesignPrecision η σ x t +
        (σ⁻¹ ^ 2) • Matrix.vecMulVec (x t).ofLp (x t).ofLp := by
  simp only [ridgeDesignPrecision_def, Finset.sum_range_succ, smul_add]
  abel

end Precision

section Variance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Predictive posterior variance $y^\top V_t^{-1} y$ under `ridgeDesignPrecision η σ x t`. -/
noncomputable def ellipticalVariance (η σ : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  y.ofLp ⬝ᵥ ((ridgeDesignPrecision η σ x t)⁻¹ *ᵥ y.ofLp)

/-- Unfolding formula for `ProbabilityTheory.ellipticalVariance`. -/
lemma ellipticalVariance_def (η σ : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ)
    (y : EuclideanSpace ℝ ι) :
    ellipticalVariance η σ x t y = y.ofLp ⬝ᵥ ((ridgeDesignPrecision η σ x t)⁻¹ *ᵥ y.ofLp) :=
  rfl

/-- Truncated elliptical potential sum
$\sum_{t=0}^{T-1} \min(1, x_t^\top V_t^{-1} x_t / \sigma^2)$. -/
noncomputable def ellipticalPotentialSum (η σ : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, min 1 (ellipticalVariance η σ x t (x t) / σ ^ 2)

/-- Unfolding formula for `ProbabilityTheory.ellipticalPotentialSum`. -/
lemma ellipticalPotentialSum_def (η σ : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    ellipticalPotentialSum η σ x T =
      ∑ t ∈ Finset.range T, min 1 (ellipticalVariance η σ x t (x t) / σ ^ 2) :=
  rfl

/-- At horizon $T = 0$, `ProbabilityTheory.ellipticalPotentialSum` vanishes. -/
@[simp, grind =]
lemma ellipticalPotentialSum_zero (η σ : ℝ) (x : ℕ → EuclideanSpace ℝ ι) :
    ellipticalPotentialSum η σ x 0 = 0 := by
  simp [ellipticalPotentialSum_def]

end Variance

end Definitions

section InformationGain

/-- Linear Gaussian information gain upper bound
$\gamma_T = d \log(1 + T B^2 / (\eta \sigma^2 d))$, where $d = |\iota|$. -/
noncomputable def ellipticalInformationGain (ι : Type*) [Fintype ι]
    (η σ B : ℝ) (T : ℕ) : ℝ :=
  (Fintype.card ι : ℝ) *
    Real.log (1 + (T : ℝ) * B ^ 2 / (η * σ ^ 2 * (Fintype.card ι : ℝ)))

/-- Unfolding formula for `ProbabilityTheory.ellipticalInformationGain`. -/
lemma ellipticalInformationGain_def (ι : Type*) [Fintype ι] (η σ B : ℝ) (T : ℕ) :
    ellipticalInformationGain ι η σ B T =
      (Fintype.card ι : ℝ) *
        Real.log (1 + (T : ℝ) * B ^ 2 / (η * σ ^ 2 * (Fintype.card ι : ℝ))) :=
  rfl

/-- At $T = 0$, `ProbabilityTheory.ellipticalInformationGain` equals $0$. -/
@[simp, grind =]
lemma ellipticalInformationGain_zero (ι : Type*) [Fintype ι] (η σ B : ℝ) :
    ellipticalInformationGain ι η σ B 0 = 0 := by
  simp [ellipticalInformationGain_def]

end InformationGain

section MatrixUpdate

section SymmetryAndPosDef

variable {ι : Type*} [DecidableEq ι]

/-- Every `ridgeDesignPrecision` matrix is symmetric. -/
theorem ridgeDesignPrecision_isSymm (η σ : ℝ) (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    (ridgeDesignPrecision η σ x t).IsSymm := by
  rw [ridgeDesignPrecision_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 2
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- For $\eta > 0$, `ridgeDesignPrecision η σ x t` is positive definite for every step $t$. -/
theorem ridgeDesignPrecision_posDef [Finite ι] {η : ℝ} (hη : 0 < η) (σ : ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    (ridgeDesignPrecision η σ x t).PosDef := by
  rw [ridgeDesignPrecision_def]
  have h1 : (η • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hη
  have hgram :
      ((σ⁻¹ ^ 2) • ∑ s ∈ Finset.range t, Matrix.vecMulVec (x s).ofLp (x s).ofLp).PosSemidef := by
    refine Matrix.PosSemidef.smul ?_ (sq_nonneg _)
    induction t with
    | zero => simp [Matrix.PosSemidef.zero]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk : (Matrix.vecMulVec (x k).ofLp (x k).ofLp).PosSemidef := by
        simpa using Matrix.posSemidef_vecMulVec_self_star (x k).ofLp
      exact ih.add hk
  exact h1.add_posSemidef hgram

end SymmetryAndPosDef

section RankOneUpdate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For $\eta > 0$, the determinant of `ridgeDesignPrecision η σ x t` is strictly positive. -/
theorem det_ridgeDesignPrecision_pos {η : ℝ} (hη : 0 < η) (σ : ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    0 < (ridgeDesignPrecision η σ x t).det :=
  (ridgeDesignPrecision_posDef hη σ x t).det_pos

/-- For $\eta > 0$, `ellipticalVariance η σ x t y` is nonnegative for every vector $y$. -/
theorem ellipticalVariance_nonneg {η : ℝ} (hη : 0 < η) (σ : ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (y : EuclideanSpace ℝ ι) :
    0 ≤ ellipticalVariance η σ x t y :=
  (ridgeDesignPrecision_posDef hη σ x t).inv.posSemidef.dotProduct_mulVec_nonneg y.ofLp

/-- **Rank-one determinant update**: for $\eta > 0$,
$\det(V_{t+1}) = \det(V_t) \cdot (1 + s_t^2(x_t) / \sigma^2)$. -/
theorem det_ridgeDesignPrecision_succ {η : ℝ} (hη : 0 < η) (σ : ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    (ridgeDesignPrecision η σ x (t + 1)).det =
      (ridgeDesignPrecision η σ x t).det *
        (1 + ellipticalVariance η σ x t (x t) / σ ^ 2) := by
  have hunit : IsUnit (ridgeDesignPrecision η σ x t) :=
    (ridgeDesignPrecision_posDef hη σ x t).isUnit
  have hstep :
      ridgeDesignPrecision η σ x (t + 1) =
        ridgeDesignPrecision η σ x t +
          Matrix.vecMulVec (σ⁻¹ • (x t).ofLp) (σ⁻¹ • (x t).ofLp) := by
    rw [ridgeDesignPrecision_succ, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, sq]
  rw [hstep, Matrix.det_add_vecMulVec_eq_mul hunit]
  congr 1
  simp only [ellipticalVariance_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, div_eq_mul_inv]
  rw [sq, mul_inv]
  ring

end RankOneUpdate

end MatrixUpdate

section EllipticalPotentialBounds

/-- Elementary bound $\min(1, u) \le 2 \log(1 + u)$ for every $u \ge 0$. -/
theorem min_one_le_two_mul_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    min 1 u ≤ 2 * Real.log (1 + u) := by
  have hlog2 : 1 ≤ 2 * Real.log 2 := by
    have h4 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog4 : (1 : ℝ) < Real.log (2 ^ 2) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
    rw [Real.log_pow] at hlog4
    norm_num at hlog4
    linarith
  rcases le_or_gt 1 u with h1u | hu1
  · rw [min_eq_left h1u]
    exact hlog2.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by linarith)) zero_le_two)
  · rw [min_eq_right hu1.le]
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [← exp_natCast_mul]
        norm_num
        exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2)]
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 2 : ℝ))
      (sub_nonneg.mpr hu1.le) hu (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have hbound : Real.exp (u / 2) ≤ 1 + u := by
      have h1 : Real.exp (u * (1 / 2)) ≤ 1 - u + u * 2 :=
        hconv.trans (by nlinarith)
      simpa [div_eq_mul_inv] using h1.trans (by linarith)
    have hlog : u / 2 ≤ Real.log (1 + u) := by
      rw [← Real.log_exp (u / 2)]
      exact Real.log_le_log (Real.exp_pos _) hbound
    linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma trace_ridgeDesignPrecision_le (η σ B : ℝ)
    {x : ℕ → EuclideanSpace ℝ ι} {T : ℕ} (hx : ∀ s < T, ‖x s‖ ≤ B) :
    (ridgeDesignPrecision η σ x T).trace ≤
      η * (Fintype.card ι : ℝ) + (T : ℝ) * B ^ 2 / σ ^ 2 := by
  rw [ridgeDesignPrecision_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, smul_eq_mul]
  have hsum :
      ∑ s ∈ Finset.range T, (Matrix.vecMulVec (x s).ofLp (x s).ofLp).trace ≤
        (T : ℝ) * B ^ 2 := by
    calc
      ∑ s ∈ Finset.range T, (Matrix.vecMulVec (x s).ofLp (x s).ofLp).trace
          = ∑ s ∈ Finset.range T, ‖x s‖ ^ 2 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Matrix.trace_vecMulVec, PiLp.norm_sq_eq_of_L2]
        simp [dotProduct, Real.norm_eq_abs, sq]
      _ ≤ ∑ _s ∈ Finset.range T, B ^ 2 := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (hx s (Finset.mem_range.mp hs)) 2
      _ = (T : ℝ) * B ^ 2 := by simp
  have hscaled :
      (σ⁻¹ ^ 2) * ∑ s ∈ Finset.range T, (Matrix.vecMulVec (x s).ofLp (x s).ofLp).trace ≤
        (T : ℝ) * B ^ 2 / σ ^ 2 := by
    calc
      (σ⁻¹ ^ 2) * ∑ s ∈ Finset.range T, (Matrix.vecMulVec (x s).ofLp (x s).ofLp).trace
          ≤ (σ⁻¹ ^ 2) * ((T : ℝ) * B ^ 2) := mul_le_mul_of_nonneg_left hsum (sq_nonneg σ⁻¹)
      _ = (T : ℝ) * B ^ 2 / σ ^ 2 := by rw [inv_pow, inv_mul_eq_div]
  linarith

/-- **Log-determinant information gain bound**: for $\eta > 0$, $\sigma > 0$, and features
$\|x_t\|_2 \le B$ for $t < T$,
$\log(\det(V_T) / \det(V_0)) \le d \log(1 + T B^2 / (\eta \sigma^2 d))$. -/
theorem log_det_ridgeDesignPrecision_le {η σ B : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    {x : ℕ → EuclideanSpace ℝ ι} {T : ℕ} (hx : ∀ s < T, ‖x s‖ ≤ B) :
    Real.log ((ridgeDesignPrecision η σ x T).det / (ridgeDesignPrecision η σ x 0).det) ≤
      ellipticalInformationGain ι η σ B T := by
  rw [ellipticalInformationGain_def]
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hdetT : (ridgeDesignPrecision η σ x T).det = 1 := by simp
    simp [hdetT, Fintype.card_eq_zero]
  · set d := Fintype.card ι
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
    have hVT_psd : (ridgeDesignPrecision η σ x T).PosSemidef :=
      (ridgeDesignPrecision_posDef hη σ x T).posSemidef
    have hdet_amgm := hVT_psd.det_le_trace_div_card_pow
    have htr := trace_ridgeDesignPrecision_le η σ B hx
    have hdiv :
        (ridgeDesignPrecision η σ x T).trace / (d : ℝ) ≤
          η * (1 + (T : ℝ) * B ^ 2 / (η * σ ^ 2 * (d : ℝ))) := by
      rw [div_le_iff₀ hd_pos]
      have heq :
          η * (1 + (T : ℝ) * B ^ 2 / (η * σ ^ 2 * (d : ℝ))) * (d : ℝ) =
            η * (d : ℝ) + (T : ℝ) * B ^ 2 / σ ^ 2 := by
        field_simp
      linarith [htr, heq]
    have htr_nonneg : 0 ≤ (ridgeDesignPrecision η σ x T).trace / (d : ℝ) :=
      div_nonneg hVT_psd.trace_nonneg hd_pos.le
    have hpow :
        (ridgeDesignPrecision η σ x T).det ≤
          η ^ d * (1 + (T : ℝ) * B ^ 2 / (η * σ ^ 2 * (d : ℝ))) ^ d := by
      calc
        (ridgeDesignPrecision η σ x T).det
            ≤ ((ridgeDesignPrecision η σ x T).trace / (d : ℝ)) ^ d := hdet_amgm
        _ ≤ (η * (1 + (T : ℝ) * B ^ 2 / (η * σ ^ 2 * (d : ℝ)))) ^ d :=
          pow_le_pow_left₀ htr_nonneg hdiv d
        _ = η ^ d * (1 + (T : ℝ) * B ^ 2 / (η * σ ^ 2 * (d : ℝ))) ^ d := mul_pow _ _ _
    have hdet0 : (ridgeDesignPrecision η σ x 0).det = η ^ d := by
      simp [ridgeDesignPrecision_zero, d]
    have hdet0_pos : 0 < (ridgeDesignPrecision η σ x 0).det := by rw [hdet0]; positivity
    have hdetT_pos : 0 < (ridgeDesignPrecision η σ x T).det :=
      det_ridgeDesignPrecision_pos hη σ x T
    have hratio :
        (ridgeDesignPrecision η σ x T).det / (ridgeDesignPrecision η σ x 0).det ≤
          (1 + (T : ℝ) * B ^ 2 / (η * σ ^ 2 * (d : ℝ))) ^ d := by
      rw [div_le_iff₀ hdet0_pos, hdet0, mul_comm]
      exact hpow
    have hlog := Real.log_le_log (div_pos hdetT_pos hdet0_pos) hratio
    rwa [Real.log_pow] at hlog

/-- **Elliptical potential lemma** (Abbasi-Yadkori, Pál, and Szepesvári 2011, Lemma 11):
for $\eta > 0$, $\sigma > 0$, and features $\|x_t\|_2 \le B$ for $t < T$,
$\sum_{t=0}^{T-1} \min(1, x_t^\top V_t^{-1} x_t / \sigma^2) \le
2 d \log(1 + T B^2 / (\eta \sigma^2 d))$. -/
theorem sum_min_one_ellipticalVariance_le {η σ B : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    {x : ℕ → EuclideanSpace ℝ ι} {T : ℕ} (hx : ∀ t < T, ‖x t‖ ≤ B) :
    ellipticalPotentialSum η σ x T ≤ 2 * ellipticalInformationGain ι η σ B T := by
  rw [ellipticalPotentialSum_def]
  have hterm : ∀ t : ℕ,
      min 1 (ellipticalVariance η σ x t (x t) / σ ^ 2) ≤
        2 * (Real.log (ridgeDesignPrecision η σ x (t + 1)).det -
          Real.log (ridgeDesignPrecision η σ x t).det) := by
    intro t
    have hvar_nn : 0 ≤ ellipticalVariance η σ x t (x t) / σ ^ 2 :=
      div_nonneg (ellipticalVariance_nonneg hη σ x t (x t)) (sq_nonneg σ)
    have hmin := min_one_le_two_mul_log_one_add hvar_nn
    have hdet_t : 0 < (ridgeDesignPrecision η σ x t).det :=
      det_ridgeDesignPrecision_pos hη σ x t
    have h1_pos : 0 < 1 + ellipticalVariance η σ x t (x t) / σ ^ 2 := by positivity
    have hlog_eq :
        Real.log (1 + ellipticalVariance η σ x t (x t) / σ ^ 2) =
          Real.log (ridgeDesignPrecision η σ x (t + 1)).det -
            Real.log (ridgeDesignPrecision η σ x t).det := by
      rw [det_ridgeDesignPrecision_succ hη σ x t,
        Real.log_mul hdet_t.ne' h1_pos.ne']
      ring
    linarith
  have hsum :
      ∑ t ∈ Finset.range T, min 1 (ellipticalVariance η σ x t (x t) / σ ^ 2) ≤
        2 * (Real.log (ridgeDesignPrecision η σ x T).det -
          Real.log (ridgeDesignPrecision η σ x 0).det) := by
    calc
      ∑ t ∈ Finset.range T, min 1 (ellipticalVariance η σ x t (x t) / σ ^ 2)
          ≤ ∑ t ∈ Finset.range T,
              2 * (Real.log (ridgeDesignPrecision η σ x (t + 1)).det -
                Real.log (ridgeDesignPrecision η σ x t).det) :=
        Finset.sum_le_sum fun t _ ↦ hterm t
      _ = 2 * ∑ t ∈ Finset.range T,
            (Real.log (ridgeDesignPrecision η σ x (t + 1)).det -
              Real.log (ridgeDesignPrecision η σ x t).det) := by
        rw [← Finset.mul_sum]
      _ = 2 * (Real.log (ridgeDesignPrecision η σ x T).det -
            Real.log (ridgeDesignPrecision η σ x 0).det) := by
        rw [Finset.sum_range_sub (fun t ↦ Real.log (ridgeDesignPrecision η σ x t).det) T]
  have hdet0_pos : 0 < (ridgeDesignPrecision η σ x 0).det :=
    det_ridgeDesignPrecision_pos hη σ x 0
  have hdetT_pos : 0 < (ridgeDesignPrecision η σ x T).det :=
    det_ridgeDesignPrecision_pos hη σ x T
  rw [← Real.log_div hdetT_pos.ne' hdet0_pos.ne'] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (log_det_ridgeDesignPrecision_le hη hσ hx) zero_le_two)

/-- Specialization of the elliptical potential lemma to unit-ball features $\|x_t\|_2 \le 1$. -/
theorem sum_min_one_ellipticalVariance_le_of_norm_le_one {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    {x : ℕ → EuclideanSpace ℝ ι} {T : ℕ} (hx : ∀ t < T, ‖x t‖ ≤ 1) :
    ellipticalPotentialSum η σ x T ≤ 2 * ellipticalInformationGain ι η σ 1 T :=
  sum_min_one_ellipticalVariance_le hη hσ hx

end EllipticalPotentialBounds

section Witnesses

private noncomputable def ellipticalWitnessVec (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (if t % 2 = 0 then ![1, 0] else ![0, 1])

private lemma norm_ellipticalWitnessVec (t : ℕ) : ‖ellipticalWitnessVec t‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  by_cases ht : t % 2 = 0 <;>
    simp [ellipticalWitnessVec, ht, Fin.sum_univ_two]

private lemma ellipticalPotentialSum_witness_two :
    ellipticalPotentialSum 1 1 ellipticalWitnessVec 2 = 2 := by
  have h0 : ridgeDesignPrecision 1 1 ellipticalWitnessVec 0 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp
  have h1 : ridgeDesignPrecision 1 1 ellipticalWitnessVec 1 = Matrix.diagonal ![2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ridgeDesignPrecision_def, ellipticalWitnessVec]
    norm_num
  have h1_inv : (ridgeDesignPrecision 1 1 ellipticalWitnessVec 1)⁻¹ =
      Matrix.diagonal ![2⁻¹, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [h1, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hvar0 : ellipticalVariance 1 1 ellipticalWitnessVec 0 (ellipticalWitnessVec 0) = 1 := by
    rw [ellipticalVariance_def, h0, inv_one, Matrix.one_mulVec]
    simp [ellipticalWitnessVec, dotProduct, Fin.sum_univ_two]
  have hvar1 : ellipticalVariance 1 1 ellipticalWitnessVec 1 (ellipticalWitnessVec 1) = 1 := by
    rw [ellipticalVariance_def, h1_inv]
    simp [ellipticalWitnessVec, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  rw [ellipticalPotentialSum_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [hvar0, hvar1]
  norm_num

/-- Nontrivial `Fin 2` witness demonstrating strict positivity and exact evaluation of the
elliptical potential bound for unit basis features with $\eta = 1$, $\sigma = 1$, and $T = 2$. -/
theorem exists_ellipticalPotential_nontrivial_witness :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ t, ‖x t‖ ≤ 1) ∧
        0 < ellipticalPotentialSum 1 1 x 2 ∧
        ellipticalPotentialSum 1 1 x 2 = 2 ∧
        ellipticalPotentialSum 1 1 x 2 ≤ 2 * ellipticalInformationGain (Fin 2) 1 1 1 2 := by
  refine ⟨ellipticalWitnessVec, norm_ellipticalWitnessVec, ?_,
    ellipticalPotentialSum_witness_two, ?_⟩
  · linarith [ellipticalPotentialSum_witness_two]
  · exact sum_min_one_ellipticalVariance_le_of_norm_le_one one_pos one_pos
      (fun t _ ↦ norm_ellipticalWitnessVec t)

/-- Sharpness witness for regularization positivity: at $\eta = 0$, `ridgeDesignPrecision` fails
to be positive definite even on `Fin 2`. -/
theorem exists_not_posDef_ridgeDesignPrecision_zero_reg :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 2), ¬ (ridgeDesignPrecision 0 1 x 0).PosDef := by
  refine ⟨fun _ ↦ 0, ?_⟩
  rw [ridgeDesignPrecision_zero, zero_smul]
  intro hpd
  have hpos := hpd.2 (x := Finsupp.single 0 1) (by simp)
  simp at hpos

/-- Sharpness witness for the feature norm bound $\|x_t\|_2 \le B$: without the norm bound on
`x t`, `ellipticalPotentialSum` at $B = 0$ can strictly exceed
$2 \cdot \mathrm{ellipticalInformationGain}$. -/
theorem exists_ellipticalPotential_norm_bound_sharp :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
      2 * ellipticalInformationGain (Fin 2) 1 1 0 1 < ellipticalPotentialSum 1 1 x 1 := by
  refine ⟨ellipticalWitnessVec, ?_⟩
  have hgain : ellipticalInformationGain (Fin 2) 1 1 0 1 = 0 := by
    simp [ellipticalInformationGain_def]
  have hpot : ellipticalPotentialSum 1 1 ellipticalWitnessVec 1 = 1 := by
    rw [ellipticalPotentialSum_def, Finset.sum_range_one, ellipticalVariance_def,
      ridgeDesignPrecision_zero, one_smul, inv_one, Matrix.one_mulVec]
    have hdot :
        (ellipticalWitnessVec 0).ofLp ⬝ᵥ (ellipticalWitnessVec 0).ofLp = 1 := by
      simp [ellipticalWitnessVec, dotProduct, Fin.sum_univ_two]
    rw [hdot]
    norm_num
  linarith

end Witnesses

end ProbabilityTheory
