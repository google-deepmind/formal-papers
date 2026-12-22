module

public import PaperLib.Analysis.Approximation.WeightedJacobiL1.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Best Weighted Polynomial Approximation in $L^p$ and $L^1$ Attainment

Defines the degree-`n` best weighted polynomial approximation error
`Polynomial.bestWeightedPolyError` in $L_w^p([-1, 1])$, develops its basic monotonicity, invariance,
triangle, and homogeneity API, proves finite-dimensional attainment of a best $L_w^1$ polynomial
approximant for weights nonzero a.e. on `(-1, 1]` and in particular for all Jacobi weights
`jacobiWeight α β` with `-1 < α` and `-1 < β`, characterizes vanishing of the $L^1$ best error, and
includes a non-degenerate benchmark evaluation for $f(t) = t$ at degree $0$ in $L^1([-1, 1])$.

## Main declarations

* `Polynomial.weightedLpNorm_congr_weight_ae`, `Polynomial.weightedL1Norm_congr_weight_ae`,
  `Polynomial.MemWeightedL1.sum`, `Polynomial.weightedL1Norm_sum_le`,
  `Polynomial.memWeightedL1_poly_of_memWeightedL1_one`: weight a.e.-congruence, finite-sum
  triangle inequality, and polynomial membership helpers.
* `Polynomial.bestWeightedPolyError`, `Polynomial.bestWeightedPolyError_def`: infimum of
  `weightedLpNorm w p (fun t ↦ f t - P.eval t)` over polynomials `P` with `P.natDegree ≤ n`.
* `Polynomial.bestWeightedPolyError_nonneg`,
  `Polynomial.bestWeightedPolyError_le_weightedLpNorm_sub`,
  `Polynomial.bestWeightedPolyError_le_weightedLpNorm`,
  `Polynomial.le_bestWeightedPolyError_iff`, `Polynomial.bestWeightedPolyError_antitone`,
  `Polynomial.bestWeightedPolyError_sub_poly`, `Polynomial.bestWeightedPolyError_add_poly`,
  `Polynomial.bestWeightedPolyError_congr_ae`, `Polynomial.bestWeightedPolyError_congr_weight_ae`,
  `Polynomial.bestWeightedPolyError_neg`, `Polynomial.bestWeightedPolyError_smul`,
  `Polynomial.bestWeightedPolyError_poly_eq_zero`, `Polynomial.bestWeightedPolyError_zero`,
  `Polynomial.bestWeightedPolyError_add_le`, `Polynomial.bestWeightedPolyError_add_le_jacobiWeight`:
  core algebraic and analytic API.
* `Polynomial.exists_bestWeightedPolyApproximant_L1_of_ae_ne_zero`,
  `Polynomial.exists_bestWeightedPolyApproximant_L1`: existence of a degree-`n` best $L_w^1$
  polynomial approximant by finite-dimensional compactness.
* `Polynomial.bestWeightedPolyError_L1_eq_zero_iff_of_ae_ne_zero`,
  `Polynomial.bestWeightedPolyError_L1_eq_zero_iff`: vanishing characterization for the $L^1$ error.
* `Polynomial.bestWeightedPolyError_jacobiZero_id`: benchmark value
  `bestWeightedPolyError (jacobiWeight 0 0) 1 0 (fun t ↦ t) = 1`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993.
* G. Mastroianni and G. V. Milovanović, *Interpolation Processes: Basic Theory and Applications*,
  Springer, 2008.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Polynomial Real Topology

namespace Polynomial

/-! ### Auxiliary weighted $L^p$ and $L^1$ helpers -/

/-- Almost-everywhere weight congruence on `Ioc (-1) 1` for `Polynomial.weightedLpNorm`. -/
theorem weightedLpNorm_congr_weight_ae {w₁ w₂ : ℝ → ℝ} {p : ℝ} {f : ℝ → ℝ}
    (hw : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), w₁ t = w₂ t) :
    weightedLpNorm w₁ p f = weightedLpNorm w₂ p f := by
  rw [weightedLpNorm_def, weightedLpNorm_def, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num)]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  rw [ae_restrict_iff' measurableSet_Ioc] at hw
  filter_upwards [hw] with t ht hmem
  rw [ht hmem]

/-- Almost-everywhere weight congruence on `Ioc (-1) 1` for `Polynomial.weightedL1Norm`. -/
theorem weightedL1Norm_congr_weight_ae {w₁ w₂ : ℝ → ℝ} {f : ℝ → ℝ}
    (hw : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), w₁ t = w₂ t) :
    weightedL1Norm w₁ f = weightedL1Norm w₂ f := by
  simpa using weightedLpNorm_congr_weight_ae (p := 1) hw

/-- Closure of `MemWeightedL1` under finite sums. -/
theorem MemWeightedL1.sum {ι : Type*} (s : Finset ι) {w : ℝ → ℝ} {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, MemWeightedL1 w (g i)) :
    MemWeightedL1 w (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MemWeightedL1.zero w
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Triangle inequality for finite sums in `Polynomial.weightedL1Norm`. -/
theorem weightedL1Norm_sum_le {ι : Type*} (s : Finset ι) {w : ℝ → ℝ} {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, MemWeightedL1 w (g i)) :
    weightedL1Norm w (∑ i ∈ s, g i) ≤ ∑ i ∈ s, weightedL1Norm w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_mem := hg a (Finset.mem_insert_self a s)
    have hs_mem := MemWeightedL1.sum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hadd := weightedL1Norm_add_le ha_mem hs_mem
    have hih := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    linarith

/-- Any weight integrable against the constant function `1` makes every polynomial belong to
`MemWeightedL1 w`. -/
theorem memWeightedL1_poly_of_memWeightedL1_one {w : ℝ → ℝ}
    (hw : MemWeightedL1 w (fun _ ↦ 1)) (P : ℝ[X]) :
    MemWeightedL1 w (fun t ↦ P.eval t) := by
  rw [memWeightedL1_iff] at hw ⊢
  have hw' : IntervalIntegrable w volume (-1) 1 := by simpa using hw
  exact hw'.continuousOn_mul P.continuous.continuousOn

/-! ### Best weighted polynomial approximation error $E_n(f)_{w,p}$ -/

/-- The degree-`n` best weighted $L^p$ polynomial approximation error
`E_n(f)_{w,p} = inf { ‖f - P‖_{L^p_w} | P.natDegree ≤ n }`. -/
def bestWeightedPolyError (w : ℝ → ℝ) (p : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ P : ℝ[X], P.natDegree ≤ n ∧
    d = weightedLpNorm w p (fun t ↦ f t - P.eval t)}

/-- Definitional unfolding of `Polynomial.bestWeightedPolyError`. -/
theorem bestWeightedPolyError_def (w : ℝ → ℝ) (p : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    bestWeightedPolyError w p n f =
      sInf {d : ℝ | ∃ P : ℝ[X], P.natDegree ≤ n ∧
        d = weightedLpNorm w p (fun t ↦ f t - P.eval t)} :=
  rfl

private lemma bestWeightedPolyError_set_nonempty (w : ℝ → ℝ) (p : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    {d : ℝ | ∃ P : ℝ[X], P.natDegree ≤ n ∧
      d = weightedLpNorm w p (fun t ↦ f t - P.eval t)}.Nonempty :=
  ⟨_, 0, by simp, rfl⟩

private lemma bestWeightedPolyError_set_bddBelow (w : ℝ → ℝ) (p : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    BddBelow {d : ℝ | ∃ P : ℝ[X], P.natDegree ≤ n ∧
      d = weightedLpNorm w p (fun t ↦ f t - P.eval t)} :=
  ⟨0, by rintro _ ⟨P, _, rfl⟩; exact weightedLpNorm_nonneg _ _ _⟩

/-- Nonnegativity of `Polynomial.bestWeightedPolyError`. -/
theorem bestWeightedPolyError_nonneg (w : ℝ → ℝ) (p : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    0 ≤ bestWeightedPolyError w p n f :=
  le_csInf (bestWeightedPolyError_set_nonempty w p n f)
    (by rintro _ ⟨P, _, rfl⟩; exact weightedLpNorm_nonneg _ _ _)

/-- Upper bound on `bestWeightedPolyError w p n f` from any polynomial of degree at most `n`. -/
theorem bestWeightedPolyError_le_weightedLpNorm_sub {w : ℝ → ℝ} {p : ℝ} {n : ℕ}
    {f : ℝ → ℝ} {P : ℝ[X]} (hP : P.natDegree ≤ n) :
    bestWeightedPolyError w p n f ≤ weightedLpNorm w p (fun t ↦ f t - P.eval t) :=
  csInf_le (bestWeightedPolyError_set_bddBelow w p n f) ⟨P, hP, rfl⟩

/-- Testing against `P = 0` bounds `bestWeightedPolyError w p n f` by `weightedLpNorm w p f`. -/
theorem bestWeightedPolyError_le_weightedLpNorm (w : ℝ → ℝ) (p : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    bestWeightedPolyError w p n f ≤ weightedLpNorm w p f := by
  simpa using bestWeightedPolyError_le_weightedLpNorm_sub (w := w) (p := p) (f := f)
    (P := (0 : ℝ[X])) (by simp)

/-- Lower-bound characterization of `Polynomial.bestWeightedPolyError`. -/
theorem le_bestWeightedPolyError_iff {w : ℝ → ℝ} {p : ℝ} {n : ℕ} {f : ℝ → ℝ} {c : ℝ} :
    c ≤ bestWeightedPolyError w p n f ↔
      ∀ P : ℝ[X], P.natDegree ≤ n → c ≤ weightedLpNorm w p (fun t ↦ f t - P.eval t) := by
  rw [bestWeightedPolyError_def, le_csInf_iff (bestWeightedPolyError_set_bddBelow w p n f)
    (bestWeightedPolyError_set_nonempty w p n f)]
  exact ⟨fun h P hP ↦ h _ ⟨P, hP, rfl⟩, by rintro h _ ⟨P, hP, rfl⟩; exact h P hP⟩

/-- Monotonicity (antitonicity) of `bestWeightedPolyError` in the degree bound `n`. -/
theorem bestWeightedPolyError_antitone {w : ℝ → ℝ} {p : ℝ} {m n : ℕ} (hmn : m ≤ n)
    (f : ℝ → ℝ) :
    bestWeightedPolyError w p n f ≤ bestWeightedPolyError w p m f :=
  le_bestWeightedPolyError_iff.mpr fun _ hP ↦
    bestWeightedPolyError_le_weightedLpNorm_sub (hP.trans hmn)

/-- Subtraction invariance under polynomials of degree at most `n`. -/
theorem bestWeightedPolyError_sub_poly {w : ℝ → ℝ} {p : ℝ} {n : ℕ} (f : ℝ → ℝ)
    {Q : ℝ[X]} (hQ : Q.natDegree ≤ n) :
    bestWeightedPolyError w p n (fun t ↦ f t - Q.eval t) = bestWeightedPolyError w p n f := by
  refine le_antisymm ?_ ?_
  · refine le_bestWeightedPolyError_iff.mpr fun P hP ↦ ?_
    have hPQ : (P - Q).natDegree ≤ n := (natDegree_sub_le P Q).trans (max_le hP hQ)
    have h := bestWeightedPolyError_le_weightedLpNorm_sub (w := w) (p := p)
      (f := fun t ↦ f t - Q.eval t) hPQ
    refine h.trans_eq ?_
    congr 1; ext t; simp
  · refine le_bestWeightedPolyError_iff.mpr fun P hP ↦ ?_
    have hPQ : (P + Q).natDegree ≤ n := (natDegree_add_le P Q).trans (max_le hP hQ)
    have h := bestWeightedPolyError_le_weightedLpNorm_sub (w := w) (p := p) (f := f) hPQ
    refine h.trans_eq ?_
    congr 1; ext t; simp; ring

/-- Addition invariance under polynomials of degree at most `n`. -/
theorem bestWeightedPolyError_add_poly {w : ℝ → ℝ} {p : ℝ} {n : ℕ} (f : ℝ → ℝ)
    {Q : ℝ[X]} (hQ : Q.natDegree ≤ n) :
    bestWeightedPolyError w p n (fun t ↦ f t + Q.eval t) = bestWeightedPolyError w p n f := by
  have hQ' : (-Q).natDegree ≤ n := by simpa using hQ
  simpa [sub_neg_eq_add] using bestWeightedPolyError_sub_poly (w := w) (p := p) f hQ'

/-- Almost-everywhere congruence on `Ioc (-1) 1` for `Polynomial.bestWeightedPolyError`. -/
theorem bestWeightedPolyError_congr_ae {w : ℝ → ℝ} {p : ℝ} {n : ℕ} {f g : ℝ → ℝ}
    (h : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), f t = g t) :
    bestWeightedPolyError w p n f = bestWeightedPolyError w p n g := by
  have hset : {d : ℝ | ∃ P : ℝ[X], P.natDegree ≤ n ∧
      d = weightedLpNorm w p (fun t ↦ f t - P.eval t)} =
      {d : ℝ | ∃ P : ℝ[X], P.natDegree ≤ n ∧
        d = weightedLpNorm w p (fun t ↦ g t - P.eval t)} := by
    ext d
    simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨P, hP, rfl⟩ <;> refine ⟨P, hP, ?_⟩
    · exact weightedLpNorm_congr_ae (by filter_upwards [h] with t ht; simp [ht])
    · exact weightedLpNorm_congr_ae (by filter_upwards [h] with t ht; simp [ht])
  rw [bestWeightedPolyError_def, bestWeightedPolyError_def, hset]

/-- Almost-everywhere weight congruence on `Ioc (-1) 1` for `Polynomial.bestWeightedPolyError`. -/
theorem bestWeightedPolyError_congr_weight_ae {w₁ w₂ : ℝ → ℝ} {p : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hw : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), w₁ t = w₂ t) :
    bestWeightedPolyError w₁ p n f = bestWeightedPolyError w₂ p n f := by
  have hset : {d : ℝ | ∃ P : ℝ[X], P.natDegree ≤ n ∧
      d = weightedLpNorm w₁ p (fun t ↦ f t - P.eval t)} =
      {d : ℝ | ∃ P : ℝ[X], P.natDegree ≤ n ∧
        d = weightedLpNorm w₂ p (fun t ↦ f t - P.eval t)} := by
    ext d
    simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨P, hP, rfl⟩ <;> refine ⟨P, hP, ?_⟩
    · exact weightedLpNorm_congr_weight_ae hw
    · exact (weightedLpNorm_congr_weight_ae hw).symm
  rw [bestWeightedPolyError_def, bestWeightedPolyError_def, hset]

/-- Negation invariance of `Polynomial.bestWeightedPolyError`. -/
@[simp, grind =] theorem bestWeightedPolyError_neg (w : ℝ → ℝ) (p : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    bestWeightedPolyError w p n (-f) = bestWeightedPolyError w p n f := by
  refine le_antisymm ?_ ?_
  · refine le_bestWeightedPolyError_iff.mpr fun P hP ↦ ?_
    have hP' : (-P).natDegree ≤ n := by simpa using hP
    have h := bestWeightedPolyError_le_weightedLpNorm_sub (w := w) (p := p) (f := -f) hP'
    refine h.trans_eq ?_
    rw [← weightedLpNorm_neg]
    congr 1; ext t; simp; ring
  · refine le_bestWeightedPolyError_iff.mpr fun P hP ↦ ?_
    have hP' : (-P).natDegree ≤ n := by simpa using hP
    have h := bestWeightedPolyError_le_weightedLpNorm_sub (w := w) (p := p) (f := f) hP'
    refine h.trans_eq ?_
    rw [← weightedLpNorm_neg]
    congr 1; ext t; simp; ring

/-- Positive homogeneity of `Polynomial.bestWeightedPolyError` for `0 < p`. -/
theorem bestWeightedPolyError_smul {w : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (n : ℕ) (c : ℝ)
    (f : ℝ → ℝ) :
    bestWeightedPolyError w p n (c • f) = |c| * bestWeightedPolyError w p n f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, abs_zero, zero_mul]
    refine le_antisymm ?_ (bestWeightedPolyError_nonneg _ _ _ _)
    have h0 := bestWeightedPolyError_le_weightedLpNorm_sub (w := w) (p := p) (n := n)
      (f := (0 : ℝ → ℝ)) (P := (0 : ℝ[X])) (by simp)
    simpa [weightedLpNorm_fun_zero hp] using h0
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hc_pos]
      refine le_bestWeightedPolyError_iff.mpr fun P hP ↦ ?_
      have hCP : (C c * P).natDegree ≤ n := (natDegree_C_mul_le c P).trans hP
      have h := bestWeightedPolyError_le_weightedLpNorm_sub (w := w) (p := p) (f := c • f) hCP
      have heq : weightedLpNorm w p (fun t ↦ (c • f) t - (C c * P).eval t) =
          |c| * weightedLpNorm w p (fun t ↦ f t - P.eval t) := by
        rw [← weightedLpNorm_smul hp]
        congr 1; ext t; simp [smul_eq_mul, mul_sub]
      rw [heq] at h
      exact (div_le_iff₀' hc_pos).mpr h
    · refine le_bestWeightedPolyError_iff.mpr fun P hP ↦ ?_
      have hCP : (C c⁻¹ * P).natDegree ≤ n := (natDegree_C_mul_le c⁻¹ P).trans hP
      have h := bestWeightedPolyError_le_weightedLpNorm_sub (w := w) (p := p) (f := f) hCP
      have h1 := mul_le_mul_of_nonneg_left h hc_pos.le
      refine h1.trans_eq ?_
      rw [← weightedLpNorm_smul hp]
      congr 1; ext t
      simp [smul_eq_mul, mul_sub, mul_inv_cancel_left₀ hc]

/-- A polynomial of degree at most `n` has zero degree-`n` best approximation error for `0 < p`. -/
theorem bestWeightedPolyError_poly_eq_zero {w : ℝ → ℝ} {p : ℝ} (hp : 0 < p) {n : ℕ}
    {P : ℝ[X]} (hP : P.natDegree ≤ n) :
    bestWeightedPolyError w p n (fun t ↦ P.eval t) = 0 := by
  refine le_antisymm ?_ (bestWeightedPolyError_nonneg _ _ _ _)
  have h := bestWeightedPolyError_le_weightedLpNorm_sub (w := w) (p := p)
    (f := fun t ↦ P.eval t) hP
  simpa [weightedLpNorm_fun_zero hp] using h

/-- Zero function has zero best approximation error for `0 < p`. -/
theorem bestWeightedPolyError_zero {w : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (n : ℕ) :
    bestWeightedPolyError w p n 0 = 0 := by
  convert bestWeightedPolyError_poly_eq_zero (w := w) hp (n := n) (P := (0 : ℝ[X]))
    (by simp) using 2
  ext t; simp

/-- Subadditivity (triangle inequality) of `Polynomial.bestWeightedPolyError` when `1 ≤ p` and
polynomials up to degree `n` lie in `MemWeightedLp w p`. -/
theorem bestWeightedPolyError_add_le {w : ℝ → ℝ} {p : ℝ} {n : ℕ}
    (hpoly : ∀ P : ℝ[X], P.natDegree ≤ n → MemWeightedLp w p (fun t ↦ P.eval t))
    {f g : ℝ → ℝ} (hf : MemWeightedLp w p f) (hg : MemWeightedLp w p g) :
    bestWeightedPolyError w p n (f + g) ≤
      bestWeightedPolyError w p n f + bestWeightedPolyError w p n g := by
  rw [← sub_le_iff_le_add]
  refine le_bestWeightedPolyError_iff.mpr fun P hP ↦ ?_
  rw [sub_le_iff_le_add, add_comm _ (bestWeightedPolyError w p n g), ← sub_le_iff_le_add]
  refine le_bestWeightedPolyError_iff.mpr fun Q hQ ↦ ?_
  have hPQ : (P + Q).natDegree ≤ n := (natDegree_add_le P Q).trans (max_le hP hQ)
  have h_err := bestWeightedPolyError_le_weightedLpNorm_sub (w := w) (p := p) (f := f + g) hPQ
  have h_tri : weightedLpNorm w p ((fun t ↦ f t - P.eval t) + fun t ↦ g t - Q.eval t) ≤
      weightedLpNorm w p (fun t ↦ f t - P.eval t) +
        weightedLpNorm w p (fun t ↦ g t - Q.eval t) :=
    weightedLpNorm_add_le (hf.sub (hpoly P hP)) (hg.sub (hpoly Q hQ))
  have heq : (fun t ↦ (f + g) t - (P + Q).eval t) =
      (fun t ↦ f t - P.eval t) + (fun t ↦ g t - Q.eval t) := by
    ext t; simp; ring
  rw [heq] at h_err
  linarith [h_err.trans h_tri]

/-- Subadditivity of `Polynomial.bestWeightedPolyError` for Jacobi weights `jacobiWeight α β`
with `1 ≤ p`, `-1 < p * α`, `-1 < p * β`. -/
theorem bestWeightedPolyError_add_le_jacobiWeight {α β p : ℝ} (hp : 1 ≤ p)
    (hα : -1 < p * α) (hβ : -1 < p * β) (n : ℕ) {f g : ℝ → ℝ}
    (hf : MemWeightedLp (jacobiWeight α β) p f) (hg : MemWeightedLp (jacobiWeight α β) p g) :
    bestWeightedPolyError (jacobiWeight α β) p n (f + g) ≤
      bestWeightedPolyError (jacobiWeight α β) p n f +
        bestWeightedPolyError (jacobiWeight α β) p n g :=
  bestWeightedPolyError_add_le (fun P _ ↦ memWeightedLp_poly_jacobiWeight hp hα hβ P) hf hg

/-! ### Attainment of a best $L_w^1$ polynomial approximant -/

private def polyOfVec {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (n + 1), C (c i) * X ^ (i : ℕ)

private lemma polyOfVec_eval {n : ℕ} (c : Fin (n + 1) → ℝ) (t : ℝ) :
    (polyOfVec c).eval t = ∑ i : Fin (n + 1), c i * t ^ (i : ℕ) := by
  simp [polyOfVec, eval_finsetSum]

private lemma natDegree_polyOfVec_le {n : ℕ} (c : Fin (n + 1) → ℝ) :
    (polyOfVec c).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  exact (natDegree_C_mul_X_pow_le (c i) (i : ℕ)).trans (Nat.lt_succ_iff.mp i.isLt)

private lemma polyOfVec_coeff {n : ℕ} (c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (polyOfVec c).coeff (i : ℕ) = c i := by
  rw [polyOfVec, ← lcoeff_apply, map_sum]
  simp_rw [lcoeff_apply, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hji (Fin.ext h.symm)
    simp [hval]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma polyOfVec_of_natDegree_le {n : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ n) :
    polyOfVec (fun i : Fin (n + 1) ↦ P.coeff (i : ℕ)) = P := by
  rw [polyOfVec, Fin.sum_univ_eq_sum_range (fun k ↦ C (P.coeff k) * X ^ k),
    ← Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hP)]

private lemma polyOfVec_sub {n : ℕ} (c d : Fin (n + 1) → ℝ) :
    polyOfVec (c - d) = polyOfVec c - polyOfVec d := by
  simp only [polyOfVec, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

private lemma polyOfVec_sub_eval {n : ℕ} (c d : Fin (n + 1) → ℝ) (t : ℝ) :
    (polyOfVec (c - d)).eval t = (polyOfVec c).eval t - (polyOfVec d).eval t := by
  rw [polyOfVec_sub, eval_sub]

private lemma polyOfVec_smul {n : ℕ} (a : ℝ) (c : Fin (n + 1) → ℝ) :
    polyOfVec (a • c) = C a * polyOfVec c := by
  simp only [polyOfVec, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

private lemma polyOfVec_zero {n : ℕ} :
    polyOfVec (0 : Fin (n + 1) → ℝ) = 0 := by
  simp [polyOfVec]

/-- **Existence of a best $L_w^1$ polynomial approximant** for any weight `w` nonzero a.e. on
`(-1, 1]` and integrable against `1`, and any `f ∈ L_w^1`. -/
theorem exists_bestWeightedPolyApproximant_L1_of_ae_ne_zero {w : ℝ → ℝ}
    (hw_ne : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), w t ≠ 0)
    (hw_int : MemWeightedL1 w (fun _ ↦ 1)) (n : ℕ) {f : ℝ → ℝ} (hf : MemWeightedL1 w f) :
    ∃ P : ℝ[X], P.natDegree ≤ n ∧
      weightedL1Norm w (fun t ↦ f t - P.eval t) = bestWeightedPolyError w 1 n f := by
  let E := Fin (n + 1) → ℝ
  let Φ : E → ℝ := fun c ↦ weightedL1Norm w (fun t ↦ (polyOfVec c).eval t)
  let Ψ : E → ℝ := fun c ↦ weightedL1Norm w (fun t ↦ f t - (polyOfVec c).eval t)
  let L : ℝ := ∑ i : Fin (n + 1), weightedL1Norm w (fun t ↦ t ^ (i : ℕ))
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ weightedL1Norm_nonneg _ _
  have hpoly_mem : ∀ P : ℝ[X], MemWeightedL1 w (fun t ↦ P.eval t) :=
    memWeightedL1_poly_of_memWeightedL1_one hw_int
  have hΦ_le : ∀ c : E, Φ c ≤ L * ‖c‖ := fun c ↦ by
    have hfun : (fun t ↦ (polyOfVec c).eval t) =
        ∑ i : Fin (n + 1), fun t ↦ c i * t ^ (i : ℕ) := by
      ext t; simp [polyOfVec_eval]
    have hmem_i : ∀ i : Fin (n + 1), MemWeightedL1 w (fun t ↦ c i * t ^ (i : ℕ)) := fun i ↦ by
      have hpow : (fun t : ℝ ↦ (X ^ (i : ℕ) : ℝ[X]).eval t) = fun t ↦ t ^ (i : ℕ) := by
        ext t; simp
      change MemWeightedL1 w (c i • fun t ↦ t ^ (i : ℕ))
      rw [← hpow]
      exact (hpoly_mem (X ^ (i : ℕ))).smul (c i)
    have htri := weightedL1Norm_sum_le Finset.univ (fun i _ ↦ hmem_i i)
    rw [← hfun] at htri
    have hterm : ∀ i : Fin (n + 1),
        weightedL1Norm w (fun t ↦ c i * t ^ (i : ℕ)) ≤
          ‖c‖ * weightedL1Norm w (fun t ↦ t ^ (i : ℕ)) := fun i ↦ by
      have hsm : weightedL1Norm w (fun t ↦ c i * t ^ (i : ℕ)) =
          |c i| * weightedL1Norm w (fun t ↦ t ^ (i : ℕ)) := by
        change weightedL1Norm w (c i • fun t ↦ t ^ (i : ℕ)) = _
        simpa using weightedL1Norm_smul w (c i) (fun t ↦ t ^ (i : ℕ))
      rw [hsm]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm c i) (weightedL1Norm_nonneg _ _)
    calc Φ c ≤ ∑ i : Fin (n + 1), weightedL1Norm w (fun t ↦ c i * t ^ (i : ℕ)) := htri
      _ ≤ ∑ i : Fin (n + 1), ‖c‖ * weightedL1Norm w (fun t ↦ t ^ (i : ℕ)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = L * ‖c‖ := by rw [← Finset.mul_sum, mul_comm]
  have hΦ_diff : ∀ c d : E, |Φ c - Φ d| ≤ Φ (c - d) := fun c d ↦ by
    have hc_mem := hpoly_mem (polyOfVec c)
    have hd_mem := hpoly_mem (polyOfVec d)
    have hcd_mem := hpoly_mem (polyOfVec (c - d))
    have h1 : Φ c ≤ Φ d + Φ (c - d) := by
      dsimp only [Φ]
      convert weightedL1Norm_add_le hd_mem hcd_mem using 2
      ext t; simp only [Pi.add_apply]; rw [polyOfVec_sub_eval]; ring
    have h2 : Φ d ≤ Φ c + Φ (c - d) := by
      dsimp only [Φ]
      convert weightedL1Norm_sub_le hc_mem hcd_mem using 2
      ext t; simp only [Pi.sub_apply]; rw [polyOfVec_sub_eval]; ring
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hΨ_diff : ∀ c d : E, |Ψ c - Ψ d| ≤ Φ (c - d) := fun c d ↦ by
    have hfc_mem := hf.sub (hpoly_mem (polyOfVec c))
    have hfd_mem := hf.sub (hpoly_mem (polyOfVec d))
    have hcd_mem := hpoly_mem (polyOfVec (c - d))
    have h1 : Ψ c ≤ Ψ d + Φ (c - d) := by
      dsimp only [Ψ, Φ]
      convert weightedL1Norm_sub_le hfd_mem hcd_mem using 2
      ext t; simp only [Pi.sub_apply]; rw [polyOfVec_sub_eval]; ring
    have h2 : Ψ d ≤ Ψ c + Φ (c - d) := by
      dsimp only [Ψ, Φ]
      convert weightedL1Norm_add_le hfc_mem hcd_mem using 2
      ext t; simp only [Pi.add_apply, Pi.sub_apply]; rw [polyOfVec_sub_eval]; ring
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun c ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ by
      refine ⟨ε / (L + 1), div_pos hε (by linarith), fun {d} hd ↦ ?_⟩
      have hdist : ‖d - c‖ < ε / (L + 1) := by simpa [dist_eq_norm] using hd
      have hle := (hΦ_diff d c).trans (hΦ_le (d - c))
      rw [Real.dist_eq]
      calc |Φ d - Φ c| ≤ L * ‖d - c‖ := hle
        _ ≤ (L + 1) * ‖d - c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
        _ = ε := mul_div_cancel₀ _ (by linarith)
  have hΨ_cont : Continuous Ψ := continuous_iff_continuousAt.mpr fun c ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ by
      refine ⟨ε / (L + 1), div_pos hε (by linarith), fun {d} hd ↦ ?_⟩
      have hdist : ‖d - c‖ < ε / (L + 1) := by simpa [dist_eq_norm] using hd
      have hle := (hΨ_diff d c).trans (hΦ_le (d - c))
      rw [Real.dist_eq]
      calc |Ψ d - Ψ c| ≤ L * ‖d - c‖ := hle
        _ ≤ (L + 1) * ‖d - c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
        _ = ε := mul_div_cancel₀ _ (by linarith)
  have hΦ_pos : ∀ c : E, c ≠ 0 → 0 < Φ c := fun c hc ↦ by
    refine lt_of_le_of_ne (weightedL1Norm_nonneg _ _) fun h0 ↦ hc ?_
    have hzero : ∫ t in Ioc (-1 : ℝ) 1, |(polyOfVec c).eval t * w t| = 0 := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact h0.symm
    have hint_abs : IntegrableOn (fun t ↦ |(polyOfVec c).eval t * w t|)
        (Ioc (-1 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (hpoly_mem (polyOfVec c)).intervalIntegrable_abs
    have hae0 : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), |(polyOfVec c).eval t * w t| = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hint_abs).mp hzero
    have hae_poly : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), (polyOfVec c).eval t = 0 := by
      filter_upwards [hae0, hw_ne] with t ht hw_t
      exact mul_eq_zero.mp (abs_eq_zero.mp ht) |>.resolve_right hw_t
    have hp0 : polyOfVec c = 0 := by
      by_contra hne
      have hZ_null : volume {t : ℝ | (polyOfVec c).IsRoot t} = 0 :=
        (finite_setOfPred_isRoot hne).measure_zero volume
      have hZ_restrict : (volume.restrict (Ioc (-1 : ℝ) 1))
          {t : ℝ | (polyOfVec c).IsRoot t} = 0 :=
        le_antisymm ((Measure.restrict_le_self _).trans_eq hZ_null) bot_le
      have hae_not : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)),
          ¬ ((polyOfVec c).eval t = 0) := by
        rw [ae_iff]
        refine measure_mono_null (fun t ht ↦ ?_) hZ_restrict
        simpa [IsRoot] using ht
      have hfalse : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), False := by
        filter_upwards [hae_poly, hae_not] with t ht hnt
        exact hnt ht
      rw [ae_iff] at hfalse
      have hvol0 : volume (Ioc (-1 : ℝ) 1) = 0 := by
        simpa [Measure.restrict_apply_univ] using hfalse
      have hvol2 : volume (Ioc (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
        rw [Real.volume_Ioc]; norm_num
      rw [hvol2] at hvol0
      norm_num at hvol0
    ext i
    rw [← polyOfVec_coeff c i, hp0, coeff_zero]
    rfl
  let S : Set E := Metric.sphere (0 : E) 1
  have hS_ne : S.Nonempty := ⟨fun _ ↦ 1, by
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
    simp [Finset.sup_const]⟩
  have hS_comp : IsCompact S := isCompact_sphere (0 : E) 1
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := hS_comp.exists_isMinOn hS_ne hΦ_cont.continuousOn
  set m : ℝ := Φ c₀
  have hm_pos : 0 < m := hΦ_pos c₀ (by
    intro h0; have : ‖c₀‖ = 1 := by simpa [S] using hc₀_mem
    simp [h0] at this)
  have hcoercive : ∀ c : E, m * ‖c‖ ≤ Φ c := fun c ↦ by
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using weightedL1Norm_nonneg w (fun t ↦ (polyOfVec (0 : E)).eval t)
    · have hu_mem : (‖c‖⁻¹ • c) ∈ S := by
        simp [S, norm_smul, norm_ne_zero_iff.mpr hc]
      have hm_le := hc₀_min hu_mem
      have hsm : Φ c = ‖c‖ * Φ (‖c‖⁻¹ • c) := by
        have heq : (fun t ↦ (polyOfVec c).eval t) =
            ‖c‖ • fun t ↦ (polyOfVec (‖c‖⁻¹ • c)).eval t := by
          ext t
          rw [Pi.smul_apply, smul_eq_mul, polyOfVec_smul, eval_mul, eval_C]
          rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]
        simpa [Φ, heq, abs_of_nonneg (norm_nonneg c)] using
          weightedL1Norm_smul w ‖c‖ (fun t ↦ (polyOfVec (‖c‖⁻¹ • c)).eval t)
      rw [hsm, mul_comm m ‖c‖]
      exact mul_le_mul_of_nonneg_left hm_le (norm_nonneg c)
  set R : ℝ := (2 * weightedL1Norm w f + 1) / m
  have hR_pos : 0 < R := div_pos (by linarith [weightedL1Norm_nonneg w f]) hm_pos
  let K : Set E := Metric.closedBall (0 : E) R
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  have hK_comp : IsCompact K := isCompact_closedBall (0 : E) R
  obtain ⟨c_min, -, hc_min⟩ := hK_comp.exists_isMinOn hK_ne hΨ_cont.continuousOn
  have hΨ0 : Ψ 0 = weightedL1Norm w f := by simp [Ψ, polyOfVec_zero]
  have h_min0 : Ψ c_min ≤ weightedL1Norm w f := by
    have h0K : (0 : E) ∈ K := Metric.mem_closedBall_self hR_pos.le
    exact (hc_min h0K).trans_eq hΨ0
  have h_all : ∀ c : E, Ψ c_min ≤ Ψ c := fun c ↦ by
    by_cases hcK : c ∈ K
    · exact hc_min hcK
    · have hcR : R < ‖c‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hcK
      have hm_gt : 2 * weightedL1Norm w f + 1 < m * ‖c‖ := by
        have := mul_lt_mul_of_pos_left hcR hm_pos
        rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
      have hΦ_tri : Φ c ≤ Ψ c + weightedL1Norm w f := by
        dsimp only [Φ, Ψ]
        rw [add_comm]
        convert weightedL1Norm_sub_le hf (hf.sub (hpoly_mem (polyOfVec c))) using 2
        ext t; simp
      linarith [hcoercive c]
  refine ⟨polyOfVec c_min, natDegree_polyOfVec_le c_min, le_antisymm ?_ ?_⟩
  · rw [← weightedLpNorm_one]
    refine le_bestWeightedPolyError_iff.mpr fun Q hQ ↦ ?_
    simp only [weightedLpNorm_one]
    have h_eq : Q = polyOfVec (fun i : Fin (n + 1) ↦ Q.coeff (i : ℕ)) :=
      (polyOfVec_of_natDegree_le hQ).symm
    calc weightedL1Norm w (fun t ↦ f t - (polyOfVec c_min).eval t)
        = Ψ c_min := rfl
      _ ≤ Ψ (fun i : Fin (n + 1) ↦ Q.coeff (i : ℕ)) := h_all _
      _ = weightedL1Norm w (fun t ↦ f t - Q.eval t) := by dsimp [Ψ]; rw [← h_eq]
  · simpa using bestWeightedPolyError_le_weightedLpNorm_sub (w := w) (p := 1)
      (f := f) (natDegree_polyOfVec_le c_min)

/-- **Existence of a best $L_{w^{\alpha,\beta}}^1$ polynomial approximant** for `-1 < α` and
`-1 < β`. -/
theorem exists_bestWeightedPolyApproximant_L1 {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) {f : ℝ → ℝ} (hf : MemWeightedL1 (jacobiWeight α β) f) :
    ∃ P : ℝ[X], P.natDegree ≤ n ∧
      weightedL1Norm (jacobiWeight α β) (fun t ↦ f t - P.eval t) =
        bestWeightedPolyError (jacobiWeight α β) 1 n f := by
  refine exists_bestWeightedPolyApproximant_L1_of_ae_ne_zero ?_
    (memWeightedL1_jacobiWeight_of_continuousOn hα hβ continuousOn_const) n hf
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun t ht ↦ (jacobiWeight_pos α β ht).ne'

/-- Vanishing characterization of the degree-`n` best $L_w^1$ polynomial approximation error
for any weight `w` nonzero a.e. on `(-1, 1]` and integrable against `1`. -/
theorem bestWeightedPolyError_L1_eq_zero_iff_of_ae_ne_zero {w : ℝ → ℝ}
    (hw_ne : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), w t ≠ 0)
    (hw_int : MemWeightedL1 w (fun _ ↦ 1)) (n : ℕ) {f : ℝ → ℝ} (hf : MemWeightedL1 w f) :
    bestWeightedPolyError w 1 n f = 0 ↔
      ∃ P : ℝ[X], P.natDegree ≤ n ∧
        ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), f t = P.eval t := by
  constructor
  · intro h0
    obtain ⟨P, hP, hP_err⟩ := exists_bestWeightedPolyApproximant_L1_of_ae_ne_zero
      hw_ne hw_int n hf
    refine ⟨P, hP, ?_⟩
    have hint_abs : IntegrableOn (fun t ↦ |(f t - P.eval t) * w t|) (Ioc (-1 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (hf.sub (memWeightedL1_poly_of_memWeightedL1_one hw_int P)).intervalIntegrable_abs
    have hzero : ∫ t in Ioc (-1 : ℝ) 1, |(f t - P.eval t) * w t| = 0 := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact hP_err.trans h0
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hint_abs).mp hzero
    filter_upwards [hae0, hw_ne] with t ht hw_t
    exact sub_eq_zero.mp (mul_eq_zero.mp (abs_eq_zero.mp ht) |>.resolve_right hw_t)
  · rintro ⟨P, hP, hae⟩
    rw [bestWeightedPolyError_congr_ae hae]
    exact bestWeightedPolyError_poly_eq_zero one_pos hP

/-- Vanishing characterization of the degree-`n` best $L_{w^{\alpha,\beta}}^1$ polynomial
approximation error for `-1 < α` and `-1 < β`. -/
theorem bestWeightedPolyError_L1_eq_zero_iff {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) {f : ℝ → ℝ} (hf : MemWeightedL1 (jacobiWeight α β) f) :
    bestWeightedPolyError (jacobiWeight α β) 1 n f = 0 ↔
      ∃ P : ℝ[X], P.natDegree ≤ n ∧
        ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)), f t = P.eval t := by
  refine bestWeightedPolyError_L1_eq_zero_iff_of_ae_ne_zero ?_
    (memWeightedL1_jacobiWeight_of_continuousOn hα hβ continuousOn_const) n hf
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun t ht ↦ (jacobiWeight_pos α β ht).ne'

/-- Non-degenerate benchmark witness: the degree-`0` best $L^1([-1, 1])$ polynomial
approximation error of `t ↦ t` equals `1`. -/
theorem bestWeightedPolyError_jacobiZero_id :
    bestWeightedPolyError (jacobiWeight 0 0) 1 0 (fun t : ℝ ↦ t) = 1 := by
  have hw1 : ∀ t : ℝ, jacobiWeight 0 0 t = 1 := fun t ↦ by simp [jacobiWeight_def]
  have hid_abs : ∫ t in (-1 : ℝ)..1, |t| = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (a := (-1 : ℝ)) (b := 0) (c := 1)
      (continuous_abs.intervalIntegrable _ _) (continuous_abs.intervalIntegrable _ _)]
    have h1 : ∫ t in (-1 : ℝ)..0, |t| = 1 / 2 := by
      have heq : ∫ t in (-1 : ℝ)..0, |t| = ∫ t in (-1 : ℝ)..0, (-t) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
        rw [uIoc_of_le (by norm_num)] at ht
        exact abs_of_nonpos ht.2
      rw [heq, intervalIntegral.integral_neg, integral_id]; norm_num
    have h2 : ∫ t in (0 : ℝ)..1, |t| = 1 / 2 := by
      have heq : ∫ t in (0 : ℝ)..1, |t| = ∫ t in (0 : ℝ)..1, t := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
        rw [uIoc_of_le (by norm_num)] at ht
        exact abs_of_nonneg ht.1.le
      rw [heq, integral_id]; norm_num
    linarith
  refine le_antisymm ?_ ?_
  · have h := bestWeightedPolyError_le_weightedLpNorm (jacobiWeight 0 0) 1 0 (fun t : ℝ ↦ t)
    simpa [weightedL1Norm_def, hw1, hid_abs] using h
  · refine le_bestWeightedPolyError_iff.mpr fun P hP ↦ ?_
    have hP_eq : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hP
    set c : ℝ := P.coeff 0
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ |t - c|) volume (-1) 1 :=
      (continuous_id.sub continuous_const).abs.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ |t + c|) volume (-1) 1 :=
      (continuous_id.add continuous_const).abs.intervalIntegrable _ _
    have hsym : ∫ t in (-1 : ℝ)..1, |t + c| = ∫ t in (-1 : ℝ)..1, |t - c| := by
      have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) (fun t ↦ |t - c|)
      simp only [neg_neg] at hc
      have heq : (fun t : ℝ ↦ |-t - c|) = fun t : ℝ ↦ |t + c| := by
        ext t; rw [show -t - c = -(t + c) by ring, abs_neg]
      rw [heq] at hc
      exact hc
    have hmono : ∫ t in (-1 : ℝ)..1, 2 * |t| ≤
        ∫ t in (-1 : ℝ)..1, (|t - c| + |t + c|) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_const.mul continuous_abs).intervalIntegrable _ _) (hint1.add hint2) ?_
      intro t _
      calc 2 * |t| = |(t - c) + (t + c)| := by
            rw [show (t - c) + (t + c) = (2 : ℝ) * t by ring, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ |t - c| + |t + c| := abs_add_le _ _
    rw [intervalIntegral.integral_const_mul, hid_abs,
      intervalIntegral.integral_add hint1 hint2, hsym] at hmono
    have hle : 1 ≤ ∫ t in (-1 : ℝ)..1, |t - c| := by linarith
    simpa [weightedL1Norm_def, hP_eq, hw1] using hle

end Polynomial
end
