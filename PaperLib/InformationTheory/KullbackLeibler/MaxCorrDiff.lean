/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Maximal Correlation Difference and Spectral Characterization

Definition of the maximal correlation difference `InformationTheory.maxCorrDiff` (and its measure
counterpart `InformationTheory.measureMaxCorrDiff`) between two joint distributions on finite
alphabets with shared marginals, the bounded-function expectation difference bound
`InformationTheory.abs_expect_mul_sub_expect_mul_le_maxCorrDiff`, and the exact spectral
characterizations in terms of the largest eigenvalue of $K^\top K$
(`InformationTheory.maxCorrDiff_eq_sqrt_eigenvalue`) and largest singular value of $K$
(`InformationTheory.maxCorrDiff_eq_singularValue`) for the normalized correlation-difference
matrix `InformationTheory.corrDiffMatrix`. All results are proved unconditionally under standard
Lean axioms.

## Main definitions

* `InformationTheory.corrDiffMatrix`: normalized correlation-difference matrix $K(P_0, P_1)$.
* `InformationTheory.maxCorrDiffSet`, `InformationTheory.maxCorrDiff`: feasible set and maximal
  correlation difference between two joint `PMF`s on a finite product.
* `InformationTheory.measureMaxCorrDiffSet`, `InformationTheory.measureMaxCorrDiff`:
  measure-theoretic formulation of maximal correlation difference on finite measurable spaces.

## Main results

* `InformationTheory.measureMaxCorrDiff_toMeasure_eq`: agreement of `measureMaxCorrDiff` with
  `maxCorrDiff` on `PMF` pushforward measures.
* `InformationTheory.bddAbove_maxCorrDiffSet`, `InformationTheory.maxCorrDiff_nonneg`,
  `InformationTheory.maxCorrDiff_self`, `InformationTheory.maxCorrDiff_comm`: basic bounds,
  nonnegativity, reflexivity, and symmetry under shared marginals.
* `InformationTheory.abs_expect_mul_sub_expect_mul_le_maxCorrDiff`,
  `InformationTheory.abs_integral_mul_sub_integral_mul_le_measureMaxCorrDiff`: bounded-function
  bilinear expectation and integral difference inequalities.
* `InformationTheory.maxCorrDiff_eq_sqrt_eigenvalue`,
  `InformationTheory.maxCorrDiff_eq_singularValue`: exact spectral characterizations as
  $\sqrt{\lambda_0(K^\top K)}$ and $\sigma_0(K)$.

## References

* H. O. Hirschfeld, *A connection between correlation and contingency*, Math. Proc. Cambridge
  Philos. Soc. **31** (1935), 520–524, DOI: `10.1017/s0305004100013517`.
* H. Gebelein, *Das statistische Problem der Korrelation als Variations- und Eigenwertproblem
  und sein Zusammenhang mit der Ausgleichsrechnung*, Z. Angew. Math. Mech. **21** (1941),
  364–379, DOI: `10.1002/zamm.19410210604`.
* A. Rényi, *On measures of dependence*, Acta Math. Acad. Sci. Hungar. **10** (1959), 441–451,
  DOI: `10.1007/bf02024507`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI: `10.1017/cbo9781139020411`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory
  of Independence*, Oxford University Press, 2013,
  DOI: `10.1093/acprof:oso/9780199535255.001.0001`.
* Jun Chen, Shun Watanabe, Lei Yu, *On The Most Discriminative Boolean Functions for Correlated
  Sources*, arXiv:2607.28162 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal

namespace InformationTheory

section MaxCorrDiff

/-! ### Private marginal, centering, and Euclidean-space helpers -/

private lemma toMeasure_fst_real_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] (P : PMF (α × β)) (x : α) :
    P.toMeasure.fst.real {x} = (P.map Prod.fst x).toReal := by
  rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private lemma toMeasure_snd_real_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (P : PMF (α × β)) (y : β) :
    P.toMeasure.snd.real {y} = (P.map Prod.snd y).toReal := by
  rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private lemma prod_toReal_eq_zero_of_fst_eq_zero {α β : Type*} {P₀ P₁ : PMF (α × β)}
    (hfst : P₀.map Prod.fst = P₁.map Prod.fst) {x : α}
    (hx : (P₀.map Prod.fst x).toReal = 0) (y : β) :
    (P₀ (x, y)).toReal = 0 ∧ (P₁ (x, y)).toReal = 0 := by
  have hle : ∀ P : PMF (α × β), (P (x, y)).toReal ≤ (P.map Prod.fst x).toReal := fun P ↦ by
    have hsum := PMF.map_fst_apply P x
    have htop : (∑' j, P (x, j)) ≠ ∞ := by rw [← hsum]; exact (P.map Prod.fst).apply_ne_top x
    rw [hsum]
    exact ENNReal.toReal_mono htop (le_tsum (fun j ↦ P (x, j)) y)
  exact ⟨le_antisymm ((hle P₀).trans_eq hx) ENNReal.toReal_nonneg,
    le_antisymm ((hle P₁).trans_eq (by rw [← hfst, hx])) ENNReal.toReal_nonneg⟩

private lemma prod_toReal_eq_zero_of_snd_eq_zero {α β : Type*} {P₀ P₁ : PMF (α × β)}
    (hsnd : P₀.map Prod.snd = P₁.map Prod.snd) {y : β}
    (hy : (P₀.map Prod.snd y).toReal = 0) (x : α) :
    (P₀ (x, y)).toReal = 0 ∧ (P₁ (x, y)).toReal = 0 := by
  have hle : ∀ P : PMF (α × β), (P (x, y)).toReal ≤ (P.map Prod.snd y).toReal := fun P ↦ by
    have hsum := PMF.map_snd_apply P y
    have htop : (∑' i, P (i, y)) ≠ ∞ := by rw [← hsum]; exact (P.map Prod.snd).apply_ne_top y
    rw [hsum]
    exact ENNReal.toReal_mono htop (le_tsum (fun i ↦ P (i, y)) x)
  exact ⟨le_antisymm ((hle P₀).trans_eq hy) ENNReal.toReal_nonneg,
    le_antisymm ((hle P₁).trans_eq (by rw [← hsnd, hy])) ENNReal.toReal_nonneg⟩

/-- The **normalized correlation-difference matrix** of two joint `PMF`s `P₀, P₁ : PMF (α × β)`,
with `(x, y)`-entry `((P₀ (x, y)).toReal - (P₁ (x, y)).toReal) / √((P₀.map Prod.fst x).toReal *
(P₀.map Prod.snd y).toReal)`. -/
@[expose]
def corrDiffMatrix {α β : Type*} (P₀ P₁ : PMF (α × β)) : Matrix α β ℝ :=
  Matrix.of fun x y ↦
    ((P₀ (x, y)).toReal - (P₁ (x, y)).toReal) /
      Real.sqrt ((P₀.map Prod.fst x).toReal * (P₀.map Prod.snd y).toReal)

/-- Entrywise evaluation of `InformationTheory.corrDiffMatrix`. -/
@[simp]
theorem corrDiffMatrix_apply {α β : Type*} (P₀ P₁ : PMF (α × β)) (x : α) (y : β) :
    corrDiffMatrix P₀ P₁ x y =
      ((P₀ (x, y)).toReal - (P₁ (x, y)).toReal) /
        Real.sqrt ((P₀.map Prod.fst x).toReal * (P₀.map Prod.snd y).toReal) := rfl

private lemma sqrt_mul_corrDiffMatrix_eq {α β : Type*} {P₀ P₁ : PMF (α × β)}
    (hfst : P₀.map Prod.fst = P₁.map Prod.fst)
    (hsnd : P₀.map Prod.snd = P₁.map Prod.snd) (x : α) (y : β) :
    Real.sqrt ((P₀.map Prod.fst x).toReal) * corrDiffMatrix P₀ P₁ x y *
        Real.sqrt ((P₀.map Prod.snd y).toReal) =
      (P₀ (x, y)).toReal - (P₁ (x, y)).toReal := by
  rw [corrDiffMatrix_apply]
  rcases (ENNReal.toReal_nonneg (a := P₀.map Prod.fst x)).eq_or_lt with hx0 | hx_pos
  · obtain ⟨hp0, hp1⟩ := prod_toReal_eq_zero_of_fst_eq_zero hfst hx0.symm y
    rw [← hx0, Real.sqrt_zero, zero_mul, zero_mul, hp0, hp1, sub_self]
  · rcases (ENNReal.toReal_nonneg (a := P₀.map Prod.snd y)).eq_or_lt with hy0 | hy_pos
    · obtain ⟨hp0, hp1⟩ := prod_toReal_eq_zero_of_snd_eq_zero hsnd hy0.symm x
      rw [← hy0, Real.sqrt_zero, mul_zero, hp0, hp1, sub_self]
    · have hsx : Real.sqrt ((P₀.map Prod.fst x).toReal) ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
      have hsy : Real.sqrt ((P₀.map Prod.snd y).toReal) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
      rw [Real.sqrt_mul hx_pos.le]
      field_simp

private lemma corrDiffMatrix_eq_zero_of_fst_eq_zero {α β : Type*} (P₀ P₁ : PMF (α × β)) {x : α}
    (hx : (P₀.map Prod.fst x).toReal = 0) (y : β) :
    corrDiffMatrix P₀ P₁ x y = 0 := by
  rw [corrDiffMatrix_apply, hx, zero_mul, Real.sqrt_zero, div_zero]

private lemma corrDiffMatrix_eq_zero_of_snd_eq_zero {α β : Type*} (P₀ P₁ : PMF (α × β)) {y : β}
    (hy : (P₀.map Prod.snd y).toReal = 0) (x : α) :
    corrDiffMatrix P₀ P₁ x y = 0 := by
  rw [corrDiffMatrix_apply, hy, mul_zero, Real.sqrt_zero, div_zero]

private lemma sum_prod_fst_toReal {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF (α × β)) (h : α → ℝ) :
    ∑ p : α × β, (P p).toReal * h p.1 = ∑ x, (P.map Prod.fst x).toReal * h x := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change ∑ y : β, (P (x, y)).toReal * h x = (P.map Prod.fst x).toReal * h x
  rw [← Finset.sum_mul, PMF.map_fst_apply_fintype,
    ENNReal.toReal_sum (fun y _ ↦ P.apply_ne_top (x, y))]

private lemma sum_prod_snd_toReal {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF (α × β)) (h : β → ℝ) :
    ∑ p : α × β, (P p).toReal * h p.2 = ∑ y, (P.map Prod.snd y).toReal * h y := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change ∑ x : α, (P (x, y)).toReal * h y = (P.map Prod.snd y).toReal * h y
  rw [← Finset.sum_mul, PMF.map_snd_apply_fintype,
    ENNReal.toReal_sum (fun x _ ↦ P.apply_ne_top (x, y))]

private lemma sum_centered_eq_zero {γ : Type*} [Fintype γ] (p : PMF γ) (f : γ → ℝ) :
    ∑ x, (p x).toReal * (f x - ∑ z, (p z).toReal * f z) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
    sub_self]

private lemma sum_centered_sq_le_one {γ : Type*} [Fintype γ] (p : PMF γ) (f : γ → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    ∑ x, (p x).toReal * (f x - ∑ z, (p z).toReal * f z) ^ 2 ≤ 1 := by
  set m : ℝ := ∑ z, (p z).toReal * f z
  have hp1 : ∑ x, (p x).toReal = 1 := PMF.sum_toReal_eq_one p
  have hvar : ∑ x, (p x).toReal * (f x - m) ^ 2 = (∑ x, (p x).toReal * f x ^ 2) - m ^ 2 := by
    have hexp : ∑ x, (p x).toReal * (f x - m) ^ 2 =
        (∑ x, (p x).toReal * f x ^ 2) - 2 * m * (∑ x, (p x).toReal * f x) +
          m ^ 2 * (∑ x, (p x).toReal) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hexp, hp1]
    change (∑ x, (p x).toReal * f x ^ 2) - 2 * m * m + m ^ 2 * 1 =
      (∑ x, (p x).toReal * f x ^ 2) - m ^ 2
    ring
  have hf2 : ∑ x, (p x).toReal * f x ^ 2 ≤ 1 := by
    calc ∑ x, (p x).toReal * f x ^ 2
        ≤ ∑ x, (p x).toReal * 1 := Finset.sum_le_sum fun x _ ↦ by
          have hsq : f x ^ 2 ≤ 1 := by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
          exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
      _ = 1 := by simp [hp1]
  nlinarith [sq_nonneg m]

private lemma sum_div_sqrt_eq_zero {γ : Type*} [Fintype γ] (p : PMF γ) (f : γ → ℝ)
    (hmean : ∑ x, (p x).toReal * f x = 0) (s : ℝ) :
    ∑ x, (p x).toReal * (f x / s) = 0 := by
  simp_rw [mul_div_assoc', ← Finset.sum_div, hmean, zero_div]

private lemma sum_div_sqrt_sq_eq_one {γ : Type*} [Fintype γ] (p : PMF γ) (f : γ → ℝ)
    (hv_pos : 0 < ∑ x, (p x).toReal * f x ^ 2) :
    ∑ x, (p x).toReal * (f x / Real.sqrt (∑ z, (p z).toReal * f z ^ 2)) ^ 2 = 1 := by
  set v : ℝ := ∑ x, (p x).toReal * f x ^ 2
  have hdiv : ∑ x, (p x).toReal * (f x / Real.sqrt v) ^ 2 = v / Real.sqrt v ^ 2 := by
    simp_rw [div_pow, mul_div_assoc', ← Finset.sum_div]
    rfl
  rw [hdiv, Real.sq_sqrt hv_pos.le, div_self hv_pos.ne']

private lemma sum_sqrt_mul_corrDiffMatrix {α β : Type*} [Fintype α]
    {P₀ P₁ : PMF (α × β)}
    (hfst : P₀.map Prod.fst = P₁.map Prod.fst)
    (hsnd : P₀.map Prod.snd = P₁.map Prod.snd) (y : β) :
    ∑ x, Real.sqrt ((P₀.map Prod.fst x).toReal) * corrDiffMatrix P₀ P₁ x y = 0 := by
  rcases (ENNReal.toReal_nonneg (a := P₀.map Prod.snd y)).eq_or_lt with hy0 | hy_pos
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [corrDiffMatrix_eq_zero_of_snd_eq_zero P₀ P₁ hy0.symm x, mul_zero]
  · have hsy : Real.sqrt ((P₀.map Prod.snd y).toReal) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
    have hmul :
        (∑ x, Real.sqrt ((P₀.map Prod.fst x).toReal) * corrDiffMatrix P₀ P₁ x y) *
          Real.sqrt ((P₀.map Prod.snd y).toReal) = 0 := by
      rw [Finset.sum_mul]
      simp_rw [sqrt_mul_corrDiffMatrix_eq hfst hsnd, Finset.sum_sub_distrib,
        ← ENNReal.toReal_sum (fun x _ ↦ P₀.apply_ne_top (x, y)),
        ← ENNReal.toReal_sum (fun x _ ↦ P₁.apply_ne_top (x, y)),
        ← PMF.map_snd_apply_fintype, hsnd, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right hsy

private lemma sum_corrDiffMatrix_mul_sqrt {α β : Type*} [Fintype β]
    {P₀ P₁ : PMF (α × β)}
    (hfst : P₀.map Prod.fst = P₁.map Prod.fst)
    (hsnd : P₀.map Prod.snd = P₁.map Prod.snd) (x : α) :
    ∑ y, corrDiffMatrix P₀ P₁ x y * Real.sqrt ((P₀.map Prod.snd y).toReal) = 0 := by
  rcases (ENNReal.toReal_nonneg (a := P₀.map Prod.fst x)).eq_or_lt with hx0 | hx_pos
  · refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [corrDiffMatrix_eq_zero_of_fst_eq_zero P₀ P₁ hx0.symm y, zero_mul]
  · have hsx : Real.sqrt ((P₀.map Prod.fst x).toReal) ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    have hmul :
        Real.sqrt ((P₀.map Prod.fst x).toReal) *
          (∑ y, corrDiffMatrix P₀ P₁ x y * Real.sqrt ((P₀.map Prod.snd y).toReal)) = 0 := by
      rw [Finset.mul_sum]
      simp_rw [← mul_assoc, sqrt_mul_corrDiffMatrix_eq hfst hsnd, Finset.sum_sub_distrib,
        ← ENNReal.toReal_sum (fun y _ ↦ P₀.apply_ne_top (x, y)),
        ← ENNReal.toReal_sum (fun y _ ↦ P₁.apply_ne_top (x, y)),
        ← PMF.map_fst_apply_fintype, hfst, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hsx

private lemma toEuclideanLin_ofLp_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin v).ofLp i = ∑ j, A i j * v.ofLp j :=
  rfl

private lemma toEuclideanLin_transpose_mul_self {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    (Aᵀ * A).toEuclideanLin = A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin := by
  classical
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  ext v x
  rw [LinearMap.comp_apply]
  change ((Aᵀ * A).toEuclideanLin v).ofLp x = (Aᵀ.toEuclideanLin (A.toEuclideanLin v)).ofLp x
  rw [toEuclideanLin_ofLp_apply (Aᵀ * A) v x, toEuclideanLin_ofLp_apply Aᵀ (A.toEuclideanLin v) x]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, toEuclideanLin_ofLp_apply A v _,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma norm_toEuclideanLin_sq_le_eigenvalue_mul_norm_sq {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix m n ℝ)
    (hM : (Aᵀ * A).IsHermitian) (v : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin v‖ ^ 2 ≤ hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖v‖ ^ 2 := by
  set T : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n := (Aᵀ * A).toEuclideanLin
  have hT_symm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hquad : inner ℝ v (T v) = ‖A.toEuclideanLin v‖ ^ 2 := by
    rw [show T = A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin from
      toEuclideanLin_transpose_mul_self A,
      LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  let b := hT_symm.eigenvectorBasis finrank_euclideanSpace
  have hinner : inner ℝ v (T v) = ∑ i, hM.eigenvalues₀ i * (b.repr v i) ^ 2 := by
    rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heig : hT_symm.eigenvalues finrank_euclideanSpace i = hM.eigenvalues₀ i := rfl
    have hcoord : (hT_symm.eigenvectorBasis finrank_euclideanSpace).repr v i = b.repr v i := rfl
    have hcoord_T :
        (hT_symm.eigenvectorBasis finrank_euclideanSpace).repr (T v) i = b.repr (T v) i := rfl
    have hinner_b : b.repr (T v) i = hM.eigenvalues₀ i * b.repr v i := by
      simpa only [heig, hcoord, hcoord_T, RCLike.ofReal_real_eq_id, id] using
        hT_symm.eigenvectorBasis_apply_self_apply finrank_euclideanSpace v i
    change b.repr (T v) i * b.repr v i = hM.eigenvalues₀ i * b.repr v i ^ 2
    rw [hinner_b]
    ring
  have hnorm : ‖v‖ ^ 2 = ∑ i, (b.repr v i) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  rw [← hquad, hinner, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone (Fin.zero_le i)) (sq_nonneg _)

private lemma norm_eq_one_iff_sum_mul_sq_eq_one {γ : Type*} [Fintype γ] (p : PMF γ)
    (f : γ → ℝ) (u : EuclideanSpace ℝ γ)
    (hu : ∀ x, Real.sqrt (p x).toReal * f x = u.ofLp x) :
    ‖u‖ = 1 ↔ ∑ x, (p x).toReal * f x ^ 2 = 1 := by
  have hsq : ‖u‖ ^ 2 = ∑ x, (p x).toReal * f x ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    change (u.ofLp x) ^ 2 = (p x).toReal * f x ^ 2
    rw [← hu x, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, hsq]

private lemma inner_toEuclideanLin_corrDiffMatrix {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {P₀ P₁ : PMF (α × β)}
    (hfst : P₀.map Prod.fst = P₁.map Prod.fst) (hsnd : P₀.map Prod.snd = P₁.map Prod.snd)
    {f : α → ℝ} {g : β → ℝ} {u : EuclideanSpace ℝ α} {v : EuclideanSpace ℝ β}
    (hu : ∀ x, Real.sqrt (P₀.map Prod.fst x).toReal * f x = u.ofLp x)
    (hv : ∀ y, Real.sqrt (P₀.map Prod.snd y).toReal * g y = v.ofLp y) :
    inner ℝ u ((corrDiffMatrix P₀ P₁).toEuclideanLin v) =
      ∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * f p.1 * g p.2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Fintype.sum_prod_type]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toEuclideanLin_ofLp_apply (corrDiffMatrix P₀ P₁) v x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← hu x, ← hv y]
  linear_combination (f x * g y) * sqrt_mul_corrDiffMatrix_eq hfst hsnd x y

/-! ### Maximal correlation difference definitions and basic properties -/

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The set of absolute bilinear expectation differences
`|(∑ p, ((P₀ p).toReal - (P₁ p).toReal) * f p.1 * g p.2)|` over all zero-mean unit-variance pairs
`(f, g)` under the marginals of `P₀`. -/
@[expose]
def maxCorrDiffSet (P₀ P₁ : PMF (α × β)) : Set ℝ :=
  { r : ℝ | ∃ (f : α → ℝ) (g : β → ℝ),
    (∑ x, (P₀.map Prod.fst x).toReal * f x = 0) ∧
    (∑ y, (P₀.map Prod.snd y).toReal * g y = 0) ∧
    (∑ x, (P₀.map Prod.fst x).toReal * f x ^ 2 = 1) ∧
    (∑ y, (P₀.map Prod.snd y).toReal * g y ^ 2 = 1) ∧
    r = |∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * f p.1 * g p.2| }

/-- The **maximal correlation difference** (MCD) between two joint `PMF`s `P₀, P₁ : PMF (α × β)`,
defined as the supremum of `|E_{P₀}[f(X)g(Y)] - E_{P₁}[f(X)g(Y)]|` over zero-mean unit-variance
functions `(f, g)` under the marginals of `P₀`. -/
@[expose]
def maxCorrDiff (P₀ P₁ : PMF (α × β)) : ℝ :=
  sSup (maxCorrDiffSet P₀ P₁)

/-- Definitional unfolding of `InformationTheory.maxCorrDiff`. -/
theorem maxCorrDiff_def (P₀ P₁ : PMF (α × β)) :
    maxCorrDiff P₀ P₁ = sSup (maxCorrDiffSet P₀ P₁) := rfl

/-- The set of absolute bilinear integral differences
`|(∑ p, (P₀.real {p} - P₁.real {p}) * f p.1 * g p.2)|` over all zero-mean unit-variance pairs
`(f, g)` under `(P₀.fst, P₀.snd)`. -/
@[expose]
def measureMaxCorrDiffSet [MeasurableSpace α] [MeasurableSpace β]
    (P₀ P₁ : Measure (α × β)) : Set ℝ :=
  { r : ℝ | ∃ (f : α → ℝ) (g : β → ℝ),
    (∑ x, P₀.fst.real {x} * f x = 0) ∧
    (∑ y, P₀.snd.real {y} * g y = 0) ∧
    (∑ x, P₀.fst.real {x} * f x ^ 2 = 1) ∧
    (∑ y, P₀.snd.real {y} * g y ^ 2 = 1) ∧
    r = |∑ p : α × β, (P₀.real {p} - P₁.real {p}) * f p.1 * g p.2| }

/-- The **maximal correlation difference** between two joint measures `P₀, P₁ : Measure (α × β)`
on finite types. -/
@[expose]
def measureMaxCorrDiff [MeasurableSpace α] [MeasurableSpace β]
    (P₀ P₁ : Measure (α × β)) : ℝ :=
  sSup (measureMaxCorrDiffSet P₀ P₁)

/-- Definitional unfolding of `InformationTheory.measureMaxCorrDiff`. -/
theorem measureMaxCorrDiff_def [MeasurableSpace α] [MeasurableSpace β]
    (P₀ P₁ : Measure (α × β)) :
    measureMaxCorrDiff P₀ P₁ = sSup (measureMaxCorrDiffSet P₀ P₁) := rfl

/-- On `PMF` pushforward measures `P₀.toMeasure` and `P₁.toMeasure`, `measureMaxCorrDiff` agrees
with `maxCorrDiff`. -/
theorem measureMaxCorrDiff_toMeasure_eq [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P₀ P₁ : PMF (α × β)) :
    measureMaxCorrDiff P₀.toMeasure P₁.toMeasure = maxCorrDiff P₀ P₁ := by
  have hsing : ∀ (P : PMF (α × β)) (p : α × β), P.toMeasure.real {p} = (P p).toReal :=
    fun P p ↦ by rw [Measure.real, PMF.toMeasure_apply_singleton P p (measurableSet_singleton p)]
  rw [measureMaxCorrDiff_def, maxCorrDiff_def]
  congr 1
  ext r
  simp only [measureMaxCorrDiffSet, maxCorrDiffSet, toMeasure_fst_real_singleton,
    toMeasure_snd_real_singleton, hsing]

/-- When `P₀` and `P₁` have matching marginals, `maxCorrDiffSet P₀ P₁` is bounded above (by `2`). -/
theorem bddAbove_maxCorrDiffSet {P₀ P₁ : PMF (α × β)}
    (hfst : P₀.map Prod.fst = P₁.map Prod.fst)
    (hsnd : P₀.map Prod.snd = P₁.map Prod.snd) :
    BddAbove (maxCorrDiffSet P₀ P₁) := by
  refine ⟨2, ?_⟩
  rintro r ⟨f, g, _, _, hf2, hg2, rfl⟩
  have hpoint : ∀ p : α × β,
      |((P₀ p).toReal - (P₁ p).toReal) * f p.1 * g p.2| ≤
        ((P₀ p).toReal + (P₁ p).toReal) * ((f p.1 ^ 2 + g p.2 ^ 2) / 2) := fun p ↦ by
    have hdiff : |(P₀ p).toReal - (P₁ p).toReal| ≤ (P₀ p).toReal + (P₁ p).toReal :=
      (abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
    have hfg : |f p.1| * |g p.2| ≤ (f p.1 ^ 2 + g p.2 ^ 2) / 2 := by
      nlinarith [sq_nonneg (|f p.1| - |g p.2|), sq_abs (f p.1), sq_abs (g p.2)]
    calc |((P₀ p).toReal - (P₁ p).toReal) * f p.1 * g p.2|
        = |(P₀ p).toReal - (P₁ p).toReal| * (|f p.1| * |g p.2|) := by
          rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ ((P₀ p).toReal + (P₁ p).toReal) * ((f p.1 ^ 2 + g p.2 ^ 2) / 2) :=
          mul_le_mul hdiff hfg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  have hsum_le : |∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * f p.1 * g p.2| ≤
      ∑ p : α × β, ((P₀ p).toReal + (P₁ p).toReal) * ((f p.1 ^ 2 + g p.2 ^ 2) / 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ hpoint p)
  have hsum_eq :
      ∑ p : α × β, ((P₀ p).toReal + (P₁ p).toReal) * ((f p.1 ^ 2 + g p.2 ^ 2) / 2) =
      ((∑ p : α × β, (P₀ p).toReal * f p.1 ^ 2 + ∑ p : α × β, (P₁ p).toReal * f p.1 ^ 2) +
       (∑ p : α × β, (P₀ p).toReal * g p.2 ^ 2 + ∑ p : α × β, (P₁ p).toReal * g p.2 ^ 2)) / 2 := by
    simp_rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum_eq, sum_prod_fst_toReal P₀ (fun x ↦ f x ^ 2),
    sum_prod_fst_toReal P₁ (fun x ↦ f x ^ 2), ← hfst, hf2,
    sum_prod_snd_toReal P₀ (fun y ↦ g y ^ 2),
    sum_prod_snd_toReal P₁ (fun y ↦ g y ^ 2), ← hsnd, hg2] at hsum_le
  linarith

/-- Maximal correlation difference is always nonnegative. -/
theorem maxCorrDiff_nonneg (P₀ P₁ : PMF (α × β)) : 0 ≤ maxCorrDiff P₀ P₁ :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- The maximal correlation difference between any joint `PMF` and itself is zero. -/
@[simp]
theorem maxCorrDiff_self (P₀ : PMF (α × β)) : maxCorrDiff P₀ P₀ = 0 :=
  le_antisymm (Real.sSup_le (fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ by simp [hr]) le_rfl)
    (maxCorrDiff_nonneg P₀ P₀)

/-- Symmetry of maximal correlation difference when `P₀` and `P₁` share both marginals. -/
theorem maxCorrDiff_comm {P₀ P₁ : PMF (α × β)}
    (hfst : P₀.map Prod.fst = P₁.map Prod.fst)
    (hsnd : P₀.map Prod.snd = P₁.map Prod.snd) :
    maxCorrDiff P₀ P₁ = maxCorrDiff P₁ P₀ := by
  rw [maxCorrDiff_def, maxCorrDiff_def]
  congr 1
  ext r
  refine exists₂_congr fun f g ↦ ?_
  rw [hfst, hsnd]
  have habs : |∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * f p.1 * g p.2| =
      |∑ p : α × β, ((P₁ p).toReal - (P₀ p).toReal) * f p.1 * g p.2| := by
    rw [← abs_neg, ← Finset.sum_neg_distrib]
    exact congrArg abs (Finset.sum_congr rfl fun p _ ↦ by ring)
  rw [habs]

/-! ### Bounded-function expectation and integral difference bounds -/

/-- **Bounded-function expectation difference bound**: if `P₀, P₁ : PMF (α × β)` have identical
marginals and `|f x| ≤ 1`, `|g y| ≤ 1` everywhere, then
`|E_{P₀}[f(X)g(Y)] - E_{P₁}[f(X)g(Y)]| ≤ maxCorrDiff P₀ P₁`. -/
theorem abs_expect_mul_sub_expect_mul_le_maxCorrDiff {P₀ P₁ : PMF (α × β)}
    (hfst : P₀.map Prod.fst = P₁.map Prod.fst)
    (hsnd : P₀.map Prod.snd = P₁.map Prod.snd)
    (f : α → ℝ) (g : β → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    |∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * f p.1 * g p.2| ≤ maxCorrDiff P₀ P₁ := by
  let px : PMF α := P₀.map Prod.fst
  let py : PMF β := P₀.map Prod.snd
  set mf : ℝ := ∑ x, (px x).toReal * f x
  set mg : ℝ := ∑ y, (py y).toReal * g y
  set ft : α → ℝ := fun x ↦ f x - mf
  set gt : β → ℝ := fun y ↦ g y - mg
  -- Step 1: Center `f` and `g` without changing the bilinear expectation difference.
  have hcenter :
      ∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * f p.1 * g p.2 =
        ∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * ft p.1 * gt p.2 := by
    have h1 : ∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * f p.1 = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, sum_prod_fst_toReal, hfst, sub_self]
    have h2 : ∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * g p.2 = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, sum_prod_snd_toReal, hsnd, sub_self]
    have h3 : ∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) = 0 := by
      rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, sub_self]
    have hexp :
        ∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * ft p.1 * gt p.2 =
          (∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * f p.1 * g p.2) -
            mg * (∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * f p.1) -
            mf * (∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * g p.2) +
            mf * mg * (∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by dsimp [ft, gt]; ring
    rw [hexp, h1, h2, h3]
    ring
  -- Step 2: Bound the centered variances by `1` and handle degenerate zero-variance cases.
  set vf : ℝ := ∑ x, (px x).toReal * ft x ^ 2
  set vg : ℝ := ∑ y, (py y).toReal * gt y ^ 2
  have hvf_nonneg : 0 ≤ vf :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hvg_nonneg : 0 ≤ vg :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  rcases hvf_nonneg.eq_or_lt with hvf0 | hvf_pos
  · have hzero : ∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * ft p.1 * gt p.2 = 0 := by
      refine Finset.sum_eq_zero fun ⟨x, y⟩ _ ↦ ?_
      have hterm : (px x).toReal * ft x ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))).mp hvf0.symm x
        (Finset.mem_univ x)
      rcases mul_eq_zero.mp hterm with hpx0 | hft0
      · obtain ⟨hp0, hp1⟩ := prod_toReal_eq_zero_of_fst_eq_zero hfst hpx0 y
        simp [hp0, hp1]
      · simp [sq_eq_zero_iff.mp hft0]
    rw [hcenter, hzero, abs_zero]
    exact maxCorrDiff_nonneg P₀ P₁
  · rcases hvg_nonneg.eq_or_lt with hvg0 | hvg_pos
    · have hzero : ∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * ft p.1 * gt p.2 = 0 := by
        refine Finset.sum_eq_zero fun ⟨x, y⟩ _ ↦ ?_
        have hterm : (py y).toReal * gt y ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun y' _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))).mp hvg0.symm y
          (Finset.mem_univ y)
        rcases mul_eq_zero.mp hterm with hpy0 | hgt0
        · obtain ⟨hp0, hp1⟩ := prod_toReal_eq_zero_of_snd_eq_zero hsnd hpy0 x
          simp [hp0, hp1]
        · simp [sq_eq_zero_iff.mp hgt0]
      rw [hcenter, hzero, abs_zero]
      exact maxCorrDiff_nonneg P₀ P₁
    · -- Step 3: Normalize `ft` and `gt` to unit variance and apply `le_csSup`.
      set sf : ℝ := Real.sqrt vf
      set sg : ℝ := Real.sqrt vg
      have hsf_pos : 0 < sf := Real.sqrt_pos.mpr hvf_pos
      have hsg_pos : 0 < sg := Real.sqrt_pos.mpr hvg_pos
      have hsf_le : sf ≤ 1 := Real.sqrt_le_one.mpr (sum_centered_sq_le_one px f hf)
      have hsg_le : sg ≤ 1 := Real.sqrt_le_one.mpr (sum_centered_sq_le_one py g hg)
      set fh : α → ℝ := fun x ↦ ft x / sf
      set gh : β → ℝ := fun y ↦ gt y / sg
      set r : ℝ := |∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * fh p.1 * gh p.2|
      have hr_mem : r ∈ maxCorrDiffSet P₀ P₁ :=
        ⟨fh, gh, sum_div_sqrt_eq_zero px ft (sum_centered_eq_zero px f) sf,
          sum_div_sqrt_eq_zero py gt (sum_centered_eq_zero py g) sg,
          sum_div_sqrt_sq_eq_one px ft hvf_pos,
          sum_div_sqrt_sq_eq_one py gt hvg_pos, rfl⟩
      have hscale :
          |∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * ft p.1 * gt p.2| = sf * sg * r := by
        have hsum_scale :
            ∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * ft p.1 * gt p.2 =
              sf * sg * ∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * fh p.1 * gh p.2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp [fh, gh]
          field_simp [hsf_pos.ne', hsg_pos.ne']
        rw [hsum_scale, abs_mul, abs_of_pos (mul_pos hsf_pos hsg_pos)]
      rw [hcenter, hscale]
      calc sf * sg * r
          ≤ 1 * r := mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_right hsf_le hsg_pos.le).trans
                ((one_mul sg).trans_le hsg_le))
              (abs_nonneg _)
        _ = r := one_mul r
        _ ≤ maxCorrDiff P₀ P₁ := le_csSup (bddAbove_maxCorrDiffSet hfst hsnd) hr_mem

/-- **Bounded-function integral difference bound** on finite measurable spaces: if probability
measures `P₀, P₁ : Measure (α × β)` have identical marginals and `|f x| ≤ 1`, `|g y| ≤ 1`
everywhere, then `|∫ p, f p.1 * g p.2 ∂P₀ - ∫ p, f p.1 * g p.2 ∂P₁| ≤ measureMaxCorrDiff P₀ P₁`. -/
theorem abs_integral_mul_sub_integral_mul_le_measureMaxCorrDiff
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P₀ P₁ : Measure (α × β)} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hfst : P₀.fst = P₁.fst) (hsnd : P₀.snd = P₁.snd)
    (f : α → ℝ) (g : β → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    |∫ p, f p.1 * g p.2 ∂P₀ - ∫ p, f p.1 * g p.2 ∂P₁| ≤ measureMaxCorrDiff P₀ P₁ := by
  have hP₀ : P₀ = P₀.toPMF.toMeasure := P₀.toPMF_toMeasure.symm
  have hP₁ : P₁ = P₁.toPMF.toMeasure := P₁.toPMF_toMeasure.symm
  have hfst' : P₀.toPMF.map Prod.fst = P₁.toPMF.map Prod.fst := by
    rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map _ _ measurable_fst,
      ← PMF.toMeasure_map _ _ measurable_fst]
    simpa only [Measure.fst, ← hP₀, ← hP₁] using hfst
  have hsnd' : P₀.toPMF.map Prod.snd = P₁.toPMF.map Prod.snd := by
    rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map _ _ measurable_snd,
      ← PMF.toMeasure_map _ _ measurable_snd]
    simpa only [Measure.snd, ← hP₀, ← hP₁] using hsnd
  rw [hP₀, hP₁, measureMaxCorrDiff_toMeasure_eq, PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp_rw [smul_eq_mul, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ p : α × β, ((P₀.toPMF p).toReal * (f p.1 * g p.2) -
        (P₁.toPMF p).toReal * (f p.1 * g p.2))) =
      ∑ p : α × β, ((P₀.toPMF p).toReal - (P₁.toPMF p).toReal) * f p.1 * g p.2 :=
    Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum]
  exact abs_expect_mul_sub_expect_mul_le_maxCorrDiff hfst' hsnd' f g hf hg

/-! ### Spectral characterizations of maximal correlation difference -/

/-- **Spectral eigenvalue characterization of maximal correlation difference**: when `P₀` and `P₁`
share both marginals, `maxCorrDiff P₀ P₁` equals the square root of the largest eigenvalue of
`(corrDiffMatrix P₀ P₁)ᵀ * corrDiffMatrix P₀ P₁`. -/
theorem maxCorrDiff_eq_sqrt_eigenvalue [DecidableEq β] [Nonempty β]
    {P₀ P₁ : PMF (α × β)}
    (hfst : P₀.map Prod.fst = P₁.map Prod.fst)
    (hsnd : P₀.map Prod.snd = P₁.map Prod.snd)
    (hM : ((corrDiffMatrix P₀ P₁)ᵀ * corrDiffMatrix P₀ P₁).IsHermitian :=
      by simpa using Matrix.isHermitian_conjTranspose_mul_self _) :
    maxCorrDiff P₀ P₁ = Real.sqrt (hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  classical
  set A : Matrix α β ℝ := corrDiffMatrix P₀ P₁
  set M : Matrix β β ℝ := Aᵀ * A
  set lam₀ : ℝ := hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set T : EuclideanSpace ℝ β →ₗ[ℝ] EuclideanSpace ℝ β := M.toEuclideanLin
  have hT_symm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hT_eq : T = A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin :=
    toEuclideanLin_transpose_mul_self A
  -- Step 1: Upper bound `maxCorrDiff P₀ P₁ ≤ √lam₀` via Cauchy–Schwarz and the Rayleigh bound.
  have hle : maxCorrDiff P₀ P₁ ≤ Real.sqrt lam₀ := by
    refine Real.sSup_le (fun r ⟨f, g, _, _, hf2, hg2, hr⟩ ↦ ?_) (Real.sqrt_nonneg _)
    let u : EuclideanSpace ℝ α := WithLp.toLp 2 fun x ↦
      Real.sqrt ((P₀.map Prod.fst x).toReal) * f x
    let v : EuclideanSpace ℝ β := WithLp.toLp 2 fun y ↦
      Real.sqrt ((P₀.map Prod.snd y).toReal) * g y
    have hu_norm : ‖u‖ = 1 :=
      (norm_eq_one_iff_sum_mul_sq_eq_one (P₀.map Prod.fst) f u fun _ ↦ rfl).mpr hf2
    have hv_norm : ‖v‖ = 1 :=
      (norm_eq_one_iff_sum_mul_sq_eq_one (P₀.map Prod.snd) g v fun _ ↦ rfl).mpr hg2
    rw [hr, ← inner_toEuclideanLin_corrDiffMatrix hfst hsnd (u := u) (v := v) (fun _ ↦ rfl)
      (fun _ ↦ rfl)]
    calc |inner ℝ u (A.toEuclideanLin v)|
        ≤ ‖u‖ * ‖A.toEuclideanLin v‖ := abs_real_inner_le_norm _ _
      _ = ‖A.toEuclideanLin v‖ := by rw [hu_norm, one_mul]
      _ = Real.sqrt (‖A.toEuclideanLin v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (lam₀ * ‖v‖ ^ 2) :=
          Real.sqrt_le_sqrt (norm_toEuclideanLin_sq_le_eigenvalue_mul_norm_sq A hM v)
      _ = Real.sqrt lam₀ := by rw [hv_norm, one_pow, mul_one]
  refine le_antisymm hle ?_
  -- Step 2: Lower bound `√lam₀ ≤ maxCorrDiff P₀ P₁` by constructing an attaining pair `(f, g)`.
  rcases le_or_gt lam₀ 0 with hlam0 | hlam_pos
  · rw [Real.sqrt_eq_zero_of_nonpos hlam0]
    exact maxCorrDiff_nonneg P₀ P₁
  · let b := hT_symm.eigenvectorBasis finrank_euclideanSpace
    let v : EuclideanSpace ℝ β := b ⟨0, Fintype.card_pos⟩
    have hv_norm : ‖v‖ = 1 := b.orthonormal.norm_eq_one ⟨0, Fintype.card_pos⟩
    have hTv : T v = lam₀ • v := hT_symm.apply_eigenvectorBasis finrank_euclideanSpace _
    have hAv_sq : ‖A.toEuclideanLin v‖ ^ 2 = lam₀ := by
      have hquad : inner ℝ v (T v) = ‖A.toEuclideanLin v‖ ^ 2 := by
        rw [hT_eq, LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      rw [← hquad, hTv, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    have hslam_pos : 0 < Real.sqrt lam₀ := Real.sqrt_pos.mpr hlam_pos
    let u : EuclideanSpace ℝ α := (Real.sqrt lam₀)⁻¹ • A.toEuclideanLin v
    have hu_norm : ‖u‖ = 1 := by
      have hAv_norm : ‖A.toEuclideanLin v‖ = Real.sqrt lam₀ := by
        rw [← hAv_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hslam_pos.le), hAv_norm,
        inv_mul_cancel₀ hslam_pos.ne']
    have hv_eq : v = lam₀⁻¹ • T v := by
      rw [hTv, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
    -- Show `u` and `v` vanish on zero-probability marginal coordinates.
    have hu_fst_zero : ∀ x : α, (P₀.map Prod.fst x).toReal = 0 → u.ofLp x = 0 := fun x hx ↦ by
      change (Real.sqrt lam₀)⁻¹ * (A.toEuclideanLin v).ofLp x = 0
      rw [toEuclideanLin_ofLp_apply]
      have hsum0 : ∑ y, A x y * v.ofLp y = 0 := Finset.sum_eq_zero fun y _ ↦ by
        have hzero : A x y = 0 := corrDiffMatrix_eq_zero_of_fst_eq_zero P₀ P₁ hx y
        rw [hzero, zero_mul]
      rw [hsum0, mul_zero]
    have hv_snd_zero : ∀ y : β, (P₀.map Prod.snd y).toReal = 0 → v.ofLp y = 0 := fun y hy ↦ by
      have hv_y : v.ofLp y = lam₀⁻¹ * (M.toEuclideanLin v).ofLp y := by
        simpa [T, PiLp.smul_apply, smul_eq_mul] using congrArg (fun w ↦ w.ofLp y) hv_eq
      rw [hv_y, toEuclideanLin_ofLp_apply]
      have hsum0 : ∑ z, M y z * v.ofLp z = 0 := Finset.sum_eq_zero fun z _ ↦ by
        have hM0 : M y z = 0 := Finset.sum_eq_zero fun x _ ↦ by
          change A x y * A x z = 0
          have hzero : A x y = 0 := corrDiffMatrix_eq_zero_of_snd_eq_zero P₀ P₁ hy x
          rw [hzero, zero_mul]
        rw [hM0, zero_mul]
      rw [hsum0, mul_zero]
    let f : α → ℝ := fun x ↦
      if (P₀.map Prod.fst x).toReal = 0 then 0
      else u.ofLp x / Real.sqrt ((P₀.map Prod.fst x).toReal)
    let g : β → ℝ := fun y ↦
      if (P₀.map Prod.snd y).toReal = 0 then 0
      else v.ofLp y / Real.sqrt ((P₀.map Prod.snd y).toReal)
    have hsf_eq : ∀ x : α, Real.sqrt ((P₀.map Prod.fst x).toReal) * f x = u.ofLp x := fun x ↦ by
      dsimp only [f]
      split_ifs with hx
      · rw [hx, Real.sqrt_zero, mul_zero, (hu_fst_zero x hx).symm]
      · have hx_pos : 0 < (P₀.map Prod.fst x).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hx_pos).ne']
    have hsg_eq : ∀ y : β, Real.sqrt ((P₀.map Prod.snd y).toReal) * g y = v.ofLp y := fun y ↦ by
      dsimp only [g]
      split_ifs with hy
      · rw [hy, Real.sqrt_zero, mul_zero, (hv_snd_zero y hy).symm]
      · have hy_pos : 0 < (P₀.map Prod.snd y).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy)
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hy_pos).ne']
    -- Orthogonality of `u` and `v` to the square-root marginal vectors gives zero mean.
    let wx : EuclideanSpace ℝ α := WithLp.toLp 2 fun x ↦ Real.sqrt (P₀.map Prod.fst x).toReal
    let wy : EuclideanSpace ℝ β := WithLp.toLp 2 fun y ↦ Real.sqrt (P₀.map Prod.snd y).toReal
    have hAwx : A.toEuclideanLin.adjoint wx = 0 := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      ext y
      change (Aᵀ.toEuclideanLin wx).ofLp y = 0
      rw [toEuclideanLin_ofLp_apply]
      have hcol : ∑ j, Aᵀ y j * wx.ofLp j =
          ∑ x, Real.sqrt (P₀.map Prod.fst x).toReal * corrDiffMatrix P₀ P₁ x y :=
        Finset.sum_congr rfl fun x _ ↦ by
          change A x y * Real.sqrt (P₀.map Prod.fst x).toReal = _
          rw [mul_comm]
      rw [hcol]
      exact sum_sqrt_mul_corrDiffMatrix hfst hsnd y
    have hAwy : A.toEuclideanLin wy = 0 := by
      ext x
      change (A.toEuclideanLin wy).ofLp x = 0
      rw [toEuclideanLin_ofLp_apply]
      exact sum_corrDiffMatrix_mul_sqrt hfst hsnd x
    have hf_mean : ∑ x, (P₀.map Prod.fst x).toReal * f x = 0 := by
      have hinner_eq : ∑ x, (P₀.map Prod.fst x).toReal * f x = inner ℝ wx u := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        calc (P₀.map Prod.fst x).toReal * f x
            = Real.sqrt (P₀.map Prod.fst x).toReal *
                (Real.sqrt (P₀.map Prod.fst x).toReal * f x) := by
              rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
          _ = u.ofLp x * wx.ofLp x := by rw [hsf_eq x, mul_comm]
      rw [hinner_eq, show u = (Real.sqrt lam₀)⁻¹ • A.toEuclideanLin v from rfl,
        inner_smul_right, ← LinearMap.adjoint_inner_left, hAwx, inner_zero_left, mul_zero]
    have hg_mean : ∑ y, (P₀.map Prod.snd y).toReal * g y = 0 := by
      have hinner_eq : ∑ y, (P₀.map Prod.snd y).toReal * g y = inner ℝ wy v := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        calc (P₀.map Prod.snd y).toReal * g y
            = Real.sqrt (P₀.map Prod.snd y).toReal *
                (Real.sqrt (P₀.map Prod.snd y).toReal * g y) := by
              rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
          _ = v.ofLp y * wy.ofLp y := by rw [hsg_eq y, mul_comm]
      rw [hinner_eq, hv_eq, hT_eq, inner_smul_right, LinearMap.comp_apply,
        LinearMap.adjoint_inner_right, hAwy, inner_zero_left, mul_zero]
    have hf_var : ∑ x, (P₀.map Prod.fst x).toReal * f x ^ 2 = 1 :=
      (norm_eq_one_iff_sum_mul_sq_eq_one (P₀.map Prod.fst) f u hsf_eq).mp hu_norm
    have hg_var : ∑ y, (P₀.map Prod.snd y).toReal * g y ^ 2 = 1 :=
      (norm_eq_one_iff_sum_mul_sq_eq_one (P₀.map Prod.snd) g v hsg_eq).mp hv_norm
    have hobj : |∑ p : α × β, ((P₀ p).toReal - (P₁ p).toReal) * f p.1 * g p.2| =
        Real.sqrt lam₀ := by
      rw [← inner_toEuclideanLin_corrDiffMatrix hfst hsnd hsf_eq hsg_eq,
        show u = (Real.sqrt lam₀)⁻¹ • A.toEuclideanLin v from rfl,
        inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
        hAv_sq, inv_mul_eq_div, div_sqrt, abs_of_pos hslam_pos]
    exact le_csSup (bddAbove_maxCorrDiffSet hfst hsnd)
      ⟨f, g, hf_mean, hg_mean, hf_var, hg_var, hobj.symm⟩

/-- **Singular-value characterization of maximal correlation difference**: when `P₀` and `P₁` share
both marginals, `maxCorrDiff P₀ P₁` equals the largest singular value
`(Matrix.toEuclideanLin (corrDiffMatrix P₀ P₁)).singularValues 0`. -/
theorem maxCorrDiff_eq_singularValue [DecidableEq β]
    {P₀ P₁ : PMF (α × β)}
    (hfst : P₀.map Prod.fst = P₁.map Prod.fst)
    (hsnd : P₀.map Prod.snd = P₁.map Prod.snd) :
    maxCorrDiff P₀ P₁ = (Matrix.toEuclideanLin (corrDiffMatrix P₀ P₁)).singularValues 0 := by
  classical
  obtain ⟨⟨_, b₀⟩, _⟩ := P₀.support_nonempty
  let instNonempty : Nonempty β := ⟨b₀⟩
  set A : Matrix α β ℝ := corrDiffMatrix P₀ P₁
  set M : Matrix β β ℝ := Aᵀ * A
  have hM : M.IsHermitian := by simpa using Matrix.isHermitian_conjTranspose_mul_self A
  rw [maxCorrDiff_eq_sqrt_eigenvalue hfst hsnd hM,
    A.toEuclideanLin.singularValues_of_lt finrank_euclideanSpace Fintype.card_pos]
  congr 1
  have heq_fn :
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues finrank_euclideanSpace =
        A.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace :=
    (LinearMap.IsSymmetric.eigenvalues_eq_eigenvalues_iff
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) finrank_euclideanSpace
      A.toEuclideanLin.isSymmetric_adjoint_comp_self finrank_euclideanSpace).mpr
      (congrArg LinearMap.charpoly (toEuclideanLin_transpose_mul_self A))
  exact congrFun heq_fn ⟨0, Fintype.card_pos⟩

end MaxCorrDiff

end InformationTheory
