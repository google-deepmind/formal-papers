/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Diagonal Row-Sum Scaling of Symmetric Positive Definite Matrices

This module formalizes D. P. O'Leary's theorem on diagonal scaling of real symmetric positive
definite matrices to prescribed positive row sums across all `2 ^ Fintype.card ι` open orthants,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a symmetric positive definite matrix `V : Matrix ι ι ℝ` and a vector `b : ι → ℝ` with
strictly positive entries, every open orthant indexed by `σ : ι → Bool` contains a unique vector
`y : ι → ℝ` satisfying `y i * (V *ᵥ y) i = b i` for all `i : ι` — equivalently,
`diagonal y *ᵥ (V *ᵥ y) = b` or `(diagonal y * V * diagonal y) *ᵥ 1 = b` — so the full
solution set is finite of cardinality `2 ^ Fintype.card ι`.

## Main definitions

* `PaperLib.Matrix.PosDef.orthantSolutionEquiv`: explicit bijection between orthant sign
  assignments `ι → Bool` and the set of all scaling solutions
  `{y : ι → ℝ // ∀ i, y i * (V *ᵥ y) i = b i}` for positive definite `V` and positive `b`.

## Main results

* `PaperLib.Matrix.PosDef.exists_pos_le_dotProduct_mulVec`: quadratic coercivity of real positive
  definite matrices (`c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (V *ᵥ x)`).
* `PaperLib.Matrix.PosDef.eq_of_diag_mulVec_eq`: uniqueness of scaling solutions within any open
  orthant when `0 ≤ b i`.
* `PaperLib.Matrix.PosDef.existsUnique_pos_diag_mulVec_eq`: existence and uniqueness in the
  positive orthant via compact-box minimization of the logarithmic barrier potential.
* `PaperLib.Matrix.PosDef.conj_diagonal_of_ne_zero` and
  `PaperLib.Matrix.PosDef.conj_diagonal_sign`: preservation of positive definiteness under
  nonzero and sign diagonal congruence.
* `PaperLib.Matrix.PosDef.existsUnique_orthant_diag_mulVec_eq`,
  `PaperLib.Matrix.PosDef.finite_diag_mulVec_eq`, and
  `PaperLib.Matrix.PosDef.ncard_diag_mulVec_eq`: unique existence in each sign orthant,
  finiteness, and `2 ^ Fintype.card ι` cardinality count.
* `PaperLib.Matrix.diagonal_mul_mul_diagonal_mulVec_one`,
  `PaperLib.Matrix.PosDef.existsUnique_orthant_diagonal_mulVec_eq`,
  `PaperLib.Matrix.PosDef.ncard_diagonal_mulVec_eq`,
  `PaperLib.Matrix.PosDef.existsUnique_orthant_diagonal_rowSum_eq`, and
  `PaperLib.Matrix.PosDef.ncard_diagonal_rowSum_eq`: `Matrix.diagonal` and symmetric row-sum
  scaling forms.
* `PaperLib.Matrix.PosDef.pos_diag_mulVec_diagonal_iff`,
  `PaperLib.Matrix.PosDef.diag_mulVec_eq_empty_fin1_neg`, and
  `PaperLib.Matrix.PosDef.diag_mulVec_eq_fin2_zero_entry`: closed-form diagonal base case and
  sharpness counterexamples when `b` has negative or zero entries.

## References

* D. P. O'Leary, *Scaling symmetric positive definite matrices to prescribed row sums*,
  Linear Algebra Appl. **370** (2003), 185–191, DOI `10.1016/S0024-3795(03)00387-2`.
* A. W. Marshall and I. Olkin, *Scaling of matrices to achieve specified row and column sums*,
  Numer. Math. **12** (1968), 83–90, DOI `10.1007/BF02170999`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge Univ. Press, 2013,
  ISBN `978-0-521-54823-6`.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  Classics Appl. Math. 9, SIAM, 1994, DOI `10.1137/1.9781611971262`.
* Claudia Fassino, Pierpaolo Uberti, *Some general results on risk budgeting portfolios*,
  arXiv:2603.15511 (2026) (source licensed under CC BY 4.0).

## Tags

positive definite matrix, diagonal scaling, row sums, logarithmic barrier, orthant
-/

public section

open Matrix

namespace PaperLib.Matrix

universe u v

/-- Symmetric diagonal conjugation `(diagonal y * V * diagonal y) *ᵥ 1` equals
`diagonal y *ᵥ (V *ᵥ y)`, identifying row sums of `diagonal y * V * diagonal y` with the
coordinatewise products `y i * (V *ᵥ y) i`. -/
theorem diagonal_mul_mul_diagonal_mulVec_one {ι : Type u} {R : Type v} [Fintype ι] [DecidableEq ι]
    [Semiring R] (V : _root_.Matrix ι ι R) (y : ι → R) :
    (diagonal y * V * diagonal y) *ᵥ 1 = diagonal y *ᵥ (V *ᵥ y) := by
  have hdy : diagonal y *ᵥ (1 : ι → R) = y := by
    ext j
    simp [mulVec_diagonal]
  rw [← mulVec_mulVec, hdy, ← mulVec_mulVec]

namespace PosDef

section Coercivity

private lemma continuous_dotProduct_mulVec {ι : Type*} [Fintype ι] (V : _root_.Matrix ι ι ℝ) :
    Continuous fun x : ι → ℝ ↦ x ⬝ᵥ (V *ᵥ x) := by
  simp only [dotProduct, mulVec]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact (continuous_apply i).mul
    (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j))

/-- Quadratic coercivity for a real symmetric positive definite matrix: if `V : Matrix ι ι ℝ` is
positive definite on a finite index type `ι`, then there exists `c > 0` such that
`c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (V *ᵥ x)` for every `x : ι → ℝ`. -/
theorem exists_pos_le_dotProduct_mulVec {ι : Type u} [Fintype ι] {V : _root_.Matrix ι ι ℝ}
    (hV : V.PosDef) :
    ∃ c > 0, ∀ x : ι → ℝ, c * ∑ i : ι, x i ^ 2 ≤ x ⬝ᵥ (V *ᵥ x) := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    exact ⟨1, zero_lt_one, fun x ↦ by simp [dotProduct]⟩
  | inr hne =>
    classical
    obtain ⟨i₀⟩ := hne
    let e := EuclideanSpace.equiv ι ℝ
    let q : EuclideanSpace ℝ ι → ℝ := fun u ↦ (e u) ⬝ᵥ (V *ᵥ (e u))
    have hq_cont : Continuous q := (continuous_dotProduct_mulVec V).comp e.continuous
    let S : Set (EuclideanSpace ℝ ι) := Metric.sphere (0 : EuclideanSpace ℝ ι) 1
    have hS_compact : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      refine ⟨e.symm (Pi.single i₀ (1 : ℝ)), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖e.symm (Pi.single i₀ (1 : ℝ))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [e]
      nlinarith [norm_nonneg (e.symm (Pi.single i₀ (1 : ℝ)))]
    obtain ⟨w, hwS, hw_min⟩ := hS_compact.exists_isMinOn hS_ne hq_cont.continuousOn
    have hw_norm : ‖w‖ = 1 := by
      rw [Metric.mem_sphere, dist_zero_right] at hwS
      exact hwS
    have hw_ne : e w ≠ 0 := by
      intro hzero
      have hwn : w = 0 := e.injective (by simpa using hzero)
      rw [hwn, norm_zero] at hw_norm
      exact zero_ne_one hw_norm
    have hc_pos : 0 < q w := by
      simpa [q, star_trivial] using hV.dotProduct_mulVec_pos hw_ne
    refine ⟨q w, hc_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx, dotProduct]
    · let u : EuclideanSpace ℝ ι := e.symm x
      have hu_ne : u ≠ 0 := by
        intro hzero
        exact hx (e.symm.injective (by simpa [u] using hzero))
      have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let w' : EuclideanSpace ℝ ι := (‖u‖⁻¹) • u
      have hw'S : w' ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hunorm_pos.le), inv_mul_cancel₀ hunorm_pos.ne']
      have hmin : q w ≤ q w' := hw_min hw'S
      have hscale : q w' = (‖u‖⁻¹) ^ 2 * q u := by
        have hew' : e w' = (‖u‖⁻¹) • x := by simp [w', u, map_smul]
        have heu : e u = x := e.apply_symm_apply x
        simp only [q, hew', heu, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      have hnorm_sq : ‖u‖ ^ 2 = ∑ i : ι, x i ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [u, e]
      have hqu : q u = x ⬝ᵥ (V *ᵥ x) := by simp [q, u]
      rw [hscale, hqu] at hmin
      have hmul : q w * ‖u‖ ^ 2 ≤ ((‖u‖⁻¹) ^ 2 * (x ⬝ᵥ (V *ᵥ x))) * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
      have hcancel : ((‖u‖⁻¹) ^ 2 * (x ⬝ᵥ (V *ᵥ x))) * ‖u‖ ^ 2 = x ⬝ᵥ (V *ᵥ x) := by
        field_simp [hunorm_pos.ne']
      rw [hcancel] at hmul
      rwa [hnorm_sq] at hmul

end Coercivity

section PositiveOrthant

/-- Uniqueness in any open orthant: if `V : Matrix ι ι ℝ` is positive definite, `0 ≤ b i` for all
`i`, and `u, v : ι → ℝ` satisfy `0 < u i * v i`, `u i * (V *ᵥ u) i = b i`, and
`v i * (V *ᵥ v) i = b i` for all `i`, then `u = v`. -/
theorem eq_of_diag_mulVec_eq {ι : Type u} [Fintype ι] {V : _root_.Matrix ι ι ℝ} (hV : V.PosDef)
    {b u v : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (huv : ∀ i, 0 < u i * v i)
    (hu : ∀ i, u i * (V *ᵥ u) i = b i) (hv : ∀ i, v i * (V *ᵥ v) i = b i) : u = v := by
  by_contra hne
  have hdiff_ne : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < (u - v) ⬝ᵥ (V *ᵥ (u - v)) := by
    simpa [star_trivial] using hV.dotProduct_mulVec_pos hdiff_ne
  have hnonpos : (u - v) ⬝ᵥ (V *ᵥ (u - v)) ≤ 0 := by
    have hexp : (u - v) ⬝ᵥ (V *ᵥ (u - v)) =
        -∑ i : ι, b i * (u i - v i) ^ 2 / (u i * v i) := by
      rw [mulVec_sub, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have huv_ne := mul_ne_zero_iff.mp (huv i).ne'
      have hVu : (V *ᵥ u) i = b i / u i :=
        eq_div_of_mul_eq huv_ne.1 (by simpa [mul_comm] using hu i)
      have hVv : (V *ᵥ v) i = b i / v i :=
        eq_div_of_mul_eq huv_ne.2 (by simpa [mul_comm] using hv i)
      simp only [Pi.sub_apply, hVu, hVv]
      field_simp [huv_ne.1, huv_ne.2]
      ring
    rw [hexp, neg_nonpos]
    exact Finset.sum_nonneg fun i _ ↦
      div_nonneg (mul_nonneg (hb i) (sq_nonneg _)) (huv i).le
  linarith

private noncomputable def barrierPotential {ι : Type*} [Fintype ι] (V : _root_.Matrix ι ι ℝ)
    (b u : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u ⬝ᵥ (V *ᵥ u)) - ∑ i : ι, b i * Real.log (u i)

private lemma barrierPotential_lower_bound {ι : Type*} [Fintype ι] (V : _root_.Matrix ι ι ℝ)
    {c : ℝ} (hc_pos : 0 < c) (hc : ∀ x : ι → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (V *ᵥ x))
    {b : ι → ℝ} (hb : ∀ i, 0 < b i) {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    (c / 4) * ∑ i, u i ^ 2 - ∑ i, b i ^ 2 / c ≤ barrierPotential V b u := by
  have hlog : ∀ i, b i * Real.log (u i) ≤ (c / 4) * u i ^ 2 + b i ^ 2 / c := fun i ↦ by
    have h1 : Real.log (u i) ≤ u i := (Real.log_le_sub_one_of_pos (hu i)).trans (by linarith)
    have h2 : b i * Real.log (u i) ≤ b i * u i := mul_le_mul_of_nonneg_left h1 (hb i).le
    have h3 : 0 ≤ (c * u i - 2 * b i) ^ 2 := sq_nonneg _
    have h4 : b i * u i ≤ (c / 4) * u i ^ 2 + b i ^ 2 / c := by
      have hmul : 4 * c * (b i * u i) ≤ 4 * c * ((c / 4) * u i ^ 2 + b i ^ 2 / c) := by
        have hrel : 4 * c * ((c / 4) * u i ^ 2 + b i ^ 2 / c) - 4 * c * (b i * u i) =
            (c * u i - 2 * b i) ^ 2 := by
          field_simp [hc_pos.ne']
          ring
        linarith
      exact le_of_mul_le_mul_left hmul (by linarith)
    exact h2.trans h4
  have hsum : ∑ i, b i * Real.log (u i) ≤ (c / 4) * ∑ i, u i ^ 2 + ∑ i, b i ^ 2 / c := by
    calc ∑ i, b i * Real.log (u i)
        ≤ ∑ i, ((c / 4) * u i ^ 2 + b i ^ 2 / c) := Finset.sum_le_sum fun i _ ↦ hlog i
      _ = (c / 4) * ∑ i, u i ^ 2 + ∑ i, b i ^ 2 / c := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hquad : (c / 2) * ∑ i, u i ^ 2 ≤ (1 / 2 : ℝ) * (u ⬝ᵥ (V *ᵥ u)) := by
    have := mul_le_mul_of_nonneg_left (hc u) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  unfold barrierPotential
  linarith

private lemma barrierPotential_coord_lt_upper {ι : Type*} [Fintype ι] (V : _root_.Matrix ι ι ℝ)
    {c M₀ : ℝ} (hc_pos : 0 < c) (hc : ∀ x : ι → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (V *ᵥ x))
    {b : ι → ℝ} (hb : ∀ i, 0 < b i) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hfu : barrierPotential V b u ≤ M₀) (j : ι) :
    u j < max 1 ((4 / c) * (M₀ + ∑ i, b i ^ 2 / c)) + 1 := by
  have hlow := barrierPotential_lower_bound V hc_pos hc hb hu
  have hc4 : 0 < c / 4 := by linarith
  have hsum_le : ∑ i, u i ^ 2 ≤ (4 / c) * (M₀ + ∑ i, b i ^ 2 / c) := by
    have h1 : (c / 4) * ∑ i, u i ^ 2 ≤ (c / 4) * ((4 / c) * (M₀ + ∑ i, b i ^ 2 / c)) := by
      have hrel : (c / 4) * ((4 / c) * (M₀ + ∑ i, b i ^ 2 / c)) = M₀ + ∑ i, b i ^ 2 / c := by
        field_simp [hc_pos.ne']
      linarith
    exact le_of_mul_le_mul_left h1 hc4
  have huj_sq : u j ^ 2 ≤ max 1 ((4 / c) * (M₀ + ∑ i, b i ^ 2 / c)) :=
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (hsum_le.trans (le_max_right _ _))
  by_cases hj1 : u j ≤ 1
  · linarith [le_max_left (1 : ℝ) ((4 / c) * (M₀ + ∑ i, b i ^ 2 / c))]
  · have hle_sq : u j ≤ u j ^ 2 := by nlinarith [lt_of_not_ge hj1]
    linarith

private lemma barrierPotential_lower_lt_coord {ι : Type*} [Fintype ι] [Nonempty ι]
    (V : _root_.Matrix ι ι ℝ) {c M₀ R : ℝ} (hc_pos : 0 < c)
    (hc : ∀ x : ι → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (V *ᵥ x)) (hR_gt : 1 < R)
    {b : ι → ℝ} (hb : ∀ i, 0 < b i) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hup : ∀ i, u i < R) (hfu : barrierPotential V b u ≤ M₀) (j : ι) :
    Real.exp (-(max 0 (M₀ + (∑ i, b i) * Real.log R) /
      Finset.univ.inf' Finset.univ_nonempty b) - 1) < u j := by
  classical
  let bMin : ℝ := Finset.univ.inf' Finset.univ_nonempty b
  have hbMin_pos : 0 < bMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hb i
  have hbMin_le : ∀ i, bMin ≤ b i := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  let C₁ : ℝ := max 0 (M₀ + (∑ i, b i) * Real.log R)
  have hquad_nn : 0 ≤ (1 / 2 : ℝ) * (u ⬝ᵥ (V *ᵥ u)) := by
    have h0 : 0 ≤ c * ∑ i, u i ^ 2 :=
      mul_nonneg hc_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [hc u]
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR_gt
  have herase : ∑ i ∈ Finset.univ.erase j, b i * Real.log (u i) ≤ (∑ i, b i) * Real.log R := by
    calc ∑ i ∈ Finset.univ.erase j, b i * Real.log (u i)
        ≤ ∑ i ∈ Finset.univ.erase j, b i * Real.log R := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hb i).le
            exact Real.log_le_log (hu i) (hup i).le
      _ ≤ ∑ i : ι, b i * Real.log R := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_
            intro i _ _
            exact mul_nonneg (hb i).le hlogR_pos.le
      _ = (∑ i, b i) * Real.log R := by rw [Finset.sum_mul]
  have hsplit : ∑ i : ι, b i * Real.log (u i) =
      b j * Real.log (u j) + ∑ i ∈ Finset.univ.erase j, b i * Real.log (u i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have hpot : -∑ i : ι, b i * Real.log (u i) ≤ M₀ := by
    unfold barrierPotential at hfu
    linarith
  have hbj_neg : -b j * Real.log (u j) ≤ C₁ := by
    have hC₁_ge : M₀ + (∑ i, b i) * Real.log R ≤ C₁ := le_max_right _ _
    linarith
  have hdiv : -Real.log (u j) ≤ C₁ / bMin := by
    have h1 : -Real.log (u j) ≤ C₁ / b j := by
      rw [le_div_iff₀ (hb j)]
      linarith
    have h2 : C₁ / b j ≤ C₁ / bMin :=
      div_le_div_of_nonneg_left (le_max_left _ _) hbMin_pos (hbMin_le j)
    exact h1.trans h2
  rw [← Real.log_lt_log_iff (Real.exp_pos _) (hu j), Real.log_exp]
  linarith

private lemma barrierPotential_hasDerivAt_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : _root_.Matrix ι ι ℝ} (hV : V.PosDef) (b y : ι → ℝ) (hy : ∀ i, 0 < y i) (j : ι) :
    HasDerivAt (fun t : ℝ ↦ barrierPotential V b (y + t • Pi.single j (1 : ℝ)))
      ((V *ᵥ y) j - b j / y j) 0 := by
  let e : ι → ℝ := Pi.single j 1
  have hquad : ∀ t : ℝ, (1 / 2 : ℝ) * ((y + t • e) ⬝ᵥ (V *ᵥ (y + t • e))) =
      (1 / 2 : ℝ) * (y ⬝ᵥ (V *ᵥ y)) + (V *ᵥ y) j * t +
        ((1 / 2 : ℝ) * (e ⬝ᵥ (V *ᵥ e))) * t ^ 2 := fun t ↦ by
    have hsym : V.IsSymm := isHermitian_iff_isSymm.mp hV.isHermitian
    have hcross : y ⬝ᵥ (V *ᵥ e) = e ⬝ᵥ (V *ᵥ y) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hsym.apply a c]
      ring
    have heVy : e ⬝ᵥ (V *ᵥ y) = (V *ᵥ y) j := by simp [e, single_dotProduct]
    rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hcross, heVy]
    simp only [smul_eq_mul]
    ring
  have hd_quad : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ((y + t • e) ⬝ᵥ (V *ᵥ (y + t • e))))
      ((V *ᵥ y) j) 0 := by
    simp_rw [hquad]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (V *ᵥ y)) + (V *ᵥ y) j * t)
        ((V *ᵥ y) j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((V *ᵥ y) j)).const_add
        ((1 / 2 : ℝ) * (y ⬝ᵥ (V *ᵥ y)))
    have hd2 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 : ℝ) * (e ⬝ᵥ (V *ᵥ e))) * t ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * (e ⬝ᵥ (V *ᵥ e))))
    convert hd1.add hd2 using 1
    simp
  have hd_log_term : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ b i * Real.log ((y + t • e) i))
      (if i = j then b j / y j else 0) 0 := fun i ↦ by
    by_cases hij : i = j
    · subst hij
      have harg : (fun t : ℝ ↦ b i * Real.log ((y + t • e) i)) =
          fun t : ℝ ↦ b i * Real.log (y i + t) := by
        ext t; simp [e]
      have hd_inner : HasDerivAt (fun t : ℝ ↦ y i + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (y i)
      have hlog0 : HasDerivAt Real.log (y i)⁻¹ (y i + 0) := by
        rw [add_zero]
        exact Real.hasDerivAt_log (hy i).ne'
      have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (y i + t)) (y i)⁻¹ 0 := by
        simpa [Function.comp_def] using hlog0.comp 0 hd_inner
      have hd_mul := hd_log.const_mul (b i)
      simp only [↓reduceIte, ← div_eq_mul_inv] at hd_mul ⊢
      rwa [harg]
    · have harg : (fun t : ℝ ↦ b i * Real.log ((y + t • e) i)) =
          fun _ ↦ b i * Real.log (y i) := by
        ext t; simp [e, hij]
      rw [harg, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
      exact hasDerivAt_const 0 _
  have hd_log : HasDerivAt (fun t : ℝ ↦ ∑ i : ι, b i * Real.log ((y + t • e) i))
      (b j / y j) 0 := by
    convert HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hd_log_term i using 1
    · funext t; simp
    · simp
  convert hd_quad.sub hd_log using 1
  funext t
  unfold barrierPotential
  rfl

/-- Existence and uniqueness of diagonal scaling in the positive orthant: for every real symmetric
positive definite matrix `V : Matrix ι ι ℝ` and strictly positive target vector `b : ι → ℝ`,
there exists a unique strictly positive vector `y : ι → ℝ` satisfying `y i * (V *ᵥ y) i = b i` for
all `i : ι`. -/
theorem existsUnique_pos_diag_mulVec_eq {ι : Type u} [Fintype ι] {V : _root_.Matrix ι ι ℝ}
    (hV : V.PosDef) {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    ∃! y : ι → ℝ, (∀ i, 0 < y i) ∧ ∀ i, y i * (V *ᵥ y) i = b i := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · cases isEmpty_or_nonempty ι with
    | inl _ =>
      exact ⟨isEmptyElim, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
    | inr hne =>
      classical
      -- Step 1: Coercivity constant and compact sublevel box `[ε, R]^ι` containing `1`.
      obtain ⟨c, hc_pos, hc⟩ := exists_pos_le_dotProduct_mulVec hV
      let ones : ι → ℝ := fun _ ↦ 1
      let M₀ : ℝ := barrierPotential V b ones
      let R : ℝ := max 1 ((4 / c) * (M₀ + ∑ i, b i ^ 2 / c)) + 1
      have hR_gt : 1 < R := by linarith [le_max_left (1 : ℝ) ((4 / c) * (M₀ + ∑ i, b i ^ 2 / c))]
      let bMin : ℝ := Finset.univ.inf' Finset.univ_nonempty b
      have hbMin_pos : 0 < bMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hb i
      let C₁ : ℝ := max 0 (M₀ + (∑ i, b i) * Real.log R)
      let ε : ℝ := Real.exp (-(C₁ / bMin) - 1)
      have hε_pos : 0 < ε := Real.exp_pos _
      have hε_lt : ε < 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_lt_exp.mpr
        have hnonneg : 0 ≤ C₁ / bMin := div_nonneg (le_max_left _ _) hbMin_pos.le
        linarith
      -- Step 2: Minimize the continuous barrier potential on the compact box `K = [ε, R]^ι`.
      let K : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Set.Icc ε R
      have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hK_ones : ones ∈ K := fun _ _ ↦ ⟨hε_lt.le, hR_gt.le⟩
      have hK_cont : ContinuousOn (barrierPotential V b) K := by
        unfold barrierPotential
        refine (continuous_const.mul (continuous_dotProduct_mulVec V)).continuousOn.sub ?_
        refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
        refine continuousOn_const.mul
          (Real.continuousOn_log.comp (continuous_apply i).continuousOn fun u hu ↦ ?_)
        exact ne_of_gt (lt_of_lt_of_le hε_pos (hu i (Set.mem_univ i)).1)
      obtain ⟨y, hyK, hy_min⟩ := hK_compact.exists_isMinOn ⟨ones, hK_ones⟩ hK_cont
      -- Step 3: Sublevel bounds place `y` in the open interior `(ε, R)^ι`.
      have hy_pos : ∀ i, 0 < y i := fun i ↦ lt_of_lt_of_le hε_pos (hyK i (Set.mem_univ i)).1
      have hfy_le : barrierPotential V b y ≤ M₀ := hy_min hK_ones
      have hy_hi : ∀ i, y i < R := barrierPotential_coord_lt_upper V hc_pos hc hb hy_pos hfy_le
      have hy_lo : ∀ i, ε < y i :=
        barrierPotential_lower_lt_coord V hc_pos hc hR_gt hb hy_pos hy_hi hfy_le
      let U : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo ε R
      have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
      have hyU : y ∈ U := fun i _ ↦ ⟨hy_lo i, hy_hi i⟩
      have hlocal_min : IsLocalMin (barrierPotential V b) y :=
        IsMinOn.isLocalMin (fun _ hx ↦ hy_min (Set.pi_mono (fun _ _ ↦ Set.Ioo_subset_Icc_self) hx))
          (hU_open.mem_nhds hyU)
      -- Step 4: Fermat's condition along each coordinate gives `y j * (V *ᵥ y) j = b j`.
      refine ⟨y, hy_pos, fun j ↦ ?_⟩
      let g : ℝ → ι → ℝ := fun t ↦ y + t • Pi.single j 1
      have hg0 : g 0 = y := by simp [g]
      have hg_tend : Filter.Tendsto g (nhds 0) (nhds y) := by
        rw [← hg0]
        exact (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      have hline_min : IsLocalMin (fun t : ℝ ↦ barrierPotential V b (g t)) 0 :=
        (hg0 ▸ hlocal_min).comp_of_tendsto (hg0 ▸ hg_tend)
      have hderiv_zero : (V *ᵥ y) j - b j / y j = 0 :=
        hline_min.hasDerivAt_eq_zero (barrierPotential_hasDerivAt_single hV b y hy_pos j)
      have heq : (V *ᵥ y) j = b j / y j := sub_eq_zero.mp hderiv_zero
      rw [heq, mul_div_cancel₀ _ (hy_pos j).ne']
  · rintro u v ⟨hu_pos, hu_eq⟩ ⟨hv_pos, hv_eq⟩
    exact eq_of_diag_mulVec_eq hV (fun i ↦ (hb i).le) (fun i ↦ mul_pos (hu_pos i) (hv_pos i))
      hu_eq hv_eq

end PositiveOrthant

section AllOrthants

/-- Diagonal congruence with arbitrary nonzero entries preserves positive definiteness of a real
symmetric positive definite matrix. -/
theorem conj_diagonal_of_ne_zero {ι : Type u} [Fintype ι] [DecidableEq ι]
    {V : _root_.Matrix ι ι ℝ} (hV : V.PosDef) {s : ι → ℝ} (hs : ∀ i, s i ≠ 0) :
    (diagonal s * V * diagonal s).PosDef := by
  have hinj : Function.Injective (diagonal s).mulVec := by
    intro x y hxy
    ext i
    have hi := congrFun hxy i
    simp only [mulVec_diagonal] at hi
    exact mul_left_cancel₀ (hs i) hi
  simpa [diagonal_conjTranspose, star_trivial] using hV.conjTranspose_mul_mul_same hinj

/-- Diagonal sign conjugation (`s i = 1 ∨ s i = -1`) preserves positive definiteness. -/
theorem conj_diagonal_sign {ι : Type u} [Fintype ι] [DecidableEq ι]
    {V : _root_.Matrix ι ι ℝ} (hV : V.PosDef) {s : ι → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (diagonal s * V * diagonal s).PosDef :=
  conj_diagonal_of_ne_zero hV fun i ↦ by rcases hs i with h | h <;> simp [h]

/-- Existence and uniqueness in every open orthant: for any real positive definite matrix
`V : Matrix ι ι ℝ`, strictly positive target `b : ι → ℝ`, and orthant sign pattern `σ : ι → Bool`,
there exists a unique `y : ι → ℝ` in orthant `σ` satisfying `y i * (V *ᵥ y) i = b i` for all
`i : ι`. -/
theorem existsUnique_orthant_diag_mulVec_eq {ι : Type u} [Fintype ι] {V : _root_.Matrix ι ι ℝ}
    (hV : V.PosDef) {b : ι → ℝ} (hb : ∀ i, 0 < b i) (σ : ι → Bool) :
    ∃! y : ι → ℝ,
      (∀ i, 0 < (if σ i then (1 : ℝ) else -1) * y i) ∧ ∀ i, y i * (V *ᵥ y) i = b i := by
  classical
  let s : ι → ℝ := fun i ↦ if σ i then 1 else -1
  have hs_sign : ∀ i, s i = 1 ∨ s i = -1 := fun i ↦ by cases hσ : σ i <;> simp [s, hσ]
  have hs_sq : ∀ i, s i * s i = 1 := fun i ↦ by cases hσ : σ i <;> simp [s, hσ]
  let W : _root_.Matrix ι ι ℝ := diagonal s * V * diagonal s
  have hW : W.PosDef := conj_diagonal_sign hV hs_sign
  obtain ⟨u, ⟨hu_pos, hu_eq⟩, _⟩ := existsUnique_pos_diag_mulVec_eq hW hb
  let y : ι → ℝ := fun i ↦ s i * u i
  have hdiag_mulVec : ∀ v : ι → ℝ, diagonal s *ᵥ v = fun j ↦ s j * v j := fun v ↦ by
    ext j
    simp [mulVec_diagonal]
  have hmul_eq : ∀ z : ι → ℝ,
      (fun i ↦ z i * (V *ᵥ z) i) =
        fun i ↦ (s i * z i) * (W *ᵥ (fun j ↦ s j * z j)) i := fun z ↦ by
    ext i
    have hinner : diagonal s *ᵥ (fun j ↦ s j * z j) = z := by
      rw [hdiag_mulVec]
      ext j
      rw [← mul_assoc, hs_sq j, one_mul]
    have hWapply : (W *ᵥ (fun j ↦ s j * z j)) i = s i * (V *ᵥ z) i := by
      dsimp only [W]
      rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hinner, hdiag_mulVec]
    rw [hWapply]
    calc z i * (V *ᵥ z) i = (s i * s i) * (z i * (V *ᵥ z) i) := by rw [hs_sq i, one_mul]
      _ = (s i * z i) * (s i * (V *ᵥ z) i) := by ring
  have hsy_id : (fun j ↦ s j * y j) = u := by
    ext j
    dsimp [y]
    rw [← mul_assoc, hs_sq j, one_mul]
  have hy_orth : ∀ i, 0 < (if σ i then (1 : ℝ) else -1) * y i := fun i ↦ by
    have hsym : (if σ i then (1 : ℝ) else -1) * y i = u i := by
      dsimp [y, s]
      rw [← mul_assoc, hs_sq i, one_mul]
    rw [hsym]
    exact hu_pos i
  have hy_eq : ∀ i, y i * (V *ᵥ y) i = b i := fun i ↦ by
    have hW' := congrFun (hmul_eq y) i
    rw [hW', hsy_id, congrFun hsy_id i]
    exact hu_eq i
  refine ⟨y, ⟨hy_orth, hy_eq⟩, fun y' ⟨hy'_orth, hy'_eq⟩ ↦ ?_⟩
  refine eq_of_diag_mulVec_eq hV (fun i ↦ (hb i).le) (fun i ↦ ?_) hy'_eq hy_eq
  have hprod : 0 < (s i * y' i) * (s i * y i) := mul_pos (hy'_orth i) (hy_orth i)
  have hid : (s i * y' i) * (s i * y i) = y' i * y i := by
    calc (s i * y' i) * (s i * y i) = (s i * s i) * (y' i * y i) := by ring
      _ = y' i * y i := by rw [hs_sq i, one_mul]
  rwa [← hid]

private lemma ne_zero_of_diag_mulVec_eq {ι : Type*} [Fintype ι] {V : _root_.Matrix ι ι ℝ}
    {b y : ι → ℝ} (hb : ∀ i, 0 < b i) (hy : ∀ i, y i * (V *ᵥ y) i = b i) (i : ι) :
    y i ≠ 0 := by
  intro h0
  have := hy i
  rw [h0, zero_mul] at this
  exact (hb i).ne' this.symm

/-- Explicit bijection between orthant sign assignments `ι → Bool` and the set of all scaling
solutions `{y : ι → ℝ // ∀ i, y i * (V *ᵥ y) i = b i}` for positive definite `V` and positive
`b`. -/
noncomputable def orthantSolutionEquiv {ι : Type u} [Fintype ι] {V : _root_.Matrix ι ι ℝ}
    (hV : V.PosDef) {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    (ι → Bool) ≃ {y : ι → ℝ // ∀ i, y i * (V *ᵥ y) i = b i} where
  toFun σ :=
    ⟨Classical.choose (existsUnique_orthant_diag_mulVec_eq hV hb σ).exists,
      (Classical.choose_spec (existsUnique_orthant_diag_mulVec_eq hV hb σ).exists).2⟩
  invFun y i := decide (0 < y.val i)
  left_inv σ := by
    ext i
    have hsign :=
      (Classical.choose_spec (existsUnique_orthant_diag_mulVec_eq hV hb σ).exists).1 i
    cases hσ : σ i <;> simp [hσ] at hsign ⊢ <;> linarith
  right_inv y := by
    ext i
    let σ : ι → Bool := fun j ↦ decide (0 < y.val j)
    have hspec := Classical.choose_spec (existsUnique_orthant_diag_mulVec_eq hV hb σ).exists
    have hy_orth : ∀ j, 0 < (if σ j then (1 : ℝ) else -1) * y.val j := fun j ↦ by
      have hne := ne_zero_of_diag_mulVec_eq hb y.property j
      by_cases hpos : 0 < y.val j
      · simp [σ, hpos]
      · have hneg : y.val j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
        simp [σ, hpos, hneg]
    have heq := (existsUnique_orthant_diag_mulVec_eq hV hb σ).unique hspec ⟨hy_orth, y.property⟩
    exact congrFun heq i

/-- Orthant sign condition satisfied by `orthantSolutionEquiv hV hb σ`. -/
theorem orthantSolutionEquiv_apply_sign {ι : Type u} [Fintype ι] {V : _root_.Matrix ι ι ℝ}
    (hV : V.PosDef) {b : ι → ℝ} (hb : ∀ i, 0 < b i) (σ : ι → Bool) (i : ι) :
    0 < (if σ i then (1 : ℝ) else -1) * (orthantSolutionEquiv hV hb σ).val i :=
  (Classical.choose_spec (existsUnique_orthant_diag_mulVec_eq hV hb σ).exists).1 i

/-- Scaling equation satisfied by `orthantSolutionEquiv hV hb σ`. -/
theorem orthantSolutionEquiv_apply_eq {ι : Type u} [Fintype ι] {V : _root_.Matrix ι ι ℝ}
    (hV : V.PosDef) {b : ι → ℝ} (hb : ∀ i, 0 < b i) (σ : ι → Bool) (i : ι) :
    (orthantSolutionEquiv hV hb σ).val i * (V *ᵥ (orthantSolutionEquiv hV hb σ).val) i = b i :=
  (orthantSolutionEquiv hV hb σ).property i

/-- Characterization of the orthant solution `orthantSolutionEquiv hV hb σ`. -/
theorem orthantSolutionEquiv_apply_eq_iff {ι : Type u} [Fintype ι] {V : _root_.Matrix ι ι ℝ}
    (hV : V.PosDef) {b : ι → ℝ} (hb : ∀ i, 0 < b i) (σ : ι → Bool) (y : ι → ℝ) :
    (orthantSolutionEquiv hV hb σ).val = y ↔
      (∀ i, 0 < (if σ i then (1 : ℝ) else -1) * y i) ∧ ∀ i, y i * (V *ᵥ y) i = b i := by
  constructor
  · rintro rfl
    exact ⟨orthantSolutionEquiv_apply_sign hV hb σ, orthantSolutionEquiv_apply_eq hV hb σ⟩
  · intro ⟨hy_sign, hy_eq⟩
    exact (existsUnique_orthant_diag_mulVec_eq hV hb σ).unique
      ⟨orthantSolutionEquiv_apply_sign hV hb σ, orthantSolutionEquiv_apply_eq hV hb σ⟩
      ⟨hy_sign, hy_eq⟩

/-- Evaluation formula for `(orthantSolutionEquiv hV hb).symm`. -/
@[simp]
theorem orthantSolutionEquiv_symm_apply {ι : Type u} [Fintype ι] {V : _root_.Matrix ι ι ℝ}
    (hV : V.PosDef) {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    (y : {y : ι → ℝ // ∀ i, y i * (V *ᵥ y) i = b i}) (i : ι) :
    (orthantSolutionEquiv hV hb).symm y i = decide (0 < y.val i) := by
  unfold orthantSolutionEquiv
  rfl

/-- Finiteness of the set of all scaling solutions `y i * (V *ᵥ y) i = b i` for positive definite
`V : Matrix ι ι ℝ` and positive `b : ι → ℝ`. -/
theorem finite_diag_mulVec_eq {ι : Type u} [Fintype ι] {V : _root_.Matrix ι ι ℝ}
    (hV : V.PosDef) {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    {y : ι → ℝ | ∀ i, y i * (V *ᵥ y) i = b i}.Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv (ι → Bool) (orthantSolutionEquiv hV hb))

/-- Exact solution count: for positive definite `V : Matrix ι ι ℝ` and strictly positive
`b : ι → ℝ`, the set `{y : ι → ℝ | ∀ i, y i * (V *ᵥ y) i = b i}` has cardinality
`2 ^ Fintype.card ι`. -/
theorem ncard_diag_mulVec_eq {ι : Type u} [Fintype ι] {V : _root_.Matrix ι ι ℝ}
    (hV : V.PosDef) {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    {y : ι → ℝ | ∀ i, y i * (V *ᵥ y) i = b i}.ncard = 2 ^ Fintype.card ι := by
  rw [Set.ncard_ofPred, Nat.card_congr (orthantSolutionEquiv hV hb).symm, Nat.card_fun,
    Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card]

end AllOrthants

section DiagonalWrappers

/-- Existence and uniqueness in each open orthant for the matrix-vector scaling equation
`diagonal y *ᵥ (V *ᵥ y) = b`. -/
theorem existsUnique_orthant_diagonal_mulVec_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    {V : _root_.Matrix ι ι ℝ} (hV : V.PosDef) {b : ι → ℝ} (hb : ∀ i, 0 < b i) (σ : ι → Bool) :
    ∃! y : ι → ℝ,
      (∀ i, 0 < (if σ i then (1 : ℝ) else -1) * y i) ∧ diagonal y *ᵥ (V *ᵥ y) = b := by
  have heq : ∀ y : ι → ℝ, (diagonal y *ᵥ (V *ᵥ y) = b) ↔ ∀ i, y i * (V *ᵥ y) i = b i := by
    intro y
    simp only [funext_iff, mulVec_diagonal]
  simpa only [heq] using existsUnique_orthant_diag_mulVec_eq hV hb σ

/-- Exact `2 ^ Fintype.card ι` solution count for the matrix-vector scaling equation
`diagonal y *ᵥ (V *ᵥ y) = b`. -/
theorem ncard_diagonal_mulVec_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    {V : _root_.Matrix ι ι ℝ} (hV : V.PosDef) {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    {y : ι → ℝ | diagonal y *ᵥ (V *ᵥ y) = b}.ncard = 2 ^ Fintype.card ι := by
  have hset : {y : ι → ℝ | diagonal y *ᵥ (V *ᵥ y) = b} =
      {y : ι → ℝ | ∀ i, y i * (V *ᵥ y) i = b i} := by
    ext y
    simp only [Set.mem_ofPred_eq, funext_iff, mulVec_diagonal]
  rw [hset]
  exact ncard_diag_mulVec_eq hV hb

/-- Existence and uniqueness in each open orthant for the symmetric row-sum scaling equation
`(diagonal y * V * diagonal y) *ᵥ 1 = b`. -/
theorem existsUnique_orthant_diagonal_rowSum_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    {V : _root_.Matrix ι ι ℝ} (hV : V.PosDef) {b : ι → ℝ} (hb : ∀ i, 0 < b i) (σ : ι → Bool) :
    ∃! y : ι → ℝ,
      (∀ i, 0 < (if σ i then (1 : ℝ) else -1) * y i) ∧
        (diagonal y * V * diagonal y) *ᵥ 1 = b := by
  simpa only [diagonal_mul_mul_diagonal_mulVec_one] using
    existsUnique_orthant_diagonal_mulVec_eq hV hb σ

/-- Exact `2 ^ Fintype.card ι` solution count for the symmetric row-sum scaling equation
`(diagonal y * V * diagonal y) *ᵥ 1 = b`. -/
theorem ncard_diagonal_rowSum_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    {V : _root_.Matrix ι ι ℝ} (hV : V.PosDef) {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    {y : ι → ℝ | (diagonal y * V * diagonal y) *ᵥ 1 = b}.ncard = 2 ^ Fintype.card ι := by
  simpa only [diagonal_mul_mul_diagonal_mulVec_one] using ncard_diagonal_mulVec_eq hV hb

end DiagonalWrappers

section BaseCasesAndSharpness

/-- Closed-form diagonal base case: for `diagonal d` with `d i > 0` and target `b i > 0`, the
unique positive scaling solution is `fun i ↦ Real.sqrt (b i / d i)`. -/
theorem pos_diag_mulVec_diagonal_iff {ι : Type u} [Fintype ι] [DecidableEq ι]
    {d b : ι → ℝ} (hd : ∀ i, 0 < d i) (hb : ∀ i, 0 < b i) (y : ι → ℝ) :
    ((∀ i, 0 < y i) ∧ ∀ i, y i * (diagonal d *ᵥ y) i = b i) ↔
      y = fun i ↦ Real.sqrt (b i / d i) := by
  constructor
  · rintro ⟨hy_pos, hy_eq⟩
    ext i
    have hi := hy_eq i
    rw [mulVec_diagonal] at hi
    have hsq : y i ^ 2 = b i / d i := by
      rw [eq_div_iff (hd i).ne']
      linarith [show y i * (d i * y i) = y i ^ 2 * d i by ring]
    rw [← Real.sqrt_sq (hy_pos i).le, hsq]
  · rintro rfl
    refine ⟨fun i ↦ Real.sqrt_pos.mpr (div_pos (hb i) (hd i)), fun i ↦ ?_⟩
    rw [mulVec_diagonal]
    have hsq : Real.sqrt (b i / d i) * Real.sqrt (b i / d i) = b i / d i :=
      Real.mul_self_sqrt (div_nonneg (hb i).le (hd i).le)
    calc Real.sqrt (b i / d i) * (d i * Real.sqrt (b i / d i))
        = d i * (Real.sqrt (b i / d i) * Real.sqrt (b i / d i)) := by ring
      _ = d i * (b i / d i) := by rw [hsq]
      _ = b i := mul_div_cancel₀ _ (hd i).ne'

/-- Non-diagonal `2 × 2` symmetric positive definite sanity check: `![![2, 1], ![1, 2]]` is
positive definite and admits `![1, 1]` as its positive scaling solution for `b = ![3, 3]`, with
`4 = 2 ^ 2` solutions in total. -/
example :
    let V : _root_.Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![2, 1], ![1, 2]]
    (∃ hV : V.PosDef,
      (orthantSolutionEquiv hV (b := ![3, 3])
        (fun i ↦ by fin_cases i <;> norm_num) (fun _ ↦ true)).val = ![1, 1]) ∧
      {y : Fin 2 → ℝ | ∀ i, y i * (V *ᵥ y) i = ![3, 3] i}.ncard = 4 := by
  intro V
  have hV : V.PosDef := by
    refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [isHermitian_iff_isSymm, IsSymm.ext_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · have hsum : star x ⬝ᵥ (V *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
        simp only [dotProduct, mulVec, star_trivial, Fin.sum_univ_two, V, _root_.Matrix.of_apply,
          _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one]
        ring
      rw [hsum]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext i
        fin_cases i <;> simp [h.1, h.2]
      rcases hne with h0 | h1
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
  have hb : ∀ i : Fin 2, 0 < (![3, 3] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  refine ⟨⟨hV, ?_⟩, ?_⟩
  · rw [orthantSolutionEquiv_apply_eq_iff hV hb]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
    fin_cases i <;> simp [V, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · simpa using ncard_diag_mulVec_eq hV hb

/-- Sharpness when `b` has a negative entry: on `Fin 1`, the identity matrix is positive definite
while `b = fun _ ↦ -1` yields an empty scaling solution set. -/
theorem diag_mulVec_eq_empty_fin1_neg :
    (1 : _root_.Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      {y : Fin 1 → ℝ | ∀ i, y i * ((1 : _root_.Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y) i = -1} = ∅ := by
  refine ⟨_root_.Matrix.PosDef.one, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨0, ?_⟩
  simp only [one_mulVec]
  nlinarith [sq_nonneg (y 0)]

/-- Sharpness when `b` has a zero entry: on `Fin 2`, the identity matrix is positive definite and
`b = ![1, 0]` has exact solution set `{![1, 0], ![-1, 0]}` of cardinality `2 ≠ 2 ^ 2`, with every
solution vanishing in its second coordinate. -/
theorem diag_mulVec_eq_fin2_zero_entry :
    (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      {y : Fin 2 → ℝ |
        ∀ i, y i * ((1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) i = ![1, 0] i} =
        {![1, 0], ![-1, 0]} ∧
      {y : Fin 2 → ℝ |
        ∀ i, y i * ((1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) i = ![1, 0] i}.ncard = 2 ∧
      ∀ y ∈ {y : Fin 2 → ℝ |
        ∀ i, y i * ((1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) i = ![1, 0] i},
        ∃ i, y i = 0 := by
  have hset :
      {y : Fin 2 → ℝ | ∀ i, y i * ((1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) i = ![1, 0] i} =
        {![1, 0], ![-1, 0]} := by
    ext y
    simp only [Set.mem_ofPred_eq, one_mulVec, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hy
      have h0 : y 0 * y 0 = 1 := by simpa using hy 0
      have h1 : y 1 * y 1 = 0 := by simpa using hy 1
      have hy1 : y 1 = 0 := mul_self_eq_zero.mp h1
      have hy0 : y 0 = 1 ∨ y 0 = -1 := sq_eq_one_iff.mp (by simpa [sq] using h0)
      rcases hy0 with h0' | h0'
      · left; ext i; fin_cases i <;> simp [h0', hy1]
      · right; ext i; fin_cases i <;> simp [h0', hy1]
    · rintro (rfl | rfl) i <;> fin_cases i <;> norm_num
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ ![(-1 : ℝ), 0] := by
    intro h
    have := congrFun h 0
    norm_num at this
  refine ⟨_root_.Matrix.PosDef.one, hset, ?_, ?_⟩
  · rw [hset, Set.ncard_pair hne]
  · intro y hy
    rw [hset] at hy
    refine ⟨1, ?_⟩
    rcases hy with rfl | rfl <;> norm_num

end BaseCasesAndSharpness

end PosDef

end PaperLib.Matrix
