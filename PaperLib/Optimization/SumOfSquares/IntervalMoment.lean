module

public import PaperLib.Optimization.SumOfSquares.MarkovLukacs
public import PaperLib.Probability.Moments.Hamburger
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Regular

import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.StieltjesMoment
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Compact-Interval Truncated Moment Problem and Product Realizations

This module establishes the truncated moment theorem on compact intervals
$[a, b] \subset \mathbb{R}$ ($a < b$) and its multivariate product-measure realization via
the Markov–Lukács representation theorem (`MarkovLukacs`), localizing Hankel matrices, and
Hahn–Banach / Carathéodory separation:

1. **Localizing Hankel matrices and Markov–Lukács duality**: the order-$N$ localizing Hankel
   matrix `localizingHankelMatrix s h N` with $(j, k)$-entry $L_s(h \cdot X^{j + k})$,
   symmetry, quadratic-form evaluation, exact `Matrix.PosSemidef` equivalences with
   `IsUniBoundedSOS` nonnegativity, and nonnegativity of `momentLinearMap s` on
   `intervalSOSCone a b (2 * d)` (`momentLinearMap_nonneg_of_mem_intervalSOSCone`).
2. **Finite atomic and compact-interval probability measures**: separation in
   $\mathbb{R}^{2d + 1}$ via compactness of the convex hull of the truncated moment curve on
   $[a, b]$ yields finite atomic representing measures
   (`exists_fintype_dirac_moments_eq_of_mem_intervalSOSCone`) and hence exact iff
   characterizations for regular Borel probability measures supported on $[a, b]$
   (`exists_probMeasure_Icc_moments_eq`, `exists_probMeasure_Icc_moments_eq_iff`) and on
   $[-1, 1]$ (`exists_probMeasure_Icc_negOne_one_moments_eq`,
   `exists_probMeasure_Icc_negOne_one_moments_eq_iff`).
3. **Multivariate product-measure realizations**: for any finite index type `ι : Type*`,
   coordinatewise moment and localizing Hankel conditions yield a regular product probability
   measure `Measure.pi μ` supported on $\prod_{i \in \iota} [a_i, b_i]$ (and $[-1, 1]^\iota$)
   matching all multi-index moments up to coordinatewise degree $2d$
   (`exists_pi_probMeasure_Icc_moments_eq`, `exists_pi_probMeasure_negOne_one_moments_eq`).
4. **Positive and negative witnesses**: an explicit second-moment realization on $[-1, 1]$ for
   $(1, 0, 1/2)$ (`exists_probMeasure_Icc_negOne_one_moments_half`) and a separating example
   $(1, 0, 2)$ that is Hankel positive semidefinite of order $1$ yet fails the
   $(1 - X^2)$-localizing condition and admits no representing probability measure on $[-1, 1]$
   (`posSemidef_hankelMatrix_two_witness`, `not_posSemidef_localizingHankelMatrix_two`).

## Main declarations

- `Optimization.SumOfSquares.localizingHankelMatrix`,
  `Optimization.SumOfSquares.localizingHankelMatrix_def`,
  `Optimization.SumOfSquares.localizingHankelMatrix_apply`,
  `Optimization.SumOfSquares.localizingHankelMatrix_one`,
  `Optimization.SumOfSquares.localizingHankelMatrix_one_sub_X_sq_apply`,
  `Optimization.SumOfSquares.isSymm_localizingHankelMatrix`,
  `Optimization.SumOfSquares.isHermitian_localizingHankelMatrix`,
  `Optimization.SumOfSquares.dotProduct_localizingHankelMatrix_mulVec`,
  `Optimization.SumOfSquares.posSemidef_localizingHankelMatrix_iff`,
  `Optimization.SumOfSquares.posSemidef_hankelMatrix_iff_isUniBoundedSOS_nonneg`,
  `Optimization.SumOfSquares.posSemidef_localizingHankelMatrix_iff_mul_isUniBoundedSOS_nonneg`,
  `Optimization.SumOfSquares.momentLinearMap_nonneg_of_mem_intervalSOSCone`,
  `Optimization.SumOfSquares.momentLinearMap_nonneg_on_intervalSOSCone_iff`.
- `Optimization.SumOfSquares.exists_fintype_dirac_moments_eq_of_mem_intervalSOSCone`,
  `Optimization.SumOfSquares.exists_probMeasure_Icc_moments_eq`,
  `Optimization.SumOfSquares.exists_probMeasure_Icc_moments_eq_iff`,
  `Optimization.SumOfSquares.exists_probMeasure_Icc_negOne_one_moments_eq`,
  `Optimization.SumOfSquares.exists_probMeasure_Icc_negOne_one_moments_eq_iff`,
  `Optimization.SumOfSquares.exists_pi_probMeasure_Icc_moments_eq`,
  `Optimization.SumOfSquares.exists_pi_probMeasure_negOne_one_moments_eq`.
- `Optimization.SumOfSquares.exists_probMeasure_Icc_negOne_one_moments_half`,
  `Optimization.SumOfSquares.posSemidef_hankelMatrix_two_witness`,
  `Optimization.SumOfSquares.not_posSemidef_localizingHankelMatrix_two`,
  `Optimization.SumOfSquares.not_exists_probMeasure_Icc_negOne_one_moments_two`.

## References

* Mitchell Tong Harris, Pierre-David Letourneau, Dalton Jones, M. Harper Langston, *An Efficient
  Framework for Global Non-Convex Polynomial Optimization with Algebraic Constraints*,
  arXiv:2311.02037 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization.SumOfSquares

open MeasureTheory Polynomial

section LocalizingHankel

/-- The order-$N$ localizing Hankel matrix $L_N(h; s) \in \mathrm{M}_N(\mathbb{R})$ of a real
sequence $s : \mathbb{N} \to \mathbb{R}$ weighted by $h \in \mathbb{R}[X]$, with $(j, k)$-entry
$\sum_{r \in \mathrm{supp}(h)} h_r s_{r + j + k}$. -/
noncomputable def localizingHankelMatrix (s : ℕ → ℝ) (h : ℝ[X]) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ ∑ r ∈ h.support, h.coeff r * s (r + (j : ℕ) + (k : ℕ))

/-- Definitional unfolding of `localizingHankelMatrix`. -/
theorem localizingHankelMatrix_def (s : ℕ → ℝ) (h : ℝ[X]) (N : ℕ) :
    localizingHankelMatrix s h N =
      Matrix.of fun (j k : Fin N) ↦ ∑ r ∈ h.support, h.coeff r * s (r + (j : ℕ) + (k : ℕ)) := by
  rfl

/-- The $(j, k)$-entry of `localizingHankelMatrix s h N` equals
$\sum_{r \in \mathrm{supp}(h)} h_r s_{r + j + k}$. -/
@[simp, grind =]
theorem localizingHankelMatrix_apply (s : ℕ → ℝ) (h : ℝ[X]) {N : ℕ} (j k : Fin N) :
    localizingHankelMatrix s h N j k =
      ∑ r ∈ h.support, h.coeff r * s (r + (j : ℕ) + (k : ℕ)) := by
  rfl

/-- The $(j, k)$-entry of `localizingHankelMatrix s h N` equals
`momentLinearMap s (h * X ^ ((j : ℕ) + (k : ℕ)))`. -/
theorem localizingHankelMatrix_apply_eq_momentLinearMap (s : ℕ → ℝ) (h : ℝ[X]) {N : ℕ}
    (j k : Fin N) :
    localizingHankelMatrix s h N j k = momentLinearMap s (h * X ^ ((j : ℕ) + (k : ℕ))) := by
  have h_eq : h * X ^ ((j : ℕ) + (k : ℕ)) =
      ∑ r ∈ h.support, (h.coeff r) • X ^ (r + (j : ℕ) + (k : ℕ)) := by
    conv_lhs => rw [h.as_sum_support_C_mul_X_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_eq_C_mul, mul_assoc, ← pow_add, add_assoc]
  rw [localizingHankelMatrix_apply, h_eq, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, momentLinearMap_X_pow, smul_eq_mul]

/-- The localizing Hankel matrix for $h = 1$ coincides with `MeasureTheory.hankelMatrix s N`. -/
@[simp]
theorem localizingHankelMatrix_one (s : ℕ → ℝ) (N : ℕ) :
    localizingHankelMatrix s 1 N = MeasureTheory.hankelMatrix s N := by
  ext j k
  rw [localizingHankelMatrix_apply_eq_momentLinearMap, one_mul, momentLinearMap_X_pow,
    MeasureTheory.hankelMatrix_apply]

/-- For $h = 1 - X^2$, the $(j, k)$-entry of `localizingHankelMatrix s (1 - X ^ 2) N` equals
$s_{j + k} - s_{j + k + 2}$. -/
theorem localizingHankelMatrix_one_sub_X_sq_apply (s : ℕ → ℝ) {N : ℕ} (j k : Fin N) :
    localizingHankelMatrix s (1 - X ^ 2) N j k =
      s ((j : ℕ) + (k : ℕ)) - s ((j : ℕ) + (k : ℕ) + 2) := by
  rw [localizingHankelMatrix_apply_eq_momentLinearMap, sub_mul, one_mul, map_sub,
    momentLinearMap_X_pow, ← pow_add, add_comm 2, momentLinearMap_X_pow]

/-- Every localizing Hankel matrix is symmetric. -/
theorem isSymm_localizingHankelMatrix (s : ℕ → ℝ) (h : ℝ[X]) (N : ℕ) :
    (localizingHankelMatrix s h N).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, localizingHankelMatrix_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show r + (k : ℕ) + (j : ℕ) = r + (j : ℕ) + (k : ℕ) by omega]

/-- Every real localizing Hankel matrix is Hermitian. -/
theorem isHermitian_localizingHankelMatrix (s : ℕ → ℝ) (h : ℝ[X]) (N : ℕ) :
    (localizingHankelMatrix s h N).IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using isSymm_localizingHankelMatrix s h N

/-- The quadratic form of `localizingHankelMatrix s h N` at a vector $c : \mathrm{Fin}\,N \to
\mathbb{R}$ equals `momentLinearMap s (h * (∑ j, C (c j) * X ^ j) ^ 2)`. -/
theorem dotProduct_localizingHankelMatrix_mulVec (s : ℕ → ℝ) (h : ℝ[X]) {N : ℕ}
    (c : Fin N → ℝ) :
    dotProduct c ((localizingHankelMatrix s h N).mulVec c) =
      momentLinearMap s (h * (∑ j : Fin N, C (c j) * X ^ (j : ℕ)) ^ 2) := by
  have hpoly : h * (∑ j : Fin N, C (c j) * X ^ (j : ℕ)) ^ 2 =
      ∑ j : Fin N, ∑ k : Fin N, (c j * c k) • (h * X ^ ((j : ℕ) + (k : ℕ))) := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_C_mul, C.map_mul, pow_add]
    ring
  rw [hpoly, map_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul, ← localizingHankelMatrix_apply_eq_momentLinearMap]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The quadratic form of `MeasureTheory.hankelMatrix s N` at $c : \mathrm{Fin}\,N \to \mathbb{R}$
equals `momentLinearMap s ((∑ j, C (c j) * X ^ j) ^ 2)`. -/
theorem dotProduct_hankelMatrix_mulVec (s : ℕ → ℝ) {N : ℕ} (c : Fin N → ℝ) :
    dotProduct c ((MeasureTheory.hankelMatrix s N).mulVec c) =
      momentLinearMap s ((∑ j : Fin N, C (c j) * X ^ (j : ℕ)) ^ 2) := by
  simpa only [localizingHankelMatrix_one, one_mul] using
    dotProduct_localizingHankelMatrix_mulVec s 1 c

/-- A localizing Hankel matrix `localizingHankelMatrix s h N` is positive semidefinite if and only
if $L_s(h P^2) \ge 0$ for every polynomial $P(X) = \sum_{j < N} c_j X^j$. -/
theorem posSemidef_localizingHankelMatrix_iff (s : ℕ → ℝ) (h : ℝ[X]) (N : ℕ) :
    (localizingHankelMatrix s h N).PosSemidef ↔
      ∀ c : Fin N → ℝ,
        0 ≤ momentLinearMap s (h * (∑ j : Fin N, C (c j) * X ^ (j : ℕ)) ^ 2) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ c ↦ ?_,
    fun hquad ↦ ⟨isHermitian_localizingHankelMatrix s h N, fun c ↦ ?_⟩⟩
  · simpa only [star_trivial, dotProduct_localizingHankelMatrix_mulVec] using hquad c
  · simpa only [star_trivial, dotProduct_localizingHankelMatrix_mulVec] using hquad c

/-- Every $0 \times 0$ localizing Hankel matrix is positive semidefinite. -/
@[simp]
theorem posSemidef_localizingHankelMatrix_zero (s : ℕ → ℝ) (h : ℝ[X]) :
    (localizingHankelMatrix s h 0).PosSemidef := by
  rw [posSemidef_localizingHankelMatrix_iff]
  intro c
  simp

private lemma polynomial_eq_sum_fin {d : ℕ} {f : ℝ[X]} (hf : f.natDegree ≤ d) :
    f = ∑ j : Fin (d + 1), C (f.coeff j) * X ^ (j : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ C (f.coeff k) * X ^ k) (d + 1)]
  ext k
  change f.coeff k = (lcoeff ℝ k) (∑ i ∈ Finset.range (d + 1), C (f.coeff i) * X ^ i)
  rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  by_cases hk : k < d + 1
  · simp [hk]
  · have hlt : f.natDegree < k := lt_of_le_of_lt hf (Nat.not_lt.mp hk)
    rw [coeff_eq_zero_of_natDegree_lt hlt]
    symm
    exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun hEq ↦ absurd hEq (by
      have hi' := Finset.mem_range.mp hi
      omega)

/-- `(localizingHankelMatrix s h (d + 1)).PosSemidef` holds if and only if $L_s(h p) \ge 0$ for
every degree-bounded sum of squares $p$ of half-degree bound $d$. -/
theorem posSemidef_localizingHankelMatrix_iff_mul_isUniBoundedSOS_nonneg
    (s : ℕ → ℝ) (h : ℝ[X]) (d : ℕ) :
    (localizingHankelMatrix s h (d + 1)).PosSemidef ↔
      ∀ p : ℝ[X], IsUniBoundedSOS d p → 0 ≤ momentLinearMap s (h * p) := by
  rw [posSemidef_localizingHankelMatrix_iff]
  constructor
  · intro hpsd p hp
    rcases isUniBoundedSOS_iff.mp hp with ⟨m, f, hdeg, rfl⟩
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [polynomial_eq_sum_fin (hdeg i)]
    exact hpsd fun j ↦ (f i).coeff j
  · intro hnonneg c
    let p : ℝ[X] := ∑ j : Fin (d + 1), C (c j) * X ^ (j : ℕ)
    have hp_deg : p.natDegree ≤ d := by
      refine (natDegree_sum_le Finset.univ
        fun j : Fin (d + 1) ↦ C (c j) * X ^ (j : ℕ)).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j _ ↦ ?_⟩
      exact (natDegree_C_mul_X_pow_le (c j) j).trans (Nat.lt_succ_iff.mp j.isLt)
    exact hnonneg (p ^ 2) (IsUniBoundedSOS.sq hp_deg)

/-- `(MeasureTheory.hankelMatrix s (d + 1)).PosSemidef` holds if and only if $L_s(p) \ge 0$ for
every polynomial `p` satisfying `IsUniBoundedSOS d p`. -/
theorem posSemidef_hankelMatrix_iff_isUniBoundedSOS_nonneg (s : ℕ → ℝ) (d : ℕ) :
    (MeasureTheory.hankelMatrix s (d + 1)).PosSemidef ↔
      ∀ p : ℝ[X], IsUniBoundedSOS d p → 0 ≤ momentLinearMap s p := by
  simpa only [localizingHankelMatrix_one, one_mul] using
    posSemidef_localizingHankelMatrix_iff_mul_isUniBoundedSOS_nonneg s 1 d

/-- If the Hankel matrix of order $d + 1$ and the localizing Hankel matrix of order $d$ for
$(X - a)(b - X)$ are positive semidefinite, then `momentLinearMap s` is nonnegative on
`intervalSOSCone a b (2 * d)`. -/
theorem momentLinearMap_nonneg_of_mem_intervalSOSCone {a b : ℝ} {d : ℕ} {s : ℕ → ℝ}
    (hM : (MeasureTheory.hankelMatrix s (d + 1)).PosSemidef)
    (hL : (localizingHankelMatrix s ((X - C a) * (C b - X)) d).PosSemidef) :
    ∀ p ∈ intervalSOSCone a b (2 * d), 0 ≤ momentLinearMap s p := by
  rcases d with _ | m
  · intro p hp
    rw [mul_zero, mem_intervalSOSCone_zero_iff] at hp
    exact (posSemidef_hankelMatrix_iff_isUniBoundedSOS_nonneg s 0).mp hM p hp
  · intro p hp
    rw [mem_intervalSOSCone_two_mul_succ_iff] at hp
    rcases hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    rw [map_add]
    have h0 := (posSemidef_hankelMatrix_iff_isUniBoundedSOS_nonneg s (m + 1)).mp hM s₀ hs₀
    have h1 := (posSemidef_localizingHankelMatrix_iff_mul_isUniBoundedSOS_nonneg s
      ((X - C a) * (C b - X)) m).mp hL s₁ hs₁
    exact add_nonneg h0 h1

/-- `momentLinearMap s` is nonnegative on `intervalSOSCone a b (2 * d)` if and only if both
`MeasureTheory.hankelMatrix s (d + 1)` and `localizingHankelMatrix s ((X - C a) * (C b - X)) d`
are positive semidefinite. -/
theorem momentLinearMap_nonneg_on_intervalSOSCone_iff (a b : ℝ) (d : ℕ) (s : ℕ → ℝ) :
    (∀ p ∈ intervalSOSCone a b (2 * d), 0 ≤ momentLinearMap s p) ↔
      (MeasureTheory.hankelMatrix s (d + 1)).PosSemidef ∧
        (localizingHankelMatrix s ((X - C a) * (C b - X)) d).PosSemidef := by
  refine ⟨fun hcone ↦ ⟨?_, ?_⟩,
    fun ⟨hM, hL⟩ ↦ momentLinearMap_nonneg_of_mem_intervalSOSCone hM hL⟩
  · rw [posSemidef_hankelMatrix_iff_isUniBoundedSOS_nonneg]
    intro p hp
    refine hcone p ?_
    rcases d with _ | m
    · simpa using hp
    · rw [mem_intervalSOSCone_two_mul_succ_iff]
      exact ⟨p, 0, hp, .zero _, by ring⟩
  · rcases d with _ | m
    · exact posSemidef_localizingHankelMatrix_zero s _
    · rw [posSemidef_localizingHankelMatrix_iff_mul_isUniBoundedSOS_nonneg]
      intro p hp
      refine hcone ((X - C a) * (C b - X) * p) ?_
      rw [mem_intervalSOSCone_two_mul_succ_iff]
      exact ⟨0, p, .zero _, hp, by ring⟩

end LocalizingHankel

section CompactIntervalMoment

private def momentCurve (d : ℕ) (x : ℝ) : Fin (2 * d + 1) → ℝ :=
  fun k ↦ x ^ (k : ℕ)

private lemma continuous_momentCurve (d : ℕ) : Continuous (momentCurve d) :=
  continuous_pi fun k ↦ continuous_id.pow (k : ℕ)

/-- If $a < b$, $s_0 = 1$, and `momentLinearMap s` is nonnegative on
`intervalSOSCone a b (2 * d)`, then the truncated moment vector $(s_0, \dots, s_{2d})$ is
realized by a finite convex combination of Dirac point masses in $[a, b]$. -/
theorem exists_fintype_dirac_moments_eq_of_nonneg_intervalSOSCone {a b : ℝ} (hab : a < b) (d : ℕ)
    {s : ℕ → ℝ} (hs0 : s 0 = 1)
    (hcone : ∀ p ∈ intervalSOSCone a b (2 * d), 0 ≤ momentLinearMap s p) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (pts : Fin m → ℝ),
      (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∀ r, pts r ∈ Set.Icc a b) ∧
        ∀ k ≤ 2 * d, ∑ r, w r * pts r ^ k = s k := by
  let S : Set (Fin (2 * d + 1) → ℝ) := momentCurve d '' Set.Icc a b
  let K : Set (Fin (2 * d + 1) → ℝ) := convexHull ℝ S
  have hS_compact : IsCompact S := isCompact_Icc.image (continuous_momentCurve d)
  have hK_compact : IsCompact K := hS_compact.convexHull
  have hK_closed : IsClosed K := hK_compact.isClosed
  let sVec : Fin (2 * d + 1) → ℝ := fun k ↦ s (k : ℕ)
  have hs_mem : sVec ∈ K := by
    by_contra hs_not_mem
    obtain ⟨f, u, hf_lt, hf_gt⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ S) hK_closed hs_not_mem
    let p : ℝ[X] := (∑ k : Fin (2 * d + 1), C (f (Pi.single k 1)) * X ^ (k : ℕ)) - C u
    have hp_deg : p.natDegree ≤ 2 * d := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      refine (natDegree_sum_le Finset.univ
        fun k : Fin (2 * d + 1) ↦ C (f (Pi.single k 1)) * X ^ (k : ℕ)).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k _ ↦ ?_⟩
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.isLt)
    have hf_eval : ∀ y : Fin (2 * d + 1) → ℝ,
        f y = ∑ k : Fin (2 * d + 1), y k * f (Pi.single k 1) := by
      intro y
      have hy_eq : y = ∑ k : Fin (2 * d + 1), y k • Pi.single k (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy_eq, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hp_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x := by
      intro x hx
      have hfx : u < f (momentCurve d x) :=
        hf_gt (momentCurve d x) (subset_convexHull ℝ S ⟨x, hx, rfl⟩)
      have heval : p.eval x = f (momentCurve d x) - u := by
        rw [hf_eval (momentCurve d x)]
        change evalRingHom x p = _
        dsimp only [p]
        rw [map_sub, map_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, map_pow]
          change (C (f (Pi.single k 1))).eval x * (X.eval x) ^ (k : ℕ) = _
          rw [eval_C, eval_X, mul_comm]
          rfl
        · exact eval_C
      linarith
    have hp_cone : p ∈ intervalSOSCone a b (2 * d) :=
      (mem_intervalSOSCone_iff hab).mpr ⟨hp_deg, hp_nonneg⟩
    have hp_mom : 0 ≤ momentLinearMap s p := hcone p hp_cone
    have hmom_eq : momentLinearMap s p = f sVec - u := by
      rw [hf_eval sVec]
      simp only [p, map_sub, map_sum, ← smul_eq_C_mul, map_smul, momentLinearMap_X_pow,
        smul_eq_mul]
      have hC_u : momentLinearMap s (C u) = u := by
        rw [← mul_one (C u), ← smul_eq_C_mul, map_smul, show (1 : ℝ[X]) = X ^ 0 by simp,
          momentLinearMap_X_pow, hs0, smul_eq_mul, mul_one]
      rw [hC_u]
      refine sub_left_inj.mpr (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
    linarith
  rcases mem_convexHull_iff_exists_fintype.mp hs_mem with ⟨ι, instFin, w, z, hw0, hw1, hz, hsum⟩
  let m := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  have hpts_spec : ∀ r : Fin m, ∃ x ∈ Set.Icc a b, momentCurve d x = z (e r) := fun r ↦ hz (e r)
  let pts : Fin m → ℝ := fun r ↦ Classical.choose (hpts_spec r)
  refine ⟨m, fun r ↦ w (e r), pts, fun r ↦ hw0 (e r), ?_, fun r ↦ (Classical.choose_spec
    (hpts_spec r)).1, fun k hk ↦ ?_⟩
  · simpa only [← Equiv.sum_comp e w] using hw1
  · have hcoord := congr_fun hsum ⟨k, Nat.lt_succ_of_le hk⟩
    have hzr : ∀ r : Fin m, z (e r) ⟨k, Nat.lt_succ_of_le hk⟩ = pts r ^ k := fun r ↦ by
      rw [← (Classical.choose_spec (hpts_spec r)).2]
      rfl
    have hsum_e : (∑ r : Fin m, w (e r) * z (e r) ⟨k, Nat.lt_succ_of_le hk⟩) =
        ∑ i : ι, w i * z i ⟨k, Nat.lt_succ_of_le hk⟩ :=
      Equiv.sum_comp e fun i ↦ w i * z i ⟨k, Nat.lt_succ_of_le hk⟩
    have hsum_coord : (∑ i : ι, w i • z i) ⟨k, Nat.lt_succ_of_le hk⟩ =
        ∑ i : ι, w i * z i ⟨k, Nat.lt_succ_of_le hk⟩ := by
      simp [Finset.sum_apply, smul_eq_mul]
    rw [← hsum_coord, hcoord] at hsum_e
    calc
      ∑ r : Fin m, w (e r) * pts r ^ k
          = ∑ r : Fin m, w (e r) * z (e r) ⟨k, Nat.lt_succ_of_le hk⟩ :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hzr r]
      _ = s k := hsum_e

/-- **Finite atomic realization on $[a, b]$**: if $a < b$, $s_0 = 1$,
`(MeasureTheory.hankelMatrix s (d + 1)).PosSemidef`, and
`(localizingHankelMatrix s ((X - C a) * (C b - X)) d).PosSemidef`, then $(s_0, \dots, s_{2d})$
are the moments of a finite convex combination of point masses in $[a, b]$. -/
theorem exists_fintype_dirac_moments_eq_of_mem_intervalSOSCone {a b : ℝ} (hab : a < b) (d : ℕ)
    {s : ℕ → ℝ} (hs0 : s 0 = 1)
    (hM : (MeasureTheory.hankelMatrix s (d + 1)).PosSemidef)
    (hL : (localizingHankelMatrix s ((X - C a) * (C b - X)) d).PosSemidef) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (pts : Fin m → ℝ),
      (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∀ r, pts r ∈ Set.Icc a b) ∧
        ∀ k ≤ 2 * d, ∑ r, w r * pts r ^ k = s k :=
  exists_fintype_dirac_moments_eq_of_nonneg_intervalSOSCone hab d hs0
    (momentLinearMap_nonneg_of_mem_intervalSOSCone hM hL)

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (ν : ι → Measure α) (s : Set α) :
    (∑ i ∈ t, ν i) s = ∑ i ∈ t, ν i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (ν : ι → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ t, Integrable f (ν i)) :
    Integrable f (∑ i ∈ t, ν i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add_measure
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (ν : ι → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ t, Integrable f (ν i)) :
    ∫ x, f x ∂(∑ i ∈ t, ν i) = ∑ i ∈ t, ∫ x, f x ∂(ν i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his]
    have hi : Integrable f (ν i) := hf i (Finset.mem_insert_self i s)
    have hs : Integrable f (∑ j ∈ s, ν j) :=
      integrable_finset_sum_measure s ν f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add_measure hi hs, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integrable_poly_of_measure_Icc_compl_eq_zero {a b : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hsupp : μ (Set.Icc a b)ᶜ = 0) (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x) μ := by
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := ae_iff.mpr hsupp
  let R : ℝ := max |a| |b|
  let C0 : ℝ := ∑ k ∈ p.support, |p.coeff k| * R ^ k
  refine (integrable_const C0).mono' p.continuous.aestronglyMeasurable ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs, eval_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_pow]
  have hxR : |x| ≤ R := abs_le.mpr
    ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
      by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hxR k) (abs_nonneg _)

/-- **Truncated moment theorem on $[a, b]$ (sufficiency)**: if $a < b$, $s_0 = 1$,
`(MeasureTheory.hankelMatrix s (d + 1)).PosSemidef`, and
`(localizingHankelMatrix s ((X - C a) * (C b - X)) d).PosSemidef`, then there exists a regular
Borel probability measure $\mu$ supported on $[a, b]$ whose moments of order $\le 2d$ match $s$.
-/
theorem exists_probMeasure_Icc_moments_eq {a b : ℝ} (hab : a < b) (d : ℕ) {s : ℕ → ℝ}
    (hs0 : s 0 = 1) (hM : (MeasureTheory.hankelMatrix s (d + 1)).PosSemidef)
    (hL : (localizingHankelMatrix s ((X - C a) * (C b - X)) d).PosSemidef) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.Regular ∧ μ (Set.Icc a b)ᶜ = 0 ∧
      ∀ k ≤ 2 * d, ∫ x : ℝ, x ^ k ∂μ = s k := by
  obtain ⟨m, w, pts, hw0, hw1, hpts, hmom⟩ :=
    exists_fintype_dirac_moments_eq_of_mem_intervalSOSCone hab d hs0 hM hL
  let μ : Measure ℝ := ∑ r : Fin m, ENNReal.ofReal (w r) • Measure.dirac (pts r)
  have hprob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]
    rw [measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hw0 r, hw1, ENNReal.ofReal_one]⟩
  have hreg : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have hsupp : μ (Set.Icc a b)ᶜ = 0 := by
    dsimp only [μ]
    rw [measure_finset_sum_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' (pts r) measurableSet_Icc.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hpts r)), mul_zero]
  refine ⟨μ, hprob, hreg, hsupp, fun k hk ↦ ?_⟩
  have hint : ∀ r ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun x : ℝ ↦ x ^ k) (ENNReal.ofReal (w r) • Measure.dirac (pts r)) :=
    fun r _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [show μ = ∑ r : Fin m, ENNReal.ofReal (w r) • Measure.dirac (pts r) from rfl,
    integral_finset_sum_measure Finset.univ _ _ hint]
  calc
    ∑ r : Fin m, ∫ x : ℝ, x ^ k ∂(ENNReal.ofReal (w r) • Measure.dirac (pts r))
        = ∑ r : Fin m, w r * pts r ^ k := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hw0 r), smul_eq_mul, integral_dirac]
    _ = s k := hmom k hk

/-- **Truncated moment theorem on $[a, b]$ (equivalence)**: for $a < b$, $d \in \mathbb{N}$, and
$s : \mathbb{N} \to \mathbb{R}$, there exists a regular Borel probability measure $\mu$ on
$\mathbb{R}$ supported on $[a, b]$ matching $s_0, \dots, s_{2d}$ if and only if $s_0 = 1$,
`MeasureTheory.hankelMatrix s (d + 1)` is positive semidefinite, and
`localizingHankelMatrix s ((X - C a) * (C b - X)) d` is positive semidefinite. -/
theorem exists_probMeasure_Icc_moments_eq_iff {a b : ℝ} (hab : a < b) (d : ℕ) (s : ℕ → ℝ) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.Regular ∧ μ (Set.Icc a b)ᶜ = 0 ∧
      ∀ k ≤ 2 * d, ∫ x : ℝ, x ^ k ∂μ = s k) ↔
      s 0 = 1 ∧ (MeasureTheory.hankelMatrix s (d + 1)).PosSemidef ∧
        (localizingHankelMatrix s ((X - C a) * (C b - X)) d).PosSemidef := by
  refine ⟨?_, fun ⟨hs0, hM, hL⟩ ↦ exists_probMeasure_Icc_moments_eq hab d hs0 hM hL⟩
  rintro ⟨μ, hprob, _, hsupp, hmom⟩
  have hs0 : s 0 = 1 := by
    simpa [pow_zero, integral_const, probReal_univ] using (hmom 0 (Nat.zero_le _)).symm
  refine ⟨hs0, (momentLinearMap_nonneg_on_intervalSOSCone_iff a b d s).mp fun p hp ↦ ?_⟩
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := ae_iff.mpr hsupp
  have hdeg : p.natDegree ≤ 2 * d := natDegree_le_of_mem_intervalSOSCone hp
  have hlin : momentLinearMap s p = ∫ x : ℝ, p.eval x ∂μ := by
    have hpow_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ := fun k ↦ by
      simpa using integrable_poly_of_measure_Icc_compl_eq_zero hsupp (X ^ k)
    have hp_eq : (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ ∑ k ∈ p.support, p.coeff k * x ^ k :=
      funext fun x ↦ eval_eq_sum
    rw [hp_eq, integral_finsetSum p.support fun k _ ↦ (hpow_int k).const_mul (p.coeff k)]
    rw [momentLinearMap_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_const_mul, hmom k ((le_natDegree_of_mem_supp k hk).trans hdeg)]
  rw [hlin]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hae] with x hx
  exact eval_nonneg_of_mem_intervalSOSCone hp hx

private lemma X_sub_neg_one_mul_one_sub_X :
    (X - C (-1 : ℝ)) * (C (1 : ℝ) - X) = 1 - X ^ 2 := by
  simp only [map_neg, map_one]
  ring

/-- **Truncated moment theorem on $[-1, 1]$ (sufficiency)**: if $s_0 = 1$,
`(MeasureTheory.hankelMatrix s (d + 1)).PosSemidef`, and
`(localizingHankelMatrix s (1 - X ^ 2) d).PosSemidef`, then there exists a regular Borel
probability measure $\mu$ supported on $[-1, 1]$ matching $s_0, \dots, s_{2d}$. -/
theorem exists_probMeasure_Icc_negOne_one_moments_eq (d : ℕ) {s : ℕ → ℝ} (hs0 : s 0 = 1)
    (hM : (MeasureTheory.hankelMatrix s (d + 1)).PosSemidef)
    (hL : (localizingHankelMatrix s (1 - X ^ 2) d).PosSemidef) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.Regular ∧ μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      ∀ k ≤ 2 * d, ∫ x : ℝ, x ^ k ∂μ = s k := by
  rw [← X_sub_neg_one_mul_one_sub_X] at hL
  exact exists_probMeasure_Icc_moments_eq (by norm_num : (-1 : ℝ) < 1) d hs0 hM hL

/-- **Truncated moment theorem on $[-1, 1]$ (equivalence)**: for $d \in \mathbb{N}$ and
$s : \mathbb{N} \to \mathbb{R}$, there exists a regular Borel probability measure $\mu$
supported on $[-1, 1]$ matching $s_0, \dots, s_{2d}$ if and only if $s_0 = 1$,
`MeasureTheory.hankelMatrix s (d + 1)` is positive semidefinite, and
`localizingHankelMatrix s (1 - X ^ 2) d` is positive semidefinite. -/
theorem exists_probMeasure_Icc_negOne_one_moments_eq_iff (d : ℕ) (s : ℕ → ℝ) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.Regular ∧ μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      ∀ k ≤ 2 * d, ∫ x : ℝ, x ^ k ∂μ = s k) ↔
      s 0 = 1 ∧ (MeasureTheory.hankelMatrix s (d + 1)).PosSemidef ∧
        (localizingHankelMatrix s (1 - X ^ 2) d).PosSemidef := by
  simpa only [X_sub_neg_one_mul_one_sub_X] using
    exists_probMeasure_Icc_moments_eq_iff (by norm_num : (-1 : ℝ) < 1) d s

end CompactIntervalMoment

section MultivariateProductMoment

/-- **Multivariate product-measure moment realization on boxes**: given a finite index type
`ι : Type*`, bounds $a_i < b_i$, and coordinatewise moment sequences $s_i$ satisfying
$s_{i, 0} = 1$, Hankel positive semidefiniteness of order $d + 1$, and
$(X - a_i)(b_i - X)$-localizing Hankel positive semidefiniteness of order $d$, there exists
a family of regular Borel probability measures $\mu_i$ supported on $[a_i, b_i]$ whose product
`Measure.pi μ` is a regular Borel probability measure supported on $\prod_i [a_i, b_i]$
matching every multi-index moment $\prod_i s_{i, n_i}$ with $n_i \le 2d$. -/
theorem exists_pi_probMeasure_Icc_moments_eq {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) (d : ℕ) {s : ι → ℕ → ℝ} (hs0 : ∀ i, s i 0 = 1)
    (hM : ∀ i, (MeasureTheory.hankelMatrix (s i) (d + 1)).PosSemidef)
    (hL : ∀ i, (localizingHankelMatrix (s i) ((X - C (a i)) * (C (b i) - X)) d).PosSemidef) :
    ∃ μ : ι → Measure ℝ,
      (∀ i, IsProbabilityMeasure (μ i) ∧ (μ i).Regular ∧ μ i (Set.Icc (a i) (b i))ᶜ = 0) ∧
        IsProbabilityMeasure (Measure.pi μ) ∧ (Measure.pi μ).Regular ∧
          Measure.pi μ (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i))ᶜ = 0 ∧
            ∀ n : ι → ℕ, (∀ i, n i ≤ 2 * d) →
              ∫ x : ι → ℝ, (∏ i, x i ^ n i) ∂(Measure.pi μ) = ∏ i, s i (n i) := by
  choose μ hμ using fun i ↦
    exists_probMeasure_Icc_moments_eq (hab i) d (hs0 i) (hM i) (hL i)
  have hprob_i : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (hμ i).1
  have hpi_prob : IsProbabilityMeasure (Measure.pi μ) := inferInstance
  have hpi_reg : (Measure.pi μ).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (Measure.pi μ)
  let B : Set (ι → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hB_one : Measure.pi μ B = 1 := by
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hi_compl : μ i (Set.Icc (a i) (b i))ᶜ = 0 := (hμ i).2.2.1
    rw [measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ] at hi_compl
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hi_compl)
  have hB_compl : Measure.pi μ Bᶜ = 0 := by
    rw [measure_compl hB_meas (measure_ne_top _ _), measure_univ, hB_one, tsub_self]
  refine ⟨μ, fun i ↦ ⟨(hμ i).1, (hμ i).2.1, (hμ i).2.2.1⟩, hpi_prob, hpi_reg, hB_compl,
    fun n hn ↦ ?_⟩
  rw [MeasureTheory.integral_fintype_prod_eq_prod (fun i (t : ℝ) ↦ t ^ n i)]
  exact Finset.prod_congr rfl fun i _ ↦ (hμ i).2.2.2 (n i) (hn i)

/-- **Multivariate product-measure moment realization on $[-1, 1]^\iota$**: specialization of
`exists_pi_probMeasure_Icc_moments_eq` to $a_i = -1$, $b_i = 1$ with localizing polynomial
$1 - X^2$. -/
theorem exists_pi_probMeasure_negOne_one_moments_eq {ι : Type*} [Fintype ι] (d : ℕ)
    {s : ι → ℕ → ℝ} (hs0 : ∀ i, s i 0 = 1)
    (hM : ∀ i, (MeasureTheory.hankelMatrix (s i) (d + 1)).PosSemidef)
    (hL : ∀ i, (localizingHankelMatrix (s i) (1 - X ^ 2) d).PosSemidef) :
    ∃ μ : ι → Measure ℝ,
      (∀ i, IsProbabilityMeasure (μ i) ∧ (μ i).Regular ∧ μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) ∧
        IsProbabilityMeasure (Measure.pi μ) ∧ (Measure.pi μ).Regular ∧
          Measure.pi μ (Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
            ∀ n : ι → ℕ, (∀ i, n i ≤ 2 * d) →
              ∫ x : ι → ℝ, (∏ i, x i ^ n i) ∂(Measure.pi μ) = ∏ i, s i (n i) := by
  have hL' : ∀ i,
      (localizingHankelMatrix (s i) ((X - C (-1 : ℝ)) * (C (1 : ℝ) - X)) d).PosSemidef :=
    fun i ↦ by simpa only [X_sub_neg_one_mul_one_sub_X] using hL i
  exact exists_pi_probMeasure_Icc_moments_eq (fun _ ↦ by norm_num) d hs0 hM hL'

end MultivariateProductMoment

section Witnesses

/-- Positive witness: the truncated sequence $(1, 0, 1/2, 0, \dots)$ admits a regular Borel
probability measure on $[-1, 1]$ matching moments of order $k \le 2$. -/
theorem exists_probMeasure_Icc_negOne_one_moments_half :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.Regular ∧ μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      ∀ k ≤ 2, ∫ x : ℝ, x ^ k ∂μ =
        if k = 0 then (1 : ℝ) else if k = 2 then 1 / 2 else 0 := by
  let s : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 2 then 1 / 2 else 0
  have hs0 : s 0 = 1 := rfl
  have hs1 : s 1 = 0 := by norm_num [s]
  have hs2 : s 2 = 1 / 2 := by norm_num [s]
  have hM : (MeasureTheory.hankelMatrix s 2).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨MeasureTheory.isHermitian_hankelMatrix s 2, fun c ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, MeasureTheory.hankelMatrix_apply, Pi.star_apply,
      star_trivial]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    change 0 ≤ c 0 * (s 0 * c 0 + s 1 * c 1) + c 1 * (s 1 * c 0 + s 2 * c 1)
    rw [hs0, hs1, hs2]
    nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
  have hL : (localizingHankelMatrix s (1 - X ^ 2) 1).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_localizingHankelMatrix s (1 - X ^ 2) 1, fun c ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, localizingHankelMatrix_one_sub_X_sq_apply,
      Pi.star_apply, star_trivial, Fin.sum_univ_one, Fin.val_zero, Nat.zero_add]
    rw [hs0, hs2]
    nlinarith [sq_nonneg (c 0)]
  exact exists_probMeasure_Icc_negOne_one_moments_eq 1 hs0 hM hL

/-- Positive Hankel witness: the sequence $(1, 0, 2, 0, \dots)$ has a positive semidefinite
order-$1$ Hankel matrix $H_2(s) = \mathrm{diag}(1, 2)$. -/
theorem posSemidef_hankelMatrix_two_witness :
    (MeasureTheory.hankelMatrix
      (fun k ↦ if k = 0 then (1 : ℝ) else if k = 2 then 2 else 0) 2).PosSemidef := by
  let s : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 2 then 2 else 0
  have hs0 : s 0 = 1 := rfl
  have hs1 : s 1 = 0 := by norm_num [s]
  have hs2 : s 2 = 2 := by norm_num [s]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨MeasureTheory.isHermitian_hankelMatrix s 2, fun c ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, MeasureTheory.hankelMatrix_apply, Pi.star_apply,
    star_trivial, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.add_zero]
  change 0 ≤ c 0 * (s 0 * c 0 + s 1 * c 1) + c 1 * (s 1 * c 0 + s 2 * c 1)
  rw [hs0, hs1, hs2]
  nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]

/-- Negative localizing witness: for $s = (1, 0, 2, 0, \dots)$, the order-$1$ localizing Hankel
matrix for $1 - X^2$ has single entry $s_0 - s_2 = -1 < 0$, so it is not positive semidefinite. -/
theorem not_posSemidef_localizingHankelMatrix_two :
    ¬ (localizingHankelMatrix
      (fun k ↦ if k = 0 then (1 : ℝ) else if k = 2 then 2 else 0) (1 - X ^ 2) 1).PosSemidef := by
  intro hpsd
  have h := hpsd.dotProduct_mulVec_nonneg (fun _ ↦ 1)
  simp only [dotProduct, Matrix.mulVec, localizingHankelMatrix_one_sub_X_sq_apply, Pi.star_apply,
    star_trivial, Fin.sum_univ_one, Fin.val_zero, Nat.zero_add] at h
  norm_num at h

/-- No regular Borel probability measure supported on $[-1, 1]$ realizes moments $(1, 0, 2)$. -/
theorem not_exists_probMeasure_Icc_negOne_one_moments_two :
    ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.Regular ∧ μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      ∀ k ≤ 2, ∫ x : ℝ, x ^ k ∂μ =
        if k = 0 then (1 : ℝ) else if k = 2 then 2 else 0 := by
  rw [exists_probMeasure_Icc_negOne_one_moments_eq_iff 1]
  intro ⟨_, _, hL⟩
  exact not_posSemidef_localizingHankelMatrix_two hL

end Witnesses

end Optimization.SumOfSquares
