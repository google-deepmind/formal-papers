module

public import PaperLib.NumericalAnalysis.Approximation.GaussianQuadrature.Quadrature
public import PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.Spectral
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian Quadrature Barrier and Multivariate Tensor-Product Barrier

Establishes the degree-$k$ weak Marcinkiewicz–Zygmund (MZ) impossibility barrier for finite
$k$-point quadrature rules on $\mathbb{R}$, exact diagonal Gram spectra for $k$-point Gaussian
rules at degree $n = k$, specializations to three-term orthonormal systems and positive-weight
measures on bounded or unbounded open intervals, multivariate tensor-product Gaussian barriers,
and concrete `[Nontrivial]` non-vacuity witnesses:

1. **General $k$-point univariate barrier (`Quadrature.poly_mz_barrier`)**: for any $k \le n$,
   nonnegative $k$-point rule $(u, z)$, and $L^2(\mu)$-orthonormal polynomial basis
   $\{\psi_0, \dots, \psi_n\}$ ($\deg \psi_j = j$) with positive-definite quadratic form on nonzero
   polynomials of degree at most $k$, one has $A^* = 0$, $\eta^* \ge 1$, and failure of
   `HasWeakMZRelError` for every $\eta < 1$ (including $k = 0$).
2. **Exact Gaussian spectrum at $n = k$ (`Quadrature.massMatrix_gauss_eq_diagonal`,
   `Quadrature.mzRelConst_gauss_eq_one`,
   `Quadrature.abs_integral_sq_sub_quadInner_gauss_eq_one_iff`)**:
   at $n = k \ge 1$, any $k$-point rule vanishing on $\psi_k$ and exact on $\mathcal{P}_{2k-1}$
   satisfies $\int p^2\,d\mu - \langle p, p \rangle_{u, z} = c_k^2$,
   $G = \mathrm{diag}(1, \dots, 1, 0)$, $A^*(k) = 0$, $B^*(k) = 1$, $\eta^*(k) = 1$, worst-case
   unit polynomials $\pm \psi_k$, and monotonicity $A^*(n) = 0$ and $\eta^*(n) \ge 1$ for all
   $n \ge k$.
3. **Three-term orthonormal system and positive-weight interval specializations**: exact transition
   at $n < k$ ($\eta^* = 0$), $n = k$ ($\eta^* = 1$), and $n \ge k$ ($A^* = 0, \eta^* \ge 1$) for
   `Polynomial.IsThreeTermOrthonormalSystem`, plus automatic positive definiteness
   $0 < \int q^2\,d\mu$ for `(volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))` on any
   nonempty open set `s : Set ℝ` (`Set.Ioo a b`, `Set.Ioi a`, `Set.univ`, etc.) with $w > 0$ on `s`.
4. **Multivariate tensor-product Gaussian barrier (`Quadrature.tensor_gaussian_mz_barrier`)**: for
   product measures `Measure.pi μ` on `Fin d → ℝ`, product rules `(tensorWeights u, tensorNodes z)`,
   and `tensorPolyFamily ψ n` indexed by `MvPolynomial.PrincipalLattice d n`, whenever some
   coordinate satisfies $k_{r_0} \le n$, one has $A^* = 0$ and $\eta^* \ge 1$.
5. **Non-vacuity witnesses**: 1-point Gauss–Chebyshev witness via
   `Polynomial.exists_isThreeTermOrthonormalSystem_measureT` ($n = 0, 1, 2$), 2D product-Chebyshev
   tensor witness, and unbounded Gaussian-weight witness on `Set.univ`.

## Main declarations

* `Quadrature.mzLowerConst_poly_eq_zero_of_le`, `Quadrature.one_le_mzRelConst_poly_of_le`,
  `Quadrature.not_hasWeakMZRelError_poly_of_le`, `Quadrature.poly_mz_barrier`.
* `Quadrature.integral_sq_sub_quadInner_gauss_eq`, `Quadrature.massMatrix_gauss_eq_diagonal`,
  `Quadrature.mzLowerConst_gauss_eq_zero`, `Quadrature.mzUpperConst_gauss_eq_one`,
  `Quadrature.mzRelConst_gauss_eq_one`, `Quadrature.abs_integral_sq_sub_quadInner_gauss_eq_one_iff`,
  `Quadrature.mzLowerConst_gauss_eq_zero_of_le`, `Quadrature.one_le_mzRelConst_gauss_of_le`.
* `Quadrature.mzRelConst_threeTerm_gauss_lt`, `Quadrature.mzRelConst_threeTerm_gauss_eq`,
  `Quadrature.one_le_mzRelConst_threeTerm_gauss_of_le`,
  `Quadrature.abs_integral_sq_sub_quadInner_threeTerm_gauss_eq_one_iff`.
* `Quadrature.integral_eval_sq_pos_withDensity_of_isOpen`,
  `Quadrature.poly_mz_barrier_withDensity_of_isOpen`,
  `Quadrature.mzRelConst_gauss_withDensity_lt`, `Quadrature.mzRelConst_gauss_withDensity_eq`,
  `Quadrature.one_le_mzRelConst_gauss_withDensity_of_le`.
* `Quadrature.tensorWeights`, `Quadrature.tensorNodes`, `Quadrature.tensorPolyFamily`,
  `Quadrature.tensorPolyFamily_isL2Orthonormal`, `Quadrature.const_mem_span_tensorPolyFamily`,
  `Quadrature.tensor_gaussian_mz_barrier`, `Quadrature.tensor_threeTerm_gaussian_mz_barrier`.
* `Quadrature.chebyshev_onePoint_gauss_barrier_witness`,
  `Quadrature.tensor_chebyshev_onePoint_gauss_barrier_witness`,
  `Quadrature.gaussian_univ_mz_barrier_witness`.

## References

* Congpei An, Alvise Sommariva, Marco Vianello, *On the role of weak Marcinkiewicz-Zygmund
  constants in polynomial approximation by orthogonal bases*, arXiv:2601.04708 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped Polynomial Matrix ENNReal

namespace Quadrature

/-! ### 1. Polynomial Span Helpers and General `k`-Point Barrier (`thm:approx-gaussian-mz-barrier`)
-/

section GeneralBarrier

private lemma poly_ne_zero_of_isL2Orthonormal {μ : Measure ℝ} {n : ℕ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal μ (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x))
    {j : ℕ} (hj : j ≤ n) : ψ j ≠ 0 := by
  cases j with
  | zero =>
    intro h0
    have hself := hΦ.integral_self ⟨0, Nat.zero_lt_succ n⟩
    simp [h0] at hself
  | succ m =>
    intro h0
    have hd := hdeg (m + 1) hj
    rw [h0, Polynomial.natDegree_zero] at hd
    omega

private lemma mem_span_polyEval_of_natDegree_le {n k : ℕ} (hkn : k ≤ n) {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ n, (ψ j).natDegree = j) (hne : ∀ j ≤ n, ψ j ≠ 0)
    {q : ℝ[X]} (hq : q.natDegree ≤ k) :
    (fun x ↦ q.eval x) ∈
      Submodule.span ℝ (Set.range fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x) := by
  let ψ' : ℕ → ℝ[X] := fun j ↦ if j ≤ n then ψ j else Polynomial.X ^ j
  have hdeg' : ∀ j : ℕ, (ψ' j).degree = j := fun j ↦ by
    dsimp [ψ']
    split_ifs with hj
    · rw [Polynomial.degree_eq_natDegree (hne j hj), hdeg j hj]
    · rw [Polynomial.degree_X_pow]
  let S : Polynomial.Sequence ℝ := ⟨ψ', hdeg'⟩
  have hunit : ∀ j ≤ k, IsUnit (S j).leadingCoeff := fun j hj ↦ by
    have hj_le : j ≤ n := hj.trans hkn
    dsimp [S, ψ']
    rw [ite_eq_left hj_le]
    exact isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (hne j hj_le))
  have hmem : q ∈ Polynomial.degreeLE ℝ k := by
    rw [Polynomial.mem_degreeLE]
    exact Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hq)
  rw [← S.span_degreeLE hunit] at hmem
  have heval_mem : ∀ p ∈ Submodule.span ℝ (S '' Set.Iic k),
      (fun x ↦ p.eval x) ∈
        Submodule.span ℝ (Set.range fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨j, hj, rfl⟩ := hr
      have hj_le : j ≤ n := (Set.mem_Iic.mp hj).trans hkn
      refine Submodule.subset_span ⟨⟨j, Nat.lt_succ_of_le hj_le⟩, ?_⟩
      ext x
      dsimp [S, ψ']
      rw [ite_eq_left hj_le]
    | zero =>
      rw [show (fun x : ℝ ↦ (0 : ℝ[X]).eval x) = 0 from by ext x; simp]
      exact Submodule.zero_mem _
    | add r₁ r₂ _ _ ih₁ ih₂ =>
      rw [show (fun x ↦ (r₁ + r₂).eval x) = (fun x ↦ r₁.eval x) + fun x ↦ r₂.eval x from by
        ext x; simp]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c r _ ih =>
      rw [show (fun x ↦ (c • r).eval x) = c • (fun x ↦ r.eval x) from by ext x; simp]
      exact Submodule.smul_mem _ c ih
  exact heval_mem q hmem

private lemma integrable_eval_sq_of_natDegree_le {μ : Measure ℝ} {n : ℕ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal μ (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x))
    {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    Integrable (fun x ↦ q.eval x ^ 2) μ := by
  have hne : ∀ j ≤ n, ψ j ≠ 0 := fun j hj ↦ poly_ne_zero_of_isL2Orthonormal hdeg hΦ hj
  have hmem := mem_span_polyEval_of_natDegree_le le_rfl hdeg hne hq
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hfun : (fun x ↦ q.eval x ^ 2) =
      fun x ↦ (∑ j : Fin (n + 1), c j * (ψ j).eval x) ^ 2 := by
    ext x
    have hx := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx
    rw [hx]
  rw [hfun]
  exact integrable_sq_sum_smul hΦ c

private lemma nodalPoly_spec {k : ℕ} (z : Fin k → ℝ) :
    let r : ℝ[X] := ∏ l : Fin k, (Polynomial.X - Polynomial.C (z l))
    r ≠ 0 ∧ r.natDegree = k ∧ ∀ l : Fin k, r.eval (z l) = 0 := by
  intro r
  have hmonic : r.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : r.natDegree = k := by
    rw [Polynomial.natDegree_prod _ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).ne_zero]
    simp
  have hroot : ∀ l : Fin k, r.eval (z l) = 0 := fun l ↦ by
    simp only [r, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp)
  exact ⟨hmonic.ne_zero, hdeg, hroot⟩

/-- Upper bound `mzLowerConst u z Φ ≤ 0` for any $k$-point rule (`k ≤ n`) against an
$L^2(\mu)$-orthonormal polynomial basis up to degree `n`. -/
theorem mzLowerConst_poly_le_zero_of_le {μ : Measure ℝ} {k n : ℕ} (hkn : k ≤ n)
    (u z : Fin k → ℝ) {ψ : ℕ → ℝ[X]} (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal μ (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x))
    (hpos : ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ k → 0 < ∫ x, q.eval x ^ 2 ∂μ) :
    mzLowerConst u z (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x) ≤ 0 := by
  let r : ℝ[X] := ∏ l : Fin k, (Polynomial.X - Polynomial.C (z l))
  obtain ⟨hr_ne, hr_deg, hr_root⟩ := nodalPoly_spec z
  have hr_pos : 0 < ∫ x, r.eval x ^ 2 ∂μ := hpos r hr_ne hr_deg.le
  have hne : ∀ j ≤ n, ψ j ≠ 0 := fun j hj ↦ poly_ne_zero_of_isL2Orthonormal hdeg hΦ hj
  have hr_mem := mem_span_polyEval_of_natDegree_le hkn hdeg hne hr_deg.le
  have hMZ := (hasWeakMZBounds_span_iff (w := u) (x := z) hΦ).mpr ⟨le_rfl, le_rfl⟩
  have hlo := hMZ.lower_le hr_mem
  have hquad0 : quadInner u z (fun x ↦ r.eval x) (fun x ↦ r.eval x) = 0 := by
    rw [quadInner_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by simp [r, hr_root l]
  rw [hquad0] at hlo
  nlinarith

/-- For any nonnegative $k$-point rule (`k ≤ n`) and $L^2(\mu)$-orthonormal polynomial basis
`ψ_0, ..., ψ_n` with `0 < ∫ q^2 dμ` for nonzero `q` of degree `≤ k`, `mzLowerConst u z Φ = 0`. -/
theorem mzLowerConst_poly_eq_zero_of_le {μ : Measure ℝ} {k n : ℕ} (hkn : k ≤ n)
    {u : Fin k → ℝ} (hu : ∀ l, 0 ≤ u l) (z : Fin k → ℝ) {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal μ (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x))
    (hpos : ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ k → 0 < ∫ x, q.eval x ^ 2 ∂μ) :
    mzLowerConst u z (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x) = 0 :=
  le_antisymm (mzLowerConst_poly_le_zero_of_le hkn u z hdeg hΦ hpos)
    (mzLowerConst_nonneg hu z _)

/-- Universal relative-error lower bound `1 ≤ mzRelConst u z Φ` for any $k$-point rule
(`k ≤ n`) and $L^2(\mu)$-orthonormal polynomial basis `ψ_0, ..., ψ_n`. -/
theorem one_le_mzRelConst_poly_of_le {μ : Measure ℝ} {k n : ℕ} (hkn : k ≤ n)
    (u z : Fin k → ℝ) {ψ : ℕ → ℝ[X]} (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal μ (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x))
    (hpos : ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ k → 0 < ∫ x, q.eval x ^ 2 ∂μ) :
    1 ≤ mzRelConst u z (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x) := by
  let r : ℝ[X] := ∏ l : Fin k, (Polynomial.X - Polynomial.C (z l))
  obtain ⟨hr_ne, hr_deg, hr_root⟩ := nodalPoly_spec z
  have hr_pos : 0 < ∫ x, r.eval x ^ 2 ∂μ := hpos r hr_ne hr_deg.le
  have hne : ∀ j ≤ n, ψ j ≠ 0 := fun j hj ↦ poly_ne_zero_of_isL2Orthonormal hdeg hΦ hj
  have hr_mem := mem_span_polyEval_of_natDegree_le hkn hdeg hne hr_deg.le
  have hrel := (hasWeakMZRelError_span_iff (w := u) (x := z) hΦ).mpr le_rfl
  have hbd := hrel.abs_sub_le hr_mem
  have hquad0 : quadInner u z (fun x ↦ r.eval x) (fun x ↦ r.eval x) = 0 := by
    rw [quadInner_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by simp [r, hr_root l]
  rw [hquad0, zero_sub, abs_neg, abs_of_pos hr_pos] at hbd
  exact le_of_mul_le_mul_right (by simpa using hbd) hr_pos

/-- Failure of `HasWeakMZRelError` on the polynomial span for every constant `η < 1` when
`k ≤ n`. -/
theorem not_hasWeakMZRelError_poly_of_le {μ : Measure ℝ} {k n : ℕ} (hkn : k ≤ n)
    (u z : Fin k → ℝ) {ψ : ℕ → ℝ[X]} (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal μ (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x))
    (hpos : ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ k → 0 < ∫ x, q.eval x ^ 2 ∂μ)
    {η : ℝ} (hη : η < 1) :
    ¬ HasWeakMZRelError u z μ
      (Submodule.span ℝ (Set.range fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x)) η := by
  rw [hasWeakMZRelError_span_iff hΦ]
  exact not_le_of_gt (hη.trans_le (one_le_mzRelConst_poly_of_le hkn u z hdeg hΦ hpos))

/-- **General $k$-point univariate weak MZ barrier**: for any `k ≤ n`, nonnegative `k`-point rule
`(u, z)`, and $L^2(\mu)$-orthonormal polynomials `ψ_0, ..., ψ_n` with `0 < ∫ q^2 dμ` on nonzero
polynomials of degree at most `k`, one has `mzLowerConst u z Φ = 0`, `1 ≤ mzRelConst u z Φ`, and
`∀ η < 1, ¬ HasWeakMZRelError u z μ (Submodule.span ℝ (Set.range Φ)) η`. -/
theorem poly_mz_barrier {μ : Measure ℝ} {k n : ℕ} (hkn : k ≤ n)
    {u : Fin k → ℝ} (hu : ∀ l, 0 ≤ u l) (z : Fin k → ℝ) {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal μ (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x))
    (hpos : ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ k → 0 < ∫ x, q.eval x ^ 2 ∂μ) :
    let Φ : Fin (n + 1) → ℝ → ℝ := fun j x ↦ (ψ j).eval x
    mzLowerConst u z Φ = 0 ∧
      1 ≤ mzRelConst u z Φ ∧
      ∀ η < 1, ¬ HasWeakMZRelError u z μ (Submodule.span ℝ (Set.range Φ)) η :=
  ⟨mzLowerConst_poly_eq_zero_of_le hkn hu z hdeg hΦ hpos,
    one_le_mzRelConst_poly_of_le hkn u z hdeg hΦ hpos,
    fun _ hη ↦ not_hasWeakMZRelError_poly_of_le hkn u z hdeg hΦ hpos hη⟩

end GeneralBarrier

/-! ### 2. Exact Gaussian Spectrum at `n = k` and Monotonicity
(`thm:approx-gaussian-mz-barrier`(ii)) -/

section ExactGaussianSpectrum

private lemma mul_mem_degreeLE_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j) {i j : Fin (k + 1)}
    (hi : (i : ℕ) < k) (hj : (j : ℕ) < k) :
    ψ j * ψ i ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ) := by
  rw [Polynomial.mem_degreeLE]
  have hdi : (ψ i).degree ≤ ((k - 1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans
      (Nat.cast_le.mpr ((hdeg i hi.le).le.trans (Nat.le_sub_one_of_lt hi)))
  have hdj : (ψ j).degree ≤ ((k - 1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans
      (Nat.cast_le.mpr ((hdeg j hj.le).le.trans (Nat.le_sub_one_of_lt hj)))
  calc (ψ j * ψ i).degree
      ≤ (ψ j).degree + (ψ i).degree := Polynomial.degree_mul_le _ _
    _ ≤ ((k - 1 : ℕ) : WithBot ℕ) + ((k - 1 : ℕ) : WithBot ℕ) := add_le_add hdj hdi
    _ = (((k - 1) + (k - 1) : ℕ) : WithBot ℕ) := by norm_cast
    _ ≤ ((2 * k - 1 : ℕ) : WithBot ℕ) := by
          exact_mod_cast (by omega : (k - 1) + (k - 1) ≤ 2 * k - 1)

/-- **Exact degree-`k` Gaussian quadrature discrepancy identity**: for `1 ≤ k`, a `k`-point rule
`(u, z)` vanishing on `ψ_k` and exact on `Polynomial.degreeLE ℝ (2 * k - 1)` satisfies
`∫ x, p x ^ 2 ∂μ - quadInner u z p p = c_k ^ 2` for every `p = ∑ j, c_j ψ_j`. -/
theorem integral_sq_sub_quadInner_gauss_eq {μ : Measure ℝ} {k : ℕ} (hk : 1 ≤ k)
    {u z : Fin k → ℝ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal μ (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x))
    (hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂μ = ∑ l : Fin k, u l * q.eval (z l))
    (c : Fin (k + 1) → ℝ) :
    (∫ x, (∑ j : Fin (k + 1), c j * (ψ j).eval x) ^ 2 ∂μ) -
        quadInner u z (fun x ↦ ∑ j : Fin (k + 1), c j * (ψ j).eval x)
          (fun x ↦ ∑ j : Fin (k + 1), c j * (ψ j).eval x) =
      c ⟨k, Nat.lt_succ_self k⟩ ^ 2 := by
  let q : ℝ[X] := ∑ j : Fin k, Polynomial.C (c j.castSucc) * ψ j
  have hq_deg : q ∈ Polynomial.degreeLE ℝ (k - 1 : ℕ) := by
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [Polynomial.C_mul']
    have hmem : ψ j ∈ Polynomial.degreeLE ℝ (k - 1 : ℕ) := by
      rw [Polynomial.mem_degreeLE]
      exact Polynomial.degree_le_natDegree.trans
        (Nat.cast_le.mpr ((hdeg j j.isLt.le).le.trans (Nat.le_sub_one_of_lt j.isLt)))
    exact (Polynomial.degreeLE ℝ (k - 1 : ℕ)).smul_mem _ hmem
  have hq2_deg : q ^ 2 ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ) := by
    rw [Polynomial.mem_degreeLE] at hq_deg ⊢
    calc (q ^ 2).degree
        ≤ q.degree + q.degree := by rw [sq]; exact Polynomial.degree_mul_le q q
      _ ≤ ((k - 1 : ℕ) : WithBot ℕ) + ((k - 1 : ℕ) : WithBot ℕ) := add_le_add hq_deg hq_deg
      _ = (((k - 1) + (k - 1) : ℕ) : WithBot ℕ) := by norm_cast
      _ ≤ ((2 * k - 1 : ℕ) : WithBot ℕ) := by
            exact_mod_cast (by omega : (k - 1) + (k - 1) ≤ 2 * k - 1)
  have hq_eval (x : ℝ) : q.eval x = ∑ j : Fin k, c j.castSucc * (ψ j).eval x := by
    dsimp [q]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp [Polynomial.coe_evalRingHom]
  have hp_at_node (l : Fin k) :
      (∑ j : Fin (k + 1), c j * (ψ j).eval (z l)) = q.eval (z l) := by
    rw [Fin.sum_univ_castSucc, hq_eval]
    simp [Fin.last, hroot l]
  have hquad_eq :
      quadInner u z (fun x ↦ ∑ j : Fin (k + 1), c j * (ψ j).eval x)
          (fun x ↦ ∑ j : Fin (k + 1), c j * (ψ j).eval x) =
        ∫ x, q.eval x ^ 2 ∂μ := by
    rw [quadInner_apply]
    have hsum : ∑ l : Fin k, u l * (∑ j : Fin (k + 1), c j * (ψ j).eval (z l)) *
        (∑ j : Fin (k + 1), c j * (ψ j).eval (z l)) =
        ∑ l : Fin k, u l * (q ^ 2).eval (z l) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hp_at_node l, Polynomial.eval_pow, sq, mul_assoc]
    rw [hsum, ← hexact (q ^ 2) hq2_deg]
    simp_rw [Polynomial.eval_pow]
  have hΦ_trunc : IsL2Orthonormal μ (fun j : Fin k ↦ fun x ↦ (ψ j).eval x) :=
    hΦ.comp_injective (Fin.castSucc_injective (n := k))
  have hq_int : ∫ x, q.eval x ^ 2 ∂μ = ∑ j : Fin k, c j.castSucc ^ 2 := by
    simp_rw [hq_eval]
    rw [integral_sq_sum_smul hΦ_trunc (fun j : Fin k ↦ c j.castSucc), dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  have hp_int : ∫ x, (∑ j : Fin (k + 1), c j * (ψ j).eval x) ^ 2 ∂μ =
      ∑ j : Fin (k + 1), c j ^ 2 := by
    rw [integral_sq_sum_smul hΦ c, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  rw [hquad_eq, hq_int, hp_int, Fin.sum_univ_castSucc]
  dsimp [Fin.last]
  ring

/-- **Exact diagonal Gram matrix at `n = k`**: for a `k`-point Gaussian rule (`1 ≤ k`),
`massMatrix u z Φ_k = Matrix.diagonal (fun j ↦ if (j : ℕ) = k then 0 else 1)`. -/
theorem massMatrix_gauss_eq_diagonal {μ : Measure ℝ} {k : ℕ} (hk : 1 ≤ k)
    {u z : Fin k → ℝ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal μ (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x))
    (hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂μ = ∑ l : Fin k, u l * q.eval (z l)) :
    massMatrix u z (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x) =
      Matrix.diagonal (fun j : Fin (k + 1) ↦ if (j : ℕ) = k then 0 else 1) := by
  ext i j
  rw [massMatrix_apply, Matrix.diagonal_apply]
  by_cases hi : (i : ℕ) = k
  · have hqi : quadInner u z (fun x ↦ (ψ j).eval x) (fun x ↦ (ψ i).eval x) = 0 := by
      rw [quadInner_apply]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [hi, hroot l]
    rw [hqi]
    by_cases hij : i = j
    · subst hij; simp [hi]
    · simp [hij]
  · by_cases hj : (j : ℕ) = k
    · have hqj : quadInner u z (fun x ↦ (ψ j).eval x) (fun x ↦ (ψ i).eval x) = 0 := by
        rw [quadInner_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by simp [hj, hroot l]
      rw [hqj]
      by_cases hij : i = j
      · subst hij; exact False.elim (hi hj)
      · simp [hij]
    · have hi_lt : (i : ℕ) < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
      have hj_lt : (j : ℕ) < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hj
      have hmul_deg := mul_mem_degreeLE_two_mul_sub_one hk hdeg hi_lt hj_lt
      have hex := hexact (ψ j * ψ i) hmul_deg
      simp only [Polynomial.eval_mul] at hex
      have hquad_eq : quadInner u z (fun x ↦ (ψ j).eval x) (fun x ↦ (ψ i).eval x) =
          ∫ x, (ψ j).eval x * (ψ i).eval x ∂μ := by
        rw [quadInner_apply, hex]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hquad_eq, hΦ.integral_mul_eq_ite j i]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hij, Ne.symm hij]

private lemma hasWeakMZBounds_gauss_zero_one {μ : Measure ℝ} {k : ℕ} (hk : 1 ≤ k)
    {u z : Fin k → ℝ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal μ (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x))
    (hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂μ = ∑ l : Fin k, u l * q.eval (z l)) :
    HasWeakMZBounds u z μ
      (Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x)) 0 1 := by
  intro p hp
  rw [Submodule.mem_span_range_iff_exists_fun] at hp
  obtain ⟨c, rfl⟩ := hp
  have hfun : (∑ j : Fin (k + 1), c j • fun x ↦ (ψ j).eval x) =
      fun x ↦ ∑ j : Fin (k + 1), c j * (ψ j).eval x := by
    ext x; simp [Finset.sum_apply, smul_eq_mul]
  rw [hfun]
  refine ⟨integrable_sq_sum_smul hΦ c, ?_, ?_⟩
  · have hdiff := integral_sq_sub_quadInner_gauss_eq hk hdeg hΦ hroot hexact c
    have hint := integral_sq_sum_smul hΦ c
    have hck_le : c ⟨k, Nat.lt_succ_self k⟩ ^ 2 ≤ c ⬝ᵥ c := by
      rw [dotProduct, sq]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (c j)) (Finset.mem_univ _)
    rw [zero_mul]
    linarith
  · have hdiff := integral_sq_sub_quadInner_gauss_eq hk hdeg hΦ hroot hexact c
    have hck_nn : 0 ≤ c ⟨k, Nat.lt_succ_self k⟩ ^ 2 := sq_nonneg _
    rw [one_mul]
    linarith

/-- Optimal lower weak MZ constant `mzLowerConst u z Φ_k = 0` for a `k`-point Gaussian rule
at degree `k` (`1 ≤ k`). -/
theorem mzLowerConst_gauss_eq_zero {μ : Measure ℝ} {k : ℕ} (hk : 1 ≤ k)
    {u z : Fin k → ℝ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal μ (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x))
    (hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂μ = ∑ l : Fin k, u l * q.eval (z l)) :
    mzLowerConst u z (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x) = 0 := by
  let Φ : Fin (k + 1) → ℝ → ℝ := fun j x ↦ (ψ j).eval x
  have hge0 : 0 ≤ mzLowerConst u z Φ :=
    ((hasWeakMZBounds_span_iff hΦ).mp
      (hasWeakMZBounds_gauss_zero_one hk hdeg hΦ hroot hexact)).1
  have hMZ := (hasWeakMZBounds_span_iff hΦ).mpr (⟨le_rfl, le_rfl⟩ :
    mzLowerConst u z Φ ≤ mzLowerConst u z Φ ∧ mzUpperConst u z Φ ≤ mzUpperConst u z Φ)
  have hmem : Φ ⟨k, Nat.lt_succ_self k⟩ ∈ Submodule.span ℝ (Set.range Φ) :=
    Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
  have hlo := hMZ.lower_le hmem
  have hint : ∫ x, Φ ⟨k, Nat.lt_succ_self k⟩ x ^ 2 ∂μ = 1 := hΦ.integral_sq_self _
  have hquad : quadInner u z (Φ ⟨k, Nat.lt_succ_self k⟩) (Φ ⟨k, Nat.lt_succ_self k⟩) = 0 := by
    rw [quadInner_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by simp [Φ, hroot l]
  rw [hint, hquad, mul_one] at hlo
  exact le_antisymm hlo hge0

/-- Optimal upper weak MZ constant `mzUpperConst u z Φ_k = 1` for a `k`-point Gaussian rule
at degree `k` (`1 ≤ k`). -/
theorem mzUpperConst_gauss_eq_one {μ : Measure ℝ} {k : ℕ} (hk : 1 ≤ k)
    {u z : Fin k → ℝ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal μ (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x))
    (hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂μ = ∑ l : Fin k, u l * q.eval (z l)) :
    mzUpperConst u z (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x) = 1 := by
  let Φ : Fin (k + 1) → ℝ → ℝ := fun j x ↦ (ψ j).eval x
  have hle1 : mzUpperConst u z Φ ≤ 1 :=
    ((hasWeakMZBounds_span_iff hΦ).mp
      (hasWeakMZBounds_gauss_zero_one hk hdeg hΦ hroot hexact)).2
  have hMZ := (hasWeakMZBounds_span_iff hΦ).mpr (⟨le_rfl, le_rfl⟩ :
    mzLowerConst u z Φ ≤ mzLowerConst u z Φ ∧ mzUpperConst u z Φ ≤ mzUpperConst u z Φ)
  let j0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  have hmem : Φ j0 ∈ Submodule.span ℝ (Set.range Φ) := Submodule.subset_span ⟨j0, rfl⟩
  have hup := hMZ.le_upper hmem
  have hint : ∫ x, Φ j0 x ^ 2 ∂μ = 1 := hΦ.integral_sq_self j0
  have hG := massMatrix_gauss_eq_diagonal hk hdeg hΦ hroot hexact
  have hquad : quadInner u z (Φ j0) (Φ j0) = 1 := by
    have hM := congrArg (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ ↦ M j0 j0) hG
    rw [massMatrix_apply, Matrix.diagonal_apply_eq] at hM
    have hk0 : (0 : ℕ) ≠ k := by omega
    simpa [Φ, j0, hk0] using hM
  rw [hint, hquad, mul_one] at hup
  exact le_antisymm hle1 hup

/-- Exact optimal weak MZ relative error constant `mzRelConst u z Φ_k = 1` for a `k`-point
Gaussian rule at degree `k` (`1 ≤ k`). -/
theorem mzRelConst_gauss_eq_one {μ : Measure ℝ} {k : ℕ} (hk : 1 ≤ k)
    {u z : Fin k → ℝ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal μ (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x))
    (hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂μ = ∑ l : Fin k, u l * q.eval (z l)) :
    mzRelConst u z (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x) = 1 := by
  rw [mzRelConst_def, mzLowerConst_gauss_eq_zero hk hdeg hΦ hroot hexact,
    mzUpperConst_gauss_eq_one hk hdeg hΦ hroot hexact]
  norm_num

/-- **Worst-case polynomial characterization at `n = k`**: among unit-$L^2(\mu)$ polynomials
`p = ∑ j, c_j ψ_j` (`∑ j, c_j^2 = 1`), the relative quadrature error equals `1` if and only if
`c_j = 0` for all `j < k` and `c_k = ±1`, i.e., `p = ± ψ_k`. -/
theorem abs_integral_sq_sub_quadInner_gauss_eq_one_iff {μ : Measure ℝ} {k : ℕ} (hk : 1 ≤ k)
    {u z : Fin k → ℝ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal μ (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x))
    (hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂μ = ∑ l : Fin k, u l * q.eval (z l))
    {c : Fin (k + 1) → ℝ} (hc : ∑ j : Fin (k + 1), c j ^ 2 = 1) :
    |∫ x, (∑ j : Fin (k + 1), c j * (ψ j).eval x) ^ 2 ∂μ -
        quadInner u z (fun x ↦ ∑ j : Fin (k + 1), c j * (ψ j).eval x)
          (fun x ↦ ∑ j : Fin (k + 1), c j * (ψ j).eval x)| = 1 ↔
      (∀ j : Fin (k + 1), (j : ℕ) < k → c j = 0) ∧
        (c ⟨k, Nat.lt_succ_self k⟩ = 1 ∨ c ⟨k, Nat.lt_succ_self k⟩ = -1) := by
  rw [integral_sq_sub_quadInner_gauss_eq hk hdeg hΦ hroot hexact c, abs_of_nonneg (sq_nonneg _),
    sq_eq_one_iff]
  constructor
  · intro hck
    refine ⟨fun j hj ↦ ?_, hck⟩
    have hsplit : (∑ i : Fin k, c i.castSucc ^ 2) + c ⟨k, Nat.lt_succ_self k⟩ ^ 2 = 1 := by
      simpa [Fin.sum_univ_castSucc, Fin.last] using hc
    have hck_sq : c ⟨k, Nat.lt_succ_self k⟩ ^ 2 = 1 := by
      rcases hck with h1 | h1 <;> simp [h1]
    have hsum0 : ∑ i : Fin k, c i.castSucc ^ 2 = 0 := by linarith
    have hterm0 : c (Fin.castSucc ⟨j, hj⟩) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum0 ⟨j, hj⟩ (Finset.mem_univ _)
    have hj_eq : Fin.castSucc ⟨j, hj⟩ = j := Fin.ext rfl
    rw [hj_eq] at hterm0
    exact sq_eq_zero_iff.mp hterm0
  · exact fun ⟨_, hck⟩ ↦ hck

/-- Monotonicity lower bound `1 ≤ mzRelConst u z Φ_n` for any family `Φ_n` extending the degree-`k`
Gaussian orthonormal basis (`k ≤ n`). -/
theorem one_le_mzRelConst_gauss_of_extends {μ : Measure ℝ} {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {u z : Fin k → ℝ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ_k : IsL2Orthonormal μ (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x))
    (hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂μ = ∑ l : Fin k, u l * q.eval (z l))
    {Φ_n : Fin (n + 1) → ℝ → ℝ}
    (hext : ∀ j : Fin (k + 1), Φ_n (Fin.castLE (Nat.succ_le_succ hkn) j) = fun x ↦ (ψ j).eval x) :
    1 ≤ mzRelConst u z Φ_n := by
  let σ : Fin (k + 1) ↪ Fin (n + 1) :=
    ⟨Fin.castLE (Nat.succ_le_succ hkn), Fin.castLE_injective (Nat.succ_le_succ hkn)⟩
  have hcomp : Φ_n ∘ σ = fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x := funext hext
  have h1 := mzRelConst_gauss_eq_one hk hdeg hΦ_k hroot hexact
  have hmono := mzRelConst_comp_embedding_le u z Φ_n σ
  rw [hcomp, h1] at hmono
  exact hmono

/-- Monotonicity zero lower constant `mzLowerConst u z Φ_n = 0` for any nonnegative-weight
extension `Φ_n` of the degree-`k` Gaussian orthonormal basis (`k ≤ n`). -/
theorem mzLowerConst_gauss_eq_zero_of_extends {μ : Measure ℝ} {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {u : Fin k → ℝ} (hu : ∀ l, 0 ≤ u l) (z : Fin k → ℝ) {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ_k : IsL2Orthonormal μ (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x))
    (hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂μ = ∑ l : Fin k, u l * q.eval (z l))
    {Φ_n : Fin (n + 1) → ℝ → ℝ}
    (hext : ∀ j : Fin (k + 1), Φ_n (Fin.castLE (Nat.succ_le_succ hkn) j) = fun x ↦ (ψ j).eval x) :
    mzLowerConst u z Φ_n = 0 := by
  let σ : Fin (k + 1) ↪ Fin (n + 1) :=
    ⟨Fin.castLE (Nat.succ_le_succ hkn), Fin.castLE_injective (Nat.succ_le_succ hkn)⟩
  have hcomp : Φ_n ∘ σ = fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x := funext hext
  have h0 := mzLowerConst_gauss_eq_zero hk hdeg hΦ_k hroot hexact
  have hmono := mzLowerConst_le_comp_embedding u z Φ_n σ
  rw [hcomp, h0] at hmono
  exact le_antisymm hmono (mzLowerConst_nonneg hu z Φ_n)

/-- Monotonicity `1 ≤ mzRelConst u z Φ_n` for a `k`-point Gaussian rule at any polynomial degree
`n ≥ k`. -/
theorem one_le_mzRelConst_gauss_of_le {μ : Measure ℝ} {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {u z : Fin k → ℝ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ_n : IsL2Orthonormal μ (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x))
    (hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂μ = ∑ l : Fin k, u l * q.eval (z l)) :
    1 ≤ mzRelConst u z (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x) :=
  one_le_mzRelConst_gauss_of_extends hk hkn hdeg
    (hΦ_n.comp_injective (Fin.castLE_injective (Nat.succ_le_succ hkn))) hroot hexact
    fun _ ↦ rfl

/-- Monotonicity `mzLowerConst u z Φ_n = 0` for a nonnegative-weight `k`-point Gaussian rule at
any polynomial degree `n ≥ k`. -/
theorem mzLowerConst_gauss_eq_zero_of_le {μ : Measure ℝ} {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {u : Fin k → ℝ} (hu : ∀ l, 0 ≤ u l) (z : Fin k → ℝ) {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ_n : IsL2Orthonormal μ (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x))
    (hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂μ = ∑ l : Fin k, u l * q.eval (z l)) :
    mzLowerConst u z (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x) = 0 :=
  mzLowerConst_gauss_eq_zero_of_extends hk hkn hu z hdeg
    (hΦ_n.comp_injective (Fin.castLE_injective (Nat.succ_le_succ hkn))) hroot hexact
    fun _ ↦ rfl

end ExactGaussianSpectrum

/-! ### 3. Three-Term Orthonormal Systems and Positive-Weight Interval Specializations
(`thm:approx-gaussian-mz-barrier`(iii)) -/

section ThreeTermAndPositiveWeight

section ThreeTerm

variable {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℕ → ℝ[X]} {α β : ℕ → ℝ}

/-- Every finite prefix `(p_0, ..., p_n)` of a three-term orthonormal polynomial system on `[a, b]`
for a finite measure `μ` satisfies `Quadrature.IsL2Orthonormal μ`. -/
theorem isL2Orthonormal_threeTerm (hs : Polynomial.IsThreeTermOrthonormalSystem a b μ p α β)
    (n : ℕ) :
    IsL2Orthonormal μ (fun j : Fin (n + 1) ↦ fun x ↦ (p j).eval x) := by
  refine IsL2Orthonormal.of_ite (fun i j ↦ hs.integrable_of_continuous (by fun_prop)) ?_
  intro i j
  rw [hs.integral_eval_mul i j]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp [hij, hval]

/-- Below the Gaussian exactness threshold (`n < k`), `mzRelConst` vanishes identically. -/
theorem mzRelConst_threeTerm_gauss_lt (hs : Polynomial.IsThreeTermOrthonormalSystem a b μ p α β)
    {k n : ℕ} (hk : 1 ≤ k) (hnk : n < k) :
    mzRelConst (Polynomial.gaussWeight hs hk) (Polynomial.gaussNode hs hk)
      (fun j : Fin (n + 1) ↦ fun x ↦ (p j).eval x) = 0 := by
  refine mzRelConst_eq_zero_of_isQuadOrthonormal (isQuadOrthonormal_iff_ite.mpr fun i j ↦ ?_)
  have hmul_deg : p i * p j ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ) := by
    rw [Polynomial.mem_degreeLE]
    have hdi : (p i).degree ≤ (n : WithBot ℕ) :=
      Polynomial.degree_le_natDegree.trans
        (Nat.cast_le.mpr ((hs.natDegree_eq i).le.trans (Nat.lt_succ_iff.mp i.isLt)))
    have hdj : (p j).degree ≤ (n : WithBot ℕ) :=
      Polynomial.degree_le_natDegree.trans
        (Nat.cast_le.mpr ((hs.natDegree_eq j).le.trans (Nat.lt_succ_iff.mp j.isLt)))
    calc (p i * p j).degree
        ≤ (p i).degree + (p j).degree := Polynomial.degree_mul_le _ _
      _ ≤ (n : WithBot ℕ) + (n : WithBot ℕ) := add_le_add hdi hdj
      _ = ((n + n : ℕ) : WithBot ℕ) := by norm_cast
      _ ≤ ((2 * k - 1 : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : n + n ≤ 2 * k - 1)
  have hex := Polynomial.integral_eval_eq_sum_gaussWeight_mul hs hk hmul_deg
  simp only [Polynomial.eval_mul] at hex
  have hquad :
      quadInner (Polynomial.gaussWeight hs hk) (Polynomial.gaussNode hs hk)
          (fun x ↦ (p i).eval x) (fun x ↦ (p j).eval x) =
        ∫ x, (p i).eval x * (p j).eval x ∂μ := by
    rw [quadInner_apply, hex]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hquad, hs.integral_eval_mul i j]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp [hij, hval]

/-- Exact Gram matrix `massMatrix = diag(1, ..., 1, 0)` for `k`-point Gaussian quadrature of a
three-term orthonormal system at `n = k` (`1 ≤ k`). -/
theorem massMatrix_threeTerm_gauss_eq_diagonal
    (hs : Polynomial.IsThreeTermOrthonormalSystem a b μ p α β) {k : ℕ} (hk : 1 ≤ k) :
    massMatrix (Polynomial.gaussWeight hs hk) (Polynomial.gaussNode hs hk)
        (fun j : Fin (k + 1) ↦ fun x ↦ (p j).eval x) =
      Matrix.diagonal (fun j : Fin (k + 1) ↦ if (j : ℕ) = k then 0 else 1) :=
  massMatrix_gauss_eq_diagonal hk (fun j _ ↦ hs.natDegree_eq j) (isL2Orthonormal_threeTerm hs k)
    (Polynomial.eval_gaussNode hs hk)
    (fun _ hq ↦ Polynomial.integral_eval_eq_sum_gaussWeight_mul hs hk hq)

/-- At `n = k` (`1 ≤ k`), a `k`-point Gaussian rule for a three-term orthonormal system has
`mzLowerConst = 0`. -/
theorem mzLowerConst_threeTerm_gauss_eq_zero
    (hs : Polynomial.IsThreeTermOrthonormalSystem a b μ p α β) {k : ℕ} (hk : 1 ≤ k) :
    mzLowerConst (Polynomial.gaussWeight hs hk) (Polynomial.gaussNode hs hk)
      (fun j : Fin (k + 1) ↦ fun x ↦ (p j).eval x) = 0 :=
  mzLowerConst_gauss_eq_zero hk (fun j _ ↦ hs.natDegree_eq j) (isL2Orthonormal_threeTerm hs k)
    (Polynomial.eval_gaussNode hs hk)
    (fun _ hq ↦ Polynomial.integral_eval_eq_sum_gaussWeight_mul hs hk hq)

/-- At `n = k` (`1 ≤ k`), a `k`-point Gaussian rule for a three-term orthonormal system has
`mzUpperConst = 1`. -/
theorem mzUpperConst_threeTerm_gauss_eq_one
    (hs : Polynomial.IsThreeTermOrthonormalSystem a b μ p α β) {k : ℕ} (hk : 1 ≤ k) :
    mzUpperConst (Polynomial.gaussWeight hs hk) (Polynomial.gaussNode hs hk)
      (fun j : Fin (k + 1) ↦ fun x ↦ (p j).eval x) = 1 :=
  mzUpperConst_gauss_eq_one hk (fun j _ ↦ hs.natDegree_eq j) (isL2Orthonormal_threeTerm hs k)
    (Polynomial.eval_gaussNode hs hk)
    (fun _ hq ↦ Polynomial.integral_eval_eq_sum_gaussWeight_mul hs hk hq)

/-- At `n = k` (`1 ≤ k`), a `k`-point Gaussian rule for a three-term orthonormal system satisfies
`mzRelConst = 1`. -/
theorem mzRelConst_threeTerm_gauss_eq
    (hs : Polynomial.IsThreeTermOrthonormalSystem a b μ p α β) {k : ℕ} (hk : 1 ≤ k) :
    mzRelConst (Polynomial.gaussWeight hs hk) (Polynomial.gaussNode hs hk)
      (fun j : Fin (k + 1) ↦ fun x ↦ (p j).eval x) = 1 :=
  mzRelConst_gauss_eq_one hk (fun j _ ↦ hs.natDegree_eq j) (isL2Orthonormal_threeTerm hs k)
    (Polynomial.eval_gaussNode hs hk)
    (fun _ hq ↦ Polynomial.integral_eval_eq_sum_gaussWeight_mul hs hk hq)

/-- For `1 ≤ k` and `k ≤ n`, a `k`-point Gaussian rule for a three-term orthonormal system has
`mzLowerConst = 0`. -/
theorem mzLowerConst_threeTerm_gauss_eq_zero_of_le
    (hs : Polynomial.IsThreeTermOrthonormalSystem a b μ p α β) {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    mzLowerConst (Polynomial.gaussWeight hs hk) (Polynomial.gaussNode hs hk)
      (fun j : Fin (n + 1) ↦ fun x ↦ (p j).eval x) = 0 :=
  mzLowerConst_gauss_eq_zero_of_le hk hkn (fun l ↦ (Polynomial.gaussWeight_pos hs hk l).le)
    (Polynomial.gaussNode hs hk) (fun j _ ↦ hs.natDegree_eq j) (isL2Orthonormal_threeTerm hs n)
    (Polynomial.eval_gaussNode hs hk)
    (fun _ hq ↦ Polynomial.integral_eval_eq_sum_gaussWeight_mul hs hk hq)

/-- For `1 ≤ k` and `k ≤ n`, a `k`-point Gaussian rule for a three-term orthonormal system satisfies
`1 ≤ mzRelConst`. -/
theorem one_le_mzRelConst_threeTerm_gauss_of_le
    (hs : Polynomial.IsThreeTermOrthonormalSystem a b μ p α β) {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    1 ≤ mzRelConst (Polynomial.gaussWeight hs hk) (Polynomial.gaussNode hs hk)
      (fun j : Fin (n + 1) ↦ fun x ↦ (p j).eval x) :=
  one_le_mzRelConst_gauss_of_le hk hkn (fun j _ ↦ hs.natDegree_eq j)
    (isL2Orthonormal_threeTerm hs n) (Polynomial.eval_gaussNode hs hk)
    (fun _ hq ↦ Polynomial.integral_eval_eq_sum_gaussWeight_mul hs hk hq)

/-- For `1 ≤ k` and `k ≤ n`, a `k`-point Gaussian rule for a three-term orthonormal system fails
`HasWeakMZRelError` on the degree-`n` polynomial span for every `η < 1`. -/
theorem not_hasWeakMZRelError_threeTerm_gauss_of_le
    (hs : Polynomial.IsThreeTermOrthonormalSystem a b μ p α β) {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {η : ℝ} (hη : η < 1) :
    ¬ HasWeakMZRelError (Polynomial.gaussWeight hs hk) (Polynomial.gaussNode hs hk) μ
      (Submodule.span ℝ (Set.range fun j : Fin (n + 1) ↦ fun x ↦ (p j).eval x)) η := by
  rw [hasWeakMZRelError_span_iff (isL2Orthonormal_threeTerm hs n)]
  exact not_le_of_gt (hη.trans_le (one_le_mzRelConst_threeTerm_gauss_of_le hs hk hkn))

/-- Worst-case characterization for `k`-point Gaussian quadrature of a three-term orthonormal
system at degree `n = k`: among unit-$L^2(\mu)$ combinations `∑ j, c_j p_j`, error `1` is
attained precisely by `± p_k`. -/
theorem abs_integral_sq_sub_quadInner_threeTerm_gauss_eq_one_iff
    (hs : Polynomial.IsThreeTermOrthonormalSystem a b μ p α β) {k : ℕ} (hk : 1 ≤ k)
    {c : Fin (k + 1) → ℝ} (hc : ∑ j : Fin (k + 1), c j ^ 2 = 1) :
    |∫ x, (∑ j : Fin (k + 1), c j * (p j).eval x) ^ 2 ∂μ -
        quadInner (Polynomial.gaussWeight hs hk) (Polynomial.gaussNode hs hk)
          (fun x ↦ ∑ j : Fin (k + 1), c j * (p j).eval x)
          (fun x ↦ ∑ j : Fin (k + 1), c j * (p j).eval x)| = 1 ↔
      (∀ j : Fin (k + 1), (j : ℕ) < k → c j = 0) ∧
        (c ⟨k, Nat.lt_succ_self k⟩ = 1 ∨ c ⟨k, Nat.lt_succ_self k⟩ = -1) :=
  abs_integral_sq_sub_quadInner_gauss_eq_one_iff hk (fun j _ ↦ hs.natDegree_eq j)
    (isL2Orthonormal_threeTerm hs k) (Polynomial.eval_gaussNode hs hk)
    (fun _ hq ↦ Polynomial.integral_eval_eq_sum_gaussWeight_mul hs hk hq) hc

end ThreeTerm

section PositiveWeight

/-- Finite polynomial moments up to degree `d` ensure `μ`-integrability of every polynomial of
degree at most `d`. -/
theorem integrable_eval_of_forall_le_integrable_pow {μ : Measure ℝ} {d : ℕ}
    (hmom : ∀ m ≤ d, Integrable (fun x : ℝ ↦ x ^ m) μ) {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    Integrable (fun x : ℝ ↦ q.eval x) μ := by
  have heq : (fun x : ℝ ↦ q.eval x) =
      ∑ m ∈ Finset.range (q.natDegree + 1), fun x : ℝ ↦ q.coeff m * x ^ m := by
    ext x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_apply]
  rw [heq]
  refine integrable_finsetSum' (Finset.range (q.natDegree + 1)) fun m hm ↦ ?_
  have hm_le : m ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hq
  exact (hmom m hm_le).const_mul (q.coeff m)

/-- Finite polynomial moments up to degree `2 * n` upgrade Kronecker-delta integrals of a degree-
graded polynomial family `ψ_0, ..., ψ_n` to `Quadrature.IsL2Orthonormal`. -/
theorem isL2Orthonormal_of_integrable_pow {μ : Measure ℝ} {n : ℕ} {ψ : ℕ → ℝ[X]}
    (hmom : ∀ m ≤ 2 * n, Integrable (fun x : ℝ ↦ x ^ m) μ)
    (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (horth : ∀ i j : Fin (n + 1),
      ∫ x, (ψ i).eval x * (ψ j).eval x ∂μ = if i = j then 1 else 0) :
    IsL2Orthonormal μ (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x) := by
  refine IsL2Orthonormal.of_ite (fun i j ↦ ?_) horth
  have hmul_deg : (ψ i * ψ j).natDegree ≤ 2 * n := by
    have hi : (ψ i).natDegree ≤ n := (hdeg i (Nat.lt_succ_iff.mp i.isLt)).le.trans
      (Nat.lt_succ_iff.mp i.isLt)
    have hj : (ψ j).natDegree ≤ n := (hdeg j (Nat.lt_succ_iff.mp j.isLt)).le.trans
      (Nat.lt_succ_iff.mp j.isLt)
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  simpa [Polynomial.eval_mul] using integrable_eval_of_forall_le_integrable_pow hmom hmul_deg

/-- **Automatic positive definiteness on nonempty open subsets**: for any nonempty open `s : Set ℝ`
(including bounded intervals `Set.Ioo a b`, half-lines `Set.Ioi a`, `Set.Iio b`, or `Set.univ`)
and any `AEMeasurable` positive weight `w` on `s` (`∀ x ∈ s, 0 < w x`), every nonzero integrable
squared polynomial has strictly positive `L^2(μ)` integral with respect to
`μ = (volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))`. -/
theorem integral_eval_sq_pos_withDensity_of_isOpen {s : Set ℝ} (hs_open : IsOpen s)
    (hs_ne : s.Nonempty) {w : ℝ → ℝ} (hw_meas : AEMeasurable w (volume.restrict s))
    (hw_pos : ∀ x ∈ s, 0 < w x) {q : ℝ[X]} (hq : q ≠ 0)
    (hint : Integrable (fun x ↦ q.eval x ^ 2)
      ((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x)))) :
    0 < ∫ x, q.eval x ^ 2 ∂((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))) := by
  classical
  let μ : Measure ℝ := (volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint]
  by_contra h0
  push Not at h0
  have hmu0 : μ (Function.support fun x ↦ q.eval x ^ 2) = 0 := nonpos_iff_eq_zero.mp h0
  rw [withDensity_apply_eq_zero' hw_meas.ennreal_ofReal] at hmu0
  let U : Set ℝ := s \ (q.roots.toFinset : Set ℝ)
  have hU_sub : U ⊆ {x | ENNReal.ofReal (w x) ≠ 0} ∩ Function.support (fun x ↦ q.eval x ^ 2) := by
    intro x ⟨hxs, hxr⟩
    refine ⟨(ENNReal.ofReal_pos.mpr (hw_pos x hxs)).ne', ?_⟩
    rw [Function.mem_support]
    intro hsq
    have hev : q.eval x = 0 := by nlinarith
    exact hxr (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hev)))
  have hU_meas : MeasurableSet U :=
    (hs_open.sdiff (Finset.finite_toSet _).isClosed).measurableSet
  have hres0 : (volume.restrict s) U = 0 := measure_mono_null hU_sub hmu0
  rw [Measure.restrict_apply hU_meas, Set.inter_eq_left.mpr Set.sdiff_subset] at hres0
  have hvol_pos : 0 < (volume : Measure ℝ) s := hs_open.measure_pos volume hs_ne
  have hroots0 : (volume : Measure ℝ) (q.roots.toFinset : Set ℝ) = 0 :=
    (Finset.finite_toSet _).measure_zero volume
  have hdiff : (volume : Measure ℝ) U = (volume : Measure ℝ) s := measure_sdiff_null hroots0
  rw [hres0] at hdiff
  exact hvol_pos.ne hdiff

/-- Positive definiteness `0 < ∫ q^2 dμ` derived automatically from `IsL2Orthonormal` on
`(volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))` over any nonempty open `s`. -/
theorem integral_eval_sq_pos_withDensity_of_isL2Orthonormal {s : Set ℝ} (hs_open : IsOpen s)
    (hs_ne : s.Nonempty) {w : ℝ → ℝ} (hw_meas : AEMeasurable w (volume.restrict s))
    (hw_pos : ∀ x ∈ s, 0 < w x) {n : ℕ} {ψ : ℕ → ℝ[X]} (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal ((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x)))
      (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x))
    {q : ℝ[X]} (hq : q ≠ 0) (hq_deg : q.natDegree ≤ n) :
    0 < ∫ x, q.eval x ^ 2 ∂((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))) :=
  integral_eval_sq_pos_withDensity_of_isOpen hs_open hs_ne hw_meas hw_pos hq
    (integrable_eval_sq_of_natDegree_le hdeg hΦ hq_deg)

/-- **Positive-weight open-set barrier (`k ≤ n`)**: for any nonempty open `s : Set ℝ` (bounded or
unbounded) and positive `AEMeasurable` weight `w` on `s`, any nonnegative `k`-point rule `(u, z)`
satisfies `mzLowerConst = 0`, `1 ≤ mzRelConst`, and failure of `HasWeakMZRelError` for `η < 1`
without assuming `0 < ∫ q^2 dμ` separately. -/
theorem poly_mz_barrier_withDensity_of_isOpen {s : Set ℝ} (hs_open : IsOpen s)
    (hs_ne : s.Nonempty) {w : ℝ → ℝ} (hw_meas : AEMeasurable w (volume.restrict s))
    (hw_pos : ∀ x ∈ s, 0 < w x) {k n : ℕ} (hkn : k ≤ n)
    {u : Fin k → ℝ} (hu : ∀ l, 0 ≤ u l) (z : Fin k → ℝ) {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal ((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x)))
      (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x)) :
    let μ := (volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))
    let Φ : Fin (n + 1) → ℝ → ℝ := fun j x ↦ (ψ j).eval x
    mzLowerConst u z Φ = 0 ∧
      1 ≤ mzRelConst u z Φ ∧
      ∀ η < 1, ¬ HasWeakMZRelError u z μ (Submodule.span ℝ (Set.range Φ)) η :=
  poly_mz_barrier hkn hu z hdeg hΦ fun _ hq hq_deg ↦
    integral_eval_sq_pos_withDensity_of_isL2Orthonormal hs_open hs_ne hw_meas hw_pos hdeg hΦ hq
      (hq_deg.trans hkn)

/-- Positive-weight barrier specialization on a bounded open interval `Set.Ioo a b` (`a < b`). -/
theorem poly_mz_barrier_Ioo {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_meas : AEMeasurable w (volume.restrict (Set.Ioo a b)))
    (hw_pos : ∀ x ∈ Set.Ioo a b, 0 < w x) {k n : ℕ} (hkn : k ≤ n)
    {u : Fin k → ℝ} (hu : ∀ l, 0 ≤ u l) (z : Fin k → ℝ) {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal
      ((volume.restrict (Set.Ioo a b)).withDensity (fun x ↦ ENNReal.ofReal (w x)))
      (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x)) :
    let μ := (volume.restrict (Set.Ioo a b)).withDensity (fun x ↦ ENNReal.ofReal (w x))
    let Φ : Fin (n + 1) → ℝ → ℝ := fun j x ↦ (ψ j).eval x
    mzLowerConst u z Φ = 0 ∧
      1 ≤ mzRelConst u z Φ ∧
      ∀ η < 1, ¬ HasWeakMZRelError u z μ (Submodule.span ℝ (Set.range Φ)) η :=
  poly_mz_barrier_withDensity_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr hab) hw_meas hw_pos
    hkn hu z hdeg hΦ

/-- Positive-weight barrier specialization on an unbounded half-line `Set.Ioi a`. -/
theorem poly_mz_barrier_Ioi (a : ℝ) {w : ℝ → ℝ}
    (hw_meas : AEMeasurable w (volume.restrict (Set.Ioi a)))
    (hw_pos : ∀ x ∈ Set.Ioi a, 0 < w x) {k n : ℕ} (hkn : k ≤ n)
    {u : Fin k → ℝ} (hu : ∀ l, 0 ≤ u l) (z : Fin k → ℝ) {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal
      ((volume.restrict (Set.Ioi a)).withDensity (fun x ↦ ENNReal.ofReal (w x)))
      (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x)) :
    let μ := (volume.restrict (Set.Ioi a)).withDensity (fun x ↦ ENNReal.ofReal (w x))
    let Φ : Fin (n + 1) → ℝ → ℝ := fun j x ↦ (ψ j).eval x
    mzLowerConst u z Φ = 0 ∧
      1 ≤ mzRelConst u z Φ ∧
      ∀ η < 1, ¬ HasWeakMZRelError u z μ (Submodule.span ℝ (Set.range Φ)) η :=
  poly_mz_barrier_withDensity_of_isOpen isOpen_Ioi Set.nonempty_Ioi hw_meas hw_pos
    hkn hu z hdeg hΦ

/-- Positive-weight barrier specialization on the whole real line `Set.univ`. -/
theorem poly_mz_barrier_univ {w : ℝ → ℝ}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ x : ℝ, 0 < w x) {k n : ℕ} (hkn : k ≤ n)
    {u : Fin k → ℝ} (hu : ∀ l, 0 ≤ u l) (z : Fin k → ℝ) {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal (volume.withDensity (fun x ↦ ENNReal.ofReal (w x)))
      (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x)) :
    let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (w x))
    let Φ : Fin (n + 1) → ℝ → ℝ := fun j x ↦ (ψ j).eval x
    mzLowerConst u z Φ = 0 ∧
      1 ≤ mzRelConst u z Φ ∧
      ∀ η < 1, ¬ HasWeakMZRelError u z μ (Submodule.span ℝ (Set.range Φ)) η := by
  have hres : (volume.restrict Set.univ).withDensity (fun x ↦ ENNReal.ofReal (w x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by rw [Measure.restrict_univ]
  have hw' : AEMeasurable w (volume.restrict Set.univ) := by
    simpa [Measure.restrict_univ] using hw_meas
  have hΦ' : IsL2Orthonormal
      ((volume.restrict Set.univ).withDensity (fun x ↦ ENNReal.ofReal (w x)))
      (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x) := by
    simpa [hres] using hΦ
  simpa [hres] using poly_mz_barrier_withDensity_of_isOpen isOpen_univ Set.univ_nonempty hw'
    (fun x _ ↦ hw_pos x) hkn hu z hdeg hΦ'

/-- Below the Gaussian exactness threshold (`n < k`), a `k`-point Gaussian rule for a
positive-weight measure on `(s, w)` satisfies `mzRelConst = 0`. -/
theorem mzRelConst_gauss_withDensity_lt {s : Set ℝ} {w : ℝ → ℝ} {k n : ℕ}
    (hk : 1 ≤ k) (hnk : n < k) {u z : Fin k → ℝ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal ((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x)))
      (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x))
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))) =
        ∑ l : Fin k, u l * q.eval (z l)) :
    mzRelConst u z (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x) = 0 := by
  refine mzRelConst_eq_zero_of_isQuadOrthonormal (isQuadOrthonormal_iff_ite.mpr fun i j ↦ ?_)
  have hmul_deg : ψ i * ψ j ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ) := by
    rw [Polynomial.mem_degreeLE]
    have hdi : (ψ i).degree ≤ (n : WithBot ℕ) :=
      Polynomial.degree_le_natDegree.trans
        (Nat.cast_le.mpr ((hdeg i (Nat.lt_succ_iff.mp i.isLt)).le.trans
          (Nat.lt_succ_iff.mp i.isLt)))
    have hdj : (ψ j).degree ≤ (n : WithBot ℕ) :=
      Polynomial.degree_le_natDegree.trans
        (Nat.cast_le.mpr ((hdeg j (Nat.lt_succ_iff.mp j.isLt)).le.trans
          (Nat.lt_succ_iff.mp j.isLt)))
    calc (ψ i * ψ j).degree
        ≤ (ψ i).degree + (ψ j).degree := Polynomial.degree_mul_le _ _
      _ ≤ (n : WithBot ℕ) + (n : WithBot ℕ) := add_le_add hdi hdj
      _ = ((n + n : ℕ) : WithBot ℕ) := by norm_cast
      _ ≤ ((2 * k - 1 : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : n + n ≤ 2 * k - 1)
  have hex := hexact (ψ i * ψ j) hmul_deg
  simp only [Polynomial.eval_mul] at hex
  have hquad :
      quadInner u z (fun x ↦ (ψ i).eval x) (fun x ↦ (ψ j).eval x) =
        ∫ x, (ψ i).eval x * (ψ j).eval x
          ∂((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))) := by
    rw [quadInner_apply, hex]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hquad, hΦ.integral_mul_eq_ite i j]

/-- At `n = k` (`1 ≤ k`), a `k`-point Gaussian rule for a positive-weight measure on `(s, w)`
satisfies `mzRelConst = 1`. -/
theorem mzRelConst_gauss_withDensity_eq {s : Set ℝ} {w : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {u z : Fin k → ℝ} {ψ : ℕ → ℝ[X]}
    (hdeg : ∀ j ≤ k, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal ((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x)))
      (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x))
    (hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))) =
        ∑ l : Fin k, u l * q.eval (z l)) :
    mzRelConst u z (fun j : Fin (k + 1) ↦ fun x ↦ (ψ j).eval x) = 1 :=
  mzRelConst_gauss_eq_one hk hdeg hΦ hroot hexact

/-- For `1 ≤ k` and `k ≤ n`, a `k`-point Gaussian rule for a positive-weight measure on `(s, w)`
satisfies `1 ≤ mzRelConst` and `mzLowerConst = 0`. -/
theorem one_le_mzRelConst_gauss_withDensity_of_le {s : Set ℝ} {w : ℝ → ℝ} {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {u : Fin k → ℝ} (hu : ∀ l, 0 ≤ u l) (z : Fin k → ℝ)
    {ψ : ℕ → ℝ[X]} (hdeg : ∀ j ≤ n, (ψ j).natDegree = j)
    (hΦ : IsL2Orthonormal ((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x)))
      (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x))
    (hroot : ∀ l : Fin k, (ψ k).eval (z l) = 0)
    (hexact : ∀ q ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ),
      ∫ x, q.eval x ∂((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))) =
        ∑ l : Fin k, u l * q.eval (z l)) :
    mzLowerConst u z (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x) = 0 ∧
      1 ≤ mzRelConst u z (fun j : Fin (n + 1) ↦ fun x ↦ (ψ j).eval x) :=
  ⟨mzLowerConst_gauss_eq_zero_of_le hk hkn hu z (fun j hj ↦ hdeg j (hj.trans hkn)) hΦ hroot hexact,
    one_le_mzRelConst_gauss_of_le hk hkn (fun j hj ↦ hdeg j (hj.trans hkn)) hΦ hroot hexact⟩

end PositiveWeight

end ThreeTermAndPositiveWeight

/-! ### 4. Multivariate Tensor-Product Gaussian Barrier
(`thm:approx-tensor-gaussian-mz-barrier`) -/

section TensorBarrier

/-- Product weights `u⊗ l = ∏ r, u r (l r)` for a tensor-product cubature rule on
`Fin d → ℝ`. -/
def tensorWeights {d : ℕ} {k : Fin d → ℕ} (u : (r : Fin d) → Fin (k r) → ℝ)
    (l : (r : Fin d) → Fin (k r)) : ℝ :=
  ∏ r : Fin d, u r (l r)

theorem tensorWeights_def {d : ℕ} {k : Fin d → ℕ} (u : (r : Fin d) → Fin (k r) → ℝ)
    (l : (r : Fin d) → Fin (k r)) :
    tensorWeights u l = ∏ r : Fin d, u r (l r) := rfl

@[simp, grind =]
theorem tensorWeights_apply {d : ℕ} {k : Fin d → ℕ} (u : (r : Fin d) → Fin (k r) → ℝ)
    (l : (r : Fin d) → Fin (k r)) :
    tensorWeights u l = ∏ r : Fin d, u r (l r) := rfl

/-- Product nodes `z⊗ l r = z r (l r)` for a tensor-product cubature rule on `Fin d → ℝ`. -/
def tensorNodes {d : ℕ} {k : Fin d → ℕ} (z : (r : Fin d) → Fin (k r) → ℝ)
    (l : (r : Fin d) → Fin (k r)) (r : Fin d) : ℝ :=
  z r (l r)

theorem tensorNodes_def {d : ℕ} {k : Fin d → ℕ} (z : (r : Fin d) → Fin (k r) → ℝ)
    (l : (r : Fin d) → Fin (k r)) :
    tensorNodes z l = fun r ↦ z r (l r) := rfl

@[simp, grind =]
theorem tensorNodes_apply {d : ℕ} {k : Fin d → ℕ} (z : (r : Fin d) → Fin (k r) → ℝ)
    (l : (r : Fin d) → Fin (k r)) (r : Fin d) :
    tensorNodes z l r = z r (l r) := rfl

/-- Tensor-product polynomial basis `Ψ α y = ∏ r, (ψ r (α.1 r)).eval (y r)` indexed by
`MvPolynomial.PrincipalLattice d n`. -/
def tensorPolyFamily {d : ℕ} (ψ : Fin d → ℕ → ℝ[X]) (n : ℕ)
    (α : MvPolynomial.PrincipalLattice d n) (y : Fin d → ℝ) : ℝ :=
  ∏ r : Fin d, (ψ r (α.val r)).eval (y r)

theorem tensorPolyFamily_def {d : ℕ} (ψ : Fin d → ℕ → ℝ[X]) (n : ℕ)
    (α : MvPolynomial.PrincipalLattice d n) (y : Fin d → ℝ) :
    tensorPolyFamily ψ n α y = ∏ r : Fin d, (ψ r (α.val r)).eval (y r) := rfl

@[simp, grind =]
theorem tensorPolyFamily_apply {d : ℕ} (ψ : Fin d → ℕ → ℝ[X]) (n : ℕ)
    (α : MvPolynomial.PrincipalLattice d n) (y : Fin d → ℝ) :
    tensorPolyFamily ψ n α y = ∏ r : Fin d, (ψ r (α.val r)).eval (y r) := rfl

/-- Tensor-product $L^2(\mu)$-orthonormality: if each coordinate family `ψ r` is
$L^2(\mu_r)$-orthonormal up to degree `n`, then `tensorPolyFamily ψ n` is
$L^2(\bigotimes_r \mu_r)$-orthonormal. -/
theorem tensorPolyFamily_isL2Orthonormal {d n : ℕ} {μ : Fin d → Measure ℝ}
    [∀ r, IsFiniteMeasure (μ r)] {ψ : Fin d → ℕ → ℝ[X]}
    (hψ : ∀ r : Fin d, IsL2Orthonormal (μ r) (fun j : Fin (n + 1) ↦ fun x ↦ (ψ r j).eval x)) :
    IsL2Orthonormal (Measure.pi μ) (tensorPolyFamily ψ n) := by
  classical
  refine IsL2Orthonormal.of_ite (fun α β ↦ ?_) (fun α β ↦ ?_)
  · have hprod : (fun y : Fin d → ℝ ↦ tensorPolyFamily ψ n α y * tensorPolyFamily ψ n β y) =
        fun y ↦ ∏ r : Fin d, ((ψ r (α.val r)).eval (y r) * (ψ r (β.val r)).eval (y r)) := by
      ext y
      simp only [tensorPolyFamily_apply, Finset.prod_mul_distrib]
    rw [hprod]
    exact MeasureTheory.Integrable.fin_nat_prod fun r ↦
      (hψ r).integrable_mul ⟨α.val r, Nat.lt_succ_of_le (α.apply_le r)⟩
        ⟨β.val r, Nat.lt_succ_of_le (β.apply_le r)⟩
  · have hprod : (fun y : Fin d → ℝ ↦ tensorPolyFamily ψ n α y * tensorPolyFamily ψ n β y) =
        fun y ↦ ∏ r : Fin d, ((ψ r (α.val r)).eval (y r) * (ψ r (β.val r)).eval (y r)) := by
      ext y
      simp only [tensorPolyFamily_apply, Finset.prod_mul_distrib]
    let f (r : Fin d) (x : ℝ) : ℝ := (ψ r (α.val r)).eval x * (ψ r (β.val r)).eval x
    have hint_prod :
        ∫ y : Fin d → ℝ, ∏ r : Fin d, f r (y r) ∂Measure.pi μ =
          ∏ r : Fin d, ∫ x, f r x ∂(μ r) :=
      MeasureTheory.integral_fin_nat_prod_eq_prod f (μ := μ)
    rw [hprod]
    change ∫ y : Fin d → ℝ, ∏ r : Fin d, f r (y r) ∂Measure.pi μ = if α = β then 1 else 0
    rw [hint_prod]
    have hfactor (r : Fin d) :
        ∫ x, f r x ∂(μ r) = if α.val r = β.val r then 1 else 0 := by
      have hite := (hψ r).integral_mul_eq_ite ⟨α.val r, Nat.lt_succ_of_le (α.apply_le r)⟩
        ⟨β.val r, Nat.lt_succ_of_le (β.apply_le r)⟩
      simpa [f, Fin.ext_iff] using hite
    simp_rw [hfactor]
    split_ifs with hαβ
    · simp [hαβ]
    · have hex : ∃ r : Fin d, α.val r ≠ β.val r := by
        by_contra hall
        push Not at hall
        exact hαβ (Subtype.ext (funext hall))
      obtain ⟨r, hr⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (p : ℝ) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Under factor constant-mode normalization `ψ r 0 = C ((μ r).real Set.univ ^ (-(1/2)))`, the
zero-index tensor polynomial equals the normalized constant mode of `Measure.pi μ`. -/
theorem tensorPolyFamily_zero_eq {d n : ℕ} {μ : Fin d → Measure ℝ}
    [∀ r, IsFiniteMeasure (μ r)] {ψ : Fin d → ℕ → ℝ[X]}
    (hψ0 : ∀ r : Fin d, ψ r 0 = Polynomial.C (((μ r).real Set.univ) ^ (-(1 / 2 : ℝ))))
    (y : Fin d → ℝ) :
    tensorPolyFamily ψ n default y = ((Measure.pi μ).real Set.univ) ^ (-(1 / 2 : ℝ)) := by
  have hpi : (Measure.pi μ).real Set.univ = ∏ r : Fin d, (μ r).real Set.univ := by
    rw [Measure.real, Measure.pi_univ, ENNReal.toReal_prod]
    rfl
  rw [tensorPolyFamily_apply, hpi, finset_prod_rpow _ _ (fun _ _ ↦ measureReal_nonneg)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  change (ψ r 0).eval (y r) = _
  rw [hψ0 r, Polynomial.eval_C]

/-- Constant functions lie in the span of `tensorPolyFamily ψ n` whenever every factor has
positive finite mass and normalized degree-zero mode. -/
theorem const_mem_span_tensorPolyFamily {d n : ℕ} {μ : Fin d → Measure ℝ}
    [∀ r, IsFiniteMeasure (μ r)] (hmass : ∀ r : Fin d, 0 < (μ r).real Set.univ)
    {ψ : Fin d → ℕ → ℝ[X]}
    (hψ0 : ∀ r : Fin d, ψ r 0 = Polynomial.C (((μ r).real Set.univ) ^ (-(1 / 2 : ℝ))))
    (c : ℝ) :
    (fun _ : Fin d → ℝ ↦ c) ∈ Submodule.span ℝ (Set.range (tensorPolyFamily ψ n)) := by
  have hpi_pos : 0 < (Measure.pi μ).real Set.univ := by
    rw [Measure.real, Measure.pi_univ, ENNReal.toReal_prod]
    exact Finset.prod_pos fun r _ ↦ hmass r
  let m : ℝ := (Measure.pi μ).real Set.univ
  have hfun :
      (fun _ : Fin d → ℝ ↦ c) = (c * m ^ (1 / 2 : ℝ)) • tensorPolyFamily ψ n default := by
    ext y
    simp only [Pi.smul_apply, smul_eq_mul, tensorPolyFamily_zero_eq hψ0 y]
    calc c = c * 1 := (mul_one c).symm
      _ = c * (m ^ (1 / 2 : ℝ) * m ^ (-(1 / 2 : ℝ))) := by
            rw [← Real.rpow_add hpi_pos]; norm_num
      _ = (c * m ^ (1 / 2 : ℝ)) * m ^ (-(1 / 2 : ℝ)) := by ring
  rw [hfun]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨default, rfl⟩)

/-- **Multivariate tensor-product Gaussian barrier** (`mzLowerConst = 0`, `1 ≤ mzRelConst`, and
failure of `HasWeakMZRelError` for `η < 1`): whenever some coordinate `r₀ : Fin d` satisfies
`k r₀ ≤ n`, the product rule `(tensorWeights u, tensorNodes z)` hits the MZ barrier on
`tensorPolyFamily ψ n`. -/
theorem tensor_gaussian_mz_barrier {d n : ℕ} {μ : Fin d → Measure ℝ}
    [∀ r, IsFiniteMeasure (μ r)] {k : Fin d → ℕ}
    {u : (r : Fin d) → Fin (k r) → ℝ} (hu : ∀ (r : Fin d) (l : Fin (k r)), 0 ≤ u r l)
    (z : (r : Fin d) → Fin (k r) → ℝ) {ψ : Fin d → ℕ → ℝ[X]}
    (hψ : ∀ r : Fin d, IsL2Orthonormal (μ r) (fun j : Fin (n + 1) ↦ fun x ↦ (ψ r j).eval x))
    (hroot : ∀ (r : Fin d) (l : Fin (k r)), (ψ r (k r)).eval (z r l) = 0)
    (hr₀ : ∃ r₀ : Fin d, k r₀ ≤ n) :
    let uProd := tensorWeights u
    let zProd := tensorNodes z
    let Ψ := tensorPolyFamily ψ n
    IsL2Orthonormal (Measure.pi μ) Ψ ∧
      mzLowerConst uProd zProd Ψ = 0 ∧
      1 ≤ mzRelConst uProd zProd Ψ ∧
      ∀ η < 1, ¬ HasWeakMZRelError uProd zProd (Measure.pi μ)
        (Submodule.span ℝ (Set.range Ψ)) η := by
  classical
  dsimp only
  obtain ⟨r₀, hr₀_le⟩ := hr₀
  have hΨ : IsL2Orthonormal (Measure.pi μ) (tensorPolyFamily ψ n) :=
    tensorPolyFamily_isL2Orthonormal hψ
  let αStar : MvPolynomial.PrincipalLattice d n :=
    ⟨fun r ↦ if r = r₀ then k r₀ else 0, by
      rw [Finset.sum_ite_eq' Finset.univ r₀ (fun _ ↦ k r₀)]
      simpa using hr₀_le⟩
  have hmem : tensorPolyFamily ψ n αStar ∈ Submodule.span ℝ (Set.range (tensorPolyFamily ψ n)) :=
    Submodule.subset_span ⟨αStar, rfl⟩
  have hint : ∫ y, tensorPolyFamily ψ n αStar y ^ 2 ∂(Measure.pi μ) = 1 :=
    hΨ.integral_sq_self αStar
  have hquad0 :
      quadInner (tensorWeights u) (tensorNodes z)
          (tensorPolyFamily ψ n αStar) (tensorPolyFamily ψ n αStar) = 0 := by
    rw [quadInner_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hval0 : ∏ r : Fin d, (ψ r (αStar.val r)).eval (z r (l r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [αStar, hroot r₀ (l r₀)])
    simp [tensorWeights_apply, tensorNodes_apply, tensorPolyFamily_apply, hval0]
  have hu_nn : ∀ l : (r : Fin d) → Fin (k r), 0 ≤ tensorWeights u l := fun l ↦
    Finset.prod_nonneg fun r _ ↦ hu r (l r)
  have hMZ := (hasWeakMZBounds_span_iff hΨ).mpr (⟨le_rfl, le_rfl⟩ :
    mzLowerConst (tensorWeights u) (tensorNodes z) (tensorPolyFamily ψ n) ≤
      mzLowerConst (tensorWeights u) (tensorNodes z) (tensorPolyFamily ψ n) ∧
    mzUpperConst (tensorWeights u) (tensorNodes z) (tensorPolyFamily ψ n) ≤
      mzUpperConst (tensorWeights u) (tensorNodes z) (tensorPolyFamily ψ n))
  have hlow0 : mzLowerConst (tensorWeights u) (tensorNodes z) (tensorPolyFamily ψ n) = 0 := by
    have hlo := hMZ.lower_le hmem
    rw [hint, hquad0, mul_one] at hlo
    exact le_antisymm hlo (mzLowerConst_nonneg hu_nn _ _)
  have hrel1 : 1 ≤ mzRelConst (tensorWeights u) (tensorNodes z) (tensorPolyFamily ψ n) := by
    rw [mzRelConst_def, hlow0]
    exact le_max_of_le_left (by norm_num)
  have hnot : ∀ η < 1, ¬ HasWeakMZRelError (tensorWeights u) (tensorNodes z) (Measure.pi μ)
      (Submodule.span ℝ (Set.range (tensorPolyFamily ψ n))) η := fun η hη ↦ by
    rw [hasWeakMZRelError_span_iff hΨ]
    exact not_le_of_gt (hη.trans_le hrel1)
  exact ⟨hΨ, hlow0, hrel1, hnot⟩

/-- Coordinatewise specialization of `tensor_gaussian_mz_barrier` to products of three-term
orthonormal polynomial systems and their Gaussian quadrature rules. -/
theorem tensor_threeTerm_gaussian_mz_barrier {d n : ℕ} {a b : Fin d → ℝ} {μ : Fin d → Measure ℝ}
    [∀ r, IsFiniteMeasure (μ r)] {p : Fin d → ℕ → ℝ[X]} {α β : Fin d → ℕ → ℝ}
    (hs : ∀ r : Fin d, Polynomial.IsThreeTermOrthonormalSystem (a r) (b r) (μ r) (p r) (α r) (β r))
    {k : Fin d → ℕ} (hk : ∀ r : Fin d, 1 ≤ k r) (hr₀ : ∃ r₀ : Fin d, k r₀ ≤ n) :
    let uProd := tensorWeights (fun r ↦ Polynomial.gaussWeight (hs r) (hk r))
    let zProd := tensorNodes (fun r ↦ Polynomial.gaussNode (hs r) (hk r))
    let Ψ := tensorPolyFamily p n
    IsL2Orthonormal (Measure.pi μ) Ψ ∧
      mzLowerConst uProd zProd Ψ = 0 ∧
      1 ≤ mzRelConst uProd zProd Ψ ∧
      ∀ η < 1, ¬ HasWeakMZRelError uProd zProd (Measure.pi μ) (Submodule.span ℝ (Set.range Ψ)) η ∧
      (∀ c : ℝ, (fun _ : Fin d → ℝ ↦ c) ∈ Submodule.span ℝ (Set.range Ψ)) := by
  dsimp only
  have hbar := tensor_gaussian_mz_barrier (μ := μ)
    (u := fun r ↦ Polynomial.gaussWeight (hs r) (hk r))
    (fun r l ↦ (Polynomial.gaussWeight_pos (hs r) (hk r) l).le)
    (fun r ↦ Polynomial.gaussNode (hs r) (hk r))
    (fun r ↦ isL2Orthonormal_threeTerm (hs r) n)
    (fun r l ↦ Polynomial.eval_gaussNode (hs r) (hk r) l) hr₀
  have hmass : ∀ r : Fin d, 0 < (μ r).real Set.univ := fun r ↦ by
    rw [← (hs r).measureReal_Icc_eq_univ]
    exact (hs r).measureReal_Icc_pos
  have hp0 : ∀ r : Fin d, p r 0 = Polynomial.C (((μ r).real Set.univ) ^ (-(1 / 2 : ℝ))) :=
    fun r ↦ by rw [(hs r).zero_eq, (hs r).measureReal_Icc_eq_univ]
  exact ⟨hbar.1, hbar.2.1, hbar.2.2.1,
    fun η hη ↦ ⟨hbar.2.2.2 η hη, const_mem_span_tensorPolyFamily hmass hp0⟩⟩

end TensorBarrier

/-! ### 5. Concrete `[Nontrivial]` Non-Vacuity Witnesses -/

section Witnesses

/-- **Concrete `[Nontrivial]` univariate 1-point Gauss–Chebyshev witness** (`k = 1`): using
`Polynomial.exists_isThreeTermOrthonormalSystem_measureT`, verifies exactness `mzRelConst = 0` at
`n = 0`, exact spectrum `(mzLowerConst = 0, mzUpperConst = 1, mzRelConst = 1)` at `n = 1` with
worst-case polynomials `± p 1`, and persistence `mzLowerConst = 0`, `1 ≤ mzRelConst`, and failure
of `HasWeakMZRelError` for `η < 1` at `n = 2`. -/
theorem chebyshev_onePoint_gauss_barrier_witness :
    ∃ (p : ℕ → ℝ[X]) (α β : ℕ → ℝ)
      (hs : Polynomial.IsThreeTermOrthonormalSystem (-1) 1 Polynomial.Chebyshev.measureT p α β),
      let u := Polynomial.gaussWeight hs (le_rfl : 1 ≤ 1)
      let z := Polynomial.gaussNode hs (le_rfl : 1 ≤ 1)
      mzRelConst u z (fun j : Fin 1 ↦ fun x ↦ (p j).eval x) = 0 ∧
        mzLowerConst u z (fun j : Fin 2 ↦ fun x ↦ (p j).eval x) = 0 ∧
        mzUpperConst u z (fun j : Fin 2 ↦ fun x ↦ (p j).eval x) = 1 ∧
        mzRelConst u z (fun j : Fin 2 ↦ fun x ↦ (p j).eval x) = 1 ∧
        (∀ c : Fin 2 → ℝ, ∑ j, c j ^ 2 = 1 →
          (|∫ x, (∑ j, c j * (p j).eval x) ^ 2 ∂Polynomial.Chebyshev.measureT -
              quadInner u z (fun x ↦ ∑ j, c j * (p j).eval x)
                (fun x ↦ ∑ j, c j * (p j).eval x)| = 1 ↔
            (∀ j : Fin 2, (j : ℕ) < 1 → c j = 0) ∧
              (c ⟨1, by decide⟩ = 1 ∨ c ⟨1, by decide⟩ = -1))) ∧
        (∫ x, (p 1).eval x ^ 2 ∂Polynomial.Chebyshev.measureT = 1 ∧
          quadInner u z (fun x ↦ (p 1).eval x) (fun x ↦ (p 1).eval x) = 0 ∧
          quadInner u z (fun x ↦ -(p 1).eval x) (fun x ↦ -(p 1).eval x) = 0) ∧
        mzLowerConst u z (fun j : Fin 3 ↦ fun x ↦ (p j).eval x) = 0 ∧
        1 ≤ mzRelConst u z (fun j : Fin 3 ↦ fun x ↦ (p j).eval x) ∧
        (∀ η < 1, ¬ HasWeakMZRelError u z Polynomial.Chebyshev.measureT
          (Submodule.span ℝ (Set.range (fun j : Fin 3 ↦ fun x ↦ (p j).eval x))) η) := by
  obtain ⟨p, α, β, hs⟩ := Polynomial.exists_isThreeTermOrthonormalSystem_measureT
  let u := Polynomial.gaussWeight hs (le_rfl : 1 ≤ 1)
  let z := Polynomial.gaussNode hs (le_rfl : 1 ≤ 1)
  have h1_int : ∫ x, (p 1).eval x ^ 2 ∂Polynomial.Chebyshev.measureT = 1 := by
    simpa [sq] using hs.integral_eval_mul 1 1
  have h1_quad : quadInner u z (fun x ↦ (p 1).eval x) (fun x ↦ (p 1).eval x) = 0 := by
    rw [quadInner_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by
      have hz := Polynomial.eval_gaussNode hs (le_rfl : 1 ≤ 1) l
      simp [z, hz]
  have h1_neg_quad : quadInner u z (fun x ↦ -(p 1).eval x) (fun x ↦ -(p 1).eval x) = 0 := by
    rw [quadInner_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by
      have hz := Polynomial.eval_gaussNode hs (le_rfl : 1 ≤ 1) l
      simp [z, hz]
  refine ⟨p, α, β, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mzRelConst_threeTerm_gauss_lt hs (n := 0) (le_rfl : 1 ≤ 1) Nat.zero_lt_one
  · exact mzLowerConst_threeTerm_gauss_eq_zero hs (le_rfl : 1 ≤ 1)
  · exact mzUpperConst_threeTerm_gauss_eq_one hs (le_rfl : 1 ≤ 1)
  · exact mzRelConst_threeTerm_gauss_eq hs (le_rfl : 1 ≤ 1)
  · exact fun c hc ↦ abs_integral_sq_sub_quadInner_threeTerm_gauss_eq_one_iff hs (le_rfl : 1 ≤ 1) hc
  · exact ⟨h1_int, h1_quad, h1_neg_quad⟩
  · exact mzLowerConst_threeTerm_gauss_eq_zero_of_le hs (le_rfl : 1 ≤ 1) (by omega : 1 ≤ 2)
  · exact one_le_mzRelConst_threeTerm_gauss_of_le hs (le_rfl : 1 ≤ 1) (by omega : 1 ≤ 2)
  · exact fun _ hη ↦ not_hasWeakMZRelError_threeTerm_gauss_of_le hs (le_rfl : 1 ≤ 1)
      (by omega : 1 ≤ 2) hη

/-- **Concrete `[Nontrivial]` 2D tensor-product Gauss–Chebyshev witness** (`d = 2, k = (1, 1),
n = 1`): on `Fin 2 → ℝ` with product measure `Measure.pi (fun _ ↦ Polynomial.Chebyshev.measureT)`,
the product 1-point Gauss–Chebyshev rule hits `mzLowerConst = 0` and `1 ≤ mzRelConst` on
`MvPolynomial.PrincipalLattice 2 1`. -/
theorem tensor_chebyshev_onePoint_gauss_barrier_witness :
    ∃ (p : ℕ → ℝ[X]) (α β : ℕ → ℝ)
      (hs : Polynomial.IsThreeTermOrthonormalSystem (-1) 1 Polynomial.Chebyshev.measureT p α β),
      let uProd := tensorWeights (fun _ : Fin 2 ↦ Polynomial.gaussWeight hs (le_rfl : 1 ≤ 1))
      let zProd := tensorNodes (fun _ : Fin 2 ↦ Polynomial.gaussNode hs (le_rfl : 1 ≤ 1))
      let Ψ := tensorPolyFamily (fun _ : Fin 2 ↦ p) 1
      let μ2 := Measure.pi (fun _ : Fin 2 ↦ Polynomial.Chebyshev.measureT)
      IsL2Orthonormal μ2 Ψ ∧
        mzLowerConst uProd zProd Ψ = 0 ∧
        1 ≤ mzRelConst uProd zProd Ψ ∧
        ∀ η < 1, ¬ HasWeakMZRelError uProd zProd μ2 (Submodule.span ℝ (Set.range Ψ)) η := by
  obtain ⟨p, α, β, hs⟩ := Polynomial.exists_isThreeTermOrthonormalSystem_measureT
  have h := tensor_threeTerm_gaussian_mz_barrier (d := 2) (n := 1)
    (fun _ : Fin 2 ↦ hs) (fun _ ↦ le_rfl) ⟨0, le_rfl⟩
  exact ⟨p, α, β, hs, h.1, h.2.1, h.2.2.1, fun η hη ↦ (h.2.2.2 η hη).1⟩

/-- **Concrete unbounded-interval witness (`Set.univ`, Gaussian weight `exp(-x^2)`)**: verifies
automatic positive definiteness `0 < ∫ x^2 exp(-x^2) dx` from `0 < exp(-x^2)` on `Set.univ`
and the degree-0 barrier (`k = 0, n = 0`) for normalized constant mode `π^(-1/4)`. -/
theorem gaussian_univ_mz_barrier_witness :
    let μ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-x ^ 2)))
    let ψ : ℕ → ℝ[X] := fun _ ↦ Polynomial.C (Real.pi ^ (-(1 / 4 : ℝ)))
    let Φ : Fin 1 → ℝ → ℝ := fun j x ↦ (ψ j).eval x
    0 < ∫ x, Polynomial.X.eval x ^ 2 ∂μ ∧
      mzLowerConst (fun _ : Fin 0 ↦ 0) (fun _ : Fin 0 ↦ 0) Φ = 0 ∧
      1 ≤ mzRelConst (fun _ : Fin 0 ↦ 0) (fun _ : Fin 0 ↦ 0) Φ := by
  dsimp only
  let μ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-x ^ 2)))
  let ψ : ℕ → ℝ[X] := fun _ ↦ Polynomial.C (Real.pi ^ (-(1 / 4 : ℝ)))
  have hw_meas : Measurable (fun x : ℝ ↦ Real.exp (-x ^ 2)) := by fun_prop
  have hw_nn : ∀ x : ℝ, 0 ≤ Real.exp (-x ^ 2) := fun x ↦ (Real.exp_pos _).le
  have hres : (volume.restrict Set.univ).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-x ^ 2))) =
      μ := by rw [Measure.restrict_univ]
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have hint_x2 : Integrable (fun x : ℝ ↦ Polynomial.X.eval x ^ 2) μ := by
    rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hdom : Integrable (fun x : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
    have haesm : AEStronglyMeasurable
        (fun x : ℝ ↦ (ENNReal.ofReal (Real.exp (-x ^ 2))).toReal • Polynomial.X.eval x ^ 2)
        volume :=
      ((ENNReal.measurable_toReal.comp hw_meas.ennreal_ofReal).smul
        (by fun_prop)).aestronglyMeasurable
    refine hdom.mono' haesm (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [ENNReal.toReal_ofReal (hw_nn x), smul_eq_mul, Polynomial.eval_X, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hw_nn x) (sq_nonneg x))]
    have hexp_le : x ^ 2 ≤ 2 * Real.exp (x ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (x ^ 2 / 2)]
    calc Real.exp (-x ^ 2) * x ^ 2
        ≤ Real.exp (-x ^ 2) * (2 * Real.exp (x ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (hw_nn x)
      _ = 2 * (Real.exp (-x ^ 2) * Real.exp (x ^ 2 / 2)) := by ring
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
            rw [← Real.exp_add]; congr 2; ring
  have hpos_x2 : 0 < ∫ x, Polynomial.X.eval x ^ 2 ∂μ := by
    rw [← hres]
    exact integral_eval_sq_pos_withDensity_of_isOpen isOpen_univ Set.univ_nonempty
      (by simpa [Measure.restrict_univ] using hw_meas.aemeasurable)
      (fun x _ ↦ Real.exp_pos _) Polynomial.X_ne_zero (by simpa [hres] using hint_x2)
  have hΦ : IsL2Orthonormal μ (fun j : Fin 1 ↦ fun x ↦ (ψ j).eval x) := by
    refine IsL2Orthonormal.of_ite (fun _ _ ↦ ?_) (fun i j ↦ ?_)
    · rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.aemeasurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      simpa [ψ, ENNReal.toReal_ofReal (hw_nn _), smul_eq_mul, mul_comm] using
        hint_exp.const_mul (Real.pi ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ)))
    · fin_cases i; fin_cases j
      simp only [↓reduceIte, ψ, Polynomial.eval_C]
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have hconst :
          (fun x : ℝ ↦ (ENNReal.ofReal (Real.exp (-x ^ 2))).toReal •
              (Real.pi ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ)))) =
            fun x : ℝ ↦ (Real.pi ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ))) *
              Real.exp (-x ^ 2) := by
        ext x
        rw [ENNReal.toReal_ofReal (hw_nn x), smul_eq_mul, mul_comm]
      rw [hconst, integral_const_mul, show (fun x : ℝ ↦ Real.exp (-x ^ 2)) =
          fun x : ℝ ↦ Real.exp (-1 * x ^ 2) from by ext x; ring_nf,
        integral_gaussian, div_one, Real.sqrt_eq_rpow]
      rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
      norm_num
  have hbar := poly_mz_barrier_univ hw_meas.aemeasurable (fun x ↦ Real.exp_pos _)
    (le_rfl : 0 ≤ 0) (u := fun _ : Fin 0 ↦ (0 : ℝ)) (fun _ ↦ le_rfl) (fun _ : Fin 0 ↦ (0 : ℝ))
    (fun j hj ↦ by obtain rfl : j = 0 := Nat.le_zero.mp hj; simp [ψ]) hΦ
  exact ⟨hpos_x2, hbar.1, hbar.2.1⟩

end Witnesses

end Quadrature

end
