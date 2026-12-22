/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.Analysis.ODE.HurwitzISS
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.Analysis.ODE.PlanarStability
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Charpoly.RealFactorization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Higher-Order Companion Polynomials, Kronecker Products, and Companion ISS

This module develops the polynomial, Kronecker-matrix, and higher-order companion ODE machinery
for differential filters and tracking-error chains
`y(t) = e_d(t) + ∑ j : Fin d, lam j • e_j(t)` with `e_k'(t) = e_{k+1}(t)` (`0 ≤ k < d`):

1. **Monic parameterized polynomials and Hurwitz coefficient positivity**
   (`Polynomial.monicFromCoeffs`): every monic real polynomial whose complex roots all lie in the
   open left half-plane has strictly positive coefficients up to its degree
   (`Polynomial.coeff_pos_of_forall_re_neg`), yielding positivity of `lam` whenever
   `monicFromCoeffs lam` is Hurwitz stable (`Polynomial.pos_of_hurwitz_monicFromCoeffs`).
2. **Kronecker characteristic polynomials and companion Hurwitz stability**: using the Kronecker
   characteristic polynomial identity `(A ⊗ₖ 1).charpoly = A.charpoly ^ Fintype.card ι`,
   Hurwitz stability transfers to `A ⊗ₖ 1` (`Matrix.isHurwitzStable_kronecker_one`,
   `Matrix.isHurwitzStable_kronecker_one_iff`); and `(companion d (monicFromCoeffs lam))ᵀ ⊗ₖ 1`
   is Hurwitz stable whenever all complex roots of `monicFromCoeffs lam` satisfy `z.re < 0`.
3. **Companion error ODE, explicit 1D FTC filter, ISS, and CICS**: `ODE.companionOutput`,
   `ODE.companionErrorVec`, `ODE.companionInputMap`, and `ODE.companionISSFilter` yield a
   first-order Carathéodory linear system on `[t₀, ∞)`, explicit two-sided differentiation and
   bounds for `companionISSFilter`, uniform filter-ISS and sup-norm ISS estimates covering both
   `d = 0` and `d ≥ 1`, global boundedness, and Converging-Input Converging-State (CICS).
4. **`[Nontrivial]` positive and sharpness witnesses**: concrete `d = 2, ι = Fin 2` Hurwitz
   active CICS witness (`lam = ![2, 3]`) and non-Hurwitz oscillatory counterexample
   (`lam = ![1, 0]`).

## Main declarations

* `Polynomial.monicFromCoeffs`, `Polynomial.monicFromCoeffs_def`,
  `Polynomial.coeff_monicFromCoeffs`, `Polynomial.monic_monicFromCoeffs`,
  `Polynomial.natDegree_monicFromCoeffs`, `Polynomial.coeff_pos_of_forall_re_neg`,
  `Polynomial.pos_of_hurwitz_monicFromCoeffs`.
* `Matrix.isHurwitzStable_kronecker_one`, `Matrix.isHurwitzStable_kronecker_one_iff`,
  `Matrix.charpoly_companion_monicFromCoeffs`,
  `Matrix.isHurwitzStable_transpose_companion_monicFromCoeffs_iff`,
  `Matrix.isHurwitzStable_transpose_companion_kronecker_one`.
* `ODE.companionOutput`, `ODE.companionOutput_def`, `ODE.companionErrorVec`,
  `ODE.companionErrorVec_def`, `ODE.companionErrorVec_apply`, `ODE.companionInputMap`,
  `ODE.companionInputMap_def`, `ODE.companionInputMap_apply`, `ODE.companionISSFilter`,
  `ODE.companionISSFilter_def`, `ODE.hasDerivAt_companionErrorVec`,
  `ODE.isLinearCaratheodorySolFrom_companionErrorVec`, `ODE.companionISSFilter_self`,
  `ODE.companionISSFilter_nonneg`, `ODE.hasDerivAt_companionISSFilter`,
  `ODE.companionISSFilter_le_div`, `ODE.exists_companionISS_filter_bound`,
  `ODE.exists_companionISS_uniform_bound`, `ODE.companion_bounded_of_y_bounded`,
  `ODE.tendsto_zero_of_companion_hurwitz_tendsto_zero`.
* `ODE.exists_companionISS_hurwitz_witness_and_counterexample`.

## References

* Hamed Rezaee, Ludovic Renson, *Noninvasive Adaptive Control of a Class of Nonlinear Systems
  With Unknown Parameters*, arXiv:2307.09806 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section


open PaperLib PaperLib.Matrix
open Filter MeasureTheory NormedSpace Polynomial Set Topology
open scoped Kronecker Matrix

/-! ### 1. Monic Parameterized Polynomials and Hurwitz Coefficient Positivity -/

namespace Polynomial

section MonicFromCoeffs

variable {R : Type*} [Semiring R]

/-- The monic polynomial `X ^ d + ∑ j : Fin d, C (lam j) * X ^ j.1` determined by its
lower-order coefficients `lam : Fin d → R`. -/
noncomputable def monicFromCoeffs {d : ℕ} (lam : Fin d → R) : R[X] :=
  X ^ d + ∑ j : Fin d, C (lam j) * X ^ (j : ℕ)

/-- Definitional unfolding of `Polynomial.monicFromCoeffs`. -/
theorem monicFromCoeffs_def {d : ℕ} (lam : Fin d → R) :
    monicFromCoeffs lam = X ^ d + ∑ j : Fin d, C (lam j) * X ^ (j : ℕ) := rfl

private lemma coeff_fin_sum_C_mul_X_pow {d : ℕ} (lam : Fin d → R) (k : ℕ) :
    (∑ j : Fin d, C (lam j) * X ^ (j : ℕ)).coeff k =
      if h : k < d then lam ⟨k, h⟩ else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin d)]
    · simp
    · intro j _ hj
      exact ite_eq_right fun h ↦ absurd (Fin.ext h.symm) hj
    · intro hmem
      exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin d)) hmem
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ absurd (h ▸ j.isLt) hk

/-- Coefficient formula for `Polynomial.monicFromCoeffs`. -/
@[simp, grind =]
theorem coeff_monicFromCoeffs {d : ℕ} (lam : Fin d → R) (k : ℕ) :
    (monicFromCoeffs lam).coeff k =
      if k = d then 1 else if h : k < d then lam ⟨k, h⟩ else 0 := by
  rw [monicFromCoeffs_def, coeff_add, coeff_X_pow, coeff_fin_sum_C_mul_X_pow]
  rcases lt_trichotomy k d with hk | rfl | hk
  · rw [ite_eq_right hk.ne, zero_add, ite_eq_right hk.ne, dite_eq_left hk]
  · rw [ite_eq_left rfl, dite_eq_right (Nat.lt_irrefl k), add_zero, ite_eq_left rfl]
  · rw [ite_eq_right hk.ne', zero_add, ite_eq_right hk.ne',
      dite_eq_right (Nat.not_lt.mpr hk.le)]

/-- Entrywise coefficient formula for `Polynomial.monicFromCoeffs` at `j : Fin d`. -/
theorem coeff_monicFromCoeffs_fin {d : ℕ} (lam : Fin d → R) (j : Fin d) :
    (monicFromCoeffs lam).coeff (j : ℕ) = lam j := by
  rw [coeff_monicFromCoeffs, ite_eq_right j.isLt.ne, dite_eq_left j.isLt]

/-- `Polynomial.monicFromCoeffs lam` is always monic over any semiring `R`. -/
theorem monic_monicFromCoeffs {d : ℕ} (lam : Fin d → R) : (monicFromCoeffs lam).Monic := by
  nontriviality R
  rw [monicFromCoeffs_def]
  exact (monic_X_pow d).add_of_left
    (by rw [degree_X_pow]; exact Polynomial.degree_sum_fin_lt lam)

/-- Over any nontrivial semiring `R`, the natural degree of `monicFromCoeffs lam` is `d`. -/
@[simp, grind =]
theorem natDegree_monicFromCoeffs [Nontrivial R] {d : ℕ} (lam : Fin d → R) :
    (monicFromCoeffs lam).natDegree = d := by
  rw [monicFromCoeffs_def, natDegree_add_eq_left_of_degree_lt
    (by rw [degree_X_pow]; exact Polynomial.degree_sum_fin_lt lam), natDegree_X_pow]

end MonicFromCoeffs

section HurwitzCoeffPos

private lemma aeval_complex_eq_zero_of_dvd {P Q F : ℝ[X]} (hP : P = F * Q) {z : ℂ}
    (hF : aeval z F = 0) : aeval z P = 0 := by
  rw [hP, map_mul, hF, zero_mul]

private lemma aeval_complex_of_mul {P F Q : ℝ[X]} (hP : P = F * Q) {z : ℂ}
    (hall : ∀ w : ℂ, aeval w P = 0 → w.re < 0) (hz : aeval z Q = 0) : z.re < 0 :=
  hall z (by rw [hP, map_mul, hz, mul_zero])

private lemma coeff_linear_mul_pos {c : ℝ} (hc : 0 < -c) {Q : ℝ[X]}
    (hQ : ∀ j ≤ Q.natDegree, 0 < Q.coeff j) (k : ℕ) (hk : k ≤ Q.natDegree + 1) :
    0 < ((X - C c) * Q).coeff k := by
  have heq : (X - C c) * Q = X * Q + C (-c) * Q := by
    rw [sub_eq_add_neg, ← C_neg, add_mul]
  rw [heq, coeff_add, coeff_C_mul]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, zero_add]
    exact mul_pos hc (hQ 0 (Nat.zero_le _))
  | succ k' =>
    rw [coeff_X_mul]
    have hq1 : 0 < Q.coeff k' := hQ k' (Nat.lt_succ_iff.mp hk)
    have hq2 : 0 ≤ (-c) * Q.coeff (k' + 1) := by
      rcases le_or_gt (k' + 1) Q.natDegree with hle | hgt
      · exact (mul_pos hc (hQ (k' + 1) hle)).le
      · rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    exact add_pos_of_pos_of_nonneg hq1 hq2

private lemma coeff_quadratic_mul_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {Q : ℝ[X]}
    (hQ : ∀ j ≤ Q.natDegree, 0 < Q.coeff j) (k : ℕ) (hk : k ≤ Q.natDegree + 2) :
    0 < ((X ^ 2 + C b * X + C c) * Q).coeff k := by
  have heq : (X ^ 2 + C b * X + C c) * Q = X ^ 2 * Q + C b * (X * Q) + C c * Q := by ring
  rw [heq, coeff_add, coeff_add, coeff_X_pow_mul', coeff_C_mul, coeff_C_mul]
  have hQnn : ∀ j, 0 ≤ Q.coeff j := fun j ↦ by
    rcases le_or_gt j Q.natDegree with hj | hj
    · exact (hQ j hj).le
    · rw [coeff_eq_zero_of_natDegree_lt hj]
  cases k with
  | zero =>
    rw [ite_eq_right (by omega), zero_add, coeff_X_mul_zero, mul_zero, zero_add]
    exact mul_pos hc (hQ 0 (Nat.zero_le _))
  | succ k' =>
    rw [coeff_X_mul]
    cases k' with
    | zero =>
      have h1 : (if 2 ≤ 1 then Q.coeff (1 - 2) else 0) = 0 := ite_eq_right (by omega)
      have h2 : 0 < b * Q.coeff 0 := mul_pos hb (hQ 0 (Nat.zero_le _))
      have h3 : 0 ≤ c * Q.coeff 1 := mul_nonneg hc.le (hQnn 1)
      linarith
    | succ k'' =>
      have hk2 : 2 ≤ k'' + 2 := by omega
      have h1 : 0 < (if 2 ≤ k'' + 2 then Q.coeff (k'' + 2 - 2) else 0) := by
        rw [ite_eq_left hk2]
        exact hQ k'' (by omega)
      have h2 : 0 ≤ b * Q.coeff (k'' + 1) := mul_nonneg hb.le (hQnn (k'' + 1))
      have h3 : 0 ≤ c * Q.coeff (k'' + 2) := mul_nonneg hc.le (hQnn (k'' + 2))
      linarith

private lemma coeff_pos_of_forall_re_neg_aux :
    ∀ n : ℕ, ∀ P : ℝ[X], P.natDegree = n → P.Monic →
      (∀ z : ℂ, aeval z P = 0 → z.re < 0) → ∀ k ≤ P.natDegree, 0 < P.coeff k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hdeg hmonic hall k hk
    by_cases hn0 : n = 0
    · subst hn0
      have hk0 : k = 0 := by omega
      subst hk0
      have hlc : P.coeff 0 = P.leadingCoeff := by rw [leadingCoeff, hdeg]
      rw [hlc, hmonic.leadingCoeff]
      exact one_pos
    · have hpos : 1 ≤ P.natDegree := by omega
      obtain ⟨b, c, Q, hQ0, hQdeg, hfac⟩ :=
        Polynomial.exists_eq_linear_or_quadratic_mul_of_natDegree_pos hpos
      rcases hfac with hlin | ⟨_, _, hquad⟩
      · have hQmonic : Q.Monic := (monic_X_sub_C c).of_mul_monic_left (hlin ▸ hmonic)
        have hQroots : ∀ w : ℂ, aeval w Q = 0 → w.re < 0 := fun w hw ↦
          aeval_complex_of_mul hlin hall hw
        have hQpos : ∀ j ≤ Q.natDegree, 0 < Q.coeff j :=
          ih Q.natDegree (hdeg ▸ hQdeg) Q rfl hQmonic hQroots
        have hc_neg : c < 0 := by
          have hc0 : aeval (c : ℂ) P = 0 :=
            aeval_complex_eq_zero_of_dvd hlin (by simp)
          simpa using hall (c : ℂ) hc0
        have hPdeg : P.natDegree = Q.natDegree + 1 := by
          have hmul := natDegree_mul (monic_X_sub_C c).ne_zero hQ0
          rw [← hlin, natDegree_X_sub_C, add_comm] at hmul
          exact hmul
        rw [hlin]
        exact coeff_linear_mul_pos (neg_pos.mpr hc_neg) hQpos k (hPdeg ▸ hk)
      · have hMmonic : (X ^ 2 + C b * X + C c).Monic := monic_quadratic_add b c
        have hQmonic : Q.Monic := hMmonic.of_mul_monic_left (hquad ▸ hmonic)
        have hQroots : ∀ w : ℂ, aeval w Q = 0 → w.re < 0 := fun w hw ↦
          aeval_complex_of_mul hquad hall hw
        have hQpos : ∀ j ≤ Q.natDegree, 0 < Q.coeff j :=
          ih Q.natDegree (hdeg ▸ hQdeg) Q rfl hQmonic hQroots
        have hq_roots : ∀ μ : ℂ, μ ^ 2 + (b : ℂ) * μ + (c : ℂ) = 0 → μ.re < 0 := by
          intro μ hμ
          have hF : aeval μ (X ^ 2 + C b * X + C c) = 0 := by
            simpa only [map_add, map_pow, map_mul, aeval_X, aeval_C,
              Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one] using hμ
          exact hall μ (aeval_complex_eq_zero_of_dvd hquad hF)
        obtain ⟨hb, hc⟩ := (ODE.forall_re_neg_of_quadratic_iff b c).mp hq_roots
        have hPdeg : P.natDegree = Q.natDegree + 2 := by
          have hmul := natDegree_mul hMmonic.ne_zero hQ0
          rw [← hquad, natDegree_quadratic_add, add_comm] at hmul
          exact hmul
        rw [hquad]
        exact coeff_quadratic_mul_pos hb hc hQpos k (hPdeg ▸ hk)

/-- **Hurwitz coefficient positivity**: every monic real polynomial `P : ℝ[X]` whose complex
roots all have strictly negative real part has strictly positive coefficients `0 < P.coeff k` for
every `k ≤ P.natDegree`. -/
theorem coeff_pos_of_forall_re_neg {P : ℝ[X]} (hP : P.Monic)
    (hroots : ∀ z : ℂ, aeval z P = 0 → z.re < 0) :
    ∀ k ≤ P.natDegree, 0 < P.coeff k :=
  coeff_pos_of_forall_re_neg_aux P.natDegree P rfl hP hroots

/-- If every complex root of `monicFromCoeffs lam` has strictly negative real part, then every
parameter `lam j` is strictly positive. -/
theorem pos_of_hurwitz_monicFromCoeffs {d : ℕ} {lam : Fin d → ℝ}
    (hroots : ∀ z : ℂ, aeval z (monicFromCoeffs lam) = 0 → z.re < 0) :
    ∀ j : Fin d, 0 < lam j := by
  intro j
  have hpos := coeff_pos_of_forall_re_neg (monic_monicFromCoeffs lam) hroots j.val
    (by rw [natDegree_monicFromCoeffs]; exact j.isLt.le)
  rwa [coeff_monicFromCoeffs_fin] at hpos

end HurwitzCoeffPos

end Polynomial

/-! ### 2. Kronecker Identity and Companion Matrix Hurwitz Criterion -/

namespace Matrix

section KroneckerAndCompanion

private lemma charpoly_kronecker_one_aux {m ι R : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [DecidableEq ι] [CommRing R] (A : Matrix m m R) :
    (A ⊗ₖ (1 : Matrix ι ι R)).charpoly = A.charpoly ^ Fintype.card ι := by
  have hcharmat : (A ⊗ₖ (1 : Matrix ι ι R)).charmatrix =
      A.charmatrix ⊗ₖ (1 : Matrix ι ι R[X]) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
      simp [Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.scalar_apply, h₁, h₂]
  rw [Matrix.charpoly, hcharmat, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one,
    Matrix.charpoly]

/-- Hurwitz stability transfers from `A : Matrix m m ℝ` to `A ⊗ₖ (1 : Matrix ι ι ℝ)`. -/
theorem isHurwitzStable_kronecker_one {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [DecidableEq ι] {A : Matrix m m ℝ} (hA : A.IsHurwitzStable) :
    (A ⊗ₖ (1 : Matrix ι ι ℝ)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff] at hA ⊢
  intro z hz
  rw [charpoly_kronecker_one_aux, map_pow] at hz
  exact hA z (eq_zero_of_pow_eq_zero hz)

/-- For a nonempty finite index type `ι`, `A ⊗ₖ (1 : Matrix ι ι ℝ)` is Hurwitz stable if and
only if `A` is Hurwitz stable. -/
theorem isHurwitzStable_kronecker_one_iff {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : Matrix m m ℝ) :
    (A ⊗ₖ (1 : Matrix ι ι ℝ)).IsHurwitzStable ↔ A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff, Matrix.isHurwitzStable_iff]
  refine forall_congr' fun z ↦ ?_
  rw [charpoly_kronecker_one_aux, map_pow, pow_eq_zero_iff Fintype.card_ne_zero]

/-- The characteristic polynomial of `Matrix.companion d (monicFromCoeffs lam)` equals
`monicFromCoeffs lam` over any commutative ring `R`. -/
theorem charpoly_companion_monicFromCoeffs {R : Type*} [CommRing R] {d : ℕ} (lam : Fin d → R) :
    (Matrix.companion d (Polynomial.monicFromCoeffs lam)).charpoly =
      Polynomial.monicFromCoeffs lam := by
  rw [Matrix.charpoly_companion_eq]
  nth_rw 2 [Polynomial.monicFromCoeffs_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_monicFromCoeffs_fin]

/-- `(Matrix.companion d (monicFromCoeffs lam))ᵀ` is Hurwitz stable if and only if every complex
root of `monicFromCoeffs lam` has strictly negative real part. -/
theorem isHurwitzStable_transpose_companion_monicFromCoeffs_iff {d : ℕ} (lam : Fin d → ℝ) :
    (Matrix.companion d (Polynomial.monicFromCoeffs lam))ᵀ.IsHurwitzStable ↔
      ∀ z : ℂ, aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0 := by
  rw [Matrix.isHurwitzStable_transpose_iff, Matrix.isHurwitzStable_iff,
    charpoly_companion_monicFromCoeffs]

/-- If every complex root of `monicFromCoeffs lam` has strictly negative real part, then
`(Matrix.companion d (monicFromCoeffs lam))ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)` is Hurwitz stable. -/
theorem isHurwitzStable_transpose_companion_kronecker_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {lam : Fin d → ℝ}
    (hroots : ∀ z : ℂ, aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0) :
    ((Matrix.companion d (Polynomial.monicFromCoeffs lam))ᵀ ⊗ₖ
      (1 : Matrix ι ι ℝ)).IsHurwitzStable :=
  isHurwitzStable_kronecker_one
    ((isHurwitzStable_transpose_companion_monicFromCoeffs_iff lam).mpr hroots)

end KroneckerAndCompanion

end Matrix

/-! ### 3. Companion Error ODE, Explicit 1D FTC Filter, ISS, and CICS -/

namespace ODE

section CompanionSystemDefs

/-- The **companion output** `y(t) = e d t + ∑ j : Fin d, lam j • e j.castSucc t` associated
with a chain `e : Fin (d + 1) → ℝ → EuclideanSpace ℝ ι` and coefficients `lam : Fin d → ℝ`. -/
def companionOutput {ι : Type*} {d : ℕ} (lam : Fin d → ℝ)
    (e : Fin (d + 1) → ℝ → EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  e (Fin.last d) t + ∑ j : Fin d, lam j • e j.castSucc t

/-- Definitional unfolding of `ODE.companionOutput`. -/
theorem companionOutput_def {ι : Type*} {d : ℕ} (lam : Fin d → ℝ)
    (e : Fin (d + 1) → ℝ → EuclideanSpace ℝ ι) (t : ℝ) :
    companionOutput lam e t = e (Fin.last d) t + ∑ j : Fin d, lam j • e j.castSucc t := rfl

/-- Solving for the highest coordinate `e (Fin.last d) t` in terms of the companion output. -/
theorem companion_last_eq_output_sub {ι : Type*} {d : ℕ} (lam : Fin d → ℝ)
    (e : Fin (d + 1) → ℝ → EuclideanSpace ℝ ι) (t : ℝ) :
    e (Fin.last d) t = companionOutput lam e t - ∑ j : Fin d, lam j • e j.castSucc t := by
  rw [companionOutput_def, add_sub_cancel_right]

/-- The lower-order **companion state vector** stacking `e 0, ..., e (d - 1)` into
`EuclideanSpace ℝ (Fin d × ι)`. -/
def companionErrorVec {ι : Type*} {d : ℕ}
    (e : Fin (d + 1) → ℝ → EuclideanSpace ℝ ι) (t : ℝ) :
    EuclideanSpace ℝ (Fin d × ι) :=
  WithLp.toLp 2 fun p : Fin d × ι ↦ e p.1.castSucc t p.2

/-- Definitional unfolding of `ODE.companionErrorVec`. -/
theorem companionErrorVec_def {ι : Type*} {d : ℕ}
    (e : Fin (d + 1) → ℝ → EuclideanSpace ℝ ι) (t : ℝ) :
    companionErrorVec e t = WithLp.toLp 2 fun p : Fin d × ι ↦ e p.1.castSucc t p.2 := rfl

/-- Coordinate evaluation of `ODE.companionErrorVec`. -/
@[simp, grind =]
theorem companionErrorVec_apply {ι : Type*} {d : ℕ}
    (e : Fin (d + 1) → ℝ → EuclideanSpace ℝ ι) (t : ℝ) (k : Fin d) (i : ι) :
    companionErrorVec e t (k, i) = e k.castSucc t i := rfl

/-- Continuous linear map embedding `w : EuclideanSpace ℝ ι` into the last block `k.1 + 1 = d`
of `EuclideanSpace ℝ (Fin d × ι)`. -/
noncomputable def companionInputMap (ι : Type*) [Fintype ι] (d : ℕ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin d × ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun p : Fin d × ι ↦ if p.1.val + 1 = d then w p.2 else 0
      map_add' := fun x y ↦ by
        ext ⟨k, i⟩
        by_cases hk : k.val + 1 = d <;> simp [hk]
      map_smul' := fun r x ↦ by
        ext ⟨k, i⟩
        by_cases hk : k.val + 1 = d <;> simp [hk] }

/-- Definitional unfolding of `ODE.companionInputMap`. -/
theorem companionInputMap_def (ι : Type*) [Fintype ι] (d : ℕ) (w : EuclideanSpace ℝ ι) :
    companionInputMap ι d w =
      WithLp.toLp 2 fun p : Fin d × ι ↦ if p.1.val + 1 = d then w p.2 else 0 := rfl

/-- Coordinate evaluation of `ODE.companionInputMap`. -/
@[simp, grind =]
theorem companionInputMap_apply {ι : Type*} [Fintype ι] {d : ℕ} (w : EuclideanSpace ℝ ι)
    (k : Fin d) (i : ι) :
    companionInputMap ι d w (k, i) = if k.val + 1 = d then w i else 0 := rfl

private lemma norm_companionInputMap_le {ι : Type*} [Fintype ι] {d : ℕ}
    (w : EuclideanSpace ℝ ι) :
    ‖companionInputMap ι d w‖ ≤ ‖w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  cases d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  | succ m =>
    have hswap : (∑ x : Fin (m + 1), ∑ y : ι, ‖companionInputMap ι (m + 1) w (x, y)‖ ^ 2) =
        ∑ y : ι, ∑ x : Fin (m + 1), ‖companionInputMap ι (m + 1) w (x, y)‖ ^ 2 :=
      Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp only [companionInputMap_apply, Fin.val_last, ↓reduceIte, le_rfl]
    · intro k _ hk
      have hne : k.val ≠ m := fun h ↦ hk (Fin.ext h)
      simp [companionInputMap_apply, hne]
    · intro hmem
      exact absurd (Finset.mem_univ (Fin.last m)) hmem

/-- Explicit 1D exponential filter for `y` starting at `t₀`:
`companionISSFilter α y t₀ t = exp (-α * (t - t₀)) * ∫ s in t₀..t, exp (α * (s - t₀)) * ‖y_ext s‖`,
where `y_ext s := if s ≤ t₀ then y t₀ else y s`. -/
noncomputable def companionISSFilter {ι : Type*} [Fintype ι]
    (α : ℝ) (y : ℝ → EuclideanSpace ℝ ι) (t₀ t : ℝ) : ℝ :=
  Real.exp (-α * (t - t₀)) *
    ∫ s in t₀..t, Real.exp (α * (s - t₀)) * ‖if s ≤ t₀ then y t₀ else y s‖

/-- Definitional unfolding of `ODE.companionISSFilter`. -/
theorem companionISSFilter_def {ι : Type*} [Fintype ι]
    (α : ℝ) (y : ℝ → EuclideanSpace ℝ ι) (t₀ t : ℝ) :
    companionISSFilter α y t₀ t =
      Real.exp (-α * (t - t₀)) *
        ∫ s in t₀..t, Real.exp (α * (s - t₀)) * ‖if s ≤ t₀ then y t₀ else y s‖ := rfl

end CompanionSystemDefs

section CompanionODEAndFilter

private lemma clampExtension_continuous {ι : Type*} {y : ℝ → EuclideanSpace ℝ ι}
    {t₀ : ℝ} (hy : ContinuousOn y (Ici t₀)) :
    Continuous (fun s : ℝ ↦ if s ≤ t₀ then y t₀ else y s) :=
  continuous_if_le continuous_id continuous_const continuousOn_const hy
    fun _ hx ↦ by rw [hx]

/-- **First-order companion error ODE**: if `e k.castSucc` has derivative `e k.succ` on
`[t₀, ∞)` for every `k : Fin d`, then `companionErrorVec e` satisfies
`(E)'(t) = ((companion d (monicFromCoeffs lam))ᵀ ⊗ₖ 1) E(t) + companionInputMap ι d y(t)`
at every `t ≥ t₀`, where `y = companionOutput lam e`. -/
theorem hasDerivAt_companionErrorVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (lam : Fin d → ℝ) {e : Fin (d + 1) → ℝ → EuclideanSpace ℝ ι} {t₀ t : ℝ}
    (ht : t₀ ≤ t) (he : ∀ k : Fin d, ∀ s ≥ t₀, HasDerivAt (e k.castSucc) (e k.succ s) s) :
    HasDerivAt (companionErrorVec e)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((Matrix.companion d (Polynomial.monicFromCoeffs lam))ᵀ ⊗ₖ (1 : Matrix ι ι ℝ))
          (companionErrorVec e t) +
        companionInputMap ι d (companionOutput lam e t)) t := by
  have hpi : HasDerivAt (fun s ↦ (companionErrorVec e s).ofLp)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((Matrix.companion d (Polynomial.monicFromCoeffs lam))ᵀ ⊗ₖ (1 : Matrix ι ι ℝ))
          (companionErrorVec e t) +
        companionInputMap ι d (companionOutput lam e t)).ofLp t := by
    refine hasDerivAt_pi.mpr fun ⟨k, i⟩ ↦ ?_
    let proj : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι ↦ ℝ) i
    have hderiv : HasDerivAt (fun s ↦ e k.castSucc s i) (e k.succ t i) t :=
      proj.hasFDerivAt.comp_hasDerivAt t (he k t ht)
    refine hderiv.congr_deriv ?_
    have hcoord :
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((Matrix.companion d (Polynomial.monicFromCoeffs lam))ᵀ ⊗ₖ (1 : Matrix ι ι ℝ))
            (companionErrorVec e t) +
          companionInputMap ι d (companionOutput lam e t)) (k, i) =
        (∑ p : Fin d × ι,
          ((Matrix.companion d (Polynomial.monicFromCoeffs lam))ᵀ k p.1 *
            (1 : Matrix ι ι ℝ) i p.2) * e p.1.castSucc t p.2) +
        (if k.val + 1 = d then companionOutput lam e t i else 0) := by
      rw [PiLp.add_apply, companionInputMap_apply, Matrix.toEuclideanCLM_apply_apply]
      congr 1
    rw [hcoord, Fintype.sum_prod_type]
    have hinner : ∀ j : Fin d,
        (∑ b : ι, ((Matrix.companion d (Polynomial.monicFromCoeffs lam))ᵀ k j *
          (1 : Matrix ι ι ℝ) i b) * e j.castSucc t b) =
        (Matrix.companion d (Polynomial.monicFromCoeffs lam) j k) * e j.castSucc t i := by
      intro j
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        simp [Matrix.one_apply_ne (Ne.symm hbi)]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    by_cases hk : k.val + 1 < d
    · have hne : k.val + 1 ≠ d := hk.ne
      rw [ite_eq_right hne, add_zero]
      rw [Finset.sum_eq_single ⟨k.val + 1, hk⟩]
      · have hkj : Matrix.companion d (Polynomial.monicFromCoeffs lam) ⟨k.val + 1, hk⟩ k = 1 := by
          rw [Matrix.companion_apply, ite_eq_left hk, ite_eq_left rfl]
        have hsucc : e k.succ t i = e (⟨k.val + 1, hk⟩ : Fin d).castSucc t i := rfl
        rw [hkj, one_mul, hsucc]
      · intro j _ hj
        have hne' : j.val ≠ k.val + 1 := fun h ↦ hj (Fin.ext h)
        have hkj : Matrix.companion d (Polynomial.monicFromCoeffs lam) j k = 0 := by
          rw [Matrix.companion_apply, ite_eq_left hk, ite_eq_right hne']
        rw [hkj, zero_mul]
      · intro hm
        exact absurd (Finset.mem_univ (⟨k.val + 1, hk⟩ : Fin d)) hm
    · have hkd : k.val + 1 = d := Nat.le_antisymm k.isLt (Nat.not_lt.mp hk)
      rw [ite_eq_left hkd]
      have hsum : (∑ j : Fin d,
          Matrix.companion d (Polynomial.monicFromCoeffs lam) j k * e j.castSucc t i) =
          -(∑ j : Fin d, lam j * e j.castSucc t i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hkj : Matrix.companion d (Polynomial.monicFromCoeffs lam) j k = -lam j := by
          rw [Matrix.companion_apply, ite_eq_right hk, Polynomial.coeff_monicFromCoeffs_fin]
        rw [hkj, neg_mul]
      have hlast : e k.succ t = e (Fin.last d) t := by
        congr 1; exact Fin.ext (by simp [hkd])
      rw [hsum, hlast, companionOutput_def, PiLp.add_apply]
      have hsum_eval : (∑ j : Fin d, lam j • e j.castSucc t) i =
          ∑ j : Fin d, lam j * e j.castSucc t i := by
        have hind : ∀ s : Finset (Fin d),
            (∑ j ∈ s, lam j • e j.castSucc t) i = ∑ j ∈ s, lam j * e j.castSucc t i := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
        exact hind Finset.univ
      rw [hsum_eval]
      ring
  let equiv : ((Fin d × ι) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d × ι) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d × ι ↦ ℝ)).symm.toContinuousLinearMap
  exact (equiv.hasFDerivAt.comp_hasDerivAt t hpi).congr_deriv rfl

/-- Under `ContinuousOn (companionOutput lam e) (Ici t₀)`, `companionErrorVec e` is a
Carathéodory linear solution on `[t₀, ∞)` for the Kronecker companion matrix with clamped
forcing `s ↦ companionInputMap ι d (if s ≤ t₀ then y t₀ else y s)`. -/
theorem isLinearCaratheodorySolFrom_companionErrorVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (lam : Fin d → ℝ) {e : Fin (d + 1) → ℝ → EuclideanSpace ℝ ι} {t₀ : ℝ}
    (he : ∀ k : Fin d, ∀ s ≥ t₀, HasDerivAt (e k.castSucc) (e k.succ s) s)
    (hy : ContinuousOn (companionOutput lam e) (Ici t₀)) :
    IsLinearCaratheodorySolFrom
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((Matrix.companion d (Polynomial.monicFromCoeffs lam))ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)))
      (fun s ↦ companionInputMap ι d
        (if s ≤ t₀ then companionOutput lam e t₀ else companionOutput lam e s))
      t₀ (companionErrorVec e) := by
  have hy_ext := clampExtension_continuous hy
  have hg_cont : Continuous (fun s ↦ companionInputMap ι d
      (if s ≤ t₀ then companionOutput lam e t₀ else companionOutput lam e s)) :=
    (companionInputMap ι d).continuous.comp hy_ext
  refine IsLinearCaratheodorySolFrom.of_hasDerivAt (fun t ht ↦ ?_)
    (fun T _ ↦ hg_cont.intervalIntegrable t₀ T)
  refine (hasDerivAt_companionErrorVec lam ht he).congr_deriv ?_
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  · simp [not_le.mpr hlt]

/-- Value of `ODE.companionISSFilter` at the initial time `t₀`. -/
@[simp]
theorem companionISSFilter_self {ι : Type*} [Fintype ι] (α : ℝ)
    (y : ℝ → EuclideanSpace ℝ ι) (t₀ : ℝ) :
    companionISSFilter α y t₀ t₀ = 0 := by
  simp [companionISSFilter_def]

/-- Nonnegativity of `ODE.companionISSFilter` for all `t ≥ t₀`. -/
theorem companionISSFilter_nonneg {ι : Type*} [Fintype ι] {α : ℝ}
    {y : ℝ → EuclideanSpace ℝ ι} {t₀ t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ companionISSFilter α y t₀ t := by
  rw [companionISSFilter_def]
  refine mul_nonneg (Real.exp_pos _).le ?_
  exact intervalIntegral.integral_nonneg ht fun s _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

/-- **Two-sided derivative of `ODE.companionISSFilter` on `[t₀, ∞)`**: for continuous `y` on
`[t₀, ∞)`, `companionISSFilter α y t₀` has derivative `-α * companionISSFilter α y t₀ t + ‖y t‖`
at every `t ≥ t₀` (including `t = t₀`). -/
theorem hasDerivAt_companionISSFilter {ι : Type*} [Fintype ι] {α : ℝ}
    {y : ℝ → EuclideanSpace ℝ ι} {t₀ t : ℝ} (hy : ContinuousOn y (Ici t₀)) (ht : t₀ ≤ t) :
    HasDerivAt (companionISSFilter α y t₀) (-α * companionISSFilter α y t₀ t + ‖y t‖) t := by
  let yExt : ℝ → EuclideanSpace ℝ ι := fun s ↦ if s ≤ t₀ then y t₀ else y s
  have hyExt_cont : Continuous yExt := clampExtension_continuous hy
  let integrand : ℝ → ℝ := fun s ↦ Real.exp (α * (s - t₀)) * ‖yExt s‖
  have hint_cont : Continuous integrand :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      hyExt_cont.norm
  have hJ : HasDerivAt (fun u ↦ ∫ s in t₀..u, integrand s) (integrand t) t :=
    intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable t₀ t)
      (hint_cont.stronglyMeasurableAtFilter _ _) hint_cont.continuousAt
  have hE : HasDerivAt (fun u ↦ Real.exp (-α * (u - t₀)))
      (-α * Real.exp (-α * (t - t₀))) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -α * (u - t₀)) (-α) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-α)
    simpa [mul_comm] using hlin.exp
  have hprod := hE.mul hJ
  refine hprod.congr_deriv ?_
  have hy_eq : ‖yExt t‖ = ‖y t‖ := by
    dsimp only [yExt]
    rcases ht.eq_or_lt with rfl | hlt
    · simp
    · simp [not_le.mpr hlt]
  have hexp_cancel : Real.exp (-α * (t - t₀)) * Real.exp (α * (t - t₀)) = 1 := by
    rw [← Real.exp_add, show -α * (t - t₀) + α * (t - t₀) = 0 by ring, Real.exp_zero]
  dsimp only [integrand]
  rw [hy_eq, ← mul_assoc, hexp_cancel, one_mul, companionISSFilter_def]
  ring

/-- Uniform bound `companionISSFilter α y t₀ t ≤ (1 / α) * M` when `‖y s‖ ≤ M` on `[t₀, t]`. -/
theorem companionISSFilter_le_div {ι : Type*} [Fintype ι] {α M : ℝ} (hα : 0 < α)
    (hM : 0 ≤ M) {y : ℝ → EuclideanSpace ℝ ι} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hy : ContinuousOn y (Ici t₀)) (hyM : ∀ s ∈ Icc t₀ t, ‖y s‖ ≤ M) :
    companionISSFilter α y t₀ t ≤ (1 / α) * M := by
  let yExt : ℝ → EuclideanSpace ℝ ι := fun s ↦ if s ≤ t₀ then y t₀ else y s
  have hyExt_cont : Continuous yExt := clampExtension_continuous hy
  have hint_l : IntervalIntegrable (fun s ↦ Real.exp (α * (s - t₀)) * ‖yExt s‖) volume t₀ t :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      hyExt_cont.norm).intervalIntegrable t₀ t
  have hint_r : IntervalIntegrable (fun s ↦ Real.exp (α * (s - t₀)) * M) volume t₀ t :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      continuous_const).intervalIntegrable t₀ t
  have hmono : (∫ s in t₀..t, Real.exp (α * (s - t₀)) * ‖yExt s‖) ≤
      ∫ s in t₀..t, Real.exp (α * (s - t₀)) * M := by
    refine intervalIntegral.integral_mono_on ht hint_l hint_r fun s hs ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    dsimp only [yExt]
    split_ifs with hle
    · exact hyM t₀ (left_mem_Icc.mpr ht)
    · exact hyM s hs
  have hftc : (∫ s in t₀..t, Real.exp (α * (s - t₀)) * M) =
      (Real.exp (α * (t - t₀)) - 1) / α * M := by
    have hd : ∀ s ∈ uIcc t₀ t,
        HasDerivAt (fun u : ℝ ↦ Real.exp (α * (u - t₀)) / α * M)
          (Real.exp (α * (s - t₀)) * M) s := by
      intro s _
      have hlin : HasDerivAt (fun u : ℝ ↦ α * (u - t₀)) α s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul α
      refine ((hlin.exp.div_const α).mul_const M).congr_deriv ?_
      field_simp [hα.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_r]
    simp; ring
  rw [companionISSFilter_def]
  have hmul := mul_le_mul_of_nonneg_left (hmono.trans_eq hftc) (Real.exp_pos (-α * (t - t₀))).le
  refine hmul.trans ?_
  have hexp_le : Real.exp (-α * (t - t₀)) * (Real.exp (α * (t - t₀)) - 1) ≤ 1 := by
    rw [mul_sub, mul_one, ← Real.exp_add, show -α * (t - t₀) + α * (t - t₀) = 0 by ring,
      Real.exp_zero]
    linarith [Real.exp_pos (-α * (t - t₀))]
  calc Real.exp (-α * (t - t₀)) * ((Real.exp (α * (t - t₀)) - 1) / α * M)
    _ = (Real.exp (-α * (t - t₀)) * (Real.exp (α * (t - t₀)) - 1)) * ((1 / α) * M) := by ring
    _ ≤ 1 * ((1 / α) * M) := mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ = (1 / α) * M := one_mul _

private lemma norm_block_le_companionErrorVec {ι : Type*} [Fintype ι] {d : ℕ}
    (e : Fin (d + 1) → ℝ → EuclideanSpace ℝ ι) (t : ℝ) (j : Fin d) :
    ‖e j.castSucc t‖ ≤ ‖companionErrorVec e t‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.single_le_sum
    (f := fun k : Fin d ↦ ∑ i : ι, ‖companionErrorVec e t (k, i)‖ ^ 2)
    (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- **Uniform filter-ISS estimate for higher-order Hurwitz companion chains**: for any `d : ℕ`,
`ι` finite, and `lam : Fin d → ℝ` whose monic polynomial has all complex roots in the open left
half-plane, there exist uniform constants `K₀ > 0`, `K₁ > 0`, `α > 0` such that for every chain
`e` with `e_k' = e_{k+1}` on `[t₀, ∞)` and continuous output `y = companionOutput lam e`,
every coordinate `e k t` (`k : Fin (d + 1)`) satisfies
`‖e k t‖ ≤ K₀ * exp (-α * (t - t₀)) * ‖companionErrorVec e t₀‖ +`
`K₁ * companionISSFilter α y t₀ t + ‖y t‖`. -/
theorem exists_companionISS_filter_bound {ι : Type*} [Fintype ι] {d : ℕ} {lam : Fin d → ℝ}
    (hroots : ∀ z : ℂ, aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0) :
    ∃ K₀ K₁ α : ℝ, 0 < K₀ ∧ 0 < K₁ ∧ 0 < α ∧
      ∀ (e : Fin (d + 1) → ℝ → EuclideanSpace ℝ ι) (t₀ : ℝ),
        (∀ k : Fin d, ∀ s ≥ t₀, HasDerivAt (e k.castSucc) (e k.succ s) s) →
        ContinuousOn (companionOutput lam e) (Ici t₀) →
        ∀ (k : Fin (d + 1)) (t : ℝ), t₀ ≤ t →
          ‖e k t‖ ≤ K₀ * Real.exp (-α * (t - t₀)) * ‖companionErrorVec e t₀‖ +
            K₁ * companionISSFilter α (companionOutput lam e) t₀ t +
            ‖companionOutput lam e t‖ := by
  classical
  cases d with
  | zero =>
    refine ⟨1, 1, 1, one_pos, one_pos, one_pos, fun e t₀ _ _ k t ht ↦ ?_⟩
    have hk0 : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk0
    have hy0 : companionOutput lam e t = e 0 t := by
      simp [companionOutput_def]
    rw [hy0]
    have h1 : 0 ≤ 1 * Real.exp (-1 * (t - t₀)) * ‖companionErrorVec e t₀‖ := by positivity
    have h2 : 0 ≤ 1 * companionISSFilter 1 (companionOutput lam e) t₀ t :=
      mul_nonneg zero_le_one (companionISSFilter_nonneg ht)
    linarith
  | succ m =>
    let A : Matrix (Fin (m + 1) × ι) (Fin (m + 1) × ι) ℝ :=
      (Matrix.companion (m + 1) (Polynomial.monicFromCoeffs lam))ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)
    let L : EuclideanSpace ℝ (Fin (m + 1) × ι) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1) × ι) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) A
    have hL : L.IsHurwitzStable :=
      (Matrix.isHurwitzStable_toEuclideanCLM_iff A).mpr
        (Matrix.isHurwitzStable_transpose_companion_kronecker_one hroots)
    obtain ⟨K, α, hK, hα, hdecay⟩ := hL.exists_exp_decay
    let C : ℝ := 1 + ∑ j : Fin (m + 1), |lam j|
    have hC_ge_one : 1 ≤ C :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge_one
    refine ⟨K * C, K * C, α, mul_pos hK hC_pos, mul_pos hK hC_pos, hα,
      fun e t₀ he hy k t ht ↦ ?_⟩
    let y : ℝ → EuclideanSpace ℝ ι := companionOutput lam e
    let yExt : ℝ → EuclideanSpace ℝ ι := fun s ↦ if s ≤ t₀ then y t₀ else y s
    have hsol := isLinearCaratheodorySolFrom_companionErrorVec lam he hy
    have hvoc := hsol.eq_variationOfConstants ht
    have h1 : ‖exp ((t - t₀) • L) (companionErrorVec e t₀)‖ ≤
        K * Real.exp (-α * (t - t₀)) * ‖companionErrorVec e t₀‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hdecay (t - t₀) (sub_nonneg.mpr ht)) (norm_nonneg _))
    have hyExt_cont : Continuous yExt := clampExtension_continuous hy
    have hdom_cont : Continuous (fun s ↦ K * Real.exp (-α * (t - s)) * ‖yExt s‖) :=
      (continuous_const.mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).mul
        hyExt_cont.norm
    have h2 : ‖∫ s in t₀..t, exp ((t - s) • L) (companionInputMap ι (m + 1) (yExt s))‖ ≤
        K * companionISSFilter α y t₀ t := by
      have hpt : ∀ s ∈ Ioc t₀ t,
          ‖exp ((t - s) • L) (companionInputMap ι (m + 1) (yExt s))‖ ≤
            K * Real.exp (-α * (t - s)) * ‖yExt s‖ := fun s hs ↦ by
        calc ‖exp ((t - s) • L) (companionInputMap ι (m + 1) (yExt s))‖
          _ ≤ ‖exp ((t - s) • L)‖ * ‖companionInputMap ι (m + 1) (yExt s)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K * Real.exp (-α * (t - s))) * ‖yExt s‖ :=
              mul_le_mul (hdecay (t - s) (sub_nonneg.mpr hs.2))
                (norm_companionInputMap_le _) (norm_nonneg _) (by positivity)
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le ht
        (ae_of_all volume hpt) (hdom_cont.intervalIntegrable t₀ t)
      refine hle_int.trans_eq ?_
      have hrewrite : (fun s : ℝ ↦ K * Real.exp (-α * (t - s)) * ‖yExt s‖) =
          fun s : ℝ ↦ (K * Real.exp (-α * (t - t₀))) * (Real.exp (α * (s - t₀)) * ‖yExt s‖) := by
        ext s
        have hexp : Real.exp (-α * (t - s)) =
            Real.exp (-α * (t - t₀)) * Real.exp (α * (s - t₀)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [hrewrite, intervalIntegral.integral_const_mul, companionISSFilter_def]
      ring
    have hE_bd : ‖companionErrorVec e t‖ ≤
        K * Real.exp (-α * (t - t₀)) * ‖companionErrorVec e t₀‖ +
          K * companionISSFilter α y t₀ t := by
      rw [hvoc]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hE_bd_C : C * ‖companionErrorVec e t‖ ≤
        (K * C) * Real.exp (-α * (t - t₀)) * ‖companionErrorVec e t₀‖ +
          (K * C) * companionISSFilter α y t₀ t := by
      calc C * ‖companionErrorVec e t‖
        _ ≤ C * (K * Real.exp (-α * (t - t₀)) * ‖companionErrorVec e t₀‖ +
              K * companionISSFilter α y t₀ t) := mul_le_mul_of_nonneg_left hE_bd hC_pos.le
        _ = (K * C) * Real.exp (-α * (t - t₀)) * ‖companionErrorVec e t₀‖ +
              (K * C) * companionISSFilter α y t₀ t := by ring
    refine Fin.lastCases ?_ (fun r ↦ ?_) k
    · have hlast : ‖e (Fin.last (m + 1)) t‖ ≤
          (∑ j : Fin (m + 1), |lam j|) * ‖companionErrorVec e t‖ + ‖y t‖ := by
        rw [companion_last_eq_output_sub lam e t]
        have hsub : ‖y t - ∑ j : Fin (m + 1), lam j • e j.castSucc t‖ ≤
            ‖y t‖ + ‖∑ j : Fin (m + 1), lam j • e j.castSucc t‖ := norm_sub_le _ _
        have hsum : ‖∑ j : Fin (m + 1), lam j • e j.castSucc t‖ ≤
            (∑ j : Fin (m + 1), |lam j|) * ‖companionErrorVec e t‖ := by
          calc ‖∑ j : Fin (m + 1), lam j • e j.castSucc t‖
            _ ≤ ∑ j : Fin (m + 1), ‖lam j • e j.castSucc t‖ := norm_sum_le _ _
            _ = ∑ j : Fin (m + 1), |lam j| * ‖e j.castSucc t‖ := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ∑ j : Fin (m + 1), |lam j| * ‖companionErrorVec e t‖ :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (norm_block_le_companionErrorVec e t j) (abs_nonneg _)
            _ = (∑ j : Fin (m + 1), |lam j|) * ‖companionErrorVec e t‖ :=
                (Finset.sum_mul _ _ _).symm
        linarith
      have hC_sum : ∑ j : Fin (m + 1), |lam j| ≤ C := le_add_of_nonneg_left zero_le_one
      have hmul_C : (∑ j : Fin (m + 1), |lam j|) * ‖companionErrorVec e t‖ ≤
          C * ‖companionErrorVec e t‖ :=
        mul_le_mul_of_nonneg_right hC_sum (norm_nonneg _)
      linarith
    · have hr : ‖e r.castSucc t‖ ≤ C * ‖companionErrorVec e t‖ :=
        (norm_block_le_companionErrorVec e t r).trans
          (le_mul_of_one_le_left (norm_nonneg _) hC_ge_one)
      have hy_nn : 0 ≤ ‖y t‖ := norm_nonneg _
      linarith

/-- **Uniform sup-norm ISS estimate for higher-order Hurwitz companion chains**: under
Hurwitz stability of `monicFromCoeffs lam`, `∀ s ∈ Icc t₀ t, ‖y s‖ ≤ M` (`M ≥ 0`) implies
`‖e k t‖ ≤ K₀ * exp (-α * (t - t₀)) * ‖companionErrorVec e t₀‖ + C_y * M` for all `k`. -/
theorem exists_companionISS_uniform_bound {ι : Type*} [Fintype ι] {d : ℕ} {lam : Fin d → ℝ}
    (hroots : ∀ z : ℂ, aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0) :
    ∃ K₀ C_y α : ℝ, 0 < K₀ ∧ 0 < C_y ∧ 0 < α ∧
      ∀ (e : Fin (d + 1) → ℝ → EuclideanSpace ℝ ι) (t₀ t M : ℝ),
        (∀ k : Fin d, ∀ s ≥ t₀, HasDerivAt (e k.castSucc) (e k.succ s) s) →
        ContinuousOn (companionOutput lam e) (Ici t₀) →
        t₀ ≤ t → 0 ≤ M →
        (∀ s ∈ Icc t₀ t, ‖companionOutput lam e s‖ ≤ M) →
        ∀ k : Fin (d + 1),
          ‖e k t‖ ≤ K₀ * Real.exp (-α * (t - t₀)) * ‖companionErrorVec e t₀‖ + C_y * M := by
  obtain ⟨K₀, K₁, α, hK₀, hK₁, hα, hbd⟩ := exists_companionISS_filter_bound (ι := ι) hroots
  refine ⟨K₀, K₁ / α + 1, α, hK₀, by positivity, hα,
    fun e t₀ t M he hy ht hM hyM k ↦ ?_⟩
  have h1 := hbd e t₀ he hy k t ht
  have hflt := companionISSFilter_le_div hα hM ht hy hyM
  have hy_bd := hyM t ⟨ht, le_rfl⟩
  have h2 : K₁ * companionISSFilter α (companionOutput lam e) t₀ t ≤ (K₁ / α) * M := by
    calc K₁ * companionISSFilter α (companionOutput lam e) t₀ t
      _ ≤ K₁ * ((1 / α) * M) := mul_le_mul_of_nonneg_left hflt hK₁.le
      _ = (K₁ / α) * M := by ring
  linarith

/-- **Global boundedness from bounded companion output**: under Hurwitz stability of
`monicFromCoeffs lam`, if `companionOutput lam e` is continuous and uniformly bounded on `[t₀, ∞)`,
then every coordinate `e k` (`k : Fin (d + 1)`) is uniformly bounded on `[t₀, ∞)`. -/
theorem companion_bounded_of_y_bounded {ι : Type*} [Fintype ι] {d : ℕ} {lam : Fin d → ℝ}
    (hroots : ∀ z : ℂ, aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0)
    {e : Fin (d + 1) → ℝ → EuclideanSpace ℝ ι} {t₀ M : ℝ}
    (he : ∀ k : Fin d, ∀ s ≥ t₀, HasDerivAt (e k.castSucc) (e k.succ s) s)
    (hy : ContinuousOn (companionOutput lam e) (Ici t₀))
    (hM : 0 ≤ M) (hyM : ∀ t ≥ t₀, ‖companionOutput lam e t‖ ≤ M) :
    ∃ B : ℝ, ∀ k : Fin (d + 1), ∀ t ≥ t₀, ‖e k t‖ ≤ B := by
  obtain ⟨K₀, C_y, α, hK₀, _, hα, hbd⟩ := exists_companionISS_uniform_bound (ι := ι) hroots
  refine ⟨K₀ * ‖companionErrorVec e t₀‖ + C_y * M, fun k t ht ↦ ?_⟩
  have h1 := hbd e t₀ t M he hy ht hM (fun s hs ↦ hyM s hs.1) k
  have hexp : Real.exp (-α * (t - t₀)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sub_nonneg.mpr ht]
  have hterm : K₀ * Real.exp (-α * (t - t₀)) * ‖companionErrorVec e t₀‖ ≤
      K₀ * ‖companionErrorVec e t₀‖ := by
    calc K₀ * Real.exp (-α * (t - t₀)) * ‖companionErrorVec e t₀‖
      _ ≤ K₀ * 1 * ‖companionErrorVec e t₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp hK₀.le) (norm_nonneg _)
      _ = K₀ * ‖companionErrorVec e t₀‖ := by ring
  linarith

/-- **Converging-Input Converging-State (CICS) for higher-order Hurwitz companion chains**: if
`monicFromCoeffs lam` has all complex roots with `z.re < 0`, `e k.castSucc` has derivative
`e k.succ` on `[t₀, ∞)`, `y = companionOutput lam e` is continuous on `[t₀, ∞)`, and
`‖y(t)‖ → 0` as `t → ∞` (equivalently `y(t) → 0`), then `e k t → 0` as `t → ∞` for every
`k : Fin (d + 1)`. -/
theorem tendsto_zero_of_companion_hurwitz_tendsto_zero {ι : Type*} [Fintype ι]
    {d : ℕ} {lam : Fin d → ℝ}
    (hroots : ∀ z : ℂ, aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0)
    {e : Fin (d + 1) → ℝ → EuclideanSpace ℝ ι} {t₀ : ℝ}
    (he : ∀ k : Fin d, ∀ s ≥ t₀, HasDerivAt (e k.castSucc) (e k.succ s) s)
    (hy : ContinuousOn (companionOutput lam e) (Ici t₀))
    (hlim : Tendsto (fun t ↦ ‖companionOutput lam e t‖) atTop (𝓝 0)) :
    ∀ k : Fin (d + 1), Tendsto (e k) atTop (𝓝 0) := by
  classical
  have hy_lim : Tendsto (companionOutput lam e) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hlim
  cases d with
  | zero =>
    intro k
    have hk0 : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk0
    have hy0 : companionOutput lam e = e 0 := by
      ext t i; simp [companionOutput_def]
    rwa [← hy0]
  | succ m =>
    let A : Matrix (Fin (m + 1) × ι) (Fin (m + 1) × ι) ℝ :=
      (Matrix.companion (m + 1) (Polynomial.monicFromCoeffs lam))ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)
    let L : EuclideanSpace ℝ (Fin (m + 1) × ι) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1) × ι) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) A
    have hL : L.IsHurwitzStable :=
      (Matrix.isHurwitzStable_toEuclideanCLM_iff A).mpr
        (Matrix.isHurwitzStable_transpose_companion_kronecker_one hroots)
    let g : ℝ → EuclideanSpace ℝ (Fin (m + 1) × ι) := fun s ↦
      companionInputMap ι (m + 1)
        (if s ≤ t₀ then companionOutput lam e t₀ else companionOutput lam e s)
    have hsol := isLinearCaratheodorySolFrom_companionErrorVec lam he hy
    have hg_lim : Tendsto g atTop (𝓝 0) := by
      have hy_ext_lim : Tendsto
          (fun s ↦ if s ≤ t₀ then companionOutput lam e t₀ else companionOutput lam e s)
          atTop (𝓝 0) := by
        refine hy_lim.congr' ?_
        filter_upwards [eventually_gt_atTop t₀] with s hs
        simp [not_le.mpr hs]
      simpa only [g, Function.comp_def, map_zero] using
        ((companionInputMap ι (m + 1)).continuous.tendsto 0).comp hy_ext_lim
    have hE_lim : Tendsto (companionErrorVec e) atTop (𝓝 0) :=
      tendsto_zero_of_isLinearCaratheodorySolFrom_of_tendsto_zero hL hsol hg_lim
    have hcast : ∀ r : Fin (m + 1), Tendsto (e r.castSucc) atTop (𝓝 0) := fun r ↦
      squeeze_zero_norm (fun t ↦ norm_block_le_companionErrorVec e t r)
        (by simpa only [norm_zero] using hE_lim.norm)
    intro k
    refine Fin.lastCases ?_ hcast k
    have hlast_eq : e (Fin.last (m + 1)) =
        fun t ↦ companionOutput lam e t - ∑ j : Fin (m + 1), lam j • e j.castSucc t :=
      funext (companion_last_eq_output_sub lam e)
    rw [hlast_eq]
    have hsum_lim :
        Tendsto (fun t ↦ ∑ j : Fin (m + 1), lam j • e j.castSucc t) atTop (𝓝 0) := by
      have hind : ∀ s : Finset (Fin (m + 1)),
          Tendsto (fun t ↦ ∑ j ∈ s, lam j • e j.castSucc t) atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          simpa only [smul_zero, add_zero] using
            ((tendsto_const_nhds (x := lam a)).smul (hcast a)).add ih
      exact hind Finset.univ
    simpa only [sub_zero] using hy_lim.sub hsum_lim

end CompanionODEAndFilter

/-! ### 4. `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witnesses for `CompanionISS`:
1. For `d = 2, ι = Fin 2, lam = ![2, 3]` (`X ^ 2 + 3 X + 2 = (X + 1)(X + 2)`), coefficients are
   positive, `(companion 2 (monicFromCoeffs lam))ᵀ ⊗ₖ 1` is Hurwitz stable, and the active
   exponential chain `e_k(t) = (-3)^k exp(-3t) v` has nonzero output `y(t) = 2 exp(-3t) v → 0`
   and `e_k(t) → 0`.
2. Sharpness counterexample: for `lam = ![1, 0]` (`X ^ 2 + 1`), Hurwitz stability fails and the
   chain `(cos t) v, (-sin t) v, (-cos t) v` gives `y ≡ 0` while `e 0 ↛ 0`. -/
theorem exists_companionISS_hurwitz_witness_and_counterexample :
    (let lam : Fin 2 → ℝ := ![2, 3]
     (∀ j : Fin 2, 0 < lam j) ∧
       ((Matrix.companion 2 (Polynomial.monicFromCoeffs lam))ᵀ ⊗ₖ
         (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable ∧
       ∃ e : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2),
         (∀ k : Fin 2, ∀ t ≥ (0 : ℝ), HasDerivAt (e k.castSucc) (e k.succ t) t) ∧
         (∀ t, companionOutput lam e t ≠ 0) ∧
         Tendsto (companionOutput lam e) atTop (𝓝 0) ∧
         (∀ k : Fin 3, Tendsto (e k) atTop (𝓝 0))) ∧
    (let lam : Fin 2 → ℝ := ![1, 0]
     ¬ ((Matrix.companion 2 (Polynomial.monicFromCoeffs lam))ᵀ ⊗ₖ
         (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable ∧
       ∃ e : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2),
         (∀ k : Fin 2, ∀ t ≥ (0 : ℝ), HasDerivAt (e k.castSucc) (e k.succ t) t) ∧
         (∀ t, companionOutput lam e t = 0) ∧
         ¬ Tendsto (e 0) atTop (𝓝 0)) := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    simp [v] at h0
  let lam₁ : Fin 2 → ℝ := ![2, 3]
  have hroots₁ : ∀ z : ℂ, aeval z (Polynomial.monicFromCoeffs lam₁) = 0 → z.re < 0 := by
    intro z hz
    have hquad : z ^ 2 + (3 : ℂ) * z + (2 : ℂ) = 0 := by
      have hz' : z ^ 2 + ((2 : ℂ) + 3 * z) = 0 := by
        simpa [lam₁, Polynomial.monicFromCoeffs_def, Fin.sum_univ_two] using hz
      linear_combination hz'
    exact (forall_re_neg_of_quadratic_iff 3 2).mpr ⟨by norm_num, by norm_num⟩ z hquad
  let e₁ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) := fun k t ↦
    ((-3 : ℝ) ^ (k : ℕ) * Real.exp (-3 * t)) • v
  have he₁ : ∀ k : Fin 2, ∀ t ≥ (0 : ℝ), HasDerivAt (e₁ k.castSucc) (e₁ k.succ t) t := by
    intro k t _
    have hd : HasDerivAt (fun s : ℝ ↦ (-3 : ℝ) ^ (k : ℕ) * Real.exp (-3 * s))
        ((-3 : ℝ) ^ ((k : ℕ) + 1) * Real.exp (-3 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -3 * s) (-3) t := by
        simpa using (hasDerivAt_id t).const_mul (-3 : ℝ)
      refine (hlin.exp.const_mul ((-3 : ℝ) ^ (k : ℕ))).congr_deriv ?_
      rw [pow_succ]; ring
    exact hd.smul_const v
  have hy₁_eq : ∀ t, companionOutput lam₁ e₁ t = (2 * Real.exp (-3 * t)) • v := by
    intro t
    rw [companionOutput_def, Fin.sum_univ_two]
    simp only [e₁, lam₁, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_last,
      Fin.val_castSucc, Fin.val_zero, Fin.val_one, ← smul_assoc, ← add_smul]
    congr 1; ring
  have hy₁_ne : ∀ t, companionOutput lam₁ e₁ t ≠ 0 := fun t ↦ by
    rw [hy₁_eq t]
    exact smul_ne_zero (mul_ne_zero (by norm_num) (Real.exp_pos _).ne') hv
  have hy₁_lim : Tendsto (companionOutput lam₁ e₁) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -3 * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    have hexp : Tendsto (fun t : ℝ ↦ 2 * Real.exp (-3 * t)) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp harg)
    have hlim : Tendsto (fun t : ℝ ↦ (2 * Real.exp (-3 * t)) • v) atTop (𝓝 0) := by
      simpa [zero_smul] using hexp.smul_const v
    exact hlim.congr fun t ↦ (hy₁_eq t).symm
  have hy₁_cont : ContinuousOn (companionOutput lam₁ e₁) (Ici 0) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).smul continuous_const).congr
      (fun t ↦ (hy₁_eq t).symm) |>.continuousOn
  let lam₂ : Fin 2 → ℝ := ![1, 0]
  have hnot_hurwitz : ¬ ((Matrix.companion 2 (Polynomial.monicFromCoeffs lam₂))ᵀ ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable := by
    intro h
    have hcp : aeval Complex.I (Polynomial.monicFromCoeffs lam₂) = 0 := by
      simp [lam₂, Polynomial.monicFromCoeffs_def, Fin.sum_univ_two]
    have hc : ((Matrix.companion 2 (Polynomial.monicFromCoeffs lam₂))ᵀ).IsHurwitzStable :=
      (Matrix.isHurwitzStable_kronecker_one_iff _).mp h
    have hi := ((Matrix.isHurwitzStable_transpose_companion_monicFromCoeffs_iff lam₂).mp hc)
      Complex.I hcp
    simp at hi
  let e₂ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) := fun k t ↦
    match k with
    | 0 => (Real.cos t) • v
    | 1 => (-Real.sin t) • v
    | 2 => (-Real.cos t) • v
  have he₂ : ∀ k : Fin 2, ∀ t ≥ (0 : ℝ), HasDerivAt (e₂ k.castSucc) (e₂ k.succ t) t := by
    intro k t _
    fin_cases k
    · exact (Real.hasDerivAt_cos t).smul_const v
    · exact (Real.hasDerivAt_sin t).neg.smul_const v
  have hy₂_zero : ∀ t, companionOutput lam₂ e₂ t = 0 := by
    intro t
    rw [companionOutput_def, Fin.sum_univ_two]
    simp only [e₂, lam₂, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.last,
      Fin.castSucc_zero, Fin.castSucc_one, ← smul_assoc, ← add_smul]
    simp
  have he₂_nlim : ¬ Tendsto (e₂ 0) atTop (𝓝 0) := by
    intro h
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp h (1 / 2) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_gt (T / (2 * Real.pi))
    have hge : T ≤ 2 * (n : ℝ) * Real.pi := by
      have := (div_lt_iff₀ Real.two_pi_pos).mp hn
      linarith [Real.two_pi_pos]
    have hball := hT (2 * (n : ℝ) * Real.pi) hge
    have hcos : Real.cos (2 * (n : ℝ) * Real.pi) = 1 := by
      rw [show 2 * (n : ℝ) * Real.pi = (n : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_nat_mul_two_pi n
    have hvnorm : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
    rw [dist_zero_right] at hball
    have he2_val : e₂ 0 (2 * (n : ℝ) * Real.pi) = v := by
      simp [e₂, hcos]
    rw [he2_val, hvnorm] at hball
    norm_num at hball
  exact ⟨⟨Polynomial.pos_of_hurwitz_monicFromCoeffs hroots₁,
      Matrix.isHurwitzStable_transpose_companion_kronecker_one hroots₁,
      e₁, he₁, hy₁_ne, hy₁_lim,
      tendsto_zero_of_companion_hurwitz_tendsto_zero hroots₁ he₁ hy₁_cont
        (tendsto_zero_iff_norm_tendsto_zero.mp hy₁_lim)⟩,
    ⟨hnot_hurwitz, e₂, he₂, hy₂_zero, he₂_nlim⟩⟩

end Witnesses

end ODE
