/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import PaperLib.Analysis.OrthogonalPolynomials.MomentProjection.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.MomentProjection.Hankel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Orthogonal Polynomial Projection Quantization (OPPQ) Matrices and QES Factorization

This module develops, unconditionally under standard Lean axioms, the Orthogonal Polynomial
Projection Quantization (OPPQ) moment-equation matrices `Polynomial.oppqMatrix` and determinants
`Polynomial.oppqDet`, the linear projection expansion `Polynomial.orthoProjCoeff_eq_sum_oppq`,
the exact quasi-exactly solvable (QES) quantization vanishing theorems
`Polynomial.oppqDet_eq_zero_of_orthoProjCoeff_eq_zero` and
`Polynomial.IsOrthonormalOn.qes_oppqDet_eq_zero_of_le`, and the polynomial-ring $2 \times 2$
OPPQ determinant divisibility and factorization theorems `Polynomial.dvd_oppqTwoByTwoDet_of_mod_eq`
and `Polynomial.oppqTwoByTwoDet_eq_mul`.

## Main definitions

* `Polynomial.oppqMatrix`, `Polynomial.oppqMatrix_def`, `Polynomial.oppqMatrix_apply`,
  `Polynomial.oppqDet`, `Polynomial.oppqDet_def`, `Polynomial.oppqDet_zero`: the
  $(m_s + 1) \times (m_s + 1)$ OPPQ moment-equation matrix and its determinant.
* `Polynomial.oppqTwoByTwoMatrix`, `Polynomial.oppqTwoByTwoMatrix_def`,
  `Polynomial.oppqTwoByTwoMatrix_apply`, `Polynomial.oppqTwoByTwoDet`,
  `Polynomial.oppqTwoByTwoDet_def`, `Polynomial.oppqTwoByTwoDet_eq`,
  `Polynomial.oppqTwoByTwoQuot`, `Polynomial.oppqTwoByTwoQuot_def`,
  `Polynomial.oppqTwoByTwoQuot_apply`: the $2 \times 2$ polynomial-ring OPPQ matrix, determinant,
  and QES quotient polynomial.

## Main results

* `Polynomial.orthoProjCoeff_eq_sum_oppq`: expansion of orthogonal projection coefficients in terms
  of the OPPQ moment matrix entries and seed moments $\mu_0(\ell)$.
* `Polynomial.oppqDet_eq_zero_of_orthoProjCoeff_eq_zero`,
  `Polynomial.IsOrthonormalOn.qes_oppqDet_eq_zero_of_le`: vanishing of `oppqDet Ξ M N m_s`
  for $N \ge d + 1$ in quasi-exactly solvable systems.
* `Polynomial.dvd_oppqTwoByTwoDet_of_mod_eq`, `Polynomial.oppqTwoByTwoDet_eq_mul`: divisibility
  and exact factorization $\det M^{(2)}_N = P_{\mathrm{QES}} \cdot Q_N$ over $\mathbb{R}[X]$.
* `Polynomial.oppqDet_qes_witness`, `Polynomial.not_oppqDet_eq_zero_witness`,
  `Polynomial.oppqTwoByTwoDet_factorization_witness`: concrete QES vanishing, non-vanishing, and
  polynomial factorization non-vacuity witnesses.

## References

* Carlos R. Handy, Daniel Vrinceanu, Rahul Gupta, *A Moments' Analysis of Quasi-Exactly Solvable
  Systems: A New Perspective on the Sextic Anharmonic and Bender-Dunne Potentials*,
  arXiv:1402.5868 (2014) (source licensed under CC BY 3.0).
-/

public section

open Finset MeasureTheory
open scoped Matrix Polynomial

namespace Polynomial

/-! ### Linear moment-equation OPPQ matrix and determinant -/

/-- The `(m_s + 1) × (m_s + 1)` OPPQ moment-equation matrix with `(η, ℓ)` entry
`∑ i ∈ Finset.range (N + η.val + 1), Ξ (N + η.val) i * M i ℓ`. -/
@[expose]
def oppqMatrix (Ξ M : ℕ → ℕ → ℝ) (N m_s : ℕ) : Matrix (Fin (m_s + 1)) (Fin (m_s + 1)) ℝ :=
  Matrix.of fun (η ℓ : Fin (m_s + 1)) ↦
    ∑ i ∈ Finset.range (N + η.val + 1), Ξ (N + η.val) i * M i ℓ

/-- Definitional unfolding of `Polynomial.oppqMatrix`. -/
theorem oppqMatrix_def (Ξ M : ℕ → ℕ → ℝ) (N m_s : ℕ) :
    oppqMatrix Ξ M N m_s =
      Matrix.of fun (η ℓ : Fin (m_s + 1)) ↦
        ∑ i ∈ Finset.range (N + η.val + 1), Ξ (N + η.val) i * M i ℓ :=
  rfl

/-- Pointwise entry formula for `Polynomial.oppqMatrix`. -/
@[simp, grind =]
theorem oppqMatrix_apply (Ξ M : ℕ → ℕ → ℝ) (N m_s : ℕ) (η ℓ : Fin (m_s + 1)) :
    oppqMatrix Ξ M N m_s η ℓ =
      ∑ i ∈ Finset.range (N + η.val + 1), Ξ (N + η.val) i * M i ℓ :=
  rfl

/-- The `(m_s + 1) × (m_s + 1)` OPPQ determinant `(oppqMatrix Ξ M N m_s).det`. -/
@[expose]
noncomputable def oppqDet (Ξ M : ℕ → ℕ → ℝ) (N m_s : ℕ) : ℝ :=
  (oppqMatrix Ξ M N m_s).det

/-- Definitional unfolding of `Polynomial.oppqDet`. -/
theorem oppqDet_def (Ξ M : ℕ → ℕ → ℝ) (N m_s : ℕ) :
    oppqDet Ξ M N m_s = (oppqMatrix Ξ M N m_s).det :=
  rfl

/-- Base-order (`m_s = 0`) OPPQ determinant formula. -/
@[simp, grind =]
theorem oppqDet_zero (Ξ M : ℕ → ℕ → ℝ) (N : ℕ) :
    oppqDet Ξ M N 0 = ∑ i ∈ Finset.range (N + 1), Ξ N i * M i 0 := by
  rw [oppqDet_def, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.det_isEmpty, mul_one, oppqMatrix_apply,
    add_zero]

/-! ### OPPQ projection expansion and exact QES quantization theorems -/

/-- Expansion of the orthogonal projection coefficient `orthoProjCoeff s P Ψ j` in terms of the
OPPQ moment-equation coefficients `Ξ j i * M i ℓ` and seed moments `μ₀ ℓ`. -/
theorem orthoProjCoeff_eq_sum_oppq {s : Set ℝ} {P : ℕ → ℝ[X]} {Ψ : ℝ → ℝ}
    {Ξ M : ℕ → ℕ → ℝ} {μ₀ : ℕ → ℝ} {j m_s : ℕ}
    (hdeg : (P j).natDegree ≤ j)
    (hΞ : ∀ i ≤ j, Ξ j i = (P j).coeff i)
    (hInt : ∀ i ≤ j, MeasureTheory.IntegrableOn (fun x ↦ x ^ i * Ψ x) s)
    (hMom : ∀ i ≤ j, ∫ x in s, x ^ i * Ψ x = ∑ ℓ ∈ Finset.range (m_s + 1), M i ℓ * μ₀ ℓ) :
    orthoProjCoeff s P Ψ j =
      ∑ ℓ ∈ Finset.range (m_s + 1), (∑ i ∈ Finset.range (j + 1), Ξ j i * M i ℓ) * μ₀ ℓ := by
  rw [orthoProjCoeff_eq_sum_coeff_mul_integral (fun i hi ↦ hInt i (hi.trans hdeg))]
  have hsub :
      ∑ i ∈ Finset.range ((P j).natDegree + 1), (P j).coeff i * ∫ x in s, x ^ i * Ψ x =
        ∑ i ∈ Finset.range (j + 1), (P j).coeff i * ∫ x in s, x ^ i * Ψ x := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun i _ hi_not ↦ ?_
    have hlt : (P j).natDegree < i := by
      rw [Finset.mem_range, not_lt] at hi_not
      omega
    rw [coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  rw [hsub]
  have hexp :
      ∑ i ∈ Finset.range (j + 1), (P j).coeff i * ∫ x in s, x ^ i * Ψ x =
        ∑ i ∈ Finset.range (j + 1),
          ∑ ℓ ∈ Finset.range (m_s + 1), (Ξ j i * M i ℓ) * μ₀ ℓ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← hΞ i hij, hMom i hij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_mul]

/-- Exact OPPQ quantization condition: if `μ₀` is nonzero on `{0, ..., m_s}` and the consecutive
orthogonal projection coefficients `orthoProjCoeff s P Ψ (N + η)` vanish for all `η ≤ m_s`, then
`oppqDet Ξ M N m_s = 0`. -/
theorem oppqDet_eq_zero_of_orthoProjCoeff_eq_zero {s : Set ℝ} {P : ℕ → ℝ[X]} {Ψ : ℝ → ℝ}
    {Ξ M : ℕ → ℕ → ℝ} {μ₀ : ℕ → ℝ} {N m_s : ℕ}
    (hμ : ∃ ℓ ≤ m_s, μ₀ ℓ ≠ 0)
    (hdeg : ∀ η ≤ m_s, (P (N + η)).natDegree ≤ N + η)
    (hΞ : ∀ η ≤ m_s, ∀ i ≤ N + η, Ξ (N + η) i = (P (N + η)).coeff i)
    (hInt : ∀ i ≤ N + m_s, MeasureTheory.IntegrableOn (fun x ↦ x ^ i * Ψ x) s)
    (hMom : ∀ i ≤ N + m_s, ∫ x in s, x ^ i * Ψ x = ∑ ℓ ∈ Finset.range (m_s + 1), M i ℓ * μ₀ ℓ)
    (hzero : ∀ η ≤ m_s, orthoProjCoeff s P Ψ (N + η) = 0) :
    oppqDet Ξ M N m_s = 0 := by
  obtain ⟨ℓ₀, hℓ₀_le, hℓ₀_ne⟩ := hμ
  let v : Fin (m_s + 1) → ℝ := fun ℓ ↦ μ₀ ℓ.val
  have hv : v ≠ 0 := by
    intro hv0
    have hval : v ⟨ℓ₀, Nat.lt_succ_of_le hℓ₀_le⟩ = 0 := congrFun hv0 _
    exact hℓ₀_ne hval
  have hmul : (oppqMatrix Ξ M N m_s) *ᵥ v = 0 := by
    ext η
    have hη : η.val ≤ m_s := Nat.le_of_lt_succ η.isLt
    simp only [Matrix.mulVec, dotProduct, oppqMatrix_apply, v, Pi.zero_apply]
    rw [Fin.sum_univ_eq_sum_range
      (fun ℓ ↦ (∑ i ∈ Finset.range (N + η.val + 1), Ξ (N + η.val) i * M i ℓ) * μ₀ ℓ)]
    have hproj := orthoProjCoeff_eq_sum_oppq (hdeg η.val hη) (hΞ η.val hη)
      (fun i hi ↦ hInt i (hi.trans (Nat.add_le_add_left hη N)))
      (fun i hi ↦ hMom i (hi.trans (Nat.add_le_add_left hη N)))
    rw [← hproj, hzero η.val hη]
  rw [oppqDet_def]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hmul⟩

/-- **Exact QES quantization theorem**: for an orthonormal polynomial system `IsOrthonormalOn s w P`
and a quasi-exactly solvable wave function `Ψ x = Q.eval x * w x` on `s` with `Q = 0` or
`Q.natDegree ≤ d`, the OPPQ determinant `oppqDet Ξ M N m_s` vanishes for every `N ≥ d + 1`. -/
theorem IsOrthonormalOn.qes_oppqDet_eq_zero_of_le {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]}
    (hO : IsOrthonormalOn s w P) {Ψ : ℝ → ℝ} {Q : ℝ[X]} {d : ℕ}
    {Ξ M : ℕ → ℕ → ℝ} {μ₀ : ℕ → ℝ} {m_s : ℕ}
    (hΨ : ∀ x ∈ s, Ψ x = Q.eval x * w x)
    (hQ : Q = 0 ∨ Q.natDegree ≤ d)
    (hΞ : ∀ j i, i ≤ j → Ξ j i = (P j).coeff i)
    (hμ : ∃ ℓ ≤ m_s, μ₀ ℓ ≠ 0)
    (hMom : ∀ i, MeasureTheory.IntegrableOn (fun x ↦ x ^ i * Ψ x) s ∧
      ∫ x in s, x ^ i * Ψ x = ∑ ℓ ∈ Finset.range (m_s + 1), M i ℓ * μ₀ ℓ) :
    ∀ N, d + 1 ≤ N → oppqDet Ξ M N m_s = 0 := by
  intro N hN
  refine oppqDet_eq_zero_of_orthoProjCoeff_eq_zero hμ
    (fun η _ ↦ (hO.natDegree (N + η)).le)
    (fun η _ i hi ↦ hΞ (N + η) i hi)
    (fun i _ ↦ (hMom i).1)
    (fun i _ ↦ (hMom i).2)
    (fun η _ ↦ hO.orthoProjCoeff_eq_zero_of_mul_weight hΨ hQ (by omega))

/-! ### Polynomial-ring 2 × 2 OPPQ determinant divisibility and factorization -/

/-- The `2 × 2` polynomial-ring OPPQ matrix over `ℝ[X]` with `(η, ℓ)` entry
`∑ i ∈ Finset.range (N + η.val + 1), C (Ξ (N + η.val) i) * M i ℓ`. -/
@[expose]
noncomputable def oppqTwoByTwoMatrix (Ξ : ℕ → ℕ → ℝ) (M : ℕ → Fin 2 → ℝ[X]) (N : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ[X] :=
  Matrix.of fun (η ℓ : Fin 2) ↦
    ∑ i ∈ Finset.range (N + η.val + 1), C (Ξ (N + η.val) i) * M i ℓ

/-- Definitional unfolding of `Polynomial.oppqTwoByTwoMatrix`. -/
theorem oppqTwoByTwoMatrix_def (Ξ : ℕ → ℕ → ℝ) (M : ℕ → Fin 2 → ℝ[X]) (N : ℕ) :
    oppqTwoByTwoMatrix Ξ M N =
      Matrix.of fun (η ℓ : Fin 2) ↦
        ∑ i ∈ Finset.range (N + η.val + 1), C (Ξ (N + η.val) i) * M i ℓ :=
  rfl

/-- Pointwise entry formula for `Polynomial.oppqTwoByTwoMatrix`. -/
@[simp, grind =]
theorem oppqTwoByTwoMatrix_apply (Ξ : ℕ → ℕ → ℝ) (M : ℕ → Fin 2 → ℝ[X]) (N : ℕ)
    (η ℓ : Fin 2) :
    oppqTwoByTwoMatrix Ξ M N η ℓ =
      ∑ i ∈ Finset.range (N + η.val + 1), C (Ξ (N + η.val) i) * M i ℓ :=
  rfl

/-- The `2 × 2` polynomial-ring OPPQ determinant `(oppqTwoByTwoMatrix Ξ M N).det`. -/
@[expose]
noncomputable def oppqTwoByTwoDet (Ξ : ℕ → ℕ → ℝ) (M : ℕ → Fin 2 → ℝ[X]) (N : ℕ) : ℝ[X] :=
  (oppqTwoByTwoMatrix Ξ M N).det

/-- Definitional unfolding of `Polynomial.oppqTwoByTwoDet`. -/
theorem oppqTwoByTwoDet_def (Ξ : ℕ → ℕ → ℝ) (M : ℕ → Fin 2 → ℝ[X]) (N : ℕ) :
    oppqTwoByTwoDet Ξ M N = (oppqTwoByTwoMatrix Ξ M N).det :=
  rfl

/-- Explicit `2 × 2` expansion of `Polynomial.oppqTwoByTwoDet`. -/
theorem oppqTwoByTwoDet_eq (Ξ : ℕ → ℕ → ℝ) (M : ℕ → Fin 2 → ℝ[X]) (N : ℕ) :
    oppqTwoByTwoDet Ξ M N =
      oppqTwoByTwoMatrix Ξ M N 0 0 * oppqTwoByTwoMatrix Ξ M N 1 1 -
        oppqTwoByTwoMatrix Ξ M N 0 1 * oppqTwoByTwoMatrix Ξ M N 1 0 := by
  rw [oppqTwoByTwoDet_def, Matrix.det_fin_two]

/-- The quotient polynomial `oppqTwoByTwoDet Ξ M N / P_QES` in `ℝ[X]`. -/
@[expose]
noncomputable def oppqTwoByTwoQuot (P_QES : ℝ[X]) (Ξ : ℕ → ℕ → ℝ) (M : ℕ → Fin 2 → ℝ[X])
    (N : ℕ) : ℝ[X] :=
  oppqTwoByTwoDet Ξ M N / P_QES

/-- Definitional unfolding of `Polynomial.oppqTwoByTwoQuot`. -/
theorem oppqTwoByTwoQuot_def (P_QES : ℝ[X]) (Ξ : ℕ → ℕ → ℝ) (M : ℕ → Fin 2 → ℝ[X]) (N : ℕ) :
    oppqTwoByTwoQuot P_QES Ξ M N = oppqTwoByTwoDet Ξ M N / P_QES :=
  rfl

/-- Application lemma for `Polynomial.oppqTwoByTwoQuot`. -/
@[simp, grind =]
theorem oppqTwoByTwoQuot_apply (P_QES : ℝ[X]) (Ξ : ℕ → ℕ → ℝ) (M : ℕ → Fin 2 → ℝ[X]) (N : ℕ) :
    oppqTwoByTwoQuot P_QES Ξ M N = oppqTwoByTwoDet Ξ M N / P_QES :=
  rfl

private lemma dvd_oppqTwoByTwo_row_comb {P_QES : ℝ[X]} {v_hat : ℕ → ℝ[X]}
    {M : ℕ → Fin 2 → ℝ[X]} {Ξ : ℕ → ℕ → ℝ} {n_star : ℕ}
    (hmod : ∀ i : ℕ, P_QES ∣ (v_hat i - (M i 0 + M i 1 * v_hat (n_star + 1))))
    (hsum : ∀ N : ℕ, n_star + 1 ≤ N → ∑ i ∈ Finset.range (N + 1), C (Ξ N i) * v_hat i = 0)
    {K : ℕ} (hK : n_star + 1 ≤ K) :
    P_QES ∣ (∑ i ∈ Finset.range (K + 1), C (Ξ K i) * M i 0) +
      (∑ i ∈ Finset.range (K + 1), C (Ξ K i) * M i 1) * v_hat (n_star + 1) := by
  have hdvd_sum :
      P_QES ∣ ∑ i ∈ Finset.range (K + 1),
        C (Ξ K i) * (v_hat i - (M i 0 + M i 1 * v_hat (n_star + 1))) :=
    Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hmod i) _
  have hcomb :
      ∑ i ∈ Finset.range (K + 1),
          C (Ξ K i) * (v_hat i - (M i 0 + M i 1 * v_hat (n_star + 1))) =
        -((∑ i ∈ Finset.range (K + 1), C (Ξ K i) * M i 0) +
          (∑ i ∈ Finset.range (K + 1), C (Ξ K i) * M i 1) * v_hat (n_star + 1)) := by
    calc
      ∑ i ∈ Finset.range (K + 1),
          C (Ξ K i) * (v_hat i - (M i 0 + M i 1 * v_hat (n_star + 1)))
          = ∑ i ∈ Finset.range (K + 1),
              (C (Ξ K i) * v_hat i -
                (C (Ξ K i) * M i 0 + (C (Ξ K i) * M i 1) * v_hat (n_star + 1))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = (∑ i ∈ Finset.range (K + 1), C (Ξ K i) * v_hat i) -
            ((∑ i ∈ Finset.range (K + 1), C (Ξ K i) * M i 0) +
              ∑ i ∈ Finset.range (K + 1), (C (Ξ K i) * M i 1) * v_hat (n_star + 1)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = -((∑ i ∈ Finset.range (K + 1), C (Ξ K i) * M i 0) +
            (∑ i ∈ Finset.range (K + 1), C (Ξ K i) * M i 1) * v_hat (n_star + 1)) := by
            rw [hsum K hK, zero_sub, Finset.sum_mul]
  rw [hcomb] at hdvd_sum
  exact dvd_neg.mp hdvd_sum

/-- **Polynomial-ring OPPQ determinant divisibility**: if the normalized moment polynomials
`v_hat i` satisfy the modular reduction `v_hat i ≡ M i 0 + M i 1 * v_hat (n_star + 1) (mod P_QES)`
and the linear projection annihilators `∑ i ∈ Finset.range (N + 1), C (Ξ N i) * v_hat i = 0`
for all `N ≥ n_star + 1`, then `P_QES` divides `oppqTwoByTwoDet Ξ M N` in `ℝ[X]` for all
`N ≥ n_star + 1`. -/
theorem dvd_oppqTwoByTwoDet_of_mod_eq {P_QES : ℝ[X]} {v_hat : ℕ → ℝ[X]}
    {M : ℕ → Fin 2 → ℝ[X]} {Ξ : ℕ → ℕ → ℝ} {n_star : ℕ}
    (hmod : ∀ i : ℕ, P_QES ∣ (v_hat i - (M i 0 + M i 1 * v_hat (n_star + 1))))
    (hsum : ∀ N : ℕ, n_star + 1 ≤ N → ∑ i ∈ Finset.range (N + 1), C (Ξ N i) * v_hat i = 0) :
    ∀ N : ℕ, n_star + 1 ≤ N → P_QES ∣ oppqTwoByTwoDet Ξ M N := by
  intro N hN
  have hr0 :
      P_QES ∣ oppqTwoByTwoMatrix Ξ M N 0 0 +
        oppqTwoByTwoMatrix Ξ M N 0 1 * v_hat (n_star + 1) := by
    simp only [oppqTwoByTwoMatrix_apply, Fin.val_zero, add_zero]
    exact dvd_oppqTwoByTwo_row_comb hmod hsum hN
  have hr1 :
      P_QES ∣ oppqTwoByTwoMatrix Ξ M N 1 0 +
        oppqTwoByTwoMatrix Ξ M N 1 1 * v_hat (n_star + 1) := by
    simp only [oppqTwoByTwoMatrix_apply, Fin.val_one]
    exact dvd_oppqTwoByTwo_row_comb hmod hsum (Nat.le_succ_of_le hN)
  have hdet :
      oppqTwoByTwoDet Ξ M N =
        (oppqTwoByTwoMatrix Ξ M N 0 0 + oppqTwoByTwoMatrix Ξ M N 0 1 * v_hat (n_star + 1)) *
          oppqTwoByTwoMatrix Ξ M N 1 1 -
        oppqTwoByTwoMatrix Ξ M N 0 1 *
          (oppqTwoByTwoMatrix Ξ M N 1 0 + oppqTwoByTwoMatrix Ξ M N 1 1 * v_hat (n_star + 1)) := by
    rw [oppqTwoByTwoDet_eq]
    ring
  rw [hdet]
  exact dvd_sub (dvd_mul_of_dvd_left hr0 _) (dvd_mul_of_dvd_right hr1 _)

/-- **Exact QES polynomial factorization**: under the hypotheses of `dvd_oppqTwoByTwoDet_of_mod_eq`,
for every `N ≥ n_star + 1`, the $2 \times 2$ OPPQ determinant factors as
`oppqTwoByTwoDet Ξ M N = P_QES * oppqTwoByTwoQuot P_QES Ξ M N`. -/
theorem oppqTwoByTwoDet_eq_mul {P_QES : ℝ[X]} {v_hat : ℕ → ℝ[X]}
    {M : ℕ → Fin 2 → ℝ[X]} {Ξ : ℕ → ℕ → ℝ} {n_star : ℕ}
    (hmod : ∀ i : ℕ, P_QES ∣ (v_hat i - (M i 0 + M i 1 * v_hat (n_star + 1))))
    (hsum : ∀ N : ℕ, n_star + 1 ≤ N → ∑ i ∈ Finset.range (N + 1), C (Ξ N i) * v_hat i = 0) :
    ∀ N : ℕ, n_star + 1 ≤ N →
      oppqTwoByTwoDet Ξ M N = P_QES * oppqTwoByTwoQuot P_QES Ξ M N := by
  intro N hN
  have hdvd : P_QES ∣ oppqTwoByTwoDet Ξ M N := dvd_oppqTwoByTwoDet_of_mod_eq hmod hsum N hN
  rw [oppqTwoByTwoQuot_def]
  by_cases hP : P_QES = 0
  · subst hP
    rw [zero_dvd_iff] at hdvd
    rw [hdvd, zero_mul]
  · exact (EuclideanDomain.mul_div_cancel' hP hdvd).symm

/-! ### Non-vacuity and sharpness witnesses -/

private lemma integral_Ioo_zero_one_pow_mul_one (i : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ i * (1 : ℝ) = 1 / ((i : ℝ) + 1) := by
  simp_rw [mul_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ (i + 1) * ((i : ℝ) + 1)⁻¹) (x ^ i) x := by
    intro x _
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    convert (hasDerivAt_pow (i + 1) x).mul_const ((i : ℝ) + 1)⁻¹ using 1
    push_cast
    field_simp [hi1]
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ i) volume 0 1 :=
    (continuous_pow i).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [one_pow, one_mul, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, zero_mul, sub_zero, one_div]

/-- Concrete QES quantization witness (`m_s = 1`, `d = 0`, `N ≥ 1`): for the normalized orthogonal
polynomials on `(0, 1)` with uniform weight `w = 1` and `Q = 1` (`d = 0`), the `2 × 2` OPPQ
determinant `oppqDet Ξ M N 1` vanishes for all `N ≥ 1`. -/
theorem oppqDet_qes_witness :
    let P : ℕ → ℝ[X] := orthonormalPoly
      (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))
      (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))
    let Ξ : ℕ → ℕ → ℝ := fun j i ↦ (P j).coeff i
    let M : ℕ → ℕ → ℝ := fun i ℓ ↦ if ℓ = 0 then 1 / ((i : ℝ) + 1) - 1 else 1
    ∀ N : ℕ, 1 ≤ N → oppqDet Ξ M N 1 = 0 := by
  intro P _Ξ M N hN
  have hO : IsOrthonormalOn (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) P :=
    isOrthonormalOn_Ioo_zero_one_const_one
  refine hO.qes_oppqDet_eq_zero_of_le (Ψ := fun _ ↦ (1 : ℝ)) (Q := (1 : ℝ[X])) (d := 0)
    (μ₀ := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ by simp only [eval_one, mul_one])
    (Or.inr (by simp only [natDegree_one, le_refl]))
    (fun _ _ _ ↦ rfl)
    ⟨0, Nat.zero_le 1, one_ne_zero⟩
    (fun i ↦ ?_) N hN
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ i * (1 : ℝ)) (Set.Icc 0 1) :=
      ((continuous_pow i).mul continuous_const).continuousOn
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · rw [integral_Ioo_zero_one_pow_mul_one i, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [M, ↓reduceIte, one_ne_zero]
    ring

/-- Concrete non-vanishing OPPQ determinant witness (`m_s = 1`, `N = 0 < d + 1`): for the same
orthonormal system and moment matrix as `oppqDet_qes_witness`, the `2 × 2` OPPQ determinant at
`N = 0` is strictly positive and hence nonzero. -/
theorem not_oppqDet_eq_zero_witness :
    let P : ℕ → ℝ[X] := orthonormalPoly
      (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))
      (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))
    let Ξ : ℕ → ℕ → ℝ := fun j i ↦ (P j).coeff i
    let M : ℕ → ℕ → ℝ := fun i ℓ ↦ if ℓ = 0 then 1 / ((i : ℝ) + 1) - 1 else 1
    oppqDet Ξ M 0 1 ≠ 0 := by
  intro P Ξ M
  have hO : IsOrthonormalOn (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) P :=
    isOrthonormalOn_Ioo_zero_one_const_one
  have hc0 : 0 < (P 0).coeff 0 := by
    have hlc := hO.leadingCoeff_pos 0
    rwa [leadingCoeff, hO.natDegree 0] at hlc
  have hc1 : 0 < (P 1).coeff 1 := by
    have hlc := hO.leadingCoeff_pos 1
    rwa [leadingCoeff, hO.natDegree 1] at hlc
  rw [oppqDet_def, Matrix.det_fin_two]
  simp only [oppqMatrix_apply, Fin.val_zero, Fin.val_one, add_zero, zero_add]
  have h00 : ∑ i ∈ Finset.range 1, Ξ 0 i * M i 0 = 0 := by
    rw [Finset.sum_range_one]
    simp only [M, ↓reduceIte, CharP.cast_eq_zero, zero_add, div_one, sub_self, mul_zero]
  have h01 : ∑ i ∈ Finset.range 1, Ξ 0 i * M i 1 = (P 0).coeff 0 := by
    rw [Finset.sum_range_one]
    simp only [Ξ, M, one_ne_zero, ↓reduceIte, mul_one]
  have h10 : ∑ i ∈ Finset.range 2, Ξ 1 i * M i 0 = -(1 / 2 : ℝ) * (P 1).coeff 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Ξ, M, ↓reduceIte, CharP.cast_eq_zero, zero_add, div_one, sub_self, mul_zero,
      Nat.cast_one]
    ring
  rw [h00, h01, h10]
  have hpos : 0 < 0 * (∑ i ∈ Finset.range 2, Ξ 1 i * M i 1) -
      (P 0).coeff 0 * (-(1 / 2 : ℝ) * (P 1).coeff 1) := by
    have hsimp : 0 * (∑ i ∈ Finset.range 2, Ξ 1 i * M i 1) -
        (P 0).coeff 0 * (-(1 / 2 : ℝ) * (P 1).coeff 1) =
        (1 / 2 : ℝ) * ((P 0).coeff 0 * (P 1).coeff 1) := by
      ring
    rw [hsimp]
    exact mul_pos (by norm_num) (mul_pos hc0 hc1)
  exact hpos.ne'

/-- Concrete $2 \times 2$ polynomial-ring OPPQ determinant factorization witness: for
`P_QES = X - 2`, `oppqTwoByTwoDet Ξ M 1` is divisible by `P_QES`, factors as
`P_QES * oppqTwoByTwoQuot P_QES Ξ M 1`, and equals the nonzero quadratic `2 * (X - 2) ^ 2`. -/
theorem oppqTwoByTwoDet_factorization_witness :
    let P_QES : ℝ[X] := X - 2
    let M : ℕ → Fin 2 → ℝ[X] := fun i ℓ ↦
      if i = 0 then (if ℓ = 0 then X - 2 else -1)
      else if i = 1 then (if ℓ = 0 then 0 else 1)
      else if i = 2 then (if ℓ = 0 then 0 else 2 * (X - 2) - 2)
      else 0
    let Ξ : ℕ → ℕ → ℝ := fun N i ↦
      if N = 1 then (if i = 0 then 1 else if i = 1 then 1 else 0)
      else (if i = 1 then 2 else if i = 2 then 1 else 0)
    P_QES ∣ oppqTwoByTwoDet Ξ M 1 ∧
      oppqTwoByTwoDet Ξ M 1 = P_QES * oppqTwoByTwoQuot P_QES Ξ M 1 ∧
      oppqTwoByTwoDet Ξ M 1 = 2 * (X - 2) ^ 2 ∧
      oppqTwoByTwoDet Ξ M 1 ≠ 0 := by
  intro P_QES M Ξ
  let v_hat : ℕ → ℝ[X] := fun i ↦
    if i = 0 then X + 1
    else if i = 1 then -(X + 1)
    else if i = 2 then 2 * (X + 1)
    else 0
  have hmod : ∀ i : ℕ, P_QES ∣ (v_hat i - (M i 0 + M i 1 * v_hat (0 + 1))) := by
    intro i
    rcases i with _ | _ | _ | k
    · refine ⟨-1, ?_⟩
      simp only [v_hat, M, P_QES, zero_add, ↓reduceIte, one_ne_zero]
      ring
    · refine ⟨0, ?_⟩
      simp only [v_hat, M, P_QES, zero_add, ↓reduceIte, one_ne_zero]
      ring
    · refine ⟨2 * (X + 1), ?_⟩
      simp only [v_hat, M, P_QES, zero_add, ↓reduceIte, Nat.reduceEqDiff, one_ne_zero]
      ring
    · refine ⟨0, ?_⟩
      simp only [v_hat, M, P_QES, zero_add, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.reduceEqDiff]
      ring
  have hsum : ∀ N : ℕ, 0 + 1 ≤ N → ∑ i ∈ Finset.range (N + 1), C (Ξ N i) * v_hat i = 0 := by
    intro N hN
    rcases eq_or_lt_of_le hN with rfl | hN_gt
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Ξ, v_hat, zero_add, ↓reduceIte, map_one, one_ne_zero]
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
      have hsub :
          ∑ i ∈ Finset.range (k + 2 + 1), C (Ξ (k + 2) i) * v_hat i =
            ∑ i ∈ Finset.range 3, C (Ξ (k + 2) i) * v_hat i := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi_not ↦ ?_).symm
        have hi3 : 3 ≤ i := by
          rw [Finset.mem_range, not_lt] at hi_not
          exact hi_not
        have h1 : i ≠ 1 := by omega
        have h2 : i ≠ 2 := by omega
        have hk2 : k + 2 ≠ 1 := by omega
        simp only [Ξ, hk2, ↓reduceIte, h1, h2, map_zero, zero_mul]
      rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hk2 : k + 2 ≠ 1 := by omega
      simp only [Ξ, v_hat, hk2, ↓reduceIte, zero_ne_one, Nat.reduceEqDiff, map_zero, zero_mul,
        one_ne_zero, map_ofNat, map_one]
      ring
  have hdvd := dvd_oppqTwoByTwoDet_of_mod_eq hmod hsum 1 le_rfl
  have hmul := oppqTwoByTwoDet_eq_mul hmod hsum 1 le_rfl
  have hdet_eq : oppqTwoByTwoDet Ξ M 1 = 2 * (X - 2) ^ 2 := by
    rw [oppqTwoByTwoDet_eq]
    simp only [oppqTwoByTwoMatrix_apply, Fin.val_zero, Fin.val_one, add_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Ξ, M, ↓reduceIte, one_ne_zero,
      map_one, Nat.reduceEqDiff, zero_ne_one, map_zero, zero_mul, map_ofNat]
    ring
  have hdet_ne : oppqTwoByTwoDet Ξ M 1 ≠ 0 := by
    rw [hdet_eq]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (X_sub_C_ne_zero 2))
  exact ⟨hdvd, hmul, hdet_eq, hdet_ne⟩

end Polynomial

end
