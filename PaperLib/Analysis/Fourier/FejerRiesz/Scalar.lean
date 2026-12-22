module

public import PaperLib.Analysis.Fourier.FejerRiesz.LaurentToeplitz

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Classical Outer Complex Fejér–Riesz Factorization and Hardy Range Density

This module establishes the classical complex Fejér–Riesz spectral factorization theorem with
uniqueness under outer normalization (Szegő, *Orthogonal Polynomials*), its bounded-degree and
Toeplitz-positivity corollaries, the range-density theorem for Toeplitz operators of analytic
polynomials without zeros in the open unit disc on both `ℓ²(ℕ, ℂ)` and boundary `HardySpace`, and
the unilateral-shift counterexample demonstrating sharpness of the disc nonvanishing condition.

## Main declarations

- `PaperLib.LaurentPolynomial.laurentNatDegree`,
  `PaperLib.LaurentPolynomial.laurentNatDegree_le_iff`,
  `PaperLib.LaurentPolynomial.coeff_laurentNatDegree_ne_zero_of_isSelfAdjoint`: the symmetric
  Laurent degree $\max_{p_k \ne 0} |k|$ of a complex Laurent polynomial and nonvanishing of its
  extreme modes $\pm d$ when $p$ is nonzero and self-adjoint.
- `PaperLib.Polynomial.IsOuterFejerFactor`, `PaperLib.Polynomial.isOuterFejerFactor_iff`,
  `PaperLib.Polynomial.isOuterFejerFactor_iff_pos_eval_zero`: outer Fejér–Riesz normalization
  predicate ($q(z) \ne 0$ for $\|z\| < 1$ and $q(0) \in (0, \infty)$).
- `PaperLib.LaurentPolynomial.existsUnique_outer_fejerRiesz`,
  `PaperLib.LaurentPolynomial.existsUnique_isOuterFejerFactor`: existence and uniqueness of the
  outer analytic polynomial factor $q \in \mathbb{C}[X]$ of exact degree
  $d = \mathrm{laurentNatDegree}(p)$ satisfying $\overline{q}\,q = p$.
- `PaperLib.LaurentPolynomial.exists_outer_fejerRiesz_of_coeff_eq_zero`,
  `PaperLib.LaurentPolynomial.exists_toLaurent_star_mul_self`,
  `PaperLib.LaurentPolynomial.laurentNatDegree_star_toLaurent_mul_self_le`,
  `PaperLib.LaurentPolynomial.exists_outer_unitCircle_zero_factorization`,
  `PaperLib.LaurentPolynomial.scalar_fejerRiesz_tfae`: bounded-degree spectral factorization on
  $[-n, n]$, unit-circle zero factorization into sine powers times a closed-disc-nonvanishing
  outer factor, and the four-way equivalence (`List.TFAE`) between unit-circle nonnegativity,
  bilateral Laurent positivity, Toeplitz positivity, and Hermitian-square factorization
  $\overline{q}\,q = p$.
- `PaperLib.LaurentPolynomial.scalarToeplitzSeqOp_toLaurent_mul`,
  `PaperLib.LaurentPolynomial.coe_toeplitz_toLaurent_apply`,
  `PaperLib.LaurentPolynomial.range_toeplitz_toLaurent_eq`,
  `PaperLib.LaurentPolynomial.denseRange_scalarToeplitzSeqOp_of_eval_ne_zero`,
  `PaperLib.LaurentPolynomial.denseRange_toeplitz_of_eval_ne_zero`: dense range of $T_q$ on
  `ℓ²(ℕ, ℂ)` and `TauCeti.HardySpace` for any polynomial $q \in \mathbb{C}[X]$ nonvanishing on
  $\|z\| < 1$, plus explicit identification $\mathrm{Ran}\,T_q = q H^2(\mathbb{T})$.
- `PaperLib.LaurentPolynomial.star_toLaurent_X_mul_self`,
  `PaperLib.LaurentPolynomial.not_denseRange_scalarToeplitzSeqOp_X`,
  `PaperLib.LaurentPolynomial.not_denseRange_toeplitz_X`: sharpness of disc nonvanishing via
  $q(X) = X$.

## References

* Yurii Savchuk, Konrad Schmüdgen, *A noncommutative version of the Fejér-Riesz theorem*,
  arXiv:0908.3805 (2009) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped PaperLib.AddGroupStarAlgebra ComplexOrder ENNReal InnerProduct InnerProductSpace
  LaurentPolynomial Polynomial

/-! ### 1. Symmetric Laurent Degree and Outer Factor Normalization -/

namespace PaperLib.LaurentPolynomial

open _root_.LaurentPolynomial

/-- The symmetric Laurent degree $\max \{|k| : p_k \ne 0\} \in \mathbb{N}$ of a complex Laurent
polynomial `p : ℂ[T;T⁻¹]` (`0` when `p = 0` or `p` is constant). -/
@[expose]
def laurentNatDegree (p : ℂ[T;T⁻¹]) : ℕ :=
  p.coeff.support.sup Int.natAbs

/-- Definitional formula for `PaperLib.LaurentPolynomial.laurentNatDegree`. -/
theorem laurentNatDegree_def (p : ℂ[T;T⁻¹]) :
    laurentNatDegree p = p.coeff.support.sup Int.natAbs :=
  (rfl)

@[simp, grind =]
theorem laurentNatDegree_zero : laurentNatDegree (0 : ℂ[T;T⁻¹]) = 0 := by
  simp [laurentNatDegree_def]

/-- Every mode `k` with `laurentNatDegree p < k.natAbs` has vanishing coefficient. -/
theorem coeff_eq_zero_of_laurentNatDegree_lt {p : ℂ[T;T⁻¹]} {k : ℤ}
    (hk : laurentNatDegree p < k.natAbs) : p.coeff k = 0 := by
  by_contra hne
  exact not_le_of_gt hk (Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr hne))

/-- Every mode `k` with `(laurentNatDegree p : ℤ) < |k|` has vanishing coefficient. -/
theorem coeff_eq_zero_of_laurentNatDegree_lt_abs {p : ℂ[T;T⁻¹]} {k : ℤ}
    (hk : (laurentNatDegree p : ℤ) < |k|) : p.coeff k = 0 := by
  rw [← Int.natCast_natAbs] at hk
  exact coeff_eq_zero_of_laurentNatDegree_lt (Nat.cast_lt.mp hk)

/-- `laurentNatDegree p ≤ n` holds if and only if `p.coeff k = 0` whenever `n < k.natAbs`. -/
theorem laurentNatDegree_le_iff {p : ℂ[T;T⁻¹]} {n : ℕ} :
    laurentNatDegree p ≤ n ↔ ∀ k : ℤ, n < k.natAbs → p.coeff k = 0 := by
  rw [laurentNatDegree_def, Finset.sup_le_iff]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · by_contra hne
    exact not_le_of_gt hk (h k (Finsupp.mem_support_iff.mpr hne))
  · by_contra hgt
    exact (Finsupp.mem_support_iff.mp hk) (h k (lt_of_not_ge hgt))

/-- `laurentNatDegree p ≤ n` holds if and only if `p.coeff k = 0` whenever `(n : ℤ) < |k|`. -/
theorem laurentNatDegree_le_iff_abs {p : ℂ[T;T⁻¹]} {n : ℕ} :
    laurentNatDegree p ≤ n ↔ ∀ k : ℤ, (n : ℤ) < |k| → p.coeff k = 0 := by
  rw [laurentNatDegree_le_iff]
  refine forall_congr' fun k ↦ ?_
  rw [← Int.natCast_natAbs, Nat.cast_lt]

/-- For a nonzero self-adjoint Laurent polynomial `p`, the top positive coefficient
`p.coeff (laurentNatDegree p : ℤ)` is nonzero. -/
theorem coeff_laurentNatDegree_ne_zero_of_isSelfAdjoint {p : ℂ[T;T⁻¹]}
    (hp0 : p ≠ 0) (hsa : IsSelfAdjoint p) :
    p.coeff (laurentNatDegree p : ℤ) ≠ 0 := by
  have hcoeff_ne : p.coeff ≠ 0 :=
    fun h ↦ hp0 (_root_.LaurentPolynomial.ext fun k ↦ by rw [h]; rfl)
  obtain ⟨k, hk_mem, hk_sup⟩ :=
    Finset.exists_mem_eq_sup p.coeff.support (Finsupp.support_nonempty_iff.mpr hcoeff_ne)
      Int.natAbs
  have hk_ne : p.coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk_mem
  rw [← laurentNatDegree_def] at hk_sup
  rcases Int.natAbs_eq k with hpos | hneg
  · rw [hk_sup.symm] at hpos
    rwa [← hpos]
  · rw [hk_sup.symm] at hneg
    have hstar : p.coeff (laurentNatDegree p : ℤ) = star (p.coeff k) := by
      calc
        p.coeff (laurentNatDegree p : ℤ) = (star p).coeff (laurentNatDegree p : ℤ) := by
          rw [hsa.star_eq]
        _ = star (p.coeff (-(laurentNatDegree p : ℤ))) := coeff_star p _
        _ = star (p.coeff k) := by rw [← hneg]
    rw [hstar]
    exact star_ne_zero.mpr hk_ne

/-- For a nonzero self-adjoint Laurent polynomial `p`, the bottom negative coefficient
`p.coeff (-(laurentNatDegree p : ℤ))` is nonzero. -/
theorem coeff_neg_laurentNatDegree_ne_zero_of_isSelfAdjoint {p : ℂ[T;T⁻¹]}
    (hp0 : p ≠ 0) (hsa : IsSelfAdjoint p) :
    p.coeff (-(laurentNatDegree p : ℤ)) ≠ 0 := by
  have htop := coeff_laurentNatDegree_ne_zero_of_isSelfAdjoint hp0 hsa
  have hstar :
      p.coeff (-(laurentNatDegree p : ℤ)) = star (p.coeff (laurentNatDegree p : ℤ)) := by
    calc
      p.coeff (-(laurentNatDegree p : ℤ)) = (star p).coeff (-(laurentNatDegree p : ℤ)) := by
        rw [hsa.star_eq]
      _ = star (p.coeff (laurentNatDegree p : ℤ)) := by rw [coeff_star, neg_neg]
  rw [hstar]
  exact star_ne_zero.mpr htop

end PaperLib.LaurentPolynomial

namespace PaperLib.Polynomial

/-- Outer normalization predicate for complex Fejér–Riesz spectral factors: `q` has no zeros in
the open unit disc `{z : ℂ | ‖z‖ < 1}` and takes a strictly positive real value at the origin. -/
@[expose]
def IsOuterFejerFactor (q : ℂ[X]) : Prop :=
  (∀ z : ℂ, ‖z‖ < 1 → q.eval z ≠ 0) ∧ (q.eval 0).im = 0 ∧ 0 < (q.eval 0).re

/-- Definitional formula for `PaperLib.Polynomial.IsOuterFejerFactor`. -/
theorem isOuterFejerFactor_def (q : ℂ[X]) :
    IsOuterFejerFactor q =
      ((∀ z : ℂ, ‖z‖ < 1 → q.eval z ≠ 0) ∧ (q.eval 0).im = 0 ∧ 0 < (q.eval 0).re) :=
  (rfl)

@[grind =]
theorem isOuterFejerFactor_iff (q : ℂ[X]) :
    IsOuterFejerFactor q ↔
      (∀ z : ℂ, ‖z‖ < 1 → q.eval z ≠ 0) ∧ (q.eval 0).im = 0 ∧ 0 < (q.eval 0).re :=
  (Iff.rfl)

/-- Under `ComplexOrder`, `IsOuterFejerFactor q` is equivalent to nonvanishing on `‖z‖ < 1`
together with `0 < q.eval 0`. -/
theorem isOuterFejerFactor_iff_pos_eval_zero (q : ℂ[X]) :
    IsOuterFejerFactor q ↔ (∀ z : ℂ, ‖z‖ < 1 → q.eval z ≠ 0) ∧ 0 < q.eval 0 := by
  rw [isOuterFejerFactor_iff, Complex.pos_iff]
  tauto

end PaperLib.Polynomial

/-! ### 2. Conjugate-Reversed Polynomials and Classical Outer Fejér–Riesz Factorization -/

namespace PaperLib.LaurentPolynomial

open _root_.LaurentPolynomial

section FejerRieszProofHelpers

private def conjRev (d : ℕ) (q : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1),
    _root_.Polynomial.C (star (q.coeff (d - k))) * _root_.Polynomial.X ^ k

private lemma coeff_conjRev_le {d k : ℕ} (hk : k ≤ d) (q : ℂ[X]) :
    (conjRev d q).coeff k = star (q.coeff (d - k)) := by
  rw [conjRev, _root_.Polynomial.finsetSum_coeff]
  simp only [_root_.Polynomial.coeff_C_mul, _root_.Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single k
    (fun j _ hjk ↦ by simp [Ne.symm hjk])
    (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot)]
  simp

private lemma coeff_conjRev_gt {d k : ℕ} (hk : d < k) (q : ℂ[X]) :
    (conjRev d q).coeff k = 0 := by
  rw [conjRev, _root_.Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp [_root_.Polynomial.coeff_C_mul, _root_.Polynomial.coeff_X_pow, show k ≠ j by omega]

private lemma toLaurent_conjRev {d : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ d) :
    (conjRev d q).toLaurent = T (d : ℤ) * star q.toLaurent := by
  ext m
  rw [T_mul, coeff_mul_T, coeff_star]
  by_cases hm0 : 0 ≤ m
  · lift m to ℕ using hm0
    rw [coeff_toLaurent_natCast]
    by_cases hmd : m ≤ d
    · have hsub : -((m : ℤ) - (d : ℤ)) = ((d - m : ℕ) : ℤ) := by omega
      rw [coeff_conjRev_le hmd, hsub, coeff_toLaurent_natCast]
    · have hlt : -((m : ℤ) - (d : ℤ)) < 0 := by omega
      rw [coeff_conjRev_gt (not_le.mp hmd), coeff_toLaurent_eq_zero_of_neg _ hlt, star_zero]
  · have hm_neg : m < 0 := lt_of_not_ge hm0
    rw [coeff_toLaurent_eq_zero_of_neg _ hm_neg]
    have hpos : 0 ≤ -((m : ℤ) - (d : ℤ)) := by omega
    set r : ℕ := (-((m : ℤ) - (d : ℤ))).toNat
    have hr_eq : -((m : ℤ) - (d : ℤ)) = (r : ℤ) := (Int.toNat_of_nonneg hpos).symm
    have hr_gt : d < r := by omega
    rw [hr_eq, coeff_toLaurent_natCast,
      _root_.Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hr_gt), star_zero]

private lemma conjRev_mul {a b : ℕ} {P Q : ℂ[X]}
    (hP : P.natDegree ≤ a) (hQ : Q.natDegree ≤ b) :
    conjRev (a + b) (P * Q) = conjRev a P * conjRev b Q := by
  apply _root_.Polynomial.toLaurent_injective
  rw [map_mul, toLaurent_conjRev (_root_.Polynomial.natDegree_mul_le.trans (add_le_add hP hQ)),
    toLaurent_conjRev hP, toLaurent_conjRev hQ, map_mul, star_mul, Nat.cast_add, T_add]
  ring

private lemma eval_conjRev_ne_zero {d : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ d)
    {z : ℂ} (hz : z ≠ 0) :
    (conjRev d q).eval z = z ^ d * star (q.eval (star z)⁻¹) := by
  have hlhs : (conjRev d q).eval z =
      ∑ j ∈ Finset.range (d + 1), star (q.coeff j) * z ^ (d - j) := by
    rw [_root_.Polynomial.eval_eq_sum_range' (lt_of_le_of_lt
      (_root_.Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_conjRev_gt hk q)
      (Nat.lt_succ_self d)), ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : d + 1 - 1 - j = d - j := by omega
    rw [hsub, coeff_conjRev_le (Nat.sub_le d j) q, Nat.sub_sub_self hjd]
  have hrhs : z ^ d * star (q.eval (star z)⁻¹) =
      ∑ j ∈ Finset.range (d + 1), star (q.coeff j) * z ^ (d - j) := by
    rw [_root_.Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq), star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [star_mul', star_pow, star_inv₀, star_star, inv_pow,
      show z ^ d * (star (q.coeff j) * (z ^ j)⁻¹) = star (q.coeff j) * (z ^ d * (z ^ j)⁻¹) by
        ring,
      ← pow_sub₀ z hz hjd]
  exact hlhs.trans hrhs.symm

private def shiftLaurentToPoly (d : ℕ) (p : ℂ[T;T⁻¹]) : ℂ[X] :=
  ∑ j ∈ Finset.range (2 * d + 1),
    _root_.Polynomial.C (p.coeff ((j : ℤ) - (d : ℤ))) * _root_.Polynomial.X ^ j

private lemma coeff_shiftLaurentToPoly_le {d j : ℕ} (hj : j ≤ 2 * d) (p : ℂ[T;T⁻¹]) :
    (shiftLaurentToPoly d p).coeff j = p.coeff ((j : ℤ) - (d : ℤ)) := by
  rw [shiftLaurentToPoly, _root_.Polynomial.finsetSum_coeff]
  simp only [_root_.Polynomial.coeff_C_mul, _root_.Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single j
    (fun k _ hkj ↦ by simp [Ne.symm hkj])
    (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot)]
  simp

private lemma coeff_shiftLaurentToPoly_gt {d j : ℕ} (hj : 2 * d < j) (p : ℂ[T;T⁻¹]) :
    (shiftLaurentToPoly d p).coeff j = 0 := by
  rw [shiftLaurentToPoly, _root_.Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkd : k ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [_root_.Polynomial.coeff_C_mul, _root_.Polynomial.coeff_X_pow, show j ≠ k by omega]

private lemma toLaurent_shiftLaurentToPoly {d : ℕ} {p : ℂ[T;T⁻¹]}
    (hp : laurentNatDegree p ≤ d) :
    (shiftLaurentToPoly d p).toLaurent = T (d : ℤ) * p := by
  ext m
  rw [T_mul, coeff_mul_T]
  by_cases hm0 : 0 ≤ m
  · lift m to ℕ using hm0
    rw [coeff_toLaurent_natCast]
    by_cases hmd : m ≤ 2 * d
    · exact coeff_shiftLaurentToPoly_le hmd p
    · rw [coeff_shiftLaurentToPoly_gt (not_le.mp hmd)]
      exact (laurentNatDegree_le_iff.mp hp _ (by omega)).symm
  · rw [coeff_toLaurent_eq_zero_of_neg _ (lt_of_not_ge hm0)]
    exact (laurentNatDegree_le_iff.mp hp _ (by omega)).symm

private lemma eval_shiftLaurentToPoly_ne_zero {d : ℕ} {p : ℂ[T;T⁻¹]}
    (hp : laurentNatDegree p ≤ d) {z : ℂ} (hz : z ≠ 0) :
    (shiftLaurentToPoly d p).eval z = z ^ d * unitCircleEval p z := by
  rw [← unitCircleEval_toLaurent, toLaurent_shiftLaurentToPoly hp, unitCircleEval_mul hz,
    unitCircleEval_T, zpow_natCast, smul_eq_mul, mul_one]

private lemma conjRev_shiftLaurentToPoly {d : ℕ} {p : ℂ[T;T⁻¹]}
    (hp : laurentNatDegree p ≤ d) (hsa : IsSelfAdjoint p) :
    conjRev (2 * d) (shiftLaurentToPoly d p) = shiftLaurentToPoly d p := by
  have hdeg : (shiftLaurentToPoly d p).natDegree ≤ 2 * d :=
    _root_.Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦
      coeff_shiftLaurentToPoly_gt hj p
  apply _root_.Polynomial.toLaurent_injective
  rw [toLaurent_conjRev hdeg, toLaurent_shiftLaurentToPoly hp, star_mul, star_T, hsa.star_eq,
    ← mul_assoc, mul_right_comm (T ((2 * d : ℕ) : ℤ)) p, ← T_add]
  have hexp : ((2 * d : ℕ) : ℤ) + -(d : ℤ) = (d : ℤ) := by omega
  rw [hexp]

private lemma dvd_sq_of_eval_and_deriv_eq_zero {P : ℂ[X]} {r : ℂ}
    (h0 : P.eval r = 0) (h1 : P.derivative.eval r = 0) :
    (_root_.Polynomial.X - _root_.Polynomial.C r) ^ 2 ∣ P := by
  obtain ⟨Q, hQ⟩ := _root_.Polynomial.dvd_iff_isRoot.mpr h0
  have hd : P.derivative = Q + (_root_.Polynomial.X - _root_.Polynomial.C r) * Q.derivative := by
    rw [hQ, _root_.Polynomial.derivative_mul, _root_.Polynomial.derivative_sub,
      _root_.Polynomial.derivative_X, _root_.Polynomial.derivative_C, sub_zero, one_mul]
  have hQr : Q.eval r = 0 := by simpa [h1] using (congrArg (_root_.Polynomial.eval r) hd).symm
  obtain ⟨S, hS⟩ := _root_.Polynomial.dvd_iff_isRoot.mpr hQr
  exact ⟨S, by rw [hQ, hS]; ring⟩

private lemma deriv_shiftLaurentToPoly_eq_zero_of_norm_eq_one {d : ℕ} {p : ℂ[T;T⁻¹]}
    (hp : laurentNatDegree p ≤ d)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → (unitCircleEval p z).im = 0 ∧ 0 ≤ (unitCircleEval p z).re)
    {α : ℂ} (hα : ‖α‖ = 1) (hroot : (shiftLaurentToPoly d p).eval α = 0) :
    (shiftLaurentToPoly d p).derivative.eval α = 0 := by
  set R : ℂ[X] := shiftLaurentToPoly d p
  let θ₀ : ℝ := α.arg
  have hα_exp : Complex.exp (θ₀ * Complex.I) = α := by
    simpa [θ₀, hα] using Complex.norm_mul_exp_arg_mul_I α
  have hα0 : α ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hα)
  let g : ℝ → ℂ := fun θ ↦
    Complex.exp (-(d : ℂ) * θ * Complex.I) * R.eval (Complex.exp (θ * Complex.I))
  let f : ℝ → ℝ := fun θ ↦ (g θ).re
  have hg_eq : ∀ θ : ℝ, g θ = unitCircleEval p (Complex.exp (θ * Complex.I)) := fun θ ↦ by
    dsimp only [g]
    rw [eval_shiftLaurentToPoly_ne_zero hp (Complex.exp_ne_zero _),
      ← Complex.exp_natCast_mul d (θ * Complex.I), ← mul_assoc, ← Complex.exp_add]
    have hsum : -(d : ℂ) * θ * Complex.I + (d : ℂ) * (θ * Complex.I) = 0 := by ring
    rw [hsum, Complex.exp_zero, one_mul]
  have hg_real : ∀ θ : ℝ, g θ = (f θ : ℂ) := fun θ ↦ by
    have hnorm : ‖Complex.exp (θ * Complex.I)‖ = 1 := by simp
    refine Complex.ext_iff.mpr ⟨rfl, ?_⟩
    rw [Complex.ofReal_im, hg_eq θ, (hpos _ hnorm).1]
  have hf_min : IsLocalMin f θ₀ := Filter.Eventually.of_forall fun θ ↦ by
    have hnorm : ‖Complex.exp (θ * Complex.I)‖ = 1 := by simp
    have hf0 : f θ₀ = 0 := by simp [f, g, hα_exp, hroot]
    change f θ₀ ≤ f θ
    rw [hf0]
    dsimp only [f]
    rw [hg_eq θ]
    exact (hpos _ hnorm).2
  have hf_deriv0 : deriv f θ₀ = 0 := hf_min.deriv_eq_zero
  have hofR : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ)) 1 θ₀ := by
    simpa using (hasDerivAt_id θ₀).ofReal_comp
  let h1' : ℂ := (-(d : ℂ) * Complex.I) * Complex.exp (-(d : ℂ) * θ₀ * Complex.I)
  let h2' : ℂ := R.derivative.eval α * (Complex.I * α)
  have hg_hd :
      HasDerivAt g (h1' * R.eval α + Complex.exp (-(d : ℂ) * θ₀ * Complex.I) * h2') θ₀ := by
    have hd1 : HasDerivAt (fun θ : ℝ ↦ Complex.exp (-(d : ℂ) * (θ : ℂ) * Complex.I)) h1' θ₀ := by
      convert ((hofR.const_mul (-(d : ℂ))).mul_const Complex.I).cexp using 1
      ring
    have hexp : HasDerivAt (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((θ₀ : ℂ) * Complex.I)) θ₀ := by
      convert (hofR.mul_const Complex.I).cexp using 1
      ring
    have hd2 : HasDerivAt (fun θ : ℝ ↦ R.eval (Complex.exp ((θ : ℂ) * Complex.I))) h2' θ₀ := by
      have hscomp :=
        (_root_.Polynomial.hasDerivAt R (Complex.exp ((θ₀ : ℂ) * Complex.I))).scomp θ₀ hexp
      have hval :
          (Complex.I * Complex.exp ((θ₀ : ℂ) * Complex.I)) •
              R.derivative.eval (Complex.exp ((θ₀ : ℂ) * Complex.I)) = h2' := by
        dsimp only [h2']
        rw [hα_exp, smul_eq_mul, mul_comm]
      exact hval ▸ hscomp
    convert hd1.mul hd2 using 2
    rw [hα_exp]
  have hf_hd : HasDerivAt f 0 θ₀ := by
    rw [← hf_deriv0]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ₀ hg_hd).differentiableAt.hasDerivAt
  have hg_hd0 : HasDerivAt g 0 θ₀ := by
    convert hf_hd.ofReal_comp using 1
    ext θ
    exact hg_real θ
  have huniq := hg_hd.unique hg_hd0
  rw [hroot, mul_zero, zero_add] at huniq
  have hmul0 : R.derivative.eval α *
      (Complex.exp (-(d : ℂ) * θ₀ * Complex.I) * (Complex.I * α)) = 0 := by
    calc
      _ = Complex.exp (-(d : ℂ) * θ₀ * Complex.I) * h2' := by dsimp [h2']; ring
      _ = 0 := huniq
  exact (mul_eq_zero.mp hmul0).resolve_right
    (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero Complex.I_ne_zero hα0))

private lemma exists_root_pair_shiftLaurentToPoly {d : ℕ} (hd_pos : 0 < d) {p : ℂ[T;T⁻¹]}
    (hp0 : p ≠ 0) (hd : laurentNatDegree p = d)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → (unitCircleEval p z).im = 0 ∧ 0 ≤ (unitCircleEval p z).re) :
    (shiftLaurentToPoly d p).natDegree = 2 * d ∧
      ∃ (α : ℂ) (R₁ : ℂ[X]),
        α ≠ 0 ∧ ‖α‖ ≤ 1 ∧
          shiftLaurentToPoly d p =
            ((_root_.Polynomial.X - _root_.Polynomial.C α) *
              (_root_.Polynomial.X - _root_.Polynomial.C (star α)⁻¹)) * R₁ := by
  have hsa : IsSelfAdjoint p :=
    (isSelfAdjoint_iff_forall_unitCircleEval p).mpr fun z hz ↦ by
      rw [isSelfAdjoint_iff, RCLike.star_def, Complex.conj_eq_iff_im]
      exact (hpos z hz).1
  set R : ℂ[X] := shiftLaurentToPoly d p
  have htop : p.coeff (d : ℤ) ≠ 0 := by
    rw [← hd]; exact coeff_laurentNatDegree_ne_zero_of_isSelfAdjoint hp0 hsa
  have hbot : p.coeff (-(d : ℤ)) ≠ 0 := by
    rw [← hd]; exact coeff_neg_laurentNatDegree_ne_zero_of_isSelfAdjoint hp0 hsa
  have hR_deg : R.natDegree = 2 * d := by
    refine le_antisymm
      (_root_.Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦
        coeff_shiftLaurentToPoly_gt hj p)
      (_root_.Polynomial.le_natDegree_of_ne_zero ?_)
    rw [coeff_shiftLaurentToPoly_le (le_refl (2 * d)) p]
    have h2d : ((2 * d : ℕ) : ℤ) - (d : ℤ) = (d : ℤ) := by omega
    rwa [h2d]
  have hR0 : R.eval 0 ≠ 0 := by
    rw [← _root_.Polynomial.coeff_zero_eq_eval_zero,
      coeff_shiftLaurentToPoly_le (Nat.zero_le _) p, Int.natCast_zero, zero_sub]
    exact hbot
  have hR_deg_pos : 0 < R.natDegree := by omega
  obtain ⟨z₀, hz₀⟩ :=
    Complex.exists_root (_root_.Polynomial.natDegree_pos_iff_degree_pos.mp hR_deg_pos)
  rw [_root_.Polynomial.IsRoot.def] at hz₀
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hR0 (h0 ▸ hz₀)
  have hR_rev : conjRev (2 * d) R = R := conjRev_shiftLaurentToPoly hd.le hsa
  have hroot_symm : ∀ {w : ℂ}, w ≠ 0 → R.eval w = 0 → R.eval (star w)⁻¹ = 0 :=
    fun {w} hw0 hw ↦ by
      have hw_inv : (star w)⁻¹ ≠ 0 := inv_ne_zero (star_ne_zero.mpr hw0)
      have hev := eval_conjRev_ne_zero hR_deg.le hw_inv
      rw [hR_rev, star_inv₀, star_star, inv_inv, hw, star_zero, mul_zero] at hev
      exact hev
  let α : ℂ := if ‖z₀‖ ≤ 1 then z₀ else (star z₀)⁻¹
  have hα_ne : α ≠ 0 := by
    dsimp only [α]; split_ifs
    · exact hz₀_ne
    · exact inv_ne_zero (star_ne_zero.mpr hz₀_ne)
  have hα_le : ‖α‖ ≤ 1 := by
    dsimp only [α]; split_ifs with hz_le
    · exact hz_le
    · rw [norm_inv, norm_star]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp hz_le))
  have hα_root : R.eval α = 0 := by
    dsimp only [α]; split_ifs
    · exact hz₀
    · exact hroot_symm hz₀_ne hz₀
  have hα_inv_root : R.eval (star α)⁻¹ = 0 := hroot_symm hα_ne hα_root
  have hdvd_pair :
      (_root_.Polynomial.X - _root_.Polynomial.C α) *
        (_root_.Polynomial.X - _root_.Polynomial.C (star α)⁻¹) ∣ R := by
    rcases lt_or_eq_of_le hα_le with hα_lt | hα_eq
    · obtain ⟨Q, hQ⟩ := _root_.Polynomial.dvd_iff_isRoot.mpr hα_root
      have hne_inv : (star α)⁻¹ ≠ α := fun heq ↦ by
        have hn : ‖(star α)⁻¹‖ = ‖α‖ := congrArg norm heq
        rw [norm_inv, norm_star] at hn
        linarith [(one_lt_inv₀ (norm_pos_iff.mpr hα_ne)).mpr hα_lt]
      have hQ_ev : Q.eval (star α)⁻¹ = 0 := by
        have h0 : ((star α)⁻¹ - α) * Q.eval (star α)⁻¹ = 0 := by simpa [hQ] using hα_inv_root
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne_inv)
      obtain ⟨R₁, hR₁⟩ := _root_.Polynomial.dvd_iff_isRoot.mpr hQ_ev
      exact ⟨R₁, by rw [hQ, hR₁, ← mul_assoc]⟩
    · have hinv_eq : (star α)⁻¹ = α := inv_eq_of_mul_eq_one_right <| by
        rw [RCLike.star_def, Complex.conj_mul', hα_eq, Complex.ofReal_one, one_pow]
      rw [hinv_eq, ← sq]
      exact dvd_sq_of_eval_and_deriv_eq_zero hα_root
        (deriv_shiftLaurentToPoly_eq_zero_of_norm_eq_one hd.le hpos hα_eq hα_root)
  obtain ⟨R₁, hR₁⟩ := hdvd_pair
  exact ⟨hR_deg, α, R₁, hα_ne, hα_le, hR₁⟩

private lemma exists_laurent_step_of_root_pair (m : ℕ) {p : ℂ[T;T⁻¹]}
    (hp0 : p ≠ 0) (hd : laurentNatDegree p = m + 1)
    (hR_deg : (shiftLaurentToPoly (m + 1) p).natDegree = 2 * (m + 1))
    {α : ℂ} (hα_ne : α ≠ 0) {R₁ : ℂ[X]}
    (hR₁ : shiftLaurentToPoly (m + 1) p =
      ((_root_.Polynomial.X - _root_.Polynomial.C α) *
        (_root_.Polynomial.X - _root_.Polynomial.C (star α)⁻¹)) * R₁) :
    let f : ℂ[X] := 1 - _root_.Polynomial.C (star α) * _root_.Polynomial.X
    f.natDegree = 1 ∧
      ∃ p₁ : ℂ[T;T⁻¹],
        p₁ ≠ 0 ∧ laurentNatDegree p₁ = m ∧
          p = (star f.toLaurent * f.toLaurent) * p₁ := by
  set d : ℕ := m + 1
  set R : ℂ[X] := shiftLaurentToPoly d p
  have hR_ne : R ≠ 0 := fun h ↦ by simp [h, d] at hR_deg
  let f : ℂ[X] := 1 - _root_.Polynomial.C (star α) * _root_.Polynomial.X
  have hstar_ne : star α ≠ 0 := star_ne_zero.mpr hα_ne
  have hf_deg : f.natDegree = 1 := by
    have hf_eq : f = _root_.Polynomial.C (-star α) * _root_.Polynomial.X +
        _root_.Polynomial.C 1 := by
      rw [show f = 1 - _root_.Polynomial.C (star α) * _root_.Polynomial.X from rfl,
        _root_.Polynomial.C_neg, _root_.Polynomial.C_1]; ring
    rw [hf_eq]; exact _root_.Polynomial.natDegree_linear (neg_ne_zero.mpr hstar_ne)
  have hf_ne : f ≠ 0 := fun h ↦ by simp [h] at hf_deg
  have hf_rev : conjRev 1 f = _root_.Polynomial.X - _root_.Polynomial.C α := by
    ext (_ | _ | k)
    · rw [coeff_conjRev_le (Nat.zero_le 1)]
      simp [f, _root_.Polynomial.coeff_one, _root_.Polynomial.coeff_X]
    · rw [coeff_conjRev_le (le_refl 1)]; simp [f, _root_.Polynomial.coeff_X]
    · rw [coeff_conjRev_gt (by omega)]; simp [_root_.Polynomial.coeff_X]
  have hf_prod : conjRev 1 f * f = _root_.Polynomial.C (-star α) *
      ((_root_.Polynomial.X - _root_.Polynomial.C α) *
        (_root_.Polynomial.X - _root_.Polynomial.C (star α)⁻¹)) := by
    have hf_lin : f = _root_.Polynomial.C (-star α) *
        (_root_.Polynomial.X - _root_.Polynomial.C (star α)⁻¹) := by
      rw [show f = 1 - _root_.Polynomial.C (star α) * _root_.Polynomial.X from rfl, mul_sub,
        ← map_mul, neg_mul, mul_inv_cancel₀ hstar_ne, _root_.Polynomial.C_neg,
        _root_.Polynomial.C_neg, _root_.Polynomial.C_1]
      ring
    rw [hf_rev, hf_lin]; ring
  let S₁ : ℂ[X] := _root_.Polynomial.C (-(star α)⁻¹) * R₁
  have hR_fac : R = (conjRev 1 f * f) * S₁ := by
    rw [show S₁ = _root_.Polynomial.C (-(star α)⁻¹) * R₁ from rfl, hf_prod]
    calc R = ((_root_.Polynomial.X - _root_.Polynomial.C α) *
            (_root_.Polynomial.X - _root_.Polynomial.C (star α)⁻¹)) * R₁ := hR₁
      _ = _root_.Polynomial.C ((-star α) * (-(star α)⁻¹)) *
            (((_root_.Polynomial.X - _root_.Polynomial.C α) *
              (_root_.Polynomial.X - _root_.Polynomial.C (star α)⁻¹)) * R₁) := by
            rw [neg_mul_neg, mul_inv_cancel₀ hstar_ne, map_one, one_mul]
      _ = _ := by rw [_root_.Polynomial.C_mul]; ring
  have hS₁_ne : S₁ ≠ 0 := fun h ↦ hR_ne (by rw [hR_fac, h, mul_zero])
  have hff_deg : (conjRev 1 f * f).natDegree = 2 := by
    have hrev_deg : (conjRev 1 f).natDegree = 1 :=
      hf_rev ▸ _root_.Polynomial.natDegree_X_sub_C α
    have hrev_ne : conjRev 1 f ≠ 0 := fun h ↦ by simp [h] at hrev_deg
    rw [_root_.Polynomial.natDegree_mul hrev_ne hf_ne, hrev_deg, hf_deg]
  have hff_ne : conjRev 1 f * f ≠ 0 := fun h ↦ by simp [h] at hff_deg
  have hS₁_deg : S₁.natDegree = 2 * m := by
    have hnd : R.natDegree = 2 + S₁.natDegree := by
      rw [hR_fac, _root_.Polynomial.natDegree_mul hff_ne hS₁_ne, hff_deg]
    omega
  let p₁ : ℂ[T;T⁻¹] := T (-(m : ℤ)) * S₁.toLaurent
  have hp_fac : p = (star f.toLaurent * f.toLaurent) * p₁ := by
    have hT_eq : T (d : ℤ) * ((star f.toLaurent * f.toLaurent) * p₁) = T (d : ℤ) * p := by
      calc T (d : ℤ) * ((star f.toLaurent * f.toLaurent) * p₁)
          = (T ((1 : ℕ) : ℤ) * star f.toLaurent) * f.toLaurent * (T (m : ℤ) * p₁) := by
              have hd_split : T (d : ℤ) = (T ((1 : ℕ) : ℤ) : ℂ[T;T⁻¹]) * T (m : ℤ) := by
                rw [← T_add]; congr 1; dsimp [d]; omega
              rw [hd_split]; ring
        _ = (conjRev 1 f).toLaurent * f.toLaurent * S₁.toLaurent := by
              rw [← toLaurent_conjRev hf_deg.le]
              have hTm : T (m : ℤ) * p₁ = S₁.toLaurent := by
                dsimp [p₁]; rw [← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]
              rw [hTm]
        _ = R.toLaurent := by rw [← map_mul, ← map_mul, ← hR_fac]
        _ = T (d : ℤ) * p := toLaurent_shiftLaurentToPoly hd.le
    calc p = T (-(d : ℤ)) * (T (d : ℤ) * p) := by
            rw [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]
      _ = T (-(d : ℤ)) * (T (d : ℤ) * ((star f.toLaurent * f.toLaurent) * p₁)) := by rw [hT_eq]
      _ = (star f.toLaurent * f.toLaurent) * p₁ := by
            rw [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]
  have hp₁_ne : p₁ ≠ 0 := fun h ↦ hp0 (by rw [hp_fac, h, mul_zero])
  have hp₁_deg : laurentNatDegree p₁ = m := by
    refine le_antisymm (laurentNatDegree_le_iff.mpr fun k hk ↦ ?_) ?_
    · dsimp [p₁]; rw [T_mul, coeff_mul_T, sub_neg_eq_add]
      by_cases hneg : k + (m : ℤ) < 0
      · exact coeff_toLaurent_eq_zero_of_neg _ hneg
      · have hgt : 2 * m < (k + (m : ℤ)).toNat := by omega
        rw [(Int.toNat_of_nonneg (not_lt.mp hneg)).symm, coeff_toLaurent_natCast]
        exact _root_.Polynomial.coeff_eq_zero_of_natDegree_lt (hS₁_deg ▸ hgt)
    · have hcoeff_m : p₁.coeff (m : ℤ) ≠ 0 := by
        dsimp [p₁]; rw [T_mul, coeff_mul_T, sub_neg_eq_add,
          show (m : ℤ) + (m : ℤ) = ((2 * m : ℕ) : ℤ) by omega,
          coeff_toLaurent_natCast, ← hS₁_deg]
        exact _root_.Polynomial.leadingCoeff_ne_zero.mpr hS₁_ne
      simpa [laurentNatDegree_def] using
        Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr hcoeff_m)
  exact ⟨hf_deg, p₁, hp₁_ne, hp₁_deg, hp_fac⟩

private lemma unitCircleEval_nonneg_of_star_linear_mul {α : ℂ} (hα_ne : α ≠ 0)
    {p p₁ : ℂ[T;T⁻¹]}
    (hp_fac : p = (star (1 - _root_.Polynomial.C (star α) * _root_.Polynomial.X : ℂ[X]).toLaurent *
      (1 - _root_.Polynomial.C (star α) * _root_.Polynomial.X : ℂ[X]).toLaurent) * p₁)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → (unitCircleEval p z).im = 0 ∧ 0 ≤ (unitCircleEval p z).re) :
    ∀ z : ℂ, ‖z‖ = 1 → (unitCircleEval p₁ z).im = 0 ∧ 0 ≤ (unitCircleEval p₁ z).re := by
  set f : ℂ[X] := 1 - _root_.Polynomial.C (star α) * _root_.Polynomial.X
  have hstar_ne : star α ≠ 0 := star_ne_zero.mpr hα_ne
  have hp₁_pos_ne : ∀ z : ℂ, ‖z‖ = 1 → f.eval z ≠ 0 →
      (unitCircleEval p₁ z).im = 0 ∧ 0 ≤ (unitCircleEval p₁ z).re := fun z hz hfz ↦ by
    have hz0 : z ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hz)
    have hev := congrArg (fun u : ℂ[T;T⁻¹] ↦ unitCircleEval u z) hp_fac
    rw [unitCircleEval_mul hz0, unitCircleEval_star_mul_self hz, unitCircleEval_toLaurent,
      RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow] at hev
    set c : ℝ := ‖f.eval z‖ ^ 2
    have hc_pos : 0 < c := sq_pos_of_pos (norm_pos_iff.mpr hfz)
    have hre_eq : (unitCircleEval p z).re = c * (unitCircleEval p₁ z).re := by
      rw [hev, Complex.re_ofReal_mul]
    have him_eq : (unitCircleEval p z).im = c * (unitCircleEval p₁ z).im := by
      rw [hev, Complex.im_ofReal_mul]
    refine ⟨(mul_eq_zero.mp (him_eq.symm.trans (hpos z hz).1)).resolve_left hc_pos.ne',
      nonneg_of_mul_nonneg_right (hre_eq ▸ (hpos z hz).2) hc_pos⟩
  have hp₁_cont : Continuous (fun θ : ℝ ↦ unitCircleEval p₁ (Complex.exp (θ * Complex.I))) := by
    have hfn : (fun θ : ℝ ↦ unitCircleEval p₁ (Complex.exp ((θ : ℂ) * Complex.I))) =
        fun θ : ℝ ↦ ∑ k ∈ p₁.coeff.support,
          Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) * p₁.coeff k := by
      ext θ; rw [unitCircleEval_def, Finsupp.sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, ← Complex.exp_intCast_mul]
    rw [hfn]; fun_prop
  intro z hz
  by_cases hfz : f.eval z ≠ 0
  · exact hp₁_pos_ne z hz hfz
  · push Not at hfz
    let θ₀ : ℝ := z.arg
    have hz_exp : Complex.exp (θ₀ * Complex.I) = z := by
      simpa [θ₀, hz] using Complex.norm_mul_exp_arg_mul_I z
    let t : ℕ → ℝ := fun n ↦ θ₀ + 1 / ((n : ℝ) + 1)
    have ht_tend : Filter.Tendsto t Filter.atTop (nhds θ₀) := by
      have h0 : Filter.Tendsto t Filter.atTop (nhds (θ₀ + 0)) :=
        Filter.Tendsto.add tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [add_zero] at h0
    have hfev : ∀ w : ℂ, f.eval w = 1 - star α * w := fun w ↦ by simp [f]
    have hzn_ne : ∀ n : ℕ, f.eval (Complex.exp (t n * Complex.I)) ≠ 0 := fun n hfn ↦ by
      have hfz' : star α * z = 1 := by rw [hfev] at hfz; exact (sub_eq_zero.mp hfz).symm
      have hfn' : star α * Complex.exp (t n * Complex.I) = 1 := by
        rw [hfev] at hfn; exact (sub_eq_zero.mp hfn).symm
      have heq_z : Complex.exp (t n * Complex.I) = z :=
        mul_left_cancel₀ hstar_ne (hfn'.trans hfz'.symm)
      rw [← hz_exp] at heq_z
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      have hdiv : Complex.exp ((δ : ℂ) * Complex.I) = 1 := by
        have hsub : (δ : ℂ) * Complex.I = (t n : ℂ) * Complex.I - (θ₀ : ℂ) * Complex.I := by
          dsimp [t, δ]; push_cast; ring
        rw [hsub, Complex.exp_sub, heq_z, div_self (Complex.exp_ne_zero _)]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiv
      have him' : δ = (k : ℝ) * (2 * Real.pi) := by
        simpa [Complex.mul_im, Complex.intCast_re, Complex.intCast_im] using
          congrArg Complex.im hk
      have hpos_step : (0 : ℝ) < δ := by dsimp [δ]; positivity
      have hle_one : δ ≤ 1 := by
        dsimp [δ]; exact div_le_one_of_le₀ (by linarith) (by positivity)
      have hk_ne : k ≠ 0 := fun hk0 ↦ by simp [hk0] at him'; linarith
      have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
      have hge_2pi : 2 * Real.pi ≤ |δ| := by
        rw [him', abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.two_pi_pos]
      rw [abs_of_pos hpos_step] at hge_2pi
      linarith [Real.two_le_pi]
    have hnorm_n : ∀ n : ℕ, ‖Complex.exp (t n * Complex.I)‖ = 1 := fun n ↦ by simp
    have hlim :
        Filter.Tendsto (fun n : ℕ ↦ unitCircleEval p₁ (Complex.exp (t n * Complex.I)))
          Filter.atTop (nhds (unitCircleEval p₁ z)) :=
      hz_exp ▸ (hp₁_cont.tendsto θ₀).comp ht_tend
    have him_lim :
        Filter.Tendsto (fun n : ℕ ↦ (unitCircleEval p₁ (Complex.exp (t n * Complex.I))).im)
          Filter.atTop (nhds (unitCircleEval p₁ z).im) :=
      (Complex.continuous_im.tendsto _).comp hlim
    have hre_lim :
        Filter.Tendsto (fun n : ℕ ↦ (unitCircleEval p₁ (Complex.exp (t n * Complex.I))).re)
          Filter.atTop (nhds (unitCircleEval p₁ z).re) :=
      (Complex.continuous_re.tendsto _).comp hlim
    have him_zero :
        (fun n : ℕ ↦ (unitCircleEval p₁ (Complex.exp (t n * Complex.I))).im) = fun _ ↦ 0 :=
      funext fun n ↦ (hp₁_pos_ne _ (hnorm_n n) (hzn_ne n)).1
    exact ⟨tendsto_nhds_unique him_lim (him_zero ▸ tendsto_const_nhds),
      ge_of_tendsto' hre_lim fun n ↦ (hp₁_pos_ne _ (hnorm_n n) (hzn_ne n)).2⟩

private lemma exists_outer_fejerRiesz_of_laurentNatDegree :
    ∀ (d : ℕ) {p : ℂ[T;T⁻¹]}, p ≠ 0 → laurentNatDegree p = d →
      (∀ z : ℂ, ‖z‖ = 1 → (unitCircleEval p z).im = 0 ∧ 0 ≤ (unitCircleEval p z).re) →
      ∃ q : ℂ[X],
        star q.toLaurent * q.toLaurent = p ∧
          q.natDegree = d ∧
          PaperLib.Polynomial.IsOuterFejerFactor q
  | 0, p, hp0, hd, hpos => by
      have hp_eq : p = C (p.coeff 0) := by
        ext k
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hgt : laurentNatDegree p < k.natAbs := by
            rw [hd]; exact Int.natAbs_pos.mpr hk0
          rw [coeff_eq_zero_of_laurentNatDegree_lt hgt, C_apply]
          simp [hk0]
      have hc_ne : p.coeff 0 ≠ 0 := fun hc0 ↦ by
        rw [hc0, map_zero] at hp_eq
        exact hp0 hp_eq
      have h1 : (unitCircleEval p 1).im = 0 ∧ 0 ≤ (unitCircleEval p 1).re :=
        hpos 1 (by simp)
      have hev1 : unitCircleEval p 1 = p.coeff 0 := by
        conv_lhs => rw [hp_eq, unitCircleEval_C]
      rw [hev1] at h1
      have hre_ne : (p.coeff 0).re ≠ 0 := fun hr0 ↦ hc_ne (Complex.ext hr0 h1.1)
      have hre_pos : 0 < (p.coeff 0).re := lt_of_le_of_ne h1.2 hre_ne.symm
      let s : ℝ := Real.sqrt (p.coeff 0).re
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hre_pos
      refine ⟨_root_.Polynomial.C (s : ℂ), ?_, _root_.Polynomial.natDegree_C _, ?_⟩
      · rw [_root_.Polynomial.toLaurent_C, star_C, ← map_mul, RCLike.star_def,
          Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1.2]
        have hc_real : ((p.coeff 0).re : ℂ) = p.coeff 0 :=
          Complex.ext rfl (by simp [h1.1])
        rw [hc_real, ← hp_eq]
      · refine ⟨fun z _ ↦ ?_, by simp, by simpa using hs_pos⟩
        simp [Complex.ofReal_ne_zero.mpr hs_pos.ne']
  | m + 1, p, hp0, hd, hpos => by
      obtain ⟨hR_deg, α, R₁, hα_ne, hα_le, hR₁⟩ :=
        exists_root_pair_shiftLaurentToPoly (Nat.succ_pos m) hp0 hd hpos
      obtain ⟨hf_deg, p₁, hp₁_ne, hp₁_deg, hp_fac⟩ :=
        exists_laurent_step_of_root_pair m hp0 hd hR_deg hα_ne hR₁
      let f : ℂ[X] := 1 - _root_.Polynomial.C (star α) * _root_.Polynomial.X
      have hf_deg' : f.natDegree = 1 := hf_deg
      have hf_ne : f ≠ 0 := fun h ↦ by rw [h, _root_.Polynomial.natDegree_zero] at hf_deg'; omega
      have hp₁_pos := unitCircleEval_nonneg_of_star_linear_mul hα_ne hp_fac hpos
      obtain ⟨q₁, hq₁_fac, hq₁_deg, hq₁_out⟩ :=
        exists_outer_fejerRiesz_of_laurentNatDegree m hp₁_ne hp₁_deg hp₁_pos
      have hq₁_ne : q₁ ≠ 0 := fun h ↦ hp₁_ne (by simp [← hq₁_fac, h])
      refine ⟨f * q₁, by rw [map_mul, star_mul, hp_fac, ← hq₁_fac]; ring,
        by rw [_root_.Polynomial.natDegree_mul hf_ne hq₁_ne, hf_deg', hq₁_deg]; omega, ?_⟩
      refine ⟨fun z hz ↦ ?_, by simpa [f] using hq₁_out.2.1, by simpa [f] using hq₁_out.2.2⟩
      rw [_root_.Polynomial.eval_mul]
      refine mul_ne_zero ?_ (hq₁_out.1 z hz)
      rw [show f = 1 - _root_.Polynomial.C (star α) * _root_.Polynomial.X from rfl]
      simp only [_root_.Polynomial.eval_sub, _root_.Polynomial.eval_one,
        _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C, _root_.Polynomial.eval_X]
      intro h0
      have h1 : star α * z = 1 := (sub_eq_zero.mp h0).symm
      have hn : ‖star α * z‖ = 1 := by rw [h1, norm_one]
      rw [norm_mul, norm_star] at hn
      linarith [lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) hα_le) hz]

private lemma unique_outer_fejerRiesz_of_natDegree :
    ∀ (d : ℕ) {q₁ q₂ : ℂ[X]},
      q₁.natDegree = d → q₂.natDegree = d →
      conjRev d q₁ * q₁ = conjRev d q₂ * q₂ →
      PaperLib.Polynomial.IsOuterFejerFactor q₁ →
      PaperLib.Polynomial.IsOuterFejerFactor q₂ → q₁ = q₂
  | 0, q₁, q₂, hdeg₁, hdeg₂, hprod, hout₁, hout₂ => by
      have hq₁_C : q₁ = _root_.Polynomial.C (q₁.eval 0) :=
        _root_.Polynomial.coeff_zero_eq_eval_zero q₁ ▸
          _root_.Polynomial.eq_C_of_natDegree_eq_zero hdeg₁
      have hq₂_C : q₂ = _root_.Polynomial.C (q₂.eval 0) :=
        _root_.Polynomial.coeff_zero_eq_eval_zero q₂ ▸
          _root_.Polynomial.eq_C_of_natDegree_eq_zero hdeg₂
      set r₁ : ℝ := (q₁.eval 0).re
      set r₂ : ℝ := (q₂.eval 0).re
      have hev₁ : q₁.eval 0 = (r₁ : ℂ) := Complex.ext rfl (by simp [hout₁.2.1])
      have hev₂ : q₂.eval 0 = (r₂ : ℂ) := Complex.ext rfl (by simp [hout₂.2.1])
      have hrevC : ∀ r : ℝ,
          conjRev 0 (_root_.Polynomial.C (r : ℂ)) = _root_.Polynomial.C (r : ℂ) := fun r ↦ by
        ext (_ | k)
        · rw [coeff_conjRev_le (le_refl 0)]; simp [RCLike.star_def]
        · rw [coeff_conjRev_gt (Nat.zero_lt_succ k)]; simp
      rw [hq₁_C, hq₂_C, hev₁, hev₂, hrevC r₁, hrevC r₂, ← map_mul, ← map_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul] at hprod
      have hsq : r₁ * r₁ = r₂ * r₂ :=
        Complex.ofReal_injective (by simpa using congrArg (fun P : ℂ[X] ↦ P.coeff 0) hprod)
      have hr_eq : r₁ = r₂ := by nlinarith [hout₁.2.2, hout₂.2.2]
      rw [hq₁_C, hq₂_C, hev₁, hev₂, hr_eq]
  | m + 1, q₁, q₂, hdeg₁, hdeg₂, hprod, hout₁, hout₂ => by
      have hpos_deg : 0 < q₁.natDegree := by omega
      obtain ⟨β, hβ_root₁⟩ :=
        Complex.exists_root (_root_.Polynomial.natDegree_pos_iff_degree_pos.mp hpos_deg)
      rw [_root_.Polynomial.IsRoot.def] at hβ_root₁
      have hβ_ge : 1 ≤ ‖β‖ := by by_contra hlt; exact hout₁.1 β (lt_of_not_ge hlt) hβ_root₁
      have hβ_ne : β ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hev_prod : (conjRev (m + 1) q₂).eval β * q₂.eval β = 0 := by
        simpa [hβ_root₁] using congrArg (_root_.Polynomial.eval β) hprod.symm
      have hβ_root₂ : q₂.eval β = 0 := by
        rw [eval_conjRev_ne_zero hdeg₂.le hβ_ne] at hev_prod
        rcases eq_or_lt_of_le hβ_ge with hβ1 | hβ_gt
        · have hinv : (star β)⁻¹ = β := inv_eq_of_mul_eq_one_right <| by
            rw [RCLike.star_def, Complex.conj_mul', ← hβ1, Complex.ofReal_one, one_pow]
          rw [hinv] at hev_prod
          rcases mul_eq_zero.mp hev_prod with hleft | hright
          · rcases mul_eq_zero.mp hleft with hpow | hstar
            · exact absurd hpow (pow_ne_zero _ hβ_ne)
            · exact star_eq_zero.mp hstar
          · exact hright
        · have hlt_inv : ‖(star β)⁻¹‖ < 1 := by
            rw [norm_inv, norm_star]; exact inv_lt_one_of_one_lt₀ hβ_gt
          exact (mul_eq_zero.mp hev_prod).resolve_left
            (mul_ne_zero (pow_ne_zero _ hβ_ne) (star_ne_zero.mpr (hout₂.1 _ hlt_inv)))
      obtain ⟨u₁, hu₁⟩ := _root_.Polynomial.dvd_iff_isRoot.mpr hβ_root₁
      obtain ⟨u₂, hu₂⟩ := _root_.Polynomial.dvd_iff_isRoot.mpr hβ_root₂
      let g : ℂ[X] := 1 - _root_.Polynomial.C β⁻¹ * _root_.Polynomial.X
      let r₁ : ℂ[X] := _root_.Polynomial.C (-β) * u₁
      let r₂ : ℂ[X] := _root_.Polynomial.C (-β) * u₂
      have hg_lin :
          g * _root_.Polynomial.C (-β) = _root_.Polynomial.X - _root_.Polynomial.C β := by
        dsimp [g]; rw [sub_mul, one_mul, mul_right_comm, ← map_mul, mul_neg,
          inv_mul_cancel₀ hβ_ne]; simp [map_neg]; ring
      have hq₁_fac : q₁ = g * r₁ := by dsimp [r₁]; rw [← mul_assoc, hg_lin, hu₁]
      have hq₂_fac : q₂ = g * r₂ := by dsimp [r₂]; rw [← mul_assoc, hg_lin, hu₂]
      have hg_deg : g.natDegree = 1 := by
        have hg_eq :
            g = _root_.Polynomial.C (-β⁻¹) * _root_.Polynomial.X + _root_.Polynomial.C 1 := by
          dsimp [g]; simp [map_neg]; ring
        rw [hg_eq]; exact _root_.Polynomial.natDegree_linear (neg_ne_zero.mpr (inv_ne_zero hβ_ne))
      have hg_ne : g ≠ 0 := fun h ↦ by simp [h] at hg_deg
      have hg_rev_ne : conjRev 1 g ≠ 0 := fun h ↦ by
        have hc1 : (conjRev 1 g).coeff 1 = 1 := by rw [coeff_conjRev_le (le_refl 1)]; simp [g]
        rw [h, _root_.Polynomial.coeff_zero] at hc1; exact zero_ne_one hc1
      have hq₁_ne : q₁ ≠ 0 := fun h ↦ by simp [h] at hdeg₁
      have hq₂_ne : q₂ ≠ 0 := fun h ↦ by simp [h] at hdeg₂
      have hr₁_ne : r₁ ≠ 0 := right_ne_zero_of_mul (hq₁_fac ▸ hq₁_ne)
      have hr₂_ne : r₂ ≠ 0 := right_ne_zero_of_mul (hq₂_fac ▸ hq₂_ne)
      have hr₁_deg : r₁.natDegree = m := by
        have := hq₁_fac ▸ _root_.Polynomial.natDegree_mul hg_ne hr₁_ne; omega
      have hr₂_deg : r₂.natDegree = m := by
        have := hq₂_fac ▸ _root_.Polynomial.natDegree_mul hg_ne hr₂_ne; omega
      have hr₁_out : PaperLib.Polynomial.IsOuterFejerFactor r₁ :=
        ⟨fun z hz hr0 ↦ hout₁.1 z hz (by simp [hq₁_fac, hr0]),
          by simpa [hq₁_fac, g] using hout₁.2.1, by simpa [hq₁_fac, g] using hout₁.2.2⟩
      have hr₂_out : PaperLib.Polynomial.IsOuterFejerFactor r₂ :=
        ⟨fun z hz hr0 ↦ hout₂.1 z hz (by simp [hq₂_fac, hr0]),
          by simpa [hq₂_fac, g] using hout₂.2.1, by simpa [hq₂_fac, g] using hout₂.2.2⟩
      have hr_prod : conjRev m r₁ * r₁ = conjRev m r₂ * r₂ := by
        refine mul_left_cancel₀ (mul_ne_zero hg_rev_ne hg_ne) ?_
        have h1 : (conjRev 1 g * g) * (conjRev m r₁ * r₁) = conjRev (m + 1) q₁ * q₁ := by
          rw [hq₁_fac, show m + 1 = 1 + m by omega, conjRev_mul hg_deg.le hr₁_deg.le]; ring
        have h2 : (conjRev 1 g * g) * (conjRev m r₂ * r₂) = conjRev (m + 1) q₂ * q₂ := by
          rw [hq₂_fac, show m + 1 = 1 + m by omega, conjRev_mul hg_deg.le hr₂_deg.le]; ring
        rw [h1, h2, hprod]
      rw [hq₁_fac, hq₂_fac,
        unique_outer_fejerRiesz_of_natDegree m hr₁_deg hr₂_deg hr_prod hr₁_out hr₂_out]

end FejerRieszProofHelpers

/-- **Classical Outer Complex Fejér–Riesz Theorem**: for every nonzero complex Laurent polynomial
`p : ℂ[T;T⁻¹]` whose unit-circle values are real and nonnegative, there exists a unique analytic
polynomial `q : ℂ[X]` such that `star q.toLaurent * q.toLaurent = p`,
`q.natDegree = laurentNatDegree p`, `q.eval z ≠ 0` for all `‖z‖ < 1`, and `q.eval 0` is real and
strictly positive. -/
theorem existsUnique_outer_fejerRiesz {p : ℂ[T;T⁻¹]} (hp0 : p ≠ 0)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → (unitCircleEval p z).im = 0 ∧ 0 ≤ (unitCircleEval p z).re) :
    ∃! q : ℂ[X],
      star q.toLaurent * q.toLaurent = p ∧
        q.natDegree = laurentNatDegree p ∧
        (∀ z : ℂ, ‖z‖ < 1 → q.eval z ≠ 0) ∧
        (q.eval 0).im = 0 ∧ 0 < (q.eval 0).re := by
  obtain ⟨q, hq_fac, hq_deg, hq_out⟩ :=
    exists_outer_fejerRiesz_of_laurentNatDegree (laurentNatDegree p) hp0 rfl hpos
  refine ⟨q, ⟨hq_fac, hq_deg, hq_out.1, hq_out.2.1, hq_out.2.2⟩, ?_⟩
  rintro q' ⟨hq'_fac, hq'_deg, hq'_nz, hq'_im, hq'_re⟩
  refine unique_outer_fejerRiesz_of_natDegree (laurentNatDegree p) hq'_deg hq_deg ?_
    ⟨hq'_nz, hq'_im, hq'_re⟩ hq_out
  apply _root_.Polynomial.toLaurent_injective
  rw [map_mul, map_mul, toLaurent_conjRev hq'_deg.le, toLaurent_conjRev hq_deg.le,
    mul_assoc, hq'_fac, mul_assoc, hq_fac]

/-- Bundled `PaperLib.Polynomial.IsOuterFejerFactor` form of `existsUnique_outer_fejerRiesz`. -/
theorem existsUnique_isOuterFejerFactor {p : ℂ[T;T⁻¹]} (hp0 : p ≠ 0)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → (unitCircleEval p z).im = 0 ∧ 0 ≤ (unitCircleEval p z).re) :
    ∃! q : ℂ[X],
      star q.toLaurent * q.toLaurent = p ∧
        q.natDegree = laurentNatDegree p ∧
        PaperLib.Polynomial.IsOuterFejerFactor q := by
  simpa only [PaperLib.Polynomial.isOuterFejerFactor_iff, and_assoc] using
    existsUnique_outer_fejerRiesz hp0 hpos

/-- **Bounded-degree outer Fejér–Riesz factorization** for nonzero `p : ℂ[T;T⁻¹]` supported in
`[-n, n]` and nonnegative on the unit circle. -/
theorem exists_outer_fejerRiesz_of_coeff_eq_zero {p : ℂ[T;T⁻¹]} {n : ℕ}
    (hsupp : ∀ k : ℤ, (n : ℤ) < |k| → p.coeff k = 0) (hp0 : p ≠ 0)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → (unitCircleEval p z).im = 0 ∧ 0 ≤ (unitCircleEval p z).re) :
    ∃ q : ℂ[X],
      q.natDegree ≤ n ∧
        star q.toLaurent * q.toLaurent = p ∧
        (∀ z : ℂ, ‖z‖ < 1 → q.eval z ≠ 0) ∧
        (q.eval 0).im = 0 ∧ 0 < (q.eval 0).re := by
  obtain ⟨q, ⟨hq_fac, hq_deg, hq_nz, hq_im, hq_re⟩, _⟩ := existsUnique_outer_fejerRiesz hp0 hpos
  exact ⟨q, hq_deg.trans_le (laurentNatDegree_le_iff_abs.mpr hsupp), hq_fac, hq_nz, hq_im, hq_re⟩

/-- **Bounded-degree complex Fejér–Riesz factorization** on `[-n, n]` (including `p = 0`). -/
theorem exists_toLaurent_star_mul_self {p : ℂ[T;T⁻¹]} {n : ℕ}
    (hsupp : ∀ k : ℤ, (n : ℤ) < |k| → p.coeff k = 0)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → (unitCircleEval p z).im = 0 ∧ 0 ≤ (unitCircleEval p z).re) :
    ∃ q : ℂ[X],
      q.natDegree ≤ n ∧
        star q.toLaurent * q.toLaurent = p ∧
        (q.eval 0).im = 0 ∧ 0 ≤ (q.eval 0).re ∧
        (p ≠ 0 → (∀ z : ℂ, ‖z‖ < 1 → q.eval z ≠ 0) ∧ 0 < (q.eval 0).re) := by
  by_cases hp0 : p = 0
  · subst hp0
    exact ⟨0, by simp, by simp, by simp, by simp, fun h ↦ absurd rfl h⟩
  · obtain ⟨q, hq_deg, hq_fac, hq_nz, hq_im, hq_re⟩ :=
      exists_outer_fejerRiesz_of_coeff_eq_zero hsupp hp0 hpos
    exact ⟨q, hq_deg, hq_fac, hq_im, hq_re.le, fun _ ↦ ⟨hq_nz, hq_re⟩⟩

/-- Every analytic polynomial `q : ℂ[X]` produces a Hermitian square
`star q.toLaurent * q.toLaurent` of symmetric Laurent degree at most `q.natDegree`. -/
theorem laurentNatDegree_star_toLaurent_mul_self_le (q : ℂ[X]) :
    laurentNatDegree (star q.toLaurent * q.toLaurent) ≤ q.natDegree := by
  rw [laurentNatDegree_le_iff]
  intro k hk
  set d : ℕ := q.natDegree
  have hrev_deg : (conjRev d q).natDegree ≤ d :=
    _root_.Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦ coeff_conjRev_gt hj q
  have hprod_deg : (conjRev d q * q).natDegree ≤ 2 * d :=
    _root_.Polynomial.natDegree_mul_le.trans (by omega)
  have hfac : star q.toLaurent * q.toLaurent = T (-(d : ℤ)) * (conjRev d q * q).toLaurent := by
    rw [map_mul, toLaurent_conjRev (le_refl d), mul_assoc, ← mul_assoc (T (-(d : ℤ))),
      ← T_add, neg_add_cancel, T_zero, one_mul]
  rw [hfac, T_mul, coeff_mul_T, sub_neg_eq_add]
  by_cases hneg : k + (d : ℤ) < 0
  · exact coeff_toLaurent_eq_zero_of_neg _ hneg
  · have hpos : 0 ≤ k + (d : ℤ) := not_lt.mp hneg
    have hgt : 2 * d < (k + (d : ℤ)).toNat := by omega
    rw [← Int.toNat_of_nonneg hpos, coeff_toLaurent_natCast]
    exact _root_.Polynomial.coeff_eq_zero_of_natDegree_lt (hprod_deg.trans_lt hgt)

private noncomputable def unitAngle (α : ℂ) : ℝ :=
  if 0 ≤ Complex.arg α then Complex.arg α else Complex.arg α + 2 * Real.pi

private lemma unitAngle_mem_Ico (α : ℂ) : unitAngle α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  simp only [unitAngle, Set.mem_Ico]
  split_ifs with h
  · exact ⟨h, lt_of_le_of_lt (Complex.arg_le_pi α) (by linarith [Real.pi_pos])⟩
  · push Not at h
    exact ⟨by linarith [Complex.neg_pi_lt_arg α], by linarith⟩

private lemma exp_I_mul_unitAngle {α : ℂ} (hα : ‖α‖ = 1) :
    Complex.exp (Complex.I * (unitAngle α : ℂ)) = α := by
  have hbase : Complex.exp (Complex.I * (Complex.arg α : ℂ)) = α := by
    have hnorm_arg := Complex.norm_mul_exp_arg_mul_I α
    rw [hα, Complex.ofReal_one, one_mul, mul_comm] at hnorm_arg
    exact hnorm_arg
  simp only [unitAngle]
  split_ifs with h
  · exact hbase
  · conv_rhs => rw [← hbase]
    have harg : Complex.I * ((Complex.arg α + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (Complex.arg α : ℂ) + (1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_I_mul_eq_iff_of_mem_Ico {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (ht₂ : t₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    Complex.exp (Complex.I * (t₁ : ℂ)) = Complex.exp (Complex.I * (t₂ : ℂ)) ↔ t₁ = t₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hexp : Complex.exp (((t₁ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t₂ : ℝ) : ℂ) * Complex.I) := by
    simpa [mul_comm Complex.I] using h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_real : t₁ = t₂ + (k : ℝ) * (2 * Real.pi) := by
    have h1 := congr_arg Complex.im hk
    have him_left : (((t₁ : ℝ) : ℂ) * Complex.I).im = t₁ := by simp [Complex.mul_im]
    have him_right : (((t₂ : ℝ) : ℂ) * Complex.I +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = t₂ + (k : ℝ) * (2 * Real.pi) := by
      simp [Complex.mul_im]
    rwa [him_left, him_right] at h1
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hkneg | hkpos
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
      nlinarith [ht₁.1, ht₂.2, Real.pi_pos]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hkpos
      nlinarith [ht₁.2, ht₂.1, Real.pi_pos]
  subst hk0
  simpa using hk_real

private lemma norm_exp_I_mul_sub_exp_I_mul_sq (t θ : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (2 * Real.sin ((t - θ) / 2)) ^ 2 := by
  have h1 : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm _ _
  have h2 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  rw [h1, h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  have hcos : Real.cos (t - θ) = Real.cos t * Real.cos θ + Real.sin t * Real.sin θ :=
    Real.cos_sub t θ
  have hsin_sq : 2 * Real.sin ((t - θ) / 2) ^ 2 = 1 - Real.cos (t - θ) := by
    have h := Real.cos_two_mul ((t - θ) / 2)
    rw [show 2 * ((t - θ) / 2) = t - θ by ring, Real.cos_sq'] at h
    linarith
  nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq θ]

private lemma sum_toFinset_replicate_count (s : Multiset ℂ) :
    ∑ a ∈ s.toFinset, Multiset.replicate (s.count a) a = s := by
  ext x
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate, Finset.sum_ite_eq', Multiset.mem_toFinset]
  split_ifs with hx
  · rfl
  · exact (Multiset.count_eq_zero.mpr hx).symm

private lemma split_unitCircle_roots :
    ∀ (d : ℕ) (q : ℂ[X]), q ≠ 0 → q.natDegree = d →
      ∃ (U : Multiset ℂ) (q₁ : ℂ[X]),
        (∀ α ∈ U, ‖α‖ = 1) ∧
        q₁ ≠ 0 ∧
        (∀ z : ℂ, ‖z‖ = 1 → q₁.eval z ≠ 0) ∧
        q₁.natDegree + U.card = q.natDegree ∧
        q = (U.map (fun α ↦ _root_.Polynomial.X - _root_.Polynomial.C α)).prod * q₁
  | 0, q, hq0, hdeg => by
      refine ⟨0, q, fun _ h ↦ absurd h (Multiset.notMem_zero _), hq0, fun z _ ↦ ?_, by simp, ?_⟩
      · have hqC : q = _root_.Polynomial.C (q.coeff 0) :=
          _root_.Polynomial.eq_C_of_natDegree_eq_zero hdeg
        have hc0 : q.coeff 0 ≠ 0 := fun h ↦ hq0 (by rw [hqC, h, map_zero])
        rw [hqC, _root_.Polynomial.eval_C]
        exact hc0
      · simp
  | m + 1, q, hq0, hdeg => by
      by_cases hnz : ∀ z : ℂ, ‖z‖ = 1 → q.eval z ≠ 0
      · exact ⟨0, q, fun _ h ↦ absurd h (Multiset.notMem_zero _), hq0, hnz, by simp, by simp⟩
      · push Not at hnz
        obtain ⟨α, hα_norm, hα_root⟩ := hnz
        obtain ⟨q', hq'⟩ := _root_.Polynomial.dvd_iff_isRoot.mpr hα_root
        have hq'_ne : q' ≠ 0 := right_ne_zero_of_mul (hq' ▸ hq0)
        have hq'_deg : q'.natDegree = m := by
          have hnd : q.natDegree = 1 + q'.natDegree := by
            rw [hq', _root_.Polynomial.natDegree_mul
              (_root_.Polynomial.X_sub_C_ne_zero α) hq'_ne,
              _root_.Polynomial.natDegree_X_sub_C]
          omega
        obtain ⟨U', q₁, hU'_norm, hq₁_ne, hq₁_nz, hdeg_sum, hfac⟩ :=
          split_unitCircle_roots m q' hq'_ne hq'_deg
        refine ⟨α ::ₘ U', q₁, fun w hw ↦ ?_, hq₁_ne, hq₁_nz, ?_, ?_⟩
        · rcases Multiset.mem_cons.mp hw with rfl | hw'
          · exact hα_norm
          · exact hU'_norm w hw'
        · rw [Multiset.card_cons]
          omega
        · rw [Multiset.map_cons, Multiset.prod_cons, mul_assoc, ← hfac, ← hq']

/-- **Outer Unit-Circle Zero Factorization**: every complex Laurent polynomial `p : ℂ[T;T⁻¹]`
supported in `[-N, N]`, nonnegative on the unit circle, and strictly positive at some unit-circle
point factors at `z = exp (i t)` into even sine powers at its ordered unit-circle zeros
`0 ≤ θ 0 < ... < θ (r - 1) < 2 * π` (with multiplicities `ν j ≥ 1`, `∑ j, ν j ≤ N`) times
`|q₀(exp (i t))| ^ 2` for an outer polynomial `q₀ : ℂ[X]` of degree at most `N - ∑ j, ν j` that
is nonvanishing on `{z : ℂ | ‖z‖ ≤ 1}` and strictly positive at `0`. -/
theorem exists_outer_unitCircle_zero_factorization {p : ℂ[T;T⁻¹]} {N : ℕ}
    (hsupp : ∀ k : ℤ, (N : ℤ) < |k| → p.coeff k = 0)
    (hnonneg : ∀ z : ℂ, ‖z‖ = 1 → (unitCircleEval p z).im = 0 ∧ 0 ≤ (unitCircleEval p z).re)
    (hpos : ∃ z : ℂ, ‖z‖ = 1 ∧ 0 < (unitCircleEval p z).re) :
    ∃ (r : ℕ) (θ : Fin r → ℝ) (ν : Fin r → ℕ) (q₀ : ℂ[X]),
      StrictMono θ ∧
      (∀ j, θ j ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
      (∀ j, 1 ≤ ν j) ∧
      ∃ (_hM : ∑ j, ν j ≤ N),
        q₀.natDegree ≤ N - ∑ j, ν j ∧
        (∀ z : ℂ, ‖z‖ ≤ 1 → q₀.eval z ≠ 0) ∧
        (q₀.eval 0).im = 0 ∧ 0 < (q₀.eval 0).re ∧
        ∀ t : ℝ,
          (unitCircleEval p (Complex.exp (Complex.I * (t : ℂ)))).re =
            (∏ j : Fin r, (2 * Real.sin ((t - θ j) / 2)) ^ (2 * ν j)) *
              ‖q₀.eval (Complex.exp (Complex.I * (t : ℂ)))‖ ^ 2 := by
  classical
  have hp0 : p ≠ 0 := by
    obtain ⟨z₁, _, hz₁⟩ := hpos
    intro h0
    rw [h0, unitCircleEval_zero, Complex.zero_re] at hz₁
    exact lt_irrefl _ hz₁
  obtain ⟨q, hq_deg, hq_fac, hq_nz, _, hq0_re⟩ :=
    exists_outer_fejerRiesz_of_coeff_eq_zero hsupp hp0 hnonneg
  have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq0_re
  obtain ⟨U, q₁, hU_norm, _, hq₁_nz_circle, hdeg_sum, hq_split⟩ :=
    split_unitCircle_roots q.natDegree q hq_ne rfl
  have hq₁_nz_closed : ∀ z : ℂ, ‖z‖ ≤ 1 → q₁.eval z ≠ 0 := by
    intro z hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · intro hz0
      apply hq_nz z hlt
      rw [hq_split, _root_.Polynomial.eval_mul, hz0, mul_zero]
    · exact hq₁_nz_circle z heq
  have hc₀_ne : q₁.eval 0 ≠ 0 := hq₁_nz_closed 0 (by simp)
  have hnorm_c₀_pos : 0 < ‖q₁.eval 0‖ := norm_pos_iff.mpr hc₀_ne
  let u : ℂ := star (q₁.eval 0) / (‖q₁.eval 0‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hnorm_c₀_pos.le,
      div_self hnorm_c₀_pos.ne']
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  let q₀ : ℂ[X] := _root_.Polynomial.C u * q₁
  have hq₀_deg_eq : q₀.natDegree = q₁.natDegree := _root_.Polynomial.natDegree_C_mul hu_ne
  have hq₀_nz : ∀ z : ℂ, ‖z‖ ≤ 1 → q₀.eval z ≠ 0 := by
    intro z hz
    dsimp only [q₀]
    rw [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_C]
    exact mul_ne_zero hu_ne (hq₁_nz_closed z hz)
  have hq₀_zero : q₀.eval 0 = (‖q₁.eval 0‖ : ℂ) := by
    dsimp only [q₀, u]
    rw [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_C, div_mul_eq_mul_div,
      RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnorm_c₀_pos.ne')]
  let A : Finset ℝ := U.toFinset.image unitAngle
  let r : ℕ := A.card
  let θIso : Fin r ≃o A := A.orderIsoOfFin rfl
  let θ : Fin r → ℝ := fun j ↦ (θIso j : ℝ)
  let ν : Fin r → ℕ := fun j ↦ U.count (Complex.exp (Complex.I * (θ j : ℂ)))
  have hθ_mono : StrictMono θ := fun a b hab ↦ θIso.strictMono hab
  have hθ_mem_A : ∀ j : Fin r, θ j ∈ A := fun j ↦ (θIso j).property
  have hθ_Ico : ∀ j : Fin r, θ j ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    intro j
    obtain ⟨α, _, hα_eq⟩ := Finset.mem_image.mp (hθ_mem_A j)
    rw [← hα_eq]
    exact unitAngle_mem_Ico α
  have hθ_inj : Function.Injective (fun j : Fin r ↦ Complex.exp (Complex.I * (θ j : ℂ))) := by
    intro j₁ j₂ h
    apply θIso.injective
    apply Subtype.ext
    exact (exp_I_mul_eq_iff_of_mem_Ico (hθ_Ico j₁) (hθ_Ico j₂)).mp h
  have hθ_mem_U : ∀ j : Fin r, Complex.exp (Complex.I * (θ j : ℂ)) ∈ U.toFinset := by
    intro j
    obtain ⟨α, hα, hα_eq⟩ := Finset.mem_image.mp (hθ_mem_A j)
    have hα_norm : ‖α‖ = 1 := hU_norm α (Multiset.mem_toFinset.mp hα)
    rw [show θ j = unitAngle α from hα_eq.symm, exp_I_mul_unitAngle hα_norm]
    exact hα
  have hunit_bij : ∀ α ∈ U.toFinset,
      ∃! j : Fin r, Complex.exp (Complex.I * (θ j : ℂ)) = α := by
    intro α hα
    have hα_norm : ‖α‖ = 1 := hU_norm α (Multiset.mem_toFinset.mp hα)
    have hα_A : unitAngle α ∈ A := Finset.mem_image_of_mem unitAngle hα
    let j : Fin r := θIso.symm ⟨unitAngle α, hα_A⟩
    have hj_val : θ j = unitAngle α :=
      congr_arg Subtype.val (θIso.apply_symm_apply ⟨unitAngle α, hα_A⟩)
    have hj_exp : Complex.exp (Complex.I * (θ j : ℂ)) = α := by
      rw [hj_val]
      exact exp_I_mul_unitAngle hα_norm
    refine ⟨j, hj_exp, fun j' hj' ↦ hθ_inj (hj'.trans hj_exp.symm)⟩
  have hsum_ν : ∑ j : Fin r, ν j = U.card := by
    have h1 : ∑ j : Fin r, ν j = ∑ α ∈ U.toFinset, U.count α := by
      refine Finset.sum_bij (s := Finset.univ) (t := U.toFinset)
        (fun j _ ↦ Complex.exp (Complex.I * (θ j : ℂ)))
        (fun j _ ↦ hθ_mem_U j) (fun _ _ _ _ h ↦ hθ_inj h) ?_ (fun _ _ ↦ rfl)
      intro α hα
      obtain ⟨j, hj, _⟩ := hunit_bij α hα
      exact ⟨j, Finset.mem_univ j, hj⟩
    have hcard_eq : ∑ α ∈ U.toFinset, U.count α = U.card := by
      simpa only [Multiset.card_sum, Multiset.card_replicate] using
        congr_arg Multiset.card (sum_toFinset_replicate_count U)
    rw [h1, hcard_eq]
  have hν_pos : ∀ j : Fin r, 1 ≤ ν j := fun j ↦
    Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp (hθ_mem_U j))
  have hM_le : ∑ j : Fin r, ν j ≤ N := by omega
  have hq₀_deg : q₀.natDegree ≤ N - ∑ j : Fin r, ν j := by omega
  have hU_eq : U =
      ∑ j : Fin r, Multiset.replicate (ν j) (Complex.exp (Complex.I * (θ j : ℂ))) := by
    rw [← sum_toFinset_replicate_count U]
    symm
    refine Finset.sum_bij (s := Finset.univ) (t := U.toFinset)
      (fun j _ ↦ Complex.exp (Complex.I * (θ j : ℂ)))
      (fun j _ ↦ hθ_mem_U j) (fun _ _ _ _ h ↦ hθ_inj h) ?_ (fun _ _ ↦ rfl)
    intro α hα
    obtain ⟨j, hj, _⟩ := hunit_bij α hα
    exact ⟨j, Finset.mem_univ j, hj⟩
  refine ⟨r, θ, ν, q₀, hθ_mono, hθ_Ico, hν_pos, hM_le, hq₀_deg, hq₀_nz, ?_, ?_, ?_⟩
  · rw [hq₀_zero, Complex.ofReal_im]
  · rw [hq₀_zero, Complex.ofReal_re]
    exact hnorm_c₀_pos
  · intro t
    set w : ℂ := Complex.exp (Complex.I * (t : ℂ))
    have hw_norm : ‖w‖ = 1 := by
      rw [show w = Complex.exp ((t : ℂ) * Complex.I) by simp [w, mul_comm]]
      exact Complex.norm_exp_ofReal_mul_I t
    have hp_re : (unitCircleEval p w).re = ‖q.eval w‖ ^ 2 := by
      have hev := congrArg (fun x : ℂ[T;T⁻¹] ↦ (unitCircleEval x w).re) hq_fac
      rw [unitCircleEval_star_mul_self hw_norm, unitCircleEval_toLaurent, RCLike.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at hev
      exact hev.symm
    have hq₁_norm : ‖q₁.eval w‖ = ‖q₀.eval w‖ := by
      dsimp only [q₀]
      rw [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_C, norm_mul, hu_norm, one_mul]
    have hU_norm_sq :
        ‖(U.map (fun α ↦ _root_.Polynomial.X - _root_.Polynomial.C α)).prod.eval w‖ ^ 2 =
          ∏ j : Fin r, (2 * Real.sin ((t - θ j) / 2)) ^ (2 * ν j) := by
      have hmap_sum : ∀ (s : Finset (Fin r)) (f : Fin r → Multiset ℂ) (g : ℂ → ℂ[X]),
          (∑ j ∈ s, f j).map g = ∑ j ∈ s, (f j).map g := by
        intro s f g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hU_eq, hmap_sum, Multiset.prod_sum, _root_.Polynomial.eval_prod, norm_prod,
        ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [Multiset.map_replicate, Multiset.prod_replicate, _root_.Polynomial.eval_pow,
        _root_.Polynomial.eval_sub, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C,
        norm_pow, ← pow_mul, w]
      rw [mul_comm (ν j) 2, pow_mul, norm_exp_I_mul_sub_exp_I_mul_sq, ← pow_mul]
    rw [hp_re, hq_split, _root_.Polynomial.eval_mul, norm_mul, mul_pow, hU_norm_sq, hq₁_norm]

/-- **Four-way scalar Fejér–Riesz positivity and factorization equivalence (`List.TFAE`)**:
1. `(unitCircleEval p z).im = 0 ∧ 0 ≤ (unitCircleEval p z).re` for all `‖z‖ = 1`;
2. `0 ≤ scalarLaurentSeqRep p` on `ℓ²(ℤ, ℂ)`;
3. `0 ≤ scalarToeplitzSeqOp p` on `ℓ²(ℕ, ℂ)`;
4. `∃ q : ℂ[X], star q.toLaurent * q.toLaurent = p`. -/
theorem scalar_fejerRiesz_tfae (p : ℂ[T;T⁻¹]) :
    [∀ z : ℂ, ‖z‖ = 1 → (unitCircleEval p z).im = 0 ∧ 0 ≤ (unitCircleEval p z).re,
      0 ≤ scalarLaurentSeqRep p,
      0 ≤ scalarToeplitzSeqOp p,
      ∃ q : ℂ[X], star q.toLaurent * q.toLaurent = p].TFAE := by
  have htfae := scalarToeplitzSeqOp_nonneg_tfae p
  tfae_have 1 ↔ 2 := htfae.out 1 3
  tfae_have 2 ↔ 3 := htfae.out 3 4
  tfae_have 1 → 4 := fun hpos ↦ by
    obtain ⟨q, _, hq_fac, _⟩ :=
      exists_toLaurent_star_mul_self (laurentNatDegree_le_iff_abs.mp (le_refl _)) hpos
    exact ⟨q, hq_fac⟩
  tfae_have 4 → 1 := by
    rintro ⟨q, rfl⟩ z hz
    rw [unitCircleEval_star_mul_self hz, unitCircleEval_toLaurent, RCLike.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, sq_nonneg _⟩
  tfae_finish

end PaperLib.LaurentPolynomial

/-! ### 3. Range Density of Zero-Free Disc Polynomials and Shift Counterexample -/

namespace PaperLib.LaurentPolynomial

open _root_.LaurentPolynomial

/-- Multiplicativity of `scalarToeplitzSeqOp` on analytic polynomials `q₁, q₂ : ℂ[X]`. -/
theorem scalarToeplitzSeqOp_toLaurent_mul (q₁ q₂ : ℂ[X]) :
    scalarToeplitzSeqOp (q₁ * q₂).toLaurent =
      scalarToeplitzSeqOp q₁.toLaurent ∘L scalarToeplitzSeqOp q₂.toLaurent := by
  rw [map_mul]
  exact (scalarToeplitzSeqOp_comp_of_coeff_neg_eq_zero q₁.toLaurent fun _ hk ↦
    coeff_toLaurent_eq_zero_of_neg q₂ hk).symm

/-- `TauCeti.toeplitz (laurentToCircleLinf p)` has dense range in `TauCeti.HardySpace` if and
only if `scalarToeplitzSeqOp p` has dense range in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem denseRange_toeplitz_laurentToCircleLinf_iff (p : ℂ[T;T⁻¹]) :
    DenseRange (TauCeti.toeplitz (laurentToCircleLinf p)) ↔
      DenseRange (scalarToeplitzSeqOp p) := by
  let e := TauCeti.hardyBasis.repr
  refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · have hcomp :
        ⇑(scalarToeplitzSeqOp p) =
          ⇑e ∘ ⇑(TauCeti.toeplitz (laurentToCircleLinf p)) ∘ ⇑e.symm := by
      rw [← conj_hardyBasis_repr_toeplitz_laurentToCircleLinf p]
      rfl
    rw [hcomp]
    exact e.surjective.denseRange.comp
      (hd.comp e.symm.surjective.denseRange
        (TauCeti.toeplitz (laurentToCircleLinf p)).continuous)
      e.continuous
  · have hcomp :
        ⇑(TauCeti.toeplitz (laurentToCircleLinf p)) =
          ⇑e.symm ∘ ⇑(scalarToeplitzSeqOp p) ∘ ⇑e := by
      ext f
      simp only [Function.comp_apply, e]
      rw [← hardyBasis_repr_toeplitz_laurentToCircleLinf, LinearIsometryEquiv.symm_apply_apply]
    rw [hcomp]
    exact e.symm.surjective.denseRange.comp
      (hd.comp e.surjective.denseRange (scalarToeplitzSeqOp p).continuous)
      e.symm.continuous

/-- For any analytic polynomial `q : ℂ[X]`, `TauCeti.toeplitz (laurentToCircleLinf q.toLaurent)`
acts on `TauCeti.HardySpace` as uncompressed pointwise multiplication by
`laurentToCircleLinf q.toLaurent`. -/
theorem coe_toeplitz_toLaurent_apply (q : ℂ[X]) (f : TauCeti.HardySpace) :
    (TauCeti.toeplitz (laurentToCircleLinf q.toLaurent) f :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      laurentToCircleLinf q.toLaurent •
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  induction q using _root_.Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, laurentToCircleLinf_add, map_add, add_apply, Submodule.coe_add, h₁, h₂]
    conv_rhs =>
      rw [← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_add, add_apply,
        Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply]
  | monomial n c =>
    rw [_root_.Polynomial.toLaurent_C_mul_T, laurentToCircleLinf_C_mul_T, map_smul, smul_apply,
      Submodule.coe_smul, TauCeti.coe_toeplitz_fourierLp_natCast_apply]
    conv_rhs =>
      rw [← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_smul, smul_apply,
        Lp.multiplicationOperator_apply]

/-- Explicit identification of the range $\mathrm{Ran}\,T_q = q(z) H^2(\mathbb{T})$ in
`TauCeti.HardySpace` for any analytic polynomial `q : ℂ[X]`. -/
theorem range_toeplitz_toLaurent_eq (q : ℂ[X]) :
    Set.range (TauCeti.toeplitz (laurentToCircleLinf q.toLaurent)) =
      {g : TauCeti.HardySpace | ∃ f : TauCeti.HardySpace,
        (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
          laurentToCircleLinf q.toLaurent •
            (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))} := by
  ext g
  refine ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, coe_toeplitz_toLaurent_apply q f⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, Subtype.ext ((coe_toeplitz_toLaurent_apply q f).trans hf.symm)⟩

private lemma denseRange_unilateralShift_sub_smul {r : ℂ} (hr : 1 ≤ ‖r‖) :
    DenseRange ⇑(CStarAlgebra.shiftOp ℂ -
      r • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
  set A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := CStarAlgebra.shiftOp ℂ - r • 1
  have hrange : Set.range ⇑A = (A.range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := rfl
  rw [DenseRange, hrange, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, A.orthogonal_range, Submodule.eq_bot_iff]
  intro ξ hξ
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hξ
  have hadj : A† = CStarAlgebra.shiftAdjOp ℂ - star r • 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, show A = CStarAlgebra.shiftOp ℂ - r • 1 from rfl,
      star_sub, CStarAlgebra.star_shiftOp, star_smul, star_one]
  rw [hadj, sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hξ
  have hrec : ∀ n : ℕ, ξ n = (star r) ^ n * ξ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : ξ (n + 1) = star r * ξ n := by
        simpa [CStarAlgebra.shiftAdjOp_apply, FunLike.coe_smul, smul_eq_mul] using
          congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g n) hξ
      rw [hn, ih, pow_succ', mul_assoc]
  have hle : ∀ n : ℕ, ‖ξ 0‖ * ‖ξ 0‖ ≤ ‖⟪ξ n, ξ n⟫_ℂ‖ := fun n ↦ by
    have hnorm_ge : ‖ξ 0‖ ≤ ‖ξ n‖ := by
      rw [hrec n, norm_mul, norm_pow, norm_star]
      calc
        ‖ξ 0‖ = 1 * ‖ξ 0‖ := (one_mul _).symm
        _ ≤ ‖r‖ ^ n * ‖ξ 0‖ :=
            mul_le_mul_of_nonneg_right (one_le_pow₀ hr) (norm_nonneg _)
    have hinner_norm : ‖⟪ξ n, ξ n⟫_ℂ‖ = ‖ξ n‖ * ‖ξ n‖ := by
      rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj]
    rw [hinner_norm]
    exact mul_self_le_mul_self (norm_nonneg _) hnorm_ge
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ‖⟪ξ n, ξ n⟫_ℂ‖) Filter.atTop (nhds 0) :=
    (lp.hasSum_inner (G := fun _ : ℕ ↦ ℂ) (𝕜 := ℂ) ξ ξ).summable.norm.tendsto_atTop_zero
  have hle0 : ‖ξ 0‖ * ‖ξ 0‖ ≤ 0 := ge_of_tendsto' hlim hle
  have hξ0 : ξ 0 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (ξ 0)])
  ext n
  rw [hrec n, hξ0, mul_zero]
  rfl

private lemma denseRange_scalarToeplitzSeqOp_of_natDegree :
    ∀ (d : ℕ) {q : ℂ[X]},
      q.natDegree = d → (∀ z : ℂ, ‖z‖ < 1 → q.eval z ≠ 0) →
      DenseRange (scalarToeplitzSeqOp q.toLaurent)
  | 0, q, hdeg, hq => by
      have hq_C : q = _root_.Polynomial.C (q.eval 0) := by
        rw [← _root_.Polynomial.coeff_zero_eq_eval_zero]
        exact _root_.Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have hc0 : q.eval 0 ≠ 0 := hq 0 (by simp)
      rw [hq_C, _root_.Polynomial.toLaurent_C, scalarToeplitzSeqOp_C]
      refine Function.Surjective.denseRange fun y ↦ ⟨(q.eval 0)⁻¹ • y, ?_⟩
      rw [smul_apply, one_apply_eq_self, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  | m + 1, q, hdeg, hq => by
      have hpos : 0 < q.natDegree := by omega
      obtain ⟨r, hr_root⟩ :=
        Complex.exists_root (_root_.Polynomial.natDegree_pos_iff_degree_pos.mp hpos)
      rw [_root_.Polynomial.IsRoot.def] at hr_root
      have hr_ge : 1 ≤ ‖r‖ := by
        by_contra hlt
        exact hq r (lt_of_not_ge hlt) hr_root
      obtain ⟨q₁, hq_fac⟩ := _root_.Polynomial.dvd_iff_isRoot.mpr hr_root
      have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hdeg
      have hlin_ne : _root_.Polynomial.X - _root_.Polynomial.C r ≠ 0 :=
        _root_.Polynomial.X_sub_C_ne_zero r
      have hq₁_ne : q₁ ≠ 0 := right_ne_zero_of_mul (hq_fac ▸ hq_ne)
      have hq₁_deg : q₁.natDegree = m := by
        have hnd : q.natDegree = 1 + q₁.natDegree := by
          rw [hq_fac, _root_.Polynomial.natDegree_mul hlin_ne hq₁_ne,
            _root_.Polynomial.natDegree_X_sub_C]
        omega
      have hq₁_nz : ∀ z : ℂ, ‖z‖ < 1 → q₁.eval z ≠ 0 := fun z hz h0 ↦
        hq z hz (by simp [hq_fac, h0])
      have hd₁ := denseRange_scalarToeplitzSeqOp_of_natDegree m hq₁_deg hq₁_nz
      have hlin_op :
          scalarToeplitzSeqOp (_root_.Polynomial.X - _root_.Polynomial.C r).toLaurent =
            CStarAlgebra.shiftOp ℂ - r • 1 := by
        have hX : (_root_.Polynomial.X : ℂ[X]).toLaurent = T (1 : ℤ) := by simp
        rw [map_sub, hX, _root_.Polynomial.toLaurent_C, map_sub,
          show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, scalarToeplitzSeqOp_T_natCast 1, pow_one,
          scalarToeplitzSeqOp_C]
      rw [hq_fac, scalarToeplitzSeqOp_toLaurent_mul, hlin_op]
      exact (denseRange_unilateralShift_sub_smul hr_ge).comp hd₁
        (CStarAlgebra.shiftOp ℂ - r • 1).continuous

/-- **Dense range of zero-free disc polynomial Toeplitz operators on `ℓ²(ℕ, ℂ)`**: if `q : ℂ[X]`
satisfies `q.eval z ≠ 0` for every `z : ℂ` with `‖z‖ < 1`, then `scalarToeplitzSeqOp q.toLaurent`
has dense range in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem denseRange_scalarToeplitzSeqOp_of_eval_ne_zero {q : ℂ[X]}
    (hq : ∀ z : ℂ, ‖z‖ < 1 → q.eval z ≠ 0) :
    DenseRange (scalarToeplitzSeqOp q.toLaurent) :=
  denseRange_scalarToeplitzSeqOp_of_natDegree q.natDegree rfl hq

/-- **Dense range of zero-free disc polynomial Toeplitz operators on `TauCeti.HardySpace`**: if
`q : ℂ[X]` satisfies `q.eval z ≠ 0` for every `z : ℂ` with `‖z‖ < 1`, then
`TauCeti.toeplitz (laurentToCircleLinf q.toLaurent)` has dense range in `TauCeti.HardySpace`. -/
theorem denseRange_toeplitz_of_eval_ne_zero {q : ℂ[X]}
    (hq : ∀ z : ℂ, ‖z‖ < 1 → q.eval z ≠ 0) :
    DenseRange (TauCeti.toeplitz (laurentToCircleLinf q.toLaurent)) :=
  (denseRange_toeplitz_laurentToCircleLinf_iff q.toLaurent).mpr
    (denseRange_scalarToeplitzSeqOp_of_eval_ne_zero hq)

/-! #### Sharpness of Disc Nonvanishing: Inner Shift Factor $q(X) = X$ -/

/-- The non-outer polynomial $q(X) = X$ satisfies $\overline{q}\,q = 1$ in `ℂ[T;T⁻¹]` while
vanishing at `0` inside the open unit disc. -/
theorem star_toLaurent_X_mul_self :
    star (_root_.Polynomial.X : ℂ[X]).toLaurent * (_root_.Polynomial.X : ℂ[X]).toLaurent = 1 := by
  have hX : (_root_.Polynomial.X : ℂ[X]).toLaurent = T (1 : ℤ) := by simp
  rw [hX, star_T, ← T_add, neg_add_cancel, T_zero]

/-- Sharpness of the zero-free disc condition on `ℓ²(ℕ, ℂ)`: for $q(X) = X$,
`scalarToeplitzSeqOp X.toLaurent` is the unilateral right shift and does not have dense range. -/
theorem not_denseRange_scalarToeplitzSeqOp_X :
    ¬ DenseRange (scalarToeplitzSeqOp (_root_.Polynomial.X : ℂ[X]).toLaurent) := by
  have hX :
      scalarToeplitzSeqOp (_root_.Polynomial.X : ℂ[X]).toLaurent = CStarAlgebra.shiftOp ℂ := by
    have hT : (_root_.Polynomial.X : ℂ[X]).toLaurent = T ((1 : ℕ) : ℤ) := by simp
    rw [hT, scalarToeplitzSeqOp_T_natCast 1, pow_one]
  have hrange :
      Set.range ⇑(CStarAlgebra.shiftOp ℂ) =
        ((CStarAlgebra.shiftOp ℂ).range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    rfl
  rw [hX, DenseRange, hrange,
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    (CStarAlgebra.shiftOp ℂ).orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint,
    CStarAlgebra.star_shiftOp]
  intro hbot
  have he0_ker : lp.single 2 (0 : ℕ) (1 : ℂ) ∈ (CStarAlgebra.shiftAdjOp ℂ).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    ext n
    rw [CStarAlgebra.shiftAdjOp_apply, lp.coeFn_single, Pi.single_eq_of_ne (Nat.succ_ne_zero n)]
    rfl
  rw [hbot, Submodule.mem_bot] at he0_ker
  exact one_ne_zero (α := ℂ)
    (by simpa using congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) he0_ker)

/-- Sharpness of the zero-free disc condition on `TauCeti.HardySpace`: for $q(X) = X$,
`TauCeti.toeplitz (laurentToCircleLinf X.toLaurent)` does not have dense range. -/
theorem not_denseRange_toeplitz_X :
    ¬ DenseRange (TauCeti.toeplitz (laurentToCircleLinf (_root_.Polynomial.X : ℂ[X]).toLaurent))
      := by
  rw [denseRange_toeplitz_laurentToCircleLinf_iff]
  exact not_denseRange_scalarToeplitzSeqOp_X

end PaperLib.LaurentPolynomial

end
