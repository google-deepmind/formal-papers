module

public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Polynomial
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment

import Mathlib.Tactic.FieldSimp

/-!
# Askey–Wilson Canonical Monic Eigenpolynomials and Three-Term Recurrence

Algebraic spectral theory of `Polynomial.awDiffOp`, cubic Askey–Wilson relation, monic
eigenpolynomials `Polynomial.awEigenPoly`, and explicit three-term recurrence (`awRecB`, `awRecC`).

## Main declarations

* `Polynomial.AWQuintic.quartic_ofRoots`, `Polynomial.eval_awDiffOp_awCoord`,
  `Polynomial.awDiffOp_ofRoots_eq_smul_askeyWilsonOp`, `Polynomial.awDiffOp_awBasis`,
  `Polynomial.awDiffOp_awPoly`, `Polynomial.awDiffOp_monicAWPoly`.
* `Polynomial.awDiffOp_cubic_zero`, `Polynomial.awDiffOp_cubic_relation`,
  `Polynomial.awDiffOp_cubic_eigenpoly`, `Polynomial.awDiffOp_eigenpoly_of_threeTerm_step`.
* `Polynomial.awDiffOp_eigenval_ne`, `Polynomial.exists_monic_awDiffOp_eigenpoly_step`,
  `Polynomial.existsUnique_monic_awDiffOp_eigenpoly`, `Polynomial.awEigenPoly`,
  `Polynomial.awEigenPoly_eq_monicAWPoly`, `Polynomial.awEigenPoly_rev_inv`,
  `Polynomial.map_awEigenPoly`, `Polynomial.awDeriv_iterate_awEigenPoly`,
  `Polynomial.awDeriv_awEigenPoly`.
* `Polynomial.awRecB`, `Polynomial.awRecC`, `Polynomial.AWQuintic.phiPoly_ofRoots`,
  `Polynomial.AWQuintic.phiPoly_shift`, `Polynomial.awEigenPoly_threeTerm_zero`,
  `Polynomial.awEigenPoly_threeTerm`, `Polynomial.awEigenPoly_eq_monicThreeTerm`.

## Formalization notes

None.

## References

* K. Castillo, D. Mbouna, *Proof of two conjectures on Askey-Wilson polynomials*,
  arXiv:2202.02637 (2022) (source licensed under CC0 1.0).
-/
public section

open PaperLib.Polynomial
namespace Polynomial
open scoped Polynomial
section PrivateHelpers
private lemma aw_quartic_eq {K : Type*} [Field K] (A : AWQuintic K) (z : K) :
    A.quartic z = A.a0 - A.a1 * z + A.a2 * z ^ 2 - A.a3 * z ^ 3 + A.a4 * z ^ 4 := rfl

private lemma aw_ofRoots_eq {K : Type*} [Field K] (a0 a b c d : K) :
    AWQuintic.ofRoots a0 a b c d = ⟨a0, a0 * (a + b + c + d),
      a0 * (a * b + a * c + a * d + b * c + b * d + c * d),
      a0 * (a * b * c + a * b * d + a * c * d + b * c * d), a0 * (a * b * c * d)⟩ := rfl

private lemma aw_eigenval_eq {K : Type*} [Field K] (r : K) (A : AWQuintic K) (n : ℕ) :
    A.eigenval r n = 4 * r ^ 2 / (1 - r ^ 2) ^ 2 * (1 - (r ^ 2)⁻¹ ^ n) *
      (A.a0 - A.a4 * (r ^ 2) ^ (n - 1)) := rfl

private lemma aw_shift_eq {K : Type*} [Field K] (r : K) (A : AWQuintic K) (s : ℤ) : A.shift r s =
    ⟨A.a0, r ^ s * A.a1, r ^ (2 * s) * A.a2, r ^ (3 * s) * A.a3, r ^ (4 * s) * A.a4⟩ := rfl

private lemma aw_phiPoly_eq {K : Type*} [Field K] (A : AWQuintic K) (t : K) : A.phiPoly t =
    A.a0 ^ 3 - A.a0 ^ 2 * A.a2 * t + A.a0 * (A.a1 * A.a3 - A.a0 * A.a4) * t ^ 2 -
      (A.a1 ^ 2 * A.a4 + A.a0 * A.a3 ^ 2 - 2 * A.a0 * A.a2 * A.a4) * t ^ 3 +
      A.a4 * (A.a1 * A.a3 - A.a0 * A.a4) * t ^ 4 - A.a2 * A.a4 ^ 2 * t ^ 5 +
      A.a4 ^ 3 * t ^ 6 := rfl

private lemma sq_ne_one_of_pow {K : Type*} [Field K] {r : K}
    (h : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) : r ^ 2 ≠ 1 := by simpa only [pow_one] using h 1 le_rfl

private lemma awCoord_mul_inv {K : Type*} [Field K] (a b : K) :
    awCoord (a * b⁻¹) = awCoord (a⁻¹ * b) := by rw [← awCoord_inv (a * b⁻¹), mul_inv, inv_inv]

private lemma map_nz {K L : Type*} [Field K] [Field L] (φ : K →+* L) {x : K} (hx : x ≠ 0) :
    φ x ≠ 0 := fun h ↦ hx (φ.injective (h.trans (map_zero φ).symm))

private lemma awDiffOp_C_mul {K : Type*} [Field K] [CharZero K] (r c : K) (A : AWQuintic K)
    (p : K[X]) : awDiffOp r A (C c * p) = C c * awDiffOp r A p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

private lemma awDeriv_C_mul_iterate {K : Type*} [Field K] [CharZero K] (r c : K) (p : K[X])
    (m : ℕ) : (awDeriv r)^[m] (C c * p) = C c * (awDeriv r)^[m] p := by
  induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', ih]

private lemma awShift_nonresonant {K : Type*} [Field K] {r : K} {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) (k m : ℕ) :
    (A.shift r k).a0 ≠ (A.shift r k).a4 * (r ^ 2) ^ m := by
  rw [aw_shift_eq]; dsimp only
  rw [show r ^ (4 * (k : ℤ)) = (r ^ 2) ^ (2 * k) by
      rw [show (4 * (k : ℤ)) = ((2 * (2 * k) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul],
    mul_comm ((r ^ 2) ^ (2 * k)), mul_assoc, ← pow_add]; exact hA _

private lemma awGamma_all_ne_zero {K : Type*} [Field K] {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) (m : ℕ) (hm : 1 ≤ m) : awGamma r m ≠ 0 :=
  awGamma_ne_zero hr0 (sq_ne_one_of_pow hr_pow) (pow_mul r 2 m ▸ hr_pow m hm)

private lemma awGammaFact_all_ne_zero {K : Type*} [Field K] {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) (n : ℕ) : awGammaFact r n ≠ 0 :=
  awGammaFact_ne_zero hr0 (sq_ne_one_of_pow hr_pow) fun m hm _ ↦ pow_mul r 2 m ▸ hr_pow m hm

private lemma natDegree_le_of_degree_lt_coe {K : Type*} [Field K] {p : K[X]} {k : ℕ}
    (hp : p.degree < ((k + 1 : ℕ) : WithBot ℕ)) : p.natDegree ≤ k := by
  by_cases h0 : p = 0; · simp [h0]
  · rw [degree_eq_natDegree h0, Nat.cast_lt] at hp; omega

private lemma awDeriv_deg_zero_eq_C {K : Type*} [Field K] [CharZero K] {r : K}
    (hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0) {p : K[X]} (hp : p.natDegree = 1) (hp0 : p ≠ 0) :
    awDeriv r p = C (awGamma r 1 * p.leadingCoeff) := by
  have hd : (awDeriv r p).natDegree = 0 := by
    rw [natDegree_awDeriv hp0 (by omega) (hp ▸ hγ 1 le_rfl), hp]
  rw [eq_C_of_natDegree_eq_zero hd]; congr 1
  rw [← hd, ← leadingCoeff, leadingCoeff_awDeriv hp0 (by omega) (hp ▸ hγ 1 le_rfl), hp]

private lemma degree_sub_natDeg_lt {K : Type*} [Field K] {p q : K[X]} {k : ℕ}
    (hp : p.natDegree ≤ k) (hq : q.natDegree = k) (hq0 : q ≠ 0) :
    (p - C (p.coeff k * q.leadingCoeff⁻¹) * q).degree < (k : WithBot ℕ) := by
  refine lt_of_le_of_ne ((degree_sub_le _ _).trans (max_le (degree_le_natDegree.trans
    (Nat.cast_le.mpr hp)) (degree_le_natDegree.trans (Nat.cast_le.mpr
      ((natDegree_C_mul_le _ _).trans hq.le))))) fun heq ↦ ?_
  have hne : p - C (p.coeff k * q.leadingCoeff⁻¹) * q ≠ 0 :=
    fun h0 ↦ by rw [h0, degree_zero] at heq; exact absurd heq WithBot.bot_ne_coe
  exact leadingCoeff_ne_zero.mpr hne (by rw [leadingCoeff, natDegree_eq_of_degree_eq_some heq,
    coeff_sub, coeff_C_mul, show q.coeff k = q.leadingCoeff by rw [← hq, coeff_natDegree],
    mul_assoc, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hq0), mul_one, sub_self])
end PrivateHelpers
/-! ### Section 1: Laurent `z`-Shift Representation and Action on `awBasis` and `awPoly` -/
section LaurentAndBasis
variable {K : Type*} [Field K]
/-- Factored form of the characteristic quartic `P_A(z)` for `AWQuintic.ofRoots a0 a b c d`. -/
theorem AWQuintic.quartic_ofRoots (a0 a b c d z : K) : (AWQuintic.ofRoots a0 a b c d).quartic z =
    a0 * (1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z) := by
  rw [aw_quartic_eq, aw_ofRoots_eq]; ring

private lemma awCoord_valid_seven {r z : K} (hr0 : r ≠ 0)
    (hz : z ∉ ({0, 1, -1, r, -r, r⁻¹, -r⁻¹} : Set K)) :
    z ≠ 0 ∧ z ^ 2 ≠ 1 ∧ r * z ≠ 0 ∧ (r * z) ^ 2 ≠ 1 ∧ r⁻¹ * z ≠ 0 ∧ (r⁻¹ * z) ^ 2 ≠ 1 ∧
      1 - z ^ 2 ≠ 0 ∧ 1 - r ^ 2 * z ^ 2 ≠ 0 ∧ 1 - z⁻¹ ^ 2 ≠ 0 ∧ 1 - r ^ 2 * z⁻¹ ^ 2 ≠ 0 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  rcases hz with ⟨hz0, _, _, _, _, hzri, hzmri⟩
  have hsq : ∀ {w a : K}, a ≠ 0 → w ≠ a⁻¹ → w ≠ -a⁻¹ → (a * w) ^ 2 ≠ 1 := fun {w a} ha h1 h2 ↦ by
    rw [ne_eq, sq_eq_one_iff]; rintro (h | h)
    · exact h1 (mul_left_cancel₀ ha (by rw [h, mul_inv_cancel₀ ha]))
    · exact h2 (mul_left_cancel₀ ha (by rw [h, mul_neg, mul_inv_cancel₀ ha]))
  have hz2 : z ^ 2 ≠ 1 := by simpa using hsq one_ne_zero (by simpa) (by simpa)
  have hrz2 := hsq hr0 hzri hzmri; have hriz2 := hsq (inv_ne_zero hr0) (by simpa) (by simpa)
  exact ⟨hz0, hz2, mul_ne_zero hr0 hz0, hrz2, mul_ne_zero (inv_ne_zero hr0) hz0, hriz2,
    sub_ne_zero.mpr hz2.symm, mul_pow r z 2 ▸ sub_ne_zero.mpr hrz2.symm,
    by rw [ne_eq, sub_eq_zero, eq_comm, inv_pow, inv_eq_one]; exact hz2,
    by rw [ne_eq, sub_eq_zero, eq_comm, show r ^ 2 * z⁻¹ ^ 2 = ((r⁻¹ * z) ^ 2)⁻¹ by
      rw [mul_pow, inv_pow, mul_inv, inv_pow, inv_inv], inv_eq_one]; exact hriz2⟩
section CharZero1
variable [CharZero K]
/-- Laurent `z`-shift evaluation of `awDiffOp r A` at `awCoord z = (z + z⁻¹) / 2`. -/
theorem eval_awDiffOp_awCoord {r z : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1)
    (hz : z ∉ ({0, 1, -1, r, -r, r⁻¹, -r⁻¹} : Set K)) (A : AWQuintic K) (y : K[X]) :
    (awDiffOp r A y).eval (awCoord z) = let q := r ^ 2; -(4 * q / (1 - q) ^ 2) *
      (A.quartic z / ((1 - z ^ 2) * (1 - q * z ^ 2)) *
          (y.eval (awCoord (q * z)) - y.eval (awCoord z)) +
        A.quartic z⁻¹ / ((1 - z⁻¹ ^ 2) * (1 - q * z⁻¹ ^ 2)) *
          (y.eval (awCoord (q⁻¹ * z)) - y.eval (awCoord z))) := by
  rcases awCoord_valid_seven hr0 hz with ⟨hz0, hz2, hrz0, hrz2, hriz0, hriz2, h1z, h1qz, h1zi, h⟩
  have hq1 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr2.symm
  rw [awDiffOp_apply, eval_add, eval_mul, eval_mul, eval_awAvg_awCoord hr0 hz0,
    eval_awDeriv_awCoord hr0 hr2 hz0 (awCoord_mul_ne_awCoord_inv_mul hr0 hr2 hz0 hz2),
    eval_awDeriv_awCoord hr0 hr2 hrz0 (awCoord_mul_ne_awCoord_inv_mul hr0 hr2 hrz0 hrz2),
    eval_awDeriv_awCoord hr0 hr2 hriz0 (awCoord_mul_ne_awCoord_inv_mul hr0 hr2 hriz0 hriz2)]
  simp only [show r * (r * z) = r ^ 2 * z by ring, inv_mul_cancel_left₀ hr0,
    mul_inv_cancel_left₀ hr0, show r⁻¹ * (r⁻¹ * z) = (r ^ 2)⁻¹ * z by rw [sq, mul_inv]; ring]
  have hd : ∀ u : K, u ≠ 0 → awCoord (r * u) - awCoord (r⁻¹ * u) =
      (1 - r ^ 2) * (1 - u ^ 2) / (2 * r * u) := fun u hu ↦ by
    simp only [awCoord_def, mul_inv, inv_inv]; field_simp [hr0, hu]; ring
  have hs : ∀ u : K, u ≠ 0 → awCoord (r ^ 2 * u) - awCoord u =
      (1 - r ^ 2) * (1 - r ^ 2 * u ^ 2) / (2 * r ^ 2 * u) := fun u hu ↦ by
    simp only [awCoord_def, mul_inv]; field_simp [hr0, hu]; ring
  rw [hd z hz0, hs z hz0, show awCoord z - awCoord ((r ^ 2)⁻¹ * z) = -(awCoord (r ^ 2 * z⁻¹) -
      awCoord z⁻¹) by rw [awCoord_inv z, awCoord_mul_inv]; ring, hs z⁻¹ (inv_ne_zero hz0)]
  simp only [awDiffOpPolyF_def, awDiffOpPolyG_def, aw_quartic_eq, eval_add, eval_mul, eval_pow,
    eval_C, eval_X, awCoord_def, inv_pow]; field_simp [hr0, hz0, hq1, h1z, h1qz, h1zi, h]; ring

/-- Relation between `awDiffOp r (AWQuintic.ofRoots a0 a b c d)` and
`askeyWilsonOp a b c d (r ^ 2)`. -/
theorem awDiffOp_ofRoots_eq_smul_askeyWilsonOp {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1)
    (a0 a b c d : K) (y : K[X]) :
    awDiffOp r (AWQuintic.ofRoots a0 a b c d) y =
      C (-(4 * a0 * r ^ 2 / (1 - r ^ 2) ^ 2)) * askeyWilsonOp a b c d (r ^ 2) y := by
  refine eq_of_eval_awCoord_cofinite (S := ({0, 1, -1, r, -r, r⁻¹, -r⁻¹} : Set K)) (by simp)
    fun z hz ↦ ?_
  have hzS := hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzS
  rcases hzS with ⟨_, _, _, hzr, hznr, _, _⟩
  obtain ⟨hz0, hz2, _, _, _, _, _, h1qz, _, _⟩ := awCoord_valid_seven hr0 hz
  have hqz2 : r ^ 2 * z ^ 2 ≠ 1 := fun h ↦ h1qz (by rw [h, sub_self])
  have hz2r : z ^ 2 ≠ r ^ 2 := fun h ↦ by
    rcases eq_or_eq_neg_of_sq_eq_sq z r h with h1 | h1
    · exact hzr h1
    · exact hznr h1
  rw [eval_awDiffOp_awCoord hr0 hr2 hz, eval_mul, eval_C, awCoord_def z,
    eval_askeyWilsonOp_joukowsky a b c d (pow_ne_zero 2 hr0) y hz0 hz2 hqz2 hz2r]
  simp only [AWQuintic.quartic_ofRoots, askeyWilsonPotential_def, awCoord_def]
  have hdiv : z / r ^ 2 = (r ^ 2)⁻¹ * z := by rw [div_eq_mul_inv, mul_comm]
  rw [hdiv]
  ring

private lemma eval_awBasis_succ_awCoord {a q z : K} (hz : z ≠ 0) (m : ℕ) :
    (awBasis a q (m + 1)).eval (awCoord z) =
      (awBasis a q m).eval (awCoord z) * (1 - a * z * q ^ m) * (1 - a * z⁻¹ * q ^ m) := by
  rw [awBasis_succ_right, eval_mul, eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X,
    eval_C, awCoord_def, show q ^ (2 * m) = (q ^ m) ^ 2 by rw [mul_comm, pow_mul]]
  field_simp [hz]; ring

private lemma awBasis_shift_div {a b c d q z : K} (hq0 : q ≠ 0) (hz0 : z ≠ 0)
    (h1z : 1 - z ^ 2 ≠ 0) (h1qz : 1 - q * z ^ 2 ≠ 0) (m : ℕ) :
    (1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z) / ((1 - z ^ 2) * (1 - q * z ^ 2)) *
      ((awBasis a q (m + 1)).eval (awCoord (q * z)) - (awBasis a q (m + 1)).eval (awCoord z)) =
    (awBasis a q m).eval (awCoord z) * (1 - b * z) * (1 - c * z) * (1 - d * z) *
      (1 - a * z * q ^ m) * (-a * (1 - q * q ^ m) / (q * z)) / (1 - z ^ 2) := by
  have hshift : (1 - a * z) * (awBasis a q (m + 1)).eval (awCoord (q * z)) = (awBasis a q m).eval
      (awCoord z) * (1 - a * z * q ^ m) * (1 - a * z * q * q ^ m) * (1 - a * q⁻¹ * z⁻¹) := by
    rw [eval_awBasis_awCoord (mul_ne_zero hq0 hz0), ← mul_assoc, show (1 - a * z) *
        TauCeti.qPochhammer (a * (q * z)) q (m + 1) = TauCeti.qPochhammer (a * z) q m *
        (1 - a * z * q ^ m) * (1 - a * z * q * q ^ m) by rw [TauCeti.qPochhammer_succ,
        ← mul_assoc, show a * (q * z) = a * z * q by ring, ← TauCeti.qPochhammer_succ',
        TauCeti.qPochhammer_succ], show TauCeti.qPochhammer (a * (q * z)⁻¹) q (m + 1) =
        (1 - a * q⁻¹ * z⁻¹) * TauCeti.qPochhammer (a * z⁻¹) q m by rw [
        TauCeti.qPochhammer_succ', mul_inv, show a * (q⁻¹ * z⁻¹) * q = a * z⁻¹ by
        field_simp [hq0], ← mul_assoc], eval_awBasis_awCoord hz0]; ring
  have hdiff : (1 - a * z) * ((awBasis a q (m + 1)).eval (awCoord (q * z)) -
      (awBasis a q (m + 1)).eval (awCoord z)) = (awBasis a q m).eval (awCoord z) *
        (1 - a * z * q ^ m) * (-a * (1 - q * q ^ m) * (1 - q * z ^ 2) / (q * z)) := by
    rw [mul_sub, hshift, eval_awBasis_succ_awCoord hz0 m]; field_simp [hz0, hq0]; ring
  rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h1z h1qz) h1z]
  linear_combination congrArg ((1 - b * z) * (1 - c * z) * (1 - d * z) * (1 - z ^ 2) * ·) hdiff

/-- Two-term action of `awDiffOp r (AWQuintic.ofRoots a0 a b c d)` on `awBasis a (r ^ 2) k`. -/
theorem awDiffOp_awBasis {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (a0 a b c d : K)
    {k : ℕ} (hk : 1 ≤ k) : awDiffOp r (AWQuintic.ofRoots a0 a b c d) (awBasis a (r ^ 2) k) =
      C ((AWQuintic.ofRoots a0 a b c d).eigenval r k) * awBasis a (r ^ 2) k -
        C (a0 * (4 * r ^ 2 / (1 - r ^ 2) ^ 2 * (1 - (r ^ 2)⁻¹ ^ k) *
          (1 - a * b * (r ^ 2) ^ (k - 1)) * (1 - a * c * (r ^ 2) ^ (k - 1)) *
          (1 - a * d * (r ^ 2) ^ (k - 1)))) * awBasis a (r ^ 2) (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; simp only [Nat.add_sub_cancel]
  refine eq_of_eval_awCoord_cofinite (S := ({0, 1, -1, r, -r, r⁻¹, -r⁻¹} : Set K)) (by simp)
    fun z hz ↦ ?_
  obtain ⟨hz0, _, _, _, _, _, h1z, h1qz, h1zi, h1qzi⟩ := awCoord_valid_seven hr0 hz
  set q := r ^ 2; set t := q ^ m
  have hq0 : q ≠ 0 := pow_ne_zero 2 hr0; have ht0 : t ≠ 0 := pow_ne_zero m hq0
  have hp := awBasis_shift_div (a := a) (b := b) (c := c) (d := d) hq0 hz0 h1z h1qz m
  have hm := awBasis_shift_div (a := a) (b := b) (c := c) (d := d) hq0 (inv_ne_zero hz0)
    h1zi h1qzi m; rw [awCoord_inv, awCoord_mul_inv] at hm
  have h_in : (1 - b * z) * (1 - c * z) * (1 - d * z) * (1 - a * z * t) * (-a * (1 - q * t) /
      (q * z)) / (1 - z ^ 2) + (1 - b * z⁻¹) * (1 - c * z⁻¹) * (1 - d * z⁻¹) *
      (1 - a * z⁻¹ * t) * (-a * (1 - q * t) / (q * z⁻¹)) / (1 - z⁻¹ ^ 2) = -(1 - (q * t)⁻¹) *
      ((1 - a * b * c * d * t) * (1 - a * z * t) * (1 - a * z⁻¹ * t) -
        (1 - a * b * t) * (1 - a * c * t) * (1 - a * d * t)) := by
    rw [show 1 - z⁻¹ ^ 2 = -(1 - z ^ 2) * (z ^ 2)⁻¹ by rw [inv_pow]; field_simp [hz0]; ring]
    field_simp [hq0, hz0, ht0, h1z]; ring
  rw [eval_awDiffOp_awCoord hr0 hr2 hz]; dsimp only
  rw [AWQuintic.quartic_ofRoots, AWQuintic.quartic_ofRoots, aw_eigenval_eq, aw_ofRoots_eq]
  simp only [Nat.add_sub_cancel, eval_sub, eval_mul, eval_C]
  rw [mul_assoc a0, mul_assoc a0, mul_assoc a0, mul_div_assoc a0, mul_assoc a0, hp, mul_assoc a0,
    mul_assoc a0, mul_assoc a0, mul_div_assoc a0, mul_assoc a0, hm,
    eval_awBasis_succ_awCoord hz0 m,
    show (r ^ 2)⁻¹ ^ (m + 1) = (q * t)⁻¹ by dsimp [q, t]; rw [inv_pow, pow_succ']]
  linear_combination congrArg (-(4 * q / (1 - q) ^ 2) * a0 * (awBasis a q m).eval (awCoord z) *
    ·) h_in

/-- `awPoly a b c d (r ^ 2) n` is an eigenpolynomial of `awDiffOp r (ofRoots a0 a b c d)`. -/
theorem awDiffOp_awPoly {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    (a0 a b c d : K) (n : ℕ) :
    awDiffOp r (AWQuintic.ofRoots a0 a b c d) (awPoly a b c d (r ^ 2) n) =
      C ((AWQuintic.ofRoots a0 a b c d).eigenval r n) * awPoly a b c d (r ^ 2) n := by
  set q := r ^ 2; let A := AWQuintic.ofRoots a0 a b c d; have hr2 := sq_ne_one_of_pow hr_pow
  have hq0 : q ≠ 0 := pow_ne_zero 2 hr0; have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr hr2.symm
  let P := @TauCeti.qPochhammer K _
  let w : ℕ → K := fun k ↦ (P (q⁻¹ ^ n) q k * P (a * b * c * d * q ^ (n - 1)) q k / P q q k) *
    P (a * b * q ^ k) q (n - k) * P (a * c * q ^ k) q (n - k) * P (a * d * q ^ k) q (n - k) *
    q ^ k
  let β : ℕ → K := fun k ↦ a0 * (4 * q / (1 - q) ^ 2 * (1 - q⁻¹ ^ k) *
    (1 - a * b * q ^ (k - 1)) * (1 - a * c * q ^ (k - 1)) * (1 - a * d * q ^ (k - 1)))
  have hrec : ∀ j < n, w (j + 1) * β (j + 1) = w j * (A.eigenval r j - A.eigenval r n) := by
    intro j hj; set u := q ^ j; set v := q ^ (n - j)
    have hst : ∀ x : K, TauCeti.qPochhammer (x * u) q (n - j) =
        (1 - x * u) * TauCeti.qPochhammer (x * q ^ (j + 1)) q (n - (j + 1)) := fun x ↦ by
      rw [show n - j = (n - (j + 1)) + 1 by omega, TauCeti.qPochhammer_succ', pow_succ q j,
        mul_assoc]
    dsimp only [w, β, P]; rw [TauCeti.qPochhammer_succ (q⁻¹ ^ n),
      TauCeti.qPochhammer_succ (a * b * c * d * q ^ (n - 1)),
      TauCeti.qPochhammer_succ q, hst (a * b), hst (a * c), hst (a * d),
      Nat.add_sub_cancel, ← neg_sub (A.eigenval r n), eigenval_sub hr0 hr2 A hj.le,
      show A = AWQuintic.ofRoots a0 a b c d from rfl, aw_ofRoots_eq]
    have hu0 : u ≠ 0 := pow_ne_zero j hq0; have hv0 : v ≠ 0 := pow_ne_zero (n - j) hq0
    have h1uq : 1 - q * u ≠ 0 :=
      sub_ne_zero.mpr (by rw [← pow_succ']; exact (hr_pow _ (by omega)).symm)
    have hqn : q ^ n = v * u := by dsimp [v, u]; rw [← pow_add, Nat.sub_add_cancel hj.le]
    have hqnm1 : q ^ (n - 1) = v * u * q⁻¹ := by
      rw [← hqn, show q ^ n = q ^ (n - 1) * q by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
        mul_assoc, mul_inv_cancel₀ hq0, mul_one]
    have hsc : (1 - q⁻¹ ^ n * u) * (1 - a * b * c * d * q ^ (n - 1) * u) / (1 - q * u) *
        (q ^ (j + 1) * a0 * (4 * q / (1 - q) ^ 2 * (1 - q⁻¹ ^ (j + 1)))) = u * -(4 * q /
          (1 - q) ^ 2 * q⁻¹ ^ n * (v - 1) * (a0 - a0 * (a * b * c * d) * q ^ (n + j - 1))) := by
      rw [show q ^ (n + j - 1) = q ^ (n - 1) * u by rw [show n + j - 1 = (n - 1) + j by omega,
        pow_add], hqnm1, show q⁻¹ ^ n = (v * u)⁻¹ by rw [inv_pow, hqn], show q⁻¹ ^ (j + 1) =
        (q * u)⁻¹ by rw [inv_pow, pow_succ', mul_inv], show q ^ (j + 1) = q * u by rw [pow_succ'],
        div_mul_eq_mul_div, div_eq_iff h1uq]; field_simp [hq0, hq1, hu0, hv0]; ring
    simp only [div_eq_mul_inv, mul_inv] at hsc ⊢; linear_combination (norm := ring)
      P (q⁻¹ ^ n) q j * P (a * b * c * d * q ^ (n - 1)) q j * (P q q j)⁻¹ *
        P (a * b * q ^ (j + 1)) q (n - (j + 1)) * P (a * c * q ^ (j + 1)) q (n - (j + 1)) *
        P (a * d * q ^ (j + 1)) q (n - (j + 1)) * (1 - a * b * u) * (1 - a * c * u) *
        (1 - a * d * u) * hsc
  have hsum : awDiffOp r A (∑ k ∈ Finset.range (n + 1), C (w k) * awBasis a q k) =
      C (A.eigenval r n) * ∑ k ∈ Finset.range (n + 1), C (w k) * awBasis a q k := by
    conv_lhs => rw [Finset.sum_range_succ' _ n, map_add, map_sum, awBasis_zero, mul_one,
      show awDiffOp r A (C (w 0)) = 0 by simp [awDiffOp_apply], add_zero]
    rw [show ∑ j ∈ Finset.range n, awDiffOp r A (C (w (j + 1)) * awBasis a q (j + 1)) =
        ∑ j ∈ Finset.range n, C (w (j + 1) * A.eigenval r (j + 1)) * awBasis a q (j + 1) -
          ∑ j ∈ Finset.range n, C (w (j + 1) * β (j + 1)) * awBasis a q j by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [awDiffOp_C_mul, awDiffOp_awBasis hr0 hr2 a0 a b c d (by omega : 1 ≤ j + 1),
          Nat.add_sub_cancel, mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]; rfl,
      show ∑ j ∈ Finset.range n, C (w (j + 1) * A.eigenval r (j + 1)) * awBasis a q (j + 1) =
        (∑ j ∈ Finset.range n, C (w j * A.eigenval r j) * awBasis a q j) +
          C (w n * A.eigenval r n) * awBasis a q n by
        have h1 := Finset.sum_range_succ' (fun k ↦ C (w k * A.eigenval r k) * awBasis a q k) n
        rw [AWQuintic.eigenval_zero, mul_zero, map_zero, zero_mul, add_zero] at h1
        exact h1.symm.trans (Finset.sum_range_succ _ n), ← sub_add_eq_add_sub,
      show ∑ j ∈ Finset.range n, C (w j * A.eigenval r j) * awBasis a q j -
          ∑ j ∈ Finset.range n, C (w (j + 1) * β (j + 1)) * awBasis a q j =
        ∑ j ∈ Finset.range n, C (A.eigenval r n) * (C (w j) * awBasis a q j) by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hc := congrArg (fun t ↦ C t * awBasis a q j) (hrec j (Finset.mem_range.mp hj))
        simp only [map_mul, map_sub] at hc ⊢; linear_combination (norm := ring) (-hc)]
    conv_rhs => rw [Finset.sum_range_succ _ n, mul_add, Finset.mul_sum]
    rw [← mul_assoc, ← map_mul, mul_comm (A.eigenval r n)]
  rw [awPoly_def]
  change awDiffOp r A (C (a⁻¹ ^ n) * ∑ k ∈ Finset.range (n + 1), C (w k) * awBasis a q k) =
    C (A.eigenval r n) * (C (a⁻¹ ^ n) * ∑ k ∈ Finset.range (n + 1), C (w k) * awBasis a q k)
  rw [awDiffOp_C_mul, hsum]; ring

/-- Every `monicAWPoly a b c d (r ^ 2) n` is an eigenpolynomial of `awDiffOp r (ofRoots ...)`. -/
theorem awDiffOp_monicAWPoly {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    (a0 a b c d : K) (n : ℕ) :
    awDiffOp r (AWQuintic.ofRoots a0 a b c d) (monicAWPoly a b c d (r ^ 2) n) =
      C ((AWQuintic.ofRoots a0 a b c d).eigenval r n) * monicAWPoly a b c d (r ^ 2) n := by
  rw [monicAWPoly_def, awDiffOp_C_mul, awDiffOp_awPoly hr0 hr_pow a0 a b c d n]; ring
end CharZero1
end LaurentAndBasis
/-! ### Section 2: Cubic Askey–Wilson Relation, Monic Eigenpolynomials, and Recurrence -/
section CubicAndEigenpoly
variable {K : Type*} [Field K]
private def awCp (q : K) (A : AWQuintic K) (u : K) : K :=
  -(4 * q * A.quartic u) / ((1 - q) ^ 2 * (1 - u ^ 2) * (1 - q * u ^ 2))

private def awCd (q : K) (A : AWQuintic K) (u : K) : K :=
  -4 * u * ((A.a1 * q ^ 2 + A.a3 * q) * (u ^ 2 + 1) - (q + 1) * (A.a0 * q ^ 2 + A.a2 * q +
    A.a4) * u) / ((1 - q) ^ 2 * (u ^ 2 - q) * (q * u ^ 2 - 1))

private lemma awCd_inv {q u : K} (hu0 : u ≠ 0) (A : AWQuintic K) : awCd q A u⁻¹ = awCd q A u := by
  rw [awCd, awCd, ← mul_div_mul_left _ _ (pow_ne_zero 4 hu0)]
  congr 1 <;> (simp only [inv_pow]; field_simp [hu0]; ring)
section CharZero3
variable [CharZero K]
private lemma awCubic_hk1 {q u : K} (hq0 : q ≠ 0) (hq1 : 1 - q ≠ 0) (hu : u ≠ 0)
    (hu2q : u ^ 2 - q ≠ 0) (hqu2 : q * u ^ 2 - 1 ≠ 0) (hq3u2 : q * (q * u) ^ 2 - 1 ≠ 0)
    (A : AWQuintic K) : awCp q A u * (awCd q A (q * u) *
      (awCoord (q * u) - (q + q⁻¹) * awCoord (q * u) + awCoord u) + awCd q A u *
      (awCoord (q * u) - (q + q⁻¹) * awCoord u + awCoord u) - 2 * (A.a1 * q + A.a3) / q) = 0 := by
  have hzq1 : u ^ 2 * q - 1 ≠ 0 := by rwa [mul_comm]
  have hq3' : q ^ 3 * u ^ 2 - 1 ≠ 0 := fun h ↦ hq3u2 (by linear_combination h)
  suffices h : awCd q A (q * u) * (awCoord (q * u) - (q + q⁻¹) * awCoord (q * u) + awCoord u) +
      awCd q A u * (awCoord (q * u) - (q + q⁻¹) * awCoord u + awCoord u) -
      2 * (A.a1 * q + A.a3) / q = 0 by rw [h, mul_zero]
  simp only [awCd, awCoord_def, mul_inv]; rw [show (q * u) ^ 2 - q = q * (q * u ^ 2 - 1) by ring,
    show q * (q * u) ^ 2 - 1 = q ^ 3 * u ^ 2 - 1 by ring]
  field_simp [hq0, hq1, hu, hu2q, hqu2, hzq1, hq3']; ring

private lemma awCubic_T_plus {q z : K} (hq0 : q ≠ 0) (hq1 : 1 - q ≠ 0) (hz0 : z ≠ 0)
    (h1z : 1 - z ^ 2 ≠ 0) (hqz2 : q * z ^ 2 - 1 ≠ 0) (h1q2z2 : 1 - (q * z) ^ 2 ≠ 0)
    (A : AWQuintic K) : awCp q A z * awCp q A (q * z)⁻¹ *
      (2 * awCoord z - (q + q⁻¹) * awCoord (q * z)) = 8 * (q + 1) * A.quartic z *
        (A.a0 * q ^ 4 * z ^ 4 - A.a1 * q ^ 3 * z ^ 3 + A.a2 * q ^ 2 * z ^ 2 - A.a3 * q * z +
          A.a4) / (q * z * (1 - q) ^ 3 * (z ^ 2 - 1) * (q * z ^ 2 - 1) ^ 2) := by
  have hq2z2 : 1 - q ^ 2 * z ^ 2 ≠ 0 := by rwa [mul_pow] at h1q2z2
  have h1qz : 1 - q * z ^ 2 ≠ 0 := fun h ↦ hqz2 (by linear_combination -h)
  have hz21 : z ^ 2 - 1 ≠ 0 := fun h ↦ h1z (by linear_combination -h)
  rw [awCp, awCp, aw_quartic_eq, aw_quartic_eq]; simp only [awCoord_def, mul_inv, inv_pow, mul_pow]
  rw [show 1 - q * ((q ^ 2)⁻¹ * (z ^ 2)⁻¹) = (q * z ^ 2 - 1) / (q * z ^ 2) by field_simp [hq0, hz0],
    show 1 - (q ^ 2)⁻¹ * (z ^ 2)⁻¹ = -(1 - q ^ 2 * z ^ 2) / (q ^ 2 * z ^ 2) by
      field_simp [hq0, hz0]; ring]
  field_simp [hq0, hz0, hq1, h1z, hz21, hqz2, h1qz, hq2z2]; ring

/-- **Cubic Askey–Wilson Operator Identity** on `K[X]` for `L p = awDiffOp r A p - C c0 * p`. -/
theorem awDiffOp_cubic_zero {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (A : AWQuintic K)
    (y : K[X]) :
    let q := r ^ 2; let c0 := 4 * (q * A.a0 + A.a4) / (1 - q) ^ 2
    let L := fun p : K[X] ↦ awDiffOp r A p - C c0 * p
    let ϱ := 16 * A.a0 * A.a4 * (q + 1) ^ 2 / (q * (1 - q) ^ 2)
    let ω := 2 * (A.a1 * q + A.a3) / q
    let η := 8 * (q + 1) * (A.a0 * A.a3 * q + A.a1 * A.a4) / (q * (1 - q) ^ 2)
    L (L (X * y)) - C (q + q⁻¹) * L (X * L y) + X * L (L y) +
      C ϱ * (X * y) - C ω * L y - C η * y = 0 := by
  dsimp only; set q := r ^ 2; have hq0 : q ≠ 0 := pow_ne_zero 2 hr0
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr hr2.symm
  let S₀ : Set K := {0, 1, -1, r, -r, r⁻¹, -r⁻¹}; have hS0 : S₀.Finite := by simp [S₀]
  refine eq_of_eval_awCoord_cofinite ((hS0.union (hS0.preimage (mul_right_injective₀ hq0).injOn)
    ).union (hS0.preimage (mul_right_injective₀ (inv_ne_zero hq0)).injOn)) fun z hz ↦ ?_
  simp only [Set.mem_union, Set.mem_preimage, not_or] at hz; rcases hz with ⟨⟨hz0s, hzps⟩, hzms⟩
  have hS₀_inv : ∀ {u : K}, u ∉ S₀ → u⁻¹ ∉ S₀ := fun {u} hu hm ↦ by
    simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hm hu
    rcases hm with h | h | h | h | h | h | h <;>
      (have ht := congrArg Inv.inv h; simp only [inv_inv, inv_zero, inv_one, inv_neg] at ht;
        subst ht; simp at hu)
  obtain ⟨hz0, _, _, _, _, _, h1z, h1qz, h1zi, h1qz'⟩ := awCoord_valid_seven hr0 hz0s
  obtain ⟨_, _, _, _, _, _, h1q2z2, h1q3z2, _, _⟩ := awCoord_valid_seven hr0 hzps
  obtain ⟨_, _, _, _, _, _, h1q2zi2, h1q3zi2, _, _⟩ :=
    awCoord_valid_seven hr0 (by simpa only [mul_inv, inv_inv] using hS₀_inv hzms)
  have hneg : ∀ {x : K}, 1 - x ≠ 0 → x - 1 ≠ 0 := fun h h' ↦ h (by linear_combination -h')
  have hu2q_of : ∀ {u : K}, u ≠ 0 → 1 - q * u⁻¹ ^ 2 ≠ 0 → u ^ 2 - q ≠ 0 := fun hu h1 h ↦ h1 (by
    rw [← sub_eq_zero.mp h, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hu), sub_self])
  have hz2q := hu2q_of hz0 h1qz'; have hqz2 : q * z ^ 2 - 1 ≠ 0 := hneg h1qz
  have hzi2q := hu2q_of (inv_ne_zero hz0) (by simpa only [inv_inv] using h1qz)
  have hqzi2 : q * z⁻¹ ^ 2 - 1 ≠ 0 := hneg h1qz'
  have hk2 : ∀ {u : K}, u ≠ 0 → awCp q A u * awCp q A (q * u) *
      (awCoord (q * (q * u)) - (q + q⁻¹) * awCoord (q * u) + awCoord u) = 0 := fun {u} hu ↦ by
    rw [show awCoord (q * (q * u)) - (q + q⁻¹) * awCoord (q * u) + awCoord u = 0 by
      simp only [awCoord_def, mul_inv]; field_simp [hq0, hu]; ring, mul_zero]
  have hL : ∀ {u : K}, u ∉ S₀ → ∀ p : K[X],
      (awDiffOp r A p - C (4 * (q * A.a0 + A.a4) / (1 - q) ^ 2) * p).eval (awCoord u) =
        awCp q A u * p.eval (awCoord (q * u)) + awCp q A u⁻¹ * p.eval (awCoord (q⁻¹ * u)) +
          awCd q A u * p.eval (awCoord u) := fun {u} hu p ↦ by
    obtain ⟨hu0, _, _, _, _, _, h1u, h1qu, _, h1qu'⟩ := awCoord_valid_seven hr0 hu
    have hu2q := hu2q_of hu0 h1qu'
    change 1 - q * u ^ 2 ≠ 0 at h1qu; have h1uq : 1 - u ^ 2 * q ≠ 0 := by rwa [mul_comm]
    rw [eval_sub, eval_mul, eval_C, eval_awDiffOp_awCoord hr0 hr2 hu]; dsimp only
    have hcd : -awCp q A u - awCp q A u⁻¹ - 4 * (q * A.a0 + A.a4) / (1 - q) ^ 2 = awCd q A u := by
      rw [awCp, awCp, awCd, aw_quartic_eq, aw_quartic_eq,
        show 1 - u⁻¹ ^ 2 = -(1 - u ^ 2) / u ^ 2 by rw [inv_pow]; field_simp [hu0]; ring,
        show 1 - q * u⁻¹ ^ 2 = (u ^ 2 - q) / u ^ 2 by rw [inv_pow]; field_simp [hu0],
        show q * u ^ 2 - 1 = -(1 - q * u ^ 2) by ring]
      simp only [inv_pow]; field_simp [hu0, hq1, h1u, h1qu, h1uq, hu2q]; ring
    simp only [awCp, div_eq_mul_inv, mul_inv] at hcd ⊢; rw [show r ^ 2 = q from rfl, ← hcd]; ring
  have hk0 : awCp q A z * awCp q A (q * z)⁻¹ * (2 * awCoord z - (q + q⁻¹) * awCoord (q * z)) +
      awCp q A z⁻¹ * awCp q A (q⁻¹ * z) * (2 * awCoord z - (q + q⁻¹) * awCoord (q⁻¹ * z)) +
      awCd q A z * awCd q A z * (2 * awCoord z - (q + q⁻¹) * awCoord z) +
      16 * A.a0 * A.a4 * (q + 1) ^ 2 / (q * (1 - q) ^ 2) * awCoord z - 2 * (A.a1 * q + A.a3) / q *
      awCd q A z - 8 * (q + 1) * (A.a0 * A.a3 * q + A.a1 * A.a4) / (q * (1 - q) ^ 2) = 0 := by
    have hm := awCubic_T_plus hq0 hq1 (inv_ne_zero hz0) h1zi hqzi2 h1q2zi2 A
    rw [awCoord_inv, show (q * z⁻¹)⁻¹ = q⁻¹ * z by rw [mul_inv, inv_inv], awCoord_mul_inv] at hm
    rw [awCubic_T_plus hq0 hq1 hz0 h1z hqz2 h1q2z2 A, hm, awCd, aw_quartic_eq, aw_quartic_eq]
    simp only [awCoord_def, inv_pow]
    rw [show (z ^ 2)⁻¹ - 1 = -(z ^ 2 - 1) / z ^ 2 by field_simp [hz0]; ring,
      show q * (z ^ 2)⁻¹ - 1 = -(z ^ 2 - q) / z ^ 2 by field_simp [hz0]; ring]
    field_simp [hq0, hq1, hz0, hneg h1z, hz2q, hqz2]; ring
  rw [eval_sub, eval_sub, eval_add, eval_add, eval_sub, eval_mul, eval_C, eval_mul, eval_X,
    eval_mul, eval_C, eval_mul, eval_X, eval_mul, eval_C, eval_mul, eval_C, eval_zero, hL hz0s _,
    hL hz0s _, hL hz0s _, eval_mul, eval_X, eval_mul, eval_X, eval_mul, eval_X, hL hzps _,
    hL hzms _, hL hz0s _]
  simp only [eval_mul, eval_X]; rw [hL hzps _, hL hzms _, hL hz0s _]
  simp only [inv_mul_cancel_left₀ hq0, mul_inv_cancel_left₀ hq0]
  have hkm2 := hk2 (inv_ne_zero hz0); have hkp2 := hk2 hz0
  have hkm1 := awCubic_hk1 hq0 hq1 (inv_ne_zero hz0) hzi2q hqzi2 (hneg h1q3zi2) A
  have hkp1 := awCubic_hk1 hq0 hq1 hz0 hz2q hqz2 (hneg h1q3z2) A
  rw [awCoord_inv, awCoord_mul_inv, show awCoord (q * (q * z⁻¹)) = awCoord (q⁻¹ * (q⁻¹ * z)) by
      rw [← awCoord_inv (q * (q * z⁻¹)), mul_inv, mul_inv, inv_inv],
    show awCp q A (q * z⁻¹) = awCp q A (q⁻¹ * z)⁻¹ by rw [mul_inv, inv_inv]] at hkm2
  rw [awCoord_inv, awCd_inv hz0, show awCd q A (q * z⁻¹) = awCd q A (q⁻¹ * z) by
      rw [← awCd_inv (mul_ne_zero hq0 (inv_ne_zero hz0)), mul_inv, inv_inv],
    awCoord_mul_inv] at hkm1
  rw [show q * (q * z) = q * q * z by ring] at hkp2 ⊢
  rw [show q⁻¹ * (q⁻¹ * z) = q⁻¹ * q⁻¹ * z by ring] at hkm2 ⊢
  linear_combination y.eval (awCoord (q * q * z)) * hkp2 + y.eval (awCoord (q⁻¹ * q⁻¹ * z)) *
    hkm2 + y.eval (awCoord (q * z)) * hkp1 + y.eval (awCoord (q⁻¹ * z)) * hkm1 +
    y.eval (awCoord z) * hk0

/-- **Cubic Askey–Wilson Relation** for `L p = awDiffOp r A p - C c0 * p`. -/
theorem awDiffOp_cubic_relation {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (A : AWQuintic K)
    (y : K[X]) :
    let q := r ^ 2; let c0 := 4 * (q * A.a0 + A.a4) / (1 - q) ^ 2
    let L := fun p : K[X] ↦ awDiffOp r A p - C c0 * p
    let ϱ := 16 * A.a0 * A.a4 * (q + 1) ^ 2 / (q * (1 - q) ^ 2)
    let ω := 2 * (A.a1 * q + A.a3) / q
    let η := 8 * (q + 1) * (A.a0 * A.a3 * q + A.a1 * A.a4) / (q * (1 - q) ^ 2)
    L (L (X * y)) =
      C (q + q⁻¹) * L (X * L y) - X * L (L y) - C ϱ * (X * y) + C ω * L y + C η * y := by
  have h := awDiffOp_cubic_zero hr0 hr2 A y; dsimp only at h ⊢; linear_combination h

private noncomputable def awLp (r : K) (A : AWQuintic K) (k : ℕ) : K[X] →ₗ[K] K[X] :=
  awDiffOp r A - LinearMap.mulLeft K (C (A.eigenval r k))

private lemma awLp_C_mul (r : K) (A : AWQuintic K) (k : ℕ) (s : K) (p : K[X]) :
    awLp r A k (C s * p) = C s * awLp r A k p := by
  change awDiffOp r A (C s * p) - C (A.eigenval r k) * (C s * p) =
    C s * (awDiffOp r A p - C (A.eigenval r k) * p); rw [awDiffOp_C_mul]; ring

private lemma awLp_comm (r : K) (A : AWQuintic K) (j k : ℕ) (p : K[X]) :
    awLp r A j (awLp r A k p) = awLp r A k (awLp r A j p) := by
  simp only [awLp, LinearMap.sub_apply, LinearMap.mulLeft_apply, map_sub, awDiffOp_C_mul]; ring

private lemma awLp_natDegree_le (r : K) (A : AWQuintic K) (k : ℕ) (p : K[X]) :
    (awLp r A k p).natDegree ≤ p.natDegree :=
  (natDegree_sub_le _ _).trans (max_le (natDegree_awDiffOp_le r A p) (natDegree_C_mul_le _ _))

private lemma awLp_inj {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {A : AWQuintic K} {k b : ℕ} {p : K[X]} (hp : p.natDegree ≤ b)
    (hdist : ∀ j ≤ b, A.eigenval r j ≠ A.eigenval r k) (hp0 : awLp r A k p = 0) : p = 0 := by
  by_contra hp_ne; have htop := coeff_awDiffOp_natDegree hr0 hr_pow A p
  have hpeq : awDiffOp r A p = C (A.eigenval r k) * p := sub_eq_zero.mp hp0
  rw [hpeq, coeff_C_mul] at htop
  exact hdist p.natDegree hp (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp_ne) htop.symm)

/-- Factored cubic Askey–Wilson relation on any eigenpolynomial `awDiffOp r A y = μ_n(A) • y`. -/
theorem awDiffOp_cubic_eigenpoly {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (A : AWQuintic K)
    {n : ℕ} (hn : 1 ≤ n) {y : K[X]} (hy : awDiffOp r A y = C (A.eigenval r n) * y) :
    let q := r ^ 2; let c0 := 4 * (q * A.a0 + A.a4) / (1 - q) ^ 2
    let ω := 2 * (A.a1 * q + A.a3) / q
    let η := 8 * (q + 1) * (A.a0 * A.a3 * q + A.a1 * A.a4) / (q * (1 - q) ^ 2)
    let Lp := fun (k : ℕ) (p : K[X]) ↦ awDiffOp r A p - C (A.eigenval r k) * p
    Lp (n + 1) (Lp (n - 1) (X * y)) = C (ω * (A.eigenval r n - c0) + η) * y := by
  dsimp only; set q := r ^ 2; have hq0 : q ≠ 0 := pow_ne_zero 2 hr0
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr hr2.symm; set c0 := 4 * (q * A.a0 + A.a4) / (1 - q) ^ 2
  set ϱ := 16 * A.a0 * A.a4 * (q + 1) ^ 2 / (q * (1 - q) ^ 2)
  let L : K[X] → K[X] := fun p ↦ awDiffOp r A p - C c0 * p
  have hL_C : ∀ s p, L (C s * p) = C s * L p := fun s p ↦ by dsimp [L]; rw [awDiffOp_C_mul]; ring
  have hLy : L y = C (A.eigenval r n - c0) * y := by dsimp [L]; rw [hy, map_sub]; ring
  have hL2y : L (L y) = C ((A.eigenval r n - c0) ^ 2) * y := by rw [hLy, hL_C, hLy, map_pow]; ring
  have hXLy : L (X * L y) = C (A.eigenval r n - c0) * L (X * y) := by rw [hLy, mul_left_comm, hL_C]
  set v := q ^ (n - 1); have hv0 : v ≠ 0 := pow_ne_zero (n - 1) hq0
  have heig : ∀ k : ℕ, A.eigenval r k - c0 =
      -4 * (A.a0 * q * (q ^ k)⁻¹ + A.a4 * q ^ k) / (1 - q) ^ 2 := fun k ↦ by
    rcases k with _ | k
    · rw [AWQuintic.eigenval_zero, zero_sub, pow_zero, inv_one, mul_one]; dsimp [c0]; ring
    · rw [aw_eigenval_eq]
      change 4 * q / (1 - q) ^ 2 * (1 - q⁻¹ ^ (k + 1)) * (A.a0 - A.a4 * q ^ k) - c0 = _
      rw [inv_pow, pow_succ' q k]; dsimp [c0]; field_simp [hq0, hq1, pow_ne_zero k hq0]; ring
  have hqn : q ^ n = q * v := by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hln := heig n; rw [hqn] at hln; have hlnp1 := heig (n + 1); rw [pow_succ', hqn] at hlnp1
  have hlnm1 := heig (n - 1); change _ = -4 * (A.a0 * q * v⁻¹ + A.a4 * v) / (1 - q) ^ 2 at hlnm1
  have hsum : (A.eigenval r (n + 1) - c0) + (A.eigenval r (n - 1) - c0) =
      (q + q⁻¹) * (A.eigenval r n - c0) := by
    rw [hlnp1, hlnm1, hln]; field_simp [hq0, hq1, hv0]; ring
  have hprod : (A.eigenval r (n + 1) - c0) * (A.eigenval r (n - 1) - c0) =
      (A.eigenval r n - c0) ^ 2 + ϱ := by
    rw [hlnp1, hlnm1, hln]; dsimp [ϱ]; field_simp [hq0, hq1, hv0]; ring
  have hsubL : ∀ k p, awDiffOp r A p - C (A.eigenval r k) * p =
      L p - C (A.eigenval r k - c0) * p := fun k p ↦ by dsimp [L]; rw [map_sub]; ring
  have hcub := awDiffOp_cubic_zero hr0 hr2 A y; dsimp only at hcub
  change L (L (X * y)) - C (q + q⁻¹) * L (X * L y) + X * L (L y) + C ϱ * (X * y) -
    C (2 * (A.a1 * q + A.a3) / q) * L y -
    C (8 * (q + 1) * (A.a0 * A.a3 * q + A.a1 * A.a4) / (q * (1 - q) ^ 2)) * y = 0 at hcub
  rw [hXLy, hL2y, hLy] at hcub; rw [hsubL (n - 1), hsubL (n + 1),
    show ∀ p₁ p₂ : K[X], L (p₁ - p₂) = L p₁ - L p₂ by intro p₁ p₂; dsimp [L]; rw [map_sub]; ring,
    hL_C, show L (L (X * y)) - C (A.eigenval r (n - 1) - c0) * L (X * y) -
      C (A.eigenval r (n + 1) - c0) * (L (X * y) - C (A.eigenval r (n - 1) - c0) * (X * y)) =
      L (L (X * y)) - C ((A.eigenval r (n + 1) - c0) + (A.eigenval r (n - 1) - c0)) * L (X * y) +
      C ((A.eigenval r (n + 1) - c0) * (A.eigenval r (n - 1) - c0)) * (X * y) by
      simp only [map_add, map_mul]; ring, hsum, hprod]
  linear_combination (norm := (simp only [map_add, map_mul]; ring)) hcub

/-- **Eigenpolynomial Descent along a Three-Term Step** (`μ_n, μ_{n+1}` implies `μ_{n-1}`). -/
theorem awDiffOp_eigenpoly_of_threeTerm_step {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K} {n : ℕ} (hn : 1 ≤ n)
    {y y_next y_prev : K[X]} {b c : K} (hy_deg : y.natDegree = n)
    (hprev_deg : y_prev.natDegree ≤ n - 1) (hc : c ≠ 0)
    (hy : awDiffOp r A y = C (A.eigenval r n) * y)
    (hnext : awDiffOp r A y_next = C (A.eigenval r (n + 1)) * y_next)
    (hrec : X * y = y_next + C b * y + C c * y_prev)
    (hdistinct : ∀ k ≤ n - 1, A.eigenval r k ≠ A.eigenval r (n + 1)) :
    awDiffOp r A y_prev = C (A.eigenval r (n - 1)) * y_prev := by
  have he : ∀ k, awLp r A k y = C (A.eigenval r n - A.eigenval r k) * y := fun k ↦ by
    change awDiffOp r A y - C (A.eigenval r k) * y = _; rw [hy, ← sub_mul, ← map_sub]
  have hy_act : awLp r A (n + 1) (awLp r A (n - 1) (C b * y)) = C (b *
      (A.eigenval r n - A.eigenval r (n + 1)) * (A.eigenval r n - A.eigenval r (n - 1))) * y := by
    rw [awLp_C_mul, he, ← mul_assoc, ← map_mul, awLp_C_mul, he, ← mul_assoc, ← map_mul]
    congr 2; ring
  have hcub := awDiffOp_cubic_eigenpoly hr0 (sq_ne_one_of_pow hr_pow) A hn hy; dsimp only at hcub
  change awLp r A (n + 1) (awLp r A (n - 1) (X * y)) = _ at hcub
  rw [hrec, map_add, map_add, map_add, map_add, awLp_comm, show awLp r A (n + 1) y_next = 0 from
    sub_eq_zero.mpr hnext, map_zero, zero_add, hy_act] at hcub
  set d := _ - b * (A.eigenval r n - A.eigenval r (n + 1)) *
    (A.eigenval r n - A.eigenval r (n - 1))
  have hw_eq : awLp r A (n + 1) (awLp r A (n - 1) (C c * y_prev)) = C d * y := by
    rw [map_sub, sub_mul]; linear_combination hcub
  have hw_deg : (awLp r A (n + 1) (awLp r A (n - 1) (C c * y_prev))).natDegree ≤ n - 1 :=
    (awLp_natDegree_le _ _ _ _).trans ((awLp_natDegree_le _ _ _ _).trans
      ((natDegree_C_mul_le _ _).trans hprev_deg))
  have hd0 : d = 0 := by_contra fun h ↦ by rw [hw_eq, natDegree_C_mul h, hy_deg] at hw_deg; omega
  rw [hd0, map_zero, zero_mul, awLp_C_mul, awLp_C_mul] at hw_eq
  exact sub_eq_zero.mp (awLp_inj hr0 hr_pow ((awLp_natDegree_le _ _ _ _).trans hprev_deg)
    hdistinct (mul_left_cancel₀ (C_ne_zero.mpr hc) (by rw [mul_zero]; exact hw_eq)))

/-- Injectivity of `A.eigenval r` under non-resonance (`q^m ≠ 1`, `A.a0 ≠ A.a4 * q^m`). -/
theorem awDiffOp_eigenval_ne {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) {k n : ℕ} (hkn : k ≠ n) :
    A.eigenval r k ≠ A.eigenval r n := by
  have hr2 := sq_ne_one_of_pow hr_pow; have hq0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hlt : ∀ {i j : ℕ}, i < j → A.eigenval r j - A.eigenval r i ≠ 0 := fun {i j} hij ↦ by
    rw [eigenval_sub hr0 hr2 A hij.le]; dsimp only
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hq0)
      (pow_ne_zero 2 (sub_ne_zero.mpr hr2.symm))) (pow_ne_zero j (inv_ne_zero hq0)))
      (sub_ne_zero.mpr (hr_pow (j - i) (by omega)))) (sub_ne_zero.mpr (hA (j + i - 1)))
  rcases lt_trichotomy k n with h | rfl | h
  · exact fun he ↦ hlt h (sub_eq_zero.mpr he.symm)
  · exact absurd rfl hkn
  · exact fun he ↦ hlt h (sub_eq_zero.mpr he)

/-- Inductive step constructing a monic degree-`m` eigenpolynomial of `awDiffOp r A` from
lower-degree eigenpolynomials when `A.eigenval r m` is distinct from lower eigenvalues. -/
theorem exists_monic_awDiffOp_eigenpoly_step {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K} {m : ℕ}
    (ih : ∀ k < m, ∃ y : K[X],
      y.Monic ∧ y.natDegree = k ∧ awDiffOp r A y = C (A.eigenval r k) * y)
    (hdist : ∀ k < m, A.eigenval r k ≠ A.eigenval r m) :
    ∃ y : K[X], y.Monic ∧ y.natDegree = m ∧ awDiffOp r A y = C (A.eigenval r m) * y := by
  rcases eq_or_ne m 0 with rfl | _
  · exact ⟨1, monic_one, natDegree_one, by simp [awDiffOp_apply]⟩
  have hrem : ∀ k ≤ m, ∀ p : K[X], p.degree < (k : WithBot ℕ) →
      ∃ q : K[X], q.degree < (k : WithBot ℕ) ∧ awLp r A m q = p := fun k hk_le ↦ by
    induction k with
    | zero => exact fun p hp ↦ ⟨0, by simp, by simp [degree_eq_bot.mp (WithBot.lt_coe_bot.mp hp)]⟩
    | succ k ihk =>
      intro p hp; have hk_lt : k < m := Nat.lt_of_succ_le hk_le
      obtain ⟨yk, hyk_mon, hyk_deg, hyk_eig⟩ := ih k hk_lt; set c := p.coeff k
      obtain ⟨q', hq'_deg, hq'_eq⟩ := ihk hk_lt.le (p - C c * yk) (by
        simpa [hyk_mon.leadingCoeff, c] using
          degree_sub_natDeg_lt (natDegree_le_of_degree_lt_coe hp) hyk_deg hyk_mon.ne_zero)
      set s := c / (A.eigenval r k - A.eigenval r m)
      refine ⟨q' + C s * yk, (degree_add_le _ _).trans_lt (max_lt (hq'_deg.trans (by
        exact_mod_cast Nat.lt_succ_self k)) (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
        (((natDegree_C_mul_le _ _).trans hyk_deg.le).trans_lt (Nat.lt_succ_self k))))), ?_⟩
      rw [map_add, awLp_C_mul, show awLp r A m yk = C (A.eigenval r k - A.eigenval r m) * yk by
        change awDiffOp r A yk - C (A.eigenval r m) * yk = _; rw [hyk_eig, ← sub_mul, ← map_sub],
        hq'_eq, ← mul_assoc, ← map_mul, show s * (A.eigenval r k - A.eigenval r m) = c by
          dsimp [s]; field_simp [sub_ne_zero.mpr (hdist k hk_lt)]]; ring
  set r0 := awLp r A m (X ^ m); have hr0_lt : r0.degree < (m : WithBot ℕ) := by
    have htop := coeff_awDiffOp_natDegree hr0 hr_pow A (X ^ m)
    simp only [natDegree_X_pow, coeff_X_pow_self, mul_one] at htop
    refine lt_of_le_of_ne (degree_le_natDegree.trans (Nat.cast_le.mpr
      ((awLp_natDegree_le r A m (X ^ m)).trans (by simp)))) fun heq ↦
        (leadingCoeff_ne_zero (p := r0)).mpr
        (fun h ↦ by rw [h, degree_zero] at heq; exact absurd heq WithBot.bot_ne_coe) (by
          rw [leadingCoeff, natDegree_eq_of_degree_eq_some heq]
          change (awDiffOp r A (X ^ m) - C (A.eigenval r m) * X ^ m).coeff m = 0; simp [htop])
  obtain ⟨q, hq_lt, hq_eq⟩ := hrem m le_rfl r0 hr0_lt; have hXm : (X ^ m : K[X]).degree = m :=
    degree_X_pow m
  exact ⟨X ^ m - q, (monic_X_pow m).sub_of_left (hq_lt.trans_eq hXm.symm),
    natDegree_eq_of_degree_eq_some
      ((degree_sub_eq_left_of_degree_lt (hq_lt.trans_eq hXm.symm)).trans hXm),
    sub_eq_zero.mp (by
      change awLp r A m (X ^ m - q) = 0; rw [map_sub]; exact sub_eq_zero.mpr hq_eq.symm)⟩

/-- Existence and uniqueness of a monic degree-`n` eigenpolynomial of `awDiffOp`. -/
theorem existsUnique_monic_awDiffOp_eigenpoly {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) (n : ℕ) :
    ∃! y : K[X], y.Monic ∧ y.natDegree = n ∧ awDiffOp r A y = C (A.eigenval r n) * y := by
  have hex : ∀ m : ℕ, ∃ y : K[X], y.Monic ∧ y.natDegree = m ∧
      awDiffOp r A y = C (A.eigenval r m) * y := fun m ↦ Nat.strong_induction_on m fun m ih ↦
    exists_monic_awDiffOp_eigenpoly_step hr0 hr_pow ih fun _ hk ↦
      awDiffOp_eigenval_ne hr0 hr_pow hA hk.ne
  obtain ⟨y, hy1, hy2, hy3⟩ := hex n
  refine ⟨y, ⟨hy1, hy2, hy3⟩, fun z ⟨hz1, hz2, hz3⟩ ↦ by_contra fun hne ↦ ?_⟩
  have hdeg1 : z.degree = (n : WithBot ℕ) := by rw [degree_eq_natDegree hz1.ne_zero, hz2]
  have hdeg_lt := degree_sub_lt_left (hdeg1.trans (by rw [degree_eq_natDegree hy1.ne_zero, hy2]))
    hz1.ne_zero (by rw [hz1.leadingCoeff, hy1.leadingCoeff])
  rw [degree_eq_natDegree (sub_ne_zero.mpr hne), hdeg1, Nat.cast_lt] at hdeg_lt
  exact absurd (awLp_inj hr0 hr_pow (k := n) (Nat.le_sub_one_of_lt hdeg_lt)
    (fun _ hj ↦ awDiffOp_eigenval_ne hr0 hr_pow hA (by omega)) (by
      change awDiffOp r A (z - y) - C (A.eigenval r n) * (z - y) = 0
      rw [map_sub, hz3, hy3]; ring)) (sub_ne_zero.mpr hne)

/-- Canonical monic degree-`n` eigenpolynomial of `awDiffOp r A` (defaulting to `X ^ n`). -/
noncomputable def awEigenPoly (r : K) (A : AWQuintic K) (n : ℕ) : K[X] := by
  classical exact if h : ∃ y : K[X], y.Monic ∧ y.natDegree = n ∧
    awDiffOp r A y = C (A.eigenval r n) * y then h.choose else X ^ n

theorem awEigenPoly_def (r : K) (A : AWQuintic K) (n : ℕ) : awEigenPoly r A n = by
    classical exact if h : ∃ y : K[X], y.Monic ∧ y.natDegree = n ∧
      awDiffOp r A y = C (A.eigenval r n) * y then h.choose else X ^ n := by rfl

/-- Every `awEigenPoly r A n` is monic (unconditionally). -/
theorem monic_awEigenPoly (r : K) (A : AWQuintic K) (n : ℕ) : (awEigenPoly r A n).Monic := by
  classical rw [awEigenPoly_def]; split_ifs with h; exacts [h.choose_spec.1, monic_X_pow n]

/-- Natural degree `(awEigenPoly r A n).natDegree = n` (unconditionally). -/
@[simp, grind =] theorem natDegree_awEigenPoly (r : K) (A : AWQuintic K) (n : ℕ) :
    (awEigenPoly r A n).natDegree = n := by
  classical rw [awEigenPoly_def]; split_ifs with h; exacts [h.choose_spec.2.1, natDegree_X_pow n]

/-- Defining specification of `awEigenPoly r A n` under non-resonance. -/
theorem awEigenPoly_spec {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {A : AWQuintic K} (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) (n : ℕ) :
    (awEigenPoly r A n).Monic ∧ (awEigenPoly r A n).natDegree = n ∧
      awDiffOp r A (awEigenPoly r A n) = C (A.eigenval r n) * awEigenPoly r A n := by
  classical have hex := (existsUnique_monic_awDiffOp_eigenpoly hr0 hr_pow hA n).exists
  rw [awEigenPoly_def, dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec

/-- Eigenpolynomial equation `awDiffOp r A (awEigenPoly r A n) = C (A.eigenval r n) * ...`. -/
theorem awDiffOp_awEigenPoly {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {A : AWQuintic K} (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) (n : ℕ) :
    awDiffOp r A (awEigenPoly r A n) = C (A.eigenval r n) * awEigenPoly r A n :=
  (awEigenPoly_spec hr0 hr_pow hA n).2.2

/-- Uniqueness characterization of `awEigenPoly r A n` under non-resonance. -/
theorem awEigenPoly_unique {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {A : AWQuintic K} (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) {n : ℕ} {y : K[X]}
    (hm : y.Monic) (hd : y.natDegree = n) (he : awDiffOp r A y = C (A.eigenval r n) * y) :
    y = awEigenPoly r A n :=
  (existsUnique_monic_awDiffOp_eigenpoly hr0 hr_pow hA n).unique ⟨hm, hd, he⟩
    (awEigenPoly_spec hr0 hr_pow hA n)

@[simp, grind =] theorem awEigenPoly_zero (r : K) (A : AWQuintic K) : awEigenPoly r A 0 = 1 := by
  have hd := natDegree_awEigenPoly r A 0
  rw [eq_C_of_natDegree_eq_zero hd, show (awEigenPoly r A 0).coeff 0 = 1 by
    simpa only [leadingCoeff, hd] using (monic_awEigenPoly r A 0).leadingCoeff, map_one]

/-- Invariance of `awEigenPoly` under nonzero scalar multiplication of `A : AWQuintic K`. -/
theorem awEigenPoly_smul (r : K) {c : K} (hc : c ≠ 0) (A : AWQuintic K) (n : ℕ) :
    awEigenPoly r (c • A) n = awEigenPoly r A n := by
  classical
  have hpred : (fun y : K[X] ↦ y.Monic ∧ y.natDegree = n ∧ awDiffOp r (c • A) y =
      C ((c • A).eigenval r n) * y) = (fun y : K[X] ↦ y.Monic ∧ y.natDegree = n ∧ awDiffOp r A y =
      C (A.eigenval r n) * y) := _root_.funext fun y ↦ propext (by
    rw [awDiffOp_smul, show (c • A).eigenval r n = c * A.eigenval r n by
      rw [aw_eigenval_eq, aw_eigenval_eq, AWQuintic.smul_a0, AWQuintic.smul_a4]; ring, map_mul,
      mul_assoc]; exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ mul_left_cancel₀ (C_ne_zero.mpr hc) h, congrArg (C c * ·)⟩)
  simp only [awEigenPoly_def, hpred]

/-- Agreement of `awEigenPoly` with `monicAWPoly` on `AWQuintic.ofRoots a0 a b c d`. -/
theorem awEigenPoly_eq_monicAWPoly {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {a0 a b c d : K} (ha : a ≠ 0)
    (hA : ∀ m : ℕ, (AWQuintic.ofRoots a0 a b c d).a0 ≠
      (AWQuintic.ofRoots a0 a b c d).a4 * (r ^ 2) ^ m) (n : ℕ) :
    awEigenPoly r (AWQuintic.ofRoots a0 a b c d) n = monicAWPoly a b c d (r ^ 2) n := by
  have hqq : TauCeti.qPochhammer (r ^ 2) (r ^ 2) n ≠ 0 := by
    rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
    intro j _
    rw [← pow_succ']
    exact sub_ne_zero.mpr (hr_pow (j + 1) (by omega)).symm
  have habcd : TauCeti.qPochhammer (a * b * c * d * (r ^ 2) ^ (n - 1)) (r ^ 2) n ≠ 0 := by
    rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]; intro j _; rw [sub_ne_zero]; intro h
    apply hA (n - 1 + j); rw [aw_ofRoots_eq, pow_add]; linear_combination (norm := ring) a0 * h
  exact (awEigenPoly_unique hr0 hr_pow hA (monic_monicAWPoly ha (pow_ne_zero 2 hr0) n hqq habcd)
    (natDegree_monicAWPoly ha (pow_ne_zero 2 hr0) n hqq habcd)
    (awDiffOp_monicAWPoly hr0 hr_pow a0 a b c d n)).symm

/-- Base-inversion symmetry `awEigenPoly r⁻¹ A.rev n = awEigenPoly r A n`. -/
theorem awEigenPoly_rev_inv {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (A : AWQuintic K) (n : ℕ) :
    awEigenPoly r⁻¹ A.rev n = awEigenPoly r A n := by
  classical
  have hpred : (fun y : K[X] ↦ y.Monic ∧ y.natDegree = n ∧ awDiffOp r⁻¹ A.rev y =
      C (A.rev.eigenval r⁻¹ n) * y) = (fun y : K[X] ↦ y.Monic ∧ y.natDegree = n ∧ awDiffOp r A y =
      C (A.eigenval r n) * y) := _root_.funext fun y ↦ propext (by
    rw [awDiffOp_rev_inv hr0 hr2 A y, eigenval_rev_inv hr0 hr2 A n, map_mul, mul_assoc]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 hr0)) h, congrArg (C (r ^ 2) * ·)⟩)
  simp only [awEigenPoly_def, hpred]

/-- Every degree-`n` eigenpolynomial with `μ_n(A)` is a scalar multiple of `awEigenPoly`. -/
theorem awDiffOp_eigenpoly_eq_smul {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) {n : ℕ} {y : K[X]}
    (hd : y.natDegree = n) (hy : awDiffOp r A y = C (A.eigenval r n) * y) :
    y = C y.leadingCoeff * awEigenPoly r A n := by
  by_cases hy0 : y = 0; · simp [hy0]
  have hlc := leadingCoeff_ne_zero.mpr hy0; set ym := C y.leadingCoeff⁻¹ * y
  rw [← awEigenPoly_unique (y := ym) hr0 hr_pow hA (by
      dsimp [ym]; rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc])
    (by dsimp [ym]; rw [natDegree_C_mul (inv_ne_zero hlc), hd])
    (by dsimp [ym]; rw [awDiffOp_C_mul, hy, ← mul_assoc, mul_comm (C _), mul_assoc])]
  dsimp [ym]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc, map_one, one_mul]
end CharZero3
end CubicAndEigenpoly
section MapDefs
variable {K : Type*}
/-- Componentwise action of a function `φ : K → L` on `AWQuintic K`. -/
@[expose] def AWQuintic.map {L : Type*} (φ : K → L) (A : AWQuintic K) : AWQuintic L :=
  ⟨φ A.a0, φ A.a1, φ A.a2, φ A.a3, φ A.a4⟩

theorem AWQuintic.map_def {L : Type*} (φ : K → L) (A : AWQuintic K) :
    A.map φ = ⟨φ A.a0, φ A.a1, φ A.a2, φ A.a3, φ A.a4⟩ := by rfl

@[simp] theorem AWQuintic.map_a0 {L : Type*} (φ : K → L) (A : AWQuintic K) :
    (A.map φ).a0 = φ A.a0 := by rfl

@[simp] theorem AWQuintic.map_a1 {L : Type*} (φ : K → L) (A : AWQuintic K) :
    (A.map φ).a1 = φ A.a1 := by rfl

@[simp] theorem AWQuintic.map_a2 {L : Type*} (φ : K → L) (A : AWQuintic K) :
    (A.map φ).a2 = φ A.a2 := by rfl

@[simp] theorem AWQuintic.map_a3 {L : Type*} (φ : K → L) (A : AWQuintic K) :
    (A.map φ).a3 = φ A.a3 := by rfl

@[simp] theorem AWQuintic.map_a4 {L : Type*} (φ : K → L) (A : AWQuintic K) :
    (A.map φ).a4 = φ A.a4 := by rfl
end MapDefs
section CharZero4
variable {K : Type*} [Field K] [CharZero K]
/-- Base-change compatibility of `awDiffOp` along any field homomorphism `φ : K →+* L`. -/
theorem map_awDiffOp {L : Type*} [Field L] [CharZero L] (φ : K →+* L) (r : K) (A : AWQuintic K)
    (y : K[X]) : (awDiffOp r A y).map φ = awDiffOp (φ r) (A.map φ) (y.map φ) := by
  rw [awDiffOp_apply, awDiffOp_apply, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    show (awDiffOpPolyF r A).map φ = awDiffOpPolyF (φ r) (A.map φ) by simp [awDiffOpPolyF_def,
      map_ofNat], show (awDiffOpPolyG r A).map φ = awDiffOpPolyG (φ r) (A.map φ) by
      simp [awDiffOpPolyG_def, map_ofNat], map_awDeriv, map_awDeriv, map_awAvg, map_awDeriv]

/-- Base-change compatibility of `awEigenPoly` along a field homomorphism `φ : K →+* L`. -/
theorem map_awEigenPoly {L : Type*} [Field L] [CharZero L] (φ : K →+* L) {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) (n : ℕ) :
    (awEigenPoly r A n).map φ = awEigenPoly (φ r) (A.map φ) n := by
  refine awEigenPoly_unique (map_nz φ hr0)
    (fun m hm h ↦ hr_pow m hm (φ.injective (by simpa using h)))
    (fun m h ↦ hA m (φ.injective (by simpa using h))) ((monic_awEigenPoly r A n).map φ)
    ((natDegree_map_eq_of_injective φ.injective _).trans (natDegree_awEigenPoly r A n)) ?_
  rw [← map_awDiffOp, awDiffOp_awEigenPoly hr0 hr_pow hA n, Polynomial.map_mul, Polynomial.map_C,
    aw_eigenval_eq, aw_eigenval_eq]; simp [map_ofNat]

/-- Iterated Askey–Wilson derivative of `awEigenPoly`. -/
theorem awDeriv_iterate_awEigenPoly {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) (n k : ℕ) :
    (awDeriv r)^[k] (awEigenPoly r A (n + k)) =
      C (awGammaFact r (n + k) / awGammaFact r n) * awEigenPoly r (A.shift r k) n := by
  have hr2 := sq_ne_one_of_pow hr_pow; have hq0 := pow_ne_zero 2 hr0
  have hγ := awGamma_all_ne_zero hr0 hr_pow; set y := awEigenPoly r A (n + k)
  have hy_mon := monic_awEigenPoly r A (n + k); have hy_deg := natDegree_awEigenPoly r A (n + k)
  have h_inter := awDeriv_iterate_awDiffOp hr0 hr2 A k y
  rw [awDiffOp_awEigenPoly hr0 hr_pow hA (n + k), awDeriv_C_mul_iterate] at h_inter
  have heig_rel : A.eigenval r (n + k) - A.eigenval r k =
      (r ^ 2)⁻¹ ^ k * (A.shift r k).eigenval r n := by
    rcases eq_or_ne n 0 with rfl | hn0; · simp
    rw [eigenval_sub hr0 hr2 A (by omega : k ≤ n + k), aw_eigenval_eq, aw_shift_eq]; dsimp only
    rw [show r ^ (4 * (k : ℤ)) = (r ^ 2) ^ (2 * k) by rw [show (4 * (k : ℤ)) =
        ((2 * (2 * k) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul], Nat.add_sub_cancel,
      inv_pow, inv_pow, inv_pow, pow_add (r ^ 2) n k, show (r ^ 2) ^ (n + k + k - 1) =
        (r ^ 2) ^ (2 * k) * (r ^ 2) ^ (n - 1) by rw [← pow_add]; congr 1; omega]
    field_simp [hq0, sub_ne_zero.mpr hr2.symm, pow_ne_zero n hq0, pow_ne_zero k hq0]
  rw [awDiffOp_eigenpoly_eq_smul (y := (awDeriv r)^[k] y) hr0 hr_pow (awShift_nonresonant hA k)
      (by rw [natDegree_awDeriv_iterate hγ hy_mon.ne_zero (by omega), hy_deg, Nat.add_sub_cancel])
      (mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero k (inv_ne_zero hq0))) (by
        rw [← mul_assoc, ← map_mul, ← heig_rel, map_sub]; linear_combination -h_inter)),
    leadingCoeff_awDeriv_iterate hγ hy_mon.ne_zero (by omega), hy_deg, Nat.add_sub_cancel,
    hy_mon.leadingCoeff, mul_one]

/-- First-order Askey–Wilson derivative of `awEigenPoly`. -/
theorem awDeriv_awEigenPoly {r : K} (hr0 : r ≠ 0) (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1)
    {A : AWQuintic K} (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) (n : ℕ) :
    awDeriv r (awEigenPoly r A (n + 1)) =
      C (awGamma r (n + 1)) * awEigenPoly r (A.shift r 1) n := by
  simpa only [Function.iterate_one, Nat.cast_one, awGammaFact_succ,
    mul_div_cancel_left₀ _ (awGammaFact_all_ne_zero hr0 hr_pow n)]
    using awDeriv_iterate_awEigenPoly hr0 hr_pow hA n 1
end CharZero4
/-! ### Section 2B: Homogeneous Three-Term Recurrence for `awEigenPoly` -/
section RecDefs
variable {K : Type*} [Field K]
/-- Diagonal three-term recurrence coefficient `B_n(r, A)` (`q = r ^ 2`). -/
def awRecB (r : K) (A : AWQuintic K) : ℕ → K
  | 0 => (A.a1 - A.a3) / (2 * (A.a0 - A.a4))
  | m + 1 => let q := r ^ 2; let u := q ^ m
    u * (A.a0 * (A.a1 * q - A.a3 * (q ^ 2 * u + q * u - 1)) + A.a4 * u * (A.a1 * (q ^ 2 * u -
      q - 1) + A.a3 * q * u)) / (2 * (A.a0 - A.a4 * u ^ 2) * (A.a0 - A.a4 * q ^ 2 * u ^ 2))

theorem awRecB_def (r : K) (A : AWQuintic K) (n : ℕ) : awRecB r A n = match n with
  | 0 => (A.a1 - A.a3) / (2 * (A.a0 - A.a4))
  | m + 1 => let q := r ^ 2; let u := q ^ m
    u * (A.a0 * (A.a1 * q - A.a3 * (q ^ 2 * u + q * u - 1)) + A.a4 * u * (A.a1 * (q ^ 2 * u -
      q - 1) + A.a3 * q * u)) / (2 * (A.a0 - A.a4 * u ^ 2) * (A.a0 - A.a4 * q ^ 2 * u ^ 2)) := by
  cases n <;> rfl

@[simp, grind =] theorem awRecB_zero (r : K) (A : AWQuintic K) :
    awRecB r A 0 = (A.a1 - A.a3) / (2 * (A.a0 - A.a4)) := by rfl

@[simp, grind =] theorem awRecB_succ (r : K) (A : AWQuintic K) (m : ℕ) :
    awRecB r A (m + 1) = let q := r ^ 2; let u := q ^ m
      u * (A.a0 * (A.a1 * q - A.a3 * (q ^ 2 * u + q * u - 1)) + A.a4 * u * (A.a1 * (q ^ 2 * u -
        q - 1) + A.a3 * q * u)) / (2 * (A.a0 - A.a4 * u ^ 2) *
          (A.a0 - A.a4 * q ^ 2 * u ^ 2)) := by rfl

/-- Subdiagonal three-term recurrence coefficient `C_n(r, A)` (`q = r ^ 2`). -/
def awRecC (r : K) (A : AWQuintic K) : ℕ → K
  | 0 => 0
  | 1 => let q := r ^ 2; (1 - q) * A.phiPoly 1 / (4 * (A.a0 - A.a4) ^ 2 * (A.a0 - A.a4 * q))
  | k + 2 => let q := r ^ 2; let u := q ^ k
    (1 - q ^ 2 * u) * (A.a0 - A.a4 * u) * A.phiPoly (q * u) / (4 * (A.a0 - A.a4 * q * u ^ 2) *
      (A.a0 - A.a4 * q ^ 2 * u ^ 2) ^ 2 * (A.a0 - A.a4 * q ^ 3 * u ^ 2))

theorem awRecC_def (r : K) (A : AWQuintic K) (n : ℕ) : awRecC r A n = match n with
  | 0 => 0
  | 1 => let q := r ^ 2; (1 - q) * A.phiPoly 1 / (4 * (A.a0 - A.a4) ^ 2 * (A.a0 - A.a4 * q))
  | k + 2 => let q := r ^ 2; let u := q ^ k
    (1 - q ^ 2 * u) * (A.a0 - A.a4 * u) * A.phiPoly (q * u) / (4 * (A.a0 - A.a4 * q * u ^ 2) *
      (A.a0 - A.a4 * q ^ 2 * u ^ 2) ^ 2 * (A.a0 - A.a4 * q ^ 3 * u ^ 2)) := by
  rcases n with _ | _ | n <;> rfl

@[simp, grind =] theorem awRecC_zero (r : K) (A : AWQuintic K) : awRecC r A 0 = 0 := by rfl

@[simp, grind =] theorem awRecC_one (r : K) (A : AWQuintic K) : awRecC r A 1 =
    let q := r ^ 2; (1 - q) * A.phiPoly 1 / (4 * (A.a0 - A.a4) ^ 2 * (A.a0 - A.a4 * q)) := by rfl

@[simp, grind =] theorem awRecC_succ_succ (r : K) (A : AWQuintic K) (k : ℕ) :
    awRecC r A (k + 2) = let q := r ^ 2; let u := q ^ k
      (1 - q ^ 2 * u) * (A.a0 - A.a4 * u) * A.phiPoly (q * u) / (4 * (A.a0 - A.a4 * q * u ^ 2) *
        (A.a0 - A.a4 * q ^ 2 * u ^ 2) ^ 2 * (A.a0 - A.a4 * q ^ 3 * u ^ 2)) := by rfl

/-- Factored form of `AWQuintic.phiPoly` for `AWQuintic.ofRoots a0 a b c d`. -/
theorem AWQuintic.phiPoly_ofRoots (a0 a b c d t : K) :
    (AWQuintic.ofRoots a0 a b c d).phiPoly t =
      a0 ^ 3 * (1 - a * b * t) * (1 - a * c * t) * (1 - a * d * t) *
        (1 - b * c * t) * (1 - b * d * t) * (1 - c * d * t) := by
  rw [aw_phiPoly_eq, aw_ofRoots_eq]; ring

/-- Shift invariance `(A.shift r m).phiPoly 1 = A.phiPoly ((r ^ 2) ^ m)`. -/
theorem AWQuintic.phiPoly_shift (r : K) (A : AWQuintic K) (m : ℤ) :
    (A.shift r m).phiPoly 1 = A.phiPoly ((r ^ 2) ^ m) := by
  rw [aw_phiPoly_eq, aw_phiPoly_eq, aw_shift_eq]; dsimp only
  have hpow : ∀ k : ℕ, r ^ ((k : ℤ) * m) = (r ^ m) ^ k :=
    fun k ↦ by rw [mul_comm, zpow_mul, zpow_natCast]
  rw [show (r ^ 2) ^ m = (r ^ m) ^ 2 by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast], show (2 : ℤ) * m = ((2 : ℕ) : ℤ) * m from rfl, show (3 : ℤ) * m =
      ((3 : ℕ) : ℤ) * m from rfl, show (4 : ℤ) * m = ((4 : ℕ) : ℤ) * m from rfl,
    hpow 2, hpow 3, hpow 4]; ring

private def awDeg2P1 (q : K) (A : AWQuintic K) : K :=
  (A.a3 * q - A.a1) * (q + 1) / (2 * (A.a0 - A.a4 * q ^ 2))

private def awDeg2P0 (q : K) (A : AWQuintic K) : K :=
  (q - 1) * (A.a0 - A.a2 + A.a4) / (4 * (A.a0 - A.a4 * q)) +
    q * (A.a1 - A.a3 * q) * (A.a1 - A.a3) / (4 * (A.a0 - A.a4 * q) * (A.a0 - A.a4 * q ^ 2))
end RecDefs
section RecProofs
variable {K : Type*} [Field K] [CharZero K]
/-- Base step `n = 0` of the three-term recurrence for `awEigenPoly r A`. -/
theorem awEigenPoly_threeTerm_zero {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) :
    X * awEigenPoly r A 0 = awEigenPoly r A 1 + C (awRecB r A 0) * awEigenPoly r A 0 := by
  have hr2 := sq_ne_one_of_pow hr_pow; set y1 : K[X] := X - C (awRecB r A 0)
  have hy1_eig : awDiffOp r A y1 = C (A.eigenval r 1) * y1 := by
    rw [awDiffOp_apply, show awDeriv r y1 = 1 by simp [y1, awDeriv_X hr0 hr2], awDeriv_one,
      mul_zero, zero_add, awAvg_one, mul_one, awDiffOpPolyG_def, aw_eigenval_eq]
    refine eq_of_eval_awCoord_cofinite (S := ∅) (by simp) fun z _ ↦ ?_
    simp only [y1, awRecB_zero, eval_add, eval_sub, eval_mul, eval_C, eval_X, pow_one, tsub_self,
      pow_zero, mul_one]; field_simp [pow_ne_zero 2 hr0, sub_ne_zero.mpr hr2.symm,
      sub_ne_zero.mpr (by simpa using hA 0)]; ring
  rw [awEigenPoly_zero, mul_one, ← awEigenPoly_unique hr0 hr_pow hA (monic_X_sub_C _)
    (natDegree_X_sub_C _) hy1_eig]; ring

private lemma awEigenPoly_two_eq {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) :
    awEigenPoly r A 2 = X ^ 2 + C (awDeg2P1 (r ^ 2) A) * X + C (awDeg2P0 (r ^ 2) A) := by
  have hr2 := sq_ne_one_of_pow hr_pow; have hq1 := sub_ne_zero.mpr hr2.symm
  have hq0 := pow_ne_zero 2 hr0
  have ha1 : A.a0 - r ^ 2 * A.a4 ≠ 0 := sub_ne_zero.mpr (by simpa [mul_comm A.a4] using hA 1)
  have ha2 : A.a0 - (r ^ 2) ^ 2 * A.a4 ≠ 0 :=
    sub_ne_zero.mpr (by simpa [mul_comm A.a4] using hA 2)
  set p1 := awDeg2P1 (r ^ 2) A; set p0 := awDeg2P0 (r ^ 2) A
  set y2 : K[X] := X ^ 2 + C p1 * X + C p0
  have hlt2 : (C p1 * X + C p0).natDegree < (X ^ 2 : K[X]).natDegree := by
    rw [natDegree_X_pow]; exact (natDegree_add_le _ _).trans_lt
      (max_lt ((natDegree_C_mul_le _ _).trans_lt (by simp)) (by simp))
  have hy2_mon : y2.Monic := by
    rw [show y2 = X ^ 2 + (C p1 * X + C p0) by ring]; exact (monic_X_pow 2).add_of_left
      ((degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hlt2)).trans_eq (by simp))
  refine (awEigenPoly_unique hr0 hr_pow hA hy2_mon (by
    simpa [y2, add_assoc] using natDegree_add_eq_left_of_natDegree_lt hlt2)
    (eq_of_eval_awCoord_cofinite (S := ({0, 1, -1, r, -r, r⁻¹, -r⁻¹} : Set K)) (by simp)
      fun z hz ↦ ?_)).symm
  obtain ⟨hz0, _, _, _, _, _, h1z, h1qz, _, h1qz'⟩ := awCoord_valid_seven hr0 hz
  rw [eval_awDiffOp_awCoord hr0 hr2 hz]; dsimp only
  rw [aw_quartic_eq, aw_quartic_eq, aw_eigenval_eq]
  simp only [y2, eval_add, eval_mul, eval_pow, eval_C, eval_X, awCoord_def, p1, p0, awDeg2P1,
    awDeg2P0, add_sub_add_right_eq_sub, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  set q := r ^ 2; have hza : z ^ 2 - q ≠ 0 := fun h ↦ h1qz' (by
    rw [inv_pow, ← sub_eq_zero.mp h]; field_simp [hz0]; exact sub_self 1)
  rw [show 1 - z⁻¹ ^ 2 = -(1 - z ^ 2) / z ^ 2 by rw [inv_pow]; field_simp [hz0]; ring,
    show 1 - q * z⁻¹ ^ 2 = (z ^ 2 - q) / z ^ 2 by rw [inv_pow]; field_simp [hz0],
    show A.a0 - A.a4 * q = A.a0 - q * A.a4 by ring,
    show A.a0 - A.a4 * q ^ 2 = A.a0 - q ^ 2 * A.a4 by ring]
  simp only [mul_inv, inv_inv, inv_pow]; field_simp [hq0, hz0, hq1, h1z, h1qz, hza, ha1, ha2]; ring

/-- Full homogeneous three-term recurrence for `awEigenPoly r A` (`1 ≤ n`). -/
theorem awEigenPoly_threeTerm {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) {n : ℕ} (hn : 1 ≤ n) :
    X * awEigenPoly r A n = awEigenPoly r A (n + 1) + C (awRecB r A n) * awEigenPoly r A n +
      C (awRecC r A n) * awEigenPoly r A (n - 1) := by
  have hr2 := sq_ne_one_of_pow hr_pow; set q := r ^ 2; have hq0 : q ≠ 0 := pow_ne_zero 2 hr0
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr hr2.symm; have hq1' := sub_ne_zero.mpr hr2
  have hqp1 : q + 1 ≠ 0 := fun h ↦ hr_pow 2 (by omega) (by linear_combination (q - 1) * h)
  set y := awEigenPoly r A; set p := X * y n - y (n + 1) - C (awRecB r A n) * y n
  have hex : ∃ c : K, X * y n = y (n + 1) + C (awRecB r A n) * y n + C c * y (n - 1) := by
    have hLpn : awLp r A (n + 1) (awLp r A (n - 1) p) = 0 := by
      have he : ∀ k, awLp r A k (y n) = C (A.eigenval r n - A.eigenval r k) * y n := fun k ↦ by
        change awDiffOp r A (y n) - C (A.eigenval r k) * y n = _
        rw [awDiffOp_awEigenPoly hr0 hr_pow hA n, ← sub_mul, ← map_sub]
      obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hd1 : A.a0 - A.a4 * (q ^ m) ^ 2 ≠ 0 := sub_ne_zero.mpr (by
        have h := hA (2 * m); rwa [mul_comm 2 m, pow_mul] at h)
      have hd2 : A.a0 - A.a4 * q ^ 2 * (q ^ m) ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦
        hA (2 * m + 2) (by rw [pow_add, mul_comm 2 m, pow_mul]; linear_combination h)
      have hBid : awRecB r A n * (A.eigenval r n - A.eigenval r (n + 1)) * (A.eigenval r n -
          A.eigenval r (n - 1)) = 2 * (A.a1 * q + A.a3) / q * (A.eigenval r n - 4 * (q * A.a0 +
          A.a4) / (1 - q) ^ 2) + 8 * (q + 1) * (A.a0 * A.a3 * q + A.a1 * A.a4) /
          (q * (1 - q) ^ 2) := by
        subst hm_eq; simp only [Nat.add_sub_cancel]; set u := q ^ m
        have hu0 : u ≠ 0 := pow_ne_zero m hq0
        have hstep : ∀ j, A.eigenval r (j + 1) - A.eigenval r j =
            -4 / ((1 - q) * q ^ j) * (A.a0 - A.a4 * (q ^ j) ^ 2) := fun j ↦ by
          rw [eigenval_sub hr0 hr2 A (by omega : j ≤ j + 1)]; dsimp only
          rw [show r ^ 2 = q from rfl, show j + 1 - j = 1 by omega, pow_one, show j + 1 + j - 1 =
            2 * j by omega, inv_pow, pow_succ', show q ^ (2 * j) = (q ^ j) ^ 2 by
            rw [mul_comm 2 j, pow_mul]]; field_simp [hq0, pow_ne_zero j hq0, hq1]; ring
        have hsub1 : A.eigenval r (m + 1) - A.eigenval r (m + 2) =
            4 / (q * (1 - q) * u) * (A.a0 - A.a4 * q ^ 2 * u ^ 2) := by
          rw [← neg_sub (A.eigenval r (m + 2)), hstep (m + 1), pow_succ']
          field_simp [hq0, hu0, hq1]; ring
        have hmc0 : A.eigenval r (m + 1) - 4 * (q * A.a0 + A.a4) / (1 - q) ^ 2 =
            -4 * (A.a0 + A.a4 * q * u ^ 2) / (u * (1 - q) ^ 2) := by
          rw [aw_eigenval_eq, Nat.add_sub_cancel, inv_pow, show r ^ 2 = q from rfl, pow_succ']
          field_simp [hq0, hu0, hq1]; ring
        rw [awRecB_succ, hsub1, hstep m, hmc0]; dsimp only; rw [show r ^ 2 = q from rfl]
        have hbid_alg : ∀ x y a0 a1 a3 a4 : K, x ≠ 0 → 1 - x ≠ 0 → y ≠ 0 → a0 - a4 * y ^ 2 ≠ 0 →
            a0 - a4 * x ^ 2 * y ^ 2 ≠ 0 → y * (a0 * (a1 * x - a3 * (x ^ 2 * y + x * y - 1)) +
              a4 * y * (a1 * (x ^ 2 * y - x - 1) + a3 * x * y)) / (2 * (a0 - a4 * y ^ 2) *
              (a0 - a4 * x ^ 2 * y ^ 2)) * (4 / (x * (1 - x) * y) * (a0 - a4 * x ^ 2 * y ^ 2)) *
              (-4 / ((1 - x) * y) * (a0 - a4 * y ^ 2)) = 2 * (a1 * x + a3) / x * (-4 * (a0 + a4 *
              x * y ^ 2) / (y * (1 - x) ^ 2)) + 8 * (x + 1) * (a0 * a3 * x + a1 * a4) /
              (x * (1 - x) ^ 2) := fun x y a0 a1 a3 a4 hx0 hx1 hy0 hdy1 hdy2 ↦ by
          generalize a0 - a4 * y ^ 2 = d1 at hdy1 ⊢
          generalize a0 - a4 * x ^ 2 * y ^ 2 = d2 at hdy2 ⊢; field_simp; ring
        exact hbid_alg q u A.a0 A.a1 A.a3 A.a4 hq0 hq1 hu0 hd1 hd2
      have hcub := awDiffOp_cubic_eigenpoly hr0 hr2 A hn (awDiffOp_awEigenPoly hr0 hr_pow hA n)
      dsimp only at hcub; change awLp r A (n + 1) (awLp r A (n - 1) (X * y n)) = _ at hcub
      have h2 : awLp r A (n + 1) (awLp r A (n - 1) (C (awRecB r A n) * y n)) = C (awRecB r A n *
          (A.eigenval r n - A.eigenval r (n + 1)) * (A.eigenval r n - A.eigenval r (n - 1))) *
          y n := by
        rw [awLp_C_mul, he, ← mul_assoc, ← map_mul, awLp_C_mul, he, ← mul_assoc, ← map_mul]
        congr 2; ring
      rw [hBid] at h2; dsimp only [p]
      rw [map_sub, map_sub, map_sub, map_sub, hcub, h2, awLp_comm, show awLp r A (n + 1)
        (y (n + 1)) = 0 from sub_eq_zero.mpr (awDiffOp_awEigenPoly hr0 hr_pow hA (n + 1)),
        map_zero]; ring
    have hp_deg : p.natDegree ≤ n := by
      have hm1 := (monic_X.mul (monic_awEigenPoly r A n)).ne_zero
      have hxdeg : (X * y n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hm1, natDegree_mul X_ne_zero (monic_awEigenPoly r A n).ne_zero,
          natDegree_X, natDegree_awEigenPoly, add_comm]
      have hd_lt : (X * y n - y (n + 1)).degree < ((n + 1 : ℕ) : WithBot ℕ) := hxdeg ▸
        degree_sub_lt_left (hxdeg.trans (by rw [degree_eq_natDegree
          (monic_awEigenPoly r A (n + 1)).ne_zero, natDegree_awEigenPoly])) hm1 (by
            rw [(monic_X.mul (monic_awEigenPoly r A n)).leadingCoeff,
              (monic_awEigenPoly r A (n + 1)).leadingCoeff])
      exact (natDegree_sub_le _ _).trans (max_le (natDegree_le_of_degree_lt_coe hd_lt)
        ((natDegree_C_mul_le _ _).trans (natDegree_awEigenPoly r A n).le))
    have hLm1 : awLp r A (n - 1) p = 0 := awLp_inj hr0 hr_pow ((awLp_natDegree_le _ _ _ _).trans
      hp_deg) (fun j hj ↦ awDiffOp_eigenval_ne hr0 hr_pow hA (by omega)) hLpn
    have hp_le_nm1 : p.natDegree ≤ n - 1 := by
      by_contra hgt; push Not at hgt; have hpd : p.natDegree = n := le_antisymm hp_deg (by omega)
      have htop := coeff_awDiffOp_natDegree hr0 hr_pow A p
      have hpeq : awDiffOp r A p = C (A.eigenval r (n - 1)) * p := sub_eq_zero.mp hLm1
      rw [hpeq, coeff_C_mul, hpd] at htop
      exact awDiffOp_eigenval_ne hr0 hr_pow hA (by omega : n ≠ n - 1) (mul_right_cancel₀ (by
        have h := (leadingCoeff_ne_zero (p := p)).mpr fun h0 ↦ by rw [h0] at hpd; simp at hpd; omega
        rwa [leadingCoeff, hpd] at h) htop.symm)
    refine ⟨p.coeff (n - 1), ?_⟩; rcases eq_or_lt_of_le hn with rfl | hgt
    · have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp_le_nm1)
      rw [Nat.sub_self, show y 0 = 1 from awEigenPoly_zero r A, mul_one]; linear_combination hpC
    · have hlt := degree_sub_natDeg_lt hp_le_nm1 (natDegree_awEigenPoly r A (n - 1))
        (monic_awEigenPoly r A (n - 1)).ne_zero
      rw [(monic_awEigenPoly r A (n - 1)).leadingCoeff, inv_one, mul_one] at hlt
      exact sub_eq_zero.mp (awLp_inj hr0 hr_pow (k := n - 1) (natDegree_le_of_degree_lt_coe
        (k := n - 2) (by rwa [show n - 2 + 1 = n - 1 by omega]))
        (fun j hj ↦ awDiffOp_eigenval_ne hr0 hr_pow hA (by omega)) (by
          rw [map_sub, awLp_C_mul, hLm1, show awLp r A (n - 1) (y (n - 1)) = 0 from
            sub_eq_zero.mpr (awDiffOp_awEigenPoly hr0 hr_pow hA (n - 1)), mul_zero, sub_zero])) ▸
        by ring
  obtain ⟨c, hrec⟩ := hex; suffices hc : c = awRecC r A n by rwa [← hc]
  have hy1_eq : ∀ {B : AWQuintic K}, (∀ m, B.a0 ≠ B.a4 * (r ^ 2) ^ m) →
      awEigenPoly r B 1 = X - C (awRecB r B 0) := fun hB ↦ by
    have h := awEigenPoly_threeTerm_zero hr0 hr_pow hB; rw [awEigenPoly_zero, mul_one] at h
    linear_combination -h
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have h0 := congrArg (fun p : K[X] ↦ p.coeff 0) hrec; dsimp only [y] at h0
    rw [Nat.sub_self, awEigenPoly_zero, mul_one, hy1_eq hA, awEigenPoly_two_eq hr0 hr_pow hA,
      coeff_X_mul_zero] at h0
    have h0' : 0 = awDeg2P0 q A + -(awRecB r A 1 * awRecB r A 0) + c := by
      simpa [coeff_X_pow] using h0
    have ha0 := sub_ne_zero.mpr (by simpa using hA 0)
    have ha1 : A.a0 - q * A.a4 ≠ 0 := sub_ne_zero.mpr (by simpa [mul_comm A.a4] using hA 1)
    have ha2 : A.a0 - q ^ 2 * A.a4 ≠ 0 := sub_ne_zero.mpr (by simpa [mul_comm A.a4] using hA 2)
    rw [show c = awRecB r A 1 * awRecB r A 0 - awDeg2P0 q A by linear_combination -h0',
      awRecC_one, awRecB_zero, awRecB_succ, awDeg2P0, aw_phiPoly_eq]
    simp only [pow_zero, mul_one, show r ^ 2 = q from rfl, show A.a0 - A.a4 * q = A.a0 - q * A.a4
      by ring, show A.a0 - A.a4 * q ^ 2 = A.a0 - q ^ 2 * A.a4 by ring]
    field_simp [hq0, hq1, ha0, ha1, ha2]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hγ := awGamma_all_ne_zero hr0 hr_pow; have hsd := awDeriv_iterate_awEigenPoly hr0 hr_pow hA
    have hadd : ∀ (p₁ p₂ : K[X]) (m : ℕ), (awDeriv r)^[m] (p₁ + p₂) = (awDeriv r)^[m] p₁ +
        (awDeriv r)^[m] p₂ := fun p₁ p₂ m ↦ by
      induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', ih]
    have hd := congrArg (fun p : K[X] ↦ ((awDeriv r)^[k + 1] p).coeff 0) hrec; dsimp only [y] at hd
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 + 1 = k + 3 by omega,
      awDeriv_iterate_X_mul hr0 hr2 (by omega : 1 ≤ k + 1), show k + 1 - 1 = k by omega, hadd,
      hadd, awDeriv_C_mul_iterate, awDeriv_C_mul_iterate, show k + 2 = 2 + k by omega, hsd 2 k,
      awAvg_C_mul, show 2 + k = 1 + (k + 1) by omega, hsd 1 (k + 1),
      show k + 3 = 2 + (k + 1) by omega, hsd 2 (k + 1),
      show (awDeriv r)^[k + 1] (awEigenPoly r A (k + 1)) = (awDeriv r)^[k + 1] (awEigenPoly r A
        (0 + (k + 1))) by rw [zero_add], hsd 0 (k + 1), awEigenPoly_zero, mul_one,
      awEigenPoly_two_eq hr0 hr_pow (awShift_nonresonant hA k),
      awEigenPoly_two_eq hr0 hr_pow (awShift_nonresonant hA (k + 1)),
      hy1_eq (awShift_nonresonant hA (k + 1))] at hd
    simp only [map_add, awAvg_X_sq, awAvg_C_mul, awAvg_X, awAvg_C, mul_assoc (C (awDelta r _)) X,
      coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_zero, coeff_C, coeff_X_pow,
      coeff_X_zero, zero_add, add_zero, mul_zero, zero_sub, OfNat.zero_ne_ofNat, ↓reduceIte] at hd
    have hfk1 := awGammaFact_all_ne_zero hr0 hr_pow (k + 1); have hg2 := hγ 2 (by omega)
    have hf2 : awGammaFact r 2 = awGamma r 2 := by rw [awGammaFact_succ, awGammaFact_one hr0 hr2,
      one_mul]
    have hf1 := awGammaFact_succ r (k + 1)
    have hf3 : awGammaFact r (k + 3) =
        awGammaFact r (k + 1) * awGamma r (k + 2) * awGamma r (k + 3) := by
      rw [awGammaFact_succ, hf1]
    rw [show 1 + (k + 1) = k + 2 by omega, show 2 + (k + 1) = k + 3 by omega, hf1, hf3, hf2,
      awGammaFact_one hr0 hr2, awGammaFact_zero, div_one, div_one] at hd
    have hc_div := mul_left_cancel₀ hfk1 (show awGammaFact r (k + 1) * (awGamma r (k + 1) *
        awGamma r (k + 2) / awGamma r 2 * ((1 - awDelta r 2) / 2 + awDeg2P0 q (A.shift r k))) =
      awGammaFact r (k + 1) * (awGamma r (k + 2) * awGamma r (k + 3) / awGamma r 2 *
        awDeg2P0 q (A.shift r ((k + 1 : ℕ) : ℤ)) - awRecB r A (k + 2) * awGamma r (k + 2) *
          awRecB r (A.shift r ((k + 1 : ℕ) : ℤ)) 0 + c) by
      linear_combination (norm := (field_simp [hg2]; ring)) hd)
    set v := r ^ k; set u := v ^ 2
    have hv0 : v ≠ 0 := pow_ne_zero k hr0; have hu0 : u ≠ 0 := pow_ne_zero 2 hv0
    have hq_eq : q ^ k = u := by dsimp [q, u, v]; rw [← pow_mul, mul_comm 2 k, pow_mul]
    have hsub_r : r - r⁻¹ ≠ 0 := fun h ↦ hr2 (by
      have hm := congrArg (r * ·) h; simp only [mul_sub, mul_inv_cancel₀ hr0, mul_zero] at hm
      dsimp [q]; linear_combination hm)
    have hgk : ∀ j : ℕ, awGamma r (k + j) = (q ^ j * u - 1) / (r ^ j * r⁻¹ * v * (q - 1)) :=
      fun j ↦ by
        rw [awGamma_def, inv_pow, show r ^ (k + j) = r ^ j * v from
            pow_add r k j ▸ mul_comm v (r ^ j), mul_inv,
          show q ^ j = (r ^ j) ^ 2 by dsimp [q]; rw [← pow_mul, mul_comm 2 j, pow_mul]]
        dsimp [q, u]; field_simp [hr0, hv0, hsub_r]
    have hd_all : ∀ j : ℕ, 1 ≤ j → A.a0 - A.a4 * q ^ j * u ^ 2 ≠ 0 := fun j _ h ↦ hA (2 * k + j)
      (by rw [pow_add, mul_comm 2 k, pow_mul, hq_eq, mul_comm]; linear_combination h)
    have hd1 : A.a0 - A.a4 * q * u ^ 2 ≠ 0 := by simpa only [pow_one] using hd_all 1 le_rfl
    have hsh_pow : ∀ (s : ℕ) (t : K), r ^ s = t → A.shift r (s : ℤ) =
        ⟨A.a0, t * A.a1, t ^ 2 * A.a2, t ^ 3 * A.a3, t ^ 4 * A.a4⟩ := fun s t ht ↦ by
      have hz : ∀ m : ℕ, r ^ ((m : ℤ) * (s : ℤ)) = t ^ m :=
        fun m ↦ by rw [mul_comm, zpow_mul, zpow_natCast, zpow_natCast, ht]
      rw [aw_shift_eq, zpow_natCast, show (2 : ℤ) * s = ((2 : ℕ) : ℤ) * s from rfl, hz 2,
        show (3 : ℤ) * s = ((3 : ℕ) : ℤ) * s from rfl, hz 3,
        show (4 : ℤ) * s = ((4 : ℕ) : ℤ) * s from rfl, hz 4, ht]
    have hp0_s : ∀ s : ℕ, awDeg2P0 q (A.shift r (s : ℤ)) = (q - 1) * (A.a0 - A.a2 * q ^ s +
        A.a4 * (q ^ s) ^ 2) / (4 * (A.a0 - A.a4 * q * (q ^ s) ^ 2)) + q * q ^ s *
        (A.a1 - A.a3 * q * q ^ s) * (A.a1 - A.a3 * q ^ s) / (4 * (A.a0 - A.a4 * q * (q ^ s) ^ 2) *
        (A.a0 - A.a4 * q ^ 2 * (q ^ s) ^ 2)) := fun s ↦ by
      rw [hsh_pow s (r ^ s) rfl, awDeg2P0]; dsimp only
      have hrs : (r ^ s) ^ 2 = q ^ s := by dsimp [q]; rw [← pow_mul, mul_comm s 2, pow_mul]
      rw [show (r ^ s) ^ 3 = r ^ s * q ^ s by rw [← hrs]; ring,
        show (r ^ s) ^ 4 = (q ^ s) ^ 2 by rw [← hrs]; ring]
      congr 1 <;> [congr 1; congr 1] <;> ring
    have hp0_k := hp0_s k; rw [hq_eq] at hp0_k
    have hp0_kp1 := hp0_s (k + 1); rw [pow_succ', hq_eq] at hp0_kp1
    have hb_eq : awRecB r A (k + 2) * awGamma r (k + 2) *
          awRecB r (A.shift r ((k + 1 : ℕ) : ℤ)) 0 = (u * q * (A.a0 * (A.a1 * q - A.a3 *
            (q ^ 3 * u + q ^ 2 * u - 1)) + A.a4 * u * q * (A.a1 * (q ^ 3 * u - q - 1) +
            A.a3 * q ^ 2 * u)) / (2 * (A.a0 - A.a4 * (u * q) ^ 2) *
            (A.a0 - A.a4 * q ^ 2 * (u * q) ^ 2))) * ((q ^ 2 * u - 1) * (A.a1 - q * u * A.a3) /
            (2 * (q - 1) * (A.a0 - A.a4 * q ^ 2 * u ^ 2))) := by
      rw [show k + 2 = (k + 1) + 1 by omega, awRecB_succ, awRecB_zero,
        hsh_pow (k + 1) (r * v) (by rw [pow_succ, mul_comm]), hgk 2]; dsimp only
      have hrv2 : (r * v) ^ 2 = q * u := mul_pow r v 2
      rw [show (r ^ 2) ^ (k + 1) = u * q by rw [pow_succ, ← hq_eq], show r ^ 2 = q from rfl,
        show (r * v) ^ 3 = r * v * (q * u) by rw [← hrv2]; ring, show (r * v) ^ 4 = q ^ 2 * u ^ 2
          by rw [show (r * v) ^ 4 = ((r * v) ^ 2) ^ 2 by ring, hrv2]; ring, mul_assoc,
        show (r * v * A.a1 - r * v * (q * u) * A.a3) / (2 * (A.a0 - q ^ 2 * u ^ 2 * A.a4)) =
          r * v * ((A.a1 - q * u * A.a3) / (2 * (A.a0 - A.a4 * q ^ 2 * u ^ 2))) by ring,
        show (q ^ 2 * u - 1) / (q * r⁻¹ * v * (q - 1)) * (r * v * ((A.a1 - q * u * A.a3) /
          (2 * (A.a0 - A.a4 * q ^ 2 * u ^ 2)))) = (q ^ 2 * u - 1) * (A.a1 - q * u * A.a3) /
          (2 * (q - 1) * (A.a0 - A.a4 * q ^ 2 * u ^ 2)) by
            field_simp [hr0, hv0, hq0, hq1', hd_all 2 (by omega)]
            rw [show r ^ 2 = q from rfl]; ring]
      congr 1; ring
    have hg2_eq : awGamma r 2 = (q + 1) / r := by
      rw [awGamma_two hr0 hr2, awAlpha_def]; field_simp [hr0]; ring
    rw [show awGamma r (k + 1) * awGamma r (k + 2) / awGamma r 2 =
          (q * u - 1) * (q ^ 2 * u - 1) / (u * (q - 1) ^ 2 * (q + 1)) by
        rw [hgk 1, hgk 2, hg2_eq]; field_simp [hr0, hv0, hq1', hqp1]
        rw [show v ^ 2 = u from rfl]; ring,
      show awGamma r (k + 2) * awGamma r (k + 3) / awGamma r 2 =
          (q ^ 2 * u - 1) * (q ^ 3 * u - 1) / (q * u * (q - 1) ^ 2 * (q + 1)) by
        rw [hgk 2, hgk 3, hg2_eq]; field_simp [hr0, hv0, hq0, hq1', hqp1]
        rw [show r ^ 2 = q from rfl, show v ^ 2 = u from rfl]; ring,
      show (1 - awDelta r 2) / 2 = -(1 - q) ^ 2 / (4 * q) by
        rw [awDelta_def, inv_pow, show r ^ 2 = q from rfl]; field_simp [hr0]; ring,
      hp0_k, hp0_kp1, hb_eq] at hc_div
    have hid_alg : ∀ x y a0 a1 a2 a3 a4 : K, x ≠ 0 → y ≠ 0 → x - 1 ≠ 0 → x + 1 ≠ 0 →
        a0 - a4 * x * y ^ 2 ≠ 0 → a0 - a4 * x ^ 2 * y ^ 2 ≠ 0 →
        a0 - a4 * x ^ 3 * y ^ 2 ≠ 0 → a0 - a4 * x ^ 4 * y ^ 2 ≠ 0 →
        let p0 := fun t ↦ (x - 1) * (a0 - a2 * t + a4 * t ^ 2) / (4 * (a0 - a4 * x * t ^ 2)) +
          x * t * (a1 - a3 * x * t) * (a1 - a3 * t) /
            (4 * (a0 - a4 * x * t ^ 2) * (a0 - a4 * x ^ 2 * t ^ 2))
        (x * y - 1) * (x ^ 2 * y - 1) / (y * (x - 1) ^ 2 * (x + 1)) * (-(1 - x) ^ 2 / (4 * x) +
          p0 y) - ((x ^ 2 * y - 1) * (x ^ 3 * y - 1) / (x * y * (x - 1) ^ 2 * (x + 1)) *
            p0 (x * y) - (y * x * (a0 * (a1 * x - a3 * (x ^ 3 * y + x ^ 2 * y - 1)) + a4 * y *
              x * (a1 * (x ^ 3 * y - x - 1) + a3 * x ^ 2 * y)) / (2 * (a0 - a4 * (y * x) ^ 2) *
              (a0 - a4 * x ^ 2 * (y * x) ^ 2))) * ((x ^ 2 * y - 1) * (a1 - x * y * a3) /
              (2 * (x - 1) * (a0 - a4 * x ^ 2 * y ^ 2))) +
            (1 - x ^ 2 * y) * (a0 - a4 * y) * (⟨a0, a1, a2, a3, a4⟩ : AWQuintic K).phiPoly
              (x * y) / (4 * (a0 - a4 * x * y ^ 2) * (a0 - a4 * x ^ 2 * y ^ 2) ^ 2 *
                (a0 - a4 * x ^ 3 * y ^ 2))) = 0 := fun x y a0 a1 a2 a3 a4 _ _ _ _ h1 h2 h3 h4 ↦ by
      dsimp only; rw [aw_phiPoly_eq,
        show a0 - a4 * x * (x * y) ^ 2 = a0 - a4 * x ^ 3 * y ^ 2 by ring,
        show a0 - a4 * x ^ 2 * (x * y) ^ 2 = a0 - a4 * x ^ 4 * y ^ 2 by ring,
        show a0 - a4 * (y * x) ^ 2 = a0 - a4 * x ^ 2 * y ^ 2 by ring,
        show a0 - a4 * x ^ 2 * (y * x) ^ 2 = a0 - a4 * x ^ 4 * y ^ 2 by ring]
      generalize hD1 : a0 - a4 * x * y ^ 2 = d1 at h1 ⊢
      generalize hD2 : a0 - a4 * x ^ 2 * y ^ 2 = d2 at h2 ⊢
      generalize hD3 : a0 - a4 * x ^ 3 * y ^ 2 = d3 at h3 ⊢
      generalize hD4 : a0 - a4 * x ^ 4 * y ^ 2 = d4 at h4 ⊢
      rw [show 1 - x = -(x - 1) by ring]; field_simp; rw [← hD1, ← hD2, ← hD3, ← hD4]; ring
    have hid := hid_alg q u A.a0 A.a1 A.a2 A.a3 A.a4 hq0 hu0 hq1' hqp1 hd1
      (hd_all 2 (by omega)) (hd_all 3 (by omega)) (hd_all 4 (by omega))
    dsimp only at hid; rw [awRecC_succ_succ]; dsimp only; rw [show r ^ 2 = q from rfl, hq_eq]
    change _ - (_ - _ + _ * A.phiPoly (q * u) / _) = 0 at hid; linear_combination hid - hc_div

/-- Identification of `awEigenPoly r A n` with `monicThreeTerm (awRecB r A) (awRecC r A)`. -/
theorem awEigenPoly_eq_monicThreeTerm {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) {A : AWQuintic K}
    (hA : ∀ m : ℕ, A.a0 ≠ A.a4 * (r ^ 2) ^ m) (n : ℕ) :
    awEigenPoly r A n = monicThreeTerm (awRecB r A) (awRecC r A) n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [awEigenPoly_zero, monicThreeTerm_zero]
  | one =>
    have h0 := awEigenPoly_threeTerm_zero hr0 hr_pow hA
    rw [awEigenPoly_zero, mul_one] at h0; rw [monicThreeTerm_one]; linear_combination -h0
  | more m ih0 ih1 =>
    have hrec := awEigenPoly_threeTerm hr0 hr_pow hA (by omega : 1 ≤ m + 1)
    rw [Nat.add_sub_cancel] at hrec; rw [monicThreeTerm_add_two, ← ih0, ← ih1]
    linear_combination -hrec
end RecProofs

end Polynomial

