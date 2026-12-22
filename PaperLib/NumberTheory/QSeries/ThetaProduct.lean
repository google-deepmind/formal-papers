module

public import PaperLib.Analysis.QCalculus.QuintupleProduct
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.Normed.Field.Instances
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Analytic Ramanujan Theta Functions, Quintuple-Product Derivative, and Lambert Series

This module develops the analytic theory of Ramanujan's general two-variable theta function
$f(a, b) = \sum_{k \in \mathbb{Z}} a^{k(k+1)/2} b^{k(k-1)/2}$ (via `QAnalogue.jacobiTerm`), its
unary specializations $\varphi(q) = f(q, q)$ and $\psi(q) = f(q, q^3)$ over normed fields,
Ramanujan's theta addition identity, the derivative of Watson's quintuple product at $x = -1$, and
convergent divisor-sum Lambert series identities:

1. **General Ramanujan theta function** (`QSeries.ramanujanTheta`): symmetry, degenerate boundary
   evaluations at $a = 0$ and $b = 0$, absolute convergence on $\lVert a b \rVert < 1$, and
   infinite $q$-Pochhammer product representation via the Jacobi triple product.
2. **Specializations $\varphi$ and $\psi$** (`QSeries.thetaPhi`, `QSeries.thetaPsi`): series and
   infinite $q$-Pochhammer evaluations, product relations linking $\varphi(q)$, $\varphi(-q)$,
   $\psi(q)$, $\psi(-q)$, and $(q^2; q^2)_\infty$, general nonvanishing on $\lVert q \rVert < 1$,
   and strict positivity over $\mathbb{R}$ on $\lvert q \rvert < 1$.
3. **Ramanujan's theta addition identity** (`QSeries.ramanujanTheta_mul_ramanujanTheta`):
   $f(a, a b^2) f(b, a^2 b) = f(a, b) \psi(a b)$ on $\lVert a b \rVert < 1$.
4. **Quintuple-product differentiation at $x = -1$**: complex derivative of
   `QCalculus.quintupleProduct` at $x = -1$ and the weighted pentagonal series
   $\sum_{k \in \mathbb{Z}} (6 k + 1) q^{k(3k+1)/2} = (q; q)_\infty^3 (q; q^2)_\infty^2 =
   \varphi(-q)^2 (q; q)_\infty$.
5. **Analytic Lambert series**: divisor-sum expansions for $\sum_{k \ge 1} k^s q^k / (1 - q^k)$,
   $\sum_{k \ge 1} (-1)^{k - 1} k^s q^k / (1 - q^k)$, and
   $\sum_{k \ge 1} k^s q^k / (1 + q^k)$ on $\lVert q \rVert < 1$.

## Main declarations

* `QSeries.ramanujanTheta`, `QSeries.ramanujanTheta_def`, `QSeries.ramanujanTheta_zero_left`,
  `QSeries.ramanujanTheta_zero_right`, `QSeries.ramanujanTheta_comm`,
  `QSeries.summable_norm_jacobiTerm`, `QSeries.hasSum_ramanujanTheta`,
  `QSeries.ramanujanTheta_eq_qPochhammerInf`.
* `QSeries.thetaPhi`, `QSeries.thetaPsi`, `QSeries.thetaPhi_def`, `QSeries.thetaPsi_def`,
  `QSeries.thetaPhi_zero`, `QSeries.thetaPsi_zero`, `QSeries.hasSum_thetaPhi`,
  `QSeries.thetaPhi_eq_one_add_two_mul_tsum`, `QSeries.hasSum_thetaPsi`,
  `QSeries.thetaPsi_eq_tsum`, `QSeries.thetaPhi_eq_qPochhammerInf`,
  `QSeries.thetaPhi_neg_eq_qPochhammerInf`, `QSeries.thetaPsi_eq_qPochhammerInf`,
  `QSeries.qPochhammerInf_mul_thetaPsi`, `QSeries.thetaPsi_sq_mul_thetaPhi_neg`,
  `QSeries.thetaPsi_neg_sq_mul_thetaPhi`, `QSeries.thetaPhi_mul_qPochhammerInf_sq`,
  `QSeries.thetaPhi_neg_ne_zero`, `QSeries.thetaPsi_ne_zero`, `QSeries.thetaPhi_pos`,
  `QSeries.thetaPhi_neg_pos`, `QSeries.thetaPsi_pos`, `QSeries.thetaPsi_neg_pos`.
* `QSeries.ramanujanTheta_mul_ramanujanTheta`.
* `QSeries.hasDerivAt_quintupleProduct_neg_one`, `QSeries.tsum_six_mul_add_one_mul_pow_pentagonal`,
  `QSeries.tsum_six_mul_add_one_mul_pow_pentagonal_eq_thetaPhi_neg`.
* `QSeries.hasSum_lambert_sigma`, `QSeries.tsum_lambert_sigma`, `QSeries.hasSum_lambert_altSigma`,
  `QSeries.tsum_lambert_altSigma`, `QSeries.hasSum_lambert_oddSignSigma`,
  `QSeries.tsum_lambert_oddSignSigma`.

## Formalization notes

None.

## References

* Masato Kobayashi, *Applications of Ramanujan's work on Eisenstein series*, arXiv:2304.13978
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QSeries

/-! ### General Ramanujan Theta Function `ramanujanTheta` -/

section RamanujanTheta

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred_nat (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri_nat m

private lemma tri_pred_add_nat (n : ℕ) : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
  have h1 := two_mul_tri_nat n
  have h2 := two_mul_tri_pred_nat n
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel] at h2 ⊢; linarith

private lemma jacobiTerm_natCast_eq {𝕜 : Type*} [NormedField 𝕜] (a b : 𝕜) (n : ℕ) :
    QAnalogue.jacobiTerm a b (n : ℤ) = a ^ n * (a * b) ^ (n * (n - 1) / 2) := by
  rw [QAnalogue.jacobiTerm_natCast, mul_pow, ← mul_assoc, ← pow_add,
    add_comm n (n * (n - 1) / 2), tri_pred_add_nat]

private lemma norm_pow_lt_one_pos {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma summable_norm_jacobiTerm_nat {𝕜 : Type*} [NormedField 𝕜] {a b : 𝕜}
    (hab : ‖a * b‖ < 1) :
    Summable fun n : ℕ ↦ ‖QAnalogue.jacobiTerm a b (n : ℤ)‖ := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ‖a‖ * ‖a * b‖ ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (a * b)) hab).const_mul ‖a‖
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
    jacobiTerm_natCast_eq, jacobiTerm_natCast_eq, norm_mul (a ^ _), norm_mul (a ^ _),
    norm_pow a, norm_pow (a * b), norm_pow a, norm_pow (a * b)]
  have htri : (n + 1) * ((n + 1) - 1) / 2 = n * (n - 1) / 2 + n := by
    rw [Nat.add_sub_cancel, Nat.mul_comm (n + 1) n, tri_pred_add_nat]
  rw [htri, pow_succ', pow_add]
  calc (‖a‖ * ‖a‖ ^ n) * (‖a * b‖ ^ (n * (n - 1) / 2) * ‖a * b‖ ^ n)
      = (‖a‖ * ‖a * b‖ ^ n) * (‖a‖ ^ n * ‖a * b‖ ^ (n * (n - 1) / 2)) := by ring
    _ ≤ (1 / 2) * (‖a‖ ^ n * ‖a * b‖ ^ (n * (n - 1) / 2)) :=
        mul_le_mul_of_nonneg_right hn.le (by positivity)

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Ramanujan's general two-variable theta function
$f(a, b) = \sum_{k \in \mathbb{Z}} a^{k(k+1)/2} b^{k(k-1)/2}$ over a normed field `𝕜`. -/
noncomputable def ramanujanTheta (a b : 𝕜) : 𝕜 := ∑' k : ℤ, QAnalogue.jacobiTerm a b k

/-- Explicit bilateral series formula for `QSeries.ramanujanTheta`. -/
theorem ramanujanTheta_def (a b : 𝕜) :
    ramanujanTheta a b = ∑' k : ℤ, QAnalogue.jacobiTerm a b k := rfl

/-- Boundary evaluation $f(0, b) = 1 + b$ over any normed field `𝕜`. -/
@[simp, grind =]
theorem ramanujanTheta_zero_left (b : 𝕜) : ramanujanTheta (0 : 𝕜) b = 1 + b := by
  rw [ramanujanTheta_def, tsum_eq_sum (s := ({0, -1} : Finset ℤ))]
  · rw [Finset.sum_pair (by norm_num)]
    change QAnalogue.jacobiTerm (0 : 𝕜) b 0 +
      QAnalogue.jacobiTerm (0 : 𝕜) b (Int.negSucc 0) = 1 + b
    rw [QAnalogue.jacobiTerm_zero, QAnalogue.jacobiTerm_negSucc]
    simp
  · intro k hk
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    cases k with
    | ofNat n =>
      rcases n with _ | m
      · exact absurd rfl hk.1
      · have hpos : 0 < (m + 1) * (m + 2) / 2 := Nat.div_pos (by nlinarith) two_pos
        rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, zero_pow hpos.ne', zero_mul]
    | negSucc n =>
      rcases n with _ | m
      · exact absurd rfl hk.2
      · have hpos : 0 < (m + 1) * (m + 2) / 2 := Nat.div_pos (by nlinarith) two_pos
        rw [QAnalogue.jacobiTerm_negSucc, zero_pow hpos.ne', zero_mul]

/-- Symmetry $f(a, b) = f(b, a)$ over any normed field `𝕜`. -/
theorem ramanujanTheta_comm (a b : 𝕜) : ramanujanTheta a b = ramanujanTheta b a := by
  rw [ramanujanTheta_def, ramanujanTheta_def, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun k ↦ QAnalogue.jacobiTerm_neg a b k

/-- Boundary evaluation $f(a, 0) = 1 + a$ over any normed field `𝕜`. -/
@[simp, grind =]
theorem ramanujanTheta_zero_right (a : 𝕜) : ramanujanTheta a (0 : 𝕜) = 1 + a := by
  rw [ramanujanTheta_comm, ramanujanTheta_zero_left]

/-- Absolute summability of `k ↦ QAnalogue.jacobiTerm a b k` over `ℤ` whenever `‖a * b‖ < 1`. -/
theorem summable_norm_jacobiTerm {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    Summable fun k : ℤ ↦ ‖QAnalogue.jacobiTerm a b k‖ := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨summable_norm_jacobiTerm_nat hab, ?_⟩
  refine (summable_norm_jacobiTerm_nat (by rwa [mul_comm] : ‖b * a‖ < 1)).congr fun n ↦ ?_
  rw [QAnalogue.jacobiTerm_neg]

end NormedField

section CompleteNormedField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Convergence of the bilateral series defining `QSeries.ramanujanTheta a b` for
$\lVert a b \rVert < 1$ over any complete normed field `𝕜`. -/
theorem hasSum_ramanujanTheta {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    HasSum (QAnalogue.jacobiTerm a b) (ramanujanTheta a b) :=
  (summable_norm_jacobiTerm hab).of_norm.hasSum

/-- Jacobi triple product representation of `QSeries.ramanujanTheta`: for $\lVert a b \rVert < 1$,
$a \ne 0$, and $b \ne 0$ over a complete normed field `𝕜`,
$f(a, b) = (-a; a b)_\infty (-b; a b)_\infty (a b; a b)_\infty$. -/
theorem ramanujanTheta_eq_qPochhammerInf {a b : 𝕜} (hab : ‖a * b‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    ramanujanTheta a b =
      TauCeti.qPochhammerInf (-a) (a * b) * TauCeti.qPochhammerInf (-b) (a * b) *
        TauCeti.qPochhammerInf (a * b) (a * b) := by
  have hq0 : a * b ≠ 0 := mul_ne_zero ha hb
  have hjtp := QCalculus.tsum_jacobi_triple_product_pos hab ha
  rw [show -(a * b) / a = -b by field_simp [ha]] at hjtp
  rw [ramanujanTheta_def]
  have hterm : ∀ k : ℤ, QAnalogue.jacobiTerm a b k = (a * b) ^ (k * (k - 1) / 2) * a ^ k := by
    intro k
    cases k with
    | ofNat n =>
      have hp : ((n : ℤ) * ((n : ℤ) - 1) / 2) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
        cases n with
        | zero => simp
        | succ m =>
          rw [Nat.cast_succ, show (m + 1 : ℤ) - 1 = (m : ℤ) by ring,
            show m + 1 - 1 = m by omega]
          norm_cast
      rw [Int.ofNat_eq_natCast, hp, zpow_natCast, zpow_natCast, jacobiTerm_natCast_eq, mul_comm]
    | negSucc n =>
      have hp : (Int.negSucc n * (Int.negSucc n - 1) / 2) =
          (((n * (n + 1) / 2 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ)) := by
        rw [Int.negSucc_eq]
        have h1 := two_mul_tri_nat n
        have h2 : (-(n + 1 : ℤ)) * (-(n + 1 : ℤ) - 1) = 2 * ((n * (n + 1) / 2 : ℕ) + (n + 1)) := by
          push_cast; linarith
        omega
      rw [QAnalogue.jacobiTerm_negSucc, hp, zpow_add₀ hq0, zpow_natCast, zpow_natCast,
        Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, mul_pow, mul_pow]
      have htri : n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 2) / 2 := by
        have h := tri_pred_add_nat (n + 1)
        rwa [Nat.add_sub_cancel, Nat.mul_comm (n + 1) n] at h
      rw [← htri, pow_add b]
      field_simp [ha]
  calc (∑' k : ℤ, QAnalogue.jacobiTerm a b k)
      = ∑' k : ℤ, (a * b) ^ (k * (k - 1) / 2) * a ^ k := tsum_congr hterm
    _ = TauCeti.qPochhammerInf (a * b) (a * b) * TauCeti.qPochhammerInf (-a) (a * b) *
          TauCeti.qPochhammerInf (-b) (a * b) := hjtp
    _ = _ := by ring

private lemma ramanujanTheta_eq_qPochhammerInf_of_norm_lt_one {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b =
      TauCeti.qPochhammerInf (-a) (a * b) * TauCeti.qPochhammerInf (-b) (a * b) *
        TauCeti.qPochhammerInf (a * b) (a * b) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · exact ramanujanTheta_eq_qPochhammerInf hab ha hb

end CompleteNormedField
end RamanujanTheta

/-! ### Unary Specializations `thetaPhi` and `thetaPsi` -/

section ThetaPhiPsi

private def triIntToNat : ℤ → ℕ
  | Int.ofNat n => 2 * n
  | Int.negSucc n => 2 * n + 1

private def triIntEquivNat : ℤ ≃ ℕ where
  toFun := triIntToNat
  invFun n := if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)
  left_inv k := by
    cases k with
    | ofNat n => simp [triIntToNat]
    | negSucc n => simp [triIntToNat, show (2 * n + 1) % 2 = 1 by omega,
        show (2 * n + 1) / 2 = n by omega]
  right_inv n := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp [triIntToNat]
    · simp [triIntToNat, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]

private lemma jacobiTerm_self_eq {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (k : ℤ) :
    QAnalogue.jacobiTerm q q k = q ^ k.natAbs ^ 2 := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, Int.natAbs_natCast, ← pow_add]
    congr 1
    rcases n with _ | m
    · rfl
    · have h1 := two_mul_tri_nat (m + 1)
      have h2 := two_mul_tri_pred_nat (m + 1)
      rw [Nat.add_sub_cancel] at h2 ⊢
      refine Nat.eq_of_mul_eq_mul_left two_pos ?_
      rw [Nat.mul_add, h1, h2]; ring
  | negSucc n =>
    rw [QAnalogue.jacobiTerm_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one, ← pow_add]
    congr 1
    have h1 := two_mul_tri_nat n
    have h2 := two_mul_tri_nat (n + 1)
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [Nat.mul_add, h1, h2]; ring

private lemma jacobiTerm_cube_self_eq {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (k : ℤ) :
    QAnalogue.jacobiTerm (q ^ 3) q k = q ^ (triIntToNat k * (triIntToNat k + 1) / 2) := by
  cases k with
  | ofNat n =>
    dsimp only [triIntToNat]
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add]
    congr 1
    rcases n with _ | m
    · rfl
    · have h1 := two_mul_tri_nat (m + 1)
      have h2 := two_mul_tri_pred_nat (m + 1)
      have h3 := two_mul_tri_nat (2 * (m + 1))
      rw [Nat.add_sub_cancel] at h2 ⊢
      refine Nat.eq_of_mul_eq_mul_left two_pos ?_
      rw [Nat.mul_add, mul_left_comm 2 3, h1, h2, h3]; ring
  | negSucc n =>
    dsimp only [triIntToNat]
    rw [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    congr 1
    have h1 := two_mul_tri_nat n
    have h2 := two_mul_tri_nat (n + 1)
    have h3 := two_mul_tri_nat (2 * n + 1)
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [Nat.mul_add, mul_left_comm 2 3, h1, h2, h3]; ring

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Ramanujan's unary theta function $\varphi(q) = f(q, q) = \sum_{k \in \mathbb{Z}} q^{|k|^2}$
over a normed field `𝕜`. -/
noncomputable def thetaPhi (q : 𝕜) : 𝕜 := ramanujanTheta q q

/-- Defining specialization formula `thetaPhi q = ramanujanTheta q q`. -/
theorem thetaPhi_def (q : 𝕜) : thetaPhi q = ramanujanTheta q q := rfl

/-- Ramanujan's unary theta function
$\psi(q) = f(q, q^3) = \sum_{n = 0}^{\infty} q^{n(n+1)/2}$ over a normed field `𝕜`. -/
noncomputable def thetaPsi (q : 𝕜) : 𝕜 := ramanujanTheta q (q ^ 3)

/-- Defining specialization formula `thetaPsi q = ramanujanTheta q (q ^ 3)`. -/
theorem thetaPsi_def (q : 𝕜) : thetaPsi q = ramanujanTheta q (q ^ 3) := rfl

/-- Evaluation at zero $\varphi(0) = 1$. -/
@[simp, grind =]
theorem thetaPhi_zero : thetaPhi (0 : 𝕜) = 1 := by simp [thetaPhi_def]

/-- Evaluation at zero $\psi(0) = 1$. -/
@[simp, grind =]
theorem thetaPsi_zero : thetaPsi (0 : 𝕜) = 1 := by simp [thetaPsi_def]

end NormedField

section CompleteNormedField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Bilateral series convergence `HasSum (fun k : ℤ ↦ q ^ k.natAbs ^ 2) (thetaPhi q)` for
$\lVert q \rVert < 1$ over a complete normed field `𝕜`. -/
theorem hasSum_thetaPhi {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℤ ↦ q ^ k.natAbs ^ 2) (thetaPhi q) := by
  have hq2 : ‖q * q‖ < 1 := by
    rw [← sq]; exact norm_pow_lt_one_pos hq two_pos
  exact (hasSum_ramanujanTheta hq2).congr_fun fun k ↦ (jacobiTerm_self_eq q k).symm

/-- One-sided square-series formula $\varphi(q) = 1 + 2 \sum_{n = 0}^{\infty} q^{(n+1)^2}$ for
$\lVert q \rVert < 1$ over a complete normed field `𝕜`. -/
theorem thetaPhi_eq_one_add_two_mul_tsum {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPhi q = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
  have hz : Summable fun k : ℤ ↦ q ^ k.natAbs ^ 2 := (hasSum_thetaPhi hq).summable
  rw [← (hasSum_thetaPhi hq).tsum_eq,
    tsum_int_eq_zero_add_two_mul_tsum_pnat (fun k ↦ by simp [Int.natAbs_neg]) hz,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ q ^ (n : ℤ).natAbs ^ 2)]
  simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero,
    nsmul_eq_mul, Nat.cast_ofNat]
  refine congrArg (1 + 2 * ·) (tsum_congr fun n ↦ ?_)
  rw [Int.natAbs_natCast]

/-- Triangular-series convergence `HasSum (fun n : ℕ ↦ q ^ (n * (n + 1) / 2)) (thetaPsi q)` for
$\lVert q \rVert < 1$ over a complete normed field `𝕜`. -/
theorem hasSum_thetaPsi {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (n * (n + 1) / 2)) (thetaPsi q) := by
  have hq4 : ‖q ^ 3 * q‖ < 1 := by
    rw [show q ^ 3 * q = q ^ 4 by ring]; exact norm_pow_lt_one_pos hq (by decide)
  have hsum : HasSum (QAnalogue.jacobiTerm (q ^ 3) q) (thetaPsi q) := by
    rw [thetaPsi_def, ramanujanTheta_comm]; exact hasSum_ramanujanTheta hq4
  rw [← triIntEquivNat.hasSum_iff]
  exact hsum.congr_fun fun k ↦ (jacobiTerm_cube_self_eq q k).symm

/-- Triangular-series evaluation $\psi(q) = \sum_{n = 0}^{\infty} q^{n(n+1)/2}$ for
$\lVert q \rVert < 1$ over a complete normed field `𝕜`. -/
theorem thetaPsi_eq_tsum {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPsi q = ∑' n : ℕ, q ^ (n * (n + 1) / 2) :=
  (hasSum_thetaPsi hq).tsum_eq.symm

/-- Infinite $q$-Pochhammer product formula $\varphi(q) = (-q; q^2)_\infty^2 (q^2; q^2)_\infty$
for $\lVert q \rVert < 1$ over a complete normed field `𝕜`. -/
theorem thetaPhi_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPhi q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  rw [← (hasSum_thetaPhi hq).tsum_eq, tsum_pow_natAbs_sq_eq_qPochhammerInf hq]

/-- Infinite $q$-Pochhammer product formula $\varphi(-q) = (q; q)_\infty (q; q^2)_\infty$ for
$\lVert q \rVert < 1$ over a complete normed field `𝕜`. -/
theorem thetaPhi_neg_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPhi (-q) = TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2) := by
  rw [thetaPhi_eq_qPochhammerInf (by simpa only [norm_neg] using hq), neg_neg, neg_sq,
    sq (TauCeti.qPochhammerInf q (q ^ 2)), mul_assoc, qPochhammerInf_odd_mul_even hq, mul_comm]

/-- Infinite $q$-Pochhammer product formula $\psi(q) = (-q; q)_\infty (q^2; q^2)_\infty$ for
$\lVert q \rVert < 1$ over a complete normed field `𝕜`. -/
theorem thetaPsi_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPsi q = TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  rw [thetaPsi_eq_tsum hq, tsum_pow_tri_eq_qPochhammerInf hq]

/-- Gauss's product identity $(q; q)_\infty \psi(q) = (q^2; q^2)_\infty^2$ for $\lVert q \rVert < 1$
over a complete normed field `𝕜`. -/
theorem qPochhammerInf_mul_thetaPsi {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q * thetaPsi q = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by
  rw [thetaPsi_eq_qPochhammerInf hq, ← mul_assoc, ← qPochhammerInf_sq_eq_mul_neg hq,
    ← sq (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))]

/-- Cubic product identity $\psi(q)^2 \varphi(-q) = (q^2; q^2)_\infty^3$ for $\lVert q \rVert < 1$
over a complete normed field `𝕜`. -/
theorem thetaPsi_sq_mul_thetaPhi_neg {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPsi q ^ 2 * thetaPhi (-q) = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 := by
  have h1 := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  have h2 := qPochhammerInf_sq_eq_mul_neg hq
  rw [thetaPsi_eq_qPochhammerInf hq, thetaPhi_neg_eq_qPochhammerInf hq]
  calc (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) ^ 2 *
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2))
      = (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2)) *
          (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by ring
    _ = 1 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by rw [h1, ← h2]
    _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 := by ring

/-- Dual cubic product identity $\psi(-q)^2 \varphi(q) = (q^2; q^2)_\infty^3$ for
$\lVert q \rVert < 1$ over a complete normed field `𝕜`. -/
theorem thetaPsi_neg_sq_mul_thetaPhi {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPsi (-q) ^ 2 * thetaPhi q = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 := by
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  simpa only [neg_sq, neg_neg] using thetaPsi_sq_mul_thetaPhi_neg (q := -q) hq'

/-- Quintic product identity
$\varphi(q) (q; q)_\infty^2 (q^4; q^4)_\infty^2 = (q^2; q^2)_\infty^5$ for $\lVert q \rVert < 1$
over a complete normed field `𝕜`. -/
theorem thetaPhi_mul_qPochhammerInf_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPhi q * TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 2 =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 5 := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hodd := qPochhammerInf_odd_mul_even hq
  have hsq2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) =
      TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) := by
    simpa only [show (q ^ 2) ^ 2 = q ^ 4 by ring] using
      QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
  have hodd2 :
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    simpa only [show (q ^ 2) ^ 2 = q ^ 4 by ring] using qPochhammerInf_odd_mul_even hq2
  rw [thetaPhi_eq_qPochhammerInf hq, ← hodd]
  calc (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 2
      = ((TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2)) *
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) ^ 2 *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 := by ring
    _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 5 := by rw [← hsq2, hodd2]; ring

/-- Nonvanishing $\varphi(-q) \ne 0$ for $\lVert q \rVert < 1$ over any complete normed field
`𝕜`. -/
theorem thetaPhi_neg_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) : thetaPhi (-q) ≠ 0 := by
  rw [thetaPhi_neg_eq_qPochhammerInf hq]
  exact mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_pos hq two_pos) hq)

/-- Nonvanishing $\psi(q) \ne 0$ for $\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem thetaPsi_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) : thetaPsi q ≠ 0 := by
  rw [thetaPsi_eq_qPochhammerInf hq]
  exact mul_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa only [norm_neg] using hq))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_pos hq two_pos)
      (norm_pow_lt_one_pos hq two_pos))

end CompleteNormedField

section RealPositivity

private lemma qPochhammerInf_pos_of_abs_lt_one {a q : ℝ} (ha : |a| < 1) (hq : |q| < 1) :
    0 < TauCeti.qPochhammerInf a q := by
  have ha' : ‖a‖ < 1 := by simpa only [Real.norm_eq_abs] using ha
  have hq' : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs] using hq
  have hle : 0 ≤ TauCeti.qPochhammerInf a q := by
    refine ge_of_tendsto (TauCeti.tendsto_qPochhammer hq' a)
      (Filter.Eventually.of_forall fun m ↦ ?_)
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr ?_
    have hlt : a * q ^ k < 1 := by
      refine (le_abs_self (a * q ^ k)).trans_lt ?_
      rw [abs_mul, abs_pow]
      have hpow : |q| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg q) hq.le
      exact (mul_le_of_le_one_right (abs_nonneg a) hpow).trans_lt ha
    exact hlt.le
  exact lt_of_le_of_ne hle (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq' ha').symm

/-- Strict positivity $0 < \varphi(q)$ over $\mathbb{R}$ for $\lvert q \rvert < 1$. -/
theorem thetaPhi_pos {q : ℝ} (hq : |q| < 1) : 0 < thetaPhi q := by
  have hq' : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs] using hq
  have hq2 : |q ^ 2| < 1 := by
    simpa only [Real.norm_eq_abs] using norm_pow_lt_one_pos hq' two_pos
  rw [thetaPhi_eq_qPochhammerInf hq']
  exact mul_pos
    (pow_pos (qPochhammerInf_pos_of_abs_lt_one (by simpa only [abs_neg] using hq) hq2) 2)
    (qPochhammerInf_pos_of_abs_lt_one hq2 hq2)

/-- Strict positivity $0 < \varphi(-q)$ over $\mathbb{R}$ for $\lvert q \rvert < 1$. -/
theorem thetaPhi_neg_pos {q : ℝ} (hq : |q| < 1) : 0 < thetaPhi (-q) :=
  thetaPhi_pos (by simpa only [abs_neg] using hq)

/-- Strict positivity $0 < \psi(q)$ over $\mathbb{R}$ for $\lvert q \rvert < 1$. -/
theorem thetaPsi_pos {q : ℝ} (hq : |q| < 1) : 0 < thetaPsi q := by
  have hq' : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs] using hq
  have hq2 : |q ^ 2| < 1 := by
    simpa only [Real.norm_eq_abs] using norm_pow_lt_one_pos hq' two_pos
  rw [thetaPsi_eq_qPochhammerInf hq']
  exact mul_pos (qPochhammerInf_pos_of_abs_lt_one (by simpa only [abs_neg] using hq) hq)
    (qPochhammerInf_pos_of_abs_lt_one hq2 hq2)

/-- Strict positivity $0 < \psi(-q)$ over $\mathbb{R}$ for $\lvert q \rvert < 1$. -/
theorem thetaPsi_neg_pos {q : ℝ} (hq : |q| < 1) : 0 < thetaPsi (-q) :=
  thetaPsi_pos (by simpa only [abs_neg] using hq)

end RealPositivity
end ThetaPhiPsi

/-! ### Ramanujan's Theta Addition Identity -/

section ThetaAddition

/-- **Ramanujan's theta addition identity**: for $\lVert a b \rVert < 1$ over a complete normed
field `𝕜`, $f(a, a b^2) f(b, a^2 b) = f(a, b) \psi(a b)$. -/
theorem ramanujanTheta_mul_ramanujanTheta {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    ramanujanTheta a (a * b ^ 2) * ramanujanTheta b (a ^ 2 * b) =
      ramanujanTheta a b * thetaPsi (a * b) := by
  set q : 𝕜 := a * b
  have hq : ‖q‖ < 1 := hab
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have haab2 : a * (a * b ^ 2) = q ^ 2 := by dsimp only [q]; ring
  have hba2b : b * (a ^ 2 * b) = q ^ 2 := by dsimp only [q]; ring
  have h1 := ramanujanTheta_eq_qPochhammerInf_of_norm_lt_one (a := a) (b := a * b ^ 2)
    (by rwa [haab2])
  have h2 := ramanujanTheta_eq_qPochhammerInf_of_norm_lt_one (a := b) (b := a ^ 2 * b)
    (by rwa [hba2b])
  have h3 := ramanujanTheta_eq_qPochhammerInf_of_norm_lt_one (a := a) (b := b) hq
  have hpsi := thetaPsi_eq_qPochhammerInf hq
  have hevA : TauCeti.qPochhammerInf (-a) (q ^ 2) * TauCeti.qPochhammerInf (-(a ^ 2 * b)) (q ^ 2) =
      TauCeti.qPochhammerInf (-a) q := by
    rw [show -(a ^ 2 * b) = -a * q by dsimp only [q]; ring]
    exact (QCalculus.qPochhammerInf_eq_mul_even_odd (-a) hq).symm
  have hevB : TauCeti.qPochhammerInf (-b) (q ^ 2) * TauCeti.qPochhammerInf (-(a * b ^ 2)) (q ^ 2) =
      TauCeti.qPochhammerInf (-b) q := by
    rw [show -(a * b ^ 2) = -b * q by dsimp only [q]; ring]
    exact (QCalculus.qPochhammerInf_eq_mul_even_odd (-b) hq).symm
  have hsqq : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q :=
    qPochhammerInf_sq_eq_mul_neg hq
  rw [h1, h2, h3, hpsi, haab2, hba2b]
  calc (TauCeti.qPochhammerInf (-a) (q ^ 2) * TauCeti.qPochhammerInf (-(a * b ^ 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        (TauCeti.qPochhammerInf (-b) (q ^ 2) * TauCeti.qPochhammerInf (-(a ^ 2 * b)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))
      = (TauCeti.qPochhammerInf (-a) (q ^ 2) * TauCeti.qPochhammerInf (-(a ^ 2 * b)) (q ^ 2)) *
          (TauCeti.qPochhammerInf (-b) (q ^ 2) * TauCeti.qPochhammerInf (-(a * b ^ 2)) (q ^ 2)) *
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
        ring
    _ = TauCeti.qPochhammerInf (-a) q * TauCeti.qPochhammerInf (-b) q *
          ((TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q) *
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by rw [hevA, hevB, hsqq]
    _ = _ := by ring

end ThetaAddition

/-! ### Derivative of Watson's Quintuple Product at `x = -1` -/

section QuintupleDerivative

/-- Complex derivative of Watson's quintuple product at $x = -1$: for $\lVert q \rVert < 1$,
$\frac{d}{dx}\big|_{x = -1} \mathcal{Q}(x; q) = (q; q)_\infty^3 (q; q^2)_\infty^2$. -/
theorem hasDerivAt_quintupleProduct_neg_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (fun x : ℂ ↦ QCalculus.quintupleProduct x q)
      (TauCeti.qPochhammerInf q q ^ 3 * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) (-1) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq two_pos
  have hsplit : (fun x : ℂ ↦ QCalculus.quintupleProduct x q) =
      fun x : ℂ ↦ TauCeti.qTheta q (-x) *
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q / x ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q * x ^ 2) (q ^ 2)) := by
    funext x
    rw [QCalculus.quintupleProduct_def, TauCeti.qTheta_eq_qPochhammerInf_mul hq (-x),
      show q * (-x)⁻¹ = -q / x by ring]
    ring
  rw [hsplit]
  have htheta : HasDerivAt (fun x : ℂ ↦ TauCeti.qTheta q (-x))
      (TauCeti.qPochhammerInf q q ^ 2) (-1) := by
    have h1 : HasDerivAt (TauCeti.qTheta q) (-(TauCeti.qPochhammerInf q q ^ 2)) 1 := by
      simpa only [qPochhammerInf_self_eq_tprod hq] using TauCeti.hasDerivAt_qTheta_one hq
    have hcomp := h1.comp_of_eq (-1 : ℂ) (hasDerivAt_neg (-1 : ℂ)) (by norm_num)
    simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using hcomp
  have hg : DifferentiableAt ℂ (fun x : ℂ ↦ TauCeti.qPochhammerInf q q *
      TauCeti.qPochhammerInf (q / x ^ 2) (q ^ 2) *
      TauCeti.qPochhammerInf (q * x ^ 2) (q ^ 2)) (-1) := by
    have hxsq : DifferentiableAt ℂ (fun x : ℂ ↦ x ^ 2) (-1) := (differentiableAt_id).pow 2
    have hdiv : DifferentiableAt ℂ (fun x : ℂ ↦ q / x ^ 2) (-1) :=
      (differentiableAt_const q).div hxsq (by norm_num)
    have hmul : DifferentiableAt ℂ (fun x : ℂ ↦ q * x ^ 2) (-1) :=
      (differentiableAt_const q).mul hxsq
    exact ((differentiableAt_const _).mul
      ((TauCeti.differentiable_qPochhammerInf_left hq2).differentiableAt.comp (-1) hdiv)).mul
      ((TauCeti.differentiable_qPochhammerInf_left hq2).differentiableAt.comp (-1) hmul)
  have hprod := htheta.mul hg.hasDerivAt
  have h0 : TauCeti.qTheta q (-(-1 : ℂ)) = 0 := by simp
  rw [h0, zero_mul, add_zero] at hprod
  convert hprod using 1
  rw [neg_one_sq, div_one, mul_one]; ring

private lemma norm_zpow_le_two_add_half {w : ℂ} (hw_lo : 1 / 2 ≤ ‖w‖) (hw_hi : ‖w‖ ≤ 2)
    (m : ℤ) : ‖w ^ m‖ ≤ ‖(2 : ℂ) ^ m‖ + ‖(1 / 2 : ℂ) ^ m‖ := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, zpow_natCast, norm_pow, norm_pow,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (norm_nonneg w) hw_hi n) (norm_nonneg _)
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, zpow_neg, zpow_neg, ← Nat.cast_succ, zpow_natCast,
      zpow_natCast, zpow_natCast, norm_inv, norm_inv, norm_inv, norm_pow, norm_pow, norm_pow,
      show ‖(1 / 2 : ℂ)‖ = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_inv]
    refine le_add_of_nonneg_of_le (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) ?_
    have hle : ‖w‖⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) hw_lo).trans_eq (by norm_num)
    rw [← inv_pow, Nat.succ_eq_add_one]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg w)) hle (n + 1)

private lemma quintuple_term_deriv_neg_one (q : ℂ) (k : ℤ) :
    HasDerivAt
      (fun w : ℂ ↦ (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) * (w ^ (3 * k) + w ^ (1 - 3 * k)))
      (((1 - 6 * k : ℤ) : ℂ) * q ^ (k * (3 * k - 1) / 2)) (-1) := by
  have h1 := hasDerivAt_zpow (3 * k) (-1 : ℂ) (Or.inl (by norm_num))
  have h2 := hasDerivAt_zpow (1 - 3 * k) (-1 : ℂ) (Or.inl (by norm_num))
  have hsum := (h1.add h2).const_mul ((-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2))
  convert hsum using 1
  have hneg1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (3 * k - 1) = -1 := by
    rw [← zpow_add₀ (by norm_num), show k + (3 * k - 1) = 2 * (2 * k - 1) + 1 by omega,
      zpow_add₀ (by norm_num), zpow_one, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow,
      one_mul]
  have hneg2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (1 - 3 * k - 1) = 1 := by
    rw [← zpow_add₀ (by norm_num), show k + (1 - 3 * k - 1) = 2 * (-k) by omega,
      zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
  have hmul : (-1 : ℂ) ^ k * (((3 * k : ℤ) : ℂ) * (-1 : ℂ) ^ (3 * k - 1) +
      ((1 - 3 * k : ℤ) : ℂ) * (-1 : ℂ) ^ (1 - 3 * k - 1)) = ((1 - 6 * k : ℤ) : ℂ) := by
    calc (-1 : ℂ) ^ k * (((3 * k : ℤ) : ℂ) * (-1 : ℂ) ^ (3 * k - 1) +
          ((1 - 3 * k : ℤ) : ℂ) * (-1 : ℂ) ^ (1 - 3 * k - 1))
        = ((3 * k : ℤ) : ℂ) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (3 * k - 1)) +
            ((1 - 3 * k : ℤ) : ℂ) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (1 - 3 * k - 1)) := by ring
      _ = ((3 * k : ℤ) : ℂ) * (-1) + ((1 - 3 * k : ℤ) : ℂ) * 1 := by rw [hneg1, hneg2]
      _ = ((1 - 6 * k : ℤ) : ℂ) := by push_cast; ring
  calc ((1 - 6 * k : ℤ) : ℂ) * q ^ (k * (3 * k - 1) / 2)
      = (-1 : ℂ) ^ k * (((3 * k : ℤ) : ℂ) * (-1 : ℂ) ^ (3 * k - 1) +
          ((1 - 3 * k : ℤ) : ℂ) * (-1 : ℂ) ^ (1 - 3 * k - 1)) * q ^ (k * (3 * k - 1) / 2) := by
        rw [hmul]
    _ = _ := by ring

private lemma pow_pentagonal_zpow_eq (q : ℂ) (k : ℤ) :
    q ^ (k * (3 * k - 1) / 2) = q ^ pentagonal k := by
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hk : k = 0
    · subst hk; simp [pentagonal_def]
    · have h1 : 0 < k * (3 * k - 1) / 2 := by
        have hle : 2 ≤ k * (3 * k - 1) := by rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
        omega
      have h2 : 0 < pentagonal k := by
        have hnat := natCast_pentagonal k
        omega
      rw [zero_zpow _ h1.ne', zero_pow h2.ne']
  · rw [← zpow_natCast q (pentagonal k), natCast_pentagonal]

/-- Weighted pentagonal series identity obtained by differentiating Watson's quintuple product at
$x = -1$: for $q \in \mathbb{C}$ with $\lVert q \rVert < 1$,
$\sum_{k \in \mathbb{Z}} (6k + 1) q^{k(3k + 1)/2} = (q; q)_\infty^3 (q; q^2)_\infty^2$. -/
theorem tsum_six_mul_add_one_mul_pow_pentagonal {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℤ, ((6 * k + 1 : ℤ) : ℂ) * q ^ pentagonal (-k)) =
      TauCeti.qPochhammerInf q q ^ 3 * TauCeti.qPochhammerInf q (q ^ 2) ^ 2 := by
  let U : Set ℂ := Metric.ball (-1 : ℂ) (1 / 2)
  have hU_ne0 : ∀ w ∈ U, w ≠ 0 := fun w hw h0 ↦ by
    rw [Metric.mem_ball, h0, dist_eq_norm, zero_sub, neg_neg, norm_one] at hw; norm_num at hw
  let F : ℤ → ℂ → ℂ := fun k w ↦
    (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) * (w ^ (3 * k) + w ^ (1 - 3 * k))
  let u : ℤ → ℝ := fun k ↦
    ‖(-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) * (2 : ℂ) ^ (3 * k)‖ +
    ‖(-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) * (1 / 2 : ℂ) ^ (3 * k)‖ +
    (‖(-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) * (2 : ℂ) ^ (1 - 3 * k)‖ +
    ‖(-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) * (1 / 2 : ℂ) ^ (1 - 3 * k)‖)
  have hu : Summable u :=
    ((QCalculus.summable_norm_quintuple_product_left hq (by norm_num : (2 : ℂ) ≠ 0)).add
      (QCalculus.summable_norm_quintuple_product_left hq (by norm_num : (1 / 2 : ℂ) ≠ 0))).add
      ((QCalculus.summable_norm_quintuple_product_inv_branch hq (by norm_num : (2 : ℂ) ≠ 0)).add
        (QCalculus.summable_norm_quintuple_product_inv_branch hq (by norm_num : (1 / 2 : ℂ) ≠ 0)))
  have hF_diff : ∀ k : ℤ, DifferentiableOn ℂ (F k) U := fun k w hw ↦
    (((differentiableAt_zpow.mpr (Or.inl (hU_ne0 w hw))).add
      (differentiableAt_zpow.mpr (Or.inl (hU_ne0 w hw)))).const_mul _).differentiableWithinAt
  have hF_le : ∀ (k : ℤ) (w : ℂ), w ∈ U → ‖F k w‖ ≤ u k := fun k w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_hi : ‖w‖ ≤ 2 := by
      have h1 := norm_le_norm_sub_add w (-1 : ℂ); rw [norm_neg, norm_one] at h1; linarith
    have hw_lo : 1 / 2 ≤ ‖w‖ := by
      have h1 := norm_le_norm_sub_add (-1 : ℂ) w
      rw [norm_neg, norm_one, norm_sub_rev] at h1; linarith
    have hb1 := norm_zpow_le_two_add_half hw_lo hw_hi (3 * k)
    have hb2 := norm_zpow_le_two_add_half hw_lo hw_hi (1 - 3 * k)
    dsimp only [F, u]
    have hc : ‖(-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2)‖ *
        (‖w ^ (3 * k)‖ + ‖w ^ (1 - 3 * k)‖) ≤
        ‖(-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2)‖ *
        ((‖(2 : ℂ) ^ (3 * k)‖ + ‖(1 / 2 : ℂ) ^ (3 * k)‖) +
          (‖(2 : ℂ) ^ (1 - 3 * k)‖ + ‖(1 / 2 : ℂ) ^ (1 - 3 * k)‖)) := by
      gcongr
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (norm_nonneg _)).trans (hc.trans_eq ?_))
    simp only [mul_add, ← norm_mul]
  have hneg1 : (-1 : ℂ) ∈ U := Metric.mem_ball_self (by norm_num)
  have hderiv := Complex.hasSum_deriv_of_summable_norm hu hF_diff Metric.isOpen_ball hF_le hneg1
  have heq : (fun w : ℂ ↦ ∑' k : ℤ, F k w) =ᶠ[nhds (-1)]
      fun w : ℂ ↦ QCalculus.quintupleProduct w q := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hneg1] with w hw
    exact QCalculus.tsum_quintuple_product hq (hU_ne0 w hw)
  have hderiv_val : deriv (fun w : ℂ ↦ ∑' k : ℤ, F k w) (-1) =
      TauCeti.qPochhammerInf q q ^ 3 * TauCeti.qPochhammerInf q (q ^ 2) ^ 2 :=
    ((hasDerivAt_quintupleProduct_neg_one hq).congr_of_eventuallyEq heq).deriv
  rw [hderiv_val] at hderiv
  rw [← hderiv.tsum_eq]
  conv_rhs => rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp only [F]
  rw [Equiv.neg_apply, (quintuple_term_deriv_neg_one q (-k)).deriv,
    show (1 - 6 * -k : ℤ) = 6 * k + 1 by omega, pow_pentagonal_zpow_eq]

/-- Equivalent theta-function form of `QSeries.tsum_six_mul_add_one_mul_pow_pentagonal`:
for $q \in \mathbb{C}$ with $\lVert q \rVert < 1$,
$\sum_{k \in \mathbb{Z}} (6k + 1) q^{k(3k + 1)/2} = \varphi(-q)^2 (q; q)_\infty$. -/
theorem tsum_six_mul_add_one_mul_pow_pentagonal_eq_thetaPhi_neg {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℤ, ((6 * k + 1 : ℤ) : ℂ) * q ^ pentagonal (-k)) =
      thetaPhi (-q) ^ 2 * TauCeti.qPochhammerInf q q := by
  rw [tsum_six_mul_add_one_mul_pow_pentagonal hq, thetaPhi_neg_eq_qPochhammerInf hq]
  ring

end QuintupleDerivative

/-! ### Analytic Lambert Series Identities -/

section LambertSeries

section LambertHelpers

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma summable_norm_lambert_prod {f : ℕ → ℕ → 𝕜} {s : ℕ}
    (hf : ∀ k m : ℕ, ‖f k m‖ ≤ (k : ℝ) ^ s) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ+ × ℕ+ ↦ ‖f p.1 p.2 * q ^ ((p.1 : ℕ) * p.2)‖ := by
  have hsigma : Summable fun c : (n : ℕ+) × (n : ℕ).divisorsAntidiagonal ↦
      ‖f c.2.val.1 c.2.val.2 * q ^ (c.2.val.1 * c.2.val.2)‖ := by
    rw [summable_sigma_of_nonneg fun _ ↦ norm_nonneg _]
    refine ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Finset.univ_eq_attach]
    have hdom : Summable fun n : ℕ+ ↦ (n : ℝ) ^ (s + 1) * ‖q‖ ^ (n : ℕ) := by
      have hs : Summable fun n : ℕ ↦ ‖(n : ℝ) ^ (s + 1) * ‖q‖ ^ n‖ :=
        summable_norm_pow_mul_geometric_of_norm_lt_one (s + 1) (by simpa using hq : ‖‖q‖‖ < 1)
      refine (hs.comp_injective PNat.coe_injective).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
        (pow_nonneg (norm_nonneg q) _))
    refine hdom.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [(n : ℕ).divisorsAntidiagonal.sum_attach
        fun x ↦ ‖f x.1 x.2 * q ^ (x.1 * x.2)‖,
      Nat.sum_divisorsAntidiagonal fun d m ↦ ‖f d m * q ^ (d * m)‖]
    have hle_sum : (∑ d ∈ (n : ℕ).divisors, ‖f d ((n : ℕ) / d) * q ^ (d * ((n : ℕ) / d))‖) ≤
        ∑ _ ∈ (n : ℕ).divisors, (n : ℝ) ^ s * ‖q‖ ^ (n : ℕ) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      refine (norm_mul_le _ _).trans ?_
      have hd_le : (d : ℝ) ≤ n := Nat.cast_le.mpr (Nat.divisor_le hd)
      rw [norm_pow]
      exact mul_le_mul (le_trans (hf d _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le s))
        le_rfl (pow_nonneg (norm_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)
    refine hle_sum.trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.card_divisors_le_self n)) (by positivity)
  refine (sigmaAntidiagonalEquivProd.summable_iff.mp ?_).congr fun p ↦ rfl
  exact hsigma.congr fun c ↦ by
    dsimp only [Function.comp_def, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors]; rfl

private lemma hasSum_pnat_geom_mul {r : 𝕜} (hr : ‖r‖ < 1) :
    HasSum (fun m : ℕ+ ↦ r ^ (m : ℕ)) (r / (1 - r)) := by
  have hg := (hasSum_geometric_of_norm_lt_one hr).mul_left r
  rw [div_eq_mul_inv, hasSum_pnat_iff_hasSum_succ]
  refine hg.congr_fun fun m ↦ ?_
  rw [pow_succ']

private lemma hasSum_pnat_neg_geom_mul {r : 𝕜} (hr : ‖r‖ < 1) :
    HasSum (fun m : ℕ+ ↦ (-1 : 𝕜) ^ ((m : ℕ) - 1) * r ^ (m : ℕ)) (r / (1 + r)) := by
  have hr' : ‖-r‖ < 1 := by simpa only [norm_neg] using hr
  have hg := (hasSum_geometric_of_norm_lt_one hr').mul_left r
  rw [sub_neg_eq_add] at hg
  rw [div_eq_mul_inv,
    hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ ↦ (-1 : 𝕜) ^ (n - 1) * r ^ n)]
  refine hg.congr_fun fun m ↦ ?_
  rw [Nat.add_sub_cancel, neg_pow, pow_succ']; ring

private lemma norm_natCast_le_self (k : ℕ) : ‖(k : 𝕜)‖ ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    refine (norm_add_le (k : 𝕜) 1).trans ?_
    rw [norm_one]; push_cast; linarith

private lemma norm_natCast_pow_le (k s : ℕ) : ‖(k : 𝕜) ^ s‖ ≤ (k : ℝ) ^ s := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_natCast_le_self k) s

end LambertHelpers

section LambertMain

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma hasSum_lambert_general {f : ℕ → ℕ → 𝕜} {s : ℕ}
    (hf : ∀ k m : ℕ, ‖f k m‖ ≤ (k : ℝ) ^ s) {q : 𝕜} (hq : ‖q‖ < 1)
    {lhs : ℕ+ → 𝕜}
    (hlhs : ∀ k : ℕ+, HasSum (fun m : ℕ+ ↦ f k m * q ^ ((k : ℕ) * (m : ℕ))) (lhs k)) :
    HasSum lhs (∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, f d ((n : ℕ) / d)) * q ^ (n : ℕ)) := by
  have hs : Summable fun p : ℕ+ × ℕ+ ↦ f p.1 p.2 * q ^ ((p.1 : ℕ) * p.2) :=
    (summable_norm_lambert_prod hf hq).of_norm
  have hrow : HasSum lhs (∑' p : ℕ+ × ℕ+, f p.1 p.2 * q ^ ((p.1 : ℕ) * p.2)) :=
    hs.hasSum.prod_fiberwise hlhs
  have hdiag : HasSum (fun n : ℕ+ ↦ (∑ d ∈ (n : ℕ).divisors, f d ((n : ℕ) / d)) * q ^ (n : ℕ))
      (∑' p : ℕ+ × ℕ+, f p.1 p.2 * q ^ ((p.1 : ℕ) * p.2)) := by
    refine (hs.hasSum.sum_divisorsAntidiagonal (f := fun k m ↦ f k m * q ^ (k * m))).congr_fun
      fun n ↦ ?_
    rw [Nat.sum_divisorsAntidiagonal (f := fun k m ↦ f k m * q ^ (k * m)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  rw [← hdiag.tsum_eq] at hrow
  exact hrow

/-- Analytic Lambert series identity for the divisor power sum `ArithmeticFunction.sigma s`
(`HasSum` form): for $\lVert q \rVert < 1$ and $s \in \mathbb{N}$ over a complete normed field
`𝕜`, $\sum_{k \ge 1} \frac{k^s q^k}{1 - q^k} = \sum_{n \ge 1} \sigma_s(n) q^n$. -/
theorem hasSum_lambert_sigma {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    HasSum (fun k : ℕ+ ↦ (k : 𝕜) ^ s * q ^ (k : ℕ) / (1 - q ^ (k : ℕ)))
      (∑' n : ℕ+, (ArithmeticFunction.sigma s n : 𝕜) * q ^ (n : ℕ)) := by
  have hf : ∀ k m : ℕ, ‖(k : 𝕜) ^ s‖ ≤ (k : ℝ) ^ s := fun k _ ↦ norm_natCast_pow_le k s
  have hlhs : ∀ k : ℕ+, HasSum (fun m : ℕ+ ↦ (k : 𝕜) ^ s * q ^ ((k : ℕ) * (m : ℕ)))
      ((k : 𝕜) ^ s * q ^ (k : ℕ) / (1 - q ^ (k : ℕ))) := fun k ↦ by
    have hr := norm_pow_lt_one_pos hq k.property
    rw [mul_div_assoc]
    exact ((hasSum_pnat_geom_mul hr).mul_left ((k : 𝕜) ^ s)).congr_fun fun m ↦ by
      rw [← pow_mul]
      congr 2
  have hmain := hasSum_lambert_general hf hq hlhs
  rw [show (∑' n : ℕ+, (ArithmeticFunction.sigma s n : 𝕜) * q ^ (n : ℕ)) =
      ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, (d : 𝕜) ^ s) * q ^ (n : ℕ) from
    tsum_congr fun n ↦ by
      rw [ArithmeticFunction.sigma_apply, Nat.cast_sum]
      exact congrArg (· * q ^ (n : ℕ)) (Finset.sum_congr rfl fun d _ ↦ by push_cast; rfl)]
  exact hmain

/-- Analytic Lambert series identity for `ArithmeticFunction.sigma s` (`tsum` form): for
$\lVert q \rVert < 1$ and $s \in \mathbb{N}$ over a complete normed field `𝕜`,
$\sum_{k \ge 1} \frac{k^s q^k}{1 - q^k} = \sum_{n \ge 1} \sigma_s(n) q^n$. -/
theorem tsum_lambert_sigma {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    (∑' k : ℕ+, (k : 𝕜) ^ s * q ^ (k : ℕ) / (1 - q ^ (k : ℕ))) =
      ∑' n : ℕ+, (ArithmeticFunction.sigma s n : 𝕜) * q ^ (n : ℕ) :=
  (hasSum_lambert_sigma hq s).tsum_eq

/-- Alternating-sign analytic Lambert series identity (`HasSum` form): for $\lVert q \rVert < 1$
and $s \in \mathbb{N}$ over a complete normed field `𝕜`,
$\sum_{k \ge 1} \frac{(-1)^{k - 1} k^s q^k}{1 - q^k} =
\sum_{n \ge 1} \left(\sum_{d \mid n} (-1)^{d - 1} d^s\right) q^n$. -/
theorem hasSum_lambert_altSigma {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    HasSum
      (fun k : ℕ+ ↦ (-1 : 𝕜) ^ ((k : ℕ) - 1) * (k : 𝕜) ^ s * q ^ (k : ℕ) / (1 - q ^ (k : ℕ)))
      (∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, (-1 : 𝕜) ^ (d - 1) * (d : 𝕜) ^ s) * q ^ (n : ℕ)) := by
  have hf : ∀ k m : ℕ, ‖(-1 : 𝕜) ^ (k - 1) * (k : 𝕜) ^ s‖ ≤ (k : ℝ) ^ s := fun k _ ↦ by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_natCast_pow_le k s
  have hlhs : ∀ k : ℕ+, HasSum
      (fun m : ℕ+ ↦ (-1 : 𝕜) ^ ((k : ℕ) - 1) * (k : 𝕜) ^ s * q ^ ((k : ℕ) * (m : ℕ)))
      ((-1 : 𝕜) ^ ((k : ℕ) - 1) * (k : 𝕜) ^ s * q ^ (k : ℕ) / (1 - q ^ (k : ℕ))) := fun k ↦ by
    have hr := norm_pow_lt_one_pos hq k.property
    rw [mul_div_assoc]
    exact ((hasSum_pnat_geom_mul hr).mul_left
      ((-1 : 𝕜) ^ ((k : ℕ) - 1) * (k : 𝕜) ^ s)).congr_fun fun m ↦ by
        rw [← pow_mul]
        congr 2
  exact hasSum_lambert_general hf hq hlhs

/-- Alternating-sign analytic Lambert series identity (`tsum` form): for $\lVert q \rVert < 1$ and
$s \in \mathbb{N}$ over a complete normed field `𝕜`,
$\sum_{k \ge 1} \frac{(-1)^{k - 1} k^s q^k}{1 - q^k} =
\sum_{n \ge 1} \left(\sum_{d \mid n} (-1)^{d - 1} d^s\right) q^n$. -/
theorem tsum_lambert_altSigma {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    (∑' k : ℕ+, (-1 : 𝕜) ^ ((k : ℕ) - 1) * (k : 𝕜) ^ s * q ^ (k : ℕ) / (1 - q ^ (k : ℕ))) =
      ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, (-1 : 𝕜) ^ (d - 1) * (d : 𝕜) ^ s) * q ^ (n : ℕ) :=
  (hasSum_lambert_altSigma hq s).tsum_eq

/-- Odd-sign analytic Lambert series identity (`HasSum` form): for $\lVert q \rVert < 1$ and
$s \in \mathbb{N}$ over a complete normed field `𝕜`,
$\sum_{k \ge 1} \frac{k^s q^k}{1 + q^k} =
\sum_{n \ge 1} \left(\sum_{d \mid n} (-1)^{n / d - 1} d^s\right) q^n$. -/
theorem hasSum_lambert_oddSignSigma {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    HasSum (fun k : ℕ+ ↦ (k : 𝕜) ^ s * q ^ (k : ℕ) / (1 + q ^ (k : ℕ)))
      (∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, (-1 : 𝕜) ^ ((n : ℕ) / d - 1) * (d : 𝕜) ^ s) *
        q ^ (n : ℕ)) := by
  have hf : ∀ k m : ℕ, ‖(-1 : 𝕜) ^ (m - 1) * (k : 𝕜) ^ s‖ ≤ (k : ℝ) ^ s := fun k m ↦ by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_natCast_pow_le k s
  have hlhs : ∀ k : ℕ+, HasSum
      (fun m : ℕ+ ↦ (-1 : 𝕜) ^ ((m : ℕ) - 1) * (k : 𝕜) ^ s * q ^ ((k : ℕ) * (m : ℕ)))
      ((k : 𝕜) ^ s * q ^ (k : ℕ) / (1 + q ^ (k : ℕ))) := fun k ↦ by
    have hr := norm_pow_lt_one_pos hq k.property
    rw [mul_div_assoc]
    exact ((hasSum_pnat_neg_geom_mul hr).mul_left ((k : 𝕜) ^ s)).congr_fun fun m ↦ by
      rw [← pow_mul, ← mul_assoc, mul_comm ((k : 𝕜) ^ s)]
      congr 2
  exact hasSum_lambert_general hf hq hlhs

/-- Odd-sign analytic Lambert series identity (`tsum` form): for $\lVert q \rVert < 1$ and
$s \in \mathbb{N}$ over a complete normed field `𝕜`,
$\sum_{k \ge 1} \frac{k^s q^k}{1 + q^k} =
\sum_{n \ge 1} \left(\sum_{d \mid n} (-1)^{n / d - 1} d^s\right) q^n$. -/
theorem tsum_lambert_oddSignSigma {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    (∑' k : ℕ+, (k : 𝕜) ^ s * q ^ (k : ℕ) / (1 + q ^ (k : ℕ))) =
      ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, (-1 : 𝕜) ^ ((n : ℕ) / d - 1) * (d : 𝕜) ^ s) *
        q ^ (n : ℕ) :=
  (hasSum_lambert_oddSignSigma hq s).tsum_eq

end LambertMain

end LambertSeries

end QSeries
