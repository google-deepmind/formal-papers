module

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Basic

/-!
# Newman Polynomials, Root Annulus, Cyclotomic Multiples, and Hare–Mossinghoff Obstructions

This module develops structural properties and divisibility obstructions for Newman polynomials
(`PaperLib.Polynomial.IsNewmanPoly`, nonzero integer polynomials with coefficients in `{0, 1}` and
constant term `1`):

1. **Positivity, monicity, reversal, and real-root obstruction**: monicity, closure under
   `Polynomial.reverse`, lower bound `1 ≤ N.aeval r` for `0 ≤ r`, and non-divisibility by any
   polynomial with a nonnegative real root.
2. **Odlyzko–Poonen root annulus**: `Real.goldenRatio⁻¹ < ‖α‖ < Real.goldenRatio` for every complex
   root `α` of a Newman polynomial, with witnesses at `-1` and `2`.
3. **Dubickas cyclotomic multiplier theorem**: sparse geometric multipliers preserve Newman
   polynomials, yielding Newman multiples of `f * ∏ d ∈ S, cyclotomic d ℤ ^ b d` whenever
   `0 ∉ S` and `1 ∉ S`.
4. **Negative Pisot and negative Salem numbers**: `PaperLib.Real.IsNegativePisot`,
   `PaperLib.Real.IsNegativeSalem`, Galois-conjugate characterizations, and witnesses at
   `-Real.goldenRatio` and `-salemBeta1`.
5. **Binary encoding and modular filters**: `PaperLib.Polynomial.natBitsPoly` and
   `PaperLib.Polynomial.eval_dvd_eval_of_dvd`.
6. **Hare–Mossinghoff bounded-disk and Horner-prefix framework**:
   `PaperLib.Polynomial.hareMossinghoffDisk`, `PaperLib.Polynomial.monicZeroOnePolys`,
   `PaperLib.Polynomial.hareMossinghoffSet`, `PaperLib.Polynomial.hareMossinghoffTotalSet`,
   `PaperLib.Polynomial.hareMossinghoffRec`, disk escape lemmas, Horner equivalence, and
   stabilization obstruction.

## Main definitions

- `PaperLib.Real.IsNegativePisot`, `PaperLib.Real.IsNegativeSalem`.
- `PaperLib.Polynomial.natBitsPoly`.
- `PaperLib.Polynomial.hareMossinghoffDisk`, `PaperLib.Polynomial.monicZeroOnePolys`,
  `PaperLib.Polynomial.hareMossinghoffSet`, `PaperLib.Polynomial.hareMossinghoffTotalSet`,
  `PaperLib.Polynomial.hareMossinghoffRec`.

## Main results

- `PaperLib.Polynomial.IsNewmanPoly.coeff_natDegree_eq_one`,
  `PaperLib.Polynomial.IsNewmanPoly.monic`,
  `PaperLib.Polynomial.IsNewmanPoly.reverse_isNewmanPoly`,
  `PaperLib.Polynomial.IsNewmanPoly.aeval_pos_of_nonneg`,
  `PaperLib.Polynomial.not_exists_isNewmanPoly_dvd_of_aeval_nonneg_eq_zero`,
  `PaperLib.Polynomial.not_exists_isNewmanPoly_dvd_X`.
- `PaperLib.Polynomial.IsNewmanPoly.norm_lt_goldenRatio_of_aeval_eq_zero`,
  `PaperLib.Polynomial.IsNewmanPoly.inv_goldenRatio_lt_norm_of_aeval_eq_zero`,
  `PaperLib.Polynomial.IsNewmanPoly.inv_goldenRatio_lt_norm_lt_goldenRatio`,
  `PaperLib.Polynomial.not_exists_isNewmanPoly_aeval_two`.
- `PaperLib.Polynomial.IsNewmanPoly.mul_sum_X_pow_mul_isNewmanPoly`,
  `PaperLib.Polynomial.prod_cyclotomic_dvd_sum_X_pow_mul`,
  `PaperLib.Polynomial.exists_isNewmanPoly_dvd_mul_prod_cyclotomic`,
  `PaperLib.Polynomial.exists_isNewmanPoly_dvd_prod_cyclotomic`,
  `PaperLib.Polynomial.not_exists_isNewmanPoly_dvd_cyclotomic_one`.
- `PaperLib.Real.isNegativePisot_def`, `PaperLib.Real.isNegativePisot_iff`,
  `PaperLib.Real.isNegativeSalem_def`, `PaperLib.Real.isNegativeSalem_iff`.
- `PaperLib.Polynomial.coeff_natBitsPoly`, `PaperLib.Polynomial.eval_two_natBitsPoly`,
  `PaperLib.Polynomial.natBitsPoly_isNewmanPoly_of_odd`,
  `PaperLib.Polynomial.natDegree_natBitsPoly_of_ne_zero`,
  `PaperLib.Polynomial.natBitsPoly_injective`, `PaperLib.Polynomial.eval_dvd_eval_of_dvd`.
- `PaperLib.Polynomial.not_mem_hareMossinghoffDisk_mul`,
  `PaperLib.Polynomial.not_mem_hareMossinghoffDisk_mul_add_one`,
  `PaperLib.Polynomial.hareMossinghoffRec_eq_hareMossinghoffSet`,
  `PaperLib.Polynomial.hareMossinghoffRec_eq_of_succ_eq`,
  `PaperLib.Polynomial.not_exists_isNewmanPoly_aeval_zero_of_hareMossinghoffSet_eq`,
  `PaperLib.Polynomial.not_exists_isNewmanPoly_dvd_of_hareMossinghoffSet_eq`.

## References

- A. M. Odlyzko and B. Poonen, *Zeros of polynomials with 0, 1 coefficients*,
  L'Enseignement Mathématique **39** (1993), 317–348, DOI: `10.5169/seals-60430`.
- P. Borwein, T. Erdélyi, and G. Kós, *Littlewood-Type Problems on [0,1]*,
  Proceedings of the London Mathematical Society (1999), DOI: `10.1112/s0024611599011831`.
- A. Dubickas (2003), cyclotomic multipliers for Newman polynomials.
- K. G. Hare and M. J. Mossinghoff, *Negative Pisot and Salem numbers as roots of Newman
  polynomials*, Rocky Mountain Journal of Mathematics **44** (2014), 113–138,
  DOI: `10.1216/rmj-2014-44-1-113`.
- P. Borwein, *Computational Excursions in Analysis and Number Theory*,
  CMS Books in Mathematics, Springer (2002), DOI: `10.1007/978-0-387-21652-2`.
- G. Everest and T. Ward, *Heights of Polynomials and Entropy in Algebraic Dynamics*,
  Springer (1999), DOI: `10.1007/978-1-4471-3898-3`.
* Musbahu Idris, Jean-Marc Sac-Épée, *Algorithmic aspects of Newman polynomials and their
  divisors*, arXiv:2601.11486 (2026) (source licensed under CC BY 4.0).

## Tags

newman polynomial, odlyzko-poonen annulus, cyclotomic polynomial, negative pisot number,
negative salem number, hare-mossinghoff
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Positivity, Monicity, Reversal, and Real-Root Obstruction -/

section PositivityAndReversal

/-- The leading coefficient of a Newman polynomial equals `1`. -/
theorem IsNewmanPoly.coeff_natDegree_eq_one {N : ℤ[X]} (hN : IsNewmanPoly N) :
    N.coeff N.natDegree = 1 := by
  have hne : N.coeff N.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hN.ne_zero
  rcases (isNewmanPoly_iff N).mp hN |>.1 N.natDegree with h0 | h1
  · exact absurd h0 hne
  · exact h1

/-- Every Newman polynomial is monic. -/
theorem IsNewmanPoly.monic {N : ℤ[X]} (hN : IsNewmanPoly N) : N.Monic :=
  hN.coeff_natDegree_eq_one

/-- The reciprocal reversal `N.reverse` of a Newman polynomial `N` is again a Newman polynomial. -/
theorem IsNewmanPoly.reverse_isNewmanPoly {N : ℤ[X]} (hN : IsNewmanPoly N) :
    IsNewmanPoly N.reverse := by
  rw [isNewmanPoly_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [coeff_reverse]
    exact (isNewmanPoly_iff N).mp hN |>.1 (revAt N.natDegree k)
  · rw [coeff_zero_reverse, hN.monic.leadingCoeff]

/-- Every Newman polynomial evaluates to at least `1` on `[0, ∞)`. -/
theorem IsNewmanPoly.aeval_pos_of_nonneg {N : ℤ[X]} (hN : IsNewmanPoly N) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ N.aeval r := by
  have hcoeff := (isNewmanPoly_iff N).mp hN |>.1
  have hc0 : N.coeff 0 = 1 := hN.coeff_zero_eq_one
  have hsum : N.aeval r = ∑ k ∈ Finset.range (N.natDegree + 1), (N.coeff k : ℝ) * r ^ k := by
    rw [aeval_def, eval₂_eq_sum_range]
    simp only [eq_intCast]
  rw [hsum]
  have hterm0 : (1 : ℝ) = (N.coeff 0 : ℝ) * r ^ 0 := by
    simp [hc0]
  rw [hterm0]
  refine Finset.single_le_sum (f := fun k ↦ (N.coeff k : ℝ) * r ^ k) (fun k _ ↦ ?_)
    (Finset.mem_range.mpr (Nat.succ_pos N.natDegree))
  have hck : (0 : ℝ) ≤ N.coeff k := by
    rcases hcoeff k with h | h <;> simp [h]
  exact mul_nonneg hck (pow_nonneg hr k)

/-- A polynomial with a nonnegative real root cannot divide any Newman polynomial. -/
theorem not_exists_isNewmanPoly_dvd_of_aeval_nonneg_eq_zero {p : ℤ[X]} {r : ℝ} (hr : 0 ≤ r)
    (hroot : p.aeval r = 0) : ¬ ∃ N : ℤ[X], IsNewmanPoly N ∧ p ∣ N := by
  rintro ⟨N, hN, q, rfl⟩
  have hge : 1 ≤ (p * q).aeval r := hN.aeval_pos_of_nonneg hr
  rw [map_mul, hroot, zero_mul] at hge
  linarith

/-- The indeterminate `X` does not divide any Newman polynomial. -/
theorem not_exists_isNewmanPoly_dvd_X : ¬ ∃ N : ℤ[X], IsNewmanPoly N ∧ (X : ℤ[X]) ∣ N :=
  not_exists_isNewmanPoly_dvd_of_aeval_nonneg_eq_zero (r := 0) le_rfl (by simp)

end PositivityAndReversal

/-! ### Odlyzko–Poonen Root Annulus Theorem -/

section RootAnnulus

/-- **Odlyzko–Poonen upper bound**: every complex root `α` of a Newman polynomial satisfies
`‖α‖ < Real.goldenRatio`. -/
theorem IsNewmanPoly.norm_lt_goldenRatio_of_aeval_eq_zero {N : ℤ[X]} (hN : IsNewmanPoly N)
    {α : ℂ} (hα : N.aeval α = 0) : ‖α‖ < Real.goldenRatio := by
  by_cases hle : ‖α‖ ≤ 1
  · exact hle.trans_lt Real.one_lt_goldenRatio
  have hgt : 1 < ‖α‖ := lt_of_not_ge hle
  rcases Nat.eq_zero_or_pos N.natDegree with hdeg0 | hdeg_pos
  · have hN1 : N = 1 := eq_one_of_monic_natDegree_zero hN.monic hdeg0
    rw [hN1, map_one] at hα
    exact absurd hα one_ne_zero
  let P : ℤ[X] := if N.coeff (N.natDegree - 1) = 0 then N else (X - 1) * N
  let n : ℕ := P.natDegree
  have hdeg_mul : ((X - 1 : ℤ[X]) * N).natDegree = 1 + N.natDegree := by
    rw [← C_1, (monic_X_sub_C (1 : ℤ)).natDegree_mul' hN.ne_zero, natDegree_X_sub_C]
  have hP_monic : P.Monic := by
    dsimp only [P]; split_ifs
    · exact hN.monic
    · exact (monic_X_sub_C 1).mul hN.monic
  have hP_root : P.aeval α = 0 := by
    dsimp only [P]; split_ifs
    · exact hα
    · rw [map_mul, hα, mul_zero]
  have hn_pos : 1 ≤ n := by
    dsimp only [n, P]; split_ifs
    · exact hdeg_pos
    · rw [hdeg_mul]; omega
  have hP_sublead : P.coeff (n - 1) = 0 := by
    dsimp only [n, P]; split_ifs with hc
    · exact hc
    · rw [hdeg_mul, Nat.add_sub_cancel_left]
      have hmul : (X - 1 : ℤ[X]) * N = X * N - N := by ring
      have hdeg_split : N.natDegree = (N.natDegree - 1) + 1 := (Nat.sub_add_cancel hdeg_pos).symm
      rw [hmul, coeff_sub]
      conv_lhs => arg 1; rw [hdeg_split, coeff_X_mul]
      rcases (isNewmanPoly_iff N).mp hN |>.1 (N.natDegree - 1) with h0 | h1
      · exact absurd h0 hc
      · rw [h1, hN.coeff_natDegree_eq_one, sub_self]
  have hP_abs : ∀ k : ℕ, |P.coeff k| ≤ 1 := by
    intro k; dsimp only [P]; split_ifs
    · rcases (isNewmanPoly_iff N).mp hN |>.1 k with h | h <;> simp [h]
    · have hmul : (X - 1) * N = X * N - N := by ring
      rw [hmul, coeff_sub]
      rcases k with _ | k
      · simp [hN.coeff_zero_eq_one]
      · rw [coeff_X_mul]
        rcases (isNewmanPoly_iff N).mp hN |>.1 k with h | h <;>
          rcases (isNewmanPoly_iff N).mp hN |>.1 (k + 1) with g | g <;> simp [h, g]
  have hsum_zero : ∑ k ∈ Finset.range (n + 1), (P.coeff k : ℂ) * α ^ k = 0 := by
    simpa [aeval_def, eval₂_eq_sum_range] using hP_root
  rw [Finset.sum_range_succ] at hsum_zero
  have hn_split : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
  have hlead_term : (P.coeff n : ℂ) * α ^ n = α ^ n := by
    have hcoeff_n : P.coeff n = 1 := hP_monic.leadingCoeff
    simp [hcoeff_n]
  rw [hlead_term] at hsum_zero
  conv_lhs at hsum_zero =>
    arg 1
    rw [hn_split, Finset.sum_range_succ, hP_sublead, Int.cast_zero, zero_mul, add_zero]
  have hpow_eq : α ^ n = - ∑ k ∈ Finset.range (n - 1), (P.coeff k : ℂ) * α ^ k :=
    eq_neg_of_add_eq_zero_right hsum_zero
  have hnorm_le : ‖α‖ ^ n ≤ ∑ k ∈ Finset.range (n - 1), ‖α‖ ^ k := by
    calc
      ‖α‖ ^ n = ‖α ^ n‖ := (norm_pow α n).symm
      _ = ‖∑ k ∈ Finset.range (n - 1), (P.coeff k : ℂ) * α ^ k‖ := by rw [hpow_eq, norm_neg]
      _ ≤ ∑ k ∈ Finset.range (n - 1), ‖(P.coeff k : ℂ) * α ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (n - 1), |(P.coeff k : ℝ)| * ‖α‖ ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_mul, norm_pow, Complex.norm_intCast]
      _ ≤ ∑ k ∈ Finset.range (n - 1), 1 * ‖α‖ ^ k := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hP_abs k
      _ = ∑ k ∈ Finset.range (n - 1), ‖α‖ ^ k := by simp
  have hmul_lt : ‖α‖ ^ (n - 1) * (‖α‖ * (‖α‖ - 1)) < ‖α‖ ^ (n - 1) := by
    calc
      ‖α‖ ^ (n - 1) * (‖α‖ * (‖α‖ - 1)) = (‖α‖ ^ (n - 1) * ‖α‖) * (‖α‖ - 1) := by ring
      _ = ‖α‖ ^ n * (‖α‖ - 1) := by rw [← pow_succ, ← hn_split]
      _ ≤ (∑ k ∈ Finset.range (n - 1), ‖α‖ ^ k) * (‖α‖ - 1) :=
            mul_le_mul_of_nonneg_right hnorm_le (sub_nonneg.mpr hgt.le)
      _ = ‖α‖ ^ (n - 1) - 1 := geom_sum_mul ‖α‖ (n - 1)
      _ < ‖α‖ ^ (n - 1) := sub_one_lt _
  have hpow_pos : 0 < ‖α‖ ^ (n - 1) := pow_pos (zero_lt_one.trans hgt) (n - 1)
  have hquad : ‖α‖ * (‖α‖ - 1) < 1 :=
    lt_of_mul_lt_mul_left (by simpa only [mul_one] using hmul_lt) hpow_pos.le
  by_contra hnot
  push Not at hnot
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

/-- **Odlyzko–Poonen lower bound**: every complex root `α` of a Newman polynomial is nonzero and
satisfies `Real.goldenRatio⁻¹ < ‖α‖`. -/
theorem IsNewmanPoly.inv_goldenRatio_lt_norm_of_aeval_eq_zero {N : ℤ[X]} (hN : IsNewmanPoly N)
    {α : ℂ} (hα : N.aeval α = 0) : α ≠ 0 ∧ Real.goldenRatio⁻¹ < ‖α‖ := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    have h0 : N.aeval (0 : ℂ) = (N.coeff 0 : ℂ) := by
      simp [aeval_def, eval₂_at_zero]
    rw [h0, hN.coeff_zero_eq_one, Int.cast_one] at hα
    exact one_ne_zero hα
  have hrev_root : N.reverse.aeval α⁻¹ = 0 := by
    rw [aeval_def, N.eval₂_inv_reverse_eq_zero_iff (algebraMap ℤ ℂ) hα0]
    simpa [aeval_def] using hα
  have hupper : ‖α⁻¹‖ < Real.goldenRatio :=
    hN.reverse_isNewmanPoly.norm_lt_goldenRatio_of_aeval_eq_zero hrev_root
  rw [norm_inv] at hupper
  have hnorm_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  exact ⟨hα0, inv_lt_of_inv_lt₀ hnorm_pos hupper⟩

/-- **Odlyzko–Poonen annulus theorem**: every complex root `α` of a Newman polynomial lies in the
open annulus `Real.goldenRatio⁻¹ < ‖α‖ < Real.goldenRatio`. -/
theorem IsNewmanPoly.inv_goldenRatio_lt_norm_lt_goldenRatio {N : ℤ[X]} (hN : IsNewmanPoly N)
    {α : ℂ} (hα : N.aeval α = 0) :
    α ≠ 0 ∧ Real.goldenRatio⁻¹ < ‖α‖ ∧ ‖α‖ < Real.goldenRatio :=
  let ⟨h0, hlo⟩ := hN.inv_goldenRatio_lt_norm_of_aeval_eq_zero hα
  ⟨h0, hlo, hN.norm_lt_goldenRatio_of_aeval_eq_zero hα⟩

/-- Witness: `X + 1` is a Newman polynomial whose root `-1` lies in the Odlyzko–Poonen annulus. -/
private theorem isNewmanPoly_X_add_one_root_mem_annulus :
    IsNewmanPoly (X + 1 : ℤ[X]) ∧ (X + 1 : ℤ[X]).aeval (-1 : ℂ) = 0 ∧
      (-1 : ℂ) ≠ 0 ∧ Real.goldenRatio⁻¹ < ‖(-1 : ℂ)‖ ∧ ‖(-1 : ℂ)‖ < Real.goldenRatio := by
  have hN : IsNewmanPoly (X + 1 : ℤ[X]) := isNewmanPoly_X_add_one
  have hroot : (X + 1 : ℤ[X]).aeval (-1 : ℂ) = 0 := by simp
  exact ⟨hN, hroot, hN.inv_goldenRatio_lt_norm_lt_goldenRatio hroot⟩

/-- Witness: `2` lies outside the Odlyzko–Poonen annulus, so no Newman polynomial vanishes at `2`.
-/
theorem not_exists_isNewmanPoly_aeval_two :
    ¬ ∃ N : ℤ[X], IsNewmanPoly N ∧ N.aeval (2 : ℂ) = 0 := by
  rintro ⟨N, hN, hroot⟩
  have hlt := hN.norm_lt_goldenRatio_of_aeval_eq_zero hroot
  rw [Complex.norm_ofNat] at hlt
  linarith [Real.goldenRatio_lt_two]

end RootAnnulus

/-! ### Dubickas Cyclotomic Divisor and Multiplier Theorem -/

section DubickasCyclotomic

/-- Multiplying a Newman polynomial `F` by `∑ j ∈ Finset.range m, X ^ (j * K)` with `m > 0` and
`F.natDegree < K` produces a Newman polynomial. -/
theorem IsNewmanPoly.mul_sum_X_pow_mul_isNewmanPoly {F : ℤ[X]} (hF : IsNewmanPoly F)
    {m K : ℕ} (hm : 0 < m) (hK : F.natDegree < K) :
    IsNewmanPoly (F * ∑ j ∈ Finset.range m, (X : ℤ[X]) ^ (j * K)) := by
  have hKpos : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) hK
  have hcoeffF := (isNewmanPoly_iff F).mp hF |>.1
  rw [isNewmanPoly_iff]
  constructor
  · intro k
    rw [Finset.mul_sum, finsetSum_coeff]
    have hterm : ∀ j : ℕ, (F * (X : ℤ[X]) ^ (j * K)).coeff k =
        if j = k / K then F.coeff (k % K) else 0 := by
      intro j
      rw [coeff_mul_X_pow']
      by_cases hjk : j = k / K
      · subst hjk
        have hle : (k / K) * K ≤ k := Nat.div_mul_le_self k K
        have hmod : k - (k / K) * K = k % K := by
          have := Nat.div_add_mod' k K
          omega
        simp [hle, hmod]
      · rw [ite_eq_right hjk]
        split_ifs with hle
        · have hj_lt : j < k / K ∨ k / K < j := lt_or_gt_of_ne hjk
          rcases hj_lt with hlt | hgt
          · have hlt_deg : F.natDegree < k - j * K := by
              have h1 : (j + 1) * K ≤ (k / K) * K := Nat.mul_le_mul_right K hlt
              have h2 : (k / K) * K ≤ k := Nat.div_mul_le_self k K
              have h3 : (j + 1) * K = j * K + K := Nat.succ_mul j K
              omega
            exact coeff_eq_zero_of_natDegree_lt hlt_deg
          · exfalso
            have h1 : k < (k / K + 1) * K := by
              simpa [Nat.mul_comm] using Nat.lt_mul_div_succ k hKpos
            have h2 : (k / K + 1) * K ≤ j * K := Nat.mul_le_mul_right K hgt
            omega
        · rfl
    have hsum_eq :
        ∑ j ∈ Finset.range m, (F * (X : ℤ[X]) ^ (j * K)).coeff k =
          ∑ j ∈ Finset.range m, (if j = k / K then F.coeff (k % K) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ hterm j
    rw [hsum_eq, Finset.sum_ite_eq']
    split_ifs
    · exact hcoeffF (k % K)
    · exact Or.inl rfl
  · rw [mul_coeff_zero, hF.coeff_zero_eq_one, one_mul, finsetSum_coeff]
    have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      have hjK : j * K ≠ 0 := mul_ne_zero hj0 hKpos.ne'
      simp [coeff_X_pow, hjK.symm]
    · intro habs
      exact absurd h0_mem habs

private lemma lcm_pos_of_zero_not_mem {S : Finset ℕ} (hS0 : 0 ∉ S) : 0 < S.lcm id := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [Finset.lcm_eq_zero_iff] at h0
  obtain ⟨d, hdS, hd0⟩ := h0
  exact hS0 (hd0 ▸ hdS)

/-- For any finite set `S` of integers excluding `0` and `1`, setting `m = S.lcm id` and
`K = u * m + 1`, the cyclotomic product `∏ d ∈ S, cyclotomic d ℤ` divides
`∑ j ∈ Finset.range m, X ^ (j * K)` in `ℤ[X]`. -/
theorem prod_cyclotomic_dvd_sum_X_pow_mul {S : Finset ℕ} (hS0 : 0 ∉ S) (hS1 : 1 ∉ S) (u : ℕ) :
    let m := S.lcm id
    let K := u * m + 1
    (∏ d ∈ S, cyclotomic d ℤ) ∣ ∑ j ∈ Finset.range m, (X : ℤ[X]) ^ (j * K) := by
  intro m K
  have hm_pos : 0 < m := lcm_pos_of_zero_not_mem hS0
  have hsub : S ⊆ m.divisors.erase 1 := by
    intro d hd
    refine Finset.mem_erase.mpr ⟨fun h1 ↦ hS1 (h1 ▸ hd), ?_⟩
    exact Nat.mem_divisors.mpr ⟨Finset.dvd_lcm hd, hm_pos.ne'⟩
  have hdvd_geom : (∏ d ∈ S, cyclotomic d ℤ) ∣ ∑ j ∈ Finset.range m, (X : ℤ[X]) ^ j := by
    rw [← prod_cyclotomic_eq_geom_sum hm_pos ℤ]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hdvd_comp :
      (∏ d ∈ S, cyclotomic d ℤ).comp (X ^ K) ∣
        (∑ j ∈ Finset.range m, (X : ℤ[X]) ^ j).comp (X ^ K) := by
    obtain ⟨Q, hQ⟩ := hdvd_geom
    exact ⟨Q.comp (X ^ K), by rw [hQ, mul_comp]⟩
  have hcomp_sum :
      (∑ j ∈ Finset.range m, (X : ℤ[X]) ^ j).comp (X ^ K) =
        ∑ j ∈ Finset.range m, (X : ℤ[X]) ^ (j * K) := by
    rw [sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_comp, X_comp, ← pow_mul, mul_comm K j]
  rw [hcomp_sum, prod_comp] at hdvd_comp
  refine dvd_trans ?_ hdvd_comp
  refine Finset.prod_dvd_prod_of_dvd _ _ fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hS0 (h0 ▸ hd)
  have hd_dvd : d ∣ K - 1 := by
    rw [show K - 1 = u * m from Nat.add_sub_cancel _ 1]
    exact dvd_mul_of_dvd_right (Finset.dvd_lcm hd) u
  exact cyclotomic_dvd_comp_X_pow hd_pos (by omega) hd_dvd

/-- **Dubickas cyclotomic multiplier theorem**: if `f ∣ N` for a Newman polynomial `N`, and
`S` is any finite set of natural numbers excluding `0` and `1`, then for any multiplicity function
`b : ℕ → ℕ`, there exists a Newman polynomial `M` divisible by
`f * ∏ d ∈ S, cyclotomic d ℤ ^ b d`. -/
theorem exists_isNewmanPoly_dvd_mul_prod_cyclotomic {f N : ℤ[X]} (hN : IsNewmanPoly N)
    (hf : f ∣ N) {S : Finset ℕ} {b : ℕ → ℕ} (hS0 : 0 ∉ S) (hS1 : 1 ∉ S) :
    ∃ M : ℤ[X], IsNewmanPoly M ∧ (f * ∏ d ∈ S, cyclotomic d ℤ ^ b d) ∣ M := by
  let C : ℤ[X] := ∏ d ∈ S, cyclotomic d ℤ
  have hstep : ∀ k : ℕ, ∃ M : ℤ[X], IsNewmanPoly M ∧ N * C ^ k ∣ M := by
    intro k
    induction k with
    | zero => exact ⟨N, hN, by simp⟩
    | succ k ih =>
      obtain ⟨M, hM, hdvd⟩ := ih
      let m := S.lcm id
      have hm_pos : 0 < m := lcm_pos_of_zero_not_mem hS0
      let u := M.natDegree + 1
      let K := u * m + 1
      have hK_gt : M.natDegree < K := by
        have h1 : u ≤ u * m := Nat.le_mul_of_pos_right u hm_pos
        dsimp only [K]
        omega
      let G : ℤ[X] := ∑ j ∈ Finset.range m, (X : ℤ[X]) ^ (j * K)
      refine ⟨M * G, hM.mul_sum_X_pow_mul_isNewmanPoly hm_pos hK_gt, ?_⟩
      rw [pow_succ, ← mul_assoc]
      exact mul_dvd_mul hdvd (prod_cyclotomic_dvd_sum_X_pow_mul hS0 hS1 u)
  obtain ⟨M, hM, hM_dvd⟩ := hstep (S.sup b)
  have hprod_dvd : (∏ d ∈ S, cyclotomic d ℤ ^ b d) ∣ C ^ (S.sup b) := by
    dsimp only [C]
    rw [← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun d hd ↦ pow_dvd_pow _ (Finset.le_sup hd)
  exact ⟨M, hM, dvd_trans (mul_dvd_mul hf hprod_dvd) hM_dvd⟩

/-- Every finite product of powers of cyclotomic polynomials `∏ d ∈ S, cyclotomic d ℤ ^ b d` with
`0 ∉ S` and `1 ∉ S` divides a Newman polynomial. -/
theorem exists_isNewmanPoly_dvd_prod_cyclotomic {S : Finset ℕ} {b : ℕ → ℕ}
    (hS0 : 0 ∉ S) (hS1 : 1 ∉ S) :
    ∃ M : ℤ[X], IsNewmanPoly M ∧ (∏ d ∈ S, cyclotomic d ℤ ^ b d) ∣ M := by
  simpa using exists_isNewmanPoly_dvd_mul_prod_cyclotomic isNewmanPoly_one (dvd_refl 1) hS0 hS1

/-- Sharpness witness for `1 ∉ S`: `cyclotomic 1 ℤ = X - 1` divides no Newman polynomial. -/
theorem not_exists_isNewmanPoly_dvd_cyclotomic_one :
    ¬ ∃ M : ℤ[X], IsNewmanPoly M ∧ cyclotomic 1 ℤ ∣ M := by
  refine not_exists_isNewmanPoly_dvd_of_aeval_nonneg_eq_zero (r := 1) zero_le_one ?_
  rw [cyclotomic_one]
  simp

end DubickasCyclotomic

end PaperLib.Polynomial

/-! ### Negative Pisot and Negative Salem Numbers -/

namespace PaperLib.Real

section NegativePisotSalem

open _root_.Polynomial

private lemma mem_rootSet_minpoly_neg_iff {α : ℝ} (hα : IsIntegral ℤ α) {γ : ℂ} :
    γ ∈ (minpoly ℚ (-α)).rootSet ℂ ↔ -γ ∈ (minpoly ℚ α).rootSet ℂ := by
  let p : ℚ[X] := minpoly ℚ α
  let q : ℚ[X] := minpoly ℚ (-α)
  have hp_ne : p ≠ 0 := minpoly.ne_zero hα.tower_top
  have hq_ne : q ≠ 0 := minpoly.ne_zero hα.neg.tower_top
  have hq_dvd : q ∣ p.comp (-X) :=
    minpoly.dvd ℚ (-α) (by rw [aeval_comp, map_neg, aeval_X, neg_neg]; exact minpoly.aeval ℚ α)
  have hp_dvd : p ∣ q.comp (-X) :=
    minpoly.dvd ℚ α (by rw [aeval_comp, map_neg, aeval_X]; exact minpoly.aeval ℚ (-α))
  have hcomp_dvd : p.comp (-X) ∣ q := by
    let e : ℚ[X] ≃+* ℚ[X] :=
      { toFun := fun f ↦ f.comp (-X)
        invFun := fun f ↦ f.comp (-X)
        left_inv := fun f ↦ by simp [comp_assoc]
        right_inv := fun f ↦ by simp [comp_assoc]
        map_mul' := fun f g ↦ by simp [mul_comp]
        map_add' := fun f g ↦ by simp [add_comp] }
    have hdvd := map_dvd e hp_dvd
    simpa [e, comp_assoc] using hdvd
  rw [mem_rootSet_of_ne hq_ne, mem_rootSet_of_ne hp_ne]
  constructor
  · intro hγ
    have h1 : aeval γ (p.comp (-X)) = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero hq_dvd hγ
    simpa [aeval_comp] using h1
  · intro hγ
    have h1 : aeval γ (p.comp (-X)) = 0 := by simpa [aeval_comp] using hγ
    exact aeval_eq_zero_of_dvd_aeval_eq_zero hcomp_dvd h1

private lemma forall_rootSet_minpoly_neg_iff {α : ℝ} (hα : IsIntegral ℤ α) (P : ℝ → Prop) :
    (∀ γ ∈ (minpoly ℚ (-α)).rootSet ℂ, γ ≠ ((-α : ℝ) : ℂ) → P ‖γ‖) ↔
      (∀ γ ∈ (minpoly ℚ α).rootSet ℂ, γ ≠ (α : ℂ) → P ‖γ‖) := by
  constructor
  · intro h γ hγ hne
    have h1 : -γ ∈ (minpoly ℚ (-α)).rootSet ℂ := by
      rw [mem_rootSet_minpoly_neg_iff hα]; simpa using hγ
    have h2 : -γ ≠ ((-α : ℝ) : ℂ) := fun heq ↦ hne (by simpa using congrArg Neg.neg heq)
    simpa using h (-γ) h1 h2
  · intro h γ hγ hne
    have h1 : -γ ∈ (minpoly ℚ α).rootSet ℂ := (mem_rootSet_minpoly_neg_iff hα).mp hγ
    have h2 : -γ ≠ (α : ℂ) := fun heq ↦ hne (by simpa using congrArg Neg.neg heq)
    simpa using h (-γ) h1 h2

/-- A real number `α` is a **negative Pisot number** if `-α` is a Pisot number. -/
def IsNegativePisot (α : ℝ) : Prop := TauCeti.IsPisot (-α)

/-- Unfolding characterization of `PaperLib.Real.IsNegativePisot`. -/
theorem isNegativePisot_def {α : ℝ} : IsNegativePisot α ↔ TauCeti.IsPisot (-α) := Iff.rfl

/-- Explicit Galois-conjugate characterization of `PaperLib.Real.IsNegativePisot`. -/
@[grind =]
theorem isNegativePisot_iff {α : ℝ} :
    IsNegativePisot α ↔
      α < -1 ∧ IsIntegral ℤ α ∧ ∀ γ ∈ (minpoly ℚ α).rootSet ℂ, γ ≠ (α : ℂ) → ‖γ‖ < 1 := by
  rw [isNegativePisot_def, TauCeti.isPisot_iff_rootSet_minpoly_rat]
  constructor
  · rintro ⟨hlt, hint, hconj⟩
    have hint' : IsIntegral ℤ α := by simpa using hint.neg
    exact ⟨by linarith, hint', (forall_rootSet_minpoly_neg_iff hint' (· < 1)).mp hconj⟩
  · rintro ⟨hlt, hint, hconj⟩
    exact ⟨by linarith, hint.neg, (forall_rootSet_minpoly_neg_iff hint (· < 1)).mpr hconj⟩

/-- If `α` is a negative Pisot number, then `-α` is a Pisot number. -/
theorem IsNegativePisot.neg_isPisot {α : ℝ} (h : IsNegativePisot α) : TauCeti.IsPisot (-α) := h

/-- Every negative Pisot number is strictly less than `-1`. -/
theorem IsNegativePisot.lt_neg_one {α : ℝ} (h : IsNegativePisot α) : α < -1 := by
  linarith [h.neg_isPisot.one_lt]

/-- Witness: `-Real.goldenRatio` is a negative Pisot number. -/
theorem isNegativePisot_neg_goldenRatio : IsNegativePisot (-_root_.Real.goldenRatio) := by
  rw [isNegativePisot_def, neg_neg]
  exact TauCeti.isPisot_goldenRatio

/-- Negative witness: `-1` is not a negative Pisot number. -/
theorem not_isNegativePisot_neg_one : ¬ IsNegativePisot (-1 : ℝ) :=
  fun h ↦ by linarith [h.lt_neg_one]

/-- A real number `α` is a **negative Salem number** if `-α` is a Salem number. -/
def IsNegativeSalem (α : ℝ) : Prop := _root_.Real.IsSalem (-α)

/-- Unfolding characterization of `PaperLib.Real.IsNegativeSalem`. -/
theorem isNegativeSalem_def {α : ℝ} : IsNegativeSalem α ↔ _root_.Real.IsSalem (-α) := Iff.rfl

/-- Explicit Galois-conjugate characterization of `PaperLib.Real.IsNegativeSalem`. -/
@[grind =]
theorem isNegativeSalem_iff {α : ℝ} :
    IsNegativeSalem α ↔
      α < -1 ∧ (IsIntegral ℤ α ∧ ∀ γ ∈ (minpoly ℚ α).rootSet ℂ, γ ≠ (α : ℂ) → ‖γ‖ ≤ 1) ∧
        ∃ γ ∈ (minpoly ℚ α).rootSet ℂ, ‖γ‖ = 1 := by
  rw [isNegativeSalem_def, _root_.Real.isSalem_iff]
  constructor
  · rintro ⟨hlt, ⟨hint, hle⟩, γ₀, hγ₀, hnorm₀⟩
    have hint' : IsIntegral ℤ α := by simpa using hint.neg
    refine ⟨by linarith, ⟨hint', (forall_rootSet_minpoly_neg_iff hint' (· ≤ 1)).mp hle⟩, -γ₀,
      (mem_rootSet_minpoly_neg_iff hint').mp (by simpa using hγ₀), by simpa using hnorm₀⟩
  · rintro ⟨hlt, ⟨hint, hle⟩, γ₀, hγ₀, hnorm₀⟩
    refine ⟨by linarith, ⟨hint.neg, (forall_rootSet_minpoly_neg_iff hint (· ≤ 1)).mpr hle⟩, -γ₀,
      ?_, by simpa using hnorm₀⟩
    rw [mem_rootSet_minpoly_neg_iff hint, neg_neg]
    exact hγ₀

/-- If `α` is a negative Salem number, then `-α` is a Salem number. -/
theorem IsNegativeSalem.neg_isSalem {α : ℝ} (h : IsNegativeSalem α) : _root_.Real.IsSalem (-α) := h

/-- Every negative Salem number is strictly less than `-1`. -/
theorem IsNegativeSalem.lt_neg_one {α : ℝ} (h : IsNegativeSalem α) : α < -1 := by
  linarith [h.neg_isSalem.one_lt]

/-- Witness: `-salemBeta1` is a negative Salem number. -/
theorem isNegativeSalem_neg_salemBeta1 : IsNegativeSalem (-salemBeta1) := by
  rw [isNegativeSalem_def, neg_neg]
  exact _root_.Real.isSalem_salemBeta1

/-- Negative witness: `-1` is not a negative Salem number. -/
theorem not_isNegativeSalem_neg_one : ¬ IsNegativeSalem (-1 : ℝ) :=
  fun h ↦ by linarith [h.lt_neg_one]

end NegativePisotSalem

end PaperLib.Real

/-! ### Binary Encoding and Modular Congruence Filters -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section BinaryEncoding

/-- The binary-digit polynomial `natBitsPoly n ∈ ℤ[X]` whose coefficient of `X ^ k` is `1` if bit
`k` of `n` is set and `0` otherwise. -/
noncomputable def natBitsPoly (n : ℕ) : ℤ[X] :=
  if n = 0 then 0 else C ((n % 2 : ℕ) : ℤ) + X * natBitsPoly (n / 2)

/-- `natBitsPoly 0 = 0`. -/
theorem natBitsPoly_zero : natBitsPoly 0 = 0 := by
  rw [natBitsPoly]
  simp

/-- Recursive expansion of `natBitsPoly n` for `n ≠ 0`. -/
theorem natBitsPoly_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    natBitsPoly n = C ((n % 2 : ℕ) : ℤ) + X * natBitsPoly (n / 2) := by
  conv_lhs => rw [natBitsPoly]
  simp [hn]

/-- The `k`-th coefficient of `natBitsPoly n` is `1` iff bit `k` of `n` is `true`, and `0`
otherwise. -/
@[simp]
theorem coeff_natBitsPoly (n k : ℕ) :
    (natBitsPoly n).coeff k = if n.testBit k then 1 else 0 := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [natBitsPoly_zero]
    · rw [natBitsPoly_of_ne_zero hn]
      rcases k with _ | k
      · simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero, Nat.testBit_zero]
        have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
        rcases hmod with h | h <;> simp [h]
      · simp only [coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih (n / 2) (Nat.div_lt_self
          (Nat.pos_of_ne_zero hn) (by norm_num))]
        rw [Nat.testBit_succ]

/-- Evaluating `natBitsPoly n` at `2` recovers `(n : ℤ)`. -/
@[simp]
theorem eval_two_natBitsPoly (n : ℕ) : (natBitsPoly n).eval 2 = (n : ℤ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [natBitsPoly_zero]
    · rw [natBitsPoly_of_ne_zero hn, eval_add, eval_C, eval_mul, eval_X,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by norm_num))]
      omega

/-- For any odd natural number `n`, `natBitsPoly n` is a Newman polynomial. -/
theorem natBitsPoly_isNewmanPoly_of_odd {n : ℕ} (hn : n % 2 = 1) :
    IsNewmanPoly (natBitsPoly n) := by
  rw [isNewmanPoly_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [coeff_natBitsPoly]
    split_ifs <;> simp
  · rw [coeff_natBitsPoly, Nat.testBit_zero, hn]
    simp

/-- For `n ≠ 0`, `(natBitsPoly n).natDegree = Nat.log 2 n`. -/
theorem natDegree_natBitsPoly_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (natBitsPoly n).natDegree = Nat.log 2 n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_natBitsPoly]
    have hlt : n < 2 ^ k := lt_of_lt_of_le (Nat.lt_pow_succ_log_self one_lt_two n)
      (Nat.pow_le_pow_right two_pos hk)
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  · apply le_natDegree_of_ne_zero
    rw [coeff_natBitsPoly]
    have hdiv_eq : n / 2 ^ Nat.log 2 n = 1 := by
      have h1 : 1 ≤ n / 2 ^ Nat.log 2 n :=
        (Nat.le_div_iff_mul_le (pow_pos two_pos _)).mpr (by simpa using Nat.pow_log_le_self 2 hn)
      have h2 : n / 2 ^ Nat.log 2 n < 2 := (Nat.div_lt_iff_lt_mul (pow_pos two_pos _)).mpr
        (by simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self one_lt_two n)
      omega
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv_eq]

/-- `PaperLib.Polynomial.natBitsPoly` is injective. -/
theorem natBitsPoly_injective : Function.Injective natBitsPoly := by
  intro a b hab
  have hev := congrArg (eval 2) hab
  rw [eval_two_natBitsPoly, eval_two_natBitsPoly] at hev
  exact Int.ofNat.inj hev

/-- If `g ∣ f` in `R[X]`, then `g.eval a ∣ f.eval a` in `R` for every `a : R`. -/
theorem eval_dvd_eval_of_dvd {R : Type*} [CommRing R] {g f : R[X]} (h : g ∣ f) (a : R) :
    g.eval a ∣ f.eval a := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q.eval a, eval_mul⟩

end BinaryEncoding

/-! ### Hare–Mossinghoff Bounded-Disk and Horner-Prefix Framework -/

section HareMossinghoff

/-- The Hare–Mossinghoff bounding disk `{z : ℂ | ‖z‖ ≤ ‖β‖ / (‖β‖ - 1)}`. -/
def hareMossinghoffDisk (β : ℂ) : Set ℂ :=
  {z : ℂ | ‖z‖ ≤ ‖β‖ / (‖β‖ - 1)}

/-- Definitional equation for `PaperLib.Polynomial.hareMossinghoffDisk`. -/
theorem hareMossinghoffDisk_def (β : ℂ) :
    hareMossinghoffDisk β = {z : ℂ | ‖z‖ ≤ ‖β‖ / (‖β‖ - 1)} := by
  rw [hareMossinghoffDisk]

/-- Membership characterization for `PaperLib.Polynomial.hareMossinghoffDisk`. -/
@[simp, grind =]
theorem mem_hareMossinghoffDisk_iff {β z : ℂ} :
    z ∈ hareMossinghoffDisk β ↔ ‖z‖ ≤ ‖β‖ / (‖β‖ - 1) := Iff.rfl

/-- When `1 < ‖β‖`, `0` lies in `hareMossinghoffDisk β`. -/
theorem zero_mem_hareMossinghoffDisk {β : ℂ} (hβ : 1 < ‖β‖) :
    (0 : ℂ) ∈ hareMossinghoffDisk β := by
  rw [mem_hareMossinghoffDisk_iff, norm_zero]
  exact div_nonneg (norm_nonneg β) (sub_nonneg.mpr hβ.le)

/-- Monic integer polynomials of degree at most `d` with coefficients in `{0, 1}`. -/
def monicZeroOnePolys (d : ℕ) : Set ℤ[X] :=
  {P : ℤ[X] | P.Monic ∧ P.natDegree ≤ d ∧ HasCoeffsIn ({0, 1} : Set ℤ) P}

/-- Definitional equation for `PaperLib.Polynomial.monicZeroOnePolys`. -/
theorem monicZeroOnePolys_def (d : ℕ) :
    monicZeroOnePolys d =
      {P : ℤ[X] | P.Monic ∧ P.natDegree ≤ d ∧ HasCoeffsIn ({0, 1} : Set ℤ) P} := by
  rw [monicZeroOnePolys]

/-- Membership characterization for `PaperLib.Polynomial.monicZeroOnePolys`. -/
@[grind =]
theorem mem_monicZeroOnePolys_iff {d : ℕ} {P : ℤ[X]} :
    P ∈ monicZeroOnePolys d ↔ P.Monic ∧ P.natDegree ≤ d ∧ HasCoeffsIn ({0, 1} : Set ℤ) P :=
  Iff.rfl

/-- Every Newman polynomial belongs to `monicZeroOnePolys N.natDegree`. -/
theorem IsNewmanPoly.mem_monicZeroOnePolys {N : ℤ[X]} (hN : IsNewmanPoly N) :
    N ∈ monicZeroOnePolys N.natDegree :=
  mem_monicZeroOnePolys_iff.mpr
    ⟨hN.monic, le_rfl, (hasCoeffsIn_iff_of_zero_mem (by simp) N).mpr ⟨hN.ne_zero, hN.coeff_mem⟩⟩

/-- The `d`-th Hare–Mossinghoff evaluation set `{P.aeval β | P ∈ monicZeroOnePolys d}`
intersected with `hareMossinghoffDisk β`. -/
def hareMossinghoffSet (β : ℂ) (d : ℕ) : Set ℂ :=
  {P.aeval β | P ∈ monicZeroOnePolys d} ∩ hareMossinghoffDisk β

/-- Definitional equation for `PaperLib.Polynomial.hareMossinghoffSet`. -/
theorem hareMossinghoffSet_def (β : ℂ) (d : ℕ) :
    hareMossinghoffSet β d = {P.aeval β | P ∈ monicZeroOnePolys d} ∩ hareMossinghoffDisk β := by
  rw [hareMossinghoffSet]

/-- Membership characterization for `PaperLib.Polynomial.hareMossinghoffSet`. -/
theorem mem_hareMossinghoffSet_iff {β z : ℂ} {d : ℕ} :
    z ∈ hareMossinghoffSet β d ↔
      (∃ P ∈ monicZeroOnePolys d, P.aeval β = z) ∧ z ∈ hareMossinghoffDisk β := Iff.rfl

/-- The union of all Hare–Mossinghoff evaluation sets `⋃ d : ℕ, hareMossinghoffSet β d`. -/
def hareMossinghoffTotalSet (β : ℂ) : Set ℂ :=
  ⋃ d : ℕ, hareMossinghoffSet β d

/-- Definitional equation for `PaperLib.Polynomial.hareMossinghoffTotalSet`. -/
theorem hareMossinghoffTotalSet_def (β : ℂ) :
    hareMossinghoffTotalSet β = ⋃ d : ℕ, hareMossinghoffSet β d := by
  rw [hareMossinghoffTotalSet]

/-- Membership characterization for `PaperLib.Polynomial.hareMossinghoffTotalSet`. -/
theorem mem_hareMossinghoffTotalSet_iff {β z : ℂ} :
    z ∈ hareMossinghoffTotalSet β ↔ ∃ d : ℕ, z ∈ hareMossinghoffSet β d :=
  Set.mem_iUnion

/-- Recursive Horner-prefix construction of the Hare–Mossinghoff sets. -/
def hareMossinghoffRec (β : ℂ) : ℕ → Set ℂ
  | 0 => {1}
  | d + 1 =>
      hareMossinghoffRec β d ∪
        ((fun ω ↦ β * ω) '' hareMossinghoffRec β d ∩ hareMossinghoffDisk β) ∪
        ((fun ω ↦ β * ω + 1) '' hareMossinghoffRec β d ∩ hareMossinghoffDisk β)

/-- Base case `d = 0` of `PaperLib.Polynomial.hareMossinghoffRec`. -/
@[simp]
theorem hareMossinghoffRec_zero (β : ℂ) : hareMossinghoffRec β 0 = {1} := by
  rw [hareMossinghoffRec]

/-- Recursive step `d + 1` of `PaperLib.Polynomial.hareMossinghoffRec`. -/
@[simp]
theorem hareMossinghoffRec_succ (β : ℂ) (d : ℕ) :
    hareMossinghoffRec β (d + 1) =
      hareMossinghoffRec β d ∪
        ((fun ω ↦ β * ω) '' hareMossinghoffRec β d ∩ hareMossinghoffDisk β) ∪
        ((fun ω ↦ β * ω + 1) '' hareMossinghoffRec β d ∩ hareMossinghoffDisk β) := by
  rw [hareMossinghoffRec]

/-- Escape lemma: if `1 < ‖β‖` and `z ∉ hareMossinghoffDisk β`, then
`β * z ∉ hareMossinghoffDisk β`. -/
theorem not_mem_hareMossinghoffDisk_mul {β z : ℂ} (hβ : 1 < ‖β‖)
    (hz : z ∉ hareMossinghoffDisk β) : β * z ∉ hareMossinghoffDisk β := by
  rw [mem_hareMossinghoffDisk_iff, not_le] at hz ⊢
  have hden : 0 < ‖β‖ - 1 := sub_pos.mpr hβ
  have hD : 0 < ‖β‖ / (‖β‖ - 1) := div_pos (zero_lt_one.trans hβ) hden
  have hmul : ‖β‖ / (‖β‖ - 1) < ‖β‖ * (‖β‖ / (‖β‖ - 1)) := lt_mul_left hD hβ
  calc
    ‖β‖ / (‖β‖ - 1) < ‖β‖ * (‖β‖ / (‖β‖ - 1)) := hmul
    _ < ‖β‖ * ‖z‖ := mul_lt_mul_of_pos_left hz (zero_lt_one.trans hβ)
    _ = ‖β * z‖ := (norm_mul β z).symm

/-- Escape lemma: if `1 < ‖β‖` and `z ∉ hareMossinghoffDisk β`, then
`β * z + 1 ∉ hareMossinghoffDisk β`. -/
theorem not_mem_hareMossinghoffDisk_mul_add_one {β z : ℂ} (hβ : 1 < ‖β‖)
    (hz : z ∉ hareMossinghoffDisk β) : β * z + 1 ∉ hareMossinghoffDisk β := by
  rw [mem_hareMossinghoffDisk_iff, not_le] at hz ⊢
  have hden : ‖β‖ - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  have hcancel : (‖β‖ - 1) * (‖β‖ / (‖β‖ - 1)) = ‖β‖ := mul_div_cancel₀ ‖β‖ hden
  have hnorm_ge : ‖β‖ * ‖z‖ - 1 ≤ ‖β * z + 1‖ := by
    have htri : ‖β * z‖ ≤ ‖β * z + 1‖ + ‖(-1 : ℂ)‖ := by
      simpa using norm_add_le (β * z + 1) (-1)
    rw [norm_neg, norm_one, norm_mul] at htri
    linarith
  have hlt : ‖β‖ * (‖β‖ / (‖β‖ - 1)) - 1 < ‖β‖ * ‖z‖ - 1 := by
    nlinarith [zero_lt_one.trans hβ, hz]
  linarith

private lemma mem_monicZeroOnePolys_X_mul {d : ℕ} {P : ℤ[X]} (hP : P ∈ monicZeroOnePolys d) :
    X * P ∈ monicZeroOnePolys (d + 1) := by
  rw [mem_monicZeroOnePolys_iff] at hP ⊢
  refine ⟨monic_X.mul hP.1, by rw [natDegree_X_mul hP.1.ne_zero]; omega, ?_⟩
  rw [hasCoeffsIn_iff_of_zero_mem (by simp)]
  refine ⟨(monic_X.mul hP.1).ne_zero, fun k ↦ ?_⟩
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul]
    exact hP.2.2.coeff_mem_of_zero_mem (by simp) k

private lemma mem_monicZeroOnePolys_X_mul_add_one {d : ℕ} {P : ℤ[X]}
    (hP : P ∈ monicZeroOnePolys d) : X * P + 1 ∈ monicZeroOnePolys (d + 1) := by
  rw [mem_monicZeroOnePolys_iff] at hP ⊢
  have hXP_monic : (X * P).Monic := monic_X.mul hP.1
  have hdeg_lt : (1 : ℤ[X]).degree < (X * P).degree := by
    rw [degree_one, degree_eq_natDegree hXP_monic.ne_zero, natDegree_X_mul hP.1.ne_zero]
    exact_mod_cast Nat.succ_pos P.natDegree
  have hQ_monic : (X * P + 1).Monic := hXP_monic.add_of_left hdeg_lt
  have hdeg1 : (1 : ℤ[X]).natDegree < (X * P).natDegree := by
    rw [natDegree_one, natDegree_X_mul hP.1.ne_zero]
    exact Nat.succ_pos _
  refine ⟨hQ_monic, ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt hdeg1, natDegree_X_mul hP.1.ne_zero]
    omega
  · rw [hasCoeffsIn_iff_of_zero_mem (by simp)]
    refine ⟨hQ_monic.ne_zero, fun k ↦ ?_⟩
    rcases k with _ | k
    · simp
    · rw [coeff_add, coeff_X_mul, coeff_one]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
      exact hP.2.2.coeff_mem_of_zero_mem (by simp) k

/-- For `1 < ‖β‖`, the recursive Horner-prefix set `hareMossinghoffRec β d` equals
`hareMossinghoffSet β d`. -/
theorem hareMossinghoffRec_eq_hareMossinghoffSet {β : ℂ} (hβ : 1 < ‖β‖) (d : ℕ) :
    hareMossinghoffRec β d = hareMossinghoffSet β d := by
  have h1_disk : (1 : ℂ) ∈ hareMossinghoffDisk β := by
    rw [mem_hareMossinghoffDisk_iff, norm_one]
    exact (one_le_div (sub_pos.mpr hβ)).mpr (by linarith)
  induction d with
  | zero =>
    ext z
    rw [hareMossinghoffRec_zero, mem_hareMossinghoffSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨⟨1, mem_monicZeroOnePolys_iff.mpr ⟨monic_one, by simp, hasCoeffsIn_one (by simp)⟩,
        by simp⟩, h1_disk⟩
    · rintro ⟨⟨P, hP, rfl⟩, -⟩
      rw [mem_monicZeroOnePolys_iff] at hP
      rw [eq_one_of_monic_natDegree_zero hP.1 (Nat.eq_zero_of_le_zero hP.2.1), map_one]
  | succ d ih =>
    ext z
    rw [hareMossinghoffRec_succ, ih]
    constructor
    · intro hz
      rcases hz with (hz_prev | ⟨⟨ω, hω, rfl⟩, hz_disk⟩) | ⟨⟨ω, hω, rfl⟩, hz_disk⟩
      · rw [mem_hareMossinghoffSet_iff] at hz_prev ⊢
        rcases hz_prev with ⟨⟨P, hP, rfl⟩, hP_disk⟩
        rw [mem_monicZeroOnePolys_iff] at hP
        exact ⟨⟨P, mem_monicZeroOnePolys_iff.mpr ⟨hP.1, Nat.le_succ_of_le hP.2.1, hP.2.2⟩, rfl⟩,
          hP_disk⟩
      · rw [mem_hareMossinghoffSet_iff] at hω ⊢
        rcases hω with ⟨⟨P, hP, rfl⟩, -⟩
        exact ⟨⟨X * P, mem_monicZeroOnePolys_X_mul hP, by simp⟩, hz_disk⟩
      · rw [mem_hareMossinghoffSet_iff] at hω ⊢
        rcases hω with ⟨⟨P, hP, rfl⟩, -⟩
        exact ⟨⟨X * P + 1, mem_monicZeroOnePolys_X_mul_add_one hP, by simp⟩, hz_disk⟩
    · intro hz
      rw [mem_hareMossinghoffSet_iff] at hz
      rcases hz with ⟨⟨P, hP, rfl⟩, hz_disk⟩
      rw [mem_monicZeroOnePolys_iff] at hP
      rcases lt_or_eq_of_le hP.2.1 with hlt | hdeg
      · left; left
        rw [mem_hareMossinghoffSet_iff]
        exact ⟨⟨P, mem_monicZeroOnePolys_iff.mpr ⟨hP.1, Nat.lt_succ_iff.mp hlt, hP.2.2⟩, rfl⟩,
          hz_disk⟩
      · let Q : ℤ[X] := P.divX
        have hQ_deg : Q.natDegree = d := by
          dsimp only [Q]; rw [natDegree_divX_eq_natDegree_tsub_one, hdeg, Nat.add_sub_cancel]
        have hQ_monic : Q.Monic := by
          rw [Monic, leadingCoeff, hQ_deg]
          dsimp only [Q]; rw [coeff_divX, ← hdeg]; exact hP.1.leadingCoeff
        have hQ_mem : Q ∈ monicZeroOnePolys d := by
          refine mem_monicZeroOnePolys_iff.mpr ⟨hQ_monic, hQ_deg.le, ?_⟩
          rw [hasCoeffsIn_iff_of_zero_mem (by simp)]
          refine ⟨hQ_monic.ne_zero, fun k ↦ ?_⟩
          dsimp only [Q]; rw [coeff_divX]; exact hP.2.2.coeff_mem_of_zero_mem (by simp) (k + 1)
        have hP_eq : X * Q + C (P.coeff 0) = P := X_mul_divX_add P
        have hc0 : P.coeff 0 = 0 ∨ P.coeff 0 = 1 := by
          simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
            hP.2.2.coeff_mem_of_zero_mem (by simp) 0
        rcases hc0 with hc0 | hc1
        · left; right
          have hP_aeval : P.aeval β = β * Q.aeval β := by
            conv_lhs => rw [← hP_eq, hc0, map_zero, add_zero, map_mul, aeval_X]
          have hQ_disk : Q.aeval β ∈ hareMossinghoffDisk β := by
            by_contra hnot; exact not_mem_hareMossinghoffDisk_mul hβ hnot (hP_aeval ▸ hz_disk)
          exact ⟨⟨Q.aeval β, mem_hareMossinghoffSet_iff.mpr ⟨⟨Q, hQ_mem, rfl⟩, hQ_disk⟩,
            hP_aeval.symm⟩, hz_disk⟩
        · right
          have hP_aeval : P.aeval β = β * Q.aeval β + 1 := by
            conv_lhs => rw [← hP_eq, hc1, map_one, map_add, map_mul, aeval_X, map_one]
          have hQ_disk : Q.aeval β ∈ hareMossinghoffDisk β := by
            by_contra hnot
            exact not_mem_hareMossinghoffDisk_mul_add_one hβ hnot (hP_aeval ▸ hz_disk)
          exact ⟨⟨Q.aeval β, mem_hareMossinghoffSet_iff.mpr ⟨⟨Q, hQ_mem, rfl⟩, hQ_disk⟩,
            hP_aeval.symm⟩, hz_disk⟩

/-- If `hareMossinghoffRec β (d + 1) = hareMossinghoffRec β d`, then `hareMossinghoffRec β`
stabilizes for all larger degrees `d + k`. -/
theorem hareMossinghoffRec_eq_of_succ_eq {β : ℂ} (d : ℕ)
    (heq : hareMossinghoffRec β (d + 1) = hareMossinghoffRec β d) (k : ℕ) :
    hareMossinghoffRec β (d + k) = hareMossinghoffRec β d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, hareMossinghoffRec_succ, ih, ← hareMossinghoffRec_succ, heq]

/-- If `1 < ‖β‖`, `hareMossinghoffSet β (d + 1) = hareMossinghoffSet β d`, and
`0 ∉ hareMossinghoffSet β d`, then no Newman polynomial vanishes at `β`. -/
theorem not_exists_isNewmanPoly_aeval_zero_of_hareMossinghoffSet_eq {β : ℂ} (hβ : 1 < ‖β‖)
    {d : ℕ} (heq : hareMossinghoffSet β (d + 1) = hareMossinghoffSet β d)
    (h0 : (0 : ℂ) ∉ hareMossinghoffSet β d) :
    ¬ ∃ N : ℤ[X], IsNewmanPoly N ∧ N.aeval β = 0 := by
  rintro ⟨N, hN, hroot⟩
  apply h0
  rcases le_or_gt N.natDegree d with hle | hgt
  · rw [mem_hareMossinghoffSet_iff]
    refine ⟨⟨N, ?_, hroot⟩, zero_mem_hareMossinghoffDisk hβ⟩
    have hmem := hN.mem_monicZeroOnePolys
    rw [mem_monicZeroOnePolys_iff] at hmem ⊢
    exact ⟨hmem.1, le_trans hmem.2.1 hle, hmem.2.2⟩
  · have hrec_eq : hareMossinghoffRec β (d + 1) = hareMossinghoffRec β d := by
      rwa [hareMossinghoffRec_eq_hareMossinghoffSet hβ,
        hareMossinghoffRec_eq_hareMossinghoffSet hβ]
    have hstab : hareMossinghoffSet β N.natDegree = hareMossinghoffSet β d := by
      have hsplit : N.natDegree = d + (N.natDegree - d) := (Nat.add_sub_of_le hgt.le).symm
      rw [hsplit, ← hareMossinghoffRec_eq_hareMossinghoffSet hβ,
        hareMossinghoffRec_eq_of_succ_eq d hrec_eq,
        hareMossinghoffRec_eq_hareMossinghoffSet hβ]
    rw [← hstab, mem_hareMossinghoffSet_iff]
    exact ⟨⟨N, hN.mem_monicZeroOnePolys, hroot⟩, zero_mem_hareMossinghoffDisk hβ⟩

/-- Under the Hare–Mossinghoff stabilization condition at a root `β` of `p` with `1 < ‖β‖`,
no Newman polynomial is divisible by `p`. -/
theorem not_exists_isNewmanPoly_dvd_of_hareMossinghoffSet_eq {p : ℤ[X]} {β : ℂ} (hβ : 1 < ‖β‖)
    (hroot : p.aeval β = 0) {d : ℕ}
    (heq : hareMossinghoffSet β (d + 1) = hareMossinghoffSet β d)
    (h0 : (0 : ℂ) ∉ hareMossinghoffSet β d) :
    ¬ ∃ N : ℤ[X], IsNewmanPoly N ∧ p ∣ N := by
  rintro ⟨N, hN, q, rfl⟩
  apply not_exists_isNewmanPoly_aeval_zero_of_hareMossinghoffSet_eq hβ heq h0
  exact ⟨p * q, hN, by rw [map_mul, hroot, zero_mul]⟩

end HareMossinghoff

end PaperLib.Polynomial
