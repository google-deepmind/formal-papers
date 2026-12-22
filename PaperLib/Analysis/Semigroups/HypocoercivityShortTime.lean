module

public import PaperLib.Analysis.Semigroups.Hypocoercivity
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Short-Time Norm Asymptotics for Hypocoercive Semigroups

Proves the short-time norm asymptotic characterization for bounded semi-dissipative operators
`B : H →L[ℂ] H` on a nontrivial complex Hilbert space `H`:

1. **Exact short-time asymptotic expansion**: if `B.HasHCIndex m`, then there exists `c > 0` such
   that `‖exp (-t B)‖ - (1 - c * t ^ (2 * m + 1)) = o(t ^ (2 * m + 1))` as `t → 0⁺`.
2. **Characterization of hypocoercivity**: when `(-B).IsSemiDissipative`, `B` is hypocoercive if
   and only if `‖exp (-t B)‖ - (1 - c * t ^ a) = o(t ^ a)` as `t → 0⁺` for some `a, c > 0`.
3. **Uniqueness of the short-time exponent**: any `a, c > 0` satisfying this asymptotic expansion
   must obey `a = 2 * m + 1`, where `m` is the hypocoercivity index of `B`.
4. **Base and sharpness witnesses**: explicit verification for `1 : ℂ →L[ℂ] ℂ` (`m = 0, c = 1`),
   non-hypocoercive `0 : ℂ →L[ℂ] ℂ`, and a `2 × 2` operator on `EuclideanSpace ℂ (Fin 2)` with
   `HasHCIndex 1` (`t ^ 3` short-time decay).

## Main declarations

* `ContinuousLinearMap.exists_shortTime_asymptotic_of_hasHCIndex`
* `ContinuousLinearMap.isHypocoercive_iff_shortTime_norm_exp_asymptotic`
* `ContinuousLinearMap.shortTime_exponent_eq_two_mul_hcIndex_add_one`
* `ContinuousLinearMap.shortTime_asymptotic_one`,
  `ContinuousLinearMap.not_exists_shortTime_asymptotic_zero`,
  `ContinuousLinearMap.shortTime_asymptotic_fin2_hcIndex_one`

## References

* Anton Arnold, Stefan Egger, *Connection of hypocoercivity and hypocontractivity via the
  $θ$-methods*, arXiv:2605.30197 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology NormedSpace
open scoped InnerProductSpace NNReal ENNReal Polynomial

namespace ContinuousLinearMap

/-! ### Gram–Schmidt orthogonal polynomial basis on `[0, 1]` -/

section OrthogonalPolynomials

private def phiPoly (j : ℕ) : ℝ[X] :=
  Polynomial.C ((-1 : ℝ) ^ j / (Nat.factorial j : ℝ)) * Polynomial.X ^ j

private lemma phiPoly_eval (j : ℕ) (u : ℝ) :
    (phiPoly j).eval u = (-u) ^ j / (Nat.factorial j : ℝ) := by
  simp [phiPoly, div_mul_eq_mul_div, ← mul_pow, mul_comm (-1 : ℝ) u]

private lemma phiPoly_coeff (j k : ℕ) :
    (phiPoly j).coeff k = if j = k then (-1 : ℝ) ^ j / (Nat.factorial j : ℝ) else 0 := by
  rw [phiPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hjk : j = k <;> simp [hjk, Ne.symm]

private lemma phiPoly_natDegree_le (j : ℕ) : (phiPoly j).natDegree ≤ j :=
  (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le j)

private def inner01 (p q : ℝ[X]) : ℝ := ∫ u in (0 : ℝ)..1, p.eval u * q.eval u

private lemma inner01_symm (p q : ℝ[X]) : inner01 p q = inner01 q p := by
  simp only [inner01, mul_comm]

private lemma inner01_add_left (p q r : ℝ[X]) : inner01 (p + q) r = inner01 p r + inner01 q r := by
  simp only [inner01, Polynomial.eval_add, add_mul]
  exact intervalIntegral.integral_add ((p.continuous.mul r.continuous).intervalIntegrable 0 1)
    ((q.continuous.mul r.continuous).intervalIntegrable 0 1)

private lemma inner01_sub_left (p q r : ℝ[X]) : inner01 (p - q) r = inner01 p r - inner01 q r := by
  simp only [inner01, Polynomial.eval_sub, sub_mul]
  exact intervalIntegral.integral_sub ((p.continuous.mul r.continuous).intervalIntegrable 0 1)
    ((q.continuous.mul r.continuous).intervalIntegrable 0 1)

private lemma inner01_C_mul_left (a : ℝ) (p r : ℝ[X]) :
    inner01 (Polynomial.C a * p) r = a * inner01 p r := by
  simp only [inner01, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
  exact intervalIntegral.integral_const_mul a _

private lemma inner01_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (r : ℝ[X]) :
    inner01 (∑ i ∈ s, f i) r = ∑ i ∈ s, inner01 (f i) r := by
  classical
  induction s using Finset.induction with
  | empty => simp [inner01]
  | @insert a s ha ih => rw [Finset.sum_insert ha, inner01_add_left, ih, Finset.sum_insert ha]

private lemma inner01_pos_of_ne_zero {p : ℝ[X]} (hp : p ≠ 0) : 0 < inner01 p p := by
  have hne : ∃ c ∈ Set.Icc (0 : ℝ) 1, 0 < p.eval c * p.eval c := by
    by_contra hnot; push Not at hnot
    exact hp (Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.Icc_infinite (zero_lt_one' ℝ)).mono fun x hx ↦
        mul_self_eq_zero.mp (le_antisymm (hnot x hx) (mul_self_nonneg _))))
  have hint := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (zero_lt_one' ℝ) continuousOn_const (p.continuous.mul p.continuous).continuousOn
    (fun _ _ ↦ mul_self_nonneg _) hne
  change (∫ _ in (0 : ℝ)..1, (0 : ℝ)) < inner01 p p at hint
  simpa only [intervalIntegral.integral_zero] using hint

private def psiPoly : ℕ → ℝ[X]
  | 0 => phiPoly 0
  | k + 1 => phiPoly (k + 1) - ∑ j : Fin (k + 1),
      Polynomial.C (inner01 (phiPoly (k + 1)) (psiPoly j) /
        inner01 (psiPoly j) (psiPoly j)) * psiPoly j

private lemma psiPoly_zero : psiPoly 0 = phiPoly 0 := by rw [psiPoly]

private lemma psiPoly_succ (k : ℕ) :
    psiPoly (k + 1) = phiPoly (k + 1) - ∑ j ∈ Finset.range (k + 1),
      Polynomial.C (inner01 (phiPoly (k + 1)) (psiPoly j) /
        inner01 (psiPoly j) (psiPoly j)) * psiPoly j := by
  rw [psiPoly, ← Fin.sum_univ_eq_sum_range]

private lemma psiPoly_natDegree_le_and_coeff (k : ℕ) :
    (psiPoly k).natDegree ≤ k ∧
      (psiPoly k).coeff k = (-1 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · rw [psiPoly_zero]; exact ⟨phiPoly_natDegree_le 0, by simpa using phiPoly_coeff 0 0⟩
    · rw [psiPoly_succ]
      set S : ℝ[X] := ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (inner01 (phiPoly (k + 1)) (psiPoly j) /
          inner01 (psiPoly j) (psiPoly j)) * psiPoly j
      have hS_deg : S.natDegree ≤ k :=
        (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦
          (Polynomial.natDegree_C_mul_le _ _).trans
            ((ih j (Finset.mem_range.mp hj)).1.trans
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
      refine ⟨(Polynomial.natDegree_sub_le _ _).trans
        (max_le (phiPoly_natDegree_le (k + 1)) (hS_deg.trans (Nat.le_succ k))), ?_⟩
      rw [Polynomial.coeff_sub,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hS_deg.trans_lt (Nat.lt_succ_self k)), sub_zero]
      simpa using phiPoly_coeff (k + 1) (k + 1)

private lemma psiPoly_ne_zero (k : ℕ) : psiPoly k ≠ 0 := by
  intro h0
  have hc := (psiPoly_natDegree_le_and_coeff k).2
  rw [h0, Polynomial.coeff_zero] at hc
  exact (div_ne_zero (pow_ne_zero k (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))) hc.symm

private lemma inner01_psiPoly_pos (k : ℕ) : 0 < inner01 (psiPoly k) (psiPoly k) :=
  inner01_pos_of_ne_zero (psiPoly_ne_zero k)

private lemma inner01_psiPoly_eq_zero_of_lt :
    ∀ k j : ℕ, j < k → inner01 (psiPoly k) (psiPoly j) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro j hj
    rcases k with _ | k
    · exact (Nat.not_lt_zero j hj).elim
    · rw [psiPoly_succ, inner01_sub_left, inner01_sum_left]
      have hterm : ∀ i ∈ Finset.range (k + 1),
          inner01 (Polynomial.C (inner01 (phiPoly (k + 1)) (psiPoly i) /
            inner01 (psiPoly i) (psiPoly i)) * psiPoly i) (psiPoly j) =
            if i = j then inner01 (phiPoly (k + 1)) (psiPoly j) else 0 := fun i hi ↦ by
        rw [inner01_C_mul_left]
        rcases lt_trichotomy i j with hij | rfl | hji
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij.ne,
            inner01_symm (psiPoly i) (psiPoly j), ih j hj i hij, mul_zero]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            div_mul_cancel₀ _ (inner01_psiPoly_pos i).ne']
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji.ne',
            ih i (Finset.mem_range.mp hi) j hji, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Finset.mem_range.mpr hj]

private lemma inner01_psiPoly_eq_zero {j k : ℕ} (hjk : j ≠ k) :
    inner01 (psiPoly j) (psiPoly k) = 0 := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · rw [inner01_symm]; exact inner01_psiPoly_eq_zero_of_lt k j hlt
  · exact (hjk rfl).elim
  · exact inner01_psiPoly_eq_zero_of_lt j k hgt

private def gsU (k r : ℕ) : ℝ :=
  inner01 (phiPoly k) (psiPoly r) / inner01 (psiPoly r) (psiPoly r)

private lemma gsU_self (k : ℕ) : gsU k k = 1 := by
  rcases k with _ | k
  · rw [gsU, psiPoly_zero, div_self (by simpa [psiPoly_zero] using (inner01_psiPoly_pos 0).ne')]
  · have hdecomp : phiPoly (k + 1) = psiPoly (k + 1) +
        ∑ r ∈ Finset.range (k + 1), Polynomial.C (gsU (k + 1) r) * psiPoly r := by
      rw [psiPoly_succ]; simp only [gsU]; abel
    have hin : inner01 (phiPoly (k + 1)) (psiPoly (k + 1)) =
        inner01 (psiPoly (k + 1)) (psiPoly (k + 1)) := by
      rw [hdecomp, inner01_add_left, inner01_sum_left]
      have hzero : ∑ r ∈ Finset.range (k + 1),
          inner01 (Polynomial.C (gsU (k + 1) r) * psiPoly r) (psiPoly (k + 1)) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          rw [inner01_C_mul_left, inner01_psiPoly_eq_zero (Finset.mem_range.mp hr).ne, mul_zero]
      rw [hzero, add_zero]
    rw [gsU, hin, div_self (inner01_psiPoly_pos (k + 1)).ne']

private lemma phiPoly_eq_sum_gsU_mul_psiPoly (k : ℕ) :
    phiPoly k = ∑ r ∈ Finset.range (k + 1), Polynomial.C (gsU k r) * psiPoly r := by
  rcases k with _ | k
  · simp [gsU_self, psiPoly_zero]
  · rw [Finset.sum_range_succ, gsU_self (k + 1), Polynomial.C_1, one_mul, psiPoly_succ]
    simp only [gsU]; abel

private lemma gsU_eq_zero_of_lt {k r : ℕ} (hkr : k < r) : gsU k r = 0 := by
  rw [gsU, phiPoly_eq_sum_gsU_mul_psiPoly k, inner01_sum_left]
  have hsum : ∑ j ∈ Finset.range (k + 1),
      inner01 (Polynomial.C (gsU k j) * psiPoly j) (psiPoly r) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [inner01_C_mul_left,
        inner01_psiPoly_eq_zero ((Finset.mem_range.mp hj).trans_le hkr).ne, mul_zero]
  rw [hsum, zero_div]

private lemma phiPoly_eq_sum_gsU_mul_psiPoly_of_le {k m : ℕ} (hkm : k ≤ m) :
    phiPoly k = ∑ r ∈ Finset.range (m + 1), Polynomial.C (gsU k r) * psiPoly r := by
  rw [phiPoly_eq_sum_gsU_mul_psiPoly k]
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hkm 1)) fun r _ hr ↦ ?_
  rw [gsU_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hr))),
    Polynomial.C_0, zero_mul]

private def gsD : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | m + 1, j => if j = m + 1 then 1
    else if j ≤ m then - ∑ r : Fin (m + 1), gsU (m + 1) r * gsD r j else 0

private lemma gsD_self (m : ℕ) : gsD m m = 1 := by
  cases m with | zero => simp [gsD] | succ m => simp [gsD]

private lemma gsD_eq_zero_of_lt {m j : ℕ} (hmj : m < j) : gsD m j = 0 := by
  cases m with
  | zero => simp [gsD, hmj.ne']
  | succ m => simp [gsD, hmj.ne', not_le.mpr (Nat.lt_of_succ_lt hmj)]

private lemma gsD_succ_of_le {m j : ℕ} (hjm : j ≤ m) :
    gsD (m + 1) j = - ∑ r ∈ Finset.range (m + 1), gsU (m + 1) r * gsD r j := by
  rw [gsD, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_succ_of_le hjm).ne,
    ite_eq_left_iff.mpr fun h ↦ absurd hjm h,
    Fin.sum_univ_eq_sum_range (fun r ↦ gsU (m + 1) r * gsD r j)]

private lemma poly_C_double_sum_comm (n : ℕ) (b : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (p : ℕ → ℝ[X]) :
    ∑ r ∈ Finset.range n, Polynomial.C (b r) * (∑ j ∈ Finset.range n, Polynomial.C (a r j) * p j) =
      ∑ j ∈ Finset.range n, Polynomial.C (∑ r ∈ Finset.range n, b r * a r j) * p j := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← mul_assoc, ← Polynomial.C_mul, ← Finset.sum_mul, map_sum Polynomial.C]

private lemma psiPoly_eq_sum_gsD_mul_phiPoly :
    ∀ m : ℕ, psiPoly m = ∑ j ∈ Finset.range (m + 1), Polynomial.C (gsD m j) * phiPoly j := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · simp [psiPoly_zero, gsD_self]
    · rw [psiPoly_succ]
      change phiPoly (m + 1) -
          ∑ r ∈ Finset.range (m + 1), Polynomial.C (gsU (m + 1) r) * psiPoly r = _
      have hih : ∑ r ∈ Finset.range (m + 1), Polynomial.C (gsU (m + 1) r) * psiPoly r =
          ∑ r ∈ Finset.range (m + 1), Polynomial.C (gsU (m + 1) r) *
            ∑ j ∈ Finset.range (m + 1), Polynomial.C (gsD r j) * phiPoly j := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [ih r (Finset.mem_range.mp hr)]
        congr 1
        refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hr_le 1)) fun j _ hj ↦ ?_
        rw [gsD_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hj))),
          Polynomial.C_0, zero_mul]
      rw [hih, poly_C_double_sum_comm]
      conv_rhs => rw [Finset.sum_range_succ, gsD_self, Polynomial.C_1, one_mul]
      rw [sub_eq_add_neg, add_comm]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [gsD_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Polynomial.C_neg, neg_mul]

private lemma sum_gsD_mul_gsU (m j k : ℕ) (hj : j ≤ m) (hk : k ≤ m) :
    (∑ r ∈ Finset.range (m + 1), gsD r k * gsU j r) = if j = k then 1 else 0 := by
  have hinner : ∑ r ∈ Finset.range (m + 1), Polynomial.C (gsU j r) * psiPoly r =
      ∑ r ∈ Finset.range (m + 1), Polynomial.C (gsU j r) *
        ∑ l ∈ Finset.range (m + 1), Polynomial.C (gsD r l) * phiPoly l := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [psiPoly_eq_sum_gsD_mul_phiPoly r]
    congr 1
    refine Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hr)) fun l _ hl ↦ ?_
    rw [gsD_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hl))),
      Polynomial.C_0, zero_mul]
  have hpoly : phiPoly j = ∑ l ∈ Finset.range (m + 1),
      Polynomial.C (∑ r ∈ Finset.range (m + 1), gsD r l * gsU j r) * phiPoly l := by
    rw [phiPoly_eq_sum_gsU_mul_psiPoly_of_le hj, hinner, poly_C_double_sum_comm]
    simp_rw [mul_comm (gsU j _)]
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff k) hpoly
  simp only [← Polynomial.lcoeff_apply] at hcoeff
  rw [map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply] at hcoeff
  have hterm : ∀ l ∈ Finset.range (m + 1),
      (Polynomial.C (∑ r ∈ Finset.range (m + 1), gsD r l * gsU j r) * phiPoly l).coeff k =
        if l = k then (∑ r ∈ Finset.range (m + 1), gsD r k * gsU j r) *
          ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) else 0 := fun l _ ↦ by
    rw [Polynomial.coeff_C_mul, phiPoly_coeff]
    split_ifs with hlk
    · subst hlk; rfl
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
  simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le hk), ↓reduceIte, phiPoly_coeff] at hcoeff
  have hfac_ne : ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) ≠ 0 :=
    div_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte] at hcoeff
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact mul_right_cancel₀ hfac_ne (hcoeff.symm.trans (one_mul _).symm)
  · simp only [hjk, ↓reduceIte] at hcoeff
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
    exact mul_right_cancel₀ hfac_ne (hcoeff.symm.trans (zero_mul _).symm)

end OrthogonalPolynomials

/-! ### Hilbert-space $L^2([0, 1]; H)$ polynomial lower bounds -/

section HilbertL2

private lemma continuous_sum_range {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (n : ℕ) (f : ℕ → ℝ → E) (hf : ∀ i, Continuous (f i)) :
    Continuous fun u ↦ ∑ i ∈ Finset.range n, f i u := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hf n)

private lemma integral_sum_range_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : ℕ → ℝ → E) (hf : ∀ i, Continuous (f i)) (a b : ℝ) :
    ∫ u in a..b, ∑ i ∈ Finset.range n, f i u = ∑ i ∈ Finset.range n, ∫ u in a..b, f i u := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add
        ((continuous_sum_range n f hf).intervalIntegrable a b) ((hf n).intervalIntegrable a b), ih]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma integral_norm_sum_psiPoly_sq (m : ℕ) (w : ℕ → H) :
    ∫ u in (0 : ℝ)..1,
        ‖∑ r ∈ Finset.range (m + 1), Complex.ofReal ((psiPoly r).eval u) • w r‖ ^ 2 =
      ∑ r ∈ Finset.range (m + 1), inner01 (psiPoly r) (psiPoly r) * ‖w r‖ ^ 2 := by
  have hpoint : ∀ u : ℝ,
      ‖∑ r ∈ Finset.range (m + 1), Complex.ofReal ((psiPoly r).eval u) • w r‖ ^ 2 =
        ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1),
          ((psiPoly r).eval u * (psiPoly s).eval u) * (⟪w r, w s⟫_ℂ).re := fun u ↦ by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [RCLike.re_to_complex, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  simp_rw [hpoint]
  have hcont_pair : ∀ r s, Continuous fun u : ℝ ↦
      ((psiPoly r).eval u * (psiPoly s).eval u) * (⟪w r, w s⟫_ℂ).re := fun r s ↦
    ((psiPoly r).continuous.mul (psiPoly s).continuous).mul continuous_const
  rw [integral_sum_range_eq (m + 1) _ (fun r ↦ continuous_sum_range (m + 1) _ (hcont_pair r))]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [integral_sum_range_eq (m + 1) _ (hcont_pair r)]
  have hterm : ∀ s ∈ Finset.range (m + 1),
      (∫ u in (0 : ℝ)..1, ((psiPoly r).eval u * (psiPoly s).eval u) * (⟪w r, w s⟫_ℂ).re) =
        if s = r then inner01 (psiPoly r) (psiPoly r) * ‖w r‖ ^ 2 else 0 := fun s _ ↦ by
    rw [intervalIntegral.integral_mul_const]
    change inner01 (psiPoly r) (psiPoly s) * (⟪w r, w s⟫_ℂ).re = _
    by_cases hsr : s = r
    · subst hsr
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← RCLike.re_to_complex,
        inner_self_eq_norm_sq (𝕜 := ℂ)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsr), inner01_psiPoly_eq_zero (Ne.symm hsr),
        zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hr]

private lemma sum_phiPoly_eval_smul_eq (m : ℕ) (y : ℕ → H) (u : ℝ) :
    (∑ j ∈ Finset.range (m + 1), Complex.ofReal ((phiPoly j).eval u) • y j) =
      ∑ r ∈ Finset.range (m + 1),
        Complex.ofReal ((psiPoly r).eval u) •
          (∑ j ∈ Finset.range (m + 1), Complex.ofReal (gsU j r) • y j) := by
  have h1 : ∀ j ∈ Finset.range (m + 1), Complex.ofReal ((phiPoly j).eval u) • y j =
      ∑ r ∈ Finset.range (m + 1), Complex.ofReal (gsU j r * (psiPoly r).eval u) • y j :=
    fun j hj ↦ by
      have hpoly := congrArg (Polynomial.eval u)
        (phiPoly_eq_sum_gsU_mul_psiPoly_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      simp_rw [← Polynomial.coe_evalRingHom, map_sum, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_C] at hpoly
      rw [hpoly, Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, Complex.ofReal_mul, mul_smul]

private lemma integral_norm_sum_phiPoly_sq_eq (m : ℕ) (y : ℕ → H) :
    ∫ u in (0 : ℝ)..1,
        ‖∑ j ∈ Finset.range (m + 1), Complex.ofReal ((phiPoly j).eval u) • y j‖ ^ 2 =
      ∑ r ∈ Finset.range (m + 1), inner01 (psiPoly r) (psiPoly r) *
        ‖∑ j ∈ Finset.range (m + 1), Complex.ofReal (gsU j r) • y j‖ ^ 2 := by
  simp_rw [sum_phiPoly_eval_smul_eq]; exact integral_norm_sum_psiPoly_sq m _

private lemma integral_norm_sum_phiPoly_sq_ge_last (m : ℕ) (y : ℕ → H) :
    inner01 (psiPoly m) (psiPoly m) * ‖y m‖ ^ 2 ≤
      ∫ u in (0 : ℝ)..1,
        ‖∑ j ∈ Finset.range (m + 1), Complex.ofReal ((phiPoly j).eval u) • y j‖ ^ 2 := by
  rw [integral_norm_sum_phiPoly_sq_eq]
  set w : ℕ → H := fun r ↦ ∑ j ∈ Finset.range (m + 1), Complex.ofReal (gsU j r) • y j
  have hwm : w m = y m := by
    have hterm : ∀ j ∈ Finset.range (m + 1),
        Complex.ofReal (gsU j m) • y j = if j = m then y m else 0 := fun j hj ↦ by
      by_cases hjm : j = m
      · subst hjm; simp [gsU_self]
      · simp [hjm, gsU_eq_zero_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          hjm)]
    simp only [w]; rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp
  rw [← hwm]
  exact Finset.single_le_sum (f := fun r ↦ inner01 (psiPoly r) (psiPoly r) * ‖w r‖ ^ 2)
    (fun r _ ↦ mul_nonneg (inner01_psiPoly_pos r).le (sq_nonneg _)) (Finset.self_mem_range_succ m)

private def phiGramInvConst (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
    (gsD r k) ^ 2 / inner01 (psiPoly r) (psiPoly r)

private def phiGramLowerConst (m : ℕ) : ℝ := (phiGramInvConst m)⁻¹

private lemma phiGramInvConst_pos (m : ℕ) : 0 < phiGramInvConst m := by
  have hk0 : (0 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
  have h00 : 0 < (gsD 0 0) ^ 2 / inner01 (psiPoly 0) (psiPoly 0) := by
    rw [gsD_self, one_pow]; exact one_div_pos.mpr (inner01_psiPoly_pos 0)
  have hinner := lt_of_lt_of_le h00 (Finset.single_le_sum
    (f := fun r ↦ (gsD r 0) ^ 2 / inner01 (psiPoly r) (psiPoly r))
    (fun r _ ↦ div_nonneg (sq_nonneg _) (inner01_psiPoly_pos r).le) hk0)
  have hsum := lt_of_lt_of_le hinner (Finset.single_le_sum
    (f := fun k ↦ ∑ r ∈ Finset.range (m + 1), (gsD r k) ^ 2 / inner01 (psiPoly r) (psiPoly r))
    (fun k _ ↦ Finset.sum_nonneg fun r _ ↦ div_nonneg (sq_nonneg _) (inner01_psiPoly_pos r).le)
    hk0)
  exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hsum

private lemma phiGramLowerConst_pos (m : ℕ) : 0 < phiGramLowerConst m :=
  inv_pos.mpr (phiGramInvConst_pos m)

private lemma integral_norm_sum_phiPoly_sq_ge_sum (m : ℕ) (y : ℕ → H) :
    phiGramLowerConst m * (∑ j ∈ Finset.range (m + 1), ‖y j‖ ^ 2) ≤
      ∫ u in (0 : ℝ)..1,
        ‖∑ j ∈ Finset.range (m + 1), Complex.ofReal ((phiPoly j).eval u) • y j‖ ^ 2 := by
  rw [integral_norm_sum_phiPoly_sq_eq]
  set w : ℕ → H := fun r ↦ ∑ j ∈ Finset.range (m + 1), Complex.ofReal (gsU j r) • y j
  set I : ℝ := ∑ r ∈ Finset.range (m + 1), inner01 (psiPoly r) (psiPoly r) * ‖w r‖ ^ 2
  have hw_le : ∀ r ∈ Finset.range (m + 1),
      ‖w r‖ ^ 2 ≤ I / inner01 (psiPoly r) (psiPoly r) := fun r hr ↦ by
    rw [le_div_iff₀ (inner01_psiPoly_pos r), mul_comm]
    exact Finset.single_le_sum (f := fun s ↦ inner01 (psiPoly s) (psiPoly s) * ‖w s‖ ^ 2)
      (fun s _ ↦ mul_nonneg (inner01_psiPoly_pos s).le (sq_nonneg _)) hr
  have hy_eq : ∀ k ∈ Finset.range (m + 1),
      y k = ∑ r ∈ Finset.range (m + 1), Complex.ofReal (gsD r k) • w r := fun k hk ↦ by
    have h1 : (∑ r ∈ Finset.range (m + 1), Complex.ofReal (gsD r k) • w r) =
        ∑ j ∈ Finset.range (m + 1),
          Complex.ofReal (∑ r ∈ Finset.range (m + 1), gsD r k * gsU j r) • y j := by
      simp_rw [w, Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Complex.ofReal_sum, Finset.sum_smul]
    rw [h1]
    have h2 : ∑ j ∈ Finset.range (m + 1),
        Complex.ofReal (∑ r ∈ Finset.range (m + 1), gsD r k * gsU j r) • y j =
        ∑ j ∈ Finset.range (m + 1), if j = k then y k else 0 :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [sum_gsD_mul_gsU m j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
        split_ifs with hjk <;> [subst hjk; skip] <;> simp
    rw [h2, Finset.sum_ite_eq']; simp [hk]
  have hterm_le : ∀ k ∈ Finset.range (m + 1), ‖y k‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) *
      (∑ r ∈ Finset.range (m + 1), (gsD r k) ^ 2 / inner01 (psiPoly r) (psiPoly r)) * I :=
    fun k hk ↦ by
      rw [hy_eq k hk]
      have h1 : ‖∑ r ∈ Finset.range (m + 1), Complex.ofReal (gsD r k) • w r‖ ≤
          ∑ r ∈ Finset.range (m + 1), |gsD r k| * ‖w r‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs])
      have h2 : ‖∑ r ∈ Finset.range (m + 1), Complex.ofReal (gsD r k) • w r‖ ^ 2 ≤
          ((m + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (m + 1), (gsD r k) ^ 2 * ‖w r‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
          (sq_sum_le_card_mul_sum_sq.trans_eq (by simp [Finset.card_range, mul_pow, sq_abs]))
      refine h2.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc ∑ r ∈ Finset.range (m + 1), (gsD r k) ^ 2 * ‖w r‖ ^ 2
          ≤ ∑ r ∈ Finset.range (m + 1), (gsD r k) ^ 2 * (I / inner01 (psiPoly r) (psiPoly r)) :=
            Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hw_le r hr) (sq_nonneg _)
        _ = (∑ r ∈ Finset.range (m + 1), (gsD r k) ^ 2 / inner01 (psiPoly r) (psiPoly r)) * I := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hsum_le : ∑ k ∈ Finset.range (m + 1), ‖y k‖ ^ 2 ≤ phiGramInvConst m * I :=
    (Finset.sum_le_sum hterm_le).trans_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl)
  rw [phiGramLowerConst, inv_mul_le_iff₀ (phiGramInvConst_pos m)]
  exact hsum_le

end HilbertL2

/-! ### Leading short-time coefficient and exact asymptotic limits -/

section ShortTimeAsymptoticProof

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : E} (hv : v ≠ 0) : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma exists_unit_vector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] : ∃ x : H, ‖x‖ = 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  exact ⟨((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀, norm_inv_smul_eq_one hx₀⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def hcZeroSet (B : H →L[ℂ] H) : Set ℝ :=
  { v : ℝ | ∃ x : H, ‖x‖ = 1 ∧ v = ‖CFC.sqrt B.hermitianPart x‖ ^ 2 }

private def hcPsiSet (B : H →L[ℂ] H) (m : ℕ) (ε : ℝ) : Set ℝ :=
  { v : ℝ | ∃ x : H, ‖x‖ = 1 ∧
    (∑ j ∈ Finset.range m, ‖CFC.sqrt B.hermitianPart ((B ^ j) x)‖ ^ 2 ≤ ε) ∧
    v = ‖CFC.sqrt B.hermitianPart ((B ^ m) x)‖ ^ 2 }

private def hcPsiEps (B : H →L[ℂ] H) (m : ℕ) (ε : ℝ) : ℝ := sInf (hcPsiSet B m ε)

private def hcLeadingInf (B : H →L[ℂ] H) (m : ℕ) : ℝ :=
  match m with
  | 0 => sInf (hcZeroSet B)
  | m' + 1 => sSup (Set.range fun ε : {ε : ℝ // 0 < ε} ↦ hcPsiEps B (m' + 1) ε.val)

private lemma hcPsiSet_bddBelow (B : H →L[ℂ] H) (m : ℕ) (ε : ℝ) : BddBelow (hcPsiSet B m ε) :=
  ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact sq_nonneg _⟩

private lemma hcPsiSet_nonempty {B : H →L[ℂ] H} {m' : ℕ} (hm : B.HasHCIndex (m' + 1))
    {ε : ℝ} (hε : 0 < ε) : (hcPsiSet B (m' + 1) ε).Nonempty := by
  have hnot : ¬ ∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ B.hcGram m' :=
    ((hasHCIndex_def B (m' + 1)) ▸ hm).2.2 m' (Nat.lt_succ_self m')
  obtain ⟨x, hx_norm, hx_sum⟩ := exists_unit_norm_re_inner_hcGram_lt hm.hermitianPart_nonneg hnot hε
  exact ⟨_, x, hx_norm, hx_sum.le, rfl⟩

private lemma hcPsiEps_range_bddAbove {B : H →L[ℂ] H} {m' : ℕ} (hm : B.HasHCIndex (m' + 1)) :
    BddAbove (Set.range fun ε : {ε : ℝ // 0 < ε} ↦ hcPsiEps B (m' + 1) ε.val) := by
  refine ⟨‖CFC.sqrt B.hermitianPart ∘L (B ^ (m' + 1))‖ ^ 2, fun _ ⟨ε, h⟩ ↦ h ▸ ?_⟩
  obtain ⟨_, x, hx_norm, hx_sum, rfl⟩ := hcPsiSet_nonempty hm ε.property
  refine (csInf_le (hcPsiSet_bddBelow _ _ _) ⟨x, hx_norm, hx_sum, rfl⟩).trans ?_
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((CFC.sqrt B.hermitianPart ∘L (B ^ (m' + 1))).le_opNorm x).trans_eq
      (by rw [hx_norm, mul_one])) 2

private lemma hcLeadingInf_pos [Nontrivial H] {B : H →L[ℂ] H} {m : ℕ} (hm : B.HasHCIndex m) :
    0 < hcLeadingInf B m := by
  rcases m with _ | m'
  · obtain ⟨κ, hκ_pos, hκ⟩ := (hasHCIndex_zero_iff B).mp hm
    rw [smul_one_le_iff_of_isSelfAdjoint B.isSelfAdjoint_hermitianPart] at hκ
    obtain ⟨x₀, hx₀⟩ := exists_unit_vector (H := H)
    refine hκ_pos.trans_le (le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_)
    rintro _ ⟨x, hx, rfl⟩
    have h1 := hκ x
    rwa [hx, one_pow, mul_one, ← norm_sqrt_hermitianPart_sq hm.hermitianPart_nonneg x] at h1
  · obtain ⟨κ, hκ_pos, hκ⟩ := ((hasHCIndex_def B (m' + 1)) ▸ hm).2.1
    have hge : κ - κ / 2 ≤ hcPsiEps B (m' + 1) (κ / 2) := by
      refine le_csInf (hcPsiSet_nonempty hm (half_pos hκ_pos)) ?_
      rintro _ ⟨x, hx_norm, hx_sum, rfl⟩
      have h1 := (smul_one_le_iff_of_isSelfAdjoint (B.isSelfAdjoint_hcGram (m' + 1)) κ).mp hκ x
      rw [re_inner_hcGram_apply_self, hx_norm, one_pow, mul_one] at h1
      have h2 : ∑ j ∈ Finset.range (m' + 2),
            (⟪B.hermitianPart ((B ^ j) x), (B ^ j) x⟫_ℂ).re =
          ∑ j ∈ Finset.range (m' + 2), ‖CFC.sqrt B.hermitianPart ((B ^ j) x)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦
          (norm_sqrt_hermitianPart_sq hm.hermitianPart_nonneg ((B ^ j) x)).symm
      rw [h2, Finset.sum_range_succ] at h1; linarith
    have hle : hcPsiEps B (m' + 1) (κ / 2) ≤ hcLeadingInf B (m' + 1) := by
      rw [hcLeadingInf]; exact le_csSup (hcPsiEps_range_bddAbove hm) ⟨⟨κ / 2, half_pos hκ_pos⟩, rfl⟩
    exact lt_of_lt_of_le (half_pos hκ_pos) (le_trans (by linarith) hle)

private lemma hcLeadingInf_exists_lower {B : H →L[ℂ] H} {m : ℕ}
    (hm : B.HasHCIndex m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : H, ‖x‖ = 1 →
      (∑ j ∈ Finset.range m, ‖CFC.sqrt B.hermitianPart ((B ^ j) x)‖ ^ 2 ≤ ε) →
      hcLeadingInf B m - δ < ‖CFC.sqrt B.hermitianPart ((B ^ m) x)‖ ^ 2 := by
  rcases m with _ | m'
  · refine ⟨1, zero_lt_one, fun x hx _ ↦ ?_⟩
    have hle : hcLeadingInf B 0 ≤ ‖CFC.sqrt B.hermitianPart x‖ ^ 2 :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩ ⟨x, hx, rfl⟩
    simpa only [pow_zero, ContinuousLinearMap.one_def, id_apply] using
      (sub_lt_self _ hδ).trans_le hle
  · obtain ⟨_, ⟨ε, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
      (⟨_, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩ :
        (Set.range fun ε : {ε : ℝ // 0 < ε} ↦ hcPsiEps B (m' + 1) ε.val).Nonempty)
      (sub_lt_self (hcLeadingInf B (m' + 1)) hδ)
    exact ⟨ε.val, ε.property, fun x hx_norm hx_sum ↦
      hlt.trans_le (csInf_le (hcPsiSet_bddBelow _ _ _) ⟨x, hx_norm, hx_sum, rfl⟩)⟩

private lemma hcLeadingInf_exists_upper [Nontrivial H] {B : H →L[ℂ] H} {m : ℕ}
    (hm : B.HasHCIndex m) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ x : H, ‖x‖ = 1 ∧
      (∑ j ∈ Finset.range m, ‖CFC.sqrt B.hermitianPart ((B ^ j) x)‖ ^ 2 ≤ ε) ∧
      ‖CFC.sqrt B.hermitianPart ((B ^ m) x)‖ ^ 2 < hcLeadingInf B m + δ := by
  rcases m with _ | m'
  · obtain ⟨x₀, hx₀⟩ := exists_unit_vector (H := H)
    have hne : (hcZeroSet B).Nonempty := ⟨_, x₀, hx₀, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ)
    exact ⟨x, hx, by simpa using hε.le, by simpa [hcLeadingInf] using hlt⟩
  · have hpsi_le : hcPsiEps B (m' + 1) ε ≤ hcLeadingInf B (m' + 1) := by
      rw [hcLeadingInf]; exact le_csSup (hcPsiEps_range_bddAbove hm) ⟨⟨ε, hε⟩, rfl⟩
    obtain ⟨_, ⟨x, hx_norm, hx_sum, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
      (hcPsiSet_nonempty hm hε) (lt_of_le_of_lt hpsi_le (lt_add_of_pos_right _ hδ))
    exact ⟨x, hx_norm, hx_sum, hlt⟩

private lemma norm_add_sq_ge_one_sub_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E)
    {η : ℝ} (hη : 0 < η) : (1 - η) * ‖u‖ ^ 2 - η⁻¹ * ‖v‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
  have habs : |‖u‖ - ‖v‖| ≤ ‖u + v‖ := by
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · simpa only [add_neg_cancel_right, norm_neg] using
        sub_le_iff_le_add.mpr (norm_add_le (u + v) (-v))
    · simpa only [add_comm u v, add_neg_cancel_right, norm_neg] using
        sub_le_iff_le_add.mpr (norm_add_le (u + v) (-u))
  have hrev : (‖u‖ - ‖v‖) ^ 2 ≤ ‖u + v‖ ^ 2 :=
    (sq_abs (‖u‖ - ‖v‖)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hdiff : η * ((‖u‖ - ‖v‖) ^ 2 - ((1 - η) * ‖u‖ ^ 2 - η⁻¹ * ‖v‖ ^ 2)) =
      (η * ‖u‖ - ‖v‖) ^ 2 + η * ‖v‖ ^ 2 := by field_simp [hη.ne']; ring
  have hpos : 0 ≤ η * ((‖u‖ - ‖v‖) ^ 2 - ((1 - η) * ‖u‖ ^ 2 - η⁻¹ * ‖v‖ ^ 2)) :=
    hdiff ▸ add_nonneg (sq_nonneg _) (mul_nonneg hη.le (sq_nonneg _))
  linarith [(mul_nonneg_iff_of_pos_left hη).mp hpos]

private lemma add_sq_le_one_add_mul {a b η : ℝ} (hη : 0 < η) :
    (a + b) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 := by
  have hdiff : η * ((1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 - (a + b) ^ 2) = (η * a - b) ^ 2 := by
    field_simp [hη.ne']; ring
  have hpos : 0 ≤ η * ((1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 - (a + b) ^ 2) :=
    hdiff ▸ sq_nonneg _
  linarith [(mul_nonneg_iff_of_pos_left hη).mp hpos]

private lemma norm_sq_sub_norm_exp_sq_eq_two_mul_integral_unit
    {B : H →L[ℂ] H} (hB : 0 ≤ B.hermitianPart) {t : ℝ} (ht : 0 < t) (x : H) :
    ‖x‖ ^ 2 - ‖NormedSpace.exp (-(t : ℂ) • B) x‖ ^ 2 =
      2 * t * ∫ u in (0 : ℝ)..1,
        ‖CFC.sqrt B.hermitianPart (NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) x)‖ ^ 2 := by
  rw [norm_sq_sub_norm_exp_sq_eq_integral hB t x]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun s : ℝ ↦ ‖CFC.sqrt B.hermitianPart (NormedSpace.exp (-(s : ℂ) • B) x)‖ ^ 2)
    (a := 0) (b := 1) ht.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp; rw [hcomp]; field_simp [ht.ne']

private lemma sqrt_hermitianPart_taylor_apply (B : H →L[ℂ] H) (m : ℕ) (t u : ℝ) (x : H) :
    CFC.sqrt B.hermitianPart
        ((∑ j ∈ Finset.range (m + 1),
          (((-((t * u : ℝ) : ℂ)) ^ j / (Nat.factorial j : ℂ)) • B ^ j)) x) =
      ∑ j ∈ Finset.range (m + 1), Complex.ofReal ((phiPoly j).eval u) •
        ((t : ℂ) ^ j • CFC.sqrt B.hermitianPart ((B ^ j) x)) := by
  rw [sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, map_smul, smul_smul]; congr 1
  rw [phiPoly_eval]; push_cast
  rw [show -((t : ℂ) * (u : ℂ)) = (-(u : ℂ)) * (t : ℂ) by ring, mul_pow]; ring

omit [CompleteSpace H] in
private lemma opNorm_sq_le_of_unit_le [Nontrivial H] (T : H →L[ℂ] H) {M : ℝ}
    (h : ∀ x : H, ‖x‖ = 1 → ‖T x‖ ^ 2 ≤ M) : ‖T‖ ^ 2 ≤ M := by
  obtain ⟨x₀, hx₀⟩ := exists_unit_vector (H := H)
  have hM : 0 ≤ M := (sq_nonneg _).trans (h x₀ hx₀)
  refine (pow_le_pow_left₀ (norm_nonneg T) (opNorm_le_bound _ (Real.sqrt_nonneg M) fun y ↦ ?_)
    2).trans_eq (Real.sq_sqrt hM)
  by_cases hy : y = 0
  · subst hy; simp
  · set x : H := ((‖y‖⁻¹ : ℝ) : ℂ) • y
    have hTx : ‖T x‖ ≤ √M := Real.le_sqrt_of_sq_le (h x (norm_inv_smul_eq_one hy))
    have hTy : ‖T y‖ = ‖y‖ * ‖T x‖ := by
      rw [show T x = ((‖y‖⁻¹ : ℝ) : ℂ) • T y from T.map_smul _ _, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), ← mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_mul]
    rw [hTy, mul_comm]; exact mul_le_mul_of_nonneg_right hTx (norm_nonneg y)

private lemma norm_taylor_rem_apply_le (B : H →L[ℂ] H) (m : ℕ) {t u : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) (x : H) :
    ‖CFC.sqrt B.hermitianPart ((NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) -
        ∑ j ∈ Finset.range (m + 1),
          (((-((t * u : ℝ) : ℂ)) ^ j / (Nat.factorial j : ℂ)) • B ^ j)) x)‖ ≤
      ‖CFC.sqrt B.hermitianPart‖ *
        (‖B‖ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * Real.exp ‖B‖) * ‖x‖ * t ^ (m + 1) := by
  set R := CFC.sqrt B.hermitianPart
  set P := ∑ j ∈ Finset.range (m + 1),
    (((-((t * u : ℝ) : ℂ)) ^ j / (Nat.factorial j : ℂ)) • B ^ j)
  have htu : |t * u| ≤ t := by
    rw [abs_of_nonneg (mul_nonneg ht0.le hu.1)]; exact mul_le_of_le_one_right ht0.le hu.2
  have htuB : |t * u| * ‖B‖ ≤ ‖B‖ := (mul_le_mul_of_nonneg_right htu (norm_nonneg B)).trans
    ((mul_le_mul_of_nonneg_right ht1 (norm_nonneg B)).trans_eq (one_mul _))
  have hpow : (|t * u| * ‖B‖) ^ (m + 1) ≤ (t * ‖B‖) ^ (m + 1) :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right htu (norm_nonneg B)) _
  have hrem_op : ‖NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) - P‖ ≤
      (t * ‖B‖) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * Real.exp ‖B‖ :=
    (norm_exp_neg_smul_sub_taylor_le B (m + 1) (t * u)).trans
      (mul_le_mul (div_le_div_of_nonneg_right hpow (by positivity))
        (Real.exp_le_exp.mpr htuB) (Real.exp_nonneg _) (by positivity))
  calc ‖R ((NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) - P) x)‖
      ≤ ‖R‖ * ‖(NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) - P) x‖ := R.le_opNorm _
    _ ≤ ‖R‖ * (‖NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) - P‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x) (norm_nonneg R)
    _ ≤ ‖R‖ * (((t * ‖B‖) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * Real.exp ‖B‖) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrem_op (norm_nonneg x))
          (norm_nonneg R)
    _ = ‖R‖ * (‖B‖ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * Real.exp ‖B‖) * ‖x‖ *
          t ^ (m + 1) := by rw [mul_pow]; ring

private lemma continuous_sqrt_exp_neg_mul (B : H →L[ℂ] H) (t : ℝ) (x : H) :
    Continuous fun u : ℝ ↦
      CFC.sqrt B.hermitianPart (NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) x) :=
  (CFC.sqrt B.hermitianPart).continuous.comp
    ((continuous_exp_neg_smul_apply B x).comp (continuous_const.mul continuous_id))

private lemma eventually_lower_bound_norm_exp_sq_quot [Nontrivial H]
    {B : H →L[ℂ] H} {m : ℕ} (hm : B.HasHCIndex m) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, inner01 (psiPoly m) (psiPoly m) * hcLeadingInf B m - δ ≤
      (1 - ‖NormedSpace.exp (-(t : ℂ) • B)‖ ^ 2) / (2 * t ^ (2 * m + 1)) := by
  set R := CFC.sqrt B.hermitianPart
  set ell := inner01 (psiPoly m) (psiPoly m)
  set alpha := hcLeadingInf B m
  have hell_pos : 0 < ell := inner01_psiPoly_pos m
  have halpha_pos : 0 < alpha := hcLeadingInf_pos hm
  set η : ℝ := min (1 / 2) (δ / (4 * ell * alpha))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_bound : η * ell * alpha ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hell_pos.le)
      halpha_pos.le).trans_eq (by field_simp [hell_pos.ne', halpha_pos.ne'])
  set δ₁ : ℝ := δ / (4 * ell)
  have hδ₁_pos : 0 < δ₁ := by positivity
  obtain ⟨ε, hε_pos, hε⟩ := hcLeadingInf_exists_lower hm hδ₁_pos
  set Crem : ℝ := ‖R‖ * (‖B‖ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * Real.exp ‖B‖)
  set γ : ℝ := phiGramLowerConst m
  have hγ_pos : 0 < γ := phiGramLowerConst_pos m
  set T₀ : ℝ := min 1 (min (√(γ * ε / (ell * alpha))) (√(δ * η / (2 * (Crem ^ 2 + 1)))))
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < T₀)] with t ht
  have ht_pos : 0 < t := ht.1
  have ht_le1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
  have ht_sq_gamma : t ^ 2 ≤ γ * ε / (ell * alpha) :=
    (pow_le_pow_left₀ ht_pos.le (ht.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      2).trans_eq (Real.sq_sqrt (by positivity))
  have ht_sq_rem : η⁻¹ * Crem ^ 2 * t ^ 2 < δ / 2 := by
    have h2 : t ^ 2 < δ * η / (2 * (Crem ^ 2 + 1)) := by
      have hsq := sq_lt_sq' ((neg_nonpos.mpr (Real.sqrt_nonneg _)).trans_lt ht_pos)
        (ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      rwa [Real.sq_sqrt (by positivity)] at hsq
    calc η⁻¹ * Crem ^ 2 * t ^ 2 ≤ η⁻¹ * (Crem ^ 2 + 1) * t ^ 2 := by gcongr; linarith
      _ < η⁻¹ * (Crem ^ 2 + 1) * (δ * η / (2 * (Crem ^ 2 + 1))) := by gcongr
      _ = δ / 2 := by field_simp [hη_pos.ne', show Crem ^ 2 + 1 ≠ 0 by positivity]
  have hunit_lower : ∀ x : H, ‖x‖ = 1 → (ell * alpha - δ) * t ^ (2 * m) <
      ∫ u in (0 : ℝ)..1, ‖R (NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) x)‖ ^ 2 := by
    intro x hx
    set P : ℝ → H := fun u ↦ ∑ j ∈ Finset.range (m + 1),
      Complex.ofReal ((phiPoly j).eval u) • ((t : ℂ) ^ j • R ((B ^ j) x))
    set E : ℝ → H := fun u ↦
      R ((NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) - ∑ j ∈ Finset.range (m + 1),
        (((-((t * u : ℝ) : ℂ)) ^ j / (Nat.factorial j : ℂ)) • B ^ j)) x)
    have hP_cont : Continuous P := continuous_sum_range (m + 1) _ fun j ↦
      (Complex.continuous_ofReal.comp (phiPoly j).continuous).smul continuous_const
    have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 - η) * ‖P u‖ ^ 2 - η⁻¹ * (Crem * t ^ (m + 1)) ^ 2 ≤
        ‖R (NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) x)‖ ^ 2 := fun u hu ↦ by
      have hsplit : R (NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) x) = P u + E u := by
        dsimp only [P, E]
        rw [← sqrt_hermitianPart_taylor_apply B m t u x, ← map_add, sub_apply, add_sub_cancel]
      have hE := norm_taylor_rem_apply_le B m ht_pos ht_le1 hu x; rw [hx, mul_one] at hE
      rw [hsplit]
      exact (by gcongr : (1 - η) * ‖P u‖ ^ 2 - η⁻¹ * (Crem * t ^ (m + 1)) ^ 2 ≤
        (1 - η) * ‖P u‖ ^ 2 - η⁻¹ * ‖E u‖ ^ 2).trans (norm_add_sq_ge_one_sub_mul (P u) (E u) hη_pos)
    have hf1 : Continuous fun u : ℝ ↦ (1 - η) * ‖P u‖ ^ 2 :=
      continuous_const.mul (hP_cont.norm.pow 2)
    have hf2 : Continuous fun _ : ℝ ↦ η⁻¹ * (Crem * t ^ (m + 1)) ^ 2 := continuous_const
    have hint_mono :
        ∫ u in (0 : ℝ)..1, ((1 - η) * ‖P u‖ ^ 2 - η⁻¹ * (Crem * t ^ (m + 1)) ^ 2) ≤
          ∫ u in (0 : ℝ)..1, ‖R (NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) x)‖ ^ 2 :=
      intervalIntegral.integral_mono_on zero_le_one
        ((hf1.sub hf2).intervalIntegrable 0 1)
        (((continuous_sqrt_exp_neg_mul B t x).norm.pow 2).intervalIntegrable 0 1) hpoint
    have hint_lhs : ∫ u in (0 : ℝ)..1,
          ((1 - η) * ‖P u‖ ^ 2 - η⁻¹ * (Crem * t ^ (m + 1)) ^ 2) =
        (1 - η) * (∫ u in (0 : ℝ)..1, ‖P u‖ ^ 2) - η⁻¹ * (Crem * t ^ (m + 1)) ^ 2 := by
      rw [intervalIntegral.integral_sub (hf1.intervalIntegrable 0 1) (hf2.intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        one_mul]
    have hP_lower : ell * (alpha - δ₁) * t ^ (2 * m) < ∫ u in (0 : ℝ)..1, ‖P u‖ ^ 2 := by
      set y : ℕ → H := fun j ↦ (t : ℂ) ^ j • R ((B ^ j) x)
      have hy_norm : ∀ j : ℕ, ‖y j‖ ^ 2 = t ^ (2 * j) * ‖R ((B ^ j) x)‖ ^ 2 := fun j ↦ by
        simp only [y, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
          mul_pow, ← pow_mul, mul_comm j 2]
      by_cases hsum : ∑ j ∈ Finset.range m, ‖R ((B ^ j) x)‖ ^ 2 ≤ ε
      · have hlast := integral_norm_sum_phiPoly_sq_ge_last m y; rw [hy_norm m] at hlast
        refine lt_of_lt_of_le ?_ hlast
        calc ell * (alpha - δ₁) * t ^ (2 * m)
            = ell * ((alpha - δ₁) * t ^ (2 * m)) := by ring
          _ < ell * (‖R ((B ^ m) x)‖ ^ 2 * t ^ (2 * m)) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (hε x hx hsum)
                (pow_pos ht_pos (2 * m))) hell_pos
          _ = ell * (t ^ (2 * m) * ‖R ((B ^ m) x)‖ ^ 2) := by ring
      · rw [not_le] at hsum
        have hm_pos : 0 < m := by
          by_contra hm0; rw [not_lt, Nat.le_zero] at hm0; subst hm0; simp at hsum; linarith
        have hall := integral_norm_sum_phiPoly_sq_ge_sum m y
        have hsub : ∑ j ∈ Finset.range m, ‖y j‖ ^ 2 ≤ ∑ j ∈ Finset.range (m + 1), ‖y j‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ m))
            fun _ _ _ ↦ sq_nonneg _
        have hpow_ge : ∀ j ∈ Finset.range m,
            t ^ (2 * (m - 1)) * ‖R ((B ^ j) x)‖ ^ 2 ≤ ‖y j‖ ^ 2 := fun j hj ↦ by
          rw [hy_norm j]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht_pos.le ht_le1
            (Nat.mul_le_mul_left 2 (Nat.le_pred_of_lt (Finset.mem_range.mp hj)))) (sq_nonneg _)
        have hchain : γ * ε * t ^ (2 * (m - 1)) < γ * ∑ j ∈ Finset.range (m + 1), ‖y j‖ ^ 2 := by
          have h1 := mul_lt_mul_of_pos_left hsum (pow_pos ht_pos (2 * (m - 1)))
          have h2 : t ^ (2 * (m - 1)) * ∑ j ∈ Finset.range m, ‖R ((B ^ j) x)‖ ^ 2 ≤
              ∑ j ∈ Finset.range m, ‖y j‖ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpow_ge
          calc γ * ε * t ^ (2 * (m - 1)) = γ * (t ^ (2 * (m - 1)) * ε) := by ring
            _ < γ * ∑ j ∈ Finset.range m, ‖y j‖ ^ 2 :=
                mul_lt_mul_of_pos_left (h1.trans_le h2) hγ_pos
            _ ≤ γ * ∑ j ∈ Finset.range (m + 1), ‖y j‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hsub hγ_pos.le
        have hcomp_t : ell * alpha * t ^ (2 * m) ≤ γ * ε * t ^ (2 * (m - 1)) := by
          have hexp : 2 * m = 2 + 2 * (m - 1) := by omega
          have hmul : ell * alpha * t ^ 2 ≤ γ * ε :=
            (mul_le_mul_of_nonneg_left ht_sq_gamma
              (mul_nonneg hell_pos.le halpha_pos.le)).trans_eq
              (by field_simp [hell_pos.ne', halpha_pos.ne'])
          calc ell * alpha * t ^ (2 * m)
              = (ell * alpha * t ^ 2) * t ^ (2 * (m - 1)) := by rw [hexp, pow_add]; ring
            _ ≤ (γ * ε) * t ^ (2 * (m - 1)) :=
                mul_le_mul_of_nonneg_right hmul (pow_nonneg ht_pos.le _)
        have hlt_alpha := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
          (sub_lt_self alpha hδ₁_pos) hell_pos) (pow_pos ht_pos (2 * m))
        exact (hlt_alpha.trans_le hcomp_t).trans (hchain.trans_le hall)
    have hP_pos := mul_lt_mul_of_pos_left hP_lower (sub_pos.mpr hη_lt1)
    have hrem_pow : (Crem * t ^ (m + 1)) ^ 2 = Crem ^ 2 * t ^ 2 * t ^ (2 * m) := by
      rw [mul_pow, ← pow_mul, show (m + 1) * 2 = 2 + 2 * m by ring, pow_add]; ring
    have hconst_cmp : ell * alpha - δ ≤
        (1 - η) * (ell * (alpha - δ₁)) - η⁻¹ * Crem ^ 2 * t ^ 2 := by
      have h2 : (1 - η) * (ell * δ₁) ≤ ell * δ₁ :=
        mul_le_of_le_one_left (mul_nonneg hell_pos.le hδ₁_pos.le) (by linarith)
      have h3 : ell * δ₁ = δ / 4 := by dsimp only [δ₁]; field_simp [hell_pos.ne']
      linarith
    have hfinal : (ell * alpha - δ) * t ^ (2 * m) <
        (1 - η) * (∫ u in (0 : ℝ)..1, ‖P u‖ ^ 2) - η⁻¹ * (Crem * t ^ (m + 1)) ^ 2 :=
      (mul_le_mul_of_nonneg_right hconst_cmp (pow_nonneg ht_pos.le _)).trans_lt
        (by rw [show ((1 - η) * (ell * (alpha - δ₁)) - η⁻¹ * Crem ^ 2 * t ^ 2) * t ^ (2 * m) =
            (1 - η) * (ell * (alpha - δ₁) * t ^ (2 * m)) -
              η⁻¹ * (Crem * t ^ (m + 1)) ^ 2 by rw [hrem_pow]; ring]; linarith)
    exact hfinal.trans_le (hint_lhs.symm.trans_le hint_mono)
  have hop : ‖NormedSpace.exp (-(t : ℂ) • B)‖ ^ 2 ≤
      1 - 2 * (ell * alpha - δ) * t ^ (2 * m + 1) := by
    refine opNorm_sq_le_of_unit_le _ fun x hx ↦ ?_
    have hid := norm_sq_sub_norm_exp_sq_eq_two_mul_integral_unit hm.hermitianPart_nonneg ht_pos x
    rw [hx, one_pow] at hid
    have h1 := mul_lt_mul_of_pos_left (hunit_lower x hx) (by positivity : (0 : ℝ) < 2 * t)
    have h2 : 2 * t * ((ell * alpha - δ) * t ^ (2 * m)) =
        2 * (ell * alpha - δ) * t ^ (2 * m + 1) := by
      rw [show 2 * m + 1 = 1 + 2 * m by ring, pow_add, pow_one]; ring
    linarith
  rw [le_div_iff₀ (by positivity : 0 < 2 * t ^ (2 * m + 1)),
    show (ell * alpha - δ) * (2 * t ^ (2 * m + 1)) = 2 * (ell * alpha - δ) * t ^ (2 * m + 1) by
      ring]
  linarith

private def hcClow (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (m + 1), |gsD m (m - k)|

private def hcCx (B : H →L[ℂ] H) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, |gsD m (m - (k + 1))| * ‖B‖ ^ (k + 1)

private def hcCtail (B : H →L[ℂ] H) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
    |gsD m (m - k)| * ‖CFC.sqrt B.hermitianPart‖ * ‖B‖ ^ (j + k)

private def hcCrem (B : H →L[ℂ] H) (m : ℕ) : ℝ :=
  ‖CFC.sqrt B.hermitianPart‖ *
    (‖B‖ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * Real.exp ‖B‖) * (1 + hcCx B m)

omit [CompleteSpace H] in
private lemma norm_trialVec_sub_le (B : H →L[ℂ] H) (m : ℕ) {t : ℝ} (ht_pos : 0 < t)
    (ht_le1 : t ≤ 1) {x₀ : H} (hx₀_norm : ‖x₀‖ = 1) :
    ‖(∑ k ∈ Finset.range (m + 1), ((gsD m (m - k) * t ^ k : ℝ) : ℂ) • (B ^ k) x₀) - x₀‖ ≤
      hcCx B m * t := by
  have hrew : (∑ k ∈ Finset.range (m + 1), ((gsD m (m - k) * t ^ k : ℝ) : ℂ) • (B ^ k) x₀) =
      (∑ k ∈ Finset.range m,
        ((gsD m (m - (k + 1)) * t ^ (k + 1) : ℝ) : ℂ) • (B ^ (k + 1)) x₀) + x₀ := by
    simp only [Finset.sum_range_succ', Nat.sub_zero, gsD_self, pow_zero, mul_one,
      Complex.ofReal_one, one_smul, ContinuousLinearMap.one_def, id_apply]
  rw [hrew, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  rw [hcCx, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have ht_pow : t ^ (k + 1) ≤ t := by
    rw [pow_succ']; exact mul_le_of_le_one_right ht_pos.le (pow_le_one₀ ht_pos.le ht_le1)
  calc ‖((gsD m (m - (k + 1)) * t ^ (k + 1) : ℝ) : ℂ) • (B ^ (k + 1)) x₀‖
      = |gsD m (m - (k + 1))| * t ^ (k + 1) * ‖(B ^ (k + 1)) x₀‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (pow_nonneg ht_pos.le _)]
    _ ≤ |gsD m (m - (k + 1))| * t * ‖B‖ ^ (k + 1) := by
        gcongr
        exact ((B ^ (k + 1)).le_opNorm x₀).trans
          (by rw [hx₀_norm, mul_one]; exact norm_pow_le' B (Nat.succ_pos k))
    _ = |gsD m (m - (k + 1))| * ‖B‖ ^ (k + 1) * t := by ring

private lemma integral_upper_poly_xt (B : H →L[ℂ] H) (m : ℕ) {t : ℝ} (ht_pos : 0 < t)
    (ht_le1 : t ≤ 1) (x₀ : H) (hx₀_norm : ‖x₀‖ = 1)
    (hx₀_sum : ∑ j ∈ Finset.range m, ‖CFC.sqrt B.hermitianPart ((B ^ j) x₀)‖ ^ 2 ≤
      (t ^ (m + 1) / (hcClow m + 1)) ^ 2) {η : ℝ} (hη_pos : 0 < η) :
    let xt := ∑ k ∈ Finset.range (m + 1), ((gsD m (m - k) * t ^ k : ℝ) : ℂ) • (B ^ k) x₀
    ∫ u in (0 : ℝ)..1,
        ‖CFC.sqrt B.hermitianPart (NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) xt)‖ ^ 2 ≤
      ((1 + η) * inner01 (psiPoly m) (psiPoly m) * ‖CFC.sqrt B.hermitianPart ((B ^ m) x₀)‖ ^ 2 +
        (1 + η⁻¹) * (hcCrem B m + hcCtail B m + 1) ^ 2 * t ^ 2) * t ^ (2 * m) := by
  set R := CFC.sqrt B.hermitianPart
  set cvec : ℕ → ℝ := fun k ↦ gsD m (m - k)
  set ε : ℝ := (t ^ (m + 1) / (hcClow m + 1)) ^ 2
  set Cerr : ℝ := hcCrem B m + hcCtail B m + 1
  set xt := ∑ k ∈ Finset.range (m + 1), ((cvec k * t ^ k : ℝ) : ℂ) • (B ^ k) x₀
  have hClow_nn : 0 ≤ hcClow m :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hsqrt_eps : √ε = t ^ (m + 1) / (hcClow m + 1) := Real.sqrt_sq (by positivity)
  have hxt_upper : ‖xt‖ ≤ 1 + hcCx B m := by
    have hCx_nn : 0 ≤ hcCx B m :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg B) _)
    have hsub := (norm_trialVec_sub_le B m ht_pos ht_le1 hx₀_norm).trans
      (mul_le_of_le_one_right hCx_nn ht_le1)
    have htri := norm_add_le x₀ (xt - x₀)
    rw [add_sub_cancel, hx₀_norm] at htri; linarith
  have hlow_bound : ∀ r : ℕ, r < m → ‖R ((B ^ r) x₀)‖ ≤ √ε := fun r hr ↦ by
    have hsq : ‖R ((B ^ r) x₀)‖ ^ 2 ≤ ε := (Finset.single_le_sum (f := fun j ↦ ‖R ((B ^ j) x₀)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hr)).trans hx₀_sum
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖R (NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) xt)‖ ≤
        t ^ m * |(psiPoly m).eval u| * ‖R ((B ^ m) x₀)‖ + Cerr * t ^ (m + 1) := by
    intro u hu
    set P_op : H →L[ℂ] H := ∑ j ∈ Finset.range (m + 1),
      (((-((t * u : ℝ) : ℂ)) ^ j / (Nat.factorial j : ℂ)) • B ^ j)
    set rem : H := R ((NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) - P_op) xt)
    have hdecomp : R (NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) xt) = R (P_op xt) + rem := by
      rw [← map_add]; congr 1; rw [sub_apply, add_sub_cancel]
    set Sprod := Finset.range (m + 1) ×ˢ Finset.range (m + 1)
    set F : ℕ × ℕ → H := fun p ↦
      Complex.ofReal ((phiPoly p.1).eval u * cvec p.2 * t ^ (p.1 + p.2)) • R ((B ^ (p.1 + p.2)) x₀)
    have hP_expand : R (P_op xt) =
        ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), F (j, k) := by
      rw [sqrt_hermitianPart_taylor_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [xt, map_sum, map_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (B ^ j) ((B ^ k) x₀) = (B ^ (j + k)) x₀ by
        rw [pow_add, ContinuousLinearMap.mul_def, comp_apply], smul_smul, smul_smul]
      congr 1; simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
    have hsum_eq : (∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), F (j, k)) =
        (∑ p ∈ Sprod.filter (fun p ↦ p.1 + p.2 = m), F p) +
        (∑ p ∈ Sprod.filter (fun p ↦ p.1 + p.2 < m), F p) +
        (∑ p ∈ Sprod.filter (fun p ↦ m < p.1 + p.2), F p) := by
      rw [← Finset.sum_product',
        ← Finset.sum_filter_add_sum_filter_not Sprod (fun p ↦ p.1 + p.2 = m), add_assoc]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not
        (Sprod.filter (fun p ↦ ¬ p.1 + p.2 = m)) (fun p ↦ p.1 + p.2 < m)]
      simp only [Finset.filter_filter]
      congr 1 <;> exact Finset.sum_congr (by ext p; simp; omega) fun _ _ ↦ rfl
    have hdiag : (∑ p ∈ Sprod.filter (fun p ↦ p.1 + p.2 = m), F p) =
        Complex.ofReal (t ^ m * (psiPoly m).eval u) • R ((B ^ m) x₀) := by
      have hfilt : Sprod.filter (fun p ↦ p.1 + p.2 = m) =
          (Finset.range (m + 1)).image (fun j ↦ (j, m - j)) := by
        ext ⟨j, k⟩
        simp only [Sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
        refine ⟨fun ⟨⟨hj, _⟩, hs⟩ ↦ ⟨j, hj, Prod.ext rfl (by omega)⟩, fun ⟨j', hj', hp⟩ ↦ ?_⟩
        rcases Prod.ext_iff.mp hp with ⟨rfl, rfl⟩; exact ⟨⟨hj', by omega⟩, by omega⟩
      rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ congrArg Prod.fst h)]
      have hpoly_m := congrArg (Polynomial.eval u) (psiPoly_eq_sum_gsD_mul_phiPoly m)
      simp_rw [← Polynomial.coe_evalRingHom, map_sum, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_C] at hpoly_m
      have hterm : ∀ j ∈ Finset.range (m + 1), F (j, m - j) =
          Complex.ofReal (t ^ m * (gsD m j * (phiPoly j).eval u)) • R ((B ^ m) x₀) := fun j hj ↦ by
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [F, Nat.add_sub_of_le hj_le, show cvec (m - j) = gsD m j by
          simp [cvec, Nat.sub_sub_self hj_le]]
        congr 1; simp only [Complex.ofReal_mul]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum,
        ← hpoly_m]
    have hphi_le : ∀ j : ℕ, |(phiPoly j).eval u| ≤ 1 := fun j ↦ by
      rw [phiPoly_eval, abs_div, abs_pow, abs_neg, abs_of_nonneg hu.1, Nat.abs_cast]
      exact div_le_one_of_le₀
        ((pow_le_one₀ hu.1 hu.2).trans (by norm_cast; exact Nat.factorial_pos j))
        (Nat.cast_nonneg _)
    have hlt_bound : ‖∑ p ∈ Sprod.filter (fun p ↦ p.1 + p.2 < m), F p‖ ≤ hcClow m * √ε := by
      refine (norm_sum_le _ _).trans ?_
      have hle_each : ∀ p ∈ Sprod.filter (fun p ↦ p.1 + p.2 < m), ‖F p‖ ≤ |cvec p.2| * √ε :=
        fun p hp ↦ by
          have hp' := Finset.mem_filter.mp hp
          have htp : t ^ (p.1 + p.2) ≤ 1 := pow_le_one₀ ht_pos.le ht_le1
          calc ‖F p‖ = |(phiPoly p.1).eval u * cvec p.2 * t ^ (p.1 + p.2)| *
                ‖R ((B ^ (p.1 + p.2)) x₀)‖ := by simp only [F, norm_smul, Complex.norm_real,
                  Real.norm_eq_abs]
            _ ≤ (1 * |cvec p.2| * 1) * √ε := by
                rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le _)]
                gcongr; exacts [hphi_le p.1, hlow_bound (p.1 + p.2) hp'.2]
            _ = |cvec p.2| * √ε := by ring
      calc ∑ p ∈ Sprod.filter (fun p ↦ p.1 + p.2 < m), ‖F p‖
          ≤ ∑ p ∈ Sprod, |cvec p.2| * √ε :=
            (Finset.sum_le_sum hle_each).trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        _ = hcClow m * √ε := by
            dsimp only [Sprod, cvec]
            rw [hcClow, Finset.sum_product]
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
            ring
    have hgt_bound :
        ‖∑ p ∈ Sprod.filter (fun p ↦ m < p.1 + p.2), F p‖ ≤ hcCtail B m * t ^ (m + 1) := by
      refine (norm_sum_le _ _).trans ?_
      have hle_each : ∀ p ∈ Sprod.filter (fun p ↦ m < p.1 + p.2),
          ‖F p‖ ≤ |cvec p.2| * ‖R‖ * ‖B‖ ^ (p.1 + p.2) * t ^ (m + 1) := fun p hp ↦ by
        have hp' := Finset.mem_filter.mp hp
        have hRB : ‖R ((B ^ (p.1 + p.2)) x₀)‖ ≤ ‖R‖ * ‖B‖ ^ (p.1 + p.2) :=
          (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (((B ^ (p.1 + p.2)).le_opNorm x₀).trans
            (by rw [hx₀_norm, mul_one]
                exact norm_pow_le' B (Nat.lt_of_le_of_lt (Nat.zero_le m) hp'.2))) (norm_nonneg R))
        have hcoeff_le : |(phiPoly p.1).eval u * cvec p.2 * t ^ (p.1 + p.2)| ≤
            |cvec p.2| * t ^ (m + 1) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le _)]
          calc |(phiPoly p.1).eval u| * |cvec p.2| * t ^ (p.1 + p.2)
              ≤ 1 * |cvec p.2| * t ^ (p.1 + p.2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hphi_le p.1)
                  (abs_nonneg _)) (pow_nonneg ht_pos.le _)
            _ ≤ |cvec p.2| * t ^ (m + 1) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one ht_pos.le ht_le1 hp'.2) (abs_nonneg _)
        calc ‖F p‖ = |(phiPoly p.1).eval u * cvec p.2 * t ^ (p.1 + p.2)| *
              ‖R ((B ^ (p.1 + p.2)) x₀)‖ := by
              simp only [F, norm_smul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (|cvec p.2| * t ^ (m + 1)) * (‖R‖ * ‖B‖ ^ (p.1 + p.2)) :=
              mul_le_mul hcoeff_le hRB (norm_nonneg _) (by positivity)
          _ = |cvec p.2| * ‖R‖ * ‖B‖ ^ (p.1 + p.2) * t ^ (m + 1) := by ring
      calc ∑ p ∈ Sprod.filter (fun p ↦ m < p.1 + p.2), ‖F p‖
          ≤ ∑ p ∈ Sprod, |cvec p.2| * ‖R‖ * ‖B‖ ^ (p.1 + p.2) * t ^ (m + 1) :=
            (Finset.sum_le_sum hle_each).trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity)
        _ = hcCtail B m * t ^ (m + 1) := by
            dsimp only [Sprod, cvec]; rw [hcCtail, ← Finset.sum_mul, Finset.sum_product]
    have hrem_bound : ‖rem‖ ≤ hcCrem B m * t ^ (m + 1) :=
      (norm_taylor_rem_apply_le B m ht_pos ht_le1 hu xt).trans (by rw [hcCrem]; gcongr)
    have hClow_eps : hcClow m * √ε ≤ t ^ (m + 1) := by
      rw [hsqrt_eps]
      exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by linarith))
    have hdiag_norm : ‖Complex.ofReal (t ^ m * (psiPoly m).eval u) • R ((B ^ m) x₀)‖ =
        t ^ m * |(psiPoly m).eval u| * ‖R ((B ^ m) x₀)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg ht_pos.le m), mul_assoc]
    rw [hdecomp, hP_expand, hsum_eq, hdiag]
    have htri : ‖Complex.ofReal (t ^ m * (psiPoly m).eval u) • R ((B ^ m) x₀) +
          ∑ p ∈ Sprod.filter (fun p ↦ p.1 + p.2 < m), F p +
          ∑ p ∈ Sprod.filter (fun p ↦ m < p.1 + p.2), F p + rem‖ ≤
        ‖Complex.ofReal (t ^ m * (psiPoly m).eval u) • R ((B ^ m) x₀)‖ +
          ‖∑ p ∈ Sprod.filter (fun p ↦ p.1 + p.2 < m), F p‖ +
          ‖∑ p ∈ Sprod.filter (fun p ↦ m < p.1 + p.2), F p‖ + ‖rem‖ := by
      calc _ ≤ ‖Complex.ofReal (t ^ m * (psiPoly m).eval u) • R ((B ^ m) x₀) +
              ∑ p ∈ Sprod.filter (fun p ↦ p.1 + p.2 < m), F p +
              ∑ p ∈ Sprod.filter (fun p ↦ m < p.1 + p.2), F p‖ + ‖rem‖ := norm_add_le _ _
        _ ≤ (‖Complex.ofReal (t ^ m * (psiPoly m).eval u) • R ((B ^ m) x₀) +
              ∑ p ∈ Sprod.filter (fun p ↦ p.1 + p.2 < m), F p‖ +
              ‖∑ p ∈ Sprod.filter (fun p ↦ m < p.1 + p.2), F p‖) + ‖rem‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith [htri, hdiag_norm, hlt_bound, hgt_bound, hrem_bound, hClow_eps]
  have hsq_point : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖R (NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) xt)‖ ^ 2 ≤
        (1 + η) * (t ^ m * |(psiPoly m).eval u| * ‖R ((B ^ m) x₀)‖) ^ 2 +
          (1 + η⁻¹) * (Cerr * t ^ (m + 1)) ^ 2 := fun u hu ↦
    (pow_le_pow_left₀ (norm_nonneg _) (hpoint u hu) 2).trans (add_sq_le_one_add_mul hη_pos)
  have hrhs_cont : Continuous fun u : ℝ ↦
      (1 + η) * (t ^ m * |(psiPoly m).eval u| * ‖R ((B ^ m) x₀)‖) ^ 2 +
        (1 + η⁻¹) * (Cerr * t ^ (m + 1)) ^ 2 :=
    (continuous_const.mul ((continuous_const.mul (psiPoly m).continuous.abs |>.mul
      continuous_const).pow 2)).add continuous_const
  refine (intervalIntegral.integral_mono_on zero_le_one
    (((continuous_sqrt_exp_neg_mul B t xt).norm.pow 2).intervalIntegrable 0 1)
    (hrhs_cont.intervalIntegrable 0 1) hsq_point).trans_eq ?_
  have hconst1 : ∀ u : ℝ, (1 + η) * (t ^ m * |(psiPoly m).eval u| * ‖R ((B ^ m) x₀)‖) ^ 2 =
      ((1 + η) * t ^ (2 * m) * ‖R ((B ^ m) x₀)‖ ^ 2) *
        ((psiPoly m).eval u * (psiPoly m).eval u) := fun u ↦ by
    rw [mul_pow, mul_pow, sq_abs, ← pow_mul, mul_comm m 2]; ring
  simp_rw [hconst1]
  have hf_int : IntervalIntegrable (fun u : ℝ ↦
      ((1 + η) * t ^ (2 * m) * ‖R ((B ^ m) x₀)‖ ^ 2) *
        ((psiPoly m).eval u * (psiPoly m).eval u)) volume 0 1 :=
    (continuous_const.mul ((psiPoly m).continuous.mul
      (psiPoly m).continuous)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hf_int (continuous_const.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    one_mul]
  change ((1 + η) * t ^ (2 * m) * ‖R ((B ^ m) x₀)‖ ^ 2) * inner01 (psiPoly m) (psiPoly m) +
      (1 + η⁻¹) * (Cerr * t ^ (m + 1)) ^ 2 = _
  rw [mul_pow, ← pow_mul, show (m + 1) * 2 = 2 + 2 * m by ring, pow_add]; ring

private lemma eventually_upper_bound_norm_exp_sq_quot [Nontrivial H]
    {B : H →L[ℂ] H} {m : ℕ} (hm : B.HasHCIndex m) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - ‖NormedSpace.exp (-(t : ℂ) • B)‖ ^ 2) / (2 * t ^ (2 * m + 1)) <
      inner01 (psiPoly m) (psiPoly m) * hcLeadingInf B m + δ := by
  set R := CFC.sqrt B.hermitianPart
  set ell := inner01 (psiPoly m) (psiPoly m)
  set alpha := hcLeadingInf B m
  have hell_pos : 0 < ell := inner01_psiPoly_pos m
  have halpha_pos : 0 < alpha := hcLeadingInf_pos hm
  set cvec : ℕ → ℝ := fun k ↦ gsD m (m - k)
  set Cx : ℝ := hcCx B m
  set Cerr : ℝ := hcCrem B m + hcCtail B m + 1
  have hCx_nn : 0 ≤ Cx :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg B) _)
  have hCerr_pos : 0 < Cerr := by
    have hCtail_nn : 0 ≤ hcCtail B m := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg R)) (pow_nonneg (norm_nonneg B) _)
    have hCrem_nn : 0 ≤ hcCrem B m := by
      rw [hcCrem]; exact mul_nonneg (by positivity) (add_nonneg zero_le_one hCx_nn)
    linarith
  set η : ℝ := min (1 / 2) (δ / (8 * ell * alpha))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_bound : η * ell * alpha ≤ δ / 8 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hell_pos.le)
      halpha_pos.le).trans_eq (by field_simp [hell_pos.ne', halpha_pos.ne'])
  set δ₁ : ℝ := δ / (8 * ell)
  have hδ₁_pos : 0 < δ₁ := by positivity
  set S : ℝ := (1 + η) * ell * (alpha + δ₁)
  have hS_lt : S < ell * alpha + (1 / 2 : ℝ) * δ := by
    have h1 : S = ell * alpha + (1 + η) * (ell * δ₁) + η * ell * alpha := by simp only [S]; ring
    have h2 : (1 + η) * (ell * δ₁) ≤ 2 * (ell * δ₁) :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_left (1 / 2 : ℝ) (δ / (8 * ell * alpha))])
        (mul_nonneg hell_pos.le hδ₁_pos.le)
    have h3 : ell * δ₁ = δ / 8 := by dsimp only [δ₁]; field_simp [hell_pos.ne']
    linarith
  set T₁ : ℝ := min 1 (min (1 / (2 * (Cx + 1))) (√(δ / (8 * (1 + η⁻¹) * Cerr ^ 2))))
  set denomMin : ℝ := (ell * alpha + (5 / 8 : ℝ) * δ) / (ell * alpha + (3 / 4 : ℝ) * δ)
  have hdenomMin_lt1 : denomMin < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hdenomMin_pos : 0 < denomMin := by positivity
  set T₂ : ℝ := if Cx = 0 then 1 else (1 - √denomMin) / Cx
  have hT₂_pos : 0 < T₂ := by
    dsimp only [T₂]; split_ifs with hCx0
    · exact zero_lt_one
    · exact div_pos (sub_pos.mpr ((Real.sqrt_lt' (by norm_num)).mpr
        (by simpa using hdenomMin_lt1))) (lt_of_le_of_ne hCx_nn (Ne.symm hCx0))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by positivity : 0 < T₁) hT₂_pos)] with t ht
  have ht_pos : 0 < t := ht.1
  have ht_le1 : t ≤ 1 := ht.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht_Cx : Cx * t < 1 / 2 := by
    have ht1 := ht.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc Cx * t ≤ (Cx + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
      _ < (Cx + 1) * (1 / (2 * (Cx + 1))) := mul_lt_mul_of_pos_left ht1 (by positivity)
      _ = 1 / 2 := by field_simp [show Cx + 1 ≠ 0 by positivity]
  have ht_err : (1 + η⁻¹) * Cerr ^ 2 * t ^ 2 < δ / 8 := by
    have hsq : t ^ 2 < δ / (8 * (1 + η⁻¹) * Cerr ^ 2) := by
      have h := sq_lt_sq' ((neg_nonpos.mpr (Real.sqrt_nonneg _)).trans_lt ht_pos)
        (ht.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      rwa [Real.sq_sqrt (by positivity)] at h
    calc (1 + η⁻¹) * Cerr ^ 2 * t ^ 2 < (1 + η⁻¹) * Cerr ^ 2 * (δ / (8 * (1 + η⁻¹) * Cerr ^ 2)) :=
          mul_lt_mul_of_pos_left hsq (by positivity)
      _ = δ / 8 := by field_simp [show (1 + η⁻¹) ≠ 0 by positivity, hCerr_pos.ne']
  have ht_denom : denomMin < (1 - Cx * t) ^ 2 := by
    by_cases hCx0 : Cx = 0
    · rw [hCx0, zero_mul, sub_zero, one_pow]; exact hdenomMin_lt1
    · have ht2 : t < (1 - √denomMin) / Cx := by
        have h := ht.2.trans_le (min_le_right _ _); simpa [T₂, hCx0] using h
      have hCx_pos : 0 < Cx := lt_of_le_of_ne hCx_nn (Ne.symm hCx0)
      have hlt : Cx * t < 1 - √denomMin :=
        (mul_lt_mul_of_pos_left ht2 hCx_pos).trans_eq (mul_div_cancel₀ _ hCx_pos.ne')
      have hlt_sqrt : √denomMin < 1 - Cx * t := by linarith [hlt]
      have hsq := pow_lt_pow_left₀ hlt_sqrt (Real.sqrt_nonneg denomMin) two_ne_zero
      rwa [Real.sq_sqrt hdenomMin_pos.le] at hsq
  have hClow_nn : 0 ≤ hcClow m :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  obtain ⟨x₀, hx₀_norm, hx₀_sum, hx₀_m⟩ := hcLeadingInf_exists_upper hm
    (ε := (t ^ (m + 1) / (hcClow m + 1)) ^ 2)
    (sq_pos_of_pos (div_pos (pow_pos ht_pos (m + 1)) (by linarith))) hδ₁_pos
  set xt : H := ∑ k ∈ Finset.range (m + 1), ((cvec k * t ^ k : ℝ) : ℂ) • (B ^ k) x₀
  have hxt_lower : 1 - Cx * t ≤ ‖xt‖ := by
    have hdiff := norm_trialVec_sub_le B m ht_pos ht_le1 hx₀_norm
    have htri := norm_add_le xt (x₀ - xt); rw [add_sub_cancel, norm_sub_rev] at htri
    linarith [hx₀_norm]
  have hxt_pos : 0 < ‖xt‖ := by linarith
  have hint_bound : ∫ u in (0 : ℝ)..1, ‖R (NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) xt)‖ ^ 2 ≤
      (S + (1 + η⁻¹) * Cerr ^ 2 * t ^ 2) * t ^ (2 * m) := by
    refine (integral_upper_poly_xt B m ht_pos ht_le1 x₀ hx₀_norm hx₀_sum hη_pos).trans ?_
    have hlt_S : (1 + η) * ell * ‖R ((B ^ m) x₀)‖ ^ 2 ≤ S :=
      mul_le_mul_of_nonneg_left hx₀_m.le (by positivity)
    change ((1 + η) * ell * ‖R ((B ^ m) x₀)‖ ^ 2 + (1 + η⁻¹) * Cerr ^ 2 * t ^ 2) * t ^ (2 * m) ≤ _
    gcongr
  have hnorm_sub : 1 - ‖NormedSpace.exp (-(t : ℂ) • B)‖ ^ 2 ≤
      (‖xt‖ ^ 2 - ‖NormedSpace.exp (-(t : ℂ) • B) xt‖ ^ 2) / ‖xt‖ ^ 2 := by
    set xu : H := ((‖xt‖⁻¹ : ℝ) : ℂ) • xt
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (((NormedSpace.exp (-(t : ℂ) • B)).le_opNorm
      xu).trans_eq (by rw [norm_inv_smul_eq_one (norm_pos_iff.mp hxt_pos), mul_one])) 2
    have hxu_exp : ‖NormedSpace.exp (-(t : ℂ) • B) xu‖ ^ 2 =
        ‖NormedSpace.exp (-(t : ℂ) • B) xt‖ ^ 2 / ‖xt‖ ^ 2 := by
      rw [show NormedSpace.exp (-(t : ℂ) • B) xu = ((‖xt‖⁻¹ : ℝ) : ℂ) •
          NormedSpace.exp (-(t : ℂ) • B) xt from (NormedSpace.exp (-(t : ℂ) • B)).map_smul _ _,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        mul_pow, inv_pow, inv_mul_eq_div]
    rw [hxu_exp] at hsq
    have hdiv : 1 - ‖NormedSpace.exp (-(t : ℂ) • B) xt‖ ^ 2 / ‖xt‖ ^ 2 =
        (‖xt‖ ^ 2 - ‖NormedSpace.exp (-(t : ℂ) • B) xt‖ ^ 2) / ‖xt‖ ^ 2 := by
      field_simp [hxt_pos.ne']
    linarith
  have hid := norm_sq_sub_norm_exp_sq_eq_two_mul_integral_unit hm.hermitianPart_nonneg ht_pos xt
  have hexp : 2 * t ^ (2 * m + 1) = (2 * t) * t ^ (2 * m) := by rw [pow_succ]; ring
  calc (1 - ‖NormedSpace.exp (-(t : ℂ) • B)‖ ^ 2) / (2 * t ^ (2 * m + 1))
      ≤ ((‖xt‖ ^ 2 - ‖NormedSpace.exp (-(t : ℂ) • B) xt‖ ^ 2) / ‖xt‖ ^ 2) /
          (2 * t ^ (2 * m + 1)) := div_le_div_of_nonneg_right hnorm_sub (by positivity)
    _ = (∫ u in (0 : ℝ)..1,
          ‖R (NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) xt)‖ ^ 2) / (‖xt‖ ^ 2 * t ^ (2 * m)) := by
        rw [hid, hexp]
        change (2 * t * ∫ u in (0 : ℝ)..1,
            ‖R (NormedSpace.exp (-((t * u : ℝ) : ℂ) • B) xt)‖ ^ 2) / ‖xt‖ ^ 2 /
            (2 * t * t ^ (2 * m)) = _
        field_simp [hxt_pos.ne', ht_pos.ne', show t ^ (2 * m) ≠ 0 by positivity]
    _ ≤ ((S + (1 + η⁻¹) * Cerr ^ 2 * t ^ 2) * t ^ (2 * m)) / (‖xt‖ ^ 2 * t ^ (2 * m)) :=
        div_le_div_of_nonneg_right hint_bound (by positivity)
    _ = (S + (1 + η⁻¹) * Cerr ^ 2 * t ^ 2) / ‖xt‖ ^ 2 := by
        field_simp [hxt_pos.ne', show t ^ (2 * m) ≠ 0 by positivity]
    _ ≤ (S + (1 + η⁻¹) * Cerr ^ 2 * t ^ 2) / (1 - Cx * t) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_iff.mpr (by linarith))
          (pow_le_pow_left₀ (by linarith) hxt_lower 2)
    _ ≤ (ell * alpha + (5 / 8 : ℝ) * δ) / (1 - Cx * t) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ < (ell * alpha + (5 / 8 : ℝ) * δ) / denomMin :=
        div_lt_div_of_pos_left (by positivity) hdenomMin_pos ht_denom
    _ = ell * alpha + (3 / 4 : ℝ) * δ := by
        dsimp only [denomMin]; field_simp [show ell * alpha + (5 / 8 : ℝ) * δ ≠ 0 by positivity]
    _ < ell * alpha + δ := by linarith

private lemma tendsto_one_sub_norm_exp_sq_div [Nontrivial H]
    {B : H →L[ℂ] H} {m : ℕ} (hm : B.HasHCIndex m) :
    Tendsto (fun t : ℝ ↦ (1 - ‖NormedSpace.exp (-(t : ℂ) • B)‖ ^ 2) / (2 * t ^ (2 * m + 1)))
      (𝓝[>] 0) (𝓝 (inner01 (psiPoly m) (psiPoly m) * hcLeadingInf B m)) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  filter_upwards [eventually_lower_bound_norm_exp_sq_quot hm (half_pos hδ),
    eventually_upper_bound_norm_exp_sq_quot hm (half_pos hδ)] with t hlo hhi
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_norm_exp_neg_smul_nhdsGT [Nontrivial H] (B : H →L[ℂ] H) :
    Tendsto (fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • B)‖) (𝓝[>] 0) (𝓝 1) := by
  let _i : Module ℚ H := Module.compHom H (algebraMap ℚ ℂ)
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  have hcont : Continuous fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • B)‖ :=
    (NormedSpace.exp_continuous.comp ((Complex.continuous_ofReal.neg).smul continuous_const)).norm
  have ht0 : Tendsto (fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • B)‖) (𝓝 0) (𝓝 1) := by
    simpa only [Complex.ofReal_zero, neg_zero, zero_smul, NormedSpace.exp_zero, norm_one] using
      hcont.tendsto 0
  exact ht0.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_norm_exp_div [Nontrivial H]
    {B : H →L[ℂ] H} {m : ℕ} (hm : B.HasHCIndex m) :
    Tendsto (fun t : ℝ ↦ (1 - ‖NormedSpace.exp (-(t : ℂ) • B)‖) / t ^ (2 * m + 1))
      (𝓝[>] 0) (𝓝 (inner01 (psiPoly m) (psiPoly m) * hcLeadingInf B m)) := by
  set L := inner01 (psiPoly m) (psiPoly m) * hcLeadingInf B m
  have hden : Tendsto (fun t : ℝ ↦ 2 / (1 + ‖NormedSpace.exp (-(t : ℂ) • B)‖))
      (𝓝[>] 0) (𝓝 (2 / (1 + 1))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_norm_exp_neg_smul_nhdsGT B))
      (by norm_num)
  have hprod := (tendsto_one_sub_norm_exp_sq_div hm).mul hden
  rw [show L * (2 / (1 + 1)) = L by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hpos1 : 1 + ‖NormedSpace.exp (-(t : ℂ) • B)‖ ≠ 0 := by positivity
  have hpost : t ^ (2 * m + 1) ≠ 0 := by positivity
  rw [show 1 - ‖NormedSpace.exp (-(t : ℂ) • B)‖ ^ 2 =
      (1 - ‖NormedSpace.exp (-(t : ℂ) • B)‖) * (1 + ‖NormedSpace.exp (-(t : ℂ) • B)‖) by ring]
  field_simp

end ShortTimeAsymptoticProof

/-! ### Main short-time asymptotic characterization theorems -/

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Short-time norm asymptotic expansion**: if `B : H →L[ℂ] H` on a nontrivial complex Hilbert
space `H` has finite hypocoercivity index `m`, then there exists `c > 0` such that
`‖exp (-t B)‖ - (1 - c * t ^ (2 * m + 1)) = o(t ^ (2 * m + 1))` as `t → 0⁺`. -/
theorem exists_shortTime_asymptotic_of_hasHCIndex [Nontrivial H]
    {B : H →L[ℂ] H} {m : ℕ} (hm : B.HasHCIndex m) :
    ∃ c : ℝ, 0 < c ∧
      (fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - c * t ^ (2 * m + 1))) =o[𝓝[>] 0]
        (fun t : ℝ ↦ t ^ (2 * m + 1)) := by
  set c : ℝ := inner01 (psiPoly m) (psiPoly m) * hcLeadingInf B m
  refine ⟨c, mul_pos (inner01_psiPoly_pos m) (hcLeadingInf_pos hm), ?_⟩
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) hpow
    exact absurd hpow (pow_pos ht (2 * m + 1)).ne'
  · have hdiv := (tendsto_const_nhds (x := c)).sub (tendsto_one_sub_norm_exp_div hm)
    rw [sub_self] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hpost : t ^ (2 * m + 1) ≠ 0 := (pow_pos ht (2 * m + 1)).ne'
    field_simp; ring

/-- **Short-time characterization of hypocoercivity**: for a bounded operator `B : H →L[ℂ] H` on a
nontrivial complex Hilbert space `H` with `(-B).IsSemiDissipative`, `B` is hypocoercive if and only
if there exist `a > 0` and `c > 0` with `‖exp (-t B)‖ - (1 - c * t ^ a) = o(t ^ a)` as
`t → 0⁺`. -/
theorem isHypocoercive_iff_shortTime_norm_exp_asymptotic [Nontrivial H]
    {B : H →L[ℂ] H} (hB : (-B).IsSemiDissipative) :
    B.IsHypocoercive ↔ ∃ (a c : ℝ), 0 < a ∧ 0 < c ∧
      (fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - c * t ^ a)) =o[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ a) := by
  constructor
  · intro hhyp
    obtain ⟨m, hm⟩ := exists_hasHCIndex_of_isHypocoercive hB hhyp
    obtain ⟨c, hc_pos, ho⟩ := exists_shortTime_asymptotic_of_hasHCIndex hm
    refine ⟨((2 * m + 1 : ℕ) : ℝ), c, Nat.cast_pos.mpr (Nat.succ_pos _), hc_pos, ?_⟩
    refine ho.congr' ?_ ?_ <;>
      · filter_upwards [self_mem_nhdsWithin] with t _; rw [Real.rpow_natCast]
  · rintro ⟨a, c, _, hc_pos, ho⟩
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 < t ∧ ‖‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - c * t ^ a)‖ ≤ c / 2 * ‖t ^ a‖ :=
      Filter.Eventually.and self_mem_nhdsWithin (ho.bound (half_pos hc_pos))
    obtain ⟨t₀, ht₀, hle⟩ := hev.exists
    have hpow_pos : 0 < t₀ ^ a := Real.rpow_pos_of_pos ht₀ a
    rw [Real.norm_of_nonneg hpow_pos.le] at hle
    have hsub := (abs_le.mp (Real.norm_eq_abs _ ▸ hle)).2
    exact isHypocoercive_of_exists_norm_exp_lt_one
      ⟨t₀, ht₀, by linarith [mul_pos (half_pos hc_pos) hpow_pos]⟩

private lemma tendsto_one_sub_norm_exp_div_of_isLittleO (B : H →L[ℂ] H) (c : ℝ)
    (g : ℝ → ℝ) (hg_pos : ∀ t : ℝ, 0 < t → 0 < g t)
    (ho : (fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - c * g t)) =o[𝓝[>] 0] g) :
    Tendsto (fun t : ℝ ↦ (1 - ‖NormedSpace.exp (-(t : ℂ) • B)‖) / g t) (𝓝[>] 0) (𝓝 c) := by
  have hsub := (tendsto_const_nhds (x := c)).sub ho.tendsto_div_nhds_zero
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hp : g t ≠ 0 := (hg_pos t ht).ne'
  field_simp; ring

/-- **Uniqueness of the short-time exponent**: if `‖exp (-t B)‖ - (1 - c * t ^ a) = o(t ^ a)` as
`t → 0⁺` for some `c > 0` and `B` has hypocoercivity index `m`, then `a = 2 * m + 1`. -/
theorem shortTime_exponent_eq_two_mul_hcIndex_add_one [Nontrivial H]
    {B : H →L[ℂ] H} {a c : ℝ} (hc : 0 < c)
    (ho : (fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - c * t ^ a)) =o[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ t ^ a))
    {m : ℕ} (hm : B.HasHCIndex m) :
    a = (2 * m + 1 : ℝ) := by
  obtain ⟨c', hc'_pos, ho'⟩ := exists_shortTime_asymptotic_of_hasHCIndex hm
  have hf1 := tendsto_one_sub_norm_exp_div_of_isLittleO B c (fun t ↦ t ^ a)
    (fun t ht ↦ Real.rpow_pos_of_pos ht a) ho
  have hf2 := tendsto_one_sub_norm_exp_div_of_isLittleO B c' (fun t ↦ t ^ (2 * m + 1))
    (fun t ht ↦ pow_pos ht (2 * m + 1)) ho'
  have hquot : Tendsto (fun t : ℝ ↦ t ^ ((2 * m + 1 : ℝ) - a)) (𝓝[>] 0) (𝓝 (c / c')) := by
    refine (hf1.div hf2 hc'_pos.ne').congr' ?_
    have hne_num : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 - ‖NormedSpace.exp (-(t : ℂ) • B)‖ ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin, hf1.eventually (lt_mem_nhds hc)] with t ht hgt
      have hp : 0 < t ^ a := Real.rpow_pos_of_pos ht a
      intro h0; rw [h0, zero_div] at hgt; exact (lt_asymm hgt) hgt
    filter_upwards [self_mem_nhdsWithin, hne_num] with t (ht : 0 < t) hnum
    have hpa : t ^ a ≠ 0 := (Real.rpow_pos_of_pos ht a).ne'
    have hnat : t ^ (2 * (m : ℝ) + 1) = t ^ (2 * m + 1) := by
      rw [← Real.rpow_natCast t (2 * m + 1)]; push_cast; rfl
    dsimp only [Pi.div_apply]; rw [Real.rpow_sub ht, hnat]; field_simp [hnum, hpa]
  set d : ℝ := (2 * m + 1 : ℝ) - a
  rcases lt_trichotomy d 0 with hd_lt | hd_eq | hd_gt
  · have hpow0 : Tendsto (fun t : ℝ ↦ t ^ (-d)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (neg_pos.mpr hd_lt)
    have hmul := hquot.mul hpow0; rw [mul_zero] at hmul
    have hconst : (fun t : ℝ ↦ t ^ d * t ^ (-d)) =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    exact absurd (tendsto_nhds_unique (hmul.congr' hconst) tendsto_const_nhds) zero_ne_one
  · linarith
  · have hpow0 : Tendsto (fun t : ℝ ↦ t ^ d) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hd_gt
    exact absurd (tendsto_nhds_unique hquot hpow0) (div_pos hc hc'_pos).ne'

end MainTheorems

/-! ### Base and sharpness witnesses -/

section Witnesses

/-- Base witness: on `ℂ`, the identity operator `1 : ℂ →L[ℂ] ℂ` (which has HC-index `0`) satisfies
the explicit short-time norm asymptotic `‖exp (-t • 1)‖ = 1 - t + o(t)` as `t → 0⁺`. -/
theorem shortTime_asymptotic_one :
    (fun t : ℝ ↦
        ‖NormedSpace.exp (-(t : ℂ) • (1 : ℂ →L[ℂ] ℂ))‖ - (1 - 1 * t ^ (2 * 0 + 1))) =o[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ (2 * 0 + 1)) := by
  let _i : Module ℚ ℂ := Module.compHom ℂ (algebraMap ℚ ℂ)
  let +nondep : NormedAlgebra ℚ (ℂ →L[ℂ] ℂ) := .restrictScalars ℚ ℂ _
  have hexp_norm : ∀ t : ℝ, ‖NormedSpace.exp (-(t : ℂ) • (1 : ℂ →L[ℂ] ℂ))‖ = Real.exp (-t) := by
    intro t
    have hsmul : -(t : ℂ) • (1 : ℂ →L[ℂ] ℂ) = algebraMap ℂ (ℂ →L[ℂ] ℂ) (-(t : ℂ)) := by
      rw [Algebra.algebraMap_eq_smul_one]
    rw [hsmul, ← NormedSpace.map_exp (algebraMap ℂ (ℂ →L[ℂ] ℂ))
      (continuous_algebraMap _ _) (-(t : ℂ))]
    have hnorm : ‖algebraMap ℂ (ℂ →L[ℂ] ℂ) (NormedSpace.exp (-(t : ℂ)))‖ =
        ‖NormedSpace.exp (-(t : ℂ))‖ := by
      rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
    rw [hnorm, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  simp_rw [hexp_norm, mul_zero, zero_add, pow_one, one_mul]
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
    simpa only [neg_zero, Real.exp_zero, neg_mul, one_mul] using ((hasDerivAt_neg (0 : ℝ)).exp)
  have h1 := hd.isLittleO
  simp only [neg_zero, Real.exp_zero, smul_eq_mul, mul_neg, mul_one, sub_zero] at h1
  exact (h1.congr' (Eventually.of_forall fun t ↦ by ring)
    (Eventually.of_forall fun _ ↦ rfl)).mono nhdsWithin_le_nhds

/-- Negative sharpness witness: `0 : ℂ →L[ℂ] ℂ` has `-0` semi-dissipative yet satisfies no
`1 - c * t ^ a + o(t ^ a)` short-time contraction asymptotic for any `a, c > 0`. -/
theorem not_exists_shortTime_asymptotic_zero :
    (- (0 : ℂ →L[ℂ] ℂ)).IsSemiDissipative ∧
      ¬ ∃ (a c : ℝ), 0 < a ∧ 0 < c ∧
        (fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • (0 : ℂ →L[ℂ] ℂ))‖ - (1 - c * t ^ a)) =o[𝓝[>] 0]
          (fun t : ℝ ↦ t ^ a) := by
  refine ⟨by rw [neg_zero, isSemiDissipative_iff]; intro x; simp, ?_⟩
  rw [← isHypocoercive_iff_shortTime_norm_exp_asymptotic
    (by rw [neg_zero, isSemiDissipative_iff]; simp)]
  exact not_isHypocoercive_zero

/-- Positive witness for higher HC-index (`m = 1`): the operator `[[1, 1], [-1, 0]]` on
`EuclideanSpace ℂ (Fin 2)` has `HasHCIndex 1` and therefore satisfies a cubic (`t ^ 3`) short-time
norm asymptotic `‖exp (-t B)‖ = 1 - c * t ^ 3 + o(t ^ 3)` with `c > 0`. -/
theorem shortTime_asymptotic_fin2_hcIndex_one :
    ∃ B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      B.HasHCIndex 1 ∧ ∃ c : ℝ, 0 < c ∧
        (fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - c * t ^ 3)) =o[𝓝[>] 0]
          (fun t : ℝ ↦ t ^ 3) := by
  let L : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 + x 1 else -x 0
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_add, smul_eq_mul] }
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := L.toContinuousLinearMap
  have hB0 : ∀ x : EuclideanSpace ℂ (Fin 2), B x 0 = x 0 + x 1 := fun _ ↦ rfl
  have hB1 : ∀ x : EuclideanSpace ℂ (Fin 2), B x 1 = -x 0 := fun _ ↦ rfl
  have hre : ∀ x : EuclideanSpace ℂ (Fin 2), (⟪B x, x⟫_ℂ).re = ‖x 0‖ ^ 2 := fun x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two, hB0, hB1, RCLike.inner_apply, RCLike.inner_apply]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, map_add, map_neg]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hB_semi : (-B).IsSemiDissipative := by
    rw [isSemiDissipative_neg_iff, hermitianPart_nonneg_iff]
    intro x; rw [hre]; exact sq_nonneg _
  have hnot0 : ¬ ∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : _ →L[ℂ] _) ≤ B.hcGram 0 := by
    rintro ⟨κ, hκ_pos, hκ⟩
    rw [hcGram_zero, smul_one_le_iff_of_isSelfAdjoint B.isSelfAdjoint_hermitianPart] at hκ
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have hle := hκ e₁
    simp only [e₁, PiLp.norm_single, norm_one, one_pow, mul_one,
      re_inner_hermitianPart_apply_self, hre] at hle
    have he₁_0 : (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) 0 = 0 := by
      simp
    rw [he₁_0, norm_zero, zero_pow (by norm_num)] at hle; linarith
  have hcoerc1 : ((1 / 3 : ℝ) : ℂ) • (1 : _ →L[ℂ] _) ≤ B.hcGram 1 := by
    rw [smul_one_le_iff_of_isSelfAdjoint (B.isSelfAdjoint_hcGram 1)]
    intro x
    rw [re_inner_hcGram_apply_self, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
      pow_one, one_apply_eq_self, re_inner_hermitianPart_apply_self,
      re_inner_hermitianPart_apply_self, hre, hre, hB0]
    have hnorm : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have htri : ‖x 1‖ ^ 2 ≤ 2 * ‖x 0 + x 1‖ ^ 2 + 2 * ‖x 0‖ ^ 2 := by
      have h1 : x 1 = (x 0 + x 1) - x 0 := by ring
      have h2 := norm_sub_le (x 0 + x 1) (x 0); rw [← h1] at h2
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (‖x 0 + x 1‖ - ‖x 0‖)]
    rw [hnorm]; linarith [sq_nonneg ‖x 0 + x 1‖]
  have hm1 : B.HasHCIndex 1 := by
    rw [hasHCIndex_def]
    refine ⟨hB_semi, ⟨1 / 3, by norm_num, hcoerc1⟩, fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hnot0
  exact ⟨B, hm1, exists_shortTime_asymptotic_of_hasHCIndex hm1⟩

end Witnesses

end ContinuousLinearMap
