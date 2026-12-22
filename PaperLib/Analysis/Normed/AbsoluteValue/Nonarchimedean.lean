module

public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Analysis.AbsoluteValue.Action
public import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
public import TauCeti.RingTheory.Valuation.AbsoluteValue

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.Analysis.AbsoluteValue.Equivalence

/-!
# Concave Real Powers, Nonarchimedean Characterizations, and Valuation Subrings

This module develops the general theory of concave real powers of real-valued absolute values,
characterizations of nonarchimedean absolute values on commutative semirings without nontriviality
restrictions, and the correspondence between nonarchimedean absolute values, `ℝ≥0`-valued
valuations, and integrally closed local valuation subrings.

## Main declarations

* `PaperLib.AbsoluteValue.rpow`: concave power `x ↦ v x ^ t` (`0 < t ≤ 1`) of a real-valued
  absolute value on any semiring, with evaluation, composition, equivalence, nontriviality,
  nonarchimedean, restriction/`LiesOver`, and algebra automorphism action APIs
  (`PaperLib.AbsoluteValue.rpow_def`, `PaperLib.AbsoluteValue.rpow_apply`,
  `PaperLib.AbsoluteValue.rpow_one`, `PaperLib.AbsoluteValue.rpow_rpow`,
  `PaperLib.AbsoluteValue.rpow_eq_nonarchRpow`, `PaperLib.AbsoluteValue.isEquiv_rpow`,
  `PaperLib.AbsoluteValue.isNontrivial_rpow_iff`,
  `PaperLib.AbsoluteValue.isNontrivial_nonarchRpow_iff`,
  `PaperLib.AbsoluteValue.isNonarchimedean_rpow_iff`, `PaperLib.AbsoluteValue.under_rpow`,
  `PaperLib.AbsoluteValue.liesOver_rpow`, `PaperLib.AbsoluteValue.smul_rpow`).
* `PaperLib.AbsoluteValue.exists_absoluteValue_rpow_iff_le_one`,
  `PaperLib.Rat.AbsoluteValue.exists_absoluteValue_real_rpow_iff_le_one`: archimedean power
  dichotomy showing that when `v (1 + 1) = 2` and `0 < t`, `x ↦ v x ^ t` is an absolute value if
  and only if `t ≤ 1`.
* `PaperLib.AbsoluteValue.isNonarchimedean_of_forall_natCast_le_one_commSemiring`,
  `PaperLib.AbsoluteValue.isNonarchimedean_iff_forall_natCast_le_one_commSemiring`,
  `PaperLib.AbsoluteValue.isNonarchimedean_iff_exists_forall_natCast_le`,
  `PaperLib.AbsoluteValue.isNonarchimedean_iff_bddAbove_natCast`,
  `PaperLib.AbsoluteValue.apply_natCast_le_natLog_two_add_one`,
  `PaperLib.AbsoluteValue.isNonarchimedean_of_apply_two_le_one`,
  `PaperLib.AbsoluteValue.isNonarchimedean_iff_apply_two_le_one`,
  `PaperLib.AbsoluteValue.isNonarchimedean_tfae`: Artin's four-way characterization of
  nonarchimedean absolute values on arbitrary commutative semirings via boundedness on `ℕ` or
  `v 2 ≤ 1`.
* `PaperLib.NNReal.coeMonoidWithZeroHom`, `PaperLib.AbsoluteValue.toNNRealValuation`,
  `PaperLib.AbsoluteValue.toAbsoluteValue_toNNRealValuation`,
  `PaperLib.Valuation.toNNRealValuation_toAbsoluteValue`,
  `PaperLib.AbsoluteValue.nonarchimedeanEquivNNRealValuation`: canonical monoid-with-zero coercion
  `ℝ≥0 →*₀ ℝ` and realization of a nonarchimedean real absolute value on a nontrivial ring as a
  zero-reflecting `Valuation R ℝ≥0`, inverse to `TauCeti`'s `Valuation.toAbsoluteValue`.
* `PaperLib.IsNonarchimedean.unitBallSubring`, `PaperLib.IsNonarchimedean.openUnitBallIdeal`,
  `PaperLib.IsNonarchimedean.isUnit_unitBallSubring_iff`,
  `PaperLib.IsNonarchimedean.toValuationSubring`,
  `PaperLib.IsNonarchimedean.isLocalRing_unitBallSubring`,
  `PaperLib.IsNonarchimedean.openUnitBallIdeal_eq_maximalIdeal`,
  `PaperLib.IsNonarchimedean.isMaximal_openUnitBallIdeal`,
  `PaperLib.IsNonarchimedean.isIntegrallyClosed_unitBallSubring`: closed unit-ball subring, open
  unit-ball maximal ideal, unit sphere characterization, and local integrally closed valuation
  subring structure over a field.
* `PaperLib.Rat.AbsoluteValue.not_isNonarchimedean_real`,
  `PaperLib.Rat.AbsoluteValue.isNonarchimedean_padic`,
  `PaperLib.Rat.AbsoluteValue.exists_isNonarchimedean_and_not_isNonarchimedean`,
  `PaperLib.Rat.AbsoluteValue.two_mem_openUnitBallIdeal_padic_two_and_inv_notMem`: concrete
  separation and valuation-subring witnesses on `ℚ`.

## References

* N. Bourbaki, *Commutative Algebra. Chapters 1--7*, Elements of Mathematics, Springer-Verlag,
  Berlin, 1989.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften, Vol. 322,
  Springer-Verlag, Berlin, 1999.
-/

public section

open scoped NNReal

namespace PaperLib

namespace AbsoluteValue

section Semiring

variable {R : Type*} [Semiring R]

/-- The concave real power `x ↦ v x ^ t` (`0 < t ≤ 1`) of a real-valued absolute value `v` on a
semiring `R`, as an absolute value. Subadditivity follows from concavity of `u ↦ u ^ t` on
`[0, ∞)`. -/
noncomputable def rpow (v : AbsoluteValue R ℝ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    AbsoluteValue R ℝ where
  toFun x := v x ^ t
  map_mul' x y := by simp [Real.mul_rpow (v.nonneg x) (v.nonneg y)]
  nonneg' x := Real.rpow_nonneg (v.nonneg x) t
  eq_zero' x := by simp [Real.rpow_eq_zero (v.nonneg x) ht₀.ne']
  add_le' x y :=
    (Real.rpow_le_rpow (v.nonneg _) (v.add_le x y) ht₀.le).trans
      (Real.rpow_add_le_add_rpow (v.nonneg x) (v.nonneg y) ht₀.le ht₁)

/-- Function-coercion definition of `PaperLib.AbsoluteValue.rpow`. -/
theorem rpow_def (v : AbsoluteValue R ℝ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    ⇑(rpow v ht₀ ht₁) = fun x ↦ v x ^ t := by
  rfl

/-- Pointwise evaluation of the concave real power `PaperLib.AbsoluteValue.rpow v ht₀ ht₁`. -/
@[simp, grind =]
theorem rpow_apply (v : AbsoluteValue R ℝ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) (x : R) :
    rpow v ht₀ ht₁ x = v x ^ t := by
  rfl

/-- Raising a real-valued absolute value to exponent `1` recovers the original absolute value. -/
@[simp]
theorem rpow_one (v : AbsoluteValue R ℝ) (ht₀ : 0 < (1 : ℝ)) (ht₁ : (1 : ℝ) ≤ 1) :
    rpow v ht₀ ht₁ = v := by
  ext x
  simp

/-- Iterated concave real powers of a real-valued absolute value multiply their exponents. -/
@[simp]
theorem rpow_rpow (v : AbsoluteValue R ℝ) {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (ht₀ : 0 < t)
    (ht₁ : t ≤ 1) :
    rpow (rpow v hs₀ hs₁) ht₀ ht₁ =
      rpow v (mul_pos hs₀ ht₀) ((mul_le_of_le_one_left ht₀.le hs₁).trans ht₁) := by
  ext x
  simp [Real.rpow_mul (v.nonneg x)]

/-- For a nonarchimedean absolute value `v` and `0 < t ≤ 1`, the concave power `rpow v ht₀ ht₁`
agrees with `v.nonarchRpow hv ht₀`. -/
theorem rpow_eq_nonarchRpow (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v) {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t ≤ 1) : rpow v ht₀ ht₁ = v.nonarchRpow hv ht₀ := by
  ext x
  simp

/-- Every concave real power `rpow v ht₀ ht₁` (`0 < t ≤ 1`) is equivalent to `v`. -/
theorem isEquiv_rpow (v : AbsoluteValue R ℝ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    v.IsEquiv (rpow v ht₀ ht₁) := fun x y ↦ by
  simp [Real.rpow_le_rpow_iff (v.nonneg x) (v.nonneg y) ht₀]

private lemma rpow_eq_one_iff_of_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    a ^ t = 1 ↔ a = 1 := by
  conv_lhs => rw [← Real.one_rpow t]
  exact Real.rpow_left_inj ha.le zero_le_one ht.ne'

/-- Concave real powers preserve nontriviality: `rpow v ht₀ ht₁` is nontrivial if and only if `v`
is nontrivial. -/
@[simp, grind =]
theorem isNontrivial_rpow_iff (v : AbsoluteValue R ℝ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    (rpow v ht₀ ht₁).IsNontrivial ↔ v.IsNontrivial := by
  refine ⟨fun ⟨x, hx₀, hx₁⟩ ↦ ⟨x, hx₀, ?_⟩, fun ⟨x, hx₀, hx₁⟩ ↦ ⟨x, hx₀, ?_⟩⟩
  · rwa [rpow_apply, Ne, rpow_eq_one_iff_of_pos (v.pos hx₀) ht₀] at hx₁
  · rwa [rpow_apply, Ne, rpow_eq_one_iff_of_pos (v.pos hx₀) ht₀]

/-- Positive real powers of nonarchimedean absolute values preserve nontriviality:
`v.nonarchRpow hv ht` is nontrivial if and only if `v` is nontrivial. -/
theorem isNontrivial_nonarchRpow_iff (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v) {t : ℝ}
    (ht : 0 < t) : (v.nonarchRpow hv ht).IsNontrivial ↔ v.IsNontrivial := by
  refine ⟨fun ⟨x, hx₀, hx₁⟩ ↦ ⟨x, hx₀, ?_⟩, fun ⟨x, hx₀, hx₁⟩ ↦ ⟨x, hx₀, ?_⟩⟩
  · rwa [_root_.AbsoluteValue.nonarchRpow_apply, Ne,
      rpow_eq_one_iff_of_pos (v.pos hx₀) ht] at hx₁
  · rwa [_root_.AbsoluteValue.nonarchRpow_apply, Ne, rpow_eq_one_iff_of_pos (v.pos hx₀) ht]

/-- Concave real powers preserve the nonarchimedean property: `rpow v ht₀ ht₁` is nonarchimedean if
and only if `v` is nonarchimedean. -/
@[simp, grind =]
theorem isNonarchimedean_rpow_iff (v : AbsoluteValue R ℝ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    IsNonarchimedean (rpow v ht₀ ht₁) ↔ IsNonarchimedean v := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := h x y
    rw [rpow_apply, rpow_apply, rpow_apply, ← Real.rpow_max (v.nonneg x) (v.nonneg y) ht₀.le]
      at hxy
    exact (Real.rpow_le_rpow_iff (v.nonneg _) (le_max_of_le_left (v.nonneg x)) ht₀).mp hxy
  · rw [rpow_apply, rpow_apply, rpow_apply, ← Real.rpow_max (v.nonneg x) (v.nonneg y) ht₀.le]
    exact Real.rpow_le_rpow (v.nonneg _) (h x y) ht₀.le

/-- Restriction to a faithful base subalgebra commutes with concave real powers of absolute
values. -/
@[simp, grind =]
theorem under_rpow (K : Type*) {L : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    [FaithfulSMul K L] (w : AbsoluteValue L ℝ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    (rpow w ht₀ ht₁).under K = rpow (w.under K) ht₀ ht₁ := by
  ext x
  simp [_root_.AbsoluteValue.under_def]

/-- Concave real powers preserve `LiesOver`: if `w` lies over `u`, then `rpow w ht₀ ht₁` lies over
`rpow u ht₀ ht₁`. -/
theorem liesOver_rpow {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L] [FaithfulSMul K L]
    {w : AbsoluteValue L ℝ} {u : AbsoluteValue K ℝ} [w.LiesOver u] {t : ℝ} (ht₀ : 0 < t)
    (ht₁ : t ≤ 1) : (rpow w ht₀ ht₁).LiesOver (rpow u ht₀ ht₁) := by
  refine ⟨?_⟩
  rw [under_rpow, _root_.AbsoluteValue.LiesOver.under_eq w u]

/-- The algebra automorphism action commutes with concave real powers of absolute values. -/
@[simp, grind =]
theorem smul_rpow {K F : Type*} [CommSemiring K] [Semiring F] [Algebra K F]
    (σ : F ≃ₐ[K] F) (w : AbsoluteValue F ℝ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    σ • rpow w ht₀ ht₁ = rpow (σ • w) ht₀ ht₁ := by
  ext x
  rfl

/-- **Archimedean power dichotomy**: if `v : AbsoluteValue R ℝ` satisfies `v (1 + 1) = 2` and
`0 < t`, then `x ↦ v x ^ t` is an absolute value on `R` if and only if `t ≤ 1`. -/
theorem exists_absoluteValue_rpow_iff_le_one {v : AbsoluteValue R ℝ} (hv2 : v (1 + 1) = 2)
    {t : ℝ} (ht : 0 < t) : (∃ w : AbsoluteValue R ℝ, ∀ x : R, w x = v x ^ t) ↔ t ≤ 1 := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ht₁ ↦ ⟨rpow v ht ht₁, rpow_apply v ht ht₁⟩⟩
  have hR : Nontrivial R :=
    ⟨1, 0, fun h10 ↦ by
      have h0 : v (1 + 1) = 0 := by rw [h10, add_zero, v.map_zero]
      linarith⟩
  have hadd := w.add_le 1 1
  rw [hw (1 + 1), hw 1, hv2, v.map_one, Real.one_rpow] at hadd
  have h2 : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    linarith
  exact (Real.rpow_le_rpow_left_iff one_lt_two).mp h2

/-- Binary-expansion logarithmic bound on natural casts: for any absolute value `v` on a semiring
`R` satisfying `v 2 ≤ 1` and every `k : ℕ`, `v k ≤ Nat.log 2 k + 1`. -/
theorem apply_natCast_le_natLog_two_add_one {v : AbsoluteValue R ℝ} (h2 : v 2 ≤ 1) (k : ℕ) :
    v k ≤ (Nat.log 2 k : ℝ) + 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (k : R) 0, v.map_zero]
    positivity
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k 2 with hk | hk
    · interval_cases k
      · simp
      · simp
    · have hdiv_lt : k / 2 < k := Nat.div_lt_self (by omega) one_lt_two
      have hmod_le : v ((k % 2 : ℕ) : R) ≤ 1 := by
        have hmod : k % 2 < 2 := Nat.mod_lt k two_pos
        interval_cases (k % 2)
        · simp
        · simp
      have hk_eq : (k : R) = 2 * ((k / 2 : ℕ) : R) + ((k % 2 : ℕ) : R) := by
        conv_lhs => rw [← Nat.div_add_mod k 2]
        push_cast
        rfl
      rw [hk_eq, Nat.log_of_one_lt_of_le one_lt_two hk, Nat.cast_add, Nat.cast_one]
      calc
        v (2 * ((k / 2 : ℕ) : R) + ((k % 2 : ℕ) : R))
          ≤ v 2 * v ((k / 2 : ℕ) : R) + v ((k % 2 : ℕ) : R) := by
            rw [← v.map_mul]
            exact v.add_le _ _
        _ ≤ 1 * ((Nat.log 2 (k / 2) : ℝ) + 1) + 1 := by
            gcongr
            exact ih (k / 2) hdiv_lt
        _ = (Nat.log 2 (k / 2) : ℝ) + 1 + 1 := by ring

end Semiring

end AbsoluteValue

namespace Rat.AbsoluteValue

/-- On `ℚ`, for `0 < t`, `x ↦ |x| ^ t` defines an absolute value if and only if `t ≤ 1`. -/
theorem exists_absoluteValue_real_rpow_iff_le_one {t : ℝ} (ht : 0 < t) :
    (∃ w : AbsoluteValue ℚ ℝ, ∀ x : ℚ, w x = _root_.Rat.AbsoluteValue.real x ^ t) ↔ t ≤ 1 :=
  AbsoluteValue.exists_absoluteValue_rpow_iff_le_one
    (by norm_num [_root_.Rat.AbsoluteValue.real_eq_abs]) ht

end Rat.AbsoluteValue

namespace AbsoluteValue

section CommSemiring

variable {R : Type*} [CommSemiring R] {v : AbsoluteValue R ℝ}

private lemma le_one_of_pow_le_mul_nat {a C : ℝ} (hC : 0 < C)
    (h : ∀ m : ℕ, 1 ≤ m → a ^ m ≤ C * m) : a ≤ 1 := by
  by_contra! ha
  set δ : ℝ := a - 1
  have hδ : 0 < δ := sub_pos.mpr ha
  let m : ℕ := ⌊(2 * C / δ ^ 2 : ℝ)⌋₊ + 1
  have hm_pos : 1 ≤ 2 * m := by omega
  have hm_gt : 2 * C / δ ^ 2 < (m : ℝ) := by
    dsimp [m]
    push_cast
    exact Nat.lt_floor_add_one (2 * C / δ ^ 2)
  have hmul : 2 * C < (m : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hm_gt
  have _hm_real_pos : (0 : ℝ) < m := by positivity
  have hquad : C * ((2 * m : ℕ) : ℝ) < ((m : ℝ) * δ) ^ 2 := by
    push_cast
    nlinarith
  have hbern : 1 + (m : ℝ) * δ ≤ (1 + δ) ^ m :=
    one_add_mul_le_pow (by linarith) m
  have hsq : ((m : ℝ) * δ) ^ 2 < a ^ (2 * m) := by
    have h1 : ((m : ℝ) * δ) ^ 2 < (1 + (m : ℝ) * δ) ^ 2 := by nlinarith
    have h2 : (1 + (m : ℝ) * δ) ^ 2 ≤ ((1 + δ) ^ m) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbern 2
    have ha_eq : 1 + δ = a := add_sub_cancel 1 a
    rw [ha_eq, ← pow_mul, mul_comm m 2] at h2
    exact h1.trans_le h2
  exact (hsq.trans_le (h (2 * m) hm_pos)).not_gt hquad

/-- On any commutative semiring `R`, an absolute value `v : AbsoluteValue R ℝ` satisfying
`v n ≤ 1` for all `n : ℕ` is nonarchimedean. -/
theorem isNonarchimedean_of_forall_natCast_le_one_commSemiring (h : ∀ n : ℕ, v n ≤ 1) :
    IsNonarchimedean v := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro x y
    rw [Subsingleton.elim (x + y) x]
    exact le_max_left _ _
  intro x y
  set M : ℝ := max (v x) (v y)
  have hM_nonneg : 0 ≤ M := le_max_of_le_left (v.nonneg x)
  rcases hM_nonneg.eq_or_lt with hM0 | hM_pos
  · have hx0 : v x = 0 := le_antisymm ((le_max_left _ _).trans hM0.symm.le) (v.nonneg x)
    have hy0 : v y = 0 := le_antisymm ((le_max_right _ _).trans hM0.symm.le) (v.nonneg y)
    rw [v.eq_zero.mp hx0, v.eq_zero.mp hy0, add_zero, v.map_zero]
    exact hM_nonneg
  have hpow : ∀ m : ℕ, 1 ≤ m → (v (x + y) / M) ^ m ≤ 2 * m := by
    intro m hm
    rw [div_pow, div_le_iff₀ (pow_pos hM_pos m), ← v.map_pow, add_pow]
    calc
      v (∑ k ∈ Finset.range (m + 1), x ^ k * y ^ (m - k) * (m.choose k : R))
        ≤ ∑ k ∈ Finset.range (m + 1), v (x ^ k * y ^ (m - k) * (m.choose k : R)) :=
          v.sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (m + 1), (fun _ ↦ M ^ m) k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_range_succ_iff] at hk
          rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow]
          calc
            v x ^ k * v y ^ (m - k) * v (m.choose k)
              ≤ M ^ k * M ^ (m - k) * 1 := by
                gcongr
                · exact le_max_left _ _
                · exact le_max_right _ _
                · exact h (m.choose k)
            _ = M ^ m := by rw [mul_one, ← pow_add, Nat.add_sub_of_le hk]
      _ = ((m : ℝ) + 1) * M ^ m := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (m : ℝ) * M ^ m := by
          gcongr
          have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
          linarith
  exact (div_le_one hM_pos).mp (le_one_of_pow_le_mul_nat two_pos hpow)

/-- On any commutative semiring `R`, an absolute value `v : AbsoluteValue R ℝ` is nonarchimedean if
and only if `v n ≤ 1` for all `n : ℕ`. -/
theorem isNonarchimedean_iff_forall_natCast_le_one_commSemiring :
    IsNonarchimedean v ↔ ∀ n : ℕ, v n ≤ 1 := by
  refine ⟨fun hv n ↦ ?_, isNonarchimedean_of_forall_natCast_le_one_commSemiring⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (n : R) 0, v.map_zero]
    exact zero_le_one
  · exact hv.apply_natCast_le_one (by simp) v.map_one

/-- On any commutative semiring `R`, an absolute value `v : AbsoluteValue R ℝ` is nonarchimedean if
and only if it is uniformly bounded on natural-number casts. -/
theorem isNonarchimedean_iff_exists_forall_natCast_le :
    IsNonarchimedean v ↔ ∃ C : ℝ, ∀ n : ℕ, v n ≤ C := by
  rw [isNonarchimedean_iff_forall_natCast_le_one_commSemiring]
  refine ⟨fun h ↦ ⟨1, h⟩, fun ⟨C, hC⟩ n ↦ ?_⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (n : R) 0, v.map_zero]
    exact zero_le_one
  refine le_one_of_pow_le_mul_nat (C := max C 1) (lt_max_of_lt_right one_pos) fun m hm ↦ ?_
  have hmax_nonneg : (0 : ℝ) ≤ max C 1 := le_max_of_le_right zero_le_one
  calc
    v n ^ m = v ((n ^ m : ℕ) : R) := by rw [Nat.cast_pow, v.map_pow]
    _ ≤ C := hC (n ^ m)
    _ ≤ max C 1 * 1 := by simp
    _ ≤ max C 1 * m := mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hm) hmax_nonneg

/-- On any commutative semiring `R`, an absolute value `v : AbsoluteValue R ℝ` is nonarchimedean if
and only if the range `Set.range (fun n : ℕ ↦ v n)` is bounded above. -/
theorem isNonarchimedean_iff_bddAbove_natCast :
    IsNonarchimedean v ↔ BddAbove (Set.range fun n : ℕ ↦ v n) := by
  rw [isNonarchimedean_iff_exists_forall_natCast_le, bddAbove_def]
  simp

/-- On any commutative semiring `R`, an absolute value `v : AbsoluteValue R ℝ` satisfying
`v 2 ≤ 1` is nonarchimedean. -/
theorem isNonarchimedean_of_apply_two_le_one (h2 : v 2 ≤ 1) : IsNonarchimedean v := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro x y
    rw [Subsingleton.elim (x + y) x]
    exact le_max_left _ _
  refine isNonarchimedean_of_forall_natCast_le_one_commSemiring fun n ↦ ?_
  rcases lt_or_ge n 2 with hn | _hn
  · interval_cases n
    · simp
    · simp
  set L : ℕ := Nat.log 2 n + 1
  refine le_one_of_pow_le_mul_nat (C := (L : ℝ) + 1) (by positivity) fun m hm ↦ ?_
  have hn_le : n ≤ 2 ^ L := (Nat.lt_pow_succ_log_self one_lt_two n).le
  have hpow_le : n ^ m ≤ 2 ^ (L * m) :=
    (Nat.pow_le_pow_left hn_le m).trans_eq (pow_mul 2 L m).symm
  have hlog_le : Nat.log 2 (n ^ m) ≤ L * m := by
    calc
      Nat.log 2 (n ^ m) ≤ Nat.log 2 (2 ^ (L * m)) := Nat.log_mono_right hpow_le
      _ = L * m := Nat.log_pow one_lt_two (L * m)
  calc
    v n ^ m = v ((n ^ m : ℕ) : R) := by rw [Nat.cast_pow, v.map_pow]
    _ ≤ (Nat.log 2 (n ^ m) : ℝ) + 1 := apply_natCast_le_natLog_two_add_one (by simpa using h2) _
    _ ≤ ((L * m : ℕ) : ℝ) + 1 := by gcongr
    _ ≤ ((L : ℝ) + 1) * m := by
      push_cast
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      linarith

/-- On any commutative semiring `R`, an absolute value `v : AbsoluteValue R ℝ` is nonarchimedean if
and only if `v 2 ≤ 1`. -/
theorem isNonarchimedean_iff_apply_two_le_one : IsNonarchimedean v ↔ v 2 ≤ 1 :=
  ⟨fun hv ↦ by simpa using isNonarchimedean_iff_forall_natCast_le_one_commSemiring.mp hv 2,
    isNonarchimedean_of_apply_two_le_one⟩

/-- **Artin's ultrametric characterization**: on any commutative semiring `R`, an absolute value
`v : AbsoluteValue R ℝ` is nonarchimedean, bounded by `1` on `ℕ`, uniformly bounded on `ℕ`,
bounded above on `Set.range (fun n : ℕ ↦ v n)`, or satisfies `v 2 ≤ 1` simultaneously. -/
theorem isNonarchimedean_tfae (v : AbsoluteValue R ℝ) :
    List.TFAE
      [IsNonarchimedean v,
       ∀ n : ℕ, v n ≤ 1,
       ∃ C : ℝ, ∀ n : ℕ, v n ≤ C,
       BddAbove (Set.range fun n : ℕ ↦ v n),
       v 2 ≤ 1] := by
  tfae_have 1 ↔ 2 := isNonarchimedean_iff_forall_natCast_le_one_commSemiring
  tfae_have 1 ↔ 3 := isNonarchimedean_iff_exists_forall_natCast_le
  tfae_have 1 ↔ 4 := isNonarchimedean_iff_bddAbove_natCast
  tfae_have 1 ↔ 5 := isNonarchimedean_iff_apply_two_le_one
  tfae_finish

end CommSemiring

end AbsoluteValue

namespace NNReal

/-- The canonical coercion `ℝ≥0 → ℝ` viewed as a monoid-with-zero homomorphism. -/
def coeMonoidWithZeroHom : ℝ≥0 →*₀ ℝ :=
  _root_.NNReal.toRealHom.toMonoidWithZeroHom

/-- Function-coercion definition of `PaperLib.NNReal.coeMonoidWithZeroHom`. -/
theorem coeMonoidWithZeroHom_def : ⇑coeMonoidWithZeroHom = _root_.NNReal.toReal := by
  rfl

/-- Pointwise evaluation of `PaperLib.NNReal.coeMonoidWithZeroHom`. -/
@[simp, grind =]
theorem coeMonoidWithZeroHom_apply (x : ℝ≥0) : coeMonoidWithZeroHom x = (x : ℝ) := by
  rfl

/-- Monotonicity of `PaperLib.NNReal.coeMonoidWithZeroHom`. -/
theorem coeMonoidWithZeroHom_mono : Monotone coeMonoidWithZeroHom :=
  fun _ _ h ↦ _root_.NNReal.coe_le_coe.mpr h

/-- Zero-reflection of `PaperLib.NNReal.coeMonoidWithZeroHom`. -/
theorem coeMonoidWithZeroHom_eq_zero {x : ℝ≥0} : coeMonoidWithZeroHom x = 0 ↔ x = 0 := by
  simp

end NNReal

namespace AbsoluteValue

section ToValuation

variable {R : Type*} [Ring R] [Nontrivial R]

theorem toValuation_apply_eq_zero (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v)
    {x : R} : _root_.AbsoluteValue.toValuation hv x = 0 ↔ x = 0 := by
  rw [← _root_.NNReal.coe_inj, _root_.AbsoluteValue.coe_toValuation_apply, _root_.NNReal.coe_zero,
    v.eq_zero]

/-- Composing `AbsoluteValue.toValuation` with `Valuation.toAbsoluteValue` along
`PaperLib.NNReal.coeMonoidWithZeroHom` recovers the original absolute value. -/
@[simp]
theorem toAbsoluteValue_toValuation (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v) :
    (_root_.AbsoluteValue.toValuation hv).toAbsoluteValue NNReal.coeMonoidWithZeroHom
      NNReal.coeMonoidWithZeroHom_mono (fun _ ↦ NNReal.coeMonoidWithZeroHom_eq_zero)
      (fun _ ↦ toValuation_apply_eq_zero v hv) = v := by
  ext x
  simp [Valuation.toAbsoluteValue_apply, _root_.AbsoluteValue.coe_toValuation_apply]

end ToValuation

end AbsoluteValue

namespace Valuation

section ToAbsoluteValue

variable {R : Type*} [Ring R] [Nontrivial R]

/-- Converting a zero-reflecting `ℝ≥0`-valued valuation to a real absolute value via
`Valuation.toAbsoluteValue` along `PaperLib.NNReal.coeMonoidWithZeroHom` and back via
`AbsoluteValue.toValuation` recovers the valuation. -/
@[simp]
theorem toValuation_toAbsoluteValue (w : Valuation R ℝ≥0)
    (hw_zero : ∀ x, w x = 0 ↔ x = 0) :
    _root_.AbsoluteValue.toValuation
      (w.isNonarchimedean_toAbsoluteValue NNReal.coeMonoidWithZeroHom
        NNReal.coeMonoidWithZeroHom_mono (fun _ ↦ NNReal.coeMonoidWithZeroHom_eq_zero)
        hw_zero) = w := by
  ext x : 2
  simp [Valuation.toAbsoluteValue_apply]

end ToAbsoluteValue

end Valuation

namespace AbsoluteValue

section ToValuation

variable {R : Type*} [Ring R] [Nontrivial R]

/-- Explicit equivalence between nonarchimedean real-valued absolute values on a nontrivial ring `R`
and zero-reflecting `ℝ≥0`-valued valuations on `R`. -/
noncomputable def nonarchimedeanEquivNNRealValuation :
    {v : AbsoluteValue R ℝ // IsNonarchimedean v} ≃
      {w : Valuation R ℝ≥0 // ∀ x, w x = 0 ↔ x = 0} where
  toFun v := ⟨_root_.AbsoluteValue.toValuation v.property,
    fun _ ↦ toValuation_apply_eq_zero v.val v.property⟩
  invFun w :=
    ⟨w.val.toAbsoluteValue NNReal.coeMonoidWithZeroHom NNReal.coeMonoidWithZeroHom_mono
        (fun _ ↦ NNReal.coeMonoidWithZeroHom_eq_zero) w.property,
      w.val.isNonarchimedean_toAbsoluteValue NNReal.coeMonoidWithZeroHom
        NNReal.coeMonoidWithZeroHom_mono (fun _ ↦ NNReal.coeMonoidWithZeroHom_eq_zero) w.property⟩
  left_inv v := Subtype.ext (toAbsoluteValue_toValuation v.val v.property)
  right_inv w := Subtype.ext (Valuation.toValuation_toAbsoluteValue w.val w.property)

/-- Underlying `ℝ≥0`-valued valuation of
`PaperLib.AbsoluteValue.nonarchimedeanEquivNNRealValuation v`. -/
@[simp, grind =]
theorem coe_nonarchimedeanEquivNNRealValuation_apply
    (v : {v : AbsoluteValue R ℝ // IsNonarchimedean v}) :
    (nonarchimedeanEquivNNRealValuation v : Valuation R ℝ≥0) =
      _root_.AbsoluteValue.toValuation v.property := by
  rfl

/-- Underlying real-valued absolute value of
`PaperLib.AbsoluteValue.nonarchimedeanEquivNNRealValuation.symm w`. -/
@[simp, grind =]
theorem coe_nonarchimedeanEquivNNRealValuation_symm_apply
    (w : {w : Valuation R ℝ≥0 // ∀ x, w x = 0 ↔ x = 0}) :
    (nonarchimedeanEquivNNRealValuation.symm w : AbsoluteValue R ℝ) =
      w.val.toAbsoluteValue NNReal.coeMonoidWithZeroHom NNReal.coeMonoidWithZeroHom_mono
        (fun _ ↦ NNReal.coeMonoidWithZeroHom_eq_zero) w.property := by
  rfl

end ToValuation

end AbsoluteValue

namespace IsNonarchimedean

section Ring

variable {R : Type*} [Ring R] {v : AbsoluteValue R ℝ}

/-- The closed unit-ball subring `{x : R | v x ≤ 1}` of a nonarchimedean absolute value `v` on a
ring `R`. -/
def unitBallSubring (hv : IsNonarchimedean v) : Subring R where
  carrier := {x : R | v x ≤ 1}
  mul_mem' {a b} ha hb := by
    change v (a * b) ≤ 1
    rw [v.map_mul]
    exact (mul_le_of_le_one_left (v.nonneg b) ha).trans hb
  one_mem' := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · rw [Set.mem_ofPred_eq, Subsingleton.elim (1 : R) 0, v.map_zero]
      exact zero_le_one
    · exact v.map_one.le
  add_mem' {a b} ha hb := (hv a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [v.map_neg] using ha

/-- Carrier-set definition of `PaperLib.IsNonarchimedean.unitBallSubring`. -/
theorem unitBallSubring_def (hv : IsNonarchimedean v) :
    (unitBallSubring hv : Set R) = {x : R | v x ≤ 1} := by
  rfl

/-- Membership characterization for `PaperLib.IsNonarchimedean.unitBallSubring`:
`x ∈ unitBallSubring hv` if and only if `v x ≤ 1`. -/
@[simp, grind =]
theorem mem_unitBallSubring_iff (hv : IsNonarchimedean v) {x : R} :
    x ∈ unitBallSubring hv ↔ v x ≤ 1 :=
  Iff.rfl

end Ring

section CommRing

variable {R : Type*} [CommRing R] {v : AbsoluteValue R ℝ}

/-- The open unit-ball ideal `{x : unitBallSubring hv | v x < 1}` inside the unit-ball subring of
a nonarchimedean absolute value `v` on a commutative ring `R`. -/
def openUnitBallIdeal (hv : IsNonarchimedean v) : Ideal (unitBallSubring hv) where
  carrier := {x : unitBallSubring hv | v (x : R) < 1}
  add_mem' {a b} ha hb := (hv (a : R) (b : R)).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    change v ((c : R) * (x : R)) < 1
    rw [v.map_mul]
    calc
      v (c : R) * v (x : R) ≤ 1 * v (x : R) := mul_le_mul_of_nonneg_right c.property (v.nonneg _)
      _ < 1 := by simpa using hx

/-- Carrier-set definition of `PaperLib.IsNonarchimedean.openUnitBallIdeal`. -/
theorem openUnitBallIdeal_def (hv : IsNonarchimedean v) :
    (openUnitBallIdeal hv : Set (unitBallSubring hv)) =
      {x : unitBallSubring hv | v (x : R) < 1} := by
  rfl

/-- Membership characterization for `PaperLib.IsNonarchimedean.openUnitBallIdeal`:
`x ∈ openUnitBallIdeal hv` if and only if `v x < 1`. -/
@[simp, grind =]
theorem mem_openUnitBallIdeal_iff (hv : IsNonarchimedean v) {x : unitBallSubring hv} :
    x ∈ openUnitBallIdeal hv ↔ v (x : R) < 1 :=
  Iff.rfl

end CommRing

section Field

variable {F : Type*} [Field F] {v : AbsoluteValue F ℝ}

/-- Over a field `F`, an element of `unitBallSubring hv` is a unit in `unitBallSubring hv` if and
only if it lies on the unit sphere `v x = 1`. -/
@[simp, grind =]
theorem isUnit_unitBallSubring_iff (hv : IsNonarchimedean v) {x : unitBallSubring hv} :
    IsUnit x ↔ v (x : F) = 1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hx
    have hmul :
        v ((u : unitBallSubring hv) : F) *
          v (((u⁻¹ : (unitBallSubring hv)ˣ) : unitBallSubring hv) : F) = 1 := by
      rw [← v.map_mul, ← Subring.coe_mul, Units.mul_inv, OneMemClass.coe_one, v.map_one]
    have hle1 : v ((u : unitBallSubring hv) : F) ≤ 1 := (u : unitBallSubring hv).property
    have hle2 : v (((u⁻¹ : (unitBallSubring hv)ˣ) : unitBallSubring hv) : F) ≤ 1 :=
      ((u⁻¹ : (unitBallSubring hv)ˣ) : unitBallSubring hv).property
    refine le_antisymm hle1 ?_
    calc
      1 = v ((u : unitBallSubring hv) : F) *
          v (((u⁻¹ : (unitBallSubring hv)ˣ) : unitBallSubring hv) : F) := hmul.symm
      _ ≤ v ((u : unitBallSubring hv) : F) * 1 := mul_le_mul_of_nonneg_left hle2 (v.nonneg _)
      _ = v ((u : unitBallSubring hv) : F) := mul_one _
  · have hx0 : (x : F) ≠ 0 := by
      rintro h0
      rw [h0, v.map_zero] at hx
      exact zero_ne_one hx
    have hinv : (x : F)⁻¹ ∈ unitBallSubring hv := by
      rw [mem_unitBallSubring_iff hv, map_inv₀, hx, inv_one]
    refine IsUnit.of_mul_eq_one (⟨(x : F)⁻¹, hinv⟩ : unitBallSubring hv) ?_
    ext
    exact mul_inv_cancel₀ hx0

/-- The valuation subring `{x : F | v x ≤ 1}` of a field `F` determined by a nonarchimedean
absolute value `v`. -/
def toValuationSubring (hv : IsNonarchimedean v) : ValuationSubring F where
  toSubring := unitBallSubring hv
  mem_or_inv_mem' x := by
    by_cases hx : v x ≤ 1
    · exact Or.inl hx
    · right
      replace hx : 1 < v x := not_le.mp hx
      change v x⁻¹ ≤ 1
      rw [map_inv₀]
      exact (inv_lt_one_of_one_lt₀ hx).le

/-- Carrier-set definition of `PaperLib.IsNonarchimedean.toValuationSubring`. -/
theorem toValuationSubring_def (hv : IsNonarchimedean v) :
    (toValuationSubring hv : Set F) = {x : F | v x ≤ 1} := by
  rfl

/-- Membership characterization for `PaperLib.IsNonarchimedean.toValuationSubring`:
`x ∈ toValuationSubring hv` if and only if `v x ≤ 1`. -/
@[simp, grind =]
theorem mem_toValuationSubring_iff (hv : IsNonarchimedean v) {x : F} :
    x ∈ toValuationSubring hv ↔ v x ≤ 1 :=
  Iff.rfl

/-- The underlying subring of `toValuationSubring hv` is `unitBallSubring hv`. -/
@[simp]
theorem toValuationSubring_toSubring (hv : IsNonarchimedean v) :
    (toValuationSubring hv).toSubring = unitBallSubring hv := by
  rfl

/-- Over a field `F`, the closed unit-ball subring `unitBallSubring hv` is a local ring. -/
instance isLocalRing_unitBallSubring (hv : IsNonarchimedean v) :
    IsLocalRing (unitBallSubring hv) :=
  inferInstanceAs (IsLocalRing (toValuationSubring hv))

/-- Over a field `F`, the open unit-ball ideal `openUnitBallIdeal hv` coincides with the unique
maximal ideal of the local ring `unitBallSubring hv`. -/
theorem openUnitBallIdeal_eq_maximalIdeal (hv : IsNonarchimedean v) :
    openUnitBallIdeal hv = IsLocalRing.maximalIdeal (unitBallSubring hv) := by
  ext x
  rw [mem_openUnitBallIdeal_iff hv, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_unitBallSubring_iff hv]
  exact ((mem_unitBallSubring_iff hv).mp x.property).lt_iff_ne

/-- Over a field `F`, the open unit-ball ideal `openUnitBallIdeal hv` is maximal. -/
instance isMaximal_openUnitBallIdeal (hv : IsNonarchimedean v) :
    (openUnitBallIdeal hv).IsMaximal :=
  openUnitBallIdeal_eq_maximalIdeal hv ▸ IsLocalRing.maximalIdeal.isMaximal (unitBallSubring hv)

/-- Over a field `F`, the closed unit-ball subring `unitBallSubring hv` is integrally closed. -/
instance isIntegrallyClosed_unitBallSubring (hv : IsNonarchimedean v) :
    IsIntegrallyClosed (unitBallSubring hv) :=
  inferInstanceAs (IsIntegrallyClosed (toValuationSubring hv).toSubring)

end Field

end IsNonarchimedean

namespace Rat.AbsoluteValue

/-- Every `p`-adic absolute value on `ℚ` is nonarchimedean. -/
theorem isNonarchimedean_padic (p : ℕ) [Fact p.Prime] :
    IsNonarchimedean (_root_.Rat.AbsoluteValue.padic p) := fun x y ↦ by
  simpa only [_root_.Rat.AbsoluteValue.padic_eq_padicNorm, ← _root_.Rat.cast_max] using
    _root_.Rat.cast_le.mpr (padicNorm.nonarchimedean (p := p) (q := x) (r := y))

/-- Concrete separation on `ℚ`: both nontrivial nonarchimedean (`padic 2`) and nontrivial
archimedean (`real`) absolute values exist on `ℚ`. -/
theorem exists_isNonarchimedean_and_not_isNonarchimedean :
    (∃ v : AbsoluteValue ℚ ℝ, v.IsNontrivial ∧ IsNonarchimedean v) ∧
      (∃ v : AbsoluteValue ℚ ℝ, v.IsNontrivial ∧ ¬ IsNonarchimedean v) := by
  refine ⟨⟨_root_.Rat.AbsoluteValue.padic 2, ⟨2, two_ne_zero, ?_⟩, isNonarchimedean_padic 2⟩,
    ⟨_root_.Rat.AbsoluteValue.real,
      ⟨2, two_ne_zero, by norm_num [_root_.Rat.AbsoluteValue.real_eq_abs]⟩,
      _root_.Rat.AbsoluteValue.not_isNonarchimedean_real⟩⟩
  rw [_root_.Rat.AbsoluteValue.padic_eq_padicNorm, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    padicNorm.padicNorm_p_of_prime]
  norm_num

/-- Concrete witness for the `2`-adic valuation subring of `ℚ`: `2` lies in the open unit-ball
maximal ideal while `2⁻¹` lies outside the closed unit-ball subring. -/
theorem two_mem_openUnitBallIdeal_padic_two_and_inv_notMem :
    ∃ h2 : (2 : ℚ) ∈ IsNonarchimedean.unitBallSubring (isNonarchimedean_padic 2),
      (⟨2, h2⟩ : IsNonarchimedean.unitBallSubring (isNonarchimedean_padic 2)) ∈
          IsNonarchimedean.openUnitBallIdeal (isNonarchimedean_padic 2) ∧
        (2⁻¹ : ℚ) ∉ IsNonarchimedean.unitBallSubring (isNonarchimedean_padic 2) := by
  have hval : _root_.Rat.AbsoluteValue.padic 2 (2 : ℚ) = 1 / 2 := by
    rw [_root_.Rat.AbsoluteValue.padic_eq_padicNorm, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
      padicNorm.padicNorm_p_of_prime]
    norm_num
  refine ⟨by rw [IsNonarchimedean.mem_unitBallSubring_iff, hval]; norm_num, ?_, ?_⟩
  · rw [IsNonarchimedean.mem_openUnitBallIdeal_iff, hval]
    norm_num
  · rw [IsNonarchimedean.mem_unitBallSubring_iff, map_inv₀, hval]
    norm_num

end Rat.AbsoluteValue

end PaperLib
