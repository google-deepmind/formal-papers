module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.PiTopology

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal Jacobi Triple Product, $q$-Binomial Identities, and Power-Series Dissection

Four foundational layers for formal $q$-series over arbitrary (commutative) semirings and rings:

1. Zero-extension `Int.extendZero` of $\mathbb{N}$-indexed sequences to $\mathbb{Z}$ and
   finite-support `finsum` (`∑ᶠ`) reductions.
2. Arithmetic-progression $m$-dissection `PowerSeries.dissect`, projection laws with
   `PowerSeries.expand`, and complete $m$- and $2$-dissections.
3. Characteristic-free finite $q$-binomial and symmetric finite Jacobi product identities in
   `QAnalogue` (`jacobiTerm`, `prod_one_add_mul_pow`, `qBinom_mul_qPochhammer_mul_qPochhammer`,
   `prod_one_add_mul_one_add_eq_sum_Icc`).
4. Continuity and infinite-operation compatibility in `PowerSeries.WithPiTopology` for `dissect`,
   `expand`, and `rescale`, infinite $q$-Pochhammer convergence, and the formal **Jacobi Triple
   Product identity** (`PowerSeries.hasProd_jacobi_triple_product`,
   `PowerSeries.jacobi_triple_product`).

## Main declarations

* `Int.extendZero`, `Int.finsum_eq_sum_Icc`, `Int.finsum_eq_sum_Icc_symm`,
  `Int.finsum_eq_sum_range`.
* `PowerSeries.dissect`, `PowerSeries.dissect_expand_mul`, `PowerSeries.dissect_mul_expand`,
  `PowerSeries.eq_sum_expand_dissect`, `PowerSeries.eq_expand_two_dissect_add`,
  `PowerSeries.eq_of_expand_two_add_X_mul_expand_two`.
* `QAnalogue.jacobiTerm`, `QAnalogue.prod_one_add_mul_pow`,
  `QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer`,
  `QAnalogue.prod_one_add_mul_one_add_eq_sum_range`,
  `QAnalogue.prod_one_add_mul_one_add_eq_sum_Icc`.
* `PowerSeries.WithPiTopology.continuous_dissect`, `PowerSeries.WithPiTopology.continuous_expand`,
  `PowerSeries.WithPiTopology.continuous_rescale`, `PowerSeries.expand_tprod`,
  `PowerSeries.rescale_tprod`, `PowerSeries.dissect_tsum`, `PowerSeries.expand_tsum`,
  `PowerSeries.rescale_tsum`.
* `PowerSeries.hasProd_one_add_mul_pow`, `PowerSeries.hasProd_one_sub_mul_pow`,
  `PowerSeries.hasProd_one_sub_pow_succ`, `PowerSeries.hasProd_one_add_left_mul_pow`,
  `PowerSeries.hasProd_one_add_right_mul_pow`, `PowerSeries.hasSum_jacobiTerm`,
  `PowerSeries.coeff_tsum_jacobiTerm`, `PowerSeries.hasProd_jacobi_triple_product`,
  `PowerSeries.jacobi_triple_product`.

## References

* Isaac Konan, *A Bijective Proof of a Generalization of the Non-Negative Crank-Odd Mex
  Identity*, arXiv:2203.04267 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Int

section ExtendZero
variable {M : Type*} [Zero M]

/-- Zero-extension of `f : ℕ → M` to $\mathbb{Z}$ (`f z.toNat` for $z \ge 0$ and $0$ for
$z < 0$). -/
def extendZero (f : ℕ → M) (z : ℤ) : M := if 0 ≤ z then f z.toNat else 0

lemma extendZero_def (f : ℕ → M) (z : ℤ) :
    extendZero f z = if 0 ≤ z then f z.toNat else 0 := rfl

@[simp, grind =] lemma extendZero_natCast (f : ℕ → M) (n : ℕ) : extendZero f (n : ℤ) = f n := by
  simp [extendZero_def]

lemma extendZero_ofNat (f : ℕ → M) (n : ℕ) : extendZero f (Int.ofNat n) = f n :=
  extendZero_natCast f n

@[simp, grind =] lemma extendZero_zero (f : ℕ → M) : extendZero f 0 = f 0 := extendZero_natCast f 0

@[grind =] lemma extendZero_negSucc (f : ℕ → M) (n : ℕ) :
    extendZero f (Int.negSucc n) = 0 := by simp [extendZero_def]

@[simp, grind =] lemma extendZero_of_neg (f : ℕ → M) {z : ℤ} (hz : z < 0) : extendZero f z = 0 := by
  simp [extendZero_def, not_le.mpr hz]

lemma extendZero_of_nonneg (f : ℕ → M) {z : ℤ} (hz : 0 ≤ z) : extendZero f z = f z.toNat := by
  simp [extendZero_def, hz]

@[simp, grind =] lemma extendZero_zero_fun (z : ℤ) : extendZero (0 : ℕ → M) z = 0 := by
  simp [extendZero_def]

lemma map_extendZero {N F : Type*} [Zero N] [FunLike F M N] [ZeroHomClass F M N]
    (φ : F) (f : ℕ → M) (z : ℤ) : φ (extendZero f z) = extendZero (fun n ↦ φ (f n)) z := by
  rw [extendZero_def, extendZero_def]; split_ifs <;> simp

lemma natCast_extendZero {R : Type*} [AddMonoidWithOne R] (f : ℕ → ℕ) (z : ℤ) :
    ((extendZero f z : ℕ) : R) = extendZero (fun n ↦ (f n : R)) z := by
  rw [extendZero_def, extendZero_def]; split_ifs <;> simp

lemma intCast_extendZero {R : Type*} [AddGroupWithOne R] (f : ℕ → ℤ) (z : ℤ) :
    ((extendZero f z : ℤ) : R) = extendZero (fun n ↦ (f n : R)) z := by
  rw [extendZero_def, extendZero_def]; split_ifs <;> simp

end ExtendZero

section FinsumBridges
variable {M : Type*} [AddCommMonoid M]

/-- If `f : ℤ → M` vanishes outside `Finset.Icc a b`, its `finsum` equals the sum over
`Finset.Icc a b`. -/
theorem finsum_eq_sum_Icc {a b : ℤ} {f : ℤ → M} (hf : ∀ k : ℤ, k ∉ Finset.Icc a b → f k = 0) :
    ∑ᶠ k : ℤ, f k = ∑ k ∈ Finset.Icc a b, f k :=
  finsum_eq_sum_of_support_subset f fun k hk ↦ by by_contra hmem; exact hk (hf k hmem)

/-- If `f : ℤ → M` vanishes for $|k| > B$, its `finsum` equals the sum over `Finset.Icc (-B) B`. -/
theorem finsum_eq_sum_Icc_symm {B : ℤ} {f : ℤ → M} (hf : ∀ k : ℤ, B < |k| → f k = 0) :
    ∑ᶠ k : ℤ, f k = ∑ k ∈ Finset.Icc (-B) B, f k :=
  finsum_eq_sum_Icc fun k hk ↦ hf k <| by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    exact hk.elim (fun h ↦ lt_of_lt_of_le (lt_neg.mp h) (neg_le_abs k))
      (fun h ↦ lt_of_lt_of_le h (le_abs_self k))

/-- If `f : ℕ → M` vanishes for $k \ge B$, its `finsum` equals the sum over `Finset.range B`. -/
theorem finsum_eq_sum_range {B : ℕ} {f : ℕ → M} (hf : ∀ k : ℕ, B ≤ k → f k = 0) :
    ∑ᶠ k : ℕ, f k = ∑ k ∈ Finset.range B, f k :=
  finsum_eq_sum_of_support_subset f fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hlt; exact hk (hf k (Nat.le_of_not_lt hlt))

end FinsumBridges
end Int

namespace PowerSeries

section DissectSemiring
variable {R : Type*} [Semiring R]

/-- The $(m, r)$-dissection $\sum_{n \ge 0} ([X^{m n + r}] f) X^n$ of $f \in R[\![X]\!]$. -/
noncomputable def dissect (m r : ℕ) (f : R⟦X⟧) : R⟦X⟧ := mk fun n ↦ coeff (m * n + r) f

lemma dissect_def (m r : ℕ) (f : R⟦X⟧) :
    dissect m r f = mk fun n ↦ coeff (m * n + r) f := rfl

@[simp, grind =] lemma coeff_dissect (m r n : ℕ) (f : R⟦X⟧) :
    coeff n (dissect m r f) = coeff (m * n + r) f := coeff_mk n _

@[simp, grind =] lemma dissect_zero (m r : ℕ) : dissect m r (0 : R⟦X⟧) = 0 := by ext n; simp

@[simp, grind =] lemma dissect_add (m r : ℕ) (f g : R⟦X⟧) :
    dissect m r (f + g) = dissect m r f + dissect m r g := by ext n; simp

@[simp, grind =] lemma dissect_smul (m r : ℕ) (c : R) (f : R⟦X⟧) :
    dissect m r (c • f) = c • dissect m r f := by ext n; simp

@[simp, grind =] lemma dissect_C_mul (m r : ℕ) (c : R) (f : R⟦X⟧) :
    dissect m r (C c * f) = C c * dissect m r f := by ext n; simp

@[simp, grind =] lemma dissect_mul_C (m r : ℕ) (f : R⟦X⟧) (c : R) :
    dissect m r (f * C c) = dissect m r f * C c := by ext n; simp

@[simp, grind =] lemma dissect_one_zero {m : ℕ} (hm : m ≠ 0) : dissect m 0 (1 : R⟦X⟧) = 1 := by
  ext n; simp [coeff_one, hm]

@[simp, grind =] lemma dissect_one_of_pos (m : ℕ) {r : ℕ} (hr : 0 < r) :
    dissect m r (1 : R⟦X⟧) = 0 := by
  ext n; rw [coeff_dissect, map_zero, coeff_one]; split_ifs <;> first | rfl | omega

lemma dissect_map {S : Type*} [Semiring S] (φ : R →+* S) (m r : ℕ) (f : R⟦X⟧) :
    dissect m r (map φ f) = map φ (dissect m r f) := by ext n; simp

lemma dissect_X_pow_mul (m r : ℕ) (f : R⟦X⟧) : dissect m r (X ^ r * f) = dissect m 0 f := by
  ext n; rw [coeff_dissect, coeff_dissect, add_zero, coeff_X_pow_mul']; simp

end DissectSemiring

section DissectRing
variable {R : Type*} [Ring R]

@[simp, grind =] lemma dissect_neg (m r : ℕ) (f : R⟦X⟧) : dissect m r (-f) = -dissect m r f := by
  ext n; simp

@[simp, grind =] lemma dissect_sub (m r : ℕ) (f g : R⟦X⟧) :
    dissect m r (f - g) = dissect m r f - dissect m r g := by ext n; simp

end DissectRing

section DissectExpand
variable {R : Type*} [CommRing R]

@[simp, grind =] lemma dissect_expand_zero {m : ℕ} (hm : m ≠ 0) (f : R⟦X⟧) :
    dissect m 0 (expand m hm f) = f := by ext n; rw [coeff_dissect, add_zero, coeff_expand_mul]

@[simp, grind =] lemma dissect_expand_of_pos_of_lt {m r : ℕ} (hm : m ≠ 0) (hr0 : 0 < r)
    (hrm : r < m) (f : R⟦X⟧) : dissect m r (expand m hm f) = 0 := by
  ext n; rw [coeff_dissect, map_zero]
  refine coeff_expand_of_not_dvd m hm f fun hdvd ↦ ?_
  have hmod : (m * n + r) % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrm] at hmod; omega

/-- Projection formula: for $m \ne 0$ and $r < m$,
$\mathrm{dissect}_{m, r}(f(X^m) g(X)) = f(X) \, \mathrm{dissect}_{m, r}(g(X))$. -/
theorem dissect_expand_mul {m r : ℕ} (hm : m ≠ 0) (hrm : r < m) (f g : R⟦X⟧) :
    dissect m r (expand m hm f * g) = f * dissect m r g := by
  ext n; have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  rw [coeff_dissect, coeff_mul, coeff_mul,
    ← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ ↦ m ∣ p.1) fun p _ hne ↦ by
      by_contra hnd; exact hne (by rw [coeff_expand_of_not_dvd m hm f hnd, zero_mul])]
  symm
  refine Finset.sum_nbij (fun q ↦ (m * q.1, m * q.2 + r)) ?_ ?_ ?_ ?_
  · intro q hq; rw [Finset.mem_antidiagonal] at hq
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_antidiagonal.mpr (by rw [← add_assoc, ← mul_add, hq]), dvd_mul_right m q.1⟩
  · intro q₁ _ q₂ _ h; simp only [Prod.mk.injEq] at h
    exact Prod.ext (Nat.mul_left_cancel hmpos h.1) (Nat.mul_left_cancel hmpos (by omega))
  · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hp
    rcases hp with ⟨hsum, ⟨k, hk⟩⟩
    have hkn : k ≤ n := by nlinarith
    have hmk : m * k ≤ m * n := Nat.mul_le_mul_left m hkn
    have hdist : m * (n - k) = m * n - m * k := Nat.mul_sub_left_distrib m n k
    refine ⟨(k, n - k), Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr (by omega)), ?_⟩
    dsimp only; exact Prod.ext hk.symm (by omega)
  · intro q _; rw [coeff_expand_mul, coeff_dissect]

/-- Right-handed projection formula for `dissect` and `expand`. -/
theorem dissect_mul_expand {m r : ℕ} (hm : m ≠ 0) (hrm : r < m) (f g : R⟦X⟧) :
    dissect m r (f * expand m hm g) = dissect m r f * g := by
  rw [mul_comm, dissect_expand_mul hm hrm, mul_comm]

/-- Complete $m$-dissection: $f(X) = \sum_{r = 0}^{m - 1} X^r (\mathrm{dissect}_{m, r} f)(X^m)$. -/
theorem eq_sum_expand_dissect {m : ℕ} (hm : m ≠ 0) (f : R⟦X⟧) :
    f = ∑ r ∈ Finset.range m, X ^ r * expand m hm (dissect m r f) := by
  ext n; rw [map_sum, Finset.sum_eq_single (n % m)]
  · rw [coeff_X_pow_mul']; split_ifs with hle
    · rw [show n - n % m = m * (n / m) by have := Nat.div_add_mod n m; omega,
        coeff_expand_mul, coeff_dissect, Nat.div_add_mod]
    · exact absurd (Nat.mod_le n m) hle
  · intro r hr hne; rw [Finset.mem_range] at hr; rw [coeff_X_pow_mul']
    split_ifs with hle
    · refine coeff_expand_of_not_dvd m hm _ fun ⟨q, hq⟩ ↦ hne ?_
      rw [show n = m * q + r by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    · rfl
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.mod_lt n (Nat.pos_of_ne_zero hm))) hnot

/-- Complete $2$-dissection identity $f(X) = f_0(X^2) + X \, f_1(X^2)$. -/
theorem eq_expand_two_dissect_add (f : R⟦X⟧) :
    f = expand 2 (NeZero.ne 2) (dissect 2 0 f) + X * expand 2 (NeZero.ne 2) (dissect 2 1 f) := by
  simpa [Finset.sum_range_succ] using eq_sum_expand_dissect (NeZero.ne 2) f

/-- Extracting the even part from a $2$-dissection $f(X) = g(X^2) + X \, h(X^2)$. -/
theorem dissect_two_zero_of_eq {f g h : R⟦X⟧}
    (heq : f = expand 2 (NeZero.ne 2) g + X * expand 2 (NeZero.ne 2) h) : dissect 2 0 f = g := by
  rw [heq, dissect_add, dissect_expand_zero, dissect_mul_expand (NeZero.ne 2) (by decide)]
  have hx : dissect 2 0 (X : R⟦X⟧) = 0 := by
    ext n; rw [coeff_dissect, add_zero, map_zero, coeff_X]; split_ifs <;> first | rfl | omega
  rw [hx, zero_mul, add_zero]

/-- Extracting the odd part from a $2$-dissection $f(X) = g(X^2) + X \, h(X^2)$. -/
theorem dissect_two_one_of_eq {f g h : R⟦X⟧}
    (heq : f = expand 2 (NeZero.ne 2) g + X * expand 2 (NeZero.ne 2) h) : dissect 2 1 f = h := by
  rw [heq, dissect_add, dissect_expand_of_pos_of_lt (NeZero.ne 2) (by decide) (by decide),
    zero_add, dissect_mul_expand (NeZero.ne 2) (by decide)]
  have hx : dissect 2 1 (X : R⟦X⟧) = 1 := by
    ext n; rw [coeff_dissect, coeff_X, coeff_one]; split_ifs <;> first | rfl | omega
  rw [hx, one_mul]

/-- Uniqueness of $2$-dissections. -/
theorem eq_of_expand_two_add_X_mul_expand_two {g₁ h₁ g₂ h₂ : R⟦X⟧}
    (heq : expand 2 (NeZero.ne 2) g₁ + X * expand 2 (NeZero.ne 2) h₁ =
      expand 2 (NeZero.ne 2) g₂ + X * expand 2 (NeZero.ne 2) h₂) : g₁ = g₂ ∧ h₁ = h₂ :=
  ⟨(dissect_two_zero_of_eq rfl).symm.trans (dissect_two_zero_of_eq heq),
   (dissect_two_one_of_eq rfl).symm.trans (dissect_two_one_of_eq heq)⟩

end DissectExpand
end PowerSeries

namespace QAnalogue

private lemma mul_pred_div_two_add (n : ℕ) : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
  cases n with
  | zero => rfl
  | succ k =>
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
    rw [Nat.add_sub_cancel, show (k + 1) * k = 2 * t by linarith,
      show (k + 1) * (k + 2) = 2 * (t + k + 1) by linarith]; omega

private lemma mul_succ_div_two_add_mul_pred_div_two (n : ℕ) :
    n * (n + 1) / 2 + n * (n - 1) / 2 = n * n := by
  cases n with
  | zero => rfl
  | succ k =>
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
    have hsq : (k + 1) * (k + 1) = 2 * t + k + 1 := by linarith
    rw [Nat.add_sub_cancel, show (k + 1) * k = 2 * t by linarith,
      show (k + 1) * (k + 2) = 2 * (t + k + 1) by linarith]; omega

private lemma negSucc_tri_sum (n : ℕ) :
    n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = (n + 1) * (n + 1) := by
  have h := mul_succ_div_two_add_mul_pred_div_two (n + 1)
  rw [Nat.add_sub_cancel, Nat.mul_comm (n + 1) n] at h; exact (add_comm _ _).trans h

section JacobiTermCommSemiring
variable {R : Type*} [CommSemiring R]

/-- The $k$-th Jacobi triple-product monomial $a^{k(k+1)/2} b^{k(k-1)/2}$ for $k \in \mathbb{Z}$
over any commutative semiring `R`. -/
def jacobiTerm (a b : R) (k : ℤ) : R :=
  match k with
  | Int.ofNat n => a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)
  | Int.negSucc n => a ^ (n * (n + 1) / 2) * b ^ ((n + 1) * (n + 2) / 2)

lemma jacobiTerm_def (a b : R) (k : ℤ) :
    jacobiTerm a b k =
      match k with
      | Int.ofNat n => a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)
      | Int.negSucc n => a ^ (n * (n + 1) / 2) * b ^ ((n + 1) * (n + 2) / 2) := rfl

@[simp, grind =] lemma jacobiTerm_natCast (a b : R) (n : ℕ) :
    jacobiTerm a b (n : ℤ) = a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) := rfl

lemma jacobiTerm_ofNat (a b : R) (n : ℕ) :
    jacobiTerm a b (Int.ofNat n) = a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) := rfl

@[simp, grind =] lemma jacobiTerm_zero (a b : R) : jacobiTerm a b 0 = 1 := by
  change a ^ 0 * b ^ 0 = 1; simp

@[simp, grind =] lemma jacobiTerm_negSucc (a b : R) (n : ℕ) :
    jacobiTerm a b (Int.negSucc n) =
      a ^ (n * (n + 1) / 2) * b ^ ((n + 1) * (n + 2) / 2) := rfl

/-- Equivalent product form of `QAnalogue.jacobiTerm` in terms of `a`, `b`, and `a * b`. -/
lemma jacobiTerm_eq_mul_pow (a b : R) (k : ℤ) :
    jacobiTerm a b k =
      if 0 ≤ k then a ^ k.toNat * (a * b) ^ (k.toNat * (k.toNat - 1) / 2)
      else b ^ k.natAbs * (a * b) ^ (k.natAbs * (k.natAbs - 1) / 2) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, Nat.cast_nonneg, ↓reduceIte,
      Int.toNat_natCast, mul_pow, ← mul_assoc, ← pow_add]
    rw [add_comm n (n * (n - 1) / 2), mul_pred_div_two_add]
  | negSucc n =>
    have hnot : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
    simp only [jacobiTerm_negSucc, hnot, ↓reduceIte, Int.natAbs_negSucc, Nat.succ_eq_add_one,
      Nat.add_sub_cancel, mul_pow]
    rw [mul_left_comm, ← pow_add, add_comm (n + 1),
      show (n + 1) * n / 2 + (n + 1) = (n + 1) * (n + 2) / 2 by
        simpa [Nat.add_sub_cancel] using mul_pred_div_two_add (n + 1), Nat.mul_comm (n + 1) n]

@[simp, grind =] lemma jacobiTerm_neg (a b : R) (k : ℤ) :
    jacobiTerm a b (-k) = jacobiTerm b a k := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ m =>
      change jacobiTerm a b (Int.negSucc m) = jacobiTerm b a ((m + 1 : ℕ) : ℤ)
      rw [jacobiTerm_negSucc, jacobiTerm_natCast, Nat.add_sub_cancel, mul_comm,
        Nat.mul_comm (m + 1) m]
  | negSucc n =>
    change jacobiTerm a b ((n + 1 : ℕ) : ℤ) = jacobiTerm b a (Int.negSucc n)
    rw [jacobiTerm_natCast, jacobiTerm_negSucc, Nat.add_sub_cancel, mul_comm,
      Nat.mul_comm (n + 1) n]

lemma jacobiTerm_swap (a b : R) (k : ℤ) : jacobiTerm b a (-k) = jacobiTerm a b k :=
  jacobiTerm_neg b a k

lemma map_jacobiTerm {S : Type*} [CommSemiring S] (φ : R →+* S) (a b : R) (k : ℤ) :
    φ (jacobiTerm a b k) = jacobiTerm (φ a) (φ b) k := by cases k <;> simp

private lemma mul_pow_jacobiTerm_succ (a b : R) {N j : ℕ} (hj : j ≤ 2 * N) :
    a * (a * b) ^ N * jacobiTerm a b ((j : ℤ) - N) =
      (a * b) ^ (2 * N - j) * jacobiTerm a b (((j + 2 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) := by
  rw [show (((j + 2 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) = ((j : ℤ) - N) + 1 by omega]
  rcases le_or_gt N j with hle | hlt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show ((N + k : ℕ) : ℤ) - (N : ℤ) = (k : ℤ) by omega,
      show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, jacobiTerm_natCast, jacobiTerm_natCast,
      Nat.add_sub_cancel, show 2 * N - (N + k) = N - k by omega]
    conv_lhs => rw [show N = (N - k) + k by omega, pow_add]
    rw [mul_pow, mul_pow]
    have he1 : k + 1 + k * (k + 1) / 2 = (k + 1) * (k + 2) / 2 := by
      have := mul_pred_div_two_add (k + 1)
      rw [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k, show k + 1 + 1 = k + 2 from rfl] at this
      omega
    have he2 : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
      rw [add_comm, mul_pred_div_two_add, Nat.mul_comm]
    rw [show k + 1 + 1 = k + 2 from rfl, ← he1, ← he2, pow_add, pow_add, pow_succ]; ring
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, N = j + (m + 1) := ⟨N - j - 1, by omega⟩
    rw [show (j : ℤ) - (N : ℤ) = Int.negSucc m by omega,
      show Int.negSucc m + 1 = -(m : ℤ) by omega, jacobiTerm_negSucc, jacobiTerm_neg,
      jacobiTerm_natCast, show 2 * N - j = N + (m + 1) by omega, pow_add, mul_pow, mul_pow]
    have he2 : m + 1 + m * (m - 1) / 2 = m * (m + 1) / 2 + 1 := by
      have := mul_pred_div_two_add m; omega
    have he3 : m + 1 + m * (m + 1) / 2 = (m + 1) * (m + 2) / 2 := by
      have := mul_pred_div_two_add (m + 1)
      rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m, show m + 1 + 1 = m + 2 from rfl] at this
      omega
    have ha1 : a * a ^ (m * (m + 1) / 2) = a ^ (m + 1) * a ^ (m * (m - 1) / 2) := by
      rw [← pow_succ', ← he2, pow_add]
    have hb1 : b ^ ((m + 1) * (m + 2) / 2) = b ^ (m + 1) * b ^ (m * (m + 1) / 2) := by
      rw [← he3, pow_add]
    calc
      a * (a ^ N * b ^ N) * (a ^ (m * (m + 1) / 2) * b ^ ((m + 1) * (m + 2) / 2))
        = (a ^ N * b ^ N) * (a * a ^ (m * (m + 1) / 2)) * b ^ ((m + 1) * (m + 2) / 2) := by ring
      _ = _ := by rw [ha1, hb1]; ring

private lemma mul_pow_jacobiTerm_pred (a b : R) {N j : ℕ} (hj : j ≤ 2 * N) :
    b * (a * b) ^ N * jacobiTerm a b ((j : ℤ) - N) =
      (a * b) ^ j * jacobiTerm a b ((j : ℤ) - ((N + 1 : ℕ) : ℤ)) := by
  have h := mul_pow_jacobiTerm_succ b a (Nat.sub_le (2 * N) j)
  rw [mul_comm b a, show ((2 * N - j : ℕ) : ℤ) - (N : ℤ) = -((j : ℤ) - N) by omega,
    show (((2 * N - j + 2 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) =
      -((j : ℤ) - ((N + 1 : ℕ) : ℤ)) by omega,
    jacobiTerm_swap, jacobiTerm_swap, show 2 * N - (2 * N - j) = j by omega] at h; exact h

/-- Finite Gauss/Cauchy $q$-binomial theorem over any commutative semiring `R`:
$\prod_{i = 0}^{n - 1} (1 + z q^i) = \sum_{k = 0}^n \binom{n}{k}_q q^{\binom{k}{2}} z^k$. -/
theorem prod_one_add_mul_pow (q z : R) (n : ℕ) :
    ∏ i ∈ Finset.range n, (1 + z * q ^ i) =
      ∑ k ∈ Finset.range (n + 1), qBinom q n k * q ^ (k * (k - 1) / 2) * z ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, mul_add, mul_one, Finset.sum_mul,
      Finset.sum_range_succ' (f := fun k ↦ qBinom q n k * q ^ (k * (k - 1) / 2) * z ^ k) n,
      Finset.sum_range_succ (f := fun k ↦
        qBinom q n k * q ^ (k * (k - 1) / 2) * z ^ k * (z * q ^ n)) n,
      Finset.sum_range_succ' (f := fun k ↦
        qBinom q (n + 1) k * q ^ (k * (k - 1) / 2) * z ^ k) (n + 1)]
    simp only [qBinom_zero_right, Nat.zero_sub, Nat.zero_mul, Nat.zero_div, pow_zero, mul_one,
      Nat.add_sub_cancel]
    rw [Finset.sum_range_succ (f := fun k ↦
      qBinom q (n + 1) (k + 1) * q ^ ((k + 1) * k / 2) * z ^ (k + 1)) n]
    have hmerge :
        ∑ k ∈ Finset.range n, qBinom q n (k + 1) * q ^ ((k + 1) * k / 2) * z ^ (k + 1) +
          ∑ k ∈ Finset.range n, qBinom q n k * q ^ (k * (k - 1) / 2) * z ^ k * (z * q ^ n) =
        ∑ k ∈ Finset.range n, qBinom q (n + 1) (k + 1) * q ^ ((k + 1) * k / 2) * z ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.le_of_lt (Finset.mem_range.mp hk)
      have hexp : k * (k - 1) / 2 + n = (k + 1) * k / 2 + (n - k) := by
        have := mul_pred_div_two_add k; rw [Nat.mul_comm (k + 1) k]; omega
      rw [qBinom_succ_succ', add_mul _ _ (q ^ _), add_mul _ _ (z ^ _)]; congr 1
      calc
        qBinom q n k * q ^ (k * (k - 1) / 2) * z ^ k * (z * q ^ n)
          = qBinom q n k * q ^ (k * (k - 1) / 2 + n) * z ^ (k + 1) := by
              rw [pow_add, pow_succ]; ring
        _ = _ := by rw [hexp, pow_add]; ring
    have htop : qBinom q n n * q ^ (n * (n - 1) / 2) * z ^ n * (z * q ^ n) =
        qBinom q (n + 1) (n + 1) * q ^ ((n + 1) * n / 2) * z ^ (n + 1) := by
      simp only [qBinom_self, one_mul]
      rw [show (n + 1) * n / 2 = n * (n - 1) / 2 + n by
        rw [Nat.mul_comm (n + 1) n, mul_pred_div_two_add], pow_add, pow_succ]; ring
    rw [← hmerge, ← htop]; ac_rfl

private lemma qBinom_add_two_add_two (q : R) {m s : ℕ} (hs : s ≤ m) :
    qBinom q (m + 2) (s + 2) = q ^ (s + 2) * qBinom q m (s + 2) +
      (1 + q ^ (m + 1)) * qBinom q m (s + 1) + q ^ (m - s) * qBinom q m s := by
  rw [qBinom_succ_succ', show m + 1 - (s + 1) = m - s by omega,
    qBinom_succ_succ q m (s + 1), qBinom_succ_succ q m s, mul_add, ← mul_assoc, ← pow_add,
    show m - s + (s + 1) = m + 1 by omega]; ring

/-- Symmetric finite Jacobi product identity over `Finset.range (2 * N + 1)`. -/
theorem prod_one_add_mul_one_add_eq_sum_range (a b : R) (N : ℕ) :
    ∏ i ∈ Finset.range N, (1 + a * (a * b) ^ i) * (1 + b * (a * b) ^ i) =
      ∑ j ∈ Finset.range (2 * N + 1),
        qBinom (a * b) (2 * N) j * jacobiTerm a b ((j : ℤ) - N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set q : R := a * b; set T : ℕ → R := fun r ↦ jacobiTerm a b ((r : ℤ) - ((N + 1 : ℕ) : ℤ))
    rw [Finset.prod_range_succ, ih]
    have hfac : (1 + a * q ^ N) * (1 + b * q ^ N) =
        b * q ^ N + (1 + q ^ (2 * N + 1)) + a * q ^ N := by
      have hab : a * q ^ N * (b * q ^ N) = q ^ (2 * N + 1) := by
        rw [show 2 * N + 1 = N + N + 1 by omega, pow_succ, pow_add]; simp only [q]; ring
      calc (1 + a * q ^ N) * (1 + b * q ^ N)
          = b * q ^ N + (1 + a * q ^ N * (b * q ^ N)) + a * q ^ N := by ring
        _ = _ := by rw [hab]
    rw [hfac, mul_add, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    have hS0 :
        ∑ j ∈ Finset.range (2 * N + 1),
            qBinom q (2 * N) j * jacobiTerm a b ((j : ℤ) - N) * (b * q ^ N) =
          ∑ r ∈ Finset.range (2 * N + 3), (q ^ r * qBinom q (2 * N) r) * T r := by
      conv_rhs =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          qBinom_eq_zero_of_lt q (by omega : 2 * N < 2 * N + 1),
          qBinom_eq_zero_of_lt q (by omega : 2 * N < 2 * N + 2)]
      simp only [mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mul_assoc, mul_comm (jacobiTerm a b _),
        mul_pow_jacobiTerm_pred a b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; ring
    have hS1 :
        ∑ j ∈ Finset.range (2 * N + 1),
            qBinom q (2 * N) j * jacobiTerm a b ((j : ℤ) - N) * (1 + q ^ (2 * N + 1)) =
          ∑ r ∈ Finset.range (2 * N + 3),
            (if r = 0 then 0 else (1 + q ^ (2 * N + 1)) * qBinom q (2 * N) (r - 1)) * T r := by
      conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel,
        qBinom_eq_zero_of_lt q (by omega : 2 * N < 2 * N + 1), mul_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show T (j + 1) = jacobiTerm a b ((j : ℤ) - N) by simp only [T]; congr 1; omega]; ring
    have hS2 :
        ∑ j ∈ Finset.range (2 * N + 1),
            qBinom q (2 * N) j * jacobiTerm a b ((j : ℤ) - N) * (a * q ^ N) =
          ∑ r ∈ Finset.range (2 * N + 3),
            (if r < 2 then 0 else q ^ (2 * N + 2 - r) * qBinom q (2 * N) (r - 2)) * T r := by
      conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceIte, zero_mul,
        add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnotlt : ¬ (j + 2 < 2) := by omega
      simp only [hnotlt, ↓reduceIte, show 2 * N + 2 - (j + 2) = 2 * N - j by omega,
        show j + 2 - 2 = j by omega]
      rw [mul_assoc, mul_comm (jacobiTerm a b _),
        mul_pow_jacobiTerm_succ a b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      change qBinom q (2 * N) j * (q ^ (2 * N - j) * T (j + 2)) = _; ring
    rw [hS0, hS1, hS2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      show 2 * (N + 1) + 1 = 2 * N + 3 by omega, show 2 * (N + 1) = 2 * N + 2 by omega]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ 2 * N + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← add_mul, ← add_mul]; congr 1
    rcases r with _ | _ | s
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, show (1 : ℕ) < 2 by decide, add_zero,
        qBinom_zero_right, mul_one, zero_add, qBinom_one_right, pow_one]
      rw [qInt_succ q (2 * N + 1), qInt_succ' q (2 * N)]; ring
    · have h1 : s + 2 ≠ 0 := by omega
      have h2 : ¬ (s + 2 < 2) := by omega
      simp only [h1, h2, ↓reduceIte, show s + 2 - 1 = s + 1 by omega,
        show s + 2 - 2 = s by omega, show 2 * N + 2 - (s + 2) = 2 * N - s by omega]
      exact (qBinom_add_two_add_two q (by omega : s ≤ 2 * N)).symm

/-- Symmetric finite Jacobi product identity over `Finset.Icc (-(N : ℤ)) N`. -/
theorem prod_one_add_mul_one_add_eq_sum_Icc (a b : R) (N : ℕ) :
    ∏ i ∈ Finset.range N, (1 + a * (a * b) ^ i) * (1 + b * (a * b) ^ i) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        qBinom (a * b) (2 * N) (N + k).toNat * jacobiTerm a b k := by
  rw [prod_one_add_mul_one_add_eq_sum_range]
  refine Finset.sum_nbij' (fun j ↦ (j : ℤ) - N) (fun k ↦ (N + k).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro j hj; rw [Finset.mem_range] at hj; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro j _; congr 2; omega

end JacobiTermCommSemiring

section JacobiTermCommRing
variable {R : Type*} [CommRing R]

@[simp, grind =] lemma jacobiTerm_neg_neg (a b : R) (k : ℤ) :
    jacobiTerm (-a) (-b) k = (-1 : R) ^ k.natAbs * jacobiTerm a b k := by
  have hparity : ∀ n : ℕ, (-1 : R) ^ (n * n) = (-1 : R) ^ n := fun n ↦ by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : Even ((m + m) * (m + m)) := ⟨2 * m * m, by ring⟩
      have h2 : Even (m + m) := ⟨m, rfl⟩
      rw [h1.neg_one_pow, h2.neg_one_pow]
    · have h1 : Odd ((2 * m + 1) * (2 * m + 1)) := ⟨2 * m * m + 2 * m, by ring⟩
      have h2 : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [h1.neg_one_pow, h2.neg_one_pow]
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, Int.natAbs_natCast]
    rw [neg_eq_neg_one_mul a, neg_eq_neg_one_mul b, mul_pow, mul_pow,
      ← hparity n, ← mul_succ_div_two_add_mul_pred_div_two n, pow_add]; ring
  | negSucc n =>
    simp only [jacobiTerm_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one]
    rw [neg_eq_neg_one_mul a, neg_eq_neg_one_mul b, mul_pow, mul_pow,
      ← hparity (n + 1), ← negSucc_tri_sum n, pow_add]; ring

/-- Denominator-free relation $\binom{n}{k}_q (q; q)_k (q; q)_{n - k} = (q; q)_n$ for $k \le n$. -/
theorem qBinom_mul_qPochhammer_mul_qPochhammer (q : R) {n k : ℕ} (hk : k ≤ n) :
    qBinom q n k * qPochhammer q q k * qPochhammer q q (n - k) = qPochhammer q q n := by
  rw [qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  calc
    qBinom q n k * ((1 - q) ^ k * qFactorial q k) * ((1 - q) ^ (n - k) * qFactorial q (n - k))
      = (1 - q) ^ (k + (n - k)) * (qBinom q n k * qFactorial q k * qFactorial q (n - k)) := by
          rw [pow_add]; ring
    _ = _ := by rw [Nat.add_sub_of_le hk, qBinom_mul_qFactorial_mul_qFactorial q hk]

private lemma dvd_qPochhammer_sub_one (a q : R) (d : ℕ) : a ∣ qPochhammer a q d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [qPochhammer_succ_right, show qPochhammer a q d * (1 - a * q ^ d) - 1 =
      (qPochhammer a q d - 1) - a * (qPochhammer a q d * q ^ d) by ring]
    exact dvd_sub ih (dvd_mul_right a _)

private lemma dvd_qPochhammer_self_sub_self (q : R) {M m : ℕ} (hMm : M ≤ m) :
    q ^ (M + 1) ∣ qPochhammer q q m - qPochhammer q q M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMm
  rw [qPochhammer_add, ← mul_sub_one, ← pow_succ']
  exact dvd_mul_of_dvd_right (dvd_qPochhammer_sub_one (q ^ (M + 1)) q d) _

private lemma dvd_unit_mul_qPochhammer_mul_qBinom_sub_one (q : R) {M N j : ℕ}
    (hMN : M ≤ N) (hMj : M ≤ j) (hMj' : M ≤ 2 * N - j) (hj : j ≤ 2 * N) :
    q ^ (M + 1) ∣ (qPochhammer q q j * qPochhammer q q (2 * N - j)) *
      (qPochhammer q q N * qBinom q (2 * N) j - 1) := by
  have hmul : (qPochhammer q q j * qPochhammer q q (2 * N - j)) *
        (qPochhammer q q N * qBinom q (2 * N) j - 1) =
      qPochhammer q q N * qPochhammer q q (2 * N) -
        qPochhammer q q j * qPochhammer q q (2 * N - j) := by
    rw [mul_sub, mul_one]; congr 1; rw [← qBinom_mul_qPochhammer_mul_qPochhammer q hj]; ring
  rw [hmul]; set P := qPochhammer q q M
  rw [show qPochhammer q q N * qPochhammer q q (2 * N) -
      qPochhammer q q j * qPochhammer q q (2 * N - j) =
      (qPochhammer q q N - P) * qPochhammer q q (2 * N) + P * (qPochhammer q q (2 * N) - P) -
      (qPochhammer q q j - P) * qPochhammer q q (2 * N - j) -
      P * (qPochhammer q q (2 * N - j) - P) by ring]
  exact dvd_sub (dvd_sub (dvd_add
    (dvd_mul_of_dvd_left (dvd_qPochhammer_self_sub_self q hMN) _)
    (dvd_mul_of_dvd_right (dvd_qPochhammer_self_sub_self q (by omega : M ≤ 2 * N)) _))
    (dvd_mul_of_dvd_left (dvd_qPochhammer_self_sub_self q hMj) _))
    (dvd_mul_of_dvd_right (dvd_qPochhammer_self_sub_self q hMj') _)

end JacobiTermCommRing
end QAnalogue

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

section ContinuityAndMaps

private lemma continuous_iff_coeff {R X : Type*} [Semiring R] [TopologicalSpace R]
    [TopologicalSpace X] {φ : X → R⟦X⟧} :
    Continuous φ ↔ ∀ d : ℕ, Continuous fun x ↦ coeff d (φ x) := by
  simp only [continuous_iff_continuousAt, ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  exact forall_comm

/-- `PowerSeries.dissect m r` is continuous in `PowerSeries.WithPiTopology`. -/
theorem WithPiTopology.continuous_dissect {R : Type*} [Semiring R] [TopologicalSpace R]
    (m r : ℕ) : Continuous (dissect m r : R⟦X⟧ → R⟦X⟧) :=
  continuous_iff_coeff.mpr fun d ↦ by
    simpa only [coeff_dissect] using WithPiTopology.continuous_coeff R (m * d + r)

/-- `PowerSeries.expand p hp` is continuous in `PowerSeries.WithPiTopology`. -/
theorem WithPiTopology.continuous_expand {R : Type*} [CommRing R] [TopologicalSpace R]
    (p : ℕ) (hp : p ≠ 0) : Continuous (expand p hp : R⟦X⟧ → R⟦X⟧) := by
  rw [continuous_iff_coeff]; intro d
  by_cases hd : p ∣ d
  · obtain ⟨k, rfl⟩ := hd; simpa only [coeff_expand_mul] using WithPiTopology.continuous_coeff R k
  · exact continuous_const.congr fun f ↦ (coeff_expand_of_not_dvd p hp f hd).symm

/-- `PowerSeries.rescale a` is continuous in `PowerSeries.WithPiTopology` under
`[ContinuousMul R]`. -/
theorem WithPiTopology.continuous_rescale {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [ContinuousMul R] (a : R) : Continuous (rescale a : R⟦X⟧ → R⟦X⟧) :=
  continuous_iff_coeff.mpr fun d ↦
    (continuous_const.mul (WithPiTopology.continuous_coeff R d)).congr fun f ↦
      (coeff_rescale f a d).symm

/-- `PowerSeries.dissect` preserves `HasSum`. -/
theorem hasSum_dissect {ι R : Type*} [Semiring R] [TopologicalSpace R]
    {f : ι → R⟦X⟧} {g : R⟦X⟧} (hf : HasSum f g) (m r : ℕ) :
    HasSum (fun i ↦ dissect m r (f i)) (dissect m r g) :=
  hf.map (AddMonoidHom.mk ⟨dissect m r, dissect_zero m r⟩ (dissect_add m r))
    (WithPiTopology.continuous_dissect m r)

/-- `PowerSeries.dissect` commutes with `tsum` on summable families. -/
theorem dissect_tsum {ι R : Type*} [Semiring R] [TopologicalSpace R] [T2Space R]
    {f : ι → R⟦X⟧} (hf : Summable f) (m r : ℕ) :
    dissect m r (∑' i, f i) = ∑' i, dissect m r (f i) := (hasSum_dissect hf.hasSum m r).tsum_eq.symm

/-- `PowerSeries.expand` preserves `HasProd`. -/
theorem hasProd_expand_comp {ι R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ι → R⟦X⟧} {g : R⟦X⟧} (hf : HasProd f g) (p : ℕ) (hp : p ≠ 0) :
    HasProd (fun i ↦ expand p hp (f i)) (expand p hp g) :=
  hf.map (expand p hp).toRingHom.toMonoidHom (WithPiTopology.continuous_expand p hp)

/-- `PowerSeries.expand` commutes with `tprod` on multipliable families. -/
theorem expand_tprod {ι R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ι → R⟦X⟧} (hf : Multipliable f) (p : ℕ) (hp : p ≠ 0) :
    expand p hp (∏' i, f i) = ∏' i, expand p hp (f i) :=
  (hasProd_expand_comp hf.hasProd p hp).tprod_eq.symm

/-- `PowerSeries.expand` preserves `HasSum`. -/
theorem hasSum_expand {ι R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ι → R⟦X⟧} {g : R⟦X⟧} (hf : HasSum f g) (p : ℕ) (hp : p ≠ 0) :
    HasSum (fun i ↦ expand p hp (f i)) (expand p hp g) :=
  hf.map (expand p hp).toRingHom.toAddMonoidHom (WithPiTopology.continuous_expand p hp)

/-- `PowerSeries.expand` commutes with `tsum` on summable families. -/
theorem expand_tsum {ι R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ι → R⟦X⟧} (hf : Summable f) (p : ℕ) (hp : p ≠ 0) :
    expand p hp (∑' i, f i) = ∑' i, expand p hp (f i) :=
  (hasSum_expand hf.hasSum p hp).tsum_eq.symm

/-- `PowerSeries.rescale` preserves `HasProd`. -/
theorem hasProd_rescale {ι R : Type*} [CommSemiring R] [TopologicalSpace R] [ContinuousMul R]
    {f : ι → R⟦X⟧} {g : R⟦X⟧} (hf : HasProd f g) (a : R) :
    HasProd (fun i ↦ rescale a (f i)) (rescale a g) :=
  hf.map (rescale a).toMonoidHom (WithPiTopology.continuous_rescale a)

/-- `PowerSeries.rescale` commutes with `tprod` on multipliable families. -/
theorem rescale_tprod {ι R : Type*} [CommSemiring R] [TopologicalSpace R] [ContinuousMul R]
    [T2Space R] {f : ι → R⟦X⟧} (hf : Multipliable f) (a : R) :
    rescale a (∏' i, f i) = ∏' i, rescale a (f i) := (hasProd_rescale hf.hasProd a).tprod_eq.symm

/-- `PowerSeries.rescale` preserves `HasSum`. -/
theorem hasSum_rescale {ι R : Type*} [CommSemiring R] [TopologicalSpace R] [ContinuousMul R]
    {f : ι → R⟦X⟧} {g : R⟦X⟧} (hf : HasSum f g) (a : R) :
    HasSum (fun i ↦ rescale a (f i)) (rescale a g) :=
  hf.map (rescale a).toAddMonoidHom (WithPiTopology.continuous_rescale a)

/-- `PowerSeries.rescale` commutes with `tsum` on summable families. -/
theorem rescale_tsum {ι R : Type*} [CommSemiring R] [TopologicalSpace R] [ContinuousMul R]
    [T2Space R] {f : ι → R⟦X⟧} (hf : Summable f) (a : R) :
    rescale a (∑' i, f i) = ∑' i, rescale a (f i) := (hasSum_rescale hf.hasSum a).tsum_eq.symm

end ContinuityAndMaps

section JacobiTripleProduct
variable {R : Type*} [CommRing R]

private lemma coeff_eq_of_X_pow_dvd_sub {f g : R⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ f - g) :
    coeff n f = coeff n g := by
  have h0 : coeff n (f - g) = 0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at h0; exact h0

private lemma X_pow_dvd_jacobiTerm {a b : R⟦X⟧} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (k : ℤ) : X ^ (k.natAbs * k.natAbs) ∣ jacobiTerm a b k := by
  have hXa := X_dvd_iff.mpr ha; have hXb := X_dvd_iff.mpr hb
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Int.natAbs_natCast, jacobiTerm_natCast,
      ← mul_succ_div_two_add_mul_pred_div_two n, pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hXa _) (pow_dvd_pow_of_dvd hXb _)
  | negSucc n =>
    rw [Int.natAbs_negSucc, Nat.succ_eq_add_one, jacobiTerm_negSucc, ← negSucc_tri_sum n, pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hXa _) (pow_dvd_pow_of_dvd hXb _)

private lemma coeff_jacobiTerm_eq_zero_of_notMem_Icc {a b : R⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) {n : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (-(n : ℤ)) n) : coeff n (jacobiTerm a b k) = 0 := by
  have hgt : n < k.natAbs := by rw [Finset.mem_Icc] at hk; omega
  have hle : n + 1 ≤ k.natAbs * k.natAbs := by nlinarith
  exact X_pow_dvd_iff.mp ((pow_dvd_pow (X : R⟦X⟧) hle).trans
    (X_pow_dvd_jacobiTerm ha hb k)) n (Nat.lt_succ_self n)

private lemma coeff_finite_triple_product {a b : R⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) (n : ℕ) :
    coeff n ((∏ i ∈ Finset.range (2 * n), (1 - (a * b) ^ (i + 1))) *
        (∏ i ∈ Finset.range (2 * n), (1 + a * (a * b) ^ i)) *
        (∏ i ∈ Finset.range (2 * n), (1 + b * (a * b) ^ i))) =
      coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, jacobiTerm a b k) := by
  set q : R⟦X⟧ := a * b; set N : ℕ := 2 * n
  have hq0 : constantCoeff q = 0 := by simp [q, ha]
  have hdvd : X ^ (n + 1) ∣
      (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) * (∏ i ∈ Finset.range N, (1 + a * q ^ i)) *
          (∏ i ∈ Finset.range N, (1 + b * q ^ i)) -
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N, jacobiTerm a b k := by
    have hprod_eq :
        (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) * (∏ i ∈ Finset.range N, (1 + a * q ^ i)) *
            (∏ i ∈ Finset.range N, (1 + b * q ^ i)) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            (qPochhammer q q N * qBinom q (2 * N) (N + k).toNat) * jacobiTerm a b k := by
      rw [mul_assoc, ← Finset.prod_mul_distrib, ← qPochhammer_self_eq_prod_range,
        prod_one_add_mul_one_add_eq_sum_Icc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hprod_eq, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ ↦ ?_; rw [← sub_one_mul]
    by_cases hkn : k ∈ Finset.Icc (-(n : ℤ)) n
    · set j : ℕ := (N + k).toNat
      have hj_le : j ≤ 2 * N := by rw [Finset.mem_Icc] at hkn; omega
      have hnj : n ≤ j := by rw [Finset.mem_Icc] at hkn; omega
      have hnj' : n ≤ 2 * N - j := by rw [Finset.mem_Icc] at hkn; omega
      have hdvd_X := (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq0) (n + 1)).trans
        (dvd_unit_mul_qPochhammer_mul_qBinom_sub_one q (by omega : n ≤ N) hnj hnj' hj_le)
      have hcc : ∀ m : ℕ, constantCoeff (qPochhammer q q m) = 1 := fun m ↦ by
        rw [qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp [hq0]
      obtain ⟨u, hu⟩ : IsUnit (qPochhammer q q j * qPochhammer q q (2 * N - j)) := by
        rw [isUnit_iff_constantCoeff, map_mul, hcc, hcc, mul_one]; exact isUnit_one
      rw [← hu] at hdvd_X
      have hdvd_diff : X ^ (n + 1) ∣ qPochhammer q q N * qBinom q (2 * N) j - 1 := by
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using
          dvd_mul_of_dvd_right hdvd_X (u⁻¹ : (R⟦X⟧)ˣ).val
      exact dvd_mul_of_dvd_left hdvd_diff _
    · have hgt : n < k.natAbs := by rw [Finset.mem_Icc] at hkn; omega
      have hle : n + 1 ≤ k.natAbs * k.natAbs := by nlinarith
      exact dvd_mul_of_dvd_right
        ((pow_dvd_pow (X : R⟦X⟧) hle).trans (X_pow_dvd_jacobiTerm ha hb k)) _
  rw [coeff_eq_of_X_pow_dvd_sub hdvd, map_sum, map_sum]
  exact (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk ↦
    coeff_jacobiTerm_eq_zero_of_notMem_Icc ha hb hk).symm

section Topological
variable [TopologicalSpace R]

/-- Convergence of $\prod_{n = 0}^{\infty} (1 + c q^n)$ when `constantCoeff q = 0`. -/
theorem hasProd_one_add_mul_pow (c : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    HasProd (fun n : ℕ ↦ 1 + c * q ^ n)
      (mk fun n ↦ coeff n (∏ i ∈ Finset.range (n + 1), (1 + c * q ^ i))) := by
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (n + 1)) fun n i hi ↦ ?_
  rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow (X : R⟦X⟧)
    (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))).trans
    (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) i)) c

/-- Multipliability of $n \mapsto 1 + c q^n$ when `constantCoeff q = 0`. -/
theorem multipliable_one_add_mul_pow (c : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    Multipliable fun n : ℕ ↦ 1 + c * q ^ n := (hasProd_one_add_mul_pow c hq).multipliable

/-- Convergence of $\prod_{n = 0}^{\infty} (1 - c q^n)$ when `constantCoeff q = 0`. -/
theorem hasProd_one_sub_mul_pow (c : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    HasProd (fun n : ℕ ↦ 1 - c * q ^ n)
      (mk fun n ↦ coeff n (∏ i ∈ Finset.range (n + 1), (1 - c * q ^ i))) := by
  simpa only [neg_mul, ← sub_eq_add_neg] using hasProd_one_add_mul_pow (-c) hq

/-- Multipliability of $n \mapsto 1 - c q^n$ when `constantCoeff q = 0`. -/
theorem multipliable_one_sub_mul_pow (c : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    Multipliable fun n : ℕ ↦ 1 - c * q ^ n := (hasProd_one_sub_mul_pow c hq).multipliable

/-- Convergence of $\prod_{n = 0}^{\infty} (1 - q^{n + 1})$ when `constantCoeff q = 0`. -/
theorem hasProd_one_sub_pow_succ {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    HasProd (fun n : ℕ ↦ 1 - q ^ (n + 1))
      (mk fun n ↦ coeff n (∏ i ∈ Finset.range n, (1 - q ^ (i + 1)))) := by
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range fun n i hi ↦ ?_
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr ((pow_dvd_pow (X : R⟦X⟧)
    (Nat.succ_le_succ (Nat.le_of_not_lt (Finset.mem_range.not.mp hi)))).trans
    (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) (i + 1)))

/-- Multipliability of $n \mapsto 1 - q^{n + 1}$ when `constantCoeff q = 0`. -/
theorem multipliable_one_sub_pow_succ {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := (hasProd_one_sub_pow_succ hq).multipliable

/-- Convergence of $\prod_{n = 0}^{\infty} (1 + a (a b)^n)$ when `constantCoeff a = 0`. -/
theorem hasProd_one_add_left_mul_pow {a b : R⟦X⟧} (ha : constantCoeff a = 0) :
    HasProd (fun n : ℕ ↦ 1 + a * (a * b) ^ n)
      (mk fun n ↦ coeff n (∏ i ∈ Finset.range (n + 1), (1 + a * (a * b) ^ i))) :=
  hasProd_one_add_mul_pow a (by simp [ha])

/-- Convergence of $\prod_{n = 0}^{\infty} (1 + b (a b)^n)$ when `constantCoeff b = 0`. -/
theorem hasProd_one_add_right_mul_pow {a b : R⟦X⟧} (hb : constantCoeff b = 0) :
    HasProd (fun n : ℕ ↦ 1 + b * (a * b) ^ n)
      (mk fun n ↦ coeff n (∏ i ∈ Finset.range (n + 1), (1 + b * (a * b) ^ i))) :=
  hasProd_one_add_mul_pow b (by simp [hb])

/-- Coefficientwise convergence of $\sum_{k \in \mathbb{Z}} \mathrm{jacobiTerm}(a, b, k)$. -/
theorem hasSum_jacobiTerm {a b : R⟦X⟧} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    HasSum (jacobiTerm a b)
      (mk fun n ↦ coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, jacobiTerm a b k)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦ coeff_jacobiTerm_eq_zero_of_notMem_Icc ha hb hk

/-- Summability of $k \mapsto \mathrm{jacobiTerm}(a, b, k)$ over $\mathbb{Z}$. -/
theorem summable_jacobiTerm {a b : R⟦X⟧} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    Summable (jacobiTerm a b) := (hasSum_jacobiTerm ha hb).summable

/-- Coefficient extraction for $\sum'_{k \in \mathbb{Z}} \mathrm{jacobiTerm}(a, b, k)$. -/
theorem coeff_tsum_jacobiTerm [T2Space R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) (n : ℕ) :
    coeff n (∑' k : ℤ, jacobiTerm a b k) =
      coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) n, jacobiTerm a b k) := by
  rw [(hasSum_jacobiTerm ha hb).tsum_eq, coeff_mk]

private lemma X_pow_dvd_tprod_one_add_mul_pow_sub [T2Space R] {c q : R⟦X⟧}
    (hc : constantCoeff c = 0) (hq : constantCoeff q = 0) (n : ℕ) :
    X ^ (n + 1) ∣ (∏' i : ℕ, (1 + c * q ^ i)) - ∏ i ∈ Finset.range (2 * n), (1 + c * q ^ i) := by
  rw [X_pow_dvd_iff]; intro k hk
  rw [map_sub, (hasProd_one_add_mul_pow c hq).tprod_eq, coeff_mk, sub_eq_zero]
  rcases le_or_gt (k + 1) (2 * n) with hsub | hgt
  · refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono hsub) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow (X : R⟦X⟧) (by omega : k + 1 ≤ i)).trans
      (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) i)) c
  · have : k = 0 ∧ n = 0 := by omega
    obtain ⟨rfl, rfl⟩ := this; simp [hc]

/-- **Jacobi's Triple Product Identity (single-product form)** in `R⟦X⟧` under
`PowerSeries.WithPiTopology` over any commutative ring `R` with a Hausdorff topology. -/
theorem hasProd_jacobi_triple_product [T2Space R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    HasProd
      (fun n : ℕ ↦ (1 - (a * b) ^ (n + 1)) * (1 + a * (a * b) ^ n) * (1 + b * (a * b) ^ n))
      (∑' k : ℤ, jacobiTerm a b k) := by
  set q : R⟦X⟧ := a * b
  set g : ℕ → R⟦X⟧ := fun i ↦ (1 - q ^ (i + 1)) * (1 + a * q ^ i) * (1 + b * q ^ i)
  have hXq : X ∣ q := X_dvd_iff.mpr (by simp [q, ha])
  have hg_dvd : ∀ n i, i ∉ Finset.range (2 * n) → X ^ (n + 1) ∣ g i - 1 := by
    intro n i hi; have hle : 2 * n ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
    have hd1 : X ^ (n + 1) ∣ q ^ (i + 1) :=
      (pow_dvd_pow (X : R⟦X⟧) (by omega : n + 1 ≤ i + 1)).trans (pow_dvd_pow_of_dvd hXq (i + 1))
    have hd2 : X ^ (n + 1) ∣ a * q ^ i :=
      (pow_dvd_pow (X : R⟦X⟧) (by omega : n + 1 ≤ i + 1)).trans
        (by rw [pow_succ']; exact mul_dvd_mul (X_dvd_iff.mpr ha) (pow_dvd_pow_of_dvd hXq i))
    have hd3 : X ^ (n + 1) ∣ b * q ^ i :=
      (pow_dvd_pow (X : R⟦X⟧) (by omega : n + 1 ≤ i + 1)).trans
        (by rw [pow_succ']; exact mul_dvd_mul (X_dvd_iff.mpr hb) (pow_dvd_pow_of_dvd hXq i))
    rw [show g i - 1 = -(q ^ (i + 1) * ((1 + a * q ^ i) * (1 + b * q ^ i))) +
      a * q ^ i * (1 + b * q ^ i) + b * q ^ i by simp only [g]; ring]
    exact dvd_add (dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_left hd1 _)) (dvd_mul_of_dvd_left hd2 _))
      hd3
  have hprod := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (2 * n)) hg_dvd
  have hlim : (mk fun n ↦ coeff n (∏ i ∈ Finset.range (2 * n), g i)) =
      ∑' k : ℤ, jacobiTerm a b k := by
    ext n; rw [coeff_mk, coeff_tsum_jacobiTerm ha hb]
    simpa only [g, q, Finset.prod_mul_distrib] using coeff_finite_triple_product ha hb n
  rwa [hlim] at hprod

/-- **Jacobi's Triple Product Identity** in `R⟦X⟧` under `PowerSeries.WithPiTopology` over any
commutative ring `R` equipped with a Hausdorff topology. -/
theorem jacobi_triple_product [T2Space R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    (∏' n : ℕ, (1 - (a * b) ^ (n + 1))) *
        (∏' n : ℕ, (1 + a * (a * b) ^ n)) *
        (∏' n : ℕ, (1 + b * (a * b) ^ n)) =
      ∑' k : ℤ, jacobiTerm a b k := by
  set q : R⟦X⟧ := a * b; have hq0 : constantCoeff q = 0 := by simp [q, ha]
  ext n; rw [coeff_tsum_jacobiTerm ha hb]
  have hd0 : X ^ (n + 1) ∣
      (∏' i : ℕ, (1 - q ^ (i + 1))) - ∏ i ∈ Finset.range (2 * n), (1 - q ^ (i + 1)) := by
    rw [X_pow_dvd_iff]; intro k hk
    rw [map_sub, (hasProd_one_sub_pow_succ hq0).tprod_eq, coeff_mk, sub_eq_zero]
    refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : k ≤ 2 * n)) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [sub_sub_cancel_left]
    exact dvd_neg.mpr ((pow_dvd_pow (X : R⟦X⟧) (by omega : k + 1 ≤ i + 1)).trans
      (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq0) (i + 1)))
  have hd1 := X_pow_dvd_tprod_one_add_mul_pow_sub ha hq0 n
  have hd2 := X_pow_dvd_tprod_one_add_mul_pow_sub hb hq0 n
  set P0 : R⟦X⟧ := ∏' i : ℕ, (1 - q ^ (i + 1)); set P1 : R⟦X⟧ := ∏' i : ℕ, (1 + a * q ^ i)
  set P2 : R⟦X⟧ := ∏' i : ℕ, (1 + b * q ^ i)
  set Q0 : R⟦X⟧ := ∏ i ∈ Finset.range (2 * n), (1 - q ^ (i + 1))
  set Q1 : R⟦X⟧ := ∏ i ∈ Finset.range (2 * n), (1 + a * q ^ i)
  set Q2 : R⟦X⟧ := ∏ i ∈ Finset.range (2 * n), (1 + b * q ^ i)
  have hd_prod : X ^ (n + 1) ∣ P0 * P1 * P2 - Q0 * Q1 * Q2 := by
    rw [show P0 * P1 * P2 - Q0 * Q1 * Q2 =
      (P0 - Q0) * (P1 * P2) + Q0 * ((P1 - Q1) * P2 + Q1 * (P2 - Q2)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd0 _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd2 _)) _)
  rw [coeff_eq_of_X_pow_dvd_sub hd_prod]
  exact coeff_finite_triple_product ha hb n

end Topological
end JacobiTripleProduct
end PowerSeries
