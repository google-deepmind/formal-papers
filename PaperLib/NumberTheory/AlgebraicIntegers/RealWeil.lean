module

public import PaperLib.NumberTheory.AlgebraicIntegers.WeilPolynomial
public import Mathlib.Algebra.Polynomial.Splits

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Real Weil Polynomials, Zeta Reversal, and the Joukowsky--Weil Lift

This module develops the algebraic theory of zeta-numerator reversals $f(T) = T^{2g} P(1/T)$
realized via `Polynomial.reflect (2 * g) P`, the degree-$2g$ Joukowsky--Weil lift
$\Lambda_{q, g}(h)(T) = \sum_{k=0}^g h_k (T^2 + q)^k T^{g - k}$ (`Polynomial.weilLiftPoly`), its
recursive unitriangular Chebyshev coefficient descent inverse $\Delta_{q, g}$
(`Polynomial.realWeilDescentPoly`), and real $q$-Weil polynomials $h \in \mathbb{Z}[X]$
(`Polynomial.IsRealWeilPolynomial`) with real roots in $[-2\sqrt{q}, 2\sqrt{q}]$.

## Main declarations

- `Polynomial.isWeilPolynomial_reflect_two_mul_iff`: equivalence between zeta-function numerators
  $P(T) \in \mathbb{Z}[T]$ ($\deg(P) \le 2g$) via `P.reflect (2 * g)` and `IsWeilPolynomial`.
- `Polynomial.weilLiftPoly`, `Polynomial.realWeilDescentStep`, `Polynomial.realWeilDescentPoly`:
  Joukowsky--Weil lift $T^g h(T + q/T)$ and recursive descent inverse on $q$-reciprocal polynomials.
- `Polynomial.dvd_iff_weilLiftPoly_dvd`: divisibility preservation and reflection under
  `Polynomial.weilLiftPoly` on monic integer polynomials.
- `Polynomial.IsRealWeilPolynomial`, `Polynomial.isRealWeilPolynomial_iff_mem_Icc`,
  `Polynomial.isRealWeilPolynomial_iff_splits_real`: real $q$-Weil predicate and characterizations.
- `Polynomial.mul_isRealWeilPolynomial_iff`, `Polynomial.IsRealWeilPolynomial.of_dvd`: product,
  power, and monic-factor closure of real $q$-Weil polynomials, plus positive/negative witnesses.

## References

* D. A. Wolfram, *Factoring Variants of Chebyshev Polynomials with Minimal Polynomials of
  $\cos(\frac{2\pi}{d})$*, arXiv:2106.14585 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

open scoped BigOperators

section WeilLift

/-- For $P \in R[X]$ of degree at most $2g$, the degree-$2g$ polynomial reflection
`P.reflect (2 * g)` agrees with `Polynomial.reciprocalWeilPoly` at base parameter $q = 1$. -/
theorem reflect_two_mul_eq_reciprocalWeilPoly_one {R : Type*} [CommSemiring R] (g : ℕ)
    {P : R[X]} (hdeg : P.natDegree ≤ 2 * g) :
    P.reflect (2 * g) = reciprocalWeilPoly (1 : R) g P := by
  ext i
  rw [coeff_reflect, coeff_reciprocalWeilPoly]
  by_cases hi : i ≤ 2 * g
  · simp [revAt_le hi, hi]
  · have hlt : 2 * g < i := Nat.lt_of_not_ge hi
    simp [hi, revAt_eq_self_of_lt hlt, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt)]

/-- Over any field $K$, for $P \in \mathbb{Z}[X]$ of degree at most $2g$ and $z \in K^\times$,
evaluating `P.reflect (2 * g)` at $z$ realizes the Weil reversal $z^{2g} P(1 / z)$. -/
theorem aeval_reflect_two_mul {K : Type*} [Field K] (g : ℕ) {P : ℤ[X]}
    (hdeg : P.natDegree ≤ 2 * g) {z : K} (hz : z ≠ 0) :
    aeval z (P.reflect (2 * g)) = z ^ (2 * g) * aeval (1 / z) P := by
  let : Invertible (1 / z) := invertibleOfNonzero (one_div_ne_zero hz)
  have hinv : (⅟(1 / z) : K) = z := by rw [invOf_eq_inv, one_div, inv_inv]
  have hev := congrArg (· * z ^ (2 * g))
    (eval₂_reflect_mul_pow (algebraMap ℤ K) (1 / z) (2 * g) P hdeg)
  rw [hinv, ← aeval_def, ← aeval_def, mul_assoc, ← mul_pow, one_div_mul_cancel hz,
    one_pow, mul_one, mul_comm (aeval (1 / z) P) (z ^ (2 * g))] at hev
  exact hev

/-- If $P \in \mathbb{Z}[X]$ has degree at most $2g$ and constant term $P(0) = 1$, then its
degree-$2g$ reflection `P.reflect (2 * g)` has exact degree $2g$. -/
theorem natDegree_reflect_two_mul (g : ℕ) {P : ℤ[X]} (hdeg : P.natDegree ≤ 2 * g)
    (h0 : P.coeff 0 = 1) : (P.reflect (2 * g)).natDegree = 2 * g := by
  have hle : (P.reflect (2 * g)).natDegree ≤ 2 * g :=
    natDegree_reflect_le.trans (max_le le_rfl hdeg)
  have htop : (P.reflect (2 * g)).coeff (2 * g) = 1 := by
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, h0]
  exact le_antisymm hle (le_natDegree_of_ne_zero (htop.symm ▸ one_ne_zero))

/-- If $P \in \mathbb{Z}[X]$ has degree at most $2g$ and constant term $P(0) = 1$, then its
degree-$2g$ reflection `P.reflect (2 * g)` is monic. -/
theorem monic_reflect_two_mul (g : ℕ) {P : ℤ[X]} (hdeg : P.natDegree ≤ 2 * g)
    (h0 : P.coeff 0 = 1) : (P.reflect (2 * g)).Monic := by
  rw [Monic, leadingCoeff, natDegree_reflect_two_mul g hdeg h0, coeff_reflect,
    revAt_le le_rfl, Nat.sub_self, h0]

/-- Characterization of $q$-reciprocity of `P.reflect (2 * g)` ($\deg(P) \le 2g$) in terms of the
functional-equation coefficients of $P \in \mathbb{Z}[X]$. -/
theorem isQReciprocalPoly_reflect_two_mul_iff (q : ℤ) (g : ℕ) {P : ℤ[X]}
    (hdeg : P.natDegree ≤ 2 * g) :
    (P.reflect (2 * g)).IsQReciprocalPoly q g ↔
      P.coeff 0 = 1 ∧ ∀ i ≤ 2 * g, P.coeff (2 * g - i) * q ^ i = q ^ g * P.coeff i := by
  rw [isQReciprocalPoly_iff_coeff]
  constructor
  · rintro ⟨hmon, hd, hrec⟩
    have h0 : P.coeff 0 = 1 := by
      have h1 := hmon.coeff_natDegree
      rw [hd, coeff_reflect, revAt_le le_rfl, Nat.sub_self] at h1; exact h1
    refine ⟨h0, fun i hi ↦ ?_⟩
    simpa [coeff_reflect, revAt_le hi, revAt_le (Nat.sub_le (2 * g) i),
      Nat.sub_sub_self hi] using hrec i hi
  · rintro ⟨h0, hrec⟩
    refine ⟨monic_reflect_two_mul g hdeg h0, natDegree_reflect_two_mul g hdeg h0, fun i hi ↦ ?_⟩
    simpa [coeff_reflect, revAt_le hi, revAt_le (Nat.sub_le (2 * g) i),
      Nat.sub_sub_self hi] using hrec i hi

/-- Bridge between a zeta-function numerator $P \in \mathbb{Z}[X]$ ($\deg(P) \le 2g$) and
`Polynomial.IsWeilPolynomial` on `P.reflect (2 * g)`: the reflection yields a $q$-Weil polynomial
of genus $g$ if and only if $q > 0$, $P(0) = 1$, $P_{2g - i} q^i = q^g P_i$ for all $i \le 2g$, and
every complex root $w \in \mathbb{C}$ of $P$ satisfies $|w|^2 q = 1$. -/
theorem isWeilPolynomial_reflect_two_mul_iff (q g : ℕ) {P : ℤ[X]} (hdeg : P.natDegree ≤ 2 * g) :
    (P.reflect (2 * g)).IsWeilPolynomial q g ↔
      0 < q ∧ P.coeff 0 = 1 ∧
        (∀ i ≤ 2 * g, P.coeff (2 * g - i) * (q : ℤ) ^ i = (q : ℤ) ^ g * P.coeff i) ∧
        ∀ w : ℂ, aeval w P = 0 → Complex.normSq w * (q : ℝ) = 1 := by
  rw [isWeilPolynomial_iff, isQReciprocalPoly_reflect_two_mul_iff (q : ℤ) g hdeg]
  refine and_congr_right fun hq ↦ ⟨fun ⟨⟨h0, hpal⟩, hroots⟩ ↦ ⟨h0, hpal, fun w hw ↦ ?_⟩,
    fun ⟨h0, hpal, hroots⟩ ↦ ⟨⟨h0, hpal⟩, fun z hz ↦ ?_⟩⟩
  · have hw0 : w ≠ 0 := by
      rintro rfl
      rw [aeval_def, eval₂_at_zero, h0, map_one] at hw; exact one_ne_zero hw
    have hz_zero : aeval (1 / w) (P.reflect (2 * g)) = 0 := by
      rw [aeval_reflect_two_mul g hdeg (one_div_ne_zero hw0), one_div_one_div, hw, mul_zero]
    have hns := hroots (1 / w) hz_zero
    rw [one_div, map_inv₀] at hns
    rw [← hns, mul_inv_cancel₀ (Complex.normSq_pos.mpr hw0).ne']
  · have hz0 : z ≠ 0 := by
      rintro rfl
      have htop := hpal (2 * g) le_rfl
      rw [Nat.sub_self, h0, one_mul] at htop
      have h2g : P.coeff (2 * g) = (q : ℤ) ^ g :=
        mul_left_cancel₀ (pow_ne_zero g (Nat.cast_ne_zero.mpr hq.ne'))
          (htop.symm.trans (by rw [two_mul, pow_add]))
      rw [aeval_def, eval₂_at_zero, coeff_reflect, revAt_zero, h2g, map_pow, map_natCast] at hz
      exact pow_ne_zero g (Nat.cast_ne_zero.mpr hq.ne') hz
    rw [aeval_reflect_two_mul g hdeg hz0] at hz
    have hw := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero (2 * g) hz0)
    have hmul := hroots (1 / z) hw
    rw [one_div, map_inv₀] at hmul; exact (inv_mul_eq_one₀ (Complex.normSq_pos.mpr hz0).ne').mp hmul

/-- Conversely, for any $q$-Weil polynomial $f \in \mathbb{Z}[X]$ of genus $g$, its zeta numerator
$P = f.\mathrm{reflect}(2g)$ has exact degree $2g$. -/
theorem natDegree_reflect_two_mul_of_isWeilPolynomial {q g : ℕ} {f : ℤ[X]}
    (hf : f.IsWeilPolynomial q g) : (f.reflect (2 * g)).natDegree = 2 * g := by
  have hle : (f.reflect (2 * g)).natDegree ≤ 2 * g :=
    natDegree_reflect_le.trans (max_le le_rfl hf.isQReciprocalPoly.natDegree_eq.le)
  have htop : (f.reflect (2 * g)).coeff (2 * g) = (q : ℤ) ^ g := by
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, hf.isQReciprocalPoly.coeff_zero_eq_pow]
  exact le_antisymm hle (le_natDegree_of_ne_zero
    (htop.symm ▸ pow_ne_zero g (Nat.cast_ne_zero.mpr hf.pos.ne')))

/-- For any $q$-Weil polynomial $f \in \mathbb{Z}[X]$ of genus $g$, its zeta numerator
$P = f.\mathrm{reflect}(2g)$ has constant term $P(0) = 1$. -/
theorem coeff_zero_reflect_two_mul_of_isWeilPolynomial {q g : ℕ} {f : ℤ[X]}
    (hf : f.IsWeilPolynomial q g) : (f.reflect (2 * g)).coeff 0 = 1 := by
  rw [coeff_reflect, revAt_zero, hf.isQReciprocalPoly.coeff_two_mul_eq_one]

/-- Reversing the zeta numerator $P = f.\mathrm{reflect}(2g)$ of a $q$-Weil polynomial $f$ of genus
$g$ via `Polynomial.reverse` or `Polynomial.reflect (2 * g)` recovers $f$. -/
theorem reflect_reflect_two_mul_of_isWeilPolynomial {q g : ℕ} {f : ℤ[X]}
    (hf : f.IsWeilPolynomial q g) :
    f.reverse.reflect (2 * g) = f ∧ (f.reflect (2 * g)).reverse = f :=
  ⟨by rw [reverse, hf.isQReciprocalPoly.natDegree_eq, reflect_reflect],
    by rw [reverse, natDegree_reflect_two_mul_of_isWeilPolynomial hf, reflect_reflect]⟩

/-- Degree-$2g$ Joukowsky--Weil lift $\sum_{k=0}^g c_k (X^2 + q)^k X^{g - k} \in \mathbb{Z}[X]$ of
$h(X) = \sum_k c_k X^k \in \mathbb{Z}[X]$ with respect to $q, g \in \mathbb{N}$. -/
noncomputable def weilLiftPoly (q g : ℕ) (h : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range (g + 1), C (h.coeff k) * (X ^ 2 + C (q : ℤ)) ^ k * X ^ (g - k)

/-- Definitional sum expansion of `Polynomial.weilLiftPoly`. -/
lemma weilLiftPoly_def (q g : ℕ) (h : ℤ[X]) :
    weilLiftPoly q g h =
      ∑ k ∈ Finset.range (g + 1), C (h.coeff k) * (X ^ 2 + C (q : ℤ)) ^ k * X ^ (g - k) := rfl

/-- The Joukowsky--Weil lift `Polynomial.weilLiftPoly` of the zero polynomial is zero. -/
@[simp, grind =] lemma weilLiftPoly_zero_right (q g : ℕ) : weilLiftPoly q g 0 = 0 := by
  simp [weilLiftPoly_def]

private lemma weilLiftPoly_add (q g : ℕ) (h₁ h₂ : ℤ[X]) :
    weilLiftPoly q g (h₁ + h₂) = weilLiftPoly q g h₁ + weilLiftPoly q g h₂ := by
  simp only [weilLiftPoly_def, coeff_add, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma weilLiftPoly_sub (q g : ℕ) (h₁ h₂ : ℤ[X]) :
    weilLiftPoly q g (h₁ - h₂) = weilLiftPoly q g h₁ - weilLiftPoly q g h₂ := by
  simp only [weilLiftPoly_def, coeff_sub, map_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma weilLiftPoly_C_mul_X_pow (q g : ℕ) (c : ℤ) {k : ℕ} (hk : k ≤ g) :
    weilLiftPoly q g (C c * X ^ k) = C c * (X ^ 2 + C (q : ℤ)) ^ k * X ^ (g - k) := by
  rw [weilLiftPoly_def, Finset.sum_eq_single k]
  · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one]
  · intro j _ hjk; rw [coeff_C_mul, coeff_X_pow]; simp [hjk]
  · exact fun hk_not ↦ (hk_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

private lemma weilLiftPoly_of_le (q : ℕ) {g₁ g₂ : ℕ} (hle : g₁ ≤ g₂) {h : ℤ[X]}
    (hdeg : h.natDegree ≤ g₁) :
    weilLiftPoly q g₂ h = X ^ (g₂ - g₁) * weilLiftPoly q g₁ h := by
  rw [weilLiftPoly_def, weilLiftPoly_def,
    ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hle 1)), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ g₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show g₂ - k = (g₂ - g₁) + (g₁ - k) by omega, pow_add]; ring
  · intro k _ hnot
    simp only [Finset.mem_range, not_lt] at hnot
    simp [coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < k)]

/-- Over any commutative ring $A$, if $z, w \in A$ satisfy $z w = q$ and $\deg(h) \le g$, then
evaluating `Polynomial.weilLiftPoly` at $z$ gives $z^g h(z + w)$. -/
theorem aeval_weilLiftPoly_of_mul_eq {A : Type*} [CommRing A] (q g : ℕ) {h : ℤ[X]}
    (hdeg : h.natDegree ≤ g) {z w : A} (hzw : z * w = (q : A)) :
    aeval z (weilLiftPoly q g h) = z ^ g * aeval (z + w) h := by
  rw [weilLiftPoly_def, map_sum, aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eq_intCast, map_mul, map_pow, map_add, map_intCast, map_natCast, aeval_X,
    zsmul_eq_mul]
  have hz2 : z ^ 2 + (q : A) = z * (z + w) := by rw [← hzw]; ring
  rw [hz2, mul_pow]
  calc (h.coeff k : A) * (z ^ k * (z + w) ^ k) * z ^ (g - k)
      = (h.coeff k : A) * (z ^ k * z ^ (g - k)) * (z + w) ^ k := by ring
    _ = z ^ g * ((h.coeff k : A) * (z + w) ^ k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]; ring

/-- Over any field $K$, for $z \ne 0$ and $\deg(h) \le g$, evaluating `Polynomial.weilLiftPoly`
at $z$ satisfies $(\mathrm{weilLiftPoly}\ q\ g\ h)(z) = z^g h(z + q / z)$. -/
theorem aeval_weilLiftPoly {K : Type*} [Field K] (q g : ℕ) {h : ℤ[X]}
    (hdeg : h.natDegree ≤ g) {z : K} (hz : z ≠ 0) :
    aeval z (weilLiftPoly q g h) = z ^ g * aeval (z + (q : K) / z) h :=
  aeval_weilLiftPoly_of_mul_eq q g hdeg (mul_div_cancel₀ (q : K) hz)

private lemma monic_weilLiftPoly_basis (q g k : ℕ) :
    ((X ^ 2 + C (q : ℤ)) ^ k * X ^ (g - k)).Monic :=
  ((monic_X_pow_add_C (q : ℤ) two_ne_zero).pow k).mul (monic_X_pow (g - k))

private lemma natDegree_weilLiftPoly_basis (q g : ℕ) {k : ℕ} (hk : k ≤ g) :
    ((X ^ 2 + C (q : ℤ)) ^ k * X ^ (g - k)).natDegree = g + k := by
  have hX2 : (X ^ 2 + C (q : ℤ)).Monic := monic_X_pow_add_C (q : ℤ) two_ne_zero
  rw [(hX2.pow k).natDegree_mul (monic_X_pow (g - k)), hX2.natDegree_pow,
    natDegree_X_pow_add_C, natDegree_X_pow]
  omega

private lemma natDegree_weilLiftPoly_term_le (q g k : ℕ) (h : ℤ[X]) (hk : k ≤ g) :
    (C (h.coeff k) * (X ^ 2 + C (q : ℤ)) ^ k * X ^ (g - k)).natDegree ≤ g + k := by
  rw [mul_assoc]; exact (natDegree_C_mul_le _ _).trans (natDegree_weilLiftPoly_basis q g hk).le

/-- For any $q, g \in \mathbb{N}$ and $h \in \mathbb{Z}[X]$, $\deg(\Lambda_{q, g}(h)) \le 2g$. -/
theorem natDegree_weilLiftPoly_le (q g : ℕ) (h : ℤ[X]) :
    (weilLiftPoly q g h).natDegree ≤ 2 * g := by
  rw [weilLiftPoly_def]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk ↦ (natDegree_weilLiftPoly_term_le q g k h
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans ?_⟩
  have := Finset.mem_range.mp hk; omega

private lemma coeff_weilLiftPoly_add_self_of_natDegree_le (q g : ℕ) {h : ℤ[X]} {d : ℕ}
    (hdg : d ≤ g) (hdeg : h.natDegree ≤ d) : (weilLiftPoly q g h).coeff (g + d) = h.coeff d := by
  rw [weilLiftPoly_def, finsetSum_coeff, Finset.sum_eq_single d]
  · have hm := monic_weilLiftPoly_basis q g d
    have hd := natDegree_weilLiftPoly_basis q g hdg
    rw [mul_assoc, coeff_C_mul, ← hd, hm.coeff_natDegree, mul_one]
  · intro k hk hkd
    have hk_le : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases lt_or_gt_of_ne hkd with hlt | hgt
    · exact coeff_eq_zero_of_natDegree_lt
        ((natDegree_weilLiftPoly_term_le q g k h hk_le).trans_lt (by omega))
    · simp [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt)]
  · exact fun hd_not ↦ (hd_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hdg))).elim

/-- For monic $h \in \mathbb{Z}[X]$ of degree $g$, `Polynomial.weilLiftPoly` has degree $2g$. -/
theorem natDegree_weilLiftPoly (q : ℕ) {g : ℕ} {h : ℤ[X]} (hmon : h.Monic)
    (hdeg : h.natDegree = g) : (weilLiftPoly q g h).natDegree = 2 * g := by
  have htop : (weilLiftPoly q g h).coeff (2 * g) = 1 := by
    rw [two_mul, coeff_weilLiftPoly_add_self_of_natDegree_le q g le_rfl hdeg.le, ← hdeg,
      hmon.coeff_natDegree]
  exact le_antisymm (natDegree_weilLiftPoly_le q g h)
    (le_natDegree_of_ne_zero (htop.symm ▸ one_ne_zero))

/-- If $h \in \mathbb{Z}[X]$ is monic of degree $g$, then `Polynomial.weilLiftPoly` is monic. -/
theorem monic_weilLiftPoly (q : ℕ) {g : ℕ} {h : ℤ[X]} (hmon : h.Monic)
    (hdeg : h.natDegree = g) : (weilLiftPoly q g h).Monic := by
  rw [Monic, leadingCoeff, natDegree_weilLiftPoly q hmon hdeg, two_mul,
    coeff_weilLiftPoly_add_self_of_natDegree_le q g le_rfl hdeg.le, ← hdeg, hmon.coeff_natDegree]

/-- Constant term `(weilLiftPoly q g h).coeff 0 = h.coeff g * q ^ g`. -/
lemma coeff_zero_weilLiftPoly (q g : ℕ) (h : ℤ[X]) :
    (weilLiftPoly q g h).coeff 0 = h.coeff g * (q : ℤ) ^ g := by
  rw [weilLiftPoly_def, Finset.sum_range_succ, coeff_add]
  have hlow : (∑ k ∈ Finset.range g,
      C (h.coeff k) * (X ^ 2 + C (q : ℤ)) ^ k * X ^ (g - k)).coeff 0 = 0 := by
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hgk_ne : g - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hgk_ne
    rw [hm, pow_succ X m, ← mul_assoc, coeff_mul_X_zero]
  rw [hlow, zero_add, Nat.sub_self, pow_zero, mul_one, coeff_C_mul, coeff_zero_eq_eval_zero]
  simp

/-- Two integer polynomials agreeing on every nonzero complex number are equal. -/
lemma eq_of_forall_ne_zero_complex_aeval_eq {P₁ P₂ : ℤ[X]}
    (h : ∀ z : ℂ, z ≠ 0 → aeval z P₁ = aeval z P₂) : P₁ = P₂ := by
  apply Polynomial.map_injective (algebraMap ℤ ℂ) (algebraMap ℤ ℂ).injective_int
  refine eq_of_infinite_eval_eq _ _
    ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono fun z hz ↦ ?_)
  simpa only [Set.mem_ofPred_eq, eval_map, ← aeval_def] using h z hz.2

/-- Every polynomial in the image of `Polynomial.weilLiftPoly` on $\{h \mid \deg(h) \le g\}$
satisfies the $q$-reciprocity functional equation of genus $g$. -/
theorem reciprocalWeilPoly_weilLiftPoly (q g : ℕ) {h : ℤ[X]} (hdeg : h.natDegree ≤ g) :
    reciprocalWeilPoly (q : ℤ) g (weilLiftPoly q g h) =
      C ((q : ℤ) ^ g) * weilLiftPoly q g h := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rcases eq_or_ne g 0 with rfl | hg0
    · ext i
      rcases i with _ | i
      · simp [coeff_reciprocalWeilPoly, weilLiftPoly_def]
      · have hlt : (weilLiftPoly 0 0 h).natDegree < i + 1 := by
          have := natDegree_weilLiftPoly_le 0 0 h; omega
        simp [coeff_reciprocalWeilPoly, coeff_eq_zero_of_natDegree_lt hlt]
    · ext i
      simp only [Nat.cast_zero, zero_pow hg0, map_zero, zero_mul, coeff_zero,
        coeff_reciprocalWeilPoly]
      split_ifs with hi
      · rcases eq_or_lt_of_le hi with rfl | hlt
        · simp [coeff_zero_weilLiftPoly, zero_pow hg0]
        · simp [zero_pow (by omega : 2 * g - i ≠ 0)]
      · rfl
  · refine eq_of_forall_ne_zero_complex_aeval_eq fun w hw0 ↦ ?_
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
    set z : ℂ := (q : ℂ) / w
    have hz0 : z ≠ 0 := div_ne_zero hq_ne hw0
    have hzw : z * w = (q : ℂ) := div_mul_cancel₀ _ hw0
    have hmap_rec : (reciprocalWeilPoly (q : ℤ) g (weilLiftPoly q g h)).map (algebraMap ℤ ℂ) =
        reciprocalWeilPoly (q : ℂ) g ((weilLiftPoly q g h).map (algebraMap ℤ ℂ)) := by
      ext i
      simp [coeff_reciprocalWeilPoly]
    rw [aeval_def, ← eval_map, hmap_rec,
      eval_reciprocalWeilPoly_right (q : ℂ) g _
        (natDegree_map_le.trans (natDegree_weilLiftPoly_le q g h)) hzw,
      eval_map, ← aeval_def]
    simp only [map_mul, map_pow, map_natCast]
    rw [aeval_weilLiftPoly q g hdeg hz0, aeval_weilLiftPoly q g hdeg hw0,
      div_div_cancel₀ hq_ne, add_comm z w]
    have hzg : w ^ (2 * g) * z ^ g = (q : ℂ) ^ g * w ^ g := by
      have hpow : w ^ (2 * g) * z ^ g = (z * w) ^ g * w ^ g := by
        rw [mul_pow, two_mul, pow_add]; ring
      rw [hpow, hzw]
    rw [← mul_assoc, hzg, mul_assoc]

/-- If $h \in \mathbb{Z}[X]$ is monic of degree $g$, then `Polynomial.weilLiftPoly` is a monic
$q$-reciprocal polynomial of genus $g$. -/
theorem isQReciprocalPoly_weilLiftPoly (q : ℕ) {g : ℕ} {h : ℤ[X]} (hmon : h.Monic)
    (hdeg : h.natDegree = g) : (weilLiftPoly q g h).IsQReciprocalPoly (q : ℤ) g := by
  rw [isQReciprocalPoly_iff]
  exact ⟨monic_weilLiftPoly q hmon hdeg, natDegree_weilLiftPoly q hmon hdeg,
    reciprocalWeilPoly_weilLiftPoly q g hdeg.le⟩

/-- Multiplicativity of `Polynomial.weilLiftPoly`: for $\deg(h_1) \le g_1$ and $\deg(h_2) \le g_2$,
$\Lambda_{q, g_1 + g_2}(h_1 h_2) = \Lambda_{q, g_1}(h_1) \Lambda_{q, g_2}(h_2)$. -/
theorem weilLiftPoly_mul (q : ℕ) {g₁ g₂ : ℕ} {h₁ h₂ : ℤ[X]}
    (hdeg₁ : h₁.natDegree ≤ g₁) (hdeg₂ : h₂.natDegree ≤ g₂) :
    weilLiftPoly q (g₁ + g₂) (h₁ * h₂) = weilLiftPoly q g₁ h₁ * weilLiftPoly q g₂ h₂ := by
  refine eq_of_forall_ne_zero_complex_aeval_eq fun z hz0 ↦ ?_
  rw [map_mul, aeval_weilLiftPoly q (g₁ + g₂) (natDegree_mul_le.trans (Nat.add_le_add hdeg₁ hdeg₂))
    hz0, aeval_weilLiftPoly q g₁ hdeg₁ hz0, aeval_weilLiftPoly q g₂ hdeg₂ hz0, pow_add, map_mul]
  ring

/-- Injectivity of `Polynomial.weilLiftPoly` on polynomials of degree at most $g$. -/
theorem eq_of_weilLiftPoly_eq (q g : ℕ) {h₁ h₂ : ℤ[X]}
    (hdeg₁ : h₁.natDegree ≤ g) (hdeg₂ : h₂.natDegree ≤ g)
    (heq : weilLiftPoly q g h₁ = weilLiftPoly q g h₂) : h₁ = h₂ := by
  by_contra hne
  have hsub_ne : h₁ - h₂ ≠ 0 := sub_ne_zero.mpr hne
  set d := (h₁ - h₂).natDegree
  have hdg : d ≤ g := (natDegree_sub_le h₁ h₂).trans (max_le hdeg₁ hdeg₂)
  have hc0 : (weilLiftPoly q g (h₁ - h₂)).coeff (g + d) = 0 := by
    rw [weilLiftPoly_sub, heq, sub_self, coeff_zero]
  rw [coeff_weilLiftPoly_add_self_of_natDegree_le q g hdg le_rfl] at hc0
  exact (leadingCoeff_ne_zero.mpr hsub_ne) hc0

/-- `Polynomial.weilLiftPoly` is injective on $\{h \in \mathbb{Z}[X] \mid \deg(h) \le g\}$. -/
theorem injOn_weilLiftPoly (q g : ℕ) :
    Set.InjOn (weilLiftPoly q g) {h : ℤ[X] | h.natDegree ≤ g} :=
  fun _ h₁ _ h₂ heq ↦ eq_of_weilLiftPoly_eq q g h₁ h₂ heq

/-- Product compatibility ($h = h_1 h_2 \leftrightarrow f = f_1 f_2$) for
`Polynomial.weilLiftPoly` on polynomials of bounded degrees $g_1 + g_2$, $g_1$, and $g_2$. -/
theorem weilLiftPoly_eq_mul_iff (q : ℕ) {g₁ g₂ : ℕ} {h h₁ h₂ : ℤ[X]}
    (hdeg : h.natDegree ≤ g₁ + g₂) (hdeg₁ : h₁.natDegree ≤ g₁) (hdeg₂ : h₂.natDegree ≤ g₂) :
    h = h₁ * h₂ ↔
      weilLiftPoly q (g₁ + g₂) h = weilLiftPoly q g₁ h₁ * weilLiftPoly q g₂ h₂ := by
  refine ⟨fun heq ↦ heq ▸ weilLiftPoly_mul q hdeg₁ hdeg₂, fun heq ↦ ?_⟩
  exact eq_of_weilLiftPoly_eq q (g₁ + g₂) hdeg
    (natDegree_mul_le.trans (Nat.add_le_add hdeg₁ hdeg₂))
    (heq.trans (weilLiftPoly_mul q hdeg₁ hdeg₂).symm)

private lemma dvd_of_dvd_X_pow_mul_of_eval_zero_ne_zero {P F : ℤ[X]} (hP0 : P.eval 0 ≠ 0) :
    ∀ m : ℕ, P ∣ X ^ m * F → P ∣ F
  | 0, h => by rwa [pow_zero, one_mul] at h
  | m + 1, ⟨U, hU⟩ => by
    have hev : P.eval 0 * U.eval 0 = 0 := by simpa [pow_succ'] using (congrArg (eval 0) hU).symm
    obtain ⟨V, rfl⟩ := X_dvd_iff.mpr
      (coeff_zero_eq_eval_zero U ▸ (mul_eq_zero.mp hev).resolve_left hP0)
    have hcancel : X * (X ^ m * F) = X * (P * V) := by
      have hpow : X * (X ^ m * F) = X ^ (m + 1) * F := by
        rw [pow_succ']; ring
      rw [hpow, hU]; ring
    exact dvd_of_dvd_X_pow_mul_of_eval_zero_ne_zero hP0 m ⟨V, mul_left_cancel₀ X_ne_zero hcancel⟩

/-- Divisibility preservation and reflection for `Polynomial.weilLiftPoly`: for $q > 0$ and
monic polynomials $h_1, h_2 \in \mathbb{Z}[X]$ of degrees $g_1, g_2$, one has $h_1 \mid h_2$ if
and only if $\mathrm{weilLiftPoly}\ q\ g_1\ h_1 \mid \mathrm{weilLiftPoly}\ q\ g_2\ h_2$. -/
theorem dvd_iff_weilLiftPoly_dvd {q g₁ g₂ : ℕ} (hq : 0 < q) {h₁ h₂ : ℤ[X]}
    (hmon₁ : h₁.Monic) (hmon₂ : h₂.Monic) (hdeg₁ : h₁.natDegree = g₁)
    (hdeg₂ : h₂.natDegree = g₂) : h₁ ∣ h₂ ↔ weilLiftPoly q g₁ h₁ ∣ weilLiftPoly q g₂ h₂ := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu0 : u ≠ 0 := right_ne_zero_of_mul hmon₂.ne_zero
    have hg_eq : g₂ = g₁ + u.natDegree := by rw [← hdeg₁, ← hdeg₂, hmon₁.natDegree_mul' hu0]
    rw [hg_eq, weilLiftPoly_mul q hdeg₁.le le_rfl]; exact dvd_mul_right _ _
  · intro hdvd
    have hmP₂ := monic_weilLiftPoly q hmon₂ hdeg₂
    have hdP₁ := natDegree_weilLiftPoly q hmon₁ hdeg₁
    have hdP₂ := natDegree_weilLiftPoly q hmon₂ hdeg₂
    have hg_le : g₁ ≤ g₂ := by
      have := natDegree_le_of_dvd hdvd hmP₂.ne_zero; omega
    set Q := h₂ /ₘ h₁
    set R := h₂ %ₘ h₁
    have hdiv_alg : R + h₁ * Q = h₂ := modByMonic_add_div h₂ h₁
    by_cases hR0 : R = 0
    · exact (modByMonic_eq_zero_iff_dvd hmon₁).mp hR0
    · exfalso
      have hR_lt : R.natDegree < g₁ :=
        hdeg₁ ▸ natDegree_modByMonic_lt h₂ hmon₁ fun h1 ↦ hR0 (by simp [R, h1])
      have hQ_le : Q.natDegree ≤ g₂ - g₁ := by
        by_cases hQ0 : Q = 0
        · simp [hQ0]
        · have hmul_deg : (h₁ * Q).natDegree = g₁ + Q.natDegree := by
            rw [hmon₁.natDegree_mul' hQ0, hdeg₁]
          have hsum_deg : (h₁ * Q + R).natDegree = g₁ + Q.natDegree := by
            rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hmul_deg]
          rw [add_comm, hdiv_alg, hdeg₂] at hsum_deg; omega
      have hdecomp : weilLiftPoly q g₂ h₂ =
          weilLiftPoly q g₁ h₁ * weilLiftPoly q (g₂ - g₁) Q + weilLiftPoly q g₂ R := by
        rw [← hdiv_alg, add_comm R, weilLiftPoly_add]
        congr 1
        conv_lhs => rw [show g₂ = g₁ + (g₂ - g₁) by omega]
        exact weilLiftPoly_mul q hdeg₁.le hQ_le
      have hdvd_R : weilLiftPoly q g₁ h₁ ∣ weilLiftPoly q g₂ R := by
        rw [hdecomp] at hdvd; exact (dvd_add_right (dvd_mul_right _ _)).mp hdvd
      set d := R.natDegree
      rw [weilLiftPoly_of_le q (by omega : d ≤ g₂) le_rfl] at hdvd_R
      have hP₁_zero : (weilLiftPoly q g₁ h₁).eval 0 ≠ 0 := by
        have htop₁ : h₁.coeff g₁ = 1 := by
          rw [← hdeg₁]; exact hmon₁.coeff_natDegree
        rw [← coeff_zero_eq_eval_zero, coeff_zero_weilLiftPoly, htop₁, one_mul]
        exact pow_ne_zero g₁ (Nat.cast_ne_zero.mpr hq.ne')
      have hdvd_F := dvd_of_dvd_X_pow_mul_of_eval_zero_ne_zero hP₁_zero (g₂ - d) hdvd_R
      have hF_ne : weilLiftPoly q d R ≠ 0 := fun hF0 ↦
        hR0 (eq_of_weilLiftPoly_eq q d le_rfl (Nat.zero_le d)
          (hF0.trans (weilLiftPoly_zero_right q d).symm))
      have := natDegree_le_of_dvd hdvd_F hF_ne
      have := natDegree_weilLiftPoly_le q d R; omega

/-- Recursive unitriangular elimination step extracting the coefficients of $h \in \mathbb{Z}[X]$
from the upper-half coefficients of $f = \mathrm{weilLiftPoly}\ q\ g\ h$. -/
noncomputable def realWeilDescentStep (q g : ℕ) : ℕ → ℤ[X] → ℤ[X]
  | 0, rem => C (rem.coeff g)
  | k + 1, rem =>
    let c := rem.coeff (g + (k + 1))
    C c * X ^ (k + 1) +
      realWeilDescentStep q g k
        (rem - C c * (X ^ 2 + C (q : ℤ)) ^ (k + 1) * X ^ (g - (k + 1)))

/-- Base step ($k = 0$) of `Polynomial.realWeilDescentStep`: returns the degree-$g$ coefficient. -/
@[simp, grind =] lemma realWeilDescentStep_zero (q g : ℕ) (rem : ℤ[X]) :
    realWeilDescentStep q g 0 rem = C (rem.coeff g) := rfl

/-- Inductive step ($k + 1$) of `Polynomial.realWeilDescentStep`: peels off the degree-$g + k + 1$
basis term and recurses on the reduced remainder. -/
@[simp, grind =] lemma realWeilDescentStep_succ (q g k : ℕ) (rem : ℤ[X]) :
    realWeilDescentStep q g (k + 1) rem =
      C (rem.coeff (g + (k + 1))) * X ^ (k + 1) +
        realWeilDescentStep q g k
          (rem - C (rem.coeff (g + (k + 1))) * (X ^ 2 + C (q : ℤ)) ^ (k + 1) *
            X ^ (g - (k + 1))) := rfl

/-- Real-Weil descent operator extracting $h \in \mathbb{Z}[X]$ ($\deg \le g$) from $f$. -/
noncomputable def realWeilDescentPoly (q g : ℕ) (f : ℤ[X]) : ℤ[X] := realWeilDescentStep q g g f

/-- Definitional unfolding of `Polynomial.realWeilDescentPoly` via `realWeilDescentStep`. -/
lemma realWeilDescentPoly_def (q g : ℕ) (f : ℤ[X]) :
    realWeilDescentPoly q g f = realWeilDescentStep q g g f := rfl

private lemma natDegree_realWeilDescentStep_le (q g : ℕ) :
    ∀ (m : ℕ) (rem : ℤ[X]), (realWeilDescentStep q g m rem).natDegree ≤ m
  | 0, _ => by simp
  | k + 1, _ => by
    rw [realWeilDescentStep_succ]; exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by simp))
      ((natDegree_realWeilDescentStep_le q g k _).trans (Nat.le_succ k)))

/-- For any $q, g \in \mathbb{N}$ and $f \in \mathbb{Z}[X]$, $\deg(\Delta_{q, g}(f)) \le g$. -/
theorem natDegree_realWeilDescentPoly_le (q g : ℕ) (f : ℤ[X]) :
    (realWeilDescentPoly q g f).natDegree ≤ g :=
  natDegree_realWeilDescentStep_le q g g f

private lemma coeff_sub_weilLiftPoly_realWeilDescentStep_eq_zero (q g : ℕ) :
    ∀ {m : ℕ}, m ≤ g → ∀ {rem : ℤ[X]}, (∀ i, g + m < i → rem.coeff i = 0) →
      ∀ {i : ℕ}, g ≤ i →
      (rem - weilLiftPoly q g (realWeilDescentStep q g m rem)).coeff i = 0
  | 0, hm, rem, hhi, i, hgi => by
    rw [realWeilDescentStep_zero, ← mul_one (C (rem.coeff g)), ← pow_zero X,
      weilLiftPoly_C_mul_X_pow q g _ hm, pow_zero, mul_one, Nat.sub_zero, coeff_sub,
      coeff_C_mul, coeff_X_pow]
    rcases eq_or_lt_of_le hgi with rfl | hgt
    · simp
    · simp [hhi i (by omega), hgt.ne']
  | k + 1, hm, rem, hhi, i, hgi => by
    rw [realWeilDescentStep_succ, weilLiftPoly_add, weilLiftPoly_C_mul_X_pow q g _ hm,
      sub_add_eq_sub_sub]
    refine coeff_sub_weilLiftPoly_realWeilDescentStep_eq_zero q g (Nat.le_of_succ_le hm)
      (fun j hj ↦ ?_) hgi
    have hm_b := monic_weilLiftPoly_basis q g (k + 1)
    have hd_b := natDegree_weilLiftPoly_basis q g hm
    rw [coeff_sub, mul_assoc, coeff_C_mul]
    rcases eq_or_lt_of_le (show g + (k + 1) ≤ j by omega) with hjeq | hgt
    · subst hjeq
      rw [← hd_b, hm_b.coeff_natDegree, mul_one, sub_self]
    · have hb0 : ((X ^ 2 + C (q : ℤ)) ^ (k + 1) * X ^ (g - (k + 1))).coeff j = 0 :=
        coeff_eq_zero_of_natDegree_lt (hd_b ▸ hgt)
      rw [hhi j hgt, hb0, mul_zero, sub_zero]

/-- Left-inverse law: `realWeilDescentPoly` recovers any $h$ ($\deg \le g$) from `weilLiftPoly`. -/
theorem realWeilDescentPoly_weilLiftPoly (q g : ℕ) {h : ℤ[X]} (hdeg : h.natDegree ≤ g) :
    realWeilDescentPoly q g (weilLiftPoly q g h) = h := by
  set f := weilLiftPoly q g h
  set h' := realWeilDescentPoly q g f
  have hhi : ∀ i, g + g < i → f.coeff i = 0 := fun i hi ↦
    coeff_eq_zero_of_natDegree_lt
      ((natDegree_weilLiftPoly_le q g h).trans_lt (by omega : 2 * g < i))
  have hzero_ge : ∀ i, g ≤ i → (weilLiftPoly q g (h - h')).coeff i = 0 := fun i hgi ↦ by
    rw [weilLiftPoly_sub]
    exact coeff_sub_weilLiftPoly_realWeilDescentStep_eq_zero q g le_rfl hhi hgi
  by_contra hne
  have hdiff_ne : h - h' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  set d := (h - h').natDegree
  have hdg : d ≤ g := (natDegree_sub_le h h').trans
    (max_le hdeg (natDegree_realWeilDescentPoly_le q g f))
  have hc := hzero_ge (g + d) (Nat.le_add_right g d)
  rw [coeff_weilLiftPoly_add_self_of_natDegree_le q g hdg le_rfl] at hc
  exact (leadingCoeff_ne_zero.mpr hdiff_ne) hc

/-- The real-Weil descent `Polynomial.realWeilDescentPoly` of the zero polynomial is zero. -/
@[simp, grind =]
lemma realWeilDescentPoly_zero_right (q g : ℕ) : realWeilDescentPoly q g 0 = 0 := by
  simpa only [weilLiftPoly_zero_right] using
    realWeilDescentPoly_weilLiftPoly q g (h := 0) (Nat.zero_le g)

/-- Right-inverse law on $q$-reciprocal polynomials: for $q > 0$ and any $f \in \mathbb{Z}[X]$ of
degree at most $2g$ satisfying $\widetilde{f}_{q, g} = q^g f$, `Polynomial.weilLiftPoly` applied to
`Polynomial.realWeilDescentPoly` equals $f$. -/
theorem weilLiftPoly_realWeilDescentPoly_of_reciprocal {q g : ℕ} (hq : 0 < q) {f : ℤ[X]}
    (hdeg : f.natDegree ≤ 2 * g)
    (hrec : reciprocalWeilPoly (q : ℤ) g f = C ((q : ℤ) ^ g) * f) :
    weilLiftPoly q g (realWeilDescentPoly q g f) = f := by
  set h := realWeilDescentPoly q g f
  set Δ := f - weilLiftPoly q g h
  have hhi : ∀ i, g + g < i → f.coeff i = 0 := fun i hi ↦
    coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))
  have hΔ_ge : ∀ i, g ≤ i → Δ.coeff i = 0 :=
    fun i hgi ↦ coeff_sub_weilLiftPoly_realWeilDescentStep_eq_zero q g le_rfl hhi hgi
  have hΔ_rec : reciprocalWeilPoly (q : ℤ) g Δ = C ((q : ℤ) ^ g) * Δ := by
    ext i
    have hf_i := congrArg (fun p : ℤ[X] ↦ p.coeff i) hrec
    have hh_i : (reciprocalWeilPoly (q : ℤ) g (weilLiftPoly q g h)).coeff i =
        (C ((q : ℤ) ^ g) * weilLiftPoly q g h).coeff i :=
      congrArg (fun p : ℤ[X] ↦ p.coeff i)
        (reciprocalWeilPoly_weilLiftPoly q g (natDegree_realWeilDescentPoly_le q g f))
    simp only [Δ, coeff_sub, coeff_reciprocalWeilPoly, coeff_C_mul] at hf_i hh_i ⊢
    split_ifs at hf_i hh_i ⊢ with hi
    · rw [sub_mul, hf_i, hh_i]; ring
    · linarith
  suffices hΔ0 : Δ = 0 from (sub_eq_zero.mp hΔ0).symm
  ext i
  rw [coeff_zero]
  rcases le_or_gt g i with hgi | hlt
  · exact hΔ_ge i hgi
  · have hpal := congrArg (fun p : ℤ[X] ↦ p.coeff (2 * g - i)) hΔ_rec
    have hle : 2 * g - i ≤ 2 * g := Nat.sub_le (2 * g) i
    simp only [coeff_reciprocalWeilPoly, hle, ↓reduceIte,
      Nat.sub_sub_self (by omega : i ≤ 2 * g), coeff_C_mul] at hpal
    rw [hΔ_ge (2 * g - i) (by omega), mul_zero] at hpal
    exact (mul_eq_zero.mp hpal).resolve_right (pow_ne_zero i (Nat.cast_ne_zero.mpr hq.ne'))

/-- Identity $\Lambda_{q, g}(\Delta_{q, g}(f)) = f$ for monic $q$-reciprocal $f$ ($q > 0$). -/
theorem weilLiftPoly_realWeilDescentPoly {q g : ℕ} (hq : 0 < q) {f : ℤ[X]}
    (hf : f.IsQReciprocalPoly (q : ℤ) g) :
    weilLiftPoly q g (realWeilDescentPoly q g f) = f :=
  weilLiftPoly_realWeilDescentPoly_of_reciprocal hq hf.natDegree_eq.le hf.reciprocalWeilPoly_eq

/-- For $q > 0$ and monic $q$-reciprocal $f$ of genus $g$, $\deg(\Delta_{q, g}(f)) = g$. -/
theorem natDegree_realWeilDescentPoly {q g : ℕ} (hq : 0 < q) {f : ℤ[X]}
    (hf : f.IsQReciprocalPoly (q : ℤ) g) : (realWeilDescentPoly q g f).natDegree = g := by
  have hle := natDegree_realWeilDescentPoly_le q g f
  have htop : (realWeilDescentPoly q g f).coeff g = 1 := by
    rw [← coeff_weilLiftPoly_add_self_of_natDegree_le q g le_rfl hle, ← two_mul,
      weilLiftPoly_realWeilDescentPoly hq hf, hf.coeff_two_mul_eq_one]
  exact le_antisymm hle (le_natDegree_of_ne_zero (htop.symm ▸ one_ne_zero))

/-- For $q > 0$ and monic $q$-reciprocal $f$ of genus $g$, $\Delta_{q, g}(f)$ is monic. -/
theorem monic_realWeilDescentPoly {q g : ℕ} (hq : 0 < q) {f : ℤ[X]}
    (hf : f.IsQReciprocalPoly (q : ℤ) g) : (realWeilDescentPoly q g f).Monic := by
  have hle := natDegree_realWeilDescentPoly_le q g f
  rw [Monic, leadingCoeff, natDegree_realWeilDescentPoly hq hf,
    ← coeff_weilLiftPoly_add_self_of_natDegree_le q g le_rfl hle, ← two_mul,
    weilLiftPoly_realWeilDescentPoly hq hf, hf.coeff_two_mul_eq_one]

/-- Degree bound from the Joukowsky functional identity: if $\deg(f) \le 2g$ and
$f(z) = z^g h(z + q / z)$ for all $z \in \mathbb{C}^\times$, then $\deg(h) \le g$. -/
theorem natDegree_le_of_aeval_eq_pow_mul (q g : ℕ) {f h : ℤ[X]} (hf : f.natDegree ≤ 2 * g)
    (heval : ∀ z : ℂ, z ≠ 0 → aeval z f = z ^ g * aeval (z + (q : ℂ) / z) h) :
    h.natDegree ≤ g := by
  by_contra hgt
  push Not at hgt
  set d := h.natDegree
  have hh0 : h ≠ 0 := by
    rintro rfl
    simp [d] at hgt
  have hpoly_eq : X ^ (d - g) * f = weilLiftPoly q d h := by
    refine eq_of_forall_ne_zero_complex_aeval_eq fun z hz0 ↦ ?_
    rw [map_mul, map_pow, aeval_X, heval z hz0, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hgt.le, aeval_weilLiftPoly q d le_rfl hz0]
  have hlhs_le : (X ^ (d - g) * f).natDegree ≤ d + g := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]; omega
  have hrhs_top : (weilLiftPoly q d h).coeff (2 * d) ≠ 0 := by
    rw [two_mul, coeff_weilLiftPoly_add_self_of_natDegree_le q d le_rfl le_rfl]
    exact leadingCoeff_ne_zero.mpr hh0
  have hrhs_ge : 2 * d ≤ (weilLiftPoly q d h).natDegree := le_natDegree_of_ne_zero hrhs_top
  rw [← hpoly_eq] at hrhs_ge; omega

/-- In genus $0$, the Joukowsky--Weil lift of $1 \in \mathbb{Z}[X]$ is $1$. -/
@[simp, grind =] theorem weilLiftPoly_one (q : ℕ) : weilLiftPoly q 0 1 = 1 := by
  simp [weilLiftPoly_def]

/-- In genus $1$, the Joukowsky--Weil lift of $X - a \in \mathbb{Z}[X]$ is the canonical quadratic
Weil polynomial $X^2 - a X + q$. -/
theorem weilLiftPoly_X_sub_C (q : ℕ) (a : ℤ) :
    weilLiftPoly q 1 (X - C a) = quadraticWeilPoly q a := by
  rw [weilLiftPoly_def, quadraticWeilPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (X - C a).coeff 0 = -a := by simp
  have h1 : (X - C a).coeff 1 = 1 := by
    rw [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, sub_zero]
  rw [h0, h1]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, map_neg, map_one]
  ring

/-- Compatibility of `Polynomial.weilLiftPoly` with powers: for $\deg(h) \le g$ and
$n \in \mathbb{N}$, $\Lambda_{q, n g}(h^n) = \Lambda_{q, g}(h)^n$. -/
theorem weilLiftPoly_pow (q : ℕ) {g : ℕ} {h : ℤ[X]} (hdeg : h.natDegree ≤ g) :
    ∀ n : ℕ, weilLiftPoly q (n * g) (h ^ n) = weilLiftPoly q g h ^ n
  | 0 => by simp
  | n + 1 => by
    have hpow_deg : (h ^ n).natDegree ≤ n * g := natDegree_pow_le.trans (Nat.mul_le_mul_left n hdeg)
    rw [Nat.succ_mul, pow_succ, pow_succ, weilLiftPoly_mul q hpow_deg hdeg,
      weilLiftPoly_pow q hdeg n]

/-- Squaring compatibility $\Lambda_{q, 2g}(h^2) = \Lambda_{q, g}(h)^2$ for $\deg(h) \le g$. -/
theorem weilLiftPoly_sq (q : ℕ) {g : ℕ} {h : ℤ[X]} (hdeg : h.natDegree ≤ g) :
    weilLiftPoly q (2 * g) (h ^ 2) = weilLiftPoly q g h ^ 2 :=
  weilLiftPoly_pow q hdeg 2

/-- Middle-coefficient congruence modulo $q$: for any $q, g \in \mathbb{N}$ and
$h \in \mathbb{Z}[X]$, $(\mathrm{weilLiftPoly}\ q\ g\ h)_g \equiv h(0) \pmod{q}$. -/
theorem dvd_coeff_middle_weilLiftPoly_sub_coeff_zero (q g : ℕ) (h : ℤ[X]) :
    (q : ℤ) ∣ (weilLiftPoly q g h).coeff g - h.coeff 0 := by
  rw [weilLiftPoly_def, Finset.sum_range_succ', coeff_add, finsetSum_coeff]
  simp only [Nat.sub_zero, pow_zero, mul_one, coeff_C_mul, coeff_X_pow, ↓reduceIte,
    add_sub_cancel_right]
  refine Finset.dvd_sum fun k hk ↦ ?_
  have hkg : k + 1 ≤ g := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  have hsub_eq : (X ^ 2 + C (q : ℤ)) - (X ^ 2 : ℤ[X]) = C (q : ℤ) := add_sub_cancel_left _ _
  obtain ⟨U, hU⟩ : C (q : ℤ) ∣ (X ^ 2 + C (q : ℤ)) ^ (k + 1) - (X ^ 2 : ℤ[X]) ^ (k + 1) :=
    hsub_eq ▸ sub_dvd_pow_sub_pow (X ^ 2 + C (q : ℤ)) (X ^ 2 : ℤ[X]) (k + 1)
  have hexp : (X ^ 2 : ℤ[X]) ^ (k + 1) * X ^ (g - (k + 1)) = X ^ (g + (k + 1)) := by
    rw [← pow_mul, ← pow_add, show 2 * (k + 1) + (g - (k + 1)) = g + (k + 1) by omega]
  have hterm : (X ^ 2 + C (q : ℤ)) ^ (k + 1) * X ^ (g - (k + 1)) =
      X ^ (g + (k + 1)) + C (q : ℤ) * (U * X ^ (g - (k + 1))) := by
    calc (X ^ 2 + C (q : ℤ)) ^ (k + 1) * X ^ (g - (k + 1))
        = ((X ^ 2 + C (q : ℤ)) ^ (k + 1) - (X ^ 2 : ℤ[X]) ^ (k + 1)) * X ^ (g - (k + 1)) +
            (X ^ 2 : ℤ[X]) ^ (k + 1) * X ^ (g - (k + 1)) := by ring
      _ = X ^ (g + (k + 1)) + C (q : ℤ) * (U * X ^ (g - (k + 1))) := by
          rw [hU, hexp]; ring
  have hne : g ≠ g + (k + 1) := by omega
  rw [mul_assoc, coeff_C_mul, hterm, coeff_add, coeff_X_pow]
  simp only [hne, ↓reduceIte, zero_add, coeff_C_mul]
  exact ⟨h.coeff (k + 1) * (U * X ^ (g - (k + 1))).coeff g, by ring⟩

/-- For any divisor $d \mid q$ in $\mathbb{Z}$, $d$ is coprime to
$(\mathrm{weilLiftPoly}\ q\ g\ h)_g$ if and only if $d$ is coprime to $h(0) = h_0$. -/
theorem isCoprime_coeff_middle_weilLiftPoly_iff {q g : ℕ} {d : ℤ} {h : ℤ[X]}
    (hd : d ∣ (q : ℤ)) :
    IsCoprime d ((weilLiftPoly q g h).coeff g) ↔ IsCoprime d (h.coeff 0) := by
  obtain ⟨k, hk⟩ := hd.trans (dvd_coeff_middle_weilLiftPoly_sub_coeff_zero q g h)
  have heq : (weilLiftPoly q g h).coeff g = h.coeff 0 + d * k := by linarith
  rw [heq]; exact ⟨fun ⟨u, v, huv⟩ ↦ ⟨u + v * k, v, by linear_combination huv⟩,
    fun ⟨u, v, huv⟩ ↦ ⟨u - v * k, v, by linear_combination huv⟩⟩

end WeilLift

section RealWeilPolynomial

/-- An integer polynomial $h \in \mathbb{Z}[X]$ is a *real $q$-Weil polynomial* of genus $g$ if
$q > 0$, $h$ is monic of degree $g$, and every complex root $z \in \mathbb{C}$ of $h$ is real and
satisfies $\mathrm{Re}(z)^2 \le 4q$. -/
def IsRealWeilPolynomial (q g : ℕ) (h : ℤ[X]) : Prop :=
  0 < q ∧ h.Monic ∧ h.natDegree = g ∧
    ∀ z : ℂ, aeval z h = 0 → z.im = 0 ∧ z.re ^ 2 ≤ 4 * (q : ℝ)

/-- Unfolding equivalence for `Polynomial.IsRealWeilPolynomial`. -/
@[simp, grind =] lemma isRealWeilPolynomial_iff (q g : ℕ) (h : ℤ[X]) :
    h.IsRealWeilPolynomial q g ↔
      0 < q ∧ h.Monic ∧ h.natDegree = g ∧
        ∀ z : ℂ, aeval z h = 0 → z.im = 0 ∧ z.re ^ 2 ≤ 4 * (q : ℝ) :=
  Iff.rfl

namespace IsRealWeilPolynomial

variable {q g : ℕ} {h : ℤ[X]}

/-- Base-parameter positivity $0 < q$ for a real $q$-Weil polynomial. -/
lemma pos (hh : h.IsRealWeilPolynomial q g) : 0 < q := let ⟨hq, _, _, _⟩ := hh; hq

/-- Every real $q$-Weil polynomial is monic. -/
lemma monic (hh : h.IsRealWeilPolynomial q g) : h.Monic := let ⟨_, hm, _, _⟩ := hh; hm

/-- Every real $q$-Weil polynomial of genus $g$ has natural degree $g$. -/
lemma natDegree_eq (hh : h.IsRealWeilPolynomial q g) : h.natDegree = g :=
  let ⟨_, _, hd, _⟩ := hh; hd

/-- Every complex root of a real $q$-Weil polynomial has zero imaginary part. -/
lemma im_eq_zero (hh : h.IsRealWeilPolynomial q g) {z : ℂ} (hz : aeval z h = 0) : z.im = 0 :=
  let ⟨_, _, _, hr⟩ := hh; (hr z hz).1

/-- Every complex root $z$ of a real $q$-Weil polynomial satisfies $\mathrm{Re}(z)^2 \le 4q$. -/
lemma re_sq_le (hh : h.IsRealWeilPolynomial q g) {z : ℂ} (hz : aeval z h = 0) :
    z.re ^ 2 ≤ 4 * (q : ℝ) :=
  let ⟨_, _, _, hr⟩ := hh; (hr z hz).2

end IsRealWeilPolynomial

/-- Equivalence `x ^ 2 ≤ 4 * (q : ℝ) ↔ -2 * Real.sqrt q ≤ x ∧ x ≤ 2 * Real.sqrt q`. -/
lemma real_sq_le_four_mul_iff_mem_Icc (q : ℕ) (x : ℝ) :
    x ^ 2 ≤ 4 * (q : ℝ) ↔ -2 * Real.sqrt q ≤ x ∧ x ≤ 2 * Real.sqrt q := by
  have hsq : 4 * (q : ℝ) = (2 * Real.sqrt q) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]; ring
  rw [hsq, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt q), abs_le, neg_mul]

/-- Interval characterization of `Polynomial.IsRealWeilPolynomial`: every complex root $z$ is real
and satisfies $-2\sqrt{q} \le \mathrm{Re}(z) \le 2\sqrt{q}$. -/
theorem isRealWeilPolynomial_iff_mem_Icc (q g : ℕ) (h : ℤ[X]) :
    h.IsRealWeilPolynomial q g ↔
      0 < q ∧ h.Monic ∧ h.natDegree = g ∧
        ∀ z : ℂ, aeval z h = 0 →
          z.im = 0 ∧ -2 * Real.sqrt q ≤ z.re ∧ z.re ≤ 2 * Real.sqrt q := by
  simp only [isRealWeilPolynomial_iff, real_sq_le_four_mul_iff_mem_Icc]

private lemma splits_real_iff_forall_aeval_complex_im_eq_zero {P : ℝ[X]} (hP : P ≠ 0) :
    P.Splits ↔ ∀ z : ℂ, aeval z P = 0 → z.im = 0 := by
  constructor
  · intro hsp z hz
    have hmap_ne : P.map (algebraMap ℝ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hP
    have hroot : z ∈ (P.map (algebraMap ℝ ℂ)).roots :=
      (mem_roots hmap_ne).mpr (by rwa [IsRoot.def, eval_map_algebraMap])
    rw [hsp.roots_map_of_injective (algebraMap ℝ ℂ).injective, Multiset.mem_map] at hroot
    obtain ⟨x, _, rfl⟩ := hroot
    exact Complex.ofReal_im x
  · intro him
    refine Splits.of_splits_algebraMap (IsAlgClosed.splits (P.map (algebraMap ℝ ℂ))) fun z hz ↦ ?_
    have hz0 : aeval z P = 0 := (mem_rootSet_of_ne hP).mp hz
    exact ⟨z.re, Complex.ext rfl (him z hz0).symm⟩

/-- Real-splitting characterization of `Polynomial.IsRealWeilPolynomial`: $h$ is real $q$-Weil of
genus $g$ iff $q > 0$, $h$ is monic of degree $g$, and $h_{\mathbb{R}} \in \mathbb{R}[X]$ splits
into $g$ real roots (with multiplicity) in $[-2\sqrt{q}, 2\sqrt{q}]$. -/
theorem isRealWeilPolynomial_iff_splits_real (q g : ℕ) (h : ℤ[X]) :
    h.IsRealWeilPolynomial q g ↔
      0 < q ∧ h.Monic ∧ h.natDegree = g ∧ (h.map (algebraMap ℤ ℝ)).Splits ∧
        (h.map (algebraMap ℤ ℝ)).roots.card = g ∧
        ∀ x ∈ (h.map (algebraMap ℤ ℝ)).roots,
          x ∈ Set.Icc (-2 * Real.sqrt q) (2 * Real.sqrt q) := by
  refine and_congr_right fun _ ↦ and_congr_right fun hmon ↦ and_congr_right fun hdeg ↦ ?_
  set hr : ℝ[X] := h.map (algebraMap ℤ ℝ)
  have hr_mon : hr.Monic := hmon.map (algebraMap ℤ ℝ)
  have hr_deg : hr.natDegree = g := by rw [hmon.natDegree_map, hdeg]
  have haeval_eq : ∀ z : ℂ, aeval z hr = aeval z h := fun z ↦ by
    rw [aeval_def, eval₂_map]; rfl
  have haeval_real : ∀ x : ℝ, aeval (Complex.ofReal x) hr = Complex.ofReal (hr.eval x) :=
    fun x ↦ by
      have hcoe : Complex.ofReal x = algebraMap ℝ ℂ x := rfl
      rw [hcoe, aeval_algebraMap_apply, coe_aeval_eq_eval]; rfl
  constructor
  · intro hroots
    have hsp : hr.Splits := (splits_real_iff_forall_aeval_complex_im_eq_zero hr_mon.ne_zero).mpr
      fun z hz ↦ (hroots z (haeval_eq z ▸ hz)).1
    refine ⟨hsp, hsp.natDegree_eq_card_roots.symm.trans hr_deg, fun x hx ↦ ?_⟩
    have hx_zero : aeval (Complex.ofReal x) h = 0 := by
      rw [← haeval_eq, haeval_real, (mem_roots hr_mon.ne_zero).mp hx, Complex.ofReal_zero]
    have hsq := (hroots (Complex.ofReal x) hx_zero).2
    rw [Complex.ofReal_re, real_sq_le_four_mul_iff_mem_Icc] at hsq; exact hsq
  · rintro ⟨hsp, _, hIcc⟩ z hz
    have him : z.im = 0 := (splits_real_iff_forall_aeval_complex_im_eq_zero hr_mon.ne_zero).mp
      hsp z ((haeval_eq z).symm ▸ hz)
    have hz_eq : Complex.ofReal z.re = z := by apply Complex.ext <;> simp [him]
    have hre_root : z.re ∈ hr.roots := by
      rw [mem_roots hr_mon.ne_zero, IsRoot.def]
      exact Complex.ofReal_eq_zero.mp (by rw [← haeval_real, hz_eq, haeval_eq, hz])
    exact ⟨him, (real_sq_le_four_mul_iff_mem_Icc q z.re).mpr (hIcc z.re hre_root)⟩

/-- Product and factor closure for `Polynomial.IsRealWeilPolynomial`: for monic polynomials
$h_1, h_2 \in \mathbb{Z}[X]$ of degrees $g_1, g_2$, the product $h_1 h_2$ is a real $q$-Weil
polynomial of genus $g_1 + g_2$ if and only if $h_1$ and $h_2$ are real $q$-Weil polynomials of
genera $g_1$ and $g_2$. -/
theorem mul_isRealWeilPolynomial_iff {q g₁ g₂ : ℕ} {h₁ h₂ : ℤ[X]}
    (hmon₁ : h₁.Monic) (hmon₂ : h₂.Monic) (hdeg₁ : h₁.natDegree = g₁)
    (hdeg₂ : h₂.natDegree = g₂) :
    (h₁ * h₂).IsRealWeilPolynomial q (g₁ + g₂) ↔
      h₁.IsRealWeilPolynomial q g₁ ∧ h₂.IsRealWeilPolynomial q g₂ := by
  constructor
  · intro hmul
    exact ⟨⟨hmul.pos, hmon₁, hdeg₁, fun z hz ↦
        ⟨hmul.im_eq_zero (by simp [hz]), hmul.re_sq_le (by simp [hz])⟩⟩,
      ⟨hmul.pos, hmon₂, hdeg₂, fun z hz ↦
        ⟨hmul.im_eq_zero (by simp [hz]), hmul.re_sq_le (by simp [hz])⟩⟩⟩
  · rintro ⟨hh₁, hh₂⟩
    refine ⟨hh₁.pos, hmon₁.mul hmon₂,
      by rw [hmon₁.natDegree_mul hmon₂, hdeg₁, hdeg₂], fun z hz ↦ ?_⟩
    rw [map_mul, mul_eq_zero] at hz; exact hz.elim (fun h0 ↦ ⟨hh₁.im_eq_zero h0, hh₁.re_sq_le h0⟩)
      (fun h0 ↦ ⟨hh₂.im_eq_zero h0, hh₂.re_sq_le h0⟩)

/-- Product closure of `Polynomial.IsRealWeilPolynomial` across genera $g_1 + g_2$. -/
theorem IsRealWeilPolynomial.mul {q g₁ g₂ : ℕ} {h₁ h₂ : ℤ[X]}
    (hh₁ : h₁.IsRealWeilPolynomial q g₁) (hh₂ : h₂.IsRealWeilPolynomial q g₂) :
    (h₁ * h₂).IsRealWeilPolynomial q (g₁ + g₂) :=
  (mul_isRealWeilPolynomial_iff hh₁.monic hh₂.monic hh₁.natDegree_eq hh₂.natDegree_eq).mpr
    ⟨hh₁, hh₂⟩

/-- For $q > 0$, $1 \in \mathbb{Z}[X]$ is a real $q$-Weil polynomial of genus $0$. -/
theorem isRealWeilPolynomial_one {q : ℕ} (hq : 0 < q) : (1 : ℤ[X]).IsRealWeilPolynomial q 0 :=
  ⟨hq, monic_one, natDegree_one, fun _ hz ↦ by simp at hz⟩

/-- Power closure: if $h$ is real $q$-Weil of genus $g$, then $h^n$ has genus $n g$. -/
theorem IsRealWeilPolynomial.pow {q g : ℕ} {h : ℤ[X]} (hh : h.IsRealWeilPolynomial q g) :
    ∀ n : ℕ, (h ^ n).IsRealWeilPolynomial q (n * g)
  | 0 => by
    rw [pow_zero, Nat.zero_mul]; exact isRealWeilPolynomial_one hh.pos
  | n + 1 => by
    rw [Nat.succ_mul, pow_succ]; exact (hh.pow n).mul hh

/-- Square closure: if $h$ is real $q$-Weil of genus $g$, then $h^2$ has genus $2g$. -/
theorem IsRealWeilPolynomial.sq {q g : ℕ} {h : ℤ[X]} (hh : h.IsRealWeilPolynomial q g) :
    (h ^ 2).IsRealWeilPolynomial q (2 * g) :=
  hh.pow 2

/-- Factor closure: any monic divisor $h_1$ of degree $g_1$ of a real $q$-Weil polynomial $h_2$ of
genus $g_2$ is a real $q$-Weil polynomial of genus $g_1$. -/
theorem IsRealWeilPolynomial.of_dvd {q g₁ g₂ : ℕ} {h₁ h₂ : ℤ[X]}
    (hh₂ : h₂.IsRealWeilPolynomial q g₂) (hmon₁ : h₁.Monic) (hdeg₁ : h₁.natDegree = g₁)
    (hdvd : h₁ ∣ h₂) : h₁.IsRealWeilPolynomial q g₁ := by
  rcases hdvd with ⟨u, rfl⟩
  have hu0 : u ≠ 0 := right_ne_zero_of_mul hh₂.monic.ne_zero
  have hg_eq : g₂ = g₁ + u.natDegree := by
    rw [← hh₂.natDegree_eq, hmon₁.natDegree_mul' hu0, hdeg₁]
  rw [hg_eq] at hh₂
  have hu_mon := hmon₁.of_mul_monic_left hh₂.monic
  exact ((mul_isRealWeilPolynomial_iff hmon₁ hu_mon hdeg₁ rfl).mp hh₂).1

/-- Linear characterization: $X - a \in \mathbb{Z}[X]$ is a real $q$-Weil polynomial of genus $1$
if and only if $q > 0$ and $a^2 \le 4q$. -/
theorem isRealWeilPolynomial_X_sub_C_iff (q : ℕ) (a : ℤ) :
    (X - C a).IsRealWeilPolynomial q 1 ↔ 0 < q ∧ a ^ 2 ≤ 4 * (q : ℤ) := by
  constructor
  · intro hh
    have hre := hh.re_sq_le (z := (a : ℂ)) (by simp)
    simp only [Complex.intCast_re] at hre
    exact ⟨hh.pos, by exact_mod_cast hre⟩
  · rintro ⟨hq, ha⟩
    refine ⟨hq, monic_X_sub_C a, natDegree_X_sub_C a, fun z hz ↦ ?_⟩
    rw [map_sub, aeval_X, aeval_C, eq_intCast] at hz
    obtain rfl : z = (a : ℂ) := sub_eq_zero.mp hz
    refine ⟨Complex.intCast_im a, ?_⟩
    rw [Complex.intCast_re]
    exact_mod_cast ha

/-- Linear characterization with positive sign: $X + a \in \mathbb{Z}[X]$ is a real $q$-Weil
polynomial of genus $1$ if and only if $q > 0$ and $a ^ 2 \le 4q$. -/
theorem isRealWeilPolynomial_X_add_C_iff (q : ℕ) (a : ℤ) :
    (X + C a).IsRealWeilPolynomial q 1 ↔ 0 < q ∧ a ^ 2 ≤ 4 * (q : ℤ) := by
  have heq : (X + C a : ℤ[X]) = X - C (-a) := by rw [map_neg, sub_neg_eq_add]
  rw [heq, isRealWeilPolynomial_X_sub_C_iff, neg_sq]

/-- Positive witness: for $q > 0$, $X - 1 \in \mathbb{Z}[X]$ is real $q$-Weil of genus $1$. -/
theorem isRealWeilPolynomial_X_sub_C_one {q : ℕ} (hq : 0 < q) :
    (X - C 1 : ℤ[X]).IsRealWeilPolynomial q 1 :=
  (isRealWeilPolynomial_X_sub_C_iff q 1).mpr ⟨hq, by omega⟩

/-- Boundary witness: for $q > 0$, $X^2 - 4q \in \mathbb{Z}[X]$ is real $q$-Weil of genus $2$. -/
theorem isRealWeilPolynomial_X_sq_sub_four_mul {q : ℕ} (hq : 0 < q) :
    (X ^ 2 - C (4 * (q : ℤ))).IsRealWeilPolynomial q 2 := by
  have hsub : (X ^ 2 - C (4 * (q : ℤ)) : ℤ[X]) = X ^ 2 + C (-(4 * (q : ℤ))) := by
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨hq, hsub ▸ monic_X_pow_add_C _ two_ne_zero,
    hsub ▸ natDegree_X_pow_add_C (n := 2) (r := -(4 * (q : ℤ))), fun z hz ↦ ?_⟩
  have hzq : z ^ 2 = 4 * (q : ℂ) := sub_eq_zero.mp (by simpa [map_ofNat] using hz)
  have hre : z.re ^ 2 - z.im ^ 2 = 4 * (q : ℝ) := by simpa [sq] using congrArg Complex.re hzq
  have him2 : z.re * z.im + z.im * z.re = 0 := by simpa [sq] using congrArg Complex.im hzq
  rcases mul_eq_zero.mp (by linarith : z.re * z.im = 0) with hzr0 | hzim0
  · exfalso
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    nlinarith [sq_nonneg z.im]
  · exact ⟨hzim0, by nlinarith⟩

/-- Positive witness: $X^2 - 8 \in \mathbb{Z}[X]$ is a real $2$-Weil polynomial of genus $2$. -/
theorem isRealWeilPolynomial_X_sq_sub_C_eight :
    (X ^ 2 - C 8 : ℤ[X]).IsRealWeilPolynomial 2 2 := by
  simpa only [Nat.cast_ofNat, Int.reduceMul] using
    isRealWeilPolynomial_X_sq_sub_four_mul (q := 2) (by decide)

/-- Non-vacuity witness: there exists a real $2$-Weil polynomial of genus $2$ over $\mathbb{Z}$. -/
theorem exists_isRealWeilPolynomial : ∃ h : ℤ[X], h.IsRealWeilPolynomial 2 2 :=
  ⟨X ^ 2 - C 8, isRealWeilPolynomial_X_sq_sub_C_eight⟩

/-- Negative witness: $X - 3 \in \mathbb{Z}[X]$ is not a real $2$-Weil polynomial of genus $1$. -/
theorem not_isRealWeilPolynomial_X_sub_C_three : ¬ (X - C 3 : ℤ[X]).IsRealWeilPolynomial 2 1 := by
  rw [isRealWeilPolynomial_X_sub_C_iff]; decide

/-- Negative witness: for any $q \in \mathbb{N}$, $X^2 + 1$ is not real $q$-Weil of genus $2$. -/
theorem not_isRealWeilPolynomial_X_sq_add_one (q : ℕ) :
    ¬ (X ^ 2 + 1 : ℤ[X]).IsRealWeilPolynomial q 2 := by
  intro h
  have him := h.im_eq_zero (z := Complex.I) (by simp)
  norm_num at him

/-- Non-tautology witness: monic degree-$2$ integer polynomial failing real $2$-Weilness. -/
theorem exists_not_isRealWeilPolynomial :
    ∃ h : ℤ[X], h.Monic ∧ h.natDegree = 2 ∧ ¬ h.IsRealWeilPolynomial 2 2 :=
  ⟨X ^ 2 + 1, by monicity!, by compute_degree!, not_isRealWeilPolynomial_X_sq_add_one 2⟩

end RealWeilPolynomial

end Polynomial
