module

public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ArithmeticFunction.JordanTotient

import PaperLib.NumberTheory.BernoulliPolynomial.LerchFourier
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.Bernoulli.Values
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct
import TauCeti.NumberTheory.ZetaValues

/-!
# Weighted Gauss Sums, Alkan's Identity, Character Orthogonality, and Principal $L$-Values

This module develops shifted and power-weighted Dirichlet Gauss sums, Alkan's binomial-Bernoulli
$L$-value identity, half-totient parity orthogonality, and principal-character $L$-values at
positive even integers, formalized under standard Lean axioms:

1. **Shifted Gauss and Ramanujan sums**: `PaperLib.DirichletCharacter.gaussSumAt` and
   `PaperLib.ZMod.ramanujanSumAt`, together with integer/natural shift identifications, conjugation
   and reflection laws, and full-period vanishing for nonprincipal characters.
2. **Weighted Gauss sums & Alkan's $L$-value identity**:
   `PaperLib.DirichletCharacter.weightedGaussSum`, its binomial-Bernoulli expansion into
   `Polynomial.bernoulli`, Alkan's (2011, Theorem 1) formula for `DirichletCharacter.LFunction`
   at integers $r \ge 1$ of matching parity, opposite-parity vanishing, and explicit
   low-degree evaluations ($r = 1, 2, 3, 4$).
3. **Parity counts and orthogonality ($k \ge 3$)**: half-totient cardinality counts and parity-split
   orthogonality over even and odd characters modulo $k \ge 3$.
4. **Principal $L$-values $L(2m, \chi_0)$**: `PaperLib.DirichletCharacter.LFunction_one_two_mul`
   via `ArithmeticFunction.jordanTotient_eq_prod`, and specializations at $2, 4, 6, 8$.

## Main definitions

- `PaperLib.DirichletCharacter.gaussSumAt`: shifted Dirichlet Gauss sum
  $G(z, \chi) = \sum_{m=1}^{k} \chi(m)\,e^{2\pi i m z / k}$.
- `PaperLib.ZMod.ramanujanSumAt`: shifted Ramanujan sum
  $R_k(z) = \sum_{1 \le m \le k,\,(m, k) = 1} e^{2\pi i m z / k}$.
- `PaperLib.DirichletCharacter.weightedGaussSum`: power-weighted Dirichlet Gauss sum
  $S(m, \chi) = \sum_{j=1}^{k} (j/k)^m G(j, \chi)$.

## Main results

- `PaperLib.DirichletCharacter.gaussSumAt_def`, `PaperLib.DirichletCharacter.gaussSumAt_intCast`,
  `PaperLib.DirichletCharacter.gaussSumAt_natCast`,
  `PaperLib.DirichletCharacter.gaussSumAt_self_of_ne_one`,
  `PaperLib.DirichletCharacter.star_gaussSumAt_intCast`,
  `PaperLib.DirichletCharacter.gaussSumAt_neg_intCast`,
  `PaperLib.DirichletCharacter.gaussSumAt_inv_intCast`,
  `PaperLib.DirichletCharacter.gaussSumAt_natCast_sub`.
- `PaperLib.ZMod.ramanujanSumAt_def`, `PaperLib.ZMod.ramanujanSumAt_eq_gaussSumAt_one`,
  `PaperLib.ZMod.ramanujanSumAt_intCast`, `PaperLib.ZMod.ramanujanSumAt_natCast`,
  `PaperLib.ZMod.ramanujanSumAt_self`.
- `PaperLib.DirichletCharacter.weightedGaussSum_def`,
  `PaperLib.DirichletCharacter.weightedGaussSum_zero_eq_zero`,
  `PaperLib.DirichletCharacter.weightedGaussSum_one_eq_zero_of_even_of_ne_one`,
  `PaperLib.DirichletCharacter.sum_binom_bernoulli_mul_weightedGaussSum_eq_bernoulli_eval`,
  `PaperLib.DirichletCharacter.sum_binom_bernoulli_mul_weightedGaussSum_eq_LFunction`,
  `PaperLib.DirichletCharacter.sum_binom_bernoulli_mul_weightedGaussSum_eq_zero_of_opposite_parity`,
  `PaperLib.DirichletCharacter.weightedGaussSum_two_eq_weightedGaussSum_one_of_odd`,
  `PaperLib.DirichletCharacter.LFunction_one_of_odd`,
  `PaperLib.DirichletCharacter.LFunction_two_of_even`,
  `PaperLib.DirichletCharacter.LFunction_three_of_odd`,
  `PaperLib.DirichletCharacter.LFunction_four_of_even_ne_one`, and the even-character
  $S(3, \chi) = \frac{3}{2} S(2, \chi)$ reduction.
- `PaperLib.DirichletCharacter.card_even_eq_totient_div_two`,
  `PaperLib.DirichletCharacter.card_odd_eq_totient_div_two`,
  `PaperLib.DirichletCharacter.two_mul_card_odd_eq_totient`,
  `PaperLib.DirichletCharacter.sum_odd_apply_eq`,
  `PaperLib.DirichletCharacter.sum_odd_mul_star_eq`,
  `PaperLib.DirichletCharacter.sum_even_mul_star_eq`,
  `PaperLib.DirichletCharacter.sum_odd_natCast_mul_star_eq`,
  `PaperLib.DirichletCharacter.sum_even_natCast_mul_star_eq`.
- `PaperLib.DirichletCharacter.LFunction_one_two_mul`,
  `PaperLib.DirichletCharacter.LFunction_one_two`,
  `PaperLib.DirichletCharacter.LFunction_one_four`,
  `PaperLib.DirichletCharacter.LFunction_one_six`,
  `PaperLib.DirichletCharacter.LFunction_one_eight`.

## References

- E. Alkan, *On the mean square average of special values of $L$-functions*, J. Number Theory
  **131** (2011), no. 8, 1470–1485, `doi:10.1016/j.jnt.2011.02.013`.
- E. Alkan, *Values of Dirichlet $L$-functions, Gauss sums and trigonometric sums*, Ramanujan J.
  **26** (2011), no. 3, 375–398, `doi:10.1007/s11139-010-9292-8`.
- H. Davenport and H. Hasse, *Die Nullstellen der Kongruenzzetafunktionen in gewissen zyklischen
  Fällen*, J. Reine Angew. Math. **172** (1935), 151–182, `doi:10.1515/crll.1935.172.151`.
- H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics, Springer,
  New York, 1980, `ISBN 978-1-4757-5927-3`, `doi:10.1007/978-1-4757-5927-3`.
- T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, New York, 1976,
  `ISBN 978-1-4419-2805-4`, `doi:10.1007/978-1-4757-5579-4`.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics **84**, Springer-Verlag, New York, 1990, `ISBN 0-387-97329-X`,
  `doi:10.1007/978-1-4757-2103-4`.
* Neha Elizabeth Thomas, Arya Chandran, K Vishnu Namboothiri, *On two mean square averages of
  Dirichlet $L$-function*, arXiv:2102.08844 (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex AddChar Filter
open scoped Real Topology

namespace PaperLib

section PrivateHelpers

private lemma sum_Icc_one_eq_sum_zmod {M : Type*} [AddCommMonoid M] (k : ℕ) [NeZero k]
    (f : ZMod k → M) : ∑ m ∈ Finset.Icc 1 k, f (m : ZMod k) = ∑ m : ZMod k, f m := by
  refine Finset.sum_nbij' (fun m ↦ (m : ZMod k)) (fun x ↦ if x = 0 then k else x.val)
    (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ ?_) (fun m hm ↦ ?_)
    (fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]) (fun _ _ ↦ rfl)
  · rw [Finset.mem_Icc]; split_ifs with hx
    exacts [⟨NeZero.pos k, le_rfl⟩, ⟨ZMod.val_pos.mpr hx, (ZMod.val_lt x).le⟩]
  · rw [Finset.mem_Icc] at hm; split_ifs with hm0
    · exact (Nat.le_antisymm hm.2
        (Nat.le_of_dvd hm.1 ((ZMod.natCast_eq_zero_iff m k).mp hm0))).symm
    · exact ZMod.val_natCast_of_lt (lt_of_le_of_ne hm.2 fun h ↦ hm0 (by simp [h]))

private lemma sum_Icc_one_exp_eq_ite (k : ℕ) [NeZero k] (a : ℤ) :
    ∑ j ∈ Finset.Icc 1 k, Complex.exp (2 * π * I * a * j / k) =
      if (a : ZMod k) = 0 then (k : ℂ) else 0 := by
  have hc (j : ℕ) : Complex.exp (2 * π * I * a * j / k) =
      ZMod.stdAddChar ((j : ZMod k) * (a : ZMod k)) := by
    rw [show (j : ZMod k) * (a : ZMod k) = (((j * a : ℤ)) : ZMod k) by push_cast; ring,
      ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  simp_rw [hc]; rw [sum_Icc_one_eq_sum_zmod k (fun j ↦ ZMod.stdAddChar (j * (a : ZMod k))),
    AddChar.sum_mulShift (a : ZMod k) (ZMod.isPrimitive_stdAddChar k), ZMod.card]
  split_ifs <;> simp

private lemma complex_hasEnoughRootsOfUnity (k : ℕ) :
    HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod k)ˣ) := by
  have hexp : Monoid.exponent (ZMod k)ˣ ≠ 0 :=
    Monoid.exponent_ne_zero.mpr Monoid.ExponentExists.of_finite
  have : NeZero (Monoid.exponent (ZMod k)ˣ) := ⟨hexp⟩
  exact ⟨⟨_, Complex.isPrimitiveRoot_exp _ hexp⟩, rootsOfUnity.isCyclic ℂ _⟩

end PrivateHelpers

end PaperLib

section

open _root_.DirichletCharacter

namespace PaperLib.DirichletCharacter

/-! ### Shifted Gauss sums -/

section GaussSumAt

/-- Shifted Dirichlet Gauss sum $G(z, \chi) = \sum_{m=1}^{k} \chi(m)\,e^{2\pi i m z / k}$. -/
noncomputable def gaussSumAt {k : ℕ} (χ : DirichletCharacter ℂ k) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 k, χ m * Complex.exp (2 * π * I * m * z / k)

/-- Definitional unfolding of `PaperLib.DirichletCharacter.gaussSumAt`. -/
theorem gaussSumAt_def {k : ℕ} (χ : DirichletCharacter ℂ k) (z : ℂ) :
    gaussSumAt χ z = ∑ m ∈ Finset.Icc 1 k, χ m * Complex.exp (2 * π * I * m * z / k) := by rfl

/-- At level $0$, `gaussSumAt` vanishes. -/
@[simp, grind =] theorem gaussSumAt_zero_level (χ : DirichletCharacter ℂ 0) (z : ℂ) :
    gaussSumAt χ z = 0 := by simp [gaussSumAt_def]

/-- At level $1$, `gaussSumAt` reduces to $e^{2\pi i z}$. -/
@[simp, grind =] theorem gaussSumAt_one_level (χ : DirichletCharacter ℂ 1) (z : ℂ) :
    gaussSumAt χ z = Complex.exp (2 * π * I * z) := by simp [gaussSumAt_def]

/-- Integer-shift identification `gaussSumAt χ j = gaussSum χ (ZMod.stdAddChar.mulShift j)`. -/
@[simp, grind =] theorem gaussSumAt_intCast {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    (j : ℤ) : gaussSumAt χ j = gaussSum χ (ZMod.stdAddChar.mulShift (j : ZMod k)) := by
  rw [gaussSumAt_def, gaussSum]
  have hc (m : ℕ) : χ (m : ZMod k) * Complex.exp (2 * π * I * m * j / k) =
      χ (m : ZMod k) * (ZMod.stdAddChar.mulShift (j : ZMod k)) (m : ZMod k) := by
    congr 1; rw [AddChar.mulShift_apply,
      show (j : ZMod k) * (m : ZMod k) = (((j * m : ℤ)) : ZMod k) by push_cast; ring,
      ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  simp_rw [hc]
  exact PaperLib.sum_Icc_one_eq_sum_zmod k
    fun m ↦ χ m * (ZMod.stdAddChar.mulShift (j : ZMod k)) m

/-- Natural-shift identification `gaussSumAt χ j = gaussSum χ (ZMod.stdAddChar.mulShift j)`. -/
@[simp, grind =] theorem gaussSumAt_natCast {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k)
    (j : ℕ) : gaussSumAt χ j = gaussSum χ (ZMod.stdAddChar.mulShift (j : ZMod k)) := by
  simpa using gaussSumAt_intCast χ (j : ℤ)

/-- At shift $0$ ($k \ge 1$), `gaussSumAt χ 0 = gaussSum χ 1`. -/
theorem gaussSumAt_zero {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) :
    gaussSumAt χ 0 = gaussSum χ 1 := by simpa using gaussSumAt_intCast χ 0

/-- At shift $1$ ($k \ge 1$), `gaussSumAt χ 1 = gaussSum χ ZMod.stdAddChar`. -/
theorem gaussSumAt_one {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) :
    gaussSumAt χ 1 = gaussSum χ ZMod.stdAddChar := by simpa using gaussSumAt_intCast χ 1

/-- For $\chi \ne 1$ modulo $k \ge 1$, the full-period sum `gaussSumAt χ k` vanishes. -/
theorem gaussSumAt_self_of_ne_one {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k}
    (hχ : χ ≠ 1) : gaussSumAt χ k = 0 := by
  rw [gaussSumAt_natCast, ZMod.natCast_self, AddChar.mulShift_zero, gaussSum_one_right hχ]

/-- Complex conjugation of `gaussSumAt χ x` ($x \in \mathbb{R}$) gives `gaussSumAt χ⁻¹ (-x)`. -/
theorem star_gaussSumAt_ofReal {k : ℕ} (χ : DirichletCharacter ℂ k) (x : ℝ) :
    star (gaussSumAt χ x) = gaussSumAt χ⁻¹ (-x : ℝ) := by
  simp only [gaussSumAt_def, star_sum, star_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MulChar.star_apply', mul_comm, ← starRingEnd_apply, ← Complex.exp_conj]; congr 2
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast, Complex.ofReal_neg]; ring

/-- Complex conjugation of `gaussSumAt χ j` ($j \in \mathbb{Z}$) gives `gaussSumAt χ⁻¹ (-j)`. -/
theorem star_gaussSumAt_intCast {k : ℕ} (χ : DirichletCharacter ℂ k) (j : ℤ) :
    star (gaussSumAt χ j) = gaussSumAt χ⁻¹ (-j : ℤ) := by
  simpa using star_gaussSumAt_ofReal χ j

/-- Negating an integer shift in `gaussSumAt` pulls out the parity sign `χ (-1)`. -/
theorem gaussSumAt_neg_intCast {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) (j : ℤ) :
    gaussSumAt χ (-j : ℤ) = χ (-1) * gaussSumAt χ j := by
  rw [gaussSumAt_intCast, gaussSumAt_intCast, Int.cast_neg, ← show
    (ZMod.stdAddChar.mulShift (j : ZMod k))⁻¹ = ZMod.stdAddChar.mulShift (-(j : ZMod k)) by
    rw [AddChar.inv_mulShift, AddChar.mulShift_mulShift, mul_neg_one], gaussSum_inv_right]

/-- At an integer shift $j \in \mathbb{Z}$, `gaussSumAt χ⁻¹ j = χ (-1) * star (gaussSumAt χ j)`.
-/
theorem gaussSumAt_inv_intCast {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) (j : ℤ) :
    gaussSumAt χ⁻¹ j = χ (-1) * star (gaussSumAt χ j) := by
  rw [gaussSumAt_intCast, gaussSumAt_intCast, ← starRingEnd_apply, gaussSum_inv_eq_conj]

/-- Complementary reflection $j \mapsto k - j$ for `gaussSumAt` pulls out `χ (-1)`. -/
theorem gaussSumAt_natCast_sub {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) {j : ℕ}
    (hj : j ≤ k) : gaussSumAt χ ((k - j : ℕ) : ℂ) = χ (-1) * gaussSumAt χ j := by
  have hk : (((k : ℤ) - (j : ℤ) : ℤ) : ZMod k) = -((j : ℤ) : ZMod k) := by push_cast; simp
  rw [← Int.cast_natCast (R := ℂ) (k - j), Nat.cast_sub hj, ← Int.cast_natCast (R := ℂ) j,
    gaussSumAt_intCast, hk, ← Int.cast_neg, ← gaussSumAt_intCast, gaussSumAt_neg_intCast,
    Int.cast_natCast]

end GaussSumAt

end PaperLib.DirichletCharacter

end

section

open _root_.ZMod

namespace PaperLib.ZMod

/-! ### Shifted Ramanujan sums -/

section RamanujanSumAt

/-- Shifted Ramanujan sum $R_k(z) = \sum_{1 \le m \le k,\,(m, k) = 1} e^{2\pi i m z / k}$. -/
noncomputable def ramanujanSumAt (k : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ (Finset.Icc 1 k).filter (Nat.Coprime · k), Complex.exp (2 * π * I * m * z / k)

/-- Definitional unfolding of `PaperLib.ZMod.ramanujanSumAt`. -/
theorem ramanujanSumAt_def (k : ℕ) (z : ℂ) : ramanujanSumAt k z =
    ∑ m ∈ (Finset.Icc 1 k).filter (Nat.Coprime · k), Complex.exp (2 * π * I * m * z / k) := by rfl

/-- At level $0$, `ramanujanSumAt` vanishes. -/
@[simp, grind =] theorem ramanujanSumAt_zero_level (z : ℂ) :
    ramanujanSumAt 0 z = 0 := by simp [ramanujanSumAt_def]

/-- At level $1$, `ramanujanSumAt` reduces to $e^{2\pi i z}$. -/
@[simp, grind =] theorem ramanujanSumAt_one_level (z : ℂ) :
    ramanujanSumAt 1 z = Complex.exp (2 * π * I * z) := by simp [ramanujanSumAt_def]

/-- `PaperLib.ZMod.ramanujanSumAt k z` coincides with
`PaperLib.DirichletCharacter.gaussSumAt (1 : DirichletCharacter ℂ k) z`. -/
theorem ramanujanSumAt_eq_gaussSumAt_one (k : ℕ) (z : ℂ) :
    ramanujanSumAt k z =
      PaperLib.DirichletCharacter.gaussSumAt (1 : DirichletCharacter ℂ k) z := by
  rw [ramanujanSumAt_def, PaperLib.DirichletCharacter.gaussSumAt_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; by_cases hm : m.Coprime k
  · rw [ite_eq_left hm, MulChar.one_apply ((ZMod.isUnit_iff_coprime m k).mpr hm), one_mul]
  · rw [ite_eq_right hm,
      MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime m k).mp hm), zero_mul]

/-- At integer shift $j \in \mathbb{Z}$ ($k \ge 1$), `ramanujanSumAt k j = ramanujanSum k j`. -/
@[simp, grind =] theorem ramanujanSumAt_intCast (k : ℕ) [NeZero k] (j : ℤ) :
    ramanujanSumAt k j = ramanujanSum k (j : ZMod k) := by
  rw [ramanujanSumAt_eq_gaussSumAt_one, PaperLib.DirichletCharacter.gaussSumAt_intCast,
    ← ramanujanSum_def]

/-- At natural shift $j \in \mathbb{N}$ ($k \ge 1$), `ramanujanSumAt k j = ramanujanSum k j`. -/
@[simp, grind =] theorem ramanujanSumAt_natCast (k : ℕ) [NeZero k] (j : ℕ) :
    ramanujanSumAt k j = ramanujanSum k (j : ZMod k) := by
  simpa using ramanujanSumAt_intCast k (j : ℤ)

/-- At shift $k \ge 1$, `PaperLib.ZMod.ramanujanSumAt k k` equals Euler's totient $\varphi(k)$. -/
theorem ramanujanSumAt_self (k : ℕ) [NeZero k] : ramanujanSumAt k k = k.totient := by
  rw [ramanujanSumAt_natCast, ZMod.natCast_self, ramanujanSum_zero]

end RamanujanSumAt

end PaperLib.ZMod

end

section

open _root_.DirichletCharacter

namespace PaperLib.DirichletCharacter

/-! ### Weighted Gauss sums and Alkan's Theorem 1 -/

section WeightedGaussSum

/-- Weighted Gauss sum $S(m, \chi) = \sum_{j=1}^{k} (j/k)^m G(j, \chi)$. -/
noncomputable def weightedGaussSum (m : ℕ) {k : ℕ} (χ : DirichletCharacter ℂ k) : ℂ :=
  ∑ j ∈ Finset.Icc 1 k, ((j : ℂ) / k) ^ m * gaussSumAt χ j

/-- Definitional unfolding of `PaperLib.DirichletCharacter.weightedGaussSum`. -/
theorem weightedGaussSum_def (m : ℕ) {k : ℕ} (χ : DirichletCharacter ℂ k) :
    weightedGaussSum m χ = ∑ j ∈ Finset.Icc 1 k, ((j : ℂ) / k) ^ m * gaussSumAt χ j := by rfl

/-- At level $0$, `weightedGaussSum` vanishes. -/
@[simp, grind =] theorem weightedGaussSum_zero_level (m : ℕ) (χ : DirichletCharacter ℂ 0) :
    weightedGaussSum m χ = 0 := by simp [weightedGaussSum_def]

/-- At level $1$, `weightedGaussSum` evaluates to $1$. -/
@[simp, grind =] theorem weightedGaussSum_one_level (m : ℕ) (χ : DirichletCharacter ℂ 1) :
    weightedGaussSum m χ = 1 := by simp [weightedGaussSum_def, Complex.exp_two_pi_mul_I]

/-- For $\chi \ne 1$ modulo $k \ge 1$, `weightedGaussSum` restricts to `Finset.Icc 1 (k - 1)`. -/
theorem weightedGaussSum_eq_sum_Icc_sub_one {m k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k}
    (hχ : χ ≠ 1) :
    weightedGaussSum m χ =
      ∑ j ∈ Finset.Icc 1 (k - 1), ((j : ℂ) / k) ^ m * gaussSumAt χ j := by
  have hk1 : 1 ≤ k := NeZero.pos k
  rw [weightedGaussSum_def, show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
    ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    gaussSumAt_self_of_ne_one hχ, mul_zero, zero_add]

private lemma weightedGaussSum_eq_inv_pow_mul_sum {p k : ℕ} [NeZero k]
    {χ : DirichletCharacter ℂ k} (hχ : χ ≠ 1) : weightedGaussSum p χ =
    (1 / (k : ℂ) ^ p) * ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ p * gaussSumAt χ j := by
  rw [weightedGaussSum_eq_sum_Icc_sub_one hχ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_pow]; ring

/-- For $k \ge 1$ and $2 \le k$ or $\chi \ne 1$, the weight-$0$ weighted Gauss sum vanishes. -/
theorem weightedGaussSum_zero_eq_zero {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k}
    (hk : 2 ≤ k ∨ χ ≠ 1) : weightedGaussSum 0 χ = 0 := by
  have hk2 : 2 ≤ k := hk.elim id fun h ↦ by
    by_contra! hlt; have hk1 : k = 1 := by have := NeZero.pos k; omega
    subst hk1; exact h (level_one χ)
  simp_rw [weightedGaussSum_def, pow_zero, one_mul, gaussSumAt_natCast, gaussSum]
  rw [sum_Icc_one_eq_sum_zmod k (fun j ↦ ∑ m : ZMod k, χ m * (ZMod.stdAddChar.mulShift j) m),
    Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [show ∑ j : ZMod k, χ m * (ZMod.stdAddChar.mulShift j) m =
      χ m * ∑ j : ZMod k, ZMod.stdAddChar (j * m) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [AddChar.mulShift_apply],
    AddChar.sum_mulShift m (ZMod.isPrimitive_stdAddChar k)]
  by_cases hm : m = 0 <;> simp [hm, χ.map_zero' (by omega)]

/-- For an even nonprincipal character $\chi \ne 1$ modulo $k \ge 1$, `weightedGaussSum 1 χ = 0`. -/
theorem weightedGaussSum_one_eq_zero_of_even_of_ne_one {k : ℕ} [NeZero k]
    {χ : DirichletCharacter ℂ k} (heven : χ.Even) (hχ : χ ≠ 1) :
    weightedGaussSum 1 χ = 0 := by
  have hS0 : ∑ j ∈ Finset.Icc 1 (k - 1), gaussSumAt χ j = 0 := by
    have h0 := weightedGaussSum_zero_eq_zero (Or.inr hχ)
    rw [weightedGaussSum_eq_sum_Icc_sub_one hχ] at h0; simpa only [pow_zero, one_mul] using h0
  have hpair : ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) * gaussSumAt χ j =
      ∑ j ∈ Finset.Icc 1 (k - 1), ((k : ℂ) - j) * gaussSumAt χ j := by
    refine Finset.sum_bij' (fun j _ ↦ k - j) (fun j _ ↦ k - j) ?_ ?_ ?_ ?_ fun j hj ↦ ?_
    all_goals try exact fun _ hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega)
    all_goals try exact fun _ hj ↦ by rw [Finset.mem_Icc] at hj; omega
    have hjle : j ≤ k := by rw [Finset.mem_Icc] at hj; omega
    rw [gaussSumAt_natCast_sub χ hjle, heven, one_mul, Nat.cast_sub hjle]; ring
  have hdouble : (2 : ℂ) * ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) * gaussSumAt χ j = 0 := by
    rw [two_mul]; nth_rw 2 [hpair]; rw [← Finset.sum_add_distrib]
    rw [show ∑ j ∈ Finset.Icc 1 (k - 1), ((j : ℂ) * gaussSumAt χ j +
        ((k : ℂ) - j) * gaussSumAt χ j) = (k : ℂ) * ∑ j ∈ Finset.Icc 1 (k - 1), gaussSumAt χ j
        by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hS0, mul_zero]
  rw [weightedGaussSum_eq_inv_pow_mul_sum hχ]
  simp only [pow_one, (mul_eq_zero.mp hdouble).resolve_left (by norm_num), mul_zero]

/-- Binomial-Bernoulli expansion into `Polynomial.bernoulli` evaluations. -/
theorem sum_binom_bernoulli_mul_weightedGaussSum_eq_bernoulli_eval {k : ℕ} (r : ℕ)
    (χ : DirichletCharacter ℂ k) :
    ∑ q ∈ Finset.range (r + 1),
        (r.choose q : ℂ) * (bernoulli q : ℂ) * weightedGaussSum (r - q) χ =
      ∑ j ∈ Finset.Icc 1 k, (((Polynomial.bernoulli r).eval ((j : ℚ) / k) : ℚ) : ℂ) *
        gaussSumAt χ j := by
  simp_rw [weightedGaussSum_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.bernoulli, Polynomial.eval_finsetSum, Rat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [Polynomial.eval_monomial]; push_cast; ring

/-- Truncated binomial-Bernoulli expansion over `Finset.range (2 * (r / 2) + 1)` for $r \ge 2$. -/
theorem sum_binom_bernoulli_mul_weightedGaussSum_eq_bernoulli_eval_of_two_le {k r : ℕ}
    (hr : 2 ≤ r) (χ : DirichletCharacter ℂ k) :
    ∑ q ∈ Finset.range (2 * (r / 2) + 1),
        (r.choose q : ℂ) * (bernoulli q : ℂ) * weightedGaussSum (r - q) χ =
      ∑ j ∈ Finset.Icc 1 k, (((Polynomial.bernoulli r).eval ((j : ℚ) / k) : ℚ) : ℂ) *
        gaussSumAt χ j := by
  rw [← sum_binom_bernoulli_mul_weightedGaussSum_eq_bernoulli_eval r χ]
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show 2 * ((m + m) / 2) + 1 = m + m + 1 by omega]
  · rw [show 2 * ((2 * m + 1) / 2) + 1 = 2 * m + 1 by omega]
    symm; rw [Finset.sum_range_succ, bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega),
      Rat.cast_zero, mul_zero, zero_mul, add_zero]

private lemma sum_Icc_one_fourier_mul_gaussSumAt {k r n : ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) :
    ∑ j ∈ Finset.Icc 1 k, (AddCircle.fourier (n : ℤ) (((j : ℝ) / k : ℝ) : UnitAddCircle) +
        (-1 : ℂ) ^ r * AddCircle.fourier (-(n : ℤ)) (((j : ℝ) / k : ℝ) : UnitAddCircle)) *
        gaussSumAt χ j = (k : ℂ) * (χ (-1) + (-1 : ℂ) ^ r) * χ n := by
  have hfour (z : ℤ) (j : ℕ) : AddCircle.fourier z (((j : ℝ) / k : ℝ) : UnitAddCircle) =
      Complex.exp (2 * π * I * z * j / k) := by
    simp only [AddCircle.fourier_coe_apply, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_one, div_one]; congr 1; ring
  have hexp (m : ℕ) (z : ℤ) : ∑ j ∈ Finset.Icc 1 k, Complex.exp (2 * π * I * z * j / k) *
        (χ m * Complex.exp (2 * π * I * m * j / k)) =
      χ m * if ((m + z : ℤ) : ZMod k) = 0 then (k : ℂ) else 0 := by
    rw [← sum_Icc_one_exp_eq_ite k (m + z), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hfour, gaussSumAt_def, Finset.mul_sum]; rw [Finset.sum_comm]
  trans ∑ m ∈ Finset.Icc 1 k,
      ((if (m : ZMod k) = -(n : ZMod k) then (k : ℂ) * χ (-1) * χ n else 0) +
        if (m : ZMod k) = (n : ZMod k) then (k : ℂ) * (-1 : ℂ) ^ r * χ n else 0)
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [add_mul, mul_assoc ((-1 : ℂ) ^ r), Finset.sum_add_distrib, ← Finset.mul_sum, hexp]
    have hiff (z : ℤ) : (((m : ℤ) + z : ℤ) : ZMod k) = 0 ↔ (m : ZMod k) = -(z : ZMod k) := by
      push_cast; exact add_eq_zero_iff_eq_neg
    congr 1
    · simp only [hiff, Int.cast_natCast]
      split_ifs with ha <;> [rw [ha, ← neg_one_mul (n : ZMod k), map_mul]; simp only [mul_zero]]
      ring
    · simp only [hiff, Int.cast_neg, Int.cast_natCast, neg_neg]
      split_ifs with hb <;> [rw [hb]; simp only [mul_zero]]; ring
  · rw [Finset.sum_add_distrib, sum_Icc_one_eq_sum_zmod k (if · = -(n : ZMod k) then _ else 0),
      sum_Icc_one_eq_sum_zmod k (if · = (n : ZMod k) then _ else 0), Finset.sum_ite_eq',
      Finset.sum_ite_eq']; simp only [Finset.mem_univ, ite_true]; ring

/-- Fourier-series bridge relating $\sum_{j=1}^k B_r(j/k) G(j, \chi)$ to $L(r, \chi)$. -/
theorem neg_two_pi_I_pow_div_factorial_mul_sum_bernoulli_eval_gaussSumAt
    {k r : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) (hr : 2 ≤ r) :
    -(2 * π * I) ^ r / (r.factorial : ℂ) *
        ∑ j ∈ Finset.Icc 1 k, (((Polynomial.bernoulli r).eval ((j : ℚ) / k) : ℚ) : ℂ) *
          gaussSumAt χ j = (k : ℂ) * (χ (-1) + (-1 : ℂ) ^ r) * χ.LFunction r := by
  have hsum := hasSum_sum fun j (hj : j ∈ Finset.Icc 1 k) ↦
    (hasSum_one_div_nat_pow_mul_fourier hr (x := (j : ℝ) / k) (by
      rw [Finset.mem_Icc] at hj; exact ⟨by positivity,
        (div_le_one (Nat.cast_pos.mpr (NeZero.pos k))).mpr (by exact_mod_cast hj.2)⟩)).mul_right
      (gaussSumAt χ j)
  have hlim : ∑ j ∈ Finset.Icc 1 k, -(2 * π * I) ^ r / (r.factorial : ℂ) *
        (bernoulliFun r ((j : ℝ) / k) : ℂ) * gaussSumAt χ j =
      -(2 * π * I) ^ r / (r.factorial : ℂ) * ∑ j ∈ Finset.Icc 1 k,
        (((Polynomial.bernoulli r).eval ((j : ℚ) / k) : ℚ) : ℂ) * gaussSumAt χ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Rat.cast_natCast j, ← Rat.cast_natCast k, ← Rat.cast_div,
      TauCeti.bernoulliFun_ratCast, Complex.ofReal_ratCast]; ring
  have hterm (n : ℕ) : ∑ j ∈ Finset.Icc 1 k, (1 : ℂ) / (n : ℂ) ^ r *
        (AddCircle.fourier (n : ℤ) (((j : ℝ) / k : ℝ) : UnitAddCircle) +
          (-1 : ℂ) ^ r * AddCircle.fourier (-(n : ℤ)) (((j : ℝ) / k : ℝ) : UnitAddCircle)) *
        gaussSumAt χ j = (k : ℂ) * (χ (-1) + (-1 : ℂ) ^ r) * LSeries.term (χ ·) r n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [show r ≠ 0 by omega]
    · simp_rw [mul_assoc (1 / (n : ℂ) ^ r)]
      rw [← Finset.mul_sum, sum_Icc_one_fourier_mul_gaussSumAt, LSeries.term_of_ne_zero hn,
        Complex.cpow_natCast]; ring
  rw [hlim] at hsum; simp_rw [hterm] at hsum
  have hr_re : 1 < ((r : ℕ) : ℂ).re := by
    simp only [Complex.natCast_re]; exact_mod_cast (by omega : 1 < r)
  rw [χ.LFunction_eq_LSeries hr_re]
  exact hsum.unique ((χ.LSeriesSummable_of_one_lt_re hr_re).LSeriesHasSum.mul_left _)

private lemma c_pi_ne_zero : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

private lemma c_nat_ne_zero (k : ℕ) [NeZero k] : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)

private lemma two_pi_I_pow_div_factorial_ne_zero (r : ℕ) :
    -(2 * π * I : ℂ) ^ r / (r.factorial : ℂ) ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (pow_ne_zero r (by simp [Real.pi_ne_zero, I_ne_zero])))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))

private lemma lerchFourierSymmSum_eq_fourier_sum (M : ℕ) (x : ℝ) :
    Bernoulli.lerchFourierSymmSum M x =
      -(1 / (2 * (π : ℂ) * I)) * ∑ n ∈ Finset.Icc 1 M, (1 / (n : ℂ)) *
        (AddCircle.fourier (n : ℤ) (x : UnitAddCircle) +
          (-1 : ℂ) ^ 1 * AddCircle.fourier (-(n : ℤ)) (x : UnitAddCircle)) := by
  rw [Bernoulli.lerchFourierSymmSum_eq_sin_sum, Complex.ofReal_neg, Complex.ofReal_sum,
    ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hfpos : AddCircle.fourier (n : ℤ) (x : UnitAddCircle) =
      (Real.cos (2 * π * (n : ℝ) * x) : ℂ) + (Real.sin (2 * π * (n : ℝ) * x) : ℂ) * I := by
    rw [AddCircle.fourier_coe_apply, show 2 * (π : ℂ) * I * ((n : ℤ) : ℂ) * (x : ℂ) /
        ((1 : ℝ) : ℂ) =
      ((2 * π * (n : ℝ) * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hfneg : AddCircle.fourier (-(n : ℤ)) (x : UnitAddCircle) =
      (Real.cos (2 * π * (n : ℝ) * x) : ℂ) - (Real.sin (2 * π * (n : ℝ) * x) : ℂ) * I := by
    rw [AddCircle.fourier_coe_apply, show 2 * (π : ℂ) * I * ((-(n : ℤ) : ℤ) : ℂ) * (x : ℂ) /
        ((1 : ℝ) : ℂ) =
      -((2 * π * (n : ℝ) * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [hfpos, hfneg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · field_simp [c_pi_ne_zero, I_ne_zero, Nat.cast_ne_zero.mpr hn]; ring

private lemma sum_lerchFourierSymmSum_mul_gaussSumAt {k : ℕ} [NeZero k]
    {χ : DirichletCharacter ℂ k} (hχ : χ.Odd) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 (k - 1), Bernoulli.lerchFourierSymmSum M ((j : ℝ) / k) * gaussSumAt χ j =
      (k : ℂ) / (I * π) * ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℂ) := by
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    exact _root_.DirichletCharacter.Odd.not_even χ hχ (even_of_le_two (by omega) χ)
  have hne : χ ≠ 1 := by
    rintro rfl; exact _root_.DirichletCharacter.Odd.not_even 1 hχ even_one
  have hgk : Bernoulli.lerchFourierSymmSum M ((k : ℝ) / k) * gaussSumAt χ k = 0 := by
    rw [gaussSumAt_self_of_ne_one hne, mul_zero]
  have hadd_k :
      ∑ j ∈ Finset.Icc 1 (k - 1),
          Bernoulli.lerchFourierSymmSum M ((j : ℝ) / k) * gaussSumAt χ j =
        ∑ j ∈ Finset.Icc 1 k, Bernoulli.lerchFourierSymmSum M ((j : ℝ) / k) * gaussSumAt χ j := by
    have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel (by omega : 1 ≤ k)
    have htop := Finset.sum_Icc_succ_top (a := 1) (b := k - 1) (by omega)
      (fun j ↦ Bernoulli.lerchFourierSymmSum M ((j : ℝ) / k) * gaussSumAt χ j)
    rw [hk_eq, hgk, add_zero] at htop; exact htop.symm
  rw [hadd_k]
  have h1 : ∑ j ∈ Finset.Icc 1 k,
        Bernoulli.lerchFourierSymmSum M ((j : ℝ) / k) * gaussSumAt χ j =
      -(1 / (2 * (π : ℂ) * I)) * ∑ j ∈ Finset.Icc 1 k, ∑ n ∈ Finset.Icc 1 M,
        (1 / (n : ℂ)) * ((AddCircle.fourier (n : ℤ) (((j : ℝ) / k : ℝ) : UnitAddCircle) +
          (-1 : ℂ) ^ 1 * AddCircle.fourier (-(n : ℤ)) (((j : ℝ) / k : ℝ) : UnitAddCircle)) *
            gaussSumAt χ j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lerchFourierSymmSum_eq_fourier_sum, mul_assoc, Finset.sum_mul]
    exact congrArg (-(1 / (2 * (π : ℂ) * I)) * ·)
      (Finset.sum_congr rfl fun n _ ↦ mul_assoc _ _ _)
  have h2 : ∑ j ∈ Finset.Icc 1 k, ∑ n ∈ Finset.Icc 1 M,
        (1 / (n : ℂ)) * ((AddCircle.fourier (n : ℤ) (((j : ℝ) / k : ℝ) : UnitAddCircle) +
          (-1 : ℂ) ^ 1 * AddCircle.fourier (-(n : ℤ)) (((j : ℝ) / k : ℝ) : UnitAddCircle)) *
            gaussSumAt χ j) =
      ∑ n ∈ Finset.Icc 1 M, (1 / (n : ℂ)) * ((k : ℂ) * (-2 : ℂ) * χ n) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.mul_sum]; refine congrArg ((1 / (n : ℂ)) * ·) ?_
    rw [sum_Icc_one_fourier_mul_gaussSumAt (r := 1) (n := n) χ]
    have hodd_val : χ (-1) = -1 := hχ
    rw [hodd_val, pow_one]; ring
  rw [h1, h2, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by field_simp [c_pi_ne_zero, I_ne_zero]

/-- Explicit formula $L(1, \chi) = \frac{i \pi}{k} S(1, \chi)$ for an odd Dirichlet character $\chi$
modulo $k \ge 1$. -/
theorem LFunction_one_of_odd {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k} (hχ : χ.Odd) :
    χ.LFunction 1 = I * π / k * weightedGaussSum 1 χ := by
  have hne : χ ≠ 1 := by
    rintro rfl; exact _root_.DirichletCharacter.Odd.not_even 1 hχ even_one
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    exact _root_.DirichletCharacter.Odd.not_even χ hχ (even_of_le_two (by omega) χ)
  have hconv_each (j : ℕ) (hj : j ∈ Finset.Icc 1 (k - 1)) :
      Tendsto (fun M : ℕ ↦ Bernoulli.lerchFourierSymmSum M ((j : ℝ) / k)) atTop
        (𝓝 ((((j : ℝ) / k - 1 / 2 : ℝ) : ℂ))) := by
    rw [Finset.mem_Icc] at hj
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hj0 : (0 : ℝ) < (j : ℝ) / k := div_pos (by exact_mod_cast hj.1) hk_pos
    have hfr : Int.fract ((j : ℝ) / k) = (j : ℝ) / k :=
      Int.fract_eq_self.mpr ⟨hj0.le, (div_lt_one hk_pos).mpr (by exact_mod_cast (by omega : j < k))⟩
    have ht := Bernoulli.tendsto_lerchFourierSymmSum_of_fract_ne_zero (by rw [hfr]; exact hj0.ne')
    rwa [hfr, bernoulliFun_one] at ht
  have hsum_conv := tendsto_finsetSum (Finset.Icc 1 (k - 1)) fun j hj ↦
    (hconv_each j hj).mul_const (gaussSumAt χ j)
  have hlim_lhs :
      ∑ j ∈ Finset.Icc 1 (k - 1), (((j : ℝ) / k - 1 / 2 : ℝ) : ℂ) * gaussSumAt χ j =
        weightedGaussSum 1 χ := by
    have hS0 : ∑ j ∈ Finset.Icc 1 (k - 1), gaussSumAt χ j = 0 := by
      have h0 := weightedGaussSum_zero_eq_zero (χ := χ) (Or.inl hk2)
      rw [weightedGaussSum_eq_sum_Icc_sub_one hne] at h0; simpa only [pow_zero, one_mul] using h0
    rw [weightedGaussSum_eq_sum_Icc_sub_one hne]
    simp only [pow_one, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hS0, mul_zero, sub_zero]
  rw [hlim_lhs] at hsum_conv
  have hsum_conv' : Tendsto (fun M : ℕ ↦ (k : ℂ) / (I * π) * ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℂ))
      atTop (𝓝 (weightedGaussSum 1 χ)) :=
    hsum_conv.congr (sum_lerchFourierSymmSum_mul_gaussSumAt hχ)
  have heq := tendsto_nhds_unique
    ((tendsto_sum_Icc_div_LFunction_one χ hne).const_mul ((k : ℂ) / (I * π))) hsum_conv'
  apply mul_left_cancel₀ (div_ne_zero (c_nat_ne_zero k) (mul_ne_zero I_ne_zero c_pi_ne_zero))
  rw [heq]; field_simp [c_nat_ne_zero k, c_pi_ne_zero, I_ne_zero]

/-- **Alkan's Theorem 1 (same parity)**: weighted Gauss sum formula for $L(r, \chi)$ ($r \ge 1$). -/
theorem sum_binom_bernoulli_mul_weightedGaussSum_eq_LFunction {k r : ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) (hr : 1 ≤ r) (hpar : χ (-1) = (-1 : ℂ) ^ r) :
    -(χ (-1)) * (k : ℂ) * (r.factorial : ℂ) / (I ^ r * 2 ^ (r - 1) * (π : ℂ) ^ r) *
        χ.LFunction r = ∑ q ∈ Finset.range (2 * (r / 2) + 1),
      (r.choose q : ℂ) * (bernoulli q : ℂ) * weightedGaussSum (r - q) χ := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hodd : χ.Odd := by rw [_root_.DirichletCharacter.Odd]; simpa using hpar
    have hodd_val : χ (-1) = -1 := hodd
    rw [show 2 * (1 / 2) + 1 = 1 from rfl, Finset.sum_range_one, Nat.choose_zero_right,
      Nat.sub_zero, bernoulli_zero, Nat.factorial_one, Nat.sub_self, pow_zero, pow_one, pow_one,
      Nat.cast_one, hodd_val, LFunction_one_of_odd hodd]
    push_cast; field_simp [c_nat_ne_zero k, c_pi_ne_zero, I_ne_zero]
  · have hm := neg_two_pi_I_pow_div_factorial_mul_sum_bernoulli_eval_gaussSumAt χ hr2
    rw [← sum_binom_bernoulli_mul_weightedGaussSum_eq_bernoulli_eval_of_two_le hr2 χ,
      show χ (-1) + (-1 : ℂ) ^ r = 2 * χ (-1) by rw [hpar]; ring] at hm
    have h2 : (2 : ℂ) ^ r = 2 * (2 : ℂ) ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ']
    apply mul_left_cancel₀ (two_pi_I_pow_div_factorial_ne_zero r); rw [hm]
    field_simp [c_pi_ne_zero, I_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)]
    rw [mul_pow, mul_pow, h2]; ring

/-- **Alkan's Theorem 1 (opposite parity)**: vanishing of the binomial-Bernoulli sum. -/
theorem sum_binom_bernoulli_mul_weightedGaussSum_eq_zero_of_opposite_parity
    {k r : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k} (hr : 1 ≤ r) (hχ : χ ≠ 1)
    (hopp : χ (-1) = -(-1 : ℂ) ^ r) :
    ∑ q ∈ Finset.range (2 * (r / 2) + 1),
        (r.choose q : ℂ) * (bernoulli q : ℂ) * weightedGaussSum (r - q) χ = 0 := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have heven : χ.Even := by rw [_root_.DirichletCharacter.Even]; simpa using hopp
    simp [weightedGaussSum_one_eq_zero_of_even_of_ne_one heven hχ]
  · have hm := neg_two_pi_I_pow_div_factorial_mul_sum_bernoulli_eval_gaussSumAt χ hr2
    rw [← sum_binom_bernoulli_mul_weightedGaussSum_eq_bernoulli_eval_of_two_le hr2 χ, hopp,
      neg_add_cancel, mul_zero, zero_mul] at hm
    exact (mul_eq_zero.mp hm).resolve_left (two_pi_I_pow_div_factorial_ne_zero r)

/-- For an odd Dirichlet character $\chi$ modulo $k \ge 1$, $S(2, \chi) = S(1, \chi)$. -/
theorem weightedGaussSum_two_eq_weightedGaussSum_one_of_odd {k : ℕ} [NeZero k]
    {χ : DirichletCharacter ℂ k} (hχ : χ.Odd) :
    weightedGaussSum 2 χ = weightedGaussSum 1 χ := by
  have hne : χ ≠ 1 := by
    rintro rfl; exact _root_.DirichletCharacter.Odd.not_even 1 hχ even_one
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    exact _root_.DirichletCharacter.Odd.not_even χ hχ (even_of_le_two (by omega) χ)
  have h2 := sum_binom_bernoulli_mul_weightedGaussSum_eq_zero_of_opposite_parity (r := 2)
    (by omega) hne (by rw [_root_.DirichletCharacter.Odd] at hχ; rw [hχ]; norm_num)
  rw [show 2 * (2 / 2) + 1 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, weightedGaussSum_zero_eq_zero (Or.inl hk2)] at h2
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two] at h2; linear_combination h2

/-- For even $\chi \ne 1$ modulo $k \ge 1$, $S(3, \chi) = \frac{3}{2} S(2, \chi)$. -/
theorem weightedGaussSum_three_eq_three_div_two_mul_weightedGaussSum_two_of_even_ne_one
    {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k} (heven : χ.Even) (hχ : χ ≠ 1) :
    weightedGaussSum 3 χ = (3 / 2 : ℂ) * weightedGaussSum 2 χ := by
  have h3 := sum_binom_bernoulli_mul_weightedGaussSum_eq_zero_of_opposite_parity (r := 3)
    (by omega) hχ (by rw [_root_.DirichletCharacter.Even] at heven; rw [heven]; norm_num)
  rw [show 2 * (3 / 2) + 1 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, weightedGaussSum_one_eq_zero_of_even_of_ne_one heven hχ] at h3
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two] at h3; linear_combination h3

/-- Explicit formula for $L(2, \chi)$ when $\chi$ is even ($2 \le k$ or $\chi \ne 1$). -/
theorem LFunction_two_of_even {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k}
    (heven : χ.Even) (hk : 2 ≤ k ∨ χ ≠ 1) :
    χ.LFunction 2 = (π : ℂ) ^ 2 / k * (weightedGaussSum 2 χ - weightedGaussSum 1 χ) := by
  have h2 := sum_binom_bernoulli_mul_weightedGaussSum_eq_LFunction χ (r := 2) (by omega)
    (by rw [_root_.DirichletCharacter.Even] at heven; rw [heven]; norm_num)
  rw [show 2 * (2 / 2) + 1 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, weightedGaussSum_zero_eq_zero hk, heven] at h2
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two] at h2
  apply mul_left_cancel₀ (by simp [c_nat_ne_zero k] : (k : ℂ) * 2 / (2 * (π : ℂ) ^ 2) ≠ 0)
  rw [h2]; field_simp [c_nat_ne_zero k, c_pi_ne_zero]; ring

/-- Explicit formula for $L(3, \chi)$ of an odd Dirichlet character $\chi$ modulo $k \ge 1$. -/
theorem LFunction_three_of_odd {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k} (hχ : χ.Odd) :
    χ.LFunction 3 = -2 * I * (π : ℂ) ^ 3 / (3 * (k : ℂ) ^ 2) *
      (1 / (k : ℂ) ^ 2 * ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ 3 * gaussSumAt χ j -
        ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) * gaussSumAt χ j) := by
  have hne : χ ≠ 1 := by
    rintro rfl; exact _root_.DirichletCharacter.Odd.not_even 1 hχ even_one
  have h3 := sum_binom_bernoulli_mul_weightedGaussSum_eq_LFunction χ (r := 3) (by omega)
    (by rw [_root_.DirichletCharacter.Odd] at hχ; rw [hχ]; norm_num)
  rw [show 2 * (3 / 2) + 1 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, weightedGaussSum_two_eq_weightedGaussSum_one_of_odd hχ, hχ,
    show Nat.choose 3 1 = 3 from rfl, show Nat.choose 3 2 = 3 from rfl] at h3
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two] at h3
  rw [weightedGaussSum_eq_inv_pow_mul_sum hne, weightedGaussSum_eq_inv_pow_mul_sum hne,
    pow_one] at h3
  apply mul_left_cancel₀ (by simp [c_nat_ne_zero k, I_ne_zero] :
    (k : ℂ) * 6 / -(I * 4 * (π : ℂ) ^ 3) ≠ 0)
  rw [h3]; field_simp [c_nat_ne_zero k, c_pi_ne_zero, I_ne_zero]; norm_num [I_sq]; ring

/-- Explicit formula for $L(4, \chi)$ when $\chi$ is even and $\chi \ne 1$ ($k \ge 1$). -/
theorem LFunction_four_of_even_ne_one {k : ℕ} [NeZero k] {χ : DirichletCharacter ℂ k}
    (heven : χ.Even) (hχ : χ ≠ 1) :
    χ.LFunction 4 = -(π : ℂ) ^ 4 / (3 * (k : ℂ) ^ 3) *
      (1 / (k : ℂ) ^ 2 * ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ 4 * gaussSumAt χ j -
        2 * ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ 2 * gaussSumAt χ j) := by
  have h4 := sum_binom_bernoulli_mul_weightedGaussSum_eq_LFunction χ (r := 4) (by omega)
    (by rw [_root_.DirichletCharacter.Even] at heven; rw [heven]; norm_num)
  rw [show 2 * (4 / 2) + 1 = 5 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    bernoulli_eq_zero_of_odd (by decide : _root_.Odd 3) (by decide),
    weightedGaussSum_zero_eq_zero (Or.inr hχ),
    weightedGaussSum_three_eq_three_div_two_mul_weightedGaussSum_two_of_even_ne_one heven hχ,
    heven, show Nat.choose 4 1 = 4 from rfl, show Nat.choose 4 2 = 6 from rfl,
    show Nat.choose 4 3 = 4 from rfl] at h4
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four] at h4
  rw [weightedGaussSum_eq_inv_pow_mul_sum hχ, weightedGaussSum_eq_inv_pow_mul_sum hχ] at h4
  apply mul_left_cancel₀ (by simp [c_nat_ne_zero k] : -((k : ℂ) * 24) / (8 * (π : ℂ) ^ 4) ≠ 0)
  rw [h4]; field_simp [c_nat_ne_zero k, c_pi_ne_zero]; ring

end WeightedGaussSum

/-! ### Even and odd character counts and orthogonality (`3 ≤ k`) -/

section ParityOrthogonality

private lemma two_mul_card_parity_eq_totient {k : ℕ} (hk : 3 ≤ k)
    (P : DirichletCharacter ℂ k → Prop) [DecidablePred P] {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hP : ∀ χ : DirichletCharacter ℂ k, P χ ↔ χ (-1) = ε) :
    2 * (Finset.univ.filter P).card = k.totient := by
  have : NeZero k := ⟨by omega⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod k)ˣ) := complex_hasEnoughRootsOfUnity k
  have hcard := two_mul_card_apply_neg_one_eq (R := ℂ) (n := k) (by omega) hε
  have heq : {χ : DirichletCharacter ℂ k // χ (-1) = ε} ≃ {χ : DirichletCharacter ℂ k // P χ} :=
    Equiv.subtypeEquivRight fun χ ↦ (hP χ).symm
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr heq]; exact hcard

/-- For $k \ge 3$, twice the count of odd characters mod $k$ is $\varphi(k)$. -/
theorem two_mul_card_odd_eq_totient {k : ℕ} (hk : 3 ≤ k)
    [DecidablePred (Odd : DirichletCharacter ℂ k → Prop)] :
    2 * (Finset.univ.filter (Odd : DirichletCharacter ℂ k → Prop)).card = k.totient :=
  two_mul_card_parity_eq_totient hk Odd (Or.inr rfl) fun _ ↦ Iff.rfl

/-- For $k \ge 3$, the number of even complex Dirichlet characters mod $k$ is $\varphi(k) / 2$. -/
theorem card_even_eq_totient_div_two {k : ℕ} (hk : 3 ≤ k)
    [DecidablePred (Even : DirichletCharacter ℂ k → Prop)] :
    (Finset.univ.filter (Even : DirichletCharacter ℂ k → Prop)).card = k.totient / 2 := by
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod k)ˣ) := complex_hasEnoughRootsOfUnity k
  have h := _root_.DirichletCharacter.two_mul_card_even (R := ℂ) (n := k) (by omega)
  have h' : 2 * (Finset.univ.filter (Even : DirichletCharacter ℂ k → Prop)).card = k.totient := by
    convert h
  omega

/-- For $k \ge 3$, the number of odd complex Dirichlet characters mod $k$ is $\varphi(k) / 2$. -/
theorem card_odd_eq_totient_div_two {k : ℕ} (hk : 3 ≤ k)
    [DecidablePred (Odd : DirichletCharacter ℂ k → Prop)] :
    (Finset.univ.filter (Odd : DirichletCharacter ℂ k → Prop)).card = k.totient / 2 := by
  have h := two_mul_card_odd_eq_totient hk; omega

private lemma sum_parity_apply_eq {k : ℕ} (hk : 3 ≤ k) (P : DirichletCharacter ℂ k → Prop)
    [DecidablePred P] {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hP : ∀ χ : DirichletCharacter ℂ k, P χ ↔ χ (-1) = ε) (u : ZMod k) :
    ∑ χ ∈ Finset.univ.filter P, χ u = (if u = 1 then (k.totient : ℂ) / 2 else 0) +
      ε * (if u = -1 then (k.totient : ℂ) / 2 else 0) := by
  have : NeZero k := ⟨by omega⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod k)ˣ) := complex_hasEnoughRootsOfUnity k
  have hind (χ : DirichletCharacter ℂ k) :
      (if P χ then χ u else 0) = (1 / 2 : ℂ) * (χ u + ε * χ (-u)) := by
    rw [← neg_one_mul u, map_mul]
    by_cases hp : P χ
    · rw [ite_eq_left hp, (hP χ).mp hp]; rcases hε with rfl | rfl <;> ring
    · have hval : χ (-1) = -ε := by
        rcases hε with rfl | rfl <;> rcases χ.even_or_odd with hc | hc
        exacts [absurd ((hP χ).mpr hc) hp, by rw [hc], by rw [hc]; ring, absurd ((hP χ).mpr hc) hp]
      rw [ite_eq_right hp, hval]; rcases hε with rfl | rfl <;> ring
  rw [Finset.sum_filter]; simp_rw [hind, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_characters_eq ℂ u, sum_characters_eq ℂ (-u), neg_eq_iff_eq_neg]
  split_ifs <;> ring

/-- Single-argument orthogonality over odd complex Dirichlet characters modulo $k \ge 3$. -/
theorem sum_odd_apply_eq {k : ℕ} (hk : 3 ≤ k)
    [DecidablePred (Odd : DirichletCharacter ℂ k → Prop)] (u : ZMod k) :
    ∑ χ ∈ Finset.univ.filter (Odd : DirichletCharacter ℂ k → Prop), χ u =
      (if u = 1 then (k.totient : ℂ) / 2 else 0) -
        (if u = -1 then (k.totient : ℂ) / 2 else 0) := by
  rw [sum_parity_apply_eq hk Odd (Or.inr rfl) (fun _ ↦ Iff.rfl) u]; split_ifs <;> ring

private lemma sum_parity_mul_star_eq {k : ℕ} (hk : 3 ≤ k) (P : DirichletCharacter ℂ k → Prop)
    [DecidablePred P] {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hP : ∀ χ : DirichletCharacter ℂ k, P χ ↔ χ (-1) = ε) {m n : ZMod k} (hn : IsUnit n) :
    ∑ χ ∈ Finset.univ.filter P, χ m * star (χ n) =
      if m = n then (k.totient : ℂ) / 2 else if m = -n then ε * ((k.totient : ℂ) / 2) else 0 := by
  have hstar (χ : DirichletCharacter ℂ k) : χ m * star (χ n) = χ (m * n⁻¹) := by
    have hn_inv : χ⁻¹ n = χ n⁻¹ := mul_right_cancel₀ (hn.map χ).ne_zero (by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hn, ← map_mul,
        ZMod.inv_mul_of_unit n hn, map_one])
    rw [MulChar.star_apply', hn_inv, ← map_mul]
  have h1 : m * n⁻¹ = 1 ↔ m = n :=
    ⟨fun h ↦ by rw [← one_mul n, ← h, mul_assoc, ZMod.inv_mul_of_unit n hn, mul_one],
     fun h ↦ by rw [h, ZMod.mul_inv_of_unit n hn]⟩
  have h2 : m * n⁻¹ = -1 ↔ m = -n :=
    ⟨fun h ↦ by rw [← neg_one_mul n, ← h, mul_assoc, ZMod.inv_mul_of_unit n hn, mul_one],
     fun h ↦ by rw [h, neg_mul, ZMod.mul_inv_of_unit n hn]⟩
  have hne : n ≠ -n := fun h ↦ by
    have : Fact (2 < k) := ⟨by omega⟩
    exact ZMod.neg_one_ne_one (by
      rw [← ZMod.mul_inv_of_unit n hn, ← neg_mul, ← h, ZMod.mul_inv_of_unit n hn])
  simp_rw [hstar]; rw [sum_parity_apply_eq hk P hε hP (m * n⁻¹)]; simp only [h1, h2]
  split_ifs with ha hb
  · exact absurd (ha.symm.trans hb) hne
  all_goals ring

/-- Orthogonality over odd characters mod $k \ge 3$ for $m, n \in \mathbb{Z}/k\mathbb{Z}$. -/
theorem sum_odd_mul_star_eq {k : ℕ} (hk : 3 ≤ k)
    [DecidablePred (Odd : DirichletCharacter ℂ k → Prop)] {m n : ZMod k} (hn : IsUnit n) :
    ∑ χ ∈ Finset.univ.filter (Odd : DirichletCharacter ℂ k → Prop), χ m * star (χ n) =
      if m = n then (k.totient : ℂ) / 2 else if m = -n then -(k.totient : ℂ) / 2 else 0 := by
  simpa only [neg_one_mul, neg_div] using sum_parity_mul_star_eq hk Odd (Or.inr rfl)
    (fun _ ↦ Iff.rfl) (m := m) hn

/-- Orthogonality over even characters mod $k \ge 3$ for $m, n \in \mathbb{Z}/k\mathbb{Z}$. -/
theorem sum_even_mul_star_eq {k : ℕ} (hk : 3 ≤ k)
    [DecidablePred (Even : DirichletCharacter ℂ k → Prop)] {m n : ZMod k} (hn : IsUnit n) :
    ∑ χ ∈ Finset.univ.filter (Even : DirichletCharacter ℂ k → Prop), χ m * star (χ n) =
      if m = n then (k.totient : ℂ) / 2 else if m = -n then (k.totient : ℂ) / 2 else 0 := by
  simpa only [one_mul] using sum_parity_mul_star_eq hk Even (Or.inl rfl)
    (fun _ ↦ Iff.rfl) (m := m) hn

private lemma natCast_eq_natCast_iff_of_mem_Icc {k m n : ℕ} (hk : 3 ≤ k)
    (hm : m ∈ Finset.Icc 1 (k - 1)) (hn : n ∈ Finset.Icc 1 (k - 1)) :
    (m : ZMod k) = (n : ZMod k) ↔ m = n := by
  have : NeZero k := ⟨by omega⟩; rw [Finset.mem_Icc] at hm hn
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv

private lemma natCast_eq_neg_natCast_iff_of_mem_Icc {k m n : ℕ} (hk : 3 ≤ k)
    (hm : m ∈ Finset.Icc 1 (k - 1)) (hn : n ∈ Finset.Icc 1 (k - 1)) :
    (m : ZMod k) = -(n : ZMod k) ↔ m = k - n := by
  rw [Finset.mem_Icc] at hm hn; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (m + n) k).mp
      (by push_cast; rw [h, neg_add_cancel] : ((m + n : ℕ) : ZMod k) = 0)
    have ht0 : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ht; omega
    have ht2 : t < 2 := Nat.lt_of_not_le fun h2 ↦ absurd (ht ▸ Nat.mul_le_mul_left k h2) (by omega)
    rw [show t = 1 by omega, mul_one] at ht; omega
  · rw [h, Nat.cast_sub (by omega : n ≤ k), ZMod.natCast_self, zero_sub]

/-- Orthogonality over odd characters mod $k \ge 3$ on $m, n \in \{1, \dots, k - 1\}$. -/
theorem sum_odd_natCast_mul_star_eq {k : ℕ} (hk : 3 ≤ k)
    [DecidablePred (Odd : DirichletCharacter ℂ k → Prop)] {m n : ℕ}
    (hm : m ∈ Finset.Icc 1 (k - 1)) (hn : n ∈ Finset.Icc 1 (k - 1)) (hncop : n.Coprime k) :
    ∑ χ ∈ Finset.univ.filter (Odd : DirichletCharacter ℂ k → Prop), χ m * star (χ n) =
      if m = n then (k.totient : ℂ) / 2
      else if m = k - n then -(k.totient : ℂ) / 2 else 0 := by
  have : NeZero k := ⟨by omega⟩
  rw [sum_odd_mul_star_eq hk ((ZMod.isUnit_iff_coprime n k).mpr hncop)]
  simp only [natCast_eq_natCast_iff_of_mem_Icc hk hm hn,
    natCast_eq_neg_natCast_iff_of_mem_Icc hk hm hn]

/-- Orthogonality over even characters mod $k \ge 3$ on $m, n \in \{1, \dots, k - 1\}$. -/
theorem sum_even_natCast_mul_star_eq {k : ℕ} (hk : 3 ≤ k)
    [DecidablePred (Even : DirichletCharacter ℂ k → Prop)] {m n : ℕ}
    (hm : m ∈ Finset.Icc 1 (k - 1)) (hn : n ∈ Finset.Icc 1 (k - 1)) (hncop : n.Coprime k) :
    ∑ χ ∈ Finset.univ.filter (Even : DirichletCharacter ℂ k → Prop), χ m * star (χ n) =
      if m = n then (k.totient : ℂ) / 2
      else if m = k - n then (k.totient : ℂ) / 2 else 0 := by
  have : NeZero k := ⟨by omega⟩
  rw [sum_even_mul_star_eq hk ((ZMod.isUnit_iff_coprime n k).mpr hncop)]
  simp only [natCast_eq_natCast_iff_of_mem_Icc hk hm hn,
    natCast_eq_neg_natCast_iff_of_mem_Icc hk hm hn]

end ParityOrthogonality

/-! ### Principal-character $L$-values at positive even integers -/

section PrincipalLValues

/-- Evaluation of the principal-character Dirichlet $L$-function at $2m$ ($m \ne 0$). -/
theorem LFunction_one_two_mul {k m : ℕ} [NeZero k] (hm : m ≠ 0) :
    (k : ℂ) ^ (2 * m) / (π : ℂ) ^ (2 * m) * (1 : DirichletCharacter ℂ k).LFunction (2 * m) =
      (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ (2 * m - 1) * (bernoulli (2 * m) : ℂ) /
        ((2 * m).factorial : ℂ) * (ArithmeticFunction.jordanTotient (2 * m) k : ℂ) := by
  have hne1 : (2 * (m : ℂ)) ≠ 1 := by exact_mod_cast (by omega : 2 * m ≠ 1)
  have hL : (1 : DirichletCharacter ℂ k).LFunction (2 * m) =
      (∏ p ∈ k.primeFactors, (1 - ((p : ℂ) ^ (2 * m))⁻¹)) * riemannZeta (2 * m) := by
    change LFunctionTrivChar k (2 * (m : ℂ)) = _
    rw [LFunctionTrivChar_eq_mul_riemannZeta hne1]
    congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Complex.cpow_neg, show 2 * (m : ℂ) = ((2 * m : ℕ) : ℂ) by push_cast; rfl,
      Complex.cpow_natCast]
  rw [hL, riemannZeta_two_mul_nat hm,
    ArithmeticFunction.jordanTotient_eq_prod (2 * m) (NeZero.ne k)]
  field_simp [pow_ne_zero (2 * m) c_pi_ne_zero]

/-- Explicit evaluation $\frac{k^2}{\pi^2} L(2, \chi_0) = \frac{J_2(k)}{6}$. -/
theorem LFunction_one_two {k : ℕ} [NeZero k] : (k : ℂ) ^ 2 / (π : ℂ) ^ 2 *
    (1 : DirichletCharacter ℂ k).LFunction 2 = (ArithmeticFunction.jordanTotient 2 k : ℂ) / 6 := by
  have h := LFunction_one_two_mul (k := k) (m := 1) one_ne_zero
  norm_num [bernoulli_two, Nat.factorial] at h ⊢; exact h.trans (by ring)

/-- Explicit evaluation $\frac{k^4}{\pi^4} L(4, \chi_0) = \frac{J_4(k)}{90}$. -/
theorem LFunction_one_four {k : ℕ} [NeZero k] : (k : ℂ) ^ 4 / (π : ℂ) ^ 4 *
    (1 : DirichletCharacter ℂ k).LFunction 4 = (ArithmeticFunction.jordanTotient 4 k : ℂ) / 90 := by
  have h := LFunction_one_two_mul (k := k) (m := 2) (by decide)
  norm_num [bernoulli_four, Nat.factorial] at h ⊢; exact h.trans (by ring)

/-- Explicit evaluation $\frac{k^6}{\pi^6} L(6, \chi_0) = \frac{J_6(k)}{945}$. -/
theorem LFunction_one_six {k : ℕ} [NeZero k] : (k : ℂ) ^ 6 / (π : ℂ) ^ 6 *
    (1 : DirichletCharacter ℂ k).LFunction 6 =
    (ArithmeticFunction.jordanTotient 6 k : ℂ) / 945 := by
  have h := LFunction_one_two_mul (k := k) (m := 3) (by decide)
  norm_num [bernoulli_six, Nat.factorial] at h ⊢; exact h.trans (by ring)

/-- Explicit evaluation $\frac{k^8}{\pi^8} L(8, \chi_0) = \frac{J_8(k)}{9450}$. -/
theorem LFunction_one_eight {k : ℕ} [NeZero k] : (k : ℂ) ^ 8 / (π : ℂ) ^ 8 *
    (1 : DirichletCharacter ℂ k).LFunction 8 =
    (ArithmeticFunction.jordanTotient 8 k : ℂ) / 9450 := by
  have h := LFunction_one_two_mul (k := k) (m := 4) (by decide)
  norm_num [TauCeti.bernoulli_eight, Nat.factorial] at h ⊢; exact h.trans (by ring)

end PrincipalLValues

end PaperLib.DirichletCharacter

end
