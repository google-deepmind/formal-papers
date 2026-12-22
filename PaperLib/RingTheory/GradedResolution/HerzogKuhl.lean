module

public import TauCeti.Algebra.Bigraded.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Logarithmic Euler Derivations and the Herzog–Kühl Equations for Pure Bigraded Series

Let `R` be a ring and `R[T;T⁻¹]` the Laurent polynomial ring in one invertible variable `T`. The
*logarithmic Euler derivation* $\vartheta = T \frac{d}{dT}$ acts diagonally in the monomial basis by
sending $a T^n$ to $n a T^n$ (`LaurentPolynomial.eulerDeriv`). Unlike the ordinary formal derivative
`LaurentPolynomial.derivative`, its iterates $\vartheta^m$ preserve exponents without lower-order
Pochhammer corrections: the $T^n$-coefficient of $\vartheta^m(f)$ is $f_n n^m$, and over a
commutative ring `R` evaluating $\vartheta^m(f)$ at $T = 1$ via `TauCeti.laurentEval` computes the
$m$-th degree moment $\sum_n f_n n^m$.

When a Laurent polynomial factors as $B(T) = (1 - T)^c Q(T)$ in `R[T;T⁻¹]`, iterating the Leibniz
rule produces $(\vartheta^m B)(1) = 0$ for $0 \le m < c$ and
$(\vartheta^c B)(1) = (-1)^c c!\, Q(1)$. Applied to the Alexander-graded Euler characteristic
`TauCeti.Bigraded.euler` of a finite-dimensional bigraded Poincaré series
`P : TauCeti.Bigraded.Series` (such as the bigraded Betti series $P_{i, j} = \beta_{i, j}(M)$ of a
graded module of codimension $c$ whose Hilbert numerator factors as $(1 - T)^c Q(T)$), this yields
the *Herzog–Kühl moment equations* for the alternating Betti moments
$M_m(P) = \sum_{i, j} (-1)^i j^m P_{i, j}$ (`TauCeti.Bigraded.bettiMoment`).

When `P` is *pure* of length $c$ along a strictly increasing shift sequence
$d_0 < d_1 < \dots < d_c$ (`TauCeti.Bigraded.IsPureOfShifts`), Lagrange interpolation via the monic
annihilator polynomials $L_u(X) = \prod_{r \ne u} (X - d_r)$ isolates each nonzero entry and gives
the closed-form Herzog–Kühl product identity
$\Bigl(\prod_{r \ne u} |d_u - d_r|\Bigr) P_{u, d_u} = c!\, Q(1),$
from which we deduce:
* nonnegativity $Q(1) \ge 0$ and the positivity equivalence $Q(1) > 0 \iff P \ne 0$;
* the least-common-multiple integrality divisibility
  $\mathrm{lcm}_{0 \le u \le c}\bigl(\prod_{r \ne u} |d_u - d_r|\bigr) \mid c!\, |Q(1)|$;
* the exact rational closed form $P_{u, d_u} = c!\, Q(1) / \prod_{r \ne u} |d_u - d_r|$ in
  $\mathbb{Q}$;
* the single-strand linear-resolution binomial formula $P_{u, d_0 + u} = \binom{c}{u} Q(1)$ for
  consecutive shifts $d_u = d_0 + u$, together with the explicit pure Betti table $(1, 3, 2)$ on
  shifts $(0, 2, 3)$ with $c = 2$ and $Q(1) = 3$.

## Main declarations

* `LaurentPolynomial.eulerDeriv`: the logarithmic Euler derivation $\vartheta = T \frac{d}{dT}$ on
  `R[T;T⁻¹]` over an arbitrary ring `R`, as an `R`-linear map.
* `LaurentPolynomial.eulerDerivation`: `LaurentPolynomial.eulerDeriv` bundled as a
  `Derivation R R[T;T⁻¹] R[T;T⁻¹]` over a commutative ring `R`.
* `LaurentPolynomial.coeff_iter_eulerDeriv`, `LaurentPolynomial.laurentEval_one_iter_eulerDeriv`:
  monomial-eigenvalue iteration formula and moment evaluation at $T = 1$.
* `LaurentPolynomial.laurentEval_one_iter_eulerDeriv_one_sub_T_pow_mul_eq_zero`,
  `LaurentPolynomial.laurentEval_one_iter_eulerDeriv_one_sub_T_pow_mul_self`: vanishing of
  $(\vartheta^m((1 - T)^c Q))(1)$ for $m < c$ and the leading factorial value $(-1)^c c!\, Q(1)$ at
  $m = c$.
* `TauCeti.Bigraded.bettiMoment`: the $m$-th alternating Betti moment
  $M_m(P) = \sum_{i, j} (-1)^i j^m P_{i, j}$ of a bigraded Poincaré series `P`.
* `TauCeti.Bigraded.bettiMoment_eq_zero_of_euler_eq_one_sub_T_pow_mul`,
  `TauCeti.Bigraded.bettiMoment_eq_of_euler_eq_one_sub_T_pow_mul`: Herzog–Kühl moment equations
  under an Euler factorization `euler P = (1 - T 1) ^ c * Q`.
* `TauCeti.Bigraded.IsPureOfShifts`: predicate that `P` is supported on bidegrees $(i, d_i)$ for
  $0 \le i \le c$.
* `TauCeti.Bigraded.IsPureOfShifts.prod_abs_mul_coeff_eq_factorial_mul_laurentEval`,
  `TauCeti.Bigraded.IsPureOfShifts.laurentEval_one_nonneg`,
  `TauCeti.Bigraded.IsPureOfShifts.laurentEval_one_pos_iff_ne_zero`,
  `TauCeti.Bigraded.IsPureOfShifts.lcm_prod_natAbs_dvd_factorial_mul`,
  `TauCeti.Bigraded.IsPureOfShifts.cast_rat_coeff_eq_div`: integer Herzog–Kühl formula, positivity
  characterization, LCM integrality divisibility, and rational closed form for pure series.
* `TauCeti.Bigraded.prod_erase_natAbs_add_cast_eq_mul_factorial`,
  `TauCeti.Bigraded.IsPureOfShifts.coeff_add_cast_eq_choose_mul_laurentEval`: single-strand
  consecutive-shift product and binomial Betti formula.
* `TauCeti.Bigraded.quadraticArtinianSeries`,
  `TauCeti.Bigraded.isPureOfShifts_quadraticArtinianSeries`,
  `TauCeti.Bigraded.euler_quadraticArtinianSeries`,
  `TauCeti.Bigraded.coeff_quadraticArtinianSeries`,
  `TauCeti.Bigraded.not_isPureOfShifts_single_add_single`: explicit pure Artinian Betti witness
  $(1, 3, 2)$ on shifts $(0, 2, 3)$ and nontrivial non-pure witness.
-/

public section

open scoped LaurentPolynomial Polynomial

/-! ### Logarithmic Euler derivation on Laurent polynomials -/

namespace LaurentPolynomial

section Ring

variable {R : Type*} [Ring R]

/-- The **logarithmic Euler derivation** $\vartheta = T \frac{d}{dT}$ on Laurent polynomials over a
ring `R`, sending every monomial $a T^n$ to $n a T^n$.

Because `R` need not be commutative, left `R`-linearity is obtained by composing
`LaurentPolynomial.derivative` with `LinearMap.mulRight R (T 1)`, which agrees pointwise with left
multiplication by the central generator `T 1`. -/
noncomputable def eulerDeriv : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] :=
  LinearMap.mulRight R (T 1) ∘ₗ LaurentPolynomial.derivative

/-- Definitional unfolding of `LaurentPolynomial.eulerDeriv` as composition with multiplication by
`T 1`. -/
theorem eulerDeriv_def :
    (eulerDeriv : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹]) =
      LinearMap.mulRight R (T 1) ∘ₗ LaurentPolynomial.derivative :=
  (rfl)

/-- Pointwise evaluation of `LaurentPolynomial.eulerDeriv` as $T \cdot f'(T)$. -/
theorem eulerDeriv_apply (p : R[T;T⁻¹]) :
    eulerDeriv p = T 1 * derivative p := by
  rw [eulerDeriv_def, LinearMap.comp_apply, LinearMap.mulRight_apply, T_mul]

/-- The logarithmic Euler derivation multiplies the monomial $a T^n$ by its integer exponent $n$. -/
@[simp, grind =]
theorem eulerDeriv_C_mul_T (a : R) (n : ℤ) :
    eulerDeriv (C a * T n) = C (a * n) * T n := by
  rw [eulerDeriv_apply, derivative_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T, T,
    AddMonoidAlgebra.single_mul_single]
  simp [add_sub_cancel]

/-- The logarithmic Euler derivation multiplies $T^n$ by $n$. -/
@[simp, grind =]
theorem eulerDeriv_T (n : ℤ) :
    eulerDeriv (T n : R[T;T⁻¹]) = (n : R[T;T⁻¹]) * T n := by
  simpa using eulerDeriv_C_mul_T (1 : R) n

/-- The logarithmic Euler derivation vanishes on constant Laurent polynomials `C a`. -/
@[simp, grind =]
theorem eulerDeriv_C (a : R) :
    eulerDeriv (C a : R[T;T⁻¹]) = 0 := by
  simpa using eulerDeriv_C_mul_T a 0

/-- The logarithmic Euler derivation vanishes on `1`. -/
@[simp, grind =]
theorem eulerDeriv_one :
    eulerDeriv (1 : R[T;T⁻¹]) = 0 := by
  simpa using eulerDeriv_C (1 : R)

/-- The $T^n$-coefficient of $\vartheta(f)$ is $n$ times the $T^n$-coefficient of $f$. -/
@[simp, grind =]
theorem coeff_eulerDeriv (f : R[T;T⁻¹]) (n : ℤ) :
    (eulerDeriv f).coeff n = f.coeff n * n := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, add_mul]
  | C_mul_T m a =>
    rw [eulerDeriv_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · rw [zero_mul]

/-- **Leibniz product rule** for the logarithmic Euler derivation $\vartheta = T \frac{d}{dT}$ over
any ring `R`. -/
theorem eulerDeriv_mul (f g : R[T;T⁻¹]) :
    eulerDeriv (f * g) = eulerDeriv f * g + f * eulerDeriv g := by
  rw [eulerDeriv_apply, derivative_mul, mul_add, ← mul_assoc, ← eulerDeriv_apply]
  congr 1
  rw [← mul_assoc, T_mul, mul_assoc, ← eulerDeriv_apply]

/-- Iterating $\vartheta$ $m$ times multiplies each $T^n$-coefficient by $n^m$. -/
@[simp, grind =]
theorem coeff_iter_eulerDeriv (m : ℕ) (f : R[T;T⁻¹]) (n : ℤ) :
    (eulerDeriv^[m] f).coeff n = f.coeff n * (n : R) ^ m := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', coeff_eulerDeriv, ih, mul_assoc, ← pow_succ]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

variable (R) in
/-- Over a commutative ring `R`, the logarithmic Euler operator $\vartheta = T \frac{d}{dT}$ bundled
as an `R`-algebra derivation `Derivation R R[T;T⁻¹] R[T;T⁻¹]`. -/
noncomputable def eulerDerivation : Derivation R R[T;T⁻¹] R[T;T⁻¹] where
  __ := eulerDeriv
  map_one_eq_zero' := eulerDeriv_one
  leibniz' f g := by
    rw [eulerDeriv_mul, smul_eq_mul, smul_eq_mul, mul_comm (eulerDeriv f), add_comm]

/-- Applying `LaurentPolynomial.eulerDerivation R` agrees with `LaurentPolynomial.eulerDeriv`. -/
@[simp, grind =]
theorem eulerDerivation_apply (f : R[T;T⁻¹]) :
    eulerDerivation R f = eulerDeriv f :=
  (rfl)

/-- Evaluating the $m$-th iterate $\vartheta^m(f)$ at the unit $T = 1$ computes the $m$-th power
moment $\sum_n f_n n^m$ of the Laurent coefficients of $f$. -/
theorem laurentEval_one_iter_eulerDeriv (m : ℕ) (f : R[T;T⁻¹]) :
    TauCeti.laurentEval (1 : Rˣ) (eulerDeriv^[m] f) =
      f.coeff.sum fun n a ↦ a * (n : R) ^ m := by
  have heval (g : R[T;T⁻¹]) :
      TauCeti.laurentEval (1 : Rˣ) g = g.coeff.sum fun _ a ↦ a := by
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, hp, hq, AddMonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    | C_mul_T n a =>
      rw [map_mul, AlgHom.apply_laurentPolynomial_C, TauCeti.laurentEval_T, one_zpow,
        Units.val_one, mul_one, Algebra.algebraMap_self, RingHom.id_apply, ← single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
  rw [heval, Finsupp.sum_of_support_subset _ (s := f.coeff.support) ?_ (fun _ a ↦ a)
    (fun _ _ ↦ rfl), Finsupp.sum]
  · exact Finset.sum_congr rfl fun n _ ↦ coeff_iter_eulerDeriv m f n
  · intro n hn
    rw [Finsupp.mem_support_iff, coeff_iter_eulerDeriv] at hn
    exact Finsupp.mem_support_iff.mpr fun h0 ↦ hn (by rw [h0, zero_mul])

/-- Inductive Leibniz expansion of $\vartheta^m((1 - T)^c Q)$ modulo $(1 - T)^{c - m + 1}$ for
$m \le c$. -/
private lemma iter_eulerDeriv_one_sub_T_pow_mul_aux (c m : ℕ) (hm : m ≤ c) (Q : R[T;T⁻¹]) :
    ∃ G : R[T;T⁻¹],
      eulerDeriv^[m] ((1 - T 1 : R[T;T⁻¹]) ^ c * Q) =
        ((-1 : R) ^ m * (c.descFactorial m : R)) • (T m * (1 - T 1) ^ (c - m) * Q) +
          (1 - T 1) ^ (c - m + 1) * G := by
  induction m with
  | zero =>
    exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨G, hG⟩ := ih (Nat.le_of_succ_le hm)
    have hcm : c - m = c - (m + 1) + 1 := by omega
    have hpow : ∀ k : ℕ, eulerDeriv ((1 - T 1 : R[T;T⁻¹]) ^ (k + 1)) =
        -(k + 1 : R[T;T⁻¹]) * T 1 * (1 - T 1) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, eulerDeriv_mul, ihk, map_sub, eulerDeriv_one, eulerDeriv_T]
        simp only [Int.cast_one, one_mul, zero_sub, Nat.cast_add, Nat.cast_one]
        ring
    rw [Function.iterate_succ_apply', hG, map_add, map_smul,
      eulerDeriv_mul (T m * (1 - T 1) ^ (c - m)) Q, eulerDeriv_mul (T m) ((1 - T 1) ^ (c - m)),
      hcm, hpow (c - (m + 1)),
      eulerDeriv_mul ((1 - T 1) ^ (c - (m + 1) + 1 + 1)) G, hpow (c - (m + 1) + 1),
      eulerDeriv_T]
    refine ⟨((-1 : R) ^ m * (c.descFactorial m : R)) •
        ((m : R[T;T⁻¹]) * T m * Q + T m * eulerDeriv Q) -
        ((c - (m + 1) + 1 + 1 : ℕ) : R[T;T⁻¹]) * T 1 * G +
        (1 - T 1) * eulerDeriv G, ?_⟩
    rw [Nat.descFactorial_succ, hcm]
    simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast,
      Int.cast_natCast, Nat.cast_add, Nat.cast_one, T_add]
    push_cast
    ring

/-- **Order-$c$ vanishing under iterated Euler derivations**: if $B(T) = (1 - T)^c Q(T)$ in
`R[T;T⁻¹]`, then $(\vartheta^m B)(1) = 0$ for every $m < c$. -/
theorem laurentEval_one_iter_eulerDeriv_one_sub_T_pow_mul_eq_zero
    {c m : ℕ} (hm : m < c) (Q : R[T;T⁻¹]) :
    TauCeti.laurentEval (1 : Rˣ) (eulerDeriv^[m] ((1 - T 1) ^ c * Q)) = 0 := by
  obtain ⟨G, hG⟩ := iter_eulerDeriv_one_sub_T_pow_mul_aux c m hm.le Q
  have hcm : c - m ≠ 0 := Nat.sub_ne_zero_of_lt hm
  rw [hG, map_add, map_smul]
  simp [zero_pow hcm]

/-- **Leading factorial identity under iterated Euler derivations**: for any $Q \in R[T, T^{-1}]$
and $c \in \mathbb{N}$, evaluating $\vartheta^c((1 - T)^c Q)$ at $T = 1$ yields
$(-1)^c c!\, Q(1)$. -/
theorem laurentEval_one_iter_eulerDeriv_one_sub_T_pow_mul_self
    (c : ℕ) (Q : R[T;T⁻¹]) :
    TauCeti.laurentEval (1 : Rˣ) (eulerDeriv^[c] ((1 - T 1) ^ c * Q)) =
      (-1 : R) ^ c * (c.factorial : R) * TauCeti.laurentEval (1 : Rˣ) Q := by
  obtain ⟨G, hG⟩ := iter_eulerDeriv_one_sub_T_pow_mul_aux c c le_rfl Q
  rw [hG, Nat.sub_self, Nat.descFactorial_self, map_add, map_smul]
  simp [smul_eq_mul, mul_assoc]

end CommRing

end LaurentPolynomial

/-! ### Alternating Betti moments and the Herzog–Kühl equations -/

namespace TauCeti.Bigraded

open AddMonoidAlgebra

/-- The $m$-th **alternating Betti moment** $M_m(P) = \sum_{i, j} (-1)^i j^m P_{i, j}$ of a
bigraded Poincaré series `P : Series`, defined by applying `LaurentPolynomial.eulerDeriv^[m]` to
`TauCeti.Bigraded.euler P` and evaluating at $T = 1$. -/
noncomputable def bettiMoment (P : Series) (m : ℕ) : ℤ :=
  TauCeti.laurentEval (1 : ℤˣ) (LaurentPolynomial.eulerDeriv^[m] (euler P))

/-- Definitional unfolding of `TauCeti.Bigraded.bettiMoment`. -/
theorem bettiMoment_def (P : Series) (m : ℕ) :
    bettiMoment P m =
      TauCeti.laurentEval (1 : ℤˣ) (LaurentPolynomial.eulerDeriv^[m] (euler P)) :=
  (rfl)

/-- Every alternating Betti moment of the zero series vanishes. -/
@[simp, grind =]
theorem bettiMoment_zero_series (m : ℕ) : bettiMoment 0 m = 0 := by
  rw [bettiMoment_def, map_zero, ← pow_apply_eq_iterate, map_zero, map_zero]

/-- Alternating Betti moments are additive in the bigraded Poincaré series. -/
theorem bettiMoment_add (P Q : Series) (m : ℕ) :
    bettiMoment (P + Q) m = bettiMoment P m + bettiMoment Q m := by
  rw [bettiMoment_def, bettiMoment_def, bettiMoment_def, map_add, ← pow_apply_eq_iterate,
    ← pow_apply_eq_iterate, ← pow_apply_eq_iterate, map_add, map_add]

/-- The $m$-th alternating Betti moment of `single (k, a) r` is $(-1)^k r a^m$. -/
@[simp, grind =]
theorem bettiMoment_single (k a : ℤ) (r : ℕ) (m : ℕ) :
    bettiMoment (single (k, a) r) m = (k.negOnePow : ℤ) * (r : ℤ) * a ^ m := by
  rw [bettiMoment_def, euler_single, LaurentPolynomial.laurentEval_one_iter_eulerDeriv,
    AddMonoidAlgebra.natCast_def, single_mul_single, zero_add, coeff_single,
    Finsupp.sum_single_index (by simp), Int.cast_id]
  ring

/-- Explicit bidegree expansion $M_m(P) = \sum_{(i, j)} (-1)^i P_{i, j} j^m$ of the $m$-th
alternating Betti moment. -/
theorem bettiMoment_eq_sum (P : Series) (m : ℕ) :
    bettiMoment P m = P.coeff.sum fun g r ↦ (g.1.negOnePow : ℤ) * (r : ℤ) * g.2 ^ m := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ =>
    rw [bettiMoment_add, hP, hQ, coeff_add,
      Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by push_cast; ring)]
  | single g r =>
    obtain ⟨k, a⟩ := g
    rw [bettiMoment_single, coeff_single, Finsupp.sum_single_index (by simp)]

/-- **Herzog–Kühl vanishing equations**: if the Alexander-graded Euler Laurent polynomial of `P`
factors as `euler P = (1 - T 1) ^ c * Q`, then $M_m(P) = 0$ for every $0 \le m < c$. -/
theorem bettiMoment_eq_zero_of_euler_eq_one_sub_T_pow_mul
    {P : Series} {c m : ℕ} {Q : ℤ[T;T⁻¹]}
    (heuler : euler P = (1 - LaurentPolynomial.T 1) ^ c * Q) (hm : m < c) :
    bettiMoment P m = 0 := by
  rw [bettiMoment_def, heuler]
  exact LaurentPolynomial.laurentEval_one_iter_eulerDeriv_one_sub_T_pow_mul_eq_zero hm Q

/-- **Herzog–Kühl leading moment equation**: if `euler P = (1 - T 1) ^ c * Q`, then the $c$-th
alternating Betti moment equals $(-1)^c c!\, Q(1)$. -/
theorem bettiMoment_eq_of_euler_eq_one_sub_T_pow_mul
    {P : Series} {c : ℕ} {Q : ℤ[T;T⁻¹]}
    (heuler : euler P = (1 - LaurentPolynomial.T 1) ^ c * Q) :
    bettiMoment P c = (-1 : ℤ) ^ c * (c.factorial : ℤ) * TauCeti.laurentEval (1 : ℤˣ) Q := by
  rw [bettiMoment_def, heuler]
  exact LaurentPolynomial.laurentEval_one_iter_eulerDeriv_one_sub_T_pow_mul_self c Q

/-! ### Pure bigraded series and closed-form Herzog–Kühl formulas -/

/-- A bigraded Poincaré series `P` is **pure** of length $c$ with degree shifts
$d : \mathrm{Fin}(c + 1) \to \mathbb{Z}$ if every nonzero entry of `P` lies in bidegree $(i, d_i)$
for some homological index $i \in \{0, \dots, c\}$. -/
def IsPureOfShifts (P : Series) {c : ℕ} (d : Fin (c + 1) → ℤ) : Prop :=
  ∀ m a : ℤ, P.coeff (m, a) ≠ 0 → ∃ i : Fin (c + 1), m = (i : ℤ) ∧ a = d i

/-- Definitional unfolding of `TauCeti.Bigraded.IsPureOfShifts`. -/
theorem isPureOfShifts_def (P : Series) {c : ℕ} (d : Fin (c + 1) → ℤ) :
    IsPureOfShifts P d =
      (∀ m a : ℤ, P.coeff (m, a) ≠ 0 → ∃ i : Fin (c + 1), m = (i : ℤ) ∧ a = d i) :=
  (rfl)

/-- Characterization of purity with shifts `d` via nonzero bidegree coefficients of `P`. -/
@[grind =]
theorem isPureOfShifts_iff {P : Series} {c : ℕ} {d : Fin (c + 1) → ℤ} :
    IsPureOfShifts P d ↔
      ∀ m a : ℤ, P.coeff (m, a) ≠ 0 → ∃ i : Fin (c + 1), m = (i : ℤ) ∧ a = d i :=
  Iff.rfl

/-- The zero bigraded Poincaré series is pure for every shift sequence `d`. -/
theorem isPureOfShifts_zero {c : ℕ} (d : Fin (c + 1) → ℤ) :
    IsPureOfShifts 0 d := by
  intro m a h
  simp at h

/-- Pure bigraded series with the same degree shifts are closed under addition. -/
theorem IsPureOfShifts.add {P₁ P₂ : Series} {c : ℕ} {d : Fin (c + 1) → ℤ}
    (h₁ : IsPureOfShifts P₁ d) (h₂ : IsPureOfShifts P₂ d) :
    IsPureOfShifts (P₁ + P₂) d := by
  intro m a hne
  rw [coeff_add, add_apply] at hne
  by_cases hp₁ : P₁.coeff (m, a) = 0
  · exact h₂ m a fun hp₂ ↦ hne (by rw [hp₁, hp₂])
  · exact h₁ m a hp₁

/-- A series concentrated in a single bidegree $(i, d_i)$ is pure of shifts $d$. -/
theorem isPureOfShifts_single {c : ℕ} (d : Fin (c + 1) → ℤ) (i : Fin (c + 1)) (r : ℕ) :
    IsPureOfShifts (single ((i : ℤ), d i) r) d := by
  intro m a hne
  rw [coeff_single, Finsupp.single_apply] at hne
  by_cases heq : (m, a) = ((i : ℤ), d i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨i, rfl, rfl⟩
  · simp only [heq, ↓reduceIte] at hne
    exact absurd rfl hne

/-- A pure series `P` of shifts `d` vanishes if and only if its entries $P_{i, d_i}$ vanish for all
$0 \le i \le c$. -/
theorem IsPureOfShifts.eq_zero_iff {P : Series} {c : ℕ} {d : Fin (c + 1) → ℤ}
    (hpure : IsPureOfShifts P d) :
    P = 0 ↔ ∀ i : Fin (c + 1), P.coeff (i, d i) = 0 := by
  refine ⟨fun h i ↦ by simp [h], fun h ↦ ?_⟩
  ext ⟨m, a⟩
  by_contra hne
  obtain ⟨i, rfl, rfl⟩ := hpure m a hne
  exact hne (h i)

/-- For a pure bigraded series `P` with degree shifts `d`, the $m$-th alternating Betti moment
collapses to the finite $(c + 1)$-term sum $\sum_{i=0}^c (-1)^i P_{i, d_i} d_i^m$. -/
theorem IsPureOfShifts.bettiMoment_eq {P : Series} {c : ℕ} {d : Fin (c + 1) → ℤ}
    (hpure : IsPureOfShifts P d) (m : ℕ) :
    bettiMoment P m =
      ∑ i : Fin (c + 1), (-1 : ℤ) ^ (i : ℕ) * (P.coeff (i, d i) : ℤ) * (d i) ^ m := by
  classical
  let emb : Fin (c + 1) ↪ ℤ × ℤ :=
    ⟨fun i ↦ ((i : ℤ), d i), fun i j hij ↦
      Fin.ext (Int.ofNat.inj (congrArg Prod.fst hij))⟩
  have hemb : ∀ i : Fin (c + 1), emb i = ((i : ℤ), d i) := fun _ ↦ rfl
  rw [bettiMoment_eq_sum, Finsupp.sum_of_support_subset P.coeff (s := Finset.univ.map emb) ?_
    (fun g r ↦ (g.1.negOnePow : ℤ) * (r : ℤ) * g.2 ^ m) (fun _ _ ↦ by simp)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hemb, Int.coe_negOnePow_natCast]
  · intro g hg
    obtain ⟨i, hi1, hi2⟩ := hpure g.1 g.2 (Finsupp.mem_support_iff.mp hg)
    refine Finset.mem_map.mpr ⟨i, Finset.mem_univ i, ?_⟩
    exact Prod.ext hi1.symm hi2.symm

private lemma fin_erase_filter_gt_card {c : ℕ} (u : Fin (c + 1)) :
    ((Finset.univ.erase u).filter (fun r : Fin (c + 1) ↦ u < r)).card = c - (u : ℕ) := by
  have heq :
      (Finset.univ.erase u).filter (fun r : Fin (c + 1) ↦ u < r) =
        Finset.Ioi u := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Ioi]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_gt h, h⟩⟩
  rw [heq]
  simp

private lemma prod_sub_eq_neg_one_pow_mul_prod_abs {c : ℕ} {d : Fin (c + 1) → ℤ}
    (hd : StrictMono d) (u : Fin (c + 1)) :
    (∏ r ∈ Finset.univ.erase u, (d u - d r)) =
      (-1 : ℤ) ^ (c - (u : ℕ)) * ∏ r ∈ Finset.univ.erase u, |d u - d r| := by
  have hterm : ∀ r ∈ Finset.univ.erase u,
      d u - d r = (if u < r then (-1 : ℤ) else 1) * |d u - d r| := by
    intro r hr
    have hne : r ≠ u := Finset.ne_of_mem_erase hr
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < d u - d r := sub_pos.mpr (hd hlt)
      simp [not_lt.mpr hlt.le, abs_of_pos hpos]
    · have hneg : d u - d r < 0 := sub_neg.mpr (hd hgt)
      simp [hgt, abs_of_neg hneg]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    fin_erase_filter_gt_card]

private lemma prod_abs_pos {c : ℕ} {d : Fin (c + 1) → ℤ}
    (hd : StrictMono d) (u : Fin (c + 1)) :
    0 < ∏ r ∈ Finset.univ.erase u, |d u - d r| := by
  refine Finset.prod_pos fun r hr ↦ abs_pos.mpr (sub_ne_zero.mpr ?_)
  exact hd.injective.ne (Finset.ne_of_mem_erase hr).symm

private lemma lagrangePoly_monic_and_deg {c : ℕ} (d : Fin (c + 1) → ℤ) (u : Fin (c + 1)) :
    (∏ r ∈ Finset.univ.erase u, (Polynomial.X - Polynomial.C (d r) : ℤ[X])).Monic ∧
      (∏ r ∈ Finset.univ.erase u, (Polynomial.X - Polynomial.C (d r) : ℤ[X])).natDegree = c := by
  have hmon : ∀ r ∈ Finset.univ.erase u,
      (Polynomial.X - Polynomial.C (d r) : ℤ[X]).Monic :=
    fun r _ ↦ Polynomial.monic_X_sub_C (d r)
  refine ⟨Polynomial.monic_prod_of_monic _ _ hmon, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
  have hdeg : ∀ r ∈ Finset.univ.erase u,
      (Polynomial.X - Polynomial.C (d r) : ℤ[X]).natDegree = 1 :=
    fun r _ ↦ Polynomial.natDegree_X_sub_C (d r)
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin, Nat.add_sub_cancel]

/-- **Herzog–Kühl closed-form integer equation**: if `P` is pure on strictly increasing shifts
$d_0 < d_1 < \dots < d_c$ and its Euler Laurent polynomial factors as `euler P = (1 - T 1) ^ c * Q`,
then for every $0 \le u \le c$,
$\Bigl(\prod_{r \ne u} |d_u - d_r|\Bigr) P_{u, d_u} = c!\, Q(1).$ -/
theorem IsPureOfShifts.prod_abs_mul_coeff_eq_factorial_mul_laurentEval
    {P : Series} {c : ℕ} {d : Fin (c + 1) → ℤ} {Q : ℤ[T;T⁻¹]}
    (hpure : IsPureOfShifts P d) (hd : StrictMono d)
    (heuler : euler P = (1 - LaurentPolynomial.T 1) ^ c * Q) (u : Fin (c + 1)) :
    (∏ r ∈ Finset.univ.erase u, |d u - d r|) * (P.coeff (u, d u) : ℤ) =
      (c.factorial : ℤ) * TauCeti.laurentEval (1 : ℤˣ) Q := by
  set L : ℤ[X] := ∏ r ∈ Finset.univ.erase u, (Polynomial.X - Polynomial.C (d r))
  obtain ⟨hLmon, hLdeg⟩ := lagrangePoly_monic_and_deg d u
  have heval_eq : ∀ i : Fin (c + 1),
      L.eval (d i) = ∏ r ∈ Finset.univ.erase u, (d i - d r) := fun i ↦ by
    simp [L, Polynomial.eval_prod]
  have hS_left :
      ∑ i : Fin (c + 1), (-1 : ℤ) ^ (i : ℕ) * (P.coeff (i, d i) : ℤ) * L.eval (d i) =
        (-1 : ℤ) ^ (u : ℕ) * (P.coeff (u, d u) : ℤ) *
          ∏ r ∈ Finset.univ.erase u, (d u - d r) := by
    rw [Finset.sum_eq_single u]
    · rw [heval_eq]
    · intro i _ hne
      rw [heval_eq]
      have hmem : i ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
      rw [Finset.prod_eq_zero hmem (sub_self (d i)), mul_zero]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have hS_right :
      ∑ i : Fin (c + 1), (-1 : ℤ) ^ (i : ℕ) * (P.coeff (i, d i) : ℤ) * L.eval (d i) =
        (-1 : ℤ) ^ c * (c.factorial : ℤ) * TauCeti.laurentEval (1 : ℤˣ) Q := by
    have hexp : ∀ i : Fin (c + 1),
        (-1 : ℤ) ^ (i : ℕ) * (P.coeff (i, d i) : ℤ) * L.eval (d i) =
          ∑ m ∈ Finset.range (c + 1),
            L.coeff m * ((-1 : ℤ) ^ (i : ℕ) * (P.coeff (i, d i) : ℤ) * (d i) ^ m) := fun i ↦ by
      rw [Polynomial.eval_eq_sum_range, hLdeg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hmom : ∀ m ∈ Finset.range (c + 1),
        ∑ i : Fin (c + 1), L.coeff m *
            ((-1 : ℤ) ^ (i : ℕ) * (P.coeff (i, d i) : ℤ) * (d i) ^ m) =
          L.coeff m * bettiMoment P m := fun m _ ↦ by
      rw [← Finset.mul_sum, hpure.bettiMoment_eq m]
    rw [Finset.sum_congr rfl hmom, Finset.sum_range_succ]
    have hvan : ∑ m ∈ Finset.range c, L.coeff m * bettiMoment P m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [bettiMoment_eq_zero_of_euler_eq_one_sub_T_pow_mul heuler (Finset.mem_range.mp hm),
          mul_zero]
    have hlead : L.coeff c = 1 := hLdeg ▸ hLmon.leadingCoeff
    rw [hvan, zero_add, hlead, one_mul, bettiMoment_eq_of_euler_eq_one_sub_T_pow_mul heuler]
  have hcomb := hS_left.symm.trans hS_right
  rw [prod_sub_eq_neg_one_pow_mul_prod_abs hd u] at hcomb
  have hsign :
      (-1 : ℤ) ^ (u : ℕ) * (P.coeff (u, d u) : ℤ) *
          ((-1 : ℤ) ^ (c - (u : ℕ)) * ∏ r ∈ Finset.univ.erase u, |d u - d r|) =
        (-1 : ℤ) ^ c * ((∏ r ∈ Finset.univ.erase u, |d u - d r|) * (P.coeff (u, d u) : ℤ)) := by
    have huc : (u : ℕ) + (c - (u : ℕ)) = c := Nat.add_sub_of_le (Nat.lt_succ_iff.mp u.isLt)
    calc (-1 : ℤ) ^ (u : ℕ) * (P.coeff (u, d u) : ℤ) *
          ((-1 : ℤ) ^ (c - (u : ℕ)) * ∏ r ∈ Finset.univ.erase u, |d u - d r|)
        = ((-1 : ℤ) ^ (u : ℕ) * (-1 : ℤ) ^ (c - (u : ℕ))) *
            ((∏ r ∈ Finset.univ.erase u, |d u - d r|) * (P.coeff (u, d u) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ c *
            ((∏ r ∈ Finset.univ.erase u, |d u - d r|) * (P.coeff (u, d u) : ℤ)) := by
          rw [← pow_add, huc]
  rw [hsign, mul_assoc ((-1 : ℤ) ^ c)] at hcomb
  exact mul_left_cancel₀ (pow_ne_zero c (by decide)) hcomb

/-- For a pure bigraded series `P` on strictly increasing shifts $d_0 < \dots < d_c$ with
`euler P = (1 - T 1) ^ c * Q`, the specialized multiplicity factor $Q(1)$ is nonnegative. -/
theorem IsPureOfShifts.laurentEval_one_nonneg
    {P : Series} {c : ℕ} {d : Fin (c + 1) → ℤ} {Q : ℤ[T;T⁻¹]}
    (hpure : IsPureOfShifts P d) (hd : StrictMono d)
    (heuler : euler P = (1 - LaurentPolynomial.T 1) ^ c * Q) :
    0 ≤ TauCeti.laurentEval (1 : ℤˣ) Q := by
  have h0 := hpure.prod_abs_mul_coeff_eq_factorial_mul_laurentEval hd heuler 0
  have hprod : 0 ≤ ∏ r ∈ Finset.univ.erase (0 : Fin (c + 1)), |d 0 - d r| :=
    (prod_abs_pos hd 0).le
  have hlhs : 0 ≤ (∏ r ∈ Finset.univ.erase (0 : Fin (c + 1)), |d 0 - d r|) *
      (P.coeff (((0 : Fin (c + 1)) : ℤ), d 0) : ℤ) :=
    mul_nonneg hprod (Nat.cast_nonneg _)
  rw [h0] at hlhs
  have hfac : (0 : ℤ) < c.factorial := Nat.cast_pos.mpr c.factorial_pos
  exact nonneg_of_mul_nonneg_right hlhs hfac

/-- **Herzog–Kühl multiplicity positivity**: under `IsPureOfShifts P d`, `StrictMono d`, and
`euler P = (1 - T 1) ^ c * Q`, we have $Q(1) > 0$ if and only if $P \ne 0$ (and when $P \ne 0$,
every pure Betti entry $P_{u, d_u}$ is strictly positive). -/
theorem IsPureOfShifts.laurentEval_one_pos_iff_ne_zero
    {P : Series} {c : ℕ} {d : Fin (c + 1) → ℤ} {Q : ℤ[T;T⁻¹]}
    (hpure : IsPureOfShifts P d) (hd : StrictMono d)
    (heuler : euler P = (1 - LaurentPolynomial.T 1) ^ c * Q) :
    0 < TauCeti.laurentEval (1 : ℤˣ) Q ↔ P ≠ 0 := by
  constructor
  · intro hpos hP0
    have h0 := hpure.prod_abs_mul_coeff_eq_factorial_mul_laurentEval hd heuler 0
    rw [hP0] at h0
    simp only [coeff_zero, zero_apply, CharP.cast_eq_zero, mul_zero] at h0
    have hrhs : 0 < (c.factorial : ℤ) * TauCeti.laurentEval (1 : ℤˣ) Q :=
      mul_pos (Nat.cast_pos.mpr c.factorial_pos) hpos
    omega
  · intro hPne
    obtain ⟨u, hu⟩ : ∃ u : Fin (c + 1), P.coeff (u, d u) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hPne (hpure.eq_zero_iff.mpr hall)
    have hEq := hpure.prod_abs_mul_coeff_eq_factorial_mul_laurentEval hd heuler u
    have hlhs : 0 < (∏ r ∈ Finset.univ.erase u, |d u - d r|) * (P.coeff (u, d u) : ℤ) :=
      mul_pos (prod_abs_pos hd u) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu))
    rw [hEq] at hlhs
    exact pos_of_mul_pos_right hlhs (Nat.cast_nonneg c.factorial)

/-- Natural-number form of the Herzog–Kühl equation:
$(\prod_{r \ne u} |d_u - d_r|_{\mathbb{N}}) \cdot P_{u, d_u} = c! \cdot |Q(1)|_{\mathbb{N}}$. -/
theorem IsPureOfShifts.prod_natAbs_mul_coeff_eq_factorial_mul_natAbs
    {P : Series} {c : ℕ} {d : Fin (c + 1) → ℤ} {Q : ℤ[T;T⁻¹]}
    (hpure : IsPureOfShifts P d) (hd : StrictMono d)
    (heuler : euler P = (1 - LaurentPolynomial.T 1) ^ c * Q) (u : Fin (c + 1)) :
    (∏ r ∈ Finset.univ.erase u, (d u - d r).natAbs) * P.coeff (u, d u) =
      c.factorial * (TauCeti.laurentEval (1 : ℤˣ) Q).natAbs := by
  have hZ := hpure.prod_abs_mul_coeff_eq_factorial_mul_laurentEval hd heuler u
  have hQ0 := hpure.laurentEval_one_nonneg hd heuler
  have hcast :
      (((∏ r ∈ Finset.univ.erase u, (d u - d r).natAbs) * P.coeff (u, d u) : ℕ) : ℤ) =
        ((c.factorial * (TauCeti.laurentEval (1 : ℤˣ) Q).natAbs : ℕ) : ℤ) := by
    push_cast
    rw [abs_of_nonneg hQ0]
    exact hZ
  exact Nat.cast_injective hcast

/-- **Herzog–Kühl LCM integrality condition** (Boij–Söderberg divisibility constraint): for any
pure series `P` on strictly increasing shifts $d_0 < \dots < d_c$ with
`euler P = (1 - T 1) ^ c * Q`, the least common multiple of the shift-difference products
$\prod_{r \ne u} |d_u - d_r|$ divides $c!\, |Q(1)|$. -/
theorem IsPureOfShifts.lcm_prod_natAbs_dvd_factorial_mul
    {P : Series} {c : ℕ} {d : Fin (c + 1) → ℤ} {Q : ℤ[T;T⁻¹]}
    (hpure : IsPureOfShifts P d) (hd : StrictMono d)
    (heuler : euler P = (1 - LaurentPolynomial.T 1) ^ c * Q) :
    (Finset.univ.lcm fun u : Fin (c + 1) ↦
        ∏ r ∈ Finset.univ.erase u, (d u - d r).natAbs) ∣
      c.factorial * (TauCeti.laurentEval (1 : ℤˣ) Q).natAbs := by
  refine Finset.lcm_dvd fun u _ ↦ ⟨P.coeff (u, d u), ?_⟩
  exact (hpure.prod_natAbs_mul_coeff_eq_factorial_mul_natAbs hd heuler u).symm

/-- **Herzog–Kühl rational closed form**: in $\mathbb{Q}$, each pure Betti number is uniquely
determined by the shifts $d_0 < \dots < d_c$ and the multiplicity factor $Q(1)$ via
$P_{u, d_u} = \frac{c!\, Q(1)}{\prod_{r \ne u} |d_u - d_r|}.$ -/
theorem IsPureOfShifts.cast_rat_coeff_eq_div
    {P : Series} {c : ℕ} {d : Fin (c + 1) → ℤ} {Q : ℤ[T;T⁻¹]}
    (hpure : IsPureOfShifts P d) (hd : StrictMono d)
    (heuler : euler P = (1 - LaurentPolynomial.T 1) ^ c * Q) (u : Fin (c + 1)) :
    (P.coeff (u, d u) : ℚ) =
      (c.factorial : ℚ) * (TauCeti.laurentEval (1 : ℤˣ) Q : ℚ) /
        ∏ r ∈ Finset.univ.erase u, |(d u : ℚ) - d r| := by
  have hZ := congrArg (Int.cast (R := ℚ))
    (hpure.prod_abs_mul_coeff_eq_factorial_mul_laurentEval hd heuler u)
  have hden_pos : (0 : ℚ) < ∏ r ∈ Finset.univ.erase u, |(d u : ℚ) - d r| := by
    have hposZ : (0 : ℚ) < ((∏ r ∈ Finset.univ.erase u, |d u - d r| : ℤ) : ℚ) := by
      exact_mod_cast prod_abs_pos hd u
    simpa [Int.cast_prod, Int.cast_abs, Int.cast_sub] using hposZ
  rw [eq_div_iff hden_pos.ne']
  simpa [Int.cast_mul, Int.cast_prod, Int.cast_abs, Int.cast_sub, Int.cast_natCast,
    mul_comm] using hZ

/-! ### Single-strand binomial specialization and explicit pure witnesses -/

/-- For consecutive shifts $d_u = d_0 + u$ ($0 \le u \le c$), the product of shift distances
$\prod_{r \ne u} |d_u - d_r|$ equals $u!\, (c - u)!$. -/
theorem prod_erase_natAbs_add_cast_eq_mul_factorial
    {c : ℕ} (d₀ : ℤ) (u : Fin (c + 1)) :
    (∏ r ∈ Finset.univ.erase u, ((d₀ + (u : ℤ)) - (d₀ + (r : ℤ))).natAbs) =
      (u : ℕ).factorial * (c - (u : ℕ)).factorial := by
  have hsub : ∀ r : Fin (c + 1),
      ((d₀ + (u : ℤ)) - (d₀ + (r : ℤ))).natAbs = ((u : ℤ) - (r : ℤ)).natAbs :=
    fun r ↦ by rw [add_sub_add_left_eq_sub]
  simp_rw [hsub]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase u)
    (fun r : Fin (c + 1) ↦ r < u)]
  congr 1
  · have h1 : (Finset.univ.erase u).filter (fun r : Fin (c + 1) ↦ r < u) = Finset.Iio u := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
    rw [h1, Nat.factorial_eq_prod_range_add_one]
    refine Finset.prod_bij (fun (r : Fin (c + 1)) _ ↦ (u : ℕ) - 1 - (r : ℕ)) ?_ ?_ ?_ ?_
    · intro r hr
      have hlt : (r : ℕ) < (u : ℕ) := Fin.lt_def.mp (Finset.mem_Iio.mp hr)
      exact Finset.mem_range.mpr (by omega)
    · intro r₁ hr₁ r₂ hr₂ heq
      have hlt₁ : (r₁ : ℕ) < (u : ℕ) := Fin.lt_def.mp (Finset.mem_Iio.mp hr₁)
      have hlt₂ : (r₂ : ℕ) < (u : ℕ) := Fin.lt_def.mp (Finset.mem_Iio.mp hr₂)
      exact Fin.ext (by omega)
    · intro k hk
      have hku : k < (u : ℕ) := Finset.mem_range.mp hk
      refine ⟨⟨(u : ℕ) - 1 - k, by omega⟩,
        Finset.mem_Iio.mpr (Fin.lt_def.mpr (by dsimp; omega)), ?_⟩
      dsimp
      omega
    · intro r hr
      have hlt : (r : ℕ) < (u : ℕ) := Fin.lt_def.mp (Finset.mem_Iio.mp hr)
      omega
  · have h2 : (Finset.univ.erase u).filter (fun r : Fin (c + 1) ↦ ¬ r < u) = Finset.Ioi u := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Ioi]
      exact ⟨fun ⟨hne, hnlt⟩ ↦ lt_of_le_of_ne (not_lt.mp hnlt) hne.symm,
        fun hgt ↦ ⟨ne_of_gt hgt, not_lt.mpr hgt.le⟩⟩
    rw [h2, Nat.factorial_eq_prod_range_add_one]
    refine Finset.prod_bij (fun (r : Fin (c + 1)) _ ↦ (r : ℕ) - (u : ℕ) - 1) ?_ ?_ ?_ ?_
    · intro r hr
      have hgt : (u : ℕ) < (r : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hr)
      exact Finset.mem_range.mpr (by omega)
    · intro r₁ hr₁ r₂ hr₂ heq
      have hgt₁ : (u : ℕ) < (r₁ : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hr₁)
      have hgt₂ : (u : ℕ) < (r₂ : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hr₂)
      exact Fin.ext (by omega)
    · intro k hk
      have hkc : k < c - (u : ℕ) := Finset.mem_range.mp hk
      refine ⟨⟨(u : ℕ) + k + 1, by omega⟩,
        Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp; omega)), ?_⟩
      dsimp
      omega
    · intro r hr
      have hgt : (u : ℕ) < (r : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hr)
      omega

/-- **Single-strand binomial Betti formula**: if `P` is pure on consecutive linear shifts
$d_u = d_0 + u$ ($0 \le u \le c$) and `euler P = (1 - T 1) ^ c * Q`, then
$P_{u, d_0 + u} = \binom{c}{u} Q(1)$
for every $0 \le u \le c$. -/
theorem IsPureOfShifts.coeff_add_cast_eq_choose_mul_laurentEval
    {P : Series} {c : ℕ} {d₀ : ℤ} {Q : ℤ[T;T⁻¹]}
    (hpure : IsPureOfShifts P (fun u : Fin (c + 1) ↦ d₀ + (u : ℤ)))
    (heuler : euler P = (1 - LaurentPolynomial.T 1) ^ c * Q) (u : Fin (c + 1)) :
    (P.coeff (u, d₀ + (u : ℤ)) : ℤ) = (c.choose u : ℤ) * TauCeti.laurentEval (1 : ℤˣ) Q := by
  have hd : StrictMono (fun u : Fin (c + 1) ↦ d₀ + (u : ℤ)) := fun i j hij ↦ by
    dsimp
    exact add_lt_add_right (Nat.cast_lt.mpr (Fin.lt_def.mp hij)) d₀
  have hhk := hpure.prod_abs_mul_coeff_eq_factorial_mul_laurentEval hd heuler u
  have hprod :
      (∏ r ∈ Finset.univ.erase u, |(d₀ + (u : ℤ)) - (d₀ + (r : ℤ))|) =
        (((u : ℕ).factorial * (c - (u : ℕ)).factorial : ℕ) : ℤ) := by
    rw [← prod_erase_natAbs_add_cast_eq_mul_factorial d₀ u, Nat.cast_prod]
    exact Finset.prod_congr rfl fun r _ ↦ (Int.natCast_natAbs _).symm
  have hfac : (c.factorial : ℤ) =
      (c.choose u : ℤ) * (((u : ℕ).factorial * (c - (u : ℕ)).factorial : ℕ) : ℤ) := by
    have hnat : c.factorial = c.choose u * ((u : ℕ).factorial * (c - (u : ℕ)).factorial) := by
      rw [← mul_assoc]
      exact (Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp u.isLt)).symm
    exact_mod_cast hnat
  rw [hprod, hfac] at hhk
  have hne : (((u : ℕ).factorial * (c - (u : ℕ)).factorial : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (u : ℕ).factorial_ne_zero (c - (u : ℕ)).factorial_ne_zero
  refine mul_left_cancel₀ hne ?_
  calc (((u : ℕ).factorial * (c - (u : ℕ)).factorial : ℕ) : ℤ) * (P.coeff (u, d₀ + (u : ℤ)) : ℤ)
      = (c.choose u : ℤ) * (((u : ℕ).factorial * (c - (u : ℕ)).factorial : ℕ) : ℤ) *
          TauCeti.laurentEval (1 : ℤˣ) Q := hhk
    _ = (((u : ℕ).factorial * (c - (u : ℕ)).factorial : ℕ) : ℤ) *
          ((c.choose u : ℤ) * TauCeti.laurentEval (1 : ℤˣ) Q) := by ring

/-- Explicit bigraded Betti series $(1, 3, 2)$ in bidegrees $(0, 0)$, $(1, 2)$, and $(2, 3)$,
realizing the pure resolution of $k[x, y] / (x^2, x y, y^2)$ (codimension $c = 2$, shifts
$(0, 2, 3)$, and Hilbert numerator $(1 - T)^2 (1 + 2 T)$ with multiplicity $Q(1) = 3$). -/
noncomputable def quadraticArtinianSeries : Series :=
  single (0, 0) 1 + single (1, 2) 3 + single (2, 3) 2

/-- Definitional unfolding of `TauCeti.Bigraded.quadraticArtinianSeries`. -/
theorem quadraticArtinianSeries_def :
    quadraticArtinianSeries = single (0, 0) 1 + single (1, 2) 3 + single (2, 3) 2 :=
  (rfl)

/-- `TauCeti.Bigraded.quadraticArtinianSeries` is pure of length $2$ along the strictly increasing
shift sequence `![0, 2, 3]`. -/
theorem isPureOfShifts_quadraticArtinianSeries :
    IsPureOfShifts quadraticArtinianSeries ![0, 2, 3] := by
  intro m a hne
  rw [quadraticArtinianSeries_def, coeff_add, coeff_add] at hne
  simp only [add_apply, coeff_single, Finsupp.single_apply] at hne
  by_cases h0 : (m, a) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    exact ⟨0, rfl, rfl⟩
  · by_cases h1 : (m, a) = (1, 2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact ⟨1, rfl, rfl⟩
    · by_cases h2 : (m, a) = (2, 3)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact ⟨2, rfl, rfl⟩
      · simp only [h0, h1, h2, ↓reduceIte] at hne
        exact absurd rfl hne

/-- The Alexander-graded Euler Laurent polynomial of `TauCeti.Bigraded.quadraticArtinianSeries`
factors as $(1 - T)^2 (1 + 2 T)$. -/
theorem euler_quadraticArtinianSeries :
    euler quadraticArtinianSeries =
      (1 - LaurentPolynomial.T 1) ^ 2 * (1 + 2 * LaurentPolynomial.T 1) := by
  rw [quadraticArtinianSeries_def, map_add, map_add, euler_single, euler_single, euler_single]
  have h0 : ((0 : ℤ).negOnePow : ℤ) = 1 := rfl
  have h1 : ((1 : ℤ).negOnePow : ℤ) = -1 := rfl
  have h2 : ((2 : ℤ).negOnePow : ℤ) = 1 := by
    rw [Int.negOnePow_even 2 ⟨1, rfl⟩]
    rfl
  rw [h0, h1, h2]
  have hs0 : (AddMonoidAlgebra.single (0 : ℤ) (1 : ℤ) : ℤ[T;T⁻¹]) = 1 := rfl
  have hs2 : (AddMonoidAlgebra.single (2 : ℤ) (-1 : ℤ) : ℤ[T;T⁻¹]) =
      -(LaurentPolynomial.T 1) ^ 2 := by
    rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T_pow]
    simp
  have hs3 : (AddMonoidAlgebra.single (3 : ℤ) (1 : ℤ) : ℤ[T;T⁻¹]) =
      (LaurentPolynomial.T 1) ^ 3 := by
    rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T_pow]
    simp
  rw [hs0, hs2, hs3]
  ring

/-- Explicit recovery of the pure Betti numbers $(1, 3, 2)$ of `quadraticArtinianSeries` on shifts
`![0, 2, 3]`, matching $2! \cdot 3 / 6 = 1$, $2! \cdot 3 / 2 = 3$, and $2! \cdot 3 / 3 = 2$. -/
theorem coeff_quadraticArtinianSeries :
    quadraticArtinianSeries.coeff (0, 0) = 1 ∧
      quadraticArtinianSeries.coeff (1, 2) = 3 ∧
      quadraticArtinianSeries.coeff (2, 3) = 2 := by
  rw [quadraticArtinianSeries_def]
  simp [coeff_add, coeff_single]

/-- Nontrivial negative witness: a series supported in two distinct internal degrees $(0, 0)$ and
$(0, 1)$ at homological degree $0$ is not pure for any shift sequence
$d : \mathrm{Fin}(c + 1) \to \mathbb{Z}$. -/
theorem not_isPureOfShifts_single_add_single {c : ℕ} (d : Fin (c + 1) → ℤ) :
    ¬ IsPureOfShifts (single (0, 0) 1 + single (0, 1) 1 : Series) d := by
  intro hpure
  have h0 : ((single (0, 0) 1 + single (0, 1) 1 : Series)).coeff (0, 0) ≠ 0 := by
    simp [coeff_add, coeff_single]
  have h1 : ((single (0, 0) 1 + single (0, 1) 1 : Series)).coeff (0, 1) ≠ 0 := by
    simp [coeff_add, coeff_single]
  obtain ⟨i, hi0, hd0⟩ := hpure 0 0 h0
  obtain ⟨j, hj0, hd1⟩ := hpure 0 1 h1
  have hij : i = j := by
    have hval : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) := hi0.symm.trans hj0
    exact Fin.ext (Nat.cast_injective hval)
  subst hij
  omega

end TauCeti.Bigraded
