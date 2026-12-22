module

public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.Combinatorics.TypeBStirling.Basic
public import PaperLib.RingTheory.PowerSeries.Sqrt

/-!
# Exponential Generating Series for Type B Stirling Numbers

This module develops formal exponential generating series for signless type B Stirling numbers of
the first kind $c_B(n, k)$ and type B Stirling numbers of the second kind $S_B(n, k)$ over
arbitrary commutative $\mathbb{Q}$-algebras, establishes the radical and logarithmic series
$(1 - 2X)^{1/2}$, $(1 - 2X)^{-1/2}$, and $-\frac{1}{2}\log(1 - 2X)$, and proves Sagan--Swanson
Theorem 4.1(c) together with the companion exponential generating series formula for $S_B(n, k)$
via formal ODE uniqueness.

## Main declarations

- `PowerSeries.stirlingFirstBPow`, `PowerSeries.stirlingSecondBPow`: formal exponential generating
  series $\sum_{n=0}^{\infty} \frac{c_B(n, k)}{n!} X^n$ and
  $\sum_{n=0}^{\infty} \frac{S_B(n, k)}{n!} X^n$.
- `PowerSeries.sqrtOneSubTwoX`, `PowerSeries.sqrtOneSubTwoX_sq`,
  `PowerSeries.sqrtOneSubTwoX_eq_posSqrt`: the formal binomial square root $(1 - 2X)^{1/2}$ and
  its identification with `PowerSeries.posSqrt (1 - 2 * X)`.
- `PowerSeries.invSqrtOneSubTwoX`, `PowerSeries.invSqrtOneSubTwoX_mul_sqrtOneSubTwoX`,
  `PowerSeries.one_sub_two_mul_X_mul_derivative_invSqrtOneSubTwoX`: the reciprocal square root
  $(1 - 2X)^{-1/2}$ and its first-order ODE.
- `PowerSeries.negHalfLogOneSubTwoX`,
  `PowerSeries.one_sub_two_mul_X_mul_derivative_negHalfLogOneSubTwoX`,
  `PowerSeries.subst_exp_negHalfLogOneSubTwoX`,
  `PowerSeries.subst_exp_neg_negHalfLogOneSubTwoX`: the series $-\frac{1}{2}\log(1 - 2X)$, its
  derivative identity, and exponential identities.
- `PowerSeries.one_sub_two_mul_X_mul_derivative_stirlingFirstBPow_zero`,
  `PowerSeries.one_sub_two_mul_X_mul_derivative_stirlingFirstBPow_succ`,
  `PowerSeries.stirlingFirstBPow_eq_inv_factorial_smul`,
  `PowerSeries.factorial_smul_stirlingFirstBPow`: formal ODEs and Sagan--Swanson Theorem 4.1(c),
  $\sum_{n=0}^{\infty} \frac{c_B(n, k)}{n!} X^n = \frac{1}{k!\sqrt{1 - 2X}}
  \left(-\frac{1}{2}\log(1 - 2X)\right)^k$.
- `PowerSeries.derivative_stirlingSecondBPow_succ`,
  `PowerSeries.stirlingSecondBPow_eq_inv_factorial_smul`,
  `PowerSeries.factorial_smul_stirlingSecondBPow`: formal ODE and exponential generating series
  $\sum_{n=0}^{\infty} \frac{S_B(n, k)}{n!} X^n = \frac{1}{k!} e^X
  \left(\frac{e^{2X} - 1}{2}\right)^k$.
- `PowerSeries.exists_stirlingB_generating_witness`: non-vacuity witness on `ℚ⟦X⟧`.

## References

* Alnour Altoum, Hasan Arslan, Mariam Zaarour, *Cauchy numbers in type $B$*, arXiv:2312.14652
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PowerSeries

section TypeBStirlingSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{c_B(n, k)}{n!} X^n \in R\llbracket X \rrbracket$ of the signless type B
Stirling numbers of the first kind over a commutative $\mathbb{Q}$-algebra $R$. -/
def stirlingFirstBPow (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.stirlingFirstB n k : ℚ) / (n.factorial : ℚ))

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{S_B(n, k)}{n!} X^n \in R\llbracket X \rrbracket$ of the type B
Stirling numbers of the second kind over a commutative $\mathbb{Q}$-algebra $R$. -/
def stirlingSecondBPow (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.stirlingSecondB n k : ℚ) / (n.factorial : ℚ))

/-- The formal square root series $(1 - 2X)^{1/2} \in R\llbracket X \rrbracket$ over a
commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def sqrtOneSubTwoX : R⟦X⟧ :=
  oneAddPow (algebraMap ℚ R (1 / 2)) (-2 * X)

/-- The formal reciprocal square root series $(1 - 2X)^{-1/2} \in R\llbracket X \rrbracket$ over
a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def invSqrtOneSubTwoX : R⟦X⟧ :=
  oneAddPow (algebraMap ℚ R (-1 / 2)) (-2 * X)

/-- The formal logarithmic series $-\frac{1}{2} \log(1 - 2X) \in R\llbracket X \rrbracket$ over a
commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def negHalfLogOneSubTwoX : R⟦X⟧ :=
  algebraMap ℚ R (-1 / 2) • (log R).subst (-2 * X)

variable {R}

/-- Definitional unfolding of `PowerSeries.stirlingFirstBPow`. -/
theorem stirlingFirstBPow_def (k : ℕ) :
    stirlingFirstBPow R k =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.stirlingFirstB n k : ℚ) / (n.factorial : ℚ)) :=
  rfl

/-- Definitional unfolding of `PowerSeries.stirlingSecondBPow`. -/
theorem stirlingSecondBPow_def (k : ℕ) :
    stirlingSecondBPow R k =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.stirlingSecondB n k : ℚ) / (n.factorial : ℚ)) :=
  rfl

/-- Definitional unfolding of `PowerSeries.sqrtOneSubTwoX`. -/
theorem sqrtOneSubTwoX_def :
    sqrtOneSubTwoX R = oneAddPow (algebraMap ℚ R (1 / 2)) (-2 * X) :=
  rfl

/-- Definitional unfolding of `PowerSeries.invSqrtOneSubTwoX`. -/
theorem invSqrtOneSubTwoX_def :
    invSqrtOneSubTwoX R = oneAddPow (algebraMap ℚ R (-1 / 2)) (-2 * X) :=
  rfl

/-- Definitional unfolding of `PowerSeries.negHalfLogOneSubTwoX`. -/
theorem negHalfLogOneSubTwoX_def :
    negHalfLogOneSubTwoX R = algebraMap ℚ R (-1 / 2) • (log R).subst (-2 * X) :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.stirlingFirstBPow R k`. -/
@[simp, grind =]
theorem coeff_stirlingFirstBPow (k n : ℕ) :
    coeff n (stirlingFirstBPow R k) =
      algebraMap ℚ R ((Nat.stirlingFirstB n k : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk _ _

/-- Coefficient of $X^n$ in `PowerSeries.stirlingSecondBPow R k`. -/
@[simp, grind =]
theorem coeff_stirlingSecondBPow (k n : ℕ) :
    coeff n (stirlingSecondBPow R k) =
      algebraMap ℚ R ((Nat.stirlingSecondB n k : ℚ) / (n.factorial : ℚ)) :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.stirlingFirstBPow R k`. -/
@[simp]
theorem constantCoeff_stirlingFirstBPow (k : ℕ) :
    constantCoeff (stirlingFirstBPow R k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_stirlingFirstBPow]
  cases k <;> simp

/-- Constant term of `PowerSeries.stirlingSecondBPow R k`. -/
@[simp]
theorem constantCoeff_stirlingSecondBPow (k : ℕ) :
    constantCoeff (stirlingSecondBPow R k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_stirlingSecondBPow]
  cases k <;> simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `stirlingFirstBPow`. -/
@[simp]
theorem map_stirlingFirstBPow {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) :
    map f (stirlingFirstBPow R k) = stirlingFirstBPow S k := by
  ext n
  simp [RingHom.map_rat_algebraMap]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `stirlingSecondBPow`. -/
@[simp]
theorem map_stirlingSecondBPow {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) :
    map f (stirlingSecondBPow R k) = stirlingSecondBPow S k := by
  ext n
  simp [RingHom.map_rat_algebraMap]

end TypeBStirlingSeries

/-! ### Radical and logarithmic power series calculus for $1 - 2X$ -/

section RadicalLogCalculus

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma hasSubst_neg_two_mul_X : HasSubst (-2 * X : R⟦X⟧) :=
  HasSubst.of_constantCoeff_zero' (by simp)

private lemma derivative_neg_two_mul_X :
    d⁄dX (-2 * X : R⟦X⟧) = C (algebraMap ℚ R (-2)) := by
  ext n
  rcases n with _ | n
  · rw [coeff_derivative, coeff_zero_C, neg_mul, map_neg, ← map_ofNat (C (R := R)) 2,
      coeff_C_mul, coeff_X, ite_eq_left rfl, mul_one, Nat.cast_zero, zero_add, mul_one,
      ← map_ofNat (algebraMap ℚ R) 2, ← map_neg]
  · rw [coeff_derivative, coeff_C_of_ne_zero (Nat.succ_ne_zero n), neg_mul, map_neg,
      ← map_ofNat (C (R := R)) 2, coeff_C_mul, coeff_X, ite_eq_right (by omega), mul_zero,
      neg_zero, zero_mul]

private lemma hasSubst_negHalfLogOneSubTwoX : HasSubst (negHalfLogOneSubTwoX R) :=
  HasSubst.of_constantCoeff_zero' (by
    rw [negHalfLogOneSubTwoX_def, smul_eq_C_mul, map_mul, constantCoeff_C, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero (by rw [← constantCoeff_eq]; simp),
      constantCoeff_log, map_zero, mul_zero])

/-- Constant term of `sqrtOneSubTwoX R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_sqrtOneSubTwoX : constantCoeff (sqrtOneSubTwoX R) = 1 :=
  constantCoeff_oneAddPow _ (by simp)

/-- `sqrtOneSubTwoX R` is a unit in `R⟦X⟧`. -/
theorem isUnit_sqrtOneSubTwoX : IsUnit (sqrtOneSubTwoX R) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_sqrtOneSubTwoX]; exact isUnit_one)

/-- Squaring identity `((1 - 2X)^{1/2}) ^ 2 = 1 - 2X` in `R⟦X⟧`. -/
theorem sqrtOneSubTwoX_sq : (sqrtOneSubTwoX R) ^ 2 = 1 - 2 * X := by
  rw [sqrtOneSubTwoX_def, sq, ← oneAddPow_add _ _ hasSubst_neg_two_mul_X, ← map_add,
    show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one, oneAddPow_one hasSubst_neg_two_mul_X,
    neg_mul, ← sub_eq_add_neg]

/-- Equivalence of `PowerSeries.sqrtOneSubTwoX R` with `PowerSeries.posSqrt (1 - 2 * X)`
whenever `2` is invertible in `R`. -/
theorem sqrtOneSubTwoX_eq_posSqrt [Invertible (2 : R)] :
    sqrtOneSubTwoX R = posSqrt (1 - 2 * X) :=
  eq_posSqrt_of_sq_eq constantCoeff_sqrtOneSubTwoX sqrtOneSubTwoX_sq

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `sqrtOneSubTwoX`. -/
@[simp]
theorem map_sqrtOneSubTwoX {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (sqrtOneSubTwoX R) = sqrtOneSubTwoX S := by
  rw [sqrtOneSubTwoX_def, map_oneAddPow f _ hasSubst_neg_two_mul_X,
    RingHom.map_rat_algebraMap]
  simp [sqrtOneSubTwoX_def, map_ofNat]

/-- Constant term of `invSqrtOneSubTwoX R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_invSqrtOneSubTwoX : constantCoeff (invSqrtOneSubTwoX R) = 1 :=
  constantCoeff_oneAddPow _ (by simp)

/-- `invSqrtOneSubTwoX R` is a unit in `R⟦X⟧`. -/
theorem isUnit_invSqrtOneSubTwoX : IsUnit (invSqrtOneSubTwoX R) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_invSqrtOneSubTwoX]; exact isUnit_one)

/-- Reciprocal identity `(1 - 2X)^{-1/2} (1 - 2X)^{1/2} = 1` in `R⟦X⟧`. -/
theorem invSqrtOneSubTwoX_mul_sqrtOneSubTwoX :
    invSqrtOneSubTwoX R * sqrtOneSubTwoX R = 1 := by
  rw [invSqrtOneSubTwoX_def, sqrtOneSubTwoX_def, ← oneAddPow_add _ _ hasSubst_neg_two_mul_X,
    ← map_add, show (-1 / 2 : ℚ) + 1 / 2 = 0 by norm_num, map_zero,
    oneAddPow_zero hasSubst_neg_two_mul_X]

/-- Reciprocal identity `(1 - 2X)^{1/2} (1 - 2X)^{-1/2} = 1` in `R⟦X⟧`. -/
theorem sqrtOneSubTwoX_mul_invSqrtOneSubTwoX :
    sqrtOneSubTwoX R * invSqrtOneSubTwoX R = 1 := by
  rw [mul_comm, invSqrtOneSubTwoX_mul_sqrtOneSubTwoX]

/-- First-order ODE $(1 - 2X)\, \frac{\mathrm{d}}{\mathrm{d}X} (1 - 2X)^{-1/2} = (1 - 2X)^{-1/2}$
in `R⟦X⟧`. -/
theorem one_sub_two_mul_X_mul_derivative_invSqrtOneSubTwoX :
    (1 - 2 * X) * d⁄dX (invSqrtOneSubTwoX R) = invSqrtOneSubTwoX R := by
  have h := derivative_oneAddPow (algebraMap ℚ R (-1 / 2)) hasSubst_neg_two_mul_X
  rw [← invSqrtOneSubTwoX_def, neg_mul, ← sub_eq_add_neg, ← neg_mul] at h
  have hcoeff : C (algebraMap ℚ R (-1 / 2)) * C (algebraMap ℚ R (-2)) = (1 : R⟦X⟧) := by
    rw [← map_mul, ← map_mul, show (-1 / 2 : ℚ) * (-2 : ℚ) = 1 by norm_num, map_one, map_one]
  rw [derivative_neg_two_mul_X, mul_right_comm, hcoeff, one_mul] at h
  exact h

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `invSqrtOneSubTwoX`. -/
@[simp]
theorem map_invSqrtOneSubTwoX {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (invSqrtOneSubTwoX R) = invSqrtOneSubTwoX S := by
  rw [invSqrtOneSubTwoX_def, map_oneAddPow f _ hasSubst_neg_two_mul_X,
    RingHom.map_rat_algebraMap]
  simp [invSqrtOneSubTwoX_def, map_ofNat]

/-- Constant term of `negHalfLogOneSubTwoX R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_negHalfLogOneSubTwoX : constantCoeff (negHalfLogOneSubTwoX R) = 0 := by
  rw [negHalfLogOneSubTwoX_def, smul_eq_C_mul, map_mul, constantCoeff_C, constantCoeff_eq,
    constantCoeff_subst_of_constantCoeff_zero (by rw [← constantCoeff_eq]; simp),
    constantCoeff_log, map_zero, mul_zero]

/-- Linear coefficient `[X^1] (-\frac{1}{2} \log(1 - 2X)) = 1`. -/
@[simp]
theorem coeff_one_negHalfLogOneSubTwoX : coeff 1 (negHalfLogOneSubTwoX R) = 1 := by
  have hsub : coeff 1 ((log R).subst (-2 * X)) = algebraMap ℚ R (-2) := by
    rw [coeff_subst' hasSubst_neg_two_mul_X, finsum_eq_single _ 1]
    · rw [pow_one, coeff_one_log, one_smul, neg_mul, map_neg, ← map_ofNat (C (R := R)) 2,
        coeff_C_mul, coeff_X, ite_eq_left rfl, mul_one, map_neg, ← map_ofNat (algebraMap ℚ R) 2,
        ← map_neg]
    · rintro (_ | _ | d) hd
      · simp
      · exact absurd rfl hd
      · have hord : ((1 : ℕ) : ℕ∞) < ((-2 * X : R⟦X⟧) ^ (d + 2)).order := by
          have h0 : constantCoeff (-2 * X : R⟦X⟧) = 0 := by simp
          exact (Nat.cast_lt.mpr (by omega : 1 < d + 2)).trans_le
            (le_order_pow_of_constantCoeff_eq_zero (d + 2) h0)
        rw [coeff_of_lt_order _ hord, smul_zero]
  rw [negHalfLogOneSubTwoX_def, coeff_smul, hsub, smul_eq_mul, ← map_mul,
    show (-1 / 2 : ℚ) * (-2 : ℚ) = 1 by norm_num, map_one]

/-- First-order ODE $(1 - 2X)\, \frac{\mathrm{d}}{\mathrm{d}X}\left(-\frac{1}{2}\log(1 - 2X)\right)
= 1$ in `R⟦X⟧`. -/
theorem one_sub_two_mul_X_mul_derivative_negHalfLogOneSubTwoX :
    (1 - 2 * X) * d⁄dX (negHalfLogOneSubTwoX R) = 1 := by
  have hd_log := congrArg (subst (-2 * X : R⟦X⟧)) (derivative_log_mul_one_add_X (A := R))
  rw [← coe_substAlgHom hasSubst_neg_two_mul_X, map_mul, map_add, map_one,
    coe_substAlgHom, subst_X hasSubst_neg_two_mul_X, neg_mul, ← sub_eq_add_neg,
    ← neg_mul (2 : R⟦X⟧) X] at hd_log
  have hd_y : d⁄dX (negHalfLogOneSubTwoX R) = (d⁄dX (log R)).subst (-2 * X) := by
    rw [negHalfLogOneSubTwoX_def, Derivation.map_smul, derivative_subst hasSubst_neg_two_mul_X,
      derivative_neg_two_mul_X, smul_eq_C_mul, ← mul_assoc,
      mul_comm (C (algebraMap ℚ R (-1 / 2))), mul_assoc, ← map_mul, ← map_mul,
      show (-1 / 2 : ℚ) * (-2 : ℚ) = 1 by norm_num, map_one, map_one, mul_one]
  rw [hd_y, mul_comm, hd_log]

/-- Exponential identity $\exp\left(-\frac{1}{2}\log(1 - 2X)\right) = (1 - 2X)^{-1/2}$ in
`R⟦X⟧`. -/
theorem subst_exp_negHalfLogOneSubTwoX :
    (exp R).subst (negHalfLogOneSubTwoX R) = invSqrtOneSubTwoX R := by
  have h := oneAddPow_eq_exp_subst_log (algebraMap ℚ R (-1 / 2)) (F := (-2 * X : R⟦X⟧)) (by simp)
  rw [← invSqrtOneSubTwoX_def, ← smul_eq_C_mul, ← negHalfLogOneSubTwoX_def] at h
  exact h.symm

/-- Exponential identity $\exp\left(\frac{1}{2}\log(1 - 2X)\right) = (1 - 2X)^{1/2}$ in
`R⟦X⟧`. -/
theorem subst_exp_neg_negHalfLogOneSubTwoX :
    (exp R).subst (-negHalfLogOneSubTwoX R) = sqrtOneSubTwoX R := by
  have h := oneAddPow_eq_exp_subst_log (algebraMap ℚ R (1 / 2)) (F := (-2 * X : R⟦X⟧)) (by simp)
  have hneg : -negHalfLogOneSubTwoX R = C (algebraMap ℚ R (1 / 2)) * (log R).subst (-2 * X) := by
    rw [negHalfLogOneSubTwoX_def, ← neg_smul, ← map_neg,
      show -(-1 / 2 : ℚ) = 1 / 2 by norm_num, smul_eq_C_mul]
  rw [← sqrtOneSubTwoX_def, ← hneg] at h
  exact h.symm

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `negHalfLogOneSubTwoX`. -/
@[simp]
theorem map_negHalfLogOneSubTwoX {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (negHalfLogOneSubTwoX R) = negHalfLogOneSubTwoX S := by
  rw [negHalfLogOneSubTwoX_def, smul_eq_C_mul, map_mul, map_C, RingHom.map_rat_algebraMap,
    PowerSeries.map, map_subst hasSubst_neg_two_mul_X, ← PowerSeries.map, map_log,
    negHalfLogOneSubTwoX_def, smul_eq_C_mul]
  simp only [map_neg, map_mul, map_ofNat, map_X]

end RadicalLogCalculus

/-! ### Sagan--Swanson Theorem 4.1(c) and the EGF of $S_B(n, k)$ -/

section GeneratingIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Base ODE $(1 - 2X)\, \frac{\mathrm{d}}{\mathrm{d}X} C_{B,0}(X) = C_{B,0}(X)$ for
`PowerSeries.stirlingFirstBPow R 0`. -/
theorem one_sub_two_mul_X_mul_derivative_stirlingFirstBPow_zero :
    (1 - 2 * X) * d⁄dX (stirlingFirstBPow R 0) = stirlingFirstBPow R 0 := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, ← map_ofNat (C (R := R)) 2, coeff_C_mul,
      coeff_zero_X_mul, mul_zero, sub_zero, coeff_derivative]
    simp
  | succ n =>
    rw [sub_mul, one_mul, map_sub, coeff_derivative, mul_assoc, ← map_ofNat (C (R := R)),
      coeff_C_mul, coeff_succ_X_mul, coeff_derivative]
    simp only [coeff_stirlingFirstBPow]
    have hq (m : ℕ) : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
    rw [hq (n + 1), hq n, ← map_mul, (map_ofNat (algebraMap ℚ R) 2).symm, ← map_mul,
      ← map_mul, ← map_sub]
    congr 1
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Nat.stirlingFirstB_succ_zero (n + 1),
      Nat.factorial_succ (n + 1)]
    push_cast
    have hn : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring

/-- Differential recurrence
$(1 - 2X)\, \frac{\mathrm{d}}{\mathrm{d}X} C_{B, k+1}(X) = C_{B, k+1}(X) + C_{B, k}(X)$
satisfied by `PowerSeries.stirlingFirstBPow`. -/
theorem one_sub_two_mul_X_mul_derivative_stirlingFirstBPow_succ (k : ℕ) :
    (1 - 2 * X) * d⁄dX (stirlingFirstBPow R (k + 1)) =
      stirlingFirstBPow R (k + 1) + stirlingFirstBPow R k := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, ← map_ofNat (C (R := R)) 2, coeff_C_mul,
      coeff_zero_X_mul, mul_zero, sub_zero, coeff_derivative, map_add]
    simp only [coeff_stirlingFirstBPow, zero_add, Nat.cast_one, Nat.factorial_one]
    cases k with
    | zero => simp
    | succ k => simp
  | succ n =>
    rw [sub_mul, one_mul, map_sub, coeff_derivative, mul_assoc, ← map_ofNat (C (R := R)),
      coeff_C_mul, coeff_succ_X_mul, coeff_derivative, map_add]
    simp only [coeff_stirlingFirstBPow]
    have hq (m : ℕ) : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
    rw [hq (n + 1), hq n, ← map_mul, (map_ofNat (algebraMap ℚ R) 2).symm, ← map_mul,
      ← map_mul, ← map_sub, ← map_add]
    congr 1
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Nat.stirlingFirstB_succ_succ (n + 1) k,
      Nat.factorial_succ (n + 1)]
    push_cast
    have hn : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring

/-- **Sagan--Swanson Theorem 4.1(c).** Over any commutative $\mathbb{Q}$-algebra $R$ and for every
$k \in \mathbb{N}$,
$\sum_{n=0}^{\infty} \frac{c_B(n, k)}{n!} X^n = \frac{1}{k!\sqrt{1 - 2X}}
\left(-\frac{1}{2}\log(1 - 2X)\right)^k$. -/
theorem stirlingFirstBPow_eq_inv_factorial_smul (k : ℕ) :
    stirlingFirstBPow R k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        (invSqrtOneSubTwoX R * (negHalfLogOneSubTwoX R) ^ k) := by
  have hU : IsUnit (constantCoeff (1 - 2 * X : R⟦X⟧)) := by
    rw [map_sub, map_one, map_mul, constantCoeff_X, mul_zero, sub_zero]
    exact isUnit_one
  induction k with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_smul, pow_zero, mul_one]
    refine eq_of_mul_derivative_eq_linear (U := 1 - 2 * X) (P := 1) (R := 0) hU ?_ ?_ ?_
    · simp
    · rw [one_mul, add_zero]
      exact one_sub_two_mul_X_mul_derivative_stirlingFirstBPow_zero
    · rw [one_mul, add_zero]
      exact one_sub_two_mul_X_mul_derivative_invSqrtOneSubTwoX
  | succ k ih =>
    set G : R⟦X⟧ :=
      algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) •
        (invSqrtOneSubTwoX R * (negHalfLogOneSubTwoX R) ^ (k + 1))
    have hG0 : constantCoeff G = 0 := by
      simp [G]
    have hG_ode : (1 - 2 * X) * d⁄dX G = G + stirlingFirstBPow R k := by
      have hd_prod :
          (1 - 2 * X) * d⁄dX (invSqrtOneSubTwoX R * (negHalfLogOneSubTwoX R) ^ (k + 1)) =
            invSqrtOneSubTwoX R * (negHalfLogOneSubTwoX R) ^ (k + 1) +
              ((k + 1 : ℕ) : R) • (invSqrtOneSubTwoX R * (negHalfLogOneSubTwoX R) ^ k) := by
        rw [Derivation.leibniz, derivative_pow, Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul]
        calc
          (1 - 2 * X) *
              (invSqrtOneSubTwoX R *
                  (((k + 1 : ℕ) : R⟦X⟧) * (negHalfLogOneSubTwoX R) ^ k *
                    d⁄dX (negHalfLogOneSubTwoX R)) +
                (negHalfLogOneSubTwoX R) ^ (k + 1) * d⁄dX (invSqrtOneSubTwoX R))
              = ((1 - 2 * X) * d⁄dX (invSqrtOneSubTwoX R)) * (negHalfLogOneSubTwoX R) ^ (k + 1) +
                  ((k + 1 : ℕ) : R⟦X⟧) * (invSqrtOneSubTwoX R * (negHalfLogOneSubTwoX R) ^ k) *
                    ((1 - 2 * X) * d⁄dX (negHalfLogOneSubTwoX R)) := by ring
          _ = invSqrtOneSubTwoX R * (negHalfLogOneSubTwoX R) ^ (k + 1) +
                ((k + 1 : ℕ) : R) • (invSqrtOneSubTwoX R * (negHalfLogOneSubTwoX R) ^ k) := by
            rw [one_sub_two_mul_X_mul_derivative_invSqrtOneSubTwoX,
              one_sub_two_mul_X_mul_derivative_negHalfLogOneSubTwoX, mul_one,
              ← map_natCast (C (R := R)), smul_eq_C_mul]
      have hfac :
          algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) * ((k + 1 : ℕ) : R) =
            algebraMap ℚ R (1 / (k.factorial : ℚ)) := by
        rw [show ((k + 1 : ℕ) : R) = algebraMap ℚ R ((k + 1 : ℕ) : ℚ) by simp, ← map_mul,
          Nat.factorial_succ]
        congr 1
        push_cast
        have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
        have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp
      dsimp only [G]
      rw [Derivation.map_smul, mul_smul_comm, hd_prod, smul_add, smul_smul, hfac, ← ih]
    refine eq_of_mul_derivative_eq_linear (U := 1 - 2 * X) (P := 1) (R := stirlingFirstBPow R k)
      hU ?_ ?_ ?_
    · simp [hG0]
    · rw [one_mul]
      exact one_sub_two_mul_X_mul_derivative_stirlingFirstBPow_succ k
    · rw [one_mul]
      exact hG_ode

/-- Factorial-cleared Sagan--Swanson Theorem 4.1(c):
$k!\, C_{B, k}(X) = (1 - 2X)^{-1/2} \left(-\frac{1}{2}\log(1 - 2X)\right)^k$ in
$R\llbracket X \rrbracket$. -/
theorem factorial_smul_stirlingFirstBPow (k : ℕ) :
    (k.factorial : R) • stirlingFirstBPow R k =
      invSqrtOneSubTwoX R * (negHalfLogOneSubTwoX R) ^ k := by
  rw [stirlingFirstBPow_eq_inv_factorial_smul, smul_smul, ← map_natCast (algebraMap ℚ R),
    ← map_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one,
    one_smul]

/-- Base identity `stirlingFirstBPow R 0 = invSqrtOneSubTwoX R`. -/
@[simp]
theorem stirlingFirstBPow_zero : stirlingFirstBPow R 0 = invSqrtOneSubTwoX R := by
  simp [stirlingFirstBPow_eq_inv_factorial_smul]

/-- First-power identity `stirlingFirstBPow R 1 = invSqrtOneSubTwoX R * negHalfLogOneSubTwoX R`. -/
@[simp]
theorem stirlingFirstBPow_one :
    stirlingFirstBPow R 1 = invSqrtOneSubTwoX R * negHalfLogOneSubTwoX R := by
  simp [stirlingFirstBPow_eq_inv_factorial_smul]

/-- Base identity `stirlingSecondBPow R 0 = exp R`. -/
@[simp]
theorem stirlingSecondBPow_zero : stirlingSecondBPow R 0 = exp R := by
  ext n
  simp [Nat.stirlingSecondB_zero_right]

/-- Differential recurrence
$\frac{\mathrm{d}}{\mathrm{d}X} S_{B, k+1}(X) = (2(k + 1) + 1) S_{B, k+1}(X) + S_{B, k}(X)$
satisfied by `PowerSeries.stirlingSecondBPow`. -/
theorem derivative_stirlingSecondBPow_succ (k : ℕ) :
    d⁄dX (stirlingSecondBPow R (k + 1)) =
      ((2 * (k + 1) + 1 : ℕ) : R) • stirlingSecondBPow R (k + 1) + stirlingSecondBPow R k := by
  ext n
  simp only [coeff_derivative, coeff_stirlingSecondBPow, Nat.stirlingSecondB_succ_succ,
    map_add, coeff_smul, smul_eq_mul]
  have h1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  have h2 : ((2 * (k + 1) + 1 : ℕ) : R) = algebraMap ℚ R ((2 * (k + 1) + 1 : ℕ) : ℚ) :=
    (map_natCast (algebraMap ℚ R) _).symm
  rw [h1, h2, ← map_mul, ← map_mul, ← map_add]
  congr 1
  rw [Nat.factorial_succ n]
  push_cast
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp
  ring

/-- Exponential generating series of the type B Stirling numbers of the second kind:
$\sum_{n=0}^{\infty} \frac{S_B(n, k)}{n!} X^n = \frac{1}{k!} e^X
\left(\frac{e^{2X} - 1}{2}\right)^k$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem stirlingSecondBPow_eq_inv_factorial_smul (k : ℕ) :
    stirlingSecondBPow R k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        (exp R * (algebraMap ℚ R (1 / 2) • (rescale (2 : R) (exp R) - 1)) ^ k) := by
  let W : R⟦X⟧ := algebraMap ℚ R (1 / 2) • (rescale (2 : R) (exp R) - 1)
  change stirlingSecondBPow R k = algebraMap ℚ R (1 / (k.factorial : ℚ)) • (exp R * W ^ k)
  have hconst_re : constantCoeff (rescale (2 : R) (exp R)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_exp]
  have hW0 : constantCoeff W = 0 := by
    simp [W, hconst_re]
  have hd_rescale : d⁄dX (rescale (2 : R) (exp R)) = (2 : R) • rescale (2 : R) (exp R) := by
    ext n
    rw [coeff_derivative, coeff_rescale, coeff_smul, coeff_rescale, coeff_exp, coeff_exp,
      smul_eq_mul]
    have h1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
    rw [mul_assoc, h1, ← map_mul, Nat.factorial_succ n]
    have hq : 1 / (((n + 1 : ℕ) * n.factorial : ℕ) : ℚ) * ((n : ℚ) + 1) =
        1 / (n.factorial : ℚ) := by
      push_cast
      have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hn, hn1]
    rw [hq, pow_succ]
    ring
  have hdW : d⁄dX W = (2 : R) • W + 1 := by
    have h2 : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num,
        map_one]
    dsimp only [W]
    rw [Derivation.map_smul, map_sub, derivative_one, sub_zero, hd_rescale, smul_smul,
      mul_comm (algebraMap ℚ R (1 / 2)) 2, h2, one_smul, smul_smul, h2, one_smul, sub_add_cancel]
  induction k with
  | zero =>
    simp
  | succ k ih =>
    set H : R⟦X⟧ := algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) • (exp R * W ^ (k + 1))
    have hH0 : constantCoeff H = 0 := by
      simp [H, hW0]
    have hH_ode :
        d⁄dX H = C ((2 * (k + 1) + 1 : ℕ) : R) * H + stirlingSecondBPow R k := by
      have hd_prod :
          d⁄dX (exp R * W ^ (k + 1)) =
            ((2 * (k + 1) + 1 : ℕ) : R) • (exp R * W ^ (k + 1)) +
              ((k + 1 : ℕ) : R) • (exp R * W ^ k) := by
        rw [Derivation.leibniz, derivative_exp, derivative_pow, Nat.add_sub_cancel, hdW,
          smul_eq_mul, smul_eq_mul]
        calc
          exp R * (((k + 1 : ℕ) : R⟦X⟧) * W ^ k * ((2 : R) • W + 1)) + W ^ (k + 1) * exp R
              = ((k + 1 : ℕ) : R⟦X⟧) * (2 : R⟦X⟧) * (exp R * W ^ (k + 1)) +
                  (exp R * W ^ (k + 1)) +
                  ((k + 1 : ℕ) : R⟦X⟧) * (exp R * W ^ k) := by
            rw [smul_eq_C_mul, map_ofNat, pow_succ]
            ring
          _ = ((2 * (k + 1) + 1 : ℕ) : R) • (exp R * W ^ (k + 1)) +
                ((k + 1 : ℕ) : R) • (exp R * W ^ k) := by
            simp only [smul_eq_C_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
              map_add, map_mul, map_ofNat, map_one, map_natCast]
            ring
      have hfac :
          algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) * ((k + 1 : ℕ) : R) =
            algebraMap ℚ R (1 / (k.factorial : ℚ)) := by
        rw [show ((k + 1 : ℕ) : R) = algebraMap ℚ R ((k + 1 : ℕ) : ℚ) by simp, ← map_mul,
          Nat.factorial_succ]
        congr 1
        push_cast
        have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
        have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp
      dsimp only [H]
      rw [Derivation.map_smul, hd_prod, smul_add, smul_smul, mul_comm (algebraMap ℚ R _),
        ← smul_smul, smul_eq_C_mul, map_natCast, smul_smul, hfac, ← ih]
    refine eq_of_mul_derivative_eq_linear
      (U := (1 : R⟦X⟧)) (P := C ((2 * (k + 1) + 1 : ℕ) : R)) (R := stirlingSecondBPow R k)
      (by simp) ?_ ?_ ?_
    · simp [hH0]
    · rw [one_mul, derivative_stirlingSecondBPow_succ, smul_eq_C_mul, map_natCast]
    · rw [one_mul]
      exact hH_ode

/-- Factorial-cleared EGF identity for type B Stirling numbers of the second kind:
$k!\, S_{B, k}(X) = e^X \left(\frac{e^{2X} - 1}{2}\right)^k$ in $R\llbracket X \rrbracket$. -/
theorem factorial_smul_stirlingSecondBPow (k : ℕ) :
    (k.factorial : R) • stirlingSecondBPow R k =
      exp R * (algebraMap ℚ R (1 / 2) • (rescale (2 : R) (exp R) - 1)) ^ k := by
  rw [stirlingSecondBPow_eq_inv_factorial_smul, smul_smul, ← map_natCast (algebraMap ℚ R),
    ← map_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one,
    one_smul]

/-- First-power identity
`stirlingSecondBPow R 1 = exp R * (algebraMap ℚ R (1 / 2) • (rescale (2 : R) (exp R) - 1))`. -/
@[simp]
theorem stirlingSecondBPow_one :
    stirlingSecondBPow R 1 =
      exp R * (algebraMap ℚ R (1 / 2) • (rescale (2 : R) (exp R) - 1)) := by
  simp [stirlingSecondBPow_eq_inv_factorial_smul]

/-- Non-vacuity witness on `ℚ⟦X⟧`: exhibits the nontrivial `ℚ`-algebra `ℚ⟦X⟧`, distinct
type B Stirling exponential generating series `stirlingFirstBPow ℚ 1 ≠ stirlingSecondBPow ℚ 1`,
and explicit degree-$3$ coefficients (`23 / 6` versus `13 / 6`). -/
theorem exists_stirlingB_generating_witness :
    Nontrivial ℚ⟦X⟧ ∧
      stirlingFirstBPow ℚ 1 ≠ stirlingSecondBPow ℚ 1 ∧
      coeff 3 (stirlingFirstBPow ℚ 1) = 23 / 6 ∧
      coeff 3 (stirlingSecondBPow ℚ 1) = 13 / 6 := by
  have h1 : coeff 3 (stirlingFirstBPow ℚ 1) = 23 / 6 := by
    rw [coeff_stirlingFirstBPow]
    simp
    norm_num
  have h2 : coeff 3 (stirlingSecondBPow ℚ 1) = 13 / 6 := by
    rw [coeff_stirlingSecondBPow]
    simp
    norm_num
  refine ⟨inferInstance, fun heq ↦ ?_, h1, h2⟩
  have h3 := congrArg (coeff 3) heq
  rw [h1, h2] at h3
  norm_num at h3

end GeneratingIdentities

end PowerSeries
