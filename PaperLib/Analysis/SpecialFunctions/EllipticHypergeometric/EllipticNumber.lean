module

public import PaperLib.Analysis.SpecialFunctions.EllipticHypergeometric.Basic
public import PaperLib.Analysis.QCalculus.QBinomial

/-!
# Elliptic Numbers, Elliptic Weights, and Basic Degenerations

This module develops the elliptic numbers $[z]_{a,b;q,p}$, elliptic weights $W_{a,b;q,p}(k)$, and
elliptic factorials $[m]_{a,b;q,p}!$ of Schlosser--Yoo and Schlosser--Senapati--Uncu on top of
`TauCeti.qTheta`, `PaperLib.EllipticHypergeometric.weierstrass_theta_addition_five`, and
`QCalculus.qNumber`:

1. **Core definitions and $p = 0$ specializations**: `ellipticNumber`, `ellipticWeight`,
   `ellipticFactorial`, `abqNumber`, `aqNumber`, `bqNumber`, `abqWeight`, `aqWeight`, `bqWeight`,
   and nome-$0$ collapse lemmas `ellipticNumber_zero_nome`, `ellipticWeight_zero_nome`.
2. **Boundary values and cocycle / algebraic laws**: `ellipticNumber_zero`, `ellipticNumber_one`,
   `ellipticWeight_zero`, `ellipticWeight_add`, `ellipticWeight_neg`, `ellipticNumber_neg`,
   `ellipticNumber_neg_eq_inv_mul`, `ellipticNumber_mul_int`, and `ellipticNumber_mul`.
3. **Weierstrass-based fundamental addition identities**: `ellipticNumber_add`,
   `sum_ellipticWeight_eq_ellipticNumber`, and `ellipticNumber_quad_rel` proved unconditionally for
   $\lVert p \rVert < 1$ via `weierstrass_theta_addition_five`.
4. **Basic ($p = 0$) identities and limit degenerations**: addition, quadratic, cocycle, and
   reflection laws for `abq`/`aq`/`bq` numbers and weights and `QCalculus.qNumber`, plus explicit
   `Filter.Tendsto` degenerations as $b \to 0$, $b \to \infty$, $a \to 0$, and $a \to \infty$.
5. **Explicit parameter specializations**: sample checks at $p = 1/2$, $q = 1/3$, $a = 1/5$,
   $b = 1/7$ verifying simultaneous nonvanishing of the theta-function denominators.

## Main declarations

* `PaperLib.EllipticHypergeometric.ellipticNumber`,
  `PaperLib.EllipticHypergeometric.ellipticWeight`,
  `PaperLib.EllipticHypergeometric.ellipticFactorial`,
  `PaperLib.EllipticHypergeometric.abqNumber`,
  `PaperLib.EllipticHypergeometric.aqNumber`,
  `PaperLib.EllipticHypergeometric.bqNumber`,
  `PaperLib.EllipticHypergeometric.abqWeight`,
  `PaperLib.EllipticHypergeometric.aqWeight`,
  `PaperLib.EllipticHypergeometric.bqWeight`:
  elliptic numbers, weights, factorials, and $p = 0$ forms.
* `PaperLib.EllipticHypergeometric.ellipticNumber_zero`,
  `PaperLib.EllipticHypergeometric.ellipticNumber_one`,
  `PaperLib.EllipticHypergeometric.ellipticWeight_zero`,
  `PaperLib.EllipticHypergeometric.ellipticWeight_add`,
  `PaperLib.EllipticHypergeometric.ellipticWeight_neg`,
  `PaperLib.EllipticHypergeometric.ellipticNumber_neg`,
  `PaperLib.EllipticHypergeometric.ellipticNumber_mul_int`,
  `PaperLib.EllipticHypergeometric.ellipticNumber_mul`:
  boundary values, cocycle identities, and multiplicative composition laws.
* `PaperLib.EllipticHypergeometric.ellipticNumber_add`,
  `PaperLib.EllipticHypergeometric.sum_ellipticWeight_eq_ellipticNumber`,
  `PaperLib.EllipticHypergeometric.ellipticNumber_quad_rel`:
  Weierstrass addition, geometric sum, and quadratic difference relation.
* `PaperLib.EllipticHypergeometric.abqNumber_add`,
  `PaperLib.EllipticHypergeometric.aqNumber_add`,
  `PaperLib.EllipticHypergeometric.bqNumber_add`,
  `PaperLib.EllipticHypergeometric.qNumber_add`,
  `PaperLib.EllipticHypergeometric.aqNumber_quad_rel`,
  `PaperLib.EllipticHypergeometric.bqNumber_quad_rel`,
  `PaperLib.EllipticHypergeometric.tendsto_abqNumber_zero_right`,
  `PaperLib.EllipticHypergeometric.tendsto_abqNumber_cobounded_right`,
  `PaperLib.EllipticHypergeometric.tendsto_abqNumber_zero_left`,
  `PaperLib.EllipticHypergeometric.tendsto_abqNumber_cobounded_left`,
  `PaperLib.EllipticHypergeometric.tendsto_aqNumber_zero_left`,
  `PaperLib.EllipticHypergeometric.tendsto_aqNumber_cobounded_left`,
  `PaperLib.EllipticHypergeometric.tendsto_bqNumber_zero_left`,
  `PaperLib.EllipticHypergeometric.tendsto_bqNumber_cobounded_left`:
  $p = 0$ laws and limit degenerations.

## References

* Gaurav Bhatnagar, Archna Kumari, Michael J. Schlosser, *An esoteric identity with many
  parameters and other elliptic extensions of elementary identities*, arXiv:2310.20219 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.EllipticHypergeometric

open scoped PaperLib.EllipticHypergeometric

/-! ### Core definitions and $p = 0$ specializations -/

section Definitions

/-- The elliptic analogue of a complex number $z$:
$[z]_{a,b;q,p} = \frac{\theta_p(q^z)\theta_p(aq^z)\theta_p(bq^2)\theta_p(a/b)}
{\theta_p(q)\theta_p(aq)\theta_p(bq^{z+1})\theta_p(aq^{z-1}/b)}$. -/
noncomputable def ellipticNumber (a b q p z : ℂ) : ℂ :=
  (TauCeti.qTheta p (q ^ z) * TauCeti.qTheta p (a * q ^ z) *
      TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b)) /
    (TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
      TauCeti.qTheta p (b * q ^ (z + 1)) * TauCeti.qTheta p (a * q ^ (z - 1) / b))

/-- Defining quotient formula for `PaperLib.EllipticHypergeometric.ellipticNumber`. -/
theorem ellipticNumber_def (a b q p z : ℂ) :
    ellipticNumber a b q p z =
      (TauCeti.qTheta p (q ^ z) * TauCeti.qTheta p (a * q ^ z) *
          TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b)) /
        (TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
          TauCeti.qTheta p (b * q ^ (z + 1)) * TauCeti.qTheta p (a * q ^ (z - 1) / b)) := by rfl

/-- The elliptic weight function
$W_{a,b;q,p}(k) = \frac{\theta_p(aq^{2k+1})\theta_p(bq)\theta_p(bq^2)\theta_p(aq^{-1}/b)
\theta_p(a/b)}{\theta_p(aq)\theta_p(bq^{k+1})\theta_p(bq^{k+2})\theta_p(aq^{k-1}/b)
\theta_p(aq^k/b)} q^k$. -/
noncomputable def ellipticWeight (a b q p k : ℂ) : ℂ :=
  ((TauCeti.qTheta p (a * q ^ (2 * k + 1)) * TauCeti.qTheta p (b * q) *
      TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a * q⁻¹ / b) *
      TauCeti.qTheta p (a / b)) /
    (TauCeti.qTheta p (a * q) * TauCeti.qTheta p (b * q ^ (k + 1)) *
      TauCeti.qTheta p (b * q ^ (k + 2)) * TauCeti.qTheta p (a * q ^ (k - 1) / b) *
      TauCeti.qTheta p (a * q ^ k / b))) * q ^ k

/-- Defining formula for `PaperLib.EllipticHypergeometric.ellipticWeight`. -/
theorem ellipticWeight_def (a b q p k : ℂ) :
    ellipticWeight a b q p k =
      ((TauCeti.qTheta p (a * q ^ (2 * k + 1)) * TauCeti.qTheta p (b * q) *
          TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a * q⁻¹ / b) *
          TauCeti.qTheta p (a / b)) /
        (TauCeti.qTheta p (a * q) * TauCeti.qTheta p (b * q ^ (k + 1)) *
          TauCeti.qTheta p (b * q ^ (k + 2)) * TauCeti.qTheta p (a * q ^ (k - 1) / b) *
          TauCeti.qTheta p (a * q ^ k / b))) * q ^ k := by rfl

/-- The elliptic factorial $[m]_{a,b;q,p}! = \prod_{j=1}^m [j]_{a,b;q,p}$. -/
noncomputable def ellipticFactorial (a b q p : ℂ) (m : ℕ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 m, ellipticNumber a b q p (j : ℂ)

/-- Defining finite-product formula for `PaperLib.EllipticHypergeometric.ellipticFactorial`. -/
theorem ellipticFactorial_def (a b q p : ℂ) (m : ℕ) :
    ellipticFactorial a b q p m = ∏ j ∈ Finset.Icc 1 m, ellipticNumber a b q p (j : ℂ) := by rfl

/-- Empty elliptic factorial $[0]_{a,b;q,p}! = 1$. -/
@[simp, grind =]
theorem ellipticFactorial_zero (a b q p : ℂ) : ellipticFactorial a b q p 0 = 1 := by
  simp [ellipticFactorial_def]

/-- Order-$1$ elliptic factorial $[1]_{a,b;q,p}! = [1]_{a,b;q,p}$. -/
theorem ellipticFactorial_one (a b q p : ℂ) :
    ellipticFactorial a b q p 1 = ellipticNumber a b q p 1 := by simp [ellipticFactorial_def]

/-- Rightward recurrence $[m + 1]_{a,b;q,p}! = [m]_{a,b;q,p}! [m + 1]_{a,b;q,p}$. -/
@[grind =]
theorem ellipticFactorial_succ (a b q p : ℂ) (m : ℕ) :
    ellipticFactorial a b q p (m + 1) =
      ellipticFactorial a b q p m * ellipticNumber a b q p ((m : ℂ) + 1) := by
  rw [ellipticFactorial_def, ellipticFactorial_def, Finset.prod_Icc_succ_top (Nat.succ_pos m),
    Nat.cast_add, Nat.cast_one]

/-- The $a,b;q$-number $[z]_{a,b;q}$, obtained from $[z]_{a,b;q,p}$ at nome $p = 0$. -/
noncomputable def abqNumber (a b q z : ℂ) : ℂ :=
  ((1 - q ^ z) * (1 - a * q ^ z) * (1 - b * q ^ 2) * (1 - a / b)) /
    ((1 - q) * (1 - a * q) * (1 - b * q ^ (z + 1)) * (1 - a * q ^ (z - 1) / b))

/-- Defining formula for `PaperLib.EllipticHypergeometric.abqNumber`. -/
theorem abqNumber_def (a b q z : ℂ) :
    abqNumber a b q z =
      ((1 - q ^ z) * (1 - a * q ^ z) * (1 - b * q ^ 2) * (1 - a / b)) /
        ((1 - q) * (1 - a * q) * (1 - b * q ^ (z + 1)) * (1 - a * q ^ (z - 1) / b)) := by rfl

/-- The $a;q$-number $[z]_{a;q} = \frac{(1 - q^z)(1 - a q^z)}{(1 - q)(1 - a q)} q^{1 - z}$. -/
noncomputable def aqNumber (a q z : ℂ) : ℂ :=
  ((1 - q ^ z) * (1 - a * q ^ z)) / ((1 - q) * (1 - a * q)) * q ^ (1 - z)

/-- Defining formula for `PaperLib.EllipticHypergeometric.aqNumber`. -/
theorem aqNumber_def (a q z : ℂ) :
    aqNumber a q z = ((1 - q ^ z) * (1 - a * q ^ z)) / ((1 - q) * (1 - a * q)) * q ^ (1 - z) := by
  rfl

/-- The $(b;q)$-number $[z]_{(b;q)} = \frac{(1 - q^z)(1 - b q^2)}{(1 - q)(1 - b q^{z+1})}$. -/
noncomputable def bqNumber (b q z : ℂ) : ℂ :=
  ((1 - q ^ z) * (1 - b * q ^ 2)) / ((1 - q) * (1 - b * q ^ (z + 1)))

/-- Defining formula for `PaperLib.EllipticHypergeometric.bqNumber`. -/
theorem bqNumber_def (b q z : ℂ) :
    bqNumber b q z = ((1 - q ^ z) * (1 - b * q ^ 2)) / ((1 - q) * (1 - b * q ^ (z + 1))) := by rfl

/-- The $a,b;q$-weight $W_{a,b;q}(k)$, obtained from $W_{a,b;q,p}(k)$ at nome $p = 0$. -/
noncomputable def abqWeight (a b q k : ℂ) : ℂ :=
  (((1 - a * q ^ (2 * k + 1)) * (1 - b * q) * (1 - b * q ^ 2) *
      (1 - a * q⁻¹ / b) * (1 - a / b)) /
    ((1 - a * q) * (1 - b * q ^ (k + 1)) * (1 - b * q ^ (k + 2)) *
      (1 - a * q ^ (k - 1) / b) * (1 - a * q ^ k / b))) * q ^ k

/-- Defining formula for `PaperLib.EllipticHypergeometric.abqWeight`. -/
theorem abqWeight_def (a b q k : ℂ) :
    abqWeight a b q k =
      (((1 - a * q ^ (2 * k + 1)) * (1 - b * q) * (1 - b * q ^ 2) *
          (1 - a * q⁻¹ / b) * (1 - a / b)) /
        ((1 - a * q) * (1 - b * q ^ (k + 1)) * (1 - b * q ^ (k + 2)) *
          (1 - a * q ^ (k - 1) / b) * (1 - a * q ^ k / b))) * q ^ k := by rfl

/-- The $a;q$-weight $W_{a;q}(k) = \frac{1 - a q^{2k+1}}{1 - a q} q^{-k}$. -/
noncomputable def aqWeight (a q k : ℂ) : ℂ :=
  ((1 - a * q ^ (2 * k + 1)) / (1 - a * q)) * q ^ (-k)

/-- Defining formula for `PaperLib.EllipticHypergeometric.aqWeight`. -/
theorem aqWeight_def (a q k : ℂ) :
    aqWeight a q k = ((1 - a * q ^ (2 * k + 1)) / (1 - a * q)) * q ^ (-k) := by rfl

/-- The $(b;q)$-weight
$W_{(b;q)}(k) = \frac{(1 - b q)(1 - b q^2)}{(1 - b q^{k+1})(1 - b q^{k+2})} q^k$. -/
noncomputable def bqWeight (b q k : ℂ) : ℂ :=
  (((1 - b * q) * (1 - b * q ^ 2)) / ((1 - b * q ^ (k + 1)) * (1 - b * q ^ (k + 2)))) * q ^ k

/-- Defining formula for `PaperLib.EllipticHypergeometric.bqWeight`. -/
theorem bqWeight_def (b q k : ℂ) :
    bqWeight b q k =
      (((1 - b * q) * (1 - b * q ^ 2)) / ((1 - b * q ^ (k + 1)) * (1 - b * q ^ (k + 2)))) *
        q ^ k := by rfl

/-- Nome-$0$ specialization of `ellipticNumber` to `abqNumber`. -/
@[simp, grind =]
theorem ellipticNumber_zero_nome (a b q z : ℂ) :
    ellipticNumber a b q 0 z = abqNumber a b q z := by simp [ellipticNumber_def, abqNumber_def]

/-- Nome-$0$ specialization of `ellipticWeight` to `abqWeight`. -/
@[simp, grind =]
theorem ellipticWeight_zero_nome (a b q k : ℂ) :
    ellipticWeight a b q 0 k = abqWeight a b q k := by simp [ellipticWeight_def, abqWeight_def]

/-- Vanishing of `abqNumber` at $z = 0$. -/
@[simp, grind =]
theorem abqNumber_zero (a b q : ℂ) : abqNumber a b q 0 = 0 := by simp [abqNumber_def]

/-- Vanishing of `aqNumber` at $z = 0$. -/
@[simp, grind =]
theorem aqNumber_zero (a q : ℂ) : aqNumber a q 0 = 0 := by simp [aqNumber_def]

/-- Vanishing of `bqNumber` at $z = 0$. -/
@[simp, grind =]
theorem bqNumber_zero (b q : ℂ) : bqNumber b q 0 = 0 := by simp [bqNumber_def]

/-- Specialization `abqNumber 0 b q z = bqNumber b q z`. -/
@[simp, grind =]
theorem abqNumber_zero_left (b q z : ℂ) : abqNumber 0 b q z = bqNumber b q z := by
  simp [abqNumber_def, bqNumber_def]

/-- Specialization `abqWeight 0 b q k = bqWeight b q k`. -/
@[simp, grind =]
theorem abqWeight_zero_left (b q k : ℂ) : abqWeight 0 b q k = bqWeight b q k := by
  simp [abqWeight_def, bqWeight_def]

end Definitions

/-! ### Complex power and rational cancellation helpers -/

section Helpers

private theorem cpow_ne_zero {q : ℂ} (hq : q ≠ 0) (z : ℂ) : q ^ z ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl hq)

private theorem cpow_one_mul_eq {q : ℂ} (hq : q ≠ 0) {u w : ℂ} (h : 1 + u = w) :
    q * q ^ u = q ^ w := by
  rw [← h, Complex.cpow_add 1 u hq, Complex.cpow_one]

private theorem mul_cpow_eq {a q : ℂ} (hq : q ≠ 0) {u v w : ℂ} (h : u + v = w) :
    a * q ^ u * q ^ v = a * q ^ w := by
  rw [mul_assoc, ← Complex.cpow_add u v hq, h]

private theorem mul_cpow_one_eq {a q : ℂ} (hq : q ≠ 0) {u w : ℂ} (h : u + 1 = w) :
    a * q ^ u * q = a * q ^ w := by
  rw [mul_assoc, ← h, Complex.cpow_add u 1 hq, Complex.cpow_one]

private theorem mul_cpow_two_eq {a q : ℂ} (hq : q ≠ 0) {u w : ℂ} (h : u + 2 = w) :
    a * q ^ u * q ^ 2 = a * q ^ w := by
  rw [mul_assoc, ← h, Complex.cpow_add u 2 hq, Complex.cpow_two]

private theorem mul_cpow_div_cpow {a b q : ℂ} (hq : q ≠ 0) {u v w : ℂ} (h : u - v = w) :
    a * q ^ u / (b * q ^ v) = a * q ^ w / b := by
  have hqu : q ^ u = q ^ w * q ^ v := by rw [← Complex.cpow_add w v hq, ← h, sub_add_cancel]
  rw [hqu, ← mul_assoc, mul_div_mul_right _ _ (cpow_ne_zero hq v)]

private theorem mul_cpow_mul_div_cpow {a b q : ℂ} (hq : q ≠ 0) {u t v w : ℂ}
    (h : u + t - v = w) : a * q ^ u * q ^ t / (b * q ^ v) = a * q ^ w / b := by
  rw [mul_cpow_eq hq rfl, mul_cpow_div_cpow hq h]

private theorem mul_cpow_inv_div_cpow {a b q : ℂ} (hq : q ≠ 0) {u v w : ℂ}
    (h : u - 1 - v = w) : a * q ^ u * q⁻¹ / (b * q ^ v) = a * q ^ w / b := by
  rw [← Complex.cpow_neg_one, mul_cpow_eq hq rfl,
    mul_cpow_div_cpow hq (show u + -1 - v = w by rw [← h]; ring)]

private theorem frac_eq_add_frac {n1 n2 n3 P d D1 D2 C : ℂ} (h1 : D1 ≠ 0) (h2 : D2 ≠ 0)
    (hC : C ≠ 0) (hadd : n1 * D1 = n2 * D2 + n3) :
    (P * n1) / (d * D2) = (P * n2) / (d * D1) + (P * n3 * C) / (d * D1 * D2 * C) := by
  rw [mul_div_mul_right _ _ hC, ← mul_div_mul_right (P * n1) (d * D2) h1,
    ← mul_div_mul_right (P * n2) (d * D1) h2,
    show d * D2 * D1 = d * D1 * D2 by ring, ← add_div,
    show P * n1 * D1 = P * (n1 * D1) by ring,
    show P * n2 * D2 + P * n3 = P * (n2 * D2 + n3) by ring, hadd]

private theorem quad_frac_sub_frac {t1 t2 t3 P D C : ℂ} (hC : C ≠ 0) (hsub : t1 - t2 = t3) :
    (P * t1) / D - (P * t2) / D = (P * t3 * C) / (D * C) := by
  rw [mul_div_mul_right _ _ hC, ← sub_div, ← mul_sub, hsub]

private theorem mul_div_mul_frac (A B c D E f : ℂ) :
    ((A / B) * c) * ((D / E) * f) = (A * D * (c * f)) / (B * E) := by
  rw [show ((A / B) * c) * ((D / E) * f) = (A / B) * (D / E) * (c * f) by ring,
    div_mul_div_comm, div_mul_eq_mul_div]

private theorem mul_div_mul_frac3 (A B c D E f G H k : ℂ) :
    ((A / B) * c) * ((D / E) * f) * ((G / H) * k) =
      (A * D * G * (c * f * k)) / (B * E * H) := by
  rw [mul_div_mul_frac,
    show (A * D * (c * f)) / (B * E) * ((G / H) * k) =
      ((A * D) / (B * E)) * (G / H) * (c * f * k) by ring,
    div_mul_div_comm, div_mul_eq_mul_div]

end Helpers

/-! ### Boundary values and cocycle / algebraic laws -/

section CocycleLaws

/-- Unconditional vanishing of the elliptic number at $z = 0$: $[0]_{a,b;q,p} = 0$. -/
@[simp, grind =]
theorem ellipticNumber_zero (a b q p : ℂ) : ellipticNumber a b q p 0 = 0 := by
  simp [ellipticNumber_def]

/-- Unit normalization $[1]_{a,b;q,p} = 1$ for nonvanishing denominator. -/
theorem ellipticNumber_one {a b q p : ℂ}
    (hden : TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
        TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b) ≠ 0) :
    ellipticNumber a b q p 1 = 1 := by
  rw [ellipticNumber_def, Complex.cpow_one, show (1 : ℂ) + 1 = 2 by norm_num,
    Complex.cpow_two, sub_self, Complex.cpow_zero, mul_one]
  exact div_self hden

/-- Order-$1$ elliptic factorial evaluates to `1` under the hypotheses of `ellipticNumber_one`. -/
theorem ellipticFactorial_one_eq_one {a b q p : ℂ}
    (hden : TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
        TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b) ≠ 0) :
    ellipticFactorial a b q p 1 = 1 := by
  rw [ellipticFactorial_one, ellipticNumber_one hden]

/-- Unit normalization $W_{a,b;q,p}(0) = 1$ for nonvanishing denominator. -/
theorem ellipticWeight_zero {a b q p : ℂ}
    (hden : TauCeti.qTheta p (a * q) * TauCeti.qTheta p (b * q) *
        TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a * q⁻¹ / b) *
        TauCeti.qTheta p (a / b) ≠ 0) :
    ellipticWeight a b q p 0 = 1 := by
  rw [ellipticWeight_def, mul_zero, zero_add, zero_add, zero_sub, Complex.cpow_one,
    Complex.cpow_two, Complex.cpow_neg_one, Complex.cpow_zero, mul_one, mul_one, div_self hden]

/-- Cocycle addition law for the elliptic weight: for $q \ne 0$ and nonzero cancelled intermediate
theta factors, $W_{a,b;q,p}(k + l) = W_{a,b;q,p}(k) W_{aq^{2k}, bq^k; q, p}(l)$. -/
theorem ellipticWeight_add {a b q p : ℂ} (hq : q ≠ 0) (k l : ℂ)
    (h1 : TauCeti.qTheta p (a * q ^ (2 * k + 1)) ≠ 0)
    (h2 : TauCeti.qTheta p (b * q ^ (k + 1)) ≠ 0)
    (h3 : TauCeti.qTheta p (b * q ^ (k + 2)) ≠ 0)
    (h4 : TauCeti.qTheta p (a * q ^ (k - 1) / b) ≠ 0)
    (h5 : TauCeti.qTheta p (a * q ^ k / b) ≠ 0) :
    ellipticWeight a b q p (k + l) =
      ellipticWeight a b q p k * ellipticWeight (a * q ^ (2 * k)) (b * q ^ k) q p l := by
  have hC : TauCeti.qTheta p (a * q ^ (2 * k + 1)) * TauCeti.qTheta p (b * q ^ (k + 1)) *
      TauCeti.qTheta p (b * q ^ (k + 2)) * TauCeti.qTheta p (a * q ^ (k - 1) / b) *
      TauCeti.qTheta p (a * q ^ k / b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5
  rw [ellipticWeight_def, ellipticWeight_def, ellipticWeight_def,
    mul_cpow_eq hq (by ring : 2 * k + (2 * l + 1) = 2 * (k + l) + 1),
    mul_cpow_one_eq hq rfl, mul_cpow_two_eq hq rfl,
    mul_cpow_inv_div_cpow hq (by ring : 2 * k - 1 - k = k - 1),
    mul_cpow_div_cpow hq (by ring : 2 * k - k = k), mul_cpow_one_eq hq rfl,
    mul_cpow_eq hq (by ring : k + (l + 1) = k + l + 1),
    mul_cpow_eq hq (by ring : k + (l + 2) = k + l + 2),
    mul_cpow_mul_div_cpow hq (by ring : 2 * k + (l - 1) - k = k + l - 1),
    mul_cpow_mul_div_cpow hq (by ring : 2 * k + l - k = k + l), Complex.cpow_add k l hq,
    ← mul_div_mul_right _ _ hC, mul_assoc _ (q ^ k), mul_left_comm (q ^ k) _ (q ^ l),
    ← mul_assoc _ _ (q ^ k * q ^ l), div_mul_div_comm]
  congr 2 <;> ring

/-- Cocycle inversion law for the elliptic weight: for $q \ne 0$,
$W_{a,b;q,p}(-k) = W_{aq^{-2k}, bq^{-k}; q, p}(k)^{-1}$. -/
theorem ellipticWeight_neg {a b q p : ℂ} (hq : q ≠ 0) (k : ℂ) :
    ellipticWeight a b q p (-k) =
      (ellipticWeight (a * q ^ (-2 * k)) (b * q ^ (-k)) q p k)⁻¹ := by
  rw [ellipticWeight_def, ellipticWeight_def,
    mul_cpow_eq hq (by ring : -2 * k + (2 * k + 1) = 1), Complex.cpow_one,
    mul_cpow_one_eq hq rfl, mul_cpow_two_eq hq rfl,
    mul_cpow_inv_div_cpow hq (by ring : -2 * k - 1 - -k = -k - 1),
    mul_cpow_div_cpow hq (by ring : -2 * k - -k = -k),
    mul_cpow_one_eq hq (by ring : -2 * k + 1 = 2 * -k + 1),
    mul_cpow_eq hq (by ring : -k + (k + 1) = 1), Complex.cpow_one,
    mul_cpow_eq hq (by ring : -k + (k + 2) = 2), Complex.cpow_two,
    mul_cpow_mul_div_cpow hq (by ring : -2 * k + (k - 1) - -k = -1), Complex.cpow_neg_one,
    mul_cpow_mul_div_cpow hq (by ring : -2 * k + k - -k = 0), Complex.cpow_zero, mul_one,
    mul_inv, inv_div, ← Complex.cpow_neg]

/-- Negation symmetry of the elliptic number (weight-product form): for $q \ne 0$ and nonzero
cancelled theta factors,
$[-x]_{a,b;q,p} = -W_{a,b;q,p}(-x) [x]_{aq^{-2x}, bq^{-x}; q, p}$. -/
theorem ellipticNumber_neg {a b q p : ℂ} (hq : q ≠ 0) (x : ℂ)
    (h1 : TauCeti.qTheta p (a * q ^ (-2 * x + 1)) ≠ 0)
    (h2 : TauCeti.qTheta p (b * q) ≠ 0)
    (h3 : TauCeti.qTheta p (b * q ^ (-x + 2)) ≠ 0)
    (h4 : TauCeti.qTheta p (a * q⁻¹ / b) ≠ 0)
    (h5 : TauCeti.qTheta p (a * q ^ (-x) / b) ≠ 0) :
    ellipticNumber a b q p (-x) =
      -ellipticWeight a b q p (-x) * ellipticNumber (a * q ^ (-2 * x)) (b * q ^ (-x)) q p x := by
  have htheta : TauCeti.qTheta p (q ^ (-x)) = -q ^ (-x) * TauCeti.qTheta p (q ^ x) := by
    rw [Complex.cpow_neg, theta_inv p (cpow_ne_zero hq x)]
  have hC : TauCeti.qTheta p (a * q ^ (-2 * x + 1)) * TauCeti.qTheta p (b * q) *
      TauCeti.qTheta p (b * q ^ (-x + 2)) * TauCeti.qTheta p (a * q⁻¹ / b) *
      TauCeti.qTheta p (a * q ^ (-x) / b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5
  rw [ellipticNumber_def, htheta, ellipticWeight_def, ellipticNumber_def,
    mul_cpow_eq hq (by ring : -2 * x + x = -x), mul_cpow_two_eq hq rfl,
    mul_cpow_div_cpow hq (by ring : -2 * x - -x = -x), mul_cpow_one_eq hq rfl,
    mul_cpow_eq hq (by ring : -x + (x + 1) = 1), Complex.cpow_one,
    mul_cpow_mul_div_cpow hq (by ring : -2 * x + (x - 1) - -x = -1), Complex.cpow_neg_one,
    show 2 * -x + 1 = -2 * x + 1 by ring,
    show (-x : ℂ) + 1 = -x + 1 by rfl, show (-x : ℂ) - 1 = -x - 1 by rfl,
    ← mul_div_mul_right _ _ hC]
  simp only [neg_mul, neg_div]
  congr 1
  rw [div_mul_eq_mul_div, div_mul_div_comm]
  congr 1 <;> ring

/-- Negation symmetry of the elliptic number (inverse-weight form): for $q \ne 0$ and nonzero
cancelled theta factors,
$[-x]_{a,b;q,p} = -W_{aq^{-2x}, bq^{-x}; q, p}(x)^{-1} [x]_{aq^{-2x}, bq^{-x}; q, p}$. -/
theorem ellipticNumber_neg_eq_inv_mul {a b q p : ℂ} (hq : q ≠ 0) (x : ℂ)
    (h1 : TauCeti.qTheta p (a * q ^ (-2 * x + 1)) ≠ 0)
    (h2 : TauCeti.qTheta p (b * q) ≠ 0)
    (h3 : TauCeti.qTheta p (b * q ^ (-x + 2)) ≠ 0)
    (h4 : TauCeti.qTheta p (a * q⁻¹ / b) ≠ 0)
    (h5 : TauCeti.qTheta p (a * q ^ (-x) / b) ≠ 0) :
    ellipticNumber a b q p (-x) =
      -(ellipticWeight (a * q ^ (-2 * x)) (b * q ^ (-x)) q p x)⁻¹ *
        ellipticNumber (a * q ^ (-2 * x)) (b * q ^ (-x)) q p x := by
  rw [← ellipticWeight_neg hq x, ellipticNumber_neg hq x h1 h2 h3 h4 h5]

private theorem ellipticNumber_mul_core {a b q p x y : ℂ} (hq : q ≠ 0)
    (hy0 : (q ^ x) ^ y = q ^ (x * y)) (hy1 : (q ^ x) ^ (y + 1) = q ^ (x * y + x))
    (hy2 : (q ^ x) ^ (y - 1) = q ^ (x * y - x))
    (hx1 : TauCeti.qTheta p (q ^ x) ≠ 0) (hx2 : TauCeti.qTheta p (a * q ^ x) ≠ 0)
    (hx3 : TauCeti.qTheta p (b * q ^ (x + 1)) ≠ 0)
    (hx4 : TauCeti.qTheta p (a * q ^ (x - 1) / b) ≠ 0) :
    ellipticNumber a b q p (x * y) =
      ellipticNumber a b q p x * ellipticNumber a (b * q ^ (1 - x)) (q ^ x) p y := by
  have e2 : (q ^ x) ^ (2 : ℕ) = q ^ (2 * x) := by rw [← Complex.cpow_nat_mul]; push_cast; ring_nf
  have e3 : b * q ^ (1 - x) * (q ^ x) ^ 2 = b * q ^ (x + 1) := by
    rw [e2, mul_cpow_eq hq (by ring : 1 - x + 2 * x = x + 1)]
  have e4 : a / (b * q ^ (1 - x)) = a * q ^ (x - 1) / b := by
    rw [div_mul_eq_div_div_swap, div_eq_mul_inv a (q ^ (1 - x)), ← Complex.cpow_neg, neg_sub]
  have e5 : b * q ^ (1 - x) * (q ^ x) ^ (y + 1) = b * q ^ (x * y + 1) := by
    rw [hy1, mul_cpow_eq hq (by ring : 1 - x + (x * y + x) = x * y + 1)]
  have e6 : a * (q ^ x) ^ (y - 1) / (b * q ^ (1 - x)) = a * q ^ (x * y - 1) / b := by
    rw [hy2, mul_cpow_div_cpow hq (by ring : x * y - x - (1 - x) = x * y - 1)]
  have hC : TauCeti.qTheta p (q ^ x) * TauCeti.qTheta p (a * q ^ x) *
      TauCeti.qTheta p (b * q ^ (x + 1)) * TauCeti.qTheta p (a * q ^ (x - 1) / b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hx1 hx2) hx3) hx4
  rw [ellipticNumber_def, ellipticNumber_def, ellipticNumber_def, hy0, e3, e4, e5, e6,
    ← mul_div_mul_right _ _ hC, div_mul_div_comm]
  congr 1 <;> ring

/-- Multiplicative composition law for integer multipliers (no branch-cut restriction needed): for
$q \ne 0$, $x \in \mathbb{C}$, $y \in \mathbb{Z}$, and nonzero cancelled intermediate theta factors,
$[x y]_{a,b;q,p} = [x]_{a,b;q,p} [y]_{a, b q^{1 - x}; q^x, p}$. -/
theorem ellipticNumber_mul_int {a b q p : ℂ} (hq : q ≠ 0) (x : ℂ) (y : ℤ)
    (hx1 : TauCeti.qTheta p (q ^ x) ≠ 0) (hx2 : TauCeti.qTheta p (a * q ^ x) ≠ 0)
    (hx3 : TauCeti.qTheta p (b * q ^ (x + 1)) ≠ 0)
    (hx4 : TauCeti.qTheta p (a * q ^ (x - 1) / b) ≠ 0) :
    ellipticNumber a b q p (x * y) =
      ellipticNumber a b q p x * ellipticNumber a (b * q ^ (1 - x)) (q ^ x) p y := by
  refine ellipticNumber_mul_core hq ?_ ?_ ?_ hx1 hx2 hx3 hx4
  · rw [Complex.cpow_intCast, ← Complex.cpow_mul_int]
  · rw [show (y : ℂ) + 1 = ((y + 1 : ℤ) : ℂ) by push_cast; rfl, Complex.cpow_intCast,
      ← Complex.cpow_mul_int]
    congr 1; push_cast; ring
  · rw [show (y : ℂ) - 1 = ((y - 1 : ℤ) : ℂ) by push_cast; rfl, Complex.cpow_intCast,
      ← Complex.cpow_mul_int]
    congr 1; push_cast; ring

/-- Multiplicative composition law for complex multipliers under the principal branch condition
$-\pi < \mathrm{Im}(x \log q) \le \pi$:
$[x y]_{a,b;q,p} = [x]_{a,b;q,p} [y]_{a, b q^{1 - x}; q^x, p}$. -/
theorem ellipticNumber_mul {a b q p : ℂ} (hq : q ≠ 0) {x : ℂ}
    (h1 : -Real.pi < (Complex.log q * x).im) (h2 : (Complex.log q * x).im ≤ Real.pi)
    (y : ℂ)
    (hx1 : TauCeti.qTheta p (q ^ x) ≠ 0) (hx2 : TauCeti.qTheta p (a * q ^ x) ≠ 0)
    (hx3 : TauCeti.qTheta p (b * q ^ (x + 1)) ≠ 0)
    (hx4 : TauCeti.qTheta p (a * q ^ (x - 1) / b) ≠ 0) :
    ellipticNumber a b q p (x * y) =
      ellipticNumber a b q p x * ellipticNumber a (b * q ^ (1 - x)) (q ^ x) p y := by
  have hqx : q ^ x ≠ 0 := cpow_ne_zero hq x
  have hy0 : (q ^ x) ^ y = q ^ (x * y) := (Complex.cpow_mul y h1 h2).symm
  refine ellipticNumber_mul_core hq hy0 ?_ ?_ hx1 hx2 hx3 hx4
  · rw [Complex.cpow_add y 1 hqx, Complex.cpow_one, hy0, ← Complex.cpow_add _ _ hq]
  · rw [Complex.cpow_sub y 1 hqx, Complex.cpow_one, hy0, ← Complex.cpow_sub _ _ hq]

end CocycleLaws

/-! ### Weierstrass-based fundamental addition identities -/

section WeierstrassIdentities

/-- **Fundamental addition recurrence for elliptic numbers**: for $\lVert p \rVert < 1$, nonzero
$a, b, q \in \mathbb{C}$, and nonzero cancelled denominator factors,
$[x + y]_{a,b;q,p} = [x]_{a,b;q,p} + W_{a,b;q,p}(x) [y]_{a q^{2x}, b q^x; q, p}$. -/
theorem ellipticNumber_add {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    (x y : ℂ)
    (h1 : TauCeti.qTheta p (b * q ^ (x + 1)) ≠ 0)
    (h2 : TauCeti.qTheta p (a * q ^ (x - 1) / b) ≠ 0)
    (h3 : TauCeti.qTheta p (b * q ^ (x + y + 1)) ≠ 0)
    (h4 : TauCeti.qTheta p (a * q ^ (x + y - 1) / b) ≠ 0)
    (h5 : TauCeti.qTheta p (a * q ^ (2 * x + 1)) ≠ 0)
    (h6 : TauCeti.qTheta p (b * q ^ (x + 2)) ≠ 0)
    (h7 : TauCeti.qTheta p (a * q ^ x / b) ≠ 0) :
    ellipticNumber a b q p (x + y) =
      ellipticNumber a b q p x +
        ellipticWeight a b q p x * ellipticNumber (a * q ^ (2 * x)) (b * q ^ x) q p y := by
  have hW := weierstrass_theta_addition_five hp ha (cpow_ne_zero hq (x + y)) one_ne_zero
    (cpow_ne_zero hq x) (inv_ne_zero (mul_ne_zero hb hq))
  have s3 : a * q ^ x * (b * q)⁻¹ = a * q ^ (x - 1) / b := by
    rw [mul_inv, Complex.cpow_sub x 1 hq, Complex.cpow_one]; ring
  have s4 : q ^ x / (b * q)⁻¹ = b * q ^ (x + 1) := by
    rw [div_inv_eq_mul, Complex.cpow_add x 1 hq, Complex.cpow_one]; ring
  have s5 : a * q ^ (x + y) * (b * q)⁻¹ = a * q ^ (x + y - 1) / b := by
    rw [mul_inv, Complex.cpow_sub (x + y) 1 hq, Complex.cpow_one]; ring
  have s6 : q ^ (x + y) / (b * q)⁻¹ = b * q ^ (x + y + 1) := by
    rw [div_inv_eq_mul, Complex.cpow_add (x + y) 1 hq, Complex.cpow_one]; ring
  have s10 : a * (b * q)⁻¹ = a * q⁻¹ / b := by rw [mul_inv]; ring
  have s13 : q ^ (x + y) / q ^ x = q ^ y := by rw [← Complex.cpow_sub _ _ hq]; congr 1; ring
  rw [mul_one, div_one, s3, s4, s5, s6, mul_one, div_one, s10, div_inv_eq_mul, one_mul,
    mul_cpow_eq hq (by ring : x + y + x = 2 * x + y), s13] at hW
  rw [ellipticNumber_def, ellipticNumber_def, ellipticWeight_def, ellipticNumber_def,
    mul_cpow_eq hq rfl, mul_cpow_two_eq hq rfl,
    mul_cpow_div_cpow hq (by ring : 2 * x - x = x), mul_cpow_one_eq hq rfl,
    mul_cpow_eq hq (by ring : x + (y + 1) = x + y + 1),
    mul_cpow_mul_div_cpow hq (by ring : 2 * x + (y - 1) - x = x + y - 1)]
  have hadd :
      (TauCeti.qTheta p (q ^ (x + y)) * TauCeti.qTheta p (a * q ^ (x + y))) *
          (TauCeti.qTheta p (b * q ^ (x + 1)) * TauCeti.qTheta p (a * q ^ (x - 1) / b)) =
        (TauCeti.qTheta p (q ^ x) * TauCeti.qTheta p (a * q ^ x)) *
            (TauCeti.qTheta p (b * q ^ (x + y + 1)) * TauCeti.qTheta p (a * q ^ (x + y - 1) / b)) +
          q ^ x * (TauCeti.qTheta p (b * q) * TauCeti.qTheta p (a * q⁻¹ / b) *
            TauCeti.qTheta p (q ^ y) * TauCeti.qTheta p (a * q ^ (2 * x + y))) := by
    linear_combination hW
  have hfrac := frac_eq_add_frac
    (P := TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b))
    (d := TauCeti.qTheta p q * TauCeti.qTheta p (a * q))
    (C := TauCeti.qTheta p (a * q ^ (2 * x + 1)) * TauCeti.qTheta p (b * q ^ (x + 2)) *
      TauCeti.qTheta p (a * q ^ x / b))
    (mul_ne_zero h1 h2) (mul_ne_zero h3 h4) (mul_ne_zero (mul_ne_zero h5 h6) h7) hadd
  rw [div_mul_eq_mul_div, div_mul_div_comm]
  refine Eq.trans ?_ (hfrac.trans ?_)
  · congr 1 <;> ring
  · congr 1
    · congr 1 <;> ring
    · congr 1 <;> ring

/-- **Elliptic geometric sum**: for $\lVert p \rVert < 1$, nonzero $a, b, q \in \mathbb{C}$,
$\theta_p(q) \ne 0$, and nonvanishing weight denominators for all $k < n$,
$\sum_{k=0}^{n-1} W_{a,b;q,p}(k) = [n]_{a,b;q,p}$. -/
theorem sum_ellipticWeight_eq_ellipticNumber {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0)
    (hb : b ≠ 0) (hq : q ≠ 0) (hqθ : TauCeti.qTheta p q ≠ 0) (n : ℕ)
    (hk : ∀ k < n,
      TauCeti.qTheta p (a * q ^ (2 * (k : ℂ) + 1)) ≠ 0 ∧
      TauCeti.qTheta p (b * q ^ ((k : ℂ) + 1)) ≠ 0 ∧
      TauCeti.qTheta p (b * q ^ ((k : ℂ) + 2)) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ ((k : ℂ) - 1) / b) ≠ 0 ∧
      TauCeti.qTheta p (a * q ^ (k : ℂ) / b) ≠ 0) :
    ∑ k ∈ Finset.range n, ellipticWeight a b q p (k : ℂ) = ellipticNumber a b q p (n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk' := fun k hkn ↦ hk k (Nat.lt_succ_of_lt hkn)
    obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hk n (Nat.lt_succ_self n)
    have hone : ellipticNumber (a * q ^ (2 * (n : ℂ))) (b * q ^ (n : ℂ)) q p 1 = 1 := by
      refine ellipticNumber_one ?_
      rw [mul_cpow_one_eq hq rfl, mul_cpow_two_eq hq rfl,
        mul_cpow_div_cpow hq (by ring : 2 * (n : ℂ) - (n : ℂ) = (n : ℂ))]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hqθ hn1) hn3) hn5
    have hadd := ellipticNumber_add hp ha hb hq (n : ℂ) 1
      hn2 hn4 (by simpa only [add_assoc, one_add_one_eq_two] using hn3)
      (by simpa only [add_sub_cancel_right] using hn5) hn1 hn3 hn5
    rw [Finset.sum_range_succ, ih hk', Nat.cast_succ, hadd, hone, mul_one]

/-- **Quadratic difference relation** for elliptic numbers: for $\lVert p \rVert < 1$, nonzero
$a, q \in \mathbb{C}$, $b, r, x, y \in \mathbb{C}$, and nonzero cancelled intermediate theta
factors,
$[x]_{a,b;q,p} [y]_{a q^{2s}, b q^s; q, p} - [x + r]_{a,b;q,p} [y - r]_{a q^{2s}, b q^s; q, p} =
[s]_{a,b;q,p} [r]_{a q^{2x}, b q^x; q, p} W_{a q^{2s}, b q^s; q, p}(y - r)$
where $s = r + x - y$. -/
theorem ellipticNumber_quad_rel {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0)
    (hq : q ≠ 0) (r x y : ℂ)
    (h1 : TauCeti.qTheta p (b * q ^ (r + x - y + 1)) ≠ 0)
    (h2 : TauCeti.qTheta p (a * q ^ (r + x - y - 1) / b) ≠ 0)
    (h3 : TauCeti.qTheta p (a * q ^ (2 * x + 1)) ≠ 0)
    (h4 : TauCeti.qTheta p (b * q ^ (x + 2)) ≠ 0)
    (h5 : TauCeti.qTheta p (a * q ^ x / b) ≠ 0) :
    ellipticNumber a b q p x *
        ellipticNumber (a * q ^ (2 * r + 2 * x - 2 * y)) (b * q ^ (r + x - y)) q p y -
      ellipticNumber a b q p (x + r) *
        ellipticNumber (a * q ^ (2 * r + 2 * x - 2 * y)) (b * q ^ (r + x - y)) q p (y - r) =
      ellipticNumber a b q p (r + x - y) *
        ellipticNumber (a * q ^ (2 * x)) (b * q ^ x) q p r *
        ellipticWeight (a * q ^ (2 * r + 2 * x - 2 * y)) (b * q ^ (r + x - y)) q p (y - r) := by
  set s : ℂ := r + x - y
  have hqs : q ^ s ≠ 0 := cpow_ne_zero hq s
  have hqr : q ^ r ≠ 0 := cpow_ne_zero hq r
  have hW := weierstrass_theta_addition_five hp ha (cpow_ne_zero hq x) one_ne_zero
    (cpow_ne_zero hq (r + x)) hqs
  have w4 : q ^ (r + x) / q ^ s = q ^ y := by
    rw [← Complex.cpow_sub _ _ hq]; congr 1; simp only [s]; ring
  have w6 : q ^ x / q ^ s = q ^ (y - r) := by
    rw [← Complex.cpow_sub _ _ hq]; congr 1; simp only [s]; ring
  have w12 : q ^ x / q ^ (x + r) = (q ^ r)⁻¹ := by
    rw [← Complex.cpow_sub _ _ hq, ← Complex.cpow_neg]; congr 1; ring
  rw [mul_one, div_one, mul_cpow_eq hq (by simp only [s]; ring : r + x + s = 2 * s + y), w4,
    mul_cpow_eq hq (by simp only [s]; ring : x + s = 2 * s + (y - r)), w6,
    mul_one, div_one, show r + x = x + r by ring, one_div,
    mul_cpow_eq hq (by ring : x + (x + r) = 2 * x + r), w12,
    theta_inv p hqs, theta_inv p hqr] at hW
  have hqpow : q ^ (x + r) * (q ^ s)⁻¹ * (q ^ r)⁻¹ = q ^ (y - r) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hq,
      ← Complex.cpow_add _ _ hq]
    congr 1; simp only [s]; ring
  have hcore :
      TauCeti.qTheta p (q ^ x) * TauCeti.qTheta p (a * q ^ x) *
          TauCeti.qTheta p (q ^ y) * TauCeti.qTheta p (a * q ^ (2 * s + y)) -
        TauCeti.qTheta p (q ^ (x + r)) * TauCeti.qTheta p (a * q ^ (x + r)) *
          TauCeti.qTheta p (q ^ (y - r)) * TauCeti.qTheta p (a * q ^ (2 * s + (y - r))) =
        q ^ (y - r) * (TauCeti.qTheta p (q ^ s) * TauCeti.qTheta p (a * q ^ s) *
          TauCeti.qTheta p (q ^ r) * TauCeti.qTheta p (a * q ^ (2 * x + r))) := by
    linear_combination hW + TauCeti.qTheta p (a * q ^ s) * TauCeti.qTheta p (q ^ s) *
      TauCeti.qTheta p (a * q ^ (2 * x + r)) * TauCeti.qTheta p (q ^ r) * hqpow
  rw [show 2 * r + 2 * x - 2 * y = 2 * s by simp only [s]; ring,
    ellipticNumber_def, ellipticNumber_def, ellipticNumber_def, ellipticNumber_def,
    ellipticNumber_def, ellipticNumber_def, ellipticWeight_def,
    mul_cpow_eq hq rfl, mul_cpow_two_eq hq rfl,
    mul_cpow_div_cpow hq (by ring : 2 * s - s = s), mul_cpow_one_eq hq rfl,
    mul_cpow_eq hq (by simp only [s]; ring : s + (y + 1) = x + r + 1),
    mul_cpow_mul_div_cpow hq (by simp only [s]; ring : 2 * s + (y - 1) - s = x + r - 1),
    mul_cpow_mul_div_cpow hq (by simp only [s]; ring : 2 * s + (y - r) - s = x),
    mul_cpow_eq hq rfl,
    mul_cpow_eq hq (by simp only [s]; ring : s + (y - r + 1) = x + 1),
    mul_cpow_mul_div_cpow hq (by simp only [s]; ring : 2 * s + (y - r - 1) - s = x - 1),
    mul_cpow_eq hq rfl, mul_cpow_two_eq hq rfl,
    mul_cpow_div_cpow hq (by ring : 2 * x - x = x), mul_cpow_one_eq hq rfl,
    mul_cpow_eq hq (by ring : x + (r + 1) = x + r + 1),
    mul_cpow_mul_div_cpow hq (by ring : 2 * x + (r - 1) - x = x + r - 1),
    mul_cpow_eq hq (by simp only [s]; ring : 2 * s + (2 * (y - r) + 1) = 2 * x + 1),
    mul_cpow_one_eq hq rfl,
    mul_cpow_inv_div_cpow hq (by ring : 2 * s - 1 - s = s - 1),
    mul_cpow_eq hq (by simp only [s]; ring : s + (y - r + 2) = x + 2)]
  have hq := quad_frac_sub_frac
    (P := TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b) *
      TauCeti.qTheta p (b * q ^ (s + 2)) * TauCeti.qTheta p (a * q ^ s / b))
    (D := TauCeti.qTheta p q ^ 2 * TauCeti.qTheta p (a * q) *
      TauCeti.qTheta p (a * q ^ (2 * s + 1)) * TauCeti.qTheta p (b * q ^ (x + 1)) *
      TauCeti.qTheta p (a * q ^ (x - 1) / b) * TauCeti.qTheta p (b * q ^ (x + r + 1)) *
      TauCeti.qTheta p (a * q ^ (x + r - 1) / b))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5) hcore
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div _ _ (q ^ (y - r)),
    div_mul_div_comm]
  refine Eq.trans ?_ (hq.trans ?_)
  · congr 1
    · congr 1 <;> ring
    · congr 1 <;> ring
  · ring

end WeierstrassIdentities

/-! ### Basic ($p = 0$) algebraic identities -/

section BasicIdentities

/-- Addition recurrence for `bqNumber`:
$[x + y]_{(b;q)} = [x]_{(b;q)} + W_{(b;q)}(x) [y]_{(b q^x; q)}$. -/
theorem bqNumber_add {b q : ℂ} (hq : q ≠ 0) (x y : ℂ)
    (h1 : 1 - b * q ^ (x + 1) ≠ 0) (h2 : 1 - b * q ^ (x + 2) ≠ 0)
    (h3 : 1 - b * q ^ (x + y + 1) ≠ 0) :
    bqNumber b q (x + y) =
      bqNumber b q x + bqWeight b q x * bqNumber (b * q ^ x) q y := by
  rw [bqNumber_def, bqNumber_def, bqWeight_def, bqNumber_def,
    mul_cpow_two_eq hq rfl, mul_cpow_eq hq (by ring : x + (y + 1) = x + y + 1)]
  by_cases hq1 : 1 - q = 0
  · simp [hq1]
  have hqxy : q ^ (x + y) = q ^ x * q ^ y := Complex.cpow_add x y hq
  have hqx1 : q ^ (x + 1) = q ^ x * q := by rw [Complex.cpow_add x 1 hq, Complex.cpow_one]
  have hqxy1 : q ^ (x + y + 1) = q ^ x * q ^ y * q := by
    rw [Complex.cpow_add (x + y) 1 hq, Complex.cpow_one, hqxy]
  field_simp [hq1, h1, h2, h3]
  rw [hqxy, hqx1, hqxy1]; ring

/-- Addition recurrence for `abqNumber`. -/
theorem abqNumber_add {a b q : ℂ} (hb : b ≠ 0) (hq : q ≠ 0) (x y : ℂ)
    (h1 : 1 - b * q ^ (x + 1) ≠ 0) (h2 : 1 - a * q ^ (x - 1) / b ≠ 0)
    (h3 : 1 - b * q ^ (x + y + 1) ≠ 0) (h4 : 1 - a * q ^ (x + y - 1) / b ≠ 0)
    (h5 : 1 - a * q ^ (2 * x + 1) ≠ 0) (h6 : 1 - b * q ^ (x + 2) ≠ 0)
    (h7 : 1 - a * q ^ x / b ≠ 0) :
    abqNumber a b q (x + y) =
      abqNumber a b q x +
        abqWeight a b q x * abqNumber (a * q ^ (2 * x)) (b * q ^ x) q y := by
  by_cases ha : a = 0
  · subst ha; simpa using bqNumber_add hq x y h1 h6 h3
  · simp only [← ellipticNumber_zero_nome, ← ellipticWeight_zero_nome]
    refine ellipticNumber_add (by norm_num) ha hb hq x y ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simpa [theta_zero_left]

/-- Addition recurrence for `aqNumber`:
$[x + y]_{a;q} = [x]_{a;q} + W_{a;q}(x) [y]_{a q^{2x}; q}$. -/
theorem aqNumber_add {a q : ℂ} (hq : q ≠ 0) (x y : ℂ) (h1 : 1 - a * q ^ (2 * x + 1) ≠ 0) :
    aqNumber a q (x + y) =
      aqNumber a q x + aqWeight a q x * aqNumber (a * q ^ (2 * x)) q y := by
  rw [aqNumber_def, aqNumber_def, aqWeight_def, aqNumber_def,
    mul_cpow_one_eq hq rfl, mul_cpow_eq hq rfl]
  by_cases hq1 : 1 - q = 0
  · simp [hq1]
  by_cases haq1 : 1 - a * q = 0
  · simp [haq1]
  have hqx : q ^ x ≠ 0 := cpow_ne_zero hq x
  have hqy : q ^ y ≠ 0 := cpow_ne_zero hq y
  have hqxy : q ^ (x + y) = q ^ x * q ^ y := Complex.cpow_add x y hq
  have hq2xy : q ^ (2 * x + y) = q ^ x * q ^ x * q ^ y := by
    rw [Complex.cpow_add (2 * x) y hq, two_mul, Complex.cpow_add x x hq]
  have hq1xy : q ^ (1 - (x + y)) = q * (q ^ x)⁻¹ * (q ^ y)⁻¹ := by
    rw [Complex.cpow_sub 1 (x + y) hq, Complex.cpow_one, hqxy, div_eq_mul_inv, mul_inv]; ring
  have hq1x : q ^ (1 - x) = q * (q ^ x)⁻¹ := by
    rw [Complex.cpow_sub 1 x hq, Complex.cpow_one, div_eq_mul_inv]
  have hq1y : q ^ (1 - y) = q * (q ^ y)⁻¹ := by
    rw [Complex.cpow_sub 1 y hq, Complex.cpow_one, div_eq_mul_inv]
  rw [hqxy, hq2xy, hq1xy, hq1x, hq1y, Complex.cpow_neg q x]
  field_simp [hq1, haq1, h1, hqx, hqy]; ring

/-- Additive shift identity for complex $q$-numbers: for $q \ne 0$,
$[x + y]_q = [x]_q + q^x [y]_q$. -/
theorem qNumber_add {q : ℂ} (hq : q ≠ 0) (x y : ℂ) :
    QCalculus.qNumber q (x + y) = QCalculus.qNumber q x + q ^ x * QCalculus.qNumber q y := by
  rw [QCalculus.qNumber_def, QCalculus.qNumber_def, QCalculus.qNumber_def,
    Complex.cpow_add x y hq, mul_div_assoc', ← add_div]
  congr 1; ring

/-- Quadratic difference relation for `aqNumber`. -/
theorem aqNumber_quad_rel {a q : ℂ} (hq : q ≠ 0) (r x y : ℂ)
    (h1 : 1 - a * q ^ (2 * x + 1) ≠ 0) :
    aqNumber a q x * aqNumber (a * q ^ (2 * r + 2 * x - 2 * y)) q y -
      aqNumber a q (x + r) * aqNumber (a * q ^ (2 * r + 2 * x - 2 * y)) q (y - r) =
      aqNumber a q (r + x - y) * aqNumber (a * q ^ (2 * x)) q r *
        aqWeight (a * q ^ (2 * r + 2 * x - 2 * y)) q (y - r) := by
  set s : ℂ := r + x - y
  rw [show 2 * r + 2 * x - 2 * y = 2 * s by simp only [s]; ring, aqNumber_def, aqNumber_def,
    aqNumber_def, aqNumber_def, aqNumber_def, aqNumber_def, aqWeight_def,
    mul_cpow_eq hq rfl, mul_cpow_eq hq rfl, mul_cpow_eq hq rfl, mul_cpow_one_eq hq rfl,
    mul_cpow_eq hq (by simp only [s]; ring : 2 * s + (2 * (y - r) + 1) = 2 * x + 1),
    mul_cpow_one_eq hq rfl]
  have hW :
      (1 - q ^ x) * (1 - a * q ^ x) * (1 - q ^ y) * (1 - a * q ^ (2 * s + y)) -
        (1 - q ^ (x + r)) * (1 - a * q ^ (x + r)) * (1 - q ^ (y - r)) *
          (1 - a * q ^ (2 * s + (y - r))) =
        q ^ (y - r) * ((1 - q ^ s) * (1 - a * q ^ s) * (1 - q ^ r) *
          (1 - a * q ^ (2 * x + r))) := by
    have hqy : q ^ y ≠ 0 := cpow_ne_zero hq y
    have hqr : q ^ r ≠ 0 := cpow_ne_zero hq r
    have hqs : q ^ s = q ^ r * q ^ x / q ^ y := by
      simp only [s]; rw [Complex.cpow_sub (r + x) y hq, Complex.cpow_add r x hq]
    have hq2sy : q ^ (2 * s + y) = q ^ x * q ^ x * q ^ r * q ^ r / q ^ y := by
      rw [show 2 * s + y = 2 * x + 2 * r - y by simp only [s]; ring,
        Complex.cpow_sub (2 * x + 2 * r) y hq, Complex.cpow_add (2 * x) (2 * r) hq,
        two_mul x, two_mul r, Complex.cpow_add x x hq, Complex.cpow_add r r hq]; ring
    have hq2syr : q ^ (2 * s + (y - r)) = q ^ x * q ^ x * q ^ r / q ^ y := by
      rw [show 2 * s + (y - r) = 2 * x + r - y by simp only [s]; ring,
        Complex.cpow_sub (2 * x + r) y hq, Complex.cpow_add (2 * x) r hq,
        two_mul x, Complex.cpow_add x x hq]
    have hq2xr : q ^ (2 * x + r) = q ^ x * q ^ x * q ^ r := by
      rw [Complex.cpow_add (2 * x) r hq, two_mul x, Complex.cpow_add x x hq]
    rw [Complex.cpow_add x r hq, Complex.cpow_sub y r hq, hqs, hq2sy, hq2syr, hq2xr]
    field_simp [hqy, hqr]; ring
  have hpow12 : q ^ (1 - x) * q ^ (1 - y) = q ^ (2 - x - y) := by
    rw [← Complex.cpow_add _ _ hq]; congr 1; ring
  have hpow2 : q ^ (1 - (x + r)) * q ^ (1 - (y - r)) = q ^ (2 - x - y) := by
    rw [← Complex.cpow_add _ _ hq]; congr 1; ring
  have hpow3 : q ^ (1 - s) * q ^ (1 - r) * q ^ (-(y - r)) = q ^ (2 - x - y) * q ^ (y - r) := by
    rw [← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq]
    congr 1; simp only [s]; ring
  have hq := quad_frac_sub_frac (P := q ^ (2 - x - y))
    (D := (1 - q) ^ 2 * (1 - a * q) * (1 - a * q ^ (2 * s + 1))) h1 hW
  rw [mul_div_mul_frac, mul_div_mul_frac, mul_div_mul_frac3, hpow12, hpow2, hpow3]
  refine Eq.trans ?_ (hq.trans ?_)
  · congr 1
    · congr 1 <;> ring
    · congr 1 <;> ring
  · congr 1 <;> ring

/-- Quadratic difference relation for `bqNumber`. -/
theorem bqNumber_quad_rel {b q : ℂ} (hq : q ≠ 0) (r x y : ℂ)
    (h1 : 1 - b * q ^ (r + x - y + 1) ≠ 0) (h2 : 1 - b * q ^ (x + 2) ≠ 0) :
    bqNumber b q x * bqNumber (b * q ^ (r + x - y)) q y -
      bqNumber b q (x + r) * bqNumber (b * q ^ (r + x - y)) q (y - r) =
      bqNumber b q (r + x - y) * bqNumber (b * q ^ x) q r *
        bqWeight (b * q ^ (r + x - y)) q (y - r) := by
  set s : ℂ := r + x - y
  rw [bqNumber_def, bqNumber_def, bqNumber_def, bqNumber_def, bqNumber_def, bqNumber_def,
    bqWeight_def,
    mul_cpow_eq hq (by simp only [s]; ring : s + (y + 1) = x + r + 1),
    mul_cpow_eq hq (by simp only [s]; ring : s + (y - r + 1) = x + 1),
    mul_cpow_two_eq hq rfl, mul_cpow_eq hq (by ring : x + (r + 1) = x + r + 1),
    mul_cpow_one_eq hq rfl, mul_cpow_two_eq hq rfl,
    mul_cpow_eq hq (by simp only [s]; ring : s + (y - r + 2) = x + 2)]
  by_cases hq1 : 1 - q = 0
  · simp [hq1]
  by_cases hbx1 : 1 - b * q ^ (x + 1) = 0
  · simp [hbx1]
  by_cases hbxr : 1 - b * q ^ (x + r + 1) = 0
  · simp [hbxr]
  have hqr : q ^ r ≠ 0 := cpow_ne_zero hq r
  have hqy : q ^ y ≠ 0 := cpow_ne_zero hq y
  field_simp [hq1, hbx1, hbxr, h1, h2]
  rw [Complex.cpow_add x r hq, Complex.cpow_sub y r hq,
    show q ^ s = q ^ r * q ^ x / q ^ y by
      simp only [s]; rw [Complex.cpow_sub (r + x) y hq, Complex.cpow_add r x hq]]
  field_simp [hqr, hqy]; ring

/-- Cocycle addition law for `abqWeight`. -/
theorem abqWeight_add {a b q : ℂ} (hq : q ≠ 0) (k l : ℂ)
    (h1 : 1 - a * q ^ (2 * k + 1) ≠ 0) (h2 : 1 - b * q ^ (k + 1) ≠ 0)
    (h3 : 1 - b * q ^ (k + 2) ≠ 0) (h4 : 1 - a * q ^ (k - 1) / b ≠ 0)
    (h5 : 1 - a * q ^ k / b ≠ 0) :
    abqWeight a b q (k + l) =
      abqWeight a b q k * abqWeight (a * q ^ (2 * k)) (b * q ^ k) q l := by
  simp only [← ellipticWeight_zero_nome]
  refine ellipticWeight_add hq k l ?_ ?_ ?_ ?_ ?_ <;> simpa [theta_zero_left]

/-- Cocycle addition law for `aqWeight`. -/
theorem aqWeight_add {a q : ℂ} (hq : q ≠ 0) (k l : ℂ) (h1 : 1 - a * q ^ (2 * k + 1) ≠ 0) :
    aqWeight a q (k + l) = aqWeight a q k * aqWeight (a * q ^ (2 * k)) q l := by
  rw [aqWeight_def, aqWeight_def, aqWeight_def, mul_cpow_one_eq hq rfl,
    mul_cpow_eq hq (by ring : 2 * k + (2 * l + 1) = 2 * (k + l) + 1),
    show q ^ (-(k + l)) = q ^ (-k) * q ^ (-l) by rw [neg_add, Complex.cpow_add (-k) (-l) hq],
    mul_assoc _ (q ^ (-k)), mul_left_comm (q ^ (-k)) _ (q ^ (-l)),
    ← mul_assoc _ _ (q ^ (-k) * q ^ (-l)), div_mul_div_cancel₀' h1]

/-- Cocycle addition law for `bqWeight`. -/
theorem bqWeight_add {b q : ℂ} (hq : q ≠ 0) (k l : ℂ)
    (h1 : 1 - b * q ^ (k + 1) ≠ 0) (h2 : 1 - b * q ^ (k + 2) ≠ 0) :
    bqWeight b q (k + l) = bqWeight b q k * bqWeight (b * q ^ k) q l := by
  have hC : (1 - b * q ^ (k + 1)) * (1 - b * q ^ (k + 2)) ≠ 0 := mul_ne_zero h1 h2
  rw [bqWeight_def, bqWeight_def, bqWeight_def, mul_cpow_one_eq hq rfl, mul_cpow_two_eq hq rfl,
    mul_cpow_eq hq (by ring : k + (l + 1) = k + l + 1),
    mul_cpow_eq hq (by ring : k + (l + 2) = k + l + 2),
    Complex.cpow_add k l hq, mul_assoc _ (q ^ k), mul_left_comm (q ^ k) _ (q ^ l),
    ← mul_assoc _ _ (q ^ k * q ^ l), div_mul_div_comm,
    mul_comm ((1 - b * q ^ (k + 1)) * (1 - b * q ^ (k + 2))), mul_div_mul_right _ _ hC]

/-- Cocycle inversion law for `aqWeight`. -/
theorem aqWeight_neg {a q : ℂ} (hq : q ≠ 0) (k : ℂ) :
    aqWeight a q (-k) = (aqWeight (a * q ^ (-2 * k)) q k)⁻¹ := by
  rw [aqWeight_def, aqWeight_def,
    mul_cpow_eq hq (by ring : -2 * k + (2 * k + 1) = 1), Complex.cpow_one,
    mul_cpow_one_eq hq (by ring : -2 * k + 1 = 2 * -k + 1),
    mul_inv, inv_div, ← Complex.cpow_neg, neg_neg]

/-- Cocycle inversion law for `bqWeight`. -/
theorem bqWeight_neg {b q : ℂ} (hq : q ≠ 0) (k : ℂ) :
    bqWeight b q (-k) = (bqWeight (b * q ^ (-k)) q k)⁻¹ := by
  rw [bqWeight_def, bqWeight_def, mul_cpow_one_eq hq rfl, mul_cpow_two_eq hq rfl,
    mul_cpow_eq hq (by ring : -k + (k + 1) = 1), Complex.cpow_one,
    mul_cpow_eq hq (by ring : -k + (k + 2) = 2), Complex.cpow_two,
    mul_inv, inv_div, ← Complex.cpow_neg]

/-- Negation symmetry for `aqNumber` (weight-product form). -/
theorem aqNumber_neg {a q : ℂ} (hq : q ≠ 0) (x : ℂ) (h1 : 1 - a * q ^ (-2 * x + 1) ≠ 0) :
    aqNumber a q (-x) = -aqWeight a q (-x) * aqNumber (a * q ^ (-2 * x)) q x := by
  have hqx : q ^ x ≠ 0 := cpow_ne_zero hq x
  rw [aqNumber_def, aqWeight_def, aqNumber_def,
    mul_cpow_eq hq (by ring : -2 * x + x = -x), mul_cpow_one_eq hq rfl,
    show 2 * -x + 1 = -2 * x + 1 by ring, neg_neg]
  by_cases hq1 : 1 - q = 0
  · simp [hq1]
  by_cases haq1 : 1 - a * q = 0
  · simp [haq1]
  have hq1px : q ^ (1 - -x) = q * q ^ x := by
    rw [sub_neg_eq_add, Complex.cpow_add 1 x hq, Complex.cpow_one]
  have hq1mx : q ^ (1 - x) = q * (q ^ x)⁻¹ := by
    rw [Complex.cpow_sub 1 x hq, Complex.cpow_one, div_eq_mul_inv]
  rw [neg_mul, mul_div_mul_frac,
    show -(((1 - a * q ^ (-2 * x + 1)) * ((1 - q ^ x) * (1 - a * q ^ (-x))) *
          (q ^ x * q ^ (1 - x))) / ((1 - a * q) * ((1 - q) * (1 - a * q ^ (-2 * x + 1))))) =
      -(((1 - q ^ x) * (1 - a * q ^ (-x)) * (q ^ (1 - x) * q ^ x)) *
          (1 - a * q ^ (-2 * x + 1)) /
        (((1 - a * q) * (1 - q)) * (1 - a * q ^ (-2 * x + 1)))) by
      congr 1; congr 1 <;> ring,
    mul_div_mul_right _ _ h1, Complex.cpow_neg q x, hq1px, hq1mx]
  field_simp [hq1, haq1, hqx]; ring

/-- Negation symmetry for `aqNumber` (inverse-weight form). -/
theorem aqNumber_neg_eq_inv_mul {a q : ℂ} (hq : q ≠ 0) (x : ℂ)
    (h1 : 1 - a * q ^ (-2 * x + 1) ≠ 0) :
    aqNumber a q (-x) = -(aqWeight (a * q ^ (-2 * x)) q x)⁻¹ * aqNumber (a * q ^ (-2 * x)) q x := by
  rw [← aqWeight_neg hq x, aqNumber_neg hq x h1]

/-- Negation symmetry for `bqNumber`. -/
theorem bqNumber_neg {b q : ℂ} (hq : q ≠ 0) (x : ℂ)
    (h1 : 1 - b * q ≠ 0) (h2 : 1 - b * q ^ (-x + 2) ≠ 0) :
    bqNumber b q (-x) = -bqWeight b q (-x) * bqNumber (b * q ^ (-x)) q x := by
  have hqx : q ^ x ≠ 0 := cpow_ne_zero hq x
  rw [bqNumber_def, bqWeight_def, bqNumber_def, mul_cpow_two_eq hq rfl,
    mul_cpow_eq hq (by ring : -x + (x + 1) = 1), Complex.cpow_one,
    show (-x : ℂ) + 1 = -x + 1 by rfl, show (-x : ℂ) + 2 = -x + 2 by rfl]
  by_cases hq1 : 1 - q = 0
  · simp [hq1]
  by_cases hbx : 1 - b * q ^ (-x + 1) = 0
  · simp [hbx]
  rw [Complex.cpow_neg q x]
  field_simp [hq1, hbx, h1, h2, hqx]; ring

end BasicIdentities

/-! ### Limit degenerations -/

section Limits

open scoped Topology

private theorem tendsto_inv_cocompact :
    Filter.Tendsto (fun x : ℂ ↦ x⁻¹) (Filter.cocompact ℂ) (nhds 0) :=
  Metric.cobounded_eq_cocompact (α := ℂ) ▸ Filter.tendsto_inv₀_cobounded

private theorem eventually_ne_zero_cocompact : ∀ᶠ x : ℂ in Filter.cocompact ℂ, x ≠ 0 :=
  isCompact_singleton.compl_mem_cocompact

private theorem tendsto_of_inv_cocompact {f g : ℂ → ℂ} {L : ℂ}
    (hg : ContinuousAt g 0) (heq : g 0 = L) (hfg : ∀ x : ℂ, x ≠ 0 → g x⁻¹ = f x) :
    Filter.Tendsto f (Filter.cocompact ℂ) (nhds L) :=
  (heq ▸ hg.tendsto.comp tendsto_inv_cocompact).congr'
    (eventually_ne_zero_cocompact.mono fun x hx ↦ hfg x hx)

private theorem tendsto_of_nhdsWithin_ne_zero {f g : ℂ → ℂ} {L : ℂ}
    (hg : ContinuousAt g 0) (heq : g 0 = L) (hfg : ∀ x : ℂ, x ≠ 0 → g x = f x) :
    Filter.Tendsto f (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds L) :=
  (heq ▸ hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_mem_nhdsWithin.mono fun x hx ↦ hfg x hx)

/-- Limit degeneration $[z]_{a,b;q} \to [z]_{a;q}$ as $b \to 0$ ($b \ne 0$). -/
theorem tendsto_abqNumber_zero_right {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hq1 : 1 - q ≠ 0) (haq1 : 1 - a * q ≠ 0) (z : ℂ) :
    Filter.Tendsto (fun b ↦ abqNumber a b q z) (nhdsWithin 0 {(0 : ℂ)}ᶜ)
      (nhds (aqNumber a q z)) := by
  have hqzm1 : q ^ (z - 1) ≠ 0 := cpow_ne_zero hq (z - 1)
  let g : ℂ → ℂ := fun b ↦
    ((1 - q ^ z) * (1 - a * q ^ z) * (1 - b * q ^ 2) * (b - a)) /
      ((1 - q) * (1 - a * q) * (1 - b * q ^ (z + 1)) * (b - a * q ^ (z - 1)))
  have hden : (1 - q) * (1 - a * q) * (1 - 0 * q ^ (z + 1)) * (0 - a * q ^ (z - 1)) ≠ 0 := by
    simp only [zero_mul, sub_zero, mul_one, zero_sub]
    exact mul_ne_zero (mul_ne_zero hq1 haq1) (neg_ne_zero.mpr (mul_ne_zero ha hqzm1))
  refine tendsto_of_nhdsWithin_ne_zero (g := g) (by fun_prop (disch := exact hden)) ?_ fun b hb ↦ ?_
  · simp only [g, zero_mul, sub_zero, mul_one, zero_sub]
    rw [aqNumber_def, show q ^ (1 - z) = (q ^ (z - 1))⁻¹ by rw [← Complex.cpow_neg, neg_sub]]
    field_simp [hq1, haq1, ha, hqzm1]
  · simp only [g, abqNumber_def]; field_simp [hb]

/-- Limit degeneration $[z]_{a,b;q} \to [z]_{a;q}$ as $b \to \infty$. -/
theorem tendsto_abqNumber_cobounded_right {a q : ℂ} (hq : q ≠ 0)
    (hq1 : 1 - q ≠ 0) (haq1 : 1 - a * q ≠ 0) (z : ℂ) :
    Filter.Tendsto (fun b ↦ abqNumber a b q z) (Filter.cocompact ℂ) (nhds (aqNumber a q z)) := by
  have hqz1 : q ^ (z + 1) ≠ 0 := cpow_ne_zero hq (z + 1)
  let g : ℂ → ℂ := fun u ↦
    ((1 - q ^ z) * (1 - a * q ^ z) * (u - q ^ 2) * (1 - a * u)) /
      ((1 - q) * (1 - a * q) * (u - q ^ (z + 1)) * (1 - a * q ^ (z - 1) * u))
  have hden : (1 - q) * (1 - a * q) * (0 - q ^ (z + 1)) * (1 - a * q ^ (z - 1) * 0) ≠ 0 := by
    simp only [zero_sub, mul_zero, sub_zero, mul_one]
    exact mul_ne_zero (mul_ne_zero hq1 haq1) (neg_ne_zero.mpr hqz1)
  refine tendsto_of_inv_cocompact (g := g) (by fun_prop (disch := exact hden)) ?_ fun b hb ↦ ?_
  · have hqpow : q ^ (z + 1) * q ^ (1 - z) = q ^ 2 := by
      rw [← Complex.cpow_add _ _ hq, ← Complex.cpow_two]; congr 1; ring
    simp only [g, zero_sub, mul_zero, sub_zero, mul_one]
    rw [aqNumber_def, show (1 - q ^ z) * (1 - a * q ^ z) * -q ^ 2 /
      ((1 - q) * (1 - a * q) * -q ^ (z + 1)) =
      ((1 - q ^ z) * (1 - a * q ^ z)) / ((1 - q) * (1 - a * q)) * (q ^ 2 / q ^ (z + 1)) by
      rw [div_mul_div_comm, mul_neg, mul_neg, neg_div_neg_eq],
      ← hqpow, mul_div_cancel_left₀ _ hqz1]
  · simp only [g, abqNumber_def]; field_simp [hb]

/-- Limit degeneration $[z]_{a,b;q} \to [z]_{(b;q)}$ as $a \to 0$. -/
theorem tendsto_abqNumber_zero_left {b q : ℂ} (hq1 : 1 - q ≠ 0)
    (z : ℂ) (hbq : 1 - b * q ^ (z + 1) ≠ 0) :
    Filter.Tendsto (fun a ↦ abqNumber a b q z) (nhds 0) (nhds (bqNumber b q z)) := by
  have hden : (1 - q) * (1 - 0 * q) * (1 - b * q ^ (z + 1)) * (1 - 0 * q ^ (z - 1) / b) ≠ 0 := by
    simpa only [zero_mul, zero_div, sub_zero, mul_one] using mul_ne_zero hq1 hbq
  have hg : ContinuousAt (fun a ↦ abqNumber a b q z) 0 := by
    simp only [abqNumber_def]; fun_prop (disch := exact hden)
  simpa [abqNumber_def, bqNumber_def] using hg.tendsto

/-- Limit degeneration $[z]_{a,b;q} \to [z]_{(b;q)}$ as $a \to \infty$. -/
theorem tendsto_abqNumber_cobounded_left {b q : ℂ} (hb : b ≠ 0) (hq : q ≠ 0)
    (hq1 : 1 - q ≠ 0) (z : ℂ) (hbq : 1 - b * q ^ (z + 1) ≠ 0) :
    Filter.Tendsto (fun a ↦ abqNumber a b q z) (Filter.cocompact ℂ) (nhds (bqNumber b q z)) := by
  have hqzm1 : q ^ (z - 1) ≠ 0 := cpow_ne_zero hq (z - 1)
  let g : ℂ → ℂ := fun u ↦
    ((1 - q ^ z) * (u - q ^ z) * (1 - b * q ^ 2) * (u - b⁻¹)) /
      ((1 - q) * (u - q) * (1 - b * q ^ (z + 1)) * (u - q ^ (z - 1) / b))
  have hden : (1 - q) * (0 - q) * (1 - b * q ^ (z + 1)) * (0 - q ^ (z - 1) / b) ≠ 0 := by
    simp only [zero_sub]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hq1 (neg_ne_zero.mpr hq)) hbq)
      (neg_ne_zero.mpr (div_ne_zero hqzm1 hb))
  refine tendsto_of_inv_cocompact (g := g) (by fun_prop (disch := exact hden)) ?_ fun a ha ↦ ?_
  · have hqz : q * q ^ (z - 1) = q ^ z := cpow_one_mul_eq hq (by ring)
    simp only [g, zero_sub]; rw [bqNumber_def]
    field_simp [hq1, hbq, hq, hb, hqzm1]; rw [← hqz]; ring
  · simp only [g, abqNumber_def]; field_simp [ha]

/-- Limit degeneration $W_{a,b;q}(k) \to W_{a;q}(k)$ as $b \to 0$ ($b \ne 0$). -/
theorem tendsto_abqWeight_zero_right {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0)
    (haq1 : 1 - a * q ≠ 0) (k : ℂ) :
    Filter.Tendsto (fun b ↦ abqWeight a b q k) (nhdsWithin 0 {(0 : ℂ)}ᶜ)
      (nhds (aqWeight a q k)) := by
  have hqkm1 : q ^ (k - 1) ≠ 0 := cpow_ne_zero hq (k - 1)
  have hqk : q ^ k ≠ 0 := cpow_ne_zero hq k
  let g : ℂ → ℂ := fun b ↦
    (((1 - a * q ^ (2 * k + 1)) * (1 - b * q) * (1 - b * q ^ 2) *
      (b - a * q⁻¹) * (b - a)) /
      ((1 - a * q) * (1 - b * q ^ (k + 1)) * (1 - b * q ^ (k + 2)) *
        (b - a * q ^ (k - 1)) * (b - a * q ^ k))) * q ^ k
  have hden : (1 - a * q) * (1 - 0 * q ^ (k + 1)) * (1 - 0 * q ^ (k + 2)) *
      (0 - a * q ^ (k - 1)) * (0 - a * q ^ k) ≠ 0 := by
    simp only [zero_mul, sub_zero, mul_one, zero_sub]
    exact mul_ne_zero (mul_ne_zero haq1 (neg_ne_zero.mpr (mul_ne_zero ha hqkm1)))
      (neg_ne_zero.mpr (mul_ne_zero ha hqk))
  refine tendsto_of_nhdsWithin_ne_zero (g := g) (by fun_prop (disch := exact hden)) ?_ fun b hb ↦ ?_
  · have hqpow : q * q ^ (k - 1) = q ^ k := cpow_one_mul_eq hq (by ring)
    simp only [g, zero_mul, sub_zero, mul_one, zero_sub]
    rw [aqWeight_def, Complex.cpow_neg]
    field_simp [haq1, ha, hq, hqkm1, hqk]; rw [← hqpow]; ring
  · simp only [g, abqWeight_def]; field_simp [hb]

/-- Limit degeneration $W_{a,b;q}(k) \to W_{a;q}(k)$ as $b \to \infty$. -/
theorem tendsto_abqWeight_cobounded_right {a q : ℂ} (hq : q ≠ 0) (haq1 : 1 - a * q ≠ 0) (k : ℂ) :
    Filter.Tendsto (fun b ↦ abqWeight a b q k) (Filter.cocompact ℂ) (nhds (aqWeight a q k)) := by
  have hqk1 : q ^ (k + 1) ≠ 0 := cpow_ne_zero hq (k + 1)
  have hqk2 : q ^ (k + 2) ≠ 0 := cpow_ne_zero hq (k + 2)
  have hqk : q ^ k ≠ 0 := cpow_ne_zero hq k
  let g : ℂ → ℂ := fun u ↦
    (((1 - a * q ^ (2 * k + 1)) * (u - q) * (u - q ^ 2) * (1 - a * q⁻¹ * u) * (1 - a * u)) /
      ((1 - a * q) * (u - q ^ (k + 1)) * (u - q ^ (k + 2)) *
        (1 - a * q ^ (k - 1) * u) * (1 - a * q ^ k * u))) * q ^ k
  have hden : (1 - a * q) * (0 - q ^ (k + 1)) * (0 - q ^ (k + 2)) *
      (1 - a * q ^ (k - 1) * 0) * (1 - a * q ^ k * 0) ≠ 0 := by
    simp only [zero_sub, mul_zero, sub_zero, mul_one]
    exact mul_ne_zero (mul_ne_zero haq1 (neg_ne_zero.mpr hqk1)) (neg_ne_zero.mpr hqk2)
  refine tendsto_of_inv_cocompact (g := g) (by fun_prop (disch := exact hden)) ?_ fun b hb ↦ ?_
  · have hqpow : q ^ 3 * (q ^ k) ^ 2 = q ^ (k + 1) * q ^ (k + 2) := by
      rw [show q ^ 3 = q ^ (3 : ℂ) by norm_cast, sq, ← Complex.cpow_add _ _ hq,
        ← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq]
      congr 1; ring
    simp only [g, zero_sub, mul_zero, sub_zero, mul_one]
    rw [aqWeight_def, Complex.cpow_neg]
    field_simp [haq1, hqk1, hqk2, hqk]; linear_combination (1 - a * q ^ (2 * k + 1)) * hqpow
  · simp only [g, abqWeight_def]; field_simp [hb]

/-- Limit degeneration $W_{a,b;q}(k) \to W_{(b;q)}(k)$ as $a \to 0$. -/
theorem tendsto_abqWeight_zero_left {b q : ℂ} (k : ℂ)
    (hb1 : 1 - b * q ^ (k + 1) ≠ 0) (hb2 : 1 - b * q ^ (k + 2) ≠ 0) :
    Filter.Tendsto (fun a ↦ abqWeight a b q k) (nhds 0) (nhds (bqWeight b q k)) := by
  have hden : (1 - 0 * q) * (1 - b * q ^ (k + 1)) * (1 - b * q ^ (k + 2)) *
      (1 - 0 * q ^ (k - 1) / b) * (1 - 0 * q ^ k / b) ≠ 0 := by
    simpa only [zero_mul, zero_div, sub_zero, one_mul, mul_one] using mul_ne_zero hb1 hb2
  have hg : ContinuousAt (fun a ↦ abqWeight a b q k) 0 := by
    simp only [abqWeight_def]; fun_prop (disch := exact hden)
  simpa [abqWeight_def, bqWeight_def] using hg.tendsto

/-- Limit degeneration $W_{a,b;q}(k) \to W_{(b;q)}(k)$ as $a \to \infty$. -/
theorem tendsto_abqWeight_cobounded_left {b q : ℂ} (hb : b ≠ 0) (hq : q ≠ 0) (k : ℂ)
    (hb1 : 1 - b * q ^ (k + 1) ≠ 0) (hb2 : 1 - b * q ^ (k + 2) ≠ 0) :
    Filter.Tendsto (fun a ↦ abqWeight a b q k) (Filter.cocompact ℂ) (nhds (bqWeight b q k)) := by
  have hqkm1 : q ^ (k - 1) ≠ 0 := cpow_ne_zero hq (k - 1)
  have hqk : q ^ k ≠ 0 := cpow_ne_zero hq k
  let g : ℂ → ℂ := fun u ↦
    (((u - q ^ (2 * k + 1)) * (1 - b * q) * (1 - b * q ^ 2) * (u - q⁻¹ / b) * (u - b⁻¹)) /
      ((u - q) * (1 - b * q ^ (k + 1)) * (1 - b * q ^ (k + 2)) *
        (u - q ^ (k - 1) / b) * (u - q ^ k / b))) * q ^ k
  have hden : (0 - q) * (1 - b * q ^ (k + 1)) * (1 - b * q ^ (k + 2)) *
      (0 - q ^ (k - 1) / b) * (0 - q ^ k / b) ≠ 0 := by
    simp only [zero_sub]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hq) hb1) hb2)
      (neg_ne_zero.mpr (div_ne_zero hqkm1 hb))) (neg_ne_zero.mpr (div_ne_zero hqk hb))
  refine tendsto_of_inv_cocompact (g := g) (by fun_prop (disch := exact hden)) ?_ fun a ha ↦ ?_
  · have hqpow : q ^ (2 * k + 1) = q ^ 2 * q ^ (k - 1) * q ^ k := by
      rw [mul_assoc, ← Complex.cpow_add (k - 1) k hq, ← Complex.cpow_two,
        ← Complex.cpow_add 2 (k - 1 + k) hq]
      congr 1; ring
    have hratio : (-q ^ (2 * k + 1)) * (-(q⁻¹ / b)) * (-b⁻¹) /
        ((-q) * (-(q ^ (k - 1) / b)) * (-(q ^ k / b))) = 1 := by
      field_simp [hq, hb, hqkm1, hqk]
      exact hqpow
    have hsplit : g 0 =
        (((-q ^ (2 * k + 1)) * (-(q⁻¹ / b)) * (-b⁻¹)) /
          ((-q) * (-(q ^ (k - 1) / b)) * (-(q ^ k / b)))) *
        (((1 - b * q) * (1 - b * q ^ 2)) /
          ((1 - b * q ^ (k + 1)) * (1 - b * q ^ (k + 2)))) * q ^ k := by
      simp only [g, zero_sub, div_mul_div_comm]; congr 2 <;> ring
    rw [hsplit, hratio, one_mul, bqWeight_def]
  · simp only [g, abqWeight_def]; field_simp [ha]

/-- Limit degeneration $[z]_{a;q} \to q^{1-z} [z]_q$ as $a \to 0$. -/
theorem tendsto_aqNumber_zero_left {q : ℂ} (hq1 : 1 - q ≠ 0) (z : ℂ) :
    Filter.Tendsto (fun a ↦ aqNumber a q z) (nhds 0)
      (nhds (q ^ (1 - z) * QCalculus.qNumber q z)) := by
  have hden : (1 - q) * (1 - 0 * q) ≠ 0 := by simpa [zero_mul, sub_zero, mul_one] using hq1
  have hg : ContinuousAt (fun a ↦ aqNumber a q z) 0 := by
    simp only [aqNumber_def]; fun_prop (disch := exact hden)
  simpa [aqNumber_def, QCalculus.qNumber_def, mul_comm (q ^ (1 - z))] using hg.tendsto

/-- Limit degeneration $[z]_{a;q} \to [z]_q$ as $a \to \infty$. -/
theorem tendsto_aqNumber_cobounded_left {q : ℂ} (hq : q ≠ 0) (hq1 : 1 - q ≠ 0) (z : ℂ) :
    Filter.Tendsto (fun a ↦ aqNumber a q z) (Filter.cocompact ℂ)
      (nhds (QCalculus.qNumber q z)) := by
  let g : ℂ → ℂ := fun u ↦ ((1 - q ^ z) * (u - q ^ z)) / ((1 - q) * (u - q)) * q ^ (1 - z)
  have hden : (1 - q) * (0 - q) ≠ 0 := by
    rw [zero_sub]; exact mul_ne_zero hq1 (neg_ne_zero.mpr hq)
  refine tendsto_of_inv_cocompact (g := g) (by fun_prop (disch := exact hden)) ?_ fun a ha ↦ ?_
  · have hqpow : q ^ z * q ^ (1 - z) = q := by
      rw [← Complex.cpow_add _ _ hq, add_sub_cancel, Complex.cpow_one]
    simp only [g, zero_sub]; rw [QCalculus.qNumber_def]
    field_simp [hq1, hq]; linear_combination (1 - q ^ z) * hqpow
  · simp only [g, aqNumber_def]; field_simp [ha]

/-- Limit degeneration $[z]_{(b;q)} \to [z]_q$ as $b \to 0$. -/
theorem tendsto_bqNumber_zero_left {q : ℂ} (hq1 : 1 - q ≠ 0) (z : ℂ) :
    Filter.Tendsto (fun b ↦ bqNumber b q z) (nhds 0) (nhds (QCalculus.qNumber q z)) := by
  have hden : (1 - q) * (1 - 0 * q ^ (z + 1)) ≠ 0 := by
    simpa [zero_mul, sub_zero, mul_one] using hq1
  have hg : ContinuousAt (fun b ↦ bqNumber b q z) 0 := by
    simp only [bqNumber_def]; fun_prop (disch := exact hden)
  simpa [bqNumber_def, QCalculus.qNumber_def] using hg.tendsto

/-- Limit degeneration $[z]_{(b;q)} \to q^{1-z} [z]_q$ as $b \to \infty$. -/
theorem tendsto_bqNumber_cobounded_left {q : ℂ} (hq : q ≠ 0) (hq1 : 1 - q ≠ 0) (z : ℂ) :
    Filter.Tendsto (fun b ↦ bqNumber b q z) (Filter.cocompact ℂ)
      (nhds (q ^ (1 - z) * QCalculus.qNumber q z)) := by
  have hqz1 : q ^ (z + 1) ≠ 0 := cpow_ne_zero hq (z + 1)
  let g : ℂ → ℂ := fun u ↦ ((1 - q ^ z) * (u - q ^ 2)) / ((1 - q) * (u - q ^ (z + 1)))
  have hden : (1 - q) * (0 - q ^ (z + 1)) ≠ 0 := by
    rw [zero_sub]; exact mul_ne_zero hq1 (neg_ne_zero.mpr hqz1)
  refine tendsto_of_inv_cocompact (g := g) (by fun_prop (disch := exact hden)) ?_ fun b hb ↦ ?_
  · have hqpow : q ^ (z + 1) * q ^ (1 - z) = q ^ 2 := by
      rw [← Complex.cpow_add _ _ hq, ← Complex.cpow_two]; congr 1; ring
    simp only [g, zero_sub]; rw [QCalculus.qNumber_def]
    rw [show (1 - q ^ z) * -q ^ 2 / ((1 - q) * -q ^ (z + 1)) =
      ((1 - q ^ z) / (1 - q)) * (q ^ 2 / q ^ (z + 1)) by
      rw [div_mul_div_comm, mul_neg, mul_neg, neg_div_neg_eq],
      ← hqpow, mul_div_cancel_left₀ _ hqz1, mul_comm]
  · simp only [g, bqNumber_def]; field_simp [hb]

/-- Limit degeneration $W_{a;q}(k) \to q^{-k}$ as $a \to 0$. -/
theorem tendsto_aqWeight_zero_left (q k : ℂ) :
    Filter.Tendsto (fun a ↦ aqWeight a q k) (nhds 0) (nhds (q ^ (-k))) := by
  have hg : ContinuousAt (fun a ↦ aqWeight a q k) 0 := by
    simp only [aqWeight_def]; fun_prop (disch := norm_num)
  simpa [aqWeight_def] using hg.tendsto

/-- Limit degeneration $W_{a;q}(k) \to q^k$ as $a \to \infty$. -/
theorem tendsto_aqWeight_cobounded_left {q : ℂ} (hq : q ≠ 0) (k : ℂ) :
    Filter.Tendsto (fun a ↦ aqWeight a q k) (Filter.cocompact ℂ) (nhds (q ^ k)) := by
  let g : ℂ → ℂ := fun u ↦ ((u - q ^ (2 * k + 1)) / (u - q)) * q ^ (-k)
  have hden : 0 - q ≠ 0 := by rw [zero_sub]; exact neg_ne_zero.mpr hq
  refine tendsto_of_inv_cocompact (g := g) (by fun_prop (disch := exact hden)) ?_ fun a ha ↦ ?_
  · have hqpow : q ^ (2 * k + 1) = q * (q ^ k) ^ 2 := by
      rw [sq, ← Complex.cpow_add k k hq]; exact (cpow_one_mul_eq hq (by ring)).symm
    simp only [g, zero_sub]; rw [Complex.cpow_neg]
    field_simp [hq, cpow_ne_zero hq k]; exact hqpow
  · simp only [g, aqWeight_def]; field_simp [ha]

/-- Limit degeneration $W_{(b;q)}(k) \to q^k$ as $b \to 0$. -/
theorem tendsto_bqWeight_zero_left (q k : ℂ) :
    Filter.Tendsto (fun b ↦ bqWeight b q k) (nhds 0) (nhds (q ^ k)) := by
  have hg : ContinuousAt (fun b ↦ bqWeight b q k) 0 := by
    simp only [bqWeight_def]; fun_prop (disch := norm_num)
  simpa [bqWeight_def] using hg.tendsto

/-- Limit degeneration $W_{(b;q)}(k) \to q^{-k}$ as $b \to \infty$. -/
theorem tendsto_bqWeight_cobounded_left {q : ℂ} (hq : q ≠ 0) (k : ℂ) :
    Filter.Tendsto (fun b ↦ bqWeight b q k) (Filter.cocompact ℂ) (nhds (q ^ (-k))) := by
  have hqk1 : q ^ (k + 1) ≠ 0 := cpow_ne_zero hq (k + 1)
  have hqk2 : q ^ (k + 2) ≠ 0 := cpow_ne_zero hq (k + 2)
  let g : ℂ → ℂ := fun u ↦
    (((u - q) * (u - q ^ 2)) / ((u - q ^ (k + 1)) * (u - q ^ (k + 2)))) * q ^ k
  have hden : (0 - q ^ (k + 1)) * (0 - q ^ (k + 2)) ≠ 0 := by
    rw [zero_sub, zero_sub]; exact mul_ne_zero (neg_ne_zero.mpr hqk1) (neg_ne_zero.mpr hqk2)
  refine tendsto_of_inv_cocompact (g := g) (by fun_prop (disch := exact hden)) ?_ fun b hb ↦ ?_
  · have hqpow : q ^ 3 * (q ^ k) ^ 2 = q ^ (k + 1) * q ^ (k + 2) := by
      rw [show q ^ 3 = q ^ (3 : ℂ) by norm_cast, sq, ← Complex.cpow_add _ _ hq,
        ← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq]
      congr 1; ring
    simp only [g, zero_sub]; rw [Complex.cpow_neg]
    field_simp [hqk1, hqk2, cpow_ne_zero hq k]; exact hqpow
  · simp only [g, bqWeight_def]; field_simp [hb]

end Limits

/-! ### Domain-authentic non-vacuity witnesses -/

section Witnesses

private theorem qTheta_half_ne_zero_of_odd_div {n d : ℕ} (hn : n % 2 = 1) (hd : d % 2 = 1)
    (hnd : n ≠ d) : TauCeti.qTheta (1 / 2 : ℂ) ((n : ℂ) / (d : ℂ)) ≠ 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine (theta_ne_zero_iff (by norm_num) (div_ne_zero hn_ne hd_ne)).mpr fun k hk ↦ ?_
  have hreal : (n : ℝ) / (d : ℝ) = (1 / 2 : ℝ) ^ k := by
    apply Complex.ofReal_inj.mp; push_cast; exact hk
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, one_div, inv_pow] at hreal
    have hnat_r : ((n * 2 ^ m : ℕ) : ℝ) = (d : ℝ) := by
      push_cast; have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hd_r : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      field_simp at hreal; linarith
    have hnat : n * 2 ^ m = d := Nat.cast_injective hnat_r
    cases m with
    | zero => exact hnd (by simpa using hnat)
    | succ m =>
      have : d % 2 = 0 := by rw [← hnat, pow_succ, ← mul_assoc]; omega
      omega
  | negSucc m =>
    rw [zpow_negSucc, one_div, inv_pow, inv_inv] at hreal
    have hnat_r : (n : ℝ) = ((d * 2 ^ (m + 1) : ℕ) : ℝ) := by
      push_cast; have hd_r : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      field_simp at hreal; exact hreal
    have hnat : n = d * 2 ^ (m + 1) := Nat.cast_injective hnat_r
    have : n % 2 = 0 := by rw [hnat, pow_succ, ← mul_assoc]; omega
    omega

private theorem qTheta_half_q_pow_ne_zero {z : ℂ} {m : ℕ} (hm : m ≠ 0) (hz : z = m) :
    TauCeti.qTheta (1 / 2 : ℂ) ((1 / 3 : ℂ) ^ z) ≠ 0 := by
  rw [show (1 / 3 : ℂ) ^ z = ((1 : ℕ) : ℂ) / ((3 ^ m : ℕ) : ℂ) by
    rw [hz, Complex.cpow_natCast]; push_cast; simp [one_div]]
  refine qTheta_half_ne_zero_of_odd_div rfl (by simp [Nat.pow_mod]) ?_
  have h3m : 1 < 3 ^ m := one_lt_pow₀ (by norm_num) hm; omega

private theorem qTheta_half_c_q_pow_ne_zero {c : ℕ} (hc : c % 2 = 1) (hc1 : 1 < c)
    {z : ℂ} {m : ℕ} (hz : z = m) :
    TauCeti.qTheta (1 / 2 : ℂ) ((1 / (c : ℂ)) * (1 / 3 : ℂ) ^ z) ≠ 0 := by
  rw [show (1 / (c : ℂ)) * (1 / 3 : ℂ) ^ z = ((1 : ℕ) : ℂ) / ((c * 3 ^ m : ℕ) : ℂ) by
    rw [hz, Complex.cpow_natCast]; push_cast; simp [one_div]; ring]
  refine qTheta_half_ne_zero_of_odd_div rfl ?_ ?_
  · have hpow : 3 ^ m % 2 = 1 := by simp [Nat.pow_mod]
    rw [Nat.mul_mod, hc, hpow]
  · have h3m : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num); nlinarith

private theorem qTheta_half_ab_q_pow_ne_zero {z : ℂ} {m : ℤ} (hz : z = m) :
    TauCeti.qTheta (1 / 2 : ℂ) ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ z / (1 / 7 : ℂ)) ≠ 0 := by
  rw [hz, Complex.cpow_intCast]
  cases m with
  | ofNat k =>
    rw [show (1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (Int.ofNat k) / (1 / 7 : ℂ) =
      ((7 : ℕ) : ℂ) / ((5 * 3 ^ k : ℕ) : ℂ) by
      rw [Int.ofNat_eq_natCast, zpow_natCast]; push_cast; simp [one_div]; ring]
    refine qTheta_half_ne_zero_of_odd_div (by norm_num) ?_ ?_
    · have hpow : 3 ^ k % 2 = 1 := by simp [Nat.pow_mod]
      rw [Nat.mul_mod, hpow]
    · intro heq'; have : 5 ∣ 7 := by rw [heq']; exact dvd_mul_right 5 (3 ^ k)
      omega
  | negSucc k =>
    rw [show (1 / 5 : ℂ) * (1 / 3 : ℂ) ^ Int.negSucc k / (1 / 7 : ℂ) =
      ((7 * 3 ^ (k + 1) : ℕ) : ℂ) / ((5 : ℕ) : ℂ) by
      rw [zpow_negSucc]; push_cast; simp [one_div]; ring]
    refine qTheta_half_ne_zero_of_odd_div ?_ (by norm_num) ?_
    · have hpow : 3 ^ (k + 1) % 2 = 1 := by simp [Nat.pow_mod]
      rw [Nat.mul_mod, hpow]
    · intro heq'
      omega

private theorem witness_ellipticNumber_ne_zero (m n z : ℕ) (hz : z ≠ 0) :
    ellipticNumber ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (m : ℂ))
      ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ (n : ℂ)) (1 / 3) (1 / 2) (z : ℂ) ≠ 0 := by
  have hq : (1 / 3 : ℂ) ≠ 0 := by norm_num
  rw [ellipticNumber_def,
    mul_cpow_eq hq (by push_cast; ring : (m : ℂ) + (z : ℂ) = ((m + z : ℕ) : ℂ)),
    mul_cpow_two_eq hq (by push_cast; ring : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ)),
    mul_cpow_div_cpow hq (by push_cast; ring : (m : ℂ) - (n : ℂ) = (((m : ℤ) - n : ℤ) : ℂ)),
    mul_cpow_one_eq hq (by push_cast; ring : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ)),
    mul_cpow_eq hq (by push_cast; ring : (n : ℂ) + ((z : ℂ) + 1) = ((n + z + 1 : ℕ) : ℂ)),
    mul_cpow_mul_div_cpow hq
      (by push_cast; ring : (m : ℂ) + ((z : ℂ) - 1) - (n : ℂ) = (((m : ℤ) + z - 1 - n : ℤ) : ℂ))]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (qTheta_half_q_pow_ne_zero hz rfl)
      (qTheta_half_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) rfl))
      (qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) rfl))
      (qTheta_half_ab_q_pow_ne_zero rfl))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by simpa using qTheta_half_q_pow_ne_zero (z := (1 : ℂ)) one_ne_zero (by norm_num))
      (qTheta_half_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) rfl))
      (qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) rfl))
      (qTheta_half_ab_q_pow_ne_zero rfl))

private theorem witness_ellipticWeight_ne_zero (m n k : ℕ) :
    ellipticWeight ((1 / 5 : ℂ) * (1 / 3 : ℂ) ^ (m : ℂ))
      ((1 / 7 : ℂ) * (1 / 3 : ℂ) ^ (n : ℂ)) (1 / 3) (1 / 2) (k : ℂ) ≠ 0 := by
  have hq : (1 / 3 : ℂ) ≠ 0 := by norm_num
  rw [ellipticWeight_def,
    mul_cpow_eq hq (by push_cast; ring : (m : ℂ) + (2 * (k : ℂ) + 1) = ((m + 2 * k + 1 : ℕ) : ℂ)),
    mul_cpow_one_eq hq (by push_cast; ring : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ)),
    mul_cpow_two_eq hq (by push_cast; ring : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ)),
    mul_cpow_inv_div_cpow hq
      (by push_cast; ring : (m : ℂ) - 1 - (n : ℂ) = (((m : ℤ) - 1 - n : ℤ) : ℂ)),
    mul_cpow_div_cpow hq (by push_cast; ring : (m : ℂ) - (n : ℂ) = (((m : ℤ) - n : ℤ) : ℂ)),
    mul_cpow_one_eq hq (by push_cast; ring : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ)),
    mul_cpow_eq hq (by push_cast; ring : (n : ℂ) + ((k : ℂ) + 1) = ((n + k + 1 : ℕ) : ℂ)),
    mul_cpow_eq hq (by push_cast; ring : (n : ℂ) + ((k : ℂ) + 2) = ((n + k + 2 : ℕ) : ℂ)),
    mul_cpow_mul_div_cpow hq
      (by push_cast; ring : (m : ℂ) + ((k : ℂ) - 1) - (n : ℂ) = (((m : ℤ) + k - 1 - n : ℤ) : ℂ)),
    mul_cpow_mul_div_cpow hq
      (by push_cast; ring : (m : ℂ) + (k : ℂ) - (n : ℂ) = (((m : ℤ) + k - n : ℤ) : ℂ))]
  exact mul_ne_zero (div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qTheta_half_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) rfl)
      (qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) rfl))
      (qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) rfl))
      (qTheta_half_ab_q_pow_ne_zero rfl))
      (qTheta_half_ab_q_pow_ne_zero rfl))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qTheta_half_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) rfl)
      (qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) rfl))
      (qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) rfl))
      (qTheta_half_ab_q_pow_ne_zero rfl))
      (qTheta_half_ab_q_pow_ne_zero rfl)))
    (cpow_ne_zero hq k)

-- Non-vacuity witness for `ellipticNumber_add` at $p = 1/2$, $q = 1/3$, $a = 1/5$, $b = 1/7$,
-- $x = 1$, $y = 1$, with $p \ne 0$, $\lVert p \rVert < 1$, and all three terms nonzero.
example :
    ‖(1 / 2 : ℂ)‖ < 1 ∧ (1 / 2 : ℂ) ≠ 0 ∧
      ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) (1 + 1) =
        ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) 1 +
          ellipticWeight (1 / 5) (1 / 7) (1 / 3) (1 / 2) 1 *
            ellipticNumber ((1 / 5) * (1 / 3) ^ (2 * (1 : ℂ)))
              ((1 / 7) * (1 / 3) ^ (1 : ℂ)) (1 / 3) (1 / 2) 1 ∧
      ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) (1 + 1) ≠ 0 ∧
      ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) 1 ≠ 0 ∧
      ellipticWeight (1 / 5) (1 / 7) (1 / 3) (1 / 2) 1 *
        ellipticNumber ((1 / 5) * (1 / 3) ^ (2 * (1 : ℂ)))
          ((1 / 7) * (1 / 3) ^ (1 : ℂ)) (1 / 3) (1 / 2) 1 ≠ 0 := by
  have hadd := ellipticNumber_add (by norm_num : ‖(1 / 2 : ℂ)‖ < 1) (by norm_num) (by norm_num)
    (by norm_num) (1 : ℂ) 1
    (qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 2) (by norm_num))
    (qTheta_half_ab_q_pow_ne_zero (m := 0) (by norm_num))
    (qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 3) (by norm_num))
    (qTheta_half_ab_q_pow_ne_zero (m := 1) (by norm_num))
    (qTheta_half_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) (m := 3) (by norm_num))
    (qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 3) (by norm_num))
    (qTheta_half_ab_q_pow_ne_zero (m := 1) (by norm_num))
  have hlhs : ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) (1 + 1) ≠ 0 := by
    rw [show (1 + 1 : ℂ) = (2 : ℕ) by norm_num]
    simpa using witness_ellipticNumber_ne_zero 0 0 2 (by norm_num)
  have h1 : ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) 1 ≠ 0 := by
    simpa using witness_ellipticNumber_ne_zero 0 0 1 (by norm_num)
  have hw : ellipticWeight (1 / 5) (1 / 7) (1 / 3) (1 / 2) 1 ≠ 0 := by
    simpa using witness_ellipticWeight_ne_zero 0 0 1
  have h2 : ellipticNumber ((1 / 5) * (1 / 3) ^ (2 * (1 : ℂ)))
      ((1 / 7) * (1 / 3) ^ (1 : ℂ)) (1 / 3) (1 / 2) 1 ≠ 0 := by
    simpa using witness_ellipticNumber_ne_zero 2 1 1 (by norm_num)
  exact ⟨by norm_num, by norm_num, hadd, hlhs, h1, mul_ne_zero hw h2⟩

-- Non-vacuity witness for `sum_ellipticWeight_eq_ellipticNumber` at $p = 1/2$, $q = 1/3$,
-- $a = 1/5$, $b = 1/7$, and $n = 2$, with $p \ne 0$, $\lVert p \rVert < 1$, and all summands
-- and sum nonzero.
example :
    ‖(1 / 2 : ℂ)‖ < 1 ∧ (1 / 2 : ℂ) ≠ 0 ∧
      ∑ k ∈ Finset.range 2, ellipticWeight (1 / 5) (1 / 7) (1 / 3) (1 / 2) (k : ℂ) =
        ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) (2 : ℕ) ∧
      ellipticWeight (1 / 5) (1 / 7) (1 / 3) (1 / 2) 0 ≠ 0 ∧
      ellipticWeight (1 / 5) (1 / 7) (1 / 3) (1 / 2) 1 ≠ 0 ∧
      ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) (2 : ℕ) ≠ 0 := by
  have hqθ : TauCeti.qTheta (1 / 2 : ℂ) (1 / 3 : ℂ) ≠ 0 := by
    simpa using qTheta_half_q_pow_ne_zero (z := (1 : ℂ)) one_ne_zero (by norm_num)
  have hsum := sum_ellipticWeight_eq_ellipticNumber (a := (1 / 5 : ℂ)) (b := (1 / 7 : ℂ))
    (q := (1 / 3 : ℂ)) (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
    (by norm_num) (by norm_num) (by norm_num) hqθ 2 fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact ⟨qTheta_half_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) (m := 1)
          (by norm_num),
        qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 1) (by norm_num),
        qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 2) (by norm_num),
        qTheta_half_ab_q_pow_ne_zero (m := -1) (by norm_num),
        qTheta_half_ab_q_pow_ne_zero (m := 0) (by norm_num)⟩
    · exact ⟨qTheta_half_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) (m := 3)
          (by norm_num),
        qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 2) (by norm_num),
        qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 3) (by norm_num),
        qTheta_half_ab_q_pow_ne_zero (m := 0) (by norm_num),
        qTheta_half_ab_q_pow_ne_zero (m := 1) (by norm_num)⟩
  have hw0 : ellipticWeight (1 / 5) (1 / 7) (1 / 3) (1 / 2) 0 ≠ 0 := by
    simpa using witness_ellipticWeight_ne_zero 0 0 0
  have hw1 : ellipticWeight (1 / 5) (1 / 7) (1 / 3) (1 / 2) 1 ≠ 0 := by
    simpa using witness_ellipticWeight_ne_zero 0 0 1
  have hn2 : ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) (2 : ℕ) ≠ 0 := by
    simpa using witness_ellipticNumber_ne_zero 0 0 2 (by norm_num)
  exact ⟨by norm_num, by norm_num, hsum, hw0, hw1, hn2⟩

-- Non-vacuity witness for `ellipticNumber_quad_rel` at $p = 1/2$, $q = 1/3$, $a = 1/5$, $b = 1/7$,
-- $r = 1$, $x = 2$, $y = 2$, with $p \ne 0$, $\lVert p \rVert < 1$, and all three terms nonzero.
example :
    ‖(1 / 2 : ℂ)‖ < 1 ∧ (1 / 2 : ℂ) ≠ 0 ∧
      ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) 2 *
          ellipticNumber ((1 / 5) * (1 / 3) ^ (2 * 1 + 2 * 2 - 2 * 2 : ℂ))
            ((1 / 7) * (1 / 3) ^ (1 + 2 - 2 : ℂ)) (1 / 3) (1 / 2) 2 -
        ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) (2 + 1) *
          ellipticNumber ((1 / 5) * (1 / 3) ^ (2 * 1 + 2 * 2 - 2 * 2 : ℂ))
            ((1 / 7) * (1 / 3) ^ (1 + 2 - 2 : ℂ)) (1 / 3) (1 / 2) (2 - 1) =
        ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) (1 + 2 - 2) *
          ellipticNumber ((1 / 5) * (1 / 3) ^ (2 * 2 : ℂ))
            ((1 / 7) * (1 / 3) ^ (2 : ℂ)) (1 / 3) (1 / 2) 1 *
          ellipticWeight ((1 / 5) * (1 / 3) ^ (2 * 1 + 2 * 2 - 2 * 2 : ℂ))
            ((1 / 7) * (1 / 3) ^ (1 + 2 - 2 : ℂ)) (1 / 3) (1 / 2) (2 - 1) ∧
      ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) 2 *
          ellipticNumber ((1 / 5) * (1 / 3) ^ (2 * 1 + 2 * 2 - 2 * 2 : ℂ))
            ((1 / 7) * (1 / 3) ^ (1 + 2 - 2 : ℂ)) (1 / 3) (1 / 2) 2 ≠ 0 ∧
      ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) (2 + 1) *
          ellipticNumber ((1 / 5) * (1 / 3) ^ (2 * 1 + 2 * 2 - 2 * 2 : ℂ))
            ((1 / 7) * (1 / 3) ^ (1 + 2 - 2 : ℂ)) (1 / 3) (1 / 2) (2 - 1) ≠ 0 ∧
      ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) (1 + 2 - 2) *
          ellipticNumber ((1 / 5) * (1 / 3) ^ (2 * 2 : ℂ))
            ((1 / 7) * (1 / 3) ^ (2 : ℂ)) (1 / 3) (1 / 2) 1 *
          ellipticWeight ((1 / 5) * (1 / 3) ^ (2 * 1 + 2 * 2 - 2 * 2 : ℂ))
            ((1 / 7) * (1 / 3) ^ (1 + 2 - 2 : ℂ)) (1 / 3) (1 / 2) (2 - 1) ≠ 0 := by
  have hquad := ellipticNumber_quad_rel (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
    (by norm_num) (by norm_num) (1 : ℂ) 2 2
    (qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 2) (by norm_num))
    (qTheta_half_ab_q_pow_ne_zero (m := 0) (by norm_num))
    (qTheta_half_c_q_pow_ne_zero (c := 5) (by norm_num) (by norm_num) (m := 5) (by norm_num))
    (qTheta_half_c_q_pow_ne_zero (c := 7) (by norm_num) (by norm_num) (m := 4) (by norm_num))
    (qTheta_half_ab_q_pow_ne_zero (m := 2) (by norm_num))
  have hnorm1 : (2 * 1 + 2 * 2 - 2 * 2 : ℂ) = 2 := by norm_num
  have hnorm2 : (1 + 2 - 2 : ℂ) = 1 := by norm_num
  have hnorm3 : (2 - 1 : ℂ) = 1 := by norm_num
  have h1 : ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) 1 ≠ 0 := by
    simpa using witness_ellipticNumber_ne_zero 0 0 1 (by norm_num)
  have h2 : ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) 2 ≠ 0 := by
    simpa using witness_ellipticNumber_ne_zero 0 0 2 (by norm_num)
  have h3 : ellipticNumber (1 / 5) (1 / 7) (1 / 3) (1 / 2) (2 + 1) ≠ 0 := by
    rw [show (2 + 1 : ℂ) = (3 : ℕ) by norm_num]
    simpa using witness_ellipticNumber_ne_zero 0 0 3 (by norm_num)
  have h21 : ellipticNumber ((1 / 5) * (1 / 3) ^ (2 : ℂ)) ((1 / 7) * (1 / 3) ^ (1 : ℂ))
      (1 / 3) (1 / 2) 1 ≠ 0 := by
    simpa using witness_ellipticNumber_ne_zero 2 1 1 (by norm_num)
  have h22 : ellipticNumber ((1 / 5) * (1 / 3) ^ (2 : ℂ)) ((1 / 7) * (1 / 3) ^ (1 : ℂ))
      (1 / 3) (1 / 2) 2 ≠ 0 := by
    simpa using witness_ellipticNumber_ne_zero 2 1 2 (by norm_num)
  have h41 : ellipticNumber ((1 / 5) * (1 / 3) ^ (2 * 2 : ℂ)) ((1 / 7) * (1 / 3) ^ (2 : ℂ))
      (1 / 3) (1 / 2) 1 ≠ 0 := by
    rw [show (2 * 2 : ℂ) = (4 : ℕ) by norm_num]
    simpa using witness_ellipticNumber_ne_zero 4 2 1 (by norm_num)
  have hw21 : ellipticWeight ((1 / 5) * (1 / 3) ^ (2 : ℂ)) ((1 / 7) * (1 / 3) ^ (1 : ℂ))
      (1 / 3) (1 / 2) 1 ≠ 0 := by
    simpa using witness_ellipticWeight_ne_zero 2 1 1
  refine ⟨by norm_num, by norm_num, hquad, ?_, ?_, ?_⟩
  · rw [hnorm1, hnorm2]; exact mul_ne_zero h2 h22
  · rw [hnorm1, hnorm2, hnorm3]; exact mul_ne_zero h3 h21
  · rw [hnorm1, hnorm2, hnorm3]; exact mul_ne_zero (mul_ne_zero h1 h41) hw21

end Witnesses

end PaperLib.EllipticHypergeometric
