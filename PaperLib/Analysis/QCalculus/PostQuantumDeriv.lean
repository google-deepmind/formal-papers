module

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.QCalculus.TwinNumber

/-!
# Post-Quantum $(p, q)$-Derivative, Fibonacci Scaling, and Leibniz Formula

Post-quantum $(p, q)$-differential calculus studies the symmetric two-base difference quotient
$(D_{p,q} f)(x) = \frac{f(px) - f(qx)}{(p - q)x}$ ($x \neq 0$, with $(D_{p,q} f)(0) = f'(0)$)
together with the Fibonacci dilation operator $(L_p f)(x) = f(px)$ and coordinate/real-power
multiplication operators. All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `QCalculus.fibScale`, `QCalculus.coordMul`: Fibonacci scaling $(L_p f)(x) = f(px)$ and
  coordinate multiplication $(X f)(x) = x f(x)$ with iterated evaluation and commutation laws
  (`QCalculus.fibScale_coordMul`, `QCalculus.fibScale_coordMul_iter`).
- `QCalculus.pqDeriv`: the post-quantum $(p, q)$-derivative over any nontrivially normed field,
  recovering Jackson's $q$-derivative at $p = 1$ (`QCalculus.pqDeriv_one_left`) and rescaled
  $q / p$-derivatives via `QCalculus.pqDeriv_eq_qDeriv_div_mul`, with base-exchange symmetry,
  linearity, dilation chain rule (`QCalculus.pqDeriv_comp_mul_left`,
  `QCalculus.pqDeriv_comp_mul_left_of_differentiableAt`), dual $(p, q)$-product, reciprocal, and
  quotient rules, and monomial and iterated monomial power formulas (`QCalculus.pqDeriv_pow`,
  `QCalculus.pqDeriv_iter_pow`, `QCalculus.pqDeriv_iter_pow_eq_pqFactorial_div`).
- Weyl--Fibonacci operator commutation and iterated $(p, q)$-Leibniz rule:
  `QCalculus.pqDeriv_coordMul_of_ne_zero`, `QCalculus.pqDeriv_coordMul_iter_of_ne_zero`,
  `QCalculus.pqDeriv_fibScale_of_ne_zero`, `QCalculus.pqDeriv_fibScale_iter_of_ne_zero`, and
  `QCalculus.pqDeriv_iter_mul_of_ne_zero`.
- `QCalculus.rpowMul`: real-exponent multiplication $(X_m f)(x) = x^m f(x)$ on $(0, \infty)$,
  real-power $(p, q)$-differentiation (`QCalculus.pqDeriv_rpow`, `QCalculus.pqDeriv_iter_rpow`),
  iterated scaling--multiplication triangular-exponent law
  (`QCalculus.rpowMul_fibScale_iter_of_pos`), and the real-exponent Weyl--Fibonacci commutation
  identity (`QCalculus.pqDeriv_rpowMul_of_pos`).

## References

* Lahcen Oussi, *$(p, q)$-analogues of the generalized Touchard polynomials and Stirling
  numbers*, arXiv:2106.12935 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

/-! ### Falling $(p, q)$-factorial products and Fibonacci/coordinate scaling operators -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Falling $(p, q)$-factorial factorization
$[k]_{p,q}! = [k - r]_{p,q}! \prod_{j = 0}^{r - 1} [k - j]_{p,q}$ for $r \le k$ in a commutative
semiring. -/
theorem pqFactorial_eq_mul_prod_pqInt (p q : R) {r k : ℕ} (hrk : r ≤ k) :
    pqFactorial p q k = pqFactorial p q (k - r) * ∏ j ∈ Finset.range r, pqInt p q (k - j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hlt : r < k := Nat.lt_of_succ_le hrk
    rw [ih (Nat.le_of_lt hlt), show k - r = (k - (r + 1)) + 1 by omega, pqFactorial_succ,
      Finset.prod_range_succ, ← show k - r = (k - (r + 1)) + 1 by omega]
    ring

end CommSemiring

section ScalingOperators

variable {R : Type*} [CommMonoid R]

/-- The Fibonacci dilation (scaling) operator $(L_p f)(x) = f(px)$ on `R → R`. -/
def fibScale (p : R) (f : R → R) : R → R := fun x ↦ f (p * x)

theorem fibScale_def (p : R) (f : R → R) : fibScale p f = fun x ↦ f (p * x) := by rfl

@[simp, grind =] theorem fibScale_apply (p : R) (f : R → R) (x : R) :
    fibScale p f x = f (p * x) := by rfl

@[simp] theorem fibScale_one (f : R → R) : fibScale (1 : R) f = f := by ext x; simp

@[simp] theorem fibScale_iter_apply (p : R) (n : ℕ) (f : R → R) (x : R) :
    ((fibScale p)^[n] f) x = f (p ^ n * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', fibScale_apply, ih (p * x), ← mul_assoc, ← pow_succ]

/-- The coordinate multiplication operator $(X f)(x) = x f(x)$ on `R → R`. -/
def coordMul (f : R → R) : R → R := fun x ↦ x * f x

theorem coordMul_def (f : R → R) : coordMul f = fun x ↦ x * f x := by rfl

@[simp, grind =] theorem coordMul_apply (f : R → R) (x : R) : coordMul f x = x * f x := by rfl

@[simp] theorem coordMul_iter_apply (n : ℕ) (f : R → R) (x : R) :
    (coordMul^[n] f) x = x ^ n * f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coordMul_apply, ih, ← mul_assoc, ← pow_succ']

/-- Scaling-coordinate commutation $L_p(X f)(x) = p X(L_p f)(x)$. -/
theorem fibScale_coordMul (p : R) (f : R → R) (x : R) :
    fibScale p (coordMul f) x = p * coordMul (fibScale p f) x := by
  simp only [fibScale_apply, coordMul_apply, mul_assoc]

/-- Iterated scaling-coordinate commutation $L_p(X^k f)(x) = p^k X^k(L_p f)(x)$. -/
theorem fibScale_coordMul_iter (p : R) (k : ℕ) (f : R → R) (x : R) :
    fibScale p (coordMul^[k] f) x = p ^ k * (coordMul^[k] (fibScale p f)) x := by
  simp only [fibScale_apply, coordMul_iter_apply, mul_pow, mul_assoc]

end ScalingOperators

/-! ### Post-quantum $(p, q)$-derivative over nontrivially normed fields -/

section FieldCalculus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The post-quantum $(p, q)$-derivative $(D_{p,q} f)(x) = \frac{f(px) - f(qx)}{(p - q)x}$ for
$x \neq 0$, extended by $(D_{p,q} f)(0) = f'(0)$ at $x = 0$. -/
noncomputable def pqDeriv (p q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  by classical exact if x = 0 then deriv f 0 else (f (p * x) - f (q * x)) / ((p - q) * x)

theorem pqDeriv_def (p q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    pqDeriv p q f x = (by
      classical exact if x = 0 then deriv f 0 else (f (p * x) - f (q * x)) / ((p - q) * x)) := by
  rfl

theorem pqDeriv_of_ne_zero {p q : 𝕜} {f : 𝕜 → 𝕜} {x : 𝕜} (hx : x ≠ 0) :
    pqDeriv p q f x = (f (p * x) - f (q * x)) / ((p - q) * x) := by
  classical simp [pqDeriv_def, hx]

@[simp, grind =] theorem pqDeriv_zero (p q : 𝕜) (f : 𝕜 → 𝕜) : pqDeriv p q f 0 = deriv f 0 := by
  classical simp [pqDeriv_def]

/-- Pointwise congruence for `QCalculus.pqDeriv` away from zero: if `f` and `g` agree at `p * x`
and `q * x`, then their $(p, q)$-derivatives at `x ≠ 0` coincide. -/
theorem pqDeriv_congr_of_ne_zero {p q : 𝕜} {f g : 𝕜 → 𝕜} {x : 𝕜} (hx : x ≠ 0)
    (hp : f (p * x) = g (p * x)) (hq : f (q * x) = g (q * x)) :
    pqDeriv p q f x = pqDeriv p q g x := by
  rw [pqDeriv_of_ne_zero hx, pqDeriv_of_ne_zero hx, hp, hq]

/-- Jackson specialization $D_{1,q} f = D_q f$ for all points $x \in \mathbb{k}$. -/
@[simp, grind =] theorem pqDeriv_one_left (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    pqDeriv 1 q f x = qDeriv q f x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [pqDeriv_of_ne_zero hx, qDeriv_of_ne_zero hx, one_mul]

/-- Ratio reduction $(D_{p,q} f)(x) = (D_{q / p} f)(px)$ valid for every $x \in \mathbb{k}$
whenever $p \neq 0$. -/
theorem pqDeriv_eq_qDeriv_div_mul {p : 𝕜} (hp : p ≠ 0) (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    pqDeriv p q f x = qDeriv (q / p) f (p * x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [pqDeriv_of_ne_zero hx, qDeriv_of_ne_zero (mul_ne_zero hp hx),
      show (q / p) * (p * x) = q * x by rw [← mul_assoc, div_mul_cancel₀ q hp],
      show (1 - q / p) * (p * x) = (p - q) * x by
        rw [← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ q hp]]

/-- Exchange symmetry $(D_{p,q} f)(x) = (D_{q,p} f)(x)$ for all $x \in \mathbb{k}$. -/
theorem pqDeriv_comm (p q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : pqDeriv p q f x = pqDeriv q p f x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [pqDeriv_of_ne_zero hx, pqDeriv_of_ne_zero hx, ← neg_div_neg_eq]; congr 1 <;> ring

/-- Shift identity $f(px) - f(qx) = (p - q) x (D_{p,q} f)(x)$ for all $x \in \mathbb{k}$. -/
theorem sub_apply_mul_eq_mul_pqDeriv (p q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    f (p * x) - f (q * x) = (p - q) * x * pqDeriv p q f x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [pqDeriv_of_ne_zero hx]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [mul_div_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr hpq) hx)]

/-- Constant functions have zero $(p, q)$-derivative everywhere. -/
@[simp] theorem pqDeriv_const (p q c : 𝕜) (x : 𝕜) : pqDeriv p q (fun _ ↦ c) x = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [pqDeriv_of_ne_zero hx]

/-- The $(p, q)$-derivative of `id` is `1` everywhere whenever `p ≠ q`. -/
theorem pqDeriv_id {p q : 𝕜} (hpq : p ≠ q) (x : 𝕜) : pqDeriv p q id x = 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [pqDeriv_of_ne_zero hx, id_eq, id_eq, ← sub_mul]
    exact div_self (mul_ne_zero (sub_ne_zero.mpr hpq) hx)

/-- The $(p, q)$-derivative of `fun t ↦ t` is `1` everywhere whenever `p ≠ q`. -/
theorem pqDeriv_fun_id {p q : 𝕜} (hpq : p ≠ q) (x : 𝕜) : pqDeriv p q (fun t ↦ t) x = 1 :=
  pqDeriv_id hpq x

/-- Additivity of `QCalculus.pqDeriv` away from zero. -/
theorem pqDeriv_add (p q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    pqDeriv p q (fun t ↦ f t + g t) x = pqDeriv p q f x + pqDeriv p q g x := by
  simp only [pqDeriv_of_ne_zero hx]; rw [← add_div]; congr 1; ring

/-- Subtractivity of `QCalculus.pqDeriv` away from zero. -/
theorem pqDeriv_sub (p q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    pqDeriv p q (fun t ↦ f t - g t) x = pqDeriv p q f x - pqDeriv p q g x := by
  simp only [pqDeriv_of_ne_zero hx]; rw [← sub_div]; congr 1; ring

/-- Negation rule for `QCalculus.pqDeriv` away from zero. -/
theorem pqDeriv_neg (p q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    pqDeriv p q (fun t ↦ -f t) x = -pqDeriv p q f x := by
  simp only [pqDeriv_of_ne_zero hx]; rw [← neg_div]; congr 1; ring

/-- Left scalar linearity of `QCalculus.pqDeriv` away from zero. -/
theorem pqDeriv_const_mul (p q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    pqDeriv p q (fun t ↦ c * f t) x = c * pqDeriv p q f x := by
  simp only [pqDeriv_of_ne_zero hx, ← mul_sub, mul_div_assoc']

/-- Left scalar linearity of `QCalculus.pqDeriv` at every point $x \in \mathbb{k}$. -/
theorem pqDeriv_const_mul_everywhere (p q c : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    pqDeriv p q (fun t ↦ c * f t) x = c * pqDeriv p q f x := by
  by_cases hx : x = 0
  · subst hx; simp [deriv_const_mul_field]
  · exact pqDeriv_const_mul p q c f hx

/-- Right scalar linearity of `QCalculus.pqDeriv` away from zero. -/
theorem pqDeriv_mul_const (p q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    pqDeriv p q (fun t ↦ f t * c) x = pqDeriv p q f x * c := by
  simp only [mul_comm _ c]; exact pqDeriv_const_mul p q c f hx

/-- Finite-sum linearity of `QCalculus.pqDeriv` away from zero. -/
theorem pqDeriv_fun_sum {ι : Type*} (s : Finset ι) (p q : 𝕜) (f : ι → 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    pqDeriv p q (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, pqDeriv p q (f i) x := by
  simp only [pqDeriv_of_ne_zero hx, ← Finset.sum_sub_distrib, ← Finset.sum_div]

/-- Dilation chain rule $D_{p,q}(t \mapsto f(ct))(x) = c (D_{p,q} f)(cx)$ for $x \neq 0$. -/
theorem pqDeriv_comp_mul_left (p q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    pqDeriv p q (fun t ↦ f (c * t)) x = c * pqDeriv p q f (c * x) := by
  by_cases hc : c = 0
  · subst hc; simp [pqDeriv_of_ne_zero hx]
  · rw [pqDeriv_of_ne_zero hx, pqDeriv_of_ne_zero (mul_ne_zero hc hx), mul_left_comm c p x,
      mul_left_comm c q x]
    by_cases hpq : p = q
    · subst hpq; simp
    · field_simp [sub_ne_zero.mpr hpq]

/-- Global linear dilation chain rule $D_{p,q}(t \mapsto f(ct))(x) = c (D_{p,q} f)(cx)$ for all
$x \in \mathbb{k}$ when $f$ is differentiable at $0$. -/
theorem pqDeriv_comp_mul_left_of_differentiableAt (p q c : 𝕜) {f : 𝕜 → 𝕜}
    (hf : DifferentiableAt 𝕜 f 0) (x : 𝕜) :
    pqDeriv p q (fun t ↦ f (c * t)) x = c * pqDeriv p q f (c * x) := by
  by_cases hx : x = 0
  · subst hx
    have h0 : HasDerivAt f (deriv f 0) (c * 0) := by simpa using hf.hasDerivAt
    have hc : HasDerivAt (fun t : 𝕜 ↦ c * t) c 0 := by
      simpa using (hasDerivAt_id (0 : 𝕜)).const_mul c
    rw [mul_zero, pqDeriv_zero, pqDeriv_zero]; exact (h0.comp 0 hc).deriv.trans (mul_comm _ _)
  · exact pqDeriv_comp_mul_left p q c f hx

/-- First $(p, q)$-product rule
$D_{p,q}(fg)(x) = (D_{p,q} f)(x)\,g(px) + f(qx)\,(D_{p,q} g)(x)$ for $x \neq 0$. -/
theorem pqDeriv_mul (p q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    pqDeriv p q (fun t ↦ f t * g t) x =
      pqDeriv p q f x * g (p * x) + f (q * x) * pqDeriv p q g x := by
  simp only [pqDeriv_of_ne_zero hx]
  by_cases hpq : p = q
  · subst hpq; simp
  · field_simp [sub_ne_zero.mpr hpq]; ring

/-- Second $(p, q)$-product rule
$D_{p,q}(fg)(x) = (D_{p,q} f)(x)\,g(qx) + f(px)\,(D_{p,q} g)(x)$ for $x \neq 0$. -/
theorem pqDeriv_mul' (p q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    pqDeriv p q (fun t ↦ f t * g t) x =
      pqDeriv p q f x * g (q * x) + f (p * x) * pqDeriv p q g x := by
  rw [pqDeriv_comm, pqDeriv_mul q p f g hx, pqDeriv_comm q p f, pqDeriv_comm q p g]

/-- Reciprocal rule $D_{p,q}(1 / f)(x) = -(D_{p,q} f)(x) / (f(px) f(qx))$ away from zero. -/
theorem pqDeriv_inv (p q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) (hfpx : f (p * x) ≠ 0)
    (hfqx : f (q * x) ≠ 0) :
    pqDeriv p q (fun t ↦ (f t)⁻¹) x = -pqDeriv p q f x / (f (p * x) * f (q * x)) := by
  rw [pqDeriv_of_ne_zero hx, pqDeriv_of_ne_zero hx, inv_sub_inv hfpx hfqx, div_div, neg_div,
    div_div]; ring

/-- First $(p, q)$-quotient rule away from zero. -/
theorem pqDeriv_div (p q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) (hgpx : g (p * x) ≠ 0)
    (hgqx : g (q * x) ≠ 0) : pqDeriv p q (fun t ↦ f t / g t) x =
      (pqDeriv p q f x * g (q * x) - f (q * x) * pqDeriv p q g x) / (g (p * x) * g (q * x)) := by
  simp only [pqDeriv_of_ne_zero hx]; rw [div_sub_div _ _ hgpx hgqx]
  by_cases hpq : p = q
  · subst hpq; simp
  · field_simp [sub_ne_zero.mpr hpq]; ring

/-- Second $(p, q)$-quotient rule away from zero. -/
theorem pqDeriv_div' (p q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) (hgpx : g (p * x) ≠ 0)
    (hgqx : g (q * x) ≠ 0) : pqDeriv p q (fun t ↦ f t / g t) x =
      (pqDeriv p q f x * g (p * x) - f (p * x) * pqDeriv p q g x) / (g (p * x) * g (q * x)) := by
  simp only [pqDeriv_of_ne_zero hx]; rw [div_sub_div _ _ hgpx hgqx]
  by_cases hpq : p = q
  · subst hpq; simp
  · field_simp [sub_ne_zero.mpr hpq]; ring

/-- Monomial differentiation $D_{p,q}(t \mapsto t^k)(x) = [k]_{p,q} x^{k - 1}$ for $p \neq q$. -/
theorem pqDeriv_pow {p q : 𝕜} (hpq : p ≠ q) (k : ℕ) (x : 𝕜) :
    pqDeriv p q (fun t ↦ t ^ k) x = pqInt p q k * x ^ (k - 1) := by
  by_cases hx : x = 0
  · subst hx; rcases k with _ | _ | k <;> simp
  · rw [pqDeriv_of_ne_zero hx, pqInt_eq_sub_div hpq]
    rcases k with _ | k
    · simp
    · rw [Nat.succ_sub_one, mul_pow, mul_pow, pow_succ (a := x) k]
      field_simp [sub_ne_zero.mpr hpq]

/-- Iterated monomial differentiation $D_{p,q}^r(t \mapsto t^k)(x)$ for $p \neq q$. -/
theorem pqDeriv_iter_pow {p q : 𝕜} (hpq : p ≠ q) (r k : ℕ) (x : 𝕜) :
    ((pqDeriv p q)^[r] (fun t ↦ t ^ k)) x =
      if r ≤ k then (∏ j ∈ Finset.range r, pqInt p q (k - j)) * x ^ (k - r) else 0 := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', show (pqDeriv p q)^[r] (fun t ↦ t ^ k) =
      fun t ↦ if r ≤ k then (∏ j ∈ Finset.range r, pqInt p q (k - j)) * t ^ (k - r) else 0 from
      funext (ih ·)]
    by_cases hr1 : r + 1 ≤ k
    · have hr : r ≤ k := Nat.le_of_succ_le hr1
      simp only [hr, hr1, ↓reduceIte, pqDeriv_const_mul_everywhere, pqDeriv_pow hpq,
        Finset.prod_range_succ, Nat.sub_sub]; ring
    · by_cases hr : r ≤ k
      · obtain rfl : r = k := (by omega); simp [hr1]
      · simp [hr, hr1]

/-- Iterated monomial differentiation for $r \le k$ in falling $(p, q)$-product form. -/
theorem pqDeriv_iter_pow_of_le {p q : 𝕜} (hpq : p ≠ q) {r k : ℕ} (hrk : r ≤ k) (x : 𝕜) :
    ((pqDeriv p q)^[r] (fun t ↦ t ^ k)) x =
      (∏ j ∈ Finset.range r, pqInt p q (k - j)) * x ^ (k - r) := by
  simp [pqDeriv_iter_pow hpq, hrk]

/-- Top-order monomial derivative $D_{p,q}^k(t \mapsto t^k)(x) = [k]_{p,q}!$ for $p \neq q$. -/
theorem pqDeriv_iter_pow_self {p q : 𝕜} (hpq : p ≠ q) (k : ℕ) (x : 𝕜) :
    ((pqDeriv p q)^[k] (fun t ↦ t ^ k)) x = pqFactorial p q k := by
  rw [pqDeriv_iter_pow_of_le hpq le_rfl, Nat.sub_self, pow_zero, mul_one,
    pqFactorial_eq_mul_prod_pqInt p q le_rfl, Nat.sub_self, pqFactorial_zero, one_mul]

/-- Iterated monomial differentiation in $(p, q)$-factorial quotient form when $r \le k$ and
$[k - r]_{p,q}! \neq 0$. -/
theorem pqDeriv_iter_pow_eq_pqFactorial_div {p q : 𝕜} (hpq : p ≠ q) {r k : ℕ} (hrk : r ≤ k)
    (hfac : pqFactorial p q (k - r) ≠ 0) (x : 𝕜) : ((pqDeriv p q)^[r] (fun t ↦ t ^ k)) x =
      (pqFactorial p q k / pqFactorial p q (k - r)) * x ^ (k - r) := by
  rw [pqDeriv_iter_pow_of_le hpq hrk, pqFactorial_eq_mul_prod_pqInt p q hrk,
    mul_div_cancel_left₀ _ hfac]

/-! ### Weyl--Fibonacci commutation relations and iterated $(p, q)$-Leibniz rule -/

/-- Weyl--Fibonacci commutation $(D_{p,q} X f)(x) = q (X D_{p,q} f)(x) + (L_p f)(x)$ for
$p \neq q$ and $x \neq 0$. -/
theorem pqDeriv_coordMul_of_ne_zero {p q : 𝕜} (hpq : p ≠ q) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    pqDeriv p q (coordMul f) x = q * coordMul (pqDeriv p q f) x + fibScale p f x := by
  rw [coordMul_def, pqDeriv_mul p q (fun t ↦ t) f hx, pqDeriv_fun_id hpq x, coordMul_apply,
    fibScale_apply]; ring

/-- Higher-power Weyl--Fibonacci commutation
$(D_{p,q} X^k f)(x) = q^k (X^k D_{p,q} f)(x) + [k]_{p,q} x^{k - 1} (L_p f)(x)$ for $p \neq q$
and $x \neq 0$. -/
theorem pqDeriv_coordMul_iter_of_ne_zero {p q : 𝕜} (hpq : p ≠ q) (k : ℕ) (f : 𝕜 → 𝕜) {x : 𝕜}
    (hx : x ≠ 0) : pqDeriv p q (coordMul^[k] f) x =
      q ^ k * (coordMul^[k] (pqDeriv p q f)) x + pqInt p q k * x ^ (k - 1) * fibScale p f x := by
  rw [show coordMul^[k] f = fun t ↦ t ^ k * f t from funext (coordMul_iter_apply k f),
    pqDeriv_mul p q (fun t ↦ t ^ k) f hx, pqDeriv_pow hpq k x, coordMul_iter_apply,
    fibScale_apply, mul_pow]; ring

/-- Commutation $(D_{p,q} L_p f)(x) = p (L_p D_{p,q} f)(x)$ for $x \neq 0$. -/
theorem pqDeriv_fibScale_of_ne_zero (p q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    pqDeriv p q (fibScale p f) x = p * fibScale p (pqDeriv p q f) x :=
  pqDeriv_comp_mul_left p q p f hx

/-- Iterated scaling commutation $(D_{p,q} L_p^n f)(x) = p^n (L_p^n D_{p,q} f)(x)$ for $p \neq 0$
and $x \neq 0$. -/
theorem pqDeriv_fibScale_iter_of_ne_zero {p : 𝕜} (hp : p ≠ 0) (q : 𝕜) (n : ℕ) (f : 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    pqDeriv p q ((fibScale p)^[n] f) x = p ^ n * ((fibScale p)^[n] (pqDeriv p q f)) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pqDeriv_fibScale_of_ne_zero p q _ hx, fibScale_apply,
      ih (mul_ne_zero hp hx), fibScale_iter_apply, Function.iterate_succ_apply', fibScale_apply,
      fibScale_iter_apply, ← mul_assoc (p ^ n) p x, ← pow_succ, pow_succ']; ring

/-- Iterated $(p, q)$-Leibniz product rule for $p \neq 0$, $q \neq 0$, and $x \neq 0$:
$(D_{p,q}^n(fg))(x) = \sum_{k = 0}^n \binom{n}{k}_{p,q} (D_{p,q}^{n - k} f)(p^k x)
(D_{p,q}^k g)(q^{n - k} x)$. -/
theorem pqDeriv_iter_mul_of_ne_zero {p q : 𝕜} (hp : p ≠ 0) (hq : q ≠ 0) (n : ℕ)
    (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    ((pqDeriv p q)^[n] (fun t ↦ f t * g t)) x =
      ∑ k ∈ Finset.range (n + 1),
        pqBinom p q n k * ((pqDeriv p q)^[n - k] f) (p ^ k * x) *
          ((pqDeriv p q)^[k] g) (q ^ (n - k) * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let S : 𝕜 → 𝕜 := fun y ↦ ∑ k ∈ Finset.range (n + 1),
      pqBinom p q n k * ((pqDeriv p q)^[n - k] f) (p ^ k * y) *
        ((pqDeriv p q)^[k] g) (q ^ (n - k) * y)
    rw [Function.iterate_succ_apply',
      pqDeriv_congr_of_ne_zero (g := S) hx (ih (mul_ne_zero hp hx)) (ih (mul_ne_zero hq hx)),
      pqDeriv_fun_sum _ p q _ hx]
    let A : ℕ → 𝕜 := fun k ↦ p ^ k * pqBinom p q n k *
      ((pqDeriv p q)^[n + 1 - k] f) (p ^ k * x) * ((pqDeriv p q)^[k] g) (q ^ (n + 1 - k) * x)
    let B : ℕ → 𝕜 := fun k ↦ q ^ (n - k) * pqBinom p q n k *
      ((pqDeriv p q)^[n - k] f) (p ^ (k + 1) * x) * ((pqDeriv p q)^[k + 1] g) (q ^ (n - k) * x)
    have hstep : ∀ k ∈ Finset.range (n + 1),
        pqDeriv p q (fun y ↦ pqBinom p q n k * ((pqDeriv p q)^[n - k] f) (p ^ k * y) *
          ((pqDeriv p q)^[k] g) (q ^ (n - k) * y)) x = A k + B k := by
      intro k hk
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n - k + 1 = n + 1 - k := by omega
      rw [show (fun y ↦ pqBinom p q n k * ((pqDeriv p q)^[n - k] f) (p ^ k * y) *
            ((pqDeriv p q)^[k] g) (q ^ (n - k) * y)) =
          fun y ↦ pqBinom p q n k * (((pqDeriv p q)^[n - k] f) (p ^ k * y) *
            ((pqDeriv p q)^[k] g) (q ^ (n - k) * y)) from funext fun _ ↦ mul_assoc _ _ _,
        pqDeriv_const_mul _ _ _ _ hx, pqDeriv_mul' _ _ _ _ hx,
        pqDeriv_comp_mul_left _ _ (p ^ k) _ hx, pqDeriv_comp_mul_left _ _ (q ^ (n - k)) _ hx,
        ← Function.iterate_succ_apply' (pqDeriv p q) (n - k) f,
        ← Function.iterate_succ_apply' (pqDeriv p q) k g,
        Nat.succ_eq_add_one, Nat.succ_eq_add_one, hsub,
        show p ^ k * (p * x) = p ^ (k + 1) * x by rw [← mul_assoc, ← pow_succ],
        show q ^ (n - k) * (q * x) = q ^ (n + 1 - k) * x by rw [← mul_assoc, ← pow_succ, hsub]]
      dsimp only [A, B]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hAn1 : A (n + 1) = 0 := by simp [A]
    have hAsplit : ∑ k ∈ Finset.range (n + 1), A k =
        (∑ k ∈ Finset.range (n + 1), A (k + 1)) + A 0 := by
      calc ∑ k ∈ Finset.range (n + 1), A k
          = ∑ k ∈ Finset.range (n + 1), A k + A (n + 1) := by rw [hAn1, add_zero]
        _ = ∑ k ∈ Finset.range (n + 2), A k := (Finset.sum_range_succ A (n + 1)).symm
        _ = (∑ k ∈ Finset.range (n + 1), A (k + 1)) + A 0 := Finset.sum_range_succ' A (n + 1)
    rw [hAsplit, add_right_comm, ← Finset.sum_add_distrib]
    symm; rw [Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [A, B]; rw [Nat.succ_sub_succ_eq_sub, pqBinom_succ_succ]; ring
    · simp [A]

end FieldCalculus

/-! ### Real-power multiplication and $(p, q)$-calculus on the positive half-line $(0, \infty)$ -/

section RealHalfLine

/-- The real-exponent coordinate multiplication operator $(X_m f)(x) = x^m f(x)$ on `ℝ → ℝ`. -/
noncomputable def rpowMul (m : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun x ↦ x ^ m * f x

theorem rpowMul_def (m : ℝ) (f : ℝ → ℝ) : rpowMul m f = fun x ↦ x ^ m * f x := by rfl

@[simp, grind =] theorem rpowMul_apply (m : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rpowMul m f x = x ^ m * f x := by rfl

theorem rpowMul_zero (f : ℝ → ℝ) : rpowMul 0 f = f := by ext x; simp

/-- Additive composition law $X_{a + b} f(x) = X_a(X_b f)(x)$ on $(0, \infty)$. -/
theorem rpowMul_add_of_pos (a b : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    rpowMul (a + b) f x = rpowMul a (rpowMul b f) x := by
  rw [rpowMul_apply, rpowMul_apply, rpowMul_apply, Real.rpow_add hx, mul_assoc]

/-- Inverse cancellation $X_{-m}(X_m f)(x) = f(x)$ on $(0, \infty)$. -/
theorem rpowMul_neg_cancel_of_pos (m : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    rpowMul (-m) (rpowMul m f) x = f x := by
  rw [← rpowMul_add_of_pos (-m) m f hx, neg_add_cancel, rpowMul_apply, Real.rpow_zero, one_mul]

/-- Compatibility of `QCalculus.rpowMul` at natural-number exponents with `QCalculus.coordMul`. -/
theorem rpowMul_natCast (n : ℕ) (f : ℝ → ℝ) : rpowMul (n : ℝ) f = coordMul^[n] f := by ext x; simp

/-- Real-power differentiation $D_{p,q}(t \mapsto t^m)(x) = [m]_{p,q} x^{m - 1}$ on $(0, \infty)$
for $p, q > 0$ with $p \neq q$. -/
theorem pqDeriv_rpow {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (m : ℝ) {x : ℝ}
    (hx : 0 < x) : pqDeriv p q (fun t ↦ t ^ m) x = pqNumber p q m * x ^ (m - 1) := by
  rw [pqDeriv_of_ne_zero hx.ne', pqNumber_def, Real.mul_rpow hp.le hx.le,
    Real.mul_rpow hq.le hx.le, ← sub_mul, Real.rpow_sub_one hx.ne']
  field_simp [sub_ne_zero.mpr hpq]

/-- Iterated real-power differentiation
$D_{p,q}^n(t \mapsto t^m)(x) = \bigl(\prod_{j = 0}^{n - 1} [m - j]_{p,q}\bigr) x^{m - n}$ on
$(0, \infty)$ for $p, q > 0$ with $p \neq q$. -/
theorem pqDeriv_iter_rpow {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (n : ℕ) (m : ℝ)
    {x : ℝ} (hx : 0 < x) : ((pqDeriv p q)^[n] (fun t ↦ t ^ m)) x =
      (∏ j ∈ Finset.range n, pqNumber p q (m - j)) * x ^ (m - n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let g : ℝ → ℝ := fun t ↦ (∏ j ∈ Finset.range n, pqNumber p q (m - j)) * t ^ (m - n)
    rw [Function.iterate_succ_apply',
      pqDeriv_congr_of_ne_zero (g := g) hx.ne' (ih (mul_pos hp hx)) (ih (mul_pos hq hx)),
      pqDeriv_const_mul _ _ _ _ hx.ne', pqDeriv_rpow hp hq hpq (m - n) hx,
      Finset.prod_range_succ, Nat.cast_succ, show m - ((n : ℝ) + 1) = m - n - 1 by ring]; ring

/-- Commutation $L_p(X_m f)(x) = p^m X_m(L_p f)(x)$ on $(0, \infty)$ for $p > 0$. -/
theorem fibScale_rpowMul_of_pos {p : ℝ} (hp : 0 < p) (m : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    fibScale p (rpowMul m f) x = p ^ m * rpowMul m (fibScale p f) x := by
  rw [fibScale_apply, rpowMul_apply, rpowMul_apply, fibScale_apply, Real.mul_rpow hp.le hx.le,
    mul_assoc]

/-- Iterated scaling commutation $L_p^n(X_m f)(x) = p^{n m} X_m(L_p^n f)(x)$ on $(0, \infty)$ for
$p > 0$. -/
theorem fibScale_iter_rpowMul_of_pos {p : ℝ} (hp : 0 < p) (n : ℕ) (m : ℝ) (f : ℝ → ℝ) {x : ℝ}
    (hx : 0 < x) : ((fibScale p)^[n] (rpowMul m f)) x =
      p ^ ((n : ℝ) * m) * rpowMul m ((fibScale p)^[n] f) x := by
  rw [fibScale_iter_apply, rpowMul_apply, rpowMul_apply, fibScale_iter_apply,
    Real.mul_rpow (pow_nonneg hp.le n) hx.le, ← Real.rpow_natCast p n, ← Real.rpow_mul hp.le,
    mul_assoc]

/-- Triangular-exponent evaluation $((X_m L_p)^n f)(x) = p^{m \binom{n}{2}} x^{n m} f(p^n x)$ on
$(0, \infty)$ for $p > 0$. -/
theorem rpowMul_fibScale_iter_of_pos {p : ℝ} (hp : 0 < p) (m : ℝ) (n : ℕ) (f : ℝ → ℝ) {x : ℝ}
    (hx : 0 < x) : ((fun g ↦ rpowMul m (fibScale p g))^[n] f) x =
      p ^ (m * (Nat.choose n 2 : ℝ)) * x ^ ((n : ℝ) * m) * f (p ^ n * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', rpowMul_apply, fibScale_apply, ih (mul_pos hp hx),
      Real.mul_rpow hp.le hx.le, ← mul_assoc (p ^ n) p x, ← pow_succ,
      show x ^ m * (p ^ (m * (Nat.choose n 2 : ℝ)) * (p ^ ((n : ℝ) * m) * x ^ ((n : ℝ) * m)) *
          f (p ^ (n + 1) * x)) =
        (p ^ (m * (Nat.choose n 2 : ℝ)) * p ^ ((n : ℝ) * m)) *
          (x ^ m * x ^ ((n : ℝ) * m)) * f (p ^ (n + 1) * x) by ring,
      ← Real.rpow_add hp, ← Real.rpow_add hx, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.cast_add, Nat.cast_succ]
    congr 2 <;> (congr 1; ring)

/-- Real-exponent Weyl--Fibonacci commutation
$(D_{p,q} X_m f)(x) = q^m (X_m D_{p,q} f)(x) + [m]_{p,q} (X_{m - 1} L_p f)(x)$ on $(0, \infty)$
for $p, q > 0$ with $p \neq q$. -/
theorem pqDeriv_rpowMul_of_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (m : ℝ)
    (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) : pqDeriv p q (rpowMul m f) x =
      q ^ m * rpowMul m (pqDeriv p q f) x +
        pqNumber p q m * rpowMul (m - 1) (fibScale p f) x := by
  rw [rpowMul_def, pqDeriv_mul p q (fun t ↦ t ^ m) f hx.ne', pqDeriv_rpow hp hq hpq m hx,
    Real.mul_rpow hq.le hx.le, rpowMul_apply, rpowMul_apply, fibScale_apply]; ring

end RealHalfLine

end QCalculus
