module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.GroupTheory.OrderOfElement.PPart

/-!
# Primary Multiplicative Orders, Canonical $p$-Part Decomposition, and Permutation Cycles

This module develops the local $p$-primary arithmetic of finite-order elements in arbitrary monoids,
diagonal matrices, and symmetric groups. For a prime $p$ and $n \in \mathbb{N}$,
`Nat.primePartHalfTotient p n` is the half-totient $\lfloor \varphi(\mathrm{ordProj}[p]\, n) / 2
\rfloor$, satisfying $2\,\mathrm{primePartHalfTotient}(p, n) = \varphi(\mathrm{ordProj}[p]\, n)$
and is strictly positive whenever an odd prime $p > 2$ divides $n \ne 0$. For finite-order tuples
and diagonal matrices of order $n \ne 0$ on a nonempty finite index type, at least one entry attains
the maximal $p$-primary order $\mathrm{ordProj}[p]\, n$, while commuting finite-order elements obey
ultrametric prime-multiplicity bounds.

Using Chinese Remainder Theorem exponents `Nat.pPartExp` and `Nat.pComplPartExp`, every element $z$
of any monoid $M$ (including rings with zero such as $\mathbb{C}$ or $\mathbb{Z}/m\mathbb{Z}$)
admits commuting power factors `Monoid.pPart p z` and `Monoid.pComplPart p z`. When $p$ is prime
and $z$ has finite order, they multiply to $z$, have exact orders
$\mathrm{ordProj}[p](\mathrm{orderOf}(z))$ and $\mathrm{ordCompl}[p](\mathrm{orderOf}(z))$, are
primitive roots of unity in commutative monoids,
are nonzero in nontrivial monoids with zero, and agree in any group with `TauCeti.pPart` and
`TauCeti.pFreePart` (`Monoid.pPart_eq_tauCeti_pPart`, `Monoid.pComplPart_eq_pFreePart`). Finally,
`Equiv.Perm.cycleLength` packages the minimal period of a permutation at a point together with its
periodicity and order-divisibility API.

## Main declarations

- `Nat.primePartHalfTotient`: half-totient $\lfloor \varphi(\mathrm{ordProj}[p]\, n) / 2 \rfloor$,
  parity identity `Nat.two_mul_primePartHalfTotient_eq_totient`, explicit formula
  `Nat.primePartHalfTotient_eq_pow_mul_pred_div_two`, and positivity `Nat.primePartHalfTotient_pos`.
- `RingHom.orderOf_map`, `RingHom.orderOf_iterate`, `Matrix.isOfFinOrder_diagonal_iff`,
  `Matrix.orderOf_diagonal`, `Monoid.exists_ordProj_orderOf_eq_of_orderOf_eq`,
  `Matrix.exists_ordProj_orderOf_eq_of_orderOf_diagonal_eq`,
  `Commute.factorization_orderOf_mul_le_max`,
  `Commute.factorization_orderOf_mul_eq_right_of_eq_zero`,
  `Commute.ordProj_orderOf_mul_eq_right_of_eq_zero`,
  `Commute.ordProj_orderOf_mul_eq_right_of_coprime`:
  preservation, diagonal realization, and ultrametric behavior of $p$-primary orders.
- `Nat.pPartExp`, `Nat.pComplPartExp`, `Monoid.pPart`, `Monoid.pComplPart`: canonical Chinese
  Remainder Theorem exponents and monoid primary parts, with multiplicative decomposition
  `Monoid.pComplPart_mul_pPart_eq_self`, primitive-root characterizations
  `Monoid.isPrimitiveRoot_pPart` and `Monoid.isPrimitiveRoot_pComplPart`, non-vanishing
  `Monoid.pPart_ne_zero` and `Monoid.pComplPart_ne_zero`, and `TauCeti` bridges
  `Monoid.pComplPart_eq_pFreePart` and `Monoid.pPart_eq_tauCeti_pPart`.
- `Equiv.Perm.cycleLength`: minimal cycle period of a permutation at a point, periodicity
  equivalence `Equiv.Perm.pow_apply_eq_self_iff_cycleLength_dvd`, and order divisibility
  `Equiv.Perm.cycleLength_dvd_orderOf`.
-/

public section

section PrimaryOrder

namespace Nat

private lemma factorization_pow_mul_of_not_dvd {p a q : ℕ} (hp : p.Prime) (hq : q ≠ 0)
    (hpq : ¬ p ∣ q) : (p ^ a * q).factorization p = a := by
  rw [Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hq, add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpq,
    add_zero]

/-- For a prime $p$ and $n \ne 0$, $(n.\mathrm{factorization}\,p,\, \mathrm{ordCompl}[p]\,n)$ is the
unique pair $(a, q) \in \mathbb{N} \times \mathbb{N}$ with $p \nmid q$ and $n = p^a q$. -/
theorem existsUnique_pow_mul_of_not_dvd {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ∃! aq : ℕ × ℕ, ¬ p ∣ aq.2 ∧ n = p ^ aq.1 * aq.2 := by
  refine ⟨(n.factorization p, ordCompl[p] n),
    ⟨Nat.not_dvd_ordCompl hp hn, (Nat.ordProj_mul_ordCompl_eq_self n p).symm⟩, ?_⟩
  rintro ⟨a, q⟩ ⟨hpq, hnaq⟩
  dsimp only at hpq hnaq
  have hq : q ≠ 0 := fun h0 ↦ hn (by rw [hnaq, h0, mul_zero])
  have ha : a = n.factorization p := by rw [hnaq, factorization_pow_mul_of_not_dvd hp hq hpq]
  subst ha
  have hq_eq : q = ordCompl[p] n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos)
    rw [← hnaq, Nat.ordProj_mul_ordCompl_eq_self]
  exact Prod.ext rfl hq_eq

/-- The half-totient $\lfloor \varphi(\mathrm{ordProj}[p]\, n) / 2 \rfloor$ of the $p$-primary part
of $n$. -/
def primePartHalfTotient (p n : ℕ) : ℕ := (ordProj[p] n).totient / 2

/-- Definitional unfolding of `Nat.primePartHalfTotient`. -/
theorem primePartHalfTotient_def (p n : ℕ) :
    primePartHalfTotient p n = (ordProj[p] n).totient / 2 := by rfl

/-- At $n = 0$, `Nat.primePartHalfTotient p 0 = 0`. -/
@[simp, grind =]
theorem primePartHalfTotient_zero (p : ℕ) : primePartHalfTotient p 0 = 0 := by
  simp [primePartHalfTotient_def]

/-- At $n = 1$, `Nat.primePartHalfTotient p 1 = 0`. -/
@[simp, grind =]
theorem primePartHalfTotient_one (p : ℕ) : primePartHalfTotient p 1 = 0 := by
  simp [primePartHalfTotient_def]

/-- When $p \nmid n$, the $p$-primary projection is $1$ and `Nat.primePartHalfTotient p n = 0`. -/
theorem primePartHalfTotient_eq_zero_of_not_dvd {p n : ℕ} (hpn : ¬ p ∣ n) :
    primePartHalfTotient p n = 0 := by
  simp [primePartHalfTotient_def, Nat.factorization_eq_zero_of_not_dvd hpn]

/-- For a prime $p$, $a \in \mathbb{N}$, and $q \ne 0$ with $p \nmid q$,
`Nat.primePartHalfTotient p (p ^ a * q) = (p ^ a).totient / 2`. -/
theorem primePartHalfTotient_pow_mul_of_not_dvd {p a q : ℕ} (hp : p.Prime) (hq : q ≠ 0)
    (hpq : ¬ p ∣ q) : primePartHalfTotient p (p ^ a * q) = (p ^ a).totient / 2 := by
  rw [primePartHalfTotient_def, factorization_pow_mul_of_not_dvd hp hq hpq]

/-- For an odd prime $p > 2$ and $\ell > 0$, $\varphi(p^\ell)$ is even:
$2 (\varphi(p^\ell) / 2) = \varphi(p^\ell)$. -/
theorem two_mul_totient_prime_pow_div_two {p ℓ : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hℓ : 0 < ℓ) :
    2 * ((p ^ ℓ).totient / 2) = (p ^ ℓ).totient := by
  have heven : Even ((p ^ ℓ).totient) := by
    rw [Nat.totient_prime_pow hp hℓ]
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (ne_of_gt hp2)
    exact Even.mul_left ⟨k, by omega⟩ _
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)

/-- For an odd prime $p > 2$ dividing $n \ne 0$,
$2 \cdot \mathrm{primePartHalfTotient}(p, n) = \varphi(\mathrm{ordProj}[p]\, n)$. -/
theorem two_mul_primePartHalfTotient_eq_totient {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : n ≠ 0) (hpn : p ∣ n) : 2 * primePartHalfTotient p n = (ordProj[p] n).totient :=
  two_mul_totient_prime_pow_div_two hp hp2 (hp.factorization_pos_of_dvd hn hpn)

/-- Explicit formula $\mathrm{primePartHalfTotient}(p, n) = p^{v_p(n) - 1} (p - 1) / 2$ when a prime
$p$ divides $n \ne 0$. -/
theorem primePartHalfTotient_eq_pow_mul_pred_div_two {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hpn : p ∣ n) : primePartHalfTotient p n = (p ^ (n.factorization p - 1) * (p - 1)) / 2 := by
  rw [primePartHalfTotient_def, Nat.totient_prime_pow hp (hp.factorization_pos_of_dvd hn hpn)]

/-- For an odd prime $p > 2$ dividing $n \ne 0$, `Nat.primePartHalfTotient p n` is positive. -/
theorem primePartHalfTotient_pos {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn : n ≠ 0)
    (hpn : p ∣ n) : 0 < primePartHalfTotient p n := by
  rw [primePartHalfTotient_eq_pow_mul_pred_div_two hp hn hpn, Nat.div_pos_iff]
  have hp_pow : 1 ≤ p ^ (n.factorization p - 1) := Nat.one_le_pow _ _ hp.pos
  have hp_sub : 2 ≤ p - 1 := by omega
  exact ⟨by decide, by nlinarith⟩

/-- Active positive witness: at $(p, n) = (3, 18)$, $\mathrm{ordProj}[3]\,18 = 9$ and
`Nat.primePartHalfTotient 3 18 = 3`. -/
theorem primePartHalfTotient_three_eighteen : primePartHalfTotient 3 18 = 3 := by
  rw [primePartHalfTotient_eq_pow_mul_pred_div_two prime_three (by decide) (by decide)]
  have hfac : (18 : ℕ).factorization 3 = 2 := by
    have h18 : (18 : ℕ) = 3 ^ 2 * 2 := rfl
    rw [h18, factorization_pow_mul_of_not_dvd prime_three (by decide) (by decide)]
  rw [hfac]; decide

/-- Sharpness of $2 < p$ in `Nat.primePartHalfTotient_pos`: $2 \mid 18$, yet
`Nat.primePartHalfTotient 2 18 = 0`. -/
theorem primePartHalfTotient_two_eighteen : primePartHalfTotient 2 18 = 0 := by
  rw [primePartHalfTotient_eq_pow_mul_pred_div_two prime_two (by decide) (by decide)]
  have hfac : (18 : ℕ).factorization 2 = 1 := by
    have h18 : (18 : ℕ) = 2 ^ 1 * 9 := rfl
    rw [h18, factorization_pow_mul_of_not_dvd prime_two (by decide) (by decide)]
  rw [hfac]; decide

end Nat

namespace Monoid

/-- If $x^n = 1$ with $n \ne 0$, then
$\mathrm{ordProj}[p](\mathrm{orderOf}(x)) \mid \mathrm{ordProj}[p]\, n$. -/
theorem ordProj_orderOf_dvd_of_pow_eq_one {M : Type*} [Monoid M] {p n : ℕ} {x : M}
    (hn : n ≠ 0) (hx : x ^ n = 1) : ordProj[p] (orderOf x) ∣ ordProj[p] n :=
  Nat.ordProj_dvd_ordProj_of_dvd hn (orderOf_dvd_of_pow_eq_one hx) p

/-- If $\mathrm{orderOf}(x) \mid n$ with $n \ne 0$, then
$(\mathrm{orderOf}(x)).\mathrm{factorization}(p) \le n.\mathrm{factorization}(p)$. -/
theorem factorization_orderOf_le_of_orderOf_dvd {M : Type*} [Monoid M] {p n : ℕ} {x : M}
    (hn : n ≠ 0) (hdvd : orderOf x ∣ n) : (orderOf x).factorization p ≤ n.factorization p :=
  (Nat.factorization_le_iff_dvd (fun h0 ↦ hn (zero_dvd_iff.mp (h0 ▸ hdvd))) hn).mpr hdvd p

/-- If $t : I \to M$ has finite order $n = \mathrm{orderOf}(t) \ne 0$ on a nonempty finite type $I$
into a monoid $M$, then for every prime $p$ some index $j \in I$ attains maximal $p$-primary order
$\mathrm{ordProj}[p](\mathrm{orderOf}(t_j)) = \mathrm{ordProj}[p]\, n$. -/
theorem exists_ordProj_orderOf_eq_of_orderOf_eq {I M : Type*} [Finite I] [Nonempty I] [Monoid M]
    {p n : ℕ} (hp : p.Prime) {t : I → M} (hn : n ≠ 0) (ht : orderOf t = n) :
    ∃ j : I, ordProj[p] (orderOf (t j)) = ordProj[p] n := by
  cases nonempty_fintype I
  by_contra! hne
  have hlt : ∀ j : I, (orderOf (t j)).factorization p < n.factorization p := fun j ↦
    lt_of_le_of_ne
      (factorization_orderOf_le_of_orderOf_dvd hn (ht ▸ orderOf_apply_dvd_orderOf j))
      fun heq ↦ hne j (by rw [heq])
  obtain ⟨j₀⟩ := ‹Nonempty I›
  have hvp_pos : 0 < n.factorization p := (Nat.zero_le _).trans_lt (hlt j₀)
  let m : ℕ := p ^ (n.factorization p - 1) * ordCompl[p] n
  have hm_dvd : ∀ j : I, orderOf (t j) ∣ m := fun j ↦ by
    rw [← Nat.ordProj_mul_ordCompl_eq_self (orderOf (t j)) p]
    exact mul_dvd_mul (Nat.pow_dvd_pow p (Nat.le_sub_one_of_lt (hlt j)))
      (Nat.ordCompl_dvd_ordCompl_of_dvd (ht ▸ orderOf_apply_dvd_orderOf j) p)
  have hlcm_dvd : n ∣ m := by
    rw [← ht, Pi.orderOf]; exact Finset.lcm_dvd fun j _ ↦ hm_dvd j
  have hpm : p * m = n := by
    dsimp only [m]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hvp_pos]
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hn (by rw [← hpm, hm0, mul_zero])
  have hle : p * m ≤ m := Nat.le_of_dvd hm_pos (hpm.symm ▸ hlcm_dvd)
  have hp1 : p ≤ 1 := by nlinarith
  exact absurd hp1 (not_le.mpr hp.two_le)

end Monoid

namespace RingHom

/-- Any ring homomorphism from a division ring into a nontrivial semiring preserves multiplicative
orders. -/
@[simp, grind =]
theorem orderOf_map {K L : Type*} [DivisionRing K] [Semiring L] [Nontrivial L] (σ : K →+* L)
    (z : K) : orderOf (σ z) = orderOf z :=
  orderOf_injective σ.toMonoidHom σ.injective z

/-- Iterates of any ring endomorphism of a division ring preserve multiplicative orders. -/
@[simp, grind =]
theorem orderOf_iterate {K : Type*} [DivisionRing K] (σ : K →+* K) (m : ℕ) (z : K) :
    orderOf ((⇑σ)^[m] z) = orderOf z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih, orderOf_map]

end RingHom

namespace Matrix

/-- Over a semiring $\alpha$ on a finite index type $I$, $\mathrm{diag}(t)$ has finite
multiplicative order iff $t : I \to \alpha$ has finite multiplicative order. -/
@[simp, grind =]
theorem isOfFinOrder_diagonal_iff {I α : Type*} [Fintype I] [DecidableEq I] [Semiring α]
    (t : I → α) : IsOfFinOrder (Matrix.diagonal t) ↔ IsOfFinOrder t := by
  simp only [isOfFinOrder_iff_pow_eq_one, Matrix.diagonal_pow, ← Matrix.diagonal_one,
    (Matrix.diagonal_injective (α := α)).eq_iff]
  rfl

/-- Over a semiring $\alpha$ on a finite index type $I$, the multiplicative order of
$\mathrm{diag}(t)$ equals $\mathrm{orderOf}(t)$. -/
@[simp, grind =]
theorem orderOf_diagonal {I α : Type*} [Fintype I] [DecidableEq I] [Semiring α] (t : I → α) :
    orderOf (Matrix.diagonal t) = orderOf t := by
  rw [orderOf_eq_orderOf_iff]
  intro m
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_one, (Matrix.diagonal_injective (α := α)).eq_iff]
  rfl

/-- If $\mathrm{diag}(t)$ on a nonempty finite index type $I$ over a semiring $\alpha$ has finite
order $n \ne 0$, then for every prime $p$ some entry $t_j$ satisfies
$\mathrm{ordProj}[p](\mathrm{orderOf}(t_j)) = \mathrm{ordProj}[p]\, n$. -/
theorem exists_ordProj_orderOf_eq_of_orderOf_diagonal_eq {I α : Type*} [Fintype I] [Nonempty I]
    [DecidableEq I] [Semiring α] {p n : ℕ} (hp : p.Prime) {t : I → α} (hn : n ≠ 0)
    (ht : orderOf (Matrix.diagonal t) = n) :
    ∃ j : I, ordProj[p] (orderOf (t j)) = ordProj[p] n := by
  rw [orderOf_diagonal] at ht
  exact Monoid.exists_ordProj_orderOf_eq_of_orderOf_eq hp hn ht

end Matrix

namespace Commute

variable {M : Type*} [Monoid M] {x y : M}

/-- Ultrametric upper bound on prime multiplicity of the order of a commuting product. -/
theorem factorization_orderOf_mul_le_max (h : Commute x y) (hx : IsOfFinOrder x)
    (hy : IsOfFinOrder y) (p : ℕ) :
    (orderOf (x * y)).factorization p ≤
      max ((orderOf x).factorization p) ((orderOf y).factorization p) := by
  have hx0 := hx.orderOf_pos.ne'
  have hy0 := hy.orderOf_pos.ne'
  have hxy0 := (h.isOfFinOrder_mul hx hy).orderOf_pos.ne'
  have hle := (Nat.factorization_le_iff_dvd hxy0 (Nat.lcm_ne_zero hx0 hy0)).mpr
    h.orderOf_mul_dvd_lcm p
  rwa [Nat.factorization_lcm hx0 hy0, Finsupp.sup_apply] at hle

/-- Converse ultrametric bound bounding `(orderOf y).factorization p` by `x` and `x * y`. -/
theorem factorization_orderOf_le_max_mul (h : Commute x y) (hx : IsOfFinOrder x)
    (hy : IsOfFinOrder y) (p : ℕ) :
    (orderOf y).factorization p ≤
      max ((orderOf x).factorization p) ((orderOf (x * y)).factorization p) := by
  have hx0 := hx.orderOf_pos.ne'
  have hy0 := hy.orderOf_pos.ne'
  have hxy0 := (h.isOfFinOrder_mul hx hy).orderOf_pos.ne'
  have hle := (Nat.factorization_le_iff_dvd hy0 (Nat.lcm_ne_zero hx0 hxy0)).mpr
    h.orderOf_dvd_lcm_mul p
  rwa [Nat.factorization_lcm hx0 hxy0, Finsupp.sup_apply] at hle

/-- Strict ultrametric equality: if $x$ and $y$ commute and have finite order with
$v_p(\mathrm{orderOf}(x)) < v_p(\mathrm{orderOf}(y))$, then
$v_p(\mathrm{orderOf}(x y)) = v_p(\mathrm{orderOf}(y))$. -/
theorem factorization_orderOf_mul_eq_right_of_lt {p : ℕ} (h : Commute x y) (hx : IsOfFinOrder x)
    (hy : IsOfFinOrder y) (hlt : (orderOf x).factorization p < (orderOf y).factorization p) :
    (orderOf (x * y)).factorization p = (orderOf y).factorization p := by
  have h1 := h.factorization_orderOf_mul_le_max hx hy p
  have h2 := h.factorization_orderOf_le_max_mul hx hy p
  omega

/-- Zero-multiplicity invariance: if $x$ and $y$ commute and have finite order with
$(\mathrm{orderOf}(x)).\mathrm{factorization}(p) = 0$, then
$(\mathrm{orderOf}(x y)).\mathrm{factorization}(p) =
(\mathrm{orderOf}(y)).\mathrm{factorization}(p)$. -/
theorem factorization_orderOf_mul_eq_right_of_eq_zero {p : ℕ} (h : Commute x y)
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (hx0 : (orderOf x).factorization p = 0) :
    (orderOf (x * y)).factorization p = (orderOf y).factorization p := by
  have h1 := h.factorization_orderOf_mul_le_max hx hy p
  have h2 := h.factorization_orderOf_le_max_mul hx hy p
  omega

/-- Primary-projection invariance under zero multiplicity: if $x$ and $y$ commute and have finite
order with $(\mathrm{orderOf}(x)).\mathrm{factorization}(p) = 0$, then
$\mathrm{ordProj}[p](\mathrm{orderOf}(x y)) = \mathrm{ordProj}[p](\mathrm{orderOf}(y))$. -/
theorem ordProj_orderOf_mul_eq_right_of_eq_zero {p : ℕ} (h : Commute x y) (hx : IsOfFinOrder x)
    (hy : IsOfFinOrder y) (hx0 : (orderOf x).factorization p = 0) :
    ordProj[p] (orderOf (x * y)) = ordProj[p] (orderOf y) := by
  rw [h.factorization_orderOf_mul_eq_right_of_eq_zero hx hy hx0]

/-- Coprime invariance of $p$-primary orders: if $x$ and $y$ commute and have finite order and $p$
is coprime to $\mathrm{orderOf}(x)$, then
$\mathrm{ordProj}[p](\mathrm{orderOf}(x y)) = \mathrm{ordProj}[p](\mathrm{orderOf}(y))$. -/
theorem ordProj_orderOf_mul_eq_right_of_coprime {p : ℕ} (hp : p.Prime) (h : Commute x y)
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (hcop : p.Coprime (orderOf x)) :
    ordProj[p] (orderOf (x * y)) = ordProj[p] (orderOf y) :=
  h.ordProj_orderOf_mul_eq_right_of_eq_zero hx hy
    (Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop))

end Commute

end PrimaryOrder

section PPartDecomposition

namespace Nat

/-- Chinese Remainder Theorem exponent selecting the $p$-primary part of an element of order $d$:
congruent to $1 \pmod{\mathrm{ordProj}[p]\, d}$ and $0 \pmod{\mathrm{ordCompl}[p]\, d}$ whenever
the two factors are coprime, and $0$ otherwise. -/
def pPartExp (p d : ℕ) : ℕ :=
  if h : (ordProj[p] d).Coprime (ordCompl[p] d) then (Nat.chineseRemainder h 1 0).val else 0

/-- Chinese Remainder Theorem exponent selecting the $p'$-part (prime-to-$p$ part) of an element of
order $d$: congruent to $0 \pmod{\mathrm{ordProj}[p]\, d}$ and $1 \pmod{\mathrm{ordCompl}[p]\, d}$
whenever the two factors are coprime, and $1$ otherwise. -/
def pComplPartExp (p d : ℕ) : ℕ :=
  if h : (ordProj[p] d).Coprime (ordCompl[p] d) then (Nat.chineseRemainder h 0 1).val else 1

/-- Definitional unfolding of `Nat.pPartExp`. -/
theorem pPartExp_def (p d : ℕ) :
    pPartExp p d =
      if h : (ordProj[p] d).Coprime (ordCompl[p] d) then
        (Nat.chineseRemainder h 1 0).val
      else
        0 := by rfl

/-- Definitional unfolding of `Nat.pComplPartExp`. -/
theorem pComplPartExp_def (p d : ℕ) :
    pComplPartExp p d =
      if h : (ordProj[p] d).Coprime (ordCompl[p] d) then
        (Nat.chineseRemainder h 0 1).val
      else
        1 := by rfl

/-- At order $d = 0$, `Nat.pPartExp p 0 = 0`. -/
@[simp, grind =]
theorem pPartExp_zero (p : ℕ) : pPartExp p 0 = 0 := by
  have hco : (ordProj[p] 0).Coprime (ordCompl[p] 0) := by simp
  rw [pPartExp_def]; split_ifs
  simpa using (Nat.chineseRemainder hco 1 0).prop.2

/-- At order $d = 1$, `Nat.pPartExp p 1 = 0`. -/
@[simp, grind =]
theorem pPartExp_one (p : ℕ) : pPartExp p 1 = 0 := by
  have hco : (ordProj[p] 1).Coprime (ordCompl[p] 1) := by simp
  rw [pPartExp_def]; split_ifs
  simpa using Nat.chineseRemainder_lt_mul hco 1 0 (by simp) (by simp)

/-- At order $d = 0$, `Nat.pComplPartExp p 0 = 1`. -/
@[simp, grind =]
theorem pComplPartExp_zero (p : ℕ) : pComplPartExp p 0 = 1 := by
  have hco : (ordProj[p] 0).Coprime (ordCompl[p] 0) := by simp
  rw [pComplPartExp_def]; split_ifs
  simpa using (Nat.chineseRemainder hco 0 1).prop.2

/-- At order $d = 1$, `Nat.pComplPartExp p 1 = 0`. -/
@[simp, grind =]
theorem pComplPartExp_one (p : ℕ) : pComplPartExp p 1 = 0 := by
  have hco : (ordProj[p] 1).Coprime (ordCompl[p] 1) := by simp
  rw [pComplPartExp_def]; split_ifs
  simpa using Nat.chineseRemainder_lt_mul hco 0 1 (by simp) (by simp)

private lemma coprime_ordProj_ordCompl {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) :
    (ordProj[p] d).Coprime (ordCompl[p] d) :=
  (Nat.coprime_ordCompl hp hd).pow_left _

private lemma pPartExp_modEq {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) :
    pPartExp p d ≡ 1 [MOD ordProj[p] d] ∧ pPartExp p d ≡ 0 [MOD ordCompl[p] d] := by
  have hco := coprime_ordProj_ordCompl hp hd
  rw [pPartExp_def]; split_ifs
  exact (Nat.chineseRemainder hco 1 0).prop

private lemma pComplPartExp_modEq {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) :
    pComplPartExp p d ≡ 0 [MOD ordProj[p] d] ∧ pComplPartExp p d ≡ 1 [MOD ordCompl[p] d] := by
  have hco := coprime_ordProj_ordCompl hp hd
  rw [pComplPartExp_def]; split_ifs
  exact (Nat.chineseRemainder hco 0 1).prop

/-- For a prime $p$ and $d \ne 0$, `Nat.pPartExp p d ≡ 1 [MOD ordProj[p] d]`. -/
theorem pPartExp_modEq_ordProj {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) :
    pPartExp p d ≡ 1 [MOD ordProj[p] d] :=
  (pPartExp_modEq hp hd).1

/-- For a prime $p$ and $d \ne 0$, `Nat.pPartExp p d ≡ 0 [MOD ordCompl[p] d]`. -/
theorem pPartExp_modEq_ordCompl {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) :
    pPartExp p d ≡ 0 [MOD ordCompl[p] d] :=
  (pPartExp_modEq hp hd).2

/-- For a prime $p$ and $d \ne 0$, `Nat.pComplPartExp p d ≡ 0 [MOD ordProj[p] d]`. -/
theorem pComplPartExp_modEq_ordProj {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) :
    pComplPartExp p d ≡ 0 [MOD ordProj[p] d] :=
  (pComplPartExp_modEq hp hd).1

/-- For a prime $p$ and $d \ne 0$, `Nat.pComplPartExp p d ≡ 1 [MOD ordCompl[p] d]`. -/
theorem pComplPartExp_modEq_ordCompl {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) :
    pComplPartExp p d ≡ 1 [MOD ordCompl[p] d] :=
  (pComplPartExp_modEq hp hd).2

/-- Partition of unity modulo $d$: for a prime $p$ and $d \ne 0$,
`Nat.pComplPartExp p d + Nat.pPartExp p d ≡ 1 [MOD d]`. -/
theorem pComplPartExp_add_pPartExp_modEq_one {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) :
    pComplPartExp p d + pPartExp p d ≡ 1 [MOD d] := by
  have h1 : pComplPartExp p d + pPartExp p d ≡ 1 [MOD ordProj[p] d] := by
    simpa using (pComplPartExp_modEq_ordProj hp hd).add (pPartExp_modEq_ordProj hp hd)
  have h2 : pComplPartExp p d + pPartExp p d ≡ 1 [MOD ordCompl[p] d] := by
    simpa using (pComplPartExp_modEq_ordCompl hp hd).add (pPartExp_modEq_ordCompl hp hd)
  simpa [Nat.ordProj_mul_ordCompl_eq_self] using
    (Nat.modEq_and_modEq_iff_modEq_mul (coprime_ordProj_ordCompl hp hd)).mp ⟨h1, h2⟩

end Nat

namespace Monoid

/-- Canonical $p$-part $z^{\mathrm{pPartExp}(p, \mathrm{orderOf}(z))}$ of an element $z$ in an
arbitrary monoid $M$. -/
noncomputable def pPart (p : ℕ) {M : Type*} [Monoid M] (z : M) : M :=
  z ^ Nat.pPartExp p (orderOf z)

/-- Canonical $p'$-part $z^{\mathrm{pComplPartExp}(p, \mathrm{orderOf}(z))}$ of an element $z$ in an
arbitrary monoid $M$. -/
noncomputable def pComplPart (p : ℕ) {M : Type*} [Monoid M] (z : M) : M :=
  z ^ Nat.pComplPartExp p (orderOf z)

/-- Definitional unfolding of `Monoid.pPart` as a natural power of $z$. -/
theorem pPart_def (p : ℕ) {M : Type*} [Monoid M] (z : M) :
    pPart p z = z ^ Nat.pPartExp p (orderOf z) := by rfl

/-- Definitional unfolding of `Monoid.pComplPart` as a natural power of $z$. -/
theorem pComplPart_def (p : ℕ) {M : Type*} [Monoid M] (z : M) :
    pComplPart p z = z ^ Nat.pComplPartExp p (orderOf z) := by rfl

/-- The $p$-part of the identity $1 \in M$ is $1$. -/
@[simp, grind =]
theorem pPart_one (p : ℕ) {M : Type*} [Monoid M] : pPart p (1 : M) = 1 :=
  one_pow _

/-- The $p'$-part of the identity $1 \in M$ is $1$. -/
@[simp, grind =]
theorem pComplPart_one (p : ℕ) {M : Type*} [Monoid M] : pComplPart p (1 : M) = 1 :=
  one_pow _

/-- `Monoid.pPart p z` and `Monoid.pComplPart p z` commute in any monoid $M$. -/
theorem commute_pPart_pComplPart (p : ℕ) {M : Type*} [Monoid M] (z : M) :
    Commute (pPart p z) (pComplPart p z) :=
  Commute.pow_pow_self z _ _

/-- Canonical multiplicative decomposition $\mathrm{pComplPart}_p(z) \cdot \mathrm{pPart}_p(z) = z$
for any finite-order element $z$ in a monoid $M$ at a prime $p$. -/
theorem pComplPart_mul_pPart_eq_self {p : ℕ} (hp : p.Prime) {M : Type*} [Monoid M] {z : M}
    (hz : IsOfFinOrder z) : pComplPart p z * pPart p z = z := by
  rw [pComplPart_def, pPart_def, ← pow_add]
  exact (pow_eq_pow_of_modEq (Nat.pComplPartExp_add_pPartExp_modEq_one hp hz.orderOf_pos.ne')
    (pow_orderOf_eq_one z)).trans (pow_one z)

/-- Commuted multiplicative decomposition $\mathrm{pPart}_p(z) \cdot \mathrm{pComplPart}_p(z) = z$
for any finite-order element $z$ in a monoid $M$ at a prime $p$. -/
theorem pPart_mul_pComplPart_eq_self {p : ℕ} (hp : p.Prime) {M : Type*} [Monoid M] {z : M}
    (hz : IsOfFinOrder z) : pPart p z * pComplPart p z = z :=
  (commute_pPart_pComplPart p z).eq.trans (pComplPart_mul_pPart_eq_self hp hz)

private lemma orderOf_pow_eq_of_mul_eq {M : Type*} [Monoid M] {z : M} {a b e : ℕ}
    (hab : a * b = orderOf z) (ha : e ≡ 1 [MOD a]) (hb : e ≡ 0 [MOD b]) :
    orderOf (z ^ e) = a := by
  have hdvdB : b ∣ e := Nat.modEq_zero_iff_dvd.mp hb
  have hcopA : e.Coprime a := by rw [Nat.Coprime, ha.gcd_eq, Nat.gcd_one_left]
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, mul_comm, ← orderOf_dvd_iff_pow_eq_one, ← hab]
    exact mul_dvd_mul_left a hdvdB
  · have hl : z ^ (e * orderOf (z ^ e)) = 1 := by rw [pow_mul]; exact pow_orderOf_eq_one _
    exact hcopA.symm.dvd_of_dvd_mul_left
      ((dvd_mul_right a b).trans (hab ▸ orderOf_dvd_of_pow_eq_one hl))

/-- When $p$ is prime and $z$ has finite order in a monoid $M$, `Monoid.pPart p z` has exact
multiplicative order `ordProj[p] (orderOf z)`. -/
@[simp, grind =]
theorem orderOf_pPart {p : ℕ} (hp : p.Prime) {M : Type*} [Monoid M] {z : M}
    (hz : IsOfFinOrder z) : orderOf (pPart p z) = ordProj[p] (orderOf z) :=
  orderOf_pow_eq_of_mul_eq (Nat.ordProj_mul_ordCompl_eq_self (orderOf z) p)
    (Nat.pPartExp_modEq_ordProj hp hz.orderOf_pos.ne')
    (Nat.pPartExp_modEq_ordCompl hp hz.orderOf_pos.ne')

/-- When $p$ is prime and $z$ has finite order in a monoid $M$, `Monoid.pComplPart p z` has exact
multiplicative order `ordCompl[p] (orderOf z)`. -/
@[simp, grind =]
theorem orderOf_pComplPart {p : ℕ} (hp : p.Prime) {M : Type*} [Monoid M] {z : M}
    (hz : IsOfFinOrder z) : orderOf (pComplPart p z) = ordCompl[p] (orderOf z) :=
  orderOf_pow_eq_of_mul_eq
    ((mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self (orderOf z) p))
    (Nat.pComplPartExp_modEq_ordCompl hp hz.orderOf_pos.ne')
    (Nat.pComplPartExp_modEq_ordProj hp hz.orderOf_pos.ne')

/-- The $p$-part of a finite-order element in a monoid has finite order. -/
theorem isOfFinOrder_pPart (p : ℕ) {M : Type*} [Monoid M] {z : M} (hz : IsOfFinOrder z) :
    IsOfFinOrder (pPart p z) :=
  hz.pow

/-- The $p'$-part of a finite-order element in a monoid has finite order. -/
theorem isOfFinOrder_pComplPart (p : ℕ) {M : Type*} [Monoid M] {z : M} (hz : IsOfFinOrder z) :
    IsOfFinOrder (pComplPart p z) :=
  hz.pow

/-- In a commutative monoid, `Monoid.pPart p z` is a primitive `ordProj[p] (orderOf z)`-th root of
unity. -/
theorem isPrimitiveRoot_pPart {p : ℕ} (hp : p.Prime) {M : Type*} [CommMonoid M] {z : M}
    (hz : IsOfFinOrder z) : IsPrimitiveRoot (pPart p z) (ordProj[p] (orderOf z)) :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_pPart hp hz)

/-- In a commutative monoid, `Monoid.pComplPart p z` is a primitive `ordCompl[p] (orderOf z)`-th
root of unity. -/
theorem isPrimitiveRoot_pComplPart {p : ℕ} (hp : p.Prime) {M : Type*} [CommMonoid M] {z : M}
    (hz : IsOfFinOrder z) : IsPrimitiveRoot (pComplPart p z) (ordCompl[p] (orderOf z)) :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_pComplPart hp hz)

/-- For a prime $p$ and finite-order $z$, $p$ is coprime to `orderOf (Monoid.pComplPart p z)`. -/
theorem coprime_orderOf_pComplPart {p : ℕ} (hp : p.Prime) {M : Type*} [Monoid M] {z : M}
    (hz : IsOfFinOrder z) : p.Coprime (orderOf (pComplPart p z)) := by
  rw [orderOf_pComplPart hp hz]
  exact Nat.coprime_ordCompl hp hz.orderOf_pos.ne'

/-- The $p$-primary projection of `orderOf (Monoid.pComplPart p z)` is $1$. -/
theorem ordProj_orderOf_pComplPart {p : ℕ} (hp : p.Prime) {M : Type*} [Monoid M] {z : M}
    (hz : IsOfFinOrder z) : ordProj[p] (orderOf (pComplPart p z)) = 1 := by
  have hnot_dvd := hp.coprime_iff_not_dvd.mp (coprime_orderOf_pComplPart hp hz)
  simp [Nat.factorization_eq_zero_of_not_dvd hnot_dvd]

/-- The prime-to-$p$ part of `orderOf (Monoid.pPart p z)` is $1$. -/
theorem ordCompl_orderOf_pPart {p : ℕ} (hp : p.Prime) {M : Type*} [Monoid M] {z : M}
    (hz : IsOfFinOrder z) : ordCompl[p] (orderOf (pPart p z)) = 1 := by
  rw [orderOf_pPart hp hz]
  exact Nat.ordCompl_self_pow hp

/-- Any exponent $n$ annihilating $z$ ($z^n = 1$) also annihilates `Monoid.pPart p z`. -/
theorem pPart_pow_eq_one (p : ℕ) {n : ℕ} {M : Type*} [Monoid M] {z : M} (hz : z ^ n = 1) :
    (pPart p z) ^ n = 1 := by
  rw [pPart_def, ← pow_mul, mul_comm, pow_mul, hz, one_pow]

/-- Any exponent $n$ annihilating $z$ ($z^n = 1$) also annihilates `Monoid.pComplPart p z`. -/
theorem pComplPart_pow_eq_one (p : ℕ) {n : ℕ} {M : Type*} [Monoid M] {z : M} (hz : z ^ n = 1) :
    (pComplPart p z) ^ n = 1 := by
  rw [pComplPart_def, ← pow_mul, mul_comm, pow_mul, hz, one_pow]

/-- If $p$ is prime and $z^n = 1$ with $n \ne 0$, then `(Monoid.pPart p z) ^ ordProj[p] n = 1`. -/
theorem pPart_pow_ordProj_eq_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    {M : Type*} [Monoid M] {z : M} (hz : z ^ n = 1) : (pPart p z) ^ (ordProj[p] n) = 1 := by
  have hz_fin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hz⟩
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_pPart hp hz_fin]
  exact ordProj_orderOf_dvd_of_pow_eq_one hn hz

/-- If $p$ is prime and $z^n = 1$ with $n \ne 0$, then
`(Monoid.pComplPart p z) ^ ordCompl[p] n = 1`. -/
theorem pComplPart_pow_ordCompl_eq_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    {M : Type*} [Monoid M] {z : M} (hz : z ^ n = 1) : (pComplPart p z) ^ (ordCompl[p] n) = 1 := by
  have hz_fin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hz⟩
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_pComplPart hp hz_fin]
  exact Nat.ordCompl_dvd_ordCompl_of_dvd (orderOf_dvd_of_pow_eq_one hz) p

/-- In any nontrivial monoid with zero, the $p$-part of a finite-order element is nonzero. -/
theorem pPart_ne_zero (p : ℕ) {M : Type*} [MonoidWithZero M] [Nontrivial M] {z : M}
    (hz : IsOfFinOrder z) : pPart p z ≠ 0 :=
  hz.pow.isUnit.ne_zero

/-- In any nontrivial monoid with zero, the $p'$-part of a finite-order element is nonzero. -/
theorem pComplPart_ne_zero (p : ℕ) {M : Type*} [MonoidWithZero M] [Nontrivial M] {z : M}
    (hz : IsOfFinOrder z) : pComplPart p z ≠ 0 :=
  hz.pow.isUnit.ne_zero

/-- Bridge to `TauCeti.pFreePart`: in any monoid (and in particular any group), for a prime $p$ and
any finite-order element $z$, `Monoid.pComplPart p z` agrees with `TauCeti.pFreePart p z`. -/
theorem pComplPart_eq_pFreePart {p : ℕ} (hp : p.Prime) {G : Type*} [Monoid G] {z : G}
    (hz : IsOfFinOrder z) : pComplPart p z = TauCeti.pFreePart p z :=
  TauCeti.eq_pFreePart hp (commute_pPart_pComplPart p z).symm (pComplPart_mul_pPart_eq_self hp hz)
    (hp.coprime_iff_not_dvd.mp (coprime_orderOf_pComplPart hp hz)) (orderOf_pPart hp hz)

/-- Bridge to `TauCeti.pPart`: in any group, for a prime $p$ and any finite-order element $z$,
`Monoid.pPart p z` agrees with `TauCeti.pPart p z`. -/
theorem pPart_eq_tauCeti_pPart {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] {z : G}
    (hz : IsOfFinOrder z) : pPart p z = TauCeti.pPart p z :=
  TauCeti.eq_pPart hp (commute_pPart_pComplPart p z).symm (pComplPart_mul_pPart_eq_self hp hz)
    (hp.coprime_iff_not_dvd.mp (coprime_orderOf_pComplPart hp hz)) (orderOf_pPart hp hz)

/-- Nontrivial monoid-with-zero witness in `ZMod 7`: the element `3 : ZMod 7` has order $6$, so at
$p = 2$ both `Monoid.pPart 2 (3 : ZMod 7)` (order $2$) and `Monoid.pComplPart 2 (3 : ZMod 7)`
(order $3$) are nontrivial, nonzero, and multiply back to `3`. -/
theorem exists_nontrivial_pPart_zmod_seven :
    ∃ z : ZMod 7, z ≠ 0 ∧ pPart 2 z ≠ 1 ∧ pComplPart 2 z ≠ 1 ∧
      pComplPart 2 z * pPart 2 z = z := by
  have hpow6 : (3 : ZMod 7) ^ 6 = 1 := by decide
  have hfin : IsOfFinOrder (3 : ZMod 7) := isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, hpow6⟩
  have hord : orderOf (3 : ZMod 7) = 6 :=
    (orderOf_eq_iff (by decide)).mpr ⟨hpow6, fun m hm6 hm0 ↦ by interval_cases m <;> decide⟩
  have hfac : (6 : ℕ).factorization 2 = 1 := by
    have h6 : (6 : ℕ) = 2 ^ 1 * 3 := rfl
    rw [h6, Nat.factorization_mul (by decide) (by decide), add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
  refine ⟨3, by decide, ?_, ?_, pComplPart_mul_pPart_eq_self Nat.prime_two hfin⟩
  · intro h1
    have ho := orderOf_pPart Nat.prime_two hfin
    rw [h1, orderOf_one, hord, hfac] at ho; omega
  · intro h1
    have ho := orderOf_pComplPart Nat.prime_two hfin
    rw [h1, orderOf_one, hord, hfac] at ho; omega

end Monoid

end PPartDecomposition

section PermCycle

namespace Equiv.Perm

/-- The length of the cycle of a permutation $\sigma \in \mathrm{Perm}(I)$ containing $j \in I$,
defined as the minimal period of $\sigma$ at $j$. -/
noncomputable def cycleLength {I : Type*} (σ : Equiv.Perm I) (j : I) : ℕ :=
  Function.minimalPeriod (⇑σ) j

/-- Definitional unfolding of `Equiv.Perm.cycleLength`. -/
theorem cycleLength_def {I : Type*} (σ : Equiv.Perm I) (j : I) :
    σ.cycleLength j = Function.minimalPeriod (⇑σ) j := by rfl

/-- Every point $j \in I$ has cycle length $1$ under the identity permutation. -/
@[simp, grind =]
theorem cycleLength_one {I : Type*} (j : I) : (1 : Equiv.Perm I).cycleLength j = 1 := by
  simp [cycleLength_def]

/-- On a finite type $I$, every point $j \in I$ has positive cycle length under any permutation
$\sigma \in \mathrm{Perm}(I)$. -/
theorem cycleLength_pos {I : Type*} [Finite I] (σ : Equiv.Perm I) (j : I) :
    0 < σ.cycleLength j := by
  rw [cycleLength_def]
  refine Function.IsPeriodicPt.minimalPeriod_pos (n := orderOf σ) (orderOf_pos σ) ?_
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one,
    Equiv.Perm.coe_one, id_eq]

/-- Iterating $\sigma$ by its cycle length at $j$ fixes $j$. -/
@[simp, grind =]
theorem pow_cycleLength_apply {I : Type*} (σ : Equiv.Perm I) (j : I) :
    (σ ^ σ.cycleLength j) j = j := by
  rw [cycleLength_def, Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_minimalPeriod (⇑σ) j

/-- For any $m \in \mathbb{N}$, $(\sigma^m)(j) = j$ iff `σ.cycleLength j ∣ m`. -/
theorem pow_apply_eq_self_iff_cycleLength_dvd {I : Type*} (σ : Equiv.Perm I) (j : I) (m : ℕ) :
    (σ ^ m) j = j ↔ σ.cycleLength j ∣ m := by
  rw [cycleLength_def, Equiv.Perm.coe_pow,
    ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  rfl

/-- At every point $j \in I$, `σ.cycleLength j` divides `orderOf σ`. -/
theorem cycleLength_dvd_orderOf {I : Type*} (σ : Equiv.Perm I) (j : I) :
    σ.cycleLength j ∣ orderOf σ := by
  rw [← pow_apply_eq_self_iff_cycleLength_dvd, pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- Nontrivial witness in `Equiv.Perm (Fin 3)`: swapping `0` and `1` gives cycle length $2$ on the
moved point `0` and cycle length $1$ on the fixed point `2`. -/
theorem exists_nontrivial_cycleLength_fin_three :
    ∃ σ : Equiv.Perm (Fin 3), σ.cycleLength 0 = 2 ∧ σ.cycleLength 2 = 1 := by
  refine ⟨Equiv.swap 0 1, ?_, ?_⟩
  · apply Nat.dvd_antisymm
    · rw [← pow_apply_eq_self_iff_cycleLength_dvd, sq, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
    · have hpos : 0 < (Equiv.swap (0 : Fin 3) 1).cycleLength 0 := cycleLength_pos _ _
      have hne1 : (Equiv.swap (0 : Fin 3) 1).cycleLength 0 ≠ 1 := by
        intro h1
        have hfix := pow_cycleLength_apply (Equiv.swap (0 : Fin 3) 1) 0
        rw [h1, pow_one, Equiv.swap_apply_left] at hfix
        exact absurd hfix (by decide)
      have hle : (Equiv.swap (0 : Fin 3) 1).cycleLength 0 ≤ 2 := by
        refine Nat.le_of_dvd (by decide) ?_
        rw [← pow_apply_eq_self_iff_cycleLength_dvd, sq, Equiv.Perm.mul_apply,
          Equiv.swap_apply_left, Equiv.swap_apply_right]
      omega
  · refine Nat.eq_one_of_dvd_one ?_
    rw [← pow_apply_eq_self_iff_cycleLength_dvd, pow_one]
    decide

end Equiv.Perm

end PermCycle

end
