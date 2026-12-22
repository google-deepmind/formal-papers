module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.Algebra.GroupWithZero.Units.Equiv
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Legendre Cubic Character Sums over Finite Fields

This module develops division multiplicativity, $[-1, 1]$ value bounds, and ring-isomorphism
invariance for the quadratic character on a finite field, together with the Legendre cubic
character sum $S(d) = \sum_{s \in F} \chi_F(s(s - 1)(d s - 1))$, its degenerate evaluations at
$d = 0$ and $d = 1$, its inversion law $S(d^{-1}) = \chi_F(d) S(d)$, supersingular vanishing
$S(2) = 0$ when $|F| \equiv 3 \pmod{4}$, the symmetric double character-sum identity, and the
discriminant-weighted expansion of $S(d)^2$.

## Main declarations

* `mul_legendreCubic_eq_symm`: symmetric polynomial identity expressing $f_d(x) f_d(y)$ in terms of
  $x + y$ and $x y$ for $f_d(x) = x(x - 1)(d x - 1)$.
* `FiniteField.quadraticChar_div`, `FiniteField.quadraticChar_le_one`,
  `FiniteField.neg_one_le_quadraticChar`: division multiplicativity and $[-1, 1]$ value bounds for
  `quadraticChar F`.
* `FiniteField.quadraticChar_ringEquiv`, `FiniteField.quadraticCharFun_ringEquiv`: invariance of
  `quadraticChar` and `quadraticCharFun` under ring isomorphisms between finite fields.
* `FiniteField.legendreCubicCharSum`: the Legendre cubic character sum
  $\sum_{s \in F} \chi_F(s(s - 1)(d s - 1))$ over a finite field $F$, with unfolding lemma
  `FiniteField.legendreCubicCharSum_def` and ring-isomorphism invariance
  `FiniteField.legendreCubicCharSum_ringEquiv`.
* `FiniteField.legendreCubicCharSum_inv`,
  `FiniteField.quadraticChar_neg_one_of_card_mod_four_eq_three`,
  `FiniteField.legendreCubicCharSum_two_of_card_mod_four_eq_three`: inversion law at $d^{-1}$ and
  supersingular vanishing at $d = 2$ when $|F| \equiv 3 \pmod{4}$.
* `FiniteField.legendreCubicCharSum_zero`, `FiniteField.legendreCubicCharSum_one`: degenerate
  evaluations at $d = 0$ and $d = 1$ in odd characteristic.
* `FiniteField.sum_quadraticChar_mul_self_mul`,
  `FiniteField.sum_quadraticChar_mul_linear_of_ne_zero`,
  `FiniteField.sum_quadraticChar_mul_linear`: character sums of binary quadratic linear products
  $\sum_{u \in F} \chi_F(u(d u + c))$.
* `FiniteField.sum_quadraticChar_symm_inner`, `FiniteField.sum_sum_quadraticChar_symm_cubic`,
  `FiniteField.sum_prod_add_mul_eq_sum_one_add_quadraticChar_disc`,
  `FiniteField.legendreCubicCharSum_sq_eq_sum_disc`: inner and double symmetric character sums,
  elementary symmetric discriminant fiber formula, and square expansion of `legendreCubicCharSum`.
-/

public section

section SymmetricCubicIdentity

variable {R : Type*} [CommRing R]

/-- Symmetric polynomial identity for the Legendre cubic $f_d(x) = x(x - 1)(d x - 1)$: in any
commutative ring $R$, the product $f_d(x) f_d(y)$ equals
$(x y)(x y - (x + y) + 1)(d^2 x y - d(x + y) + 1)$. -/
theorem mul_legendreCubic_eq_symm (d x y : R) :
    (x * (x - 1) * (d * x - 1)) * (y * (y - 1) * (d * y - 1)) =
      (x * y) * (x * y - (x + y) + 1) * (d ^ 2 * (x * y) - d * (x + y) + 1) := by
  ring

end SymmetricCubicIdentity

namespace FiniteField

section QuadraticCharAPI

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Division multiplicativity $\chi_F(a / b) = \chi_F(a) \chi_F(b)$ for the quadratic character on
a finite field $F$ (holding for all $a, b \in F$, with both sides zero when $b = 0$). -/
theorem quadraticChar_div (a b : F) :
    quadraticChar F (a / b) = quadraticChar F a * quadraticChar F b := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [div_eq_mul_inv, map_mul, ← mul_one (quadraticChar F b⁻¹), ← quadraticChar_sq_one' hb,
      ← map_mul, sq, inv_mul_cancel_left₀ hb]

/-- Upper bound $\chi_F(a) \le 1$ for the quadratic character on a finite field $F$. -/
theorem quadraticChar_le_one (a : F) : quadraticChar F a ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · rcases quadraticChar_dichotomy ha with h | h <;> omega

/-- Lower bound $-1 \le \chi_F(a)$ for the quadratic character on a finite field $F$. -/
theorem neg_one_le_quadraticChar (a : F) : -1 ≤ quadraticChar F a := by
  by_cases ha : a = 0
  · simp [ha]
  · rcases quadraticChar_dichotomy ha with h | h <;> omega

/-- Any ring isomorphism $e : F \simeq+* E$ between finite fields preserves the quadratic
character: $\chi_E(e(a)) = \chi_F(a)$ for all $a \in F$. -/
@[grind =]
theorem quadraticChar_ringEquiv {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (e : F ≃+* E) (a : F) :
    quadraticChar E (e a) = quadraticChar F a := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hea : e a ≠ 0 := (map_ne_zero_iff e e.injective).mpr ha
    have hsq : IsSquare (e a) ↔ IsSquare a :=
      ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, e.injective (by rw [map_mul, e.apply_symm_apply, ← hy])⟩,
        fun ⟨x, hx⟩ ↦ ⟨e x, by rw [hx, map_mul]⟩⟩
    by_cases hs : IsSquare a
    · rw [(quadraticChar_one_iff_isSquare hea).mpr (hsq.mpr hs),
        (quadraticChar_one_iff_isSquare ha).mpr hs]
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr (mt hsq.mp hs),
        quadraticChar_neg_one_iff_not_isSquare.mpr hs]

/-- Any ring isomorphism $e : F \simeq+* E$ between finite fields preserves `quadraticCharFun`. -/
@[simp, grind =]
theorem quadraticCharFun_ringEquiv {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (e : F ≃+* E) (a : F) :
    quadraticCharFun E (e a) = quadraticCharFun F a := by
  simpa only [quadraticChar_apply] using quadraticChar_ringEquiv e a

end QuadraticCharAPI

section LegendreCubicCharSum

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- For a finite field $F$ and $d \in F$, the Legendre cubic character sum is
$S(d) = \sum_{s \in F} \chi_F(s(s - 1)(d s - 1)) \in \mathbb{Z}$. -/
def legendreCubicCharSum (d : F) : ℤ :=
  ∑ s : F, quadraticChar F (s * (s - 1) * (d * s - 1))

/-- Defining expansion of `FiniteField.legendreCubicCharSum` as a sum over $F$. -/
theorem legendreCubicCharSum_def (d : F) :
    legendreCubicCharSum d = ∑ s : F, quadraticChar F (s * (s - 1) * (d * s - 1)) := by
  rfl

/-- Any ring isomorphism $e : F \simeq+* E$ between finite fields preserves
`FiniteField.legendreCubicCharSum`: $S_E(e(d)) = S_F(d)$ for all $d \in F$. -/
@[simp, grind =]
theorem legendreCubicCharSum_ringEquiv {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (e : F ≃+* E) (d : F) :
    legendreCubicCharSum (e d) = legendreCubicCharSum d := by
  rw [legendreCubicCharSum_def, legendreCubicCharSum_def, ← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmap : e.toEquiv s * (e.toEquiv s - 1) * (e d * e.toEquiv s - 1) =
      e (s * (s - 1) * (d * s - 1)) := by simp
  rw [hmap, quadraticChar_ringEquiv]

/-- For any nonzero $d \in F$ in a finite field $F$, the Legendre cubic character sum at $d^{-1}$
satisfies $S(d^{-1}) = \chi_F(d) S(d)$. -/
theorem legendreCubicCharSum_inv {d : F} (hd : d ≠ 0) :
    legendreCubicCharSum d⁻¹ = quadraticChar F d * legendreCubicCharSum d := by
  rw [legendreCubicCharSum_def, legendreCubicCharSum_def, Finset.mul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft₀ d hd)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Equiv.mulLeft₀_apply]
  have hpoly : d * t * (d * t - 1) * (d⁻¹ * (d * t) - 1) = d * (t * (t - 1) * (d * t - 1)) := by
    rw [inv_mul_cancel_left₀ hd]; ring
  rw [hpoly, map_mul]

/-- Over a finite field $F$ with $|F| \equiv 3 \pmod{4}$, the quadratic character of $-1$ equals
$-1$. -/
theorem quadraticChar_neg_one_of_card_mod_four_eq_three (hF4 : Fintype.card F % 4 = 3) :
    quadraticChar F (-1) = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare, isSquare_neg_one_iff, not_not]
  exact hF4

/-- Over a finite field $F$ with $|F| \equiv 3 \pmod{4}$, the Legendre cubic character sum at
$d = 2$ vanishes. -/
theorem legendreCubicCharSum_two_of_card_mod_four_eq_three (hF4 : Fintype.card F % 4 = 3) :
    legendreCubicCharSum (2 : F) = 0 := by
  rw [legendreCubicCharSum_def]
  have hinv :
      ∑ s : F, quadraticChar F (s * (s - 1) * (2 * s - 1)) =
        ∑ s : F, quadraticChar F ((1 - s) * (1 - s - 1) * (2 * (1 - s) - 1)) :=
    (Equiv.sum_comp (Equiv.subLeft (1 : F))
      (fun s ↦ quadraticChar F (s * (s - 1) * (2 * s - 1)))).symm
  have hneg : ∀ s : F,
      quadraticChar F ((1 - s) * (1 - s - 1) * (2 * (1 - s) - 1)) =
        -quadraticChar F (s * (s - 1) * (2 * s - 1)) := fun s ↦ by
    have hpoly : (1 - s) * (1 - s - 1) * (2 * (1 - s) - 1) =
        (-1 : F) * (s * (s - 1) * (2 * s - 1)) := by ring
    rw [hpoly, map_mul, quadraticChar_neg_one_of_card_mod_four_eq_three hF4, neg_one_mul]
  simp_rw [hneg, Finset.sum_neg_distrib] at hinv
  omega

/-- Over a finite field $F$, for any $d \in F$, the character sum $\sum_{u \in F} \chi_F(u(d u))$
equals $(|F| - 1)\chi_F(d)$. -/
theorem sum_quadraticChar_mul_self_mul (d : F) :
    (∑ u : F, quadraticChar F (u * (d * u))) =
      ((Fintype.card F : ℤ) - 1) * quadraticChar F d := by
  have hterm : ∀ u : F,
      quadraticChar F (u * (d * u)) =
        quadraticChar F d - if u = 0 then quadraticChar F d else 0 := fun u ↦ by
    by_cases hu : u = 0
    · subst hu; simp
    · have hsq : u * (d * u) = d * u ^ 2 := by ring
      rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim), sub_zero, hsq, map_mul,
        quadraticChar_sq_one' hu, mul_one]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Over a finite field $F$ of characteristic $\neq 2$, for any $d \in F$ and nonzero $c \in F$,
the character sum $\sum_{u \in F} \chi_F(u(d u + c))$ equals $-\chi_F(d)$. -/
theorem sum_quadraticChar_mul_linear_of_ne_zero (hF : ringChar F ≠ 2) (d : F) {c : F}
    (hc : c ≠ 0) :
    (∑ u : F, quadraticChar F (u * (d * u + c))) = -quadraticChar F d := by
  let σ : F ≃ F := (Equiv.inv F).trans ((Equiv.mulLeft₀ c hc).trans (Equiv.addLeft d))
  have hσ_sum : ∑ u : F, quadraticChar F (σ u) = 0 := by
    rw [Equiv.sum_comp σ, quadraticChar_sum_zero hF]
  have hterm : ∀ u : F,
      quadraticChar F (u * (d * u + c)) =
        quadraticChar F (σ u) - if u = 0 then quadraticChar F d else 0 := fun u ↦ by
    by_cases hu : u = 0
    · subst hu; simp [σ]
    · have hfac : u * (d * u + c) = u ^ 2 * σ u := by
        dsimp [σ]
        calc u * (d * u + c) = u ^ 2 * d + c * (u * (u⁻¹ * u)) := by
              rw [inv_mul_cancel₀ hu, mul_one]; ring
          _ = u ^ 2 * (d + c * u⁻¹) := by ring
      rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim), sub_zero, hfac, map_mul,
        quadraticChar_sq_one' hu, one_mul]
  simp_rw [hterm, Finset.sum_sub_distrib, hσ_sum, zero_sub, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Over a finite field $F$ of characteristic $\neq 2$, for any $d, c \in F$, the character sum
$\sum_{u \in F} \chi_F(u(d u + c))$ equals $(|F| - 1)\chi_F(d)$ if $c = 0$ and $-\chi_F(d)$ if
$c \neq 0$. -/
theorem sum_quadraticChar_mul_linear (hF : ringChar F ≠ 2) (d c : F) :
    (∑ u : F, quadraticChar F (u * (d * u + c))) =
      -quadraticChar F d + if c = 0 then (Fintype.card F : ℤ) * quadraticChar F d else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp only [add_zero, ↓reduceIte]
    rw [sum_quadraticChar_mul_self_mul]
    ring
  · rw [sum_quadraticChar_mul_linear_of_ne_zero hF d hc,
      ite_eq_right_iff.mpr (fun h ↦ (hc h).elim), add_zero]

/-- Over a finite field $F$ of characteristic $\neq 2$, the Legendre cubic character sum at the
degenerate parameter $d = 0$ evaluates to $-\chi_F(-1)$. -/
theorem legendreCubicCharSum_zero (hF : ringChar F ≠ 2) :
    legendreCubicCharSum (0 : F) = -quadraticChar F (-1) := by
  rw [legendreCubicCharSum_def]
  have hterm : ∀ s : F,
      quadraticChar F (s * (s - 1) * ((0 : F) * s - 1)) =
        quadraticChar F (-1) * quadraticChar F (s * (1 * s + (-1))) := fun s ↦ by
    have hpoly : s * (s - 1) * ((0 : F) * s - 1) = (-1) * (s * (1 * s + (-1))) := by ring
    rw [hpoly, map_mul]
  simp_rw [hterm, ← Finset.mul_sum,
    sum_quadraticChar_mul_linear_of_ne_zero hF 1 (neg_ne_zero.mpr one_ne_zero), map_one, mul_neg,
    mul_one]

/-- Over a finite field $F$ of characteristic $\neq 2$, the Legendre cubic character sum at the
nodal parameter $d = 1$ evaluates to $-1$. -/
theorem legendreCubicCharSum_one (hF : ringChar F ≠ 2) :
    legendreCubicCharSum (1 : F) = -1 := by
  rw [legendreCubicCharSum_def]
  have hterm : ∀ s : F,
      quadraticChar F (s * (s - 1) * ((1 : F) * s - 1)) =
        quadraticChar F s - if s = 1 then 1 else 0 := fun s ↦ by
    by_cases hs : s = 1
    · subst hs; simp
    · have hsq : s * (s - 1) * ((1 : F) * s - 1) = s * (s - 1) ^ 2 := by ring
      rw [ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), sub_zero, hsq, map_mul,
        quadraticChar_sq_one' (sub_ne_zero.mpr hs), mul_one]
  simp_rw [hterm, Finset.sum_sub_distrib, quadraticChar_sum_zero hF, zero_sub,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Over a finite field $F$ with $\mathrm{char}(F) \neq 2$, $d \neq 0$, $d \neq 1$, and any
$p_0 \in F$, the inner character sum $\sum_{s \in F} \chi_F((p_0 - s + 1)(d^2 p_0 - d s + 1))$
equals $(|F| - 1)\chi_F(d)$ when $p_0 = d^{-1}$ and $-\chi_F(d)$ when $p_0 \neq d^{-1}$. -/
theorem sum_quadraticChar_symm_inner (hF : ringChar F ≠ 2) {d : F} (hd0 : d ≠ 0) (hd1 : d ≠ 1)
    (p₀ : F) :
    (∑ s : F, quadraticChar F ((p₀ - s + 1) * (d ^ 2 * p₀ - d * s + 1))) =
      -quadraticChar F d + if p₀ = d⁻¹ then (Fintype.card F : ℤ) * quadraticChar F d else 0 := by
  have hshift :
      (∑ s : F, quadraticChar F ((p₀ - s + 1) * (d ^ 2 * p₀ - d * s + 1))) =
        ∑ u : F, quadraticChar F (u * (d * u + (d - 1) * (d * p₀ - 1))) := by
    rw [← (Equiv.subLeft (p₀ + 1)).sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Equiv.subLeft_apply]
    congr 1
    ring
  rw [hshift, sum_quadraticChar_mul_linear hF d ((d - 1) * (d * p₀ - 1))]
  have hc0 : (d - 1) * (d * p₀ - 1) = 0 ↔ p₀ = d⁻¹ := by
    rw [mul_eq_zero, or_iff_right (sub_ne_zero.mpr hd1), sub_eq_zero]
    exact ⟨fun h ↦ by linear_combination d⁻¹ * h - p₀ * inv_mul_cancel₀ hd0,
      fun h ↦ by rw [h, mul_inv_cancel₀ hd0]⟩
  simp only [hc0]

/-- Symmetric double character-sum identity over a finite field $F$ with $\mathrm{char}(F) \neq 2$
and $d \in F \setminus \{0, 1\}$:
$\sum_{p_0 \in F} \sum_{s \in F} \chi_F(p_0(p_0 - s + 1)(d^2 p_0 - d s + 1)) = |F|$. -/
theorem sum_sum_quadraticChar_symm_cubic (hF : ringChar F ≠ 2) {d : F} (hd0 : d ≠ 0)
    (hd1 : d ≠ 1) :
    (∑ p₀ : F, ∑ s : F, quadraticChar F (p₀ * (p₀ - s + 1) * (d ^ 2 * p₀ - d * s + 1))) =
      Fintype.card F := by
  have hinner : ∀ p₀ : F,
      (∑ s : F, quadraticChar F (p₀ * (p₀ - s + 1) * (d ^ 2 * p₀ - d * s + 1))) =
        -(quadraticChar F d * quadraticChar F p₀) +
          if p₀ = d⁻¹ then (Fintype.card F : ℤ) * (quadraticChar F p₀ * quadraticChar F d)
          else 0 := by
    intro p₀
    have hfac : ∀ s : F,
        quadraticChar F (p₀ * (p₀ - s + 1) * (d ^ 2 * p₀ - d * s + 1)) =
          quadraticChar F p₀ * quadraticChar F ((p₀ - s + 1) * (d ^ 2 * p₀ - d * s + 1)) := by
      intro s
      rw [← map_mul, ← mul_assoc]
    simp_rw [hfac, ← Finset.mul_sum, sum_quadraticChar_symm_inner hF hd0 hd1 p₀]
    split_ifs <;> ring
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    quadraticChar_sum_zero hF, mul_zero, neg_zero, zero_add, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← map_mul, inv_mul_cancel₀ hd0, map_one, mul_one]

/-- Over a finite field $F$ of characteristic $\neq 2$, summing $H(x + y, x y)$ over all pairs
$(x, y) \in F \times F$ weights each elementary symmetric pair $(s, p_0) \in F \times F$ by
$1 + \chi_F(s^2 - 4 p_0)$. -/
theorem sum_prod_add_mul_eq_sum_one_add_quadraticChar_disc (hF : ringChar F ≠ 2)
    (H : F → F → ℤ) :
    (∑ x : F, ∑ y : F, H (x + y) (x * y)) =
      ∑ p₀ : F, ∑ s : F, (1 + quadraticChar F (s ^ 2 - 4 * p₀)) * H s p₀ := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  have hstep1 :
      (∑ x : F, ∑ y : F, H (x + y) (x * y)) = ∑ s : F, ∑ x : F, H s (x * (s - x)) := by
    calc
      (∑ x : F, ∑ y : F, H (x + y) (x * y)) =
          ∑ x : F, ∑ s : F, H (x + (s - x)) (x * (s - x)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        exact ((Equiv.subRight x).sum_comp (fun y ↦ H (x + y) (x * y))).symm
      _ = ∑ x : F, ∑ s : F, H s (x * (s - x)) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [add_sub_cancel]
      _ = ∑ s : F, ∑ x : F, H s (x * (s - x)) := Finset.sum_comm
  rw [hstep1]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let e₁ : F ≃ F := (Equiv.addLeft s).trans (Equiv.mulRight₀ 2⁻¹ (inv_ne_zero h2))
  let e₂ : F ≃ F := (Equiv.mulLeft₀ 4 h4).trans (Equiv.subLeft (s ^ 2))
  have hrew1 : ∑ x : F, H s (x * (s - x)) = ∑ w : F, H s ((s ^ 2 - w ^ 2) * 4⁻¹) := by
    rw [← Equiv.sum_comp e₁]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp [e₁]
    congr 1
    have h2inv : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
    have h4inv : (2⁻¹ : F) * 2⁻¹ = 4⁻¹ := by
      rw [← mul_inv]
      congr 1
      ring
    calc
      ((s + w) * 2⁻¹) * (s - (s + w) * 2⁻¹) =
          ((s + w) * 2⁻¹) * (s * 1 - (s + w) * 2⁻¹) := by ring
      _ = ((s + w) * 2⁻¹) * (s * (2 * 2⁻¹) - (s + w) * 2⁻¹) := by rw [h2inv]
      _ = (s ^ 2 - w ^ 2) * (2⁻¹ * 2⁻¹) := by ring
      _ = (s ^ 2 - w ^ 2) * 4⁻¹ := by rw [h4inv]
  have hsq : ∑ w : F, H s ((s ^ 2 - w ^ 2) * 4⁻¹) =
      ∑ Δ : F, (1 + quadraticChar F Δ) * H s ((s ^ 2 - Δ) * 4⁻¹) := by
    simpa only [one_mul, zsmul_eq_mul, Int.cast_id] using
      TauCeti.sum_comp_mul_sq hF (one_ne_zero (α := F)) (fun Δ ↦ H s ((s ^ 2 - Δ) * 4⁻¹))
  rw [hrew1, hsq, ← Equiv.sum_comp e₂]
  refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
  dsimp only [e₂, Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.subLeft_apply]
  congr 2
  calc
    (s ^ 2 - (s ^ 2 - 4 * p₀)) * 4⁻¹ = p₀ * (4 * 4⁻¹) := by ring
    _ = p₀ := by rw [mul_inv_cancel₀ h4, mul_one]

/-- Over a finite field $F$ of characteristic $\neq 2$, the square of
`FiniteField.legendreCubicCharSum` at $d \in F$ equals the discriminant-weighted double sum over
$(p_0, s) \in F \times F$. -/
theorem legendreCubicCharSum_sq_eq_sum_disc (hF : ringChar F ≠ 2) (d : F) :
    legendreCubicCharSum d ^ 2 =
      ∑ p₀ : F, ∑ s : F,
        (1 + quadraticChar F (s ^ 2 - 4 * p₀)) *
          quadraticChar F (p₀ * (p₀ - s + 1) * (d ^ 2 * p₀ - d * s + 1)) := by
  rw [sq, legendreCubicCharSum_def, Finset.sum_mul]
  have hprod :
      (∑ x : F, quadraticChar F (x * (x - 1) * (d * x - 1)) *
        ∑ y : F, quadraticChar F (y * (y - 1) * (d * y - 1))) =
      ∑ x : F, ∑ y : F,
        quadraticChar F
          ((x * y) * (x * y - (x + y) + 1) * (d ^ 2 * (x * y) - d * (x + y) + 1)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← map_mul, mul_legendreCubic_eq_symm]
  rw [hprod]
  exact sum_prod_add_mul_eq_sum_one_add_quadraticChar_disc hF
    (fun s p₀ ↦ quadraticChar F (p₀ * (p₀ - s + 1) * (d ^ 2 * p₀ - d * s + 1)))

/-- Concrete instantiation on `ZMod 7` (`7 % 4 = 3`): the Legendre cubic character sum vanishes at
`2`, equals `-1` at `1`, and equals `1` at `0`. -/
example :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    legendreCubicCharSum (2 : ZMod 7) = 0 ∧
      legendreCubicCharSum (1 : ZMod 7) = -1 ∧
      legendreCubicCharSum (0 : ZMod 7) = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hchar : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hcard : Fintype.card (ZMod 7) % 4 = 3 := by rw [ZMod.card]
  refine ⟨legendreCubicCharSum_two_of_card_mod_four_eq_three hcard,
    legendreCubicCharSum_one hchar, ?_⟩
  rw [legendreCubicCharSum_zero hchar, quadraticChar_neg_one_of_card_mod_four_eq_three hcard,
    neg_neg]

end LegendreCubicCharSum

end FiniteField
