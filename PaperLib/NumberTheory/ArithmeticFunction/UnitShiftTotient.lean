module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

import Mathlib.Data.ZMod.Units

/-!
# The Unit-Shift Totient Function and Linear Congruences

This module develops two closely related topics in elementary modular arithmetic:

1. **The unit-shift totient function** $\psi(d) = \#\{a \in (\mathbb{Z}/d\mathbb{Z})^\times :
   a - 1 \in (\mathbb{Z}/d\mathbb{Z})^\times\}$: defines `Nat.unitShiftTotient` and packages it
   as `ArithmeticFunction.unitShiftTotient` in `ArithmeticFunction ℕ`, evaluates boundary values
   at $0, 1, 2$, proves coprime multiplicativity via the Chinese remainder isomorphism
   `ZMod.chineseRemainder`, establishes the prime and prime-power formulas $\psi(p) = p - 2$ and
   $\psi(p^k) = p^{k-1}(p - 2)$ ($k \ge 1$), derives the Euler-product and totient-ratio identities
   over any characteristic-zero field $R$, characterizes strict positivity $\psi(d) > 0 \iff
   \mathrm{Odd}(d)$, and supplies concrete witnesses $\psi(3) = 1$, $\psi(5) = 3$, and
   $\psi(6) = 0$.
2. **Linear congruences modulo $n$ and affine fixed points**: establishes the solvability criterion
   `ZMod.exists_mul_eq_iff` ($\exists x,\, \alpha x = \beta \iff \gcd(\mathrm{val}(\alpha), n) \mid
   \mathrm{val}(\beta)$ for $n > 0$), computes the exact solution-set cardinality
   `ZMod.natCard_mul_eq_of_exists` and `ZMod.natCard_mul_eq`, and characterizes when an affine map
   $x \mapsto ax + b$ ($a \in (\mathbb{Z}/d\mathbb{Z})^\times$, $d \neq 0$) has a unique fixed
   point for every $b$ by the condition $a - 1 \in (\mathbb{Z}/d\mathbb{Z})^\times$
   (`ZMod.natCard_affine_fixed_eq_one_iff_forall`).

## Main declarations

- `Nat.unitShiftTotient`, `Nat.unitShiftTotient_def`: the unit-shift totient function $\psi(d)$.
- `ArithmeticFunction.unitShiftTotient`, `ArithmeticFunction.isMultiplicative_unitShiftTotient`:
  arithmetic-function wrapper and coprime multiplicativity of $\psi$.
- `Nat.unitShiftTotient_prime`, `Nat.unitShiftTotient_prime_pow`: prime and prime-power closed
  forms for $\psi$.
- `Nat.cast_unitShiftTotient_eq_mul_prod`, `Nat.cast_unitShiftTotient_div_totient`: Euler-product
  and totient-ratio identities over any characteristic-zero field.
- `Nat.unitShiftTotient_pos_iff`, `Nat.unitShiftTotient_eq_zero_iff`: parity characterization of
  positivity and vanishing of $\psi(d)$.
- `ZMod.exists_mul_eq_iff`, `ZMod.natCard_mul_eq_of_exists`, `ZMod.natCard_mul_eq`: solvability
  and exact solution count for linear congruences modulo $n > 0$.
- `ZMod.natCard_affine_fixed_eq_one_iff`, `ZMod.natCard_affine_fixed_eq_one_iff_forall`,
  `ZMod.natCard_units_affine_fixed_eq_unitShiftTotient`: affine fixed-point uniqueness
  characterization and bridge to `Nat.unitShiftTotient`.

## References

* Elchin Hasanalizade, *On a conjecture of Deaconescu*, arXiv:2206.10355 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Nat

section UnitShiftTotient

/-- The unit-shift totient $\psi(d)$, counting units $a \in (\mathbb{Z}/d\mathbb{Z})^\times$ for
which $a - 1$ is also a unit in $\mathbb{Z}/d\mathbb{Z}$. -/
noncomputable def unitShiftTotient (d : ℕ) : ℕ :=
  Nat.card {a : (ZMod d)ˣ // IsUnit ((a : ZMod d) - 1)}

/-- Unfolded `Nat.card` definition of `Nat.unitShiftTotient`. -/
theorem unitShiftTotient_def (d : ℕ) :
    d.unitShiftTotient = Nat.card {a : (ZMod d)ˣ // IsUnit ((a : ZMod d) - 1)} := by rfl

/-- At modulus $0$ (`ZMod 0 = ℤ`), no unit $a \in \{1, -1\}$ has $a - 1$ a unit, so
`unitShiftTotient 0 = 0`. -/
@[simp]
theorem unitShiftTotient_zero : unitShiftTotient 0 = 0 := by
  rw [unitShiftTotient_def]
  have hempty : IsEmpty {a : (ZMod 0)ˣ // IsUnit ((a : ZMod 0) - 1)} := by
    refine ⟨fun ⟨a, ha⟩ ↦ ?_⟩
    rcases Int.units_eq_one_or (a : ℤˣ) with h | h
    · have h1 : (a : ZMod 0) = 1 := congrArg (Units.val : ℤˣ → ℤ) h
      rw [h1, sub_self] at ha
      exact not_isUnit_zero ha
    · have h1 : (a : ZMod 0) = -1 := congrArg (Units.val : ℤˣ → ℤ) h
      have h2 := Int.isUnit_iff.mp ha
      rw [h1] at h2
      norm_num at h2
  exact Nat.card_of_isEmpty

/-- At modulus $1$, `ZMod 1` is subsingleton and `unitShiftTotient 1 = 1`. -/
@[simp]
theorem unitShiftTotient_one : unitShiftTotient 1 = 1 := by
  rw [unitShiftTotient_def]
  have h1 : IsUnit ((1 : (ZMod 1)ˣ).val - 1) := by
    rw [Subsingleton.elim ((1 : (ZMod 1)ˣ).val - 1) 1]
    exact isUnit_one
  exact Nat.card_of_subsingleton ⟨1, h1⟩

/-- At modulus $2$, the unique unit $1 \in (\mathbb{Z}/2\mathbb{Z})^\times$ satisfies $1 - 1 = 0$,
so `unitShiftTotient 2 = 0`. -/
@[simp]
theorem unitShiftTotient_two : unitShiftTotient 2 = 0 := by
  rw [unitShiftTotient_def]
  have hempty : IsEmpty {a : (ZMod 2)ˣ // IsUnit ((a : ZMod 2) - 1)} := by
    refine ⟨fun ⟨a, ha⟩ ↦ ?_⟩
    have ha1 : a = 1 := Subsingleton.elim a 1
    rw [ha1, Units.val_one, sub_self] at ha
    exact not_isUnit_zero ha
  exact Nat.card_of_isEmpty

/-- The unit-shift totient is bounded above by Euler's totient: `unitShiftTotient d ≤ totient d`.
-/
theorem unitShiftTotient_le_totient (d : ℕ) : d.unitShiftTotient ≤ d.totient := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · let _ : NeZero d := ⟨hd⟩
    rw [unitShiftTotient_def, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Coprime multiplicativity of `Nat.unitShiftTotient`: if `m.Coprime n`, then
`(m * n).unitShiftTotient = m.unitShiftTotient * n.unitShiftTotient`. -/
theorem unitShiftTotient_mul {m n : ℕ} (h : m.Coprime n) :
    unitShiftTotient (m * n) = unitShiftTotient m * unitShiftTotient n := by
  rw [unitShiftTotient_def, unitShiftTotient_def, unitShiftTotient_def, ← Nat.card_prod]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder h
  let ue : (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  have hue_val : ∀ x : (ZMod (m * n))ˣ,
      e (x : ZMod (m * n)) = (((ue x).1 : ZMod m), ((ue x).2 : ZMod n)) :=
    fun _ ↦ rfl
  have he_isUnit : ∀ z : ZMod (m * n), IsUnit (e z) ↔ IsUnit z := fun z ↦
    ⟨fun hz ↦ e.symm_apply_apply z ▸ e.symm.toRingHom.isUnit_map hz, e.toRingHom.isUnit_map⟩
  refine Nat.card_congr
    { toFun := fun ⟨a, ha⟩ ↦
        ⟨⟨(ue a).1, by
          have hmap : IsUnit (e ((a : ZMod (m * n)) - 1)) := (he_isUnit _).mpr ha
          rw [map_sub, map_one, hue_val, Prod.isUnit_iff] at hmap
          exact hmap.1⟩,
         ⟨(ue a).2, by
          have hmap : IsUnit (e ((a : ZMod (m * n)) - 1)) := (he_isUnit _).mpr ha
          rw [map_sub, map_one, hue_val, Prod.isUnit_iff] at hmap
          exact hmap.2⟩⟩
      invFun := fun ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ ↦
        ⟨ue.symm (u₁, u₂), by
          rw [← he_isUnit, map_sub, map_one, hue_val, ue.apply_symm_apply, Prod.isUnit_iff]
          exact ⟨hu₁, hu₂⟩⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (ue.symm_apply_apply a)
      right_inv := fun ⟨⟨u₁, _⟩, ⟨u₂, _⟩⟩ ↦ by
        ext <;> simp }

/-- Closed-form prime-power evaluation of `Nat.unitShiftTotient`: for a prime $p$ and $k > 0$,
`unitShiftTotient (p ^ k) = p ^ (k - 1) * (p - 2)`. -/
theorem unitShiftTotient_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    unitShiftTotient (p ^ k) = p ^ (k - 1) * (p - 2) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let _ : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
  have hpk : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hpi_cast : ∀ x : ZMod (p ^ k), π x = (x.val : ZMod p) := fun x ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  have hisUnit_iff : ∀ x : ZMod (p ^ k), IsUnit x ↔ π x ≠ 0 := fun x ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hk, hpi_cast, ne_eq, ZMod.natCast_eq_zero_iff]
  have e1 : {a : (ZMod (p ^ k))ˣ // IsUnit ((a : ZMod (p ^ k)) - 1)} ≃
      {x : ZMod (p ^ k) // π x ≠ 0 ∧ π x ≠ 1} :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨(a : ZMod (p ^ k)),
        (hisUnit_iff _).mp a.isUnit, fun h1 ↦ by
          have hsub : π ((a : ZMod (p ^ k)) - 1) = 0 := by rw [map_sub, map_one, h1, sub_self]
          exact (hisUnit_iff _).mp ha hsub⟩
      invFun := fun ⟨x, hx0, hx1⟩ ↦
        ⟨((hisUnit_iff x).mpr hx0).unit, (hisUnit_iff (x - 1)).mpr (by
          rw [map_sub, map_one, sub_ne_zero]
          exact hx1)⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext rfl }
  let S := {u : ZMod p // u ≠ 0 ∧ u ≠ 1}
  have hpi_lift : ∀ (u : ZMod p) (q : ZMod (p ^ (k - 1))),
      π ((u.val + p * q.val : ℕ) : ZMod (p ^ k)) = u := fun u q ↦ by
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  have hlt_sum : ∀ (u : ZMod p) (q : ZMod (p ^ (k - 1))), u.val + p * q.val < p ^ k :=
    fun u q ↦ by
      have h1 : u.val < p := ZMod.val_lt u
      have h2 : q.val < p ^ (k - 1) := ZMod.val_lt q
      calc u.val + p * q.val < p + p * q.val := Nat.add_lt_add_right h1 _
      _ = p * (q.val + 1) := by ring
      _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p h2
      _ = p ^ k := hpk.symm
  have e2 : {x : ZMod (p ^ k) // π x ≠ 0 ∧ π x ≠ 1} ≃ ZMod (p ^ (k - 1)) × S :=
    { toFun := fun ⟨x, hx0, hx1⟩ ↦
        ⟨((x.val / p : ℕ) : ZMod (p ^ (k - 1))), ⟨π x, hx0, hx1⟩⟩
      invFun := fun ⟨q, ⟨u, hu0, hu1⟩⟩ ↦
        ⟨((u.val + p * q.val : ℕ) : ZMod (p ^ k)),
          by rwa [hpi_lift], by rwa [hpi_lift]⟩
      left_inv := fun ⟨x, _, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have hlt_q : x.val / p < p ^ (k - 1) := by
          rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm, ← hpk]
          exact ZMod.val_lt x
        have hu_val : (π x).val = x.val % p := by
          rw [hpi_cast, ZMod.val_natCast]
        rw [ZMod.val_natCast_of_lt hlt_q, hu_val, Nat.mod_add_div, ZMod.natCast_zmod_val]
      right_inv := fun ⟨q, ⟨u, _, _⟩⟩ ↦ by
        apply Prod.ext
        · dsimp only
          rw [ZMod.val_natCast_of_lt (hlt_sum u q), Nat.add_mul_div_left _ _ hp.pos,
            Nat.div_eq_of_lt (ZMod.val_lt u), zero_add, ZMod.natCast_zmod_val]
        · exact Subtype.ext (hpi_lift u q) }
  have hS : Nat.card S = p - 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun u : ZMod p ↦ u ≠ 0 ∧ u ≠ 1) = Finset.univ \ {0, 1} := by
      ext u
      simp
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
      Finset.card_pair (zero_ne_one' (ZMod p))]
  rw [unitShiftTotient_def, Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_zmod, hS]

/-- At any prime $p$, `unitShiftTotient p = p - 2`. -/
theorem unitShiftTotient_prime {p : ℕ} (hp : p.Prime) : unitShiftTotient p = p - 2 := by
  simpa using unitShiftTotient_prime_pow hp one_pos

end UnitShiftTotient

end Nat

namespace ArithmeticFunction

/-- The unit-shift totient function $\psi \in \mathcal{A}(\mathbb{N})$ given by
`Nat.unitShiftTotient`. -/
noncomputable def unitShiftTotient : ArithmeticFunction ℕ where
  toFun := Nat.unitShiftTotient
  map_zero' := Nat.unitShiftTotient_zero

/-- Unfolded `ZeroHom` definition of `ArithmeticFunction.unitShiftTotient`. -/
theorem unitShiftTotient_def :
    unitShiftTotient = ⟨Nat.unitShiftTotient, Nat.unitShiftTotient_zero⟩ := by rfl

/-- Pointwise evaluation of `ArithmeticFunction.unitShiftTotient` at `d : ℕ`. -/
@[simp, grind =]
theorem unitShiftTotient_apply (d : ℕ) : unitShiftTotient d = d.unitShiftTotient := by rfl

/-- `ArithmeticFunction.unitShiftTotient` is a multiplicative arithmetic function. -/
@[arith_mult]
theorem isMultiplicative_unitShiftTotient : unitShiftTotient.IsMultiplicative :=
  ⟨Nat.unitShiftTotient_one, fun h ↦ Nat.unitShiftTotient_mul h⟩

end ArithmeticFunction

namespace Nat

section ProductAndParity

/-- Prime-power factorization formula for `Nat.unitShiftTotient`: for $d \neq 0$,
$\psi(d) = \prod_{p \in \mathcal{P}(d)} p^{v_p(d) - 1}(p - 2)$. -/
theorem unitShiftTotient_eq_prod_factorization {d : ℕ} (hd : d ≠ 0) :
    d.unitShiftTotient = d.factorization.prod fun p k ↦ p ^ (k - 1) * (p - 2) := by
  rw [← ArithmeticFunction.unitShiftTotient_apply,
    ArithmeticFunction.isMultiplicative_unitShiftTotient.multiplicative_factorization _ hd]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  have hk : 0 < d.factorization p := pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  rw [ArithmeticFunction.unitShiftTotient_apply,
    unitShiftTotient_prime_pow (prime_of_mem_primeFactors hp) hk]

/-- Multiplicative prime-factor clearing identity:
$\psi(d) \prod_{p \in \mathcal{P}(d)} p = d \prod_{p \in \mathcal{P}(d)} (p - 2)$. -/
theorem unitShiftTotient_mul_prod_primeFactors (d : ℕ) :
    d.unitShiftTotient * ∏ p ∈ d.primeFactors, p = d * ∏ p ∈ d.primeFactors, (p - 2) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [unitShiftTotient_eq_prod_factorization hd]
    nth_rw 3 [← prod_factorization_pow_eq_self hd]
    simp only [prod_primeFactors_prod_factorization, ← Finsupp.prod_mul]
    refine Finsupp.prod_congr fun p hp ↦ ?_
    rw [Finsupp.mem_support_iff, ← pos_iff_ne_zero] at hp
    rw [mul_comm, ← mul_assoc, ← pow_succ', Nat.sub_one, Nat.succ_pred_eq_of_pos hp]

/-- Cross-multiplication identity comparing `unitShiftTotient` and `totient`:
$\psi(d) \prod_{p \in \mathcal{P}(d)} (p - 1) = \varphi(d) \prod_{p \in \mathcal{P}(d)} (p - 2)$. -/
theorem unitShiftTotient_mul_prod_primeFactors_sub_one (d : ℕ) :
    d.unitShiftTotient * ∏ p ∈ d.primeFactors, (p - 1) =
      d.totient * ∏ p ∈ d.primeFactors, (p - 2) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hpos : 0 < d * ∏ p ∈ d.primeFactors, p :=
      mul_pos (Nat.pos_of_ne_zero hd) (Finset.prod_pos fun p hp ↦ pos_of_mem_primeFactors hp)
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc
      (d * ∏ p ∈ d.primeFactors, p) * (d.unitShiftTotient * ∏ p ∈ d.primeFactors, (p - 1))
        = (d.unitShiftTotient * ∏ p ∈ d.primeFactors, p) *
            (d * ∏ p ∈ d.primeFactors, (p - 1)) := by ring
      _ = (d * ∏ p ∈ d.primeFactors, (p - 2)) * (d.totient * ∏ p ∈ d.primeFactors, p) := by
          rw [unitShiftTotient_mul_prod_primeFactors, totient_mul_prod_primeFactors]
      _ = (d * ∏ p ∈ d.primeFactors, p) * (d.totient * ∏ p ∈ d.primeFactors, (p - 2)) := by ring

/-- Euler-product formula for `Nat.unitShiftTotient` over any characteristic-zero field $R$:
$\psi(d) = d \prod_{p \in \mathcal{P}(d)} (1 - 2 / p)$ in $R$. -/
theorem cast_unitShiftTotient_eq_mul_prod {R : Type*} [Field R] [CharZero R] (d : ℕ) :
    (d.unitShiftTotient : R) = (d : R) * ∏ p ∈ d.primeFactors, (1 - 2 / (p : R)) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hprod_ne : (∏ p ∈ d.primeFactors, (p : R)) ≠ 0 := by
      rw [← Nat.cast_prod, Nat.cast_ne_zero]
      exact (Finset.prod_pos fun p hp ↦ pos_of_mem_primeFactors hp).ne'
    have hcast := congrArg (Nat.cast : ℕ → R) (unitShiftTotient_mul_prod_primeFactors d)
    push_cast at hcast
    have hdiv := eq_div_of_mul_eq hprod_ne hcast
    rw [hdiv, mul_div_assoc]
    congr 1
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := prime_of_mem_primeFactors hp
    have hp_ne : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    rw [Nat.cast_sub hp_prime.two_le, Nat.cast_ofNat, sub_div, div_self hp_ne]

/-- Ratio formula comparing `Nat.unitShiftTotient` and `Nat.totient` over any characteristic-zero
field $R$ for $d \neq 0$:
$\psi(d) / \varphi(d) = \prod_{p \in \mathcal{P}(d)} (p - 2) / (p - 1)$ in $R$. -/
theorem cast_unitShiftTotient_div_totient {R : Type*} [Field R] [CharZero R] {d : ℕ}
    (hd : d ≠ 0) :
    (d.unitShiftTotient : R) / (d.totient : R) =
      ∏ p ∈ d.primeFactors, ((p : R) - 2) / ((p : R) - 1) := by
  have htot_ne : (d.totient : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd)).ne'
  have hsub_ne : (∏ p ∈ d.primeFactors, ((p : R) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hp_prime : p.Prime := prime_of_mem_primeFactors hp
    exact sub_ne_zero.mpr (by exact_mod_cast hp_prime.ne_one)
  have hcast := congrArg (Nat.cast : ℕ → R) (unitShiftTotient_mul_prod_primeFactors_sub_one d)
  push_cast at hcast
  have hp1 : (∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : R)) =
      ∏ p ∈ d.primeFactors, ((p : R) - 1) :=
    Finset.prod_congr rfl fun p hp ↦ by
      rw [Nat.cast_sub (prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  have hp2 : (∏ p ∈ d.primeFactors, ((p - 2 : ℕ) : R)) =
      ∏ p ∈ d.primeFactors, ((p : R) - 2) :=
    Finset.prod_congr rfl fun p hp ↦ by
      rw [Nat.cast_sub (prime_of_mem_primeFactors hp).two_le, Nat.cast_ofNat]
  rw [hp1, hp2] at hcast
  rw [Finset.prod_div_distrib, div_eq_div_iff htot_ne hsub_ne]
  exact hcast.trans (mul_comm _ _)

/-- Positivity characterization of `Nat.unitShiftTotient`: `0 < unitShiftTotient d ↔ Odd d`. -/
theorem unitShiftTotient_pos_iff {d : ℕ} : 0 < d.unitShiftTotient ↔ Odd d := by
  constructor
  · intro hpos
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    rcases eq_or_ne d 0 with rfl | hd
    · simp at hpos
    · have h2 : 2 ∣ d := hnot.two_dvd
      have hne : Nonempty {a : (ZMod d)ˣ // IsUnit ((a : ZMod d) - 1)} :=
        (Nat.card_pos_iff.mp (by rwa [← unitShiftTotient_def])).1
      obtain ⟨a, ha⟩ := hne
      have hcast_u : IsUnit (ZMod.cast (a : ZMod d) : ZMod 2) := ZMod.isUnit_cast_of_dvd h2 a
      have hcast_sub : IsUnit (ZMod.cast ((a : ZMod d) - 1) : ZMod 2) :=
        ZMod.isUnit_cast_of_dvd h2 ha.unit
      have h1 : (ZMod.cast (a : ZMod d) : ZMod 2) = 1 := by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (ZMod.cast (a : ZMod d)) with h0 | h1
        · exact False.elim (not_isUnit_zero (h0 ▸ hcast_u))
        · exact h1
      have h0 : (ZMod.cast ((a : ZMod d) - 1) : ZMod 2) = 0 := by
        rw [← ZMod.castHom_apply (h := h2), map_sub, map_one, ZMod.castHom_apply, h1, sub_self]
      rw [h0] at hcast_sub
      exact not_isUnit_zero hcast_sub
  · intro hodd
    have hcop : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat
    let a : (ZMod d)ˣ := ZMod.unitOfCoprime 2 hcop
    have ha : IsUnit ((a : ZMod d) - 1) := by
      have heq : (a : ZMod d) - 1 = 1 := by
        rw [ZMod.coe_unitOfCoprime]
        norm_num
      rw [heq]
      exact isUnit_one
    rw [unitShiftTotient_def]
    exact Nat.card_pos_iff.mpr ⟨⟨a, ha⟩, Subtype.finite⟩

/-- Vanishing characterization of `Nat.unitShiftTotient`: `unitShiftTotient d = 0 ↔ Even d`. -/
theorem unitShiftTotient_eq_zero_iff {d : ℕ} : d.unitShiftTotient = 0 ↔ Even d := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, unitShiftTotient_pos_iff,
    Nat.not_even_iff_odd]

/-- Concrete positive witness: `unitShiftTotient 3 = 1`. -/
theorem unitShiftTotient_three : unitShiftTotient 3 = 1 := by
  rw [unitShiftTotient_prime Nat.prime_three]

/-- Concrete positive witness: `unitShiftTotient 5 = 3`. -/
theorem unitShiftTotient_five : unitShiftTotient 5 = 3 := by
  rw [unitShiftTotient_prime (by decide : Nat.Prime 5)]

/-- Concrete negative witness: `unitShiftTotient 6 = 0`. -/
theorem unitShiftTotient_six : unitShiftTotient 6 = 0 :=
  unitShiftTotient_eq_zero_iff.mpr (by decide : Even 6)

end ProductAndParity

end Nat

namespace ZMod

section LinearCongruences

/-- Solvability criterion for linear congruences modulo $n > 0$:
$\alpha x = \beta$ has a solution in `ZMod n` if and only if `Nat.gcd α.val n ∣ β.val`. -/
theorem exists_mul_eq_iff {n : ℕ} (hn : 0 < n) (α β : ZMod n) :
    (∃ x : ZMod n, α * x = β) ↔ Nat.gcd α.val n ∣ β.val := by
  let _ : NeZero n := ⟨hn.ne'⟩
  constructor
  · rintro ⟨x, hx⟩
    have hmod : α.val * x.val ≡ β.val [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa [ZMod.natCast_zmod_val] using hx
    have hdvd_mod : Nat.gcd α.val n ∣ (α.val * x.val) % n :=
      (Nat.dvd_mod_iff (Nat.gcd_dvd_right α.val n)).mpr
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_left α.val n) x.val)
    rw [hmod, Nat.mod_eq_of_lt (ZMod.val_lt β)] at hdvd_mod
    exact hdvd_mod
  · rintro ⟨q, hq⟩
    refine ⟨α⁻¹ * (q : ZMod n), ?_⟩
    calc
      α * (α⁻¹ * (q : ZMod n)) = (α * α⁻¹) * (q : ZMod n) := (mul_assoc _ _ _).symm
      _ = ((Nat.gcd α.val n * q : ℕ) : ZMod n) := by
          rw [ZMod.mul_inv_eq_gcd, Nat.cast_mul]
      _ = (β.val : ZMod n) := by rw [hq]
      _ = β := ZMod.natCast_zmod_val β

/-- Exact cardinality of the solution set of a solvable linear congruence modulo $n > 0$:
`Nat.card {x : ZMod n // α * x = β} = Nat.gcd α.val n`. -/
theorem natCard_mul_eq_of_exists {n : ℕ} (hn : 0 < n) {α β : ZMod n}
    (h : ∃ x : ZMod n, α * x = β) :
    Nat.card {x : ZMod n // α * x = β} = Nat.gcd α.val n := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨x₀, hx₀⟩ := h
  let g := Nat.gcd α.val n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right α.val hn
  let a₀ := α.val / g
  let n₀ := n / g
  have ha₀ : α.val = g * a₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left α.val n)).symm
  have hn₀ : n = g * n₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right α.val n)).symm
  have hn₀_pos : 0 < n₀ := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right α.val n)) hg_pos
  have hcop : Nat.Coprime a₀ n₀ := Nat.coprime_div_gcd_div_gcd hg_pos
  have eShift : {x : ZMod n // α * x = β} ≃ {y : ZMod n // α * y = 0} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x - x₀, by rw [mul_sub, hx, hx₀, sub_self]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨y + x₀, by rw [mul_add, hy, zero_add, hx₀]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (sub_add_cancel x x₀)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (add_sub_cancel_right y x₀) }
  have hker_iff : ∀ y : ZMod n, α * y = 0 ↔ n₀ ∣ y.val := fun y ↦ by
    have hmul_cast : α * y = ((α.val * y.val : ℕ) : ZMod n) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hmul_cast, ZMod.natCast_eq_zero_iff]
    constructor
    · intro hdvd
      have hdvd' : g * n₀ ∣ g * a₀ * y.val := by
        rwa [← ha₀, ← hn₀]
      rw [mul_assoc] at hdvd'
      exact hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg_pos hdvd')
    · rintro ⟨k, hk⟩
      have hdvd' : g * n₀ ∣ g * a₀ * y.val := by
        rw [hk]
        exact ⟨a₀ * k, by ring⟩
      rwa [← ha₀, ← hn₀] at hdvd'
  have eKer : {y : ZMod n // α * y = 0} ≃ Fin g :=
    { toFun := fun ⟨y, hy⟩ ↦
        ⟨y.val / n₀, by
          rw [Nat.div_lt_iff_lt_mul hn₀_pos, ← hn₀]
          exact ZMod.val_lt y⟩
      invFun := fun k ↦
        ⟨((n₀ * k.val : ℕ) : ZMod n), (hker_iff _).mpr (by
          have hlt : n₀ * k.val < n := by
            calc n₀ * k.val < n₀ * g := (Nat.mul_lt_mul_left hn₀_pos).mpr k.isLt
            _ = g * n₀ := mul_comm n₀ g
            _ = n := hn₀.symm
          rw [ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_right n₀ k.val)⟩
      left_inv := fun ⟨y, hy⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have hdvd := (hker_iff y).mp hy
        rw [Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
      right_inv := fun k ↦ by
        apply Fin.ext
        dsimp only
        have hlt : n₀ * k.val < n := by
          calc n₀ * k.val < n₀ * g := (Nat.mul_lt_mul_left hn₀_pos).mpr k.isLt
          _ = g * n₀ := mul_comm n₀ g
          _ = n := hn₀.symm
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ hn₀_pos] }
  rw [Nat.card_congr (eShift.trans eKer), Nat.card_fin]

/-- Unconditional solution-set cardinality for linear congruences modulo $n > 0$:
`Nat.card {x : ZMod n // α * x = β}` equals `Nat.gcd α.val n` if `Nat.gcd α.val n ∣ β.val`,
and $0$ otherwise. -/
theorem natCard_mul_eq {n : ℕ} (hn : 0 < n) (α β : ZMod n) :
    Nat.card {x : ZMod n // α * x = β} =
      if Nat.gcd α.val n ∣ β.val then Nat.gcd α.val n else 0 := by
  by_cases hdvd : Nat.gcd α.val n ∣ β.val
  · rw [ite_eq_left hdvd]
    exact natCard_mul_eq_of_exists hn ((exists_mul_eq_iff hn α β).mpr hdvd)
  · rw [ite_eq_right hdvd]
    have hempty : IsEmpty {x : ZMod n // α * x = β} :=
      ⟨fun ⟨x, hx⟩ ↦ hdvd ((exists_mul_eq_iff hn α β).mp ⟨x, hx⟩)⟩
    exact Nat.card_of_isEmpty

/-- An affine map $x \mapsto ax + b$ on $\mathbb{Z}/d\mathbb{Z}$ ($d \neq 0$) has a unique fixed
point if and only if $a - 1$ is a unit in $\mathbb{Z}/d\mathbb{Z}$. -/
theorem natCard_affine_fixed_eq_one_iff {d : ℕ} (hd : d ≠ 0) (a b : ZMod d) :
    Nat.card {x : ZMod d // a * x + b = x} = 1 ↔ IsUnit (a - 1) := by
  let _ : NeZero d := ⟨hd⟩
  have hsub : ∀ x : ZMod d, (a * x + b = x) ↔ (a - 1) * x = -b := fun x ↦ by
    constructor
    · intro h
      calc (a - 1) * x = (a * x + b) - x - b := by ring
      _ = x - x - b := by rw [h]
      _ = -b := by ring
    · intro h
      have h' : a * x - x = -b := by simpa [sub_mul, one_mul] using h
      calc a * x + b = (a * x - x) + x + b := by ring
      _ = -b + x + b := by rw [h']
      _ = x := by ring
  have heq : Nat.card {x : ZMod d // a * x + b = x} =
      Nat.card {x : ZMod d // (a - 1) * x = -b} :=
    Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (hsub x).mp hx⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, (hsub x).mpr hx⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [heq]
  constructor
  · intro hcard
    have hne : Nonempty {x : ZMod d // (a - 1) * x = -b} :=
      (Nat.card_pos_iff.mp (hcard ▸ Nat.one_pos)).1
    have hgcd : Nat.gcd (a - 1).val d = 1 := by
      rw [← natCard_mul_eq_of_exists (Nat.pos_of_ne_zero hd) ⟨_, hne.some.prop⟩]
      exact hcard
    have hcop : IsUnit ((a - 1).val : ZMod d) :=
      (ZMod.isUnit_iff_coprime (a - 1).val d).mpr (Nat.coprime_iff_gcd_eq_one.mpr hgcd)
    rwa [ZMod.natCast_zmod_val] at hcop
  · intro hu
    obtain ⟨u, hu_eq⟩ := hu
    have huniq : Subsingleton {x : ZMod d // (a - 1) * x = -b} :=
      ⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ by
        ext1
        have hu₁ : (u : ZMod d) * x₁ = -b := hu_eq.symm ▸ hx₁
        have hu₂ : (u : ZMod d) * x₂ = -b := hu_eq.symm ▸ hx₂
        calc
          x₁ = (u⁻¹ : (ZMod d)ˣ) * ((u : ZMod d) * x₁) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (u⁻¹ : (ZMod d)ˣ) * ((u : ZMod d) * x₂) := by rw [hu₁, hu₂]
          _ = x₂ := by rw [← mul_assoc, Units.inv_mul, one_mul]⟩
    exact Nat.card_of_subsingleton ⟨(u⁻¹ : (ZMod d)ˣ) * (-b), by
      rw [← hu_eq, ← mul_assoc, Units.mul_inv, one_mul]⟩

/-- For $d \neq 0$ and $a \in (\mathbb{Z}/d\mathbb{Z})^\times$, every affine map $x \mapsto ax +
b$ has a unique fixed point if and only if $a - 1 \in (\mathbb{Z}/d\mathbb{Z})^\times$. -/
theorem natCard_affine_fixed_eq_one_iff_forall {d : ℕ} (hd : d ≠ 0) (a : (ZMod d)ˣ) :
    (∀ b : ZMod d, Nat.card {x : ZMod d // (a : ZMod d) * x + b = x} = 1) ↔
      IsUnit ((a : ZMod d) - 1) :=
  ⟨fun h ↦ (natCard_affine_fixed_eq_one_iff hd (a : ZMod d) 0).mp (h 0),
    fun hu b ↦ (natCard_affine_fixed_eq_one_iff hd (a : ZMod d) b).mpr hu⟩

/-- For $d \neq 0$, the number of units $a \in (\mathbb{Z}/d\mathbb{Z})^\times$ for which every
affine map $x \mapsto ax + b$ has a unique fixed point equals `d.unitShiftTotient`. -/
theorem natCard_units_affine_fixed_eq_unitShiftTotient {d : ℕ} (hd : d ≠ 0) :
    Nat.card {a : (ZMod d)ˣ //
      ∀ b : ZMod d, Nat.card {x : ZMod d // (a : ZMod d) * x + b = x} = 1} =
      d.unitShiftTotient := by
  rw [Nat.unitShiftTotient_def]
  refine Nat.card_congr
    { toFun := fun ⟨a, ha⟩ ↦ ⟨a, (natCard_affine_fixed_eq_one_iff_forall hd a).mp ha⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨a, (natCard_affine_fixed_eq_one_iff_forall hd a).mpr ha⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Concrete positive witness for linear congruences: $2x = 4$ in $\mathbb{Z}/6\mathbb{Z}$ has
exactly $\gcd(2, 6) = 2$ solutions. -/
theorem natCard_mul_eq_two_witness :
    Nat.card {x : ZMod 6 // (2 : ZMod 6) * x = 4} = 2 := by
  rw [natCard_mul_eq (by decide : 0 < 6)]
  decide

/-- Concrete negative witness for linear congruences: $2x = 3$ has no solution in
$\mathbb{Z}/6\mathbb{Z}$ because $\gcd(2, 6) = 2 \nmid 3$. -/
theorem not_exists_mul_eq_witness : ¬ ∃ x : ZMod 6, (2 : ZMod 6) * x = 3 := by
  rw [exists_mul_eq_iff (by decide : 0 < 6)]
  decide

end LinearCongruences

end ZMod
