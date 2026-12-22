module

public import PaperLib.NumberTheory.ArithmeticFunction.UnitShiftTotient

/-!
# Alder's $(m, 2)$-Totient Function

This module develops Alder's $(m, 2)$-totient function $A_2(m)$ (also denoted $\varphi_2(m)$),
defined for $m \in \mathbb{N}$ by counting residues $0 \le r < m$ satisfying both $\gcd(r, m) = 1$
and $\gcd(2r + 1, m) = 1$:

1. **Definition, unit-group bridge, and upper bound**: defines `Nat.alderTwoTotient` and its
   arithmetic-function wrapper `ArithmeticFunction.alderTwoTotient`, establishes the boundary values
   $A_2(0) = 0$ and $A_2(1) = 1$, bridges $A_2(m)$ for $m \neq 0$ to the unit-group cardinality
   `Nat.card {r : (ZMod m)ˣ // IsUnit ((2 : ZMod m) * (r : ZMod m) + 1)}`
   (`Nat.alderTwoTotient_eq_natCard_zmod`), and proves the Euler-totient bound
   $A_2(m) \le \varphi(m)$ (`Nat.alderTwoTotient_le_totient`).
2. **Multiplicativity and prime-power formulas**: proves coprime multiplicativity
   `Nat.alderTwoTotient_mul` via `ZMod.chineseRemainder` (yielding
   `ArithmeticFunction.isMultiplicative_alderTwoTotient`), identifies $A_2(m) = \psi(m)$ with
   `Nat.unitShiftTotient` on odd moduli (`Nat.alderTwoTotient_eq_unitShiftTotient_of_odd`) via
   the unit bijection $r \mapsto -2r$ on $(\mathbb{Z}/m\mathbb{Z})^\times$, computes $A_2(2^c) =
   2^{c - 1}$ for $c > 0$ (`Nat.alderTwoTotient_two_pow`), and derives the general prime-power and
   prime closed forms (`Nat.alderTwoTotient_prime_pow`, `Nat.alderTwoTotient_prime`).
3. **Factorization, positivity, and classification of $A_2(m) = 1$**: proves the prime-power
   factorization formula `Nat.alderTwoTotient_eq_prod_factorization`, characterizes strict
   positivity `Nat.alderTwoTotient_pos_iff` ($A_2(m) > 0 \iff m > 0$), classifies all positive
   solutions to $A_2(m) = 1$ as $m \in \{1, 2, 3, 6\}$ (`Nat.alderTwoTotient_eq_one_iff`), and
   supplies concrete witnesses at $m = 2, 3, 4, 5, 6, 7$.

## Main declarations

- `Nat.alderTwoTotient`, `Nat.alderTwoTotient_def`, `Nat.alderTwoTotient_zero`,
  `Nat.alderTwoTotient_one`: definition and boundary values of $A_2(m)$.
- `Nat.alderTwoTotient_eq_natCard_zmod`, `Nat.alderTwoTotient_le_totient`:
  $(\mathbb{Z}/m\mathbb{Z})^\times$ unit-pair characterization for $m \neq 0$ and upper bound
  $A_2(m) \le \varphi(m)$.
- `Nat.alderTwoTotient_mul`, `ArithmeticFunction.alderTwoTotient`,
  `ArithmeticFunction.alderTwoTotient_def`, `ArithmeticFunction.alderTwoTotient_apply`,
  `ArithmeticFunction.isMultiplicative_alderTwoTotient`: coprime multiplicativity and
  `ArithmeticFunction ℕ` API.
- `Nat.alderTwoTotient_eq_unitShiftTotient_of_odd`, `Nat.alderTwoTotient_two_pow`,
  `Nat.alderTwoTotient_prime_pow_of_ne_two`, `Nat.alderTwoTotient_prime_pow`,
  `Nat.alderTwoTotient_prime`: bridge to `Nat.unitShiftTotient` on odd moduli and closed-form
  prime and prime-power formulas.
- `Nat.alderTwoTotient_eq_prod_factorization`, `Nat.alderTwoTotient_pos_iff`,
  `Nat.alderTwoTotient_eq_one_iff`: factorization product, positivity equivalence, and
  classification of $A_2(m) = 1$.
- `Nat.alderTwoTotient_two`, `Nat.alderTwoTotient_three`, `Nat.alderTwoTotient_four`,
  `Nat.alderTwoTotient_five`, `Nat.alderTwoTotient_six`, `Nat.alderTwoTotient_seven`: concrete
  witnesses for $m \in \{2, 3, 4, 5, 6, 7\}$.

## References

* Jonathan Sakunkoo, Annabella Sakunkoo, Dana Paquin, *Collinear Interior Lattice Points in
  Triangles Satisfying $B(T)\in\{4,5\}$*, arXiv:2608.00889 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Nat

section AlderTotient

/-- Alder's $(m, 2)$-totient function $A_2(m)$, counting residues $0 \le r < m$ such that both
$r$ and $2r + 1$ are coprime to $m$. At $m = 0$, the empty range gives `alderTwoTotient 0 = 0`. -/
def alderTwoTotient (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun r ↦ Nat.Coprime r m ∧ Nat.Coprime (2 * r + 1) m).card

/-- Unfolded `Finset.range` cardinality definition of `Nat.alderTwoTotient`. -/
theorem alderTwoTotient_def (m : ℕ) :
    m.alderTwoTotient =
      ((Finset.range m).filter fun r ↦ Nat.Coprime r m ∧ Nat.Coprime (2 * r + 1) m).card := by
  rfl

/-- At modulus $0$, `alderTwoTotient 0 = 0`. -/
@[simp]
theorem alderTwoTotient_zero : alderTwoTotient 0 = 0 := rfl

/-- At modulus $1$, the unique residue $0 \in \{0\}$ satisfies $\gcd(0, 1) = \gcd(1, 1) = 1$, so
`alderTwoTotient 1 = 1`. -/
@[simp]
theorem alderTwoTotient_one : alderTwoTotient 1 = 1 := rfl

/-- For every nonzero modulus $m \neq 0$, `Nat.alderTwoTotient m` equals the number of units
$r \in (\mathbb{Z}/m\mathbb{Z})^\times$ for which $2r + 1$ is also a unit in
$\mathbb{Z}/m\mathbb{Z}$. -/
theorem alderTwoTotient_eq_natCard_zmod (m : ℕ) (hm : m ≠ 0) :
    m.alderTwoTotient =
      Nat.card {r : (ZMod m)ˣ // IsUnit ((2 : ZMod m) * (r : ZMod m) + 1)} := by
  let _ : NeZero m := ⟨hm⟩
  let S := (Finset.range m).filter fun r ↦ Nat.Coprime r m ∧ Nat.Coprime (2 * r + 1) m
  have e : S ≃ {r : (ZMod m)ˣ // IsUnit ((2 : ZMod m) * (r : ZMod m) + 1)} :=
    { toFun := fun ⟨r, hr⟩ ↦
        let hmem := Finset.mem_filter.mp hr
        let hcop1 := hmem.2.1
        let hcop2 := hmem.2.2
        ⟨ZMod.unitOfCoprime r hcop1, by
          have hcast : (2 : ZMod m) * (ZMod.unitOfCoprime r hcop1 : ZMod m) + 1 =
              ((2 * r + 1 : ℕ) : ZMod m) := by
            rw [ZMod.coe_unitOfCoprime]
            push_cast
            ring
          rw [hcast]
          exact (ZMod.isUnit_iff_coprime (2 * r + 1) m).mpr hcop2⟩
      invFun := fun ⟨u, hu⟩ ↦
        ⟨(u : ZMod m).val, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (ZMod.val_lt (u : ZMod m)),
            ZMod.val_coe_unit_coprime u,
            (ZMod.isUnit_iff_coprime (2 * (u : ZMod m).val + 1) m).mp (by
              have hcast : ((2 * (u : ZMod m).val + 1 : ℕ) : ZMod m) =
                  (2 : ZMod m) * (u : ZMod m) + 1 := by
                push_cast
                rw [ZMod.natCast_zmod_val]
              rwa [hcast])⟩⟩
      left_inv := fun ⟨r, hr⟩ ↦ by
        ext
        dsimp only
        rw [ZMod.coe_unitOfCoprime,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)]
      right_inv := fun ⟨u, _⟩ ↦ by
        apply Subtype.ext
        apply Units.ext
        dsimp only
        rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val] }
  rw [alderTwoTotient_def, ← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

/-- Alder's $(m, 2)$-totient is bounded above by Euler's totient:
`m.alderTwoTotient ≤ m.totient`. -/
theorem alderTwoTotient_le_totient (m : ℕ) : m.alderTwoTotient ≤ m.totient := by
  rw [alderTwoTotient_def, Nat.totient_eq_card_coprime]
  refine Finset.card_le_card fun r hr ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
  exact ⟨hr.1, hr.2.1.symm⟩

/-- Coprime multiplicativity of `Nat.alderTwoTotient`: if `m.Coprime n`, then
`(m * n).alderTwoTotient = m.alderTwoTotient * n.alderTwoTotient`. -/
theorem alderTwoTotient_mul {m n : ℕ} (h : m.Coprime n) :
    alderTwoTotient (m * n) = alderTwoTotient m * alderTwoTotient n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  rw [alderTwoTotient_eq_natCard_zmod (m * n) hmn, alderTwoTotient_eq_natCard_zmod m hm,
    alderTwoTotient_eq_natCard_zmod n hn, ← Nat.card_prod]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder h
  let ue : (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  have hue_val : ∀ x : (ZMod (m * n))ˣ,
      e (x : ZMod (m * n)) = (((ue x).1 : ZMod m), ((ue x).2 : ZMod n)) :=
    fun _ ↦ rfl
  have he_isUnit : ∀ z : ZMod (m * n), IsUnit (e z) ↔ IsUnit z := fun z ↦
    ⟨fun hz ↦ e.symm_apply_apply z ▸ e.symm.toRingHom.isUnit_map hz, e.toRingHom.isUnit_map⟩
  have he_two : e (2 : ZMod (m * n)) = ((2 : ZMod m), (2 : ZMod n)) := by
    rw [← one_add_one_eq_two, map_add, map_one]
    exact Prod.ext one_add_one_eq_two one_add_one_eq_two
  refine Nat.card_congr
    { toFun := fun ⟨r, hr⟩ ↦
        ⟨⟨(ue r).1, by
          have hmap : IsUnit (e ((2 : ZMod (m * n)) * (r : ZMod (m * n)) + 1)) :=
            (he_isUnit _).mpr hr
          rw [map_add, map_mul, map_one, he_two, hue_val, Prod.mk_mul_mk, Prod.mk_add_mk,
            Prod.fst_one, Prod.snd_one, Prod.isUnit_iff] at hmap
          exact hmap.1⟩,
         ⟨(ue r).2, by
          have hmap : IsUnit (e ((2 : ZMod (m * n)) * (r : ZMod (m * n)) + 1)) :=
            (he_isUnit _).mpr hr
          rw [map_add, map_mul, map_one, he_two, hue_val, Prod.mk_mul_mk, Prod.mk_add_mk,
            Prod.fst_one, Prod.snd_one, Prod.isUnit_iff] at hmap
          exact hmap.2⟩⟩
      invFun := fun ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ ↦
        ⟨ue.symm (u₁, u₂), by
          rw [← he_isUnit, map_add, map_mul, map_one, he_two, hue_val, ue.apply_symm_apply,
            Prod.mk_mul_mk, Prod.mk_add_mk, Prod.fst_one, Prod.snd_one, Prod.isUnit_iff]
          exact ⟨hu₁, hu₂⟩⟩
      left_inv := fun ⟨r, _⟩ ↦ Subtype.ext (ue.symm_apply_apply r)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> simp }

/-- On odd moduli $m$, Alder's $(m, 2)$-totient coincides with `Nat.unitShiftTotient`:
`m.alderTwoTotient = m.unitShiftTotient`. -/
theorem alderTwoTotient_eq_unitShiftTotient_of_odd {m : ℕ} (hm : Odd m) :
    m.alderTwoTotient = m.unitShiftTotient := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  rw [alderTwoTotient_eq_natCard_zmod m hm0, Nat.unitShiftTotient_def]
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  let t : (ZMod m)ˣ := ZMod.unitOfCoprime 2 hcop
  have ht : (t : ZMod m) = 2 := ZMod.coe_unitOfCoprime 2 hcop
  refine Nat.card_congr
    { toFun := fun ⟨r, hr⟩ ↦
        ⟨-(t * r), by
          have hval : ((-(t * r) : (ZMod m)ˣ) : ZMod m) - 1 =
              -((2 : ZMod m) * (r : ZMod m) + 1) := by
            rw [Units.val_neg, Units.val_mul, ht]
            ring
          rw [hval]
          exact hr.neg⟩
      invFun := fun ⟨a, ha⟩ ↦
        ⟨-(t⁻¹ * a), by
          have hval : (2 : ZMod m) * ((-(t⁻¹ * a) : (ZMod m)ˣ) : ZMod m) + 1 =
              -((a : ZMod m) - 1) := by
            rw [Units.val_neg, Units.val_mul, ← ht]
            calc
              (t : ZMod m) * -((t⁻¹ : (ZMod m)ˣ) * (a : ZMod m)) + 1
                = -(((t : ZMod m) * (t⁻¹ : (ZMod m)ˣ)) * (a : ZMod m)) + 1 := by ring
              _ = -(1 * (a : ZMod m)) + 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
              _ = -((a : ZMod m) - 1) := by ring
          rw [hval]
          exact ha.neg⟩
      left_inv := fun ⟨r, _⟩ ↦ Subtype.ext (by
        dsimp only
        rw [mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel, one_mul])
      right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (by
        dsimp only
        rw [mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel, one_mul]) }

/-- At powers of $2$ with positive exponent $c > 0$, `alderTwoTotient (2 ^ c) = 2 ^ (c - 1)`. -/
theorem alderTwoTotient_two_pow {c : ℕ} (hc : 0 < c) :
    alderTwoTotient (2 ^ c) = 2 ^ (c - 1) := by
  have heq : alderTwoTotient (2 ^ c) = (2 ^ c).totient := by
    rw [alderTwoTotient_def, Nat.totient_eq_card_coprime]
    congr 1
    refine Finset.filter_congr fun r _ ↦ ?_
    have hodd : Nat.Coprime (2 * r + 1) (2 ^ c) :=
      Nat.Coprime.pow_right c (Nat.coprime_two_right.mpr ⟨r, rfl⟩)
    rw [and_iff_left hodd, Nat.coprime_comm]
  rw [heq, Nat.totient_prime_pow Nat.prime_two hc]
  norm_num

/-- At prime powers $p^c$ for an odd prime $p \neq 2$ and $c > 0$,
`alderTwoTotient (p ^ c) = (p - 2) * p ^ (c - 1)`. -/
theorem alderTwoTotient_prime_pow_of_ne_two {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : 0 < c) : alderTwoTotient (p ^ c) = (p - 2) * p ^ (c - 1) := by
  have hodd : Odd (p ^ c) := (hp.odd_of_ne_two hp2).pow
  rw [alderTwoTotient_eq_unitShiftTotient_of_odd hodd, Nat.unitShiftTotient_prime_pow hp hc,
    mul_comm]

/-- Closed-form prime-power evaluation of `Nat.alderTwoTotient`: for every prime $p$ and $c > 0$,
`alderTwoTotient (p ^ c) = if p = 2 then 2 ^ (c - 1) else (p - 2) * p ^ (c - 1)`. -/
theorem alderTwoTotient_prime_pow {p c : ℕ} (hp : p.Prime) (hc : 0 < c) :
    alderTwoTotient (p ^ c) = if p = 2 then 2 ^ (c - 1) else (p - 2) * p ^ (c - 1) := by
  by_cases hp2 : p = 2
  · subst hp2
    simp [alderTwoTotient_two_pow hc]
  · simp [hp2, alderTwoTotient_prime_pow_of_ne_two hp hp2 hc]

/-- At any prime $p$, `alderTwoTotient p = if p = 2 then 1 else p - 2`. -/
theorem alderTwoTotient_prime {p : ℕ} (hp : p.Prime) :
    alderTwoTotient p = if p = 2 then 1 else p - 2 := by
  simpa using alderTwoTotient_prime_pow hp one_pos

end AlderTotient

end Nat

namespace ArithmeticFunction

/-- Alder's $(m, 2)$-totient function $A_2 \in \mathcal{A}(\mathbb{N})$ given by
`Nat.alderTwoTotient`. -/
def alderTwoTotient : ArithmeticFunction ℕ where
  toFun := Nat.alderTwoTotient
  map_zero' := Nat.alderTwoTotient_zero

/-- Unfolded `ZeroHom` definition of `ArithmeticFunction.alderTwoTotient`. -/
theorem alderTwoTotient_def :
    alderTwoTotient = ⟨Nat.alderTwoTotient, Nat.alderTwoTotient_zero⟩ := by rfl

/-- Pointwise evaluation of `ArithmeticFunction.alderTwoTotient` at `m : ℕ`. -/
@[simp, grind =]
theorem alderTwoTotient_apply (m : ℕ) : alderTwoTotient m = m.alderTwoTotient := by rfl

/-- `ArithmeticFunction.alderTwoTotient` is a multiplicative arithmetic function. -/
@[arith_mult]
theorem isMultiplicative_alderTwoTotient : alderTwoTotient.IsMultiplicative :=
  ⟨Nat.alderTwoTotient_one, fun h ↦ Nat.alderTwoTotient_mul h⟩

end ArithmeticFunction

namespace Nat

section FactorizationAndCharacterization

/-- Prime-power factorization formula for `Nat.alderTwoTotient`: for $m \neq 0$,
`m.alderTwoTotient` is the product over $p^c \parallel m$ of `2 ^ (c - 1)` when $p = 2$ and
`(p - 2) * p ^ (c - 1)` when $p \neq 2$. -/
theorem alderTwoTotient_eq_prod_factorization {m : ℕ} (hm : m ≠ 0) :
    m.alderTwoTotient =
      m.factorization.prod fun p c ↦ if p = 2 then 2 ^ (c - 1) else (p - 2) * p ^ (c - 1) := by
  rw [← ArithmeticFunction.alderTwoTotient_apply,
    ArithmeticFunction.isMultiplicative_alderTwoTotient.multiplicative_factorization _ hm]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  have hc : 0 < m.factorization p := pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  rw [ArithmeticFunction.alderTwoTotient_apply,
    alderTwoTotient_prime_pow (prime_of_mem_primeFactors hp) hc]

/-- Positivity characterization of `Nat.alderTwoTotient`: `0 < m.alderTwoTotient ↔ 0 < m`. -/
theorem alderTwoTotient_pos_iff {m : ℕ} : 0 < m.alderTwoTotient ↔ 0 < m := by
  constructor
  · intro hpos
    by_contra hm0
    have hm : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm
    simp at hpos
  · intro hm
    let _ : NeZero m := ⟨hm.ne'⟩
    rw [alderTwoTotient_eq_natCard_zmod m hm.ne']
    have hunit : IsUnit ((2 : ZMod m) * ((-1 : (ZMod m)ˣ) : ZMod m) + 1) := by
      have hneg : (2 : ZMod m) * ((-1 : (ZMod m)ˣ) : ZMod m) + 1 = -1 := by
        rw [Units.val_neg, Units.val_one]
        ring
      rw [hneg]
      exact isUnit_one.neg
    exact Nat.card_pos_iff.mpr ⟨⟨-1, hunit⟩, Subtype.finite⟩

/-- Exact classification of positive integers satisfying `alderTwoTotient m = 1`: for $0 < m$,
`m.alderTwoTotient = 1 ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6`. -/
theorem alderTwoTotient_eq_one_iff {m : ℕ} (hm : 0 < m) :
    m.alderTwoTotient = 1 ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 := by
  constructor
  · intro h1
    rw [alderTwoTotient_eq_prod_factorization hm.ne', Finsupp.prod] at h1
    have hfac := Finset.prod_eq_one_iff.mp h1
    have hsupp : ∀ p ∈ m.primeFactors, (p = 2 ∨ p = 3) ∧ m.factorization p = 1 := by
      intro p hp
      have hp_supp : p ∈ m.factorization.support := by
        rwa [Nat.support_factorization]
      have hterm := hfac p hp_supp
      have hc : 0 < m.factorization p := pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp_supp)
      by_cases hp2 : p = 2
      · rw [ite_eq_left hp2] at hterm
        have hsub : m.factorization p - 1 = 0 :=
          (Nat.pow_eq_one.mp hterm).resolve_left (by decide)
        exact ⟨Or.inl hp2, by omega⟩
      · rw [ite_eq_right hp2] at hterm
        obtain ⟨hp_sub, hpow⟩ := mul_eq_one.mp hterm
        have hp3 : p = 3 := by omega
        have hp_prime : p.Prime := prime_of_mem_primeFactors hp
        have hsub : m.factorization p - 1 = 0 :=
          (Nat.pow_eq_one.mp hpow).resolve_left hp_prime.ne_one
        exact ⟨Or.inr hp3, by omega⟩
    have hprod : m = ∏ p ∈ m.primeFactors, p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne', Finsupp.prod]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [(hsupp p hp).2, pow_one]
    have hsub : m.primeFactors ⊆ {2, 3} := fun p hp ↦ by
      simpa using (hsupp p hp).1
    by_cases h2 : 2 ∈ m.primeFactors <;> by_cases h3 : 3 ∈ m.primeFactors
    · have heq : m.primeFactors = {2, 3} := Finset.Subset.antisymm hsub fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      rw [hprod, heq]
      decide
    · have heq : m.primeFactors = {2} := Finset.Subset.antisymm
        (fun p hp ↦ by
          have hp23 := (hsupp p hp).1
          rcases hp23 with rfl | rfl
          · exact Finset.mem_singleton_self 2
          · exact False.elim (h3 hp))
        (Finset.singleton_subset_iff.mpr h2)
      rw [hprod, heq]
      decide
    · have heq : m.primeFactors = {3} := Finset.Subset.antisymm
        (fun p hp ↦ by
          have hp23 := (hsupp p hp).1
          rcases hp23 with rfl | rfl
          · exact False.elim (h2 hp)
          · exact Finset.mem_singleton_self 3)
        (Finset.singleton_subset_iff.mpr h3)
      rw [hprod, heq]
      decide
    · have heq : m.primeFactors = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        rcases (hsupp p hp).1 with rfl | rfl <;> contradiction
      rw [hprod, heq]
      decide
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Concrete witness: `alderTwoTotient 2 = 1`. -/
theorem alderTwoTotient_two : alderTwoTotient 2 = 1 := by decide

/-- Concrete witness: `alderTwoTotient 3 = 1`. -/
theorem alderTwoTotient_three : alderTwoTotient 3 = 1 := by decide

/-- Concrete witness: `alderTwoTotient 4 = 2`. -/
theorem alderTwoTotient_four : alderTwoTotient 4 = 2 := by decide

/-- Concrete witness: `alderTwoTotient 5 = 3`. -/
theorem alderTwoTotient_five : alderTwoTotient 5 = 3 := by decide

/-- Concrete witness: `alderTwoTotient 6 = 1`. -/
theorem alderTwoTotient_six : alderTwoTotient 6 = 1 := by decide

/-- Concrete witness: `alderTwoTotient 7 = 5`. -/
theorem alderTwoTotient_seven : alderTwoTotient 7 = 5 := by decide

end FactorizationAndCharacterization

end Nat
