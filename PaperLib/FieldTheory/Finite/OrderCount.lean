module

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.LinearAlgebra.Submodule.EndomorphismOrder.PolynomialOrder
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-!
# Multiplicative Order Enumeration for Irreducible Polynomials over Finite Fields

This module develops modular-order arithmetic for `ZMod e`, finiteness and divisibility/LCM
calculus for the multiplicative order `orderOf (PaperLib.Polynomial.quotientXUnit P e hP0)` of `X`
modulo `P ^ e`, the cyclotomic divisibility characterization for irreducible polynomials of exact
multiplicative order `e` coprime to `Nat.card K`, and Lidl--Niederreiter's exact enumeration
formula for monic irreducible polynomials of degree `m` and multiplicative order `e` over a finite
field `K`.

## Main declarations

* `Nat.orderOf_zmod_pos`, `Nat.orderOf_zmod_dvd_totient`,
  `Nat.orderOf_zmod_dvd_iff_dvd_pow_sub_one`, `Nat.orderOf_zmod_eq_least`,
  `Nat.totient_div_orderOf_zmod_pos`: finiteness, Euler-totient divisibility, power-divisibility
  equivalence `orderOf (ZMod.unitOfCoprime q hcop.symm) ∣ j ↔ e ∣ q ^ j - 1`, least-exponent
  characterization, and positivity of `e.totient / orderOf (ZMod.unitOfCoprime q hcop.symm)`.
* `Polynomial.finite_quotient_span_pow`, `Polynomial.orderOf_quotientXUnit_pos`: finiteness of
  `K[X] ⧸ Ideal.span {P ^ e}` for nonzero `P` over a finite field `K` and positivity of
  `orderOf (quotientXUnit P e hP0)`.
* `Polynomial.orderOf_quotientXUnit_one_dvd_iff_dvd_one_sub`,
  `Polynomial.orderOf_quotientXUnit_one_eq_iff`: divisibility and minimal-exponent
  characterizations of `orderOf (quotientXUnit P 1 hP0)` via `P ∣ 1 - X ^ j`.
* `Polynomial.orderOf_quotientXUnit_one_eq_one_iff`, `Polynomial.orderOf_quotientXUnit_one_C`,
  `Polynomial.orderOf_quotientXUnit_one_X_sub_one`,
  `Polynomial.orderOf_quotientXUnit_one_one_sub_X`,
  `Polynomial.orderOf_quotientXUnit_one_of_associated`,
  `Polynomial.orderOf_quotientXUnit_one_C_mul`: order-`1` characterizations and invariance under
  nonzero scalar multiples and associates.
* `Polynomial.orderOf_quotientXUnit_one_dvd_of_dvd`,
  `Polynomial.orderOf_quotientXUnit_one_mul_of_isCoprime`,
  `Polynomial.orderOf_quotientXUnit_one_prod`,
  `Polynomial.orderOf_quotientXUnit_one_prod_attach`,
  `Polynomial.orderOf_quotientXUnit_one_pow`: divisibility monotonicity, pairwise-coprime LCM laws
  for binary and finite products, and reduction of `P ^ e` to `quotientXUnit P e`.
* `Polynomial.orderOf_quotientXUnit_one_eq_iff_dvd_cyclotomic`,
  `Polynomial.card_monicIrreduciblesFinset_orderOf_eq`,
  `Polynomial.card_monicIrreduciblesFinset_orderOf_eq_pos`: cyclotomic divisibility
  characterization and Lidl--Niederreiter's counting formula for monic irreducibles of prescribed
  degree and coprime multiplicative order.
* Concrete witnesses over `ZMod 2`:
  `Polynomial.card_monicIrreduciblesFinset_orderOf_five_deg_four_zmod_two`,
  `Polynomial.card_monicIrreduciblesFinset_orderOf_five_deg_two_zmod_two`,
  `Polynomial.orderOf_quotientXUnit_one_cyclotomic_five_zmod_two`.

## References

* Ghurumuruhan Ganesan, *Linear Recurrences over a Finite Field with Exactly Two Periods*,
  arXiv:2103.00827 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Modular Multiplicative Order in `ZMod e` -/

namespace Nat

private theorem unitOfCoprime_pow_eq_one_iff {e q j : ℕ} (hcop : Nat.Coprime e q) :
    ZMod.unitOfCoprime q hcop.symm ^ j = 1 ↔ q ^ j ≡ 1 [MOD e] := by
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime,
    ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]

/-- For `e ≥ 1` and `q` coprime to `e`, `orderOf (ZMod.unitOfCoprime q hcop.symm)` divides
`e.totient`. -/
theorem orderOf_zmod_dvd_totient {e q : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime e q) :
    orderOf (ZMod.unitOfCoprime q hcop.symm) ∣ e.totient := by
  have : NeZero e := ⟨by omega⟩
  rw [← ZMod.card_units_eq_totient e]
  exact orderOf_dvd_card

/-- For `e ≥ 1` and `q` coprime to `e`, `orderOf (ZMod.unitOfCoprime q hcop.symm)` is strictly
positive. -/
theorem orderOf_zmod_pos {e q : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime e q) :
    0 < orderOf (ZMod.unitOfCoprime q hcop.symm) :=
  Nat.pos_of_dvd_of_pos (orderOf_zmod_dvd_totient he hcop) (Nat.totient_pos.mpr he)

/-- For `e ≥ 1` and `q` coprime to `e`, `orderOf (ZMod.unitOfCoprime q hcop.symm)` divides `j` if
and only if `e ∣ q ^ j - 1`, valid for all `q, j : ℕ`. -/
theorem orderOf_zmod_dvd_iff_dvd_pow_sub_one {e q : ℕ} (he : 1 ≤ e)
    (hcop : Nat.Coprime e q) (j : ℕ) :
    orderOf (ZMod.unitOfCoprime q hcop.symm) ∣ j ↔ e ∣ q ^ j - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one, unitOfCoprime_pow_eq_one_iff hcop]
  rcases eq_or_ne q 0 with rfl | hq
  · obtain rfl : e = 1 := by simpa using hcop
    simp [Nat.modEq_one]
  · have hle : 1 ≤ q ^ j := Nat.one_le_pow j q (Nat.pos_of_ne_zero hq)
    exact Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' hle)

/-- For `2 ≤ e` and `q` coprime to `e`, `orderOf (ZMod.unitOfCoprime q hcop.symm) = j` if and
only if `j` is the least positive natural number such that `q ^ j ≡ 1 [MOD e]`. -/
theorem orderOf_zmod_eq_least {e q j : ℕ} (he : 2 ≤ e) (hcop : Nat.Coprime e q) :
    orderOf (ZMod.unitOfCoprime q hcop.symm) = j ↔
      1 ≤ j ∧ q ^ j ≡ 1 [MOD e] ∧ ∀ i, 1 ≤ i → i < j → ¬ q ^ i ≡ 1 [MOD e] := by
  have hpos : 0 < orderOf (ZMod.unitOfCoprime q hcop.symm) :=
    orderOf_zmod_pos (by omega) hcop
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨fun h ↦ absurd h hpos.ne', fun ⟨h1, _⟩ ↦ by omega⟩
  · rw [orderOf_eq_iff hj]
    simp_rw [Ne, unitOfCoprime_pow_eq_one_iff hcop]
    exact ⟨fun ⟨hq, hmin⟩ ↦ ⟨hj, hq, fun i hi1 hij ↦ hmin i hij hi1⟩,
      fun ⟨_, hq, hmin⟩ ↦ ⟨hq, fun i hij hi1 ↦ hmin i hi1 hij⟩⟩

/-- For `e ≥ 1` and `q` coprime to `e`, `e.totient / orderOf (ZMod.unitOfCoprime q hcop.symm)`
is strictly positive. -/
theorem totient_div_orderOf_zmod_pos {e q : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime e q) :
    0 < e.totient / orderOf (ZMod.unitOfCoprime q hcop.symm) :=
  Nat.div_pos
    (Nat.le_of_dvd (Nat.totient_pos.mpr he) (orderOf_zmod_dvd_totient he hcop))
    (orderOf_zmod_pos he hcop)

end Nat

namespace Polynomial

open PaperLib.Polynomial

/-! ### 2. Quotient Finiteness and Multiplicative Order Calculus for `quotientXUnit` -/

section QuotientCalculus

variable {K : Type*} [Field K]

/-- Over a finite field `K`, the quotient `K[X] ⧸ Ideal.span {P ^ e}` is finite for every nonzero
polynomial `P : K[X]` and every `e : ℕ`. -/
theorem finite_quotient_span_pow [Finite K] {P : K[X]} (hP : P ≠ 0) (e : ℕ) :
    Finite (K[X] ⧸ Ideal.span {P ^ e}) := by
  have : Module.Finite K (AdjoinRoot (P ^ e)) :=
    (AdjoinRoot.powerBasis (pow_ne_zero e hP)).finite
  exact Module.finite_of_finite K (M := AdjoinRoot (P ^ e))

/-- Over a finite field `K`, `orderOf (quotientXUnit P e hP0)` is strictly positive for every
`P : K[X]` with `P.eval 0 ≠ 0` and every `e : ℕ`. -/
theorem orderOf_quotientXUnit_pos [Finite K] {P : K[X]} (e : ℕ) (hP0 : P.eval 0 ≠ 0) :
    0 < orderOf (quotientXUnit P e hP0) := by
  have hP : P ≠ 0 := fun h ↦ hP0 (by simp [h])
  have : Finite (K[X] ⧸ Ideal.span {P ^ e}) := finite_quotient_span_pow hP e
  exact orderOf_pos (quotientXUnit P e hP0)

/-- `orderOf (quotientXUnit P 1 hP0)` divides `k` if and only if `P ∣ 1 - X ^ k`. -/
theorem orderOf_quotientXUnit_one_dvd_iff_dvd_one_sub {P : K[X]} (hP0 : P.eval 0 ≠ 0) (k : ℕ) :
    orderOf (quotientXUnit P 1 hP0) ∣ k ↔ P ∣ 1 - X ^ k := by
  rw [orderOf_quotientXUnit_dvd_iff, pow_one, ← neg_sub (1 : K[X]) (X ^ k), dvd_neg]

/-- Over a finite field `K`, `orderOf (quotientXUnit P 1 hP0) = j` if and only if `j` is the
least positive natural number such that `P ∣ 1 - X ^ j`. -/
theorem orderOf_quotientXUnit_one_eq_iff [Finite K] {P : K[X]} (hP0 : P.eval 0 ≠ 0) {j : ℕ} :
    orderOf (quotientXUnit P 1 hP0) = j ↔
      1 ≤ j ∧ P ∣ 1 - X ^ j ∧ ∀ i, 1 ≤ i → i < j → ¬ P ∣ 1 - X ^ i := by
  have hpos : 0 < orderOf (quotientXUnit P 1 hP0) := orderOf_quotientXUnit_pos 1 hP0
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨fun h ↦ absurd h hpos.ne', fun ⟨h1, _⟩ ↦ by omega⟩
  · rw [orderOf_eq_iff hj]
    simp_rw [Ne, quotientXUnit_pow_eq_one_iff, pow_one,
      ← neg_sub (1 : K[X]) (X ^ _), dvd_neg]
    exact ⟨fun ⟨hdiv, hmin⟩ ↦ ⟨hj, hdiv, fun i hi1 hij ↦ hmin i hij hi1⟩,
      fun ⟨_, hdiv, hmin⟩ ↦ ⟨hdiv, fun i hij hi1 ↦ hmin i hi1 hij⟩⟩

/-- `orderOf (quotientXUnit P 1 hP0) = 1` if and only if `P ∣ 1 - X`. -/
theorem orderOf_quotientXUnit_one_eq_one_iff {P : K[X]} (hP0 : P.eval 0 ≠ 0) :
    orderOf (quotientXUnit P 1 hP0) = 1 ↔ P ∣ 1 - X := by
  rw [← Nat.dvd_one, orderOf_quotientXUnit_one_dvd_iff_dvd_one_sub, pow_one]

/-- Every nonzero constant polynomial `C c` has multiplicative order `1`. -/
theorem orderOf_quotientXUnit_one_C {c : K} (hc : c ≠ 0)
    (hc0 : (C c : K[X]).eval 0 ≠ 0 := (eval_C (a := c) (x := 0)).symm ▸ hc) :
    orderOf (quotientXUnit (C c) 1 hc0) = 1 :=
  (orderOf_quotientXUnit_one_eq_one_iff hc0).mpr (isUnit_C.mpr hc.isUnit).dvd

/-- `X - 1` has multiplicative order `1`. -/
theorem orderOf_quotientXUnit_one_X_sub_one
    (h0 : (X - 1 : K[X]).eval 0 ≠ 0 := (by simp : (X - 1 : K[X]).eval 0 ≠ 0)) :
    orderOf (quotientXUnit (X - 1) 1 h0) = 1 :=
  (orderOf_quotientXUnit_one_eq_one_iff h0).mpr ⟨-1, by ring⟩

/-- `1 - X` has multiplicative order `1`. -/
theorem orderOf_quotientXUnit_one_one_sub_X
    (h0 : (1 - X : K[X]).eval 0 ≠ 0 := (by simp : (1 - X : K[X]).eval 0 ≠ 0)) :
    orderOf (quotientXUnit (1 - X) 1 h0) = 1 :=
  (orderOf_quotientXUnit_one_eq_one_iff h0).mpr dvd_rfl

/-- Associated polynomials have the same `quotientXUnit` multiplicative order. -/
theorem orderOf_quotientXUnit_one_of_associated {P Q : K[X]} (hassoc : Associated P Q)
    (hP0 : P.eval 0 ≠ 0) (hQ0 : Q.eval 0 ≠ 0) :
    orderOf (quotientXUnit P 1 hP0) = orderOf (quotientXUnit Q 1 hQ0) := by
  rw [orderOf_eq_orderOf_iff]
  intro k
  rw [quotientXUnit_pow_eq_one_iff, quotientXUnit_pow_eq_one_iff, pow_one, pow_one]
  exact hassoc.dvd_iff_dvd_left

/-- Scaling a polynomial by a nonzero constant `c` preserves `orderOf (quotientXUnit _ 1 _)`. -/
theorem orderOf_quotientXUnit_one_C_mul {c : K} (hc : c ≠ 0) {P : K[X]}
    (hP0 : P.eval 0 ≠ 0)
    (hcP0 : (C c * P).eval 0 ≠ 0 :=
      (by rw [eval_mul, eval_C]; exact mul_ne_zero hc hP0 : (C c * P).eval 0 ≠ 0)) :
    orderOf (quotientXUnit (C c * P) 1 hcP0) = orderOf (quotientXUnit P 1 hP0) :=
  orderOf_quotientXUnit_one_of_associated
    (associated_unit_mul_left P (C c) (isUnit_C.mpr hc.isUnit)) hcP0 hP0

/-- If `Q ∣ P` and `P.eval 0 ≠ 0`, then
`orderOf (quotientXUnit Q 1 hQ0) ∣ orderOf (quotientXUnit P 1 hP0)`. -/
theorem orderOf_quotientXUnit_one_dvd_of_dvd {P Q : K[X]} (hQP : Q ∣ P)
    (hP0 : P.eval 0 ≠ 0)
    (hQ0 : Q.eval 0 ≠ 0 := fun h ↦ hP0 (eval_eq_zero_of_dvd_of_eval_eq_zero hQP h)) :
    orderOf (quotientXUnit Q 1 hQ0) ∣ orderOf (quotientXUnit P 1 hP0) := by
  rw [orderOf_quotientXUnit_one_dvd_iff_dvd_one_sub]
  exact hQP.trans ((orderOf_quotientXUnit_one_dvd_iff_dvd_one_sub hP0 _).mp dvd_rfl)

/-- For coprime polynomials `P, Q : K[X]` with nonzero constant terms, the order of `X` modulo
`P * Q` equals `Nat.lcm (orderOf (quotientXUnit P 1 hP0)) (orderOf (quotientXUnit Q 1 hQ0))`. -/
theorem orderOf_quotientXUnit_one_mul_of_isCoprime {P Q : K[X]} (hcop : IsCoprime P Q)
    (hP0 : P.eval 0 ≠ 0) (hQ0 : Q.eval 0 ≠ 0)
    (hPQ0 : (P * Q).eval 0 ≠ 0 :=
      (by rw [eval_mul]; exact mul_ne_zero hP0 hQ0 : (P * Q).eval 0 ≠ 0)) :
    orderOf (quotientXUnit (P * Q) 1 hPQ0) =
      Nat.lcm (orderOf (quotientXUnit P 1 hP0)) (orderOf (quotientXUnit Q 1 hQ0)) := by
  have hiff : ∀ k : ℕ, orderOf (quotientXUnit (P * Q) 1 hPQ0) ∣ k ↔
      Nat.lcm (orderOf (quotientXUnit P 1 hP0)) (orderOf (quotientXUnit Q 1 hQ0)) ∣ k := by
    intro k
    rw [orderOf_quotientXUnit_one_dvd_iff_dvd_one_sub, Nat.lcm_dvd_iff,
      orderOf_quotientXUnit_one_dvd_iff_dvd_one_sub,
      orderOf_quotientXUnit_one_dvd_iff_dvd_one_sub]
    exact ⟨fun h ↦ ⟨(dvd_mul_right P Q).trans h, (dvd_mul_left Q P).trans h⟩,
      fun ⟨hP, hQ⟩ ↦ hcop.mul_dvd hP hQ⟩
  exact Nat.dvd_antisymm ((hiff _).mpr dvd_rfl) ((hiff _).mp dvd_rfl)

/-- For a finite family `f : ι → K[X]` pairwise coprime on `s : Finset ι` with everywhere nonzero
constant term, the order of `X` modulo `∏ i ∈ s, f i` equals the `Finset.lcm` of the individual
orders. -/
theorem orderOf_quotientXUnit_one_prod {ι : Type*} (s : Finset ι) {f : ι → K[X]}
    (hcop : Set.Pairwise (s : Set ι) fun i j ↦ IsCoprime (f i) (f j))
    (hf0 : ∀ i, (f i).eval 0 ≠ 0)
    (hprod0 : (∏ i ∈ s, f i).eval 0 ≠ 0 :=
      (by rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf0 i :
        (∏ i ∈ s, f i).eval 0 ≠ 0)) :
    orderOf (quotientXUnit (∏ i ∈ s, f i) 1 hprod0) =
      s.lcm (fun i ↦ orderOf (quotientXUnit (f i) 1 (hf0 i))) := by
  have hiff : ∀ k : ℕ, orderOf (quotientXUnit (∏ i ∈ s, f i) 1 hprod0) ∣ k ↔
      s.lcm (fun i ↦ orderOf (quotientXUnit (f i) 1 (hf0 i))) ∣ k := by
    intro k
    rw [orderOf_quotientXUnit_one_dvd_iff_dvd_one_sub, Finset.lcm_dvd_iff]
    simp_rw [orderOf_quotientXUnit_one_dvd_iff_dvd_one_sub]
    exact ⟨fun h i hi ↦ (Finset.dvd_prod_of_mem f hi).trans h,
      fun h ↦ Finset.prod_dvd_of_coprime hcop h⟩
  exact Nat.dvd_antisymm ((hiff _).mpr dvd_rfl) ((hiff _).mp dvd_rfl)

/-- Subtype-friendly variant of `Polynomial.orderOf_quotientXUnit_one_prod` requiring
`(f i).eval 0 ≠ 0` only for `i ∈ s`. -/
theorem orderOf_quotientXUnit_one_prod_attach {ι : Type*} (s : Finset ι) {f : ι → K[X]}
    (hcop : Set.Pairwise (s : Set ι) fun i j ↦ IsCoprime (f i) (f j))
    (hf0 : ∀ i ∈ s, (f i).eval 0 ≠ 0)
    (hprod0 : (∏ i ∈ s, f i).eval 0 ≠ 0 :=
      (by rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr hf0 :
        (∏ i ∈ s, f i).eval 0 ≠ 0)) :
    orderOf (quotientXUnit (∏ i ∈ s, f i) 1 hprod0) =
      s.attach.lcm (fun i ↦ orderOf (quotientXUnit (f i.val) 1 (hf0 i.val i.property))) := by
  have hcop' : Set.Pairwise (s.attach : Set {i // i ∈ s}) fun i j ↦ IsCoprime (f i.val) (f j.val) :=
    fun i _ j _ hij ↦ hcop i.property j.property (fun h ↦ hij (Subtype.ext h))
  generalize hP : ∏ i ∈ s, f i = P at hprod0 ⊢
  obtain rfl : P = ∏ i ∈ s.attach, f i.val := hP.symm.trans (Finset.prod_attach s f).symm
  exact orderOf_quotientXUnit_one_prod s.attach hcop' (fun i ↦ hf0 i.val i.property) hprod0

/-- `orderOf (quotientXUnit (P ^ e) 1 hPe0) = orderOf (quotientXUnit P e hP0)`. -/
theorem orderOf_quotientXUnit_one_pow {P : K[X]} (e : ℕ) (hP0 : P.eval 0 ≠ 0)
    (hPe0 : (P ^ e).eval 0 ≠ 0 :=
      (by rw [eval_pow]; exact pow_ne_zero e hP0 : (P ^ e).eval 0 ≠ 0)) :
    orderOf (quotientXUnit (P ^ e) 1 hPe0) = orderOf (quotientXUnit P e hP0) := by
  rw [orderOf_eq_orderOf_iff]
  intro k
  rw [quotientXUnit_pow_eq_one_iff, quotientXUnit_pow_eq_one_iff, pow_one]

end QuotientCalculus

/-! ### 3. Cyclotomic Characterization and Lidl--Niederreiter Enumeration -/

section LidlNiederreiter

private lemma neZero_natCast_of_coprime_natCard {K : Type*} [Field K] [Finite K]
    {e : ℕ} (hcop : Nat.Coprime e (Nat.card K)) : NeZero (e : K) := by
  refine ⟨fun he0 ↦ ?_⟩
  let _ := Fintype.ofFinite K
  obtain ⟨p, hchar, f, hp, hcard⟩ := FiniteField.card' K
  have hp_dvd_e : p ∣ e := (CharP.cast_eq_zero_iff K p e).mp he0
  have hp_dvd_card : p ∣ Nat.card K := by
    rw [Nat.card_eq_fintype_card, hcard]
    exact dvd_pow_self p f.ne_zero
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd_e hp_dvd_card)

/-- Over a finite field `K`, an irreducible polynomial `g : K[X]` has nonzero constant term and
multiplicative order `e` (coprime to `Nat.card K`, `1 ≤ e`) if and only if
`g ∣ cyclotomic e K`. -/
theorem orderOf_quotientXUnit_one_eq_iff_dvd_cyclotomic {K : Type*} [Field K] [Finite K]
    {g : K[X]} (hg : Irreducible g) {e : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime e (Nat.card K)) :
    (∃ hg0 : g.eval 0 ≠ 0, orderOf (quotientXUnit g 1 hg0) = e) ↔ g ∣ cyclotomic e K := by
  have : Fact (Irreducible g) := ⟨hg⟩
  let L := AdjoinRoot g
  let α : L := AdjoinRoot.root g
  have hα : Polynomial.aeval α g = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have : NeZero (e : K) := neZero_natCast_of_coprime_natCard hcop
  have : NeZero (e : L) := NeZero.nat_of_injective (algebraMap K L).injective
  have hdvd_iff_prim : g ∣ cyclotomic e K ↔ IsPrimitiveRoot α e := by
    rw [← hg.dvd_iff_aeval_eq_zero hα, aeval_def, eval₂_eq_eval_map, map_cyclotomic,
      ← IsRoot.def, isRoot_cyclotomic_iff]
  rw [hdvd_iff_prim]
  constructor
  · rintro ⟨hg0, hord⟩
    have hα_ord : orderOf α = e :=
      (orderOf_quotientXUnit_one_eq_orderOf_root hg hg0 hα).symm.trans hord
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [← hα_ord, pow_orderOf_eq_one], fun l hl ↦ ?_⟩
    rw [← hα_ord]
    exact orderOf_dvd_of_pow_eq_one hl
  · intro hprim
    have hα_ne : α ≠ 0 := fun h0 ↦ by
      have hpow := hprim.pow_eq_one
      rw [h0, zero_pow (by omega : e ≠ 0)] at hpow
      exact zero_ne_one hpow
    have hg0 : g.eval 0 ≠ 0 := fun h0 ↦ by
      have hXdvd : (X : K[X]) ∣ g := by rwa [X_dvd_iff, coeff_zero_eq_eval_zero]
      obtain ⟨Q, hQ⟩ := (irreducible_X.associated_of_dvd hg hXdvd).symm.dvd
      have hX0 : Polynomial.aeval α (X : K[X]) = 0 := by rw [hQ, map_mul, hα, zero_mul]
      exact hα_ne (by simpa using hX0)
    refine ⟨hg0, ?_⟩
    rw [orderOf_quotientXUnit_one_eq_orderOf_root hg hg0 hα]
    exact hprim.eq_orderOf.symm

/-- **Lidl--Niederreiter Theorem 3.5**: over a finite field `K` of cardinality `q = Nat.card K`,
for `2 ≤ e` coprime to `q` and `1 ≤ m`, the number of monic irreducible polynomials of degree `m`
over `K` having multiplicative order `e` is `e.totient / m` if `m` equals the multiplicative order
of `q` modulo `e`, and `0` otherwise. -/
theorem card_monicIrreduciblesFinset_orderOf_eq {K : Type*} [Field K] [Finite K]
    {e m : ℕ} (he : 2 ≤ e) (hcop : Nat.Coprime e (Nat.card K)) (hm : 1 ≤ m)
    [DecidablePred fun g : K[X] ↦
      ∃ hg0 : g.eval 0 ≠ 0, orderOf (quotientXUnit g 1 hg0) = e] :
    ((monicIrreduciblesFinset K m).filter
      (fun g ↦ ∃ hg0 : g.eval 0 ≠ 0, orderOf (quotientXUnit g 1 hg0) = e)).card =
      if m = orderOf (ZMod.unitOfCoprime (Nat.card K) hcop.symm) then e.totient / m else 0 := by
  classical
  let _ := Fintype.ofFinite K
  obtain ⟨p, _, f, hp, hK⟩ := FiniteField.card' K
  have : Fact p.Prime := ⟨hp⟩
  have hK_nat : Nat.card K = p ^ (f : ℕ) := by rw [Nat.card_eq_fintype_card, hK]
  have hpe : p.Coprime e := ((Nat.coprime_pow_right_iff f.pos e p).mp (hK_nat ▸ hcop)).symm
  have hunit_eq : ZMod.unitOfCoprime (Nat.card K) hcop.symm =
      ZMod.unitOfCoprime (p ^ (f : ℕ)) (hpe.pow_left (f : ℕ)) := by
    ext
    simp [hK]
  set d := orderOf (ZMod.unitOfCoprime (Nat.card K) hcop.symm)
  have hd_eq : d = orderOf (ZMod.unitOfCoprime (p ^ (f : ℕ)) (hpe.pow_left (f : ℕ))) :=
    congrArg orderOf hunit_eq
  set S := (monicIrreduciblesFinset K m).filter
    (fun g ↦ ∃ hg0 : g.eval 0 ≠ 0, orderOf (quotientXUnit g 1 hg0) = e)
  have hmemS : ∀ g : K[X], g ∈ S ↔
      g.Monic ∧ Irreducible g ∧ g.natDegree = m ∧ g ∣ cyclotomic e K := by
    intro g
    simp only [S, Finset.mem_filter, mem_monicIrreduciblesFinset]
    constructor
    · rintro ⟨⟨hg_mon, hg_irr, hg_deg⟩, hord⟩
      exact ⟨hg_mon, hg_irr, hg_deg,
        (orderOf_quotientXUnit_one_eq_iff_dvd_cyclotomic hg_irr (by omega) hcop).mp hord⟩
    · rintro ⟨hg_mon, hg_irr, hg_deg, hg_dvd⟩
      exact ⟨⟨hg_mon, hg_irr, hg_deg⟩,
        (orderOf_quotientXUnit_one_eq_iff_dvd_cyclotomic hg_irr (by omega) hcop).mpr hg_dvd⟩
  by_cases hmd : m = d
  · subst hmd
    have hS_eq : S = (UniqueFactorizationMonoid.normalizedFactors (cyclotomic e K)).toFinset := by
      ext g
      rw [hmemS, Multiset.mem_toFinset,
        Polynomial.mem_normalizedFactors_iff (cyclotomic_ne_zero e K)]
      constructor
      · rintro ⟨hg_mon, hg_irr, -, hg_dvd⟩
        exact ⟨hg_irr, hg_mon, hg_dvd⟩
      · rintro ⟨hg_irr, hg_mon, hg_dvd⟩
        refine ⟨hg_mon, hg_irr, ?_, hg_dvd⟩
        rw [natDegree_of_dvd_cyclotomic_of_irreducible hK hpe hg_dvd hg_irr, ← hd_eq]
    rw [hS_eq, normalizedFactors_cyclotomic_card hK hpe, ← hd_eq]
    simp
  · have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro g hg
      obtain ⟨-, hg_irr, hg_deg, hg_dvd⟩ := (hmemS g).mp hg
      have hg_d := natDegree_of_dvd_cyclotomic_of_irreducible hK hpe hg_dvd hg_irr
      exact hmd (hg_deg.symm.trans (hg_d.trans hd_eq.symm))
    rw [hS_empty, Finset.card_empty]
    simp [hmd]

/-- For `2 ≤ e` coprime to `Nat.card K`, there is at least one monic irreducible polynomial over
`K` of order `e` and degree `orderOf (ZMod.unitOfCoprime (Nat.card K) hcop.symm)`. -/
theorem card_monicIrreduciblesFinset_orderOf_eq_pos {K : Type*} [Field K] [Finite K]
    {e : ℕ} (he : 2 ≤ e) (hcop : Nat.Coprime e (Nat.card K))
    [DecidablePred fun g : K[X] ↦
      ∃ hg0 : g.eval 0 ≠ 0, orderOf (quotientXUnit g 1 hg0) = e] :
    0 < ((monicIrreduciblesFinset K
      (orderOf (ZMod.unitOfCoprime (Nat.card K) hcop.symm))).filter
      (fun g ↦ ∃ hg0 : g.eval 0 ≠ 0, orderOf (quotientXUnit g 1 hg0) = e)).card := by
  have hm : 1 ≤ orderOf (ZMod.unitOfCoprime (Nat.card K) hcop.symm) :=
    Nat.orderOf_zmod_pos (by omega) hcop
  rw [card_monicIrreduciblesFinset_orderOf_eq he hcop hm]
  simp only [↓reduceIte]
  exact Nat.totient_div_orderOf_zmod_pos (by omega) hcop

end LidlNiederreiter

/-! ### 4. Positive and Negative Concrete Witnesses over `ZMod 2` -/

section Witnesses

private theorem orderOf_zmod_two_five :
    orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 5 2).symm) = 4 := by
  rw [Nat.orderOf_zmod_eq_least (by decide) (by decide)]
  refine ⟨by decide, by decide, fun i hi1 hi4 ↦ ?_⟩
  interval_cases i <;> decide

/-- Positive witness over `ZMod 2`: for `e = 5` and `m = 4 = ord_5(2)`, there is exactly
`φ(5) / 4 = 1` monic irreducible polynomial of degree `4` and multiplicative order `5`. -/
theorem card_monicIrreduciblesFinset_orderOf_five_deg_four_zmod_two
    [DecidablePred fun g : (ZMod 2)[X] ↦
      ∃ hg0 : g.eval 0 ≠ 0, orderOf (quotientXUnit g 1 hg0) = 5] :
    ((monicIrreduciblesFinset (ZMod 2) 4).filter
      (fun g ↦ ∃ hg0 : g.eval 0 ≠ 0, orderOf (quotientXUnit g 1 hg0) = 5)).card = 1 := by
  have hcop : Nat.Coprime 5 (Nat.card (ZMod 2)) := by rw [Nat.card_zmod]; decide
  rw [card_monicIrreduciblesFinset_orderOf_eq (K := ZMod 2) (by decide) hcop (by decide)]
  have hord : orderOf (ZMod.unitOfCoprime (Nat.card (ZMod 2)) hcop.symm) = 4 := by
    convert orderOf_zmod_two_five using 3
    rw [Nat.card_zmod]
  rw [hord]
  decide

/-- Negative witness over `ZMod 2`: for `e = 5` and `m = 2 ≠ ord_5(2)`, there are `0` monic
irreducible polynomials of degree `2` and multiplicative order `5`. -/
theorem card_monicIrreduciblesFinset_orderOf_five_deg_two_zmod_two
    [DecidablePred fun g : (ZMod 2)[X] ↦
      ∃ hg0 : g.eval 0 ≠ 0, orderOf (quotientXUnit g 1 hg0) = 5] :
    ((monicIrreduciblesFinset (ZMod 2) 2).filter
      (fun g ↦ ∃ hg0 : g.eval 0 ≠ 0, orderOf (quotientXUnit g 1 hg0) = 5)).card = 0 := by
  have hcop : Nat.Coprime 5 (Nat.card (ZMod 2)) := by rw [Nat.card_zmod]; decide
  rw [card_monicIrreduciblesFinset_orderOf_eq (K := ZMod 2) (by decide) hcop (by decide)]
  have hord : orderOf (ZMod.unitOfCoprime (Nat.card (ZMod 2)) hcop.symm) = 4 := by
    convert orderOf_zmod_two_five using 3
    rw [Nat.card_zmod]
  rw [hord]
  decide

/-- The unique monic irreducible quartic of order `5` over `ZMod 2` is
`X ^ 4 + X ^ 3 + X ^ 2 + X + 1 = cyclotomic 5 (ZMod 2)`. -/
theorem orderOf_quotientXUnit_one_cyclotomic_five_zmod_two :
    ∃ h0 : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).eval 0 ≠ 0,
      orderOf (quotientXUnit (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) 1 h0) = 5 := by
  have hcop : Nat.Coprime 5 (Nat.card (ZMod 2)) := by rw [Nat.card_zmod]; decide
  refine (orderOf_quotientXUnit_one_eq_iff_dvd_cyclotomic
    not_isPrimitiveIrreducible_cyclotomic_five_zmod_two.1 (by decide) hcop).mpr ?_
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [cyclotomic_prime]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  exact ⟨1, by ring⟩

end Witnesses

end Polynomial
