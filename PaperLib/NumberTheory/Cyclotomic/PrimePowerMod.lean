/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Rank
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import PaperLib.NumberTheory.Cyclotomic.LiftingExponent
import TauCeti.Data.ZMod.Torsion
import TauCeti.Data.ZMod.Units

/-!
# Truncated $p$-Adic Valuations, Rank-$\le 2$ $p$-Groups, and Prime-Power Arithmetic

This module develops reusable prime-power modular arithmetic and finite abelian $p$-group tools,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. The truncated $p$-adic valuation `ZMod.pVal p r x` on $\mathbb{Z}/p^r\mathbb{Z}$ together with
   its divisibility, annihilation, unit-part factorization, ultrametric, and cyclic-ideal
   subquotient API.
2. Classification of finite abelian $p$-groups of generator rank at most $2$ via canonical invariant
   factors (`AddCommGroup.addEquiv_zmod_prime_pow_prod_of_rank_le_two`), including generator-pair
   and surjective $\mathbb{Z}/a\mathbb{Z} \times \mathbb{Z}/b\mathbb{Z}$ criteria.
3. Sharp prime-power multiplicative-order criteria (`ZMod.one_add_pow_mul_pow_eq_one_iff`,
   `ZMod.pow_prime_pow_eq_one_iff_le_pVal_sub_one`), binomial-coefficient $p$-adic valuation lower
   bounds (`Nat.pow_sub_dvd_choose`), and Spivey's weighted hockey-stick identity
   (`Nat.sum_mul_choose_eq`), accompanied by dyadic and rank-$3$ sharpness witnesses.

## Main definitions

- `ZMod.pVal`: truncated $p$-adic valuation on `ZMod (p ^ r)`, returning `r` at `0` and
  `padicValNat p x.val` otherwise.
- `ZMod.zmultiplesPowAddEquiv`, `ZMod.quotientZmultiplesPowAddEquiv`: canonical additive
  isomorphisms identifying $\langle p^k \rangle \le \mathbb{Z}/p^r\mathbb{Z}$ with
  $\mathbb{Z}/p^{r - \min(k, r)}\mathbb{Z}$ and the quotient
  $(\mathbb{Z}/p^r\mathbb{Z})/\langle p^k \rangle$ with $\mathbb{Z}/p^{\min(k, r)}\mathbb{Z}$.

## Main results

- `ZMod.pVal_le`, `ZMod.pVal_lt_iff_ne_zero`, `ZMod.pVal_eq_r_iff`, `ZMod.pVal_eq_zero_iff_isUnit`,
  `ZMod.pow_dvd_val_iff_le_pVal`, `ZMod.pow_mul_eq_zero_iff_le_pVal`, `ZMod.pow_dvd_iff_le_pVal`,
  `ZMod.castHom_eq_zero_iff_le_pVal`, `ZMod.cast_eq_zero_iff_le_pVal`,
  `ZMod.exists_unit_mul_pow_pVal`, `ZMod.pVal_pow_mul_unit`, `ZMod.pVal_pow`,
  `ZMod.pVal_mul_unit`, `ZMod.pVal_neg`, `ZMod.pVal_add_ge_min`, `ZMod.pVal_sub_ge_min`,
  `ZMod.pVal_mul_eq_min`, `ZMod.pVal_natCast_of_ne_zero`: divisibility, unit-part factorization,
  and ultrametric valuation laws for `ZMod.pVal`.
- `ZMod.mem_zmultiples_pow_iff_le_pVal`, `ZMod.zmultiples_pow_eq_zmultiples_pow_min`,
  `ZMod.natCard_zmultiples_pow`, `ZMod.natCard_quotient_zmultiples_pow`: membership and
  cardinality formulas for cyclic ideals $\langle p^k \rangle \le \mathbb{Z}/p^r\mathbb{Z}$.
- `AddCommGroup.rank_le_two_of_closure_pair`, `AddCommGroup.rank_le_two_of_surjective_prod_zmod`,
  `AddCommGroup.exponent_eq_of_forall_nsmul_eq_zero_of_exists_addOrderOf_eq`,
  `AddCommGroup.addEquiv_zmod_prime_pow_prod_of_rank_le_two`,
  `AddCommGroup.addEquiv_zmod_prime_pow_prod_of_addOrderOf_eq`,
  `AddCommGroup.addEquiv_zmod_prime_pow_prod_of_surjective_prod_zmod`: structure theorem for
  finite abelian $p$-groups of rank at most $2$.
- `ZMod.pow_prime_pow_eq_one_iff_min`, `ZMod.one_add_pow_mul_pow_eq_one_iff`,
  `ZMod.orderOf_one_add_pow_mul`, `ZMod.pow_prime_pow_min_eq_one_iff_le_pVal_sub_one`,
  `ZMod.pow_prime_pow_eq_one_iff_le_pVal_sub_one`, `ZMod.pow_prime_pow_min_eq_one_iff_cast_eq_one`,
  `ZMod.pow_prime_pow_eq_one_iff_cast_eq_one`: prime-power roots of unity and exact LTE order.
- `Nat.pow_sub_dvd_choose`, `Nat.sub_padicValNat_le_padicValNat_choose`,
  `Nat.pow_sub_dvd_choose_of_eq_pow_mul`, `Nat.sum_mul_choose_eq_ring`, `Nat.sum_mul_choose_eq`:
  binomial-coefficient $p$-adic valuation bounds and Spivey's weighted hockey-stick identity.
- `ZMod.exists_dyadic_pow_eq_one_and_not_le_pVal`,
  `ZMod.dyadic_one_add_pow_mul_pow_eq_one_not_dvd`,
  `AddCommGroup.isEmpty_fin_three_zmod_two_addEquiv_zmod_two_prod_zmod_four`,
  `ZMod.pVal_three_three_eighteen`: dyadic and rank-$3$ sharpness witnesses and concrete
  evaluation.

## References

- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Graduate Texts in
  Mathematics **84**, Springer, 1982, `doi:10.1007/978-1-4757-1779-2`.
- J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics **7**, Springer, 1973,
  `doi:10.1007/978-1-4684-9884-4`.
- T. M. Apostol, *Introduction to Analytic Number Theory*, Undergraduate Texts in Mathematics,
  Springer, 1976, `doi:10.1007/978-3-662-28579-4`.
- K. Zsigmondy, "Zur Theorie der Potenzreste", *Monatshefte für Mathematik* **3** (1892),
  265–284, `doi:10.1007/bf01692444`.
* Jorge Guccione, Juan José Guccione, Christian Valqui, *Cohomology of Trivial Linear Cycle
  Sets*, arXiv:2606.05520 (2026) (source licensed under CC BY 4.0).

## Tags

p-adic valuation, ZMod, prime power, abelian p-group, lifting the exponent, binomial coefficient
-/

public section

namespace ZMod

/-! ### Truncated $p$-adic valuation on $\mathbb{Z}/p^r\mathbb{Z}$ -/

/-- Truncated $p$-adic valuation on $\mathbb{Z}/p^r\mathbb{Z}$: returns $r$ at $0$ and
$v_p(\widetilde{x})$ at nonzero $x$, where $0 \le \widetilde{x} < p^r$ is the canonical
representative `x.val`. -/
@[expose] def pVal (p r : ℕ) (x : ZMod (p ^ r)) : ℕ :=
  if x = 0 then r else padicValNat p x.val

/-- Definitional unfolding of `ZMod.pVal`. -/
theorem pVal_def (p r : ℕ) (x : ZMod (p ^ r)) :
    pVal p r x = if x = 0 then r else padicValNat p x.val :=
  rfl

/-- At $0 \in \mathbb{Z}/p^r\mathbb{Z}$, the truncated $p$-adic valuation equals $r$. -/
@[simp, grind =]
theorem pVal_zero (p r : ℕ) : pVal p r 0 = r := by
  simp [pVal_def]

/-- For nonzero $x \in \mathbb{Z}/p^r\mathbb{Z}$, `ZMod.pVal p r x = padicValNat p x.val`. -/
theorem pVal_of_ne_zero {p r : ℕ} {x : ZMod (p ^ r)} (hx : x ≠ 0) :
    pVal p r x = padicValNat p x.val := by
  simp [pVal_def, hx]

/-- For every prime $p$ and $x \in \mathbb{Z}/p^r\mathbb{Z}$, `ZMod.pVal p r x < r` if and only
if $x \ne 0$. -/
theorem pVal_lt_iff_ne_zero {p r : ℕ} (hp : p.Prime) {x : ZMod (p ^ r)} :
    pVal p r x < r ↔ x ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  by_cases hx : x = 0
  · simp [hx]
  · simp only [pVal_of_ne_zero hx, hx, ne_eq, not_false_eq_true, iff_true]
    have hpow_le : p ^ padicValNat p x.val ≤ x.val := by
      rw [Nat.padicValNat_def]
      exact Nat.le_of_dvd (ZMod.val_pos.mpr hx) (pow_multiplicity_dvd p x.val)
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hpow_le x.val_lt)

/-- For every prime $p$ and $x \in \mathbb{Z}/p^r\mathbb{Z}$, `ZMod.pVal p r x ≤ r`. -/
theorem pVal_le {p r : ℕ} (hp : p.Prime) (x : ZMod (p ^ r)) : pVal p r x ≤ r := by
  by_cases hx : x = 0
  · simp [hx]
  · exact ((pVal_lt_iff_ne_zero hp).mpr hx).le

/-- For every prime $p$ and $x \in \mathbb{Z}/p^r\mathbb{Z}$, `ZMod.pVal p r x = r` if and only
if $x = 0$. -/
theorem pVal_eq_r_iff {p r : ℕ} (hp : p.Prime) {x : ZMod (p ^ r)} :
    pVal p r x = r ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact ((pVal_lt_iff_ne_zero hp).mpr hx).ne h
  · rintro rfl
    exact pVal_zero p r

/-- For every prime $p$ and $x \in \mathbb{Z}/p^r\mathbb{Z}$, `ZMod.pVal p r x = 0` if and only
if $x$ is a unit. -/
theorem pVal_eq_zero_iff_isUnit {p r : ℕ} (hp : p.Prime) {x : ZMod (p ^ r)} :
    pVal p r x = 0 ↔ IsUnit x := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    rw [Subsingleton.elim x 0, pVal_zero]
    exact iff_of_true rfl (isUnit_of_subsingleton (0 : ZMod (p ^ 0)))
  · by_cases hx : x = 0
    · subst hx
      have : Nontrivial (ZMod (p ^ r)) :=
        ZMod.nontrivial_iff.mpr (one_lt_pow₀ hp.one_lt hr.ne').ne'
      simp [hr.ne']
    · rw [pVal_of_ne_zero hx, Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
      simp only [hp.ne_one, (ZMod.val_ne_zero x).mpr hx, false_or]
      rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hr,
        ZMod.val_natCast_of_lt x.val_lt, Nat.coprime_comm, hp.coprime_iff_not_dvd]

/-- For a prime $p$ and $k \le r$, $p^k \mid x.\mathrm{val}$ if and only if
$k \le \mathrm{pVal}_{p, r}(x)$. -/
theorem pow_dvd_val_iff_le_pVal {p r k : ℕ} (hp : p.Prime) (hk : k ≤ r) (x : ZMod (p ^ r)) :
    p ^ k ∣ x.val ↔ k ≤ pVal p r x := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  by_cases hx : x = 0
  · subst hx
    simp [hk]
  · rw [pVal_of_ne_zero hx, Nat.padicValNat_def,
      multiplicity_dvd_iff_le ((ZMod.val_ne_zero x).mpr hx)]

/-- For a prime $p$ and $k \le r$, $p^{r - k} \cdot x = 0$ in $\mathbb{Z}/p^r\mathbb{Z}$ if and
only if $k \le \mathrm{pVal}_{p, r}(x)$. -/
theorem pow_mul_eq_zero_iff_le_pVal {p r k : ℕ} (hp : p.Prime) (hk : k ≤ r) (x : ZMod (p ^ r)) :
    ((p ^ (r - k) : ℕ) : ZMod (p ^ r)) * x = 0 ↔ k ≤ pVal p r x := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hmul : p ^ (r - k) * p ^ k = p ^ r := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [← ZMod.dvd_val_iff_natCast_mul_eq_zero hmul x, pow_dvd_val_iff_le_pVal hp hk]

/-- For a prime $p$ and $k \le r$, $p^k \mid x$ in $\mathbb{Z}/p^r\mathbb{Z}$ if and only if
$k \le \mathrm{pVal}_{p, r}(x)$. -/
theorem pow_dvd_iff_le_pVal {p r k : ℕ} (hp : p.Prime) (hk : k ≤ r) (x : ZMod (p ^ r)) :
    ((p ^ k : ℕ) : ZMod (p ^ r)) ∣ x ↔ k ≤ pVal p r x := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  constructor
  · rintro ⟨y, rfl⟩
    rw [← pow_mul_eq_zero_iff_le_pVal hp hk, ← mul_assoc, ← Nat.cast_mul, ← pow_add,
      Nat.sub_add_cancel hk, ZMod.natCast_self, zero_mul]
  · intro hle
    obtain ⟨q, hq⟩ := (pow_dvd_val_iff_le_pVal hp hk x).mpr hle
    refine ⟨(q : ZMod (p ^ r)), ?_⟩
    rw [← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]

/-- For a prime $p$ and $k \le r$, reducing $x \in \mathbb{Z}/p^r\mathbb{Z}$ along `ZMod.castHom`
to $\mathbb{Z}/p^k\mathbb{Z}$ gives $0$ if and only if $k \le \mathrm{pVal}_{p, r}(x)$. -/
theorem castHom_eq_zero_iff_le_pVal {p r k : ℕ} (hp : p.Prime) (hk : k ≤ r) (x : ZMod (p ^ r)) :
    ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) x = 0 ↔ k ≤ pVal p r x := by
  have hmul : p ^ (r - k) * p ^ k = p ^ r := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [← pow_mul_eq_zero_iff_le_pVal hp hk,
    ZMod.natCast_mul_eq_zero_iff (p ^ k) hmul (pow_ne_zero _ hp.ne_zero) x]

/-- For a prime $p$ and $k \le r$, `(x.cast : ZMod (p ^ k)) = 0` if and only if
$k \le \mathrm{pVal}_{p, r}(x)$. -/
theorem cast_eq_zero_iff_le_pVal {p r k : ℕ} (hp : p.Prime) (hk : k ≤ r) (x : ZMod (p ^ r)) :
    (x.cast : ZMod (p ^ k)) = 0 ↔ k ≤ pVal p r x := by
  simpa [ZMod.castHom_apply] using castHom_eq_zero_iff_le_pVal hp hk x

private lemma natCast_eq_pow_padicValNat_mul_unit {p r n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ∃ u : (ZMod (p ^ r))ˣ,
      (n : ZMod (p ^ r)) =
        (p : ZMod (p ^ r)) ^ padicValNat p n * (u : ZMod (p ^ r)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfac : p ^ padicValNat p n * ordCompl[p] n = n := by
    rw [← Nat.ordProj_eq_pow_padicValNat hp, Nat.ordProj_mul_ordCompl_eq_self]
  have hcop : Nat.Coprime (ordCompl[p] n) (p ^ r) :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn)).symm.pow_right r
  refine ⟨ZMod.unitOfCoprime (ordCompl[p] n) hcop, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ← Nat.cast_pow, ← Nat.cast_mul, hfac]

/-- Unit-part factorization in $\mathbb{Z}/p^r\mathbb{Z}$: every $x \in \mathbb{Z}/p^r\mathbb{Z}$
factors as $x = p^{\mathrm{pVal}_{p, r}(x)} \cdot u$ for some unit
$u \in (\mathbb{Z}/p^r\mathbb{Z})^\times$ (with $u = 1$ when $x = 0$). -/
theorem exists_unit_mul_pow_pVal {p r : ℕ} (hp : p.Prime) (x : ZMod (p ^ r)) :
    ∃ u : (ZMod (p ^ r))ˣ, x = (p : ZMod (p ^ r)) ^ pVal p r x * (u : ZMod (p ^ r)) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  by_cases hx : x = 0
  · subst hx
    exact ⟨1, by simp [pVal_zero, ← Nat.cast_pow]⟩
  · obtain ⟨u, hu⟩ := natCast_eq_pow_padicValNat_mul_unit (r := r) hp ((ZMod.val_ne_zero x).mpr hx)
    refine ⟨u, ?_⟩
    rw [pVal_of_ne_zero hx, ← hu, ZMod.natCast_zmod_val]

/-- Valuation of a prime-power multiple of a unit: for $v \le r$ and
$u \in (\mathbb{Z}/p^r\mathbb{Z})^\times$, $\mathrm{pVal}_{p, r}(p^v u) = v$. -/
theorem pVal_pow_mul_unit {p r v : ℕ} (hp : p.Prime) (hv : v ≤ r) (u : (ZMod (p ^ r))ˣ) :
    pVal p r ((p : ZMod (p ^ r)) ^ v * (u : ZMod (p ^ r))) = v := by
  rcases eq_or_lt_of_le hv with rfl | hlt
  · rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul, pVal_zero]
  · set y : ZMod (p ^ r) := (p : ZMod (p ^ r)) ^ v * (u : ZMod (p ^ r))
    have hge : v ≤ pVal p r y :=
      (pow_dvd_iff_le_pVal hp hv y).mp ⟨(u : ZMod (p ^ r)), by simp [y]⟩
    have hlt' : ¬ v + 1 ≤ pVal p r y := by
      intro hle
      have hzero := (pow_mul_eq_zero_iff_le_pVal hp hlt y).mpr hle
      have hzero' : ((p ^ (r - 1) : ℕ) : ZMod (p ^ r)) * (u : ZMod (p ^ r)) = 0 := by
        simpa only [y, ← mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul, ← pow_add,
          show r - (v + 1) + v = r - 1 by omega] using hzero
      have hpow0 : ((p ^ (r - 1) : ℕ) : ZMod (p ^ r)) = 0 :=
        u.isUnit.mul_left_eq_zero.mp hzero'
      have hdvd : p ^ r ∣ p ^ (r - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hpow0
      have hle' : r ≤ r - 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
      omega
    omega

/-- For every prime $p$ and $k \in \mathbb{N}$, $\mathrm{pVal}_{p, r}(p^k) = \min(r, k)$. -/
theorem pVal_pow {p r k : ℕ} (hp : p.Prime) :
    pVal p r ((p : ZMod (p ^ r)) ^ k) = min r k := by
  rcases le_total k r with hk | hk
  · simpa [min_eq_right hk] using pVal_pow_mul_unit hp hk (1 : (ZMod (p ^ r))ˣ)
  · have hzero : (p : ZMod (p ^ r)) ^ k = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p hk
    rw [hzero, pVal_zero, min_eq_left hk]

/-- Multiplying by a unit preserves `ZMod.pVal`. -/
theorem pVal_mul_unit {p r : ℕ} (hp : p.Prime) (x : ZMod (p ^ r)) (u : (ZMod (p ^ r))ˣ) :
    pVal p r (x * (u : ZMod (p ^ r))) = pVal p r x := by
  obtain ⟨v, hv⟩ := exists_unit_mul_pow_pVal hp x
  conv_lhs => rw [hv, mul_assoc, ← Units.val_mul]
  exact pVal_pow_mul_unit hp (pVal_le hp x) (v * u)

/-- Negation preserves `ZMod.pVal`. -/
theorem pVal_neg {p r : ℕ} (hp : p.Prime) (x : ZMod (p ^ r)) :
    pVal p r (-x) = pVal p r x := by
  simpa using pVal_mul_unit hp x (-1 : (ZMod (p ^ r))ˣ)

/-- Ultrametric inequality for addition:
$\min(\mathrm{pVal}_{p, r}(x), \mathrm{pVal}_{p, r}(y)) \le \mathrm{pVal}_{p, r}(x + y)$. -/
theorem pVal_add_ge_min {p r : ℕ} (hp : p.Prime) (x y : ZMod (p ^ r)) :
    min (pVal p r x) (pVal p r y) ≤ pVal p r (x + y) := by
  set m := min (pVal p r x) (pVal p r y)
  have hm_le : m ≤ r := le_trans (min_le_left _ _) (pVal_le hp x)
  have hx : ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ x :=
    (pow_dvd_iff_le_pVal hp hm_le x).mpr (min_le_left _ _)
  have hy : ((p ^ m : ℕ) : ZMod (p ^ r)) ∣ y :=
    (pow_dvd_iff_le_pVal hp hm_le y).mpr (min_le_right _ _)
  exact (pow_dvd_iff_le_pVal hp hm_le (x + y)).mp (dvd_add hx hy)

/-- Ultrametric inequality for subtraction:
$\min(\mathrm{pVal}_{p, r}(x), \mathrm{pVal}_{p, r}(y)) \le \mathrm{pVal}_{p, r}(x - y)$. -/
theorem pVal_sub_ge_min {p r : ℕ} (hp : p.Prime) (x y : ZMod (p ^ r)) :
    min (pVal p r x) (pVal p r y) ≤ pVal p r (x - y) := by
  rw [sub_eq_add_neg, ← pVal_neg hp y]
  exact pVal_add_ge_min hp x (-y)

/-- Multiplicativity of the truncated valuation:
$\mathrm{pVal}_{p, r}(xy) = \min(r, \mathrm{pVal}_{p, r}(x) + \mathrm{pVal}_{p, r}(y))$. -/
theorem pVal_mul_eq_min {p r : ℕ} (hp : p.Prime) (x y : ZMod (p ^ r)) :
    pVal p r (x * y) = min r (pVal p r x + pVal p r y) := by
  obtain ⟨ux, hx⟩ := exists_unit_mul_pow_pVal hp x
  obtain ⟨uy, hy⟩ := exists_unit_mul_pow_pVal hp y
  have hxy : x * y = (p : ZMod (p ^ r)) ^ (pVal p r x + pVal p r y) *
      ((ux * uy : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) := by
    conv_lhs => rw [hx, hy]
    rw [pow_add, Units.val_mul]
    ring
  rw [hxy, pVal_mul_unit hp, pVal_pow hp]

/-- For a prime $p$ and nonzero $n \in \mathbb{N}$,
$\mathrm{pVal}_{p, r}(n \bmod p^r) = \min(r, v_p(n))$. -/
theorem pVal_natCast_of_ne_zero {p r n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    pVal p r (n : ZMod (p ^ r)) = min r (padicValNat p n) := by
  obtain ⟨u, hu⟩ := natCast_eq_pow_padicValNat_mul_unit (r := r) hp hn
  rw [hu, pVal_mul_unit hp, pVal_pow hp]

/-! ### Cyclic ideals $\langle p^k \rangle \le \mathbb{Z}/p^r\mathbb{Z}$ and their quotients -/

/-- For a prime $p$ and $k \le r$, $x \in \langle p^k \rangle \le \mathbb{Z}/p^r\mathbb{Z}$ if and
only if $k \le \mathrm{pVal}_{p, r}(x)$. -/
theorem mem_zmultiples_pow_iff_le_pVal {p r k : ℕ} (hp : p.Prime) (hk : k ≤ r)
    (x : ZMod (p ^ r)) :
    x ∈ AddSubgroup.zmultiples ((p ^ k : ℕ) : ZMod (p ^ r)) ↔ k ≤ pVal p r x := by
  rw [AddSubgroup.mem_zmultiples_iff, ← pow_dvd_iff_le_pVal hp hk]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(t : ZMod (p ^ r)), by rw [zsmul_eq_mul, mul_comm]⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨t, by rw [zsmul_eq_mul, mul_comm]⟩

/-- For all $p, r, k \in \mathbb{N}$,
$\langle p^k \rangle = \langle p^{\min(k, r)} \rangle$ as additive subgroups of
$\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem zmultiples_pow_eq_zmultiples_pow_min {p r k : ℕ} :
    AddSubgroup.zmultiples ((p ^ k : ℕ) : ZMod (p ^ r)) =
      AddSubgroup.zmultiples ((p ^ min k r : ℕ) : ZMod (p ^ r)) := by
  rcases le_total k r with hk | hk
  · rw [min_eq_left hk]
  · rw [min_eq_right hk]
    have h0 : ((p ^ k : ℕ) : ZMod (p ^ r)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p hk)
    rw [h0, ZMod.natCast_self]

/-- Additive isomorphism $\langle p^k \rangle \simeq_+ \mathbb{Z}/p^{r - \min(k, r)}\mathbb{Z}$
for the cyclic subgroup generated by $p^k$ in $\mathbb{Z}/p^r\mathbb{Z}$. -/
noncomputable def zmultiplesPowAddEquiv {p r k : ℕ} (hp : p.Prime) :
    AddSubgroup.zmultiples ((p ^ k : ℕ) : ZMod (p ^ r)) ≃+ ZMod (p ^ (r - min k r)) := by
  have hm_le : min k r ≤ r := min_le_right k r
  have hmul : p ^ (r - min k r) * p ^ min k r = p ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hm_le]
  let f : ZMod (p ^ (r - min k r)) →+ AddSubgroup.zmultiples ((p ^ k : ℕ) : ZMod (p ^ r)) :=
    (ZMod.mulCastHom (p ^ min k r) hmul).codRestrict _ fun a ↦ by
      rw [zmultiples_pow_eq_zmultiples_pow_min, mem_zmultiples_pow_iff_le_pVal hp hm_le,
        ← castHom_eq_zero_iff_le_pVal hp hm_le]
      exact ZMod.castHom_mulCastHom (p ^ min k r) hmul a
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ZMod.mulCastHom_injective (p ^ min k r) hmul (pow_ne_zero _ hp.ne_zero)
      (congrArg Subtype.val hab), fun ⟨y, hy⟩ ↦ ?_⟩
    rw [zmultiples_pow_eq_zmultiples_pow_min, mem_zmultiples_pow_iff_le_pVal hp hm_le,
      ← castHom_eq_zero_iff_le_pVal hp hm_le] at hy
    obtain ⟨a, ha⟩ := (ZMod.exact_mulCastHom_castHom (p ^ min k r) hmul y).mp hy
    exact ⟨a, Subtype.ext ha⟩
  exact (AddEquiv.ofBijective f hbij).symm

/-- Cardinality of the cyclic subgroup $\langle p^k \rangle \le \mathbb{Z}/p^r\mathbb{Z}$:
$|\langle p^k \rangle| = p^{r - \min(k, r)}$. -/
theorem natCard_zmultiples_pow {p r k : ℕ} (hp : p.Prime) :
    Nat.card (AddSubgroup.zmultiples ((p ^ k : ℕ) : ZMod (p ^ r))) = p ^ (r - min k r) := by
  have : NeZero (p ^ (r - min k r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_congr (zmultiplesPowAddEquiv (p := p) (r := r) (k := k) hp).toEquiv, Nat.card_zmod]

/-- Quotient isomorphism
$(\mathbb{Z}/p^r\mathbb{Z}) / \langle p^k \rangle \simeq_+ \mathbb{Z}/p^{\min(k, r)}\mathbb{Z}$. -/
noncomputable def quotientZmultiplesPowAddEquiv {p r k : ℕ} (hp : p.Prime) :
    ZMod (p ^ r) ⧸ AddSubgroup.zmultiples ((p ^ k : ℕ) : ZMod (p ^ r)) ≃+
      ZMod (p ^ min k r) := by
  have hm_le : min k r ≤ r := min_le_right k r
  let π : ZMod (p ^ r) →+ ZMod (p ^ min k r) :=
    (ZMod.castHom (pow_dvd_pow p hm_le) (ZMod (p ^ min k r))).toAddMonoidHom
  have hsurj : Function.Surjective π := ZMod.castHom_surjective (pow_dvd_pow p hm_le)
  have hker : π.ker = AddSubgroup.zmultiples ((p ^ k : ℕ) : ZMod (p ^ r)) := by
    ext x
    rw [zmultiples_pow_eq_zmultiples_pow_min, mem_zmultiples_pow_iff_le_pVal hp hm_le,
      ← castHom_eq_zero_iff_le_pVal hp hm_le]
    rfl
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj)

/-- Cardinality of the quotient $(\mathbb{Z}/p^r\mathbb{Z}) / \langle p^k \rangle$:
$|(\mathbb{Z}/p^r\mathbb{Z}) / \langle p^k \rangle| = p^{\min(k, r)}$. -/
theorem natCard_quotient_zmultiples_pow {p r k : ℕ} (hp : p.Prime) :
    Nat.card (ZMod (p ^ r) ⧸ AddSubgroup.zmultiples ((p ^ k : ℕ) : ZMod (p ^ r))) =
      p ^ min k r := by
  have : NeZero (p ^ min k r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_congr (quotientZmultiplesPowAddEquiv (p := p) (r := r) (k := k) hp).toEquiv,
    Nat.card_zmod]

end ZMod

namespace AddCommGroup

/-! ### Structure of finite abelian $p$-groups of rank at most $2$ -/

/-- If a finite additive group $G$ is generated by two elements $x, y$, then
`AddGroup.rank G ≤ 2`. -/
theorem rank_le_two_of_closure_pair {G : Type*} [AddCommGroup G] [Finite G] {x y : G}
    (h : AddSubgroup.closure ({x, y} : Set G) = ⊤) : AddGroup.rank G ≤ 2 := by
  classical
  let S : Finset G := {x, y}
  have hS : AddSubgroup.closure (S : Set G) = ⊤ := by simpa [S] using h
  exact (AddGroup.rank_le hS).trans (Finset.card_le_two)

/-- If there is a surjective additive homomorphism $\mathbb{Z}/a\mathbb{Z} \times
\mathbb{Z}/b\mathbb{Z} \to_+ G$ onto a finite additive abelian group $G$, then
`AddGroup.rank G ≤ 2`. -/
theorem rank_le_two_of_surjective_prod_zmod {G : Type*} [AddCommGroup G] [Finite G] {a b : ℕ}
    (f : ZMod a × ZMod b →+ G) (hf : Function.Surjective f) : AddGroup.rank G ≤ 2 := by
  refine rank_le_two_of_closure_pair (x := f (1, 0)) (y := f (0, 1)) ?_
  rw [eq_top_iff]
  intro g _
  obtain ⟨⟨x, y⟩, rfl⟩ := hf g
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
  have hxy : ((m : ZMod a), (n : ZMod b)) = m • ((1 : ZMod a), (0 : ZMod b)) +
      n • ((0 : ZMod a), (1 : ZMod b)) := by
    ext <;> simp
  rw [hxy, map_add, map_zsmul, map_zsmul]
  exact AddSubgroup.add_mem _
    (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) m)
    (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) n)

/-- If $n \cdot g = 0$ for every $g \in G$ and some element has additive order exactly $n$, then
`AddMonoid.exponent G = n`. -/
theorem exponent_eq_of_forall_nsmul_eq_zero_of_exists_addOrderOf_eq {G : Type*} [AddCommGroup G]
    {n : ℕ} (hnsmul : ∀ g : G, n • g = 0) (hex : ∃ g : G, addOrderOf g = n) :
    AddMonoid.exponent G = n := by
  obtain ⟨g, hg⟩ := hex
  exact Nat.dvd_antisymm (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero hnsmul)
    (hg ▸ AddMonoid.addOrder_dvd_exponent g)

private def piFinOneAddEquiv (a : ℕ) : (∀ i : Fin [a].length, ZMod [a][i]) ≃+ ZMod a where
  toFun f := f ⟨0, by simp⟩
  invFun x i := by
    have hi : i = ⟨0, by simp⟩ := Fin.fin_one_eq_zero i
    exact hi ▸ x
  left_inv f := funext fun i ↦ by
    have hi : i = ⟨0, by simp⟩ := Fin.fin_one_eq_zero i
    subst hi; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def piFinTwoAddEquiv (a b : ℕ) :
    (∀ i : Fin [a, b].length, ZMod [a, b][i]) ≃+ ZMod a × ZMod b where
  toFun f := (f ⟨0, by simp⟩, f ⟨1, by simp⟩)
  invFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  left_inv f := funext fun i ↦ by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl
  map_add' _ _ := rfl

private def piListCongrAddEquiv {l₁ l₂ : List ℕ} (h : l₁ = l₂) :
    (∀ i : Fin l₁.length, ZMod l₁[i]) ≃+ (∀ i : Fin l₂.length, ZMod l₂[i]) := by
  subst h; exact AddEquiv.refl _

/-- **Structure of rank-$\le 2$ finite abelian $p$-groups**: if $G$ is a finite additive abelian
group with $|G| = p^N$, `AddGroup.rank G ≤ 2`, and `AddMonoid.exponent G = p ^ M`, then $M \le N$
and $G \simeq_+ \mathbb{Z}/p^M\mathbb{Z} \times \mathbb{Z}/p^{N - M}\mathbb{Z}$. -/
theorem addEquiv_zmod_prime_pow_prod_of_rank_le_two {G : Type*} [AddCommGroup G] [Finite G]
    {p N M : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ N) (hrank : AddGroup.rank G ≤ 2)
    (hexp : AddMonoid.exponent G = p ^ M) :
    M ≤ N ∧ Nonempty (G ≃+ ZMod (p ^ M) × ZMod (p ^ (N - M))) := by
  have hMN : M ≤ N := by
    have hdvd : p ^ M ∣ p ^ N := by
      rw [← hexp, ← hcard]
      exact AddGroup.exponent_dvd_nat_card
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  refine ⟨hMN, ?_⟩
  have hprod : (invariantFactors G).prod = p ^ N := by rw [prod_invariantFactors G, hcard]
  have hlast : (invariantFactors G).getLastD 1 = p ^ M := by
    rw [getLastD_invariantFactors_eq_exponent G, hexp]
  have hlen : (invariantFactors G).length ≤ 2 := by
    rwa [← rank_eq_length_invariantFactors G]
  obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors G
  rcases hd : invariantFactors G with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp only [hd, List.prod_nil, List.getLastD_nil] at hprod hlast
    have hN0 : N = 0 := (Nat.pow_eq_one.mp hprod.symm).resolve_left hp.ne_one
    have hM0 : M = 0 := (Nat.pow_eq_one.mp hlast.symm).resolve_left hp.ne_one
    subst hN0 hM0
    have : Subsingleton G := invariantFactors_eq_nil_iff.mp hd
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    exact ⟨{
      toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun x ↦ Subsingleton.elim _ x
      right_inv := fun y ↦ Subsingleton.elim _ y
      map_add' := fun _ _ ↦ Subsingleton.elim _ _ }⟩
  · simp only [hd, List.prod_singleton, List.getLastD_cons, List.getLastD_nil] at hprod hlast
    have hMN_eq : M = N := Nat.pow_right_injective hp.one_lt (hlast.symm.trans hprod)
    subst hMN_eq
    have ha : a = p ^ M := hlast
    have e1 : G ≃+ ∀ i : Fin [a].length, ZMod [a][i] := e.trans (piListCongrAddEquiv hd)
    have e2 : ZMod a ≃+ ZMod (p ^ M) := (ZMod.ringEquivCongr ha).toAddEquiv
    have e3 : ZMod (p ^ M) ≃+ ZMod (p ^ M) × ZMod (p ^ (M - M)) := by
      rw [Nat.sub_self, pow_zero]
      exact AddEquiv.prodUnique.symm
    exact ⟨e1.trans ((piFinOneAddEquiv a).trans (e2.trans e3))⟩
  · simp only [hd, List.prod_cons, List.prod_nil, mul_one, List.getLastD_cons,
      List.getLastD_nil] at hprod hlast
    have hb : b = p ^ M := hlast
    have ha : a = p ^ (N - M) := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos M)
      rw [← hb, hprod, hb, ← pow_add, Nat.sub_add_cancel hMN]
    have e1 : G ≃+ ∀ i : Fin [a, b].length, ZMod [a, b][i] := e.trans (piListCongrAddEquiv hd)
    have e2 : ZMod a × ZMod b ≃+ ZMod (p ^ M) × ZMod (p ^ (N - M)) :=
      AddEquiv.prodComm.trans
        ((ZMod.ringEquivCongr hb).toAddEquiv.prodCongr (ZMod.ringEquivCongr ha).toAddEquiv)
    exact ⟨e1.trans ((piFinTwoAddEquiv a b).trans e2)⟩
  · simp [hd] at hlen

/-- Rank-$\le 2$ finite abelian $p$-group classification from a global annihilator $p^M$ and an
element of exact additive order $p^M$. -/
theorem addEquiv_zmod_prime_pow_prod_of_addOrderOf_eq {G : Type*} [AddCommGroup G] [Finite G]
    {p N M : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ N) (hrank : AddGroup.rank G ≤ 2)
    (hnsmul : ∀ g : G, p ^ M • g = 0) (hex : ∃ g : G, addOrderOf g = p ^ M) :
    AddMonoid.exponent G = p ^ M ∧ M ≤ N ∧ Nonempty (G ≃+ ZMod (p ^ M) × ZMod (p ^ (N - M))) := by
  have hexp : AddMonoid.exponent G = p ^ M :=
    exponent_eq_of_forall_nsmul_eq_zero_of_exists_addOrderOf_eq hnsmul hex
  exact ⟨hexp, addEquiv_zmod_prime_pow_prod_of_rank_le_two hp hcard hrank hexp⟩

/-- Rank-$\le 2$ finite abelian $p$-group classification for a quotient of
$\mathbb{Z}/a\mathbb{Z} \times \mathbb{Z}/b\mathbb{Z}$ of cardinality $p^N$ with annihilator $p^M$
and an element of exact additive order $p^M$. -/
theorem addEquiv_zmod_prime_pow_prod_of_surjective_prod_zmod {G : Type*} [AddCommGroup G]
    [Finite G] {a b p N M : ℕ} (hp : p.Prime) (f : ZMod a × ZMod b →+ G)
    (hf : Function.Surjective f) (hcard : Nat.card G = p ^ N)
    (hnsmul : ∀ g : G, p ^ M • g = 0) (hex : ∃ g : G, addOrderOf g = p ^ M) :
    AddMonoid.exponent G = p ^ M ∧ M ≤ N ∧ Nonempty (G ≃+ ZMod (p ^ M) × ZMod (p ^ (N - M))) :=
  addEquiv_zmod_prime_pow_prod_of_addOrderOf_eq hp hcard
    (rank_le_two_of_surjective_prod_zmod f hf) hnsmul hex

end AddCommGroup

namespace ZMod

/-! ### Prime-power roots of unity and sharp LTE multiplicative order -/

/-- For every prime $p$, $r \ge 1$, $\eta \in \mathbb{N}$, and $a \in \mathbb{Z}/p^r\mathbb{Z}$,
$a^{p^\eta} = 1$ if and only if $a^{p^{\min(r - 1, \eta)}} = 1$. -/
theorem pow_prime_pow_eq_one_iff_min {p r η : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (a : ZMod (p ^ r)) :
    a ^ (p ^ η) = 1 ↔ a ^ (p ^ min (r - 1) η) = 1 := by
  constructor
  · intro ha
    have hu : IsUnit a := IsUnit.of_pow_eq_one ha (pow_ne_zero η hp.ne_zero)
    let u : (ZMod (p ^ r))ˣ := hu.unit
    have hu_eq : (u : ZMod (p ^ r)) = a := hu.unit_spec
    have hu_pow : u ^ (p ^ η) = 1 := Units.ext (by simpa [hu_eq] using ha)
    have hord_dvd_η : orderOf u ∣ p ^ η := orderOf_dvd_of_pow_eq_one hu_pow
    have hord_dvd_φ : orderOf u ∣ p ^ (r - 1) * (p - 1) := by
      have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
      rw [← Nat.totient_prime_pow hp hr, ← ZMod.card_units_eq_totient]
      exact orderOf_dvd_card
    have hcop_p : Nat.Coprime p (p - 1) :=
      hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos Nat.one_pos))
    have hcop_ord : Nat.Coprime (orderOf u) (p - 1) :=
      (hcop_p.pow_left η).coprime_dvd_left hord_dvd_η
    have hord_dvd_r : orderOf u ∣ p ^ (r - 1) := hcop_ord.dvd_of_dvd_mul_right hord_dvd_φ
    have hord_dvd_min : orderOf u ∣ p ^ min (r - 1) η := by
      rcases min_cases (r - 1) η with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rwa [hmin]
    have hu_min : u ^ (p ^ min (r - 1) η) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_min
    simpa [hu_eq] using congrArg Units.val hu_min
  · intro ha
    obtain ⟨k, hk⟩ := pow_dvd_pow p (min_le_right (r - 1) η)
    rw [hk, pow_mul, ha, one_pow]

/-- **Sharp Lifting-the-Exponent order criterion in $\mathbb{Z}/p^r\mathbb{Z}$**: for an odd
prime $p$, $1 \le m \le r$, any unit $s \in (\mathbb{Z}/p^r\mathbb{Z})^\times$, and any
$h \in \mathbb{N}$, $(1 + p^m s)^h = 1$ in $\mathbb{Z}/p^r\mathbb{Z}$ if and only if
$p^{r - m} \mid h$. -/
theorem one_add_pow_mul_pow_eq_one_iff {p r m h : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (hmr : m ≤ r) {s : ZMod (p ^ r)} (hs : IsUnit s) :
    (1 + (p : ZMod (p ^ r)) ^ m * s) ^ h = 1 ↔ p ^ (r - m) ∣ h := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rcases eq_or_lt_of_le hmr with rfl | hlt
  · simp [← Nat.cast_pow]
  · rcases Nat.eq_zero_or_pos h with rfl | hh
    · simp
    · have hpVal_s : pVal p r s = 0 := (pVal_eq_zero_iff_isUnit hp).mpr hs
      have hs_ne : s ≠ 0 := (pVal_lt_iff_ne_zero hp).mp (by omega)
      have hs_val_ne : s.val ≠ 0 := (ZMod.val_ne_zero s).mpr hs_ne
      have hs_padic : padicValNat p s.val = 0 := by rwa [← pVal_of_ne_zero hs_ne]
      set t : ℕ := 1 + p ^ m * s.val
      have ht_ge : 2 ≤ t := by
        have hp_pow : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
        have hs_pos : 1 ≤ s.val := ZMod.val_pos.mpr hs_ne
        have : 1 ≤ p ^ m * s.val := Nat.mul_pos hp_pow hs_pos
        omega
      have ht_sub : t - 1 = p ^ m * s.val := by omega
      have hpm_ne : p ^ m ≠ 0 := pow_ne_zero m hp.ne_zero
      have hpadic_t : padicValNat p (t - 1) = m := by
        rw [ht_sub, Nat.padicValNat_def, Nat.multiplicity_mul hpm_ne hs_val_ne,
          Nat.multiplicity_prime_pow]
        have hs_m : multiplicity p s.val = 0 := Nat.padicValNat_def.symm.trans hs_padic
        rw [hs_m, add_zero]
      have hlte_dvd : Nat.lteModulus p ∣ t - 1 := by
        rw [Nat.lteModulus_of_ne_two hp2, ht_sub]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) s.val
      have ht_cast : (t : ZMod (p ^ r)) = 1 + (p : ZMod (p ^ r)) ^ m * s := by
        simp [t]
      have hth_gt : 1 < t ^ h := one_lt_pow₀ (by omega : 1 < t) hh.ne'
      have hth_sub_ne : t ^ h - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hth_gt
      have h1cast : (1 : ZMod (p ^ r)) = ((1 : ℕ) : ZMod (p ^ r)) := Nat.cast_one.symm
      rw [← ht_cast, ← Nat.cast_pow, h1cast,
        ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm, Nat.modEq_iff_dvd' hth_gt.le,
        multiplicity_dvd_iff_le hth_sub_ne, multiplicity_dvd_iff_le hh.ne',
        ← Nat.padicValNat_def, ← Nat.padicValNat_def,
        Nat.padicValNat_pow_sub_one_of_lteModulus_dvd_sub_one hp ht_ge hh hlte_dvd, hpadic_t]
      omega

/-- Exact multiplicative order of $1 + p^m s$ in $\mathbb{Z}/p^r\mathbb{Z}$ for an odd prime $p$,
$1 \le m \le r$, and a unit $s$: $\mathrm{ord}(1 + p^m s) = p^{r - m}$. -/
theorem orderOf_one_add_pow_mul {p r m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (hmr : m ≤ r) {s : ZMod (p ^ r)} (hs : IsUnit s) :
    orderOf (1 + (p : ZMod (p ^ r)) ^ m * s) = p ^ (r - m) := by
  have h1 : (1 + (p : ZMod (p ^ r)) ^ m * s) ^ (p ^ (r - m)) = 1 :=
    (one_add_pow_mul_pow_eq_one_iff hp hp2 hm hmr hs).mpr dvd_rfl
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h1)
    ((one_add_pow_mul_pow_eq_one_iff hp hp2 hm hmr hs).mp (pow_orderOf_eq_one _))

private lemma pow_prime_pow_min_eq_one_iff_le_pVal_sub_one_odd {p r η : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hr : 1 ≤ r) (a : ZMod (p ^ r)) :
    a ^ (p ^ min (r - 1) η) = 1 ↔ r - min (r - 1) η ≤ pVal p r (a - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set η₀ := min (r - 1) η
  have hη₀_lt : η₀ < r := lt_of_le_of_lt (min_le_left (r - 1) η) (by omega)
  have hm_le : pVal p r (a - 1) ≤ r := pVal_le hp (a - 1)
  obtain ⟨u, hu⟩ := exists_unit_mul_pow_pVal hp (a - 1)
  have ha_eq : a = 1 + (p : ZMod (p ^ r)) ^ pVal p r (a - 1) * (u : ZMod (p ^ r)) :=
    eq_add_of_sub_eq' hu
  constructor
  · intro ha
    let π := ZMod.castHom (pow_dvd_pow p hr) (ZMod (p ^ 1))
    have hπ : (π a) ^ (p ^ η₀) = 1 := by rw [← map_pow, ha, map_one]
    have hpow1 : (ZMod.ringEquivCongr (pow_one p)) (π a) ^ (p ^ η₀) =
        (ZMod.ringEquivCongr (pow_one p)) (π a) := by
      simp
    have hpow1' : (ZMod.ringEquivCongr (pow_one p)) (π a) = 1 := by
      rw [← hpow1, ← map_pow, hπ, map_one]
    have hcast_eq : π a = 1 :=
      (ZMod.ringEquivCongr (pow_one p)).injective (hpow1'.trans (map_one _).symm)
    have hsub0 : π (a - 1) = 0 := by rw [map_sub, hcast_eq, map_one, sub_self]
    have hm_ge : 1 ≤ pVal p r (a - 1) := (castHom_eq_zero_iff_le_pVal hp hr (a - 1)).mp hsub0
    rw [ha_eq, one_add_pow_mul_pow_eq_one_iff hp hp2 hm_ge hm_le u.isUnit] at ha
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ha
    omega
  · intro hle
    have hm_ge : 1 ≤ pVal p r (a - 1) := by omega
    rw [ha_eq, one_add_pow_mul_pow_eq_one_iff hp hp2 hm_ge hm_le u.isUnit]
    exact pow_dvd_pow p (by omega)

/-- Characterization of $p^{\eta_0}$-th roots of unity in $\mathbb{Z}/p^r\mathbb{Z}$ via
`ZMod.pVal`: for a prime $p$, $r \ge 1$, $\eta \in \mathbb{N}$ with $\eta_0 = \min(r - 1, \eta)$,
if $p \ne 2$ or $r \le 2$, then
$a^{p^{\eta_0}} = 1 \iff r - \eta_0 \le \mathrm{pVal}_{p, r}(a - 1)$. -/
theorem pow_prime_pow_min_eq_one_iff_le_pVal_sub_one {p r η : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hpr : p ≠ 2 ∨ r ≤ 2) (a : ZMod (p ^ r)) :
    a ^ (p ^ min (r - 1) η) = 1 ↔ r - min (r - 1) η ≤ pVal p r (a - 1) := by
  by_cases hp2 : p = 2
  · have hr2 : r ≤ 2 := hpr.resolve_left (not_not.mpr hp2)
    subst hp2
    have hzero_iff : a ^ (2 ^ 0) = 1 ↔ r - 0 ≤ pVal 2 r (a - 1) := by
      rw [pow_zero, pow_one, Nat.sub_zero]
      exact ⟨fun h ↦ by rw [h, sub_self, pVal_zero],
        fun h ↦ sub_eq_zero.mp ((pVal_eq_r_iff hp).mp (le_antisymm (pVal_le hp _) h))⟩
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
    · have hη₀ : min (1 - 1) η = 0 := by omega
      simpa [hη₀] using hzero_iff
    · rcases (by omega : min (2 - 1) η = 0 ∨ min (2 - 1) η = 1) with h0 | h1
      · simpa [h0] using hzero_iff
      · rw [h1, show 2 ^ 1 = 2 from rfl, show 2 - 1 = 1 from rfl,
          ← pow_dvd_val_iff_le_pVal hp (by decide : 1 ≤ 2)]
        clear hzero_iff
        revert a; decide
  · exact pow_prime_pow_min_eq_one_iff_le_pVal_sub_one_odd hp hp2 hr a

/-- Full prime-power root-of-unity criterion in $\mathbb{Z}/p^r\mathbb{Z}$: if $p$ is prime,
$r \ge 1$, and $p \ne 2$ or $r \le 2$, then
$a^{p^\eta} = 1 \iff r - \min(r - 1, \eta) \le \mathrm{pVal}_{p, r}(a - 1)$. -/
theorem pow_prime_pow_eq_one_iff_le_pVal_sub_one {p r η : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hpr : p ≠ 2 ∨ r ≤ 2) (a : ZMod (p ^ r)) :
    a ^ (p ^ η) = 1 ↔ r - min (r - 1) η ≤ pVal p r (a - 1) :=
  (pow_prime_pow_eq_one_iff_min hp hr a).trans
    (pow_prime_pow_min_eq_one_iff_le_pVal_sub_one hp hr hpr a)

/-- Reduction-modulo-$p^{r - \eta_0}$ form of the $p^{\eta_0}$-th root-of-unity criterion. -/
theorem pow_prime_pow_min_eq_one_iff_cast_eq_one {p r η : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hpr : p ≠ 2 ∨ r ≤ 2) (a : ZMod (p ^ r)) :
    a ^ (p ^ min (r - 1) η) = 1 ↔ (a.cast : ZMod (p ^ (r - min (r - 1) η))) = 1 := by
  have hk : r - min (r - 1) η ≤ r := Nat.sub_le r _
  rw [pow_prime_pow_min_eq_one_iff_le_pVal_sub_one hp hr hpr,
    ← castHom_eq_zero_iff_le_pVal hp hk (a - 1), map_sub, map_one, sub_eq_zero, ZMod.castHom_apply]

/-- Reduction-modulo-$p^{r - \eta_0}$ form of the $p^\eta$-th root-of-unity criterion. -/
theorem pow_prime_pow_eq_one_iff_cast_eq_one {p r η : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hpr : p ≠ 2 ∨ r ≤ 2) (a : ZMod (p ^ r)) :
    a ^ (p ^ η) = 1 ↔ (a.cast : ZMod (p ^ (r - min (r - 1) η))) = 1 :=
  (pow_prime_pow_eq_one_iff_min hp hr a).trans
    (pow_prime_pow_min_eq_one_iff_cast_eq_one hp hr hpr a)

end ZMod

namespace Nat

/-! ### Prime-power divisibility of binomial coefficients and Spivey's identity -/

/-- General prime-power divisibility bound for binomial coefficients: if $p$ is prime, $1 \le w$,
$p^{t'} \mid w'$, and $p^{t + 1} \nmid w$, then $p^{t' - t} \mid \binom{w'}{w}$. -/
theorem pow_sub_dvd_choose {p w w' t t' : ℕ} (hp : p.Prime) (hw : 1 ≤ w)
    (ht' : p ^ t' ∣ w') (ht : ¬ p ^ (t + 1) ∣ w) :
    p ^ (t' - t) ∣ Nat.choose w' w := by
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos w' with rfl | hw'
  · rcases w with _ | w
    · omega
    · simp
  · rcases le_or_gt t' t with hle | hlt
    · rw [Nat.sub_eq_zero_of_le hle, pow_zero]
      exact one_dvd _
    · have hw_ne : w ≠ 0 := by omega
      have hvw_le : padicValNat p w ≤ t := by
        by_contra hgt
        push Not at hgt
        exact ht ((multiplicity_dvd_iff_le hw_ne).mpr (padicValNat_def ▸ hgt))
      have habs : w * Nat.choose w' w = w' * Nat.choose (w' - 1) (w - 1) := by
        have h := Nat.add_one_mul_choose_eq (w' - 1) (w - 1)
        rw [Nat.sub_add_cancel hw', Nat.sub_add_cancel hw] at h
        rw [mul_comm, ← h]
      have hfac : p ^ padicValNat p w * ordCompl[p] w = w := by
        rw [← ordProj_eq_pow_padicValNat hp, ordProj_mul_ordCompl_eq_self]
      have hdvd_prod : p ^ t' ∣ p ^ padicValNat p w * (ordCompl[p] w * Nat.choose w' w) := by
        rw [← mul_assoc, hfac, habs]
        exact dvd_mul_of_dvd_left ht' _
      have hsplit : p ^ t' = p ^ padicValNat p w * p ^ (t' - padicValNat p w) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hsplit] at hdvd_prod
      have hdvd_rem : p ^ (t' - padicValNat p w) ∣ ordCompl[p] w * Nat.choose w' w :=
        (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hdvd_prod
      have hcop : Nat.Coprime (p ^ (t' - padicValNat p w)) (ordCompl[p] w) :=
        (hp.coprime_iff_not_dvd.mpr (not_dvd_ordCompl hp hw_ne)).pow_left _
      have hdvd_ch : p ^ (t' - padicValNat p w) ∣ Nat.choose w' w :=
        hcop.dvd_of_dvd_mul_left hdvd_rem
      exact (pow_dvd_pow p (by omega)).trans hdvd_ch

/-- $p$-adic valuation lower bound for binomial coefficients: for prime $p$ and $1 \le w \le w'$,
$v_p(w') - v_p(w) \le v_p\bigl(\binom{w'}{w}\bigr)$. -/
theorem sub_padicValNat_le_padicValNat_choose {p w w' : ℕ} (hp : p.Prime) (hw : 1 ≤ w)
    (hww' : w ≤ w') :
    padicValNat p w' - padicValNat p w ≤ padicValNat p (Nat.choose w' w) := by
  have : Fact p.Prime := ⟨hp⟩
  have hch_ne : Nat.choose w' w ≠ 0 := (Nat.choose_pos hww').ne'
  have htarget : padicValNat p (Nat.choose w' w) = multiplicity p (Nat.choose w' w) :=
    padicValNat_def
  rw [htarget, ← multiplicity_dvd_iff_le hch_ne]
  refine pow_sub_dvd_choose hp hw (by rw [padicValNat_def]; exact pow_multiplicity_dvd p w') ?_
  intro hdvd
  have hle := (multiplicity_dvd_iff_le (by omega : w ≠ 0)).mp hdvd
  rw [← padicValNat_def] at hle
  omega

/-- Factorization form of the binomial-coefficient valuation bound: if $p$ is prime, $1 \le w$,
$w = p^t v$ with $p \nmid v$, and $w' = p^{t'} v'$, then $p^{t' - t} \mid \binom{w'}{w}$. -/
theorem pow_sub_dvd_choose_of_eq_pow_mul {p w w' t t' v v' : ℕ} (hp : p.Prime) (hw : 1 ≤ w)
    (hwt : w = p ^ t * v) (hw't : w' = p ^ t' * v') (hv : ¬ p ∣ v) :
    p ^ (t' - t) ∣ Nat.choose w' w := by
  refine pow_sub_dvd_choose hp hw ⟨v', hw't⟩ ?_
  intro hdvd
  rw [hwt, pow_succ] at hdvd
  exact hv ((mul_dvd_mul_iff_left (pow_ne_zero t hp.ne_zero)).mp hdvd)

/-- Spivey's weighted hockey-stick identity over any commutative ring $R$: for all
$h, l \in \mathbb{N}$,
$\sum_{j=0}^{h-1} j \binom{j}{l} = (h - 1)\binom{h}{l + 1} - \binom{h}{l + 2}$. -/
theorem sum_mul_choose_eq_ring {R : Type*} [CommRing R] (h l : ℕ) :
    ∑ j ∈ Finset.range h, (j : R) * (Nat.choose j l : R) =
      ((h : R) - 1) * (Nat.choose h (l + 1) : R) - (Nat.choose h (l + 2) : R) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ h l, Nat.choose_succ_succ h (l + 1)]
    push_cast
    ring

/-- Spivey's weighted hockey-stick identity in $\mathbb{Z}$: for all $h, l \in \mathbb{N}$,
$\sum_{j=0}^{h-1} j \binom{j}{l} = (h - 1)\binom{h}{l + 1} - \binom{h}{l + 2}$. -/
theorem sum_mul_choose_eq (h l : ℕ) :
    ∑ j ∈ Finset.range h, (j : ℤ) * (Nat.choose j l : ℤ) =
      ((h : ℤ) - 1) * (Nat.choose h (l + 1) : ℤ) - (Nat.choose h (l + 2) : ℤ) :=
  sum_mul_choose_eq_ring (R := ℤ) h l

end Nat

/-! ### Sharpness and concrete evaluation witnesses -/

namespace ZMod

/-- Dyadic sharpness witness for the root-of-unity criterion: at $p = 2$, $r = 3$, $\eta = 1$,
$3^2 = 1$ in $\mathbb{Z}/8\mathbb{Z}$, yet $\mathrm{pVal}_{2, 3}(3 - 1) = 1 < 2 = 3 - \min(2, 1)$
and $3 \not\equiv 1 \pmod 4$. -/
theorem exists_dyadic_pow_eq_one_and_not_le_pVal :
    (3 : ZMod (2 ^ 3)) ^ (2 ^ 1) = 1 ∧
      ¬ (3 - min (3 - 1) 1 ≤ pVal 2 3 ((3 : ZMod (2 ^ 3)) - 1)) ∧
      ((3 : ZMod (2 ^ 3)).cast : ZMod (2 ^ (3 - min (3 - 1) 1))) ≠ 1 := by
  refine ⟨by decide, ?_, by decide⟩
  have hle : ¬ (2 ^ 2 ∣ ((3 : ZMod (2 ^ 3)) - 1).val) := by decide
  intro h
  have h2 : 2 ≤ pVal 2 3 ((3 : ZMod (2 ^ 3)) - 1) := by simpa using h
  exact hle ((pow_dvd_val_iff_le_pVal Nat.prime_two (by decide : 2 ≤ 3)
    ((3 : ZMod (2 ^ 3)) - 1)).mpr h2)

/-- Dyadic sharpness witness for `ZMod.one_add_pow_mul_pow_eq_one_iff`: at $p = 2$, $r = 3$,
$m = 1$, $s = 1$, $(1 + 2^1 \cdot 1)^2 = 1$ in $\mathbb{Z}/8\mathbb{Z}$, yet $2^{3 - 1} \nmid 2$. -/
theorem dyadic_one_add_pow_mul_pow_eq_one_not_dvd :
    (1 + (2 : ZMod (2 ^ 3)) ^ 1 * 1) ^ 2 = 1 ∧ ¬ (2 ^ (3 - 1) ∣ 2) := by
  decide

/-- Concrete `ZMod.pVal` evaluation witness in $\mathbb{Z}/27\mathbb{Z}$:
$\mathrm{pVal}_{3, 3}(18) = 2$ and $\mathrm{pVal}_{3, 3}(0) = 3$. -/
theorem pVal_three_three_eighteen : pVal 3 3 18 = 2 ∧ pVal 3 3 0 = 3 := by
  refine ⟨?_, pVal_zero 3 3⟩
  let u : (ZMod (3 ^ 3))ˣ := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 (3 ^ 3))
  have h18 : (18 : ZMod (3 ^ 3)) = (3 : ZMod (3 ^ 3)) ^ 2 * (u : ZMod (3 ^ 3)) := by
    simp only [u, ZMod.coe_unitOfCoprime]
    decide
  rw [h18]
  exact pVal_pow_mul_unit Nat.prime_three (by decide : 2 ≤ 3) u

end ZMod

namespace AddCommGroup

/-- Rank-$3$ sharpness witness for `AddCommGroup.addEquiv_zmod_prime_pow_prod_of_rank_le_two`:
$(\mathbb{Z}/2\mathbb{Z})^3$ has cardinality $2^3$ and exponent $2^1$, yet is not isomorphic to
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$. -/
theorem isEmpty_fin_three_zmod_two_addEquiv_zmod_two_prod_zmod_four :
    Nat.card (Fin 3 → ZMod 2) = 2 ^ 3 ∧
      AddMonoid.exponent (Fin 3 → ZMod 2) = 2 ^ 1 ∧
      IsEmpty ((Fin 3 → ZMod 2) ≃+ ZMod (2 ^ 1) × ZMod (2 ^ (3 - 1))) := by
  have hcard : Nat.card (Fin 3 → ZMod 2) = 2 ^ 3 := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hexp : AddMonoid.exponent (Fin 3 → ZMod 2) = 2 ^ 1 := by
    refine exponent_eq_of_forall_nsmul_eq_zero_of_exists_addOrderOf_eq
      (fun f ↦ funext fun i ↦ ?_)
      ⟨fun _ ↦ 1, ?_⟩
    · change (2 ^ 1 : ℕ) • f i = 0
      generalize f i = x
      revert x
      decide
    · rw [show (2 ^ 1 : ℕ) = 2 from rfl, addOrderOf_eq_iff (by decide : 0 < 2)]
      refine ⟨funext fun _ ↦ by change (2 : ℕ) • (1 : ZMod 2) = 0; decide, fun m hm0 hm2 h ↦ ?_⟩
      have hm1 : m = 1 := by omega
      subst hm1
      have := congrFun h 0
      exact absurd this (by decide)
  refine ⟨hcard, hexp, ⟨fun e ↦ ?_⟩⟩
  have hexp_eq := AddMonoid.exponent_eq_of_addEquiv e
  rw [hexp] at hexp_eq
  have h4 : (2 : ℕ) • ((0 : ZMod (2 ^ 1)), (1 : ZMod (2 ^ (3 - 1)))) = 0 := by
    have := AddMonoid.exponent_nsmul_eq_zero (g := ((0 : ZMod (2 ^ 1)), (1 : ZMod (2 ^ (3 - 1)))))
    rwa [← hexp_eq, pow_one] at this
  have h4' : (2 : ℕ) • (1 : ZMod (2 ^ (3 - 1))) = 0 := congrArg Prod.snd h4
  exact absurd h4' (by decide)

end AddCommGroup
