/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Divisors

import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# The Divisor Lattice of a Natural Number

This module defines the finite distributive lattice `PaperLib.Order.DivisorLattice n` of positive
divisors of a natural number `n : ℕ`, ordered by divisibility, with join given by `Nat.lcm` and
meet given by `Nat.gcd`. For nonzero `n`, `PaperLib.Order.DivisorLattice n` is a bounded
distributive lattice with bottom element `1` and top element `n`.

## Main definitions

* `PaperLib.Order.DivisorLattice`: the subtype `{d : ℕ // d ∈ n.divisors}` of positive divisors
  of `n`.
* `PaperLib.Order.DivisorLattice.instPartialOrder`,
  `PaperLib.Order.DivisorLattice.instDistribLattice`,
  `PaperLib.Order.DivisorLattice.instBoundedOrder`: the finite bounded distributive lattice
  structure on `DivisorLattice n` (with join `Nat.lcm`, meet `Nat.gcd`, bottom `1`, and top `n`).
* `PaperLib.Order.DivisorLattice.orderIsoOfEq`: order isomorphism `DivisorLattice m ≃o
  DivisorLattice n` induced by `m = n`.
* `PaperLib.Order.DivisorLattice.primePowOrderIsoFin`: order isomorphism
  `DivisorLattice (p ^ α) ≃o Fin (α + 1)` for prime `p` and exponent `α`.
* `PaperLib.Order.DivisorLattice.twoOrderIsoFinTwo`: order isomorphism
  `DivisorLattice 2 ≃o Fin 2`.
* `PaperLib.Order.DivisorLattice.prodOrderIsoMul`: order isomorphism
  `DivisorLattice m × DivisorLattice k ≃o DivisorLattice (m * k)` for coprime positive `m` and `k`.

## Main results

* `PaperLib.Order.DivisorLattice.card_eq`: `Fintype.card (DivisorLattice n) = n.divisors.card`.
* `PaperLib.Order.DivisorLattice.isEmpty_zero`: `DivisorLattice 0` is empty.
* `PaperLib.Order.DivisorLattice.nontrivial_of_one_lt`: `DivisorLattice n` is nontrivial for
  `1 < n`.
* `PaperLib.Order.DivisorLattice.pow_primePowOrderIsoFin`: `p ^ (primePowOrderIsoFin hp α d) =
  d.1`.

All results are proved under standard Lean axioms.

## References

* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, doi:10.1017/cbo9780511809088.
* Garrett Birkhoff, *Lattice Theory*, American Mathematical Society Colloquium Publications,
  Vol. 25, 1940.
* Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, ISBN 978-1-107-60262-5.
* George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  doi:10.1007/978-3-0348-0018-1.
* Sachin Ballal, Tushar Halder, *On Posets of Classes of Subgroups with Same Set of Orders of
  Elements*, arXiv:2603.06179 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Order

/-- The type of positive divisors of a natural number `n`, represented as the subtype of elements
in `n.divisors`. For `n = 0`, this type is empty. -/
@[expose]
def DivisorLattice (n : ℕ) : Type :=
  {d : ℕ // d ∈ n.divisors}

/-- Definitional characterization of `DivisorLattice n`. -/
theorem divisorLattice_def (n : ℕ) : DivisorLattice n = {d : ℕ // d ∈ n.divisors} :=
  rfl

namespace DivisorLattice

/-- Decidable equality on `DivisorLattice n`, inherited from `ℕ`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (DivisorLattice n) :=
  inferInstanceAs (DecidableEq {d : ℕ // d ∈ n.divisors})

/-- Fintype instance on `DivisorLattice n`, inherited from the finite set `n.divisors`. -/
instance instFintype (n : ℕ) : Fintype (DivisorLattice n) :=
  inferInstanceAs (Fintype {d : ℕ // d ∈ n.divisors})

/-- Extensionality for elements of `DivisorLattice n`. -/
@[ext]
theorem ext {n : ℕ} {a b : DivisorLattice n} (h : a.val = b.val) : a = b :=
  Subtype.ext h

/-- The cardinality of `DivisorLattice n` equals the number of divisors of `n`. -/
@[simp]
theorem card_eq (n : ℕ) : Fintype.card (DivisorLattice n) = n.divisors.card :=
  Fintype.card_coe n.divisors

/-- Every element of `DivisorLattice n` divides `n`. -/
theorem dvd_self {n : ℕ} (a : DivisorLattice n) : a.val ∣ n :=
  (Nat.mem_divisors.mp a.property).1

/-- Every element of `DivisorLattice n` is strictly positive. -/
theorem pos {n : ℕ} (a : DivisorLattice n) : 0 < a.val :=
  Nat.pos_of_mem_divisors a.property

/-- Every element of `DivisorLattice n` is nonzero. -/
theorem ne_zero {n : ℕ} (a : DivisorLattice n) : a.val ≠ 0 :=
  a.pos.ne'

/-- Partial order on `DivisorLattice n` given by divisibility `a.1 ∣ b.1`. -/
instance instPartialOrder (n : ℕ) : PartialOrder (DivisorLattice n) where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl a.val
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ hab hba := Subtype.ext (Nat.dvd_antisymm hab hba)

/-- Definitional characterization of the partial order on `DivisorLattice n`. -/
theorem le_def {n : ℕ} {a b : DivisorLattice n} : a ≤ b ↔ a.val ∣ b.val :=
  Iff.rfl

/-- Simplification characterization of the partial order on `DivisorLattice n`. -/
@[simp, grind =]
theorem le_iff {n : ℕ} {a b : DivisorLattice n} : a ≤ b ↔ a.val ∣ b.val :=
  Iff.rfl

/-- Strict order characterization on `DivisorLattice n`. -/
theorem lt_iff {n : ℕ} {a b : DivisorLattice n} : a < b ↔ a.val ∣ b.val ∧ a.val ≠ b.val := by
  rw [lt_iff_le_and_ne, le_def, ne_eq, DivisorLattice.ext_iff]

/-- Decidability of the divisibility order on `DivisorLattice n`. -/
instance instDecidableLE (n : ℕ) :
    DecidableRel (· ≤ · : DivisorLattice n → DivisorLattice n → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a.val ∣ b.val))

/-- Decidability of the strict divisibility order on `DivisorLattice n`. -/
instance instDecidableLT (n : ℕ) :
    DecidableRel (· < · : DivisorLattice n → DivisorLattice n → Prop) :=
  decidableLTOfDecidableLE

/-- Distributive lattice structure on `DivisorLattice n`, with join `Nat.lcm` and meet `Nat.gcd`. -/
instance instDistribLattice (n : ℕ) : DistribLattice (DivisorLattice n) where
  sup a b :=
    ⟨Nat.lcm a.val b.val,
      Nat.mem_divisors.mpr ⟨Nat.lcm_dvd a.dvd_self b.dvd_self, (Nat.mem_divisors.mp a.property).2⟩⟩
  le_sup_left a b := Nat.dvd_lcm_left a.val b.val
  le_sup_right a b := Nat.dvd_lcm_right a.val b.val
  sup_le _ _ _ hac hbc := Nat.lcm_dvd hac hbc
  inf a b :=
    ⟨Nat.gcd a.val b.val,
      Nat.mem_divisors.mpr
        ⟨(Nat.gcd_dvd_left a.val b.val).trans a.dvd_self, (Nat.mem_divisors.mp a.property).2⟩⟩
  inf_le_left a b := Nat.gcd_dvd_left a.val b.val
  inf_le_right a b := Nat.gcd_dvd_right a.val b.val
  le_inf _ _ _ hca hcb := Nat.dvd_gcd hca hcb
  le_sup_inf a b c := by
    have ha : a.val ≠ 0 := a.ne_zero
    have hb : b.val ≠ 0 := b.ne_zero
    have hc : c.val ≠ 0 := c.ne_zero
    have h1 : Nat.gcd (Nat.lcm a.val b.val) (Nat.lcm a.val c.val) ≠ 0 :=
      Nat.gcd_ne_zero_left (Nat.lcm_ne_zero ha hb)
    have h2 : Nat.lcm a.val (Nat.gcd b.val c.val) ≠ 0 :=
      Nat.lcm_ne_zero ha (Nat.gcd_ne_zero_left hb)
    change Nat.gcd (Nat.lcm a.val b.val) (Nat.lcm a.val c.val) ∣ Nat.lcm a.val (Nat.gcd b.val c.val)
    rw [← Nat.factorization_le_iff_dvd h1 h2]
    intro p
    rw [Nat.factorization_gcd (Nat.lcm_ne_zero ha hb) (Nat.lcm_ne_zero ha hc),
      Nat.factorization_lcm ha hb, Nat.factorization_lcm ha hc,
      Nat.factorization_lcm ha (Nat.gcd_ne_zero_left hb), Nat.factorization_gcd hb hc]
    simp only [Finsupp.inf_apply, Finsupp.sup_apply]
    exact le_of_eq (sup_inf_left _ _ _).symm

/-- The underlying natural number of a join in `DivisorLattice n` is the least common multiple. -/
@[simp, grind =]
theorem sup_val {n : ℕ} (a b : DivisorLattice n) : (a ⊔ b).val = Nat.lcm a.val b.val :=
  rfl

/-- The underlying natural number of a meet in `DivisorLattice n` is the greatest common divisor. -/
@[simp, grind =]
theorem inf_val {n : ℕ} (a b : DivisorLattice n) : (a ⊓ b).val = Nat.gcd a.val b.val :=
  rfl

/-- Bounded order structure on `DivisorLattice n` for nonzero `n`, with `⊥ = 1` and `⊤ = n`. -/
instance instBoundedOrder (n : ℕ) [NeZero n] : BoundedOrder (DivisorLattice n) where
  bot := ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne n)⟩
  top := ⟨n, Nat.mem_divisors_self n (NeZero.ne n)⟩
  bot_le a := one_dvd a.val
  le_top a := a.dvd_self

/-- The underlying natural number of `⊥ : DivisorLattice n` is `1`. -/
@[simp]
theorem bot_val (n : ℕ) [NeZero n] : (⊥ : DivisorLattice n).val = 1 :=
  rfl

/-- The underlying natural number of `⊤ : DivisorLattice n` is `n`. -/
@[simp]
theorem top_val (n : ℕ) [NeZero n] : (⊤ : DivisorLattice n).val = n :=
  rfl

/-- Order isomorphism transporting `DivisorLattice m` to `DivisorLattice n` along `m = n`. -/
def orderIsoOfEq {m n : ℕ} (h : m = n) : DivisorLattice m ≃o DivisorLattice n where
  toFun d := ⟨d.val, h ▸ d.property⟩
  invFun d := ⟨d.val, h.symm ▸ d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- `orderIsoOfEq` preserves the underlying divisor value. -/
@[simp, grind =]
theorem val_orderIsoOfEq {m n : ℕ} (h : m = n) (d : DivisorLattice m) :
    (orderIsoOfEq h d).val = d.val := by
  rfl

/-- The inverse of `orderIsoOfEq` preserves the underlying divisor value. -/
@[simp, grind =]
theorem val_orderIsoOfEq_symm {m n : ℕ} (h : m = n) (d : DivisorLattice n) :
    ((orderIsoOfEq h).symm d).val = d.val := by
  rfl

private theorem eq_pow_factorization_of_dvd_prime_pow {p α d : ℕ} (hp : p.Prime)
    (hd : d ∣ p ^ α) : d = p ^ (d.factorization p) ∧ d.factorization p ≤ α := by
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hfac : (p ^ k).factorization p = k := by
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  exact ⟨by rw [hfac], by rw [hfac]; exact hk⟩

/-- For a prime `p` and exponent `α`, the divisor lattice of `p ^ α` is order-isomorphic to the
chain `Fin (α + 1)` via `d ↦ d.factorization p` and `k ↦ p ^ k`. -/
noncomputable def primePowOrderIsoFin {p : ℕ} (hp : p.Prime) (α : ℕ) :
    DivisorLattice (p ^ α) ≃o Fin (α + 1) where
  toFun d :=
    ⟨d.val.factorization p,
      Nat.lt_succ_of_le (eq_pow_factorization_of_dvd_prime_pow hp d.dvd_self).2⟩
  invFun k :=
    ⟨p ^ (k : ℕ),
      Nat.mem_divisors.mpr
        ⟨Nat.pow_dvd_pow p (Nat.lt_succ_iff.mp k.isLt), pow_ne_zero α hp.ne_zero⟩⟩
  left_inv d := by
    apply Subtype.ext
    exact (eq_pow_factorization_of_dvd_prime_pow hp d.dvd_self).1.symm
  right_inv k := by
    apply Fin.ext
    change (p ^ (k : ℕ)).factorization p = (k : ℕ)
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  map_rel_iff' := by
    intro a b
    have ha := (eq_pow_factorization_of_dvd_prime_pow hp a.dvd_self).1
    have hb := (eq_pow_factorization_of_dvd_prime_pow hp b.dvd_self).1
    change a.val.factorization p ≤ b.val.factorization p ↔ a.val ∣ b.val
    conv_rhs => rw [ha, hb]
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).symm

/-- Applying `primePowOrderIsoFin` returns the `p`-adic valuation `d.1.factorization p`. -/
@[simp, grind =]
theorem val_primePowOrderIsoFin_apply {p : ℕ} (hp : p.Prime) (α : ℕ)
    (d : DivisorLattice (p ^ α)) :
    (primePowOrderIsoFin hp α d : ℕ) = d.val.factorization p := by
  rfl

/-- Applying the inverse of `primePowOrderIsoFin` returns the prime power `p ^ k`. -/
@[simp, grind =]
theorem val_primePowOrderIsoFin_symm_apply {p : ℕ} (hp : p.Prime) (α : ℕ) (k : Fin (α + 1)) :
    ((primePowOrderIsoFin hp α).symm k).val = p ^ (k : ℕ) := by
  rfl

/-- Every divisor `d` of `p ^ α` equals `p ^ (primePowOrderIsoFin hp α d)`. -/
theorem pow_primePowOrderIsoFin {p : ℕ} (hp : p.Prime) (α : ℕ) (d : DivisorLattice (p ^ α)) :
    p ^ (primePowOrderIsoFin hp α d : ℕ) = d.val :=
  (eq_pow_factorization_of_dvd_prime_pow hp d.dvd_self).1.symm

/-- Order isomorphism between the divisor lattice of `2` and the two-element chain `Fin 2`. -/
noncomputable def twoOrderIsoFinTwo : DivisorLattice 2 ≃o Fin 2 :=
  (orderIsoOfEq (pow_one 2).symm).trans (primePowOrderIsoFin Nat.prime_two 1)

/-- The inverse of `twoOrderIsoFinTwo` maps `0 : Fin 2` to the divisor `1`. -/
@[simp]
theorem val_twoOrderIsoFinTwo_symm_zero : (twoOrderIsoFinTwo.symm 0).val = 1 := by
  simp only [twoOrderIsoFinTwo, OrderIso.symm_trans_apply, val_orderIsoOfEq_symm]
  rw [val_primePowOrderIsoFin_symm_apply]
  rfl

/-- The inverse of `twoOrderIsoFinTwo` maps `1 : Fin 2` to the divisor `2`. -/
@[simp]
theorem val_twoOrderIsoFinTwo_symm_one : (twoOrderIsoFinTwo.symm 1).val = 2 := by
  simp only [twoOrderIsoFinTwo, OrderIso.symm_trans_apply, val_orderIsoOfEq_symm]
  rw [val_primePowOrderIsoFin_symm_apply]
  rfl

private theorem gcd_mul_gcd_eq_of_dvd_mul {m k d : ℕ} (hcop : Nat.Coprime m k)
    (hd : d ∣ m * k) : Nat.gcd d m * Nat.gcd d k = d := by
  have hcop_g : Nat.Coprime (Nat.gcd d m) (Nat.gcd d k) :=
    hcop.coprime_dvd_left (Nat.gcd_dvd_right d m) |>.coprime_dvd_right (Nat.gcd_dvd_right d k)
  apply Nat.dvd_antisymm
  · exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d k)
  · have h1 : d ∣ Nat.gcd d m * k := by
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (dvd_mul_right d k) hd
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left d (Nat.gcd d m)) h1

/-- For coprime positive natural numbers `m` and `k`, the product of their divisor lattices is
order-isomorphic to `DivisorLattice (m * k)` via `(a, b) ↦ a * b`. -/
def prodOrderIsoMul {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hcop : Nat.Coprime m k) :
    DivisorLattice m × DivisorLattice k ≃o DivisorLattice (m * k) where
  toFun p :=
    ⟨p.1.val * p.2.val,
      Nat.mem_divisors.mpr ⟨mul_dvd_mul p.1.dvd_self p.2.dvd_self, mul_ne_zero hm.ne' hk.ne'⟩⟩
  invFun d :=
    (⟨Nat.gcd d.val m, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d.val m, hm.ne'⟩⟩,
     ⟨Nat.gcd d.val k, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d.val k, hk.ne'⟩⟩)
  left_inv p := by
    apply Prod.ext <;> apply Subtype.ext
    · have hbm : Nat.Coprime p.2.val m := hcop.symm.coprime_dvd_left p.2.dvd_self
      change Nat.gcd (p.1.val * p.2.val) m = p.1.val
      rw [hbm.gcd_mul_right_cancel p.1.val, Nat.gcd_eq_left p.1.dvd_self]
    · have hak : Nat.Coprime p.1.val k := hcop.coprime_dvd_left p.1.dvd_self
      change Nat.gcd (p.1.val * p.2.val) k = p.2.val
      rw [hak.gcd_mul_left_cancel p.2.val, Nat.gcd_eq_left p.2.dvd_self]
  right_inv d := by
    apply Subtype.ext
    exact gcd_mul_gcd_eq_of_dvd_mul hcop d.dvd_self
  map_rel_iff' := by
    intro p q
    change p.1.val * p.2.val ∣ q.1.val * q.2.val ↔ p.1.val ∣ q.1.val ∧ p.2.val ∣ q.2.val
    constructor
    · intro h
      have hcop1 : Nat.Coprime p.1.val q.2.val :=
        (hcop.coprime_dvd_left p.1.dvd_self).coprime_dvd_right q.2.dvd_self
      have hcop2 : Nat.Coprime p.2.val q.1.val :=
        (hcop.symm.coprime_dvd_left p.2.dvd_self).coprime_dvd_right q.1.dvd_self
      exact ⟨hcop1.dvd_of_dvd_mul_right ((dvd_mul_right p.1.val p.2.val).trans h),
        hcop2.dvd_of_dvd_mul_left ((dvd_mul_left p.2.val p.1.val).trans h)⟩
    · rintro ⟨h1, h2⟩
      exact mul_dvd_mul h1 h2

/-- Applying `prodOrderIsoMul` multiplies the underlying divisor values. -/
@[simp, grind =]
theorem val_prodOrderIsoMul_apply {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hcop : Nat.Coprime m k)
    (p : DivisorLattice m × DivisorLattice k) :
    (prodOrderIsoMul hm hk hcop p).val = p.1.val * p.2.val := by
  rfl

/-- The first component of the inverse of `prodOrderIsoMul` is `Nat.gcd d.1 m`. -/
@[simp, grind =]
theorem val_prodOrderIsoMul_symm_fst {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hcop : Nat.Coprime m k)
    (d : DivisorLattice (m * k)) :
    ((prodOrderIsoMul hm hk hcop).symm d).1.val = Nat.gcd d.val m := by
  rfl

/-- The second component of the inverse of `prodOrderIsoMul` is `Nat.gcd d.1 k`. -/
@[simp, grind =]
theorem val_prodOrderIsoMul_symm_snd {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hcop : Nat.Coprime m k)
    (d : DivisorLattice (m * k)) :
    ((prodOrderIsoMul hm hk hcop).symm d).2.val = Nat.gcd d.val k := by
  rfl

/-- `DivisorLattice 0` is empty since `0` has no positive divisors in `Nat.divisors`. -/
theorem isEmpty_zero : IsEmpty (DivisorLattice 0) :=
  ⟨fun d ↦ by simpa using d.property⟩

/-- For any `n > 1`, `DivisorLattice n` is nontrivial (since `1 ≠ n` both divide `n`). -/
theorem nontrivial_of_one_lt {n : ℕ} (hn : 1 < n) : Nontrivial (DivisorLattice n) := by
  have : NeZero n := ⟨(Nat.zero_lt_one.trans hn).ne'⟩
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hval : (⊥ : DivisorLattice n).val = (⊤ : DivisorLattice n).val := congrArg Subtype.val h
  simp only [bot_val, top_val] at hval
  exact Nat.ne_of_lt hn hval

/-- Benchmark computation: `DivisorLattice 6` has cardinality `4` (divisors `1, 2, 3, 6`). -/
theorem card_six : Fintype.card (DivisorLattice 6) = 4 := by
  rw [card_eq]
  decide

/-- Benchmark computation: `DivisorLattice 12` has cardinality `6`
(divisors `1, 2, 3, 4, 6, 12`). -/
theorem card_twelve : Fintype.card (DivisorLattice 12) = 6 := by
  rw [card_eq]
  decide

/-- There exists a nonzero natural number `n` whose divisor lattice is a nontrivial finite
bounded distributive lattice of cardinality `6`. -/
theorem exists_nontrivial_distribLattice :
    ∃ (n : ℕ) (_ : NeZero n),
      Nontrivial (DivisorLattice n) ∧ Fintype.card (DivisorLattice n) = 6 :=
  ⟨12, inferInstance, nontrivial_of_one_lt (by decide), card_twelve⟩

end DivisorLattice

end PaperLib.Order
