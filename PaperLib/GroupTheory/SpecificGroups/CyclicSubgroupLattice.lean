module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Order.Hom.Basic

import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Subgroup Lattice Isomorphisms of Finite Cyclic Groups

This module develops the divisor classification and explicit order-isomorphism models for the
subgroup lattice `Subgroup G` of a finite cyclic group `G`:

1. **Divisor classification and lattice operations**: for every divisor `d ∣ Nat.card G` of a
   finite cyclic group `G`, there exists a unique subgroup `IsCyclic.subgroupOfDvdNatCard hd`
   of cardinality `d`. Subgroup inclusion corresponds to divisibility of cardinalities, meet
   and join have cardinalities given by `Nat.gcd` and `Nat.lcm`, and
   `IsCyclic.subgroupRelIsoDivisors` identifies `(Subgroup G, ≤)` with
   `({d : ℕ // d ∣ Nat.card G}, · ∣ ·)`.
2. **Prime-power cyclic groups**: when `Nat.card G = p ^ n` for a prime `p` and any `n : ℕ`
   (including `n = 0`), `IsCyclic.subgroupOrderIsoFin` gives the canonical order isomorphism
   `Subgroup G ≃o Fin (n + 1)` sending the unique subgroup of order `p ^ i` to `i`.
3. **Biprimary cyclic groups**: when `Nat.card G = p ^ r * q ^ s` for distinct primes `p ≠ q`
   and any `r, s : ℕ` (including `r = 0` or `s = 0`), `IsCyclic.subgroupOrderIsoFinProd` gives
   the canonical order isomorphism `Subgroup G ≃o Fin (r + 1) × Fin (s + 1)` with the product
   lattice structure, sending the unique subgroup of order `p ^ i * q ^ j` to `(i, j)`.
4. **Concrete witnesses and sharpness**: explicit evaluation on `Multiplicative (ZMod 12)` of
   order `2 ^ 2 * 3 ^ 1`, on `Multiplicative (ZMod 4)` of degenerate biprimary order
   `2 ^ 2 * 3 ^ 0`, and a counterexample on `Multiplicative (ZMod 2 × ZMod 2)` showing that
   uniqueness of subgroups of a given order fails without `IsCyclic`.

All proofs proceed under standard Lean axioms.

## Main declarations

* `IsCyclic.existsUnique_subgroup_of_dvd_natCard`, `IsCyclic.subgroupOfDvdNatCard`,
  `IsCyclic.subgroup_le_iff_natCard_dvd`, `IsCyclic.natCard_inf_eq_gcd`,
  `IsCyclic.natCard_sup_eq_lcm`, `IsCyclic.subgroupRelIsoDivisors`: divisor classification and
  lattice structure of `Subgroup G`.
* `IsCyclic.subgroupOrderIsoFin`, `IsCyclic.natCard_subgroup_of_prime_pow`: prime-power order
  isomorphism `Subgroup G ≃o Fin (n + 1)`.
* `IsCyclic.subgroupOrderIsoFinProd`, `IsCyclic.subgroupOrderIsoFinProd_snd_eq_zero_iff`,
  `IsCyclic.subgroupOrderIsoFinProd_fst_eq_zero_iff`,
  `IsCyclic.natCard_subgroup_of_prime_pow_mul`: biprimary order isomorphism
  `Subgroup G ≃o Fin (r + 1) × Fin (s + 1)`.
* `IsCyclic.subgroupOrderIsoFinProdZModTwelve`, `IsCyclic.natCard_subgroup_zmod_twelve`,
  `IsCyclic.natCard_subgroup_zmod_four_biprimary`,
  `IsCyclic.not_existsUnique_subgroup_card_two_kleinFour`: concrete witnesses and sharpness.

## Source correspondence

* D. S. Dummit and R. M. Foote, *Abstract Algebra*, 3rd ed., Wiley (2004), Section 2.3,
  Theorem 7.
* J. J. Rotman, *An Introduction to the Theory of Groups*, 4th ed., Graduate Texts in
  Mathematics **148**, Springer (1995), Theorem 2.20.

## References

* Kristen Mazur, Angelica M. Osorno, Constanze Roitzheim, Rekha Santhanam, Danika Van Niel, et
  al., *Uniquely compatible transfer systems for cyclic groups of order $p^rq^s$*,
  arXiv:2401.13523 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace IsCyclic

/-! ### 1. Divisor Classification and Subgroup Lattice of Finite Cyclic Groups -/

section FiniteCyclic

variable {G : Type*} [Group G] [IsCyclic G] [Finite G]

/-- In a finite cyclic group `G`, for every divisor `d` of `Nat.card G` there exists a unique
subgroup of cardinality `d`. -/
theorem existsUnique_subgroup_of_dvd_natCard {d : ℕ} (hd : d ∣ Nat.card G) :
    ∃! H : Subgroup G, Nat.card H = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hdg : d ∣ orderOf g := hg ▸ hd
  refine ⟨Subgroup.zpowers (g ^ (orderOf g / d)), ?_, ?_⟩
  · exact (Nat.card_zpowers _).trans (orderOf_pow_orderOf_div (orderOf_pos g).ne' hdg)
  · intro H hH
    exact subgroup_eq_iff_card_eq.mpr
      (hH.trans ((Nat.card_zpowers _).trans (orderOf_pow_orderOf_div (orderOf_pos g).ne' hdg)).symm)

/-- The unique subgroup of a finite cyclic group `G` having cardinality `d`, for a divisor
`d ∣ Nat.card G`. -/
noncomputable def subgroupOfDvdNatCard {d : ℕ} (hd : d ∣ Nat.card G) : Subgroup G :=
  (existsUnique_subgroup_of_dvd_natCard hd).choose

/-- The canonical subgroup `subgroupOfDvdNatCard hd` has cardinality `d`. -/
@[simp] theorem natCard_subgroupOfDvdNatCard {d : ℕ} (hd : d ∣ Nat.card G) :
    Nat.card ↥(subgroupOfDvdNatCard hd) = d :=
  (existsUnique_subgroup_of_dvd_natCard hd).choose_spec.1

/-- A subgroup of a finite cyclic group equals `subgroupOfDvdNatCard hd` if and only if its
cardinality is `d`. -/
theorem eq_subgroupOfDvdNatCard_iff {d : ℕ} (hd : d ∣ Nat.card G) {H : Subgroup G} :
    H = subgroupOfDvdNatCard hd ↔ Nat.card H = d := by
  rw [subgroup_eq_iff_card_eq, natCard_subgroupOfDvdNatCard]

/-- The unique subgroup of cardinality `1` in a finite cyclic group is `⊥`. -/
@[simp] theorem subgroupOfDvdNatCard_one :
    subgroupOfDvdNatCard (one_dvd (Nat.card G)) = (⊥ : Subgroup G) :=
  ((eq_subgroupOfDvdNatCard_iff (one_dvd (Nat.card G))).mpr Subgroup.card_bot).symm

/-- The unique subgroup of cardinality `Nat.card G` in a finite cyclic group is `⊤`. -/
@[simp] theorem subgroupOfDvdNatCard_self :
    subgroupOfDvdNatCard (dvd_refl (Nat.card G)) = (⊤ : Subgroup G) :=
  ((eq_subgroupOfDvdNatCard_iff (dvd_refl (Nat.card G))).mpr Subgroup.card_top).symm

/-- In a finite cyclic group, `K ≤ H` if and only if `Nat.card K ∣ Nat.card H`. -/
theorem subgroup_le_iff_natCard_dvd {K H : Subgroup G} : K ≤ H ↔ Nat.card K ∣ Nat.card H :=
  subgroup_le_iff_card_dvd

/-- Inclusion between `subgroupOfDvdNatCard` subgroups corresponds to divisibility of orders. -/
@[simp] theorem subgroupOfDvdNatCard_le_iff {d₁ d₂ : ℕ} (hd₁ : d₁ ∣ Nat.card G)
    (hd₂ : d₂ ∣ Nat.card G) : subgroupOfDvdNatCard hd₁ ≤ subgroupOfDvdNatCard hd₂ ↔ d₁ ∣ d₂ := by
  rw [subgroup_le_iff_natCard_dvd, natCard_subgroupOfDvdNatCard, natCard_subgroupOfDvdNatCard]

/-- In a finite cyclic group, the cardinality of the intersection `K ⊓ H` is the greatest common
divisor of `Nat.card K` and `Nat.card H`. -/
theorem natCard_inf_eq_gcd (K H : Subgroup G) :
    Nat.card ↥(K ⊓ H) = Nat.gcd (Nat.card K) (Nat.card H) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)
  · have hd : Nat.gcd (Nat.card K) (Nat.card H) ∣ Nat.card G :=
      (Nat.gcd_dvd_left _ _).trans K.card_subgroup_dvd_card
    have hK : subgroupOfDvdNatCard hd ≤ K := by
      rw [subgroup_le_iff_natCard_dvd, natCard_subgroupOfDvdNatCard]; exact Nat.gcd_dvd_left _ _
    have hH : subgroupOfDvdNatCard hd ≤ H := by
      rw [subgroup_le_iff_natCard_dvd, natCard_subgroupOfDvdNatCard]; exact Nat.gcd_dvd_right _ _
    simpa [natCard_subgroupOfDvdNatCard] using Subgroup.card_dvd_of_le (le_inf hK hH)

/-- In a finite cyclic group, the cardinality of `{ x : G // x ∈ K ∧ x ∈ H }` is the greatest
common divisor of `Nat.card K` and `Nat.card H`. -/
theorem natCard_subtype_mem_and_eq_gcd (K H : Subgroup G) :
    Nat.card { x : G // x ∈ K ∧ x ∈ H } = Nat.gcd (Nat.card K) (Nat.card H) :=
  natCard_inf_eq_gcd K H

/-- In a finite cyclic group, the cardinality of the join `K ⊔ H` is the least common multiple
of `Nat.card K` and `Nat.card H`. -/
theorem natCard_sup_eq_lcm (K H : Subgroup G) :
    Nat.card ↥(K ⊔ H) = Nat.lcm (Nat.card K) (Nat.card H) := by
  apply Nat.dvd_antisymm
  · have hd : Nat.lcm (Nat.card K) (Nat.card H) ∣ Nat.card G :=
      Nat.lcm_dvd K.card_subgroup_dvd_card H.card_subgroup_dvd_card
    have hK : K ≤ subgroupOfDvdNatCard hd := by
      rw [subgroup_le_iff_natCard_dvd, natCard_subgroupOfDvdNatCard]; exact Nat.dvd_lcm_left _ _
    have hH : H ≤ subgroupOfDvdNatCard hd := by
      rw [subgroup_le_iff_natCard_dvd, natCard_subgroupOfDvdNatCard]; exact Nat.dvd_lcm_right _ _
    simpa [natCard_subgroupOfDvdNatCard] using Subgroup.card_dvd_of_le (sup_le hK hH)
  · exact Nat.lcm_dvd (Subgroup.card_dvd_of_le le_sup_left) (Subgroup.card_dvd_of_le le_sup_right)

end FiniteCyclic

/-- Relation isomorphism between the subgroup lattice `(Subgroup G, ≤)` of a finite cyclic group
and the divisibility poset `({d : ℕ // d ∣ Nat.card G}, · ∣ ·)`. -/
noncomputable def subgroupRelIsoDivisors (G : Type*) [Group G] [IsCyclic G] [Finite G] :
    ((· ≤ ·) : Subgroup G → Subgroup G → Prop) ≃r
      (fun a b : {d : ℕ // d ∣ Nat.card G} ↦ a.val ∣ b.val) where
  toFun H := ⟨Nat.card H, H.card_subgroup_dvd_card⟩
  invFun d := subgroupOfDvdNatCard d.property
  left_inv H := ((eq_subgroupOfDvdNatCard_iff H.card_subgroup_dvd_card).mpr rfl).symm
  right_inv d := Subtype.ext (natCard_subgroupOfDvdNatCard d.property)
  map_rel_iff' := subgroup_le_iff_natCard_dvd.symm

/-- Evaluating `subgroupRelIsoDivisors G` on a subgroup `H` yields `Nat.card H`. -/
@[simp] theorem subgroupRelIsoDivisors_apply_coe {G : Type*} [Group G] [IsCyclic G] [Finite G]
    (H : Subgroup G) : (subgroupRelIsoDivisors G H).val = Nat.card H := by rfl

/-- Evaluating `(subgroupRelIsoDivisors G).symm` on a divisor `d` yields
`subgroupOfDvdNatCard d.2`. -/
@[simp] theorem subgroupRelIsoDivisors_symm_apply {G : Type*} [Group G] [IsCyclic G] [Finite G]
    (d : {d : ℕ // d ∣ Nat.card G}) :
    (subgroupRelIsoDivisors G).symm d = subgroupOfDvdNatCard d.property := by rfl

/-! ### 2. Prime-Power Cyclic Groups -/

section PrimePower

private lemma finite_of_natCard_eq_prime_pow {α : Type*} {p n : ℕ} (hp : p.Prime)
    (hα : Nat.card α = p ^ n) : Finite α :=
  Nat.finite_of_card_ne_zero (by rw [hα]; exact (pow_pos hp.pos n).ne')

private lemma prime_pow_dvd_iff {p i j : ℕ} (hp : p.Prime) : p ^ i ∣ p ^ j ↔ i ≤ j :=
  pow_dvd_pow_iff hp.ne_zero hp.not_isUnit

variable {G : Type*} [Group G] [IsCyclic G] {p n : ℕ}

private noncomputable def finToSubgroupPrimePow (hp : p.Prime) (hG : Nat.card G = p ^ n)
    (i : Fin (n + 1)) : Subgroup G :=
  have : Finite G := finite_of_natCard_eq_prime_pow hp hG
  subgroupOfDvdNatCard (hG.symm ▸ pow_dvd_pow p (Nat.lt_succ_iff.mp i.isLt))

private lemma finToSubgroupPrimePow_le_iff (hp : p.Prime) (hG : Nat.card G = p ^ n)
    {i j : Fin (n + 1)} :
    finToSubgroupPrimePow hp hG i ≤ finToSubgroupPrimePow hp hG j ↔ i ≤ j := by
  have : Finite G := finite_of_natCard_eq_prime_pow hp hG
  rw [finToSubgroupPrimePow, finToSubgroupPrimePow, subgroupOfDvdNatCard_le_iff,
    prime_pow_dvd_iff hp, Fin.le_iff_val_le_val]

private lemma finToSubgroupPrimePow_bijective (hp : p.Prime) (hG : Nat.card G = p ^ n) :
    Function.Bijective (finToSubgroupPrimePow hp hG) := by
  have : Finite G := finite_of_natCard_eq_prime_pow hp hG
  refine ⟨fun i j hij ↦ le_antisymm ((finToSubgroupPrimePow_le_iff hp hG).mp hij.le)
    ((finToSubgroupPrimePow_le_iff hp hG).mp hij.ge), fun H ↦ ?_⟩
  obtain ⟨k, hk, hcard⟩ := (Nat.dvd_prime_pow hp).mp (hG ▸ H.card_subgroup_dvd_card)
  refine ⟨⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
  rw [finToSubgroupPrimePow]
  exact ((eq_subgroupOfDvdNatCard_iff _).mpr hcard).symm

/-- Canonical order isomorphism `Subgroup G ≃o Fin (n + 1)` for a cyclic group `G` of prime-power
cardinality `Nat.card G = p ^ n` (valid for all `n : ℕ`, including `n = 0`). -/
noncomputable def subgroupOrderIsoFin (hp : p.Prime) (hG : Nat.card G = p ^ n) :
    Subgroup G ≃o Fin (n + 1) :=
  let e : Fin (n + 1) ≃ Subgroup G :=
    Equiv.ofBijective (finToSubgroupPrimePow hp hG) (finToSubgroupPrimePow_bijective hp hG)
  { e.symm with
    map_rel_iff' := by
      intro K H
      rw [← finToSubgroupPrimePow_le_iff hp hG]
      change e (e.symm K) ≤ e (e.symm H) ↔ K ≤ H
      rw [e.apply_symm_apply, e.apply_symm_apply] }

/-- Under `(subgroupOrderIsoFin hp hG).symm`, index `i : Fin (n + 1)` corresponds to the unique
subgroup of cardinality `p ^ (i : ℕ)`. -/
@[simp]
theorem natCard_subgroupOrderIsoFin_symm (hp : p.Prime) (hG : Nat.card G = p ^ n)
    (i : Fin (n + 1)) : Nat.card ↥((subgroupOrderIsoFin hp hG).symm i) = p ^ (i : ℕ) := by
  have : Finite G := finite_of_natCard_eq_prime_pow hp hG
  change Nat.card ↥(finToSubgroupPrimePow hp hG i) = p ^ (i : ℕ)
  rw [finToSubgroupPrimePow]
  exact natCard_subgroupOfDvdNatCard _

/-- For every subgroup `H` of a cyclic group of order `p ^ n`, raising `p` to
`subgroupOrderIsoFin hp hG H` recovers `Nat.card H`. -/
@[simp]
theorem pow_subgroupOrderIsoFin (hp : p.Prime) (hG : Nat.card G = p ^ n) (H : Subgroup G) :
    p ^ (subgroupOrderIsoFin hp hG H : ℕ) = Nat.card H := by
  conv_rhs => rw [← (subgroupOrderIsoFin hp hG).symm_apply_apply H]
  exact (natCard_subgroupOrderIsoFin_symm hp hG _).symm

/-- Characterization of `subgroupOrderIsoFin hp hG H = i` by subgroup cardinality `p ^ (i : ℕ)`. -/
@[simp]
theorem subgroupOrderIsoFin_apply_eq_iff (hp : p.Prime) (hG : Nat.card G = p ^ n)
    {H : Subgroup G} {i : Fin (n + 1)} :
    subgroupOrderIsoFin hp hG H = i ↔ Nat.card H = p ^ (i : ℕ) := by
  have : Finite G := finite_of_natCard_eq_prime_pow hp hG
  rw [← OrderIso.eq_symm_apply, subgroup_eq_iff_card_eq, natCard_subgroupOrderIsoFin_symm]

/-- `subgroupOrderIsoFin` maps `⊥` to `0`. -/
theorem subgroupOrderIsoFin_bot (hp : p.Prime) (hG : Nat.card G = p ^ n) :
    subgroupOrderIsoFin hp hG ⊥ = 0 := (subgroupOrderIsoFin hp hG).map_bot

/-- `subgroupOrderIsoFin` maps `⊤` to `Fin.last n`. -/
theorem subgroupOrderIsoFin_top (hp : p.Prime) (hG : Nat.card G = p ^ n) :
    subgroupOrderIsoFin hp hG ⊤ = Fin.last n := (subgroupOrderIsoFin hp hG).map_top

/-- `(subgroupOrderIsoFin hp hG).symm` maps `0` to `⊥`. -/
@[simp]
theorem subgroupOrderIsoFin_symm_zero (hp : p.Prime) (hG : Nat.card G = p ^ n) :
    (subgroupOrderIsoFin hp hG).symm 0 = ⊥ := (subgroupOrderIsoFin hp hG).symm.map_bot

/-- `(subgroupOrderIsoFin hp hG).symm` maps `Fin.last n` to `⊤`. -/
@[simp]
theorem subgroupOrderIsoFin_symm_last (hp : p.Prime) (hG : Nat.card G = p ^ n) :
    (subgroupOrderIsoFin hp hG).symm (Fin.last n) = ⊤ := (subgroupOrderIsoFin hp hG).symm.map_top

/-- `subgroupOrderIsoFin` carries subgroup intersection to `min`. -/
theorem subgroupOrderIsoFin_inf (hp : p.Prime) (hG : Nat.card G = p ^ n) (K H : Subgroup G) :
    subgroupOrderIsoFin hp hG (K ⊓ H) =
      min (subgroupOrderIsoFin hp hG K) (subgroupOrderIsoFin hp hG H) :=
  (subgroupOrderIsoFin hp hG).map_inf K H

/-- `subgroupOrderIsoFin` carries subgroup join to `max`. -/
theorem subgroupOrderIsoFin_sup (hp : p.Prime) (hG : Nat.card G = p ^ n) (K H : Subgroup G) :
    subgroupOrderIsoFin hp hG (K ⊔ H) =
      max (subgroupOrderIsoFin hp hG K) (subgroupOrderIsoFin hp hG H) :=
  (subgroupOrderIsoFin hp hG).map_sup K H

/-- A cyclic group of prime-power cardinality `p ^ n` has exactly `n + 1` subgroups. -/
theorem natCard_subgroup_of_prime_pow (hp : p.Prime) (hG : Nat.card G = p ^ n) :
    Nat.card (Subgroup G) = n + 1 := by
  simpa using Nat.card_congr (subgroupOrderIsoFin hp hG).toEquiv

end PrimePower

/-! ### 3. Biprimary Cyclic Groups of Order `p ^ r * q ^ s` -/

section Biprimary

private lemma finite_of_natCard_eq_prime_pow_mul {α : Type*} {p q r s : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hα : Nat.card α = p ^ r * q ^ s) : Finite α :=
  Nat.finite_of_card_ne_zero
    (by rw [hα]; exact (mul_pos (pow_pos hp.pos r) (pow_pos hq.pos s)).ne')

private lemma prime_pow_mul_dvd_iff {p q i₁ i₂ j₁ j₂ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : p ^ i₁ * q ^ j₁ ∣ p ^ i₂ * q ^ j₂ ↔ i₁ ≤ i₂ ∧ j₁ ≤ j₂ := by
  refine ⟨fun hdvd ↦ ?_, fun ⟨hi, hj⟩ ↦ mul_dvd_mul (pow_dvd_pow p hi) (pow_dvd_pow q hj)⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hp_dvd : p ^ i₁ ∣ p ^ i₂ :=
    (hcop.pow i₁ j₂).dvd_of_dvd_mul_right ((dvd_mul_right (p ^ i₁) (q ^ j₁)).trans hdvd)
  have hq_dvd : q ^ j₁ ∣ q ^ j₂ :=
    (hcop.symm.pow j₁ i₂).dvd_of_dvd_mul_left ((dvd_mul_left (q ^ j₁) (p ^ i₁)).trans hdvd)
  exact ⟨(prime_pow_dvd_iff hp).mp hp_dvd, (prime_pow_dvd_iff hq).mp hq_dvd⟩

variable {G : Type*} [Group G] [IsCyclic G] {p q r s : ℕ}

private noncomputable def finProdToSubgroup (hp : p.Prime) (hq : q.Prime)
    (hG : Nat.card G = p ^ r * q ^ s) (v : Fin (r + 1) × Fin (s + 1)) : Subgroup G :=
  have : Finite G := finite_of_natCard_eq_prime_pow_mul hp hq hG
  subgroupOfDvdNatCard (hG.symm ▸ mul_dvd_mul
    (pow_dvd_pow p (Nat.lt_succ_iff.mp v.1.isLt)) (pow_dvd_pow q (Nat.lt_succ_iff.mp v.2.isLt)))

private lemma finProdToSubgroup_le_iff (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) {u v : Fin (r + 1) × Fin (s + 1)} :
    finProdToSubgroup hp hq hG u ≤ finProdToSubgroup hp hq hG v ↔ u ≤ v := by
  have : Finite G := finite_of_natCard_eq_prime_pow_mul hp hq hG
  rw [finProdToSubgroup, finProdToSubgroup, subgroupOfDvdNatCard_le_iff,
    prime_pow_mul_dvd_iff hp hq hpq, Prod.le_def, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]

private lemma finProdToSubgroup_bijective (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) : Function.Bijective (finProdToSubgroup hp hq hG) := by
  have : Finite G := finite_of_natCard_eq_prime_pow_mul hp hq hG
  refine ⟨fun u v huv ↦ le_antisymm ((finProdToSubgroup_le_iff hp hq hpq hG).mp huv.le)
    ((finProdToSubgroup_le_iff hp hq hpq hG).mp huv.ge), fun H ↦ ?_⟩
  obtain ⟨d₁, d₂, hd₁, hd₂, hmul⟩ := Nat.dvd_mul.mp (hG ▸ H.card_subgroup_dvd_card)
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd₂
  refine ⟨(⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩), ?_⟩
  rw [finProdToSubgroup]
  exact ((eq_subgroupOfDvdNatCard_iff _).mpr hmul.symm).symm

/-- Canonical order isomorphism `Subgroup G ≃o Fin (r + 1) × Fin (s + 1)` for a cyclic group `G`
of biprimary cardinality `Nat.card G = p ^ r * q ^ s` with distinct primes `p ≠ q` (valid for all
`r, s : ℕ`, including `r = 0` and `s = 0`). -/
noncomputable def subgroupOrderIsoFinProd (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) : Subgroup G ≃o Fin (r + 1) × Fin (s + 1) :=
  let e : Fin (r + 1) × Fin (s + 1) ≃ Subgroup G :=
    Equiv.ofBijective (finProdToSubgroup hp hq hG) (finProdToSubgroup_bijective hp hq hpq hG)
  { e.symm with
    map_rel_iff' := by
      intro K H
      rw [← finProdToSubgroup_le_iff hp hq hpq hG]
      change e (e.symm K) ≤ e (e.symm H) ↔ K ≤ H
      rw [e.apply_symm_apply, e.apply_symm_apply] }

/-- Under `(subgroupOrderIsoFinProd hp hq hpq hG).symm`, pair `v` corresponds to the unique
subgroup of cardinality `p ^ (v.1 : ℕ) * q ^ (v.2 : ℕ)`. -/
@[simp]
theorem natCard_subgroupOrderIsoFinProd_symm (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) (v : Fin (r + 1) × Fin (s + 1)) :
    Nat.card ↥((subgroupOrderIsoFinProd hp hq hpq hG).symm v) =
      p ^ (v.1 : ℕ) * q ^ (v.2 : ℕ) := by
  have : Finite G := finite_of_natCard_eq_prime_pow_mul hp hq hG
  change Nat.card ↥(finProdToSubgroup hp hq hG v) = p ^ (v.1 : ℕ) * q ^ (v.2 : ℕ)
  rw [finProdToSubgroup]
  exact natCard_subgroupOfDvdNatCard _

/-- For every subgroup `H` of a cyclic group of order `p ^ r * q ^ s`, the exponent pair
`subgroupOrderIsoFinProd hp hq hpq hG H` recovers `Nat.card H = p ^ i * q ^ j`. -/
@[simp]
theorem pow_mul_pow_subgroupOrderIsoFinProd (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) (H : Subgroup G) :
    p ^ ((subgroupOrderIsoFinProd hp hq hpq hG H).1 : ℕ) *
      q ^ ((subgroupOrderIsoFinProd hp hq hpq hG H).2 : ℕ) = Nat.card H := by
  conv_rhs => rw [← (subgroupOrderIsoFinProd hp hq hpq hG).symm_apply_apply H]
  exact (natCard_subgroupOrderIsoFinProd_symm hp hq hpq hG _).symm

/-- Characterization of `subgroupOrderIsoFinProd hp hq hpq hG H = v` by subgroup cardinality
`p ^ (v.1 : ℕ) * q ^ (v.2 : ℕ)`. -/
@[simp]
theorem subgroupOrderIsoFinProd_apply_eq_iff (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) {H : Subgroup G} {v : Fin (r + 1) × Fin (s + 1)} :
    subgroupOrderIsoFinProd hp hq hpq hG H = v ↔
      Nat.card H = p ^ (v.1 : ℕ) * q ^ (v.2 : ℕ) := by
  have : Finite G := finite_of_natCard_eq_prime_pow_mul hp hq hG
  rw [← OrderIso.eq_symm_apply, subgroup_eq_iff_card_eq, natCard_subgroupOrderIsoFinProd_symm]

/-- `subgroupOrderIsoFinProd` maps `⊥` to `(0, 0)`. -/
theorem subgroupOrderIsoFinProd_bot (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) : subgroupOrderIsoFinProd hp hq hpq hG ⊥ = (0, 0) :=
  (subgroupOrderIsoFinProd hp hq hpq hG).map_bot

/-- `subgroupOrderIsoFinProd` maps `⊤` to `(Fin.last r, Fin.last s)`. -/
theorem subgroupOrderIsoFinProd_top (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) :
    subgroupOrderIsoFinProd hp hq hpq hG ⊤ = (Fin.last r, Fin.last s) :=
  (subgroupOrderIsoFinProd hp hq hpq hG).map_top

/-- `(subgroupOrderIsoFinProd hp hq hpq hG).symm` maps `(0, 0)` to `⊥`. -/
@[simp]
theorem subgroupOrderIsoFinProd_symm_zero (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) :
    (subgroupOrderIsoFinProd hp hq hpq hG).symm (0, 0) = ⊥ :=
  (subgroupOrderIsoFinProd hp hq hpq hG).symm.map_bot

/-- `(subgroupOrderIsoFinProd hp hq hpq hG).symm` maps `(Fin.last r, Fin.last s)` to `⊤`. -/
@[simp]
theorem subgroupOrderIsoFinProd_symm_last (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) :
    (subgroupOrderIsoFinProd hp hq hpq hG).symm (Fin.last r, Fin.last s) = ⊤ :=
  (subgroupOrderIsoFinProd hp hq hpq hG).symm.map_top

/-- `subgroupOrderIsoFinProd` carries subgroup intersection to componentwise meet. -/
theorem subgroupOrderIsoFinProd_inf (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) (K H : Subgroup G) :
    subgroupOrderIsoFinProd hp hq hpq hG (K ⊓ H) =
      subgroupOrderIsoFinProd hp hq hpq hG K ⊓ subgroupOrderIsoFinProd hp hq hpq hG H :=
  (subgroupOrderIsoFinProd hp hq hpq hG).map_inf K H

/-- `subgroupOrderIsoFinProd` carries subgroup join to componentwise join. -/
theorem subgroupOrderIsoFinProd_sup (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) (K H : Subgroup G) :
    subgroupOrderIsoFinProd hp hq hpq hG (K ⊔ H) =
      subgroupOrderIsoFinProd hp hq hpq hG K ⊔ subgroupOrderIsoFinProd hp hq hpq hG H :=
  (subgroupOrderIsoFinProd hp hq hpq hG).map_sup K H

/-- The second coordinate of `subgroupOrderIsoFinProd hp hq hpq hG H` vanishes if and only if
`Nat.card H` is a power `p ^ i` with `i ≤ r`. -/
@[simp]
theorem subgroupOrderIsoFinProd_snd_eq_zero_iff (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) {H : Subgroup G} :
    (subgroupOrderIsoFinProd hp hq hpq hG H).2 = 0 ↔ ∃ i ≤ r, Nat.card H = p ^ i := by
  refine ⟨fun h2 ↦ ⟨(subgroupOrderIsoFinProd hp hq hpq hG H).1,
    Nat.lt_succ_iff.mp (subgroupOrderIsoFinProd hp hq hpq hG H).1.isLt,
    by simpa [h2] using (pow_mul_pow_subgroupOrderIsoFinProd hp hq hpq hG H).symm⟩, ?_⟩
  rintro ⟨i, hi, hcard⟩
  have hv : subgroupOrderIsoFinProd hp hq hpq hG H = (⟨i, Nat.lt_succ_of_le hi⟩, 0) := by
    rw [subgroupOrderIsoFinProd_apply_eq_iff]; simpa using hcard
  exact congrArg Prod.snd hv

/-- The first coordinate of `subgroupOrderIsoFinProd hp hq hpq hG H` vanishes if and only if
`Nat.card H` is a power `q ^ j` with `j ≤ s`. -/
@[simp]
theorem subgroupOrderIsoFinProd_fst_eq_zero_iff (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) {H : Subgroup G} :
    (subgroupOrderIsoFinProd hp hq hpq hG H).1 = 0 ↔ ∃ j ≤ s, Nat.card H = q ^ j := by
  refine ⟨fun h1 ↦ ⟨(subgroupOrderIsoFinProd hp hq hpq hG H).2,
    Nat.lt_succ_iff.mp (subgroupOrderIsoFinProd hp hq hpq hG H).2.isLt,
    by simpa [h1] using (pow_mul_pow_subgroupOrderIsoFinProd hp hq hpq hG H).symm⟩, ?_⟩
  rintro ⟨j, hj, hcard⟩
  have hv : subgroupOrderIsoFinProd hp hq hpq hG H = (0, ⟨j, Nat.lt_succ_of_le hj⟩) := by
    rw [subgroupOrderIsoFinProd_apply_eq_iff]; simpa using hcard
  exact congrArg Prod.fst hv

/-- A cyclic group of biprimary cardinality `p ^ r * q ^ s` (`p ≠ q` prime) has
`(r + 1) * (s + 1)` subgroups. -/
theorem natCard_subgroup_of_prime_pow_mul (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) : Nat.card (Subgroup G) = (r + 1) * (s + 1) := by
  simpa [Nat.card_prod] using Nat.card_congr (subgroupOrderIsoFinProd hp hq hpq hG).toEquiv

/-- In a cyclic group of biprimary cardinality `p ^ r * q ^ s` (`p ≠ q` prime), the divisor
finset `(Nat.card G).divisors` has cardinality `(r + 1) * (s + 1)`. -/
theorem divisors_card_of_prime_pow_mul (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ r * q ^ s) : (Nat.card G).divisors.card = (r + 1) * (s + 1) := by
  have : Finite G := finite_of_natCard_eq_prime_pow_mul hp hq hG
  rw [← TauCeti.card_subgroups_eq_card_divisors, natCard_subgroup_of_prime_pow_mul hp hq hpq hG]

end Biprimary

/-! ### 4. Concrete Biprimary Witnesses and Non-Cyclic Sharpness Counterexample -/

section Witnesses

/-- The multiplicative cyclic group `Multiplicative (ZMod 12)` has cardinality `2 ^ 2 * 3 ^ 1`. -/
theorem natCard_multiplicative_zmod_twelve :
    Nat.card (Multiplicative (ZMod 12)) = 2 ^ 2 * 3 ^ 1 := by
  rw [Nat.card_congr Multiplicative.toAdd]; simp

/-- Explicit subgroup-lattice order isomorphism
`Subgroup (Multiplicative (ZMod 12)) ≃o Fin 3 × Fin 2` for the cyclic group of order `12`. -/
noncomputable def subgroupOrderIsoFinProdZModTwelve :
    Subgroup (Multiplicative (ZMod 12)) ≃o Fin 3 × Fin 2 :=
  subgroupOrderIsoFinProd Nat.prime_two Nat.prime_three (by decide)
    natCard_multiplicative_zmod_twelve

/-- The cyclic group `Multiplicative (ZMod 12)` has exactly `6` subgroups. -/
theorem natCard_subgroup_zmod_twelve :
    Nat.card (Subgroup (Multiplicative (ZMod 12))) = 6 := by
  simpa using natCard_subgroup_of_prime_pow_mul Nat.prime_two Nat.prime_three (by decide)
    natCard_multiplicative_zmod_twelve

/-- Degenerate-exponent (`s = 0`) witness: viewing `Multiplicative (ZMod 4)` as having biprimary
order `2 ^ 2 * 3 ^ 0` yields `3` subgroups. -/
theorem natCard_subgroup_zmod_four_biprimary :
    Nat.card (Subgroup (Multiplicative (ZMod 4))) = 3 := by
  have hcard : Nat.card (Multiplicative (ZMod 4)) = 2 ^ 2 * 3 ^ 0 := by
    rw [Nat.card_congr Multiplicative.toAdd]; simp
  simpa using natCard_subgroup_of_prime_pow_mul Nat.prime_two Nat.prime_three (by decide) hcard

/-- Sharpness of `IsCyclic`: the non-cyclic Klein four-group
`Multiplicative (ZMod 2 × ZMod 2)` has more than one subgroup of cardinality `2`. -/
theorem not_existsUnique_subgroup_card_two_kleinFour :
    ¬ ∃! H : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), Nat.card H = 2 := by
  rintro ⟨H, _, huniq⟩
  let g₁ : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))
  let g₂ : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))
  have hcard₁ : Nat.card ↥(Subgroup.zpowers g₁) = 2 :=
    (Nat.card_zpowers g₁).trans (orderOf_eq_prime (by decide) (by decide))
  have hcard₂ : Nat.card ↥(Subgroup.zpowers g₂) = 2 :=
    (Nat.card_zpowers g₂).trans (orderOf_eq_prime (by decide) (by decide))
  have heq : Subgroup.zpowers g₁ = Subgroup.zpowers g₂ :=
    (huniq _ hcard₁).trans (huniq _ hcard₂).symm
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers g₁)
  have hfst : (1 : ZMod 2) = k • (0 : ZMod 2) :=
    congrArg (fun x ↦ (Multiplicative.toAdd x).1) hk.symm
  simp at hfst

end Witnesses

end IsCyclic
