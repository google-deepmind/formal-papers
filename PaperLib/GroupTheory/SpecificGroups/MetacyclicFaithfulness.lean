module

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Faithfulness Criteria for Prime-Order Split Metacyclic Groups and Wreath Products

This module develops conjugation, order, and faithfulness results for split cyclic-by-cyclic
metacyclic groups `SplitMetacyclicGroup m d u hu`, with a focus on prime-order split metacyclic
groups $M(p, q, u)$ ($p, q$ prime, $u \in (\mathbb{Z}/p\mathbb{Z})^\times$, $u^q = 1$, $u \neq 1$)
and homomorphisms into finite products of permutation wreath products:

1. **Conjugation and order API**: general conjugation by `(0, j)` and by `s`, commutator
   `⁅s, a⁆`, orders of `a` and `s`, nontriviality criteria, and the cyclic generation identity
   `Subgroup.zpowers a = baseSubgroup`.
2. **Prime-order faithfulness criterion**: for prime $p, q$ and $u \neq 1$ of order $q$, any
   homomorphism `φ : SplitMetacyclicGroup p q u hu →* E` with `φ a ≠ 1` (equivalently
   `φ.ker ⊓ Subgroup.zpowers a = ⊥`) satisfies `φ s ≠ 1` and is injective.
3. **Product-wreath reduction**: an injective homomorphism from $M(p, q, u)$ into a finite
   product $\prod_i D_i \wr \mathrm{Sym}(n_i)$ with $n_i < p$ isolates a base coordinate `(i, k)`
   on which `a` acts nontrivially and `Multiplicative (ZMod p)` embeds into `D i`; if moreover
   $n_i < q$, or under a cut-weight inequality $\sum_i n_i w_i \le T < \min(p, d_{\mathrm{cut}} q)$,
   $M(p, q, u)$ embeds directly into some base group `D i`.
4. **Positive and negative witnesses**: an explicit faithful wreath-product / base-group witness
   for $(p, q, u) = (7, 3, 2)$ and a counterexample showing that the hypothesis $u \neq 1$ cannot
   be dropped.

## Main declarations

* `SplitMetacyclicGroup.conj_inr_inl`, `SplitMetacyclicGroup.conj_inr_a`,
  `SplitMetacyclicGroup.commutatorElement_s_a`, `SplitMetacyclicGroup.orderOf_a`,
  `SplitMetacyclicGroup.orderOf_s`, `SplitMetacyclicGroup.a_ne_one`,
  `SplitMetacyclicGroup.s_ne_one`, `SplitMetacyclicGroup.zpowers_a_eq_baseSubgroup`:
  conjugation, orders, and cyclic base subgroup generation.
* `SplitMetacyclicGroup.map_s_ne_one_of_map_a_ne_one`,
  `SplitMetacyclicGroup.injective_of_subgroup_injOn_a`,
  `SplitMetacyclicGroup.injective_iff_ker_inf_zpowers_a_eq_bot`,
  `SplitMetacyclicGroup.injective_of_map_a_ne_one`,
  `SplitMetacyclicGroup.injective_iff_map_a_ne_one`: prime-order split metacyclic faithfulness
  criteria.
* `SplitMetacyclicGroup.exists_base_coord_injective_of_wreath`,
  `SplitMetacyclicGroup.injective_of_wreath_coord_lt`,
  `SplitMetacyclicGroup.exists_injective_of_wreath_weighted`: product-wreath reduction theorems.
* `SplitMetacyclicGroup.witnessUnit732`, `SplitMetacyclicGroup.witness732_hu`,
  `SplitMetacyclicGroup.witness732_injective_id`,
  `SplitMetacyclicGroup.witness732_exists_injective_wreath`,
  `SplitMetacyclicGroup.trivialUnitProj`,
  `SplitMetacyclicGroup.trivialUnit_proj_map_a_ne_one`,
  `SplitMetacyclicGroup.trivialUnit_proj_not_injective`: positive and negative witnesses.

## References

* Benson Farb, *Irrationality of the general smooth quartic $3$-fold using intermediate
  Jacobians*, arXiv:2407.16084 (2024) (source licensed under CC BY 4.0).
-/

public section

open Subgroup
open scoped commutatorElement

namespace SplitMetacyclicGroup

/-! ### 1. Conjugation & Order API -/

section ConjOrder

/-- Conjugating `(i, 0)` by `(0, j)` scales `i` by `u ^ j.cast` in `ZMod m`. -/
theorem conj_inr_inl (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) (j : ZMod d) (i : ZMod m) :
    (SemidirectProduct.inr (φ := action m d u hu) (Multiplicative.ofAdd j)) *
      SemidirectProduct.inl (Multiplicative.ofAdd i) *
      (SemidirectProduct.inr (φ := action m d u hu) (Multiplicative.ofAdd j))⁻¹ =
      SemidirectProduct.inl
        (Multiplicative.ofAdd (((u ^ (ZMod.cast j : ℤ) : (ZMod m)ˣ) : ZMod m) * i)) := by
  rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut, action_ofAdd]

/-- Conjugating the base generator `a` by `(0, j)` yields `(u ^ j.cast, 0)`. -/
theorem conj_inr_a (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) (j : ZMod d) :
    (SemidirectProduct.inr (φ := action m d u hu) (Multiplicative.ofAdd j)) * a m d u hu *
      (SemidirectProduct.inr (φ := action m d u hu) (Multiplicative.ofAdd j))⁻¹ =
      SemidirectProduct.inl
        (Multiplicative.ofAdd (((u ^ (ZMod.cast j : ℤ) : (ZMod m)ˣ) : ZMod m))) := by
  rw [a_def, conj_inr_inl, mul_one]

/-- Commutator `⁅s, a⁆` equals `(u - 1, 0)` in `SplitMetacyclicGroup m d u hu`. -/
theorem commutatorElement_s_a (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    ⁅s m d u hu, a m d u hu⁆ =
      SemidirectProduct.inl (Multiplicative.ofAdd ((u : ZMod m) - 1)) := by
  rw [a_def, commutatorElement_s_inl, mul_one]

/-- Order of the base generator `a` in `SplitMetacyclicGroup m d u hu` is `m`. -/
@[simp, grind =]
theorem orderOf_a (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    orderOf (a m d u hu) = m := by
  rw [a_def, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
  change addOrderOf (1 : ZMod m) = m
  exact ZMod.addOrderOf_one m

/-- Order of the acting generator `s` in `SplitMetacyclicGroup m d u hu` is `d`. -/
@[simp, grind =]
theorem orderOf_s (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    orderOf (s m d u hu) = d := by
  rw [s_def, orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
  change addOrderOf (1 : ZMod d) = d
  exact ZMod.addOrderOf_one d

/-- For `1 < m`, the base generator `a` is nontrivial. -/
theorem a_ne_one {m : ℕ} (hm : 1 < m) (d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    a m d u hu ≠ 1 := by
  intro h
  have ho : orderOf (a m d u hu) = 1 := by rw [h, orderOf_one]
  rw [orderOf_a] at ho
  omega

/-- For `1 < d`, the acting generator `s` is nontrivial. -/
theorem s_ne_one (m : ℕ) {d : ℕ} (hd : 1 < d) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    s m d u hu ≠ 1 := by
  intro h
  have ho : orderOf (s m d u hu) = 1 := by rw [h, orderOf_one]
  rw [orderOf_s] at ho
  omega

/-- The cyclic subgroup generated by `a` equals `baseSubgroup m d u hu` for all `m, d`. -/
theorem zpowers_a_eq_baseSubgroup (m d : ℕ) (u : (ZMod m)ˣ) (hu : u ^ d = 1) :
    Subgroup.zpowers (a m d u hu) = baseSubgroup m d u hu := by
  ext g
  rw [a_def, mem_zpowers_inl_ofAdd_iff, mem_baseSubgroup_iff]
  simp only [one_mul]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · intro h
    exact ⟨Multiplicative.toAdd g.left,
      SemidirectProduct.ext (by simp) h⟩

end ConjOrder

/-! ### 2. Prime-Order Split Metacyclic Faithfulness Criterion -/

section Faithfulness

private lemma zpowers_a_injOn_of_map_a_ne_one {p q : ℕ} (hp : p.Prime)
    {u : (ZMod p)ˣ} {hu : u ^ q = 1} {E : Type*} [Group E]
    (φ : SplitMetacyclicGroup p q u hu →* E) (ha : φ (a p q u hu) ≠ 1) :
    φ.ker ⊓ Subgroup.zpowers (a p q u hu) = ⊥ := by
  have hcard : Nat.card (Subgroup.zpowers (a p q u hu)) = p := by
    rw [Nat.card_zpowers, orderOf_a]
  have hp_fact : Fact (Nat.card (Subgroup.zpowers (a p q u hu))).Prime := ⟨hcard.symm ▸ hp⟩
  let K : Subgroup (Subgroup.zpowers (a p q u hu)) :=
    φ.ker.subgroupOf (Subgroup.zpowers (a p q u hu))
  rcases K.eq_bot_or_eq_top_of_prime_card with hbot | htop
  · rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    obtain ⟨hg_ker, hg_zp⟩ := Subgroup.mem_inf.mp hg
    have hgK : (⟨g, hg_zp⟩ : Subgroup.zpowers (a p q u hu)) ∈ K := hg_ker
    rw [hbot, Subgroup.mem_bot, Subtype.ext_iff] at hgK
    exact hgK
  · exfalso
    have ha_mem :
        (⟨a p q u hu, Subgroup.mem_zpowers _⟩ : Subgroup.zpowers (a p q u hu)) ∈ K := by
      rw [htop]
      exact Subgroup.mem_top _
    exact ha ha_mem

/-- If `p` is prime and `u ≠ 1`, any homomorphism out of `SplitMetacyclicGroup p q u hu` that
does not kill `a` also does not kill `s`. -/
theorem map_s_ne_one_of_map_a_ne_one {p q : ℕ} (hp : p.Prime)
    {u : (ZMod p)ˣ} {hu : u ^ q = 1} (hu_ne : u ≠ 1) {E : Type*} [Group E]
    (φ : SplitMetacyclicGroup p q u hu →* E) (ha : φ (a p q u hu) ≠ 1) :
    φ (s p q u hu) ≠ 1 := by
  intro hs
  have hcomm_ker : ⁅s p q u hu, a p q u hu⁆ ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement, hs, commutatorElement_def]
    group
  have hcomm_zp : ⁅s p q u hu, a p q u hu⁆ ∈ Subgroup.zpowers (a p q u hu) := by
    rw [zpowers_a_eq_baseSubgroup, mem_baseSubgroup_iff, commutatorElement_s_a]
    rfl
  have hinf := zpowers_a_injOn_of_map_a_ne_one hp φ ha
  have h1 : ⁅s p q u hu, a p q u hu⁆ = 1 := by
    rw [← Subgroup.mem_bot, ← hinf]
    exact Subgroup.mem_inf.mpr ⟨hcomm_ker, hcomm_zp⟩
  rw [commutatorElement_s_a] at h1
  have hval := congrArg (fun z : SplitMetacyclicGroup p q u hu ↦ Multiplicative.toAdd z.left) h1
  simp only [SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_ofAdd, toAdd_one,
    sub_eq_zero] at hval
  exact hu_ne (Units.ext hval)

/-- **Prime-order faithfulness criterion (disjoint intersection form)**: if `q` is prime and
`u ≠ 1` in `(ZMod p)ˣ`, then any homomorphism `φ : SplitMetacyclicGroup p q u hu →* E` whose
kernel meets `Subgroup.zpowers a` trivially is injective. -/
theorem injective_of_subgroup_injOn_a {p q : ℕ} (hq : q.Prime)
    {u : (ZMod p)ˣ} {hu : u ^ q = 1} (hu_ne : u ≠ 1) {E : Type*} [Group E]
    (φ : SplitMetacyclicGroup p q u hu →* E)
    (hinf : φ.ker ⊓ Subgroup.zpowers (a p q u hu) = ⊥) :
    Function.Injective φ := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg
  have hcomm_ker : ⁅g, a p q u hu⁆ ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement, MonoidHom.mem_ker.mp hg, commutatorElement_def]
    group
  have hcomm_zp : ⁅g, a p q u hu⁆ ∈ Subgroup.zpowers (a p q u hu) := by
    rw [zpowers_a_eq_baseSubgroup, mem_baseSubgroup_iff]
    rw [commutatorElement_def, SemidirectProduct.mul_right, SemidirectProduct.mul_right,
      SemidirectProduct.mul_right, SemidirectProduct.inv_right, SemidirectProduct.inv_right,
      right_a, mul_one, inv_one, mul_one, mul_inv_cancel]
  have hcomm_one : ⁅g, a p q u hu⁆ = 1 := by
    rw [← Subgroup.mem_bot, ← hinf]
    exact Subgroup.mem_inf.mpr ⟨hcomm_ker, hcomm_zp⟩
  have hconj : g * a p q u hu * g⁻¹ = a p q u hu := by
    rw [commutatorElement_def] at hcomm_one
    calc g * a p q u hu * g⁻¹
        = (g * a p q u hu * g⁻¹ * (a p q u hu)⁻¹) * a p q u hu := by group
      _ = 1 * a p q u hu := by rw [hcomm_one]
      _ = a p q u hu := one_mul _
  have hg_split : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
    (SemidirectProduct.inl_left_mul_inr_right g).symm
  have hconj_eq : g * a p q u hu * g⁻¹ =
      SemidirectProduct.inr g.right * a p q u hu * (SemidirectProduct.inr g.right)⁻¹ := by
    calc g * a p q u hu * g⁻¹
        = SemidirectProduct.inl g.left *
            (SemidirectProduct.inr g.right * a p q u hu * (SemidirectProduct.inr g.right)⁻¹) *
            (SemidirectProduct.inl g.left)⁻¹ := by
          conv_lhs => rw [hg_split]
          group
      _ = SemidirectProduct.inr g.right * a p q u hu * (SemidirectProduct.inr g.right)⁻¹ := by
          have hinr_mem : SemidirectProduct.inr g.right * a p q u hu *
              (SemidirectProduct.inr g.right)⁻¹ ∈ baseSubgroup p q u hu := by
            rw [mem_baseSubgroup_iff, SemidirectProduct.mul_right, SemidirectProduct.mul_right,
              SemidirectProduct.inv_right, right_a, mul_one, mul_inv_cancel]
          obtain ⟨i, hi⟩ := (baseSubgroup_eq_range_inl p q u hu ▸ hinr_mem :
            _ ∈ SemidirectProduct.inl.range)
          rw [← hi, ← map_inv, ← map_mul, ← map_mul]
          congr 1
          rw [mul_comm g.left i, mul_inv_cancel_right]
  have hj : SemidirectProduct.inr (φ := action p q u hu)
      (Multiplicative.ofAdd (Multiplicative.toAdd g.right)) * a p q u hu *
      (SemidirectProduct.inr (φ := action p q u hu)
        (Multiplicative.ofAdd (Multiplicative.toAdd g.right)))⁻¹ = a p q u hu := by
    rw [ofAdd_toAdd, ← hconj_eq, hconj]
  rw [conj_inr_a, a_def] at hj
  have hval := congrArg (fun z : SplitMetacyclicGroup p q u hu ↦ Multiplicative.toAdd z.left) hj
  simp only [SemidirectProduct.left_inl, toAdd_ofAdd] at hval
  have hu_pow : u ^ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) = 1 := Units.ext hval
  have hq_fact : Fact q.Prime := ⟨hq⟩
  have hord_u : orderOf u = q :=
    orderOf_eq_prime hu hu_ne
  have hdvd_ord : (orderOf u : ℤ) ∣ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) :=
    orderOf_dvd_iff_zpow_eq_one.mpr hu_pow
  have hdvd : (q : ℤ) ∣ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) :=
    hord_u ▸ hdvd_ord
  have hgright : g.right = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_one, ← ZMod.intCast_zmod_cast (Multiplicative.toAdd g.right)]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
  have hg_zp : g ∈ Subgroup.zpowers (a p q u hu) := by
    rw [zpowers_a_eq_baseSubgroup, mem_baseSubgroup_iff]
    exact hgright
  rw [← Subgroup.mem_bot, ← hinf]
  exact Subgroup.mem_inf.mpr ⟨hg, hg_zp⟩

/-- Equivalence form of `injective_of_subgroup_injOn_a`: when `q` is prime and `u ≠ 1`, `φ` is
injective if and only if `φ.ker ⊓ Subgroup.zpowers a = ⊥`. -/
theorem injective_iff_ker_inf_zpowers_a_eq_bot {p q : ℕ} (hq : q.Prime)
    {u : (ZMod p)ˣ} {hu : u ^ q = 1} (hu_ne : u ≠ 1) {E : Type*} [Group E]
    (φ : SplitMetacyclicGroup p q u hu →* E) :
    Function.Injective φ ↔ φ.ker ⊓ Subgroup.zpowers (a p q u hu) = ⊥ :=
  ⟨fun h ↦ by rw [(MonoidHom.ker_eq_bot_iff φ).mpr h, bot_inf_eq],
    injective_of_subgroup_injOn_a hq hu_ne φ⟩

/-- **Prime-order faithfulness criterion**: if `p` and `q` are prime and `u ≠ 1`, then any
homomorphism `φ : SplitMetacyclicGroup p q u hu →* E` with `φ (a p q u hu) ≠ 1` is
injective. -/
theorem injective_of_map_a_ne_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {u : (ZMod p)ˣ} {hu : u ^ q = 1} (hu_ne : u ≠ 1) {E : Type*} [Group E]
    (φ : SplitMetacyclicGroup p q u hu →* E) (ha : φ (a p q u hu) ≠ 1) :
    Function.Injective φ :=
  injective_of_subgroup_injOn_a hq hu_ne φ (zpowers_a_injOn_of_map_a_ne_one hp φ ha)

/-- Equivalence form of `injective_of_map_a_ne_one`: when `p` and `q` are prime and `u ≠ 1`, `φ`
is injective if and only if `φ (a p q u hu) ≠ 1`. -/
theorem injective_iff_map_a_ne_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {u : (ZMod p)ˣ} {hu : u ^ q = 1} (hu_ne : u ≠ 1) {E : Type*} [Group E]
    (φ : SplitMetacyclicGroup p q u hu →* E) :
    Function.Injective φ ↔ φ (a p q u hu) ≠ 1 :=
  ⟨fun h ha ↦ a_ne_one hp.one_lt q u hu (h (ha.trans (map_one φ).symm)),
    injective_of_map_a_ne_one hp hq hu_ne φ⟩

end Faithfulness

/-! ### 3. Product-Wreath Reduction -/

section WreathReduction

private lemma perm_eq_one_of_pow_prime_of_lt {n r : ℕ} (hr : r.Prime) (hn : n < r)
    (σ : Equiv.Perm (Fin n)) (hpow : σ ^ r = 1) : σ = 1 := by
  have hdvd_r : orderOf σ ∣ r := orderOf_dvd_of_pow_eq_one hpow
  have hdvd_fact : orderOf σ ∣ Nat.factorial n := by
    have hcard : Nat.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
      rw [Nat.card_perm, Nat.card_fin]
    rw [← hcard]
    exact orderOf_dvd_natCard σ
  have hnot_dvd : ¬ r ∣ Nat.factorial n := by
    rw [hr.dvd_factorial]
    omega
  rcases hr.eq_one_or_self_of_dvd (orderOf σ) hdvd_r with h1 | hr_eq
  · exact orderOf_eq_one_iff.mp h1
  · exfalso
    rw [hr_eq] at hdvd_fact
    exact hnot_dvd hdvd_fact

private lemma pow_a_eq_one (p q : ℕ) (u : (ZMod p)ˣ) (hu : u ^ q = 1) :
    (a p q u hu) ^ p = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_a]

private lemma pow_s_eq_one (p q : ℕ) (u : (ZMod p)ˣ) (hu : u ^ q = 1) :
    (s p q u hu) ^ q = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_s]

private lemma right_inl_eq_one_of_wreath {p q : ℕ} (hp : p.Prime)
    {u : (ZMod p)ˣ} {hu : u ^ q = 1} {D : Type*} [Group D] {n : ℕ}
    (χ : SplitMetacyclicGroup p q u hu →* TauCeti.WreathProduct D (Fin n))
    (hn : n < p) (x : Multiplicative (ZMod p)) :
    (χ (SemidirectProduct.inl x)).right = 1 := by
  have hx_mem :
      SemidirectProduct.inl (φ := action p q u hu) x ∈ Subgroup.zpowers (a p q u hu) := by
    rw [zpowers_a_eq_baseSubgroup, mem_baseSubgroup_iff, SemidirectProduct.right_inl]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx_mem
  have ha_right : (χ (a p q u hu)).right = 1 := by
    apply perm_eq_one_of_pow_prime_of_lt hp hn
    rw [← SemidirectProduct.rightHom_eq_right, ← map_pow, ← map_pow, pow_a_eq_one, map_one,
      map_one]
  rw [← hk, map_zpow, ← SemidirectProduct.rightHom_eq_right, map_zpow,
    SemidirectProduct.rightHom_eq_right, ha_right, one_zpow]

private lemma right_eq_one_of_wreath_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {u : (ZMod p)ˣ} {hu : u ^ q = 1} {D : Type*} [Group D] {n : ℕ}
    (χ : SplitMetacyclicGroup p q u hu →* TauCeti.WreathProduct D (Fin n))
    (hnp : n < p) (hnq : n < q) (g : SplitMetacyclicGroup p q u hu) :
    (χ g).right = 1 := by
  have hg : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
    (SemidirectProduct.inl_left_mul_inr_right g).symm
  have hinl : (χ (SemidirectProduct.inl g.left)).right = 1 :=
    right_inl_eq_one_of_wreath hp χ hnp g.left
  have hs_right : (χ (s p q u hu)).right = 1 := by
    apply perm_eq_one_of_pow_prime_of_lt hq hnq
    rw [← SemidirectProduct.rightHom_eq_right, ← map_pow, ← map_pow, pow_s_eq_one, map_one,
      map_one]
  have hrinr : SemidirectProduct.inr (φ := action p q u hu) g.right ∈
      Subgroup.zpowers (s p q u hu) := by
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(ZMod.cast (Multiplicative.toAdd g.right) : ℤ), ?_⟩
    rw [s_def, ← map_zpow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [zsmul_eq_mul]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hrinr
  have hinr : (χ (SemidirectProduct.inr g.right)).right = 1 := by
    rw [← hk, map_zpow, ← SemidirectProduct.rightHom_eq_right, map_zpow,
      SemidirectProduct.rightHom_eq_right, hs_right, one_zpow]
  rw [hg, map_mul, SemidirectProduct.mul_right, hinl, hinr, mul_one]

/-- **Base-coordinate isolation for wreath embeddings**: if `ψ` embeds
`SplitMetacyclicGroup p q u hu` (with `p` prime) into a product of permutation wreath products
`∏ i, TauCeti.WreathProduct (D i) (Fin (n i))` with every `n i < p`, then there is a coordinate
`i` and index `k : Fin (n i)` where `(ψ a i).right = 1`, `(ψ a i).left k ≠ 1`, and the induced
map `x ↦ (ψ (SemidirectProduct.inl x) i).left k` is an injective homomorphism
`Multiplicative (ZMod p) →* D i`. -/
theorem exists_base_coord_injective_of_wreath {p q : ℕ} (hp : p.Prime)
    {u : (ZMod p)ˣ} {hu : u ^ q = 1} {ι : Type*} {D : ι → Type*} [∀ i, Group (D i)]
    {n : ι → ℕ}
    (ψ : SplitMetacyclicGroup p q u hu →* ∀ i, TauCeti.WreathProduct (D i) (Fin (n i)))
    (hψ : Function.Injective ψ) (hn_lt : ∀ i, n i < p) :
    ∃ (i : ι) (k : Fin (n i)),
      (ψ (a p q u hu) i).right = 1 ∧ (ψ (a p q u hu) i).left k ≠ 1 ∧
        ∃ f : Multiplicative (ZMod p) →* D i, Function.Injective f := by
  have ha_ne : a p q u hu ≠ 1 := a_ne_one hp.one_lt q u hu
  have hψa_ne : ψ (a p q u hu) ≠ 1 := fun h ↦ ha_ne (hψ (h.trans (map_one ψ).symm))
  have hex_i : ∃ i, ψ (a p q u hu) i ≠ 1 := by
    by_contra h
    push Not at h
    exact hψa_ne (funext h)
  obtain ⟨i, hi⟩ := hex_i
  let ψi : SplitMetacyclicGroup p q u hu →* TauCeti.WreathProduct (D i) (Fin (n i)) :=
    (Pi.evalMonoidHom (fun j ↦ TauCeti.WreathProduct (D j) (Fin (n j))) i).comp ψ
  have haright : (ψ (a p q u hu) i).right = 1 := by
    simpa [ψi, a_def] using right_inl_eq_one_of_wreath hp ψi (hn_lt i) (Multiplicative.ofAdd 1)
  have haleft : (ψ (a p q u hu) i).left ≠ 1 := by
    intro hleft
    exact hi (SemidirectProduct.ext hleft haright)
  have hex_k : ∃ k : Fin (n i), (ψ (a p q u hu) i).left k ≠ 1 := by
    by_contra h
    push Not at h
    exact haleft (funext h)
  obtain ⟨k, hk⟩ := hex_k
  let f : Multiplicative (ZMod p) →* D i :=
    { toFun := fun x ↦ (ψ (SemidirectProduct.inl x) i).left k
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hx : (ψ (SemidirectProduct.inl x) i).right = 1 :=
          right_inl_eq_one_of_wreath hp ψi (hn_lt i) x
        rw [SemidirectProduct.inl.map_mul, map_mul, Pi.mul_apply,
          TauCeti.PermutationWreathProduct.mul_left, hx, inv_one, one_smul] }
  have hf_inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff]
    have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hp_fact : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨hcard.symm ▸ hp⟩
    rcases f.ker.eq_bot_or_eq_top_of_prime_card with hbot | htop
    · exact hbot
    · exfalso
      have h1 : Multiplicative.ofAdd (1 : ZMod p) ∈ f.ker := htop ▸ Subgroup.mem_top _
      exact hk h1
  exact ⟨i, k, haright, hk, f, hf_inj⟩

/-- **Single-coordinate wreath reduction**: if `p` and `q` are prime, `u ≠ 1`, and at some
coordinate `i₀` with `n i₀ < p` and `n i₀ < q` there is an index `k : Fin (n i₀)` with
`(ψ (a p q u hu) i₀).left k ≠ 1`, then `g ↦ (ψ g i₀).left k` is an injective homomorphism
`SplitMetacyclicGroup p q u hu →* D i₀`. -/
theorem injective_of_wreath_coord_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {u : (ZMod p)ˣ} {hu : u ^ q = 1} (hu_ne : u ≠ 1) {ι : Type*} {D : ι → Type*}
    [∀ i, Group (D i)] {n : ι → ℕ}
    (ψ : SplitMetacyclicGroup p q u hu →* ∀ i, TauCeti.WreathProduct (D i) (Fin (n i)))
    {i₀ : ι} {k : Fin (n i₀)}
    (ha_left : (ψ (a p q u hu) i₀).left k ≠ 1) (hnp : n i₀ < p) (hnq : n i₀ < q) :
    ∃ χ : SplitMetacyclicGroup p q u hu →* D i₀, Function.Injective χ := by
  let ψi : SplitMetacyclicGroup p q u hu →* TauCeti.WreathProduct (D i₀) (Fin (n i₀)) :=
    (Pi.evalMonoidHom (fun j ↦ TauCeti.WreathProduct (D j) (Fin (n j))) i₀).comp ψ
  let χ : SplitMetacyclicGroup p q u hu →* D i₀ :=
    { toFun := fun g ↦ (ψ g i₀).left k
      map_one' := by simp
      map_mul' := fun g h ↦ by
        have hg : (ψ g i₀).right = 1 :=
          right_eq_one_of_wreath_lt hp hq ψi hnp hnq g
        rw [map_mul, Pi.mul_apply, TauCeti.PermutationWreathProduct.mul_left, hg, inv_one,
          one_smul] }
  exact ⟨χ, injective_of_map_a_ne_one hp hq hu_ne χ ha_left⟩

/-- **Weighted product-wreath reduction**: if `ψ` embeds `SplitMetacyclicGroup p q u hu` into a
product of wreath products with `∑ i, n i * w i ≤ T < p` and `T < dCut * q`, where every base
group `D i` receiving an embedding of `Multiplicative (ZMod p)` has `dCut ≤ w i`, then
`SplitMetacyclicGroup p q u hu` embeds into `D i` for some `i`. -/
theorem exists_injective_of_wreath_weighted {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {u : (ZMod p)ˣ} {hu : u ^ q = 1} (hu_ne : u ≠ 1) {ι : Type*} [Fintype ι] {D : ι → Type*}
    [∀ i, Group (D i)] {n w : ι → ℕ} (hw : ∀ i, 0 < w i) {T dCut : ℕ}
    (hsum : ∑ i, n i * w i ≤ T) (hTp : T < p) (hTq : T < dCut * q)
    (hcut : ∀ i,
      (∃ f : Multiplicative (ZMod p) →* D i, Function.Injective f) → dCut ≤ w i)
    (ψ : SplitMetacyclicGroup p q u hu →* ∀ i, TauCeti.WreathProduct (D i) (Fin (n i)))
    (hψ : Function.Injective ψ) :
    ∃ (i : ι) (χ : SplitMetacyclicGroup p q u hu →* D i), Function.Injective χ := by
  have hn_lt_p : ∀ i, n i < p := by
    intro i
    have hle1 : n i ≤ n i * w i := Nat.le_mul_of_pos_right (n i) (hw i)
    have hle2 : n i * w i ≤ ∑ j, n j * w j :=
      Finset.single_le_sum (f := fun j ↦ n j * w j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  obtain ⟨i₀, k, _, hk, hf⟩ := exists_base_coord_injective_of_wreath hp ψ hψ hn_lt_p
  have hdCut_le : dCut ≤ w i₀ := hcut i₀ hf
  have hmul_le : n i₀ * dCut ≤ T := by
    calc n i₀ * dCut
        ≤ n i₀ * w i₀ := Nat.mul_le_mul_left (n i₀) hdCut_le
      _ ≤ ∑ j, n j * w j :=
        Finset.single_le_sum (f := fun j ↦ n j * w j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i₀)
      _ ≤ T := hsum
  have hn_lt_q : n i₀ < q := by
    by_contra hnq
    push Not at hnq
    have h1 : q * dCut ≤ n i₀ * dCut := Nat.mul_le_mul_right dCut hnq
    rw [mul_comm] at h1
    have hlt : dCut * q < dCut * q := lt_of_le_of_lt (le_trans h1 hmul_le) hTq
    exact lt_irrefl _ hlt
  obtain ⟨χ, hχ⟩ :=
    injective_of_wreath_coord_lt hp hq hu_ne ψ hk (hn_lt_p i₀) hn_lt_q
  exact ⟨i₀, χ, hχ⟩

end WreathReduction

/-! ### 4. Positive & Negative Witnesses -/

section Witnesses

/-- The unit `2 ∈ (ZMod 7)ˣ` with inverse `4`. -/
@[expose] def witnessUnit732 : (ZMod 7)ˣ where
  val := 2
  inv := 4
  val_inv := by decide
  inv_val := by decide

/-- Underlying residue of `witnessUnit732`. -/
@[simp, grind =]
theorem val_witnessUnit732 : ((witnessUnit732 : (ZMod 7)ˣ) : ZMod 7) = 2 := rfl

/-- Underlying residue of `witnessUnit732⁻¹`. -/
@[simp, grind =]
theorem val_inv_witnessUnit732 : (((witnessUnit732⁻¹ : (ZMod 7)ˣ)) : ZMod 7) = 4 := rfl

/-- Compatibility witness `2 ^ 3 = 1` in `(ZMod 7)ˣ` for `SplitMetacyclicGroup 7 3`. -/
theorem witness732_hu : witnessUnit732 ^ 3 = 1 := by decide

/-- Positive witness: the identity homomorphism on
`SplitMetacyclicGroup 7 3 witnessUnit732 witness732_hu` sends `a` to a nontrivial element and is
injective. -/
theorem witness732_injective_id :
    Function.Injective (MonoidHom.id (SplitMetacyclicGroup 7 3 witnessUnit732 witness732_hu)) :=
  injective_of_map_a_ne_one (by decide) (by decide) (by decide) _ (by
    change a 7 3 witnessUnit732 witness732_hu ≠ 1
    exact a_ne_one (by decide) 3 witnessUnit732 witness732_hu)

/-- Family of base groups over `Fin 2` for the `(7, 3, 2)` wreath-reduction witness. -/
abbrev witness732Base : Fin 2 → Type :=
  fun _ ↦ SplitMetacyclicGroup 7 3 witnessUnit732 witness732_hu

/-- Positive wreath-reduction witness: embedding
`SplitMetacyclicGroup 7 3 witnessUnit732 witness732_hu` into a two-factor product of
`TauCeti.WreathProduct` over `Fin 2` (with degrees `n 0 = 2`, `n 1 = 0`, weights `w i = 1`,
`T = 2`, `dCut = 1`) yields a faithful homomorphism into `witness732Base i` via
`exists_injective_of_wreath_weighted`. -/
theorem witness732_exists_injective_wreath :
    ∃ (i : Fin 2)
      (χ : SplitMetacyclicGroup 7 3 witnessUnit732 witness732_hu →* witness732Base i),
      Function.Injective χ := by
  let n : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 0
  let w : Fin 2 → ℕ := fun _ ↦ 1
  let ψ : SplitMetacyclicGroup 7 3 witnessUnit732 witness732_hu →*
      ∀ i, TauCeti.WreathProduct (witness732Base i) (Fin (n i)) :=
    { toFun := fun g _ ↦ SemidirectProduct.inl (fun _ ↦ g)
      map_one' := by
        funext _
        apply SemidirectProduct.ext
        · funext _; rfl
        · rfl
      map_mul' := fun g h ↦ by
        funext _
        apply SemidirectProduct.ext
        · funext _; simp [TauCeti.PermutationWreathProduct.mul_left]
        · simp }
  have hψ : Function.Injective ψ := by
    intro g h hgh
    exact congrArg (fun f ↦ (f 0).left ⟨0, by decide⟩) hgh
  exact exists_injective_of_wreath_weighted (by decide) (by decide) (by decide)
    (w := w) (fun _ ↦ Nat.one_pos) (T := 2) (dCut := 1) (by decide) (by decide) (by decide)
    (fun _ _ ↦ le_rfl) ψ hψ

/-- First-coordinate projection on `SplitMetacyclicGroup 7 3 1 (one_pow 3)` when `u = 1`. -/
@[expose] def trivialUnitProj :
    SplitMetacyclicGroup 7 3 1 (one_pow 3) →* Multiplicative (ZMod 7) where
  toFun g := g.left
  map_one' := rfl
  map_mul' g h := by
    simp only [SemidirectProduct.mul_left]
    congr 1
    have hact : action 7 3 1 (one_pow 3) g.right h.left = h.left := by
      apply Multiplicative.toAdd.injective
      rw [action_apply_toAdd]
      simp
    rw [hact]

/-- Evaluation formula for `trivialUnitProj`. -/
@[simp, grind =]
theorem trivialUnitProj_apply (g : SplitMetacyclicGroup 7 3 1 (one_pow 3)) :
    trivialUnitProj g = g.left := rfl

/-- Sharpness witness for `u ≠ 1`: at `u = 1`, `trivialUnitProj` maps `a` nontrivially. -/
theorem trivialUnit_proj_map_a_ne_one :
    trivialUnitProj (a 7 3 1 (one_pow 3)) ≠ 1 := by
  rw [trivialUnitProj_apply, left_a]
  decide

/-- Sharpness witness for `u ≠ 1`: at `u = 1`, `trivialUnitProj` fails to be injective since it
maps `s ≠ 1` to `1`. -/
theorem trivialUnit_proj_not_injective : ¬ Function.Injective trivialUnitProj := by
  intro hinj
  have hs : s 7 3 1 (one_pow 3) = 1 :=
    hinj (by rw [trivialUnitProj_apply, left_s, map_one])
  exact s_ne_one 7 (by decide) 1 (one_pow 3) hs

end Witnesses

end SplitMetacyclicGroup

end
