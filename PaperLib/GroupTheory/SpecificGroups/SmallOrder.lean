/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic

import Mathlib.RingTheory.ZMod.UnitsCyclic
import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import PaperLib.GroupTheory.SpecificGroups.MetacyclicFaithfulness
import TauCeti.GroupTheory.ExponentPrime.Automorphisms
import TauCeti.GroupTheory.ExponentPrime.Basic

/-!
# Classification of Finite Groups of Small Prime-Factor Order

This module develops structural classification theorems for finite elementary abelian $p$-groups,
finite groups of exponent dividing $2$, finite groups of order $p^2$ ($p$ prime), and finite groups
of order $pq$ ($p > q$ primes):

1. **Elementary abelian $p$-groups and exponent-$2$ groups**:
   - `Group.isMulCommutative_of_forall_sq_eq_one`: any group satisfying $x^2 = 1$ for all $x$ is
     commutative.
   - `Group.nonempty_mulEquiv_pi_zmod_of_isElemAbelian`: any finite elementary abelian $p$-group
     ($p$ prime) is isomorphic to `Multiplicative (Fin r → ZMod p)`.
   - `Group.nonempty_mulEquiv_iff_card_eq_of_isElemAbelian`: two finite elementary abelian
     $p$-groups are isomorphic if and only if they have the same cardinality.
   - `Group.nonempty_mulEquiv_iff_card_eq_of_sq_eq_one`: two finite groups satisfying $x^2 = 1$ for
     all elements are isomorphic if and only if they have the same cardinality.
2. **Finite groups of order $p^2$ ($p$ prime)**:
   - `Group.mulEquiv_zmod_sq_or_prod_of_card_eq_prime_sq`: every finite group of order $p^2$ is
     isomorphic either to `Multiplicative (ZMod (p ^ 2))` or to
     `Multiplicative (ZMod p) × Multiplicative (ZMod p)`.
   - `Group.not_nonempty_mulEquiv_zmod_sq_prod`: these two isomorphism classes are distinct.
3. **Finite groups of order $pq$ ($p > q$ primes)**:
   - `Group.sylow_normal_of_card_eq_mul_prime`: every Sylow $p$-subgroup of a group of order $pq$
     ($p > q$) is normal.
   - `Group.SmallOrder.canonicalSplitUnit` and `Group.SmallOrder.NonAbelianPQ`: canonical
     non-abelian split metacyclic model $M(p, q, u)$ whenever $q \mid p - 1$, together with its
     cardinality, finiteness, non-commutativity, cyclic non-isomorphism, and recognition theorems.
   - `Group.mulEquiv_zmod_or_nonAbelianPQ_of_card_eq_mul_prime`: every finite group of order $pq$
     ($p > q$ primes) is isomorphic either to `Multiplicative (ZMod (p * q))` or (when
     $q \mid p - 1$) to `Group.SmallOrder.NonAbelianPQ p q hp hq hdvd`.
   - `Group.mulEquiv_zmod_of_card_eq_mul_prime_of_not_dvd` and
     `Group.isCyclic_of_card_eq_mul_prime_of_not_dvd`: when $q \nmid p - 1$, every group of order
     $pq$ is cyclic and isomorphic to `Multiplicative (ZMod (p * q))`.
4. **Concrete witnesses**: order-$4$ separation and Klein-four identification, order-$6$
   non-abelian realization `Equiv.Perm (Fin 3) ≃* Group.SmallOrder.NonAbelianPQ 3 2 ...`, and
   order-$15$ cyclicity.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Group.SmallOrder.canonicalSplitUnit`, `Group.SmallOrder.NonAbelianPQ`: canonical order-$q$
  unit in `(ZMod p)ˣ` when $q \mid p - 1$ and the unique non-abelian split metacyclic group of
  order $pq$.

## Main results

* `Group.isMulCommutative_of_forall_sq_eq_one`,
  `Group.nonempty_mulEquiv_pi_zmod_of_isElemAbelian`,
  `Group.nonempty_mulEquiv_iff_card_eq_of_isElemAbelian`,
  `Group.nonempty_mulEquiv_iff_card_eq_of_sq_eq_one`: commutativity and isomorphism classification
  of finite elementary abelian $p$-groups and exponent-$2$ groups.
* `Group.mulEquiv_zmod_sq_or_prod_of_card_eq_prime_sq`,
  `Group.not_nonempty_mulEquiv_zmod_sq_prod`: classification of finite groups of order $p^2$.
* `Group.SmallOrder.exists_unit_orderOf_eq`, `Group.SmallOrder.orderOf_canonicalSplitUnit`,
  `Group.SmallOrder.canonicalSplitUnit_pow_eq_one`, `Group.SmallOrder.canonicalSplitUnit_ne_one`,
  `Group.SmallOrder.natCard_nonAbelianPQ`, `Group.SmallOrder.finite_nonAbelianPQ`,
  `Group.SmallOrder.not_isMulCommutative_nonAbelianPQ`,
  `Group.SmallOrder.not_nonempty_mulEquiv_zmod_nonAbelianPQ`,
  `Group.SmallOrder.nonempty_mulEquiv_nonAbelianPQ_of_orderOf`: structural and recognition API for
  `Group.SmallOrder.NonAbelianPQ`.
* `Group.sylow_normal_of_card_eq_mul_prime`,
  `Group.mulEquiv_zmod_or_nonAbelianPQ_of_card_eq_mul_prime`,
  `Group.mulEquiv_zmod_of_card_eq_mul_prime_of_not_dvd`,
  `Group.isCyclic_of_card_eq_mul_prime_of_not_dvd`: Sylow-$p$ normality and complete classification
  of finite groups of order $pq$ ($p > q$).
* `Group.SmallOrder.natCard_perm_fin_three`, `Group.SmallOrder.not_isMulCommutative_perm_fin_three`,
  `Group.SmallOrder.nonempty_mulEquiv_perm_fin_three_nonAbelianPQ`,
  `Group.SmallOrder.not_nonempty_mulEquiv_perm_fin_three_zmod_six`,
  `Group.SmallOrder.not_nonempty_mulEquiv_zmod_four_prod_two`,
  `Group.SmallOrder.mulEquiv_prod_zmod_two_of_card_eq_four_of_sq_eq_one`,
  `Group.SmallOrder.witness_zmod_fifteen`, `Group.SmallOrder.mulEquiv_zmod_fifteen_of_card_eq`,
  `Group.SmallOrder.isCyclic_of_card_eq_fifteen`: concrete small-order witnesses at orders $4$,
  $6$, and $15$.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer, Ch. I,
  doi:10.1007/978-1-4613-0041-0.
* P. M. Cohn, *Basic Algebra*, Springer, 2003, doi:10.1007/978-0-85729-428-9.
* J. J. Rotman, *An Introduction to the Theory of Groups*, 4th ed., Springer, 1995,
  doi:10.1007/978-1-4612-4176-8.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Springer, 1996,
  doi:10.1007/978-1-4419-8594-1.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics, vol. 92, American
  Mathematical Society, 2008, doi:10.1090/gsm/092.
* Marco Castelli, *On commutative set-theoretic solutions of the Pentagon Equation*,
  arXiv:2404.13758 (2024) (source licensed under CC BY 4.0).

## Tags

small-order groups, elementary abelian group, exponent two, p-group, split metacyclic group,
Sylow subgroup
-/

public section

namespace Group

/-! ### 1. Elementary Abelian $p$-Groups and Finite Groups of Exponent $2$ -/

section ElemAbelian

/-- Any group in which every element squares to the identity is commutative. -/
theorem isMulCommutative_of_forall_sq_eq_one {G : Type*} [Group G]
    (hG : ∀ x : G, x ^ 2 = 1) : IsMulCommutative G := by
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  have hinv : ∀ x : G, x⁻¹ = x := fun x ↦ inv_eq_of_mul_eq_one_right (by rw [← sq, hG x])
  calc a * b = (a * b)⁻¹ := (hinv (a * b)).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [hinv b, hinv a]

private lemma isMulCommutative_of_top_isElemAbelian {p : ℕ} {G : Type*} [Group G]
    (hG : (⊤ : Subgroup G).IsElemAbelian p) : IsMulCommutative G := by
  have := hG.isMulCommutative
  exact ⟨⟨fun a b ↦
    congrArg Subtype.val (mul_comm' (⟨a, trivial⟩ : (⊤ : Subgroup G)) ⟨b, trivial⟩)⟩⟩

private lemma exponent_dvd_of_top_isElemAbelian {p : ℕ} {G : Type*} [Group G]
    (hG : (⊤ : Subgroup G).IsElemAbelian p) : Monoid.exponent G ∣ p :=
  Monoid.exponent_dvd_of_forall_pow_eq_one fun _ ↦ hG.pow_eq_one trivial

/-- Every finite elementary abelian $p$-group ($p$ prime) is isomorphic to
`Multiplicative (Fin r → ZMod p)` where $r = \mathrm{rk}_p(\top)$. -/
theorem nonempty_mulEquiv_pi_zmod_of_isElemAbelian {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : (⊤ : Subgroup G).IsElemAbelian p) :
    Nonempty (G ≃* Multiplicative (Fin ((⊤ : Subgroup G).elemAbelianRank p hG) → ZMod p)) := by
  have := isMulCommutative_of_top_isElemAbelian hG
  have hcard : Nat.card G = p ^ ((⊤ : Subgroup G).elemAbelianRank p hG) := by
    rw [← Subgroup.card_top (G := G)]
    exact hG.natCard_eq_pow_elemAbelianRank
  exact TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow Fact.out
    (exponent_dvd_of_top_isElemAbelian hG) hcard

/-- Two finite elementary abelian $p$-groups ($p$ prime) are isomorphic if and only if they have
the same cardinality. -/
theorem nonempty_mulEquiv_iff_card_eq_of_isElemAbelian {p : ℕ} [Fact p.Prime]
    {G G' : Type*} [Group G] [Group G'] [Finite G] [Finite G']
    (hG : (⊤ : Subgroup G).IsElemAbelian p) (hG' : (⊤ : Subgroup G').IsElemAbelian p) :
    Nonempty (G ≃* G') ↔ Nat.card G = Nat.card G' := by
  refine ⟨fun ⟨e⟩ ↦ Nat.card_congr e.toEquiv, fun hcard ↦ ?_⟩
  have hrank :
      (⊤ : Subgroup G).elemAbelianRank p hG = (⊤ : Subgroup G').elemAbelianRank p hG' := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    dsimp only
    rw [← hG.natCard_eq_pow_elemAbelianRank, ← hG'.natCard_eq_pow_elemAbelianRank,
      Subgroup.card_top, Subgroup.card_top, hcard]
  obtain ⟨e⟩ := nonempty_mulEquiv_pi_zmod_of_isElemAbelian hG
  obtain ⟨e'⟩ := nonempty_mulEquiv_pi_zmod_of_isElemAbelian hG'
  have hfin : Multiplicative (Fin ((⊤ : Subgroup G).elemAbelianRank p hG) → ZMod p) ≃*
      Multiplicative (Fin ((⊤ : Subgroup G').elemAbelianRank p hG') → ZMod p) :=
    hrank ▸ MulEquiv.refl _
  exact ⟨(e.trans hfin).trans e'.symm⟩

/-- Two finite groups in which every element squares to the identity are isomorphic if and only
if they have the same cardinality. -/
theorem nonempty_mulEquiv_iff_card_eq_of_sq_eq_one
    {G G' : Type*} [Group G] [Group G'] [Finite G] [Finite G']
    (hG : ∀ x : G, x ^ 2 = 1) (hG' : ∀ y : G', y ^ 2 = 1) :
    Nonempty (G ≃* G') ↔ Nat.card G = Nat.card G' := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcG := isMulCommutative_of_forall_sq_eq_one hG
  have hcG' := isMulCommutative_of_forall_sq_eq_one hG'
  have heG : (⊤ : Subgroup G).IsElemAbelian 2 :=
    ⟨inferInstance, fun x _ ↦ hG x⟩
  have heG' : (⊤ : Subgroup G').IsElemAbelian 2 :=
    ⟨inferInstance, fun y _ ↦ hG' y⟩
  exact nonempty_mulEquiv_iff_card_eq_of_isElemAbelian heG heG'

end ElemAbelian

/-! ### 2. Classification of Finite Groups of Order $p^2$ -/

section PrimeSquare

private def multiplicativeFinTwoEquivProd (p : ℕ) :
    Multiplicative (Fin 2 → ZMod p) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p) where
  toFun f := (Multiplicative.ofAdd (Multiplicative.toAdd f 0),
    Multiplicative.ofAdd (Multiplicative.toAdd f 1))
  invFun xy := Multiplicative.ofAdd ![Multiplicative.toAdd xy.1, Multiplicative.toAdd xy.2]
  left_inv f := Multiplicative.toAdd.injective (by
    ext i
    fin_cases i <;> rfl)
  right_inv _ := Prod.ext rfl rfl
  map_mul' _ _ := rfl

/-- **Classification of finite groups of order $p^2$**: every finite group $G$ of cardinality $p^2$
($p$ prime) is isomorphic either to `Multiplicative (ZMod (p ^ 2))` or to
`Multiplicative (ZMod p) × Multiplicative (ZMod p)`. -/
theorem mulEquiv_zmod_sq_or_prod_of_card_eq_prime_sq {G : Type*} [Group G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ 2) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨
      Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hcyc : IsCyclic G
  · left
    have hcongr : Multiplicative (ZMod (Nat.card G)) ≃* Multiplicative (ZMod (p ^ 2)) :=
      hcard ▸ MulEquiv.refl _
    exact ⟨(zmodCyclicMulEquiv hcyc).symm.trans hcongr⟩
  · right
    have hcomm : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard
    have hexp : Monoid.exponent G = p := (not_isCyclic_iff_exponent_eq_prime hp hcard).mp hcyc
    obtain ⟨e⟩ := TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow hp (dvd_of_eq hexp)
      hcard
    exact ⟨e.trans (multiplicativeFinTwoEquivProd p)⟩

/-- For every prime $p$, the cyclic group `Multiplicative (ZMod (p ^ 2))` and the elementary
abelian group `Multiplicative (ZMod p) × Multiplicative (ZMod p)` are not isomorphic. -/
theorem not_nonempty_mulEquiv_zmod_sq_prod {p : ℕ} (hp : p.Prime) :
    ¬ Nonempty (Multiplicative (ZMod (p ^ 2)) ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  rintro ⟨e⟩
  have hpow_prod : ∀ z : Multiplicative (ZMod p) × Multiplicative (ZMod p), z ^ p = 1 := by
    rintro ⟨x, y⟩
    have hpow_zmod : ∀ w : Multiplicative (ZMod p), w ^ p = 1 := fun w ↦
      Multiplicative.toAdd.injective (by simp)
    exact Prod.ext (hpow_zmod x) (hpow_zmod y)
  let g : Multiplicative (ZMod (p ^ 2)) := Multiplicative.ofAdd 1
  have hgp : g ^ p = 1 := e.injective (by rw [map_pow, map_one, hpow_prod])
  have hzero : (p : ZMod (p ^ 2)) = 0 := by
    simpa [g, nsmul_eq_mul] using congrArg Multiplicative.toAdd hgp
  have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hzero
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
  nlinarith [hp.one_lt]

end PrimeSquare

/-! ### 3. Canonical Split Metacyclic Models and Classification of Order $pq$ ($p > q$) -/

namespace SmallOrder

/-- For primes $p, q$ with $q \mid p - 1$, there exists a unit
$u \in (\mathbb{Z}/p\mathbb{Z})^\times$ of exact multiplicative order $q$. -/
theorem exists_unit_orderOf_eq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ p - 1) :
    ∃ u : (ZMod p)ˣ, orderOf u = q := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcard : q ∣ Fintype.card (ZMod p)ˣ := by
    rwa [ZMod.card_units p]
  exact exists_prime_orderOf_dvd_card q hcard

/-- Canonical choice of unit $u \in (\mathbb{Z}/p\mathbb{Z})^\times$ of order $q$ whenever $p, q$
are prime and $q \mid p - 1$. -/
@[expose] noncomputable def canonicalSplitUnit (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ p - 1) : (ZMod p)ˣ :=
  Classical.choose (exists_unit_orderOf_eq p q hp hq hdvd)

/-- Unfolding equation for `Group.SmallOrder.canonicalSplitUnit`. -/
theorem canonicalSplitUnit_def (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ p - 1) :
    canonicalSplitUnit p q hp hq hdvd =
      Classical.choose (exists_unit_orderOf_eq p q hp hq hdvd) := rfl

/-- The canonical split unit `canonicalSplitUnit p q hp hq hdvd` has multiplicative order $q$. -/
@[simp, grind =]
theorem orderOf_canonicalSplitUnit (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ p - 1) :
    orderOf (canonicalSplitUnit p q hp hq hdvd) = q :=
  Classical.choose_spec (exists_unit_orderOf_eq p q hp hq hdvd)

/-- The canonical split unit satisfies $u^q = 1$. -/
@[simp, grind =]
theorem canonicalSplitUnit_pow_eq_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ p - 1) : (canonicalSplitUnit p q hp hq hdvd) ^ q = 1 := by
  nth_rw 2 [← orderOf_canonicalSplitUnit p q hp hq hdvd]
  exact pow_orderOf_eq_one _

/-- The canonical split unit is nontrivial ($u \neq 1$). -/
theorem canonicalSplitUnit_ne_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ p - 1) :
    canonicalSplitUnit p q hp hq hdvd ≠ 1 := by
  intro h1
  have hord := orderOf_canonicalSplitUnit p q hp hq hdvd
  rw [h1, orderOf_one] at hord
  exact hq.ne_one hord.symm

/-- Canonical non-abelian group $M(p, q, u)$ of order $pq$ for primes $p, q$ with $q \mid p - 1$. -/
abbrev NonAbelianPQ (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ p - 1) : Type :=
  SplitMetacyclicGroup p q (canonicalSplitUnit p q hp hq hdvd)
    (canonicalSplitUnit_pow_eq_one p q hp hq hdvd)

/-- Cardinality of `Group.SmallOrder.NonAbelianPQ`: $|M(p, q, u)| = pq$. -/
theorem natCard_nonAbelianPQ (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ p - 1) :
    Nat.card (NonAbelianPQ p q hp hq hdvd) = p * q :=
  SplitMetacyclicGroup.nat_card p q _ _

/-- `Group.SmallOrder.NonAbelianPQ p q hp hq hdvd` is finite. -/
theorem finite_nonAbelianPQ (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ p - 1) :
    Finite (NonAbelianPQ p q hp hq hdvd) :=
  Nat.finite_of_card_ne_zero
    (by rw [natCard_nonAbelianPQ]; exact mul_ne_zero hp.ne_zero hq.ne_zero)

/-- `Group.SmallOrder.NonAbelianPQ p q hp hq hdvd` is non-commutative. -/
theorem not_isMulCommutative_nonAbelianPQ (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ p - 1) : ¬ IsMulCommutative (NonAbelianPQ p q hp hq hdvd) := by
  rw [SplitMetacyclicGroup.isMulCommutative_iff]
  exact canonicalSplitUnit_ne_one p q hp hq hdvd

/-- `Group.SmallOrder.NonAbelianPQ p q hp hq hdvd` is never isomorphic to the cyclic group
`Multiplicative (ZMod (p * q))`. -/
theorem not_nonempty_mulEquiv_zmod_nonAbelianPQ (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ p - 1) :
    ¬ Nonempty (NonAbelianPQ p q hp hq hdvd ≃* Multiplicative (ZMod (p * q))) := by
  rintro ⟨e⟩
  refine not_isMulCommutative_nonAbelianPQ p q hp hq hdvd ⟨⟨fun x y ↦ ?_⟩⟩
  exact e.injective (by rw [map_mul, map_mul]; exact mul_comm _ _)

private lemma pow_conj_eq_zpow_unit_pow {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {a b : G} (ha : orderOf a = p) {u : (ZMod p)ˣ}
    (hconj : b * a * b⁻¹ = a ^ (ZMod.cast (u : ZMod p) : ℤ)) (m : ℕ) :
    b ^ m * a * (b ^ m)⁻¹ = a ^ (ZMod.cast ((u ^ m : (ZMod p)ˣ) : ZMod p) : ℤ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, inv_one, mul_one, Units.val_one, ZMod.cast_eq_val,
      ZMod.val_one, Nat.cast_one, zpow_one]
  | succ m ih =>
    calc b ^ (m + 1) * a * (b ^ (m + 1))⁻¹
        = b * (b ^ m * a * (b ^ m)⁻¹) * b⁻¹ := by rw [pow_succ', mul_inv_rev]; group
      _ = b * (a ^ (ZMod.cast ((u ^ m : (ZMod p)ˣ) : ZMod p) : ℤ)) * b⁻¹ := by rw [ih]
      _ = (b * a * b⁻¹) ^ (ZMod.cast ((u ^ m : (ZMod p)ˣ) : ZMod p) : ℤ) := by
            simpa only [MulAut.conj_apply] using
              map_zpow (MulAut.conj b) a (ZMod.cast ((u ^ m : (ZMod p)ˣ) : ZMod p) : ℤ)
      _ = a ^ ((ZMod.cast (u : ZMod p) : ℤ) *
            (ZMod.cast ((u ^ m : (ZMod p)ˣ) : ZMod p) : ℤ)) := by
            rw [hconj, ← zpow_mul]
      _ = a ^ (ZMod.cast ((u ^ (m + 1) : (ZMod p)ˣ) : ZMod p) : ℤ) := by
            rw [zpow_eq_zpow_iff_modEq, ha, ← ZMod.intCast_eq_intCast_iff]
            push_cast
            simp only [pow_succ']

private lemma mulEquiv_nonAbelianPQ_of_generators {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p * q)
    {a b : G} (ha : orderOf a = p) (hb : orderOf b = q)
    (hdisj : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥)
    {u : (ZMod p)ˣ} (hu_ord : orderOf u = q)
    (hconj : b * a * b⁻¹ = a ^ (ZMod.cast (u : ZMod p) : ℤ)) :
    ∃ hdvd : q ∣ p - 1, Nonempty (G ≃* NonAbelianPQ p q hp hq hdvd) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hdvd : q ∣ p - 1 := by
    rw [← hu_ord, ← ZMod.card_units p, ← Nat.card_eq_fintype_card]
    exact orderOf_dvd_natCard u
  refine ⟨hdvd, ?_⟩
  let u₀ := canonicalSplitUnit p q hp hq hdvd
  have hcyc : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hzpowers_eq : Subgroup.zpowers u₀ = Subgroup.zpowers u :=
    Group.zpowers_eq_of_mem_zpowers_of_orderOf_eq (hg u₀) (hg u)
      ((orderOf_canonicalSplitUnit p q hp hq hdvd).trans hu_ord.symm)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (hzpowers_eq ▸ Subgroup.mem_zpowers u₀)
  let r : ℕ := Int.toNat (k % q)
  have hur : u ^ r = u₀ := by
    have hqpos : (0 : ℤ) < q := Nat.cast_pos.mpr hq.pos
    have hmod : (r : ℤ) = k % q := Int.toNat_of_nonneg (Int.emod_nonneg k hqpos.ne')
    rw [← zpow_natCast, hmod]
    calc u ^ (k % (q : ℤ))
        = u ^ ((q : ℤ) * (k / q) + k % q) := by
          rw [zpow_add, zpow_mul, zpow_natCast, ← hu_ord, pow_orderOf_eq_one, one_zpow, one_mul]
      _ = u ^ k := by rw [Int.mul_ediv_add_emod]
      _ = u₀ := hk
  have hr_lt : r < q := by
    have hqpos : (0 : ℤ) < q := Nat.cast_pos.mpr hq.pos
    have h1 : (r : ℤ) < q := by
      rw [show (r : ℤ) = k % q from Int.toNat_of_nonneg (Int.emod_nonneg k hqpos.ne')]
      exact Int.emod_lt_of_pos k hqpos
    exact_mod_cast h1
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    rw [hr0, pow_zero] at hur
    exact canonicalSplitUnit_ne_one p q hp hq hdvd hur.symm
  have hbr_pow : (b ^ r) ^ q = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, ← hb, pow_orderOf_eq_one, one_pow]
  have hbr_ne1 : b ^ r ≠ 1 := by
    intro h1
    have hdvd_r : q ∣ r := hb ▸ orderOf_dvd_of_pow_eq_one h1
    have hle : q ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr_ne0) hdvd_r
    omega
  have hbr_ord : orderOf (b ^ r) = q := orderOf_eq_prime hbr_pow hbr_ne1
  have hdisj' : Subgroup.zpowers a ⊓ Subgroup.zpowers (b ^ r) = ⊥ := by
    rw [← le_bot_iff, ← hdisj]
    exact inf_le_inf_left _ (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers b) r))
  have hconj' : (b ^ r) * a * (b ^ r)⁻¹ = a ^ (ZMod.cast (u₀ : ZMod p) : ℤ) := by
    rw [pow_conj_eq_zpow_unit_pow hp ha hconj r, hur]
  exact ⟨(SplitMetacyclicGroup.mulEquivOfOrder hp.ne_zero hq.ne_zero
    (canonicalSplitUnit_pow_eq_one p q hp hq hdvd) ha hbr_ord hconj' hdisj' hcard).symm⟩

/-- For any primes $p, q$ with $q \mid p - 1$ and any unit $u \in (\mathbb{Z}/p\mathbb{Z})^\times$
of order $q$ (equivalently $u^q = 1$ and $u \neq 1$), `SplitMetacyclicGroup p q u hu` is
isomorphic to `Group.SmallOrder.NonAbelianPQ p q hp hq hdvd`. -/
theorem nonempty_mulEquiv_nonAbelianPQ_of_orderOf {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ p - 1) {u : (ZMod p)ˣ} (hu : u ^ q = 1) (hu_ne : u ≠ 1) :
    Nonempty (SplitMetacyclicGroup p q u hu ≃* NonAbelianPQ p q hp hq hdvd) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Finite (SplitMetacyclicGroup p q u hu) :=
    Nat.finite_of_card_ne_zero
      (by rw [SplitMetacyclicGroup.nat_card]; exact mul_ne_zero hp.ne_zero hq.ne_zero)
  have hconj : SplitMetacyclicGroup.s p q u hu * SplitMetacyclicGroup.a p q u hu *
      (SplitMetacyclicGroup.s p q u hu)⁻¹ =
      (SplitMetacyclicGroup.a p q u hu) ^ (ZMod.cast (u : ZMod p) : ℤ) := by
    rw [SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.conj_s_inl, mul_one, ← map_zpow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [zsmul_eq_mul]
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr <| by
    have hle : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd
    have hp1 : 1 < p := hp.one_lt
    omega
  have hdisj : Subgroup.zpowers (SplitMetacyclicGroup.a p q u hu) ⊓
      Subgroup.zpowers (SplitMetacyclicGroup.s p q u hu) = ⊥ :=
    (Subgroup.disjoint_of_coprime_natCard (by
      rw [Nat.card_zpowers, Nat.card_zpowers, SplitMetacyclicGroup.orderOf_a,
        SplitMetacyclicGroup.orderOf_s]
      exact hcop)).eq_bot
  obtain ⟨hdvd', ⟨e⟩⟩ := mulEquiv_nonAbelianPQ_of_generators hp hq
    (SplitMetacyclicGroup.nat_card p q u hu)
    (SplitMetacyclicGroup.orderOf_a p q u hu)
    (SplitMetacyclicGroup.orderOf_s p q u hu)
    hdisj (orderOf_eq_prime hu hu_ne) hconj
  exact ⟨e⟩

end SmallOrder

private lemma card_sylow_of_card_eq_mul_prime {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hcard : Nat.card G = p * q)
    (P : Sylow p G) : Nat.card (P : Subgroup G) = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul hp.ne_zero hq.ne_zero,
    FunLike.coe_add, Pi.add_apply, hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (fun hdvd ↦ by
      rcases (Nat.dvd_prime hq).mp hdvd with h1 | rfl <;> [exact hp.ne_one h1; exact hne rfl]),
    add_zero, pow_one]

/-- In a finite group $G$ of order $pq$ with $p, q$ prime and $q < p$, every Sylow $p$-subgroup
is normal. -/
theorem sylow_normal_of_card_eq_mul_prime {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) (hcard : Nat.card G = p * q)
    (P : Sylow p G) : P.Normal := by
  have : Fact p.Prime := ⟨hp⟩
  have hP_card : Nat.card (P : Subgroup G) = p :=
    card_sylow_of_card_eq_mul_prime hp hq hlt.ne' hcard P
  have hP_idx : (P : Subgroup G).index = q := by
    have hmul := (P : Subgroup G).card_mul_index
    rw [hP_card, hcard] at hmul
    exact Nat.mul_left_cancel hp.pos hmul
  have hsylow_dvd : Nat.card (Sylow p G) ∣ q := by
    rw [P.card_eq_index_normalizer, ← hP_idx]
    exact Subgroup.index_dvd_of_le Subgroup.le_normalizer
  have hsylow_one : Nat.card (Sylow p G) = 1 := by
    rcases (Nat.dvd_prime hq).mp hsylow_dvd with h1 | hq_eq
    · exact h1
    · exfalso
      have hmod := card_sylow_modEq_one p G
      rw [hq_eq] at hmod
      have hrem : q % p = 1 % p := hmod
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp.one_lt] at hrem
      exact hq.ne_one hrem
  have : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hsylow_one.le
  exact Sylow.normal_of_subsingleton P

/-- **Classification of finite groups of order $pq$**: every finite group $G$ of cardinality $pq$
($p, q$ prime, $q < p$) is isomorphic either to the cyclic group `Multiplicative (ZMod (p * q))` or
(when $q \mid p - 1$) to `Group.SmallOrder.NonAbelianPQ p q hp hq hdvd`. -/
theorem mulEquiv_zmod_or_nonAbelianPQ_of_card_eq_mul_prime {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) (hcard : Nat.card G = p * q) :
    Nonempty (G ≃* Multiplicative (ZMod (p * q))) ∨
      ∃ hdvd : q ∣ p - 1, Nonempty (G ≃* SmallOrder.NonAbelianPQ p q hp hq hdvd) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
  have hP_norm : P.Normal := sylow_normal_of_card_eq_mul_prime hp hq hlt hcard P
  have hP_card : Nat.card (P : Subgroup G) = p :=
    card_sylow_of_card_eq_mul_prime hp hq hlt.ne' hcard P
  have hQ_card : Nat.card (Q : Subgroup G) = q :=
    card_sylow_of_card_eq_mul_prime hq hp hlt.ne (mul_comm p q ▸ hcard) Q
  have hP_cyc : IsCyclic P := isCyclic_of_prime_card hP_card
  have hQ_cyc : IsCyclic Q := isCyclic_of_prime_card hQ_card
  obtain ⟨a₀, ha₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
  obtain ⟨b₀, hb₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Q)
  let a : G := a₀
  let b : G := b₀
  have ha : orderOf a = p := (Subgroup.orderOf_coe a₀).trans (ha₀.trans hP_card)
  have hb : orderOf b = q := (Subgroup.orderOf_coe b₀).trans (hb₀.trans hQ_card)
  have hP_eq : Subgroup.zpowers a = (P : Subgroup G) :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr a₀.prop) (by
      rw [Nat.card_zpowers, ha, hP_card])
  have hQ_eq : Subgroup.zpowers b = (Q : Subgroup G) :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr b₀.prop) (by
      rw [Nat.card_zpowers, hb, hQ_card])
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hlt.ne'
  have hdisj : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ :=
    (Subgroup.disjoint_of_coprime_natCard (by
      rw [Nat.card_zpowers, Nat.card_zpowers, ha, hb]
      exact hcop)).eq_bot
  have hconj_mem : b * a * b⁻¹ ∈ Subgroup.zpowers a := by
    rw [hP_eq]
    exact hP_norm.conj_mem a a₀.prop b
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj_mem
  have hk_ne : (k : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h0
    have ha1 : a ^ k = 1 := orderOf_dvd_iff_zpow_eq_one.mp (ha ▸ hdvd)
    rw [ha1] at hk
    have ha_one : a = 1 := by
      calc a = b⁻¹ * (b * a * b⁻¹) * b := by group
        _ = b⁻¹ * 1 * b := by rw [hk]
        _ = 1 := by group
    rw [ha_one, orderOf_one] at ha
    exact hp.ne_one ha.symm
  let u : (ZMod p)ˣ := Units.mk0 (k : ZMod p) hk_ne
  have hconj : b * a * b⁻¹ = a ^ (ZMod.cast (u : ZMod p) : ℤ) := by
    rw [← hk, eq_comm, zpow_eq_zpow_iff_modEq, ha, ← ZMod.intCast_eq_intCast_iff]
    simp [u]
  have hu_pow : u ^ q = 1 := by
    have hpow := SmallOrder.pow_conj_eq_zpow_unit_pow hp ha hconj q
    have hbq : b ^ q = 1 := hb ▸ pow_orderOf_eq_one b
    rw [hbq, one_mul, inv_one, mul_one] at hpow
    nth_rw 1 [← zpow_one a] at hpow
    rw [zpow_eq_zpow_iff_modEq, ha, ← ZMod.intCast_eq_intCast_iff] at hpow
    rw [Int.cast_one, ZMod.intCast_zmod_cast] at hpow
    exact Units.ext hpow.symm
  by_cases hu1 : u = 1
  · left
    have hcomm : Commute a b := by
      have : Fact (1 < p) := ⟨hp.one_lt⟩
      rw [hu1, Units.val_one, ZMod.cast_eq_val, ZMod.val_one, Nat.cast_one, zpow_one] at hconj
      exact (mul_inv_eq_iff_eq_mul.mp hconj).symm
    have hab_ord : orderOf (a * b) = p * q := by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; exact hcop), ha, hb]
    have hcyc : IsCyclic G := isCyclic_of_orderOf_eq_card (a * b) (hab_ord.trans hcard.symm)
    have hcongr : Multiplicative (ZMod (Nat.card G)) ≃* Multiplicative (ZMod (p * q)) :=
      hcard ▸ MulEquiv.refl _
    exact ⟨(zmodCyclicMulEquiv hcyc).symm.trans hcongr⟩
  · right
    have hu_ord : orderOf u = q := orderOf_eq_prime hu_pow hu1
    exact SmallOrder.mulEquiv_nonAbelianPQ_of_generators hp hq hcard ha hb hdisj hu_ord hconj

/-- If $p > q$ are primes with $q \nmid p - 1$, every finite group of order $pq$ is isomorphic to
`Multiplicative (ZMod (p * q))`. -/
theorem mulEquiv_zmod_of_card_eq_mul_prime_of_not_dvd {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) (hnot : ¬ q ∣ p - 1)
    (hcard : Nat.card G = p * q) :
    Nonempty (G ≃* Multiplicative (ZMod (p * q))) := by
  rcases mulEquiv_zmod_or_nonAbelianPQ_of_card_eq_mul_prime hp hq hlt hcard with
    hcyc | ⟨hdvd, _⟩
  · exact hcyc
  · exact absurd hdvd hnot

/-- If $p > q$ are primes with $q \nmid p - 1$, every finite group of order $pq$ is cyclic. -/
theorem isCyclic_of_card_eq_mul_prime_of_not_dvd {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) (hnot : ¬ q ∣ p - 1)
    (hcard : Nat.card G = p * q) : IsCyclic G := by
  obtain ⟨e⟩ := mulEquiv_zmod_of_card_eq_mul_prime_of_not_dvd hp hq hlt hnot hcard
  exact isCyclic_of_surjective e.symm e.symm.surjective

/-! ### 4. Concrete Small-Order Witnesses -/

namespace SmallOrder

/-- Concrete witness: `Equiv.Perm (Fin 3)` has cardinality $3 \cdot 2 = 6$. -/
theorem natCard_perm_fin_three : Nat.card (Equiv.Perm (Fin 3)) = 3 * 2 := by
  rw [Nat.card_perm, Nat.card_fin]
  decide

/-- Concrete witness: `Equiv.Perm (Fin 3)` is non-commutative. -/
theorem not_isMulCommutative_perm_fin_three : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := by
  intro h
  have hcomm : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
      Equiv.swap 1 2 * Equiv.swap 0 1 := mul_comm' _ _
  exact absurd (DFunLike.congr_fun hcomm 0) (by decide)

/-- Concrete witness: `Equiv.Perm (Fin 3)` is isomorphic to
`Group.SmallOrder.NonAbelianPQ 3 2 ...`. -/
theorem nonempty_mulEquiv_perm_fin_three_nonAbelianPQ :
    Nonempty (Equiv.Perm (Fin 3) ≃*
      NonAbelianPQ 3 2 Nat.prime_three Nat.prime_two (by decide)) := by
  rcases mulEquiv_zmod_or_nonAbelianPQ_of_card_eq_mul_prime Nat.prime_three Nat.prime_two
      (by decide) natCard_perm_fin_three with h | ⟨_, he⟩
  · exfalso
    obtain ⟨e⟩ := h
    refine not_isMulCommutative_perm_fin_three ⟨⟨fun x y ↦ ?_⟩⟩
    exact e.injective (by rw [map_mul, map_mul]; exact mul_comm _ _)
  · exact he

/-- Concrete separation witness: `Equiv.Perm (Fin 3)` is not isomorphic to
`Multiplicative (ZMod (3 * 2))`. -/
theorem not_nonempty_mulEquiv_perm_fin_three_zmod_six :
    ¬ Nonempty (Equiv.Perm (Fin 3) ≃* Multiplicative (ZMod (3 * 2))) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_perm_fin_three_nonAbelianPQ
  intro ⟨e'⟩
  exact not_nonempty_mulEquiv_zmod_nonAbelianPQ 3 2 Nat.prime_three Nat.prime_two (by decide)
    ⟨e.symm.trans e'⟩

/-- Concrete order-$4$ separation witness: `Multiplicative (ZMod 4)` and
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` are non-isomorphic groups of order $4$. -/
theorem not_nonempty_mulEquiv_zmod_four_prod_two :
    ¬ Nonempty (Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  not_nonempty_mulEquiv_zmod_sq_prod Nat.prime_two

/-- Concrete order-$4$ Klein-four classification witness: any finite group of cardinality $4$ in
which every element squares to `1` is isomorphic to
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
theorem mulEquiv_prod_zmod_two_of_card_eq_four_of_sq_eq_one {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 4) (hsq : ∀ x : G, x ^ 2 = 1) :
    Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  refine (nonempty_mulEquiv_iff_card_eq_of_sq_eq_one hsq ?_).mpr ?_
  · rintro ⟨y₁, y₂⟩
    exact Prod.ext
      (Multiplicative.toAdd.injective (by
        change Multiplicative.toAdd (y₁ ^ 2) = 0
        rw [toAdd_pow, ZModModule.char_nsmul_eq_zero]))
      (Multiplicative.toAdd.injective (by
        change Multiplicative.toAdd (y₂ ^ 2) = 0
        rw [toAdd_pow, ZModModule.char_nsmul_eq_zero]))
  · rw [hcard, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Concrete order-$15$ witness: `Multiplicative (ZMod (5 * 3))` is cyclic of order $5 \cdot 3$
with $3 \nmid 5 - 1$. -/
theorem witness_zmod_fifteen :
    Nat.card (Multiplicative (ZMod (5 * 3))) = 5 * 3 ∧ ¬ 3 ∣ 5 - 1 ∧
      IsCyclic (Multiplicative (ZMod (5 * 3))) := by
  refine ⟨by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod], by decide, ?_⟩
  infer_instance

/-- Concrete order-$15$ classification witness: every finite group of cardinality $15$ is
isomorphic to `Multiplicative (ZMod 15)`. -/
theorem mulEquiv_zmod_fifteen_of_card_eq {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 15) :
    Nonempty (G ≃* Multiplicative (ZMod 15)) :=
  mulEquiv_zmod_of_card_eq_mul_prime_of_not_dvd (p := 5) (q := 3) Nat.prime_five (by decide)
    (by decide) (by decide) hcard

/-- Concrete order-$15$ cyclicity witness: every finite group of cardinality $15$ is cyclic. -/
theorem isCyclic_of_card_eq_fifteen {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 15) : IsCyclic G :=
  isCyclic_of_card_eq_mul_prime_of_not_dvd (p := 5) (q := 3) Nat.prime_five (by decide)
    (by decide) (by decide) hcard

end SmallOrder

end Group

end
