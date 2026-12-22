/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
public import PaperLib.RepresentationTheory.BurnsideRing.BurnsideModule
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.GroupTheory.GroupAction.OfQuotient
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Group.Subgroup.Cover

/-!
# Radical Divisibility, Subgroup Möbius Invariance, Dress Congruences, and Hawkes–Isaacs–Özaydin

This module develops the order-theoretic and Burnside-theoretic machinery for the divisibility
theorem of Hawkes–Isaacs–Özaydin (1989, Theorem 4.5) on the Möbius function of the subgroup
lattice of a finite group $G$:
$[N_G(H) : H] \mid \mu(H, G) \cdot \mathrm{rad}([G : H [G, G]])$.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Radical divisibility (`UniqueFactorizationMonoid.radical`)**: product-quotient divisibility
   `Nat.radical_mul_dvd_mul_div_radical` and Euler-totient divisibility
   `Nat.dvd_totient_mul_radical_of_dvd` ($d \mid \varphi(d) \cdot \mathrm{rad}(m)$ whenever
   $d \mid m$ and $m \ne 0$).
2. **Conjugacy invariance and prime-index covers**: the conjugation order automorphism
   `Subgroup.orderIsoConj`, conjugacy invariance `Subgroup.mu_conj_eq` and
   `Subgroup.mu_eq_of_isConjugate` (via `OrderIso.mu_map`), and prime-relative-index evaluation
   `Subgroup.mu_eq_neg_one_of_relIndex_prime` (via `IncidenceAlgebra.mu_eq_neg_one_of_covBy`).
3. **Dress's Cauchy–Frobenius Burnside congruence**: identification of `[N_G(H) : H]` with
   `Nat.card H.WeylGroup` and the Burnside-ring divisibility
   `BurnsideRing.weylCard_dvd_sum_mark_sup_zpowers` obtained by acting with `K.WeylGroup` on
   `K`-fixed points of finite `G`-sets.
4. **Hawkes–Isaacs–Özaydin Theorem 4.5**: `OrbitType.weylCard_dvd_mu_mul_radical_index` and
   `Subgroup.relIndex_normalizer_dvd_mu_mul_radical_index`, proved in `ℤ` by downward induction on
   orbit types using Dress's congruence and the cyclic-quotient reduction.
5. **Non-vacuity and sharpness witnesses**: concrete checks for `Nat.dvd_totient_mul_radical_of_dvd`
   and explicit evaluation on $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$ showing $\mu(\bot, \top) = 3$,
   $[N_{S_3}(\bot) : \bot] = 6$, $\mathrm{rad}([S_3 : [S_3, S_3]]) = 2$, and sharpness ($6 \nmid
   3$).

## Main definitions

* `Subgroup.orderIsoConj`: pointwise conjugation by `g : G` as an order automorphism of
  `Subgroup G`.

## Main results

* `Nat.radical_mul_dvd_mul_div_radical`, `Nat.dvd_totient_mul_radical_of_dvd`: radical
  product-quotient and Euler-totient divisibility bounds.
* `Subgroup.orderIsoConj_def`, `Subgroup.orderIsoConj_apply`, `Subgroup.orderIsoConj_symm_apply`,
  `Subgroup.orderIsoConj_symm`, `Subgroup.mu_conj_eq`, `Subgroup.mu_eq_of_isConjugate`,
  `Subgroup.covBy_of_relIndex_prime`, `Subgroup.mu_eq_neg_one_of_relIndex_prime`: conjugacy
  invariance and prime-index evaluation on `Subgroup G`.
* `Subgroup.relIndex_normalizer_eq_weylCard`, `BurnsideRing.weylCard_dvd_sum_mark_sup_zpowers`:
  Weyl-group index identity and Dress's Cauchy–Frobenius Burnside congruence.
* `OrbitType.weylCard_dvd_mu_mul_radical_index`,
  `Subgroup.relIndex_normalizer_dvd_mu_mul_radical_index`: Hawkes–Isaacs–Özaydin Theorem 4.5 in
  orbit-type and subgroup forms.
* `Nat.radical_totient_witnesses`, `Subgroup.permFinThree_mobius_index_witness`: numerical
  radical/totient checks and non-vacuity/sharpness witness on `Equiv.Perm (Fin 3)`.

## References

* T. Hawkes, I. M. Isaacs, and M. Özaydin, *On the Möbius function of a finite group*,
  *Rocky Mountain J. Math.* **19** (1989), no. 4, 1003–1034, Theorem 4.5.
* A. Dress and E. Vallejo, *A simple proof for a result of Kratzer and Thévenaz concerning the
  embedding of the Burnside ring into its ghost ring*, *J. Algebra* **154** (1993), 356–359.
* [R. P. Stanley, *Enumerative Combinatorics*][stanley2012], Vol. 1, 2nd ed., Cambridge University
  Press, Cambridge, 2012, Ch. 3.
* [D. Gorenstein, *Finite Groups*][Gorenstein1968], AMS Chelsea Publishing **301**, American
  Mathematical Society, 2007 (reprint of 1968 ed.), ISBN 978-0-8218-4342-0.
* [G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*][hardy2008introduction],
  6th ed., Oxford University Press, 2008, ISBN 978-0-19-921986-5.
* Benjamín García, Alberto G. Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and
  cyclic fiber groups*, arXiv:2406.14513 (2024) (source licensed under CC BY 4.0).

## Tags

subgroup lattice, Mobius function, Burnside ring, Dress congruence, Hawkes-Isaacs-Ozaydin,
Weyl group, radical
-/

public section

open Finset UniqueFactorizationMonoid
open scoped Pointwise commutatorElement

/-! ### 1. Radical divisibility properties on natural numbers -/

namespace Nat

private lemma prime_dvd_radical_iff {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ∣ radical n ↔ p ∣ n := by
  have h1 : p ∣ radical n ↔ p ∈ (radical n).primeFactors :=
    ⟨fun hd ↦ Nat.mem_primeFactors.mpr ⟨hp, hd, radical_ne_zero⟩,
      fun hm ↦ (Nat.mem_primeFactors.mp hm).2.1⟩
  have h2 : p ∣ n ↔ p ∈ n.primeFactors :=
    ⟨fun hd ↦ Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩,
      fun hm ↦ (Nat.mem_primeFactors.mp hm).2.1⟩
  rw [h1, h2, Nat.primeFactors_radical]

/-- For nonzero `a, b : ℕ`,
`radical (a * b) ∣ a * (radical b / radical (Nat.gcd a b))`. -/
theorem radical_mul_dvd_mul_div_radical {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    radical (a * b) ∣ a * (radical b / radical (Nat.gcd a b)) := by
  have hmul : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors := Nat.primeFactors_mul ha hb
  have hgcd : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors :=
    Nat.primeFactors_gcd ha hb
  have hinter :
      radical (a * b) * radical (Nat.gcd a b) = radical a * radical b := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors,
      Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors,
      hmul, hgcd, Finset.prod_union_inter]
  have hdiv : radical (Nat.gcd a b) ∣ radical b :=
    radical_dvd_radical (Nat.gcd_dvd_right a b) hb
  have heq :
      radical (a * b) = radical a * (radical b / radical (Nat.gcd a b)) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.radical_pos (Nat.gcd a b))
    rw [hinter, mul_assoc, Nat.div_mul_cancel hdiv]
  rw [heq]
  exact Nat.mul_dvd_mul_right radical_dvd_self _

/-- If `d ∣ m` and `m ≠ 0`, then `d ∣ d.totient * radical m`. -/
theorem dvd_totient_mul_radical_of_dvd {d m : ℕ} (hd : d ∣ m) (hm : m ≠ 0) :
    d ∣ d.totient * radical m := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hd
  have htot0 : d.totient ≠ 0 := (Nat.totient_pos.mpr hd0.bot_lt).ne'
  have hprod0 : d.totient * radical m ≠ 0 := mul_ne_zero htot0 radical_ne_zero
  rw [← Nat.factorization_prime_le_iff_dvd hd0 hprod0]
  intro p hp
  by_cases hpd : p ∣ d
  · have hk : 1 ≤ d.factorization p := (hp.dvd_iff_one_le_factorization hd0).mp hpd
    have htot : p ^ (d.factorization p - 1) ∣ d.totient := by
      have h1 : p ^ (d.factorization p - 1) ∣ (p ^ d.factorization p).totient := by
        rw [Nat.totient_prime_pow hp hk]
        exact dvd_mul_right _ _
      exact h1.trans (Nat.totient_dvd_of_dvd (Nat.ordProj_dvd d p))
    have htot_le : d.factorization p - 1 ≤ d.totient.factorization p :=
      (hp.pow_dvd_iff_le_factorization htot0).mp htot
    have hm_le : 1 ≤ (radical m).factorization p :=
      (hp.dvd_iff_one_le_factorization radical_ne_zero).mp
        ((prime_dvd_radical_iff hp hm).mpr (hpd.trans hd))
    rw [Nat.factorization_mul htot0 radical_ne_zero, FunLike.coe_add, Pi.add_apply]
    omega
  · simp [Nat.factorization_eq_zero_of_not_dvd hpd]

end Nat

/-! ### 2. Conjugacy invariance and prime-index covering values on `Subgroup G` -/

namespace Subgroup

section ConjugacyAndCovers

variable {G : Type*} [Group G]

/-- Pointwise conjugation by `g : G` as an order automorphism of `Subgroup G`. -/
@[expose] def orderIsoConj (g : G) : Subgroup G ≃o Subgroup G where
  toFun H := MulAut.conj g • H
  invFun H := MulAut.conj g⁻¹ • H
  left_inv H := by simp [← mul_smul]
  right_inv H := by simp [← mul_smul]
  map_rel_iff' := Subgroup.pointwise_smul_le_pointwise_smul_iff

/-- Explicit structure unfolding of `Subgroup.orderIsoConj`. -/
theorem orderIsoConj_def (g : G) :
    orderIsoConj g =
      { toFun := fun H ↦ MulAut.conj g • H
        invFun := fun H ↦ MulAut.conj g⁻¹ • H
        left_inv := fun H ↦ by simp [← mul_smul]
        right_inv := fun H ↦ by simp [← mul_smul]
        map_rel_iff' := Subgroup.pointwise_smul_le_pointwise_smul_iff } :=
  rfl

/-- Applying `Subgroup.orderIsoConj g` conjugates a subgroup by `g`. -/
@[simp, grind =]
theorem orderIsoConj_apply (g : G) (H : Subgroup G) :
    orderIsoConj g H = MulAut.conj g • H :=
  rfl

/-- Applying `(Subgroup.orderIsoConj g).symm` conjugates a subgroup by `g⁻¹`. -/
@[simp, grind =]
theorem orderIsoConj_symm_apply (g : G) (H : Subgroup G) :
    (orderIsoConj g).symm H = MulAut.conj g⁻¹ • H :=
  rfl

/-- The inverse of `Subgroup.orderIsoConj g` is `Subgroup.orderIsoConj g⁻¹`. -/
@[simp]
theorem orderIsoConj_symm (g : G) :
    (orderIsoConj g).symm = orderIsoConj g⁻¹ := by
  ext H x
  rfl

/-- Simultaneous conjugation by `g : G` preserves `IncidenceAlgebra.mu ℤ` on `Subgroup G`. -/
theorem mu_conj_eq [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)]
    (g : G) (H K : Subgroup G) :
    IncidenceAlgebra.mu ℤ (MulAut.conj g • H) (MulAut.conj g • K) =
      IncidenceAlgebra.mu ℤ H K :=
  (orderIsoConj g).mu_map H K

/-- Conjugate subgroups have equal Möbius values `IncidenceAlgebra.mu ℤ H N` against any normal
subgroup `N` (in particular, `N = ⊤`). -/
theorem mu_eq_of_isConjugate [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)]
    {H₁ H₂ N : Subgroup G} [N.Normal] (h : IsConjugate H₁ H₂) :
    IncidenceAlgebra.mu ℤ H₁ N = IncidenceAlgebra.mu ℤ H₂ N := by
  rcases isConjugate_iff.mp h with ⟨g, rfl⟩
  rw [← mu_conj_eq g H₁ N, Normal.conj_smul_eq_self g N]

/-- If `K ≤ H` and `K.relIndex H` is prime, then `H` covers `K` in `Subgroup G`. -/
theorem covBy_of_relIndex_prime {K H : Subgroup G} (hle : K ≤ H) (hp : (K.relIndex H).Prime) :
    K ⋖ H :=
  (covBy_iff_isCoatom_subgroupOf hle).mpr (isCoatom_of_index_prime hp)

/-- If `K ≤ H` and `K.relIndex H` is prime, then `IncidenceAlgebra.mu ℤ K H = -1`. -/
theorem mu_eq_neg_one_of_relIndex_prime [LocallyFiniteOrder (Subgroup G)]
    [DecidableEq (Subgroup G)] {K H : Subgroup G} (hle : K ≤ H) (hp : (K.relIndex H).Prime) :
    IncidenceAlgebra.mu ℤ K H = -1 :=
  IncidenceAlgebra.mu_eq_neg_one_of_covBy ℤ (covBy_of_relIndex_prime hle hp)

end ConjugacyAndCovers

/-! ### 3. Dress's Cauchy–Frobenius Burnside Congruence -/

/-- The relative index `[N_G(H) : H]` equals the cardinality `Nat.card H.WeylGroup`. -/
@[simp, grind =]
theorem relIndex_normalizer_eq_weylCard {G : Type*} [Group G] (H : Subgroup G) :
    H.relIndex (Subgroup.normalizer (H : Set G)) = Nat.card H.WeylGroup :=
  rfl

end Subgroup

namespace BurnsideRing

section DressCongruence

private def fixedByWeylEquivFixedPoints {G X : Type*} [Group G] [MulAction G X]
    (K : Subgroup G) (w : K.WeylGroup) :
    MulAction.fixedBy
        (MulAction.fixedPoints ↥(K.subgroupOf (Subgroup.normalizer (K : Set G))) X) w ≃
      MulAction.fixedPoints ↥(K ⊔ Subgroup.zpowers (w.out : G)) X where
  toFun x := ⟨x.val.val, by
    rw [MulAction.mem_fixedPoints]
    rintro ⟨g, hg⟩
    have hstab : K ⊔ Subgroup.zpowers (w.out : G) ≤ MulAction.stabilizer G x.val.val := by
      refine sup_le ?_ ?_
      · intro k hk
        exact x.val.property ⟨⟨k, Subgroup.le_normalizer hk⟩, Subgroup.mem_subgroupOf.mpr hk⟩
      · rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff]
        have hx := x.property
        rw [MulAction.mem_fixedBy, ← MulAction.quotient_out_smul_fixedPoints] at hx
        exact congrArg Subtype.val hx
    exact hstab hg⟩
  invFun y := ⟨⟨y.val, by
    rintro ⟨⟨k, hkn⟩, hk⟩
    have hK : K ≤ MulAction.stabilizer G y.val := fun z hz ↦
      y.property ⟨z, (le_sup_left : K ≤ K ⊔ Subgroup.zpowers (w.out : G)) hz⟩
    exact hK (Subgroup.mem_subgroupOf.mp hk)⟩, by
    rw [MulAction.mem_fixedBy, ← MulAction.quotient_out_smul_fixedPoints]
    refine Subtype.ext ?_
    have hz : Subgroup.zpowers (w.out : G) ≤ MulAction.stabilizer G y.val := fun z hzp ↦
      y.property ⟨z, (le_sup_right : Subgroup.zpowers (w.out : G) ≤
          K ⊔ Subgroup.zpowers (w.out : G)) hzp⟩
    exact hz (Subgroup.mem_zpowers (w.out : G))⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem weylCard_dvd_sum_mark_sup_zpowers_action {G X : Type*} [Group G]
    [MulAction G X] [Finite X] (K : Subgroup G) [Fintype K.WeylGroup] :
    Nat.card K.WeylGroup ∣
      ∑ w : K.WeylGroup, MulAction.mark (K ⊔ Subgroup.zpowers (w.out : G)) X := by
  classical
  let KN := K.subgroupOf (Subgroup.normalizer (K : Set G))
  let Y := MulAction.fixedPoints ↥KN X
  let _ : Fintype X := Fintype.ofFinite X
  let _ : ∀ w : K.WeylGroup, Fintype (MulAction.fixedBy Y w) := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient K.WeylGroup Y) := Fintype.ofFinite _
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group K.WeylGroup Y
  have hsum :
      ∑ w : K.WeylGroup, Fintype.card (MulAction.fixedBy Y w) =
        ∑ w : K.WeylGroup, MulAction.mark (K ⊔ Subgroup.zpowers (w.out : G)) X := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (fixedByWeylEquivFixedPoints K w),
      MulAction.mark_def]
  rw [hsum, ← Nat.card_eq_fintype_card (α := K.WeylGroup)] at hburn
  exact ⟨Fintype.card (MulAction.orbitRel.Quotient K.WeylGroup Y), by rw [hburn, mul_comm]⟩

/-- **Dress's Cauchy–Frobenius Burnside congruence**: for any finite group `G`, subgroup `K ≤ G`,
and Burnside module element `a : BurnsideRing G`, `|W(K)|` divides
`∑ w : K.WeylGroup, BurnsideRing.mark (OrbitType.mk (K ⊔ Subgroup.zpowers (w.out : G))) a`. -/
theorem weylCard_dvd_sum_mark_sup_zpowers {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [Fintype K.WeylGroup] (a : BurnsideRing G) :
    (Nat.card K.WeylGroup : ℤ) ∣
      ∑ w : K.WeylGroup,
        BurnsideRing.mark (OrbitType.mk (K ⊔ Subgroup.zpowers (w.out : G))) a := by
  have hbasis : ∀ oM : OrbitType G,
      (Nat.card K.WeylGroup : ℤ) ∣
        ∑ w : K.WeylGroup,
          BurnsideRing.mark (OrbitType.mk (K ⊔ Subgroup.zpowers (w.out : G)))
            (BurnsideRing.basis oM) := by
    intro oM
    have hdvd := weylCard_dvd_sum_mark_sup_zpowers_action (X := G ⧸ oM.out) K
    have heq :
        ((∑ w : K.WeylGroup,
            MulAction.mark (K ⊔ Subgroup.zpowers (w.out : G)) (G ⧸ oM.out) : ℕ) : ℤ) =
          ∑ w : K.WeylGroup,
            BurnsideRing.mark (OrbitType.mk (K ⊔ Subgroup.zpowers (w.out : G)))
              (BurnsideRing.basis oM) := by
      push_cast
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← MulAction.card_fixedPointsSet_eq_mark,
        MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard,
        OrbitType.mk_out, Nat.cast_mul, BurnsideRing.mark_basis]
    rw [← heq]
    exact Int.natCast_dvd_natCast.mpr hdvd
  have hdecomp :
      ∑ w : K.WeylGroup,
          BurnsideRing.mark (OrbitType.mk (K ⊔ Subgroup.zpowers (w.out : G))) a =
        ∑ oM ∈ a.support, a.coeff oM *
          ∑ w : K.WeylGroup,
            BurnsideRing.mark (OrbitType.mk (K ⊔ Subgroup.zpowers (w.out : G)))
              (BurnsideRing.basis oM) := by
    have hsum1 :
        ∑ w : K.WeylGroup,
            BurnsideRing.mark (OrbitType.mk (K ⊔ Subgroup.zpowers (w.out : G))) a =
          ∑ w : K.WeylGroup, ∑ oM ∈ a.support,
            a.coeff oM *
              BurnsideRing.mark (OrbitType.mk (K ⊔ Subgroup.zpowers (w.out : G)))
                (BurnsideRing.basis oM) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      conv_lhs => rw [← BurnsideRing.sum_support_coeff_smul_basis a]
      simp only [map_sum, BurnsideRing.mark_zsmul]
    rw [hsum1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun oM _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hdecomp]
  exact Finset.dvd_sum fun oM _ ↦ dvd_mul_of_dvd_right (hbasis oM) _

end DressCongruence

end BurnsideRing

/-! ### 4. Hawkes–Isaacs–Özaydin Theorem 4.5 -/

section HawkesIsaacsOzaydin

private lemma orbitType_downward_induction {G : Type*} [Group G] [Finite G]
    {P : OrbitType G → Prop} (h : ∀ o, (∀ oM, o < oM → P oM) → P o) (o : OrbitType G) : P o := by
  suffices ∀ n, ∀ o : OrbitType G, Nat.card G - o.card = n → P o from this _ o rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine fun o hn ↦ h o fun oM hoM ↦ ih (Nat.card G - oM.card) ?_ oM rfl
    have := OrbitType.card_lt_of_lt hoM
    have := OrbitType.card_le_card_group oM
    omega

private lemma orbitType_lt_mk_of_lt {G : Type*} [Group G] [Finite G]
    (oK : OrbitType G) {M' : Subgroup G} (hlt : oK.out < M') : oK < OrbitType.mk M' := by
  have hle_ot : oK ≤ OrbitType.mk M' := by
    rw [← OrbitType.mk_out oK]
    exact OrbitType.mk_le_mk_iff.mpr ⟨1, by simpa using hlt.le⟩
  refine lt_of_le_of_ne hle_ot fun hEq ↦ ?_
  have hEq' : OrbitType.mk M' = OrbitType.mk oK.out := hEq.symm.trans (OrbitType.mk_out oK).symm
  have hcard : Nat.card M' = Nat.card oK.out := (OrbitType.mk_eq_mk_iff.mp hEq').card_eq
  exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le hcard.le)

private lemma mark_a_gt_eval {G : Type*} [Group G] [Finite G]
    [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)]
    (oK : OrbitType G) (hoK_lt : oK < ⊤) (D : ℤ)
    (ih : ∀ oM : OrbitType G, oK < oM → (oM.weylCard : ℤ) ∣ D * IncidenceAlgebra.mu ℤ oM.out ⊤)
    {L : Subgroup G} (hKL : oK.out ≤ L) :
    let K := oK.out
    let c : OrbitType G → ℤ := fun oM ↦
      @ite ℤ (oK < oM) (Classical.propDecidable _)
        ((D * IncidenceAlgebra.mu ℤ oM.out ⊤) / (oM.weylCard : ℤ)) 0
    let a_gt : BurnsideRing G := ⟨Finsupp.equivFunOnFinite.symm c⟩
    BurnsideRing.mark (OrbitType.mk L) a_gt =
      if L = ⊤ then D else if L = K then -(D * IncidenceAlgebra.mu ℤ K ⊤) else 0 := by
  classical
  intro K c a_gt
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ by
    apply hoK_lt.ne
    rw [← OrbitType.mk_out oK]
    change OrbitType.mk K = ⊤
    rw [htop, OrbitType.top_def]
  have ha_coeff : ∀ oM, a_gt.coeff oM = c oM := fun _ ↦ rfl
  have hmul : ∀ oM : OrbitType G, oK < oM →
      a_gt.coeff oM * (oM.weylCard : ℤ) = D * IncidenceAlgebra.mu ℤ oM.out ⊤ := by
    intro oM hoM
    rw [ha_coeff]
    dsimp only [c]
    simp only [hoM, ↓reduceIte]
    exact Int.ediv_mul_cancel (ih oM hoM)
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  have hmark :
      BurnsideRing.mark (OrbitType.mk L) a_gt =
        ∑ oM ∈ Finset.univ.filter (oK < ·),
          (D * IncidenceAlgebra.mu ℤ oM.out ⊤) *
            (OrbitType.subconjugateCount (OrbitType.mk L) oM : ℤ) := by
    rw [BurnsideRing.mark_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (oK < ·)]
    have hzero :
        (∑ oM ∈ Finset.univ.filter (fun x ↦ ¬ oK < x),
          a_gt.coeff oM * (OrbitType.subconjugateCount (OrbitType.mk L) oM : ℤ) *
            (oM.weylCard : ℤ)) = 0 :=
      Finset.sum_eq_zero fun oM hoM ↦ by
        have hnot : ¬ (oK < oM) := (Finset.mem_filter.mp hoM).2
        simp [ha_coeff, c, hnot]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun oM hoM ↦ ?_
    rw [mul_right_comm, hmul oM (Finset.mem_filter.mp hoM).2]
  have hfib :
      ∑ oM ∈ Finset.univ.filter (oK < ·),
          (D * IncidenceAlgebra.mu ℤ oM.out ⊤) *
            (OrbitType.subconjugateCount (OrbitType.mk L) oM : ℤ) =
        ∑ oM ∈ Finset.univ.filter (oK < ·),
          ∑ M' ∈ (Icc L ⊤).filter (fun M' : Subgroup G ↦ OrbitType.mk M' = oM),
            D * IncidenceAlgebra.mu ℤ M' ⊤ := by
    refine Finset.sum_congr rfl fun oM _ ↦ ?_
    have hcongr :
        ∑ M' ∈ (Icc L ⊤).filter (fun M' : Subgroup G ↦ OrbitType.mk M' = oM),
            D * IncidenceAlgebra.mu ℤ M' ⊤ =
          ∑ _M' ∈ (Icc L ⊤).filter (fun M' : Subgroup G ↦ OrbitType.mk M' = oM),
            D * IncidenceAlgebra.mu ℤ oM.out ⊤ := by
      refine Finset.sum_congr rfl fun M' hM' ↦ ?_
      have hconj : Subgroup.IsConjugate oM.out M' :=
        OrbitType.mk_eq_mk_iff.mp ((OrbitType.mk_out oM).trans (Finset.mem_filter.mp hM').2.symm)
      rw [Subgroup.mu_eq_of_isConjugate hconj]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm, OrbitType.subconjugateCount_mk,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    exact congrArg Finset.card (Finset.ext fun M' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Icc, le_top, and_true]
      tauto)
  rw [hmark, hfib]
  by_cases hLK : L = K
  · subst hLK
    have hsplit :
        ∑ oM ∈ Finset.univ.filter (oK < ·),
            ∑ M' ∈ (Icc K ⊤).filter (fun M' : Subgroup G ↦ OrbitType.mk M' = oM),
              D * IncidenceAlgebra.mu ℤ M' ⊤ =
          ∑ M' ∈ Ioc K ⊤, D * IncidenceAlgebra.mu ℤ M' ⊤ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := OrbitType.mk)
        (t := Finset.univ.filter (oK < ·)) (s := Ioc K ⊤)
        (fun M' hM' ↦ by simpa using orbitType_lt_mk_of_lt oK (mem_Ioc.mp hM').1)]
      refine Finset.sum_congr rfl fun oM hoM ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext M'
      simp only [Finset.mem_filter, mem_Icc, mem_Ioc, le_top, and_true]
      refine ⟨fun ⟨hKM', hmk⟩ ↦ ⟨lt_of_le_of_ne hKM' fun hEq ↦ (Finset.mem_filter.mp hoM).2.ne ?_,
        hmk⟩, fun ⟨hKM', hmk⟩ ↦ ⟨hKM'.le, hmk⟩⟩
      have hEq' : K = M' := hEq
      rw [← hmk, ← hEq']
      exact (OrbitType.mk_out oK).symm
    rw [hsplit, ite_eq_right hK_ne_top]
    simp only [↓reduceIte, ← Finset.mul_sum, IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne hK_ne_top,
      mul_neg, neg_neg]
  · have hK_lt_L : K < L := lt_of_le_of_ne hKL (Ne.symm hLK)
    have hfull :
        ∑ oM ∈ Finset.univ.filter (oK < ·),
            ∑ M' ∈ (Icc L ⊤).filter (fun M' : Subgroup G ↦ OrbitType.mk M' = oM),
              D * IncidenceAlgebra.mu ℤ M' ⊤ =
          ∑ M' ∈ Icc L ⊤, D * IncidenceAlgebra.mu ℤ M' ⊤ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := OrbitType.mk)
        (t := Finset.univ.filter (oK < ·)) (s := Icc L ⊤) (fun M' hM' ↦ by
          simpa using orbitType_lt_mk_of_lt oK (lt_of_lt_of_le hK_lt_L (mem_Icc.mp hM').1))]
    rw [hfull, ← Finset.mul_sum, IncidenceAlgebra.sum_Icc_mu_left]
    split_ifs <;> simp

private lemma sup_zpowers_out_eq_top_iff {G : Type*} [Group G] {K : Subgroup G}
    [K.Normal] (w : K.WeylGroup) :
    K ⊔ Subgroup.zpowers (w.out : G) = ⊤ ↔ Subgroup.zpowers w = ⊤ := by
  let e : K.WeylGroup ≃* G ⧸ K := K.normalizerQuotientEquivQuotientOfNormal
  let π := QuotientGroup.mk' K
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective K
  have hew : e w = π (w.out : G) := by
    conv_lhs => rw [← QuotientGroup.out_eq' w]
    exact K.normalizerQuotientEquivQuotientOfNormal_mk w.out
  have hmap : (K ⊔ Subgroup.zpowers (w.out : G)).map π = Subgroup.zpowers (e w) := by
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq,
      MonoidHom.map_zpowers, ← hew]
  have htop1 :
      K ⊔ Subgroup.zpowers (w.out : G) = ⊤ ↔
        (K ⊔ Subgroup.zpowers (w.out : G)).map π = ⊤ := by
    refine ⟨fun h ↦ h ▸ Subgroup.map_top_of_surjective π hsurj, fun h ↦ ?_⟩
    have hcom := Subgroup.comap_map_eq_self (f := π)
      (H := K ⊔ Subgroup.zpowers (w.out : G))
      (by rw [QuotientGroup.ker_mk']; exact le_sup_left)
    rw [← hcom, h, Subgroup.comap_top]
  have htop2 : Subgroup.zpowers (e w) = ⊤ ↔ Subgroup.zpowers w = ⊤ := by
    change Subgroup.zpowers ((e : K.WeylGroup →* G ⧸ K) w) = ⊤ ↔ Subgroup.zpowers w = ⊤
    rw [← MonoidHom.map_zpowers]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Subgroup.map_top_of_surjective _ e.surjective⟩
    have hker : (e : K.WeylGroup →* G ⧸ K).ker = ⊥ :=
      (MonoidHom.ker_eq_bot_iff _).mpr e.injective
    have hcom := Subgroup.comap_map_eq_self (f := (e : K.WeylGroup →* G ⧸ K))
      (H := Subgroup.zpowers w) (hker.symm ▸ bot_le)
    rw [← hcom, h, Subgroup.comap_top]
  exact htop1.trans (by rw [hmap]; exact htop2)

private lemma weylCard_dvd_of_exists_sup_zpowers_eq_top {G : Type*} [Group G] [Finite G]
    [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)]
    {H : Subgroup G} (oK : OrbitType G) (hoK_lt : oK < ⊤) (hoK_ge : OrbitType.mk H ≤ oK)
    [Fintype oK.out.WeylGroup] (a_gt : BurnsideRing G)
    (hdvd_sum : (oK.weylCard : ℤ) ∣ ∑ w : oK.out.WeylGroup,
      BurnsideRing.mark (OrbitType.mk (oK.out ⊔ Subgroup.zpowers (w.out : G))) a_gt)
    (htop_val : ∀ w : oK.out.WeylGroup, oK.out ⊔ Subgroup.zpowers (w.out : G) = ⊤ →
      BurnsideRing.mark (OrbitType.mk (oK.out ⊔ Subgroup.zpowers (w.out : G))) a_gt =
        (radical (H ⊔ _root_.commutator G).index : ℤ))
    (h1_val :
      BurnsideRing.mark (OrbitType.mk (oK.out ⊔ Subgroup.zpowers ((1 : oK.out.WeylGroup).out : G)))
        a_gt = -((radical (H ⊔ _root_.commutator G).index : ℤ) * IncidenceAlgebra.mu ℤ oK.out ⊤))
    (hother_val : ∀ w : oK.out.WeylGroup, oK.out ⊔ Subgroup.zpowers (w.out : G) ≠ ⊤ → w ≠ 1 →
      BurnsideRing.mark (OrbitType.mk (oK.out ⊔ Subgroup.zpowers (w.out : G))) a_gt = 0)
    (hexists : ∃ w₀ : oK.out.WeylGroup, oK.out ⊔ Subgroup.zpowers (w₀.out : G) = ⊤) :
    (oK.weylCard : ℤ) ∣
      (radical (H ⊔ _root_.commutator G).index : ℤ) * IncidenceAlgebra.mu ℤ oK.out ⊤ := by
  classical
  let K : Subgroup G := oK.out
  let D : ℤ := (radical (H ⊔ _root_.commutator G).index : ℤ)
  have hK_weyl : oK.weylCard = Nat.card K.WeylGroup := by
    rw [← OrbitType.weylCard_mk K, OrbitType.mk_out]
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ hoK_lt.ne ((OrbitType.mk_out oK).symm.trans
    (by change OrbitType.mk K = ⊤; rw [htop, OrbitType.top_def]))
  obtain ⟨w₀, hw₀⟩ := hexists
  have hK_norm : K.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hw₀]
    exact sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr w₀.out.property)
  let e : K.WeylGroup ≃* G ⧸ K := K.normalizerQuotientEquivQuotientOfNormal
  have hcyc_weyl : IsCyclic K.WeylGroup :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨w₀, (sup_zpowers_out_eq_top_iff w₀).mp hw₀⟩
  have hcyc_quot : IsCyclic (G ⧸ K) := e.isCyclic.mp hcyc_weyl
  have hcomm_le : _root_.commutator G ≤ K :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp (inferInstance : IsMulCommutative _)
  have hH_le_K : H ≤ K := by
    have hoH_le : OrbitType.mk H ≤ OrbitType.mk K := by
      simpa [K, OrbitType.mk_out] using hoK_ge
    rcases OrbitType.mk_le_mk_iff.mp hoH_le with ⟨g, hg⟩
    have hsub := Subgroup.pointwise_smul_subset_iff.mp hg
    rw [← map_inv, Subgroup.Normal.conj_smul_eq_self] at hsub
    exact hsub
  have hcard_weyl_eq_index : Nat.card K.WeylGroup = K.index := by
    rw [Nat.card_congr e.toEquiv, Subgroup.index_eq_card]
  have hdvd_idx : Nat.card K.WeylGroup ∣ (H ⊔ _root_.commutator G).index := by
    rw [hcard_weyl_eq_index]
    exact Subgroup.index_dvd_of_le (sup_le hH_le_K hcomm_le)
  have htot_dvd : (oK.weylCard : ℤ) ∣ (Nat.card K.WeylGroup).totient * D := by
    have h := Nat.dvd_totient_mul_radical_of_dvd hdvd_idx Subgroup.index_ne_zero_of_finite
    rw [hK_weyl]
    simpa [D] using Int.natCast_dvd_natCast.mpr h
  have h1_not_top : K ⊔ Subgroup.zpowers ((1 : K.WeylGroup).out : G) ≠ ⊤ := by
    intro h1
    rw [sup_zpowers_out_eq_top_iff 1, Subgroup.zpowers_one_eq_bot] at h1
    have hsub : Subsingleton K.WeylGroup := ⟨fun a b ↦ by
      have ha : a = 1 := Subgroup.mem_bot.mp (h1.symm ▸ Subgroup.mem_top a)
      have hb : b = 1 := Subgroup.mem_bot.mp (h1.symm ▸ Subgroup.mem_top b)
      exact ha.trans hb.symm⟩
    exact hK_ne_top (Subgroup.index_eq_one.mp
      (by rw [← hcard_weyl_eq_index]; exact Nat.card_unique))
  have hrew :
      ∑ w : K.WeylGroup,
          BurnsideRing.mark (OrbitType.mk (K ⊔ Subgroup.zpowers (w.out : G))) a_gt =
        ∑ w : K.WeylGroup, (if K ⊔ Subgroup.zpowers (w.out : G) = ⊤ then D else 0) +
        ∑ w : K.WeylGroup, (if w = 1 then -(D * IncidenceAlgebra.mu ℤ K ⊤) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases htop : K ⊔ Subgroup.zpowers (w.out : G) = ⊤
    · have hw1 : w ≠ 1 := fun h ↦ h1_not_top (h ▸ htop)
      rw [htop_val w htop]
      simp [htop, hw1, D]
    · by_cases hw1 : w = 1
      · subst hw1
        rw [h1_val]
        simp [htop, K, D]
      · rw [hother_val w htop hw1]
        simp [htop, hw1]
  have hsum1 :
      (∑ w : K.WeylGroup, if K ⊔ Subgroup.zpowers (w.out : G) = ⊤ then D else 0) =
        ((Nat.card K.WeylGroup).totient : ℤ) * D := by
    simp only [sup_zpowers_out_eq_top_iff, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    have hfilter :
        Finset.univ.filter (fun w : K.WeylGroup ↦ Subgroup.zpowers w = ⊤) =
          Finset.univ.filter (fun w : K.WeylGroup ↦ orderOf w = Fintype.card K.WeylGroup) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Nat.card_eq_fintype_card]
      exact ⟨_root_.orderOf_eq_card_of_zpowers_eq_top, fun ho ↦
        (Subgroup.zpowers w).card_eq_iff_eq_top.mp (by rw [Nat.card_zpowers, ho])⟩
    rw [hfilter, IsCyclic.card_orderOf_eq_totient dvd_rfl, Nat.card_eq_fintype_card]
    simp
  have hsum_eval :
      (∑ w : K.WeylGroup,
          BurnsideRing.mark (OrbitType.mk (K ⊔ Subgroup.zpowers (w.out : G))) a_gt) =
        ((Nat.card K.WeylGroup).totient : ℤ) * D - D * IncidenceAlgebra.mu ℤ K ⊤ := by
    rw [hrew, hsum1]
    simp [sub_eq_add_neg]
  rw [hsum_eval] at hdvd_sum
  simpa [K, D] using dvd_sub htot_dvd hdvd_sum

end HawkesIsaacsOzaydin

namespace OrbitType

/-- **Hawkes–Isaacs–Özaydin Theorem 4.5 (orbit-type form)**: in a finite group `G`, for any
subgroup `H ≤ G` and orbit type `oK ≥ (H)`, `oK.weylCard` divides
`IncidenceAlgebra.mu ℤ oK.out ⊤ * (radical (H ⊔ _root_.commutator G).index : ℤ)`. -/
theorem weylCard_dvd_mu_mul_radical_index {G : Type*} [Group G] [Finite G]
    [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)]
    {H : Subgroup G} {oK : OrbitType G} (hle : OrbitType.mk H ≤ oK) :
    (oK.weylCard : ℤ) ∣
      IncidenceAlgebra.mu ℤ oK.out ⊤ * (radical (H ⊔ _root_.commutator G).index : ℤ) := by
  classical
  let D : ℤ := (radical (H ⊔ _root_.commutator G).index : ℤ)
  have hmain : ∀ oK : OrbitType G, OrbitType.mk H ≤ oK →
      (oK.weylCard : ℤ) ∣ D * IncidenceAlgebra.mu ℤ oK.out ⊤ := by
    refine orbitType_downward_induction fun oK ih hoK_ge ↦ ?_
    rcases eq_or_lt_of_le (le_top : oK ≤ ⊤) with rfl | hoK_lt
    · simp
    · -- Step 1: construct the Burnside ring test element supported strictly above `oK`.
      let K : Subgroup G := oK.out
      let _ : Fintype K.WeylGroup := Fintype.ofFinite K.WeylGroup
      let c : OrbitType G → ℤ := fun oM ↦
        @ite ℤ (oK < oM) (Classical.propDecidable _)
          ((D * IncidenceAlgebra.mu ℤ oM.out ⊤) / (oM.weylCard : ℤ)) 0
      let a_gt : BurnsideRing G := ⟨Finsupp.equivFunOnFinite.symm c⟩
      have ih' : ∀ oM : OrbitType G, oK < oM →
          (oM.weylCard : ℤ) ∣ D * IncidenceAlgebra.mu ℤ oM.out ⊤ :=
        fun oM hoM ↦ ih oM hoM (hoK_ge.trans hoM.le)
      -- Step 2: evaluate Dress's congruence sum termwise on cyclic extensions `K ⊔ ⟨w⟩`.
      have hdvd_sum := BurnsideRing.weylCard_dvd_sum_mark_sup_zpowers K a_gt
      have hK_weyl : oK.weylCard = Nat.card K.WeylGroup := by
        rw [← OrbitType.weylCard_mk K, OrbitType.mk_out]
      rw [← hK_weyl] at hdvd_sum
      have hterm_eval : ∀ w : K.WeylGroup,
          BurnsideRing.mark (OrbitType.mk (K ⊔ Subgroup.zpowers (w.out : G))) a_gt =
            if K ⊔ Subgroup.zpowers (w.out : G) = ⊤ then D
            else if w = 1 then -(D * IncidenceAlgebra.mu ℤ K ⊤) else 0 := by
        intro w
        have hmark_w := mark_a_gt_eval oK hoK_lt D ih' (L := K ⊔ Subgroup.zpowers (w.out : G))
          le_sup_left
        dsimp only at hmark_w
        change BurnsideRing.mark (OrbitType.mk (K ⊔ Subgroup.zpowers (w.out : G))) a_gt =
            if K ⊔ Subgroup.zpowers (w.out : G) = ⊤ then D
            else if K ⊔ Subgroup.zpowers (w.out : G) = K then -(D * IncidenceAlgebra.mu ℤ K ⊤)
              else 0 at hmark_w
        have hsup_eq_K : K ⊔ Subgroup.zpowers (w.out : G) = K ↔ w = 1 := by
          rw [sup_eq_left, Subgroup.zpowers_le]
          have hw : w = Subgroup.WeylGroup.mk w.out := (QuotientGroup.out_eq' w).symm
          calc (w.out : G) ∈ K
              ↔ Subgroup.WeylGroup.mk w.out = 1 :=
                (K.normalizerQuotientMk_eq_one_iff w.out).symm
            _ ↔ w = 1 := by rw [← hw]
        rw [hmark_w]
        simp only [hsup_eq_K]
      -- Step 3: split on whether some cyclic extension `K ⊔ ⟨w₀⟩` reaches `⊤`.
      by_cases hexists : ∃ w₀ : K.WeylGroup, K ⊔ Subgroup.zpowers (w₀.out : G) = ⊤
      · refine weylCard_dvd_of_exists_sup_zpowers_eq_top oK hoK_lt hoK_ge a_gt hdvd_sum
          (fun w hw ↦ by simpa [K, D, hw] using hterm_eval w)
          ?_ (fun w hw1 hw2 ↦ by simpa [K, hw1, hw2] using hterm_eval w) hexists
        have h1 := hterm_eval 1
        by_cases htop1 : K ⊔ Subgroup.zpowers ((1 : K.WeylGroup).out : G) = ⊤
        · exfalso
          have hsup1 : K ⊔ Subgroup.zpowers ((1 : K.WeylGroup).out : G) = K := by
            rw [sup_eq_left, Subgroup.zpowers_le]
            exact (K.normalizerQuotientMk_eq_one_iff (1 : K.WeylGroup).out).mp
              (QuotientGroup.out_eq' (1 : K.WeylGroup))
          exact hoK_lt.ne ((OrbitType.mk_out oK).symm.trans (by
            change OrbitType.mk K = ⊤
            rw [← hsup1, htop1, OrbitType.top_def]))
        · simpa [K, D, htop1] using h1
      · push Not at hexists
        have hsum_eval :
            (∑ w : K.WeylGroup,
                BurnsideRing.mark (OrbitType.mk (K ⊔ Subgroup.zpowers (w.out : G))) a_gt) =
              -(D * IncidenceAlgebra.mu ℤ K ⊤) := by
          simp_rw [fun w ↦ (hterm_eval w).trans (by rw [ite_eq_right (hexists w)])]
          simp
        rw [hsum_eval] at hdvd_sum
        exact dvd_neg.mp hdvd_sum
  simpa [mul_comm, D] using hmain oK hle

end OrbitType

namespace Subgroup

/-- **Hawkes–Isaacs–Özaydin Theorem 4.5**: in a finite group `G`, for any subgroup `H ≤ G`,
`[N_G(H) : H]` divides `μ(H, G) * rad([G : H [G, G]])` in `ℤ`, where `rad([G : H [G, G]])` is the
radical (product of distinct prime divisors) of `[G : H [G, G]]`. -/
theorem relIndex_normalizer_dvd_mu_mul_radical_index {G : Type*} [Group G] [Finite G]
    [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)] (H : Subgroup G) :
    (H.relIndex (Subgroup.normalizer (H : Set G)) : ℤ) ∣
      IncidenceAlgebra.mu ℤ H ⊤ * (radical (H ⊔ _root_.commutator G).index : ℤ) := by
  have hdvd := OrbitType.weylCard_dvd_mu_mul_radical_index (H := H) (oK := OrbitType.mk H)
    le_rfl
  rw [OrbitType.weylCard_mk, ← relIndex_normalizer_eq_weylCard] at hdvd
  have hconj : IsConjugate (OrbitType.mk H).out H :=
    OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk H))
  rwa [mu_eq_of_isConjugate hconj] at hdvd

end Subgroup

/-! ### 5. Non-vacuity and sharpness witnesses -/

namespace Nat

/-- Concrete numerical witnesses for `UniqueFactorizationMonoid.radical` and
`Nat.dvd_totient_mul_radical_of_dvd`: evaluating `radical` at `0`, `1`, `12`, `72`, `30`, and
`45`, together with `12 ∣ φ(12) * radical 72`. -/
theorem radical_totient_witnesses :
    radical (0 : ℕ) = 1 ∧
      radical (1 : ℕ) = 1 ∧
      radical (12 : ℕ) = 6 ∧
      radical (72 : ℕ) = 6 ∧
      radical (30 : ℕ) = 30 ∧
      radical (45 : ℕ) = 15 ∧
      12 ∣ (12 : ℕ).totient * radical 72 := by
  have hprime : ∀ {p : ℕ}, p.Prime → radical p = p := fun hp ↦ by
    rw [Nat.radical_eq_prod_primeFactors, hp.primeFactors, Finset.prod_singleton]
  have h12 : radical (12 : ℕ) = 6 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
      radical_mul (Nat.coprime_iff_isRelPrime.mp (by decide)),
      radical_pow 2 (by decide), hprime Nat.prime_two, hprime Nat.prime_three]; norm_num
  have h72 : radical (72 : ℕ) = 6 := by
    rw [show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num,
      radical_mul (Nat.coprime_iff_isRelPrime.mp (by decide)),
      radical_pow 2 (by decide), radical_pow 3 (by decide),
      hprime Nat.prime_two, hprime Nat.prime_three]; norm_num
  have h30 : radical (30 : ℕ) = 30 := by
    rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num,
      radical_mul (Nat.coprime_iff_isRelPrime.mp (by decide)),
      radical_mul (Nat.coprime_iff_isRelPrime.mp (by decide)),
      hprime Nat.prime_two, hprime Nat.prime_three, hprime (by decide)]
  have h45 : radical (45 : ℕ) = 15 := by
    rw [show (45 : ℕ) = 3 ^ 2 * 5 by norm_num,
      radical_mul (Nat.coprime_iff_isRelPrime.mp (by decide)),
      radical_pow 3 (by decide), hprime Nat.prime_three, hprime (by decide)]; norm_num
  exact ⟨radical_zero, radical_one, h12, h72, h30, h45,
    dvd_totient_mul_radical_of_dvd (by decide : 12 ∣ 72) (by decide)⟩

end Nat

namespace Subgroup

private lemma card_zpowers_swap_finThree (i j : Fin 3) (hij : i ≠ j) :
    Nat.card (zpowers (Equiv.swap i j)) = 2 := by
  have hsq : Equiv.swap i j ^ 2 = 1 := by rw [sq, Equiv.swap_mul_self]
  have hne : Equiv.swap i j ≠ 1 := by
    intro h
    exact hij ((Equiv.ext_iff.mp h i).symm.trans (by simp))
  rw [Nat.card_zpowers, orderOf_eq_prime (hp := ⟨Nat.prime_two⟩) hsq hne]

/-- Non-vacuity and sharpness witness on $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$:
1. For $\bot \le S_3$, $[N_{S_3}(\bot) : \bot] = 6$, $\mu(\bot, \top) = 3$, and
   $\mathrm{rad}([S_3 : [S_3, S_3]]) = 2$, so Hawkes–Isaacs–Özaydin holds with exact equality
   $6 \mid 3 \cdot 2$, while $6 \nmid 3$ shows $\mathrm{rad}([G : H [G, G]])$ cannot be dropped.
2. For $[S_3, S_3] \trianglelefteq S_3$ (prime index $2$), $\mu([S_3, S_3], \top) = -1$ and
   $[N_{S_3}([S_3, S_3]) : [S_3, S_3]] = 2 \mid (-1) \cdot 2$. -/
theorem permFinThree_mobius_index_witness :
    let G := Equiv.Perm (Fin 3)
    let _ : DecidableEq (Subgroup G) := Classical.decEq (Subgroup G)
    let _ : DecidableLE (Subgroup G) := Classical.decRel _
    let _ : DecidableLT (Subgroup G) := Classical.decRel _
    let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
    let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
    (⊥ : Subgroup G).relIndex (normalizer ((⊥ : Subgroup G) : Set G)) = 6 ∧
      IncidenceAlgebra.mu ℤ (⊥ : Subgroup G) ⊤ = 3 ∧
      radical ((⊥ : Subgroup G) ⊔ _root_.commutator G).index = 2 ∧
      ¬ ((6 : ℤ) ∣ IncidenceAlgebra.mu ℤ (⊥ : Subgroup G) ⊤) ∧
      (_root_.commutator G).relIndex
        (normalizer ((_root_.commutator G : Subgroup G) : Set G)) = 2 ∧
      IncidenceAlgebra.mu ℤ (_root_.commutator G) ⊤ = -1 ∧
      radical ((_root_.commutator G) ⊔ _root_.commutator G).index = 2 := by
  intro G instDec instDecLE instDecLT instFin instLF
  have hcardG : Nat.card G = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  have hrelBot : (⊥ : Subgroup G).relIndex (normalizer ((⊥ : Subgroup G) : Set G)) = 6 := by
    rw [normalizer_eq_top, relIndex_top_right, index_bot, hcardG]
  let A3 : Subgroup G := _root_.commutator G
  let T01 : Subgroup G := zpowers (Equiv.swap (0 : Fin 3) 1)
  let T02 : Subgroup G := zpowers (Equiv.swap (0 : Fin 3) 2)
  let T12 : Subgroup G := zpowers (Equiv.swap (1 : Fin 3) 2)
  have hcard01 : Nat.card T01 = 2 := card_zpowers_swap_finThree 0 1 (by decide)
  have hcard02 : Nat.card T02 = 2 := card_zpowers_swap_finThree 0 2 (by decide)
  have hcard12 : Nat.card T12 = 2 := card_zpowers_swap_finThree 1 2 (by decide)
  let rot : G := ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 2⁆
  have hrot_mem : rot ∈ A3 := commutator_mem_commutator (mem_top _) (mem_top _)
  have hord_rot : orderOf rot = 3 := by
    have hpow : rot ^ 3 = 1 := by
      dsimp only [rot]; rw [commutatorElement_def]; decide
    have hne : rot ≠ 1 := by
      dsimp only [rot]; rw [commutatorElement_def]; decide
    have hdvd : orderOf rot ∣ 3 := orderOf_dvd_of_pow_eq_one hpow
    have hne1 : orderOf rot ≠ 1 := mt orderOf_eq_one_iff.mp hne
    exact (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left hne1
  have h3_dvd_A3 : 3 ∣ Nat.card A3 := by
    have hz : Nat.card (zpowers rot) = 3 := by rw [Nat.card_zpowers, hord_rot]
    nth_rw 1 [← hz]
    exact card_dvd_of_le (zpowers_le.mpr hrot_mem)
  have hA3_ne_top : A3 ≠ ⊤ := by
    intro htop
    have hmem : Equiv.swap (0 : Fin 3) 1 ∈ A3 := htop ▸ mem_top _
    have hle : A3 ≤ (Equiv.Perm.sign : G →* ℤˣ).ker := by
      rw [show A3 = _root_.commutator G from rfl, _root_.commutator_def, commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement]
      exact (Commute.all (Equiv.Perm.sign a) (Equiv.Perm.sign b)).commutator_eq
    have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = 1 := MonoidHom.mem_ker.mp (hle hmem)
    have hs' : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
    rw [hs'] at hs
    exact absurd hs (by decide)
  have hA3_dvd : Nat.card A3 ∣ 6 := hcardG ▸ A3.card_subgroup_dvd_card
  have hcardA3 : Nat.card A3 = 3 := by
    rcases h3_dvd_A3 with ⟨k, hk⟩
    have hle6 : 3 * k ≤ 6 := hk ▸ Nat.le_of_dvd (by decide) hA3_dvd
    have hne6 : 3 * k ≠ 6 :=
      fun h ↦ hA3_ne_top (A3.card_eq_iff_eq_top.mp (hk.trans h |>.trans hcardG.symm))
    have hk_pos : 0 < 3 * k := hk ▸ Nat.card_pos
    omega
  have hA3_idx : A3.index = 2 := by
    have h := A3.card_mul_index
    rw [hcardA3, hcardG] at h
    omega
  have hA3_rel : A3.relIndex (normalizer (A3 : Set G)) = 2 := by
    rw [normalizer_eq_top, relIndex_top_right, hA3_idx]
  have hA3_mu : IncidenceAlgebra.mu ℤ A3 ⊤ = -1 :=
    mu_eq_neg_one_of_relIndex_prime le_top
      (by rw [relIndex_top_right, hA3_idx]; exact Nat.prime_two)
  have hA3_sq : radical (A3 ⊔ A3).index = 2 := by
    rw [sup_idem, hA3_idx, Nat.radical_eq_prod_primeFactors, Nat.prime_two.primeFactors,
      Finset.prod_singleton]
  have hBot_sq : radical ((⊥ : Subgroup G) ⊔ A3).index = 2 := by
    rw [bot_sup_eq, hA3_idx, Nat.radical_eq_prod_primeFactors, Nat.prime_two.primeFactors,
      Finset.prod_singleton]
  have hz_ne : ∀ a b : G, a ≠ 1 → b ^ 2 = 1 → a ≠ b → zpowers a ≠ zpowers b := by
    intro a b ha hb hab hEq
    have hmem : a ∈ zpowers b := hEq ▸ mem_zpowers _
    rcases mem_zpowers_iff.mp hmem with ⟨k, hk⟩
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, ← two_mul, zpow_mul, zpow_two, ← sq, hb, one_zpow] at hk
      exact ha hk.symm
    · rw [hm, zpow_add, zpow_mul, zpow_two, ← sq, hb, one_zpow, one_mul, zpow_one] at hk
      exact hab hk.symm
  have hT01_ne_T02 : T01 ≠ T02 :=
    hz_ne _ _ (by decide) (by decide) (by decide)
  have hT01_ne_T12 : T01 ≠ T12 :=
    hz_ne _ _ (by decide) (by decide) (by decide)
  have hT02_ne_T12 : T02 ≠ T12 :=
    hz_ne _ _ (by decide) (by decide) (by decide)
  have hne_of_card : ∀ S₁ S₂ : Subgroup G, Nat.card S₁ ≠ Nat.card S₂ → S₁ ≠ S₂ :=
    fun _ _ hne h ↦ hne (congrArg (fun S : Subgroup G ↦ Nat.card S) h)
  have hsw : ∀ y : Equiv.Perm (Fin 3), y ≠ 1 → y ^ 2 = 1 →
      y = Equiv.swap 0 1 ∨ y = Equiv.swap 0 2 ∨ y = Equiv.swap 1 2 := by
    decide
  have hIoc : Ioc (⊥ : Subgroup G) ⊤ = {⊤, A3, T01, T02, T12} := by
    ext K
    simp only [mem_Ioc, le_top, and_true, Finset.mem_insert, Finset.mem_singleton,
      bot_lt_iff_ne_bot]
    constructor
    · intro hKne
      have hdvd : Nat.card K ∣ 6 := hcardG ▸ K.card_subgroup_dvd_card
      have hne1 : Nat.card K ≠ 1 := fun h ↦ hKne (K.card_eq_one.mp h)
      have hle6 : Nat.card K ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      have hdiv6 : ∀ c : Fin 7,
          (c : ℕ) ∣ 6 → (c : ℕ) ≠ 1 → (c : ℕ) = 2 ∨ (c : ℕ) = 3 ∨ (c : ℕ) = 6 := by
        decide
      have hcases : Nat.card K = 2 ∨ Nat.card K = 3 ∨ Nat.card K = 6 :=
        hdiv6 ⟨Nat.card K, Nat.lt_succ_of_le hle6⟩ hdvd hne1
      rcases hcases with h2 | h3 | h6
      · right; right
        have hnt : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨⟨x, hxK⟩, hxne⟩ := exists_ne (1 : K)
        have hx1 : x ≠ 1 := fun h ↦ hxne (Subtype.ext h)
        have hx_ord : orderOf (⟨x, hxK⟩ : K) ∣ 2 :=
          h2 ▸ _root_.orderOf_dvd_natCard (x := (⟨x, hxK⟩ : K))
        have hx2_sub : (⟨x, hxK⟩ : K) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hx_ord
        have hx2 : x ^ 2 = 1 := congrArg Subtype.val hx2_sub
        rcases hsw x hx1 hx2 with rfl | rfl | rfl
        · left; exact (eq_of_le_of_card_ge (zpowers_le.mpr hxK) (by rw [hcard01, h2])).symm
        · right; left
          exact (eq_of_le_of_card_ge (zpowers_le.mpr hxK) (by rw [hcard02, h2])).symm
        · right; right
          exact (eq_of_le_of_card_ge (zpowers_le.mpr hxK) (by rw [hcard12, h2])).symm
      · right; left
        have hidxK : K.index = 2 := by
          have h := K.card_mul_index
          rw [h3, hcardG] at h
          omega
        have hrot_sq : rot ^ 2 ∈ K := K.sq_mem_of_index_two hidxK rot
        have hrot_eq : (rot ^ 2) ^ 2 = rot := by
          dsimp only [rot]; rw [commutatorElement_def]; decide
        have hrotK : rot ∈ K := hrot_eq ▸ K.pow_mem hrot_sq 2
        have hz_card : Nat.card (zpowers rot) = 3 := by rw [Nat.card_zpowers, hord_rot]
        have hK_eq := eq_of_le_of_card_ge (zpowers_le.mpr hrotK) (by rw [hz_card, h3])
        have hA3_eq := eq_of_le_of_card_ge (zpowers_le.mpr hrot_mem) (by rw [hz_card, hcardA3])
        exact hK_eq.symm.trans hA3_eq
      · left; exact K.card_eq_iff_eq_top.mp (h6.trans hcardG.symm)
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact hne_of_card ⊤ ⊥ (by rw [card_top, hcardG, card_bot]; decide)
      · exact hne_of_card A3 ⊥ (by rw [hcardA3, card_bot]; decide)
      · exact hne_of_card T01 ⊥ (by rw [hcard01, card_bot]; decide)
      · exact hne_of_card T02 ⊥ (by rw [hcard02, card_bot]; decide)
      · exact hne_of_card T12 ⊥ (by rw [hcard12, card_bot]; decide)
  have hmu_bot : IncidenceAlgebra.mu ℤ (⊥ : Subgroup G) ⊤ = 3 := by
    have hbot_ne_top : (⊥ : Subgroup G) ≠ ⊤ := bot_ne_top
    rw [IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne hbot_ne_top, hIoc]
    rw [Finset.sum_insert (by
        simp [hA3_ne_top.symm,
          hne_of_card ⊤ T01 (by rw [card_top, hcardG, hcard01]; decide),
          hne_of_card ⊤ T02 (by rw [card_top, hcardG, hcard02]; decide),
          hne_of_card ⊤ T12 (by rw [card_top, hcardG, hcard12]; decide)]),
      Finset.sum_insert (by
        simp [hne_of_card A3 T01 (by rw [hcardA3, hcard01]; decide),
          hne_of_card A3 T02 (by rw [hcardA3, hcard02]; decide),
          hne_of_card A3 T12 (by rw [hcardA3, hcard12]; decide)]),
      Finset.sum_insert (by simp [hT01_ne_T02, hT01_ne_T12]),
      Finset.sum_insert (by simp [hT02_ne_T12]),
      Finset.sum_singleton]
    have hmu_card_two : ∀ T : Subgroup G, Nat.card T = 2 → IncidenceAlgebra.mu ℤ T ⊤ = -1 := by
      intro T hT
      refine mu_eq_neg_one_of_relIndex_prime le_top ?_
      rw [relIndex_top_right]
      have h := T.card_mul_index
      rw [hT, hcardG] at h
      have hidx : T.index = 3 := by omega
      rw [hidx]; exact Nat.prime_three
    rw [IncidenceAlgebra.mu_self, hA3_mu, hmu_card_two T01 hcard01,
      hmu_card_two T02 hcard02, hmu_card_two T12 hcard12]
    norm_num
  have hnot_dvd : ¬ ((6 : ℤ) ∣ IncidenceAlgebra.mu ℤ (⊥ : Subgroup G) ⊤) := by
    rw [hmu_bot]; decide
  exact ⟨hrelBot, hmu_bot, hBot_sq, hnot_dvd, hA3_rel, hA3_mu, hA3_sq⟩

end Subgroup
