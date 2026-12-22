/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic

import Mathlib.GroupTheory.Transfer
import PaperLib.GroupTheory.Finite.PCriterion

/-!
# Burnside's Normal $p$-Complement Theorem and Normalizer Bounds in Simple Groups

This module proves Burnside's transfer theorem (the normal $p$-complement criterion) on top of
Mathlib's Sylow transfer homomorphism `MonoidHom.transferSylow` and the $p$-nilpotency framework
`Group.IsPNilpotent`, together with its consequence for abelian Sylow subgroups of nonabelian
finite simple groups, all unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Burnside's normal $p$-complement theorem**: if a finite group $G$ has a Sylow $p$-subgroup
   $P$ whose normalizer centralizes $P$ ($N_G(P) \le C_G(P)$), then the transfer kernel
   $\ker(\mathrm{transferSylow}(P))$ is a normal $p'$-complement to $P$, hence equals $O_{p'}(G)$,
   so $G / O_{p'}(G)$ is a $p$-group and $G$ is $p$-nilpotent.
2. **Self-normalizing abelian Sylow criterion**: if $P \in \mathrm{Syl}_p(G)$ is commutative and
   $N_G(P) = P$, then $G$ is $p$-nilpotent.
3. **Nonabelian simple group obstruction**: in a finite nonabelian simple group $G$ whose order
   is divisible by a prime $p$, no abelian Sylow $p$-subgroup $P$ can be self-normalizing; one
   always has the strict inclusion $P < N_G(P)$ (and hence $N_G(P) \neq P$).
4. **Finite evaluations and sharpness**: in $\mathrm{Sym}(3)$, every Sylow $2$-subgroup is
   self-normalizing; in the nonabelian simple group $A_5$, both Sylow $2$-subgroups and Sylow
   $3$-subgroups satisfy $P < N_{A_5}(P)$; and in $\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$,
   Burnside's hypothesis $N_G(P) \le C_G(P)$ holds with $P < N_G(P)$ and yields $2$- and
   $3$-nilpotency.

## Main results

- `PaperLib.Group.isPNilpotent_of_sylow_normalizer_le_centralizer`: Burnside's transfer theorem
  ($N_G(P) \le C_G(P) \implies$ `Group.IsPNilpotent p G`).
- `PaperLib.Group.isPNilpotent_of_sylow_normalizer_eq_of_isMulCommutative`: commutative
  self-normalizing Sylow case ($N_G(P) = P$ with commutative $P \implies$
  `Group.IsPNilpotent p G`).
- `PaperLib.Group.IsNonabelianSimple.lt_normalizer_of_isMulCommutative_sylow`: strict normalizer
  inclusion $P < N_G(P)$ for an abelian Sylow $p$-subgroup of a finite nonabelian simple group with
  $p \mid |G|$.
- `PaperLib.Group.IsNonabelianSimple.normalizer_ne_self_of_isMulCommutative_sylow`: inequality
  $N_G(P) \neq P$ under the same hypotheses.
- `PaperLib.Equiv.Perm.normalizer_sylow_two_fin_three`,
  `PaperLib.alternatingGroup.sylow_three_lt_normalizer_fin_five`,
  `PaperLib.alternatingGroup.sylow_two_lt_normalizer_fin_five`,
  `PaperLib.Group.isPNilpotent_multiplicative_zmod_six`: finite evaluations and sharpness on
  $\mathrm{Sym}(3)$, $A_5$, and $\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$.

## References

- W. Burnside, *Theory of Groups of Finite Order*, 2nd ed., Cambridge University Press, 1911
  (reprinted 2012), `doi:10.1017/cbo9781139237253`.
- I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society, 2008, `doi:10.1090/gsm/092`.
- D. Gorenstein, *Finite Groups*, AMS Chelsea Publishing **301**, American Mathematical Society,
  2007 (originally 1968), `ISBN 978-0-8218-4342-0`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics
  **80**, Springer, 1996, `doi:10.1007/978-1-4419-8594-1`.
* Maria Loukaki, *Groups with 5 nontrivial conjugacy classes of non self-normalizing subgroups
  are solvable*, arXiv:2502.14480 (2025) (source licensed under CC BY 4.0).

## Tags

finite groups, Burnside transfer theorem, normal p-complement, p-nilpotency, Sylow normalizer
-/

public section

namespace PaperLib

namespace Group

section BurnsideTransfer

/-- **Burnside's normal $p$-complement theorem**: if a finite group $G$ has a Sylow $p$-subgroup
$P$ satisfying $N_G(P) \le C_G(P)$, then $G$ is $p$-nilpotent. -/
theorem isPNilpotent_of_sylow_normalizer_le_centralizer
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (P : Sylow p G)
    (hP : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G)) :
    _root_.Group.IsPNilpotent p G := by
  have : Fact p.Prime := ⟨hp⟩
  let N : Subgroup G := (MonoidHom.transferSylow P hP).ker
  have hcomp : N.IsComplement' (P : Subgroup G) := MonoidHom.ker_transferSylow_isComplement' P hP
  have hN_not_dvd : ¬ p ∣ Nat.card N := MonoidHom.not_dvd_card_ker_transferSylow P hP
  have hN_pi : IsPiGroup ({p}ᶜ : Set ℕ) N :=
    isPiGroup_iff_prime_dvd_card.mpr fun q _ hdvd hqp ↦
      hN_not_dvd (Set.mem_singleton_iff.mp hqp ▸ hdvd)
  obtain ⟨hN_eq, hN_p⟩ := _root_.Group.eq_piCore_of_normal_of_isComplement'_sylow hp hN_pi hcomp
  exact _root_.Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr
    (hN_p.of_equiv (QuotientGroup.quotientMulEquivOfEq hN_eq))

/-- **Burnside's normal $p$-complement theorem (self-normalizing commutative Sylow case)**: if a
finite group $G$ has an abelian Sylow $p$-subgroup $P$ with $N_G(P) = P$, then $G$ is
$p$-nilpotent. -/
theorem isPNilpotent_of_sylow_normalizer_eq_of_isMulCommutative
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (P : Sylow p G)
    [IsMulCommutative P] (hP : Subgroup.normalizer (P : Set G) = (P : Subgroup G)) :
    _root_.Group.IsPNilpotent p G :=
  isPNilpotent_of_sylow_normalizer_le_centralizer hp P
    (hP.le.trans (Subgroup.le_centralizer (P : Subgroup G)))

end BurnsideTransfer

namespace IsNonabelianSimple

/-- In a finite nonabelian simple group $G$ whose order is divisible by a prime $p$, every abelian
Sylow $p$-subgroup $P$ is strictly contained in its normalizer: $P < N_G(P)$. -/
theorem lt_normalizer_of_isMulCommutative_sylow
    {G : Type*} [Group G] [Finite G] [_root_.Group.IsNonabelianSimple G] {p : ℕ}
    (hp : p.Prime) (P : Sylow p G) [IsMulCommutative P] (hdvd : p ∣ Nat.card G) :
    (P : Subgroup G) < Subgroup.normalizer (P : Set G) := by
  have : Fact p.Prime := ⟨hp⟩
  refine lt_of_le_of_ne Subgroup.le_normalizer fun hEq ↦ ?_
  have hPNil : _root_.Group.IsPNilpotent p G :=
    isPNilpotent_of_sylow_normalizer_eq_of_isMulCommutative hp P hEq.symm
  let K : Subgroup G := Subgroup.piCore ({p}ᶜ : Set ℕ) G
  rcases Subgroup.Normal.eq_bot_or_eq_top K with hbot | htop
  · have hQ_p : IsPGroup p (G ⧸ K) :=
      _root_.Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hPNil
    have hG_p : IsPGroup p G :=
      (hQ_p.of_equiv (QuotientGroup.quotientMulEquivOfEq hbot)).of_equiv QuotientGroup.quotientBot
    have hnil : _root_.Group.IsNilpotent G := hG_p.isNilpotent
    exact _root_.Group.IsNilpotent.center_ne_bot (G := G)
      _root_.Group.IsNonabelianSimple.center_eq_bot
  · have hK_pi : IsPiGroup ({p}ᶜ : Set ℕ) K := Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) G
    have hG_pi : IsPiGroup ({p}ᶜ : Set ℕ) G := (htop ▸ hK_pi).of_equiv Subgroup.topEquiv
    exact (isPiGroup_iff_prime_dvd_card.mp hG_pi) p hp hdvd rfl

/-- In a finite nonabelian simple group $G$ whose order is divisible by a prime $p$, no abelian
Sylow $p$-subgroup $P$ can be self-normalizing: $N_G(P) \neq P$. -/
theorem normalizer_ne_self_of_isMulCommutative_sylow
    {G : Type*} [Group G] [Finite G] [_root_.Group.IsNonabelianSimple G] {p : ℕ}
    (hp : p.Prime) (P : Sylow p G) [IsMulCommutative P] (hdvd : p ∣ Nat.card G) :
    Subgroup.normalizer (P : Set G) ≠ (P : Subgroup G) :=
  (lt_normalizer_of_isMulCommutative_sylow hp P hdvd).ne'

end IsNonabelianSimple

end Group

section FiniteEvaluations

private lemma nat_card_sylow_of_eq_pow_mul {G : Type*} [Group G] [Finite G] {p k m : ℕ}
    (hp : p.Prime) (P : Sylow p G) (hm : ¬ p ∣ m) (hcard : Nat.card G = p ^ k * m) :
    Nat.card P = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : m ≠ 0 := fun h ↦ hm (h ▸ dvd_zero p)
  rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
    FunLike.coe_add, Pi.add_apply, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

private lemma sylow_lt_normalizer_of_commGroup {G : Type*} [CommGroup G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) (hdvd : q ∣ Nat.card G)
    (P : Sylow p G) :
    (P : Subgroup G) < Subgroup.normalizer (P : Set G) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [CommGroup.normalizer_eq_top]
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  obtain ⟨k, hk⟩ := ((htop ▸ P.isPGroup).of_equiv Subgroup.topEquiv).exists_card_eq
  exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hk ▸ hdvd)))

private lemma natCard_perm_fin_three :
    Nat.card (_root_.Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_perm, Nat.card_fin]
  rfl

private lemma natCard_sylow_two_perm_fin_three
    (P : Sylow 2 (_root_.Equiv.Perm (Fin 3))) : Nat.card P = 2 := by
  simpa using nat_card_sylow_of_eq_pow_mul (k := 1) Nat.prime_two P (by decide : ¬ 2 ∣ 3)
    (natCard_perm_fin_three.trans (by decide))

/-- In $\mathrm{Sym}(3)$, every Sylow $2$-subgroup $P$ is self-normalizing: $N(P) = P$. -/
theorem Equiv.Perm.normalizer_sylow_two_fin_three
    (P : Sylow 2 (_root_.Equiv.Perm (Fin 3))) :
    Subgroup.normalizer (P : Set (_root_.Equiv.Perm (Fin 3))) =
      (P : Subgroup (_root_.Equiv.Perm (Fin 3))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP_card : Nat.card P = 2 := natCard_sylow_two_perm_fin_three P
  by_contra hne
  have hlt : (P : Subgroup (_root_.Equiv.Perm (Fin 3))) <
      Subgroup.normalizer (P : Set (_root_.Equiv.Perm (Fin 3))) :=
    lt_of_le_of_ne Subgroup.le_normalizer (Ne.symm hne)
  have hcard_lt : 2 < Nat.card (Subgroup.normalizer (P : Set (_root_.Equiv.Perm (Fin 3)))) := by
    have hlt_card := Subgroup.card_lt_of_lt hlt
    rwa [hP_card] at hlt_card
  have hdvd2 : 2 ∣ Nat.card (Subgroup.normalizer (P : Set (_root_.Equiv.Perm (Fin 3)))) := by
    have hdvd := Subgroup.card_dvd_of_le (H := (P : Subgroup (_root_.Equiv.Perm (Fin 3))))
      Subgroup.le_normalizer
    rwa [hP_card] at hdvd
  have hdvd6 : Nat.card (Subgroup.normalizer (P : Set (_root_.Equiv.Perm (Fin 3)))) ∣ 6 := by
    rw [← natCard_perm_fin_three]
    exact Subgroup.card_subgroup_dvd_card _
  have hN_card : Nat.card (Subgroup.normalizer (P : Set (_root_.Equiv.Perm (Fin 3)))) = 6 := by
    rcases hdvd2 with ⟨k, hk⟩
    rw [hk] at hcard_lt hdvd6
    have hle : 2 * k ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
    rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
    · exact absurd hdvd6 (by decide)
    · exact hk
  have hN_top : Subgroup.normalizer (P : Set (_root_.Equiv.Perm (Fin 3))) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (hN_card.trans natCard_perm_fin_three.symm)
  have hP_norm : (P : Subgroup (_root_.Equiv.Perm (Fin 3))).Normal :=
    Subgroup.normalizer_eq_top_iff.mp hN_top
  exact _root_.Group.not_isPClosed_two_perm_fin_three
    ((_root_.Group.isPClosed_iff_exists_sylow_normal Nat.prime_two).mpr ⟨P, hP_norm⟩)

private theorem isPNilpotent_two_perm_fin_three :
    _root_.Group.IsPNilpotent 2 (_root_.Equiv.Perm (Fin 3)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 (_root_.Equiv.Perm (Fin 3))) := inferInstance
  have : IsCyclic P := isCyclic_of_prime_card (natCard_sylow_two_perm_fin_three P)
  have : IsMulCommutative P := IsCyclic.isMulCommutative
  exact Group.isPNilpotent_of_sylow_normalizer_eq_of_isMulCommutative Nat.prime_two P
    (Equiv.Perm.normalizer_sylow_two_fin_three P)

private lemma natCard_alternatingGroup_fin_five :
    Nat.card (_root_.alternatingGroup (Fin 5)) = 60 := by
  have hmul := (_root_.alternatingGroup (Fin 5)).card_mul_index
  rw [_root_.alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at hmul
  change Nat.card (_root_.alternatingGroup (Fin 5)) * 2 = 120 at hmul
  omega

/-- Every Sylow $3$-subgroup of $A_5$ is strictly contained in its normalizer. -/
theorem alternatingGroup.sylow_three_lt_normalizer_fin_five
    (P : Sylow 3 (_root_.alternatingGroup (Fin 5))) :
    (P : Subgroup (_root_.alternatingGroup (Fin 5))) <
      Subgroup.normalizer (P : Set (_root_.alternatingGroup (Fin 5))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hP_card : Nat.card P = 3 := by
    simpa using nat_card_sylow_of_eq_pow_mul (k := 1) Nat.prime_three P (by decide : ¬ 3 ∣ 20)
      (natCard_alternatingGroup_fin_five.trans (by decide))
  have : IsCyclic P := isCyclic_of_prime_card hP_card
  have : IsMulCommutative P := IsCyclic.isMulCommutative
  exact Group.IsNonabelianSimple.lt_normalizer_of_isMulCommutative_sylow Nat.prime_three P
    (by rw [natCard_alternatingGroup_fin_five]; decide)

/-- Every Sylow $2$-subgroup of $A_5$ (isomorphic to $V_4$ of order $4 = 2^2$) is strictly
contained in its normalizer. -/
theorem alternatingGroup.sylow_two_lt_normalizer_fin_five
    (P : Sylow 2 (_root_.alternatingGroup (Fin 5))) :
    (P : Subgroup (_root_.alternatingGroup (Fin 5))) <
      Subgroup.normalizer (P : Set (_root_.alternatingGroup (Fin 5))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP_card : Nat.card P = 2 ^ 2 :=
    nat_card_sylow_of_eq_pow_mul (k := 2) Nat.prime_two P (by decide : ¬ 2 ∣ 15)
      (natCard_alternatingGroup_fin_five.trans (by decide))
  have : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP_card
  exact Group.IsNonabelianSimple.lt_normalizer_of_isMulCommutative_sylow Nat.prime_two P
    (by rw [natCard_alternatingGroup_fin_five]; decide)

/-- On $\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$, for $p \in \{2, 3\}$, every Sylow
$p$-subgroup satisfies Burnside's hypothesis $N(P) \le C(P)$ (giving $p$-nilpotency) while
$P < N(P) = \top$. -/
theorem Group.isPNilpotent_multiplicative_zmod_six :
    _root_.Group.IsPNilpotent 2 (Multiplicative (ZMod 6)) ∧
      _root_.Group.IsPNilpotent 3 (Multiplicative (ZMod 6)) ∧
      (∀ P : Sylow 2 (Multiplicative (ZMod 6)),
        (P : Subgroup (Multiplicative (ZMod 6))) <
          Subgroup.normalizer (P : Set (Multiplicative (ZMod 6)))) ∧
      (∀ P : Sylow 3 (Multiplicative (ZMod 6)),
        (P : Subgroup (Multiplicative (ZMod 6))) <
          Subgroup.normalizer (P : Set (Multiplicative (ZMod 6)))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨P2⟩ : Nonempty (Sylow 2 (Multiplicative (ZMod 6))) := inferInstance
  obtain ⟨P3⟩ : Nonempty (Sylow 3 (Multiplicative (ZMod 6))) := inferInstance
  have h2 : _root_.Group.IsPNilpotent 2 (Multiplicative (ZMod 6)) :=
    Group.isPNilpotent_of_sylow_normalizer_le_centralizer Nat.prime_two P2
      fun g _ ↦ Subgroup.mem_centralizer_iff.mpr fun x _ ↦ mul_comm x g
  have h3 : _root_.Group.IsPNilpotent 3 (Multiplicative (ZMod 6)) :=
    Group.isPNilpotent_of_sylow_normalizer_le_centralizer Nat.prime_three P3
      fun g _ ↦ Subgroup.mem_centralizer_iff.mpr fun x _ ↦ mul_comm x g
  refine ⟨h2, h3,
    sylow_lt_normalizer_of_commGroup Nat.prime_two Nat.prime_three (by decide)
      (by rw [hcard]; decide),
    sylow_lt_normalizer_of_commGroup Nat.prime_three Nat.prime_two (by decide)
      (by rw [hcard]; decide)⟩

end FiniteEvaluations

end PaperLib
