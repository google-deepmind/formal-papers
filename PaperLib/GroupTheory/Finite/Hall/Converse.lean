/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Factorization.Basic
public import PaperLib.GroupTheory.Finite.Hall.Solvable

import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.RepresentationTheory.CharacterTable.Solvable

/-!
# Philip Hall's Solvability Criterion (1937)

Formalization of **Philip Hall's Solvability Criterion** (*A characteristic property of soluble
groups*, J. London Math. Soc. 12 (1937), 198–200): a finite group $G$ is solvable if and only if
for every prime $p \mid |G|$, $G$ admits a Hall $p'$-subgroup (i.e., a subgroup of index equal to
the $p$-part of $|G|$, `Subgroup.IsHallPiSubgroup {p}ᶜ`). Together with
`Group.IsSolvable.exists_isHallPiSubgroup`, this yields the full characterization of finite
solvable groups by existence of Sylow complements for every prime. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Subgroup.relIndex_inf_eq_index_of_coprime_index`: if $A, B \le G$ have finite coprime indices,
  then $[A : A \cap B] = [G : B]$.
- `Subgroup.isFactorization_of_coprime_index`: two finite-index subgroups of coprime indices
  factorize $G$ ($G = AB$).
- `Subgroup.IsHallPiSubgroup.inf_subgroupOf_compl_of_ne`: intersecting a Hall $p'$-subgroup $H_1$
  with a Hall $q'$-subgroup $H_2$ ($p \neq q$) yields a Hall $q'$-subgroup of $H_1$.
- `Group.IsSolvable.exists_normal_isPGroup_ne_bot`: every nontrivial finite solvable group contains
  a nontrivial normal $q$-subgroup for some prime $q$.
- `Group.isSolvable_of_forall_exists_isHallPiSubgroup_compl`: Philip Hall's 1937 converse theorem,
  proved by strong induction on $|G|$ via Burnside's $p^a q^b$ theorem (`|primeFactors |G|| ≤ 2`),
  Sylow conjugacy, and coprime Hall-complement factorizations (`|primeFactors |G|| ≥ 3`).
- `Group.isSolvable_iff_forall_exists_isHallPiSubgroup_compl`: full equivalence characterizing
  finite solvability by existence of Hall $p'$-subgroups.
- `Subgroup.isHallPiSubgroup_compl_two_alternatingGroup_fin_three`,
  `Subgroup.isHallPiSubgroup_compl_three_zpowers_swap_zero_one_fin_three`,
  `Group.perm_fin_three_hall_compl_witness`,
  `Subgroup.not_exists_isHallPiSubgroup_compl_two_alternatingGroup_fin_five`:
  non-vacuity and sharpness witnesses on `Equiv.Perm (Fin 3)` and `alternatingGroup (Fin 5)`.

## References

- P. Hall, *A Characteristic Property of Soluble Groups*, J. London Math. Soc. **12** (1937),
  198–200, `doi:10.1112/jlms/s1-12.47.198`.
- I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society, 2008, `doi:10.1090/gsm/092`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics
  **80**, Springer, 1996, `doi:10.1007/978-1-4419-8594-1`.
- K. Doerk and T. Hawkes, *Finite Soluble Groups*, Walter de Gruyter, 1992,
  `doi:10.1515/9783110870138`.
* Baojun Li, Timur Nasybullov, Vyacheslav Zadvornov, *Comparison of addition and multiplication
  in a skew brace*, arXiv:2511.22322 (2025) (source licensed under CC BY 4.0).

## Tags

finite groups, solvable groups, Hall subgroups, Sylow complements, Burnside's theorem
-/

public section

open scoped Pointwise

/-! ### 1. Coprime-index factorizations and Hall complement intersections -/

namespace Subgroup

section CoprimeIndexFactorization

variable {G : Type*} [Group G]

/-- If $A, B \le G$ have finite coprime indices, then the relative index of $A \cap B$ in $A$
equals $[G : B]$. -/
theorem relIndex_inf_eq_index_of_coprime_index (A B : Subgroup G)
    [A.FiniteIndex] [B.FiniteIndex] (hcop : A.index.Coprime B.index) :
    (A ⊓ B).relIndex A = B.index := by
  have hdvdA : A.index ∣ (A ⊓ B).index := Subgroup.index_dvd_of_le inf_le_left
  have hdvdB : B.index ∣ (A ⊓ B).index := Subgroup.index_dvd_of_le inf_le_right
  have hmul_dvd : A.index * B.index ∣ (A ⊓ B).index := hcop.mul_dvd_of_dvd_of_dvd hdvdA hdvdB
  have hrel_mul : (A ⊓ B).relIndex A * A.index = (A ⊓ B).index :=
    Subgroup.relIndex_mul_index inf_le_left
  have hdvd_rel : B.index ∣ (A ⊓ B).relIndex A := by
    rw [← hrel_mul, mul_comm ((A ⊓ B).relIndex A) A.index] at hmul_dvd
    exact (mul_dvd_mul_iff_left A.index_ne_zero).mp hmul_dvd
  have hpos_rel : 0 < (A ⊓ B).relIndex A := by
    have hne : (A ⊓ B).relIndex A ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hrel_mul
      exact (A ⊓ B).index_ne_zero hrel_mul.symm
    exact Nat.pos_of_ne_zero hne
  have hle_right : B.index ≤ (A ⊓ B).relIndex A := Nat.le_of_dvd hpos_rel hdvd_rel
  have hle_left : (A ⊓ B).relIndex A ≤ B.index := by
    have instFintypeG : Fintype (G ⧸ B) := Subgroup.fintypeQuotientOfFiniteIndex
    have instFintypeA : Fintype (A ⧸ (A ⊓ B).subgroupOf A) := Fintype.ofFinite _
    rw [Subgroup.relIndex, Subgroup.index_eq_card, Subgroup.index_eq_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective _ (Subgroup.quotientInfToQuotient_injective A B)
  exact le_antisymm hle_left hle_right

/-- Two finite-index subgroups of coprime indices factorize the ambient group: $G = AB$. -/
theorem isFactorization_of_coprime_index (A B : Subgroup G)
    [A.FiniteIndex] [B.FiniteIndex] (hcop : A.index.Coprime B.index) :
    A.IsFactorization B := by
  rw [← Subgroup.bijective_quotientInfToQuotient_iff]
  have instFintypeG : Fintype (G ⧸ B) := Subgroup.fintypeQuotientOfFiniteIndex
  have instFintypeA : Fintype (A ⧸ (A ⊓ B).subgroupOf A) := Fintype.ofFinite _
  refine (Fintype.bijective_iff_injective_and_card (Subgroup.quotientInfToQuotient A B)).mpr
    ⟨Subgroup.quotientInfToQuotient_injective A B, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Subgroup.index_eq_card, ← Subgroup.index_eq_card]
  exact relIndex_inf_eq_index_of_coprime_index A B hcop

end CoprimeIndexFactorization

section HallComplIntersection

variable {G : Type*} [Group G] [Finite G]

/-- In a finite group $G$, the index of a Hall $\{p\}^c$-subgroup is a power of $p$. -/
private lemma index_eq_pow_of_isHallPiSubgroup_compl {p : ℕ} (hp : p.Prime)
    {H : Subgroup G} (hH : H.IsHallPiSubgroup ({p}ᶜ)) :
    H.index = p ^ (Nat.card G).factorization p := by
  classical
  have hcardH : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hindH : H.index ≠ 0 := H.index_ne_zero_of_finite
  have hmul : (Nat.card G).factorization = (Nat.card H).factorization + H.index.factorization := by
    rw [← H.card_mul_index, Nat.factorization_mul hcardH hindH]
  refine Nat.eq_of_factorization_eq hindH (pow_ne_zero _ hp.ne_zero) fun r ↦ ?_
  by_cases hr : r.Prime
  · have hf := (isHallPiSubgroup_iff_factorization.mp hH) r hr
    have hadd := DFunLike.congr_fun hmul r
    simp only [add_apply] at hadd
    by_cases hrp : r = p
    · subst hrp
      have hnot : r ∉ ({r}ᶜ : Set ℕ) := by simp
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)] at hf
      rw [hf, zero_add] at hadd
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul,
        hp.factorization_self, mul_one, ← hadd]
    · have hmem : r ∈ ({p}ᶜ : Set ℕ) := hrp
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hmem).elim)] at hf
      have hidx0 : H.index.factorization r = 0 := by omega
      have hndvd : ¬ r ∣ p := by rwa [Nat.prime_dvd_prime_iff_eq hr hp]
      rw [hidx0, Nat.factorization_pow, smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hr,
      Nat.factorization_eq_zero_of_not_prime _ hr]

/-- If $H_1$ is a Hall $p'$-subgroup and $H_2$ is a Hall $q'$-subgroup of a finite group $G$ for
distinct primes $p \neq q$, then $H_1$ and $H_2$ have coprime indices. -/
private lemma coprime_index_of_isHallPiSubgroup_compl {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {H₁ H₂ : Subgroup G}
    (h₁ : H₁.IsHallPiSubgroup ({p}ᶜ)) (h₂ : H₂.IsHallPiSubgroup ({q}ᶜ)) :
    H₁.index.Coprime H₂.index := by
  rw [index_eq_pow_of_isHallPiSubgroup_compl hp h₁, index_eq_pow_of_isHallPiSubgroup_compl hq h₂]
  exact ((Nat.coprime_primes hp hq).mpr hpq).pow _ _

/-- Intersecting a Hall $p'$-subgroup $H_1$ with a Hall $q'$-subgroup $H_2$ for distinct primes
$p \neq q$ yields a Hall $q'$-subgroup $(H_1 \cap H_2)$ of $H_1$. -/
theorem IsHallPiSubgroup.inf_subgroupOf_compl_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {H₁ H₂ : Subgroup G}
    (h₁ : H₁.IsHallPiSubgroup ({p}ᶜ)) (h₂ : H₂.IsHallPiSubgroup ({q}ᶜ)) :
    ((H₁ ⊓ H₂).subgroupOf H₁).IsHallPiSubgroup ({q}ᶜ) := by
  have hcop : H₁.index.Coprime H₂.index :=
    coprime_index_of_isHallPiSubgroup_compl hp hq hpq h₁ h₂
  have hind : ((H₁ ⊓ H₂).subgroupOf H₁).index = H₂.index :=
    relIndex_inf_eq_index_of_coprime_index H₁ H₂ hcop
  rw [isHallPiSubgroup_iff_of_finite]
  refine ⟨?_, fun r hr hrq ↦ hind ▸ h₂.not_dvd_index hr hrq⟩
  have hpi_inf : IsPiGroup ({q}ᶜ) ↥(H₁ ⊓ H₂) := h₂.isPiGroup.to_le inf_le_right
  exact hpi_inf.of_equiv (Subgroup.subgroupOfEquivOfLe (inf_le_left : H₁ ⊓ H₂ ≤ H₁)).symm

end HallComplIntersection

end Subgroup

/-! ### 2. Normal $q$-subgroups of nontrivial finite solvable groups -/

namespace Group

section SolvableNormalPGroup

variable {G : Type*} [Group G] [Finite G]

/-- Every nontrivial finite solvable group contains a nontrivial normal $q$-subgroup for some
prime $q$. -/
theorem IsSolvable.exists_normal_isPGroup_ne_bot [Group.IsSolvable G] [Nontrivial G] :
    ∃ (q : ℕ) (M : Subgroup G), q.Prime ∧ M.Normal ∧ M ≠ ⊥ ∧ IsPGroup q M := by
  let d := TauCeti.derivedLength G
  have hd_pos : 0 < d := TauCeti.derivedLength_pos_iff.mpr ⟨‹_›, ‹_›⟩
  let L : Subgroup G := Subgroup.derivedSeries G (d - 1)
  have hL_ne : L ≠ ⊥ := TauCeti.lt_derivedLength_iff.mp (Nat.sub_lt hd_pos Nat.one_pos)
  have hL_char : L.Characteristic := Subgroup.derivedSeries_characteristic G (d - 1)
  have hL_comm_bot : ⁅L, L⁆ = ⊥ := by
    have hsucc : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
    change Subgroup.derivedSeries G (d - 1 + 1) = ⊥
    rw [hsucc]
    exact TauCeti.derivedSeries_derivedLength
  have hL_comm : IsMulCommutative L := Subgroup.commutator_self_eq_bot_iff.mp hL_comm_bot
  have hL_nilp : Group.IsNilpotent L := inferInstance
  have hcardL : 1 < Nat.card L := L.one_lt_card_iff_ne_bot.mpr hL_ne
  let q := (Nat.card L).minFac
  have hq : q.Prime := Nat.minFac_prime hcardL.ne'
  have hq_fact : Fact q.Prime := ⟨hq⟩
  have hq_dvd : q ∣ Nat.card L := Nat.minFac_dvd (Nat.card L)
  let P : Subgroup L := Subgroup.piCore {q} L
  have hP_char : P.Characteristic := Subgroup.instCharacteristicPiCore {q} L
  have : (P.map L.subtype).Characteristic :=
    Subgroup.characteristic_of_characteristic_of_characteristic
  have hM_norm : (P.map L.subtype).Normal := inferInstance
  have hP_hall : P.IsHallPiSubgroup {q} := Subgroup.isHallPiSubgroup_piCore_of_isNilpotent {q} L
  have hP_pgroup : IsPGroup q P := isPiGroup_singleton_iff_isPGroup.mp hP_hall.isPiGroup
  have hM_pgroup : IsPGroup q (P.map L.subtype) := hP_pgroup.map L.subtype
  have hP_ne : P ≠ ⊥ := by
    intro hbot
    have hidx : P.index = Nat.card L := by rw [hbot, Subgroup.index_bot]
    exact hP_hall.not_dvd_index hq (Set.mem_singleton q) (hidx ▸ hq_dvd)
  have hM_ne : P.map L.subtype ≠ ⊥ := by
    intro hbot
    exact hP_ne ((Subgroup.map_eq_bot_iff_of_injective P L.subtype_injective).mp hbot)
  exact ⟨q, P.map L.subtype, hq, hM_norm, hM_ne, hM_pgroup⟩

end SolvableNormalPGroup

/-! ### 3. Philip Hall's Solvability Criterion (1937) -/

section HallConverse

universe u

/-- A finite group whose order has at most two distinct prime factors is solvable, by Burnside's
$p^a q^b$ theorem. -/
private theorem isSolvable_of_card_primeFactors_le_two {G : Type u} [Group G] [Finite G]
    (hcard : (Nat.card G).primeFactors.card ≤ 2) : Group.IsSolvable G := by
  have hne0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hcases : (Nat.card G).primeFactors.card = 0 ∨ (Nat.card G).primeFactors.card = 1 ∨
      (Nat.card G).primeFactors.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hempty : (Nat.card G).primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have h1G : Nat.card G = 1 := by
      have hprod := Nat.prod_primeFactors_pow_factorization hne0
      rw [hempty, Finset.prod_empty] at hprod
      exact hprod
    have instSub : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1G).1
    infer_instance
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hp_eq ▸ Finset.mem_singleton_self p)
    have hcard_eq : Nat.card G = p ^ (Nat.card G).factorization p * p ^ 0 := by
      have hprod := Nat.prod_primeFactors_pow_factorization hne0
      rw [hp_eq, Finset.prod_singleton] at hprod
      simpa using hprod
    exact TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow hp hp hcard_eq
  · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp h2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hpq_eq ▸ Finset.mem_insert_self p {q})
    have hq : q.Prime :=
      Nat.prime_of_mem_primeFactors
        (hpq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hcard_eq :
        Nat.card G = p ^ (Nat.card G).factorization p * q ^ (Nat.card G).factorization q := by
      have hprod := Nat.prod_primeFactors_pow_factorization hne0
      rw [hpq_eq, Finset.prod_pair hpq] at hprod
      exact hprod
    exact TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow hp hq hcard_eq

/-- For a prime $p \mid |G|$, any Hall $p'$-subgroup $H \le G$ has strictly smaller order than
$G$. -/
private lemma natCard_lt_of_isHallPiSubgroup_compl {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) {H : Subgroup G}
    (hH : H.IsHallPiSubgroup ({p}ᶜ)) : Nat.card H < Nat.card G := by
  have hind : H.index = p ^ (Nat.card G).factorization p :=
    Subgroup.index_eq_pow_of_isHallPiSubgroup_compl hp hH
  have hfac_pos : 0 < (Nat.card G).factorization p :=
    hp.factorization_pos_of_dvd Nat.card_pos.ne' hdvd
  have h1_lt_idx : 1 < H.index := by
    rw [hind]
    exact one_lt_pow₀ hp.one_lt hfac_pos.ne'
  rw [← H.card_mul_index]
  exact lt_mul_of_one_lt_right Nat.card_pos h1_lt_idx

/-- If $H_2 \le G$ is a Hall $p_2'$-subgroup and $q \neq p_2$ is prime, then $H_2$ contains a
Sylow $q$-subgroup of $G$. -/
private lemma exists_sylow_le_of_isHallPiSubgroup_compl {G : Type*} [Group G] [Finite G]
    {p₂ q : ℕ} (hq : q.Prime) [Fact q.Prime] (hqp₂ : q ≠ p₂)
    {H₂ : Subgroup G} (hH₂ : H₂.IsHallPiSubgroup ({p₂}ᶜ)) :
    ∃ Q₂ : Sylow q G, (Q₂ : Subgroup G) ≤ H₂ := by
  obtain ⟨P₀⟩ := Sylow.nonempty (p := q) (G := H₂)
  let Q₂_sub : Subgroup G := (P₀ : Subgroup H₂).map H₂.subtype
  have hQ₂_pgroup : IsPGroup q Q₂_sub := P₀.isPGroup.map H₂.subtype
  have hQ₂_not_dvd : ¬ q ∣ Q₂_sub.index := by
    rw [Subgroup.index_map_subtype (P₀ : Subgroup H₂)]
    exact hq.not_dvd_mul P₀.not_dvd_index (hH₂.not_dvd_index hq hqp₂)
  exact ⟨hQ₂_pgroup.toSylow hQ₂_not_dvd, Subgroup.map_subtype_le (P₀ : Subgroup H₂)⟩

/-- If $|G|$ has at least two distinct prime factors and $p_1 \mid |G|$, then any Hall
$p_1'$-subgroup $H_1 \le G$ is nontrivial. -/
private lemma nontrivial_of_isHallPiSubgroup_compl_of_two_le_card_primeFactors {G : Type*}
    [Group G] [Finite G] {p₁ : ℕ} (hp₁_mem : p₁ ∈ (Nat.card G).primeFactors)
    (hge2 : 2 ≤ (Nat.card G).primeFactors.card) {H₁ : Subgroup G}
    (hH₁ : H₁.IsHallPiSubgroup ({p₁}ᶜ)) : Nontrivial H₁ := by
  have hpf_erase : ((Nat.card G).primeFactors.erase p₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp₁_mem]
    omega
  obtain ⟨r, hr_erase⟩ := hpf_erase
  have hr_ne : r ≠ p₁ := (Finset.mem_erase.mp hr_erase).1
  have hr_mem : r ∈ (Nat.card G).primeFactors := (Finset.mem_erase.mp hr_erase).2
  have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvdG : r ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hr_mem
  have hr_dvdH₁ : r ∣ Nat.card H₁ := by
    have hmul : Nat.card H₁ * H₁.index = Nat.card G := H₁.card_mul_index
    exact (hr.dvd_mul.mp (hmul.symm ▸ hr_dvdG)).resolve_right (hH₁.not_dvd_index hr hr_ne)
  have h1_lt : 1 < Nat.card H₁ :=
    lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd Nat.card_pos hr_dvdH₁)
  exact Finite.one_lt_card_iff_nontrivial.mp h1_lt

/-- If $M \trianglelefteq H_1$, then its ambient image $M.\mathrm{map}\, H_1.\mathrm{subtype}$ is
normalized by every $h \in H_1$. -/
private lemma conj_smul_map_subtype_eq_of_normal {G : Type*} [Group G] {H₁ : Subgroup G}
    {M : Subgroup H₁} (hM_norm : M.Normal) {h : G} (hh : h ∈ H₁) :
    MulAut.conj h • M.map H₁.subtype = M.map H₁.subtype := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, ← map_inv,
    MulAut.conj_apply, inv_inv]
  constructor
  · rintro ⟨m, hm, hm_eq⟩
    have hxH₁ : x ∈ H₁ := by
      have hconj_eq : h * (h⁻¹ * x * h) * h⁻¹ = x := by group
      rw [← hconj_eq, ← hm_eq]
      exact H₁.mul_mem (H₁.mul_mem hh m.property) (H₁.inv_mem hh)
    refine ⟨⟨x, hxH₁⟩, ?_, rfl⟩
    have hconj_m : (⟨h, hh⟩ : H₁) * m * (⟨h, hh⟩ : H₁)⁻¹ = ⟨x, hxH₁⟩ := by
      ext
      change h * (m : G) * h⁻¹ = x
      have hm_val : (m : G) = h⁻¹ * x * h := hm_eq
      rw [hm_val]
      group
    rw [← hconj_m]
    exact hM_norm.conj_mem m hm ⟨h, hh⟩
  · rintro ⟨m, hm, rfl⟩
    refine ⟨(⟨h, hh⟩ : H₁)⁻¹ * m * ⟨h, hh⟩, ?_, ?_⟩
    · have hconj := hM_norm.conj_mem m hm (⟨h, hh⟩ : H₁)⁻¹
      simpa using hconj
    · simp [mul_assoc]

/-- Using Sylow $q$-conjugacy and the factorization $G = H_1 H_2$, any normal $q$-subgroup $M$
of $H_1$ embeds into $H_2$. -/
private lemma map_subtype_le_of_sylow_factorization {G : Type*} [Group G] [Finite G]
    {q p₂ : ℕ} (hq : q.Prime) [Fact q.Prime] (hqp₂ : q ≠ p₂)
    {H₁ H₂ : Subgroup G} (hH₂ : H₂.IsHallPiSubgroup ({p₂}ᶜ)) (hfac12 : H₁.IsFactorization H₂)
    {M : Subgroup H₁} (hM_norm : M.Normal) (hM_pgroup : IsPGroup q M) :
    M.map H₁.subtype ≤ H₂ := by
  let M' : Subgroup G := M.map H₁.subtype
  obtain ⟨Q, hM'_le_Q⟩ := (hM_pgroup.map H₁.subtype).exists_le_sylow
  obtain ⟨Q₂, hQ₂_le_H₂⟩ := exists_sylow_le_of_isHallPiSubgroup_compl hq hqp₂ hH₂
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q₂ Q
  obtain ⟨h₁, hh₁, h₂, hh₂, hg_eq⟩ := hfac12.exists_mul_eq g
  have hQ_eq : MulAut.conj g • (Q₂ : Subgroup G) = (Q : Subgroup G) := by
    rw [← Sylow.coe_subgroup_smul, hg]
  have hle_smul : M' ≤ MulAut.conj h₂ • (Q₂ : Subgroup G) := by
    have h1 : MulAut.conj h₁⁻¹ • M' ≤ MulAut.conj h₁⁻¹ • (Q : Subgroup G) :=
      Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hM'_le_Q
    rw [conj_smul_map_subtype_eq_of_normal hM_norm (H₁.inv_mem hh₁)] at h1
    have h2 : MulAut.conj h₁⁻¹ • (Q : Subgroup G) = MulAut.conj h₂ • (Q₂ : Subgroup G) := by
      rw [← hQ_eq, ← mul_smul, ← map_mul, ← hg_eq, inv_mul_cancel_left]
    exact h2 ▸ h1
  refine hle_smul.trans ?_
  rintro x hx
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, ← map_inv,
    MulAut.conj_apply, inv_inv] at hx
  have hmemH₂ : h₂⁻¹ * x * h₂ ∈ H₂ := hQ₂_le_H₂ hx
  have hx_eq : h₂ * (h₂⁻¹ * x * h₂) * h₂⁻¹ = x := by group
  rw [← hx_eq]
  exact H₂.mul_mem (H₂.mul_mem hh₂ hmemH₂) (H₂.inv_mem hh₂)

/-- If $G = H_2 H_1$, $M' \le H_2$, and $H_1$ normalizes $M'$, then the normal closure of $M'$ in
$G$ is contained in $H_2$. -/
private lemma normalClosure_le_of_factorization {G : Type*} [Group G] {H₁ H₂ M' : Subgroup G}
    (hfac21 : H₂.IsFactorization H₁)
    (hH₁_norm : ∀ h ∈ H₁, MulAut.conj h • M' = M') (hM'_le : M' ≤ H₂) :
    Subgroup.normalClosure (M' : Set G) ≤ H₂ := by
  refine (Subgroup.closure_le H₂).mpr ?_
  rintro y hy
  obtain ⟨m, hm, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hy
  obtain ⟨x, rfl⟩ := isConj_iff.mp hconj
  obtain ⟨h₂', hh₂', h₁', hh₁', hx_eq⟩ := hfac21.exists_mul_eq x
  have hm1 : h₁' * m * h₁'⁻¹ ∈ M' := by
    have hsmul : MulAut.conj h₁' • m ∈ MulAut.conj h₁' • M' :=
      Subgroup.smul_mem_pointwise_smul m (MulAut.conj h₁') M' hm
    rw [hH₁_norm h₁' hh₁'] at hsmul
    simpa [MulAut.smul_def, MulAut.conj_apply] using hsmul
  have hconj_eq : x * m * x⁻¹ = h₂' * (h₁' * m * h₁'⁻¹) * h₂'⁻¹ := by
    rw [← hx_eq]
    group
  rw [hconj_eq]
  exact H₂.mul_mem (H₂.mul_mem hh₂' (hM'_le hm1)) (H₂.inv_mem hh₂')

/-- **Philip Hall's Solvability Criterion (1937, converse direction)**: if a finite group $G$
admits a Hall $p'$-subgroup (`Subgroup.IsHallPiSubgroup {p}ᶜ`) for every prime $p$ dividing
`|G|`, then $G$ is solvable. -/
theorem isSolvable_of_forall_exists_isHallPiSubgroup_compl {G : Type u} [Group G] [Finite G]
    (hG : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ H : Subgroup G, H.IsHallPiSubgroup ({p}ᶜ)) :
    Group.IsSolvable G := by
  suffices h : ∀ (n : ℕ) (G' : Type u) [Group G'] [Finite G'], Nat.card G' = n →
      (∀ p : ℕ, p.Prime → p ∣ Nat.card G' → ∃ H : Subgroup G', H.IsHallPiSubgroup ({p}ᶜ)) →
      Group.IsSolvable G' from h (Nat.card G) G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G' _ _ hcard hHall
    by_cases hle2 : (Nat.card G').primeFactors.card ≤ 2
    · exact isSolvable_of_card_primeFactors_le_two hle2
    · -- Step 1: Every Hall `p'`-subgroup inherits Hall `r'`-subgroups and is solvable by IH.
      have hsolv_compl : ∀ {p : ℕ}, p.Prime → p ∣ Nat.card G' → ∀ {H : Subgroup G'},
          H.IsHallPiSubgroup ({p}ᶜ) → Group.IsSolvable H := by
        intro p hp hp_dvd H hH
        have hlt : Nat.card H < n := hcard ▸ natCard_lt_of_isHallPiSubgroup_compl hp hp_dvd hH
        refine ih (Nat.card H) hlt H rfl fun r hr hr_dvdH ↦ ?_
        have hr_ne_p : r ≠ p := by
          intro heq
          subst heq
          have hmem : r ∈ ({r}ᶜ : Set ℕ) :=
            (isPiGroup_iff_prime_dvd_card.mp hH.isPiGroup) r hr hr_dvdH
          exact hmem rfl
        have hr_dvdG : r ∣ Nat.card G' := hr_dvdH.trans H.card_subgroup_dvd_card
        obtain ⟨K, hK⟩ := hHall r hr hr_dvdG
        exact ⟨(H ⊓ K).subgroupOf H, hH.inf_subgroupOf_compl_of_ne hp hr hr_ne_p.symm hK⟩
      -- Step 2: Pick `p₁ ∣ |G'|`, a Hall `p₁'`-subgroup `H₁`, and a nontrivial normal
      -- `q`-subgroup `M ◁ H₁`.
      obtain ⟨p₁, hp₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Nat.card G').primeFactors.card)
      have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_mem
      have hp₁_dvd : p₁ ∣ Nat.card G' := Nat.dvd_of_mem_primeFactors hp₁_mem
      obtain ⟨H₁, hH₁⟩ := hHall p₁ hp₁ hp₁_dvd
      have instSolvH₁ : Group.IsSolvable H₁ := hsolv_compl hp₁ hp₁_dvd hH₁
      have instNtH₁ : Nontrivial H₁ :=
        nontrivial_of_isHallPiSubgroup_compl_of_two_le_card_primeFactors hp₁_mem (by omega) hH₁
      obtain ⟨q, M, hq, hM_norm, hM_ne, hM_pgroup⟩ :=
        Group.IsSolvable.exists_normal_isPGroup_ne_bot (G := H₁)
      have instFactQ : Fact q.Prime := ⟨hq⟩
      -- Step 3: Pick a third prime `p₂ ∉ {p₁, q}` dividing `|G'|` and a Hall `p₂'`-subgroup `H₂`.
      have hpf_sdiff : ((Nat.card G').primeFactors \ {p₁, q}).Nonempty := by
        rw [← Finset.card_pos]
        have hle := Finset.card_sdiff_add_card_inter (Nat.card G').primeFactors {p₁, q}
        have hinter : ((Nat.card G').primeFactors ∩ {p₁, q}).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        omega
      obtain ⟨p₂, hp₂_sdiff⟩ := hpf_sdiff
      have hp₂_mem : p₂ ∈ (Nat.card G').primeFactors := (Finset.mem_sdiff.mp hp₂_sdiff).1
      have hp₂_not : p₂ ∉ ({p₁, q} : Finset ℕ) := (Finset.mem_sdiff.mp hp₂_sdiff).2
      have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂_mem
      have hp₂_dvd : p₂ ∣ Nat.card G' := Nat.dvd_of_mem_primeFactors hp₂_mem
      have hp₁_ne_p₂ : p₁ ≠ p₂ := fun heq ↦ hp₂_not (by simp [heq])
      have hq_ne_p₂ : q ≠ p₂ := fun heq ↦ hp₂_not (by simp [heq])
      obtain ⟨H₂, hH₂⟩ := hHall p₂ hp₂ hp₂_dvd
      have instSolvH₂ : Group.IsSolvable H₂ := hsolv_compl hp₂ hp₂_dvd hH₂
      -- Step 4: Embed `M' := M.map H₁.subtype` and its normal closure `N` into `H₂`.
      have hcop : H₁.index.Coprime H₂.index :=
        Subgroup.coprime_index_of_isHallPiSubgroup_compl hp₁ hp₂ hp₁_ne_p₂ hH₁ hH₂
      have hfac12 : H₁.IsFactorization H₂ := Subgroup.isFactorization_of_coprime_index H₁ H₂ hcop
      let M' : Subgroup G' := M.map H₁.subtype
      have hM'_ne : M' ≠ ⊥ := by
        intro hbot
        exact hM_ne ((Subgroup.map_eq_bot_iff_of_injective M H₁.subtype_injective).mp hbot)
      have hM'_le_H₂ : M' ≤ H₂ :=
        map_subtype_le_of_sylow_factorization hq hq_ne_p₂ hH₂ hfac12 hM_norm hM_pgroup
      let N : Subgroup G' := Subgroup.normalClosure (M' : Set G')
      have hN_le_H₂ : N ≤ H₂ :=
        normalClosure_le_of_factorization hfac12.symm
          (fun _ hh ↦ conj_smul_map_subtype_eq_of_normal hM_norm hh) hM'_le_H₂
      have hN_ne : N ≠ ⊥ := fun hbot ↦
        hM'_ne (le_bot_iff.mp (hbot ▸ (Subgroup.subset_normalClosure : M' ≤ N)))
      -- Step 5: `N` is solvable as a subgroup of `H₂`, and `G' ⧸ N` is solvable by IH.
      have instSolvN : Group.IsSolvable N :=
        Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hN_le_H₂)
      have hquot_lt : Nat.card (G' ⧸ N) < n := by
        rw [← hcard, ← N.card_mul_index, N.index_eq_card]
        exact lt_mul_of_one_lt_left Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hN_ne)
      have instSolvQ : Group.IsSolvable (G' ⧸ N) := by
        refine ih (Nat.card (G' ⧸ N)) hquot_lt (G' ⧸ N) rfl fun r hr hr_dvdQ ↦ ?_
        have hr_dvdG : r ∣ Nat.card G' := hr_dvdQ.trans (Subgroup.card_quotient_dvd_card N)
        obtain ⟨K, hK⟩ := hHall r hr hr_dvdG
        exact ⟨K.map (QuotientGroup.mk' N), hK.map_quotient N⟩
      exact Group.isSolvable_of_subgroup_quotient N

/-- **Philip Hall's Solvability Criterion (1937)**: a finite group $G$ is solvable if and only if
for every prime $p$ dividing `|G|`, $G$ admits a Hall $p'$-subgroup. -/
theorem isSolvable_iff_forall_exists_isHallPiSubgroup_compl {G : Type u} [Group G] [Finite G] :
    Group.IsSolvable G ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ H : Subgroup G, H.IsHallPiSubgroup ({p}ᶜ) :=
  ⟨fun _ p _ _ ↦ Group.IsSolvable.exists_isHallPiSubgroup ({p}ᶜ),
    isSolvable_of_forall_exists_isHallPiSubgroup_compl⟩

end HallConverse

end Group

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

namespace Subgroup

/-- In $\mathrm{Sym}(3)$, the alternating subgroup $A_3$ of order $3$ and index $2$ is a Hall
$\{2\}^c$-subgroup. -/
theorem isHallPiSubgroup_compl_two_alternatingGroup_fin_three :
    (alternatingGroup (Fin 3)).IsHallPiSubgroup ({2}ᶜ : Set ℕ) := by
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup]
    simp [Nat.factorial]
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm]
    simp [Nat.factorial]
  have hindA3 : (alternatingGroup (Fin 3)).index = 2 := by
    have hm := (alternatingGroup (Fin 3)).card_mul_index
    rw [hcardA3, hcardS3] at hm
    omega
  rw [isHallPiSubgroup_iff_of_finite]
  refine ⟨isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_, fun p hp hp2 hdvd ↦ ?_⟩
  · rw [hcardA3] at hdvd
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd
    subst hp3
    simp
  · rw [hindA3] at hdvd
    have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
    exact hp2 hp_eq

/-- In $\mathrm{Sym}(3)$, the transposition subgroup $\langle (0\ 1) \rangle$ of order $2$ and
index $3$ is a Hall $\{3\}^c$-subgroup. -/
theorem isHallPiSubgroup_compl_three_zpowers_swap_zero_one_fin_three :
    (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).IsHallPiSubgroup ({3}ᶜ : Set ℕ) := by
  have h2 := isHallPiSubgroup_two_zpowers_swap_zero_one_fin_three
  have hcard : Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
    rw [Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩]
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm]
    simp [Nat.factorial]
  have hind : (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).index = 3 := by
    have hm := (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).card_mul_index
    rw [hcard, hcardS3] at hm
    omega
  rw [isHallPiSubgroup_iff_of_finite]
  refine ⟨h2.isPiGroup.mono (by intro r hr; rw [Set.mem_singleton_iff.mp hr]; decide),
    fun p hp hp3 hdvd ↦ ?_⟩
  rw [hind] at hdvd
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)

/-- Sharpness witness: the non-solvable simple group $A_5$ has no Hall $\{2\}^c$-subgroup (since
any Hall $\{2\}^c$-subgroup of $A_5$ is a Hall $\{3, 5\}$-subgroup, which does not exist). -/
theorem not_exists_isHallPiSubgroup_compl_two_alternatingGroup_fin_five :
    ¬ ∃ H : Subgroup (alternatingGroup (Fin 5)), H.IsHallPiSubgroup ({2}ᶜ : Set ℕ) := by
  rintro ⟨H, hH⟩
  apply not_exists_isHallPiSubgroup_three_five_alternatingGroup_fin_five
  refine ⟨H, isHallPiSubgroup_iff_of_finite.mpr ⟨?_, fun p hp hp35 ↦ ?_⟩⟩
  · rw [isPiGroup_iff_prime_dvd_card]
    intro p hp hdvd
    have hp_dvdA5 : p ∣ 2 ^ 2 * (3 * 5) := by
      have hcardA5 : Nat.card (alternatingGroup (Fin 5)) = 2 ^ 2 * (3 * 5) := by
        rw [nat_card_alternatingGroup]
        simp [Nat.factorial]
      exact hcardA5 ▸ hdvd.trans H.card_subgroup_dvd_card
    have hp_ne2 : p ≠ 2 := (isPiGroup_iff_prime_dvd_card.mp hH.isPiGroup) p hp hdvd
    rcases hp.dvd_mul.mp hp_dvdA5 with hp4 | hp15
    · exact (hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow hp4))).elim
    · rcases hp.dvd_mul.mp hp15 with hp3 | hp5
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3]
        simp
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hp5]
        simp
  · have hp_ne2 : p ≠ 2 := by
      rcases hp35 with rfl | rfl <;> decide
    exact hH.not_dvd_index hp hp_ne2

end Subgroup

namespace Group

/-- Positive non-vacuity witness on $\mathrm{Sym}(3)$: $\mathrm{Sym}(3)$ is solvable and
explicitly satisfies the Hall $p'$-subgroup hypothesis for every prime $p \mid |\mathrm{Sym}(3)|$
(via $A_3$ for $p = 2$ and $\langle (0\ 1) \rangle$ for $p = 3$). -/
theorem perm_fin_three_hall_compl_witness :
    Group.IsSolvable (Equiv.Perm (Fin 3)) ∧
      ∀ p : ℕ, p.Prime → p ∣ Nat.card (Equiv.Perm (Fin 3)) →
        ∃ H : Subgroup (Equiv.Perm (Fin 3)), H.IsHallPiSubgroup ({p}ᶜ) := by
  have hHall : ∀ p : ℕ, p.Prime → p ∣ Nat.card (Equiv.Perm (Fin 3)) →
      ∃ H : Subgroup (Equiv.Perm (Fin 3)), H.IsHallPiSubgroup ({p}ᶜ) := by
    intro p hp hdvd
    have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 2 * 3 := by
      rw [Nat.card_perm]
      simp [Nat.factorial]
    rw [hcardS3] at hdvd
    rcases hp.dvd_mul.mp hdvd with hp2 | hp3
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2]
      exact ⟨alternatingGroup (Fin 3),
        Subgroup.isHallPiSubgroup_compl_two_alternatingGroup_fin_three⟩
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3]
      exact ⟨Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1),
        Subgroup.isHallPiSubgroup_compl_three_zpowers_swap_zero_one_fin_three⟩
  exact ⟨Group.isSolvable_of_forall_exists_isHallPiSubgroup_compl hHall, hHall⟩

end Group

end Witnesses
