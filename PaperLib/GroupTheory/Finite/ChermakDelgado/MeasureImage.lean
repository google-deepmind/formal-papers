module

public import PaperLib.GroupTheory.Finite.ChermakDelgado.Subnormality
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.PGroup.NormalAbelian

/-!
# Maximal-Member Lattice Restriction, Subnormal Sylow Nilpotency, and Measure Image Bound

This module develops three structural theorems on the Chermak–Delgado lattice and measure of a
finite group $G$:

- **Maximal-member restriction ($\mathcal{CD}(M(G)) \simeq_o \mathcal{CD}(G)$)**: restricting to
  the greatest Chermak–Delgado subgroup $M(G) = \mathrm{chermakDelgadoMax}(G)$ preserves the
  maximum measure $m^*(M(G)) = m^*(G)$ and the maximizing predicate, yielding a canonical order
  isomorphism `ChermakDelgado.chermakDelgadoMaxOrderIso` between $\mathcal{CD}(M(G))$ and
  $\mathcal{CD}(G)$.
- **Subnormal Sylow criterion and interval nilpotency**: any subnormal Sylow $p$-subgroup of a
  finite group $G$ is normal (`Sylow.normal_of_isSubnormal`); consequently, if every subgroup of $G$
  containing $Z(G)$ is Chermak–Delgado, then $G$ is nilpotent
  (`Group.isNilpotent_of_center_le_imp_isChermakDelgado`).
- **Tărnăuceanu's measure-image lower bound and proper sublattice theorem**: if for each prime
  divisor $p \mid \lvert G \rvert$ a Sylow $p$-subgroup $P_p$ has $\lvert Z(P_p) \rvert = p^{n_p}$,
  then
  $1 + \sum_{p \mid \lvert G \rvert} n_p \le \lvert \mathrm{Im}(m_G) \rvert$
  (`Group.one_add_sum_sylow_center_le_natCard_range_chermakDelgadoMeasure`); in particular, every
  nontrivial finite group satisfies $\lvert \mathrm{Im}(m_G) \rvert \ge 2$, possesses a
  non-Chermak–Delgado subgroup, and has
  $\lvert \mathcal{CD}(G) \rvert < \lvert \mathrm{Sub}(G) \rvert$.
- **Domain-authentic `[Nontrivial]` witnesses**: $\mathrm{Sym}(\mathrm{Fin}\, 3)$ attains at least
  $3$ distinct Chermak–Delgado measures ($\{4, 6, 9\}$) and satisfies
  $\lvert \mathcal{CD}(M(\mathrm{Sym}(\mathrm{Fin}\, 3))) \rvert = 1$, while the quaternion
  group $Q_8$ (`QuaternionGroup 2`) attains at least $2$ distinct Chermak–Delgado measures.

## Main declarations

- `Group.maxChermakDelgadoMeasure_chermakDelgadoMax`,
  `Subgroup.isChermakDelgado_map_subtype_chermakDelgadoMax_iff`,
  `Subgroup.isChermakDelgado_subgroupOf_chermakDelgadoMax_iff`,
  `ChermakDelgado.chermakDelgadoMaxOrderIso`, `ChermakDelgado.chermakDelgadoMaxOrderIso_def`,
  `ChermakDelgado.toSubgroup_chermakDelgadoMaxOrderIso`,
  `ChermakDelgado.toSubgroup_chermakDelgadoMaxOrderIso_symm`.
- `Sylow.normal_of_isSubnormal`, `Group.isNilpotent_of_center_le_imp_isChermakDelgado`.
- `Sylow.natCard_center_eq_of_sylow`, `Sylow.one_le_factorization_natCard_center`,
  `Group.one_add_sum_sylow_center_le_natCard_range_chermakDelgadoMeasure`,
  `Group.two_le_natCard_range_chermakDelgadoMeasure_of_nontrivial`,
  `Group.exists_not_isChermakDelgado_of_nontrivial`,
  `ChermakDelgado.natCard_lt_natCard_subgroup_of_nontrivial`.
- `Group.natCard_range_chermakDelgadoMeasure_perm_fin_three`,
  `Group.two_le_natCard_range_chermakDelgadoMeasure_quaternion_two`,
  `ChermakDelgado.natCard_chermakDelgadoMax_perm_fin_three`.

## References

* Georgiana Fasolă, Marius Tărnăuceanu, *Finite groups with large Chermak-Delgado lattices*,
  arXiv:2209.00705 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

private lemma natCard_lt_of_lt_top {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H < ⊤) : Nat.card H < Nat.card G := by
  have hidx0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hidx1 : H.index ≠ 1 := fun h1 ↦ hH.ne (Subgroup.index_eq_one.mp h1)
  calc Nat.card H = Nat.card H * 1 := (mul_one _).symm
    _ < Nat.card H * H.index := Nat.mul_lt_mul_of_pos_left (by omega) Nat.card_pos
    _ = Nat.card G := H.card_mul_index

/-! ### 1. Maximal-Member Lattice Restriction $\mathcal{CD}(M(G)) \simeq_o \mathcal{CD}(G)$ -/

private lemma map_subtype_centralizer_eq_inf {G : Type*} [Group G] (H : Subgroup G)
    (K : Subgroup H) :
    (Subgroup.centralizer (K : Set H)).map H.subtype =
      H ⊓ Subgroup.centralizer ((K.map H.subtype : Subgroup G) : Set G) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.property, Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro z ⟨k, hk, rfl⟩
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hy k hk)
  · rintro ⟨hxH, hxC⟩
    refine ⟨⟨x, hxH⟩, Subgroup.mem_centralizer_iff.mpr fun k hk ↦ Subtype.ext ?_, rfl⟩
    exact Subgroup.mem_centralizer_iff.mp hxC (k : G) (Subgroup.mem_map_of_mem H.subtype hk)

private lemma chermakDelgadoMeasure_le_map_subtype {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (K : Subgroup H) :
    K.chermakDelgadoMeasure ≤ (K.map H.subtype).chermakDelgadoMeasure := by
  rw [Subgroup.chermakDelgadoMeasure_def, Subgroup.chermakDelgadoMeasure_def]
  have hcardK : Nat.card K = Nat.card ↥(K.map H.subtype) :=
    Nat.card_congr (K.equivMapOfInjective H.subtype H.subtype_injective).toEquiv
  have hcardC : Nat.card ↥(Subgroup.centralizer (K : Set H)) =
      Nat.card ↥((Subgroup.centralizer (K : Set H)).map H.subtype) :=
    Nat.card_congr ((Subgroup.centralizer (K : Set H)).equivMapOfInjective
      H.subtype H.subtype_injective).toEquiv
  have hC_le : (Subgroup.centralizer (K : Set H)).map H.subtype ≤
      Subgroup.centralizer ((K.map H.subtype : Subgroup G) : Set G) := by
    rw [map_subtype_centralizer_eq_inf]; exact inf_le_right
  rw [hcardK, hcardC]
  exact Nat.mul_le_mul_left _
    (Nat.card_le_card_of_injective (Subgroup.inclusion hC_le) (Subgroup.inclusion_injective hC_le))

private lemma chermakDelgadoMeasure_eq_map_subtype_of_centralizer_le {G : Type*} [Group G]
    {H : Subgroup G} {K : Subgroup H}
    (hC : Subgroup.centralizer ((K.map H.subtype : Subgroup G) : Set G) ≤ H) :
    K.chermakDelgadoMeasure = (K.map H.subtype).chermakDelgadoMeasure := by
  rw [Subgroup.chermakDelgadoMeasure_def, Subgroup.chermakDelgadoMeasure_def]
  have hcardK : Nat.card K = Nat.card ↥(K.map H.subtype) :=
    Nat.card_congr (K.equivMapOfInjective H.subtype H.subtype_injective).toEquiv
  have hC_eq : (Subgroup.centralizer (K : Set H)).map H.subtype =
      Subgroup.centralizer ((K.map H.subtype : Subgroup G) : Set G) := by
    rw [map_subtype_centralizer_eq_inf, inf_of_le_right hC]
  have hcardC : Nat.card ↥(Subgroup.centralizer (K : Set H)) =
      Nat.card ↥(Subgroup.centralizer ((K.map H.subtype : Subgroup G) : Set G)) := by
    rw [← hC_eq]
    exact Nat.card_congr ((Subgroup.centralizer (K : Set H)).equivMapOfInjective
      H.subtype H.subtype_injective).toEquiv
  rw [hcardK, hcardC]

namespace Group

section MaximalMemberRestriction

variable (G : Type*) [Group G] [Finite G]

/-- Restricting a finite group $G$ to its greatest Chermak–Delgado subgroup $M(G)$ preserves the
maximum Chermak–Delgado measure: $m^*(M(G)) = m^*(G)$. -/
theorem maxChermakDelgadoMeasure_chermakDelgadoMax :
    maxChermakDelgadoMeasure (chermakDelgadoMax G) = maxChermakDelgadoMeasure G := by
  let M := chermakDelgadoMax G
  refine le_antisymm ?_ ?_
  · obtain ⟨K, hK⟩ := exists_chermakDelgadoMeasure_eq_max M
    calc maxChermakDelgadoMeasure M = K.chermakDelgadoMeasure := hK.symm
      _ ≤ (K.map M.subtype).chermakDelgadoMeasure := chermakDelgadoMeasure_le_map_subtype M K
      _ ≤ maxChermakDelgadoMeasure G := chermakDelgadoMeasure_le_max _
  · have htop_map : (⊤ : Subgroup M).map M.subtype = M := by
      rw [Subgroup.map_top, Subgroup.range_subtype]
    have hC_le : Subgroup.centralizer (((⊤ : Subgroup M).map M.subtype : Subgroup G) : Set G) ≤
        M := by
      rw [htop_map, ← chermakDelgadoMin_eq_centralizer_max]
      exact chermakDelgadoMin_le_chermakDelgadoMax G
    have htop_eq : (⊤ : Subgroup M).chermakDelgadoMeasure = M.chermakDelgadoMeasure := by
      rw [chermakDelgadoMeasure_eq_map_subtype_of_centralizer_le hC_le, htop_map]
    calc maxChermakDelgadoMeasure G = M.chermakDelgadoMeasure :=
          (Subgroup.isChermakDelgado_iff.mp (isChermakDelgado_chermakDelgadoMax G)).symm
      _ = (⊤ : Subgroup M).chermakDelgadoMeasure := htop_eq.symm
      _ ≤ maxChermakDelgadoMeasure M := chermakDelgadoMeasure_le_max (⊤ : Subgroup M)

end MaximalMemberRestriction

end Group

namespace Subgroup

section MaximalMemberRestriction

variable {G : Type*} [Group G] [Finite G]

/-- A subgroup $K \le M(G)$ pushes forward to a Chermak–Delgado subgroup of $G$ if and only if
$K$ is Chermak–Delgado in $M(G)$. -/
theorem isChermakDelgado_map_subtype_chermakDelgadoMax_iff
    (K : Subgroup (Group.chermakDelgadoMax G)) :
    (K.map (Group.chermakDelgadoMax G).subtype).IsChermakDelgado ↔ K.IsChermakDelgado := by
  let M := Group.chermakDelgadoMax G
  rw [isChermakDelgado_iff, isChermakDelgado_iff, Group.maxChermakDelgadoMeasure_chermakDelgadoMax]
  refine ⟨fun hKm ↦ ?_, fun hK ↦ ?_⟩
  · have hC_cd : (Subgroup.centralizer ((K.map M.subtype : Subgroup G) : Set G)).IsChermakDelgado :=
      (isChermakDelgado_iff.mpr hKm).centralizer
    rw [chermakDelgadoMeasure_eq_map_subtype_of_centralizer_le (Group.le_chermakDelgadoMax hC_cd)]
    exact hKm
  · exact le_antisymm (Group.chermakDelgadoMeasure_le_max _)
      (hK ▸ chermakDelgadoMeasure_le_map_subtype M K)

/-- A subgroup $H \le M(G)$ of $G$ satisfies `IsChermakDelgado` in $M(G)$ (via `subgroupOf`) if
and only if $H$ satisfies `IsChermakDelgado` in $G$. -/
theorem isChermakDelgado_subgroupOf_chermakDelgadoMax_iff {H : Subgroup G}
    (hHM : H ≤ Group.chermakDelgadoMax G) :
    (H.subgroupOf (Group.chermakDelgadoMax G)).IsChermakDelgado ↔ H.IsChermakDelgado := by
  rw [← isChermakDelgado_map_subtype_chermakDelgadoMax_iff, Subgroup.map_subgroupOf_eq_of_le hHM]

end MaximalMemberRestriction

end Subgroup

namespace ChermakDelgado

section MaximalMemberRestriction

variable (G : Type*) [Group G] [Finite G]

/-- Canonical order isomorphism $\mathcal{CD}(M(G)) \simeq_o \mathcal{CD}(G)$ between the
Chermak–Delgado lattice of $M(G)$ and the Chermak–Delgado lattice of $G$. -/
def chermakDelgadoMaxOrderIso :
    ChermakDelgado (Group.chermakDelgadoMax G) ≃o ChermakDelgado G where
  toFun K := ⟨K.toSubgroup.map (Group.chermakDelgadoMax G).subtype,
    (Subgroup.isChermakDelgado_map_subtype_chermakDelgadoMax_iff K.toSubgroup).mpr
      K.isChermakDelgado⟩
  invFun H := ⟨H.toSubgroup.subgroupOf (Group.chermakDelgadoMax G),
    (Subgroup.isChermakDelgado_subgroupOf_chermakDelgadoMax_iff
      (Group.le_chermakDelgadoMax H.isChermakDelgado)).mpr H.isChermakDelgado⟩
  left_inv K := ChermakDelgado.ext
    (Subgroup.comap_map_eq_self_of_injective (Group.chermakDelgadoMax G).subtype_injective
      K.toSubgroup)
  right_inv H := ChermakDelgado.ext
    (Subgroup.map_subgroupOf_eq_of_le (Group.le_chermakDelgadoMax H.isChermakDelgado))
  map_rel_iff' := Subgroup.map_subtype_le_map_subtype

/-- Definitional expansion of `ChermakDelgado.chermakDelgadoMaxOrderIso`. -/
theorem chermakDelgadoMaxOrderIso_def :
    chermakDelgadoMaxOrderIso G =
      { toFun := fun K ↦ ⟨K.toSubgroup.map (Group.chermakDelgadoMax G).subtype,
          (Subgroup.isChermakDelgado_map_subtype_chermakDelgadoMax_iff K.toSubgroup).mpr
            K.isChermakDelgado⟩
        invFun := fun H ↦ ⟨H.toSubgroup.subgroupOf (Group.chermakDelgadoMax G),
          (Subgroup.isChermakDelgado_subgroupOf_chermakDelgadoMax_iff
            (Group.le_chermakDelgadoMax H.isChermakDelgado)).mpr H.isChermakDelgado⟩
        left_inv := fun K ↦ ChermakDelgado.ext
          (Subgroup.comap_map_eq_self_of_injective (Group.chermakDelgadoMax G).subtype_injective
            K.toSubgroup)
        right_inv := fun H ↦ ChermakDelgado.ext
          (Subgroup.map_subgroupOf_eq_of_le (Group.le_chermakDelgadoMax H.isChermakDelgado))
        map_rel_iff' := Subgroup.map_subtype_le_map_subtype } := rfl

variable {G} in
/-- The underlying subgroup of `chermakDelgadoMaxOrderIso G K` is the image of `K.toSubgroup` in
$G$. -/
@[simp, grind =]
theorem toSubgroup_chermakDelgadoMaxOrderIso
    (K : ChermakDelgado (Group.chermakDelgadoMax G)) :
    (chermakDelgadoMaxOrderIso G K).toSubgroup =
      K.toSubgroup.map (Group.chermakDelgadoMax G).subtype := rfl

variable {G} in
/-- The underlying subgroup of `(chermakDelgadoMaxOrderIso G).symm H` is `H.toSubgroup` viewed
inside $M(G)$. -/
@[simp, grind =]
theorem toSubgroup_chermakDelgadoMaxOrderIso_symm (H : ChermakDelgado G) :
    ((chermakDelgadoMaxOrderIso G).symm H).toSubgroup =
      H.toSubgroup.subgroupOf (Group.chermakDelgadoMax G) := rfl

end MaximalMemberRestriction

end ChermakDelgado

/-! ### 2. Subnormal Sylow Criterion and Interval Nilpotency -/

private lemma normal_of_isPGroup_of_not_dvd_index_of_isSubnormal.{u} {p : ℕ} [Fact p.Prime] :
    ∀ (n : ℕ) {G : Type u} [Group G] [Finite G] (Q : Subgroup G),
      Nat.card G = n → IsPGroup p Q → ¬ p ∣ Q.index → Q.IsSubnormal → Q.Normal := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ _ Q hcard hQp hQidx hQsn
    rcases hQsn.lt_normal with rfl | ⟨K, hKnorm, hQK, hKlt⟩
    · exact Subgroup.normal_top
    · have hK_lt_n : Nat.card K < n := hcard ▸ natCard_lt_of_lt_top hKlt
      let Q₀ : Subgroup K := Q.subgroupOf K
      have hQ₀_p : IsPGroup p Q₀ := hQp.of_equiv (Subgroup.subgroupOfEquivOfLe hQK).symm
      have hQ₀_sn : Q₀.IsSubnormal := hQsn.subgroupOf
      have hQ₀_idx_dvd : Q₀.index ∣ Q.index := by
        have hmul : Nat.card Q * Q₀.index ∣ Nat.card Q * Q.index := by
          have hcardQ₀ : Nat.card Q₀ = Nat.card Q :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQK).toEquiv
          rw [Q.card_mul_index, ← hcardQ₀, Q₀.card_mul_index]
          exact K.card_subgroup_dvd_card
        exact Nat.dvd_of_mul_dvd_mul_left Nat.card_pos hmul
      have hQ₀_idx : ¬ p ∣ Q₀.index := fun hdvd ↦ hQidx (hdvd.trans hQ₀_idx_dvd)
      have hQ₀_norm : Q₀.Normal := ih (Nat.card K) hK_lt_n Q₀ rfl hQ₀_p hQ₀_idx hQ₀_sn
      refine ⟨fun q hq g ↦ ?_⟩
      let Q₁ : Subgroup K := (MulAut.conj g • Q : Subgroup G).subgroupOf K
      have hgQ_le_K : (MulAut.conj g • Q : Subgroup G) ≤ K := by
        rintro _ ⟨x, hx, rfl⟩
        exact hKnorm.conj_mem x (hQK hx) g
      have hQ₁_p : IsPGroup p Q₁ := by
        have heq : (MulAut.conj g • Q : Subgroup G) = Q.map (MulAut.conj g).toMonoidHom := rfl
        have hconj_p : IsPGroup p (MulAut.conj g • Q : Subgroup G) :=
          heq ▸ hQp.map (MulAut.conj g).toMonoidHom
        exact hconj_p.of_equiv (Subgroup.subgroupOfEquivOfLe hgQ_le_K).symm
      have hjoin_p : IsPGroup p (Q₀ ⊔ Q₁ : Subgroup K) :=
        IsPGroup.to_sup_of_normal_left hQ₀_p hQ₁_p
      obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hjoin_p
      let r : ℕ := (Q₀.subgroupOf (Q₀ ⊔ Q₁)).index
      have hr_dvd_pow : r ∣ p ^ m := by
        rw [← hm]
        exact Subgroup.index_dvd_card _
      have hr_dvd_idx : r ∣ Q₀.index := by
        have hmul : Nat.card Q₀ * r ∣ Nat.card Q₀ * Q₀.index := by
          have hcard_eq : Nat.card ↥(Q₀.subgroupOf (Q₀ ⊔ Q₁)) = Nat.card Q₀ :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv
          rw [Q₀.card_mul_index, ← hcard_eq, Subgroup.card_mul_index]
          exact (Q₀ ⊔ Q₁).card_subgroup_dvd_card
        exact Nat.dvd_of_mul_dvd_mul_left Nat.card_pos hmul
      have hcop : Nat.Coprime (p ^ m) Q₀.index :=
        ((Fact.out : p.Prime).coprime_pow_of_not_dvd hQ₀_idx).symm
      have hr_eq_one : r = 1 := Nat.eq_one_of_dvd_coprimes hcop hr_dvd_pow hr_dvd_idx
      have hQ₁_le_Q₀ : Q₁ ≤ Q₀ := by
        have htop : Q₀.subgroupOf (Q₀ ⊔ Q₁) = ⊤ := Subgroup.index_eq_one.mp hr_eq_one
        intro x hx
        have hsup : (Q₁ : Subgroup K) ≤ Q₀ ⊔ Q₁ := le_sup_right
        have hx_mem : (⟨x, hsup hx⟩ : ↥(Q₀ ⊔ Q₁)) ∈ Q₀.subgroupOf (Q₀ ⊔ Q₁) :=
          htop ▸ Subgroup.mem_top _
        exact hx_mem
      have hmem_Q₁ : ⟨g * q * g⁻¹, hKnorm.conj_mem q (hQK hq) g⟩ ∈ Q₁ := ⟨q, hq, rfl⟩
      exact hQ₁_le_Q₀ hmem_Q₁

namespace Sylow

/-- Every subnormal Sylow $p$-subgroup of a finite group $G$ is normal in $G$. -/
theorem normal_of_isSubnormal {p : ℕ} {G : Type*} [Group G] [Finite G] [Fact p.Prime]
    {P : Sylow p G} (hsn : (P : Subgroup G).IsSubnormal) : (P : Subgroup G).Normal :=
  normal_of_isPGroup_of_not_dvd_index_of_isSubnormal (Nat.card G) (P : Subgroup G) rfl
    P.isPGroup P.not_dvd_index hsn

end Sylow

namespace Group

/-- **Interval Nilpotency Criterion**: if every subgroup of a finite group $G$ containing $Z(G)$
belongs to $\mathcal{CD}(G)$, then $G$ is nilpotent. -/
theorem isNilpotent_of_center_le_imp_isChermakDelgado {G : Type*} [Group G] [Finite G]
    (hCD : ∀ H : Subgroup G, Subgroup.center G ≤ H → H.IsChermakDelgado) :
    Group.IsNilpotent G := by
  refine Group.isNilpotent_iff_forall_isPClosed.mpr fun p hp ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  refine (Group.isPClosed_iff_forall_sylow_normal hp).mpr fun P ↦ ?_
  let K : Subgroup G := (P : Subgroup G) ⊔ Subgroup.center G
  have hK_subn : K.IsSubnormal := (hCD K le_sup_right).isSubnormal
  have hK_norm : K ≤ Subgroup.normalizer ((P : Subgroup G) : Set G) := by
    refine sup_le Subgroup.le_normalizer fun z hz ↦ Subgroup.mem_normalizer_iff.mpr fun x ↦ ?_
    have hzx : z * x = x * z := (Subgroup.mem_center_iff.mp hz x).symm
    simp [mul_assoc, hzx]
  have hnorm_sub : ((P : Subgroup G).subgroupOf K).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hK_norm
  exact Sylow.normal_of_isSubnormal
    (Subgroup.IsSubnormal.step (P : Subgroup G) K le_sup_left hK_subn hnorm_sub)

end Group

/-! ### 3. Tărnăuceanu's Image Lower Bound and Proper Lattice Corollary -/

namespace Sylow

/-- All Sylow $p$-subgroups of a finite group $G$ have centers of the same cardinality. -/
theorem natCard_center_eq_of_sylow {p : ℕ} {G : Type*} [Group G] [Finite G] [Fact p.Prime]
    (P Q : Sylow p G) : Nat.card (Subgroup.center P) = Nat.card (Subgroup.center Q) := by
  let e : P ≃* Q := Sylow.equiv P Q
  have hmap : (Subgroup.center P).map (e : P →* Q) = Subgroup.center Q :=
    Subgroup.map_center_eq e
  have heqv : Subgroup.center P ≃ Subgroup.center Q :=
    ((e.subgroupMap (Subgroup.center P)).trans (MulEquiv.subgroupCongr hmap)).toEquiv
  exact Nat.card_congr heqv

/-- If $p$ is a prime dividing $\lvert G \rvert$, then $p$ divides $\lvert Z(P) \rvert$ for every
Sylow $p$-subgroup $P$ of $G$, i.e., $1 \le v_p(\lvert Z(P) \rvert)$. -/
theorem one_le_factorization_natCard_center {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (hdvd : p ∣ Nat.card G) (P : Sylow p G) :
    1 ≤ (Nat.card (Subgroup.center P)).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hne_bot : (P : Subgroup G) ≠ ⊥ := P.ne_bot_of_dvd_card hdvd
  have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot _).mpr hne_bot
  have : Nontrivial (Subgroup.center P) := P.isPGroup.center_nontrivial
  have hlt : 1 < Nat.card (Subgroup.center P) := Finite.one_lt_card
  have hc_p : IsPGroup p (Subgroup.center P) := P.isPGroup.to_subgroup (Subgroup.center P)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hc_p
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hk
    omega
  rw [hk, hp.factorization_pow, Finsupp.single_eq_same]
  omega

end Sylow

namespace Group

/-- **Tărnăuceanu's Image Lower Bound**: if $G$ is a finite group and for each prime
$p \mid \lvert G \rvert$ the center of a Sylow $p$-subgroup $P_p$ has cardinality $p^{n_p}$, then
the image of the Chermak–Delgado measure $m_G$ has at least $1 + \sum_{p \mid \lvert G \rvert} n_p$
distinct values. -/
theorem one_add_sum_sylow_center_le_natCard_range_chermakDelgadoMeasure
    (G : Type*) [Group G] [Finite G]
    (P : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → Sylow p G)
    (n : ℕ → ℕ)
    (hn : ∀ (p : ℕ) (hp : p.Prime) (hdvd : p ∣ Nat.card G),
      Nat.card (Subgroup.center (P p hp hdvd)) = p ^ n p) :
    1 + ∑ p ∈ (Nat.card G).primeFactors, n p ≤
      Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) := by
  classical
  let S := (Nat.card G).primeFactors
  let I := Option (Σ p : S, ↥(Finset.Icc 1 (n p.val)))
  have hcard_I : Nat.card I = 1 + ∑ p ∈ S, n p := by
    rw [Finite.card_option, Nat.card_sigma, add_comm]
    congr 1
    calc ∑ p : S, Nat.card ↥(Finset.Icc 1 (n p.val))
        = ∑ p : S, (Finset.Icc 1 (n p.val)).card := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = ∑ p : S, n p.val := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Nat.card_Icc]; omega
      _ = ∑ p ∈ S, n p := Finset.sum_coe_sort S n
  have hex_sub : ∀ (p : S) (k : ↥(Finset.Icc 1 (n p.val))),
      ∃ H : Subgroup G,
        H.chermakDelgadoMeasure.factorization p.val = (Nat.card G).factorization p.val + k.val ∧
        ∀ q : ℕ, q ≠ p.val →
          H.chermakDelgadoMeasure.factorization q ≤ (Nat.card G).factorization q := by
    intro pS kI
    have hp : pS.val.Prime := Nat.prime_of_mem_primeFactors pS.property
    have hdvd : pS.val ∣ Nat.card G := Nat.dvd_of_mem_primeFactors pS.property
    have : Fact pS.val.Prime := ⟨hp⟩
    let P₀ := P pS.val hp hdvd
    have hk_le : kI.val ≤ n pS.val := (Finset.mem_Icc.mp kI.property).2
    obtain ⟨K₀, _, _, hK₀_le, hK₀_card⟩ :=
      P₀.isPGroup.exists_normal_between_card_eq_pow (M := ⊥) (N := Subgroup.center P₀)
        bot_le (by simp) (hn pS.val hp hdvd) (Nat.zero_le kI.val) hk_le
    let H : Subgroup G := K₀.map (P₀ : Subgroup G).subtype
    have hH_card : Nat.card H = pS.val ^ kI.val := by
      have heq := Nat.card_congr
        (K₀.equivMapOfInjective (P₀ : Subgroup G).subtype
          (P₀ : Subgroup G).subtype_injective).toEquiv
      exact heq.symm.trans hK₀_card
    have hP₀_le_C : (P₀ : Subgroup G) ≤ Subgroup.centralizer (H : Set G) := by
      intro x hx
      refine Subgroup.mem_centralizer_iff.mpr ?_
      rintro _ ⟨⟨y, hyP⟩, hyK, rfl⟩
      have hyZ : (⟨y, hyP⟩ : P₀) ∈ Subgroup.center P₀ := hK₀_le hyK
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hyZ ⟨x, hx⟩).symm
    let C : ℕ := Nat.card ↥(Subgroup.centralizer (H : Set G))
    have hC_ne : C ≠ 0 := Nat.card_pos.ne'
    have hG_ne : Nat.card G ≠ 0 := Nat.card_pos.ne'
    have hC_dvd_G : C ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
    have hP₀_dvd_C : pS.val ^ (Nat.card G).factorization pS.val ∣ C := by
      rw [← P₀.card_eq_multiplicity]
      exact Subgroup.card_dvd_of_le hP₀_le_C
    have hC_fac_le : C.factorization ≤ (Nat.card G).factorization :=
      (Nat.factorization_le_iff_dvd hC_ne hG_ne).mpr hC_dvd_G
    have hC_fac_p : C.factorization pS.val = (Nat.card G).factorization pS.val :=
      le_antisymm (hC_fac_le pS.val) ((hp.pow_dvd_iff_le_factorization hC_ne).mp hP₀_dvd_C)
    have hM_eq : H.chermakDelgadoMeasure = pS.val ^ kI.val * C := by
      rw [Subgroup.chermakDelgadoMeasure_def, hH_card]
    have hpk_ne : pS.val ^ kI.val ≠ 0 := pow_ne_zero kI.val hp.ne_zero
    have hM_fac : H.chermakDelgadoMeasure.factorization =
        Finsupp.single pS.val kI.val + C.factorization := by
      rw [hM_eq, Nat.factorization_mul hpk_ne hC_ne, hp.factorization_pow]
    refine ⟨H, ?_, ?_⟩
    · rw [hM_fac, add_apply, Finsupp.single_eq_same, hC_fac_p, add_comm]
    · intro q hqp
      rw [hM_fac, add_apply, Finsupp.single_eq_of_ne hqp, zero_add]
      exact hC_fac_le q
  let subOf : I → Subgroup G
    | none => ⊥
    | some ⟨p, k⟩ => Classical.choose (hex_sub p k)
  let φ : I → Set.range (Subgroup.chermakDelgadoMeasure (G := G)) :=
    fun i ↦ ⟨(subOf i).chermakDelgadoMeasure, subOf i, rfl⟩
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have hm_eq : (subOf i).chermakDelgadoMeasure = (subOf j).chermakDelgadoMeasure :=
      congrArg Subtype.val hij
    rcases i with _ | ⟨p₁, k₁⟩ <;> rcases j with _ | ⟨p₂, k₂⟩
    · rfl
    · have hspec := Classical.choose_spec (hex_sub p₂ k₂)
      have hfac := congrArg (fun m ↦ Nat.factorization m p₂.val) hm_eq
      dsimp only [subOf] at hfac
      rw [Subgroup.chermakDelgadoMeasure_bot, hspec.1] at hfac
      have hk₂_ge : 1 ≤ k₂.val := (Finset.mem_Icc.mp k₂.property).1
      omega
    · have hspec := Classical.choose_spec (hex_sub p₁ k₁)
      have hfac := congrArg (fun m ↦ Nat.factorization m p₁.val) hm_eq
      dsimp only [subOf] at hfac
      rw [Subgroup.chermakDelgadoMeasure_bot, hspec.1] at hfac
      have hk₁_ge : 1 ≤ k₁.val := (Finset.mem_Icc.mp k₁.property).1
      omega
    · have hspec₁ := Classical.choose_spec (hex_sub p₁ k₁)
      have hspec₂ := Classical.choose_spec (hex_sub p₂ k₂)
      have hfac := congrArg (fun m ↦ Nat.factorization m p₁.val) hm_eq
      dsimp only [subOf] at hfac
      by_cases hp12 : p₁.val = p₂.val
      · have hp_sub : p₁ = p₂ := Subtype.ext hp12
        subst hp_sub
        rw [hspec₁.1, hspec₂.1] at hfac
        have hk_sub : k₁ = k₂ := Subtype.ext (by omega)
        subst hk_sub
        rfl
      · exfalso
        have hle := hspec₂.2 p₁.val hp12
        rw [hspec₁.1] at hfac
        have hk₁_ge : 1 ≤ k₁.val := (Finset.mem_Icc.mp k₁.property).1
        omega
  have : Finite (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) :=
    (Set.finite_range _).to_subtype
  rw [← hcard_I]
  exact Nat.card_le_card_of_injective φ hφ_inj

/-- Every nontrivial finite group $G$ takes at least $2$ distinct Chermak–Delgado measure
values. -/
theorem two_le_natCard_range_chermakDelgadoMeasure_of_nontrivial
    {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    2 ≤ Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) := by
  classical
  have hG_gt_one : 1 < Nat.card G := Finite.one_lt_card
  have hne_pf : (Nat.card G).primeFactors.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, ne_eq, Nat.primeFactors_eq_empty]
    omega
  obtain ⟨p, hp_mem⟩ := hne_pf
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hdvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
  let P : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → Sylow q G := fun q hq _ ↦ by
    have : Fact q.Prime := ⟨hq⟩
    exact Classical.arbitrary (Sylow q G)
  let n : ℕ → ℕ := fun q ↦
    if h : q.Prime ∧ q ∣ Nat.card G then
      (Nat.card (Subgroup.center (P q h.1 h.2))).factorization q
    else 0
  have hn : ∀ (q : ℕ) (hq : q.Prime) (hqd : q ∣ Nat.card G),
      Nat.card (Subgroup.center (P q hq hqd)) = q ^ n q := by
    intro q hq hqd
    have : Fact q.Prime := ⟨hq⟩
    have hc_p : IsPGroup q (Subgroup.center (P q hq hqd)) :=
      (P q hq hqd).isPGroup.to_subgroup _
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hc_p
    have hnq : n q = k := by
      dsimp only [n]
      split_ifs with hcond
      · rw [hk, hq.factorization_pow, Finsupp.single_eq_same]
      · exact absurd ⟨hq, hqd⟩ hcond
    rw [hnq, hk]
  have hbound := one_add_sum_sylow_center_le_natCard_range_chermakDelgadoMeasure G P n hn
  have h1_le_np : 1 ≤ n p := by
    dsimp only [n]
    split_ifs with hcond
    · exact Sylow.one_le_factorization_natCard_center hp hdvd (P p hp hdvd)
    · exact absurd ⟨hp, hdvd⟩ hcond
  have hnp_le_sum : n p ≤ ∑ q ∈ (Nat.card G).primeFactors, n q :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp_mem
  omega

/-- Every nontrivial finite group $G$ possesses at least one subgroup that is not
Chermak–Delgado. -/
theorem exists_not_isChermakDelgado_of_nontrivial
    {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    ∃ H : Subgroup G, ¬ H.IsChermakDelgado := by
  by_contra hall
  push Not at hall
  have hsub : Set.range (Subgroup.chermakDelgadoMeasure (G := G)) ⊆
      {maxChermakDelgadoMeasure G} := by
    rintro _ ⟨H, rfl⟩
    exact Set.mem_singleton_iff.mpr (Subgroup.isChermakDelgado_iff.mp (hall H))
  have : Finite (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) :=
    (Set.finite_range _).to_subtype
  have hcard_le : Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) ≤ 1 := by
    let g : Set.range (Subgroup.chermakDelgadoMeasure (G := G)) →
        ({maxChermakDelgadoMeasure G} : Set ℕ) := fun x ↦ ⟨x.val, hsub x.property⟩
    have hinj : Function.Injective g := fun x y hxy ↦
      Subtype.ext (congrArg (Subtype.val : ({maxChermakDelgadoMeasure G} : Set ℕ) → ℕ) hxy)
    simpa using Nat.card_le_card_of_injective g hinj
  have h2 := two_le_natCard_range_chermakDelgadoMeasure_of_nontrivial (G := G)
  omega

end Group

namespace ChermakDelgado

/-- For every nontrivial finite group $G$, $\mathcal{CD}(G)$ is a proper sublattice of
$\mathrm{Sub}(G)$: $\lvert \mathcal{CD}(G) \rvert < \lvert \mathrm{Sub}(G) \rvert$. -/
theorem natCard_lt_natCard_subgroup_of_nontrivial
    {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    Nat.card (ChermakDelgado G) < Nat.card (Subgroup G) := by
  classical
  obtain ⟨H₀, hH₀⟩ := Group.exists_not_isChermakDelgado_of_nontrivial (G := G)
  have hnot_mem : ∀ K : ChermakDelgado G, K.toSubgroup ≠ H₀ := fun K heq ↦
    hH₀ (heq ▸ K.isChermakDelgado)
  let instCD : Fintype (ChermakDelgado G) := Fintype.ofFinite _
  let instSub : Fintype (Subgroup G) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem toSubgroup toSubgroup_injective
    (fun ⟨K, hK⟩ ↦ hnot_mem K hK)

end ChermakDelgado

/-! ### 4. Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

private lemma centralizer_zpowers_swap_fin_three :
    Subgroup.centralizer
        ((Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :
          Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) =
      Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  have hcomm : IsMulCommutative ↥(Subgroup.zpowers s) := inferInstance
  refine le_antisymm (fun σ hσ ↦ ?_) (Subgroup.le_centralizer _)
  have hdec : ∀ τ : Equiv.Perm (Fin 3),
      Equiv.swap (0 : Fin 3) 1 * τ = τ * Equiv.swap (0 : Fin 3) 1 →
        τ = 1 ∨ τ = Equiv.swap (0 : Fin 3) 1 := by decide
  rcases hdec σ (Subgroup.mem_centralizer_iff.mp hσ s (Subgroup.mem_zpowers s)) with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers s

private lemma chermakDelgadoMeasure_zpowers_swap_fin_three :
    (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).chermakDelgadoMeasure = 4 := by
  have hord : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
    orderOf_eq_prime (by decide : Equiv.swap (0 : Fin 3) 1 ^ 2 = 1)
      (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1)
  rw [Subgroup.chermakDelgadoMeasure_def, centralizer_zpowers_swap_fin_three, Nat.card_zpowers,
    hord]

/-- In $\mathrm{Sym}(\mathrm{Fin}\, 3)$, the Chermak–Delgado measure attains at least $3$ distinct
values ($\{4, 6, 9\}$). -/
theorem Group.natCard_range_chermakDelgadoMeasure_perm_fin_three :
    3 ≤ Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := Equiv.Perm (Fin 3)))) := by
  let f : Fin 3 → Set.range (Subgroup.chermakDelgadoMeasure (G := Equiv.Perm (Fin 3)))
    | 0 => ⟨4, Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1),
        chermakDelgadoMeasure_zpowers_swap_fin_three⟩
    | 1 => ⟨6, ⊥, by rw [Subgroup.chermakDelgadoMeasure_bot, Nat.card_perm, Nat.card_fin]; rfl⟩
    | 2 => ⟨9, alternatingGroup (Fin 3), by
        rw [← Group.maxChermakDelgadoMeasure_perm_fin_three]
        exact Subgroup.isChermakDelgado_iff.mp
          Subgroup.isChermakDelgado_alternatingGroup_fin_three⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have : Finite (Set.range (Subgroup.chermakDelgadoMeasure (G := Equiv.Perm (Fin 3)))) :=
    (Set.finite_range _).to_subtype
  simpa using Nat.card_le_card_of_injective f hfinj

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) attains at least $2$ distinct Chermak–Delgado
measure values. -/
theorem Group.two_le_natCard_range_chermakDelgadoMeasure_quaternion_two :
    2 ≤ Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := QuaternionGroup 2))) :=
  Group.two_le_natCard_range_chermakDelgadoMeasure_of_nontrivial

/-- In $\mathrm{Sym}(\mathrm{Fin}\, 3)$, the Chermak–Delgado lattice of
$M(\mathrm{Sym}(\mathrm{Fin}\, 3))$ has cardinality $1$, matching
$\lvert \mathcal{CD}(\mathrm{Sym}(\mathrm{Fin}\, 3)) \rvert = 1$. -/
theorem ChermakDelgado.natCard_chermakDelgadoMax_perm_fin_three :
    Nat.card (ChermakDelgado (Group.chermakDelgadoMax (Equiv.Perm (Fin 3)))) = 1 := by
  rw [Nat.card_congr (ChermakDelgado.chermakDelgadoMaxOrderIso (Equiv.Perm (Fin 3))).toEquiv]
  have hsub : Subsingleton (ChermakDelgado (Equiv.Perm (Fin 3))) :=
    ⟨fun H K ↦ ChermakDelgado.ext
      ((Subgroup.isChermakDelgado_perm_fin_three_iff.mp H.isChermakDelgado).trans
        (Subgroup.isChermakDelgado_perm_fin_three_iff.mp K.isChermakDelgado).symm)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, inferInstance⟩

end Witnesses
