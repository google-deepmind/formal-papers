module

public import PaperLib.GroupTheory.Finite.Hall.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Complement.Local
import TauCeti.GroupTheory.Index.Basic

/-!
# Philip Hall's Solvable Theorems, Nilpotent Decompositions, and Witnesses

Philip Hall's existence, dominance, conjugacy, complementation, and $\pi$-core theorems for finite
solvable groups, canonical internal direct-product decompositions of finite nilpotent groups, and
concrete separation witnesses on $\mathrm{Sym}(3)$, $\mathrm{Sym}(4)$, and $A_5$.

## Main declarations

- `Group.IsSolvable.exists_isHallPiSubgroup`: Philip Hall's existence theorem for Hall
  $\pi$-subgroups in finite solvable groups.
- `Subgroup.IsHallPiSubgroup.exists_conj_le_of_isPiGroup`: Philip Hall's dominance theorem
  embedding a conjugate of any $\pi$-subgroup into a given Hall $\pi$-subgroup in a finite
  solvable group.
- `Subgroup.IsHallPiSubgroup.exists_le_conj_of_isPiGroup`: right-conjugate form of Philip Hall's
  dominance theorem.
- `Subgroup.IsHallPiSubgroup.exists_conj_eq`: Philip Hall's conjugacy theorem for Hall
  $\pi$-subgroups in finite solvable groups.
- `Group.IsSolvable.exists_isHallPiSubgroup_isComplement'`: Philip Hall's complementation theorem
  producing complementary Hall $\pi$- and $\pi^c$-subgroups in any finite solvable group.
- `Subgroup.IsHallPiSubgroup.normalCore_eq_piCore`: in a finite solvable group, the normal core of
  any Hall $\pi$-subgroup equals $O_\pi(G)$.
- `Subgroup.piCoreProdComplMulEquiv`: canonical internal direct-product decomposition
  $O_\pi(G) \times O_{\pi^c}(G) \simeq_* G$ of a finite nilpotent group.
- `not_exists_isHallPiSubgroup_three_five_alternatingGroup_fin_five`: $A_5$ has no Hall
  $\{3, 5\}$-subgroup.
-/

public section

open scoped Pointwise IsMulCommutative

/-! ### 1. Philip Hall's existence, dominance, and conjugacy theorems -/

section HallSolvable

universe u

private theorem exists_minimal_normal_isPGroup {G : Type*} [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] :
    ∃ (N : Subgroup G) (p : ℕ),
      N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧ p.Prime ∧ IsPGroup p N := by
  let S : Set (Subgroup G) := {K : Subgroup G | K.Normal ∧ K ≠ ⊥}
  have hS : S.Nonempty := ⟨⊤, inferInstance, top_ne_bot⟩
  have hwf : WellFounded ((· < ·) : Subgroup G → Subgroup G → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  let N : Subgroup G := hwf.min S hS
  have hNmem : N ∈ S := hwf.min_mem S hS
  have hNnorm : N.Normal := hNmem.1
  have hNne : N ≠ ⊥ := hNmem.2
  have hNmin : ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N := by
    intro K hKn hKN
    rcases eq_or_lt_of_le hKN with rfl | hlt
    · exact Or.inr rfl
    · by_contra! h
      exact hwf.not_lt_min S ⟨hKn, h.1⟩ hlt
  have hcomm_lt : ⁅N, N⁆ < N := Group.IsSolvable.commutator_lt_of_ne_bot hNne
  have hcomm_bot : ⁅N, N⁆ = ⊥ :=
    (hNmin ⁅N, N⁆ inferInstance hcomm_lt.le).resolve_right hcomm_lt.ne
  have hcomm : IsMulCommutative N := Subgroup.commutator_self_eq_bot_iff.mp hcomm_bot
  have hcard : 1 < Nat.card N := (N.one_lt_card_iff_ne_bot).mpr hNne
  let p := (Nat.card N).minFac
  have hp : p.Prime := Nat.minFac_prime hcard.ne'
  have : Fact p.Prime := ⟨hp⟩
  let P : Subgroup N :=
    { carrier := {x : N | ∃ k : ℕ, x ^ p ^ k = 1}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro a b ⟨ka, ha⟩ ⟨kb, hb⟩
        refine ⟨ka + kb, ?_⟩
        rw [mul_pow, pow_add, pow_mul, ha, one_pow, one_mul, pow_mul', hb, one_pow]
      inv_mem' := by
        rintro a ⟨ka, ha⟩
        exact ⟨ka, by rw [inv_pow, ha, inv_one]⟩ }
  have hPchar : P.Characteristic := by
    rw [Subgroup.characteristic_iff_comap_le]
    rintro ϕ x ⟨k, hk⟩
    exact ⟨k, by simpa [← map_pow] using congrArg ϕ.symm hk⟩
  have hPmap_norm : (P.map N.subtype).Normal := inferInstance
  have hPne : P.map N.subtype ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p (Nat.minFac_dvd _)
    have hxP : x ∈ P := ⟨1, by rw [pow_one, ← hx, pow_orderOf_eq_one]⟩
    intro hbot
    have hx1 : (x : G) = 1 := by
      have hmem : (x : G) ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_map_of_mem _ hxP
      simpa using hmem
    have hx1' : x = 1 := Subtype.ext hx1
    rw [hx1', orderOf_one] at hx
    exact hp.ne_one hx.symm
  have hPeq : P.map N.subtype = N :=
    (hNmin (P.map N.subtype) hPmap_norm (Subgroup.map_subtype_le P)).resolve_left hPne
  have hNP : IsPGroup p N := by
    intro x
    have hx : (x : G) ∈ P.map N.subtype := by rw [hPeq]; exact x.property
    obtain ⟨y, hyP, hyx⟩ := Subgroup.mem_map.mp hx
    have hy : y = x := Subtype.ext hyx
    exact hy ▸ hyP
  exact ⟨N, p, hNnorm, hNne, hcomm, hp, hNP⟩

/-- **Philip Hall's Existence Theorem**: every finite solvable group $G$ admits a Hall
$\pi$-subgroup for any set of natural numbers $\pi$. -/
theorem Group.IsSolvable.exists_isHallPiSubgroup {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] (π : Set ℕ) : ∃ H : Subgroup G, H.IsHallPiSubgroup π := by
  suffices h : ∀ (n : ℕ) (G' : Type u) [Group G'] [Finite G'] [Group.IsSolvable G'],
      Nat.card G' = n → ∃ H : Subgroup G', H.IsHallPiSubgroup π from h (Nat.card G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G' _ _ _ hcard
    by_cases hnt : Nontrivial G'
    · obtain ⟨N, p, hNnorm, hNne, _, hp, hNP⟩ := exists_minimal_normal_isPGroup (G := G')
      have hp_fact : Fact p.Prime := ⟨hp⟩
      let q := QuotientGroup.mk' N
      have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective N
      have hcard_lt : Nat.card (G' ⧸ N) < n := by
        rw [← hcard, ← N.card_mul_index, N.index_eq_card]
        exact lt_mul_of_one_lt_left Nat.card_pos ((N.one_lt_card_iff_ne_bot).mpr hNne)
      obtain ⟨Q, hQ⟩ := ih (Nat.card (G' ⧸ N)) hcard_lt (G' ⧸ N) rfl
      let M := Q.comap q
      have hM_idx : M.index = Q.index := Subgroup.index_comap_of_surjective Q hq_surj
      by_cases hpπ : p ∈ π
      · refine ⟨M, Subgroup.isHallPiSubgroup_iff_of_finite.mpr ⟨?_, fun r hr hrπ ↦
          hM_idx ▸ hQ.not_dvd_index hr hrπ⟩⟩
        refine hQ.1.comap_of_ker_isPiGroup q ?_
        rw [QuotientGroup.ker_mk']
        exact (isPiGroup_singleton_iff_isPGroup.mpr hNP).mono (Set.singleton_subset_iff.mpr hpπ)
      · let N_M : Subgroup M := N.subgroupOf M
        have hNM_le : N ≤ M := by
          intro x hx
          rw [Subgroup.mem_comap]
          have hq1 : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
          rw [hq1]
          exact Q.one_mem
        have hNM_equiv : N_M ≃* N := Subgroup.subgroupOfEquivOfLe hNM_le
        have hNM_norm : N_M.Normal := Subgroup.normal_subgroupOf
        have hquot_equiv : (M ⧸ N_M) ≃* Q := by
          let f : M →* Q := (q.domRestrict M).codRestrict Q fun x ↦ x.property
          have hf_surj : Function.Surjective f := by
            rintro ⟨y, hy⟩
            obtain ⟨x, rfl⟩ := hq_surj y
            exact ⟨⟨x, hy⟩, rfl⟩
          have hker : f.ker = N_M := by
            ext x
            rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
            change (⟨q x.val, x.property⟩ : Q) = 1 ↔ x.val ∈ N
            rw [Subtype.ext_iff]
            exact QuotientGroup.eq_one_iff x.val
          exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
        have hNM_idx : N_M.index = Nat.card Q := by
          rw [N_M.index_eq_card]
          exact Nat.card_congr hquot_equiv.toEquiv
        have hcop : (Nat.card N_M).Coprime N_M.index := by
          rw [Nat.card_congr hNM_equiv.toEquiv, hNM_idx]
          obtain ⟨k, hk⟩ := hNP.exists_card_eq
          rw [hk]
          refine (hp.coprime_iff_not_dvd.mpr fun hdvdQ ↦ ?_).pow_left k
          exact hpπ ((isPiGroup_iff_prime_dvd_card.mp hQ.1) p hp hdvdQ)
        obtain ⟨K₀, hK₀⟩ := Subgroup.exists_right_complement'_of_coprime hcop
        let H := K₀.map M.subtype
        have hK₀_equiv_Q : K₀ ≃* Q :=
          hK₀.symm.QuotientMulEquiv.symm.trans hquot_equiv
        have hH_equiv_K₀ : K₀ ≃* H := K₀.equivMapOfInjective M.subtype M.subtype_injective
        have hH_pi : IsPiGroup π H := (hQ.1.of_equiv hK₀_equiv_Q.symm).of_equiv hH_equiv_K₀
        have hH_idx : H.index = Nat.card N * Q.index := by
          have hk_idx : K₀.index = Nat.card N_M := hK₀.index_eq_card
          rw [Subgroup.index_map_subtype K₀, hk_idx,
            Nat.card_congr hNM_equiv.toEquiv, hM_idx]
        refine ⟨H, Subgroup.isHallPiSubgroup_iff_of_finite.mpr ⟨hH_pi, fun r hr hrπ hdvd ↦ ?_⟩⟩
        rw [hH_idx] at hdvd
        rcases hr.dvd_mul.mp hdvd with hdvdN | hdvdQ
        · obtain ⟨k, hk⟩ := hNP.exists_card_eq
          rw [hk] at hdvdN
          have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hdvdN)
          exact hpπ (hrp ▸ hrπ)
        · exact hQ.not_dvd_index hr hrπ hdvdQ
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨⊤, Subgroup.isHallPiSubgroup_iff_of_finite.mpr
        ⟨IsPiGroup.of_subsingleton π ↥(⊤ : Subgroup G'), fun p hp _ hdvd ↦
          hp.not_dvd_one ((Subgroup.index_top (G := G')) ▸ hdvd)⟩⟩

namespace Subgroup

/-- **Philip Hall's Dominance (Embedding) Theorem**: in a finite solvable group $G$, if $H \le G$
is a Hall $\pi$-subgroup and $K \le G$ is any $\pi$-subgroup, then some $G$-conjugate of $K$ is
contained in $H$. -/
theorem IsHallPiSubgroup.exists_conj_le_of_isPiGroup {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] {π : Set ℕ} {H K : Subgroup G}
    (hH : H.IsHallPiSubgroup π) (hK : IsPiGroup π K) :
    ∃ g : G, MulAut.conj g • K ≤ H := by
  suffices h : ∀ (n : ℕ) (G' : Type u) [Group G'] [Finite G'] [Group.IsSolvable G'],
      Nat.card G' = n → ∀ {H' K' : Subgroup G'},
        H'.IsHallPiSubgroup π → IsPiGroup π K' → ∃ g : G', MulAut.conj g • K' ≤ H' from
    h (Nat.card G) G rfl hH hK
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G' _ _ _ hcard H' K' hH' hK'
    by_cases hnt : Nontrivial G'
    · obtain ⟨N, p, hNnorm, hNne, hNcomm, hp, hNP⟩ := exists_minimal_normal_isPGroup (G := G')
      have hp_fact : Fact p.Prime := ⟨hp⟩
      let q := QuotientGroup.mk' N
      have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective N
      have hcard_lt : Nat.card (G' ⧸ N) < n := by
        rw [← hcard, ← N.card_mul_index, N.index_eq_card]
        exact lt_mul_of_one_lt_left Nat.card_pos ((N.one_lt_card_iff_ne_bot).mpr hNne)
      obtain ⟨gbar, hgbar⟩ := ih (Nat.card (G' ⧸ N)) hcard_lt (G' ⧸ N) rfl
        (hH'.map_quotient N) (hK'.map q)
      obtain ⟨g₁, rfl⟩ := hq_surj gbar
      let K₁ := MulAut.conj g₁ • K'
      have hK₁_pi : IsPiGroup π K₁ :=
        hK'.of_equiv ((MulDistribMulAction.toMulEquiv G' (MulAut.conj g₁)).subgroupMap K')
      have hmap_le : K₁.map q ≤ H'.map q := by
        rintro _ ⟨x, hx, rfl⟩
        have hxK₁ : x ∈ K₁ := hx
        have hx' : (MulAut.conj g₁)⁻¹ • x ∈ K' :=
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hxK₁
        rw [← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv] at hx'
        have hmem_K : q (g₁⁻¹ * x * g₁) ∈ K'.map q := Subgroup.mem_map_of_mem q hx'
        have hmem_smul : MulAut.conj (q g₁) • q (g₁⁻¹ * x * g₁) ∈ MulAut.conj (q g₁) • K'.map q :=
          Subgroup.smul_mem_pointwise_smul (q (g₁⁻¹ * x * g₁)) (MulAut.conj (q g₁)) (K'.map q)
            hmem_K
        have hmem_H : MulAut.conj (q g₁) • q (g₁⁻¹ * x * g₁) ∈ H'.map q := hgbar hmem_smul
        have hsimp : MulAut.conj (q g₁) • q (g₁⁻¹ * x * g₁) = q x := by
          simp [MulAut.smul_def, MulAut.conj_apply, mul_assoc]
        rwa [hsimp] at hmem_H
      have hK₁_le_sup : K₁ ≤ N ⊔ H' := by
        have hc := Subgroup.comap_mono (f := q) hmap_le
        rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
          sup_comm H' N] at hc
        exact le_sup_left.trans hc
      by_cases hpπ : p ∈ π
      · have hNH' : N ≤ H' := by
          have hrel_dvd_idx : H'.relIndex N ∣ H'.index := by
            have hidx_mul : H'.relIndex (H' ⊔ N) * (H' ⊔ N).index = H'.index :=
              Subgroup.relIndex_mul_index le_sup_left
            have hrel_eq : H'.relIndex (H' ⊔ N) = H'.relIndex N :=
              Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal
            exact ⟨(H' ⊔ N).index, by rw [← hrel_eq, hidx_mul]⟩
          have hrel_dvd_card : H'.relIndex N ∣ Nat.card N := Subgroup.relIndex_dvd_card H' N
          obtain ⟨k, hk⟩ := hNP.exists_card_eq
          rw [hk] at hrel_dvd_card
          obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hrel_dvd_card
          rcases eq_or_ne j 0 with rfl | hj0
          · rw [pow_zero, Subgroup.relIndex_eq_one] at hj
            exact hj
          · exfalso
            exact hH'.not_dvd_index hp hpπ ((dvd_pow_self p hj0).trans (hj ▸ hrel_dvd_idx))
        exact ⟨g₁, hK₁_le_sup.trans (sup_le hNH' le_rfl)⟩
      · have hNPi : IsPiGroup {p} N := isPiGroup_singleton_iff_isPGroup.mpr hNP
        have hdisj_K₁ : Disjoint N K₁ :=
          IsPiGroup.disjoint_of_disjoint (Set.disjoint_singleton_left.mpr hpπ) hNPi hK₁_pi
        have hdisj_H' : Disjoint N H' :=
          IsPiGroup.disjoint_of_disjoint (Set.disjoint_singleton_left.mpr hpπ) hNPi hH'.1
        let L := N ⊔ K₁
        have hNL : N ≤ L := le_sup_left
        have hK₁L : K₁ ≤ L := le_sup_right
        have hLM : L ≤ N ⊔ H' := sup_le le_sup_left hK₁_le_sup
        have hloc_H : N.IsLocalComplement H' (N ⊔ H') := ⟨disjoint_iff.mp hdisj_H', rfl⟩
        have hnorm_sub : (N.subgroupOf (N ⊔ H')).Normal := Subgroup.normal_subgroupOf
        have hloc_inf : N.IsLocalComplement (H' ⊓ L) L := hloc_H.restrict hNL hLM
        have hloc_K₁ : N.IsLocalComplement K₁ L := ⟨disjoint_iff.mp hdisj_K₁, rfl⟩
        let N_L := N.subgroupOf L
        have hNL_norm : N_L.Normal := Subgroup.normal_subgroupOf
        have hNL_equiv : N_L ≃* N := Subgroup.subgroupOfEquivOfLe hNL
        have hNL_comm : IsMulCommutative N_L :=
          ⟨⟨fun a b ↦ hNL_equiv.injective (by simp [mul_comm (hNL_equiv a) (hNL_equiv b)])⟩⟩
        have hc₁ : N_L.IsComplement' (K₁.subgroupOf L) := hloc_K₁.isComplement'_subgroupOf
        have hc₂ : N_L.IsComplement' ((H' ⊓ L).subgroupOf L) := hloc_inf.isComplement'_subgroupOf
        have hcop_NL : (Nat.card N_L).Coprime N_L.index := by
          have hidx_eq : N_L.index = Nat.card (K₁.subgroupOf L) := hc₁.symm.index_eq_card
          rw [Nat.card_congr hNL_equiv.toEquiv, hidx_eq,
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK₁L).toEquiv]
          obtain ⟨k, hk⟩ := hNP.exists_card_eq
          rw [hk]
          refine (hp.coprime_iff_not_dvd.mpr fun hdvdK ↦ ?_).pow_left k
          exact hpπ ((isPiGroup_iff_prime_dvd_card.mp hK₁_pi) p hp hdvdK)
        obtain ⟨m, _, hm⟩ :=
          IsComplement'.exists_conj_eq_of_isMulCommutative_of_coprime hcop_NL hc₁ hc₂
        refine ⟨(m : G') * g₁, ?_⟩
        have hm' : (MulAut.conj (m : G') • K₁).subgroupOf L = (H' ⊓ L).subgroupOf L := by
          rw [← Subgroup.conj_smul_subgroupOf hK₁L m]
          exact hm
        have hle1 : MulAut.conj (m : G') • K₁ ≤ L := Subgroup.conj_smul_le_of_le hK₁L m
        have heq' : MulAut.conj (m : G') • K₁ = H' ⊓ L := by
          have hmap := congrArg (Subgroup.map L.subtype) hm'
          rwa [Subgroup.map_subgroupOf_eq_of_le hle1,
            Subgroup.map_subgroupOf_eq_of_le inf_le_right] at hmap
        calc
          MulAut.conj ((m : G') * g₁) • K'
            = MulAut.conj (m : G') • K₁ := by simp [K₁, mul_smul]
          _ = H' ⊓ L := heq'
          _ ≤ H' := inf_le_left
    · rw [not_nontrivial_iff_subsingleton] at hnt
      refine ⟨1, fun x _ ↦ ?_⟩
      have hx1 : x = 1 := Subsingleton.elim x 1
      exact hx1 ▸ H'.one_mem

/-- **Philip Hall's Dominance Theorem (Right Conjugate Form)**: in a finite solvable group $G$,
every $\pi$-subgroup $K \le G$ is contained in a $G$-conjugate $g H g^{-1}$ of any Hall
$\pi$-subgroup $H \le G$. -/
theorem IsHallPiSubgroup.exists_le_conj_of_isPiGroup {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {π : Set ℕ} {H K : Subgroup G}
    (hH : H.IsHallPiSubgroup π) (hK : IsPiGroup π K) :
    ∃ g : G, K ≤ MulAut.conj g • H := by
  obtain ⟨g, hg⟩ := hH.exists_conj_le_of_isPiGroup hK
  refine ⟨g⁻¹, fun x hx ↦ ?_⟩
  have hmem : MulAut.conj g⁻¹ • (MulAut.conj g • x) ∈ MulAut.conj g⁻¹ • H :=
    Subgroup.smul_mem_pointwise_smul (MulAut.conj g • x) (MulAut.conj g⁻¹) H
      (hg (Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) K hx))
  rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hmem

/-- **Philip Hall's Conjugacy Theorem**: any two Hall $\pi$-subgroups of a finite solvable group $G$
are conjugate in $G$. -/
theorem IsHallPiSubgroup.exists_conj_eq {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {π : Set ℕ} {H₁ H₂ : Subgroup G} (h₁ : H₁.IsHallPiSubgroup π) (h₂ : H₂.IsHallPiSubgroup π) :
    ∃ g : G, MulAut.conj g • H₁ = H₂ := by
  obtain ⟨g, hgle⟩ := h₂.exists_conj_le_of_isPiGroup h₁.1
  refine ⟨g, Subgroup.eq_of_le_of_card_ge hgle ?_⟩
  rw [(h₁.conj_smul g).natCard_eq h₂]

/-- **Hall $\pi$-Core Identity**: in a finite solvable group $G$, the normal core of any Hall
$\pi$-subgroup $H \le G$ coincides with the $\pi$-core $O_\pi(G)$. -/
theorem IsHallPiSubgroup.normalCore_eq_piCore {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {π : Set ℕ} {H : Subgroup G} (hH : H.IsHallPiSubgroup π) :
    H.normalCore = piCore π G := by
  refine le_antisymm ?_ ?_
  · exact le_piCore_of_isPiGroup (hH.1.to_le H.normalCore_le)
  · rw [Subgroup.normal_le_normalCore]
    obtain ⟨g, hgle⟩ := hH.exists_conj_le_of_isPiGroup (isPiGroup_piCore π G)
    rwa [Subgroup.Normal.conj_smul_eq_self g (piCore π G)] at hgle

private lemma natCard_mul_compl_of_isHallPiSubgroup {π : Set ℕ} {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hH : H.IsHallPiSubgroup π) (hK : K.IsHallPiSubgroup πᶜ) :
    Nat.card H * Nat.card K = Nat.card G := by
  classical
  have hcardG : Nat.card G ≠ 0 := Nat.card_pos.ne'
  rw [hH.natCard_eq_prod, hK.natCard_eq_prod]
  have hcompl :
      (Nat.card G).primeFactors.filter (· ∈ πᶜ) =
        (Nat.card G).primeFactors.filter (fun p ↦ p ∉ π) := by
    ext p
    simp
  rw [hcompl, Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hcardG).symm

end Subgroup

/-- **Philip Hall's Complementation Theorem**: every finite solvable group $G$ admits a Hall
$\pi$-subgroup $H$ and a Hall $\pi^c$-subgroup $K$ such that $H$ and $K$ are complements in $G$. -/
theorem Group.IsSolvable.exists_isHallPiSubgroup_isComplement' {G : Type*} [Group G]
    [Finite G] [Group.IsSolvable G] (π : Set ℕ) :
    ∃ H K : Subgroup G,
      H.IsHallPiSubgroup π ∧ K.IsHallPiSubgroup πᶜ ∧ H.IsComplement' K := by
  obtain ⟨H, hH⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) π
  obtain ⟨K, hK⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) πᶜ
  exact ⟨H, K, hH, hK, Subgroup.isComplement'_of_card_mul_and_disjoint
    (Subgroup.natCard_mul_compl_of_isHallPiSubgroup hH hK)
    (IsPiGroup.disjoint_of_disjoint disjoint_compl_right hH.1 hK.1)⟩

end HallSolvable

/-! ### 2. Nilpotent unique normal Hall decompositions -/

namespace Subgroup

section HallNilpotent

private lemma orderOf_coprime_of_isPiGroup_disjoint {π σ : Set ℕ} {G : Type*} [Group G]
    (hdisj : Disjoint π σ) {x y : G}
    (hx : IsPiGroup π (Subgroup.zpowers x)) (hy : IsPiGroup σ (Subgroup.zpowers y)) :
    (orderOf x).Coprime (orderOf y) := by
  by_contra hncop
  obtain ⟨p, hp, hdvd_x, hdvd_y⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
  have hpx : p ∈ π := (hx ⟨x, Subgroup.mem_zpowers x⟩).2 p hp (by rwa [Subgroup.orderOf_mk])
  have hpy : p ∈ σ := (hy ⟨y, Subgroup.mem_zpowers y⟩).2 p hp (by rwa [Subgroup.orderOf_mk])
  exact Set.disjoint_left.mp hdisj hpx hpy

variable {π : Set ℕ} {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]

/-- Every Hall $\pi$-subgroup of a finite nilpotent group is normal. -/
theorem IsHallPiSubgroup.normal_of_isNilpotent {H : Subgroup G} (hH : H.IsHallPiSubgroup π) :
    H.Normal := by
  obtain ⟨K, hK⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) πᶜ
  have hdisj : Disjoint H K :=
    IsPiGroup.disjoint_of_disjoint disjoint_compl_right hH.1 hK.1
  have hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k := by
    intro h hh k hk
    refine Group.IsNilpotent.commute_of_orderOf_coprime ?_
    exact orderOf_coprime_of_isPiGroup_disjoint disjoint_compl_right
      (hH.1.to_le (Subgroup.zpowers_le.mpr hh))
      (hK.1.to_le (Subgroup.zpowers_le.mpr hk))
  have hcard : Nat.card H * Nat.card K = Nat.card G :=
    natCard_mul_compl_of_isHallPiSubgroup hH hK
  have hcomp : K.IsComplement' H :=
    Subgroup.isComplement'_of_card_mul_and_disjoint (mul_comm (Nat.card K) (Nat.card H) ▸ hcard)
      hdisj.symm
  have hK_le_norm : K ≤ Subgroup.normalizer H := by
    intro k hk h
    constructor
    · intro hh
      have hc : k * h * k⁻¹ = h := by rw [(hcomm h hh k hk).symm.eq, mul_inv_cancel_right]
      exact hc.symm ▸ hh
    · intro hh
      have hc : k⁻¹ * (k * h * k⁻¹) * k = h := by group
      have hc' : k⁻¹ * (k * h * k⁻¹) * k = k * h * k⁻¹ := by
        rw [(hcomm (k * h * k⁻¹) hh k⁻¹ (K.inv_mem hk)).symm.eq, inv_mul_cancel_right]
      exact (hc'.symm.trans hc) ▸ hh
  rw [← Subgroup.normalizer_eq_top_iff]
  exact top_le_iff.mp (hcomp.sup_eq_top ▸ sup_le hK_le_norm Subgroup.le_normalizer)

variable (π G) in
/-- In a finite nilpotent group $G$, the $\pi$-core $O_\pi(G)$ is a Hall $\pi$-subgroup of $G$. -/
theorem isHallPiSubgroup_piCore_of_isNilpotent :
    (piCore π G).IsHallPiSubgroup π := by
  obtain ⟨H, hH⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) π
  have hH_norm : H.Normal := hH.normal_of_isNilpotent
  have heq : H = piCore π G := by
    rw [← hH.normalCore_eq_piCore]
    exact le_antisymm (Subgroup.normal_le_normalCore.mpr le_rfl) H.normalCore_le
  exact heq ▸ hH

/-- In a finite nilpotent group $G$, $O_\pi(G)$ is the unique Hall $\pi$-subgroup of $G$. -/
theorem isHallPiSubgroup_iff_eq_piCore_of_isNilpotent {H : Subgroup G} :
    H.IsHallPiSubgroup π ↔ H = piCore π G := by
  refine ⟨fun hH ↦ ?_, fun h ↦ h ▸ isHallPiSubgroup_piCore_of_isNilpotent π G⟩
  have hH_norm : H.Normal := hH.normal_of_isNilpotent
  rw [← hH.normalCore_eq_piCore]
  exact le_antisymm (Subgroup.normal_le_normalCore.mpr le_rfl) H.normalCore_le

/-- In a finite nilpotent group $G$, an element $g \in G$ belongs to $O_\pi(G)$ if and only if
the cyclic subgroup $\langle g \rangle$ (`Subgroup.zpowers g`) is a $\pi$-group. -/
theorem mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent {g : G} :
    g ∈ piCore π G ↔ IsPiGroup π (Subgroup.zpowers g) := by
  refine ⟨fun hg ↦ (isPiGroup_piCore π G).to_le (Subgroup.zpowers_le.mpr hg), fun hg ↦ ?_⟩
  have hhall : (piCore π G).IsHallPiSubgroup π := isHallPiSubgroup_piCore_of_isNilpotent π G
  obtain ⟨x, hx⟩ := hhall.exists_conj_le_of_isPiGroup hg
  have hmem_conj : MulAut.conj x g ∈ piCore π G :=
    hx (Subgroup.smul_mem_pointwise_smul g (MulAut.conj x) (Subgroup.zpowers g)
      (Subgroup.mem_zpowers g))
  have hmem : x⁻¹ * MulAut.conj x g * (x⁻¹)⁻¹ ∈ piCore π G :=
    (instNormalPiCore π G).conj_mem _ hmem_conj x⁻¹
  simpa [MulAut.conj_apply, mul_assoc] using hmem

variable (π G) in
/-- In a finite nilpotent group $G$, $O_\pi(G)$ and $O_{\pi^c}(G)$ are complementary subgroups. -/
theorem isComplement'_piCore_piCore_compl_of_isNilpotent :
    (piCore π G).IsComplement' (piCore πᶜ G) := by
  have h₁ : (piCore π G).IsHallPiSubgroup π := isHallPiSubgroup_piCore_of_isNilpotent π G
  have h₂ : (piCore πᶜ G).IsHallPiSubgroup πᶜ := isHallPiSubgroup_piCore_of_isNilpotent πᶜ G
  exact Subgroup.isComplement'_of_card_mul_and_disjoint
    (natCard_mul_compl_of_isHallPiSubgroup h₁ h₂)
    (IsPiGroup.disjoint_of_disjoint disjoint_compl_right h₁.1 h₂.1)

variable (π G) in
/-- Canonical internal direct-product decomposition $O_\pi(G) \times O_{\pi^c}(G) \simeq_* G$ of a
finite nilpotent group $G$. -/
@[expose] noncomputable def piCoreProdComplMulEquiv :
    (↥(piCore π G) × ↥(piCore πᶜ G)) ≃* G :=
  { (isComplement'_piCore_piCore_compl_of_isNilpotent π G).equiv.symm with
    map_mul' := by
      rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩
      change ((n₁ : G) * n₂) * ((k₁ : G) * k₂) = ((n₁ : G) * k₁) * ((n₂ : G) * k₂)
      have hcomm : Commute (n₂ : G) (k₁ : G) :=
        Subgroup.commute_of_normal_of_disjoint (piCore π G) (piCore πᶜ G) inferInstance
          inferInstance (isComplement'_piCore_piCore_compl_of_isNilpotent π G).disjoint
          n₂ k₁ n₂.property k₁.property
      rw [mul_assoc (n₁ : G), ← mul_assoc (n₂ : G), hcomm.eq, mul_assoc (k₁ : G), mul_assoc] }

variable (π) in
/-- Evaluation of `Subgroup.piCoreProdComplMulEquiv` multiplies the two core components. -/
@[simp]
theorem piCoreProdComplMulEquiv_apply (x : ↥(piCore π G) × ↥(piCore πᶜ G)) :
    piCoreProdComplMulEquiv π G x = (x.1 : G) * (x.2 : G) :=
  rfl

variable (π) in
/-- On an element of $O_\pi(G)$, the inverse of `Subgroup.piCoreProdComplMulEquiv` places it in the
first coordinate. -/
@[simp]
theorem piCoreProdComplMulEquiv_symm_inl (x : ↥(piCore π G)) :
    (piCoreProdComplMulEquiv π G).symm (x : G) = (x, 1) := by
  apply (piCoreProdComplMulEquiv π G).injective
  simp

variable (π) in
/-- On an element of $O_{\pi^c}(G)$, the inverse of `Subgroup.piCoreProdComplMulEquiv` places it in
the second coordinate. -/
@[simp]
theorem piCoreProdComplMulEquiv_symm_inr (y : ↥(piCore πᶜ G)) :
    (piCoreProdComplMulEquiv π G).symm (y : G) = (1, y) := by
  apply (piCoreProdComplMulEquiv π G).injective
  simp

end HallNilpotent

/-! ### 3. Domain-authentic nontrivial separation witnesses -/

section Witnesses

private lemma isHallPiSubgroup_two_zpowers_swap_of_ne {a b : Fin 3} (hab : a ≠ b) :
    (Subgroup.zpowers (Equiv.swap a b)).IsHallPiSubgroup ({2} : Set ℕ) := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm]
    simp [Nat.factorial]
  have hord : orderOf (Equiv.swap a b) = 2 := Equiv.Perm.IsSwap.orderOf ⟨a, b, hab, rfl⟩
  have hcard : Nat.card (Subgroup.zpowers (Equiv.swap a b)) = 2 := by
    rw [Nat.card_zpowers, hord]
  have hind : (Subgroup.zpowers (Equiv.swap a b)).index = 3 := by
    have hm := (Subgroup.zpowers (Equiv.swap a b)).card_mul_index
    rw [hcard, hcardS3] at hm
    omega
  rw [isHallPiSubgroup_iff_of_finite]
  refine ⟨isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_, fun p _ hp2 ↦ ?_⟩
  · rw [hcard] at hdvd
    exact Set.mem_singleton_iff.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  · rw [Set.mem_singleton_iff.mp hp2, hind]
    decide

/-- In $\mathrm{Sym}(3)$, the transposition subgroup $\langle (0\ 1) \rangle$ is a Hall
$\{2\}$-subgroup. -/
theorem isHallPiSubgroup_two_zpowers_swap_zero_one_fin_three :
    (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).IsHallPiSubgroup ({2} : Set ℕ) :=
  isHallPiSubgroup_two_zpowers_swap_of_ne (by decide)

/-- In $\mathrm{Sym}(3)$, the transposition subgroup $\langle (1\ 2) \rangle$ is a Hall
$\{2\}$-subgroup. -/
theorem isHallPiSubgroup_two_zpowers_swap_one_two_fin_three :
    (Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)).IsHallPiSubgroup ({2} : Set ℕ) :=
  isHallPiSubgroup_two_zpowers_swap_of_ne (by decide)

/-- The Hall $\{2\}$-subgroups $\langle (0\ 1) \rangle$ and $\langle (1\ 2) \rangle$ of
$\mathrm{Sym}(3)$ are distinct. -/
theorem zpowers_swap_zero_one_ne_zpowers_swap_one_two_fin_three :
    Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ≠
      Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2) := by
  intro heq
  have hmem : Equiv.swap (1 : Fin 3) 2 ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :=
    heq ▸ Subgroup.mem_zpowers _
  have hfix : ∀ k : ℤ, (Equiv.swap (0 : Fin 3) 1 ^ k) 2 = 2 := by
    have h0 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    intro k
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, h0, ih]
    | pred n ih =>
      have hinv : (Equiv.swap (0 : Fin 3) 1)⁻¹ = Equiv.swap 0 1 := Equiv.swap_inv 0 1
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, hinv, Equiv.Perm.mul_apply, h0, ih]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have h2 : (Equiv.swap (1 : Fin 3) 2) 2 = 2 := hk ▸ hfix k
  revert h2
  decide

/-- Conjugation by $(0\ 2)$ in $\mathrm{Sym}(3)$ sends $\langle (0\ 1) \rangle$ to
$\langle (1\ 2) \rangle$. -/
theorem conj_swap_zero_two_smul_zpowers_swap_zero_one_fin_three :
    MulAut.conj (Equiv.swap (0 : Fin 3) 2) • Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) =
      Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2) := by
  change Subgroup.map (MulAut.conj (Equiv.swap (0 : Fin 3) 2)).toMonoidHom
    (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = _
  rw [MonoidHom.map_zpowers]
  refine congrArg Subgroup.zpowers ?_
  ext x
  fin_cases x <;> decide

/-- The Hall $\{2\}$-subgroup $\langle (0\ 1) \rangle \le \mathrm{Sym}(3)$ is not normal
(separating solvable Hall conjugacy from nilpotent Hall normality). -/
theorem not_normal_zpowers_swap_zero_one_fin_three :
    ¬ (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).Normal := by
  intro hnorm
  exact zpowers_swap_zero_one_ne_zpowers_swap_one_two_fin_three
    ((Subgroup.Normal.conj_smul_eq_self (Equiv.swap (0 : Fin 3) 2) _).symm.trans
      conj_swap_zero_two_smul_zpowers_swap_zero_one_fin_three)

/-- The Hall $\{2\}$-subgroup $\langle (1\ 2) \rangle \le \mathrm{Sym}(3)$ is also not normal. -/
theorem not_normal_zpowers_swap_one_two_fin_three :
    ¬ (Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)).Normal := by
  intro hnorm
  apply zpowers_swap_zero_one_ne_zpowers_swap_one_two_fin_three
  have h1 := Subgroup.Normal.conj_smul_eq_self (Equiv.swap (0 : Fin 3) 2)
    (Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2))
  rw [← conj_swap_zero_two_smul_zpowers_swap_zero_one_fin_three, ← mul_smul, ← map_mul,
    Equiv.swap_mul_self, map_one, one_smul] at h1
  exact h1.trans conj_swap_zero_two_smul_zpowers_swap_zero_one_fin_three

/-- The $\{2\}$-core $O_{\{2\}}(\mathrm{Sym}(3))$ is trivial. -/
theorem piCore_two_perm_fin_three_eq_bot :
    piCore ({2} : Set ℕ) (Equiv.Perm (Fin 3)) = ⊥ := by
  have hsolv : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  have h1 := isHallPiSubgroup_two_zpowers_swap_zero_one_fin_three.normalCore_eq_piCore
  have h2 := isHallPiSubgroup_two_zpowers_swap_one_two_fin_three.normalCore_eq_piCore
  rw [← h1, eq_bot_iff]
  intro g hg
  have hg1 : g ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) := Subgroup.normalCore_le _ hg
  have hg2 : g ∈ Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2) :=
    Subgroup.normalCore_le _ ((h1.trans h2.symm) ▸ hg)
  by_contra hg_ne
  have hord_dvd : orderOf g ∣ 2 := by
    have hd : orderOf g ∣ Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) :=
      Subgroup.orderOf_dvd_natCard _ hg1
    have hc : Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
      rw [Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩]
    rwa [hc] at hd
  have hord2 : orderOf g = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp hord_dvd).resolve_left (mt orderOf_eq_one_iff.mp hg_ne)
  have hcard_z : Nat.card (Subgroup.zpowers g) = 2 := by rw [Nat.card_zpowers, hord2]
  have heq1 : Subgroup.zpowers g = Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg1) ?_
    rw [hcard_z, Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩]
  have heq2 : Subgroup.zpowers g = Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2) := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg2) ?_
    rw [hcard_z, Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨1, 2, by decide, rfl⟩]
  exact zpowers_swap_zero_one_ne_zpowers_swap_one_two_fin_three (heq1.symm.trans heq2)

/-- In $\mathrm{Sym}(3)$, the alternating subgroup $A_3$ is a Hall $\{3\}$-subgroup. -/
theorem isHallPiSubgroup_three_alternatingGroup_fin_three :
    (alternatingGroup (Fin 3)).IsHallPiSubgroup ({3} : Set ℕ) := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm]
    simp [Nat.factorial]
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup]
    simp [Nat.factorial]
  have hindA3 : (alternatingGroup (Fin 3)).index = 2 := by
    have hm := (alternatingGroup (Fin 3)).card_mul_index
    rw [hcardA3, hcardS3] at hm
    omega
  rw [isHallPiSubgroup_iff_of_finite]
  refine ⟨isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_, fun p _ hp3 ↦ ?_⟩
  · rw [hcardA3] at hdvd
    exact Set.mem_singleton_iff.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
  · rw [Set.mem_singleton_iff.mp hp3, hindA3]
    decide

/-- In $\mathrm{Sym}(4)$, there exists a Hall $\{2\}$-subgroup of order $8$ and index $3$. -/
theorem exists_isHallPiSubgroup_two_card_eight_perm_fin_four :
    ∃ H₂ : Subgroup (Equiv.Perm (Fin 4)),
      H₂.IsHallPiSubgroup ({2} : Set ℕ) ∧ Nat.card H₂ = 8 ∧ H₂.index = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard_S4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm]
    simp [Nat.factorial]
  have hfac2 : (Nat.card (Equiv.Perm (Fin 4))).factorization 2 = 3 := by
    have h24 : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
    rw [hcard_S4, h24, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_pow, FunLike.coe_add, Pi.add_apply, smul_apply,
      smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two,
      Nat.Prime.factorization Nat.prime_three]
    simp
  let P₂ : Sylow 2 (Equiv.Perm (Fin 4)) := Classical.arbitrary _
  have hP₂_card : Nat.card (P₂ : Subgroup (Equiv.Perm (Fin 4))) = 8 := by
    rw [Sylow.card_eq_multiplicity, hfac2]
    norm_num
  have hP₂_idx : (P₂ : Subgroup (Equiv.Perm (Fin 4))).index = 3 := by
    have hm := P₂.toSubgroup.card_mul_index
    rw [hP₂_card, hcard_S4] at hm
    omega
  exact ⟨P₂, (isHallPiSubgroup_singleton_iff (p := 2)).mpr ⟨P₂, rfl⟩, hP₂_card, hP₂_idx⟩

/-- In $\mathrm{Sym}(4)$, the $3$-cycle subgroup $\langle (0\ 1\ 2) \rangle$ is a Hall
$\{3\}$-subgroup. -/
theorem isHallPiSubgroup_three_zpowers_perm_fin_four :
    (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2)).IsHallPiSubgroup
      ({3} : Set ℕ) := by
  have hcard_S4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm]
    simp [Nat.factorial]
  let g : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hg3 : g ^ 3 = 1 := by decide
  have hg1 : g ≠ 1 := by decide
  have hord : orderOf g = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr hg3)).resolve_left
      (mt orderOf_eq_one_iff.mp hg1)
  have hcard_z : Nat.card (Subgroup.zpowers g) = 3 := by rw [Nat.card_zpowers, hord]
  have hind : (Subgroup.zpowers g).index = 8 := by
    have hm := (Subgroup.zpowers g).card_mul_index
    rw [hcard_z, hcard_S4] at hm
    omega
  rw [isHallPiSubgroup_iff_of_finite]
  refine ⟨isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_, fun p _ hp3 ↦ ?_⟩
  · rw [hcard_z] at hdvd
    exact Set.mem_singleton_iff.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
  · rw [Set.mem_singleton_iff.mp hp3, hind]
    decide

end Witnesses

end Subgroup

/-- Non-solvable obstruction witness: the simple alternating group $A_5$ of order $60$ admits no
Hall $\{3, 5\}$-subgroup (since any such subgroup would have order $15$ and index $4$, forcing a
nontrivial homomorphism $A_5 \to \mathrm{Sym}(4)$ contradicting $|A_5| = 60 > 24 = 4!$). -/
theorem not_exists_isHallPiSubgroup_three_five_alternatingGroup_fin_five :
    ¬ ∃ H : Subgroup (alternatingGroup (Fin 5)), H.IsHallPiSubgroup ({3, 5} : Set ℕ) := by
  rintro ⟨H, hH⟩
  have hcardA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup]
    simp [Nat.factorial]
  have h3_not_idx : ¬ 3 ∣ H.index := hH.not_dvd_index Nat.prime_three (by simp)
  have h5_not_idx : ¬ 5 ∣ H.index := hH.not_dvd_index Nat.prime_five (by simp)
  have h2_not_card : ¬ 2 ∣ Nat.card H := fun hdvd ↦ by
    have hmem := (isPiGroup_iff_prime_dvd_card.mp hH.isPiGroup) 2 Nat.prime_two hdvd
    simp at hmem
  have hind_dvd_4 : H.index ∣ 4 := by
    have hm : Nat.card H * H.index = 4 * 15 := by
      have h := H.card_mul_index
      rwa [hcardA5] at h
    have hcop : H.index.Coprime 15 := by
      have hc3 : H.index.Coprime 3 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3_not_idx).symm
      have hc5 : H.index.Coprime 5 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5_not_idx).symm
      exact hc3.mul_right hc5
    exact hcop.dvd_of_dvd_mul_right ⟨Nat.card H, by linarith⟩
  have h4_dvd_ind : 4 ∣ H.index := by
    have hm : 4 * 15 = Nat.card H * H.index := by
      have h := H.card_mul_index
      rw [hcardA5] at h
      omega
    have hcop : (Nat.card H).Coprime 4 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2_not_card).symm.pow_right 2
    exact hcop.symm.dvd_of_dvd_mul_left ⟨15, hm.symm⟩
  have hindH : H.index = 4 := Nat.dvd_antisymm hind_dvd_4 h4_dvd_ind
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  rcases hsimple.eq_bot_or_eq_top_of_normal H.normalCore with hbot | htop
  · have hle : H.normalCore.index ≤ H.index.factorial := H.index_normalCore_le_factorial_index
    rw [hbot, Subgroup.index_bot, hcardA5, hindH] at hle
    exact absurd hle (by decide)
  · have heq : H = ⊤ := top_le_iff.mp (htop ▸ H.normalCore_le)
    rw [heq, Subgroup.index_top] at hindH
    omega
