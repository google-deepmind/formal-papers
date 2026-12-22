module

public import PaperLib.GroupTheory.Nilpotent.Supersolvable
public import PaperLib.GroupTheory.Subgroup.ChiefSeries
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SpecificGroups.ZGroup

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Transfer
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic
import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

/-!
# Finite Supersolvable Groups, Huppert's Prime-Index Theorem, and Maximal-Subgroup Solvability

This module develops the subgroup and maximal-subgroup structure of finite supersolvable groups,
normal-maximal and index-two cyclic supersolvability criteria at arbitrary group generality,
supersolvability of finite $Z$-groups, Wielandt's maximal-subgroup characterization of finite
nilpotent groups, and the (under standard Lean axioms) maximal-subgroup solvability and
supersolvability theorems of
Miller–Moreno, Schmidt, and Iwasawa (proved via Frobenius's trivial-intersection kernel theorem,
the Frattini argument, and Burnside's normal $p$-complement transfer theorem), together with
`[Nontrivial]` separation and sharpness witnesses on `QuaternionGroup 2`,
`alternatingGroup (Fin 4)`, and `alternatingGroup (Fin 5)`.

## Main declarations

- `PaperLib.Subgroup.IsMinimalNormal.isCyclic_of_isSupersolvable`,
  `Group.IsSupersolvable.exists_normal_le_prime_card`,
  `PaperLib.Subgroup.IsMinimalNormal.prime_card_of_isSupersolvable`,
  `PaperLib.NormalSubgroup.prime_card_quotient_of_isChiefStep_of_isSupersolvable`: cyclicity and
  prime cardinality of minimal normal subgroups and chief factors of supersolvable groups.
- `IsCoatom.prime_index_of_isSupersolvable`,
  `Group.IsSupersolvable.of_isCoatom_of_normal_of_isCyclic`,
  `Group.IsSupersolvable.of_isCyclic_of_index_eq_two`, `IsZGroup.instIsSupersolvable`: Huppert's
  prime-index property for maximal subgroups, cyclic normal-coatom and index-two criteria without
  finiteness, and supersolvability of finite $Z$-groups.
- `Group.isNilpotent_iff_forall_isCoatom_normal`: characterization of finite nilpotent groups via
  normality of all maximal subgroups.
- `Group.isSolvable_of_forall_isCoatom_isMulCommutative`,
  `Group.isSupersolvable_of_forall_isCoatom_isCyclic`,
  `Group.isSolvable_of_forall_isCoatom_normal_or_isMulCommutative`: solvability from commutative
  maximal subgroups, supersolvability from cyclic maximal subgroups, and solvability from
  normal-or-commutative maximal subgroups.
- `QuaternionGroup.instIsSupersolvable`, `QuaternionGroup.isCyclic_of_isCoatom_two`,
  `QuaternionGroup.forall_isCoatom_isCyclic_and_not_isCyclic_two`,
  `alternatingGroup.normal_or_isCyclic_of_ne_top_fin_four`,
  `alternatingGroup.normal_or_isMulCommutative_of_isCoatom_fin_four`,
  `alternatingGroup.exists_isCoatom_not_prime_index_fin_four`,
  `alternatingGroup.isCoatom_normal_or_isCyclic_and_not_isSupersolvable_fin_four`,
  `alternatingGroup.exists_isCoatom_not_normal_and_not_isMulCommutative_fin_five`,
  `alternatingGroup.not_forall_isCoatom_and_not_isSolvable_fin_five`: `[Nontrivial]` witnesses on
  $Q_8$, $A_4$, and $A_5$.

## References

* Marius T arn auceanu, *On CLT and non-CLT groups*, arXiv:2403.05774 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Pointwise

/-! ### 1. Minimal Normal Subgroups and Chief Factors of Supersolvable Groups -/

section MinimalNormal

private lemma exists_first_ne_bot {α : Type*} [Bot α] :
    ∀ {n : ℕ} (F : Fin (n + 1) → α), F 0 = ⊥ → F (Fin.last n) ≠ ⊥ →
      ∃ i : Fin n, F i.castSucc = ⊥ ∧ F i.succ ≠ ⊥
  | 0, F, h0, hlast => (hlast h0).elim
  | m + 1, F, h0, hlast => by
    by_cases h1 : F 1 = ⊥
    · obtain ⟨j, hj0, hj1⟩ := exists_first_ne_bot (fun k : Fin (m + 1) ↦ F k.succ) h1 hlast
      exact ⟨j.succ, by rw [← Fin.succ_castSucc]; exact hj0, hj1⟩
    · exact ⟨0, by rw [Fin.castSucc_zero]; exact h0, by rw [Fin.succ_zero_eq_one]; exact h1⟩

private lemma inf_step_injective {G : Type*} [Group G] {N A B : Subgroup G}
    [A.Normal] (hbot : N ⊓ A = ⊥) :
    Function.Injective
      ((QuotientGroup.mk' (A.subgroupOf B)).comp
        (Subgroup.inclusion (inf_le_right : N ⊓ B ≤ B))) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  have hxA : (x : G) ∈ A := (QuotientGroup.eq_one_iff (Subgroup.inclusion inf_le_right x)).mp hx
  have hx_inf : (x : G) ∈ N ⊓ A := ⟨x.property.1, hxA⟩
  exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ hx_inf)))

/-- Every minimal normal subgroup of a (not necessarily finite) supersolvable group is cyclic. -/
theorem PaperLib.Subgroup.IsMinimalNormal.isCyclic_of_isSupersolvable {G : Type*} [Group G]
    [Group.IsSupersolvable G] {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    IsCyclic N := by
  have : N.Normal := hN.normal
  obtain ⟨n, H, hH⟩ := Group.isSupersolvable_iff.mp ‹Group.IsSupersolvable G›
  have h0 : N ⊓ H 0 = ⊥ := by rw [hH.bot_eq, inf_bot_eq]
  have hlast : N ⊓ H (Fin.last n) ≠ ⊥ := by rw [hH.last_eq, inf_top_eq]; exact hN.ne_bot
  obtain ⟨i, hi0, hi1⟩ := exists_first_ne_bot (fun k ↦ N ⊓ H k) h0 hlast
  have : (H i.castSucc).Normal := hH.normal i.castSucc
  have : (H i.succ).Normal := hH.normal i.succ
  have := hH.isCyclic_quotient i
  have hCyc₀ : IsCyclic ↥(N ⊓ H i.succ) :=
    isCyclic_of_injective _ (inf_step_injective (B := H i.succ) hi0)
  have heq : N ⊓ H i.succ = N :=
    (hN.eq_bot_or_eq_self (Subgroup.normal_inf_normal N (H i.succ)) inf_le_left).resolve_left hi1
  exact (MulEquiv.subgroupCongr heq).isCyclic.mp hCyc₀

/-- In a finite supersolvable group `G`, every nontrivial normal subgroup `N` contains a normal
subgroup `N₀` of `G` of prime cardinality. -/
theorem Group.IsSupersolvable.exists_normal_le_prime_card {G : Type*} [Group G] [Finite G]
    [Group.IsSupersolvable G] {N : Subgroup G} [N.Normal] (hne : N ≠ ⊥) :
    ∃ N₀ : Subgroup G, N₀.Normal ∧ N₀ ≤ N ∧ (Nat.card N₀).Prime := by
  obtain ⟨n, H, h0, hlast, -, hHn, hprime⟩ :=
    Group.IsSupersolvable.exists_normal_series_prime_card (G := G)
  have hF0 : N ⊓ H 0 = ⊥ := by rw [h0, inf_bot_eq]
  have hFlast : N ⊓ H (Fin.last n) ≠ ⊥ := by rw [hlast, inf_top_eq]; exact hne
  obtain ⟨i, hi0, hi1⟩ := exists_first_ne_bot (fun k ↦ N ⊓ H k) hF0 hFlast
  have : (H i.castSucc).Normal := hHn i.castSucc
  have : (H i.succ).Normal := hHn i.succ
  let N₀ : Subgroup G := N ⊓ H i.succ
  refine ⟨N₀, Subgroup.normal_inf_normal N (H i.succ), inf_le_left, ?_⟩
  have hdvd : Nat.card N₀ ∣ Nat.card (↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ)) :=
    Subgroup.card_dvd_of_injective _ (inf_step_injective (B := H i.succ) hi0)
  have hne1 : Nat.card N₀ ≠ 1 := mt (Subgroup.card_eq_one.mp) hi1
  rcases (Nat.dvd_prime (hprime i)).mp hdvd with hc1 | hcp
  · exact (hne1 hc1).elim
  · rw [hcp]; exact hprime i

/-- Every minimal normal subgroup of a finite supersolvable group has prime cardinality. -/
theorem PaperLib.Subgroup.IsMinimalNormal.prime_card_of_isSupersolvable {G : Type*} [Group G]
    [Finite G] [Group.IsSupersolvable G] {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) : (Nat.card N).Prime := by
  have : N.Normal := hN.normal
  obtain ⟨N₀, hN₀_norm, hN₀_le, hp⟩ :=
    Group.IsSupersolvable.exists_normal_le_prime_card hN.ne_bot
  rcases hN.eq_bot_or_eq_self hN₀_norm hN₀_le with rfl | rfl
  · exact (hp.ne_one Subgroup.card_bot).elim
  · exact hp

/-- Every chief factor `N / M` of a finite supersolvable group has prime cardinality. -/
theorem PaperLib.NormalSubgroup.prime_card_quotient_of_isChiefStep_of_isSupersolvable
    {G : Type*} [Group G] [Finite G] [Group.IsSupersolvable G] {M N : PaperLib.NormalSubgroup G}
    (h : PaperLib.NormalSubgroup.IsChiefStep M N) :
    (Nat.card (↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup)).Prime := by
  have hmin :
      PaperLib.Subgroup.IsMinimalNormal (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)) :=
    (PaperLib.NormalSubgroup.isChiefStep_iff_isMinimalNormal_map h.le).mp h
  let φ : ↥N.toSubgroup →* ↥(N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)) :=
    (QuotientGroup.mk' M.toSubgroup).subgroupMap N.toSubgroup
  have hφ_surj : Function.Surjective φ :=
    (QuotientGroup.mk' M.toSubgroup).subgroupMap_surjective N.toSubgroup
  have hker : φ.ker = M.toSubgroup.subgroupOf N.toSubgroup := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff (x : G)
  let e : (↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup) ≃*
      ↥(N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  rw [Nat.card_congr e.toEquiv]
  exact hmin.prime_card_of_isSupersolvable

end MinimalNormal

/-! ### 2. Maximal Subgroups, Cyclic Normal Criteria, and Finite $Z$-Groups -/

section MaximalAndCyclicCriteria

/-- **Huppert's prime-index theorem (forward direction)**: in a finite supersolvable group, every
maximal subgroup `M` has prime index `M.index`. -/
theorem IsCoatom.prime_index_of_isSupersolvable {G : Type*} [Group G] [Finite G]
    [Group.IsSupersolvable G] {M : Subgroup G} (hM : IsCoatom M) : M.index.Prime := by
  suffices ∀ (c : ℕ) (K : Type _) [Group K] [Finite K] [Group.IsSupersolvable K],
      Nat.card K = c → ∀ {L : Subgroup K}, IsCoatom L → L.index.Prime from
    this (Nat.card G) G rfl hM
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro K _ _ _ hc L hL
    have htop_ne_bot : (⊤ : Subgroup K) ≠ ⊥ := fun h ↦
      hL.1 (eq_top_iff.mpr fun x hx ↦ Subgroup.mem_bot.mp (h ▸ hx) ▸ L.one_mem)
    obtain ⟨P, hPN, -, hp⟩ := Group.IsSupersolvable.exists_normal_le_prime_card htop_ne_bot
    have : P.Normal := hPN
    by_cases hPL : P ≤ L
    · let π := QuotientGroup.mk' P
      have hπ : Function.Surjective π := QuotientGroup.mk'_surjective P
      have hcomap_L : (L.map π).comap π = L := by
        rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left hPL]
      have hCoatom_map : IsCoatom (L.map π) := by
        refine ⟨fun htop ↦ hL.1 ?_, fun U hU ↦ ?_⟩
        · rw [← hcomap_L, htop, Subgroup.comap_top]
        · have hlt : L < U.comap π := lt_of_le_of_ne (hcomap_L ▸ Subgroup.comap_mono hU.le)
            fun heq ↦ hU.ne <| by
              have hmap := congrArg (Subgroup.map π) heq
              rwa [Subgroup.map_comap_eq_self_of_surjective hπ U] at hmap
          rw [← Subgroup.map_comap_eq_self_of_surjective hπ U, hL.2 _ hlt,
            Subgroup.map_top_of_surjective π hπ]
      have hlt_c : Nat.card (K ⧸ P) < c := by
        rw [← hc, Subgroup.card_eq_card_quotient_mul_card_subgroup P]
        exact lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
      have hidx : L.index = (L.map π).index := by
        simpa only [hcomap_L] using Subgroup.index_comap_of_surjective (L.map π) hπ
      rw [hidx]
      exact ih (Nat.card (K ⧸ P)) hlt_c (K ⧸ P) rfl hCoatom_map
    · have hsup : P ⊔ L = ⊤ := hL.2 (P ⊔ L)
        (lt_of_le_of_ne le_sup_right fun heq ↦ hPL (le_sup_left.trans heq.symm.le))
      have hdvd_inf : Nat.card ↥(P ⊓ L) ∣ Nat.card P := Subgroup.card_dvd_of_le inf_le_left
      have hinf_bot : P ⊓ L = ⊥ := by
        rcases (Nat.dvd_prime hp).mp hdvd_inf with hc1 | hcp
        · exact Subgroup.card_eq_one.mp hc1
        · exact (hPL (inf_eq_left.mp (Subgroup.eq_of_le_of_card_ge inf_le_left hcp.ge))).elim
      have hcomp : P.IsComplement' L :=
        Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hinf_bot)
          (by rw [← Subgroup.normal_mul, hsup, Subgroup.coe_top])
      rwa [hcomp.index_eq_card]

/-- If `M` is a cyclic normal maximal subgroup of an arbitrary group `G` (without assuming `G`
finite), then `G` is supersolvable. -/
theorem Group.IsSupersolvable.of_isCoatom_of_normal_of_isCyclic {G : Type*} [Group G]
    {M : Subgroup G} (hM : IsCoatom M) [M.Normal] [IsCyclic M] : Group.IsSupersolvable G := by
  let π := QuotientGroup.mk' M
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective M
  have hex : ∃ g : G, g ∉ M := by
    by_contra hall
    push Not at hall
    exact hM.1 (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨g, hg⟩ := hex
  have hlt : M < (Subgroup.zpowers (π g)).comap π := by
    refine lt_of_le_of_ne ?_ fun heq ↦ hg ?_
    · exact (QuotientGroup.ker_mk' M).symm.le.trans (Subgroup.comap_mono bot_le)
    · rw [heq]
      exact Subgroup.mem_zpowers (π g)
  have hcomap_top : (Subgroup.zpowers (π g)).comap π = ⊤ := hM.2 _ hlt
  have hzpow_top : Subgroup.zpowers (π g) = ⊤ := by
    rw [← Subgroup.map_comap_eq_self_of_surjective hπ (Subgroup.zpowers (π g)), hcomap_top,
      Subgroup.map_top_of_surjective π hπ]
  have : IsCyclic (G ⧸ M) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨π g, hzpow_top⟩
  have : IsCyclic ↥π.ker :=
    (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' M)).isCyclic.mpr ‹_›
  exact Group.IsSupersolvable.of_isCyclic_ker (f := π)

/-- If `M` is a cyclic subgroup of `G` of index `2` (without assuming `G` finite), then `G` is
supersolvable. -/
theorem Group.IsSupersolvable.of_isCyclic_of_index_eq_two {G : Type*} [Group G]
    {M : Subgroup G} [IsCyclic M] (h : M.index = 2) : Group.IsSupersolvable G := by
  have : M.Normal := Subgroup.normal_of_index_eq_two h
  exact Group.IsSupersolvable.of_isCoatom_of_normal_of_isCyclic
    (Subgroup.isCoatom_of_index_prime (h ▸ Nat.prime_two))

/-- Every finite $Z$-group (a finite group whose Sylow subgroups are all cyclic) is
supersolvable. -/
instance (priority := 100) IsZGroup.instIsSupersolvable {G : Type*} [Group G] [Finite G]
    [IsZGroup G] : Group.IsSupersolvable G := by
  have : IsCyclic ↥(Group.Abelianization.of (G := G)).ker :=
    (MulEquiv.subgroupCongr (Group.Abelianization.ker_of G)).isCyclic.mpr
      (IsZGroup.isCyclic_commutator G)
  exact Group.IsSupersolvable.of_isCyclic_ker (f := Group.Abelianization.of (G := G))

end MaximalAndCyclicCriteria

/-! ### 3. Nilpotency via Normal Maximal Subgroups -/

/-- **Wielandt's maximal-subgroup criterion**: a finite group `G` is nilpotent if and only if
every maximal subgroup of `G` is normal in `G`. -/
theorem Group.isNilpotent_iff_forall_isCoatom_normal {G : Type*} [Group G] [Finite G] :
    Group.IsNilpotent G ↔ ∀ M : Subgroup G, IsCoatom M → M.Normal :=
  (Group.isNilpotent_of_finite_tfae (G := G)).out 1 3

/-! ### 4. Miller–Moreno, Iwasawa, and Normal-or-Abelian Maximal Subgroup Solvability -/

section MaximalSubgroupSolvability

private lemma isMulCommutative_of_le {G : Type*} [Group G] {H M : Subgroup G} (hle : H ≤ M)
    [IsMulCommutative M] : IsMulCommutative H :=
  ⟨⟨fun a b ↦ Subtype.ext (show (a : G) * b = b * a from
    congrArg Subtype.val (mul_comm' (⟨a.val, hle a.property⟩ : M) ⟨b.val, hle b.property⟩))⟩⟩

private lemma isMulCommutative_of_surjective_hom {A B : Type*} [Group A] [Group B]
    [IsMulCommutative A] (f : A →* B) (hf : Function.Surjective f) : IsMulCommutative B :=
  ⟨⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    rw [← map_mul, mul_comm' a b, map_mul]⟩⟩

private lemma isMulCommutative_comap_to_sub {G Q : Type*} [Group G] [Group Q] {f : G →* Q}
    (hf : Function.Surjective f) {M : Subgroup Q} [IsMulCommutative ↥(M.comap f)] :
    IsMulCommutative M := by
  let ψ : ↥(M.comap f) →* ↥M :=
    (f.comp (M.comap f).subtype).codRestrict M fun x ↦ x.property
  refine isMulCommutative_of_surjective_hom ψ fun ⟨q, hq⟩ ↦ ?_
  obtain ⟨g, rfl⟩ := hf q
  exact ⟨⟨g, hq⟩, rfl⟩

/-- **Miller–Moreno / Schmidt solvability theorem**: every finite group whose maximal subgroups
are all commutative is solvable. -/
theorem Group.isSolvable_of_forall_isCoatom_isMulCommutative {G : Type*} [Group G] [Finite G]
    (h : ∀ M : Subgroup G, IsCoatom M → IsMulCommutative M) : Group.IsSolvable G := by
  suffices ∀ (c : ℕ) (K : Type _) [Group K] [Finite K], Nat.card K = c →
      (∀ M : Subgroup K, IsCoatom M → IsMulCommutative M) → Group.IsSolvable K from
    this (Nat.card G) G rfl h
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro K _ _ hc hmax
    by_cases hsub : Subsingleton K
    · infer_instance
    have : Nontrivial K := not_subsingleton_iff_nontrivial.mp hsub
    by_cases hcommK : IsMulCommutative K
    · infer_instance
    by_cases hsimp : IsSimpleGroup K
    · exfalso
      have hcent_bot : Subgroup.center K = ⊥ :=
        (hsimp.eq_bot_or_eq_top_of_normal (Subgroup.center K)).resolve_right fun htop ↦
          hcommK ⟨⟨fun a b ↦ Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top b) a⟩⟩
      have hnotCyc : ¬ IsCyclic K := fun _ ↦ hcommK inferInstance
      obtain ⟨x, hx1⟩ := exists_ne (1 : K)
      have hz_ne_top : Subgroup.zpowers x ≠ ⊤ := fun htop ↦
        hnotCyc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, htop⟩)
      obtain ⟨M, hM, hxM⟩ :=
        (IsCoatomic.eq_top_or_exists_le_coatom (Subgroup.zpowers x)).resolve_left hz_ne_top
      have hM_ne_bot : M ≠ ⊥ :=
        fun hbot ↦ hx1 (Subgroup.mem_bot.mp (hbot ▸ hxM (Subgroup.mem_zpowers x)))
      have hM_norm_eq : Subgroup.normalizer (M : Set K) = M := by
        rcases eq_or_lt_of_le (Subgroup.le_normalizer (H := M)) with heq | hlt
        · exact heq.symm
        · exfalso
          have htop : Subgroup.normalizer (M : Set K) = ⊤ := hM.2 _ hlt
          have hM_norm : M.Normal := Subgroup.normalizer_eq_top_iff.mp htop
          exact (hsimp.eq_bot_or_eq_top_of_normal M).elim hM_ne_bot hM.1
      have hM_comm : IsMulCommutative M := hmax M hM
      have hTI : TauCeti.IsTISubgroup M := by
        rw [TauCeti.isTISubgroup_iff]
        intro g y hg hy hgy
        by_contra hy1
        let M' : Subgroup K := MulAut.conj g⁻¹ • M
        have hg_inv_not_norm : g⁻¹ ∉ Subgroup.normalizer (M : Set K) := by
          rw [hM_norm_eq, Subgroup.inv_mem_iff]; exact hg
        have hM'_ne : M ≠ M' := fun heq ↦ hg_inv_not_norm
          (Subgroup.mem_normalizer_iff_map_conj_eq.mpr heq.symm)
        have hsup_top : M ⊔ M' = ⊤ := hM.2 (M ⊔ M')
          (lt_of_le_of_ne le_sup_left fun heq ↦ hM'_ne
            (Subgroup.eq_of_le_of_card_ge (le_sup_right.trans heq.symm.le)
              (Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective).ge).symm)
        have hM_le_C : M ≤ Subgroup.centralizer ({y} : Set K) := fun m hm ↦ by
          rw [Subgroup.mem_centralizer_singleton_iff]
          exact show m * y = y * m from
            congrArg Subtype.val (mul_comm' (⟨m, hm⟩ : M) ⟨y, hy⟩)
        have hM'_le_C : M' ≤ Subgroup.centralizer ({y} : Set K) := by
          rintro _ ⟨m, hm, rfl⟩
          rw [Subgroup.mem_centralizer_singleton_iff]
          change (g⁻¹ * m * g⁻¹⁻¹) * y = y * (g⁻¹ * m * g⁻¹⁻¹)
          simp only [inv_inv]
          have hm_gy : m * (g * y * g⁻¹) = (g * y * g⁻¹) * m :=
            congrArg Subtype.val (mul_comm' (⟨m, hm⟩ : M) ⟨g * y * g⁻¹, hgy⟩)
          calc
            (g⁻¹ * m * g) * y = g⁻¹ * (m * (g * y * g⁻¹)) * g := by group
            _ = g⁻¹ * ((g * y * g⁻¹) * m) * g := by rw [hm_gy]
            _ = y * (g⁻¹ * m * g) := by group
        have hC_top : Subgroup.centralizer ({y} : Set K) = ⊤ :=
          top_le_iff.mp (hsup_top ▸ sup_le hM_le_C hM'_le_C)
        have hy_cent : y ∈ Subgroup.center K := Subgroup.mem_center_iff.mpr fun z ↦
          Subgroup.mem_centralizer_singleton_iff.mp (hC_top ▸ Subgroup.mem_top z)
        exact hy1 (Subgroup.mem_bot.mp (hcent_bot ▸ hy_cent))
      have hF_norm : (TauCeti.frobeniusKernelSubgroup hTI).Normal :=
        TauCeti.frobeniusKernelSubgroup_normal hTI
      exact (hsimp.eq_bot_or_eq_top_of_normal (TauCeti.frobeniusKernelSubgroup hTI)).elim
        (TauCeti.frobeniusKernelSubgroup_ne_bot hTI hM.1)
        (TauCeti.frobeniusKernelSubgroup_ne_top hTI hM_ne_bot)
    · have hex_norm : ∃ N : Subgroup K, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra hno
        refine hsimp ⟨fun N hN ↦ ?_⟩
        by_contra hbt
        push Not at hbt
        exact hno ⟨N, hN, hbt.1, hbt.2⟩
      obtain ⟨N, hNN, hN_ne_bot, hN_ne_top⟩ := hex_norm
      have : N.Normal := hNN
      obtain ⟨M, hM, hNM⟩ :=
        (IsCoatomic.eq_top_or_exists_le_coatom N).resolve_left hN_ne_top
      have : IsMulCommutative M := hmax M hM
      have : IsMulCommutative N := isMulCommutative_of_le hNM
      have hlt_c : Nat.card (K ⧸ N) < c := by
        rw [← hc, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
        exact lt_mul_of_one_lt_right Nat.card_pos
          ((Subgroup.one_lt_card_iff_ne_bot N).mpr hN_ne_bot)
      let π := QuotientGroup.mk' N
      have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
      have : Group.IsSolvable (K ⧸ N) :=
        ih (Nat.card (K ⧸ N)) hlt_c (K ⧸ N) rfl fun Mbar hMb ↦ by
          have : IsMulCommutative ↥(Mbar.comap π) :=
            hmax (Mbar.comap π) (Subgroup.isCoatom_comap_of_surjective hπ hMb)
          exact isMulCommutative_comap_to_sub hπ
      exact Group.isSolvable_of_subgroup_quotient N

/-- **Iwasawa's maximal-subgroup theorem (1941)**: every finite group whose maximal subgroups are
all cyclic is supersolvable. -/
theorem Group.isSupersolvable_of_forall_isCoatom_isCyclic {G : Type*} [Group G] [Finite G]
    (h : ∀ M : Subgroup G, IsCoatom M → IsCyclic M) : Group.IsSupersolvable G := by
  suffices ∀ (c : ℕ) (K : Type _) [Group K] [Finite K], Nat.card K = c →
      (∀ M : Subgroup K, IsCoatom M → IsCyclic M) → Group.IsSupersolvable K from
    this (Nat.card G) G rfl h
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro K _ _ hc hmax
    have : Group.IsSolvable K := Group.isSolvable_of_forall_isCoatom_isMulCommutative
      fun M hM ↦ by have := hmax M hM; infer_instance
    by_cases hsub : Subsingleton K
    · infer_instance
    have : Nontrivial K := not_subsingleton_iff_nontrivial.mp hsub
    by_cases hsimp : IsSimpleGroup K
    · have : IsMulCommutative K :=
        IsMulCommutative.of_comm (IsSimpleGroup.comm_iff_isSolvable.mpr ‹_›)
      have : Group.IsNilpotent K := CommGroup.isNilpotent
      have : IsCyclic K := inferInstance
      infer_instance
    · have hex_norm : ∃ N : Subgroup K, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra hno
        refine hsimp ⟨fun N hN ↦ ?_⟩
        by_contra hbt
        push Not at hbt
        exact hno ⟨N, hN, hbt.1, hbt.2⟩
      obtain ⟨N, hNN, hN_ne_bot, hN_ne_top⟩ := hex_norm
      have : N.Normal := hNN
      obtain ⟨M, hM, hNM⟩ :=
        (IsCoatomic.eq_top_or_exists_le_coatom N).resolve_left hN_ne_top
      have : IsCyclic M := hmax M hM
      have hCycN : IsCyclic N := Subgroup.isCyclic_of_le hNM
      have hlt_c : Nat.card (K ⧸ N) < c := by
        rw [← hc, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
        exact lt_mul_of_one_lt_right Nat.card_pos
          ((Subgroup.one_lt_card_iff_ne_bot N).mpr hN_ne_bot)
      let π := QuotientGroup.mk' N
      have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
      have : Group.IsSupersolvable (K ⧸ N) :=
        ih (Nat.card (K ⧸ N)) hlt_c (K ⧸ N) rfl fun Mbar hMb ↦ by
          have : IsCyclic ↥(Mbar.comap π) :=
            hmax (Mbar.comap π) (Subgroup.isCoatom_comap_of_surjective hπ hMb)
          let ψ : ↥(Mbar.comap π) →* ↥Mbar :=
            (π.comp (Mbar.comap π).subtype).codRestrict Mbar fun x ↦ x.property
          exact isCyclic_of_surjective ψ fun ⟨q, hq⟩ ↦ by
            obtain ⟨g, rfl⟩ := hπ q
            exact ⟨⟨g, hq⟩, rfl⟩
      have : IsCyclic ↥π.ker :=
        (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)).isCyclic.mpr hCycN
      exact Group.IsSupersolvable.of_isCyclic_ker (f := π)

private lemma characteristic_ker_transferSylow {N : Type*} [Group N] [Finite N] {p : ℕ}
    [hp : Fact p.Prime] (P : Sylow p N)
    (hNP : Subgroup.normalizer (P : Set N) ≤ Subgroup.centralizer (P : Set N)) :
    ((MonoidHom.transferSylow P hNP).ker).Characteristic := by
  let K₀ : Subgroup N := (MonoidHom.transferSylow P hNP).ker
  have hcomp : K₀.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP
  have hnot_dvd : ¬ p ∣ Nat.card K₀ := MonoidHom.not_dvd_card_ker_transferSylow P hNP
  obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
  have hcardQ : Nat.card (N ⧸ K₀) = p ^ k :=
    K₀.index_eq_card.symm.trans (hcomp.symm.index_eq_card.trans hk)
  have hmap_le : ∀ ϕ : MulAut N, K₀.map (ϕ : N →* N) ≤ K₀ := fun ϕ ↦ by
    let ψ : ↥K₀ →* N ⧸ K₀ :=
      (QuotientGroup.mk' K₀).comp ((ϕ : N →* N).comp K₀.subtype)
    have hdvd_K₀ : Nat.card ψ.range ∣ Nat.card K₀ := Subgroup.card_range_dvd ψ
    have hdvd_pk : Nat.card ψ.range ∣ p ^ k :=
      hcardQ ▸ Subgroup.card_subgroup_dvd_card ψ.range
    obtain ⟨j, -, hpow⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd_pk
    have hj0 : j = 0 := by
      by_contra hj_ne
      exact hnot_dvd ((dvd_pow_self p hj_ne).trans (hpow ▸ hdvd_K₀))
    have hcard_one : Nat.card ψ.range = 1 := by rw [hpow, hj0, pow_zero]
    have hrange_bot : ψ.range = ⊥ := Subgroup.card_eq_one.mp hcard_one
    rintro _ ⟨x, hx, rfl⟩
    have h1 : ψ ⟨x, hx⟩ = 1 := Subgroup.mem_bot.mp (hrange_bot ▸ ⟨⟨x, hx⟩, rfl⟩)
    exact (QuotientGroup.eq_one_iff (ϕ x)).mp h1
  refine Subgroup.characteristic_iff_map_eq.mpr fun ϕ ↦ le_antisymm (hmap_le ϕ) ?_
  calc
    K₀ = (K₀.map (ϕ.symm : N →* N)).map (ϕ : N →* N) := by simp [Subgroup.map_map]
    _ ≤ K₀.map (ϕ : N →* N) := Subgroup.map_mono (hmap_le ϕ.symm)

/-- Every finite group in which each maximal subgroup is either normal or commutative is
solvable. -/
theorem Group.isSolvable_of_forall_isCoatom_normal_or_isMulCommutative {G : Type*} [Group G]
    [Finite G] (h : ∀ M : Subgroup G, IsCoatom M → M.Normal ∨ IsMulCommutative M) :
    Group.IsSolvable G := by
  suffices ∀ (c : ℕ) (K : Type _) [Group K] [Finite K], Nat.card K = c →
      (∀ M : Subgroup K, IsCoatom M → M.Normal ∨ IsMulCommutative M) →
        Group.IsSolvable K from
    this (Nat.card G) G rfl h
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro K _ _ hc hmax
    by_cases hsub : Subsingleton K
    · infer_instance
    have : Nontrivial K := not_subsingleton_iff_nontrivial.mp hsub
    have hquot_solv : ∀ (L : Subgroup K) [L.Normal], L ≠ ⊥ → Group.IsSolvable (K ⧸ L) :=
      fun L _ hL_ne ↦ by
        have hlt_c : Nat.card (K ⧸ L) < c := by
          rw [← hc, Subgroup.card_eq_card_quotient_mul_card_subgroup L]
          exact lt_mul_of_one_lt_right Nat.card_pos
            ((Subgroup.one_lt_card_iff_ne_bot L).mpr hL_ne)
        let π := QuotientGroup.mk' L
        have hπ : Function.Surjective π := QuotientGroup.mk'_surjective L
        refine ih (Nat.card (K ⧸ L)) hlt_c (K ⧸ L) rfl fun Mbar hMb ↦ ?_
        rcases hmax (Mbar.comap π) (Subgroup.isCoatom_comap_of_surjective hπ hMb) with hN | hC
        · left
          rw [← Subgroup.map_comap_eq_self_of_surjective hπ Mbar]
          exact hN.map π hπ
        · exact Or.inr (isMulCommutative_comap_to_sub hπ)
    have htop_ns_ne_bot : (⊤ : PaperLib.NormalSubgroup K) ≠ ⊥ := fun htop ↦ by
      obtain ⟨x, hx1⟩ := exists_ne (1 : K)
      have htop_sub : (⊤ : Subgroup K) = ⊥ :=
        congrArg PaperLib.NormalSubgroup.toSubgroup htop
      exact hx1 (Subgroup.mem_bot.mp (htop_sub ▸ Subgroup.mem_top x))
    obtain ⟨A, hA_atom, -⟩ :=
      (IsAtomic.eq_bot_or_exists_atom_le (⊤ : PaperLib.NormalSubgroup K)).resolve_left
        htop_ns_ne_bot
    let N : Subgroup K := A.toSubgroup
    have hN_min : PaperLib.Subgroup.IsMinimalNormal N :=
      (PaperLib.NormalSubgroup.isAtom_iff A).mp hA_atom
    have : N.Normal := hN_min.normal
    by_cases h_other : ∃ L : Subgroup K, L.Normal ∧ L ≠ ⊥ ∧ ¬ N ≤ L
    · obtain ⟨L, hLN, hL_ne, hnot_le⟩ := h_other
      have : L.Normal := hLN
      have hinf_bot : N ⊓ L = ⊥ :=
        (hN_min.eq_bot_or_eq_self (Subgroup.normal_inf_normal N L) inf_le_left).resolve_right
          fun heq ↦ hnot_le (inf_eq_left.mp heq)
      have : Group.IsSolvable (K ⧸ N) := hquot_solv N hN_min.ne_bot
      have : Group.IsSolvable (K ⧸ L) := hquot_solv L hL_ne
      let δ : K →* (K ⧸ N) × (K ⧸ L) :=
        MonoidHom.prod (QuotientGroup.mk' N) (QuotientGroup.mk' L)
      have hδ_inj : Function.Injective δ := by
        rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_prod, QuotientGroup.ker_mk',
          QuotientGroup.ker_mk']
        exact hinf_bot
      exact Group.isSolvable_of_isSolvable_injective hδ_inj
    push Not at h_other
    by_cases hN_top : N = ⊤
    · refine Group.isSolvable_of_forall_isCoatom_isMulCommutative fun M hM ↦ ?_
      rcases hmax M hM with hMN | hMC
      · by_cases hM_bot : M = ⊥
        · subst hM_bot; infer_instance
        · exact (hM.1 (top_le_iff.mp (hN_top ▸ h_other M hMN hM_bot))).elim
      · exact hMC
    have : Group.IsSolvable (K ⧸ N) := hquot_solv N hN_min.ne_bot
    by_cases hN_solv : Group.IsSolvable N
    · exact Group.isSolvable_of_subgroup_quotient N
    exfalso
    have hN_not_nil : ¬ Group.IsNilpotent N := fun _ ↦ hN_solv inferInstance
    have hnot_sylow :
        ¬ ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p N), (P : Subgroup N).Normal :=
      mt ((Group.isNilpotent_of_finite_tfae (G := N)).out 1 4).mpr hN_not_nil
    push Not at hnot_sylow
    obtain ⟨p, hp, P, hP_not_norm⟩ := hnot_sylow
    have hP_ne_bot : (P : Subgroup N) ≠ ⊥ := fun hb ↦ hP_not_norm (hb ▸ Subgroup.normal_bot)
    have hP_ne_top : (P : Subgroup N) ≠ ⊤ := fun ht ↦ hP_not_norm (ht ▸ Subgroup.normal_top)
    let P_K : Subgroup K := (P : Subgroup N).map N.subtype
    let NK : Subgroup K := Subgroup.normalizer (P_K : Set K)
    have hfrat : NK ⊔ N = ⊤ := Sylow.normalizer_sup_eq_top P
    have hNK_ne_top : NK ≠ ⊤ :=
      fun htop ↦ hP_not_norm (Subgroup.normalizer_eq_top_iff.mp htop).of_map_subtype
    have hPK_ne_bot : P_K ≠ ⊥ := fun hbot ↦
      hP_ne_bot ((Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective).mp hbot)
    obtain ⟨M, hM, hNK_le_M⟩ :=
      (IsCoatomic.eq_top_or_exists_le_coatom NK).resolve_left hNK_ne_top
    have hM_ne_bot : M ≠ ⊥ := fun hbot ↦
      hPK_ne_bot (le_bot_iff.mp ((Subgroup.le_normalizer.trans hNK_le_M).trans hbot.le))
    have hN_not_le_M : ¬ N ≤ M :=
      fun hNM ↦ hM.1 (top_le_iff.mp (hfrat ▸ sup_le hNK_le_M hNM))
    have hM_not_norm : ¬ M.Normal := fun hMN ↦ hN_not_le_M (h_other M hMN hM_ne_bot)
    have : IsMulCommutative M := (hmax M hM).resolve_left hM_not_norm
    let NN : Subgroup N := Subgroup.normalizer ((P : Subgroup N) : Set N)
    have hNN_map_le : NN.map N.subtype ≤ NK := by
      rintro _ ⟨x, hx, rfl⟩
      refine Subgroup.mem_normalizer_iff.mpr fun u ↦ ⟨?_, ?_⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨x * v * x⁻¹, (Subgroup.mem_normalizer_iff.mp hx v).mp hv, rfl⟩
      · rintro ⟨v, hv, hv_eq⟩
        have hv' : x⁻¹ * v * x ∈ (P : Subgroup N) := by
          simpa only [inv_inv] using (Subgroup.mem_normalizer_iff.mp (NN.inv_mem hx) v).mp hv
        refine ⟨x⁻¹ * v * x, hv', ?_⟩
        change (v : K) = (x : K) * u * (x : K)⁻¹ at hv_eq
        change (x : K)⁻¹ * (v : K) * (x : K) = u
        rw [hv_eq]
        group
    have : IsMulCommutative ↥(NN.map N.subtype) :=
      isMulCommutative_of_le (hNN_map_le.trans hNK_le_M)
    have hNN_comm : IsMulCommutative NN :=
      ⟨⟨fun a b ↦ Subtype.ext <| N.subtype_injective <| congrArg Subtype.val <|
        mul_comm' (⟨N.subtype a.val, Subgroup.mem_map_of_mem _ a.property⟩ : ↥(NN.map N.subtype))
          ⟨N.subtype b.val, Subgroup.mem_map_of_mem _ b.property⟩⟩⟩
    have hNP_cent : NN ≤ Subgroup.centralizer ((P : Subgroup N) : Set N) := fun n hn y hy ↦
      congrArg Subtype.val (mul_comm' (⟨y, Subgroup.le_normalizer hy⟩ : NN) ⟨n, hn⟩)
    let K₀ : Subgroup N := (MonoidHom.transferSylow P hNP_cent).ker
    have hcomp : K₀.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP_cent
    have : K₀.Characteristic := characteristic_ker_transferSylow P hNP_cent
    have hK₀_ne_bot : K₀ ≠ ⊥ := fun hbot ↦ by
      have hc := hcomp.index_eq_card
      rw [hbot, Subgroup.card_bot] at hc
      exact hP_ne_top (Subgroup.index_eq_one.mp hc)
    have hK₀_ne_top : K₀ ≠ ⊤ := fun htop ↦ by
      have hc := hcomp.symm.index_eq_card
      rw [htop, Subgroup.index_top] at hc
      exact hP_ne_bot (Subgroup.card_eq_one.mp hc.symm)
    let L₀ : Subgroup K := K₀.map N.subtype
    have hL₀_norm : L₀.Normal := ConjAct.normal_of_characteristic_of_normal
    have hL₀_ne_bot : L₀ ≠ ⊥ := fun hbot ↦
      hK₀_ne_bot ((Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective).mp hbot)
    have hL₀_ne_N : L₀ ≠ N := fun heq ↦ hK₀_ne_top <| by
      have hc := congrArg (Subgroup.comap N.subtype) heq
      have hcomap_N : N.comap N.subtype = ⊤ := eq_top_iff.mpr fun x _ ↦ x.property
      rwa [Subgroup.comap_map_eq_self_of_injective N.subtype_injective, hcomap_N] at hc
    exact (hN_min.eq_bot_or_eq_self hL₀_norm (Subgroup.map_subtype_le K₀)).elim
      hL₀_ne_bot hL₀_ne_N

end MaximalSubgroupSolvability

/-! ### 5. Domain-Authentic `[Nontrivial]` Witnesses on $Q_8$, $A_4$, and $A_5$ -/

namespace QuaternionGroup

/-- Every generalized quaternion group `QuaternionGroup n` (`n : ℕ`, including infinite
`n = 0`) is supersolvable via its cyclic rotation subgroup of index `2`. -/
instance instIsSupersolvable (n : ℕ) : Group.IsSupersolvable (QuaternionGroup n) :=
  Group.IsSupersolvable.of_isCyclic_of_index_eq_two (TauCeti.index_quaternionRotations n)

private lemma orderOf_eq_four_of_ne_pm_one {g : QuaternionGroup 2} (h1 : g ≠ 1) (h2 : g ≠ a 2) :
    orderOf g = 4 := by
  have hsq : ∀ x : QuaternionGroup 2, x ≠ 1 → x ≠ a 2 → x ^ 2 ≠ 1 ∧ x ^ 4 = 1 := by decide
  obtain ⟨hs2, hs4⟩ := hsq g h1 h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using hs2) (by simpa using hs4)

/-- Every maximal subgroup of `QuaternionGroup 2` ($Q_8$) has order `4` and is cyclic. -/
theorem isCyclic_of_isCoatom_two {M : Subgroup (QuaternionGroup 2)} (hM : IsCoatom M) :
    IsCyclic M := by
  have hcardQ8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP2 : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.iff_card.mpr ⟨3, hcardQ8⟩
  have : Group.IsNilpotent (QuaternionGroup 2) := hP2.isNilpotent
  have hidx : M.index = 2 := (hP2.isCoatom_iff_index_eq_prime).mp hM
  have hcardM : Nat.card M = 4 := by
    have hm := M.card_mul_index
    rw [hidx, hcardQ8] at hm; omega
  have hex : ∃ m : M, (m : QuaternionGroup 2) ≠ 1 ∧ (m : QuaternionGroup 2) ≠ a 2 := by
    by_contra hall
    push Not at hall
    let f : M → Bool := fun m ↦ decide ((m : QuaternionGroup 2) = 1)
    have hf_inj : Function.Injective f := fun x y hxy ↦ Subtype.ext <| by
      by_cases hx1 : (x : QuaternionGroup 2) = 1 <;>
        by_cases hy1 : (y : QuaternionGroup 2) = 1
      · exact hx1.trans hy1.symm
      · exfalso
        have htrue : f x = true := decide_eq_true hx1
        have hfalse : f y = false := decide_eq_false hy1
        exact Bool.false_ne_true (hfalse.symm.trans (hxy.symm.trans htrue))
      · exfalso
        have hfalse : f x = false := decide_eq_false hx1
        have htrue : f y = true := decide_eq_true hy1
        exact Bool.false_ne_true (hfalse.symm.trans (hxy.trans htrue))
      · exact (hall x hx1).trans (hall y hy1).symm
    have hle2 : Nat.card M ≤ 2 :=
      (Nat.card_le_card_of_injective f hf_inj).trans_eq (by simp)
    omega
  obtain ⟨m, hm1, hm2⟩ := hex
  refine isCyclic_of_orderOf_eq_card m ?_
  have hord_m : orderOf m = orderOf (m : QuaternionGroup 2) :=
    (orderOf_injective M.subtype M.subtype_injective m).symm
  rw [hord_m, orderOf_eq_four_of_ne_pm_one hm1 hm2, hcardM]

/-- Positive Miller–Moreno / Iwasawa `[Nontrivial]` witness on `QuaternionGroup 2` ($Q_8$): all
maximal subgroups are cyclic and $Q_8$ is supersolvable, yet $Q_8$ is neither cyclic nor a
$Z$-group. -/
theorem forall_isCoatom_isCyclic_and_not_isCyclic_two :
    (∀ M : Subgroup (QuaternionGroup 2), IsCoatom M → IsCyclic M) ∧
      ¬ IsCyclic (QuaternionGroup 2) ∧
      ¬ IsZGroup (QuaternionGroup 2) ∧
      Group.IsSupersolvable (QuaternionGroup 2) := by
  have hnot_comm : ¬ IsMulCommutative (QuaternionGroup 2) := fun hc ↦ by
    have h1 := mul_comm' (a 1 : QuaternionGroup 2) (xa 0)
    exact absurd h1 (by decide)
  have hnot_cyc : ¬ IsCyclic (QuaternionGroup 2) := fun _ ↦ hnot_comm inferInstance
  refine ⟨fun _ hM ↦ isCyclic_of_isCoatom_two hM, hnot_cyc, fun hZ ↦ ?_, inferInstance⟩
  have hcardQ8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 (QuaternionGroup 2) :=
    (IsPGroup.iff_card.mpr ⟨3, by rw [Subgroup.card_top, hcardQ8]; rfl⟩ :
      IsPGroup 2 (⊤ : Subgroup (QuaternionGroup 2))).toSylow
      (by rw [Subgroup.index_top]; decide)
  have hCycP : IsCyclic P := IsZGroup.isZGroup 2 Nat.prime_two P
  exact hnot_cyc (Subgroup.topEquiv.isCyclic.mp hCycP)

end QuaternionGroup

namespace alternatingGroup

/-- Every proper subgroup `M ≠ ⊤` of `alternatingGroup (Fin 4)` ($A_4$) is either normal in
$A_4$ or cyclic. -/
theorem normal_or_isCyclic_of_ne_top_fin_four {M : Subgroup (alternatingGroup (Fin 4))}
    (hM : M ≠ ⊤) : M.Normal ∨ IsCyclic M := by
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four (by simp)
  have hmul : Nat.card M * M.index = 12 := M.card_mul_index.trans hcardA4
  have hidx_gt1 : 1 < M.index := by
    have hp := M.index_pos
    have hne1 : M.index ≠ 1 := mt Subgroup.index_eq_one.mp hM
    omega
  have hcard_le6 : Nat.card M ≤ 6 := by nlinarith
  have hcard_pos : 0 < Nat.card M := Nat.card_pos
  interval_cases hcardM : Nat.card M
  · have : Subsingleton M := Finite.card_le_one_iff_subsingleton.mp hcardM.le
    exact Or.inr inferInstance
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Or.inr (isCyclic_of_prime_card hcardM)
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact Or.inr (isCyclic_of_prime_card hcardM)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let S : Sylow 2 (alternatingGroup (Fin 4)) :=
      (IsPGroup.iff_card.mpr ⟨2, hcardM⟩).toSylow (by rw [show M.index = 3 by omega]; decide)
    have hM_eq : M = alternatingGroup.kleinFour (Fin 4) :=
      alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four (by simp) S
    exact Or.inl (hM_eq ▸ alternatingGroup.normal_kleinFour (by simp))
  · omega
  · exact Or.inl (Subgroup.normal_of_index_eq_two (by omega))

/-- Every maximal subgroup of `alternatingGroup (Fin 4)` ($A_4$) is either normal or
commutative. -/
theorem normal_or_isMulCommutative_of_isCoatom_fin_four {M : Subgroup (alternatingGroup (Fin 4))}
    (hM : IsCoatom M) : M.Normal ∨ IsMulCommutative M :=
  (normal_or_isCyclic_of_ne_top_fin_four hM.1).imp id fun hc ↦ by
    have : IsCyclic M := hc; infer_instance

/-- Sharpness witness for `IsCoatom.prime_index_of_isSupersolvable`: the solvable group
`alternatingGroup (Fin 4)` ($A_4$) possesses a maximal subgroup of non-prime index `4`. -/
theorem exists_isCoatom_not_prime_index_fin_four :
    ∃ M : Subgroup (alternatingGroup (Fin 4)), IsCoatom M ∧ ¬ M.index.Prime := by
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four (by simp)
  let c : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hord_c : orderOf c = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide : c ^ 3 = 1) (by decide : c ≠ 1)
  let P : Subgroup (alternatingGroup (Fin 4)) := Subgroup.zpowers c
  have hcardP : Nat.card P = 3 := (Nat.card_zpowers c).trans hord_c
  have hP_ne_top : P ≠ ⊤ := fun htop ↦ by
    rw [htop, Subgroup.card_top, hcardA4] at hcardP; omega
  obtain ⟨M, hM, hPM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom P).resolve_left hP_ne_top
  refine ⟨M, hM, ?_⟩
  have h3_dvd : 3 ∣ Nat.card M := hcardP ▸ Subgroup.card_dvd_of_le hPM
  have hmul : Nat.card M * M.index = 12 := M.card_mul_index.trans hcardA4
  have hidx_gt1 : 1 < M.index := by
    have hp := M.index_pos
    have hne1 : M.index ≠ 1 := mt Subgroup.index_eq_one.mp hM.1
    omega
  have hnot_idx2 : M.index ≠ 2 := fun h2 ↦ by
    have : M.Normal := Subgroup.normal_of_index_eq_two h2
    have hcardQ : Nat.card (alternatingGroup (Fin 4) ⧸ M) = 2 := M.index_eq_card.symm.trans h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic (alternatingGroup (Fin 4) ⧸ M) := isCyclic_of_prime_card hcardQ
    have hcomm_le : _root_.commutator (alternatingGroup (Fin 4)) ≤ M :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
    rw [← alternatingGroup.kleinFour_eq_commutator (by simp)] at hcomm_le
    have hV4 : Nat.card ↥(alternatingGroup.kleinFour (Fin 4)) = 4 :=
      alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
    have h4_dvd : 4 ∣ Nat.card M := by
      have hd := Subgroup.card_dvd_of_le hcomm_le
      rwa [hV4] at hd
    rw [h2] at hmul
    have hcard6 : Nat.card M = 6 := by omega
    rw [hcard6] at h4_dvd
    exact absurd h4_dvd (by decide)
  have hidx4 : M.index = 4 := by
    obtain ⟨k, hk⟩ := h3_dvd
    rw [hk] at hmul
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
      rw [hk0] at hmul; omega
    have hk_le : k ≤ 2 := by nlinarith
    interval_cases k
    · omega
    · exfalso; exact hnot_idx2 (by omega)
  rw [hidx4]; decide

/-- Separation witness on `alternatingGroup (Fin 4)` ($A_4$): every maximal subgroup is normal or
cyclic (hence normal or commutative) and $A_4$ is solvable, yet $A_4$ is not supersolvable. -/
theorem isCoatom_normal_or_isCyclic_and_not_isSupersolvable_fin_four :
    (∀ M : Subgroup (alternatingGroup (Fin 4)), IsCoatom M → M.Normal ∨ IsCyclic M) ∧
      Group.IsSolvable (alternatingGroup (Fin 4)) ∧
      ¬ Group.IsSupersolvable (alternatingGroup (Fin 4)) :=
  ⟨fun _ hM ↦ normal_or_isCyclic_of_ne_top_fin_four hM.1, inferInstance,
    not_isSupersolvable_fin_four⟩

/-- Negative witness on `alternatingGroup (Fin 5)` ($A_5$): $A_5$ contains a maximal subgroup that
is neither normal in $A_5$ nor commutative. -/
theorem exists_isCoatom_not_normal_and_not_isMulCommutative_fin_five :
    ∃ M : Subgroup (alternatingGroup (Fin 5)),
      IsCoatom M ∧ ¬ M.Normal ∧ ¬ IsMulCommutative M := by
  by_contra hno
  push Not at hno
  have hsolv : Group.IsSolvable (alternatingGroup (Fin 5)) :=
    Group.isSolvable_of_forall_isCoatom_normal_or_isMulCommutative fun M hM ↦
      or_iff_not_imp_left.mpr (hno M hM)
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have : IsMulCommutative (alternatingGroup (Fin 5)) :=
    IsMulCommutative.of_comm (IsSimpleGroup.comm_iff_isSolvable.mpr hsolv)
  exact PaperLib.NormalSubgroup.not_commutator_top_le_bot_alternatingGroup_fin_five
    (commutator_eq_bot (G := alternatingGroup (Fin 5))).le

/-- Non-solvable sharpness witness on `alternatingGroup (Fin 5)` ($A_5$) for
`Group.isSolvable_of_forall_isCoatom_normal_or_isMulCommutative`. -/
theorem not_forall_isCoatom_and_not_isSolvable_fin_five :
    ¬ (∀ M : Subgroup (alternatingGroup (Fin 5)),
        IsCoatom M → M.Normal ∨ IsMulCommutative M) ∧
      ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  refine ⟨fun hall ↦ ?_, fun hsolv ↦ ?_⟩
  · obtain ⟨M, hM, hnn, hnc⟩ := exists_isCoatom_not_normal_and_not_isMulCommutative_fin_five
    exact (hall M hM).elim hnn hnc
  · have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
    have : IsMulCommutative (alternatingGroup (Fin 5)) :=
      IsMulCommutative.of_comm (IsSimpleGroup.comm_iff_isSolvable.mpr hsolv)
    exact PaperLib.NormalSubgroup.not_commutator_top_le_bot_alternatingGroup_fin_five
      (commutator_eq_bot (G := alternatingGroup (Fin 5))).le

end alternatingGroup

end
