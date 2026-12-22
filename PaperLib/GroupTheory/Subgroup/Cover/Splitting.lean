module

public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import PaperLib.GroupTheory.Subgroup.Cover.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Transfer
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Herstein's Solvability Theorem and Pylaev--Kuzennyĭ Semidirect Splitting

Structure and splitting theorems for finite groups admitting abelian or cyclic maximal proper
subgroups, together with concrete splitting, cover-count, and sharpness witnesses on $S_3$, $A_4$,
and $A_5$ following Herstein and Pylaev--Kuzennyĭ.

## Main definitions

- `PaperLib.Subgroup.conjNormalHom`: conjugation action `H →* MulAut N` of a subgroup `H ≤ G` on
  a normal subgroup `N ⊴ G`.
- `PaperLib.Subgroup.IsComplement'.semidirectProductMulEquiv`: bundled internal semidirect-product
  recognition isomorphism `N ⋊[conjNormalHom N H] H ≃* G` from `hcomp : N.IsComplement' H`, with
  `@[simp]` evaluation rules on `inl`, `inr`, and `symm`.
- `PaperLib.Subgroup.coprimeHallSubgroup`: the Hall $p'$-subgroup of an abelian subgroup `M ≤ G`
  consisting of elements of order coprime to `p`.

## Main results

- `PaperLib.IsCoatom.exists_prime_pow_index_of_isSolvable`,
  `PaperLib.Group.isSolvable_of_isCoatom_isMulCommutative`,
  `PaperLib.IsCoatom.exists_prime_pow_index_of_isMulCommutative`: prime-power index of maximal
  subgroups in finite solvable groups and Herstein's theorem that every finite group possessing an
  abelian maximal proper subgroup is solvable.
- `PaperLib.Subgroup.coprime_card_coprimeHallSubgroup`,
  `PaperLib.Subgroup.exists_index_coprimeHallSubgroup_eq_pow`,
  `PaperLib.Subgroup.isHallPiSubgroup_coprimeHallSubgroup`,
  `PaperLib.Subgroup.coprimeHallSubgroup_eq_map_piCore`,
  `PaperLib.Subgroup.isComplement'_coprimeHallSubgroup_sylow`,
  `PaperLib.Subgroup.exists_sylow_normal_complement_of_isCoatom_isCyclic`,
  `PaperLib.Subgroup.exists_prime_pow_and_sylow_normal_complement_of_isCoatom_isCyclic`:
  properties of the Hall $p'$-subgroup and the Pylaev--Kuzennyĭ semidirect splitting dichotomy
  ($G = A \rtimes P$ with $A \trianglelefteq G$ or $G = P \rtimes A$ with $P \trianglelefteq G$).
- `PaperLib.Equiv.Perm.isCoatom_and_isCyclic_alternatingGroup_fin_three`,
  `PaperLib.Equiv.Perm.isCoatom_and_isComplement'_zpowers_swap_fin_three`,
  `PaperLib.alternatingGroup.exists_isCoatom_isCyclic_index_eq_four_fin_four`,
  `PaperLib.alternatingGroup.noncyclicCoverCandidates_fin_four`,
  `PaperLib.alternatingGroup.irredundantSubgroupCoverCount_fin_four`,
  `PaperLib.alternatingGroup.normalIrredundantSubgroupCoverCount_fin_four`,
  `PaperLib.alternatingGroup.not_exists_isCoatom_and_isMulCommutative_fin_five`,
  `PaperLib.alternatingGroup.exists_isCoatom_not_prime_pow_index_fin_five`: concrete witnesses on
  `Equiv.Perm (Fin 3)`, `alternatingGroup (Fin 4)`, and `alternatingGroup (Fin 5)`.

## References

- I. N. Herstein, *A Remark on Finite Groups*, Proc. Amer. Math. Soc. (1958),
  doi:10.1090/s0002-9939-1958-0093542-8.
- V. V. Pylaev and N. F. Kuzennyĭ, *Finite groups with a cyclic maximal subgroup*, Ukrainian
  Math. J. (1977), doi:10.1007/bf01095210.
- D. J. S. Robinson, *A Course in the Theory of Groups*, Springer (1982),
  doi:10.1007/978-1-4684-0128-8.
* Jonathan Cohen, Kyle Rosengartner, *Finite Groups With Two Irredundant Covers*,
  arXiv:2206.10506 (2022) (CC BY 4.0). -/

public section

open scoped Pointwise commutatorElement

/-! ### 1. Internal Semidirect-Product Recognition Helper -/

namespace PaperLib.Subgroup

section SemidirectRecognition

variable {G : Type*} [Group G]

/-- Conjugation action `H →* MulAut N` of a subgroup `H ≤ G` on a normal subgroup `N ⊴ G`. -/
@[expose]
def conjNormalHom (N H : Subgroup G) [N.Normal] : H →* MulAut N :=
  (MulAut.conjNormal (H := N)).comp H.subtype

theorem conjNormalHom_def (N H : Subgroup G) [N.Normal] :
    conjNormalHom N H = (MulAut.conjNormal (H := N)).comp H.subtype := rfl

@[simp, grind =]
theorem coe_conjNormalHom_apply (N H : Subgroup G) [N.Normal] (h : H) (n : N) :
    (conjNormalHom N H h n : G) = (h : G) * (n : G) * (h : G)⁻¹ := rfl

@[simp]
theorem coe_conjNormalHom_symm_apply (N H : Subgroup G) [N.Normal] (h : H) (n : N) :
    ((conjNormalHom N H h).symm n : G) = (h : G)⁻¹ * (n : G) * (h : G) :=
  MulAut.conjNormal_symm_apply (h : G) n

namespace IsComplement'

variable {N H : Subgroup G} [N.Normal]

/-- Bundled internal semidirect-product isomorphism `N ⋊[conjNormalHom N H] H ≃* G` induced by a
complement `H` to a normal subgroup `N ⊴ G`. -/
@[expose]
noncomputable def semidirectProductMulEquiv (hcomp : N.IsComplement' H) :
    N ⋊[conjNormalHom N H] H ≃* G :=
  MulEquiv.ofBijective
    (SemidirectProduct.lift N.subtype H.subtype fun _ ↦ by ext; rfl)
    ((SemidirectProduct.equivProd.bijective_comp _).mpr hcomp)

theorem semidirectProductMulEquiv_def (hcomp : N.IsComplement' H) :
    semidirectProductMulEquiv hcomp =
      MulEquiv.ofBijective
        (SemidirectProduct.lift N.subtype H.subtype fun _ ↦ by ext; rfl)
        ((SemidirectProduct.equivProd.bijective_comp _).mpr hcomp) := rfl

/-- Forward evaluation of `semidirectProductMulEquiv` multiplies the `N` and `H` factors in `G`. -/
theorem semidirectProductMulEquiv_apply (hcomp : N.IsComplement' H)
    (x : N ⋊[conjNormalHom N H] H) :
    semidirectProductMulEquiv hcomp x = (x.left : G) * (x.right : G) := rfl

@[simp]
theorem semidirectProductMulEquiv_inl (hcomp : N.IsComplement' H) (n : N) :
    semidirectProductMulEquiv hcomp (SemidirectProduct.inl n) = (n : G) := by
  simp [semidirectProductMulEquiv_apply]

@[simp]
theorem semidirectProductMulEquiv_inr (hcomp : N.IsComplement' H) (h : H) :
    semidirectProductMulEquiv hcomp (SemidirectProduct.inr h) = (h : G) := by
  simp [semidirectProductMulEquiv_apply]

/-- Inverse evaluation of `semidirectProductMulEquiv` decomposes `g : G` via `hcomp.equiv`. -/
theorem semidirectProductMulEquiv_symm_apply (hcomp : N.IsComplement' H) (g : G) :
    (semidirectProductMulEquiv hcomp).symm g = ⟨(hcomp.equiv g).1, (hcomp.equiv g).2⟩ := by
  apply (semidirectProductMulEquiv hcomp).injective
  rw [MulEquiv.apply_symm_apply, semidirectProductMulEquiv_apply]
  exact (hcomp.equiv_fst_mul_equiv_snd g).symm

@[simp]
theorem semidirectProductMulEquiv_symm_coe_left (hcomp : N.IsComplement' H) (n : N) :
    (semidirectProductMulEquiv hcomp).symm (n : G) = SemidirectProduct.inl n :=
  (semidirectProductMulEquiv hcomp).symm_apply_eq.mpr
    (semidirectProductMulEquiv_inl hcomp n).symm

@[simp]
theorem semidirectProductMulEquiv_symm_coe_right (hcomp : N.IsComplement' H) (h : H) :
    (semidirectProductMulEquiv hcomp).symm (h : G) = SemidirectProduct.inr h :=
  (semidirectProductMulEquiv hcomp).symm_apply_eq.mpr
    (semidirectProductMulEquiv_inr hcomp h).symm

/-- Inverse of `semidirectProductMulEquiv` on a product `(n : G) * (h : G)` recovers `⟨n, h⟩`. -/
theorem semidirectProductMulEquiv_symm_mul (hcomp : N.IsComplement' H) (n : N) (h : H) :
    (semidirectProductMulEquiv hcomp).symm ((n : G) * (h : G)) = ⟨n, h⟩ :=
  (semidirectProductMulEquiv hcomp).symm_apply_eq.mpr rfl

end IsComplement'

end SemidirectRecognition

end PaperLib.Subgroup

/-! ### 2. Herstein's Solvability Theorem and Prime-Power Maximal Index -/

namespace PaperLib

section HersteinSolvable

private lemma isSolvable_of_mulComm {H : Type*} [Group H] [IsMulCommutative H] :
    _root_.Group.IsSolvable H :=
  _root_.Group.isSolvable_of_comm fun a b ↦ mul_comm' a b

private lemma finset_prod_dvd_of_coprime {α : Type*} (S : Finset α) (f : α → ℕ) {m : ℕ}
    (hcop : (S : Set α).Pairwise fun a b ↦ (f a).Coprime (f b))
    (hdvd : ∀ a ∈ S, f a ∣ m) : (∏ a ∈ S, f a) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_prod : (f a).Coprime (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
          (fun heq ↦ ha (heq ▸ hb))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (hcop.mono fun _ hx ↦ Finset.mem_insert_of_mem hx)
        fun b hb ↦ hdvd b (Finset.mem_insert_of_mem hb))

private lemma le_normalizer_of_le_comm {G : Type*} [Group G] {S M : Subgroup G}
    [IsMulCommutative M] (hSM : S ≤ M) : M ≤ Subgroup.normalizer (S : Set G) := fun m hm ↦
  Subgroup.mem_normalizer_iff.mpr fun s ↦ ⟨fun hs ↦ by
    have hm1 : m * s = s * m := congrArg Subtype.val (mul_comm' (⟨m, hm⟩ : M) ⟨s, hSM hs⟩)
    exact (show m * s * m⁻¹ = s by rw [hm1, mul_inv_cancel_right]).symm ▸ hs, fun hs ↦ by
    have hsM : s ∈ M := (show m⁻¹ * (m * s * m⁻¹) * m = s by group) ▸
      M.mul_mem (M.mul_mem (M.inv_mem hm) (hSM hs)) hm
    have hm1 : m * s = s * m := congrArg Subtype.val (mul_comm' (⟨m, hm⟩ : M) ⟨s, hsM⟩)
    exact (show m * s * m⁻¹ = s by rw [hm1, mul_inv_cancel_right]) ▸ hs⟩

private lemma exists_minimal_normal_of_nontrivial {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let S : Set (Subgroup G) := {N : Subgroup G | N.Normal ∧ N ≠ ⊥}
  have hSfin : S.Finite := Set.toFinite S
  obtain ⟨N, hNmem, hNmin⟩ := Finset.exists_min_image hSfin.toFinset
    (fun L : Subgroup G ↦ Nat.card L)
    ⟨⊤, hSfin.mem_toFinset.mpr ⟨Subgroup.normal_top, bot_ne_top.symm⟩⟩
  obtain ⟨hNnorm, hNne⟩ := hSfin.mem_toFinset.mp hNmem
  exact ⟨N, hNnorm, hNne, fun L hLnorm hLN ↦ if hLbot : L = ⊥ then Or.inl hLbot else
    Or.inr (Subgroup.eq_of_le_of_card_ge hLN (hNmin L (hSfin.mem_toFinset.mpr ⟨hLnorm, hLbot⟩)))⟩

private lemma minimal_normal_prime_pow_of_isSolvable {G : Type*} [Group G] [Finite G]
    [_root_.Group.IsSolvable G] {N : Subgroup G} [N.Normal] (hNne : N ≠ ⊥)
    (hNmin : ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N) :
    IsMulCommutative N ∧ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ Nat.card N = p ^ k := by
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNne
  have hcomm_lt : _root_.commutator N < ⊤ :=
    _root_.Group.IsSolvable.commutator_lt_top_of_nontrivial N
  let C : Subgroup G := (_root_.commutator N).map N.subtype
  have hCneN : C ≠ N := fun heq ↦ hcomm_lt.ne <| by
    have hc := congrArg (Subgroup.comap N.subtype) heq
    have htop : N.comap N.subtype = ⊤ := eq_top_iff.mpr fun x _ ↦ x.property
    rwa [Subgroup.comap_map_eq_self_of_injective N.subtype_injective, htop] at hc
  have hCbot : C = ⊥ :=
    (hNmin C ConjAct.normal_of_characteristic_of_normal (Subgroup.map_subtype_le _)).resolve_right
      hCneN
  have hcommN_bot : _root_.commutator N = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective).mp hCbot
  have hcommN : IsMulCommutative N := ⟨⟨fun a b ↦ by
    have hmem : ⁅a, b⁆ ∈ _root_.commutator N :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [hcommN_bot, Subgroup.mem_bot] at hmem
    exact commutatorElement_eq_one_iff_mul_comm.mp hmem⟩⟩
  have hcard_gt1 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).mpr hNne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card N ≠ 1)
  have : Fact p.Prime := ⟨hp⟩
  let E : Subgroup N :=
    { carrier := {x : N | x ^ p = 1}
      one_mem' := one_pow p
      mul_mem' := fun {x y} hx hy ↦ by
        rw [Set.mem_ofPred_eq] at hx hy ⊢; rw [Commute.mul_pow (mul_comm' x y), hx, hy, one_mul]
      inv_mem' := fun {x} hx ↦ by rw [Set.mem_ofPred_eq] at hx ⊢; rw [inv_pow, hx, inv_one] }
  have hEchar : E.Characteristic := Subgroup.characteristic_iff_map_eq.mpr fun ϕ ↦ by
    ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    refine ⟨by rintro ⟨y, hy, rfl⟩; change (ϕ y) ^ p = 1; rw [← map_pow, hy, map_one],
      fun hx ↦ ⟨ϕ.symm x, ?_, ϕ.apply_symm_apply x⟩⟩
    change (ϕ.symm x) ^ p = 1; rw [← map_pow, show x ^ p = 1 from hx, map_one]
  obtain ⟨x₀, hx₀⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hx₀E : x₀ ∈ E := by change x₀ ^ p = 1; rw [← hx₀, pow_orderOf_eq_one]
  have hx₀1 : x₀ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hx₀; exact hp.ne_one hx₀.symm
  have hEne : E ≠ ⊥ := fun hbot ↦ hx₀1 (Subgroup.mem_bot.mp (hbot ▸ hx₀E))
  let EG : Subgroup G := E.map N.subtype
  have hEGne : EG ≠ ⊥ :=
    fun hb ↦ hEne ((Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective).mp hb)
  have hEGN : EG = N :=
    (hNmin EG ConjAct.normal_of_characteristic_of_normal (Subgroup.map_subtype_le E)).resolve_left
      hEGne
  have hEtop : E = ⊤ := by
    have hc := congrArg (Subgroup.comap N.subtype) hEGN
    have htop : N.comap N.subtype = ⊤ := eq_top_iff.mpr fun x _ ↦ x.property
    rwa [Subgroup.comap_map_eq_self_of_injective N.subtype_injective, htop] at hc
  have hPN : IsPGroup p N := fun x ↦
    ⟨1, by rw [pow_one]; exact show x ∈ E from hEtop ▸ Subgroup.mem_top x⟩
  obtain ⟨k, hk⟩ := hPN.exists_card_eq
  have hk1 : 1 ≤ k := by by_contra! hk0; interval_cases k; rw [pow_zero] at hk; omega
  exact ⟨hcommN, p, k, hp, hk1, hk⟩

private lemma isCoatom_map_quotient_of_le {G : Type*} [Group G] {N M : Subgroup G} [N.Normal]
    (hM : IsCoatom M) (hNM : N ≤ M) : IsCoatom (M.map (QuotientGroup.mk' N)) := by
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hcomap : (M.map π).comap π = M := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left hNM]
  refine ⟨fun htop ↦ hM.1 ?_, fun U hU ↦ ?_⟩
  · rw [← hcomap, htop, Subgroup.comap_top]
  · have hlt : M < U.comap π := lt_of_le_of_ne (hcomap ▸ Subgroup.comap_mono hU.le)
      fun heq ↦ hU.ne <| by
        have hmap := congrArg (Subgroup.map π) heq
        rwa [Subgroup.map_comap_eq_self_of_surjective hπ U] at hmap
    rw [← Subgroup.map_comap_eq_self_of_surjective hπ U, hM.2 _ hlt,
      Subgroup.map_top_of_surjective π hπ]

/-- Every maximal proper subgroup `M` (`IsCoatom M`) of a finite solvable group `G` has prime-power
index `M.index = p ^ k` with `p.Prime` and `1 ≤ k`. -/
theorem IsCoatom.exists_prime_pow_index_of_isSolvable {G : Type*} [Group G] [Finite G]
    [_root_.Group.IsSolvable G] {M : Subgroup G} (hM : IsCoatom M) :
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ M.index = p ^ k := by
  suffices ∀ (c : ℕ) (K : Type _) [Group K] [Finite K] [_root_.Group.IsSolvable K],
      Nat.card K = c → ∀ {L : Subgroup K}, IsCoatom L →
        ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ L.index = p ^ k from
    this (Nat.card G) G rfl hM
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro K _ _ _ hc L hL
    have : Nontrivial K := ⟨⟨1, Classical.choose (Set.not_subset.mp fun hsub ↦
      hL.1 (top_unique hsub)), fun h1 ↦ (Classical.choose_spec (Set.not_subset.mp fun hsub ↦
      hL.1 (top_unique hsub))).2 (h1 ▸ L.one_mem)⟩⟩
    obtain ⟨N, hNnorm, hNne, hNmin⟩ := exists_minimal_normal_of_nontrivial (G := K)
    have : N.Normal := hNnorm
    obtain ⟨hcommN, p, k, hp, hk1, hcardN⟩ := minimal_normal_prime_pow_of_isSolvable hNne hNmin
    by_cases hNL : N ≤ L
    · let π := QuotientGroup.mk' N
      have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
      have hcomap : (L.map π).comap π = L := by
        rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left hNL]
      have hlt_c : Nat.card (K ⧸ N) < c := by
        rw [← hc, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
        exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hNne)
      have hidx : L.index = (L.map π).index := by
        simpa only [hcomap] using Subgroup.index_comap_of_surjective (L.map π) hπ
      rw [hidx]
      exact ih (Nat.card (K ⧸ N)) hlt_c (K ⧸ N) rfl (isCoatom_map_quotient_of_le hL hNL)
    · have hsup : N ⊔ L = ⊤ := hL.2 (N ⊔ L)
        (lt_of_le_of_ne le_sup_right fun heq ↦ hNL (le_sup_left.trans heq.symm.le))
      have hN_le_norm : N ≤ Subgroup.normalizer ((N ⊓ L : Subgroup K) : Set K) :=
        le_normalizer_of_le_comm inf_le_left
      have hL_le_norm : L ≤ Subgroup.normalizer ((N ⊓ L : Subgroup K) : Set K) := fun l hl ↦
        Subgroup.mem_normalizer_iff.mpr fun x ↦
          ⟨fun ⟨hxN, hxL⟩ ↦ ⟨hNnorm.conj_mem x hxN l, L.mul_mem (L.mul_mem hl hxL) (L.inv_mem hl)⟩,
            fun ⟨hxN, hxL⟩ ↦ by
              have hxN' := hNnorm.conj_mem _ hxN l⁻¹
              have hxL' := L.mul_mem (L.mul_mem (L.inv_mem hl) hxL) (inv_inv l ▸ hl)
              simpa [mul_assoc] using And.intro hxN' hxL'⟩
      have hinf_norm : (N ⊓ L).Normal := Subgroup.normalizer_eq_top_iff.mp
        (top_unique (hsup ▸ sup_le hN_le_norm hL_le_norm))
      have hinf_bot : N ⊓ L = ⊥ :=
        (hNmin (N ⊓ L) hinf_norm inf_le_left).resolve_right fun heq ↦ hNL (inf_eq_left.mp heq)
      have hcomp : N.IsComplement' L :=
        Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hinf_bot)
          (by rw [← Subgroup.normal_mul, hsup, Subgroup.coe_top])
      exact ⟨p, k, hp, hk1, hcomp.index_eq_card.trans hcardN⟩

private lemma isMulCommutative_of_le_sub {G : Type*} [Group G] {H M : Subgroup G} (hle : H ≤ M)
    [IsMulCommutative M] : IsMulCommutative H :=
  ⟨⟨fun a b ↦ Subtype.ext (show (a : G) * b = b * a from
    congrArg Subtype.val (mul_comm' (⟨a.val, hle a.property⟩ : M) ⟨b.val, hle b.property⟩))⟩⟩

private lemma index_biInf_eq_prod_of_prime_pow {G : Type*} [Group G] [Finite G]
    (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime) (N : ℕ → Subgroup G)
    (hN : ∀ q ∈ S, (N q).Normal) (e : ℕ → ℕ)
    (hidx : ∀ q ∈ S, (N q).index = q ^ e q) :
    (⨅ q ∈ S, N q).Normal ∧ (⨅ q ∈ S, N q).index = ∏ q ∈ S, q ^ e q := by
  have : Fintype G := Fintype.ofFinite G
  let K : Subgroup G := ⨅ q ∈ S, N q
  have hKnorm : K.Normal := Subgroup.normal_iInf_normal fun q ↦
    Subgroup.normal_iInf_normal fun hq ↦ hN q hq
  refine ⟨hKnorm, Nat.dvd_antisymm ?_ ?_⟩
  · have hN_inst : ∀ q : S, (N q.val).Normal := fun q ↦ hN q.val q.property
    let φ : G →* ∀ q : S, G ⧸ N q.val := MonoidHom.pi fun q : S ↦ QuotientGroup.mk' (N q.val)
    have hker : φ.ker = K := by
      ext g
      simp only [K, MonoidHom.mem_ker, funext_iff, Pi.one_apply, Subgroup.mem_iInf, Subtype.forall]
      exact forall₂_congr fun q hq ↦ QuotientGroup.eq_one_iff g
    have hdvd : Nat.card (G ⧸ φ.ker) ∣ Nat.card (∀ q : S, G ⧸ N q.val) :=
      Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective φ)
    have hcardL : Nat.card (G ⧸ φ.ker) = K.index := by
      rw [Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hker).toEquiv, K.index_eq_card]
    have hcardR : Nat.card (∀ q : S, G ⧸ N q.val) = ∏ q ∈ S, q ^ e q := by
      rw [Nat.card_pi, Finset.prod_coe_sort S fun q ↦ Nat.card (G ⧸ N q)]
      exact Finset.prod_congr rfl fun q hq ↦ (N q).index_eq_card.symm.trans (hidx q hq)
    rwa [hcardL, hcardR] at hdvd
  · refine finset_prod_dvd_of_coprime S (fun q ↦ q ^ e q) (fun q₁ hq₁ q₂ hq₂ hne ↦ ?_)
      fun q hq ↦ ?_
    · exact ((Nat.coprime_primes (hp q₁ hq₁) (hp q₂ hq₂)).mpr hne).pow _ _
    · rw [← hidx q hq]
      exact Subgroup.index_dvd_of_le (biInf_le N hq)

private lemma ti_and_centralizer_of_normalCore_eq_bot {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hM : IsCoatom M) [IsMulCommutative M] (hnot_comm : ¬ IsMulCommutative G)
    (hcore : M.normalCore = ⊥) :
    Subgroup.normalizer (M : Set G) = M ∧
      Subgroup.center G = ⊥ ∧
      (∀ x ∈ M, x ≠ 1 → Subgroup.centralizer ({x} : Set G) = M) ∧
      (∀ g : G, g ∉ M → M ⊓ (MulAut.conj g • M) = ⊥) := by
  have hnormM : Subgroup.normalizer (M : Set G) = M := by
    rcases eq_or_lt_of_le (Subgroup.le_normalizer (H := M)) with heq | hlt
    · exact heq.symm
    · exfalso
      have hMN : M.Normal := Subgroup.normalizer_eq_top_iff.mp (hM.2 _ hlt)
      have hMeq : M = ⊥ := le_bot_iff.mp (hcore ▸ Subgroup.normal_le_normalCore.mpr le_rfl)
      subst hMeq
      have hcyc : IsCyclic G := by
        by_cases hsub : Subsingleton G
        · exact isCyclic_of_subsingleton
        · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
          obtain ⟨x, hx1⟩ := exists_ne (1 : G)
          exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hM.2 _ (lt_of_le_of_ne bot_le
            fun heq ↦ hx1 (Subgroup.mem_bot.mp (heq ▸ Subgroup.mem_zpowers x)))⟩
      exact hnot_comm inferInstance
  have hcentG : Subgroup.center G = ⊥ := by
    by_cases hle : Subgroup.center G ≤ M
    · exact le_bot_iff.mp (hcore ▸ Subgroup.normal_le_normalCore.mpr hle)
    · exfalso
      have hsup : Subgroup.center G ⊔ M = ⊤ := hM.2 (Subgroup.center G ⊔ M)
        (lt_of_le_of_ne le_sup_right fun heq ↦ hle (le_sup_left.trans heq.symm.le))
      have hCM : Subgroup.centralizer (M : Set G) = ⊤ := top_unique <| hsup ▸ sup_le
        (fun z hz m _ ↦ Subgroup.mem_center_iff.mp hz m)
        (fun m₁ hm₁ m₂ hm₂ ↦ congrArg Subtype.val (mul_comm' (⟨m₂, hm₂⟩ : M) ⟨m₁, hm₁⟩))
      have hMZ : M ≤ Subgroup.center G := fun m hm ↦ Subgroup.mem_center_iff.mpr fun g ↦
        (Subgroup.mem_centralizer_iff.mp (hCM ▸ Subgroup.mem_top g) m hm).symm
      have hZtop : Subgroup.center G = ⊤ := top_unique (hsup ▸ sup_le le_rfl hMZ)
      exact hnot_comm ⟨⟨fun a b ↦ Subgroup.mem_center_iff.mp (hZtop ▸ Subgroup.mem_top b) a⟩⟩
  have hcent_x : ∀ x ∈ M, x ≠ 1 → Subgroup.centralizer ({x} : Set G) = M := fun x hxM hx1 ↦ by
    have hle : M ≤ Subgroup.centralizer ({x} : Set G) := fun m hm ↦
      Subgroup.mem_centralizer_singleton_iff.mpr
        (show m * x = x * m from congrArg Subtype.val (mul_comm' (⟨m, hm⟩ : M) ⟨x, hxM⟩))
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq.symm
    · exfalso
      have htop := hM.2 _ hlt
      have hxZ : x ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦
        Subgroup.mem_centralizer_singleton_iff.mp
          (show g ∈ Subgroup.centralizer ({x} : Set G) from htop ▸ Subgroup.mem_top g)
      exact hx1 (Subgroup.mem_bot.mp (hcentG ▸ hxZ))
  refine ⟨hnormM, hcentG, hcent_x, fun g hg ↦ eq_bot_iff.mpr fun y ⟨hyM, hyM'⟩ ↦ ?_⟩
  by_contra hy1
  have hy_ne1 : y ≠ 1 := fun h1 ↦ hy1 (Subgroup.mem_bot.mpr h1)
  have hM'_ne : M ≠ MulAut.conj g • M := fun heq ↦ hg <| by
    rw [← hnormM]; exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr heq.symm
  have hsup : M ⊔ MulAut.conj g • M = ⊤ := hM.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦ hM'_ne
    (Subgroup.eq_of_le_of_card_ge (le_sup_right.trans heq.symm.le)
      (Subgroup.card_map_of_injective (MulAut.conj g).injective).ge).symm)
  have hM'_le_C : MulAut.conj g • M ≤ Subgroup.centralizer ({y} : Set G) := by
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨m₀, hm₀, hm₀_eq⟩ := hyM'
    rw [Subgroup.mem_centralizer_singleton_iff]
    change (g * m * g⁻¹) * y = y * (g * m * g⁻¹)
    have hy_eq : g * m₀ * g⁻¹ = y := hm₀_eq
    rw [← hy_eq]
    have hcomm0 : m * m₀ = m₀ * m := congrArg Subtype.val (mul_comm' (⟨m, hm⟩ : M) ⟨m₀, hm₀⟩)
    calc
      (g * m * g⁻¹) * (g * m₀ * g⁻¹) = g * (m * m₀) * g⁻¹ := by group
      _ = g * (m₀ * m) * g⁻¹ := by rw [hcomm0]
      _ = (g * m₀ * g⁻¹) * (g * m * g⁻¹) := by group
  have hCtop : Subgroup.centralizer ({y} : Set G) = ⊤ :=
    top_unique (hsup ▸ sup_le (hcent_x y hyM hy_ne1).ge hM'_le_C)
  exact hM.1 (hcent_x y hyM hy_ne1 ▸ hCtop)

private lemma exists_normal_complement_of_normalCore_eq_bot {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hM : IsCoatom M) [IsMulCommutative M] (hnot_comm : ¬ IsMulCommutative G)
    (hcore : M.normalCore = ⊥) :
    ∃ R : Subgroup G, R.Normal ∧ R.IsComplement' M := by
  classical
  obtain ⟨_, _, _, hTI⟩ := ti_and_centralizer_of_normalCore_eq_bot hM hnot_comm hcore
  have hex_comp : ∀ p ∈ (Nat.card M).primeFactors, ∃ Np : Subgroup G,
      Np.Normal ∧ Np.index = p ^ (Nat.card M).factorization p ∧ ¬ p ∣ Nat.card Np := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hdvd : p ∣ Nat.card M := Nat.dvd_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    let P₀ : Sylow p M := Classical.arbitrary (Sylow p M)
    let Q₀ : Subgroup G := (P₀ : Subgroup M).map M.subtype
    let n := (Nat.card M).factorization p
    have hn_pos : 0 < n := hp.factorization_pos_of_dvd Nat.card_pos.ne' hdvd
    have hcardQ₀ : Nat.card Q₀ = p ^ n :=
      (Subgroup.card_map_of_injective M.subtype_injective).trans P₀.card_eq_multiplicity
    have hQ₀_ne_bot : Q₀ ≠ ⊥ := fun hb ↦ by
      rw [hb, Subgroup.card_bot] at hcardQ₀
      exact (ne_of_gt (one_lt_pow₀ hp.one_lt hn_pos.ne')) hcardQ₀.symm
    have hPQ₀ : IsPGroup p Q₀ := P₀.isPGroup.map M.subtype
    have hM_le_normQ₀ : M ≤ Subgroup.normalizer (Q₀ : Set G) :=
      le_normalizer_of_le_comm (Subgroup.map_subtype_le _)
    have hnot_pn1 : ¬ p ^ (n + 1) ∣ Nat.card G := fun hdvdG ↦ by
      have hdvdN := Sylow.prime_pow_dvd_card_normalizer hdvdG hcardQ₀
      rcases eq_or_lt_of_le hM_le_normQ₀ with heq | hlt
      · rw [← heq] at hdvdN
        have hle_fac := hp.pow_dvd_iff_le_factorization Nat.card_pos.ne' |>.mp hdvdN
        omega
      · have hQ₀_norm : Q₀.Normal := Subgroup.normalizer_eq_top_iff.mp (hM.2 _ hlt)
        exact hQ₀_ne_bot
          (le_bot_iff.mp (hcore ▸ Subgroup.normal_le_normalCore.mpr (Subgroup.map_subtype_le _)))
    have hnot_dvd_idx : ¬ p ∣ Q₀.index := fun ⟨t, ht⟩ ↦
      hnot_pn1 ⟨t, by rw [← Q₀.card_mul_index, hcardQ₀, ht, pow_succ, mul_assoc]⟩
    let P : Sylow p G := hPQ₀.toSylow hnot_dvd_idx
    have hP_coe : (P : Subgroup G) = Q₀ := rfl
    have hNP_le_M : Subgroup.normalizer ((P : Subgroup G) : Set G) ≤ M := fun g hg ↦ by
      by_contra hgM
      obtain ⟨⟨y, hyQ⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hQ₀_ne_bot
      have hyM : y ∈ M := Subgroup.map_subtype_le _ hyQ
      have hconjP : g * y * g⁻¹ ∈ (P : Subgroup G) :=
        (Subgroup.mem_normalizer_iff.mp hg y).mp (hP_coe ▸ hyQ)
      have hmem_inf : g * y * g⁻¹ ∈ M ⊓ (MulAut.conj g • M) :=
        ⟨Subgroup.map_subtype_le _ (hP_coe ▸ hconjP), y, hyM, rfl⟩
      have h1 : g * y * g⁻¹ = 1 := Subgroup.mem_bot.mp ((hTI g hgM) ▸ hmem_inf)
      exact hy1 (Subtype.ext (conj_eq_one_iff.mp h1))
    have hNP_cent :
        Subgroup.normalizer ((P : Subgroup G) : Set G) ≤
          Subgroup.centralizer ((P : Subgroup G) : Set G) := fun g hg y hy ↦
      congrArg Subtype.val
        (mul_comm' (⟨y, Subgroup.map_subtype_le _ (hP_coe ▸ hy)⟩ : M) ⟨g, hNP_le_M hg⟩)
    let Np : Subgroup G := (MonoidHom.transferSylow P hNP_cent).ker
    have hcompP : Np.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP_cent
    refine ⟨Np, inferInstance, ?_, MonoidHom.not_dvd_card_ker_transferSylow P hNP_cent⟩
    have hmul1 := hcompP.card_mul_card
    rw [hP_coe, hcardQ₀] at hmul1
    exact Nat.mul_left_cancel Nat.card_pos (Np.card_mul_index.trans hmul1.symm)
  let N : ℕ → Subgroup G := fun p ↦
    if hp_mem : p ∈ (Nat.card M).primeFactors then (hex_comp p hp_mem).choose else ⊤
  have hN_spec : ∀ p (_hp_mem : p ∈ (Nat.card M).primeFactors),
      (N p).Normal ∧ (N p).index = p ^ (Nat.card M).factorization p ∧ ¬ p ∣ Nat.card (N p) := by
    intro p _hp_mem; dsimp only [N]; split_ifs; exact (hex_comp p _hp_mem).choose_spec
  let R : Subgroup G := ⨅ p ∈ (Nat.card M).primeFactors, N p
  obtain ⟨hRnorm, hRidx⟩ := index_biInf_eq_prod_of_prime_pow (Nat.card M).primeFactors
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) N (fun p hp ↦ (hN_spec p hp).1)
    (fun p ↦ (Nat.card M).factorization p) (fun p hp ↦ (hN_spec p hp).2.1)
  have hRidx_eq : R.index = Nat.card M :=
    hRidx.trans (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne').symm
  have hcop : (Nat.card R).Coprime (Nat.card M) :=
    Nat.coprime_of_dvd' fun p hp hdvdR hdvdM ↦
      ((hN_spec p (Nat.mem_primeFactors.mpr ⟨hp, hdvdM, Nat.card_pos.ne'⟩)).2.2
        (hdvdR.trans (Subgroup.card_dvd_of_le
          (biInf_le N (Nat.mem_primeFactors.mpr ⟨hp, hdvdM, Nat.card_pos.ne'⟩))))).elim
  exact ⟨R, hRnorm, Subgroup.isComplement'_of_coprime (hRidx_eq ▸ R.card_mul_index) hcop⟩

private lemma aut_smul_sylow {R : Type*} [Group R] (α : MulAut R) (r : R) {q : ℕ}
    (Q : Sylow q R) : α • (r • Q) = (α r) • (α • Q) := by
  have hconj : α * MulAut.conj r = MulAut.conj (α r) * α := by
    ext x; simp [MulAut.mul_apply, MulAut.conj_apply]
  rw [Sylow.smul_def, ← mul_smul, hconj, mul_smul, ← Sylow.smul_def]

private lemma exists_unique_fixed_sylow_of_fpf_aut {R : Type*} [Group R] [Finite R]
    (α : MulAut R) (hfpf : ∀ r : R, α r = r → r = 1) (q : ℕ) [Fact q.Prime] :
    ∃! Q : Sylow q R, α • Q = Q := by
  have hdisp_inj : Function.Injective (fun r : R ↦ r⁻¹ * α r) := fun r₁ r₂ hv ↦ by
    dsimp only at hv
    have hfix : α (r₂ * r₁⁻¹) = r₂ * r₁⁻¹ := by
      rw [map_mul, map_inv]
      calc
        α r₂ * (α r₁)⁻¹ = r₂ * (r₂⁻¹ * α r₂) * (α r₁)⁻¹ := by group
        _ = r₂ * (r₁⁻¹ * α r₁) * (α r₁)⁻¹ := by rw [hv]
        _ = r₂ * r₁⁻¹ := by group
    exact (mul_inv_eq_one.mp (hfpf _ hfix)).symm
  have hdisp_bij : Function.Bijective (fun r : R ↦ r⁻¹ * α r) :=
    Finite.injective_iff_bijective.mp hdisp_inj
  let Q₀ : Sylow q R := Classical.arbitrary (Sylow q R)
  obtain ⟨r, hr⟩ := MulAction.exists_smul_eq R Q₀ (α • Q₀)
  obtain ⟨s, hs⟩ := hdisp_bij.2 r⁻¹
  dsimp only at hs
  have hs_eq : α s * r = s := by
    calc
      α s * r = s * (s⁻¹ * α s) * r := by group
      _ = s * r⁻¹ * r := by rw [hs]
      _ = s := by group
  let Q : Sylow q R := s • Q₀
  have hQ_inv : α • Q = Q := by
    change α • (s • Q₀) = s • Q₀
    rw [aut_smul_sylow, ← hr, ← mul_smul, hs_eq]
  refine ⟨Q, hQ_inv, fun Q₁ hQ₁ ↦ ?_⟩
  obtain ⟨t, rfl⟩ := MulAction.exists_smul_eq R Q Q₁
  let NQ : Subgroup R := Subgroup.normalizer ((Q : Subgroup R) : Set R)
  have hα_mem_NQ : ∀ n ∈ NQ, α n ∈ NQ := fun n hn ↦ by
    have hn' : n • Q = Q := Sylow.smul_eq_iff_mem_normalizer.mpr hn
    refine Sylow.smul_eq_iff_mem_normalizer.mp ?_
    rw [← hQ_inv, ← aut_smul_sylow, hn']
  have hNQ_bij : Function.Bijective
      (fun n : NQ ↦ (⟨(n : R)⁻¹ * α n, NQ.mul_mem (NQ.inv_mem n.property)
          (hα_mem_NQ n n.property)⟩ : NQ)) :=
    Finite.injective_iff_bijective.mp fun n₁ n₂ heq ↦
      Subtype.ext (hdisp_inj (congrArg Subtype.val heq))
  have ht_mem : t⁻¹ * α t ∈ NQ := by
    refine Sylow.smul_eq_iff_mem_normalizer.mp ?_
    rw [mul_smul, inv_smul_eq_iff]
    calc
      (α t) • Q = (α t) • (α • Q) := by rw [hQ_inv]
      _ = α • (t • Q) := (aut_smul_sylow α t Q).symm
      _ = t • Q := hQ₁
  obtain ⟨n, hn⟩ := hNQ_bij.2 ⟨t⁻¹ * α t, ht_mem⟩
  have hnt : (n : R) = t := hdisp_inj (congrArg Subtype.val hn)
  exact Sylow.smul_eq_iff_mem_normalizer.mpr (hnt ▸ n.property)

/-- **Herstein's Solvability Theorem**: every finite group `G` possessing an abelian maximal proper
subgroup `M` (`IsCoatom M`, `[IsMulCommutative M]`) is solvable. -/
theorem Group.isSolvable_of_isCoatom_isMulCommutative {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hM : IsCoatom M) [IsMulCommutative M] : _root_.Group.IsSolvable G := by
  suffices ∀ (c : ℕ) (K : Type _) [Group K] [Finite K], Nat.card K = c →
      ∀ {L : Subgroup K}, IsCoatom L → [IsMulCommutative L] → _root_.Group.IsSolvable K from
    this (Nat.card G) G rfl hM
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro K _ _ hc L hL _
    by_cases hcommK : IsMulCommutative K
    · exact @isSolvable_of_mulComm K _ hcommK
    by_cases hcore_bot : L.normalCore = ⊥
    · obtain ⟨_, _, hcent_x, _⟩ := ti_and_centralizer_of_normalCore_eq_bot hL hcommK hcore_bot
      obtain ⟨R, hRnorm, hcompRM⟩ :=
        exists_normal_complement_of_normalCore_eq_bot hL hcommK hcore_bot
      have : R.Normal := hRnorm
      have hL_ne_bot : L ≠ ⊥ := fun hbot ↦ by
        subst hbot
        have hcyc : IsCyclic K := by
          by_cases hsub : Subsingleton K
          · exact isCyclic_of_subsingleton
          · have : Nontrivial K := not_subsingleton_iff_nontrivial.mp hsub
            obtain ⟨x, hx1⟩ := exists_ne (1 : K)
            exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hL.2 _
              (lt_of_le_of_ne bot_le fun heq ↦
                hx1 (Subgroup.mem_bot.mp (heq ▸ Subgroup.mem_zpowers x)))⟩
        exact hcommK inferInstance
      obtain ⟨⟨x, hxL⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hL_ne_bot
      have hx_ne1 : x ≠ 1 := fun h1 ↦ hx1 (Subtype.ext h1)
      let α : MulAut R := MulAut.conjNormal x
      have hfpf : ∀ r : R, α r = r → r = 1 := fun r hr ↦ by
        have hrC : (r : K) ∈ Subgroup.centralizer ({x} : Set K) :=
          Subgroup.mem_centralizer_singleton_iff.mpr <| by
            have hv : x * (r : K) * x⁻¹ = (r : K) := congrArg Subtype.val hr
            calc
              (r : K) * x = (x * (r : K) * x⁻¹) * x := by rw [hv]
              _ = x * (r : K) := by group
        exact Subtype.ext (Subgroup.disjoint_def.mp hcompRM.disjoint r.property
          ((hcent_x x hxL hx_ne1) ▸ hrC))
      have hR_gt1 : 1 < Nat.card R := by
        rw [← hcompRM.index_eq_card]
        have hp := L.index_pos; have hne1 := mt Subgroup.index_eq_one.mp hL.1; omega
      obtain ⟨q, hq, hdvdR⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card R ≠ 1)
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨Q, hQ_inv, hQ_uniq⟩ := exists_unique_fixed_sylow_of_fpf_aut α hfpf q
      let QK : Subgroup K := (Q : Subgroup R).map R.subtype
      have hL_normQ : L ≤ Subgroup.normalizer (QK : Set K) := by
        intro m hm
        let β : MulAut R := MulAut.conjNormal m
        have hαβ : α * β = β * α := by
          ext r
          change x * (m * (r : K) * m⁻¹) * x⁻¹ = m * (x * (r : K) * x⁻¹) * m⁻¹
          have hxm : x * m = m * x := congrArg Subtype.val (mul_comm' (⟨x, hxL⟩ : L) ⟨m, hm⟩)
          calc
            x * (m * (r : K) * m⁻¹) * x⁻¹ = (x * m) * (r : K) * (x * m)⁻¹ := by group
            _ = (m * x) * (r : K) * (m * x)⁻¹ := by rw [hxm]
            _ = m * (x * (r : K) * x⁻¹) * m⁻¹ := by group
        have hβQ_eq : β • Q = Q :=
          hQ_uniq (β • Q) (by dsimp only; rw [← mul_smul, hαβ, mul_smul, hQ_inv])
        have hβ_sub : β • (Q : Subgroup R) = (Q : Subgroup R) := congrArg Sylow.toSubgroup hβQ_eq
        refine Subgroup.mem_normalizer_iff.mpr fun z ↦ ⟨?_, ?_⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨β u, hβ_sub ▸ Subgroup.smul_mem_pointwise_smul u β (Q : Subgroup R) hu, rfl⟩
        · rintro ⟨u, hu, hu_eq⟩
          have h1 : β⁻¹ • (Q : Subgroup R) = (Q : Subgroup R) := inv_smul_eq_iff.mpr hβ_sub.symm
          refine ⟨β⁻¹ u, h1 ▸ Subgroup.smul_mem_pointwise_smul u β⁻¹ (Q : Subgroup R) hu, ?_⟩
          have hinv_val : ((β⁻¹ u : R) : K) = m⁻¹ * (u : K) * m := MulAut.conjNormal_inv_apply m u
          change ((β⁻¹ u : R) : K) = z
          rw [hinv_val, show (u : K) = m * z * m⁻¹ from hu_eq]
          group
      have hcardQK : Nat.card QK = q ^ (Nat.card R).factorization q :=
        (Subgroup.card_map_of_injective R.subtype_injective).trans Q.card_eq_multiplicity
      have hQK_ne_bot : QK ≠ ⊥ := fun hb ↦ by
        rw [hb, Subgroup.card_bot] at hcardQK
        have hpos : 0 < (Nat.card R).factorization q :=
          hq.factorization_pos_of_dvd Nat.card_pos.ne' hdvdR
        exact (ne_of_gt (one_lt_pow₀ hq.one_lt hpos.ne')) hcardQK.symm
      have hQK_not_le_L : ¬ QK ≤ L := fun hle ↦ hQK_ne_bot <| eq_bot_iff.mpr fun z hz ↦
        Subgroup.mem_bot.mpr (Subgroup.disjoint_def.mp hcompRM.disjoint
          (Subgroup.map_subtype_le _ hz) (hle hz))
      have hsup_top : QK ⊔ L = ⊤ := hL.2 _ (lt_of_le_of_ne le_sup_right
        fun heq ↦ hQK_not_le_L (le_sup_left.trans heq.symm.le))
      have hrange : (SemidirectProduct.monoidHomSubgroup hL_normQ).range = ⊤ :=
        (SemidirectProduct.range_monoidHomSubgroup hL_normQ).trans hsup_top
      have hmul_univ : (QK : Set K) * (L : Set K) = Set.univ := by
        ext g
        simp only [Set.mem_univ, iff_true]
        obtain ⟨x₀, rfl⟩ := MonoidHom.range_eq_top.mp hrange g
        exact Set.mem_mul.mpr ⟨x₀.left, x₀.left.property, x₀.right, x₀.right.property, rfl⟩
      have hdisj_QKL : Disjoint QK L := disjoint_iff.mpr <| eq_bot_iff.mpr fun z ⟨hzQ, hzL⟩ ↦
        Subgroup.mem_bot.mpr (Subgroup.disjoint_def.mp hcompRM.disjoint
          (Subgroup.map_subtype_le _ hzQ) hzL)
      have hcompQKL : QK.IsComplement' L :=
        Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj_QKL hmul_univ
      have hcard_eq : Nat.card (Q : Subgroup R) = Nat.card R := by
        have h1 := hcompQKL.card_mul_card
        rw [Subgroup.card_map_of_injective R.subtype_injective] at h1
        exact Nat.mul_right_cancel Nat.card_pos (h1.trans hcompRM.card_mul_card.symm)
      have hQ_top : (Q : Subgroup R) = ⊤ := Subgroup.eq_top_of_card_eq _ hcard_eq
      have hPR : IsPGroup q R :=
        Q.isPGroup.of_equiv (Subgroup.topEquiv (G := R) |>.symm.trans
          (MulEquiv.subgroupCongr hQ_top.symm)).symm
      have hNilR : _root_.Group.IsNilpotent R := hPR.isNilpotent
      have : _root_.Group.IsSolvable R := @_root_.Group.IsNilpotent.to_isSolvable R _ hNilR
      have : _root_.Group.IsSolvable L := isSolvable_of_mulComm
      have hcompMR : L.IsComplement' R := Subgroup.isComplement'_of_card_mul_and_disjoint
        (mul_comm (Nat.card L) (Nat.card R) ▸ hcompRM.card_mul_card) hcompRM.disjoint.symm
      have : _root_.Group.IsSolvable (K ⧸ R) :=
        _root_.Group.isSolvable_of_surjective (f := hcompMR.QuotientMulEquiv.symm.toMonoidHom)
          hcompMR.QuotientMulEquiv.symm.surjective
      exact _root_.Group.isSolvable_of_subgroup_quotient R
    · let N : Subgroup K := L.normalCore
      have hNL : N ≤ L := Subgroup.normalCore_le L
      have : IsMulCommutative N := isMulCommutative_of_le_sub hNL
      have : _root_.Group.IsSolvable N := isSolvable_of_mulComm
      by_cases hN_eq_L : N = L
      · have : L.Normal := hN_eq_L ▸ inferInstance
        have : _root_.Group.IsSolvable L := isSolvable_of_mulComm
        let π := QuotientGroup.mk' L
        have hπ : Function.Surjective π := QuotientGroup.mk'_surjective L
        obtain ⟨g, _, hgL⟩ := Set.not_subset.mp fun hsub ↦ hL.1 (top_unique hsub)
        have hlt : L < (Subgroup.zpowers (π g)).comap π :=
          lt_of_le_of_ne ((QuotientGroup.ker_mk' L).symm.le.trans (Subgroup.comap_mono bot_le))
            fun heq ↦ hgL (heq ▸ Subgroup.mem_zpowers (π g))
        have hzpow_top : Subgroup.zpowers (π g) = ⊤ := by
          rw [← Subgroup.map_comap_eq_self_of_surjective hπ (Subgroup.zpowers (π g)),
            hL.2 _ hlt, Subgroup.map_top_of_surjective π hπ]
        have : IsCyclic (K ⧸ L) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨π g, hzpow_top⟩
        have : _root_.Group.IsSolvable (K ⧸ L) := isSolvable_of_mulComm
        exact _root_.Group.isSolvable_of_subgroup_quotient L
      · let π := QuotientGroup.mk' N
        have hlt_c : Nat.card (K ⧸ N) < c := by
          rw [← hc, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
          exact lt_mul_of_one_lt_right Nat.card_pos
            ((Subgroup.one_lt_card_iff_ne_bot N).mpr hcore_bot)
        have hCoatom_map : IsCoatom (L.map π) := isCoatom_map_quotient_of_le hL hNL
        have : IsMulCommutative ↥(L.map π) := ⟨⟨fun a b ↦ by
          obtain ⟨x, hx, hxa⟩ := a.property
          obtain ⟨y, hy, hyb⟩ := b.property
          apply Subtype.ext
          change a.val * b.val = b.val * a.val
          rw [← hxa, ← hyb, ← map_mul, ← map_mul]
          exact congrArg π (congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : L) ⟨y, hy⟩))⟩⟩
        have : _root_.Group.IsSolvable (K ⧸ N) :=
          ih (Nat.card (K ⧸ N)) hlt_c (K ⧸ N) rfl hCoatom_map
        exact _root_.Group.isSolvable_of_subgroup_quotient N

/-- Every abelian maximal proper subgroup `M` (`IsCoatom M`, `[IsMulCommutative M]`) of a finite
group `G` has prime-power index `M.index = p ^ k` (`p.Prime`, `1 ≤ k`). -/
theorem IsCoatom.exists_prime_pow_index_of_isMulCommutative {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hM : IsCoatom M) [IsMulCommutative M] :
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ M.index = p ^ k := by
  have : _root_.Group.IsSolvable G := Group.isSolvable_of_isCoatom_isMulCommutative hM
  exact IsCoatom.exists_prime_pow_index_of_isSolvable hM

end HersteinSolvable

end PaperLib

/-! ### 3. Coprime Hall Subgroups and Pylaev--Kuzennyĭ Semidirect Splitting -/

namespace PaperLib.Subgroup

section CoprimeHallAndSplitting

variable {G : Type*} [Group G]

/-- For `p : ℕ` and a commutative subgroup `M ≤ G`, `coprimeHallSubgroup p M` is the subgroup of
`G` consisting of all elements of `M` whose order is coprime to `p`. -/
@[expose]
def coprimeHallSubgroup (p : ℕ) (M : Subgroup G) [IsMulCommutative M] : Subgroup G where
  carrier := {x : G | x ∈ M ∧ (orderOf x).Coprime p}
  one_mem' := ⟨M.one_mem, by rw [orderOf_one]; exact Nat.coprime_one_left p⟩
  inv_mem' {x} hx := ⟨M.inv_mem hx.1, by rw [orderOf_inv]; exact hx.2⟩
  mul_mem' {x y} hx hy := ⟨M.mul_mem hx.1 hy.1, by
    by_cases hp1 : p = 1
    · subst hp1; exact Nat.coprime_one_right _
    · have hcomm : Commute x y :=
        congrArg Subtype.val (mul_comm' (⟨x, hx.1⟩ : M) ⟨y, hy.1⟩)
      have hpow1 : (x * y) ^ (orderOf x * orderOf y) = 1 := by
        rw [hcomm.mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
          mul_comm (orderOf x), pow_mul, pow_orderOf_eq_one, one_pow]
      exact (hx.2.mul_left hy.2).coprime_dvd_left (orderOf_dvd_of_pow_eq_one hpow1)⟩

theorem coprimeHallSubgroup_def (p : ℕ) (M : Subgroup G) [IsMulCommutative M] :
    (coprimeHallSubgroup p M : Set G) = {x : G | x ∈ M ∧ (orderOf x).Coprime p} := rfl

@[simp, grind =]
theorem mem_coprimeHallSubgroup_iff {p : ℕ} {M : Subgroup G} [IsMulCommutative M] {x : G} :
    x ∈ coprimeHallSubgroup p M ↔ x ∈ M ∧ (orderOf x).Coprime p := Iff.rfl

/-- `coprimeHallSubgroup p M` is contained in `M`. -/
theorem coprimeHallSubgroup_le (p : ℕ) (M : Subgroup G) [IsMulCommutative M] :
    coprimeHallSubgroup p M ≤ M := fun _ h ↦ h.1

/-- Every subgroup of a cyclic subgroup `M`—in particular `coprimeHallSubgroup p M`—is cyclic. -/
instance instIsCyclicCoprimeHallSubgroup (p : ℕ) (M : Subgroup G) [IsCyclic M] :
    IsCyclic ↥(coprimeHallSubgroup p M) :=
  Subgroup.isCyclic_of_le (coprimeHallSubgroup_le p M)

/-- Cyclicity of `coprimeHallSubgroup p M` when `M` is cyclic. -/
theorem isCyclic_coprimeHallSubgroup (p : ℕ) (M : Subgroup G) [IsCyclic M] :
    IsCyclic ↥(coprimeHallSubgroup p M) := inferInstance

/-- When `M` is finite and commutative and `p` is prime, `coprimeHallSubgroup p M` has cardinality
coprime to `p`. -/
theorem coprime_card_coprimeHallSubgroup {p : ℕ} (hp : p.Prime) (M : Subgroup G) [Finite M]
    [IsMulCommutative M] :
    (Nat.card ↥(coprimeHallSubgroup p M)).Coprime p := by
  have : Finite ↥(coprimeHallSubgroup p M) :=
    Finite.of_injective (Subgroup.inclusion (coprimeHallSubgroup_le p M))
      (Subgroup.inclusion_injective _)
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hord : orderOf (a : G) = p :=
    (orderOf_injective (coprimeHallSubgroup p M).subtype
      (coprimeHallSubgroup p M).subtype_injective a).trans ha
  have hcop : p.Coprime p := by have h2 := a.property.2; rwa [hord] at h2
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, dvd_rfl, dvd_rfl⟩ hcop

/-- In a finite commutative subgroup `M`, `coprimeHallSubgroup p M` agrees with the image of the
`{p}ᶜ`-core `Subgroup.piCore ({p}ᶜ) M`. -/
theorem coprimeHallSubgroup_eq_map_piCore {p : ℕ} (hp : p.Prime) (M : Subgroup G) [Finite M]
    [IsMulCommutative M] :
    coprimeHallSubgroup p M = (Subgroup.piCore ({p}ᶜ) M).map M.subtype := by
  refine le_antisymm ?_ ?_
  · let A₀ : Subgroup M := (coprimeHallSubgroup p M).subgroupOf M
    have : A₀.Normal := Subgroup.normal_of_isMulCommutative _
    have hπ : IsPiGroup ({p}ᶜ) A₀ := fun a ↦ ⟨isOfFinOrder_of_finite a, fun q hq hdvd ↦ by
      change q ≠ p
      rintro rfl
      have hord : orderOf (a.val : G) = orderOf a := by
        have h1 := orderOf_injective A₀.subtype A₀.subtype_injective a
        have h2 := orderOf_injective M.subtype M.subtype_injective a.val
        exact h2.trans h1
      have hcop : (orderOf (a.val : G)).Coprime q := a.property.2
      rw [hord] at hcop
      exact hq.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl))⟩
    have hle : A₀ ≤ Subgroup.piCore ({p}ᶜ) M := Subgroup.le_piCore_of_isPiGroup hπ
    exact fun x hx ↦ ⟨⟨x, hx.1⟩, hle hx, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    refine ⟨m.property, ?_⟩
    have hπ : IsPiGroup ({p}ᶜ) ↥(Subgroup.piCore ({p}ᶜ) M) := Subgroup.isPiGroup_piCore ({p}ᶜ) M
    have hordM : orderOf (m : G) = orderOf (⟨m, hm⟩ : ↥(Subgroup.piCore ({p}ᶜ) M)) := by
      have h1 := orderOf_injective (Subgroup.piCore ({p}ᶜ) M).subtype
        (Subgroup.piCore ({p}ᶜ) M).subtype_injective ⟨m, hm⟩
      have h2 := orderOf_injective M.subtype M.subtype_injective m
      exact h2.trans h1
    change (orderOf (m : G)).Coprime p
    rw [hordM, Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun hdvd ↦ (hπ.mem_of_prime_dvd_orderOf hp hdvd) rfl

private lemma exists_relIndex_coprimeHallSubgroup_eq_pow {p : ℕ} (hp : p.Prime) (M : Subgroup G)
    [Finite M] [IsMulCommutative M] :
    ∃ r : ℕ, ((coprimeHallSubgroup p M).subgroupOf M).index = p ^ r := by
  let A₀ : Subgroup M := (coprimeHallSubgroup p M).subgroupOf M
  have : A₀.Normal := Subgroup.normal_of_isMulCommutative _
  have : Fact p.Prime := ⟨hp⟩
  have hPQ : IsPGroup p (M ⧸ A₀) := by
    rw [← isPiGroup_singleton_iff_isPGroup, isPiGroup_iff_prime_dvd_card]
    intro q hq hdvd
    rw [Set.mem_singleton_iff]
    by_contra hqp
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' q hdvd
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective A₀ u
    let d := orderOf m
    have hd_pos : 0 < d := orderOf_pos m
    let e := d.factorization p
    let m' : M := m ^ (p ^ e)
    have hord_m' : orderOf (m' : G) = d / p ^ e :=
      (orderOf_injective M.subtype M.subtype_injective m').trans
        (by rw [orderOf_pow' m (pow_ne_zero e hp.ne_zero), Nat.gcd_eq_right (Nat.ordProj_dvd d p)])
    have hcop_m' : (orderOf (m' : G)).Coprime p := by
      rw [hord_m', Nat.coprime_comm, hp.coprime_iff_not_dvd]
      exact Nat.not_dvd_ordCompl hp hd_pos.ne'
    have hm'_A₀ : m' ∈ A₀ := ⟨m'.property, hcop_m'⟩
    have hpow_one : (QuotientGroup.mk' A₀ m) ^ (p ^ e) = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff m').mpr hm'_A₀
    have hdvd_pe : q ∣ p ^ e := hu ▸ orderOf_dvd_of_pow_eq_one hpow_one
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd_pe))
  obtain ⟨r, hr⟩ := hPQ.exists_card_eq
  exact ⟨r, A₀.index_eq_card.trans hr⟩

/-- If `M` is a commutative subgroup of a finite group `G` with `M.index = p ^ m` (`p` prime), then
`(coprimeHallSubgroup p M).index = p ^ k` for some `k : ℕ`. -/
theorem exists_index_coprimeHallSubgroup_eq_pow [Finite G] {p m : ℕ} (hp : p.Prime)
    (M : Subgroup G) [IsMulCommutative M] (hidx : M.index = p ^ m) :
    ∃ k : ℕ, (coprimeHallSubgroup p M).index = p ^ k := by
  obtain ⟨r, hr⟩ := exists_relIndex_coprimeHallSubgroup_eq_pow hp M
  refine ⟨r + m, ?_⟩
  rw [← Subgroup.relIndex_mul_index (coprimeHallSubgroup_le p M), Subgroup.relIndex, hr, hidx,
    ← pow_add]

/-- When `G` is finite, `M ≤ G` is commutative, and `M.index = p ^ m` (`p` prime),
`coprimeHallSubgroup p M` is a Hall `{p}ᶜ$-subgroup of `G`. -/
theorem isHallPiSubgroup_coprimeHallSubgroup [Finite G] {p m : ℕ} (hp : p.Prime)
    (M : Subgroup G) [IsMulCommutative M] (hidx : M.index = p ^ m) :
    (coprimeHallSubgroup p M).IsHallPiSubgroup ({p}ᶜ) := by
  obtain ⟨k, hk⟩ := exists_index_coprimeHallSubgroup_eq_pow hp M hidx
  refine _root_.Subgroup.isHallPiSubgroup_iff_of_finite.mpr ⟨?_, fun q hq hqne hdvd ↦ ?_⟩
  · refine fun a ↦ ⟨isOfFinOrder_of_finite a, fun q hq hdvd ↦ ?_⟩
    change q ≠ p
    intro hqp
    subst hqp
    have hord : orderOf (a : G) = orderOf a :=
      orderOf_injective (coprimeHallSubgroup q M).subtype
        (coprimeHallSubgroup q M).subtype_injective a
    have hcop : (orderOf a).Coprime q := hord ▸ a.property.2
    exact hq.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl))
  · rw [hk] at hdvd
    exact hqne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- When `G` is finite, `M ≤ G` is commutative, and `M.index = p ^ m` (`p` prime),
`coprimeHallSubgroup p M` is a left complement to every Sylow `p`-subgroup of `G`. -/
theorem isComplement'_coprimeHallSubgroup_sylow [Finite G] {p m : ℕ} (hp : p.Prime)
    (M : Subgroup G) [IsMulCommutative M] (hidx : M.index = p ^ m) (P : Sylow p G) :
    (coprimeHallSubgroup p M).IsComplement' (P : Subgroup G) := by
  let A := coprimeHallSubgroup p M
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := exists_index_coprimeHallSubgroup_eq_pow hp M hidx
  have hcopA : (Nat.card A).Coprime p := coprime_card_coprimeHallSubgroup hp M
  have hndvdA : ¬ p ∣ Nat.card A := hp.coprime_iff_not_dvd.mp hcopA.symm
  have hfacG : (Nat.card G).factorization p = k := by
    rw [← A.card_mul_index, hk, Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero k hp.ne_zero),
      add_apply, Nat.factorization_eq_zero_of_not_dvd hndvdA, zero_add,
      hp.factorization_pow, Finsupp.single_eq_same]
  have hcardP : Nat.card P = A.index := by rw [P.card_eq_multiplicity, hfacG, hk]
  exact _root_.Subgroup.isComplement'_of_coprime (hcardP ▸ A.card_mul_index)
    (hcardP ▸ hk ▸ hcopA.pow_right k)

private lemma exists_normal_sylow_of_normalizer_coprimeHall_eq [Finite G] {M : Subgroup G}
    (hM : IsCoatom M) [IsCyclic M] {p m : ℕ} (hp : p.Prime) (hidx : M.index = p ^ m)
    (hnormA_eq : M = Subgroup.normalizer ((coprimeHallSubgroup p M) : Set G)) :
    ∃ P : Sylow p G,
      (P : Subgroup G).Normal ∧ (P : Subgroup G).IsComplement' (coprimeHallSubgroup p M) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let A := coprimeHallSubgroup p M
  have hM_not_norm : ¬ M.Normal := fun hMN ↦ by
    have hAnorm : A.Normal := ⟨fun a ha g ↦ ⟨hMN.conj_mem a ha.1 g, by
      have hord : orderOf (g * a * g⁻¹) = orderOf a := (MulAut.conj g).orderOf_eq a
      rw [hord]; exact ha.2⟩⟩
    exact hM.1 (hnormA_eq ▸ Subgroup.normalizer_eq_top_iff.mpr hAnorm)
  obtain ⟨k, hk⟩ := exists_index_coprimeHallSubgroup_eq_pow hp M hidx
  change A.index = p ^ k at hk
  have hcopA : (Nat.card A).Coprime p := coprime_card_coprimeHallSubgroup hp M
  have hndvdA : ¬ p ∣ Nat.card A := hp.coprime_iff_not_dvd.mp hcopA.symm
  let SylA : ℕ → Subgroup G := fun q ↦
    if hq : q.Prime then
      let _ : Fact q.Prime := ⟨hq⟩
      (Classical.arbitrary (Sylow q A) : Subgroup A).map A.subtype
    else ⊥
  have hSylA_le : ∀ q, SylA q ≤ A := fun q ↦ by
    dsimp only [SylA]; split_ifs with hq
    · exact Subgroup.map_subtype_le _
    · exact bot_le
  have hSylA_card : ∀ q ∈ (Nat.card A).primeFactors,
      IsPGroup q ↥(SylA q) ∧ Nat.card ↥(SylA q) = q ^ (Nat.card A).factorization q ∧
        (Nat.card G).factorization q = (Nat.card A).factorization q := by
    intro q hq_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have : Fact q.Prime := ⟨hq⟩
    have hqp : q ≠ p := fun heq ↦ hndvdA (heq ▸ Nat.dvd_of_mem_primeFactors hq_mem)
    have hfacG : (Nat.card G).factorization q = (Nat.card A).factorization q := by
      rw [← A.card_mul_index, hk, Nat.factorization_mul Nat.card_pos.ne'
        (pow_ne_zero k hp.ne_zero), add_apply, hp.factorization_pow,
        Finsupp.single_eq_of_ne hqp, add_zero]
    let QA : Sylow q A := Classical.arbitrary (Sylow q A)
    have hSylA_eq : SylA q = (QA : Subgroup A).map A.subtype := by
      dsimp only [SylA]; rw [dite_eq_left_of_eq_true (eq_true hq)]
    exact ⟨hSylA_eq ▸ QA.isPGroup.map A.subtype,
      hSylA_eq ▸ (Subgroup.card_map_of_injective A.subtype_injective).trans
        QA.card_eq_multiplicity, hfacG⟩
  let S₁ : Finset ℕ := (Nat.card A).primeFactors.filter fun q ↦ (SylA q).Normal
  let S₂ : Finset ℕ := (Nat.card A).primeFactors.filter fun q ↦ ¬ (SylA q).Normal
  let B : Subgroup G := ⨆ q ∈ S₁, SylA q
  have hBnorm : B.Normal :=
    Subgroup.biSup_normal (S₁ : Set ℕ) SylA fun q hq ↦ (Finset.mem_filter.mp hq).2
  have hB_le_A : B ≤ A := iSup₂_le fun q _ ↦ hSylA_le q
  have hB_le_M : B ≤ M := hB_le_A.trans (coprimeHallSubgroup_le p M)
  have hCB_norm : (Subgroup.centralizer (B : Set G)).Normal := ⟨fun c hc g b hb ↦ by
    have hb' : g⁻¹ * b * g ∈ B := by simpa [mul_assoc] using hBnorm.conj_mem b hb g⁻¹
    calc
      b * (g * c * g⁻¹) = g * ((g⁻¹ * b * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * b * g)) * g⁻¹ := by rw [hc (g⁻¹ * b * g) hb']
      _ = (g * c * g⁻¹) * b := by group⟩
  have hM_le_CB : M ≤ Subgroup.centralizer (B : Set G) := fun m hm b hb ↦
    congrArg Subtype.val (mul_comm' (⟨b, hB_le_M hb⟩ : M) ⟨m, hm⟩)
  have hCB_top : Subgroup.centralizer (B : Set G) = ⊤ :=
    (eq_or_lt_of_le hM_le_CB).elim (fun heq ↦ (hM_not_norm (heq ▸ hCB_norm)).elim) (hM.2 _)
  have hB_center : B ≤ Subgroup.center G := fun b hb ↦ Subgroup.mem_center_iff.mpr fun g ↦
    ((hCB_top ▸ Subgroup.mem_top g : g ∈ Subgroup.centralizer (B : Set G)) b hb).symm
  have hex_Kq : ∀ q ∈ S₂, ∃ Kq : Subgroup G,
      Kq.Normal ∧ Kq.index = q ^ (Nat.card A).factorization q := by
    intro q hqS₂
    obtain ⟨hq_mem, hnot_norm⟩ := Finset.mem_filter.mp hqS₂
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨hPS, hcardS, hfacG⟩ := hSylA_card q hq_mem
    have hndvd_idx : ¬ q ∣ (SylA q).index := fun ⟨t, ht⟩ ↦ by
      have hmul := (SylA q).card_mul_index
      rw [hcardS, ht, ← hfacG] at hmul
      have hdvd_pow : q ^ ((Nat.card G).factorization q + 1) ∣ Nat.card G :=
        ⟨t, by calc
          Nat.card G = q ^ (Nat.card G).factorization q * (q * t) := hmul.symm
          _ = q ^ ((Nat.card G).factorization q + 1) * t := by rw [pow_succ, mul_assoc]⟩
      have hle_fac := hq.pow_dvd_iff_le_factorization Nat.card_pos.ne' |>.mp hdvd_pow
      omega
    let Sq : Sylow q G := hPS.toSylow hndvd_idx
    have hSq_coe : (Sq : Subgroup G) = SylA q := rfl
    have hnormSq_eq : Subgroup.normalizer ((Sq : Subgroup G) : Set G) = M :=
      (eq_or_lt_of_le (le_normalizer_of_le_comm ((hSylA_le q).trans
        (coprimeHallSubgroup_le p M)))).elim Eq.symm
        fun hlt ↦ (hnot_norm (Subgroup.normalizer_eq_top_iff.mp (hM.2 _ hlt))).elim
    have hNSq_cent :
        Subgroup.normalizer ((Sq : Subgroup G) : Set G) ≤
          Subgroup.centralizer ((Sq : Subgroup G) : Set G) := fun g hg y hy ↦ by
      rw [hnormSq_eq] at hg
      exact congrArg Subtype.val
        (mul_comm' (⟨y, coprimeHallSubgroup_le p M (hSylA_le q (hSq_coe ▸ hy))⟩ : M) ⟨g, hg⟩)
    let Kq : Subgroup G := (MonoidHom.transferSylow Sq hNSq_cent).ker
    have hm1 : Nat.card Kq * Nat.card ↥(SylA q) = Nat.card G :=
      (MonoidHom.ker_transferSylow_isComplement' Sq hNSq_cent).card_mul_card
    rw [hcardS] at hm1
    exact ⟨Kq, inferInstance, Nat.mul_left_cancel Nat.card_pos (Kq.card_mul_index.trans hm1.symm)⟩
  let Kmap : ℕ → Subgroup G := fun q ↦ if hq : q ∈ S₂ then (hex_Kq q hq).choose else ⊤
  have hKmap_spec : ∀ q (_hq : q ∈ S₂),
      (Kmap q).Normal ∧ (Kmap q).index = q ^ (Nat.card A).factorization q := by
    intro q _hq; dsimp only [Kmap]; split_ifs; exact (hex_Kq q _hq).choose_spec
  let K : Subgroup G := ⨅ q ∈ S₂, Kmap q
  obtain ⟨hKnorm, hKidx⟩ := index_biInf_eq_prod_of_prime_pow S₂
    (fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) Kmap
    (fun q hq ↦ (hKmap_spec q hq).1) (fun q ↦ (Nat.card A).factorization q)
    (fun q hq ↦ (hKmap_spec q hq).2)
  have : K.Normal := hKnorm
  let bProd : ℕ := ∏ q ∈ S₁, q ^ (Nat.card A).factorization q
  let lProd : ℕ := ∏ q ∈ S₂, q ^ (Nat.card A).factorization q
  change K.index = lProd at hKidx
  have hcardA_split : Nat.card A = bProd * lProd := by
    dsimp only [bProd, lProd, S₁, S₂]
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := A)).ne'
  have hcardK : Nat.card K = bProd * p ^ k := by
    have hm1 := K.card_mul_index; have hm2 := A.card_mul_index
    rw [hKidx] at hm1; rw [hk, hcardA_split] at hm2
    exact Nat.mul_right_cancel (hKidx ▸ K.index_pos)
      (hm1.trans (by linarith : (bProd * p ^ k) * lProd = Nat.card G).symm)
  have hB_le_K : B ≤ K := iSup₂_le fun q₁ hq₁ ↦ le_iInf₂ fun q₂ hq₂ ↦ by
    have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq₁).1
    have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq₂).1
    have hne : q₁ ≠ q₂ := fun heq ↦
      (Finset.mem_filter.mp hq₂).2 (heq ▸ (Finset.mem_filter.mp hq₁).2)
    have : (Kmap q₂).Normal := (hKmap_spec q₂ hq₂).1
    let ψ : ↥(SylA q₁) →* G ⧸ Kmap q₂ := (QuotientGroup.mk' (Kmap q₂)).comp (SylA q₁).subtype
    have hdvd1 : Nat.card ψ.range ∣ q₁ ^ (Nat.card A).factorization q₁ :=
      (hSylA_card q₁ (Finset.mem_filter.mp hq₁).1).2.1 ▸ Subgroup.card_range_dvd ψ
    have hdvd2 : Nat.card ψ.range ∣ q₂ ^ (Nat.card A).factorization q₂ := by
      rw [← (hKmap_spec q₂ hq₂).2, (Kmap q₂).index_eq_card]
      exact Subgroup.card_subgroup_dvd_card ψ.range
    have hcop12 := ((Nat.coprime_primes hq₁_p hq₂_p).mpr hne).pow
      ((Nat.card A).factorization q₁) ((Nat.card A).factorization q₂)
    have hbot : ψ.range = ⊥ := Subgroup.card_eq_one.mp
      (Nat.dvd_one.mp (hcop12.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2))
    exact fun x hx ↦ (QuotientGroup.eq_one_iff x).mp
      (Subgroup.mem_bot.mp (hbot ▸ ⟨⟨x, hx⟩, rfl⟩))
  have hbProd_dvd_B : bProd ∣ Nat.card B :=
    finset_prod_dvd_of_coprime S₁ (fun q ↦ q ^ (Nat.card A).factorization q)
      (fun q₁ hq₁ q₂ hq₂ hne ↦ ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq₁).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq₂).1)).mpr hne).pow _ _)
      fun q hq ↦ (hSylA_card q (Finset.mem_filter.mp hq).1).2.1 ▸
        Subgroup.card_dvd_of_le (le_biSup SylA hq)
  have hbProd_cop_p : bProd.Coprime p := Nat.Coprime.prod_left fun q hq ↦ by
    have hq_mem := (Finset.mem_filter.mp hq).1
    have hqp : q ≠ p := fun heq ↦ hndvdA (heq ▸ Nat.dvd_of_mem_primeFactors hq_mem)
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq_mem) hp).mpr hqp).pow_left _
  have hbProd_pos : 0 < bProd := Finset.prod_pos fun q hq ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
  have hfacK_p : (Nat.card K).factorization p = k := by
    rw [hcardK, Nat.factorization_mul hbProd_pos.ne' (pow_ne_zero k hp.ne_zero),
      add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hbProd_cop_p.symm),
      zero_add, hp.factorization_pow, Finsupp.single_eq_same]
  let PK : Sylow p K := Classical.arbitrary (Sylow p K)
  let PG : Subgroup G := (PK : Subgroup K).map K.subtype
  have hcardPG : Nat.card PG = p ^ k := by
    rw [Subgroup.card_map_of_injective K.subtype_injective, PK.card_eq_multiplicity, hfacK_p]
  have hPPG : IsPGroup p PG := PK.isPGroup.map K.subtype
  have hndvd_PG : ¬ p ∣ PG.index := fun ⟨t, ht⟩ ↦ by
    have hm1 := PG.card_mul_index; have hm2 := A.card_mul_index
    rw [hcardPG, ht] at hm1; rw [hk] at hm2
    exact hndvdA ⟨t, Nat.mul_left_cancel (pow_pos hp.pos k) (by linarith)⟩
  let P : Sylow p G := hPPG.toSylow hndvd_PG
  have hP_coe : (P : Subgroup G) = PG := rfl
  have hB_norm_PG : B ≤ Subgroup.normalizer (PG : Set G) := fun b hb ↦
    Subgroup.mem_normalizer_iff.mpr fun x ↦ ⟨fun hx ↦ by
      have hc : b * x * b⁻¹ = x := by
        rw [(Subgroup.mem_center_iff.mp (hB_center hb) x).symm, mul_inv_cancel_right]
      exact hc.symm ▸ hx, fun hx ↦ by
      have hc : b * x * b⁻¹ = x := by
        rw [(Subgroup.mem_center_iff.mp (hB_center hb) x).symm, mul_inv_cancel_right]
      exact hc ▸ hx⟩
  have hPG_norm_B : PG ≤ Subgroup.normalizer (B : Set G) :=
    le_top.trans (Subgroup.normalizer_eq_top_iff.mpr hBnorm).symm.le
  have hdisj_B_PG : Disjoint B PG := Subgroup.disjoint_of_coprime_natCard
    (hcardPG ▸ (hcopA.coprime_dvd_left (Subgroup.card_dvd_of_le hB_le_A)).pow_right k)
  have hcard_sup : Nat.card ↥(B ⊔ PG) = Nat.card B * Nat.card PG := by
    rw [← Nat.card_congr (SemidirectProduct.mulEquivSup hPG_norm_B
      (disjoint_iff.mp hdisj_B_PG)).toEquiv, SemidirectProduct.card]
  have hcard_ge : Nat.card K ≤ Nat.card ↥(B ⊔ PG) := by
    rw [hcardK, hcard_sup, hcardPG]
    exact Nat.mul_le_mul_right (p ^ k) (Nat.le_of_dvd Nat.card_pos hbProd_dvd_B)
  have hsup_eq_K : B ⊔ PG = K :=
    Subgroup.eq_of_le_of_card_ge (sup_le hB_le_K (Subgroup.map_subtype_le _)) hcard_ge
  have hK_le_normPG : K ≤ Subgroup.normalizer (PG : Set G) :=
    hsup_eq_K ▸ sup_le hB_norm_PG Subgroup.le_normalizer
  have hPK_norm : (PK : Subgroup K).Normal := ⟨fun u hu g ↦ by
    obtain ⟨v, hv, hveq⟩ :=
      (Subgroup.mem_normalizer_iff.mp (hK_le_normPG g.property) (u : G)).mp ⟨u, hu, rfl⟩
    have hveq' : v = g * u * g⁻¹ := Subtype.ext hveq
    exact hveq' ▸ hv⟩
  have : (PK : Subgroup K).Characteristic := Sylow.characteristic_of_normal PK hPK_norm
  have hPG_norm : PG.Normal := ConjAct.normal_of_characteristic_of_normal
  have hcompAP := isComplement'_coprimeHallSubgroup_sylow hp M hidx P
  exact ⟨P, hP_coe ▸ hPG_norm, _root_.Subgroup.isComplement'_of_card_mul_and_disjoint
    (mul_comm (Nat.card (P : Subgroup G)) (Nat.card A) ▸ hcompAP.card_mul_card)
    hcompAP.disjoint.symm⟩

/-- **Pylaev--Kuzennyĭ Semidirect Splitting Theorem**: if a finite group `G` possesses a cyclic
maximal proper subgroup `M` (`IsCoatom M`, `[IsCyclic M]`) of prime-power index `M.index = p ^ m`
(`p.Prime`), then for `A := coprimeHallSubgroup p M` there exists a Sylow `p`-subgroup
`P : Sylow p G` such that either `A` is normal with `A.IsComplement' P` ($G = A \rtimes P$) or
`P` is normal with `(P : Subgroup G).IsComplement' A` ($G = P \rtimes A$). -/
theorem exists_sylow_normal_complement_of_isCoatom_isCyclic [Finite G] {M : Subgroup G}
    (hM : IsCoatom M) [IsCyclic M] {p m : ℕ} (hp : p.Prime) (hidx : M.index = p ^ m) :
    ∃ P : Sylow p G,
      ((coprimeHallSubgroup p M).Normal ∧
          (coprimeHallSubgroup p M).IsComplement' (P : Subgroup G)) ∨
        ((P : Subgroup G).Normal ∧
          (P : Subgroup G).IsComplement' (coprimeHallSubgroup p M)) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_lt_of_le (le_normalizer_of_le_comm (coprimeHallSubgroup_le p M)) with heq | hlt
  · obtain ⟨P, hPnorm, hcomp⟩ := exists_normal_sylow_of_normalizer_coprimeHall_eq hM hp hidx heq
    exact ⟨P, Or.inr ⟨hPnorm, hcomp⟩⟩
  · have hAnorm : (coprimeHallSubgroup p M).Normal :=
      Subgroup.normalizer_eq_top_iff.mp (hM.2 _ hlt)
    let P : Sylow p G := Classical.arbitrary (Sylow p G)
    exact ⟨P, Or.inl ⟨hAnorm, isComplement'_coprimeHallSubgroup_sylow hp M hidx P⟩⟩

/-- Combined Herstein--Pylaev--Kuzennyĭ splitting theorem: for any cyclic maximal proper subgroup
`M` (`IsCoatom M`, `[IsCyclic M]`) of a finite group `G`, `M` automatically has prime-power index
`M.index = p ^ m` (`p.Prime`, `1 ≤ m`), and `A := coprimeHallSubgroup p M` splits `G` with some
`P : Sylow p G` via either $A \trianglelefteq G$ or $P \trianglelefteq G$. -/
theorem exists_prime_pow_and_sylow_normal_complement_of_isCoatom_isCyclic [Finite G]
    {M : Subgroup G} (hM : IsCoatom M) [IsCyclic M] :
    ∃ p m : ℕ, p.Prime ∧ 1 ≤ m ∧ M.index = p ^ m ∧
      ∃ P : Sylow p G,
        ((coprimeHallSubgroup p M).Normal ∧
            (coprimeHallSubgroup p M).IsComplement' (P : Subgroup G)) ∨
          ((P : Subgroup G).Normal ∧
            (P : Subgroup G).IsComplement' (coprimeHallSubgroup p M)) := by
  obtain ⟨p, m, hp, hm, hidx⟩ := IsCoatom.exists_prime_pow_index_of_isMulCommutative hM
  exact ⟨p, m, hp, hm, hidx, exists_sylow_normal_complement_of_isCoatom_isCyclic hM hp hidx⟩

end CoprimeHallAndSplitting

end PaperLib.Subgroup

/-! ### 4. Concrete Splitting, Cover-Count, and Sharpness Witnesses -/

namespace PaperLib.Equiv.Perm

/-- In `Equiv.Perm (Fin 3)` ($S_3$), `alternatingGroup (Fin 3)` is a cyclic maximal proper subgroup
of prime index `2`. -/
theorem isCoatom_and_isCyclic_alternatingGroup_fin_three :
    IsCoatom (alternatingGroup (Fin 3)) ∧
      IsCyclic (alternatingGroup (Fin 3)) ∧
      (alternatingGroup (Fin 3)).index = 2 := by
  have hidx : (alternatingGroup (Fin 3)).index = 2 := _root_.alternatingGroup.index_eq_two
  exact ⟨Subgroup.isCoatom_of_index_prime (hidx ▸ Nat.prime_two),
    _root_.alternatingGroup.isCyclic_of_card_le_three (by simp), hidx⟩

/-- In `Equiv.Perm (Fin 3)` ($S_3$), every transposition `Equiv.swap i j` (`i ≠ j`) generates a
cyclic maximal proper subgroup of prime index `3` complementing `alternatingGroup (Fin 3)`
($S_3 = A_3 \rtimes \langle (i\,j) \rangle$). -/
theorem isCoatom_and_isComplement'_zpowers_swap_fin_three {i j : Fin 3} (hij : i ≠ j) :
    IsCoatom (Subgroup.zpowers (_root_.Equiv.swap i j)) ∧
      IsCyclic (Subgroup.zpowers (_root_.Equiv.swap i j)) ∧
      (Subgroup.zpowers (_root_.Equiv.swap i j)).index = 3 ∧
      (alternatingGroup (Fin 3)).IsComplement' (Subgroup.zpowers (_root_.Equiv.swap i j)) := by
  let H := Subgroup.zpowers (_root_.Equiv.swap i j)
  have hcardS3 : Nat.card (_root_.Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hcardH : Nat.card H = 2 :=
    (Nat.card_zpowers _).trans (_root_.Equiv.Perm.IsSwap.orderOf ⟨i, j, hij, rfl⟩)
  have hidxH : H.index = 3 := by
    have hm := H.card_mul_index
    rw [hcardH, hcardS3] at hm; omega
  have hpH : H.index.Prime := by rw [hidxH]; exact Nat.prime_three
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    have hm := two_mul_nat_card_alternatingGroup (α := Fin 3)
    rw [hcardS3] at hm; omega
  refine ⟨Subgroup.isCoatom_of_index_prime hpH, Subgroup.isCyclic_zpowers _, hidxH,
    Subgroup.isComplement'_of_coprime ?_ (by rw [hcardA3, hcardH]; decide)⟩
  rw [hcardA3, hcardH, hcardS3]

end PaperLib.Equiv.Perm

namespace PaperLib.alternatingGroup

private lemma card_ne_six_fin_four (K : Subgroup (_root_.alternatingGroup (Fin 4))) :
    Nat.card K ≠ 6 := by
  intro h6
  have hcardA4 : Nat.card (_root_.alternatingGroup (Fin 4)) = 12 :=
    _root_.alternatingGroup.card_of_card_eq_four (by simp)
  have hidx2 : K.index = 2 := by
    have hm := K.card_mul_index; rw [h6, hcardA4] at hm; omega
  have : K.Normal := Subgroup.normal_of_index_eq_two hidx2
  have hcardQ : Nat.card (_root_.alternatingGroup (Fin 4) ⧸ K) = 2 :=
    K.index_eq_card.symm.trans hidx2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (_root_.alternatingGroup (Fin 4) ⧸ K) := isCyclic_of_prime_card hcardQ
  have hcomm_le : _root_.commutator (_root_.alternatingGroup (Fin 4)) ≤ K :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
  rw [← _root_.alternatingGroup.kleinFour_eq_commutator (by simp)] at hcomm_le
  have hcardV : Nat.card ↥(_root_.alternatingGroup.kleinFour (Fin 4)) = 4 :=
    _root_.alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
  have hd := Subgroup.card_dvd_of_le hcomm_le
  rw [hcardV, h6] at hd
  exact absurd hd (by decide)

private lemma card_subgroup_fin_four_cases {K : Subgroup (_root_.alternatingGroup (Fin 4))}
    (hlt : K < ⊤) :
    Nat.card K = 1 ∨ Nat.card K = 2 ∨ Nat.card K = 3 ∨ Nat.card K = 4 := by
  have hcardA4 : Nat.card (_root_.alternatingGroup (Fin 4)) = 12 :=
    _root_.alternatingGroup.card_of_card_eq_four (by simp)
  have hdvd : Nat.card K ∣ 12 := hcardA4 ▸ K.card_subgroup_dvd_card
  have hlt12 : Nat.card K < 12 := lt_of_le_of_ne (Nat.le_of_dvd (by decide) hdvd)
    fun heq ↦ hlt.ne (Subgroup.eq_top_of_card_eq K (heq.trans hcardA4.symm))
  have hne6 : Nat.card K ≠ 6 := card_ne_six_fin_four K
  have hdec : ∀ d : Fin 12, (d : ℕ) ∣ 12 → (d : ℕ) ≠ 0 → (d : ℕ) ≠ 6 →
      (d : ℕ) = 1 ∨ (d : ℕ) = 2 ∨ (d : ℕ) = 3 ∨ (d : ℕ) = 4 := by decide
  exact hdec ⟨Nat.card K, hlt12⟩ hdvd Nat.card_pos.ne' hne6

private lemma eq_kleinFour_of_card_eq_four_fin_four {K : Subgroup (_root_.alternatingGroup (Fin 4))}
    (h4 : Nat.card K = 4) : K = _root_.alternatingGroup.kleinFour (Fin 4) := by
  have hcardA4 : Nat.card (_root_.alternatingGroup (Fin 4)) = 12 :=
    _root_.alternatingGroup.card_of_card_eq_four (by simp)
  have hidx3 : K.index = 3 := by have hm := K.card_mul_index; rw [h4, hcardA4] at hm; omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Sylow 2 (_root_.alternatingGroup (Fin 4)) :=
    (IsPGroup.iff_card.mpr ⟨2, h4⟩).toSylow (by rw [hidx3]; decide)
  exact _root_.alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four (by simp) S

private lemma not_isCyclic_kleinFour_fin_four :
    ¬ IsCyclic ↥(_root_.alternatingGroup.kleinFour (Fin 4)) := by
  rintro ⟨⟨g, hg⟩⟩
  have hexp := _root_.alternatingGroup.exponent_kleinFour_of_card_eq_four (α := Fin 4) (by simp)
  have hg2 : g ^ 2 = 1 := hexp ▸ Monoid.pow_exponent_eq_one g
  have hle2 : Nat.card (Subgroup.zpowers g) ≤ 2 :=
    (Nat.card_zpowers g).trans_le (orderOf_le_of_pow_eq_one (by decide) hg2)
  have htop : Subgroup.zpowers g = ⊤ := top_unique fun x _ ↦ hg x
  rw [htop, Subgroup.card_top,
    _root_.alternatingGroup.kleinFour_card_of_card_eq_four (by simp)] at hle2
  omega

/-- In `alternatingGroup (Fin 4)` ($A_4$), a `3`-cycle `c` generates a non-normal cyclic maximal
proper subgroup `M := Subgroup.zpowers c` of prime-power index `4 = 2 ^ 2` realizing the normal
Sylow `2`-subgroup branch of the Pylaev--Kuzennyĭ splitting theorem. -/
theorem exists_isCoatom_isCyclic_index_eq_four_fin_four :
    ∃ c : _root_.alternatingGroup (Fin 4),
      IsCoatom (Subgroup.zpowers c) ∧
        ¬ (Subgroup.zpowers c).Normal ∧
        (Subgroup.zpowers c).index = 2 ^ 2 ∧
        ∃ P : Sylow 2 (_root_.alternatingGroup (Fin 4)),
          (P : Subgroup (_root_.alternatingGroup (Fin 4))) =
            _root_.alternatingGroup.kleinFour (Fin 4) ∧
          (P : Subgroup (_root_.alternatingGroup (Fin 4))).Normal ∧
          (P : Subgroup (_root_.alternatingGroup (Fin 4))).IsComplement'
            (Subgroup.coprimeHallSubgroup 2 (Subgroup.zpowers c)) := by
  have hcardA4 : Nat.card (_root_.alternatingGroup (Fin 4)) = 12 :=
    _root_.alternatingGroup.card_of_card_eq_four (by simp)
  let c : _root_.alternatingGroup (Fin 4) :=
    ⟨_root_.Equiv.swap 0 1 * _root_.Equiv.swap 1 2,
      _root_.Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let v : _root_.alternatingGroup (Fin 4) :=
    ⟨_root_.Equiv.swap 0 1 * _root_.Equiv.swap 2 3,
      _root_.Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hord_c : orderOf c = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide : c ^ 3 = 1) (by decide : c ≠ 1)
  let M : Subgroup (_root_.alternatingGroup (Fin 4)) := Subgroup.zpowers c
  have hcardM : Nat.card M = 3 := (Nat.card_zpowers c).trans hord_c
  have hidxM : M.index = 4 := by have hm := M.card_mul_index; rw [hcardM, hcardA4] at hm; omega
  have hM_ne_top : M ≠ ⊤ := fun htop ↦ by rw [htop, Subgroup.card_top, hcardA4] at hcardM; omega
  have hM_coatom : IsCoatom M := ⟨hM_ne_top, fun K hMK ↦ by
    by_contra hK_ne_top
    have hlt_card : 3 < Nat.card K := lt_of_le_of_ne
      (hcardM ▸ Subgroup.card_le_of_le hMK.le)
      fun heq ↦ hMK.ne (Subgroup.eq_of_le_of_card_ge hMK.le (hcardM ▸ heq.symm.le))
    have h3_dvd : 3 ∣ Nat.card K := hcardM ▸ Subgroup.card_dvd_of_le hMK.le
    rcases card_subgroup_fin_four_cases (lt_top_iff_ne_top.mpr hK_ne_top) with hc | hc | hc | hc
    · omega
    · omega
    · omega
    · rw [hc] at h3_dvd; exact absurd h3_dvd (by decide)⟩
  have hM_not_norm : ¬ M.Normal := fun hMN ↦ by
    have hconj : v * c * v⁻¹ ∈ M := hMN.conj_mem c (Subgroup.mem_zpowers c) v
    have hmem_fin : v * c * v⁻¹ = 1 ∨ v * c * v⁻¹ = c ∨ v * c * v⁻¹ = c ^ 2 := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj
      have hmod : c ^ k = c ^ (k % 3) := by rw [← zpow_mod_orderOf, hord_c]; rfl
      rw [← hk, hmod]
      have hk0 : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
      have hk3 : k % 3 < 3 := Int.emod_lt_of_pos k (by decide)
      interval_cases k % 3
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (zpow_one c))
      · exact Or.inr (Or.inr rfl)
    exact absurd hmem_fin (by decide)
  have hHall_eq : Subgroup.coprimeHallSubgroup 2 M = M :=
    le_antisymm (Subgroup.coprimeHallSubgroup_le 2 M) fun x hx ↦ ⟨hx, by
      have hdvd3 : orderOf x ∣ 3 := by
        have hd := orderOf_dvd_natCard (⟨x, hx⟩ : M)
        rwa [← orderOf_injective M.subtype M.subtype_injective ⟨x, hx⟩, hcardM] at hd
      rcases (Nat.dvd_prime Nat.prime_three).mp hdvd3 with h1 | h3
      · rw [h1]; decide
      · rw [h3]; decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 (_root_.alternatingGroup (Fin 4)) := Classical.arbitrary _
  have hPV : (P : Subgroup (_root_.alternatingGroup (Fin 4))) =
      _root_.alternatingGroup.kleinFour (Fin 4) :=
    _root_.alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four (by simp) P
  have hPnorm : (P : Subgroup (_root_.alternatingGroup (Fin 4))).Normal :=
    hPV ▸ _root_.alternatingGroup.normal_kleinFour (by simp)
  have hcardP : Nat.card (P : Subgroup (_root_.alternatingGroup (Fin 4))) = 4 :=
    hPV ▸ _root_.alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
  have hcompPM :
      (P : Subgroup (_root_.alternatingGroup (Fin 4))).IsComplement'
        (Subgroup.coprimeHallSubgroup 2 M) := by
    rw [hHall_eq]
    exact Subgroup.isComplement'_of_coprime (by rw [hcardP, hcardM, hcardA4])
      (by rw [hcardP, hcardM]; decide)
  exact ⟨c, hM_coatom, hM_not_norm, hidxM, P, hPV, hPnorm, hcompPM⟩

/-- In `alternatingGroup (Fin 4)` ($A_4$), the unique noncyclic proper subgroup containing a
maximal cyclic subgroup is the Klein four-subgroup `alternatingGroup.kleinFour (Fin 4)`:
$\mathcal{N}(A_4) = \{V_4\}$. -/
theorem noncyclicCoverCandidates_fin_four :
    Group.noncyclicCoverCandidates (_root_.alternatingGroup (Fin 4)) =
      {_root_.alternatingGroup.kleinFour (Fin 4)} := by
  have hcardA4 : Nat.card (_root_.alternatingGroup (Fin 4)) = 12 :=
    _root_.alternatingGroup.card_of_card_eq_four (by simp)
  let V := _root_.alternatingGroup.kleinFour (Fin 4)
  have hcardV : Nat.card V = 4 :=
    _root_.alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
  ext H
  rw [Group.mem_noncyclicCoverCandidates_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hHlt, hHnc, _⟩ ↦ ?_, ?_⟩
  · rcases card_subgroup_fin_four_cases hHlt with hc | hc | hc | hc
    · have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp hc.le
      exact (hHnc isCyclic_of_subsingleton).elim
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact (hHnc (isCyclic_of_prime_card hc)).elim
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact (hHnc (isCyclic_of_prime_card hc)).elim
    · exact eq_kleinFour_of_card_eq_four_fin_four hc
  · rintro rfl
    have hVlt : V < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
      rw [htop, Subgroup.card_top, hcardA4] at hcardV; omega
    let v : _root_.alternatingGroup (Fin 4) :=
      ⟨_root_.Equiv.swap 0 1 * _root_.Equiv.swap 2 3,
        _root_.Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hord_v : orderOf v = 2 := orderOf_eq_prime (by decide : v ^ 2 = 1) (by decide : v ≠ 1)
    have hP_zv : IsPGroup 2 ↥(Subgroup.zpowers v) :=
      IsPGroup.iff_card.mpr ⟨1, (Nat.card_zpowers v).trans (by rw [hord_v, pow_one])⟩
    obtain ⟨S, hvS⟩ := hP_zv.exists_le_sylow
    have hSV : (S : Subgroup (_root_.alternatingGroup (Fin 4))) = V :=
      _root_.alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four (by simp) S
    have hvV : Subgroup.zpowers v ≤ V := hSV ▸ hvS
    obtain ⟨C, hC, hvC⟩ := Group.exists_isMaximalCyclicSubgroup_zpowers_le v
    have hC_lt_top : C < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
      have : IsCyclic (_root_.alternatingGroup (Fin 4)) :=
        Subgroup.topEquiv.isCyclic.mp (htop ▸ hC.isCyclic)
      exact not_isCyclic_kleinFour_fin_four (Subgroup.isCyclic_of_le le_top)
    have h2_dvdC : 2 ∣ Nat.card C := by
      have hcard_zv : Nat.card ↥(Subgroup.zpowers v) = 2 := (Nat.card_zpowers v).trans hord_v
      exact hcard_zv ▸ Subgroup.card_dvd_of_le hvC
    have hcardC2 : Nat.card C = 2 := by
      rcases card_subgroup_fin_four_cases hC_lt_top with hc | hc | hc | hc
      · rw [hc] at h2_dvdC; exact absurd h2_dvdC (by decide)
      · exact hc
      · rw [hc] at h2_dvdC; exact absurd h2_dvdC (by decide)
      · exact (not_isCyclic_kleinFour_fin_four
          ((eq_kleinFour_of_card_eq_four_fin_four hc) ▸ hC.isCyclic)).elim
    have hC_eq_zv : Subgroup.zpowers v = C := Subgroup.eq_of_le_of_card_ge hvC
      (by rw [Nat.card_zpowers, hord_v, hcardC2])
    exact ⟨hVlt, not_isCyclic_kleinFour_fin_four, C, hC, hC_eq_zv ▸ hvV⟩

/-- The alternating group `alternatingGroup (Fin 4)` ($A_4$) has exactly `2` irredundant subgroup
covers: $\beta(A_4) = 2$. -/
theorem irredundantSubgroupCoverCount_fin_four :
    Group.irredundantSubgroupCoverCount (_root_.alternatingGroup (Fin 4)) = 2 := by
  refine Group.irredundantSubgroupCoverCount_eq_two_iff.mpr ⟨fun _ ↦
    not_isCyclic_kleinFour_fin_four (Subgroup.isCyclic_of_le le_top), ?_⟩
  rw [noncyclicCoverCandidates_fin_four]
  exact Nat.card_unique

/-- Both irredundant subgroup covers of `alternatingGroup (Fin 4)` ($A_4$) are normal:
$\beta_N(A_4) = 2$. -/
theorem normalIrredundantSubgroupCoverCount_fin_four :
    Group.normalIrredundantSubgroupCoverCount (_root_.alternatingGroup (Fin 4)) = 2 := by
  rw [Group.normalIrredundantSubgroupCoverCount_eq_of_le_two
    irredundantSubgroupCoverCount_fin_four.le, irredundantSubgroupCoverCount_fin_four]

/-- The simple nonsolvable group `alternatingGroup (Fin 5)` ($A_5$) admits no abelian maximal
proper subgroup. -/
theorem not_exists_isCoatom_and_isMulCommutative_fin_five :
    ¬ ∃ M : Subgroup (_root_.alternatingGroup (Fin 5)), IsCoatom M ∧ IsMulCommutative M := by
  rintro ⟨M, hM, hcomm⟩
  have : IsMulCommutative M := hcomm
  have hsolv : _root_.Group.IsSolvable (_root_.alternatingGroup (Fin 5)) :=
    Group.isSolvable_of_isCoatom_isMulCommutative hM
  have hsimp : IsSimpleGroup (_root_.alternatingGroup (Fin 5)) :=
    _root_.alternatingGroup.isSimpleGroup (by simp)
  have : Nontrivial (_root_.alternatingGroup (Fin 5)) := by
    refine Finite.one_lt_card_iff_nontrivial.mp ?_
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hcomm_lt : _root_.commutator (_root_.alternatingGroup (Fin 5)) < ⊤ :=
    _root_.Group.IsSolvable.commutator_lt_top_of_nontrivial (_root_.alternatingGroup (Fin 5))
  have hcomm_bot : _root_.commutator (_root_.alternatingGroup (Fin 5)) = ⊥ :=
    (hsimp.eq_bot_or_eq_top_of_normal _).resolve_right hcomm_lt.ne
  let x : _root_.alternatingGroup (Fin 5) :=
    ⟨_root_.Equiv.swap 0 1 * _root_.Equiv.swap 1 2,
      _root_.Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let y : _root_.alternatingGroup (Fin 5) :=
    ⟨_root_.Equiv.swap 0 1 * _root_.Equiv.swap 2 3,
      _root_.Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hmem : ⁅x, y⁆ ∈ _root_.commutator (_root_.alternatingGroup (Fin 5)) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  rw [hcomm_bot, Subgroup.mem_bot] at hmem
  exact absurd hmem (by decide)

/-- Sharpness of solvability in `PaperLib.IsCoatom.exists_prime_pow_index_of_isSolvable`: the
nonsolvable group `alternatingGroup (Fin 5)` ($A_5$) possesses a maximal proper subgroup of index
`10`, which is not a prime power. -/
theorem exists_isCoatom_not_prime_pow_index_fin_five :
    ∃ M : Subgroup (_root_.alternatingGroup (Fin 5)),
      IsCoatom M ∧ M.index = 10 ∧ ¬ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ M.index = p ^ k := by
  let s : Set (Fin 5) := {0, 1}
  let M : Subgroup (_root_.alternatingGroup (Fin 5)) :=
    MulAction.stabilizer (_root_.alternatingGroup (Fin 5)) s
  have hs_ne : s.Nonempty := ⟨0, Or.inl rfl⟩
  have hsc_ne : sᶜ.Nonempty := ⟨2, by simp [s]⟩
  have hncard_s : s.ncard = 2 := Set.ncard_pair (by decide)
  have hM : IsCoatom M := _root_.alternatingGroup.isCoatom_stabilizer hs_ne hsc_ne
    (by rw [hncard_s, Nat.card_eq_fintype_card, Fintype.card_fin]; decide)
  let pred : _root_.alternatingGroup (Fin 5) → Bool := fun g ↦
    decide (((g : _root_.Equiv.Perm (Fin 5)) 0 = 0 ∨ (g : _root_.Equiv.Perm (Fin 5)) 0 = 1) ∧
      ((g : _root_.Equiv.Perm (Fin 5)) 1 = 0 ∨ (g : _root_.Equiv.Perm (Fin 5)) 1 = 1))
  have hmemM : ∀ g : _root_.alternatingGroup (Fin 5), g ∈ M ↔ pred g = true := by
    intro g
    simp only [M, s, MulAction.mem_stabilizer_iff, pred, decide_eq_true_eq]
    constructor
    · intro hg
      have h0 : (g : _root_.Equiv.Perm (Fin 5)) 0 ∈ ({0, 1} : Set (Fin 5)) :=
        hg ▸ Set.smul_mem_smul_set (Or.inl rfl)
      have h1 : (g : _root_.Equiv.Perm (Fin 5)) 1 ∈ ({0, 1} : Set (Fin 5)) :=
        hg ▸ Set.smul_mem_smul_set (Or.inr rfl)
      simpa using And.intro h0 h1
    · rintro ⟨h0, h1⟩
      ext x
      simp only [Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨by rintro ⟨y, rfl | rfl, rfl⟩; exacts [h0, h1], ?_⟩
      have hne01 : (g : _root_.Equiv.Perm (Fin 5)) 0 ≠ (g : _root_.Equiv.Perm (Fin 5)) 1 :=
        (g : _root_.Equiv.Perm (Fin 5)).injective.ne (by decide)
      rintro (rfl | rfl) <;> rcases h0 with h00 | h01 <;> rcases h1 with h10 | h11
      · exact ⟨0, Or.inl rfl, h00⟩
      · exact ⟨0, Or.inl rfl, h00⟩
      · exact ⟨1, Or.inr rfl, h10⟩
      · exact (hne01 (h01.trans h11.symm)).elim
      · exact (hne01 (h00.trans h10.symm)).elim
      · exact ⟨1, Or.inr rfl, h11⟩
      · exact ⟨0, Or.inl rfl, h01⟩
      · exact ⟨0, Or.inl rfl, h01⟩
  have hcard_pred :
      Fintype.card {g : _root_.alternatingGroup (Fin 5) // pred g = true} = 6 := by decide
  have hcardM : Nat.card M = 6 :=
    (Nat.card_congr (_root_.Equiv.subtypeEquivRight hmemM)).trans
      ((Nat.card_eq_fintype_card
          (α := {g : _root_.alternatingGroup (Fin 5) // pred g = true})).trans
        hcard_pred)
  have hcardA5 : Nat.card (_root_.alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  have hidx10 : M.index = 10 := by have hm := M.card_mul_index; rw [hcardM, hcardA5] at hm; omega
  refine ⟨M, hM, hidx10, ?_⟩
  rintro ⟨p, k, hp, _, hpk⟩
  have h10 : 10 = p ^ k := hidx10.symm.trans hpk
  have hd2 : 2 ∣ p ^ k := h10 ▸ (by decide : 2 ∣ 10)
  have hd5 : 5 ∣ p ^ k := h10 ▸ (by decide : 5 ∣ 10)
  have h2p : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow hd2)
  have h5p : 5 = p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
    ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd5)
  omega

end PaperLib.alternatingGroup
