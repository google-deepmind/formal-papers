/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Nilpotent.Supersolvable
public import PaperLib.GroupTheory.SubsetProduct.GeneratingPair

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import PaperLib.GroupTheory.Finite.Hall.Converse
import PaperLib.GroupTheory.Nilpotent.FiniteSupersolvable

/-!
# Converse of Lagrange's Theorem, McLain's Theorem, and Hall's Converse Theorem

This module develops the structural theory of **CLT groups** (`Group.IsCLT`, groups in which every
divisor of $\lvert G \rvert$ occurs as the order of a subgroup) under standard Lean axioms:

1. **Characterization and isomorphism invariance**: logical characterization `Group.isCLT_iff`,
   divisor-subgroup extraction, subsingleton groups, and invariance under `MulEquiv`.
2. **Coprime direct-product closure**: characterization of `Group.IsCLT (G₁ × G₂)` and
   `Group.IsCLT (∀ i, G i)` for finite groups of pairwise coprime orders.
3. **McLain's theorem and structural criteria**: lifting `Group.IsCLT` across normal subgroups of
   prime order via the Schur--Zassenhaus theorem, McLain's theorem that every finite supersolvable
   group is CLT, and corollaries for finite nilpotent, commutative, and cyclic groups.
4. **Hall's converse theorem and solvability**: solvability of every finite group admitting a
   $p$-complement for every prime $p$ (delegated to
   `Group.isSolvable_of_forall_exists_isHallPiSubgroup_compl` in
   `PaperLib.GroupTheory.Finite.Hall.Converse`), and solvability of every finite CLT group.
5. **Concrete separation witnesses**: $\mathrm{Sym}(3)$ as a non-abelian supersolvable CLT group,
   $A_4$ as a solvable non-CLT group (having no subgroup of order $6$), and $A_5$ as a
   non-solvable non-CLT group.

## Main results

- `Group.isCLT_iff`, `Group.IsCLT.exists_subgroup_card`, `Group.isCLT_of_subsingleton`,
  `MulEquiv.isCLT_iff`: logical characterization and isomorphism invariance of `Group.IsCLT`.
- `Group.isCLT_prod_iff_of_coprime`, `Group.isCLT_pi_iff_of_pairwise_coprime`: closure and
  factor-reflection of `Group.IsCLT` across coprime binary and finite indexed direct products.
- `Group.isCLT_of_normal_prime_card_quotient`, `Group.IsSupersolvable.isCLT`,
  `Group.IsNilpotent.isCLT`, `Group.IsCLT.of_isMulCommutative`, `Group.IsCLT.of_isCyclic`:
  prime-order normal extension lifting, McLain's theorem, and nilpotent/commutative/cyclic
  corollaries.
- `Group.isSolvable_of_forall_exists_pComplement`, `Group.IsCLT.isSolvable`: Hall's converse
  theorem and solvability of finite CLT groups.
- `Group.isCLT_perm_fin_three`, `alternatingGroup.not_exists_subgroup_card_six_fin_four`,
  `alternatingGroup.isSolvable_and_not_isCLT_fin_four`, `alternatingGroup.not_isCLT_fin_five`:
  concrete CLT and non-CLT separation witnesses.

## References

- P. Hall, *A characteristic property of soluble groups*, J. London Math. Soc. **12** (1937),
  198--200.
- B. Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften **134**,
  Springer, 1967, `doi:10.1007/978-3-642-64981-3`.
- D. Gorenstein, *Finite Groups*, AMS Chelsea Publishing **301**, 2007, `ISBN 978-0-8218-4342-0`.
* Marius T arn auceanu, *On CLT and non-CLT groups*, arXiv:2403.05774 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open scoped IsMulCommutative

/-! ### 1. Basic API and Isomorphism Invariance of CLT Groups -/

namespace Group

section CLTBasic

variable {G : Type*} [Group G]

/-- Logical characterization of `Group.IsCLT`. -/
@[simp, grind =]
theorem isCLT_iff :
    IsCLT G ↔ ∀ d : ℕ, d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d :=
  isCLT_def G

/-- Extracting a subgroup of prescribed dividing order from `Group.IsCLT`. -/
theorem IsCLT.exists_subgroup_card (hG : IsCLT G) {d : ℕ} (hd : d ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = d :=
  (isCLT_def G).mp hG d hd

variable (G) in
/-- Every subsingleton group is CLT. -/
theorem isCLT_of_subsingleton [Subsingleton G] : IsCLT G := by
  rw [isCLT_iff]
  intro d hd
  rw [Nat.card_unique] at hd
  obtain rfl : d = 1 := Nat.dvd_one.mp hd
  exact ⟨⊥, Subgroup.card_bot⟩

end CLTBasic

end Group

namespace MulEquiv

private lemma isCLT_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : Group.IsCLT G) : Group.IsCLT H := by
  rw [Group.isCLT_iff]
  intro d hd
  obtain ⟨K, rfl⟩ := hG.exists_subgroup_card ((Nat.card_congr e.toEquiv).symm ▸ hd)
  exact ⟨K.map e.toMonoidHom,
    (Nat.card_congr (K.equivMapOfInjective e.toMonoidHom e.injective).toEquiv).symm⟩

/-- Group isomorphisms preserve `Group.IsCLT`. -/
theorem isCLT_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsCLT G ↔ Group.IsCLT H :=
  ⟨isCLT_of_mulEquiv e, isCLT_of_mulEquiv e.symm⟩

end MulEquiv

/-! ### 2. Coprime Direct-Product Closure -/

namespace Group

section CoprimeProd

private lemma isCLT_left_of_prod_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₂] (hcop : Nat.Coprime (Nat.card G₁) (Nat.card G₂)) (h : IsCLT (G₁ × G₂)) :
    IsCLT G₁ := by
  rw [isCLT_iff]
  intro d₁ hd₁
  have hd : d₁ ∣ Nat.card (G₁ × G₂) := Nat.card_prod G₁ G₂ ▸ dvd_mul_of_dvd_left hd₁ _
  obtain ⟨H, hH⟩ := h.exists_subgroup_card hd
  let φ : H →* G₁ := (MonoidHom.fst G₁ G₂).comp H.subtype
  let ψ : H →* G₂ := (MonoidHom.snd G₁ G₂).comp H.subtype
  have hdvd₁ : Nat.card ψ.range ∣ Nat.card G₁ :=
    dvd_trans ⟨Nat.card ψ.ker, by rw [← hH, ← Subgroup.card_ker_mul_card_range ψ, mul_comm]⟩ hd₁
  have hle : Nat.card ψ.range ≤ 1 := Nat.le_of_dvd Nat.one_pos
    (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd₁ (Subgroup.card_subgroup_dvd_card ψ.range))
  have : Subsingleton ψ.range := Finite.card_le_one_iff_subsingleton.mp hle
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun x hx₁ ↦ by
    have hx₂ : x.val.2 = 1 := congrArg Subtype.val (Subsingleton.elim (ψ.rangeRestrict x) 1)
    exact Subtype.ext (Prod.ext hx₁ hx₂)
  exact ⟨φ.range, (Nat.card_congr (MonoidHom.ofInjective hφ_inj).toEquiv).symm.trans hH⟩

/-- A direct product of finite groups of coprime orders is CLT if and only if both factors are
CLT. -/
theorem isCLT_prod_iff_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (hcop : Nat.Coprime (Nat.card G₁) (Nat.card G₂)) :
    IsCLT (G₁ × G₂) ↔ IsCLT G₁ ∧ IsCLT G₂ := by
  constructor
  · intro h
    have hswap : IsCLT (G₂ × G₁) := (MulEquiv.prodComm (M := G₁) (N := G₂)).isCLT_iff.mp h
    exact ⟨isCLT_left_of_prod_of_coprime hcop h, isCLT_left_of_prod_of_coprime hcop.symm hswap⟩
  · rintro ⟨h₁, h₂⟩
    rw [isCLT_iff]
    intro d hd
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp (Nat.card_prod G₁ G₂ ▸ hd)
    obtain ⟨H₁, rfl⟩ := h₁.exists_subgroup_card hd₁
    obtain ⟨H₂, rfl⟩ := h₂.exists_subgroup_card hd₂
    exact ⟨H₁.prod H₂, (Nat.card_congr (H₁.prodEquiv H₂).toEquiv).trans (Nat.card_prod H₁ H₂)⟩

private noncomputable def piInsertMulEquiv {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    [∀ i, Group (G i)] {a : ι} {s : Finset ι} (ha : a ∉ s) :
    (∀ i : ↥(insert a s), G i) ≃* G a × (∀ i : ↥s, G i) where
  toFun f := (f ⟨a, Finset.mem_insert_self a s⟩,
    fun i ↦ f ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
  invFun p i :=
    if h : i.val = a then cast (congrArg G h.symm) p.1
    else p.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left h⟩
  left_inv f := funext fun ⟨i, hi⟩ ↦ by
    dsimp only
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  right_inv p := Prod.ext (by simp)
    (funext fun ⟨i, hi⟩ ↦ by simp [ne_of_mem_of_not_mem hi ha])
  map_mul' _ _ := Prod.ext rfl rfl

private lemma coprime_insert_pi {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    {a : ι} {s : Finset ι} (ha : a ∉ s)
    (hcop : (↑(insert a s) : Set ι).Pairwise
      fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    Nat.Coprime (Nat.card (G a)) (Nat.card (∀ i : ↥s, G i)) := by
  rw [Nat.card_pi]
  exact Nat.Coprime.prod_right fun i _ ↦
    hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem i.property)
      (ne_of_mem_of_not_mem i.property ha).symm

private lemma isCLT_pi_finset {ι : Type*} (s : Finset ι) (G : ι → Type*)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    IsCLT (∀ i : ↥s, G i) ↔ ∀ i : ↥s, IsCLT (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : Subsingleton (∀ i : ↥(∅ : Finset ι), G i) :=
      ⟨fun f g ↦ funext fun ⟨i, hi⟩ ↦ absurd hi (Finset.notMem_empty i)⟩
    exact ⟨fun _ ⟨i, hi⟩ ↦ absurd hi (Finset.notMem_empty i),
      fun _ ↦ isCLT_of_subsingleton _⟩
  | @insert a s ha ih =>
    have hcop_s := hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    rw [(piInsertMulEquiv G ha).isCLT_iff,
      isCLT_prod_iff_of_coprime (coprime_insert_pi G ha hcop), ih hcop_s]
    refine ⟨fun ⟨ha_clt, hs_clt⟩ ⟨i, hi⟩ ↦ ?_,
      fun hall ↦ ⟨hall ⟨a, Finset.mem_insert_self a s⟩,
        fun i ↦ hall ⟨i.val, Finset.mem_insert_of_mem i.property⟩⟩⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact ha_clt
    · exact hs_clt ⟨i, his⟩

private def piUnivMulEquiv {ι : Type*} [Fintype ι] (G : ι → Type*) [∀ i, Group (G i)] :
    (∀ i, G i) ≃* (∀ i : ↥(Finset.univ : Finset ι), G i) where
  toFun f i := f i.val
  invFun g i := g ⟨i, Finset.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- A finite indexed direct product of finite groups of pairwise coprime orders is CLT if and
only if every factor is CLT. -/
theorem isCLT_pi_iff_of_pairwise_coprime {ι : Type*} [Finite ι] (G : ι → Type*)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    IsCLT (∀ i, G i) ↔ ∀ i, IsCLT (G i) := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [(piUnivMulEquiv G).isCLT_iff,
    isCLT_pi_finset Finset.univ G fun i _ j _ hij ↦ hcop hij]
  exact ⟨fun h i ↦ h ⟨i, Finset.mem_univ i⟩, fun h i ↦ h i.val⟩

end CoprimeProd

/-! ### 3. McLain's Theorem and Structural Criteria -/

section McLain

private lemma comap_normal_prime_card_props {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hN : (Nat.card N).Prime) (K' : Subgroup (G ⧸ N)) :
    let K := K'.comap (QuotientGroup.mk' N)
    let N_K := N.subgroupOf K
    N_K.Normal ∧ Nat.card N_K = Nat.card N ∧ N_K.index = Nat.card K' ∧
      Nat.card K = Nat.card N * Nat.card K' := by
  let q := QuotientGroup.mk' N
  let K := K'.comap q
  let N_K := N.subgroupOf K
  have hNK_le : N ≤ K := (QuotientGroup.ker_mk' N).ge.trans (MonoidHom.ker_le_comap q K')
  have hNK_card : Nat.card N_K = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNK_le).toEquiv
  let f : K →* K' := (q.domRestrict K).codRestrict K' fun x ↦ x.property
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hf_ker : f.ker = N_K := by
    ext x
    exact Subtype.ext_iff.trans (QuotientGroup.eq_one_iff x.val)
  have hK_card : Nat.card K = Nat.card N * Nat.card K' := by
    have hmul := Subgroup.card_ker_mul_card_range f
    rw [hf_ker, hNK_card, f.range_eq_top_of_surjective hf_surj, Subgroup.card_top] at hmul
    exact hmul.symm
  have hNK_idx : N_K.index = Nat.card K' := by
    have hmul := N_K.card_mul_index
    rw [hNK_card, hK_card] at hmul
    exact Nat.mul_left_cancel hN.pos hmul
  exact ⟨Subgroup.normal_subgroupOf, hNK_card, hNK_idx, hK_card⟩

/-- **Prime-order normal extension criterion**: if $N \trianglelefteq G$ has prime order $p$ and
the quotient $G / N$ is CLT, then $G$ is CLT. -/
theorem isCLT_of_normal_prime_card_quotient {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hN : (Nat.card N).Prime) (hQ : IsCLT (G ⧸ N)) :
    IsCLT G := by
  rw [isCLT_iff]
  intro d hd
  let p := Nat.card N
  let q := QuotientGroup.mk' N
  have hcardG : Nat.card G = Nat.card (G ⧸ N) * p := N.card_eq_card_quotient_mul_card_subgroup
  by_cases hpd : p ∣ d
  · obtain ⟨k, rfl⟩ := hpd
    have hk_dvd : k ∣ Nat.card (G ⧸ N) :=
      (Nat.mul_dvd_mul_iff_left hN.pos).mp (mul_comm (Nat.card (G ⧸ N)) p ▸ hcardG ▸ hd)
    obtain ⟨K', hK'⟩ := hQ.exists_subgroup_card hk_dvd
    obtain ⟨_, _, _, hK_card⟩ := comap_normal_prime_card_props N hN K'
    exact ⟨K'.comap q, by rw [hK_card, hK']⟩
  · have hcop_dp : Nat.Coprime d p := (hN.coprime_iff_not_dvd.mpr hpd).symm
    obtain ⟨K', hK'⟩ := hQ.exists_subgroup_card (hcop_dp.dvd_of_dvd_mul_right (hcardG ▸ hd))
    let K := K'.comap q
    let N_K := N.subgroupOf K
    obtain ⟨_, hNK_card, hNK_idx, hK_card⟩ := comap_normal_prime_card_props N hN K'
    have hcop_NK : Nat.Coprime (Nat.card N_K) N_K.index := by
      rw [hNK_card, hNK_idx, hK']; exact hcop_dp.symm
    obtain ⟨H₀, hH₀⟩ := Subgroup.exists_right_complement'_of_coprime hcop_NK
    refine ⟨H₀.map K.subtype, ?_⟩
    rw [Subgroup.card_map_of_injective K.subtype_injective]
    have hmul := hH₀.card_mul_card
    rw [hNK_card, hK_card, hK'] at hmul
    exact Nat.mul_left_cancel hN.pos hmul

/-- **McLain's Theorem**: every finite supersolvable group is CLT. -/
theorem IsSupersolvable.isCLT {G : Type*} [Group G] [Finite G] [Group.IsSupersolvable G] :
    IsCLT G := by
  suffices h : ∀ (n : ℕ) (K : Type _) [Group K] [Finite K] [Group.IsSupersolvable K],
      Nat.card K = n → IsCLT K from
    h (Nat.card G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K _ _ _ hc
    by_cases hsub : Subsingleton K
    · exact isCLT_of_subsingleton K
    have : Nontrivial K := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨N, _, -, hp⟩ :=
      Group.IsSupersolvable.exists_normal_le_prime_card (N := (⊤ : Subgroup K)) top_ne_bot
    have hlt : Nat.card (K ⧸ N) < n := by
      rw [← hc, N.card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
    exact isCLT_of_normal_prime_card_quotient N hp (ih (Nat.card (K ⧸ N)) hlt (K ⧸ N) rfl)

/-- Every finite nilpotent group is CLT. -/
theorem IsNilpotent.isCLT {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G] : IsCLT G :=
  have : Group.IsSupersolvable G := Group.IsSupersolvable.of_finite_of_isNilpotent
  Group.IsSupersolvable.isCLT

/-- Every finite commutative group is CLT. -/
theorem IsCLT.of_isMulCommutative {G : Type*} [Group G] [Finite G] [IsMulCommutative G] :
    IsCLT G :=
  Group.IsNilpotent.isCLT

/-- Every finite cyclic group is CLT. -/
theorem IsCLT.of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G] : IsCLT G :=
  Group.IsSupersolvable.isCLT

end McLain

/-! ### 4. Hall's Converse Theorem and Solvability of CLT Groups -/

section Solvability

private lemma isHallPiSubgroup_compl_of_pComplement {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {H : Subgroup G} (hcop : Nat.Coprime (Nat.card H) p)
    {k : ℕ} (hidx : H.index = p ^ k) :
    H.IsHallPiSubgroup ({p}ᶜ) := by
  rw [Subgroup.isHallPiSubgroup_iff_of_finite]
  refine ⟨isPiGroup_iff_prime_dvd_card.mpr fun q _ hdvd hqp ↦ ?_,
    fun q hq hqp hdvd ↦ ?_⟩
  · subst hqp
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)
  · rw [hidx] at hdvd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))

/-- **Hall's Converse Theorem**: if a finite group $G$ possesses a $p$-complement (a subgroup of
order coprime to $p$ and $p$-power index) for every prime $p$, then $G$ is solvable. -/
theorem isSolvable_of_forall_exists_pComplement {G : Type*} [Group G] [Finite G]
    (hcomp : ∀ p : ℕ, p.Prime →
      ∃ H : Subgroup G, Nat.Coprime (Nat.card H) p ∧ ∃ k : ℕ, H.index = p ^ k) :
    Group.IsSolvable G := by
  refine Group.isSolvable_of_forall_exists_isHallPiSubgroup_compl fun p hp _ ↦ ?_
  obtain ⟨H, hcop, k, hidx⟩ := hcomp p hp
  exact ⟨H, isHallPiSubgroup_compl_of_pComplement hp hcop hidx⟩

/-- Every finite CLT group is solvable. -/
theorem IsCLT.isSolvable {G : Type*} [Group G] [Finite G] (hG : IsCLT G) :
    Group.IsSolvable G := by
  refine isSolvable_of_forall_exists_pComplement fun p hp ↦ ?_
  obtain ⟨H, hH⟩ := hG.exists_subgroup_card (Nat.ordCompl_dvd (Nat.card G) p)
  refine ⟨H, hH ▸ (Nat.coprime_ordCompl hp Nat.card_pos.ne').symm,
    (Nat.card G).factorization p, ?_⟩
  have hmul := hH ▸ H.index_mul_card
  have hprod := (Nat.ordProj_mul_ordCompl_eq_self (Nat.card G) p).symm
  nth_rw 1 [← hmul] at hprod
  exact Nat.mul_right_cancel (Nat.ordCompl_pos p Nat.card_pos.ne') hprod

end Solvability

end Group

/-! ### 5. Concrete CLT and Non-CLT Separation Witnesses -/

section Witnesses

namespace Group

/-- Positive non-abelian witness: $\mathrm{Sym}(3)$ is CLT. -/
theorem isCLT_perm_fin_three : IsCLT (Equiv.Perm (Fin 3)) :=
  IsSupersolvable.isCLT

end Group

namespace alternatingGroup

/-- The alternating group $A_4$ has no subgroup of order $6$ (any index-$2$ subgroup is normal
with abelian quotient, hence contains $V_4 = [A_4, A_4]$ of order $4$). -/
theorem not_exists_subgroup_card_six_fin_four :
    ¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 6 := by
  rintro ⟨H, hH⟩
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four (by simp)
  have hidx2 : H.index = 2 := by
    have hmul := H.card_mul_index; rw [hH, hcardA4] at hmul; omega
  have : H.Normal := Subgroup.normal_of_index_eq_two hidx2
  have hcardQ : Nat.card (alternatingGroup (Fin 4) ⧸ H) = 2 := H.index_eq_card.symm.trans hidx2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (alternatingGroup (Fin 4) ⧸ H) := isCyclic_of_prime_card hcardQ
  have hcomm : commutator (alternatingGroup (Fin 4)) ≤ H :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
  rw [← alternatingGroup.kleinFour_eq_commutator (by simp)] at hcomm
  have hdvd : Nat.card (alternatingGroup.kleinFour (Fin 4)) ∣ Nat.card H :=
    Subgroup.card_dvd_of_le hcomm
  rw [alternatingGroup.kleinFour_card_of_card_eq_four (by simp), hH] at hdvd
  exact absurd hdvd (by decide)

/-- Solvable non-CLT separation witness: $A_4$ is solvable yet not CLT. -/
theorem isSolvable_and_not_isCLT_fin_four :
    Group.IsSolvable (alternatingGroup (Fin 4)) ∧
      ¬ Group.IsCLT (alternatingGroup (Fin 4)) :=
  ⟨inferInstance, not_isCLT_fin_four⟩

private lemma not_isSolvable_alternatingGroup_fin_five :
    ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  intro hsolv
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hcomm : IsMulCommutative (alternatingGroup (Fin 5)) :=
    IsMulCommutative.of_comm (IsSimpleGroup.comm_iff_isSolvable.mpr hsolv)
  let σ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let τ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  exact absurd (mul_comm' σ τ) (by decide)

/-- Non-solvable negative witness: $A_5$ is not CLT (by `Group.IsCLT.isSolvable`). -/
theorem not_isCLT_fin_five : ¬ Group.IsCLT (alternatingGroup (Fin 5)) :=
  fun hCLT ↦ not_isSolvable_alternatingGroup_fin_five hCLT.isSolvable

end alternatingGroup

end Witnesses

end
