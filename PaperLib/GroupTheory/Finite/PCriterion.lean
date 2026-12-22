module

public import PaperLib.GroupTheory.Finite.UpperPSeries
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

import Mathlib.GroupTheory.IndexNormal
import TauCeti.GroupTheory.Perm.FinFour.Matching
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# $p$-Closed Groups, Burnside's $p$-Nilpotency Criterion, and Quaternion $2$-Extensions

This module develops $p$-closed groups (`Group.IsPClosed`), local prime characterizations of finite
nilpotency, Burnside's smallest-prime cyclic Sylow $p$-nilpotency theorem, odd-order centrality on
finite cyclic $2$-groups, coprime commuting cyclic joins, the exact characteristic criterion
$n \neq 2$ for the rotation subgroup `TauCeti.quaternionRotations n` of `QuaternionGroup n`
(together with the index-$2$ normal cyclic subgroup corollary for normal generalized quaternion
$2$-subgroups with odd cyclic complements), and `[Nontrivial]` separation witnesses on
$\mathrm{Sym}(3)$, $\mathrm{Sym}(4)$, $Q_8$, and $Q_{16}$.

## Main declarations

- `Group.IsPClosed`, `Group.isPClosed_def`, `Group.isPClosed_iff`, `MulEquiv.isPClosed_congr`,
  `Group.IsPClosed.of_surjective`, `Group.IsPClosed.quotient`, `Group.IsPClosed.subgroup`,
  `Group.isPClosed_tfae`, `Group.isPClosed_iff_piResidual_le_pCore`,
  `Group.isPClosed_iff_isHallPiSubgroup_pCore`, `Group.isPClosed_iff_forall_sylow_normal`,
  `Group.isPClosed_iff_exists_sylow_normal`: $p$-closed groups and their six-way finite
  characterization.
- `Group.isNilpotent_iff_forall_isPClosed`, `Group.isNilpotent_iff_forall_isPNilpotent`: local
  characterizations of finite nilpotent groups via $p$-closure and $p$-nilpotency across all primes.
- `Sylow.forall_isCyclic_iff_exists`, `Group.isPNilpotent_of_isCyclic_sylow_minFac`,
  `Group.isPNilpotent_two_of_isCyclic_sylow`: Burnside's smallest-prime cyclic Sylow $p$-nilpotency
  criterion and its specialization at $p = 2$.
- `IsPGroup.isPGroup_two_mulAut_of_isCyclic`,
  `Subgroup.le_centralizer_of_isPGroup_two_isCyclic_of_odd_card`,
  `Subgroup.commute_of_isPGroup_two_isCyclic_of_odd_card`,
  `Subgroup.commutator_eq_bot_of_isPGroup_two_isCyclic_of_odd_card`,
  `Subgroup.isMulCommutative_sup_of_commute`, `Subgroup.isCyclic_sup_of_commute_of_coprime`,
  `Subgroup.isMulCommutative_sup_of_isPGroup_two_isCyclic_of_odd_card`,
  `Subgroup.isCyclic_sup_of_isPGroup_two_isCyclic_of_odd_card`: $2$-group automorphisms of finite
  cyclic $2$-groups, odd-order centralizer/commutativity criteria, and cyclic joins.
- `QuaternionGroup.quaternionRotations_eq_zpowers_a_one`, `QuaternionGroup.swapGeneratorsAut`,
  `QuaternionGroup.characteristic_quaternionRotations_iff`,
  `QuaternionGroup.exists_normal_isCyclic_index_two_of_normal_complement`: characteristic rotation
  subgroups of `QuaternionGroup n` ($n \neq 2$), the generator-swapping automorphism of $Q_8$, and
  index-$2$ normal cyclic subgroups of generalized quaternion $2$-extensions.
- `Group.isPClosed_three_and_isPNilpotent_two_perm_fin_three`,
  `Subgroup.piCore_compl_two_perm_fin_four`, `Subgroup.pCore_three_perm_fin_four`,
  `Group.not_isPNilpotent_and_not_isPClosed_perm_fin_four`,
  `QuaternionGroup.not_characteristic_quaternionRotations_two`,
  `QuaternionGroup.characteristic_quaternionRotations_four`: `[Nontrivial]` separation witnesses.

## References

* Georgiana Fasolă, Marius Tărnăuceanu, *Finite groups with large Chermak-Delgado lattices*,
  arXiv:2209.00705 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement Pointwise IsMulCommutative

/-! ### 1. $p$-Closed groups and local characterizations of finite nilpotency -/

namespace Group

/-- A group $G$ is *$p$-closed* (`Group.IsPClosed p G`) if $G / O_p(G)$ is a $p'$-group. -/
def IsPClosed (p : ℕ) (G : Type*) [Group G] : Prop :=
  IsPiGroup ({p}ᶜ : Set ℕ) (G ⧸ Subgroup.pCore p G)

/-- Definitional expansion of `Group.IsPClosed`. -/
theorem isPClosed_def (p : ℕ) (G : Type*) [Group G] :
    IsPClosed p G = IsPiGroup ({p}ᶜ : Set ℕ) (G ⧸ Subgroup.pCore p G) := by rfl

/-- Characterization of `Group.IsPClosed` as `IsPiGroup ({p}ᶜ) (G ⧸ Subgroup.pCore p G)`. -/
@[simp, grind =]
theorem isPClosed_iff (p : ℕ) (G : Type*) [Group G] :
    IsPClosed p G ↔ IsPiGroup ({p}ᶜ : Set ℕ) (G ⧸ Subgroup.pCore p G) := Iff.rfl

end Group

section PClosedFunctorial

variable {p : ℕ} {G H : Type*} [Group G] [Group H]

/-- Every $p$-group is $p$-closed. -/
theorem IsPGroup.isPClosed (hG : IsPGroup p G) : Group.IsPClosed p G := by
  rw [Group.isPClosed_iff]
  have htop : Subgroup.pCore p G = ⊤ := Subgroup.pCore_eq_top_iff.mpr hG
  have : Subsingleton (G ⧸ Subgroup.pCore p G) :=
    htop ▸ (QuotientGroup.subsingleton_quotient_top (G := G))
  exact IsPiGroup.of_subsingleton ({p}ᶜ : Set ℕ) (G ⧸ Subgroup.pCore p G)

/-- Every $p'$-group is $p$-closed. -/
theorem IsPiGroup.isPClosed (hG : IsPiGroup ({p}ᶜ : Set ℕ) G) : Group.IsPClosed p G :=
  hG.to_quotient (Subgroup.pCore p G)

/-- Every $p'$-group is $p$-nilpotent. -/
theorem IsPiGroup.isPNilpotent (hG : IsPiGroup ({p}ᶜ : Set ℕ) G) : Group.IsPNilpotent p G := by
  rw [Group.isPNilpotent_iff_isPGroup_quotient_piCore]
  have htop : Subgroup.piCore ({p}ᶜ : Set ℕ) G = ⊤ :=
    top_le_iff.mp (Subgroup.le_piCore_of_isPiGroup (hG.to_subgroup ⊤))
  have : Subsingleton (G ⧸ Subgroup.piCore ({p}ᶜ : Set ℕ) G) :=
    htop ▸ (QuotientGroup.subsingleton_quotient_top (G := G))
  exact IsPGroup.of_bot.of_surjective
    (QuotientGroup.mk' _ |>.comp (⊥ : Subgroup G).subtype) fun q ↦ ⟨1, Subsingleton.elim _ _⟩

/-- Every $p$-group is $p$-nilpotent. -/
theorem IsPGroup.isPNilpotent (hG : IsPGroup p G) : Group.IsPNilpotent p G :=
  Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr (hG.to_quotient _)

namespace Group

/-- Surjective group homomorphisms preserve $p$-closure. -/
theorem IsPClosed.of_surjective (hG : IsPClosed p G) (f : G →* H)
    (hf : Function.Surjective f) : IsPClosed p H := by
  rw [isPClosed_iff] at hG ⊢
  let OG := Subgroup.pCore p G
  let OH := Subgroup.pCore p H
  have : (OG.map f).Normal := Subgroup.Normal.map inferInstance f hf
  have hmap : OG.map f ≤ OH :=
    Subgroup.le_pCore_of_normal_of_isPGroup ((Subgroup.isPGroup_pCore p G).map f)
  have hker : OG ≤ ((QuotientGroup.mk' OH).comp f).ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← Subgroup.map_le_iff_le_comap]
    exact hmap
  refine hG.of_surjective (QuotientGroup.lift OG _ hker) fun q ↦ ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective OH q
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨QuotientGroup.mk' OG x, rfl⟩

/-- Every quotient $G / N$ of a $p$-closed group $G$ is $p$-closed. -/
theorem IsPClosed.quotient (hG : IsPClosed p G) (N : Subgroup G) [N.Normal] :
    IsPClosed p (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Every subgroup $K$ of a $p$-closed group $G$ is $p$-closed. -/
theorem IsPClosed.subgroup (hG : IsPClosed p G) (K : Subgroup G) : IsPClosed p K := by
  rw [isPClosed_iff] at hG ⊢
  let O := Subgroup.pCore p G
  let OK := Subgroup.pCore p K
  have : (O.subgroupOf K).Normal := Subgroup.normal_subgroupOf
  let ι : ↥(O.subgroupOf K) →* O := ⟨⟨fun x ↦ ⟨x.val.val, x.property⟩, rfl⟩, fun _ _ ↦ rfl⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : O ↦ (z : G)) h))
  have hP_sub : IsPGroup p ↥(O.subgroupOf K) :=
    (Subgroup.isPGroup_pCore p G).of_injective ι hι_inj
  have hle : O.subgroupOf K ≤ OK := Subgroup.le_pCore_of_normal_of_isPGroup hP_sub
  let φ : K →* G ⧸ O := (QuotientGroup.mk' O).comp K.subtype
  have hφ_ker : φ.ker = O.subgroupOf K := by ext x; exact QuotientGroup.eq_one_iff (x : G)
  have hQ_sub : IsPiGroup ({p}ᶜ : Set ℕ) (K ⧸ O.subgroupOf K) :=
    (hG.to_subgroup φ.range).of_equiv
      ((QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
        (QuotientGroup.quotientKerEquivRange φ)).symm
  refine hQ_sub.of_surjective
    (QuotientGroup.map (O.subgroupOf K) OK (MonoidHom.id K) (show O.subgroupOf K ≤ _ from hle))
    fun q ↦ ?_
  obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective OK q
  exact ⟨QuotientGroup.mk' (O.subgroupOf K) k, rfl⟩

end Group

/-- Group isomorphisms preserve $p$-closure. -/
theorem MulEquiv.isPClosed_congr (e : G ≃* H) : Group.IsPClosed p G ↔ Group.IsPClosed p H :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

end PClosedFunctorial

namespace Group

section PClosedFinite

variable {p : ℕ} {G : Type*} [Group G] [Finite G]

/-- In a finite group $G$, $G$ is $p$-closed iff $O^{p'}(G) \le O_p(G)$. -/
theorem isPClosed_iff_piResidual_le_pCore :
    IsPClosed p G ↔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G ≤ Subgroup.pCore p G :=
  (Subgroup.piResidual_le_iff_isPiGroup_quotient (π := ({p}ᶜ : Set ℕ))
    (N := Subgroup.pCore p G)).symm

/-- **Six-way characterization of finite $p$-closed groups** at a prime $p$. -/
theorem isPClosed_tfae (hp : p.Prime) :
    List.TFAE
      [IsPClosed p G,
       IsPiGroup ({p}ᶜ : Set ℕ) (G ⧸ Subgroup.pCore p G),
       Subgroup.piResidual ({p}ᶜ : Set ℕ) G ≤ Subgroup.pCore p G,
       (Subgroup.pCore p G).IsHallPiSubgroup {p},
       ∀ P : Sylow p G, (P : Subgroup G).Normal,
       ∃ P : Sylow p G, (P : Subgroup G).Normal] := by
  have : Fact p.Prime := ⟨hp⟩
  let O := Subgroup.pCore p G
  tfae_have 1 ↔ 2 := isPClosed_iff p G
  tfae_have 2 ↔ 3 := (Subgroup.piResidual_le_iff_isPiGroup_quotient (N := O)).symm
  tfae_have 2 → 4 := fun hQ ↦ by
    rw [Subgroup.isHallPiSubgroup_iff_of_finite]
    refine ⟨isPiGroup_singleton_iff_isPGroup.mpr (Subgroup.isPGroup_pCore p G),
      fun q hq hqp hdvd ↦ ?_⟩
    rw [O.index_eq_card] at hdvd
    exact (isPiGroup_iff_prime_dvd_card.mp hQ q hq hdvd) (Set.mem_singleton_iff.mp hqp ▸ rfl)
  tfae_have 4 → 5 := fun hHall P ↦ by
    have hP_hall : (P : Subgroup G).IsHallPiSubgroup {p} :=
      Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩
    have hO_le : O ≤ (P : Subgroup G) := by
      rw [show O = Subgroup.pCore p G from rfl, Subgroup.pCore_eq_normalCore_sylow P]
      exact (P : Subgroup G).normalCore_le
    have hO_eq : O = (P : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge hO_le (hP_hall.natCard_eq hHall).le
    exact hO_eq ▸ inferInstance
  tfae_have 5 → 6 := fun hall ↦
    let ⟨P₀⟩ : Nonempty (Sylow p G) := inferInstance
    ⟨P₀, hall P₀⟩
  tfae_have 6 → 2 := by
    rintro ⟨P, hP_norm⟩
    have hle : (P : Subgroup G) ≤ O := Subgroup.le_pCore_of_normal_of_isPGroup P.isPGroup
    have hdvd_idx : O.index ∣ (P : Subgroup G).index := Subgroup.index_dvd_of_le hle
    refine isPiGroup_iff_prime_dvd_card.mpr fun q _ hdvd hqp ↦ P.not_dvd_index ?_
    rw [← O.index_eq_card, Set.mem_singleton_iff.mp hqp] at hdvd
    exact hdvd.trans hdvd_idx
  tfae_finish

/-- For finite $G$ and prime $p$, $G$ is $p$-closed iff $O_p(G)$ is a Hall $\{p\}$-subgroup. -/
theorem isPClosed_iff_isHallPiSubgroup_pCore (hp : p.Prime) :
    IsPClosed p G ↔ (Subgroup.pCore p G).IsHallPiSubgroup {p} :=
  (isPClosed_tfae (G := G) hp).out 1 4

/-- For finite $G$ and prime $p$, $G$ is $p$-closed iff every Sylow $p$-subgroup is normal. -/
theorem isPClosed_iff_forall_sylow_normal (hp : p.Prime) :
    IsPClosed p G ↔ ∀ P : Sylow p G, (P : Subgroup G).Normal :=
  (isPClosed_tfae (G := G) hp).out 1 5

/-- For finite $G$ and prime $p$, $G$ is $p$-closed iff some Sylow $p$-subgroup is normal. -/
theorem isPClosed_iff_exists_sylow_normal (hp : p.Prime) :
    IsPClosed p G ↔ ∃ P : Sylow p G, (P : Subgroup G).Normal :=
  (isPClosed_tfae (G := G) hp).out 1 6

/-- A finite group $G$ is nilpotent if and only if $G$ is $p$-closed for every prime $p$. -/
theorem isNilpotent_iff_forall_isPClosed :
    IsNilpotent G ↔ ∀ p : ℕ, p.Prime → IsPClosed p G := by
  refine ⟨fun hnil p hp ↦ ?_, fun hall ↦ ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    refine (isPClosed_iff_forall_sylow_normal hp).mpr fun P ↦ ?_
    exact (Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩).normal_of_isNilpotent
  · rw [← Subgroup.fittingSubgroup_eq_top_iff]
    let F := Subgroup.fittingSubgroup G
    suffices hcard : Nat.card G ≤ Nat.card F from Subgroup.eq_top_of_le_card F hcard
    apply Nat.le_of_dvd Nat.card_pos
    rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne']
    intro p
    by_cases hfp : (Nat.card G).factorization p = 0
    · simp [hfp]
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have : (P : Subgroup G).Normal := (isPClosed_iff_forall_sylow_normal hp).mp (hall p hp) P
    have hPF : (P : Subgroup G) ≤ F :=
      (Subgroup.le_pCore_of_normal_of_isPGroup P.isPGroup).trans Subgroup.pCore_le_fittingSubgroup
    have hdvd : p ^ (Nat.card G).factorization p ∣ Nat.card F :=
      P.card_eq_multiplicity ▸ Subgroup.card_dvd_of_le hPF
    exact (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd

/-- A finite group $G$ is nilpotent if and only if $G$ is $p$-nilpotent for every prime $p$. -/
theorem isNilpotent_iff_forall_isPNilpotent :
    IsNilpotent G ↔ ∀ p : ℕ, p.Prime → IsPNilpotent p G := by
  refine ⟨fun hnil p hp ↦ ?_, fun hall ↦ isNilpotent_iff_forall_isPClosed.mpr fun p hp ↦ ?_⟩
  · exact (isPNilpotent_iff_isHallPiSubgroup_piCore hp).mpr
      (Subgroup.isHallPiSubgroup_piCore_of_isNilpotent ({p}ᶜ : Set ℕ) G)
  · have : Fact p.Prime := ⟨hp⟩
    refine (isPClosed_iff_forall_sylow_normal hp).mpr fun P ↦ ?_
    let M : Subgroup G := ⨅ (q : ℕ) (_ : q.Prime ∧ q ≠ p), Subgroup.piCore ({q}ᶜ : Set ℕ) G
    have : M.Normal :=
      ⟨fun x hx g ↦ by
        simp only [M, Subgroup.mem_iInf] at hx ⊢
        exact fun q hq ↦ (Subgroup.instNormalPiCore ({q}ᶜ : Set ℕ) G).conj_mem x (hx q hq) g⟩
    have hPM : (P : Subgroup G) ≤ M := by
      refine le_iInf₂ fun q ⟨hq, hqp⟩ ↦ ?_
      have : Fact q.Prime := ⟨hq⟩
      let Oq := Subgroup.piCore ({q}ᶜ : Set ℕ) G
      have hQ_q : IsPiGroup {q} (G ⧸ Oq) :=
        isPiGroup_singleton_iff_isPGroup.mpr
          (isPNilpotent_iff_isPGroup_quotient_piCore.mp (hall q hq))
      have hP_p : IsPiGroup {p} ((P : Subgroup G).map (QuotientGroup.mk' Oq)) :=
        (isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup).map (QuotientGroup.mk' Oq)
      have hsub : Subsingleton ↥((P : Subgroup G).map (QuotientGroup.mk' Oq)) :=
        IsPiGroup.subsingleton_of_disjoint (Set.disjoint_singleton.mpr hqp.symm)
          hP_p (hQ_q.to_subgroup _)
      have hbot : (P : Subgroup G).map (QuotientGroup.mk' Oq) = ⊥ :=
        eq_bot_iff.mpr fun y hy ↦ Subgroup.mem_bot.mpr (congrArg Subtype.val (hsub.elim ⟨y, hy⟩ 1))
      rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
    have hM_p : IsPGroup p M := by
      refine isPiGroup_singleton_iff_isPGroup.mp
        (isPiGroup_iff_prime_dvd_card.mpr fun r hr hdvd ↦ ?_)
      by_contra hrp
      have hle : M ≤ Subgroup.piCore ({r}ᶜ : Set ℕ) G :=
        iInf₂_le r ⟨hr, Set.mem_singleton_iff.not.mp hrp⟩
      have hM_r : IsPiGroup ({r}ᶜ : Set ℕ) M :=
        (Subgroup.isPiGroup_piCore ({r}ᶜ : Set ℕ) G).to_le hle
      exact (isPiGroup_iff_prime_dvd_card.mp hM_r r hr hdvd) rfl
    have hMP : M ≤ (P : Subgroup G) :=
      (Subgroup.le_pCore_of_normal_of_isPGroup hM_p).trans
        (Subgroup.pCore_eq_normalCore_sylow P ▸ (P : Subgroup G).normalCore_le)
    exact le_antisymm hMP hPM ▸ ‹M.Normal›

end PClosedFinite

end Group

/-! ### 2. Burnside's smallest-prime cyclic Sylow criterion and cyclic $2$-group centrality -/

namespace Sylow

/-- In finite $G$ at prime $p$, all Sylow $p$-subgroups are cyclic iff one is cyclic. -/
theorem forall_isCyclic_iff_exists {p : ℕ} {G : Type*} [Group G] [Finite G] (hp : p.Prime) :
    (∀ P : Sylow p G, IsCyclic P) ↔ ∃ P : Sylow p G, IsCyclic P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P₀⟩ : Nonempty (Sylow p G) := inferInstance
  refine ⟨fun h ↦ ⟨P₀, h P₀⟩, fun ⟨P, hP⟩ Q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
  exact isCyclic_of_surjective _ (P.equivSMul g).surjective

end Sylow

namespace Group

/-- **Burnside's smallest-prime cyclic Sylow theorem**: if $p$ is a prime less than or equal to
every prime divisor of $|G|$ and $G$ has a cyclic Sylow $p$-subgroup, then $G$ is $p$-nilpotent. -/
theorem isPNilpotent_of_isCyclic_sylow_minFac {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (hmin : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q)
    (hcyc : ∃ P : Sylow p G, IsCyclic P) : IsPNilpotent p G := by
  by_cases hdvd : p ∣ Nat.card G
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, hP⟩ := hcyc
    have hn1 : Nat.card G ≠ 1 := fun h1 ↦ hp.not_dvd_one (h1 ▸ hdvd)
    have hminFac : (Nat.card G).minFac = p :=
      le_antisymm (Nat.minFac_le_of_dvd hp.two_le hdvd)
        (hmin _ (Nat.minFac_prime hn1) (Nat.minFac_dvd (Nat.card G)))
    let hcent := hP.normalizer_le_centralizer hminFac
    let K := (MonoidHom.transferSylow P hcent).ker
    have hcomp : K.IsComplement' P := hP.isComplement' hminFac
    have hndvd : ¬ p ∣ Nat.card K := MonoidHom.not_dvd_card_ker_transferSylow P hcent
    have hK_pi : IsPiGroup ({p}ᶜ : Set ℕ) K :=
      isPiGroup_iff_prime_dvd_card.mpr fun q _ hqK hqp ↦
        hndvd (by rwa [Set.mem_singleton_iff.mp hqp] at hqK)
    obtain ⟨hK_eq, hK_p⟩ := eq_piCore_of_normal_of_isComplement'_sylow hp hK_pi hcomp
    exact isPNilpotent_iff_isPGroup_quotient_piCore.mpr
      (hK_p.of_equiv (QuotientGroup.quotientMulEquivOfEq hK_eq))
  · exact (isPiGroup_iff_prime_dvd_card.mpr fun q _ hqG hqp ↦
      hdvd (by rwa [Set.mem_singleton_iff.mp hqp] at hqG)).isPNilpotent

/-- Every finite group with a cyclic Sylow $2$-subgroup is $2$-nilpotent. -/
theorem isPNilpotent_two_of_isCyclic_sylow {G : Type*} [Group G] [Finite G]
    (hcyc : ∃ P : Sylow 2 G, IsCyclic P) : IsPNilpotent 2 G :=
  isPNilpotent_of_isCyclic_sylow_minFac Nat.prime_two (fun _ hq _ ↦ hq.two_le) hcyc

end Group

/-- The automorphism group `MulAut A` of a finite cyclic $2$-group $A$ is a $2$-group. -/
theorem IsPGroup.isPGroup_two_mulAut_of_isCyclic {A : Type*} [Group A] [Finite A] [IsCyclic A]
    (hA : IsPGroup 2 A) : IsPGroup 2 (MulAut A) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hA
  rcases eq_or_ne k 0 with rfl | hk0
  · refine IsPGroup.of_card (n := 0) ?_
    rw [IsCyclic.card_mulAut A, hk, pow_zero, Nat.totient_one]
  · refine IsPGroup.of_card (n := k - 1) ?_
    rw [IsCyclic.card_mulAut A, hk, Nat.totient_prime_pow Nat.prime_two (Nat.pos_of_ne_zero hk0)]
    simp

namespace Subgroup

section CyclicTwoGroupCentrality

variable {G : Type*} [Group G]

/-- Any finite subgroup $H \le N_G(A)$ of odd cardinality normalizing a finite cyclic $2$-subgroup
$A \le G$ centralizes $A$. -/
theorem le_centralizer_of_isPGroup_two_isCyclic_of_odd_card {A H : Subgroup G}
    [Finite A] [Finite H] [IsCyclic A] (hA : IsPGroup 2 A) (hH : Odd (Nat.card H))
    (hnorm : H ≤ normalizer A) : H ≤ centralizer (A : Set G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : H →* MulAut A := A.normalizerMonoidHom.comp (inclusion hnorm)
  have hH_pi : IsPiGroup ({2}ᶜ : Set ℕ) H :=
    isPiGroup_iff_prime_dvd_card.mpr fun q _ hqH hq2 ↦
      hH.not_two_dvd_nat (by rwa [Set.mem_singleton_iff.mp hq2] at hqH)
  have hrange_two : IsPiGroup {2} φ.range :=
    (isPiGroup_singleton_iff_isPGroup.mpr hA.isPGroup_two_mulAut_of_isCyclic).to_subgroup φ.range
  have hrange_odd : IsPiGroup ({2}ᶜ : Set ℕ) φ.range :=
    hH_pi.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hsub : Subsingleton φ.range :=
    IsPiGroup.subsingleton_of_disjoint disjoint_compl_right hrange_two hrange_odd
  intro h hh
  have hφ1 : φ ⟨h, hh⟩ = 1 :=
    congrArg Subtype.val (hsub.elim ⟨φ ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩⟩ 1)
  have hker : (⟨h, hnorm hh⟩ : normalizer A) ∈ A.normalizerMonoidHom.ker := hφ1
  rwa [A.normalizerMonoidHom_ker, mem_subgroupOf] at hker

/-- Every element of a finite cyclic $2$-subgroup $A \le G$ commutes with every element of an
odd-order subgroup $H \le N_G(A)$. -/
theorem commute_of_isPGroup_two_isCyclic_of_odd_card {A H : Subgroup G}
    [Finite A] [Finite H] [IsCyclic A] (hA : IsPGroup 2 A) (hH : Odd (Nat.card H))
    (hnorm : H ≤ normalizer A) {a h : G} (ha : a ∈ A) (hh : h ∈ H) : Commute a h :=
  mem_centralizer_iff.mp
    (le_centralizer_of_isPGroup_two_isCyclic_of_odd_card hA hH hnorm hh) a ha

/-- The commutator subgroup $\⁅A, H⁆$ of a finite cyclic $2$-subgroup $A \le G$ with an odd-order
subgroup $H \le N_G(A)$ is trivial. -/
theorem commutator_eq_bot_of_isPGroup_two_isCyclic_of_odd_card {A H : Subgroup G}
    [Finite A] [Finite H] [IsCyclic A] (hA : IsPGroup 2 A) (hH : Odd (Nat.card H))
    (hnorm : H ≤ normalizer A) : ⁅A, H⁆ = ⊥ := by
  rw [← le_bot_iff, commutator_le]
  intro a ha h hh
  rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact (commute_of_isPGroup_two_isCyclic_of_odd_card hA hH hnorm ha hh).eq

private def commutingSupMulHom {A H : Subgroup G}
    (hcomm : ∀ a ∈ A, ∀ h ∈ H, Commute a h) : A × H →* ↥(A ⊔ H) where
  toFun x := ⟨(x.1 : G) * (x.2 : G),
    mul_mem ((le_sup_left : A ≤ A ⊔ H) x.1.property) ((le_sup_right : H ≤ A ⊔ H) x.2.property)⟩
  map_one' := Subtype.ext (mul_one 1)
  map_mul' x y := Subtype.ext <| by
    change ((x.1 : G) * (y.1 : G)) * ((x.2 : G) * (y.2 : G)) =
      ((x.1 : G) * (x.2 : G)) * ((y.1 : G) * (y.2 : G))
    rw [mul_assoc (x.1 : G), ← mul_assoc (y.1 : G), (hcomm y.1 y.1.property x.2 x.2.property).eq,
      mul_assoc (x.2 : G), mul_assoc]

private lemma commutingSupMulHom_surjective {A H : Subgroup G}
    (hcomm : ∀ a ∈ A, ∀ h ∈ H, Commute a h) :
    Function.Surjective (commutingSupMulHom hcomm) := by
  let ψ : A × H →* G := (A ⊔ H).subtype.comp (commutingSupMulHom hcomm)
  have hle : A ⊔ H ≤ ψ.range := sup_le
    (fun a ha ↦ ⟨(⟨a, ha⟩, 1), by change (a * 1 : G) = a; exact mul_one a⟩)
    (fun h hh ↦ ⟨(1, ⟨h, hh⟩), by change (1 * h : G) = h; exact one_mul h⟩)
  rintro ⟨g, hg⟩
  obtain ⟨x, hx⟩ := hle hg
  exact ⟨x, Subtype.ext hx⟩

/-- If $A, H \le G$ are commutative subgroups whose elements pairwise commute, then $A \sqcup H$ is
commutative. -/
theorem isMulCommutative_sup_of_commute {A H : Subgroup G} [IsMulCommutative A]
    [IsMulCommutative H] (hcomm : ∀ a ∈ A, ∀ h ∈ H, Commute a h) :
    IsMulCommutative ↥(A ⊔ H) := by
  refine ⟨⟨fun u v ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := commutingSupMulHom_surjective hcomm u
  obtain ⟨y, rfl⟩ := commutingSupMulHom_surjective hcomm v
  have hxy : x * y = y * x := Prod.ext (mul_comm' x.1 y.1) (mul_comm' x.2 y.2)
  rw [← map_mul, hxy, map_mul]

/-- **Coprime commuting cyclic join**: if $A, H \le G$ are cyclic subgroups whose elements pairwise
commute and `(Nat.card A).Coprime (Nat.card H)`, then $A \sqcup H$ is cyclic. -/
theorem isCyclic_sup_of_commute_of_coprime {A H : Subgroup G} [IsCyclic A] [IsCyclic H]
    (hcomm : ∀ a ∈ A, ∀ h ∈ H, Commute a h) (hcop : (Nat.card A).Coprime (Nat.card H)) :
    IsCyclic ↥(A ⊔ H) := by
  have : IsCyclic (A × H) := Group.isCyclic_prod_iff.mpr ⟨‹_›, ‹_›, hcop⟩
  exact isCyclic_of_surjective (commutingSupMulHom hcomm) (commutingSupMulHom_surjective hcomm)

/-- If $A \le G$ is a finite cyclic $2$-subgroup and $H \le N_G(A)$ is a finite commutative
subgroup of odd cardinality, then $A \sqcup H$ is commutative. -/
theorem isMulCommutative_sup_of_isPGroup_two_isCyclic_of_odd_card {A H : Subgroup G}
    [Finite A] [Finite H] [IsCyclic A] [IsMulCommutative H] (hA : IsPGroup 2 A)
    (hH : Odd (Nat.card H)) (hnorm : H ≤ normalizer A) : IsMulCommutative ↥(A ⊔ H) :=
  isMulCommutative_sup_of_commute fun _ ha _ hh ↦
    commute_of_isPGroup_two_isCyclic_of_odd_card hA hH hnorm ha hh

/-- If $A \le G$ is a finite cyclic $2$-subgroup and $H \le N_G(A)$ is a finite cyclic subgroup of
odd cardinality, then $A \sqcup H$ is cyclic. -/
theorem isCyclic_sup_of_isPGroup_two_isCyclic_of_odd_card {A H : Subgroup G}
    [Finite A] [Finite H] [IsCyclic A] [IsCyclic H] (hA : IsPGroup 2 A)
    (hH : Odd (Nat.card H)) (hnorm : H ≤ normalizer A) : IsCyclic ↥(A ⊔ H) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hA
  have hcop : (Nat.card A).Coprime (Nat.card H) :=
    hk ▸ (Nat.prime_two.coprime_iff_not_dvd.mpr hH.not_two_dvd_nat).pow_left k
  exact isCyclic_sup_of_commute_of_coprime
    (fun _ ha _ hh ↦ commute_of_isPGroup_two_isCyclic_of_odd_card hA hH hnorm ha hh) hcop

end CyclicTwoGroupCentrality

end Subgroup

/-! ### 3. Characteristic rotation subgroups of `QuaternionGroup n` and $2$-extensions -/

namespace QuaternionGroup

/-- For every $n \in \mathbb{N}$, the rotation subgroup `TauCeti.quaternionRotations n` is generated
by `a 1`. -/
theorem quaternionRotations_eq_zpowers_a_one (n : ℕ) :
    TauCeti.quaternionRotations n = Subgroup.zpowers (a 1) := by
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations 1))
  obtain ⟨i, rfl⟩ := TauCeti.mem_quaternionRotations_iff.mp hg
  refine Subgroup.mem_zpowers_iff.mpr ⟨ZMod.cast i, ?_⟩
  have hz : ∀ z : ℤ, (a 1 : QuaternionGroup n) ^ z = a (z : ZMod (2 * n)) := fun z ↦ by
    cases z with
    | ofNat m => simp
    | negSucc m =>
      rw [zpow_negSucc, a_one_pow]
      refine inv_eq_of_mul_eq_one_right ?_
      rw [a_mul_a, show ((m + 1 : ℕ) : ZMod (2 * n)) + (Int.negSucc m : ZMod (2 * n)) = 0 by
        push_cast; ring, a_zero]
  rw [hz, ZMod.intCast_zmod_cast]

private def swapGeneratorsFun : QuaternionGroup 2 → QuaternionGroup 2
  | a i => (xa 0 : QuaternionGroup 2) ^ i.val
  | xa i => a 1 * (xa 0 : QuaternionGroup 2) ^ i.val

/-- The involutive outer automorphism of `QuaternionGroup 2` ($Q_8$) swapping `a 1` and `xa 0`. -/
def swapGeneratorsAut : MulAut (QuaternionGroup 2) where
  toFun := swapGeneratorsFun
  invFun := swapGeneratorsFun
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- Evaluation formula for `QuaternionGroup.swapGeneratorsAut` on rotations `a i`. -/
theorem swapGeneratorsAut_def_a (i : ZMod (2 * 2)) :
    swapGeneratorsAut (a i) = (xa 0 : QuaternionGroup 2) ^ i.val := by rfl

/-- Evaluation formula for `QuaternionGroup.swapGeneratorsAut` on non-rotations `xa i`. -/
theorem swapGeneratorsAut_def_xa (i : ZMod (2 * 2)) :
    swapGeneratorsAut (xa i) = a 1 * (xa 0 : QuaternionGroup 2) ^ i.val := by rfl

/-- `QuaternionGroup.swapGeneratorsAut` sends the rotation generator `a 1` to `xa 0`. -/
@[simp, grind =]
theorem swapGeneratorsAut_a_one : swapGeneratorsAut (a 1) = xa 0 := by decide

/-- `QuaternionGroup.swapGeneratorsAut` sends the generator `xa 0` to `a 1`. -/
@[simp, grind =]
theorem swapGeneratorsAut_xa_zero : swapGeneratorsAut (xa 0) = a 1 := by decide

/-- `QuaternionGroup.swapGeneratorsAut` is self-inverse. -/
@[simp, grind =]
theorem swapGeneratorsAut_symm : swapGeneratorsAut.symm = swapGeneratorsAut := by rfl

/-- Applying `QuaternionGroup.swapGeneratorsAut` twice is the identity on `QuaternionGroup 2`. -/
@[simp, grind =]
theorem swapGeneratorsAut_apply_apply (g : QuaternionGroup 2) :
    swapGeneratorsAut (swapGeneratorsAut g) = g :=
  swapGeneratorsAut.symm_apply_apply g

/-- Whenever $n \neq 2$, the rotation subgroup `TauCeti.quaternionRotations n` is characteristic in
`QuaternionGroup n`. -/
theorem characteristic_quaternionRotations_of_ne_two {n : ℕ} (hn : n ≠ 2) :
    (TauCeti.quaternionRotations n).Characteristic := by
  refine Subgroup.characteristic_iff_comap_le.mpr fun ϕ g hg ↦ ?_
  have himg : ∀ ψ : MulAut (QuaternionGroup n), ψ (a 1) ∈ TauCeti.quaternionRotations n := by
    intro ψ
    rcases hψ : ψ (a 1) with j | j
    · exact TauCeti.a_mem_quaternionRotations j
    · exfalso
      have hord : 2 * n = orderOf (xa j : QuaternionGroup n) := by
        rw [← orderOf_a_one (n := n), ← MulEquiv.orderOf_eq ψ (a 1), hψ]
      rcases eq_or_ne n 0 with rfl | hn0
      · have hpos : 0 < orderOf (xa j : QuaternionGroup 0) :=
          orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, xa_pow_four j⟩)
        omega
      · have : NeZero n := ⟨hn0⟩
        rw [orderOf_xa] at hord
        omega
  have hmap : (TauCeti.quaternionRotations n).map ϕ.symm.toMonoidHom ≤
      TauCeti.quaternionRotations n := by
    rw [quaternionRotations_eq_zpowers_a_one n, MonoidHom.map_zpowers,
      ← quaternionRotations_eq_zpowers_a_one n, Subgroup.zpowers_le]
    exact himg ϕ.symm
  exact hmap ⟨ϕ g, hg, ϕ.symm_apply_apply g⟩

/-- In `QuaternionGroup 2` ($Q_8$), the rotation subgroup `TauCeti.quaternionRotations 2` is not
characteristic. -/
theorem not_characteristic_quaternionRotations_two :
    ¬ (TauCeti.quaternionRotations 2).Characteristic := by
  intro hchar
  have hmem : swapGeneratorsAut (a 1) ∈ TauCeti.quaternionRotations 2 :=
    Subgroup.characteristic_iff_comap_le.mp hchar swapGeneratorsAut.symm (by simp)
  rw [swapGeneratorsAut_a_one] at hmem
  exact TauCeti.xa_notMem_quaternionRotations 0 hmem

/-- **Characteristic criterion for the rotation subgroup of `QuaternionGroup n`**:
`TauCeti.quaternionRotations n` is characteristic in `QuaternionGroup n` iff $n \neq 2$. -/
@[simp, grind =]
theorem characteristic_quaternionRotations_iff (n : ℕ) :
    (TauCeti.quaternionRotations n).Characteristic ↔ n ≠ 2 :=
  ⟨fun h hn ↦ not_characteristic_quaternionRotations_two (hn ▸ h),
    characteristic_quaternionRotations_of_ne_two⟩

/-- Positive nontrivial witness on $Q_{16}$ (`QuaternionGroup 4`): `TauCeti.quaternionRotations 4`
is characteristic in `QuaternionGroup 4`. -/
theorem characteristic_quaternionRotations_four :
    (TauCeti.quaternionRotations 4).Characteristic :=
  characteristic_quaternionRotations_of_ne_two (by decide)

/-- **Normal generalized quaternion $2$-subgroup with odd cyclic complement**: if
$R \trianglelefteq G$ is a normal $2$-subgroup isomorphic to `QuaternionGroup n` with $n \neq 2$
(for instance $n \ge 3$) and $H \le G$ is a cyclic subgroup of odd order complementing $R$ in a
finite group $G$, then $G$ possesses a normal cyclic subgroup $C$ of index $2$. -/
theorem exists_normal_isCyclic_index_two_of_normal_complement {G : Type*} [Group G] [Finite G]
    {R H : Subgroup G} [R.Normal] [IsCyclic H] {n : ℕ} (hcomp : R.IsComplement' H)
    (hH_odd : Odd (Nat.card H)) (e : R ≃* QuaternionGroup n) (hn : n ≠ 2)
    (hR_two : IsPGroup 2 R) :
    ∃ C : Subgroup G, C.Normal ∧ IsCyclic C ∧ C.index = 2 := by
  let A₀ : Subgroup R := (TauCeti.quaternionRotations n).comap e.toMonoidHom
  have : A₀.Characteristic := by
    refine Subgroup.characteristic_iff_comap_le.mpr fun ψ x hx ↦ ?_
    let ψ' : MulAut (QuaternionGroup n) := e.symm.trans (ψ.trans e)
    have hchar := Subgroup.characteristic_iff_comap_le.mp
      (characteristic_quaternionRotations_of_ne_two hn) ψ'
    exact hchar (by simpa [A₀, ψ', Subgroup.mem_comap] using hx)
  let A : Subgroup G := A₀.map R.subtype
  have : A.Normal := ConjAct.normal_of_characteristic_of_normal
  have hAR : A ≤ R := Subgroup.map_subtype_le A₀
  have hA_two : IsPGroup 2 A := hR_two.to_le hAR
  let eA₀ : A₀ ≃* TauCeti.quaternionRotations n :=
    (e.subgroupMap A₀).trans (MulEquiv.subgroupCongr
      (Subgroup.map_comap_eq_self_of_surjective e.surjective (TauCeti.quaternionRotations n)))
  let eA : A₀ ≃* A := A₀.equivMapOfInjective R.subtype R.subtype_injective
  have : IsCyclic A := isCyclic_of_surjective _ (eA₀.symm.trans eA).surjective
  let C : Subgroup G := A ⊔ H
  have hC_cyc : IsCyclic C :=
    Subgroup.isCyclic_sup_of_isPGroup_two_isCyclic_of_odd_card hA_two hH_odd
      Subgroup.le_normalizer_of_normal
  have hcomm : ∀ a ∈ A, ∀ h ∈ H, Commute a h := fun _ ha _ hh ↦
    Subgroup.commute_of_isPGroup_two_isCyclic_of_odd_card hA_two hH_odd
      Subgroup.le_normalizer_of_normal ha hh
  have hdisj : Disjoint A H := hcomp.disjoint.mono_left hAR
  have hμ_bij : Function.Bijective (Subgroup.commutingSupMulHom hcomm) := by
    refine ⟨fun x y hxy ↦ ?_, Subgroup.commutingSupMulHom_surjective hcomm⟩
    have hval : (x.1 : G) * (x.2 : G) = (y.1 : G) * (y.2 : G) := congrArg Subtype.val hxy
    have heq : ((y.1 : G)⁻¹ * (x.1 : G)) = (y.2 : G) * (x.2 : G)⁻¹ := by
      calc (y.1 : G)⁻¹ * (x.1 : G)
          = (y.1 : G)⁻¹ * ((x.1 : G) * (x.2 : G)) * (x.2 : G)⁻¹ := by group
        _ = (y.1 : G)⁻¹ * ((y.1 : G) * (y.2 : G)) * (x.2 : G)⁻¹ := by rw [hval]
        _ = (y.2 : G) * (x.2 : G)⁻¹ := by group
    have hmemA : (y.1 : G)⁻¹ * (x.1 : G) ∈ A := A.mul_mem (A.inv_mem y.1.property) x.1.property
    have hmemH : (y.1 : G)⁻¹ * (x.1 : G) ∈ H :=
        heq ▸ H.mul_mem y.2.property (H.inv_mem x.2.property)
    have h1A : (y.1 : G)⁻¹ * (x.1 : G) = 1 := Subgroup.disjoint_def.mp hdisj hmemA hmemH
    have h1H : (y.2 : G) * (x.2 : G)⁻¹ = 1 := heq.symm.trans h1A
    exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp h1A).symm)
      (Subtype.ext (mul_inv_eq_one.mp h1H).symm)
  have hcardC : Nat.card C = Nat.card A * Nat.card H := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hμ_bij), Nat.card_prod]
  have hA₀_idx : A₀.index = 2 := by
    rw [Subgroup.index_comap_of_surjective (TauCeti.quaternionRotations n) e.surjective,
      TauCeti.index_quaternionRotations]
  have hcardR : Nat.card R = Nat.card A * 2 := by
    rw [← Nat.card_congr eA.toEquiv, ← hA₀_idx, A₀.card_mul_index]
  have hcardG : Nat.card G = Nat.card R * Nat.card H := by
    rw [Nat.card_congr hcomp.equiv, Nat.card_prod]; rfl
  have hC_idx : C.index = 2 := by
    have hm := C.card_mul_index
    rw [hcardG, hcardR, hcardC] at hm
    have hpos : 0 < Nat.card A * Nat.card H := Nat.mul_pos Nat.card_pos Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
  exact ⟨C, Subgroup.normal_of_index_eq_two hC_idx, hC_cyc, hC_idx⟩

end QuaternionGroup

/-! ### 4. Domain-authentic `[Nontrivial]` separation witnesses -/

section ConcreteWitnesses

/-- $\mathrm{Sym}(3)$ is $3$-closed ($O_3(\mathrm{Sym}(3)) = A_3$ has $3'$-quotient). -/
theorem Group.isPClosed_three_perm_fin_three :
    Group.IsPClosed 3 (Equiv.Perm (Fin 3)) := by
  rw [Group.isPClosed_iff_piResidual_le_pCore]
  have hA3_p : IsPGroup 3 (alternatingGroup (Fin 3)) :=
    IsPGroup.iff_card.mpr ⟨1, by rw [pow_one, TauCeti.card_alternatingGroup_fin_three]⟩
  have hA3_le : alternatingGroup (Fin 3) ≤ Subgroup.pCore 3 (Equiv.Perm (Fin 3)) :=
    Subgroup.le_pCore_of_normal_of_isPGroup hA3_p
  have hQ_pi : IsPiGroup ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
    isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ by
      rw [← Subgroup.index_eq_card, alternatingGroup.index_eq_two] at hdvd
      simp [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd]
  exact (Subgroup.piResidual_le_of_isPiGroup_quotient hQ_pi).trans hA3_le

private lemma prime_dvd_six_eq {p : ℕ} (hp : p.Prime) (hdvd : p ∣ 6) : p = 2 ∨ p = 3 := by
  have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  revert hp hdvd
  interval_cases p <;> decide

/-- $\mathrm{Sym}(3)$ is not $2$-closed. -/
theorem Group.not_isPClosed_two_perm_fin_three :
    ¬ Group.IsPClosed 2 (Equiv.Perm (Fin 3)) := by
  intro h2
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have hnil : Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
    refine Group.isNilpotent_iff_forall_isPClosed.mpr fun p hp ↦ ?_
    by_cases hp2 : p = 2
    · exact hp2 ▸ h2
    · by_cases hp3 : p = 3
      · exact hp3 ▸ Group.isPClosed_three_perm_fin_three
      · refine (isPiGroup_iff_prime_dvd_card.mpr fun q _ hdvd hqp ↦ ?_).isPClosed
        rw [Set.mem_singleton_iff.mp hqp, hcardS3] at hdvd
        exact (prime_dvd_six_eq hp hdvd).elim hp2 hp3
  have htop := Subgroup.fittingSubgroup_eq_top_iff.mpr hnil
  rw [Subgroup.fittingSubgroup_perm_fin_three] at htop
  have hidx := congrArg Subgroup.index htop
  rw [alternatingGroup.index_eq_two, Subgroup.index_top] at hidx
  omega

/-- $\mathrm{Sym}(3)$ is not $3$-nilpotent. -/
theorem Group.not_isPNilpotent_three_perm_fin_three :
    ¬ Group.IsPNilpotent 3 (Equiv.Perm (Fin 3)) := by
  intro h3
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have h2 : Group.IsPNilpotent 2 (Equiv.Perm (Fin 3)) :=
    Group.isPNilpotent_two_and_sylow_isMulCommutative_perm_fin_three.2.1
  have hnil : Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
    refine Group.isNilpotent_iff_forall_isPNilpotent.mpr fun p hp ↦ ?_
    by_cases hp2 : p = 2
    · exact hp2 ▸ h2
    · by_cases hp3 : p = 3
      · exact hp3 ▸ h3
      · refine (isPiGroup_iff_prime_dvd_card.mpr fun q _ hdvd hqp ↦ ?_).isPNilpotent
        rw [Set.mem_singleton_iff.mp hqp, hcardS3] at hdvd
        exact (prime_dvd_six_eq hp hdvd).elim hp2 hp3
  have htop := Subgroup.fittingSubgroup_eq_top_iff.mpr hnil
  rw [Subgroup.fittingSubgroup_perm_fin_three] at htop
  have hidx := congrArg Subgroup.index htop
  rw [alternatingGroup.index_eq_two, Subgroup.index_top] at hidx
  omega

/-- **Complete $p$-closure / $p$-nilpotency separation witness on $\mathrm{Sym}(3)$**:
$\mathrm{Sym}(3)$ is $3$-closed and $2$-nilpotent, yet neither $2$-closed nor $3$-nilpotent. -/
theorem Group.isPClosed_three_and_isPNilpotent_two_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Group.IsPClosed 3 (Equiv.Perm (Fin 3)) ∧
      Group.IsPNilpotent 2 (Equiv.Perm (Fin 3)) ∧
      ¬ Group.IsPClosed 2 (Equiv.Perm (Fin 3)) ∧
      ¬ Group.IsPNilpotent 3 (Equiv.Perm (Fin 3)) :=
  ⟨⟨1, Equiv.swap 0 1, by decide⟩,
    Group.isPClosed_three_perm_fin_three,
    Group.isPNilpotent_two_and_sylow_isMulCommutative_perm_fin_three.2.1,
    Group.not_isPClosed_two_perm_fin_three,
    Group.not_isPNilpotent_three_perm_fin_three⟩

/-- In $\mathrm{Sym}(4)$, the $2'$-core $O_{2'}(\mathrm{Sym}(4))$ is trivial. -/
theorem Subgroup.piCore_compl_two_perm_fin_four :
    Subgroup.piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)) = ⊥ := by
  let q := TauCeti.symmetricGroupFourMatchingHom
  let V := q.ker
  let O := Subgroup.piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 4))
  have hV_idx : V.index = 6 := by
    rw [V.index_eq_card, Nat.card_congr TauCeti.symmetricGroupFourQuotientMatchingEquiv.toEquiv,
      Nat.card_perm, Nat.card_fin]
    rfl
  have hV_card : Nat.card V = 4 := by
    have hm := V.card_mul_index
    rw [hV_idx, Nat.card_perm, Nat.card_fin] at hm
    change Nat.card V * 6 = 24 at hm
    omega
  have hV_two : IsPiGroup ({2} : Set ℕ) V :=
    isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ by
      rw [hV_card] at hdvd
      exact Set.mem_singleton_iff.mpr
        ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (n := 2) hdvd))
  have hdisj : Disjoint V O :=
    IsPiGroup.disjoint_of_disjoint disjoint_compl_right hV_two
      (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)))
  rw [eq_bot_iff]
  intro σ hσ
  have hσV : σ ∈ V := by
    rw [MonoidHom.mem_ker]
    refine Equiv.ext fun m ↦ TauCeti.symmetricGroupFourMatching_injective ?_
    rw [TauCeti.symmetricGroupFourMatching_symmetricGroupFourMatchingHom_apply,
      Equiv.Perm.one_apply]
    have hmV : TauCeti.symmetricGroupFourMatching m ∈ V :=
      TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff.mpr (Or.inr ⟨m, rfl⟩)
    have hcomm := Subgroup.commute_of_normal_of_disjoint V O inferInstance inferInstance
      hdisj (TauCeti.symmetricGroupFourMatching m) σ hmV hσ
    rw [← hcomm.eq, mul_inv_cancel_right]
  exact Subgroup.mem_bot.mpr (Subgroup.disjoint_def.mp hdisj hσV hσ)

/-- In $\mathrm{Sym}(4)$, the $3$-core $O_3(\mathrm{Sym}(4))$ is trivial. -/
theorem Subgroup.pCore_three_perm_fin_four :
    Subgroup.pCore 3 (Equiv.Perm (Fin 4)) = ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3_pi : IsPiGroup ({2}ᶜ : Set ℕ) (Subgroup.pCore 3 (Equiv.Perm (Fin 4))) :=
    (isPiGroup_singleton_iff_isPGroup.mpr (Subgroup.isPGroup_pCore 3 _)).mono
      (Set.singleton_subset_iff.mpr (by decide))
  exact le_bot_iff.mp
    (Subgroup.piCore_compl_two_perm_fin_four ▸ Subgroup.le_piCore_of_isPiGroup h3_pi)

/-- $\mathrm{Sym}(4)$ is not $2$-nilpotent. -/
theorem Group.not_isPNilpotent_two_perm_fin_four :
    ¬ Group.IsPNilpotent 2 (Equiv.Perm (Fin 4)) := by
  intro h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ := Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp h2
  have hS4_two : IsPGroup 2 (Equiv.Perm (Fin 4)) :=
    (hQ.of_equiv
      (QuotientGroup.quotientMulEquivOfEq Subgroup.piCore_compl_two_perm_fin_four)).of_equiv
      QuotientGroup.quotientBot
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hS4_two
  rw [show Nat.card (Equiv.Perm (Fin 4)) = 24 by rw [Nat.card_perm, Nat.card_fin]; rfl] at hk
  exact absurd (Nat.prime_three.dvd_of_dvd_pow (hk ▸ (by decide : 3 ∣ 24))) (by decide)

/-- $\mathrm{Sym}(4)$ is not $2$-closed. -/
theorem Group.not_isPClosed_two_perm_fin_four :
    ¬ Group.IsPClosed 2 (Equiv.Perm (Fin 4)) :=
  fun h2 ↦ Group.not_isPClosed_two_perm_fin_three
    (h2.of_surjective TauCeti.symmetricGroupFourMatchingHom
      TauCeti.symmetricGroupFourMatchingHom_surjective)

/-- $\mathrm{Sym}(4)$ is not $3$-closed. -/
theorem Group.not_isPClosed_three_perm_fin_four :
    ¬ Group.IsPClosed 3 (Equiv.Perm (Fin 4)) := by
  intro h3
  have hQ := (Group.isPClosed_iff 3 (Equiv.Perm (Fin 4))).mp h3
  have hS4_pi : IsPiGroup ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 4)) :=
    (hQ.of_equiv (QuotientGroup.quotientMulEquivOfEq Subgroup.pCore_three_perm_fin_four)).of_equiv
      QuotientGroup.quotientBot
  exact (isPiGroup_iff_prime_dvd_card.mp hS4_pi 3 Nat.prime_three
    (by rw [Nat.card_perm, Nat.card_fin]; decide)) rfl

/-- **Negative separation witness on $\mathrm{Sym}(4)$**: $\mathrm{Sym}(4)$ is neither $p$-nilpotent
nor $p$-closed at either prime divisor $p \in \{2, 3\}$ of $|\mathrm{Sym}(4)| = 24$. -/
theorem Group.not_isPNilpotent_and_not_isPClosed_perm_fin_four :
    ¬ Group.IsPNilpotent 2 (Equiv.Perm (Fin 4)) ∧
      ¬ Group.IsPClosed 2 (Equiv.Perm (Fin 4)) ∧
      ¬ Group.IsPNilpotent 3 (Equiv.Perm (Fin 4)) ∧
      ¬ Group.IsPClosed 3 (Equiv.Perm (Fin 4)) :=
  ⟨Group.not_isPNilpotent_two_perm_fin_four,
    Group.not_isPClosed_two_perm_fin_four,
    Group.not_isPNilpotent_three_perm_fin_four,
    Group.not_isPClosed_three_perm_fin_four⟩

/-- **Active `[Nontrivial]` witness on $Q_{16} \times \mathbb{Z}/3\mathbb{Z}$**: the noncommutative
group `QuaternionGroup 4 × Multiplicative (ZMod 3)` of order $48$ possesses a normal cyclic
subgroup of index $2$. -/
theorem QuaternionGroup.exists_normal_isCyclic_index_two_prod_zmod_three :
    Nontrivial (QuaternionGroup 4 × Multiplicative (ZMod 3)) ∧
      ¬ IsMulCommutative (QuaternionGroup 4 × Multiplicative (ZMod 3)) ∧
      ∃ C : Subgroup (QuaternionGroup 4 × Multiplicative (ZMod 3)),
        C.Normal ∧ IsCyclic C ∧ C.index = 2 := by
  let Q := QuaternionGroup 4
  let Z := Multiplicative (ZMod 3)
  let R := (MonoidHom.inl Q Z).range
  let H := (MonoidHom.inr Q Z).range
  have hR_eq : R = (MonoidHom.snd Q Z).ker := by
    ext ⟨q, z⟩
    exact ⟨fun ⟨q', h⟩ ↦ (Prod.mk.inj h).2.symm, fun hz ↦ ⟨q, Prod.ext rfl hz.symm⟩⟩
  have : R.Normal := hR_eq ▸ inferInstance
  have hdisj : Disjoint R H := by
    rw [Subgroup.disjoint_def]
    rintro ⟨q, z⟩ ⟨q', hq'⟩ ⟨z', hz'⟩
    have hq1 : q = 1 := (Prod.mk.inj hz').1.symm
    have hz1 : z = 1 := (Prod.mk.inj hq').2.symm
    simp [hq1, hz1]
  have hcomp : R.IsComplement' H := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj ?_
    ext ⟨q, z⟩
    simp only [Set.mem_univ, iff_true]
    exact Set.mem_mul.mpr ⟨(q, 1), ⟨q, rfl⟩, (1, z), ⟨z, rfl⟩, by simp⟩
  let eR : Q ≃* R := MonoidHom.ofInjective (f := MonoidHom.inl Q Z) fun _ _ h ↦ (Prod.mk.inj h).1
  let eH : Z ≃* H := MonoidHom.ofInjective (f := MonoidHom.inr Q Z) fun _ _ h ↦ (Prod.mk.inj h).2
  have : IsCyclic H := isCyclic_of_surjective _ eH.surjective
  have hH_odd : Odd (Nat.card H) := by
    rw [← Nat.card_congr eH.toEquiv, Nat.card_congr (Multiplicative.toAdd (α := ZMod 3)),
      Nat.card_zmod]
    decide
  have hR_two : IsPGroup 2 R := by
    refine IsPGroup.of_card (n := 4) ?_
    rw [← Nat.card_congr eR.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl
  have hnot_comm : ¬ IsMulCommutative (Q × Z) := fun hc ↦ by
    have h1 := mul_comm' ((QuaternionGroup.a 1, 1) : Q × Z) (QuaternionGroup.xa 0, 1)
    have h2 : (QuaternionGroup.a 1 : Q) * QuaternionGroup.xa 0 =
        QuaternionGroup.xa 0 * QuaternionGroup.a 1 := (Prod.mk.inj h1).1
    revert h2; decide
  exact ⟨inferInstance, hnot_comm,
    QuaternionGroup.exists_normal_isCyclic_index_two_of_normal_complement hcomp hH_odd eR.symm
      (by decide) hR_two⟩

end ConcreteWitnesses

end
