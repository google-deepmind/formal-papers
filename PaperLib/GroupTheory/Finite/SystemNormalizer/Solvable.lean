module

public import PaperLib.GroupTheory.Finite.SystemNormalizer.Basic

import PaperLib.GroupTheory.Factorization.Basic
import PaperLib.GroupTheory.Finite.Hall.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Hall Systems in Finite Solvable Groups and Order-$2p^r$ Characterization

This module develops existence and structural characterizations for Hall systems and system
normalizers in finite solvable groups:

1. **Philip Hall's existence theorem (`PaperLib.Group.IsSolvable.exists_isHallSystem`,
   `PaperLib.Group.IsSolvable.exists_isSystemNormalizer`)**: every finite solvable group admits at
   least one Hall system and hence at least one system normalizer, constructed via intersecting a
   family of Sylow $p$-complements.
2. **Order-$2p^r$ characterization
   (`PaperLib.Subgroup.isSystemNormalizer_iff_of_card_eq_two_mul_prime_pow`)**:
   if $p$ is an odd prime, $r \ge 1$, and $G$ is a finite group of order $2p^r$ possessing a
   normal subgroup $P \trianglelefteq G$ of order $p^r$, then the system normalizers of $G$ are
   precisely $N_G(T)$ as $T$ ranges over the subgroups of $G$ of order $2$.
3. **Concrete `[Nontrivial]` evaluations**: exact system-normalizer characterization and minimum
   intersection counts on $\mathrm{Sym}(3)$ (`PaperLib.Group.minSystemNormalizerInterCount = 2`)
   and $D_4$ (`PaperLib.Group.minSystemNormalizerInterCount = 1`).

## Main results

- `PaperLib.Group.IsSolvable.exists_isHallSystem`,
  `PaperLib.Group.IsSolvable.exists_isSystemNormalizer`: Philip Hall's existence theorem for Hall
  systems and system normalizers in finite solvable groups.
- `PaperLib.Subgroup.isSystemNormalizer_iff_of_card_eq_two_mul_prime_pow`: system normalizers in
  groups of order $2p^r$ with a normal Sylow $p$-subgroup.
- `PaperLib.Equiv.Perm.isSystemNormalizer_fin_three_iff`,
  `PaperLib.Equiv.Perm.minSystemNormalizerInterCount_fin_three`,
  `PaperLib.DihedralGroup.minSystemNormalizerInterCount_four`: concrete computations on
  $\mathrm{Sym}(3)$ and $D_4$.

## References

- P. Hall, *On the System Normalizers of a Soluble Group*, Proceedings of the London Mathematical
  Society s2-43 (1938), 507–528, DOI `10.1112/plms/s2-43.6.507`.
- K. Doerk and T. O. Hawkes, *Finite Soluble Groups*, De Gruyter Expositions in Mathematics **4**,
  De Gruyter, 1992, DOI `10.1515/9783110870138`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, Graduate Texts in Mathematics **80**,
  Springer, 1982, DOI `10.1007/978-1-4684-0128-8`.
* Ting Gong, Yuan Lu, Yong Yang, Michael Ruofan Zeng, *On Intersections of System Normalizers*,
  arXiv:2609.22764 (2026) (source licensed under CC BY 4.0).

## Tags

finite solvable groups, Hall system, system normalizer, Philip Hall theorem, symmetric group,
dihedral group
-/

public section

open scoped Pointwise

namespace PaperLib

/-! ### 1. Philip Hall's existence theorem for Hall systems -/

section HallSystemExistence

private theorem commute_coe_of_coprime_index {M : Type*} [_root_.Group M] [Finite M]
    {A B : _root_.Subgroup M} (hcop : Nat.Coprime A.index B.index) :
    Commute (A : Set M) (B : Set M) := by
  classical
  have hinj : Function.Injective (_root_.Subgroup.quotientInfToQuotient A B) :=
    _root_.Subgroup.quotientInfToQuotient_injective A B
  have hle_rel : (A ⊓ B).relIndex A ≤ B.index := by
    rw [_root_.Subgroup.relIndex, _root_.Subgroup.index_eq_card, _root_.Subgroup.index_eq_card]
    exact Nat.card_le_card_of_injective _ hinj
  have hle_idx : (A ⊓ B).index ≤ A.index * B.index := by
    rw [← _root_.Subgroup.relIndex_mul_index (inf_le_left : A ⊓ B ≤ A), mul_comm]
    exact Nat.mul_le_mul_left A.index hle_rel
  have hdvd_idx : A.index * B.index ∣ (A ⊓ B).index :=
    hcop.mul_dvd_of_dvd_of_dvd
      (_root_.Subgroup.index_dvd_of_le inf_le_left)
      (_root_.Subgroup.index_dvd_of_le inf_le_right)
  have heq_idx : (A ⊓ B).index = A.index * B.index :=
    le_antisymm hle_idx
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (A ⊓ B).index_ne_zero_of_finite) hdvd_idx)
  have heq_rel : (A ⊓ B).relIndex A = B.index := by
    rw [← _root_.Subgroup.relIndex_mul_index (inf_le_left : A ⊓ B ≤ A), mul_comm] at heq_idx
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero A.index_ne_zero_of_finite) heq_idx
  let _ := Fintype.ofFinite (↥A ⧸ (A ⊓ B).subgroupOf A)
  let _ := Fintype.ofFinite (M ⧸ B)
  have hcard_eq : Fintype.card (↥A ⧸ (A ⊓ B).subgroupOf A) = Fintype.card (M ⧸ B) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← _root_.Subgroup.index_eq_card, ← _root_.Subgroup.relIndex,
      ← _root_.Subgroup.index_eq_card, heq_rel]
  have hbij : Function.Bijective (_root_.Subgroup.quotientInfToQuotient A B) :=
    (Fintype.bijective_iff_injective_and_card (_root_.Subgroup.quotientInfToQuotient A B)).mpr
      ⟨hinj, hcard_eq⟩
  exact ((_root_.Subgroup.bijective_quotientInfToQuotient_iff).mp hbij).commute_coe

private theorem commute_coe_of_le_coprime_relIndex {G : Type*} [_root_.Group G] [Finite G]
    {A B M : _root_.Subgroup G} (hAM : A ≤ M) (hBM : B ≤ M)
    (hcop : Nat.Coprime (A.subgroupOf M).index (B.subgroupOf M).index) :
    Commute (A : Set G) (B : Set G) := by
  have hcommM : Commute (A.subgroupOf M : Set M) (B.subgroupOf M : Set M) :=
    commute_coe_of_coprime_index hcop
  have himg := congrArg (Set.image M.subtype) hcommM.eq
  have himgA : M.subtype '' (A.subgroupOf M : Set M) = (A : Set G) := by
    rw [← _root_.Subgroup.coe_map, _root_.Subgroup.map_subgroupOf_eq_of_le hAM]
  have himgB : M.subtype '' (B.subgroupOf M : Set M) = (B : Set G) := by
    rw [← _root_.Subgroup.coe_map, _root_.Subgroup.map_subgroupOf_eq_of_le hBM]
  change M.subtype '' ((A.subgroupOf M : Set M) * (B.subgroupOf M : Set M)) =
    M.subtype '' ((B.subgroupOf M : Set M) * (A.subgroupOf M : Set M)) at himg
  rw [Set.image_mul M.subtype, Set.image_mul M.subtype, himgA, himgB] at himg
  exact himg

private lemma index_inf_eq_mul_of_coprime {G : Type*} [_root_.Group G] [Finite G]
    {A B : _root_.Subgroup G} (hcop : Nat.Coprime A.index B.index) :
    (A ⊓ B).index = A.index * B.index := by
  have hle_rel : (A ⊓ B).relIndex A ≤ B.index := by
    rw [_root_.Subgroup.relIndex, _root_.Subgroup.index_eq_card, _root_.Subgroup.index_eq_card]
    exact Nat.card_le_card_of_injective _ (_root_.Subgroup.quotientInfToQuotient_injective A B)
  have hle_idx : (A ⊓ B).index ≤ A.index * B.index := by
    rw [← _root_.Subgroup.relIndex_mul_index (inf_le_left : A ⊓ B ≤ A), mul_comm]
    exact Nat.mul_le_mul_left A.index hle_rel
  have hdvd_idx : A.index * B.index ∣ (A ⊓ B).index :=
    hcop.mul_dvd_of_dvd_of_dvd
      (_root_.Subgroup.index_dvd_of_le inf_le_left)
      (_root_.Subgroup.index_dvd_of_le inf_le_right)
  exact le_antisymm hle_idx
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (A ⊓ B).index_ne_zero_of_finite) hdvd_idx)

/-- **Philip Hall's Existence Theorem for Hall Systems**: every finite solvable group `G`
possesses at least one Hall system. -/
theorem Group.IsSolvable.exists_isHallSystem (G : Type*) [_root_.Group G] [Finite G]
    [_root_.Group.IsSolvable G] : ∃ ℋ : Set (_root_.Subgroup G), Subgroup.IsHallSystem ℋ := by
  classical
  let primesG := (Nat.card G).primeFactors
  have hexQ : ∀ p : ℕ, ∃ Q : _root_.Subgroup G, Q.IsHallPiSubgroup ({p}ᶜ : Set ℕ) :=
    fun p ↦ _root_.Group.IsSolvable.exists_isHallPiSubgroup ({p}ᶜ : Set ℕ)
  let Q : ℕ → _root_.Subgroup G := fun p ↦ Classical.choose (hexQ p)
  have hQ : ∀ p : ℕ, (Q p).IsHallPiSubgroup ({p}ᶜ : Set ℕ) :=
    fun p ↦ Classical.choose_spec (hexQ p)
  let K : Finset ℕ → _root_.Subgroup G := fun S ↦ ⨅ p ∈ S, Q p
  have hK_empty : K ∅ = ⊤ := by simp [K]
  have hK_insert : ∀ (p : ℕ) (S : Finset ℕ), K (insert p S) = Q p ⊓ K S := by
    intro p S
    ext x
    simp only [K, Finset.mem_insert, _root_.Subgroup.mem_iInf, _root_.Subgroup.mem_inf]
    exact ⟨fun h ↦ ⟨h p (Or.inl rfl), fun q hq ↦ h q (Or.inr hq)⟩,
      by rintro ⟨hp, hS⟩ q (rfl | hq); exacts [hp, hS q hq]⟩
  have hK_hall : ∀ S : Finset ℕ, (K S).IsHallPiSubgroup ((S : Set ℕ)ᶜ) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [hK_empty, Finset.coe_empty, Set.compl_empty,
        _root_.Subgroup.isHallPiSubgroup_iff_of_finite]
      refine ⟨isPiGroup_univ_iff.mpr isOfFinOrder_of_finite, fun q hq _ hdvd ↦ ?_⟩
      exact hq.not_dvd_one ((_root_.Subgroup.index_top (G := G)) ▸ hdvd)
    | @insert p S hpS ih =>
      have hcompl_ins : ((insert p S : Finset ℕ) : Set ℕ)ᶜ = {p}ᶜ ∩ (S : Set ℕ)ᶜ := by
        ext q
        simp [not_or]
      rw [hK_insert, hcompl_ins]
      have hcop : Nat.Coprime (Q p).index (K S).index := by
        refine Nat.coprime_of_dvd fun q hq hdvdQ hdvdK ↦ ?_
        have hqp : q = p := by
          by_contra hne
          exact (hQ p).not_dvd_index hq hne hdvdQ
        subst hqp
        exact ih.not_dvd_index hq hpS hdvdK
      have hidx : (Q p ⊓ K S).index = (Q p).index * (K S).index :=
        index_inf_eq_mul_of_coprime hcop
      rw [_root_.Subgroup.isHallPiSubgroup_iff_of_finite]
      refine ⟨?_, fun q hq ⟨hqp, hqS⟩ hdvd ↦ ?_⟩
      · rw [isPiGroup_iff_prime_dvd_card]
        intro q hq hdvd
        exact ⟨(isPiGroup_iff_prime_dvd_card.mp (hQ p).1) q hq
            (hdvd.trans (_root_.Subgroup.card_dvd_of_le inf_le_left)),
          (isPiGroup_iff_prime_dvd_card.mp ih.1) q hq
            (hdvd.trans (_root_.Subgroup.card_dvd_of_le inf_le_right))⟩
      · rw [hidx] at hdvd
        rcases hq.dvd_mul.mp hdvd with hdvdQ | hdvdK
        · exact (hQ p).not_dvd_index hq hqp hdvdQ
        · exact ih.not_dvd_index hq hqS hdvdK
  have hK_le : ∀ {S₁ S₂ : Finset ℕ}, S₁ ⊆ S₂ → K S₂ ≤ K S₁ := by
    intro S₁ S₂ hsub
    refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    exact iInf_le_of_le p (iInf_le _ (hsub hp))
  let H : Finset ℕ → _root_.Subgroup G := fun π ↦ K (primesG \ π)
  have hH_hall : ∀ π : Finset ℕ, π ⊆ primesG → (H π).IsHallPiSubgroup (π : Set ℕ) := by
    intro π hπ
    have hcomp : ((primesG \ π : Finset ℕ) : Set ℕ)ᶜ ∩ ((Nat.card G).primeFactors : Set ℕ) =
        (π : Set ℕ) := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_sdiff, primesG]
      exact ⟨fun ⟨hq, hqP⟩ ↦ by_contra fun hqπ ↦ hq ⟨hqP, hqπ⟩,
        fun hqπ ↦ ⟨fun ⟨_, hqπ'⟩ ↦ hqπ' hqπ, hπ hqπ⟩⟩
    rw [← hcomp, Subgroup.isHallPiSubgroup_inter_primeFactors_iff]
    exact hK_hall (primesG \ π)
  let ℋ : Set (_root_.Subgroup G) :=
    { L : _root_.Subgroup G | ∃ π : Finset ℕ, π ⊆ primesG ∧ L = H π }
  refine ⟨ℋ, Subgroup.isHallSystem_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rintro L ⟨π, hπ, rfl⟩
    exact ⟨π, hπ, hH_hall π hπ⟩
  · intro π hπ
    refine ⟨H π, ⟨⟨π, hπ, rfl⟩, hH_hall π hπ⟩, ?_⟩
    rintro L ⟨⟨π', hπ', rfl⟩, hLpi⟩
    have hcard_eq : Nat.card (H π') = Nat.card (H π) := hLpi.natCard_eq (hH_hall π hπ)
    have hpi_eq : π' = π := by
      ext q
      by_cases hq : q.Prime
      · have hmem' : q ∈ π' ↔ q ∣ Nat.card (H π') := by
          constructor
          · intro hqπ'
            by_contra hndvd
            have hdvdG : q ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hπ' hqπ')
            rw [← (H π').card_mul_index] at hdvdG
            exact (hH_hall π' hπ').not_dvd_index hq hqπ'
              ((hq.dvd_mul.mp hdvdG).resolve_left hndvd)
          · intro hdvd
            exact (isPiGroup_iff_prime_dvd_card.mp (hH_hall π' hπ').1) q hq hdvd
        have hmem : q ∈ π ↔ q ∣ Nat.card (H π) := by
          constructor
          · intro hqπ
            by_contra hndvd
            have hdvdG : q ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (hπ hqπ)
            rw [← (H π).card_mul_index] at hdvdG
            exact (hH_hall π hπ).not_dvd_index hq hqπ ((hq.dvd_mul.mp hdvdG).resolve_left hndvd)
          · intro hdvd
            exact (isPiGroup_iff_prime_dvd_card.mp (hH_hall π hπ).1) q hq hdvd
        rw [hmem', hmem, hcard_eq]
      · exact ⟨fun h ↦ absurd (Nat.prime_of_mem_primeFactors (hπ' h)) hq,
          fun h ↦ absurd (Nat.prime_of_mem_primeFactors (hπ h)) hq⟩
    subst hpi_eq
    rfl
  · rintro L₁ ⟨π₁, hπ₁, rfl⟩ L₂ ⟨π₂, hπ₂, rfl⟩
    let S₁ := primesG \ π₁
    let S₂ := primesG \ π₂
    let M := K (S₁ ∩ S₂)
    have hL₁M : K S₁ ≤ M := hK_le Finset.inter_subset_left
    have hL₂M : K S₂ ≤ M := hK_le Finset.inter_subset_right
    have hcopM : Nat.Coprime ((K S₁).subgroupOf M).index ((K S₂).subgroupOf M).index := by
      refine Nat.coprime_of_dvd fun q hq hdvd₁ hdvd₂ ↦ ?_
      have hdvd₁' : q ∣ (K S₁).index :=
        hdvd₁.trans (_root_.Subgroup.relIndex_dvd_index_of_le hL₁M)
      have hdvd₂' : q ∣ (K S₂).index :=
        hdvd₂.trans (_root_.Subgroup.relIndex_dvd_index_of_le hL₂M)
      have hqS₁ : q ∈ S₁ := by
        by_contra hnot
        exact (hK_hall S₁).not_dvd_index hq hnot hdvd₁'
      have hqS₂ : q ∈ S₂ := by
        by_contra hnot
        exact (hK_hall S₂).not_dvd_index hq hnot hdvd₂'
      have hqInt : q ∈ S₁ ∩ S₂ := Finset.mem_inter.mpr ⟨hqS₁, hqS₂⟩
      have hcardM_ndvd : ¬ q ∣ Nat.card M := fun hdvdM ↦
        (isPiGroup_iff_prime_dvd_card.mp (hK_hall (S₁ ∩ S₂)).1) q hq hdvdM hqInt
      have hdvdM₁ : ((K S₁).subgroupOf M).index ∣ Nat.card M := _root_.Subgroup.index_dvd_card _
      exact hcardM_ndvd (hdvd₁.trans hdvdM₁)
    exact commute_coe_of_le_coprime_relIndex hL₁M hL₂M hcopM

/-- Every finite solvable group possesses at least one system normalizer. -/
theorem Group.IsSolvable.exists_isSystemNormalizer (G : Type*) [_root_.Group G] [Finite G]
    [_root_.Group.IsSolvable G] : ∃ D : _root_.Subgroup G, Subgroup.IsSystemNormalizer D := by
  obtain ⟨ℋ, hℋ⟩ := Group.IsSolvable.exists_isHallSystem G
  exact ⟨Subgroup.systemNormalizer ℋ, Subgroup.isSystemNormalizer_iff.mpr ⟨ℋ, hℋ, rfl⟩⟩

end HallSystemExistence

/-! ### 2. System normalizers of groups of order $2p^r$ with a normal Sylow $p$-subgroup -/

section OrderTwoPrimePow

private lemma primeFactors_two_mul_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    (2 * p ^ r).primeFactors = {2, p} := by
  have hp_pos : 0 < p := hp.pos
  have hne0 : 2 * p ^ r ≠ 0 := by positivity
  ext q
  simp only [Nat.mem_primeFactors, ne_eq, hne0, not_false_eq_true, and_true,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hdvd⟩
    rcases hq.dvd_mul.mp hdvd with h2 | hpr
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hpr))
  · rintro (hq2 | hqp)
    · rw [hq2]
      exact ⟨Nat.prime_two, dvd_mul_right 2 _⟩
    · rw [hqp]
      exact ⟨hp, dvd_mul_of_dvd_right (dvd_pow_self p (Nat.ne_of_gt hr)) 2⟩

private lemma isHallPiSubgroup_singleton_prime_of_card {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {G : Type*} [_root_.Group G] [Finite G] (hcard : Nat.card G = 2 * p ^ r)
    {P : _root_.Subgroup G} (hP : Nat.card P = p ^ r) :
    P.IsHallPiSubgroup ({p} : Set ℕ) := by
  rw [_root_.Subgroup.isHallPiSubgroup_iff_of_finite, isPiGroup_iff_prime_dvd_card]
  refine ⟨fun q hq hdvd ↦ ?_, fun q _ hq hdvd ↦ ?_⟩
  · rw [hP] at hdvd
    exact Set.mem_singleton_iff.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))
  · rw [Set.mem_singleton_iff] at hq
    rw [hq] at hdvd
    have hidx : P.index = 2 := by
      have hmul := P.card_mul_index
      rw [hP, hcard] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos r) (hmul.trans (mul_comm 2 (p ^ r)))
    rw [hidx] at hdvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)

private lemma isHallPiSubgroup_singleton_two_iff {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {G : Type*} [_root_.Group G] [Finite G] (hcard : Nat.card G = 2 * p ^ r)
    {T : _root_.Subgroup G} :
    T.IsHallPiSubgroup ({2} : Set ℕ) ↔ Nat.card T = 2 := by
  rw [_root_.Subgroup.isHallPiSubgroup_iff_of_finite, isPiGroup_iff_prime_dvd_card]
  constructor
  · rintro ⟨hpi, hndvd⟩
    have hmul : Nat.card T * T.index = 2 * p ^ r := hcard ▸ T.card_mul_index
    have h2T : 2 ∣ Nat.card T := by
      have h2mul : 2 ∣ Nat.card T * T.index := hmul ▸ dvd_mul_right 2 (p ^ r)
      exact (Nat.prime_two.dvd_mul.mp h2mul).resolve_right (hndvd 2 Nat.prime_two rfl)
    have hcop : Nat.Coprime (Nat.card T) (p ^ r) := by
      refine Nat.Coprime.pow_right r (Nat.coprime_of_dvd fun q hq hdvdT hdvdP ↦ ?_)
      have hq2 : q = 2 := Set.mem_singleton_iff.mp (hpi q hq hdvdT)
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvdP
      exact hp2 (hq2 ▸ hqp.symm)
    have hTdvd2 : Nat.card T ∣ 2 := hcop.dvd_of_dvd_mul_right ⟨T.index, hmul.symm⟩
    exact Nat.dvd_antisymm hTdvd2 h2T
  · intro hT
    refine ⟨fun q hq hdvd ↦ ?_, fun q _ hq hdvd ↦ ?_⟩
    · rw [hT] at hdvd
      exact Set.mem_singleton_iff.mpr
        ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd)
    · rw [Set.mem_singleton_iff] at hq
      rw [hq] at hdvd
      have hidx : T.index = p ^ r := by
        have hmul := T.card_mul_index
        rw [hT, hcard] at hmul
        exact Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two hmul
      rw [hidx] at hdvd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow hdvd)).symm

/-- **System normalizers of groups of order $2p^r$ with a normal Sylow $p$-subgroup**: if $p$ is
an odd prime, $r \ge 1$, and $G$ is a finite group of order $2p^r$ with a normal subgroup
$P \trianglelefteq G$ of order $p^r$, then the system normalizers of $G$ are precisely $N_G(T)$,
where $T$ ranges over the subgroups of order $2$ in $G$. -/
theorem Subgroup.isSystemNormalizer_iff_of_card_eq_two_mul_prime_pow
    {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r)
    {G : Type*} [_root_.Group G] [Finite G] (hcard : Nat.card G = 2 * p ^ r)
    {P : _root_.Subgroup G} [P.Normal] (hP : Nat.card P = p ^ r)
    (D : _root_.Subgroup G) :
    Subgroup.IsSystemNormalizer D ↔
      ∃ T : _root_.Subgroup G, Nat.card T = 2 ∧ D = _root_.Subgroup.normalizer (T : Set G) := by
  have hr_ne : r ≠ 0 := Nat.ne_of_gt hr
  have h1lt : 1 < p ^ r := one_lt_pow₀ hp.one_lt hr_ne
  have hpf : (Nat.card G).primeFactors = {2, p} := by
    rw [hcard, primeFactors_two_mul_prime_pow hp hr]
  have hP_hall : P.IsHallPiSubgroup ({p} : Set ℕ) :=
    isHallPiSubgroup_singleton_prime_of_card hp hp2 hcard hP
  have hP_sub : ({p} : Finset ℕ) ⊆ (Nat.card G).primeFactors := by
    rw [hpf]
    intro q hq
    simp only [Finset.mem_singleton] at hq
    simp [hq]
  have h2_sub : ({2} : Finset ℕ) ⊆ (Nat.card G).primeFactors := by
    rw [hpf]
    intro q hq
    simp only [Finset.mem_singleton] at hq
    simp [hq]
  have hmem_two_p : ∀ {π : Finset ℕ}, π ⊆ {2, p} → ∀ q ∈ π, q = 2 ∨ q = p := by
    intro π hπ q hq
    have hmem := hπ hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem
  constructor
  · intro hD
    obtain ⟨ℋ, hℋ, rfl⟩ := Subgroup.isSystemNormalizer_iff.mp hD
    obtain ⟨T, ⟨hTmem, hTpi⟩, hTuniq⟩ := hℋ.existsUnique h2_sub
    have hTcard : Nat.card T = 2 :=
      (isHallPiSubgroup_singleton_two_iff hp hp2 hcard).mp (by simpa using hTpi)
    have hPmem : P ∈ ℋ := hℋ.mem_of_normal hP_hall
    have hbot : (⊥ : _root_.Subgroup G) ∈ ℋ := hℋ.bot_mem
    have htop : (⊤ : _root_.Subgroup G) ∈ ℋ := hℋ.top_mem
    have hℋ_eq : ℋ = {⊥, T, P, ⊤} := by
      ext K
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hK
        obtain ⟨π, hπ, hKpi⟩ := hℋ.exists_isHallPiSubgroup hK
        rw [hpf] at hπ
        by_cases h2 : 2 ∈ π <;> by_cases hpπ : p ∈ π
        · have hπeq : π = (Nat.card G).primeFactors := by
            rw [hpf]
            ext q
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hq ↦ hmem_two_p hπ q hq, by rintro (rfl | rfl) <;> assumption⟩
          subst hπeq
          exact Or.inr (Or.inr (Or.inr
            (Subgroup.eq_top_of_isHallPiSubgroup_primeFactors hKpi)))
        · have hπeq : π = {2} := by
            ext q
            simp only [Finset.mem_singleton]
            refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ h2⟩
            rcases hmem_two_p hπ q hq with rfl | rfl
            · rfl
            · exact absurd hq hpπ
          subst hπeq
          exact Or.inr (Or.inl (hTuniq K ⟨hK, hKpi⟩))
        · have hπeq : π = {p} := by
            ext q
            simp only [Finset.mem_singleton]
            refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hpπ⟩
            rcases hmem_two_p hπ q hq with rfl | rfl
            · exact absurd hq h2
            · rfl
          subst hπeq
          exact Or.inr (Or.inr (Or.inl
            (Subgroup.IsHallPiSubgroup.eq_of_normal hP_hall (by simpa using hKpi))))
        · have hπeq : π = ∅ := by
            ext q
            simp only [Finset.notMem_empty, iff_false]
            intro hq
            rcases hmem_two_p hπ q hq with rfl | rfl
            · exact h2 hq
            · exact hpπ hq
          subst hπeq
          exact Or.inl (Subgroup.eq_bot_of_isHallPiSubgroup_empty (by simpa using hKpi))
      · rintro (rfl | rfl | rfl | rfl)
        · exact hbot
        · exact hTmem
        · exact hPmem
        · exact htop
    refine ⟨T, hTcard, ?_⟩
    ext g
    simp only [Subgroup.mem_systemNormalizer_iff, hℋ_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      _root_.Subgroup.normalizer_eq_top, _root_.Subgroup.mem_top, true_and, and_true]
  · rintro ⟨T, hTcard, rfl⟩
    have hT_hall : T.IsHallPiSubgroup ({2} : Set ℕ) :=
      (isHallPiSubgroup_singleton_two_iff hp hp2 hcard).mpr hTcard
    let ℋ : Set (_root_.Subgroup G) := {⊥, T, P, ⊤}
    have hℋ : Subgroup.IsHallSystem ℋ := by
      rw [Subgroup.isHallSystem_iff]
      refine ⟨?_, ?_, ?_⟩
      · rintro K (rfl | rfl | rfl | rfl)
        · exact ⟨∅, Finset.empty_subset _, by simpa using Subgroup.isHallPiSubgroup_bot (G := G)⟩
        · exact ⟨{2}, h2_sub, by simpa using hT_hall⟩
        · exact ⟨{p}, hP_sub, by simpa using hP_hall⟩
        · exact ⟨(Nat.card G).primeFactors, Finset.Subset.refl _, Subgroup.isHallPiSubgroup_top⟩
      · intro π hπ
        rw [hpf] at hπ
        by_cases h2 : 2 ∈ π <;> by_cases hpπ : p ∈ π
        · have hπeq : (π : Set ℕ) = ((Nat.card G).primeFactors : Set ℕ) := by
            rw [hpf]
            ext q
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hq ↦ hmem_two_p hπ q hq, by rintro (rfl | rfl) <;> assumption⟩
          refine ⟨⊤, ⟨by simp [ℋ], hπeq ▸ Subgroup.isHallPiSubgroup_top⟩, ?_⟩
          rintro K ⟨_, hKpi⟩
          exact Subgroup.eq_top_of_isHallPiSubgroup_primeFactors (hπeq ▸ hKpi)
        · have hπeq : (π : Set ℕ) = {2} := by
            ext q
            simp only [Finset.mem_coe, Set.mem_singleton_iff]
            refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ h2⟩
            rcases hmem_two_p hπ q hq with rfl | rfl
            · rfl
            · exact absurd hq hpπ
          refine ⟨T, ⟨by simp [ℋ], hπeq ▸ hT_hall⟩, ?_⟩
          rintro K ⟨(rfl | rfl | rfl | rfl), hKpi⟩
          · exact absurd (hKpi.natCard_eq (hπeq ▸ hT_hall)) (by simp [hTcard])
          · rfl
          · exact absurd (hKpi.natCard_eq (hπeq ▸ hT_hall)) (by
              rw [hP, hTcard]
              intro h
              exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
                (h ▸ dvd_pow_self p hr_ne)))
          · exact absurd (hKpi.natCard_eq (hπeq ▸ hT_hall)) (by
              rw [_root_.Subgroup.card_top, hcard, hTcard]
              omega)
        · have hπeq : (π : Set ℕ) = {p} := by
            ext q
            simp only [Finset.mem_coe, Set.mem_singleton_iff]
            refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hpπ⟩
            rcases hmem_two_p hπ q hq with rfl | rfl
            · exact absurd hq h2
            · rfl
          refine ⟨P, ⟨by simp [ℋ], hπeq ▸ hP_hall⟩, ?_⟩
          rintro K ⟨_, hKpi⟩
          exact Subgroup.IsHallPiSubgroup.eq_of_normal hP_hall (hπeq ▸ hKpi)
        · have hπeq : (π : Set ℕ) = ∅ := by
            ext q
            simp only [Finset.mem_coe, Set.mem_empty_iff_false, iff_false]
            intro hq
            rcases hmem_two_p hπ q hq with rfl | rfl
            · exact h2 hq
            · exact hpπ hq
          refine ⟨⊥, ⟨by simp [ℋ], hπeq ▸ Subgroup.isHallPiSubgroup_bot⟩, ?_⟩
          rintro K ⟨_, hKpi⟩
          exact Subgroup.eq_bot_of_isHallPiSubgroup_empty (hπeq ▸ hKpi)
      · have hcomm_norm_l : ∀ A B : _root_.Subgroup G,
            A.Normal → Commute (A : Set G) (B : Set G) :=
          fun A B _ ↦
            _root_.Subgroup.commute_coe_of_le_normalizer_left
              _root_.Subgroup.le_normalizer_of_normal
        have hcomm_norm_r : ∀ A B : _root_.Subgroup G,
            B.Normal → Commute (A : Set G) (B : Set G) :=
          fun A B _ ↦
            _root_.Subgroup.commute_coe_of_le_normalizer_right
              _root_.Subgroup.le_normalizer_of_normal
        rintro K₁ (rfl | rfl | rfl | rfl) K₂ (rfl | rfl | rfl | rfl)
        · exact hcomm_norm_l _ _ inferInstance
        · exact hcomm_norm_l _ _ inferInstance
        · exact hcomm_norm_l _ _ inferInstance
        · exact hcomm_norm_l _ _ inferInstance
        · exact hcomm_norm_r _ _ inferInstance
        · exact Commute.refl _
        · exact hcomm_norm_r _ _ inferInstance
        · exact hcomm_norm_r _ _ inferInstance
        · exact hcomm_norm_l _ _ inferInstance
        · exact hcomm_norm_l _ _ inferInstance
        · exact hcomm_norm_l _ _ inferInstance
        · exact hcomm_norm_l _ _ inferInstance
        · exact hcomm_norm_l _ _ inferInstance
        · exact hcomm_norm_l _ _ inferInstance
        · exact hcomm_norm_l _ _ inferInstance
        · exact hcomm_norm_l _ _ inferInstance
    refine Subgroup.isSystemNormalizer_iff.mpr ⟨ℋ, hℋ, ?_⟩
    ext g
    simp only [ℋ, Subgroup.mem_systemNormalizer_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      _root_.Subgroup.normalizer_eq_top, _root_.Subgroup.mem_top, true_and, and_true]

end OrderTwoPrimePow

/-! ### 3. Concrete `[Nontrivial]` evaluations on `Sym(3)` and `D_4` -/

section Witnesses

private lemma zpowers_eq_pair_of_mul_self_eq_one {G : Type*} [_root_.Group G] {x : G}
    (hx : x * x = 1) :
    (_root_.Subgroup.zpowers x : Set G) = {1, x} := by
  ext y
  simp only [SetLike.mem_coe, _root_.Subgroup.mem_zpowers_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hx2 : x ^ (2 : ℤ) = 1 := by
      rw [← Int.ofNat_two, zpow_natCast, sq, hx]
    have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
    have hpow : x ^ k = x ^ (k % 2) := by
      conv_lhs => rw [hdiv, zpow_add, zpow_mul, hx2, one_zpow, one_mul]
    rw [hpow]
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · exact Or.inl (by simp [h0])
    · exact Or.inr (by simp [h1])
  · rintro (hy1 | hyx)
    · rw [hy1]
      exact ⟨0, zpow_zero x⟩
    · rw [hyx]
      exact ⟨1, zpow_one x⟩

private lemma exists_gen_of_card_eq_two {G : Type*} [_root_.Group G] {K : _root_.Subgroup G}
    (hK : Nat.card K = 2) :
    ∃ x : G, x ≠ 1 ∧ x * x = 1 ∧ (K : Set G) = {1, x} := by
  have hfin : Finite K := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card, hK]
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : IsCyclic K := isCyclic_of_prime_card hK
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := K)
  have hu1 : u ≠ 1 := by
    intro h
    have hsub : Subsingleton K := ⟨fun a b ↦ by
      obtain ⟨ka, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp (hu a)
      obtain ⟨kb, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp (hu b)
      simp [h]⟩
    have hc : Nat.card K = 1 := Nat.card_unique
    omega
  have hu2 : u ^ 2 = 1 := by
    simpa [hcardK] using pow_card_eq_one (x := u)
  have hx1 : (u : G) ≠ 1 := fun h ↦ hu1 (Subtype.ext h)
  have hx2 : (u : G) * (u : G) = 1 := by
    have := congrArg Subtype.val hu2
    simpa [sq] using this
  have hKeq : K = _root_.Subgroup.zpowers (u : G) := by
    ext y
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := _root_.Subgroup.mem_zpowers_iff.mp (hu ⟨y, hy⟩)
      refine _root_.Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
      exact congrArg Subtype.val hk
    · rintro ⟨k, rfl⟩
      exact K.zpow_mem u.property k
  refine ⟨u.val, hx1, hx2, ?_⟩
  exact (congrArg SetLike.coe hKeq).trans (zpowers_eq_pair_of_mul_self_eq_one hx2)

private lemma normalizer_eq_self_of_card_two_fin_three
    (K : _root_.Subgroup (_root_.Equiv.Perm (Fin 3)))
    (hK : Nat.card K = 2) :
    _root_.Subgroup.normalizer (K : Set (_root_.Equiv.Perm (Fin 3))) = K := by
  obtain ⟨x, hx1, hx2, hKset⟩ := exists_gen_of_card_eq_two hK
  have hmem_iff : ∀ y : _root_.Equiv.Perm (Fin 3), y ∈ K ↔ y = 1 ∨ y = x := by
    intro y
    have := Set.ext_iff.mp hKset y
    simpa [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hdec : ∀ a b : _root_.Equiv.Perm (Fin 3), a ≠ 1 → a * a = 1 →
      ((∀ h : _root_.Equiv.Perm (Fin 3),
          (h = 1 ∨ h = a) ↔ (b * h * b⁻¹ = 1 ∨ b * h * b⁻¹ = a)) ↔
        (b = 1 ∨ b = a)) := by
    decide
  ext g
  rw [_root_.Subgroup.mem_normalizer_iff]
  simp only [hmem_iff]
  exact hdec x g hx1 hx2

/-- In `Equiv.Perm (Fin 3)`, a subgroup `D` is a system normalizer if and only if `Nat.card D = 2`.
-/
theorem Equiv.Perm.isSystemNormalizer_fin_three_iff
    (D : _root_.Subgroup (_root_.Equiv.Perm (Fin 3))) :
    Subgroup.IsSystemNormalizer D ↔ Nat.card D = 2 := by
  have hcard : Nat.card (_root_.Equiv.Perm (Fin 3)) = 2 * 3 ^ 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  have hA3 : Nat.card (alternatingGroup (Fin 3)) = 3 ^ 1 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  rw [Subgroup.isSystemNormalizer_iff_of_card_eq_two_mul_prime_pow
    Nat.prime_three (by decide) le_rfl hcard hA3]
  constructor
  · rintro ⟨T, hT, rfl⟩
    rwa [normalizer_eq_self_of_card_two_fin_three T hT]
  · intro hD
    exact ⟨D, hD, (normalizer_eq_self_of_card_two_fin_three D hD).symm⟩

private lemma card_zpowers_of_ne_one_of_mul_self {G : Type*} [_root_.Group G] {x : G}
    (hx1 : x ≠ 1) (hx2 : x * x = 1) : Nat.card (_root_.Subgroup.zpowers x) = 2 := by
  classical
  have hset : (_root_.Subgroup.zpowers x : Set G) = {1, x} :=
    zpowers_eq_pair_of_mul_self_eq_one hx2
  have hmem : ∀ y : G, y ∈ _root_.Subgroup.zpowers x ↔ y = 1 ∨ y = x := by
    intro y
    have := Set.ext_iff.mp hset y
    simpa [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] using this
  let e : _root_.Subgroup.zpowers x ≃ Bool :=
    { toFun := fun y ↦ if y.val = 1 then false else true
      invFun := fun b ↦ match b with
        | false => 1
        | true => ⟨x, _root_.Subgroup.mem_zpowers x⟩
      left_inv := by
        rintro ⟨y, hy⟩
        rcases (hmem y).mp hy with rfl | rfl
        · exact Subtype.ext (by simp)
        · exact Subtype.ext (by simp [hx1])
      right_inv := by
        rintro (false | true)
        · simp
        · simp [hx1] }
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans Fintype.card_bool)

/-- The minimum system-normalizer intersection count of `Equiv.Perm (Fin 3)` is `2`. -/
theorem Equiv.Perm.minSystemNormalizerInterCount_fin_three :
    Group.minSystemNormalizerInterCount (_root_.Equiv.Perm (Fin 3)) = 2 := by
  classical
  let s₁ : _root_.Equiv.Perm (Fin 3) := _root_.Equiv.swap 0 1
  let s₂ : _root_.Equiv.Perm (Fin 3) := _root_.Equiv.swap 0 2
  have hs₁_ne : s₁ ≠ 1 := by decide
  have hs₁_sq : s₁ * s₁ = 1 := by decide
  have hs₂_ne : s₂ ≠ 1 := by decide
  have hs₂_sq : s₂ * s₂ = 1 := by decide
  have hs₁₂ : s₁ ≠ s₂ := by decide
  let D₁ : _root_.Subgroup (_root_.Equiv.Perm (Fin 3)) := _root_.Subgroup.zpowers s₁
  let D₂ : _root_.Subgroup (_root_.Equiv.Perm (Fin 3)) := _root_.Subgroup.zpowers s₂
  have hD₁_card : Nat.card D₁ = 2 := card_zpowers_of_ne_one_of_mul_self hs₁_ne hs₁_sq
  have hD₂_card : Nat.card D₂ = 2 := card_zpowers_of_ne_one_of_mul_self hs₂_ne hs₂_sq
  have hD₁_sys : Subgroup.IsSystemNormalizer D₁ :=
    (Equiv.Perm.isSystemNormalizer_fin_three_iff D₁).mpr hD₁_card
  have hD₂_sys : Subgroup.IsSystemNormalizer D₂ :=
    (Equiv.Perm.isSystemNormalizer_fin_three_iff D₂).mpr hD₂_card
  have hD₁_set : (D₁ : Set (_root_.Equiv.Perm (Fin 3))) = {1, s₁} :=
    zpowers_eq_pair_of_mul_self_eq_one hs₁_sq
  have hD₂_set : (D₂ : Set (_root_.Equiv.Perm (Fin 3))) = {1, s₂} :=
    zpowers_eq_pair_of_mul_self_eq_one hs₂_sq
  have hne : D₁ ≠ D₂ := by
    intro h
    have hs₁_in : s₁ ∈ (D₂ : Set (_root_.Equiv.Perm (Fin 3))) :=
      h ▸ _root_.Subgroup.mem_zpowers s₁
    rw [hD₂_set, Set.mem_insert_iff, Set.mem_singleton_iff] at hs₁_in
    rcases hs₁_in with h1 | h2
    · exact hs₁_ne h1
    · exact hs₁₂ h2
  have hinter : D₁ ⊓ D₂ = ⊥ := by
    ext x
    have hx₁ : x ∈ D₁ ↔ x = 1 ∨ x = s₁ := by
      have := Set.ext_iff.mp hD₁_set x
      simpa [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] using this
    have hx₂ : x ∈ D₂ ↔ x = 1 ∨ x = s₂ := by
      have := Set.ext_iff.mp hD₂_set x
      simpa [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] using this
    rw [_root_.Subgroup.mem_inf, hx₁, hx₂, _root_.Subgroup.mem_bot]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact h1
      · exact h1
      · exact h2
      · exact absurd (h1.symm.trans h2) hs₁₂
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hhyper : _root_.Subgroup.hypercenter (_root_.Equiv.Perm (Fin 3)) = ⊥ :=
    _root_.Equiv.Perm.hypercenter_fin_three_eq_bot
  refine Group.minSystemNormalizerInterCount_eq_of_bounds ?_ ?_
  · refine ⟨{D₁, D₂}, ⟨D₁, Finset.mem_insert_self D₁ {D₂}⟩,
      Finset.card_pair hne, ?_, ?_⟩
    · rintro D hD
      rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hD₁_sys
      · rw [Finset.mem_singleton.mp hD]
        exact hD₂_sys
    · rw [hhyper, ← hinter]
      ext x
      simp only [_root_.Subgroup.mem_iInf, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq, _root_.Subgroup.mem_inf]
  · intro F hF_ne hsys hinterF
    by_contra! hlt
    have hcard1 : F.card = 1 := by
      have := hF_ne.card_pos
      omega
    obtain ⟨D, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hDsys : Subgroup.IsSystemNormalizer D := hsys D (Finset.mem_singleton_self D)
    have hDcard : Nat.card D = 2 := (Equiv.Perm.isSystemNormalizer_fin_three_iff D).mp hDsys
    have hDeq : D = ⊥ := by
      rw [← hhyper, ← hinterF]
      ext x
      simp
    rw [hDeq] at hDcard
    simp at hDcard

/-- The minimum system-normalizer intersection count of `DihedralGroup 4` is `1`. -/
theorem DihedralGroup.minSystemNormalizerInterCount_four :
    Group.minSystemNormalizerInterCount (_root_.DihedralGroup 4) = 1 := by
  classical
  have hnil : _root_.Group.IsNilpotent (_root_.DihedralGroup 4) := by
    have hp : IsPGroup 2 (_root_.DihedralGroup 4) := by
      rw [IsPGroup.iff_card, Nat.card_eq_fintype_card, _root_.DihedralGroup.card]
      exact ⟨3, rfl⟩
    exact hp.isNilpotent
  have htop_sys : Subgroup.IsSystemNormalizer (⊤ : _root_.Subgroup (_root_.DihedralGroup 4)) :=
    Subgroup.isSystemNormalizer_of_isNilpotent.mpr rfl
  have hhyper : _root_.Subgroup.hypercenter (_root_.DihedralGroup 4) = ⊤ :=
    _root_.DihedralGroup.hypercenter_four_eq_top
  refine Group.minSystemNormalizerInterCount_eq_of_bounds ?_ ?_
  · refine ⟨{⊤}, ⟨⊤, Finset.mem_singleton_self ⊤⟩, Finset.card_singleton ⊤, ?_, ?_⟩
    · rintro D hD
      rw [Finset.mem_singleton.mp hD]
      exact htop_sys
    · simp [hhyper]
  · intro F hF_ne _ _
    exact hF_ne.card_pos

end Witnesses

end PaperLib

