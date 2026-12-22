module

public import PaperLib.GroupTheory.LatticeNormalReflection.NonSelfNormalizing
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin

/-!
# Lower Bounds on Conjugacy Classes of Non-Self-Normalizing Subgroups

This module establishes quantitative lower bounds for the invariants
`Group.nonSelfNormalizingClassCount` and `Group.nonSelfNormalizingClassCountIn` defined in
`PaperLib.GroupTheory.LatticeNormalReflection.NonSelfNormalizing`, together with concrete
group-theoretic examples.

## Main declarations

- **$p$-group tower lower bounds** (`namespace IsPGroup`):
  `IsPGroup.exists_finset_nonSelfNormalizing_lt`,
  `IsPGroup.card_sub_one_le_nonSelfNormalizingClassCount_of_le`,
  `IsPGroup.card_le_nonSelfNormalizingClassCount_of_not_isSelfNormalizing`,
  `IsPGroup.card_sub_one_le_nonSelfNormalizingClassCountIn_of_le`, and
  `IsPGroup.card_le_nonSelfNormalizingClassCountIn_of_lt_not_isSelfNormalizing`.
- **Frattini normal-subgroup lower bounds** (`namespace Subgroup`):
  `Subgroup.not_normalizer_le_of_sylow_normal`,
  `Subgroup.not_isSelfNormalizing_sylow_map_of_normal`,
  `Subgroup.sum_padicValNat_le_nonSelfNormalizingClassCountIn_of_normal`,
  `Subgroup.sum_padicValNat_le_nonSelfNormalizingClassCount_of_normal`,
  `Subgroup.card_primeFactors_le_nonSelfNormalizingClassCountIn_of_normal`,
  `Subgroup.card_primeFactors_le_nonSelfNormalizingClassCount_of_normal`, and
  `Subgroup.sub_one_le_nonSelfNormalizingClassCountIn_of_natCard_eq_pow`.
- **Concrete examples**:
  `Group.nonSelfNormalizingClassCount_multiplicative_zmod_prime`,
  `DihedralGroup.two_le_nonSelfNormalizingClassCount_four`, and
  `Group.two_le_nonSelfNormalizingClassCount_perm_fin_three_prod_zmod_two`.

## References

* Maria Loukaki, *Groups with 5 nontrivial conjugacy classes of non self-normalizing subgroups
  are solvable*, arXiv:2502.14480 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. $p$-Group Tower Lower Bounds -/

namespace IsPGroup

section PGroupTower

variable {G : Type*} [Group G]

/-- Every finite $p$-subgroup $P \le G$ of order $p^a$ ($1 \le a$) admits a family `S` of
$a - 1$ nontrivial subgroups $H < P$ normalized by $P$ (hence non-self-normalizing in $G$) of
pairwise distinct orders strictly smaller than $|P|$. -/
theorem exists_finset_nonSelfNormalizing_lt [Finite G] {p : ℕ} [Fact p.Prime]
    {P : Subgroup G} (hP : IsPGroup p P) {a : ℕ} (ha : 1 ≤ a) (hPcard : Nat.card P = p ^ a) :
    ∃ S : Finset (Subgroup G),
      S.card = a - 1 ∧
        (∀ H ∈ S, H ≠ ⊥ ∧ H < P ∧ P ≤ Subgroup.normalizer (H : Set G) ∧
          ¬ H.IsSelfNormalizing ∧ Nat.card H < Nat.card P) ∧
        (S : Set (Subgroup G)).InjOn fun H : Subgroup G ↦ Nat.card H := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨A, hA0, _, hAnorm, hAstep⟩ :=
    hP.exists_normal_central_filtration_of_card_eq_pow (N := (⊤ : Subgroup P))
      (by simpa using hPcard)
  have hAcard : ∀ i ≤ a, Nat.card (A i) = p ^ i := by
    intro i hi
    induction i with
    | zero => simp [hA0]
    | succ i ih =>
      have hia : i < a := by omega
      rw [(hAstep i hia).2.1, ih (Nat.le_of_succ_le hi), pow_succ']
  let H : ℕ → Subgroup G := fun i ↦ (A i).map P.subtype
  have hHcard : ∀ i ≤ a, Nat.card (H i) = p ^ i := by
    intro i hi
    rw [Subgroup.card_subtype]
    exact hAcard i hi
  have hH_norm : ∀ i, P ≤ Subgroup.normalizer (H i : Set G) := by
    intro i x hx
    rw [Subgroup.mem_normalizer_iff]
    intro n
    constructor
    · intro hn
      rcases (Subgroup.mem_map).mp hn with ⟨a₀, ha₀, rfl⟩
      refine Subgroup.mem_map.mpr ⟨⟨x, hx⟩ * a₀ * ⟨x, hx⟩⁻¹, ?_, by simp⟩
      exact (hAnorm i).conj_mem _ ha₀ ⟨x, hx⟩
    · intro hconj
      rcases (Subgroup.mem_map).mp hconj with ⟨a₀, ha₀, hEq⟩
      have hconj_back : (⟨x, hx⟩⁻¹ * a₀ * ⟨x, hx⟩) ∈ A i := by
        simpa using (hAnorm i).conj_mem _ ha₀ ⟨x, hx⟩⁻¹
      refine Subgroup.mem_map.mpr ⟨⟨x, hx⟩⁻¹ * a₀ * ⟨x, hx⟩, hconj_back, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_subtype, InvMemClass.coe_inv]
      have hEq' : x * n * x⁻¹ = (a₀ : G) := hEq.symm
      calc
        x⁻¹ * (a₀ : G) * x = x⁻¹ * (x * n * x⁻¹) * x := by rw [hEq']
        _ = n := by group
  have hpow_inj : Set.InjOn (fun i : ℕ ↦ p ^ i) (Finset.Icc 1 (a - 1)) := by
    intro i _ j _ hij
    exact Nat.pow_right_injective hp.one_lt hij
  have hH_inj : Set.InjOn H (Finset.Icc 1 (a - 1)) := by
    intro i hi j hj hEq
    refine hpow_inj hi hj ?_
    have hi_le : i ≤ a := by
      simp only [Finset.coe_Icc, Set.mem_Icc] at hi
      omega
    have hj_le : j ≤ a := by
      simp only [Finset.coe_Icc, Set.mem_Icc] at hj
      omega
    dsimp only
    rw [← hHcard i hi_le, ← hHcard j hj_le, hEq]
  refine ⟨(Finset.Icc 1 (a - 1)).image H, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hH_inj, Nat.card_Icc]
    omega
  · intro K hK
    rcases Finset.mem_image.mp hK with ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi
    have hi_le : i ≤ a := by omega
    have hi_lt : i < a := by omega
    have hKcard : Nat.card (H i) = p ^ i := hHcard i hi_le
    have hcard_lt : Nat.card (H i) < Nat.card P := by
      rw [hKcard, hPcard]
      exact Nat.pow_lt_pow_right hp.one_lt hi_lt
    have hne_bot : H i ≠ ⊥ := by
      refine (Subgroup.one_lt_card_iff_ne_bot _).mp ?_
      rw [hKcard]
      exact one_lt_pow₀ hp.one_lt (by omega)
    have hle_P : H i ≤ P := Subgroup.map_subtype_le (A i)
    have hlt_P : H i < P := lt_of_le_of_ne hle_P fun hEq ↦
      hcard_lt.ne (congrArg (fun M : Subgroup G ↦ Nat.card M) hEq)
    have hPnorm : P ≤ Subgroup.normalizer (H i : Set G) := hH_norm i
    have hnsn : ¬ (H i).IsSelfNormalizing := by
      rw [Subgroup.not_isSelfNormalizing_iff_lt_normalizer]
      exact hlt_P.trans_le hPnorm
    exact ⟨hne_bot, hlt_P, hPnorm, hnsn, hcard_lt⟩
  · intro K₁ hK₁ K₂ hK₂ hcardEq
    rcases Finset.mem_image.mp hK₁ with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hK₂ with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hi hj
    have hij : p ^ i = p ^ j := by
      rw [← hHcard i (by omega), ← hHcard j (by omega)]
      exact hcardEq
    rw [Nat.pow_right_injective hp.one_lt hij]

private lemma exists_finset_nonSelfNormalizing_of_not_isSelfNormalizing [Finite G] {p : ℕ}
    [Fact p.Prime] {P : Subgroup G} (hP : IsPGroup p P) {a : ℕ} (ha : 1 ≤ a)
    (hPcard : Nat.card P = p ^ a) (hPnsn : ¬ P.IsSelfNormalizing) :
    ∃ T : Finset (Subgroup G),
      T.card = a ∧
        (∀ H ∈ T, H ≠ ⊥ ∧ H ≤ P ∧ ¬ H.IsSelfNormalizing ∧ Nat.card H ∣ p ^ a) ∧
        (T : Set (Subgroup G)).InjOn fun H : Subgroup G ↦ Nat.card H := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨S, hScard, hSprop, hSinj⟩ := hP.exists_finset_nonSelfNormalizing_lt ha hPcard
  have hPnotmem : P ∉ S := fun hmem ↦ (hSprop P hmem).2.2.2.2.false
  have hPbot : P ≠ ⊥ := by
    refine (Subgroup.one_lt_card_iff_ne_bot _).mp ?_
    rw [hPcard]
    exact one_lt_pow₀ hp.one_lt (by omega)
  refine ⟨insert P S, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hPnotmem, hScard]
    omega
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hHS
    · exact ⟨hPbot, le_rfl, hPnsn, hPcard.dvd⟩
    · have hHS' := hSprop H hHS
      have hdvd : Nat.card H ∣ Nat.card P := Subgroup.card_dvd_of_le hHS'.2.1.le
      rw [hPcard] at hdvd
      exact ⟨hHS'.1, hHS'.2.1.le, hHS'.2.2.2.1, hdvd⟩
  · intro H hH K hK hcardEq
    rcases Finset.mem_insert.mp hH with rfl | hHS <;>
      rcases Finset.mem_insert.mp hK with rfl | hKS
    · rfl
    · exact absurd hcardEq.symm (hSprop K hKS).2.2.2.2.ne
    · exact absurd hcardEq (hSprop H hHS).2.2.2.2.ne
    · exact hSinj hHS hKS hcardEq

/-- A finite $p$-subgroup $P \le G$ of order $p^a$ ($1 \le a$) contributes at least $a - 1$
conjugacy classes of nontrivial non-self-normalizing subgroups to `G`. -/
theorem card_sub_one_le_nonSelfNormalizingClassCount_of_le [Finite G] {p : ℕ} [Fact p.Prime]
    {P : Subgroup G} (hP : IsPGroup p P) {a : ℕ} (ha : 1 ≤ a) (hPcard : Nat.card P = p ^ a) :
    a - 1 ≤ Group.nonSelfNormalizingClassCount G := by
  obtain ⟨S, hScard, hSprop, hSinj⟩ := hP.exists_finset_nonSelfNormalizing_lt ha hPcard
  rw [← hScard]
  refine Group.card_le_nonSelfNormalizingClassCount_of_injOn_natCard S (fun H hH ↦ ?_) hSinj
  have hHS := hSprop H hH
  exact Group.mem_nonSelfNormalizingSubgroups_iff.mpr ⟨hHS.1, hHS.2.2.2.1⟩

/-- If a finite $p$-subgroup $P \le G$ of order $p^a$ ($1 \le a$) is not self-normalizing in `G`,
then it contributes at least $a$ conjugacy classes of nontrivial non-self-normalizing subgroups
to `G`. -/
theorem card_le_nonSelfNormalizingClassCount_of_not_isSelfNormalizing [Finite G] {p : ℕ}
    [Fact p.Prime] {P : Subgroup G} (hP : IsPGroup p P) {a : ℕ} (ha : 1 ≤ a)
    (hPcard : Nat.card P = p ^ a) (hPnsn : ¬ P.IsSelfNormalizing) :
    a ≤ Group.nonSelfNormalizingClassCount G := by
  obtain ⟨T, hTcard, hTprop, hTinj⟩ :=
    hP.exists_finset_nonSelfNormalizing_of_not_isSelfNormalizing ha hPcard hPnsn
  rw [← hTcard]
  refine Group.card_le_nonSelfNormalizingClassCount_of_injOn_natCard T (fun H hH ↦ ?_) hTinj
  have hHT := hTprop H hH
  exact Group.mem_nonSelfNormalizingSubgroups_iff.mpr ⟨hHT.1, hHT.2.2.1⟩

/-- A finite $p$-subgroup $P \le M$ of order $p^a$ ($1 \le a$) contributes at least $a - 1$
conjugacy classes to `Group.nonSelfNormalizingClassCountIn M`. -/
theorem card_sub_one_le_nonSelfNormalizingClassCountIn_of_le [Finite G] {p : ℕ} [Fact p.Prime]
    {P M : Subgroup G} (hP : IsPGroup p P) (hPM : P ≤ M) {a : ℕ} (ha : 1 ≤ a)
    (hPcard : Nat.card P = p ^ a) :
    a - 1 ≤ Group.nonSelfNormalizingClassCountIn M := by
  obtain ⟨S, hScard, hSprop, hSinj⟩ := hP.exists_finset_nonSelfNormalizing_lt ha hPcard
  rw [← hScard]
  refine Group.card_le_nonSelfNormalizingClassCountIn_of_injOn_natCard S (fun H hH ↦ ?_) hSinj
  have hHS := hSprop H hH
  exact Group.mem_nonSelfNormalizingSubgroupsIn_iff.mpr
    ⟨hHS.1, lt_of_lt_of_le hHS.2.1 hPM, hHS.2.2.2.1⟩

/-- If a finite $p$-subgroup $P < M$ of order $p^a$ ($1 \le a$) is not self-normalizing in `G`,
then it contributes at least $a$ conjugacy classes to `Group.nonSelfNormalizingClassCountIn M`. -/
theorem card_le_nonSelfNormalizingClassCountIn_of_lt_not_isSelfNormalizing [Finite G] {p : ℕ}
    [Fact p.Prime] {P M : Subgroup G} (hP : IsPGroup p P) (hPM : P < M) {a : ℕ} (ha : 1 ≤ a)
    (hPcard : Nat.card P = p ^ a) (hPnsn : ¬ P.IsSelfNormalizing) :
    a ≤ Group.nonSelfNormalizingClassCountIn M := by
  obtain ⟨T, hTcard, hTprop, hTinj⟩ :=
    hP.exists_finset_nonSelfNormalizing_of_not_isSelfNormalizing ha hPcard hPnsn
  rw [← hTcard]
  refine Group.card_le_nonSelfNormalizingClassCountIn_of_injOn_natCard T (fun H hH ↦ ?_) hTinj
  have hHT := hTprop H hH
  exact Group.mem_nonSelfNormalizingSubgroupsIn_iff.mpr
    ⟨hHT.1, lt_of_le_of_lt hHT.2.1 hPM, hHT.2.2.1⟩

end PGroupTower

end IsPGroup

/-! ### 2. Frattini Normal-Subgroup Lower Bounds -/

namespace Subgroup

section FrattiniBounds

variable {G : Type*} [Group G]

/-- **Frattini argument**: if $N \trianglelefteq G$ is a proper normal subgroup of a finite group
`G` and $P \in \mathrm{Syl}_p(N)$, then the normalizer $N_G(P)$ cannot be contained in $N$. -/
theorem not_normalizer_le_of_sylow_normal [Finite G] {N : Subgroup G} [N.Normal] (hN : N ≠ ⊤)
    {p : ℕ} [Fact p.Prime] (P : Sylow p N) :
    ¬ Subgroup.normalizer ((P : Subgroup N).map N.subtype : Set G) ≤ N := by
  intro hle
  have hsup : Subgroup.normalizer ((P : Subgroup N).map N.subtype : Set G) ⊔ N = ⊤ :=
    Sylow.normalizer_sup_eq_top P
  rw [sup_of_le_right hle] at hsup
  exact hN hsup

/-- Every Sylow $p$-subgroup of a proper normal subgroup $N \trianglelefteq G$ in a finite group
`G` is non-self-normalizing in `G`. -/
theorem not_isSelfNormalizing_sylow_map_of_normal [Finite G] {N : Subgroup G} [N.Normal]
    (hN : N ≠ ⊤) {p : ℕ} [Fact p.Prime] (P : Sylow p N) :
    ¬ ((P : Subgroup N).map N.subtype).IsSelfNormalizing := by
  intro hsn
  apply not_normalizer_le_of_sylow_normal hN P
  rw [hsn.normalizer_eq]
  exact Subgroup.map_subtype_le (P : Subgroup N)

/-- If $N \trianglelefteq G$ is a proper normal subgroup of a finite group `G` whose order has at
least two distinct prime factors, then
$\sum_{p \mid |N|} v_p(|N|) \le |\mathcal{D}_G(N)|$. -/
theorem sum_padicValNat_le_nonSelfNormalizingClassCountIn_of_normal [Finite G] {N : Subgroup G}
    [N.Normal] (hN : N ≠ ⊤) (hmulti : 2 ≤ (Nat.card N).primeFactors.card) :
    ∑ p ∈ (Nat.card N).primeFactors, padicValNat p (Nat.card N) ≤
      Group.nonSelfNormalizingClassCountIn N := by
  classical
  have hNpos : 0 < Nat.card N := Nat.card_pos
  have hNne : Nat.card N ≠ 0 := hNpos.ne'
  have hper_prime : ∀ p ∈ (Nat.card N).primeFactors,
      ∃ S : Finset (Subgroup G),
        S.card = padicValNat p (Nat.card N) ∧
          (∀ H ∈ S, H ≠ ⊥ ∧ H < N ∧ ¬ H.IsSelfNormalizing ∧
            Nat.card H ∣ p ^ padicValNat p (Nat.card N)) ∧
          (S : Set (Subgroup G)).InjOn fun H : Subgroup G ↦ Nat.card H := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_prime⟩
    have hpdvd : p ∣ Nat.card N := Nat.dvd_of_mem_primeFactors hp
    have ha_pos : 1 ≤ padicValNat p (Nat.card N) := by
      rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp_prime]
      exact hp_prime.factorization_pos_of_dvd hNne hpdvd
    obtain ⟨P₀⟩ : Nonempty (Sylow p N) := inferInstance
    let P : Subgroup G := (P₀ : Subgroup N).map N.subtype
    have hPcard : Nat.card P = p ^ padicValNat p (Nat.card N) := by
      rw [Subgroup.card_subtype, P₀.card_eq_multiplicity, Nat.padicValNat_def,
        Nat.multiplicity_eq_factorization hp_prime]
    have hP_pgroup : IsPGroup p P := P₀.isPGroup.map N.subtype
    have hPnsn : ¬ P.IsSelfNormalizing := not_isSelfNormalizing_sylow_map_of_normal hN P₀
    have hPlt : P < N := by
      refine lt_of_le_of_ne (Subgroup.map_subtype_le _) fun hEq ↦ ?_
      have hcardEq : p ^ padicValNat p (Nat.card N) = Nat.card N := by
        rw [← hPcard, hEq]
      have hother : ((Nat.card N).primeFactors.erase p).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hp]
        omega
      obtain ⟨q, hq⟩ := hother
      rw [Finset.mem_erase] at hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq.2
      have hqdvd : q ∣ p ^ padicValNat p (Nat.card N) := by
        rw [hcardEq]
        exact Nat.dvd_of_mem_primeFactors hq.2
      exact hq.1 ((Nat.dvd_prime hp_prime).mp
        (hq_prime.dvd_of_dvd_pow hqdvd) |>.resolve_left hq_prime.ne_one)
    obtain ⟨S, hScard, hSprop, hSinj⟩ :=
      hP_pgroup.exists_finset_nonSelfNormalizing_of_not_isSelfNormalizing
        ha_pos hPcard hPnsn
    refine ⟨S, hScard, fun H hH ↦ ?_, hSinj⟩
    have hHS := hSprop H hH
    exact ⟨hHS.1, lt_of_le_of_lt hHS.2.1 hPlt, hHS.2.2.1, hHS.2.2.2⟩
  choose S hScard hSprop hSinj using hper_prime
  let T : ℕ → Finset (Subgroup G) := fun p ↦
    if hp : p ∈ (Nat.card N).primeFactors then S p hp else ∅
  have hT_disj : ((Nat.card N).primeFactors : Set ℕ).PairwiseDisjoint T := by
    intro p hp q hq hpq
    rw [Finset.mem_coe] at hp hq
    change Disjoint (T p) (T q)
    rw [Finset.disjoint_left]
    intro H hHp hHq
    dsimp only [T] at hHp hHq
    rw [dite_eq_left hp] at hHp
    rw [dite_eq_left hq] at hHq
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hH1 := hSprop p hp H hHp
    have hH2 := hSprop q hq H hHq
    have hcard_gt : 1 < Nat.card H := (Subgroup.one_lt_card_iff_ne_bot H).mpr hH1.1
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hcard_gt.ne'
    have hrp : r = p := (Nat.dvd_prime hp_prime).mp
      (hr_prime.dvd_of_dvd_pow (hr_dvd.trans hH1.2.2.2)) |>.resolve_left hr_prime.ne_one
    have hrq : r = q := (Nat.dvd_prime hq_prime).mp
      (hr_prime.dvd_of_dvd_pow (hr_dvd.trans hH2.2.2.2)) |>.resolve_left hr_prime.ne_one
    exact hpq (hrp.symm.trans hrq)
  let U : Finset (Subgroup G) := (Nat.card N).primeFactors.biUnion T
  have hU_card : U.card = ∑ p ∈ (Nat.card N).primeFactors, padicValNat p (Nat.card N) := by
    rw [Finset.card_biUnion hT_disj]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    dsimp only [T]
    rw [dite_eq_left hp, hScard p hp]
  have hU_mem : ∀ H ∈ U, H ∈ Group.nonSelfNormalizingSubgroupsIn N := by
    intro H hH
    rcases Finset.mem_biUnion.mp hH with ⟨p, hp, hHp⟩
    dsimp only [T] at hHp
    rw [dite_eq_left hp] at hHp
    have hHS := hSprop p hp H hHp
    exact Group.mem_nonSelfNormalizingSubgroupsIn_iff.mpr ⟨hHS.1, hHS.2.1, hHS.2.2.1⟩
  have hU_inj : (U : Set (Subgroup G)).InjOn fun H : Subgroup G ↦ Nat.card H := by
    intro H hH K hK hcardEq
    rw [Finset.mem_coe, Finset.mem_biUnion] at hH hK
    rcases hH with ⟨p, hp, hHp⟩
    rcases hK with ⟨q, hq, hKq⟩
    dsimp only [T] at hHp hKq
    rw [dite_eq_left hp] at hHp
    rw [dite_eq_left hq] at hKq
    by_cases hpq : p = q
    · subst hpq
      exact hSinj p hp hHp hKq hcardEq
    · exfalso
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hH_prop := hSprop p hp H hHp
      have hK_prop := hSprop q hq K hKq
      have hcard_gt : 1 < Nat.card H := (Subgroup.one_lt_card_iff_ne_bot H).mpr hH_prop.1
      obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hcard_gt.ne'
      have hrp : r = p := (Nat.dvd_prime hp_prime).mp
        (hr_prime.dvd_of_dvd_pow (hr_dvd.trans hH_prop.2.2.2)) |>.resolve_left hr_prime.ne_one
      have hrq : r = q := (Nat.dvd_prime hq_prime).mp
        (hr_prime.dvd_of_dvd_pow ((hr_dvd.trans hcardEq.dvd).trans hK_prop.2.2.2)) |>.resolve_left
          hr_prime.ne_one
      exact hpq (hrp.symm.trans hrq)
  rw [← hU_card]
  exact Group.card_le_nonSelfNormalizingClassCountIn_of_injOn_natCard U hU_mem hU_inj

/-- If $N \trianglelefteq G$ is a proper nontrivial normal subgroup of a finite group `G`, then
$\sum_{p \mid |N|} v_p(|N|) \le |\mathcal{D}(G)|$. -/
theorem sum_padicValNat_le_nonSelfNormalizingClassCount_of_normal [Finite G] {N : Subgroup G}
    [N.Normal] (hNbot : N ≠ ⊥) (hNtop : N ≠ ⊤) :
    ∑ p ∈ (Nat.card N).primeFactors, padicValNat p (Nat.card N) ≤
      Group.nonSelfNormalizingClassCount G := by
  have hN_gt1 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).mpr hNbot
  have hNne : Nat.card N ≠ 0 := (Nat.zero_lt_of_lt hN_gt1).ne'
  have hpf_ne : (Nat.card N).primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.mpr hN_gt1
  by_cases hmulti : 2 ≤ (Nat.card N).primeFactors.card
  · have h1 := sum_padicValNat_le_nonSelfNormalizingClassCountIn_of_normal hNtop hmulti
    have h2 := Group.nonSelfNormalizingClassCount_quotient_add_countIn_add_one_le hNbot hNtop
    omega
  · have hcard1 : (Nat.card N).primeFactors.card = 1 := by
      have hpos : 0 < (Nat.card N).primeFactors.card := Finset.card_pos.mpr hpf_ne
      omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ (Nat.card N).primeFactors := by
      rw [hp_eq]
      exact Finset.mem_singleton_self p
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp_prime⟩
    have hNpow : Nat.card N = p ^ padicValNat p (Nat.card N) := by
      have hprod := Nat.prod_primeFactors_pow_factorization hNne
      rw [hp_eq, Finset.prod_singleton, Nat.factorization_def _ hp_prime,
        ← Nat.padicValNat_def] at hprod
      exact hprod
    have ha_pos : 1 ≤ padicValNat p (Nat.card N) := by
      rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp_prime]
      exact hp_prime.factorization_pos_of_dvd hNne (Nat.dvd_of_mem_primeFactors hp_mem)
    have hP_pgroup : IsPGroup p N := IsPGroup.of_card hNpow
    have hN_nsn : ¬ N.IsSelfNormalizing := Subgroup.normal_not_isSelfNormalizing_of_ne_top hNtop
    have hle := IsPGroup.card_le_nonSelfNormalizingClassCount_of_not_isSelfNormalizing
      hP_pgroup ha_pos hNpow hN_nsn
    simpa [hp_eq] using hle

/-- If $N \trianglelefteq G$ is a proper normal subgroup of a finite group `G` whose order has at
least two distinct prime factors, then $\omega(|N|) \le |\mathcal{D}_G(N)|$. -/
theorem card_primeFactors_le_nonSelfNormalizingClassCountIn_of_normal [Finite G] {N : Subgroup G}
    [N.Normal] (hN : N ≠ ⊤) (hmulti : 2 ≤ (Nat.card N).primeFactors.card) :
    (Nat.card N).primeFactors.card ≤ Group.nonSelfNormalizingClassCountIn N := by
  have hNne : Nat.card N ≠ 0 := Nat.card_pos.ne'
  have h1 : (Nat.card N).primeFactors.card ≤
      ∑ p ∈ (Nat.card N).primeFactors, padicValNat p (Nat.card N) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp_prime]
    exact hp_prime.factorization_pos_of_dvd hNne (Nat.dvd_of_mem_primeFactors hp)
  exact h1.trans (sum_padicValNat_le_nonSelfNormalizingClassCountIn_of_normal hN hmulti)

/-- If $N \trianglelefteq G$ is a proper nontrivial normal subgroup of a finite group `G`, then
the number of distinct prime factors of $|N|$ is at most $|\mathcal{D}(G)|$. -/
theorem card_primeFactors_le_nonSelfNormalizingClassCount_of_normal [Finite G] {N : Subgroup G}
    [N.Normal] (hNbot : N ≠ ⊥) (hNtop : N ≠ ⊤) :
    (Nat.card N).primeFactors.card ≤ Group.nonSelfNormalizingClassCount G := by
  have hNne : Nat.card N ≠ 0 := Nat.card_pos.ne'
  have h1 : (Nat.card N).primeFactors.card ≤
      ∑ p ∈ (Nat.card N).primeFactors, padicValNat p (Nat.card N) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp_prime]
    exact hp_prime.factorization_pos_of_dvd hNne (Nat.dvd_of_mem_primeFactors hp)
  exact h1.trans (sum_padicValNat_le_nonSelfNormalizingClassCount_of_normal hNbot hNtop)

/-- Any $p$-subgroup $N \le G$ of order $p^a$ ($1 \le a$) in a finite group `G`
satisfies $a - 1 \le |\mathcal{D}_G(N)|$. -/
theorem sub_one_le_nonSelfNormalizingClassCountIn_of_natCard_eq_pow [Finite G] {N : Subgroup G}
    {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hcard : Nat.card N = p ^ a) :
    a - 1 ≤ Group.nonSelfNormalizingClassCountIn N := by
  have : Fact p.Prime := ⟨hp⟩
  exact IsPGroup.card_sub_one_le_nonSelfNormalizingClassCountIn_of_le
    (IsPGroup.of_card hcard) le_rfl ha hcard

end FrattiniBounds

end Subgroup

/-! ### 3. Concrete Examples -/

section ConcreteExamples

/-- A cyclic group of prime order `Multiplicative (ZMod p)` has zero nontrivial
non-self-normalizing conjugacy classes. -/
theorem Group.nonSelfNormalizingClassCount_multiplicative_zmod_prime {p : ℕ} [Fact p.Prime] :
    Group.nonSelfNormalizingClassCount (Multiplicative (ZMod p)) = 0 := by
  refine Group.nonSelfNormalizingClassCount_eq_zero_of_natCard_prime (Fact.out : p.Prime) ?_
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The dihedral group `DihedralGroup 4` of order $8 = 2^3$ satisfies
$2 \le |\mathcal{D}(D_8)|$. -/
theorem DihedralGroup.two_le_nonSelfNormalizingClassCount_four :
    2 ≤ Group.nonSelfNormalizingClassCount (DihedralGroup 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (⊤ : Subgroup (DihedralGroup 4)) = 2 ^ 3 := by
    rw [Subgroup.card_top, DihedralGroup.nat_card]
    norm_num
  have hpg : IsPGroup 2 (⊤ : Subgroup (DihedralGroup 4)) := IsPGroup.of_card hcard
  have hle := hpg.card_sub_one_le_nonSelfNormalizingClassCount_of_le (a := 3) (by decide) hcard
  simpa using hle

/-- In `Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)`, the first factor forms a proper
nontrivial normal subgroup isomorphic to `Equiv.Perm (Fin 3)` of order $6$, yielding the
Frattini lower bound $2 \le |\mathcal{D}_G(N)|$ and $2 \le |\mathcal{D}(G)|$. -/
theorem Group.two_le_nonSelfNormalizingClassCount_perm_fin_three_prod_zmod_two :
    ∃ N : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)),
      N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ Nonempty (N ≃* Equiv.Perm (Fin 3)) ∧
        2 ≤ Group.nonSelfNormalizingClassCountIn N ∧
        2 ≤ Group.nonSelfNormalizingClassCount
          (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) := by
  let N : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) :=
    (⊤ : Subgroup (Equiv.Perm (Fin 3))).prod (⊥ : Subgroup (Multiplicative (ZMod 2)))
  have hN_norm : N.Normal := inferInstance
  have hN_equiv : N ≃* Equiv.Perm (Fin 3) :=
    { toFun := fun x ↦ x.val.1
      invFun := fun σ ↦ ⟨(σ, 1), trivial, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, _, hz⟩ ↦
        Subtype.ext (Prod.ext rfl (Subgroup.mem_bot.mp hz).symm)
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hPerm_card : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hN_card : Nat.card N = 6 := by
    rw [Nat.card_congr hN_equiv.toEquiv, hPerm_card]
  have hG_card : Nat.card (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) = 12 := by
    rw [Nat.card_prod, hPerm_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hN_bot : N ≠ ⊥ := by
    refine (Subgroup.one_lt_card_iff_ne_bot N).mp ?_
    omega
  have hN_top : N ≠ ⊤ := by
    intro htop
    have hc := congrArg (fun K : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) ↦
      Nat.card K) htop
    rw [Subgroup.card_top, hN_card, hG_card] at hc
    omega
  have hpf : (Nat.card N).primeFactors = {2, 3} := by
    have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    rw [hN_card, h6, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  have hpf_card : (Nat.card N).primeFactors.card = 2 := by
    rw [hpf]
    decide
  have hIn : 2 ≤ Group.nonSelfNormalizingClassCountIn N := by
    simpa [hpf_card] using
      Subgroup.card_primeFactors_le_nonSelfNormalizingClassCountIn_of_normal hN_top
        (by omega)
  have hAll : 2 ≤ Group.nonSelfNormalizingClassCount
      (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) := by
    simpa [hpf_card] using
      Subgroup.card_primeFactors_le_nonSelfNormalizingClassCount_of_normal hN_bot hN_top
  exact ⟨N, hN_norm, hN_bot, hN_top, ⟨hN_equiv⟩, hIn, hAll⟩

end ConcreteExamples
