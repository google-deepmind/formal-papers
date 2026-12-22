module

public import PaperLib.GroupTheory.SubgroupGrowth.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Finiteness
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Polycyclic Groups, Cyclic-Quotient Subgroup Growth Bounds, and Hirsch's Theorem

Theory of polycyclic series and polycyclic groups, quantitative subgroup growth bounds along
normal extensions with cyclic quotients, central commutator bilinearity and finite generation of
lower central series quotients, closure properties of polycyclic groups (subgroups, quotients,
extensions, finite products, finitely generated commutative groups, and finite solvable groups),
Hirsch's theorem that every finitely generated nilpotent group is polycyclic, and `[Nontrivial]`
positive and negative witnesses on `DihedralGroup 0` and `FreeGroup (Fin 2)`.

## Main declarations

- `Subgroup.IsPolycyclicSeries`, `Subgroup.isPolycyclicSeries_def`,
  `Subgroup.isPolycyclicSeries_iff`, `Group.IsPolycyclic`, `Group.isPolycyclic_def`,
  `Group.isPolycyclic_iff`.
- `Group.eq_zpowers_pow_of_index_eq`, `Group.subgroupsOfIndex_subsingleton_of_isCyclic`,
  `Group.subgroupGrowth_le_one_of_isCyclic`, `Group.cumulSubgroupGrowth_le_of_isCyclic`,
  `Group.HasFiniteSubgroupGrowth.of_normal_quotient_isCyclic`,
  `Group.subgroupGrowth_le_sum_divisors_of_normal_quotient_isCyclic`,
  `Group.sum_divisors_mul_subgroupGrowth_le_sq_mul_cumulSubgroupGrowth`,
  `Group.subgroupGrowth_le_sq_mul_cumulSubgroupGrowth_of_normal_quotient_isCyclic`.
- `Group.commutatorElement_mem_lowerCentralSeries_succ`, `Group.LowerCentralSeriesQuotient`,
  `Group.LowerCentralQuotient`,
  `Group.map_lowerCentralSeries_le_center_quotient`, `Group.lowerCentralQuotientToQuotient`,
  `Group.instIsMulCommutativeLowerCentralQuotient`, `Group.instCommGroupLowerCentralQuotient`,
  `Group.lowerCentralQuotientToQuotient_injective`, `Group.lowerCentralCommutatorBihom`,
  `Group.lowerCentralCommutatorBihom_mk_mk`, `Group.instFGLowerCentralQuotient`.
- `Group.IsPolycyclic.fg`, `Group.IsPolycyclic.isSolvable`, `Group.isPolycyclic_congr`,
  `Group.instIsPolycyclicOfSubsingleton`, `Group.instIsPolycyclicOfIsCyclic`,
  `Group.IsPolycyclic.of_surjective`, `Group.instIsPolycyclicQuotient`,
  `Group.IsPolycyclic.subgroup`, `Group.IsPolycyclic.of_normal_of_quotient`,
  `Group.instIsPolycyclicProd`, `Group.instIsPolycyclicPi`, `Group.IsPolycyclic.of_commGroup_fg`,
  `Group.IsPolycyclic.of_finite_isSolvable`, `Group.IsPolycyclic.of_fg_isNilpotent`,
  `DihedralGroup.instIsPolycyclicZero`, `DihedralGroup.not_isMulCommutative_zero`,
  `Subgroup.isPolycyclicSeries_bot_top_multiplicative_int`,
  `Subgroup.not_isPolycyclicSeries_bot_top_dihedralGroup_zero`,
  `Group.not_isPolycyclic_freeGroup_two`.
-/
public section

open scoped commutatorElement
/-! ### Polycyclic Series and Polycyclic Groups -/

namespace Subgroup
section PolycyclicSeries
variable {G : Type*} [Group G] {r : ℕ}

/-- A finite subgroup chain `S : Fin (r + 1) → Subgroup G` is a polycyclic series of `G` if
`S 0 = ⊥`, `S (Fin.last r) = ⊤`, `S i.castSucc ≤ S i.succ` for every `i : Fin r`, and each
step `S i.castSucc` is normal in `S i.succ` with cyclic quotient. -/
def IsPolycyclicSeries (S : Fin (r + 1) → Subgroup G) : Prop :=
  S 0 = ⊥ ∧ S (Fin.last r) = ⊤ ∧ (∀ i : Fin r, S i.castSucc ≤ S i.succ) ∧
    ∀ i : Fin r, ∃ hN : ((S i.castSucc).subgroupOf (S i.succ)).Normal,
      have : ((S i.castSucc).subgroupOf (S i.succ)).Normal := hN
      IsCyclic (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))

/-- Definitional unfolding of `Subgroup.IsPolycyclicSeries`. -/
theorem isPolycyclicSeries_def (S : Fin (r + 1) → Subgroup G) :
    IsPolycyclicSeries S =
      (S 0 = ⊥ ∧ S (Fin.last r) = ⊤ ∧ (∀ i : Fin r, S i.castSucc ≤ S i.succ) ∧
        ∀ i : Fin r, ∃ hN : ((S i.castSucc).subgroupOf (S i.succ)).Normal,
          have : ((S i.castSucc).subgroupOf (S i.succ)).Normal := hN
          IsCyclic (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))) := by
  rw [IsPolycyclicSeries]

/-- Unfolding equivalence characterizing `Subgroup.IsPolycyclicSeries S`. -/
@[simp, grind =] theorem isPolycyclicSeries_iff {S : Fin (r + 1) → Subgroup G} :
    IsPolycyclicSeries S ↔
      S 0 = ⊥ ∧ S (Fin.last r) = ⊤ ∧ (∀ i : Fin r, S i.castSucc ≤ S i.succ) ∧
        ∀ i : Fin r, ∃ hN : ((S i.castSucc).subgroupOf (S i.succ)).Normal,
          have : ((S i.castSucc).subgroupOf (S i.succ)).Normal := hN
          IsCyclic (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) := by
  rw [isPolycyclicSeries_def]

/-- The initial term `S 0` of a polycyclic series is `⊥`. -/
theorem IsPolycyclicSeries.bot_eq {S : Fin (r + 1) → Subgroup G}
    (hS : IsPolycyclicSeries S) : S 0 = ⊥ := hS.1

/-- The terminal term `S (Fin.last r)` of a polycyclic series is `⊤`. -/
theorem IsPolycyclicSeries.last_eq {S : Fin (r + 1) → Subgroup G}
    (hS : IsPolycyclicSeries S) : S (Fin.last r) = ⊤ := hS.2.1

/-- Successive terms of a polycyclic series satisfy `S i.castSucc ≤ S i.succ`. -/
theorem IsPolycyclicSeries.castSucc_le_succ {S : Fin (r + 1) → Subgroup G}
    (hS : IsPolycyclicSeries S) (i : Fin r) : S i.castSucc ≤ S i.succ := hS.2.2.1 i

/-- Every polycyclic series is monotone on `Fin (r + 1)`. -/
theorem IsPolycyclicSeries.monotone {S : Fin (r + 1) → Subgroup G}
    (hS : IsPolycyclicSeries S) : Monotone S := Fin.monotone_iff_le_succ.mpr hS.castSucc_le_succ

/-- Each step `(S i.castSucc).subgroupOf (S i.succ)` of a polycyclic series is normal. -/
theorem IsPolycyclicSeries.normal_subgroupOf {S : Fin (r + 1) → Subgroup G}
    (hS : IsPolycyclicSeries S) (i : Fin r) :
    ((S i.castSucc).subgroupOf (S i.succ)).Normal := (hS.2.2.2 i).1

/-- Each factor quotient `↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)` of a polycyclic
series is cyclic. -/
theorem IsPolycyclicSeries.isCyclic_quotient {S : Fin (r + 1) → Subgroup G}
    (hS : IsPolycyclicSeries S) (i : Fin r) :
    have := hS.normal_subgroupOf i
    IsCyclic (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) := (hS.2.2.2 i).2
end PolycyclicSeries
end Subgroup

namespace Group

/-- A group `G` is polycyclic if it admits a finite subnormal series with cyclic quotients. -/
class IsPolycyclic (G : Type*) [Group G] : Prop where
  /-- Existence of a finite polycyclic series of subgroups of `G`. -/
  exists_isPolycyclicSeries :
    ∃ (r : ℕ) (S : Fin (r + 1) → Subgroup G), Subgroup.IsPolycyclicSeries S

/-- Definitional characterization of `Group.IsPolycyclic`. -/
theorem isPolycyclic_def (G : Type*) [Group G] :
    IsPolycyclic G ↔ ∃ (r : ℕ) (S : Fin (r + 1) → Subgroup G), Subgroup.IsPolycyclicSeries S :=
  ⟨fun h ↦ h.exists_isPolycyclicSeries, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence characterizing `Group.IsPolycyclic G`. -/
@[simp, grind =] theorem isPolycyclic_iff {G : Type*} [Group G] :
    IsPolycyclic G ↔ ∃ (r : ℕ) (S : Fin (r + 1) → Subgroup G), Subgroup.IsPolycyclicSeries S :=
  isPolycyclic_def G

/-! ### Cyclic Subgroup Uniqueness and Cyclic-Quotient Subgroup Growth Bound -/

section CyclicQuotientBound
section CyclicGroup
variable {Q : Type*} [Group Q]

/-- In a group `Q` generated by `g`, every subgroup `K` of index `k` equals
`Subgroup.zpowers (g ^ k)`. -/
theorem eq_zpowers_pow_of_index_eq {g : Q} (hg : ∀ x : Q, x ∈ Subgroup.zpowers g)
    {K : Subgroup Q} {k : ℕ} (hK : K.index = k) : K = Subgroup.zpowers (g ^ k) := by
  let ν : Multiplicative ℤ →* Q := zpowersHom Q g
  have hν : Function.Surjective ν := fun x ↦
    let ⟨q, hq⟩ := hg x; ⟨Multiplicative.ofAdd q, (zpowersHom_apply Q g q).trans hq⟩
  have hidx : (Subgroup.toAddSubgroup' (K.comap ν)).index = k := by
    change (K.comap ν).index = k; rw [Subgroup.index_comap_of_surjective K hν, hK]
  have hadd : Subgroup.toAddSubgroup' (K.comap ν) = AddSubgroup.zmultiples (k : ℤ) :=
    eq_zmultiples_of_index_eq hidx
  rw [← Subgroup.map_comap_eq_self_of_surjective hν K]
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    let z : ℤ := Multiplicative.toAdd m
    have hz : z ∈ AddSubgroup.zmultiples (k : ℤ) := by rwa [← hadd]
    obtain ⟨q, hq⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    exact ⟨q, by rw [show m = Multiplicative.ofAdd z from rfl, zpowersHom_apply, toAdd_ofAdd,
      ← hq, zsmul_eq_mul, Int.cast_id, mul_comm, zpow_mul, zpow_natCast]⟩
  · rintro ⟨q, rfl⟩
    refine ⟨Multiplicative.ofAdd ((k : ℤ) * q), ?_, ?_⟩
    · have hz : (k : ℤ) * q ∈ AddSubgroup.zmultiples (k : ℤ) :=
        AddSubgroup.mem_zmultiples_iff.mpr ⟨q, by rw [zsmul_eq_mul, Int.cast_id, mul_comm]⟩
      rwa [← hadd] at hz
    · rw [zpowersHom_apply, toAdd_ofAdd, zpow_mul, zpow_natCast]

variable [IsCyclic Q]

/-- Every cyclic group has finite subgroup growth. -/
instance instHasFiniteSubgroupGrowthOfIsCyclic : HasFiniteSubgroupGrowth Q := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  exact HasFiniteSubgroupGrowth.of_surjective (zpowersHom Q g) fun x ↦
    let ⟨q, hq⟩ := hg x; ⟨Multiplicative.ofAdd q, (zpowersHom_apply Q g q).trans hq⟩

/-- A cyclic group has at most one subgroup of each index `k : ℕ`. -/
theorem subgroupsOfIndex_subsingleton_of_isCyclic (k : ℕ) :
    (subgroupsOfIndex Q k).Subsingleton := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  intro K₁ hK₁ K₂ hK₂
  rw [eq_zpowers_pow_of_index_eq hg (mem_subgroupsOfIndex_iff.mp hK₁),
    eq_zpowers_pow_of_index_eq hg (mem_subgroupsOfIndex_iff.mp hK₂)]

/-- For any cyclic group `Q` and `k : ℕ`, `subgroupGrowth Q k ≤ 1`. -/
theorem subgroupGrowth_le_one_of_isCyclic (k : ℕ) : subgroupGrowth Q k ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [subgroupGrowth_of_ne_zero hk, Nat.card_coe_set_eq]
    rcases (subgroupsOfIndex Q k).eq_empty_or_nonempty with h | ⟨H, hH⟩
    · simp [h]
    · have hsub := subgroupsOfIndex_subsingleton_of_isCyclic (Q := Q) k
      simp [Set.eq_singleton_iff_unique_mem.mpr ⟨hH, fun K hK ↦ hsub hK hH⟩]

/-- For any cyclic group `Q` and cutoff `N : ℕ`, `cumulSubgroupGrowth Q N ≤ N`. -/
theorem cumulSubgroupGrowth_le_of_isCyclic (N : ℕ) : cumulSubgroupGrowth Q N ≤ N := by
  rw [cumulSubgroupGrowth_eq_sum_Icc]
  refine (Finset.sum_le_sum fun k _ ↦ subgroupGrowth_le_one_of_isCyclic k).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
end CyclicGroup

section Extension
variable {G : Type*} [Group G]
private lemma rel_of_sigma_quotient_eq {K : Type*} [Group K] {M₁ M₂ : Subgroup K} {u₁ u₂ : K}
    (h : (⟨M₁, (u₁ : K ⧸ M₁)⟩ : Σ M : Subgroup K, K ⧸ M) = ⟨M₂, (u₂ : K ⧸ M₂)⟩) :
    M₁ = M₂ ∧ u₁⁻¹ * u₂ ∈ M₁ := by
  obtain ⟨hM, hq⟩ := Sigma.mk.inj_iff.mp h
  subst hM; exact ⟨rfl, QuotientGroup.eq.mp (eq_of_heq hq)⟩

private lemma exists_lift_mem_of_cyclic_quotient {N : Subgroup G} [N.Normal] {zbar : G ⧸ N}
    (hzbar : ∀ q : G ⧸ N, q ∈ Subgroup.zpowers zbar) {z : G} (hz : QuotientGroup.mk' N z = zbar)
    (H : Subgroup G) : ∃ h₀ ∈ H,
      QuotientGroup.mk' N h₀ = QuotientGroup.mk' N (z ^ (H.map (QuotientGroup.mk' N)).index) := by
  let π := QuotientGroup.mk' N
  have hmap : H.map π = Subgroup.zpowers (zbar ^ (H.map π).index) :=
    eq_zpowers_pow_of_index_eq hzbar rfl
  rw [← Subgroup.mem_map, map_pow, hz]
  exact hmap.ge (Subgroup.mem_zpowers (zbar ^ (H.map π).index))

private lemma le_of_subgroupOf_eq_of_map_eq {N : Subgroup G} [N.Normal]
    {A B : Subgroup G} (hAB : A.subgroupOf N = B.subgroupOf N) {w : G} (hwA : w ∈ A) (hwB : w ∈ B)
    (hmap : A.map (QuotientGroup.mk' N) ≤ Subgroup.zpowers (QuotientGroup.mk' N w)) : A ≤ B := by
  let π := QuotientGroup.mk' N
  intro x hx
  have hπx : π x ∈ Subgroup.zpowers (π w) := hmap ⟨x, hx, rfl⟩
  obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.mp hπx
  have hker : (w ^ q)⁻¹ * x ∈ N :=
    (QuotientGroup.eq (s := N)).mp (by change π (w ^ q) = π x; rw [map_zpow, hq])
  have hmemA : (⟨(w ^ q)⁻¹ * x, hker⟩ : ↥N) ∈ A.subgroupOf N :=
    Subgroup.mem_subgroupOf.mpr (A.mul_mem (A.inv_mem (A.zpow_mem hwA q)) hx)
  have hmemB : (w ^ q)⁻¹ * x ∈ B := Subgroup.mem_subgroupOf.mp (hAB ▸ hmemA)
  simpa [mul_assoc] using B.mul_mem (B.zpow_mem hwB q) hmemB

private lemma exists_injective_subgroupsOfIndex_cyclic_quotient (N : Subgroup G) [N.Normal]
    [IsCyclic (G ⧸ N)] {n : ℕ} (hn : n ≠ 0) :
    ∃ Θ : ↥(subgroupsOfIndex G n) →
        Σ m : ↥(n.divisors), Σ M : ↥(subgroupsOfIndex N m.val), ↥N ⧸ M.val,
      Function.Injective Θ := by
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hker : π.ker = N := QuotientGroup.ker_mk' N
  obtain ⟨zbar, hzbar⟩ := IsCyclic.exists_generator (α := G ⧸ N)
  obtain ⟨z, hz⟩ := hπ zbar
  have hfac : ∀ H : ↥(subgroupsOfIndex G n),
      (H.val.map π).index * (H.val.subgroupOf N).index = n := fun H ↦ by
    have h := H.val.index_map_mul_relIndex_ker π hπ
    rwa [hker, mem_subgroupsOfIndex_iff.mp H.property] at h
  have hdiv : ∀ H : ↥(subgroupsOfIndex G n), (H.val.subgroupOf N).index ∈ n.divisors := fun H ↦
    Nat.mem_divisors.mpr ⟨⟨(H.val.map π).index, by rw [mul_comm, hfac H]⟩, hn⟩
  choose h₀ hh₀ hπh₀ using fun H : ↥(subgroupsOfIndex G n) ↦
    exists_lift_mem_of_cyclic_quotient hzbar hz H.val
  have hu₀ : ∀ H : ↥(subgroupsOfIndex G n),
      (z ^ (H.val.map π).index)⁻¹ * h₀ H ∈ N := fun H ↦ QuotientGroup.eq.mp (hπh₀ H).symm
  refine ⟨fun H ↦ ⟨⟨(H.val.subgroupOf N).index, hdiv H⟩,
    ⟨H.val.subgroupOf N, mem_subgroupsOfIndex_iff.mpr rfl⟩,
    ((⟨(z ^ (H.val.map π).index)⁻¹ * h₀ H, hu₀ H⟩ : ↥N) : ↥N ⧸ H.val.subgroupOf N)⟩, ?_⟩
  intro H₁ H₂ hΘ
  let forget : (Σ m : ↥(n.divisors), Σ M : ↥(subgroupsOfIndex N m.val), ↥N ⧸ M.val) →
      (Σ M : Subgroup N, ↥N ⧸ M) := fun p ↦ ⟨p.2.1.val, p.2.2⟩
  obtain ⟨hM, hrel⟩ := rel_of_sigma_quotient_eq (congrArg forget hΘ)
  change H₁.val.subgroupOf N = H₂.val.subgroupOf N at hM
  have hm : (H₁.val.subgroupOf N).index = (H₂.val.subgroupOf N).index := congrArg Subgroup.index hM
  have hm0 : (H₁.val.subgroupOf N).index ≠ 0 := (Nat.pos_of_mem_divisors (hdiv H₁)).ne'
  have hk : (H₁.val.map π).index = (H₂.val.map π).index :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hm0) (by rw [hfac H₁, hm, hfac H₂])
  have hrelG : ((z ^ (H₁.val.map π).index)⁻¹ * h₀ H₁)⁻¹ *
      ((z ^ (H₁.val.map π).index)⁻¹ * h₀ H₂) ∈ H₁.val := by
    have hrel' : ((z ^ (H₁.val.map π).index)⁻¹ * h₀ H₁)⁻¹ *
        ((z ^ (H₂.val.map π).index)⁻¹ * h₀ H₂) ∈ H₁.val := Subgroup.mem_subgroupOf.mp hrel
    rwa [← hk] at hrel'
  have hh₂_in_H₁ : h₀ H₂ ∈ H₁.val := by
    have hprod := H₁.val.mul_mem (hh₀ H₁) hrelG
    have heq : h₀ H₁ * (((z ^ (H₁.val.map π).index)⁻¹ * h₀ H₁)⁻¹ *
        ((z ^ (H₁.val.map π).index)⁻¹ * h₀ H₂)) = h₀ H₂ := by group
    rwa [heq] at hprod
  have hπw : π (h₀ H₂) = zbar ^ (H₁.val.map π).index := by rw [hπh₀ H₂, ← hk, map_pow, hz]
  have hmap₁ : H₁.val.map π = Subgroup.zpowers (zbar ^ (H₁.val.map π).index) :=
    eq_zpowers_pow_of_index_eq hzbar rfl
  have hmap₂ : H₂.val.map π = Subgroup.zpowers (zbar ^ (H₁.val.map π).index) :=
    hk ▸ eq_zpowers_pow_of_index_eq hzbar rfl
  exact Subtype.ext (le_antisymm
    (le_of_subgroupOf_eq_of_map_eq hM hh₂_in_H₁ (hh₀ H₂) (by rw [hmap₁, hπw]))
    (le_of_subgroupOf_eq_of_map_eq hM.symm (hh₀ H₂) hh₂_in_H₁ (by rw [hmap₂, hπw])))

/-- If `N` is a normal subgroup of `G` with cyclic quotient `G ⧸ N` and
`[HasFiniteSubgroupGrowth N]`, then `G` has finite subgroup growth. -/
theorem HasFiniteSubgroupGrowth.of_normal_quotient_isCyclic (N : Subgroup G) [N.Normal]
    [IsCyclic (G ⧸ N)] [HasFiniteSubgroupGrowth N] : HasFiniteSubgroupGrowth G where
  finite_subgroupsOfIndex {n} hn := by
    obtain ⟨Θ, hΘ⟩ := exists_injective_subgroupsOfIndex_cyclic_quotient N hn
    have : ∀ m : ↥(n.divisors), Finite ↥(subgroupsOfIndex N m.val) := fun m ↦
      HasFiniteSubgroupGrowth.finite_subgroupsOfIndex (Nat.pos_of_mem_divisors m.property).ne'
    have : ∀ (m : ↥(n.divisors)) (M : ↥(subgroupsOfIndex N m.val)), Finite (↥N ⧸ M.val) := fun m M ↦
      have := finiteIndex_of_mem_subgroupsOfIndex
          (Nat.pos_of_mem_divisors m.property).ne' M.property
      inferInstance
    exact Set.finite_coe_iff.mp (Finite.of_injective Θ hΘ)

/-- For a normal subgroup `N` of `G` with cyclic quotient `G ⧸ N`, `[HasFiniteSubgroupGrowth N]`,
and `n ≠ 0`, `subgroupGrowth G n ≤ ∑ m ∈ n.divisors, m * subgroupGrowth N m`. -/
theorem subgroupGrowth_le_sum_divisors_of_normal_quotient_isCyclic (N : Subgroup G) [N.Normal]
    [IsCyclic (G ⧸ N)] [HasFiniteSubgroupGrowth N] {n : ℕ} (hn : n ≠ 0) :
    subgroupGrowth G n ≤ ∑ m ∈ n.divisors, m * subgroupGrowth N m := by
  obtain ⟨Θ, hΘ⟩ := exists_injective_subgroupsOfIndex_cyclic_quotient N hn
  have : ∀ m : ↥(n.divisors), Finite ↥(subgroupsOfIndex N m.val) := fun m ↦
    HasFiniteSubgroupGrowth.finite_subgroupsOfIndex (Nat.pos_of_mem_divisors m.property).ne'
  have : ∀ (m : ↥(n.divisors)) (M : ↥(subgroupsOfIndex N m.val)), Finite (↥N ⧸ M.val) := fun m M ↦
    have := finiteIndex_of_mem_subgroupsOfIndex (Nat.pos_of_mem_divisors m.property).ne' M.property
    inferInstance
  rw [subgroupGrowth_of_ne_zero hn]
  refine (Nat.card_le_card_of_injective Θ hΘ).trans_eq ?_
  classical
  have hinner : ∀ m : ↥(n.divisors),
      Nat.card (Σ M : ↥(subgroupsOfIndex N m.val), ↥N ⧸ M.val) =
          m.val * subgroupGrowth N m.val := by
    intro m
    let _ : Fintype ↥(subgroupsOfIndex N m.val) := Fintype.ofFinite _
    have hquot : ∀ M : ↥(subgroupsOfIndex N m.val), Nat.card (↥N ⧸ M.val) = m.val := fun M ↦
      mem_subgroupsOfIndex_iff.mp M.property
    rw [Nat.card_sigma]
    simp only [hquot, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, ← subgroupGrowth_of_ne_zero
          (Nat.pos_of_mem_divisors m.property).ne',
      mul_comm]
  rw [Nat.card_sigma]; simp only [hinner]
  exact Finset.sum_coe_sort n.divisors fun m ↦ m * subgroupGrowth N m

/-- For any group `H` with `[HasFiniteSubgroupGrowth H]` and `n ≠ 0`,
`∑ m ∈ n.divisors, m * subgroupGrowth H m ≤ n ^ 2 * cumulSubgroupGrowth H n`. -/
theorem sum_divisors_mul_subgroupGrowth_le_sq_mul_cumulSubgroupGrowth (H : Type*) [Group H]
    [HasFiniteSubgroupGrowth H] {n : ℕ} (hn : n ≠ 0) :
    ∑ m ∈ n.divisors, m * subgroupGrowth H m ≤ n ^ 2 * cumulSubgroupGrowth H n := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun m hm ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,
      Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors hm)⟩
  have hcard : n.divisors.card ≤ n := by
    refine (Finset.card_le_card hsub).trans_eq ?_; rw [Nat.card_Icc]; omega
  calc
    ∑ m ∈ n.divisors, m * subgroupGrowth H m
      ≤ ∑ _m ∈ n.divisors, n * cumulSubgroupGrowth H n := Finset.sum_le_sum fun m hm ↦ by
        have hmn : m ≤ n := Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors hm)
        exact Nat.mul_le_mul hmn (subgroupGrowth_le_cumulSubgroupGrowth hmn)
    _ = n.divisors.card * (n * cumulSubgroupGrowth H n) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * (n * cumulSubgroupGrowth H n) := Nat.mul_le_mul_right _ hcard
    _ = n ^ 2 * cumulSubgroupGrowth H n := by ring

/-- For a normal subgroup `N` of `G` with cyclic quotient `G ⧸ N`, `[HasFiniteSubgroupGrowth N]`,
and `n ≠ 0`, `subgroupGrowth G n ≤ n ^ 2 * cumulSubgroupGrowth N n`. -/
theorem subgroupGrowth_le_sq_mul_cumulSubgroupGrowth_of_normal_quotient_isCyclic (N : Subgroup G)
    [N.Normal] [IsCyclic (G ⧸ N)] [HasFiniteSubgroupGrowth N] {n : ℕ} (hn : n ≠ 0) :
    subgroupGrowth G n ≤ n ^ 2 * cumulSubgroupGrowth N n :=
  (subgroupGrowth_le_sum_divisors_of_normal_quotient_isCyclic N hn).trans
    (sum_divisors_mul_subgroupGrowth_le_sq_mul_cumulSubgroupGrowth N hn)
end Extension
end CyclicQuotientBound

/-! ### Central Commutator Bilinearity and Lower Central Series Quotients -/

section LowerCentralQuotients
/-- For any `g : G` and `y ∈ (⊤ : Subgroup G).lowerCentralSeries k`, the commutator `⁅g, y⁆`
belongs to `(⊤ : Subgroup G).lowerCentralSeries (k + 1)`. -/
theorem commutatorElement_mem_lowerCentralSeries_succ {G : Type*} [Group G] {k : ℕ}
    (g : G) {y : G} (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries k) :
    ⁅g, y⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
  rw [← commutatorElement_inv]
  exact inv_mem (Subgroup.commutator_mem_commutator hy (Subgroup.mem_top g))

/-- The image of `(⊤ : Subgroup G).lowerCentralSeries k` in the quotient
`G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)` is central. -/
theorem map_lowerCentralSeries_le_center_quotient (G : Type*) [Group G] (k : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries k).map
      (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 1))) ≤
    Subgroup.center (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) := by
  rintro _ ⟨y, hy, rfl⟩; rw [Subgroup.mem_center_iff]; intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  change ((g * y : G) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) = ((y * g : G) : G ⧸ _)
  rw [QuotientGroup.eq]
  have heq : (g * y)⁻¹ * (y * g) = ⁅y⁻¹, g⁻¹⁆ := by rw [commutatorElement_def]; group
  rw [heq]; exact Subgroup.commutator_mem_commutator (inv_mem hy) (Subgroup.mem_top g⁻¹)

/-- The quotient `G ⧸ (⊤ : Subgroup G).lowerCentralSeries k` of `G` by its `k`-th lower central
series subgroup. -/
abbrev LowerCentralSeriesQuotient (G : Type*) [Group G] (k : ℕ) : Type _ :=
  G ⧸ (⊤ : Subgroup G).lowerCentralSeries k

/-- The `k`-th lower central series factor quotient of `G`, corresponding to
$\gamma_{k+1}(G) / \gamma_{k+2}(G)$. -/
abbrev LowerCentralQuotient (G : Type*) [Group G] (k : ℕ) : Type _ :=
  ↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
    (((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
      ((⊤ : Subgroup G).lowerCentralSeries k))

/-- Every lower central series factor quotient `LowerCentralQuotient G k` is commutative. -/
instance instIsMulCommutativeLowerCentralQuotient (G : Type*) [Group G] (k : ℕ) :
    IsMulCommutative (LowerCentralQuotient G k) :=
  ⟨⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    change ((x * y : ↥((⊤ : Subgroup G).lowerCentralSeries k)) : LowerCentralQuotient G k) =
      ((y * x : ↥((⊤ : Subgroup G).lowerCentralSeries k)) : LowerCentralQuotient G k)
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    change ((x : G) * (y : G))⁻¹ * ((y : G) * (x : G)) ∈
      (⊤ : Subgroup G).lowerCentralSeries (k + 1)
    have heq : ((x : G) * (y : G))⁻¹ * ((y : G) * (x : G)) = ⁅(y : G)⁻¹, (x : G)⁻¹⁆ := by
      rw [commutatorElement_def]; group
    rw [heq]; exact Subgroup.commutator_mem_commutator (inv_mem y.property) (Subgroup.mem_top
        (x : G)⁻¹)⟩⟩

/-- Canonical `CommGroup` structure on `LowerCentralQuotient G k`. -/
instance instCommGroupLowerCentralQuotient (G : Type*) [Group G] (k : ℕ) :
    CommGroup (LowerCentralQuotient G k) :=
  { (inferInstance : Group (LowerCentralQuotient G k)) with mul_comm := mul_comm' }

/-- Canonical injective homomorphism from `LowerCentralQuotient G k` into
`G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)`. -/
def lowerCentralQuotientToQuotient (G : Type*) [Group G] (k : ℕ) :
    LowerCentralQuotient G k →* LowerCentralSeriesQuotient G (k + 1) :=
  QuotientGroup.lift
    (((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
      ((⊤ : Subgroup G).lowerCentralSeries k))
    ((QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 1))).comp
      ((⊤ : Subgroup G).lowerCentralSeries k).subtype)
    fun x hx ↦ (QuotientGroup.eq_one_iff (x : G)).mpr hx

/-- Definitional unfolding of `Group.lowerCentralQuotientToQuotient`. -/
theorem lowerCentralQuotientToQuotient_def (G : Type*) [Group G] (k : ℕ) :
    lowerCentralQuotientToQuotient G k =
      QuotientGroup.lift
        (((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries k))
        ((QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 1))).comp
          ((⊤ : Subgroup G).lowerCentralSeries k).subtype)
        (fun x hx ↦ (QuotientGroup.eq_one_iff (x : G)).mpr hx) := by
  rw [lowerCentralQuotientToQuotient]

/-- Evaluation of `Group.lowerCentralQuotientToQuotient` on a coset representative. -/
@[simp, grind =] theorem lowerCentralQuotientToQuotient_mk {G : Type*} [Group G] (k : ℕ)
    (y : ↥((⊤ : Subgroup G).lowerCentralSeries k)) :
    lowerCentralQuotientToQuotient G k
      (y : ↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
        Subgroup.subgroupOf ⁅(⊤ : Subgroup G).lowerCentralSeries k, (⊤ : Subgroup G)⁆
          ((⊤ : Subgroup G).lowerCentralSeries k)) =
      ((y : G) : G ⧸ ⁅(⊤ : Subgroup G).lowerCentralSeries k, (⊤ : Subgroup G)⁆) := by rfl

/-- `Group.lowerCentralQuotientToQuotient G k` is injective. -/
theorem lowerCentralQuotientToQuotient_injective (G : Type*) [Group G] (k : ℕ) :
    Function.Injective (lowerCentralQuotientToQuotient G k) := by
  rw [injective_iff_map_eq_one]; intro q hq; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  exact (QuotientGroup.eq_one_iff y).mpr ((QuotientGroup.eq_one_iff (y : G)).mp hq)

private def lowerCentralCommutatorRightAux {G : Type*} [Group G] (k : ℕ) (g : G) :
    ↥((⊤ : Subgroup G).lowerCentralSeries k) →* LowerCentralQuotient G (k + 1) where
  toFun y := ((⟨⁅g, (y : G)⁆, commutatorElement_mem_lowerCentralSeries_succ g y.property⟩ :
      ↥((⊤ : Subgroup G).lowerCentralSeries (k + 1))) : LowerCentralQuotient G (k + 1))
  map_one' := by apply (QuotientGroup.eq_one_iff _).mpr; rw [Subgroup.mem_subgroupOf]; simp
  map_mul' y₁ y₂ := by
    apply lowerCentralQuotientToQuotient_injective G (k + 1)
    rw [map_mul]
    let π₂ := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 2))
    have hc : π₂ ⁅g, (y₂ : G)⁆ ∈
        Subgroup.center (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 2)) :=
      map_lowerCentralSeries_le_center_quotient G (k + 1)
        ⟨⁅g, (y₂ : G)⁆, commutatorElement_mem_lowerCentralSeries_succ g y₂.property, rfl⟩
    change π₂ ⁅g, (y₁ : G) * (y₂ : G)⁆ = π₂ ⁅g, (y₁ : G)⁆ * π₂ ⁅g, (y₂ : G)⁆
    have hexp : ⁅g, (y₁ : G) * (y₂ : G)⁆ =
        ⁅g, (y₁ : G)⁆ * ((y₁ : G) * ⁅g, (y₂ : G)⁆ * (y₁ : G)⁻¹) := by
      simp only [commutatorElement_def]; group
    rw [hexp, map_mul, map_mul, map_mul, map_inv,
      Subgroup.mem_center_iff.mp hc (π₂ (y₁ : G)), mul_assoc (π₂ ⁅g, (y₂ : G)⁆),
      mul_inv_cancel, mul_one]

private def lowerCentralCommutatorRight {G : Type*} [Group G] (k : ℕ) (g : G) :
    LowerCentralQuotient G k →* LowerCentralQuotient G (k + 1) :=
  QuotientGroup.lift
    (((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
      ((⊤ : Subgroup G).lowerCentralSeries k)) (lowerCentralCommutatorRightAux k g)
    fun y hy ↦ (QuotientGroup.eq_one_iff _).mpr
      (commutatorElement_mem_lowerCentralSeries_succ g (y := (y : G)) hy)

private def lowerCentralCommutatorHom {G : Type*} [Group G] (k : ℕ) :
    G →* LowerCentralQuotient G k →* LowerCentralQuotient G (k + 1) where
  toFun := lowerCentralCommutatorRight k
  map_one' := by
    ext y; change lowerCentralCommutatorRightAux k 1 y = 1
    apply (QuotientGroup.eq_one_iff _).mpr; rw [Subgroup.mem_subgroupOf]; simp
  map_mul' g₁ g₂ := by
    ext y
    apply lowerCentralQuotientToQuotient_injective G (k + 1)
    let π₂ := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 2))
    change lowerCentralQuotientToQuotient G (k + 1)
        (lowerCentralCommutatorRightAux k (g₁ * g₂) y) =
      lowerCentralQuotientToQuotient G (k + 1)
        (lowerCentralCommutatorRightAux k g₁ y * lowerCentralCommutatorRightAux k g₂ y)
    rw [map_mul]
    change π₂ ⁅g₁ * g₂, (y : G)⁆ = π₂ ⁅g₁, (y : G)⁆ * π₂ ⁅g₂, (y : G)⁆
    have hc : π₂ ⁅g₂, (y : G)⁆ ∈
        Subgroup.center (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 2)) :=
      map_lowerCentralSeries_le_center_quotient G (k + 1)
        ⟨⁅g₂, (y : G)⁆, commutatorElement_mem_lowerCentralSeries_succ g₂ y.property, rfl⟩
    have hexp : ⁅g₁ * g₂, (y : G)⁆ = (g₁ * ⁅g₂, (y : G)⁆ * g₁⁻¹) * ⁅g₁, (y : G)⁆ := by
      simp only [commutatorElement_def]; group
    rw [hexp, map_mul, map_mul, map_mul, map_inv,
      Subgroup.mem_center_iff.mp hc (π₂ g₁), mul_assoc (π₂ ⁅g₂, (y : G)⁆),
      mul_inv_cancel, mul_one, (Subgroup.mem_center_iff.mp hc (π₂ ⁅g₁, (y : G)⁆)).symm]

/-- The commutator bi-homomorphism from `G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 2)` and
`LowerCentralQuotient G k` into `LowerCentralQuotient G (k + 1)` induced by `(g, y) ↦ ⁅g, y⁆`. -/
def lowerCentralCommutatorBihom (G : Type*) [Group G] (k : ℕ) :
    LowerCentralSeriesQuotient G (k + 2) →*
      LowerCentralQuotient G k →* LowerCentralQuotient G (k + 1) :=
  QuotientGroup.lift ((⊤ : Subgroup G).lowerCentralSeries (k + 2)) (lowerCentralCommutatorHom k)
    fun g hg ↦ by
      ext y; change lowerCentralCommutatorRightAux k g y = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      change ⁅g, (y : G)⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2)
      rw [show ⁅g, (y : G)⁆ = g * ((y : G) * g⁻¹ * (y : G)⁻¹) by
        rw [commutatorElement_def]; group]
      exact mul_mem hg ((Subgroup.lowerCentralSeries_normal (⊤ : Subgroup G) (k + 2)).conj_mem
        g⁻¹ (inv_mem hg) (y : G))

/-- Definitional characterization of `Group.lowerCentralCommutatorBihom` on coset
representatives. -/
theorem lowerCentralCommutatorBihom_def (G : Type*) [Group G] (k : ℕ) (g : G)
    (y : ↥((⊤ : Subgroup G).lowerCentralSeries k)) :
    lowerCentralCommutatorBihom G k
      (g : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 2)) (y : LowerCentralQuotient G k) =
      ((⟨⁅g, (y : G)⁆, commutatorElement_mem_lowerCentralSeries_succ g y.property⟩ :
          ↥((⊤ : Subgroup G).lowerCentralSeries (k + 1))) :
        LowerCentralQuotient G (k + 1)) := by rfl

/-- Evaluation of `Group.lowerCentralCommutatorBihom` on coset representatives in expanded
commutator normal form. -/
@[simp, grind =] theorem lowerCentralCommutatorBihom_mk_mk {G : Type*} [Group G] (k : ℕ) (g : G)
    (y : ↥((⊤ : Subgroup G).lowerCentralSeries k)) :
    lowerCentralCommutatorBihom G k
      (g : G ⧸ ⁅⁅(⊤ : Subgroup G).lowerCentralSeries k, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆)
      (y : ↥((⊤ : Subgroup G).lowerCentralSeries k) ⧸
        Subgroup.subgroupOf ⁅(⊤ : Subgroup G).lowerCentralSeries k, (⊤ : Subgroup G)⁆
          ((⊤ : Subgroup G).lowerCentralSeries k)) =
      ((⟨⁅g, (y : G)⁆, commutatorElement_mem_lowerCentralSeries_succ g y.property⟩ :
          ↥((⊤ : Subgroup G).lowerCentralSeries (k + 1))) :
        LowerCentralQuotient G (k + 1)) := by rfl

/-- Every lower central series factor quotient `LowerCentralQuotient G k` of a finitely generated
group `G` is finitely generated. -/
instance instFGLowerCentralQuotient (G : Type*) [Group G] [Group.FG G] (k : ℕ) :
    Group.FG (LowerCentralQuotient G k) := by
  induction k with
  | zero =>
    let f₀ : G →* LowerCentralQuotient G 0 :=
      (QuotientGroup.mk' (((⊤ : Subgroup G).lowerCentralSeries 1).subgroupOf
        ((⊤ : Subgroup G).lowerCentralSeries 0))).comp Subgroup.topEquiv.symm.toMonoidHom
    exact Group.fg_of_surjective (f := f₀) ((QuotientGroup.mk'_surjective _).comp
      Subgroup.topEquiv.symm.surjective)
  | succ k ih =>
    let A := G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 2)
    let B := LowerCentralQuotient G k
    let C := LowerCentralQuotient G (k + 1)
    let β : A →* B →* C := lowerCentralCommutatorBihom G k
    have : Group.FG B := ih
    obtain ⟨mA, vA, hvA⟩ :=
      Group.fg_iff_exists_fin_generating_family.mp (inferInstance : Group.FG A)
    obtain ⟨mB, vB, hvB⟩ :=
      Group.fg_iff_exists_fin_generating_family.mp (inferInstance : Group.FG B)
    let gen : Fin mA × Fin mB → C := fun p ↦ β (vA p.1) (vB p.2)
    refine Group.fg_iff.mpr ⟨Set.range gen, ?_, Set.finite_range gen⟩
    let K : Subgroup C := Subgroup.closure (Set.range gen)
    have hSA_B : ∀ (i : Fin mA) (b : B), β (vA i) b ∈ K := fun i b ↦ by
      have hle : Subgroup.closure (Set.range vB) ≤ K.comap (β (vA i)) := by
        rw [Subgroup.closure_le]; rintro _ ⟨j, rfl⟩; exact Subgroup.subset_closure ⟨(i, j), rfl⟩
      rw [hvB] at hle; exact hle (Subgroup.mem_top b)
    have hAB : ∀ (a : A) (b : B), β a b ∈ K := fun a b ↦ by
      let ev : A →* C := (MonoidHom.eval b).comp β
      have hle : Subgroup.closure (Set.range vA) ≤ K.comap ev := by
        rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact hSA_B i b
      rw [hvA] at hle; exact hle (Subgroup.mem_top a)
    let πC : ↥((⊤ : Subgroup G).lowerCentralSeries (k + 1)) →* C := QuotientGroup.mk' _
    let L : Subgroup G :=
      (K.comap πC).map ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subtype
    have hγle : (⊤ : Subgroup G).lowerCentralSeries (k + 1) ≤ L := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      rintro y hy g -
      have hinv : ⁅g, y⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) :=
        commutatorElement_mem_lowerCentralSeries_succ g hy
      have hmk : πC ⟨⁅g, y⁆, hinv⟩ ∈ K :=
        hAB (g : A) ((⟨y, hy⟩ : ↥((⊤ : Subgroup G).lowerCentralSeries k)) : B)
      rw [← commutatorElement_inv g y]; exact L.inv_mem ⟨⟨⁅g, y⁆, hinv⟩, hmk, rfl⟩
    rw [eq_top_iff]; rintro c -
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨w', hw', hw'eq⟩ := hγle w.property
    exact (Subtype.ext hw'eq : w' = w) ▸ hw'
end LowerCentralQuotients
/-! ### Closure Properties of Polycyclic Groups and Hirsch's Theorem -/

section PolycyclicClosureAndHirsch
private lemma fg_and_isSolvable_of_isPolycyclicSeries {G : Type*} [Group G] {r : ℕ}
    {S : Fin (r + 1) → Subgroup G} (hS : Subgroup.IsPolycyclicSeries S) :
    Group.FG G ∧ Group.IsSolvable G := by
  have hstep : ∀ j : Fin (r + 1), Group.FG ↥(S j) ∧ Group.IsSolvable ↥(S j) := fun j ↦ by
    refine Fin.induction ?_ ?_ j
    · have : Subsingleton ↥(S 0) := (MulEquiv.subgroupCongr hS.bot_eq).toEquiv.subsingleton
      exact ⟨inferInstance, inferInstance⟩
    · intro i ⟨hfg_i, hsolv_i⟩
      obtain ⟨hN, hCyc⟩ := hS.2.2.2 i
      let K : Subgroup ↥(S i.succ) := (S i.castSucc).subgroupOf (S i.succ)
      have : K.Normal := hN
      have : IsCyclic (↥(S i.succ) ⧸ K) := hCyc
      let eK : ↥K ≃* ↥(S i.castSucc) := Subgroup.subgroupOfEquivOfLe (hS.castSucc_le_succ i)
      have hfgK : Group.FG ↥K :=
        Group.fg_of_surjective (f := eK.symm.toMonoidHom) eK.symm.surjective
      have : Group.IsSolvable ↥K := (eK.isSolvable_congr).mpr hsolv_i
      obtain ⟨qgen, hqgen⟩ := IsCyclic.exists_generator (α := ↥(S i.succ) ⧸ K)
      have : Group.FG (↥(S i.succ) ⧸ K) := Group.fg_iff.mpr ⟨{qgen}, eq_top_iff.mpr fun q _ ↦ by
        rw [← Subgroup.zpowers_eq_closure]; exact hqgen q, Set.finite_singleton qgen⟩
      let φ := QuotientGroup.mk' K
      have : Group.FG ↥φ.ker := by rw [QuotientGroup.ker_mk' K]; exact hfgK
      have : Group.FG ↥φ.range := by
        rw [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective K)]
        let eT : ↥(⊤ : Subgroup (↥(S i.succ) ⧸ K)) ≃* (↥(S i.succ) ⧸ K) := Subgroup.topEquiv
        exact Group.fg_of_surjective (f := eT.symm.toMonoidHom) eT.symm.surjective
      exact ⟨IsMulFG.of_ker_le φ le_rfl, Group.isSolvable_of_subgroup_quotient K⟩
  obtain ⟨hfg_last, hsolv_last⟩ := hstep (Fin.last r)
  let eTop : ↥(S (Fin.last r)) ≃* G :=
    (MulEquiv.subgroupCongr hS.last_eq).trans Subgroup.topEquiv
  exact ⟨Group.fg_of_surjective (f := eTop.toMonoidHom) eTop.surjective,
    (eTop.isSolvable_congr).mp hsolv_last⟩

/-- Every polycyclic group is finitely generated. -/
instance (priority := 100) IsPolycyclic.fg {G : Type*} [Group G] [IsPolycyclic G] : Group.FG G := by
  obtain ⟨r, S, hS⟩ := IsPolycyclic.exists_isPolycyclicSeries (G := G)
  exact (fg_and_isSolvable_of_isPolycyclicSeries hS).1

/-- Every polycyclic group is solvable. -/
instance (priority := 100) IsPolycyclic.isSolvable {G : Type*} [Group G] [IsPolycyclic G] :
    Group.IsSolvable G := by
  obtain ⟨r, S, hS⟩ := IsPolycyclic.exists_isPolycyclicSeries (G := G)
  exact (fg_and_isSolvable_of_isPolycyclicSeries hS).2

/-- Every subsingleton group is polycyclic (admitting a polycyclic series of length `0`). -/
instance (priority := 100) instIsPolycyclicOfSubsingleton {G : Type*} [Group G] [Subsingleton G] :
    IsPolycyclic G where
  exists_isPolycyclicSeries := ⟨0, fun _ ↦ ⊥, rfl,
    eq_top_iff.mpr fun x _ ↦ Subgroup.mem_bot.mpr (Subsingleton.elim x 1),
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Every cyclic group is polycyclic (admitting the two-term series `⊥ ≤ ⊤`). -/
instance (priority := 100) instIsPolycyclicOfIsCyclic {G : Type*} [Group G] [IsCyclic G] :
    IsPolycyclic G where
  exists_isPolycyclicSeries := by
    refine ⟨1, Fin.cases ⊥ (fun _ ↦ ⊤), rfl, rfl, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [Fin.eq_zero i]; exact bot_le
    · rw [Fin.eq_zero i]
      have hbot : (⊥ : Subgroup G).subgroupOf (⊤ : Subgroup G) = ⊥ :=
        Subgroup.bot_subgroupOf (⊤ : Subgroup G)
      have hN : ((⊥ : Subgroup G).subgroupOf (⊤ : Subgroup G)).Normal := by
        rw [hbot]; infer_instance
      let e : (↥(⊤ : Subgroup G) ⧸ (⊥ : Subgroup G).subgroupOf (⊤ : Subgroup G)) ≃* G :=
        (QuotientGroup.quotientMulEquivOfEq hbot).trans
          (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
      exact ⟨hN, e.isCyclic.mpr inferInstance⟩

private lemma normal_and_isCyclic_of_comap {A B : Type*} [Group A] [Group B]
    (φ : A →* B) {K : Subgroup B} (hN : K.Normal)
    (hCyc : have : K.Normal := hN; IsCyclic (B ⧸ K)) {L : Subgroup A} (hL : K.comap φ = L) :
    ∃ hN' : L.Normal, have : L.Normal := hN'; IsCyclic (A ⧸ L) := by
  subst hL; have : K.Normal := hN; let hN' : (K.comap φ).Normal := hN.comap φ
  refine ⟨hN', ?_⟩
  let θ : A →* B ⧸ K := (QuotientGroup.mk' K).comp φ
  have hker : θ.ker = K.comap φ := by ext x; simp [θ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  let ι : (A ⧸ K.comap φ) →* B ⧸ K :=
    (QuotientGroup.kerLift θ).comp (QuotientGroup.quotientMulEquivOfEq hker.symm).toMonoidHom
  exact isCyclic_of_injective ι ((QuotientGroup.kerLift_injective θ).comp
    (QuotientGroup.quotientMulEquivOfEq hker.symm).injective)

/-- Every surjective homomorphic image of a polycyclic group is polycyclic. -/
theorem IsPolycyclic.of_surjective {G Q : Type*} [Group G] [Group Q] [IsPolycyclic G]
    (f : G →* Q) (hf : Function.Surjective f) : IsPolycyclic Q where
  exists_isPolycyclicSeries := by
    obtain ⟨r, S, h0, hlast, hle, hstep⟩ := IsPolycyclic.exists_isPolycyclicSeries (G := G)
    refine ⟨r, fun j ↦ (S j).map f, by simp [h0],
      by simp [hlast, Subgroup.map_top_of_surjective f hf],
      fun i ↦ Subgroup.map_mono (hle i), fun i ↦ ?_⟩
    obtain ⟨hN, hCyc⟩ := hstep i
    have : ((S i.castSucc).subgroupOf (S i.succ)).Normal := hN
    let φ : ↥(S i.succ) →* ↥((S i.succ).map f) := f.subgroupMap (S i.succ)
    have hφ : Function.Surjective φ := f.subgroupMap_surjective (S i.succ)
    have hmap : ((S i.castSucc).subgroupOf (S i.succ)).map φ =
        ((S i.castSucc).map f).subgroupOf ((S i.succ).map f) := by
      ext y; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subtype.exists]
      exact ⟨fun ⟨x, _, hx₂, hxy⟩ ↦ hxy ▸ ⟨x, hx₂, rfl⟩,
        fun ⟨x, hx, hfx⟩ ↦ ⟨x, hle i hx, hx, Subtype.ext hfx⟩⟩
    have hN' : (((S i.castSucc).map f).subgroupOf ((S i.succ).map f)).Normal := hmap ▸ hN.map φ hφ
    refine ⟨hN', ?_⟩
    let ψ : (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) →*
        (↥((S i.succ).map f) ⧸ ((S i.castSucc).map f).subgroupOf ((S i.succ).map f)) :=
      QuotientGroup.lift _ ((QuotientGroup.mk' _).comp φ) fun x hx ↦ by
        apply (QuotientGroup.eq_one_iff _).mpr; rw [← hmap]; exact Subgroup.mem_map_of_mem φ hx
    exact isCyclic_of_surjective ψ fun q ↦ by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨x, rfl⟩ := hφ y; exact ⟨(x : ↥(S i.succ) ⧸ _), rfl⟩

/-- Every quotient of a polycyclic group by a normal subgroup is polycyclic. -/
instance instIsPolycyclicQuotient {G : Type*} [Group G] [IsPolycyclic G]
    (N : Subgroup G) [N.Normal] : IsPolycyclic (G ⧸ N) :=
  IsPolycyclic.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Polycyclicity is invariant under group isomorphism. -/
theorem isPolycyclic_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsPolycyclic G ↔ IsPolycyclic H :=
  ⟨fun _ ↦ IsPolycyclic.of_surjective e.toMonoidHom e.surjective,
    fun _ ↦ IsPolycyclic.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- Every subgroup of a polycyclic group is polycyclic. -/
instance IsPolycyclic.subgroup {G : Type*} [Group G] [IsPolycyclic G] (H : Subgroup G) :
    IsPolycyclic H where
  exists_isPolycyclicSeries := by
    obtain ⟨r, S, h0, hlast, hle, hstep⟩ := IsPolycyclic.exists_isPolycyclicSeries (G := G)
    refine ⟨r, fun j ↦ (S j).subgroupOf H, by simp [h0], by simp [hlast],
      fun i ↦ Subgroup.subgroupOf_mono H (hle i), fun i ↦ ?_⟩
    obtain ⟨hN, hCyc⟩ := hstep i
    let φ : ↥((S i.succ).subgroupOf H) →* ↥(S i.succ) :=
      { toFun := fun x ↦ ⟨(x.val : G), x.property⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    exact normal_and_isCyclic_of_comap φ hN hCyc rfl

/-- Polycyclic groups are closed under group extensions: if `N` is a normal subgroup of `G` and
both `N` and `G ⧸ N` are polycyclic, then `G` is polycyclic. -/
theorem IsPolycyclic.of_normal_of_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsPolycyclic N] [IsPolycyclic (G ⧸ N)] : IsPolycyclic G where
  exists_isPolycyclicSeries := by
    obtain ⟨r, SN, hN0, hNlast, hNle, hNstep⟩ := IsPolycyclic.exists_isPolycyclicSeries (G := N)
    obtain ⟨s, SQ, hQ0, hQlast, hQle, hQstep⟩ :=
      IsPolycyclic.exists_isPolycyclicSeries (G := G ⧸ N)
    let π := QuotientGroup.mk' N
    let S : Fin (r + s + 1) → Subgroup G := fun k ↦
      if hk : k.val < r then (SN ⟨k.val, Nat.lt_succ_of_lt hk⟩).map N.subtype
      else (SQ ⟨k.val - r, by omega⟩).comap π
    have hSr : S ⟨r, by omega⟩ = N := by
      simp only [S, lt_irrefl, ↓reduceDIte, Nat.sub_self]
      have hzero : (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)) = 0 := rfl
      rw [hzero, hQ0, MonoidHom.comap_bot, QuotientGroup.ker_mk']
    have hSN_top : (SN (Fin.last r)).map N.subtype = N := by
      rw [hNlast, Subgroup.map_top, N.range_subtype]
    have hS_left : ∀ j : Fin (r + 1), S ⟨j.val, by omega⟩ = (SN j).map N.subtype := fun j ↦ by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hj | hj
      · simp [S, hj]
      · rw [show (⟨j.val, by omega⟩ : Fin (r + s + 1)) = ⟨r, by omega⟩ from Fin.ext hj,
          hSr, show j = Fin.last r from Fin.ext hj, hSN_top]
    have hS_right : ∀ j : Fin (s + 1), S ⟨r + j.val, by omega⟩ = (SQ j).comap π := fun j ↦ by
      have hnotlt : ¬ r + j.val < r := by omega
      simp [S, hnotlt]
    refine ⟨r + s, S, by simpa [hN0] using hS_left 0, ?_, ?_, ?_⟩
    · have hfin : (⟨r + (Fin.last s).val, by omega⟩ : Fin (r + s + 1)) = Fin.last (r + s) :=
        Fin.ext rfl
      rw [← hfin, hS_right (Fin.last s), hQlast, Subgroup.comap_top]
    · intro i
      by_cases hi : i.val < r
      · let i₀ : Fin r := ⟨i.val, hi⟩
        rw [show S i.castSucc = _ from hS_left i₀.castSucc,
          show S i.succ = _ from hS_left i₀.succ]
        exact Subgroup.map_mono (hNle i₀)
      · let j₀ : Fin s := ⟨i.val - r, by omega⟩
        rw [show i.castSucc = ⟨r + j₀.castSucc.val, by omega⟩ from Fin.ext (by simp [j₀]; omega),
          show i.succ = ⟨r + j₀.succ.val, by omega⟩ from Fin.ext (by simp [j₀]; omega),
          hS_right j₀.castSucc, hS_right j₀.succ]
        exact Subgroup.comap_mono (hQle j₀)
    · intro i
      by_cases hi : i.val < r
      · let i₀ : Fin r := ⟨i.val, hi⟩
        rw [show S i.castSucc = _ from hS_left i₀.castSucc,
          show S i.succ = _ from hS_left i₀.succ]
        obtain ⟨hN_i, hCyc_i⟩ := hNstep i₀
        let e : ↥(SN i₀.succ) ≃* ↥((SN i₀.succ).map N.subtype) :=
          Subgroup.equivMapOfInjective (SN i₀.succ) N.subtype N.subtype_injective
        refine normal_and_isCyclic_of_comap e.symm.toMonoidHom hN_i hCyc_i ?_
        ext y; simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
        refine ⟨fun hy ↦ ⟨(e.symm y : ↥N), hy, congrArg Subtype.val (e.apply_symm_apply y)⟩, ?_⟩
        rintro ⟨x, hx, hxy⟩
        have hxeq : (⟨x, hNle i₀ hx⟩ : ↥(SN i₀.succ)) = e.symm y :=
          e.injective ((Subtype.ext hxy).trans (e.apply_symm_apply y).symm)
        have hval : ((e.symm y : ↥(SN i₀.succ)) : ↥N) = x := congrArg Subtype.val hxeq.symm
        change ((e.symm y : ↥(SN i₀.succ)) : ↥N) ∈ SN i₀.castSucc; rwa [hval]
      · let j₀ : Fin s := ⟨i.val - r, by omega⟩
        rw [show i.castSucc = ⟨r + j₀.castSucc.val, by omega⟩ from Fin.ext (by simp [j₀]; omega),
          show i.succ = ⟨r + j₀.succ.val, by omega⟩ from Fin.ext (by simp [j₀]; omega),
          hS_right j₀.castSucc, hS_right j₀.succ]
        obtain ⟨hQ_j, hCyc_j⟩ := hQstep j₀
        let φ : ↥((SQ j₀.succ).comap π) →* ↥(SQ j₀.succ) :=
          { toFun := fun x ↦ ⟨π x.val, x.property⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun x y ↦ Subtype.ext (map_mul π x.val y.val) }
        exact normal_and_isCyclic_of_comap φ hQ_j hCyc_j rfl

/-- Binary direct products of polycyclic groups are polycyclic. -/
instance instIsPolycyclicProd {G H : Type*} [Group G] [Group H] [IsPolycyclic G]
    [IsPolycyclic H] : IsPolycyclic (G × H) := by
  let N : Subgroup (G × H) := (MonoidHom.snd G H).ker
  let ι : G →* N :=
    { toFun := fun g ↦ ⟨(g, 1), rfl⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (mul_one 1).symm) }
  have hι : Function.Surjective ι := by
    rintro ⟨⟨g, h⟩, hh⟩; change h = 1 at hh; subst hh; exact ⟨g, rfl⟩
  have : IsPolycyclic N := IsPolycyclic.of_surjective ι hι
  let eQ : ((G × H) ⧸ N) ≃* H :=
    QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd G H) Prod.snd_surjective
  have : IsPolycyclic ((G × H) ⧸ N) := (isPolycyclic_congr eQ).mpr inferInstance
  exact IsPolycyclic.of_normal_of_quotient N

/-- Finite indexed direct products of polycyclic groups are polycyclic. -/
instance instIsPolycyclicPi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, IsPolycyclic (G i)] : IsPolycyclic (∀ i, G i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    let e₀ := Equiv.piCongrLeft' G e.symm
    let φ : (∀ b, G b) →* ∀ a, G (e a) :=
      { toFun := e₀, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    exact (isPolycyclic_congr (MulEquiv.ofBijective φ e₀.bijective)).mpr
      (@ih (fun a ↦ G (e a)) _ _)
  | h_empty => infer_instance
  | h_option ih =>
    let eOpt : (∀ x : Option _, G x) ≃* G none × (∀ x, G (some x)) :=
      { toFun := fun f ↦ (f none, fun x ↦ f (some x))
        invFun := fun p x ↦ Option.casesOn x p.1 p.2
        left_inv := fun f ↦ funext fun x ↦ by cases x <;> rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have : IsPolycyclic (∀ x, G (some x)) := @ih (fun x ↦ G (some x)) _ _
    exact (isPolycyclic_congr eOpt).mpr inferInstance

/-- Every finitely generated commutative group is polycyclic. -/
theorem IsPolycyclic.of_commGroup_fg {G : Type*} [CommGroup G] [Group.FG G] :
    IsPolycyclic G := by
  obtain ⟨m, v, hv⟩ := Group.fg_iff_exists_fin_generating_family.mp ‹Group.FG G›
  let Φ : (Fin m → Multiplicative ℤ) →* G :=
    { toFun := fun f ↦ ∏ i : Fin m, (v i) ^ Multiplicative.toAdd (f i)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by
        simp only [Pi.mul_apply, toAdd_mul, zpow_add, Finset.prod_mul_distrib] }
  have hΦ : Function.Surjective Φ := by
    apply MonoidHom.range_eq_top.mp
    rw [eq_top_iff, ← hv, Subgroup.closure_le]; rintro _ ⟨j, rfl⟩
    classical
    refine ⟨Function.update 1 j (Multiplicative.ofAdd 1), ?_⟩
    change (∏ i : Fin m, (v i) ^ Multiplicative.toAdd
      (Function.update (1 : Fin m → Multiplicative ℤ) j (Multiplicative.ofAdd 1) i)) = v j
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [Function.update_of_ne hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  exact IsPolycyclic.of_surjective Φ hΦ

/-- Every finite solvable group is polycyclic. -/
theorem IsPolycyclic.of_finite_isSolvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] : IsPolycyclic G := by
  suffices ∀ (c : ℕ) (H : Type _) [Group H] [Finite H] [Group.IsSolvable H],
      Nat.card H = c → IsPolycyclic H from this (Nat.card G) G rfl
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro H _ _ _ hc
    by_cases hH : Nontrivial H
    · obtain ⟨N, hN, hp⟩ := Group.IsSolvable.exists_normal_index_prime H
      have : N.Normal := hN
      have : Fact N.index.Prime := ⟨hp⟩
      have : IsCyclic (H ⧸ N) := isCyclic_of_prime_card N.index_eq_card.symm
      have hlt : Nat.card N < c := by
        rw [← hc, ← N.card_mul_index]; exact lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
      have : IsPolycyclic N := ih (Nat.card N) hlt N rfl
      exact IsPolycyclic.of_normal_of_quotient N
    · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH; infer_instance

/-- **Hirsch's theorem**: every finitely generated nilpotent group is polycyclic. -/
theorem IsPolycyclic.of_fg_isNilpotent {G : Type*} [Group G] [Group.FG G]
    [Group.IsNilpotent G] : IsPolycyclic G := by
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp ‹Group.IsNilpotent G›
  have haux : ∀ (m k : ℕ), (⊤ : Subgroup G).lowerCentralSeries (k + m) = ⊥ →
      IsPolycyclic ↥((⊤ : Subgroup G).lowerCentralSeries k) := fun m ↦ by
    induction m with
    | zero =>
      intro k hk; rw [Nat.add_zero] at hk
      have : Subsingleton ↥((⊤ : Subgroup G).lowerCentralSeries k) :=
        (MulEquiv.subgroupCongr hk).toEquiv.subsingleton
      infer_instance
    | succ m ih =>
      intro k hk
      have hnext : IsPolycyclic ↥((⊤ : Subgroup G).lowerCentralSeries (k + 1)) :=
        ih (k + 1) (by rwa [Nat.add_right_comm])
      let K : Subgroup ↥((⊤ : Subgroup G).lowerCentralSeries k) :=
        ((⊤ : Subgroup G).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup G).lowerCentralSeries k)
      have hle : (⊤ : Subgroup G).lowerCentralSeries (k + 1) ≤
          (⊤ : Subgroup G).lowerCentralSeries k :=
        (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ k)
      have : IsPolycyclic ↥K :=
        (isPolycyclic_congr (Subgroup.subgroupOfEquivOfLe hle)).mpr hnext
      have : IsPolycyclic (LowerCentralQuotient G k) := IsPolycyclic.of_commGroup_fg
      exact IsPolycyclic.of_normal_of_quotient K
  exact (isPolycyclic_congr Subgroup.topEquiv).mp (haux c 0 (by simpa using hc))
end PolycyclicClosureAndHirsch
end Group

/-! ### Domain-Authentic `[Nontrivial]` Witnesses -/

namespace DihedralGroup
/-- The infinite dihedral group `DihedralGroup 0` is polycyclic. -/
instance instIsPolycyclicZero : Group.IsPolycyclic (DihedralGroup 0) := by
  let N : Subgroup (DihedralGroup 0) := TauCeti.dihedralRotations 0
  have hcard : Nat.card (DihedralGroup 0 ⧸ N) = 2 :=
    N.index_eq_card.symm.trans (TauCeti.index_dihedralRotations 0)
  have : IsCyclic (DihedralGroup 0 ⧸ N) := isCyclic_of_prime_card hcard
  exact Group.IsPolycyclic.of_normal_of_quotient N

/-- The infinite dihedral group `DihedralGroup 0` is not commutative. -/
theorem not_isMulCommutative_zero : ¬ IsMulCommutative (DihedralGroup 0) :=
  DihedralGroup.not_commutative (by decide) (by decide)

end DihedralGroup

namespace Subgroup

/-- Positive `[Nontrivial]` witness for `Subgroup.IsPolycyclicSeries`: the two-term series
`![⊥, ⊤]` on `Multiplicative ℤ` has cyclic quotient `⊤ / ⊥ ≃* Multiplicative ℤ`. -/
theorem isPolycyclicSeries_bot_top_multiplicative_int :
    IsPolycyclicSeries (![⊥, ⊤] : Fin 2 → Subgroup (Multiplicative ℤ)) := by
  refine isPolycyclicSeries_iff.mpr ⟨rfl, rfl, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Fin.eq_zero i]; exact bot_le
  · rw [Fin.eq_zero i]
    have hbot : (⊥ : Subgroup (Multiplicative ℤ)).subgroupOf ⊤ = ⊥ :=
      Subgroup.bot_subgroupOf ⊤
    have hN : ((⊥ : Subgroup (Multiplicative ℤ)).subgroupOf ⊤).Normal := by
      rw [hbot]; infer_instance
    let e : (↥(⊤ : Subgroup (Multiplicative ℤ)) ⧸
        (⊥ : Subgroup (Multiplicative ℤ)).subgroupOf ⊤) ≃* Multiplicative ℤ :=
      (QuotientGroup.quotientMulEquivOfEq hbot).trans
        (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
    exact ⟨hN, e.isCyclic.mpr inferInstance⟩

/-- Negative `[Nontrivial]` witness for `Subgroup.IsPolycyclicSeries`: the two-term series
`![⊥, ⊤]` on `DihedralGroup 0` is not a polycyclic series because `DihedralGroup 0` is not
cyclic (indeed, not commutative). -/
theorem not_isPolycyclicSeries_bot_top_dihedralGroup_zero :
    ¬ IsPolycyclicSeries (![⊥, ⊤] : Fin 2 → Subgroup (DihedralGroup 0)) := by
  intro hS
  have hN : ((⊥ : Subgroup (DihedralGroup 0)).subgroupOf ⊤).Normal := hS.normal_subgroupOf 0
  have hCyc : IsCyclic (↥(⊤ : Subgroup (DihedralGroup 0)) ⧸
      (⊥ : Subgroup (DihedralGroup 0)).subgroupOf ⊤) := hS.isCyclic_quotient 0
  have hbot : (⊥ : Subgroup (DihedralGroup 0)).subgroupOf ⊤ = ⊥ := Subgroup.bot_subgroupOf ⊤
  let e : (↥(⊤ : Subgroup (DihedralGroup 0)) ⧸
      (⊥ : Subgroup (DihedralGroup 0)).subgroupOf ⊤) ≃* DihedralGroup 0 :=
    (QuotientGroup.quotientMulEquivOfEq hbot).trans
      (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
  have : IsCyclic (DihedralGroup 0) := e.isCyclic.mp hCyc
  exact DihedralGroup.not_isMulCommutative_zero IsCyclic.isMulCommutative

end Subgroup

namespace Group
/-- The free group `FreeGroup (Fin 2)` on two generators is not polycyclic. -/
theorem not_isPolycyclic_freeGroup_two : ¬ IsPolycyclic (FreeGroup (Fin 2)) := by
  intro hpoly; let σ : Equiv.Perm (Fin 5) := finRotate 5
  let τ : Equiv.Perm (Fin 5) := Equiv.swap 0 (σ 0)
  let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) := FreeGroup.lift ![σ, τ]
  have hf : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    rw [FreeGroup.range_lift_eq_closure]
    have hrange : Set.range ![σ, τ] = ({σ, τ} : Set (Equiv.Perm (Fin 5))) := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two]
      exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
    rw [hrange]
    exact Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate (n := 3))
      (supportFinset_finRotate (n := 3)) 0
  have : IsPolycyclic (Equiv.Perm (Fin 5)) := IsPolycyclic.of_surjective f hf
  exact Equiv.Perm.not_isSolvable_fin_5 IsPolycyclic.isSolvable

end Group
end
