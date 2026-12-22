module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import TauCeti.GroupTheory.Amenable.FreeGroup
public import TauCeti.GroupTheory.LimitGroup.Characterization
public import TauCeti.GroupTheory.LimitGroup.TwoGenerator

import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.CoprodI
import TauCeti.GroupTheory.LimitGroup.CentralizerExtension.Discrimination

/-!
# Benjamin Baumslag's Criterion, Subgroup Alternatives, and Free Products of Limit Groups

This module formalizes Benjamin Baumslag's 1967 commutative-transitivity characterization of full
residual freeness and limit groups, the free abelian rank classification of commutative limit
groups, the solvable/nilpotent/amenable Tits subgroup alternative for residually free groups, and
the permanence and Benjamin Baumslag free-product theorems for indexed and binary free products of
residually free and fully residually free groups.

## Main declarations

- `TauCeti.LimitGroup.IsResiduallyFree.isFullyResiduallyFree_of_isMulCommutative`: every
  commutative residually free group is fully residually free.
- `TauCeti.LimitGroup.IsResiduallyFree.isCSA_of_isCommTransitive`,
  `TauCeti.LimitGroup.IsResiduallyFree.isFullyResiduallyFree_of_isCSA`,
  `TauCeti.LimitGroup.isFullyResiduallyFree_tfae`,
  `TauCeti.LimitGroup.isFullyResiduallyFree_iff_isResiduallyFree_and_isCSA`,
  `TauCeti.LimitGroup.isFullyResiduallyFree_iff_isResiduallyFree_and_isCommTransitive`,
  `TauCeti.LimitGroup.isLimitGroup_iff_isResiduallyFree_and_isCommTransitive`,
  `TauCeti.LimitGroup.isLimitGroup_iff_isResiduallyFree_and_isCSA`: Benjamin Baumslag's criterion
  identifying full residual freeness (and limit groups) with residual freeness plus the CSA
  property or commutation transitivity.
- `TauCeti.LimitGroup.isLimitGroup_multiplicative_fin_int`,
  `TauCeti.LimitGroup.isLimitGroup_fin_multiplicative_int`,
  `TauCeti.LimitGroup.IsResiduallyFree.exists_mulEquiv_multiplicative_fin_int`,
  `TauCeti.LimitGroup.IsLimitGroup.exists_mulEquiv_multiplicative_fin_int`,
  `TauCeti.LimitGroup.isLimitGroup_and_isMulCommutative_iff_exists_mulEquiv_fin_int`,
  `TauCeti.LimitGroup.IsResiduallyFree.exists_subgroup_mulEquiv_multiplicative_fin_int`: free
  abelian groups `ℤ^k` are limit groups, and every finitely generated commutative residually free
  group (or subgroup) is isomorphic to `ℤ^k` for some `k : ℕ`.
- `FreeGroup.not_isSolvable_fin_two`, `FreeGroup.not_isSolvable`,
  `TauCeti.LimitGroup.IsResiduallyFree.isMulCommutative_tfae`,
  `TauCeti.LimitGroup.IsResiduallyFree.isNilpotent_iff_isMulCommutative`,
  `TauCeti.LimitGroup.IsResiduallyFree.isSolvable_iff_isMulCommutative`,
  `TauCeti.LimitGroup.IsResiduallyFree.not_exists_injective_freeGroup_fin_two_iff_isMulCommutative`,
  `TauCeti.LimitGroup.IsResiduallyFree.amenable_iff_isMulCommutative`,
  `TauCeti.LimitGroup.IsResiduallyFree.amenable_tfae`,
  `TauCeti.LimitGroup.IsResiduallyFree.isMulCommutative_or_exists_injective_freeGroup_fin_two`,
  `TauCeti.LimitGroup.IsLimitGroup.isMulCommutative_or_exists_injective_freeGroup_fin_two`:
  collapse of nilpotency, solvability, non-embedding of `F₂`, and discrete amenability to
  commutativity, together with the Tits alternative for all subgroups of residually free and limit
  groups.
- `TauCeti.LimitGroup.IsFullyResiduallyFree.coprodI`,
  `TauCeti.LimitGroup.IsFullyResiduallyFree.coprod`,
  `TauCeti.LimitGroup.IsLimitGroup.coprod`,
  `TauCeti.LimitGroup.isResiduallyFree_coprod_tfae`,
  `TauCeti.LimitGroup.isResiduallyFree_coprod_iff`,
  `TauCeti.LimitGroup.isFullyResiduallyFree_coprod_iff`,
  `TauCeti.LimitGroup.not_isResiduallyFree_coprod_freeGroup_prod_int_int`: full residual freeness
  of arbitrary free products, Benjamin Baumslag's free-product theorem for nontrivial factors, and
  the finitely generated separating witness `(F₂ × ℤ) * ℤ`.
-/

public section

open Group Subgroup
open scoped commutatorElement

/-! ### Non-Solvability of Nonabelian Free Groups -/

section FreeGroupNotSolvable

/-- The free group of rank two is not solvable: mapping its two generators to the `5`-cycle
`(0 1 2 3 4)` and the transposition `(0 1)` surjects onto the non-solvable group
`Equiv.Perm (Fin 5)`. -/
theorem FreeGroup.not_isSolvable_fin_two : ¬ Group.IsSolvable (FreeGroup (Fin 2)) := by
  intro hsolv
  let c5 : Equiv.Perm (Fin 5) := ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩
  let s01 : Equiv.Perm (Fin 5) := Equiv.swap 0 1
  let φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) := FreeGroup.lift ![c5, s01]
  have hc5 : c5 ∈ φ.range := ⟨FreeGroup.of 0, by simp [φ]⟩
  have hs01 : s01 ∈ φ.range := ⟨FreeGroup.of 1, by simp [φ]⟩
  have hs12 : Equiv.swap (1 : Fin 5) 2 ∈ φ.range := by
    have h : Equiv.swap (1 : Fin 5) 2 = c5 * s01 * c5⁻¹ := by decide
    exact h ▸ mul_mem (mul_mem hc5 hs01) (inv_mem hc5)
  have hs23 : Equiv.swap (2 : Fin 5) 3 ∈ φ.range := by
    have h : Equiv.swap (2 : Fin 5) 3 = c5 ^ 2 * s01 * (c5 ^ 2)⁻¹ := by decide
    exact h ▸ mul_mem (mul_mem (pow_mem hc5 2) hs01) (inv_mem (pow_mem hc5 2))
  have hs34 : Equiv.swap (3 : Fin 5) 4 ∈ φ.range := by
    have h : Equiv.swap (3 : Fin 5) 4 = c5 ^ 3 * s01 * (c5 ^ 3)⁻¹ := by decide
    exact h ▸ mul_mem (mul_mem (pow_mem hc5 3) hs01) (inv_mem (pow_mem hc5 3))
  have hs02 : Equiv.swap (0 : Fin 5) 2 ∈ φ.range := by
    have h : Equiv.swap (0 : Fin 5) 2 = Equiv.swap 1 2 * s01 * Equiv.swap 1 2 := by decide
    exact h ▸ mul_mem (mul_mem hs12 hs01) hs12
  have hs03 : Equiv.swap (0 : Fin 5) 3 ∈ φ.range := by
    have h : Equiv.swap (0 : Fin 5) 3 =
        Equiv.swap 2 3 * Equiv.swap 0 2 * Equiv.swap 2 3 := by decide
    exact h ▸ mul_mem (mul_mem hs23 hs02) hs23
  have hs04 : Equiv.swap (0 : Fin 5) 4 ∈ φ.range := by
    have h : Equiv.swap (0 : Fin 5) 4 =
        Equiv.swap 3 4 * Equiv.swap 0 3 * Equiv.swap 3 4 := by decide
    exact h ▸ mul_mem (mul_mem hs34 hs03) hs34
  have hswap_zero : ∀ k : Fin 5, Equiv.swap 0 k ∈ φ.range := by
    intro k
    fin_cases k
    · have h0 : Equiv.swap (0 : Fin 5) 0 = 1 := Equiv.swap_self 0
      exact h0 ▸ one_mem _
    · exact hs01
    · exact hs02
    · exact hs03
    · exact hs04
  have hswap_all : ∀ i j : Fin 5, Equiv.swap i j ∈ φ.range := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [Equiv.swap_self]; exact one_mem _
    · by_cases hi0 : i = 0
      · subst hi0; exact hswap_zero j
      · by_cases hj0 : j = 0
        · subst hj0; rw [Equiv.swap_comm]; exact hswap_zero i
        · have h : Equiv.swap i j = Equiv.swap 0 i * Equiv.swap 0 j * Equiv.swap 0 i := by
            revert i j hij hi0 hj0; decide
          exact h ▸ mul_mem (mul_mem (hswap_zero i) (hswap_zero j)) (hswap_zero i)
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff']
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact one_mem _
    | swap_mul τ x y _ ih => exact mul_mem (hswap_all x y) ih
  exact Equiv.Perm.not_isSolvable_fin_5 (Group.isSolvable_of_surjective hsurj)

/-- No free group on a nontrivial generator set is solvable. -/
theorem FreeGroup.not_isSolvable {α : Type*} [Nontrivial α] :
    ¬ Group.IsSolvable (FreeGroup α) := by
  intro hsolv
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hnc : ¬ Commute (FreeGroup.of a) (FreeGroup.of b) :=
    fun hc ↦ hab (FreeGroup.eq_of_commute_of_of hc)
  have hinj : Function.Injective (FreeGroup.lift ![FreeGroup.of a, FreeGroup.of b]) :=
    IsFreeGroup.injective_lift_of_not_commute hnc
  exact FreeGroup.not_isSolvable_fin_two (Group.isSolvable_of_isSolvable_injective hinj)

end FreeGroupNotSolvable

namespace TauCeti.LimitGroup

open GroupAlgGeom

/-! ### Commutative Residually Free Groups Are Fully Residually Free -/

section AbelianResiduallyFree

variable {G : Type*} [Group G]

private lemma sum_base_pow_mul_ne_zero {m : ℕ} {a : Fin m → ℤ} {B : ℕ}
    (hex : ∃ i, a i ≠ 0) (hB : ∑ i : Fin m, (a i).natAbs < B) :
    ∑ i : Fin m, (B : ℤ) ^ (i : ℕ) * a i ≠ 0 := by
  classical
  let nz : Finset (Fin m) := Finset.univ.filter fun i ↦ a i ≠ 0
  obtain ⟨i₀, hi₀⟩ := hex
  have hnz_ne : nz.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let k : Fin m := nz.max' hnz_ne
  have hk_mem : k ∈ nz := Finset.max'_mem nz hnz_ne
  have hak : a k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hk_gt : ∀ i : Fin m, k < i → a i = 0 := by
    intro i hki
    by_contra hai
    exact not_le_of_gt hki (Finset.le_max' nz i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩))
  have hB_pos : 1 < B := by
    have h1 : 1 ≤ (a k).natAbs := Int.natAbs_pos.mpr hak
    have h2 : (a k).natAbs ≤ ∑ i : Fin m, (a i).natAbs :=
      Finset.single_le_sum (f := fun i : Fin m ↦ (a i).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    omega
  have hB0 : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg B
  have hsplit : ∑ i : Fin m, (B : ℤ) ^ (i : ℕ) * a i =
      (B : ℤ) ^ (k : ℕ) * a k + ∑ i ∈ Finset.univ.filter (· < k), (B : ℤ) ^ (i : ℕ) * a i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < k)]
    have hrest : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < k), (B : ℤ) ^ (i : ℕ) * a i =
        (B : ℤ) ^ (k : ℕ) * a k := by
      rw [Finset.sum_eq_single k]
      · intro i hi hik
        have hle : k ≤ i := not_lt.mp (Finset.mem_filter.mp hi).2
        rw [hk_gt i (lt_of_le_of_ne hle hik.symm), mul_zero]
      · intro hk_not
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_irrefl k⟩) hk_not
    linarith
  rw [hsplit]
  rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
  · have hfilt_empty : Finset.univ.filter (· < k) = ∅ := by
      ext i
      simp [Fin.lt_def, hk0]
    rw [hfilt_empty, Finset.sum_empty, add_zero, hk0, pow_zero, one_mul]
    exact hak
  · have hk_pred : (k : ℕ) - 1 + 1 = (k : ℕ) := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
    let low := ∑ i ∈ Finset.univ.filter (· < k), (B : ℤ) ^ (i : ℕ) * a i
    have hlow_abs : |low| < (B : ℤ) ^ (k : ℕ) := by
      have htri : |low| ≤ ∑ i ∈ Finset.univ.filter (· < k), |(B : ℤ) ^ (i : ℕ) * a i| :=
        Finset.abs_sum_le_sum_abs _ _
      have hterm : ∑ i ∈ Finset.univ.filter (· < k), |(B : ℤ) ^ (i : ℕ) * a i| ≤
          ∑ i ∈ Finset.univ.filter (· < k), (B : ℤ) ^ ((k : ℕ) - 1) * |a i| := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_lt : (i : ℕ) ≤ (k : ℕ) - 1 := by
          have := Fin.lt_def.mp (Finset.mem_filter.mp hi).2
          omega
        rw [abs_mul, abs_of_nonneg (pow_nonneg hB0 _)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by exact_mod_cast (le_of_lt hB_pos)) hi_lt) (abs_nonneg _)
      have hsum_abs : ∑ i ∈ Finset.univ.filter (· < k), |a i| < (B : ℤ) := by
        have hle_univ : ∑ i ∈ Finset.univ.filter (· < k), |a i| ≤ ∑ i : Fin m, |a i| :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
        have heq_nat : ∑ i : Fin m, |a i| = ((∑ i : Fin m, (a i).natAbs : ℕ) : ℤ) := by
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Int.abs_eq_natAbs (a i)
        have hB_int : ((∑ i : Fin m, (a i).natAbs : ℕ) : ℤ) < (B : ℤ) := by exact_mod_cast hB
        linarith
      calc |low|
          ≤ ∑ i ∈ Finset.univ.filter (· < k), (B : ℤ) ^ ((k : ℕ) - 1) * |a i| :=
            htri.trans hterm
        _ = (B : ℤ) ^ ((k : ℕ) - 1) * ∑ i ∈ Finset.univ.filter (· < k), |a i| :=
            (Finset.mul_sum _ _ _).symm
        _ < (B : ℤ) ^ ((k : ℕ) - 1) * (B : ℤ) :=
            mul_lt_mul_of_pos_left hsum_abs
              (pow_pos (by exact_mod_cast (zero_lt_one.trans hB_pos)) _)
        _ = (B : ℤ) ^ (k : ℕ) := by rw [← pow_succ, hk_pred]
    have hhigh_abs : (B : ℤ) ^ (k : ℕ) ≤ |(B : ℤ) ^ (k : ℕ) * a k| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hB0 _)]
      have : (1 : ℤ) ≤ |a k| := Int.one_le_abs hak
      nlinarith [pow_nonneg hB0 (k : ℕ)]
    intro hsum0
    have heq_neg : low = -((B : ℤ) ^ (k : ℕ) * a k) := by linarith
    have habs_eq : |low| = |(B : ℤ) ^ (k : ℕ) * a k| := by rw [heq_neg, abs_neg]
    linarith

/-- Every commutative residually free group is fully residually free: homomorphisms from `G` to
`FreeGroup (Fin 2)` separating finitely many nonidentity elements have cyclic centralizer targets
isomorphic to `ℤ`, and a single base-`B` linear combination keeps every element nontrivial. -/
theorem IsResiduallyFree.isFullyResiduallyFree_of_isMulCommutative [IsMulCommutative G]
    (hG : IsResiduallyFree G) : IsFullyResiduallyFree G := by
  classical
  rw [isFullyResiduallyFree_iff_fin_two]
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · exact ⟨1, by simp⟩
  have hex_hom : ∀ g ∈ s, ∃ ψ : Additive G →+ ℤ, ψ (Additive.ofMul g) ≠ 0 := by
    intro g hg
    obtain ⟨φ, hφg⟩ := isResiduallyFree_iff_fin_two.mp hG g (hs g hg)
    let C : Subgroup (FreeGroup (Fin 2)) := centralizer {φ g}
    have hC_cyc : IsCyclic C := IsFreeGroup.isCyclic_centralizer hφg
    obtain ⟨r, hr⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hC_cyc
    have hr_ne : r ≠ 1 := by
      intro hr1
      have hmem : (⟨φ g, mem_centralizer_singleton_iff.mpr rfl⟩ : C) ∈ zpowers r :=
        hr ▸ mem_top _
      rw [hr1, zpowers_one_eq_bot, mem_bot, Subtype.ext_iff] at hmem
      exact hφg hmem
    have hr_val_ne : (r : FreeGroup (Fin 2)) ≠ 1 := fun h ↦ hr_ne (Subtype.ext h)
    have : Infinite C := by
      refine Infinite.of_injective (fun n : ℕ ↦ r ^ n) fun m n hmn ↦ ?_
      have hval : (r : FreeGroup (Fin 2)) ^ m = (r : FreeGroup (Fin 2)) ^ n := by
        simpa using congrArg Subtype.val hmn
      have hzpow : (r : FreeGroup (Fin 2)) ^ ((m : ℤ) - (n : ℤ)) = 1 := by
        rw [zpow_sub, zpow_natCast, zpow_natCast, hval, mul_inv_cancel]
      have hsub := (IsMulTorsionFree.zpow_eq_one_iff_right hr_val_ne).mp hzpow
      omega
    let eC : Multiplicative ℤ ≃* C := intEquivOfZPowersEqTop r hr
    have hrange : ∀ x : G, φ x ∈ C := fun x ↦
      mem_centralizer_singleton_iff.mpr
        (show φ x * φ g = φ g * φ x by rw [← map_mul, ← map_mul, mul_comm' x g])
    let φC : G →* C := φ.codRestrict C hrange
    let χ : G →* Multiplicative ℤ := eC.symm.toMonoidHom.comp φC
    refine ⟨MonoidHom.toAdditive χ, ?_⟩
    intro h0
    have hχ1 : χ g = 1 := Multiplicative.toAdd.injective h0
    have hφC1 : φC g = 1 := eC.symm.injective (hχ1.trans (map_one eC.symm).symm)
    exact hφg (congrArg Subtype.val hφC1)
  let eFin : Fin s.card ≃ s := s.equivFin.symm
  choose ψ hψ using fun i : Fin s.card ↦ hex_hom (eFin i).val (eFin i).property
  let B : ℕ := 1 + ∑ g ∈ s, ∑ i : Fin s.card, (ψ i (Additive.ofMul g)).natAbs
  let Ψ : Additive G →+ ℤ :=
    AddMonoidHom.mk' (fun x ↦ ∑ i : Fin s.card, (B : ℤ) ^ (i : ℕ) * ψ i x) fun x y ↦ by
      simp only [map_add, mul_add, Finset.sum_add_distrib]
  have hΨ_ne : ∀ g ∈ s, Ψ (Additive.ofMul g) ≠ 0 := by
    intro g hg
    dsimp [Ψ]
    refine sum_base_pow_mul_ne_zero ?_ ?_
    · refine ⟨s.equivFin ⟨g, hg⟩, ?_⟩
      have heq : (eFin (s.equivFin ⟨g, hg⟩)).val = g := by simp [eFin]
      simpa [heq] using hψ (s.equivFin ⟨g, hg⟩)
    · have hle : ∑ i : Fin s.card, (ψ i (Additive.ofMul g)).natAbs ≤
          ∑ x ∈ s, ∑ i : Fin s.card, (ψ i (Additive.ofMul x)).natAbs :=
        Finset.single_le_sum (f := fun x : G ↦ ∑ i : Fin s.card, (ψ i (Additive.ofMul x)).natAbs)
          (fun _ _ ↦ Nat.zero_le _) hg
      omega
  let Ψm : G →* Multiplicative ℤ := AddMonoidHom.toMultiplicative Ψ
  let ι : Multiplicative ℤ →* FreeGroup (Fin 2) := zpowersHom (FreeGroup (Fin 2)) (FreeGroup.of 0)
  refine ⟨ι.comp Ψm, fun g hg h1 ↦ ?_⟩
  simp only [MonoidHom.comp_apply, ι, zpowersHom_apply] at h1
  have hz : (Ψm g).toAdd = 0 :=
    (IsMulTorsionFree.zpow_eq_one_iff_right (FreeGroup.of_ne_one (0 : Fin 2))).mp h1
  exact hΨ_ne g hg hz

end AbelianResiduallyFree

/-! ### Benjamin Baumslag's Commutative-Transitivity Criterion -/

section BaumslagCriterion

variable {G : Type*} [Group G]

/-- Every residually free commutative-transitive group is CSA (its maximal abelian subgroups are
malnormal). -/
theorem IsResiduallyFree.isCSA_of_isCommTransitive (hRF : IsResiduallyFree G)
    (hCT : IsCommTransitive G) : IsCSA G := by
  refine isCSA_iff_isCommTransitive_and_commute_conj.mpr ⟨hCT, fun x g hx hxg ↦ ?_⟩
  rw [← commutatorElement_eq_one_iff_commute]
  by_contra hxg_ne
  obtain ⟨φ, hφ⟩ := isResiduallyFree_iff_fin_two.mp hRF ⁅x, g⁆ hxg_ne
  have hφx : φ x ≠ 1 := by
    intro hx1
    apply hφ
    rw [map_commutatorElement, hx1, commutatorElement_one_left]
  have hφ_conj : Commute (φ x) (φ g * φ x * (φ g)⁻¹) := by
    simpa only [map_mul, map_inv] using hxg.map φ
  have hφ_comm : Commute (φ x) (φ g) :=
    (isCSA_iff_isCommTransitive_and_commute_conj.mp IsFreeGroup.isCSA).2 (φ x) (φ g) hφx hφ_conj
  exact hφ ((map_commutatorElement φ x g).trans (commutatorElement_eq_one_iff_commute.mpr hφ_comm))

private lemma exists_single_ne_one_of_isGDomain (hdom : IsGDomain (MonoidHom.id G))
    {s : Finset G} (hs_ne : s.Nonempty) (hs : ∀ g ∈ s, g ≠ 1) :
    ∃ w : G, w ≠ 1 ∧ ∀ (H : Type*) [Group H] (φ : G →* H), φ w ≠ 1 → ∀ g ∈ s, φ g ≠ 1 := by
  classical
  induction hs_ne using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, hs a (Finset.mem_singleton_self a), fun _ _ _ hφa g hg ↦
      (Finset.mem_singleton.mp hg) ▸ hφa⟩
  | cons a s _ _ ih =>
    obtain ⟨w', hw'1, hw'⟩ := ih fun g hg ↦ hs g (Finset.mem_cons_of_mem hg)
    have ha1 : a ≠ 1 := hs a (Finset.mem_cons_self a s)
    obtain ⟨z, hz⟩ := (isGDomain_iff (MonoidHom.id G)).mp hdom a w' ha1 hw'1
    let w : G := ⁅a, z * w' * z⁻¹⁆
    have hw1 : w ≠ 1 := by
      rwa [ne_eq, commutatorElement_eq_one_iff_commute]
    refine ⟨w, hw1, fun H _ φ hφw g hg ↦ ?_⟩
    have hφa : φ a ≠ 1 := by
      intro h1
      apply hφw
      simp [w, map_commutatorElement, h1]
    have hφw' : φ w' ≠ 1 := by
      intro h1
      apply hφw
      simp [w, map_commutatorElement, h1]
    rcases Finset.mem_cons.mp hg with rfl | hgs
    · exact hφa
    · exact hw' H φ hφw' g hgs

/-- Every residually free CSA group is fully residually free. -/
theorem IsResiduallyFree.isFullyResiduallyFree_of_isCSA (hRF : IsResiduallyFree G)
    (hCSA : IsCSA G) : IsFullyResiduallyFree G := by
  by_cases hcomm : IsMulCommutative G
  · exact hRF.isFullyResiduallyFree_of_isMulCommutative
  · rw [isFullyResiduallyFree_iff_fin_two]
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · exact ⟨1, by simp⟩
    have hdom : IsGDomain (MonoidHom.id G) :=
      IsGDomain.of_isCSA_of_injective hCSA Function.injective_id hcomm
    obtain ⟨w, hw1, hw⟩ := exists_single_ne_one_of_isGDomain hdom hs_ne hs
    obtain ⟨φ, hφw⟩ := isResiduallyFree_iff_fin_two.mp hRF w hw1
    exact ⟨φ, hw (FreeGroup (Fin 2)) φ hφw⟩

/-- **Benjamin Baumslag's criterion** (1967): for any group `G`, full residual freeness,
residual freeness plus the CSA property, and residual freeness plus commutation transitivity are
all equivalent. -/
theorem isFullyResiduallyFree_tfae :
    List.TFAE
      [IsFullyResiduallyFree G,
       IsResiduallyFree G ∧ IsCSA G,
       IsResiduallyFree G ∧ IsCommTransitive G] := by
  tfae_have 1 → 2 := fun h ↦ ⟨h.isResiduallyFree, h.isCSA⟩
  tfae_have 2 → 3 := fun ⟨hRF, hCSA⟩ ↦ ⟨hRF, hCSA.isCommTransitive⟩
  tfae_have 3 → 2 := fun ⟨hRF, hCT⟩ ↦ ⟨hRF, hRF.isCSA_of_isCommTransitive hCT⟩
  tfae_have 2 → 1 := fun ⟨hRF, hCSA⟩ ↦ hRF.isFullyResiduallyFree_of_isCSA hCSA
  tfae_finish

/-- A group is fully residually free if and only if it is residually free and CSA. -/
theorem isFullyResiduallyFree_iff_isResiduallyFree_and_isCSA :
    IsFullyResiduallyFree G ↔ IsResiduallyFree G ∧ IsCSA G :=
  (isFullyResiduallyFree_tfae (G := G)).out 1 2

/-- **Benjamin Baumslag's theorem**: a group is fully residually free if and only if it is
residually free and commutative transitive. -/
theorem isFullyResiduallyFree_iff_isResiduallyFree_and_isCommTransitive :
    IsFullyResiduallyFree G ↔ IsResiduallyFree G ∧ IsCommTransitive G :=
  (isFullyResiduallyFree_tfae (G := G)).out 1 3

/-- A group is a limit group if and only if it is finitely generated, residually free, and
commutative transitive. -/
theorem isLimitGroup_iff_isResiduallyFree_and_isCommTransitive :
    IsLimitGroup G ↔ Group.FG G ∧ IsResiduallyFree G ∧ IsCommTransitive G := by
  rw [isLimitGroup_iff_isFullyResiduallyFree,
    isFullyResiduallyFree_iff_isResiduallyFree_and_isCommTransitive]

/-- A group is a limit group if and only if it is finitely generated, residually free, and CSA. -/
theorem isLimitGroup_iff_isResiduallyFree_and_isCSA :
    IsLimitGroup G ↔ Group.FG G ∧ IsResiduallyFree G ∧ IsCSA G := by
  rw [isLimitGroup_iff_isFullyResiduallyFree,
    isFullyResiduallyFree_iff_isResiduallyFree_and_isCSA]

end BaumslagCriterion

/-! ### Free Abelian Limit Groups and the Subgroup Alternative -/

section FreeAbelianAndAlternative

private def prodFinMulEquivSucc (k : ℕ) :
    Multiplicative ℤ × (Fin k → Multiplicative ℤ) ≃* Multiplicative (Fin (k + 1) → ℤ) where
  toFun p := Multiplicative.ofAdd (Fin.cons p.1.toAdd (fun i ↦ (p.2 i).toAdd))
  invFun f := (Multiplicative.ofAdd (f.toAdd 0), fun i ↦ Multiplicative.ofAdd (f.toAdd i.succ))
  left_inv p := by
    ext
    · rfl
    · simp
  right_inv f := by
    apply Multiplicative.toAdd.injective
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

/-- For every `k : ℕ`, the free abelian group `Multiplicative (Fin k → ℤ)` is a limit group:
for `k = 0` it is trivial, while for `k + 1` it is isomorphic to the centralizer extension of
`Multiplicative ℤ ≃* FreeGroup Unit` at the central generator `.ofAdd 1` of rank `k`. -/
theorem isLimitGroup_multiplicative_fin_int (k : ℕ) :
    IsLimitGroup (Multiplicative (Fin k → ℤ)) := by
  cases k with
  | zero =>
    exact isFullyResiduallyFree_of_subsingleton.isLimitGroup
  | succ k =>
    have hZ_frf : IsFullyResiduallyFree (Multiplicative ℤ) :=
      (isFullyResiduallyFree_of_isFreeGroup (G := FreeGroup Unit)).of_injective
        (f := FreeGroup.mulEquivIntOfUnique.symm.toMonoidHom)
        FreeGroup.mulEquivIntOfUnique.symm.injective
    let u : Multiplicative ℤ := Multiplicative.ofAdd 1
    have hu_ne : u ≠ 1 := by
      intro h
      have := congrArg Multiplicative.toAdd h
      simp [u] at this
    have hu_cen : u ∈ center (Multiplicative ℤ) := mem_center_iff.mpr fun g ↦ mul_comm g u
    have hZ_fg : Group.FG (Multiplicative ℤ) :=
      AddGroup.fg_iff_mul_fg.mp (inferInstance : AddGroup.FG ℤ)
    have hExt_frf : IsFullyResiduallyFree (CentralizerExt u k) :=
      isFullyResiduallyFree_centralizerExt hZ_frf hu_ne
    have hExt_lg : IsLimitGroup (CentralizerExt u k) := hExt_frf.isLimitGroup
    let e : CentralizerExt u k ≃* Multiplicative (Fin (k + 1) → ℤ) :=
      (CentralizerExt.equivProdOfMemCenter hu_cen).trans (prodFinMulEquivSucc k)
    exact (MulEquiv.isLimitGroup_iff e).mp hExt_lg

/-- For every `k : ℕ`, the finite direct power `Fin k → Multiplicative ℤ` is a limit group. -/
theorem isLimitGroup_fin_multiplicative_int (k : ℕ) :
    IsLimitGroup (Fin k → Multiplicative ℤ) :=
  (MulEquiv.isLimitGroup_iff (MulEquiv.funMultiplicative (Fin k) ℤ)).mp
    (isLimitGroup_multiplicative_fin_int k)

section GroupScope

variable {G : Type*} [Group G]

open scoped IsMulCommutative in
/-- Every finitely generated commutative residually free group is isomorphic to the free abelian
group `Multiplicative (Fin k → ℤ)` for some `k : ℕ`. -/
theorem IsResiduallyFree.exists_mulEquiv_multiplicative_fin_int [Group.FG G] [IsMulCommutative G]
    (hG : IsResiduallyFree G) :
    ∃ k : ℕ, Nonempty (G ≃* Multiplicative (Fin k → ℤ)) := by
  have : IsMulTorsionFree G := hG.isMulTorsionFree
  obtain ⟨s, hs⟩ := Group.isMulFG_iff.mp (inferInstance : Group.FG G)
  obtain ⟨k, _, he⟩ := CommGroup.equiv_multiplicative_fin_int_of_isMulTorsionFree hs
  exact ⟨k, he⟩

/-- Every commutative limit group is isomorphic to `Multiplicative (Fin k → ℤ)` for some `k : ℕ`. -/
theorem IsLimitGroup.exists_mulEquiv_multiplicative_fin_int [IsMulCommutative G]
    (hG : IsLimitGroup G) :
    ∃ k : ℕ, Nonempty (G ≃* Multiplicative (Fin k → ℤ)) := by
  have : Group.FG G := hG.fg
  exact hG.isFullyResiduallyFree.isResiduallyFree.exists_mulEquiv_multiplicative_fin_int

/-- Every finitely generated commutative subgroup of a residually free group is isomorphic to
`Multiplicative (Fin k → ℤ)` for some `k : ℕ`. -/
theorem IsResiduallyFree.exists_subgroup_mulEquiv_multiplicative_fin_int
    (hG : IsResiduallyFree G) (H : Subgroup G) [Group.FG H] [IsMulCommutative H] :
    ∃ k : ℕ, Nonempty (H ≃* Multiplicative (Fin k → ℤ)) :=
  (hG.of_injective H.subtype_injective).exists_mulEquiv_multiplicative_fin_int

/-- A group `G` is a commutative limit group if and only if `G` is isomorphic to
`Multiplicative (Fin k → ℤ)` for some `k : ℕ`. -/
theorem isLimitGroup_and_isMulCommutative_iff_exists_mulEquiv_fin_int :
    IsLimitGroup G ∧ IsMulCommutative G ↔
      ∃ k : ℕ, Nonempty (G ≃* Multiplicative (Fin k → ℤ)) := by
  refine ⟨fun ⟨hLG, hcomm⟩ ↦ hLG.exists_mulEquiv_multiplicative_fin_int, ?_⟩
  rintro ⟨k, ⟨e⟩⟩
  refine ⟨(MulEquiv.isLimitGroup_iff e.symm).mp (isLimitGroup_multiplicative_fin_int k), ?_⟩
  exact e.symm.surjective.isMulCommutative

/-- **Subgroup and solvability alternative for residually free groups**: for any residually free
group `G`, commutativity, nilpotency, solvability, and absence of an embedded rank-two free group
`FreeGroup (Fin 2) ↪* G` are all equivalent. -/
theorem IsResiduallyFree.isMulCommutative_tfae (hG : IsResiduallyFree G) :
    List.TFAE
      [IsMulCommutative G,
       IsNilpotent G,
       Group.IsSolvable G,
       ¬ ∃ φ : FreeGroup (Fin 2) →* G, Function.Injective φ] := by
  tfae_have 1 → 2 := fun _ ↦ CommGroup.isNilpotent
  tfae_have 2 → 3 := fun _ ↦ Group.IsNilpotent.to_isSolvable
  tfae_have 3 → 4 := by
    rintro hsolv ⟨φ, hφ⟩
    exact FreeGroup.not_isSolvable_fin_two (Group.isSolvable_of_isSolvable_injective hφ)
  tfae_have 4 → 1 := by
    intro hno
    by_contra hnc
    have hex : ∃ a b : G, ¬ Commute a b := by
      by_contra hall
      push Not at hall
      exact hnc ⟨⟨fun a b ↦ (hall a b).eq⟩⟩
    obtain ⟨a, b, hab⟩ := hex
    exact hno ⟨FreeGroup.lift ![a, b], hG.injective_lift_of_not_commute hab⟩
  tfae_finish

/-- A residually free group is nilpotent if and only if it is commutative. -/
theorem IsResiduallyFree.isNilpotent_iff_isMulCommutative (hG : IsResiduallyFree G) :
    IsNilpotent G ↔ IsMulCommutative G :=
  (hG.isMulCommutative_tfae).out 2 1

/-- A residually free group is solvable if and only if it is commutative. -/
theorem IsResiduallyFree.isSolvable_iff_isMulCommutative (hG : IsResiduallyFree G) :
    Group.IsSolvable G ↔ IsMulCommutative G :=
  (hG.isMulCommutative_tfae).out 3 1

/-- A residually free group admits no injective homomorphism from `FreeGroup (Fin 2)` if and only
if it is commutative. -/
theorem IsResiduallyFree.not_exists_injective_freeGroup_fin_two_iff_isMulCommutative
    (hG : IsResiduallyFree G) :
    (¬ ∃ φ : FreeGroup (Fin 2) →* G, Function.Injective φ) ↔ IsMulCommutative G :=
  (hG.isMulCommutative_tfae).out 4 1

open scoped IsMulCommutative in
/-- A discrete residually free group is amenable if and only if it is commutative. -/
theorem IsResiduallyFree.amenable_iff_isMulCommutative [TopologicalSpace G] [DiscreteTopology G]
    (hG : IsResiduallyFree G) :
    TauCeti.Amenable G ↔ IsMulCommutative G := by
  refine ⟨fun ham ↦ ?_, fun _ ↦ TauCeti.Amenable.of_commGroup⟩
  rw [← hG.not_exists_injective_freeGroup_fin_two_iff_isMulCommutative]
  rintro ⟨φ, hφ⟩
  exact TauCeti.not_amenable_of_injective_freeGroup φ hφ ham

/-- Five-way equivalence for a discrete residually free group: commutativity, nilpotency,
solvability, discrete amenability, and absence of an injective homomorphism from
`FreeGroup (Fin 2)`. -/
theorem IsResiduallyFree.amenable_tfae [TopologicalSpace G] [DiscreteTopology G]
    (hG : IsResiduallyFree G) :
    List.TFAE
      [IsMulCommutative G,
       IsNilpotent G,
       Group.IsSolvable G,
       TauCeti.Amenable G,
       ¬ ∃ φ : FreeGroup (Fin 2) →* G, Function.Injective φ] := by
  tfae_have 1 → 2 := (hG.isMulCommutative_tfae).out 1 2 |>.mp
  tfae_have 2 → 3 := (hG.isMulCommutative_tfae).out 2 3 |>.mp
  tfae_have 3 → 5 := (hG.isMulCommutative_tfae).out 3 4 |>.mp
  tfae_have 5 → 1 := (hG.isMulCommutative_tfae).out 4 1 |>.mp
  tfae_have 1 → 4 := hG.amenable_iff_isMulCommutative.mpr
  tfae_have 4 → 1 := hG.amenable_iff_isMulCommutative.mp
  tfae_finish

/-- **Tits alternative for subgroups of residually free groups**: every subgroup `H` of a
residually free group `G` is either commutative or contains an isomorphic copy of
`FreeGroup (Fin 2)`. -/
theorem IsResiduallyFree.isMulCommutative_or_exists_injective_freeGroup_fin_two
    (hG : IsResiduallyFree G) (H : Subgroup G) :
    IsMulCommutative H ∨ ∃ φ : FreeGroup (Fin 2) →* H, Function.Injective φ := by
  have hH : IsResiduallyFree H := hG.of_injective H.subtype_injective
  by_cases hcomm : IsMulCommutative H
  · exact Or.inl hcomm
  · refine Or.inr ?_
    by_contra hno
    exact hcomm (hH.not_exists_injective_freeGroup_fin_two_iff_isMulCommutative.mp hno)

/-- **Tits alternative for subgroups of limit groups**: every subgroup `H` of a limit group `G`
is either commutative or contains an isomorphic copy of `FreeGroup (Fin 2)`. -/
theorem IsLimitGroup.isMulCommutative_or_exists_injective_freeGroup_fin_two
    (hG : IsLimitGroup G) (H : Subgroup G) :
    IsMulCommutative H ∨ ∃ φ : FreeGroup (Fin 2) →* H, Function.Injective φ :=
  hG.isFullyResiduallyFree.isResiduallyFree.isMulCommutative_or_exists_injective_freeGroup_fin_two H

end GroupScope

end FreeAbelianAndAlternative

/-! ### Free Products and Benjamin Baumslag's Free-Product Theorem -/

section FreeProducts

/-- Any indexed free product `Monoid.CoprodI G` of fully residually free groups is fully residually
free: each finite set of nonidentity elements uses only finitely many letters across finitely many
factors, which survive under a free-product homomorphism into the free group
`Monoid.CoprodI (fun _ : ι ↦ FreeGroup (Fin 2))`. -/
theorem IsFullyResiduallyFree.coprodI {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (hG : ∀ i, IsFullyResiduallyFree (G i)) : IsFullyResiduallyFree (Monoid.CoprodI G) := by
  classical
  rw [isFullyResiduallyFree_iff_fin_two]
  intro s hs
  let I₀ : Finset ι :=
    s.biUnion fun x ↦ ((Monoid.CoprodI.Word.equiv x).toList.map Sigma.fst).toFinset
  have hex_φ : ∀ i : ι, ∃ φ : G i →* FreeGroup (Fin 2),
      ∀ x ∈ s, ∀ m : G i, (⟨i, m⟩ : Σ j, G j) ∈ (Monoid.CoprodI.Word.equiv x).toList → φ m ≠ 1 := by
    intro i
    by_cases hi : i ∈ I₀
    · let Sᵢ : Finset (G i) :=
        s.biUnion fun x ↦
          ((Monoid.CoprodI.Word.equiv x).toList.filterMap fun l ↦
            if h : l.1 = i then some (h ▸ l.2) else none).toFinset
      have hSᵢ : ∀ m ∈ Sᵢ, m ≠ 1 := by
        intro m hm
        obtain ⟨x, _, hm_list⟩ := Finset.mem_biUnion.mp hm
        rw [List.mem_toFinset, List.mem_filterMap] at hm_list
        obtain ⟨⟨j, g⟩, hmem, hsome⟩ := hm_list
        split_ifs at hsome with hj
        subst hj
        simp only [Option.some.injEq] at hsome
        subst hsome
        exact (Monoid.CoprodI.Word.equiv x).ne_one ⟨j, g⟩ hmem
      obtain ⟨φ, hφ⟩ := isFullyResiduallyFree_iff_fin_two.mp (hG i) Sᵢ hSᵢ
      refine ⟨φ, fun x hx m hm ↦ hφ m ?_⟩
      refine Finset.mem_biUnion.mpr ⟨x, hx, List.mem_toFinset.mpr ?_⟩
      exact List.mem_filterMap.mpr ⟨⟨i, m⟩, hm, by simp⟩
    · refine ⟨1, fun x hx m hm ↦ ?_⟩
      exfalso
      apply hi
      refine Finset.mem_biUnion.mpr ⟨x, hx, List.mem_toFinset.mpr ?_⟩
      exact List.mem_map.mpr ⟨⟨i, m⟩, hm, rfl⟩
  choose φ hφ using hex_φ
  let Φ : Monoid.CoprodI G →* Monoid.CoprodI (fun _ : ι ↦ FreeGroup (Fin 2)) :=
    Monoid.CoprodI.lift fun i ↦ (Monoid.CoprodI.of (i := i)).comp (φ i)
  let mapLetter : (Σ i, G i) → (Σ _ : ι, FreeGroup (Fin 2)) := fun l ↦ ⟨l.1, φ l.1 l.2⟩
  have hΦ_ne : ∀ x ∈ s, Φ x ≠ 1 := by
    intro x hx
    let w := Monoid.CoprodI.Word.equiv x
    have hwx : w.prod = x := Monoid.CoprodI.Word.equiv.symm_apply_apply x
    have hw_nonempty : w.toList ≠ [] := by
      intro hnil
      have hw_emp : w = Monoid.CoprodI.Word.empty := Monoid.CoprodI.Word.ext hnil
      have hx1 : x = 1 := by rw [← hwx, hw_emp, Monoid.CoprodI.Word.prod_empty]
      exact hs x hx hx1
    let w' : Monoid.CoprodI.Word (fun _ : ι ↦ FreeGroup (Fin 2)) :=
      { toList := w.toList.map mapLetter
        ne_one := fun l' hl' ↦ by
          obtain ⟨⟨i, m⟩, hm, rfl⟩ := List.mem_map.mp hl'
          exact hφ i x hx m hm
        chain_ne := List.isChain_map_of_isChain mapLetter (fun _ _ hne ↦ hne) w.chain_ne }
    have hΦ_prod : Φ x = w'.prod := by
      rw [← hwx]
      simp only [Φ, Monoid.CoprodI.Word.prod, w', mapLetter, map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun l _ ↦ by
        simp [Monoid.CoprodI.lift_of])
    rw [hΦ_prod]
    intro h1
    have hw'_eq : w' = Monoid.CoprodI.Word.empty :=
      Monoid.CoprodI.Word.equiv.symm.injective (h1.trans Monoid.CoprodI.Word.prod_empty.symm)
    have hnil : w'.toList = [] := congrArg Monoid.CoprodI.Word.toList hw'_eq
    exact hw_nonempty (List.map_eq_nil_iff.mp hnil)
  have hFree : IsFullyResiduallyFree (Monoid.CoprodI (fun _ : ι ↦ FreeGroup (Fin 2))) :=
    isFullyResiduallyFree_of_isFreeGroup
  obtain ⟨ψ, hψ⟩ := isFullyResiduallyFree_iff_fin_two.mp hFree (s.image Φ) fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hΦ_ne x hx
  exact ⟨ψ.comp Φ, fun x hx ↦ hψ (Φ x) (Finset.mem_image_of_mem Φ hx)⟩

private def coprodBoolFamily.{u, v} (G : Type u) (H : Type v) : Bool → Type (max u v)
  | false => ULift.{v} G
  | true => ULift.{u} H

private instance instGroupCoprodBoolFamily.{u, v} {G : Type u} {H : Type v} [Group G] [Group H] :
    ∀ b, Group (coprodBoolFamily G H b)
  | false => inferInstanceAs (Group (ULift.{v} G))
  | true => inferInstanceAs (Group (ULift.{u} H))

private def coprodEquivCoprodIBool.{u, v} (G : Type u) (H : Type v) [Group G] [Group H] :
    Monoid.Coprod G H ≃* Monoid.CoprodI (coprodBoolFamily G H) :=
  (MulEquiv.coprodCongr (MulEquiv.ulift : ULift.{v} G ≃* G).symm
    (MulEquiv.ulift : ULift.{u} H ≃* H).symm).trans
    (Monoid.CoprodI.boolEquivCoprod (coprodBoolFamily G H)).symm

private lemma group_fg_coprod {G H : Type*} [Group G] [Group H] [Group.FG G] [Group.FG H] :
    Group.FG (Monoid.Coprod G H) := by
  classical
  obtain ⟨_, sG, _, hsG⟩ := Group.fg_iff'.mp ‹Group.FG G›
  obtain ⟨_, sH, _, hsH⟩ := Group.fg_iff'.mp ‹Group.FG H›
  rw [Group.fg_iff']
  refine ⟨_, sG.image Monoid.Coprod.inl ∪ sH.image Monoid.Coprod.inr, rfl, ?_⟩
  rw [eq_top_iff']
  intro x
  induction x using Monoid.Coprod.induction_on with
  | inl g =>
    have hg : g ∈ Subgroup.closure (sG : Set G) := hsG ▸ mem_top g
    have hmap : Monoid.Coprod.inl g ∈
        (Subgroup.closure (sG : Set G)).map (Monoid.Coprod.inl : G →* Monoid.Coprod G H) :=
      Subgroup.mem_map_of_mem (Monoid.Coprod.inl : G →* Monoid.Coprod G H) hg
    rw [MonoidHom.map_closure] at hmap
    exact Subgroup.closure_mono (by simp [Finset.coe_union, Finset.coe_image]) hmap
  | inr h =>
    have hh : h ∈ Subgroup.closure (sH : Set H) := hsH ▸ mem_top h
    have hmap : Monoid.Coprod.inr h ∈
        (Subgroup.closure (sH : Set H)).map (Monoid.Coprod.inr : H →* Monoid.Coprod G H) :=
      Subgroup.mem_map_of_mem (Monoid.Coprod.inr : H →* Monoid.Coprod G H) hh
    rw [MonoidHom.map_closure] at hmap
    exact Subgroup.closure_mono (by simp [Finset.coe_union, Finset.coe_image]) hmap
  | mul _ _ ha hb => exact mul_mem ha hb

/-- The binary free product `Monoid.Coprod G H` of two fully residually free groups is fully
residually free. -/
theorem IsFullyResiduallyFree.coprod.{u, v} {G : Type u} {H : Type v} [Group G] [Group H]
    (hG : IsFullyResiduallyFree G) (hH : IsFullyResiduallyFree H) :
    IsFullyResiduallyFree (Monoid.Coprod G H) := by
  have hfam : ∀ b : Bool, IsFullyResiduallyFree (coprodBoolFamily G H b) := by
    intro b
    cases b
    · exact hG.of_injective (f := (MulEquiv.ulift : ULift.{v} G ≃* G).toMonoidHom)
        (MulEquiv.ulift : ULift.{v} G ≃* G).injective
    · exact hH.of_injective (f := (MulEquiv.ulift : ULift.{u} H ≃* H).toMonoidHom)
        (MulEquiv.ulift : ULift.{u} H ≃* H).injective
  exact (IsFullyResiduallyFree.coprodI hfam).of_injective
    (f := (coprodEquivCoprodIBool G H).toMonoidHom)
    (coprodEquivCoprodIBool G H).injective

/-- The binary free product `Monoid.Coprod G H` of two limit groups is a limit group. -/
theorem IsLimitGroup.coprod {G : Type*} {H : Type*} [Group G] [Group H]
    (hG : IsLimitGroup G) (hH : IsLimitGroup H) :
    IsLimitGroup (Monoid.Coprod G H) := by
  have : Group.FG G := hG.fg
  have : Group.FG H := hH.fg
  have : Group.FG (Monoid.Coprod G H) := group_fg_coprod
  exact (hG.isFullyResiduallyFree.coprod hH.isFullyResiduallyFree).isLimitGroup

private lemma comm_inr_conj_inl_ne_one {A : Type*} {B : Type*} [Group A] [Group B]
    {a y : A} {b : B} (ha : a ≠ 1) (hy : y ≠ 1) (hb : b ≠ 1) :
    ⁅(Monoid.Coprod.inl a : Monoid.Coprod A B),
      Monoid.Coprod.inr b * Monoid.Coprod.inl y * (Monoid.Coprod.inr b)⁻¹⁆ ≠
      (1 : Monoid.Coprod A B) := by
  classical
  let e := coprodEquivCoprodIBool A B
  let F := coprodBoolFamily A B
  let La : F false := ULift.up a
  let Ly : F false := ULift.up y
  let Lb : F true := ULift.up b
  have hLa : La ≠ 1 := fun h ↦ ha (congrArg ULift.down h)
  have hLy : Ly ≠ 1 := fun h ↦ hy (congrArg ULift.down h)
  have hLb : Lb ≠ 1 := fun h ↦ hb (congrArg ULift.down h)
  have hLa_inv : La⁻¹ ≠ 1 := inv_ne_one.mpr hLa
  have hLy_inv : Ly⁻¹ ≠ 1 := inv_ne_one.mpr hLy
  have hLb_inv : Lb⁻¹ ≠ 1 := inv_ne_one.mpr hLb
  let L : List (Σ k : Bool, F k) :=
    [⟨false, La⟩, ⟨true, Lb⟩, ⟨false, Ly⟩, ⟨true, Lb⁻¹⟩,
     ⟨false, La⁻¹⟩, ⟨true, Lb⟩, ⟨false, Ly⁻¹⟩, ⟨true, Lb⁻¹⟩]
  have hne_one : ∀ l ∈ L, l.2 ≠ 1 := by
    rintro l hl
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hLa
    · exact hLb
    · exact hLy
    · exact hLb_inv
    · exact hLa_inv
    · exact hLb
    · exact hLy_inv
    · exact hLb_inv
  have hchain : L.IsChain (fun l l' ↦ l.1 ≠ l'.1) := by
    have hmap : L.map Sigma.fst = [false, true, false, true, false, true, false, true] := rfl
    have hch : ([false, true, false, true, false, true, false, true] : List Bool).IsChain (· ≠ ·) :=
      by decide
    rwa [hmap.symm, List.isChain_map] at hch
  let w : Monoid.CoprodI.Word F := ⟨L, hne_one, hchain⟩
  have he_inl : ∀ g : A, e (Monoid.Coprod.inl g) = Monoid.CoprodI.of (i := false) (ULift.up g) :=
    fun g ↦ by
      change (Monoid.CoprodI.boolEquivCoprod F).symm
          (Monoid.Coprod.map (MulEquiv.ulift.symm : A ≃* F false).toMonoidHom
            (MulEquiv.ulift.symm : B ≃* F true).toMonoidHom (Monoid.Coprod.inl g)) = _
      have hmap := DFunLike.congr_fun
        (Monoid.Coprod.map_comp_inl (MulEquiv.ulift.symm : A ≃* F false).toMonoidHom
          (MulEquiv.ulift.symm : B ≃* F true).toMonoidHom) g
      simp only [MonoidHom.comp_apply] at hmap
      rw [hmap]
      exact Monoid.CoprodI.boolEquivCoprod_symm_inl (M := F) (ULift.up g)
  have he_inr : ∀ g : B, e (Monoid.Coprod.inr g) = Monoid.CoprodI.of (i := true) (ULift.up g) :=
    fun g ↦ by
      change (Monoid.CoprodI.boolEquivCoprod F).symm
          (Monoid.Coprod.map (MulEquiv.ulift.symm : A ≃* F false).toMonoidHom
            (MulEquiv.ulift.symm : B ≃* F true).toMonoidHom (Monoid.Coprod.inr g)) = _
      have hmap := DFunLike.congr_fun
        (Monoid.Coprod.map_comp_inr (MulEquiv.ulift.symm : A ≃* F false).toMonoidHom
          (MulEquiv.ulift.symm : B ≃* F true).toMonoidHom) g
      simp only [MonoidHom.comp_apply] at hmap
      rw [hmap]
      exact Monoid.CoprodI.boolEquivCoprod_symm_inr (M := F) (ULift.up g)
  have he_eq : e ⁅(Monoid.Coprod.inl a : Monoid.Coprod A B),
      Monoid.Coprod.inr b * Monoid.Coprod.inl y * (Monoid.Coprod.inr b)⁻¹⁆ = w.prod := by
    simp only [commutatorElement_def, mul_inv_rev, inv_inv, map_mul, map_inv, he_inl, he_inr,
      Monoid.CoprodI.Word.prod, w, L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, mul_assoc]
    rfl
  intro h1
  have hw1 : w.prod = 1 := he_eq.symm.trans ((congrArg e h1).trans (map_one e))
  have hw_emp : w = Monoid.CoprodI.Word.empty :=
    Monoid.CoprodI.Word.equiv.symm.injective (hw1.trans Monoid.CoprodI.Word.prod_empty.symm)
  have hnil : L = [] := congrArg Monoid.CoprodI.Word.toList hw_emp
  simp [L] at hnil

private lemma isCommTransitive_left_of_isResiduallyFree_coprod {A : Type*} {B : Type*}
    [Group A] [Group B] [Nontrivial B] (hRF : IsResiduallyFree (Monoid.Coprod A B)) :
    IsCommTransitive A := by
  rw [isCommTransitive_iff]
  intro x y z hy hxy hyz
  rw [← commutatorElement_eq_one_iff_commute]
  by_contra hxz
  obtain ⟨b, hb⟩ := exists_ne (1 : B)
  let w : Monoid.Coprod A B :=
    ⁅(Monoid.Coprod.inl ⁅x, z⁆ : Monoid.Coprod A B),
      Monoid.Coprod.inr b * Monoid.Coprod.inl y * (Monoid.Coprod.inr b)⁻¹⁆
  have hw_ne : w ≠ 1 := comm_inr_conj_inl_ne_one hxz hy hb
  obtain ⟨ψ, hψ⟩ := isResiduallyFree_iff_fin_two.mp hRF w hw_ne
  let f : A →* FreeGroup (Fin 2) := ψ.comp Monoid.Coprod.inl
  have hf_xz : f ⁅x, z⁆ ≠ 1 := by
    intro h1
    have hψ_xz : ψ (Monoid.Coprod.inl ⁅x, z⁆) = 1 := h1
    apply hψ
    rw [show w = ⁅Monoid.Coprod.inl ⁅x, z⁆,
      Monoid.Coprod.inr b * Monoid.Coprod.inl y * (Monoid.Coprod.inr b)⁻¹⁆ from rfl,
      map_commutatorElement, hψ_xz, commutatorElement_one_left]
  have hf_y : f y ≠ 1 := by
    intro h1
    have hψ_y : ψ (Monoid.Coprod.inl y) = 1 := h1
    apply hψ
    simp [w, map_commutatorElement, hψ_y]
  have hcomm_fz : Commute (f x) (f z) :=
    IsFreeGroup.commute_trans (hxy.map f) (hyz.map f) hf_y
  exact hf_xz
    ((map_commutatorElement f x z).trans (commutatorElement_eq_one_iff_commute.mpr hcomm_fz))

/-- **Benjamin Baumslag's free-product theorem**: for nontrivial groups `A` and `B`, residual
freeness of `Monoid.Coprod A B`, full residual freeness of `Monoid.Coprod A B`, and simultaneous
full residual freeness of both factors `A` and `B` are all equivalent. -/
theorem isResiduallyFree_coprod_tfae {A : Type*} {B : Type*} [Group A] [Group B]
    [Nontrivial A] [Nontrivial B] :
    List.TFAE
      [IsResiduallyFree (Monoid.Coprod A B),
       IsFullyResiduallyFree (Monoid.Coprod A B),
       IsFullyResiduallyFree A ∧ IsFullyResiduallyFree B] := by
  tfae_have 3 → 2 := fun ⟨hA, hB⟩ ↦ hA.coprod hB
  tfae_have 2 → 1 := fun h ↦ h.isResiduallyFree
  tfae_have 1 → 3 := by
    intro hRF
    have hRF_A : IsResiduallyFree A := hRF.of_injective Monoid.Coprod.inl_injective
    have hRF_B : IsResiduallyFree B := hRF.of_injective Monoid.Coprod.inr_injective
    have hCT_A : IsCommTransitive A := isCommTransitive_left_of_isResiduallyFree_coprod hRF
    have hRF_BA : IsResiduallyFree (Monoid.Coprod B A) :=
      hRF.of_injective (f := (MulEquiv.coprodComm B A).toMonoidHom)
        (MulEquiv.coprodComm B A).injective
    have hCT_B : IsCommTransitive B := isCommTransitive_left_of_isResiduallyFree_coprod hRF_BA
    exact ⟨isFullyResiduallyFree_iff_isResiduallyFree_and_isCommTransitive.mpr ⟨hRF_A, hCT_A⟩,
      isFullyResiduallyFree_iff_isResiduallyFree_and_isCommTransitive.mpr ⟨hRF_B, hCT_B⟩⟩
  tfae_finish

/-- For nontrivial groups `A` and `B`, the free product `Monoid.Coprod A B` is residually free if
and only if both `A` and `B` are fully residually free. -/
theorem isResiduallyFree_coprod_iff {A : Type*} {B : Type*} [Group A] [Group B]
    [Nontrivial A] [Nontrivial B] :
    IsResiduallyFree (Monoid.Coprod A B) ↔ IsFullyResiduallyFree A ∧ IsFullyResiduallyFree B :=
  (isResiduallyFree_coprod_tfae (A := A) (B := B)).out 1 3

/-- For nontrivial groups `A` and `B`, the free product `Monoid.Coprod A B` is fully residually
free if and only if both `A` and `B` are fully residually free. -/
theorem isFullyResiduallyFree_coprod_iff {A : Type*} {B : Type*} [Group A] [Group B]
    [Nontrivial A] [Nontrivial B] :
    IsFullyResiduallyFree (Monoid.Coprod A B) ↔ IsFullyResiduallyFree A ∧ IsFullyResiduallyFree B :=
  (isResiduallyFree_coprod_tfae (A := A) (B := B)).out 2 3

/-- **Concrete separation witness for free products of residually free groups**: the finitely
generated free product `(FreeGroup (Fin 2) × Multiplicative ℤ) ∗ Multiplicative ℤ` has two
finitely generated residually free factors, yet is not residually free. -/
theorem not_isResiduallyFree_coprod_freeGroup_prod_int_int :
    Group.FG (Monoid.Coprod (FreeGroup (Fin 2) × Multiplicative ℤ) (Multiplicative ℤ)) ∧
      IsResiduallyFree (FreeGroup (Fin 2) × Multiplicative ℤ) ∧
      IsResiduallyFree (Multiplicative ℤ) ∧
      ¬ IsResiduallyFree
        (Monoid.Coprod (FreeGroup (Fin 2) × Multiplicative ℤ) (Multiplicative ℤ)) := by
  have hZ_rf : IsResiduallyFree (Multiplicative ℤ) :=
    (isFullyResiduallyFree_of_isFreeGroup (G := FreeGroup Unit)).isResiduallyFree.of_injective
      (f := FreeGroup.mulEquivIntOfUnique.symm.toMonoidHom)
      FreeGroup.mulEquivIntOfUnique.symm.injective
  have : Nontrivial (Multiplicative ℤ) :=
    ⟨⟨1, Multiplicative.ofAdd 1, fun h ↦ by
      have := congrArg Multiplicative.toAdd h; simp at this⟩⟩
  refine ⟨group_fg_coprod, isResiduallyFree_freeGroup_prod_int, hZ_rf, fun hRF ↦ ?_⟩
  exact not_isFullyResiduallyFree_freeGroup_prod_int
    ((isResiduallyFree_coprod_iff.mp hRF).1)

end FreeProducts

end TauCeti.LimitGroup

end
