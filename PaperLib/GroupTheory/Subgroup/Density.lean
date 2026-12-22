/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow
public import PaperLib.GroupTheory.SpecificGroups.Quaternion

import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.IntervalCases
import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import TauCeti.Algebra.Group.Subgroup.Cover

/-!
# Subgroup-Lattice Density and the Burnside–Roquette Unique Prime-Order Subgroup Theorem

A group $G$ has *dense $\mathcal{X}$-subgroups* (`Group.HasDenseSubgroups P`) if every non-covering
strict inclusion $H < K$ in `Subgroup G` admits an intermediate subgroup $X$ satisfying $P(X)$ and
$H < X < K$. All results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **General subgroup-lattice density**: equivalence of the non-covering formulation, the nonempty
   open-interval formulation `(Set.Ioo H K).Nonempty`, and the non-maximal-subgroup (non-coatom)
   formulation `¬ IsCoatom (H.subgroupOf K)`, together with monotonicity in $P$, isomorphism
   invariance, subgroup heredity for hereditary properties, and normal-subgroup density witnesses
   (Mann, 1968).
2. **Burnside–Roquette unique prime-order subgroup theorem**: a nontrivial finite $p$-group has a
   unique subgroup of cardinality $p$ if and only if it is cyclic or ($p = 2$ and) generalized
   quaternion of order $2^n$ ($n \ge 3$) (Suzuki, 1986), together with positive cyclic and negative
   elementary-abelian sharpness witnesses.

## Main definitions

* `Group.HasDenseSubgroups`: predicate expressing that every non-covering strict inclusion
  $H < K$ in `Subgroup G` admits an intermediate subgroup satisfying a given property `P`.

## Main results

* `Group.hasDenseSubgroups_def`, `Group.hasDenseSubgroups_iff`,
  `Group.hasDenseSubgroups_iff_forall_ioo_nonempty`,
  `Group.hasDenseSubgroups_iff_forall_not_isCoatom_subgroupOf`, `Group.HasDenseSubgroups.mono`,
  `Group.hasDenseSubgroups_of_forall`, `MulEquiv.hasDenseSubgroups_iff`,
  `Group.HasDenseSubgroups.subgroup`: equivalent characterizations, monotonicity, isomorphism
  invariance, and subgroup heredity for subgroup-lattice density.
* `IsMulCommutative.hasDenseNormalSubgroups`, `QuaternionGroup.hasDenseNormalSubgroups`,
  `alternatingGroup.not_hasDenseNormalSubgroups_four`: positive and negative normal-subgroup
  density witnesses.
* `IsPGroup.existsUnique_natCard_subgroup_eq_prime_iff_quaternion_pow`,
  `IsPGroup.existsUnique_natCard_subgroup_eq_prime_iff`,
  `IsCyclic.existsUnique_natCard_subgroup_eq_prime`,
  `Subgroup.not_existsUnique_natCard_eq_prime_prod_zmod`: Burnside–Roquette unique prime-order
  subgroup characterization and sharpness witnesses.

## References

* A. Mann, *Groups with dense normal subgroups*, Israel J. Math. 6 (1968), 13–25,
  `doi:10.1007/bf02771600`.
* G. Vincenzi, *Groups with dense pronormal subgroups*, Ricerche Mat. 40 (1991), 75–79.
* R. Schmidt, *Subgroup Lattices of Groups*, De Gruyter Expositions in Mathematics, vol. 14,
  De Gruyter, 1994, `doi:10.1515/9783110868647`.
* M. Suzuki, *Group Theory II*, Grundlehren der mathematischen Wissenschaften, vol. 248,
  Springer, 1986, (4.4), `doi:10.1007/978-3-642-86885-6`.
* Marius Tărnăuceanu, *Finite groups with dense solitary subgroups*, arXiv:2412.08782 (2024)
  (source licensed under CC BY 4.0).

## Tags

subgroup lattice, dense subgroups, normal subgroups, p-group, Burnside-Roquette, quaternion group
-/

public section

open Subgroup

/-! ### 1. General Subgroup-Lattice Density -/

section DenseSubgroups

variable {G : Type*} [Group G]

/-- A group `G` has *dense `P`-subgroups* if for every strict inclusion `H < K` in `Subgroup G`
that is not a covering relation (`¬ H ⋖ K`), there exists a subgroup `X` satisfying `P X` and
`H < X < K`. -/
@[expose]
def Group.HasDenseSubgroups (P : Subgroup G → Prop) : Prop :=
  ∀ ⦃H K : Subgroup G⦄, H < K → ¬ H ⋖ K → ∃ X : Subgroup G, P X ∧ H < X ∧ X < K

/-- Definitional expansion of `Group.HasDenseSubgroups`. -/
theorem Group.hasDenseSubgroups_def (P : Subgroup G → Prop) :
    Group.HasDenseSubgroups P =
      ∀ ⦃H K : Subgroup G⦄, H < K → ¬ H ⋖ K → ∃ X : Subgroup G, P X ∧ H < X ∧ X < K := rfl

@[grind =]
theorem Group.hasDenseSubgroups_iff {P : Subgroup G → Prop} :
    Group.HasDenseSubgroups P ↔
      ∀ ⦃H K : Subgroup G⦄, H < K → ¬ H ⋖ K → ∃ X : Subgroup G, P X ∧ H < X ∧ X < K := Iff.rfl

/-- Open-interval characterization of `Group.HasDenseSubgroups`: every nonempty open interval
`Set.Ioo H K` in `Subgroup G` contains a subgroup satisfying `P`. -/
theorem Group.hasDenseSubgroups_iff_forall_ioo_nonempty {P : Subgroup G → Prop} :
    Group.HasDenseSubgroups P ↔
      ∀ ⦃H K : Subgroup G⦄, (Set.Ioo H K).Nonempty → ∃ X : Subgroup G, P X ∧ H < X ∧ X < K := by
  refine ⟨fun h H K ⟨Y, hHY, hYK⟩ ↦ h (hHY.trans hYK) fun hcov ↦ hcov.2 hHY hYK,
    fun h H K hHK hnotCov ↦ h ?_⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  exact hnotCov (covBy_iff_Ioo_eq.mpr ⟨hHK, hemp⟩)

/-- Maximal-subgroup characterization of `Group.HasDenseSubgroups`: for every strict inclusion
`H < K` in which `H.subgroupOf K` is not a maximal proper subgroup (`IsCoatom`) of `K`, there
exists `X` satisfying `P X` with `H < X < K`. -/
theorem Group.hasDenseSubgroups_iff_forall_not_isCoatom_subgroupOf {P : Subgroup G → Prop} :
    Group.HasDenseSubgroups P ↔
      ∀ ⦃H K : Subgroup G⦄, H < K → ¬ IsCoatom (H.subgroupOf K) →
        ∃ X : Subgroup G, P X ∧ H < X ∧ X < K := by
  refine forall₂_congr fun H K ↦ imp_congr_right fun hHK ↦ ?_
  rw [Subgroup.covBy_iff_isCoatom_subgroupOf hHK.le]

/-- Monotonicity of `Group.HasDenseSubgroups` in the subgroup predicate `P`. -/
theorem Group.HasDenseSubgroups.mono {P Q : Subgroup G → Prop}
    (h : Group.HasDenseSubgroups P) (hPQ : ∀ X : Subgroup G, P X → Q X) :
    Group.HasDenseSubgroups Q := fun _ _ hHK hcov ↦ by
  obtain ⟨X, hPX, hHX, hXK⟩ := h hHK hcov
  exact ⟨X, hPQ X hPX, hHX, hXK⟩

/-- If every subgroup of `G` satisfies `P`, then `G` has dense `P`-subgroups. -/
theorem Group.hasDenseSubgroups_of_forall {P : Subgroup G → Prop}
    (hP : ∀ X : Subgroup G, P X) : Group.HasDenseSubgroups P :=
  Group.hasDenseSubgroups_iff_forall_ioo_nonempty.mpr fun _ _ ⟨X, hHX, hXK⟩ ↦
    ⟨X, hP X, hHX, hXK⟩

private theorem hasDenseSubgroups_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {P₁ : Subgroup G₁ → Prop} {P₂ : Subgroup G₂ → Prop}
    (hP : ∀ H : Subgroup G₁, P₁ H → P₂ (H.map (e : G₁ →* G₂)))
    (h₁ : Group.HasDenseSubgroups P₁) : Group.HasDenseSubgroups P₂ := by
  rw [Group.hasDenseSubgroups_iff_forall_ioo_nonempty] at h₁ ⊢
  intro H K ⟨Y, hHY, hYK⟩
  have hHY' : H.comap (e : G₁ →* G₂) < Y.comap (e : G₁ →* G₂) :=
    e.comapSubgroup.lt_iff_lt.mpr hHY
  have hYK' : Y.comap (e : G₁ →* G₂) < K.comap (e : G₁ →* G₂) :=
    e.comapSubgroup.lt_iff_lt.mpr hYK
  obtain ⟨X, hPX, hHX, hXK⟩ := h₁ ⟨Y.comap (e : G₁ →* G₂), hHY', hYK'⟩
  refine ⟨X.map (e : G₁ →* G₂), hP X hPX, ?_, ?_⟩
  · have hlt : (H.comap (e : G₁ →* G₂)).map (e : G₁ →* G₂) < X.map (e : G₁ →* G₂) :=
      e.mapSubgroup.lt_iff_lt.mpr hHX
    rwa [map_comap_eq_self_of_surjective (f := (e : G₁ →* G₂)) e.surjective H] at hlt
  · have hlt : X.map (e : G₁ →* G₂) < (K.comap (e : G₁ →* G₂)).map (e : G₁ →* G₂) :=
      e.mapSubgroup.lt_iff_lt.mpr hXK
    rwa [map_comap_eq_self_of_surjective (f := (e : G₁ →* G₂)) e.surjective K] at hlt

/-- Isomorphism invariance of `Group.HasDenseSubgroups` for any isomorphism-equivariant subgroup
property. -/
theorem MulEquiv.hasDenseSubgroups_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {P₁ : Subgroup G₁ → Prop} {P₂ : Subgroup G₂ → Prop}
    (hP : ∀ H : Subgroup G₁, P₁ H ↔ P₂ (H.map (e : G₁ →* G₂))) :
    Group.HasDenseSubgroups P₁ ↔ Group.HasDenseSubgroups P₂ := by
  refine ⟨hasDenseSubgroups_of_mulEquiv e fun H h ↦ (hP H).mp h,
    hasDenseSubgroups_of_mulEquiv e.symm fun K h ↦ (hP _).mpr ?_⟩
  have hmap : (K.map (e.symm : G₂ →* G₁)).map (e : G₁ →* G₂) = K := by
    rw [Subgroup.map_map]
    simp
  rwa [hmap]

/-- Subgroup heredity for `Group.HasDenseSubgroups` whenever `X ≤ M` and `P_G X` imply
`P_M (X.subgroupOf M)`. -/
theorem Group.HasDenseSubgroups.subgroup {P_G : Subgroup G → Prop}
    (hG : Group.HasDenseSubgroups P_G) (M : Subgroup G) {P_M : Subgroup M → Prop}
    (hPM : ∀ X : Subgroup G, X ≤ M → P_G X → P_M (X.subgroupOf M)) :
    Group.HasDenseSubgroups P_M := by
  rw [Group.hasDenseSubgroups_iff_forall_ioo_nonempty] at hG ⊢
  intro A B ⟨Y, hAY, hYB⟩
  have hAY' : A.map M.subtype < Y.map M.subtype := map_subtype_lt_map_subtype.mpr hAY
  have hYB' : Y.map M.subtype < B.map M.subtype := map_subtype_lt_map_subtype.mpr hYB
  obtain ⟨X, hPX, hAX, hXB⟩ := hG ⟨Y.map M.subtype, hAY', hYB'⟩
  have hXM : X ≤ M := hXB.le.trans (map_subtype_le B)
  refine ⟨X.subgroupOf M, hPM X hXM hPX, ?_, ?_⟩
  · rw [← map_subtype_lt_map_subtype, map_subgroupOf_eq_of_le hXM]
    exact hAX
  · rw [← map_subtype_lt_map_subtype, map_subgroupOf_eq_of_le hXM]
    exact hXB

end DenseSubgroups

/-! ### 2. Normal-Subgroup Density Witnesses (Mann, 1968) -/

section NormalDensity

/-- Every commutative group has dense normal subgroups. -/
theorem IsMulCommutative.hasDenseNormalSubgroups (G : Type*) [Group G] [IsMulCommutative G] :
    Group.HasDenseSubgroups (fun H : Subgroup G ↦ H.Normal) :=
  Group.hasDenseSubgroups_of_forall fun _ ↦ inferInstance

/-- The Hamiltonian quaternion group `QuaternionGroup 2` ($Q_8$) has dense normal subgroups
because every subgroup of $Q_8$ is normal. -/
theorem QuaternionGroup.hasDenseNormalSubgroups :
    Group.HasDenseSubgroups (fun H : Subgroup (QuaternionGroup 2) ↦ H.Normal) := by
  refine Group.hasDenseSubgroups_of_forall fun H ↦ ?_
  have hdvd : Nat.card H ∣ 8 := by
    have := H.card_subgroup_dvd_card
    rwa [QuaternionGroup.nat_card 2] at this
  obtain ⟨r, hr, hH⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card H ∣ 2 ^ 3 from hdvd)
  interval_cases r
  · have hbot : H = ⊥ := Subgroup.card_eq_one.mp (by simpa using hH)
    subst hbot
    infer_instance
  · have h2 : Nat.card H = 2 := by simpa using hH
    rw [(QuaternionGroup.natCard_subgroup_eq_two_iff (by decide : (2 : ℕ) ≠ 0)).mp h2]
    infer_instance
  · have h4 : Nat.card H = 4 := by simpa using hH
    have hidx : H.index = 2 := by
      have hmul := H.card_mul_index
      rw [h4, QuaternionGroup.nat_card 2] at hmul
      omega
    exact Subgroup.normal_of_index_eq_two hidx
  · have h8 : Nat.card H = 8 := by simpa using hH
    have htop : H = ⊤ := H.card_eq_iff_eq_top.mp (h8.trans (QuaternionGroup.nat_card 2).symm)
    subst htop
    infer_instance

private theorem le_center_of_normal_of_card_eq_two {G : Type*} [Group G]
    {X : Subgroup G} (hXnorm : X.Normal) (hXcard : Nat.card X = 2) :
    X ≤ Subgroup.center G := by
  obtain ⟨x₀, hx₀, hx₀_ne⟩ : ∃ x₀ ∈ X, x₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    have hXbot : X = ⊥ := eq_bot_iff.mpr fun y hy ↦ Subgroup.mem_bot.mpr (hall y hy)
    rw [hXbot, Subgroup.card_bot] at hXcard
    omega
  have hx₀_all : ∀ y ∈ X, y = 1 ∨ y = x₀ := by
    intro y hy
    by_cases hy1 : y = 1
    · exact Or.inl hy1
    · right
      by_contra hyx₀
      let f : Fin 3 → X := ![⟨1, X.one_mem⟩, ⟨x₀, hx₀⟩, ⟨y, hy⟩]
      have hf : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [f]
      have : Finite X := Nat.finite_of_card_ne_zero (by omega)
      have h3le : 3 ≤ Nat.card X := by
        simpa using Nat.card_le_card_of_injective f hf
      omega
  intro y hy
  rcases hx₀_all y hy with hy1 | hyx₀
  · rw [hy1]; exact one_mem _
  · rw [hyx₀, Subgroup.mem_center_iff]
    intro g
    have hconj_mem : g * x₀ * g⁻¹ ∈ X := hXnorm.conj_mem x₀ hx₀ g
    rcases hx₀_all (g * x₀ * g⁻¹) hconj_mem with h1 | hsame
    · exfalso
      have hx1 : x₀ = 1 := by
        calc x₀ = g⁻¹ * (g * x₀ * g⁻¹) * g := by group
          _ = g⁻¹ * 1 * g := by rw [h1]
          _ = 1 := by group
      exact hx₀_ne hx1
    · calc g * x₀ = (g * x₀ * g⁻¹) * g := by group
        _ = x₀ * g := by rw [hsame]

/-- The alternating group `alternatingGroup (Fin 4)` ($A_4$) does not have dense normal subgroups:
between `⊥` and the Klein four-subgroup `V₄` lies a subgroup of order $2$, whereas `A_4` has
trivial center and therefore no normal subgroup of order $2$. -/
theorem alternatingGroup.not_hasDenseNormalSubgroups_four :
    ¬ Group.HasDenseSubgroups (fun H : Subgroup (alternatingGroup (Fin 4)) ↦ H.Normal) := by
  intro hdense
  -- Step 1: Exhibit the strict chain `⊥ < ⟨s⟩ < V₄` in `A₄` with `|⟨s⟩| = 2` and `|V₄| = 4`.
  let s : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by simp [Equiv.Perm.mem_alternatingGroup]⟩
  let t : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by simp [Equiv.Perm.mem_alternatingGroup]⟩
  let Y : Subgroup (alternatingGroup (Fin 4)) := Subgroup.zpowers s
  let K : Subgroup (alternatingGroup (Fin 4)) := Subgroup.closure {s, t}
  have hs2 : s ^ 2 = 1 := by decide
  have hYcard : Nat.card Y = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_iff (by decide) |>.mpr
      ⟨hs2, fun m hm1 hm0 ↦ by interval_cases m; decide⟩
  have hbotY : (⊥ : Subgroup (alternatingGroup (Fin 4))) < Y := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    rw [hbot, Subgroup.card_bot] at hYcard
    omega
  have hs_pow_cases : ∀ k : ℤ, s ^ k = 1 ∨ s ^ k = s := by
    have hnat : ∀ n : ℕ, s ^ n = 1 ∨ s ^ n = s := fun n ↦ by
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · left; rw [hm, ← two_mul, pow_mul, hs2, one_pow]
      · right; rw [hm, pow_add, pow_mul, hs2, one_pow, one_mul, pow_one]
    intro k
    rcases Int.natAbs_eq k with hpos | hneg
    · rw [hpos, zpow_natCast]; exact hnat k.natAbs
    · rw [hneg, zpow_neg, zpow_natCast]
      rcases hnat k.natAbs with h1 | hs
      · left; rw [h1, inv_one]
      · right; rw [hs]; exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hs2)
  have ht_not_Y : t ∉ Y := by
    intro htY
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp htY
    rcases hs_pow_cases k with h1 | hs
    · rw [h1] at hk; exact absurd hk (by decide)
    · rw [hs] at hk; exact absurd hk (by decide)
  have hYK : Y < K := by
    refine lt_of_le_of_ne (Subgroup.zpowers_le.mpr ?_) fun heq ↦ ht_not_Y ?_
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · rw [heq]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hKcard : Nat.card K = (4 : ℕ) := by
    have hK_le : ∀ x ∈ K, x ∈ ({1, s, t, s * t} : Finset (alternatingGroup (Fin 4))) := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with rfl | rfl <;> decide
      | one => decide
      | mul x y _ _ ihx ihy =>
        fin_cases ihx <;> fin_cases ihy <;> decide
      | inv x _ ihx =>
        fin_cases ihx <;> decide
    have hle4 : Nat.card K ≤ (4 : ℕ) := by
      let f : K → ({1, s, t, s * t} : Finset (alternatingGroup (Fin 4))) :=
        fun x ↦ ⟨x.val, hK_le x.val x.property⟩
      have hf : Function.Injective f := fun x y h ↦ by
        simpa [f] using h
      calc Nat.card K ≤ Nat.card ({1, s, t, s * t} : Finset (alternatingGroup (Fin 4))) :=
            Nat.card_le_card_of_injective f hf
        _ = 4 := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide
    have h2_dvd : 2 ∣ Nat.card K := hYcard ▸ Subgroup.card_dvd_of_le hYK.le
    have hne2 : Nat.card K ≠ 2 := fun h2 ↦
      hYK.ne (Subgroup.eq_of_le_of_card_ge hYK.le (by rw [hYcard, h2]))
    have hpos : 0 < Nat.card K := Nat.card_pos
    omega
  -- Step 2: Density produces a normal subgroup `X` strictly between `⊥` and `V₄`, so `|X| = 2`.
  obtain ⟨X, hXnorm, hbotX, hXK⟩ :=
    (Group.hasDenseSubgroups_iff_forall_ioo_nonempty.mp hdense) ⟨Y, hbotY, hYK⟩
  have hXcard : Nat.card X = 2 := by
    have hdvd4 : Nat.card X ∣ (4 : ℕ) := by
      have hdvdK : Nat.card X ∣ Nat.card K := Subgroup.card_dvd_of_le hXK.le
      rwa [hKcard] at hdvdK
    have hgt1 : 1 < Nat.card X := by
      by_contra hle
      have h1 : Nat.card X = 1 := by
        have := Nat.card_pos (α := X)
        omega
      exact hbotX.ne' (Subgroup.card_eq_one.mp h1)
    have hlt4 : Nat.card X < 4 := by
      by_contra hge
      exact hXK.ne (Subgroup.eq_of_le_of_card_ge hXK.le (by rw [hKcard]; omega))
    obtain ⟨r, hr, hXr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card X ∣ 2 ^ 2 from hdvd4)
    interval_cases r <;> omega
  -- Step 3: Any normal subgroup of order `2` is central, contradicting `Z(A₄) = ⊥`.
  have hXcent : X ≤ Subgroup.center (alternatingGroup (Fin 4)) :=
    le_center_of_normal_of_card_eq_two hXnorm hXcard
  have hZbot : Subgroup.center (alternatingGroup (Fin 4)) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_center_iff] at hg
    rw [Subgroup.mem_bot]
    have hc1 := hg ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by simp [Equiv.Perm.mem_alternatingGroup]⟩
    have hc2 := hg ⟨Equiv.swap 0 2 * Equiv.swap 2 3, by simp [Equiv.Perm.mem_alternatingGroup]⟩
    revert g
    decide
  rw [hZbot, le_bot_iff] at hXcent
  exact hbotX.ne' hXcent

end NormalDensity

/-! ### 3. Burnside–Roquette Unique Prime-Order Subgroup Theorem (Suzuki, 1986) -/

section BurnsideRoquette

/-- **Burnside–Roquette unique prime-order subgroup theorem** (indexed by $k \ge 1$): a nontrivial
finite $p$-group $G$ possesses a unique subgroup of cardinality $p$ if and only if either $G$ is
cyclic or $p = 2$ and $G \simeq* \mathrm{QuaternionGroup}\ (2^k)$ for some $k \ge 1$. -/
theorem IsPGroup.existsUnique_natCard_subgroup_eq_prime_iff_quaternion_pow
    {G : Type*} [Group G] [Finite G] [Nontrivial G] {p : ℕ} [hp : Fact p.Prime]
    (hG : IsPGroup p G) :
    (∃! H : Subgroup G, Nat.card H = p) ↔
      IsCyclic G ∨ (p = 2 ∧ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃* QuaternionGroup (2 ^ k))) := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  refine ⟨fun huniq ↦ ?_, fun h ↦ ?_⟩
  · -- Step 1 (`→`): Uniqueness rules out `C_p × C_p` subgroups, then Burnside classifies `G`.
    have hno : ∀ H : Subgroup G,
        ¬ Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
      rintro H ⟨e⟩
      let f₁ : Multiplicative (ZMod p) →* G :=
        H.subtype.comp (e.symm.toMonoidHom.comp (MonoidHom.inl _ _))
      let f₂ : Multiplicative (ZMod p) →* G :=
        H.subtype.comp (e.symm.toMonoidHom.comp (MonoidHom.inr _ _))
      have hf₁_inj : Function.Injective f₁ :=
        H.subtype_injective.comp (e.symm.injective.comp (Prod.mk_left_injective 1))
      have hf₂_inj : Function.Injective f₂ :=
        H.subtype_injective.comp (e.symm.injective.comp (Prod.mk_right_injective 1))
      have hc₁ : Nat.card f₁.range = p := by
        rw [← Nat.card_congr (MonoidHom.ofInjective hf₁_inj).toEquiv,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      have hc₂ : Nat.card f₂.range = p := by
        rw [← Nat.card_congr (MonoidHom.ofInjective hf₂_inj).toEquiv,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      have hrange_eq : f₁.range = f₂.range := huniq.unique hc₁ hc₂
      have hmem : f₁ (Multiplicative.ofAdd 1) ∈ f₂.range :=
        hrange_eq ▸ ⟨Multiplicative.ofAdd 1, rfl⟩
      obtain ⟨b, hb⟩ := hmem
      have hpair : ((Multiplicative.ofAdd (1 : ZMod p), (1 : Multiplicative (ZMod p))) :
            Multiplicative (ZMod p) × Multiplicative (ZMod p)) = (1, b) :=
        e.symm.injective (H.subtype_injective hb.symm)
      have h10 : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective (congrArg Prod.fst hpair)
      have : Fact (1 < p) := ⟨hp.out.one_lt⟩
      exact one_ne_zero h10
    by_cases hp2 : p = 2
    · subst hp2
      rcases IsPGroup.isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq hG hno with
        hcyc | ⟨k, hk, he⟩
      · exact Or.inl hcyc
      · exact Or.inr ⟨rfl, k, hk, he⟩
    · exact Or.inl (IsPGroup.isCyclic_of_odd_of_no_elemAbelian_sq hp2 hG hno)
  · -- Step 2 (`←`): Cyclic `p`-groups and generalized quaternion `2`-groups have a unique order-`p`
    -- subgroup.
    rcases h with hcyc | ⟨rfl, k, hk, ⟨e⟩⟩
    · obtain ⟨r, hr⟩ := hG.exists_card_eq
      have hr_pos : 0 < r := by
        have hgt1 : 1 < Nat.card G := Finite.one_lt_card
        rw [hr] at hgt1
        by_contra hr0
        simp [Nat.eq_zero_of_not_pos hr0] at hgt1
      have hdvd : p ∣ Nat.card G := hr ▸ dvd_pow_self p hr_pos.ne'
      obtain ⟨H₀, hH₀⟩ := Sylow.exists_subgroup_card_pow_prime p (n := 1) (by simpa using hdvd)
      rw [pow_one] at hH₀
      exact ⟨H₀, hH₀, fun K hK ↦ IsCyclic.subgroup_eq_iff_card_eq.mpr (hK.trans hH₀.symm)⟩
    · have h2k_ne : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
      let L₀ : Subgroup (QuaternionGroup (2 ^ k)) :=
        Subgroup.zpowers (QuaternionGroup.a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)))
      refine ⟨L₀.comap (e : G →* QuaternionGroup (2 ^ k)), ?_, fun K hK ↦ ?_⟩
      · have hcardL₀ : Nat.card L₀ = 2 :=
          (QuaternionGroup.natCard_subgroup_eq_two_iff h2k_ne).mpr rfl
        have heq : L₀.comap (e : G →* QuaternionGroup (2 ^ k)) =
            L₀.map (e.symm : QuaternionGroup (2 ^ k) →* G) := by
          simpa using (map_equiv_eq_comap_symm e.symm L₀).symm
        dsimp only
        rw [heq, Nat.card_congr (e.symm.subgroupMap L₀).toEquiv.symm, hcardL₀]
      · have hcard_map : Nat.card (K.map (e : G →* QuaternionGroup (2 ^ k))) = 2 := by
          rw [Nat.card_congr (e.subgroupMap K).toEquiv.symm, hK]
        have hmap_eq : K.map (e : G →* QuaternionGroup (2 ^ k)) = L₀ :=
          (QuaternionGroup.natCard_subgroup_eq_two_iff h2k_ne).mp hcard_map
        have hcomap := congrArg (comap (e : G →* QuaternionGroup (2 ^ k))) hmap_eq
        rwa [comap_map_eq_self_of_injective (f := (e : G →* QuaternionGroup (2 ^ k)))
          e.injective K] at hcomap

/-- **Burnside–Roquette unique prime-order subgroup theorem** (indexed by group order $2^n$,
$n \ge 3$): a nontrivial finite $p$-group $G$ possesses a unique subgroup of cardinality $p$ if and
only if either $G$ is cyclic or $p = 2$ and $G \simeq* \mathrm{QuaternionGroup}\ (2^{n-2})$ for
some $n \ge 3$. -/
theorem IsPGroup.existsUnique_natCard_subgroup_eq_prime_iff
    {G : Type*} [Group G] [Finite G] [Nontrivial G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) :
    (∃! H : Subgroup G, Nat.card H = p) ↔
      IsCyclic G ∨
        (p = 2 ∧ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) := by
  rw [hG.existsUnique_natCard_subgroup_eq_prime_iff_quaternion_pow]
  refine or_congr_right (and_congr_right fun _ ↦ ⟨?_, ?_⟩)
  · rintro ⟨k, hk, he⟩
    exact ⟨k + 2, by omega, he⟩
  · rintro ⟨n, hn, he⟩
    exact ⟨n - 2, by omega, he⟩

/-- Positive witness for Burnside–Roquette: every nontrivial finite cyclic $p$-group has a unique
subgroup of cardinality $p$. -/
theorem IsCyclic.existsUnique_natCard_subgroup_eq_prime
    {G : Type*} [Group G] [Finite G] [Nontrivial G] [IsCyclic G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) :
    ∃! H : Subgroup G, Nat.card H = p :=
  hG.existsUnique_natCard_subgroup_eq_prime_iff.mpr (Or.inl ‹IsCyclic G›)

/-- Sharpness witness for Burnside–Roquette: for any prime $p$, the elementary abelian $p$-group
$C_p \times C_p$ does not have a unique subgroup of cardinality $p$. -/
theorem Subgroup.not_existsUnique_natCard_eq_prime_prod_zmod (p : ℕ) [hp : Fact p.Prime] :
    ¬ ∃! H : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p)), Nat.card H = p := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hpG : IsPGroup p (Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
    refine IsPGroup.of_card (n := 2) ?_
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, sq]
  intro huniq
  rcases hpG.existsUnique_natCard_subgroup_eq_prime_iff_quaternion_pow.mp huniq with
    hcyc | ⟨rfl, k, hk, ⟨e⟩⟩
  · obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hp_dvd : ∀ y : Multiplicative (ZMod p) × Multiplicative (ZMod p), y ^ p = 1 := fun y ↦ by
      ext <;> simp
    have hcard_le : Nat.card (Subgroup.zpowers x) ≤ p := by
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd hp.out.pos (orderOf_dvd_of_pow_eq_one (hp_dvd x))
    rw [hx, Subgroup.card_top, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod] at hcard_le
    have hp2 : 2 ≤ p := hp.out.two_le
    nlinarith
  · have hcomm : IsMulCommutative (QuaternionGroup (2 ^ k)) := by
      refine ⟨⟨fun x y ↦ ?_⟩⟩
      simpa [← map_mul] using congrArg e (mul_comm (e.symm x) (e.symm y))
    have h2k_eq_one : 2 ^ k = 1 := QuaternionGroup.commutative_iff.mp hcomm
    have h2k_ge : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (n := 2) (by decide) hk
    omega

end BurnsideRoquette

end
