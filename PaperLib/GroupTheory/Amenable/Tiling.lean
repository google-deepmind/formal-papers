module

public import PaperLib.GroupTheory.Amenable.Monotileable
public import Mathlib.GroupTheory.Solvable

import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Left Tiles, Two-Element Orbit Partitions, and Chou's Property (P)

This module develops **left tiles** (`Group.IsLeftTile`) and **Chou's tiling property /
Property (P)** (`Group.HasTilingProperty`), which asks that every finite subset of a group `G`
be contained in a finite left tile of `G`. Unlike Weiss's Følner monotileability
(`Group.IsMonotileable`, which requires Følner invariance and therefore fails for non-amenable
groups such as `FreeGroup (Fin 2)`), Chou's Property (P) holds for all residually finite groups
and all abelian and solvable groups, and is closed under extensions (further permanence for free
groups, free products, directed unions, and ascending HNN extensions lives in
`PaperLib.GroupTheory.Amenable.FreeTiling`).

We also formalize the two-element orbit tiling lemma (repairing Lemma 2.1 of arXiv:2401.09545 by
supplying the necessary `⟨g⟩`-freeness hypothesis on `B`, together with its right-multiplication
specialization on `G` and the counterexample on `ZMod 3` showing freeness cannot be dropped).

## Main declarations

* Left tiles & Property (P): `Group.IsLeftTile`, `Group.isLeftTile_def`, `Group.isLeftTile_iff`,
  `Group.IsLeftTile.nonempty`, `Group.isLeftTile_singleton`, `Group.isLeftTile_univ`,
  `Group.IsLeftTile.smul`, `Group.IsLeftTile.op_smul`, `Group.IsLeftTile.map`,
  `Group.isLeftTile_coe_iff_isMonotile_inv`, `Group.isLeftTile_of_subgroup`,
  `Group.isLeftTile_of_bijective_quotient_mk`, `Group.HasTilingProperty`,
  `Group.hasTilingProperty_def`, `Group.hasTilingProperty_iff`,
  `Group.hasTilingProperty_iff_isMonotile`, `Group.HasTilingProperty.congr`,
  `Group.hasTilingProperty_congr`.
* Orbit tiling & counterexample: `MulAction.exists_disjoint_pair_partition_of_zpow_free`,
  `Group.exists_disjoint_pair_partition_of_mul_subset`,
  `Group.not_exists_pair_partition_zmod_three`.
* Permanence: `Group.hasTilingProperty_of_finite`, `Group.hasTilingProperty_of_residuallyFinite`,
  `Group.hasTilingProperty_of_forall_finset_exists_subgroup`, `Group.hasTilingProperty_of_isCyclic`,
  `Group.hasTilingProperty_of_commGroup`, `Group.hasTilingProperty_of_normal_quotient`,
  `Group.hasTilingProperty_of_shortExact`, `Group.hasTilingProperty_prod`,
  `Group.hasTilingProperty_of_isSolvable`.
* Witnesses: `Group.hasTilingProperty_multiplicative_int`, `Group.not_isLeftTile_empty`,
  `Group.not_isLeftTile_of_card_two_zmod_three`, `Group.not_isLeftTile_fin_two_zmod_three`.
-/

@[expose] public section

open Finset Function
open scoped Pointwise commutatorElement

namespace Group

/-! ### 1. Left tiles -/

section IsLeftTile

variable {G : Type*} [Group G]

/-- A subset `T` of a group `G` is a **left tile** if there exists a subset `C ⊆ G` of left
centers such that every `g : G` admits a unique factorization `g = c * t` with `c ∈ C` and
`t ∈ T`. -/
def IsLeftTile (T : Set G) : Prop :=
  ∃ C : Set G, ∀ g : G, ∃! p : C × T, (p.1 : G) * (p.2 : G) = g

theorem isLeftTile_def (T : Set G) :
    IsLeftTile T ↔ ∃ C : Set G, ∀ g : G, ∃! p : C × T, (p.1 : G) * (p.2 : G) = g :=
  Iff.rfl

@[simp, grind =]
theorem isLeftTile_iff {T : Set G} :
    IsLeftTile T ↔
      ∃ C : Set G, (∀ g : G, ∃ c ∈ C, ∃ t ∈ T, c * t = g) ∧
        ∀ ⦃c₁ : G⦄, c₁ ∈ C → ∀ ⦃t₁ : G⦄, t₁ ∈ T →
          ∀ ⦃c₂ : G⦄, c₂ ∈ C → ∀ ⦃t₂ : G⦄, t₂ ∈ T →
            c₁ * t₁ = c₂ * t₂ → c₁ = c₂ ∧ t₁ = t₂ := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨C, hex, huniq⟩ ↦ ⟨C, fun g ↦ ?_⟩⟩
  · refine ⟨C, fun g ↦ ?_, fun c₁ hc₁ t₁ ht₁ c₂ hc₂ t₂ ht₂ heq ↦ ?_⟩
    · obtain ⟨⟨⟨c, hc⟩, ⟨t, ht⟩⟩, hct, -⟩ := hC g; exact ⟨c, hc, t, ht, hct⟩
    · have h := (hC (c₂ * t₂)).unique (y₁ := (⟨c₁, hc₁⟩, ⟨t₁, ht₁⟩))
        (y₂ := (⟨c₂, hc₂⟩, ⟨t₂, ht₂⟩)) heq rfl
      exact ⟨congrArg (·.1.val) h, congrArg (·.2.val) h⟩
  · obtain ⟨c, hc, t, ht, rfl⟩ := hex g
    refine ⟨(⟨c, hc⟩, ⟨t, ht⟩), rfl, fun ⟨⟨c', hc'⟩, ⟨t', ht'⟩⟩ h' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := huniq hc' ht' hc ht h'; rfl

/-- Every left tile of a group is nonempty. -/
theorem IsLeftTile.nonempty {T : Set G} (hT : IsLeftTile T) : T.Nonempty :=
  let ⟨_, hex, _⟩ := isLeftTile_iff.mp hT
  let ⟨_, _, t, ht, _⟩ := hex 1
  ⟨t, ht⟩

/-- Every singleton `{a}` in a group is a left tile (with center set `Set.univ`). -/
theorem isLeftTile_singleton (a : G) : IsLeftTile ({a} : Set G) := by
  rw [isLeftTile_iff]
  refine ⟨Set.univ, fun g ↦ ⟨g * a⁻¹, trivial, a, rfl, inv_mul_cancel_right g a⟩,
    fun c₁ _ t₁ ht₁ c₂ _ t₂ ht₂ heq ↦ ?_⟩
  rw [Set.mem_singleton_iff] at ht₁ ht₂; subst ht₁ ht₂
  exact ⟨mul_right_cancel heq, rfl⟩

/-- The whole group `Set.univ` is a left tile (with center set `{1}`). -/
theorem isLeftTile_univ : IsLeftTile (Set.univ : Set G) := by
  rw [isLeftTile_iff]
  refine ⟨{1}, fun g ↦ ⟨1, rfl, g, trivial, one_mul g⟩,
    fun c₁ hc₁ t₁ _ c₂ hc₂ t₂ _ heq ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hc₁ hc₂; subst hc₁ hc₂; simpa using heq

/-- Left translation preserves left tiles. -/
theorem IsLeftTile.smul {T : Set G} (hT : IsLeftTile T) (x : G) : IsLeftTile (x • T) := by
  obtain ⟨C, hex, huniq⟩ := isLeftTile_iff.mp hT
  rw [isLeftTile_iff]
  refine ⟨(· * x⁻¹) '' C, fun g ↦ ?_, ?_⟩
  · obtain ⟨c, hc, t, ht, hct⟩ := hex g
    exact ⟨c * x⁻¹, ⟨c, hc, rfl⟩, x * t, Set.smul_mem_smul_set ht,
      by rw [mul_assoc, inv_mul_cancel_left, hct]⟩
  · rintro c₁ ⟨d₁, hd₁, rfl⟩ t₁ ht₁ c₂ ⟨d₂, hd₂, rfl⟩ t₂ ht₂ heq
    obtain ⟨u₁, hu₁, rfl⟩ := Set.mem_smul_set.mp ht₁
    obtain ⟨u₂, hu₂, rfl⟩ := Set.mem_smul_set.mp ht₂
    obtain ⟨rfl, rfl⟩ := huniq hd₁ hu₁ hd₂ hu₂
      (by simpa only [smul_eq_mul, mul_assoc, inv_mul_cancel_left] using heq)
    exact ⟨rfl, rfl⟩

/-- Right translation preserves left tiles. -/
theorem IsLeftTile.op_smul {T : Set G} (hT : IsLeftTile T) (x : G) :
    IsLeftTile (MulOpposite.op x • T) := by
  obtain ⟨C, hex, huniq⟩ := isLeftTile_iff.mp hT
  rw [isLeftTile_iff]
  refine ⟨C, fun g ↦ ?_, ?_⟩
  · obtain ⟨c, hc, t, ht, hct⟩ := hex (g * x⁻¹)
    exact ⟨c, hc, t * x, Set.smul_mem_smul_set ht,
      by rw [← mul_assoc, hct, inv_mul_cancel_right]⟩
  · rintro c₁ hc₁ t₁ ht₁ c₂ hc₂ t₂ ht₂ heq
    obtain ⟨u₁, hu₁, rfl⟩ := Set.mem_smul_set.mp ht₁
    obtain ⟨u₂, hu₂, rfl⟩ := Set.mem_smul_set.mp ht₂
    have hmul : (c₁ * u₁) * x = (c₂ * u₂) * x := by
      simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_assoc] using heq
    obtain ⟨rfl, rfl⟩ := huniq hc₁ hu₁ hc₂ hu₂ (mul_right_cancel hmul)
    exact ⟨rfl, rfl⟩

/-- The image of a left tile under a group isomorphism is a left tile. -/
theorem IsLeftTile.map {H : Type*} [Group H] {T : Set G} (hT : IsLeftTile T) (e : G ≃* H) :
    IsLeftTile (e '' T) := by
  obtain ⟨C, hex, huniq⟩ := isLeftTile_iff.mp hT
  rw [isLeftTile_iff]
  refine ⟨e '' C, fun h ↦ ?_, ?_⟩
  · obtain ⟨c, hc, t, ht, hct⟩ := hex (e.symm h)
    exact ⟨e c, ⟨c, hc, rfl⟩, e t, ⟨t, ht, rfl⟩,
      by rw [← map_mul, hct, e.apply_symm_apply]⟩
  · rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨u₁, hu₁, rfl⟩
      _ ⟨d₂, hd₂, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
    obtain ⟨rfl, rfl⟩ :=
      huniq hd₁ hu₁ hd₂ hu₂ (e.injective (by simpa [map_mul] using heq))
    exact ⟨rfl, rfl⟩

/-- A finite subset `T` of `G` is a left tile if and only if `T⁻¹` is a right-translate monotile
(`Group.IsMonotile`). -/
theorem isLeftTile_coe_iff_isMonotile_inv [DecidableEq G] (T : Finset G) :
    IsLeftTile (T : Set G) ↔ IsMonotile T⁻¹ := by
  rw [isLeftTile_iff, isMonotile_iff]
  constructor
  · rintro ⟨C, hex, huniq⟩
    refine ⟨C⁻¹, fun g ↦ ?_, fun t₁ ht₁ c₁ hc₁ t₂ ht₂ c₂ hc₂ heq ↦ ?_⟩
    · obtain ⟨c, hc, t, ht, hct⟩ := hex g⁻¹
      exact ⟨t⁻¹, by simpa using ht, c⁻¹, by simpa using hc,
        by rw [← mul_inv_rev, hct, inv_inv]⟩
    · obtain ⟨hc, ht⟩ := huniq (c₁ := c₁⁻¹) (by simpa using hc₁) (t₁ := t₁⁻¹)
        (by simpa using ht₁) (c₂ := c₂⁻¹) (by simpa using hc₂) (t₂ := t₂⁻¹)
        (by simpa using ht₂) (by rw [← mul_inv_rev, ← mul_inv_rev, heq])
      exact ⟨inv_injective ht, inv_injective hc⟩
  · rintro ⟨C, hex, huniq⟩
    refine ⟨C⁻¹, fun g ↦ ?_, fun c₁ hc₁ t₁ ht₁ c₂ hc₂ t₂ ht₂ heq ↦ ?_⟩
    · obtain ⟨t, ht, c, hc, htc⟩ := hex g⁻¹
      exact ⟨c⁻¹, by simpa using hc, t⁻¹, by simpa using ht,
        by rw [← mul_inv_rev, htc, inv_inv]⟩
    · obtain ⟨ht, hc⟩ := huniq (t₁ := t₁⁻¹) (by simpa using ht₁) (c₁ := c₁⁻¹)
        (by simpa using hc₁) (t₂ := t₂⁻¹) (by simpa using ht₂) (c₂ := c₂⁻¹)
        (by simpa using hc₂) (by rw [← mul_inv_rev, ← mul_inv_rev, heq])
      exact ⟨inv_injective hc, inv_injective ht⟩

/-- Any left tile of a subgroup `H ≤ G` lifts to a left tile of `G`. -/
theorem isLeftTile_of_subgroup {H : Subgroup G} {T : Set H} (hT : IsLeftTile T) :
    IsLeftTile (Subtype.val '' T : Set G) := by
  obtain ⟨C_H, hex, huniq⟩ := isLeftTile_iff.mp hT
  obtain ⟨S, hS, -⟩ := H.exists_isComplement_left 1
  rw [isLeftTile_iff]
  refine ⟨{x | ∃ s ∈ S, ∃ c ∈ C_H, s * c.val = x}, fun g ↦ ?_, ?_⟩
  · obtain ⟨⟨⟨s, hs⟩, ⟨h, hh⟩⟩, rfl, -⟩ := hS.existsUnique g
    obtain ⟨c, hc, t, ht, hct⟩ := hex ⟨h, hh⟩
    exact ⟨s * c.val, ⟨s, hs, c, hc, rfl⟩, t.val, ⟨t, ht, rfl⟩,
      by rw [mul_assoc, ← H.coe_mul, hct]⟩
  · rintro c₁ ⟨s₁, hs₁, k₁, hk₁, rfl⟩ t₁ ⟨u₁, hu₁, rfl⟩
      c₂ ⟨s₂, hs₂, k₂, hk₂, rfl⟩ t₂ ⟨u₂, hu₂, rfl⟩ heq
    have hp := (hS.existsUnique (s₂ * (k₂ * u₂ : H).val)).unique
      (y₁ := (⟨s₁, hs₁⟩, k₁ * u₁)) (y₂ := (⟨s₂, hs₂⟩, k₂ * u₂))
      (by simpa only [Subgroup.coe_mul, mul_assoc] using heq) rfl
    have hs_eq : s₁ = s₂ := congrArg (·.1.val) hp
    obtain ⟨rfl, rfl⟩ := huniq hk₁ hu₁ hk₂ hu₂ (Subtype.ext (congrArg (·.2.val) hp))
    subst hs_eq; exact ⟨rfl, rfl⟩

/-- Any complete transversal `T : Set G` of a normal subgroup `N ◁ G` (meaning
`QuotientGroup.mk : T → G ⧸ N` is bijective) is a left tile with center set `(N : Set G)`. -/
theorem isLeftTile_of_bijective_quotient_mk {N : Subgroup G} [N.Normal] {T : Set G}
    (hT : Function.Bijective (fun a : T ↦ (a.val : G ⧸ N))) : IsLeftTile T := by
  rw [isLeftTile_iff]
  refine ⟨(N : Set G), fun g ↦ ?_, fun n₁ hn₁ t₁ ht₁ n₂ hn₂ t₂ ht₂ heq ↦ ?_⟩
  · obtain ⟨⟨t, ht⟩, hmk⟩ := hT.2 (g : G ⧸ N)
    have hmem : t⁻¹ * g ∈ N := QuotientGroup.leftRel_apply.mp (Quotient.exact hmk)
    exact ⟨g * t⁻¹, by simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem _ hmem t,
      t, ht, inv_mul_cancel_right g t⟩
  · have hmem : t₁ * t₂⁻¹ ∈ N := by
      have hsub : t₁ * t₂⁻¹ = n₁⁻¹ * n₂ := by
        rw [← inv_mul_cancel_left n₁ t₁, heq]; group
      exact hsub ▸ N.mul_mem (N.inv_mem hn₁) hn₂
    have hmem' : t₁⁻¹ * t₂ ∈ N := by
      have hc := (inferInstance : N.Normal).conj_mem (t₁ * t₂⁻¹) hmem t₁⁻¹
      rw [show t₁⁻¹ * (t₁ * t₂⁻¹) * t₁⁻¹⁻¹ = t₂⁻¹ * t₁ by group] at hc
      simpa using N.inv_mem hc
    have ht_eq : (⟨t₁, ht₁⟩ : T) = ⟨t₂, ht₂⟩ := hT.1 (QuotientGroup.eq.mpr hmem')
    cases ht_eq
    exact ⟨mul_right_cancel heq, rfl⟩

end IsLeftTile

/-! ### 2. Chou's tiling property / Property (P) -/

section HasTilingProperty

/-- A group `G` satisfies **Chou's tiling property** (**Property (P)**) if every finite subset
`F : Finset G` is contained in a finite left tile `T : Finset G`. -/
def HasTilingProperty (G : Type*) [Group G] : Prop :=
  ∀ F : Finset G, ∃ T : Finset G, F ⊆ T ∧ IsLeftTile (T : Set G)

theorem hasTilingProperty_def (G : Type*) [Group G] :
    HasTilingProperty G ↔
      ∀ F : Finset G, ∃ T : Finset G, F ⊆ T ∧ IsLeftTile (T : Set G) :=
  Iff.rfl

@[simp, grind =]
theorem hasTilingProperty_iff (G : Type*) [Group G] :
    HasTilingProperty G ↔
      ∀ F : Finset G, ∃ T : Finset G, F ⊆ T ∧
        ∃ C : Set G, (∀ g : G, ∃ c ∈ C, ∃ t ∈ (T : Set G), c * t = g) ∧
          ∀ ⦃c₁ : G⦄, c₁ ∈ C → ∀ ⦃t₁ : G⦄, t₁ ∈ (T : Set G) →
            ∀ ⦃c₂ : G⦄, c₂ ∈ C → ∀ ⦃t₂ : G⦄, t₂ ∈ (T : Set G) →
              c₁ * t₁ = c₂ * t₂ → c₁ = c₂ ∧ t₁ = t₂ := by
  simp only [hasTilingProperty_def, isLeftTile_iff]

/-- Chou's tiling property is equivalent to the right-translate monotile version (without Følner
invariance). -/
theorem hasTilingProperty_iff_isMonotile (G : Type*) [Group G] :
    HasTilingProperty G ↔ ∀ F : Finset G, ∃ T : Finset G, F ⊆ T ∧ IsMonotile T := by
  classical
  constructor
  · intro hG F
    obtain ⟨T, hFT, hTile⟩ := (hasTilingProperty_def G).mp hG F⁻¹
    refine ⟨T⁻¹, fun x hx ↦ mem_inv'.mpr (hFT (mem_inv'.mpr (by simpa using hx))),
      (isLeftTile_coe_iff_isMonotile_inv T).mp hTile⟩
  · intro hG F
    obtain ⟨T, hFT, hMono⟩ := hG F⁻¹
    refine ⟨T⁻¹, fun x hx ↦ mem_inv'.mpr (hFT (mem_inv'.mpr (by simpa using hx))), ?_⟩
    rw [isLeftTile_coe_iff_isMonotile_inv]; simpa using hMono

/-- Chou's tiling property transfers across group isomorphisms. -/
theorem HasTilingProperty.congr {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : HasTilingProperty G) : HasTilingProperty H := by
  classical
  intro F
  obtain ⟨T, hFT, hTile⟩ := (hasTilingProperty_def G).mp hG (F.image e.symm)
  refine ⟨T.image e, fun y hy ↦ mem_image.mpr ⟨e.symm y, hFT (mem_image_of_mem _ hy),
    e.apply_symm_apply y⟩, ?_⟩
  simpa [coe_image] using hTile.map e

/-- Chou's tiling property is invariant under group isomorphisms. -/
theorem hasTilingProperty_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasTilingProperty G ↔ HasTilingProperty H :=
  ⟨HasTilingProperty.congr e, HasTilingProperty.congr e.symm⟩

end HasTilingProperty

end Group

/-! ### 3. Two-element orbit tiling lemma and `ZMod 3` counterexample -/

section TwoElementOrbitTiling

namespace MulAction

private def zpowOrbitSetoid {G A : Type*} [Group G] [MulAction G A] (B : Set A) (g : G) :
    Setoid B where
  r x y := ∃ k : ℤ, g ^ k • x.val = y.val
  iseqv := ⟨fun _ ↦ ⟨0, by simp⟩,
    fun ⟨k, hk⟩ ↦ ⟨-k, by rw [← hk, zpow_neg, inv_smul_smul]⟩,
    fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦
      ⟨k₂ + k₁, by rw [zpow_add, mul_smul, hk₁, hk₂]⟩⟩

private lemma pair_partition_finite_order {G A : Type*} [Group G] [MulAction G A]
    {B : Set A} {g : G} (hB : ∀ b ∈ B, g • b ∈ B)
    (hfree : ∀ b ∈ B, ∀ k : ℤ, g ^ k • b = b → g ^ k = 1)
    (hpos : 0 < orderOf g) (heven : Even (orderOf g)) :
    ∃ C ⊆ B, B = (⋃ c ∈ C, ({c, g • c} : Set A)) ∧
      C.PairwiseDisjoint (fun c ↦ ({c, g • c} : Set A)) ∧ ∀ c ∈ C, g • c ≠ c := by
  classical
  obtain ⟨d, hd⟩ := heven
  have hd_eq : orderOf g = 2 * d := by omega
  have hd_pos : 0 < d := by omega
  let r := zpowOrbitSetoid B g
  let rep : Quotient r → B := Quotient.out
  let C : Set A := {a | ∃ (q : Quotient r) (m : ℕ), m < d ∧ a = g ^ (2 * m) • (rep q).val}
  have hpow_mem : ∀ b ∈ B, ∀ k : ℕ, g ^ k • b ∈ B := fun b hb k ↦ by
    induction k with
    | zero => simpa using hb
    | succ k ih => simpa [pow_succ', mul_smul] using hB _ ih
  have hC_sub : C ⊆ B := fun _ ⟨q, m, _, h⟩ ↦ h ▸ hpow_mem (rep q).val (rep q).property (2 * m)
  refine ⟨C, hC_sub, ?_, ?_, ?_⟩
  · ext a; constructor
    · intro ha
      let q : Quotient r := Quotient.mk r ⟨a, ha⟩
      obtain ⟨k, hk⟩ := Quotient.exact (Quotient.out_eq q)
      let rem : ℕ := (k % (orderOf g : ℤ)).toNat
      have hk_nat : g ^ rem • (rep q).val = a := by
        have h1 : g ^ (rem : ℤ) = g ^ k := by
          rw [Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity)), zpow_mod_orderOf]
        simpa [← h1] using hk
      have hrem_lt : rem < 2 * d := by
        rw [← hd_eq]
        exact (Int.toNat_lt (Int.emod_nonneg k (by positivity))).mpr
          (Int.emod_lt_of_pos k (by positivity))
      let m : ℕ := rem / 2
      refine Set.mem_iUnion₂.mpr
        ⟨g ^ (2 * m) • (rep q).val, ⟨q, m, Nat.div_lt_of_lt_mul hrem_lt, rfl⟩, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one rem with hpar | hpar
      · exact .inl (hk_nat.symm.trans (by rw [show rem = 2 * m by omega]))
      · exact .inr (by
          rw [Set.mem_singleton_iff, ← hk_nat, show rem = 2 * m + 1 by omega, pow_succ',
            mul_smul])
    · rintro ha; obtain ⟨c, hc, rfl | rfl⟩ := Set.mem_iUnion₂.mp ha
      exacts [hC_sub hc, hB c (hC_sub hc)]
  · intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Set.disjoint_iff_forall_ne]
    rintro x hx₁ y hx₂ rfl
    obtain ⟨q₁, m₁, hm₁, rfl⟩ := hc₁; obtain ⟨q₂, m₂, hm₂, rfl⟩ := hc₂
    have heq_step : ∃ (e₁ e₂ : ℕ), e₁ < 2 ∧ e₂ < 2 ∧
        g ^ (2 * m₁ + e₁) • (rep q₁).val = g ^ (2 * m₂ + e₂) • (rep q₂).val := by
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
      · exact ⟨0, 0, by omega, by omega, h⟩
      · exact ⟨0, 1, by omega, by omega, by simpa [pow_succ', mul_smul] using h⟩
      · exact ⟨1, 0, by omega, by omega, by simpa [pow_succ', mul_smul] using h⟩
      · exact ⟨1, 1, by omega, by omega, by simpa [pow_succ', mul_smul] using h⟩
    obtain ⟨e₁, e₂, he₁, he₂, hsmul⟩ := heq_step
    have hsmul' : g ^ ((2 * m₁ + e₁ : ℕ) : ℤ) • (rep q₁).val =
        g ^ ((2 * m₂ + e₂ : ℕ) : ℤ) • (rep q₂).val := by
      simpa only [zpow_natCast] using hsmul
    have hq_eq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound ⟨((2 * m₁ + e₁ : ℕ) : ℤ) - ((2 * m₂ + e₂ : ℕ) : ℤ),
        by rw [sub_eq_neg_add, zpow_add, mul_smul, zpow_neg, hsmul', inv_smul_smul]⟩
    subst hq_eq
    have hdiff1 :
        g ^ (((2 * m₁ + e₁ : ℕ) : ℤ) - ((2 * m₂ + e₂ : ℕ) : ℤ)) • (rep q₁).val =
          (rep q₁).val := by
      rw [sub_eq_neg_add, zpow_add, mul_smul, zpow_neg, hsmul', inv_smul_smul]
    have hdvd :
        (orderOf g : ℤ) ∣ ((2 * m₁ + e₁ : ℕ) : ℤ) - ((2 * m₂ + e₂ : ℕ) : ℤ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr (hfree (rep q₁).val (rep q₁).property _ hdiff1)
    rw [hd_eq] at hdvd
    obtain ⟨t, ht⟩ := hdvd; push_cast at ht
    have ht0 : t = 0 := by
      by_contra htne
      rcases Int.lt_or_gt_of_ne htne with hneg | hpos_t
      · have := mul_le_mul_of_nonneg_left (a := (2 * (d : ℤ)))
          (by omega : t ≤ -1) (by positivity)
        linarith
      · have := mul_le_mul_of_nonneg_left (a := (2 * (d : ℤ)))
          (by omega : 1 ≤ t) (by positivity)
        linarith
    have hm_eq : m₁ = m₂ := by rw [ht0, mul_zero] at ht; omega
    subst hm_eq; exact hne rfl
  · rintro c ⟨q, m, _, rfl⟩ heq
    have hg1 : g = 1 := by
      simpa using hfree (g ^ (2 * m) • (rep q).val) (hpow_mem (rep q).val (rep q).property
          (2 * m)) 1
        (by simpa using heq)
    rw [hg1, orderOf_one] at hd_eq; omega

private lemma pair_partition_infinite_order {G A : Type*} [Group G] [MulAction G A]
    {B : Set A} {g : G} (hB : ∀ b ∈ B, g • b ∈ B)
    (hfree : ∀ b ∈ B, ∀ k : ℤ, g ^ k • b = b → g ^ k = 1)
    (hord0 : orderOf g = 0) :
    ∃ C ⊆ B, B = (⋃ c ∈ C, ({c, g • c} : Set A)) ∧
      C.PairwiseDisjoint (fun c ↦ ({c, g • c} : Set A)) ∧ ∀ c ∈ C, g • c ≠ c := by
  classical
  let r := zpowOrbitSetoid B g
  let rep : Quotient r → B := Quotient.out
  have hpow_add_mem : ∀ b ∈ B, ∀ n : ℕ, g ^ (n : ℤ) • b ∈ B := fun b hb n ↦ by
    induction n with
    | zero => simpa using hb
    | succ n ih => rw [Nat.cast_succ, add_comm, zpow_add, zpow_one, mul_smul]; exact hB _ ih
  have hleast : ∀ q : Quotient r, (∃ k : ℤ, g ^ k • (rep q).val ∉ B) →
      ∃ k₀ : ℤ, ∀ k : ℤ, g ^ k • (rep q).val ∈ B ↔ k₀ ≤ k :=
    fun q ⟨k_bad, hk_bad⟩ ↦ by
      have hnot_le : ∀ j : ℤ, g ^ j • (rep q).val ∈ B → k_bad < j := fun j hj ↦ by
        by_contra hle; push Not at hle
        have hstep : g ^ (k_bad - j) • (g ^ j • (rep q).val) = g ^ k_bad • (rep q).val := by
          rw [← mul_smul, ← zpow_add, sub_add_cancel]
        rw [← hstep, show (k_bad - j : ℤ) = ((k_bad - j).toNat : ℤ) by omega] at hk_bad
        exact hk_bad (hpow_add_mem _ hj _)
      obtain ⟨k₀, hk₀_mem, hk₀_le⟩ :=
        Int.exists_least_of_bdd ⟨k_bad, fun j hj ↦ (hnot_le j hj).le⟩ ⟨0, by simp⟩
      refine ⟨k₀, fun k ↦ ⟨fun hk ↦ hk₀_le k hk, fun hk ↦ ?_⟩⟩
      have hstep : g ^ (k - k₀) • (g ^ k₀ • (rep q).val) = g ^ k • (rep q).val := by
        rw [← mul_smul, ← zpow_add, sub_add_cancel]
      rw [← hstep, show (k - k₀ : ℤ) = ((k - k₀).toNat : ℤ) by omega]
      exact hpow_add_mem _ hk₀_mem _
  let inClass (q : Quotient r) (a : A) : Prop :=
    (∀ h : ∃ k : ℤ, g ^ k • (rep q).val ∉ B,
      ∃ m : ℕ, a = g ^ ((hleast q h).choose + 2 * (m : ℤ)) • (rep q).val) ∧
    ((¬ ∃ k : ℤ, g ^ k • (rep q).val ∉ B) → ∃ m : ℤ, a = g ^ (2 * m) • (rep q).val)
  let C : Set A := {a | ∃ q : Quotient r, inClass q a}
  have hC_sub : C ⊆ B := by
    rintro a ⟨q, hqa⟩
    by_cases hbad : ∃ k : ℤ, g ^ k • (rep q).val ∉ B
    · obtain ⟨m, rfl⟩ := hqa.1 hbad; exact ((hleast q hbad).choose_spec _).mpr (by omega)
    · obtain ⟨m, rfl⟩ := hqa.2 hbad; push Not at hbad; exact hbad (2 * m)
  have hzpow_inj : ∀ q : Quotient r, ∀ k₁ k₂ : ℤ,
      g ^ k₁ • (rep q).val = g ^ k₂ • (rep q).val → k₁ = k₂ := fun q k₁ k₂ heq ↦ by
    have hdiff : g ^ (k₁ - k₂) • (rep q).val = (rep q).val := by
      rw [sub_eq_neg_add, zpow_add, mul_smul, zpow_neg, heq, inv_smul_smul]
    have hdvd : (orderOf g : ℤ) ∣ k₁ - k₂ :=
      orderOf_dvd_iff_zpow_eq_one.mpr (hfree (rep q).val (rep q).property _ hdiff)
    rw [hord0, Nat.cast_zero, zero_dvd_iff] at hdvd; omega
  refine ⟨C, hC_sub, ?_, ?_, ?_⟩
  · ext a; constructor
    · intro ha
      let q : Quotient r := Quotient.mk r ⟨a, ha⟩
      obtain ⟨k, hk⟩ := Quotient.exact (Quotient.out_eq q)
      have hk' : g ^ k • (rep q).val = a := hk
      by_cases hbad : ∃ k' : ℤ, g ^ k' • (rep q).val ∉ B
      · let k₀ := (hleast q hbad).choose
        have hk_ge : k₀ ≤ k := ((hleast q hbad).choose_spec k).mp (hk' ▸ ha)
        let d : ℕ := (k - k₀).toNat
        have hk_eq : k = k₀ + d := by omega
        rcases Nat.mod_two_eq_zero_or_one d with hpar | hpar
        · refine Set.mem_iUnion₂.mpr
            ⟨a, ⟨q, fun _ ↦ ⟨d / 2, ?_⟩, fun hn ↦ absurd hbad hn⟩, .inl rfl⟩
          rw [← hk', hk_eq]; congr 2; omega
        · refine Set.mem_iUnion₂.mpr ⟨g ^ (k₀ + 2 * ((d / 2 : ℕ) : ℤ)) • (rep q).val,
            ⟨q, fun _ ↦ ⟨d / 2, rfl⟩, fun hn ↦ absurd hbad hn⟩, Or.inr ?_⟩
          rw [Set.mem_singleton_iff, ← hk', hk_eq, ← mul_smul, ← zpow_one_add]
          congr 2; omega
      · obtain ⟨m, rfl | rfl⟩ : ∃ m : ℤ, k = 2 * m ∨ k = 2 * m + 1 :=
          ⟨k / 2, by omega⟩
        · exact Set.mem_iUnion₂.mpr
            ⟨a, ⟨q, fun h ↦ absurd h hbad, fun _ ↦ ⟨m, hk'.symm⟩⟩, .inl rfl⟩
        · refine Set.mem_iUnion₂.mpr ⟨g ^ (2 * m) • (rep q).val,
            ⟨q, fun h ↦ absurd h hbad, fun _ ↦ ⟨m, rfl⟩⟩, Or.inr ?_⟩
          rw [Set.mem_singleton_iff, ← hk', ← mul_smul, ← zpow_one_add,
            add_comm 1 (2 * m)]
    · rintro ha; obtain ⟨c, hc, rfl | rfl⟩ := Set.mem_iUnion₂.mp ha
      exacts [hC_sub hc, hB c (hC_sub hc)]
  · intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Set.disjoint_iff_forall_ne]
    rintro x hx₁ y hx₂ rfl
    obtain ⟨q₁, hqc₁⟩ := hc₁; obtain ⟨q₂, hqc₂⟩ := hc₂
    have hq_rel : ∀ q : Quotient r, ∀ c, inClass q c →
        ∃ k : ℤ, c = g ^ k • (rep q).val := fun q c hqc ↦ by
      by_cases hbad : ∃ k : ℤ, g ^ k • (rep q).val ∉ B
      · obtain ⟨m, rfl⟩ := hqc.1 hbad; exact ⟨_, rfl⟩
      · obtain ⟨m, rfl⟩ := hqc.2 hbad; exact ⟨_, rfl⟩
    obtain ⟨k₁, hk₁⟩ := hq_rel q₁ c₁ hqc₁
    obtain ⟨k₂, hk₂⟩ := hq_rel q₂ c₂ hqc₂
    rw [hk₁] at hx₁; rw [hk₂] at hx₂
    have hx_eq : ∃ (e₁ e₂ : ℤ), (e₁ = 0 ∨ e₁ = 1) ∧ (e₂ = 0 ∨ e₂ = 1) ∧
        g ^ (k₁ + e₁) • (rep q₁).val = g ^ (k₂ + e₂) • (rep q₂).val := by
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
      · exact ⟨0, 0, .inl rfl, .inl rfl, by simpa using h⟩
      · exact ⟨0, 1, .inl rfl, .inr rfl, by
          simpa [add_comm k₂ 1, zpow_add, zpow_one, mul_smul] using h⟩
      · exact ⟨1, 0, .inr rfl, .inl rfl, by
          simpa [add_comm k₁ 1, zpow_add, zpow_one, mul_smul] using h⟩
      · exact ⟨1, 1, .inr rfl, .inr rfl, by
          simpa [add_comm _ (1 : ℤ), zpow_add, zpow_one, mul_smul] using h⟩
    obtain ⟨e₁, e₂, he₁, he₂, hsmul⟩ := hx_eq
    have hq_eq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound ⟨(k₁ + e₁) - (k₂ + e₂),
        by rw [sub_eq_neg_add, zpow_add, mul_smul, zpow_neg, hsmul, inv_smul_smul]⟩
    subst hq_eq
    have hk_eq : k₁ + e₁ = k₂ + e₂ := hzpow_inj q₁ _ _ hsmul
    have hpar_eq : ∃ m : ℤ, k₁ - k₂ = 2 * m := by
      by_cases hbad : ∃ k : ℤ, g ^ k • (rep q₁).val ∉ B
      · obtain ⟨m₁, rfl⟩ := hqc₁.1 hbad; obtain ⟨m₂, rfl⟩ := hqc₂.1 hbad
        have := hzpow_inj q₁ _ _ hk₁; have := hzpow_inj q₁ _ _ hk₂
        exact ⟨(m₁ : ℤ) - m₂, by omega⟩
      · obtain ⟨m₁, rfl⟩ := hqc₁.2 hbad; obtain ⟨m₂, rfl⟩ := hqc₂.2 hbad
        have := hzpow_inj q₁ _ _ hk₁; have := hzpow_inj q₁ _ _ hk₂
        exact ⟨m₁ - m₂, by omega⟩
    obtain ⟨m, hm⟩ := hpar_eq
    have he_eq : e₁ = e₂ := by
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> omega
    exact hne (by rw [hk₁, hk₂, show k₁ = k₂ by omega])
  · intro c hc heq
    have hg1 : g = 1 := by simpa using hfree c (hC_sub hc) 1 (by simpa using heq)
    rw [hg1, orderOf_one] at hord0; omega

/-- **Repaired Two-Element Orbit Tiling Lemma**: if a group `G` acts on a set `A`, `B ⊆ A` is
closed under `g • ·`, `g` has even or infinite order (`Even (orderOf g) ∨ orderOf g = 0`), and
`⟨g⟩` acts freely on `B` (`∀ b ∈ B, ∀ k : ℤ, g ^ k • b = b → g ^ k = 1`), then `B`
admits a partition into pairwise disjoint two-element sets `{c, g • c}` with `c ∈ C ⊆ B` and
`g • c ≠ c`. -/
theorem exists_disjoint_pair_partition_of_zpow_free {G A : Type*} [Group G] [MulAction G A]
    {B : Set A} {g : G} (hB : ∀ b ∈ B, g • b ∈ B)
    (hg : Even (orderOf g) ∨ orderOf g = 0)
    (hfree : ∀ b ∈ B, ∀ k : ℤ, g ^ k • b = b → g ^ k = 1) :
    ∃ C ⊆ B, B = (⋃ c ∈ C, ({c, g • c} : Set A)) ∧
      C.PairwiseDisjoint (fun c ↦ ({c, g • c} : Set A)) ∧ ∀ c ∈ C, g • c ≠ c := by
  by_cases h0 : orderOf g = 0
  · exact pair_partition_infinite_order hB hfree h0
  · exact pair_partition_finite_order hB hfree (Nat.pos_of_ne_zero h0) (hg.resolve_right h0)

end MulAction

namespace Group

/-- Right-multiplication specialization of the two-element orbit tiling lemma: for any group `G`,
any `g ∈ G` of even or infinite order, and any subset `B ⊆ G` satisfying `B * g ⊆ B`, `B` is a
pairwise disjoint union of two-element sets `{c, c * g}` (`c ∈ C ⊆ B`, `c * g ≠ c`). -/
theorem exists_disjoint_pair_partition_of_mul_subset {G : Type*} [Group G]
    {B : Set G} {g : G} (hB : ∀ b ∈ B, b * g ∈ B) (hg : Even (orderOf g) ∨ orderOf g = 0) :
    ∃ C ⊆ B, B = (⋃ c ∈ C, ({c, c * g} : Set G)) ∧
      C.PairwiseDisjoint (fun c ↦ ({c, c * g} : Set G)) ∧ ∀ c ∈ C, c * g ≠ c := by
  have hord : orderOf (MulOpposite.op g) = orderOf g := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one, ← MulOpposite.op_pow, MulOpposite.op_eq_one_iff]
      exact pow_orderOf_eq_one g
    · rw [orderOf_dvd_iff_pow_eq_one]
      have h := pow_orderOf_eq_one (MulOpposite.op g)
      rwa [← MulOpposite.op_pow, MulOpposite.op_eq_one_iff] at h
  have hfree : ∀ b ∈ B, ∀ k : ℤ,
      (MulOpposite.op g) ^ k • b = b → (MulOpposite.op g) ^ k = 1 := fun b _ k hk ↦ by
    have h1 : b * g ^ k = b := by
      simpa [MulOpposite.op_zpow, MulOpposite.smul_eq_mul_unop] using hk
    have hgk : g ^ k = 1 := mul_left_cancel (a := b) (by simpa using h1)
    rw [← MulOpposite.op_zpow, hgk, MulOpposite.op_one]
  simpa [MulOpposite.smul_eq_mul_unop] using
    MulAction.exists_disjoint_pair_partition_of_zpow_free (G := Gᵐᵒᵖ) (A := G) (B := B)
      (g := MulOpposite.op g)
      (fun b hb ↦ by simpa [MulOpposite.smul_eq_mul_unop] using hB b hb) (hord ▸ hg) hfree

/-- Sharpness counterexample showing orbit freeness cannot be dropped from the two-element orbit
tiling lemma: `Multiplicative ℤ` acts on `ZMod 3` by
`g • x = x + (Multiplicative.toAdd g : ZMod 3)`, `g = Multiplicative.ofAdd 1` has `orderOf g = 0`,
and `Set.univ` is `g`-invariant, yet no `C ⊆ Set.univ` partitions `Set.univ` into pairwise
disjoint pairs `{c, g • c}`. -/
theorem not_exists_pair_partition_zmod_three :
    let _ : MulAction (Multiplicative ℤ) (ZMod 3) :=
      { smul := fun g x ↦ x + ((Multiplicative.toAdd g : ℤ) : ZMod 3)
        one_smul := fun x ↦ show x + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) :
          ZMod 3) = x by rw [toAdd_one, Int.cast_zero, add_zero]
        mul_smul := fun g₁ g₂ x ↦
          show x + ((Multiplicative.toAdd (g₁ * g₂) : ℤ) : ZMod 3) =
            x + ((Multiplicative.toAdd g₂ : ℤ) : ZMod 3) +
              ((Multiplicative.toAdd g₁ : ℤ) : ZMod 3) by rw [toAdd_mul, Int.cast_add]; ring }
    let g : Multiplicative ℤ := Multiplicative.ofAdd 1
    orderOf g = 0 ∧
      (∀ b ∈ (Set.univ : Set (ZMod 3)), g • b ∈ (Set.univ : Set (ZMod 3))) ∧
      ¬ ∃ C ⊆ (Set.univ : Set (ZMod 3)),
        (Set.univ : Set (ZMod 3)) = (⋃ c ∈ C, ({c, g • c} : Set (ZMod 3))) ∧
        C.PairwiseDisjoint (fun c ↦ ({c, g • c} : Set (ZMod 3))) := by
  classical
  let _ : MulAction (Multiplicative ℤ) (ZMod 3) :=
    { smul := fun g x ↦ x + ((Multiplicative.toAdd g : ℤ) : ZMod 3)
      one_smul := fun x ↦ show x + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) :
        ZMod 3) = x by rw [toAdd_one, Int.cast_zero, add_zero]
      mul_smul := fun g₁ g₂ x ↦
        show x + ((Multiplicative.toAdd (g₁ * g₂) : ℤ) : ZMod 3) =
          x + ((Multiplicative.toAdd g₂ : ℤ) : ZMod 3) +
            ((Multiplicative.toAdd g₁ : ℤ) : ZMod 3) by rw [toAdd_mul, Int.cast_add]; ring }
  let g : Multiplicative ℤ := Multiplicative.ofAdd 1
  refine ⟨?_, fun _ _ ↦ trivial, ?_⟩
  · rw [orderOf_eq_zero_iff']
    intro n hn hpow
    have h1 : (n : ℤ) = 0 := by simpa [g, toAdd_pow] using congrArg Multiplicative.toAdd hpow
    omega
  · rintro ⟨C, -, huniv, hdisj⟩
    let Cfin : Finset (ZMod 3) := C.toFinset
    have hsmul_ne : ∀ c : ZMod 3, g • c ≠ c := fun c hc ↦ by
      change c + (1 : ZMod 3) = c at hc; simp at hc
    have hcov : (Finset.univ : Finset (ZMod 3)) =
        Cfin.biUnion fun c ↦ ({c, g • c} : Finset (ZMod 3)) := by
      ext x
      simp only [mem_univ, mem_biUnion, mem_insert, mem_singleton, true_iff, Cfin, Set.mem_toFinset]
      simpa using (Set.ext_iff.mp huniv x).mp trivial
    have hdisj_fin : (Cfin : Set (ZMod 3)).PairwiseDisjoint
        fun c ↦ ({c, g • c} : Finset (ZMod 3)) := fun c₁ hc₁ c₂ hc₂ hne ↦ by
      change Disjoint ({c₁, g • c₁} : Finset (ZMod 3)) ({c₂, g • c₂} : Finset (ZMod 3))
      rw [Finset.disjoint_iff_ne]; intro x hx₁ y hx₂
      have hdis := hdisj (Set.mem_toFinset.mp hc₁) (Set.mem_toFinset.mp hc₂) hne
      rw [Function.onFun, Set.disjoint_iff_forall_ne] at hdis
      exact hdis (by simpa using hx₁) (by simpa using hx₂)
    have hcard3 : 3 = 2 * #Cfin := by
      calc 3 = Fintype.card (ZMod 3) := (ZMod.card 3).symm
        _ = #(Finset.univ : Finset (ZMod 3)) := card_univ.symm
        _ = #(Cfin.biUnion fun c ↦ ({c, g • c} : Finset (ZMod 3))) := by rw [hcov]
        _ = ∑ c ∈ Cfin, #({c, g • c} : Finset (ZMod 3)) := card_biUnion hdisj_fin
        _ = ∑ _ ∈ Cfin, 2 := sum_congr rfl fun c _ ↦ card_pair (hsmul_ne c).symm
        _ = 2 * #Cfin := by rw [sum_const, smul_eq_mul, mul_comm]
    omega

end Group

end TwoElementOrbitTiling

/-! ### 4. Chou's permanence theorems: finite, residually finite, local, abelian, solvable -/

namespace Group

section PermanenceBasic

/-- Every finite group has Chou's tiling property. -/
theorem hasTilingProperty_of_finite (G : Type*) [Group G] [Finite G] : HasTilingProperty G := by
  classical
  have := Fintype.ofFinite G
  intro F
  exact ⟨Finset.univ, subset_univ F, by simpa using isLeftTile_univ⟩

/-- Every residually finite group has Chou's tiling property. -/
theorem hasTilingProperty_of_residuallyFinite (G : Type*) [Group G] [ResiduallyFinite G] :
    HasTilingProperty G := by
  classical
  intro F
  let B' : Finset {b : G // b ≠ 1} := (F⁻¹ * F).subtype (· ≠ 1)
  choose H hH using fun x : {b : G // b ≠ 1} ↦ exists_finiteIndexNormalSubgroup_notMem x.val
      x.property
  let N : Subgroup G := ⨅ x ∈ B', (H x).toSubgroup
  have hN_norm : N.Normal :=
    Subgroup.normal_iInf_normal fun x ↦ Subgroup.normal_iInf_normal fun _ ↦ (H x).isNormal'
  have hN_fi : N.FiniteIndex :=
    Subgroup.finiteIndex_iInf' (fun x ↦ (H x).toSubgroup) fun x _ ↦ (H x).isFiniteIndex'
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (G ⧸ N)
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hπ_inj : Set.InjOn π (F : Set G) := fun x hx y hy hxy ↦ by
    by_contra hne
    have hmem : x⁻¹ * y ∈ N := QuotientGroup.eq.mp hxy
    rw [Subgroup.mem_iInf] at hmem
    have hsub := hmem ⟨x⁻¹ * y, fun h1 ↦ hne (inv_mul_eq_one.mp h1)⟩
    rw [Subgroup.mem_iInf] at hsub
    exact hH ⟨x⁻¹ * y, _⟩ (hsub (mem_subtype.mpr (mul_mem_mul (inv_mem_inv hx) hy)))
  let rem : Finset (G ⧸ N) := univ \ F.image π
  choose liftU hπ_lift using fun q : G ⧸ N ↦ QuotientGroup.mk_surjective q
  let T : Finset G := F ∪ rem.image liftU
  have hT_image : T.image π = univ := by
    ext q; simp only [T, image_union, mem_union, mem_univ, iff_true]
    by_cases hq : q ∈ F.image π
    · exact .inl hq
    · exact .inr (mem_image.mpr
        ⟨liftU q, mem_image.mpr ⟨q, mem_sdiff.mpr ⟨mem_univ q, hq⟩, rfl⟩, hπ_lift q⟩)
  have hdisj : Disjoint F (rem.image liftU) := disjoint_left.mpr fun x hxF hxR ↦ by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hxR
    exact (mem_sdiff.mp hq).2 ((hπ_lift q) ▸ mem_image_of_mem π hxF)
  have hcard_rem : #(rem.image liftU) = #rem :=
    card_image_of_injOn fun q₁ _ q₂ _ h ↦
      by simpa [hπ_lift] using congrArg (QuotientGroup.mk : G → G ⧸ N) h
  have hcard_T : #T = Fintype.card (G ⧸ N) := by
    rw [card_union_of_disjoint hdisj, hcard_rem, ← card_image_of_injOn hπ_inj, add_comm,
      show #rem = #(univ \ F.image π) from rfl,
      card_sdiff_add_card_eq_card (subset_univ (F.image π)), card_univ]
  have hT_bij : Function.Bijective (fun a : T ↦ ((a.val : G) : G ⧸ N)) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨fun q ↦
          let ⟨a, ha, h⟩ := mem_image.mp (hT_image ▸ mem_univ q)
          ⟨⟨a, ha⟩, h⟩,
        by rw [Fintype.card_coe, hcard_T]⟩
  exact ⟨T, subset_union_left, isLeftTile_of_bijective_quotient_mk hT_bij⟩

/-- Local subgroup criterion: if every finite subset `F ⊆ G` is contained in a subgroup `H ≤ G`
having Chou's tiling property, then `G` has Chou's tiling property. -/
theorem hasTilingProperty_of_forall_finset_exists_subgroup {G : Type*} [Group G]
    (h : ∀ F : Finset G, ∃ H : Subgroup G, (∀ x ∈ F, x ∈ H) ∧ HasTilingProperty H) :
    HasTilingProperty G := by
  classical
  intro F
  obtain ⟨H, hFH, hH⟩ := h F
  obtain ⟨T_H, hFT, hTile⟩ := (hasTilingProperty_def H).mp hH (F.subtype (· ∈ H))
  refine ⟨T_H.map ⟨Subtype.val, Subtype.val_injective⟩,
    fun x hx ↦ mem_map.mpr ⟨⟨x, hFH x hx⟩, hFT (mem_subtype.mpr hx), rfl⟩, ?_⟩
  simpa [coe_map] using isLeftTile_of_subgroup hTile

/-- Positive witness: `Multiplicative ℤ` has Chou's tiling property. -/
theorem hasTilingProperty_multiplicative_int : HasTilingProperty (Multiplicative ℤ) := by
  have : ResiduallyFinite (Multiplicative ℤ) := by
    refine residuallyFinite_of_forall_exists_finite_monoidHom.{0} fun g hg ↦ ?_
    let n : ℤ := Multiplicative.toAdd g
    have hn : n ≠ 0 := fun h ↦ hg (Multiplicative.toAdd.injective h)
    let M : ℕ := n.natAbs + 1
    have : NeZero M := ⟨Nat.succ_ne_zero _⟩
    refine ⟨Multiplicative (ZMod M), inferInstance, inferInstance,
      AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod M)), fun hcast ↦ ?_⟩
    have hle : M ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd n M).mp
        (Multiplicative.ofAdd.injective hcast)))
    omega
  exact hasTilingProperty_of_residuallyFinite (Multiplicative ℤ)

/-- Group extension permanence: if `N ◁ G`, `HasTilingProperty N`, and
`HasTilingProperty (G ⧸ N)`, then `HasTilingProperty G`. -/
theorem hasTilingProperty_of_normal_quotient {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hN : HasTilingProperty N) (hQ : HasTilingProperty (G ⧸ N)) : HasTilingProperty G := by
  classical
  intro F
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  obtain ⟨T_Q, hFT_Q, hTile_Q⟩ := (hasTilingProperty_def (G ⧸ N)).mp hQ (F.image π)
  obtain ⟨C_Q, hex_Q, huniq_Q⟩ := isLeftTile_iff.mp hTile_Q
  choose σ hσ using fun q : G ⧸ N ↦ QuotientGroup.mk_surjective q
  have hπσ : ∀ q : G ⧸ N, π (σ q) = q := hσ
  have hF_mem_N : ∀ x ∈ F, x * (σ (π x))⁻¹ ∈ N := fun x _ ↦ by
    rw [← QuotientGroup.eq_one_iff]
    change π (x * (σ (π x))⁻¹) = 1
    rw [map_mul, map_inv, hπσ (π x), mul_inv_cancel]
  let F_N : Finset N := F.attach.image fun x ↦ ⟨x.val * (σ (π x.val))⁻¹, hF_mem_N x.val x.property⟩
  obtain ⟨T_N, hFT_N, hTile_N⟩ := (hasTilingProperty_def N).mp hN F_N
  obtain ⟨C_N, hex_N, huniq_N⟩ := isLeftTile_iff.mp hTile_N
  let T : Finset G := (T_N ×ˢ T_Q).image fun p ↦ (p.1 : G) * σ p.2
  refine ⟨T, fun x hx ↦ mem_image.mpr ⟨(⟨x * (σ (π x))⁻¹, hF_mem_N x hx⟩, π x),
    mem_product.mpr ⟨hFT_N (mem_image.mpr ⟨⟨x, hx⟩, mem_attach F ⟨x, hx⟩, rfl⟩),
      hFT_Q (mem_image_of_mem π hx)⟩, by simp [inv_mul_cancel_right]⟩, ?_⟩
  rw [isLeftTile_iff]
  refine ⟨{z | ∃ q ∈ C_Q, ∃ c : N, c ∈ (C_N : Set N) ∧ σ q * c.val = z},
    fun g ↦ ?_, ?_⟩
  · obtain ⟨q_c, hq_c, q_T, hq_T, hq_eq⟩ := hex_Q (π g)
    have hmem_N : (σ q_c)⁻¹ * g * (σ q_T)⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff]
      change π ((σ q_c)⁻¹ * g * (σ q_T)⁻¹) = 1
      simp only [map_mul, map_inv, hπσ]; rw [← hq_eq, inv_mul_cancel_left, mul_inv_cancel]
    obtain ⟨c_N, hc_N, t_N, ht_N, hct_N⟩ :=
      hex_N ⟨(σ q_c)⁻¹ * g * (σ q_T)⁻¹, hmem_N⟩
    refine ⟨σ q_c * c_N.val, ⟨q_c, hq_c, c_N, hc_N, rfl⟩, t_N.val * σ q_T,
      mem_coe.mpr (mem_image.mpr ⟨(t_N, q_T), mem_product.mpr ⟨ht_N, hq_T⟩, rfl⟩), ?_⟩
    have hct_val : c_N.val * t_N.val = (σ q_c)⁻¹ * g * (σ q_T)⁻¹ := congrArg Subtype.val hct_N
    rw [mul_assoc, ← mul_assoc c_N.val, hct_val]; group
  · rintro _ ⟨q_c1, hqc1, c1, hc1, rfl⟩ t₁ ht1 _ ⟨q_c2, hqc2, c2, hc2, rfl⟩ t₂ ht2 heq
    obtain ⟨⟨t_N1, q_T1⟩, hmem1, rfl⟩ := mem_image.mp (mem_coe.mp ht1)
    obtain ⟨⟨t_N2, q_T2⟩, hmem2, rfl⟩ := mem_image.mp (mem_coe.mp ht2)
    obtain ⟨ht_N1, hq_T1⟩ := mem_product.mp hmem1
    obtain ⟨ht_N2, hq_T2⟩ := mem_product.mp hmem2
    have hpi : q_c1 * q_T1 = q_c2 * q_T2 := by
      have hc1_1 : π c1.val = 1 := (QuotientGroup.eq_one_iff _).mpr c1.property
      have hc2_1 : π c2.val = 1 := (QuotientGroup.eq_one_iff _).mpr c2.property
      have ht1_1 : π t_N1.val = 1 := (QuotientGroup.eq_one_iff _).mpr t_N1.property
      have ht2_1 : π t_N2.val = 1 := (QuotientGroup.eq_one_iff _).mpr t_N2.property
      simpa only [map_mul, hπσ, hc1_1, hc2_1, ht1_1, ht2_1, mul_one, one_mul]
        using congrArg π heq
    obtain ⟨rfl, rfl⟩ := huniq_Q hqc1 hq_T1 hqc2 hq_T2 hpi
    have hN_eq : c1 * t_N1 = c2 * t_N2 := Subtype.ext <| mul_left_cancel <| mul_right_cancel
      (by simpa only [mul_assoc] using heq :
        σ q_c1 * (c1.val * t_N1.val) * σ q_T1 = σ q_c1 * (c2.val * t_N2.val) * σ q_T1)
    obtain ⟨rfl, rfl⟩ := huniq_N hc1 ht_N1 hc2 ht_N2 hN_eq
    exact ⟨rfl, rfl⟩

/-- Short exact sequence permanence: if `f : G →* Q` is surjective and both `f.ker` and `Q` have
Chou's tiling property, then `G` has Chou's tiling property. -/
theorem hasTilingProperty_of_shortExact {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) (hker : HasTilingProperty f.ker) (hQ : HasTilingProperty Q) :
    HasTilingProperty G :=
  hasTilingProperty_of_normal_quotient hker
    ((hasTilingProperty_congr (QuotientGroup.quotientKerEquivOfSurjective f hf)).mpr hQ)

/-- Finite direct product permanence for Chou's tiling property. -/
theorem hasTilingProperty_prod {G H : Type*} [Group G] [Group H]
    (hG : HasTilingProperty G) (hH : HasTilingProperty H) : HasTilingProperty (G × H) := by
  have hker : HasTilingProperty (MonoidHom.fst G H).ker := by
    let e : H ≃* (MonoidHom.fst G H).ker :=
      { toFun := fun y ↦ ⟨(1, y), rfl⟩, invFun := fun z ↦ z.val.2,
        left_inv := fun _ ↦ rfl,
        right_inv := fun z ↦ Subtype.ext (Prod.ext z.property.symm rfl),
        map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (mul_one 1).symm rfl) }
    exact hH.congr e
  exact hasTilingProperty_of_shortExact (MonoidHom.fst G H) Prod.fst_surjective hker hG

/-- Every abelian group has Chou's tiling property. -/
theorem hasTilingProperty_of_commGroup (G : Type*) [CommGroup G] : HasTilingProperty G := by
  classical
  apply hasTilingProperty_of_forall_finset_exists_subgroup
  intro F
  let H : Subgroup G := Subgroup.closure (F : Set G)
  have hFG : Group.FG H := Subgroup.isMulFG_iff.mpr ⟨F, rfl⟩
  obtain ⟨ι, j, hι, hj_fin, p, hp, e, ⟨iso⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod H
  have : Fintype ι := hι; have : Fintype j := hj_fin
  have hfin_tile : ∀ n : ℕ, HasTilingProperty (Fin n → Multiplicative ℤ) := fun n ↦ by
    induction n with
    | zero => exact hasTilingProperty_of_finite _
    | succ n ih =>
      let eqv : (Fin (n + 1) → Multiplicative ℤ) ≃*
          Multiplicative ℤ × (Fin n → Multiplicative ℤ) :=
        { toFun := fun f ↦ (f 0, fun k ↦ f k.succ),
          invFun := fun p i ↦ Fin.cases p.1 p.2 i,
          left_inv := fun f ↦ funext (Fin.cases rfl fun _ ↦ rfl),
          right_inv := fun ⟨_, _⟩ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
      exact (hasTilingProperty_congr eqv.symm).mp
        (hasTilingProperty_prod hasTilingProperty_multiplicative_int ih)
  let eJ := Fintype.equivFin j
  let eqvJ : (Fin (Fintype.card j) → Multiplicative ℤ) ≃* (j → Multiplicative ℤ) :=
    { toFun := fun f x ↦ f (eJ x), invFun := fun f i ↦ f (eJ.symm i),
      left_inv := fun f ↦ funext fun i ↦ by simp,
      right_inv := fun f ↦ funext fun x ↦ by simp, map_mul' := fun _ _ ↦ rfl }
  have : ∀ i, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero _ (hp i).ne_zero⟩
  exact ⟨H, fun _ hx ↦ Subgroup.subset_closure hx, (hasTilingProperty_congr iso).mpr
    (hasTilingProperty_prod ((hfin_tile _).congr eqvJ) (hasTilingProperty_of_finite _))⟩

/-- Every cyclic group has Chou's tiling property. -/
theorem hasTilingProperty_of_isCyclic (G : Type*) [Group G] [IsCyclic G] : HasTilingProperty G :=
  let _ : CommGroup G := IsCyclic.commGroup
  hasTilingProperty_of_commGroup G

/-- Every solvable group has Chou's tiling property. -/
theorem hasTilingProperty_of_isSolvable (G : Type*) [Group G] [IsSolvable G] :
    HasTilingProperty G := by
  obtain ⟨n, hn⟩ := IsSolvable.solvable (G := G)
  have hstep : ∀ k ≤ n, HasTilingProperty (Subgroup.derivedSeries G (n - k)) := by
    intro k hk
    induction k with
    | zero => rw [Nat.sub_zero, hn]; exact hasTilingProperty_of_finite _
    | succ k ih =>
      have ih' := ih (Nat.le_of_succ_le hk)
      let A := Subgroup.derivedSeries G (n - (k + 1))
      let B := Subgroup.derivedSeries G (n - k)
      have hBA : B ≤ A := Subgroup.derivedSeries_antitone G (show n - (k + 1) ≤ n - k by omega)
      let B_in_A : Subgroup A := B.subgroupOf A
      have hB_norm : B_in_A.Normal := by
        have := Subgroup.derivedSeries_normal G (n - k); exact Subgroup.normal_subgroupOf
      have hQ_comm : ∀ x y : A ⧸ B_in_A, x * y = y * x := fun x y ↦ by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have hcomm : ⁅b.val⁻¹, a.val⁻¹⁆ ∈ B := by
          change ⁅b.val⁻¹, a.val⁻¹⁆ ∈ Subgroup.derivedSeries G (n - k)
          rw [show n - k = (n - (k + 1)) + 1 by omega, Subgroup.derivedSeries_succ]
          exact Subgroup.commutator_mem_commutator (A.inv_mem b.property) (A.inv_mem a.property)
        change (a * b)⁻¹ * (b * a) ∈ B_in_A
        simpa [B_in_A, Subgroup.mem_subgroupOf, commutatorElement_def, mul_assoc] using hcomm
      have hQ_tile : HasTilingProperty (A ⧸ B_in_A) :=
        let _ : CommGroup (A ⧸ B_in_A) :=
          { (inferInstance : Group (A ⧸ B_in_A)) with mul_comm := hQ_comm }
        hasTilingProperty_of_commGroup (A ⧸ B_in_A)
      exact hasTilingProperty_of_normal_quotient
        (ih'.congr (Subgroup.subgroupOfEquivOfLe hBA).symm) hQ_tile
  have h0 := hstep n le_rfl
  rw [Nat.sub_self, Subgroup.derivedSeries_zero] at h0
  exact h0.congr Subgroup.topEquiv

end PermanenceBasic

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Negative witness for left tiles: the empty set is never a left tile in any group. -/
theorem not_isLeftTile_empty {G : Type*} [Group G] : ¬ IsLeftTile (∅ : Set G) := fun h ↦
  let ⟨_, hx⟩ := h.nonempty
  Set.notMem_empty _ hx

/-- No two-element subset of `Multiplicative (ZMod 3)` is a left tile. -/
theorem not_isLeftTile_of_card_two_zmod_three {T : Set (Multiplicative (ZMod 3))}
    (hT : Nat.card T = 2) : ¬ IsLeftTile T := by
  rintro ⟨C, hC⟩
  let e : C × T ≃ Multiplicative (ZMod 3) :=
    Equiv.ofBijective (fun p ↦ (p.1 : Multiplicative (ZMod 3)) * p.2)
      ⟨fun _ _ h ↦ (hC _).unique h rfl, fun g ↦ let ⟨p, hp, _⟩ := hC g; ⟨p, hp⟩⟩
  have h1 := Nat.card_congr e
  rw [Nat.card_prod, hT, Nat.card_eq_fintype_card (α := Multiplicative (ZMod 3)),
    Fintype.card_multiplicative, ZMod.card 3] at h1
  omega

/-- Concrete `[Nontrivial]` negative witness for left tiles: `{1, ofAdd 1}` in
`Multiplicative (ZMod 3)` is not a left tile. -/
theorem not_isLeftTile_fin_two_zmod_three :
    ¬ IsLeftTile ({1, Multiplicative.ofAdd (1 : ZMod 3)} : Set (Multiplicative (ZMod 3))) := by
  let T : Set (Multiplicative (ZMod 3)) := {1, Multiplicative.ofAdd (1 : ZMod 3)}
  have hne : (Multiplicative.ofAdd (1 : ZMod 3)) ≠ 1 := fun h ↦
    absurd (Multiplicative.ofAdd.injective h : (1 : ZMod 3) = 0) (by decide)
  let b : Bool ≃ T :=
    { toFun := fun x ↦ bif x then ⟨1, .inl rfl⟩ else ⟨Multiplicative.ofAdd 1, .inr rfl⟩
      invFun := fun x ↦ decide (x.val = 1)
      left_inv := fun x ↦ by cases x <;> simp [hne]
      right_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hne] }
  exact not_isLeftTile_of_card_two_zmod_three (by rw [← Nat.card_congr b]; simp)

end Witnesses

end Group

end
