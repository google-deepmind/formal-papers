module

public import Mathlib.GroupTheory.ResiduallyFinite
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import TauCeti.GroupTheory.Amenable.FreeGroup
import TauCeti.GroupTheory.Amenable.Int

/-!
# Monotileable Groups and Weiss's Monotileability Theorem

This module develops monotiles and monotileability (`Group.IsMonotile`, `Group.IsMonotileable`) for
arbitrary groups and proves **Weiss's Monotileability Theorem**: every residually finite group
admitting Følner sets (equivalently, every residually finite discrete amenable group) admits a
Følner net consisting of complete finite-index normal subgroup transversals, and is therefore
monotileable.

The proof uses only standard Lean axioms via multi-scale greedy `δ`-disjoint quasitilings in a
finite quotient
`Γ ⧸ N` built from nested Følner sets separated by `Group.ResiduallyFinite`. When `[Infinite Γ]`
holds, we also establish the strict normal refinement (`N < M`) and arbitrarily large index
(`K ≤ N.index`) variants required to construct nontrivial finite-sheeted connected coverings with
arbitrarily small permutation cosystoles.

## Main declarations

* `Group.IsMonotile`, `Group.isMonotile_def`, `Group.isMonotile_iff`,
  `Group.IsMonotile.nonempty`, `Group.isMonotile_singleton`, `Group.isMonotile_univ`,
  `Group.IsMonotile.smul`, `Group.IsMonotile.op_smul`, `Group.IsMonotile.map`,
  `Group.isMonotile_of_bijective_quotient_mk`: right-translate monotiles, permanence under
  translations and isomorphisms, and monotileability of complete finite subgroup transversals.
* `Group.IsMonotileable`, `Group.isMonotileable_def`, `Group.isMonotileable_iff`,
  `Group.IsMonotileable.congr`, `Group.isMonotileable_congr`, `Group.isMonotileable_of_finite`,
  `Group.hasFoelnerSets_of_isMonotileable`, `Group.amenable_of_isMonotileable`: monotileable groups
  and the implications `IsMonotileable G → TauCeti.HasFoelnerSets G` and
  `IsMonotileable G → TauCeti.Amenable G`.
* `Group.exists_normal_finiteIndex_transversal_foelner`,
  `Group.exists_normal_finiteIndex_transversal_foelner_of_amenable`: Weiss's finite-quotient Følner
  transversal theorem refining any finite-index normal subgroup `M ◁ Γ`.
* `Group.exists_proper_normal_finiteIndex_transversal_foelner_of_infinite`,
  `Group.exists_proper_normal_finiteIndex_transversal_foelner_of_infinite_amenable`,
  `Group.exists_normal_finiteIndex_index_ge_transversal_foelner_of_infinite`: strict normal
  refinement `N < M` and arbitrarily large index `K ≤ N.index` when `[Infinite Γ]`.
* `Group.isMonotileable_of_resFinite_hasFoelnerSets`,
  `Group.isMonotileable_of_resFinite_amenable`: Weiss's monotileability theorem for residually
  finite amenable groups.
* `Group.isMonotileable_multiplicative_int`, `Group.not_isMonotileable_freeGroup`,
  `Group.not_isMonotileable_freeGroup_two`, `Group.exists_nontrivial_isMonotileable`,
  `Group.exists_nontrivial_not_isMonotileable`: `[Nontrivial]` positive and negative witnesses on
  `Multiplicative ℤ` and `FreeGroup (Fin 2)`.

## References

* Michael Chapman, Alexander Lubotzky, *Stability of Homomorphisms, Coverings and Cocycles II:
  Examples, Applications and Open problems*, arXiv:2311.06706 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Finset Function
open scoped Pointwise symmDiff

namespace Group

/-! ### 1. Monotiles and finite subgroup transversals -/

section Monotile

variable {G : Type*} [Group G]

/-- A finite subset `T` of a group `G` is a **monotile** (with respect to right translates) if
there exists a subset `C ⊆ G` of tile centers such that every `g : G` admits a unique factorization
`g = t * c` with `t ∈ T` and `c ∈ C`. -/
def IsMonotile (T : Finset G) : Prop :=
  ∃ C : Set G, ∀ g : G, ∃! p : T × C, (p.1 : G) * (p.2 : G) = g

theorem isMonotile_def (T : Finset G) :
    IsMonotile T ↔ ∃ C : Set G, ∀ g : G, ∃! p : T × C, (p.1 : G) * (p.2 : G) = g :=
  Iff.rfl

@[simp, grind =]
theorem isMonotile_iff {T : Finset G} :
    IsMonotile T ↔
      ∃ C : Set G, (∀ g : G, ∃ t ∈ T, ∃ c ∈ C, t * c = g) ∧
        ∀ ⦃t₁ : G⦄, t₁ ∈ T → ∀ ⦃c₁ : G⦄, c₁ ∈ C → ∀ ⦃t₂ : G⦄, t₂ ∈ T → ∀ ⦃c₂ : G⦄, c₂ ∈ C →
          t₁ * c₁ = t₂ * c₂ → t₁ = t₂ ∧ c₁ = c₂ := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun g ↦ ?_, fun t₁ ht₁ c₁ hc₁ t₂ ht₂ c₂ hc₂ heq ↦ ?_⟩,
    fun ⟨C, hex, huniq⟩ ↦ ⟨C, fun g ↦ ?_⟩⟩
  · obtain ⟨⟨⟨t, ht⟩, ⟨c, hc⟩⟩, htc, -⟩ := hC g
    exact ⟨t, ht, c, hc, htc⟩
  · have h := (hC (t₂ * c₂)).unique (y₁ := (⟨t₁, ht₁⟩, ⟨c₁, hc₁⟩))
      (y₂ := (⟨t₂, ht₂⟩, ⟨c₂, hc₂⟩)) heq rfl
    exact ⟨congrArg (·.1.val) h, congrArg (·.2.val) h⟩
  · obtain ⟨t, ht, c, hc, rfl⟩ := hex g
    refine ⟨(⟨t, ht⟩, ⟨c, hc⟩), rfl, fun ⟨⟨t', ht'⟩, ⟨c', hc'⟩⟩ h' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := huniq ht' hc' ht hc h'
    rfl

/-- Every monotile of a group is nonempty. -/
theorem IsMonotile.nonempty {T : Finset G} (hT : IsMonotile T) : T.Nonempty := by
  obtain ⟨C, hex, -⟩ := isMonotile_iff.mp hT
  obtain ⟨t, ht, -⟩ := hex 1
  exact ⟨t, ht⟩

/-- Every singleton `{a}` in a group is a monotile (with center set `Set.univ`). -/
theorem isMonotile_singleton (a : G) : IsMonotile ({a} : Finset G) := by
  rw [isMonotile_iff]
  refine ⟨Set.univ, fun g ↦ ⟨a, mem_singleton_self a, a⁻¹ * g, trivial, mul_inv_cancel_left a g⟩,
    fun t₁ ht₁ c₁ _ t₂ ht₂ c₂ _ heq ↦ ?_⟩
  rw [mem_singleton] at ht₁ ht₂; subst ht₁ ht₂
  exact ⟨rfl, mul_left_cancel heq⟩

/-- On a finite group, `Finset.univ` is a monotile (with center set `{1}`). -/
theorem isMonotile_univ [Fintype G] : IsMonotile (Finset.univ : Finset G) := by
  rw [isMonotile_iff]
  refine ⟨{1}, fun g ↦ ⟨g, mem_univ g, 1, rfl, mul_one g⟩, fun t₁ _ c₁ hc₁ t₂ _ c₂ hc₂ heq ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hc₁ hc₂; subst hc₁ hc₂
  simpa using heq

/-- Left translation preserves monotiles. -/
theorem IsMonotile.smul [DecidableEq G] {T : Finset G} (hT : IsMonotile T) (x : G) :
    IsMonotile (x • T) := by
  obtain ⟨C, hex, huniq⟩ := isMonotile_iff.mp hT
  rw [isMonotile_iff]
  refine ⟨C, fun g ↦ ?_, fun t₁ ht₁ c₁ hc₁ t₂ ht₂ c₂ hc₂ heq ↦ ?_⟩
  · obtain ⟨t, ht, c, hc, htc⟩ := hex (x⁻¹ * g)
    exact ⟨x * t, mem_smul_finset.mpr ⟨t, ht, rfl⟩, c, hc,
      by rw [mul_assoc, htc, mul_inv_cancel_left]⟩
  · obtain ⟨u₁, hu₁, rfl⟩ := mem_smul_finset.mp ht₁
    obtain ⟨u₂, hu₂, rfl⟩ := mem_smul_finset.mp ht₂
    obtain ⟨rfl, rfl⟩ := huniq hu₁ hc₁ hu₂ hc₂
      (mul_left_cancel (a := x) (by simpa only [smul_eq_mul, mul_assoc] using heq))
    exact ⟨rfl, rfl⟩

/-- Right translation preserves monotiles. -/
theorem IsMonotile.op_smul [DecidableEq G] {T : Finset G} (hT : IsMonotile T) (x : G) :
    IsMonotile (MulOpposite.op x • T) := by
  obtain ⟨C, hex, huniq⟩ := isMonotile_iff.mp hT
  rw [isMonotile_iff]
  refine ⟨(x⁻¹ * ·) '' C, fun g ↦ ?_, ?_⟩
  · obtain ⟨t, ht, c, hc, rfl⟩ := hex g
    exact ⟨t * x, mem_smul_finset.mpr ⟨t, ht, rfl⟩, x⁻¹ * c, ⟨c, hc, rfl⟩, by simp [mul_assoc]⟩
  · rintro t₁ ht₁ c₁ ⟨d₁, hd₁, rfl⟩ t₂ ht₂ c₂ ⟨d₂, hd₂, rfl⟩ heq
    obtain ⟨u₁, hu₁, rfl⟩ := mem_smul_finset.mp ht₁
    obtain ⟨u₂, hu₂, rfl⟩ := mem_smul_finset.mp ht₂
    obtain ⟨rfl, rfl⟩ := huniq hu₁ hd₁ hu₂ hd₂ (by
      simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_assoc,
        mul_inv_cancel_left] using heq)
    exact ⟨rfl, rfl⟩

/-- The image of a monotile under a group isomorphism is a monotile. -/
theorem IsMonotile.map {H : Type*} [Group H] {T : Finset G} (hT : IsMonotile T) (e : G ≃* H) :
    IsMonotile (T.map e.toEmbedding) := by
  obtain ⟨C, hex, huniq⟩ := isMonotile_iff.mp hT
  rw [isMonotile_iff]
  refine ⟨e '' C, fun h ↦ ?_, ?_⟩
  · obtain ⟨t, ht, c, hc, htc⟩ := hex (e.symm h)
    exact ⟨e t, mem_map.mpr ⟨t, ht, rfl⟩, e c, ⟨c, hc, rfl⟩,
      by rw [← map_mul, htc, e.apply_symm_apply]⟩
  · rintro t₁ ht₁ c₁ ⟨d₁, hd₁, rfl⟩ t₂ ht₂ c₂ ⟨d₂, hd₂, rfl⟩ heq
    obtain ⟨u₁, hu₁, rfl⟩ := mem_map.mp ht₁
    obtain ⟨u₂, hu₂, rfl⟩ := mem_map.mp ht₂
    obtain ⟨rfl, rfl⟩ := huniq hu₁ hd₁ hu₂ hd₂ (e.injective (by simpa [map_mul] using heq))
    exact ⟨rfl, rfl⟩

/-- Any complete finite transversal `A : Finset G` of a subgroup `N : Subgroup G` (meaning
`QuotientGroup.mk : A → G ⧸ N` is bijective) is a monotile with center set `(N : Set G)`. -/
theorem isMonotile_of_bijective_quotient_mk {N : Subgroup G} {A : Finset G}
    (hA : Function.Bijective (fun a : A ↦ (a.val : G ⧸ N))) : IsMonotile A := by
  rw [isMonotile_iff]
  refine ⟨(N : Set G), fun g ↦ ?_, fun a₁ ha₁ n₁ hn₁ a₂ ha₂ n₂ hn₂ heq ↦ ?_⟩
  · obtain ⟨⟨a, ha⟩, hmk⟩ := hA.2 (g : G ⧸ N)
    exact ⟨a, ha, a⁻¹ * g, QuotientGroup.leftRel_apply.mp (Quotient.exact hmk),
      mul_inv_cancel_left a g⟩
  · have hq : ((a₁ : G) : G ⧸ N) = (a₂ : G ⧸ N) := QuotientGroup.eq.mpr <| by
      have hsub : a₁⁻¹ * a₂ = n₁ * n₂⁻¹ := by
        calc a₁⁻¹ * a₂ = a₁⁻¹ * (a₂ * n₂) * n₂⁻¹ := by group
          _ = a₁⁻¹ * (a₁ * n₁) * n₂⁻¹ := by rw [heq]
          _ = n₁ * n₂⁻¹ := by group
      exact hsub ▸ N.mul_mem hn₁ (N.inv_mem hn₂)
    have ha_eq : (⟨a₁, ha₁⟩ : A) = ⟨a₂, ha₂⟩ := hA.1 hq
    cases ha_eq
    exact ⟨rfl, mul_left_cancel heq⟩

end Monotile

/-! ### 2. Monotileable groups and Følner sets -/

section Monotileable

/-- A group `G` is **monotileable** (Weiss 2001) if for every finite subset `K ⊆ G` and every
`ε > 0`, there exists a nonempty finite monotile `T ⊆ G` such that `|g • T ∆ T| < ε * |T|` for all
`g ∈ K`. -/
def IsMonotileable (G : Type*) [Group G] : Prop :=
  have := Classical.decEq G
  ∀ K : Finset G, ∀ ε : ℝ, 0 < ε →
    ∃ T : Finset G, T.Nonempty ∧ IsMonotile T ∧ ∀ g ∈ K, (#((g • T) ∆ T) : ℝ) < ε * #T

theorem isMonotileable_def (G : Type*) [Group G] :
    IsMonotileable G ↔
      have := Classical.decEq G
      ∀ K : Finset G, ∀ ε : ℝ, 0 < ε →
        ∃ T : Finset G, T.Nonempty ∧ IsMonotile T ∧ ∀ g ∈ K, (#((g • T) ∆ T) : ℝ) < ε * #T :=
  Iff.rfl

@[simp, grind =]
theorem isMonotileable_iff {G : Type*} [Group G] [DecidableEq G] :
    IsMonotileable G ↔
      ∀ K : Finset G, ∀ ε : ℝ, 0 < ε →
        ∃ T : Finset G, T.Nonempty ∧ IsMonotile T ∧ ∀ g ∈ K, (#((g • T) ∆ T) : ℝ) < ε * #T := by
  rw [isMonotileable_def]; congr!

/-- Monotileability transfers across group isomorphisms. -/
theorem IsMonotileable.congr {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : IsMonotileable G) : IsMonotileable H := by
  classical
  rw [isMonotileable_iff] at hG ⊢
  intro K ε hε
  obtain ⟨T, hTne, hTmono, hTK⟩ := hG (K.image e.symm) ε hε
  refine ⟨T.map e.toEmbedding, hTne.map, hTmono.map e, fun h hh ↦ ?_⟩
  have himg : T.map e.toEmbedding = T.image e := by ext y; rw [mem_map, mem_image]; rfl
  have heq : (h • T.image e) ∆ T.image e = ((e.symm h • T) ∆ T).image e := by
    rw [image_symmDiff _ _ e.injective, image_smul_distrib, e.apply_symm_apply]
  rw [himg, heq, card_image_of_injective _ e.injective, card_image_of_injective _ e.injective]
  exact hTK (e.symm h) (mem_image_of_mem _ hh)

/-- Monotileability is invariant under group isomorphisms. -/
theorem isMonotileable_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsMonotileable G ↔ IsMonotileable H :=
  ⟨IsMonotileable.congr e, IsMonotileable.congr e.symm⟩

/-- Every finite group is monotileable (witnessed by `Finset.univ`). -/
theorem isMonotileable_of_finite (G : Type*) [Group G] [Finite G] : IsMonotileable G := by
  classical
  have := Fintype.ofFinite G
  rw [isMonotileable_iff]
  refine fun _ ε hε ↦ ⟨Finset.univ, univ_nonempty, isMonotile_univ, fun g _ ↦ ?_⟩
  have hsmul : g • (Finset.univ : Finset G) = Finset.univ :=
    ext fun x ↦ ⟨fun _ ↦ mem_univ x, fun _ ↦ mem_smul_finset.mpr ⟨g⁻¹ * x, mem_univ _,
      mul_inv_cancel_left g x⟩⟩
  rw [hsmul, symmDiff_self, bot_eq_empty, card_empty, Nat.cast_zero]
  exact mul_pos hε (Nat.cast_pos.mpr Fintype.card_pos)

/-- Every monotileable group admits counting-measure Følner sets (`TauCeti.HasFoelnerSets G`). -/
theorem hasFoelnerSets_of_isMonotileable {G : Type*} [Group G] (hG : IsMonotileable G) :
    TauCeti.HasFoelnerSets G := by
  classical
  exact TauCeti.hasFoelnerSets_iff.mpr fun K ε hε ↦ by
    obtain ⟨T, hTne, -, hTK⟩ := isMonotileable_iff.mp hG K ε hε
    exact ⟨T, hTne, hTK⟩

/-- Every monotileable topological group is amenable (`TauCeti.Amenable G`). -/
theorem amenable_of_isMonotileable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsMonotileable G) : TauCeti.Amenable G :=
  .of_hasFoelnerSets (hasFoelnerSets_of_isMonotileable hG)

end Monotileable

/-! ### 3. Multi-scale greedy `δ`-disjoint quasitiling in a finite group -/

section GreedyQuasitiling

private lemma exists_greedy_step {G : Type*} [Group G] [Finite G] [DecidableEq G]
    {E : Finset G} (hE : E.Nonempty) {δ : ℝ} (hδ₁ : δ < 1) (W : Finset G) :
    ∃ (W' : Finset G) (m : ℕ) (c : Fin m → G) (D : Fin m → Finset G),
      W ⊆ W' ∧ (∀ i, D i ⊆ MulOpposite.op (c i) • E) ∧ (∀ i, ((1 - δ) * #E : ℝ) ≤ #(D i)) ∧
      (∀ i, Disjoint W (D i)) ∧ Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
      W' = W ∪ univ.biUnion D ∧ W' = W ∪ univ.biUnion (fun i ↦ MulOpposite.op (c i) • E) ∧
      (∀ g : G, δ * #E < (#((MulOpposite.op g • E) ∩ W') : ℝ)) := by
  have := Fintype.ofFinite G
  suffices ∀ (fuel : ℕ) (W₀ : Finset G), Fintype.card G - #W₀ ≤ fuel →
      ∃ (W' : Finset G) (m : ℕ) (c : Fin m → G) (D : Fin m → Finset G),
        W₀ ⊆ W' ∧ (∀ i, D i ⊆ MulOpposite.op (c i) • E) ∧ (∀ i, ((1 - δ) * #E : ℝ) ≤ #(D i)) ∧
        (∀ i, Disjoint W₀ (D i)) ∧ Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
        W' = W₀ ∪ univ.biUnion D ∧ W' = W₀ ∪ univ.biUnion (fun i ↦ MulOpposite.op (c i) • E) ∧
        (∀ g : G, δ * #E < (#((MulOpposite.op g • E) ∩ W') : ℝ)) from
    this (Fintype.card G - #W) W le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro W₀ hfuel
    have hcard_le : #W₀ ≤ Fintype.card G := card_le_univ W₀
    have hW_eq : W₀ = univ := eq_univ_of_card W₀ (by omega)
    by_cases htest : ∃ g : G, (#((MulOpposite.op g • E) ∩ W₀) : ℝ) ≤ δ * #E
    · obtain ⟨g, hg⟩ := htest
      rw [hW_eq, inter_univ, card_smul_finset] at hg
      have hEpos : (0 : ℝ) < #E := Nat.cast_pos.mpr hE.card_pos
      exact absurd hg (not_le.mpr (by nlinarith))
    · push Not at htest
      exact ⟨W₀, 0, Fin.elim0, Fin.elim0, Subset.rfl, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, by simp, htest⟩
  | succ fuel ih =>
    intro W₀ hfuel
    by_cases htest : ∃ g : G, (#((MulOpposite.op g • E) ∩ W₀) : ℝ) ≤ δ * #E
    · obtain ⟨g₀, hg₀⟩ := htest
      let T₀ : Finset G := MulOpposite.op g₀ • E
      let D₀ : Finset G := T₀ \ W₀
      have hD₀_card : ((1 - δ) * #E : ℝ) ≤ #D₀ := by
        have hsplit : #D₀ + #(T₀ ∩ W₀) = #E :=
          (card_sdiff_add_card_inter T₀ W₀).trans (card_smul_finset _ E)
        have hsplitR : (#D₀ : ℝ) + #(T₀ ∩ W₀) = #E := by exact_mod_cast hsplit
        linarith
      have hD₀_pos : 0 < #D₀ := by
        have hposR : (0 : ℝ) < #D₀ := by
          nlinarith [show (0 : ℝ) < #E from Nat.cast_pos.mpr hE.card_pos]
        exact_mod_cast hposR
      let W₁ : Finset G := W₀ ∪ D₀
      have hdisj₀ : Disjoint W₀ D₀ := disjoint_sdiff_self_right
      have hcard_W₁ : #W₁ = #W₀ + #D₀ := card_union_of_disjoint hdisj₀
      have hcard_le : #W₁ ≤ Fintype.card G := card_le_univ W₁
      obtain ⟨W', m, c, D, hW₁_sub, hD_sub, hD_card, hD_disj, hD_pair, hW'_D, hW'_T, hmax⟩ :=
        ih W₁ (by omega)
      refine ⟨W', m + 1, Fin.cons g₀ c, Fin.cons D₀ D,
        (subset_union_left (s₁ := W₀) (s₂ := D₀)).trans hW₁_sub, Fin.cases sdiff_subset hD_sub,
        Fin.cases hD₀_card hD_card,
        Fin.cases hdisj₀ fun i ↦ (hD_disj i).mono_left subset_union_left, ?_, ?_, ?_, hmax⟩
      · refine Fin.cases (Fin.cases (fun h ↦ absurd rfl h) fun j' _ ↦
          (hD_disj j').mono_left subset_union_right) fun i' ↦
          Fin.cases (fun _ ↦ ((hD_disj i').mono_left subset_union_right).symm)
            fun j' hij' ↦ hD_pair fun h ↦ hij' (congrArg Fin.succ h)
      · rw [hW'_D]; ext x
        simp only [W₁, mem_union, mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ,
          Fin.cons_zero, Fin.cons_succ]; tauto
      · rw [hW'_T, show W₁ = W₀ ∪ T₀ from union_sdiff_self_eq_union]; ext x
        simp only [T₀, mem_union, mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ,
          Fin.cons_zero, Fin.cons_succ]; tauto
    · push Not at htest
      exact ⟨W₀, 0, Fin.elim0, Fin.elim0, Subset.rfl, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, by simp, htest⟩

private lemma sum_card_op_smul_inter {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (E S : Finset G) :
    ∑ g : G, #((MulOpposite.op g • E) ∩ S) = #E * #S := by
  calc ∑ g : G, #((MulOpposite.op g • E) ∩ S)
      = ∑ g : G, ∑ s ∈ S, if s ∈ MulOpposite.op g • E then 1 else 0 :=
          sum_congr rfl fun g _ ↦ by rw [inter_comm, card_eq_sum_ones, ← sum_filter]; congr 1
    _ = ∑ s ∈ S, ∑ g : G, if s ∈ MulOpposite.op g • E then 1 else 0 := sum_comm
    _ = ∑ s ∈ S, #E := sum_congr rfl fun s _ ↦ by
          have hbij : (univ.filter fun g : G ↦ s ∈ MulOpposite.op g • E) =
              E.map ⟨fun e ↦ e⁻¹ * s, fun _ _ hab ↦ inv_injective (mul_right_cancel hab)⟩ := by
            ext g
            simp only [mem_filter, mem_univ, true_and, mem_smul_finset,
              MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mem_map]
            exact ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, h ▸ inv_mul_cancel_left e g⟩,
              fun ⟨e, he, h⟩ ↦ ⟨e, he, h ▸ mul_inv_cancel_left e s⟩⟩
          rw [← card_filter, hbij, card_map]
    _ = #E * #S := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma card_sdiff_le_of_greedy_step {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {E W W' : Finset G} (hE : E.Nonempty) {δ η : ℝ} (hδ₀ : 0 < δ) (hδ₈ : δ ≤ 1 / 8)
    {m : ℕ} {c : Fin m → G} {D : Fin m → Finset G}
    (hD_card : ∀ i, ((1 - δ) * #E : ℝ) ≤ #(D i)) (hD_disj : ∀ i, Disjoint W (D i))
    (hD_pair : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (hW'_D : W' = W ∪ univ.biUnion D)
    (hW'_T : W' = W ∪ univ.biUnion (fun i ↦ MulOpposite.op (c i) • E))
    (hmax : ∀ g : G, δ * #E < (#((MulOpposite.op g • E) ∩ W') : ℝ))
    (hbdy : (#((E⁻¹ * W) \ W) : ℝ) ≤ η * Fintype.card G) :
    (#(univ \ W') : ℝ) ≤ #(univ \ W) / (1 + 3 * δ / 4) + η * Fintype.card G := by
  let U : Finset G := univ \ W
  let U' : Finset G := univ \ W'
  let B : Finset G := (E⁻¹ * W) \ W
  have hW'_card : #W' = #W + ∑ i : Fin m, #(D i) := by
    rw [hW'_D, card_union_of_disjoint ((disjoint_biUnion_right W univ D).mpr fun i _ ↦ hD_disj i),
      card_biUnion fun _ _ _ _ hij ↦ hD_pair hij]
  have hU_split : #U = #U' + ∑ i : Fin m, #(D i) := by
    have h1 : #U + #W = Fintype.card G := card_sdiff_add_card_eq_card (subset_univ W)
    have h2 : #U' + #W' = Fintype.card G := card_sdiff_add_card_eq_card (subset_univ W')
    omega
  have hm_bound : (1 - δ) * ((m : ℝ) * #E) ≤ (#U : ℝ) - #U' := by
    have hsum : (m : ℝ) * ((1 - δ) * #E) ≤ ∑ i : Fin m, (#(D i) : ℝ) := by
      calc (m : ℝ) * ((1 - δ) * #E) = ∑ _ : Fin m, ((1 - δ) * #E : ℝ) := by simp
        _ ≤ ∑ i : Fin m, (#(D i) : ℝ) := sum_le_sum fun i _ ↦ hD_card i
    have hcast : (#U : ℝ) = #U' + ∑ i : Fin m, (#(D i) : ℝ) := by exact_mod_cast hU_split
    linarith
  let Z : Finset G := univ.biUnion (fun i ↦ MulOpposite.op (c i) • E)
  have hZ_card : #Z ≤ m * #E := by
    calc #Z ≤ ∑ i : Fin m, #(MulOpposite.op (c i) • E) := card_biUnion_le
      _ = ∑ _ : Fin m, #E := sum_congr rfl fun _ _ ↦ card_smul_finset _ _
      _ = m * #E := by simp
  have hsub_Z : ∀ g ∈ U' \ B, (MulOpposite.op g • E) ∩ W' ⊆ (MulOpposite.op g • E) ∩ Z := by
    intro g hg x hx
    rw [mem_sdiff] at hg; rw [mem_inter] at hx ⊢
    refine ⟨hx.1, (mem_union.mp (hW'_T ▸ hx.2)).resolve_left fun hxW ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := mem_smul_finset.mp hx.1
    exact hg.2 (mem_sdiff.mpr ⟨mem_mul.mpr ⟨e⁻¹, inv_mem_inv he, e * g, hxW,
      inv_mul_cancel_left e g⟩, fun hW ↦ (mem_sdiff.mp hg.1).2 (hW'_D ▸ mem_union_left _ hW)⟩)
  have hsum_lower : δ * #E * (#(U' \ B) : ℝ) ≤ (#E : ℝ) * (m * #E) := by
    have h1 : δ * #E * (#(U' \ B) : ℝ) ≤ ∑ g ∈ U' \ B, (#((MulOpposite.op g • E) ∩ W') : ℝ) := by
      calc δ * #E * (#(U' \ B) : ℝ)
          = ∑ _ ∈ U' \ B, (δ * #E) := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ g ∈ U' \ B, (#((MulOpposite.op g • E) ∩ W') : ℝ) := sum_le_sum fun g _ ↦ (hmax g).le
    have h2 : ∑ g ∈ U' \ B, #((MulOpposite.op g • E) ∩ W') ≤ #E * (m * #E) := by
      calc ∑ g ∈ U' \ B, #((MulOpposite.op g • E) ∩ W')
          ≤ ∑ g ∈ U' \ B, #((MulOpposite.op g • E) ∩ Z) :=
            sum_le_sum fun g hg ↦ card_le_card (hsub_Z g hg)
        _ ≤ ∑ g : G, #((MulOpposite.op g • E) ∩ Z) :=
            sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = #E * #Z := sum_card_op_smul_inter E Z
        _ ≤ #E * (m * #E) := Nat.mul_le_mul_left #E hZ_card
    exact h1.trans (by exact_mod_cast h2)
  have hEpos : (0 : ℝ) < #E := Nat.cast_pos.mpr hE.card_pos
  have hU'B_le : δ * (#(U' \ B) : ℝ) ≤ (m : ℝ) * #E := by nlinarith
  have hU'_le_U'B : (#U' : ℝ) - #B ≤ #(U' \ B) := by
    have hsdR : (#U' : ℝ) ≤ #(U' \ B) + #B := by exact_mod_cast card_le_card_sdiff_add_card
    linarith
  have h1mδ : 0 ≤ 1 - δ := by linarith
  have hstep_a : δ * (1 - δ) * ((#U' : ℝ) - #B) ≤ (1 - δ) * ((m : ℝ) * #E) := by
    calc δ * (1 - δ) * ((#U' : ℝ) - #B) = (1 - δ) * (δ * ((#U' : ℝ) - #B)) := by ring
      _ ≤ (1 - δ) * (δ * (#(U' \ B) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU'_le_U'B hδ₀.le) h1mδ
      _ ≤ (1 - δ) * ((m : ℝ) * #E) := mul_le_mul_of_nonneg_left hU'B_le h1mδ
  have hstep_b : δ * (1 - δ) * (#B : ℝ) ≤ δ * (1 - δ) * (η * Fintype.card G) :=
    mul_le_mul_of_nonneg_left hbdy (mul_nonneg hδ₀.le h1mδ)
  have hdenom_pos : 0 < 1 + 3 * δ / 4 := by linarith
  have hcoeff1 : (1 + 3 * δ / 4) * (#U' : ℝ) ≤ (1 + δ - δ ^ 2) * (#U' : ℝ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  have hcoeff2 : δ * (1 - δ) * (η * Fintype.card G) ≤ (1 + 3 * δ / 4) * (η * Fintype.card G) :=
    mul_le_mul_of_nonneg_right (by linarith [sq_nonneg δ]) (le_trans (Nat.cast_nonneg #B) hbdy)
  have hdiv : (#U' : ℝ) ≤ (#U + (1 + 3 * δ / 4) * (η * Fintype.card G)) / (1 + 3 * δ / 4) :=
    (le_div_iff₀ hdenom_pos).mpr (by linarith)
  exact hdiv.trans_eq (by rw [add_div, mul_div_cancel_left₀ _ hdenom_pos.ne'])

private lemma card_mul_sdiff_biUnion_le {G ι : Type*} [Group G] [DecidableEq G]
    (L : Finset G) (J : Finset ι) (T : ι → Finset G) (γ : ι → G) {θ : ℝ}
    (hT : ∀ j ∈ J, (#((L * T j) \ T j) : ℝ) ≤ θ * #(T j)) :
    (#((L * J.biUnion (fun j ↦ MulOpposite.op (γ j) • T j)) \
      J.biUnion (fun j ↦ MulOpposite.op (γ j) • T j)) : ℝ) ≤ θ * ∑ j ∈ J, (#(T j) : ℝ) := by
  have hsub : (L * J.biUnion (fun j ↦ MulOpposite.op (γ j) • T j)) \
      J.biUnion (fun j ↦ MulOpposite.op (γ j) • T j) ⊆
      J.biUnion (fun j ↦ MulOpposite.op (γ j) • ((L * T j) \ T j)) := fun x hx ↦ by
    rw [mem_sdiff, mem_mul] at hx; obtain ⟨⟨l, hl, y, hy, rfl⟩, hxnot⟩ := hx
    rw [mem_biUnion] at hy ⊢; obtain ⟨j, hj, hyj⟩ := hy
    obtain ⟨t, ht, rfl⟩ := mem_smul_finset.mp hyj
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ← mul_assoc] at hxnot ⊢
    exact ⟨j, hj, mem_smul_finset.mpr ⟨l * t, mem_sdiff.mpr ⟨mul_mem_mul hl ht,
      fun hlt ↦ hxnot (mem_biUnion.mpr ⟨j, hj, mem_smul_finset.mpr ⟨l * t, hlt, rfl⟩⟩)⟩, rfl⟩⟩
  calc (#((L * J.biUnion (fun j ↦ MulOpposite.op (γ j) • T j)) \
          J.biUnion (fun j ↦ MulOpposite.op (γ j) • T j)) : ℝ)
      ≤ #(J.biUnion (fun j ↦ MulOpposite.op (γ j) • ((L * T j) \ T j))) := by
          exact_mod_cast card_le_card hsub
    _ ≤ ∑ j ∈ J, (#(MulOpposite.op (γ j) • ((L * T j) \ T j)) : ℝ) := by
          exact_mod_cast card_biUnion_le
    _ = ∑ j ∈ J, (#((L * T j) \ T j) : ℝ) := sum_congr rfl fun _ _ ↦ by rw [card_smul_finset]
    _ ≤ ∑ j ∈ J, θ * (#(T j) : ℝ) := sum_le_sum hT
    _ = θ * ∑ j ∈ J, (#(T j) : ℝ) := (mul_sum J (fun j ↦ (#(T j) : ℝ)) θ).symm

private lemma exists_multiscale_quasitiling {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₈ : δ ≤ 1 / 8) :
    ∀ (k : ℕ) (E : Fin k → Finset G), (∀ i, (E i).Nonempty) →
      (∀ i j : Fin k, j < i → (#(((E j)⁻¹ * E i) \ E i) : ℝ) ≤ (δ ^ 2 / 2) * #(E i)) →
      ∃ (W : Finset G) (t_cnt : ℕ) (idx : Fin t_cnt → Fin k) (c : Fin t_cnt → G)
        (D : Fin t_cnt → Finset G),
        (∀ t, D t ⊆ MulOpposite.op (c t) • E (idx t)) ∧
        (∀ t, ((1 - δ) * #(E (idx t)) : ℝ) ≤ #(D t)) ∧
        Pairwise (fun t₁ t₂ ↦ Disjoint (D t₁) (D t₂)) ∧
        W = univ.biUnion D ∧ W = univ.biUnion (fun t ↦ MulOpposite.op (c t) • E (idx t)) ∧
        (#(univ \ W) : ℝ) ≤ (Fintype.card G : ℝ) / (1 + 3 * δ / 4) ^ k +
          (∑ s ∈ range k, 1 / (1 + 3 * δ / 4) ^ s) * (δ ^ 2 * Fintype.card G) := by
  intro k
  induction k with
  | zero =>
    exact fun _ _ _ ↦ ⟨∅, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0,
      fun t ↦ t.elim0, by simp, by simp, by simp⟩
  | succ k ih =>
    intro E hE_ne hE_inv
    obtain ⟨W₀, t₀, idx₀, c₀, D₀, hD₀_sub, hD₀_card, hD₀_pair, hW₀_D, hW₀_T, hU₀_le⟩ :=
      ih (fun j ↦ E j.succ) (fun j ↦ hE_ne j.succ)
        (fun i j hij ↦ hE_inv i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
    have hsum_E_le : ∑ t : Fin t₀, (#(E (idx₀ t).succ) : ℝ) ≤ 2 * Fintype.card G := by
      have hW₀_card : #W₀ = ∑ t : Fin t₀, #(D₀ t) := by
        rw [hW₀_D, card_biUnion fun _ _ _ _ hab ↦ hD₀_pair hab]
      have h1 : (1 - δ) * ∑ t : Fin t₀, (#(E (idx₀ t).succ) : ℝ) ≤ #W₀ := by
        rw [mul_sum, hW₀_card, Nat.cast_sum]; exact sum_le_sum fun t _ ↦ hD₀_card t
      have hW₀_le : (#W₀ : ℝ) ≤ Fintype.card G := by exact_mod_cast card_le_univ W₀
      have hsum_nn : 0 ≤ ∑ t : Fin t₀, (#(E (idx₀ t).succ) : ℝ) :=
        sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      nlinarith
    have hbdy_W₀ : (#(((E 0)⁻¹ * W₀) \ W₀) : ℝ) ≤ δ ^ 2 * Fintype.card G := by
      rw [hW₀_T]
      calc (#(((E 0)⁻¹ * univ.biUnion (fun t ↦ MulOpposite.op (c₀ t) • E (idx₀ t).succ)) \
              univ.biUnion (fun t ↦ MulOpposite.op (c₀ t) • E (idx₀ t).succ)) : ℝ)
          ≤ (δ ^ 2 / 2) * ∑ t : Fin t₀, (#(E (idx₀ t).succ) : ℝ) :=
            card_mul_sdiff_biUnion_le (E 0)⁻¹ univ (fun t ↦ E (idx₀ t).succ) c₀
              fun t _ ↦ hE_inv (idx₀ t).succ 0 (Fin.succ_pos _)
        _ ≤ (δ ^ 2 / 2) * (2 * Fintype.card G) :=
            mul_le_mul_of_nonneg_left hsum_E_le (by positivity)
        _ = δ ^ 2 * Fintype.card G := by ring
    obtain ⟨W', m, c₁, D₁, -, hD₁_sub, hD₁_card, hD₁_disj, hD₁_pair, hW'_D, hW'_T, hmax⟩ :=
      exists_greedy_step (hE_ne 0) (by linarith : δ < 1) W₀
    have hstep_le :=
      card_sdiff_le_of_greedy_step (hE_ne 0) hδ₀ hδ₈ hD₁_card hD₁_disj hD₁_pair hW'_D hW'_T
        hmax hbdy_W₀
    let e : Fin (t₀ + m) ≃ Fin t₀ ⊕ Fin m := finSumFinEquiv.symm
    let idx : Fin (t₀ + m) → Fin (k + 1) :=
      fun t ↦ Sum.elim (fun a ↦ (idx₀ a).succ) (fun _ ↦ 0) (e t)
    let c : Fin (t₀ + m) → G := fun t ↦ Sum.elim c₀ c₁ (e t)
    let D : Fin (t₀ + m) → Finset G := fun t ↦ Sum.elim D₀ D₁ (e t)
    refine ⟨W', t₀ + m, idx, c, D, fun t ↦ ?_, fun t ↦ ?_, fun t₁ t₂ hne ↦ ?_, ?_, ?_, ?_⟩
    · rcases h : e t with a | b <;> simp [idx, c, D, h, hD₀_sub, hD₁_sub]
    · rcases h : e t with a | b <;> simp [idx, D, h, hD₀_card, hD₁_card]
    · have he_ne : e t₁ ≠ e t₂ := e.injective.ne hne
      rcases h₁ : e t₁ with a₁ | b₁ <;> rcases h₂ : e t₂ with a₂ | b₂
      · rw [h₁, h₂] at he_ne
        simpa [D, h₁, h₂] using hD₀_pair fun ha ↦ he_ne (congrArg Sum.inl ha)
      · simp only [D, h₁, h₂, Sum.elim_inl, Sum.elim_inr]
        exact (hD₁_disj b₂).mono_left (hW₀_D ▸ subset_biUnion_of_mem D₀ (mem_univ a₁))
      · simp only [D, h₁, h₂, Sum.elim_inl, Sum.elim_inr]
        exact ((hD₁_disj b₁).mono_left (hW₀_D ▸ subset_biUnion_of_mem D₀ (mem_univ a₂))).symm
      · rw [h₁, h₂] at he_ne
        simpa [D, h₁, h₂] using hD₁_pair fun hb ↦ he_ne (congrArg Sum.inr hb)
    · rw [hW'_D, hW₀_D]; ext x; simp only [mem_union, mem_biUnion, mem_univ, true_and]
      exact ⟨fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ ⟨finSumFinEquiv (.inl a), by simp [D, e, ha]⟩)
        (fun ⟨b, hb⟩ ↦ ⟨finSumFinEquiv (.inr b), by simp [D, e, hb]⟩),
        fun ⟨t, ht⟩ ↦ by rcases h : e t with a | b
                         · exact .inl ⟨a, by simpa [D, h] using ht⟩
                         · exact .inr ⟨b, by simpa [D, h] using ht⟩⟩
    · rw [hW'_T, hW₀_T]; ext x; simp only [mem_union, mem_biUnion, mem_univ, true_and]
      exact ⟨fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ ⟨finSumFinEquiv (.inl a), by simp [idx, c, e, ha]⟩)
        (fun ⟨b, hb⟩ ↦ ⟨finSumFinEquiv (.inr b), by simp [idx, c, e, hb]⟩),
        fun ⟨t, ht⟩ ↦ by rcases h : e t with a | b
                         · exact .inl ⟨a, by simpa [idx, c, h] using ht⟩
                         · exact .inr ⟨b, by simpa [idx, c, h] using ht⟩⟩
    · have hdenom_pos : 0 < 1 + 3 * δ / 4 := by linarith
      calc (#(univ \ W') : ℝ)
          ≤ #(univ \ W₀) / (1 + 3 * δ / 4) + δ ^ 2 * Fintype.card G := hstep_le
        _ ≤ ((Fintype.card G : ℝ) / (1 + 3 * δ / 4) ^ k +
              (∑ s ∈ range k, 1 / (1 + 3 * δ / 4) ^ s) * (δ ^ 2 * Fintype.card G)) /
                (1 + 3 * δ / 4) + δ ^ 2 * Fintype.card G := by gcongr
        _ = (Fintype.card G : ℝ) / (1 + 3 * δ / 4) ^ (k + 1) +
              (1 + (∑ s ∈ range k, 1 / (1 + 3 * δ / 4) ^ s) / (1 + 3 * δ / 4)) *
                (δ ^ 2 * Fintype.card G) := by rw [add_div, div_div, ← pow_succ]; ring
        _ = (Fintype.card G : ℝ) / (1 + 3 * δ / 4) ^ (k + 1) +
              (∑ s ∈ range (k + 1), 1 / (1 + 3 * δ / 4) ^ s) * (δ ^ 2 * Fintype.card G) := by
              congr 2; rw [sum_range_succ', pow_zero, div_one, sum_div]
              have hsum_eq : ∑ x ∈ range k, 1 / (1 + 3 * δ / 4) ^ x / (1 + 3 * δ / 4) =
                  ∑ x ∈ range k, 1 / (1 + 3 * δ / 4) ^ (x + 1) :=
                sum_congr rfl fun x _ ↦ by rw [div_div, ← pow_succ]
              rw [hsum_eq, add_comm]

end GreedyQuasitiling

/-! ### 4. Residual finiteness separation and nested Følner preparation -/

section ResidualSeparation

private lemma exists_normal_finiteIndex_le_disjoint {Γ : Type*} [Group Γ] [ResiduallyFinite Γ]
    (M : Subgroup Γ) [M.Normal] [M.FiniteIndex] (B : Finset Γ) :
    ∃ N : Subgroup Γ, N.Normal ∧ N.FiniteIndex ∧ N ≤ M ∧ ∀ b ∈ B, b ≠ 1 → b ∉ N := by
  classical
  let B' : Finset {b : Γ // b ≠ 1} := B.subtype (· ≠ 1)
  choose H hH using fun x : {b : Γ // b ≠ 1} ↦
    exists_finiteIndexNormalSubgroup_notMem x.val x.property
  let N : Subgroup Γ := M ⊓ ⨅ x ∈ B', (H x).toSubgroup
  have hInf_norm : (⨅ x ∈ B', (H x).toSubgroup).Normal :=
    Subgroup.normal_iInf_normal fun x ↦ Subgroup.normal_iInf_normal fun _ ↦ (H x).isNormal'
  have hInf_fi : (⨅ x ∈ B', (H x).toSubgroup).FiniteIndex :=
    Subgroup.finiteIndex_iInf' (fun x ↦ (H x).toSubgroup) fun x _ ↦ (H x).isFiniteIndex'
  refine ⟨N, Subgroup.normal_inf_normal M _, inferInstance, inf_le_left, fun b hb hb1 hmem ↦ ?_⟩
  have hmem_inf := (Subgroup.mem_inf.mp hmem).2
  rw [Subgroup.mem_iInf] at hmem_inf
  have hsub := hmem_inf ⟨b, hb1⟩
  rw [Subgroup.mem_iInf] at hsub
  exact hH ⟨b, hb1⟩ (hsub (mem_subtype.mpr hb))

private lemma exists_nested_foelner_finsets {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (hF : TauCeti.HasFoelnerSets Γ) (S : Finset Γ) {η : ℝ} (hη : 0 < η) :
    ∀ r : ℕ, ∃ F : Fin r → Finset Γ, (∀ i, (F i).Nonempty) ∧
      (∀ i, (#(((S ∪ S⁻¹) * F i) \ F i) : ℝ) ≤ η * #(F i)) ∧
      (∀ i j : Fin r, j < i → (#(((F j)⁻¹ * F i) \ F i) : ℝ) ≤ η * #(F i)) := by
  intro r
  induction r with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ r ih =>
    obtain ⟨F₀, hF₀_ne, hF₀_S, hF₀_nest⟩ := ih
    let K : Finset Γ := (S ∪ S⁻¹) ∪ univ.biUnion fun j : Fin r ↦ (F₀ j)⁻¹
    obtain ⟨Fr, hFr_ne, hFr_K⟩ :=
      (TauCeti.hasFoelnerSets_iff.mp hF) K (η / (#K + 1)) (div_pos hη (by positivity))
    have hsub_bound : ∀ L : Finset Γ, L ⊆ K → (#((L * Fr) \ Fr) : ℝ) ≤ η * #Fr := by
      intro L hLK
      have hcov : (L * Fr) \ Fr ⊆ L.biUnion fun l ↦ (l • Fr) \ Fr := fun x hx ↦ by
        rw [mem_sdiff, mem_mul] at hx
        obtain ⟨⟨l, hl, f, hf, rfl⟩, hxnot⟩ := hx
        exact mem_biUnion.mpr ⟨l, hl, mem_sdiff.mpr ⟨mem_smul_finset.mpr ⟨f, hf, rfl⟩, hxnot⟩⟩
      have hcard_L : (#L : ℝ) ≤ #K := by exact_mod_cast card_le_card hLK
      calc (#((L * Fr) \ Fr) : ℝ)
          ≤ #(L.biUnion fun l ↦ (l • Fr) \ Fr) := by exact_mod_cast card_le_card hcov
        _ ≤ ∑ l ∈ L, (#((l • Fr) \ Fr) : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ l ∈ L, (#((l • Fr) ∆ Fr) : ℝ) := sum_le_sum fun l _ ↦ by
            have h2R : (#((l • Fr) ∆ Fr) : ℝ) = 2 * #((l • Fr) \ Fr) := by
              exact_mod_cast Finset.card_smul_finset_symmDiff l Fr
            linarith [show (0 : ℝ) ≤ #((l • Fr) \ Fr) from Nat.cast_nonneg _]
        _ ≤ ∑ _ ∈ L, (η / (#K + 1)) * (#Fr : ℝ) := sum_le_sum fun l hl ↦ (hFr_K l (hLK hl)).le
        _ = (#L : ℝ) * ((η / (#K + 1)) * #Fr) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (#K : ℝ) * ((η / (#K + 1)) * #Fr) :=
            mul_le_mul_of_nonneg_right hcard_L (by positivity)
        _ ≤ η * #Fr := by
            calc (#K : ℝ) * ((η / (#K + 1)) * #Fr)
                = ((#K : ℝ) / (#K + 1)) * (η * #Fr) := by ring
              _ ≤ 1 * (η * #Fr) := mul_le_mul_of_nonneg_right
                  ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
              _ = η * #Fr := one_mul _
    refine ⟨Fin.snoc F₀ Fr, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hFr_ne
      · intro j; simpa using hF₀_ne j
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hsub_bound (S ∪ S⁻¹) subset_union_left
      · intro j; simpa using hF₀_S j
    · intro i j hij
      refine Fin.lastCases ?_ ?_ i hij
      · intro hj_lt
        let j₀ : Fin r := ⟨j.val, hj_lt⟩
        have hj_eq : j = j₀.castSucc := rfl
        rw [hj_eq, Fin.snoc_last, Fin.snoc_castSucc]
        exact hsub_bound (F₀ j₀)⁻¹
          ((subset_biUnion_of_mem (fun t : Fin r ↦ (F₀ t)⁻¹) (mem_univ j₀)).trans
            subset_union_right)
      · intro i₀ hij'
        let j₀ : Fin r := ⟨j.val, lt_trans hij' i₀.isLt⟩
        have hj_eq : j = j₀.castSucc := rfl
        rw [hj_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hF₀_nest i₀ j₀ hij'

private lemma geom_remainder_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₈ : δ ≤ 1 / 8) {r : ℕ}
    (hpow_le : 1 / (1 + 3 * δ / 4) ^ r ≤ δ) (n : ℝ) (hn : 0 ≤ n) :
    n / (1 + 3 * δ / 4) ^ r + (∑ s ∈ range r, 1 / (1 + 3 * δ / 4) ^ s) * (δ ^ 2 * n) ≤
      3 * δ * n := by
  let α : ℝ := 1 / (1 + 3 * δ / 4)
  have hα_pos : 0 < α := by positivity
  have hsum_eq : ∑ s ∈ range r, 1 / (1 + 3 * δ / 4) ^ s = ∑ s ∈ range r, α ^ s :=
    sum_congr rfl fun s _ ↦ by simp [α, one_div, inv_pow]
  have hsum_le : ∑ s ∈ range r, α ^ s ≤ 1 / (1 - α) := by
    have hid : (1 - α) * ∑ s ∈ range r, α ^ s = 1 - α ^ r := by linarith [mul_geom_sum α r]
    rw [le_div_iff₀' (by dsimp [α]; rw [sub_pos, div_lt_one (by linarith)]; linarith), hid]
    linarith [pow_nonneg hα_pos.le r]
  have h1mα : 1 / (1 - α) = (4 + 3 * δ) / (3 * δ) := by
    have hsub : 1 - α = (3 * δ) / (4 + 3 * δ) := by dsimp [α]; field_simp; ring
    rw [hsub, one_div_div]
  have hfrac_le : (4 + 3 * δ) / (3 * δ) * δ ^ 2 ≤ 2 * δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 3 * δ)]; nlinarith
  have hfirst : n / (1 + 3 * δ / 4) ^ r ≤ δ * n := by
    calc n / (1 + 3 * δ / 4) ^ r = (1 / (1 + 3 * δ / 4) ^ r) * n := by ring
      _ ≤ δ * n := mul_le_mul_of_nonneg_right hpow_le hn
  have hsecond : (∑ s ∈ range r, 1 / (1 + 3 * δ / 4) ^ s) * (δ ^ 2 * n) ≤ 2 * δ * n := by
    calc (∑ s ∈ range r, 1 / (1 + 3 * δ / 4) ^ s) * (δ ^ 2 * n)
        = ((∑ s ∈ range r, α ^ s) * δ ^ 2) * n := by rw [hsum_eq]; ring
      _ ≤ ((1 / (1 - α)) * δ ^ 2) * n := by gcongr
      _ = ((4 + 3 * δ) / (3 * δ) * δ ^ 2) * n := by rw [h1mα]
      _ ≤ (2 * δ) * n := by gcongr
  linarith

end ResidualSeparation

/-! ### 5. Weiss's Monotileability Theorem and strict normal refinement -/

section WeissTheorem

/-- **Weiss's Finite-Quotient Følner Transversal Theorem**: for any residually finite group `Γ`
admitting Følner sets, any finite subset `S ⊆ Γ`, any `ε > 0`, and any finite-index normal subgroup
`M ◁ Γ`, there exist a finite-index normal subgroup `N ◁ Γ` with `N ≤ M` and a complete finite
transversal `A : Finset Γ` (bijecting onto `Γ ⧸ N` under `QuotientGroup.mk`) satisfying both
`|(S * A) \ A| < ε * |A|` and `∀ s ∈ S, |s • A ∆ A| < ε * |A|`. -/
theorem exists_normal_finiteIndex_transversal_foelner {Γ : Type*} [Group Γ]
    [ResiduallyFinite Γ] [DecidableEq Γ] (hF : TauCeti.HasFoelnerSets Γ)
    (S : Finset Γ) {ε : ℝ} (hε : 0 < ε) (M : Subgroup Γ) [M.Normal] [M.FiniteIndex] :
    ∃ (N : Subgroup Γ) (A : Finset Γ),
      N.Normal ∧ N.FiniteIndex ∧ N ≤ M ∧
      Function.Bijective (fun a : A ↦ ((a.val : Γ) : Γ ⧸ N)) ∧
      (#((S * A) \ A) : ℝ) < ε * #A ∧
      ∀ s ∈ S, (#((s • A) ∆ A) : ℝ) < ε * #A := by
  let δ : ℝ := min (ε / (16 * (#S + 1))) (1 / 8)
  have hδ₀ : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
  have hδ₈ : δ ≤ 1 / 8 := min_le_right _ _
  have hδ_ε : δ ≤ ε / (16 * (#S + 1)) := min_le_left _ _
  obtain ⟨r, hr_gt⟩ := pow_unbounded_of_one_lt δ⁻¹ (by linarith : 1 < 1 + 3 * δ / 4)
  have hpow_le : 1 / (1 + 3 * δ / 4) ^ r ≤ δ := by
    rw [one_div]
    exact (inv_le_comm₀ (pow_pos (by linarith) r) hδ₀).mpr hr_gt.le
  obtain ⟨F, hF_ne, hF_S, hF_nest⟩ :=
    exists_nested_foelner_finsets hF S (by positivity : 0 < δ ^ 2 / 2) r
  let U_big : Finset Γ := ({1} ∪ S ∪ S⁻¹) * univ.biUnion F
  obtain ⟨N, hN_norm, hN_fi, hN_le, hN_disj⟩ :=
    exists_normal_finiteIndex_le_disjoint M (U_big⁻¹ * U_big)
  have : N.Normal := hN_norm
  have : N.FiniteIndex := hN_fi
  have : Finite (Γ ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (Γ ⧸ N)
  classical
  let π : Γ →* Γ ⧸ N := QuotientGroup.mk' N
  have hπ_inj : Set.InjOn π (U_big : Set Γ) := fun x hx y hy hxy ↦ by
    by_contra hne
    exact hN_disj (x⁻¹ * y) (mul_mem_mul (inv_mem_inv hx) hy) (fun h1 ↦ hne (inv_mul_eq_one.mp h1))
      (QuotientGroup.eq.mp hxy)
  let E : Fin r → Finset (Γ ⧸ N) := fun i ↦ (F i).image π
  have hF_sub_U : ∀ i : Fin r, F i ⊆ U_big := fun i x hx ↦
    mem_mul.mpr ⟨1, by simp, x, mem_biUnion.mpr ⟨i, mem_univ i, hx⟩, one_mul x⟩
  have hE_card : ∀ i : Fin r, #(E i) = #(F i) := fun i ↦
    card_image_of_injOn (hπ_inj.mono (hF_sub_U i))
  have hE_nest : ∀ i j : Fin r, j < i →
      (#(((E j)⁻¹ * E i) \ E i) : ℝ) ≤ (δ ^ 2 / 2) * #(E i) := fun i j hij ↦ by
    have hsub_img : ((E j)⁻¹ * E i) \ E i ⊆ (((F j)⁻¹ * F i) \ F i).image π := fun q hq ↦ by
      rw [mem_sdiff, mem_mul] at hq
      obtain ⟨⟨u, hu, v, hv, rfl⟩, hqnot⟩ := hq
      obtain ⟨fj, hfj, hfj_eq⟩ := mem_image.mp (mem_inv'.mp hu)
      obtain ⟨fi, hfi, rfl⟩ := mem_image.mp hv
      have hu_eq : u = π fj⁻¹ := by rw [map_inv, hfj_eq, inv_inv]
      rw [hu_eq, ← map_mul] at hqnot ⊢
      exact mem_image.mpr ⟨fj⁻¹ * fi, mem_sdiff.mpr ⟨mul_mem_mul (inv_mem_inv hfj) hfi,
        fun hmem ↦ hqnot (mem_image.mpr ⟨fj⁻¹ * fi, hmem, rfl⟩)⟩, rfl⟩
    calc (#(((E j)⁻¹ * E i) \ E i) : ℝ)
        ≤ #((((F j)⁻¹ * F i) \ F i).image π) := by exact_mod_cast card_le_card hsub_img
      _ ≤ #(((F j)⁻¹ * F i) \ F i) := by exact_mod_cast card_image_le
      _ ≤ (δ ^ 2 / 2) * #(F i) := hF_nest i j hij
      _ = (δ ^ 2 / 2) * #(E i) := by rw [hE_card]
  obtain ⟨W, t_cnt, idx, c, D, hD_sub, hD_card, hD_pair, hW_D, -, hUW_le⟩ :=
    exists_multiscale_quasitiling hδ₀ hδ₈ r E (fun i ↦ (hF_ne i).image π) hE_nest
  have hU₀_le : (#(univ \ W) : ℝ) ≤ 3 * δ * Fintype.card (Γ ⧸ N) :=
    hUW_le.trans (geom_remainder_le hδ₀ hδ₈ hpow_le _ (Nat.cast_nonneg _))
  choose γ hγ using fun t : Fin t_cnt ↦ QuotientGroup.mk_surjective (c t)
  have hπ_γ : ∀ t, π (γ t) = c t := hγ
  let A_piece : Fin t_cnt → Finset Γ :=
    fun t ↦ (MulOpposite.op (γ t) • F (idx t)).filter fun x ↦ π x ∈ D t
  have hπ_inj_trans : ∀ t : Fin t_cnt,
      Set.InjOn π ((MulOpposite.op (γ t) • F (idx t) : Finset Γ) : Set Γ) := by
    intro t x hx y hy hxy
    obtain ⟨fx, hfx, rfl⟩ := mem_smul_finset.mp (mem_coe.mp hx)
    obtain ⟨fy, hfy, rfl⟩ := mem_smul_finset.mp (mem_coe.mp hy)
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, map_mul] at hxy ⊢
    rw [hπ_inj (hF_sub_U (idx t) hfx) (hF_sub_U (idx t) hfy) (mul_right_cancel hxy)]
  have hA_piece_image : ∀ t : Fin t_cnt, (A_piece t).image π = D t := fun t ↦ by
    ext q
    simp only [A_piece, mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨-, hq⟩, rfl⟩; exact hq
    · intro hq
      obtain ⟨e, he, rfl⟩ := mem_smul_finset.mp (hD_sub t hq)
      obtain ⟨f, hf, rfl⟩ := mem_image.mp he
      exact ⟨f * γ t, ⟨mem_smul_finset.mpr ⟨f, hf, rfl⟩,
        by simpa [MulOpposite.smul_eq_mul_unop, map_mul, hπ_γ t] using hq⟩,
        by simp [MulOpposite.smul_eq_mul_unop, map_mul, hπ_γ t]⟩
  let U₀ : Finset (Γ ⧸ N) := univ \ W
  choose liftU hliftU using fun q : Γ ⧸ N ↦ QuotientGroup.mk_surjective q
  have hπ_liftU : ∀ q, π (liftU q) = q := hliftU
  let A_rem : Finset Γ := U₀.image liftU
  have hA_rem_image : A_rem.image π = U₀ := by
    ext q; simp only [A_rem, mem_image]
    constructor
    · rintro ⟨x, ⟨q', hq', rfl⟩, rfl⟩; simpa [hπ_liftU] using hq'
    · intro hq; exact ⟨liftU q, ⟨q, hq, rfl⟩, hπ_liftU q⟩
  let A_main : Finset Γ := univ.biUnion A_piece
  let A : Finset Γ := A_main ∪ A_rem
  have hA_main_image : A_main.image π = W := by
    rw [hW_D]; ext q; simp only [A_main, mem_image, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨t, hx⟩, rfl⟩; exact ⟨t, hA_piece_image t ▸ mem_image_of_mem π hx⟩
    · rintro ⟨t, hq⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (hA_piece_image t ▸ hq)
      exact ⟨x, ⟨t, hx⟩, rfl⟩
  have hA_image_univ : A.image π = univ := by
    rw [image_union, hA_main_image, hA_rem_image]; ext q; simp [U₀]
  have hA_piece_card : ∀ t, #(A_piece t) = #(D t) := fun t ↦ by
    rw [← hA_piece_image t]
    exact (card_image_of_injOn ((hπ_inj_trans t).mono (coe_subset.mpr (filter_subset _ _)))).symm
  have hA_piece_pair : Pairwise (fun t₁ t₂ ↦ Disjoint (A_piece t₁) (A_piece t₂)) :=
    fun t₁ t₂ hne ↦ disjoint_left.mpr fun x hx₁ hx₂ ↦
      disjoint_left.mp (hD_pair hne) (mem_filter.mp hx₁).2 (mem_filter.mp hx₂).2
  have hdisj_main_rem : Disjoint A_main A_rem :=
    disjoint_left.mpr fun x hx₁ hx₂ ↦
      (mem_sdiff.mp (hA_rem_image ▸ mem_image_of_mem π hx₂)).2
        (hA_main_image ▸ mem_image_of_mem π hx₁)
  have hA_card : #A = Fintype.card (Γ ⧸ N) := by
    apply le_antisymm
    · have hmain_card : #A_main = #W := by
        rw [hW_D, card_biUnion fun _ _ _ _ hab ↦ hA_piece_pair hab,
          card_biUnion fun _ _ _ _ hab ↦ hD_pair hab]
        exact sum_congr rfl fun t _ ↦ hA_piece_card t
      calc #A = #A_main + #A_rem := card_union_of_disjoint hdisj_main_rem
        _ ≤ #W + #U₀ := Nat.add_le_add (le_of_eq hmain_card) card_image_le
        _ = Fintype.card (Γ ⧸ N) := add_comm #W #U₀ ▸ card_sdiff_add_card_eq_card (subset_univ W)
    · calc Fintype.card (Γ ⧸ N) = #(A.image π) := by rw [hA_image_univ, card_univ]
        _ ≤ #A := card_image_le
  have hA_bij : Function.Bijective (fun a : A ↦ ((a.val : Γ) : Γ ⧸ N)) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨fun q ↦ ?_, by rw [Fintype.card_coe, hA_card]⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (hA_image_univ ▸ mem_univ q)
    exact ⟨⟨a, ha⟩, rfl⟩
  have hsum_F_le : ∑ t : Fin t_cnt, (#(F (idx t)) : ℝ) ≤ 2 * #A := by
    have hmain_le : (#A_main : ℝ) ≤ #A := by exact_mod_cast card_le_card subset_union_left
    have hmain_eq : (#A_main : ℝ) = ∑ t : Fin t_cnt, (#(D t) : ℝ) := by
      have hc : #A_main = ∑ t : Fin t_cnt, #(D t) := by
        rw [card_biUnion fun _ _ _ _ hab ↦ hA_piece_pair hab]
        exact sum_congr rfl fun t _ ↦ hA_piece_card t
      exact_mod_cast hc
    have h1 : (1 - δ) * ∑ t : Fin t_cnt, (#(F (idx t)) : ℝ) ≤ #A_main := by
      rw [mul_sum, hmain_eq]
      exact sum_le_sum fun t _ ↦ by simpa [hE_card (idx t)] using hD_card t
    have hsum_nn : 0 ≤ ∑ t : Fin t_cnt, (#(F (idx t)) : ℝ) :=
      sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    nlinarith
  let S_sym : Finset Γ := S ∪ S⁻¹
  have hbdy_L : ∀ L : Finset Γ, L ⊆ S_sym →
      (#((L * A) \ A) : ℝ) ≤ (3 * (#L : ℝ) + 2 + δ) * δ * #A := by
    intro L hLS
    let T_lift : Fin t_cnt → Finset Γ := fun t ↦ MulOpposite.op (γ t) • F (idx t)
    have hcov_L : (L * A) \ A ⊆ (L * A_rem) ∪ univ.biUnion (fun t ↦
        (MulOpposite.op (γ t) • ((L * F (idx t)) \ F (idx t))) ∪ (T_lift t \ A_piece t)) := by
      intro y hy
      rw [mem_sdiff, mem_mul] at hy; obtain ⟨⟨l, hl, a, ha, rfl⟩, hynot⟩ := hy
      rcases mem_union.mp ha with ha_main | ha_rem
      · apply mem_union_right
        obtain ⟨t, -, hat⟩ := mem_biUnion.mp ha_main
        refine mem_biUnion.mpr ⟨t, mem_univ t, ?_⟩
        obtain ⟨f, hf, rfl⟩ := mem_smul_finset.mp (filter_subset _ _ hat)
        by_cases hlf : l * f ∈ F (idx t)
        · apply mem_union_right
          refine mem_sdiff.mpr ⟨?_, fun hp ↦
            hynot (subset_union_left (mem_biUnion.mpr ⟨t, mem_univ t, hp⟩))⟩
          rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ← mul_assoc]
          exact mem_smul_finset.mpr ⟨l * f, hlf, rfl⟩
        · apply mem_union_left
          rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ← mul_assoc]
          exact mem_smul_finset.mpr ⟨l * f, mem_sdiff.mpr ⟨mul_mem_mul hl hf, hlf⟩, rfl⟩
      · exact mem_union_left _ (mul_mem_mul hl ha_rem)
    have hrem_bound : (#(L * A_rem) : ℝ) ≤ (#L : ℝ) * (3 * δ * #A) := by
      have h1 : (#(L * A_rem) : ℝ) ≤ (#L : ℝ) * #A_rem := by exact_mod_cast card_mul_le
      have h2 : (#A_rem : ℝ) ≤ 3 * δ * #A := by
        calc (#A_rem : ℝ) ≤ #(univ \ W) := by exact_mod_cast (card_image_le : #A_rem ≤ #U₀)
          _ ≤ 3 * δ * Fintype.card (Γ ⧸ N) := hU₀_le
          _ = 3 * δ * #A := by rw [hA_card]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have hpiece_bound : ∀ t : Fin t_cnt,
        (#((MulOpposite.op (γ t) • ((L * F (idx t)) \ F (idx t))) ∪
            (T_lift t \ A_piece t)) : ℝ) ≤ (δ ^ 2 / 2 + δ) * #(F (idx t)) := fun t ↦ by
      have hc1 : (#(MulOpposite.op (γ t) • ((L * F (idx t)) \ F (idx t))) : ℝ) ≤
          (δ ^ 2 / 2) * #(F (idx t)) := by
        rw [card_smul_finset]
        have hsub_F : (#((L * F (idx t)) \ F (idx t)) : ℝ) ≤
            #((S_sym * F (idx t)) \ F (idx t)) := by
          exact_mod_cast card_le_card (sdiff_subset_sdiff (mul_subset_mul_right hLS) Subset.rfl)
        exact hsub_F.trans (hF_S (idx t))
      have hc2 : (#(T_lift t \ A_piece t) : ℝ) ≤ δ * #(F (idx t)) := by
        have hsplit : #(T_lift t \ A_piece t) + #(D t) = #(F (idx t)) := by
          have h := card_sdiff_add_card_eq_card (filter_subset (fun x ↦ π x ∈ D t) (T_lift t))
          rwa [hA_piece_card t, card_smul_finset] at h
        have hsplitR : (#(T_lift t \ A_piece t) : ℝ) + #(D t) = #(F (idx t)) := by
          exact_mod_cast hsplit
        linarith [show (1 - δ) * #(F (idx t)) ≤ #(D t) by simpa [hE_card (idx t)] using hD_card t]
      calc (#((MulOpposite.op (γ t) • ((L * F (idx t)) \ F (idx t))) ∪
              (T_lift t \ A_piece t)) : ℝ)
          ≤ #(MulOpposite.op (γ t) • ((L * F (idx t)) \ F (idx t))) +
              #(T_lift t \ A_piece t) := by exact_mod_cast card_union_le _ _
        _ ≤ (δ ^ 2 / 2) * #(F (idx t)) + δ * #(F (idx t)) := add_le_add hc1 hc2
        _ = (δ ^ 2 / 2 + δ) * #(F (idx t)) := by ring
    have hcov_nat : #((L * A) \ A) ≤ #(L * A_rem) +
        #(univ.biUnion fun t ↦
            (MulOpposite.op (γ t) • ((L * F (idx t)) \ F (idx t))) ∪ (T_lift t \ A_piece t)) :=
      (card_le_card hcov_L).trans (card_union_le _ _)
    calc (#((L * A) \ A) : ℝ)
        ≤ #(L * A_rem) +
            #(univ.biUnion fun t ↦
                (MulOpposite.op (γ t) • ((L * F (idx t)) \ F (idx t))) ∪
                  (T_lift t \ A_piece t)) := by exact_mod_cast hcov_nat
      _ ≤ (#L : ℝ) * (3 * δ * #A) +
            ∑ t : Fin t_cnt, ((δ ^ 2 / 2 + δ) * (#(F (idx t)) : ℝ)) := by
          refine add_le_add hrem_bound ?_
          exact le_trans (by exact_mod_cast card_biUnion_le)
            (sum_le_sum fun t _ ↦ hpiece_bound t)
      _ = (#L : ℝ) * (3 * δ * #A) +
            (δ ^ 2 / 2 + δ) * ∑ t : Fin t_cnt, (#(F (idx t)) : ℝ) := by rw [← mul_sum]
      _ ≤ (#L : ℝ) * (3 * δ * #A) + (δ ^ 2 / 2 + δ) * (2 * #A) := by gcongr
      _ = (3 * (#L : ℝ) + 2 + δ) * δ * #A := by ring
  have hA_pos : (0 : ℝ) < #A := hA_card ▸ Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨N, A, hN_norm, hN_fi, hN_le, hA_bij, ?_, fun s hs ↦ ?_⟩
  · have hcoeff_lt : (3 * (#S : ℝ) + 2 + δ) * δ < ε := by
      calc (3 * (#S : ℝ) + 2 + δ) * δ
          < (16 * (#S + 1)) * δ := mul_lt_mul_of_pos_right (by linarith) hδ₀
        _ ≤ (16 * (#S + 1)) * (ε / (16 * (#S + 1))) := by gcongr
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact (hbdy_L S subset_union_left).trans_lt (mul_lt_mul_of_pos_right hcoeff_lt hA_pos)
  · have h1s := hbdy_L {s} (singleton_subset_iff.mpr (mem_union_left _ hs))
    rw [card_singleton, Nat.cast_one] at h1s
    have hsmul_eq : s • A = ({s} : Finset Γ) * A := by ext x; simp [mem_smul_finset, mem_mul]
    have hsymm_eq : (#((s • A) ∆ A) : ℝ) = 2 * #((({s} : Finset Γ) * A) \ A) := by
      rw [← hsmul_eq]; exact_mod_cast Finset.card_smul_finset_symmDiff s A
    have hcoeff_lt : 2 * ((3 * (1 : ℝ) + 2 + δ) * δ) < ε := by
      have hS_nn : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
      calc 2 * ((3 * (1 : ℝ) + 2 + δ) * δ)
          = (2 * (3 * (1 : ℝ) + 2 + δ)) * δ := by ring
        _ < (16 * (#S + 1)) * δ := mul_lt_mul_of_pos_right (by linarith) hδ₀
        _ ≤ (16 * (#S + 1)) * (ε / (16 * (#S + 1))) := by gcongr
        _ = ε := mul_div_cancel₀ ε (by positivity)
    calc (#((s • A) ∆ A) : ℝ)
        = 2 * #((({s} : Finset Γ) * A) \ A) := hsymm_eq
      _ ≤ 2 * ((3 * (1 : ℝ) + 2 + δ) * δ * #A) := mul_le_mul_of_nonneg_left h1s (by norm_num)
      _ = (2 * ((3 * (1 : ℝ) + 2 + δ) * δ)) * #A := by ring
      _ < ε * #A := mul_lt_mul_of_pos_right hcoeff_lt hA_pos

/-- Discrete topological-group wrapper for `Group.exists_normal_finiteIndex_transversal_foelner`:
every residually finite discrete amenable group admits Følner transversals refining any given
finite-index normal subgroup `M ◁ Γ`. -/
theorem exists_normal_finiteIndex_transversal_foelner_of_amenable {Γ : Type*} [Group Γ]
    [ResiduallyFinite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ]
    [TauCeti.Amenable Γ] [DecidableEq Γ] (S : Finset Γ) {ε : ℝ} (hε : 0 < ε)
    (M : Subgroup Γ) [M.Normal] [M.FiniteIndex] :
    ∃ (N : Subgroup Γ) (A : Finset Γ),
      N.Normal ∧ N.FiniteIndex ∧ N ≤ M ∧
      Function.Bijective (fun a : A ↦ ((a.val : Γ) : Γ ⧸ N)) ∧
      (#((S * A) \ A) : ℝ) < ε * #A ∧
      ∀ s ∈ S, (#((s • A) ∆ A) : ℝ) < ε * #A :=
  exists_normal_finiteIndex_transversal_foelner TauCeti.Amenable.hasFoelnerSets S hε M

/-- **Strict normal refinement in Weiss's Theorem** for infinite groups: when `[Infinite Γ]`, given
any finite-index normal subgroup `M ◁ Γ`, we can choose the finite-index normal subgroup `N ◁ Γ`
strictly contained in `M` (`N < M`) together with a complete finite transversal `A : Finset Γ` of
`Γ ⧸ N` satisfying `|(S * A) \ A| < ε * |A|` and `∀ s ∈ S, |s • A ∆ A| < ε * |A|`. -/
theorem exists_proper_normal_finiteIndex_transversal_foelner_of_infinite {Γ : Type*} [Group Γ]
    [Infinite Γ] [ResiduallyFinite Γ] [DecidableEq Γ] (hF : TauCeti.HasFoelnerSets Γ)
    (S : Finset Γ) {ε : ℝ} (hε : 0 < ε) (M : Subgroup Γ) [M.Normal] [M.FiniteIndex] :
    ∃ (N : Subgroup Γ) (A : Finset Γ),
      N.Normal ∧ N.FiniteIndex ∧ N < M ∧
      Function.Bijective (fun a : A ↦ ((a.val : Γ) : Γ ⧸ N)) ∧
      (#((S * A) \ A) : ℝ) < ε * #A ∧
      ∀ s ∈ S, (#((s • A) ∆ A) : ℝ) < ε * #A := by
  have hM_inf : Infinite M := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Finite Γ := (M.finite_iff_finite_and_finiteIndex).mpr ⟨hfin, inferInstance⟩
    exact not_finite Γ
  obtain ⟨⟨m₀, hm₀M⟩, hm₀_ne⟩ := exists_ne (1 : M)
  obtain ⟨K, hm₀_not_K⟩ :=
    exists_finiteIndexNormalSubgroup_notMem m₀ fun h ↦ hm₀_ne (Subtype.ext h)
  let M' : Subgroup Γ := M ⊓ K.toSubgroup
  have : M'.Normal := Subgroup.normal_inf_normal M K.toSubgroup
  have : M'.FiniteIndex := inferInstance
  have hM'_lt : M' < M := lt_of_le_of_ne inf_le_left fun heq ↦
    hm₀_not_K ((Subgroup.mem_inf.mp (heq ▸ hm₀M)).2)
  obtain ⟨N, A, hN_norm, hN_fi, hN_le, hA_bij, hSA, hsA⟩ :=
    exists_normal_finiteIndex_transversal_foelner hF S hε M'
  exact ⟨N, A, hN_norm, hN_fi, lt_of_le_of_lt hN_le hM'_lt, hA_bij, hSA, hsA⟩

/-- Discrete amenable specialization of
`Group.exists_proper_normal_finiteIndex_transversal_foelner_of_infinite`. -/
theorem exists_proper_normal_finiteIndex_transversal_foelner_of_infinite_amenable {Γ : Type*}
    [Group Γ] [Infinite Γ] [ResiduallyFinite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [IsTopologicalGroup Γ] [TauCeti.Amenable Γ] [DecidableEq Γ]
    (S : Finset Γ) {ε : ℝ} (hε : 0 < ε) (M : Subgroup Γ) [M.Normal] [M.FiniteIndex] :
    ∃ (N : Subgroup Γ) (A : Finset Γ),
      N.Normal ∧ N.FiniteIndex ∧ N < M ∧
      Function.Bijective (fun a : A ↦ ((a.val : Γ) : Γ ⧸ N)) ∧
      (#((S * A) \ A) : ℝ) < ε * #A ∧
      ∀ s ∈ S, (#((s • A) ∆ A) : ℝ) < ε * #A :=
  exists_proper_normal_finiteIndex_transversal_foelner_of_infinite
    TauCeti.Amenable.hasFoelnerSets S hε M

/-- **Arbitrarily large index refinement in Weiss's Theorem** for infinite groups: when
`[Infinite Γ]`, for any target index bound `K : ℕ`, any finite subset `S ⊆ Γ`, any `ε > 0`, and any
finite-index normal subgroup `M ◁ Γ`, there exist a finite-index normal subgroup `N ◁ Γ` with
`N ≤ M`, `K ≤ N.index`, and a complete finite transversal `A : Finset Γ` of `Γ ⧸ N` satisfying
`|(S * A) \ A| < ε * |A|` and `∀ s ∈ S, |s • A ∆ A| < ε * |A|`. -/
theorem exists_normal_finiteIndex_index_ge_transversal_foelner_of_infinite {Γ : Type*} [Group Γ]
    [Infinite Γ] [ResiduallyFinite Γ] [DecidableEq Γ] (hF : TauCeti.HasFoelnerSets Γ)
    (S : Finset Γ) {ε : ℝ} (hε : 0 < ε) (M : Subgroup Γ) [M.Normal] [M.FiniteIndex] (K : ℕ) :
    ∃ (N : Subgroup Γ) (A : Finset Γ),
      N.Normal ∧ N.FiniteIndex ∧ N ≤ M ∧ K ≤ N.index ∧
      Function.Bijective (fun a : A ↦ ((a.val : Γ) : Γ ⧸ N)) ∧
      (#((S * A) \ A) : ℝ) < ε * #A ∧
      ∀ s ∈ S, (#((s • A) ∆ A) : ℝ) < ε * #A := by
  have hstep : ∀ k : ℕ, ∃ L : Subgroup Γ, L.Normal ∧ L.FiniteIndex ∧ L ≤ M ∧ k ≤ L.index := by
    intro k
    induction k with
    | zero => exact ⟨M, inferInstance, inferInstance, le_rfl, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨L, hL_norm, hL_fi, hL_le, hkL⟩ := ih
      have : L.Normal := hL_norm
      have : L.FiniteIndex := hL_fi
      obtain ⟨L', -, hL'_norm, hL'_fi, hL'_lt, -, -, -⟩ :=
        exists_proper_normal_finiteIndex_transversal_foelner_of_infinite hF S hε L
      have : L'.FiniteIndex := hL'_fi
      exact ⟨L', hL'_norm, hL'_fi, hL'_lt.le.trans hL_le,
        Nat.succ_le_of_lt (lt_of_le_of_lt hkL (Subgroup.index_strictAnti hL'_lt))⟩
  obtain ⟨L, hL_norm, hL_fi, hL_le, hKL⟩ := hstep K
  have : L.Normal := hL_norm
  have : L.FiniteIndex := hL_fi
  obtain ⟨N, A, hN_norm, hN_fi, hN_le, hA_bij, hSA, hsA⟩ :=
    exists_normal_finiteIndex_transversal_foelner hF S hε L
  have : N.FiniteIndex := hN_fi
  exact ⟨N, A, hN_norm, hN_fi, hN_le.trans hL_le, hKL.trans (Subgroup.index_antitone hN_le),
    hA_bij, hSA, hsA⟩

/-- **Weiss's Monotileability Theorem** (`HasFoelnerSets` version): every residually finite group
admitting counting-measure Følner sets is monotileable (`Group.IsMonotileable Γ`). -/
theorem isMonotileable_of_resFinite_hasFoelnerSets {Γ : Type*} [Group Γ] [ResiduallyFinite Γ]
    (hF : TauCeti.HasFoelnerSets Γ) : IsMonotileable Γ := by
  classical
  rw [isMonotileable_iff]
  intro K ε hε
  obtain ⟨N, A, -, -, -, hA_bij, -, hsA⟩ :=
    exists_normal_finiteIndex_transversal_foelner hF K hε (⊤ : Subgroup Γ)
  have hmono : IsMonotile A := isMonotile_of_bijective_quotient_mk hA_bij
  exact ⟨A, hmono.nonempty, hmono, hsA⟩

/-- **Weiss's Monotileability Theorem** (discrete `TauCeti.Amenable` version): every residually
finite discrete amenable group is monotileable (`Group.IsMonotileable Γ`). -/
theorem isMonotileable_of_resFinite_amenable {Γ : Type*} [Group Γ] [ResiduallyFinite Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [IsTopologicalGroup Γ] [TauCeti.Amenable Γ] :
    IsMonotileable Γ :=
  isMonotileable_of_resFinite_hasFoelnerSets TauCeti.Amenable.hasFoelnerSets

end WeissTheorem

/-! ### 6. Concrete `[Nontrivial]` witnesses -/

section Witnesses

private theorem residuallyFinite_multiplicative_int : ResiduallyFinite (Multiplicative ℤ) := by
  refine residuallyFinite_of_forall_exists_finite_monoidHom.{0} fun g hg ↦ ?_
  let n : ℤ := Multiplicative.toAdd g
  have hn : n ≠ 0 := fun h ↦ hg (Multiplicative.toAdd.injective h)
  let M : ℕ := n.natAbs + 1
  have : NeZero M := ⟨Nat.succ_ne_zero _⟩
  refine ⟨Multiplicative (ZMod M), inferInstance, inferInstance,
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod M)), fun hcast ↦ ?_⟩
  have hcast0 : ((n : ZMod M) : ZMod M) = 0 := Multiplicative.ofAdd.injective hcast
  have hdvd : (M : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n M).mp hcast0
  have hle : M ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hdvd)
  omega

/-- Positive witness: the infinite cyclic group `Multiplicative ℤ` is monotileable. -/
theorem isMonotileable_multiplicative_int : IsMonotileable (Multiplicative ℤ) :=
  @isMonotileable_of_resFinite_hasFoelnerSets (Multiplicative ℤ) _
    residuallyFinite_multiplicative_int TauCeti.hasFoelnerSets_multiplicative_int

/-- Negative witness: for any nontrivial alphabet `α`, the non-abelian free group `FreeGroup α`
is not monotileable. -/
theorem not_isMonotileable_freeGroup {α : Type*} [Nontrivial α] :
    ¬ IsMonotileable (FreeGroup α) := fun h ↦ by
  let : TopologicalSpace (FreeGroup α) := ⊥
  have : DiscreteTopology (FreeGroup α) := discreteTopology_bot _
  have : IsTopologicalGroup (FreeGroup α) := {}
  exact TauCeti.not_amenable_freeGroup (amenable_of_isMonotileable h)

/-- Concrete negative witness: `FreeGroup (Fin 2)` is not monotileable. -/
theorem not_isMonotileable_freeGroup_two : ¬ IsMonotileable (FreeGroup (Fin 2)) :=
  not_isMonotileable_freeGroup

/-- `[Nontrivial]` positive witness for `Group.IsMonotileable` (`Multiplicative ℤ`). -/
theorem exists_nontrivial_isMonotileable :
    ∃ (G : Type) (_ : Group G), Nontrivial G ∧ IsMonotileable G :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, isMonotileable_multiplicative_int⟩

/-- `[Nontrivial]` negative witness for `Group.IsMonotileable` (`FreeGroup (Fin 2)`). -/
theorem exists_nontrivial_not_isMonotileable :
    ∃ (G : Type) (_ : Group G), Nontrivial G ∧ ¬ IsMonotileable G :=
  ⟨FreeGroup (Fin 2), inferInstance, ⟨⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one 0⟩⟩,
    not_isMonotileable_freeGroup_two⟩

end Witnesses

end Group

end
