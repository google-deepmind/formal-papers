module

public import PaperLib.Combinatorics.SimpleGraph.CycleDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Weak Colourings and Unique Colourability of Subgraph Decompositions

This module defines weak colourings, balanced weak colourings, weak chromaticity, and unique
`k`-colourability for edge-disjoint subgraph decompositions (`SimpleGraph.IsHDecomposition`) of
simple graphs, establishes elementary pigeonhole and chromaticity properties of uniquely
`k`-colourable decompositions, and constructs the canonical bipartite-pair `4`-cycle decomposition
of `completeBipartiteGraph A B` induced by `1`-factor pair partitions of `A` and `B`.

## Main declarations

* `SimpleGraph.IsWeakDecompColoring`, `SimpleGraph.IsBalancedDecompColoring`,
  `SimpleGraph.IsWeakDecompColorable`, `SimpleGraph.IsWeakDecompChromatic`,
  `SimpleGraph.IsUniquelyDecompColorable`.
* `SimpleGraph.isUniquelyDecompColorable_two_iff`,
  `SimpleGraph.IsUniquelyDecompColorable.surjective`,
  `SimpleGraph.not_isUniquelyDecompColorable_of_card_le`,
  `SimpleGraph.IsUniquelyDecompColorable.isWeakDecompChromatic`.
* `SimpleGraph.bipartitePairFourCycleEmb`, `SimpleGraph.bipartitePairFourCycleCopy`,
  `SimpleGraph.bipartitePairFourCycleDecomp`,
  `SimpleGraph.isHDecomposition_bipartitePairFourCycle`,
  `SimpleGraph.isWeakDecompColoring_bipartitePairFourCycle_iff`.

## References

* Andrea C. Burgess, David A. Pike, Shahriyar Pourakbar-Saffar, *Uniquely 2-colourable 4-cycle
  decompositions*, arXiv:2605.14804 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section WeakColoring

variable {V V' ι ι' α β : Type*}

/-- A vertex colouring `φ : V → α` is a **weak colouring** of a subgraph family
`B : ι → G.Subgraph` if no piece `B i` is monochromatic, i.e., every `B i` contains two vertices
receiving distinct colours under `φ`. -/
def IsWeakDecompColoring {G : SimpleGraph V} (B : ι → G.Subgraph) (φ : V → α) : Prop :=
  ∀ i : ι, ∃ u ∈ (B i).verts, ∃ v ∈ (B i).verts, φ u ≠ φ v

/-- Definitional expansion of `SimpleGraph.IsWeakDecompColoring`. -/
theorem isWeakDecompColoring_def {G : SimpleGraph V} (B : ι → G.Subgraph) (φ : V → α) :
    IsWeakDecompColoring B φ =
      ∀ i : ι, ∃ u ∈ (B i).verts, ∃ v ∈ (B i).verts, φ u ≠ φ v := by rfl

@[simp, grind =]
theorem isWeakDecompColoring_iff {G : SimpleGraph V} {B : ι → G.Subgraph} {φ : V → α} :
    IsWeakDecompColoring B φ ↔
      ∀ i : ι, ∃ u ∈ (B i).verts, ∃ v ∈ (B i).verts, φ u ≠ φ v := by rfl

/-- A weak colouring assigns more than one colour to the vertex set of every finite piece. -/
theorem isWeakDecompColoring_iff_one_lt_ncard {G : SimpleGraph V} {B : ι → G.Subgraph}
    {φ : V → α} (hfin : ∀ i : ι, (B i).verts.Finite) :
    IsWeakDecompColoring B φ ↔ ∀ i : ι, 1 < (φ '' (B i).verts).ncard := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := h i
    exact (Set.one_lt_ncard ((hfin i).image φ)).mpr ⟨φ u, ⟨u, hu, rfl⟩, φ v, ⟨v, hv, rfl⟩, huv⟩
  · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩ := (Set.one_lt_ncard ((hfin i).image φ)).mp (h i)
    exact ⟨u, hu, v, hv, huv⟩

/-- Reindexing a subgraph family preserves weak colourings. -/
theorem IsWeakDecompColoring.comp_equiv {G : SimpleGraph V} {B : ι → G.Subgraph} {φ : V → α}
    (hφ : IsWeakDecompColoring B φ) (e : ι' ≃ ι) :
    IsWeakDecompColoring (B ∘ e) φ :=
  fun i ↦ hφ (e i)

/-- Post-composing a weak colouring with an injective colour map yields a weak colouring. -/
theorem IsWeakDecompColoring.comp_injective {G : SimpleGraph V} {B : ι → G.Subgraph} {φ : V → α}
    (hφ : IsWeakDecompColoring B φ) {f : α → β} (hf : Function.Injective f) :
    IsWeakDecompColoring B (f ∘ φ) := fun i ↦ by
  obtain ⟨u, hu, v, hv, huv⟩ := hφ i
  exact ⟨u, hu, v, hv, fun h ↦ huv (hf h)⟩

/-- Transporting a weak colouring along a graph isomorphism `e : G ≃g G'`. -/
theorem isWeakDecompColoring_map_iff {G : SimpleGraph V} {G' : SimpleGraph V'}
    {B : ι → G.Subgraph} (e : G ≃g G') (φ : V' → α) :
    IsWeakDecompColoring (fun i ↦ (B i).map e.toHom) φ ↔ IsWeakDecompColoring B (φ ∘ e) := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := h i
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    exact ⟨u, hu, v, hv, hxy⟩
  · obtain ⟨u, hu, v, hv, hxy⟩ := h i
    exact ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, hxy⟩

/-- Transporting a weak colouring forward along `e : G ≃g G'`. -/
theorem IsWeakDecompColoring.congr {G : SimpleGraph V} {G' : SimpleGraph V'}
    {B : ι → G.Subgraph} {φ : V → α} (hφ : IsWeakDecompColoring B φ) (e : G ≃g G') :
    IsWeakDecompColoring (fun i ↦ (B i).map e.toHom) (φ ∘ e.symm) :=
  (isWeakDecompColoring_map_iff e (φ ∘ e.symm)).mpr (by simpa [Function.comp_def] using hφ)

/-- A weak colouring on the disjoint sum of two subgraph families holds iff it holds on each. -/
theorem isWeakDecompColoring_sum_elim_iff {G : SimpleGraph V} {ι₁ ι₂ : Type*}
    {B₁ : ι₁ → G.Subgraph} {B₂ : ι₂ → G.Subgraph} {φ : V → α} :
    IsWeakDecompColoring (Sum.elim B₁ B₂) φ ↔
      IsWeakDecompColoring B₁ φ ∧ IsWeakDecompColoring B₂ φ := by
  refine ⟨fun h ↦ ⟨fun i ↦ h (.inl i), fun j ↦ h (.inr j)⟩, fun ⟨h₁, h₂⟩ x ↦ ?_⟩
  cases x with
  | inl i => exact h₁ i
  | inr j => exact h₂ j

/-- A weak colouring `φ : V → α` is **balanced** if the cardinalities of any two colour classes
differ by at most `1` (measured in `ℕ∞` via `Set.encard` so infinite classes are exact). -/
def IsBalancedDecompColoring {G : SimpleGraph V} (B : ι → G.Subgraph) (φ : V → α) : Prop :=
  IsWeakDecompColoring B φ ∧ ∀ c₁ c₂ : α, (φ ⁻¹' {c₁}).encard ≤ (φ ⁻¹' {c₂}).encard + 1

/-- Definitional expansion of `SimpleGraph.IsBalancedDecompColoring`. -/
theorem isBalancedDecompColoring_def {G : SimpleGraph V} (B : ι → G.Subgraph) (φ : V → α) :
    IsBalancedDecompColoring B φ =
      (IsWeakDecompColoring B φ ∧
        ∀ c₁ c₂ : α, (φ ⁻¹' {c₁}).encard ≤ (φ ⁻¹' {c₂}).encard + 1) := by
  rfl

@[simp, grind =]
theorem isBalancedDecompColoring_iff {G : SimpleGraph V} {B : ι → G.Subgraph} {φ : V → α} :
    IsBalancedDecompColoring B φ ↔
      IsWeakDecompColoring B φ ∧
        ∀ c₁ c₂ : α, (φ ⁻¹' {c₁}).encard ≤ (φ ⁻¹' {c₂}).encard + 1 := by
  rfl

/-- On finite vertex types, `SimpleGraph.IsBalancedDecompColoring` reduces to `Set.ncard`. -/
theorem isBalancedDecompColoring_iff_ncard [Finite V] {G : SimpleGraph V} {B : ι → G.Subgraph}
    {φ : V → α} :
    IsBalancedDecompColoring B φ ↔
      IsWeakDecompColoring B φ ∧ ∀ c₁ c₂ : α, (φ ⁻¹' {c₁}).ncard ≤ (φ ⁻¹' {c₂}).ncard + 1 := by
  refine and_congr_right fun _ ↦ forall₂_congr fun c₁ c₂ ↦ ?_
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_one,
    (Set.toFinite (φ ⁻¹' {c₁})).cast_ncard_eq, (Set.toFinite (φ ⁻¹' {c₂})).cast_ncard_eq]

/-- A subgraph family `B : ι → G.Subgraph` is **weakly `k`-colourable** if it admits a weak
`k`-colouring `V → Fin k`. -/
def IsWeakDecompColorable {G : SimpleGraph V} (B : ι → G.Subgraph) (k : ℕ) : Prop :=
  ∃ φ : V → Fin k, IsWeakDecompColoring B φ

/-- Definitional expansion of `SimpleGraph.IsWeakDecompColorable`. -/
theorem isWeakDecompColorable_def {G : SimpleGraph V} (B : ι → G.Subgraph) (k : ℕ) :
    IsWeakDecompColorable B k = ∃ φ : V → Fin k, IsWeakDecompColoring B φ := by rfl

@[simp, grind =]
theorem isWeakDecompColorable_iff {G : SimpleGraph V} {B : ι → G.Subgraph} {k : ℕ} :
    IsWeakDecompColorable B k ↔ ∃ φ : V → Fin k, IsWeakDecompColoring B φ := by rfl

/-- Monotonicity of weak `k`-colourability in `k`. -/
theorem IsWeakDecompColorable.mono {G : SimpleGraph V} {B : ι → G.Subgraph} {k m : ℕ}
    (hkm : k ≤ m) (hk : IsWeakDecompColorable B k) : IsWeakDecompColorable B m := by
  obtain ⟨φ, hφ⟩ := hk
  exact ⟨Fin.castLE hkm ∘ φ, hφ.comp_injective (Fin.castLE_injective hkm)⟩

/-- Transporting weak `k`-colourability along a graph isomorphism. -/
theorem Iso.isWeakDecompColorable_iff {G : SimpleGraph V} {G' : SimpleGraph V'}
    {B : ι → G.Subgraph} {k : ℕ} (e : G ≃g G') :
    IsWeakDecompColorable B k ↔ IsWeakDecompColorable (fun i ↦ (B i).map e.toHom) k :=
  ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ ∘ e.symm, hφ.congr e⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨ψ ∘ e, (isWeakDecompColoring_map_iff e ψ).mp hψ⟩⟩

/-- `k` is the **weak chromatic number** of `B` if `B` is weakly `k`-colourable and no smaller
number of colours admits a weak colouring of `B`. -/
def IsWeakDecompChromatic {G : SimpleGraph V} (B : ι → G.Subgraph) (k : ℕ) : Prop :=
  IsWeakDecompColorable B k ∧ ∀ m : ℕ, IsWeakDecompColorable B m → k ≤ m

/-- Definitional expansion of `SimpleGraph.IsWeakDecompChromatic`. -/
theorem isWeakDecompChromatic_def {G : SimpleGraph V} (B : ι → G.Subgraph) (k : ℕ) :
    IsWeakDecompChromatic B k =
      (IsWeakDecompColorable B k ∧ ∀ m : ℕ, IsWeakDecompColorable B m → k ≤ m) := by rfl

@[simp, grind =]
theorem isWeakDecompChromatic_iff {G : SimpleGraph V} {B : ι → G.Subgraph} {k : ℕ} :
    IsWeakDecompChromatic B k ↔
      IsWeakDecompColorable B k ∧ ∀ m : ℕ, IsWeakDecompColorable B m → k ≤ m := by rfl

/-- Uniqueness of the weak chromatic number. -/
theorem IsWeakDecompChromatic.eq {G : SimpleGraph V} {B : ι → G.Subgraph} {k₁ k₂ : ℕ}
    (h₁ : IsWeakDecompChromatic B k₁) (h₂ : IsWeakDecompChromatic B k₂) : k₁ = k₂ :=
  le_antisymm (h₁.2 k₂ h₂.1) (h₂.2 k₁ h₁.1)

/-- Every weakly `k`-colourable subgraph family has a weak chromatic number. -/
theorem exists_isWeakDecompChromatic_of_colorable {G : SimpleGraph V} {B : ι → G.Subgraph}
    {k : ℕ} (hk : IsWeakDecompColorable B k) : ∃ m : ℕ, IsWeakDecompChromatic B m := by
  classical
  let s : Set ℕ := {m : ℕ | IsWeakDecompColorable B m}
  have hne : s.Nonempty := ⟨k, hk⟩
  exact ⟨Nat.find hne, Nat.find_spec hne, fun m hm ↦ Nat.find_min' hne hm⟩

/-- A subgraph family `B` is **uniquely `k`-colourable** if it is weakly `k`-colourable and any two
weak `k`-colourings agree up to a permutation of the colour palette `Fin k`. -/
def IsUniquelyDecompColorable {G : SimpleGraph V} (B : ι → G.Subgraph) (k : ℕ) : Prop :=
  IsWeakDecompColorable B k ∧
    ∀ φ ψ : V → Fin k, IsWeakDecompColoring B φ → IsWeakDecompColoring B ψ →
      ∃ σ : Equiv.Perm (Fin k), φ = σ ∘ ψ

/-- Definitional expansion of `SimpleGraph.IsUniquelyDecompColorable`. -/
theorem isUniquelyDecompColorable_def {G : SimpleGraph V} (B : ι → G.Subgraph) (k : ℕ) :
    IsUniquelyDecompColorable B k = (IsWeakDecompColorable B k ∧
      ∀ φ ψ : V → Fin k, IsWeakDecompColoring B φ → IsWeakDecompColoring B ψ →
        ∃ σ : Equiv.Perm (Fin k), φ = σ ∘ ψ) := by rfl

@[simp, grind =]
theorem isUniquelyDecompColorable_iff {G : SimpleGraph V} {B : ι → G.Subgraph} {k : ℕ} :
    IsUniquelyDecompColorable B k ↔ IsWeakDecompColorable B k ∧
      ∀ φ ψ : V → Fin k, IsWeakDecompColoring B φ → IsWeakDecompColoring B ψ →
        ∃ σ : Equiv.Perm (Fin k), φ = σ ∘ ψ := by rfl

/-- Unique `2`-colourability means there is a weak `2`-colouring and every weak `2`-colouring
equals either it or its colour swap. -/
theorem isUniquelyDecompColorable_two_iff {G : SimpleGraph V} {B : ι → G.Subgraph} :
    IsUniquelyDecompColorable B 2 ↔ IsWeakDecompColorable B 2 ∧
      ∀ φ ψ : V → Fin 2, IsWeakDecompColoring B φ → IsWeakDecompColoring B ψ →
        φ = ψ ∨ φ = (Equiv.swap (0 : Fin 2) 1) ∘ ψ := by
  refine ⟨fun ⟨hcol, huniq⟩ ↦ ⟨hcol, fun φ ψ hφ hψ ↦ ?_⟩,
    fun ⟨hcol, huniq⟩ ↦ ⟨hcol, fun φ ψ hφ hψ ↦ ?_⟩⟩
  · obtain ⟨σ, rfl⟩ := huniq φ ψ hφ hψ
    have hfin2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c ↦ by fin_cases c <;> simp
    rcases hfin2 (σ 0) with h0 | h0
    · have h1 : σ 1 = 1 := by
        have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at hne
        exact (hfin2 (σ 1)).resolve_left hne
      left; funext x; change σ (ψ x) = ψ x
      rcases hfin2 (ψ x) with hx | hx <;> simp [hx, h0, h1]
    · have h1 : σ 1 = 0 := by
        have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at hne
        exact (hfin2 (σ 1)).resolve_right hne
      right; funext x; change σ (ψ x) = Equiv.swap 0 1 (ψ x)
      rcases hfin2 (ψ x) with hx | hx <;> simp [hx, h0, h1]
  · rcases huniq φ ψ hφ hψ with rfl | rfl
    · exact ⟨Equiv.refl _, rfl⟩
    · exact ⟨Equiv.swap 0 1, rfl⟩

/-- Transporting unique `k`-colourability along an equivalence of index types. -/
theorem isUniquelyDecompColorable_comp_equiv_iff {G : SimpleGraph V} {B : ι → G.Subgraph}
    {k : ℕ} (e : ι' ≃ ι) :
    IsUniquelyDecompColorable (B ∘ e) k ↔ IsUniquelyDecompColorable B k := by
  have hiff : ∀ φ : V → Fin k, IsWeakDecompColoring (B ∘ e) φ ↔ IsWeakDecompColoring B φ :=
    fun φ ↦ ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_equiv e.symm, fun h ↦ h.comp_equiv e⟩
  simp only [isUniquelyDecompColorable_iff, isWeakDecompColorable_iff, hiff]

/-- Transporting unique `k`-colourability along a graph isomorphism. -/
theorem Iso.isUniquelyDecompColorable_iff {G : SimpleGraph V} {G' : SimpleGraph V'}
    {B : ι → G.Subgraph} {k : ℕ} (e : G ≃g G') :
    IsUniquelyDecompColorable B k ↔ IsUniquelyDecompColorable (fun i ↦ (B i).map e.toHom) k := by
  constructor
  · rintro ⟨hcol, huniq⟩
    refine ⟨(e.isWeakDecompColorable_iff).mp hcol, fun φ ψ hφ hψ ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := huniq (φ ∘ e) (ψ ∘ e) ((isWeakDecompColoring_map_iff e φ).mp hφ)
      ((isWeakDecompColoring_map_iff e ψ).mp hψ)
    refine ⟨σ, funext fun v' ↦ ?_⟩
    obtain ⟨v, rfl⟩ := e.surjective v'
    exact congrFun hσ v
  · rintro ⟨hcol, huniq⟩
    refine ⟨(e.isWeakDecompColorable_iff).mpr hcol, fun φ ψ hφ hψ ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := huniq (φ ∘ e.symm) (ψ ∘ e.symm) (hφ.congr e) (hψ.congr e)
    refine ⟨σ, funext fun v ↦ ?_⟩
    simpa using congrFun hσ (e v)

/-- If a decomposition on a finite vertex set of size `n > k` is uniquely `k`-colourable, then
every weak `k`-colouring is surjective onto `Fin k`. -/
theorem IsUniquelyDecompColorable.surjective [Fintype V] {G : SimpleGraph V}
    {B : ι → G.Subgraph} {k : ℕ} (huniq : IsUniquelyDecompColorable B k)
    (hk : k < Fintype.card V) {φ : V → Fin k} (hφ : IsWeakDecompColoring B φ) :
    Function.Surjective φ := by
  classical
  by_contra hns
  obtain ⟨c_unused, hc_unused⟩ := not_forall.mp hns
  have hc_unused' : ∀ v : V, φ v ≠ c_unused := fun v hv ↦ hc_unused ⟨v, hv⟩
  have hlt : Fintype.card (Set.range φ) < Fintype.card V := by
    refine lt_of_le_of_lt ?_ hk
    have hsub : Fintype.card (Set.range φ) ≤ Fintype.card (Fin k) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rwa [Fintype.card_fin] at hsub
  obtain ⟨v₁, v₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun v : V ↦ (⟨φ v, v, rfl⟩ : Set.range φ)) hlt
  have hφ_eq : φ v₁ = φ v₂ := congrArg Subtype.val heq
  let ψ : V → Fin k := fun v ↦ if v = v₁ then c_unused else φ v
  have hψ : IsWeakDecompColoring B ψ := fun i ↦ by
    obtain ⟨u, hu, w, hw, huw⟩ := hφ i
    by_cases huv₁ : u = v₁
    · by_cases hwv₁ : w = v₁
      · exact absurd (congrArg φ (huv₁.trans hwv₁.symm)) huw
      · exact ⟨u, hu, w, hw, by simp [ψ, huv₁, hwv₁, Ne.symm (hc_unused' w)]⟩
    · by_cases hwv₁ : w = v₁
      · exact ⟨u, hu, w, hw, by simp [ψ, huv₁, hwv₁, hc_unused' u]⟩
      · exact ⟨u, hu, w, hw, by simp [ψ, huv₁, hwv₁, huw]⟩
  obtain ⟨σ, hσ⟩ := huniq.2 ψ φ hψ hφ
  have hcard1 : (Finset.univ.image ψ).card = (Finset.univ.image φ).card + 1 := by
    have himg : Finset.univ.image ψ = insert c_unused (Finset.univ.image φ) := by
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, ψ]
      constructor
      · rintro ⟨x, rfl⟩
        split_ifs with hx
        · exact Or.inl rfl
        · exact Or.inr ⟨x, rfl⟩
      · rintro (rfl | ⟨x, rfl⟩)
        · exact ⟨v₁, by simp⟩
        · by_cases hx : x = v₁
          · subst hx; exact ⟨v₂, by simp [hne.symm, hφ_eq]⟩
          · exact ⟨x, by simp [hx]⟩
    rw [himg, Finset.card_insert_of_notMem]
    simp [hc_unused]
  have hcard2 : (Finset.univ.image ψ).card = (Finset.univ.image φ).card := by
    rw [hσ, Finset.image_comp]
    exact Finset.card_image_of_injective _ σ.injective
  omega

/-- When `1 < Fintype.card V`, `Fintype.card V ≤ k`, and every piece in `B` has at least `3`
vertices, `B` is neither uniquely `k`-colourable nor weakly `k`-chromatic. -/
theorem not_isUniquelyDecompColorable_of_card_le [Fintype V] {G : SimpleGraph V}
    {B : ι → G.Subgraph} {k : ℕ} (hn : 1 < Fintype.card V)
    (hge3 : ∀ i : ι, 3 ≤ (B i).verts.ncard) (hle : Fintype.card V ≤ k) :
    ¬ IsUniquelyDecompColorable B k ∧ ¬ IsWeakDecompChromatic B k := by
  classical
  let e := Fintype.equivFin V
  let φ_inj : V → Fin k := Fin.castLE hle ∘ e
  have hφ_inj : Function.Injective φ_inj := (Fin.castLE_injective hle).comp e.injective
  have hφ_col : IsWeakDecompColoring B φ_inj := fun i ↦ by
    have h2 : 1 < (B i).verts.ncard := lt_of_lt_of_le (by omega) (hge3 i)
    obtain ⟨u, hu, v, hv, huv⟩ := (Set.one_lt_ncard ((B i).verts.toFinite)).mp h2
    exact ⟨u, hu, v, hv, fun h ↦ huv (hφ_inj h)⟩
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨v₁, hv₁⟩ := exists_ne v₀
  let ψ : V → Fin k := fun v ↦ if v = v₁ then φ_inj v₀ else φ_inj v
  have hψ_col : IsWeakDecompColoring B ψ := fun i ↦ by
    have h3 : 2 < (B i).verts.ncard := lt_of_lt_of_le (by omega) (hge3 i)
    have hfin : (B i).verts.Finite := (B i).verts.toFinite
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard hfin).mp h3
    by_cases hav₁ : a = v₁
    · exact ⟨b, hb, c, hc, by
        simp [ψ, show b ≠ v₁ from fun h ↦ hab (hav₁.trans h.symm),
          show c ≠ v₁ from fun h ↦ hac (hav₁.trans h.symm), hφ_inj.ne hbc]⟩
    · by_cases hbv₁ : b = v₁
      · exact ⟨a, ha, c, hc, by
          simp [ψ, hav₁, show c ≠ v₁ from fun h ↦ hbc (hbv₁.trans h.symm), hφ_inj.ne hac]⟩
      · exact ⟨a, ha, b, hb, by simp [ψ, hav₁, hbv₁, hφ_inj.ne hab]⟩
  constructor
  · rintro ⟨_, huniq⟩
    obtain ⟨σ, hσ⟩ := huniq φ_inj ψ hφ_col hψ_col
    have h01 := congrFun hσ v₀
    have h11 := congrFun hσ v₁
    have h_eq : φ_inj v₀ = φ_inj v₁ := by
      rw [h01, h11]; simp [ψ]
    exact hv₁ (hφ_inj h_eq).symm
  · rintro ⟨_, hmin⟩
    have hm : IsWeakDecompColorable B (Fintype.card V - 1) := by
      let m := Fintype.card V - 1
      have hm1 : Fintype.card V = m + 1 := by omega
      let f : V → Fin m := fun v ↦
        if hv : v = v₁ then ⟨0, by omega⟩
        else
          let idx := (Fintype.equivFin {x : V // x ≠ v₁}) ⟨v, hv⟩
          ⟨idx.val, by
            have hc : Fintype.card {x : V // x ≠ v₁} = Fintype.card V - 1 := by
              have hsub := Fintype.card_subtype_compl (fun x ↦ x = v₁)
              simp only [ne_eq, Fintype.card_unique] at hsub ⊢
              exact hsub
            omega⟩
      refine ⟨f, fun i ↦ ?_⟩
      have h3 : 2 < (B i).verts.ncard := lt_of_lt_of_le (by omega) (hge3 i)
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard (B i).verts.toFinite).mp h3
      have hf_inj : ∀ x y : V, x ≠ v₁ → y ≠ v₁ → f x = f y → x = y := fun x y hx hy hxy ↦ by
        simp only [f, hx, hy, ↓reduceDIte, Fin.ext_iff] at hxy
        have heq := (Fintype.equivFin {x : V // x ≠ v₁}).injective (Fin.ext hxy)
        exact congrArg Subtype.val heq
      by_cases hav₁ : a = v₁
      · exact ⟨b, hb, c, hc, fun h ↦ hbc (hf_inj b c
          (fun h' ↦ hab (hav₁.trans h'.symm)) (fun h' ↦ hac (hav₁.trans h'.symm)) h)⟩
      · by_cases hbv₁ : b = v₁
        · exact ⟨a, ha, c, hc, fun h ↦ hac (hf_inj a c hav₁
            (fun h' ↦ hbc (hbv₁.trans h'.symm)) h)⟩
        · exact ⟨a, ha, b, hb, fun h ↦ hab (hf_inj a b hav₁ hbv₁ h)⟩
    have hle' := hmin (Fintype.card V - 1) hm
    omega

/-- Every uniquely `k`-colourable decomposition of a graph on `n > 1` vertices whose pieces each
have at least `3` vertices is weakly `k`-chromatic. -/
theorem IsUniquelyDecompColorable.isWeakDecompChromatic [Fintype V] {G : SimpleGraph V}
    {B : ι → G.Subgraph} {k : ℕ} (hn : 1 < Fintype.card V)
    (hge3 : ∀ i : ι, 3 ≤ (B i).verts.ncard) (huniq : IsUniquelyDecompColorable B k) :
    IsWeakDecompChromatic B k := by
  have hk_lt : k < Fintype.card V := by
    by_contra hle
    exact (not_isUniquelyDecompColorable_of_card_le hn hge3 (not_lt.mp hle)).1 huniq
  refine ⟨huniq.1, fun m hm ↦ ?_⟩
  by_contra hlt
  have hmlt : m < k := not_le.mp hlt
  obtain ⟨φ, hφ⟩ := hm
  let φ' : V → Fin k := Fin.castLE (le_of_lt hmlt) ∘ φ
  have hφ' : IsWeakDecompColoring B φ' := hφ.comp_injective (Fin.castLE_injective (le_of_lt hmlt))
  have hsurj := huniq.surjective hk_lt hφ'
  obtain ⟨v, hv⟩ := hsurj ⟨m, hmlt⟩
  have hltm : (φ v).val < m := (φ v).isLt
  have heq : (φ' v).val = m := congrArg Fin.val hv
  dsimp [φ'] at heq
  omega

end WeakColoring

section BipartiteFourCycle

variable {A B ιA ιB : Type*}

private def bipFun (pA : ιA × Fin 2 ≃ A) (pB : ιB × Fin 2 ≃ B) (q : ιA × ιB) :
    Fin 4 → A ⊕ B
  | 0 => .inl (pA (q.1, 0))
  | 1 => .inr (pB (q.2, 0))
  | 2 => .inl (pA (q.1, 1))
  | 3 => .inr (pB (q.2, 1))

private lemma bipFun_injective (pA : ιA × Fin 2 ≃ A) (pB : ιB × Fin 2 ≃ B) (q : ιA × ιB) :
    Function.Injective (bipFun pA pB q) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [bipFun]

/-- Vertex embedding of `cycleGraph 4` into `A ⊕ B` corresponding to one `A`-pair and one
`B`-pair. -/
def bipartitePairFourCycleEmb (pA : ιA × Fin 2 ≃ A) (pB : ιB × Fin 2 ≃ B) (q : ιA × ιB) :
    Fin 4 ↪ A ⊕ B :=
  ⟨bipFun pA pB q, bipFun_injective pA pB q⟩

@[simp]
theorem bipartitePairFourCycleEmb_zero (pA : ιA × Fin 2 ≃ A) (pB : ιB × Fin 2 ≃ B)
    (q : ιA × ιB) : bipartitePairFourCycleEmb pA pB q 0 = .inl (pA (q.1, 0)) := by rfl

@[simp]
theorem bipartitePairFourCycleEmb_one (pA : ιA × Fin 2 ≃ A) (pB : ιB × Fin 2 ≃ B)
    (q : ιA × ιB) : bipartitePairFourCycleEmb pA pB q 1 = .inr (pB (q.2, 0)) := by rfl

@[simp]
theorem bipartitePairFourCycleEmb_two (pA : ιA × Fin 2 ≃ A) (pB : ιB × Fin 2 ≃ B)
    (q : ιA × ιB) : bipartitePairFourCycleEmb pA pB q 2 = .inl (pA (q.1, 1)) := by rfl

@[simp]
theorem bipartitePairFourCycleEmb_three (pA : ιA × Fin 2 ≃ A) (pB : ιB × Fin 2 ≃ B)
    (q : ιA × ιB) : bipartitePairFourCycleEmb pA pB q 3 = .inr (pB (q.2, 1)) := by rfl

/-- The `cycleGraph 4` copy in `completeBipartiteGraph A B` induced by an `A`-pair and a
`B`-pair. -/
def bipartitePairFourCycleCopy (pA : ιA × Fin 2 ≃ A) (pB : ιB × Fin 2 ≃ B) (q : ιA × ιB) :
    Copy (cycleGraph 4) (completeBipartiteGraph A B) where
  toHom :=
    { toFun := bipartitePairFourCycleEmb pA pB q
      map_rel' := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;>
          first
          | exact absurd hxy (by decide)
          | simp [bipartitePairFourCycleEmb, bipFun] }
  injective' := (bipartitePairFourCycleEmb pA pB q).injective

/-- The canonical `4`-cycle decomposition of `completeBipartiteGraph A B` induced by pair
partitions `pA : ιA × Fin 2 ≃ A` and `pB : ιB × Fin 2 ≃ B`. -/
def bipartitePairFourCycleDecomp (pA : ιA × Fin 2 ≃ A) (pB : ιB × Fin 2 ≃ B) :
    ιA × ιB → (completeBipartiteGraph A B).Subgraph :=
  fun q ↦ (bipartitePairFourCycleCopy pA pB q).toSubgraph

/-- Definitional expansion of `SimpleGraph.bipartitePairFourCycleDecomp`. -/
theorem bipartitePairFourCycleDecomp_def (pA : ιA × Fin 2 ≃ A) (pB : ιB × Fin 2 ≃ B)
    (q : ιA × ιB) :
    bipartitePairFourCycleDecomp pA pB q = (bipartitePairFourCycleCopy pA pB q).toSubgraph := by
  rfl

@[simp]
theorem mem_verts_bipartitePairFourCycleDecomp (pA : ιA × Fin 2 ≃ A) (pB : ιB × Fin 2 ≃ B)
    (q : ιA × ιB) (v : A ⊕ B) :
    v ∈ (bipartitePairFourCycleDecomp pA pB q).verts ↔
      v = .inl (pA (q.1, 0)) ∨ v = .inl (pA (q.1, 1)) ∨
        v = .inr (pB (q.2, 0)) ∨ v = .inr (pB (q.2, 1)) := by
  rw [bipartitePairFourCycleDecomp]
  constructor
  · rintro ⟨x, _, rfl⟩
    fin_cases x <;> simp [bipartitePairFourCycleCopy, bipartitePairFourCycleEmb, bipFun]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, trivial, rfl⟩
    · exact ⟨2, trivial, rfl⟩
    · exact ⟨1, trivial, rfl⟩
    · exact ⟨3, trivial, rfl⟩

private lemma map_bipartitePair_adj_iff (pA : ιA × Fin 2 ≃ A) (pB : ιB × Fin 2 ≃ B)
    (q : ιA × ιB) (u v : A ⊕ B) :
    ((cycleGraph 4).map (bipartitePairFourCycleCopy pA pB q).toEmbedding).Adj u v ↔
      (∃ (cA : Fin 2) (cB : Fin 2),
        (u = .inl (pA (q.1, cA)) ∧ v = .inr (pB (q.2, cB))) ∨
        (u = .inr (pB (q.2, cB)) ∧ v = .inl (pA (q.1, cA)))) := by
  rw [(cycleGraph 4).map_adj]
  constructor
  · rintro ⟨x, y, hxy, rfl, rfl⟩
    fin_cases x <;> fin_cases y <;>
      first
      | exact absurd hxy (by decide)
      | (refine ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩)
      | (refine ⟨_, _, Or.inr ⟨rfl, rfl⟩⟩)
  · rintro ⟨cA, cB, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · fin_cases cA <;> fin_cases cB
      · exact ⟨0, 1, by decide, rfl, rfl⟩
      · exact ⟨0, 3, by decide, rfl, rfl⟩
      · exact ⟨2, 1, by decide, rfl, rfl⟩
      · exact ⟨2, 3, by decide, rfl, rfl⟩
    · fin_cases cA <;> fin_cases cB
      · exact ⟨1, 0, by decide, rfl, rfl⟩
      · exact ⟨3, 0, by decide, rfl, rfl⟩
      · exact ⟨1, 2, by decide, rfl, rfl⟩
      · exact ⟨3, 2, by decide, rfl, rfl⟩

/-- `bipartitePairFourCycleDecomp pA pB` is a `4`-cycle decomposition of
`completeBipartiteGraph A B`. -/
theorem isHDecomposition_bipartitePairFourCycle (pA : ιA × Fin 2 ≃ A) (pB : ιB × Fin 2 ≃ B) :
    (completeBipartiteGraph A B).IsHDecomposition (cycleGraph 4)
      (bipartitePairFourCycleDecomp pA pB) := by
  refine IsHDecomposition.of_copy (bipartitePairFourCycleCopy pA pB) (fun q₁ q₂ hne ↦ ?_)
    (fun u v huv ↦ ?_)
  · dsimp only
    rw [SimpleGraph.disjoint_left]
    intro u v h₁ h₂
    rw [map_bipartitePair_adj_iff] at h₁ h₂
    rcases h₁ with ⟨cA₁, cB₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases h₂ with ⟨cA₂, cB₂, ⟨hA, hB⟩ | ⟨hB, hA⟩⟩
    · have hi : q₁.1 = q₂.1 := (Prod.ext_iff.mp (pA.injective (Sum.inl.inj hA))).1
      have hj : q₁.2 = q₂.2 := (Prod.ext_iff.mp (pB.injective (Sum.inr.inj hB))).1
      exact hne (Prod.ext hi hj)
    · exact Sum.inl_ne_inr hB
    · exact Sum.inr_ne_inl hA
    · have hi : q₁.1 = q₂.1 := (Prod.ext_iff.mp (pA.injective (Sum.inl.inj hA))).1
      have hj : q₁.2 = q₂.2 := (Prod.ext_iff.mp (pB.injective (Sum.inr.inj hB))).1
      exact hne (Prod.ext hi hj)
  · rcases u with a | b <;> rcases v with a' | b'
    · simp at huv
    · refine ⟨((pA.symm a).1, (pB.symm b').1), (map_bipartitePair_adj_iff pA pB _ _ _).mpr ?_⟩
      refine ⟨(pA.symm a).2, (pB.symm b').2, Or.inl ⟨?_, ?_⟩⟩ <;> simp
    · refine ⟨((pA.symm a').1, (pB.symm b).1), (map_bipartitePair_adj_iff pA pB _ _ _).mpr ?_⟩
      refine ⟨(pA.symm a').2, (pB.symm b).2, Or.inr ⟨?_, ?_⟩⟩ <;> simp
    · simp at huv

/-- A colouring `φ : A ⊕ B → α` is a weak colouring of `bipartitePairFourCycleDecomp pA pB`
iff no `A`-pair and `B`-pair are monochromatic of the same colour. -/
theorem isWeakDecompColoring_bipartitePairFourCycle_iff {α : Type*}
    (pA : ιA × Fin 2 ≃ A) (pB : ιB × Fin 2 ≃ B) (φ : A ⊕ B → α) :
    IsWeakDecompColoring (bipartitePairFourCycleDecomp pA pB) φ ↔
      ∀ (i : ιA) (j : ιB), ¬ (φ (.inl (pA (i, 0))) = φ (.inl (pA (i, 1))) ∧
        φ (.inr (pB (j, 0))) = φ (.inr (pB (j, 1))) ∧
        φ (.inl (pA (i, 0))) = φ (.inr (pB (j, 0)))) := by
  refine ⟨fun h i j ⟨hA, hB, hAB⟩ ↦ ?_, fun h ⟨i, j⟩ ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := h (i, j)
    rw [mem_verts_bipartitePairFourCycleDecomp] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      exact absurd (by simp_all) huv
  · by_contra hmono
    push Not at hmono
    apply h i j
    refine ⟨hmono _ ?_ _ ?_, hmono _ ?_ _ ?_, hmono _ ?_ _ ?_⟩ <;>
      simp [mem_verts_bipartitePairFourCycleDecomp]

end BipartiteFourCycle

end SimpleGraph
