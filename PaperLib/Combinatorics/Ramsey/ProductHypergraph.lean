module

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

import Mathlib.Data.Finset.Sort

/-!
# Product Uniform Hypergraph Ramsey Theory

This module develops finite product uniform hypergraph Ramsey theory for $2$-fold and $3$-fold
Cartesian products of uniform hypergraphs, proved unconditionally under standard Lean axioms without
requiring `DecidableEq` or `Fintype` on the host vertex types.

## Main definitions

- `PaperLib.Finset.IsProdMono₂`: monochromaticity predicate for $(r_1, r_2)$-uniform hyperedge
  colorings on two-fold vertex products `V₁ × V₂`.
- `PaperLib.Finset.IsProdHypergraphRamsey₂`: two-fold product hypergraph Ramsey arrowing
  predicate on `V₁ × V₂`.
- `PaperLib.Finset.IsProdMono₃`: monochromaticity predicate for $(r_1, r_2, r_3)$-uniform
  hyperedge colorings on three-fold vertex products `V₁ × V₂ × V₃`.
- `PaperLib.Finset.IsProdHypergraphRamsey₃`: three-fold product hypergraph Ramsey arrowing
  predicate on `V₁ × V₂ × V₃`.

## Main results

- `PaperLib.Finset.IsProdMono₂.subset`, `PaperLib.Finset.IsProdMono₂.map`,
  `PaperLib.Finset.IsProdMono₂.of_map`, `PaperLib.Finset.IsProdHypergraphRamsey₂.of_embedding`,
  `PaperLib.Finset.IsProdHypergraphRamsey₂.mono`: structural closure and functoriality for
  two-fold product Ramsey arrowing.
- `PaperLib.Finset.exists_isProdHypergraphRamsey₂`: multicolor finiteness of two-fold product
  hypergraph Ramsey arrowing.
- `PaperLib.Finset.IsProdMono₃.subset`, `PaperLib.Finset.IsProdMono₃.map`,
  `PaperLib.Finset.IsProdMono₃.of_map`, `PaperLib.Finset.IsProdHypergraphRamsey₃.of_embedding`,
  `PaperLib.Finset.IsProdHypergraphRamsey₃.mono`: structural closure and functoriality for
  three-fold product Ramsey arrowing.
- `PaperLib.Finset.exists_isProdHypergraphRamsey₃`: multicolor finiteness of three-fold product
  hypergraph Ramsey arrowing.
- `PaperLib.Finset.IsProdHypergraphRamsey₃.exists_orderEmb`: extraction of order-embedded
  monochromatic coordinate grids `Fin m₁ ↪o V₁`, `Fin m₂ ↪o V₂`, `Fin m₃ ↪o V₃` on linearly
  ordered hosts.

## References

* P. Erdős and R. Rado, *A partition calculus in set theory*, Bull. Amer. Math. Soc. 62 (1956),
  427–489.
* R. L. Graham, B. L. Rothschild, and J. H. Spencer, *Ramsey Theory*, 2nd ed., Wiley, New York,
  1990, Chapter 5.
* Kira Adaricheva, Arav Agarwal, Na'ama Nevo, *Representation of convex geometries of convex
  dimension 3 by spheres*, arXiv:2308.07384 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib.Finset

private lemma map_filter_mem_eq {V V' : Type*} {S : Finset V'} {e : Finset V}
    (f : V' ↪ V) [DecidablePred (fun x ↦ f x ∈ e)] (heS : e ⊆ S.map f) :
    (S.filter fun x ↦ f x ∈ e).map f = e := by
  ext x
  simp only [mem_map, mem_filter]
  refine ⟨fun ⟨u, ⟨_, hfu⟩, hx⟩ ↦ hx ▸ hfu, fun hxe ↦ ?_⟩
  obtain ⟨u, huS, rfl⟩ := mem_map.mp (heS hxe)
  exact ⟨u, ⟨huS, hxe⟩, rfl⟩

/-! ### 1. Two-Fold Product Uniform Hypergraph Ramsey Theory -/

section ProductTwo

/-- A pair of finite subsets `(S₁, S₂)` is `(r₁, r₂)`-monochromatic of color `i : κ` under a
coloring `c` of pairs `(e₁, e₂)` of `r₁`-subsets of `V₁` and `r₂`-subsets of `V₂` if every pair
with `e₁ ⊆ S₁` and `e₂ ⊆ S₂` receives color `i`. -/
@[expose] def IsProdMono₂ {V₁ V₂ κ : Type*} (r₁ r₂ : ℕ)
    (c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} → κ)
    (i : κ) (S₁ : Finset V₁) (S₂ : Finset V₂) : Prop :=
  ∀ (e₁ : Finset V₁) (he₁ : e₁.card = r₁), e₁ ⊆ S₁ →
    ∀ (e₂ : Finset V₂) (he₂ : e₂.card = r₂), e₂ ⊆ S₂ → c (⟨e₁, he₁⟩, ⟨e₂, he₂⟩) = i

/-- Logical characterization of `PaperLib.Finset.IsProdMono₂`. -/
@[grind =]
lemma isProdMono₂_iff {V₁ V₂ κ : Type*} {r₁ r₂ : ℕ}
    {c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} → κ}
    {i : κ} {S₁ : Finset V₁} {S₂ : Finset V₂} :
    IsProdMono₂ r₁ r₂ c i S₁ S₂ ↔
      ∀ (e₁ : Finset V₁) (he₁ : e₁.card = r₁), e₁ ⊆ S₁ →
        ∀ (e₂ : Finset V₂) (he₂ : e₂.card = r₂), e₂ ⊆ S₂ → c (⟨e₁, he₁⟩, ⟨e₂, he₂⟩) = i :=
  Iff.rfl

/-- Downward subset closure of `PaperLib.Finset.IsProdMono₂`. -/
theorem IsProdMono₂.subset {V₁ V₂ κ : Type*} {r₁ r₂ : ℕ}
    {c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} → κ}
    {i : κ} {S₁ T₁ : Finset V₁} {S₂ T₂ : Finset V₂}
    (h : IsProdMono₂ r₁ r₂ c i S₁ S₂) (h₁ : T₁ ⊆ S₁) (h₂ : T₂ ⊆ S₂) :
    IsProdMono₂ r₁ r₂ c i T₁ T₂ :=
  fun e₁ he₁ he₁T e₂ he₂ he₂T ↦ h e₁ he₁ (he₁T.trans h₁) e₂ he₂ (he₂T.trans h₂)

/-- Pullback of `PaperLib.Finset.IsProdMono₂` along embeddings `f₁ : V₁' ↪ V₁` and
`f₂ : V₂' ↪ V₂`. -/
theorem IsProdMono₂.map {V₁ V₁' V₂ V₂' κ : Type*} {r₁ r₂ : ℕ}
    {c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} → κ}
    {i : κ} {S₁ : Finset V₁'} {S₂ : Finset V₂'} (f₁ : V₁' ↪ V₁) (f₂ : V₂' ↪ V₂)
    (h : IsProdMono₂ r₁ r₂ c i (S₁.map f₁) (S₂.map f₂)) :
    IsProdMono₂ r₁ r₂
      (fun p ↦ c (⟨p.1.val.map f₁, (card_map f₁).trans p.1.property⟩,
        ⟨p.2.val.map f₂, (card_map f₂).trans p.2.property⟩)) i S₁ S₂ :=
  fun e₁ he₁ he₁S e₂ he₂ he₂S ↦
    h (e₁.map f₁) ((card_map f₁).trans he₁) (map_subset_map.mpr he₁S)
      (e₂.map f₂) ((card_map f₂).trans he₂) (map_subset_map.mpr he₂S)

/-- Pushforward of `PaperLib.Finset.IsProdMono₂` along embeddings `f₁ : V₁' ↪ V₁` and
`f₂ : V₂' ↪ V₂`. -/
theorem IsProdMono₂.of_map {V₁ V₁' V₂ V₂' κ : Type*} {r₁ r₂ : ℕ}
    {c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} → κ}
    {i : κ} {S₁ : Finset V₁'} {S₂ : Finset V₂'} (f₁ : V₁' ↪ V₁) (f₂ : V₂' ↪ V₂)
    (h : IsProdMono₂ r₁ r₂
      (fun p ↦ c (⟨p.1.val.map f₁, (card_map f₁).trans p.1.property⟩,
        ⟨p.2.val.map f₂, (card_map f₂).trans p.2.property⟩)) i S₁ S₂) :
    IsProdMono₂ r₁ r₂ c i (S₁.map f₁) (S₂.map f₂) := by
  classical
  intro e₁ he₁ he₁S e₂ he₂ he₂S
  let e₁' : Finset V₁' := S₁.filter fun x ↦ f₁ x ∈ e₁
  let e₂' : Finset V₂' := S₂.filter fun y ↦ f₂ y ∈ e₂
  have hmap₁ : e₁'.map f₁ = e₁ := map_filter_mem_eq f₁ he₁S
  have hmap₂ : e₂'.map f₂ = e₂ := map_filter_mem_eq f₂ he₂S
  have hc₁ : e₁'.card = r₁ := by rw [← card_map f₁, hmap₁, he₁]
  have hc₂ : e₂'.card = r₂ := by rw [← card_map f₂, hmap₂, he₂]
  have hci := h e₁' hc₁ (filter_subset _ S₁) e₂' hc₂ (filter_subset _ S₂)
  exact (congrArg c (Prod.ext (Subtype.ext hmap₁.symm) (Subtype.ext hmap₂.symm))).trans hci

/-- Two-fold product uniform hypergraph Ramsey predicate: every `κ`-coloring of
`(r₁, r₂)`-hyperedge pairs on `V₁ × V₂` admits a color `i : κ` and monochromatic subsets
`S₁ ⊆ V₁`, `S₂ ⊆ V₂` of sizes `k₁ i`, `k₂ i`. -/
@[expose]
def IsProdHypergraphRamsey₂ (r₁ r₂ : ℕ) (V₁ V₂ : Type*) {κ : Type*} (k₁ k₂ : κ → ℕ) : Prop :=
  ∀ c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} → κ,
    ∃ (i : κ) (S₁ : Finset V₁) (S₂ : Finset V₂),
      S₁.card = k₁ i ∧ S₂.card = k₂ i ∧ IsProdMono₂ r₁ r₂ c i S₁ S₂

/-- Logical characterization of `PaperLib.Finset.IsProdHypergraphRamsey₂`. -/
@[grind =]
lemma isProdHypergraphRamsey₂_iff {r₁ r₂ : ℕ} {V₁ V₂ κ : Type*} {k₁ k₂ : κ → ℕ} :
    IsProdHypergraphRamsey₂ r₁ r₂ V₁ V₂ k₁ k₂ ↔
      ∀ c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} → κ,
        ∃ (i : κ) (S₁ : Finset V₁) (S₂ : Finset V₂),
          S₁.card = k₁ i ∧ S₂.card = k₂ i ∧ IsProdMono₂ r₁ r₂ c i S₁ S₂ :=
  Iff.rfl

/-- Upward functoriality of `PaperLib.Finset.IsProdHypergraphRamsey₂` along embeddings
`f₁ : V₁ ↪ V₁'` and `f₂ : V₂ ↪ V₂'`. -/
theorem IsProdHypergraphRamsey₂.of_embedding {r₁ r₂ : ℕ} {V₁ V₁' V₂ V₂' κ : Type*}
    {k₁ k₂ : κ → ℕ} (f₁ : V₁ ↪ V₁') (f₂ : V₂ ↪ V₂')
    (h : IsProdHypergraphRamsey₂ r₁ r₂ V₁ V₂ k₁ k₂) :
    IsProdHypergraphRamsey₂ r₁ r₂ V₁' V₂' k₁ k₂ := by
  rw [isProdHypergraphRamsey₂_iff] at h ⊢
  intro c
  obtain ⟨i, S₁, S₂, h₁, h₂, hm⟩ := h fun p ↦
    c (⟨p.1.val.map f₁, (card_map f₁).trans p.1.property⟩,
      ⟨p.2.val.map f₂, (card_map f₂).trans p.2.property⟩)
  exact ⟨i, S₁.map f₁, S₂.map f₂, (card_map f₁).trans h₁, (card_map f₂).trans h₂,
    hm.of_map f₁ f₂⟩

/-- Downward monotonicity of `PaperLib.Finset.IsProdHypergraphRamsey₂` in the target
cardinalities. -/
theorem IsProdHypergraphRamsey₂.mono {r₁ r₂ : ℕ} {V₁ V₂ κ : Type*} {k₁ k₁' k₂ k₂' : κ → ℕ}
    (h : IsProdHypergraphRamsey₂ r₁ r₂ V₁ V₂ k₁ k₂)
    (hle₁ : ∀ i, k₁' i ≤ k₁ i) (hle₂ : ∀ i, k₂' i ≤ k₂ i) :
    IsProdHypergraphRamsey₂ r₁ r₂ V₁ V₂ k₁' k₂' := by
  rw [isProdHypergraphRamsey₂_iff] at h ⊢
  intro c
  obtain ⟨i, S₁, S₂, h₁, h₂, hm⟩ := h c
  obtain ⟨T₁, hT₁S, hT₁c⟩ := exists_subset_card_eq ((hle₁ i).trans_eq h₁.symm)
  obtain ⟨T₂, hT₂S, hT₂c⟩ := exists_subset_card_eq ((hle₂ i).trans_eq h₂.symm)
  exact ⟨i, T₁, T₂, hT₁c, hT₂c, hm.subset hT₁S hT₂S⟩

/-- Multicolor two-fold product uniform hypergraph Ramsey theorem: for every `r₁, r₂ : ℕ`, finite
color type `κ`, and target families `k₁, k₂ : κ → ℕ`, there exist `N₁, N₂ : ℕ` such that
`Fin N₁ × Fin N₂` arrows `(k₁, k₂)` in arity `(r₁, r₂)`. -/
theorem exists_isProdHypergraphRamsey₂ (r₁ r₂ : ℕ) {κ : Type*} [Finite κ]
    (k₁ k₂ : κ → ℕ) :
    ∃ N₁ N₂ : ℕ, IsProdHypergraphRamsey₂ r₁ r₂ (Fin N₁) (Fin N₂) k₁ k₂ := by
  classical
  obtain ⟨N₂, hN₂⟩ := exists_isHypergraphRamsey r₂ k₂
  let E₂ := {e₂ : Finset (Fin N₂) // e₂.card = r₂}
  let κ' := E₂ → κ
  let k₁' : κ' → ℕ := fun f ↦
    k₁ (isHypergraphRamsey_iff.mp hN₂ f).choose
  obtain ⟨N₁, hN₁⟩ := exists_isHypergraphRamsey r₁ k₁'
  refine ⟨N₁, N₂, isProdHypergraphRamsey₂_iff.mpr fun c ↦ ?_⟩
  let c₁ : {e₁ : Finset (Fin N₁) // e₁.card = r₁} → κ' := fun e₁ e₂ ↦ c (e₁, e₂)
  obtain ⟨f, S₁, hS₁c, hS₁m⟩ := isHypergraphRamsey_iff.mp hN₁ c₁
  have hspec := (isHypergraphRamsey_iff.mp hN₂ f).choose_spec
  set i : κ := (isHypergraphRamsey_iff.mp hN₂ f).choose
  obtain ⟨S₂, hS₂c, hS₂m⟩ := hspec
  refine ⟨i, S₁, S₂, hS₁c, hS₂c, fun e₁ he₁ he₁S e₂ he₂ he₂S ↦ ?_⟩
  have hf : c₁ ⟨e₁, he₁⟩ = f := isUniformMono_iff.mp hS₁m e₁ he₁ he₁S
  have hce := congrFun hf ⟨e₂, he₂⟩
  exact hce.trans (isUniformMono_iff.mp hS₂m e₂ he₂ he₂S)

end ProductTwo

/-! ### 2. Three-Fold Product Uniform Hypergraph Ramsey Theory -/

section ProductThree

/-- A triple of finite subsets `(S₁, S₂, S₃)` is `(r₁, r₂, r₃)`-monochromatic of color `i : κ`
under a coloring `c` of triples `(e₁, e₂, e₃)` of `r_j`-subsets of `V_j` if every triple with
`e₁ ⊆ S₁`, `e₂ ⊆ S₂`, and `e₃ ⊆ S₃` receives color `i`. -/
@[expose] def IsProdMono₃ {V₁ V₂ V₃ κ : Type*} (r₁ r₂ r₃ : ℕ)
    (c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} ×
      {e₃ : Finset V₃ // e₃.card = r₃} → κ)
    (i : κ) (S₁ : Finset V₁) (S₂ : Finset V₂) (S₃ : Finset V₃) : Prop :=
  ∀ (e₁ : Finset V₁) (he₁ : e₁.card = r₁), e₁ ⊆ S₁ →
    ∀ (e₂ : Finset V₂) (he₂ : e₂.card = r₂), e₂ ⊆ S₂ →
      ∀ (e₃ : Finset V₃) (he₃ : e₃.card = r₃), e₃ ⊆ S₃ →
        c (⟨e₁, he₁⟩, ⟨e₂, he₂⟩, ⟨e₃, he₃⟩) = i

/-- Logical characterization of `PaperLib.Finset.IsProdMono₃`. -/
@[grind =]
lemma isProdMono₃_iff {V₁ V₂ V₃ κ : Type*} {r₁ r₂ r₃ : ℕ}
    {c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} ×
      {e₃ : Finset V₃ // e₃.card = r₃} → κ}
    {i : κ} {S₁ : Finset V₁} {S₂ : Finset V₂} {S₃ : Finset V₃} :
    IsProdMono₃ r₁ r₂ r₃ c i S₁ S₂ S₃ ↔
      ∀ (e₁ : Finset V₁) (he₁ : e₁.card = r₁), e₁ ⊆ S₁ →
        ∀ (e₂ : Finset V₂) (he₂ : e₂.card = r₂), e₂ ⊆ S₂ →
          ∀ (e₃ : Finset V₃) (he₃ : e₃.card = r₃), e₃ ⊆ S₃ →
            c (⟨e₁, he₁⟩, ⟨e₂, he₂⟩, ⟨e₃, he₃⟩) = i :=
  Iff.rfl

/-- Downward subset closure of `PaperLib.Finset.IsProdMono₃`. -/
theorem IsProdMono₃.subset {V₁ V₂ V₃ κ : Type*} {r₁ r₂ r₃ : ℕ}
    {c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} ×
      {e₃ : Finset V₃ // e₃.card = r₃} → κ}
    {i : κ} {S₁ T₁ : Finset V₁} {S₂ T₂ : Finset V₂} {S₃ T₃ : Finset V₃}
    (h : IsProdMono₃ r₁ r₂ r₃ c i S₁ S₂ S₃) (h₁ : T₁ ⊆ S₁) (h₂ : T₂ ⊆ S₂) (h₃ : T₃ ⊆ S₃) :
    IsProdMono₃ r₁ r₂ r₃ c i T₁ T₂ T₃ :=
  fun e₁ he₁ he₁T e₂ he₂ he₂T e₃ he₃ he₃T ↦
    h e₁ he₁ (he₁T.trans h₁) e₂ he₂ (he₂T.trans h₂) e₃ he₃ (he₃T.trans h₃)

/-- Pullback of `PaperLib.Finset.IsProdMono₃` along embeddings `f₁`, `f₂`, `f₃`. -/
theorem IsProdMono₃.map {V₁ V₁' V₂ V₂' V₃ V₃' κ : Type*} {r₁ r₂ r₃ : ℕ}
    {c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} ×
      {e₃ : Finset V₃ // e₃.card = r₃} → κ}
    {i : κ} {S₁ : Finset V₁'} {S₂ : Finset V₂'} {S₃ : Finset V₃'}
    (f₁ : V₁' ↪ V₁) (f₂ : V₂' ↪ V₂) (f₃ : V₃' ↪ V₃)
    (h : IsProdMono₃ r₁ r₂ r₃ c i (S₁.map f₁) (S₂.map f₂) (S₃.map f₃)) :
    IsProdMono₃ r₁ r₂ r₃
      (fun p ↦ c (⟨p.1.val.map f₁, (card_map f₁).trans p.1.property⟩,
        ⟨p.2.1.val.map f₂, (card_map f₂).trans p.2.1.property⟩,
        ⟨p.2.2.val.map f₃, (card_map f₃).trans p.2.2.property⟩)) i S₁ S₂ S₃ :=
  fun e₁ he₁ he₁S e₂ he₂ he₂S e₃ he₃ he₃S ↦
    h (e₁.map f₁) ((card_map f₁).trans he₁) (map_subset_map.mpr he₁S)
      (e₂.map f₂) ((card_map f₂).trans he₂) (map_subset_map.mpr he₂S)
      (e₃.map f₃) ((card_map f₃).trans he₃) (map_subset_map.mpr he₃S)

/-- Pushforward of `PaperLib.Finset.IsProdMono₃` along embeddings `f₁`, `f₂`, `f₃`. -/
theorem IsProdMono₃.of_map {V₁ V₁' V₂ V₂' V₃ V₃' κ : Type*} {r₁ r₂ r₃ : ℕ}
    {c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} ×
      {e₃ : Finset V₃ // e₃.card = r₃} → κ}
    {i : κ} {S₁ : Finset V₁'} {S₂ : Finset V₂'} {S₃ : Finset V₃'}
    (f₁ : V₁' ↪ V₁) (f₂ : V₂' ↪ V₂) (f₃ : V₃' ↪ V₃)
    (h : IsProdMono₃ r₁ r₂ r₃
      (fun p ↦ c (⟨p.1.val.map f₁, (card_map f₁).trans p.1.property⟩,
        ⟨p.2.1.val.map f₂, (card_map f₂).trans p.2.1.property⟩,
        ⟨p.2.2.val.map f₃, (card_map f₃).trans p.2.2.property⟩)) i S₁ S₂ S₃) :
    IsProdMono₃ r₁ r₂ r₃ c i (S₁.map f₁) (S₂.map f₂) (S₃.map f₃) := by
  classical
  intro e₁ he₁ he₁S e₂ he₂ he₂S e₃ he₃ he₃S
  let e₁' : Finset V₁' := S₁.filter fun x ↦ f₁ x ∈ e₁
  let e₂' : Finset V₂' := S₂.filter fun y ↦ f₂ y ∈ e₂
  let e₃' : Finset V₃' := S₃.filter fun z ↦ f₃ z ∈ e₃
  have hmap₁ : e₁'.map f₁ = e₁ := map_filter_mem_eq f₁ he₁S
  have hmap₂ : e₂'.map f₂ = e₂ := map_filter_mem_eq f₂ he₂S
  have hmap₃ : e₃'.map f₃ = e₃ := map_filter_mem_eq f₃ he₃S
  have hc₁ : e₁'.card = r₁ := by rw [← card_map f₁, hmap₁, he₁]
  have hc₂ : e₂'.card = r₂ := by rw [← card_map f₂, hmap₂, he₂]
  have hc₃ : e₃'.card = r₃ := by rw [← card_map f₃, hmap₃, he₃]
  have hci := h e₁' hc₁ (filter_subset _ S₁) e₂' hc₂ (filter_subset _ S₂)
    e₃' hc₃ (filter_subset _ S₃)
  exact (congrArg c (Prod.ext (Subtype.ext hmap₁.symm)
    (Prod.ext (Subtype.ext hmap₂.symm) (Subtype.ext hmap₃.symm)))).trans hci

/-- Three-fold product uniform hypergraph Ramsey predicate. -/
@[expose] def IsProdHypergraphRamsey₃ (r₁ r₂ r₃ : ℕ) (V₁ V₂ V₃ : Type*) {κ : Type*}
    (k₁ k₂ k₃ : κ → ℕ) : Prop :=
  ∀ c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} ×
      {e₃ : Finset V₃ // e₃.card = r₃} → κ,
    ∃ (i : κ) (S₁ : Finset V₁) (S₂ : Finset V₂) (S₃ : Finset V₃),
      S₁.card = k₁ i ∧ S₂.card = k₂ i ∧ S₃.card = k₃ i ∧ IsProdMono₃ r₁ r₂ r₃ c i S₁ S₂ S₃

/-- Logical characterization of `PaperLib.Finset.IsProdHypergraphRamsey₃`. -/
@[grind =]
lemma isProdHypergraphRamsey₃_iff {r₁ r₂ r₃ : ℕ} {V₁ V₂ V₃ κ : Type*} {k₁ k₂ k₃ : κ → ℕ} :
    IsProdHypergraphRamsey₃ r₁ r₂ r₃ V₁ V₂ V₃ k₁ k₂ k₃ ↔
      ∀ c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} ×
          {e₃ : Finset V₃ // e₃.card = r₃} → κ,
        ∃ (i : κ) (S₁ : Finset V₁) (S₂ : Finset V₂) (S₃ : Finset V₃),
          S₁.card = k₁ i ∧ S₂.card = k₂ i ∧ S₃.card = k₃ i ∧
            IsProdMono₃ r₁ r₂ r₃ c i S₁ S₂ S₃ :=
  Iff.rfl

/-- Upward functoriality of `PaperLib.Finset.IsProdHypergraphRamsey₃` along embeddings. -/
theorem IsProdHypergraphRamsey₃.of_embedding {r₁ r₂ r₃ : ℕ}
    {V₁ V₁' V₂ V₂' V₃ V₃' κ : Type*} {k₁ k₂ k₃ : κ → ℕ}
    (f₁ : V₁ ↪ V₁') (f₂ : V₂ ↪ V₂') (f₃ : V₃ ↪ V₃')
    (h : IsProdHypergraphRamsey₃ r₁ r₂ r₃ V₁ V₂ V₃ k₁ k₂ k₃) :
    IsProdHypergraphRamsey₃ r₁ r₂ r₃ V₁' V₂' V₃' k₁ k₂ k₃ := by
  rw [isProdHypergraphRamsey₃_iff] at h ⊢
  intro c
  obtain ⟨i, S₁, S₂, S₃, h₁, h₂, h₃, hm⟩ := h fun p ↦
    c (⟨p.1.val.map f₁, (card_map f₁).trans p.1.property⟩,
      ⟨p.2.1.val.map f₂, (card_map f₂).trans p.2.1.property⟩,
      ⟨p.2.2.val.map f₃, (card_map f₃).trans p.2.2.property⟩)
  exact ⟨i, S₁.map f₁, S₂.map f₂, S₃.map f₃,
    (card_map f₁).trans h₁, (card_map f₂).trans h₂, (card_map f₃).trans h₃,
    hm.of_map f₁ f₂ f₃⟩

/-- Downward monotonicity of `PaperLib.Finset.IsProdHypergraphRamsey₃` in the target
cardinalities. -/
theorem IsProdHypergraphRamsey₃.mono {r₁ r₂ r₃ : ℕ} {V₁ V₂ V₃ κ : Type*}
    {k₁ k₁' k₂ k₂' k₃ k₃' : κ → ℕ}
    (h : IsProdHypergraphRamsey₃ r₁ r₂ r₃ V₁ V₂ V₃ k₁ k₂ k₃)
    (hle₁ : ∀ i, k₁' i ≤ k₁ i) (hle₂ : ∀ i, k₂' i ≤ k₂ i) (hle₃ : ∀ i, k₃' i ≤ k₃ i) :
    IsProdHypergraphRamsey₃ r₁ r₂ r₃ V₁ V₂ V₃ k₁' k₂' k₃' := by
  rw [isProdHypergraphRamsey₃_iff] at h ⊢
  intro c
  obtain ⟨i, S₁, S₂, S₃, h₁, h₂, h₃, hm⟩ := h c
  obtain ⟨T₁, hT₁S, hT₁c⟩ := exists_subset_card_eq ((hle₁ i).trans_eq h₁.symm)
  obtain ⟨T₂, hT₂S, hT₂c⟩ := exists_subset_card_eq ((hle₂ i).trans_eq h₂.symm)
  obtain ⟨T₃, hT₃S, hT₃c⟩ := exists_subset_card_eq ((hle₃ i).trans_eq h₃.symm)
  exact ⟨i, T₁, T₂, T₃, hT₁c, hT₂c, hT₃c, hm.subset hT₁S hT₂S hT₃S⟩

/-- Multicolor three-fold product uniform hypergraph Ramsey theorem: for every `r₁, r₂, r₃ : ℕ`,
finite color type `κ`, and target families `k₁, k₂, k₃ : κ → ℕ`, there exist `N₁, N₂, N₃ : ℕ`
such that `Fin N₁ × Fin N₂ × Fin N₃` arrows `(k₁, k₂, k₃)` in arity `(r₁, r₂, r₃)`. -/
theorem exists_isProdHypergraphRamsey₃ (r₁ r₂ r₃ : ℕ) {κ : Type*} [Finite κ]
    (k₁ k₂ k₃ : κ → ℕ) :
    ∃ N₁ N₂ N₃ : ℕ, IsProdHypergraphRamsey₃ r₁ r₂ r₃ (Fin N₁) (Fin N₂) (Fin N₃) k₁ k₂ k₃ := by
  classical
  obtain ⟨N₂, N₃, hN₂₃⟩ := exists_isProdHypergraphRamsey₂ r₂ r₃ k₂ k₃
  let E₂₃ := {e₂ : Finset (Fin N₂) // e₂.card = r₂} × {e₃ : Finset (Fin N₃) // e₃.card = r₃}
  let κ' := E₂₃ → κ
  let k₁' : κ' → ℕ := fun f ↦
    k₁ (isProdHypergraphRamsey₂_iff.mp hN₂₃ f).choose
  obtain ⟨N₁, hN₁⟩ := exists_isHypergraphRamsey r₁ k₁'
  refine ⟨N₁, N₂, N₃, isProdHypergraphRamsey₃_iff.mpr fun c ↦ ?_⟩
  let c₁ : {e₁ : Finset (Fin N₁) // e₁.card = r₁} → κ' := fun e₁ p ↦ c (e₁, p.1, p.2)
  obtain ⟨f, S₁, hS₁c, hS₁m⟩ := isHypergraphRamsey_iff.mp hN₁ c₁
  have hspec := (isProdHypergraphRamsey₂_iff.mp hN₂₃ f).choose_spec
  set i : κ := (isProdHypergraphRamsey₂_iff.mp hN₂₃ f).choose
  obtain ⟨S₂, S₃, hS₂c, hS₃c, hS₂₃m⟩ := hspec
  refine ⟨i, S₁, S₂, S₃, hS₁c, hS₂c, hS₃c, fun e₁ he₁ he₁S e₂ he₂ he₂S e₃ he₃ he₃S ↦ ?_⟩
  have hf : c₁ ⟨e₁, he₁⟩ = f := isUniformMono_iff.mp hS₁m e₁ he₁ he₁S
  have hce := congrFun hf (⟨e₂, he₂⟩, ⟨e₃, he₃⟩)
  exact hce.trans (isProdMono₂_iff.mp hS₂₃m e₂ he₂ he₂S e₃ he₃ he₃S)

/-- Extraction of strictly monotone coordinate order embeddings `Fin (k₁ i) ↪o V₁`,
`Fin (k₂ i) ↪o V₂`, and `Fin (k₃ i) ↪o V₃` onto a monochromatic product grid from any
`PaperLib.Finset.IsProdHypergraphRamsey₃ r₁ r₂ r₃ V₁ V₂ V₃ k₁ k₂ k₃` hypothesis over linearly
ordered host types `V₁`, `V₂`, `V₃`. -/
theorem IsProdHypergraphRamsey₃.exists_orderEmb {r₁ r₂ r₃ : ℕ}
    {V₁ V₂ V₃ κ : Type*} [LinearOrder V₁] [LinearOrder V₂] [LinearOrder V₃]
    {k₁ k₂ k₃ : κ → ℕ} (h : IsProdHypergraphRamsey₃ r₁ r₂ r₃ V₁ V₂ V₃ k₁ k₂ k₃)
    (c : {e₁ : Finset V₁ // e₁.card = r₁} × {e₂ : Finset V₂ // e₂.card = r₂} ×
      {e₃ : Finset V₃ // e₃.card = r₃} → κ) :
    ∃ (i : κ) (g₁ : Fin (k₁ i) ↪o V₁) (g₂ : Fin (k₂ i) ↪o V₂) (g₃ : Fin (k₃ i) ↪o V₃),
      ∀ (e₁ : Finset (Fin (k₁ i))) (he₁ : e₁.card = r₁)
        (e₂ : Finset (Fin (k₂ i))) (he₂ : e₂.card = r₂)
        (e₃ : Finset (Fin (k₃ i))) (he₃ : e₃.card = r₃),
        c (⟨e₁.map g₁.toEmbedding, (card_map _).trans he₁⟩,
          ⟨e₂.map g₂.toEmbedding, (card_map _).trans he₂⟩,
          ⟨e₃.map g₃.toEmbedding, (card_map _).trans he₃⟩) = i := by
  obtain ⟨i, S₁, S₂, S₃, h₁, h₂, h₃, hm⟩ := h c
  refine ⟨i, S₁.orderEmbOfFin h₁, S₂.orderEmbOfFin h₂, S₃.orderEmbOfFin h₃, ?_⟩
  intro e₁ he₁ e₂ he₂ e₃ he₃
  refine hm (e₁.map (S₁.orderEmbOfFin h₁).toEmbedding) ((card_map _).trans he₁) ?_
    (e₂.map (S₂.orderEmbOfFin h₂).toEmbedding) ((card_map _).trans he₂) ?_
    (e₃.map (S₃.orderEmbOfFin h₃).toEmbedding) ((card_map _).trans he₃) ?_
  · intro x hx
    obtain ⟨u, -, rfl⟩ := mem_map.mp hx
    exact orderEmbOfFin_mem S₁ h₁ u
  · intro y hy
    obtain ⟨v, -, rfl⟩ := mem_map.mp hy
    exact orderEmbOfFin_mem S₂ h₂ v
  · intro z hz
    obtain ⟨w, -, rfl⟩ := mem_map.mp hz
    exact orderEmbOfFin_mem S₃ h₃ w

end ProductThree

end PaperLib.Finset
