module

public import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity

/-!
# Partite Box Turán Bounds and Kővári–Sós–Turán Hypergraph Extremal Theory

This module develops combinatorial partite box containment in finite dependent Cartesian products
`(i : Fin r) → α i`, its equivalence with part-preserving and (in the equicardinal regime)
unlabelled embeddings of complete multipartite uniform hypergraphs `completeMultipartite s` into the
associated `r`-partite uniform hypergraph `partiteHypergraph E`, and the Erdős–Kővári–Sós–Turán
upper bounds for box-free subsets:

1. **Partite combinatorial boxes and `r`-partite uniform hypergraph realization**:
   `ContainsPartiteBox`, `containsPartiteBox_def`, `containsPartiteBox_iff`,
   `ContainsPartiteBox.mono`, `not_containsPartiteBox_empty`, `partiteHypergraph`,
   `partiteHypergraph_edges_def`, `mem_partiteHypergraph_edges_iff`,
   `card_edges_partiteHypergraph`, `partPreserving_isEmbed_completeMultipartite_iff`, and the
   equal-degree unlabelled embedding equivalence
   `embeds_completeMultipartite_partiteHypergraph_iff`.
2. **Erdős–Kővári–Sós–Turán `r`-partite box upper bounds**:
   the inductive homomorphism-count bound `erdos_partite_hom_count_bound`, the asymmetric
   `(k + 1)`-partite box bound `card_pow_le_of_not_containsPartiteBox`, and the equal-size
   coordinate-general and last-coordinate extremal bounds `exists_card_le_of_not_containsPartiteBox`
   and `exists_card_le_of_not_containsPartiteBox_last`.
3. **Concrete non-vacuity and sharpness witnesses**:
   positive and negative `ContainsPartiteBox` witnesses on the diagonal `diagFin2Fin3` of
   `Fin 2 → Fin 3`, together with a separation witness showing that equal part sizes
   (`∀ i j, s i = s j`) cannot be dropped from `embeds_completeMultipartite_partiteHypergraph_iff`.

## Main declarations

- `TauCeti.UniformHypergraph.ContainsPartiteBox`, `containsPartiteBox_def`,
  `containsPartiteBox_iff`, `ContainsPartiteBox.mono`, `not_containsPartiteBox_empty`
- `TauCeti.UniformHypergraph.partiteHypergraph`, `partiteHypergraph_edges_def`,
  `mem_partiteHypergraph_edges_iff`, `card_edges_partiteHypergraph`
- `TauCeti.UniformHypergraph.partPreserving_isEmbed_completeMultipartite_iff`,
  `embeds_completeMultipartite_partiteHypergraph_iff`
- `TauCeti.UniformHypergraph.erdos_partite_hom_count_bound`,
  `card_pow_le_of_not_containsPartiteBox`,
  `exists_card_le_of_not_containsPartiteBox`,
  `exists_card_le_of_not_containsPartiteBox_last`
- `TauCeti.UniformHypergraph.diagFin2Fin3`, `diagFin2Fin3_def`, `mem_diagFin2Fin3_iff`,
  `card_diagFin2Fin3`, `exists_containsPartiteBox_witness_fin2_fin3`,
  `exists_embeds_not_containsPartiteBox_witness`

## References

- P. Erdős, *On extremal problems of graphs and generalized graphs*, Israel J. Math. **2** (1964),
  183–190.
- T. Kővári, V. T. Sós, and P. Turán, *On a problem of K. Zarankiewicz*, Colloq. Math. **3**
  (1954), 50–57.
* Alexey Gordeev, *Combinatorial Nullstellensatz and Tur\'an numbers of complete $r$-partite
  $r$-uniform hypergraphs*, arXiv:2307.04447 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Partite Combinatorial Boxes and `r`-Partite Hypergraph Realization -/

/-- A subset `E : Set ((i : Fin r) → α i)` **contains a partite box** of profile `s : Fin r → ℕ`
if there exist finite subsets `A i : Finset (α i)` of sizes `#(A i) = s i` such that every
transversal `g` with `g i ∈ A i` for all `i` belongs to `E`. -/
def ContainsPartiteBox {r : ℕ} {α : Fin r → Type*}
    (E : Set ((i : Fin r) → α i)) (s : Fin r → ℕ) : Prop :=
  ∃ A : ∀ i : Fin r, Finset (α i),
    (∀ i, #(A i) = s i) ∧ ∀ g : (i : Fin r) → α i, (∀ i, g i ∈ A i) → g ∈ E

/-- Definitional unfolding of `ContainsPartiteBox E s`. -/
lemma containsPartiteBox_def {r : ℕ} {α : Fin r → Type*}
    (E : Set ((i : Fin r) → α i)) (s : Fin r → ℕ) :
    ContainsPartiteBox E s =
      (∃ A : ∀ i : Fin r, Finset (α i),
        (∀ i, #(A i) = s i) ∧ ∀ g : (i : Fin r) → α i, (∀ i, g i ∈ A i) → g ∈ E) := by
  rfl

/-- Logical characterization of `ContainsPartiteBox E s`. -/
@[simp, grind =]
lemma containsPartiteBox_iff {r : ℕ} {α : Fin r → Type*}
    (E : Set ((i : Fin r) → α i)) (s : Fin r → ℕ) :
    ContainsPartiteBox E s ↔
      ∃ A : ∀ i : Fin r, Finset (α i),
        (∀ i, #(A i) = s i) ∧ ∀ g : (i : Fin r) → α i, (∀ i, g i ∈ A i) → g ∈ E :=
  Iff.rfl

/-- Partite box containment is monotone under subset inclusion. -/
lemma ContainsPartiteBox.mono {r : ℕ} {α : Fin r → Type*}
    {E E' : Set ((i : Fin r) → α i)} {s : Fin r → ℕ}
    (hsub : E ⊆ E') (hE : ContainsPartiteBox E s) : ContainsPartiteBox E' s := by
  rcases (containsPartiteBox_iff E s).mp hE with ⟨A, hcard, hmem⟩
  exact (containsPartiteBox_iff E' s).mpr ⟨A, hcard, fun g hg ↦ hsub (hmem g hg)⟩

/-- When every part size `s i` is strictly positive, the empty set contains no `s`-box. -/
lemma not_containsPartiteBox_empty {r : ℕ} {α : Fin r → Type*} {s : Fin r → ℕ}
    (hs : ∀ i, 0 < s i) : ¬ ContainsPartiteBox (∅ : Set ((i : Fin r) → α i)) s := by
  rw [containsPartiteBox_iff]
  rintro ⟨A, hcard, hmem⟩
  have hne : ∀ i, (A i).Nonempty := fun i ↦ Finset.card_pos.mp (hcard i ▸ hs i)
  exact hmem (fun i ↦ (hne i).choose) (fun i ↦ (hne i).choose_spec)

private lemma partiteEdge_injective {r : ℕ} {α : Fin r → Type*} [∀ i, DecidableEq (α i)] :
    Function.Injective
      (fun g : (i : Fin r) → α i ↦ Finset.univ.image fun i ↦ (⟨i, g i⟩ : Σ i, α i)) := by
  intro g₁ g₂ h
  dsimp only at h
  funext i
  have hmem : (⟨i, g₁ i⟩ : Σ j, α j) ∈
      Finset.univ.image (fun j ↦ (⟨j, g₂ j⟩ : Σ j, α j)) := by
    rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
  injection hj with hji hval
  subst hji
  exact eq_of_heq hval.symm

/-- The canonical `r`-partite `r`-uniform hypergraph on `Σ i : Fin r, α i` associated with a finite
set of transversals `E : Finset ((i : Fin r) → α i)`. -/
def partiteHypergraph {r : ℕ} {α : Fin r → Type*} [∀ i, DecidableEq (α i)]
    (E : Finset ((i : Fin r) → α i)) : UniformHypergraph r (Σ i : Fin r, α i) where
  edges := E.image fun g ↦ Finset.univ.image fun i ↦ ⟨i, g i⟩
  edge_card := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨g, -, rfl⟩
    rw [Finset.card_image_of_injective _ (fun i j hij ↦ by injection hij), Finset.card_fin]

/-- Definitional unfolding of `(partiteHypergraph E).edges`. -/
lemma partiteHypergraph_edges_def {r : ℕ} {α : Fin r → Type*} [∀ i, DecidableEq (α i)]
    (E : Finset ((i : Fin r) → α i)) :
    (partiteHypergraph E).edges = E.image fun g ↦ Finset.univ.image fun i ↦ ⟨i, g i⟩ := by
  rfl

/-- Membership characterization for hyperedges of `partiteHypergraph E`. -/
@[simp, grind =]
lemma mem_partiteHypergraph_edges_iff {r : ℕ} {α : Fin r → Type*} [∀ i, DecidableEq (α i)]
    (E : Finset ((i : Fin r) → α i)) {e : Finset (Σ i : Fin r, α i)} :
    e ∈ (partiteHypergraph E).edges ↔
      ∃ g ∈ E, Finset.univ.image (fun i ↦ (⟨i, g i⟩ : Σ i, α i)) = e := by
  simp [partiteHypergraph_edges_def]

/-- The `r`-partite hypergraph `partiteHypergraph E` has exactly `#E` hyperedges. -/
@[simp, grind =]
theorem card_edges_partiteHypergraph {r : ℕ} {α : Fin r → Type*} [∀ i, DecidableEq (α i)]
    (E : Finset ((i : Fin r) → α i)) : #(partiteHypergraph E).edges = #E := by
  rw [partiteHypergraph_edges_def, Finset.card_image_of_injective _ partiteEdge_injective]

/-- **Part-preserving embedding equivalence**: `E` contains an `s`-box iff there exists a
part-preserving embedding of `completeMultipartite s` into `partiteHypergraph E`. -/
theorem partPreserving_isEmbed_completeMultipartite_iff {r : ℕ} {α : Fin r → Type*}
    [∀ i, DecidableEq (α i)] (E : Finset ((i : Fin r) → α i)) (s : Fin r → ℕ) :
    (∃ φ : (Σ i : Fin r, Fin (s i)) → (Σ i : Fin r, α i),
      (completeMultipartite s).IsEmbed (partiteHypergraph E) φ ∧
      ∀ i j, (φ ⟨i, j⟩).1 = i) ↔
    ContainsPartiteBox (E : Set ((i : Fin r) → α i)) s := by
  classical
  constructor
  · rintro ⟨φ, hφ, hpart⟩
    rcases isEmbed_iff.mp hφ with ⟨hinj, hhom⟩
    let ψ (i : Fin r) (j : Fin (s i)) : α i := cast (congrArg α (hpart i j)) (φ ⟨i, j⟩).2
    have hψ_eq : ∀ i j, (⟨i, ψ i j⟩ : Σ k, α k) = φ ⟨i, j⟩ := fun i j ↦
      Sigma.ext (hpart i j).symm (cast_heq (congrArg α (hpart i j)) (φ ⟨i, j⟩).2)
    have hψ_inj : ∀ i, Function.Injective (ψ i) := fun i j₁ j₂ h ↦ by
      have hφ_eq : φ ⟨i, j₁⟩ = φ ⟨i, j₂⟩ := by
        rw [← hψ_eq i j₁, ← hψ_eq i j₂, h]
      exact eq_of_heq (Sigma.mk.inj_iff.mp (hinj hφ_eq)).2
    refine (containsPartiteBox_iff (E : Set _) s).mpr ⟨fun i ↦ univ.image (ψ i), ?_, ?_⟩
    · intro i
      rw [card_image_of_injective _ (hψ_inj i), card_univ, Fintype.card_fin]
    · intro g hg
      choose k hk using fun i ↦ mem_image.mp (hg i)
      let e : Finset (Σ i : Fin r, Fin (s i)) := univ.image fun i ↦ ⟨i, k i⟩
      have he_mem : e ∈ (completeMultipartite s).edges :=
        (mem_completeMultipartite_edges_iff s).mpr ⟨k, rfl⟩
      have himg := (isHom_iff.mp hhom) e he_mem
      have himg_eq : e.image φ = univ.image fun i ↦ (⟨i, g i⟩ : Σ j, α j) := by
        dsimp only [e]
        rw [Finset.image_image]
        congr 1
        funext i
        dsimp only [Function.comp_def]
        rw [← hψ_eq i (k i), (hk i).2]
      rw [himg_eq, mem_partiteHypergraph_edges_iff] at himg
      rcases himg with ⟨g', hg'E, hg'eq⟩
      exact (partiteEdge_injective hg'eq) ▸ hg'E
  · intro hbox
    rw [containsPartiteBox_iff] at hbox
    rcases hbox with ⟨A, hcard, hmem⟩
    let eqv : ∀ i : Fin r, Fin (s i) ≃ A i := fun i ↦ (A i).equivFinOfCardEq (hcard i) |>.symm
    let φ : (Σ i : Fin r, Fin (s i)) → (Σ i : Fin r, α i) := fun p ↦ ⟨p.1, (eqv p.1 p.2).val⟩
    refine ⟨φ, isEmbed_iff.mpr ⟨?_, isHom_iff.mpr fun e he ↦ ?_⟩, fun _ _ ↦ rfl⟩
    · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      injection h with hi hval
      subst hi
      have hsub : (eqv i₁ j₁ : α i₁) = (eqv i₁ j₂ : α i₁) := eq_of_heq hval
      exact Sigma.ext rfl (heq_of_eq ((eqv i₁).injective (Subtype.ext hsub)))
    · rcases (mem_completeMultipartite_edges_iff s).mp he with ⟨g, rfl⟩
      let g' : (i : Fin r) → α i := fun i ↦ (eqv i (g i)).val
      have hg'E : g' ∈ E := hmem g' fun i ↦ (eqv i (g i)).property
      rw [Finset.image_image, mem_partiteHypergraph_edges_iff]
      exact ⟨g', hg'E, rfl⟩

private lemma fst_const_of_isEmbed_completeMultipartite {r : ℕ} {α : Fin r → Type*}
    [∀ i, DecidableEq (α i)] {E : Finset ((i : Fin r) → α i)} {s : Fin r → ℕ}
    (hs : ∀ i, 0 < s i) {φ : (Σ i : Fin r, Fin (s i)) → (Σ i : Fin r, α i)}
    (hφ : (completeMultipartite s).IsEmbed (partiteHypergraph E) φ) (i : Fin r)
    (j₁ j₂ : Fin (s i)) :
    (φ ⟨i, j₁⟩).1 = (φ ⟨i, j₂⟩).1 := by
  classical
  rcases isEmbed_iff.mp hφ with ⟨hinj, hhom⟩
  let S : Finset (Fin r) := (univ.erase i).image fun k ↦ (φ ⟨k, ⟨0, hs k⟩⟩).1
  have hclaim : ∀ j : Fin (s i),
      #S = r - 1 ∧ (φ ⟨i, j⟩).1 ∉ S := fun j ↦ by
    let g : (k : Fin r) → Fin (s k) := fun k ↦ if h : k = i then h ▸ j else ⟨0, hs k⟩
    have he_mem : (univ.image fun k ↦ (⟨k, g k⟩ : Σ k, Fin (s k))) ∈
        (completeMultipartite s).edges := (mem_completeMultipartite_edges_iff s).mpr ⟨g, rfl⟩
    have himg := (isHom_iff.mp hhom) _ he_mem
    rw [Finset.image_image, mem_partiteHypergraph_edges_iff] at himg
    rcases himg with ⟨h, -, heq_img⟩
    have hfst_inj : Function.Injective fun k ↦ (φ ⟨k, g k⟩).1 := by
      intro k₁ k₂ hfst
      have hmem1 : φ ⟨k₁, g k₁⟩ ∈ univ.image fun a ↦ (⟨a, h a⟩ : Σ a, α a) := by
        rw [heq_img]; exact mem_image_of_mem _ (mem_univ k₁)
      have hmem2 : φ ⟨k₂, g k₂⟩ ∈ univ.image fun a ↦ (⟨a, h a⟩ : Σ a, α a) := by
        rw [heq_img]; exact mem_image_of_mem _ (mem_univ k₂)
      rcases mem_image.mp hmem1 with ⟨a₁, -, ha₁⟩
      rcases mem_image.mp hmem2 with ⟨a₂, -, ha₂⟩
      have ha_eq : a₁ = a₂ := by
        have h1 : (φ ⟨k₁, g k₁⟩).1 = a₁ := by rw [← ha₁]
        have h2 : (φ ⟨k₂, g k₂⟩).1 = a₂ := by rw [← ha₂]
        exact h1.symm.trans (hfst.trans h2)
      subst ha_eq
      have hφ_eq : φ ⟨k₁, g k₁⟩ = φ ⟨k₂, g k₂⟩ := ha₁.symm.trans ha₂
      exact congrArg Sigma.fst (hinj hφ_eq)
    have hS_inj : Set.InjOn (fun k ↦ (φ ⟨k, ⟨0, hs k⟩⟩).1) (univ.erase i) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hne1 : k₁ ≠ i := (mem_erase.mp hk₁).1
      have hne2 : k₂ ≠ i := (mem_erase.mp hk₂).1
      exact hfst_inj (by simpa [g, hne1, hne2] using heq)
    refine ⟨?_, ?_⟩
    · rw [card_image_of_injOn hS_inj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    · intro hmemS
      rcases mem_image.mp hmemS with ⟨k, hk, hkfst⟩
      have hne : k ≠ i := (mem_erase.mp hk).1
      have hfst : (φ ⟨k, g k⟩).1 = (φ ⟨i, g i⟩).1 := by
        simpa [g, hne] using hkfst
      exact hne (hfst_inj hfst)
  obtain ⟨hScard, hj₁⟩ := hclaim j₁
  obtain ⟨-, hj₂⟩ := hclaim j₂
  have hins : insert (φ ⟨i, j₁⟩).1 S = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_insert_of_notMem hj₁, hScard, card_univ, Fintype.card_fin]
    have hr : 1 ≤ r := Nat.pos_of_ne_zero (Fin.pos i).ne'
    omega
  have hmem_ins : (φ ⟨i, j₂⟩).1 ∈ insert (φ ⟨i, j₁⟩).1 S := hins ▸ mem_univ _
  rcases mem_insert.mp hmem_ins with hEq | hS
  · exact hEq.symm
  · exact absurd hS hj₂

private lemma fin_val_congr {ι : Type*} {s : ι → ℕ} (g : (k : ι) → Fin (s k))
    {a b : ι} (h : a = b) : (g a).val = (g b).val := by
  subst h; rfl

/-- **Equicardinal unlabelled embedding equivalence**: when all part sizes are equal and positive
(`∀ i, 0 < s i` and `∀ i j, s i = s j`), `completeMultipartite s` embeds into
`partiteHypergraph E` (without assuming part preservation) iff `E` contains an `s`-box. -/
theorem embeds_completeMultipartite_partiteHypergraph_iff {r : ℕ} {α : Fin r → Type*}
    [∀ i, DecidableEq (α i)] {E : Finset ((i : Fin r) → α i)} {s : Fin r → ℕ}
    (hs : ∀ i, 0 < s i) (hconst : ∀ i j, s i = s j) :
    (completeMultipartite s).Embeds (partiteHypergraph E) ↔
      ContainsPartiteBox (E : Set ((i : Fin r) → α i)) s := by
  constructor
  · intro hemb
    rcases embeds_iff.mp hemb with ⟨φ, hφ⟩
    have hconst_fst : ∀ i j, (φ ⟨i, j⟩).1 = (φ ⟨i, ⟨0, hs i⟩⟩).1 :=
      fun i j ↦ fst_const_of_isEmbed_completeMultipartite hs hφ i j ⟨0, hs i⟩
    let σ₀ : Fin r → Fin r := fun i ↦ (φ ⟨i, ⟨0, hs i⟩⟩).1
    have hσ₀_inj : Function.Injective σ₀ := by
      rcases isEmbed_iff.mp hφ with ⟨hinj, hhom⟩
      let g : (i : Fin r) → Fin (s i) := fun i ↦ ⟨0, hs i⟩
      have he_mem : (univ.image fun k ↦ (⟨k, g k⟩ : Σ k, Fin (s k))) ∈
          (completeMultipartite s).edges := (mem_completeMultipartite_edges_iff s).mpr ⟨g, rfl⟩
      have himg := (isHom_iff.mp hhom) _ he_mem
      rw [Finset.image_image, mem_partiteHypergraph_edges_iff] at himg
      rcases himg with ⟨h, -, heq_img⟩
      intro k₁ k₂ hfst
      have hmem1 : φ ⟨k₁, g k₁⟩ ∈ univ.image fun a ↦ (⟨a, h a⟩ : Σ a, α a) := by
        rw [heq_img]; exact mem_image_of_mem _ (mem_univ k₁)
      have hmem2 : φ ⟨k₂, g k₂⟩ ∈ univ.image fun a ↦ (⟨a, h a⟩ : Σ a, α a) := by
        rw [heq_img]; exact mem_image_of_mem _ (mem_univ k₂)
      rcases mem_image.mp hmem1 with ⟨a₁, -, ha₁⟩
      rcases mem_image.mp hmem2 with ⟨a₂, -, ha₂⟩
      have ha_eq : a₁ = a₂ := by
        have h1 : σ₀ k₁ = a₁ := by dsimp only [σ₀]; rw [← ha₁]
        have h2 : σ₀ k₂ = a₂ := by dsimp only [σ₀]; rw [← ha₂]
        exact h1.symm.trans (hfst.trans h2)
      subst ha_eq
      exact congrArg Sigma.fst (hinj (ha₁.symm.trans ha₂))
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hσ₀_inj)
    let τ : (Σ i : Fin r, Fin (s i)) → (Σ i : Fin r, Fin (s i)) :=
      fun p ↦ ⟨σ.symm p.1, Fin.cast (hconst p.1 (σ.symm p.1)) p.2⟩
    have hτ_inj : Function.Injective τ := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      have hi : σ.symm i₁ = σ.symm i₂ := congrArg Sigma.fst h
      have hi' : i₁ = i₂ := σ.symm.injective hi
      subst hi'
      have hval := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact Sigma.ext rfl (heq_of_eq (Fin.cast_injective _ hval))
    have hτ_hom : (completeMultipartite s).IsHom (completeMultipartite s) τ := by
      rw [isHom_iff]
      intro e he
      rcases (mem_completeMultipartite_edges_iff s).mp he with ⟨g, rfl⟩
      let g' : (k : Fin r) → Fin (s k) := fun k ↦ Fin.cast (hconst (σ k) k) (g (σ k))
      rw [Finset.image_image, mem_completeMultipartite_edges_iff]
      refine ⟨g', Finset.ext fun x ↦ ?_⟩
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨σ k, ?_⟩
        dsimp only [Function.comp_def, τ, g']
        apply Sigma.ext (σ.symm_apply_apply k)
        exact (Fin.heq_ext_iff (congrArg s (σ.symm_apply_apply k))).mpr rfl
      · rintro ⟨i, rfl⟩
        refine ⟨σ.symm i, ?_⟩
        dsimp only [Function.comp_def, τ, g']
        congr 1
        ext
        exact fin_val_congr g (σ.apply_symm_apply i)
    have hτ_emb : (completeMultipartite s).IsEmbed (completeMultipartite s) τ :=
      isEmbed_iff.mpr ⟨hτ_inj, hτ_hom⟩
    refine (partPreserving_isEmbed_completeMultipartite_iff E s).mp ⟨φ ∘ τ, hφ.comp hτ_emb, ?_⟩
    intro i j
    change (φ ⟨σ.symm i, Fin.cast (hconst i (σ.symm i)) j⟩).1 = i
    rw [hconst_fst]
    exact σ.apply_symm_apply i
  · intro hbox
    rcases (partPreserving_isEmbed_completeMultipartite_iff E s).mpr hbox with ⟨φ, hφ, -⟩
    exact hφ.embeds

/-! ### 2. Erdős–Kővári–Sós–Turán `r`-Partite Box Upper Bounds -/

private lemma pow_sum_le_card_pow_mul_sum_pow {β : Type*} (S : Finset β) (f : β → ℝ) (m : ℕ)
    (hm : 1 ≤ m) (hf : ∀ a ∈ S, 0 ≤ f a) :
    (∑ a ∈ S, f a) ^ m ≤ (S.card : ℝ) ^ (m - 1) * ∑ a ∈ S, (f a) ^ m := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [zero_pow (by omega : m ≠ 0)]
  · have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    have hconv := Real.pow_arith_mean_le_arith_mean_pow S (fun _ ↦ (S.card : ℝ)⁻¹) f
      (fun _ _ ↦ by positivity)
      (by simp [nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
      (fun a ha ↦ hf a ha) m
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ (S.card : ℝ) ^ m)
    have h1 : (S.card : ℝ) ^ m * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, f a) ^ m = (∑ a ∈ S, f a) ^ m := by
      rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]
    have hpow : (S.card : ℝ) ^ m = (S.card : ℝ) ^ (m - 1) * (S.card : ℝ) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ]
    have h2 : (S.card : ℝ) ^ m * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, (f a) ^ m) =
        (S.card : ℝ) ^ (m - 1) * ∑ a ∈ S, (f a) ^ m := by
      rw [hpow, ← mul_assoc, mul_assoc ((S.card : ℝ) ^ (m - 1)), mul_inv_cancel₀ hcard.ne', mul_one]
    linarith

private lemma sum_card_lastCases_filter {k' : ℕ} {α : Fin (k' + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (J : Finset ((i : Fin (k' + 1)) → α i)) :
    ∑ v : α (Fin.last k'),
        (univ.filter fun u : (i : Fin k') → α i.castSucc ↦
          Fin.lastCases (motive := α) v u ∈ J).card =
      J.card := by
  rw [← Finset.card_sigma]
  refine Finset.card_nbij (fun p ↦ Fin.lastCases (motive := α) p.1 p.2) ?_ ?_ ?_
  · intro p hp
    rw [mem_coe, mem_sigma] at hp
    exact mem_coe.mpr (mem_filter.mp hp.2).2
  · intro p₁ _ p₂ _ h
    have hlast : p₁.1 = p₂.1 := by simpa [Fin.lastCases_last] using congrFun h (Fin.last k')
    have hinit : p₁.2 = p₂.2 := by
      funext i; simpa [Fin.lastCases_castSucc] using congrFun h i.castSucc
    exact Sigma.ext hlast (heq_of_eq hinit)
  · intro w hw
    rw [mem_coe] at hw
    have hrec : Fin.lastCases (motive := α) (w (Fin.last k')) (fun i ↦ w i.castSucc) = w := by
      funext i
      induction i using Fin.lastCases <;> simp
    refine ⟨⟨w (Fin.last k'), fun i ↦ w i.castSucc⟩, ?_, hrec⟩
    rw [mem_coe, mem_sigma]
    exact ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by rwa [hrec]⟩⟩

private lemma sum_pow_deg_eq_card_partite_hom_succ {k' : ℕ} {α : Fin (k' + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (t' : Fin (k' + 1) → ℕ)
    (J : Finset ((i : Fin (k' + 1)) → α i)) :
    let α₀ : Fin k' → Type _ := fun i ↦ α i.castSucc
    let t₀ : Fin k' → ℕ := fun i ↦ t' i.castSucc
    let L : α (Fin.last k') → Finset ((i : Fin k') → α₀ i) :=
      fun v ↦ univ.filter fun u ↦ Fin.lastCases (motive := α) v u ∈ J
    let isHom₀ (J₀ : Finset ((i : Fin k') → α₀ i))
        (x : ∀ i : Fin k', Fin (t₀ i) → α₀ i) : Prop :=
      ∀ g : ∀ i : Fin k', Fin (t₀ i), (fun i ↦ x i (g i)) ∈ J₀
    let isHom₁ (φ : ∀ i : Fin (k' + 1), Fin (t' i) → α i) : Prop :=
      ∀ g : ∀ i : Fin (k' + 1), Fin (t' i), (fun i ↦ φ i (g i)) ∈ J
    ∑ x : ∀ i : Fin k', Fin (t₀ i) → α₀ i,
        ((univ.filter fun v : α (Fin.last k') ↦ isHom₀ (L v) x).card) ^ t' (Fin.last k') =
      (univ.filter isHom₁).card := by
  intro α₀ t₀ L isHom₀ isHom₁
  let t_last := t' (Fin.last k')
  let X := ∀ i : Fin k', Fin (t₀ i) → α₀ i
  let d : X → ℕ := fun x ↦ (univ.filter fun v : α (Fin.last k') ↦ isHom₀ (L v) x).card
  let combine (x : X) (y : Fin t_last → α (Fin.last k')) :
      ∀ i : Fin (k' + 1), Fin (t' i) → α i :=
    Fin.lastCases (motive := fun i ↦ Fin (t' i) → α i) y x
  have hcombine_iff : ∀ (x : X) (y : Fin t_last → α (Fin.last k')),
      isHom₁ (combine x y) ↔ ∀ j : Fin t_last, isHom₀ (L (y j)) x := by
    intro x y
    constructor
    · intro h j g'
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      let g : ∀ i : Fin (k' + 1), Fin (t' i) :=
        Fin.lastCases (motive := fun i ↦ Fin (t' i)) j g'
      convert h g using 1
      funext i
      induction i using Fin.lastCases <;> simp [combine, g]
    · intro h g
      have hg := (mem_filter.mp (h (g (Fin.last k')) (fun i ↦ g i.castSucc))).2
      convert hg using 1
      funext i
      induction i using Fin.lastCases <;> simp [combine]
  have hfiber : ∀ x : X,
      (d x) ^ t_last =
        (univ.filter fun y : Fin t_last → α (Fin.last k') ↦
          ∀ j, isHom₀ (L (y j)) x).card := by
    intro x
    let Sx : Finset (α (Fin.last k')) := univ.filter fun v ↦ isHom₀ (L v) x
    have hpi : (Fintype.piFinset (fun _ : Fin t_last ↦ Sx)).card = (d x) ^ t_last := by
      simp [Fintype.card_piFinset, Sx, d]
    rw [← hpi]
    congr 1; ext y; simp [Sx]
  change ∑ x : X, (d x) ^ t_last = _
  simp_rw [hfiber]
  rw [← Finset.card_sigma]
  refine Finset.card_nbij (fun p ↦ combine p.1 p.2) ?_ ?_ ?_
  · intro p hp
    rw [mem_coe, mem_sigma] at hp
    rw [mem_coe, mem_filter]
    exact ⟨mem_univ _, (hcombine_iff p.1 p.2).mpr (mem_filter.mp hp.2).2⟩
  · intro p₁ _ p₂ _ h
    have hx : p₁.1 = p₂.1 := by
      funext i j; simpa [combine] using congrFun (congrFun h i.castSucc) j
    have hy : p₁.2 = p₂.2 := by
      funext j; simpa [combine] using congrFun (congrFun h (Fin.last k')) j
    exact Sigma.ext hx (heq_of_eq hy)
  · intro φ hφ
    rw [mem_coe] at hφ
    let x : X := fun i ↦ φ i.castSucc
    let y : Fin t_last → α (Fin.last k') := φ (Fin.last k')
    have heq : combine x y = φ := by
      funext i
      induction i using Fin.lastCases <;> simp [combine, x, y]
    refine ⟨⟨x, y⟩, ?_, heq⟩
    rw [mem_coe, mem_sigma]
    refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact (hcombine_iff x y).mp (heq.symm ▸ (mem_filter.mp hφ).2)

/-- **Inductive homomorphism-count lower bound** for `k'`-partite subsets
`J : Finset ((i : Fin k') → α i)` on nonempty finite vertex parts `α i`:
`(#J) ^ (∏ i, t' i) * (∏ i, |α i| ^ t' i) ≤ |Hom_{t'}(J)| * (∏ i, |α i|) ^ (∏ i, t' i)`. -/
theorem erdos_partite_hom_count_bound (k' : ℕ) {α : Fin k' → Type*}
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] [∀ i, DecidableEq (α i)]
    (t' : Fin k' → ℕ) (ht' : ∀ i, 0 < t' i) (J : Finset ((i : Fin k') → α i)) :
    (#J : ℝ) ^ (∏ i : Fin k', t' i) *
        (∏ i : Fin k', (Fintype.card (α i) : ℝ) ^ t' i) ≤
      ((univ.filter fun φ : ∀ i : Fin k', Fin (t' i) → α i ↦
          ∀ g : ∀ i : Fin k', Fin (t' i), (fun i ↦ φ i (g i)) ∈ J).card : ℝ) *
        (∏ i : Fin k', (Fintype.card (α i) : ℝ)) ^ (∏ i : Fin k', t' i) := by
  induction k' with
  | zero =>
    simp only [Fin.prod_univ_zero, pow_one, mul_one]
    exact_mod_cast Finset.card_le_card_of_injOn
      (fun _ : ∀ i : Fin 0, α i ↦ fun i : Fin 0 ↦ Fin.elim0 i)
      (fun v hv ↦ by
        rw [mem_coe] at hv ⊢
        rw [mem_filter]
        refine ⟨mem_univ _, fun g ↦ ?_⟩
        convert hv using 1)
      (fun v₁ _ v₂ _ _ ↦ Subsingleton.elim v₁ v₂)
  | succ k' ih =>
    let α₀ : Fin k' → Type _ := fun i ↦ α i.castSucc
    let t₀ : Fin k' → ℕ := fun i ↦ t' i.castSucc
    have ht₀ : ∀ i, 0 < t₀ i := fun i ↦ ht' i.castSucc
    let t_last : ℕ := t' (Fin.last k')
    have ht_last : 0 < t_last := ht' (Fin.last k')
    let π₀ : ℕ := ∏ i : Fin k', t₀ i
    have hπ₀ : 1 ≤ π₀ := Finset.one_le_prod fun i _ ↦ ht₀ i
    let N₀ : ℝ := ∏ i : Fin k', (Fintype.card (α₀ i) : ℝ)
    let M₀ : ℝ := ∏ i : Fin k', (Fintype.card (α₀ i) : ℝ) ^ t₀ i
    let n_last : ℕ := Fintype.card (α (Fin.last k'))
    have hn_last_pos : (0 : ℝ) < (n_last : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hM₀_pos : 0 < M₀ := Finset.prod_pos fun i _ ↦ by positivity
    rw [Fin.prod_univ_castSucc t',
      Fin.prod_univ_castSucc (fun i ↦ (Fintype.card (α i) : ℝ) ^ t' i),
      Fin.prod_univ_castSucc (fun i ↦ (Fintype.card (α i) : ℝ))]
    change (#J : ℝ) ^ (π₀ * t_last) * (M₀ * (n_last : ℝ) ^ t_last) ≤
      _ * (N₀ * (n_last : ℝ)) ^ (π₀ * t_last)
    let L : α (Fin.last k') → Finset ((i : Fin k') → α₀ i) :=
      fun v ↦ univ.filter fun u ↦ Fin.lastCases (motive := α) v u ∈ J
    have hsum_L : ∑ v : α (Fin.last k'), (L v).card = J.card := sum_card_lastCases_filter J
    let isHom₀ (J₀ : Finset ((i : Fin k') → α₀ i))
        (x : ∀ i : Fin k', Fin (t₀ i) → α₀ i) : Prop :=
      ∀ g : ∀ i : Fin k', Fin (t₀ i), (fun i ↦ x i (g i)) ∈ J₀
    let isHom₁ (φ : ∀ i : Fin (k' + 1), Fin (t' i) → α i) : Prop :=
      ∀ g : ∀ i : Fin (k' + 1), Fin (t' i), (fun i ↦ φ i (g i)) ∈ J
    let X := ∀ i : Fin k', Fin (t₀ i) → α₀ i
    have hcard_X : (Fintype.card X : ℝ) = M₀ := by
      simp [Fintype.card_pi, X, M₀]
    let d : X → ℕ := fun x ↦ (univ.filter fun v : α (Fin.last k') ↦ isHom₀ (L v) x).card
    have hsum_d : ∑ x : X, (d x : ℝ) =
        ∑ v : α (Fin.last k'), ((univ.filter (isHom₀ (L v))).card : ℝ) := by
      norm_cast
      simp only [d, card_filter]
      exact Finset.sum_comm
    have hhom_succ : ∑ x : X, (d x) ^ t_last = (univ.filter isHom₁).card :=
      sum_pow_deg_eq_card_partite_hom_succ t' J
    have hstep1 : (#J : ℝ) ^ π₀ ≤
        (n_last : ℝ) ^ (π₀ - 1) * ∑ v : α (Fin.last k'), ((L v).card : ℝ) ^ π₀ := by
      have h := pow_sum_le_card_pow_mul_sum_pow univ
        (fun v : α (Fin.last k') ↦ ((L v).card : ℝ)) π₀ hπ₀ (fun _ _ ↦ by positivity)
      simpa [n_last, ← Nat.cast_sum, hsum_L] using h
    have hstep2 : (∑ v : α (Fin.last k'), ((L v).card : ℝ) ^ π₀) * M₀ ≤
        (∑ x : X, (d x : ℝ)) * N₀ ^ π₀ := by
      rw [Finset.sum_mul, hsum_d, Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ ↦ ih t₀ ht₀ (L v)
    have hstep3 : (#J : ℝ) ^ π₀ * M₀ ≤
        (n_last : ℝ) ^ (π₀ - 1) * N₀ ^ π₀ * ∑ x : X, (d x : ℝ) := by
      calc (#J : ℝ) ^ π₀ * M₀
          ≤ ((n_last : ℝ) ^ (π₀ - 1) * ∑ v, ((L v).card : ℝ) ^ π₀) * M₀ := by gcongr
        _ = (n_last : ℝ) ^ (π₀ - 1) * ((∑ v, ((L v).card : ℝ) ^ π₀) * M₀) := by ring
        _ ≤ (n_last : ℝ) ^ (π₀ - 1) * ((∑ x : X, (d x : ℝ)) * N₀ ^ π₀) := by gcongr
        _ = (n_last : ℝ) ^ (π₀ - 1) * N₀ ^ π₀ * ∑ x : X, (d x : ℝ) := by ring
    have hstep4 : (∑ x : X, (d x : ℝ)) ^ t_last ≤
        M₀ ^ (t_last - 1) * ((univ.filter isHom₁).card : ℝ) := by
      have h := pow_sum_le_card_pow_mul_sum_pow univ (fun x : X ↦ (d x : ℝ)) t_last ht_last
        (fun _ _ ↦ by positivity)
      rw [Finset.card_univ, hcard_X] at h
      have hsum_cast : ∑ x : X, (d x : ℝ) ^ t_last = ((univ.filter isHom₁).card : ℝ) := by
        exact_mod_cast hhom_succ
      rwa [hsum_cast] at h
    have hstep5 : ((#J : ℝ) ^ π₀ * M₀) ^ t_last * (n_last : ℝ) ^ t_last ≤
        ((n_last : ℝ) ^ (π₀ - 1) * N₀ ^ π₀ * ∑ x : X, (d x : ℝ)) ^ t_last *
          (n_last : ℝ) ^ t_last :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hstep3 t_last) (by positivity)
    have hlhs : ((#J : ℝ) ^ π₀ * M₀) ^ t_last * (n_last : ℝ) ^ t_last =
        M₀ ^ (t_last - 1) * ((#J : ℝ) ^ (π₀ * t_last) * (M₀ * (n_last : ℝ) ^ t_last)) := by
      have hM_pow : M₀ ^ t_last = M₀ ^ (t_last - 1) * M₀ := by
        conv_lhs => rw [show t_last = (t_last - 1) + 1 by omega]
        rw [pow_succ]
      rw [mul_pow, ← pow_mul, hM_pow]
      ring
    have hrhs_le : ((n_last : ℝ) ^ (π₀ - 1) * N₀ ^ π₀ * ∑ x : X, (d x : ℝ)) ^ t_last *
          (n_last : ℝ) ^ t_last ≤
        M₀ ^ (t_last - 1) *
          (((univ.filter isHom₁).card : ℝ) * (N₀ * (n_last : ℝ)) ^ (π₀ * t_last)) := by
      have hpow_n : ((n_last : ℝ) ^ (π₀ - 1)) ^ t_last * (n_last : ℝ) ^ t_last =
          (n_last : ℝ) ^ (π₀ * t_last) := by
        rw [← pow_mul, ← pow_add, show (π₀ - 1) * t_last + t_last = π₀ * t_last by
          calc (π₀ - 1) * t_last + t_last = ((π₀ - 1) + 1) * t_last := by ring
            _ = π₀ * t_last := by rw [Nat.sub_add_cancel hπ₀]]
      calc ((n_last : ℝ) ^ (π₀ - 1) * N₀ ^ π₀ * ∑ x : X, (d x : ℝ)) ^ t_last *
            (n_last : ℝ) ^ t_last
          = ((n_last : ℝ) ^ (π₀ - 1)) ^ t_last * (n_last : ℝ) ^ t_last * (N₀ ^ π₀) ^ t_last *
              (∑ x : X, (d x : ℝ)) ^ t_last := by
            rw [mul_pow, mul_pow]; ring
        _ = (n_last : ℝ) ^ (π₀ * t_last) * N₀ ^ (π₀ * t_last) * (∑ x : X, (d x : ℝ)) ^ t_last := by
            rw [hpow_n, ← pow_mul]
        _ ≤ (n_last : ℝ) ^ (π₀ * t_last) * N₀ ^ (π₀ * t_last) *
              (M₀ ^ (t_last - 1) * ((univ.filter isHom₁).card : ℝ)) := by gcongr
        _ = M₀ ^ (t_last - 1) *
              (((univ.filter isHom₁).card : ℝ) * (N₀ * (n_last : ℝ)) ^ (π₀ * t_last)) := by
            rw [mul_pow]; ring
    exact le_of_mul_le_mul_left (hlhs.symm ▸ hstep5.trans hrhs_le) (by positivity)

private lemma card_not_injective_le {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] :
    (univ.filter fun φ : A → B ↦ ¬ Function.Injective φ).card ≤
      (Fintype.card A) ^ 2 * (Fintype.card B) ^ (Fintype.card A - 1) := by
  let Pairs : Finset (A × A) := univ.filter fun p ↦ p.1 ≠ p.2
  let Sp : A × A → Finset (A → B) := fun p ↦ univ.filter fun φ ↦ φ p.1 = φ p.2
  have hsub : (univ.filter fun φ : A → B ↦ ¬ Function.Injective φ) ⊆ Pairs.biUnion Sp := by
    intro φ hφ
    rw [mem_filter] at hφ
    rw [Function.Injective] at hφ
    push Not at hφ
    obtain ⟨a, b, hab_eq, hab_ne⟩ := hφ.2
    exact mem_biUnion.mpr ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hab_ne⟩,
      mem_filter.mpr ⟨mem_univ _, hab_eq⟩⟩
  have hSp_card : ∀ p ∈ Pairs, (Sp p).card ≤ (Fintype.card B) ^ (Fintype.card A - 1) := by
    intro p hp
    rw [mem_filter] at hp
    let rest (φ : A → B) : {x : A // x ≠ p.2} → B := fun x ↦ φ x.val
    have hinj : Set.InjOn rest (Sp p) := by
      intro φ₁ hφ₁ φ₂ hφ₂ h
      rw [mem_coe, mem_filter] at hφ₁ hφ₂
      funext x
      by_cases hx : x = p.2
      · rw [hx, ← hφ₁.2, ← hφ₂.2]; exact congrFun h ⟨p.1, hp.2⟩
      · exact congrFun h ⟨x, hx⟩
    have hcard_sub : Fintype.card ({x : A // x ≠ p.2} → B) =
        (Fintype.card B) ^ (Fintype.card A - 1) := by
      simp [Fintype.card_pi]
    rw [← hcard_sub]
    exact Finset.card_le_card_of_injOn rest (fun _ _ ↦ mem_coe.mpr (mem_univ _)) hinj
  have hPairs_card : Pairs.card ≤ (Fintype.card A) ^ 2 :=
    (Finset.card_le_card (subset_univ _)).trans_eq (by simp [sq])
  calc (univ.filter fun φ : A → B ↦ ¬ Function.Injective φ).card
      ≤ (Pairs.biUnion Sp).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ Pairs, (Sp p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ Pairs, (Fintype.card B) ^ (Fintype.card A - 1) := Finset.sum_le_sum hSp_card
    _ = Pairs.card * (Fintype.card B) ^ (Fintype.card A - 1) := by simp
    _ ≤ (Fintype.card A) ^ 2 * (Fintype.card B) ^ (Fintype.card A - 1) :=
      Nat.mul_le_mul_right _ hPairs_card

private lemma card_pi_not_injective_coord_le {k : ℕ} {α₀ : Fin k → Type*}
    [∀ i, Fintype (α₀ i)] [∀ i, Nonempty (α₀ i)] [∀ i, DecidableEq (α₀ i)]
    {t : Fin k → ℕ} (ht : ∀ i, 0 < t i) (i : Fin k) :
    ((univ.filter fun φ : ∀ j : Fin k, Fin (t j) → α₀ j ↦
        ¬ Function.Injective (φ i)).card : ℝ) ≤
      ((t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ)) *
        ∏ j : Fin k, (Fintype.card (α₀ j) : ℝ) ^ t j := by
  let S (j : Fin k) : Finset (Fin (t j) → α₀ j) :=
    if j = i then univ.filter fun ψ ↦ ¬ Function.Injective ψ else univ
  have hfilt_eq : (univ.filter fun φ : ∀ j : Fin k, Fin (t j) → α₀ j ↦
      ¬ Function.Injective (φ i)) = Fintype.piFinset S := by
    ext φ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst hj; simp [h]
      · simp [hj]
    · intro h
      have hi := h i
      simpa using hi
  rw [hfilt_eq, Fintype.card_piFinset, ← Finset.prod_erase_mul _ _ (mem_univ i), Nat.cast_mul]
  have hS_i : ((S i).card : ℝ) ≤ (t i : ℝ) ^ 2 * (Fintype.card (α₀ i) : ℝ) ^ (t i - 1) := by
    simp only [S, ↓reduceIte]
    exact_mod_cast (by
      simpa using card_not_injective_le (A := Fin (t i)) (B := α₀ i))
  have hS_rest : ((∏ j ∈ univ.erase i, (S j).card : ℕ) : ℝ) =
      ∏ j ∈ univ.erase i, (Fintype.card (α₀ j) : ℝ) ^ t j := by
    push_cast
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := (mem_erase.mp hj).1
    simp [S, hne]
  have hcard_pos : (0 : ℝ) < (Fintype.card (α₀ i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_i : (Fintype.card (α₀ i) : ℝ) ^ (t i - 1) =
      (Fintype.card (α₀ i) : ℝ) ^ t i / (Fintype.card (α₀ i) : ℝ) := by
    have hti : 1 ≤ t i := ht i
    conv_rhs => rw [show t i = (t i - 1) + 1 by omega, pow_succ]
    rw [mul_div_cancel_right₀ _ hcard_pos.ne']
  calc ((∏ j ∈ univ.erase i, (S j).card : ℕ) : ℝ) * ((S i).card : ℝ)
      ≤ (∏ j ∈ univ.erase i, (Fintype.card (α₀ j) : ℝ) ^ t j) *
          ((t i : ℝ) ^ 2 * (Fintype.card (α₀ i) : ℝ) ^ (t i - 1)) := by
        rw [hS_rest]; exact mul_le_mul_of_nonneg_left hS_i (by positivity)
    _ = ((t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ)) *
          ((Fintype.card (α₀ i) : ℝ) ^ t i *
            ∏ j ∈ univ.erase i, (Fintype.card (α₀ j) : ℝ) ^ t j) := by
        rw [hpow_i]; ring
    _ = ((t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ)) *
          ∏ j : Fin k, (Fintype.card (α₀ j) : ℝ) ^ t j := by
        rw [Finset.mul_prod_erase univ (fun j ↦ (Fintype.card (α₀ j) : ℝ) ^ t j) (mem_univ i)]

private lemma card_last_filter_le_of_inj {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {s : Fin (k + 1) → ℕ}
    {E : Finset ((i : Fin (k + 1)) → α i)}
    (hfree : ¬ ContainsPartiteBox (E : Set ((i : Fin (k + 1)) → α i)) s)
    (φ : ∀ i : Fin k, Fin (s i.castSucc) → α i.castSucc)
    (hφ_inj : ∀ i : Fin k, Function.Injective (φ i)) :
    (univ.filter fun v : α (Fin.last k) ↦
      ∀ g : ∀ i : Fin k, Fin (s i.castSucc),
        Fin.lastCases (motive := α) v (fun i ↦ φ i (g i)) ∈ E).card ≤
      s (Fin.last k) - 1 := by
  by_contra hgt
  have hle : s (Fin.last k) ≤ (univ.filter fun v : α (Fin.last k) ↦
      ∀ g : ∀ i : Fin k, Fin (s i.castSucc),
        Fin.lastCases (motive := α) v (fun i ↦ φ i (g i)) ∈ E).card := by omega
  obtain ⟨B_last, hB_last_sub, hB_last_card⟩ := Finset.exists_subset_card_eq hle
  let B : ∀ i : Fin k, Finset (α i.castSucc) := fun i ↦ univ.image (φ i)
  let A : ∀ j : Fin (k + 1), Finset (α j) :=
    Fin.lastCases (motive := fun j ↦ Finset (α j)) B_last B
  refine hfree ((containsPartiteBox_iff (E : Set _) s).mpr ⟨A, ?_, ?_⟩)
  · intro j
    induction j using Fin.lastCases with
    | last => simpa [A] using hB_last_card
    | cast i =>
      simp only [A, Fin.lastCases_castSucc, B]
      rw [card_image_of_injective _ (hφ_inj i), card_univ, Fintype.card_fin]
  · intro g hg
    have hg_last : g (Fin.last k) ∈ univ.filter fun v : α (Fin.last k) ↦
        ∀ g₀ : ∀ i : Fin k, Fin (s i.castSucc),
          Fin.lastCases (motive := α) v (fun i ↦ φ i (g₀ i)) ∈ E := by
      apply hB_last_sub
      simpa [A] using hg (Fin.last k)
    have hg_cast : ∀ i : Fin k, g i.castSucc ∈ B i := fun i ↦ by
      simpa [A] using hg i.castSucc
    choose k_idx hk_idx using fun i ↦ mem_image.mp (hg_cast i)
    have hmem_E : Fin.lastCases (motive := α) (g (Fin.last k)) (fun i ↦ φ i (k_idx i)) ∈ E :=
      (mem_filter.mp hg_last).2 k_idx
    have hrec : Fin.lastCases (motive := α) (g (Fin.last k)) (fun i ↦ φ i (k_idx i)) = g := by
      funext j
      induction j using Fin.lastCases with
      | last => simp
      | cast i => simp [(hk_idx i).2]
    rwa [hrec] at hmem_E

/-- **Asymmetric `(k + 1)`-partite box Turán upper bound**: if `E` is a finite subset of
`(i : Fin (k + 1)) → α i` containing no `s`-box on nonempty finite vertex parts `α i`, then with
`P = ∏ i : Fin k, s i.castSucc`,
`(#E : ℝ) ^ P ≤ |α (Fin.last k)| ^ (P - 1) * (∏ i : Fin k, |α i.castSucc|) ^ P *`
`((s (Fin.last k) - 1) + |α (Fin.last k)| * ∑ i : Fin k, (s i.castSucc)^2 / |α i.castSucc|)`. -/
theorem card_pow_le_of_not_containsPartiteBox {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] {s : Fin (k + 1) → ℕ}
    (hs : ∀ i, 0 < s i) {E : Finset ((i : Fin (k + 1)) → α i)}
    (hfree : ¬ ContainsPartiteBox (E : Set ((i : Fin (k + 1)) → α i)) s) :
    (#E : ℝ) ^ (∏ i : Fin k, s i.castSucc) ≤
      (Fintype.card (α (Fin.last k)) : ℝ) ^ ((∏ i : Fin k, s i.castSucc) - 1) *
        (∏ i : Fin k, (Fintype.card (α i.castSucc) : ℝ)) ^ (∏ i : Fin k, s i.castSucc) *
        (((s (Fin.last k) : ℝ) - 1) +
          (Fintype.card (α (Fin.last k)) : ℝ) *
            ∑ i : Fin k, (s i.castSucc : ℝ) ^ 2 / (Fintype.card (α i.castSucc) : ℝ)) := by
  classical
  let α₀ : Fin k → Type _ := fun i ↦ α i.castSucc
  let t : Fin k → ℕ := fun i ↦ s i.castSucc
  have ht : ∀ i, 0 < t i := fun i ↦ hs i.castSucc
  let s_last : ℕ := s (Fin.last k)
  let P : ℕ := ∏ i : Fin k, t i
  have hP : 1 ≤ P := Finset.one_le_prod fun i _ ↦ ht i
  let n_last : ℕ := Fintype.card (α (Fin.last k))
  let N₀ : ℝ := ∏ i : Fin k, (Fintype.card (α₀ i) : ℝ)
  let M₀ : ℝ := ∏ i : Fin k, (Fintype.card (α₀ i) : ℝ) ^ t i
  have hM₀_pos : 0 < M₀ := Finset.prod_pos fun i _ ↦ by positivity
  let L : α (Fin.last k) → Finset ((i : Fin k) → α₀ i) :=
    fun v ↦ univ.filter fun u ↦ Fin.lastCases (motive := α) v u ∈ E
  have hsum_L : ∑ v : α (Fin.last k), (L v).card = #E := sum_card_lastCases_filter E
  let isHom (J₀ : Finset ((i : Fin k) → α₀ i)) (φ : ∀ i : Fin k, Fin (t i) → α₀ i) : Prop :=
    ∀ g : ∀ i : Fin k, Fin (t i), (fun i ↦ φ i (g i)) ∈ J₀
  let X := ∀ i : Fin k, Fin (t i) → α₀ i
  have hcard_X : (Fintype.card X : ℝ) = M₀ := by simp [Fintype.card_pi, X, M₀]
  let N_map (φ : X) : Finset (α (Fin.last k)) := univ.filter fun v ↦ isHom (L v) φ
  have hsum_hom :
      ∑ v : α (Fin.last k), ((univ.filter (isHom (L v))).card : ℝ) =
        ∑ φ : X, ((N_map φ).card : ℝ) := by
    norm_cast
    simp only [N_map, card_filter]
    exact Finset.sum_comm
  let Inj : Finset X := univ.filter fun φ ↦ ∀ i : Fin k, Function.Injective (φ i)
  let NonInj : Finset X := univ.filter fun φ ↦ ¬ ∀ i : Fin k, Function.Injective (φ i)
  have hN_inj_le : ∀ φ ∈ Inj, (N_map φ).card ≤ s_last - 1 := fun φ hφ ↦ by
    simpa [N_map, isHom, L, s_last, t, α₀] using
      card_last_filter_le_of_inj hfree φ (mem_filter.mp hφ).2
  have hNonInj_sub : NonInj ⊆
      univ.biUnion fun i : Fin k ↦ univ.filter fun φ : X ↦ ¬ Function.Injective (φ i) := by
    intro φ hφ
    have hnot : ¬ ∀ i : Fin k, Function.Injective (φ i) := (mem_filter.mp hφ).2
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hNonInj_card : (NonInj.card : ℝ) ≤
      (∑ i : Fin k, (t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ)) * M₀ := by
    calc (NonInj.card : ℝ)
        ≤ ((univ.biUnion fun i : Fin k ↦
            univ.filter fun φ : X ↦ ¬ Function.Injective (φ i)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hNonInj_sub
      _ ≤ ∑ i : Fin k, ((univ.filter fun φ : X ↦ ¬ Function.Injective (φ i)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ i : Fin k, ((t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ)) * M₀ :=
          Finset.sum_le_sum fun i _ ↦ card_pi_not_injective_coord_le ht i
      _ = (∑ i : Fin k, (t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ)) * M₀ := by
          rw [Finset.sum_mul]
  have hsum_N_le : ∑ φ : X, ((N_map φ).card : ℝ) ≤
      M₀ * (((s_last : ℝ) - 1) +
        (n_last : ℝ) * ∑ i : Fin k, (t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ)) := by
    have hsplit : ∑ φ : X, ((N_map φ).card : ℝ) =
        (∑ φ ∈ Inj, ((N_map φ).card : ℝ)) + (∑ φ ∈ NonInj, ((N_map φ).card : ℝ)) := by
      have hdisj : Disjoint Inj NonInj :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : Inj ∪ NonInj = univ := by
        ext φ
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, Inj, NonInj]
        exact em _
      rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ φ ∈ Inj, ((N_map φ).card : ℝ) ≤ M₀ * ((s_last : ℝ) - 1) := by
      have hs_eq : ((s_last - 1 : ℕ) : ℝ) = (s_last : ℝ) - 1 := by
        rw [Nat.cast_sub (hs (Fin.last k)), Nat.cast_one]
      have hInj_le : (Inj.card : ℝ) ≤ M₀ := by
        rw [← hcard_X]
        exact_mod_cast Finset.card_le_univ Inj
      calc ∑ φ ∈ Inj, ((N_map φ).card : ℝ)
          ≤ ∑ _φ ∈ Inj, ((s_last - 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun φ hφ ↦ by exact_mod_cast hN_inj_le φ hφ
        _ = (Inj.card : ℝ) * ((s_last : ℝ) - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, hs_eq]
        _ ≤ M₀ * ((s_last : ℝ) - 1) := by
            have hs_nonneg : 0 ≤ (s_last : ℝ) - 1 := by linarith [hs_eq]
            exact mul_le_mul_of_nonneg_right hInj_le hs_nonneg
    have h2 : ∑ φ ∈ NonInj, ((N_map φ).card : ℝ) ≤
        M₀ * ((n_last : ℝ) * ∑ i : Fin k, (t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ)) := by
      calc ∑ φ ∈ NonInj, ((N_map φ).card : ℝ)
          ≤ ∑ _φ ∈ NonInj, (n_last : ℝ) :=
            Finset.sum_le_sum fun φ _ ↦ by exact_mod_cast Finset.card_le_univ (N_map φ)
        _ = (NonInj.card : ℝ) * (n_last : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((∑ i : Fin k, (t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ)) * M₀) * (n_last : ℝ) :=
            mul_le_mul_of_nonneg_right hNonInj_card (by positivity)
        _ = M₀ * ((n_last : ℝ) * ∑ i : Fin k, (t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ)) := by
            ring
    calc ∑ φ : X, ((N_map φ).card : ℝ)
        = (∑ φ ∈ Inj, ((N_map φ).card : ℝ)) + (∑ φ ∈ NonInj, ((N_map φ).card : ℝ)) := hsplit
      _ ≤ M₀ * ((s_last : ℝ) - 1) +
            M₀ * ((n_last : ℝ) * ∑ i : Fin k, (t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ)) :=
          add_le_add h1 h2
      _ = M₀ * (((s_last : ℝ) - 1) +
            (n_last : ℝ) * ∑ i : Fin k, (t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ)) := by ring
  have hstep1 : (#E : ℝ) ^ P ≤
      (n_last : ℝ) ^ (P - 1) * ∑ v : α (Fin.last k), ((L v).card : ℝ) ^ P := by
    have h := pow_sum_le_card_pow_mul_sum_pow univ
      (fun v : α (Fin.last k) ↦ ((L v).card : ℝ)) P hP (fun _ _ ↦ by positivity)
    simpa [n_last, ← Nat.cast_sum, hsum_L] using h
  have hstep2 : (∑ v : α (Fin.last k), ((L v).card : ℝ) ^ P) * M₀ ≤
      (∑ φ : X, ((N_map φ).card : ℝ)) * N₀ ^ P := by
    rw [Finset.sum_mul, ← hsum_hom, Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ ↦ erdos_partite_hom_count_bound k t ht (L v)
  have hchain : M₀ * (#E : ℝ) ^ P ≤
      M₀ * ((n_last : ℝ) ^ (P - 1) * N₀ ^ P * (((s_last : ℝ) - 1) +
        (n_last : ℝ) * ∑ i : Fin k, (t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ))) := by
    calc M₀ * (#E : ℝ) ^ P
        ≤ M₀ * ((n_last : ℝ) ^ (P - 1) * ∑ v : α (Fin.last k), ((L v).card : ℝ) ^ P) := by
          gcongr
      _ = (n_last : ℝ) ^ (P - 1) * ((∑ v : α (Fin.last k), ((L v).card : ℝ) ^ P) * M₀) := by ring
      _ ≤ (n_last : ℝ) ^ (P - 1) * ((∑ φ : X, ((N_map φ).card : ℝ)) * N₀ ^ P) := by gcongr
      _ ≤ (n_last : ℝ) ^ (P - 1) * (M₀ * (((s_last : ℝ) - 1) +
            (n_last : ℝ) * ∑ i : Fin k, (t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ)) * N₀ ^ P) := by
          gcongr
      _ = M₀ * ((n_last : ℝ) ^ (P - 1) * N₀ ^ P * (((s_last : ℝ) - 1) +
            (n_last : ℝ) * ∑ i : Fin k, (t i : ℝ) ^ 2 / (Fintype.card (α₀ i) : ℝ))) := by ring
  exact le_of_mul_le_mul_left hchain hM₀_pos

private lemma prod_erase_fin_last {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∏ i ∈ Finset.univ.erase (Fin.last m), f i = ∏ i : Fin m, f i.castSucc := by
  have h : (Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m) =
      Finset.univ.image Fin.castSucc := by
    ext i
    simp only [mem_erase, mem_univ, and_true, mem_image, true_and]
    exact ⟨fun hi ↦ Fin.exists_castSucc_eq.mpr hi, fun ⟨j, hj⟩ ↦ hj ▸ Fin.castSucc_ne_last j⟩
  rw [h, Finset.prod_image (fun a _ b _ hab ↦ Fin.castSucc_injective m hab)]

private lemma perm_comp_injective {r : ℕ} {α : Fin r → Type*} (σ : Equiv.Perm (Fin r)) :
    Function.Injective (fun (g : (i : Fin r) → α i) (i : Fin r) ↦ g (σ i)) := by
  intro g₁ g₂ h
  funext j
  have hj : g₁ (σ (σ.symm j)) = g₂ (σ (σ.symm j)) := congrFun h (σ.symm j)
  have h1 : g₁ (σ (σ.symm j)) ≍ g₁ j := by rw [σ.apply_symm_apply]
  have h2 : g₂ (σ (σ.symm j)) ≍ g₂ j := by rw [σ.apply_symm_apply]
  exact eq_of_heq (h1.symm.trans ((heq_of_eq hj).trans h2))

private lemma not_containsPartiteBox_image_perm {r : ℕ} {α : Fin r → Type*}
    (σ : Equiv.Perm (Fin r)) {E : Finset ((i : Fin r) → α i)} {s : Fin r → ℕ}
    (hfree : ¬ ContainsPartiteBox (E : Set ((i : Fin r) → α i)) s) :
    let E' : Finset ((i : Fin r) → α (σ i)) :=
      by classical exact E.image fun g i ↦ g (σ i)
    ¬ ContainsPartiteBox (E' : Set ((i : Fin r) → α (σ i))) (s ∘ σ) := by
  classical
  intro E' hbox'
  rw [containsPartiteBox_iff] at hbox'
  rcases hbox' with ⟨A', hcard', hmem'⟩
  let A : ∀ j : Fin r, Finset (α j) := fun j ↦
    (A' (σ.symm j)).map (Equiv.cast (congrArg α (σ.apply_symm_apply j))).toEmbedding
  refine hfree ((containsPartiteBox_iff (E : Set _) s).mpr ⟨A, ?_, ?_⟩)
  · intro j
    simp only [A, card_map, hcard', Function.comp_apply, σ.apply_symm_apply]
  · intro g hg
    let g' : (i : Fin r) → α (σ i) := fun i ↦ g (σ i)
    have hg'_mem : ∀ i : Fin r, g' i ∈ A' i := by
      intro i
      have hmemA := hg (σ i)
      dsimp only [A] at hmemA
      rcases mem_map.mp hmemA with ⟨y, hy, hy_eq⟩
      dsimp only [Equiv.toEmbedding_apply, Equiv.cast_apply] at hy_eq
      have hy_heq : y ≍ g (σ i) := (cast_heq _ y).symm.trans (heq_of_eq hy_eq)
      clear hy_eq
      have hii : σ.symm (σ i) = i := σ.symm_apply_apply i
      revert y hy hy_heq
      rw [hii]
      intro y hy hy_heq
      change g (σ i) ∈ A' i
      rwa [← eq_of_heq hy_heq]
    have hg'E' : g' ∈ E' := hmem' g' hg'_mem
    rcases mem_image.mp hg'E' with ⟨g₀, hg₀E, hg₀eq⟩
    exact (perm_comp_injective σ hg₀eq) ▸ hg₀E

/-- **Last-coordinate specialization** of the equal-size `r`-partite box Turán bound:
for every `r ≥ 1` and positive box sizes `s : Fin r → ℕ`, there exists `C ≥ 0` such that
every `s`-box-free `E : Finset ((i : Fin r) → α i)` on parts of uniform size `n` satisfies
`#E ≤ C * n ^ (r - 1 / ∏ i : Fin (r - 1), s ⟨i.1, _⟩)`. -/
theorem exists_card_le_of_not_containsPartiteBox_last
    {r : ℕ} (hr : 1 ≤ r) (s : Fin r → ℕ) (hs : ∀ i, 0 < s i) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (α : Fin r → Type*) [∀ i, Fintype (α i)],
        (∀ i, Fintype.card (α i) = n) →
        ∀ (E : Finset ((i : Fin r) → α i)),
        ¬ ContainsPartiteBox (E : Set ((i : Fin r) → α i)) s →
        (#E : ℝ) ≤
          C * (n : ℝ) ^ ((r : ℝ) - 1 / ∏ i : Fin (r - 1), (s ⟨i.val, by omega⟩ : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  let t : Fin m → ℕ := fun i ↦ s i.castSucc
  have ht : ∀ i, 0 < t i := fun i ↦ hs i.castSucc
  let s_last : ℕ := s (Fin.last m)
  let P : ℕ := ∏ i : Fin m, t i
  have hP : 1 ≤ P := Finset.one_le_prod fun i _ ↦ ht i
  let C_base : ℝ := ((s_last : ℝ) - 1) + ∑ i : Fin m, (t i : ℝ) ^ 2
  have hs_last_ge : (1 : ℝ) ≤ (s_last : ℝ) := Nat.one_le_cast.mpr (hs (Fin.last m))
  have hC_base_nonneg : 0 ≤ C_base := by
    have : 0 ≤ (s_last : ℝ) - 1 := sub_nonneg.mpr hs_last_ge
    positivity
  let C : ℝ := C_base ^ ((1 : ℝ) / (P : ℝ))
  refine ⟨C, by positivity, fun n α _ hcard E hfree ↦ ?_⟩
  have hprod_eq : (∏ i : Fin ((m + 1) - 1), (s ⟨i.val, by omega⟩ : ℝ)) = (P : ℝ) := by
    simp only [P, t, Nat.cast_prod]
    rfl
  rw [hprod_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (α (Fin.last m)) := Fintype.card_eq_zero_iff.mp (hcard (Fin.last m))
    have : IsEmpty ((i : Fin (m + 1)) → α i) := ⟨fun g ↦ IsEmpty.false (g (Fin.last m))⟩
    have hE : E = ∅ := Finset.eq_empty_of_isEmpty E
    rw [hE, Finset.card_empty, Nat.cast_zero]
    positivity
  · have : ∀ i, Nonempty (α i) := fun i ↦ Fintype.card_pos_iff.mp (hcard i ▸ hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hbound := card_pow_le_of_not_containsPartiteBox hs hfree
    have hcard_last : (Fintype.card (α (Fin.last m)) : ℝ) = (n : ℝ) := by
      exact_mod_cast hcard (Fin.last m)
    have hcard_prod : (∏ i : Fin m, (Fintype.card (α i.castSucc) : ℝ)) = (n : ℝ) ^ m := by
      calc (∏ i : Fin m, (Fintype.card (α i.castSucc) : ℝ))
          = ∏ _i : Fin m, (n : ℝ) := Finset.prod_congr rfl fun i _ ↦ by rw [hcard]
        _ = (n : ℝ) ^ m := by simp
    have hsum_simp :
        (n : ℝ) * ∑ i : Fin m, (s i.castSucc : ℝ) ^ 2 / (Fintype.card (α i.castSucc) : ℝ) =
          ∑ i : Fin m, (t i : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hci : (Fintype.card (α i.castSucc) : ℝ) = (n : ℝ) := by exact_mod_cast hcard i.castSucc
      rw [hci]
      exact mul_div_cancel₀ _ hn_pos.ne'
    have hP_eq : ∏ i : Fin m, s i.castSucc = P := rfl
    rw [hP_eq, hcard_last, hcard_prod, hsum_simp] at hbound
    have hpow_n : (n : ℝ) ^ (P - 1) * ((n : ℝ) ^ m) ^ P = (n : ℝ) ^ ((m + 1) * P - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have : (m + 1) * P = P + m * P := by ring
      omega
    have hmain_pow : (#E : ℝ) ^ P ≤ C_base * (n : ℝ) ^ ((m + 1) * P - 1) := by
      calc (#E : ℝ) ^ P
          ≤ (n : ℝ) ^ (P - 1) * ((n : ℝ) ^ m) ^ P * C_base := hbound
        _ = C_base * ((n : ℝ) ^ (P - 1) * ((n : ℝ) ^ m) ^ P) := by ring
        _ = C_base * (n : ℝ) ^ ((m + 1) * P - 1) := by rw [hpow_n]
    have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
    have hrpow :=
      Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _) hmain_pow
        (by positivity : (0 : ℝ) ≤ 1 / (P : ℝ))
    rw [← Real.rpow_natCast (#E : ℝ) P, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hP_pos.ne', Real.rpow_one] at hrpow
    rw [Real.mul_rpow hC_base_nonneg (pow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_natCast (n : ℝ) ((m + 1) * P - 1),
      ← Real.rpow_mul (Nat.cast_nonneg _)] at hrpow
    have hexp_final : (((m + 1) * P - 1 : ℕ) : ℝ) * (1 / (P : ℝ)) =
        ((m + 1 : ℕ) : ℝ) - 1 / (P : ℝ) := by
      have hle_prod : 1 ≤ (m + 1) * P := Nat.mul_pos (by omega) hP
      rw [Nat.cast_sub hle_prod, Nat.cast_mul, Nat.cast_one]
      field_simp
    rwa [hexp_final] at hrpow

/-- **Erdős–Kővári–Sós–Turán `r`-partite box Turán theorem**: for every `r ≥ 1`, positive box sizes
`s : Fin r → ℕ`, and coordinate `k : Fin r`, there exists `C ≥ 0` such that every `s`-box-free
subset `E : Finset ((i : Fin r) → α i)` on parts `α i` of common size `n` satisfies
`#E ≤ C * n ^ (r - 1 / ∏ i ∈ univ.erase k, (s i : ℝ))`. -/
theorem exists_card_le_of_not_containsPartiteBox
    {r : ℕ} (hr : 1 ≤ r) (s : Fin r → ℕ) (hs : ∀ i, 0 < s i) (k : Fin r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (α : Fin r → Type*) [∀ i, Fintype (α i)],
        (∀ i, Fintype.card (α i) = n) →
        ∀ (E : Finset ((i : Fin r) → α i)),
        ¬ ContainsPartiteBox (E : Set ((i : Fin r) → α i)) s →
        (#E : ℝ) ≤
          C * (n : ℝ) ^ ((r : ℝ) - 1 / ∏ i ∈ Finset.univ.erase k, (s i : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap (Fin.last m) k
  let s' : Fin (m + 1) → ℕ := s ∘ σ
  have hs' : ∀ i, 0 < s' i := fun i ↦ hs (σ i)
  obtain ⟨C, hC, hlast⟩ := exists_card_le_of_not_containsPartiteBox_last hr s' hs'
  have hprod_eq :
      (∏ i : Fin ((m + 1) - 1), (s' ⟨i.val, by omega⟩ : ℝ)) =
        ∏ j ∈ Finset.univ.erase k, (s j : ℝ) := by
    calc (∏ i : Fin ((m + 1) - 1), (s' ⟨i.val, by omega⟩ : ℝ))
        = ∏ i : Fin m, (s' i.castSucc : ℝ) := rfl
      _ = ∏ i ∈ Finset.univ.erase (Fin.last m), (s (σ i) : ℝ) :=
          (prod_erase_fin_last (fun i ↦ (s (σ i) : ℝ))).symm
      _ = ∏ j ∈ Finset.univ.erase k, (s j : ℝ) := by
          refine Finset.prod_bij (fun i _ ↦ σ i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro i hi
            rw [mem_erase] at hi ⊢
            refine ⟨fun hEq ↦ hi.1 (σ.injective (hEq.trans (Equiv.swap_apply_left _ _).symm)),
              mem_univ _⟩
          · intro i₁ _ i₂ _ hEq
            exact σ.injective hEq
          · intro j hj
            rw [mem_erase] at hj
            refine ⟨σ.symm j, mem_erase.mpr ⟨?_, mem_univ _⟩, σ.apply_symm_apply j⟩
            intro hEq
            exact hj.1 (by simpa [σ] using congrArg σ hEq)
  refine ⟨C, hC, fun n α _ hcard E hfree ↦ ?_⟩
  classical
  let E' : Finset ((i : Fin (m + 1)) → α (σ i)) := E.image fun g i ↦ g (σ i)
  have hcard' : ∀ i, Fintype.card (α (σ i)) = n := fun i ↦ hcard (σ i)
  have hfree' : ¬ ContainsPartiteBox (E' : Set ((i : Fin (m + 1)) → α (σ i))) s' :=
    not_containsPartiteBox_image_perm σ hfree
  have hE'_card : #E' = #E :=
    Finset.card_image_of_injective E (perm_comp_injective σ)
  have hres := hlast n (fun i ↦ α (σ i)) hcard' E' hfree'
  rw [hE'_card, hprod_eq] at hres
  exact hres

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The diagonal subset `{g : Fin 2 → Fin 3 | g 0 = g 1}` on `Fin 2 → Fin 3`. -/
def diagFin2Fin3 : Finset (Fin 2 → Fin 3) :=
  Finset.univ.filter fun g ↦ g 0 = g 1

/-- Definitional unfolding of `diagFin2Fin3`. -/
lemma diagFin2Fin3_def :
    diagFin2Fin3 = Finset.univ.filter fun g : Fin 2 → Fin 3 ↦ g 0 = g 1 := by
  rfl

/-- Membership characterization for `diagFin2Fin3`. -/
@[simp, grind =]
lemma mem_diagFin2Fin3_iff {g : Fin 2 → Fin 3} : g ∈ diagFin2Fin3 ↔ g 0 = g 1 := by
  simp [diagFin2Fin3_def]

/-- The diagonal `diagFin2Fin3` has cardinality `3`. -/
@[simp]
theorem card_diagFin2Fin3 : #diagFin2Fin3 = 3 := by
  decide

private lemma exists_mem_ne_of_two {α : Type*} {A B : Finset α}
    (hA : 1 < #A) (hB : B.Nonempty) : ∃ x ∈ A, ∃ y ∈ B, x ≠ y := by
  rcases hB with ⟨y, hy⟩
  rcases Finset.one_lt_card.mp hA with ⟨x₁, hx₁, x₂, hx₂, hne⟩
  by_cases h1 : x₁ = y
  · exact ⟨x₂, hx₂, y, hy, fun h ↦ hne (h1.trans h.symm)⟩
  · exact ⟨x₁, hx₁, y, hy, h1⟩

/-- Non-vacuity and separation witnesses for `ContainsPartiteBox` on `Fin 2 → Fin 3`:
the diagonal `diagFin2Fin3` contains a `(1, 1)`-box, contains no `(2, 1)`-, `(1, 2)`-, or
`(2, 2)`-box, while `Finset.univ` contains a `(2, 2)`-box. -/
theorem exists_containsPartiteBox_witness_fin2_fin3 :
    ContainsPartiteBox (diagFin2Fin3 : Set (Fin 2 → Fin 3)) ![1, 1] ∧
      ¬ ContainsPartiteBox (diagFin2Fin3 : Set (Fin 2 → Fin 3)) ![2, 1] ∧
      ¬ ContainsPartiteBox (diagFin2Fin3 : Set (Fin 2 → Fin 3)) ![1, 2] ∧
      ¬ ContainsPartiteBox (diagFin2Fin3 : Set (Fin 2 → Fin 3)) ![2, 2] ∧
      ContainsPartiteBox ((Finset.univ : Finset (Fin 2 → Fin 3)) : Set (Fin 2 → Fin 3))
        ![2, 2] := by
  have hnot_diag : ∀ {s : Fin 2 → ℕ}, 1 ≤ s 0 → 1 ≤ s 1 → (2 ≤ s 0 ∨ 2 ≤ s 1) →
      ¬ ContainsPartiteBox (diagFin2Fin3 : Set (Fin 2 → Fin 3)) s := by
    intro s hs0 hs1 htwo
    rw [containsPartiteBox_iff]
    rintro ⟨A, hcard, hmem⟩
    have h0pos : (A 0).Nonempty := Finset.card_pos.mp (by rw [hcard 0]; omega)
    have h1pos : (A 1).Nonempty := Finset.card_pos.mp (by rw [hcard 1]; omega)
    rcases htwo with h20 | h21
    · obtain ⟨x, hx, y, hy, hne⟩ := exists_mem_ne_of_two (by rw [hcard 0]; omega) h1pos
      have hdiag : ![x, y] ∈ diagFin2Fin3 := by
        exact_mod_cast hmem ![x, y] fun i ↦ by fin_cases i <;> simpa
      exact hne (mem_diagFin2Fin3_iff.mp hdiag)
    · obtain ⟨y, hy, x, hx, hne⟩ := exists_mem_ne_of_two (by rw [hcard 1]; omega) h0pos
      have hdiag : ![x, y] ∈ diagFin2Fin3 := by
        exact_mod_cast hmem ![x, y] fun i ↦ by fin_cases i <;> simpa
      exact hne.symm (mem_diagFin2Fin3_iff.mp hdiag)
  refine ⟨?_, hnot_diag (by decide) (by decide) (Or.inl (by decide)),
    hnot_diag (by decide) (by decide) (Or.inr (by decide)),
    hnot_diag (by decide) (by decide) (Or.inl (by decide)), ?_⟩
  · rw [containsPartiteBox_iff]
    refine ⟨fun _ ↦ {0}, fun i ↦ by fin_cases i <;> decide, fun g hg ↦ ?_⟩
    exact mem_diagFin2Fin3_iff.mpr ((by simpa using hg 0 : g 0 = 0).trans
      (by simpa using hg 1 : g 1 = 0).symm)
  · rw [containsPartiteBox_iff]
    refine ⟨fun _ ↦ {0, 1}, fun i ↦ by fin_cases i <;> decide, fun _ _ ↦ mem_univ _⟩

/-- Sharpness witness for `embeds_completeMultipartite_partiteHypergraph_iff`: on `Fin 2 → Fin 3`,
the `3 × 2` box `E = {f | f 1 ∈ {0, 1}}` has `#E = 6` and contains no `(2, 3)`-box, yet
`completeMultipartite ![2, 3]` embeds into `partiteHypergraph E` by swapping the two parts. Thus
the equicardinal hypothesis `∀ i j, s i = s j` cannot be dropped. -/
theorem exists_embeds_not_containsPartiteBox_witness :
    ∃ E : Finset (Fin 2 → Fin 3),
      #E = 6 ∧
      ¬ ContainsPartiteBox (E : Set (Fin 2 → Fin 3)) ![2, 3] ∧
      (completeMultipartite ![2, 3]).Embeds (partiteHypergraph E) := by
  let E : Finset (Fin 2 → Fin 3) :=
    Finset.univ.filter fun f ↦ f 1 ∈ ({0, 1} : Finset (Fin 3))
  refine ⟨E, by decide, ?_, ?_⟩
  · rw [containsPartiteBox_iff]
    rintro ⟨A, hcard, hmem⟩
    have hA1 : A 1 = Finset.univ := Finset.eq_univ_of_card (A 1) (by simpa using hcard 1)
    have h2 : (2 : Fin 3) ∈ A 1 := hA1 ▸ mem_univ 2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard 0]; decide : 0 < #(A 0))
    have hx2E : ![x, 2] ∈ E := by
      exact_mod_cast hmem ![x, 2] fun i ↦ by fin_cases i <;> simpa
    have h2mem : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := (mem_filter.mp hx2E).2
    revert h2mem
    decide
  · rw [embeds_completeMultipartite_iff]
    let φ : (Σ i : Fin 2, Fin (![2, 3] i)) → (Σ i : Fin 2, Fin 3)
      | ⟨0, j⟩ => ⟨1, ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩⟩
      | ⟨1, j⟩ => ⟨0, j⟩
    refine ⟨φ, ?_, ?_⟩
    · rintro ⟨⟨_ | _ | _, _⟩, j₁⟩ ⟨⟨_ | _ | _, _⟩, j₂⟩ h
      · have hv := congrArg (fun p : Σ i : Fin 2, Fin 3 ↦ p.2.val) h
        dsimp only [φ] at hv
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))
      · have hf := congrArg Sigma.fst h; simp [φ] at hf
      · omega
      · have hf := congrArg Sigma.fst h; simp [φ] at hf
      · cases h; rfl
      · omega
      · omega
      · omega
      · omega
    · intro g
      let h : Fin 2 → Fin 3 :=
        ![Fin.cast rfl (g 1), ⟨(g 0).val, Nat.lt_trans (g 0).isLt (by decide)⟩]
      have hhE : h ∈ E := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hmem01 : ∀ k : Fin 3, k.val < 2 → k ∈ ({0, 1} : Finset (Fin 3)) := by decide
        exact hmem01 (h 1) (g 0).isLt
      rw [mem_partiteHypergraph_edges_iff]
      refine ⟨h, hhE, Finset.ext fun x ↦ ?_⟩
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]
      · rintro ⟨i, rfl⟩; fin_cases i <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]

end Witnesses

end TauCeti.UniformHypergraph
