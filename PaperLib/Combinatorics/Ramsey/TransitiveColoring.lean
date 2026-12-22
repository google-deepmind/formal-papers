module

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

import Mathlib.Data.Finset.Sort

/-!
# Transitive Hypergraph Colorings and Ramsey Numbers

This module develops transitive hyperedge colorings on linearly ordered vertex types (introduced by
Fox, Pach, Sudakov, and Suk and sharpened by Eliáš and Matoušek), together with transitive Ramsey
predicates, transitive Ramsey numbers `Finset.transitiveRamsey` and `Finset.transitiveRamsey₂`,
hypergraph comparison, boundary formulas, and the consecutive-tuple sufficiency criterion:

1. **Transitive colorings and Ramsey thresholds**: `Finset.IsTransitiveColoring` (in both
   `DecidableEq`-free order-embedding form and `[DecidableEq]` `Finset.erase` form), pullback under
   order embeddings and color equivalences, `Finset.IsTransitiveRamsey`,
   `Finset.IsTransitiveRamsey₂`, `Finset.transitiveRamsey`, and `Finset.transitiveRamsey₂`.
2. **Comparison, boundary values, and consecutive-tuple sufficiency**: unconditional bound
   `Finset.transitiveRamsey_le_hypergraphRamsey`, exact boundary formulas (`r = 0`, `r = 1`,
   `s < r ∨ t < r`, `self_left/right`), and the consecutive-tuple monochromaticity criterion
   `Finset.IsTransitiveColoring.isUniformMono_of_consecutive`.

## Main declarations

- `Finset.IsTransitiveColoring`, `Finset.isTransitiveColoring_def`,
  `Finset.isTransitiveColoring_iff`, `Finset.isTransitiveColoring_iff_erase`: transitive
  `r`-uniform hyperedge colorings on linearly ordered types.
- `Finset.IsTransitiveRamsey`, `Finset.IsTransitiveRamsey₂`, `Finset.transitiveRamsey`,
  `Finset.transitiveRamsey₂`: multicolor and two-color transitive hypergraph Ramsey predicates and
  numbers.
- `Finset.transitiveRamsey_le_hypergraphRamsey`, `Finset.transitiveRamsey₂_le_hypergraphRamsey₂`,
  `Finset.transitiveRamsey_le_iff`, `Finset.transitiveRamsey₂_le_iff`: finiteness, comparison, and
  threshold equivalences.
- `Finset.IsTransitiveColoring.isUniformMono_of_consecutive`: consecutive-tuple sufficiency for
  monochromaticity under a transitive coloring on linear orders.

## References

* Marek Eliáš, Jiří Matoušek, *Higher-order Erdős–Szekeres theorems*, arXiv:1111.3824 (2012)
  (source licensed under CC BY 3.0).
-/

public section

namespace Finset

/-! ### 1. Transitive Colorings and Ramsey Numbers -/

section Defs

/-- An `r`-uniform hyperedge coloring `c : {e : Finset V // e.card = r} → κ` on a linearly ordered
vertex type `V` is **transitive** if for every strictly increasing `(r + 1)`-tuple
`f : Fin (r + 1) ↪o V` whose first-`r` and last-`r` subsets receive the same color, every
`r`-element subset obtained by omitting an entry `f j` receives that same color. -/
def IsTransitiveColoring {V κ : Type*} [LinearOrder V] (r : ℕ)
    (c : {e : Finset V // e.card = r} → κ) : Prop :=
  ∀ f : Fin (r + 1) ↪o V,
    c ⟨Finset.univ.map ⟨f ∘ Fin.castSucc, f.injective.comp (Fin.castSucc_injective r)⟩,
        by simp⟩ =
      c ⟨Finset.univ.map ⟨f ∘ Fin.succ, f.injective.comp (Fin.succ_injective r)⟩, by simp⟩ →
    ∀ j : Fin (r + 1),
      c ⟨Finset.univ.map ⟨f ∘ j.succAbove, f.injective.comp Fin.succAbove_right_injective⟩,
          by simp⟩ =
        c ⟨Finset.univ.map ⟨f ∘ Fin.castSucc, f.injective.comp (Fin.castSucc_injective r)⟩,
            by simp⟩

/-- Definitional equality for `Finset.IsTransitiveColoring`. -/
lemma isTransitiveColoring_def {V κ : Type*} [LinearOrder V] (r : ℕ)
    (c : {e : Finset V // e.card = r} → κ) :
    IsTransitiveColoring r c =
      (∀ f : Fin (r + 1) ↪o V,
        c ⟨Finset.univ.map ⟨f ∘ Fin.castSucc, f.injective.comp (Fin.castSucc_injective r)⟩,
            by simp⟩ =
          c ⟨Finset.univ.map ⟨f ∘ Fin.succ, f.injective.comp (Fin.succ_injective r)⟩, by simp⟩ →
        ∀ j : Fin (r + 1),
          c ⟨Finset.univ.map ⟨f ∘ j.succAbove, f.injective.comp Fin.succAbove_right_injective⟩,
              by simp⟩ =
            c ⟨Finset.univ.map ⟨f ∘ Fin.castSucc, f.injective.comp (Fin.castSucc_injective r)⟩,
                by simp⟩) := by
  rfl

/-- Characterization of `Finset.IsTransitiveColoring`. -/
@[simp, grind =]
lemma isTransitiveColoring_iff {V κ : Type*} [LinearOrder V] {r : ℕ}
    {c : {e : Finset V // e.card = r} → κ} :
    IsTransitiveColoring r c ↔
      ∀ f : Fin (r + 1) ↪o V,
        c ⟨Finset.univ.map ⟨f ∘ Fin.castSucc, f.injective.comp (Fin.castSucc_injective r)⟩,
            by simp⟩ =
          c ⟨Finset.univ.map ⟨f ∘ Fin.succ, f.injective.comp (Fin.succ_injective r)⟩, by simp⟩ →
        ∀ j : Fin (r + 1),
          c ⟨Finset.univ.map ⟨f ∘ j.succAbove, f.injective.comp Fin.succAbove_right_injective⟩,
              by simp⟩ =
            c ⟨Finset.univ.map ⟨f ∘ Fin.castSucc, f.injective.comp (Fin.castSucc_injective r)⟩,
                by simp⟩ := by
  exact Iff.rfl

/-- Subset-erasure characterization of `Finset.IsTransitiveColoring` on finite `(r + 1)`-subsets
of a linear order `V`. -/
theorem isTransitiveColoring_iff_erase {V κ : Type*} [LinearOrder V] {r : ℕ}
    {c : {e : Finset V // e.card = r} → κ} :
    IsTransitiveColoring r c ↔
      ∀ (s : Finset V) (hs : s.card = r + 1) (hne : s.Nonempty),
        c ⟨s.erase (s.max' hne), by have := card_erase_add_one (max'_mem s hne); omega⟩ =
          c ⟨s.erase (s.min' hne), by have := card_erase_add_one (min'_mem s hne); omega⟩ →
        ∀ v (hv : v ∈ s),
          c ⟨s.erase v, by have := card_erase_add_one hv; omega⟩ =
            c ⟨s.erase (s.max' hne), by have := card_erase_add_one (max'_mem s hne); omega⟩ := by
  rw [isTransitiveColoring_iff]
  refine ⟨fun h s hs hne heq v hv ↦ ?_, fun h f heq j ↦ ?_⟩
  · let f : Fin (r + 1) ↪o V := s.orderEmbOfFin hs
    have hrange : Finset.univ.map f.toEmbedding = s := by
      ext x
      simp only [mem_map, mem_univ, RelEmbedding.coe_toEmbedding, true_and, f]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ s.orderEmbOfFin_mem hs i,
        fun hx ↦ ⟨(s.orderIsoOfFin hs).symm ⟨x, hx⟩,
          Subtype.mk.inj ((s.orderIsoOfFin hs).apply_symm_apply ⟨x, hx⟩)⟩⟩
    have hmax : f (Fin.last r) = s.max' hne := by
      apply le_antisymm
      · exact le_max' s _ (s.orderEmbOfFin_mem hs _)
      · simp only [max'_le_iff]
        intro y hy
        obtain ⟨i, rfl⟩ := (s.range_orderEmbOfFin hs).symm.subset hy
        exact f.monotone (Fin.le_last i)
    have hmin : f 0 = s.min' hne := by
      apply le_antisymm
      · simp only [le_min'_iff]
        intro y hy
        obtain ⟨i, rfl⟩ := (s.range_orderEmbOfFin hs).symm.subset hy
        exact f.monotone (Fin.zero_le i)
      · exact min'_le s _ (s.orderEmbOfFin_mem hs _)
    have hset_j : ∀ k : Fin (r + 1),
        Finset.univ.map ⟨f ∘ k.succAbove, f.injective.comp Fin.succAbove_right_injective⟩ =
          s.erase (f k) := by
      intro k
      ext x
      simp only [mem_map, mem_univ, Function.Embedding.coeFn_mk, Function.comp_apply, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact mem_erase.mpr ⟨f.injective.ne (Fin.succAbove_ne k i), s.orderEmbOfFin_mem hs _⟩
      · intro hmem
        obtain ⟨hxne, hxs⟩ := mem_erase.mp hmem
        rw [← hrange] at hxs
        simp only [mem_map, mem_univ, RelEmbedding.coe_toEmbedding, true_and] at hxs
        obtain ⟨u, rfl⟩ := hxs
        have huk : u ≠ k := fun hu ↦ hxne (congrArg f hu)
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq huk
        exact ⟨i, rfl⟩
    have hset_last : Finset.univ.map
        ⟨f ∘ Fin.castSucc, f.injective.comp (Fin.castSucc_injective r)⟩ =
        s.erase (s.max' hne) := by
      have h1 := hset_j (Fin.last r)
      rw [hmax] at h1
      simpa [Fin.succAbove_last] using h1
    have hset_zero : Finset.univ.map
        ⟨f ∘ Fin.succ, f.injective.comp (Fin.succ_injective r)⟩ =
        s.erase (s.min' hne) := by
      have h1 := hset_j 0
      rw [hmin] at h1
      simpa [Fin.succAbove_zero] using h1
    have hf_eq : c ⟨Finset.univ.map
        ⟨f ∘ Fin.castSucc, f.injective.comp (Fin.castSucc_injective r)⟩, by simp⟩ =
        c ⟨Finset.univ.map
          ⟨f ∘ Fin.succ, f.injective.comp (Fin.succ_injective r)⟩, by simp⟩ := by
      calc c _ = c ⟨s.erase (s.max' hne), _⟩ := congrArg c (Subtype.ext hset_last)
        _ = c ⟨s.erase (s.min' hne), _⟩ := heq
        _ = c _ := congrArg c (Subtype.ext hset_zero.symm)
    rw [← hrange] at hv
    simp only [mem_map, mem_univ, RelEmbedding.coe_toEmbedding, true_and] at hv
    obtain ⟨j, rfl⟩ := hv
    have hj := h f hf_eq j
    calc c ⟨s.erase (f j), _⟩
        = c ⟨Finset.univ.map
            ⟨f ∘ j.succAbove, f.injective.comp Fin.succAbove_right_injective⟩, by simp⟩ :=
          congrArg c (Subtype.ext (hset_j j).symm)
      _ = c ⟨Finset.univ.map
            ⟨f ∘ Fin.castSucc, f.injective.comp (Fin.castSucc_injective r)⟩, by simp⟩ := hj
      _ = c ⟨s.erase (s.max' hne), _⟩ := congrArg c (Subtype.ext hset_last)
  · let s : Finset V := Finset.univ.map f.toEmbedding
    have hs : s.card = r + 1 := by simp [s]
    have hne : s.Nonempty := card_pos.mp (by omega)
    have hmax : s.max' hne = f (Fin.last r) := by
      apply le_antisymm
      · simp only [max'_le_iff, mem_map, mem_univ, RelEmbedding.coe_toEmbedding, true_and, s]
        rintro _ ⟨i, rfl⟩
        exact f.monotone (Fin.le_last i)
      · exact le_max' s _ (mem_map.mpr ⟨Fin.last r, mem_univ _, rfl⟩)
    have hmin : s.min' hne = f 0 := by
      apply le_antisymm
      · exact min'_le s _ (mem_map.mpr ⟨0, mem_univ _, rfl⟩)
      · simp only [le_min'_iff, mem_map, mem_univ, RelEmbedding.coe_toEmbedding, true_and, s]
        rintro _ ⟨i, rfl⟩
        exact f.monotone (Fin.zero_le i)
    have hset_j : ∀ k : Fin (r + 1),
        Finset.univ.map ⟨f ∘ k.succAbove, f.injective.comp Fin.succAbove_right_injective⟩ =
          s.erase (f k) := by
      intro k
      ext x
      simp only [mem_map, mem_univ, Function.Embedding.coeFn_mk, Function.comp_apply, true_and,
        mem_erase, s, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨f.injective.ne (Fin.succAbove_ne k i), k.succAbove i, rfl⟩
      · rintro ⟨hxne, u, rfl⟩
        have huk : u ≠ k := fun hu ↦ hxne (congrArg f hu)
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq huk
        exact ⟨i, rfl⟩
    have hset_last : Finset.univ.map
        ⟨f ∘ Fin.castSucc, f.injective.comp (Fin.castSucc_injective r)⟩ =
        s.erase (s.max' hne) := by
      have h1 := hset_j (Fin.last r)
      rw [← hmax] at h1
      simpa [Fin.succAbove_last] using h1
    have hset_zero : Finset.univ.map
        ⟨f ∘ Fin.succ, f.injective.comp (Fin.succ_injective r)⟩ =
        s.erase (s.min' hne) := by
      have h1 := hset_j 0
      rw [← hmin] at h1
      simpa [Fin.succAbove_zero] using h1
    have hs_eq :
        c ⟨s.erase (s.max' hne),
            by have := card_erase_add_one (max'_mem s hne); omega⟩ =
          c ⟨s.erase (s.min' hne),
            by have := card_erase_add_one (min'_mem s hne); omega⟩ := by
      calc c _ = c ⟨Finset.univ.map
            ⟨f ∘ Fin.castSucc, f.injective.comp (Fin.castSucc_injective r)⟩, by simp⟩ :=
            congrArg c (Subtype.ext hset_last.symm)
        _ = c ⟨Finset.univ.map
            ⟨f ∘ Fin.succ, f.injective.comp (Fin.succ_injective r)⟩, by simp⟩ := heq
        _ = c _ := congrArg c (Subtype.ext hset_zero)
    have hmem : f j ∈ s := mem_map.mpr ⟨j, mem_univ _, rfl⟩
    have hj := h s hs hne hs_eq (f j) hmem
    calc c ⟨Finset.univ.map
            ⟨f ∘ j.succAbove, f.injective.comp Fin.succAbove_right_injective⟩, by simp⟩
        = c ⟨s.erase (f j), _⟩ := congrArg c (Subtype.ext (hset_j j))
      _ = c ⟨s.erase (s.max' hne), _⟩ := hj
      _ = c ⟨Finset.univ.map
            ⟨f ∘ Fin.castSucc, f.injective.comp (Fin.castSucc_injective r)⟩, by simp⟩ :=
          congrArg c (Subtype.ext hset_last.symm)

/-- Transitivity of a coloring pulls back along any order embedding `g : V' ↪o V`. -/
theorem IsTransitiveColoring.comp_orderEmb {V V' κ : Type*} [LinearOrder V] [LinearOrder V']
    {r : ℕ} {c : {e : Finset V // e.card = r} → κ} (hc : IsTransitiveColoring r c)
    (g : V' ↪o V) :
    IsTransitiveColoring r (fun e ↦ c ⟨e.val.map g.toEmbedding,
        (card_map _).trans e.property⟩) := by
  rw [isTransitiveColoring_iff] at hc ⊢
  intro f heq j
  have hcomp : ∀ (k : ℕ) (h : Fin k ↪ Fin (r + 1)),
      (Finset.univ.map ⟨f ∘ h, f.injective.comp h.injective⟩).map g.toEmbedding =
        Finset.univ.map ⟨(f.trans g) ∘ h, (f.trans g).injective.comp h.injective⟩ := by
    intro k h
    ext x
    simp
  have hc_eq : c ⟨Finset.univ.map
      ⟨(f.trans g) ∘ Fin.castSucc, (f.trans g).injective.comp (Fin.castSucc_injective r)⟩,
        by simp⟩ =
      c ⟨Finset.univ.map
        ⟨(f.trans g) ∘ Fin.succ, (f.trans g).injective.comp (Fin.succ_injective r)⟩,
        by simp⟩ := by
    refine (congrArg c (Subtype.ext (hcomp r ⟨Fin.castSucc, Fin.castSucc_injective r⟩).symm)).trans
      (heq.trans (congrArg c (Subtype.ext (hcomp r ⟨Fin.succ, Fin.succ_injective r⟩))))
  have hj := hc (f.trans g) hc_eq j
  refine (congrArg c (Subtype.ext (hcomp r ⟨j.succAbove, Fin.succAbove_right_injective⟩))).trans
    (hj.trans (congrArg c (Subtype.ext (hcomp r ⟨Fin.castSucc, Fin.castSucc_injective r⟩).symm)))

/-- Transitivity of a coloring is preserved by postcomposing colors with any equivalence
`σ : κ ≃ κ'`. -/
theorem IsTransitiveColoring.comp_equiv {V κ κ' : Type*} [LinearOrder V] {r : ℕ}
    {c : {e : Finset V // e.card = r} → κ} (hc : IsTransitiveColoring r c) (σ : κ ≃ κ') :
    IsTransitiveColoring r (σ ∘ c) := by
  exact fun f heq j ↦ congrArg σ (hc f (σ.injective heq) j)

/-- Multicolor transitive `r`-uniform hypergraph Ramsey predicate on a linear order `V`. -/
def IsTransitiveRamsey (r : ℕ) (V : Type*) [LinearOrder V] {κ : Type*} (k : κ → ℕ) : Prop :=
  ∀ c : {e : Finset V // e.card = r} → κ, IsTransitiveColoring r c →
    ∃ (i : κ) (S : Finset V), S.card = k i ∧ IsUniformMono r c i S

/-- Definitional equality for `Finset.IsTransitiveRamsey`. -/
lemma isTransitiveRamsey_def (r : ℕ) (V : Type*) [LinearOrder V] {κ : Type*} (k : κ → ℕ) :
    IsTransitiveRamsey r V k =
      (∀ c : {e : Finset V // e.card = r} → κ, IsTransitiveColoring r c →
        ∃ (i : κ) (S : Finset V), S.card = k i ∧ IsUniformMono r c i S) := by
  rfl

/-- Unfolding characterization of `Finset.IsTransitiveRamsey`. -/
@[simp, grind =]
lemma isTransitiveRamsey_iff {r : ℕ} {V : Type*} [LinearOrder V] {κ : Type*} {k : κ → ℕ} :
    IsTransitiveRamsey r V k ↔
      ∀ c : {e : Finset V // e.card = r} → κ, IsTransitiveColoring r c →
        ∃ (i : κ) (S : Finset V), S.card = k i ∧ IsUniformMono r c i S := by
  exact Iff.rfl

/-- Two-color transitive `r`-uniform hypergraph Ramsey predicate on a linear order `V`. -/
def IsTransitiveRamsey₂ (r : ℕ) (V : Type*) [LinearOrder V] (s t : ℕ) : Prop :=
  ∀ c : {e : Finset V // e.card = r} → Fin 2, IsTransitiveColoring r c →
    (∃ S : Finset V, S.card = s ∧ IsUniformMono r c 0 S) ∨
    (∃ T : Finset V, T.card = t ∧ IsUniformMono r c 1 T)

/-- Definitional equality for `Finset.IsTransitiveRamsey₂`. -/
lemma isTransitiveRamsey₂_def (r : ℕ) (V : Type*) [LinearOrder V] (s t : ℕ) :
    IsTransitiveRamsey₂ r V s t =
      (∀ c : {e : Finset V // e.card = r} → Fin 2, IsTransitiveColoring r c →
        (∃ S : Finset V, S.card = s ∧ IsUniformMono r c 0 S) ∨
        (∃ T : Finset V, T.card = t ∧ IsUniformMono r c 1 T)) := by
  rfl

/-- Unfolding characterization of `Finset.IsTransitiveRamsey₂`. -/
@[simp, grind =]
lemma isTransitiveRamsey₂_iff {r : ℕ} {V : Type*} [LinearOrder V] {s t : ℕ} :
    IsTransitiveRamsey₂ r V s t ↔
      ∀ c : {e : Finset V // e.card = r} → Fin 2, IsTransitiveColoring r c →
        (∃ S : Finset V, S.card = s ∧ IsUniformMono r c 0 S) ∨
        (∃ T : Finset V, T.card = t ∧ IsUniformMono r c 1 T) := by
  exact Iff.rfl

/-- Equivalence between `Finset.IsTransitiveRamsey` over `Fin 2` via `Fin.cases` and
`Finset.IsTransitiveRamsey₂`. -/
theorem isTransitiveRamsey_fin_two_iff {r : ℕ} {V : Type*} [LinearOrder V] {s t : ℕ} :
    IsTransitiveRamsey r V (Fin.cases s (fun _ : Fin 1 ↦ t)) ↔ IsTransitiveRamsey₂ r V s t := by
  rw [isTransitiveRamsey_iff, isTransitiveRamsey₂_iff]
  refine forall₂_congr fun c _ ↦ ⟨?_, ?_⟩
  · rintro ⟨i, S, hS⟩
    refine Fin.cases (fun h ↦ Or.inl ⟨S, h⟩) (fun j h ↦ ?_) i hS
    rw [Subsingleton.elim j 0] at h
    exact Or.inr ⟨S, h⟩
  · rintro (⟨S, hS⟩ | ⟨T, hT⟩)
    exacts [⟨0, S, hS⟩, ⟨1, T, hT⟩]

/-- Multicolor transitive `r`-uniform hypergraph Ramsey number of `k : κ → ℕ`. -/
noncomputable def transitiveRamsey (r : ℕ) {κ : Type*} (k : κ → ℕ) : ℕ :=
  sInf {N : ℕ | IsTransitiveRamsey r (Fin N) k}

/-- Definitional equality for `Finset.transitiveRamsey`. -/
lemma transitiveRamsey_def (r : ℕ) {κ : Type*} (k : κ → ℕ) :
    transitiveRamsey r k = sInf {N : ℕ | IsTransitiveRamsey r (Fin N) k} := by
  rfl

/-- Two-color transitive `r`-uniform hypergraph Ramsey number `R^{trans}_r(s, t)`. -/
noncomputable def transitiveRamsey₂ (r s t : ℕ) : ℕ :=
  sInf {N : ℕ | IsTransitiveRamsey₂ r (Fin N) s t}

/-- Definitional equality for `Finset.transitiveRamsey₂`. -/
lemma transitiveRamsey₂_def (r s t : ℕ) :
    transitiveRamsey₂ r s t = sInf {N : ℕ | IsTransitiveRamsey₂ r (Fin N) s t} := by
  rfl

end Defs

/-! ### 2. Functoriality, Hypergraph Comparison, Boundary Values, and Consecutive Sufficiency -/

section FunctorialityAndBoundary

/-- Upward functoriality of `Finset.IsTransitiveRamsey` along an order embedding `g : V ↪o V'`. -/
theorem IsTransitiveRamsey.of_orderEmbedding {r : ℕ} {V V' κ : Type*} [LinearOrder V]
    [LinearOrder V'] {k : κ → ℕ} (g : V ↪o V') (h : IsTransitiveRamsey r V k) :
    IsTransitiveRamsey r V' k := by
  rw [isTransitiveRamsey_iff] at h ⊢
  intro c hc
  obtain ⟨i, S, hScard, hSmono⟩ :=
    h (fun e ↦ c ⟨e.val.map g.toEmbedding, (card_map _).trans e.property⟩) (hc.comp_orderEmb g)
  exact ⟨i, S.map g.toEmbedding, (card_map _).trans hScard, hSmono.of_map g.toEmbedding⟩

/-- Upward functoriality of `Finset.IsTransitiveRamsey₂` along an order embedding
`g : V ↪o V'`. -/
theorem IsTransitiveRamsey₂.of_orderEmbedding {r s t : ℕ} {V V' : Type*} [LinearOrder V]
    [LinearOrder V'] (g : V ↪o V') (h : IsTransitiveRamsey₂ r V s t) :
    IsTransitiveRamsey₂ r V' s t := by
  rw [← isTransitiveRamsey_fin_two_iff] at h ⊢
  exact h.of_orderEmbedding g

/-- Color-bijection invariance of `Finset.IsTransitiveRamsey`. -/
theorem isTransitiveRamsey_comp_equiv {r : ℕ} {V κ κ' : Type*} [LinearOrder V] {k : κ → ℕ}
    (σ : κ' ≃ κ) :
    IsTransitiveRamsey r V (k ∘ σ) ↔ IsTransitiveRamsey r V k := by
  rw [isTransitiveRamsey_iff, isTransitiveRamsey_iff]
  refine ⟨fun h c hc ↦ ?_, fun h c' hc' ↦ ?_⟩
  · obtain ⟨j, S, hScard, hSmono⟩ := h (σ.symm ∘ c) (hc.comp_equiv σ.symm)
    refine ⟨σ j, S, hScard, isUniformMono_iff.mpr fun e he heS ↦ ?_⟩
    simpa using congrArg σ (isUniformMono_iff.mp hSmono e he heS)
  · obtain ⟨i, S, hScard, hSmono⟩ := h (σ ∘ c') (hc'.comp_equiv σ)
    refine ⟨σ.symm i, S, by simpa using hScard, isUniformMono_iff.mpr fun e he heS ↦ ?_⟩
    simpa using congrArg σ.symm (isUniformMono_iff.mp hSmono e he heS)

/-- Downward target monotonicity of `Finset.IsTransitiveRamsey`. -/
theorem IsTransitiveRamsey.mono {r : ℕ} {V κ : Type*} [LinearOrder V] {k k' : κ → ℕ}
    (h : IsTransitiveRamsey r V k) (hle : ∀ i, k' i ≤ k i) :
    IsTransitiveRamsey r V k' := by
  rw [isTransitiveRamsey_iff] at h ⊢
  intro c hc
  obtain ⟨i, S, hScard, hSmono⟩ := h c hc
  obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq ((hle i).trans_eq hScard.symm)
  exact ⟨i, T, hTcard, hSmono.subset hTS⟩

/-- Downward target monotonicity of `Finset.IsTransitiveRamsey₂`. -/
theorem IsTransitiveRamsey₂.mono {r s s' t t' : ℕ} {V : Type*} [LinearOrder V]
    (h : IsTransitiveRamsey₂ r V s t) (hs : s' ≤ s) (ht : t' ≤ t) :
    IsTransitiveRamsey₂ r V s' t' := by
  rw [← isTransitiveRamsey_fin_two_iff] at h ⊢
  exact h.mono (Fin.cases hs (fun _ ↦ ht))

/-- Color symmetry of `Finset.IsTransitiveRamsey₂`. -/
theorem IsTransitiveRamsey₂.symm {r s t : ℕ} {V : Type*} [LinearOrder V]
    (h : IsTransitiveRamsey₂ r V s t) : IsTransitiveRamsey₂ r V t s := by
  rw [isTransitiveRamsey₂_iff] at h ⊢
  intro c hc
  let σ : Fin 2 ≃ Fin 2 := _root_.Equiv.swap 0 1
  rcases h (σ ∘ c) (hc.comp_equiv σ) with ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · refine Or.inr ⟨S, hScard, isUniformMono_iff.mpr fun e he heS ↦ ?_⟩
    simpa [σ] using congrArg σ (isUniformMono_iff.mp hSmono e he heS)
  · refine Or.inl ⟨T, hTcard, isUniformMono_iff.mpr fun e he heT ↦ ?_⟩
    simpa [σ] using congrArg σ (isUniformMono_iff.mp hTmono e he heT)

/-- Any host satisfying `Finset.IsHypergraphRamsey` satisfies `Finset.IsTransitiveRamsey`. -/
theorem IsHypergraphRamsey.isTransitiveRamsey {r : ℕ} {V κ : Type*} [LinearOrder V] {k : κ → ℕ}
    (h : IsHypergraphRamsey r V k) : IsTransitiveRamsey r V k := by
  exact fun c _ ↦ isHypergraphRamsey_iff.mp h c

/-- Any host satisfying `Finset.IsHypergraphRamsey₂` satisfies `Finset.IsTransitiveRamsey₂`. -/
theorem IsHypergraphRamsey₂.isTransitiveRamsey₂ {r s t : ℕ} {V : Type*} [LinearOrder V]
    (h : IsHypergraphRamsey₂ r V s t) : IsTransitiveRamsey₂ r V s t := by
  exact fun c _ ↦ isHypergraphRamsey₂_iff.mp h c

/-- Finiteness of `Finset.IsTransitiveRamsey` via `Finset.exists_isHypergraphRamsey`. -/
theorem exists_isTransitiveRamsey (r : ℕ) {κ : Type*} [Finite κ] (k : κ → ℕ) :
    ∃ N : ℕ, IsTransitiveRamsey r (Fin N) k :=
  let ⟨N, hN⟩ := exists_isHypergraphRamsey r k
  ⟨N, hN.isTransitiveRamsey⟩

/-- Finiteness of `Finset.IsTransitiveRamsey₂` via `Finset.exists_isHypergraphRamsey₂`. -/
theorem exists_isTransitiveRamsey₂ (r s t : ℕ) :
    ∃ N : ℕ, IsTransitiveRamsey₂ r (Fin N) s t :=
  let ⟨N, hN⟩ := exists_isHypergraphRamsey₂ r s t
  ⟨N, hN.isTransitiveRamsey₂⟩

/-- Attainment of `Finset.IsTransitiveRamsey` at `Finset.transitiveRamsey r k`. -/
theorem isTransitiveRamsey_transitiveRamsey (r : ℕ) {κ : Type*} [Finite κ] (k : κ → ℕ) :
    IsTransitiveRamsey r (Fin (transitiveRamsey r k)) k := by
  exact Nat.sInf_mem (s := {N : ℕ | IsTransitiveRamsey r (Fin N) k}) (exists_isTransitiveRamsey r k)

/-- Attainment of `Finset.IsTransitiveRamsey₂` at `Finset.transitiveRamsey₂ r s t`. -/
theorem isTransitiveRamsey₂_transitiveRamsey₂ (r s t : ℕ) :
    IsTransitiveRamsey₂ r (Fin (transitiveRamsey₂ r s t)) s t := by
  exact Nat.sInf_mem (s := {N : ℕ | IsTransitiveRamsey₂ r (Fin N) s t})
    (exists_isTransitiveRamsey₂ r s t)

/-- Threshold characterization of `Finset.transitiveRamsey` for finite palettes `κ`. -/
@[simp, grind =]
theorem transitiveRamsey_le_iff {r N : ℕ} {κ : Type*} [Finite κ] {k : κ → ℕ} :
    transitiveRamsey r k ≤ N ↔ IsTransitiveRamsey r (Fin N) k := by
  exact ⟨fun hle ↦ IsTransitiveRamsey.of_orderEmbedding (Fin.castLEOrderEmb hle)
      (isTransitiveRamsey_transitiveRamsey r k),
    fun h ↦ Nat.sInf_le h⟩

/-- Threshold characterization of `Finset.transitiveRamsey₂`. -/
@[simp, grind =]
theorem transitiveRamsey₂_le_iff {r s t N : ℕ} :
    transitiveRamsey₂ r s t ≤ N ↔ IsTransitiveRamsey₂ r (Fin N) s t := by
  exact ⟨fun hle ↦ IsTransitiveRamsey₂.of_orderEmbedding (Fin.castLEOrderEmb hle)
      (isTransitiveRamsey₂_transitiveRamsey₂ r s t),
    fun h ↦ Nat.sInf_le h⟩

/-- Consistency between `Finset.transitiveRamsey` on `Fin 2` and `Finset.transitiveRamsey₂`. -/
theorem transitiveRamsey_fin_two (r s t : ℕ) :
    transitiveRamsey r (Fin.cases s (fun _ : Fin 1 ↦ t)) = transitiveRamsey₂ r s t := by
  apply le_antisymm
  · rw [transitiveRamsey_le_iff, isTransitiveRamsey_fin_two_iff]
    exact isTransitiveRamsey₂_transitiveRamsey₂ r s t
  · rw [transitiveRamsey₂_le_iff, ← isTransitiveRamsey_fin_two_iff]
    exact isTransitiveRamsey_transitiveRamsey r _

/-- Symmetry of `Finset.transitiveRamsey₂` in its two target sizes. -/
theorem transitiveRamsey₂_comm (r s t : ℕ) :
    transitiveRamsey₂ r s t = transitiveRamsey₂ r t s := by
  apply le_antisymm
  · exact transitiveRamsey₂_le_iff.mpr (isTransitiveRamsey₂_transitiveRamsey₂ r t s).symm
  · exact transitiveRamsey₂_le_iff.mpr (isTransitiveRamsey₂_transitiveRamsey₂ r s t).symm

/-- Monotonicity of `Finset.transitiveRamsey` in `k`. -/
theorem transitiveRamsey_mono {r : ℕ} {κ : Type*} [Finite κ] {k k' : κ → ℕ}
    (h : ∀ i, k i ≤ k' i) : transitiveRamsey r k ≤ transitiveRamsey r k' :=
  transitiveRamsey_le_iff.mpr ((isTransitiveRamsey_transitiveRamsey r k').mono h)

/-- Monotonicity of `Finset.transitiveRamsey₂` in both target arguments. -/
theorem transitiveRamsey₂_mono {r s s' t t' : ℕ} (hs : s ≤ s') (ht : t ≤ t') :
    transitiveRamsey₂ r s t ≤ transitiveRamsey₂ r s' t' :=
  transitiveRamsey₂_le_iff.mpr ((isTransitiveRamsey₂_transitiveRamsey₂ r s' t').mono hs ht)

/-- Universal upper bound `transitiveRamsey r k ≤ hypergraphRamsey r k`. -/
theorem transitiveRamsey_le_hypergraphRamsey {r : ℕ} {κ : Type*} [Finite κ] (k : κ → ℕ) :
    transitiveRamsey r k ≤ hypergraphRamsey r k :=
  transitiveRamsey_le_iff.mpr (isHypergraphRamsey_hypergraphRamsey r k).isTransitiveRamsey

/-- Universal two-color upper bound `transitiveRamsey₂ r s t ≤ hypergraphRamsey₂ r s t`. -/
theorem transitiveRamsey₂_le_hypergraphRamsey₂ (r s t : ℕ) :
    transitiveRamsey₂ r s t ≤ hypergraphRamsey₂ r s t :=
  transitiveRamsey₂_le_iff.mpr (isHypergraphRamsey₂_hypergraphRamsey₂ r s t).isTransitiveRamsey₂

/-- Constant colorings of any arity are transitive. -/
lemma isTransitiveColoring_const {V κ : Type*} [LinearOrder V] (r : ℕ) (i : κ) :
    IsTransitiveColoring r (fun _ : {e : Finset V // e.card = r} ↦ i) := by
  exact fun _ _ _ ↦ rfl

/-- Degenerate below-arity evaluation: if `s < r ∨ t < r`, then
`transitiveRamsey₂ r s t = min s t`. -/
theorem transitiveRamsey₂_eq_min_of_lt {r s t : ℕ} (h : s < r ∨ t < r) :
    transitiveRamsey₂ r s t = min s t := by
  apply le_antisymm
  · exact (transitiveRamsey₂_le_hypergraphRamsey₂ r s t).trans_eq (hypergraphRamsey₂_eq_min_of_lt h)
  · by_contra! hlt
    have hR := isTransitiveRamsey₂_transitiveRamsey₂ r s t
    rcases isTransitiveRamsey₂_iff.mp hR (fun _ ↦ 0) (isTransitiveColoring_const r 0) with
      ⟨S, hScard, _⟩ | ⟨T, hTcard, _⟩
    · have hle : S.card ≤ transitiveRamsey₂ r s t := by simpa using card_le_univ S
      omega
    · have hle : T.card ≤ transitiveRamsey₂ r s t := by simpa using card_le_univ T
      have hmin : min s t ≤ t := min_le_right s t
      omega

/-- Exact left boundary value `transitiveRamsey₂ r r t = t`. -/
@[simp]
theorem transitiveRamsey₂_self_left (r t : ℕ) : transitiveRamsey₂ r r t = t := by
  apply le_antisymm
  · exact (transitiveRamsey₂_le_hypergraphRamsey₂ r r t).trans_eq (hypergraphRamsey₂_self_left r t)
  · by_contra! hlt
    have hR := isTransitiveRamsey₂_transitiveRamsey₂ r r t
    rcases isTransitiveRamsey₂_iff.mp hR (fun _ ↦ 1) (isTransitiveColoring_const r 1) with
      ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, _⟩
    · have h10 : (1 : Fin 2) = 0 := isUniformMono_iff.mp hSmono S hScard Subset.rfl
      exact absurd h10 (by decide)
    · have hle : T.card ≤ transitiveRamsey₂ r r t := by simpa using card_le_univ T
      omega

/-- Exact right boundary value `transitiveRamsey₂ r s r = s`. -/
@[simp]
theorem transitiveRamsey₂_self_right (r s : ℕ) : transitiveRamsey₂ r s r = s := by
  rw [transitiveRamsey₂_comm, transitiveRamsey₂_self_left]

/-- Exact arity-`0` formula: `transitiveRamsey₂ 0 s t = max s t`. -/
@[simp]
theorem transitiveRamsey₂_zero (s t : ℕ) : transitiveRamsey₂ 0 s t = max s t := by
  apply le_antisymm
  · exact (transitiveRamsey₂_le_hypergraphRamsey₂ 0 s t).trans_eq (hypergraphRamsey₂_zero s t)
  · by_contra! hlt
    have hR := isTransitiveRamsey₂_transitiveRamsey₂ 0 s t
    rcases le_total s t with hst | hts
    · rw [max_eq_right hst] at hlt
      rcases isTransitiveRamsey₂_iff.mp hR (fun _ ↦ 1) (isTransitiveColoring_const 0 1) with
        ⟨S, _, hSmono⟩ | ⟨T, hTcard, _⟩
      · exact absurd (isUniformMono_iff.mp hSmono ∅ card_empty (empty_subset S)) (by decide)
      · have hle : T.card ≤ transitiveRamsey₂ 0 s t := by simpa using card_le_univ T
        omega
    · rw [max_eq_left hts] at hlt
      rcases isTransitiveRamsey₂_iff.mp hR (fun _ ↦ 0) (isTransitiveColoring_const 0 0) with
        ⟨S, hScard, _⟩ | ⟨T, _, hTmono⟩
      · have hle : S.card ≤ transitiveRamsey₂ 0 s t := by simpa using card_le_univ S
        omega
      · exact absurd (isUniformMono_iff.mp hTmono ∅ card_empty (empty_subset T)) (by decide)

/-- Every `1`-uniform coloring is transitive, because a `2`-element subset only has two
`1`-element subsets. -/
lemma isTransitiveColoring_one {V κ : Type*} [LinearOrder V]
    (c : {e : Finset V // e.card = 1} → κ) : IsTransitiveColoring 1 c := by
  rw [isTransitiveColoring_iff]
  intro f heq j
  fin_cases j
  · calc c ⟨Finset.univ.map ⟨f ∘ (0 : Fin 2).succAbove, _⟩, _⟩
        = c ⟨Finset.univ.map ⟨f ∘ Fin.succ, _⟩, by simp⟩ :=
          congrArg c (Subtype.ext (by ext x; simp [Fin.succAbove_zero]))
      _ = c ⟨Finset.univ.map ⟨f ∘ Fin.castSucc, _⟩, by simp⟩ := heq.symm
  · exact congrArg c (Subtype.ext (by ext x; simp))

/-- Exact two-color arity-`1` pigeonhole formula: for `1 ≤ s` and `1 ≤ t`,
`transitiveRamsey₂ 1 s t = s + t - 1`. -/
theorem transitiveRamsey₂_one {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    transitiveRamsey₂ 1 s t = s + t - 1 := by
  apply le_antisymm
  · exact (transitiveRamsey₂_le_hypergraphRamsey₂ 1 s t).trans_eq (hypergraphRamsey₂_one hs ht)
  · by_contra! hlt
    have hR : IsTransitiveRamsey₂ 1 (Fin (s + t - 2)) s t :=
      transitiveRamsey₂_le_iff.mp (by omega)
    let c : {e : Finset (Fin (s + t - 2)) // e.card = 1} → Fin 2 := fun e ↦
      if (card_eq_one.mp e.property).choose.val < s - 1 then 0 else 1
    rcases isTransitiveRamsey₂_iff.mp hR c (isTransitiveColoring_one c) with
      ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
    · have hsub : S ⊆ Finset.univ.filter (fun x : Fin (s + t - 2) ↦ x.val < s - 1) := by
        intro x hxS
        have hcx : c ⟨{x}, card_singleton x⟩ = 0 :=
          isUniformMono_iff.mp hSmono {x} (card_singleton x) (by simpa)
        have hch : (card_eq_one.mp (card_singleton x)).choose = x := by
          have hs := (card_eq_one.mp (card_singleton x)).choose_spec
          exact (mem_singleton.mp (by rw [← hs]; exact mem_singleton_self x)).symm
        simp only [c, hch] at hcx
        split_ifs at hcx with hlt'
        · exact mem_filter.mpr ⟨mem_univ x, hlt'⟩
        · exact absurd hcx (by decide)
      have hcard_fil :
          (Finset.univ.filter (fun x : Fin (s + t - 2) ↦ x.val < s - 1)).card ≤ s - 1 := by
        let φ : {x : Fin (s + t - 2) // x.val < s - 1} → Fin (s - 1) :=
            fun x ↦ ⟨x.val.val, x.property⟩
        have hφ : Function.Injective φ := fun a b h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))
        calc (Finset.univ.filter (fun x : Fin (s + t - 2) ↦ x.val < s - 1)).card
            = Fintype.card {x : Fin (s + t - 2) // x.val < s - 1} :=
              (Fintype.card_subtype _).symm
          _ ≤ Fintype.card (Fin (s - 1)) := Fintype.card_le_of_injective φ hφ
          _ = s - 1 := Fintype.card_fin _
      have := (card_le_card hsub).trans hcard_fil
      omega
    · have hsub : T ⊆ Finset.univ.filter (fun x : Fin (s + t - 2) ↦ s - 1 ≤ x.val) := by
        intro x hxT
        have hcx : c ⟨{x}, card_singleton x⟩ = 1 :=
          isUniformMono_iff.mp hTmono {x} (card_singleton x) (by simpa)
        have hch : (card_eq_one.mp (card_singleton x)).choose = x := by
          have hs := (card_eq_one.mp (card_singleton x)).choose_spec
          exact (mem_singleton.mp (by rw [← hs]; exact mem_singleton_self x)).symm
        simp only [c, hch] at hcx
        split_ifs at hcx with hlt'
        · exact absurd hcx (by decide)
        · exact mem_filter.mpr ⟨mem_univ x, not_lt.mp hlt'⟩
      have hcard_fil :
          (Finset.univ.filter (fun x : Fin (s + t - 2) ↦ s - 1 ≤ x.val)).card ≤ t - 1 := by
        let φ : {x : Fin (s + t - 2) // s - 1 ≤ x.val} → Fin (t - 1) :=
          fun x ↦ ⟨x.val.val - (s - 1), by have hx := x.val.isLt; have hle := x.property; omega⟩
        have hφ : Function.Injective φ := fun a b h ↦ by
          apply Subtype.ext; apply Fin.ext
          have ha := a.property; have hb := b.property; have hv := Fin.mk.inj h; omega
        calc (Finset.univ.filter (fun x : Fin (s + t - 2) ↦ s - 1 ≤ x.val)).card
            = Fintype.card {x : Fin (s + t - 2) // s - 1 ≤ x.val} :=
              (Fintype.card_subtype _).symm
          _ ≤ Fintype.card (Fin (t - 1)) := Fintype.card_le_of_injective φ hφ
          _ = t - 1 := Fintype.card_fin _
      have := (card_le_card hsub).trans hcard_fil
      omega

private lemma exists_gap_mem_Ioo_of_lt_sub {m r : ℕ} (g : Fin (r + 1) ↪o Fin m)
    (hgap : r < (g (Fin.last r)).val - (g 0).val) :
    ∃ u : Fin m, g 0 < u ∧ u < g (Fin.last r) ∧ u ∉ Set.range g := by
  classical
  have hr : 1 ≤ r := by
    by_contra! hr0
    have hz : r = 0 := by omega
    subst hz
    simp at hgap
  let A : Finset ℕ := Finset.Ioo (g 0).val (g (Fin.last r)).val
  let B₀ : Finset ℕ := Finset.univ.image (fun t : Fin (r + 1) ↦ (g t).val)
  let B : Finset ℕ := B₀.filter (fun v ↦ (g 0).val < v ∧ v < (g (Fin.last r)).val)
  have hlt_card : B.card < A.card := by
    have hA : A.card = (g (Fin.last r)).val - (g 0).val - 1 := by
      simp [A, Nat.card_Ioo]
    have h0_mem : (g 0).val ∈ B₀ := Finset.mem_image.mpr ⟨0, mem_univ 0, rfl⟩
    have h0_not : (g 0).val ∉ B := by simp [B]
    have hlast_mem : (g (Fin.last r)).val ∈ B₀ :=
      Finset.mem_image.mpr ⟨Fin.last r, mem_univ _, rfl⟩
    have hlast_not : (g (Fin.last r)).val ∉ B := by simp [B]
    have hne : (g 0).val ≠ (g (Fin.last r)).val :=
      Fin.lt_def.mp (g.strictMono (Fin.lt_def.mpr (by simp; omega))) |>.ne
    have hsub : insert (g 0).val (insert (g (Fin.last r)).val B) ⊆ B₀ := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact h0_mem
      · rcases mem_insert.mp hx with rfl | hx
        · exact hlast_mem
        · exact (mem_filter.mp hx).1
    have hB0 : B₀.card ≤ r + 1 := (card_image_le).trans (by simp)
    have hcard_ins : (insert (g 0).val (insert (g (Fin.last r)).val B)).card = B.card + 2 := by
      rw [card_insert_of_notMem, card_insert_of_notMem hlast_not]
      simp [hne, h0_not]
    have hle := card_le_card hsub
    omega
  obtain ⟨v, hvA, hvB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  have hvA' : (g 0).val < v ∧ v < (g (Fin.last r)).val := Finset.mem_Ioo.mp hvA
  have hvm : v < m := lt_trans hvA'.2 (g (Fin.last r)).isLt
  refine ⟨⟨v, hvm⟩, Fin.lt_def.mpr hvA'.1, Fin.lt_def.mpr hvA'.2, ?_⟩
  rintro ⟨t, ht⟩
  have hvt : (g t).val = v := congrArg Fin.val ht
  exact hvB (mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, mem_univ t, hvt⟩, hvA'⟩)

private lemma strictMono_fin_add_le {n m : ℕ} (g : Fin (n + 1) ↪o Fin m) (a : Fin (n + 1)) :
    (g 0).val + a.val ≤ (g a).val := by
  suffices h : ∀ k (x : Fin (n + 1)), x.val = k → (g 0).val + k ≤ (g x).val from
    h a.val a rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hx0 : x = 0 := Fin.ext hx
    subst hx0
    simp
  | succ k ih =>
    intro x hx
    let x' : Fin (n + 1) := ⟨k, by have := x.isLt; omega⟩
    have hlt : x' < x := Fin.lt_def.mpr (by simp [x', hx])
    have hstep : (g x').val < (g x).val := Fin.lt_def.mp (g.strictMono hlt)
    have ihval := ih x' rfl
    omega

/-- **Consecutive-tuple sufficiency for transitive colorings**: if `h : Fin m ↪o V` and every
consecutive `r`-tuple of `h` receives color `i` under a transitive coloring `c`, then the entire
image `univ.map h.toEmbedding` is `r`-uniformly monochromatic of color `i`. -/
theorem IsTransitiveColoring.isUniformMono_of_consecutive {V κ : Type*} [LinearOrder V]
    {m r : ℕ} {c : {e : Finset V // e.card = r} → κ} (hc : IsTransitiveColoring r c)
    (h : Fin m ↪o V) (i : κ)
    (hcon : ∀ (a : ℕ) (ha : a + r ≤ m),
      c ⟨Finset.univ.map
        ⟨fun t : Fin r ↦ h ⟨a + t.val, by omega⟩,
          fun u v huv ↦ Fin.ext (by have := Fin.mk.inj (h.injective huv); omega)⟩,
        by simp⟩ = i) :
    IsUniformMono r c i (Finset.univ.map h.toEmbedding) := by
  classical
  rw [isUniformMono_iff]
  intro e he hes
  let pre : Finset (Fin m) := Finset.univ.filter (fun u ↦ h u ∈ e)
  have hpre_map : pre.map h.toEmbedding = e := by
    ext x
    simp only [pre, mem_map, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hxe ↦ ?_⟩
    obtain ⟨u, _, rfl⟩ := mem_map.mp (hes hxe)
    exact ⟨u, hxe, rfl⟩
  have hpre_card : pre.card = r := by
    rw [← card_map h.toEmbedding, hpre_map, he]
  let g : Fin r ↪o Fin m := pre.orderEmbOfFin hpre_card
  have hg_map : Finset.univ.map (g.trans h).toEmbedding = e := by
    rw [← hpre_map]
    ext x
    simp only [mem_map, mem_univ, RelEmbedding.coe_toEmbedding, true_and, RelEmbedding.coe_trans,
      Function.comp_apply, g]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨pre.orderEmbOfFin hpre_card t, pre.orderEmbOfFin_mem hpre_card t, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(pre.orderIsoOfFin hpre_card).symm ⟨u, hu⟩,
        congrArg h (Subtype.mk.inj ((pre.orderIsoOfFin hpre_card).apply_symm_apply ⟨u, hu⟩))⟩
  suffices hmain : ∀ g₀ : Fin r ↪o Fin m,
      c ⟨Finset.univ.map (g₀.trans h).toEmbedding, by simp⟩ = i by
    exact (congrArg c (Subtype.ext hg_map.symm)).trans (hmain g)
  rcases r with _ | r'
  · intro g₀
    have ha0 : 0 + 0 ≤ m := Nat.zero_le m
    have h0 := hcon 0 ha0
    have hemp : Finset.univ.map (g₀.trans h).toEmbedding =
        Finset.univ.map
          ⟨fun t : Fin 0 ↦ h ⟨0 + t.val, by omega⟩,
            fun u v huv ↦ Fin.ext (by have := Fin.mk.inj (h.injective huv); omega)⟩ := by
      ext x; simp
    exact (congrArg c (Subtype.ext hemp)).trans h0
  · have hbound : ∀ (d : ℕ) (g₀ : Fin (r' + 1) ↪o Fin m),
        (g₀ (Fin.last r')).val - (g₀ 0).val ≤ d →
        c ⟨Finset.univ.map (g₀.trans h).toEmbedding, by simp⟩ = i := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro g₀ hd
        by_cases hconsec : (g₀ (Fin.last r')).val - (g₀ 0).val = r'
        · have hvals : ∀ t : Fin (r' + 1), (g₀ t).val = (g₀ 0).val + t.val := by
            intro t
            have hleft := strictMono_fin_add_le g₀ t
            have hright : (g₀ t).val + (r' - t.val) ≤ (g₀ (Fin.last r')).val := by
              suffices hmono : ∀ k : ℕ, ∀ b : Fin (r' + 1), r' - b.val = k →
                  (g₀ b).val + k ≤ (g₀ (Fin.last r')).val from hmono _ t rfl
              intro k
              induction k with
              | zero =>
                intro b hb
                have hblast : b = Fin.last r' :=
                  Fin.ext (by have := b.isLt; simp only [Fin.val_last]; omega)
                subst hblast; simp
              | succ k ihk =>
                intro b hb
                have hblt : b.val + 1 < r' + 1 := by omega
                let b' : Fin (r' + 1) := ⟨b.val + 1, hblt⟩
                have hlt : b < b' := Fin.lt_def.mpr (by simp [b'])
                have hstep : (g₀ b).val < (g₀ b').val := Fin.lt_def.mp (g₀.strictMono hlt)
                have ihval := ihk b' (by simp [b']; omega)
                omega
            omega
          have ha_le : (g₀ 0).val + (r' + 1) ≤ m := by
            have hltm := (g₀ (Fin.last r')).isLt
            omega
          have hcon_eq : Finset.univ.map (g₀.trans h).toEmbedding =
              Finset.univ.map
                ⟨fun t : Fin (r' + 1) ↦ h ⟨(g₀ 0).val + t.val, by omega⟩,
                  fun u v huv ↦ Fin.ext (by have := Fin.mk.inj (h.injective huv); omega)⟩ := by
            congr 1
            exact DFunLike.ext _ _ fun t ↦ congrArg h (Fin.ext (hvals t))
          exact (congrArg c (Subtype.ext hcon_eq)).trans (hcon _ ha_le)
        · have hmin_diff : r' ≤ (g₀ (Fin.last r')).val - (g₀ 0).val := by
            have h0 := strictMono_fin_add_le g₀ (Fin.last r')
            simp only [Fin.val_last] at h0
            omega
          have hgap : r' < (g₀ (Fin.last r')).val - (g₀ 0).val := by omega
          obtain ⟨u, hu_gt, hu_lt, hu_not⟩ := exists_gap_mem_Ioo_of_lt_sub g₀ hgap
          let S : Finset (Fin m) := insert u (Finset.univ.map g₀.toEmbedding)
          have hu_mem : u ∉ Finset.univ.map g₀.toEmbedding := by
            simp only [mem_map, mem_univ, RelEmbedding.coe_toEmbedding, true_and]
            rintro ⟨t, rfl⟩
            exact hu_not ⟨t, rfl⟩
          have hScard : S.card = r' + 2 := by
            rw [card_insert_of_notMem hu_mem, card_map, card_fin]
          let f₀ : Fin (r' + 2) ↪o Fin m := S.orderEmbOfFin hScard
          have hf0_min : f₀ 0 = g₀ 0 := by
            have hSne : S.Nonempty := ⟨u, mem_insert_self _ _⟩
            have hf0_eq : f₀ 0 = S.min' hSne := by
              apply le_antisymm
              · simp only [le_min'_iff]
                intro y hy
                obtain ⟨t, rfl⟩ := (S.range_orderEmbOfFin hScard).symm.subset hy
                exact f₀.monotone (Fin.zero_le t)
              · exact min'_le S _ (orderEmbOfFin_mem S hScard 0)
            rw [hf0_eq]
            apply le_antisymm
            · exact min'_le S _ (mem_insert_of_mem (mem_map.mpr ⟨0, mem_univ _, rfl⟩))
            · simp only [le_min'_iff, mem_insert, mem_map, mem_univ,
                RelEmbedding.coe_toEmbedding, true_and, S]
              rintro y (rfl | ⟨t, rfl⟩)
              · exact hu_gt.le
              · exact g₀.monotone (Fin.zero_le t)
          have hf0_max : f₀ (Fin.last (r' + 1)) = g₀ (Fin.last r') := by
            have hSne : S.Nonempty := ⟨u, mem_insert_self _ _⟩
            have hflast_eq : f₀ (Fin.last (r' + 1)) = S.max' hSne := by
              apply le_antisymm
              · exact le_max' S _ (orderEmbOfFin_mem S hScard _)
              · simp only [max'_le_iff]
                intro y hy
                obtain ⟨t, rfl⟩ := (S.range_orderEmbOfFin hScard).symm.subset hy
                exact f₀.monotone (Fin.le_last t)
            rw [hflast_eq]
            apply le_antisymm
            · simp only [max'_le_iff, mem_insert, mem_map, mem_univ,
                RelEmbedding.coe_toEmbedding, true_and, S]
              rintro y (rfl | ⟨t, rfl⟩)
              · exact hu_lt.le
              · exact g₀.monotone (Fin.le_last t)
            · exact le_max' S _ (mem_insert_of_mem (mem_map.mpr ⟨Fin.last r', mem_univ _, rfl⟩))
          let gL : Fin (r' + 1) ↪o Fin m :=
            { toFun := f₀ ∘ Fin.castSucc
              inj' := f₀.injective.comp (Fin.castSucc_injective _)
              map_rel_iff' := by intro a b; simp [f₀.le_iff_le] }
          let gR : Fin (r' + 1) ↪o Fin m :=
            { toFun := f₀ ∘ Fin.succ
              inj' := f₀.injective.comp (Fin.succ_injective _)
              map_rel_iff' := by intro a b; simp [f₀.le_iff_le] }
          have hgL_lt : (gL (Fin.last r')).val - (gL 0).val <
              (g₀ (Fin.last r')).val - (g₀ 0).val := by
            have h0 : gL 0 = g₀ 0 := hf0_min
            have hlt : f₀ (Fin.castSucc (Fin.last r')) < f₀ (Fin.last (r' + 1)) :=
              f₀.strictMono (Fin.castSucc_lt_last _)
            rw [hf0_max] at hlt
            have h1 : gL (Fin.last r') < g₀ (Fin.last r') := hlt
            have h0le : (g₀ 0).val ≤ (gL (Fin.last r')).val :=
              Fin.le_def.mp (h0 ▸ gL.monotone (Fin.zero_le _))
            have h1lt : (gL (Fin.last r')).val < (g₀ (Fin.last r')).val := Fin.lt_def.mp h1
            have h0val : (gL 0).val = (g₀ 0).val := congrArg Fin.val h0
            omega
          have hgR_lt : (gR (Fin.last r')).val - (gR 0).val <
              (g₀ (Fin.last r')).val - (g₀ 0).val := by
            have h1 : gR (Fin.last r') = g₀ (Fin.last r') := hf0_max
            have hlt : f₀ 0 < f₀ (Fin.succ 0) := f₀.strictMono (Fin.succ_pos _)
            rw [hf0_min] at hlt
            have h0 : g₀ 0 < gR 0 := hlt
            have h0lt : (g₀ 0).val < (gR 0).val := Fin.lt_def.mp h0
            have hle : (gR 0).val ≤ (g₀ (Fin.last r')).val :=
              Fin.le_def.mp (h1 ▸ gR.monotone (Fin.zero_le _))
            have h1val : (gR (Fin.last r')).val = (g₀ (Fin.last r')).val := congrArg Fin.val h1
            omega
          have ihL : c ⟨Finset.univ.map (gL.trans h).toEmbedding, by simp⟩ = i :=
            ih _ (lt_of_lt_of_le hgL_lt hd) gL le_rfl
          have ihR : c ⟨Finset.univ.map (gR.trans h).toEmbedding, by simp⟩ = i :=
            ih _ (lt_of_lt_of_le hgR_lt hd) gR le_rfl
          have hu_S : u ∈ S := mem_insert_self _ _
          obtain ⟨k, hk⟩ := (S.range_orderEmbOfFin hScard).symm.subset hu_S
          have hk_eq : f₀ k = u := hk
          have heq_LR :
              c ⟨Finset.univ.map ⟨(f₀.trans h) ∘ Fin.castSucc,
                  (f₀.trans h).injective.comp (Fin.castSucc_injective _)⟩, by simp⟩ =
                c ⟨Finset.univ.map ⟨(f₀.trans h) ∘ Fin.succ,
                  (f₀.trans h).injective.comp (Fin.succ_injective _)⟩, by simp⟩ :=
            ihL.trans ihR.symm
          have htrans := hc (f₀.trans h) heq_LR k
          have hk_map : Finset.univ.map
              ⟨(f₀.trans h) ∘ k.succAbove,
                (f₀.trans h).injective.comp Fin.succAbove_right_injective⟩ =
              Finset.univ.map (g₀.trans h).toEmbedding := by
            have hk_set : Finset.univ.map
                ⟨f₀ ∘ k.succAbove, f₀.injective.comp Fin.succAbove_right_injective⟩ =
                Finset.univ.map g₀.toEmbedding := by
              have herase : S.erase u = Finset.univ.map g₀.toEmbedding := erase_insert hu_mem
              rw [← herase]
              ext y
              simp only [mem_map, mem_univ, Function.Embedding.coeFn_mk, Function.comp_apply,
                true_and, mem_erase]
              constructor
              · rintro ⟨t, rfl⟩
                exact ⟨hk_eq ▸ f₀.injective.ne (Fin.succAbove_ne k t),
                  orderEmbOfFin_mem S hScard _⟩
              · rintro ⟨hyu, hyS⟩
                obtain ⟨z, hz⟩ := (S.range_orderEmbOfFin hScard).symm.subset hyS
                have hzk : z ≠ k := fun hzk ↦ hyu (hz.symm.trans (congrArg f₀ hzk) |>.trans hk_eq)
                obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hzk
                exact ⟨t, hz⟩
            ext x
            have hx_iff : (∃ a : Fin (r' + 1), h (f₀ (k.succAbove a)) = x) ↔
                ∃ b : Fin (r' + 1), h (g₀ b) = x := by
              constructor
              · rintro ⟨a, rfl⟩
                have ha_mem : f₀ (k.succAbove a) ∈ Finset.univ.map g₀.toEmbedding := by
                  rw [← hk_set]
                  exact mem_map.mpr ⟨a, mem_univ a, rfl⟩
                obtain ⟨b, _, hb⟩ := mem_map.mp ha_mem
                exact ⟨b, congrArg h hb⟩
              · rintro ⟨b, rfl⟩
                have hb_mem : g₀ b ∈ Finset.univ.map
                    ⟨f₀ ∘ k.succAbove, f₀.injective.comp Fin.succAbove_right_injective⟩ := by
                  rw [hk_set]
                  exact mem_map.mpr ⟨b, mem_univ b, rfl⟩
                obtain ⟨a, _, ha⟩ := mem_map.mp hb_mem
                exact ⟨a, congrArg h ha⟩
            simpa using hx_iff
          calc c ⟨Finset.univ.map (g₀.trans h).toEmbedding, by simp⟩
              = c ⟨Finset.univ.map ⟨(f₀.trans h) ∘ k.succAbove,
                  (f₀.trans h).injective.comp Fin.succAbove_right_injective⟩, by simp⟩ :=
                congrArg c (Subtype.ext hk_map.symm)
            _ = c ⟨Finset.univ.map ⟨(f₀.trans h) ∘ Fin.castSucc,
                  (f₀.trans h).injective.comp (Fin.castSucc_injective _)⟩, by simp⟩ := htrans
            _ = i := ihL
    exact fun g₀ ↦ hbound _ g₀ le_rfl

end FunctorialityAndBoundary

end Finset
