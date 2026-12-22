module

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.DoublyLexical
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Free-Entry Reconstruction and Tree Embedding for $\Gamma$-Free Matrices

Structural combinatorics of $\Gamma$-free Boolean biadjacency matrices
(`¬ SimpleGraph.HasGammaSubmatrix`) and finite forests.

Given a Boolean matrix `M : Fin m → Fin n → Bool`, an entry `(i, j)` is *forced*
(`PaperLib.SimpleGraph.IsForcedGammaEntry M i j`) if there exist `i₁ < i` and `j₁ < j` with
`M i₁ j₁ = true`, `M i₁ j = true`, and `M i j₁ = true`, and is *free*
(`PaperLib.SimpleGraph.IsFreeGammaEntry M i j`) if `M i j = true` and `(i, j)` is not forced.

Under standard Lean axioms, this module establishes:
1. **Free-entry reconstruction** (`PaperLib.SimpleGraph.eq_of_isFreeGammaEntry_iff`): any
   $\Gamma$-free Boolean matrix `M` is uniquely determined by its set of free entries.
2. **Peeling and BFS tree embedding**
   (`PaperLib.SimpleGraph.card_isFreeGammaEntry_le_of_isTree_free`): if `M : Fin m → Fin n → Bool`
   is a $\Gamma$-free biadjacency matrix of a bipartite simple graph `G` that is `T`-free for a
   finite tree `T` on `Fin k` (`1 ≤ k`), then `M` has at most `2 * k ^ 2 * (m + n)` free entries.
3. **Forest-to-tree induced embedding**
   (`PaperLib.SimpleGraph.exists_isTree_embedding_of_isAcyclic`): every finite acyclic simple
   graph `F` embeds as an induced subgraph into a nonempty finite tree on `Fin k` (`1 ≤ k`).

## Main definitions

- `PaperLib.SimpleGraph.IsForcedGammaEntry`: predicate asserting that an entry `(i, j)` of a
  Boolean matrix `M` is forced by earlier `true` entries forming three corners of a $2 \times 2$
  submatrix.
- `PaperLib.SimpleGraph.IsFreeGammaEntry`: predicate asserting that `(i, j)` is a `true` entry of
  `M` that is not forced.

## Main results

- `PaperLib.SimpleGraph.isForcedGammaEntry_iff`, `PaperLib.SimpleGraph.isFreeGammaEntry_iff`:
  characterizations of forced and free entries.
- `PaperLib.SimpleGraph.eq_of_isFreeGammaEntry_iff`: unique reconstruction of a $\Gamma$-free
  Boolean matrix from its set of free entries.
- `PaperLib.SimpleGraph.card_isFreeGammaEntry_le_of_isTree_free`: linear upper bound
  `2 * k ^ 2 * (m + n)` on the number of free entries of a $\Gamma$-free biadjacency matrix of a
  `T`-free bipartite graph.
- `PaperLib.SimpleGraph.exists_isTree_embedding_of_isAcyclic`: induced embedding of any finite
  forest into a nonempty finite tree on `Fin k` (`1 ≤ k`).

## References

* J. P. Spinrad, *Nonredundant 1's in $\Gamma$-free matrices*, SIAM J. Discrete Math. 8 (1995),
  251–257. doi:10.1137/S0895480193251289
* V. Lozin and V. Zamaraev, *Boundary properties of factorial classes of graphs*, J. Graph Theory
  78 (2015), 207–218, Theorem 3. doi:10.1002/jgt.21802
* A. Lubiw, *Doubly lexical orderings of matrices*, SIAM J. Comput. 16 (1987), 854–879.
  doi:10.1137/0216057
* Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, *Graph
  parameters, implicit representations and factorial properties*, arXiv:2303.04453 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Forced Entries, Free Entries, and Reconstruction -/

section FreeEntries

/-- An entry `(i, j)` of a Boolean matrix `M` is *forced* by the $\Gamma$-free closure if there
exist `i₁ < i` and `j₁ < j` with `M i₁ j₁ = true`, `M i₁ j = true`, and `M i j₁ = true`. -/
def IsForcedGammaEntry {m n : ℕ} (M : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) : Prop :=
  ∃ (i₁ : Fin m) (j₁ : Fin n),
    i₁ < i ∧ j₁ < j ∧ M i₁ j₁ = true ∧ M i₁ j = true ∧ M i j₁ = true

/-- Characterization of `PaperLib.SimpleGraph.IsForcedGammaEntry`. -/
theorem isForcedGammaEntry_iff {m n : ℕ} {M : Fin m → Fin n → Bool} {i : Fin m} {j : Fin n} :
    IsForcedGammaEntry M i j ↔
      ∃ (i₁ : Fin m) (j₁ : Fin n),
        i₁ < i ∧ j₁ < j ∧ M i₁ j₁ = true ∧ M i₁ j = true ∧ M i j₁ = true := by
  rfl

/-- An entry `(i, j)` of a Boolean matrix `M` is *free* if `M i j = true` and `(i, j)` is not
forced by earlier `true` entries. -/
def IsFreeGammaEntry {m n : ℕ} (M : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) : Prop :=
  M i j = true ∧ ¬ IsForcedGammaEntry M i j

/-- Characterization of `PaperLib.SimpleGraph.IsFreeGammaEntry`. -/
theorem isFreeGammaEntry_iff {m n : ℕ} {M : Fin m → Fin n → Bool} {i : Fin m} {j : Fin n} :
    IsFreeGammaEntry M i j ↔ M i j = true ∧ ¬ IsForcedGammaEntry M i j := by
  rfl

/-- **Free-entry reconstruction of $\Gamma$-free matrices**: two $\Gamma$-free Boolean matrices of
the same dimensions with the same free entries are equal. -/
theorem eq_of_isFreeGammaEntry_iff {m n : ℕ} {M₁ M₂ : Fin m → Fin n → Bool}
    (hΓ₁ : ¬ HasGammaSubmatrix M₁) (hΓ₂ : ¬ HasGammaSubmatrix M₂)
    (hfree : ∀ i j, IsFreeGammaEntry M₁ i j ↔ IsFreeGammaEntry M₂ i j) : M₁ = M₂ := by
  have haux : ∀ s : ℕ, ∀ (i : Fin m) (j : Fin n), i.val + j.val = s → M₁ i j = M₂ i j := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro i j hij
      have hforced_iff : IsForcedGammaEntry M₁ i j ↔ IsForcedGammaEntry M₂ i j := by
        constructor <;> rintro ⟨i₁, j₁, hi, hj, h11, h12, h21⟩
        · refine ⟨i₁, j₁, hi, hj, ?_, ?_, ?_⟩
          · rwa [← ih (i₁.val + j₁.val) (by omega) i₁ j₁ rfl]
          · rwa [← ih (i₁.val + j.val) (by omega) i₁ j rfl]
          · rwa [← ih (i.val + j₁.val) (by omega) i j₁ rfl]
        · refine ⟨i₁, j₁, hi, hj, ?_, ?_, ?_⟩
          · rwa [ih (i₁.val + j₁.val) (by omega) i₁ j₁ rfl]
          · rwa [ih (i₁.val + j.val) (by omega) i₁ j rfl]
          · rwa [ih (i.val + j₁.val) (by omega) i j₁ rfl]
      by_cases hf : IsForcedGammaEntry M₁ i j
      · have h1 : M₁ i j = true := by
          by_contra hne
          have hfalse : M₁ i j = false := Bool.eq_false_iff.mpr hne
          obtain ⟨i₁, j₁, hi, hj, h11, h12, h21⟩ := hf
          exact hΓ₁ (hasGammaSubmatrix_iff.mpr ⟨i₁, i, j₁, j, hi, hj, h11, h12, h21, hfalse⟩)
        have h2 : M₂ i j = true := by
          by_contra hne
          have hfalse : M₂ i j = false := Bool.eq_false_iff.mpr hne
          obtain ⟨i₁, j₁, hi, hj, h11, h12, h21⟩ := hforced_iff.mp hf
          exact hΓ₂ (hasGammaSubmatrix_iff.mpr ⟨i₁, i, j₁, j, hi, hj, h11, h12, h21, hfalse⟩)
        rw [h1, h2]
      · have hf₂ : ¬ IsForcedGammaEntry M₂ i j := mt hforced_iff.mpr hf
        exact Bool.eq_iff_iff.mpr
          ⟨fun h1 ↦ ((hfree i j).mp ⟨h1, hf⟩).1, fun h2 ↦ ((hfree i j).mpr ⟨h2, hf₂⟩).1⟩
  funext i j
  exact haux (i.val + j.val) i j rfl

private lemma unique_col_of_isFreeGammaEntry_and_earlier_row {m n : ℕ}
    {M : Fin m → Fin n → Bool} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ < i₂)
    (hf₁ : IsFreeGammaEntry M i₂ j₁) (hf₂ : IsFreeGammaEntry M i₂ j₂)
    (h1 : M i₁ j₁ = true) (h2 : M i₁ j₂ = true) : j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · exact absurd ⟨i₁, j₁, hi, hlt, h1, h2, hf₁.1⟩ hf₂.2
  · exact heq
  · exact absurd ⟨i₁, j₂, hi, hgt, h2, h1, hf₂.1⟩ hf₁.2

private lemma unique_row_of_isFreeGammaEntry_and_earlier_col {m n : ℕ}
    {M : Fin m → Fin n → Bool} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hj : j₁ < j₂)
    (hf₁ : IsFreeGammaEntry M i₁ j₂) (hf₂ : IsFreeGammaEntry M i₂ j₂)
    (h1 : M i₁ j₁ = true) (h2 : M i₂ j₁ = true) : i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
  · exact absurd ⟨i₁, j₁, hlt, hj, h1, hf₁.1, h2⟩ hf₂.2
  · exact heq
  · exact absurd ⟨i₂, j₁, hgt, hj, h2, hf₂.1, h1⟩ hf₁.2

private lemma eq_false_of_lt_of_later_col {m n : ℕ} {M : Fin m → Fin n → Bool}
    (hΓ : ¬ HasGammaSubmatrix M) {a g : Fin m} {p b : Fin n}
    (hag : a < g) (hpb : p < b) (hgp : M g p = true) (hap : M a p = true)
    (hgb : M g b = false ∨ IsFreeGammaEntry M g b) : M a b = false := by
  cases h : M a b with
  | false => rfl
  | true =>
      exfalso
      rcases hgb with hfalse | hfree
      · exact hΓ (hasGammaSubmatrix_iff.mpr ⟨a, g, p, b, hag, hpb, hap, h, hgp, hfalse⟩)
      · exact hfree.2 ⟨a, p, hag, hpb, hap, h, hgp⟩

private lemma eq_false_of_lt_of_later_row {m n : ℕ} {M : Fin m → Fin n → Bool}
    (hΓ : ¬ HasGammaSubmatrix M) {p a : Fin m} {b g : Fin n}
    (hpa : p < a) (hbg : b < g) (hpg : M p g = true) (hpb : M p b = true)
    (hag : M a g = false ∨ IsFreeGammaEntry M a g) : M a b = false := by
  cases h : M a b with
  | false => rfl
  | true =>
      exfalso
      rcases hag with hfalse | hfree
      · exact hΓ (hasGammaSubmatrix_iff.mpr ⟨p, a, b, g, hpa, hbg, hpb, hpg, h, hfalse⟩)
      · exact hfree.2 ⟨p, b, hpa, hbg, hpb, hpg, h⟩

end FreeEntries

/-! ### 2. Peeling and Greedy BFS Tree Embedding -/

section PeelingAndEmbedding

private lemma card_filter_exists_le {α β : Type*}
    (cand : Finset α) (prev : Finset β) (P : β → α → Prop)
    [DecidablePred fun q ↦ ∃ s ∈ prev, P s q]
    (huniq : ∀ s ∈ prev, ∀ q₁ ∈ cand, ∀ q₂ ∈ cand, P s q₁ → P s q₂ → q₁ = q₂) :
    (cand.filter fun q ↦ ∃ s ∈ prev, P s q).card ≤ prev.card := by
  classical
  have hsub : (cand.filter fun q ↦ ∃ s ∈ prev, P s q) ⊆
      prev.biUnion fun s ↦ cand.filter (P s) := by
    intro q hq
    obtain ⟨hq_c, s, hs, hP⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hq_c, hP⟩⟩
  calc (cand.filter fun q ↦ ∃ s ∈ prev, P s q).card
      ≤ (prev.biUnion fun s ↦ cand.filter (P s)).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ prev, (cand.filter (P s)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ prev, 1 := Finset.sum_le_sum fun s hs ↦ Finset.card_le_one.mpr fun q₁ h1 q₂ h2 ↦
        huniq s hs q₁ (Finset.mem_filter.mp h1).1 q₂ (Finset.mem_filter.mp h2).1
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    _ = prev.card := by simp

private noncomputable def peelSet {m n : ℕ} (D : ℕ) (E₀ : Finset (Fin m × Fin n)) :
    ℕ → Finset (Fin m × Fin n)
  | 0 => E₀
  | t + 1 =>
      let Et := peelSet D E₀ t
      Et.filter fun p ↦
        D ≤ (Et.filter fun q ↦ q.1 = p.1 ∧ q.2 < p.2).card ∧
        D ≤ (Et.filter fun q ↦ q.2 = p.2 ∧ q.1 < p.1).card

private lemma peelSet_subset_zero {m n : ℕ} (D : ℕ) (E₀ : Finset (Fin m × Fin n)) :
    ∀ t : ℕ, peelSet D E₀ t ⊆ E₀
  | 0 => Finset.Subset.refl _
  | t + 1 => (Finset.filter_subset _ _).trans (peelSet_subset_zero D E₀ t)

private lemma card_row_bad_le {m n : ℕ} (D : ℕ) (E : Finset (Fin m × Fin n)) (i : Fin m) :
    (E.filter fun p ↦ p.1 = i ∧ (E.filter fun q ↦ q.1 = i ∧ q.2 < p.2).card < D).card ≤ D := by
  set S := E.filter fun p ↦ p.1 = i ∧ (E.filter fun q ↦ q.1 = i ∧ q.2 < p.2).card < D
  by_contra hgt
  push Not at hgt
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨pmax, hpmax_mem, hpmax_le⟩ := Finset.exists_max_image S (fun p ↦ p.2) hne
  have hsub : S.erase pmax ⊆ E.filter fun q ↦ q.1 = i ∧ q.2 < pmax.2 := by
    intro q hq
    have hq_ne : q ≠ pmax := (Finset.mem_erase.mp hq).1
    have hq_S : q ∈ S := (Finset.mem_erase.mp hq).2
    have hq_E : q ∈ E := (Finset.mem_filter.mp hq_S).1
    have hq1 : q.1 = i := (Finset.mem_filter.mp hq_S).2.1
    have hp1 : pmax.1 = i := (Finset.mem_filter.mp hpmax_mem).2.1
    have hle : q.2 ≤ pmax.2 := hpmax_le q hq_S
    have hne2 : q.2 ≠ pmax.2 := fun h2 ↦ hq_ne (Prod.ext (hq1.trans hp1.symm) h2)
    exact Finset.mem_filter.mpr ⟨hq_E, hq1, lt_of_le_of_ne hle hne2⟩
  have hcard1 : S.card - 1 ≤ (E.filter fun q ↦ q.1 = i ∧ q.2 < pmax.2).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hpmax_mem] at this
  have hlt : (E.filter fun q ↦ q.1 = i ∧ q.2 < pmax.2).card < D :=
    (Finset.mem_filter.mp hpmax_mem).2.2
  omega

private lemma card_col_bad_le {m n : ℕ} (D : ℕ) (E : Finset (Fin m × Fin n)) (j : Fin n) :
    (E.filter fun p ↦ p.2 = j ∧ (E.filter fun q ↦ q.2 = j ∧ q.1 < p.1).card < D).card ≤ D := by
  set S := E.filter fun p ↦ p.2 = j ∧ (E.filter fun q ↦ q.2 = j ∧ q.1 < p.1).card < D
  by_contra hgt
  push Not at hgt
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨pmax, hpmax_mem, hpmax_le⟩ := Finset.exists_max_image S (fun p ↦ p.1) hne
  have hsub : S.erase pmax ⊆ E.filter fun q ↦ q.2 = j ∧ q.1 < pmax.1 := by
    intro q hq
    have hq_ne : q ≠ pmax := (Finset.mem_erase.mp hq).1
    have hq_S : q ∈ S := (Finset.mem_erase.mp hq).2
    have hq_E : q ∈ E := (Finset.mem_filter.mp hq_S).1
    have hq2 : q.2 = j := (Finset.mem_filter.mp hq_S).2.1
    have hp2 : pmax.2 = j := (Finset.mem_filter.mp hpmax_mem).2.1
    have hle : q.1 ≤ pmax.1 := hpmax_le q hq_S
    have hne1 : q.1 ≠ pmax.1 := fun h1 ↦ hq_ne (Prod.ext h1 (hq2.trans hp2.symm))
    exact Finset.mem_filter.mpr ⟨hq_E, hq2, lt_of_le_of_ne hle hne1⟩
  have hcard1 : S.card - 1 ≤ (E.filter fun q ↦ q.2 = j ∧ q.1 < pmax.1).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hpmax_mem] at this
  have hlt : (E.filter fun q ↦ q.2 = j ∧ q.1 < pmax.1).card < D :=
    (Finset.mem_filter.mp hpmax_mem).2.2
  omega

private lemma card_peelSet_step {m n : ℕ} (D : ℕ) (E₀ : Finset (Fin m × Fin n)) (t : ℕ) :
    (peelSet D E₀ t).card ≤ (peelSet D E₀ (t + 1)).card + D * (m + n) := by
  set E := peelSet D E₀ t
  set badR : Finset (Fin m × Fin n) :=
    Finset.univ.biUnion fun i : Fin m ↦
      E.filter fun p ↦ p.1 = i ∧ (E.filter fun q ↦ q.1 = i ∧ q.2 < p.2).card < D
  set badC : Finset (Fin m × Fin n) :=
    Finset.univ.biUnion fun j : Fin n ↦
      E.filter fun p ↦ p.2 = j ∧ (E.filter fun q ↦ q.2 = j ∧ q.1 < p.1).card < D
  have hcov : E ⊆ peelSet D E₀ (t + 1) ∪ (badR ∪ badC) := by
    intro p hp
    by_cases h1 : D ≤ (E.filter fun q ↦ q.1 = p.1 ∧ q.2 < p.2).card
    · by_cases h2 : D ≤ (E.filter fun q ↦ q.2 = p.2 ∧ q.1 < p.1).card
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩)
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.mpr
          ⟨p.2, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, rfl, Nat.lt_of_not_ge h2⟩⟩
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      exact Finset.mem_biUnion.mpr
        ⟨p.1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, rfl, Nat.lt_of_not_ge h1⟩⟩
  have hbadR : badR.card ≤ D * m := by
    calc badR.card
        ≤ ∑ i : Fin m, (E.filter fun p ↦
            p.1 = i ∧ (E.filter fun q ↦ q.1 = i ∧ q.2 < p.2).card < D).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin m, D := Finset.sum_le_sum fun i _ ↦ card_row_bad_le D E i
      _ = D * m := by simp [Nat.mul_comm]
  have hbadC : badC.card ≤ D * n := by
    calc badC.card
        ≤ ∑ j : Fin n, (E.filter fun p ↦
            p.2 = j ∧ (E.filter fun q ↦ q.2 = j ∧ q.1 < p.1).card < D).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum fun j _ ↦ card_col_bad_le D E j
      _ = D * n := by simp [Nat.mul_comm]
  calc E.card
      ≤ (peelSet D E₀ (t + 1) ∪ (badR ∪ badC)).card := Finset.card_le_card hcov
    _ ≤ (peelSet D E₀ (t + 1)).card + (badR ∪ badC).card := Finset.card_union_le _ _
    _ ≤ (peelSet D E₀ (t + 1)).card + (badR.card + badC.card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ (peelSet D E₀ (t + 1)).card + (D * m + D * n) :=
        Nat.add_le_add_left (Nat.add_le_add hbadR hbadC) _
    _ = (peelSet D E₀ (t + 1)).card + D * (m + n) := by rw [Nat.mul_add]

private lemma card_le_card_peelSet_add {m n : ℕ} (D : ℕ) (E₀ : Finset (Fin m × Fin n)) :
    ∀ h : ℕ, E₀.card ≤ (peelSet D E₀ h).card + h * D * (m + n)
  | 0 => by simp [peelSet]
  | h + 1 => by
      have ih := card_le_card_peelSet_add D E₀ h
      have hstep := card_peelSet_step D E₀ h
      have hring : (h + 1) * D * (m + n) = D * (m + n) + h * D * (m + n) := by ring
      omega

private lemma card_fin_lt_le {k : ℕ} (t : ℕ) :
    (Finset.univ.filter fun s : Fin k ↦ s.val < t).card ≤ t := by
  set prev : Finset (Fin k) := Finset.univ.filter fun s : Fin k ↦ s.val < t
  have hinj_val : Set.InjOn Fin.val (prev : Set (Fin k)) := fun _ _ _ _ h ↦ Fin.ext h
  have hsub : prev.image Fin.val ⊆ Finset.range t := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
  calc prev.card = (prev.image Fin.val).card := (Finset.card_image_of_injOn hinj_val).symm
    _ ≤ (Finset.range t).card := Finset.card_le_card hsub
    _ = t := Finset.card_range t

private lemma exists_tree_matrix_embedding {k m n : ℕ} (hk : 1 ≤ k)
    (T : SimpleGraph (Fin k)) (hT : T.IsTree)
    {M : Fin m → Fin n → Bool} (hΓ : ¬ HasGammaSubmatrix M)
    (E₀ : Finset (Fin m × Fin n))
    (hE₀ : ∀ p, p ∈ E₀ ↔ IsFreeGammaEntry M p.1 p.2)
    (hne : (peelSet (2 * k) E₀ k).Nonempty) :
    ∃ φ : Fin k → Fin m ⊕ Fin n, Function.Injective φ ∧
      (∀ u v : Fin k, ∀ i j, φ u = .inl i → φ v = .inr j → (M i j = true ↔ T.Adj u v)) ∧
      (∀ u v : Fin k, T.Adj u v → (φ u).isLeft ≠ (φ v).isLeft) := by
  classical
  let r₀ : Fin k := ⟨0, hk⟩
  let ord : Equiv.Perm (Fin k) := Tuple.sort (fun u : Fin k ↦ T.dist r₀ u)
  have hord_mono : ∀ {a b : Fin k}, a ≤ b → T.dist r₀ (ord a) ≤ T.dist r₀ (ord b) :=
    fun h ↦ Tuple.monotone_sort (fun u : Fin k ↦ T.dist r₀ u) h
  have hord_zero : ord ⟨0, hk⟩ = r₀ := by
    have hle : T.dist r₀ (ord ⟨0, hk⟩) ≤ T.dist r₀ (ord (ord.symm r₀)) :=
      hord_mono (Fin.le_def.mpr (Nat.zero_le _))
    rw [ord.apply_symm_apply, T.dist_self] at hle
    exact (hT.vertexLength_eq_zero_iff (o := r₀)).mp (Nat.eq_zero_of_le_zero hle)
  have hdist_lt : ∀ u : Fin k, T.dist r₀ u < k := by
    intro u
    have hcard := hT.card_ancestorFinset r₀ u
    have hle : (hT.ancestorFinset r₀ u).card ≤ Fintype.card (Fin k) := Finset.card_le_univ _
    simp only [Fintype.card_fin, vertexLength_def] at hcard hle
    omega
  have hpar_lt : ∀ s : Fin k, 0 < s.val →
      (ord.symm (hT.treeParent r₀ (ord s))).val < s.val := by
    intro s hs
    have hne_r₀ : ord s ≠ r₀ := fun h ↦ by
      have : s = ⟨0, hk⟩ := ord.injective (h.trans hord_zero.symm)
      rw [this] at hs
      exact Nat.lt_irrefl 0 hs
    have hdist_par := hT.vertexLength_treeParent_add_one (o := r₀) hne_r₀
    simp only [vertexLength_def] at hdist_par
    by_contra hge
    have hle : s ≤ ord.symm (hT.treeParent r₀ (ord s)) := Fin.le_def.mpr (Nat.not_lt.mp hge)
    have hmono := hord_mono hle
    rw [ord.apply_symm_apply] at hmono
    omega
  have hadj_prev_iff : ∀ {s₁ s₂ : Fin k}, s₁.val < s₂.val →
      (T.Adj (ord s₁) (ord s₂) ↔ ord s₁ = hT.treeParent r₀ (ord s₂)) := by
    intro s₁ s₂ hlt
    have hne_r₀ : ord s₂ ≠ r₀ := fun h ↦ by
      have : s₂ = ⟨0, hk⟩ := ord.injective (h.trans hord_zero.symm)
      rw [this] at hlt
      exact Nat.not_lt_zero _ hlt
    constructor
    · intro hadj
      rcases (hT.adj_iff_isChild_or_isChild (o := r₀)).mp hadj with hc | hc
      · exact (hT.isAncestor_treeParent_of_isChild hc).symm
      · have hdist_eq := hc.vertexLength_eq
        simp only [vertexLength_def] at hdist_eq
        have hmono := hord_mono (Fin.le_def.mpr hlt.le)
        omega
    · intro heq
      rw [heq]
      exact hT.adj_treeParent hne_r₀
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hne
  let Inv (t : ℕ) (φ : Fin k → Fin m ⊕ Fin n) : Prop :=
    φ ⟨0, hk⟩ = .inl i₀ ∧
    (∀ s : Fin k, s.val < t → ((φ s).isLeft ↔ Even (T.dist r₀ (ord s)))) ∧
    (∀ s₁ s₂ : Fin k, s₁.val < t → s₂.val < t → φ s₁ = φ s₂ → s₁ = s₂) ∧
    (∀ s : Fin k, s.val < t → 0 < s.val →
      let p := ord.symm (hT.treeParent r₀ (ord s))
      (∀ i j, φ p = .inl i → φ s = .inr j →
        (i, j) ∈ peelSet (2 * k) E₀ (k - T.dist r₀ (ord s))) ∧
      (∀ i j, φ p = .inr j → φ s = .inl i →
        (i, j) ∈ peelSet (2 * k) E₀ (k - T.dist r₀ (ord s)))) ∧
    (∀ s₁ s₂ : Fin k, s₁.val < t → s₂.val < t → ∀ i j,
      φ s₁ = .inl i → φ s₂ = .inr j → (M i j = true ↔ T.Adj (ord s₁) (ord s₂)))
  have hbuild : ∀ t : ℕ, 1 ≤ t → t ≤ k → ∃ φ : Fin k → Fin m ⊕ Fin n, Inv t φ := by
    intro t ht1 htk
    induction t, ht1 using Nat.le_induction with
    | base =>
      refine ⟨fun _ ↦ .inl i₀, rfl, ?_, ?_, ?_, ?_⟩
      · intro s hs
        have hs0 : s = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
        subst hs0
        simp [hord_zero]
      · intro s₁ s₂ h1 h2 _
        exact Fin.ext (by omega)
      · intro s hs hpos
        omega
      · intro _ _ _ _ _ _ _ h2
        exact absurd h2 (by simp)
    | succ t ht1 ih =>
      obtain ⟨φ, h0, hside, hinj, hpeel, hadj⟩ := ih (by omega)
      let s₀ : Fin k := ⟨t, htk⟩
      let p : Fin k := ord.symm (hT.treeParent r₀ (ord s₀))
      have hs₀_pos : 0 < s₀.val := by dsimp [s₀]; omega
      have hs₀_ne_r₀ : ord s₀ ≠ r₀ := fun h ↦ by
        have : s₀ = ⟨0, hk⟩ := ord.injective (h.trans hord_zero.symm)
        have hval : t = 0 := congrArg Fin.val this
        omega
      have hp_lt : p.val < t := hpar_lt s₀ hs₀_pos
      have hp_ne_s₀ : p ≠ s₀ := fun h ↦ by
        have : p.val = t := congrArg Fin.val h
        omega
      have hdist_p_add : T.dist r₀ (ord p) + 1 = T.dist r₀ (ord s₀) := by
        simpa [p, vertexLength_def] using hT.vertexLength_treeParent_add_one (o := r₀) hs₀_ne_r₀
      have hdist_s₀_lt : T.dist r₀ (ord s₀) < k := hdist_lt (ord s₀)
      let prev : Finset (Fin k) := Finset.univ.filter fun s : Fin k ↦ s.val < t
      have hprev_card : prev.card ≤ t := card_fin_lt_le t
      have hfree_edge : ∀ {s₁ s₂ : Fin k}, s₁.val < t → s₂.val < t →
          T.Adj (ord s₁) (ord s₂) → ∀ i j, φ s₁ = .inl i → φ s₂ = .inr j →
          IsFreeGammaEntry M i j := by
        intro s₁ s₂ h1 h2 hadj12 i j hφ1 hφ2
        rcases lt_trichotomy s₁.val s₂.val with hlt | heq | hgt
        · have hpar := (hadj_prev_iff hlt).mp hadj12
          have hp_eq : ord.symm (hT.treeParent r₀ (ord s₂)) = s₁ := by
            rw [← hpar, ord.symm_apply_apply]
          have hmem := (hpeel s₂ h2 (by omega)).1 i j (by simpa [hp_eq] using hφ1) hφ2
          exact (hE₀ (i, j)).mp (peelSet_subset_zero _ _ _ hmem)
        · exact absurd (Fin.ext heq ▸ hadj12) (T.loopless.irrefl _)
        · have hpar := (hadj_prev_iff hgt).mp hadj12.symm
          have hp_eq : ord.symm (hT.treeParent r₀ (ord s₁)) = s₂ := by
            rw [← hpar, ord.symm_apply_apply]
          have hmem := (hpeel s₁ h1 (by omega)).2 i j (by simpa [hp_eq] using hφ2) hφ1
          exact (hE₀ (i, j)).mp (peelSet_subset_zero _ _ _ hmem)
      let Esub := peelSet (2 * k) E₀ (k - T.dist r₀ (ord s₀))
      by_cases heven : Even (T.dist r₀ (ord s₀))
      · -- Even distance `≥ 2`: `φ p = .inr jp` and `p` has parent `g` with `φ g = .inl ig`.
        have hdist_s₀_ge2 : 2 ≤ T.dist r₀ (ord s₀) := by
          have := hT.vertexLength_pos_of_ne (o := r₀) hs₀_ne_r₀
          obtain ⟨r, hr⟩ := heven; omega
        have hp_odd : ¬ Even (T.dist r₀ (ord p)) := by
          rw [← hdist_p_add, Nat.even_add_one] at heven; exact heven
        cases hφp : φ p with
        | inl _ => exact absurd ((hside p hp_lt).mp (by simp [hφp])) hp_odd
        | inr jp =>
            have hp_pos : 0 < p.val := by
              by_contra h0p
              have hp0 : p = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
              rw [hp0, hord_zero, T.dist_self] at hdist_p_add; omega
            let g : Fin k := ord.symm (hT.treeParent r₀ (ord p))
            have hg_lt_t : g.val < t := lt_trans (hpar_lt p hp_pos) hp_lt
            have hp_ne_r₀ : ord p ≠ r₀ := fun h ↦ by
              have : p = ⟨0, hk⟩ := ord.injective (h.trans hord_zero.symm)
              rw [this] at hp_pos; exact Nat.lt_irrefl 0 hp_pos
            have hdist_g_add : T.dist r₀ (ord g) + 1 = T.dist r₀ (ord p) := by
              simpa [g, vertexLength_def] using
                hT.vertexLength_treeParent_add_one (o := r₀) hp_ne_r₀
            have hg_even : Even (T.dist r₀ (ord g)) := by
              have : Even (T.dist r₀ (ord g) + 2) := by
                rw [show T.dist r₀ (ord g) + 2 = T.dist r₀ (ord s₀) by omega]; exact heven
              simpa [Nat.even_add] using this
            cases hφg : φ g with
            | inr _ =>
                have : (φ g).isLeft := (hside g hg_lt_t).mpr hg_even
                simp [hφg] at this
            | inl ig =>
                have hpeel_p : (ig, jp) ∈ peelSet (2 * k) E₀ (k - T.dist r₀ (ord p)) :=
                  (hpeel p hp_lt hp_pos).1 ig jp hφg hφp
                have hstep_eq : k - T.dist r₀ (ord p) = (k - T.dist r₀ (ord s₀)) + 1 := by omega
                rw [hstep_eq] at hpeel_p
                let cand := Esub.filter fun q ↦ q.2 = jp ∧ q.1 < ig
                have hcand_card : 2 * k ≤ cand.card := (Finset.mem_filter.mp hpeel_p).2.2
                let badInj := cand.filter fun q ↦ ∃ s ∈ prev, φ s = .inl q.1
                let badAdj := cand.filter fun q ↦
                  ∃ s ∈ prev, s ≠ p ∧ ∃ j, φ s = .inr j ∧ M q.1 j = true
                have hbadInj_card : badInj.card ≤ prev.card :=
                  card_filter_exists_le cand prev (fun s q ↦ φ s = .inl q.1)
                    fun s _ q₁ h1 q₂ h2 hP1 hP2 ↦
                      Prod.ext (Sum.inl.inj (hP1.symm.trans hP2))
                        ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm)
                have hbadAdj_card : badAdj.card ≤ prev.card := by
                  refine card_filter_exists_le cand prev
                    (fun s q ↦ s ≠ p ∧ ∃ j, φ s = .inr j ∧ M q.1 j = true) ?_
                  intro s hs q₁ hq₁ q₂ hq₂ ⟨hsnep, j₁, hφs₁, hM1⟩ ⟨_, j₂, hφs₂, hM2⟩
                  have hj12 : j₁ = j₂ := Sum.inr.inj (hφs₁.symm.trans hφs₂)
                  subst hj12
                  have hs_lt : s.val < t := (Finset.mem_filter.mp hs).2
                  have hq₁_2 : q₁.2 = jp := (Finset.mem_filter.mp hq₁).2.1
                  have hq₂_2 : q₂.2 = jp := (Finset.mem_filter.mp hq₂).2.1
                  have hq₁_free : IsFreeGammaEntry M q₁.1 jp := by
                    have := (hE₀ q₁).mp (peelSet_subset_zero _ _ _ (Finset.mem_filter.mp hq₁).1)
                    rwa [hq₁_2] at this
                  have hq₂_free : IsFreeGammaEntry M q₂.1 jp := by
                    have := (hE₀ q₂).mp (peelSet_subset_zero _ _ _ (Finset.mem_filter.mp hq₂).1)
                    rwa [hq₂_2] at this
                  rcases lt_trichotomy j₁ jp with hlt | heqj | hgt
                  · exact Prod.ext
                      (unique_row_of_isFreeGammaEntry_and_earlier_col hlt hq₁_free hq₂_free hM1 hM2)
                      (hq₁_2.trans hq₂_2.symm)
                  · subst heqj
                    exact absurd (hinj s p hs_lt hp_lt (hφs₁.trans hφp.symm)) hsnep
                  · exfalso
                    have hgp_true : M ig jp = true :=
                      ((hE₀ (ig, jp)).mp (peelSet_subset_zero _ _ _ hpeel_p)).1
                    have hgs_opt : M ig j₁ = false ∨ IsFreeGammaEntry M ig j₁ := by
                      by_cases hTgs : T.Adj (ord g) (ord s)
                      · exact Or.inr (hfree_edge hg_lt_t hs_lt hTgs ig j₁ hφg hφs₁)
                      · exact Or.inl (Bool.eq_false_iff.mpr fun ht ↦
                          hTgs ((hadj g s hg_lt_t hs_lt ig j₁ hφg hφs₁).mp ht))
                    have hfalse := eq_false_of_lt_of_later_col hΓ
                      (Finset.mem_filter.mp hq₁).2.2 hgt hgp_true hq₁_free.1 hgs_opt
                    rw [hfalse] at hM1; exact Bool.false_ne_true hM1
                have hdiff_ne : (cand \ (badInj ∪ badAdj)).Nonempty := by
                  refine Finset.card_pos.mp ?_
                  have h1 := Finset.card_union_le badInj badAdj
                  have h2 := Finset.card_sdiff_add_card_inter cand (badInj ∪ badAdj)
                  have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := cand)
                    (s₂ := badInj ∪ badAdj))
                  omega
                obtain ⟨q, hq_diff⟩ := hdiff_ne
                have hq_cand : q ∈ cand := (Finset.mem_sdiff.mp hq_diff).1
                have hq_notBad : q ∉ badInj ∪ badAdj := (Finset.mem_sdiff.mp hq_diff).2
                have hq_Esub : q ∈ Esub := (Finset.mem_filter.mp hq_cand).1
                have hq_2 : q.2 = jp := (Finset.mem_filter.mp hq_cand).2.1
                let φ' : Fin k → Fin m ⊕ Fin n := Function.update φ s₀ (.inl q.1)
                refine ⟨φ', ?_, ?_, ?_, ?_, ?_⟩
                · simp [φ', s₀, show (⟨0, hk⟩ : Fin k) ≠ ⟨t, htk⟩ by
                    intro h; have := congrArg Fin.val h; dsimp at this; omega, h0]
                · intro s hs
                  by_cases hss : s = s₀
                  · subst hss; simp [φ', heven]
                  · have hs' : s.val < t := by have : s.val ≠ t := fun h ↦ hss (Fin.ext h); omega
                    simpa [φ', hss] using hside s hs'
                · intro s₁ s₂ h1 h2 heq
                  by_cases h10 : s₁ = s₀ <;> by_cases h20 : s₂ = s₀
                  · exact h10.trans h20.symm
                  · exfalso; subst h10
                    have h2' : s₂.val < t := by have : s₂.val ≠ t := fun h ↦ h20 (Fin.ext h); omega
                    simp only [φ', Function.update_self, Function.update_of_ne h20] at heq
                    exact hq_notBad (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨hq_cand, s₂,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'⟩, heq.symm⟩))
                  · exfalso; subst h20
                    have h1' : s₁.val < t := by have : s₁.val ≠ t := fun h ↦ h10 (Fin.ext h); omega
                    simp only [φ', Function.update_self, Function.update_of_ne h10] at heq
                    exact hq_notBad (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨hq_cand, s₁,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩, heq⟩))
                  · have h1' : s₁.val < t := by have : s₁.val ≠ t := fun h ↦ h10 (Fin.ext h); omega
                    have h2' : s₂.val < t := by have : s₂.val ≠ t := fun h ↦ h20 (Fin.ext h); omega
                    simp only [φ', Function.update_of_ne h10, Function.update_of_ne h20] at heq
                    exact hinj s₁ s₂ h1' h2' heq
                · intro s hs hpos
                  by_cases hss : s = s₀
                  · subst hss
                    constructor
                    · intro _ _ _ hφs
                      simp only [φ', Function.update_self] at hφs
                      exact absurd hφs (by simp)
                    · intro i j hφp' hφs'
                      have hφp'' : φ p = .inr j := by
                        simpa [φ', p, Function.update_of_ne hp_ne_s₀] using hφp'
                      simp only [φ', Function.update_self] at hφs'
                      have hi : i = q.1 := Sum.inl.inj hφs'.symm
                      have hj : j = jp := Sum.inr.inj (hφp''.symm.trans hφp)
                      subst hi; subst hj
                      have hqeq : (q.1, q.2) = q := Prod.eta q
                      rw [← hq_2, hqeq]; exact hq_Esub
                  · have hs' : s.val < t := by have : s.val ≠ t := fun h ↦ hss (Fin.ext h); omega
                    have hp'_ne : ord.symm (hT.treeParent r₀ (ord s)) ≠ s₀ := fun h ↦ by
                      have hlt := hpar_lt s hpos
                      have : (ord.symm (hT.treeParent r₀ (ord s))).val = t := congrArg Fin.val h
                      omega
                    simpa [φ', Function.update_of_ne hss, Function.update_of_ne hp'_ne] using
                      hpeel s hs' hpos
                · intro s₁ s₂ h1 h2 i j hφ1 hφ2
                  have h2_ne : s₂ ≠ s₀ := fun h20 ↦ by
                    subst h20; simp only [φ', Function.update_self] at hφ2
                    exact absurd hφ2 (by simp)
                  have h2' : s₂.val < t := by have : s₂.val ≠ t := fun h ↦ h2_ne (Fin.ext h); omega
                  simp only [φ', Function.update_of_ne h2_ne] at hφ2
                  by_cases h10 : s₁ = s₀
                  · subst h10
                    simp only [φ', Function.update_self] at hφ1
                    have hi : i = q.1 := Sum.inl.inj hφ1.symm
                    subst hi
                    by_cases hs2p : s₂ = p
                    · subst hs2p
                      have hj : j = jp := Sum.inr.inj (hφ2.symm.trans hφp)
                      have hMtrue : M q.1 j = true := by
                        have := ((hE₀ q).mp (peelSet_subset_zero _ _ _ hq_Esub)).1
                        rwa [hq_2, ← hj] at this
                      have hTadj : T.Adj (ord s₀) (ord p) :=
                        ((hadj_prev_iff hp_lt).mpr (ord.apply_symm_apply _)).symm
                      exact iff_of_true hMtrue hTadj
                    · have hMfalse : M q.1 j ≠ true := fun htrue ↦
                        hq_notBad (Finset.mem_union_right _
                          (Finset.mem_filter.mpr ⟨hq_cand, s₂,
                            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'⟩,
                            hs2p, j, hφ2, htrue⟩))
                      have hTnot : ¬ T.Adj (ord s₀) (ord s₂) := fun hadj' ↦ by
                        have := (hadj_prev_iff h2').mp hadj'.symm
                        exact hs2p (ord.injective (this.trans (ord.apply_symm_apply _).symm))
                      exact iff_of_false hMfalse hTnot
                  · have h1' : s₁.val < t := by have : s₁.val ≠ t := fun h ↦ h10 (Fin.ext h); omega
                    simp only [φ', Function.update_of_ne h10] at hφ1
                    exact hadj s₁ s₂ h1' h2' i j hφ1 hφ2
      · -- Odd distance: `φ p = .inl ip`.
        have hp_even : Even (T.dist r₀ (ord p)) := by
          rw [← hdist_p_add, Nat.even_add_one] at heven
          exact not_not.mp heven
        cases hφp : φ p with
        | inr _ =>
            have : (φ p).isLeft := (hside p hp_lt).mpr hp_even
            simp [hφp] at this
        | inl ip =>
            have hex_good : ∃ j : Fin n, (ip, j) ∈ Esub ∧
                (∀ s ∈ prev, φ s ≠ .inr j) ∧
                (∀ s ∈ prev, s ≠ p → ∀ i, φ s = .inl i → M i j = false) := by
              by_cases hdist1 : T.dist r₀ (ord s₀) = 1
              · have hp0 : p = ⟨0, hk⟩ := by
                  have hd0 : T.dist r₀ (ord p) = 0 := by omega
                  exact ord.injective
                    (((hT.vertexLength_eq_zero_iff (o := r₀)).mp hd0).trans hord_zero.symm)
                have hip : ip = i₀ := Sum.inl.inj (hφp.symm.trans (by rw [hp0, h0]))
                have hk_eq : k = (k - T.dist r₀ (ord s₀)) + 1 := by omega
                have hij₀' : (ip, j₀) ∈ peelSet (2 * k) E₀ ((k - T.dist r₀ (ord s₀)) + 1) := by
                  rw [hip, ← hk_eq]; exact hij₀
                let cand := Esub.filter fun q ↦ q.1 = ip ∧ q.2 < j₀
                have hcand_card : 2 * k ≤ cand.card := (Finset.mem_filter.mp hij₀').2.1
                let badInj := cand.filter fun q ↦ ∃ s ∈ prev, φ s = .inr q.2
                have hbadInj_card : badInj.card ≤ prev.card :=
                  card_filter_exists_le cand prev (fun s q ↦ φ s = .inr q.2)
                    fun s _ q₁ h1 q₂ h2 hP1 hP2 ↦
                      Prod.ext
                        ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm)
                        (Sum.inr.inj (hP1.symm.trans hP2))
                have hdiff_ne : (cand \ badInj).Nonempty := by
                  refine Finset.card_pos.mp ?_
                  have h2 := Finset.card_sdiff_add_card_inter cand badInj
                  have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := cand)
                    (s₂ := badInj))
                  omega
                obtain ⟨q, hq_diff⟩ := hdiff_ne
                have hq_cand : q ∈ cand := (Finset.mem_sdiff.mp hq_diff).1
                have hq_notBad : q ∉ badInj := (Finset.mem_sdiff.mp hq_diff).2
                have hq_Esub : q ∈ Esub := (Finset.mem_filter.mp hq_cand).1
                have hq_1 : q.1 = ip := (Finset.mem_filter.mp hq_cand).2.1
                refine ⟨q.2, by rw [← hq_1, Prod.eta q]; exact hq_Esub, ?_, ?_⟩
                · intro s hs hEq
                  exact hq_notBad (Finset.mem_filter.mpr ⟨hq_cand, s, hs, hEq⟩)
                · intro s hs hsnep i hφs
                  exfalso
                  have hs_lt : s.val < t := (Finset.mem_filter.mp hs).2
                  have hse : Even (T.dist r₀ (ord s)) := (hside s hs_lt).mp (by simp [hφs])
                  have hsle : T.dist r₀ (ord s) ≤ 1 := by
                    rw [← hdist1]; exact hord_mono (Fin.le_def.mpr hs_lt.le)
                  have hs0' : T.dist r₀ (ord s) = 0 := by obtain ⟨r, hr⟩ := hse; omega
                  have hsr₀ : ord s = r₀ := (hT.vertexLength_eq_zero_iff (o := r₀)).mp hs0'
                  exact hsnep ((ord.injective (hsr₀.trans hord_zero.symm)).trans hp0.symm)
              · have hp_pos : 0 < p.val := by
                  by_contra h0p
                  have hp0 : p = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
                  rw [hp0, hord_zero, T.dist_self] at hdist_p_add
                  exact hdist1 (by omega)
                let g : Fin k := ord.symm (hT.treeParent r₀ (ord p))
                have hg_lt_t : g.val < t := lt_trans (hpar_lt p hp_pos) hp_lt
                have hp_ne_r₀ : ord p ≠ r₀ := fun h ↦ by
                  have : p = ⟨0, hk⟩ := ord.injective (h.trans hord_zero.symm)
                  rw [this] at hp_pos; exact Nat.lt_irrefl 0 hp_pos
                have hdist_g_add : T.dist r₀ (ord g) + 1 = T.dist r₀ (ord p) := by
                  simpa [g, vertexLength_def] using
                    hT.vertexLength_treeParent_add_one (o := r₀) hp_ne_r₀
                have hg_odd : ¬ Even (T.dist r₀ (ord g)) := by
                  rw [← hdist_g_add, Nat.even_add_one] at hp_even; exact hp_even
                cases hφg : φ g with
                | inl _ => exact absurd ((hside g hg_lt_t).mp (by simp [hφg])) hg_odd
                | inr jg =>
                    have hpeel_p : (ip, jg) ∈ peelSet (2 * k) E₀ (k - T.dist r₀ (ord p)) :=
                      (hpeel p hp_lt hp_pos).2 ip jg hφg hφp
                    have hstep_eq : k - T.dist r₀ (ord p) = (k - T.dist r₀ (ord s₀)) + 1 := by omega
                    rw [hstep_eq] at hpeel_p
                    let cand := Esub.filter fun q ↦ q.1 = ip ∧ q.2 < jg
                    have hcand_card : 2 * k ≤ cand.card := (Finset.mem_filter.mp hpeel_p).2.1
                    let badInj := cand.filter fun q ↦ ∃ s ∈ prev, φ s = .inr q.2
                    let badAdj := cand.filter fun q ↦
                      ∃ s ∈ prev, s ≠ p ∧ ∃ i, φ s = .inl i ∧ M i q.2 = true
                    have hbadInj_card : badInj.card ≤ prev.card :=
                      card_filter_exists_le cand prev (fun s q ↦ φ s = .inr q.2)
                        fun s _ q₁ h1 q₂ h2 hP1 hP2 ↦
                          Prod.ext
                            ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm)
                            (Sum.inr.inj (hP1.symm.trans hP2))
                    have hbadAdj_card : badAdj.card ≤ prev.card := by
                      refine card_filter_exists_le cand prev
                        (fun s q ↦ s ≠ p ∧ ∃ i, φ s = .inl i ∧ M i q.2 = true) ?_
                      intro s hs q₁ hq₁ q₂ hq₂ ⟨hsnep, i₁, hφs₁, hM1⟩ ⟨_, i₂, hφs₂, hM2⟩
                      have hi12 : i₁ = i₂ := Sum.inl.inj (hφs₁.symm.trans hφs₂)
                      subst hi12
                      have hs_lt : s.val < t := (Finset.mem_filter.mp hs).2
                      have hq₁_1 : q₁.1 = ip := (Finset.mem_filter.mp hq₁).2.1
                      have hq₂_1 : q₂.1 = ip := (Finset.mem_filter.mp hq₂).2.1
                      have hq₁_free : IsFreeGammaEntry M ip q₁.2 := by
                        have := (hE₀ q₁).mp (peelSet_subset_zero _ _ _ (Finset.mem_filter.mp hq₁).1)
                        rwa [hq₁_1] at this
                      have hq₂_free : IsFreeGammaEntry M ip q₂.2 := by
                        have := (hE₀ q₂).mp (peelSet_subset_zero _ _ _ (Finset.mem_filter.mp hq₂).1)
                        rwa [hq₂_1] at this
                      rcases lt_trichotomy i₁ ip with hlt | heqi | hgt
                      · exact Prod.ext (hq₁_1.trans hq₂_1.symm)
                          (unique_col_of_isFreeGammaEntry_and_earlier_row hlt hq₁_free hq₂_free
                            hM1 hM2)
                      · subst heqi
                        exact absurd (hinj s p hs_lt hp_lt (hφs₁.trans hφp.symm)) hsnep
                      · exfalso
                        have hpg_true : M ip jg = true :=
                          ((hE₀ (ip, jg)).mp (peelSet_subset_zero _ _ _ hpeel_p)).1
                        have hsg_opt : M i₁ jg = false ∨ IsFreeGammaEntry M i₁ jg := by
                          by_cases hTsg : T.Adj (ord s) (ord g)
                          · exact Or.inr (hfree_edge hs_lt hg_lt_t hTsg i₁ jg hφs₁ hφg)
                          · exact Or.inl (Bool.eq_false_iff.mpr fun ht ↦
                              hTsg ((hadj s g hs_lt hg_lt_t i₁ jg hφs₁ hφg).mp ht))
                        have hfalse := eq_false_of_lt_of_later_row hΓ
                          hgt (Finset.mem_filter.mp hq₁).2.2 hpg_true hq₁_free.1 hsg_opt
                        rw [hfalse] at hM1; exact Bool.false_ne_true hM1
                    have hdiff_ne : (cand \ (badInj ∪ badAdj)).Nonempty := by
                      refine Finset.card_pos.mp ?_
                      have h1 := Finset.card_union_le badInj badAdj
                      have h2 := Finset.card_sdiff_add_card_inter cand (badInj ∪ badAdj)
                      have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := cand)
                        (s₂ := badInj ∪ badAdj))
                      omega
                    obtain ⟨q, hq_diff⟩ := hdiff_ne
                    have hq_cand : q ∈ cand := (Finset.mem_sdiff.mp hq_diff).1
                    have hq_notBad : q ∉ badInj ∪ badAdj := (Finset.mem_sdiff.mp hq_diff).2
                    have hq_Esub : q ∈ Esub := (Finset.mem_filter.mp hq_cand).1
                    have hq_1 : q.1 = ip := (Finset.mem_filter.mp hq_cand).2.1
                    refine ⟨q.2, by rw [← hq_1, Prod.eta q]; exact hq_Esub, ?_, ?_⟩
                    · intro s hs hEq
                      exact hq_notBad (Finset.mem_union_left _
                        (Finset.mem_filter.mpr ⟨hq_cand, s, hs, hEq⟩))
                    · intro s hs hsnep i hφs
                      exact Bool.eq_false_iff.mpr fun htrue ↦
                        hq_notBad (Finset.mem_union_right _
                          (Finset.mem_filter.mpr ⟨hq_cand, s, hs, hsnep, i, hφs, htrue⟩))
            obtain ⟨j, hj_Esub, hj_unused, hj_nonadj⟩ := hex_good
            let φ' : Fin k → Fin m ⊕ Fin n := Function.update φ s₀ (.inr j)
            refine ⟨φ', ?_, ?_, ?_, ?_, ?_⟩
            · simp [φ', s₀, show (⟨0, hk⟩ : Fin k) ≠ ⟨t, htk⟩ by
                intro h; have := congrArg Fin.val h; dsimp at this; omega, h0]
            · intro s hs
              by_cases hss : s = s₀
              · subst hss; simp [φ', heven]
              · have hs' : s.val < t := by have : s.val ≠ t := fun h ↦ hss (Fin.ext h); omega
                simpa [φ', hss] using hside s hs'
            · intro s₁ s₂ h1 h2 heq
              by_cases h10 : s₁ = s₀ <;> by_cases h20 : s₂ = s₀
              · exact h10.trans h20.symm
              · exfalso; subst h10
                have h2' : s₂.val < t := by have : s₂.val ≠ t := fun h ↦ h20 (Fin.ext h); omega
                simp only [φ', Function.update_self, Function.update_of_ne h20] at heq
                exact hj_unused s₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'⟩) heq.symm
              · exfalso; subst h20
                have h1' : s₁.val < t := by have : s₁.val ≠ t := fun h ↦ h10 (Fin.ext h); omega
                simp only [φ', Function.update_self, Function.update_of_ne h10] at heq
                exact hj_unused s₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩) heq
              · have h1' : s₁.val < t := by have : s₁.val ≠ t := fun h ↦ h10 (Fin.ext h); omega
                have h2' : s₂.val < t := by have : s₂.val ≠ t := fun h ↦ h20 (Fin.ext h); omega
                simp only [φ', Function.update_of_ne h10, Function.update_of_ne h20] at heq
                exact hinj s₁ s₂ h1' h2' heq
            · intro s hs hpos
              by_cases hss : s = s₀
              · subst hss
                constructor
                · intro i j' hφp' hφs'
                  have hφp'' : φ p = .inl i := by
                    simpa [φ', p, Function.update_of_ne hp_ne_s₀] using hφp'
                  simp only [φ', Function.update_self] at hφs'
                  have hi : i = ip := Sum.inl.inj (hφp''.symm.trans hφp)
                  have hj' : j' = j := Sum.inr.inj hφs'.symm
                  subst hi; subst hj'
                  exact hj_Esub
                · intro _ _ _ hφs
                  simp only [φ', Function.update_self] at hφs
                  exact absurd hφs (by simp)
              · have hs' : s.val < t := by have : s.val ≠ t := fun h ↦ hss (Fin.ext h); omega
                have hp'_ne : ord.symm (hT.treeParent r₀ (ord s)) ≠ s₀ := fun h ↦ by
                  have hlt := hpar_lt s hpos
                  have : (ord.symm (hT.treeParent r₀ (ord s))).val = t := congrArg Fin.val h
                  omega
                simpa [φ', Function.update_of_ne hss, Function.update_of_ne hp'_ne] using
                  hpeel s hs' hpos
            · intro s₁ s₂ h1 h2 i j' hφ1 hφ2
              have h1_ne : s₁ ≠ s₀ := fun h10 ↦ by
                subst h10; simp only [φ', Function.update_self] at hφ1
                exact absurd hφ1 (by simp)
              have h1' : s₁.val < t := by have : s₁.val ≠ t := fun h ↦ h1_ne (Fin.ext h); omega
              simp only [φ', Function.update_of_ne h1_ne] at hφ1
              by_cases h20 : s₂ = s₀
              · subst h20
                simp only [φ', Function.update_self] at hφ2
                have hj' : j' = j := Sum.inr.inj hφ2.symm
                by_cases hs1p : s₁ = p
                · subst hs1p
                  have hi : i = ip := Sum.inl.inj (hφ1.symm.trans hφp)
                  have hMtrue : M i j' = true := by
                    rw [hi, hj']
                    exact ((hE₀ (ip, j)).mp (peelSet_subset_zero _ _ _ hj_Esub)).1
                  have hTadj : T.Adj (ord p) (ord s₀) :=
                    (hadj_prev_iff hp_lt).mpr (ord.apply_symm_apply _)
                  exact iff_of_true hMtrue hTadj
                · have hMfalse : M i j' ≠ true := by
                    rw [hj',
                      hj_nonadj s₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩) hs1p i hφ1]
                    exact Bool.false_ne_true
                  have hTnot : ¬ T.Adj (ord s₁) (ord s₀) := fun hadj' ↦ by
                    have := (hadj_prev_iff h1').mp hadj'
                    exact hs1p (ord.injective (this.trans (ord.apply_symm_apply _).symm))
                  exact iff_of_false hMfalse hTnot
              · have h2' : s₂.val < t := by have : s₂.val ≠ t := fun h ↦ h20 (Fin.ext h); omega
                simp only [φ', Function.update_of_ne h20] at hφ2
                exact hadj s₁ s₂ h1' h2' i j' hφ1 hφ2
  obtain ⟨φ, _, hside, hinj, _, hadj⟩ := hbuild k hk le_rfl
  refine ⟨fun u ↦ φ (ord.symm u), fun u₁ u₂ h ↦ ord.symm.injective (hinj _ _ (ord.symm u₁).isLt
    (ord.symm u₂).isLt h), ?_, ?_⟩
  · intro u v i j hu hv
    simpa [ord.apply_symm_apply] using
      hadj (ord.symm u) (ord.symm v) (ord.symm u).isLt (ord.symm v).isLt i j hu hv
  · intro u v huv heq
    have hside_u := hside (ord.symm u) (ord.symm u).isLt
    have hside_v := hside (ord.symm v) (ord.symm v).isLt
    rw [ord.apply_symm_apply] at hside_u hside_v
    have hpar : Even (T.dist r₀ u) ↔ ¬ Even (T.dist r₀ v) := by
      rcases (hT.adj_iff_isChild_or_isChild (o := r₀)).mp huv with hc | hc
      · have hdeq := hc.vertexLength_eq
        simp only [vertexLength_def] at hdeq
        rw [hdeq, Nat.even_add_one, not_not]
      · have hdeq := hc.vertexLength_eq
        simp only [vertexLength_def] at hdeq
        rw [hdeq, Nat.even_add_one]
    have hiff : Even (T.dist r₀ u) ↔ Even (T.dist r₀ v) := by
      rw [← hside_u, ← hside_v, heq]
    by_cases h : Even (T.dist r₀ u)
    · exact hpar.mp h (hiff.mp h)
    · exact h (hpar.mpr (mt hiff.mpr h))

/-- **Linear free-entry bound for tree-free $\Gamma$-free biadjacency matrices**: if `G` is a
bipartite simple graph with bipartition `S, U`, `T` is a finite tree on `Fin k` (`1 ≤ k`),
`G` is `T`-free as an induced subgraph, and `M : Fin m → Fin n → Bool` is a $\Gamma$-free
biadjacency matrix for `(eR, eC)`, then `M` has at most `2 * k ^ 2 * (m + n)` free entries. -/
theorem card_isFreeGammaEntry_le_of_isTree_free {V : Type*} {G : SimpleGraph V}
    {S U : Set V} (hbip : G.IsBipartiteWith S U)
    {m n : ℕ} (eR : Fin m ≃ S) (eC : Fin n ≃ U) {M : Fin m → Fin n → Bool}
    (hM : ∀ i j, M i j = true ↔ G.Adj (eR i).val (eC j).val) (hΓ : ¬ HasGammaSubmatrix M)
    {k : ℕ} (hk : 1 ≤ k) (T : SimpleGraph (Fin k)) (hT : T.IsTree)
    (hfree : G.IsInducedSubgraphFree T) [DecidablePred fun p : Fin m × Fin n ↦
      IsFreeGammaEntry M p.1 p.2] :
    (Finset.univ.filter fun p : Fin m × Fin n ↦ IsFreeGammaEntry M p.1 p.2).card ≤
      2 * k ^ 2 * (m + n) := by
  classical
  set E₀ : Finset (Fin m × Fin n) :=
    Finset.univ.filter fun p : Fin m × Fin n ↦ IsFreeGammaEntry M p.1 p.2
  by_contra hgt
  push Not at hgt
  have hpeel_le := card_le_card_peelSet_add (2 * k) E₀ k
  have hring : k * (2 * k) * (m + n) = 2 * k ^ 2 * (m + n) := by ring
  have hne : (peelSet (2 * k) E₀ k).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨φ, hφ_inj, hφ_adj, hφ_bip⟩ := exists_tree_matrix_embedding hk T hT hΓ E₀
    (fun p ↦ by simp [E₀]) hne
  let f : Fin k → V := fun u ↦ Sum.elim (fun i ↦ (eR i).val) (fun j ↦ (eC j).val) (φ u)
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ h
    apply hφ_inj
    cases h1 : φ u₁ with
    | inl i₁ =>
        cases h2 : φ u₂ with
        | inl i₂ =>
            simp only [f, h1, h2, Sum.elim_inl] at h
            exact congrArg Sum.inl (eR.injective (Subtype.ext h))
        | inr j₂ =>
            simp only [f, h1, h2, Sum.elim_inl, Sum.elim_inr] at h
            exact absurd (Set.disjoint_left.mp hbip.disjoint (eR i₁).property (h ▸
                (eC j₂).property)) id
    | inr j₁ =>
        cases h2 : φ u₂ with
        | inl i₂ =>
            simp only [f, h1, h2, Sum.elim_inl, Sum.elim_inr] at h
            exact absurd (Set.disjoint_left.mp hbip.disjoint (eR i₂).property (h.symm ▸
                (eC j₁).property)) id
        | inr j₂ =>
            simp only [f, h1, h2, Sum.elim_inr] at h
            exact congrArg Sum.inr (eC.injective (Subtype.ext h))
  have hf_adj : ∀ {u v : Fin k}, G.Adj (f u) (f v) ↔ T.Adj u v := by
    intro u v
    cases h1 : φ u with
    | inl i₁ =>
        cases h2 : φ v with
        | inl i₂ =>
            simp only [f, h1, h2, Sum.elim_inl]
            constructor
            · intro hadj
              have hmemU : (eR i₂).val ∈ U := hbip.mem_of_mem_adj (eR i₁).property hadj
              exact absurd (Set.disjoint_left.mp hbip.disjoint (eR i₂).property hmemU) id
            · intro hTuv
              have := hφ_bip u v hTuv
              simp [h1, h2] at this
        | inr j₂ =>
            simp only [f, h1, h2, Sum.elim_inl, Sum.elim_inr]
            exact (hM i₁ j₂).symm.trans (hφ_adj u v i₁ j₂ h1 h2)
    | inr j₁ =>
        cases h2 : φ v with
        | inl i₂ =>
            simp only [f, h1, h2, Sum.elim_inl, Sum.elim_inr]
            rw [G.adj_comm, T.adj_comm]
            exact (hM i₂ j₁).symm.trans (hφ_adj v u i₂ j₁ h2 h1)
        | inr j₂ =>
            simp only [f, h1, h2, Sum.elim_inr]
            constructor
            · intro hadj
              have hmemS : (eC j₂).val ∈ S := hbip.symm.mem_of_mem_adj (eC j₁).property hadj
              exact absurd (Set.disjoint_left.mp hbip.disjoint hmemS (eC j₂).property) id
            · intro hTuv
              have := hφ_bip u v hTuv
              simp [h1, h2] at this
  exact (isInducedSubgraphFree_iff G T).mp hfree |>.false ⟨⟨f, hf_inj⟩, hf_adj⟩

end PeelingAndEmbedding

/-! ### 3. Induced Embedding of Finite Forests into Nonempty Finite Trees -/

section ForestToTree

private noncomputable def forestToTree {W : Type*} (F : SimpleGraph W) : SimpleGraph (Option W)
    where
  Adj x y := match x, y with
    | none, none => False
    | none, some v => v = (F.connectedComponentMk v).out
    | some u, none => u = (F.connectedComponentMk u).out
    | some u, some v => F.Adj u v
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | none => exact h
    | some u => exact F.loopless.irrefl u h⟩

private def forestToTreeEmbedding {W : Type*} (F : SimpleGraph W) : F ↪g forestToTree F where
  toFun := some
  inj' := Option.some_injective W
  map_rel_iff' := Iff.rfl

private lemma reachable_of_walk_avoiding_none {W : Type*} {F : SimpleGraph W}
    {u v : Option W} (p : (forestToTree F).Walk u v) :
    none ∉ p.support → ∀ {a b : W}, u = some a → v = some b → F.Reachable a b := by
  induction p with
  | nil =>
      intro _ a b hu hv
      rw [hu] at hv
      obtain ⟨rfl⟩ := Option.some.inj hv
      exact SimpleGraph.Reachable.refl _
  | @cons _ w _ hadj rest ih =>
      intro hno a b hu hv
      subst hu
      cases w with
      | none => exact absurd (by simp : none ∈ (Walk.cons hadj rest).support) hno
      | some c =>
          have hno' : none ∉ rest.support := fun h ↦ hno (by simp [Walk.support_cons, h])
          have hadjF : F.Adj a c := hadj
          exact hadjF.reachable.trans (ih hno' rfl hv)

private lemma exists_walk_avoiding_none_of_cycle_none {W : Type*} {F : SimpleGraph W}
    {c : (forestToTree F).Walk none none} (hc : c.IsCycle) :
    ∃ a b : W, a ≠ b ∧ a = (F.connectedComponentMk a).out ∧
      b = (F.connectedComponentMk b).out ∧ F.Reachable a b := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ w _ hadj₁ rest =>
      cases w with
      | none => exact absurd hadj₁ (by simp [forestToTree])
      | some a =>
          have hlen3 : 3 ≤ (Walk.cons hadj₁ rest).length := hc.three_le_length
          cases hrev : rest.reverse with
          | @cons _ w₂ _ hadj₂ q =>
              cases w₂ with
              | none => exact absurd hadj₂ (by simp [forestToTree])
              | some b =>
                  have hrest_eq : rest = q.reverse.concat hadj₂.symm := by
                    have h1 := congrArg Walk.reverse hrev
                    rw [Walk.reverse_reverse, Walk.reverse_cons, ← Walk.concat_eq_append] at h1
                    exact h1
                  have hnodup : (Walk.cons hadj₁ rest).support.tail.Nodup := hc.support_nodup
                  have htail : (Walk.cons hadj₁ rest).support.tail = rest.support := by
                    simp [Walk.support_cons]
                  rw [htail, hrest_eq, Walk.support_concat] at hnodup
                  have hno : none ∉ q.reverse.support := by
                    intro hmem
                    exact (List.nodup_append.mp hnodup).2.2 none hmem none (by simp) rfl
                  have hab : a ≠ b := by
                    intro heq; subst heq
                    have hq_ne : q.reverse ≠ .nil := by
                      intro hqnil
                      have hrest_len : rest.length = 1 := by rw [hrest_eq, hqnil]; simp
                      simp only [Walk.length_cons, hrest_len] at hlen3; omega
                    cases hqr : q.reverse with
                    | nil => exact absurd hqr hq_ne
                    | @cons _ z _ h_az q' =>
                        rw [hqr, Walk.support_cons, List.cons_append] at hnodup
                        have hmem_end : (some a : Option W) ∈ q'.support ++ [none] :=
                          List.mem_append_left [none] q'.end_mem_support
                        exact (List.nodup_cons.mp hnodup).1 hmem_end
                  exact ⟨a, b, hab, hadj₁, hadj₂,
                    reachable_of_walk_avoiding_none q.reverse hno rfl rfl⟩

private lemma liftWalk_avoiding_none {W : Type*} {F : SimpleGraph W}
    {x y : Option W} (p : (forestToTree F).Walk x y) :
    none ∉ p.support → ∀ {a' b' : W} (hx : x = some a') (hy : y = some b'),
    ∃ p' : F.Walk a' b', p'.map (forestToTreeEmbedding F).toHom = p.copy hx hy := by
  induction p with
  | nil =>
      intro _ a' b' hx hy
      subst hx
      obtain ⟨rfl⟩ := Option.some.inj hy
      exact ⟨.nil, rfl⟩
  | @cons _ w _ hadj rest ih =>
      intro hno a' b' hx hy
      subst hx
      cases w with
      | none => exact absurd (by simp) hno
      | some c' =>
          have hno' : none ∉ rest.support := fun h ↦ hno (by simp [Walk.support_cons, h])
          obtain ⟨p', hp'⟩ := ih hno' rfl hy
          subst hy
          have hadjF : F.Adj a' c' := hadj
          refine ⟨Walk.cons hadjF p', ?_⟩
          rw [Walk.copy_rfl_rfl] at hp' ⊢
          rw [Walk.map_cons]
          exact congrArg (Walk.cons hadj) hp'

private lemma isTree_forestToTree {W : Type*} {F : SimpleGraph W} (hF : F.IsAcyclic) :
    (forestToTree F).IsTree := by
  classical
  refine ⟨⟨fun x y ↦ ?_⟩, fun u c hc ↦ ?_⟩
  · have htoNone : ∀ z : Option W, (forestToTree F).Reachable z none := by
      intro z
      cases z with
      | none => exact SimpleGraph.Reachable.refl none
      | some v =>
          have hmk : F.connectedComponentMk (F.connectedComponentMk v).out =
              F.connectedComponentMk v := Quot.out_eq _
          have hv : F.Reachable v (F.connectedComponentMk v).out :=
            ConnectedComponent.exact hmk.symm
          have hlift : (forestToTree F).Reachable (some v)
              (some (F.connectedComponentMk v).out) :=
            hv.map (forestToTreeEmbedding F).toHom
          have hadj : (forestToTree F).Adj (some (F.connectedComponentMk v).out) none := by
            change (F.connectedComponentMk v).out =
              (F.connectedComponentMk (F.connectedComponentMk v).out).out
            rw [hmk]
          exact hlift.trans hadj.reachable
    exact (htoNone x).trans (htoNone y).symm
  · by_cases hmem : (none : Option W) ∈ c.support
    · have hc' : (c.rotate none hmem).IsCycle := hc.rotate hmem
      obtain ⟨a, b, hab, ha, hb, hreach⟩ := exists_walk_avoiding_none_of_cycle_none hc'
      have hcc : F.connectedComponentMk a = F.connectedComponentMk b :=
        ConnectedComponent.sound hreach
      exact hab (ha.trans ((congrArg Quot.out hcc).trans hb.symm))
    · cases u with
      | none => exact hmem c.start_mem_support
      | some a =>
          obtain ⟨p', hp'⟩ := liftWalk_avoiding_none c hmem rfl rfl
          rw [Walk.copy_rfl_rfl] at hp'
          have hc_map : (p'.map (forestToTreeEmbedding F).toHom).IsCycle := hp'.symm ▸ hc
          have hp'_cyc : p'.IsCycle :=
            { edges_nodup := by
                have h := hc_map.edges_nodup
                rw [Walk.edges_map] at h
                exact List.Nodup.of_map _ h
              ne_nil := fun hnil ↦ by
                have h := hc_map.ne_nil
                rw [hnil, Walk.map_nil] at h
                exact h rfl
              support_nodup := by
                have h := hc_map.support_nodup
                rw [Walk.support_map] at h
                cases hsupp : p'.support with
                | nil => simp
                | cons x xs =>
                    rw [hsupp, List.map_cons, List.tail_cons] at h
                    exact List.Nodup.of_map _ h }
          exact hF p' hp'_cyc

/-- Every finite acyclic simple graph (forest) `F` embeds as an induced subgraph into a nonempty
finite tree on `Fin k` (`1 ≤ k`). -/
theorem exists_isTree_embedding_of_isAcyclic {W : Type*} [Finite W]
    (F : SimpleGraph W) (hF : F.IsAcyclic) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (T : SimpleGraph (Fin k)), T.IsTree ∧ Nonempty (F ↪g T) := by
  classical
  let _ : Fintype (Option W) := Fintype.ofFinite (Option W)
  let k : ℕ := Fintype.card (Option W)
  have hk : 1 ≤ k := Fintype.card_pos
  let e : Option W ≃ Fin k := Fintype.equivFin (Option W)
  let T : SimpleGraph (Fin k) := (forestToTree F).map e.toEmbedding
  let iso : forestToTree F ≃g T := Iso.map e (forestToTree F)
  have hT : T.IsTree := by
    have htree := isTree_forestToTree hF
    refine ⟨htree.connected.map iso.toHom iso.surjective, fun u c hc ↦ ?_⟩
    exact htree.isAcyclic (c.map iso.symm.toHom) (hc.map iso.symm.injective)
  exact ⟨k, hk, T, hT, ⟨iso.toEmbedding.comp (forestToTreeEmbedding F)⟩⟩

end ForestToTree

section Witnesses

private theorem isForcedGammaEntry_allTrue_two_one_one :
    IsForcedGammaEntry (fun (_ : Fin 2) (_ : Fin 2) ↦ true) 1 1 ∧
      ¬ IsFreeGammaEntry (fun (_ : Fin 2) (_ : Fin 2) ↦ true) 1 1 := by
  have hf : IsForcedGammaEntry (fun (_ : Fin 2) (_ : Fin 2) ↦ true) 1 1 :=
    isForcedGammaEntry_iff.mpr ⟨0, 0, by decide, by decide, rfl, rfl, rfl⟩
  exact ⟨hf, fun h ↦ (isFreeGammaEntry_iff.mp h).2 hf⟩

private theorem isFreeGammaEntry_allTrue_two_zero_one :
    IsFreeGammaEntry (fun (_ : Fin 2) (_ : Fin 2) ↦ true) 0 1 ∧
      ¬ IsForcedGammaEntry (fun (_ : Fin 2) (_ : Fin 2) ↦ true) 0 1 := by
  have hnf : ¬ IsForcedGammaEntry (fun (_ : Fin 2) (_ : Fin 2) ↦ true) 0 1 := by
    rintro ⟨i₁, _, hi, _⟩
    exact Nat.not_lt_zero i₁.val hi
  exact ⟨isFreeGammaEntry_iff.mpr ⟨rfl, hnf⟩, hnf⟩

end Witnesses

end PaperLib.SimpleGraph
