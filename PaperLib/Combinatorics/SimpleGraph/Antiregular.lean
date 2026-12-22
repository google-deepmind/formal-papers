module

public import PaperLib.Combinatorics.SimpleGraph.DegreeComplexity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic

/-!
# Antiregular Graphs: Explicit Construction and Uniqueness

Theory of antiregular finite simple graphs (`SimpleGraph.IsAntiregular`), the canonical connected
antiregular threshold graph `SimpleGraph.antiregularGraph`, exact degree and multiplicity formulas,
full isomorphism classification (`G ≃g antiregularGraph n` or `G ≃g (antiregularGraph n)ᶜ`), and
concrete witnesses on `Fin 1`, `Fin 2`, and `Fin 4`.

## Main declarations

* `SimpleGraph.IsAntiregular`: predicate
  `2 ≤ Fintype.card V ∧ G.degreeComplexity = Fintype.card V - 1` on finite simple graphs, with
  isomorphism invariance (`SimpleGraph.Iso.isAntiregular_iff`), complement invariance
  (`SimpleGraph.IsAntiregular.compl_iff`), exact degree-set dichotomy
  (`SimpleGraph.IsAntiregular.degreeFinset_eq_of_zero_notMem`,
  `SimpleGraph.IsAntiregular.degreeFinset_eq_of_zero_mem`), and unique repeated degree
  (`SimpleGraph.IsAntiregular.existsUnique_repeated_degree`).
* `SimpleGraph.antiregularGraph`: the canonical connected antiregular graph on `Fin n` with
  adjacency `i ≠ j ∧ n - 1 ≤ i.val + j.val`, degree formula `SimpleGraph.degree_antiregularGraph`,
  universality of `n - 1`, connectedness, disconnectedness and non-isomorphism of its complement,
  degree set `{1, ..., n - 1}`, multiplicity `2` at `n / 2`, and antiregularity.
* Classification up to isomorphism:
  `SimpleGraph.IsAntiregular.nonempty_iso_antiregularGraph_of_zero_notMem`,
  `SimpleGraph.IsAntiregular.nonempty_iso_compl_antiregularGraph_of_zero_mem`,
  `SimpleGraph.IsAntiregular.connected_iff_zero_notMem_degreeFinset`,
  `SimpleGraph.IsAntiregular.connected_iff_nonempty_iso_antiregularGraph`, and
  `SimpleGraph.isAntiregular_iff_nonempty_iso_or_compl`.
* Concrete witnesses: `SimpleGraph.not_isAntiregular_fin_one`,
  `SimpleGraph.isAntiregular_antiregularGraph_two`,
  `SimpleGraph.isAntiregular_antiregularGraph_four`, and
  `SimpleGraph.not_isAntiregular_pathGraph_four`.

## References

* Martin Knor, Riste Škrekovski, Slobodan Filipovski, Darko Dimitrov, *Extremizing antiregular
  graphs by modifying total $\sigma$-irregularity*, arXiv:2411.01530 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Antiregularity Predicate and Basic Properties -/

section Basic

variable {V : Type*}

/-- A finite simple graph `G` on `n` vertices is *antiregular* if `n ≥ 2` and `G` attains the
maximum possible degree complexity `n - 1`. -/
@[expose]
def IsAntiregular [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  2 ≤ Fintype.card V ∧ G.degreeComplexity = Fintype.card V - 1

/-- Definitional unfolding of `SimpleGraph.IsAntiregular`. -/
theorem isAntiregular_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsAntiregular = (2 ≤ Fintype.card V ∧ G.degreeComplexity = Fintype.card V - 1) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsAntiregular`. -/
theorem isAntiregular_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsAntiregular ↔ 2 ≤ Fintype.card V ∧ G.degreeComplexity = Fintype.card V - 1 :=
  Iff.rfl

/-- Antiregularity is independent of the choice of decidable adjacency instance. -/
theorem isAntiregular_congr_decidable [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @IsAntiregular V _ G d₁ ↔ @IsAntiregular V _ G d₂ := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst h
  rfl

/-- Graph isomorphisms preserve `SimpleGraph.IsAntiregular`. -/
theorem Iso.isAntiregular_iff {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.IsAntiregular ↔ H.IsAntiregular := by
  simp only [SimpleGraph.isAntiregular_iff, e.card_eq, e.degreeComplexity_eq]

/-- An antiregular graph has at least two vertices. -/
theorem IsAntiregular.two_le_card [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsAntiregular) : 2 ≤ Fintype.card V :=
  h.1

/-- An antiregular graph has degree complexity `Fintype.card V - 1`. -/
theorem IsAntiregular.degreeComplexity_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsAntiregular) : G.degreeComplexity = Fintype.card V - 1 :=
  h.2

/-- The vertex type of an antiregular graph is nonempty. -/
theorem IsAntiregular.nonempty [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsAntiregular) : Nonempty V :=
  Fintype.card_pos_iff.mp (by have := h.two_le_card; omega)

/-- The vertex type of an antiregular graph is nontrivial. -/
theorem IsAntiregular.nontrivial [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsAntiregular) : Nontrivial V :=
  Fintype.one_lt_card_iff_nontrivial.mp (by have := h.two_le_card; omega)

/-- The degree finset of the complement graph `Gᶜ` is the image of `G.degreeFinset` under
`d ↦ Fintype.card V - 1 - d`. -/
theorem degreeFinset_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Gᶜ.degreeFinset = G.degreeFinset.image fun d ↦ Fintype.card V - 1 - d := by
  ext d
  simp only [mem_degreeFinset_iff, Finset.mem_image]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨G.degree v, ⟨v, rfl⟩, (degree_compl (G := G) (v := v)).symm⟩
  · rintro ⟨k, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, degree_compl (G := G) (v := v)⟩

/-- Graph complementation preserves `SimpleGraph.degreeComplexity`. -/
theorem degreeComplexity_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Gᶜ.degreeComplexity = G.degreeComplexity := by
  rw [degreeComplexity_def, degreeFinset_compl, Finset.card_image_of_injOn ?_,
    ← degreeComplexity_def]
  intro a ha b hb hab
  dsimp only at hab
  have ha' : a < Fintype.card V := Finset.mem_range.mp (G.degreeFinset_subset_range ha)
  have hb' : b < Fintype.card V := Finset.mem_range.mp (G.degreeFinset_subset_range hb)
  omega

/-- A finite simple graph is antiregular if and only if its complement is antiregular. -/
theorem IsAntiregular.compl_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Gᶜ.IsAntiregular ↔ G.IsAntiregular := by
  simp only [isAntiregular_iff, degreeComplexity_compl]

/-- The complement of an antiregular graph is antiregular. -/
theorem IsAntiregular.compl [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsAntiregular) : Gᶜ.IsAntiregular :=
  (IsAntiregular.compl_iff G).mpr h

/-- A graph whose complement is antiregular is itself antiregular. -/
theorem IsAntiregular.of_compl [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : Gᶜ.IsAntiregular) : G.IsAntiregular :=
  (IsAntiregular.compl_iff G).mp h

/-- In any finite simple graph on `n ≥ 2` vertices, degrees `0` and `n - 1` cannot both occur. -/
theorem not_zero_and_card_sub_one_mem_degreeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    ¬ (0 ∈ G.degreeFinset ∧ Fintype.card V - 1 ∈ G.degreeFinset) := by
  rintro ⟨h0, hn⟩
  rcases (G.mem_degreeFinset_iff 0).mp h0 with ⟨u, hu⟩
  rcases (G.mem_degreeFinset_iff (Fintype.card V - 1)).mp hn with ⟨w, hw⟩
  have huniv : G.IsUniversal w := (G.degree_eq_card_sub_one w).mp hw
  have huw : u ≠ w := by
    intro h
    subst h
    omega
  have hpos : 0 < G.degree u := (huniv huw.symm).symm.degree_pos_left
  omega

/-- In an antiregular graph on `n` vertices, at least one of `0` and `n - 1` is a vertex degree. -/
theorem IsAntiregular.zero_or_card_sub_one_mem_degreeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsAntiregular) :
    0 ∈ G.degreeFinset ∨ Fintype.card V - 1 ∈ G.degreeFinset := by
  by_contra hno
  rw [not_or] at hno
  have hsub : G.degreeFinset ⊆ Finset.Icc 1 (Fintype.card V - 2) := by
    intro d hd
    have hlt : d < Fintype.card V := Finset.mem_range.mp (G.degreeFinset_subset_range hd)
    have hne0 : d ≠ 0 := fun h0 ↦ hno.1 (h0 ▸ hd)
    have hnen : d ≠ Fintype.card V - 1 := fun hn ↦ hno.2 (hn ▸ hd)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard : G.degreeComplexity ≤ (Finset.Icc 1 (Fintype.card V - 2)).card :=
    Finset.card_le_card hsub
  rw [Nat.card_Icc, h.degreeComplexity_eq] at hcard
  have hV := h.two_le_card
  omega

/-- In an antiregular graph on `n` vertices, `0` is absent from `G.degreeFinset` if and only if
`n - 1` belongs to `G.degreeFinset`. -/
theorem IsAntiregular.zero_notMem_degreeFinset_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsAntiregular) :
    0 ∉ G.degreeFinset ↔ Fintype.card V - 1 ∈ G.degreeFinset := by
  have hnot := not_zero_and_card_sub_one_mem_degreeFinset G h.two_le_card
  have hor := h.zero_or_card_sub_one_mem_degreeFinset
  tauto

/-- In an antiregular graph on `n` vertices, `0` belongs to `G.degreeFinset` if and only if
`n - 1` is absent from `G.degreeFinset`. -/
theorem IsAntiregular.zero_mem_degreeFinset_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsAntiregular) :
    0 ∈ G.degreeFinset ↔ Fintype.card V - 1 ∉ G.degreeFinset := by
  rw [← not_not (a := 0 ∈ G.degreeFinset), h.zero_notMem_degreeFinset_iff]

/-- When an antiregular graph on `n` vertices has no isolated vertex, its degree finset is
`Finset.Icc 1 (n - 1)`. -/
theorem IsAntiregular.degreeFinset_eq_of_zero_notMem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsAntiregular) (h0 : 0 ∉ G.degreeFinset) :
    G.degreeFinset = Finset.Icc 1 (Fintype.card V - 1) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro d hd
    have hlt : d < Fintype.card V := Finset.mem_range.mp (G.degreeFinset_subset_range hd)
    have hne0 : d ≠ 0 := fun h0' ↦ h0 (h0' ▸ hd)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have hV := h.two_le_card
    rw [Nat.card_Icc, ← degreeComplexity_def, h.degreeComplexity_eq]
    omega

/-- When an antiregular graph on `n` vertices has an isolated vertex, its degree finset is
`Finset.Icc 0 (n - 2)`. -/
theorem IsAntiregular.degreeFinset_eq_of_zero_mem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsAntiregular) (h0 : 0 ∈ G.degreeFinset) :
    G.degreeFinset = Finset.Icc 0 (Fintype.card V - 2) := by
  have hno := h.zero_mem_degreeFinset_iff.mp h0
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro d hd
    have hlt : d < Fintype.card V := Finset.mem_range.mp (G.degreeFinset_subset_range hd)
    have hnen : d ≠ Fintype.card V - 1 := fun hn ↦ hno (hn ▸ hd)
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le d, by omega⟩
  · have hV := h.two_le_card
    rw [Nat.card_Icc, ← degreeComplexity_def, h.degreeComplexity_eq]
    omega

private lemma sum_nat_eq_one_iff_existsUnique {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ a ∈ s, f a = 1 ↔ ∃ a ∈ s, f a = 1 ∧ ∀ b ∈ s, b ≠ a → f b = 0 := by
  classical
  constructor
  · intro hsum
    have hne0 : ∃ a ∈ s, f a ≠ 0 := by
      by_contra hno
      push Not at hno
      have hzero : ∑ a ∈ s, f a = 0 := Finset.sum_eq_zero hno
      omega
    rcases hne0 with ⟨a, has, hfa⟩
    have hdecomp := Finset.add_sum_erase s f has
    rw [hsum] at hdecomp
    have hle1 : f a ≤ 1 := by omega
    have hfa1 : f a = 1 := by omega
    have hrest0 : ∑ b ∈ s.erase a, f b = 0 := by omega
    refine ⟨a, has, hfa1, fun b hbs hba ↦ ?_⟩
    exact (Finset.sum_eq_zero_iff.mp hrest0) b (Finset.mem_erase.mpr ⟨hba, hbs⟩)
  · rintro ⟨a, has, hfa1, hother⟩
    rw [← Finset.add_sum_erase s f has, hfa1]
    have hrest0 : ∑ b ∈ s.erase a, f b = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rcases Finset.mem_erase.mp hb with ⟨hba, hbs⟩
      exact hother b hbs hba
    omega

private lemma existsUnique_degree_fiber_card_eq_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsAntiregular) :
    ∃ d₀ ∈ G.degreeFinset,
      (Finset.univ.filter fun v : V ↦ G.degree v = d₀).card = 2 ∧
      ∀ d ∈ G.degreeFinset, d ≠ d₀ →
        (Finset.univ.filter fun v : V ↦ G.degree v = d).card = 1 := by
  let fib : ℕ → Finset V := fun d ↦ Finset.univ.filter fun v : V ↦ G.degree v = d
  have hsum : ∑ d ∈ G.degreeFinset, (fib d).card = Fintype.card V := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise fun v _ ↦ G.degree_mem_degreeFinset v).symm
  have hpos : ∀ d ∈ G.degreeFinset, 1 ≤ (fib d).card := by
    intro d hd
    rcases (G.mem_degreeFinset_iff d).mp hd with ⟨v, rfl⟩
    exact Finset.card_pos.mpr ⟨v, by simp [fib]⟩
  have hdecomp :
      ∑ d ∈ G.degreeFinset, ((fib d).card - 1) + G.degreeFinset.card =
        ∑ d ∈ G.degreeFinset, (fib d).card := by
    calc
      ∑ d ∈ G.degreeFinset, ((fib d).card - 1) + G.degreeFinset.card
          = ∑ d ∈ G.degreeFinset, ((fib d).card - 1) + ∑ _d ∈ G.degreeFinset, 1 := by
            simp
      _ = ∑ d ∈ G.degreeFinset, (((fib d).card - 1) + 1) := by
            rw [Finset.sum_add_distrib]
      _ = ∑ d ∈ G.degreeFinset, (fib d).card := by
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            have := hpos d hd
            omega
  have hV := h.two_le_card
  have hc : G.degreeFinset.card = Fintype.card V - 1 := h.degreeComplexity_eq
  have hsum_excess : ∑ d ∈ G.degreeFinset, ((fib d).card - 1) = 1 := by omega
  rcases (sum_nat_eq_one_iff_existsUnique G.degreeFinset fun d ↦ (fib d).card - 1).mp
      hsum_excess with ⟨d₀, hd₀, hcard₀, hother⟩
  dsimp only [fib] at hcard₀ hother
  refine ⟨d₀, hd₀, ?_, fun d hd hne ↦ ?_⟩
  · have h1 := hpos d₀ hd₀
    dsimp only [fib] at h1
    omega
  · have h1 := hpos d hd
    dsimp only [fib] at h1
    have h0 := hother d hd hne
    omega

/-- In an antiregular graph, there is a unique degree attained by at least two vertices. -/
theorem IsAntiregular.existsUnique_repeated_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsAntiregular) :
    ∃! d : ℕ, 2 ≤ (Finset.univ.filter fun v : V ↦ G.degree v = d).card := by
  rcases existsUnique_degree_fiber_card_eq_two h with ⟨d₀, _, hc₀, hother⟩
  refine ⟨d₀, by omega, fun d hd ↦ ?_⟩
  dsimp only at hd
  by_contra hne
  by_cases hmem : d ∈ G.degreeFinset
  · have hc := hother d hmem hne
    omega
  · have hemp : (Finset.univ.filter fun v : V ↦ G.degree v = d) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ hdeg
      exact hmem ((G.mem_degreeFinset_iff d).mpr ⟨v, hdeg⟩)
    rw [hemp, Finset.card_empty] at hd
    omega

/-- In an antiregular graph, there is a unique degree attained by exactly two vertices. -/
theorem IsAntiregular.existsUnique_degree_card_eq_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsAntiregular) :
    ∃! d : ℕ, (Finset.univ.filter fun v : V ↦ G.degree v = d).card = 2 := by
  rcases existsUnique_degree_fiber_card_eq_two h with ⟨d₀, _, hc₀, hother⟩
  refine ⟨d₀, hc₀, fun d hd ↦ ?_⟩
  dsimp only at hd
  by_contra hne
  by_cases hmem : d ∈ G.degreeFinset
  · have hc := hother d hmem hne
    omega
  · have hemp : (Finset.univ.filter fun v : V ↦ G.degree v = d) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ hdeg
      exact hmem ((G.mem_degreeFinset_iff d).mpr ⟨v, hdeg⟩)
    rw [hemp, Finset.card_empty] at hd
    omega

/-- Every degree in an antiregular graph other than the unique repeated degree has multiplicity
`1`. -/
theorem IsAntiregular.card_filter_degree_eq_one_of_ne [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsAntiregular) {d₀ d : ℕ}
    (h2 : 2 ≤ (Finset.univ.filter fun v : V ↦ G.degree v = d₀).card)
    (hd : d ∈ G.degreeFinset) (hne : d ≠ d₀) :
    (Finset.univ.filter fun v : V ↦ G.degree v = d).card = 1 := by
  rcases existsUnique_degree_fiber_card_eq_two h with ⟨d₁, _, hc₁, hother⟩
  rcases h.existsUnique_repeated_degree with ⟨d', hd', huniq⟩
  have hd0_eq : d₀ = d' := huniq d₀ h2
  have hd1_eq : d₁ = d' := huniq d₁ (by omega)
  have hne' : d ≠ d₁ := by omega
  exact hother d hd hne'

end Basic

/-! ### 2. Canonical Antiregular Graph Construction -/

section Canonical

/-- The canonical antiregular threshold graph on `Fin n`: distinct vertices `i ≠ j` are adjacent
if and only if `n - 1 ≤ i.val + j.val`. -/
@[expose]
def antiregularGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ n - 1 ≤ i.val + j.val
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.antiregularGraph`. -/
instance instDecidableRelAntiregularGraph (n : ℕ) :
    DecidableRel (antiregularGraph n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ n - 1 ≤ i.val + j.val))

/-- Definitional expansion of `SimpleGraph.antiregularGraph`. -/
theorem antiregularGraph_def (n : ℕ) :
    antiregularGraph n =
      { Adj := fun i j : Fin n ↦ i ≠ j ∧ n - 1 ≤ i.val + j.val
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by omega⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization of `SimpleGraph.antiregularGraph`. -/
@[simp, grind =]
theorem antiregularGraph_adj {n : ℕ} {i j : Fin n} :
    (antiregularGraph n).Adj i j ↔ i ≠ j ∧ n - 1 ≤ i.val + j.val :=
  Iff.rfl

/-- Exact vertex degree formula in `SimpleGraph.antiregularGraph`: vertex `i` has degree
`i.val + 1` when `i.val < n / 2` and `i.val` when `n / 2 ≤ i.val`. -/
theorem degree_antiregularGraph {n : ℕ} (i : Fin n) :
    (antiregularGraph n).degree i = if i.val < n / 2 then i.val + 1 else i.val := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt i.pos
  have himage :
      ((antiregularGraph n).neighborFinset i).image Fin.val =
        (Finset.Icc (n - 1 - i.val) (n - 1)).erase i.val := by
    ext k
    simp only [Finset.mem_image, mem_neighborFinset, antiregularGraph_adj, Finset.mem_erase,
      Finset.mem_Icc]
    constructor
    · rintro ⟨j, ⟨hij, hsum⟩, rfl⟩
      exact ⟨Fin.val_ne_of_ne hij.symm, by omega, by omega⟩
    · rintro ⟨hki, hlo, hhi⟩
      refine ⟨⟨k, by omega⟩, ⟨?_, by dsimp; omega⟩, rfl⟩
      intro heq
      apply hki
      exact congrArg Fin.val heq.symm
  have hcard_eq :
      (antiregularGraph n).degree i =
        ((Finset.Icc (n - 1 - i.val) (n - 1)).erase i.val).card := by
    rw [← card_neighborFinset_eq_degree, ← himage,
      Finset.card_image_of_injective _ Fin.val_injective]
  have hIcc_card : (Finset.Icc (n - 1 - i.val) (n - 1)).card = i.val + 1 := by
    rw [Nat.card_Icc]
    have hi : i.val ≤ n - 1 := by omega
    omega
  rw [hcard_eq]
  split_ifs with hlt
  · have hnot : i.val ∉ Finset.Icc (n - 1 - i.val) (n - 1) := by
      rw [Finset.mem_Icc]
      omega
    rw [Finset.erase_eq_of_notMem hnot, hIcc_card]
  · have hmem : i.val ∈ Finset.Icc (n - 1 - i.val) (n - 1) := by
      rw [Finset.mem_Icc]
      omega
    rw [Finset.card_erase_of_mem hmem, hIcc_card]
    omega

/-- For `2 ≤ n`, the last vertex `⟨n - 1, _⟩` is universal in `antiregularGraph n`. -/
theorem isUniversal_antiregularGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (antiregularGraph n).IsUniversal ⟨n - 1, by omega⟩ := by
  intro j hj
  have hlt : j.val < n := j.isLt
  exact ⟨hj, by dsimp; omega⟩

/-- For `2 ≤ n`, `antiregularGraph n` is connected. -/
theorem connected_antiregularGraph {n : ℕ} (hn : 2 ≤ n) :
    (antiregularGraph n).Connected :=
  Connected.of_isUniversal (isUniversal_antiregularGraph_last hn)

/-- For `2 ≤ n`, the last vertex `⟨n - 1, _⟩` is isolated in `(antiregularGraph n)ᶜ`. -/
theorem isIsolated_compl_antiregularGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (antiregularGraph n)ᶜ.IsIsolated ⟨n - 1, by omega⟩ :=
  isIsolated_compl_iff_isUniversal.mpr (isUniversal_antiregularGraph_last hn)

/-- For `2 ≤ n`, the complement `(antiregularGraph n)ᶜ` is not connected. -/
theorem not_connected_compl_antiregularGraph {n : ℕ} (hn : 2 ≤ n) :
    ¬ (antiregularGraph n)ᶜ.Connected := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  intro hc
  exact hc.preconnected.not_isIsolated ⟨n - 1, by omega⟩
    (isIsolated_compl_antiregularGraph_last hn)

/-- For `2 ≤ n`, `antiregularGraph n` is not isomorphic to its complement. -/
theorem not_nonempty_iso_compl_antiregularGraph {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty (antiregularGraph n ≃g (antiregularGraph n)ᶜ) :=
  ⟨fun e ↦ not_connected_compl_antiregularGraph hn
    (e.connected_iff.mp (connected_antiregularGraph hn))⟩

/-- For `2 ≤ n`, the degree finset of `antiregularGraph n` is `Finset.Icc 1 (n - 1)`. -/
theorem degreeFinset_antiregularGraph {n : ℕ} (hn : 2 ≤ n) :
    (antiregularGraph n).degreeFinset = Finset.Icc 1 (n - 1) := by
  ext d
  simp only [mem_degreeFinset_iff, degree_antiregularGraph, Finset.mem_Icc]
  constructor
  · rintro ⟨i, rfl⟩
    split_ifs <;> omega
  · rintro ⟨hd1, hd2⟩
    by_cases hle : d ≤ n / 2
    · refine ⟨⟨d - 1, by omega⟩, ?_⟩
      have hlt : d - 1 < n / 2 := by omega
      simp [hlt]
      omega
    · refine ⟨⟨d, by omega⟩, ?_⟩
      have hnot : ¬ (d < n / 2) := by omega
      simp [hnot]

/-- For `2 ≤ n`, `antiregularGraph n` has degree complexity `n - 1`. -/
theorem degreeComplexity_antiregularGraph {n : ℕ} (hn : 2 ≤ n) :
    (antiregularGraph n).degreeComplexity = n - 1 := by
  rw [degreeComplexity_def, degreeFinset_antiregularGraph hn, Nat.card_Icc]
  omega

/-- For `2 ≤ n`, `antiregularGraph n` is antiregular. -/
theorem isAntiregular_antiregularGraph {n : ℕ} (hn : 2 ≤ n) :
    (antiregularGraph n).IsAntiregular := by
  rw [isAntiregular_iff, Fintype.card_fin, degreeComplexity_antiregularGraph hn]
  exact ⟨hn, rfl⟩

/-- In `antiregularGraph n` (`2 ≤ n`), exactly two vertices have degree `n / 2`. -/
theorem card_filter_degree_antiregularGraph_half {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (antiregularGraph n).degree i = n / 2).card = 2 := by
  have hfilter :
      (Finset.univ.filter fun i : Fin n ↦ (antiregularGraph n).degree i = n / 2) =
        {⟨n / 2 - 1, by omega⟩, ⟨n / 2, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, degree_antiregularGraph,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    split_ifs with hlt <;> omega
  rw [hfilter, Finset.card_pair]
  intro heq
  have := congrArg Fin.val heq
  dsimp only at this
  omega

/-- In `antiregularGraph n` (`2 ≤ n`), every degree `d ∈ Finset.Icc 1 (n - 1)` distinct from
`n / 2` occurs at a unique vertex. -/
theorem card_filter_degree_antiregularGraph_of_ne {n d : ℕ} (hn : 2 ≤ n)
    (hd : d ∈ Finset.Icc 1 (n - 1)) (hne : d ≠ n / 2) :
    (Finset.univ.filter fun i : Fin n ↦ (antiregularGraph n).degree i = d).card = 1 := by
  rw [Finset.mem_Icc] at hd
  by_cases hlt : d < n / 2
  · have hfilter :
        (Finset.univ.filter fun i : Fin n ↦ (antiregularGraph n).degree i = d) =
          {⟨d - 1, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, degree_antiregularGraph,
        Finset.mem_singleton, Fin.ext_iff]
      split_ifs <;> omega
    rw [hfilter, Finset.card_singleton]
  · have hfilter :
        (Finset.univ.filter fun i : Fin n ↦ (antiregularGraph n).degree i = d) =
          {⟨d, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, degree_antiregularGraph,
        Finset.mem_singleton, Fin.ext_iff]
      split_ifs <;> omega
    rw [hfilter, Finset.card_singleton]

/-- Complete degree multiplicity formula for `antiregularGraph n` (`2 ≤ n`): multiplicity `2` at
`n / 2`, `1` at all other values in `Finset.Icc 1 (n - 1)`, and `0` outside. -/
theorem card_filter_degree_antiregularGraph {n d : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (antiregularGraph n).degree i = d).card =
      if d = n / 2 then 2 else if d ∈ Finset.Icc 1 (n - 1) then 1 else 0 := by
  split_ifs with heq hmem
  · subst heq
    exact card_filter_degree_antiregularGraph_half hn
  · exact card_filter_degree_antiregularGraph_of_ne hn hmem heq
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hdeg
    apply hmem
    rw [← degreeFinset_antiregularGraph hn, mem_degreeFinset_iff]
    exact ⟨i, hdeg⟩

/-- Exact vertex degree formula in the complement `(antiregularGraph n)ᶜ`. -/
theorem degree_compl_antiregularGraph {n : ℕ} (i : Fin n) :
    (antiregularGraph n)ᶜ.degree i =
      n - 1 - if i.val < n / 2 then i.val + 1 else i.val := by
  rw [degree_compl, Fintype.card_fin, degree_antiregularGraph]

/-- For `2 ≤ n`, the degree finset of `(antiregularGraph n)ᶜ` is `Finset.Icc 0 (n - 2)`. -/
theorem degreeFinset_compl_antiregularGraph {n : ℕ} (hn : 2 ≤ n) :
    (antiregularGraph n)ᶜ.degreeFinset = Finset.Icc 0 (n - 2) := by
  rw [degreeFinset_compl, degreeFinset_antiregularGraph hn, Fintype.card_fin]
  ext d
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
    exact ⟨Nat.zero_le _, by omega⟩
  · rintro ⟨_, hd2⟩
    exact ⟨n - 1 - d, ⟨by omega, by omega⟩, by omega⟩

/-- For `2 ≤ n`, `(antiregularGraph n)ᶜ` is antiregular. -/
theorem isAntiregular_compl_antiregularGraph {n : ℕ} (hn : 2 ≤ n) :
    (antiregularGraph n)ᶜ.IsAntiregular :=
  (isAntiregular_antiregularGraph hn).compl

/-- Complete degree multiplicity formula for `(antiregularGraph n)ᶜ` (`2 ≤ n`): multiplicity `2`
at `(n - 1) / 2`, `1` at all other values in `Finset.Icc 0 (n - 2)`, and `0` outside. -/
theorem card_filter_degree_compl_antiregularGraph {n d : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (antiregularGraph n)ᶜ.degree i = d).card =
      if d = (n - 1) / 2 then 2 else if d ∈ Finset.Icc 0 (n - 2) then 1 else 0 := by
  by_cases hle : d ≤ n - 1
  · have hfilter :
        (Finset.univ.filter fun i : Fin n ↦ (antiregularGraph n)ᶜ.degree i = d) =
          Finset.univ.filter fun i : Fin n ↦ (antiregularGraph n).degree i = n - 1 - d := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, degree_compl, Fintype.card_fin]
      have hlt : (antiregularGraph n).degree i < n := by
        simpa [Fintype.card_fin] using (antiregularGraph n).degree_lt_card_verts i
      omega
    rw [hfilter, card_filter_degree_antiregularGraph hn]
    have heq : n - 1 - d = n / 2 ↔ d = (n - 1) / 2 := by omega
    have hmem : n - 1 - d ∈ Finset.Icc 1 (n - 1) ↔ d ∈ Finset.Icc 0 (n - 2) := by
      simp only [Finset.mem_Icc]
      omega
    simp only [heq, hmem]
  · have hemp :
        (Finset.univ.filter fun i : Fin n ↦ (antiregularGraph n)ᶜ.degree i = d) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hdeg
      rw [degree_compl, Fintype.card_fin] at hdeg
      omega
    rw [hemp, Finset.card_empty]
    have h1 : d ≠ (n - 1) / 2 := by omega
    have h2 : d ∉ Finset.Icc 0 (n - 2) := by
      simp only [Finset.mem_Icc]
      omega
    simp [h1, h2]

end Canonical

/-! ### 3. Classification and Uniqueness up to Isomorphism -/

section Classification

private lemma nonempty_iso_compl_of_iso_compl {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : Gᶜ ≃g H) : Nonempty (G ≃g Hᶜ) :=
  ⟨{ toEquiv := e.toEquiv
     map_rel_iff' := by
       intro a b
       have hadj := e.map_adj_iff (v := a) (w := b)
       simp only [compl_adj, EmbeddingLike.apply_eq_iff_eq, ne_eq] at hadj ⊢
       constructor
       · rintro ⟨hne, hnot⟩
         by_contra hG
         exact hnot (hadj.mpr ⟨hne, hG⟩)
       · intro hG
         have hne : a ≠ b := G.ne_of_adj hG
         refine ⟨hne, fun hH ↦ ?_⟩
         exact (hadj.mp hH).2 hG }⟩

private lemma iso_antiregular_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 2) (h0 : 0 ∉ G.degreeFinset) :
    Nonempty (G ≃g antiregularGraph 2) := by
  let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  have hdeg_pos : ∀ v : V, 0 < G.degree v := by
    intro v
    by_contra hle
    exact h0 ((G.mem_degreeFinset_iff 0).mpr ⟨v, by omega⟩)
  have hadj_of_ne : ∀ {x y : V}, x ≠ y → G.Adj x y := by
    intro x y hxy
    rcases G.degree_pos_iff_exists_adj x |>.mp (hdeg_pos x) with ⟨w, hxw⟩
    have hwx : w ≠ x := (G.ne_of_adj hxw).symm
    have hew : e w = e y := by
      have hex : e x ≠ e y := e.injective.ne hxy
      have hew' : e w ≠ e x := e.injective.ne hwx
      omega
    exact e.injective hew ▸ hxw
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  simp only [antiregularGraph_adj, Nat.add_one_sub_one]
  constructor
  · rintro ⟨hne, _⟩
    exact hadj_of_ne (e.injective.ne_iff.mp hne)
  · intro hG
    have hne : x ≠ y := G.ne_of_adj hG
    have hne_fin : e x ≠ e y := e.injective.ne hne
    exact ⟨hne_fin, by omega⟩

private lemma antiregular_induce_of_zero_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card V = n + 1) (hG : G.IsAntiregular) (h0 : 0 ∉ G.degreeFinset) :
    ∃ u : V, G.IsUniversal u ∧
      (∀ v : V, v ≠ u → G.degree v ≤ n - 1) ∧
      let G' : SimpleGraph {v : V // v ≠ u} := G.induce {v : V | v ≠ u}
      Fintype.card {v : V // v ≠ u} = n ∧ G'.IsAntiregular ∧ 0 ∈ G'.degreeFinset := by
  have hfin : G.degreeFinset = Finset.Icc 1 n := by
    simpa [hcard] using hG.degreeFinset_eq_of_zero_notMem h0
  have hn_mem : n ∈ G.degreeFinset := by
    rw [hfin, Finset.mem_Icc]
    omega
  rcases (G.mem_degreeFinset_iff n).mp hn_mem with ⟨u, hu⟩
  have huniv : G.IsUniversal u := (G.degree_eq_card_sub_one u).mp (by omega)
  have hdeg_le : ∀ v : V, v ≠ u → G.degree v ≤ n - 1 := by
    intro v hvu
    by_contra hgt
    have hlt : G.degree v < n + 1 := by
      simpa [hcard] using G.degree_lt_card_verts v
    have hdv : G.degree v = n := by omega
    have hv_univ : G.IsUniversal v := (G.degree_eq_card_sub_one v).mp (by omega)
    have htwo : ∀ w : V, 2 ≤ G.degree w := by
      intro w
      by_cases hwu : w = u
      · subst hwu; omega
      · by_cases hwv : w = v
        · subst hwv; omega
        · have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset w := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [mem_neighborFinset]
            rcases hz with rfl | rfl
            · exact (huniv (Ne.symm hwu)).symm
            · exact (hv_univ (Ne.symm hwv)).symm
          have hcard2 : ({u, v} : Finset V).card = 2 := Finset.card_pair hvu.symm
          rw [← card_neighborFinset_eq_degree]
          exact hcard2 ▸ Finset.card_le_card hsub
    have h1_mem : 1 ∈ G.degreeFinset := by
      rw [hfin, Finset.mem_Icc]
      omega
    rcases (G.mem_degreeFinset_iff 1).mp h1_mem with ⟨w, hw⟩
    have := htwo w
    omega
  let s : Set V := {v : V | v ≠ u}
  let G' : SimpleGraph {v : V // v ≠ u} := G.induce s
  have hcard' : Fintype.card {v : V // v ≠ u} = n := by
    have hmem_u : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
    have hc : ({v : V // v ≠ u} : Type _) ≃ {v : V // v ∈ Finset.univ.erase u} :=
      { toFun := fun v ↦ ⟨v.val, Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ _⟩⟩
        invFun := fun v ↦ ⟨v.val, (Finset.mem_erase.mp v.property).1⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr hc, Fintype.card_coe, Finset.card_erase_of_mem hmem_u,
      Finset.card_univ, hcard]
    omega
  have hdeg' : ∀ x : {v : V // v ≠ u}, G'.degree x = G.degree x.val - 1 := by
    intro x
    have himg :
        (G'.neighborFinset x).image Subtype.val = (G.neighborFinset x.val).erase u := by
      ext w
      simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase, Subtype.exists]
      constructor
      · rintro ⟨w', hw', hadj, rfl⟩
        exact ⟨hw', hadj⟩
      · rintro ⟨hwu, hadj⟩
        exact ⟨w, hwu, hadj, rfl⟩
    have humem : u ∈ G.neighborFinset x.val := by
      rw [mem_neighborFinset]
      exact (huniv x.property.symm).symm
    rw [← card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective _ Subtype.val_injective, himg,
      Finset.card_erase_of_mem humem, card_neighborFinset_eq_degree]
  have hfin' : G'.degreeFinset = Finset.Icc 0 (n - 2) := by
    ext d
    simp only [mem_degreeFinset_iff, Finset.mem_Icc]
    constructor
    · rintro ⟨x, rfl⟩
      rw [hdeg' x]
      have hxle := hdeg_le x.val x.property
      exact ⟨Nat.zero_le _, by omega⟩
    · rintro ⟨_, hd2⟩
      have hd1_mem : d + 1 ∈ G.degreeFinset := by
        rw [hfin, Finset.mem_Icc]
        omega
      rcases (G.mem_degreeFinset_iff (d + 1)).mp hd1_mem with ⟨v, hv⟩
      have hvu : v ≠ u := by
        intro heq
        subst heq
        omega
      refine ⟨⟨v, hvu⟩, ?_⟩
      rw [hdeg' ⟨v, hvu⟩, hv]
      omega
  have hG' : G'.IsAntiregular := by
    rw [isAntiregular_iff, hcard', degreeComplexity_def, hfin', Nat.card_Icc]
    exact ⟨hn, by omega⟩
  have h0' : 0 ∈ G'.degreeFinset := by
    rw [hfin', Finset.mem_Icc]
    omega
  exact ⟨u, huniv, hdeg_le, hcard', hG', h0'⟩

private lemma lift_iso_antiregular_succ {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : 2 ≤ n) {u : V} (huniv : G.IsUniversal u)
    (φ : G.induce {v : V | v ≠ u} ≃g (antiregularGraph n)ᶜ) :
    Nonempty (G ≃g antiregularGraph (n + 1)) := by
  classical
  let toFun : V → Fin (n + 1) := fun v ↦
    if hv : v = u then ⟨n, by omega⟩
    else ⟨n - 1 - (φ ⟨v, hv⟩).val, by omega⟩
  let invFun : Fin (n + 1) → V := fun k ↦
    if hk : k.val = n then u
    else (φ.symm ⟨n - 1 - k.val, by omega⟩).val
  have hleft : Function.LeftInverse invFun toFun := by
    intro v
    by_cases hv : v = u
    · subst hv
      simp [toFun, invFun]
    · simp only [toFun, hv, ↓reduceDIte]
      have hne : (n - 1 - (φ ⟨v, hv⟩).val) ≠ n := by omega
      simp only [invFun, hne, ↓reduceDIte]
      have hidx : (⟨n - 1 - (n - 1 - (φ ⟨v, hv⟩).val), by omega⟩ : Fin n) = φ ⟨v, hv⟩ := by
        apply Fin.ext
        have hlt : (φ ⟨v, hv⟩).val < n := (φ ⟨v, hv⟩).isLt
        dsimp only
        omega
      rw [hidx, φ.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro k
    by_cases hk : k.val = n
    · simp only [invFun, hk, ↓reduceDIte, toFun]
      exact Fin.ext hk.symm
    · let i : Fin n := ⟨n - 1 - k.val, by omega⟩
      have hinv : invFun k = (φ.symm i).val := by
        simp only [invFun, hk, ↓reduceDIte, i]
      have hne_u : (φ.symm i).val ≠ u := (φ.symm i).property
      rw [hinv]
      simp only [toFun, hne_u, ↓reduceDIte]
      apply Fin.ext
      change n - 1 - (φ ⟨(φ.symm i).val, hne_u⟩).val = k.val
      have hphi : φ ⟨(φ.symm i).val, hne_u⟩ = i := φ.apply_symm_apply i
      rw [hphi]
      have hlt : k.val < n := by omega
      dsimp only [i]
      omega
  refine ⟨{ toEquiv := ⟨toFun, invFun, hleft, hright⟩, map_rel_iff' := ?_ }⟩
  intro v w
  dsimp only [Equiv.coe_fn_mk, toFun]
  by_cases hv : v = u <;> by_cases hw : w = u
  · subst v w
    simp
  · subst v
    simp only [↓reduceDIte, hw]
    have hadj : G.Adj u w := huniv (Ne.symm hw)
    have hne : (⟨n, by omega⟩ : Fin (n + 1)) ≠ ⟨n - 1 - (φ ⟨w, hw⟩).val, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      dsimp only at this
      omega
    have hsum : (n + 1) - 1 ≤ n + (n - 1 - (φ ⟨w, hw⟩).val) := by omega
    rw [antiregularGraph_adj]
    exact iff_of_true ⟨hne, hsum⟩ hadj
  · subst w
    simp only [hv, ↓reduceDIte]
    have hadj : G.Adj v u := (huniv (Ne.symm hv)).symm
    have hne : (⟨n - 1 - (φ ⟨v, hv⟩).val, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      dsimp only at this
      omega
    have hsum : (n + 1) - 1 ≤ (n - 1 - (φ ⟨v, hv⟩).val) + n := by omega
    rw [antiregularGraph_adj]
    exact iff_of_true ⟨hne, hsum⟩ hadj
  · simp only [hv, hw, ↓reduceDIte]
    have hφ :
        (antiregularGraph n)ᶜ.Adj (φ ⟨v, hv⟩) (φ ⟨w, hw⟩) ↔ G.Adj v w := by
      simpa using φ.map_adj_iff (v := ⟨v, hv⟩) (w := ⟨w, hw⟩)
    rw [← hφ, compl_adj, antiregularGraph_adj, antiregularGraph_adj]
    have hvi : (φ ⟨v, hv⟩).val < n := (φ ⟨v, hv⟩).isLt
    have hwi : (φ ⟨w, hw⟩).val < n := (φ ⟨w, hw⟩).isLt
    simp only [ne_eq, Fin.ext_iff, not_and, not_le]
    constructor
    · rintro ⟨hne, hsum⟩
      have hne' : (φ ⟨v, hv⟩).val ≠ (φ ⟨w, hw⟩).val := by omega
      exact ⟨hne', fun _ ↦ by omega⟩
    · rintro ⟨hne, hsum⟩
      have hne' : n - 1 - (φ ⟨v, hv⟩).val ≠ n - 1 - (φ ⟨w, hw⟩).val := by omega
      exact ⟨hne', by omega⟩

private theorem antiregular_iso_aux.{u} :
    ∀ n : ℕ, 2 ≤ n →
      ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
        Fintype.card V = n → G.IsAntiregular →
          (0 ∉ G.degreeFinset → Nonempty (G ≃g antiregularGraph n)) ∧
          (0 ∈ G.degreeFinset → Nonempty (G ≃g (antiregularGraph n)ᶜ)) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ n ih =>
    intro hn V _ G _ hcard hG
    have hnot0 :
        ∀ {W : Type u} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj],
          Fintype.card W = n + 1 → H.IsAntiregular → 0 ∉ H.degreeFinset →
            Nonempty (H ≃g antiregularGraph (n + 1)) := by
      intro W _ H _ hWcard hH hH0
      rcases eq_or_lt_of_le hn with h2 | hgt
      · have hW2 : Fintype.card W = 2 := by omega
        have heq : n + 1 = 2 := by omega
        rw [heq]
        exact iso_antiregular_two hW2 hH0
      · classical
        have hn2 : 2 ≤ n := by omega
        rcases antiregular_induce_of_zero_notMem hn2 hWcard hH hH0 with
          ⟨v₀, huniv, _, hcard', hH', h0'⟩
        rcases (ih hn2 hcard' hH').2 h0' with ⟨φ⟩
        exact lift_iso_antiregular_succ hn2 huniv φ
    refine ⟨hnot0 hcard hG, fun h0 ↦ ?_⟩
    classical
    have hGc : Gᶜ.IsAntiregular := hG.compl
    have hGc0 : 0 ∉ Gᶜ.degreeFinset := by
      intro hmem
      rcases (Gᶜ.mem_degreeFinset_iff 0).mp hmem with ⟨v, hv⟩
      rw [degree_compl] at hv
      have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
      have hdeg : G.degree v = Fintype.card V - 1 := by omega
      have hmem' : Fintype.card V - 1 ∈ G.degreeFinset :=
        (G.mem_degreeFinset_iff (Fintype.card V - 1)).mpr ⟨v, hdeg⟩
      exact (hG.zero_mem_degreeFinset_iff.mp h0) hmem'
    rcases hnot0 hcard hGc hGc0 with ⟨e⟩
    exact nonempty_iso_compl_of_iso_compl e

/-- **Classification (connected branch)**: every antiregular graph on `n` vertices with no
vertex of degree `0` is isomorphic to `antiregularGraph n`. -/
theorem IsAntiregular.nonempty_iso_antiregularGraph_of_zero_notMem {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsAntiregular)
    (h0 : 0 ∉ G.degreeFinset) :
    Nonempty (G ≃g antiregularGraph (Fintype.card V)) :=
  (antiregular_iso_aux (Fintype.card V) h.two_le_card rfl h).1 h0

/-- **Classification (disconnected branch)**: every antiregular graph on `n` vertices having a
vertex of degree `0` is isomorphic to `(antiregularGraph n)ᶜ`. -/
theorem IsAntiregular.nonempty_iso_compl_antiregularGraph_of_zero_mem {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsAntiregular)
    (h0 : 0 ∈ G.degreeFinset) :
    Nonempty (G ≃g (antiregularGraph (Fintype.card V))ᶜ) :=
  (antiregular_iso_aux (Fintype.card V) h.two_le_card rfl h).2 h0

/-- An antiregular graph is connected if and only if `0 ∉ G.degreeFinset`. -/
theorem IsAntiregular.connected_iff_zero_notMem_degreeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsAntiregular) :
    G.Connected ↔ 0 ∉ G.degreeFinset := by
  constructor
  · intro hc h0
    have : Nontrivial V := h.nontrivial
    rcases (G.mem_degreeFinset_iff 0).mp h0 with ⟨v, hv⟩
    have hpos := hc.preconnected.degree_pos_of_nontrivial v
    omega
  · intro h0
    rcases h.nonempty_iso_antiregularGraph_of_zero_notMem h0 with ⟨e⟩
    exact e.connected_iff.mpr (connected_antiregularGraph h.two_le_card)

/-- An antiregular graph on `n` vertices is connected if and only if `n - 1 ∈ G.degreeFinset`. -/
theorem IsAntiregular.connected_iff_card_sub_one_mem_degreeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsAntiregular) :
    G.Connected ↔ Fintype.card V - 1 ∈ G.degreeFinset := by
  rw [h.connected_iff_zero_notMem_degreeFinset, h.zero_notMem_degreeFinset_iff]

/-- An antiregular graph on `n` vertices is connected if and only if it is isomorphic to
`antiregularGraph n`. -/
theorem IsAntiregular.connected_iff_nonempty_iso_antiregularGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsAntiregular) :
    G.Connected ↔ Nonempty (G ≃g antiregularGraph (Fintype.card V)) := by
  constructor
  · intro hc
    exact h.nonempty_iso_antiregularGraph_of_zero_notMem
      (h.connected_iff_zero_notMem_degreeFinset.mp hc)
  · rintro ⟨e⟩
    exact e.connected_iff.mpr (connected_antiregularGraph h.two_le_card)

/-- An antiregular graph is disconnected if and only if `0 ∈ G.degreeFinset`. -/
theorem IsAntiregular.not_connected_iff_zero_mem_degreeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsAntiregular) :
    ¬ G.Connected ↔ 0 ∈ G.degreeFinset := by
  rw [h.connected_iff_zero_notMem_degreeFinset, not_not]

/-- An antiregular graph on `n` vertices is disconnected if and only if
`n - 1 ∉ G.degreeFinset`. -/
theorem IsAntiregular.not_connected_iff_card_sub_one_notMem_degreeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsAntiregular) :
    ¬ G.Connected ↔ Fintype.card V - 1 ∉ G.degreeFinset := by
  rw [h.connected_iff_card_sub_one_mem_degreeFinset]

/-- An antiregular graph on `n` vertices is disconnected if and only if it is isomorphic to
`(antiregularGraph n)ᶜ`. -/
theorem IsAntiregular.not_connected_iff_nonempty_iso_compl_antiregularGraph {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsAntiregular) :
    ¬ G.Connected ↔ Nonempty (G ≃g (antiregularGraph (Fintype.card V))ᶜ) := by
  constructor
  · intro hnc
    exact h.nonempty_iso_compl_antiregularGraph_of_zero_mem
      (h.not_connected_iff_zero_mem_degreeFinset.mp hnc)
  · rintro ⟨e⟩ hc
    exact not_connected_compl_antiregularGraph h.two_le_card (e.connected_iff.mp hc)

/-- **Full Classification of Antiregular Graphs**: a finite simple graph on `n` vertices is
antiregular if and only if `2 ≤ n` and `G` is isomorphic to either `antiregularGraph n` or its
complement `(antiregularGraph n)ᶜ`. -/
theorem isAntiregular_iff_nonempty_iso_or_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsAntiregular ↔ 2 ≤ Fintype.card V ∧
      (Nonempty (G ≃g antiregularGraph (Fintype.card V)) ∨
        Nonempty (G ≃g (antiregularGraph (Fintype.card V))ᶜ)) := by
  constructor
  · intro h
    refine ⟨h.two_le_card, ?_⟩
    by_cases h0 : 0 ∈ G.degreeFinset
    · exact Or.inr (h.nonempty_iso_compl_antiregularGraph_of_zero_mem h0)
    · exact Or.inl (h.nonempty_iso_antiregularGraph_of_zero_notMem h0)
  · rintro ⟨hcard, h_iso⟩
    rcases h_iso with h1 | h2
    · rcases h1 with ⟨e⟩
      exact (Iso.isAntiregular_iff e).mpr (isAntiregular_antiregularGraph hcard)
    · rcases h2 with ⟨e⟩
      exact (Iso.isAntiregular_iff e).mpr (isAntiregular_compl_antiregularGraph hcard)

end Classification

/-! ### 4. Non-Vacuity and Boundary Witnesses -/

section Witnesses

/-- No finite simple graph on a subsingleton vertex type is antiregular. -/
theorem not_isAntiregular_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ¬ G.IsAntiregular := by
  intro h
  have h1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have h2 := h.two_le_card
  omega

/-- No simple graph on `Fin 1` is antiregular. -/
theorem not_isAntiregular_fin_one (G : SimpleGraph (Fin 1)) [DecidableRel G.Adj] :
    ¬ G.IsAntiregular :=
  not_isAntiregular_of_subsingleton G

/-- On `2` vertices, `antiregularGraph 2` equals the complete graph `⊤`. -/
theorem antiregularGraph_two_eq_top : antiregularGraph 2 = ⊤ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiregularGraph_adj]

/-- On `2` vertices, `(antiregularGraph 2)ᶜ` equals the empty graph `⊥`. -/
theorem compl_antiregularGraph_two_eq_bot : (antiregularGraph 2)ᶜ = ⊥ := by
  rw [antiregularGraph_two_eq_top, compl_top]

/-- `antiregularGraph 2` is antiregular. -/
theorem isAntiregular_antiregularGraph_two : (antiregularGraph 2).IsAntiregular :=
  isAntiregular_antiregularGraph (by decide)

/-- `(antiregularGraph 2)ᶜ` is antiregular. -/
theorem isAntiregular_compl_antiregularGraph_two : (antiregularGraph 2)ᶜ.IsAntiregular :=
  isAntiregular_compl_antiregularGraph (by decide)

/-- `antiregularGraph 2` and `(antiregularGraph 2)ᶜ` are non-isomorphic. -/
theorem not_nonempty_iso_compl_antiregularGraph_two :
    IsEmpty (antiregularGraph 2 ≃g (antiregularGraph 2)ᶜ) :=
  not_nonempty_iso_compl_antiregularGraph (by decide)

/-- The vertex degree vector of `antiregularGraph 4` is `![1, 2, 2, 3]`. -/
theorem degree_antiregularGraph_four :
    (fun i : Fin 4 ↦ (antiregularGraph 4).degree i) = ![1, 2, 2, 3] := by
  funext i
  fin_cases i <;> simp [degree_antiregularGraph]

/-- The degree finset of `antiregularGraph 4` is `{1, 2, 3}`. -/
theorem degreeFinset_antiregularGraph_four :
    (antiregularGraph 4).degreeFinset = {1, 2, 3} := by
  rw [degreeFinset_antiregularGraph (by decide)]
  decide

/-- `antiregularGraph 4` is antiregular. -/
theorem isAntiregular_antiregularGraph_four : (antiregularGraph 4).IsAntiregular :=
  isAntiregular_antiregularGraph (by decide)

/-- The vertex degree vector of the `4`-vertex path graph `pathGraph 4` is `![1, 2, 2, 1]`. -/
theorem degree_pathGraph_four :
    (fun i : Fin 4 ↦ (pathGraph 4).degree i) = ![1, 2, 2, 1] := by
  funext i
  have h0 : (pathGraph 4).neighborFinset 0 = {1} := by
    ext j; fin_cases j <;> simp [pathGraph_adj]
  have h1 : (pathGraph 4).neighborFinset 1 = {0, 2} := by
    ext j; fin_cases j <;> simp [pathGraph_adj]
  have h2 : (pathGraph 4).neighborFinset 2 = {1, 3} := by
    ext j; fin_cases j <;> simp [pathGraph_adj]
  have h3 : (pathGraph 4).neighborFinset 3 = {2} := by
    ext j; fin_cases j <;> simp [pathGraph_adj]
  fin_cases i <;> simp [← card_neighborFinset_eq_degree, h0, h1, h2, h3]

/-- The degree finset of `pathGraph 4` is `{1, 2}`. -/
theorem degreeFinset_pathGraph_four : (pathGraph 4).degreeFinset = {1, 2} := by
  ext d
  simp only [mem_degreeFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    have hdeg := congrFun degree_pathGraph_four i
    fin_cases i <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨0, by simpa using congrFun degree_pathGraph_four 0⟩
    · exact ⟨1, by simpa using congrFun degree_pathGraph_four 1⟩

/-- The degree complexity of `pathGraph 4` is `2`. -/
theorem degreeComplexity_pathGraph_four : (pathGraph 4).degreeComplexity = 2 := by
  rw [degreeComplexity_def, degreeFinset_pathGraph_four]
  decide

/-- The `4`-vertex path graph `pathGraph 4` is not antiregular. -/
theorem not_isAntiregular_pathGraph_four : ¬ (pathGraph 4).IsAntiregular := by
  intro h
  have hc := h.degreeComplexity_eq
  rw [degreeComplexity_pathGraph_four, Fintype.card_fin] at hc
  omega

end Witnesses

end SimpleGraph
