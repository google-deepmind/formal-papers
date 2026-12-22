module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Turán Subset Covering Numbers and the Erdős–Spencer Upper Bound

This module develops the theory of $(k, l)$-subset coverings of finite sets `U : Finset α`, the
Turán covering numbers `Finset.turanCoveringNumberOn U k l` and
`Finset.turanCoveringNumber n k l`, the elementary double-counting lower bound, the Erdős–Spencer
probabilistic upper bound (1974), and exact evaluations in the degenerate and boundary cases
`(4, 3, 2)`. All results are proved under standard Lean axioms.

## Main declarations

- `Finset.IsSubsetCovering`, `Finset.isSubsetCovering_def`, `Finset.isSubsetCovering_iff`,
  `Finset.exists_isSubsetCovering`: $(k, l)$-subset coverings of `U : Finset α` and basic
  characterization and existence APIs.
- `Finset.turanCoveringNumberOn`, `Finset.turanCoveringNumberOn_def`,
  `Finset.turanCoveringNumber`: minimum cardinality of a $(k, l)$-subset covering on `U` and on
  `Fin n`, together with embedding invariance and cardinal equivalence.
- `Finset.choose_le_turanCoveringNumberOn_mul_choose`,
  `Finset.choose_div_le_turanCoveringNumber`, `Finset.choose_div_le_turanCoveringNumberOn`:
  the elementary double-counting lower bound
  `n.choose l / k.choose l ≤ turanCoveringNumber n k l`.
- `Finset.turanCoveringNumber_le_erdos_spencer`, `Finset.turanCoveringNumberOn_le_erdos_spencer`:
  the Erdős–Spencer upper bound
  `turanCoveringNumber n k l ≤ (1 + 2 / log 2) * (n.choose l / k.choose l) * log (k.choose l)`
  for `1 ≤ l < k ≤ n`.
- `Finset.turanCoveringNumberOn_self`, `Finset.turanCoveringNumber_self`,
  `Finset.turanCoveringNumberOn_card`, `Finset.turanCoveringNumber_univ`,
  `Finset.turanCoveringNumber_four_three_two`: exact boundary and sharpness evaluations.

## References

* Ciprian Demeter, Ruixiang Zhang, *On the $N$-set occupancy problem*, arXiv:2403.10678 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Finset

/-! ### Subset Coverings and Basic API -/

section SubsetCovering

variable {α : Type*}

/-- A family `ℱ` of `k`-subsets of `U` is a `(k, l)`-subset covering of `U` if every member of
`ℱ` is a `k`-subset of `U` and every `l`-subset of `U` is contained in some member of `ℱ`. -/
def IsSubsetCovering (U : Finset α) (k l : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  (∀ S ∈ ℱ, S ⊆ U ∧ S.card = k) ∧ ∀ L ∈ U.powersetCard l, ∃ S ∈ ℱ, L ⊆ S

/-- Definitional characterization of `Finset.IsSubsetCovering`. -/
theorem isSubsetCovering_def (U : Finset α) (k l : ℕ) (ℱ : Finset (Finset α)) :
    U.IsSubsetCovering k l ℱ ↔
      (∀ S ∈ ℱ, S ⊆ U ∧ S.card = k) ∧ ∀ L ∈ U.powersetCard l, ∃ S ∈ ℱ, L ⊆ S :=
  Iff.rfl

/-- Characterization of `Finset.IsSubsetCovering` via `powersetCard`. -/
theorem isSubsetCovering_iff (U : Finset α) (k l : ℕ) (ℱ : Finset (Finset α)) :
    U.IsSubsetCovering k l ℱ ↔
      ℱ ⊆ U.powersetCard k ∧ ∀ L ⊆ U, L.card = l → ∃ S ∈ ℱ, L ⊆ S := by
  rw [isSubsetCovering_def]
  simp only [Finset.subset_iff, Finset.mem_powersetCard]
  exact and_congr Iff.rfl ⟨fun h L hLU hLl ↦ h L ⟨hLU, hLl⟩, fun h L ⟨hLU, hLl⟩ ↦ h L hLU hLl⟩

/-- The empty family is a `(k, l)`-subset covering of `U` if and only if `U.card < l`. -/
@[simp]
theorem isSubsetCovering_empty_iff (U : Finset α) (k l : ℕ) :
    U.IsSubsetCovering k l ∅ ↔ U.card < l := by
  rw [isSubsetCovering_def]
  simp only [notMem_empty, false_implies, implies_true, true_and, mem_powersetCard]
  constructor
  · intro h
    by_contra! hle
    obtain ⟨L, hLU, hLl⟩ := Finset.exists_subset_card_eq hle
    obtain ⟨_, hfalse, _⟩ := h L ⟨hLU, hLl⟩
    exact hfalse
  · rintro hlt L ⟨hLU, hLl⟩
    have := Finset.card_le_card hLU
    omega

private lemma exists_subset_superset_card_eq {U L : Finset α} {k : ℕ}
    (hLU : L ⊆ U) (hLk : L.card ≤ k) (hkU : k ≤ U.card) :
    ∃ S ⊆ U, S.card = k ∧ L ⊆ S := by
  classical
  have hdiff : k - L.card ≤ (U \ L).card := by
    rw [Finset.card_sdiff_of_subset hLU]
    omega
  obtain ⟨T, hTU, hTk⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint L T := disjoint_sdiff_self_right.mono_right hTU
  refine ⟨L ∪ T, Finset.union_subset hLU (hTU.trans Finset.sdiff_subset), ?_,
    Finset.subset_union_left⟩
  rw [Finset.card_union_of_disjoint hdisj, hTk]
  omega

/-- The complete family `U.powersetCard k` is a `(k, l)`-subset covering of `U` if and only if
either `l ≤ k ≤ U.card` or `U.card < l`. -/
theorem isSubsetCovering_powersetCard (U : Finset α) (k l : ℕ) :
    U.IsSubsetCovering k l (U.powersetCard k) ↔ (l ≤ k ∧ k ≤ U.card) ∨ U.card < l := by
  rw [isSubsetCovering_def]
  constructor
  · rintro ⟨_, hcov⟩
    by_cases hlt : U.card < l
    · exact Or.inr hlt
    · left
      have hlU : l ≤ U.card := not_lt.mp hlt
      obtain ⟨L, hLU, hLl⟩ := Finset.exists_subset_card_eq hlU
      obtain ⟨S, hSmem, hLS⟩ := hcov L (Finset.mem_powersetCard.mpr ⟨hLU, hLl⟩)
      obtain ⟨hSU, hSk⟩ := Finset.mem_powersetCard.mp hSmem
      have hcardLS := Finset.card_le_card hLS
      have hcardSU := Finset.card_le_card hSU
      omega
  · rintro (⟨hlk, hkU⟩ | hlt)
    · refine ⟨fun S hS ↦ Finset.mem_powersetCard.mp hS, fun L hL ↦ ?_⟩
      obtain ⟨hLU, hLl⟩ := Finset.mem_powersetCard.mp hL
      obtain ⟨S, hSU, hSk, hLS⟩ := exists_subset_superset_card_eq hLU (hLl ▸ hlk) hkU
      exact ⟨S, Finset.mem_powersetCard.mpr ⟨hSU, hSk⟩, hLS⟩
    · refine ⟨fun S hS ↦ Finset.mem_powersetCard.mp hS, fun L hL ↦ ?_⟩
      obtain ⟨hLU, hLl⟩ := Finset.mem_powersetCard.mp hL
      have := Finset.card_le_card hLU
      omega

/-- The complete `k`-uniform family `U.powersetCard k` is a `(k, l)`-subset covering whenever
`l ≤ k ≤ U.card`. -/
theorem isSubsetCovering_powersetCard_of_le (U : Finset α) {k l : ℕ}
    (hlk : l ≤ k) (hkU : k ≤ U.card) :
    U.IsSubsetCovering k l (U.powersetCard k) :=
  (isSubsetCovering_powersetCard U k l).mpr (Or.inl ⟨hlk, hkU⟩)

/-- Existence of a `(k, l)`-subset covering of `U` whenever `l ≤ k ≤ U.card`. -/
theorem exists_isSubsetCovering (U : Finset α) {k l : ℕ}
    (hlk : l ≤ k) (hkU : k ≤ U.card) :
    ∃ ℱ : Finset (Finset α), U.IsSubsetCovering k l ℱ :=
  ⟨U.powersetCard k, isSubsetCovering_powersetCard_of_le U hlk hkU⟩

/-- Enlarging a `(k, l)`-subset covering with additional `k`-subsets of `U` preserves
`IsSubsetCovering`. -/
theorem IsSubsetCovering.mono_family {U : Finset α} {k l : ℕ} {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : U.IsSubsetCovering k l ℱ) (hsub : ℱ ⊆ 𝒢) (h𝒢 : ∀ S ∈ 𝒢, S ⊆ U ∧ S.card = k) :
    U.IsSubsetCovering k l 𝒢 :=
  ⟨h𝒢, fun L hL ↦ by
    obtain ⟨S, hSℱ, hLS⟩ := hℱ.2 L hL
    exact ⟨S, hsub hSℱ, hLS⟩⟩

/-- Every `(k, l)`-subset covering is also a `(k, l')`-subset covering for `l' ≤ l ≤ U.card`. -/
theorem IsSubsetCovering.mono_right {U : Finset α} {k l l' : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : U.IsSubsetCovering k l ℱ) (hl' : l' ≤ l) (hlU : l ≤ U.card) :
    U.IsSubsetCovering k l' ℱ := by
  refine ⟨hℱ.1, fun L' hL' ↦ ?_⟩
  obtain ⟨hL'U, hL'c⟩ := Finset.mem_powersetCard.mp hL'
  obtain ⟨L, hLU, hLc, hL'L⟩ := exists_subset_superset_card_eq hL'U (hL'c ▸ hl') hlU
  obtain ⟨S, hSℱ, hLS⟩ := hℱ.2 L (Finset.mem_powersetCard.mpr ⟨hLU, hLc⟩)
  exact ⟨S, hSℱ, hL'L.trans hLS⟩

/-- If `U.IsSubsetCovering k l ℱ` and `l ≤ U.card`, then `ℱ` is nonempty. -/
theorem IsSubsetCovering.nonempty_of_le {U : Finset α} {k l : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : U.IsSubsetCovering k l ℱ) (hlU : l ≤ U.card) : ℱ.Nonempty := by
  obtain ⟨L, hLU, hLl⟩ := Finset.exists_subset_card_eq hlU
  obtain ⟨S, hSℱ, _⟩ := hℱ.2 L (Finset.mem_powersetCard.mpr ⟨hLU, hLl⟩)
  exact ⟨S, hSℱ⟩

/-- If `U.IsSubsetCovering k l ℱ` and `l ≤ U.card`, then `l ≤ k` and `k ≤ U.card`. -/
theorem IsSubsetCovering.le_of_le {U : Finset α} {k l : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : U.IsSubsetCovering k l ℱ) (hlU : l ≤ U.card) : l ≤ k ∧ k ≤ U.card := by
  obtain ⟨L, hLU, hLl⟩ := Finset.exists_subset_card_eq hlU
  obtain ⟨S, hSℱ, hLS⟩ := hℱ.2 L (Finset.mem_powersetCard.mpr ⟨hLU, hLl⟩)
  obtain ⟨hSU, hSk⟩ := hℱ.1 S hSℱ
  have := Finset.card_le_card hLS
  have := Finset.card_le_card hSU
  omega

/-- Mapping `U` and `ℱ` along an embedding `e : α ↪ β` preserves and reflects
`IsSubsetCovering`. -/
@[simp]
theorem isSubsetCovering_map_iff {β : Type*} (e : α ↪ β) (U : Finset α) (k l : ℕ)
    (ℱ : Finset (Finset α)) :
    (U.map e).IsSubsetCovering k l (ℱ.map (Finset.mapEmbedding e).toEmbedding) ↔
      U.IsSubsetCovering k l ℱ := by
  let E : Finset α ↪ Finset β := (Finset.mapEmbedding e).toEmbedding
  have hE : ∀ A : Finset α, E A = A.map e := fun _ ↦ rfl
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · intro S hS
    obtain ⟨hSU, hSc⟩ := h.1 (E S) (Finset.mem_map.mpr ⟨S, hS, rfl⟩)
    rw [hE] at hSU hSc
    rw [Finset.map_subset_map] at hSU
    rw [Finset.card_map] at hSc
    exact ⟨hSU, hSc⟩
  · intro L hL
    obtain ⟨hLU, hLc⟩ := Finset.mem_powersetCard.mp hL
    have hLmap : L.map e ∈ (U.map e).powersetCard l :=
      Finset.mem_powersetCard.mpr ⟨Finset.map_subset_map.mpr hLU, by simp [hLc]⟩
    obtain ⟨S', hS', hLS'⟩ := h.2 (L.map e) hLmap
    obtain ⟨S, hSℱ, rfl⟩ := Finset.mem_map.mp hS'
    rw [hE, Finset.map_subset_map] at hLS'
    exact ⟨S, hSℱ, hLS'⟩
  · intro S' hS'
    obtain ⟨S, hSℱ, rfl⟩ := Finset.mem_map.mp hS'
    obtain ⟨hSU, hSc⟩ := h.1 S hSℱ
    rw [hE]
    exact ⟨Finset.map_subset_map.mpr hSU, by simp [hSc]⟩
  · intro L' hL'
    rw [Finset.powersetCard_map, Finset.mem_map] at hL'
    obtain ⟨L, hL, rfl⟩ := hL'
    obtain ⟨S, hSℱ, hLS⟩ := h.2 L hL
    refine ⟨E S, Finset.mem_map.mpr ⟨S, hSℱ, rfl⟩, ?_⟩
    change E L ⊆ E S
    rw [hE, hE, Finset.map_subset_map]
    exact hLS

/-- Mapping a `(k, l)`-subset covering along an embedding yields a `(k, l)`-subset covering. -/
theorem IsSubsetCovering.map {β : Type*} {U : Finset α} {k l : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : U.IsSubsetCovering k l ℱ) (e : α ↪ β) :
    (U.map e).IsSubsetCovering k l (ℱ.map (Finset.mapEmbedding e).toEmbedding) :=
  (isSubsetCovering_map_iff e U k l ℱ).mpr hℱ

end SubsetCovering

/-! ### Turán Covering Numbers on Finite Sets and `Fin n` -/

section CoveringNumber

variable {α : Type*}

/-- The Turán covering number `turanCoveringNumberOn U k l` (denoted $M(U, k, l)$) is the
minimum cardinality of a family `ℱ` of `k`-subsets of `U` covering every `l`-subset of `U`
(defaulting to `0` when no such family exists). -/
noncomputable def turanCoveringNumberOn (U : Finset α) (k l : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ ℱ : Finset (Finset α), U.IsSubsetCovering k l ℱ ∧ ℱ.card = m}

/-- Definitional unfolding of `Finset.turanCoveringNumberOn`. -/
theorem turanCoveringNumberOn_def (U : Finset α) (k l : ℕ) :
    U.turanCoveringNumberOn k l =
      sInf {m : ℕ | ∃ ℱ : Finset (Finset α), U.IsSubsetCovering k l ℱ ∧ ℱ.card = m} := by
  unfold turanCoveringNumberOn
  rfl

/-- Any `(k, l)`-subset covering `ℱ` of `U` has cardinality at least
`U.turanCoveringNumberOn k l`. -/
theorem turanCoveringNumberOn_le_card {U : Finset α} {k l : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : U.IsSubsetCovering k l ℱ) :
    U.turanCoveringNumberOn k l ≤ ℱ.card :=
  Nat.sInf_le ⟨ℱ, hℱ, rfl⟩

/-- Whenever `l ≤ k ≤ U.card`, there exists a `(k, l)`-subset covering of `U` attaining
`U.turanCoveringNumberOn k l`. -/
theorem exists_isSubsetCovering_card_eq (U : Finset α) {k l : ℕ}
    (hlk : l ≤ k) (hkU : k ≤ U.card) :
    ∃ ℱ : Finset (Finset α), U.IsSubsetCovering k l ℱ ∧ ℱ.card = U.turanCoveringNumberOn k l := by
  obtain ⟨ℱ₀, hℱ₀⟩ := exists_isSubsetCovering U hlk hkU
  have hne :
      {m : ℕ | ∃ ℱ : Finset (Finset α), U.IsSubsetCovering k l ℱ ∧ ℱ.card = m}.Nonempty :=
    ⟨ℱ₀.card, ℱ₀, hℱ₀, rfl⟩
  exact Nat.sInf_mem hne

private lemma turanCoveringNumberOn_eq_zero_of_not_le {U : Finset α} {k l : ℕ}
    (hlU : l ≤ U.card) (h : ¬ (l ≤ k ∧ k ≤ U.card)) :
    U.turanCoveringNumberOn k l = 0 := by
  have hempty :
      {m : ℕ | ∃ ℱ : Finset (Finset α), U.IsSubsetCovering k l ℱ ∧ ℱ.card = m} = ∅ := by
    ext m
    refine ⟨?_, False.elim⟩
    rintro ⟨ℱ, hℱ, _⟩
    exact h (hℱ.le_of_le hlU)
  rw [turanCoveringNumberOn_def, hempty, Nat.sInf_empty]

/-- The Turán covering number of `U` is at most `(U.card).choose k`. -/
theorem turanCoveringNumberOn_le_choose (U : Finset α) (k l : ℕ) :
    U.turanCoveringNumberOn k l ≤ U.card.choose k := by
  by_cases h : (l ≤ k ∧ k ≤ U.card) ∨ U.card < l
  · rw [← isSubsetCovering_powersetCard] at h
    simpa [Finset.card_powersetCard] using turanCoveringNumberOn_le_card h
  · push Not at h
    rw [turanCoveringNumberOn_eq_zero_of_not_le h.2 (fun hle ↦ by have := h.1 hle.1; omega)]
    exact Nat.zero_le _

/-- Positivity of `U.turanCoveringNumberOn k l` when `l ≤ k ≤ U.card`. -/
theorem turanCoveringNumberOn_pos {U : Finset α} {k l : ℕ}
    (hlk : l ≤ k) (hkU : k ≤ U.card) :
    0 < U.turanCoveringNumberOn k l := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isSubsetCovering_card_eq U hlk hkU
  rw [← hcard]
  exact Finset.card_pos.mpr (hℱ.nonempty_of_le (hlk.trans hkU))

/-- When `U.card < l`, the empty family covers vacuously, so `U.turanCoveringNumberOn k l = 0`. -/
@[simp]
theorem turanCoveringNumberOn_eq_zero_of_lt {U : Finset α} {k l : ℕ} (hlt : U.card < l) :
    U.turanCoveringNumberOn k l = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa using turanCoveringNumberOn_le_card ((isSubsetCovering_empty_iff U k l).mpr hlt)

/-- Covering all `0`-subsets when `k ≤ U.card` requires exactly one `k`-subset. -/
@[simp]
theorem turanCoveringNumberOn_zero_right {U : Finset α} {k : ℕ} (hkU : k ≤ U.card) :
    U.turanCoveringNumberOn k 0 = 1 := by
  refine le_antisymm ?_ (turanCoveringNumberOn_pos (Nat.zero_le k) hkU)
  obtain ⟨S, hSU, hSk⟩ := Finset.exists_subset_card_eq hkU
  have hcov : U.IsSubsetCovering k 0 {S} := by
    refine ⟨fun T hT ↦ ?_, fun L hL ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hT]
      exact ⟨hSU, hSk⟩
    · rw [Finset.powersetCard_zero, Finset.mem_singleton] at hL
      subst hL
      exact ⟨S, Finset.mem_singleton_self S, Finset.empty_subset S⟩
  simpa using turanCoveringNumberOn_le_card hcov

/-- Monotonicity of `U.turanCoveringNumberOn k l` in `l` when `l' ≤ l ≤ k ≤ U.card`. -/
theorem turanCoveringNumberOn_mono_right {U : Finset α} {k l l' : ℕ}
    (hl' : l' ≤ l) (hlk : l ≤ k) (hkU : k ≤ U.card) :
    U.turanCoveringNumberOn k l' ≤ U.turanCoveringNumberOn k l := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isSubsetCovering_card_eq U hlk hkU
  rw [← hcard]
  exact turanCoveringNumberOn_le_card (hℱ.mono_right hl' (hlk.trans hkU))

private lemma turanCoveringNumberOn_le_map {β : Type*} (e : α ↪ β) (U : Finset α) (k l : ℕ) :
    U.turanCoveringNumberOn k l ≤ (U.map e).turanCoveringNumberOn k l := by
  classical
  by_cases h : l ≤ k ∧ k ≤ U.card
  · have hmap : k ≤ (U.map e).card := by simpa using h.2
    obtain ⟨𝒢, h𝒢, hcard⟩ := exists_isSubsetCovering_card_eq (U.map e) h.1 hmap
    let pull : Finset β → Finset α := fun S' ↦ U.filter (fun a ↦ e a ∈ S')
    have hpull_map : ∀ S' ⊆ U.map e, (pull S').map e = S' := by
      intro S' hS'U
      ext b
      simp only [pull, Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨_, haS'⟩, rfl⟩
        exact haS'
      · intro hbS'
        obtain ⟨a, haU, rfl⟩ := Finset.mem_map.mp (hS'U hbS')
        exact ⟨a, ⟨haU, hbS'⟩, rfl⟩
    let ℱ : Finset (Finset α) := 𝒢.image pull
    have hℱ : U.IsSubsetCovering k l ℱ := by
      refine ⟨fun S hS ↦ ?_, fun L hL ↦ ?_⟩
      · obtain ⟨S', hS'𝒢, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨hS'U, hS'c⟩ := h𝒢.1 S' hS'𝒢
        refine ⟨Finset.filter_subset _ U, ?_⟩
        rw [← Finset.card_map e, hpull_map S' hS'U, hS'c]
      · obtain ⟨hLU, hLc⟩ := Finset.mem_powersetCard.mp hL
        have hLmap : L.map e ∈ (U.map e).powersetCard l :=
          Finset.mem_powersetCard.mpr ⟨Finset.map_subset_map.mpr hLU, by simp [hLc]⟩
        obtain ⟨S', hS'𝒢, hLS'⟩ := h𝒢.2 (L.map e) hLmap
        refine ⟨pull S', Finset.mem_image.mpr ⟨S', hS'𝒢, rfl⟩, fun a haL ↦ ?_⟩
        exact Finset.mem_filter.mpr ⟨hLU haL, hLS' (Finset.mem_map.mpr ⟨a, haL, rfl⟩)⟩
    calc U.turanCoveringNumberOn k l ≤ ℱ.card := turanCoveringNumberOn_le_card hℱ
      _ ≤ 𝒢.card := Finset.card_image_le
      _ = (U.map e).turanCoveringNumberOn k l := hcard
  · by_cases hlt : U.card < l
    · rw [turanCoveringNumberOn_eq_zero_of_lt hlt]
      exact Nat.zero_le _
    · rw [turanCoveringNumberOn_eq_zero_of_not_le (not_lt.mp hlt) h]
      exact Nat.zero_le _

/-- Embedding invariance of `Finset.turanCoveringNumberOn`. -/
@[simp]
theorem turanCoveringNumberOn_map {β : Type*} (e : α ↪ β) (U : Finset α) (k l : ℕ) :
    (U.map e).turanCoveringNumberOn k l = U.turanCoveringNumberOn k l := by
  refine le_antisymm ?_ (turanCoveringNumberOn_le_map e U k l)
  by_cases h : l ≤ k ∧ k ≤ U.card
  · obtain ⟨ℱ, hℱ, hcard⟩ := exists_isSubsetCovering_card_eq U h.1 h.2
    have hmap : (U.map e).IsSubsetCovering k l
        (ℱ.map (Finset.mapEmbedding e).toEmbedding) := hℱ.map e
    calc (U.map e).turanCoveringNumberOn k l
        ≤ (ℱ.map (Finset.mapEmbedding e).toEmbedding).card :=
          turanCoveringNumberOn_le_card hmap
      _ = ℱ.card := Finset.card_map _
      _ = U.turanCoveringNumberOn k l := hcard
  · by_cases hlt : U.card < l
    · rw [turanCoveringNumberOn_eq_zero_of_lt (by simpa using hlt)]
      exact Nat.zero_le _
    · have hlt' : l ≤ (U.map e).card := by simpa using not_lt.mp hlt
      rw [turanCoveringNumberOn_eq_zero_of_not_le hlt' (by simpa using h)]
      exact Nat.zero_le _

end CoveringNumber

section CoveringNumberNat

/-- The classical Turán covering number `turanCoveringNumber n k l` (denoted $M(n, k, l)$) is the
minimum size of a family of `k`-subsets of `Fin n` covering every `l`-subset of `Fin n`. -/
noncomputable def turanCoveringNumber (n k l : ℕ) : ℕ :=
  turanCoveringNumberOn (Finset.univ : Finset (Fin n)) k l

/-- Definitional unfolding of `Finset.turanCoveringNumber`. -/
theorem turanCoveringNumber_def (n k l : ℕ) :
    turanCoveringNumber n k l = turanCoveringNumberOn (Finset.univ : Finset (Fin n)) k l := by
  unfold turanCoveringNumber
  rfl

/-- Simplification of `turanCoveringNumberOn` on `Finset.univ : Finset (Fin n)`. -/
@[simp]
theorem turanCoveringNumberOn_univ (n k l : ℕ) :
    (Finset.univ : Finset (Fin n)).turanCoveringNumberOn k l = turanCoveringNumber n k l := by
  unfold turanCoveringNumber
  rfl

/-- Reduction of `turanCoveringNumberOn U k l` to `turanCoveringNumber U.card k l`. -/
theorem turanCoveringNumberOn_eq_turanCoveringNumber {α : Type*} (U : Finset α) (k l : ℕ) :
    U.turanCoveringNumberOn k l = turanCoveringNumber U.card k l := by
  let eU : Fin U.card ↪ α := ⟨fun i ↦ (U.equivFin.symm i).val, fun i j hij ↦ by
    exact U.equivFin.symm.injective (Subtype.ext hij)⟩
  have hUimg : (Finset.univ : Finset (Fin U.card)).map eU = U := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, eU]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (U.equivFin.symm i).property,
      fun hx ↦ ⟨U.equivFin ⟨x, hx⟩, congrArg Subtype.val (U.equivFin.symm_apply_apply ⟨x, hx⟩)⟩⟩
  conv_lhs => rw [← hUimg, turanCoveringNumberOn_map]
  rfl

/-- Two finite sets of equal cardinality have the same Turán covering number. -/
theorem turanCoveringNumberOn_eq_of_card_eq {α β : Type*} {U : Finset α} {V : Finset β}
    (hcard : U.card = V.card) (k l : ℕ) :
    U.turanCoveringNumberOn k l = V.turanCoveringNumberOn k l := by
  rw [turanCoveringNumberOn_eq_turanCoveringNumber, turanCoveringNumberOn_eq_turanCoveringNumber,
    hcard]

/-- Equivalent finite sets have the same Turán covering number. -/
theorem turanCoveringNumberOn_eq_of_equiv {α β : Type*} {U : Finset α} {V : Finset β}
    (e : U ≃ V) (k l : ℕ) :
    U.turanCoveringNumberOn k l = V.turanCoveringNumberOn k l :=
  turanCoveringNumberOn_eq_of_card_eq (by simpa using Fintype.card_congr e) k l

/-- Any `(k, l)`-subset covering of `Finset.univ : Finset (Fin n)` has cardinality at least
`turanCoveringNumber n k l`. -/
theorem turanCoveringNumber_le_card {n k l : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : (Finset.univ : Finset (Fin n)).IsSubsetCovering k l ℱ) :
    turanCoveringNumber n k l ≤ ℱ.card :=
  turanCoveringNumberOn_le_card hℱ

/-- Whenever `l ≤ k ≤ n`, there exists a `(k, l)`-subset covering of `Fin n` attaining
`turanCoveringNumber n k l`. -/
theorem exists_isSubsetCovering_fin_card_eq {n k l : ℕ} (hlk : l ≤ k) (hkn : k ≤ n) :
    ∃ ℱ : Finset (Finset (Fin n)),
      (Finset.univ : Finset (Fin n)).IsSubsetCovering k l ℱ ∧
        ℱ.card = turanCoveringNumber n k l :=
  exists_isSubsetCovering_card_eq Finset.univ hlk (by simpa using hkn)

/-- Upper bound `turanCoveringNumber n k l ≤ n.choose k`. -/
theorem turanCoveringNumber_le_choose (n k l : ℕ) :
    turanCoveringNumber n k l ≤ n.choose k := by
  simpa using turanCoveringNumberOn_le_choose (Finset.univ : Finset (Fin n)) k l

/-- Positivity of `turanCoveringNumber n k l` whenever `l ≤ k ≤ n`. -/
theorem turanCoveringNumber_pos {n k l : ℕ} (hlk : l ≤ k) (hkn : k ≤ n) :
    0 < turanCoveringNumber n k l :=
  turanCoveringNumberOn_pos hlk (by simpa using hkn)

/-- When `n < l`, `turanCoveringNumber n k l = 0`. -/
@[simp]
theorem turanCoveringNumber_eq_zero_of_lt {n k l : ℕ} (hlt : n < l) :
    turanCoveringNumber n k l = 0 :=
  turanCoveringNumberOn_eq_zero_of_lt (by simpa using hlt)

/-- Covering all `0`-subsets of `Fin n` when `k ≤ n` requires one `k`-subset. -/
@[simp]
theorem turanCoveringNumber_zero_right {n k : ℕ} (hkn : k ≤ n) :
    turanCoveringNumber n k 0 = 1 :=
  turanCoveringNumberOn_zero_right (by simpa using hkn)

end CoveringNumberNat

/-! ### Elementary Double-Counting Lower Bound -/

section LowerBound

/-- Double-counting lower bound on a finite set `U`:
`U.card.choose l ≤ U.turanCoveringNumberOn k l * k.choose l`. -/
theorem choose_le_turanCoveringNumberOn_mul_choose {α : Type*} (U : Finset α) {k l : ℕ}
    (hlk : l ≤ k) (hkU : k ≤ U.card) :
    U.card.choose l ≤ U.turanCoveringNumberOn k l * k.choose l := by
  classical
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isSubsetCovering_card_eq U hlk hkU
  have hsub : U.powersetCard l ⊆ ℱ.biUnion (fun S ↦ S.powersetCard l) := by
    intro L hL
    obtain ⟨S, hSℱ, hLS⟩ := hℱ.2 L hL
    exact Finset.mem_biUnion.mpr ⟨S, hSℱ,
      Finset.mem_powersetCard.mpr ⟨hLS, (Finset.mem_powersetCard.mp hL).2⟩⟩
  calc U.card.choose l = (U.powersetCard l).card := (Finset.card_powersetCard l U).symm
    _ ≤ (ℱ.biUnion (fun S ↦ S.powersetCard l)).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ ℱ, (S.powersetCard l).card := Finset.card_biUnion_le
    _ = ∑ _S ∈ ℱ, k.choose l := by
      refine Finset.sum_congr rfl fun S hSℱ ↦ ?_
      rw [Finset.card_powersetCard, (hℱ.1 S hSℱ).2]
    _ = ℱ.card * k.choose l := by rw [Finset.sum_const, smul_eq_mul]
    _ = U.turanCoveringNumberOn k l * k.choose l := by rw [hcard]

/-- Double-counting lower bound on `Fin n`:
`n.choose l ≤ turanCoveringNumber n k l * k.choose l`. -/
theorem choose_le_turanCoveringNumber_mul_choose {n k l : ℕ} (hlk : l ≤ k) (hkn : k ≤ n) :
    n.choose l ≤ turanCoveringNumber n k l * k.choose l := by
  simpa using choose_le_turanCoveringNumberOn_mul_choose (Finset.univ : Finset (Fin n)) hlk
    (by simpa using hkn)

/-- Real-valued double-counting lower bound:
`(n.choose l : ℝ) / (k.choose l : ℝ) ≤ (turanCoveringNumber n k l : ℝ)`. -/
theorem choose_div_le_turanCoveringNumber {n k l : ℕ} (hlk : l ≤ k) (hkn : k ≤ n) :
    (n.choose l : ℝ) / (k.choose l : ℝ) ≤ (turanCoveringNumber n k l : ℝ) := by
  have hpos : (0 : ℝ) < (k.choose l : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hlk)
  rw [div_le_iff₀ hpos]
  exact_mod_cast choose_le_turanCoveringNumber_mul_choose hlk hkn

/-- Real-valued double-counting lower bound on an arbitrary finite set `U`. -/
theorem choose_div_le_turanCoveringNumberOn {α : Type*} (U : Finset α) {k l : ℕ}
    (hlk : l ≤ k) (hkU : k ≤ U.card) :
    (U.card.choose l : ℝ) / (k.choose l : ℝ) ≤ (U.turanCoveringNumberOn k l : ℝ) := by
  rw [turanCoveringNumberOn_eq_turanCoveringNumber]
  exact choose_div_le_turanCoveringNumber hlk hkU

end LowerBound

/-! ### Erdős–Spencer Probabilistic Upper Bound -/

section ErdosSpencer

private lemma two_le_choose_of_lt {k l : ℕ} (hl : 1 ≤ l) (hlk : l < k) : 2 ≤ k.choose l := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [Nat.choose_succ_succ]
  have h1 : 1 ≤ k'.choose l' := Nat.choose_pos (by omega)
  have h2 : 1 ≤ k'.choose l'.succ := Nat.choose_pos (by omega)
  omega

private lemma card_filter_powersetCard_superset {n k l : ℕ} (hlk : l ≤ k)
    {L : Finset (Fin n)} (hL : L ∈ (Finset.univ : Finset (Fin n)).powersetCard l) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ L ⊆ S)).card =
      (n - l).choose (k - l) := by
  obtain ⟨_, hLc⟩ := Finset.mem_powersetCard.mp hL
  have hbij :
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ L ⊆ S)).card =
        ((Finset.univ \ L).powersetCard (k - l)).card := by
    refine Finset.card_bij (fun S _ ↦ S \ L) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hS.1.1 Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hS.2, hS.1.2, hLc]
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hdisj : Disjoint T L := disjoint_sdiff_self_left.mono_left hT.1
      refine ⟨T ∪ L, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hT.2, hLc]; omega⟩,
        Finset.subset_union_right⟩, ?_⟩
      rw [Finset.union_sdiff_right, hdisj.sdiff_eq_left]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ L),
    Finset.card_fin, hLc]

private lemma card_filter_powersetCard_not_superset {n k l : ℕ} (hlk : l ≤ k)
    {L : Finset (Fin n)} (hL : L ∈ (Finset.univ : Finset (Fin n)).powersetCard l) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S ↦ ¬ L ⊆ S)).card =
      n.choose k - (n - l).choose (k - l) := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n)).powersetCard k) (p := fun S ↦ L ⊆ S)
  rw [card_filter_powersetCard_superset hlk hL, Finset.card_powersetCard, Finset.card_fin] at hsum
  omega

private lemma exists_covering_with_uncovered_bound {n k l : ℕ} (hlk : l ≤ k) (hkn : k ≤ n)
    (x : ℕ) :
    ∃ (u : ℕ), turanCoveringNumber n k l ≤ x + u ∧
      n.choose k ^ x * u ≤ n.choose l * (n.choose k - (n - l).choose (k - l)) ^ x := by
  classical
  let ℬ : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let ℒ : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard l
  let F := Fin x → {S : Finset (Fin n) // S ∈ ℬ}
  let uncovered : F → Finset (Finset (Fin n)) :=
    fun f ↦ ℒ.filter (fun L ↦ ∀ i : Fin x, ¬ L ⊆ (f i).val)
  have hfiber : ∀ L ∈ ℒ,
      ((Finset.univ : Finset F).filter (fun f ↦ ∀ i : Fin x, ¬ L ⊆ (f i).val)).card =
        (n.choose k - (n - l).choose (k - l)) ^ x := by
    intro L hL
    let eL : {f : F // ∀ i : Fin x, ¬ L ⊆ (f i).val} ≃
        (Fin x → {S : {S : Finset (Fin n) // S ∈ ℬ} // ¬ L ⊆ S.val}) :=
      { toFun := fun f i ↦ ⟨f.val i, f.property i⟩
        invFun := fun g ↦ ⟨fun i ↦ (g i).val, fun i ↦ (g i).property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eS : {S : {S : Finset (Fin n) // S ∈ ℬ} // ¬ L ⊆ S.val} ≃
        {S : Finset (Fin n) // S ∈ ℬ.filter (fun S ↦ ¬ L ⊆ S)} :=
      { toFun := fun S ↦ ⟨S.val.val, Finset.mem_filter.mpr ⟨S.val.property, S.property⟩⟩
        invFun := fun S ↦ ⟨⟨S.val, (Finset.mem_filter.mp S.property).1⟩,
          (Finset.mem_filter.mp S.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr eL, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_congr eS, Fintype.card_coe, card_filter_powersetCard_not_superset hlk hL]
  have hsum_uncov : ∑ f : F, (uncovered f).card =
      n.choose l * (n.choose k - (n - l).choose (k - l)) ^ x := by
    calc ∑ f : F, (uncovered f).card
        = ∑ f : F, ∑ L ∈ ℒ, if (∀ i : Fin x, ¬ L ⊆ (f i).val) then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ L ∈ ℒ, ∑ f : F, if (∀ i : Fin x, ¬ L ⊆ (f i).val) then 1 else 0 := Finset.sum_comm
      _ = ∑ L ∈ ℒ, ((Finset.univ : Finset F).filter
            (fun f ↦ ∀ i : Fin x, ¬ L ⊆ (f i).val)).card :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
      _ = ∑ _L ∈ ℒ, (n.choose k - (n - l).choose (k - l)) ^ x :=
          Finset.sum_congr rfl fun L hL ↦ hfiber L hL
      _ = n.choose l * (n.choose k - (n - l).choose (k - l)) ^ x := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_fin]
  have : Nonempty F := by
    obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa using hkn)
    exact ⟨fun _ ↦ ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩⟩⟩
  have hFcard : Fintype.card F = n.choose k ^ x := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_fin]
  have hex : ∃ f : F,
      n.choose k ^ x * (uncovered f).card ≤
        n.choose l * (n.choose k - (n - l).choose (k - l)) ^ x := by
    by_contra! hlt
    have hsum_lt :
        ∑ _f : F, n.choose l * (n.choose k - (n - l).choose (k - l)) ^ x <
          ∑ f : F, n.choose k ^ x * (uncovered f).card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ ↦ hlt f
    rw [Finset.sum_const, Finset.card_univ, hFcard, smul_eq_mul, ← Finset.mul_sum,
      hsum_uncov] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨f, hf⟩ := hex
  have hsup_ne : ∀ L ∈ ℒ, (ℬ.filter (fun S ↦ L ⊆ S)).Nonempty := fun L hL ↦ by
    rw [← Finset.card_pos, card_filter_powersetCard_superset hlk hL]
    exact Nat.choose_pos (Nat.sub_le_sub_right hkn l)
  let pick : Finset (Fin n) → Finset (Fin n) := fun L ↦
    if hL : L ∈ ℒ then (hsup_ne L hL).choose else ∅
  have hpick_mem : ∀ L ∈ ℒ, pick L ∈ ℬ ∧ L ⊆ pick L := fun L hL ↦ by
    simpa [pick, hL] using Finset.mem_filter.mp (hsup_ne L hL).choose_spec
  let ℱ : Finset (Finset (Fin n)) :=
    (Finset.univ.image (fun i : Fin x ↦ (f i).val)) ∪ (uncovered f).image pick
  have hℱ : (Finset.univ : Finset (Fin n)).IsSubsetCovering k l ℱ := by
    refine ⟨fun S hS ↦ ?_, fun L hL ↦ ?_⟩
    · rcases Finset.mem_union.mp hS with hS₀ | hS₁
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS₀
        exact Finset.mem_powersetCard.mp (f i).property
      · obtain ⟨L, hLu, rfl⟩ := Finset.mem_image.mp hS₁
        exact Finset.mem_powersetCard.mp (hpick_mem L (Finset.mem_filter.mp hLu).1).1
    · by_cases hcov : ∃ i : Fin x, L ⊆ (f i).val
      · obtain ⟨i, hi⟩ := hcov
        exact ⟨(f i).val, Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), hi⟩
      · push Not at hcov
        exact ⟨pick L, Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨L, Finset.mem_filter.mpr ⟨hL, hcov⟩, rfl⟩),
          (hpick_mem L hL).2⟩
  have hℱ_card : ℱ.card ≤ x + (uncovered f).card := by
    calc ℱ.card ≤ (Finset.univ.image (fun i : Fin x ↦ (f i).val)).card +
          ((uncovered f).image pick).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin x)).card + (uncovered f).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = x + (uncovered f).card := by simp
  exact ⟨(uncovered f).card, (turanCoveringNumber_le_card hℱ).trans hℱ_card, hf⟩

/-- Erdős–Spencer upper bound for the Turán covering number on `Fin n`: for `1 ≤ l < k ≤ n`,
`turanCoveringNumber n k l ≤ (1 + 2 / log 2) * (n.choose l / k.choose l) * log (k.choose l)`. -/
theorem turanCoveringNumber_le_erdos_spencer {n k l : ℕ} (hl : 1 ≤ l) (hlk : l < k)
    (hkn : k ≤ n) :
    (turanCoveringNumber n k l : ℝ) ≤
      (1 + 2 / Real.log 2) * ((n.choose l : ℝ) / (k.choose l : ℝ)) * Real.log (k.choose l) := by
  have h2K : 2 ≤ k.choose l := two_le_choose_of_lt hl hlk
  have hKM : k.choose l ≤ n.choose l := Nat.choose_le_choose l hkn
  have hNpos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hKpos : (0 : ℝ) < (k.choose l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (n.choose l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2le : Real.log 2 ≤ Real.log (k.choose l) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast h2K)
  have hLpos : 0 < Real.log (k.choose l) := lt_of_lt_of_le hL2pos hL2le
  let r : ℝ := (n.choose l : ℝ) / (k.choose l : ℝ)
  have hr1 : 1 ≤ r := (one_le_div hKpos).mpr (by exact_mod_cast hKM)
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  let x : ℕ := Nat.ceil (r * Real.log (k.choose l))
  obtain ⟨u, hcov, hu⟩ := exists_covering_with_uncovered_bound hlk.le hkn x
  have hA_mul : (n.choose k : ℝ) * (k.choose l : ℝ) =
      (n.choose l : ℝ) * ((n - l).choose (k - l) : ℝ) := by
    exact_mod_cast Nat.choose_mul hlk.le
  have hAleN : (n - l).choose (k - l) ≤ n.choose k := by
    have hmul : (n - l).choose (k - l) * n.choose l = n.choose k * k.choose l := by
      simpa [mul_comm] using (Nat.choose_mul (n := n) hlk.le).symm
    have hle1 : (n - l).choose (k - l) * k.choose l ≤ (n - l).choose (k - l) * n.choose l :=
      Nat.mul_le_mul_left _ hKM
    rw [hmul] at hle1
    exact Nat.le_of_mul_le_mul_right hle1 (by omega)
  have hp_eq : ((n - l).choose (k - l) : ℝ) / (n.choose k : ℝ) = r⁻¹ := by
    rw [inv_div]
    rw [div_eq_div_iff hNpos.ne' hMpos.ne']
    linarith [hA_mul]
  have hu_real : (u : ℝ) ≤ (n.choose l : ℝ) * (1 - r⁻¹) ^ x := by
    have hu' : (n.choose k : ℝ) ^ x * (u : ℝ) ≤
        (n.choose l : ℝ) * ((n.choose k : ℝ) - ((n - l).choose (k - l) : ℝ)) ^ x := by
      have hcast : ((n.choose k ^ x * u : ℕ) : ℝ) ≤
          ((n.choose l * (n.choose k - (n - l).choose (k - l)) ^ x : ℕ) : ℝ) := by
        exact_mod_cast hu
      push_cast [Nat.cast_sub hAleN] at hcast
      exact hcast
    have hNxpos : 0 < (n.choose k : ℝ) ^ x := pow_pos hNpos x
    calc (u : ℝ) ≤ ((n.choose l : ℝ) *
          ((n.choose k : ℝ) - ((n - l).choose (k - l) : ℝ)) ^ x) / (n.choose k : ℝ) ^ x :=
          (le_div_iff₀' hNxpos).mpr hu'
      _ = (n.choose l : ℝ) *
          (((n.choose k : ℝ) - ((n - l).choose (k - l) : ℝ)) / (n.choose k : ℝ)) ^ x := by
          rw [mul_div_assoc, div_pow]
      _ = (n.choose l : ℝ) * (1 - r⁻¹) ^ x := by
          rw [sub_div, div_self hNpos.ne', hp_eq]
  have h1sub_nonneg : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr1)
  have hexp_bound : (1 - r⁻¹) ^ x ≤ Real.exp (-((x : ℝ) * r⁻¹)) := by
    calc (1 - r⁻¹) ^ x ≤ (Real.exp (-r⁻¹)) ^ x :=
          pow_le_pow_left₀ h1sub_nonneg (Real.one_sub_le_exp_neg r⁻¹) x
      _ = (Real.exp (-r⁻¹)) ^ (x : ℝ) := (Real.rpow_natCast _ x).symm
      _ = Real.exp (-r⁻¹ * (x : ℝ)) := (Real.exp_mul (-r⁻¹) (x : ℝ)).symm
      _ = Real.exp (-((x : ℝ) * r⁻¹)) := by ring_nf
  have hx_ge : Real.log (k.choose l) ≤ (x : ℝ) * r⁻¹ := by
    have hle : r * Real.log (k.choose l) ≤ (x : ℝ) := Nat.le_ceil _
    calc Real.log (k.choose l) = (r * Real.log (k.choose l)) * r⁻¹ := by
          field_simp [hrpos.ne']
      _ ≤ (x : ℝ) * r⁻¹ := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hrpos.le)
  have hu_le_r : (u : ℝ) ≤ r := by
    calc (u : ℝ) ≤ (n.choose l : ℝ) * (1 - r⁻¹) ^ x := hu_real
      _ ≤ (n.choose l : ℝ) * Real.exp (-((x : ℝ) * r⁻¹)) :=
          mul_le_mul_of_nonneg_left hexp_bound hMpos.le
      _ ≤ (n.choose l : ℝ) * Real.exp (-Real.log (k.choose l)) := by
          refine mul_le_mul_of_nonneg_left ?_ hMpos.le
          exact Real.exp_le_exp.mpr (neg_le_neg hx_ge)
      _ = r := by
          rw [Real.exp_neg, Real.exp_log hKpos, ← div_eq_mul_inv]
  have hx_lt : (x : ℝ) < r * Real.log (k.choose l) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hrpos.le hLpos.le)
  have h1r : 1 + r ≤ 2 / Real.log 2 * r * Real.log (k.choose l) := by
    have hmul1 : 1 * Real.log 2 ≤ r * Real.log (k.choose l) :=
      mul_le_mul hr1 hL2le hL2pos.le hrpos.le
    have hmul2 : r * Real.log 2 ≤ r * Real.log (k.choose l) :=
      mul_le_mul_of_nonneg_left hL2le hrpos.le
    have hadd : (1 + r) * Real.log 2 ≤ 2 * (r * Real.log (k.choose l)) := by linarith
    calc 1 + r ≤ (2 * (r * Real.log (k.choose l))) / Real.log 2 :=
          (le_div_iff₀ hL2pos).mpr hadd
      _ = 2 / Real.log 2 * r * Real.log (k.choose l) := by ring
  have hcov_real : (turanCoveringNumber n k l : ℝ) ≤ (x : ℝ) + (u : ℝ) := by
    exact_mod_cast hcov
  calc (turanCoveringNumber n k l : ℝ) ≤ (x : ℝ) + (u : ℝ) := hcov_real
    _ ≤ (r * Real.log (k.choose l) + 1) + r := add_le_add hx_lt.le hu_le_r
    _ = r * Real.log (k.choose l) + (1 + r) := by ring
    _ ≤ r * Real.log (k.choose l) + 2 / Real.log 2 * r * Real.log (k.choose l) :=
        add_le_add_right h1r _
    _ = (1 + 2 / Real.log 2) * r * Real.log (k.choose l) := by ring

/-- Erdős–Spencer upper bound for the Turán covering number on an arbitrary finite set `U`. -/
theorem turanCoveringNumberOn_le_erdos_spencer {α : Type*} {U : Finset α} {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l < k) (hkU : k ≤ U.card) :
    (U.turanCoveringNumberOn k l : ℝ) ≤
      (1 + 2 / Real.log 2) * ((U.card.choose l : ℝ) / (k.choose l : ℝ)) *
        Real.log (k.choose l) := by
  rw [turanCoveringNumberOn_eq_turanCoveringNumber]
  exact turanCoveringNumber_le_erdos_spencer hl hlk hkU

end ErdosSpencer

/-! ### Exact Boundary and Sharpness Evaluations -/

section ExactCases

/-- Exact evaluation `U.turanCoveringNumberOn k k = U.card.choose k` when `k ≤ U.card`. -/
@[simp]
theorem turanCoveringNumberOn_self {α : Type*} (U : Finset α) {k : ℕ} (hkU : k ≤ U.card) :
    U.turanCoveringNumberOn k k = U.card.choose k := by
  refine le_antisymm (turanCoveringNumberOn_le_choose U k k) ?_
  simpa using choose_le_turanCoveringNumberOn_mul_choose U le_rfl hkU

/-- Exact evaluation `turanCoveringNumber n k k = n.choose k` when `k ≤ n`. -/
@[simp]
theorem turanCoveringNumber_self {n k : ℕ} (hkn : k ≤ n) :
    turanCoveringNumber n k k = n.choose k := by
  simpa using turanCoveringNumberOn_self (Finset.univ : Finset (Fin n)) (by simpa using hkn)

/-- Exact evaluation `U.turanCoveringNumberOn U.card l = 1` when `l ≤ U.card`. -/
@[simp]
theorem turanCoveringNumberOn_card {α : Type*} (U : Finset α) {l : ℕ} (hlU : l ≤ U.card) :
    U.turanCoveringNumberOn U.card l = 1 := by
  refine le_antisymm ?_ (turanCoveringNumberOn_pos hlU le_rfl)
  have hcov : U.IsSubsetCovering U.card l {U} := by
    refine ⟨fun S hS ↦ ?_, fun L hL ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hS]
      exact ⟨Subset.rfl, rfl⟩
    · exact ⟨U, Finset.mem_singleton_self U, (Finset.mem_powersetCard.mp hL).1⟩
  simpa using turanCoveringNumberOn_le_card hcov

/-- Exact evaluation `turanCoveringNumber n n l = 1` when `l ≤ n`. -/
@[simp]
theorem turanCoveringNumber_univ {n l : ℕ} (hln : l ≤ n) :
    turanCoveringNumber n n l = 1 := by
  simpa using turanCoveringNumberOn_card (Finset.univ : Finset (Fin n)) (by simpa using hln)

/-- Concrete sharpness example `turanCoveringNumber 4 3 2 = 3`: three `3`-subsets cover all
six `2`-subsets of `Fin 4`, whereas any two `3`-subsets share at least two elements and hence
cover at most five `2`-subsets. -/
theorem turanCoveringNumber_four_three_two : turanCoveringNumber 4 3 2 = 3 := by
  refine le_antisymm ?_ ?_
  · let ℱ : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}
    have hℱ1 : ∀ S ∈ ℱ, S ⊆ (Finset.univ : Finset (Fin 4)) ∧ S.card = 3 := by decide
    have hℱ2 : ∀ L ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∃ S ∈ ℱ, L ⊆ S := by decide
    have hℱ : (Finset.univ : Finset (Fin 4)).IsSubsetCovering 3 2 ℱ := ⟨hℱ1, hℱ2⟩
    exact (turanCoveringNumber_le_card hℱ).trans (by decide)
  · obtain ⟨ℱ, hℱ, hcard⟩ := exists_isSubsetCovering_fin_card_eq (n := 4) (k := 3) (l := 2)
      (by omega) (by omega)
    rw [← hcard]
    by_contra! hle
    have hsub : (Finset.univ : Finset (Fin 4)).powersetCard 2 ⊆
        ℱ.biUnion (fun S ↦ S.powersetCard 2) := by
      intro L hL
      obtain ⟨S, hSℱ, hLS⟩ := hℱ.2 L hL
      exact Finset.mem_biUnion.mpr ⟨S, hSℱ,
        Finset.mem_powersetCard.mpr ⟨hLS, (Finset.mem_powersetCard.mp hL).2⟩⟩
    have h6 : 6 ≤ (ℱ.biUnion (fun S ↦ S.powersetCard 2)).card := by
      have hcardL : ((Finset.univ : Finset (Fin 4)).powersetCard 2).card = 6 := by decide
      rw [← hcardL]
      exact Finset.card_le_card hsub
    have hle1 : ℱ.card ≤ 1 ∨ ℱ.card = 2 := by omega
    rcases hle1 with h1 | h2
    · have hbi : (ℱ.biUnion (fun S ↦ S.powersetCard 2)).card ≤ 3 := by
        calc (ℱ.biUnion (fun S ↦ S.powersetCard 2)).card
            ≤ ∑ S ∈ ℱ, (S.powersetCard 2).card := Finset.card_biUnion_le
          _ = ∑ _S ∈ ℱ, 3 := Finset.sum_congr rfl fun S hS ↦ by
              rw [Finset.card_powersetCard, (hℱ.1 S hS).2]
              decide
          _ = ℱ.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 1 * 3 := Nat.mul_le_mul_right 3 h1
          _ = 3 := by norm_num
      omega
    · obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp h2
      have hAc : A.card = 3 := (hℱ.1 A (by simp)).2
      have hBc : B.card = 3 := (hℱ.1 B (by simp)).2
      have hABu : (A ∪ B).card ≤ 4 := by
        simpa using Finset.card_le_card (Finset.subset_univ (A ∪ B))
      have hinter : 2 ≤ (A ∩ B).card := by
        have hiu := Finset.card_inter_add_card_union A B
        omega
      obtain ⟨L, hLAB, hLc⟩ := Finset.exists_subset_card_eq hinter
      have hLA : L ∈ A.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hLAB.trans Finset.inter_subset_left, hLc⟩
      have hLB : L ∈ B.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hLAB.trans Finset.inter_subset_right, hLc⟩
      have hinter2 : 1 ≤ ((A.powersetCard 2) ∩ (B.powersetCard 2)).card :=
        Finset.card_pos.mpr ⟨L, Finset.mem_inter.mpr ⟨hLA, hLB⟩⟩
      have hiu2 := Finset.card_union_add_card_inter (A.powersetCard 2) (B.powersetCard 2)
      have hAc2 : (A.powersetCard 2).card = 3 := by
        rw [Finset.card_powersetCard, hAc]
        decide
      have hBc2 : (B.powersetCard 2).card = 3 := by
        rw [Finset.card_powersetCard, hBc]
        decide
      have hbi_eq : ({A, B} : Finset (Finset (Fin 4))).biUnion (fun S ↦ S.powersetCard 2) =
          A.powersetCard 2 ∪ B.powersetCard 2 := by
        simp [Finset.biUnion_insert]
      rw [hbi_eq] at h6
      omega

end ExactCases

end Finset
