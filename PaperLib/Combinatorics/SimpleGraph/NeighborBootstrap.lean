module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Neighbor Bootstrap Percolation on Simple Graphs

This module develops $r$-neighbor bootstrap percolation on finite simple graphs `G : SimpleGraph V`,
including the one-step activation operator `SimpleGraph.neighborBootstrapStepSet`, iterated
active sets `SimpleGraph.neighborBootstrapIter`, stabilization at step `Nat.card V`, chain
induction percolation criteria, isomorphism invariance, and the $r$-neighbor bootstrap
percolation number $m(G, r) = \text{SimpleGraph.neighborBootstrapNumber } G\ r$.

## Main declarations

- `SimpleGraph.neighborBootstrapStepSet`, `SimpleGraph.neighborBootstrapStepSet_def`,
  `SimpleGraph.mem_neighborBootstrapStepSet`, `SimpleGraph.subset_neighborBootstrapStepSet`,
  `SimpleGraph.neighborBootstrapStepSet_mono`.
- `SimpleGraph.neighborBootstrapIter`, `SimpleGraph.neighborBootstrapIter_zero`,
  `SimpleGraph.neighborBootstrapIter_succ`, `SimpleGraph.neighborBootstrapIter_mono`,
  `SimpleGraph.neighborBootstrapIter_mono_step`, `SimpleGraph.subset_neighborBootstrapIter`,
  `SimpleGraph.neighborBootstrapIter_eq_univ_of_le`,
  `SimpleGraph.neighborBootstrapStepSet_neighborBootstrapIter_card`.
- `SimpleGraph.IsNeighborPercolatingSet`, `SimpleGraph.isNeighborPercolatingSet_def`,
  `SimpleGraph.isNeighborPercolatingSet_iff`, `SimpleGraph.isNeighborPercolatingSet_univ`,
  `SimpleGraph.IsNeighborPercolatingSet.mono`, `SimpleGraph.subset_neighborBootstrapIter_of_chain`,
  `SimpleGraph.IsNeighborPercolatingSet.of_chain`, `SimpleGraph.isNeighborPercolatingSet_zero`.
- `SimpleGraph.Iso.image_neighborBootstrapStepSet`, `SimpleGraph.Iso.image_neighborBootstrapIter`,
  `SimpleGraph.Iso.isNeighborPercolatingSet_iff`.
- `SimpleGraph.neighborBootstrapNumber`, `SimpleGraph.neighborBootstrapNumber_def`,
  `SimpleGraph.exists_isNeighborPercolatingSet_ncard_eq`,
  `SimpleGraph.neighborBootstrapNumber_le_ncard`, `SimpleGraph.le_neighborBootstrapNumber_iff`,
  `SimpleGraph.neighborBootstrapNumber_le_iff`, `SimpleGraph.neighborBootstrapNumber_zero`,
  `SimpleGraph.neighborBootstrapNumber_le_card`, `SimpleGraph.Iso.neighborBootstrapNumber_eq`.
- `SimpleGraph.neighborBootstrapNumber_top_fin_four_two_le`: upper bound $m(K_4, 2) \le 2$.

## References

* Meysam Miralaei, Ali Mohammadian, Behruz Tayfeh-Rezaie, *Bootstrap percolation on the Hamming
  graphs*, arXiv:2403.05927 (2024) (source licensed under CC0 1.0).
-/

public section

namespace SimpleGraph

section NeighborBootstrap

variable {V W : Type*}

/-- One step of the $r$-neighbor bootstrap percolation process on `G`, adding every vertex with
at least `r` neighbors in `S` (measured via `Set.ncard`, intended for finite vertex types). -/
noncomputable def neighborBootstrapStepSet (G : SimpleGraph V) (r : ℕ) (S : Set V) : Set V :=
  S ∪ {v : V | r ≤ (G.neighborSet v ∩ S).ncard}

/-- Definitional expansion of `SimpleGraph.neighborBootstrapStepSet`. -/
theorem neighborBootstrapStepSet_def (G : SimpleGraph V) (r : ℕ) (S : Set V) :
    G.neighborBootstrapStepSet r S = S ∪ {v : V | r ≤ (G.neighborSet v ∩ S).ncard} := by
  rfl

/-- Membership characterization of `SimpleGraph.neighborBootstrapStepSet`. -/
@[simp, grind =]
theorem mem_neighborBootstrapStepSet {G : SimpleGraph V} {r : ℕ} {S : Set V} {v : V} :
    v ∈ G.neighborBootstrapStepSet r S ↔ v ∈ S ∨ r ≤ (G.neighborSet v ∩ S).ncard := by
  exact Iff.rfl

/-- Every set is contained in its one-step $r$-neighbor bootstrap update. -/
theorem subset_neighborBootstrapStepSet (G : SimpleGraph V) (r : ℕ) (S : Set V) :
    S ⊆ G.neighborBootstrapStepSet r S := by
  rw [neighborBootstrapStepSet_def]
  exact Set.subset_union_left

/-- Monotonicity of `SimpleGraph.neighborBootstrapStepSet` with respect to set inclusion on finite
vertex types. -/
theorem neighborBootstrapStepSet_mono [Finite V] {G : SimpleGraph V} {r : ℕ} {S₁ S₂ : Set V}
    (h : S₁ ⊆ S₂) : G.neighborBootstrapStepSet r S₁ ⊆ G.neighborBootstrapStepSet r S₂ := by
  intro v hv
  rw [mem_neighborBootstrapStepSet] at hv ⊢
  rcases hv with hv | hv
  · exact Or.inl (h hv)
  · exact Or.inr (hv.trans (Set.ncard_le_ncard (Set.inter_subset_inter_right _ h) (Set.toFinite _)))

/-- Iterated $r$-neighbor bootstrap percolation set after `t` steps starting from `S`. -/
noncomputable def neighborBootstrapIter (G : SimpleGraph V) (r : ℕ) (S : Set V) : ℕ → Set V
  | 0 => S
  | t + 1 => G.neighborBootstrapStepSet r (neighborBootstrapIter G r S t)

/-- Zero-step evaluation of `SimpleGraph.neighborBootstrapIter`. -/
@[simp, grind =]
theorem neighborBootstrapIter_zero (G : SimpleGraph V) (r : ℕ) (S : Set V) :
    G.neighborBootstrapIter r S 0 = S := by
  rfl

/-- Successor-step evaluation of `SimpleGraph.neighborBootstrapIter`. -/
@[simp, grind =]
theorem neighborBootstrapIter_succ (G : SimpleGraph V) (r : ℕ) (S : Set V) (t : ℕ) :
    G.neighborBootstrapIter r S (t + 1) =
      G.neighborBootstrapStepSet r (G.neighborBootstrapIter r S t) := by
  rfl

/-- Monotonicity of `SimpleGraph.neighborBootstrapIter` in the initial set on finite graphs. -/
theorem neighborBootstrapIter_mono [Finite V] {G : SimpleGraph V} {r : ℕ} {S₁ S₂ : Set V}
    (h : S₁ ⊆ S₂) (t : ℕ) :
    G.neighborBootstrapIter r S₁ t ⊆ G.neighborBootstrapIter r S₂ t := by
  induction t with
  | zero => exact h
  | succ t ih => exact neighborBootstrapStepSet_mono ih

/-- Monotonicity of `SimpleGraph.neighborBootstrapIter` in the step index. -/
theorem neighborBootstrapIter_mono_step (G : SimpleGraph V) (r : ℕ) (S : Set V) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) :
    G.neighborBootstrapIter r S t₁ ⊆ G.neighborBootstrapIter r S t₂ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (subset_neighborBootstrapStepSet _ _ _)

/-- The initial set is contained in `G.neighborBootstrapIter r S t` for every `t`. -/
theorem subset_neighborBootstrapIter (G : SimpleGraph V) (r : ℕ) (S : Set V) (t : ℕ) :
    S ⊆ G.neighborBootstrapIter r S t :=
  neighborBootstrapIter_mono_step G r S (Nat.zero_le t)

/-- If `G.neighborBootstrapIter r S t₀ = Set.univ`, the equality persists for all `t ≥ t₀`. -/
theorem neighborBootstrapIter_eq_univ_of_le {G : SimpleGraph V} {r : ℕ} {S : Set V} {t₀ t : ℕ}
    (ht : G.neighborBootstrapIter r S t₀ = Set.univ) (hle : t₀ ≤ t) :
    G.neighborBootstrapIter r S t = Set.univ :=
  Set.eq_univ_of_univ_subset (ht ▸ neighborBootstrapIter_mono_step G r S hle)

/-- On any finite graph, $r$-neighbor bootstrap percolation stabilizes by step `Nat.card V`. -/
theorem neighborBootstrapStepSet_neighborBootstrapIter_card [Finite V] (G : SimpleGraph V)
    (r : ℕ) (S : Set V) :
    G.neighborBootstrapStepSet r (G.neighborBootstrapIter r S (Nat.card V)) =
      G.neighborBootstrapIter r S (Nat.card V) := by
  by_contra hne
  have hstrict : ∀ t ≤ Nat.card V,
      G.neighborBootstrapIter r S t ≠ G.neighborBootstrapIter r S (t + 1) := by
    intro t ht heq
    have hconst : ∀ k, G.neighborBootstrapIter r S (t + k) = G.neighborBootstrapIter r S t := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.add_succ, neighborBootstrapIter_succ, ih]
        exact heq.symm
    have hfin : G.neighborBootstrapIter r S (t + (Nat.card V - t)) =
        G.neighborBootstrapIter r S t := hconst _
    rw [Nat.add_sub_of_le ht] at hfin
    apply hne
    change G.neighborBootstrapIter r S (Nat.card V + 1) = G.neighborBootstrapIter r S (Nat.card V)
    have h1 := hconst (Nat.card V + 1 - t)
    rw [Nat.add_sub_of_le (ht.trans (Nat.le_succ _))] at h1
    exact h1.trans hfin.symm
  have hgrow : ∀ t ≤ Nat.card V + 1, t ≤ (G.neighborBootstrapIter r S t).ncard := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      have hssub : G.neighborBootstrapIter r S t ⊂ G.neighborBootstrapIter r S (t + 1) :=
        ssubset_iff_subset_ne.mpr
          ⟨subset_neighborBootstrapStepSet _ _ _, hstrict t (Nat.le_of_succ_le_succ ht)⟩
      have hlt : (G.neighborBootstrapIter r S t).ncard <
          (G.neighborBootstrapIter r S (t + 1)).ncard :=
        Set.ncard_lt_ncard hssub (Set.toFinite _)
      exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le ht)).trans_lt hlt)
  have hbig := hgrow (Nat.card V + 1) le_rfl
  have hle_univ : (G.neighborBootstrapIter r S (Nat.card V + 1)).ncard ≤ Nat.card V := by
    simpa [Set.ncard_univ] using
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite (Set.univ : Set V))
  omega

/-- A set `S : Set V` is *$r$-neighbor percolating* on `G` if `G.neighborBootstrapIter r S t`
reaches `Set.univ` at some step `t`. -/
def IsNeighborPercolatingSet (G : SimpleGraph V) (r : ℕ) (S : Set V) : Prop :=
  ∃ t : ℕ, G.neighborBootstrapIter r S t = Set.univ

/-- Definitional expansion of `SimpleGraph.IsNeighborPercolatingSet`. -/
theorem isNeighborPercolatingSet_def (G : SimpleGraph V) (r : ℕ) (S : Set V) :
    IsNeighborPercolatingSet G r S = ∃ t : ℕ, G.neighborBootstrapIter r S t = Set.univ := by
  rfl

/-- Characterization of `SimpleGraph.IsNeighborPercolatingSet`. -/
theorem isNeighborPercolatingSet_iff {G : SimpleGraph V} {r : ℕ} {S : Set V} :
    IsNeighborPercolatingSet G r S ↔ ∃ t : ℕ, G.neighborBootstrapIter r S t = Set.univ :=
  Iff.rfl

/-- `Set.univ` is always $r$-neighbor percolating. -/
theorem isNeighborPercolatingSet_univ (G : SimpleGraph V) (r : ℕ) :
    G.IsNeighborPercolatingSet r Set.univ := by
  rw [isNeighborPercolatingSet_iff]
  exact ⟨0, rfl⟩

/-- Any superset of an $r$-neighbor percolating set is $r$-neighbor percolating on a finite
vertex type. -/
theorem IsNeighborPercolatingSet.mono [Finite V] {G : SimpleGraph V} {r : ℕ} {S₁ S₂ : Set V}
    (h₁ : G.IsNeighborPercolatingSet r S₁) (hsub : S₁ ⊆ S₂) : G.IsNeighborPercolatingSet r S₂ := by
  rw [isNeighborPercolatingSet_iff] at h₁ ⊢
  obtain ⟨t, ht⟩ := h₁
  exact ⟨t, Set.eq_univ_of_univ_subset (ht ▸ neighborBootstrapIter_mono hsub t)⟩

/-- Induction criterion for $r$-neighbor percolation along a chain `C : ℕ → Set V`: if
`C 0 ⊆ S` and every element of `C (j + 1)` either lies in `C j` or has at least `r` neighbors
in `C j`, then `C j ⊆ G.neighborBootstrapIter r S j` for all `j`. -/
theorem subset_neighborBootstrapIter_of_chain [Finite V] {G : SimpleGraph V} {r : ℕ} {S : Set V}
    (C : ℕ → Set V) (h0 : C 0 ⊆ S)
    (hstep : ∀ j v, v ∈ C (j + 1) → v ∈ C j ∨ r ≤ (G.neighborSet v ∩ C j).ncard) :
    ∀ j, C j ⊆ G.neighborBootstrapIter r S j := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    intro v hv
    rw [neighborBootstrapIter_succ, mem_neighborBootstrapStepSet]
    rcases hstep j v hv with hmem | hdeg
    · exact Or.inl (ih hmem)
    · exact Or.inr (hdeg.trans (Set.ncard_le_ncard (Set.inter_subset_inter_right _ ih)
        (Set.toFinite _)))

/-- Chain criterion for $r$-neighbor percolation: if `C 0 ⊆ S`, `C k = Set.univ`, and every
element of `C (j + 1)` either lies in `C j` or has `≥ r` neighbors in `C j`, then `S` is
$r$-neighbor percolating. -/
theorem IsNeighborPercolatingSet.of_chain [Finite V] {G : SimpleGraph V} {r : ℕ} {S : Set V}
    (C : ℕ → Set V) (k : ℕ) (h0 : C 0 ⊆ S) (hk : C k = Set.univ)
    (hstep : ∀ j < k, ∀ v, v ∈ C (j + 1) → v ∈ C j ∨ r ≤ (G.neighborSet v ∩ C j).ncard) :
    G.IsNeighborPercolatingSet r S := by
  let C' : ℕ → Set V := fun j ↦ if j ≤ k then C j else C k
  have hC'0 : C' 0 ⊆ S := by simpa [C'] using h0
  have hC'k : C' k = Set.univ := by simp [C', hk]
  have hC'step : ∀ j v, v ∈ C' (j + 1) → v ∈ C' j ∨ r ≤ (G.neighborSet v ∩ C' j).ncard := by
    intro j v hv
    by_cases hjk : j < k
    · have h1 : j + 1 ≤ k := hjk
      have h2 : j ≤ k := hjk.le
      simp only [C', h1, ↓reduceIte, h2] at hv ⊢
      exact hstep j hjk v hv
    · have hj1 : ¬ j + 1 ≤ k := by omega
      by_cases hj : j ≤ k
      · have hjeq : j = k := by omega
        subst hjeq
        simp only [C', hj1, ↓reduceIte, le_refl] at hv ⊢
        exact Or.inl hv
      · simp only [C', hj1, ↓reduceIte, hj] at hv ⊢
        exact Or.inl hv
  rw [isNeighborPercolatingSet_iff]
  refine ⟨k, Set.eq_univ_of_univ_subset ?_⟩
  simpa [hC'k] using subset_neighborBootstrapIter_of_chain C' hC'0 hC'step k

/-- In $0$-neighbor bootstrap percolation, every set `S` (including `∅`) percolates in 1 step. -/
theorem isNeighborPercolatingSet_zero (G : SimpleGraph V) (S : Set V) :
    G.IsNeighborPercolatingSet 0 S := by
  rw [isNeighborPercolatingSet_iff]
  exact ⟨1, Set.eq_univ_iff_forall.mpr fun _ ↦ Or.inr (Nat.zero_le _)⟩

/-- Graph isomorphisms commute with one step of $r$-neighbor bootstrap percolation. -/
theorem Iso.image_neighborBootstrapStepSet {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (r : ℕ) (S : Set V) :
    φ '' G.neighborBootstrapStepSet r S = G'.neighborBootstrapStepSet r (φ '' S) := by
  ext y
  obtain ⟨v, rfl⟩ := φ.surjective y
  have him : G'.neighborSet (φ v) ∩ φ '' S = φ '' (G.neighborSet v ∩ S) := by
    ext z
    obtain ⟨u, rfl⟩ := φ.surjective z
    simp [φ.map_rel_iff, φ.injective.eq_iff]
  simp [mem_neighborBootstrapStepSet, φ.injective.mem_set_image, him,
    Set.ncard_image_of_injective _ φ.injective]

/-- Graph isomorphisms commute with iterated $r$-neighbor bootstrap percolation. -/
theorem Iso.image_neighborBootstrapIter {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (r : ℕ) (S : Set V) (t : ℕ) :
    φ '' G.neighborBootstrapIter r S t = G'.neighborBootstrapIter r (φ '' S) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [neighborBootstrapIter_succ, ← ih, φ.image_neighborBootstrapStepSet]

/-- Graph isomorphisms preserve $r$-neighbor percolation. -/
theorem Iso.isNeighborPercolatingSet_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (r : ℕ) (S : Set V) :
    G'.IsNeighborPercolatingSet r (φ '' S) ↔ G.IsNeighborPercolatingSet r S := by
  simp only [SimpleGraph.isNeighborPercolatingSet_iff, ← φ.image_neighborBootstrapIter]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, Set.eq_univ_iff_forall.mpr fun v ↦ ?_⟩
    have hv : φ v ∈ φ '' G.neighborBootstrapIter r S t := ht ▸ Set.mem_univ _
    rwa [φ.injective.mem_set_image] at hv
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [ht, Set.image_univ, φ.surjective.range_eq]⟩

/-- The $r$-neighbor bootstrap percolation number $m(G, r)$ of a simple graph `G`, defined as the
minimum cardinality of a finite $r$-neighbor percolating vertex set. -/
noncomputable def neighborBootstrapNumber (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ G.IsNeighborPercolatingSet r S ∧ S.ncard = k}

/-- Definitional expansion of `SimpleGraph.neighborBootstrapNumber`. -/
theorem neighborBootstrapNumber_def (G : SimpleGraph V) (r : ℕ) :
    G.neighborBootstrapNumber r =
      sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ G.IsNeighborPercolatingSet r S ∧ S.ncard = k} := by
  rfl

private lemma neighborBootstrapSet_nonempty [Finite V] (G : SimpleGraph V) (r : ℕ) :
    {k : ℕ | ∃ S : Set V, S.Finite ∧ G.IsNeighborPercolatingSet r S ∧ S.ncard = k}.Nonempty :=
  ⟨(Set.univ : Set V).ncard, Set.univ, Set.finite_univ, G.isNeighborPercolatingSet_univ r, rfl⟩

/-- Every finite graph admits an $r$-neighbor percolating set of cardinality
`G.neighborBootstrapNumber r`. -/
theorem exists_isNeighborPercolatingSet_ncard_eq [Finite V] (G : SimpleGraph V) (r : ℕ) :
    ∃ S : Set V, G.IsNeighborPercolatingSet r S ∧ S.ncard = G.neighborBootstrapNumber r := by
  rw [neighborBootstrapNumber_def]
  obtain ⟨S, _, hS, hcard⟩ := Nat.sInf_mem (neighborBootstrapSet_nonempty G r)
  exact ⟨S, hS, hcard⟩

/-- Any $r$-neighbor percolating set has cardinality at least `G.neighborBootstrapNumber r`. -/
theorem neighborBootstrapNumber_le_ncard [Finite V] {G : SimpleGraph V} {r : ℕ} {S : Set V}
    (h : G.IsNeighborPercolatingSet r S) : G.neighborBootstrapNumber r ≤ S.ncard := by
  rw [neighborBootstrapNumber_def]
  exact Nat.sInf_le ⟨S, Set.toFinite S, h, rfl⟩

/-- Lower bound characterization of `SimpleGraph.neighborBootstrapNumber`. -/
theorem le_neighborBootstrapNumber_iff [Finite V] {G : SimpleGraph V} {r k : ℕ} :
    k ≤ G.neighborBootstrapNumber r ↔
      ∀ S : Set V, G.IsNeighborPercolatingSet r S → k ≤ S.ncard := by
  rw [neighborBootstrapNumber_def, le_csInf_iff' (neighborBootstrapSet_nonempty G r)]
  exact ⟨fun h S hS ↦ h _ ⟨S, Set.toFinite S, hS, rfl⟩,
    fun h _ ⟨S, _, hS, hEq⟩ ↦ hEq ▸ h S hS⟩

/-- Upper bound characterization of `SimpleGraph.neighborBootstrapNumber`. -/
theorem neighborBootstrapNumber_le_iff [Finite V] {G : SimpleGraph V} {r k : ℕ} :
    G.neighborBootstrapNumber r ≤ k ↔
      ∃ S : Set V, G.IsNeighborPercolatingSet r S ∧ S.ncard ≤ k := by
  constructor
  · intro h
    obtain ⟨S, hS, hcard⟩ := G.exists_isNeighborPercolatingSet_ncard_eq r
    exact ⟨S, hS, hcard ▸ h⟩
  · rintro ⟨S, hS, hcard⟩
    exact (G.neighborBootstrapNumber_le_ncard hS).trans hcard

/-- For $r = 0$, the neighbor bootstrap percolation number of any graph is $0$. -/
@[simp]
theorem neighborBootstrapNumber_zero (G : SimpleGraph V) :
    G.neighborBootstrapNumber 0 = 0 := by
  rw [neighborBootstrapNumber_def]
  exact Nat.eq_zero_of_le_zero <| Nat.sInf_le
    ⟨∅, Set.finite_empty, G.isNeighborPercolatingSet_zero ∅, Set.ncard_empty V⟩

/-- The neighbor bootstrap percolation number is at most the number of vertices. -/
theorem neighborBootstrapNumber_le_card [Finite V] (G : SimpleGraph V) (r : ℕ) :
    G.neighborBootstrapNumber r ≤ Nat.card V := by
  simpa [Set.ncard_univ] using
    G.neighborBootstrapNumber_le_ncard (G.isNeighborPercolatingSet_univ r)

/-- Isomorphic finite graphs have equal $r$-neighbor bootstrap percolation numbers. -/
theorem Iso.neighborBootstrapNumber_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') (r : ℕ) :
    G.neighborBootstrapNumber r = G'.neighborBootstrapNumber r := by
  apply le_antisymm
  · rw [le_neighborBootstrapNumber_iff]
    intro S' hS'
    have hpre : G.IsNeighborPercolatingSet r (φ.symm '' S') :=
      (φ.symm.isNeighborPercolatingSet_iff r S').mpr hS'
    simpa [Set.ncard_image_of_injective _ φ.symm.injective] using
      G.neighborBootstrapNumber_le_ncard hpre
  · rw [le_neighborBootstrapNumber_iff]
    intro S hS
    have him : G'.IsNeighborPercolatingSet r (φ '' S) :=
      (φ.isNeighborPercolatingSet_iff r S).mpr hS
    simpa [Set.ncard_image_of_injective _ φ.injective] using
      G'.neighborBootstrapNumber_le_ncard him

/-- On the complete graph $K_4$, $m(K_4, 2) \le 2$. -/
theorem neighborBootstrapNumber_top_fin_four_two_le :
    (⊤ : SimpleGraph (Fin 4)).neighborBootstrapNumber 2 ≤ 2 := by
  have hperc : (⊤ : SimpleGraph (Fin 4)).IsNeighborPercolatingSet 2 ({0, 1} : Set (Fin 4)) := by
    refine (isNeighborPercolatingSet_iff).mpr ⟨1, Set.eq_univ_iff_forall.mpr fun v ↦ ?_⟩
    rw [neighborBootstrapIter_succ, neighborBootstrapIter_zero, mem_neighborBootstrapStepSet]
    fin_cases v
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · right
      have hsub : ({0, 1} : Set (Fin 4)) ⊆
          (⊤ : SimpleGraph (Fin 4)).neighborSet 2 ∩ ({0, 1} : Set (Fin 4)) := by
        intro x hx
        rcases hx with rfl | rfl <;> exact ⟨by decide, by simp⟩
      exact (Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1)).symm.trans_le
        (Set.ncard_le_ncard hsub (Set.toFinite _))
    · right
      have hsub : ({0, 1} : Set (Fin 4)) ⊆
          (⊤ : SimpleGraph (Fin 4)).neighborSet 3 ∩ ({0, 1} : Set (Fin 4)) := by
        intro x hx
        rcases hx with rfl | rfl <;> exact ⟨by decide, by simp⟩
      exact (Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1)).symm.trans_le
        (Set.ncard_le_ncard hsub (Set.toFinite _))
  exact (neighborBootstrapNumber_le_ncard hperc).trans
    (Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1)).le

end NeighborBootstrap

end SimpleGraph
