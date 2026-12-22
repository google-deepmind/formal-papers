module

public import PaperLib.Combinatorics.FailedZeroForcing.Basic

/-!
# Zero Blocking Sets and the Zero Blocking Number

Reusable foundations for zero blocking sets, blocking-set stalled criteria, the zero blocking
number $B(G)$, exact duality $F(G) + B(G) = |V(G)|$ with the failed zero forcing number,
minimum zero blocking sets, closed-form base values on empty and complete graphs, and concrete
witnesses on $P_3$. All theorems are proved under standard Lean axioms.

## Main declarations

- **Zero blocking sets**: `SimpleGraph.IsZeroBlockingSet`, `SimpleGraph.isZeroBlockingSet_def`,
  `SimpleGraph.isZeroBlockingSet_iff`, `SimpleGraph.isZeroBlockingSet_iff_not_isZeroForcingSet`,
  `SimpleGraph.isZeroBlockingSet_compl_iff`, `SimpleGraph.IsZeroBlockingSet.mono`,
  `SimpleGraph.IsZeroBlockingSet.nonempty`, `SimpleGraph.not_isZeroBlockingSet_empty`,
  `SimpleGraph.isZeroBlockingSet_univ`, `SimpleGraph.isZeroBlockingSet_univ_iff`,
  `SimpleGraph.Iso.isZeroBlockingSet_image_iff`,
  `SimpleGraph.isZeroBlockingSet_singleton_iff_isIsolated`.
- **Stalled and transfer criteria**: `SimpleGraph.isStalledZeroForcingSet_compl_iff`,
  `SimpleGraph.isStalledZeroForcingSet_compl_iff_forall_exists`,
  `SimpleGraph.isZeroBlockingSet_of_forall_exists_adj`,
  `SimpleGraph.isZeroBlockingSet_finset_of_forall_exists_adj`,
  `SimpleGraph.isStalledZeroForcingSet_compl_of_le`, `SimpleGraph.isZeroBlockingSet_of_le`,
  `SimpleGraph.isZeroBlockingSet_of_le_of_two_adj`.
- **Zero blocking number**: `SimpleGraph.zeroBlockingNumber`,
  `SimpleGraph.zeroBlockingNumber_def`, `SimpleGraph.zeroBlockingNumber_le_of_isZeroBlockingSet`,
  `SimpleGraph.zeroBlockingNumber_le_finset_card`,
  `SimpleGraph.exists_isZeroBlockingSet_ncard_eq`,
  `SimpleGraph.le_zeroBlockingNumber_iff`, `SimpleGraph.zeroBlockingNumber_eq_zero_of_isEmpty`,
  `SimpleGraph.zeroBlockingNumber_le_natCard`, `SimpleGraph.zeroBlockingNumber_le_card`,
  `SimpleGraph.one_le_zeroBlockingNumber`, `SimpleGraph.zeroBlockingNumber_eq_zero_iff`,
  `SimpleGraph.Iso.zeroBlockingNumber_eq`.
- **Exact duality $F(G) + B(G) = |V(G)|$**:
  `SimpleGraph.failedZeroForcingNumber_add_zeroBlockingNumber_eq_natCard`,
  `SimpleGraph.failedZeroForcingNumber_add_zeroBlockingNumber_eq_card`,
  `SimpleGraph.zeroBlockingNumber_eq_natCard_sub_failedZeroForcingNumber`,
  `SimpleGraph.zeroBlockingNumber_eq_card_sub_failedZeroForcingNumber`,
  `SimpleGraph.zeroForcingNumber_le_natCard_sub_zeroBlockingNumber_add_one`,
  `SimpleGraph.zeroForcingNumber_add_zeroBlockingNumber_le_natCard_add_one`.
- **Minimum zero blocking sets**: `SimpleGraph.IsMinimumZeroBlockingSet`,
  `SimpleGraph.isMinimumZeroBlockingSet_def`, `SimpleGraph.isMinimumZeroBlockingSet_iff`,
  `SimpleGraph.isMinimumZeroBlockingSet_iff_ncard_eq`,
  `SimpleGraph.exists_isMinimumZeroBlockingSet`,
  `SimpleGraph.isMinimumZeroBlockingSet_iff_isMaximumFailedZeroForcingSet_compl`,
  `SimpleGraph.IsMinimumZeroBlockingSet.isStalledZeroForcingSet_compl`,
  `SimpleGraph.IsMinimumZeroBlockingSet.forall_exists_adj`,
  `SimpleGraph.Iso.isMinimumZeroBlockingSet_image_iff`.
- **Base values and witnesses**: `SimpleGraph.zeroBlockingNumber_bot`,
  `SimpleGraph.zeroBlockingNumber_top`, `SimpleGraph.zeroBlockingNumber_top_of_card_eq_one`,
  `SimpleGraph.isZeroBlockingSet_pathGraph_three_endpoints`,
  `SimpleGraph.not_isZeroBlockingSet_pathGraph_three_center`,
  `SimpleGraph.zeroBlockingNumber_pathGraph_three`,
  `SimpleGraph.isMinimumZeroBlockingSet_pathGraph_three`,
  `SimpleGraph.not_isMinimumZeroBlockingSet_pathGraph_three`.

## References

* Hau-Yi Lin, Wu-Hsiung Lin, Gerard Jennhwa Chang, *The zero blocking numbers of generalized
  Kneser graphs and generalized Johnson graphs*, arXiv:2508.02125 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Zero Blocking Sets -/

section ZeroBlockingSets

variable {V W : Type*}

/-- A vertex subset `W` of `G` is a **zero blocking set** if its complement `Wᶜ` is a failed
zero forcing set (that is, `Wᶜ` fails to zero-force the entire vertex set). -/
def IsZeroBlockingSet (G : SimpleGraph V) (W : Set V) : Prop :=
  G.IsFailedZeroForcingSet Wᶜ

lemma isZeroBlockingSet_def (G : SimpleGraph V) (W : Set V) :
    G.IsZeroBlockingSet W = G.IsFailedZeroForcingSet Wᶜ := by rfl

@[grind =]
lemma isZeroBlockingSet_iff (G : SimpleGraph V) (W : Set V) :
    G.IsZeroBlockingSet W ↔ G.IsFailedZeroForcingSet Wᶜ := by rfl

/-- `W` is a zero blocking set of `G` if and only if `Wᶜ` is not a zero forcing set of `G`. -/
lemma isZeroBlockingSet_iff_not_isZeroForcingSet (G : SimpleGraph V) (W : Set V) :
    G.IsZeroBlockingSet W ↔ ¬ G.IsZeroForcingSet Wᶜ := by
  rw [isZeroBlockingSet_iff, isFailedZeroForcingSet_iff]

/-- Complementing exchanges zero blocking sets and failed zero forcing sets. -/
lemma isZeroBlockingSet_compl_iff (G : SimpleGraph V) (B : Set V) :
    G.IsZeroBlockingSet Bᶜ ↔ G.IsFailedZeroForcingSet B := by
  rw [isZeroBlockingSet_iff, compl_compl]

/-- Upward closure of zero blocking sets: every superset of a zero blocking set is a zero
blocking set. -/
lemma IsZeroBlockingSet.mono {G : SimpleGraph V} {W W' : Set V}
    (hW : G.IsZeroBlockingSet W) (hWW' : W ⊆ W') : G.IsZeroBlockingSet W' :=
  (isZeroBlockingSet_iff G W').mpr
    (((isZeroBlockingSet_iff G W).mp hW).anti (Set.compl_subset_compl.mpr hWW'))

/-- Every zero blocking set is nonempty. -/
lemma IsZeroBlockingSet.nonempty {G : SimpleGraph V} {W : Set V}
    (hW : G.IsZeroBlockingSet W) : W.Nonempty :=
  Set.ne_empty_iff_nonempty.mp fun h ↦
    ((isZeroBlockingSet_iff G W).mp hW).ne_univ (by rw [h, Set.compl_empty])

/-- The empty set is never a zero blocking set. -/
lemma not_isZeroBlockingSet_empty (G : SimpleGraph V) : ¬ G.IsZeroBlockingSet ∅ :=
  fun h ↦ by simpa using h.nonempty

/-- On any nonempty vertex type, `Set.univ` is a zero blocking set. -/
lemma isZeroBlockingSet_univ [Nonempty V] (G : SimpleGraph V) :
    G.IsZeroBlockingSet Set.univ := by
  rw [isZeroBlockingSet_iff, Set.compl_univ]
  exact G.isFailedZeroForcingSet_empty

/-- `Set.univ` is a zero blocking set of `G` if and only if the vertex type is nonempty. -/
lemma isZeroBlockingSet_univ_iff (G : SimpleGraph V) :
    G.IsZeroBlockingSet Set.univ ↔ Nonempty V := by
  rw [isZeroBlockingSet_iff_not_isZeroForcingSet, Set.compl_univ, isZeroForcingSet_empty_iff,
    not_isEmpty_iff]

/-- Graph isomorphisms preserve and reflect zero blocking sets under direct image. -/
lemma Iso.isZeroBlockingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsZeroBlockingSet (e '' S) ↔ G.IsZeroBlockingSet S := by
  rw [isZeroBlockingSet_iff, isZeroBlockingSet_iff, ← Set.image_compl_eq e.bijective]
  exact e.isFailedZeroForcingSet_image_iff Sᶜ

/-- A singleton `{v}` is a zero blocking set of `G` if and only if `v` is isolated in `G`. -/
theorem isZeroBlockingSet_singleton_iff_isIsolated (G : SimpleGraph V) (v : V) :
    G.IsZeroBlockingSet ({v} : Set V) ↔ G.IsIsolated v := by
  rw [isZeroBlockingSet_iff, G.isFailedZeroForcingSet_compl_singleton_iff_isIsolated v]

end ZeroBlockingSets

/-! ### 2. Blocking-Set Stalled Criteria -/

section StalledCriteria

variable {V : Type*}

/-- The complement `Wᶜ` is stalled in `G` if and only if every vertex outside `W` either has no
neighbors in `W` or has at least two distinct neighbors in `W`. -/
theorem isStalledZeroForcingSet_compl_iff (G : SimpleGraph V) (W : Set V) :
    G.IsStalledZeroForcingSet Wᶜ ↔
      ∀ u ∉ W, (∀ v, G.Adj u v → v ∉ W) ∨
        ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ∈ W ∧ w₂ ∈ W ∧ G.Adj u w₁ ∧ G.Adj u w₂ := by
  rw [isStalledZeroForcingSet_iff_two_uncolored_neighbors]
  simp only [Set.mem_compl_iff, not_not]

/-- A complement `Wᶜ` is stalled in `G` if and only if no vertex outside `W` has a unique
neighbor inside `W` (every adjacency from `u ∉ W` to `w ∈ W` is witnessed by a second neighbor
`w' ∈ W` with `w' ≠ w`). -/
theorem isStalledZeroForcingSet_compl_iff_forall_exists (G : SimpleGraph V) (W : Set V) :
    G.IsStalledZeroForcingSet Wᶜ ↔
      ∀ u ∉ W, ∀ w ∈ W, G.Adj u w → ∃ w' ∈ W, w' ≠ w ∧ G.Adj u w' := by
  rw [isStalledZeroForcingSet_compl_iff]
  refine ⟨fun h u hu w hw hadj ↦ ?_, fun h u hu ↦ ?_⟩
  · rcases h u hu with hnone | ⟨w₁, w₂, hne, hw₁, hw₂, ha₁, ha₂⟩
    · exact absurd hw (hnone w hadj)
    · by_cases h1 : w₁ = w
      · exact ⟨w₂, hw₂, h1 ▸ hne.symm, ha₂⟩
      · exact ⟨w₁, hw₁, h1, ha₁⟩
  · by_cases hex : ∃ w ∈ W, G.Adj u w
    · obtain ⟨w, hw, hadj⟩ := hex
      obtain ⟨w', hw', hne, hadj'⟩ := h u hu w hw hadj
      exact Or.inr ⟨w, w', hne.symm, hw, hw', hadj, hadj'⟩
    · push Not at hex
      exact Or.inl fun v hadj hv ↦ hex v hv hadj

/-- **Zero blocking criterion**: if `W` is nonempty and every neighbor in `W` of a vertex outside
`W` is accompanied by a second distinct neighbor in `W`, then `W` is a zero blocking set. -/
theorem isZeroBlockingSet_of_forall_exists_adj {G : SimpleGraph V} {W : Set V}
    (hne : W.Nonempty)
    (hadj : ∀ u ∉ W, ∀ w ∈ W, G.Adj u w → ∃ w' ∈ W, w' ≠ w ∧ G.Adj u w') :
    G.IsZeroBlockingSet W := by
  rw [isZeroBlockingSet_iff]
  refine ((G.isStalledZeroForcingSet_compl_iff_forall_exists W).mpr
    hadj).isFailedZeroForcingSet_of_ne_univ fun huniv ↦ ?_
  obtain ⟨w, hw⟩ := hne
  exact (huniv ▸ Set.mem_univ w : w ∈ Wᶜ) hw

/-- Finite-set specialization of `SimpleGraph.isZeroBlockingSet_of_forall_exists_adj`. -/
theorem isZeroBlockingSet_finset_of_forall_exists_adj {G : SimpleGraph V} {W : Finset V}
    (hne : W.Nonempty)
    (hadj : ∀ u ∉ W, ∀ w ∈ W, G.Adj u w → ∃ w' ∈ W, w' ≠ w ∧ G.Adj u w') :
    G.IsZeroBlockingSet (W : Set V) :=
  isZeroBlockingSet_of_forall_exists_adj (Finset.coe_nonempty.mpr hne)
    fun u hu w hw h ↦ by
      simpa only [Finset.mem_coe] using
        hadj u (by simpa only [Finset.mem_coe] using hu) w (Finset.mem_coe.mp hw) h

/-- **Subgraph-to-supergraph stalled complement transfer**: if `G ≤ H`, `Wᶜ` is stalled in `G`,
and every vertex outside `W` adjacent to `W` in `H` is already adjacent to `W` in `G`, then `Wᶜ`
remains stalled in `H`. -/
theorem isStalledZeroForcingSet_compl_of_le {G H : SimpleGraph V} {W : Set V}
    (hGH : G ≤ H) (hG : G.IsStalledZeroForcingSet Wᶜ)
    (hcross : ∀ u ∉ W, (∃ w ∈ W, H.Adj u w) → ∃ w ∈ W, G.Adj u w) :
    H.IsStalledZeroForcingSet Wᶜ := by
  rw [isStalledZeroForcingSet_compl_iff_forall_exists] at hG ⊢
  intro u hu w hw hadj
  obtain ⟨w₀, hw₀, ha₀⟩ := hcross u hu ⟨w, hw, hadj⟩
  obtain ⟨w₁, hw₁, hne, ha₁⟩ := hG u hu w₀ hw₀ ha₀
  by_cases h0 : w₀ = w
  · exact ⟨w₁, hw₁, h0 ▸ hne, hGH ha₁⟩
  · exact ⟨w₀, hw₀, h0, hGH ha₀⟩

/-- **Subgraph-to-supergraph zero blocking transfer**: if `G ≤ H`, `W` is nonempty, `Wᶜ` is
stalled in `G`, and every vertex outside `W` adjacent to `W` in `H` already has a `G`-neighbor
in `W`, then `W` is a zero blocking set in `H`. -/
theorem isZeroBlockingSet_of_le {G H : SimpleGraph V} {W : Set V}
    (hGH : G ≤ H) (hne : W.Nonempty) (hG : G.IsStalledZeroForcingSet Wᶜ)
    (hcross : ∀ u ∉ W, (∃ w ∈ W, H.Adj u w) → ∃ w ∈ W, G.Adj u w) :
    H.IsZeroBlockingSet W := by
  rw [isZeroBlockingSet_iff]
  refine (isStalledZeroForcingSet_compl_of_le hGH hG hcross).isFailedZeroForcingSet_of_ne_univ
    fun huniv ↦ ?_
  obtain ⟨w, hw⟩ := hne
  exact (huniv ▸ Set.mem_univ w : w ∈ Wᶜ) hw

/-- If `G ≤ H`, `W` is nonempty, and every vertex outside `W` has at least two distinct
`G`-neighbors in `W`, then `W` is a zero blocking set in `H`. -/
theorem isZeroBlockingSet_of_le_of_two_adj {G H : SimpleGraph V} {W : Set V}
    (hGH : G ≤ H) (hne : W.Nonempty)
    (htwo : ∀ u ∉ W, ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ∈ W ∧ w₂ ∈ W ∧ G.Adj u w₁ ∧ G.Adj u w₂) :
    H.IsZeroBlockingSet W := by
  rw [isZeroBlockingSet_iff]
  refine isFailedZeroForcingSet_of_le_of_two_uncolored_neighbors hGH (fun huniv ↦ ?_) ?_
  · obtain ⟨w, hw⟩ := hne
    exact (huniv ▸ Set.mem_univ w : w ∈ Wᶜ) hw
  · intro u hu
    simpa only [Set.mem_compl_iff, not_not] using htwo u (Set.mem_compl_iff W u |>.mp hu)

end StalledCriteria

/-! ### 3. The Zero Blocking Number -/

section ZeroBlockingNumber

variable {V W : Type*}

/-- The **zero blocking number** $B(G)$ of a graph `G`: the minimum cardinality of a zero blocking
set in `G` (meaningful for `[Finite V]`, where `Set.ncard` agrees with finite cardinality; equals
`0` on empty vertex types). -/
noncomputable def zeroBlockingNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ W : Set V, G.IsZeroBlockingSet W ∧ W.ncard = k}

lemma zeroBlockingNumber_def (G : SimpleGraph V) :
    G.zeroBlockingNumber =
      sInf {k : ℕ | ∃ W : Set V, G.IsZeroBlockingSet W ∧ W.ncard = k} := by rfl

/-- The zero blocking number is at most the cardinality of any zero blocking set. -/
lemma zeroBlockingNumber_le_of_isZeroBlockingSet {G : SimpleGraph V} {W : Set V}
    (hW : G.IsZeroBlockingSet W) : G.zeroBlockingNumber ≤ W.ncard :=
  Nat.sInf_le ⟨W, hW, rfl⟩

/-- Finite-set version of `SimpleGraph.zeroBlockingNumber_le_of_isZeroBlockingSet`. -/
lemma zeroBlockingNumber_le_finset_card {G : SimpleGraph V} {W : Finset V}
    (hW : G.IsZeroBlockingSet (W : Set V)) : G.zeroBlockingNumber ≤ W.card :=
  (G.zeroBlockingNumber_le_of_isZeroBlockingSet hW).trans_eq (Set.ncard_coe_finset W)

/-- Every graph on a nonempty vertex type admits a zero blocking set attaining
`SimpleGraph.zeroBlockingNumber` (intended for `[Finite V]`, where `Set.ncard` agrees with
finite cardinality). -/
theorem exists_isZeroBlockingSet_ncard_eq [Nonempty V] (G : SimpleGraph V) :
    ∃ W : Set V, G.IsZeroBlockingSet W ∧ W.ncard = G.zeroBlockingNumber :=
  Nat.sInf_mem (s := {k : ℕ | ∃ W : Set V, G.IsZeroBlockingSet W ∧ W.ncard = k})
    ⟨Nat.card V, Set.univ, G.isZeroBlockingSet_univ, Set.ncard_univ V⟩

/-- Lower-bound characterization of `SimpleGraph.zeroBlockingNumber` on nonempty graphs
(intended for `[Finite V]`, where `Set.ncard` agrees with finite cardinality). -/
lemma le_zeroBlockingNumber_iff [Nonempty V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.zeroBlockingNumber ↔ ∀ W : Set V, G.IsZeroBlockingSet W → k ≤ W.ncard := by
  refine ⟨fun hk W hW ↦ hk.trans (G.zeroBlockingNumber_le_of_isZeroBlockingSet hW), fun h ↦ ?_⟩
  obtain ⟨W, hW, hcard⟩ := G.exists_isZeroBlockingSet_ncard_eq
  exact hcard ▸ h W hW

/-- The zero blocking number of any graph on an empty vertex type is `0`. -/
lemma zeroBlockingNumber_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.zeroBlockingNumber = 0 := by
  have hempty : {k : ℕ | ∃ W : Set V, G.IsZeroBlockingSet W ∧ W.ncard = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro W hW _
    rw [Subsingleton.elim W ∅] at hW
    exact G.not_isZeroBlockingSet_empty hW
  rw [zeroBlockingNumber_def, hempty, Nat.sInf_empty]

/-- For every graph `G`, `G.zeroBlockingNumber ≤ Nat.card V`. -/
lemma zeroBlockingNumber_le_natCard (G : SimpleGraph V) : G.zeroBlockingNumber ≤ Nat.card V := by
  by_cases hne : Nonempty V
  · exact (G.zeroBlockingNumber_le_of_isZeroBlockingSet G.isZeroBlockingSet_univ).trans_eq
      (Set.ncard_univ V)
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [G.zeroBlockingNumber_eq_zero_of_isEmpty]
    exact Nat.zero_le _

/-- `Fintype.card` version of `SimpleGraph.zeroBlockingNumber_le_natCard`. -/
lemma zeroBlockingNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.zeroBlockingNumber ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.zeroBlockingNumber_le_natCard

/-- Every finite nonempty graph has zero blocking number at least `1`. -/
lemma one_le_zeroBlockingNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.zeroBlockingNumber :=
  G.le_zeroBlockingNumber_iff.mpr fun _ hW ↦ (Set.ncard_pos (Set.toFinite _)).mpr hW.nonempty

/-- On a finite graph, the zero blocking number vanishes if and only if the vertex type is
empty. -/
lemma zeroBlockingNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.zeroBlockingNumber = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun _ ↦ G.zeroBlockingNumber_eq_zero_of_isEmpty⟩
  have hnon : Nonempty V := not_isEmpty_iff.mp hne
  have h1 := G.one_le_zeroBlockingNumber
  omega

/-- Graph isomorphisms preserve `SimpleGraph.zeroBlockingNumber`. -/
lemma Iso.zeroBlockingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.zeroBlockingNumber = H.zeroBlockingNumber := by
  rw [zeroBlockingNumber_def, zeroBlockingNumber_def]
  congr 1
  ext k
  refine ⟨fun ⟨S, hS, hk⟩ ↦ ⟨e '' S, (e.isZeroBlockingSet_image_iff S).mpr hS,
      by rw [Set.ncard_image_of_injective S e.injective, hk]⟩,
    fun ⟨T, hT, hk⟩ ↦ ⟨e.symm '' T, (e.symm.isZeroBlockingSet_image_iff T).mpr hT,
      by rw [Set.ncard_image_of_injective T e.symm.injective, hk]⟩⟩

end ZeroBlockingNumber

/-! ### 4. Exact Duality $F(G) + B(G) = |V(G)|$ -/

section Duality

variable {V : Type*}

/-- **Exact Failed Zero Forcing / Zero Blocking Duality**: for every finite graph `G`,
$F(G) + B(G) = |V(G)|$. -/
theorem failedZeroForcingNumber_add_zeroBlockingNumber_eq_natCard [Finite V]
    (G : SimpleGraph V) :
    G.failedZeroForcingNumber + G.zeroBlockingNumber = Nat.card V := by
  by_cases hne : Nonempty V
  · refine le_antisymm ?_ ?_
    · obtain ⟨S, hS, hScard⟩ := G.exists_isFailedZeroForcingSet_ncard_eq
      have hB : G.IsZeroBlockingSet Sᶜ := (G.isZeroBlockingSet_compl_iff S).mpr hS
      have hle := G.zeroBlockingNumber_le_of_isZeroBlockingSet hB
      have hsum := Set.ncard_add_ncard_compl S
      omega
    · obtain ⟨W, hW, hWcard⟩ := G.exists_isZeroBlockingSet_ncard_eq
      have hF : G.IsFailedZeroForcingSet Wᶜ := (G.isZeroBlockingSet_iff W).mp hW
      have hle := hF.ncard_le_failedZeroForcingNumber
      have hsum := Set.ncard_add_ncard_compl W
      omega
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [G.failedZeroForcingNumber_eq_zero_of_isEmpty, G.zeroBlockingNumber_eq_zero_of_isEmpty]
    simp

/-- **Exact Failed Zero Forcing / Zero Blocking Duality** stated with `Fintype.card V`. -/
theorem failedZeroForcingNumber_add_zeroBlockingNumber_eq_card [Fintype V]
    (G : SimpleGraph V) :
    G.failedZeroForcingNumber + G.zeroBlockingNumber = Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using
    G.failedZeroForcingNumber_add_zeroBlockingNumber_eq_natCard

/-- For every finite graph `G`, $B(G) = |V(G)| - F(G)$. -/
theorem zeroBlockingNumber_eq_natCard_sub_failedZeroForcingNumber [Finite V]
    (G : SimpleGraph V) :
    G.zeroBlockingNumber = Nat.card V - G.failedZeroForcingNumber := by
  have h := G.failedZeroForcingNumber_add_zeroBlockingNumber_eq_natCard
  omega

/-- `Fintype.card` version of
`SimpleGraph.zeroBlockingNumber_eq_natCard_sub_failedZeroForcingNumber`. -/
theorem zeroBlockingNumber_eq_card_sub_failedZeroForcingNumber [Fintype V]
    (G : SimpleGraph V) :
    G.zeroBlockingNumber = Fintype.card V - G.failedZeroForcingNumber := by
  simpa [Nat.card_eq_fintype_card] using
    G.zeroBlockingNumber_eq_natCard_sub_failedZeroForcingNumber

/-- For every finite graph `G`, $Z(G) \le |V(G)| - B(G) + 1$. -/
theorem zeroForcingNumber_le_natCard_sub_zeroBlockingNumber_add_one [Finite V]
    (G : SimpleGraph V) :
    G.zeroForcingNumber ≤ Nat.card V - G.zeroBlockingNumber + 1 := by
  have hZ := G.zeroForcingNumber_le_failedZeroForcingNumber_add_one
  have hsum := G.failedZeroForcingNumber_add_zeroBlockingNumber_eq_natCard
  omega

/-- For every finite graph `G`, $Z(G) + B(G) \le |V(G)| + 1$. -/
theorem zeroForcingNumber_add_zeroBlockingNumber_le_natCard_add_one [Finite V]
    (G : SimpleGraph V) :
    G.zeroForcingNumber + G.zeroBlockingNumber ≤ Nat.card V + 1 := by
  have hZ := G.zeroForcingNumber_le_failedZeroForcingNumber_add_one
  have hsum := G.failedZeroForcingNumber_add_zeroBlockingNumber_eq_natCard
  omega

end Duality

/-! ### 5. Minimum Zero Blocking Sets -/

section MinimumZeroBlockingSets

variable {V W : Type*}

/-- A vertex subset `W` of `G` is a **minimum zero blocking set** if `W` is a zero blocking set
and every zero blocking set `T` satisfies `W.ncard ≤ T.ncard` (intended for `[Finite V]`, where
`Set.ncard` agrees with finite cardinality). -/
def IsMinimumZeroBlockingSet (G : SimpleGraph V) (W : Set V) : Prop :=
  G.IsZeroBlockingSet W ∧ ∀ T, G.IsZeroBlockingSet T → W.ncard ≤ T.ncard

lemma isMinimumZeroBlockingSet_def (G : SimpleGraph V) (W : Set V) :
    G.IsMinimumZeroBlockingSet W =
      (G.IsZeroBlockingSet W ∧ ∀ T, G.IsZeroBlockingSet T → W.ncard ≤ T.ncard) := by rfl

lemma isMinimumZeroBlockingSet_iff (G : SimpleGraph V) (W : Set V) :
    G.IsMinimumZeroBlockingSet W ↔
      G.IsZeroBlockingSet W ∧ ∀ T, G.IsZeroBlockingSet T → W.ncard ≤ T.ncard := by rfl

/-- A set `W` is a minimum zero blocking set of `G` if and only if it is a zero blocking set
whose cardinality equals `G.zeroBlockingNumber` (intended for `[Finite V]`, where `Set.ncard`
agrees with finite cardinality). -/
theorem isMinimumZeroBlockingSet_iff_ncard_eq {G : SimpleGraph V} {W : Set V} :
    G.IsMinimumZeroBlockingSet W ↔ G.IsZeroBlockingSet W ∧ W.ncard = G.zeroBlockingNumber := by
  rw [isMinimumZeroBlockingSet_iff]
  refine ⟨fun ⟨hW, hmin⟩ ↦ ⟨hW, ?_⟩, fun ⟨hW, hcard⟩ ↦
    ⟨hW, fun _ hT ↦ hcard.symm ▸ G.zeroBlockingNumber_le_of_isZeroBlockingSet hT⟩⟩
  obtain ⟨v, _⟩ := hW.nonempty
  have : Nonempty V := ⟨v⟩
  obtain ⟨T, hT, hTcard⟩ := G.exists_isZeroBlockingSet_ncard_eq
  exact le_antisymm (hTcard ▸ hmin T hT) (G.zeroBlockingNumber_le_of_isZeroBlockingSet hW)

/-- Every graph on a nonempty vertex type admits a minimum zero blocking set (intended for
`[Finite V]`, where `Set.ncard` agrees with finite cardinality). -/
theorem exists_isMinimumZeroBlockingSet [Nonempty V] (G : SimpleGraph V) :
    ∃ W : Set V, G.IsMinimumZeroBlockingSet W :=
  let ⟨W, hW, hcard⟩ := G.exists_isZeroBlockingSet_ncard_eq
  ⟨W, isMinimumZeroBlockingSet_iff_ncard_eq.mpr ⟨hW, hcard⟩⟩

/-- On a finite graph, `W` is a minimum zero blocking set if and only if its complement `Wᶜ` is a
maximum failed zero forcing set. -/
theorem isMinimumZeroBlockingSet_iff_isMaximumFailedZeroForcingSet_compl [Finite V]
    {G : SimpleGraph V} {W : Set V} :
    G.IsMinimumZeroBlockingSet W ↔ G.IsMaximumFailedZeroForcingSet Wᶜ := by
  rw [isMinimumZeroBlockingSet_iff, isMaximumFailedZeroForcingSet_iff, isZeroBlockingSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h T hT ↦ ?_, fun h T hT ↦ ?_⟩
  · have hWsum := Set.ncard_add_ncard_compl W
    have hTsum := Set.ncard_add_ncard_compl T
    have hle := h Tᶜ ((G.isZeroBlockingSet_compl_iff T).mpr hT)
    omega
  · have hWsum := Set.ncard_add_ncard_compl W
    have hTsum := Set.ncard_add_ncard_compl T
    have hle := h Tᶜ ((G.isZeroBlockingSet_iff T).mp hT)
    omega

/-- The complement of every minimum zero blocking set in a finite graph is a stalled zero forcing
set. -/
theorem IsMinimumZeroBlockingSet.isStalledZeroForcingSet_compl [Finite V] {G : SimpleGraph V}
    {W : Set V} (hW : G.IsMinimumZeroBlockingSet W) :
    G.IsStalledZeroForcingSet Wᶜ :=
  (isMinimumZeroBlockingSet_iff_isMaximumFailedZeroForcingSet_compl.mp hW).isStalledZeroForcingSet

/-- Every minimum zero blocking set `W` in a finite graph has no unique neighbors of vertices
outside `W`: whenever `u ∉ W`, `w ∈ W`, and `G.Adj u w`, there exists `w' ∈ W` with `w' ≠ w`
and `G.Adj u w'`. -/
theorem IsMinimumZeroBlockingSet.forall_exists_adj [Finite V] {G : SimpleGraph V} {W : Set V}
    (hW : G.IsMinimumZeroBlockingSet W) {u w : V}
    (hu : u ∉ W) (hw : w ∈ W) (hadj : G.Adj u w) :
    ∃ w' ∈ W, w' ≠ w ∧ G.Adj u w' :=
  (G.isStalledZeroForcingSet_compl_iff_forall_exists W).mp hW.isStalledZeroForcingSet_compl
    u hu w hw hadj

/-- Graph isomorphisms preserve and reflect minimum zero blocking sets under direct image. -/
lemma Iso.isMinimumZeroBlockingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsMinimumZeroBlockingSet (e '' S) ↔ G.IsMinimumZeroBlockingSet S := by
  simp only [isMinimumZeroBlockingSet_iff_ncard_eq, e.isZeroBlockingSet_image_iff,
    Set.ncard_image_of_injective S e.injective, e.zeroBlockingNumber_eq]

end MinimumZeroBlockingSets

/-! ### 6. Base Values and Nontrivial Witnesses -/

section EvaluationsAndWitnesses

variable {V : Type*}

/-- Every finite nonempty empty graph `(⊥ : SimpleGraph V)` has zero blocking number `1`. -/
theorem zeroBlockingNumber_bot [Finite V] [Nonempty V] :
    (⊥ : SimpleGraph V).zeroBlockingNumber = 1 := by
  let _ := Fintype.ofFinite V
  have h := (⊥ : SimpleGraph V).zeroBlockingNumber_eq_card_sub_failedZeroForcingNumber
  rw [failedZeroForcingNumber_bot] at h
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- Every finite complete graph on at least `2` vertices has zero blocking number `2`. -/
theorem zeroBlockingNumber_top [Finite V] (h2 : 2 ≤ Nat.card V) :
    (⊤ : SimpleGraph V).zeroBlockingNumber = 2 := by
  let _ := Fintype.ofFinite V
  have h2' : 1 < Fintype.card V := by rw [Nat.card_eq_fintype_card] at h2; omega
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h2'
  have h := (⊤ : SimpleGraph V).zeroBlockingNumber_eq_natCard_sub_failedZeroForcingNumber
  rw [failedZeroForcingNumber_top] at h
  omega

/-- Every complete graph on `1` vertex has zero blocking number `1`. -/
theorem zeroBlockingNumber_top_of_card_eq_one (h1 : Nat.card V = 1) :
    (⊤ : SimpleGraph V).zeroBlockingNumber = 1 := by
  have hfin : Finite V := (Nat.card_pos_iff.mp (by omega)).2
  have hne : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
  have h := (⊤ : SimpleGraph V).zeroBlockingNumber_eq_natCard_sub_failedZeroForcingNumber
  have hF := (⊤ : SimpleGraph V).failedZeroForcingNumber_add_one_le_natCard
  omega

/-- Positive witness for `SimpleGraph.IsZeroBlockingSet` on `pathGraph 3`: the endpoint pair
`{0, 2}` is a zero blocking set. -/
theorem isZeroBlockingSet_pathGraph_three_endpoints :
    (pathGraph 3).IsZeroBlockingSet ({0, 2} : Set (Fin 3)) := by
  refine isZeroBlockingSet_of_forall_exists_adj ⟨0, by simp⟩ fun u hu w hw hadj ↦ ?_
  fin_cases u
  · exact absurd (by simp : (0 : Fin 3) ∈ ({0, 2} : Set (Fin 3))) hu
  · fin_cases w
    · exact ⟨2, by simp, by decide, by simp [pathGraph_adj]⟩
    · exact absurd hw (by simp)
    · exact ⟨0, by simp, by decide, by simp [pathGraph_adj]⟩
  · exact absurd (by simp : (2 : Fin 3) ∈ ({0, 2} : Set (Fin 3))) hu

/-- Negative witness for `SimpleGraph.IsZeroBlockingSet` on `pathGraph 3`: the center singleton
`{1}` is not a zero blocking set. -/
theorem not_isZeroBlockingSet_pathGraph_three_center :
    ¬ (pathGraph 3).IsZeroBlockingSet ({1} : Set (Fin 3)) := by
  intro h
  have hsub : ({0} : Set (Fin 3)) ⊆ ({1} : Set (Fin 3))ᶜ := by
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    simp
  exact not_isFailedZeroForcingSet_pathGraph_three
    (((isZeroBlockingSet_iff _ _).mp h).anti hsub)

/-- The path graph `pathGraph 3` has zero blocking number `2`. -/
theorem zeroBlockingNumber_pathGraph_three : (pathGraph 3).zeroBlockingNumber = 2 := by
  have hF : (pathGraph 3).failedZeroForcingNumber = 1 := by
    have hmax := (isMaximumFailedZeroForcingSet_iff_ncard_eq.mp
      isMaximumFailedZeroForcingSet_pathGraph_three).2
    simpa [Set.ncard_singleton] using hmax.symm
  have h := (pathGraph 3).zeroBlockingNumber_eq_card_sub_failedZeroForcingNumber
  rw [Fintype.card_fin, hF] at h
  exact h

/-- Positive witness for `SimpleGraph.IsMinimumZeroBlockingSet` on `pathGraph 3`. -/
theorem isMinimumZeroBlockingSet_pathGraph_three :
    (pathGraph 3).IsMinimumZeroBlockingSet ({0, 2} : Set (Fin 3)) :=
  isMinimumZeroBlockingSet_iff_ncard_eq.mpr
    ⟨isZeroBlockingSet_pathGraph_three_endpoints, by
      rw [Set.ncard_pair (by decide), zeroBlockingNumber_pathGraph_three]⟩

/-- Negative witness for `SimpleGraph.IsMinimumZeroBlockingSet` on `pathGraph 3`. -/
theorem not_isMinimumZeroBlockingSet_pathGraph_three :
    ¬ (pathGraph 3).IsMinimumZeroBlockingSet ({1} : Set (Fin 3)) :=
  fun h ↦ not_isZeroBlockingSet_pathGraph_three_center h.1

end EvaluationsAndWitnesses

end SimpleGraph
