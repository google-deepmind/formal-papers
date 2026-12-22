module

public import PaperLib.Combinatorics.Domination.LocatingPartition
public import Mathlib.Order.Partition.Finpartition

/-!
# Subset Locating Power, Greedy Separation, and Partition Sums

Reusable foundations for subset locating power, thinning monotonicity, transversal replacement,
greedy equivalence-class separation, singleton locating powers, and `Finpartition` locating-power
sums on canonical Mathlib `SimpleGraph` carriers under standard Lean axioms.

## Main declarations

- **Subset locating power, thinning monotonicity, and transversal replacement**:
  `SimpleGraph.locatingPower`, `SimpleGraph.Iso.locatingPower_image_eq`,
  `SimpleGraph.locatingPower_le_ncard_compl`, `SimpleGraph.locatingPower_le_two_pow_ncard`,
  `SimpleGraph.locatingPower_eq_ncard_compl_iff_isLocatingSet`,
  `SimpleGraph.IsLocatingSet.locatingPower_eq`,
  `SimpleGraph.locatingPower_le_locatingPower_union_sdiff_singleton`,
  `SimpleGraph.locatingPower_compl_le_locatingPower_compl_sdiff`,
  `SimpleGraph.locatingPower_le_locatingPower_insert_of_mem_nontrivial`,
  `SimpleGraph.locatingPower_compl_le_locatingPower_compl_sdiff_singleton_of_mem_nontrivial`,
  `SimpleGraph.IsLocatingRepSet.isLocatingSet_compl`,
  `SimpleGraph.IsLocatingRepSet.locatingPower_compl_eq`,
  `SimpleGraph.IsLocatingRepSet.locatingPower_compl_le_locatingPower`.
- **Greedy class separation**:
  `SimpleGraph.exists_subset_ncard_le_pred_locatingPartition_eq`,
  `SimpleGraph.exists_subset_zcard_le_pred_locatingPartition_eq`,
  `SimpleGraph.locatingPartition_pathGraph_four_example`.
- **Singleton locating powers and `Finpartition` sums**: `SimpleGraph.locatingPower_singleton`,
  `SimpleGraph.finpartitionLocatingPower`, `SimpleGraph.finpartitionLocatingPower_le`,
  `SimpleGraph.finpartitionLocatingPower_eq_iff_forall_isLocatingSet`,
  `SimpleGraph.finpartition_eq_bot_of_card_parts_eq`,
  `SimpleGraph.finpartitionLocatingPower_bot`,
  `SimpleGraph.IsTwinFreeGraph.two_mul_card_sub_one_le_finpartitionLocatingPower_bot`,
  `SimpleGraph.IsTwinFreeGraph.finpartitionLocatingPower_bot_eq_eight_of_card_eq_four`.

## References

* Nicolas Bousquet, Quentin Chuet, Victor Falgas-Ravry, Amaury Jacques, Laure Morelle, *A note
  on locating-dominating sets in twin-free graphs*, arXiv:2405.18162 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Locating Power, Thinning Monotonicity, and Transversal Replacement -/

section LocatingPower

variable {V W : Type*}

/-- The **locating power** $s_G(A) = |\mathcal{P}_A(V \setminus A)|$ of a subset `A` in a finite
graph `G`: the number of `A`-neighborhood equivalence classes on `Aᶜ`. -/
noncomputable def locatingPower [Fintype V] (G : SimpleGraph V) (A : Set V) : ℕ := by
  classical exact (G.locatingPartition A Aᶜ).toFinset.card

theorem locatingPower_def [Fintype V] (G : SimpleGraph V) (A : Set V) :
    G.locatingPower A = (G.locatingPartition A Aᶜ).ncard := by
  classical exact (Set.ncard_eq_toFinset_card' (G.locatingPartition A Aᶜ)).symm

private lemma Iso.image_locatingClass {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (X Y : Set V) (u : V) :
    e '' G.locatingClass X Y u = H.locatingClass (e '' X) (e '' Y) (e u) := by
  ext w; obtain ⟨v, rfl⟩ := e.surjective w; simp [e.injective.eq_iff, e.locatingRel_image_iff]

private lemma Iso.image_locatingPartition {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (X Y : Set V) :
    (Set.image e) '' G.locatingPartition X Y = H.locatingPartition (e '' X) (e '' Y) := by
  rw [locatingPartition_def, locatingPartition_def, ← Set.image_comp, ← Set.image_comp]
  exact Set.image_congr fun u _ ↦ e.image_locatingClass X Y u

/-- Graph isomorphisms preserve subset locating power under direct image. -/
theorem Iso.locatingPower_image_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (A : Set V) : H.locatingPower (e '' A) = G.locatingPower A := by
  have hcompl : ((e : V → W) '' A)ᶜ = (e : V → W) '' Aᶜ := by
    ext w; obtain ⟨v, rfl⟩ := e.surjective w; simp [e.injective.eq_iff]
  rw [locatingPower_def, locatingPower_def, hcompl, ← e.image_locatingPartition,
    Set.ncard_image_of_injective _ (Set.image_injective.mpr e.injective)]

/-- For every subset `A`, `G.locatingPower A ≤ Aᶜ.ncard`. -/
theorem locatingPower_le_ncard_compl [Fintype V] (G : SimpleGraph V) (A : Set V) :
    G.locatingPower A ≤ Aᶜ.ncard :=
  (G.locatingPower_def A).trans_le (G.ncard_locatingPartition_le_ncard A Aᶜ)

/-- Because distinct classes have distinct neighborhood traces in `A`,
`G.locatingPower A ≤ 2 ^ A.ncard`. -/
theorem locatingPower_le_two_pow_ncard [Fintype V] (G : SimpleGraph V) (A : Set V) :
    G.locatingPower A ≤ 2 ^ A.ncard := by
  classical
  let τ : Set V → Set V := fun U ↦ if h : U.Nonempty then G.neighborSet h.some ∩ A else ∅
  rw [locatingPower_def, ← Set.ncard_powerset A]
  refine Set.ncard_le_ncard_of_injOn τ (fun U hU ↦ ?_) (fun U₁ hU₁ U₂ hU₂ heq ↦ ?_)
  · dsimp only [τ]; split_ifs; · exact Set.inter_subset_right
    exact Set.empty_subset _
  · have hne₁ : U₁.Nonempty := nonempty_of_mem_locatingPartition hU₁
    have hne₂ : U₂.Nonempty := nonempty_of_mem_locatingPartition hU₂
    simp only [τ, dite_eq_left hne₁, dite_eq_left hne₂] at heq
    have hu₁ : hne₁.some ∈ Aᶜ := subset_of_mem_locatingPartition hU₁ hne₁.some_mem
    rw [← locatingClass_eq_of_mem_of_mem_locatingPartition hU₁ hne₁.some_mem,
      ← locatingClass_eq_of_mem_of_mem_locatingPartition hU₂ hne₂.some_mem]
    exact (locatingClass_eq_iff hu₁).mpr (locatingRel_iff.mpr heq)

/-- The locating power of `Set.univ` is `0`. -/
@[simp]
theorem locatingPower_univ [Fintype V] (G : SimpleGraph V) :
    G.locatingPower Set.univ = 0 := by simp [locatingPower_def]

/-- `G.locatingPower A = 0` iff `A = Set.univ`. -/
@[simp]
theorem locatingPower_eq_zero_iff [Fintype V] {G : SimpleGraph V} {A : Set V} :
    G.locatingPower A = 0 ↔ A = Set.univ := by
  rw [locatingPower_def, Set.ncard_eq_zero, locatingPartition_eq_empty_iff, Set.compl_empty_iff]

/-- On a nonempty finite graph, the locating power of `∅` is `1`. -/
theorem locatingPower_empty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.locatingPower ∅ = 1 := by
  rw [locatingPower_def, Set.compl_empty, G.locatingPartition_empty_left Set.univ_nonempty,
    Set.ncard_singleton]

/-- `G.locatingPower A = Aᶜ.ncard` iff `A` is a locating set of `G`. -/
theorem locatingPower_eq_ncard_compl_iff_isLocatingSet [Fintype V] {G : SimpleGraph V}
    {A : Set V} : G.locatingPower A = Aᶜ.ncard ↔ G.IsLocatingSet A := by
  rw [locatingPower_def, locatingPartition_def, Set.ncard_image_iff, isLocatingSet_iff]
  exact forall₂_congr fun u hu ↦ forall₂_congr fun v _ ↦ by
    rw [locatingClass_eq_iff hu, locatingRel_iff]

/-- Every locating set `A` has maximum locating power `Aᶜ.ncard`. -/
theorem IsLocatingSet.locatingPower_eq [Fintype V] {G : SimpleGraph V} {A : Set V}
    (hA : G.IsLocatingSet A) : G.locatingPower A = Aᶜ.ncard :=
  locatingPower_eq_ncard_compl_iff_isLocatingSet.mpr hA

private lemma locatingPower_le_locatingPower_union_of_subset_class [Fintype V] {G : SimpleGraph V}
    {A U S : Set V} {v : V} (hU : U ∈ G.locatingPartition A Aᶜ) (hSU : S ⊆ U) (hv : v ∈ U)
    (hvS : v ∉ S) : G.locatingPower A ≤ G.locatingPower (A ∪ S) := by
  obtain ⟨R, hR, hRU⟩ := exists_isLocatingRepSet_inter_eq_singleton hU hv
  rw [locatingPower_def, ← hR.ncard_eq, locatingPower_def]
  have hR_sub : R ⊆ (A ∪ S)ᶜ := fun r hr hmem ↦ by
    rcases hmem with hrA | hrS; · exact hR.subset hr hrA
    have hrv : r = v := Set.mem_singleton_iff.mp (hRU ▸ ⟨hr, hSU hrS⟩)
    exact hvS (hrv ▸ hrS)
  refine Set.ncard_le_ncard_of_injOn (G.locatingClass (A ∪ S) (A ∪ S)ᶜ)
    (fun r hr ↦ locatingClass_mem_locatingPartition (hR_sub hr))
    fun r₁ hr₁ r₂ hr₂ heq ↦ by_contra fun hne ↦ ?_
  exact not_locatingRel_iff_distinguishes.mpr
    ((hR.distinguishes_of_ne hr₁ hr₂ hne).mono Set.subset_union_left)
    ((locatingClass_eq_iff (hR_sub hr₁)).mp heq)

private lemma locatingPower_compl_le_locatingPower_compl_sdiff_of_subset_class [Fintype V]
    {G : SimpleGraph V} {A U S : Set V} {v : V} (hU : U ∈ G.locatingPartition A Aᶜ) (hSU : S ⊆ U)
    (hv : v ∈ U) (hvS : v ∉ S) : G.locatingPower Aᶜ ≤ G.locatingPower (Aᶜ \ S) := by
  obtain ⟨R, hR⟩ := G.exists_isLocatingRepSet Aᶜ A
  have hpow : G.locatingPower Aᶜ = R.ncard := by
    rw [locatingPower_def, compl_compl, hR.ncard_eq]
  rw [hpow, locatingPower_def]
  have hR_sub : R ⊆ (Aᶜ \ S)ᶜ := fun a ha hmem ↦ hmem.1 (hR.subset ha)
  have hv_mem : v ∈ Aᶜ \ S := ⟨subset_of_mem_locatingPartition hU hv, hvS⟩
  refine Set.ncard_le_ncard_of_injOn (G.locatingClass (Aᶜ \ S) (Aᶜ \ S)ᶜ)
    (fun a ha ↦ locatingClass_mem_locatingPartition (hR_sub ha))
    fun a₁ ha₁ a₂ ha₂ heq ↦ by_contra fun hne ↦ ?_
  obtain ⟨w, hwAc, hw_adj⟩ := distinguishes_iff_exists.mp (hR.distinguishes_of_ne ha₁ ha₂ hne)
  have hdist : G.Distinguishes (Aᶜ \ S) a₁ a₂ := by
    rw [distinguishes_iff_exists]; by_cases hwS : w ∈ S
    · refine ⟨v, hv_mem, ?_⟩
      have hrel := locatingRel_of_mem_of_mem_locatingPartition hU (hSU hwS) hv
      rw [locatingRel_iff] at hrel
      have h1 := Set.ext_iff.mp hrel a₁; have h2 := Set.ext_iff.mp hrel a₂
      simp only [Set.mem_inter_iff, mem_neighborSet, hR.subset ha₁, hR.subset ha₂, and_true]
        at h1 h2
      rwa [← h1, ← h2]
    · exact ⟨w, ⟨hwAc, hwS⟩, hw_adj⟩
  exact not_locatingRel_iff_distinguishes.mpr hdist ((locatingClass_eq_iff (hR_sub ha₁)).mp heq)

/-- **Thinning monotonicity (union form)**: moving all but one vertex `u` of an equivalence class
`U ∈ G.locatingPartition A Aᶜ` from `Aᶜ` into `A` does not decrease locating power. -/
theorem locatingPower_le_locatingPower_union_sdiff_singleton [Fintype V] {G : SimpleGraph V}
    {A U : Set V} {u : V} (hU : U ∈ G.locatingPartition A Aᶜ) (hu : u ∈ U) :
    G.locatingPower A ≤ G.locatingPower (A ∪ (U \ {u})) :=
  locatingPower_le_locatingPower_union_of_subset_class hU Set.sdiff_subset hu (by simp)

/-- **Thinning monotonicity (complement form)**: deleting `U \ {u}` from `Aᶜ` for any class
`U ∈ G.locatingPartition A Aᶜ` and `u ∈ U` does not decrease the locating power of `Aᶜ`. -/
theorem locatingPower_compl_le_locatingPower_compl_sdiff [Fintype V] {G : SimpleGraph V}
    {A U : Set V} {u : V} (hU : U ∈ G.locatingPartition A Aᶜ) (hu : u ∈ U) :
    G.locatingPower Aᶜ ≤ G.locatingPower (Aᶜ \ (U \ {u})) :=
  locatingPower_compl_le_locatingPower_compl_sdiff_of_subset_class hU Set.sdiff_subset hu (by simp)

/-- Inserting a single vertex `u` from a nontrivial class `U ∈ G.nontrivialLocatingClasses A Aᶜ`
into `A` does not decrease `G.locatingPower A`. -/
theorem locatingPower_le_locatingPower_insert_of_mem_nontrivial [Fintype V] {G : SimpleGraph V}
    {A U : Set V} {u : V} (hU : U ∈ G.nontrivialLocatingClasses A Aᶜ) (hu : u ∈ U) :
    G.locatingPower A ≤ G.locatingPower (insert u A) := by
  rw [mem_nontrivialLocatingClasses_iff] at hU
  obtain ⟨v, hv, hvu⟩ := hU.2.exists_ne u
  have hle := locatingPower_le_locatingPower_union_of_subset_class hU.1
    (Set.singleton_subset_iff.mpr hu) hv (Set.notMem_singleton_iff.mpr hvu)
  rwa [Set.union_singleton] at hle

/-- Deleting a single vertex `u` belonging to a nontrivial class
`U ∈ G.nontrivialLocatingClasses A Aᶜ` from `Aᶜ` does not decrease `G.locatingPower Aᶜ`. -/
theorem locatingPower_compl_le_locatingPower_compl_sdiff_singleton_of_mem_nontrivial [Fintype V]
    {G : SimpleGraph V} {A U : Set V} {u : V}
    (hU : U ∈ G.nontrivialLocatingClasses A Aᶜ) (hu : u ∈ U) :
    G.locatingPower Aᶜ ≤ G.locatingPower (Aᶜ \ {u}) := by
  rw [mem_nontrivialLocatingClasses_iff] at hU
  obtain ⟨v, hv, hvu⟩ := hU.2.exists_ne u
  exact locatingPower_compl_le_locatingPower_compl_sdiff_of_subset_class hU.1
    (Set.singleton_subset_iff.mpr hu) hv (Set.notMem_singleton_iff.mpr hvu)

/-- For any set of representatives `R` of `G.locatingPartition A Aᶜ`, its complement `Rᶜ` is a
locating set of `G`. -/
theorem IsLocatingRepSet.isLocatingSet_compl {G : SimpleGraph V} {A R : Set V}
    (hR : G.IsLocatingRepSet A Aᶜ R) : G.IsLocatingSet Rᶜ := by
  rw [isLocatingSet_iff_distinguishes]; intro r₁ hr₁ r₂ hr₂ hne
  rw [Set.mem_compl_iff, not_not] at hr₁ hr₂
  exact (hR.distinguishes_of_ne hr₁ hr₂ hne).mono (Set.subset_compl_comm.mp hR.subset)

/-- For any set of representatives `R` of `G.locatingPartition A Aᶜ`,
`G.locatingPower Rᶜ = G.locatingPower A`. -/
theorem IsLocatingRepSet.locatingPower_compl_eq [Fintype V] {G : SimpleGraph V} {A R : Set V}
    (hR : G.IsLocatingRepSet A Aᶜ R) : G.locatingPower Rᶜ = G.locatingPower A := by
  rw [hR.isLocatingSet_compl.locatingPower_eq, compl_compl, hR.ncard_eq, locatingPower_def]

/-- Replacing `Aᶜ` by any set of representatives `R` of `G.locatingPartition A Aᶜ` does not
decrease locating power: `G.locatingPower Aᶜ ≤ G.locatingPower R`. -/
theorem IsLocatingRepSet.locatingPower_compl_le_locatingPower [Fintype V] {G : SimpleGraph V}
    {A R : Set V} (hR : G.IsLocatingRepSet A Aᶜ R) : G.locatingPower Aᶜ ≤ G.locatingPower R := by
  obtain ⟨R_A, hR_A⟩ := G.exists_isLocatingRepSet Aᶜ A
  have hpow : G.locatingPower Aᶜ = R_A.ncard := by
    rw [locatingPower_def, compl_compl, hR_A.ncard_eq]
  rw [hpow, locatingPower_def]
  have hsub : R_A ⊆ Rᶜ := hR_A.subset.trans (Set.subset_compl_comm.mp hR.subset)
  refine Set.ncard_le_ncard_of_injOn (G.locatingClass R Rᶜ)
    (fun a ha ↦ locatingClass_mem_locatingPartition (hsub ha))
    fun a₁ ha₁ a₂ ha₂ heq ↦ by_contra fun hne ↦ ?_
  obtain ⟨w, hwAc, hw_adj⟩ := distinguishes_iff_exists.mp (hR_A.distinguishes_of_ne ha₁ ha₂ hne)
  obtain ⟨r, hrR, hrw⟩ := hR.exists_mem_locatingRel hwAc
  rw [locatingRel_iff] at hrw
  have h1 := Set.ext_iff.mp hrw a₁; have h2 := Set.ext_iff.mp hrw a₂
  simp only [Set.mem_inter_iff, mem_neighborSet, hR_A.subset ha₁, hR_A.subset ha₂, and_true]
    at h1 h2
  exact not_locatingRel_iff_distinguishes.mpr
    (distinguishes_iff_exists.mpr ⟨r, hrR, by rwa [h1, h2]⟩)
    ((locatingClass_eq_iff (hsub ha₁)).mp heq)

end LocatingPower

/-! ### 2. Greedy Class Separation -/

section GreedySeparation

variable {V : Type*}

private lemma greedy_separation_step [Finite V] {G : SimpleGraph V} {A B Z₀ : Set V}
    (hlt : (G.locatingPartition Z₀ B).ncard < (G.locatingPartition A B).ncard) :
    ∃ a ∈ A, a ∉ Z₀ ∧
      (G.locatingPartition Z₀ B).ncard < (G.locatingPartition (insert a Z₀) B).ncard := by
  classical
  let π : Set V → Set V := fun U ↦ if h : U.Nonempty then G.locatingClass Z₀ B h.some else ∅
  have hπ_maps : ∀ U ∈ G.locatingPartition A B, π U ∈ G.locatingPartition Z₀ B := fun U hU ↦ by
    have hne := nonempty_of_mem_locatingPartition hU
    simpa only [π, dite_eq_left hne] using
      locatingClass_mem_locatingPartition (subset_of_mem_locatingPartition hU hne.some_mem)
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_ne, hπ_eq⟩ :=
    Set.exists_ne_map_eq_of_ncard_lt_of_maps_to hlt hπ_maps
  have hne₁ := nonempty_of_mem_locatingPartition hU₁
  have hne₂ := nonempty_of_mem_locatingPartition hU₂
  set u₁ := hne₁.some; set u₂ := hne₂.some
  have hu₁B : u₁ ∈ B := subset_of_mem_locatingPartition hU₁ hne₁.some_mem
  have hu₂B : u₂ ∈ B := subset_of_mem_locatingPartition hU₂ hne₂.some_mem
  have hnot_relA : ¬ G.locatingRel A u₁ u₂ := fun hrel ↦ hU_ne <| by
    rw [← locatingClass_eq_of_mem_of_mem_locatingPartition hU₁ hne₁.some_mem,
      ← locatingClass_eq_of_mem_of_mem_locatingPartition hU₂ hne₂.some_mem]
    exact (locatingClass_eq_iff hu₁B).mpr hrel
  obtain ⟨a, haA, hadj⟩ :=
    distinguishes_iff_exists.mp (not_locatingRel_iff_distinguishes.mp hnot_relA)
  simp only [π, dite_eq_left hne₁, dite_eq_left hne₂] at hπ_eq
  have hrelZ₀ : G.locatingRel Z₀ u₁ u₂ := (locatingClass_eq_iff hu₁B).mp hπ_eq
  have haZ₀ : a ∉ Z₀ := fun haZ₀ ↦
    not_locatingRel_iff_distinguishes.mpr (distinguishes_iff_exists.mpr ⟨a, haZ₀, hadj⟩) hrelZ₀
  refine ⟨a, haA, haZ₀, lt_of_le_of_ne
    (ncard_locatingPartition_mono_left (Set.subset_insert a Z₀) B) fun heq ↦ ?_⟩
  have hpart := locatingPartition_eq_of_subset_of_ncard_eq (Set.subset_insert a Z₀) heq
  have hclass : G.locatingClass Z₀ B u₂ = G.locatingClass (insert a Z₀) B u₂ :=
    locatingClass_eq_of_mem_of_mem_locatingPartition
      (hpart ▸ locatingClass_mem_locatingPartition hu₂B) (mem_locatingClass_self hu₂B)
  have hu₁_mem : u₁ ∈ G.locatingClass (insert a Z₀) B u₂ :=
    hclass ▸ mem_locatingClass_iff.mpr ⟨hu₁B, hrelZ₀⟩
  exact not_locatingRel_iff_distinguishes.mpr
    (distinguishes_iff_exists.mpr ⟨a, Set.mem_insert a Z₀, hadj⟩)
    (mem_locatingClass_iff.mp hu₁_mem).2

private lemma greedy_separation_aux [Finite V] (G : SimpleGraph V) (A B : Set V) :
    ∀ (d : ℕ) (Z₀ : Set V), Z₀ ⊆ A →
      Z₀.ncard + 1 ≤ (G.locatingPartition Z₀ B).ncard →
      (G.locatingPartition A B).ncard - (G.locatingPartition Z₀ B).ncard ≤ d →
      ∃ Z ⊆ A, Z.ncard ≤ (G.locatingPartition A B).ncard - 1 ∧
        G.locatingPartition Z B = G.locatingPartition A B
  | 0, Z₀, hZ₀A, hZ₀_card, hd => by
    have hle := ncard_locatingPartition_mono_left (G := G) hZ₀A B
    have heq : (G.locatingPartition Z₀ B).ncard = (G.locatingPartition A B).ncard := by omega
    exact ⟨Z₀, hZ₀A, by omega, locatingPartition_eq_of_subset_of_ncard_eq hZ₀A heq⟩
  | d + 1, Z₀, hZ₀A, hZ₀_card, hd => by
    have hle := ncard_locatingPartition_mono_left (G := G) hZ₀A B
    by_cases heq : (G.locatingPartition Z₀ B).ncard = (G.locatingPartition A B).ncard
    · exact ⟨Z₀, hZ₀A, by omega, locatingPartition_eq_of_subset_of_ncard_eq hZ₀A heq⟩
    · obtain ⟨a, haA, haZ₀, hlt_ins⟩ := greedy_separation_step (lt_of_le_of_ne hle heq)
      have hcard_ins : (insert a Z₀).ncard = Z₀.ncard + 1 := Set.ncard_insert_of_notMem haZ₀
      exact greedy_separation_aux G A B d (insert a Z₀) (Set.insert_subset haA hZ₀A)
        (by omega) (by omega)

/-- **Greedy class separation**: for any subsets `A, B ⊆ V` on a finite vertex type, there exists
`Z ⊆ A` with `Z.ncard ≤ (G.locatingPartition A B).ncard - 1` inducing the exact same partition of
`B` as `A`. -/
theorem exists_subset_ncard_le_pred_locatingPartition_eq [Finite V] (G : SimpleGraph V)
    (A B : Set V) :
    ∃ Z ⊆ A, Z.ncard ≤ (G.locatingPartition A B).ncard - 1 ∧
      G.locatingPartition Z B = G.locatingPartition A B := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · exact ⟨∅, Set.empty_subset A, by simp, by simp⟩
  · have h₀ : (G.locatingPartition ∅ B).ncard = 1 := by
      rw [G.locatingPartition_empty_left hB, Set.ncard_singleton]
    exact greedy_separation_aux G A B
      ((G.locatingPartition A B).ncard - (G.locatingPartition ∅ B).ncard)
      ∅ (Set.empty_subset A) (by simp [h₀]) le_rfl

/-- Integer-form greedy class separation when `B` is nonempty (avoiding `ℕ`-subtraction truncation
at `0`): there exists `Z ⊆ A` with `(Z.ncard : ℤ) ≤ (G.locatingPartition A B).ncard - 1` and
`G.locatingPartition Z B = G.locatingPartition A B`. -/
theorem exists_subset_zcard_le_pred_locatingPartition_eq [Finite V] (G : SimpleGraph V)
    (A : Set V) {B : Set V} (hB : B.Nonempty) :
    ∃ Z ⊆ A, (Z.ncard : ℤ) ≤ ((G.locatingPartition A B).ncard : ℤ) - 1 ∧
      G.locatingPartition Z B = G.locatingPartition A B := by
  obtain ⟨Z, hZA, hcard, hpart⟩ := G.exists_subset_ncard_le_pred_locatingPartition_eq A B
  have hpos : 0 < (G.locatingPartition A B).ncard :=
    (Set.ncard_pos).mpr (locatingPartition_nonempty_iff.mpr hB)
  exact ⟨Z, hZA, by omega, hpart⟩

/-- Concrete witness on `pathGraph 4`: `A = {0, 1}` partitions `B = {2, 3}` into `2` classes, and
the `1`-element subset `Z = {1} ⊆ A` (`|Z| = 1 = 2 - 1`) induces the exact same partition. -/
theorem locatingPartition_pathGraph_four_example :
    ((pathGraph 4).locatingPartition ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4))).ncard = 2 ∧
      ({1} : Set (Fin 4)).ncard = 1 ∧
      ({1} : Set (Fin 4)) ⊆ ({0, 1} : Set (Fin 4)) ∧
      (pathGraph 4).locatingPartition ({1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) =
        (pathGraph 4).locatingPartition ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) := by
  have hinter : ∀ u ∈ ({2, 3} : Set (Fin 4)),
      (pathGraph 4).neighborSet u ∩ ({0, 1} : Set (Fin 4)) =
        (pathGraph 4).neighborSet u ∩ ({1} : Set (Fin 4)) := fun u hu ↦ by
    have h0u : (0 : Fin 4) ∉ (pathGraph 4).neighborSet u := by
      rcases hu with rfl | rfl <;> simp [pathGraph_adj]
    ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, h01⟩ ↦ ⟨hz, h01.resolve_left fun h0 ↦ h0u (h0 ▸ hz)⟩,
      fun ⟨hz, h1⟩ ↦ ⟨hz, Or.inr h1⟩⟩
  have hpart : (pathGraph 4).locatingPartition ({1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) =
      (pathGraph 4).locatingPartition ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) := by
    rw [locatingPartition_def, locatingPartition_def]
    refine Set.image_congr fun y hy ↦ Set.ext fun w ↦ ?_
    simp only [mem_locatingClass_iff]
    exact and_congr_right fun hw ↦ by simp only [locatingRel_iff, hinter w hw, hinter y hy]
  have hinj : Set.InjOn
      ((pathGraph 4).locatingClass ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)))
      ({2, 3} : Set (Fin 4)) := fun u hu v hv heq ↦ by
    have hrel := (locatingClass_eq_iff hu).mp heq
    rw [locatingRel_iff] at hrel
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact absurd (Set.ext_iff.mp hrel 1) (by simp [pathGraph_adj])
    · exact absurd (Set.ext_iff.mp hrel 1) (by simp [pathGraph_adj])
    · rfl
  refine ⟨?_, Set.ncard_singleton 1, by simp, hpart⟩
  rw [locatingPartition_def, hinj.ncard_image, Set.ncard_pair (by decide)]

end GreedySeparation

/-! ### 3. Singleton Locating Powers and `Finpartition` Sums -/

section SingletonAndFinpartition

variable {V : Type*}

/-- On a finite graph of order `|V| ≥ 2`, a singleton `{v}` has locating power `1` if
`G.degree v ∈ {0, |V| - 1}` and `2` otherwise. -/
theorem locatingPower_singleton [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (v : V) :
    G.locatingPower {v} =
      if G.degree v = 0 ∨ G.degree v = Fintype.card V - 1 then 1 else 2 := by
  classical
  let U₁ : Set V := G.neighborSet v
  let U₀ : Set V := ({v} : Set V)ᶜ \ U₁
  have hU₁_sub : U₁ ⊆ ({v} : Set V)ᶜ := fun w hw h ↦ G.ne_of_adj hw h.symm
  have hclass_pos : ∀ {u}, u ∈ U₁ → G.locatingClass {v} {v}ᶜ u = U₁ := fun {u} hu ↦ by
    ext w; simp only [mem_locatingClass_iff, locatingRel_iff]
    refine ⟨fun ⟨_, heq⟩ ↦ G.adj_symm ((Set.ext_iff.mp heq v).mpr ⟨G.adj_symm hu, rfl⟩).1,
      fun hw ↦ ⟨hU₁_sub hw, Set.ext fun z ↦ ?_⟩⟩
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_neighborSet]
    exact ⟨fun ⟨_, hzv⟩ ↦ ⟨hzv ▸ G.adj_symm hu, hzv⟩,
      fun ⟨_, hzv⟩ ↦ ⟨hzv ▸ G.adj_symm hw, hzv⟩⟩
  have hclass_neg : ∀ {u}, u ∈ U₀ → G.locatingClass {v} {v}ᶜ u = U₀ := fun {u} hu ↦ by
    ext w; simp only [mem_locatingClass_iff, locatingRel_iff, U₀, Set.mem_sdiff, U₁]
    refine ⟨fun ⟨hwv, heq⟩ ↦ ⟨hwv, fun hw_adj ↦ hu.2
        (G.adj_symm ((Set.ext_iff.mp heq v).mp ⟨G.adj_symm hw_adj, rfl⟩).1)⟩,
      fun ⟨hwv, hw_nadj⟩ ↦ ⟨hwv, Set.ext fun z ↦ ?_⟩⟩
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_neighborSet]
    exact ⟨fun ⟨hz_adj, hzv⟩ ↦ absurd (G.adj_symm (hzv ▸ hz_adj)) hw_nadj,
      fun ⟨hz_adj, hzv⟩ ↦ absurd (G.adj_symm (hzv ▸ hz_adj)) hu.2⟩
  have hU₁_card : U₁.ncard = G.degree v := by
    have hcoe : U₁ = (G.neighborFinset v : Set V) := (G.coe_neighborFinset v).symm
    rw [hcoe, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]
  have hcompl_card : ({v} : Set V)ᶜ.ncard = Fintype.card V - 1 := by
    rw [Set.ncard_compl, Nat.card_eq_fintype_card, Set.ncard_singleton]
  have hU₀_card : U₀.ncard = (Fintype.card V - 1) - G.degree v := by
    rw [Set.ncard_sdiff hU₁_sub, hcompl_card, hU₁_card]
  have hdeg_lt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  split_ifs with hdeg
  · rcases hdeg with hd0 | hd1
    · have hU₀_eq : U₀ = ({v} : Set V)ᶜ := by
        simp [U₀, (Set.ncard_eq_zero).mp (hU₁_card.trans hd0)]
      obtain ⟨u₀, hu₀⟩ : ({v} : Set V)ᶜ.Nonempty := (Set.ncard_pos).mp (by omega)
      have hpart : G.locatingPartition {v} {v}ᶜ = {U₀} := by
        ext W; simp only [mem_locatingPartition_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨u, hu, hWu⟩ ↦ hWu.symm.trans (hclass_neg (hU₀_eq ▸ hu)),
          fun hW ↦ ⟨u₀, hu₀, hW ▸ hclass_neg (hU₀_eq ▸ hu₀)⟩⟩
      rw [locatingPower_def, hpart, Set.ncard_singleton]
    · have hsub_rev : ({v} : Set V)ᶜ ⊆ U₁ :=
        Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (s := U₀)).mp (by omega))
      obtain ⟨u₁, hu₁⟩ : U₁.Nonempty := (Set.ncard_pos).mp (by omega)
      have hpart : G.locatingPartition {v} {v}ᶜ = {U₁} := by
        ext W; simp only [mem_locatingPartition_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨u, hu, hWu⟩ ↦ hWu.symm.trans (hclass_pos (hsub_rev hu)),
          fun hW ↦ ⟨u₁, hU₁_sub hu₁, hW ▸ hclass_pos hu₁⟩⟩
      rw [locatingPower_def, hpart, Set.ncard_singleton]
  · obtain ⟨u₁, hu₁⟩ : U₁.Nonempty := (Set.ncard_pos).mp (by omega)
    obtain ⟨u₀, hu₀⟩ : U₀.Nonempty := (Set.ncard_pos).mp (by omega)
    have hpart : G.locatingPartition {v} {v}ᶜ = {U₁, U₀} := by
      ext W; simp only [mem_locatingPartition_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨u, hu, hWu⟩ ↦ ?_, ?_⟩
      · by_cases huU₁ : u ∈ U₁
        · exact Or.inl (hWu.symm.trans (hclass_pos huU₁))
        · exact Or.inr (hWu.symm.trans (hclass_neg ⟨hu, huU₁⟩))
      · rintro (rfl | rfl); · exact ⟨u₁, hU₁_sub hu₁, hclass_pos hu₁⟩
        exact ⟨u₀, hu₀.1, hclass_neg hu₀⟩
    rw [locatingPower_def, hpart, Set.ncard_pair (fun heq ↦ (heq ▸ hu₁).2 hu₁)]

/-- The **locating power of a finite partition** $\mathcal{P}$ of `Finset.univ`:
$s_G(\mathcal{P}) = \sum_{A \in \mathcal{P}} s_G(A)$. -/
noncomputable def finpartitionLocatingPower [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) : ℕ :=
  ∑ A ∈ P.parts, G.locatingPower (A : Set V)

theorem finpartitionLocatingPower_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    G.finpartitionLocatingPower P = ∑ A ∈ P.parts, G.locatingPower (A : Set V) := by rfl

private lemma sum_ncard_compl_parts [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Finpartition (Finset.univ : Finset V)) :
    ∑ A ∈ P.parts, (A : Set V)ᶜ.ncard = (P.parts.card - 1) * Fintype.card V := by
  have h1 : ∀ A ∈ P.parts, (A : Set V)ᶜ.ncard + A.card = Fintype.card V := fun A _ ↦ by
    have h := Set.ncard_compl_add_ncard (A : Set V)
    rwa [Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h
  have hsum : (∑ A ∈ P.parts, (A : Set V)ᶜ.ncard) + ∑ A ∈ P.parts, A.card =
      P.parts.card * Fintype.card V := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  have hcards : ∑ A ∈ P.parts, A.card = Fintype.card V :=
    P.sum_card_parts.trans Finset.card_univ
  have hpos : 1 ≤ P.parts.card :=
    Finset.one_le_card.mpr (P.parts_nonempty Finset.univ_nonempty.ne_empty)
  have hmul : (P.parts.card - 1) * Fintype.card V + Fintype.card V =
      P.parts.card * Fintype.card V := by
    rw [← add_one_mul, Nat.sub_add_cancel hpos]
  omega

/-- For any finite partition `P` of `V` into `k = P.parts.card` nonempty parts,
`G.finpartitionLocatingPower P ≤ (k - 1) * |V|`. -/
theorem finpartitionLocatingPower_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    G.finpartitionLocatingPower P ≤ (P.parts.card - 1) * Fintype.card V := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [finpartitionLocatingPower_def,
      Finpartition.parts_eq_empty_iff.mpr (Finset.univ_eq_empty_iff.mpr ‹IsEmpty V›)]
  · rw [finpartitionLocatingPower_def, ← sum_ncard_compl_parts P]
    exact Finset.sum_le_sum fun A _ ↦ G.locatingPower_le_ncard_compl (A : Set V)

/-- On a nonempty finite graph, `G.finpartitionLocatingPower P = (P.parts.card - 1) * |V|` iff
every part of `P` is a locating set of `G`. -/
theorem finpartitionLocatingPower_eq_iff_forall_isLocatingSet [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {P : Finpartition (Finset.univ : Finset V)} :
    G.finpartitionLocatingPower P = (P.parts.card - 1) * Fintype.card V ↔
      ∀ A ∈ P.parts, G.IsLocatingSet (A : Set V) := by
  rw [finpartitionLocatingPower_def, ← sum_ncard_compl_parts P,
    Finset.sum_eq_sum_iff_of_le (f := fun A : Finset V ↦ G.locatingPower (A : Set V))
      (g := fun A : Finset V ↦ (A : Set V)ᶜ.ncard)
      fun A _ ↦ G.locatingPower_le_ncard_compl (A : Set V)]
  exact forall₂_congr fun A _ ↦ locatingPower_eq_ncard_compl_iff_isLocatingSet

/-- A finite partition `P` of `Finset.univ` with `|V|` parts must be the discrete singleton
partition `⊥`. -/
theorem finpartition_eq_bot_of_card_parts_eq [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} (h : P.parts.card = Fintype.card V) :
    P = ⊥ := by
  have hsum : ∑ _A ∈ P.parts, 1 = ∑ A ∈ P.parts, A.card := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, h, P.sum_card_parts, Finset.card_univ]
  have hone : ∀ A ∈ P.parts, A.card = 1 := fun A hA ↦
    ((Finset.sum_eq_sum_iff_of_le fun B hB ↦
      Finset.one_le_card.mpr (P.nonempty_of_mem_parts hB)).mp hsum A hA).symm
  ext A; rw [Finpartition.mem_bot_iff]; refine ⟨fun hA ↦ ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hone A hA); exact ⟨v, Finset.mem_univ v, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨B, hB, hvB⟩ := P.exists_mem hv
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (hone B hB)
    rwa [Finset.mem_singleton.mp hvB]

/-- On a finite graph of order `|V| ≥ 2`, the locating power of the singleton partition `⊥` equals
`2 * |V|` minus the number of vertices of extremal degree `0` or `|V| - 1`. -/
theorem finpartitionLocatingPower_bot [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    G.finpartitionLocatingPower ⊥ =
      2 * Fintype.card V -
        #(Finset.univ.filter fun v : V ↦ G.degree v = 0 ∨ G.degree v = Fintype.card V - 1) := by
  rw [finpartitionLocatingPower_def, Finpartition.parts_bot, Finset.sum_map]
  let p : V → Prop := fun v ↦ G.degree v = 0 ∨ G.degree v = Fintype.card V - 1
  have hfun : ∀ v : V, G.locatingPower ((({v} : Finset V) : Set V)) = if p v then 1 else 2 :=
    fun v ↦ by simpa only [Finset.coe_singleton, p] using G.locatingPower_singleton hn v
  simp_rw [Function.Embedding.coeFn_mk, hfun]
  change ∑ v : V, (if p v then 1 else 2) = 2 * Fintype.card V - #(Finset.univ.filter p)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have hs1 : ∑ x ∈ Finset.univ.filter p, (if p x then 1 else 2) = #(Finset.univ.filter p) := by
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_left (Finset.mem_filter.mp hx).2,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hs2 : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ p x), (if p x then 1 else 2) =
      2 * #(Finset.univ.filter (fun x ↦ ¬ p x)) := by
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_filter.mp hx).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have htot : #(Finset.univ.filter p) + #(Finset.univ.filter (fun x ↦ ¬ p x)) =
      Fintype.card V := by
    simpa [Finset.sum_const, smul_eq_mul, mul_one] using
      Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) p (fun _ ↦ (1 : ℕ))
  rw [hs1, hs2]; omega

/-- In a twin-free graph of order `|V| ≥ 2`, the singleton partition `⊥` has locating power in
`{2 * |V| - 1, 2 * |V|}`. -/
theorem IsTwinFreeGraph.two_mul_card_sub_one_le_finpartitionLocatingPower_bot
    [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTwinFreeGraph) (hn : 2 ≤ Fintype.card V) :
    2 * Fintype.card V - 1 ≤ G.finpartitionLocatingPower ⊥ ∧
      G.finpartitionLocatingPower ⊥ ≤ 2 * Fintype.card V := by
  classical
  rw [G.finpartitionLocatingPower_bot hn]
  have hle := hG.card_filter_degree_zero_or_pred_le_one hn; omega

/-- Every `4`-vertex twin-free graph has singleton-partition locating power `8`. -/
theorem IsTwinFreeGraph.finpartitionLocatingPower_bot_eq_eight_of_card_eq_four
    [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTwinFreeGraph) (hcard : Fintype.card V = 4) :
    G.finpartitionLocatingPower ⊥ = 8 := by
  classical
  rw [G.finpartitionLocatingPower_bot (by omega),
    hG.card_filter_degree_zero_or_pred_eq_zero_of_card_eq_four hcard, hcard]

end SingletonAndFinpartition

end SimpleGraph
