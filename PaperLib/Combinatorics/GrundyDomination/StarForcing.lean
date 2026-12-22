module

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Star Forcing, Bipartite Splits, and Induced Subgraph Bounds

Reusable foundations for the star (skew zero) forcing process on simple graphs, sequential forcing
chains spanning the zero forcing closure, bipartite decomposition bounds under minimum degree at
least two, and chronological induced-subgraph forcing bounds.

## Main declarations

- **Star forcing process**: `SimpleGraph.StarForces`,
  `SimpleGraph.starForces_iff_neighborSet_sdiff_eq_singleton`,
  `SimpleGraph.StarForces.of_zeroForces`, `SimpleGraph.starForcingStep`,
  `SimpleGraph.starForcingStep_empty_of_two_le_degree`, `SimpleGraph.starClosure`,
  `SimpleGraph.zeroForcingClosure_subset_starClosure`,
  `SimpleGraph.starForcingStep_iterate_natCard_eq_starClosure`,
  `SimpleGraph.starForcingStep_starClosure`, `SimpleGraph.starClosure_idem`,
  `SimpleGraph.starForcingStep_eq_self_iff_starClosure_eq`, and `SimpleGraph.Iso` invariance.
- **Closure-spanning forcing chains**: `SimpleGraph.exists_isForcingSeq_zeroForcingClosure`.
- **Bipartite split bounds**: `SimpleGraph.starClosure_subset_of_bipartite`,
  `SimpleGraph.starClosure_eq_starClosure_inter_union_bipartite`,
  `SimpleGraph.zeroForcingClosure_subset_starClosure_union_bipartite`, and bridges via
  `SimpleGraph.Coloring Bool` and vertex bipartitions.
- **Induced-subgraph forcing bounds**: `SimpleGraph.zeroForcingClosure_inter_induce_subset`,
  `SimpleGraph.zeroForcingClosure_inter_subset_induce`,
  `SimpleGraph.zeroForcingClosure_inter_subset_induce_of_adj`, and
  `SimpleGraph.isZeroForcingSet_induce_of_isForcingSeq`.
- **Finite witnesses**: concrete evaluations on `pathGraph 3` and `cycleGraph 4`.

## References

* Beth Bjorkman, Sean English, Johnathan Koch, *Cost-Benefit Analysis for PMU Placement in Power
  Grids*, arXiv:2601.19775 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Star (Skew Zero) Forcing Process -/

section StarForcing

variable {V W : Type*}

/-- Vertex `u` **star-forces** (or **skew zero-forces**) `v` in `G` with respect to the
currently colored set `B` if `v ∉ B`, `u` is adjacent to `v`, and `v` is the unique neighbor of
`u` outside `B`. Unlike `SimpleGraph.ZeroForces`, `u` is not required to belong to `B`. -/
def StarForces (G : SimpleGraph V) (B : Set V) (u v : V) : Prop :=
  v ∉ B ∧ G.Adj u v ∧ ∀ w, G.Adj u w → w ∉ B → w = v

lemma starForces_def (G : SimpleGraph V) (B : Set V) (u v : V) :
    G.StarForces B u v = (v ∉ B ∧ G.Adj u v ∧ ∀ w, G.Adj u w → w ∉ B → w = v) := by rfl

@[simp, grind =]
lemma starForces_iff (G : SimpleGraph V) (B : Set V) (u v : V) :
    G.StarForces B u v ↔ v ∉ B ∧ G.Adj u v ∧ ∀ w, G.Adj u w → w ∉ B → w = v := Iff.rfl

/-- Every zero forcing move is a star forcing move. -/
lemma StarForces.of_zeroForces {G : SimpleGraph V} {B : Set V} {u v : V}
    (h : G.ZeroForces B u v) : G.StarForces B u v := by
  rw [zeroForces_iff] at h
  exact (starForces_iff G B u v).mpr ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Vertex `u` zero-forces `v` from `B` iff `u ∈ B` and `u` star-forces `v` from `B`. -/
lemma zeroForces_iff_mem_and_starForces (G : SimpleGraph V) (B : Set V) (u v : V) :
    G.ZeroForces B u v ↔ u ∈ B ∧ G.StarForces B u v := by
  simp only [zeroForces_iff, starForces_iff]

/-- Vertex `u` star-forces `v` from `B` iff `N(u) \ B = {v}`. -/
theorem starForces_iff_neighborSet_sdiff_eq_singleton (G : SimpleGraph V) (B : Set V) (u v : V) :
    G.StarForces B u v ↔ G.neighborSet u \ B = {v} := by
  rw [starForces_iff]
  refine ⟨fun ⟨hv, hadj, huniq⟩ ↦ Set.ext fun w ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨fun ⟨haw, hwB⟩ ↦ huniq w haw hwB, fun h ↦ h ▸ ⟨hadj, hv⟩⟩
  · have hvmem : v ∈ G.neighborSet u \ B := heq.symm ▸ Set.mem_singleton v
    exact ⟨hvmem.2, hvmem.1, fun w haw hwB ↦ Set.mem_singleton_iff.mp (heq ▸ ⟨haw, hwB⟩)⟩

/-- A vertex `u` can star-force at most one target vertex with respect to `B`. -/
lemma StarForces.unique_target {G : SimpleGraph V} {B : Set V} {u v w : V}
    (hv : G.StarForces B u v) (hw : G.StarForces B u w) : v = w := by
  rw [starForces_iff] at hv hw
  exact hw.2.2 v hv.2.1 hv.1

/-- Star forcing is invariant under graph isomorphisms. -/
lemma Iso.starForces_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (B : Set V) (u v : V) : H.StarForces (e '' B) (e u) (e v) ↔ G.StarForces B u v := by
  simp only [SimpleGraph.starForces_iff, e.injective.mem_set_image, e.map_adj_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · exact fun h w haw hwB ↦
      e.injective <| h (e w) (e.map_adj_iff.mpr haw) (by simpa [e.injective.mem_set_image])
  · intro h w' haw' hw'B
    obtain ⟨w, rfl⟩ := e.surjective w'
    exact congrArg e <| h w (e.map_adj_iff.mp haw')
      (by simpa [e.injective.mem_set_image] using hw'B)

/-- One synchronous round of the star forcing color-change rule from `B` in `G`. -/
def starForcingStep (G : SimpleGraph V) (B : Set V) : Set V :=
  B ∪ {v : V | ∃ u, G.StarForces B u v}

lemma starForcingStep_def (G : SimpleGraph V) (B : Set V) :
    G.starForcingStep B = B ∪ {v : V | ∃ u, G.StarForces B u v} := by rfl

@[simp, grind =]
lemma mem_starForcingStep (G : SimpleGraph V) (B : Set V) (v : V) :
    v ∈ G.starForcingStep B ↔ v ∈ B ∨ ∃ u, G.StarForces B u v := by
  rw [starForcingStep_def]; rfl

/-- Any set `B` is contained in its star forcing step `G.starForcingStep B`. -/
lemma subset_starForcingStep (G : SimpleGraph V) (B : Set V) : B ⊆ G.starForcingStep B :=
  fun _ hv ↦ (mem_starForcingStep G B _).mpr (Or.inl hv)

/-- The star forcing step operator is monotone under set inclusion. -/
lemma starForcingStep_mono {G : SimpleGraph V} {B C : Set V} (hBC : B ⊆ C) :
    G.starForcingStep B ⊆ G.starForcingStep C := by
  intro v hv
  rw [mem_starForcingStep] at hv ⊢
  refine hv.elim (fun h ↦ Or.inl (hBC h)) fun ⟨u, hu⟩ ↦ ?_
  rw [starForces_iff] at hu
  exact (em (v ∈ C)).imp_right fun hvC ↦
    ⟨u, (starForces_iff G C u v).mpr
      ⟨hvC, hu.2.1, fun w haw hwC ↦ hu.2.2 w haw fun hwB ↦ hwC (hBC hwB)⟩⟩

/-- One round of zero forcing is contained in one round of star forcing. -/
lemma zeroForcingStep_subset_starForcingStep (G : SimpleGraph V) (B : Set V) :
    G.zeroForcingStep B ⊆ G.starForcingStep B := by
  intro v hv
  rw [mem_zeroForcingStep] at hv
  rw [mem_starForcingStep]
  exact hv.imp_right fun ⟨u, hu⟩ ↦ ⟨u, StarForces.of_zeroForces hu⟩

@[simp]
lemma starForcingStep_univ (G : SimpleGraph V) : G.starForcingStep Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (G.subset_starForcingStep Set.univ)

/-- Graph isomorphisms commute with `SimpleGraph.starForcingStep`. -/
lemma Iso.image_starForcingStep {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (B : Set V) :
    e '' G.starForcingStep B = H.starForcingStep (e '' B) := by
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  simp only [e.injective.mem_set_image, mem_starForcingStep]
  refine or_congr_right ⟨fun ⟨u, hu⟩ ↦ ⟨e u, (e.starForces_iff B u v).mpr hu⟩, fun ⟨u', hu'⟩ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective u'
  exact ⟨u, (e.starForces_iff B u v).mp hu'⟩

/-- A vertex of degree at least `2` in a locally finite graph has two distinct neighbors. -/
lemma exists_pair_ne_adj_of_two_le_degree {G : SimpleGraph V} [G.LocallyFinite]
    {u : V} (hdeg : 2 ≤ G.degree u) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂ := by
  have hlt : 1 < (G.neighborFinset u).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp hlt
  exact ⟨v₁, v₂, hne, (G.mem_neighborFinset u v₁).mp hv₁, (G.mem_neighborFinset u v₂).mp hv₂⟩

/-- If every vertex of `G` has at least two distinct neighbors, then `G.starForcingStep ∅ = ∅`. -/
theorem starForcingStep_empty_of_two_le_degree {G : SimpleGraph V}
    (hdeg : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂) :
    G.starForcingStep ∅ = ∅ := by
  ext v
  simp only [mem_starForcingStep, Set.mem_empty_iff_false, false_or, starForces_iff,
    not_false_eq_true, true_and, iff_false, not_exists]
  intro u ⟨_, huniq⟩
  obtain ⟨v₁, v₂, hne, hadj₁, hadj₂⟩ := hdeg u
  exact hne ((huniq v₁ hadj₁ trivial).trans (huniq v₂ hadj₂ trivial).symm)

/-- Locally finite degree-form version of `SimpleGraph.starForcingStep_empty_of_two_le_degree`. -/
theorem starForcingStep_empty_of_degree {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ u : V, 2 ≤ G.degree u) : G.starForcingStep ∅ = ∅ :=
  starForcingStep_empty_of_two_le_degree fun u ↦ exists_pair_ne_adj_of_two_le_degree (hdeg u)

/-- The **star closure** (skew zero forcing closure) of `B` in `G`: the union of all finite
iterates of `SimpleGraph.starForcingStep`. -/
def starClosure (G : SimpleGraph V) (B : Set V) : Set V :=
  ⋃ n : ℕ, (G.starForcingStep)^[n] B

lemma starClosure_def (G : SimpleGraph V) (B : Set V) :
    G.starClosure B = ⋃ n : ℕ, (G.starForcingStep)^[n] B := by rfl

@[simp, grind =]
lemma mem_starClosure (G : SimpleGraph V) (B : Set V) (v : V) :
    v ∈ G.starClosure B ↔ ∃ n : ℕ, v ∈ (G.starForcingStep)^[n] B := by
  rw [starClosure_def]; exact Set.mem_iUnion

/-- Every initial set is contained in its star closure. -/
lemma subset_starClosure (G : SimpleGraph V) (B : Set V) : B ⊆ G.starClosure B := by
  rw [starClosure_def]; exact Set.subset_iUnion (fun n ↦ (G.starForcingStep)^[n] B) 0

/-- The star closure operator is monotone under set inclusion. -/
lemma starClosure_mono {G : SimpleGraph V} {B C : Set V} (hBC : B ⊆ C) :
    G.starClosure B ⊆ G.starClosure C := by
  rw [starClosure_def, starClosure_def]
  exact Set.iUnion_mono fun n ↦ Nat.rec hBC (fun _ ih ↦ by
    simp only [Function.iterate_succ_apply']; exact starForcingStep_mono ih) n

/-- One round of star forcing is contained in the star closure. -/
lemma starForcingStep_subset_starClosure (G : SimpleGraph V) (B : Set V) :
    G.starForcingStep B ⊆ G.starClosure B := by
  rw [starClosure_def]; exact Set.subset_iUnion (fun n ↦ (G.starForcingStep)^[n] B) 1

/-- The zero forcing closure of `B` is always contained in the star closure of `B`. -/
theorem zeroForcingClosure_subset_starClosure (G : SimpleGraph V) (B : Set V) :
    G.zeroForcingClosure B ⊆ G.starClosure B := by
  have hiter : ∀ n, (G.zeroForcingStep)^[n] B ⊆ (G.starForcingStep)^[n] B := by
    intro n
    induction n with
    | zero => exact Set.Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (G.zeroForcingStep_subset_starForcingStep _).trans (starForcingStep_mono ih)
  intro v hv
  rw [mem_zeroForcingClosure] at hv
  rw [mem_starClosure]
  exact hv.imp fun n hn ↦ hiter n hn

@[simp]
lemma starClosure_univ (G : SimpleGraph V) : G.starClosure Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (G.subset_starClosure Set.univ)

/-- If every vertex of `G` has at least two distinct neighbors, then `G.starClosure ∅ = ∅`. -/
theorem starClosure_empty_of_two_le_degree {G : SimpleGraph V}
    (hdeg : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂) :
    G.starClosure ∅ = ∅ := by
  rw [starClosure_def]
  exact Set.iUnion_eq_empty.mpr fun n ↦ Nat.rec rfl (fun _ ih ↦ by
    rw [Function.iterate_succ_apply', ih, starForcingStep_empty_of_two_le_degree hdeg]) n

/-- Any set `C` containing `B` and closed under `starForcingStep` contains `G.starClosure B`. -/
theorem starClosure_subset_of_starForcingStep_subset {G : SimpleGraph V} {B C : Set V}
    (hBC : B ⊆ C) (hC : G.starForcingStep C ⊆ C) : G.starClosure B ⊆ C := by
  have hiter : ∀ n, (G.starForcingStep)^[n] B ⊆ C := by
    intro n
    induction n with
    | zero => exact hBC
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (starForcingStep_mono ih).trans hC
  intro v hv
  obtain ⟨n, hn⟩ := (mem_starClosure G B v).mp hv
  exact hiter n hn

/-- On a finite graph, the star forcing process stabilizes in at most `Nat.card V` rounds. -/
theorem starForcingStep_iterate_natCard_eq_starClosure [Finite V]
    (G : SimpleGraph V) (B : Set V) :
    (G.starForcingStep)^[Nat.card V] B = G.starClosure B := by
  have hmono : ∀ {m n}, m ≤ n → (G.starForcingStep)^[m] B ⊆ (G.starForcingStep)^[n] B := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact ih.trans (G.subset_starForcingStep _)
  refine Set.Subset.antisymm ?_ ?_
  · rw [starClosure_def]
    exact Set.subset_iUnion (fun n ↦ (G.starForcingStep)^[n] B) (Nat.card V)
  by_cases hstab : ∃ k < Nat.card V, (G.starForcingStep)^[k + 1] B = (G.starForcingStep)^[k] B
  · obtain ⟨k, hklt, hk⟩ := hstab
    have hconst : ∀ {m}, k ≤ m → (G.starForcingStep)^[m] B = (G.starForcingStep)^[k] B := by
      intro m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      clear hm
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa [Function.iterate_succ_apply'] using hk
    rw [hconst hklt.le, starClosure_def]
    exact Set.iUnion_subset fun n ↦ (le_total n k).elim hmono fun hkn ↦ (hconst hkn).subset
  · push Not at hstab
    have hgrow : ∀ k ≤ Nat.card V, k ≤ ((G.starForcingStep)^[k] B).ncard := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hsub : (G.starForcingStep)^[k] B ⊆ (G.starForcingStep)^[k + 1] B :=
          (Function.iterate_succ_apply' _ k B).symm ▸ G.subset_starForcingStep _
        have hlt := Set.ncard_lt_ncard (hsub.ssubset_of_ne (Ne.symm (hstab k hk))) (Set.toFinite _)
        exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hk)).trans_lt hlt)
    rw [Set.eq_of_subset_of_ncard_le (s := (G.starForcingStep)^[Nat.card V] B) (Set.subset_univ _)
      ((Set.ncard_univ V).symm ▸ hgrow (Nat.card V) le_rfl) (Set.toFinite _)]
    exact Set.subset_univ _

/-- The star closure of `B` in a finite graph is a fixed point of `starForcingStep`. -/
theorem starForcingStep_starClosure [Finite V] (G : SimpleGraph V) (B : Set V) :
    G.starForcingStep (G.starClosure B) = G.starClosure B := by
  refine Set.Subset.antisymm ?_ (G.subset_starForcingStep _)
  conv_lhs =>
    rw [← G.starForcingStep_iterate_natCard_eq_starClosure B,
      ← Function.iterate_succ_apply' G.starForcingStep (Nat.card V) B]
  rw [starClosure_def]
  exact Set.subset_iUnion (fun n ↦ (G.starForcingStep)^[n] B) (Nat.card V + 1)

/-- The star closure operator is idempotent on finite graphs. -/
theorem starClosure_idem [Finite V] (G : SimpleGraph V) (B : Set V) :
    G.starClosure (G.starClosure B) = G.starClosure B := by
  have hiter : ∀ n, (G.starForcingStep)^[n] (G.starClosure B) = G.starClosure B := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, G.starForcingStep_starClosure B]
  ext v
  simp [mem_starClosure, hiter]

/-- Graph isomorphisms commute with `SimpleGraph.starClosure`. -/
lemma Iso.image_starClosure {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) : e '' G.starClosure B = H.starClosure (e '' B) := by
  have hiter : ∀ n, e '' ((G.starForcingStep)^[n] B) = (H.starForcingStep)^[n] (e '' B) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e.image_starForcingStep, ih]
  rw [starClosure_def, starClosure_def, Set.image_iUnion]
  simp only [hiter]

/-- A vertex set `B` is fixed by `starForcingStep` iff it equals its `starClosure`. -/
theorem starForcingStep_eq_self_iff_starClosure_eq (G : SimpleGraph V) (B : Set V) :
    G.starForcingStep B = B ↔ G.starClosure B = B :=
  ⟨fun h ↦ Set.Subset.antisymm
      (starClosure_subset_of_starForcingStep_subset Set.Subset.rfl h.subset)
      (G.subset_starClosure B),
    fun h ↦ Set.Subset.antisymm
      ((G.starForcingStep_subset_starClosure B).trans h.subset)
      (G.subset_starForcingStep B)⟩

end StarForcing

/-! ### 2. Closure-Spanning Forcing Sequences -/

section ClosureForcingSeq

variable {V : Type*}

private lemma isForcingSeq_append {G : SimpleGraph V} {B : Set V} {L₁ L₂ : List (V × V)}
    (h₁ : G.IsForcingSeq B L₁) (h₂ : G.IsForcingSeq (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂) :
    G.IsForcingSeq B (L₁ ++ L₂) := by
  rw [isForcingSeq_iff] at h₁ h₂ ⊢
  intro i
  by_cases hi : i.val < L₁.length
  · rw [show forcingPrefix B (L₁ ++ L₂) i.val = forcingPrefix B L₁ i.val by
      simp [forcingPrefix_def, List.take_append_of_le_length hi.le]]
    simpa [List.getElem_append_left hi] using h₁ ⟨i.val, hi⟩
  · have hlen : i.val < L₁.length + L₂.length := List.length_append ▸ i.isLt
    rw [show forcingPrefix B (L₁ ++ L₂) i.val =
        forcingPrefix (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂ (i.val - L₁.length) by
      ext v
      simp only [mem_forcingPrefix, List.take_append,
        List.take_of_length_le (Nat.le_of_not_lt hi), List.map_append, List.mem_append,
        Set.mem_union, Set.mem_ofPred_eq]
      tauto]
    simpa [List.getElem_append_right (Nat.le_of_not_lt hi)] using
      h₂ ⟨i.val - L₁.length, by omega⟩

private lemma exists_isForcingSeq_zeroForcingStep [Finite V] (G : SimpleGraph V) (C : Set V) :
    ∃ L : List (V × V), G.IsForcingSeq C L ∧
      C ∪ {v | v ∈ L.map Prod.snd} = G.zeroForcingStep C := by
  classical
  let D : Set V := G.zeroForcingStep C \ C
  let l : List V := (Set.toFinite D).toFinset.toList
  have hlnodup : l.Nodup := Finset.nodup_toList _
  have hlmem : ∀ v, v ∈ l ↔ v ∈ D := fun v ↦ by simp [l]
  have hforce : ∀ v ∈ D, ∃ u, G.ZeroForces C u v := fun v ⟨hs, hC⟩ ↦ by
    rw [mem_zeroForcingStep] at hs
    exact hs.resolve_left hC
  let f : V → V := fun v ↦ if hv : v ∈ D then Classical.choose (hforce v hv) else v
  let L : List (V × V) := l.map fun v ↦ (f v, v)
  have hmap : L.map Prod.snd = l := by simp [L, Function.comp_def]
  refine ⟨L, (isForcingSeq_iff G C L).mpr fun i ↦ ?_, ?_⟩
  · have hi : i.val < l.length := by simpa [L] using i.isLt
    have hli : l[i.val] ∈ D := (hlmem _).mp (List.getElem_mem hi)
    have hzf : G.ZeroForces C (f l[i.val]) l[i.val] := by
      simpa [f, hli] using Classical.choose_spec (hforce l[i.val] hli)
    rw [zeroForces_iff] at hzf
    have hsubC : C ⊆ forcingPrefix C L i.val :=
        fun _ h ↦ (mem_forcingPrefix C L i.val _).mpr (Or.inl h)
    have hnotmem : l[i.val] ∉ forcingPrefix C L i.val := by
      rw [mem_forcingPrefix]
      rintro (hC | htake)
      · exact hli.2 hC
      · simp only [L, List.map_take, List.map_map, Function.comp_def, List.map_id'] at htake
        obtain ⟨j, hj, hjeq⟩ := List.mem_take_iff_getElem.mp htake
        have hji : j = i.val := Fin.val_eq_of_eq <| (List.nodup_iff_injective_getElem.mp hlnodup)
          (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i.val, hi⟩) hjeq
        omega
    simpa [L, List.getElem_map, zeroForces_iff] using
      (zeroForces_iff (G := G) (forcingPrefix C L i.val) (f l[i.val]) l[i.val]).mpr
        ⟨hsubC hzf.1, hnotmem, hzf.2.2.1,
          fun w haw hwP ↦ hzf.2.2.2 w haw fun hwC ↦ hwP (hsubC hwC)⟩
  · ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, hmap, hlmem, D, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hvC ↦ G.subset_zeroForcingStep C hvC) (fun hvD ↦ hvD.1),
      fun hv ↦ by by_cases hvC : v ∈ C <;> simp [hv, hvC]⟩

/-- Every vertex subset `B` in a finite graph admits a sequential forcing chain without repeated
targets, disjoint from `B`, whose targets together with `B` equal `G.zeroForcingClosure B`. -/
theorem exists_isForcingSeq_zeroForcingClosure [Finite V] (G : SimpleGraph V) (B : Set V) :
    ∃ L : List (V × V), G.IsForcingSeq B L ∧ (L.map Prod.snd).Nodup ∧
      Disjoint B {v | v ∈ L.map Prod.snd} ∧
      B ∪ {v | v ∈ L.map Prod.snd} = G.zeroForcingClosure B := by
  have hiter : ∀ n, ∃ L : List (V × V),
      G.IsForcingSeq B L ∧ B ∪ {v | v ∈ L.map Prod.snd} = (G.zeroForcingStep)^[n] B := by
    intro n
    induction n with
    | zero => exact ⟨[], G.isForcingSeq_nil B, by simp⟩
    | succ n ih =>
      obtain ⟨L₁, hL₁, heq₁⟩ := ih
      obtain ⟨L₂, hL₂, heq₂⟩ := exists_isForcingSeq_zeroForcingStep G ((G.zeroForcingStep)^[n] B)
      refine ⟨L₁ ++ L₂, isForcingSeq_append hL₁ (heq₁.symm ▸ hL₂), ?_⟩
      rw [Function.iterate_succ_apply', ← heq₂, ← heq₁]
      ext v
      simp [or_assoc]
  obtain ⟨L, hL, hcl⟩ := hiter (Nat.card V)
  rw [G.zeroForcingStep_iterate_natCard_eq_zeroForcingClosure B] at hcl
  exact ⟨L, hL, hL.nodup_map_snd, hL.disjoint_targets, hcl⟩

end ClosureForcingSeq

/-! ### 3. Bipartite Split Bound -/

section BipartiteStarForcing

variable {V : Type*}

/-- In a bipartite graph `(V₁, V₂)` with minimum degree at least `2`, `V₁` is closed under
`starForcingStep`. -/
lemma IsBipartiteWith.starForcingStep_subset {G : SimpleGraph V} {V₁ V₂ : Set V}
    (hbip : G.IsBipartiteWith V₁ V₂)
    (hdeg : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂) :
    G.starForcingStep V₁ ⊆ V₁ := by
  intro v hv
  rw [mem_starForcingStep] at hv
  rcases hv with hv₁ | ⟨u, hu⟩
  · exact hv₁
  · rw [starForces_iff] at hu
    have hu₁ : u ∈ V₁ := (hbip.mem_of_adj hu.2.1).elim And.left fun h ↦ absurd h.2 hu.1
    obtain ⟨v₁, v₂, hne, hadj₁, hadj₂⟩ := hdeg u
    have hv₁n : v₁ ∉ V₁ :=
      Set.disjoint_right.mp hbip.disjoint (hbip.mem_of_mem_adj hu₁ hadj₁)
    have hv₂n : v₂ ∉ V₁ :=
      Set.disjoint_right.mp hbip.disjoint (hbip.mem_of_mem_adj hu₁ hadj₂)
    exact absurd ((hu.2.2 v₁ hadj₁ hv₁n).trans (hu.2.2 v₂ hadj₂ hv₂n).symm) hne

/-- In a bipartite graph `(V₁, V₂)` with minimum degree at least `2`, the star closure of any
subset of `V₁` remains inside `V₁`. -/
theorem starClosure_subset_of_bipartite_of_subset {G : SimpleGraph V} {V₁ V₂ : Set V}
    (hbip : G.IsBipartiteWith V₁ V₂)
    (hdeg : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂)
    {B : Set V} (hBV₁ : B ⊆ V₁) : G.starClosure B ⊆ V₁ :=
  starClosure_subset_of_starForcingStep_subset hBV₁ (hbip.starForcingStep_subset hdeg)

/-- In a bipartite graph `(V₁, V₂)` with minimum degree at least `2`, `G.starClosure (T ∩ V₁) ⊆ V₁`.
-/
theorem starClosure_subset_of_bipartite {G : SimpleGraph V} {V₁ V₂ : Set V}
    (hbip : G.IsBipartiteWith V₁ V₂)
    (hdeg : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂)
    (T : Set V) : G.starClosure (T ∩ V₁) ⊆ V₁ :=
  starClosure_subset_of_bipartite_of_subset hbip hdeg Set.inter_subset_right

/-- Symmetric counterpart of `SimpleGraph.starClosure_subset_of_bipartite` for the second
bipartition part `V₂`. -/
theorem starClosure_subset_of_bipartite' {G : SimpleGraph V} {V₁ V₂ : Set V}
    (hbip : G.IsBipartiteWith V₁ V₂)
    (hdeg : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂)
    (T : Set V) : G.starClosure (T ∩ V₂) ⊆ V₂ :=
  starClosure_subset_of_bipartite hbip.symm hdeg T

/-- If `G` is bipartite with parts `(V₁, V₂)` and every vertex has at least one neighbor, then
`V₁ ∪ V₂ = Set.univ`. -/
lemma IsBipartiteWith.union_eq_univ_of_adj {G : SimpleGraph V} {V₁ V₂ : Set V}
    (hbip : G.IsBipartiteWith V₁ V₂) (hdeg : ∀ u : V, ∃ v : V, G.Adj u v) :
    V₁ ∪ V₂ = Set.univ := by
  refine Set.eq_univ_of_univ_subset fun u _ ↦ ?_
  obtain ⟨v, hadj⟩ := hdeg u
  exact isBipartiteWith_support_subset hbip ⟨v, hadj⟩

/-- On a finite bipartite graph `(V₁, V₂)` with minimum degree at least `2`, the star closure of
any set `T` decomposes as the union of the star closures of `T ∩ V₁` and `T ∩ V₂`. -/
theorem starClosure_eq_starClosure_inter_union_bipartite [Finite V]
    {G : SimpleGraph V} {V₁ V₂ : Set V} (hbip : G.IsBipartiteWith V₁ V₂)
    (hdeg : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂) (T : Set V) :
    G.starClosure T = G.starClosure (T ∩ V₁) ∪ G.starClosure (T ∩ V₂) := by
  refine Set.Subset.antisymm ?_ ?_
  · let C₁ := G.starClosure (T ∩ V₁)
    let C₂ := G.starClosure (T ∩ V₂)
    have hC₁ : C₁ ⊆ V₁ := starClosure_subset_of_bipartite hbip hdeg T
    have hC₂ : C₂ ⊆ V₂ := starClosure_subset_of_bipartite' hbip hdeg T
    have hC₁step : G.starForcingStep C₁ = C₁ := G.starForcingStep_starClosure (T ∩ V₁)
    have hC₂step : G.starForcingStep C₂ = C₂ := G.starForcingStep_starClosure (T ∩ V₂)
    have huniv : V₁ ∪ V₂ = Set.univ :=
      hbip.union_eq_univ_of_adj fun u ↦ let ⟨v₁, _, _, hadj, _⟩ := hdeg u; ⟨v₁, hadj⟩
    have hT : T ⊆ C₁ ∪ C₂ := by
      intro v hv
      have hvU : v ∈ V₁ ∪ V₂ := huniv ▸ Set.mem_univ v
      rcases hvU with hv₁ | hv₂
      · exact Or.inl (G.subset_starClosure (T ∩ V₁) ⟨hv, hv₁⟩)
      · exact Or.inr (G.subset_starClosure (T ∩ V₂) ⟨hv, hv₂⟩)
    have hstep : G.starForcingStep (C₁ ∪ C₂) ⊆ C₁ ∪ C₂ := by
      intro v hv
      rw [mem_starForcingStep] at hv
      rcases hv with hvC | ⟨u, hu⟩
      · exact hvC
      · rw [starForces_iff] at hu
        rcases hbip.mem_of_adj hu.2.1 with ⟨hu₁, _⟩ | ⟨hu₂, _⟩
        · refine Or.inr ?_
          by_cases hvC₂ : v ∈ C₂
          · exact hvC₂
          · rw [← hC₂step, mem_starForcingStep]
            refine Or.inr ⟨u, (starForces_iff G C₂ u v).mpr ⟨hvC₂, hu.2.1, fun w haw hwC₂ ↦ ?_⟩⟩
            have hw₂ : w ∈ V₂ := hbip.mem_of_mem_adj hu₁ haw
            have hwC₁ : w ∉ C₁ := fun hw₁ ↦ Set.disjoint_left.mp hbip.disjoint (hC₁ hw₁) hw₂
            exact hu.2.2 w haw fun hmem ↦ hmem.elim hwC₁ hwC₂
        · refine Or.inl ?_
          by_cases hvC₁ : v ∈ C₁
          · exact hvC₁
          · rw [← hC₁step, mem_starForcingStep]
            refine Or.inr ⟨u, (starForces_iff G C₁ u v).mpr ⟨hvC₁, hu.2.1, fun w haw hwC₁ ↦ ?_⟩⟩
            have hw₁ : w ∈ V₁ := hbip.mem_of_mem_adj' hu₂ haw.symm
            have hwC₂ : w ∉ C₂ := fun hw₂ ↦ Set.disjoint_left.mp hbip.disjoint hw₁ (hC₂ hw₂)
            exact hu.2.2 w haw fun hmem ↦ hmem.elim hwC₁ hwC₂
    exact starClosure_subset_of_starForcingStep_subset hT hstep
  · exact Set.union_subset (starClosure_mono Set.inter_subset_left)
      (starClosure_mono Set.inter_subset_left)

/-- On a finite bipartite graph `(V₁, V₂)` with minimum degree at least `2`, the zero forcing
closure of any set `T` is contained in `G.starClosure (T ∩ V₁) ∪ G.starClosure (T ∩ V₂)`. -/
theorem zeroForcingClosure_subset_starClosure_union_bipartite [Finite V]
    {G : SimpleGraph V} {V₁ V₂ : Set V} (hbip : G.IsBipartiteWith V₁ V₂)
    (hdeg : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂) (T : Set V) :
    G.zeroForcingClosure T ⊆ G.starClosure (T ∩ V₁) ∪ G.starClosure (T ∩ V₂) :=
  (G.zeroForcingClosure_subset_starClosure T).trans_eq
    (starClosure_eq_starClosure_inter_union_bipartite hbip hdeg T)

/-- Locally finite degree-form version of
`SimpleGraph.zeroForcingClosure_subset_starClosure_union_bipartite`. -/
theorem zeroForcingClosure_subset_starClosure_union_bipartite_of_degree [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {V₁ V₂ : Set V} (hbip : G.IsBipartiteWith V₁ V₂)
    (hdeg : ∀ u : V, 2 ≤ G.degree u) (T : Set V) :
    G.zeroForcingClosure T ⊆ G.starClosure (T ∩ V₁) ∪ G.starClosure (T ∩ V₂) :=
  zeroForcingClosure_subset_starClosure_union_bipartite hbip
    (fun u ↦ exists_pair_ne_adj_of_two_le_degree (hdeg u)) T

/-- Partition version of `SimpleGraph.zeroForcingClosure_subset_starClosure_union_bipartite` from
explicit disjointness and cross-edge assumptions. -/
theorem zeroForcingClosure_subset_starClosure_union_of_partition [Finite V]
    {G : SimpleGraph V} {V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂)
    (hcross : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁))
    (hdeg : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂) (T : Set V) :
    G.zeroForcingClosure T ⊆ G.starClosure (T ∩ V₁) ∪ G.starClosure (T ∩ V₂) :=
  zeroForcingClosure_subset_starClosure_union_bipartite ⟨hdisj, hcross⟩ hdeg T

/-- Every `Bool`-coloring of `G` defines a bipartition into its `false` and `true` color classes.
-/
lemma Coloring.isBipartiteWith {G : SimpleGraph V} (c : G.Coloring Bool) :
    G.IsBipartiteWith (c.colorClass false) (c.colorClass true) where
  disjoint := Set.disjoint_left.mpr fun _ hfalse htrue ↦ by
    simp only [Coloring.colorClass, Set.mem_ofPred_eq] at hfalse htrue
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  mem_of_adj {u v} hadj := by
    have hne := c.valid hadj
    cases hcu : c u <;> cases hcv : c v <;> simp_all [Coloring.colorClass]

/-- The `false` and `true` color classes of a `Bool`-coloring cover `Set.univ`. -/
lemma Coloring.union_colorClass_eq_univ {G : SimpleGraph V} (c : G.Coloring Bool) :
    c.colorClass false ∪ c.colorClass true = Set.univ := by
  ext v
  simp only [Set.mem_union, Coloring.colorClass, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  cases c v <;> simp

/-- Under minimum degree at least `2`, the star closure of a subset of the `false` color class of
a `Bool`-coloring stays inside that color class. -/
theorem Coloring.starClosure_subset_colorClass_false {G : SimpleGraph V}
    (c : G.Coloring Bool)
    (hdeg : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂) (T : Set V) :
    G.starClosure (T ∩ c.colorClass false) ⊆ c.colorClass false :=
  starClosure_subset_of_bipartite c.isBipartiteWith hdeg T

/-- Under minimum degree at least `2`, the star closure of a subset of the `true` color class of
a `Bool`-coloring stays inside that color class. -/
theorem Coloring.starClosure_subset_colorClass_true {G : SimpleGraph V}
    (c : G.Coloring Bool)
    (hdeg : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂) (T : Set V) :
    G.starClosure (T ∩ c.colorClass true) ⊆ c.colorClass true :=
  starClosure_subset_of_bipartite' c.isBipartiteWith hdeg T

/-- `Bool`-coloring bridge for `SimpleGraph.zeroForcingClosure_subset_starClosure_union_bipartite`.
-/
theorem Coloring.zeroForcingClosure_subset_starClosure_union [Finite V] {G : SimpleGraph V}
    (c : G.Coloring Bool)
    (hdeg : ∀ u : V, ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂) (T : Set V) :
    G.zeroForcingClosure T ⊆
      G.starClosure (T ∩ c.colorClass false) ∪ G.starClosure (T ∩ c.colorClass true) :=
  zeroForcingClosure_subset_starClosure_union_bipartite c.isBipartiteWith hdeg T

end BipartiteStarForcing

/-! ### 4. Induced-Subgraph Forcing Bound -/

section InducedForcing

variable {V : Type*}

private lemma zeroForcingStep_iterate_mono {G : SimpleGraph V} {B : Set V} :
    ∀ {m n}, m ≤ n → (G.zeroForcingStep)^[m] B ⊆ (G.zeroForcingStep)^[n] B := by
  intro m n hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => exact Set.Subset.rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (G.subset_zeroForcingStep _)

/-- Chronological induced-subgraph forcing bound: if a forcing sequence `L` from `F` in `G` only
forces vertices of `X` from outside `X` at targets belonging to `Y`, then every vertex of `X`
colored by `F` or `L` lies in the zero forcing closure of `(F ∩ X) ∪ Y` in `G.induce X`. -/
theorem zeroForcingClosure_inter_induce_subset {G : SimpleGraph V} {X F Y : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq F L)
    (hcross : ∀ p ∈ L, p.1 ∉ X → p.2 ∈ X → p.2 ∈ Y) :
    (F ∪ {v | v ∈ L.map Prod.snd}) ∩ X ⊆
      Subtype.val '' (G.induce X).zeroForcingClosure (Subtype.val ⁻¹' ((F ∩ X) ∪ Y)) := by
  let B₀ : Set X := Subtype.val ⁻¹' ((F ∩ X) ∪ Y)
  have hstep : ∀ k ≤ L.length,
      forcingPrefix F L k ∩ X ⊆ Subtype.val '' ((G.induce X).zeroForcingStep)^[k] B₀ := by
    intro k hk
    induction k with
    | zero =>
      intro v ⟨hvF, hvX⟩
      rw [forcingPrefix_zero] at hvF
      exact ⟨⟨v, hvX⟩, Or.inl ⟨hvF, hvX⟩, rfl⟩
    | succ k ih =>
      have hklt : k < L.length := hk
      have ihk := ih hklt.le
      have hmono : ((G.induce X).zeroForcingStep)^[k] B₀ ⊆
          ((G.induce X).zeroForcingStep)^[k + 1] B₀ :=
        (Function.iterate_succ_apply' _ k B₀).symm ▸ (G.induce X).subset_zeroForcingStep _
      intro v ⟨hvP, hvX⟩
      rw [mem_forcingPrefix, List.take_succ_eq_append_getElem hklt, List.map_append,
        List.map_singleton, List.mem_append, List.mem_singleton] at hvP
      rcases hvP with hvF | hvL | hveq
      · obtain ⟨w', hw', rfl⟩ := ihk ⟨(mem_forcingPrefix F L k _).mpr (Or.inl hvF), hvX⟩
        exact ⟨w', hmono hw', rfl⟩
      · obtain ⟨w', hw', rfl⟩ := ihk ⟨(mem_forcingPrefix F L k _).mpr (Or.inr hvL), hvX⟩
        exact ⟨w', hmono hw', rfl⟩
      · subst hveq
        let u := L[k].1
        let v₀ := L[k].2
        have hzf := (isForcingSeq_iff G F L).mp hL ⟨k, hklt⟩
        rw [zeroForces_iff] at hzf
        by_cases huX : u ∈ X
        · let u' : X := ⟨u, huX⟩
          let v' : X := ⟨v₀, hvX⟩
          refine ⟨v', ?_, rfl⟩
          by_cases hv' : v' ∈ ((G.induce X).zeroForcingStep)^[k] B₀
          · exact hmono hv'
          · rw [Function.iterate_succ_apply', mem_zeroForcingStep]
            refine Or.inr ⟨u', (zeroForces_iff (G.induce X) _ u' v').mpr ⟨?_, hv', hzf.2.2.1, ?_⟩⟩
            · obtain ⟨a', ha', haeq⟩ := ihk ⟨hzf.1, huX⟩
              have ha'u : a' = u' := Subtype.ext haeq
              exact ha'u ▸ ha'
            · intro w' haw' hw'S
              have hw'P : w'.val ∉ forcingPrefix F L k := fun hwP ↦ by
                obtain ⟨b', hb', hbeq⟩ := ihk ⟨hwP, w'.property⟩
                have hbw : b' = w' := Subtype.ext hbeq
                exact hw'S (hbw ▸ hb')
              exact Subtype.ext (hzf.2.2.2 w'.val haw' hw'P)
        · have hvY : v₀ ∈ Y := hcross L[k] (List.getElem_mem hklt) huX hvX
          exact ⟨⟨v₀, hvX⟩, zeroForcingStep_iterate_mono (Nat.zero_le (k + 1)) (Or.inr hvY), rfl⟩
  rw [← forcingPrefix_of_length_le F L le_rfl]
  refine (hstep L.length le_rfl).trans ?_
  rintro v ⟨v', hv', rfl⟩
  exact ⟨v', ((G.induce X).mem_zeroForcingClosure B₀ v').mpr ⟨L.length, hv'⟩, rfl⟩

/-- Closure-covering form of `SimpleGraph.zeroForcingClosure_inter_induce_subset`. -/
theorem zeroForcingClosure_inter_subset_induce {G : SimpleGraph V} {X F Y : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq F L)
    (hcov : G.zeroForcingClosure F ⊆ F ∪ {v | v ∈ L.map Prod.snd})
    (hcross : ∀ p ∈ L, p.1 ∉ X → p.2 ∈ X → p.2 ∈ Y) :
    G.zeroForcingClosure F ∩ X ⊆
      Subtype.val '' (G.induce X).zeroForcingClosure (Subtype.val ⁻¹' ((F ∩ X) ∪ Y)) :=
  (Set.inter_subset_inter_left X hcov).trans (zeroForcingClosure_inter_induce_subset hL hcross)

/-- Finite-graph induced-subgraph forcing bound when every edge from `Xᶜ` into `X` lands in `Y`.
-/
theorem zeroForcingClosure_inter_subset_induce_of_adj [Finite V] {G : SimpleGraph V}
    {X F Y : Set V} (hcross : ∀ u ∉ X, ∀ v ∈ X, G.Adj u v → v ∈ Y) :
    G.zeroForcingClosure F ∩ X ⊆
      Subtype.val '' (G.induce X).zeroForcingClosure (Subtype.val ⁻¹' ((F ∩ X) ∪ Y)) := by
  obtain ⟨L, hL, _, _, hcov⟩ := exists_isForcingSeq_zeroForcingClosure G F
  refine zeroForcingClosure_inter_subset_induce hL hcov.superset fun p hp huX hvX ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hzf := (isForcingSeq_iff G F L).mp hL ⟨i, hi⟩
  rw [zeroForces_iff] at hzf
  exact hcross L[i].1 huX L[i].2 hvX hzf.2.2.1

/-- If `L` covers `X` and crosses from `Xᶜ` to `X` only inside `Y`, then `(F ∩ X) ∪ Y` pulls
back to a zero forcing set of `G.induce X`. -/
theorem isZeroForcingSet_induce_of_isForcingSeq {G : SimpleGraph V} {X F Y : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq F L)
    (hX : X ⊆ F ∪ {v | v ∈ L.map Prod.snd})
    (hcross : ∀ p ∈ L, p.1 ∉ X → p.2 ∈ X → p.2 ∈ Y) :
    (G.induce X).IsZeroForcingSet (Subtype.val ⁻¹' ((F ∩ X) ∪ Y)) := by
  rw [isZeroForcingSet_iff]
  refine Set.eq_univ_iff_forall.mpr fun v' ↦ ?_
  have hvmem : v'.val ∈ (F ∪ {v | v ∈ L.map Prod.snd}) ∩ X := ⟨hX v'.property, v'.property⟩
  obtain ⟨w', hw', hweq⟩ := zeroForcingClosure_inter_induce_subset hL hcross hvmem
  exact Subtype.ext hweq ▸ hw'

end InducedForcing

/-! ### 5. Finite Witnesses -/

section Witnesses

/-- Positive witness for `SimpleGraph.StarForces`: vertex `0` star-forces `1` in `pathGraph 3`
starting from `∅` (unlike `ZeroForces`, since `0 ∉ ∅`). -/
theorem starForces_pathGraph_three : (pathGraph 3).StarForces ∅ 0 1 := by
  rw [starForces_iff]
  refine ⟨Set.notMem_empty 1, by simp [pathGraph_adj], fun w hw _ ↦ ?_⟩
  fin_cases w <;> simp_all [pathGraph_adj]

/-- Negative witness for `SimpleGraph.StarForces`: center `1` does not star-force `0` in
`pathGraph 3` from `∅`, because `1` also has uncolored neighbor `2`. -/
theorem not_starForces_pathGraph_three : ¬ (pathGraph 3).StarForces ∅ 1 0 := by
  rw [starForces_iff]
  rintro ⟨_, _, huniq⟩
  have h2 : (2 : Fin 3) = 0 := huniq 2 (by simp [pathGraph_adj]) (Set.notMem_empty 2)
  cases h2

/-- From `∅` on `pathGraph 3`, one step of star forcing colors `{1}` (since leaves `0` and `2`
each star-force `1`). -/
theorem starForcingStep_empty_pathGraph_three : (pathGraph 3).starForcingStep ∅ = {1} := by
  ext v
  rw [mem_starForcingStep, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ Or.inr ⟨0, starForces_pathGraph_three⟩⟩
  rcases hv with hv0 | ⟨u, hu⟩
  · exact absurd hv0 (Set.notMem_empty v)
  · rw [starForces_iff] at hu
    fin_cases u <;> fin_cases v
    · exact absurd hu.2.1 (by simp)
    · rfl
    · exact absurd hu.2.1 (by simp [pathGraph_adj])
    · have h20 := hu.2.2 2 (by simp [pathGraph_adj]) (Set.notMem_empty 2)
      cases h20
    · exact absurd hu.2.1 (by simp)
    · have h02 := hu.2.2 0 (by simp [pathGraph_adj]) (Set.notMem_empty 0)
      cases h02
    · exact absurd hu.2.1 (by simp [pathGraph_adj])
    · rfl
    · exact absurd hu.2.1 (by simp)

/-- The star closure of `∅` in `pathGraph 3` is `{1}` (strictly larger than
`zeroForcingClosure ∅ = ∅`, and witnessing that minimum degree at least `2` is needed in the
bipartite split theorem). -/
theorem starClosure_empty_pathGraph_three : (pathGraph 3).starClosure ∅ = {1} := by
  refine Set.Subset.antisymm ?_ ?_
  · have hstep : (pathGraph 3).starForcingStep {1} ⊆ {1} := by
      intro v hv
      rw [mem_starForcingStep] at hv
      rw [Set.mem_singleton_iff]
      rcases hv with rfl | ⟨u, hu⟩
      · rfl
      · rw [starForces_iff] at hu
        rcases hu with ⟨hv1, hadj, huniq⟩
        fin_cases u <;> fin_cases v
        · exact absurd hadj (by decide)
        · exact absurd rfl hv1
        · exact absurd hadj (by decide)
        · exact absurd (huniq 2 (by decide) (by simp)) (by decide)
        · exact absurd rfl hv1
        · exact absurd (huniq 0 (by decide) (by simp)) (by decide)
        · exact absurd hadj (by decide)
        · exact absurd rfl hv1
        · exact absurd hadj (by decide)
    exact starClosure_subset_of_starForcingStep_subset
      (starForcingStep_empty_pathGraph_three ▸ (pathGraph 3).subset_starForcingStep ∅) hstep
  · rw [← starForcingStep_empty_pathGraph_three]
    exact (pathGraph 3).starForcingStep_subset_starClosure ∅

/-- On the bipartite `4`-cycle `cycleGraph 4` (minimum degree `2`), `starForcingStep ∅ = ∅`. -/
theorem starForcingStep_empty_cycleGraph_four : (cycleGraph 4).starForcingStep ∅ = ∅ :=
  starForcingStep_empty_of_degree fun u ↦ by
    rw [cycleGraph_degree_three_le]

/-- On `cycleGraph 4`, the star closure of `{0}` is `{0, 2}` (contained in the even bipartition
part `{0, 2}`). -/
theorem starClosure_cycleGraph_four_singleton :
    (cycleGraph 4).starClosure {0} = {0, 2} := by
  have h02 : (cycleGraph 4).StarForces {0} 1 2 := by
    rw [starForces_iff]
    refine ⟨by simp, by decide, fun w hw hw0 ↦ ?_⟩
    fin_cases w
    · exact absurd (Set.mem_singleton 0) hw0
    · exact absurd hw (by decide)
    · rfl
    · exact absurd hw (by decide)
  refine Set.Subset.antisymm ?_ ?_
  · have hsub : ({0} : Set (Fin 4)) ⊆ {0, 2} := by simp
    have hstep : (cycleGraph 4).starForcingStep {0, 2} ⊆ {0, 2} := by
      intro v hv
      rw [mem_starForcingStep] at hv
      rcases hv with hv02 | ⟨u, hu⟩
      · exact hv02
      · rw [starForces_iff] at hu
        rcases hu with ⟨hv02, hadj, huniq⟩
        fin_cases u <;> fin_cases v
        · exact absurd hadj (by decide)
        · exact absurd (huniq 3 (by decide) (by simp)) (by decide)
        · exact absurd (Set.mem_insert_of_mem 0 rfl) hv02
        · exact absurd (huniq 1 (by decide) (by simp)) (by decide)
        · exact absurd (Set.mem_insert 0 {2}) hv02
        · exact absurd hadj (by decide)
        · exact absurd (Set.mem_insert_of_mem 0 rfl) hv02
        · exact absurd hadj (by decide)
        · exact absurd hadj (by decide)
        · exact absurd (huniq 3 (by decide) (by simp)) (by decide)
        · exact absurd (Set.mem_insert_of_mem 0 rfl) hv02
        · exact absurd (huniq 1 (by decide) (by simp)) (by decide)
        · exact absurd (Set.mem_insert 0 {2}) hv02
        · exact absurd hadj (by decide)
        · exact absurd (Set.mem_insert_of_mem 0 rfl) hv02
        · exact absurd hadj (by decide)
    exact starClosure_subset_of_starForcingStep_subset hsub hstep
  · intro v hv
    rcases hv with rfl | rfl
    · exact (cycleGraph 4).subset_starClosure {0} (Set.mem_singleton 0)
    · exact (cycleGraph 4).starForcingStep_subset_starClosure {0} (Or.inr ⟨1, h02⟩)

/-- On `cycleGraph 4`, the zero forcing closure of `{0}` is `{0}` (strictly smaller than its star
closure `{0, 2}`). -/
theorem zeroForcingClosure_cycleGraph_four_singleton :
    (cycleGraph 4).zeroForcingClosure {0} = {0} := by
  have hstep : (cycleGraph 4).zeroForcingStep {0} = {0} := by
    ext v
    rw [mem_zeroForcingStep]
    refine ⟨fun hv ↦ ?_, fun hv ↦ Or.inl hv⟩
    rcases hv with hv0 | ⟨u, hu⟩
    · exact hv0
    · rw [zeroForces_iff] at hu
      rcases hu with ⟨hu0, hv0, hadj, huniq⟩
      have hu_eq : u = 0 := hu0
      subst hu_eq
      fin_cases v
      · exact absurd (Set.mem_singleton 0) hv0
      · exact absurd (huniq 3 (by decide) (by simp)) (by decide)
      · exact absurd hadj (by decide)
      · exact absurd (huniq 1 (by decide) (by simp)) (by decide)
  have hiter : ∀ n, ((cycleGraph 4).zeroForcingStep)^[n] {0} = {0} := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hstep]
  ext v
  simp [mem_zeroForcingClosure, hiter]

/-- Sequential forcing witness on `pathGraph 3` from `{0}`. -/
theorem isForcingSeq_pathGraph_three :
    (pathGraph 3).IsForcingSeq {0} [(0, 1), (1, 2)] := by
  rw [isForcingSeq_iff]
  intro i
  fin_cases i
  · rw [zeroForces_iff]
    refine ⟨by simp, by simp [forcingPrefix_def], by simp [pathGraph_adj], fun w hw hwP ↦ ?_⟩
    fin_cases w <;> simp_all [forcingPrefix_def, pathGraph_adj]
  · rw [zeroForces_iff]
    refine ⟨by simp [forcingPrefix_def], by simp [forcingPrefix_def],
      by simp [pathGraph_adj], fun w hw hwP ↦ ?_⟩
    fin_cases w <;> simp_all [forcingPrefix_def, pathGraph_adj]

end Witnesses

end SimpleGraph
