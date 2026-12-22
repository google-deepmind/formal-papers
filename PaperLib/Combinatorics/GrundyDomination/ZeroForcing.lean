module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Zero Forcing, Sequential Forcing Chains, and Z-Grundy Domination

Reusable Layer-3 foundations for the graph zero forcing process, sequential forcing chains,
Z-Grundy dominating sequences, the exact duality $\gamma_{\mathrm{gr}}^Z(G) + Z(G) = |V(G)|$,
and closed-form evaluations on empty, complete, path, and star graphs.

## Main declarations

- **Zero forcing process**: `SimpleGraph.ZeroForces`,
  `SimpleGraph.zeroForces_iff_neighborSet_sdiff_eq_singleton`, `SimpleGraph.zeroForcingStep`,
  `SimpleGraph.zeroForcingClosure`,
  `SimpleGraph.zeroForcingStep_iterate_natCard_eq_zeroForcingClosure`,
  `SimpleGraph.zeroForcingStep_zeroForcingClosure`, `SimpleGraph.zeroForcingClosure_idem`,
  `SimpleGraph.IsZeroForcingSet`, `SimpleGraph.isZeroForcingSet_empty_iff`, and `SimpleGraph.Iso`
  invariance lemmas.
- **Forcing chains & zero forcing number**: `SimpleGraph.forcingPrefix`, `SimpleGraph.IsForcingSeq`,
  `SimpleGraph.IsForcingSeq.subset_zeroForcingClosure`,
  `SimpleGraph.isZeroForcingSet_of_isForcingSeq`,
  `SimpleGraph.exists_isForcingSeq_of_isZeroForcingSet`, `SimpleGraph.zeroForcingNumber`,
  `SimpleGraph.exists_isZeroForcingSet_ncard_eq`, `SimpleGraph.le_zeroForcingNumber_iff`,
  `SimpleGraph.zeroForcingNumber_eq_zero_iff`, `SimpleGraph.Iso.zeroForcingNumber_eq`.
- **Z-Grundy domination & duality**: `SimpleGraph.zGrundyFootprint`, `SimpleGraph.IsZGrundySeq`,
  `SimpleGraph.isZGrundySeq_cons_iff`, `SimpleGraph.IsZGrundySeq.nodup`,
  `SimpleGraph.zGrundyDominationNumber`, `SimpleGraph.exists_isZGrundySeq_length_eq`,
  `SimpleGraph.IsForcingSeq.isZGrundySeq_map_fst`,
  `SimpleGraph.IsZGrundySeq.exists_isZeroForcingSet_ncard_add_length`,
  `SimpleGraph.zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard`,
  `SimpleGraph.zGrundyDominationNumber_add_zeroForcingNumber_eq_card`.
- **Exact evaluations**: `SimpleGraph.zGrundyDominationNumber_bot`,
  `SimpleGraph.zeroForcingNumber_bot`, `SimpleGraph.zGrundyDominationNumber_top`,
  `SimpleGraph.zeroForcingNumber_top`, `SimpleGraph.zeroForcingNumber_pathGraph`,
  `SimpleGraph.zGrundyDominationNumber_pathGraph`, `SimpleGraph.zGrundyDominationNumber_starGraph`,
  `SimpleGraph.zeroForcingNumber_starGraph`.

## References

* Rebekah Herrman, Stephen G. Z. Smith, *A Proof of the Grundy domination strong product
  conjecture*, arXiv:2212.04565 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Zero Forcing Process -/

section ZeroForcing

variable {V W : Type*}

/-- Vertex `u` **zero-forces** `v` in `G` with respect to the currently colored set `B` if `u ∈ B`,
`v ∉ B`, `u` is adjacent to `v`, and `v` is the unique neighbor of `u` outside `B`. -/
def ZeroForces (G : SimpleGraph V) (B : Set V) (u v : V) : Prop :=
  u ∈ B ∧ v ∉ B ∧ G.Adj u v ∧ ∀ w, G.Adj u w → w ∉ B → w = v

lemma zeroForces_def (G : SimpleGraph V) (B : Set V) (u v : V) :
    G.ZeroForces B u v = (u ∈ B ∧ v ∉ B ∧ G.Adj u v ∧ ∀ w, G.Adj u w → w ∉ B → w = v) := rfl

@[simp, grind =]
lemma zeroForces_iff (G : SimpleGraph V) (B : Set V) (u v : V) :
    G.ZeroForces B u v ↔ u ∈ B ∧ v ∉ B ∧ G.Adj u v ∧ ∀ w, G.Adj u w → w ∉ B → w = v := Iff.rfl

/-- Vertex `u` zero-forces `v` from `B` iff `u ∈ B` and `N(u) \ B = {v}`. -/
theorem zeroForces_iff_neighborSet_sdiff_eq_singleton (G : SimpleGraph V) (B : Set V) (u v : V) :
    G.ZeroForces B u v ↔ u ∈ B ∧ G.neighborSet u \ B = {v} := by
  refine ⟨fun ⟨hu, hv, hadj, huniq⟩ ↦ ⟨hu, Set.ext fun w ↦ ?_⟩, fun ⟨hu, heq⟩ ↦ ?_⟩
  · simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨fun ⟨haw, hwB⟩ ↦ huniq w haw hwB, fun h ↦ h ▸ ⟨hadj, hv⟩⟩
  · have hvmem : v ∈ G.neighborSet u \ B := heq.symm ▸ Set.mem_singleton v
    exact ⟨hu, hvmem.2, hvmem.1, fun w haw hwB ↦ Set.mem_singleton_iff.mp (heq ▸ ⟨haw, hwB⟩)⟩

lemma ZeroForces.unique_target {G : SimpleGraph V} {B : Set V} {u v w : V}
    (hv : G.ZeroForces B u v) (hw : G.ZeroForces B u w) : v = w :=
  hw.2.2.2 v hv.2.2.1 hv.2.1

lemma Iso.zeroForces_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (B : Set V) (u v : V) : H.ZeroForces (e '' B) (e u) (e v) ↔ G.ZeroForces B u v := by
  simp only [SimpleGraph.zeroForces_iff, e.injective.mem_set_image, e.map_adj_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · exact fun h w haw hwB ↦
      e.injective <| h (e w) (e.map_adj_iff.mpr haw) (by simpa [e.injective.mem_set_image])
  · intro h w' haw' hw'B; obtain ⟨w, rfl⟩ := e.surjective w'
    exact congrArg e <| h w (e.map_adj_iff.mp haw')
      (by simpa [e.injective.mem_set_image] using hw'B)

/-- Positive witness for `SimpleGraph.ZeroForces` on the nontrivial graph `pathGraph 2`. -/
theorem zeroForces_pathGraph_two : (pathGraph 2).ZeroForces {0} 0 1 := by
  refine ⟨by simp, by simp, by simp [pathGraph_adj], fun w hw hw0 ↦ ?_⟩
  fin_cases w <;> simp_all

/-- Negative witness for `SimpleGraph.ZeroForces` on the nontrivial graph `pathGraph 2`. -/
theorem not_zeroForces_pathGraph_two : ¬ (pathGraph 2).ZeroForces ∅ 0 1 := by simp

/-- One synchronous round of the zero forcing color-change rule from `B` in `G`. -/
def zeroForcingStep (G : SimpleGraph V) (B : Set V) : Set V :=
  B ∪ {v : V | ∃ u, G.ZeroForces B u v}

lemma zeroForcingStep_def (G : SimpleGraph V) (B : Set V) :
    G.zeroForcingStep B = B ∪ {v : V | ∃ u, G.ZeroForces B u v} := rfl

@[simp, grind =]
lemma mem_zeroForcingStep (G : SimpleGraph V) (B : Set V) (v : V) :
    v ∈ G.zeroForcingStep B ↔ v ∈ B ∨ ∃ u, G.ZeroForces B u v := Iff.rfl

@[simp]
lemma zeroForcingStep_empty (G : SimpleGraph V) : G.zeroForcingStep ∅ = ∅ := by ext v; simp

lemma subset_zeroForcingStep (G : SimpleGraph V) (B : Set V) : B ⊆ G.zeroForcingStep B :=
  fun _ hv ↦ Or.inl hv

lemma zeroForcingStep_mono {G : SimpleGraph V} {B C : Set V} (hBC : B ⊆ C) :
    G.zeroForcingStep B ⊆ G.zeroForcingStep C := fun v hv ↦ hv.elim (fun h ↦ Or.inl (hBC h))
  fun ⟨u, hu, _, hadj, huniq⟩ ↦ (em (v ∈ C)).imp_right fun hvC ↦
    ⟨u, hBC hu, hvC, hadj, fun w haw hwC ↦ huniq w haw fun hwB ↦ hwC (hBC hwB)⟩

lemma Iso.image_zeroForcingStep {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (B : Set V) :
    e '' G.zeroForcingStep B = H.zeroForcingStep (e '' B) := by
  ext w; obtain ⟨v, rfl⟩ := e.surjective w
  simp only [e.injective.mem_set_image, mem_zeroForcingStep]
  refine or_congr_right ⟨fun ⟨u, hu⟩ ↦ ⟨e u, (e.zeroForces_iff B u v).mpr hu⟩, fun ⟨u', hu'⟩ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective u'; exact ⟨u, (e.zeroForces_iff B u v).mp hu'⟩

/-- The **zero forcing closure** (derived set) of `B` in `G`: the union of all finite iterates of
`SimpleGraph.zeroForcingStep`. -/
def zeroForcingClosure (G : SimpleGraph V) (B : Set V) : Set V :=
  ⋃ n : ℕ, (G.zeroForcingStep)^[n] B

lemma zeroForcingClosure_def (G : SimpleGraph V) (B : Set V) :
    G.zeroForcingClosure B = ⋃ n : ℕ, (G.zeroForcingStep)^[n] B := rfl

@[simp, grind =]
lemma mem_zeroForcingClosure (G : SimpleGraph V) (B : Set V) (v : V) :
    v ∈ G.zeroForcingClosure B ↔ ∃ n : ℕ, v ∈ (G.zeroForcingStep)^[n] B := Set.mem_iUnion

lemma subset_zeroForcingClosure (G : SimpleGraph V) (B : Set V) : B ⊆ G.zeroForcingClosure B :=
  Set.subset_iUnion (fun n ↦ (G.zeroForcingStep)^[n] B) 0

lemma zeroForcingClosure_mono {G : SimpleGraph V} {B C : Set V} (hBC : B ⊆ C) :
    G.zeroForcingClosure B ⊆ G.zeroForcingClosure C :=
  Set.iUnion_mono fun n ↦ Nat.rec hBC (fun _ ih ↦ by
    simp only [Function.iterate_succ_apply']; exact zeroForcingStep_mono ih) n

lemma zeroForcingStep_subset_zeroForcingClosure (G : SimpleGraph V) (B : Set V) :
    G.zeroForcingStep B ⊆ G.zeroForcingClosure B :=
  Set.subset_iUnion (fun n ↦ (G.zeroForcingStep)^[n] B) 1

@[simp]
lemma zeroForcingClosure_univ (G : SimpleGraph V) : G.zeroForcingClosure Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (G.subset_zeroForcingClosure Set.univ)

@[simp]
lemma zeroForcingClosure_empty (G : SimpleGraph V) : G.zeroForcingClosure ∅ = ∅ :=
  Set.iUnion_eq_empty.mpr fun n ↦ Nat.rec rfl (fun _ ih ↦ by
    rw [Function.iterate_succ_apply', ih, zeroForcingStep_empty]) n

/-- On a finite graph, the zero forcing process stabilizes in at most `Nat.card V` rounds. -/
theorem zeroForcingStep_iterate_natCard_eq_zeroForcingClosure [Finite V]
    (G : SimpleGraph V) (B : Set V) :
    (G.zeroForcingStep)^[Nat.card V] B = G.zeroForcingClosure B := by
  have hmono : ∀ {m n}, m ≤ n → (G.zeroForcingStep)^[m] B ⊆ (G.zeroForcingStep)^[n] B := by
    intro m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact ih.trans (G.subset_zeroForcingStep _)
  refine Set.Subset.antisymm (Set.subset_iUnion (fun n ↦ (G.zeroForcingStep)^[n] B) (Nat.card V)) ?_
  by_cases hstab : ∃ k < Nat.card V, (G.zeroForcingStep)^[k + 1] B = (G.zeroForcingStep)^[k] B
  · obtain ⟨k, hklt, hk⟩ := hstab
    have hconst : ∀ {m}, k ≤ m → (G.zeroForcingStep)^[m] B = (G.zeroForcingStep)^[k] B := by
      intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa [Function.iterate_succ_apply'] using hk
    rw [hconst hklt.le]
    exact Set.iUnion_subset fun n ↦ (le_total n k).elim hmono fun hkn ↦ (hconst hkn).subset
  · push Not at hstab
    have hgrow : ∀ k ≤ Nat.card V, k ≤ ((G.zeroForcingStep)^[k] B).ncard := by
      intro k hk; induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hsub : (G.zeroForcingStep)^[k] B ⊆ (G.zeroForcingStep)^[k + 1] B :=
          (Function.iterate_succ_apply' _ k B).symm ▸ G.subset_zeroForcingStep _
        have hlt := Set.ncard_lt_ncard (hsub.ssubset_of_ne (Ne.symm (hstab k hk))) (Set.toFinite _)
        exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hk)).trans_lt hlt)
    rw [Set.eq_of_subset_of_ncard_le (s := (G.zeroForcingStep)^[Nat.card V] B) (Set.subset_univ _)
      ((Set.ncard_univ V).symm ▸ hgrow (Nat.card V) le_rfl) (Set.toFinite _)]
    exact Set.subset_univ _

/-- The zero forcing closure of `B` in a finite graph is a fixed point of `zeroForcingStep`. -/
theorem zeroForcingStep_zeroForcingClosure [Finite V] (G : SimpleGraph V) (B : Set V) :
    G.zeroForcingStep (G.zeroForcingClosure B) = G.zeroForcingClosure B := by
  refine Set.Subset.antisymm ?_ (G.subset_zeroForcingStep _)
  conv_lhs => rw [← G.zeroForcingStep_iterate_natCard_eq_zeroForcingClosure B,
    ← Function.iterate_succ_apply' G.zeroForcingStep (Nat.card V) B]
  exact Set.subset_iUnion (fun n ↦ (G.zeroForcingStep)^[n] B) (Nat.card V + 1)

/-- The zero forcing closure operator is idempotent on finite graphs. -/
theorem zeroForcingClosure_idem [Finite V] (G : SimpleGraph V) (B : Set V) :
    G.zeroForcingClosure (G.zeroForcingClosure B) = G.zeroForcingClosure B := by
  have hiter : ∀ n, (G.zeroForcingStep)^[n] (G.zeroForcingClosure B) = G.zeroForcingClosure B := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, G.zeroForcingStep_zeroForcingClosure B]
  ext v; simp [mem_zeroForcingClosure, hiter]

lemma Iso.image_zeroForcingClosure {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) : e '' G.zeroForcingClosure B = H.zeroForcingClosure (e '' B) := by
  have hiter : ∀ n, e '' ((G.zeroForcingStep)^[n] B) = (H.zeroForcingStep)^[n] (e '' B) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e.image_zeroForcingStep, ih]
  simp [zeroForcingClosure, Set.image_iUnion, hiter]

/-- A vertex set `B` is a **zero forcing set** of `G` if its zero forcing closure equals
`Set.univ`. -/
def IsZeroForcingSet (G : SimpleGraph V) (B : Set V) : Prop :=
  G.zeroForcingClosure B = Set.univ

lemma isZeroForcingSet_def (G : SimpleGraph V) (B : Set V) :
    G.IsZeroForcingSet B = (G.zeroForcingClosure B = Set.univ) := rfl

@[simp, grind =]
lemma isZeroForcingSet_iff (G : SimpleGraph V) (B : Set V) :
    G.IsZeroForcingSet B ↔ G.zeroForcingClosure B = Set.univ := Iff.rfl

lemma isZeroForcingSet_univ (G : SimpleGraph V) : G.IsZeroForcingSet Set.univ := by simp

lemma IsZeroForcingSet.mono {G : SimpleGraph V} {B C : Set V}
    (hB : G.IsZeroForcingSet B) (hBC : B ⊆ C) : G.IsZeroForcingSet C :=
  Set.eq_univ_of_univ_subset (hB ▸ zeroForcingClosure_mono hBC)

lemma isZeroForcingSet_empty_iff (G : SimpleGraph V) : G.IsZeroForcingSet ∅ ↔ IsEmpty V := by
  rw [isZeroForcingSet_iff, zeroForcingClosure_empty, eq_comm, Set.univ_eq_empty_iff]

lemma Iso.isZeroForcingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) : H.IsZeroForcingSet (e '' B) ↔ G.IsZeroForcingSet B := by
  rw [isZeroForcingSet_iff, isZeroForcingSet_iff, ← e.image_zeroForcingClosure B]
  refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun v ↦
    e.injective.mem_set_image.mp (h ▸ Set.mem_univ (e v)),
    fun h ↦ by rw [h, Set.image_univ, e.surjective.range_eq]⟩

/-- Positive witness for `SimpleGraph.IsZeroForcingSet` on the nontrivial graph `pathGraph 2`. -/
theorem isZeroForcingSet_pathGraph_two : (pathGraph 2).IsZeroForcingSet {0} := by
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  fin_cases v
  · exact (pathGraph 2).subset_zeroForcingClosure {0} (Set.mem_singleton 0)
  · exact (pathGraph 2).zeroForcingStep_subset_zeroForcingClosure {0}
      (Or.inr ⟨0, zeroForces_pathGraph_two⟩)

/-- Negative witness for `SimpleGraph.IsZeroForcingSet` on the nontrivial graph `pathGraph 2`. -/
theorem not_isZeroForcingSet_pathGraph_two : ¬ (pathGraph 2).IsZeroForcingSet ∅ := by
  rw [isZeroForcingSet_empty_iff]; exact not_isEmpty_of_nonempty (Fin 2)

end ZeroForcing

/-! ### 2. Sequential Forcing Chains and Zero Forcing Number -/

section ForcingSequences

variable {V W : Type*}

/-- The set of vertices colored after the first `k` forcing steps of `L` starting from `B`. -/
def forcingPrefix (B : Set V) (L : List (V × V)) (k : ℕ) : Set V :=
  B ∪ {v | v ∈ (L.take k).map Prod.snd}

lemma forcingPrefix_def (B : Set V) (L : List (V × V)) (k : ℕ) :
    forcingPrefix B L k = B ∪ {v | v ∈ (L.take k).map Prod.snd} := rfl

@[simp, grind =]
lemma mem_forcingPrefix (B : Set V) (L : List (V × V)) (k : ℕ) (v : V) :
    v ∈ forcingPrefix B L k ↔ v ∈ B ∨ v ∈ (L.take k).map Prod.snd := Iff.rfl

@[simp]
lemma forcingPrefix_zero (B : Set V) (L : List (V × V)) : forcingPrefix B L 0 = B := by ext v; simp

lemma forcingPrefix_of_length_le (B : Set V) (L : List (V × V)) {k : ℕ} (hk : L.length ≤ k) :
    forcingPrefix B L k = B ∪ {v | v ∈ L.map Prod.snd} := by
  simp [forcingPrefix_def, List.take_of_length_le hk]

lemma forcingPrefix_mono (B : Set V) (L : List (V × V)) {j k : ℕ} (hjk : j ≤ k) :
    forcingPrefix B L j ⊆ forcingPrefix B L k := fun _ h ↦ h.imp_right fun hv ↦
  let ⟨p, hp, heq⟩ := List.mem_map.mp hv
  List.mem_map.mpr ⟨p, List.take_subset_take_left L hjk hp, heq⟩

/-- A list `L` of ordered pairs `(u, v)` is a **forcing sequence** from `B` in `G` if at each
step `i`, vertex `L[i].1` zero-forces `L[i].2` with respect to `forcingPrefix B L i`. -/
def IsForcingSeq (G : SimpleGraph V) (B : Set V) (L : List (V × V)) : Prop :=
  ∀ i : Fin L.length, G.ZeroForces (forcingPrefix B L i) L[i].1 L[i].2

lemma isForcingSeq_def (G : SimpleGraph V) (B : Set V) (L : List (V × V)) :
    G.IsForcingSeq B L = ∀ i : Fin L.length, G.ZeroForces (forcingPrefix B L i) L[i].1 L[i].2 :=
  rfl

@[simp, grind =]
lemma isForcingSeq_iff (G : SimpleGraph V) (B : Set V) (L : List (V × V)) :
    G.IsForcingSeq B L ↔ ∀ i : Fin L.length, G.ZeroForces (forcingPrefix B L i) L[i].1 L[i].2 :=
  Iff.rfl

lemma isForcingSeq_nil (G : SimpleGraph V) (B : Set V) : G.IsForcingSeq B [] := by simp

lemma IsForcingSeq.disjoint_targets {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) : Disjoint B {v | v ∈ L.map Prod.snd} := by
  refine Set.disjoint_left.mpr fun v hvB hvL ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hvL; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact (hL ⟨i, hi⟩).2.1 (Or.inl hvB)

lemma IsForcingSeq.nodup_map_snd {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) : (L.map Prod.snd).Nodup := by
  refine List.nodup_iff_injective_getElem.mpr fun i j hij ↦ ?_
  have hi : i.val < L.length := by simpa using i.isLt
  have hj : j.val < L.length := by simpa using j.isLt
  simp only [List.getElem_map] at hij; by_contra hne
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hj hi hij.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (Fin.val_ne_of_ne (Ne.symm hne)))
  · exact (hL ⟨j.val, hj⟩).2.1 (hij ▸ Or.inr (List.mem_map.mpr
      ⟨L[i.val], List.mem_take_iff_getElem.mpr ⟨i.val, lt_min hlt hi, rfl⟩, rfl⟩))

private lemma IsForcingSeq.append {G : SimpleGraph V} {B : Set V} {L₁ L₂ : List (V × V)}
    (h₁ : G.IsForcingSeq B L₁) (h₂ : G.IsForcingSeq (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂) :
    G.IsForcingSeq B (L₁ ++ L₂) := by
  intro i; by_cases hi : i.val < L₁.length
  · rw [show forcingPrefix B (L₁ ++ L₂) i.val = forcingPrefix B L₁ i.val by
      simp [forcingPrefix_def, List.take_append_of_le_length hi.le]]
    simpa [List.getElem_append_left hi] using h₁ ⟨i.val, hi⟩
  · have hlen : i.val < L₁.length + L₂.length := List.length_append ▸ i.isLt
    rw [show forcingPrefix B (L₁ ++ L₂) i.val =
        forcingPrefix (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂ (i.val - L₁.length) by
      ext v; simp only [mem_forcingPrefix, List.take_append,
        List.take_of_length_le (Nat.le_of_not_lt hi), List.map_append, List.mem_append,
        Set.mem_union, Set.mem_ofPred_eq]; tauto]
    simpa [List.getElem_append_right (Nat.le_of_not_lt hi)] using h₂ ⟨i.val - L₁.length, by omega⟩

/-- Every vertex forced along a forcing sequence from `B` belongs to `G.zeroForcingClosure B`. -/
theorem IsForcingSeq.subset_zeroForcingClosure {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq B L) :
    B ∪ {v | v ∈ L.map Prod.snd} ⊆ G.zeroForcingClosure B := by
  have hstep : ∀ k ≤ L.length, forcingPrefix B L k ⊆ (G.zeroForcingStep)^[k] B := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < L.length := hk
      rw [show forcingPrefix B L (k + 1) = insert L[k].2 (forcingPrefix B L k) by
        ext v; simp only [mem_forcingPrefix, List.take_succ_eq_append_getElem hklt, List.map_append,
          List.map_singleton, List.mem_append, List.mem_singleton, Set.mem_insert_iff]; tauto,
        Function.iterate_succ_apply']
      exact Set.insert_subset (zeroForcingStep_mono (ih hklt.le) (Or.inr ⟨L[k].1, hL ⟨k, hklt⟩⟩))
        ((ih hklt.le).trans (G.subset_zeroForcingStep _))
  rw [← forcingPrefix_of_length_le B L le_rfl]
  exact (hstep L.length le_rfl).trans
    (Set.subset_iUnion (fun n ↦ (G.zeroForcingStep)^[n] B) L.length)

/-- If a forcing sequence from `B` reaches every vertex of `G`, then `B` is a zero forcing set. -/
theorem isZeroForcingSet_of_isForcingSeq {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) (huniv : B ∪ {v | v ∈ L.map Prod.snd} = Set.univ) :
    G.IsZeroForcingSet B :=
  Set.eq_univ_of_univ_subset (huniv ▸ hL.subset_zeroForcingClosure)

private lemma exists_isForcingSeq_zeroForcingStep [Finite V] (G : SimpleGraph V) (C : Set V) :
    ∃ L : List (V × V), G.IsForcingSeq C L ∧
      C ∪ {v | v ∈ L.map Prod.snd} = G.zeroForcingStep C := by
  classical
  let D : Set V := G.zeroForcingStep C \ C
  let l : List V := (Set.toFinite D).toFinset.toList
  have hlnodup : l.Nodup := Finset.nodup_toList _
  have hlmem : ∀ v, v ∈ l ↔ v ∈ D := fun v ↦ by simp [l]
  have hforce : ∀ v ∈ D, ∃ u, G.ZeroForces C u v := fun v ⟨hs, hC⟩ ↦ hs.resolve_left hC
  let f : V → V := fun v ↦ if hv : v ∈ D then Classical.choose (hforce v hv) else v
  let L : List (V × V) := l.map fun v ↦ (f v, v)
  have hmap : L.map Prod.snd = l := by simp [L, Function.comp_def]
  refine ⟨L, fun i ↦ ?_, ?_⟩
  · have hi : i.val < l.length := by simpa [L] using i.isLt
    have hli : l[i.val] ∈ D := (hlmem _).mp (List.getElem_mem hi)
    have hzf : G.ZeroForces C (f l[i.val]) l[i.val] := by
      simpa [f, hli] using Classical.choose_spec (hforce l[i.val] hli)
    have hsubC : C ⊆ forcingPrefix C L i.val := fun _ h ↦ Or.inl h
    have hnotmem : l[i.val] ∉ forcingPrefix C L i.val := by
      rintro (hC | htake)
      · exact hli.2 hC
      · simp only [L, List.map_take, List.map_map, Function.comp_def, List.map_id'] at htake
        obtain ⟨j, hj, hjeq⟩ := List.mem_take_iff_getElem.mp htake
        have hji : j = i.val := Fin.val_eq_of_eq <| (List.nodup_iff_injective_getElem.mp hlnodup)
          (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i.val, hi⟩) hjeq
        omega
    simpa [L, List.getElem_map] using
      (show G.ZeroForces (forcingPrefix C L i.val) (f l[i.val]) l[i.val] from
        ⟨hsubC hzf.1, hnotmem, hzf.2.2.1,
          fun w haw hwP ↦ hzf.2.2.2 w haw fun hwC ↦ hwP (hsubC hwC)⟩)
  · ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, hmap, hlmem, D, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hvC ↦ G.subset_zeroForcingStep C hvC) (fun hvD ↦ hvD.1),
      fun hv ↦ by by_cases hvC : v ∈ C <;> simp [hv, hvC]⟩

/-- Every zero forcing set `B` in a finite graph admits a sequential forcing chain covering `V \ B`
without repeating targets and satisfying `B.ncard + L.length = Nat.card V`. -/
theorem exists_isForcingSeq_of_isZeroForcingSet [Finite V] {G : SimpleGraph V} {B : Set V}
    (hB : G.IsZeroForcingSet B) :
    ∃ L : List (V × V), G.IsForcingSeq B L ∧ (L.map Prod.snd).Nodup ∧
      Disjoint B {v | v ∈ L.map Prod.snd} ∧ B ∪ {v | v ∈ L.map Prod.snd} = Set.univ ∧
      B.ncard + L.length = Nat.card V := by
  have hiter : ∀ n, ∃ L : List (V × V),
      G.IsForcingSeq B L ∧ B ∪ {v | v ∈ L.map Prod.snd} = (G.zeroForcingStep)^[n] B := by
    intro n; induction n with
    | zero => exact ⟨[], G.isForcingSeq_nil B, by simp⟩
    | succ n ih =>
      obtain ⟨L₁, hL₁, heq₁⟩ := ih
      obtain ⟨L₂, hL₂, heq₂⟩ := exists_isForcingSeq_zeroForcingStep G ((G.zeroForcingStep)^[n] B)
      refine ⟨L₁ ++ L₂, hL₁.append (heq₁.symm ▸ hL₂), ?_⟩
      rw [Function.iterate_succ_apply', ← heq₂, ← heq₁]; ext v; simp [or_assoc]
  obtain ⟨L, hL, huniv⟩ := hiter (Nat.card V)
  rw [G.zeroForcingStep_iterate_natCard_eq_zeroForcingClosure B, hB] at huniv
  refine ⟨L, hL, hL.nodup_map_snd, hL.disjoint_targets, huniv, ?_⟩
  classical
  have hTcard : ({v | v ∈ L.map Prod.snd} : Set V).ncard = L.length := by
    rw [show ({v | v ∈ L.map Prod.snd} : Set V) = ((L.map Prod.snd).toFinset : Set V) by ext; simp,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup hL.nodup_map_snd, List.length_map]
  rw [← hTcard, ← Set.ncard_union_eq hL.disjoint_targets (Set.toFinite _) (Set.toFinite _), huniv,
    Set.ncard_univ]

/-- The **zero forcing number** $Z(G)$ of a graph `G`: the minimum cardinality of a zero forcing
set in `G` (meaningful for `[Finite V]`, where `Set.ncard` agrees with finite cardinality). -/
noncomputable def zeroForcingNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ B : Set V, G.IsZeroForcingSet B ∧ B.ncard = k}

lemma zeroForcingNumber_def (G : SimpleGraph V) :
    G.zeroForcingNumber = sInf {k : ℕ | ∃ B : Set V, G.IsZeroForcingSet B ∧ B.ncard = k} := rfl

/-- Every graph admits a zero forcing set attaining `SimpleGraph.zeroForcingNumber`. -/
theorem exists_isZeroForcingSet_ncard_eq (G : SimpleGraph V) :
    ∃ B : Set V, G.IsZeroForcingSet B ∧ B.ncard = G.zeroForcingNumber :=
  Nat.sInf_mem (s := {k : ℕ | ∃ B : Set V, G.IsZeroForcingSet B ∧ B.ncard = k})
    ⟨Nat.card V, Set.univ, G.isZeroForcingSet_univ, Set.ncard_univ V⟩

lemma zeroForcingNumber_le_of_isZeroForcingSet {G : SimpleGraph V} {B : Set V}
    (hB : G.IsZeroForcingSet B) : G.zeroForcingNumber ≤ B.ncard := Nat.sInf_le ⟨B, hB, rfl⟩

lemma le_zeroForcingNumber_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.zeroForcingNumber ↔ ∀ B : Set V, G.IsZeroForcingSet B → k ≤ B.ncard := by
  refine ⟨fun hk B hB ↦ hk.trans (G.zeroForcingNumber_le_of_isZeroForcingSet hB), fun h ↦ ?_⟩
  obtain ⟨B, hB, hcard⟩ := G.exists_isZeroForcingSet_ncard_eq; exact hcard ▸ h B hB

lemma zeroForcingNumber_le_natCard (G : SimpleGraph V) : G.zeroForcingNumber ≤ Nat.card V :=
  (G.zeroForcingNumber_le_of_isZeroForcingSet G.isZeroForcingSet_univ).trans_eq (Set.ncard_univ V)

lemma zeroForcingNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.zeroForcingNumber ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.zeroForcingNumber_le_natCard

lemma zeroForcingNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.zeroForcingNumber = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_,
    fun _ ↦ Nat.eq_zero_of_le_zero (by simpa using G.zeroForcingNumber_le_natCard)⟩
  obtain ⟨B, hB, hcard⟩ := G.exists_isZeroForcingSet_ncard_eq
  exact G.isZeroForcingSet_empty_iff.mp
    ((Set.ncard_eq_zero (Set.toFinite B)).mp (hcard.trans h) ▸ hB)

lemma one_le_zeroForcingNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.zeroForcingNumber :=
  Nat.pos_of_ne_zero fun h ↦ not_isEmpty_of_nonempty V (G.zeroForcingNumber_eq_zero_iff.mp h)

lemma Iso.zeroForcingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.zeroForcingNumber = H.zeroForcingNumber := by
  rw [zeroForcingNumber_def, zeroForcingNumber_def]; congr 1; ext k
  refine ⟨fun ⟨B, hB, hk⟩ ↦ ⟨e '' B, (e.isZeroForcingSet_image_iff B).mpr hB,
      by rw [Set.ncard_image_of_injective B e.injective, hk]⟩,
    fun ⟨C, hC, hk⟩ ↦ ⟨e.symm '' C, (e.symm.isZeroForcingSet_image_iff C).mpr hC,
      by rw [Set.ncard_image_of_injective C e.symm.injective, hk]⟩⟩

end ForcingSequences

/-! ### 3. Z-Grundy Domination and Exact Duality -/

section ZGrundy

variable {V W : Type*}

/-- The **Z-footprint** of the `i`-th vertex `S[i]` in a sequence `S`: the open neighbors of `S[i]`
lying outside the closed neighborhoods of all strictly earlier vertices `S[j]` (`j < i`). -/
def zGrundyFootprint (G : SimpleGraph V) (S : List V) (i : Fin S.length) : Set V :=
  G.neighborSet S[i] \ ⋃ (j : Fin S.length) (_ : j < i), G.closedNeighborSet S[j]

lemma zGrundyFootprint_def (G : SimpleGraph V) (S : List V) (i : Fin S.length) :
    G.zGrundyFootprint S i =
      G.neighborSet S[i] \ ⋃ (j : Fin S.length) (_ : j < i), G.closedNeighborSet S[j] := rfl

@[simp, grind =]
lemma mem_zGrundyFootprint_iff (G : SimpleGraph V) (S : List V) (i : Fin S.length) (v : V) :
    v ∈ G.zGrundyFootprint S i ↔
      G.Adj S[i] v ∧ ∀ j : Fin S.length, j < i → v ≠ S[j] ∧ ¬ G.Adj S[j] v := by
  simp [zGrundyFootprint_def, not_or]

lemma zGrundyFootprint_subset_neighborSet (G : SimpleGraph V) (S : List V) (i : Fin S.length) :
    G.zGrundyFootprint S i ⊆ G.neighborSet S[i] := Set.sdiff_subset

/-- A vertex sequence `S` is a **Z-Grundy dominating sequence** (or **Z-sequence**) of `G` if
every vertex `S[i]` has a nonempty Z-footprint. -/
def IsZGrundySeq (G : SimpleGraph V) (S : List V) : Prop :=
  ∀ i : Fin S.length, (G.zGrundyFootprint S i).Nonempty

lemma isZGrundySeq_def (G : SimpleGraph V) (S : List V) :
    G.IsZGrundySeq S = ∀ i : Fin S.length, (G.zGrundyFootprint S i).Nonempty := rfl

@[simp, grind =]
lemma isZGrundySeq_iff (G : SimpleGraph V) (S : List V) :
    G.IsZGrundySeq S ↔ ∀ i : Fin S.length, (G.zGrundyFootprint S i).Nonempty := Iff.rfl

lemma isZGrundySeq_nil (G : SimpleGraph V) : G.IsZGrundySeq [] := by simp

lemma isZGrundySeq_singleton_iff (G : SimpleGraph V) (v : V) :
    G.IsZGrundySeq [v] ↔ (G.neighborSet v).Nonempty := by
  refine ⟨fun h ↦ let ⟨w, hw⟩ := h 0; ⟨w, ((G.mem_zGrundyFootprint_iff [v] 0 w).mp hw).1⟩,
    fun ⟨w, hw⟩ i ↦ ?_⟩
  fin_cases i
  exact ⟨w, (G.mem_zGrundyFootprint_iff [v] 0 w).mpr
    ⟨hw, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩⟩

lemma isZGrundySeq_cons_iff (G : SimpleGraph V) (v : V) (S : List V) :
    G.IsZGrundySeq (v :: S) ↔
      (G.neighborSet v).Nonempty ∧
        ∀ i : Fin S.length, (G.zGrundyFootprint S i \ G.closedNeighborSet v).Nonempty := by
  have hfoot : ∀ (i : Fin S.length) (w : V),
      w ∈ G.zGrundyFootprint (v :: S) i.succ ↔
        w ∈ G.zGrundyFootprint S i \ G.closedNeighborSet v := by
    intro i w
    simp only [mem_zGrundyFootprint_iff, Set.mem_sdiff, mem_closedNeighborSet, not_or,
      Fin.getElem_fin]
    refine ⟨fun ⟨hadj, hall⟩ ↦ ?_, fun ⟨⟨hadj, hall⟩, hne, hnadj⟩ ↦ ⟨hadj, fun j hj ↦ ?_⟩⟩
    · have h0 := hall 0 (Fin.succ_pos i)
      exact ⟨⟨hadj, fun j hj ↦ by simpa using hall j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩,
        h0.1, h0.2⟩
    · cases j using Fin.cases with
      | zero => exact ⟨hne, hnadj⟩
      | succ m => exact hall m (Fin.succ_lt_succ_iff.mp hj)
  refine ⟨fun h ↦ ⟨let ⟨w, hw⟩ := h 0; ⟨w, ((G.mem_zGrundyFootprint_iff _ 0 w).mp hw).1⟩,
      fun i ↦ let ⟨w, hw⟩ := h i.succ; ⟨w, (hfoot i w).mp hw⟩⟩,
    fun ⟨⟨w₀, hw₀⟩, htail⟩ i ↦ ?_⟩
  cases i using Fin.cases with
  | zero => exact ⟨w₀, (G.mem_zGrundyFootprint_iff _ 0 w₀).mpr
      ⟨hw₀, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩⟩
  | succ k => obtain ⟨w, hw⟩ := htail k; exact ⟨w, (hfoot k w).mpr hw⟩

lemma IsZGrundySeq.nodup {G : SimpleGraph V} {S : List V} (hS : G.IsZGrundySeq S) : S.Nodup := by
  refine List.nodup_iff_injective_getElem.mpr fun i j hij ↦ ?_
  dsimp only at hij; by_contra hne
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (Fin.val_ne_of_ne (Ne.symm hne)))
  · obtain ⟨w, hw⟩ := hS j; have ⟨hadj, hall⟩ := (G.mem_zGrundyFootprint_iff S j w).mp hw
    exact (hall i hlt).2 (hij ▸ hadj)

lemma IsZGrundySeq.length_le_natCard [Finite V] {G : SimpleGraph V} {S : List V}
    (hS : G.IsZGrundySeq S) : S.length ≤ Nat.card V := by
  classical
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup hS.nodup]
  exact S.toFinset.card_le_univ

lemma Iso.isZGrundySeq_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : List V) :
    H.IsZGrundySeq (S.map e) ↔ G.IsZGrundySeq S := by
  have hstep : ∀ (i : Fin S.length) (w : V),
      e w ∈ H.zGrundyFootprint (S.map e) ⟨i.val, by simp⟩ ↔ w ∈ G.zGrundyFootprint S i := by
    intro i w
    simp only [mem_zGrundyFootprint_iff, Fin.getElem_fin, List.getElem_map, e.map_adj_iff]
    refine and_congr_right fun _ ↦ ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
    · simpa [e.injective.eq_iff, e.map_adj_iff] using h ⟨j.val, by simp⟩ hj
    · have hj' : j.val < S.length := by simpa using j.isLt
      simpa [e.injective.eq_iff, e.map_adj_iff] using h ⟨j.val, hj'⟩ hj
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨w', hw'⟩ := h ⟨i.val, by simp⟩; obtain ⟨w, rfl⟩ := e.surjective w'
    exact ⟨w, (hstep i w).mp hw'⟩
  · have hi : i.val < S.length := by simpa using i.isLt
    obtain ⟨w, hw⟩ := h ⟨i.val, hi⟩; exact ⟨e w, (hstep ⟨i.val, hi⟩ w).mpr hw⟩

/-- Positive witness for `SimpleGraph.IsZGrundySeq` on the nontrivial graph `pathGraph 2`. -/
theorem isZGrundySeq_pathGraph_two : (pathGraph 2).IsZGrundySeq [0] :=
  (isZGrundySeq_singleton_iff _ _).mpr ⟨1, by simp [pathGraph_adj]⟩

/-- Negative witness for `SimpleGraph.IsZGrundySeq` on the nontrivial graph `pathGraph 2`. -/
theorem not_isZGrundySeq_pathGraph_two : ¬ (pathGraph 2).IsZGrundySeq [0, 1] := by
  intro h; obtain ⟨w, hw⟩ := h ⟨1, by simp⟩
  have ⟨hadj, hall⟩ := ((pathGraph 2).mem_zGrundyFootprint_iff [0, 1] ⟨1, by simp⟩ w).mp hw
  have h0 := hall ⟨0, by simp⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  fin_cases w <;> simp_all [pathGraph_adj]

/-- The **Z-Grundy domination number** $\gamma_{\mathrm{gr}}^Z(G)$: the maximum length of a
Z-Grundy dominating sequence in `G` (meaningful for `[Finite V]`, where sequence lengths are
bounded above by `Nat.card V`). -/
noncomputable def zGrundyDominationNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : List V, G.IsZGrundySeq S ∧ S.length = k}

lemma zGrundyDominationNumber_def (G : SimpleGraph V) :
    G.zGrundyDominationNumber =
      sSup {k : ℕ | ∃ S : List V, G.IsZGrundySeq S ∧ S.length = k} := rfl

lemma bddAbove_zGrundySeq_lengths [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : List V, G.IsZGrundySeq S ∧ S.length = k} :=
  ⟨Nat.card V, fun _ ⟨_, hS, hk⟩ ↦ hk ▸ hS.length_le_natCard⟩

lemma IsZGrundySeq.length_le_zGrundyDominationNumber [Finite V] {G : SimpleGraph V} {S : List V}
    (hS : G.IsZGrundySeq S) : S.length ≤ G.zGrundyDominationNumber :=
  le_csSup G.bddAbove_zGrundySeq_lengths ⟨S, hS, rfl⟩

lemma zGrundyDominationNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.zGrundyDominationNumber ≤ k ↔ ∀ S : List V, G.IsZGrundySeq S → S.length ≤ k :=
  ⟨fun hk _ hS ↦ hS.length_le_zGrundyDominationNumber.trans hk,
    fun h ↦ csSup_le ⟨0, [], G.isZGrundySeq_nil, rfl⟩ fun _ ⟨S, hS, hk⟩ ↦ hk ▸ h S hS⟩

/-- Every finite graph admits a Z-Grundy sequence attaining
`SimpleGraph.zGrundyDominationNumber`. -/
theorem exists_isZGrundySeq_length_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : List V, G.IsZGrundySeq S ∧ S.length = G.zGrundyDominationNumber :=
  Nat.sSup_mem (s := {k : ℕ | ∃ S : List V, G.IsZGrundySeq S ∧ S.length = k})
    ⟨0, [], G.isZGrundySeq_nil, rfl⟩ G.bddAbove_zGrundySeq_lengths

lemma zGrundyDominationNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    G.zGrundyDominationNumber ≤ Nat.card V :=
  G.zGrundyDominationNumber_le_iff.mpr fun _ hS ↦ hS.length_le_natCard

lemma Iso.zGrundyDominationNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.zGrundyDominationNumber = H.zGrundyDominationNumber := by
  rw [zGrundyDominationNumber_def, zGrundyDominationNumber_def]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hk⟩ ↦ ⟨S.map e, (e.isZGrundySeq_map_iff S).mpr hS, by simpa using hk⟩,
    fun ⟨T, hT, hk⟩ ↦ ⟨T.map e.symm, (e.symm.isZGrundySeq_map_iff T).mpr hT, by simpa using hk⟩⟩

/-- The sequence of forcing vertices of any forcing sequence is a Z-Grundy dominating sequence. -/
theorem IsForcingSeq.isZGrundySeq_map_fst {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    (hL : G.IsForcingSeq B L) : G.IsZGrundySeq (L.map Prod.fst) := by
  intro i; have hi : i.val < L.length := by simpa using i.isLt
  have hfi := hL ⟨i.val, hi⟩
  refine ⟨L[i.val].2, (G.mem_zGrundyFootprint_iff (L.map Prod.fst) i L[i.val].2).mpr
    ⟨by simpa using hfi.2.2.1, fun j hj ↦ ?_⟩⟩
  have hj' : j.val < L.length := by simpa using j.isLt
  have hfj := hL ⟨j.val, hj'⟩; have hsub := forcingPrefix_mono B L (Nat.le_of_lt hj)
  have hne : L[i.val].2 ≠ L[j.val].1 := fun heq ↦ hfi.2.1 (heq ▸ hsub hfj.1)
  have hnadj : ¬ G.Adj L[j.val].1 L[i.val].2 := fun hadj ↦ by
    have heq := hfj.2.2.2 L[i.val].2 hadj fun hmem ↦ hfi.2.1 (hsub hmem)
    exact hfi.2.1 (heq ▸ Or.inr (List.mem_map.mpr
      ⟨L[j.val], List.mem_take_iff_getElem.mpr ⟨j.val, lt_min hj hj', rfl⟩, rfl⟩))
  simpa using ⟨hne, hnadj⟩

/-- From any Z-Grundy dominating sequence `S` in a finite graph, the complement of a choice of
footprint witnesses is a zero forcing set `B` with `B.ncard + S.length = Nat.card V`. -/
theorem IsZGrundySeq.exists_isZeroForcingSet_ncard_add_length [Finite V] {G : SimpleGraph V}
    {S : List V} (hS : G.IsZGrundySeq S) :
    ∃ B : Set V, G.IsZeroForcingSet B ∧ B.ncard + S.length = Nat.card V := by
  let y : Fin S.length → V := fun i ↦ Classical.choose (hS i)
  have hy : ∀ i : Fin S.length, y i ∈ G.zGrundyFootprint S i := fun i ↦ Classical.choose_spec (hS i)
  have hy_inj : Function.Injective y := by
    intro i j hij; by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
        (Fin.val_ne_of_ne (Ne.symm hne)))
    · exact (((G.mem_zGrundyFootprint_iff S j (y j)).mp (hy j)).2 i hlt).2
        (hij ▸ ((G.mem_zGrundyFootprint_iff S i (y i)).mp (hy i)).1)
  let B : Set V := (Set.range y)ᶜ
  let L : List (V × V) := List.ofFn fun i : Fin S.length ↦ (S[i], y i)
  have hLlen : L.length = S.length := List.length_ofFn
  have hL_take : ∀ (k : ℕ) (v : V),
      v ∈ (L.take k).map Prod.snd ↔ ∃ j : Fin S.length, j.val < k ∧ y j = v := by
    intro k v; simp only [List.mem_map, List.mem_take_iff_getElem]
    refine ⟨fun ⟨p, ⟨m, hm, hp⟩, hv⟩ ↦ let ⟨hmk, hmL⟩ := lt_min_iff.mp hm
        ⟨⟨m, hLlen ▸ hmL⟩, hmk, by simpa [L, ← hp] using hv⟩,
      fun ⟨j, hjk, hjeq⟩ ↦ ⟨L[j.val]'(by omega), ⟨j.val, by omega, rfl⟩, by simp [L, hjeq]⟩⟩
  have hforce : G.IsForcingSeq B L := by
    intro i; let i' : Fin S.length := ⟨i.val, hLlen ▸ i.isLt⟩
    have hyi := (G.mem_zGrundyFootprint_iff S i' (y i')).mp (hy i')
    rw [show L[i] = (S[i'], y i') by simp [L, i']]
    refine ⟨?_, ?_, hyi.1, fun w hadj hwP ↦ ?_⟩
    · by_cases hmem : S[i'] ∈ Set.range y
      · obtain ⟨j, hj⟩ := hmem
        have hlt : j.val < i'.val := lt_trichotomy j i' |>.elim id fun h ↦ h.elim
          (fun h ↦ absurd (h ▸ hj) (G.ne_of_adj hyi.1).symm)
          (fun h ↦ absurd hj (((G.mem_zGrundyFootprint_iff S j (y j)).mp (hy j)).2 i' h).1)
        exact Or.inr ((hL_take i.val S[i']).mpr ⟨j, hlt, hj⟩)
      · exact Or.inl hmem
    · rintro (hB | htake)
      · exact hB ⟨i', rfl⟩
      · obtain ⟨j, hjlt, hjeq⟩ := (hL_take i.val (y i')).mp htake
        exact absurd (hy_inj hjeq) (Fin.ne_of_lt hjlt)
    · obtain ⟨j, rfl⟩ : w ∈ Set.range y := by by_contra hnot; exact hwP (Or.inl hnot)
      rcases lt_trichotomy j i' with hlt | rfl | hgt
      · exact absurd (Or.inr ((hL_take i.val (y j)).mpr ⟨j, hlt, rfl⟩)) hwP
      · rfl
      · exact absurd hadj (((G.mem_zGrundyFootprint_iff S j (y j)).mp (hy j)).2 i' hgt).2
  refine ⟨B, isZeroForcingSet_of_isForcingSeq hforce ?_, ?_⟩
  · ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, B, Set.mem_compl_iff, Set.mem_univ,
      iff_true, show v ∈ L.map Prod.snd ↔ v ∈ Set.range y by simp [L]]; exact em' _
  · rw [← Nat.card_fin S.length, ← Set.ncard_range_of_injective hy_inj,
      ← Set.ncard_union_eq (s := B) disjoint_compl_left (Set.toFinite _) (Set.toFinite _),
      Set.compl_union_self, Set.ncard_univ]

/-- **Exact Z-Grundy / Zero Forcing Duality**: for every finite graph `G`,
$\gamma_{\mathrm{gr}}^Z(G) + Z(G) = |V(G)|$. -/
theorem zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard [Finite V] (G : SimpleGraph V) :
    G.zGrundyDominationNumber + G.zeroForcingNumber = Nat.card V := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hSlen⟩ := G.exists_isZGrundySeq_length_eq
    obtain ⟨B, hB, hsum⟩ := hS.exists_isZeroForcingSet_ncard_add_length
    have hZ := G.zeroForcingNumber_le_of_isZeroForcingSet hB; omega
  · obtain ⟨B, hB, hBcard⟩ := G.exists_isZeroForcingSet_ncard_eq
    obtain ⟨L, hL, _, _, _, hsum⟩ := exists_isForcingSeq_of_isZeroForcingSet hB
    have hG := hL.isZGrundySeq_map_fst.length_le_zGrundyDominationNumber
    rw [List.length_map] at hG; omega

/-- **Exact Z-Grundy / Zero Forcing Duality** stated with `Fintype.card V`. -/
theorem zGrundyDominationNumber_add_zeroForcingNumber_eq_card [Fintype V] (G : SimpleGraph V) :
    G.zGrundyDominationNumber + G.zeroForcingNumber = Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard

end ZGrundy

/-! ### 4. Exact Evaluations -/

section Evaluations

variable {V : Type*}

/-- The empty graph has Z-Grundy domination number `0`. -/
theorem zGrundyDominationNumber_bot [Finite V] :
    (⊥ : SimpleGraph V).zGrundyDominationNumber = 0 := by
  refine Nat.eq_zero_of_le_zero ((⊥ : SimpleGraph V).zGrundyDominationNumber_le_iff.mpr fun S hS ↦
    Nat.le_zero.mpr (Nat.eq_zero_of_not_pos fun hpos ↦ ?_))
  obtain ⟨w, hw⟩ := hS ⟨0, hpos⟩
  exact (((⊥ : SimpleGraph V).mem_zGrundyFootprint_iff S ⟨0, hpos⟩ w).mp hw).1

/-- The empty graph on `V` has zero forcing number `Nat.card V`. -/
theorem zeroForcingNumber_bot [Finite V] :
    (⊥ : SimpleGraph V).zeroForcingNumber = Nat.card V := by
  have h := (⊥ : SimpleGraph V).zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard
  rw [zGrundyDominationNumber_bot] at h; omega

/-- Every nontrivial complete graph has Z-Grundy domination number `1`. -/
theorem zGrundyDominationNumber_top [Finite V] [Nontrivial V] :
    (⊤ : SimpleGraph V).zGrundyDominationNumber = 1 := by
  refine le_antisymm ?_ ?_
  · refine (⊤ : SimpleGraph V).zGrundyDominationNumber_le_iff.mpr fun S hS ↦ ?_
    by_contra hgt; obtain ⟨w, hw⟩ := hS ⟨1, by omega⟩
    have h0 := (((⊤ : SimpleGraph V).mem_zGrundyFootprint_iff S ⟨1, by omega⟩ w).mp hw).2
      ⟨0, by omega⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    exact h0.2 h0.1.symm
  · obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hseq : (⊤ : SimpleGraph V).IsZGrundySeq [u] :=
      (isZGrundySeq_singleton_iff _ _).mpr ⟨v, huv⟩
    simpa using hseq.length_le_zGrundyDominationNumber

/-- Every nontrivial complete graph has zero forcing number `Nat.card V - 1`. -/
theorem zeroForcingNumber_top [Finite V] [Nontrivial V] :
    (⊤ : SimpleGraph V).zeroForcingNumber = Nat.card V - 1 := by
  have h := (⊤ : SimpleGraph V).zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard
  rw [zGrundyDominationNumber_top] at h; omega

/-- Every nonempty path graph `pathGraph n` (`1 ≤ n`) has zero forcing number `1`. -/
theorem zeroForcingNumber_pathGraph {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).zeroForcingNumber = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ (pathGraph n).one_le_zeroForcingNumber
  have hpref : ∀ k < n,
      {v : Fin n | v.val ≤ k} ⊆ ((pathGraph n).zeroForcingStep)^[k] ({⟨0, hn⟩} : Set (Fin n)) := by
    intro k hk; induction k with
    | zero => intro v hv; exact Fin.ext (Nat.le_zero.mp hv)
    | succ k ih =>
      intro v hv; change v.val ≤ k + 1 at hv; have hklt : k < n := Nat.lt_of_succ_lt hk
      rw [Function.iterate_succ_apply']
      set C := ((pathGraph n).zeroForcingStep)^[k] ({⟨0, hn⟩} : Set (Fin n))
      by_cases hvk : v.val ≤ k
      · exact (pathGraph n).subset_zeroForcingStep C (ih hklt hvk)
      · by_cases hvC : v ∈ C
        · exact Or.inl hvC
        · refine Or.inr ⟨⟨k, hklt⟩, ih hklt (show (⟨k, hklt⟩ : Fin n).val ≤ k from le_rfl), hvC,
            pathGraph_adj.mpr (Or.inl (show k + 1 = v.val by omega)), fun w hw hwC ↦ ?_⟩
          rcases pathGraph_adj.mp hw with h1 | h2
          · dsimp at h1; exact Fin.ext (by omega)
          · dsimp at h2; exact absurd (ih hklt (show w.val ≤ k by omega)) hwC
  have hzf : (pathGraph n).IsZeroForcingSet ({⟨0, hn⟩} : Set (Fin n)) :=
    Set.eq_univ_iff_forall.mpr fun v ↦
      Set.subset_iUnion (fun m ↦ ((pathGraph n).zeroForcingStep)^[m] {⟨0, hn⟩}) (n - 1)
        (hpref (n - 1) (Nat.sub_lt hn Nat.zero_lt_one) (Nat.le_sub_one_of_lt v.isLt))
  simpa using (pathGraph n).zeroForcingNumber_le_of_isZeroForcingSet hzf

/-- Every nonempty path graph `pathGraph n` (`1 ≤ n`) has Z-Grundy domination number `n - 1`. -/
theorem zGrundyDominationNumber_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).zGrundyDominationNumber = n - 1 := by
  have h := (pathGraph n).zGrundyDominationNumber_add_zeroForcingNumber_eq_card
  rw [zeroForcingNumber_pathGraph hn, Fintype.card_fin] at h; omega

@[simp]
lemma zeroForcingNumber_pathGraph_two : (pathGraph 2).zeroForcingNumber = 1 :=
  zeroForcingNumber_pathGraph (by omega)

@[simp]
lemma zGrundyDominationNumber_pathGraph_two : (pathGraph 2).zGrundyDominationNumber = 1 :=
  zGrundyDominationNumber_pathGraph (by omega)

/-- Every star graph on at least `3` vertices has Z-Grundy domination number `2`. -/
theorem zGrundyDominationNumber_starGraph [Finite V] (r : V) (hcard : 3 ≤ Nat.card V) :
    (starGraph r).zGrundyDominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · refine (starGraph r).zGrundyDominationNumber_le_iff.mpr fun S hS ↦ ?_
    by_contra hgt; have hlen : 3 ≤ S.length := by omega
    have hnotr : ∀ j : Fin S.length, j.val + 1 < S.length → S[j] ≠ r := by
      intro j hj heq; obtain ⟨w, hw⟩ := hS ⟨j.val + 1, hj⟩
      have h0 := (((starGraph r).mem_zGrundyFootprint_iff S ⟨j.val + 1, hj⟩ w).mp hw).2 j
        (Nat.lt_succ_self j.val)
      rw [heq] at h0; exact h0.2 (starGraph_center_adj h0.1.symm)
    have h0ne : S[0]'(by omega) ≠ r := hnotr ⟨0, by omega⟩ (by dsimp; omega)
    have h1ne : S[1]'(by omega) ≠ r := hnotr ⟨1, by omega⟩ (by dsimp; omega)
    obtain ⟨w, hw⟩ := hS ⟨1, by omega⟩
    have ⟨hadj, hall⟩ := ((starGraph r).mem_zGrundyFootprint_iff S ⟨1, by omega⟩ w).mp hw
    have h0 := hall ⟨0, by omega⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    rw [((starGraph_adj.mp hadj).2).resolve_left h1ne] at h0
    exact h0.2 (starGraph_center_adj' h0ne.symm)
  · have hc := Set.ncard_union_eq (s := {r}) (t := {r}ᶜ) disjoint_compl_right (Set.toFinite _)
      (Set.toFinite _)
    rw [Set.union_compl_self, Set.ncard_univ, Set.ncard_singleton] at hc
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (Set.toFinite ({r}ᶜ : Set V))).mp (by omega)
    have har : a ≠ r := Set.mem_compl_singleton_iff.mp ha
    have hbr : b ≠ r := Set.mem_compl_singleton_iff.mp hb
    have hseq : (starGraph r).IsZGrundySeq [a, r] := by
      intro i; fin_cases i
      · exact ⟨r, ((starGraph r).mem_zGrundyFootprint_iff [a, r] 0 r).mpr
          ⟨starGraph_center_adj' har.symm, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩⟩
      · refine ⟨b, ((starGraph r).mem_zGrundyFootprint_iff [a, r] ⟨1, by simp⟩ b).mpr
          ⟨starGraph_center_adj hbr.symm, fun j hj ↦ ?_⟩⟩
        rw [show j = 0 from Fin.ext (Nat.lt_one_iff.mp hj)]
        exact ⟨hab.symm, by simp [starGraph_adj, har, hbr]⟩
    simpa using hseq.length_le_zGrundyDominationNumber

/-- Every star graph on at least `3` vertices has zero forcing number `Nat.card V - 2`. -/
theorem zeroForcingNumber_starGraph [Finite V] (r : V) (hcard : 3 ≤ Nat.card V) :
    (starGraph r).zeroForcingNumber = Nat.card V - 2 := by
  have h := (starGraph r).zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard
  rw [zGrundyDominationNumber_starGraph r hcard] at h; omega

end Evaluations

end SimpleGraph
