module

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing

/-!
# k-Forcing, Sequential k-Forcing Chains, and k-Forcing Number

Reusable foundations for the graph $k$-forcing process, synchronous $k$-forcing closure,
sequential $k$-forcing chains, the $k$-forcing number $Z_k(G)$, and closed-form evaluations on
edgeless, complete, path, and star graphs.

## Main declarations

- **k-forcing process**: `SimpleGraph.KForces`, `SimpleGraph.kForces_def`,
  `SimpleGraph.kForces_iff`, `SimpleGraph.kForces_zero`, `SimpleGraph.kForces_one_iff`,
  `SimpleGraph.KForces.mono_k`, `SimpleGraph.Iso.kForces_iff`, `SimpleGraph.kForcingStep`,
  `SimpleGraph.kForcingClosure`, `SimpleGraph.kForcingClosure_le_of_kForcingStep_eq`,
  `SimpleGraph.kForcingStep_iterate_natCard_eq_kForcingClosure`,
  `SimpleGraph.kForcingStep_kForcingClosure`, `SimpleGraph.kForcingClosure_idem`,
  `SimpleGraph.Iso.image_kForcingClosure`, and nontrivial witnesses on `pathGraph 3`.
- **k-forcing sets & k-forcing number**: `SimpleGraph.IsKForcingSet`,
  `SimpleGraph.isKForcingSet_zero_iff`, `SimpleGraph.isKForcingSet_one_iff`,
  `SimpleGraph.isKForcingSet_empty_iff`, `SimpleGraph.IsKForcingSet.inter_nonempty_of_forall_adj`,
  `SimpleGraph.kForcingNumber`, `SimpleGraph.exists_isKForcingSet_ncard_eq`,
  `SimpleGraph.le_kForcingNumber_iff`, `SimpleGraph.kForcingNumber_zero`,
  `SimpleGraph.kForcingNumber_one`, `SimpleGraph.kForcingNumber_antitone_k`,
  `SimpleGraph.kForcingNumber_le_zeroForcingNumber`, `SimpleGraph.kForcingNumber_eq_zero_iff`,
  `SimpleGraph.Iso.kForcingNumber_eq`, and witnesses on `⊤ : SimpleGraph (Fin 3)` and
  `pathGraph 3`.
- **Exact evaluations**: `SimpleGraph.kForcingNumber_bot`,
  `SimpleGraph.kForcingNumber_top_of_nonempty`, `SimpleGraph.kForcingNumber_top`,
  `SimpleGraph.kForcingNumber_top_of_le`, `SimpleGraph.kForcingNumber_pathGraph`,
  `SimpleGraph.kForcingNumber_starGraph`, `SimpleGraph.kForcingNumber_starGraph_of_le`.
- **Sequential k-forcing chains**: `SimpleGraph.kForcingPrefix`, `SimpleGraph.IsKForcingSeq`,
  `SimpleGraph.IsKForcingSeq.kForces`, `SimpleGraph.IsKForcingSeq.disjoint_targets`,
  `SimpleGraph.IsKForcingSeq.pairwise_disjoint_batches`,
  `SimpleGraph.IsKForcingSeq.nodup_flatMap_snd`, `SimpleGraph.IsKForcingSeq.not_adj_of_lt`,
  `SimpleGraph.IsKForcingSeq.subset_kForcingClosure`, `SimpleGraph.isKForcingSet_of_isKForcingSeq`,
  and `SimpleGraph.exists_isKForcingSeq_of_isKForcingSet`.

## References

* Rebekah Herrman, Stephen G. Z. Smith, *Extending Grundy domination to $k$-Grundy domination*,
  arXiv:2212.09861 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. k-Forcing Process -/

section KForcing

variable {V W : Type*}

/-- Vertex `u` **$k$-forces** `v` in `G` with respect to the currently colored set `B` if `u ∈ B`,
`v` is an uncolored neighbor of `u`, and `u` has at most `k` uncolored neighbors in `G`. -/
def KForces (G : SimpleGraph V) (k : ℕ) (B : Set V) (u v : V) : Prop :=
  u ∈ B ∧ v ∈ G.neighborSet u \ B ∧ (G.neighborSet u \ B).encard ≤ (k : ℕ∞)

lemma kForces_def (G : SimpleGraph V) (k : ℕ) (B : Set V) (u v : V) :
    G.KForces k B u v =
      (u ∈ B ∧ v ∈ G.neighborSet u \ B ∧ (G.neighborSet u \ B).encard ≤ (k : ℕ∞)) := rfl

@[simp, grind =]
lemma kForces_iff (G : SimpleGraph V) (k : ℕ) (B : Set V) (u v : V) :
    G.KForces k B u v ↔
      u ∈ B ∧ v ∈ G.neighborSet u \ B ∧ (G.neighborSet u \ B).encard ≤ (k : ℕ∞) := Iff.rfl

lemma kForces_zero (G : SimpleGraph V) (B : Set V) (u v : V) : G.KForces 0 B u v ↔ False := by
  refine ⟨fun ⟨_, hv, hcard⟩ ↦ ?_, False.elim⟩
  have hemp : G.neighborSet u \ B = ∅ := Set.encard_eq_zero.mp (le_antisymm hcard bot_le)
  rw [hemp] at hv
  exact hv

@[simp high]
lemma kForces_one_iff (G : SimpleGraph V) (B : Set V) (u v : V) :
    G.KForces 1 B u v ↔ G.ZeroForces B u v := by
  refine ⟨fun ⟨hu, ⟨hadj, hvB⟩, hcard⟩ ↦ ⟨hu, hvB, hadj, fun w haw hwB ↦ ?_⟩, fun hzf ↦ ?_⟩
  · have hsub : (G.neighborSet u \ B).Subsingleton := Set.encard_le_one_iff_subsingleton.mp hcard
    exact hsub ⟨haw, hwB⟩ ⟨hadj, hvB⟩
  · have hsin := (G.zeroForces_iff_neighborSet_sdiff_eq_singleton B u v).mp hzf
    refine ⟨hsin.1, ?_, ?_⟩
    · rw [hsin.2]; exact Set.mem_singleton v
    · rw [hsin.2, Set.encard_singleton]; exact le_rfl

lemma KForces.mem_left {G : SimpleGraph V} {k : ℕ} {B : Set V} {u v : V}
    (h : G.KForces k B u v) : u ∈ B := h.1

lemma KForces.adj {G : SimpleGraph V} {k : ℕ} {B : Set V} {u v : V}
    (h : G.KForces k B u v) : G.Adj u v := h.2.1.1

lemma KForces.not_mem {G : SimpleGraph V} {k : ℕ} {B : Set V} {u v : V}
    (h : G.KForces k B u v) : v ∉ B := h.2.1.2

lemma KForces.encard_le {G : SimpleGraph V} {k : ℕ} {B : Set V} {u v : V}
    (h : G.KForces k B u v) : (G.neighborSet u \ B).encard ≤ (k : ℕ∞) := h.2.2

lemma KForces.finite_neighborSet_sdiff {G : SimpleGraph V} {k : ℕ} {B : Set V} {u v : V}
    (h : G.KForces k B u v) : (G.neighborSet u \ B).Finite :=
  Set.finite_of_encard_le_coe h.2.2

lemma KForces.ncard_neighborSet_sdiff_le {G : SimpleGraph V} {k : ℕ} {B : Set V} {u v : V}
    (h : G.KForces k B u v) : (G.neighborSet u \ B).ncard ≤ k := by
  have hfin : (G.neighborSet u \ B).Finite := h.finite_neighborSet_sdiff
  rw [← Nat.cast_le (α := ℕ∞), hfin.cast_ncard_eq]
  exact h.2.2

lemma KForces.mono_k {G : SimpleGraph V} {k j : ℕ} {B : Set V} {u v : V}
    (hkj : k ≤ j) (h : G.KForces k B u v) : G.KForces j B u v :=
  ⟨h.1, h.2.1, h.2.2.trans (Nat.cast_le.mpr hkj)⟩

lemma Iso.kForces_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (B : Set V) (u v : V) :
    H.KForces k (e '' B) (e u) (e v) ↔ G.KForces k B u v := by
  have himg : H.neighborSet (e u) \ e '' B = e '' (G.neighborSet u \ B) := by
    ext w; obtain ⟨x, rfl⟩ := e.surjective w
    simp [mem_neighborSet, e.map_adj_iff, e.injective.mem_set_image]
  simp only [SimpleGraph.kForces_iff, e.injective.mem_set_image, himg,
    e.injective.encard_image]

/-- Positive witness for `SimpleGraph.KForces` on `pathGraph 3`. -/
theorem kForces_pathGraph_three : (pathGraph 3).KForces 2 {1} 1 0 := by
  refine ⟨Set.mem_singleton 1, ⟨by simp [pathGraph_adj], by simp⟩, ?_⟩
  have hsub : (pathGraph 3).neighborSet 1 \ ({1} : Set (Fin 3)) ⊆ ({0, 2} : Set (Fin 3)) := by
    intro w ⟨hw, _⟩; fin_cases w <;> simp_all [pathGraph_adj]
  calc
    ((pathGraph 3).neighborSet 1 \ ({1} : Set (Fin 3))).encard
      ≤ ({0, 2} : Set (Fin 3)).encard := Set.encard_le_encard hsub
    _ ≤ ({2} : Set (Fin 3)).encard + 1 := Set.encard_insert_le _ _
    _ = 2 := by rw [Set.encard_singleton, one_add_one_eq_two]

/-- Negative witness for `SimpleGraph.KForces` on `pathGraph 3`. -/
theorem not_kForces_pathGraph_three : ¬ (pathGraph 3).KForces 1 {1} 1 0 := by
  intro h
  have hle : ((pathGraph 3).neighborSet 1 \ ({1} : Set (Fin 3))).encard ≤ 1 := by
    simpa using h.encard_le
  have hsub := Set.encard_le_one_iff_subsingleton.mp hle
  have h02 : (0 : Fin 3) = 2 :=
    hsub ⟨by simp [pathGraph_adj], by simp⟩ ⟨by simp [pathGraph_adj], by simp⟩
  exact absurd h02 (by decide)

/-- One synchronous round of the $k$-forcing color-change rule from `B` in `G`. -/
def kForcingStep (G : SimpleGraph V) (k : ℕ) (B : Set V) : Set V :=
  B ∪ {v : V | ∃ u, G.KForces k B u v}

lemma kForcingStep_def (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    G.kForcingStep k B = B ∪ {v : V | ∃ u, G.KForces k B u v} := rfl

@[simp, grind =]
lemma mem_kForcingStep (G : SimpleGraph V) (k : ℕ) (B : Set V) (v : V) :
    v ∈ G.kForcingStep k B ↔ v ∈ B ∨ ∃ u, G.KForces k B u v := Iff.rfl

@[simp]
lemma kForcingStep_empty (G : SimpleGraph V) (k : ℕ) : G.kForcingStep k ∅ = ∅ := by ext v; simp

@[simp]
lemma kForcingStep_zero (G : SimpleGraph V) (B : Set V) : G.kForcingStep 0 B = B := by
  ext v; simp only [mem_kForcingStep, kForces_zero, exists_false, or_false]

@[simp]
lemma kForcingStep_one (G : SimpleGraph V) (B : Set V) :
    G.kForcingStep 1 B = G.zeroForcingStep B := by
  ext v; simp only [mem_kForcingStep, mem_zeroForcingStep, kForces_one_iff]

lemma subset_kForcingStep (G : SimpleGraph V) (k : ℕ) (B : Set V) : B ⊆ G.kForcingStep k B :=
  fun _ hv ↦ Or.inl hv

lemma kForcingStep_mono {G : SimpleGraph V} {k : ℕ} {B C : Set V} (hBC : B ⊆ C) :
    G.kForcingStep k B ⊆ G.kForcingStep k C := fun v hv ↦
  hv.elim (fun h ↦ Or.inl (hBC h)) fun ⟨u, hu, ⟨hadj, _⟩, hcard⟩ ↦
    (em (v ∈ C)).imp_right fun hvC ↦ ⟨u, hBC hu, ⟨hadj, hvC⟩,
      (Set.encard_le_encard (Set.sdiff_subset_sdiff_right hBC)).trans hcard⟩

lemma kForcingStep_mono_k {G : SimpleGraph V} {k j : ℕ} (hkj : k ≤ j) (B : Set V) :
    G.kForcingStep k B ⊆ G.kForcingStep j B :=
  fun _ hv ↦ hv.imp_right fun ⟨u, hu⟩ ↦ ⟨u, hu.mono_k hkj⟩

lemma Iso.image_kForcingStep {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (B : Set V) : e '' G.kForcingStep k B = H.kForcingStep k (e '' B) := by
  ext w; obtain ⟨v, rfl⟩ := e.surjective w
  simp only [e.injective.mem_set_image, mem_kForcingStep]
  refine or_congr_right ⟨fun ⟨u, hu⟩ ↦ ⟨e u, (e.kForces_iff k B u v).mpr hu⟩, fun ⟨u', hu'⟩ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective u'; exact ⟨u, (e.kForces_iff k B u v).mp hu'⟩

/-- The **$k$-forcing closure** (derived set) of `B` in `G`: the union of all finite iterates of
`SimpleGraph.kForcingStep k`. -/
def kForcingClosure (G : SimpleGraph V) (k : ℕ) (B : Set V) : Set V :=
  ⋃ n : ℕ, (G.kForcingStep k)^[n] B

lemma kForcingClosure_def (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    G.kForcingClosure k B = ⋃ n : ℕ, (G.kForcingStep k)^[n] B := rfl

@[simp, grind =]
lemma mem_kForcingClosure (G : SimpleGraph V) (k : ℕ) (B : Set V) (v : V) :
    v ∈ G.kForcingClosure k B ↔ ∃ n : ℕ, v ∈ (G.kForcingStep k)^[n] B := Set.mem_iUnion

lemma subset_kForcingClosure (G : SimpleGraph V) (k : ℕ) (B : Set V) : B ⊆ G.kForcingClosure k B :=
  Set.subset_iUnion (fun n ↦ (G.kForcingStep k)^[n] B) 0

lemma kForcingStep_subset_kForcingClosure (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    G.kForcingStep k B ⊆ G.kForcingClosure k B :=
  Set.subset_iUnion (fun n ↦ (G.kForcingStep k)^[n] B) 1

@[simp]
lemma kForcingClosure_univ (G : SimpleGraph V) (k : ℕ) :
    G.kForcingClosure k Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (G.subset_kForcingClosure k Set.univ)

@[simp]
lemma kForcingClosure_empty (G : SimpleGraph V) (k : ℕ) : G.kForcingClosure k ∅ = ∅ :=
  Set.iUnion_eq_empty.mpr fun n ↦ Nat.rec rfl (fun _ ih ↦ by
    rw [Function.iterate_succ_apply', ih, kForcingStep_empty]) n

@[simp]
lemma kForcingClosure_zero (G : SimpleGraph V) (B : Set V) : G.kForcingClosure 0 B = B := by
  have hiter : ∀ n, (G.kForcingStep 0)^[n] B = B := fun n ↦ Nat.rec rfl (fun _ ih ↦ by
    rw [Function.iterate_succ_apply', ih, kForcingStep_zero]) n
  ext v; simp [mem_kForcingClosure, hiter]

@[simp]
lemma kForcingClosure_one (G : SimpleGraph V) (B : Set V) :
    G.kForcingClosure 1 B = G.zeroForcingClosure B := by
  have hstep : G.kForcingStep 1 = G.zeroForcingStep := funext G.kForcingStep_one
  ext v; simp [mem_kForcingClosure, mem_zeroForcingClosure, hstep]

lemma kForcingClosure_mono {G : SimpleGraph V} {k : ℕ} {B C : Set V} (hBC : B ⊆ C) :
    G.kForcingClosure k B ⊆ G.kForcingClosure k C :=
  Set.iUnion_mono fun n ↦ Nat.rec hBC (fun _ ih ↦ by
    simp only [Function.iterate_succ_apply']; exact kForcingStep_mono ih) n

lemma kForcingClosure_mono_k {G : SimpleGraph V} {k j : ℕ} (hkj : k ≤ j) (B : Set V) :
    G.kForcingClosure k B ⊆ G.kForcingClosure j B :=
  Set.iUnion_mono fun n ↦ Nat.rec Set.Subset.rfl (fun _ ih ↦ by
    simp only [Function.iterate_succ_apply']
    exact (kForcingStep_mono ih).trans (G.kForcingStep_mono_k hkj _)) n

/-- Fixed-point minimality: `G.kForcingClosure k B` is contained in every superset `C ⊇ B` that
is fixed by `G.kForcingStep k`. -/
theorem kForcingClosure_le_of_kForcingStep_eq {G : SimpleGraph V} {k : ℕ} {B C : Set V}
    (hBC : B ⊆ C) (hfix : G.kForcingStep k C = C) : G.kForcingClosure k B ⊆ C :=
  Set.iUnion_subset fun n ↦ Nat.rec hBC (fun _ ih ↦ by
    rw [Function.iterate_succ_apply']; exact (kForcingStep_mono ih).trans_eq hfix) n

/-- On a finite graph, the $k$-forcing process stabilizes in at most `Nat.card V` rounds. -/
theorem kForcingStep_iterate_natCard_eq_kForcingClosure [Finite V]
    (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    (G.kForcingStep k)^[Nat.card V] B = G.kForcingClosure k B := by
  have hmono : ∀ {m n}, m ≤ n → (G.kForcingStep k)^[m] B ⊆ (G.kForcingStep k)^[n] B := by
    intro m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact ih.trans (G.subset_kForcingStep k _)
  refine Set.Subset.antisymm (Set.subset_iUnion (fun n ↦ (G.kForcingStep k)^[n] B) (Nat.card V))
    ?_
  by_cases hstab : ∃ r < Nat.card V, (G.kForcingStep k)^[r + 1] B = (G.kForcingStep k)^[r] B
  · obtain ⟨r, hrlt, hr⟩ := hstab
    have hconst : ∀ {m}, r ≤ m → (G.kForcingStep k)^[m] B = (G.kForcingStep k)^[r] B := by
      intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa [Function.iterate_succ_apply'] using hr
    rw [hconst hrlt.le]
    exact Set.iUnion_subset fun n ↦ (le_total n r).elim hmono fun hrn ↦ (hconst hrn).subset
  · push Not at hstab
    have hgrow : ∀ r ≤ Nat.card V, r ≤ ((G.kForcingStep k)^[r] B).ncard := by
      intro r hr; induction r with
      | zero => exact Nat.zero_le _
      | succ r ih =>
        have hsub : (G.kForcingStep k)^[r] B ⊆ (G.kForcingStep k)^[r + 1] B :=
          (Function.iterate_succ_apply' _ r B).symm ▸ G.subset_kForcingStep k _
        have hlt := Set.ncard_lt_ncard (hsub.ssubset_of_ne (Ne.symm (hstab r hr))) (Set.toFinite _)
        exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hr)).trans_lt hlt)
    rw [Set.eq_of_subset_of_ncard_le (s := (G.kForcingStep k)^[Nat.card V] B) (Set.subset_univ _)
      ((Set.ncard_univ V).symm ▸ hgrow (Nat.card V) le_rfl) (Set.toFinite _)]
    exact Set.subset_univ _

/-- The $k$-forcing closure of `B` in a finite graph is a fixed point of `kForcingStep k`. -/
theorem kForcingStep_kForcingClosure [Finite V] (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    G.kForcingStep k (G.kForcingClosure k B) = G.kForcingClosure k B := by
  refine Set.Subset.antisymm ?_ (G.subset_kForcingStep k _)
  conv_lhs => rw [← G.kForcingStep_iterate_natCard_eq_kForcingClosure k B,
    ← Function.iterate_succ_apply' (G.kForcingStep k) (Nat.card V) B]
  exact Set.subset_iUnion (fun n ↦ (G.kForcingStep k)^[n] B) (Nat.card V + 1)

/-- The $k$-forcing closure operator is idempotent on finite graphs. -/
theorem kForcingClosure_idem [Finite V] (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    G.kForcingClosure k (G.kForcingClosure k B) = G.kForcingClosure k B := by
  have hiter : ∀ n, (G.kForcingStep k)^[n] (G.kForcingClosure k B) = G.kForcingClosure k B := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, G.kForcingStep_kForcingClosure k B]
  ext v; simp [mem_kForcingClosure, hiter]

lemma Iso.image_kForcingClosure {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (B : Set V) :
    e '' G.kForcingClosure k B = H.kForcingClosure k (e '' B) := by
  have hiter : ∀ n, e '' ((G.kForcingStep k)^[n] B) = (H.kForcingStep k)^[n] (e '' B) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e.image_kForcingStep, ih]
  simp [kForcingClosure, Set.image_iUnion, hiter]

end KForcing

/-! ### 2. k-Forcing Sets, k-Forcing Number, and Evaluations -/

section KForcingNumber

variable {V W : Type*}

/-- A vertex set `B` is a **$k$-forcing set** of `G` if its $k$-forcing closure equals
`Set.univ`. -/
def IsKForcingSet (G : SimpleGraph V) (k : ℕ) (B : Set V) : Prop :=
  G.kForcingClosure k B = Set.univ

lemma isKForcingSet_def (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    G.IsKForcingSet k B = (G.kForcingClosure k B = Set.univ) := rfl

@[simp, grind =]
lemma isKForcingSet_iff (G : SimpleGraph V) (k : ℕ) (B : Set V) :
    G.IsKForcingSet k B ↔ G.kForcingClosure k B = Set.univ := Iff.rfl

lemma isKForcingSet_univ (G : SimpleGraph V) (k : ℕ) : G.IsKForcingSet k Set.univ := by simp

lemma isKForcingSet_zero_iff (G : SimpleGraph V) (B : Set V) :
    G.IsKForcingSet 0 B ↔ B = Set.univ := by
  rw [isKForcingSet_iff, kForcingClosure_zero]

@[simp high]
lemma isKForcingSet_one_iff (G : SimpleGraph V) (B : Set V) :
    G.IsKForcingSet 1 B ↔ G.IsZeroForcingSet B := by
  rw [isKForcingSet_iff, kForcingClosure_one, isZeroForcingSet_iff]

lemma isKForcingSet_empty_iff (G : SimpleGraph V) (k : ℕ) :
    G.IsKForcingSet k ∅ ↔ IsEmpty V := by
  rw [isKForcingSet_iff, kForcingClosure_empty, eq_comm, Set.univ_eq_empty_iff]

lemma IsKForcingSet.mono {G : SimpleGraph V} {k : ℕ} {B C : Set V}
    (hB : G.IsKForcingSet k B) (hBC : B ⊆ C) : G.IsKForcingSet k C :=
  Set.eq_univ_of_univ_subset (hB ▸ kForcingClosure_mono hBC)

lemma IsKForcingSet.mono_k {G : SimpleGraph V} {k j : ℕ} {B : Set V}
    (hkj : k ≤ j) (hB : G.IsKForcingSet k B) : G.IsKForcingSet j B :=
  Set.eq_univ_of_univ_subset (hB ▸ G.kForcingClosure_mono_k hkj B)

lemma Iso.isKForcingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (B : Set V) :
    H.IsKForcingSet k (e '' B) ↔ G.IsKForcingSet k B := by
  rw [isKForcingSet_iff, isKForcingSet_iff, ← e.image_kForcingClosure k B]
  refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun v ↦
    e.injective.mem_set_image.mp (h ▸ Set.mem_univ (e v)),
    fun h ↦ by rw [h, Set.image_univ, e.surjective.range_eq]⟩

/-- Every $k$-forcing set meets every nonempty $k$-fort (any nonempty set `F` such that every
vertex outside `F` adjacent to `F` has at least `k + 1` neighbors in `F`). -/
theorem IsKForcingSet.inter_nonempty_of_forall_adj {G : SimpleGraph V} {k : ℕ} {B F : Set V}
    (hB : G.IsKForcingSet k B) (hF : F.Nonempty)
    (hadj : ∀ u, u ∉ F → (∃ v ∈ F, G.Adj u v) → (k + 1 : ℕ∞) ≤ (G.neighborSet u ∩ F).encard) :
    (B ∩ F).Nonempty := by
  by_contra hdisj
  have hBF : B ⊆ Fᶜ := fun v hvB hvF ↦ hdisj ⟨v, hvB, hvF⟩
  have hfix : G.kForcingStep k Fᶜ = Fᶜ := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (G.subset_kForcingStep k Fᶜ)
    rcases (G.mem_kForcingStep k Fᶜ v).mp hv with hvF | ⟨u, hu, ⟨huv, hvF⟩, hcard⟩
    · exact hvF
    · exfalso
      have hvF' : v ∈ F := by simpa using hvF
      have heq : G.neighborSet u \ Fᶜ = G.neighborSet u ∩ F := by ext w; simp
      have hge := hadj u hu ⟨v, hvF', huv⟩
      rw [← heq] at hge
      have hlt : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self k)
      rw [Nat.cast_add, Nat.cast_one] at hlt
      exact (hlt.trans_le (hge.trans hcard)).false
  have huniv : (Set.univ : Set V) ⊆ Fᶜ :=
    hB ▸ (G.kForcingClosure_mono hBF).trans (G.kForcingClosure_le_of_kForcingStep_eq Set.Subset.rfl
      hfix)
  obtain ⟨v, hv⟩ := hF
  exact (huniv (Set.mem_univ v)) hv

/-- Positive witness for `SimpleGraph.IsKForcingSet` on `⊤ : SimpleGraph (Fin 3)`. -/
theorem isKForcingSet_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsKForcingSet 2 {0} := by
  have hcard : ((⊤ : SimpleGraph (Fin 3)).neighborSet 0 \ ({0} : Set (Fin 3))).encard ≤ 2 := by
    have hsub : (⊤ : SimpleGraph (Fin 3)).neighborSet 0 \ ({0} : Set (Fin 3)) ⊆ {1, 2} := by
      intro w ⟨hw, _⟩; fin_cases w <;> simp_all
    exact (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans
      (by rw [Set.encard_singleton, one_add_one_eq_two]))
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  fin_cases v
  · exact (⊤ : SimpleGraph (Fin 3)).subset_kForcingClosure 2 {0} (Set.mem_singleton 0)
  · exact (⊤ : SimpleGraph (Fin 3)).kForcingStep_subset_kForcingClosure 2 {0}
      (Or.inr ⟨0, Set.mem_singleton 0, ⟨by decide, by simp⟩, hcard⟩)
  · exact (⊤ : SimpleGraph (Fin 3)).kForcingStep_subset_kForcingClosure 2 {0}
      (Or.inr ⟨0, Set.mem_singleton 0, ⟨by decide, by simp⟩, hcard⟩)

/-- Negative witness for `SimpleGraph.IsKForcingSet` on `⊤ : SimpleGraph (Fin 3)`. -/
theorem not_isKForcingSet_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsKForcingSet 1 {0} := by
  rw [isKForcingSet_one_iff]; intro h
  have hfix : (⊤ : SimpleGraph (Fin 3)).zeroForcingStep {0} = {0} := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_)
      ((⊤ : SimpleGraph (Fin 3)).subset_zeroForcingStep {0})
    rcases ((⊤ : SimpleGraph (Fin 3)).mem_zeroForcingStep {0} v).mp hv with hv0 | ⟨u, hzf⟩
    · exact hv0
    · obtain rfl : u = 0 := hzf.1; exfalso; fin_cases v
      · exact hzf.2.1 (Set.mem_singleton 0)
      · exact absurd (hzf.2.2.2 2 (by decide) (by simp)) (by decide)
      · exact absurd (hzf.2.2.2 1 (by decide) (by simp)) (by decide)
  have hiter : ∀ n, ((⊤ : SimpleGraph (Fin 3)).zeroForcingStep)^[n] {0} = {0} :=
    fun n ↦ Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hfix]) n
  have hcl : (⊤ : SimpleGraph (Fin 3)).zeroForcingClosure {0} = {0} := by
    ext v; simp [mem_zeroForcingClosure, hiter]
  exact absurd (hcl ▸ h ▸ Set.mem_univ (1 : Fin 3)) (by decide)

/-- Positive witness for `SimpleGraph.IsKForcingSet` on `pathGraph 3`. -/
theorem isKForcingSet_pathGraph_three : (pathGraph 3).IsKForcingSet 2 {1} := by
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  fin_cases v
  · exact (pathGraph 3).kForcingStep_subset_kForcingClosure 2 {1}
      (Or.inr ⟨1, kForces_pathGraph_three⟩)
  · exact (pathGraph 3).subset_kForcingClosure 2 {1} (Set.mem_singleton 1)
  · exact (pathGraph 3).kForcingStep_subset_kForcingClosure 2 {1}
      (Or.inr ⟨1, Set.mem_singleton 1, ⟨by simp [pathGraph_adj], by simp⟩,
        kForces_pathGraph_three.encard_le⟩)

/-- Negative witness for `SimpleGraph.IsKForcingSet` on `pathGraph 3`. -/
theorem not_isKForcingSet_pathGraph_three : ¬ (pathGraph 3).IsKForcingSet 1 {1} := by
  intro h
  have hfix : (pathGraph 3).kForcingStep 1 {1} = {1} := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_) ((pathGraph 3).subset_kForcingStep 1 {1})
    rcases ((pathGraph 3).mem_kForcingStep 1 {1} v).mp hv with hv1 | ⟨u, hkf⟩
    · exact hv1
    · obtain rfl : u = 1 := hkf.1; exfalso
      have h02 : (0 : Fin 3) = 2 := Set.encard_le_one_iff_subsingleton.mp hkf.encard_le
        ⟨by simp [pathGraph_adj], by simp⟩ ⟨by simp [pathGraph_adj], by simp⟩
      exact absurd h02 (by decide)
  have hcl := (pathGraph 3).kForcingClosure_le_of_kForcingStep_eq (B := {1}) Set.Subset.rfl hfix
  exact absurd (hcl (h ▸ Set.mem_univ (0 : Fin 3))) (by decide)

/-- The **$k$-forcing number** $Z_k(G)$ of a graph `G`: the minimum cardinality of a $k$-forcing
set in `G` (meaningful for `[Finite V]`, where `Set.ncard` agrees with finite cardinality). -/
noncomputable def kForcingNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ B : Set V, G.IsKForcingSet k B ∧ B.ncard = m}

lemma kForcingNumber_def (G : SimpleGraph V) (k : ℕ) :
    G.kForcingNumber k = sInf {m : ℕ | ∃ B : Set V, G.IsKForcingSet k B ∧ B.ncard = m} := rfl

/-- Every graph admits a $k$-forcing set attaining `SimpleGraph.kForcingNumber`. -/
theorem exists_isKForcingSet_ncard_eq (G : SimpleGraph V) (k : ℕ) :
    ∃ B : Set V, G.IsKForcingSet k B ∧ B.ncard = G.kForcingNumber k :=
  Nat.sInf_mem (s := {m : ℕ | ∃ B : Set V, G.IsKForcingSet k B ∧ B.ncard = m})
    ⟨Nat.card V, Set.univ, G.isKForcingSet_univ k, Set.ncard_univ V⟩

lemma kForcingNumber_le_of_isKForcingSet {G : SimpleGraph V} {k : ℕ} {B : Set V}
    (hB : G.IsKForcingSet k B) : G.kForcingNumber k ≤ B.ncard := Nat.sInf_le ⟨B, hB, rfl⟩

lemma le_kForcingNumber_iff {G : SimpleGraph V} {k m : ℕ} :
    m ≤ G.kForcingNumber k ↔ ∀ B : Set V, G.IsKForcingSet k B → m ≤ B.ncard := by
  refine ⟨fun hm B hB ↦ hm.trans (G.kForcingNumber_le_of_isKForcingSet hB), fun h ↦ ?_⟩
  obtain ⟨B, hB, hcard⟩ := G.exists_isKForcingSet_ncard_eq k; exact hcard ▸ h B hB

lemma kForcingNumber_le_natCard (G : SimpleGraph V) (k : ℕ) :
    G.kForcingNumber k ≤ Nat.card V :=
  (G.kForcingNumber_le_of_isKForcingSet (G.isKForcingSet_univ k)).trans_eq (Set.ncard_univ V)

lemma kForcingNumber_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kForcingNumber k ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.kForcingNumber_le_natCard k

/-- On any graph, the $0$-forcing number equals `Nat.card V`. -/
theorem kForcingNumber_zero (G : SimpleGraph V) : G.kForcingNumber 0 = Nat.card V := by
  refine le_antisymm (G.kForcingNumber_le_natCard 0) (G.le_kForcingNumber_iff.mpr fun B hB ↦ ?_)
  rw [(G.isKForcingSet_zero_iff B).mp hB, Set.ncard_univ]

@[simp]
lemma kForcingNumber_one (G : SimpleGraph V) : G.kForcingNumber 1 = G.zeroForcingNumber := by
  rw [kForcingNumber_def, zeroForcingNumber_def]; simp_rw [isKForcingSet_one_iff]

lemma kForcingNumber_antitone_k {G : SimpleGraph V} {k j : ℕ} (hkj : k ≤ j) :
    G.kForcingNumber j ≤ G.kForcingNumber k := by
  obtain ⟨B, hB, hcard⟩ := G.exists_isKForcingSet_ncard_eq k
  exact hcard ▸ G.kForcingNumber_le_of_isKForcingSet (hB.mono_k hkj)

lemma kForcingNumber_le_zeroForcingNumber {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) :
    G.kForcingNumber k ≤ G.zeroForcingNumber :=
  (G.kForcingNumber_antitone_k hk).trans_eq G.kForcingNumber_one

lemma kForcingNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.kForcingNumber k = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_,
    fun _ ↦ Nat.eq_zero_of_le_zero (by simpa using G.kForcingNumber_le_natCard k)⟩
  obtain ⟨B, hB, hcard⟩ := G.exists_isKForcingSet_ncard_eq k
  exact (G.isKForcingSet_empty_iff k).mp
    ((Set.ncard_eq_zero (Set.toFinite B)).mp (hcard.trans h) ▸ hB)

lemma one_le_kForcingNumber [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    1 ≤ G.kForcingNumber k :=
  Nat.pos_of_ne_zero fun h ↦ not_isEmpty_of_nonempty V ((G.kForcingNumber_eq_zero_iff k).mp h)

lemma Iso.kForcingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.kForcingNumber k = H.kForcingNumber k := by
  rw [kForcingNumber_def, kForcingNumber_def]; congr 1; ext m
  refine ⟨fun ⟨B, hB, hm⟩ ↦ ⟨e '' B, (e.isKForcingSet_image_iff k B).mpr hB,
      by rw [Set.ncard_image_of_injective B e.injective, hm]⟩,
    fun ⟨C, hC, hm⟩ ↦ ⟨e.symm '' C, (e.symm.isKForcingSet_image_iff k C).mpr hC,
      by rw [Set.ncard_image_of_injective C e.symm.injective, hm]⟩⟩

/-- The empty graph has $k$-forcing number `Nat.card V` for every `k : ℕ`. -/
theorem kForcingNumber_bot (k : ℕ) :
    (⊥ : SimpleGraph V).kForcingNumber k = Nat.card V := by
  refine le_antisymm ((⊥ : SimpleGraph V).kForcingNumber_le_natCard k)
    ((⊥ : SimpleGraph V).le_kForcingNumber_iff.mpr fun B hB ↦ ?_)
  have hfix : (⊥ : SimpleGraph V).kForcingStep k B = B := by
    ext v; simp [mem_kForcingStep, kForces_iff]
  have hcl := (⊥ : SimpleGraph V).kForcingClosure_le_of_kForcingStep_eq Set.Subset.rfl hfix
  have huniv : B = Set.univ := Set.eq_univ_of_univ_subset <| by
    rw [← ((⊥ : SimpleGraph V).isKForcingSet_iff k B).mp hB]
    exact hcl
  rw [huniv, Set.ncard_univ]

private lemma ncard_compl_eq_sub [Finite V] (B : Set V) : Bᶜ.ncard = Nat.card V - B.ncard := by
  have h := Set.ncard_union_eq (s := B) (t := Bᶜ) disjoint_compl_right (Set.toFinite _)
    (Set.toFinite _)
  rw [Set.union_compl_self, Set.ncard_univ] at h
  omega

/-- Every nonempty complete graph has $k$-forcing number `max 1 (Nat.card V - k)` for `1 ≤ k`. -/
theorem kForcingNumber_top_of_nonempty [Finite V] [Nonempty V] {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph V).kForcingNumber k = max 1 (Nat.card V - k) := by
  refine le_antisymm ?_ (max_le ((⊤ : SimpleGraph V).one_le_kForcingNumber k) ?_)
  · by_cases hVk : Nat.card V ≤ k + 1
    · obtain ⟨u₀⟩ := ‹Nonempty V›
      have hsub : (⊤ : SimpleGraph V).neighborSet u₀ \ ({u₀} : Set V) = {u₀}ᶜ := by
        ext w; simp [ne_comm]
      have hcard : ({u₀}ᶜ : Set V).ncard ≤ k := by
        rw [ncard_compl_eq_sub, Set.ncard_singleton]; omega
      have hstep : (⊤ : SimpleGraph V).kForcingStep k {u₀} = Set.univ := by
        refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
        by_cases hv : v = u₀
        · exact Or.inl hv
        · refine Or.inr ⟨u₀, Set.mem_singleton u₀, ⟨Ne.symm hv, hv⟩, ?_⟩
          rw [hsub, ← (Set.toFinite _).cast_ncard_eq]
          exact Nat.cast_le.mpr hcard
      have hkf : (⊤ : SimpleGraph V).IsKForcingSet k {u₀} :=
        Set.eq_univ_of_univ_subset (hstep ▸ (⊤ : SimpleGraph V).kForcingStep_subset_kForcingClosure
          k {u₀})
      exact ((⊤ : SimpleGraph V).kForcingNumber_le_of_isKForcingSet hkf).trans_eq
        (Set.ncard_singleton u₀) |>.trans (le_max_left _ _)
    · push Not at hVk
      have hm : Nat.card V - k ≤ (Set.univ : Set V).ncard := by
        rw [Set.ncard_univ]; exact Nat.sub_le _ _
      obtain ⟨B, -, hBcard⟩ := Set.exists_subset_card_eq hm
      obtain ⟨u₀, hu₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : B.ncard ≠ 0)
      have hcompl : Bᶜ.ncard = k := by rw [ncard_compl_eq_sub, hBcard]; omega
      have hstep : (⊤ : SimpleGraph V).kForcingStep k B = Set.univ := by
        refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
        by_cases hv : v ∈ B
        · exact Or.inl hv
        · have hsub : (⊤ : SimpleGraph V).neighborSet u₀ \ B = Bᶜ := by
            ext w; simp only [Set.mem_sdiff, mem_neighborSet, top_adj, Set.mem_compl_iff]
            exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨fun heq ↦ hw (heq ▸ hu₀), hw⟩⟩
          refine Or.inr ⟨u₀, hu₀, ⟨fun heq ↦ hv (heq ▸ hu₀), hv⟩, ?_⟩
          rw [hsub, ← (Set.toFinite _).cast_ncard_eq, hcompl]
      have hkf : (⊤ : SimpleGraph V).IsKForcingSet k B :=
        Set.eq_univ_of_univ_subset (hstep ▸ (⊤ : SimpleGraph V).kForcingStep_subset_kForcingClosure
          k B)
      exact ((⊤ : SimpleGraph V).kForcingNumber_le_of_isKForcingSet hkf).trans_eq hBcard |>.trans
        (le_max_right _ _)
  · refine (⊤ : SimpleGraph V).le_kForcingNumber_iff.mpr fun B hB ↦ ?_
    by_contra hlt
    have hcompl : k + 1 ≤ Bᶜ.ncard := by rw [ncard_compl_eq_sub]; omega
    have hFne : Bᶜ.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hinter := hB.inter_nonempty_of_forall_adj hFne fun u hu _ ↦ by
      have huB : u ∈ B := by simpa using hu
      have heq : (⊤ : SimpleGraph V).neighborSet u ∩ Bᶜ = Bᶜ := by
        ext w; simp only [Set.mem_inter_iff, mem_neighborSet, top_adj, Set.mem_compl_iff]
        exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨fun heq ↦ hw (heq ▸ huB), hw⟩⟩
      rw [heq, ← (Set.toFinite _).cast_ncard_eq]; exact_mod_cast hcompl
    obtain ⟨v, hvB, hvC⟩ := hinter
    exact hvC hvB

/-- Every complete graph on at least `k + 1` vertices (`1 ≤ k`) has $k$-forcing number
`Nat.card V - k`. -/
theorem kForcingNumber_top [Finite V] {k : ℕ} (hk : 1 ≤ k) (hkV : k < Nat.card V) :
    (⊤ : SimpleGraph V).kForcingNumber k = Nat.card V - k := by
  have hne : Nonempty V := Nat.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le k) hkV) |>.1
  rw [kForcingNumber_top_of_nonempty hk, max_eq_right (by omega)]

/-- Every nonempty complete graph on at most `k + 1` vertices (`1 ≤ k`) has $k$-forcing number
`1`. -/
theorem kForcingNumber_top_of_le [Finite V] [Nonempty V] {k : ℕ} (hk : 1 ≤ k)
    (hVk : Nat.card V ≤ k + 1) : (⊤ : SimpleGraph V).kForcingNumber k = 1 := by
  rw [kForcingNumber_top_of_nonempty hk, max_eq_left (by omega)]

/-- Every nonempty path graph `pathGraph n` (`1 ≤ n`) has $k$-forcing number `1` for `1 ≤ k`. -/
theorem kForcingNumber_pathGraph {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (pathGraph n).kForcingNumber k = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact le_antisymm (((pathGraph n).kForcingNumber_le_zeroForcingNumber hk).trans_eq
    (zeroForcingNumber_pathGraph hn)) ((pathGraph n).one_le_kForcingNumber k)

/-- Every star graph `starGraph r` has $k$-forcing number `max 1 (Nat.card V - 1 - k)` for
`1 ≤ k`. -/
theorem kForcingNumber_starGraph [Finite V] (r : V) {k : ℕ} (hk : 1 ≤ k) :
    (starGraph r).kForcingNumber k = max 1 (Nat.card V - 1 - k) := by
  have : Nonempty V := ⟨r⟩
  have hcompl_card : ({r}ᶜ : Set V).ncard = Nat.card V - 1 := by
    rw [ncard_compl_eq_sub, Set.ncard_singleton]
  refine le_antisymm ?_ (max_le ((starGraph r).one_le_kForcingNumber k) ?_)
  · by_cases hVk : Nat.card V - 1 ≤ k
    · have hsub : (starGraph r).neighborSet r \ ({r} : Set V) = {r}ᶜ := by
        ext w; simp [starGraph_adj, ne_comm]
      have hstep : (starGraph r).kForcingStep k {r} = Set.univ := by
        refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
        by_cases hv : v = r
        · exact Or.inl hv
        · refine Or.inr ⟨r, Set.mem_singleton r, ⟨starGraph_center_adj (Ne.symm hv), hv⟩, ?_⟩
          rw [hsub, ← (Set.toFinite _).cast_ncard_eq, hcompl_card]; exact Nat.cast_le.mpr hVk
      have hkf : (starGraph r).IsKForcingSet k {r} :=
        Set.eq_univ_of_univ_subset (hstep ▸ (starGraph r).kForcingStep_subset_kForcingClosure k {r})
      exact ((starGraph r).kForcingNumber_le_of_isKForcingSet hkf).trans_eq
        (Set.ncard_singleton r) |>.trans (le_max_left _ _)
    · push Not at hVk
      have hm : Nat.card V - 1 - k ≤ ({r}ᶜ : Set V).ncard := by
        rw [hcompl_card]; exact Nat.sub_le _ _
      obtain ⟨B, hBsub, hBcard⟩ := Set.exists_subset_card_eq hm
      have hrB : r ∉ B := fun hr ↦ (hBsub hr) rfl
      obtain ⟨a, haB⟩ := Set.nonempty_of_ncard_ne_zero (by omega : B.ncard ≠ 0)
      have har : a ≠ r := fun h ↦ hrB (h ▸ haB)
      have hstep1 : insert r B ⊆ (starGraph r).kForcingStep k B := by
        refine Set.insert_subset ?_ ((starGraph r).subset_kForcingStep k B)
        refine Or.inr ⟨a, haB, ⟨starGraph_center_adj' har.symm, hrB⟩, ?_⟩
        have hsub : (starGraph r).neighborSet a \ B ⊆ {r} := fun w ⟨hw, _⟩ ↦
          ((starGraph_adj.mp hw).2).resolve_left har
        exact (Set.encard_le_encard hsub).trans (by simp [hk])
      have hdiff_card : ({r}ᶜ \ B : Set V).ncard = k := by
        have h := Set.ncard_sdiff_add_ncard_of_subset hBsub (Set.toFinite _)
        rw [hcompl_card, hBcard] at h; omega
      have hstep2 : (starGraph r).kForcingStep k (insert r B) = Set.univ := by
        refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
        by_cases hv : v ∈ insert r B
        · exact Or.inl hv
        · have hvr : v ≠ r := fun h ↦ hv (h ▸ Set.mem_insert r B)
          have heq : (starGraph r).neighborSet r \ insert r B = {r}ᶜ \ B := by
            ext w; simp only [Set.mem_sdiff, mem_neighborSet, starGraph_adj, ne_eq, true_or,
              and_true, Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_singleton_iff, not_or]
            tauto
          refine Or.inr ⟨r, Set.mem_insert r B, ⟨starGraph_center_adj hvr.symm, hv⟩, ?_⟩
          rw [heq, ← (Set.toFinite _).cast_ncard_eq, hdiff_card]
      have hkf : (starGraph r).IsKForcingSet k B := Set.eq_univ_of_univ_subset <|
        (hstep2.symm.subset.trans (kForcingStep_mono hstep1)).trans
          (Set.subset_iUnion (fun n ↦ ((starGraph r).kForcingStep k)^[n] B) 2)
      exact ((starGraph r).kForcingNumber_le_of_isKForcingSet hkf).trans_eq hBcard |>.trans
        (le_max_right _ _)
  · refine (starGraph r).le_kForcingNumber_iff.mpr fun B hB ↦ ?_
    by_contra hlt
    let F : Set V := {r}ᶜ \ B
    have hF_card : F.ncard = ({r}ᶜ : Set V).ncard - (B ∩ {r}ᶜ).ncard := by
      have hun : F ∪ B ∩ {r}ᶜ = {r}ᶜ := by
        ext x; simp only [F, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
      have h := Set.ncard_union_eq
        (Set.disjoint_left (s := F) (t := B ∩ {r}ᶜ).mpr fun x hxF hxB ↦ hxF.2 hxB.1)
        (Set.toFinite F) (Set.toFinite _)
      rw [hun] at h; omega
    have hFge : k + 1 ≤ F.ncard := by
      have hle := Set.ncard_le_ncard (s := B ∩ {r}ᶜ) (t := B) Set.inter_subset_left
        (Set.toFinite _)
      rw [hF_card, hcompl_card]; omega
    have hFne : F.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hinter := hB.inter_nonempty_of_forall_adj hFne fun u _ ⟨v, hvF, huv⟩ ↦ by
      have hur : u = r := ((starGraph_adj.mp huv).2).resolve_right hvF.1
      have heq : (starGraph r).neighborSet u ∩ F = F := by
        rw [hur]; exact Set.inter_eq_right.mpr fun w hw ↦ starGraph_center_adj (Ne.symm hw.1)
      rw [heq, ← (Set.toFinite _).cast_ncard_eq]; exact_mod_cast hFge
    obtain ⟨v, hvB, _, hvnot⟩ := hinter
    exact hvnot hvB

lemma kForcingNumber_starGraph_of_le [Finite V] (r : V) {k : ℕ} (hk : 1 ≤ k)
    (hVk : Nat.card V ≤ k + 1) : (starGraph r).kForcingNumber k = 1 := by
  rw [kForcingNumber_starGraph r hk, max_eq_left (by omega)]

end KForcingNumber

/-! ### 3. Sequential k-Forcing Chains -/

section KForcingSequences

variable {V W : Type*}

/-- The set of vertices colored after the first `r` forcing rounds of a batch chain `L` starting
from `B`. -/
def kForcingPrefix (B : Set V) (L : List (V × List V)) (r : ℕ) : Set V :=
  B ∪ {v : V | ∃ p ∈ L.take r, v ∈ p.2}

lemma kForcingPrefix_def (B : Set V) (L : List (V × List V)) (r : ℕ) :
    kForcingPrefix B L r = B ∪ {v : V | ∃ p ∈ L.take r, v ∈ p.2} := rfl

@[simp, grind =]
lemma mem_kForcingPrefix (B : Set V) (L : List (V × List V)) (r : ℕ) (v : V) :
    v ∈ kForcingPrefix B L r ↔ v ∈ B ∨ ∃ p ∈ L.take r, v ∈ p.2 := Iff.rfl

@[simp]
lemma kForcingPrefix_zero (B : Set V) (L : List (V × List V)) : kForcingPrefix B L 0 = B := by
  ext v; simp

lemma kForcingPrefix_of_length_le (B : Set V) (L : List (V × List V)) {r : ℕ} (hr : L.length ≤ r) :
    kForcingPrefix B L r = B ∪ {v | v ∈ L.flatMap Prod.snd} := by
  ext v; simp [kForcingPrefix_def, List.take_of_length_le hr, List.mem_flatMap]

lemma kForcingPrefix_mono (B : Set V) (L : List (V × List V)) {i j : ℕ} (hij : i ≤ j) :
    kForcingPrefix B L i ⊆ kForcingPrefix B L j := fun _ h ↦ h.imp_right fun ⟨p, hp, hvp⟩ ↦
  ⟨p, List.take_subset_take_left L hij hp, hvp⟩

/-- A list `L` of pairs `(u, T)` is a **sequential $k$-forcing chain** from `B` in `G` if at each
step `i`, `L[i].1` belongs to `kForcingPrefix B L i` and `L[i].2` is a duplicate-free list of
between `1` and `k` vertices enumerating `G.neighborSet L[i].1 \ kForcingPrefix B L i`. -/
def IsKForcingSeq (G : SimpleGraph V) (k : ℕ) (B : Set V) (L : List (V × List V)) : Prop :=
  ∀ i : Fin L.length,
    L[i].1 ∈ kForcingPrefix B L i ∧ L[i].2.Nodup ∧
      (∀ v, v ∈ L[i].2 ↔ v ∈ G.neighborSet L[i].1 \ kForcingPrefix B L i) ∧
      1 ≤ L[i].2.length ∧ L[i].2.length ≤ k

lemma isKForcingSeq_def (G : SimpleGraph V) (k : ℕ) (B : Set V) (L : List (V × List V)) :
    G.IsKForcingSeq k B L = ∀ i : Fin L.length,
      L[i].1 ∈ kForcingPrefix B L i ∧ L[i].2.Nodup ∧
        (∀ v, v ∈ L[i].2 ↔ v ∈ G.neighborSet L[i].1 \ kForcingPrefix B L i) ∧
        1 ≤ L[i].2.length ∧ L[i].2.length ≤ k := rfl

@[simp, grind =]
lemma isKForcingSeq_iff (G : SimpleGraph V) (k : ℕ) (B : Set V) (L : List (V × List V)) :
    G.IsKForcingSeq k B L ↔ ∀ i : Fin L.length,
      L[i].1 ∈ kForcingPrefix B L i ∧ L[i].2.Nodup ∧
        (∀ v, v ∈ L[i].2 ↔ v ∈ G.neighborSet L[i].1 \ kForcingPrefix B L i) ∧
        1 ≤ L[i].2.length ∧ L[i].2.length ≤ k := Iff.rfl

lemma isKForcingSeq_nil (G : SimpleGraph V) (k : ℕ) (B : Set V) : G.IsKForcingSeq k B [] := by simp

lemma IsKForcingSeq.kForces {G : SimpleGraph V} {k : ℕ} {B : Set V} {L : List (V × List V)}
    (hL : G.IsKForcingSeq k B L) (i : Fin L.length) {v : V} (hv : v ∈ L[i].2) :
    G.KForces k (kForcingPrefix B L i) L[i].1 v := by
  classical
  have ⟨hu, hnd, hiff, _, hlen⟩ := hL i
  have heq : G.neighborSet L[i].1 \ kForcingPrefix B L i = (L[i].2.toFinset : Set V) := by
    ext w; rw [Finset.mem_coe, List.mem_toFinset, hiff w]
  refine ⟨hu, (hiff v).mp hv, ?_⟩
  rw [heq, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hnd]
  exact Nat.cast_le.mpr hlen

lemma IsKForcingSeq.disjoint_targets {G : SimpleGraph V} {k : ℕ} {B : Set V}
    {L : List (V × List V)} (hL : G.IsKForcingSeq k B L) :
    Disjoint B {v | v ∈ L.flatMap Prod.snd} := by
  refine Set.disjoint_left.mpr fun v hvB hvL ↦ ?_
  obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hvL
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact ((hL ⟨i, hi⟩).2.2.1 v |>.mp hvp).2 (Or.inl hvB)

lemma IsKForcingSeq.pairwise_disjoint_batches {G : SimpleGraph V} {k : ℕ} {B : Set V}
    {L : List (V × List V)} (hL : G.IsKForcingSeq k B L) {i j : Fin L.length}
    (hij : i < j) {v : V} (hvi : v ∈ L[i].2) : v ∉ L[j].2 := fun hvj ↦
  ((hL j).2.2.1 v |>.mp hvj).2 <| Or.inr ⟨L[i], List.mem_take_iff_getElem.mpr
    ⟨i.val, lt_min hij i.isLt, rfl⟩, hvi⟩

lemma IsKForcingSeq.nodup_flatMap_snd {G : SimpleGraph V} {k : ℕ} {B : Set V}
    {L : List (V × List V)} (hL : G.IsKForcingSeq k B L) : (L.flatMap Prod.snd).Nodup := by
  refine List.nodup_flatMap.mpr
    ⟨fun p hp ↦ ?_, List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp; exact (hL ⟨i, hi⟩).2.1
  · exact fun v hvi hvj ↦ hL.pairwise_disjoint_batches (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hij hvi hvj

lemma IsKForcingSeq.ne_of_lt {G : SimpleGraph V} {k : ℕ} {B : Set V} {L : List (V × List V)}
    (hL : G.IsKForcingSeq k B L) {i j : Fin L.length} (hij : i < j) {w : V} (hw : w ∈ L[j].2) :
    w ≠ L[i].1 := fun heq ↦
  ((hL j).2.2.1 w |>.mp hw).2 (kForcingPrefix_mono B L (Nat.le_of_lt hij) (heq ▸ (hL i).1))

/-- Every target forced at a strictly later step `j > i` is nonadjacent to `L[i].1`. -/
theorem IsKForcingSeq.not_adj_of_lt {G : SimpleGraph V} {k : ℕ} {B : Set V}
    {L : List (V × List V)} (hL : G.IsKForcingSeq k B L) {i j : Fin L.length}
    (hij : i < j) {w : V} (hw : w ∈ L[j].2) : ¬ G.Adj L[i].1 w := fun hadj ↦ by
  have hnot_i : w ∉ kForcingPrefix B L i := fun hmem ↦
    ((hL j).2.2.1 w |>.mp hw).2 (kForcingPrefix_mono B L (Nat.le_of_lt hij) hmem)
  exact hL.pairwise_disjoint_batches hij (((hL i).2.2.1 w).mpr ⟨hadj, hnot_i⟩) hw

lemma IsKForcingSeq.not_mem_closedNeighborSet_of_lt {G : SimpleGraph V} {k : ℕ} {B : Set V}
    {L : List (V × List V)} (hL : G.IsKForcingSeq k B L) {i j : Fin L.length}
    (hij : i < j) {w : V} (hw : w ∈ L[j].2) : w ∉ G.closedNeighborSet L[i].1 :=
  fun h ↦ h.elim (hL.ne_of_lt hij hw) (hL.not_adj_of_lt hij hw)

/-- Every vertex forced along a sequential $k$-forcing chain from `B` belongs to
`G.kForcingClosure k B`. -/
theorem IsKForcingSeq.subset_kForcingClosure {G : SimpleGraph V} {k : ℕ} {B : Set V}
    {L : List (V × List V)} (hL : G.IsKForcingSeq k B L) :
    B ∪ {v | v ∈ L.flatMap Prod.snd} ⊆ G.kForcingClosure k B := by
  have hstep : ∀ r ≤ L.length, kForcingPrefix B L r ⊆ (G.kForcingStep k)^[r] B := by
    intro r hr; induction r with
    | zero => simp
    | succ r ih =>
      have hrlt : r < L.length := hr
      rw [Function.iterate_succ_apply']
      intro v hv
      rcases hv with hvB | ⟨p, hp, hvp⟩
      · exact G.subset_kForcingStep k _ (ih hrlt.le (Or.inl hvB))
      · rw [List.take_succ_eq_append_getElem hrlt, List.mem_append, List.mem_singleton] at hp
        rcases hp with htake | rfl
        · exact G.subset_kForcingStep k _ (ih hrlt.le (Or.inr ⟨p, htake, hvp⟩))
        · exact kForcingStep_mono (ih hrlt.le) (Or.inr ⟨L[r].1, hL.kForces ⟨r, hrlt⟩ hvp⟩)
  rw [← kForcingPrefix_of_length_le B L le_rfl]
  exact (hstep L.length le_rfl).trans
    (Set.subset_iUnion (fun n ↦ (G.kForcingStep k)^[n] B) L.length)

/-- If a sequential $k$-forcing chain from `B` covers all vertices of `G`, then `B` is a
$k$-forcing set. -/
theorem isKForcingSet_of_isKForcingSeq {G : SimpleGraph V} {k : ℕ} {B : Set V}
    {L : List (V × List V)} (hL : G.IsKForcingSeq k B L)
    (huniv : B ∪ {v | v ∈ L.flatMap Prod.snd} = Set.univ) : G.IsKForcingSet k B :=
  Set.eq_univ_of_univ_subset (huniv ▸ hL.subset_kForcingClosure)

private lemma isKForcingSeq_cons_of_step {G : SimpleGraph V} {k : ℕ} {B : Set V}
    {u : V} {T : List V} {L : List (V × List V)}
    (hu : u ∈ B) (hnd : T.Nodup) (hiff : ∀ v, v ∈ T ↔ v ∈ G.neighborSet u \ B)
    (hpos : 1 ≤ T.length) (hle : T.length ≤ k)
    (hL : G.IsKForcingSeq k (B ∪ {v | v ∈ T}) L) : G.IsKForcingSeq k B ((u, T) :: L) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using ⟨hu, hnd, hiff, hpos, hle⟩
  | succ j =>
    have hpref : kForcingPrefix B ((u, T) :: L) (j.val + 1) =
        kForcingPrefix (B ∪ {v | v ∈ T}) L j.val := by
      ext v; simp only [mem_kForcingPrefix, List.take_succ_cons, List.mem_cons, exists_eq_or_imp,
        Set.mem_union, Set.mem_ofPred_eq]; tauto
    dsimp only [Fin.val_succ, List.getElem_cons_succ]; rw [hpref]; exact hL j

private lemma exists_isKForcingSeq_of_kForcingClosure [Finite V] {G : SimpleGraph V} {k : ℕ} :
    ∀ m : ℕ, ∀ C : Set V, Cᶜ.ncard = m → G.kForcingClosure k C = Set.univ →
      ∃ L : List (V × List V), G.IsKForcingSeq k C L ∧
        C ∪ {v | v ∈ L.flatMap Prod.snd} = Set.univ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro C hCm hcl; classical
    by_cases hCu : C = Set.univ
    · exact ⟨[], G.isKForcingSeq_nil k C, by simp [hCu]⟩
    · have hne_step : G.kForcingStep k C ≠ C := fun hfix ↦ hCu (Set.eq_univ_of_univ_subset
        (hcl ▸ G.kForcingClosure_le_of_kForcingStep_eq Set.Subset.rfl hfix))
      have hex : ∃ v, v ∈ G.kForcingStep k C ∧ v ∉ C := by
        by_contra hall; push Not at hall
        exact hne_step (Set.Subset.antisymm hall (G.subset_kForcingStep k C))
      obtain ⟨v, hvstep, hvC⟩ := hex
      obtain ⟨u, hkf⟩ := ((G.mem_kForcingStep k C v).mp hvstep).resolve_left hvC
      let D : Set V := G.neighborSet u \ C
      let T : List V := (Set.toFinite D).toFinset.toList
      have hTnd : T.Nodup := Finset.nodup_toList _
      have hTmem : ∀ w, w ∈ T ↔ w ∈ D := fun w ↦ by simp [T]
      have hTpos : 1 ≤ T.length := List.length_pos_of_mem ((hTmem v).mpr hkf.2.1)
      have hTle : T.length ≤ k := by
        rw [Finset.length_toList, ← Set.ncard_eq_toFinset_card D (Set.toFinite D)]
        exact hkf.ncard_neighborSet_sdiff_le
      let C' : Set V := C ∪ {w | w ∈ T}
      have hss : C'ᶜ ⊂ Cᶜ := ⟨Set.compl_subset_compl.mpr Set.subset_union_left,
        fun hsub ↦ hsub hvC (Or.inr ((hTmem v).mpr hkf.2.1))⟩
      have hlt : C'ᶜ.ncard < m := hCm ▸ Set.ncard_lt_ncard hss (Set.toFinite _)
      have hcl' : G.kForcingClosure k C' = Set.univ :=
        Set.eq_univ_of_univ_subset (hcl ▸ kForcingClosure_mono Set.subset_union_left)
      obtain ⟨L', hL', huniv'⟩ := ih C'ᶜ.ncard hlt C' rfl hcl'
      refine ⟨(u, T) :: L', isKForcingSeq_cons_of_step hkf.1 hTnd hTmem hTpos hTle hL', ?_⟩
      ext w; simpa [C', List.flatMap_cons, or_assoc] using Set.ext_iff.mp huniv' w

/-- Every $k$-forcing set `B` in a finite graph admits a sequential $k$-forcing chain covering
`V \ B` without repeating targets and satisfying `B.ncard + (L.flatMap Prod.snd).length =
Nat.card V`. -/
theorem exists_isKForcingSeq_of_isKForcingSet [Finite V] {G : SimpleGraph V} {k : ℕ}
    {B : Set V} (hB : G.IsKForcingSet k B) :
    ∃ L : List (V × List V), G.IsKForcingSeq k B L ∧ (L.flatMap Prod.snd).Nodup ∧
      Disjoint B {v | v ∈ L.flatMap Prod.snd} ∧ B ∪ {v | v ∈ L.flatMap Prod.snd} = Set.univ ∧
      B.ncard + (L.flatMap Prod.snd).length = Nat.card V := by
  obtain ⟨L, hL, huniv⟩ := exists_isKForcingSeq_of_kForcingClosure Bᶜ.ncard B rfl hB
  refine ⟨L, hL, hL.nodup_flatMap_snd, hL.disjoint_targets, huniv, ?_⟩
  classical
  have hTcard : ({v | v ∈ L.flatMap Prod.snd} : Set V).ncard = (L.flatMap Prod.snd).length := by
    rw [show ({v | v ∈ L.flatMap Prod.snd} : Set V) = ((L.flatMap Prod.snd).toFinset : Set V) by
        ext; simp, Set.ncard_coe_finset, List.toFinset_card_of_nodup hL.nodup_flatMap_snd]
  rw [← hTcard, ← Set.ncard_union_eq hL.disjoint_targets (Set.toFinite _) (Set.toFinite _), huniv,
    Set.ncard_univ]

end KForcingSequences

end SimpleGraph
