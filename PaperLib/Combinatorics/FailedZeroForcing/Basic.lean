module

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing

/-!
# Failed Zero Forcing Sets, Stalled Sets, and Extremal Bounds

Reusable Layer-3 foundations for failed zero forcing sets, stalled zero forcing sets, maximal and
maximum failed zero forcing sets, minimum zero forcing sets, the failed zero forcing number $F(G)$,
functorial forcing transfer and subgraph-to-supergraph two-uncolored-neighbor criteria, the
Fetchie--Jacob--Saavedra extremal bounds and modular characterizations, and the Cartesian product
lower bound.

## Main declarations

- **Failed and stalled sets**: `SimpleGraph.IsFailedZeroForcingSet`,
  `SimpleGraph.IsFailedZeroForcingSet.anti`, `SimpleGraph.IsFailedZeroForcingSet.ne_univ`,
  `SimpleGraph.isFailedZeroForcingSet_empty`, `SimpleGraph.Iso.isFailedZeroForcingSet_image_iff`,
  `SimpleGraph.IsStalledZeroForcingSet`,
  `SimpleGraph.isStalledZeroForcingSet_iff_forall_not_zeroForces`,
  `SimpleGraph.isStalledZeroForcingSet_iff_two_uncolored_neighbors`,
  `SimpleGraph.isStalledZeroForcingSet_iff_zeroForcingClosure_eq`,
  `SimpleGraph.IsStalledZeroForcingSet.isFailedZeroForcingSet_of_ne_univ`,
  `SimpleGraph.isStalledZeroForcingSet_zeroForcingClosure`,
  `SimpleGraph.isStalledZeroForcingSet_compl_singleton_iff_isIsolated`,
  `SimpleGraph.isFailedZeroForcingSet_compl_singleton_iff_isIsolated`,
  `SimpleGraph.Iso.isStalledZeroForcingSet_image_iff`,
  `SimpleGraph.IsProperStalledZeroForcingSet`,
  `SimpleGraph.IsProperStalledZeroForcingSet.isFailedZeroForcingSet`,
  `SimpleGraph.not_isProperStalledZeroForcingSet_univ`.
- **Maximal, maximum, and minimum sets; failed zero forcing number**:
  `SimpleGraph.IsMaximalFailedZeroForcingSet`,
  `SimpleGraph.isMaximalFailedZeroForcingSet_iff_insert`,
  `SimpleGraph.IsMaximalFailedZeroForcingSet.isStalledZeroForcingSet`,
  `SimpleGraph.IsMaximalFailedZeroForcingSet.isProperStalledZeroForcingSet`,
  `SimpleGraph.Iso.isMaximalFailedZeroForcingSet_image_iff`,
  `SimpleGraph.failedZeroForcingNumber`, `SimpleGraph.bddAbove_failedZeroForcing_ncard`,
  `SimpleGraph.IsFailedZeroForcingSet.ncard_le_failedZeroForcingNumber`,
  `SimpleGraph.failedZeroForcingNumber_le_iff`,
  `SimpleGraph.exists_isFailedZeroForcingSet_ncard_eq`,
  `SimpleGraph.failedZeroForcingNumber_eq_zero_of_isEmpty`,
  `SimpleGraph.Iso.failedZeroForcingNumber_eq`, `SimpleGraph.IsMaximumFailedZeroForcingSet`,
  `SimpleGraph.isMaximumFailedZeroForcingSet_iff_ncard_eq`,
  `SimpleGraph.exists_isMaximumFailedZeroForcingSet`,
  `SimpleGraph.IsMaximumFailedZeroForcingSet.isMaximalFailedZeroForcingSet`,
  `SimpleGraph.IsMaximumFailedZeroForcingSet.isStalledZeroForcingSet`,
  `SimpleGraph.IsMaximumFailedZeroForcingSet.isProperStalledZeroForcingSet`,
  `SimpleGraph.IsMinimumZeroForcingSet`, `SimpleGraph.isMinimumZeroForcingSet_iff_ncard_eq`,
  `SimpleGraph.exists_isMinimumZeroForcingSet`.
- **General transfer and forcing criteria**:
  `SimpleGraph.isZeroForcingSet_insert_iff_of_zeroForces`,
  `SimpleGraph.isZeroForcingSet_of_zeroForcingStep_subset`,
  `SimpleGraph.isStalledZeroForcingSet_of_le_of_two_uncolored_neighbors`,
  `SimpleGraph.isFailedZeroForcingSet_of_le_of_two_uncolored_neighbors`,
  `SimpleGraph.ncard_le_failedZeroForcingNumber_of_le_of_two_uncolored_neighbors`.
- **Fetchie--Jacob--Saavedra bounds and characterizations**:
  `SimpleGraph.zeroForcingNumber_le_failedZeroForcingNumber_add_one`,
  `SimpleGraph.failedZeroForcingNumber_add_one_le_natCard`,
  `SimpleGraph.failedZeroForcingNumber_le_card_sub_one`,
  `SimpleGraph.failedZeroForcingNumber_eq_card_sub_one_iff`,
  `SimpleGraph.isStalledZeroForcingSet_compl_pair_iff_isModule`,
  `SimpleGraph.Connected.failedZeroForcingNumber_eq_card_sub_two_iff`,
  `SimpleGraph.failedZeroForcingNumber_bot`, `SimpleGraph.failedZeroForcingNumber_top`.
- **Cartesian product lower bound**:
  `SimpleGraph.IsStalledZeroForcingSet.prod_univ`,
  `SimpleGraph.IsFailedZeroForcingSet.prod_univ`,
  `SimpleGraph.mul_failedZeroForcingNumber_le_boxProd_left`,
  `SimpleGraph.mul_failedZeroForcingNumber_le_boxProd_right`,
  `SimpleGraph.max_mul_failedZeroForcingNumber_le_boxProd`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Failed and Stalled Zero Forcing Sets -/

section FailedAndStalled

variable {V W : Type*}

/-- A vertex subset `S` of `G` is a **failed zero forcing set** if it is not a zero forcing set
(that is, its zero forcing closure is a proper subset of `Set.univ`). -/
def IsFailedZeroForcingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ¬ G.IsZeroForcingSet S

lemma isFailedZeroForcingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsFailedZeroForcingSet S = ¬ G.IsZeroForcingSet S := rfl

@[simp, grind =]
lemma isFailedZeroForcingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsFailedZeroForcingSet S ↔ ¬ G.IsZeroForcingSet S := Iff.rfl

/-- Downward closure of failed zero forcing sets: every subset of a failed zero forcing set is a
failed zero forcing set. -/
lemma IsFailedZeroForcingSet.anti {G : SimpleGraph V} {S S' : Set V}
    (hS : G.IsFailedZeroForcingSet S) (hS' : S' ⊆ S) : G.IsFailedZeroForcingSet S' :=
  fun hzf ↦ hS (hzf.mono hS')

/-- Every failed zero forcing set is a proper subset of `Set.univ`. -/
lemma IsFailedZeroForcingSet.ne_univ {G : SimpleGraph V} {S : Set V}
    (hS : G.IsFailedZeroForcingSet S) : S ≠ Set.univ :=
  fun h ↦ hS (h ▸ G.isZeroForcingSet_univ)

/-- On any nonempty vertex type, the empty set is a failed zero forcing set. -/
lemma isFailedZeroForcingSet_empty [Nonempty V] (G : SimpleGraph V) :
    G.IsFailedZeroForcingSet ∅ :=
  G.isZeroForcingSet_empty_iff.not.mpr (not_isEmpty_of_nonempty V)

/-- Graph isomorphisms preserve and reflect failed zero forcing sets under direct image. -/
lemma Iso.isFailedZeroForcingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsFailedZeroForcingSet (e '' S) ↔ G.IsFailedZeroForcingSet S :=
  not_congr (e.isZeroForcingSet_image_iff S)

/-- A vertex subset `S` of `G` is a **stalled zero forcing set** if one synchronous round of the
zero forcing color-change rule adds no new vertices (`G.zeroForcingStep S = S`). -/
def IsStalledZeroForcingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.zeroForcingStep S = S

lemma isStalledZeroForcingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsStalledZeroForcingSet S = (G.zeroForcingStep S = S) := rfl

@[grind =]
lemma isStalledZeroForcingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsStalledZeroForcingSet S ↔ G.zeroForcingStep S = S := Iff.rfl

@[simp]
lemma isStalledZeroForcingSet_empty (G : SimpleGraph V) : G.IsStalledZeroForcingSet ∅ :=
  G.zeroForcingStep_empty

@[simp]
lemma isStalledZeroForcingSet_univ (G : SimpleGraph V) : G.IsStalledZeroForcingSet Set.univ :=
  Set.eq_univ_of_univ_subset (G.subset_zeroForcingStep Set.univ)

/-- A set `S` is stalled in `G` if and only if no vertex can zero-force another vertex from `S`. -/
theorem isStalledZeroForcingSet_iff_forall_not_zeroForces (G : SimpleGraph V) (S : Set V) :
    G.IsStalledZeroForcingSet S ↔ ∀ u v, ¬ G.ZeroForces S u v := by
  refine ⟨fun h u v hf ↦ hf.2.1 (h ▸ (G.mem_zeroForcingStep S v).mpr (Or.inr ⟨u, hf⟩)),
    fun h ↦ Set.Subset.antisymm (fun v hv ↦ ?_) (G.subset_zeroForcingStep S)⟩
  rcases (G.mem_zeroForcingStep S v).mp hv with hvS | ⟨u, hf⟩
  · exact hvS
  · exact (h u v hf).elim

/-- A set `S` is stalled in `G` if and only if every vertex in `S` either has all of its neighbors
in `S` or has at least two distinct neighbors outside `S`. -/
theorem isStalledZeroForcingSet_iff_two_uncolored_neighbors (G : SimpleGraph V) (S : Set V) :
    G.IsStalledZeroForcingSet S ↔
      ∀ u ∈ S, (∀ w, G.Adj u w → w ∈ S) ∨
        ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ∉ S ∧ w₂ ∉ S ∧ G.Adj u w₁ ∧ G.Adj u w₂ := by
  rw [isStalledZeroForcingSet_iff_forall_not_zeroForces]
  refine ⟨fun h u hu ↦ ?_, fun h u v hf ↦ ?_⟩
  · by_cases hex : ∃ w₁, G.Adj u w₁ ∧ w₁ ∉ S
    · obtain ⟨w₁, haw₁, hw₁⟩ := hex
      have hnot := h u w₁
      simp only [zeroForces_iff, hu, hw₁, haw₁, true_and, not_false_eq_true, not_forall] at hnot
      obtain ⟨w₂, haw₂, hw₂, hne⟩ := hnot
      exact Or.inr ⟨w₁, w₂, Ne.symm hne, hw₁, hw₂, haw₁, haw₂⟩
    · push Not at hex
      exact Or.inl hex
  · rcases h u hf.1 with hall | ⟨w₁, w₂, hne, hw₁, hw₂, haw₁, haw₂⟩
    · exact hf.2.1 (hall v hf.2.2.1)
    · exact hne ((hf.2.2.2 w₁ haw₁ hw₁).trans (hf.2.2.2 w₂ haw₂ hw₂).symm)

/-- A set `S` is stalled in `G` if and only if `S` equals its own zero forcing closure. -/
theorem isStalledZeroForcingSet_iff_zeroForcingClosure_eq (G : SimpleGraph V) (S : Set V) :
    G.IsStalledZeroForcingSet S ↔ G.zeroForcingClosure S = S := by
  refine ⟨fun h ↦ ?_, fun h ↦ Set.Subset.antisymm
    ((G.zeroForcingStep_subset_zeroForcingClosure S).trans h.subset)
    (G.subset_zeroForcingStep S)⟩
  have hiter : ∀ n, (G.zeroForcingStep)^[n] S = S := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; exact h
  ext v; simp [mem_zeroForcingClosure, hiter]

/-- Every proper stalled zero forcing set is a failed zero forcing set. -/
theorem IsStalledZeroForcingSet.isFailedZeroForcingSet_of_ne_univ {G : SimpleGraph V} {S : Set V}
    (hS : G.IsStalledZeroForcingSet S) (hne : S ≠ Set.univ) : G.IsFailedZeroForcingSet S := by
  rw [isFailedZeroForcingSet_iff, isZeroForcingSet_iff,
    (G.isStalledZeroForcingSet_iff_zeroForcingClosure_eq S).mp hS]
  exact hne

/-- On a finite graph, the zero forcing closure of any set is stalled. -/
theorem isStalledZeroForcingSet_zeroForcingClosure [Finite V] (G : SimpleGraph V) (S : Set V) :
    G.IsStalledZeroForcingSet (G.zeroForcingClosure S) :=
  G.zeroForcingStep_zeroForcingClosure S

/-- The complement of a singleton `{v}ᶜ` is stalled in `G` if and only if `v` is isolated. -/
theorem isStalledZeroForcingSet_compl_singleton_iff_isIsolated (G : SimpleGraph V) (v : V) :
    G.IsStalledZeroForcingSet ({v}ᶜ : Set V) ↔ G.IsIsolated v := by
  rw [isStalledZeroForcingSet_iff_forall_not_zeroForces]
  refine ⟨fun h w hvw ↦ h w v ⟨fun hmem ↦ (G.ne_of_adj hvw).symm (Set.mem_singleton_iff.mp hmem),
      fun hmem ↦ hmem (Set.mem_singleton v), hvw.symm, fun z _ hz ↦ by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] using hz⟩,
    fun hv u w hf ↦ ?_⟩
  have hwv : w = v := by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] using hf.2.1
  exact hv u (hwv ▸ hf.2.2.1.symm)

/-- The complement of a singleton `{v}ᶜ` is a failed zero forcing set in `G` if and only if `v` is
isolated. -/
theorem isFailedZeroForcingSet_compl_singleton_iff_isIsolated (G : SimpleGraph V) (v : V) :
    G.IsFailedZeroForcingSet ({v}ᶜ : Set V) ↔ G.IsIsolated v := by
  refine ⟨fun h w hvw ↦ h ?_, fun hv ↦ ?_⟩
  · have hf : G.ZeroForces ({v}ᶜ : Set V) w v :=
      ⟨fun hmem ↦ (G.ne_of_adj hvw).symm (Set.mem_singleton_iff.mp hmem),
        fun hmem ↦ hmem (Set.mem_singleton v), hvw.symm, fun z _ hz ↦ by
          simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] using hz⟩
    refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    rcases eq_or_ne z v with rfl | hzv
    · exact G.zeroForcingStep_subset_zeroForcingClosure _
        ((G.mem_zeroForcingStep _ _).mpr (Or.inr ⟨w, hf⟩))
    · exact G.subset_zeroForcingClosure _ hzv
  · have hst := (G.isStalledZeroForcingSet_compl_singleton_iff_isIsolated v).mpr hv
    exact hst.isFailedZeroForcingSet_of_ne_univ fun huniv ↦
      (huniv ▸ Set.mem_univ v : v ∈ ({v}ᶜ : Set V)) (Set.mem_singleton v)

/-- Graph isomorphisms preserve and reflect stalled zero forcing sets under direct image. -/
lemma Iso.isStalledZeroForcingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsStalledZeroForcingSet (e '' S) ↔ G.IsStalledZeroForcingSet S := by
  rw [isStalledZeroForcingSet_iff, isStalledZeroForcingSet_iff, ← e.image_zeroForcingStep S,
    Set.image_eq_image e.injective]

/-- A vertex subset `S` of `G` is a **proper stalled zero forcing set** if `S ≠ Set.univ` and `S`
is stalled under `SimpleGraph.zeroForcingStep`. -/
def IsProperStalledZeroForcingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  S ≠ Set.univ ∧ G.IsStalledZeroForcingSet S

lemma isProperStalledZeroForcingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsProperStalledZeroForcingSet S = (S ≠ Set.univ ∧ G.IsStalledZeroForcingSet S) := rfl

@[simp, grind =]
lemma isProperStalledZeroForcingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsProperStalledZeroForcingSet S ↔ S ≠ Set.univ ∧ G.IsStalledZeroForcingSet S := Iff.rfl

/-- Every proper stalled zero forcing set is a failed zero forcing set. -/
theorem IsProperStalledZeroForcingSet.isFailedZeroForcingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsProperStalledZeroForcingSet S) : G.IsFailedZeroForcingSet S :=
  hS.2.isFailedZeroForcingSet_of_ne_univ hS.1

/-- `Set.univ` is never a proper stalled zero forcing set. -/
lemma not_isProperStalledZeroForcingSet_univ (G : SimpleGraph V) :
    ¬ G.IsProperStalledZeroForcingSet Set.univ :=
  fun h ↦ h.1 rfl

/-! ### 2. General Forcing and Subgraph-Transfer Criteria -/

/-- Inserting a vertex `v` that is zero-forced from `B` does not change whether `B` is a zero
forcing set. -/
theorem isZeroForcingSet_insert_iff_of_zeroForces {G : SimpleGraph V} {B : Set V} {u v : V}
    (hf : G.ZeroForces B u v) :
    G.IsZeroForcingSet (insert v B) ↔ G.IsZeroForcingSet B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono (Set.subset_insert v B)⟩
  have hsub : insert v B ⊆ G.zeroForcingStep B :=
    Set.insert_subset ((G.mem_zeroForcingStep B v).mpr (Or.inr ⟨u, hf⟩))
      (G.subset_zeroForcingStep B)
  have hiter : ∀ n, (G.zeroForcingStep)^[n] (insert v B) ⊆ (G.zeroForcingStep)^[n + 1] B := by
    intro n; induction n with
    | zero => exact hsub
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact zeroForcingStep_mono ih
  refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
  obtain ⟨n, hn⟩ := (G.mem_zeroForcingClosure (insert v B) w).mp (h ▸ Set.mem_univ w)
  exact (G.mem_zeroForcingClosure B w).mpr ⟨n + 1, hiter n hn⟩

/-- **Functorial step-lifting criterion**: if `Φ : Set V → Set W` intertwines `zeroForcingStep`
from `H` to `K`, `B` is a zero forcing set of `H`, and every vertex of `W` either lies in `Φ B` or
is witnessed by some `x : V` via `∀ A, x ∈ A → y ∈ Φ A`, then `Φ B` is a zero forcing set of `K`. -/
theorem isZeroForcingSet_of_zeroForcingStep_subset {H : SimpleGraph V} {K : SimpleGraph W}
    {Φ : Set V → Set W} {B : Set V}
    (hstep : ∀ A, Φ (H.zeroForcingStep A) ⊆ K.zeroForcingStep (Φ A))
    (hB : H.IsZeroForcingSet B)
    (hcover : ∀ y, y ∈ Φ B ∨ ∃ x, ∀ A, x ∈ A → y ∈ Φ A) :
    K.IsZeroForcingSet (Φ B) := by
  have hiter : ∀ n, Φ ((H.zeroForcingStep)^[n] B) ⊆ (K.zeroForcingStep)^[n] (Φ B) := by
    intro n; induction n with
    | zero => exact Set.Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hstep _).trans (zeroForcingStep_mono ih)
  refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
  rcases hcover y with hy | ⟨x, hx⟩
  · exact K.subset_zeroForcingClosure (Φ B) hy
  · obtain ⟨n, hn⟩ := (H.mem_zeroForcingClosure B x).mp (hB ▸ Set.mem_univ x)
    exact (K.mem_zeroForcingClosure (Φ B) y).mpr ⟨n, hiter n (hx _ hn)⟩

/-- **Subgraph-to-supergraph stalled transfer**: if `G ≤ H` and every vertex in `S` has at least
two distinct `G`-neighbors outside `S`, then `S` is stalled in `H`. -/
theorem isStalledZeroForcingSet_of_le_of_two_uncolored_neighbors {G H : SimpleGraph V} {S : Set V}
    (hGH : G ≤ H)
    (htwo : ∀ x ∈ S, ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ∉ S ∧ w₂ ∉ S ∧ G.Adj x w₁ ∧ G.Adj x w₂) :
    H.IsStalledZeroForcingSet S :=
  (H.isStalledZeroForcingSet_iff_two_uncolored_neighbors S).mpr fun x hx ↦
    let ⟨w₁, w₂, hne, hw₁, hw₂, ha₁, ha₂⟩ := htwo x hx
    Or.inr ⟨w₁, w₂, hne, hw₁, hw₂, hGH ha₁, hGH ha₂⟩

/-- **Subgraph-to-supergraph failed transfer**: if `G ≤ H`, `S ≠ Set.univ`, and every vertex in `S`
has at least two distinct `G`-neighbors outside `S`, then `S` is a failed zero forcing set in
`H`. -/
theorem isFailedZeroForcingSet_of_le_of_two_uncolored_neighbors {G H : SimpleGraph V} {S : Set V}
    (hGH : G ≤ H) (hne : S ≠ Set.univ)
    (htwo : ∀ x ∈ S, ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ∉ S ∧ w₂ ∉ S ∧ G.Adj x w₁ ∧ G.Adj x w₂) :
    H.IsFailedZeroForcingSet S :=
  (isStalledZeroForcingSet_of_le_of_two_uncolored_neighbors hGH htwo)
    |>.isFailedZeroForcingSet_of_ne_univ hne

/-! ### 3. Maximal, Maximum, Minimum Sets and the Failed Zero Forcing Number -/

/-- A vertex subset `S` of `G` is a **maximal failed zero forcing set** if `S` is failed and every
strict superset `T ⊃ S` is a zero forcing set. -/
def IsMaximalFailedZeroForcingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsFailedZeroForcingSet S ∧ ∀ T, S ⊂ T → G.IsZeroForcingSet T

lemma isMaximalFailedZeroForcingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsMaximalFailedZeroForcingSet S =
      (G.IsFailedZeroForcingSet S ∧ ∀ T, S ⊂ T → G.IsZeroForcingSet T) := rfl

@[grind =]
lemma isMaximalFailedZeroForcingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsMaximalFailedZeroForcingSet S ↔
      G.IsFailedZeroForcingSet S ∧ ∀ T, S ⊂ T → G.IsZeroForcingSet T := Iff.rfl

/-- A set `S` is a maximal failed zero forcing set if and only if `S` is failed and inserting any
vertex `v ∉ S` produces a zero forcing set. -/
theorem isMaximalFailedZeroForcingSet_iff_insert (G : SimpleGraph V) (S : Set V) :
    G.IsMaximalFailedZeroForcingSet S ↔
      G.IsFailedZeroForcingSet S ∧ ∀ v ∉ S, G.IsZeroForcingSet (insert v S) := by
  refine ⟨fun ⟨hS, hmax⟩ ↦ ⟨hS, fun v hv ↦ hmax (insert v S) (Set.ssubset_insert hv)⟩,
    fun ⟨hS, hins⟩ ↦ ⟨hS, fun T hST ↦ ?_⟩⟩
  obtain ⟨v, hvT, hvS⟩ := Set.exists_of_ssubset hST
  exact (hins v hvS).mono (Set.insert_subset hvT hST.subset)

/-- Every maximal failed zero forcing set is stalled. -/
theorem IsMaximalFailedZeroForcingSet.isStalledZeroForcingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsMaximalFailedZeroForcingSet S) : G.IsStalledZeroForcingSet S := by
  rw [isStalledZeroForcingSet_iff_forall_not_zeroForces]
  intro u v hf
  have hzf : G.IsZeroForcingSet (insert v S) :=
    ((G.isMaximalFailedZeroForcingSet_iff_insert S).mp hS).2 v hf.2.1
  exact hS.1 ((isZeroForcingSet_insert_iff_of_zeroForces hf).mp hzf)

/-- Every maximal failed zero forcing set is a proper stalled zero forcing set. -/
theorem IsMaximalFailedZeroForcingSet.isProperStalledZeroForcingSet {G : SimpleGraph V}
    {S : Set V} (hS : G.IsMaximalFailedZeroForcingSet S) : G.IsProperStalledZeroForcingSet S :=
  ⟨hS.1.ne_univ, hS.isStalledZeroForcingSet⟩

/-- Graph isomorphisms preserve and reflect maximal failed zero forcing sets under direct image. -/
lemma Iso.isMaximalFailedZeroForcingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsMaximalFailedZeroForcingSet (e '' S) ↔ G.IsMaximalFailedZeroForcingSet S := by
  simp only [isMaximalFailedZeroForcingSet_iff_insert, e.isFailedZeroForcingSet_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hzf := h (e v) (by simpa [e.injective.mem_set_image] using hv)
    rw [← Set.image_insert_eq] at hzf
    exact (e.isZeroForcingSet_image_iff (insert v S)).mp hzf
  · obtain ⟨v, rfl⟩ := e.surjective w
    rw [← Set.image_insert_eq]
    exact (e.isZeroForcingSet_image_iff (insert v S)).mpr
      (h v (by simpa [e.injective.mem_set_image] using hw))

/-- The **failed zero forcing number** $F(G)$ of a graph `G`: the maximum cardinality of a failed
zero forcing set in `G` (meaningful for `[Finite V]`, where `Set.ncard` agrees with finite
cardinality; equals `0` on empty vertex types). -/
noncomputable def failedZeroForcingNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, G.IsFailedZeroForcingSet S ∧ S.ncard = k}

lemma failedZeroForcingNumber_def (G : SimpleGraph V) :
    G.failedZeroForcingNumber =
      sSup {k : ℕ | ∃ S : Set V, G.IsFailedZeroForcingSet S ∧ S.ncard = k} := rfl

lemma bddAbove_failedZeroForcing_ncard [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : Set V, G.IsFailedZeroForcingSet S ∧ S.ncard = k} :=
  ⟨Nat.card V, fun _ ⟨S, _, hk⟩ ↦
    hk ▸ (Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)).trans_eq (Set.ncard_univ V)⟩

/-- Every failed zero forcing set in a finite graph has cardinality at most
`SimpleGraph.failedZeroForcingNumber`. -/
lemma IsFailedZeroForcingSet.ncard_le_failedZeroForcingNumber [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsFailedZeroForcingSet S) : S.ncard ≤ G.failedZeroForcingNumber :=
  le_csSup G.bddAbove_failedZeroForcing_ncard ⟨S, hS, rfl⟩

/-- Subgraph-to-supergraph failed zero forcing number lower bound for finite graphs. -/
theorem ncard_le_failedZeroForcingNumber_of_le_of_two_uncolored_neighbors [Finite V]
    {G H : SimpleGraph V} {S : Set V} (hGH : G ≤ H) (hne : S ≠ Set.univ)
    (htwo : ∀ x ∈ S, ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ∉ S ∧ w₂ ∉ S ∧ G.Adj x w₁ ∧ G.Adj x w₂) :
    S.ncard ≤ H.failedZeroForcingNumber :=
  (isFailedZeroForcingSet_of_le_of_two_uncolored_neighbors hGH hne
    htwo).ncard_le_failedZeroForcingNumber

/-- Upper-bound characterization of `SimpleGraph.failedZeroForcingNumber` on finite graphs. -/
lemma failedZeroForcingNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.failedZeroForcingNumber ≤ k ↔ ∀ S : Set V, G.IsFailedZeroForcingSet S → S.ncard ≤ k := by
  refine ⟨fun hk S hS ↦ hS.ncard_le_failedZeroForcingNumber.trans hk, fun h ↦ ?_⟩
  by_cases hne : {m : ℕ | ∃ S : Set V, G.IsFailedZeroForcingSet S ∧ S.ncard = m}.Nonempty
  · exact csSup_le hne fun _ ⟨S, hS, hm⟩ ↦ hm ▸ h S hS
  · rw [failedZeroForcingNumber_def, Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact Nat.zero_le k

/-- Every finite nonempty graph admits a failed zero forcing set attaining
`SimpleGraph.failedZeroForcingNumber`. -/
theorem exists_isFailedZeroForcingSet_ncard_eq [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ S : Set V, G.IsFailedZeroForcingSet S ∧ S.ncard = G.failedZeroForcingNumber :=
  Nat.sSup_mem (s := {k : ℕ | ∃ S : Set V, G.IsFailedZeroForcingSet S ∧ S.ncard = k})
    ⟨0, ∅, G.isFailedZeroForcingSet_empty, Set.ncard_empty V⟩ G.bddAbove_failedZeroForcing_ncard

/-- The failed zero forcing number of any graph on an empty vertex type is `0`. -/
lemma failedZeroForcingNumber_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.failedZeroForcingNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.failedZeroForcingNumber_le_iff.mpr fun S hS ↦
    (hS.ne_univ (Subsingleton.elim S Set.univ)).elim)

/-- Graph isomorphisms preserve `SimpleGraph.failedZeroForcingNumber`. -/
lemma Iso.failedZeroForcingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.failedZeroForcingNumber = H.failedZeroForcingNumber := by
  rw [failedZeroForcingNumber_def, failedZeroForcingNumber_def]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hk⟩ ↦ ⟨e '' S, (e.isFailedZeroForcingSet_image_iff S).mpr hS,
      by rw [Set.ncard_image_of_injective S e.injective, hk]⟩,
    fun ⟨T, hT, hk⟩ ↦ ⟨e.symm '' T, (e.symm.isFailedZeroForcingSet_image_iff T).mpr hT,
      by rw [Set.ncard_image_of_injective T e.symm.injective, hk]⟩⟩

/-- A vertex subset `S` of `G` is a **maximum failed zero forcing set** if `S` is failed and
every failed zero forcing set `T` satisfies `T.ncard ≤ S.ncard`. -/
def IsMaximumFailedZeroForcingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsFailedZeroForcingSet S ∧ ∀ T, G.IsFailedZeroForcingSet T → T.ncard ≤ S.ncard

lemma isMaximumFailedZeroForcingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsMaximumFailedZeroForcingSet S =
      (G.IsFailedZeroForcingSet S ∧ ∀ T, G.IsFailedZeroForcingSet T → T.ncard ≤ S.ncard) := rfl

@[grind =]
lemma isMaximumFailedZeroForcingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsMaximumFailedZeroForcingSet S ↔
      G.IsFailedZeroForcingSet S ∧ ∀ T, G.IsFailedZeroForcingSet T → T.ncard ≤ S.ncard := Iff.rfl

/-- On a finite graph, a set `S` is a maximum failed zero forcing set if and only if it is failed
and has cardinality equal to `G.failedZeroForcingNumber`. -/
theorem isMaximumFailedZeroForcingSet_iff_ncard_eq [Finite V] {G : SimpleGraph V} {S : Set V} :
    G.IsMaximumFailedZeroForcingSet S ↔
      G.IsFailedZeroForcingSet S ∧ S.ncard = G.failedZeroForcingNumber :=
  ⟨fun hS ↦ ⟨hS.1, le_antisymm hS.1.ncard_le_failedZeroForcingNumber
      (G.failedZeroForcingNumber_le_iff.mpr hS.2)⟩,
    fun ⟨hS, hcard⟩ ↦ ⟨hS, fun _ hT ↦ hcard ▸ hT.ncard_le_failedZeroForcingNumber⟩⟩

/-- Every finite nonempty graph admits a maximum failed zero forcing set. -/
theorem exists_isMaximumFailedZeroForcingSet [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ S : Set V, G.IsMaximumFailedZeroForcingSet S :=
  let ⟨S, hS, hcard⟩ := G.exists_isFailedZeroForcingSet_ncard_eq
  ⟨S, isMaximumFailedZeroForcingSet_iff_ncard_eq.mpr ⟨hS, hcard⟩⟩

/-- Every maximum failed zero forcing set in a finite graph is a maximal failed zero forcing set. -/
theorem IsMaximumFailedZeroForcingSet.isMaximalFailedZeroForcingSet [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsMaximumFailedZeroForcingSet S) :
    G.IsMaximalFailedZeroForcingSet S :=
  ⟨hS.1, fun T hST ↦ by_contra fun hT ↦
    absurd (hS.2 T hT) (not_le_of_gt (Set.ncard_lt_ncard hST (Set.toFinite T)))⟩

/-- Every maximum failed zero forcing set in a finite graph is stalled. -/
theorem IsMaximumFailedZeroForcingSet.isStalledZeroForcingSet [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsMaximumFailedZeroForcingSet S) : G.IsStalledZeroForcingSet S :=
  hS.isMaximalFailedZeroForcingSet.isStalledZeroForcingSet

/-- Every maximum failed zero forcing set in a finite graph is a proper stalled zero forcing set. -/
theorem IsMaximumFailedZeroForcingSet.isProperStalledZeroForcingSet [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsMaximumFailedZeroForcingSet S) : G.IsProperStalledZeroForcingSet S :=
  hS.isMaximalFailedZeroForcingSet.isProperStalledZeroForcingSet

/-- A vertex subset `S` of `G` is a **minimum zero forcing set** if `S` is a zero forcing set and
every zero forcing set `T` satisfies `S.ncard ≤ T.ncard`. -/
def IsMinimumZeroForcingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsZeroForcingSet S ∧ ∀ T, G.IsZeroForcingSet T → S.ncard ≤ T.ncard

lemma isMinimumZeroForcingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsMinimumZeroForcingSet S =
      (G.IsZeroForcingSet S ∧ ∀ T, G.IsZeroForcingSet T → S.ncard ≤ T.ncard) := rfl

@[grind =]
lemma isMinimumZeroForcingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsMinimumZeroForcingSet S ↔
      G.IsZeroForcingSet S ∧ ∀ T, G.IsZeroForcingSet T → S.ncard ≤ T.ncard := Iff.rfl

/-- A set `S` is a minimum zero forcing set if and only if it is a zero forcing set of cardinality
equal to `G.zeroForcingNumber`. -/
theorem isMinimumZeroForcingSet_iff_ncard_eq {G : SimpleGraph V} {S : Set V} :
    G.IsMinimumZeroForcingSet S ↔ G.IsZeroForcingSet S ∧ S.ncard = G.zeroForcingNumber :=
  ⟨fun hS ↦ ⟨hS.1, le_antisymm
      (let ⟨T, hT, hcard⟩ := G.exists_isZeroForcingSet_ncard_eq; hcard ▸ hS.2 T hT)
      (G.zeroForcingNumber_le_of_isZeroForcingSet hS.1)⟩,
    fun ⟨hS, hcard⟩ ↦ ⟨hS, fun _ hT ↦ hcard.symm ▸ G.zeroForcingNumber_le_of_isZeroForcingSet hT⟩⟩

/-- Every graph admits a minimum zero forcing set. -/
theorem exists_isMinimumZeroForcingSet (G : SimpleGraph V) :
    ∃ S : Set V, G.IsMinimumZeroForcingSet S :=
  let ⟨S, hS, hcard⟩ := G.exists_isZeroForcingSet_ncard_eq
  ⟨S, isMinimumZeroForcingSet_iff_ncard_eq.mpr ⟨hS, hcard⟩⟩

end FailedAndStalled

/-! ### 4. Nontrivial Witnesses on `pathGraph 3` -/

section Witnesses

private lemma zeroForces_pathGraph_three_zero_one :
    (pathGraph 3).ZeroForces ({0} : Set (Fin 3)) 0 1 := by
  refine ⟨by simp, by simp, by simp [pathGraph_adj], fun w hw hw0 ↦ ?_⟩
  fin_cases w <;> simp_all [pathGraph_adj]

private lemma isZeroForcingSet_pathGraph_three_zero :
    (pathGraph 3).IsZeroForcingSet ({0} : Set (Fin 3)) := by
  have h1 : (1 : Fin 3) ∈ (pathGraph 3).zeroForcingStep ({0} : Set (Fin 3)) :=
    ((pathGraph 3).mem_zeroForcingStep _ _).mpr (Or.inr ⟨0, zeroForces_pathGraph_three_zero_one⟩)
  have h2 : (2 : Fin 3) ∈ ((pathGraph 3).zeroForcingStep)^[2] ({0} : Set (Fin 3)) := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    by_cases h2mem : (2 : Fin 3) ∈ (pathGraph 3).zeroForcingStep ({0} : Set (Fin 3))
    · exact (pathGraph 3).subset_zeroForcingStep _ h2mem
    · refine ((pathGraph 3).mem_zeroForcingStep _ _).mpr
        (Or.inr ⟨1, h1, h2mem, by simp [pathGraph_adj], fun w hw hwS ↦ ?_⟩)
      fin_cases w
      · exact (hwS ((pathGraph 3).subset_zeroForcingStep _ (Set.mem_singleton 0))).elim
      · exact (hwS h1).elim
      · rfl
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  fin_cases v
  · exact (pathGraph 3).subset_zeroForcingClosure _ (Set.mem_singleton 0)
  · exact (pathGraph 3).zeroForcingStep_subset_zeroForcingClosure _ h1
  · exact ((pathGraph 3).mem_zeroForcingClosure _ _).mpr ⟨2, h2⟩

private lemma isZeroForcingSet_pathGraph_three_pair_one_two :
    (pathGraph 3).IsZeroForcingSet (insert 2 ({1} : Set (Fin 3))) := by
  have hf : (pathGraph 3).ZeroForces (insert 2 ({1} : Set (Fin 3))) 1 0 := by
    refine ⟨by simp, by simp, by simp [pathGraph_adj], fun w hw hwS ↦ ?_⟩
    fin_cases w <;> simp_all [pathGraph_adj]
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  fin_cases v
  · exact (pathGraph 3).zeroForcingStep_subset_zeroForcingClosure _
      (((pathGraph 3).mem_zeroForcingStep _ _).mpr (Or.inr ⟨1, hf⟩))
  · exact (pathGraph 3).subset_zeroForcingClosure _ (by simp)
  · exact (pathGraph 3).subset_zeroForcingClosure _ (by simp)

/-- Positive witness for `SimpleGraph.IsStalledZeroForcingSet` on the nontrivial graph
`pathGraph 3`. -/
theorem isStalledZeroForcingSet_pathGraph_three :
    (pathGraph 3).IsStalledZeroForcingSet ({1} : Set (Fin 3)) :=
  ((pathGraph 3).isStalledZeroForcingSet_iff_two_uncolored_neighbors _).mpr fun u hu ↦ by
    rw [Set.mem_singleton_iff] at hu; subst hu
    exact Or.inr ⟨0, 2, by decide, by simp, by simp,
      by simp [pathGraph_adj], by simp [pathGraph_adj]⟩

/-- Negative witness for `SimpleGraph.IsStalledZeroForcingSet` on the nontrivial graph
`pathGraph 3`. -/
theorem not_isStalledZeroForcingSet_pathGraph_three :
    ¬ (pathGraph 3).IsStalledZeroForcingSet ({0} : Set (Fin 3)) := fun h ↦
  ((pathGraph 3).isStalledZeroForcingSet_iff_forall_not_zeroForces _).mp h 0 1
    zeroForces_pathGraph_three_zero_one

/-- Positive witness for `SimpleGraph.IsProperStalledZeroForcingSet` on the nontrivial graph
`pathGraph 3`. -/
theorem isProperStalledZeroForcingSet_pathGraph_three :
    (pathGraph 3).IsProperStalledZeroForcingSet ({1} : Set (Fin 3)) :=
  ⟨fun h ↦ by have h0 := Set.ext_iff.mp h 0; simp at h0, isStalledZeroForcingSet_pathGraph_three⟩

/-- Negative witness for `SimpleGraph.IsProperStalledZeroForcingSet` on the nontrivial graph
`pathGraph 3`. -/
theorem not_isProperStalledZeroForcingSet_pathGraph_three :
    ¬ (pathGraph 3).IsProperStalledZeroForcingSet ({0} : Set (Fin 3)) :=
  fun h ↦ not_isStalledZeroForcingSet_pathGraph_three h.2

/-- Positive witness for `SimpleGraph.IsFailedZeroForcingSet` on the nontrivial graph
`pathGraph 3`. -/
theorem isFailedZeroForcingSet_pathGraph_three :
    (pathGraph 3).IsFailedZeroForcingSet ({1} : Set (Fin 3)) :=
  isProperStalledZeroForcingSet_pathGraph_three.isFailedZeroForcingSet

/-- Negative witness for `SimpleGraph.IsFailedZeroForcingSet` on the nontrivial graph
`pathGraph 3`. -/
theorem not_isFailedZeroForcingSet_pathGraph_three :
    ¬ (pathGraph 3).IsFailedZeroForcingSet ({0} : Set (Fin 3)) :=
  not_not.mpr isZeroForcingSet_pathGraph_three_zero

/-- Positive witness for `SimpleGraph.IsMaximalFailedZeroForcingSet` on the nontrivial graph
`pathGraph 3`. -/
theorem isMaximalFailedZeroForcingSet_pathGraph_three :
    (pathGraph 3).IsMaximalFailedZeroForcingSet ({1} : Set (Fin 3)) :=
  ((pathGraph 3).isMaximalFailedZeroForcingSet_iff_insert _).mpr
    ⟨isFailedZeroForcingSet_pathGraph_three, fun v hv ↦ by
      fin_cases v
      · exact isZeroForcingSet_pathGraph_three_zero.mono (by simp)
      · exact (hv (Set.mem_singleton 1)).elim
      · exact isZeroForcingSet_pathGraph_three_pair_one_two⟩

/-- Negative witness for `SimpleGraph.IsMaximalFailedZeroForcingSet` on the nontrivial graph
`pathGraph 3`. -/
theorem not_isMaximalFailedZeroForcingSet_pathGraph_three :
    ¬ (pathGraph 3).IsMaximalFailedZeroForcingSet ({0} : Set (Fin 3)) :=
  fun h ↦ not_isFailedZeroForcingSet_pathGraph_three h.1

/-- Positive witness for `SimpleGraph.IsMaximumFailedZeroForcingSet` on the nontrivial graph
`pathGraph 3`. -/
theorem isMaximumFailedZeroForcingSet_pathGraph_three :
    (pathGraph 3).IsMaximumFailedZeroForcingSet ({1} : Set (Fin 3)) := by
  refine ⟨isFailedZeroForcingSet_pathGraph_three, fun T hT ↦ ?_⟩
  rw [Set.ncard_singleton]; by_contra hgt
  have h2 : 2 ≤ T.ncard := by omega
  by_cases h0 : (0 : Fin 3) ∈ T
  · exact hT (isZeroForcingSet_pathGraph_three_zero.mono (Set.singleton_subset_iff.mpr h0))
  · have hsub : T ⊆ insert 2 ({1} : Set (Fin 3)) := fun x hx ↦ by
      fin_cases x
      · exact (h0 hx).elim
      · simp
      · simp
    have hcard : (insert 2 ({1} : Set (Fin 3))).ncard = 2 := Set.ncard_pair (by decide)
    have heq : T = insert 2 ({1} : Set (Fin 3)) :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    exact hT (heq ▸ isZeroForcingSet_pathGraph_three_pair_one_two)

/-- Negative witness for `SimpleGraph.IsMaximumFailedZeroForcingSet` on the nontrivial graph
`pathGraph 3`. -/
theorem not_isMaximumFailedZeroForcingSet_pathGraph_three :
    ¬ (pathGraph 3).IsMaximumFailedZeroForcingSet ({0} : Set (Fin 3)) :=
  fun h ↦ not_isFailedZeroForcingSet_pathGraph_three h.1

/-- Positive witness for `SimpleGraph.IsMinimumZeroForcingSet` on the nontrivial graph
`pathGraph 3`. -/
theorem isMinimumZeroForcingSet_pathGraph_three :
    (pathGraph 3).IsMinimumZeroForcingSet ({0} : Set (Fin 3)) :=
  isMinimumZeroForcingSet_iff_ncard_eq.mpr
    ⟨isZeroForcingSet_pathGraph_three_zero, by
      rw [Set.ncard_singleton, zeroForcingNumber_pathGraph (by omega)]⟩

/-- Negative witness for `SimpleGraph.IsMinimumZeroForcingSet` on the nontrivial graph
`pathGraph 3`. -/
theorem not_isMinimumZeroForcingSet_pathGraph_three :
    ¬ (pathGraph 3).IsMinimumZeroForcingSet ({1} : Set (Fin 3)) :=
  fun h ↦ isFailedZeroForcingSet_pathGraph_three h.1

end Witnesses

/-! ### 5. Fetchie--Jacob--Saavedra Extremal Bounds and Characterizations -/

section ExtremalBounds

variable {V : Type*}

/-- **Fetchie--Jacob--Saavedra lower bound**: for every finite graph `G`,
$Z(G) \le F(G) + 1$. -/
theorem zeroForcingNumber_le_failedZeroForcingNumber_add_one [Finite V] (G : SimpleGraph V) :
    G.zeroForcingNumber ≤ G.failedZeroForcingNumber + 1 := by
  by_cases hne : Nonempty V
  · obtain ⟨B, hB, hcard⟩ := G.exists_isZeroForcingSet_ncard_eq
    have hpos : 0 < B.ncard := hcard.symm ▸ G.one_le_zeroForcingNumber
    obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite B)).mp hpos
    have hdiff : (B \ {v}).ncard + 1 = B.ncard :=
      Set.ncard_sdiff_singleton_add_one hv (Set.toFinite B)
    have hfail : G.IsFailedZeroForcingSet (B \ {v}) := fun hzf ↦ by
      have hle := G.zeroForcingNumber_le_of_isZeroForcingSet hzf
      omega
    have hle := hfail.ncard_le_failedZeroForcingNumber
    omega
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [G.zeroForcingNumber_eq_zero_iff.mpr this]
    exact Nat.zero_le _

/-- For every finite nonempty graph `G`, $F(G) + 1 \le |V(G)|$. -/
theorem failedZeroForcingNumber_add_one_le_natCard [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.failedZeroForcingNumber + 1 ≤ Nat.card V := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isFailedZeroForcingSet_ncard_eq
  have hlt : S.ncard < (Set.univ : Set V).ncard :=
    Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hS.ne_univ) (Set.toFinite _)
  rw [hcard, Set.ncard_univ] at hlt
  exact hlt

/-- For every finite graph `G`, $F(G) \le |V(G)| - 1$. -/
theorem failedZeroForcingNumber_le_card_sub_one [Fintype V] (G : SimpleGraph V) :
    G.failedZeroForcingNumber ≤ Fintype.card V - 1 := by
  by_cases hne : Nonempty V
  · have h := G.failedZeroForcingNumber_add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at h
    omega
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [G.failedZeroForcingNumber_eq_zero_of_isEmpty]
    exact Nat.zero_le _

/-- **Fetchie--Jacob--Saavedra characterization of $F(G) = n - 1$**: a finite nonempty graph `G`
satisfies $F(G) = |V(G)| - 1$ if and only if `G` has an isolated vertex. -/
theorem failedZeroForcingNumber_eq_card_sub_one_iff [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.failedZeroForcingNumber = Fintype.card V - 1 ↔ ∃ v : V, G.IsIsolated v := by
  refine ⟨fun hF ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · obtain ⟨S, hS, hcard⟩ := G.exists_isFailedZeroForcingSet_ncard_eq
    have hsum := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card] at hsum
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    have hc1 : Sᶜ.ncard = 1 := by omega
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hc1
    have hSv : S = ({v}ᶜ : Set V) := by rw [← compl_compl S, hv]
    exact ⟨v, (G.isFailedZeroForcingSet_compl_singleton_iff_isIsolated v).mp (hSv ▸ hS)⟩
  · refine le_antisymm G.failedZeroForcingNumber_le_card_sub_one ?_
    have hfail : G.IsFailedZeroForcingSet ({v}ᶜ : Set V) :=
      (G.isFailedZeroForcingSet_compl_singleton_iff_isIsolated v).mpr hv
    have hsum := Set.ncard_add_ncard_compl ({v} : Set V)
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at hsum
    have hle := hfail.ncard_le_failedZeroForcingNumber
    omega

/-- For distinct vertices `u ≠ v`, the complement `{u, v}ᶜ` is a stalled zero forcing set of `G` if
and only if `{u, v}` is a module (homogeneous pair) of `G`. -/
theorem isStalledZeroForcingSet_compl_pair_iff_isModule {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) :
    G.IsStalledZeroForcingSet ({u, v}ᶜ : Set V) ↔ G.IsModule ({u, v} : Set V) := by
  rw [isStalledZeroForcingSet_iff_two_uncolored_neighbors, isModule_iff_forall_or_forall_not]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rcases h x hx with hall | ⟨w₁, w₂, hne, hw₁, hw₂, ha₁, ha₂⟩
    · refine Or.inr fun a ha hxa ↦ hall a hxa ha
    · simp only [Set.mem_compl_iff, not_not, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
      refine Or.inl fun a ha ↦ ?_
      rcases ha with rfl | rfl <;> rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl <;>
        first | exact ha₁ | exact ha₂ | exact (hne rfl).elim
  · rcases h hx with hall | hnone
    · exact Or.inr ⟨u, v, huv, by simp, by simp, hall u (by simp), hall v (by simp)⟩
    · exact Or.inl fun w haw hw ↦ hnone w hw haw

/-- **Fetchie--Jacob--Saavedra characterization of $F(G) = n - 2$**: a finite connected graph `G`
on at least `2` vertices satisfies $F(G) = |V(G)| - 2$ if and only if `G` admits a `2`-element
module (a pair of twins). -/
theorem Connected.failedZeroForcingNumber_eq_card_sub_two_iff [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    G.failedZeroForcingNumber = Fintype.card V - 2 ↔
      ∃ M : Set V, G.IsModule M ∧ M.ncard = 2 := by
  have : Nonempty V := hG.nonempty
  have hnoiso : ¬ ∃ v : V, G.IsIsolated v := by
    rintro ⟨v, hv⟩
    obtain ⟨w, hwv⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
    obtain ⟨p⟩ := hG v w
    cases p with
    | nil => exact hwv rfl
    | cons hadj _ => exact hv _ hadj
  have hne1 : G.failedZeroForcingNumber ≠ Fintype.card V - 1 :=
    (G.failedZeroForcingNumber_eq_card_sub_one_iff).not.mpr hnoiso
  have hle2 : G.failedZeroForcingNumber ≤ Fintype.card V - 2 := by
    have hle1 := G.failedZeroForcingNumber_le_card_sub_one
    omega
  refine ⟨fun hF ↦ ?_, fun ⟨M, hM, hMcard⟩ ↦ ?_⟩
  · obtain ⟨S, hS⟩ := G.exists_isMaximumFailedZeroForcingSet
    have hScard : S.ncard = Fintype.card V - 2 :=
      (isMaximumFailedZeroForcingSet_iff_ncard_eq.mp hS).2.trans hF
    have hsum := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card] at hsum
    have hMcard : Sᶜ.ncard = 2 := by omega
    obtain ⟨u, v, huv, hcompl⟩ := Set.ncard_eq_two.mp hMcard
    have hS_eq : S = ({u, v}ᶜ : Set V) := by rw [← compl_compl S, hcompl]
    exact ⟨{u, v}, (isStalledZeroForcingSet_compl_pair_iff_isModule huv).mp
      (hS_eq ▸ hS.isStalledZeroForcingSet), Set.ncard_pair huv⟩
  · refine le_antisymm hle2 ?_
    obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp hMcard
    have hst : G.IsStalledZeroForcingSet ({u, v}ᶜ : Set V) :=
      (isStalledZeroForcingSet_compl_pair_iff_isModule huv).mpr hM
    have hfail : G.IsFailedZeroForcingSet ({u, v}ᶜ : Set V) :=
      hst.isFailedZeroForcingSet_of_ne_univ
        (fun huniv ↦ (huniv ▸ Set.mem_univ u : u ∈ ({u, v}ᶜ : Set V)) (by simp))
    have hsum := Set.ncard_add_ncard_compl ({u, v} : Set V)
    rw [Set.ncard_pair huv, Nat.card_eq_fintype_card] at hsum
    have hle := hfail.ncard_le_failedZeroForcingNumber
    omega

/-- The empty graph on a finite vertex type `V` has failed zero forcing number
`Fintype.card V - 1`. -/
theorem failedZeroForcingNumber_bot [Fintype V] :
    (⊥ : SimpleGraph V).failedZeroForcingNumber = Fintype.card V - 1 := by
  by_cases hne : Nonempty V
  · have ⟨v⟩ := hne
    exact ((⊥ : SimpleGraph V).failedZeroForcingNumber_eq_card_sub_one_iff).mpr
      ⟨v, fun _ hadj ↦ hadj⟩
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [(⊥ : SimpleGraph V).failedZeroForcingNumber_eq_zero_of_isEmpty, Fintype.card_eq_zero]

/-- Every nontrivial finite complete graph has failed zero forcing number `Nat.card V - 2`. -/
theorem failedZeroForcingNumber_top [Finite V] [Nontrivial V] :
    (⊤ : SimpleGraph V).failedZeroForcingNumber = Nat.card V - 2 := by
  classical
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  have hconn : (⊤ : SimpleGraph V).Connected :=
    ⟨fun u v ↦ by
      rcases eq_or_ne u v with rfl | hne
      · exact ⟨Walk.nil⟩
      · exact ⟨Walk.cons hne Walk.nil⟩⟩
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact hconn.failedZeroForcingNumber_eq_card_sub_two_iff h2 |>.mpr
    ⟨{u, v}, isModule_top {u, v}, Set.ncard_pair huv⟩

end ExtremalBounds

/-! ### 6. Cartesian Product Lower Bound -/

section BoxProd

variable {V W : Type*}

private lemma zeroForcingStep_prod_univ_subset (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set V) :
    (G □ H).zeroForcingStep (S ×ˢ (Set.univ : Set W)) ⊆
      (G.zeroForcingStep S) ×ˢ (Set.univ : Set W) := by
  rintro ⟨v, w'⟩ hmem
  rcases ((G □ H).mem_zeroForcingStep _ _).mp hmem with hS | ⟨⟨u, w⟩, hf⟩
  · exact ⟨G.subset_zeroForcingStep S hS.1, trivial⟩
  · refine ⟨((G.mem_zeroForcingStep S v).mpr (Or.inr ⟨u, ?_⟩)), trivial⟩
    have huS : u ∈ S := hf.1.1
    have hvS : v ∉ S := fun hv ↦ hf.2.1 ⟨hv, trivial⟩
    have huv : G.Adj u v ∧ w = w' := by
      rcases boxProd_adj.mp hf.2.2.1 with hleft | ⟨_, heq⟩
      · exact hleft
      · exact (hvS ((show u = v from heq) ▸ huS)).elim
    refine ⟨huS, hvS, huv.1, fun z haz hzS ↦ ?_⟩
    have heq : (z, w) = (v, w') :=
      hf.2.2.2 (z, w) (boxProd_adj_left.mpr haz) fun hzw ↦ hzS hzw.1
    exact (Prod.mk.inj heq).1

/-- Lifting a stalled zero forcing set `S` of `G` to `S ×ˢ Set.univ` yields a stalled zero forcing
set in the Cartesian product `G □ H`. -/
theorem IsStalledZeroForcingSet.prod_univ {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V}
    (hS : G.IsStalledZeroForcingSet S) :
    (G □ H).IsStalledZeroForcingSet (S ×ˢ (Set.univ : Set W)) := by
  refine Set.Subset.antisymm ?_ ((G □ H).subset_zeroForcingStep _)
  have hsub := zeroForcingStep_prod_univ_subset G H S
  rwa [(G.isStalledZeroForcingSet_iff S).mp hS] at hsub

/-- Lifting a failed zero forcing set `S` of `G` to `S ×ˢ Set.univ` yields a failed zero forcing
set in `G □ H` whenever `W` is nonempty. -/
theorem IsFailedZeroForcingSet.prod_univ [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set V} (hS : G.IsFailedZeroForcingSet S) :
    (G □ H).IsFailedZeroForcingSet (S ×ˢ (Set.univ : Set W)) := by
  have hiter : ∀ n, ((G □ H).zeroForcingStep)^[n] (S ×ˢ (Set.univ : Set W)) ⊆
      ((G.zeroForcingStep)^[n] S) ×ˢ (Set.univ : Set W) := by
    intro n; induction n with
    | zero => exact Set.Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (zeroForcingStep_mono ih).trans (zeroForcingStep_prod_univ_subset G H _)
  intro hzf
  obtain ⟨w⟩ := ‹Nonempty W›
  refine hS (Set.eq_univ_iff_forall.mpr fun v ↦ ?_)
  obtain ⟨n, hn⟩ := ((G □ H).mem_zeroForcingClosure _ (v, w)).mp (hzf ▸ Set.mem_univ (v, w))
  exact (G.mem_zeroForcingClosure S v).mpr ⟨n, (hiter n hn).1⟩

/-- Left factor Cartesian product lower bound:
$|V(H)| \cdot F(G) \le F(G \mathbin{\square} H)$. -/
theorem mul_failedZeroForcingNumber_le_boxProd_left [Finite V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    Fintype.card W * G.failedZeroForcingNumber ≤ (G □ H).failedZeroForcingNumber := by
  by_cases hV : Nonempty V
  · by_cases hW : Nonempty W
    · obtain ⟨S, hS, hcard⟩ := G.exists_isFailedZeroForcingSet_ncard_eq
      have hprod : (G □ H).IsFailedZeroForcingSet (S ×ˢ (Set.univ : Set W)) := hS.prod_univ
      have hle := hprod.ncard_le_failedZeroForcingNumber
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, hcard, Nat.mul_comm] at hle
      exact hle
    · have : IsEmpty W := not_nonempty_iff.mp hW
      simp
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [G.failedZeroForcingNumber_eq_zero_of_isEmpty, Nat.mul_zero]
    exact Nat.zero_le _

/-- Right factor Cartesian product lower bound:
$|V(G)| \cdot F(H) \le F(G \mathbin{\square} H)$. -/
theorem mul_failedZeroForcingNumber_le_boxProd_right [Fintype V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    Fintype.card V * H.failedZeroForcingNumber ≤ (G □ H).failedZeroForcingNumber := by
  rw [(G.boxProdComm H).failedZeroForcingNumber_eq]
  exact mul_failedZeroForcingNumber_le_boxProd_left H G

/-- **Cartesian product lower bound for the failed zero forcing number**:
$\max(|V(H)| \cdot F(G),\, |V(G)| \cdot F(H)) \le F(G \mathbin{\square} H)$. -/
theorem max_mul_failedZeroForcingNumber_le_boxProd [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    max (Fintype.card W * G.failedZeroForcingNumber)
      (Fintype.card V * H.failedZeroForcingNumber) ≤ (G □ H).failedZeroForcingNumber :=
  max_le (mul_failedZeroForcingNumber_le_boxProd_left G H)
    (mul_failedZeroForcingNumber_le_boxProd_right G H)

end BoxProd

end SimpleGraph
