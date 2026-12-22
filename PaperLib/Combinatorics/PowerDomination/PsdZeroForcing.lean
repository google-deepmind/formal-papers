module

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.FailedZeroForcing.Basic

/-!
# Positive Semidefinite Zero Forcing

Foundations for the positive semidefinite (PSD) zero forcing process on simple graphs: the
componentwise PSD color-change rule, synchronous step operator and PSD forcing closure,
monotonicity and finite stabilization, comparison with standard zero forcing (with strict
separation on the claw $K_{1,3}$), disjoint-union and connected-component decompositions,
minimal and minimum PSD zero forcing sets, the PSD zero forcing numbers $Z_+(G)$ and
$\overline{Z_+}(G)$, and the Ekstrand et al. theorem that every vertex of a finite graph belongs to
at least one minimum PSD zero forcing set.

## Main declarations

- **PSD color-change rule, step, closure, and forcing sets**: `SimpleGraph.PsdZeroForces`,
  `SimpleGraph.psdZeroForces_iff`, `SimpleGraph.ZeroForces.psdZeroForces`,
  `SimpleGraph.Iso.psdZeroForces_iff`, `SimpleGraph.psdZeroForcingStep`,
  `SimpleGraph.psdZeroForcingStep_mono`, `SimpleGraph.zeroForcingStep_subset_psdZeroForcingStep`,
  `SimpleGraph.psdZeroForcingClosure`, `SimpleGraph.psdZeroForcingClosure_mono`,
  `SimpleGraph.zeroForcingClosure_subset_psdZeroForcingClosure`,
  `SimpleGraph.psdZeroForcingStep_iterate_natCard_eq_psdZeroForcingClosure`,
  `SimpleGraph.psdZeroForcingStep_psdZeroForcingClosure`, `SimpleGraph.psdZeroForcingClosure_idem`,
  `SimpleGraph.IsPsdZeroForcingSet`, `SimpleGraph.IsZeroForcingSet.isPsdZeroForcingSet`,
  `SimpleGraph.isPsdZeroForcingSet_compl_singleton_of_not_isIsolated`,
  `SimpleGraph.isPsdZeroForcingSet_insert_iff_of_psdZeroForces`,
  `SimpleGraph.isPsdZeroForcingSet_starGraph_center`,
  `SimpleGraph.not_isZeroForcingSet_starGraph_three_center`.
- **Disjoint unions and connected components**:
  `SimpleGraph.preimage_sigmaMk_psdZeroForcingStep`,
  `SimpleGraph.preimage_sigmaMk_psdZeroForcingClosure`,
  `SimpleGraph.isPsdZeroForcingSet_sigmaGraph_iff`,
  `SimpleGraph.isPsdZeroForcingSet_connectedComponents_iff`,
  `SimpleGraph.isPsdZeroForcingSet_sum_iff`.
- **Minimal and minimum PSD zero forcing sets and parameters**:
  `SimpleGraph.IsMinimalPsdZeroForcingSet`, `SimpleGraph.IsMinimumPsdZeroForcingSet`,
  `SimpleGraph.psdZeroForcingNumber`, `SimpleGraph.upperPsdZeroForcingNumber`,
  `SimpleGraph.exists_isPsdZeroForcingSet_ncard_eq`,
  `SimpleGraph.exists_isMinimumPsdZeroForcingSet`,
  `SimpleGraph.IsMinimumPsdZeroForcingSet.isMinimalPsdZeroForcingSet`,
  `SimpleGraph.IsPsdZeroForcingSet.exists_subset_isMinimalPsdZeroForcingSet`,
  `SimpleGraph.psdZeroForcingNumber_le_zeroForcingNumber`,
  `SimpleGraph.psdZeroForcingNumber_le_upperPsdZeroForcingNumber`,
  `SimpleGraph.one_le_psdZeroForcingNumber`, `SimpleGraph.Iso.psdZeroForcingNumber_eq`,
  `SimpleGraph.psdZeroForcingNumber_sum`.
- **Vertex inclusion in minimum PSD zero forcing sets (Ekstrand et al. 2013)**:
  `SimpleGraph.exists_isMinimumPsdZeroForcingSet_mem`,
  `SimpleGraph.exists_isMinimalPsdZeroForcingSet_mem`.

## References

* Novi H. Bong, Joshua Carlson, Bryan Curtis, Ruth Haas, Leslie Hogben, *Isomorphisms and
  properties of TAR reconfiguration graphs for zero forcing and other $X$-set parameters*,
  arXiv:2205.09668 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. PSD Color-Change Rule, Step, Closure, and PSD Zero Forcing Sets -/

section PsdZeroForcing

variable {V W : Type*}

/-- Vertex `u` **PSD-forces** `w` in `G` with respect to the currently colored set `B` if `u ∈ B`,
`w ∉ B`, `u` is adjacent to `w`, and `w` is the unique neighbor of `u` in the connected component
of `w` inside the uncolored induced subgraph `G.induce Bᶜ`. -/
def PsdZeroForces (G : SimpleGraph V) (B : Set V) (u w : V) : Prop :=
  u ∈ B ∧ ∃ hw : w ∉ B, G.Adj u w ∧
    ∀ (z : V) (hz : z ∉ B), (G.induce Bᶜ).Reachable ⟨w, hw⟩ ⟨z, hz⟩ → G.Adj u z → z = w

lemma psdZeroForces_def (G : SimpleGraph V) (B : Set V) (u w : V) :
    G.PsdZeroForces B u w =
      (u ∈ B ∧ ∃ hw : w ∉ B, G.Adj u w ∧
        ∀ (z : V) (hz : z ∉ B), (G.induce Bᶜ).Reachable ⟨w, hw⟩ ⟨z, hz⟩ → G.Adj u z → z = w) :=
  rfl

@[simp, grind =]
lemma psdZeroForces_iff (G : SimpleGraph V) (B : Set V) (u w : V) :
    G.PsdZeroForces B u w ↔
      u ∈ B ∧ ∃ hw : w ∉ B, G.Adj u w ∧
        ∀ (z : V) (hz : z ∉ B), (G.induce Bᶜ).Reachable ⟨w, hw⟩ ⟨z, hz⟩ → G.Adj u z → z = w :=
  Iff.rfl

/-- Every standard zero force is also a PSD zero force. -/
theorem ZeroForces.psdZeroForces {G : SimpleGraph V} {B : Set V} {u w : V}
    (hf : G.ZeroForces B u w) : G.PsdZeroForces B u w := by
  obtain ⟨hu, hw, hadj, huniq⟩ := (G.zeroForces_iff B u w).mp hf
  exact ⟨hu, hw, hadj, fun z hz _ huz ↦ huniq z huz hz⟩

private def induceMonoHom (G : SimpleGraph V) {S T : Set V} (hST : S ⊆ T) :
    G.induce S →g G.induce T where
  toFun x := ⟨x.val, hST x.property⟩
  map_rel' h := h

private def Iso.induceComplIso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) : G.induce Bᶜ ≃g H.induce (e '' B)ᶜ where
  toFun x := ⟨e x.val, fun h ↦ x.property (e.injective.mem_set_image.mp h)⟩
  invFun y := ⟨e.symm y.val, fun h ↦ y.property ⟨e.symm y.val, h, e.apply_symm_apply y.val⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_adj_iff

lemma Iso.psdZeroForces_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (B : Set V) (u w : V) :
    H.PsdZeroForces (e '' B) (e u) (e w) ↔ G.PsdZeroForces B u w := by
  refine ⟨fun ⟨hu', hw', hadj', huniq'⟩ ↦ ?_, fun ⟨hu, hw, hadj, huniq⟩ ↦ ?_⟩
  · refine ⟨e.injective.mem_set_image.mp hu',
      fun h ↦ hw' (Set.mem_image_of_mem e h), e.map_adj_iff.mp hadj',
      fun z hz ⟨p⟩ huz ↦ e.injective ?_⟩
    exact huniq' (e z) (fun h ↦ hz (e.injective.mem_set_image.mp h))
      ⟨p.map (Iso.induceComplIso e B).toHom⟩ (e.map_adj_iff.mpr huz)
  · have hw' : e w ∉ e '' B := fun h ↦ hw (e.injective.mem_set_image.mp h)
    refine ⟨Set.mem_image_of_mem e hu, hw', e.map_adj_iff.mpr hadj,
      fun z' hz' ⟨p'⟩ huz' ↦ ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective z'
    have hz : z ∉ B := fun h ↦ hz' (Set.mem_image_of_mem e h)
    have hr : (G.induce Bᶜ).Reachable ⟨w, hw⟩ ⟨z, hz⟩ := by
      have hp := p'.map (Iso.induceComplIso e B).symm.toHom
      have heqw : (Iso.induceComplIso e B).symm ⟨e w, hw'⟩ = ⟨w, hw⟩ :=
        Subtype.ext (e.symm_apply_apply w)
      have heqz : (Iso.induceComplIso e B).symm ⟨e z, hz'⟩ = ⟨z, hz⟩ :=
        Subtype.ext (e.symm_apply_apply z)
      exact ⟨heqw ▸ heqz ▸ hp⟩
    exact congrArg e (huniq z hz hr (e.map_adj_iff.mp huz'))

/-- One synchronous round of the PSD zero forcing color-change rule from `B` in `G`. -/
def psdZeroForcingStep (G : SimpleGraph V) (B : Set V) : Set V :=
  B ∪ {w : V | ∃ u, G.PsdZeroForces B u w}

lemma psdZeroForcingStep_def (G : SimpleGraph V) (B : Set V) :
    G.psdZeroForcingStep B = B ∪ {w : V | ∃ u, G.PsdZeroForces B u w} := rfl

@[simp, grind =]
lemma mem_psdZeroForcingStep (G : SimpleGraph V) (B : Set V) (w : V) :
    w ∈ G.psdZeroForcingStep B ↔ w ∈ B ∨ ∃ u, G.PsdZeroForces B u w := Iff.rfl

@[simp]
lemma psdZeroForcingStep_empty (G : SimpleGraph V) : G.psdZeroForcingStep ∅ = ∅ := by
  ext w; simp

lemma subset_psdZeroForcingStep (G : SimpleGraph V) (B : Set V) : B ⊆ G.psdZeroForcingStep B :=
  fun _ hw ↦ Or.inl hw

/-- Monotonicity of the synchronous PSD zero forcing step operator. -/
theorem psdZeroForcingStep_mono {G : SimpleGraph V} {B C : Set V} (hBC : B ⊆ C) :
    G.psdZeroForcingStep B ⊆ G.psdZeroForcingStep C := by
  rintro w (hwB | ⟨u, huB, hwB, hadj, huniq⟩)
  · exact Or.inl (hBC hwB)
  · by_cases hwC : w ∈ C
    · exact Or.inl hwC
    · refine Or.inr ⟨u, hBC huB, hwC, hadj, fun z hzC ⟨p⟩ huz ↦ ?_⟩
      exact huniq z (fun hB ↦ hzC (hBC hB))
        ⟨p.map (G.induceMonoHom (Set.compl_subset_compl.mpr hBC))⟩ huz

/-- Every vertex colored in one synchronous standard zero forcing step is colored in one
synchronous PSD zero forcing step. -/
theorem zeroForcingStep_subset_psdZeroForcingStep (G : SimpleGraph V) (B : Set V) :
    G.zeroForcingStep B ⊆ G.psdZeroForcingStep B := fun w hw ↦
  ((G.mem_zeroForcingStep B w).mp hw).imp_right fun ⟨u, hu⟩ ↦ ⟨u, hu.psdZeroForces⟩

lemma Iso.image_psdZeroForcingStep {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) :
    e '' G.psdZeroForcingStep B = H.psdZeroForcingStep (e '' B) := by
  ext w; obtain ⟨v, rfl⟩ := e.surjective w
  simp only [e.injective.mem_set_image, mem_psdZeroForcingStep]
  refine or_congr_right ⟨fun ⟨u, hu⟩ ↦ ⟨e u, (e.psdZeroForces_iff B u v).mpr hu⟩,
    fun ⟨u', hu'⟩ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective u'; exact ⟨u, (e.psdZeroForces_iff B u v).mp hu'⟩

/-- The **PSD zero forcing closure** of `B` in `G`: the union of all finite iterates of
`SimpleGraph.psdZeroForcingStep`. -/
def psdZeroForcingClosure (G : SimpleGraph V) (B : Set V) : Set V :=
  ⋃ n : ℕ, (G.psdZeroForcingStep)^[n] B

lemma psdZeroForcingClosure_def (G : SimpleGraph V) (B : Set V) :
    G.psdZeroForcingClosure B = ⋃ n : ℕ, (G.psdZeroForcingStep)^[n] B := rfl

@[simp, grind =]
lemma mem_psdZeroForcingClosure (G : SimpleGraph V) (B : Set V) (w : V) :
    w ∈ G.psdZeroForcingClosure B ↔ ∃ n : ℕ, w ∈ (G.psdZeroForcingStep)^[n] B := Set.mem_iUnion

lemma subset_psdZeroForcingClosure (G : SimpleGraph V) (B : Set V) :
    B ⊆ G.psdZeroForcingClosure B :=
  Set.subset_iUnion (fun n ↦ (G.psdZeroForcingStep)^[n] B) 0

/-- Monotonicity of the PSD zero forcing closure operator. -/
theorem psdZeroForcingClosure_mono {G : SimpleGraph V} {B C : Set V} (hBC : B ⊆ C) :
    G.psdZeroForcingClosure B ⊆ G.psdZeroForcingClosure C :=
  Set.iUnion_mono fun n ↦ Nat.rec hBC (fun _ ih ↦ by
    simp only [Function.iterate_succ_apply']; exact psdZeroForcingStep_mono ih) n

lemma psdZeroForcingStep_subset_psdZeroForcingClosure (G : SimpleGraph V) (B : Set V) :
    G.psdZeroForcingStep B ⊆ G.psdZeroForcingClosure B :=
  Set.subset_iUnion (fun n ↦ (G.psdZeroForcingStep)^[n] B) 1

@[simp]
lemma psdZeroForcingClosure_univ (G : SimpleGraph V) :
    G.psdZeroForcingClosure Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (G.subset_psdZeroForcingClosure Set.univ)

@[simp]
lemma psdZeroForcingClosure_empty (G : SimpleGraph V) : G.psdZeroForcingClosure ∅ = ∅ :=
  Set.iUnion_eq_empty.mpr fun n ↦ Nat.rec rfl (fun _ ih ↦ by
    rw [Function.iterate_succ_apply', ih, psdZeroForcingStep_empty]) n

/-- The standard zero forcing closure is always contained in the PSD zero forcing closure. -/
theorem zeroForcingClosure_subset_psdZeroForcingClosure (G : SimpleGraph V) (B : Set V) :
    G.zeroForcingClosure B ⊆ G.psdZeroForcingClosure B := by
  have hiter : ∀ n, (G.zeroForcingStep)^[n] B ⊆ (G.psdZeroForcingStep)^[n] B := by
    intro n; induction n with
    | zero => exact Set.Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (G.zeroForcingStep_subset_psdZeroForcingStep _).trans (psdZeroForcingStep_mono ih)
  intro w hw
  obtain ⟨n, hn⟩ := (G.mem_zeroForcingClosure B w).mp hw
  exact (G.mem_psdZeroForcingClosure B w).mpr ⟨n, hiter n hn⟩

/-- On a finite graph, the PSD zero forcing process stabilizes in at most `Nat.card V` rounds. -/
theorem psdZeroForcingStep_iterate_natCard_eq_psdZeroForcingClosure [Finite V]
    (G : SimpleGraph V) (B : Set V) :
    (G.psdZeroForcingStep)^[Nat.card V] B = G.psdZeroForcingClosure B := by
  have hmono : ∀ {m n}, m ≤ n → (G.psdZeroForcingStep)^[m] B ⊆ (G.psdZeroForcingStep)^[n] B := by
    intro m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact ih.trans (G.subset_psdZeroForcingStep _)
  refine Set.Subset.antisymm
    (Set.subset_iUnion (fun n ↦ (G.psdZeroForcingStep)^[n] B) (Nat.card V)) ?_
  by_cases hstab : ∃ k < Nat.card V,
      (G.psdZeroForcingStep)^[k + 1] B = (G.psdZeroForcingStep)^[k] B
  · obtain ⟨k, hklt, hk⟩ := hstab
    have hconst : ∀ {m}, k ≤ m →
        (G.psdZeroForcingStep)^[m] B = (G.psdZeroForcingStep)^[k] B := by
      intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa [Function.iterate_succ_apply'] using hk
    rw [hconst hklt.le]
    exact Set.iUnion_subset fun n ↦ (le_total n k).elim hmono fun hkn ↦ (hconst hkn).subset
  · push Not at hstab
    have hgrow : ∀ k ≤ Nat.card V, k ≤ ((G.psdZeroForcingStep)^[k] B).ncard := by
      intro k hk; induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hsub : (G.psdZeroForcingStep)^[k] B ⊆ (G.psdZeroForcingStep)^[k + 1] B :=
          (Function.iterate_succ_apply' _ k B).symm ▸ G.subset_psdZeroForcingStep _
        have hlt := Set.ncard_lt_ncard (hsub.ssubset_of_ne (Ne.symm (hstab k hk))) (Set.toFinite _)
        exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hk)).trans_lt hlt)
    rw [Set.eq_of_subset_of_ncard_le (s := (G.psdZeroForcingStep)^[Nat.card V] B)
      (Set.subset_univ _) ((Set.ncard_univ V).symm ▸ hgrow (Nat.card V) le_rfl) (Set.toFinite _)]
    exact Set.subset_univ _

/-- The PSD zero forcing closure of `B` in a finite graph is a fixed point of
`psdZeroForcingStep`. -/
theorem psdZeroForcingStep_psdZeroForcingClosure [Finite V] (G : SimpleGraph V) (B : Set V) :
    G.psdZeroForcingStep (G.psdZeroForcingClosure B) = G.psdZeroForcingClosure B := by
  refine Set.Subset.antisymm ?_ (G.subset_psdZeroForcingStep _)
  conv_lhs => rw [← G.psdZeroForcingStep_iterate_natCard_eq_psdZeroForcingClosure B,
    ← Function.iterate_succ_apply' G.psdZeroForcingStep (Nat.card V) B]
  exact Set.subset_iUnion (fun n ↦ (G.psdZeroForcingStep)^[n] B) (Nat.card V + 1)

/-- The PSD zero forcing closure operator is idempotent on finite graphs. -/
theorem psdZeroForcingClosure_idem [Finite V] (G : SimpleGraph V) (B : Set V) :
    G.psdZeroForcingClosure (G.psdZeroForcingClosure B) = G.psdZeroForcingClosure B := by
  have hiter :
      ∀ n, (G.psdZeroForcingStep)^[n] (G.psdZeroForcingClosure B) = G.psdZeroForcingClosure B := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, G.psdZeroForcingStep_psdZeroForcingClosure B]
  ext w; simp [mem_psdZeroForcingClosure, hiter]

lemma Iso.image_psdZeroForcingClosure {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) :
    e '' G.psdZeroForcingClosure B = H.psdZeroForcingClosure (e '' B) := by
  have hiter :
      ∀ n, e '' ((G.psdZeroForcingStep)^[n] B) = (H.psdZeroForcingStep)^[n] (e '' B) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        e.image_psdZeroForcingStep, ih]
  simp [psdZeroForcingClosure_def, Set.image_iUnion, hiter]

/-- A vertex set `B` is a **PSD zero forcing set** of `G` if its PSD zero forcing closure equals
`Set.univ`. -/
def IsPsdZeroForcingSet (G : SimpleGraph V) (B : Set V) : Prop :=
  G.psdZeroForcingClosure B = Set.univ

lemma isPsdZeroForcingSet_def (G : SimpleGraph V) (B : Set V) :
    G.IsPsdZeroForcingSet B = (G.psdZeroForcingClosure B = Set.univ) := rfl

@[simp, grind =]
lemma isPsdZeroForcingSet_iff (G : SimpleGraph V) (B : Set V) :
    G.IsPsdZeroForcingSet B ↔ G.psdZeroForcingClosure B = Set.univ := Iff.rfl

lemma isPsdZeroForcingSet_univ (G : SimpleGraph V) : G.IsPsdZeroForcingSet Set.univ := by simp

lemma IsPsdZeroForcingSet.mono {G : SimpleGraph V} {B C : Set V}
    (hB : G.IsPsdZeroForcingSet B) (hBC : B ⊆ C) : G.IsPsdZeroForcingSet C :=
  Set.eq_univ_of_univ_subset (hB ▸ psdZeroForcingClosure_mono hBC)

lemma isPsdZeroForcingSet_empty_iff (G : SimpleGraph V) :
    G.IsPsdZeroForcingSet ∅ ↔ IsEmpty V := by
  rw [isPsdZeroForcingSet_iff, psdZeroForcingClosure_empty, eq_comm, Set.univ_eq_empty_iff]

/-- Every standard zero forcing set is a PSD zero forcing set. -/
theorem IsZeroForcingSet.isPsdZeroForcingSet {G : SimpleGraph V} {B : Set V}
    (hB : G.IsZeroForcingSet B) : G.IsPsdZeroForcingSet B :=
  Set.eq_univ_of_univ_subset
    (((G.isZeroForcingSet_iff B).mp hB) ▸ G.zeroForcingClosure_subset_psdZeroForcingClosure B)

/-- If `v` is not an isolated vertex of `G`, then `{v}ᶜ` is a PSD zero forcing set of `G`. -/
theorem isPsdZeroForcingSet_compl_singleton_of_not_isIsolated {G : SimpleGraph V} {v : V}
    (hv : ¬ G.IsIsolated v) : G.IsPsdZeroForcingSet ({v}ᶜ : Set V) := by
  have hzf : G.IsZeroForcingSet ({v}ᶜ : Set V) := by
    by_contra hnot
    exact hv ((G.isFailedZeroForcingSet_compl_singleton_iff_isIsolated v).mp
      ((G.isFailedZeroForcingSet_iff _).mpr hnot))
  exact hzf.isPsdZeroForcingSet

lemma Iso.isPsdZeroForcingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) :
    H.IsPsdZeroForcingSet (e '' B) ↔ G.IsPsdZeroForcingSet B := by
  rw [isPsdZeroForcingSet_iff, isPsdZeroForcingSet_iff, ← e.image_psdZeroForcingClosure B]
  refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun v ↦
    e.injective.mem_set_image.mp (h ▸ Set.mem_univ (e v)),
    fun h ↦ by rw [h, Set.image_univ, e.surjective.range_eq]⟩

/-- Inserting a vertex `w` that is PSD-forced from `B` does not change whether `B` is a PSD zero
forcing set. -/
theorem isPsdZeroForcingSet_insert_iff_of_psdZeroForces {G : SimpleGraph V} {B : Set V} {u w : V}
    (hf : G.PsdZeroForces B u w) :
    G.IsPsdZeroForcingSet (insert w B) ↔ G.IsPsdZeroForcingSet B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono (Set.subset_insert w B)⟩
  have hsub : insert w B ⊆ G.psdZeroForcingStep B :=
    Set.insert_subset ((G.mem_psdZeroForcingStep B w).mpr (Or.inr ⟨u, hf⟩))
      (G.subset_psdZeroForcingStep B)
  have hiter : ∀ n, (G.psdZeroForcingStep)^[n] (insert w B) ⊆
      (G.psdZeroForcingStep)^[n + 1] B := by
    intro n; induction n with
    | zero => exact hsub
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact psdZeroForcingStep_mono ih
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  obtain ⟨n, hn⟩ := (G.mem_psdZeroForcingClosure (insert w B) v).mp (h ▸ Set.mem_univ v)
  exact (G.mem_psdZeroForcingClosure B v).mpr ⟨n + 1, hiter n hn⟩

/-- In any star graph `starGraph r`, the singleton `{r}` containing the center is a PSD zero
forcing set (all leaves lie in singleton components of `(starGraph r).induce {r}ᶜ`). -/
theorem isPsdZeroForcingSet_starGraph_center (r : V) :
    (starGraph r).IsPsdZeroForcingSet ({r} : Set V) := by
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  rcases eq_or_ne v r with rfl | hvr
  · exact (starGraph v).subset_psdZeroForcingClosure {v} (Set.mem_singleton v)
  · have hvr' : v ∉ ({r} : Set V) := hvr
    have hf : (starGraph r).PsdZeroForces ({r} : Set V) r v := by
      refine ⟨Set.mem_singleton r, hvr', starGraph_center_adj hvr.symm, fun z hz ⟨p⟩ _ ↦ ?_⟩
      cases p with
      | nil => rfl
      | @cons _ b _ hadj _ =>
        rcases (starGraph_adj.mp hadj).2 with h1 | h2
        · exact absurd h1 hvr
        · exact absurd h2 b.property
    exact (starGraph r).psdZeroForcingStep_subset_psdZeroForcingClosure {r}
      (((starGraph r).mem_psdZeroForcingStep {r} v).mpr (Or.inr ⟨r, hf⟩))

/-- On the claw $K_{1,3}$ (`starGraph (none : Option (Fin 3))`), the center singleton `{none}` is
not a standard zero forcing set, strictly separating PSD zero forcing from standard zero forcing. -/
theorem not_isZeroForcingSet_starGraph_three_center :
    ¬ (starGraph (none : Option (Fin 3))).IsZeroForcingSet ({none} : Set (Option (Fin 3))) := by
  intro h
  have hle := (starGraph (none : Option (Fin 3))).zeroForcingNumber_le_of_isZeroForcingSet h
  rw [zeroForcingNumber_starGraph (none : Option (Fin 3)) (by simp), Set.ncard_singleton] at hle
  simp at hle

end PsdZeroForcing

/-! ### 2. Disjoint Unions and Connected Components -/

section DisjointUnions

private lemma sigmaGraph_induce_reachable_mk {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) {x y : (Sᶜ : Set (Σ i, W i))}
    (hr : ((sigmaGraph G).induce Sᶜ).Reachable x y) :
    ∃ h : x.val.1 = y.val.1,
      ((G x.val.1).induce (Sigma.mk x.val.1 ⁻¹' S)ᶜ).Reachable ⟨x.val.2, x.property⟩
        ⟨h ▸ y.val.2, by
          rcases x with ⟨⟨i, u⟩, hx⟩; rcases y with ⟨⟨j, v⟩, hy⟩
          dsimp at h ⊢; subst h; exact hy⟩ := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ⟨rfl, Reachable.rfl⟩
  | @cons a b c hadj _ ih =>
    rcases a with ⟨⟨i, u⟩, ha⟩; rcases b with ⟨⟨j, v⟩, hb⟩; rcases c with ⟨⟨k, z⟩, hc⟩
    obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk G u v).mp hadj
    dsimp only at ih ⊢
    obtain ⟨rfl, hreach⟩ := ih
    have hadj_ind : ((G i).induce (Sigma.mk i ⁻¹' S)ᶜ).Adj ⟨u, ha⟩ ⟨v, hb⟩ := hadj'
    exact ⟨rfl, hadj_ind.reachable.trans hreach⟩

/-- Synchronously applying `psdZeroForcingStep` on `sigmaGraph G` commutes with taking fibers
`Sigma.mk i ⁻¹' ·`. -/
theorem preimage_sigmaMk_psdZeroForcingStep {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) (i : ι) :
    Sigma.mk i ⁻¹' (sigmaGraph G).psdZeroForcingStep S =
      (G i).psdZeroForcingStep (Sigma.mk i ⁻¹' S) := by
  ext w
  simp only [Set.mem_preimage, mem_psdZeroForcingStep]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨⟨j, u⟩, huS, hwS, hadj, huniq⟩
    obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk G u w).mp hadj
    refine ⟨u, huS, hwS, hadj', fun z hz ⟨p⟩ huz ↦ ?_⟩
    let liftHom : (G j).induce (Sigma.mk j ⁻¹' S)ᶜ →g (sigmaGraph G).induce Sᶜ :=
      { toFun := fun a ↦ ⟨⟨j, a.val⟩, a.property⟩
        map_rel' := fun h ↦ (sigmaGraph_adj_mk_mk G _ _).mpr h }
    have heq := huniq ⟨j, z⟩ hz ⟨p.map liftHom⟩ ((sigmaGraph_adj_mk_mk G u z).mpr huz)
    exact sigma_mk_injective heq
  · rintro ⟨u, huS, hwS, hadj, huniq⟩
    refine ⟨⟨i, u⟩, huS, hwS, (sigmaGraph_adj_mk_mk G u w).mpr hadj,
      fun ⟨j, z⟩ hz hr huz ↦ ?_⟩
    obtain ⟨heq, hreach⟩ := sigmaGraph_induce_reachable_mk G S hr
    dsimp only at heq hreach
    subst heq
    exact congrArg (Sigma.mk i) (huniq z hz hreach ((sigmaGraph_adj_mk_mk G u z).mp huz))

/-- Taking the PSD zero forcing closure on `sigmaGraph G` commutes with taking fibers
`Sigma.mk i ⁻¹' ·`. -/
theorem preimage_sigmaMk_psdZeroForcingClosure {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) (i : ι) :
    Sigma.mk i ⁻¹' (sigmaGraph G).psdZeroForcingClosure S =
      (G i).psdZeroForcingClosure (Sigma.mk i ⁻¹' S) := by
  have hiter : ∀ n, Sigma.mk i ⁻¹' (((sigmaGraph G).psdZeroForcingStep)^[n] S) =
      ((G i).psdZeroForcingStep)^[n] (Sigma.mk i ⁻¹' S) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        preimage_sigmaMk_psdZeroForcingStep, ih]
  simp [psdZeroForcingClosure_def, Set.preimage_iUnion, hiter]

/-- A vertex set `S` is a PSD zero forcing set of `sigmaGraph G` if and only if for every index `i`,
the fiber `Sigma.mk i ⁻¹' S` is a PSD zero forcing set of `G i`. -/
@[simp high]
theorem isPsdZeroForcingSet_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) :
    (sigmaGraph G).IsPsdZeroForcingSet S ↔
      ∀ i, (G i).IsPsdZeroForcingSet (Sigma.mk i ⁻¹' S) := by
  simp only [isPsdZeroForcingSet_iff, ← preimage_sigmaMk_psdZeroForcingClosure,
    Set.eq_univ_iff_forall, Set.mem_preimage]
  exact ⟨fun h i u ↦ h ⟨i, u⟩, fun h ⟨i, u⟩ ↦ h i u⟩

/-- A vertex set `S` is a PSD zero forcing set of `G` if and only if its restriction to every
connected component `c` is a PSD zero forcing set of `c.toSimpleGraph`. -/
theorem isPsdZeroForcingSet_connectedComponents_iff {V : Type*}
    (G : SimpleGraph V) (S : Set V) :
    G.IsPsdZeroForcingSet S ↔
      ∀ c : G.ConnectedComponent,
        c.toSimpleGraph.IsPsdZeroForcingSet ((Subtype.val : c → V) ⁻¹' S) := by
  let e := G.connectedComponentSigmaIso
  rw [← e.isPsdZeroForcingSet_image_iff S, isPsdZeroForcingSet_sigmaGraph_iff]
  refine forall_congr' fun c ↦ ?_
  have hpre : Sigma.mk c ⁻¹' (e '' S) = (Subtype.val : c → V) ⁻¹' S := by
    ext x; simp only [Set.mem_preimage, Set.mem_image]
    refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun hx ↦ ⟨x.val, hx, ?_⟩⟩
    · have hu' := congrArg e.symm heq
      rw [e.symm_apply_apply, connectedComponentSigmaIso_symm_apply] at hu'
      exact hu' ▸ hu
    · exact e.symm.injective (by simp [e])
  rw [hpre]

private def uliftComapIso.{u, v} {V : Type u} (G : SimpleGraph V) :
    G ≃g G.comap (ULift.down : ULift.{v} V → V) where
  toEquiv := Equiv.ulift.symm
  map_rel_iff' := Iff.rfl

private def sumSigmaBoolIso.{u, v} {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H) ≃g sigmaGraph (W := fun b : Bool ↦ cond b (ULift.{u} W) (ULift.{v} V))
      (fun b ↦ match b with
        | false => G.comap (ULift.down : ULift.{v} V → V)
        | true => H.comap (ULift.down : ULift.{u} W → W)) where
  toFun | .inl x => ⟨false, ULift.up x⟩ | .inr y => ⟨true, ULift.up y⟩
  invFun | ⟨false, x⟩ => .inl x.down | ⟨true, y⟩ => .inr y.down
  left_inv | .inl _ => rfl | .inr _ => rfl
  right_inv | ⟨false, _⟩ => rfl | ⟨true, _⟩ => rfl
  map_rel_iff' := by
    rintro (x₁ | y₁) (x₂ | y₂)
    · simp [sigmaGraph_adj_mk_mk]
    · exact ⟨fun ⟨h, _⟩ ↦ Bool.noConfusion h, fun h ↦ by simp at h⟩
    · exact ⟨fun ⟨h, _⟩ ↦ Bool.noConfusion h, fun h ↦ by simp at h⟩
    · simp [sigmaGraph_adj_mk_mk]

/-- A vertex set `S` is a PSD zero forcing set of `G ⊕g H` if and only if its left and right
preimages are PSD zero forcing sets of `G` and `H`. -/
@[simp high]
theorem isPsdZeroForcingSet_sum_iff {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    (G ⊕g H).IsPsdZeroForcingSet S ↔
      G.IsPsdZeroForcingSet (Sum.inl ⁻¹' S) ∧ H.IsPsdZeroForcingSet (Sum.inr ⁻¹' S) := by
  let e := sumSigmaBoolIso G H
  rw [← e.isPsdZeroForcingSet_image_iff S, isPsdZeroForcingSet_sigmaGraph_iff, Bool.forall_bool]
  have hfalse : Sigma.mk false ⁻¹' (e '' S) = uliftComapIso G '' (Sum.inl ⁻¹' S) := by
    ext ⟨x⟩; simp only [Set.mem_preimage, Set.mem_image]
    refine ⟨fun ⟨z, hz, heq⟩ ↦ ?_, fun ⟨u, hu, heq⟩ ↦ by cases heq; exact ⟨.inl x, hu, rfl⟩⟩
    rcases z with u | v <;> cases heq
    exact ⟨x, hz, rfl⟩
  have htrue : Sigma.mk true ⁻¹' (e '' S) = uliftComapIso H '' (Sum.inr ⁻¹' S) := by
    ext ⟨y⟩; simp only [Set.mem_preimage, Set.mem_image]
    refine ⟨fun ⟨z, hz, heq⟩ ↦ ?_, fun ⟨v, hv, heq⟩ ↦ by cases heq; exact ⟨.inr y, hv, rfl⟩⟩
    rcases z with u | v <;> cases heq
    exact ⟨y, hz, rfl⟩
  rw [hfalse, htrue, (uliftComapIso G).isPsdZeroForcingSet_image_iff,
    (uliftComapIso H).isPsdZeroForcingSet_image_iff]

end DisjointUnions

/-! ### 3. Minimal and Minimum PSD Zero Forcing Sets, $Z_+(G)$, and $\overline{Z_+}(G)$ -/

section Parameters

variable {V W : Type*}

/-- A vertex subset `S` of `G` is a **minimal PSD zero forcing set** if `S` is a PSD zero forcing
set and no proper subset `T ⊂ S` is a PSD zero forcing set. -/
def IsMinimalPsdZeroForcingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsPsdZeroForcingSet S ∧ ∀ T, T ⊂ S → ¬ G.IsPsdZeroForcingSet T

lemma isMinimalPsdZeroForcingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsMinimalPsdZeroForcingSet S =
      (G.IsPsdZeroForcingSet S ∧ ∀ T, T ⊂ S → ¬ G.IsPsdZeroForcingSet T) := rfl

@[grind =]
lemma isMinimalPsdZeroForcingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsMinimalPsdZeroForcingSet S ↔
      G.IsPsdZeroForcingSet S ∧ ∀ T, T ⊂ S → ¬ G.IsPsdZeroForcingSet T := Iff.rfl

/-- A set `S` is a minimal PSD zero forcing set if and only if `S` is a PSD zero forcing set and
deleting any single vertex `v ∈ S` yields a non-forcing set. -/
theorem isMinimalPsdZeroForcingSet_iff_sdiff_singleton (G : SimpleGraph V) (S : Set V) :
    G.IsMinimalPsdZeroForcingSet S ↔
      G.IsPsdZeroForcingSet S ∧ ∀ v ∈ S, ¬ G.IsPsdZeroForcingSet (S \ {v}) := by
  refine ⟨fun ⟨hS, hmin⟩ ↦ ⟨hS, fun v hv ↦ hmin (S \ {v})
      ⟨Set.sdiff_subset, fun h ↦ (h hv).2 (Set.mem_singleton v)⟩⟩,
    fun ⟨hS, hsdiff⟩ ↦ ⟨hS, fun T hTS hT ↦ ?_⟩⟩
  obtain ⟨v, hvS, hvT⟩ := Set.exists_of_ssubset hTS
  exact hsdiff v hvS (hT.mono fun x hx ↦ ⟨hTS.subset hx, fun hxv ↦ hvT (hxv ▸ hx)⟩)

lemma Iso.isMinimalPsdZeroForcingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsMinimalPsdZeroForcingSet (e '' S) ↔ G.IsMinimalPsdZeroForcingSet S := by
  simp only [isMinimalPsdZeroForcingSet_iff_sdiff_singleton, e.isPsdZeroForcingSet_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hnot := h (e v) (Set.mem_image_of_mem e hv)
    rw [← Set.image_singleton, ← Set.image_sdiff e.injective] at hnot
    exact fun hzf ↦ hnot ((e.isPsdZeroForcingSet_image_iff _).mpr hzf)
  · obtain ⟨v, hv, rfl⟩ := hw
    rw [← Set.image_singleton, ← Set.image_sdiff e.injective]
    exact fun hzf ↦ h v hv ((e.isPsdZeroForcingSet_image_iff _).mp hzf)

/-- The **PSD zero forcing number** $Z_+(G)$ of a graph `G`: the minimum cardinality of a PSD zero
forcing set in `G` (meaningful for `[Finite V]`, where `Set.ncard` agrees with finite
cardinality). -/
noncomputable def psdZeroForcingNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ B : Set V, G.IsPsdZeroForcingSet B ∧ B.ncard = k}

lemma psdZeroForcingNumber_def (G : SimpleGraph V) :
    G.psdZeroForcingNumber =
      sInf {k : ℕ | ∃ B : Set V, G.IsPsdZeroForcingSet B ∧ B.ncard = k} := rfl

/-- Every graph admits a PSD zero forcing set attaining `SimpleGraph.psdZeroForcingNumber`. -/
theorem exists_isPsdZeroForcingSet_ncard_eq (G : SimpleGraph V) :
    ∃ B : Set V, G.IsPsdZeroForcingSet B ∧ B.ncard = G.psdZeroForcingNumber :=
  Nat.sInf_mem (s := {k : ℕ | ∃ B : Set V, G.IsPsdZeroForcingSet B ∧ B.ncard = k})
    ⟨Nat.card V, Set.univ, G.isPsdZeroForcingSet_univ, Set.ncard_univ V⟩

lemma psdZeroForcingNumber_le_of_isPsdZeroForcingSet {G : SimpleGraph V} {B : Set V}
    (hB : G.IsPsdZeroForcingSet B) : G.psdZeroForcingNumber ≤ B.ncard :=
  Nat.sInf_le ⟨B, hB, rfl⟩

lemma le_psdZeroForcingNumber_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.psdZeroForcingNumber ↔ ∀ B : Set V, G.IsPsdZeroForcingSet B → k ≤ B.ncard := by
  refine ⟨fun hk B hB ↦ hk.trans (G.psdZeroForcingNumber_le_of_isPsdZeroForcingSet hB), fun h ↦ ?_⟩
  obtain ⟨B, hB, hcard⟩ := G.exists_isPsdZeroForcingSet_ncard_eq
  exact hcard ▸ h B hB

lemma psdZeroForcingNumber_le_natCard (G : SimpleGraph V) :
    G.psdZeroForcingNumber ≤ Nat.card V :=
  (G.psdZeroForcingNumber_le_of_isPsdZeroForcingSet G.isPsdZeroForcingSet_univ).trans_eq
    (Set.ncard_univ V)

lemma psdZeroForcingNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.psdZeroForcingNumber ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.psdZeroForcingNumber_le_natCard

/-- The PSD zero forcing number is at most the standard zero forcing number:
$Z_+(G) \le Z(G)$. -/
theorem psdZeroForcingNumber_le_zeroForcingNumber (G : SimpleGraph V) :
    G.psdZeroForcingNumber ≤ G.zeroForcingNumber := by
  obtain ⟨B, hB, hcard⟩ := G.exists_isZeroForcingSet_ncard_eq
  exact hcard ▸ G.psdZeroForcingNumber_le_of_isPsdZeroForcingSet hB.isPsdZeroForcingSet

lemma psdZeroForcingNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.psdZeroForcingNumber = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_,
    fun _ ↦ Nat.eq_zero_of_le_zero (by simpa using G.psdZeroForcingNumber_le_natCard)⟩
  obtain ⟨B, hB, hcard⟩ := G.exists_isPsdZeroForcingSet_ncard_eq
  exact G.isPsdZeroForcingSet_empty_iff.mp
    ((Set.ncard_eq_zero (Set.toFinite B)).mp (hcard.trans h) ▸ hB)

/-- Every finite nonempty graph has PSD zero forcing number at least `1`. -/
theorem one_le_psdZeroForcingNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.psdZeroForcingNumber :=
  Nat.pos_of_ne_zero fun h ↦ not_isEmpty_of_nonempty V (G.psdZeroForcingNumber_eq_zero_iff.mp h)

/-- Graph isomorphisms preserve `SimpleGraph.psdZeroForcingNumber`. -/
theorem Iso.psdZeroForcingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.psdZeroForcingNumber = H.psdZeroForcingNumber := by
  rw [psdZeroForcingNumber_def, psdZeroForcingNumber_def]; congr 1; ext k
  refine ⟨fun ⟨B, hB, hk⟩ ↦ ⟨e '' B, (e.isPsdZeroForcingSet_image_iff B).mpr hB,
      by rw [Set.ncard_image_of_injective B e.injective, hk]⟩,
    fun ⟨C, hC, hk⟩ ↦ ⟨e.symm '' C, (e.symm.isPsdZeroForcingSet_image_iff C).mpr hC,
      by rw [Set.ncard_image_of_injective C e.symm.injective, hk]⟩⟩

/-- Every finite star graph `starGraph r` has PSD zero forcing number `1`. -/
theorem psdZeroForcingNumber_starGraph [Finite V] (r : V) :
    (starGraph r).psdZeroForcingNumber = 1 := by
  have : Nonempty V := ⟨r⟩
  refine le_antisymm ?_ (starGraph r).one_le_psdZeroForcingNumber
  simpa using (starGraph r).psdZeroForcingNumber_le_of_isPsdZeroForcingSet
    (isPsdZeroForcingSet_starGraph_center r)

/-- A vertex subset `S` of `G` is a **minimum PSD zero forcing set** if `S` is a PSD zero forcing
set and every PSD zero forcing set `T` satisfies `S.ncard ≤ T.ncard`. -/
def IsMinimumPsdZeroForcingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsPsdZeroForcingSet S ∧ ∀ T, G.IsPsdZeroForcingSet T → S.ncard ≤ T.ncard

lemma isMinimumPsdZeroForcingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsMinimumPsdZeroForcingSet S =
      (G.IsPsdZeroForcingSet S ∧ ∀ T, G.IsPsdZeroForcingSet T → S.ncard ≤ T.ncard) := rfl

@[grind =]
lemma isMinimumPsdZeroForcingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsMinimumPsdZeroForcingSet S ↔
      G.IsPsdZeroForcingSet S ∧ ∀ T, G.IsPsdZeroForcingSet T → S.ncard ≤ T.ncard := Iff.rfl

/-- A set `S` is a minimum PSD zero forcing set if and only if it is a PSD zero forcing set of
cardinality equal to `G.psdZeroForcingNumber`. -/
theorem isMinimumPsdZeroForcingSet_iff_ncard_eq {G : SimpleGraph V} {S : Set V} :
    G.IsMinimumPsdZeroForcingSet S ↔
      G.IsPsdZeroForcingSet S ∧ S.ncard = G.psdZeroForcingNumber :=
  ⟨fun hS ↦ ⟨hS.1, le_antisymm
      (let ⟨T, hT, hcard⟩ := G.exists_isPsdZeroForcingSet_ncard_eq; hcard ▸ hS.2 T hT)
      (G.psdZeroForcingNumber_le_of_isPsdZeroForcingSet hS.1)⟩,
    fun ⟨hS, hcard⟩ ↦
      ⟨hS, fun _ hT ↦ hcard.symm ▸ G.psdZeroForcingNumber_le_of_isPsdZeroForcingSet hT⟩⟩

/-- Every graph admits a minimum PSD zero forcing set. -/
theorem exists_isMinimumPsdZeroForcingSet (G : SimpleGraph V) :
    ∃ S : Set V, G.IsMinimumPsdZeroForcingSet S :=
  let ⟨S, hS, hcard⟩ := G.exists_isPsdZeroForcingSet_ncard_eq
  ⟨S, isMinimumPsdZeroForcingSet_iff_ncard_eq.mpr ⟨hS, hcard⟩⟩

lemma Iso.isMinimumPsdZeroForcingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsMinimumPsdZeroForcingSet (e '' S) ↔ G.IsMinimumPsdZeroForcingSet S := by
  rw [isMinimumPsdZeroForcingSet_iff_ncard_eq, isMinimumPsdZeroForcingSet_iff_ncard_eq,
    e.isPsdZeroForcingSet_image_iff, Set.ncard_image_of_injective S e.injective,
    e.psdZeroForcingNumber_eq]

/-- Every minimum PSD zero forcing set in a finite graph is inclusion-minimal. -/
theorem IsMinimumPsdZeroForcingSet.isMinimalPsdZeroForcingSet [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsMinimumPsdZeroForcingSet S) :
    G.IsMinimalPsdZeroForcingSet S :=
  ⟨hS.1, fun T hTS hT ↦
    absurd (hS.2 T hT) (not_le_of_gt (Set.ncard_lt_ncard hTS (Set.toFinite S)))⟩

/-- Every PSD zero forcing set in a finite graph contains an inclusion-minimal PSD zero forcing
subset. -/
theorem IsPsdZeroForcingSet.exists_subset_isMinimalPsdZeroForcingSet [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsPsdZeroForcingSet S) :
    ∃ T ⊆ S, G.IsMinimalPsdZeroForcingSet T := by
  have hind : ∀ (m : ℕ) (A : Set V), G.IsPsdZeroForcingSet A → A.ncard = m →
      ∃ T ⊆ A, G.IsMinimalPsdZeroForcingSet T := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro A hA hm
      by_cases hmin : ∀ T, T ⊂ A → ¬ G.IsPsdZeroForcingSet T
      · exact ⟨A, Set.Subset.rfl, hA, hmin⟩
      · push Not at hmin
        obtain ⟨B, hBA, hB⟩ := hmin
        have hlt : B.ncard < m := hm ▸ Set.ncard_lt_ncard hBA (Set.toFinite A)
        obtain ⟨T, hTB, hTmin⟩ := ih B.ncard hlt B hB rfl
        exact ⟨T, hTB.trans hBA.subset, hTmin⟩
  exact hind S.ncard S hS rfl

/-- The **upper PSD zero forcing number** $\overline{Z_+}(G)$ of a graph `G`: the maximum
cardinality of an inclusion-minimal PSD zero forcing set in `G` (meaningful for `[Finite V]`,
where `Set.ncard` agrees with finite cardinality). -/
noncomputable def upperPsdZeroForcingNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, G.IsMinimalPsdZeroForcingSet S ∧ S.ncard = k}

lemma upperPsdZeroForcingNumber_def (G : SimpleGraph V) :
    G.upperPsdZeroForcingNumber =
      sSup {k : ℕ | ∃ S : Set V, G.IsMinimalPsdZeroForcingSet S ∧ S.ncard = k} := rfl

lemma bddAbove_minimalPsdZeroForcing_ncard [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : Set V, G.IsMinimalPsdZeroForcingSet S ∧ S.ncard = k} :=
  ⟨Nat.card V, fun _ ⟨S, _, hk⟩ ↦
    hk ▸ (Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)).trans_eq (Set.ncard_univ V)⟩

lemma IsMinimalPsdZeroForcingSet.ncard_le_upperPsdZeroForcingNumber [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsMinimalPsdZeroForcingSet S) :
    S.ncard ≤ G.upperPsdZeroForcingNumber :=
  le_csSup G.bddAbove_minimalPsdZeroForcing_ncard ⟨S, hS, rfl⟩

lemma upperPsdZeroForcingNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.upperPsdZeroForcingNumber ≤ k ↔
      ∀ S : Set V, G.IsMinimalPsdZeroForcingSet S → S.ncard ≤ k := by
  obtain ⟨S₀, hS₀⟩ := G.exists_isMinimumPsdZeroForcingSet
  exact ⟨fun hk S hS ↦ hS.ncard_le_upperPsdZeroForcingNumber.trans hk,
    fun h ↦ csSup_le ⟨S₀.ncard, S₀, hS₀.isMinimalPsdZeroForcingSet, rfl⟩
      fun _ ⟨S, hS, hm⟩ ↦ hm ▸ h S hS⟩

/-- Every finite graph admits a minimal PSD zero forcing set attaining
`SimpleGraph.upperPsdZeroForcingNumber`. -/
theorem exists_isMinimalPsdZeroForcingSet_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, G.IsMinimalPsdZeroForcingSet S ∧ S.ncard = G.upperPsdZeroForcingNumber := by
  obtain ⟨S₀, hS₀⟩ := G.exists_isMinimumPsdZeroForcingSet
  exact Nat.sSup_mem (s := {k : ℕ | ∃ S : Set V, G.IsMinimalPsdZeroForcingSet S ∧ S.ncard = k})
    ⟨S₀.ncard, S₀, hS₀.isMinimalPsdZeroForcingSet, rfl⟩ G.bddAbove_minimalPsdZeroForcing_ncard

/-- For every finite graph `G`, $Z_+(G) \le \overline{Z_+}(G)$. -/
theorem psdZeroForcingNumber_le_upperPsdZeroForcingNumber [Finite V] (G : SimpleGraph V) :
    G.psdZeroForcingNumber ≤ G.upperPsdZeroForcingNumber := by
  obtain ⟨S, hS⟩ := G.exists_isMinimumPsdZeroForcingSet
  rw [← (isMinimumPsdZeroForcingSet_iff_ncard_eq.mp hS).2]
  exact hS.isMinimalPsdZeroForcingSet.ncard_le_upperPsdZeroForcingNumber

lemma upperPsdZeroForcingNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    G.upperPsdZeroForcingNumber ≤ Nat.card V :=
  G.upperPsdZeroForcingNumber_le_iff.mpr fun S _ ↦
    (Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)).trans_eq (Set.ncard_univ V)

lemma Iso.upperPsdZeroForcingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.upperPsdZeroForcingNumber = H.upperPsdZeroForcingNumber := by
  rw [upperPsdZeroForcingNumber_def, upperPsdZeroForcingNumber_def]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hk⟩ ↦ ⟨e '' S, (e.isMinimalPsdZeroForcingSet_image_iff S).mpr hS,
      by rw [Set.ncard_image_of_injective S e.injective, hk]⟩,
    fun ⟨T, hT, hk⟩ ↦ ⟨e.symm '' T, (e.symm.isMinimalPsdZeroForcingSet_image_iff T).mpr hT,
      by rw [Set.ncard_image_of_injective T e.symm.injective, hk]⟩⟩

/-- The PSD zero forcing number is additive over binary disjoint sums of finite graphs:
$Z_+(G \oplus H) = Z_+(G) + Z_+(H)$. -/
theorem psdZeroForcingNumber_sum [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).psdZeroForcingNumber = G.psdZeroForcingNumber + H.psdZeroForcingNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S₁, hS₁, hcard₁⟩ := G.exists_isPsdZeroForcingSet_ncard_eq
    obtain ⟨S₂, hS₂, hcard₂⟩ := H.exists_isPsdZeroForcingSet_ncard_eq
    let S : Set (V ⊕ W) := Sum.inl '' S₁ ∪ Sum.inr '' S₂
    have hpre₁ : Sum.inl ⁻¹' S = S₁ := by ext x; simp [S]
    have hpre₂ : Sum.inr ⁻¹' S = S₂ := by ext y; simp [S]
    have hS : (G ⊕g H).IsPsdZeroForcingSet S :=
      (isPsdZeroForcingSet_sum_iff G H S).mpr ⟨hpre₁ ▸ hS₁, hpre₂ ▸ hS₂⟩
    have hdisj : Disjoint (Sum.inl '' S₁ : Set (V ⊕ W)) (Sum.inr '' S₂) :=
      Set.disjoint_left.mpr (by rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h)
    refine ((G ⊕g H).psdZeroForcingNumber_le_of_isPsdZeroForcingSet hS).trans_eq ?_
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective S₁ Sum.inl_injective,
      Set.ncard_image_of_injective S₂ Sum.inr_injective, hcard₁, hcard₂]
  · obtain ⟨S, hS, hcard⟩ := (G ⊕g H).exists_isPsdZeroForcingSet_ncard_eq
    obtain ⟨h₁, h₂⟩ := (isPsdZeroForcingSet_sum_iff G H S).mp hS
    have hS_eq : S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
      ext (x | y) <;> simp
    have hdisj :
        Disjoint (Sum.inl '' (Sum.inl ⁻¹' S) : Set (V ⊕ W)) (Sum.inr '' (Sum.inr ⁻¹' S)) :=
      Set.disjoint_left.mpr (by rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h)
    rw [← hcard, hS_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
    exact Nat.add_le_add (G.psdZeroForcingNumber_le_of_isPsdZeroForcingSet h₁)
      (H.psdZeroForcingNumber_le_of_isPsdZeroForcingSet h₂)

end Parameters

/-! ### 4. Vertex Inclusion in Minimum PSD Zero Forcing Sets (Ekstrand et al. 2013) -/

section Ekstrand

variable {V : Type*}

private def uncoloredComp (G : SimpleGraph V) (B : Set V) (v : V) (hv : v ∉ B) : Set V :=
  {z : V | ∃ hz : z ∉ B, (G.induce Bᶜ).Reachable ⟨v, hv⟩ ⟨z, hz⟩}

private lemma self_mem_uncoloredComp (G : SimpleGraph V) (B : Set V) (v : V) (hv : v ∉ B) :
    v ∈ uncoloredComp G B v hv :=
  ⟨hv, Reachable.rfl⟩

private lemma uncoloredComp_subset_compl (G : SimpleGraph V) (B : Set V) (v : V) (hv : v ∉ B) :
    uncoloredComp G B v hv ⊆ Bᶜ :=
  fun _ ⟨hz, _⟩ ↦ hz

private lemma uncoloredComp_closed_adj {G : SimpleGraph V} {B : Set V} {v : V} {hv : v ∉ B}
    {y x : V} (hy : y ∈ uncoloredComp G B v hv) (hx : x ∉ B) (hadj : G.Adj y x) :
    x ∈ uncoloredComp G B v hv := by
  obtain ⟨hyB, hry⟩ := hy
  have hadj_ind : (G.induce Bᶜ).Adj ⟨y, hyB⟩ ⟨x, hx⟩ := hadj
  exact ⟨hx, hry.trans hadj_ind.reachable⟩

private lemma induce_uncoloredComp_reachable {G : SimpleGraph V} {B : Set V} {v : V} {hv : v ∉ B}
    {a b : (Bᶜ : Set V)} (hr : (G.induce Bᶜ).Reachable a b)
    (ha : a.val ∈ uncoloredComp G B v hv) :
    ∃ hb : b.val ∈ uncoloredComp G B v hv,
      (G.induce (uncoloredComp G B v hv)ᶜᶜ).Reachable
        ⟨a.val, Set.notMem_compl_iff.mpr ha⟩ ⟨b.val, Set.notMem_compl_iff.mpr hb⟩ := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ⟨ha, Reachable.rfl⟩
  | @cons x y z hadj _ ih =>
    have hy : y.val ∈ uncoloredComp G B v hv := uncoloredComp_closed_adj ha y.property hadj
    obtain ⟨hz, hrz⟩ := ih hy
    have hadj_ind :
        (G.induce (uncoloredComp G B v hv)ᶜᶜ).Adj
          ⟨x.val, Set.notMem_compl_iff.mpr ha⟩ ⟨y.val, Set.notMem_compl_iff.mpr hy⟩ := hadj
    exact ⟨hz, hadj_ind.reachable.trans hrz⟩

private lemma exists_mem_uncoloredComp_psdZeroForces {G : SimpleGraph V} {B : Set V} {v : V}
    (hB : G.IsPsdZeroForcingSet B) (hv : v ∉ B) :
    ∃ u ∈ B, ∃ w ∈ uncoloredComp G B v hv, G.PsdZeroForces B u w := by
  by_contra hnone
  let W := uncoloredComp G B v hv
  let C : Set V := Wᶜ
  have hBC : B ⊆ C := fun x hxB hxW ↦ uncoloredComp_subset_compl G B v hv hxW hxB
  have hvC : v ∉ C := Set.notMem_compl_iff.mpr (self_mem_uncoloredComp G B v hv)
  have hstalled : G.psdZeroForcingStep C = C := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (G.subset_psdZeroForcingStep C)
    rcases (G.mem_psdZeroForcingStep C y).mp hy with hyC | ⟨x, hxC, hyC, hxy, huniqC⟩
    · exact hyC
    · have hyW : y ∈ W := Set.notMem_compl_iff.mp hyC
      have hyB : y ∉ B := uncoloredComp_subset_compl G B v hv hyW
      have hxB : x ∈ B := by
        by_contra hx_notB
        exact hxC (uncoloredComp_closed_adj hyW hx_notB hxy.symm)
      have hnot_force : ¬ G.PsdZeroForces B x y := fun hf ↦ hnone ⟨x, hxB, y, hyW, hf⟩
      have hex : ∃ z, ∃ hzB : z ∉ B,
          (G.induce Bᶜ).Reachable ⟨y, hyB⟩ ⟨z, hzB⟩ ∧ G.Adj x z ∧ z ≠ y := by
        by_contra hall
        push Not at hall
        exact hnot_force ⟨hxB, hyB, hxy, hall⟩
      obtain ⟨z, hzB, hr_yz, hxz, hzy⟩ := hex
      obtain ⟨hzW, hr_C⟩ := induce_uncoloredComp_reachable hr_yz hyW
      exact False.elim (hzy (huniqC z (Set.notMem_compl_iff.mpr hzW) hr_C hxz))
  have hiter : ∀ n, (G.psdZeroForcingStep)^[n] C = C := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hstalled]
  have hclC : G.psdZeroForcingClosure C = C := by
    ext z; simp [mem_psdZeroForcingClosure, hiter]
  have huniv : C = Set.univ := hclC ▸ hB.mono hBC
  exact hvC (huniv ▸ Set.mem_univ v)

private lemma subset_closed_induce_reachable {G : SimpleGraph V} {U Y : Set V}
    (hclosed : ∀ a ∈ Y, ∀ b ∈ U, G.Adj a b → b ∈ Y)
    {x z : U} (hr : (G.induce U).Reachable x z) (hx : x.val ∈ Y) : z.val ∈ Y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hx
  | @cons a b _ hadj _ ih => exact ih (hclosed a.val hx b.val b.property hadj)

/-- **Ekstrand et al. (2013)**: every vertex `v` of a finite graph `G` belongs to at least one
minimum PSD zero forcing set of `G`. -/
theorem exists_isMinimumPsdZeroForcingSet_mem [Finite V] (G : SimpleGraph V) (v : V) :
    ∃ S : Set V, G.IsMinimumPsdZeroForcingSet S ∧ v ∈ S := by
  have hind : ∀ (m : ℕ) (B : Set V) (hv : v ∉ B),
      G.IsMinimumPsdZeroForcingSet B → (uncoloredComp G B v hv).ncard = m →
      ∃ S : Set V, G.IsMinimumPsdZeroForcingSet S ∧ v ∈ S := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro B hv hBmin hm
      obtain ⟨u, huB, w, hwW, hf⟩ := exists_mem_uncoloredComp_psdZeroForces hBmin.1 hv
      obtain ⟨_, hwB, huw, huniq⟩ := (G.psdZeroForces_iff B u w).mp hf
      let W := uncoloredComp G B v hv
      let B₁ : Set V := insert w (B \ {u})
      have hwB₁ : w ∈ B₁ := Set.mem_insert w (B \ {u})
      have hwu_ne : w ≠ u := fun h ↦ hwB (h ▸ huB)
      have huB₁ : u ∉ B₁ := by
        rintro ( rfl | ⟨_, hne⟩ )
        · exact hwu_ne rfl
        · exact hne rfl
      let X₁ : Set V := W \ {w}
      let X₂ : Set V := insert u (Bᶜ \ W)
      have hcompl_sub : B₁ᶜ ⊆ X₁ ∪ X₂ := by
        intro x hxB₁
        by_cases hxu : x = u
        · exact Or.inr (hxu ▸ Set.mem_insert u _)
        · have hx_not_w : x ≠ w := fun h ↦ hxB₁ (h ▸ hwB₁)
          have hx_not_B : x ∉ B := fun hxB ↦ hxB₁ (Or.inr ⟨hxB, hxu⟩)
          by_cases hxW : x ∈ W
          · exact Or.inl ⟨hxW, hx_not_w⟩
          · exact Or.inr (Or.inr ⟨hx_not_B, hxW⟩)
      have hno_adj : ∀ a ∈ X₁, ∀ b ∈ X₂, ¬ G.Adj a b := by
        rintro a ⟨haW, haw_ne⟩ b (rfl | ⟨hbB, hb_notW⟩) hab
        · have ⟨_, hr_va⟩ := haW
          have ⟨_, hr_vw⟩ := hwW
          exact haw_ne (huniq a (uncoloredComp_subset_compl G B v hv haW)
            (hr_vw.symm.trans hr_va) hab.symm)
        · exact hb_notW (uncoloredComp_closed_adj haW hbB hab)
      have hX₁_closed : ∀ a ∈ X₁, ∀ b ∈ B₁ᶜ, G.Adj a b → b ∈ X₁ := fun a ha b hbB₁ hab ↦
        (hcompl_sub hbB₁).resolve_right fun hbX₂ ↦ hno_adj a ha b hbX₂ hab
      have hf₁ : G.PsdZeroForces B₁ w u := by
        refine ⟨hwB₁, huB₁, huw.symm, fun z hzB₁ hr_uz hwz ↦ ?_⟩
        have hz_not_X₁ : z ∉ X₁ := fun hzX₁ ↦
          uncoloredComp_subset_compl G B v hv
            (subset_closed_induce_reachable hX₁_closed hr_uz.symm hzX₁).1 huB
        rcases (hcompl_sub hzB₁).resolve_left hz_not_X₁ with rfl | ⟨hzB, hz_notW⟩
        · rfl
        · exact False.elim (hz_notW (uncoloredComp_closed_adj hwW hzB hwz))
      have hins_eq : insert u B₁ = insert w B := by
        ext x; simp only [B₁, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro (rfl | rfl | ⟨hxB, _⟩)
          · exact Or.inr huB
          · exact Or.inl rfl
          · exact Or.inr hxB
        · rintro (rfl | hxB)
          · exact Or.inr (Or.inl rfl)
          · by_cases hxu : x = u
            · exact Or.inl hxu
            · exact Or.inr (Or.inr ⟨hxB, hxu⟩)
      have hB₁_psd : G.IsPsdZeroForcingSet B₁ := by
        have hins_w : G.IsPsdZeroForcingSet (insert w B) :=
          (isPsdZeroForcingSet_insert_iff_of_psdZeroForces hf).mpr hBmin.1
        exact (isPsdZeroForcingSet_insert_iff_of_psdZeroForces hf₁).mp (hins_eq.symm ▸ hins_w)
      have hB₁_card : B₁.ncard = B.ncard := by
        have hw_not_diff : w ∉ B \ {u} := fun h ↦ hwB h.1
        have hu_not_diff : u ∉ B \ {u} := fun h ↦ h.2 rfl
        conv_rhs => rw [← Set.insert_sdiff_self_of_mem huB]
        rw [Set.ncard_insert_of_notMem hw_not_diff (Set.toFinite _),
          Set.ncard_insert_of_notMem hu_not_diff (Set.toFinite _)]
      have hB₁_min : G.IsMinimumPsdZeroForcingSet B₁ :=
        isMinimumPsdZeroForcingSet_iff_ncard_eq.mpr
          ⟨hB₁_psd, hB₁_card.trans (isMinimumPsdZeroForcingSet_iff_ncard_eq.mp hBmin).2⟩
      rcases eq_or_ne w v with rfl | hwv
      · exact ⟨B₁, hB₁_min, hwB₁⟩
      · have hvB₁ : v ∉ B₁ := by
          rintro (rfl | ⟨hvB, _⟩)
          · exact hwv rfl
          · exact hv hvB
        have hvX₁ : v ∈ X₁ := ⟨self_mem_uncoloredComp G B v hv, hwv.symm⟩
        have hsub_comp : uncoloredComp G B₁ v hvB₁ ⊆ X₁ := fun z ⟨_, hr_vz⟩ ↦
          subset_closed_induce_reachable hX₁_closed hr_vz hvX₁
        have hlt : (uncoloredComp G B₁ v hvB₁).ncard < m := by
          have hle := Set.ncard_le_ncard hsub_comp (Set.toFinite X₁)
          have hssub : X₁ ⊂ W := ⟨Set.sdiff_subset, fun h ↦ (h hwW).2 rfl⟩
          have hlt' := Set.ncard_lt_ncard hssub (Set.toFinite W)
          exact (hle.trans_lt hlt').trans_eq hm
        exact ih _ hlt B₁ hvB₁ hB₁_min rfl
  obtain ⟨B, hB⟩ := G.exists_isMinimumPsdZeroForcingSet
  by_cases hv : v ∈ B
  · exact ⟨B, hB, hv⟩
  · exact hind _ B hv hB rfl

/-- Every vertex `v` of a finite graph `G` belongs to at least one inclusion-minimal PSD zero
forcing set of `G`. -/
theorem exists_isMinimalPsdZeroForcingSet_mem [Finite V] (G : SimpleGraph V) (v : V) :
    ∃ S : Set V, G.IsMinimalPsdZeroForcingSet S ∧ v ∈ S :=
  let ⟨S, hS, hv⟩ := G.exists_isMinimumPsdZeroForcingSet_mem v
  ⟨S, hS.isMinimalPsdZeroForcingSet, hv⟩

end Ekstrand

end SimpleGraph
