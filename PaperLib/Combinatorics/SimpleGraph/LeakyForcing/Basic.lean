module

public import PaperLib.Combinatorics.FailedZeroForcing.Basic

/-!
# Leaky Zero Forcing, Leaky Forts, and the One-Leaky Two-Forces Criterion

Reusable foundations for the $\ell$-leaky zero forcing process on simple graphs, the $\ell$-leaky
forcing number $Z_{(\ell)}(G)$, monotonicity and low-degree vertex containment, $\ell$-leaky forts
and fort-hitting duality, sequential leak-avoiding forcing chains, the $1$-leaky two-forces
characterization, and exact evaluations and fort witnesses on $P_3$.

## Main declarations

- **Leak-restricted forcing & $\ell$-leaky forcing number**: `PaperLib.SimpleGraph.LeakyForces`,
  `PaperLib.SimpleGraph.leakyForces_empty_leaks`,
  `PaperLib.SimpleGraph.LeakyForces.zeroForces`,
  `PaperLib.SimpleGraph.LeakyForces.unique_target`, `PaperLib.SimpleGraph.Iso.leakyForces_iff`,
  `PaperLib.SimpleGraph.leakyForcingStep`,
  `PaperLib.SimpleGraph.leakyForcingStep_empty_leaks`,
  `PaperLib.SimpleGraph.leakyForcingStep_empty`,
  `PaperLib.SimpleGraph.leakyForcingStep_subset_zeroForcingStep`,
  `PaperLib.SimpleGraph.leakyForcingStep_mono`,
  `PaperLib.SimpleGraph.leakyForcingStep_anti_leaks`,
  `PaperLib.SimpleGraph.Iso.image_leakyForcingStep`, `PaperLib.SimpleGraph.leakyForcingClosure`,
  `PaperLib.SimpleGraph.leakyForcingClosure_empty_leaks`,
  `PaperLib.SimpleGraph.leakyForcingClosure_subset_zeroForcingClosure`,
  `PaperLib.SimpleGraph.leakyForcingClosure_mono`,
  `PaperLib.SimpleGraph.leakyForcingClosure_anti_leaks`,
  `PaperLib.SimpleGraph.leakyForcingClosure_le_of_leakyForcingStep_eq`,
  `PaperLib.SimpleGraph.leakyForcingStep_iterate_natCard_eq_leakyForcingClosure`,
  `PaperLib.SimpleGraph.leakyForcingStep_leakyForcingClosure`,
  `PaperLib.SimpleGraph.leakyForcingClosure_idem`,
  `PaperLib.SimpleGraph.Iso.image_leakyForcingClosure`,
  `PaperLib.SimpleGraph.IsLeakyForcingSet`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_iff_ncard`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_iff_ncard_eq`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_zero_iff`,
  `PaperLib.SimpleGraph.IsLeakyForcingSet.mono`,
  `PaperLib.SimpleGraph.IsLeakyForcingSet.anti_leaks`,
  `PaperLib.SimpleGraph.Iso.isLeakyForcingSet_image_iff`,
  `PaperLib.SimpleGraph.leakyForcingNumber`,
  `PaperLib.SimpleGraph.exists_isLeakyForcingSet_ncard_eq`,
  `PaperLib.SimpleGraph.le_leakyForcingNumber_iff`,
  `PaperLib.SimpleGraph.leakyForcingNumber_zero`,
  `PaperLib.SimpleGraph.Iso.leakyForcingNumber_eq`.
- **Monotonicity & low-degree containment**: `PaperLib.SimpleGraph.leakyForcingNumber_mono`,
  `PaperLib.SimpleGraph.zeroForcingNumber_le_leakyForcingNumber`,
  `PaperLib.SimpleGraph.IsLeakyForcingSet.mem_of_ncard_neighborSet_le`,
  `PaperLib.SimpleGraph.IsLeakyForcingSet.mem_of_degree_le`,
  `PaperLib.SimpleGraph.ncard_degree_le_le_leakyForcingNumber`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_iff_eq_univ_of_forall_degree_le`,
  `PaperLib.SimpleGraph.leakyForcingNumber_eq_card_of_forall_degree_le`.
- **$\ell$-leaky forts & fort-hitting duality**: `PaperLib.SimpleGraph.leakyFortBoundary`,
  `PaperLib.SimpleGraph.mem_leakyFortBoundary_iff_ncard`,
  `PaperLib.SimpleGraph.leakyFortBoundary_eq_ncard`,
  `PaperLib.SimpleGraph.leakyFortBoundary_singleton`,
  `PaperLib.SimpleGraph.Iso.image_leakyFortBoundary`, `PaperLib.SimpleGraph.IsLeakyFort`,
  `PaperLib.SimpleGraph.isLeakyFort_iff_ncard`,
  `PaperLib.SimpleGraph.isLeakyFort_iff_exists_leaks`,
  `PaperLib.SimpleGraph.isLeakyFort_iff_exists_leaks_ncard`,
  `PaperLib.SimpleGraph.IsLeakyFort.mono_leaks`,
  `PaperLib.SimpleGraph.Iso.isLeakyFort_image_iff`,
  `PaperLib.SimpleGraph.isLeakyFort_zero_iff_isProperStalledZeroForcingSet_compl`,
  `PaperLib.SimpleGraph.isLeakyFort_singleton_of_degree_le`,
  `PaperLib.SimpleGraph.isLeakyFort_singleton_iff_degree_le`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_iff_inter_isLeakyFort`,
  `PaperLib.SimpleGraph.leakyForcingNumber_eq_sInf_inter_isLeakyFort`,
  `PaperLib.SimpleGraph.card_le_leakyForcingNumber_of_pairwise_disjoint_isLeakyFort`.
- **One-leaky two-forces characterization**:
  `PaperLib.SimpleGraph.IsForcingSeq.subset_leakyForcingClosure`,
  `PaperLib.SimpleGraph.exists_isForcingSeq_leakyForcingClosure`,
  `PaperLib.SimpleGraph.leakyForcingClosure_eq_univ_iff_exists_isForcingSeq`,
  `PaperLib.SimpleGraph.IsOriginatingForce`, `PaperLib.SimpleGraph.Iso.isOriginatingForce_iff`,
  `PaperLib.SimpleGraph.IsOriginatingForce.not_mem`,
  `PaperLib.SimpleGraph.IsOriginatingForce.adj`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_one_iff_two_originatingForces`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_one_iff_two_complete_isForcingSeq`.
- **Evaluations & benchmarks on `pathGraph 3`**:
  `PaperLib.SimpleGraph.leakyForcingNumber_pathGraph_three_zero`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_one_pathGraph_three`,
  `PaperLib.SimpleGraph.not_isLeakyForcingSet_one_pathGraph_three`,
  `PaperLib.SimpleGraph.leakyForcingNumber_pathGraph_three_one`,
  `PaperLib.SimpleGraph.leakyForcingNumber_pathGraph_three_two`,
  `PaperLib.SimpleGraph.isLeakyFort_zero_pathGraph_three`,
  `PaperLib.SimpleGraph.not_isLeakyFort_zero_pathGraph_three`,
  `PaperLib.SimpleGraph.isLeakyFort_one_pathGraph_three`,
  `PaperLib.SimpleGraph.not_isLeakyFort_one_pathGraph_three`.

## References

- L. Hogben, J. Lin, and B. Shader, *Inverse Problems and Zero Forcing for Graphs*, Mathematical
  Surveys and Monographs, Vol. 270, American Mathematical Society, 2022. DOI: `10.1090/surv/270`.
- F. Barioli, W. Barrett, S. M. Fallat, H. T. Hall, L. Hogben, B. Shader, P. van den Driessche,
  and H. van der Holst, *Parameters Related to Tree-Width, Zero Forcing, and Maximum Nullity of a
  Graph*, Journal of Graph Theory (2012). DOI: `10.1002/jgt.21637`.
- D. D. Row, *A technique for computing the zero forcing number of a graph with a cut-vertex*,
  Linear Algebra and its Applications (2011). DOI: `10.1016/j.laa.2011.05.012`.
- J. S. Alameda, J. Kritschgau, N. Warnberg, and M. Young, *On leaky forcing and resilience*,
  Discrete Applied Mathematics (2021). DOI: `10.1016/j.dam.2021.09.005`.
- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer, 2017.
  DOI: `10.1007/978-3-662-53622-3`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, 1998.
  DOI: `10.1007/978-1-4612-0619-4`.
* Ryan Moruzzi Jr, Sagar Shah, Aaditeya Tripathi, *Leaky Zero Forcing on Subgraphs of
  $d$-dimensional Grid Graphs with an Application to Diamond Rectangles*, arXiv:2509.21529
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Leak-Restricted Forcing Process and $\ell$-Leaky Forcing Number -/

section LeakyForcing

variable {V W : Type*}

/-- Vertex `u` **leaky-forces** `v` in `G` with respect to leak set `L` and colored set `B` if
`u ∉ L` and `u` zero-forces `v` from `B`. -/
@[expose] def LeakyForces (G : SimpleGraph V) (L B : Set V) (u v : V) : Prop :=
  u ∉ L ∧ G.ZeroForces B u v

lemma leakyForces_def (G : SimpleGraph V) (L B : Set V) (u v : V) :
    LeakyForces G L B u v = (u ∉ L ∧ G.ZeroForces B u v) := rfl

@[simp, grind =]
lemma leakyForces_iff (G : SimpleGraph V) (L B : Set V) (u v : V) :
    LeakyForces G L B u v ↔ u ∉ L ∧ G.ZeroForces B u v := Iff.rfl

@[simp high]
lemma leakyForces_empty_leaks (G : SimpleGraph V) (B : Set V) (u v : V) :
    LeakyForces G ∅ B u v ↔ G.ZeroForces B u v := by simp [leakyForces_iff]

lemma LeakyForces.not_mem_leaks {G : SimpleGraph V} {L B : Set V} {u v : V}
    (h : LeakyForces G L B u v) : u ∉ L := h.1

lemma LeakyForces.zeroForces {G : SimpleGraph V} {L B : Set V} {u v : V}
    (h : LeakyForces G L B u v) : G.ZeroForces B u v := h.2

lemma LeakyForces.unique_target {G : SimpleGraph V} {L B : Set V} {u v w : V}
    (hv : LeakyForces G L B u v) (hw : LeakyForces G L B u w) : v = w :=
  hv.zeroForces.unique_target hw.zeroForces

lemma Iso.leakyForces_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (L B : Set V) (u v : V) :
    LeakyForces H (e '' L) (e '' B) (e u) (e v) ↔ LeakyForces G L B u v := by
  rw [PaperLib.SimpleGraph.leakyForces_iff, PaperLib.SimpleGraph.leakyForces_iff,
    e.injective.mem_set_image, e.zeroForces_iff]

/-- One synchronous round of the leak-restricted zero forcing rule in `G` with leak set `L` from
currently colored set `B`. -/
def leakyForcingStep (G : SimpleGraph V) (L B : Set V) : Set V :=
  B ∪ {v : V | ∃ u, LeakyForces G L B u v}

lemma leakyForcingStep_def (G : SimpleGraph V) (L B : Set V) :
    leakyForcingStep G L B = B ∪ {v : V | ∃ u, LeakyForces G L B u v} := by rfl

@[simp, grind =]
lemma mem_leakyForcingStep (G : SimpleGraph V) (L B : Set V) (v : V) :
    v ∈ leakyForcingStep G L B ↔ v ∈ B ∨ ∃ u, LeakyForces G L B u v := Iff.rfl

@[simp]
lemma leakyForcingStep_empty_leaks (G : SimpleGraph V) (B : Set V) :
    leakyForcingStep G ∅ B = G.zeroForcingStep B := by
  ext v; simp [mem_leakyForcingStep, mem_zeroForcingStep]

@[simp]
lemma leakyForcingStep_empty (G : SimpleGraph V) (L : Set V) : leakyForcingStep G L ∅ = ∅ := by
  ext v; simp

lemma subset_leakyForcingStep (G : SimpleGraph V) (L B : Set V) : B ⊆ leakyForcingStep G L B :=
  fun _ hv ↦ Or.inl hv

lemma leakyForcingStep_subset_zeroForcingStep (G : SimpleGraph V) (L B : Set V) :
    leakyForcingStep G L B ⊆ G.zeroForcingStep B :=
  fun _ hv ↦ hv.imp_right fun ⟨u, hu⟩ ↦ ⟨u, hu.zeroForces⟩

lemma leakyForcingStep_mono {G : SimpleGraph V} {L B C : Set V} (hBC : B ⊆ C) :
    leakyForcingStep G L B ⊆ leakyForcingStep G L C := fun v hv ↦
  hv.elim (fun h ↦ Or.inl (hBC h)) fun ⟨u, huL, hzf⟩ ↦
    (em (v ∈ C)).imp_right fun hvC ↦ by
      have ⟨hu, _, hadj, huniq⟩ := (G.zeroForces_iff B u v).mp hzf
      exact ⟨u, huL, (G.zeroForces_iff C u v).mpr
        ⟨hBC hu, hvC, hadj, fun w haw hwC ↦ huniq w haw fun hwB ↦ hwC (hBC hwB)⟩⟩

lemma leakyForcingStep_anti_leaks {G : SimpleGraph V} {L₁ L₂ B : Set V} (hL : L₁ ⊆ L₂) :
    leakyForcingStep G L₂ B ⊆ leakyForcingStep G L₁ B :=
  fun _ hv ↦ hv.imp_right fun ⟨u, huL, hzf⟩ ↦ ⟨u, fun h₁ ↦ huL (hL h₁), hzf⟩

lemma Iso.image_leakyForcingStep {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (L B : Set V) : e '' leakyForcingStep G L B = leakyForcingStep H (e '' L) (e '' B) := by
  ext w; obtain ⟨v, rfl⟩ := e.surjective w
  simp only [e.injective.mem_set_image, mem_leakyForcingStep]
  refine or_congr_right ⟨fun ⟨u, hu⟩ ↦ ⟨e u, (Iso.leakyForces_iff e L B u v).mpr hu⟩,
    fun ⟨u', hu'⟩ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective u'
  exact ⟨u, (Iso.leakyForces_iff e L B u v).mp hu'⟩

/-- The **leaky forcing closure** (derived set) of `B` in `G` with respect to leak set `L`: the
union of all finite iterates of `PaperLib.SimpleGraph.leakyForcingStep L`. -/
def leakyForcingClosure (G : SimpleGraph V) (L B : Set V) : Set V :=
  ⋃ n : ℕ, (leakyForcingStep G L)^[n] B

lemma leakyForcingClosure_def (G : SimpleGraph V) (L B : Set V) :
    leakyForcingClosure G L B = ⋃ n : ℕ, (leakyForcingStep G L)^[n] B := by rfl

@[simp, grind =]
lemma mem_leakyForcingClosure (G : SimpleGraph V) (L B : Set V) (v : V) :
    v ∈ leakyForcingClosure G L B ↔ ∃ n : ℕ, v ∈ (leakyForcingStep G L)^[n] B := Set.mem_iUnion

@[simp]
lemma leakyForcingClosure_empty_leaks (G : SimpleGraph V) (B : Set V) :
    leakyForcingClosure G ∅ B = G.zeroForcingClosure B := by
  have hstep : leakyForcingStep G ∅ = G.zeroForcingStep :=
    funext (leakyForcingStep_empty_leaks G)
  ext v; simp [mem_leakyForcingClosure, mem_zeroForcingClosure, hstep]

lemma subset_leakyForcingClosure (G : SimpleGraph V) (L B : Set V) :
    B ⊆ leakyForcingClosure G L B :=
  Set.subset_iUnion (fun n ↦ (leakyForcingStep G L)^[n] B) 0

lemma leakyForcingStep_subset_leakyForcingClosure (G : SimpleGraph V) (L B : Set V) :
    leakyForcingStep G L B ⊆ leakyForcingClosure G L B :=
  Set.subset_iUnion (fun n ↦ (leakyForcingStep G L)^[n] B) 1

@[simp]
lemma leakyForcingClosure_univ (G : SimpleGraph V) (L : Set V) :
    leakyForcingClosure G L Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_leakyForcingClosure G L Set.univ)

@[simp]
lemma leakyForcingClosure_empty (G : SimpleGraph V) (L : Set V) :
    leakyForcingClosure G L ∅ = ∅ :=
  Set.iUnion_eq_empty.mpr fun n ↦ Nat.rec rfl (fun _ ih ↦ by
    rw [Function.iterate_succ_apply', ih, leakyForcingStep_empty]) n

lemma leakyForcingClosure_subset_zeroForcingClosure (G : SimpleGraph V) (L B : Set V) :
    leakyForcingClosure G L B ⊆ G.zeroForcingClosure B := by
  refine Set.iUnion_subset fun n ↦ ?_
  have hiter : (leakyForcingStep G L)^[n] B ⊆ (G.zeroForcingStep)^[n] B := by
    induction n with
    | zero => exact Set.Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (leakyForcingStep_subset_zeroForcingStep G L _).trans (zeroForcingStep_mono ih)
  exact hiter.trans (Set.subset_iUnion (fun m ↦ (G.zeroForcingStep)^[m] B) n)

lemma leakyForcingClosure_mono {G : SimpleGraph V} {L B C : Set V} (hBC : B ⊆ C) :
    leakyForcingClosure G L B ⊆ leakyForcingClosure G L C :=
  Set.iUnion_mono fun n ↦ Nat.rec hBC (fun _ ih ↦ by
    simp only [Function.iterate_succ_apply']; exact leakyForcingStep_mono ih) n

lemma leakyForcingClosure_anti_leaks {G : SimpleGraph V} {L₁ L₂ B : Set V} (hL : L₁ ⊆ L₂) :
    leakyForcingClosure G L₂ B ⊆ leakyForcingClosure G L₁ B :=
  Set.iUnion_mono fun n ↦ Nat.rec Set.Subset.rfl (fun _ ih ↦ by
    simp only [Function.iterate_succ_apply']
    exact (leakyForcingStep_mono ih).trans (leakyForcingStep_anti_leaks hL)) n

/-- Fixed-point minimality: `leakyForcingClosure G L B` is contained in every superset `C ⊇ B`
that is fixed by `leakyForcingStep G L`. -/
theorem leakyForcingClosure_le_of_leakyForcingStep_eq {G : SimpleGraph V} {L B C : Set V}
    (hBC : B ⊆ C) (hfix : leakyForcingStep G L C = C) : leakyForcingClosure G L B ⊆ C :=
  Set.iUnion_subset fun n ↦ Nat.rec hBC (fun _ ih ↦ by
    rw [Function.iterate_succ_apply']; exact (leakyForcingStep_mono ih).trans_eq hfix) n

/-- On a finite graph, the leak-restricted zero forcing process stabilizes in at most
`Nat.card V` synchronous rounds. -/
theorem leakyForcingStep_iterate_natCard_eq_leakyForcingClosure [Finite V]
    (G : SimpleGraph V) (L B : Set V) :
    (leakyForcingStep G L)^[Nat.card V] B = leakyForcingClosure G L B := by
  have hmono : ∀ {m n}, m ≤ n →
      (leakyForcingStep G L)^[m] B ⊆ (leakyForcingStep G L)^[n] B := by
    intro m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact ih.trans (subset_leakyForcingStep G L _)
  refine Set.Subset.antisymm
    (Set.subset_iUnion (fun n ↦ (leakyForcingStep G L)^[n] B) (Nat.card V)) ?_
  by_cases hstab :
      ∃ k < Nat.card V, (leakyForcingStep G L)^[k + 1] B = (leakyForcingStep G L)^[k] B
  · obtain ⟨k, hklt, hk⟩ := hstab
    have hconst : ∀ {m}, k ≤ m →
        (leakyForcingStep G L)^[m] B = (leakyForcingStep G L)^[k] B := by
      intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa [Function.iterate_succ_apply'] using hk
    rw [hconst hklt.le]
    exact Set.iUnion_subset fun n ↦ (le_total n k).elim hmono fun hkn ↦ (hconst hkn).subset
  · push Not at hstab
    have hgrow : ∀ k ≤ Nat.card V, k ≤ ((leakyForcingStep G L)^[k] B).ncard := by
      intro k hk; induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hsub : (leakyForcingStep G L)^[k] B ⊆ (leakyForcingStep G L)^[k + 1] B :=
          (Function.iterate_succ_apply' _ k B).symm ▸ subset_leakyForcingStep G L _
        have hlt :=
          Set.ncard_lt_ncard (hsub.ssubset_of_ne (Ne.symm (hstab k hk))) (Set.toFinite _)
        exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hk)).trans_lt hlt)
    rw [Set.eq_of_subset_of_ncard_le (s := (leakyForcingStep G L)^[Nat.card V] B)
      (Set.subset_univ _) ((Set.ncard_univ V).symm ▸ hgrow (Nat.card V) le_rfl) (Set.toFinite _)]
    exact Set.subset_univ _

/-- On a finite graph, the leaky forcing closure of `B` with leak set `L` is a fixed point of
`PaperLib.SimpleGraph.leakyForcingStep L`. -/
theorem leakyForcingStep_leakyForcingClosure [Finite V] (G : SimpleGraph V) (L B : Set V) :
    leakyForcingStep G L (leakyForcingClosure G L B) = leakyForcingClosure G L B := by
  refine Set.Subset.antisymm ?_ (subset_leakyForcingStep G L _)
  conv_lhs => rw [← leakyForcingStep_iterate_natCard_eq_leakyForcingClosure G L B,
    ← Function.iterate_succ_apply' (leakyForcingStep G L) (Nat.card V) B]
  exact Set.subset_iUnion (fun n ↦ (leakyForcingStep G L)^[n] B) (Nat.card V + 1)

/-- On a finite graph, `PaperLib.SimpleGraph.leakyForcingClosure L` is idempotent. -/
theorem leakyForcingClosure_idem [Finite V] (G : SimpleGraph V) (L B : Set V) :
    leakyForcingClosure G L (leakyForcingClosure G L B) = leakyForcingClosure G L B := by
  have hiter : ∀ n,
      (leakyForcingStep G L)^[n] (leakyForcingClosure G L B) = leakyForcingClosure G L B := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, leakyForcingStep_leakyForcingClosure G L B]
  ext v; simp [mem_leakyForcingClosure, hiter]

lemma Iso.image_leakyForcingClosure {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (L B : Set V) :
    e '' leakyForcingClosure G L B = leakyForcingClosure H (e '' L) (e '' B) := by
  have hiter : ∀ n,
      e '' ((leakyForcingStep G L)^[n] B) = (leakyForcingStep H (e '' L))^[n] (e '' B) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Iso.image_leakyForcingStep e, ih]
  simp [leakyForcingClosure_def, Set.image_iUnion, hiter]

/-- A vertex subset `B` is an **$\ell$-leaky forcing set** of `G` if for every finite leak set `L`
of cardinality at most `ℓ`, the leak-restricted closure `leakyForcingClosure G L B` covers all
vertices. -/
@[expose] def IsLeakyForcingSet (G : SimpleGraph V) (ℓ : ℕ) (B : Set V) : Prop :=
  ∀ L : Set V, L.Finite → L.ncard ≤ ℓ → leakyForcingClosure G L B = Set.univ

lemma isLeakyForcingSet_def (G : SimpleGraph V) (ℓ : ℕ) (B : Set V) :
    IsLeakyForcingSet G ℓ B =
      (∀ L : Set V, L.Finite → L.ncard ≤ ℓ → leakyForcingClosure G L B = Set.univ) := rfl

@[grind =]
lemma isLeakyForcingSet_iff (G : SimpleGraph V) (ℓ : ℕ) (B : Set V) :
    IsLeakyForcingSet G ℓ B ↔
      ∀ L : Set V, L.Finite → L.ncard ≤ ℓ → leakyForcingClosure G L B = Set.univ := Iff.rfl

/-- On a finite graph, `B` is an `ℓ`-leaky forcing set iff `leakyForcingClosure G L B = Set.univ`
for every subset `L` with `L.ncard ≤ ℓ`. -/
theorem isLeakyForcingSet_iff_ncard [Finite V] {G : SimpleGraph V} {ℓ : ℕ} {B : Set V} :
    IsLeakyForcingSet G ℓ B ↔ ∀ L : Set V, L.ncard ≤ ℓ → leakyForcingClosure G L B = Set.univ :=
  ⟨fun h L hL ↦ h L (Set.toFinite L) hL, fun h L _ hL ↦ h L hL⟩

/-- On a finite graph with `ℓ ≤ Nat.card V`, `B` is an `ℓ`-leaky forcing set iff
`leakyForcingClosure G L B = Set.univ` for every leak set `L` of exact cardinality `ℓ`. -/
theorem isLeakyForcingSet_iff_ncard_eq [Finite V] {G : SimpleGraph V} {ℓ : ℕ}
    (hℓ : ℓ ≤ Nat.card V) {B : Set V} :
    IsLeakyForcingSet G ℓ B ↔ ∀ L : Set V, L.ncard = ℓ → leakyForcingClosure G L B = Set.univ := by
  refine ⟨fun h L hL ↦ isLeakyForcingSet_iff_ncard.mp h L hL.le,
    fun h ↦ isLeakyForcingSet_iff_ncard.mpr fun L₀ hL₀ ↦ ?_⟩
  obtain ⟨L, hL₀L, _, hLcard⟩ := Set.exists_subsuperset_card_eq (Set.subset_univ L₀) hL₀
    (by simpa [Set.ncard_univ] using hℓ)
  exact Set.eq_univ_of_univ_subset (h L hLcard ▸ leakyForcingClosure_anti_leaks hL₀L)

/-- A `0`-leaky forcing set is equivalently a standard zero forcing set. -/
@[simp]
theorem isLeakyForcingSet_zero_iff {G : SimpleGraph V} {B : Set V} :
    IsLeakyForcingSet G 0 B ↔ G.IsZeroForcingSet B := by
  refine ⟨fun h ↦ ?_, fun h L hfin hL ↦ ?_⟩
  · have hemp := h ∅ Set.finite_empty (by simp)
    rwa [leakyForcingClosure_empty_leaks, ← isZeroForcingSet_iff] at hemp
  · have hLeq : L = ∅ := (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hL)
    simpa [hLeq, isZeroForcingSet_iff] using h

@[simp]
lemma isLeakyForcingSet_univ (G : SimpleGraph V) (ℓ : ℕ) :
    IsLeakyForcingSet G ℓ Set.univ :=
  fun L _ _ ↦ leakyForcingClosure_univ G L

lemma IsLeakyForcingSet.mono {G : SimpleGraph V} {ℓ : ℕ} {B C : Set V}
    (hB : IsLeakyForcingSet G ℓ B) (hBC : B ⊆ C) : IsLeakyForcingSet G ℓ C :=
  fun L hfin hL ↦ Set.eq_univ_of_univ_subset (hB L hfin hL ▸ leakyForcingClosure_mono hBC)

lemma IsLeakyForcingSet.anti_leaks {G : SimpleGraph V} {ℓ₁ ℓ₂ : ℕ} {B : Set V}
    (hℓ : ℓ₁ ≤ ℓ₂) (hB : IsLeakyForcingSet G ℓ₂ B) : IsLeakyForcingSet G ℓ₁ B :=
  fun L hfin hL ↦ hB L hfin (hL.trans hℓ)

lemma Iso.isLeakyForcingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ℓ : ℕ) (B : Set V) :
    IsLeakyForcingSet H ℓ (e '' B) ↔ IsLeakyForcingSet G ℓ B := by
  refine ⟨fun h L hfin hL ↦ ?_, fun h L' hfin' hL' ↦ ?_⟩
  · have himg := h (e '' L) (hfin.image e)
      (by rwa [Set.ncard_image_of_injective L e.injective])
    rw [← Iso.image_leakyForcingClosure e L B] at himg
    exact Set.eq_univ_iff_forall.mpr fun v ↦
      e.injective.mem_set_image.mp (himg ▸ Set.mem_univ (e v))
  · have hL : leakyForcingClosure G (e.symm '' L') B = Set.univ :=
      h (e.symm '' L') (hfin'.image e.symm)
        (by rwa [Set.ncard_image_of_injective L' e.symm.injective])
    have heL : e '' (e.symm '' L') = L' := by
      ext w; refine ⟨?_, fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
      rintro ⟨x, ⟨w', hw', rfl⟩, rfl⟩; simpa using hw'
    rw [← heL, ← Iso.image_leakyForcingClosure e, hL, Set.image_univ, e.surjective.range_eq]

/-- The **$\ell$-leaky forcing number** $Z_{(\ell)}(G)$ of a graph `G`: the minimum cardinality
of an `ℓ`-leaky forcing set in `G` (meaningful for `[Finite V]`, where `Set.ncard` agrees with
finite cardinality). -/
noncomputable def leakyForcingNumber (G : SimpleGraph V) (ℓ : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ B : Set V, IsLeakyForcingSet G ℓ B ∧ B.ncard = k}

lemma leakyForcingNumber_def (G : SimpleGraph V) (ℓ : ℕ) :
    leakyForcingNumber G ℓ =
      sInf {k : ℕ | ∃ B : Set V, IsLeakyForcingSet G ℓ B ∧ B.ncard = k} := by rfl

/-- Every graph admits an `ℓ`-leaky forcing set attaining
`PaperLib.SimpleGraph.leakyForcingNumber`. -/
theorem exists_isLeakyForcingSet_ncard_eq (G : SimpleGraph V) (ℓ : ℕ) :
    ∃ B : Set V, IsLeakyForcingSet G ℓ B ∧ B.ncard = leakyForcingNumber G ℓ :=
  Nat.sInf_mem (s := {k : ℕ | ∃ B : Set V, IsLeakyForcingSet G ℓ B ∧ B.ncard = k})
    ⟨Nat.card V, Set.univ, isLeakyForcingSet_univ G ℓ, Set.ncard_univ V⟩

lemma leakyForcingNumber_le_of_isLeakyForcingSet {G : SimpleGraph V} {ℓ : ℕ} {B : Set V}
    (hB : IsLeakyForcingSet G ℓ B) : leakyForcingNumber G ℓ ≤ B.ncard :=
  Nat.sInf_le ⟨B, hB, rfl⟩

lemma le_leakyForcingNumber_iff {G : SimpleGraph V} {ℓ k : ℕ} :
    k ≤ leakyForcingNumber G ℓ ↔ ∀ B : Set V, IsLeakyForcingSet G ℓ B → k ≤ B.ncard := by
  refine ⟨fun hk B hB ↦ hk.trans (leakyForcingNumber_le_of_isLeakyForcingSet hB), fun h ↦ ?_⟩
  obtain ⟨B, hB, hcard⟩ := exists_isLeakyForcingSet_ncard_eq G ℓ
  exact hcard ▸ h B hB

lemma leakyForcingNumber_le_natCard (G : SimpleGraph V) (ℓ : ℕ) :
    leakyForcingNumber G ℓ ≤ Nat.card V :=
  (leakyForcingNumber_le_of_isLeakyForcingSet (isLeakyForcingSet_univ G ℓ)).trans_eq
    (Set.ncard_univ V)

lemma leakyForcingNumber_le_card [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    leakyForcingNumber G ℓ ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using leakyForcingNumber_le_natCard G ℓ

/-- At zero leaks, the `0`-leaky forcing number equals the standard zero forcing number. -/
@[simp]
theorem leakyForcingNumber_zero (G : SimpleGraph V) :
    leakyForcingNumber G 0 = G.zeroForcingNumber := by
  rw [leakyForcingNumber_def, zeroForcingNumber_def]
  simp only [isLeakyForcingSet_zero_iff]

lemma Iso.leakyForcingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ℓ : ℕ) :
    leakyForcingNumber G ℓ = leakyForcingNumber H ℓ := by
  rw [leakyForcingNumber_def, leakyForcingNumber_def]; congr 1; ext k
  refine ⟨fun ⟨B, hB, hk⟩ ↦ ⟨e '' B, (Iso.isLeakyForcingSet_image_iff e ℓ B).mpr hB,
      by rw [Set.ncard_image_of_injective B e.injective, hk]⟩,
    fun ⟨C, hC, hk⟩ ↦ ⟨e.symm '' C, (Iso.isLeakyForcingSet_image_iff e.symm ℓ C).mpr hC,
      by rw [Set.ncard_image_of_injective C e.symm.injective, hk]⟩⟩

end LeakyForcing

/-! ### 2. Monotonicity and Low-Degree Containment -/

section MonotonicityAndLowDegree

variable {V : Type*}

/-- The `ℓ`-leaky forcing number `leakyForcingNumber G` is monotone in the leak parameter `ℓ`. -/
theorem leakyForcingNumber_mono (G : SimpleGraph V) : Monotone (leakyForcingNumber G) :=
  fun _ _ hℓ ↦ le_leakyForcingNumber_iff.mpr fun _ hB ↦
    leakyForcingNumber_le_of_isLeakyForcingSet (hB.anti_leaks hℓ)

/-- For every `ℓ : ℕ`, the standard zero forcing number is at most the `ℓ`-leaky forcing number. -/
theorem zeroForcingNumber_le_leakyForcingNumber (G : SimpleGraph V) (ℓ : ℕ) :
    G.zeroForcingNumber ≤ leakyForcingNumber G ℓ :=
  leakyForcingNumber_zero G ▸ leakyForcingNumber_mono G (Nat.zero_le ℓ)

/-- Every vertex whose open neighborhood is finite of cardinality at most `ℓ` must belong to every
`ℓ`-leaky forcing set of `G`. -/
theorem IsLeakyForcingSet.mem_of_ncard_neighborSet_le {G : SimpleGraph V} {ℓ : ℕ} {B : Set V}
    (hB : IsLeakyForcingSet G ℓ B) {v : V} (hfin : (G.neighborSet v).Finite)
    (hv : (G.neighborSet v).ncard ≤ ℓ) : v ∈ B := by
  by_contra hvB
  have huniv := hB (G.neighborSet v) hfin hv
  have hnot : ∀ n, v ∉ (leakyForcingStep G (G.neighborSet v))^[n] B := by
    intro n; induction n with
    | zero => exact hvB
    | succ n ih =>
      rw [Function.iterate_succ_apply', mem_leakyForcingStep]
      rintro (hmem | ⟨u, huL, hzf⟩)
      · exact ih hmem
      · exact huL ((G.zeroForces_iff _ u v).mp hzf).2.2.1.symm
  obtain ⟨n, hn⟩ := (mem_leakyForcingClosure G (G.neighborSet v) B v).mp (huniv ▸ Set.mem_univ v)
  exact hnot n hn

/-- On a finite graph, every vertex of degree at most `ℓ` belongs to every `ℓ`-leaky forcing set
of `G`. -/
theorem IsLeakyForcingSet.mem_of_degree_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {ℓ : ℕ} {B : Set V} (hB : IsLeakyForcingSet G ℓ B) {v : V} (hv : G.degree v ≤ ℓ) : v ∈ B := by
  refine hB.mem_of_ncard_neighborSet_le (Set.toFinite _) ?_
  rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
  exact hv

/-- On a finite graph, the number of vertices of degree at most `ℓ` bounds `leakyForcingNumber G ℓ`
from below. -/
theorem ncard_degree_le_le_leakyForcingNumber [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ℓ : ℕ) : {v : V | G.degree v ≤ ℓ}.ncard ≤ leakyForcingNumber G ℓ :=
  le_leakyForcingNumber_iff.mpr fun B hB ↦
    Set.ncard_le_ncard (fun _ hv ↦ hB.mem_of_degree_le hv) (Set.toFinite B)

/-- If every vertex of a finite graph `G` has degree at most `ℓ`, then `Set.univ` is the unique
`ℓ`-leaky forcing set of `G`. -/
theorem isLeakyForcingSet_iff_eq_univ_of_forall_degree_le {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {ℓ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ ℓ) {B : Set V} :
    IsLeakyForcingSet G ℓ B ↔ B = Set.univ :=
  ⟨fun hB ↦ Set.eq_univ_iff_forall.mpr fun v ↦ hB.mem_of_degree_le (hdeg v),
    fun h ↦ h ▸ isLeakyForcingSet_univ G ℓ⟩

/-- If every vertex of a finite graph `G` has degree at most `ℓ`, then
$Z_{(\ell)}(G) = |V(G)|$. -/
theorem leakyForcingNumber_eq_card_of_forall_degree_le {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {ℓ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ ℓ) :
    leakyForcingNumber G ℓ = Fintype.card V := by
  refine le_antisymm (leakyForcingNumber_le_card G ℓ)
    (le_leakyForcingNumber_iff.mpr fun B hB ↦ ?_)
  rw [(isLeakyForcingSet_iff_eq_univ_of_forall_degree_le hdeg).mp hB, Set.ncard_univ,
    Nat.card_eq_fintype_card]

end MonotonicityAndLowDegree

/-! ### 3. $\ell$-Leaky Forts and Fort-Hitting Duality -/

section LeakyForts

open scoped Function

variable {V W : Type*}

/-- The **leaky fort boundary** of a vertex subset `S` in `G`: the set of vertices outside `S`
that have a unique neighbor inside `S`. -/
def leakyFortBoundary (G : SimpleGraph V) (S : Set V) : Set V :=
  {v ∈ Sᶜ | ∃! w, G.Adj v w ∧ w ∈ S}

lemma leakyFortBoundary_def (G : SimpleGraph V) (S : Set V) :
    leakyFortBoundary G S = {v ∈ Sᶜ | ∃! w, G.Adj v w ∧ w ∈ S} := by rfl

@[grind =]
lemma mem_leakyFortBoundary_iff (G : SimpleGraph V) (S : Set V) (v : V) :
    v ∈ leakyFortBoundary G S ↔ v ∉ S ∧ ∃! w, G.Adj v w ∧ w ∈ S := by
  simp [leakyFortBoundary_def]

/-- Membership in `leakyFortBoundary G S` characterized via `(G.neighborSet v ∩ S).ncard = 1`. -/
theorem mem_leakyFortBoundary_iff_ncard {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ leakyFortBoundary G S ↔ v ∉ S ∧ (G.neighborSet v ∩ S).ncard = 1 := by
  rw [mem_leakyFortBoundary_iff, Set.ncard_eq_one]
  refine and_congr_right fun _ ↦ ⟨fun ⟨w, ⟨hadj, hwS⟩, huniq⟩ ↦ ⟨w, Set.ext fun z ↦ ?_⟩,
    fun ⟨w, heq⟩ ↦ ?_⟩
  · simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨fun ⟨haz, hzS⟩ ↦ huniq z ⟨haz, hzS⟩, fun h ↦ h ▸ ⟨hadj, hwS⟩⟩
  · have hwmem : w ∈ G.neighborSet v ∩ S := heq.symm ▸ Set.mem_singleton w
    exact ⟨w, ⟨hwmem.1, hwmem.2⟩, fun z ⟨haz, hzS⟩ ↦
      Set.mem_singleton_iff.mp (heq ▸ ⟨haz, hzS⟩)⟩

/-- Set-level characterization of `leakyFortBoundary G S` via unit neighborhood intersection
cardinality. -/
theorem leakyFortBoundary_eq_ncard (G : SimpleGraph V) (S : Set V) :
    leakyFortBoundary G S = {v ∈ Sᶜ | (G.neighborSet v ∩ S).ncard = 1} := by
  ext v
  simpa [Set.mem_compl_iff] using mem_leakyFortBoundary_iff_ncard (S := S) (v := v)

@[simp]
lemma leakyFortBoundary_empty (G : SimpleGraph V) : leakyFortBoundary G ∅ = ∅ := by
  ext v; simp [mem_leakyFortBoundary_iff]

@[simp]
lemma leakyFortBoundary_univ (G : SimpleGraph V) : leakyFortBoundary G Set.univ = ∅ := by
  ext v; simp [mem_leakyFortBoundary_iff]

@[simp]
lemma leakyFortBoundary_singleton (G : SimpleGraph V) (v : V) :
    leakyFortBoundary G {v} = G.neighborSet v := by
  ext u
  simp only [mem_leakyFortBoundary_iff, Set.mem_singleton_iff, mem_neighborSet]
  refine ⟨fun ⟨_, w, ⟨hadj, hw⟩, _⟩ ↦ hw ▸ hadj.symm,
    fun hadj ↦ ⟨(G.ne_of_adj hadj).symm, v, ⟨hadj.symm, rfl⟩, fun _ ⟨_, hw⟩ ↦ hw⟩⟩

/-- Graph isomorphisms commute with `PaperLib.SimpleGraph.leakyFortBoundary` under direct image. -/
lemma Iso.image_leakyFortBoundary {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    e '' leakyFortBoundary G S = leakyFortBoundary H (e '' S) := by
  ext u'; obtain ⟨u, rfl⟩ := e.surjective u'
  simp only [e.injective.mem_set_image, mem_leakyFortBoundary_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨w, ⟨hadj, hwS⟩, huniq⟩ ↦ ?_,
    fun ⟨w', ⟨hadj', hw'S⟩, huniq'⟩ ↦ ?_⟩
  · refine ⟨e w, ⟨e.map_adj_iff.mpr hadj, e.injective.mem_set_image.mpr hwS⟩,
      fun z' ⟨haz', hz'S⟩ ↦ ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective z'
    exact congrArg e (huniq z ⟨e.map_adj_iff.mp haz', e.injective.mem_set_image.mp hz'S⟩)
  · obtain ⟨w, rfl⟩ := e.surjective w'
    refine ⟨w, ⟨e.map_adj_iff.mp hadj', e.injective.mem_set_image.mp hw'S⟩, fun z ⟨haz, hzS⟩ ↦ ?_⟩
    exact e.injective (huniq' (e z) ⟨e.map_adj_iff.mpr haz, e.injective.mem_set_image.mpr hzS⟩)

/-- A nonempty vertex subset `S` of `G` is an **$\ell$-leaky fort** if its leaky fort boundary
`leakyFortBoundary G S` is finite and has cardinality at most `ℓ`. -/
@[expose] def IsLeakyFort (G : SimpleGraph V) (ℓ : ℕ) (S : Set V) : Prop :=
  S.Nonempty ∧ (leakyFortBoundary G S).Finite ∧ (leakyFortBoundary G S).ncard ≤ ℓ

lemma isLeakyFort_def (G : SimpleGraph V) (ℓ : ℕ) (S : Set V) :
    IsLeakyFort G ℓ S =
      (S.Nonempty ∧ (leakyFortBoundary G S).Finite ∧ (leakyFortBoundary G S).ncard ≤ ℓ) := rfl

@[grind =]
lemma isLeakyFort_iff (G : SimpleGraph V) (ℓ : ℕ) (S : Set V) :
    IsLeakyFort G ℓ S ↔
      S.Nonempty ∧ (leakyFortBoundary G S).Finite ∧ (leakyFortBoundary G S).ncard ≤ ℓ := Iff.rfl

/-- On a finite graph, `S` is an `ℓ`-leaky fort iff `S` is nonempty and at most `ℓ` vertices
outside `S` have a unique neighbor in `S`. -/
theorem isLeakyFort_iff_ncard [Finite V] {G : SimpleGraph V} {ℓ : ℕ} {S : Set V} :
    IsLeakyFort G ℓ S ↔ S.Nonempty ∧ {v ∈ Sᶜ | (G.neighborSet v ∩ S).ncard = 1}.ncard ≤ ℓ := by
  rw [isLeakyFort_iff, leakyFortBoundary_eq_ncard G S]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨Set.toFinite _, h⟩⟩

/-- Existential leak-set characterization of `PaperLib.SimpleGraph.IsLeakyFort`. -/
theorem isLeakyFort_iff_exists_leaks {G : SimpleGraph V} {ℓ : ℕ} {S : Set V} :
    IsLeakyFort G ℓ S ↔
      S.Nonempty ∧ ∃ L : Set V, L ⊆ Sᶜ ∧ L.Finite ∧ L.ncard ≤ ℓ ∧
        ∀ x ∈ Sᶜ \ L, ¬ (∃! w, G.Adj x w ∧ w ∈ S) := by
  refine ⟨fun ⟨hSne, hfin, hcard⟩ ↦ ⟨hSne, leakyFortBoundary G S,
      fun x hx ↦ ((mem_leakyFortBoundary_iff G S x).mp hx).1, hfin, hcard,
      fun x hx huniq ↦ hx.2 ((mem_leakyFortBoundary_iff G S x).mpr ⟨hx.1, huniq⟩)⟩,
    fun ⟨hSne, L, _, hLfin, hLcard, hno⟩ ↦ ?_⟩
  have hsub : leakyFortBoundary G S ⊆ L := fun x hx ↦ by_contra fun hxL ↦
    let ⟨hxS, huniq⟩ := (mem_leakyFortBoundary_iff G S x).mp hx; hno x ⟨hxS, hxL⟩ huniq
  exact ⟨hSne, hLfin.subset hsub, (Set.ncard_le_ncard hsub hLfin).trans hLcard⟩

/-- On a finite graph, `S` is an `ℓ`-leaky fort iff `S` is nonempty and there is `L ⊆ Sᶜ` with
`L.ncard ≤ ℓ` such that every `x ∈ Sᶜ \ L` has `0` or at least `2` neighbors in `S`. -/
theorem isLeakyFort_iff_exists_leaks_ncard [Finite V] {G : SimpleGraph V} {ℓ : ℕ} {S : Set V} :
    IsLeakyFort G ℓ S ↔
      S.Nonempty ∧ ∃ L ⊆ Sᶜ, L.ncard ≤ ℓ ∧
        ∀ x ∈ Sᶜ \ L, G.neighborSet x ∩ S = ∅ ∨ 2 ≤ (G.neighborSet x ∩ S).ncard := by
  rw [isLeakyFort_iff_exists_leaks]
  refine and_congr_right fun _ ↦ exists_congr fun L ↦ and_congr_right fun _ ↦
    ⟨fun ⟨_, hcard, hno⟩ ↦ ⟨hcard, fun x hx ↦ ?_⟩,
      fun ⟨hcard, htwo⟩ ↦ ⟨Set.toFinite L, hcard, fun x hx huniq ↦ ?_⟩⟩
  · have hne1 : (G.neighborSet x ∩ S).ncard ≠ 1 := fun h1 ↦ hno x hx
      ((mem_leakyFortBoundary_iff G S x).mp
        ((mem_leakyFortBoundary_iff_ncard (S := S) (v := x)).mpr ⟨hx.1, h1⟩)).2
    rcases Nat.eq_zero_or_pos (G.neighborSet x ∩ S).ncard with h0 | _
    · exact Or.inl ((Set.ncard_eq_zero (Set.toFinite _)).mp h0)
    · exact Or.inr (by omega)
  · have h1 : (G.neighborSet x ∩ S).ncard = 1 := ((mem_leakyFortBoundary_iff_ncard
      (S := S) (v := x)).mp ((mem_leakyFortBoundary_iff G S x).mpr ⟨hx.1, huniq⟩)).2
    rcases htwo x hx with hemp | h2 <;> [simp [hemp] at h1; omega]

@[simp]
lemma not_isLeakyFort_empty (G : SimpleGraph V) (ℓ : ℕ) : ¬ IsLeakyFort G ℓ ∅ :=
  fun h ↦ Set.not_nonempty_empty h.1

lemma IsLeakyFort.mono_leaks {G : SimpleGraph V} {ℓ₁ ℓ₂ : ℕ} {S : Set V}
    (hℓ : ℓ₁ ≤ ℓ₂) (hS : IsLeakyFort G ℓ₁ S) : IsLeakyFort G ℓ₂ S :=
  ⟨hS.1, hS.2.1, hS.2.2.trans hℓ⟩

lemma Iso.isLeakyFort_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ℓ : ℕ) (S : Set V) :
    IsLeakyFort H ℓ (e '' S) ↔ IsLeakyFort G ℓ S := by
  rw [isLeakyFort_iff, isLeakyFort_iff, ← Iso.image_leakyFortBoundary e S, Set.image_nonempty,
    Set.finite_image_iff e.injective.injOn, Set.ncard_image_of_injective _ e.injective]

/-- A subset `S` is a `0`-leaky fort of `G` if and only if its complement `Sᶜ` is a proper stalled
zero forcing set of `G`. -/
theorem isLeakyFort_zero_iff_isProperStalledZeroForcingSet_compl {G : SimpleGraph V} {S : Set V} :
    IsLeakyFort G 0 S ↔ G.IsProperStalledZeroForcingSet Sᶜ := by
  rw [isLeakyFort_iff, isProperStalledZeroForcingSet_iff,
    isStalledZeroForcingSet_iff_forall_not_zeroForces]
  refine and_congr ⟨fun ⟨v, hv⟩ h ↦ (h ▸ Set.mem_univ v : v ∈ Sᶜ) hv,
    fun h ↦ Set.ne_empty_iff_nonempty.mp fun hemp ↦ h (by simp [hemp])⟩ ⟨?_, ?_⟩
  · rintro ⟨hfin, hle⟩ u v hf
    have hemp : leakyFortBoundary G S = ∅ := (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hle)
    obtain ⟨hu, hv, hadj, huniq⟩ := (G.zeroForces_iff Sᶜ u v).mp hf
    have huB : u ∈ leakyFortBoundary G S := (mem_leakyFortBoundary_iff G S u).mpr
      ⟨hu, v, ⟨hadj, not_not.mp hv⟩, fun w ⟨haw, hwS⟩ ↦ huniq w haw (not_not.mpr hwS)⟩
    rw [hemp] at huB
    exact huB
  · intro hno
    have hemp : leakyFortBoundary G S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
      obtain ⟨huS, v, ⟨hadj, hvS⟩, huniq⟩ := (mem_leakyFortBoundary_iff G S u).mp hu
      exact hno u v ((G.zeroForces_iff Sᶜ u v).mpr
        ⟨huS, not_not.mpr hvS, hadj, fun w haw hwSc ↦ huniq w ⟨haw, not_not.mp hwSc⟩⟩)
    rw [hemp]
    exact ⟨Set.finite_empty, by simp⟩

/-- Every singleton `{v}` whose vertex has degree at most `ℓ` in a finite graph is an `ℓ`-leaky
fort. -/
theorem isLeakyFort_singleton_of_degree_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {ℓ : ℕ} {v : V} (hv : G.degree v ≤ ℓ) : IsLeakyFort G ℓ {v} := by
  refine ⟨Set.singleton_nonempty v, Set.toFinite _, ?_⟩
  rw [leakyFortBoundary_singleton, ← coe_neighborFinset, Set.ncard_coe_finset,
    card_neighborFinset_eq_degree]
  exact hv

/-- On a finite graph, `{v}` is an `ℓ`-leaky fort iff `G.degree v ≤ ℓ`. -/
theorem isLeakyFort_singleton_iff_degree_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {ℓ : ℕ} {v : V} : IsLeakyFort G ℓ {v} ↔ G.degree v ≤ ℓ :=
  ⟨fun h ↦ by simpa [leakyFortBoundary_singleton, ← coe_neighborFinset,
    card_neighborFinset_eq_degree] using h.2.2, isLeakyFort_singleton_of_degree_le⟩

/-- **Leaky fort-hitting duality**: on a finite graph `G`, a vertex subset `B` is an `ℓ`-leaky
forcing set if and only if `B` intersects every `ℓ`-leaky fort of `G`. -/
theorem isLeakyForcingSet_iff_inter_isLeakyFort [Finite V] {G : SimpleGraph V} {ℓ : ℕ}
    {B : Set V} :
    IsLeakyForcingSet G ℓ B ↔ ∀ S : Set V, IsLeakyFort G ℓ S → (B ∩ S).Nonempty := by
  refine ⟨fun hB S ⟨hSne, hSfin, hScard⟩ ↦ ?_,
    fun hfort ↦ isLeakyForcingSet_iff_ncard.mpr fun L hL ↦ ?_⟩
  · by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hBS : B ⊆ Sᶜ := fun x hxB hxS ↦ Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxB, hxS⟩
    have hiter : ∀ n, (leakyForcingStep G (leakyFortBoundary G S))^[n] B ⊆ Sᶜ := by
      intro n; induction n with
      | zero => exact hBS
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        intro w hw
        rcases (mem_leakyForcingStep G _ _ w).mp hw with hwC | ⟨u, huL, hzf⟩
        · exact ih hwC
        · obtain ⟨huC, _, hadj, huniq⟩ := (G.zeroForces_iff _ u w).mp hzf
          by_contra hwSc
          exact huL ((mem_leakyFortBoundary_iff G S u).mpr
            ⟨ih huC, w, ⟨hadj, not_not.mp hwSc⟩,
              fun z ⟨haz, hzS⟩ ↦ huniq z haz fun hzC ↦ ih hzC hzS⟩)
    have hsub : leakyForcingClosure G (leakyFortBoundary G S) B ⊆ Sᶜ := Set.iUnion_subset hiter
    rw [hB _ hSfin hScard] at hsub
    obtain ⟨v, hvS⟩ := hSne
    exact hsub (Set.mem_univ v) hvS
  · set C := leakyForcingClosure G L B
    by_contra hC
    have hSne : Cᶜ.Nonempty := Set.nonempty_compl.mpr hC
    have hbnd : leakyFortBoundary G Cᶜ ⊆ L := by
      intro u hu
      obtain ⟨huCc, v, ⟨hadj, hvCc⟩, huniq⟩ := (mem_leakyFortBoundary_iff G Cᶜ u).mp hu
      by_contra huL
      have hstep : v ∈ leakyForcingStep G L C :=
        (mem_leakyForcingStep G L C v).mpr (Or.inr ⟨u, huL,
          (G.zeroForces_iff C u v).mpr ⟨not_not.mp huCc, hvCc, hadj,
            fun w haw hwC ↦ huniq w ⟨haw, hwC⟩⟩⟩)
      rw [leakyForcingStep_leakyForcingClosure G L B] at hstep
      exact hvCc hstep
    have hfortC : IsLeakyFort G ℓ Cᶜ :=
      ⟨hSne, Set.toFinite _, (Set.ncard_le_ncard hbnd (Set.toFinite L)).trans hL⟩
    obtain ⟨x, hxB, hxCc⟩ := hfort Cᶜ hfortC
    exact hxCc (subset_leakyForcingClosure G L B hxB)

/-- Transversal optimization identity: `leakyForcingNumber G ℓ` is the minimum size of a set
hitting every `ℓ`-leaky fort of `G`. -/
theorem leakyForcingNumber_eq_sInf_inter_isLeakyFort [Finite V] (G : SimpleGraph V) (ℓ : ℕ) :
    leakyForcingNumber G ℓ = sInf {k : ℕ | ∃ B : Set V,
      (∀ S : Set V, IsLeakyFort G ℓ S → (B ∩ S).Nonempty) ∧ B.ncard = k} := by
  rw [leakyForcingNumber_def]; congr 1; ext k
  exact exists_congr fun B ↦ and_congr_left fun _ ↦ isLeakyForcingSet_iff_inter_isLeakyFort

/-- Packing lower bound: any pairwise disjoint family of `ℓ`-leaky forts in a finite graph has
cardinality at most `leakyForcingNumber G ℓ`. -/
theorem card_le_leakyForcingNumber_of_pairwise_disjoint_isLeakyFort [Finite V] {ι : Type*}
    [Fintype ι] {G : SimpleGraph V} {ℓ : ℕ} {F : ι → Set V}
    (hfort : ∀ i, IsLeakyFort G ℓ (F i)) (hdisj : Pairwise (Disjoint on F)) :
    Fintype.card ι ≤ leakyForcingNumber G ℓ := by
  obtain ⟨B, hB, hBcard⟩ := exists_isLeakyForcingSet_ncard_eq G ℓ
  have hinter : ∀ i : ι, (B ∩ F i).Nonempty :=
    fun i ↦ isLeakyForcingSet_iff_inter_isLeakyFort.mp hB (F i) (hfort i)
  let g : ι → B := fun i ↦ ⟨(hinter i).some, (hinter i).some_mem.1⟩
  have hg_inj : Function.Injective g := fun i j hij ↦ by_contra fun hne ↦ by
    have hval : (hinter i).some = (hinter j).some := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hdisj hne) (hval ▸ (hinter i).some_mem.2) (hinter j).some_mem.2
  simpa [Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hBcard] using
    Nat.card_le_card_of_injective g hg_inj

end LeakyForts

/-! ### 4. One-Leaky Two-Forces Characterization -/

section OriginatingForces

variable {V W : Type*}

private lemma ZeroForces.mono_of_notMem {G : SimpleGraph V} {B C : Set V} {u v : V}
    (hf : G.ZeroForces B u v) (hBC : B ⊆ C) (hvC : v ∉ C) : G.ZeroForces C u v := by
  obtain ⟨hu, _, hadj, huniq⟩ := (G.zeroForces_iff B u v).mp hf
  exact (G.zeroForces_iff C u v).mpr
    ⟨hBC hu, hvC, hadj, fun w haw hwC ↦ huniq w haw fun hwB ↦ hwC (hBC hwB)⟩

private lemma IsForcingSeq.append_seq {G : SimpleGraph V} {B : Set V} {L₁ L₂ : List (V × V)}
    (h₁ : G.IsForcingSeq B L₁) (h₂ : G.IsForcingSeq (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂) :
    G.IsForcingSeq B (L₁ ++ L₂) := by
  rw [isForcingSeq_iff] at h₁ h₂ ⊢
  intro i; by_cases hi : i.val < L₁.length
  · rw [show forcingPrefix B (L₁ ++ L₂) i.val = forcingPrefix B L₁ i.val by
      ext v; simp [mem_forcingPrefix, List.take_append_of_le_length hi.le]]
    simpa [List.getElem_append_left hi] using h₁ ⟨i.val, hi⟩
  · have hlen : i.val < L₁.length + L₂.length := List.length_append ▸ i.isLt
    rw [show forcingPrefix B (L₁ ++ L₂) i.val =
        forcingPrefix (B ∪ {v | v ∈ L₁.map Prod.snd}) L₂ (i.val - L₁.length) by
      ext v; simp only [mem_forcingPrefix, List.take_append,
        List.take_of_length_le (Nat.le_of_not_lt hi), List.map_append, List.mem_append,
        Set.mem_union, Set.mem_ofPred_eq]; tauto]
    simpa [List.getElem_append_right (Nat.le_of_not_lt hi)] using h₂ ⟨i.val - L₁.length, by omega⟩

/-- Every vertex forced along an `L`-avoiding forcing sequence from `B` belongs to
`leakyForcingClosure G L B`. -/
theorem IsForcingSeq.subset_leakyForcingClosure {G : SimpleGraph V} {L B : Set V}
    {M : List (V × V)} (hM : G.IsForcingSeq B M) (hL : ∀ p ∈ M, p.1 ∉ L) :
    B ∪ {v | v ∈ M.map Prod.snd} ⊆ leakyForcingClosure G L B := by
  have hstep : ∀ k ≤ M.length, forcingPrefix B M k ⊆ (leakyForcingStep G L)^[k] B := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < M.length := hk
      rw [show forcingPrefix B M (k + 1) = insert M[k].2 (forcingPrefix B M k) by
        ext v; simp only [mem_forcingPrefix, List.take_succ_eq_append_getElem hklt,
          List.map_append, List.map_singleton, List.mem_append, List.mem_singleton,
          Set.mem_insert_iff]; tauto,
        Function.iterate_succ_apply']
      have hlk : LeakyForces G L (forcingPrefix B M k) M[k].1 M[k].2 :=
        ⟨hL M[k] (List.getElem_mem hklt), (G.isForcingSeq_iff B M).mp hM ⟨k, hklt⟩⟩
      exact Set.insert_subset (leakyForcingStep_mono (ih hklt.le) (Or.inr ⟨M[k].1, hlk⟩))
        ((ih hklt.le).trans (subset_leakyForcingStep G L _))
  rw [← forcingPrefix_of_length_le B M le_rfl]
  exact (hstep M.length le_rfl).trans
    (Set.subset_iUnion (fun n ↦ (leakyForcingStep G L)^[n] B) M.length)

private lemma exists_isForcingSeq_leakyForcingStep [Finite V] (G : SimpleGraph V)
    (L C : Set V) :
    ∃ M : List (V × V), G.IsForcingSeq C M ∧ (∀ p ∈ M, p.1 ∉ L) ∧
      C ∪ {v | v ∈ M.map Prod.snd} = leakyForcingStep G L C := by
  classical
  let D : Set V := leakyForcingStep G L C \ C
  let l : List V := (Set.toFinite D).toFinset.toList
  have hlnodup : l.Nodup := Finset.nodup_toList _
  have hlmem : ∀ v, v ∈ l ↔ v ∈ D := fun v ↦ by simp [l]
  have hforce : ∀ v ∈ D, ∃ u, LeakyForces G L C u v :=
    fun v ⟨hs, hC⟩ ↦ ((mem_leakyForcingStep G L C v).mp hs).resolve_left hC
  let f : V → V := fun v ↦ if hv : v ∈ D then Classical.choose (hforce v hv) else v
  let M : List (V × V) := l.map fun v ↦ (f v, v)
  have hmap : M.map Prod.snd = l := by simp [M, Function.comp_def]
  refine ⟨M, (G.isForcingSeq_iff C M).mpr fun i ↦ ?_, ?_, ?_⟩
  · have hi : i.val < l.length := by simpa [M] using i.isLt
    have hli : l[i.val] ∈ D := (hlmem _).mp (List.getElem_mem hi)
    have hlf : LeakyForces G L C (f l[i.val]) l[i.val] := by
      simpa [f, hli] using Classical.choose_spec (hforce l[i.val] hli)
    have hsubC : C ⊆ forcingPrefix C M i.val :=
        fun _ h ↦ (mem_forcingPrefix C M i.val _).mpr (Or.inl h)
    have hnotmem : l[i.val] ∉ forcingPrefix C M i.val := by
      intro hmem
      rcases (mem_forcingPrefix C M i.val l[i.val]).mp hmem with hC | htake
      · exact hli.2 hC
      · simp only [M, List.map_take, List.map_map, Function.comp_def, List.map_id'] at htake
        obtain ⟨j, hj, hjeq⟩ := List.mem_take_iff_getElem.mp htake
        have hji : j = i.val := Fin.val_eq_of_eq <| (List.nodup_iff_injective_getElem.mp hlnodup)
          (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i.val, hi⟩) hjeq
        omega
    simpa [M, List.getElem_map] using ZeroForces.mono_of_notMem hlf.zeroForces hsubC hnotmem
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    have hvD : v ∈ D := (hlmem v).mp hv
    have hlf : LeakyForces G L C (f v) v := by
      simpa [f, hvD] using Classical.choose_spec (hforce v hvD)
    exact hlf.not_mem_leaks
  · ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, hmap, hlmem, D, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hvC ↦ subset_leakyForcingStep G L C hvC) (fun hvD ↦ hvD.1),
      fun hv ↦ by by_cases hvC : v ∈ C <;> simp [hv, hvC]⟩

/-- On a finite graph, `leakyForcingClosure G L B` is realized by a sequential forcing chain from
`B` whose forcing vertices avoid `L`. -/
theorem exists_isForcingSeq_leakyForcingClosure [Finite V] (G : SimpleGraph V) (L B : Set V) :
    ∃ M : List (V × V), G.IsForcingSeq B M ∧ (∀ p ∈ M, p.1 ∉ L) ∧
      B ∪ {v | v ∈ M.map Prod.snd} = leakyForcingClosure G L B := by
  have hiter : ∀ n, ∃ M : List (V × V), G.IsForcingSeq B M ∧ (∀ p ∈ M, p.1 ∉ L) ∧
      B ∪ {v | v ∈ M.map Prod.snd} = (leakyForcingStep G L)^[n] B := by
    intro n; induction n with
    | zero => exact ⟨[], G.isForcingSeq_nil B, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨M₁, hM₁, hL₁, heq₁⟩ := ih
      obtain ⟨M₂, hM₂, hL₂, heq₂⟩ :=
        exists_isForcingSeq_leakyForcingStep G L ((leakyForcingStep G L)^[n] B)
      refine ⟨M₁ ++ M₂, IsForcingSeq.append_seq hM₁ (heq₁.symm ▸ hM₂),
        fun p hp ↦ (List.mem_append.mp hp).elim (hL₁ p) (hL₂ p), ?_⟩
      rw [Function.iterate_succ_apply', ← heq₂, ← heq₁]; ext v; simp [or_assoc]
  obtain ⟨M, hM, hLM, heq⟩ := hiter (Nat.card V)
  rw [leakyForcingStep_iterate_natCard_eq_leakyForcingClosure G L B] at heq
  exact ⟨M, hM, hLM, heq⟩

/-- On a finite graph, `leakyForcingClosure G L B = Set.univ` iff there exists an `L`-avoiding
forcing chain from `B` of exact length `Nat.card V - B.ncard` covering `Set.univ`. -/
theorem leakyForcingClosure_eq_univ_iff_exists_isForcingSeq [Finite V] {G : SimpleGraph V}
    {L B : Set V} :
    leakyForcingClosure G L B = Set.univ ↔
      ∃ M : List (V × V), G.IsForcingSeq B M ∧ (∀ p ∈ M, p.1 ∉ L) ∧
        B ∪ {v | v ∈ M.map Prod.snd} = Set.univ ∧ M.length = Nat.card V - B.ncard := by
  refine ⟨fun huniv ↦ ?_, fun ⟨M, hM, hLM, huniv, _⟩ ↦
    Set.eq_univ_of_univ_subset (huniv ▸ IsForcingSeq.subset_leakyForcingClosure hM hLM)⟩
  obtain ⟨M, hM, hLM, heq⟩ := exists_isForcingSeq_leakyForcingClosure G L B
  rw [huniv] at heq; classical
  have hTcard : ({v | v ∈ M.map Prod.snd} : Set V).ncard = M.length := by
    rw [show ({v | v ∈ M.map Prod.snd} : Set V) = ((M.map Prod.snd).toFinset : Set V) by
      ext; simp, Set.ncard_coe_finset, List.toFinset_card_of_nodup hM.nodup_map_snd,
      List.length_map]
  have hsum := Set.ncard_union_eq hM.disjoint_targets (Set.toFinite B) (Set.toFinite _)
  rw [heq, Set.ncard_univ, hTcard] at hsum; exact ⟨M, hM, hLM, heq, by omega⟩

/-- Ordered pair `(u, v)` is an **originating force** from `B` in `G` if `(u, v)` occurs as a step
in some sequential forcing chain `M` starting from `B`. -/
@[expose] def IsOriginatingForce (G : SimpleGraph V) (B : Set V) (u v : V) : Prop :=
  ∃ M : List (V × V), G.IsForcingSeq B M ∧ (u, v) ∈ M

lemma isOriginatingForce_def (G : SimpleGraph V) (B : Set V) (u v : V) :
    IsOriginatingForce G B u v = ∃ M : List (V × V), G.IsForcingSeq B M ∧ (u, v) ∈ M := rfl

@[grind =]
lemma isOriginatingForce_iff (G : SimpleGraph V) (B : Set V) (u v : V) :
    IsOriginatingForce G B u v ↔ ∃ M : List (V × V), G.IsForcingSeq B M ∧ (u, v) ∈ M := Iff.rfl

private lemma Iso.isOriginatingForce_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {B : Set V} {u v : V} (h : IsOriginatingForce G B u v) :
    IsOriginatingForce H (e '' B) (e u) (e v) := by
  obtain ⟨M, hM, hmem⟩ := h
  refine ⟨M.map (Prod.map e e), (H.isForcingSeq_iff _ _).mpr fun i ↦ ?_,
    List.mem_map_of_mem (f := Prod.map e e) hmem⟩
  have hi : i.val < M.length := by simpa using i.isLt
  have hmap_take :
      ((M.map (Prod.map e e)).take i.val).map Prod.snd = ((M.take i.val).map Prod.snd).map e := by
    rw [← List.map_take, List.map_map, List.map_map]; rfl
  have hpref : forcingPrefix (e '' B) (M.map (Prod.map e e)) i.val =
      e '' forcingPrefix B M i.val := by
    ext w'; simp only [mem_forcingPrefix, hmap_take, Set.mem_image]
    rw [List.mem_map]
    exact ⟨fun h ↦ h.elim (fun ⟨x, hx, he⟩ ↦ ⟨x, Or.inl hx, he⟩)
        (fun ⟨x, hx, he⟩ ↦ ⟨x, Or.inr hx, he⟩),
      fun ⟨x, hx, he⟩ ↦ hx.elim (fun hxB ↦ Or.inl ⟨x, hxB, he⟩)
        (fun hxt ↦ Or.inr ⟨x, hxt, he⟩)⟩
  rw [hpref, show (M.map (Prod.map e e))[i] = (e M[i.val].1, e M[i.val].2) by simp; rfl]
  exact (e.zeroForces_iff (forcingPrefix B M i.val) M[i.val].1 M[i.val].2).mpr
    ((G.isForcingSeq_iff B M).mp hM ⟨i.val, hi⟩)

lemma Iso.isOriginatingForce_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (B : Set V) (u v : V) :
    IsOriginatingForce H (e '' B) (e u) (e v) ↔ IsOriginatingForce G B u v := by
  refine ⟨fun h ↦ ?_, Iso.isOriginatingForce_map e⟩
  have hsymm := Iso.isOriginatingForce_map e.symm h
  have heB : e.symm '' (e '' B) = B := by ext x; simp [Set.mem_image]
  simpa [heB] using hsymm

lemma IsOriginatingForce.not_mem {G : SimpleGraph V} {B : Set V} {u v : V}
    (h : IsOriginatingForce G B u v) : v ∉ B := by
  obtain ⟨M, hM, hmem⟩ := h; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  have hzf := (G.zeroForces_iff _ _ _).mp ((G.isForcingSeq_iff B M).mp hM ⟨i, hi⟩)
  exact fun hvB ↦ hzf.2.1 (heq.symm ▸ (mem_forcingPrefix B M i v).mpr (Or.inl hvB))

lemma IsOriginatingForce.adj {G : SimpleGraph V} {B : Set V} {u v : V}
    (h : IsOriginatingForce G B u v) : G.Adj u v := by
  obtain ⟨M, hM, hmem⟩ := h; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  simpa [heq] using ((G.zeroForces_iff _ _ _).mp ((G.isForcingSeq_iff B M).mp hM ⟨i, hi⟩)).2.2.1

private lemma exists_le_zeroForces_closure_mem_leaks [Finite V] {G : SimpleGraph V}
    {L B : Set V} {M : List (V × V)} (hM : G.IsForcingSeq B M) {k : ℕ} (hk : k < M.length)
    (hkC : M[k].2 ∉ leakyForcingClosure G L B) :
    ∃ (j : ℕ) (hj : j < M.length), j ≤ k ∧ M[j].2 ∉ leakyForcingClosure G L B ∧
      G.ZeroForces (leakyForcingClosure G L B) M[j].1 M[j].2 ∧ M[j].1 ∈ L := by
  classical
  set C := leakyForcingClosure G L B
  have hex : ∃ m, ∃ hm : m < M.length, M[m].2 ∉ C := ⟨k, hk, hkC⟩
  let j := Nat.find hex
  obtain ⟨hj, hjC⟩ := Nat.find_spec hex
  have hpref : forcingPrefix B M j ⊆ C := fun z hz ↦ by
    rcases (mem_forcingPrefix B M j z).mp hz with hzB | htake
    · exact subset_leakyForcingClosure G L B hzB
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp htake
      obtain ⟨m, hm, rfl⟩ := List.mem_take_iff_getElem.mp hp
      obtain ⟨hmj, hmM⟩ := lt_min_iff.mp hm
      by_contra hmC; exact Nat.find_min hex hmj ⟨hmM, hmC⟩
  have hzfC : G.ZeroForces C M[j].1 M[j].2 :=
    ZeroForces.mono_of_notMem ((G.isForcingSeq_iff B M).mp hM ⟨j, hj⟩) hpref hjC
  have hjL : M[j].1 ∈ L := by
    by_contra hjnotL
    have hstep : M[j].2 ∈ leakyForcingStep G L C :=
      (mem_leakyForcingStep G L C M[j].2).mpr (Or.inr ⟨M[j].1, hjnotL, hzfC⟩)
    rw [leakyForcingStep_leakyForcingClosure G L B] at hstep; exact hjC hstep
  exact ⟨j, hj, Nat.find_min' hex ⟨hk, hkC⟩, hjC, hzfC, hjL⟩

/-- **One-leaky two-forces characterization**: on a finite graph `G`, a vertex set `B` is a
`1`-leaky forcing set if and only if every vertex `v ∉ B` admits two distinct originating forcers
`x ≠ y` across sequential forcing chains from `B`. -/
theorem isLeakyForcingSet_one_iff_two_originatingForces [Finite V] {G : SimpleGraph V}
    {B : Set V} :
    IsLeakyForcingSet G 1 B ↔
      ∀ v ∉ B, ∃ x y : V, x ≠ y ∧ IsOriginatingForce G B x v ∧ IsOriginatingForce G B y v := by
  refine ⟨fun hB v hvB ↦ ?_, fun h2 ↦ isLeakyForcingSet_iff_ncard.mpr fun L hL ↦ ?_⟩
  · obtain ⟨M₁, hM₁, _, huniv₁⟩ := exists_isForcingSeq_leakyForcingClosure G ∅ B
    rw [hB ∅ Set.finite_empty (by simp)] at huniv₁
    have hv₁ : v ∈ M₁.map Prod.snd :=
      ((Set.mem_union v B _).mp (huniv₁ ▸ Set.mem_univ v)).resolve_left hvB
    obtain ⟨⟨x, v'⟩, hxM₁, hv'⟩ := List.mem_map.mp hv₁
    dsimp at hv'; subst v'
    obtain ⟨M₂, hM₂, hLM₂, huniv₂⟩ := exists_isForcingSeq_leakyForcingClosure G {x} B
    rw [hB {x} (Set.finite_singleton x) (by simp)] at huniv₂
    have hv₂ : v ∈ M₂.map Prod.snd :=
      ((Set.mem_union v B _).mp (huniv₂ ▸ Set.mem_univ v)).resolve_left hvB
    obtain ⟨⟨y, v''⟩, hyM₂, hv''⟩ := List.mem_map.mp hv₂
    dsimp at hv''; subst v''
    have hyx : y ≠ x := by simpa using hLM₂ (y, v) hyM₂
    exact ⟨x, y, hyx.symm, ⟨M₁, hM₁, hxM₁⟩, ⟨M₂, hM₂, hyM₂⟩⟩
  · set C := leakyForcingClosure G L B
    by_contra hC
    obtain ⟨w₀, hw₀C⟩ := Set.nonempty_compl.mpr hC
    have hw₀B : w₀ ∉ B := fun hB₀ ↦ hw₀C (subset_leakyForcingClosure G L B hB₀)
    obtain ⟨x₀, _, _, ⟨M, hM, hx₀M⟩, _⟩ := h2 w₀ hw₀B
    obtain ⟨k₀, hk₀, hMk₀⟩ := List.getElem_of_mem hx₀M
    have hk₀C : M[k₀].2 ∉ C := by rw [congrArg Prod.snd hMk₀]; exact hw₀C
    obtain ⟨i, hi, _, hvC, hzf₁, hxL⟩ := exists_le_zeroForces_closure_mem_leaks hM hk₀ hk₀C
    set x := M[i].1
    set v := M[i].2
    have hvB : v ∉ B := fun hBv ↦ hvC (subset_leakyForcingClosure G L B hBv)
    obtain ⟨x₁, y₁, hne₁, hfx₁, hfy₁⟩ := h2 v hvB
    obtain ⟨y, hyx, ⟨M', hM', hyM'⟩⟩ : ∃ y, y ≠ x ∧ IsOriginatingForce G B y v := by
      by_cases hx₁ : x₁ = x
      · exact ⟨y₁, hx₁ ▸ hne₁.symm, hfy₁⟩
      · exact ⟨x₁, hx₁, hfx₁⟩
    obtain ⟨k, hk, hM'k⟩ := List.getElem_of_mem hyM'
    have hkC : M'[k].2 ∉ C := by rw [congrArg Prod.snd hM'k]; exact hvC
    obtain ⟨j, hj, _, _, hzf₂, hjL⟩ := exists_le_zeroForces_closure_mem_leaks hM' hk hkC
    have hjx : M'[j].1 = x := by
      by_contra hjne
      have hpair : ({M'[j].1, x} : Set V) ⊆ L :=
        Set.insert_subset hjL (Set.singleton_subset_iff.mpr hxL)
      have h2le : 2 ≤ L.ncard := by
        simpa [Set.ncard_pair hjne] using Set.ncard_le_ncard hpair (Set.toFinite L)
      omega
    have hjk_ne : j ≠ k := fun heq ↦ hyx ((congrArg Prod.fst hM'k).symm.trans (heq ▸ hjx))
    have hsnd_eq : M'[j].2 = M'[k].2 :=
      ((hjx ▸ hzf₂).unique_target hzf₁).trans (congrArg Prod.snd hM'k).symm
    have hinj := List.nodup_iff_injective_getElem.mp hM'.nodup_map_snd
    exact hjk_ne (Fin.val_eq_of_eq (hinj (a₁ := ⟨j, by simpa using hj⟩)
      (a₂ := ⟨k, by simpa using hk⟩) (by simpa using hsnd_eq)))

/-- Complete-chain characterization of `1`-leaky forcing sets on a finite graph `G`: `B` is a
`1`-leaky forcing set iff `B` is a zero forcing set and every `v ∉ B` is forced by distinct
vertices `x ≠ y` in two complete forcing chains from `B` of length `Nat.card V - B.ncard`. -/
theorem isLeakyForcingSet_one_iff_two_complete_isForcingSeq [Finite V] {G : SimpleGraph V}
    {B : Set V} :
    IsLeakyForcingSet G 1 B ↔
      G.IsZeroForcingSet B ∧
        ∀ v ∉ B, ∃ (x y : V) (M₁ M₂ : List (V × V)), x ≠ y ∧
          G.IsForcingSeq B M₁ ∧ B ∪ {w | w ∈ M₁.map Prod.snd} = Set.univ ∧
          M₁.length = Nat.card V - B.ncard ∧ (x, v) ∈ M₁ ∧
          G.IsForcingSeq B M₂ ∧ B ∪ {w | w ∈ M₂.map Prod.snd} = Set.univ ∧
          M₂.length = Nat.card V - B.ncard ∧ (y, v) ∈ M₂ := by
  refine ⟨fun hB ↦ ⟨isLeakyForcingSet_zero_iff.mp (hB.anti_leaks (Nat.zero_le 1)), fun v hvB ↦ ?_⟩,
    fun ⟨_, h2⟩ ↦ isLeakyForcingSet_one_iff_two_originatingForces.mpr fun v hvB ↦ ?_⟩
  · have extract : ∀ {L : Set V}, leakyForcingClosure G L B = Set.univ →
        ∃ u M, u ∉ L ∧ G.IsForcingSeq B M ∧ B ∪ {w | w ∈ M.map Prod.snd} = Set.univ ∧
          M.length = Nat.card V - B.ncard ∧ (u, v) ∈ M := fun {L} hcl ↦ by
      obtain ⟨M, hM, hLM, huniv, hlen⟩ :=
        (leakyForcingClosure_eq_univ_iff_exists_isForcingSeq (L := L) (B := B)).mp hcl
      obtain ⟨⟨u, v'⟩, huM, hv'⟩ := List.mem_map.mp
        (((Set.mem_union v B _).mp (huniv ▸ Set.mem_univ v)).resolve_left hvB)
      dsimp at hv'; subst v'; exact ⟨u, M, hLM (u, v) huM, hM, huniv, hlen, huM⟩
    obtain ⟨x, M₁, _, hM₁, huniv₁, hlen₁, hxM₁⟩ := extract (hB ∅ Set.finite_empty (by simp))
    obtain ⟨y, M₂, hyx, hM₂, huniv₂, hlen₂, hyM₂⟩ :=
      extract (hB {x} (Set.finite_singleton x) (by simp))
    exact ⟨x, y, M₁, M₂, Ne.symm (by simpa using hyx),
      hM₁, huniv₁, hlen₁, hxM₁, hM₂, huniv₂, hlen₂, hyM₂⟩
  · obtain ⟨x, y, M₁, M₂, hne, hM₁, _, _, hxM₁, hM₂, _, _, hyM₂⟩ := h2 v hvB
    exact ⟨x, y, hne, ⟨M₁, hM₁, hxM₁⟩, ⟨M₂, hM₂, hyM₂⟩⟩

end OriginatingForces

/-! ### 5. Concrete Evaluations and Benchmarks on `pathGraph 3` -/

section EvaluationsAndWitnesses

/-- The `0`-leaky forcing number of `pathGraph 3` equals `1`. -/
theorem leakyForcingNumber_pathGraph_three_zero : leakyForcingNumber (pathGraph 3) 0 = 1 := by
  rw [leakyForcingNumber_zero]; exact zeroForcingNumber_pathGraph (by omega)

/-- The endpoint pair `{0, 2}` is a `1`-leaky forcing set of `pathGraph 3`. -/
theorem isLeakyForcingSet_one_pathGraph_three :
    IsLeakyForcingSet (pathGraph 3) 1 ({0, 2} : Set (Fin 3)) := by
  refine isLeakyForcingSet_one_iff_two_originatingForces.mpr fun v hvB ↦ ?_
  fin_cases v
  · exact (hvB (by simp)).elim
  · refine ⟨0, 2, by decide, ⟨[(0, 1)], ?_, by simp⟩, ⟨[(2, 1)], ?_, by simp⟩⟩
    · rw [isForcingSeq_iff]; intro i; fin_cases i; rw [forcingPrefix_zero]
      refine (zeroForces_iff _ _ _ _).mpr ⟨by simp, by simp, by simp [pathGraph_adj], ?_⟩
      intro w haw hwB; fin_cases w <;> simp_all [pathGraph_adj]
    · rw [isForcingSeq_iff]; intro i; fin_cases i; rw [forcingPrefix_zero]
      refine (zeroForces_iff _ _ _ _).mpr ⟨by simp, by simp, by simp [pathGraph_adj], ?_⟩
      intro w haw hwB; fin_cases w <;> simp_all [pathGraph_adj]
  · exact (hvB (by simp)).elim

/-- Negative witness: `{0, 1}` is not a `1`-leaky forcing set of `pathGraph 3`. -/
theorem not_isLeakyForcingSet_one_pathGraph_three :
    ¬ IsLeakyForcingSet (pathGraph 3) 1 ({0, 1} : Set (Fin 3)) := fun h ↦ by
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h.mem_of_degree_le (by decide)
  simp at h2

/-- The `1`-leaky forcing number of `pathGraph 3` equals `2`. -/
theorem leakyForcingNumber_pathGraph_three_one : leakyForcingNumber (pathGraph 3) 1 = 2 := by
  refine le_antisymm ?_ (le_leakyForcingNumber_iff.mpr fun B hB ↦ ?_)
  · simpa [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)] using
      leakyForcingNumber_le_of_isLeakyForcingSet isLeakyForcingSet_one_pathGraph_three
  · have hsub : ({0, 2} : Set (Fin 3)) ⊆ B :=
      Set.insert_subset (hB.mem_of_degree_le (by decide))
        (Set.singleton_subset_iff.mpr (hB.mem_of_degree_le (by decide)))
    simpa [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)] using
      Set.ncard_le_ncard hsub (Set.toFinite B)

/-- The `2`-leaky forcing number of `pathGraph 3` equals `3`. -/
theorem leakyForcingNumber_pathGraph_three_two : leakyForcingNumber (pathGraph 3) 2 = 3 := by
  have hdeg : ∀ v : Fin 3, (pathGraph 3).degree v ≤ 2 := fun v ↦ by fin_cases v <;> decide
  simpa using leakyForcingNumber_eq_card_of_forall_degree_le hdeg

/-- Positive witness: `{0, 2}` is a `0`-leaky fort of `pathGraph 3`. -/
theorem isLeakyFort_zero_pathGraph_three :
    IsLeakyFort (pathGraph 3) 0 ({0, 2} : Set (Fin 3)) := by
  rw [isLeakyFort_zero_iff_isProperStalledZeroForcingSet_compl]
  have hcompl : ({0, 2} : Set (Fin 3))ᶜ = ({1} : Set (Fin 3)) := by ext v; fin_cases v <;> simp
  exact hcompl ▸ isProperStalledZeroForcingSet_pathGraph_three

/-- Negative witness: `{0}` is not a `0`-leaky fort of `pathGraph 3`. -/
theorem not_isLeakyFort_zero_pathGraph_three :
    ¬ IsLeakyFort (pathGraph 3) 0 ({0} : Set (Fin 3)) := fun h ↦ by
  have hle := h.2.2
  rw [leakyFortBoundary_singleton, ← coe_neighborFinset, Set.ncard_coe_finset,
    card_neighborFinset_eq_degree] at hle
  exact absurd hle (by decide)

/-- Positive witness: `{0}` is a `1`-leaky fort of `pathGraph 3`. -/
theorem isLeakyFort_one_pathGraph_three :
    IsLeakyFort (pathGraph 3) 1 ({0} : Set (Fin 3)) :=
  isLeakyFort_singleton_of_degree_le (by decide)

/-- Negative witness: `{1}` is not a `1`-leaky fort of `pathGraph 3`. -/
theorem not_isLeakyFort_one_pathGraph_three :
    ¬ IsLeakyFort (pathGraph 3) 1 ({1} : Set (Fin 3)) := fun h ↦ by
  have hle := h.2.2
  rw [leakyFortBoundary_singleton, ← coe_neighborFinset, Set.ncard_coe_finset,
    card_neighborFinset_eq_degree] at hle
  exact absurd hle (by decide)

end EvaluationsAndWitnesses

end PaperLib.SimpleGraph
