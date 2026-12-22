module

public import Mathlib.Combinatorics.Matroid.Circuit

/-!
# Exchange Digraphs, Augmenting Paths, and the Matroid Intersection Property

This module develops the complementary-slackness formulation of matroid intersection on arbitrary
matroids `Matroid α`, Nash-Williams' open matroid intersection conjectures, Bowler–Carmesin
intersection duality, auxiliary exchange digraphs, augmenting chains and augmenting paths, arc
persistence and closure formulas under symmetric-difference augmentation, reachability criteria for
optimality, and Edmonds' augmenting-path proof of the finite matroid intersection property.

## Main declarations

* `Matroid.HasIntersectionProperty`, `Matroid.hasIntersectionProperty_iff_isBasis`,
  `Matroid.hasIntersectionProperty_iff_restrict_isBase`, `Matroid.HasIntersectionProperty.dual`,
  `Matroid.dual_hasIntersectionProperty_dual_iff`: the matroid intersection property, basis and
  restriction characterizations, and Bowler–Carmesin duality.
* `Matroid.NashWilliamsIntersectionConjectureFor`,
  `Matroid.NashWilliamsFinitaryIntersectionConjectureFor`,
  `Matroid.NashWilliamsIntersectionConjectureFor.finitary`,
  `Matroid.nashWilliamsIntersectionConjectureFor_congr`,
  `Matroid.nashWilliamsFinitaryIntersectionConjectureFor_congr`: open-conjecture predicates for
  Nash-Williams' matroid intersection conjecture and its finitary specialization.
* `Matroid.exchangeArc`, `Matroid.exchangeArc_swap`, `Matroid.exchangeArc_of_subset`,
  `Matroid.fundCircuit_subset_of_forall_exchangeArc`,
  `Matroid.fundCircuit_eq_of_forall_exchangeArc_mem`: directed arcs of the auxiliary exchange
  digraph and fundamental-circuit persistence under superset extensions.
* `Matroid.IsAugmentingChain`, `Matroid.IsAugmentingPath`, `Matroid.augmentingPathStart`,
  `Matroid.augmentingPathEnd`: augmenting chains, minimal augmenting paths, absence of forward
  jumping arcs, uniqueness of the path ordering, and canonical start/end vertices.
* `Matroid.IsAugmentingPath.indep_symmDiff`, `Matroid.IsAugmentingPath.exchangeArc_symmDiff`,
  `Matroid.IsAugmentingPath.closure_symmDiff_left`,
  `Matroid.IsAugmentingPath.closure_symmDiff_right`: common independence, arc persistence, and span
  formulas under augmenting-path symmetric difference.
* `Matroid.exists_isAugmentingPath_start_eq_of_reflTransGen`,
  `Matroid.HasIntersectionProperty.of_not_exists_isAugmentingPath`,
  `Matroid.HasIntersectionProperty.of_finite`,
  `Matroid.nashWilliamsIntersectionConjectureFor_of_finite`: shortest-walk extraction, optimality
  bipartition, and the unconditional finite matroid intersection property.

## References

* Attila Joó, *Proof of Nash-Williams' Intersection Conjecture for countable matroids*,
  arXiv:1912.13253 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function

namespace Matroid

universe u v

/-! ### 1. Intersection Property, Open Conjectures, and Bowler–Carmesin Duality -/

section IntersectionProperty

variable {α : Type u} {β : Type v} {M N : Matroid α}

/-- Two matroids `M` and `N` on a common ground set `M.E = N.E` have the *intersection property* if
there exist a common independent set `I` and a disjoint bipartition `M.E = E_M ∪ E_N` such that
`I ∩ E_M` spans `E_M` in `M` and `I ∩ E_N` spans `E_N` in `N`. -/
def HasIntersectionProperty (M N : Matroid α) : Prop :=
  M.E = N.E ∧ ∃ I E_M E_N, M.Indep I ∧ N.Indep I ∧ Disjoint E_M E_N ∧ E_M ∪ E_N = M.E ∧
    E_M ⊆ M.closure (I ∩ E_M) ∧ E_N ⊆ N.closure (I ∩ E_N)

/-- Explicit unfolding of `Matroid.HasIntersectionProperty`. -/
lemma hasIntersectionProperty_def (M N : Matroid α) :
    M.HasIntersectionProperty N ↔
      M.E = N.E ∧ ∃ I E_M E_N, M.Indep I ∧ N.Indep I ∧ Disjoint E_M E_N ∧ E_M ∪ E_N = M.E ∧
        E_M ⊆ M.closure (I ∩ E_M) ∧ E_N ⊆ N.closure (I ∩ E_N) :=
  Iff.rfl

/-- Two matroids satisfying `Matroid.HasIntersectionProperty` share the same ground set. -/
lemma HasIntersectionProperty.ground_eq (h : M.HasIntersectionProperty N) : M.E = N.E := h.1

/-- Symmetry of `Matroid.HasIntersectionProperty`. -/
lemma HasIntersectionProperty.symm (h : M.HasIntersectionProperty N) :
    N.HasIntersectionProperty M := by
  rcases h with ⟨hE, I, E_M, E_N, hIM, hIN, hdj, hunion, hclM, hclN⟩
  exact ⟨hE.symm, I, E_N, E_M, hIN, hIM, hdj.symm, by rw [union_comm, ← hE, hunion], hclN, hclM⟩

/-- Commutativity equivalence for `Matroid.HasIntersectionProperty`. -/
lemma hasIntersectionProperty_comm :
    M.HasIntersectionProperty N ↔ N.HasIntersectionProperty M :=
  ⟨HasIntersectionProperty.symm, HasIntersectionProperty.symm⟩

/-- Every matroid has the intersection property with itself. -/
@[simp]
lemma hasIntersectionProperty_self (M : Matroid α) : M.HasIntersectionProperty M := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  refine ⟨rfl, B, M.E, ∅, hB.indep, hB.indep, disjoint_empty _, union_empty _, ?_, empty_subset _⟩
  rw [inter_eq_self_of_subset_left hB.subset_ground, hB.closure_eq]

/-- Characterization of `Matroid.HasIntersectionProperty` via `Matroid.IsBasis` on `E_M ⊆ M.E` and
`M.E \ E_M`. -/
lemma hasIntersectionProperty_iff_isBasis :
    M.HasIntersectionProperty N ↔
      M.E = N.E ∧ ∃ I, ∃ E_M ⊆ M.E, M.Indep I ∧ N.Indep I ∧
        M.IsBasis (I ∩ E_M) E_M ∧ N.IsBasis (I \ E_M) (M.E \ E_M) := by
  constructor
  · rintro ⟨hE, I, E_M, E_N, hIM, hIN, hdj, hunion, hclM, hclN⟩
    have hEM : E_M ⊆ M.E := hunion ▸ subset_union_left
    have hEN_eq : E_N = M.E \ E_M := by
      rw [← hunion, union_sdiff_cancel_left hdj.inter_eq.subset]
    have hIEN : I ∩ E_N = I \ E_M := by
      rw [hEN_eq, ← inter_sdiff_assoc, inter_eq_self_of_subset_left hIM.subset_ground]
    refine ⟨hE, I, E_M, hEM, hIM, hIN,
      (hIM.inter_right E_M).isBasis_of_subset_of_subset_closure inter_subset_right hclM, ?_⟩
    rw [← hEN_eq, ← hIEN]
    exact (hIN.inter_right E_N).isBasis_of_subset_of_subset_closure inter_subset_right hclN
  · rintro ⟨hE, I, E_M, hEM, hIM, hIN, hbM, hbN⟩
    have hIEN : I ∩ (M.E \ E_M) = I \ E_M := by
      rw [← inter_sdiff_assoc, inter_eq_self_of_subset_left hIM.subset_ground]
    exact ⟨hE, I, E_M, M.E \ E_M, hIM, hIN, disjoint_sdiff_self_right, union_sdiff_cancel hEM,
      hbM.subset_closure, hIEN ▸ hbN.subset_closure⟩

/-- Characterization of `Matroid.HasIntersectionProperty` via bases of `M ↾ E_M` and
`N ↾ (N.E \ E_M)`. -/
lemma hasIntersectionProperty_iff_restrict_isBase :
    M.HasIntersectionProperty N ↔
      M.E = N.E ∧ ∃ I, ∃ E_M ⊆ M.E, M.Indep I ∧ N.Indep I ∧
        (M ↾ E_M).IsBase (I ∩ E_M) ∧ (N ↾ (N.E \ E_M)).IsBase (I \ E_M) := by
  rw [hasIntersectionProperty_iff_isBasis]
  refine and_congr_right fun hE ↦ exists_congr fun I ↦ exists_congr fun E_M ↦
    and_congr_right fun hEM ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [isBase_restrict_iff hEM, isBase_restrict_iff (sdiff_subset : N.E \ E_M ⊆ N.E), hE]

/-- **Bowler–Carmesin Intersection Duality**: if `M` and `N` have the intersection property, then
their dual matroids `M✶` and `N✶` also have the intersection property. -/
lemma HasIntersectionProperty.dual (h : M.HasIntersectionProperty N) :
    M✶.HasIntersectionProperty N✶ := by
  rw [hasIntersectionProperty_iff_isBasis] at h ⊢
  rcases h with ⟨hE, I, E_M, hEM, hIM, hIN, hbM, hbN⟩
  obtain ⟨B_M, hBM, hIBM⟩ := hIM.exists_isBase_superset
  obtain ⟨B_N, hBN, hIBN⟩ := hIN.exists_isBase_superset
  have hBM_inter : B_M ∩ E_M = I ∩ E_M :=
    (hbM.eq_of_subset_indep (hBM.indep.inter_right E_M)
      (inter_subset_inter_left E_M hIBM) inter_subset_right).symm
  have hBN_inter : B_N ∩ (N.E \ E_M) = I \ E_M := by
    have hsub : I \ E_M ⊆ B_N ∩ (N.E \ E_M) :=
      subset_inter (sdiff_subset.trans hIBN) (hE ▸ sdiff_subset_sdiff_left hIM.subset_ground)
    exact ((hE ▸ hbN : N.IsBasis _ _).eq_of_subset_indep
      (hBN.indep.inter_right _) hsub inter_subset_right).symm
  let E_N : Set α := M.E \ E_M
  let J : Set α := ((M.E \ B_N) ∩ E_M) ∪ ((M.E \ B_M) ∩ E_N)
  have hJ_sub_BM : J ⊆ M.E \ B_M := union_subset
    (fun x ⟨⟨hxE, hxBN⟩, hxEM⟩ ↦ ⟨hxE, fun hxBM ↦ hxBN (hIBN (hBM_inter.subset ⟨hxBM, hxEM⟩).1)⟩)
    inter_subset_left
  have hJ_sub_BN : J ⊆ N.E \ B_N := hE ▸ union_subset inter_subset_left fun x ⟨⟨hxE, hxBM⟩, hxEN⟩ ↦
    ⟨hxE, fun hxBN ↦ hxBM (hIBM (hBN_inter.subset ⟨hxBN, hE ▸ hxEN⟩).1)⟩
  have hJ_inter_EN : J ∩ E_N = (M.E \ B_M) ∩ (M.E \ E_M) := by
    ext x; simp only [J, E_N, mem_inter_iff, mem_union, mem_sdiff]; tauto
  have hJ_sdiff_EN : J \ E_N = (N.E \ B_N) ∩ (N.E \ (N.E \ E_M)) := by
    rw [← hE]; ext x; simp only [J, E_N, mem_sdiff, mem_union, mem_inter_iff]
    exact ⟨fun ⟨hx, hxnot⟩ ↦ hx.elim
        (fun h ↦ ⟨h.1, hEM h.2, fun h' ↦ h'.2 h.2⟩) fun h ↦ (hxnot h.2).elim,
      fun ⟨h1, _, h3⟩ ↦ ⟨Or.inl ⟨h1, by_contra fun hxEM ↦ h3 ⟨h1.1, hxEM⟩⟩, h3⟩⟩
  refine ⟨by simpa using hE, J, E_N, sdiff_subset, hBM.compl_isBase_dual.indep.subset hJ_sub_BM,
    hBN.compl_isBase_dual.indep.subset hJ_sub_BN, ?_, ?_⟩
  · rw [hJ_inter_EN]; exact hBM.compl_inter_isBasis_of_inter_isBasis (hBM_inter.symm ▸ hbM)
  · rw [show M✶.E \ E_N = N.E \ (N.E \ E_M) by rw [dual_ground, ← hE], hJ_sdiff_EN]
    exact hBN.compl_inter_isBasis_of_inter_isBasis (hBN_inter.symm ▸ (hE ▸ hbN))

/-- Matroid duality preserves and reflects `Matroid.HasIntersectionProperty`. -/
@[simp]
lemma dual_hasIntersectionProperty_dual_iff :
    M✶.HasIntersectionProperty N✶ ↔ M.HasIntersectionProperty N :=
  ⟨fun h ↦ by simpa using h.dual, HasIntersectionProperty.dual⟩

/-- Transport of `Matroid.HasIntersectionProperty` along an equivalence `f : α ≃ β`. -/
lemma HasIntersectionProperty.mapEquiv (h : M.HasIntersectionProperty N) (f : α ≃ β) :
    (M.mapEquiv f).HasIntersectionProperty (N.mapEquiv f) := by
  rw [hasIntersectionProperty_iff_isBasis] at h ⊢
  rcases h with ⟨hE, I, E_M, hEM, hIM, hIN, hbM, hbN⟩
  refine ⟨by simp [hE], f '' I, f '' E_M, image_mono hEM, by simp [hIM], by simp [hIN], ?_, ?_⟩
  · rw [mapEquiv_isBasis_iff, ← image_inter f.injective]; simpa using hbM
  · rw [mapEquiv_ground_eq, mapEquiv_isBasis_iff, ← image_sdiff f.injective,
      ← image_sdiff f.injective]
    simpa using hbN

/-- `Matroid.mapEquiv` preserves and reflects `Matroid.HasIntersectionProperty`. -/
@[simp]
lemma mapEquiv_hasIntersectionProperty_iff (f : α ≃ β) :
    (M.mapEquiv f).HasIntersectionProperty (N.mapEquiv f) ↔ M.HasIntersectionProperty N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEquiv f⟩
  have h' := h.mapEquiv f.symm
  have hinv : ∀ K : Matroid α, (K.mapEquiv f).mapEquiv f.symm = K := fun K ↦ by ext <;> simp
  rwa [hinv M, hinv N] at h'

/-- **Nash-Williams' Matroid Intersection Conjecture** on ground carrier `α`: every pair of matroids
`M, N : Matroid α` with `M.E = N.E` satisfies `Matroid.HasIntersectionProperty`. -/
def NashWilliamsIntersectionConjectureFor (α : Type u) : Prop :=
  ∀ ⦃M N : Matroid α⦄, M.E = N.E → M.HasIntersectionProperty N

/-- Explicit propositional definition of `Matroid.NashWilliamsIntersectionConjectureFor`. -/
lemma nashWilliamsIntersectionConjectureFor_def (α : Type u) :
    NashWilliamsIntersectionConjectureFor α =
      ∀ ⦃M N : Matroid α⦄, M.E = N.E → M.HasIntersectionProperty N := rfl

/-- Logical characterization of `Matroid.NashWilliamsIntersectionConjectureFor`. -/
@[grind =]
lemma nashWilliamsIntersectionConjectureFor_iff (α : Type u) :
    NashWilliamsIntersectionConjectureFor α ↔
      ∀ ⦃M N : Matroid α⦄, M.E = N.E → M.HasIntersectionProperty N := Iff.rfl

/-- **Nash-Williams' Finitary Matroid Intersection Conjecture** on ground carrier `α`: every pair of
finitary matroids `M, N : Matroid α` with `M.E = N.E` satisfies
`Matroid.HasIntersectionProperty`. -/
def NashWilliamsFinitaryIntersectionConjectureFor (α : Type u) : Prop :=
  ∀ ⦃M N : Matroid α⦄ [M.Finitary] [N.Finitary], M.E = N.E → M.HasIntersectionProperty N

/-- Explicit propositional definition of `Matroid.NashWilliamsFinitaryIntersectionConjectureFor`. -/
lemma nashWilliamsFinitaryIntersectionConjectureFor_def (α : Type u) :
    NashWilliamsFinitaryIntersectionConjectureFor α =
      ∀ ⦃M N : Matroid α⦄ [M.Finitary] [N.Finitary], M.E = N.E → M.HasIntersectionProperty N := rfl

/-- Logical characterization of `Matroid.NashWilliamsFinitaryIntersectionConjectureFor`. -/
@[grind =]
lemma nashWilliamsFinitaryIntersectionConjectureFor_iff (α : Type u) :
    NashWilliamsFinitaryIntersectionConjectureFor α ↔
      ∀ ⦃M N : Matroid α⦄ [M.Finitary] [N.Finitary], M.E = N.E → M.HasIntersectionProperty N :=
  Iff.rfl

/-- Standard Lean axioms specialization from `Matroid.NashWilliamsIntersectionConjectureFor` to
`Matroid.NashWilliamsFinitaryIntersectionConjectureFor`. -/
theorem NashWilliamsIntersectionConjectureFor.finitary
    (h : NashWilliamsIntersectionConjectureFor α) :
    NashWilliamsFinitaryIntersectionConjectureFor α :=
  fun _ _ _ _ hE ↦ h hE

lemma NashWilliamsIntersectionConjectureFor.of_equiv
    (h : NashWilliamsIntersectionConjectureFor α) (f : α ≃ β) :
    NashWilliamsIntersectionConjectureFor β := fun _ _ hE ↦
  (mapEquiv_hasIntersectionProperty_iff f.symm).mp (h (by simp [hE]))

/-- Equivalence invariance of `Matroid.NashWilliamsIntersectionConjectureFor` along `α ≃ β`. -/
theorem nashWilliamsIntersectionConjectureFor_congr (f : α ≃ β) :
    NashWilliamsIntersectionConjectureFor α ↔ NashWilliamsIntersectionConjectureFor β :=
  ⟨fun h ↦ h.of_equiv f, fun h ↦ h.of_equiv f.symm⟩

lemma NashWilliamsFinitaryIntersectionConjectureFor.of_equiv
    (h : NashWilliamsFinitaryIntersectionConjectureFor α) (f : α ≃ β) :
    NashWilliamsFinitaryIntersectionConjectureFor β := fun _ _ _ _ hE ↦
  (mapEquiv_hasIntersectionProperty_iff f.symm).mp (h (by simp [hE]))

/-- Equivalence invariance of `Matroid.NashWilliamsFinitaryIntersectionConjectureFor` along
`α ≃ β`. -/
theorem nashWilliamsFinitaryIntersectionConjectureFor_congr (f : α ≃ β) :
    NashWilliamsFinitaryIntersectionConjectureFor α ↔
      NashWilliamsFinitaryIntersectionConjectureFor β :=
  ⟨fun h ↦ h.of_equiv f, fun h ↦ h.of_equiv f.symm⟩

/-- Positive non-vacuity witness on a nontrivial ground type: `freeOn univ` and `loopyOn univ`
are distinct matroids satisfying `Matroid.HasIntersectionProperty`. -/
theorem exists_hasIntersectionProperty (α : Type u) [Nontrivial α] :
    ∃ M N : Matroid α, M.E.Nonempty ∧ M ≠ N ∧ M.HasIntersectionProperty N := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  refine ⟨freeOn univ, loopyOn univ, univ_nonempty, fun heq ↦ ?_,
    ⟨rfl, ∅, ∅, univ, empty_indep _, empty_indep _, empty_disjoint _, empty_union _,
      empty_subset _, by simp⟩⟩
  have hind : (loopyOn (univ : Set α)).Indep {a} := heq ▸ freeOn_indep (subset_univ {a})
  simp at hind

/-- Sharpness witness for `M.E = N.E` in `Matroid.HasIntersectionProperty` on any nontrivial
type. -/
theorem exists_not_hasIntersectionProperty (α : Type u) [Nontrivial α] :
    ∃ M N : Matroid α, M.E ≠ N.E ∧ ¬ M.HasIntersectionProperty N := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hne : (freeOn ({a} : Set α)).E ≠ (freeOn ({b} : Set α)).E := by simp [hab]
  exact ⟨freeOn {a}, freeOn {b}, hne, fun h ↦ hne h.ground_eq⟩

end IntersectionProperty

/-! ### 2. Auxiliary Exchange Digraph, Augmenting Chains, and Augmenting Paths -/

section ExchangeDigraph

variable {α : Type u} {M N : Matroid α} {I J P S : Set α} {u v e f : α}

/-- Directed arc predicate of the auxiliary exchange digraph `D(I)` associated to `(M, N)` and `I`:
- from `u ∈ I` to `v ∈ N.E \ I` when `v ∈ N.closure I` and `u ∈ N.fundCircuit v I`;
- from `u ∈ M.E \ I` to `v ∈ I` when `u ∈ M.closure I` and `v ∈ M.fundCircuit u I`. -/
def exchangeArc (M N : Matroid α) (I : Set α) (u v : α) : Prop :=
  (u ∈ I ∧ v ∈ N.E \ I ∧ v ∈ N.closure I ∧ u ∈ N.fundCircuit v I) ∨
    (u ∈ M.E \ I ∧ v ∈ I ∧ u ∈ M.closure I ∧ v ∈ M.fundCircuit u I)

/-- Explicit unfolding of `Matroid.exchangeArc`. -/
lemma exchangeArc_def (M N : Matroid α) (I : Set α) (u v : α) :
    M.exchangeArc N I u v ↔
      (u ∈ I ∧ v ∈ N.E \ I ∧ v ∈ N.closure I ∧ u ∈ N.fundCircuit v I) ∨
        (u ∈ M.E \ I ∧ v ∈ I ∧ u ∈ M.closure I ∧ v ∈ M.fundCircuit u I) := Iff.rfl

/-- Characterization of `Matroid.exchangeArc` starting at `u ∈ I`. -/
@[grind =]
lemma exchangeArc_iff_of_mem (hu : u ∈ I) :
    M.exchangeArc N I u v ↔ v ∈ N.E \ I ∧ v ∈ N.closure I ∧ u ∈ N.fundCircuit v I := by
  simp [exchangeArc, hu]

/-- Characterization of `Matroid.exchangeArc` starting at `u ∉ I`. -/
@[grind =]
lemma exchangeArc_iff_of_notMem (hu : u ∉ I) :
    M.exchangeArc N I u v ↔ u ∈ M.E \ I ∧ v ∈ I ∧ u ∈ M.closure I ∧ v ∈ M.fundCircuit u I := by
  simp [exchangeArc, hu]

/-- Swapping `M` with `N` reverses all arcs of `Matroid.exchangeArc`. -/
lemma exchangeArc_swap : N.exchangeArc M I v u ↔ M.exchangeArc N I u v := by
  simp only [exchangeArc]; tauto

lemma exchangeArc.mem_iff_notMem (h : M.exchangeArc N I u v) : u ∈ I ↔ v ∉ I := by
  rcases h with ⟨hu, hv, -, -⟩ | ⟨hu, hv, -, -⟩
  · exact iff_of_true hu hv.2
  · exact iff_of_false hu.2 (not_not.mpr hv)

lemma exchangeArc.notMem_iff_mem (h : M.exchangeArc N I u v) : u ∉ I ↔ v ∈ I := by
  rw [h.mem_iff_notMem, not_not]

lemma exchangeArc.ne (h : M.exchangeArc N I u v) : u ≠ v := by
  rintro rfl; have hiff := h.mem_iff_notMem; tauto

@[simp]
lemma not_exchangeArc_self (M N : Matroid α) (I : Set α) (u : α) : ¬ M.exchangeArc N I u u :=
  fun h ↦ h.ne rfl

lemma exchangeArc.left_mem_ground (hIE : I ⊆ M.E) (h : M.exchangeArc N I u v) : u ∈ M.E := by
  rcases h with ⟨hu, -, -, -⟩ | ⟨hu, -, -, -⟩
  · exact hIE hu
  · exact hu.1

lemma exchangeArc.right_mem_ground (hE : M.E = N.E) (hIE : I ⊆ M.E)
    (h : M.exchangeArc N I u v) : v ∈ M.E := by
  rw [hE]; exact (exchangeArc_swap.mpr h).left_mem_ground (hE ▸ hIE)

lemma exchangeArc_iff_mem_fundCircuit_sdiff (heI : e ∈ M.E \ I) (hecl : e ∈ M.closure I) :
    M.exchangeArc N I e f ↔ f ∈ M.fundCircuit e I \ {e} := by
  rw [exchangeArc_iff_of_notMem heI.2]
  refine ⟨fun ⟨_, hfI, _, hfC⟩ ↦ ⟨hfC, fun hfe ↦ heI.2 (hfe ▸ hfI)⟩, fun ⟨hfC, hne⟩ ↦ ?_⟩
  exact ⟨heI, (M.fundCircuit_subset_insert e I hfC).resolve_left hne, hecl, hfC⟩

lemma not_exchangeArc_of_notMem_closure (heI : e ∉ I) (hecl : e ∉ M.closure I) :
    ¬ M.exchangeArc N I e f := by
  rw [exchangeArc_iff_of_notMem heI]; exact fun ⟨_, _, h, _⟩ ↦ hecl h

private lemma mem_closure_and_fundCircuit_eq_of_sdiff_subset (hIM : M.Indep I) (hJM : M.Indep J)
    (hecl : e ∈ M.closure I) (heI : e ∉ I) (hsub : M.fundCircuit e I \ {e} ⊆ J) :
    e ∈ M.closure J ∧ M.fundCircuit e J = M.fundCircuit e I := by
  have hC : M.IsCircuit (M.fundCircuit e I) := hIM.fundCircuit_isCircuit hecl heI
  have hCJ : M.fundCircuit e I ⊆ insert e J := fun z hz ↦
    (eq_or_ne z e).elim Or.inl fun hne ↦ Or.inr (hsub ⟨hz, hne⟩)
  exact ⟨M.closure_subset_closure hsub
      (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e I)),
    (hC.eq_fundCircuit_of_subset hJM hCJ).symm⟩

/-- If `e ∈ M.E \ I` lies in `M.closure I` and both `e` and all its `Matroid.exchangeArc`
out-neighbours belong to `S`, then `M.fundCircuit e I ⊆ S`. -/
lemma fundCircuit_subset_of_forall_exchangeArc (heI : e ∈ M.E \ I) (hecl : e ∈ M.closure I)
    (heS : e ∈ S) (hout : ∀ f, M.exchangeArc N I e f → f ∈ S) :
    M.fundCircuit e I ⊆ S := fun f hfC ↦
  (eq_or_ne f e).elim (fun h ↦ h ▸ heS) fun hne ↦
    hout f ((exchangeArc_iff_mem_fundCircuit_sdiff heI hecl).mpr ⟨hfC, hne⟩)

/-- If `e ∈ M.E \ I` lies in `M.closure I` and every `Matroid.exchangeArc` out-neighbour of `e`
lies in an `M`-independent set `J`, then `e ∈ M.closure J` and
`M.fundCircuit e J = M.fundCircuit e I`. -/
lemma fundCircuit_eq_of_forall_exchangeArc_mem (hIM : M.Indep I) (hJM : M.Indep J)
    (heI : e ∈ M.E \ I) (hecl : e ∈ M.closure I)
    (hout : ∀ f, M.exchangeArc N I e f → f ∈ J) :
    e ∈ M.closure J ∧ M.fundCircuit e J = M.fundCircuit e I :=
  mem_closure_and_fundCircuit_eq_of_sdiff_subset hIM hJM hecl heI.2 fun _ hf ↦
    hout _ ((exchangeArc_iff_mem_fundCircuit_sdiff heI hecl).mpr hf)

/-- Arc persistence under common-independent superset extensions that preserve membership on
`{e, f}`. -/
theorem exchangeArc_of_subset (hef : M.exchangeArc N I e f) (hIJ : I ⊆ J)
    (hJM : M.Indep J) (hJN : N.Indep J)
    (hinter : ({e, f} : Set α) ∩ J = ({e, f} : Set α) ∩ I) :
    M.exchangeArc N J e f := by
  have he_iff : e ∈ J ↔ e ∈ I := by simpa using congrArg (e ∈ ·) hinter
  have hf_iff : f ∈ J ↔ f ∈ I := by simpa using congrArg (f ∈ ·) hinter
  rcases hef with ⟨heI, hfN, hfcl, heC⟩ | ⟨heM, hfI, hecl, hfC⟩
  · have hsub : N.fundCircuit f I \ {f} ⊆ J :=
      ((N.fundCircuit_sdiff_eq_inter hfN.2).trans_subset inter_subset_right).trans hIJ
    obtain ⟨hfclJ, hCeq⟩ :=
      mem_closure_and_fundCircuit_eq_of_sdiff_subset (hJN.subset hIJ) hJN hfcl hfN.2 hsub
    exact Or.inl ⟨he_iff.mpr heI, ⟨hfN.1, hf_iff.not.mpr hfN.2⟩, hfclJ, hCeq ▸ heC⟩
  · have hsub : M.fundCircuit e I \ {e} ⊆ J :=
      ((M.fundCircuit_sdiff_eq_inter heM.2).trans_subset inter_subset_right).trans hIJ
    obtain ⟨heclJ, hCeq⟩ :=
      mem_closure_and_fundCircuit_eq_of_sdiff_subset (hJM.subset hIJ) hJM hecl heM.2 hsub
    exact Or.inr ⟨⟨heM.1, he_iff.not.mpr heM.2⟩, hf_iff.mpr hfI, heclJ, hCeq ▸ hfC⟩

/-- Positive non-vacuity witness on any nontrivial ground type: a parallel-pair matroid admits an
active `Matroid.exchangeArc`. -/
theorem exists_exchangeArc (α : Type u) [Nontrivial α] :
    ∃ (M N : Matroid α) (I : Set α) (u v : α),
      M.E = N.E ∧ M.Indep I ∧ N.Indep I ∧ M.exchangeArc N I u v := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Matroid α := ((freeOn ({a} : Set α)).comap (fun _ : α ↦ a)) ↾ ({a, b} : Set α)
  have haI : M.Indep {a} := by simp [M, injOn_singleton]
  have hbE : b ∈ M.E \ ({a} : Set α) := by simp [M, hab.symm]
  have hdep : ¬ M.Indep ({b, a} : Set α) := fun ⟨⟨_, hinj⟩, _⟩ ↦
    hab.symm (hinj (mem_insert b {a}) (mem_insert_of_mem b rfl) rfl)
  have hbcl : b ∈ M.closure {a} :=
    (haI.mem_closure_iff_of_notMem hbE.2).mpr ⟨hdep, pair_comm b a ▸ Subset.rfl⟩
  have hbI : M.Indep {b} := by simp [M, injOn_singleton]
  have haC : a ∈ M.fundCircuit b {a} := (haI.mem_fundCircuit_iff hbcl hbE.2).mpr
    (hbI.subset fun z hz ↦ hz.1.elim id fun hza ↦ (hz.2 hza).elim)
  exact ⟨M, M, {a}, a, b, rfl, haI, haI, Or.inl ⟨rfl, hbE, hbcl, haC⟩⟩

/-- Negative witness on any nontrivial ground type: in a free matroid on two distinct elements, no
`Matroid.exchangeArc` exists. -/
theorem exists_not_exchangeArc (α : Type u) [Nontrivial α] :
    ∃ (M N : Matroid α) (I : Set α) (u v : α),
      M.E = N.E ∧ M.Indep I ∧ N.Indep I ∧ u ∈ M.E ∧ v ∈ M.E ∧ u ≠ v ∧ ¬ M.exchangeArc N I u v := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Matroid α := freeOn ({a, b} : Set α)
  refine ⟨M, M, {a}, a, b, rfl, by simp [M], by simp [M], by simp [M], by simp [M], hab, ?_⟩
  rw [exchangeArc_iff_of_mem rfl]; rintro ⟨-, hbcl, -⟩; simp [M, hab.symm] at hbcl

end ExchangeDigraph

section AugmentingChain

variable {α : Type u} {M N : Matroid α} {I : Set α}

private lemma alternating_mem_iff_odd {m : ℕ} {z : Fin (m + 1) → α} (hz0 : z 0 ∉ I)
    (hstep : ∀ k : Fin m, z k.castSucc ∈ I ↔ z k.succ ∉ I) (i : Fin (m + 1)) :
    z i ∈ I ↔ Odd (i : ℕ) := by
  suffices ∀ t : ℕ, (ht : t < m + 1) → (z ⟨t, ht⟩ ∈ I ↔ Odd t) from this i.val i.isLt
  intro t
  induction t with
  | zero => intro _; exact iff_of_false hz0 Nat.not_odd_zero
  | succ t ih =>
    intro ht
    have hiff := hstep ⟨t, by omega⟩
    dsimp only [Fin.castSucc_mk, Fin.succ_mk] at hiff
    rw [ih (by omega)] at hiff
    have hodd : Odd (t + 1) ↔ ¬ Odd t := by
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact iff_of_true ⟨k, by omega⟩ (Nat.not_odd_iff_even.mpr ⟨k, rfl⟩)
      · exact iff_of_false (Nat.not_odd_iff_even.mpr ⟨k + 1, by omega⟩) (not_not.mpr ⟨k, rfl⟩)
    tauto

private def spliceIdx {n d : ℕ} (hd : d ≤ n) (a : ℕ) (t : Fin (2 * (n - d) + 1)) :
    Fin (2 * n + 1) :=
  if (t : ℕ) ≤ a then ⟨t, by omega⟩ else ⟨t + 2 * d, by omega⟩

private lemma spliceIdx_val_of_le {n d : ℕ} (hd : d ≤ n) {a : ℕ} {t : Fin (2 * (n - d) + 1)}
    (ht : (t : ℕ) ≤ a) : (spliceIdx hd a t : ℕ) = t := by simp [spliceIdx, ht]

private lemma spliceIdx_val_of_gt {n d : ℕ} (hd : d ≤ n) {a : ℕ} {t : Fin (2 * (n - d) + 1)}
    (ht : a < (t : ℕ)) : (spliceIdx hd a t : ℕ) = t + 2 * d := by
  simp [spliceIdx, Nat.not_le.mpr ht]

private lemma spliceIdx_strictMono {n d : ℕ} (hd : d ≤ n) (a : ℕ) : StrictMono (spliceIdx hd a) :=
  fun s t hst ↦ by
    rw [Fin.lt_def]
    by_cases hs : (s : ℕ) ≤ a <;> by_cases ht : (t : ℕ) ≤ a
    · rw [spliceIdx_val_of_le hd hs, spliceIdx_val_of_le hd ht]; exact hst
    · rw [spliceIdx_val_of_le hd hs, spliceIdx_val_of_gt hd (Nat.lt_of_not_ge ht)]; omega
    · exfalso; have hst' : (s : ℕ) < (t : ℕ) := hst; omega
    · rw [spliceIdx_val_of_gt hd (Nat.lt_of_not_ge hs),
        spliceIdx_val_of_gt hd (Nat.lt_of_not_ge ht)]
      have hst' : (s : ℕ) < (t : ℕ) := hst; omega

/-- An *augmenting chain* for `I` with respect to `(M, N)` is an injective sequence
`x : Fin (2 * n + 1) → α` of odd length starting in `M.E \ N.closure I`, ending in
`M.E \ M.closure I`, and following directed arcs of `Matroid.exchangeArc` at every step. -/
def IsAugmentingChain (M N : Matroid α) (I : Set α) {n : ℕ} (x : Fin (2 * n + 1) → α) : Prop :=
  Function.Injective x ∧ x 0 ∈ M.E \ N.closure I ∧ x ⟨2 * n, by omega⟩ ∈ M.E \ M.closure I ∧
    ∀ k : Fin (2 * n), M.exchangeArc N I (x k.castSucc) (x k.succ)

/-- Explicit unfolding of `Matroid.IsAugmentingChain`. -/
lemma isAugmentingChain_def (M N : Matroid α) (I : Set α) {n : ℕ} (x : Fin (2 * n + 1) → α) :
    M.IsAugmentingChain N I x ↔
      Function.Injective x ∧ x 0 ∈ M.E \ N.closure I ∧ x ⟨2 * n, by omega⟩ ∈ M.E \ M.closure I ∧
        ∀ k : Fin (2 * n), M.exchangeArc N I (x k.castSucc) (x k.succ) := Iff.rfl

lemma IsAugmentingChain.injective {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hx : M.IsAugmentingChain N I x) : Function.Injective x := hx.1

lemma IsAugmentingChain.start_mem {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hx : M.IsAugmentingChain N I x) : x 0 ∈ M.E \ N.closure I := hx.2.1

lemma IsAugmentingChain.end_mem {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hx : M.IsAugmentingChain N I x) : x ⟨2 * n, by omega⟩ ∈ M.E \ M.closure I := hx.2.2.1

lemma IsAugmentingChain.exchangeArc_step {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hx : M.IsAugmentingChain N I x) (k : Fin (2 * n)) :
    M.exchangeArc N I (x k.castSucc) (x k.succ) := hx.2.2.2 k

/-- Reversing an augmenting chain for `(M, N)` yields an augmenting chain for `(N, M)` when
`M.E = N.E`. -/
lemma IsAugmentingChain.rev {n : ℕ} {x : Fin (2 * n + 1) → α} (hE : M.E = N.E)
    (hx : M.IsAugmentingChain N I x) :
    N.IsAugmentingChain M I (fun i ↦ x i.rev) := by
  refine ⟨hx.injective.comp Fin.rev_injective, ?_, ?_, fun k ↦ ?_⟩
  · dsimp only
    rw [show (0 : Fin (2 * n + 1)).rev = ⟨2 * n, by omega⟩ from Fin.ext (by simp [Fin.rev]), ← hE]
    exact hx.end_mem
  · dsimp only
    rw [show (⟨2 * n, by omega⟩ : Fin (2 * n + 1)).rev = 0 from Fin.ext (by simp [Fin.rev]), ← hE]
    exact hx.start_mem
  · dsimp only
    have hc : k.castSucc.rev = k.rev.succ := Fin.ext (by simp [Fin.rev]; omega)
    have hs : k.succ.rev = k.rev.castSucc := Fin.ext (by simp [Fin.rev])
    rw [hc, hs, exchangeArc_swap]
    exact hx.exchangeArc_step k.rev

lemma IsAugmentingChain.mem_iff_odd {n : ℕ} {x : Fin (2 * n + 1) → α} (hE : M.E = N.E)
    (hx : M.IsAugmentingChain N I x) (i : Fin (2 * n + 1)) : x i ∈ I ↔ Odd (i : ℕ) :=
  alternating_mem_iff_odd
    (fun hI ↦ hx.start_mem.2 (N.inter_ground_subset_closure I ⟨hI, hE ▸ hx.start_mem.1⟩))
    (fun k ↦ (hx.exchangeArc_step k).mem_iff_notMem) i

lemma IsAugmentingChain.notMem_iff_even {n : ℕ} {x : Fin (2 * n + 1) → α} (hE : M.E = N.E)
    (hx : M.IsAugmentingChain N I x) (i : Fin (2 * n + 1)) : x i ∉ I ↔ Even (i : ℕ) := by
  rw [hx.mem_iff_odd hE, Nat.not_odd_iff_even]

lemma IsAugmentingChain.mem_ground {n : ℕ} {x : Fin (2 * n + 1) → α} (hE : M.E = N.E)
    (hIE : I ⊆ M.E) (hx : M.IsAugmentingChain N I x) (i : Fin (2 * n + 1)) : x i ∈ M.E := by
  rcases i with ⟨_ | m, hm⟩
  · exact hx.start_mem.1
  · exact (hx.exchangeArc_step ⟨m, by omega⟩).right_mem_ground hE hIE

lemma IsAugmentingChain.range_subset_ground {n : ℕ} {x : Fin (2 * n + 1) → α} (hE : M.E = N.E)
    (hIE : I ⊆ M.E) (hx : M.IsAugmentingChain N I x) : range x ⊆ M.E := by
  rintro _ ⟨i, rfl⟩; exact hx.mem_ground hE hIE i

lemma IsAugmentingChain.mem_closure_right_of_ne_zero {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hIE : I ⊆ M.E) (hx : M.IsAugmentingChain N I x)
    {i : Fin (2 * n + 1)} (hi : i ≠ 0) : x i ∈ N.closure I := by
  by_cases hodd : Odd (i : ℕ)
  · have hxI : x i ∈ I := (hx.mem_iff_odd hE i).mpr hodd
    exact N.mem_closure_of_mem' hxI (hE ▸ hIE hxI)
  · rcases i with ⟨_ | m, hm⟩
    · exact (hi rfl).elim
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
      change m + 1 = k + k at hk
      have hxm_mem : x ⟨m, by omega⟩ ∈ I :=
        (hx.mem_iff_odd hE ⟨m, by omega⟩).mpr ⟨k - 1, by simp; omega⟩
      exact ((exchangeArc_iff_of_mem hxm_mem).mp (hx.exchangeArc_step ⟨m, by omega⟩)).2.1

lemma IsAugmentingChain.notMem_closure_right_iff {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hIE : I ⊆ M.E) (hx : M.IsAugmentingChain N I x) (i : Fin (2 * n + 1)) :
    x i ∉ N.closure I ↔ i = 0 :=
  ⟨fun hnot ↦ by_contra fun hi ↦ hnot (hx.mem_closure_right_of_ne_zero hE hIE hi),
    fun h ↦ h ▸ hx.start_mem.2⟩

lemma IsAugmentingChain.range_sdiff_closure_right {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hIE : I ⊆ M.E) (hx : M.IsAugmentingChain N I x) :
    range x \ N.closure I = {x 0} := by
  ext z; simp only [mem_sdiff, mem_range, mem_singleton_iff]
  exact ⟨fun ⟨⟨i, hi⟩, hnot⟩ ↦
      hi ▸ congrArg x ((hx.notMem_closure_right_iff hE hIE i).mp (hi ▸ hnot)),
    fun h ↦ h ▸ ⟨⟨0, rfl⟩, hx.start_mem.2⟩⟩

lemma IsAugmentingChain.mem_closure_left_of_ne_last {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hIE : I ⊆ M.E) (hx : M.IsAugmentingChain N I x)
    {i : Fin (2 * n + 1)} (hi : i ≠ ⟨2 * n, by omega⟩) : x i ∈ M.closure I := by
  have hrev_ne : i.rev ≠ 0 := fun h0 ↦
    hi (Fin.rev_injective (h0.trans (Fin.ext (by simp [Fin.rev]))))
  simpa using (hx.rev hE).mem_closure_right_of_ne_zero hE.symm (hE ▸ hIE) (i := i.rev) hrev_ne

lemma IsAugmentingChain.notMem_closure_left_iff {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hIE : I ⊆ M.E) (hx : M.IsAugmentingChain N I x) (i : Fin (2 * n + 1)) :
    x i ∉ M.closure I ↔ i = ⟨2 * n, by omega⟩ :=
  ⟨fun hnot ↦ by_contra fun hi ↦ hnot (hx.mem_closure_left_of_ne_last hE hIE hi),
    fun h ↦ h ▸ hx.end_mem.2⟩

lemma IsAugmentingChain.range_sdiff_closure_left {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hIE : I ⊆ M.E) (hx : M.IsAugmentingChain N I x) :
    range x \ M.closure I = {x ⟨2 * n, by omega⟩} := by
  ext z; simp only [mem_sdiff, mem_range, mem_singleton_iff]
  exact ⟨fun ⟨⟨i, hi⟩, hnot⟩ ↦
      hi ▸ congrArg x ((hx.notMem_closure_left_iff hE hIE i).mp (hi ▸ hnot)),
    fun h ↦ h ▸ ⟨⟨⟨2 * n, by omega⟩, rfl⟩, hx.end_mem.2⟩⟩

lemma IsAugmentingChain.mem_closure_inter_of_interior {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hIE : I ⊆ M.E) (hx : M.IsAugmentingChain N I x)
    {i : Fin (2 * n + 1)} (hi0 : 0 < (i : ℕ)) (hin : (i : ℕ) < 2 * n) :
    x i ∈ M.closure I ∧ x i ∈ N.closure I :=
  ⟨hx.mem_closure_left_of_ne_last hE hIE (Fin.ne_of_val_ne (by simpa using hin.ne)),
    hx.mem_closure_right_of_ne_zero hE hIE (Fin.ne_of_val_ne (by simpa using hi0.ne'))⟩

lemma IsAugmentingChain.ncard_range {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hx : M.IsAugmentingChain N I x) : (range x).ncard = 2 * n + 1 := by
  rw [ncard_range_of_injective hx.injective, Nat.card_fin]

lemma IsAugmentingChain.ncard_range_inter {n : ℕ} {x : Fin (2 * n + 1) → α} (hE : M.E = N.E)
    (hx : M.IsAugmentingChain N I x) : (range x ∩ I).ncard = n := by
  let f : Fin n → α := fun k ↦ x ⟨2 * k + 1, by omega⟩
  have hfinj : Function.Injective f := fun a b hab ↦
    Fin.ext (by have h := hx.injective hab; simp [Fin.ext_iff] at h; omega)
  have hrange : range x ∩ I = range f := by
    ext z; simp only [mem_inter_iff, mem_range, f]; constructor
    · rintro ⟨⟨i, rfl⟩, hzI⟩
      obtain ⟨k, hk⟩ := (hx.mem_iff_odd hE i).mp hzI
      exact ⟨⟨k, by omega⟩, congrArg x (Fin.ext (by simpa using hk.symm))⟩
    · rintro ⟨k, rfl⟩; exact ⟨⟨⟨2 * k + 1, by omega⟩, rfl⟩, (hx.mem_iff_odd hE _).mpr ⟨k, rfl⟩⟩
  rw [hrange, ncard_range_of_injective hfinj, Nat.card_fin]

lemma IsAugmentingChain.ncard_range_sdiff {n : ℕ} {x : Fin (2 * n + 1) → α} (hE : M.E = N.E)
    (hx : M.IsAugmentingChain N I x) : (range x \ I).ncard = n + 1 := by
  let f : Fin (n + 1) → α := fun k ↦ x ⟨2 * k, by omega⟩
  have hfinj : Function.Injective f := fun a b hab ↦
    Fin.ext (by have h := hx.injective hab; simp [Fin.ext_iff] at h; omega)
  have hrange : range x \ I = range f := by
    ext z; simp only [mem_sdiff, mem_range, f]; constructor
    · rintro ⟨⟨i, rfl⟩, hzI⟩
      obtain ⟨k, hk⟩ := (hx.notMem_iff_even hE i).mp hzI
      exact ⟨⟨k, by omega⟩, congrArg x (Fin.ext (by simp [hk]; omega))⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨⟨2 * k, by omega⟩, rfl⟩, (hx.notMem_iff_even hE _).mpr ⟨k, by simp; omega⟩⟩
  rw [hrange, ncard_range_of_injective hfinj, Nat.card_fin]

end AugmentingChain

section AugmentingPath

variable {α : Type u} {M N : Matroid α} {I P : Set α}

/-- An *augmenting path* for `I` with respect to `(M, N)` is an inclusion-minimal set `P` admitting
an `IsAugmentingChain` with range `P`. -/
def IsAugmentingPath (M N : Matroid α) (I P : Set α) : Prop :=
  Minimal (fun Q ↦ ∃ (n : ℕ) (x : Fin (2 * n + 1) → α), M.IsAugmentingChain N I x ∧ range x = Q) P

/-- Explicit unfolding of `Matroid.IsAugmentingPath`. -/
lemma isAugmentingPath_def (M N : Matroid α) (I P : Set α) :
    M.IsAugmentingPath N I P ↔
      Minimal
        (fun Q ↦ ∃ (n : ℕ) (x : Fin (2 * n + 1) → α), M.IsAugmentingChain N I x ∧ range x = Q) P :=
  Iff.rfl

lemma IsAugmentingPath.exists_chain (hP : M.IsAugmentingPath N I P) :
    ∃ (n : ℕ) (x : Fin (2 * n + 1) → α), M.IsAugmentingChain N I x ∧ range x = P := hP.prop

lemma IsAugmentingPath.finite (hP : M.IsAugmentingPath N I P) : P.Finite := by
  obtain ⟨_, x, _, rfl⟩ := hP.exists_chain; exact finite_range x

lemma IsAugmentingPath.nonempty (hP : M.IsAugmentingPath N I P) : P.Nonempty := by
  obtain ⟨_, x, _, rfl⟩ := hP.exists_chain; exact range_nonempty x

lemma IsAugmentingPath.subset_ground (hE : M.E = N.E) (hIE : I ⊆ M.E)
    (hP : M.IsAugmentingPath N I P) : P ⊆ M.E := by
  obtain ⟨_, x, hx, rfl⟩ := hP.exists_chain; exact hx.range_subset_ground hE hIE

lemma IsAugmentingPath.symm (hE : M.E = N.E) (hP : M.IsAugmentingPath N I P) :
    N.IsAugmentingPath M I P := by
  have hrange_rev : ∀ {k : ℕ} (z : Fin (2 * k + 1) → α),
      range (fun i : Fin (2 * k + 1) ↦ z i.rev) = range z := fun z ↦
    Set.ext fun _ ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, by simpa using hi⟩⟩
  refine ⟨?_, fun Q ⟨m, y, hy, hyQ⟩ hQP ↦
    hP.le_of_le ⟨m, fun i ↦ y i.rev, hy.rev hE.symm, (hrange_rev y).trans hyQ⟩ hQP⟩
  obtain ⟨n, x, hx, rfl⟩ := hP.exists_chain
  exact ⟨n, fun i ↦ x i.rev, hx.rev hE, hrange_rev x⟩

lemma isAugmentingPath_comm (hE : M.E = N.E) :
    M.IsAugmentingPath N I P ↔ N.IsAugmentingPath M I P :=
  ⟨IsAugmentingPath.symm hE, IsAugmentingPath.symm hE.symm⟩

/-- **Absence of forward jumping arcs**: in an augmenting path `P = range x`, there is no arc
`M.exchangeArc N I (x i) (x j)` with `(i : ℕ) + 1 < (j : ℕ)`. -/
theorem IsAugmentingPath.not_exchangeArc_of_add_one_lt {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hP : M.IsAugmentingPath N I P)
    (hx : M.IsAugmentingChain N I x) (hxP : range x = P)
    {i j : Fin (2 * n + 1)} (hij : (i : ℕ) + 1 < (j : ℕ)) :
    ¬ M.exchangeArc N I (x i) (x j) := by
  intro harc
  have hpar : Odd (i : ℕ) ↔ Even (j : ℕ) := by
    rw [← hx.mem_iff_odd hE i, ← hx.notMem_iff_even hE j]; exact harc.mem_iff_notMem
  have hdiff_odd : Odd ((j : ℕ) - (i : ℕ)) := by
    by_cases hi_odd : Odd (i : ℕ)
    · obtain ⟨a, ha⟩ := hi_odd; obtain ⟨b, hb⟩ := hpar.mp ⟨a, ha⟩; exact ⟨b - a - 1, by omega⟩
    · obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp hi_odd
      obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp (mt hpar.mpr hi_odd)
      exact ⟨b - a, by omega⟩
  obtain ⟨d, hd_eq⟩ := hdiff_odd
  have hd_pos : 0 < d := by omega
  have hdn : d ≤ n := by omega
  let idx := spliceIdx hdn (i : ℕ)
  let y : Fin (2 * (n - d) + 1) → α := x ∘ idx
  have hy_chain : M.IsAugmentingChain N I y := by
    refine ⟨hx.injective.comp (spliceIdx_strictMono hdn i).injective, ?_, ?_, fun k ↦ ?_⟩
    · have h0 : idx 0 = 0 := Fin.ext (by rw [spliceIdx_val_of_le hdn (Nat.zero_le _)]; rfl)
      simpa [y, h0] using hx.start_mem
    · have hlast : idx ⟨2 * (n - d), by omega⟩ = ⟨2 * n, by omega⟩ :=
        Fin.ext (by rw [spliceIdx_val_of_gt hdn (by simp; omega)]; simp; omega)
      simpa [y, hlast] using hx.end_mem
    · dsimp only [y, Function.comp_apply]
      by_cases hki : (k : ℕ) < (i : ℕ)
      · have hc : idx k.castSucc = (⟨k, by omega⟩ : Fin (2 * n)).castSucc :=
          Fin.ext (by rw [spliceIdx_val_of_le hdn (le_of_lt hki)]; rfl)
        have hs : idx k.succ = (⟨k, by omega⟩ : Fin (2 * n)).succ :=
          Fin.ext (by rw [spliceIdx_val_of_le hdn (by simp only [Fin.val_succ]; omega)]; rfl)
        rw [hc, hs]; exact hx.exchangeArc_step ⟨k, by omega⟩
      · by_cases hkeq : (k : ℕ) = (i : ℕ)
        · have hc : idx k.castSucc = i :=
            Fin.ext (by rw [spliceIdx_val_of_le hdn (by simp [hkeq])]; exact hkeq)
          have hs : idx k.succ = j := Fin.ext (by
            rw [spliceIdx_val_of_gt hdn (by simp [hkeq])]; simp only [Fin.val_succ]; omega)
          rw [hc, hs]; exact harc
        · have hc : idx k.castSucc = (⟨k + 2 * d, by omega⟩ : Fin (2 * n)).castSucc :=
            Fin.ext (by rw [spliceIdx_val_of_gt hdn (by simp; omega)]; rfl)
          have hs : idx k.succ = (⟨k + 2 * d, by omega⟩ : Fin (2 * n)).succ := Fin.ext (by
            rw [spliceIdx_val_of_gt hdn (by simp only [Fin.val_succ]; omega)]; simp; omega)
          rw [hc, hs]; exact hx.exchangeArc_step ⟨k + 2 * d, by omega⟩
  have heq : P = range y :=
    (hP.eq_of_subset ⟨n - d, y, hy_chain, rfl⟩ (hxP ▸ range_comp_subset_range idx x)).symm
  have hmem : x ⟨(i : ℕ) + 1, by omega⟩ ∈ range y := by rw [← heq, ← hxP]; exact mem_range_self _
  rcases hmem with ⟨t, ht⟩
  have hidx_eq : (idx t : ℕ) = (i : ℕ) + 1 := congrArg Fin.val (hx.injective ht)
  by_cases hti : (t : ℕ) ≤ (i : ℕ)
  · rw [spliceIdx_val_of_le hdn hti] at hidx_eq; omega
  · rw [spliceIdx_val_of_gt hdn (Nat.lt_of_not_ge hti)] at hidx_eq; omega

/-- Uniqueness of the half-length parameter `n` of any chain representing an augmenting path `P`. -/
lemma IsAugmentingPath.length_eq_of_chain {n m : ℕ}
    {x : Fin (2 * n + 1) → α} {y : Fin (2 * m + 1) → α}
    (hx : M.IsAugmentingChain N I x) (hxP : range x = P)
    (hy : M.IsAugmentingChain N I y) (hyP : range y = P) : n = m := by
  have hn := hxP ▸ hx.ncard_range; have hm := hyP ▸ hy.ncard_range; omega

/-- **Uniqueness of the linear ordering of an augmenting path**: any two augmenting chains of the
same length with range `P` are equal. -/
theorem IsAugmentingPath.chain_eq_of_chain {n : ℕ} {x y : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hIE : I ⊆ M.E) (hP : M.IsAugmentingPath N I P)
    (hx : M.IsAugmentingChain N I x) (hxP : range x = P)
    (hy : M.IsAugmentingChain N I y) (hyP : range y = P) : x = y := by
  suffices ∀ k : ℕ, (hk : k < 2 * n + 1) →
    x ⟨k, hk⟩ = y ⟨k, hk⟩ from funext fun i ↦ this i.val i.isLt
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    rcases k with _ | k
    · exact singleton_eq_singleton_iff.mp
        ((hxP ▸ hx.range_sdiff_closure_right hE hIE).symm.trans
          (hyP ▸ hy.range_sdiff_closure_right hE hIE))
    · obtain ⟨j, hj⟩ : y ⟨k + 1, hk⟩ ∈ range x := by rw [hxP, ← hyP]; exact mem_range_self _
      have hk_le_j : k + 1 ≤ (j : ℕ) := by
        by_contra hlt
        have hjeq := hy.injective ((ih j (by omega) j.isLt).symm.trans hj)
        simp [Fin.ext_iff] at hjeq; omega
      have harc_y := hy.exchangeArc_step ⟨k, by omega⟩
      dsimp only [Fin.castSucc_mk, Fin.succ_mk] at harc_y
      rw [← ih k (Nat.lt_succ_self k) (by omega), ← hj] at harc_y
      have hnot_lt : ¬ (k + 1 < (j : ℕ)) := fun hlt ↦
        hP.not_exchangeArc_of_add_one_lt hE hx hxP (i := ⟨k, by omega⟩) (j := j) hlt harc_y
      exact (Fin.ext (by simp; omega) : j = ⟨k + 1, hk⟩) ▸ hj

/-- The unique initial vertex `x 0 ∈ P \ N.closure I` of an augmenting path `P`. -/
noncomputable def augmentingPathStart (hP : M.IsAugmentingPath N I P) : α :=
  hP.exists_chain.choose_spec.choose 0

lemma augmentingPathStart_def (hP : M.IsAugmentingPath N I P) :
    augmentingPathStart hP = hP.exists_chain.choose_spec.choose 0 := rfl

/-- The unique final vertex `x ⟨2 * n, _⟩ ∈ P \ M.closure I` of an augmenting path `P`. -/
noncomputable def augmentingPathEnd (hP : M.IsAugmentingPath N I P) : α :=
  hP.exists_chain.choose_spec.choose ⟨2 * hP.exists_chain.choose, by omega⟩

lemma augmentingPathEnd_def (hP : M.IsAugmentingPath N I P) :
    augmentingPathEnd hP =
      hP.exists_chain.choose_spec.choose ⟨2 * hP.exists_chain.choose, by omega⟩ := rfl

lemma augmentingPathStart_mem (hP : M.IsAugmentingPath N I P) :
    augmentingPathStart hP ∈ P ∧ augmentingPathStart hP ∈ M.E \ N.closure I := by
  rw [augmentingPathStart_def]
  obtain ⟨hx, hxP⟩ := hP.exists_chain.choose_spec.choose_spec
  exact ⟨hxP.subset (mem_range_self 0), hx.start_mem⟩

lemma augmentingPathEnd_mem (hP : M.IsAugmentingPath N I P) :
    augmentingPathEnd hP ∈ P ∧ augmentingPathEnd hP ∈ M.E \ M.closure I := by
  rw [augmentingPathEnd_def]
  obtain ⟨hx, hxP⟩ := hP.exists_chain.choose_spec.choose_spec
  exact ⟨hxP.subset (mem_range_self _), hx.end_mem⟩

lemma IsAugmentingPath.sdiff_closure_right_eq_singleton (hE : M.E = N.E) (hIE : I ⊆ M.E)
    (hP : M.IsAugmentingPath N I P) : P \ N.closure I = {augmentingPathStart hP} := by
  rw [augmentingPathStart_def]
  obtain ⟨hx, hxP⟩ := hP.exists_chain.choose_spec.choose_spec
  exact (congrArg (· \ N.closure I) hxP.symm).trans (hx.range_sdiff_closure_right hE hIE)

lemma IsAugmentingPath.sdiff_closure_left_eq_singleton (hE : M.E = N.E) (hIE : I ⊆ M.E)
    (hP : M.IsAugmentingPath N I P) : P \ M.closure I = {augmentingPathEnd hP} := by
  rw [augmentingPathEnd_def]
  obtain ⟨hx, hxP⟩ := hP.exists_chain.choose_spec.choose_spec
  exact (congrArg (· \ M.closure I) hxP.symm).trans (hx.range_sdiff_closure_left hE hIE)

lemma IsAugmentingPath.augmentingPathStart_eq_of_chain {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hIE : I ⊆ M.E) (hP : M.IsAugmentingPath N I P)
    (hx : M.IsAugmentingChain N I x) (hxP : range x = P) : augmentingPathStart hP = x 0 :=
  singleton_eq_singleton_iff.mp
    ((hP.sdiff_closure_right_eq_singleton hE hIE).symm.trans
      (hxP ▸ hx.range_sdiff_closure_right hE hIE))

lemma IsAugmentingPath.augmentingPathEnd_eq_of_chain {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hIE : I ⊆ M.E) (hP : M.IsAugmentingPath N I P)
    (hx : M.IsAugmentingChain N I x) (hxP : range x = P) :
    augmentingPathEnd hP = x ⟨2 * n, by omega⟩ :=
  singleton_eq_singleton_iff.mp
    ((hP.sdiff_closure_left_eq_singleton hE hIE).symm.trans
      (hxP ▸ hx.range_sdiff_closure_left hE hIE))

lemma IsAugmentingPath.ncard_sdiff_eq_ncard_inter_add_one (hE : M.E = N.E)
    (hP : M.IsAugmentingPath N I P) : (P \ I).ncard = (P ∩ I).ncard + 1 := by
  obtain ⟨_, x, hx, rfl⟩ := hP.exists_chain
  rw [hx.ncard_range_sdiff hE, hx.ncard_range_inter hE]

lemma IsAugmentingPath.ncard_symmDiff_sdiff_eq (hE : M.E = N.E)
    (hP : M.IsAugmentingPath N I P) : (symmDiff I P \ I).ncard = (I \ symmDiff I P).ncard + 1 := by
  have h1 : symmDiff I P \ I = P \ I := by ext z; simp only [Set.mem_symmDiff, mem_sdiff]; tauto
  have h2 : I \ symmDiff I P = P ∩ I := by
    ext z; simp only [Set.mem_symmDiff, mem_sdiff, mem_inter_iff]; tauto
  rw [h1, h2, hP.ncard_sdiff_eq_ncard_inter_add_one hE]

/-- Augmenting a finite set `I` along an augmenting path `P` increases `Set.ncard` by `1`. -/
lemma IsAugmentingPath.ncard_symmDiff (hE : M.E = N.E) (hIfin : I.Finite)
    (hP : M.IsAugmentingPath N I P) : (symmDiff I P).ncard = I.ncard + 1 := by
  have hdecomp : symmDiff I P = (I \ (P ∩ I)) ∪ (P \ I) := by
    ext z; simp only [Set.mem_symmDiff, mem_union, mem_sdiff, mem_inter_iff]; tauto
  have hdj : Disjoint (I \ (P ∩ I)) (P \ I) :=
    disjoint_of_subset sdiff_subset subset_rfl disjoint_sdiff_self_right
  have hle : (P ∩ I).ncard ≤ I.ncard := ncard_le_ncard inter_subset_right hIfin
  rw [hdecomp, ncard_union_eq hdj hIfin.sdiff hP.finite.sdiff,
    ncard_sdiff' inter_subset_right hIfin, hP.ncard_sdiff_eq_ncard_inter_add_one hE]
  omega

end AugmentingPath

/-! ### 3. Symmetric-Difference Independence, Arc Persistence, and Span Formulas -/

section AugmentationSpan

variable {α : Type u} {M N : Matroid α} {I P : Set α}

private def prefixAugSet (I : Set α) {n : ℕ} (x : Fin (2 * n + 1) → α) (k : ℕ) : Set α :=
  symmDiff I (x '' {i : Fin (2 * n + 1) | (i : ℕ) < 2 * k + 1})

private lemma prefixAugSet_zero {n : ℕ} {x : Fin (2 * n + 1) → α} (hE : M.E = N.E)
    (hx : M.IsAugmentingChain N I x) : prefixAugSet I x 0 = insert (x 0) I := by
  have himg : x '' {i : Fin (2 * n + 1) | (i : ℕ) < 1} = {x 0} := by
    ext z; simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨i, hi, hiz⟩ ↦ hiz ▸ congrArg x (Fin.ext (by simp only [Fin.val_zero]; omega)),
      fun hz ↦ ⟨0, by simp, hz.symm⟩⟩
  have hx0 : x 0 ∉ I := (hx.notMem_iff_even hE 0).mpr ⟨0, rfl⟩
  rw [prefixAugSet, Nat.mul_zero, Nat.zero_add, himg]
  ext z; simp only [Set.mem_symmDiff, mem_singleton_iff, mem_insert_iff]; grind

private lemma prefixAugSet_last (I : Set α) {n : ℕ} (x : Fin (2 * n + 1) → α) :
    prefixAugSet I x n = symmDiff I (range x) := by
  have huniv : {i : Fin (2 * n + 1) | (i : ℕ) < 2 * n + 1} = univ :=
    eq_univ_of_forall fun i ↦ i.isLt
  rw [prefixAugSet, huniv, image_univ]

private lemma prefixAugSet_succ {n : ℕ} {x : Fin (2 * n + 1) → α} {k : ℕ} (hE : M.E = N.E)
    (hx : M.IsAugmentingChain N I x) (hk : k < n) :
    prefixAugSet I x (k + 1) =
      insert (x ⟨2 * k + 2, by omega⟩) (prefixAugSet I x k) \ {x ⟨2 * k + 1, by omega⟩} := by
  let u := x ⟨2 * k + 1, by omega⟩
  let v := x ⟨2 * k + 2, by omega⟩
  have huI : u ∈ I := (hx.mem_iff_odd hE _).mpr ⟨k, rfl⟩
  have hvI : v ∉ I := (hx.notMem_iff_even hE _).mpr ⟨k + 1, by simp; omega⟩
  have huv : v ≠ u := fun h ↦ hvI (h ▸ huI)
  have himg : x '' {i : Fin (2 * n + 1) | (i : ℕ) < 2 * (k + 1) + 1} =
      insert v (insert u (x '' {i : Fin (2 * n + 1) | (i : ℕ) < 2 * k + 1})) := by
    ext z; simp only [mem_image, mem_ofPred_eq, mem_insert_iff, u, v]; constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases h1 : (i : ℕ) = 2 * k + 2
      · exact Or.inl (congrArg x (Fin.ext h1))
      · by_cases h2 : (i : ℕ) = 2 * k + 1
        · exact Or.inr (Or.inl (congrArg x (Fin.ext h2)))
        · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)
    · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
      · exact ⟨⟨2 * k + 2, by omega⟩, by simp; omega, rfl⟩
      · exact ⟨⟨2 * k + 1, by omega⟩, by simp, rfl⟩
      · exact ⟨i, by omega, rfl⟩
  have hu_not : u ∉ x '' {i : Fin (2 * n + 1) | (i : ℕ) < 2 * k + 1} := by
    rintro ⟨i, hi, hiu⟩
    change (i : ℕ) < 2 * k + 1 at hi
    have heq := hx.injective hiu; simp [Fin.ext_iff] at heq; omega
  have hv_not : v ∉ x '' {i : Fin (2 * n + 1) | (i : ℕ) < 2 * k + 1} := by
    rintro ⟨i, hi, hiv⟩
    change (i : ℕ) < 2 * k + 1 at hi
    have heq := hx.injective hiv; simp [Fin.ext_iff] at heq; omega
  change prefixAugSet I x (k + 1) = insert v (prefixAugSet I x k) \ {u}
  rw [prefixAugSet, himg, prefixAugSet]
  ext z; simp only [Set.mem_symmDiff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  by_cases hzv : z = v
  · subst hzv; exact iff_of_true (Or.inr ⟨Or.inl rfl, hvI⟩) ⟨Or.inl rfl, huv⟩
  · by_cases hzu : z = u
    · subst hzu; exact iff_of_false (by tauto) fun h ↦ h.2 rfl
    · simp [hzv, hzu]

private lemma prefixAugSet_step_circuit {n : ℕ} {x : Fin (2 * n + 1) → α} {k : ℕ}
    (hE : M.E = N.E) (hIN : N.Indep I) (hP : M.IsAugmentingPath N I P)
    (hx : M.IsAugmentingChain N I x) (hxP : range x = P) (hk : k < n)
    (hIk : N.Indep (prefixAugSet I x k)) :
    let u := x ⟨2 * k + 1, by omega⟩
    let v := x ⟨2 * k + 2, by omega⟩
    v ∉ prefixAugSet I x k ∧ v ∈ N.closure (prefixAugSet I x k) ∧
      N.fundCircuit v (prefixAugSet I x k) = N.fundCircuit v I ∧ u ∈ N.fundCircuit v I := by
  intro u v
  have huI : u ∈ I := (hx.mem_iff_odd hE _).mpr ⟨k, rfl⟩
  have hstep : M.exchangeArc N I u v := hx.exchangeArc_step ⟨2 * k + 1, by omega⟩
  obtain ⟨hvNI, hvcl, huC⟩ := (exchangeArc_iff_of_mem huI).mp hstep
  have hvIk : v ∉ prefixAugSet I x k := by
    rintro (⟨hvI, -⟩ | ⟨⟨i, hi, hiv⟩, -⟩)
    · exact hvNI.2 hvI
    · change (i : ℕ) < 2 * k + 1 at hi
      have heq := hx.injective hiv; simp [Fin.ext_iff] at heq; omega
  have hsub : N.fundCircuit v I \ {v} ⊆ prefixAugSet I x k := by
    intro z ⟨hzC, hzv⟩
    have hzI : z ∈ I := (N.fundCircuit_subset_insert v I hzC).resolve_left hzv
    refine Or.inl ⟨hzI, fun ⟨i, hi, hiz⟩ ↦ ?_⟩
    change (i : ℕ) < 2 * k + 1 at hi
    exact hP.not_exchangeArc_of_add_one_lt hE hx hxP (i := i) (j := ⟨2 * k + 2, by omega⟩)
      (by simp; omega) (hiz.symm ▸ (exchangeArc_iff_of_mem hzI).mpr ⟨hvNI, hvcl, hzC⟩)
  obtain ⟨hvcl_k, hCeq⟩ :=
    mem_closure_and_fundCircuit_eq_of_sdiff_subset hIN hIk hvcl hvNI.2 hsub
  exact ⟨hvIk, hvcl_k, hCeq, huC⟩

private lemma prefixAugSet_indep_and_closure {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hIN : N.Indep I) (hP : M.IsAugmentingPath N I P)
    (hx : M.IsAugmentingChain N I x) (hxP : range x = P) :
    ∀ k ≤ n, N.Indep (prefixAugSet I x k) ∧
      N.closure (prefixAugSet I x k) = N.closure (insert (x 0) I) := by
  intro k
  induction k with
  | zero =>
    intro _; rw [prefixAugSet_zero hE hx]
    exact ⟨hIN.insert_indep_iff.mpr (Or.inl (hE ▸ hx.start_mem)), rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨hIk, hcl_k⟩ := ih (by omega)
    obtain ⟨hvIk, hvcl_k, hCeq, huC⟩ :=
      prefixAugSet_step_circuit hE hIN hP hx hxP (by omega) hIk
    let u := x ⟨2 * k + 1, by omega⟩
    let v := x ⟨2 * k + 2, by omega⟩
    have huC_k : u ∈ N.fundCircuit v (prefixAugSet I x k) := hCeq.symm ▸ huC
    have hIk1 : N.Indep (prefixAugSet I x (k + 1)) := by
      rw [prefixAugSet_succ hE hx (by omega)]
      exact (hIk.mem_fundCircuit_iff hvcl_k hvIk).mp huC_k
    refine ⟨hIk1, hcl_k ▸ Subset.antisymm ?_ ?_⟩
    · rw [prefixAugSet_succ hE hx (by omega)]
      exact (N.closure_subset_closure sdiff_subset).trans_eq
        (closure_insert_eq_of_mem_closure hvcl_k)
    · have hC : N.IsCircuit (N.fundCircuit v (prefixAugSet I x k)) :=
        hIk.fundCircuit_isCircuit hvcl_k hvIk
      have hC_sub : N.fundCircuit v (prefixAugSet I x k) \ {u} ⊆ prefixAugSet I x (k + 1) := by
        rw [prefixAugSet_succ hE hx (by omega)]
        exact sdiff_subset_sdiff_left (N.fundCircuit_subset_insert v _)
      have hu_cl : u ∈ N.closure (prefixAugSet I x (k + 1)) :=
        N.closure_subset_closure hC_sub (hC.mem_closure_sdiff_singleton_of_mem huC_k)
      refine closure_subset_closure_of_subset_closure fun z hz ↦ (eq_or_ne z u).elim
        (fun h ↦ h ▸ hu_cl) fun hne ↦ N.mem_closure_of_mem ?_ hIk1.subset_ground
      rw [prefixAugSet_succ hE hx (by omega)]; exact ⟨mem_insert_of_mem _ hz, hne⟩

/-- Augmenting a common independent set `I` along an augmenting path `P` preserves independence in
`N`. -/
theorem IsAugmentingPath.indep_symmDiff_right (hE : M.E = N.E) (hIN : N.Indep I)
    (hP : M.IsAugmentingPath N I P) : N.Indep (symmDiff I P) := by
  obtain ⟨n, x, hx, rfl⟩ := hP.exists_chain
  rw [← prefixAugSet_last]; exact (prefixAugSet_indep_and_closure hE hIN hP hx rfl n le_rfl).1

/-- Augmenting a common independent set `I` along an augmenting path `P` preserves independence in
`M`. -/
theorem IsAugmentingPath.indep_symmDiff_left (hE : M.E = N.E) (hIM : M.Indep I)
    (hP : M.IsAugmentingPath N I P) : M.Indep (symmDiff I P) :=
  (hP.symm hE).indep_symmDiff_right hE.symm hIM

/-- Augmenting a common independent set `I` along an augmenting path `P` yields a common
independent set of `M` and `N`. -/
theorem IsAugmentingPath.indep_symmDiff (hE : M.E = N.E) (hIM : M.Indep I) (hIN : N.Indep I)
    (hP : M.IsAugmentingPath N I P) : M.Indep (symmDiff I P) ∧ N.Indep (symmDiff I P) :=
  ⟨hP.indep_symmDiff_left hE hIM, hP.indep_symmDiff_right hE hIN⟩

/-- Right-matroid span formula under augmenting-path symmetric difference. -/
theorem IsAugmentingPath.closure_symmDiff_right {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hIN : N.Indep I) (hP : M.IsAugmentingPath N I P)
    (hx : M.IsAugmentingChain N I x) (hxP : range x = P) :
    N.closure (symmDiff I P) = N.closure (insert (x 0) I) := by
  rw [← hxP, ← prefixAugSet_last]
  exact (prefixAugSet_indep_and_closure hE hIN hP hx hxP n le_rfl).2

/-- Left-matroid span formula under augmenting-path symmetric difference. -/
theorem IsAugmentingPath.closure_symmDiff_left {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hIM : M.Indep I) (hP : M.IsAugmentingPath N I P)
    (hx : M.IsAugmentingChain N I x) (hxP : range x = P) :
    M.closure (symmDiff I P) = M.closure (insert (x ⟨2 * n, by omega⟩) I) := by
  have hrange : range (fun i : Fin (2 * n + 1) ↦ x i.rev) = P := hxP ▸
    Set.ext fun _ ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, by simpa using hi⟩⟩
  have h0 : (0 : Fin (2 * n + 1)).rev = ⟨2 * n, by omega⟩ := Fin.ext (by simp [Fin.rev])
  simpa [h0] using (hP.symm hE).closure_symmDiff_right hE.symm hIM (hx.rev hE) hrange

/-- Right-matroid span formula in terms of `Matroid.augmentingPathStart`. -/
theorem IsAugmentingPath.closure_symmDiff_insert_start (hE : M.E = N.E) (hIN : N.Indep I)
    (hP : M.IsAugmentingPath N I P) :
    N.closure (symmDiff I P) = N.closure (insert (augmentingPathStart hP) I) := by
  rw [augmentingPathStart_def]
  obtain ⟨hx, hxP⟩ := hP.exists_chain.choose_spec.choose_spec
  exact hP.closure_symmDiff_right hE hIN hx hxP

/-- Left-matroid span formula in terms of `Matroid.augmentingPathEnd`. -/
theorem IsAugmentingPath.closure_symmDiff_insert_end (hE : M.E = N.E) (hIM : M.Indep I)
    (hP : M.IsAugmentingPath N I P) :
    M.closure (symmDiff I P) = M.closure (insert (augmentingPathEnd hP) I) := by
  rw [augmentingPathEnd_def]
  obtain ⟨hx, hxP⟩ := hP.exists_chain.choose_spec.choose_spec
  exact hP.closure_symmDiff_left hE hIM hx hxP

/-- Both `M.closure (symmDiff I P)` and `N.closure (symmDiff I P)` contain `I ∪ P`. -/
lemma IsAugmentingPath.union_subset_closure_symmDiff (hE : M.E = N.E)
    (hIM : M.Indep I) (hIN : N.Indep I) (hP : M.IsAugmentingPath N I P) :
    I ∪ P ⊆ M.closure (symmDiff I P) ∧ I ∪ P ⊆ N.closure (symmDiff I P) := by
  obtain ⟨n, x, hx, rfl⟩ := hP.exists_chain
  rw [hP.closure_symmDiff_left hE hIM hx rfl, hP.closure_symmDiff_right hE hIN hx rfl]
  have hIE : I ⊆ M.E := hIM.subset_ground
  refine ⟨union_subset (M.subset_closure_of_subset' (subset_insert _ _) hIE) ?_,
    union_subset (N.subset_closure_of_subset' (subset_insert _ _) (hE ▸ hIE)) ?_⟩
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i = ⟨2 * n, by omega⟩
    · subst hi; exact M.mem_closure_of_mem' (mem_insert _ _) hx.end_mem.1
    · exact M.closure_subset_closure (subset_insert _ _) (hx.mem_closure_left_of_ne_last hE hIE hi)
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i = 0
    · subst hi; exact N.mem_closure_of_mem' (mem_insert _ _) (hE ▸ hx.start_mem.1)
    · exact N.closure_subset_closure (subset_insert _ _)
        (hx.mem_closure_right_of_ne_zero hE hIE hi)

/-- Every element of `I ∩ P` lies in `M.closure (symmDiff I P) ∩ N.closure (symmDiff I P)`. -/
lemma IsAugmentingPath.inter_subset_closure_symmDiff (hE : M.E = N.E)
    (hIM : M.Indep I) (hIN : N.Indep I) (hP : M.IsAugmentingPath N I P) :
    I ∩ P ⊆ M.closure (symmDiff I P) ∩ N.closure (symmDiff I P) := by
  obtain ⟨hM, hN⟩ := hP.union_subset_closure_symmDiff hE hIM hIN
  exact subset_inter (inter_subset_left.trans (subset_union_left.trans hM))
    (inter_subset_left.trans (subset_union_left.trans hN))

end AugmentationSpan

section ArcPersistence

variable {α : Type u} {M N : Matroid α} {I P : Set α} {e f : α}

/-- **Arc Persistence Under Augmenting-Path Symmetric Difference**: if `P` contains neither `e` nor
any out-neighbour of `e` in `Matroid.exchangeArc`, then every outgoing arc `M.exchangeArc N I e f`
persists in `Matroid.exchangeArc N (symmDiff I P) e f`. -/
theorem IsAugmentingPath.exchangeArc_symmDiff (hE : M.E = N.E) (hIM : M.Indep I) (hIN : N.Indep I)
    (hP : M.IsAugmentingPath N I P) (heP : e ∉ P)
    (hout : ∀ g, M.exchangeArc N I e g → g ∉ P) (hef : M.exchangeArc N I e f) :
    M.exchangeArc N (symmDiff I P) e f := by
  have hfP : f ∉ P := hout f hef
  rcases hef with ⟨heI, hfN, hfcl, heC⟩ | ⟨heM, hfI, hecl, hfC⟩
  · obtain ⟨n, x, hx, hxP⟩ := hP.exists_chain
    have hf_not_Ik : ∀ k, f ∉ prefixAugSet I x k := fun k hf_mem ↦
      hf_mem.elim (fun h ↦ hfN.2 h.1) fun h ↦ hfP (hxP ▸ image_subset_range _ _ h.1)
    have hind : ∀ k ≤ n,
        f ∈ N.closure (prefixAugSet I x k) ∧ e ∈ N.fundCircuit f (prefixAugSet I x k) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hI0 := (prefixAugSet_indep_and_closure hE hIN hP hx hxP 0 (Nat.zero_le n)).1
        have hsub0 : N.fundCircuit f I \ {f} ⊆ prefixAugSet I x 0 := by
          rw [prefixAugSet_zero hE hx]
          exact ((N.fundCircuit_sdiff_eq_inter hfN.2).trans_subset inter_subset_right).trans
            (subset_insert _ _)
        obtain ⟨hfcl0, hC0⟩ :=
          mem_closure_and_fundCircuit_eq_of_sdiff_subset hIN hI0 hfcl hfN.2 hsub0
        exact ⟨hfcl0, hC0 ▸ heC⟩
      | succ k ih =>
        intro hk
        obtain ⟨hfcl_k, heC_k⟩ := ih (by omega)
        have hIk := (prefixAugSet_indep_and_closure hE hIN hP hx hxP k (by omega)).1
        have hIk1 := (prefixAugSet_indep_and_closure hE hIN hP hx hxP (k + 1) hk).1
        obtain ⟨hvIk, hvcl_k, hCeq_v, huC_v⟩ :=
          prefixAugSet_step_circuit hE hIN hP hx hxP (by omega) hIk
        let u := x ⟨2 * k + 1, by omega⟩
        let v := x ⟨2 * k + 2, by omega⟩
        by_cases hu_mem : u ∈ N.fundCircuit f (prefixAugSet I x k)
        · have hC₁ := hIk.fundCircuit_isCircuit hfcl_k (hf_not_Ik k)
          have hC₂ := hIk.fundCircuit_isCircuit hvcl_k hvIk
          have he_not_C₂ : e ∉ N.fundCircuit v (prefixAugSet I x k) := by
            rw [hCeq_v]; intro heCv
            have huI_s : u ∈ I := (hx.mem_iff_odd hE _).mpr ⟨k, rfl⟩
            have hstep : M.exchangeArc N I u v := hx.exchangeArc_step ⟨2 * k + 1, by omega⟩
            obtain ⟨hvNI, hvcl_I, -⟩ := (exchangeArc_iff_of_mem huI_s).mp hstep
            exact hout v ((exchangeArc_iff_of_mem heI).mpr ⟨hvNI, hvcl_I, heCv⟩)
              (hxP ▸ mem_range_self _)
          obtain ⟨C, hC_sub, hC_circ, heC'⟩ :=
            hC₁.strong_elimination hC₂ hu_mem (hCeq_v.symm ▸ huC_v) heC_k he_not_C₂
          have hC_ins : C ⊆ insert f (prefixAugSet I x (k + 1)) := fun z hz ↦ by
            obtain ⟨hz12, hzu⟩ := hC_sub hz
            rw [prefixAugSet_succ hE hx (by omega)]
            rcases hz12 with hz1 | hz2
            · exact (N.fundCircuit_subset_insert f _ hz1).elim (fun h ↦ h ▸ mem_insert _ _)
                fun hzIk ↦ mem_insert_of_mem _ ⟨mem_insert_of_mem _ hzIk, hzu⟩
            · exact mem_insert_of_mem _ ⟨N.fundCircuit_subset_insert v _ hz2, hzu⟩
          have hfC : f ∈ C := by_contra fun hfnot ↦ hC_circ.not_indep
            (hIk1.subset fun z hz ↦ (hC_ins hz).resolve_left fun hzf ↦ hfnot (hzf ▸ hz))
          have hC_sdiff : C \ {f} ⊆ prefixAugSet I x (k + 1) := fun _ ⟨hzC, hzf⟩ ↦
            (hC_ins hzC).resolve_left hzf
          exact ⟨N.closure_subset_closure hC_sdiff (hC_circ.mem_closure_sdiff_singleton_of_mem hfC),
            hC_circ.eq_fundCircuit_of_subset hIk1 hC_ins ▸ heC'⟩
        · have hsub : N.fundCircuit f (prefixAugSet I x k) \ {f} ⊆ prefixAugSet I x (k + 1) := by
            intro z ⟨hzC, hzf⟩
            rw [prefixAugSet_succ hE hx (by omega)]
            refine ⟨mem_insert_of_mem _ ((N.fundCircuit_subset_insert f _ hzC).resolve_left hzf),
              fun hzu ↦ ?_⟩
            have hzu' : z = u := mem_singleton_iff.mp hzu
            exact hu_mem (hzu' ▸ hzC)
          obtain ⟨hfcl1, hCeq1⟩ :=
            mem_closure_and_fundCircuit_eq_of_sdiff_subset hIk hIk1 hfcl_k (hf_not_Ik k) hsub
          exact ⟨hfcl1, hCeq1 ▸ heC_k⟩
    obtain ⟨hfcl_n, heC_n⟩ := hind n le_rfl
    rw [prefixAugSet_last, hxP] at hfcl_n heC_n
    exact Or.inl ⟨Or.inl ⟨heI, heP⟩,
      ⟨hfN.1, fun h ↦ h.elim (fun h1 ↦ hfN.2 h1.1) fun h2 ↦ hfP h2.1⟩, hfcl_n, heC_n⟩
  · have hJM : M.Indep (symmDiff I P) := hP.indep_symmDiff_left hE hIM
    have heJ : e ∉ symmDiff I P := fun h ↦ h.elim (fun h1 ↦ heM.2 h1.1) fun h2 ↦ heP h2.1
    obtain ⟨heclJ, hCeq⟩ := fundCircuit_eq_of_forall_exchangeArc_mem (N := N) hIM hJM heM hecl
      fun g hg ↦ Or.inl ⟨((exchangeArc_iff_of_notMem heM.2).mp hg).2.1, hout g hg⟩
    exact Or.inr ⟨⟨heM.1, heJ⟩, Or.inl ⟨hfI, hfP⟩, heclJ, hCeq ▸ hfC⟩

end ArcPersistence

/-! ### 4. Shortest-Walk Reachability, Optimality Bipartition, and Finite Matroids -/

section Reachability

variable {α : Type u} {M N : Matroid α} {I P : Set α}

private def IsExchangeWalk (M N : Matroid α) (I : Set α) {m : ℕ} (z : Fin (m + 1) → α) : Prop :=
  ∀ k : Fin m, M.exchangeArc N I (z k.castSucc) (z k.succ)

private lemma exists_exchangeWalk_of_reflTransGen {a b : α}
    (h : Relation.ReflTransGen (M.exchangeArc N I) a b) :
    ∃ (m : ℕ) (z : Fin (m + 1) → α),
      z 0 = a ∧ z ⟨m, by omega⟩ = b ∧ IsExchangeWalk M N I z := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun k ↦ Fin.elim0 k⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, z, hz0, hzm, hwalk⟩ := ih
    let z' : Fin (m + 2) → α := fun i ↦ if hi : (i : ℕ) ≤ m then z ⟨i, by omega⟩ else c
    refine ⟨m + 1, z', by simp [z', hz0], by simp [z'], fun k ↦ ?_⟩
    by_cases hk : (k : ℕ) < m
    · have hc : z' k.castSucc = z (⟨k, hk⟩ : Fin m).castSucc := by simp [z', le_of_lt hk]
      have hs : z' k.succ = z (⟨k, hk⟩ : Fin m).succ := by
        simp [z', show (k : ℕ) + 1 ≤ m by omega]
      rw [hc, hs]; exact hwalk ⟨k, hk⟩
    · have hkeq : (k : ℕ) = m := by omega
      have hc : z' k.castSucc = b := by simp [z', hkeq, hzm]
      have hs : z' k.succ = c := by simp [z', show ¬ ((k : ℕ) + 1 ≤ m) by omega]
      rw [hc, hs]; exact hbc

/-- **Shortest-Walk Extraction**: if `u₀ ∈ M.E \ N.closure I` reaches `M.E \ M.closure I` in
`Matroid.exchangeArc`, then there exists an augmenting path `P` whose initial vertex is `u₀`. -/
theorem exists_isAugmentingPath_start_eq_of_reflTransGen (hE : M.E = N.E) (hIE : I ⊆ M.E)
    {u₀ w : α} (hu₀ : u₀ ∈ M.E \ N.closure I) (hw : w ∈ M.E \ M.closure I)
    (hreach : Relation.ReflTransGen (M.exchangeArc N I) u₀ w) :
    ∃ (P : Set α) (hP : M.IsAugmentingPath N I P), augmentingPathStart hP = u₀ := by
  classical
  have hu₀_notI : u₀ ∉ I := fun hI ↦ hu₀.2 (N.inter_ground_subset_closure I ⟨hI, hE ▸ hu₀.1⟩)
  have hw_notI : w ∉ I := fun hI ↦ hw.2 (M.subset_closure I hIE hI)
  obtain ⟨m, z, hz0, hzm, hwalk⟩ := exists_exchangeWalk_of_reflTransGen hreach
  have hm_even : Even m := by
    rw [← Nat.not_odd_iff_even, ← alternating_mem_iff_odd (hz0.symm ▸ hu₀_notI)
      (fun k ↦ (hwalk k).mem_iff_notMem) ⟨m, by omega⟩, hzm]
    exact hw_notI
  obtain ⟨n₁, hn₁⟩ := hm_even
  have hex : ∃ n : ℕ, ∃ x : Fin (2 * n + 1) → α,
      x 0 = u₀ ∧ x ⟨2 * n, by omega⟩ ∈ M.E \ M.closure I ∧ IsExchangeWalk M N I x := by
    have hm_eq : m = 2 * n₁ := by omega
    subst hm_eq; exact ⟨n₁, z, hz0, hzm ▸ hw, hwalk⟩
  let n₀ := Nat.find hex
  obtain ⟨x, hx0, hxlast, hxwalk⟩ := Nat.find_spec hex
  have hx_odd : ∀ i : Fin (2 * n₀ + 1), x i ∈ I ↔ Odd (i : ℕ) :=
    alternating_mem_iff_odd (hx0.symm ▸ hu₀_notI) fun k ↦ (hxwalk k).mem_iff_notMem
  have hx_inj : Function.Injective x := by
    intro a b hab; by_contra hne
    wlog hlt : (a : ℕ) < (b : ℕ) generalizing a b
    · exact this hab.symm (Ne.symm hne) (by omega)
    have hpar : Odd (a : ℕ) ↔ Odd (b : ℕ) := by rw [← hx_odd a, ← hx_odd b, hab]
    have hdiff_even : Even ((b : ℕ) - (a : ℕ)) := by
      by_cases ha_odd : Odd (a : ℕ)
      · obtain ⟨r, hr⟩ := ha_odd; obtain ⟨s, hs⟩ := hpar.mp ⟨r, hr⟩; exact ⟨s - r, by omega⟩
      · obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp ha_odd
        obtain ⟨s, hs⟩ := Nat.not_odd_iff_even.mp (mt hpar.mpr ha_odd)
        exact ⟨s - r, by omega⟩
    obtain ⟨d, hd_eq⟩ := hdiff_even
    have hd_pos : 0 < d := by omega
    have hdn : d ≤ n₀ := by omega
    let idx := spliceIdx hdn (a : ℕ)
    let y : Fin (2 * (n₀ - d) + 1) → α := x ∘ idx
    have hy0 : y 0 = u₀ := by
      have h0 : idx 0 = 0 := Fin.ext (by rw [spliceIdx_val_of_le hdn (Nat.zero_le _)]; rfl)
      simpa [y, h0] using hx0
    have hylast : y ⟨2 * (n₀ - d), by omega⟩ ∈ M.E \ M.closure I := by
      dsimp only [y, Function.comp_apply]
      by_cases hle : 2 * (n₀ - d) ≤ (a : ℕ)
      · have ha_eq : idx ⟨2 * (n₀ - d), by omega⟩ = a := Fin.ext (by
          rw [spliceIdx_val_of_le hdn (by simp [hle])]; simp; omega)
        have hb_eq : b = ⟨2 * n₀, by omega⟩ := Fin.ext (by simp; omega)
        rw [ha_eq, hab, hb_eq]; exact hxlast
      · have hlast_eq : idx ⟨2 * (n₀ - d), by omega⟩ = ⟨2 * n₀, by omega⟩ := Fin.ext (by
          rw [spliceIdx_val_of_gt hdn (by simp; omega)]; simp; omega)
        rw [hlast_eq]; exact hxlast
    have hywalk : IsExchangeWalk M N I y := fun k ↦ by
      dsimp only [y, Function.comp_apply]
      by_cases hka : (k : ℕ) < (a : ℕ)
      · have hc : idx k.castSucc = (⟨k, by omega⟩ : Fin (2 * n₀)).castSucc :=
          Fin.ext (by rw [spliceIdx_val_of_le hdn (le_of_lt hka)]; rfl)
        have hs : idx k.succ = (⟨k, by omega⟩ : Fin (2 * n₀)).succ :=
          Fin.ext (by rw [spliceIdx_val_of_le hdn (by simp only [Fin.val_succ]; omega)]; rfl)
        rw [hc, hs]; exact hxwalk ⟨k, by omega⟩
      · by_cases hkeq : (k : ℕ) = (a : ℕ)
        · have hb_lt : (b : ℕ) < 2 * n₀ := by omega
          have hc : idx k.castSucc = a :=
            Fin.ext (by rw [spliceIdx_val_of_le hdn (by simp [hkeq])]; exact hkeq)
          have hs : idx k.succ = (⟨b, hb_lt⟩ : Fin (2 * n₀)).succ := Fin.ext (by
            rw [spliceIdx_val_of_gt hdn (by simp [hkeq])]; simp; omega)
          rw [hc, hs, show x a = x (⟨b, hb_lt⟩ : Fin (2 * n₀)).castSucc from hab]
          exact hxwalk ⟨b, hb_lt⟩
        · have hc : idx k.castSucc = (⟨k + 2 * d, by omega⟩ : Fin (2 * n₀)).castSucc :=
            Fin.ext (by rw [spliceIdx_val_of_gt hdn (by simp; omega)]; rfl)
          have hs : idx k.succ = (⟨k + 2 * d, by omega⟩ : Fin (2 * n₀)).succ := Fin.ext (by
            rw [spliceIdx_val_of_gt hdn (by simp only [Fin.val_succ]; omega)]; simp; omega)
          rw [hc, hs]; exact hxwalk ⟨k + 2 * d, by omega⟩
    exact Nat.find_min hex (show n₀ - d < n₀ by omega) ⟨y, hy0, hylast, hywalk⟩
  have hx_chain : M.IsAugmentingChain N I x := ⟨hx_inj, hx0.symm ▸ hu₀, hxlast, hxwalk⟩
  have hP : M.IsAugmentingPath N I (range x) := by
    refine ⟨⟨n₀, x, hx_chain, rfl⟩, fun Q ⟨m', y, hy_chain, hyQ⟩ hQx ↦ ?_⟩
    subst hyQ
    have hy0_mem : y 0 ∈ range x \ N.closure I := ⟨hQx (mem_range_self 0), hy_chain.start_mem.2⟩
    rw [hx_chain.range_sdiff_closure_right hE hIE, mem_singleton_iff, hx0] at hy0_mem
    have hm'_ge : n₀ ≤ m' :=
      Nat.find_min' hex ⟨y, hy0_mem, hy_chain.end_mem, hy_chain.exchangeArc_step⟩
    have hcard : (range x).ncard ≤ (range y).ncard := by
      rw [hx_chain.ncard_range, hy_chain.ncard_range]; omega
    exact (eq_of_subset_of_ncard_le hQx hcard (finite_range x)).symm.subset
  exact ⟨range x, hP, (hP.augmentingPathStart_eq_of_chain hE hIE hx_chain rfl).trans hx0⟩

lemma exists_isAugmentingPath_of_reflTransGen (hE : M.E = N.E) (hIE : I ⊆ M.E)
    {u₀ w : α} (hu₀ : u₀ ∈ M.E \ N.closure I) (hw : w ∈ M.E \ M.closure I)
    (hreach : Relation.ReflTransGen (M.exchangeArc N I) u₀ w) :
    ∃ P, M.IsAugmentingPath N I P := by
  obtain ⟨P, hP, -⟩ := exists_isAugmentingPath_start_eq_of_reflTransGen hE hIE hu₀ hw hreach
  exact ⟨P, hP⟩

/-- If `u₀ ∈ M.E \ N.closure I` can reach any vertex `z` of an augmenting path `P` in
`Matroid.exchangeArc`, then there exists an augmenting path whose initial vertex is `u₀`. -/
theorem IsAugmentingPath.exists_start_eq_of_reflTransGen_mem (hE : M.E = N.E) (hIE : I ⊆ M.E)
    (hP : M.IsAugmentingPath N I P) {u₀ z : α} (hu₀ : u₀ ∈ M.E \ N.closure I) (hzP : z ∈ P)
    (hreach : Relation.ReflTransGen (M.exchangeArc N I) u₀ z) :
    ∃ (Q : Set α) (hQ : M.IsAugmentingPath N I Q), augmentingPathStart hQ = u₀ := by
  obtain ⟨n, x, hx, rfl⟩ := hP.exists_chain
  obtain ⟨i, rfl⟩ := hzP
  have hsuffix : ∀ t : ℕ, (ht : t ≤ 2 * n) → Relation.ReflTransGen (M.exchangeArc N I)
      (x ⟨2 * n - t, by omega⟩) (x ⟨2 * n, by omega⟩) := by
    intro t
    induction t with
    | zero => intro _; exact .refl
    | succ t ih =>
      intro ht
      have hstep := hx.exchangeArc_step ⟨2 * n - (t + 1), by omega⟩
      have heq2 : (⟨2 * n - (t + 1), by omega⟩ : Fin (2 * n)).succ = ⟨2 * n - t, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      dsimp only [Fin.castSucc_mk] at hstep; rw [heq2] at hstep
      exact Relation.ReflTransGen.head hstep (ih (by omega))
  have hreach_end := hreach.trans
    (by simpa [Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)] using
      hsuffix (2 * n - i) (Nat.sub_le _ _))
  exact exists_isAugmentingPath_start_eq_of_reflTransGen hE hIE hu₀ hx.end_mem hreach_end

/-- Existence of an augmenting path for `I` is equivalent to directed reachability from
`M.E \ N.closure I` to `M.E \ M.closure I` in `Matroid.exchangeArc`. -/
theorem exists_isAugmentingPath_iff_exists_reflTransGen (hE : M.E = N.E) (hIE : I ⊆ M.E) :
    (∃ P, M.IsAugmentingPath N I P) ↔
      ∃ u₀ ∈ M.E \ N.closure I, ∃ w ∈ M.E \ M.closure I,
        Relation.ReflTransGen (M.exchangeArc N I) u₀ w := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun ⟨u₀, hu₀, w, hw, hreach⟩ ↦
    exists_isAugmentingPath_of_reflTransGen hE hIE hu₀ hw hreach⟩
  obtain ⟨n, x, hx, rfl⟩ := hP.exists_chain
  have hreach : ∀ k : ℕ, (hk : k ≤ 2 * n) →
      Relation.ReflTransGen (M.exchangeArc N I) (x 0) (x ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; exact .refl
    | succ k ih => intro hk; exact (ih (by omega)).tail (hx.exchangeArc_step ⟨k, by omega⟩)
  exact ⟨x 0, hx.start_mem, x ⟨2 * n, by omega⟩, hx.end_mem, hreach (2 * n) le_rfl⟩

end Reachability

section OptimalityAndFinite

variable {α : Type u} {M N : Matroid α} {I : Set α}

/-- **Optimality Bipartition**: if `I` is a common independent set of `M` and `N` (`M.E = N.E`)
admitting no augmenting path, then the set `E_M` of ground elements reachable from
`M.E \ N.closure I` in `Matroid.exchangeArc` and `M.E \ E_M` witness the intersection property for
`I` itself. -/
theorem exists_bipartition_of_not_exists_isAugmentingPath (hE : M.E = N.E)
    (hIM : M.Indep I) (hIN : N.Indep I) (hno : ¬ ∃ P, M.IsAugmentingPath N I P) :
    let E_M := {y ∈ M.E | ∃ x ∈ M.E \ N.closure I, Relation.ReflTransGen (M.exchangeArc N I) x y}
    E_M ⊆ M.E ∧ M.IsBasis (I ∩ E_M) E_M ∧ N.IsBasis (I \ E_M) (M.E \ E_M) := by
  intro E_M
  have hIE : I ⊆ M.E := hIM.subset_ground
  have hclM : E_M ⊆ M.closure (I ∩ E_M) := by
    rintro y ⟨hyE, x, hx0, hxy⟩
    by_cases hyI : y ∈ I
    · exact M.mem_closure_of_mem' ⟨hyI, hyE, x, hx0, hxy⟩ hyE
    · have hycl : y ∈ M.closure I := by_contra fun hnot ↦
        hno (exists_isAugmentingPath_of_reflTransGen hE hIE hx0 ⟨hyE, hnot⟩ hxy)
      have hC := hIM.fundCircuit_isCircuit hycl hyI
      have hsub : M.fundCircuit y I \ {y} ⊆ I ∩ E_M := fun z ⟨hzC, hzy⟩ ↦
        have hzI := (M.fundCircuit_subset_insert y I hzC).resolve_left hzy
        ⟨hzI, hIE hzI, x, hx0,
          hxy.tail ((exchangeArc_iff_of_notMem hyI).mpr ⟨⟨hyE, hyI⟩, hzI, hycl, hzC⟩)⟩
      exact M.closure_subset_closure hsub
        (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit y I))
  have hclN : M.E \ E_M ⊆ N.closure (I \ E_M) := by
    rintro y ⟨hyE, hy_not_EM⟩
    by_cases hyI : y ∈ I
    · exact N.mem_closure_of_mem' ⟨hyI, hy_not_EM⟩ (hE ▸ hyE)
    · have hycl : y ∈ N.closure I := by_contra fun hnot ↦ hy_not_EM ⟨hyE, y, ⟨hyE, hnot⟩, .refl⟩
      have hC := hIN.fundCircuit_isCircuit hycl hyI
      have hsub : N.fundCircuit y I \ {y} ⊆ I \ E_M := fun z ⟨hzC, hzy⟩ ↦
        have hzI := (N.fundCircuit_subset_insert y I hzC).resolve_left hzy
        ⟨hzI, fun ⟨_, x, hx0, hxz⟩ ↦ hy_not_EM
          ⟨hyE, x, hx0, hxz.tail ((exchangeArc_iff_of_mem hzI).mpr ⟨⟨hE ▸ hyE, hyI⟩, hycl, hzC⟩)⟩⟩
      exact N.closure_subset_closure hsub
        (hC.mem_closure_sdiff_singleton_of_mem (N.mem_fundCircuit y I))
  exact ⟨fun _ h ↦ h.1,
    (hIM.inter_right E_M).isBasis_of_subset_of_subset_closure inter_subset_right hclM,
    (hIN.sdiff E_M).isBasis_of_subset_of_subset_closure (sdiff_subset_sdiff_left hIE) hclN⟩

/-- If a common independent set `I` of `M` and `N` (`M.E = N.E`) admits no augmenting path, then
`M` and `N` satisfy `Matroid.HasIntersectionProperty`. -/
theorem HasIntersectionProperty.of_not_exists_isAugmentingPath (hE : M.E = N.E)
    (hIM : M.Indep I) (hIN : N.Indep I) (hno : ¬ ∃ P, M.IsAugmentingPath N I P) :
    M.HasIntersectionProperty N := by
  obtain ⟨hEM, hbM, hbN⟩ := exists_bipartition_of_not_exists_isAugmentingPath hE hIM hIN hno
  exact hasIntersectionProperty_iff_isBasis.mpr ⟨hE, I, _, hEM, hIM, hIN, hbM, hbN⟩

/-- **Edmonds' Finite Matroid Intersection Property**: any two matroids `M` and `N` on a common
ground set `M.E = N.E` with `M.Finite` satisfy `Matroid.HasIntersectionProperty`. -/
theorem HasIntersectionProperty.of_finite [M.Finite] (hE : M.E = N.E) :
    M.HasIntersectionProperty N := by
  suffices ∀ d : ℕ, ∀ I : Set α, M.Indep I → N.Indep I → M.E.ncard - I.ncard = d →
      M.HasIntersectionProperty N from this _ ∅ M.empty_indep N.empty_indep rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro I hIM hIN hd
    by_cases hex : ∃ P, M.IsAugmentingPath N I P
    · obtain ⟨P, hP⟩ := hex
      have hJM := hP.indep_symmDiff_left hE hIM
      have hle := ncard_le_ncard hJM.subset_ground M.ground_finite
      have hcard := hP.ncard_symmDiff hE (M.ground_finite.subset hIM.subset_ground)
      exact ih _ (by omega) (symmDiff I P) hJM (hP.indep_symmDiff_right hE hIN) rfl
    · exact HasIntersectionProperty.of_not_exists_isAugmentingPath hE hIM hIN hex

/-- Right-finite counterpart of `Matroid.HasIntersectionProperty.of_finite`. -/
theorem HasIntersectionProperty.of_finite_right [N.Finite] (hE : M.E = N.E) :
    M.HasIntersectionProperty N :=
  (HasIntersectionProperty.of_finite hE.symm).symm

/-- On any finite ground carrier `[Finite α]`, `Matroid.NashWilliamsIntersectionConjectureFor α`
holds unconditionally. -/
theorem nashWilliamsIntersectionConjectureFor_of_finite [Finite α] :
    NashWilliamsIntersectionConjectureFor α :=
  fun M _ hE ↦
    have : M.Finite := ⟨toFinite M.E⟩
    HasIntersectionProperty.of_finite hE

/-- On any finite ground carrier `[Finite α]`,
`Matroid.NashWilliamsFinitaryIntersectionConjectureFor α` holds unconditionally. -/
theorem nashWilliamsFinitaryIntersectionConjectureFor_of_finite [Finite α] :
    NashWilliamsFinitaryIntersectionConjectureFor α :=
  nashWilliamsIntersectionConjectureFor_of_finite.finitary

/-- Positive non-vacuity witness on any nontrivial ground type: a non-maximal common independent
set in a free matroid admits an augmenting path. -/
theorem exists_isAugmentingPath (α : Type u) [Nontrivial α] :
    ∃ (M N : Matroid α) (I P : Set α),
      M.E = N.E ∧ M.Indep I ∧ N.Indep I ∧ M.IsAugmentingPath N I P := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Matroid α := freeOn ({a, b} : Set α)
  have hI : M.Indep {b} := by simp [M]
  have ha : a ∈ M.E \ M.closure {b} := by simp [M, hab]
  obtain ⟨P, hP⟩ := exists_isAugmentingPath_of_reflTransGen (M := M) (N := M) (I := {b})
    rfl hI.subset_ground ha ha .refl
  exact ⟨M, M, {b}, P, rfl, hI, hI, hP⟩

/-- Negative witness on any nontrivial ground type: a common base of two equal matroids admits no
augmenting path. -/
theorem exists_not_isAugmentingPath (α : Type u) [Nontrivial α] :
    ∃ (M N : Matroid α) (I : Set α),
      M.E.Nonempty ∧ M.E = N.E ∧ M.Indep I ∧ N.Indep I ∧ ¬ ∃ P, M.IsAugmentingPath N I P := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  let M : Matroid α := freeOn ({a, b} : Set α)
  have hI : M.Indep ({a, b} : Set α) := by simp [M]
  refine ⟨M, M, {a, b}, by simp [M], rfl, hI, hI, ?_⟩
  rw [exists_isAugmentingPath_iff_exists_reflTransGen rfl hI.subset_ground]
  rintro ⟨u, hu, -⟩; simp [M] at hu

end OptimalityAndFinite

end Matroid
