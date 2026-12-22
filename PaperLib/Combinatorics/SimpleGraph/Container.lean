module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Greedy Kleitman–Winston Fingerprints and Graph Containers

Reusable Layer-3 combinatorics implementing the greedy Kleitman–Winston / Blais–Seth
fingerprint and container sequence `(F_t(I), C_t(I))` for independent sets `I` in a finite
simple graph `G : SimpleGraph V`, together with the inclusion chain, fingerprint closure
`C_t(F_t(I)) = C_t(I)`, and maximum-degree bound `Δ(G[C_t(I)]) ≤ |V| / t`.

## Main declarations

- **Induced vertex degree**:
  `SimpleGraph.inducedDeg`, `SimpleGraph.inducedDeg_def`,
  `SimpleGraph.inducedDeg_eq_ncard_neighborSet`,
  `SimpleGraph.inducedDeg_eq_degree_induce`, `SimpleGraph.inducedDeg_le_of_subset`,
  `SimpleGraph.IsIndepSet.inducedDeg_eq_zero`.
- **Fingerprint and container sequence**:
  `SimpleGraph.containerFingerprint`, `SimpleGraph.containerSet`,
  `SimpleGraph.containerVertex`, `SimpleGraph.containerFingerprint_zero`,
  `SimpleGraph.containerSet_zero`, `SimpleGraph.containerFingerprint_eq_of_card_lt`,
  `SimpleGraph.containerSet_eq_of_card_lt`, `SimpleGraph.containerVertex_mem`,
  `SimpleGraph.containerVertex_notMem_containerFingerprint`,
  `SimpleGraph.inducedDeg_le_containerVertex`,
  `SimpleGraph.mem_containerFingerprint_succ_iff`,
  `SimpleGraph.coe_containerFingerprint_succ`,
  `SimpleGraph.mem_containerSet_succ_iff`,
  `SimpleGraph.mem_containerSet_and_notMem_succ_iff`.
- **Structural properties, closure, and degree bounds**:
  `SimpleGraph.containerFingerprint_subset`, `SimpleGraph.card_containerFingerprint`,
  `SimpleGraph.containerFingerprint_eq_of_card_le`, `SimpleGraph.containerFingerprint_mono`,
  `SimpleGraph.subset_containerSet_of_isIndepSet`,
  `SimpleGraph.containerFingerprint_subset_containerSet`, `SimpleGraph.containerSet_antitone`,
  `SimpleGraph.container_inclusion_chain`,
  `SimpleGraph.containerSet_containerFingerprint_eq`,
  `SimpleGraph.containerFingerprint_containerFingerprint_eq`,
  `SimpleGraph.mul_inducedDeg_containerSet_le_card`,
  `SimpleGraph.inducedDeg_containerSet_le_div`,
  `SimpleGraph.mul_inducedDeg_containerSet_le_card_real`,
  `SimpleGraph.inducedDeg_containerSet_le_div_real`,
  `SimpleGraph.mul_ncard_neighborSet_induce_containerSet_le_card`,
  `SimpleGraph.ncard_neighborSet_induce_containerSet_le_div`,
  `SimpleGraph.mul_ncard_neighborSet_induce_containerSet_le_card_real`,
  `SimpleGraph.ncard_neighborSet_induce_containerSet_le_div_real`,
  `SimpleGraph.mul_degree_induce_containerSet_le_card`,
  `SimpleGraph.degree_induce_containerSet_le_div`,
  `SimpleGraph.mul_degree_induce_containerSet_le_card_real`,
  `SimpleGraph.degree_induce_containerSet_le_div_real`.
- **Nontrivial witnesses**:
  `SimpleGraph.container_witness_pathFour`,
  `SimpleGraph.container_witness_twoEdges_and_zero_div_sharpness`,
  `SimpleGraph.not_subset_containerSet_top_fin_four`.

## References

* Eric Blais, Cameron Seth, *Testing Graph Properties with the Container Method*,
  arXiv:2308.03289 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Induced Degree in a Finite Vertex Subset -/

section InducedDeg

variable {V : Type*}

/-- The degree of a vertex `v` in the subgraph of `G` induced by a finite vertex set `C`,
given by the number of neighbors of `v` in `C`. -/
noncomputable def inducedDeg (G : SimpleGraph V) (C : Finset V) (v : V) : ℕ := by
  classical
  exact (C.filter (G.Adj v)).card

lemma inducedDeg_def (G : SimpleGraph V) (C : Finset V) (v : V) :
    G.inducedDeg C v = {w ∈ (C : Set V) | G.Adj v w}.ncard := by
  classical
  rw [inducedDeg, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

/-- When `v ∈ C`, `G.inducedDeg C v` equals `(G.induce C).degree ⟨v, hv⟩`. -/
lemma inducedDeg_eq_degree_induce (G : SimpleGraph V) (C : Finset V) {v : V} (hv : v ∈ C)
    [Fintype ((G.induce (C : Set V)).neighborSet ⟨v, hv⟩)] :
    G.inducedDeg C v = (G.induce (C : Set V)).degree ⟨v, hv⟩ := by
  rw [inducedDeg_def, ← ncard_neighborSet,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  simp [and_comm]

/-- When `v ∈ C`, `G.inducedDeg C v` equals `((G.induce C).neighborSet ⟨v, hv⟩).ncard`. -/
lemma inducedDeg_eq_ncard_neighborSet (G : SimpleGraph V) (C : Finset V) {v : V} (hv : v ∈ C) :
    G.inducedDeg C v = ((G.induce (C : Set V)).neighborSet ⟨v, hv⟩).ncard := by
  classical
  let _ : Fintype ((G.induce (C : Set V)).neighborSet ⟨v, hv⟩) := by
    refine Fintype.ofInjective (fun w ↦ (⟨w.val.val, w.val.property⟩ : C)) ?_
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg Subtype.val hab))
  rw [inducedDeg_eq_degree_induce G C hv, ncard_neighborSet]

@[simp, grind =]
lemma inducedDeg_empty (G : SimpleGraph V) (v : V) : G.inducedDeg ∅ v = 0 := by
  classical
  simp [inducedDeg]

@[simp, grind =]
lemma inducedDeg_bot (C : Finset V) (v : V) : (⊥ : SimpleGraph V).inducedDeg C v = 0 := by
  classical
  simp [inducedDeg]

lemma inducedDeg_le_card (G : SimpleGraph V) (C : Finset V) (v : V) :
    G.inducedDeg C v ≤ C.card := by
  classical
  exact Finset.card_filter_le C (G.Adj v)

lemma inducedDeg_le_of_subset (G : SimpleGraph V) {C₁ C₂ : Finset V} (hC : C₁ ⊆ C₂) (v : V) :
    G.inducedDeg C₁ v ≤ G.inducedDeg C₂ v := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ hC)

lemma inducedDeg_eq_zero_iff (G : SimpleGraph V) (C : Finset V) (v : V) :
    G.inducedDeg C v = 0 ↔ ∀ w ∈ C, ¬ G.Adj v w := by
  classical
  simp [inducedDeg, Finset.filter_eq_empty_iff]

lemma IsIndepSet.inducedDeg_eq_zero {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) {C : Finset V} (hCI : C ⊆ I) {v : V} (hv : v ∈ I) :
    G.inducedDeg C v = 0 := by
  rw [inducedDeg_eq_zero_iff]
  intro w hw
  by_cases hvw : v = w
  · subst hvw; exact G.loopless.irrefl v
  · exact hI hv (hCI hw) hvw

end InducedDeg

/-! ### 2. Greedy Fingerprint and Container Sequence -/

section ContainerDefs

private noncomputable def maxDegVertex {V : Type*} (G : SimpleGraph V) (S C : Finset V)
    (hS : S.Nonempty) : V := by
  classical
  let inst : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let M : ℕ := (S.image (G.inducedDeg C)).max' (hS.image (G.inducedDeg C))
  let Smax : Finset V := S.filter (fun v ↦ G.inducedDeg C v = M)
  have hmax : Smax.Nonempty := by
    obtain ⟨v, hv, hvM⟩ :=
      Finset.mem_image.mp ((S.image (G.inducedDeg C)).max'_mem (hS.image (G.inducedDeg C)))
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvM⟩⟩
  exact @Finset.max' V inst Smax hmax

private lemma maxDegVertex_mem {V : Type*} (G : SimpleGraph V) (S C : Finset V)
    (hS : S.Nonempty) : maxDegVertex G S C hS ∈ S := by
  classical
  dsimp only [maxDegVertex]
  let inst : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let M : ℕ := (S.image (G.inducedDeg C)).max' (hS.image (G.inducedDeg C))
  let Smax : Finset V := S.filter (fun v ↦ G.inducedDeg C v = M)
  have hmax : Smax.Nonempty := by
    obtain ⟨v, hv, hvM⟩ :=
      Finset.mem_image.mp ((S.image (G.inducedDeg C)).max'_mem (hS.image (G.inducedDeg C)))
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvM⟩⟩
  exact (Finset.mem_filter.mp (@Finset.max'_mem V inst Smax hmax)).1

private lemma inducedDeg_le_maxDegVertex {V : Type*} (G : SimpleGraph V) (S C : Finset V)
    (hS : S.Nonempty) {w : V} (hw : w ∈ S) :
    G.inducedDeg C w ≤ G.inducedDeg C (maxDegVertex G S C hS) := by
  classical
  dsimp only [maxDegVertex]
  let inst : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let M : ℕ := (S.image (G.inducedDeg C)).max' (hS.image (G.inducedDeg C))
  let Smax : Finset V := S.filter (fun v ↦ G.inducedDeg C v = M)
  have hmax : Smax.Nonempty := by
    obtain ⟨v, hv, hvM⟩ :=
      Finset.mem_image.mp ((S.image (G.inducedDeg C)).max'_mem (hS.image (G.inducedDeg C)))
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvM⟩⟩
  have hmem := Finset.mem_filter.mp (@Finset.max'_mem V inst Smax hmax)
  rw [hmem.2]
  exact Finset.le_max' (S.image (G.inducedDeg C)) _ (Finset.mem_image_of_mem _ hw)

private lemma maxDegVertex_eq_of_subset {V : Type*} (G : SimpleGraph V) {S S' C : Finset V}
    (hSS' : S' ⊆ S) (hS : S.Nonempty) (hS' : S'.Nonempty)
    (hv_mem : maxDegVertex G S C hS ∈ S') :
    maxDegVertex G S' C hS' = maxDegVertex G S C hS := by
  classical
  dsimp only [maxDegVertex]
  let inst : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let M : ℕ := (S.image (G.inducedDeg C)).max' (hS.image (G.inducedDeg C))
  let M' : ℕ := (S'.image (G.inducedDeg C)).max' (hS'.image (G.inducedDeg C))
  let Smax : Finset V := S.filter (fun v ↦ G.inducedDeg C v = M)
  let S'max : Finset V := S'.filter (fun v ↦ G.inducedDeg C v = M')
  have hmax : Smax.Nonempty := by
    obtain ⟨v, hv, hvM⟩ :=
      Finset.mem_image.mp ((S.image (G.inducedDeg C)).max'_mem (hS.image (G.inducedDeg C)))
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvM⟩⟩
  have hmax' : S'max.Nonempty := by
    obtain ⟨v, hv, hvM⟩ :=
      Finset.mem_image.mp ((S'.image (G.inducedDeg C)).max'_mem (hS'.image (G.inducedDeg C)))
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvM⟩⟩
  set v := @Finset.max' V inst Smax hmax
  have hv_deg : G.inducedDeg C v = M :=
    (Finset.mem_filter.mp (@Finset.max'_mem V inst Smax hmax)).2
  have hM'_eq : M' = M := by
    refine le_antisymm ?_ ?_
    · exact Finset.max'_le _ _ _ fun d hd ↦ by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
        exact Finset.le_max' (S.image (G.inducedDeg C)) _
          (Finset.mem_image_of_mem _ (hSS' hw))
    · rw [← hv_deg]
      exact Finset.le_max' (S'.image (G.inducedDeg C)) _ (Finset.mem_image_of_mem _ hv_mem)
  have hv_in_S'max : v ∈ S'max := Finset.mem_filter.mpr ⟨hv_mem, hv_deg.trans hM'_eq.symm⟩
  refine (@Finset.max'_eq_iff V inst S'max hmax' v).mpr ⟨hv_in_S'max, fun w hw ↦ ?_⟩
  have hw_Smax : w ∈ Smax := by
    obtain ⟨hwS', hwd⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hSS' hwS', hwd.trans hM'_eq⟩
  exact @Finset.le_max' V inst Smax w hw_Smax

private noncomputable def containerStep {V : Type*} (G : SimpleGraph V) (I : Finset V)
    (p : Finset V × Finset V) : Finset V × Finset V := by
  classical
  exact if h : (I \ p.1).Nonempty then
    let v := maxDegVertex G (I \ p.1) p.2 h
    (insert v p.1,
      (p.2.filter (fun w ↦ ¬ G.Adj v w)).filter
        (fun w ↦ G.inducedDeg p.2 w ≤ G.inducedDeg p.2 v))
  else (I, I)

private noncomputable def containerPair {V : Type*} [Fintype V] (G : SimpleGraph V)
    (I : Finset V) : ℕ → Finset V × Finset V
  | 0 => (∅, Finset.univ)
  | t + 1 => if t + 1 ≤ I.card then containerStep G I (containerPair G I t) else (I, I)

private lemma containerPair_fst_subset_and_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (I : Finset V) :
    ∀ t : ℕ, t ≤ I.card → (containerPair G I t).1 ⊆ I ∧ (containerPair G I t).1.card = t
  | 0, _ => ⟨Finset.empty_subset I, Finset.card_empty⟩
  | t + 1, ht => by
    classical
    obtain ⟨hsub, hcard⟩ := containerPair_fst_subset_and_card G I t (Nat.le_of_succ_le ht)
    have hsdiff : (I \ (containerPair G I t).1).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, hcard]
      omega
    simp only [containerPair, ht, ↓reduceIte, containerStep, hsdiff, ↓reduceDIte]
    set v := maxDegVertex G (I \ (containerPair G I t).1) (containerPair G I t).2 hsdiff
    have hv := Finset.mem_sdiff.mp
      (maxDegVertex_mem G (I \ (containerPair G I t).1) (containerPair G I t).2 hsdiff)
    exact ⟨Finset.insert_subset hv.1 hsub, by rw [Finset.card_insert_of_notMem hv.2, hcard]⟩

private lemma containerPair_sdiff_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I : Finset V) {t : ℕ} (ht : t < I.card) :
    (I \ (containerPair G I t).1).Nonempty := by
  obtain ⟨hsub, hcard⟩ := containerPair_fst_subset_and_card G I t ht.le
  rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, hcard]
  omega

/-- The `t`-th greedy Kleitman–Winston fingerprint `F_t(I)` of a vertex subset `I` in `G`.
For `t = 0`, `F_0(I) = ∅`; for `0 < t ≤ |I|`, `F_t(I)` inserts the vertex of `I \ F_{t-1}(I)` of
maximum degree in `G[C_{t-1}(I)]` (broken deterministically by a global well-order on `V`); and
for `t > |I|`, `F_t(I) = I`. -/
noncomputable def containerFingerprint {V : Type*} [Fintype V] (G : SimpleGraph V)
    (I : Finset V) (t : ℕ) : Finset V :=
  (containerPair G I t).1

/-- The `t`-th greedy Kleitman–Winston container `C_t(I)` of a vertex subset `I` in `G`.
For `t = 0`, `C_0(I) = V`; for `0 < t ≤ |I|`, `C_t(I)` removes from `C_{t-1}(I)` all neighbors
of the `t`-th fingerprint vertex `v_t` as well as all vertices whose degree in `G[C_{t-1}(I)]`
strictly exceeds that of `v_t`; and for `t > |I|`, `C_t(I) = I`. -/
noncomputable def containerSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    (I : Finset V) (t : ℕ) : Finset V :=
  (containerPair G I t).2

/-- The `t`-th vertex `v_t` (`1 ≤ t ≤ |I|`) chosen by the greedy fingerprint/container procedure
on `I` in `G`, selecting a vertex in `I \ F_{t-1}(I)` maximizing degree in `G[C_{t-1}(I)]`. -/
noncomputable def containerVertex {V : Type*} [Fintype V] (G : SimpleGraph V)
    (I : Finset V) (t : ℕ) (ht0 : 1 ≤ t) (htI : t ≤ I.card) : V := by
  classical
  exact maxDegVertex G (I \ G.containerFingerprint I (t - 1)) (G.containerSet I (t - 1))
    (containerPair_sdiff_nonempty G I (by omega))

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (I : Finset V)

@[simp, grind =]
lemma containerFingerprint_zero : G.containerFingerprint I 0 = ∅ := by
  rfl

@[simp, grind =]
lemma containerSet_zero : G.containerSet I 0 = Finset.univ := by
  rfl

@[simp, grind =]
lemma containerFingerprint_eq_of_card_lt {t : ℕ} (ht : I.card < t) :
    G.containerFingerprint I t = I := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hnot : ¬ t' + 1 ≤ I.card := by omega
  simp [containerFingerprint, containerPair, hnot]

@[simp, grind =]
lemma containerSet_eq_of_card_lt {t : ℕ} (ht : I.card < t) :
    G.containerSet I t = I := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hnot : ¬ t' + 1 ≤ I.card := by omega
  simp [containerSet, containerPair, hnot]

@[simp]
lemma containerFingerprint_empty (t : ℕ) : G.containerFingerprint ∅ t = ∅ := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact containerFingerprint_zero G ∅
  · exact containerFingerprint_eq_of_card_lt G ∅ (by simpa using ht)

@[simp]
lemma containerSet_empty_pos {t : ℕ} (ht : 0 < t) : G.containerSet ∅ t = ∅ :=
  containerSet_eq_of_card_lt G ∅ (by simpa using ht)

lemma containerVertex_mem {t : ℕ} (ht0 : 1 ≤ t) (htI : t ≤ I.card) :
    G.containerVertex I t ht0 htI ∈ I := by
  classical
  exact (Finset.mem_sdiff.mp (maxDegVertex_mem _ _ _ _)).1

lemma containerVertex_notMem_containerFingerprint {t : ℕ} (ht0 : 1 ≤ t) (htI : t ≤ I.card) :
    G.containerVertex I t ht0 htI ∉ G.containerFingerprint I (t - 1) := by
  classical
  exact (Finset.mem_sdiff.mp (maxDegVertex_mem _ _ _ _)).2

lemma inducedDeg_le_containerVertex {t : ℕ} (ht0 : 1 ≤ t) (htI : t ≤ I.card) {w : V}
    (hwI : w ∈ I) (hwF : w ∉ G.containerFingerprint I (t - 1)) :
    G.inducedDeg (G.containerSet I (t - 1)) w ≤
      G.inducedDeg (G.containerSet I (t - 1)) (G.containerVertex I t ht0 htI) := by
  classical
  exact inducedDeg_le_maxDegVertex _ _ _ _ (Finset.mem_sdiff.mpr ⟨hwI, hwF⟩)

private lemma containerFingerprint_succ_eq_insert_aux {t : ℕ} (ht : t < I.card) :
    G.containerFingerprint I (t + 1) =
      @insert V (Finset V) (@Finset.instInsert V (Classical.decEq V))
        (G.containerVertex I (t + 1) (Nat.succ_pos t) ht) (G.containerFingerprint I t) := by
  classical
  have ht1 : t + 1 ≤ I.card := ht
  have hsdiff := containerPair_sdiff_nonempty G I ht
  dsimp only [containerFingerprint, containerPair]
  rw [ite_eq_left ht1]
  dsimp only [containerStep]
  rw [dite_eq_left hsdiff]
  rfl

lemma mem_containerFingerprint_succ_iff {t : ℕ} (ht : t < I.card) {w : V} :
    w ∈ G.containerFingerprint I (t + 1) ↔
      w = G.containerVertex I (t + 1) (Nat.succ_pos t) ht ∨ w ∈ G.containerFingerprint I t := by
  classical
  rw [containerFingerprint_succ_eq_insert_aux G I ht]
  exact Finset.mem_insert

lemma coe_containerFingerprint_succ {t : ℕ} (ht : t < I.card) :
    (G.containerFingerprint I (t + 1) : Set V) =
      insert (G.containerVertex I (t + 1) (Nat.succ_pos t) ht)
        (G.containerFingerprint I t : Set V) := by
  ext w
  simp [mem_containerFingerprint_succ_iff G I ht]

lemma containerVertex_mem_containerFingerprint {t : ℕ} (ht0 : 1 ≤ t) (htI : t ≤ I.card) :
    G.containerVertex I t ht0 htI ∈ G.containerFingerprint I t := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  exact (mem_containerFingerprint_succ_iff G I htI).mpr (Or.inl rfl)

lemma mem_containerSet_succ_iff {t : ℕ} (ht : t < I.card) {w : V} :
    w ∈ G.containerSet I (t + 1) ↔
      w ∈ G.containerSet I t ∧
        ¬ G.Adj (G.containerVertex I (t + 1) (Nat.succ_pos t) ht) w ∧
        G.inducedDeg (G.containerSet I t) w ≤
          G.inducedDeg (G.containerSet I t)
            (G.containerVertex I (t + 1) (Nat.succ_pos t) ht) := by
  classical
  have ht1 : t + 1 ≤ I.card := ht
  have hsdiff := containerPair_sdiff_nonempty G I ht
  dsimp only [containerSet, containerPair]
  rw [ite_eq_left ht1]
  dsimp only [containerStep]
  rw [dite_eq_left hsdiff]
  simp only [Finset.mem_filter]
  have hveq : maxDegVertex G (I \ (containerPair G I t).1) (containerPair G I t).2 hsdiff =
      G.containerVertex I (t + 1) (Nat.succ_pos t) ht := by
    dsimp only [containerVertex, containerFingerprint, containerSet]
    rfl
  rw [hveq]
  tauto

lemma mem_containerSet_and_notMem_succ_iff {t : ℕ} (ht : t < I.card) {w : V} :
    w ∈ G.containerSet I t ∧ w ∉ G.containerSet I (t + 1) ↔
      w ∈ G.containerSet I t ∧
        (G.Adj (G.containerVertex I (t + 1) (Nat.succ_pos t) ht) w ∨
          G.inducedDeg (G.containerSet I t)
              (G.containerVertex I (t + 1) (Nat.succ_pos t) ht) <
            G.inducedDeg (G.containerSet I t) w) := by
  rw [mem_containerSet_succ_iff G I ht]
  grind

lemma containerSet_succ_subset_of_lt {t : ℕ} (ht : t < I.card) :
    G.containerSet I (t + 1) ⊆ G.containerSet I t := fun _ hw ↦
  ((mem_containerSet_succ_iff G I ht).mp hw).1

lemma inducedDeg_le_card_sub_containerSet_succ {t : ℕ} (ht : t < I.card) :
    G.inducedDeg (G.containerSet I t) (G.containerVertex I (t + 1) (Nat.succ_pos t) ht) ≤
      (G.containerSet I t).card - (G.containerSet I (t + 1)).card := by
  classical
  have hsub : G.containerSet I (t + 1) ⊆ G.containerSet I t :=
    containerSet_succ_subset_of_lt G I ht
  rw [← Finset.card_sdiff_of_subset hsub]
  refine Finset.card_le_card fun w hw ↦ ?_
  rw [Finset.mem_filter] at hw
  exact Finset.mem_sdiff.mpr
    ((mem_containerSet_and_notMem_succ_iff G I ht).mpr ⟨hw.1, Or.inl hw.2⟩)

end ContainerDefs

/-! ### 3. Inclusion Chain, Closure, and Maximum-Degree Bound -/

section ContainerTheorems

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (I : Finset V)

/-- Every fingerprint `F_t(I)` is a subset of `I`. -/
theorem containerFingerprint_subset (t : ℕ) : G.containerFingerprint I t ⊆ I := by
  rcases le_or_gt t I.card with ht | ht
  · exact (containerPair_fst_subset_and_card G I t ht).1
  · rw [containerFingerprint_eq_of_card_lt G I ht]

/-- The cardinality of the `t`-th fingerprint satisfies `|F_t(I)| = min t |I|`. -/
theorem card_containerFingerprint (t : ℕ) :
    (G.containerFingerprint I t).card = min t I.card := by
  rcases le_or_gt t I.card with ht | ht
  · rw [min_eq_left ht]
    exact (containerPair_fst_subset_and_card G I t ht).2
  · rw [min_eq_right ht.le, containerFingerprint_eq_of_card_lt G I ht]

/-- Once `|I| ≤ t`, the fingerprint stabilizes at `I`. -/
theorem containerFingerprint_eq_of_card_le {t : ℕ} (ht : I.card ≤ t) :
    G.containerFingerprint I t = I :=
  Finset.eq_of_subset_of_card_le (containerFingerprint_subset G I t)
    (by rw [card_containerFingerprint, min_eq_right ht])

/-- The fingerprint sequence `t ↦ F_t(I)` is monotone under inclusion. -/
theorem containerFingerprint_mono : Monotone (G.containerFingerprint I) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rcases lt_or_ge t I.card with ht | ht
  · intro w hw
    exact (mem_containerFingerprint_succ_iff G I ht).mpr (Or.inr hw)
  · rw [containerFingerprint_eq_of_card_le G I ht,
      containerFingerprint_eq_of_card_le G I (Nat.le_succ_of_le ht)]

/-- Any earlier chosen vertex `v_j` (`1 ≤ j ≤ t ≤ |I|`) belongs to `F_t(I)`. -/
lemma containerVertex_mem_containerFingerprint_of_le {j t : ℕ} (hj0 : 1 ≤ j) (hjt : j ≤ t)
    (htI : t ≤ I.card) :
    G.containerVertex I j hj0 (hjt.trans htI) ∈ G.containerFingerprint I t :=
  containerFingerprint_mono G I hjt
    (containerVertex_mem_containerFingerprint G I hj0 (hjt.trans htI))

/-- Every vertex already placed in `F_t(I)` (`t ≤ |I|`) has degree `0` in `G[C_t(I)]`. -/
lemma inducedDeg_containerSet_eq_zero_of_mem_containerFingerprint :
    ∀ {t : ℕ}, t ≤ I.card → ∀ {u : V}, u ∈ G.containerFingerprint I t →
      G.inducedDeg (G.containerSet I t) u = 0
  | 0, _, _, hu => False.elim (Finset.notMem_empty _ hu)
  | t + 1, ht, u, hu => by
    have ht_lt : t < I.card := ht
    rcases (mem_containerFingerprint_succ_iff G I ht_lt).mp hu with rfl | hu'
    · rw [inducedDeg_eq_zero_iff]
      intro w hw
      exact ((mem_containerSet_succ_iff G I ht_lt).mp hw).2.1
    · have ih := inducedDeg_containerSet_eq_zero_of_mem_containerFingerprint
        (Nat.le_of_succ_le ht) hu'
      have hle := inducedDeg_le_of_subset G (containerSet_succ_subset_of_lt G I ht_lt) u
      omega

/-- **Container inclusion:** for every independent set `I` in `G` and every `t : ℕ`,
`I ⊆ C_t(I)`. -/
theorem subset_containerSet_of_isIndepSet {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    ∀ t : ℕ, I ⊆ G.containerSet I t
  | 0 => fun x _ ↦ Finset.mem_univ x
  | t + 1 => by
    rcases lt_or_ge t I.card with ht | ht
    · have ih : I ⊆ G.containerSet I t := subset_containerSet_of_isIndepSet hI t
      intro x hx
      refine (mem_containerSet_succ_iff G I ht).mpr ⟨ih hx, ?_, ?_⟩
      · set v := G.containerVertex I (t + 1) (Nat.succ_pos t) ht
        by_cases hvx : v = x
        · subst hvx; exact G.loopless.irrefl v
        · exact hI (containerVertex_mem G I (Nat.succ_pos t) ht) hx hvx
      · by_cases hxF : x ∈ G.containerFingerprint I t
        · rw [inducedDeg_containerSet_eq_zero_of_mem_containerFingerprint G I ht.le hxF]
          exact Nat.zero_le _
        · exact inducedDeg_le_containerVertex G I (Nat.succ_pos t) ht hx hxF
    · rw [containerSet_eq_of_card_lt G I (by omega)]

/-- For every independent set `I` in `G` and every `t : ℕ`, `F_t(I) ⊆ C_t(I)`. -/
theorem containerFingerprint_subset_containerSet {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (t : ℕ) : G.containerFingerprint I t ⊆ G.containerSet I t :=
  (containerFingerprint_subset G I t).trans (subset_containerSet_of_isIndepSet G hI t)

/-- **Container antitonicity:** for every independent set `I` in `G`, the container sequence
`t ↦ C_t(I)` is antitone under inclusion. -/
theorem containerSet_antitone {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    Antitone (G.containerSet I) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rcases lt_trichotomy t I.card with ht | rfl | ht
  · exact containerSet_succ_subset_of_lt G I ht
  · rw [containerSet_eq_of_card_lt G I (Nat.lt_succ_self _)]
    exact subset_containerSet_of_isIndepSet G hI I.card
  · rw [containerSet_eq_of_card_lt G I ht,
      containerSet_eq_of_card_lt G I (Nat.lt_succ_of_lt ht)]

/-- Full nested inclusion chain for any independent set `I` in `G` and `s ≤ t`:
`F_s(I) ⊆ F_t(I) ⊆ I ⊆ C_t(I) ⊆ C_s(I)`. -/
theorem container_inclusion_chain {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {s t : ℕ}
    (hst : s ≤ t) :
    G.containerFingerprint I s ⊆ G.containerFingerprint I t ∧
      G.containerFingerprint I t ⊆ I ∧
      I ⊆ G.containerSet I t ∧
      G.containerSet I t ⊆ G.containerSet I s :=
  ⟨containerFingerprint_mono G I hst, containerFingerprint_subset G I t,
    subset_containerSet_of_isIndepSet G hI t, containerSet_antitone G hI hst⟩

private lemma maxDegVertex_congr {V : Type*} (G : SimpleGraph V) {S₁ S₂ C₁ C₂ : Finset V}
    (hS : S₁ = S₂) (hC : C₁ = C₂) (h1 : S₁.Nonempty) (h2 : S₂.Nonempty) :
    maxDegVertex G S₁ C₁ h1 = maxDegVertex G S₂ C₂ h2 := by
  subst hS; subst hC; rfl

private lemma containerPair_containerFingerprint_eq_aux {t : ℕ} (ht : t ≤ I.card) :
    ∀ {s : ℕ}, s ≤ t →
      G.containerFingerprint (G.containerFingerprint I t) s = G.containerFingerprint I s ∧
      G.containerSet (G.containerFingerprint I t) s = G.containerSet I s
  | 0, _ => ⟨rfl, rfl⟩
  | s + 1, hs => by
    classical
    obtain ⟨ihF, ihC⟩ := containerPair_containerFingerprint_eq_aux ht (Nat.le_of_succ_le hs)
    set I' := G.containerFingerprint I t
    have hI'_sub : I' ⊆ I := containerFingerprint_subset G I t
    have hI'_card : I'.card = t := by
      rw [card_containerFingerprint, min_eq_left ht]
    have hs_lt_I' : s < I'.card := by rw [hI'_card]; omega
    have hs_lt_I : s < I.card := lt_of_lt_of_le hs ht
    have hvs : G.containerVertex I' (s + 1) (Nat.succ_pos s) hs_lt_I' =
        G.containerVertex I (s + 1) (Nat.succ_pos s) hs_lt_I := by
      dsimp only [containerVertex]
      have hsub_sdiff : I' \ G.containerFingerprint I s ⊆ I \ G.containerFingerprint I s :=
        Finset.sdiff_subset_sdiff hI'_sub Finset.Subset.rfl
      have hv_in_sdiff :
          maxDegVertex G (I \ G.containerFingerprint I s) (G.containerSet I s)
              (containerPair_sdiff_nonempty G I hs_lt_I) ∈
            I' \ G.containerFingerprint I s := by
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · have hv_mem_succ :
              G.containerVertex I (s + 1) (Nat.succ_pos s) hs_lt_I ∈
                G.containerFingerprint I (s + 1) :=
            containerVertex_mem_containerFingerprint G I (Nat.succ_pos s) hs_lt_I
          exact containerFingerprint_mono G I hs hv_mem_succ
        · exact (Finset.mem_sdiff.mp (maxDegVertex_mem _ _ _ _)).2
      have hne' : (I' \ G.containerFingerprint I s).Nonempty := ⟨_, hv_in_sdiff⟩
      calc maxDegVertex G (I' \ G.containerFingerprint I' s) (G.containerSet I' s)
              (containerPair_sdiff_nonempty G I' hs_lt_I')
          = maxDegVertex G (I' \ G.containerFingerprint I s) (G.containerSet I s) hne' :=
            maxDegVertex_congr G (by rw [ihF]) ihC _ hne'
        _ = maxDegVertex G (I \ G.containerFingerprint I s) (G.containerSet I s)
              (containerPair_sdiff_nonempty G I hs_lt_I) :=
            maxDegVertex_eq_of_subset G hsub_sdiff
              (containerPair_sdiff_nonempty G I hs_lt_I) hne' hv_in_sdiff
    refine ⟨?_, ?_⟩
    · ext w
      rw [mem_containerFingerprint_succ_iff G I' hs_lt_I',
        mem_containerFingerprint_succ_iff G I hs_lt_I, hvs, ihF]
    · ext w
      rw [mem_containerSet_succ_iff G I' hs_lt_I',
        mem_containerSet_succ_iff G I hs_lt_I, hvs, ihC]

/-- For every `s ≤ t`, the `s`-th fingerprint of `F_t(I)` agrees with `F_s(I)`. -/
theorem containerFingerprint_containerFingerprint_eq {s t : ℕ} (hst : s ≤ t) :
    G.containerFingerprint (G.containerFingerprint I t) s = G.containerFingerprint I s := by
  rcases le_or_gt t I.card with ht | ht
  · exact (containerPair_containerFingerprint_eq_aux G I ht hst).1
  · rw [containerFingerprint_eq_of_card_lt G I ht]

/-- For every `s ≤ t`, the `s`-th container of `F_t(I)` agrees with `C_s(I)`. -/
theorem containerSet_containerFingerprint_eq_of_le {s t : ℕ} (hst : s ≤ t) :
    G.containerSet (G.containerFingerprint I t) s = G.containerSet I s := by
  rcases le_or_gt t I.card with ht | ht
  · exact (containerPair_containerFingerprint_eq_aux G I ht hst).2
  · rw [containerFingerprint_eq_of_card_lt G I ht]

/-- **Container closure:** for every graph `G`, vertex subset `I`, and `t : ℕ`,
`C_t(F_t(I)) = C_t(I)`. -/
theorem containerSet_containerFingerprint_eq (t : ℕ) :
    G.containerSet (G.containerFingerprint I t) t = G.containerSet I t :=
  containerSet_containerFingerprint_eq_of_le G I le_rfl

/-- Idempotence of the fingerprint map: `F_t(F_t(I)) = F_t(I)`. -/
@[simp]
theorem containerFingerprint_idem (t : ℕ) :
    G.containerFingerprint (G.containerFingerprint I t) t = G.containerFingerprint I t :=
  containerFingerprint_containerFingerprint_eq G I le_rfl

private lemma sum_card_sub_containerSet_succ {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    ∀ k : ℕ,
      ∑ i ∈ Finset.range k, ((G.containerSet I i).card - (G.containerSet I (i + 1)).card) =
        (G.containerSet I 0).card - (G.containerSet I k).card
  | 0 => by simp
  | k + 1 => by
    have hanti := containerSet_antitone G hI
    rw [Finset.sum_range_succ, sum_card_sub_containerSet_succ hI k]
    have hk1 : (G.containerSet I (k + 1)).card ≤ (G.containerSet I k).card :=
      Finset.card_le_card (hanti (Nat.le_succ k))
    have hk0 : (G.containerSet I k).card ≤ (G.containerSet I 0).card :=
      Finset.card_le_card (hanti (Nat.zero_le k))
    omega

/-- **Container degree bound (multiplicative `ℕ` form):** for every independent set `I` in `G`,
every `t : ℕ`, and every `w ∈ C_t(I)`, `t * G.inducedDeg (C_t(I)) w ≤ |V|`. -/
theorem mul_inducedDeg_containerSet_le_card {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (t : ℕ) {w : V} (hw : w ∈ G.containerSet I t) :
    t * G.inducedDeg (G.containerSet I t) w ≤ Fintype.card V := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  · rcases lt_or_ge I.card t with ht_gt | ht_le
    · have hCt : G.containerSet I t = I := containerSet_eq_of_card_lt G I ht_gt
      rw [hCt] at hw ⊢
      rw [hI.inducedDeg_eq_zero Finset.Subset.rfl hw, mul_zero]
      exact Nat.zero_le _
    · have hanti := containerSet_antitone G hI
      have hsum_le :
          ∑ i ∈ Finset.range t, ((G.containerSet I i).card - (G.containerSet I (i + 1)).card) ≤
            Fintype.card V := by
        rw [sum_card_sub_containerSet_succ G hI t, containerSet_zero, Finset.card_univ]
        exact Nat.sub_le _ _
      have hex_j :
          ∃ j ∈ Finset.range t,
            t * ((G.containerSet I j).card - (G.containerSet I (j + 1)).card) ≤ Fintype.card V := by
        by_contra hnot
        push Not at hnot
        have hlt_sum :
            ∑ _i ∈ Finset.range t, (Fintype.card V + 1) ≤
              ∑ i ∈ Finset.range t,
                t * ((G.containerSet I i).card - (G.containerSet I (i + 1)).card) :=
          Finset.sum_le_sum fun i hi ↦ hnot i hi
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum] at hlt_sum
        have hmul_le :
            t * ∑ i ∈ Finset.range t,
                ((G.containerSet I i).card - (G.containerSet I (i + 1)).card) ≤
              t * Fintype.card V :=
          Nat.mul_le_mul_left t hsum_le
        exact absurd (Nat.le_of_mul_le_mul_left (hlt_sum.trans hmul_le) ht_pos)
          (Nat.not_succ_le_self _)
      obtain ⟨j, hj, hj_bound⟩ := hex_j
      have hj_lt : j < t := Finset.mem_range.mp hj
      have hj_lt_I : j < I.card := lt_of_lt_of_le hj_lt ht_le
      have hCt_sub_Cj1 : G.containerSet I t ⊆ G.containerSet I (j + 1) := hanti hj_lt
      have hCt_sub_Cj : G.containerSet I t ⊆ G.containerSet I j := hanti hj_lt.le
      have hw_Cj1 : w ∈ G.containerSet I (j + 1) := hCt_sub_Cj1 hw
      have hdeg_le :
          G.inducedDeg (G.containerSet I t) w ≤
            (G.containerSet I j).card - (G.containerSet I (j + 1)).card := by
        calc G.inducedDeg (G.containerSet I t) w
            ≤ G.inducedDeg (G.containerSet I j) w := inducedDeg_le_of_subset G hCt_sub_Cj w
          _ ≤ G.inducedDeg (G.containerSet I j)
                (G.containerVertex I (j + 1) (Nat.succ_pos j) hj_lt_I) :=
              ((mem_containerSet_succ_iff G I hj_lt_I).mp hw_Cj1).2.2
          _ ≤ (G.containerSet I j).card - (G.containerSet I (j + 1)).card :=
              inducedDeg_le_card_sub_containerSet_succ G I hj_lt_I
      exact (Nat.mul_le_mul_left t hdeg_le).trans hj_bound

/-- **Container degree bound (division `ℕ` form):** for every independent set `I` in `G`,
every `t ≥ 1`, and every `w ∈ C_t(I)`, `G.inducedDeg (C_t(I)) w ≤ |V| / t`. -/
theorem inducedDeg_containerSet_le_div {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {t : ℕ} (ht : 1 ≤ t) {w : V} (hw : w ∈ G.containerSet I t) :
    G.inducedDeg (G.containerSet I t) w ≤ Fintype.card V / t :=
  (Nat.le_div_iff_mul_le ht).mpr (by
    rw [mul_comm]; exact mul_inducedDeg_containerSet_le_card G hI t hw)

/-- **Container degree bound (multiplicative `ℝ` form):** for every independent set `I` in `G`,
every `t : ℕ`, and every `w ∈ C_t(I)`, `(t : ℝ) * (G.inducedDeg (C_t(I)) w : ℝ) ≤ |V|`. -/
theorem mul_inducedDeg_containerSet_le_card_real {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (t : ℕ) {w : V} (hw : w ∈ G.containerSet I t) :
    (t : ℝ) * (G.inducedDeg (G.containerSet I t) w : ℝ) ≤ (Fintype.card V : ℝ) := by
  exact_mod_cast mul_inducedDeg_containerSet_le_card G hI t hw

/-- **Container degree bound (division `ℝ` form):** for every independent set `I` in `G`,
every `t ≥ 1`, and every `w ∈ C_t(I)`, `(G.inducedDeg (C_t(I)) w : ℝ) ≤ |V| / t`. -/
theorem inducedDeg_containerSet_le_div_real {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {t : ℕ} (ht : 1 ≤ t) {w : V} (hw : w ∈ G.containerSet I t) :
    (G.inducedDeg (G.containerSet I t) w : ℝ) ≤ (Fintype.card V : ℝ) / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  refine (le_div_iff₀ ht_pos).mpr ?_
  rw [mul_comm]
  exact mul_inducedDeg_containerSet_le_card_real G hI t hw

/-- **Container degree bound (multiplicative `ℕ` form via `Set.ncard`):** for every independent
set `I` in `G`, every `t : ℕ`, and every `w : C_t(I)`,
`t * ((G.induce C_t(I)).neighborSet w).ncard ≤ |V|`. -/
theorem mul_ncard_neighborSet_induce_containerSet_le_card {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (t : ℕ) (w : (G.containerSet I t : Set V)) :
    t * ((G.induce (G.containerSet I t : Set V)).neighborSet w).ncard ≤ Fintype.card V := by
  rw [← inducedDeg_eq_ncard_neighborSet G (G.containerSet I t) w.property]
  exact mul_inducedDeg_containerSet_le_card G hI t w.property

/-- **Container degree bound (division `ℕ` form via `Set.ncard`):** for every independent set
`I` in `G`, every `t ≥ 1`, and every `w : C_t(I)`,
`((G.induce C_t(I)).neighborSet w).ncard ≤ |V| / t`. -/
theorem ncard_neighborSet_induce_containerSet_le_div {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) {t : ℕ} (ht : 1 ≤ t) (w : (G.containerSet I t : Set V)) :
    ((G.induce (G.containerSet I t : Set V)).neighborSet w).ncard ≤ Fintype.card V / t := by
  rw [← inducedDeg_eq_ncard_neighborSet G (G.containerSet I t) w.property]
  exact inducedDeg_containerSet_le_div G hI ht w.property

/-- **Container degree bound (multiplicative `ℝ` form via `Set.ncard`):** for every independent
set `I` in `G`, every `t : ℕ`, and every `w : C_t(I)`,
`(t : ℝ) * (((G.induce C_t(I)).neighborSet w).ncard : ℝ) ≤ |V|`. -/
theorem mul_ncard_neighborSet_induce_containerSet_le_card_real {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (t : ℕ) (w : (G.containerSet I t : Set V)) :
    (t : ℝ) * (((G.induce (G.containerSet I t : Set V)).neighborSet w).ncard : ℝ) ≤
      (Fintype.card V : ℝ) := by
  exact_mod_cast mul_ncard_neighborSet_induce_containerSet_le_card G hI t w

/-- **Container degree bound (division `ℝ` form via `Set.ncard`):** for every independent set
`I` in `G`, every `t ≥ 1`, and every `w : C_t(I)`,
`(((G.induce C_t(I)).neighborSet w).ncard : ℝ) ≤ |V| / t`. -/
theorem ncard_neighborSet_induce_containerSet_le_div_real {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) {t : ℕ} (ht : 1 ≤ t) (w : (G.containerSet I t : Set V)) :
    (((G.induce (G.containerSet I t : Set V)).neighborSet w).ncard : ℝ) ≤
      (Fintype.card V : ℝ) / (t : ℝ) := by
  rw [← inducedDeg_eq_ncard_neighborSet G (G.containerSet I t) w.property]
  exact inducedDeg_containerSet_le_div_real G hI ht w.property

/-- **Container degree bound (multiplicative `ℕ` form via `SimpleGraph.degree`):** for every
independent set `I` in `G`, every `t : ℕ`, and every `w ∈ C_t(I)`,
`t * (G.induce C_t(I)).degree ⟨w, hw⟩ ≤ |V|`. -/
theorem mul_degree_induce_containerSet_le_card {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (t : ℕ) {w : V} (hw : w ∈ G.containerSet I t)
    [Fintype ((G.induce (G.containerSet I t : Set V)).neighborSet ⟨w, hw⟩)] :
    t * (G.induce (G.containerSet I t : Set V)).degree ⟨w, hw⟩ ≤ Fintype.card V := by
  rw [← inducedDeg_eq_degree_induce G (G.containerSet I t) hw]
  exact mul_inducedDeg_containerSet_le_card G hI t hw

/-- **Container degree bound (division `ℕ` form via `SimpleGraph.degree`):** for every
independent set `I` in `G`, every `t ≥ 1`, and every `w ∈ C_t(I)`,
`(G.induce C_t(I)).degree ⟨w, hw⟩ ≤ |V| / t`. -/
theorem degree_induce_containerSet_le_div {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {t : ℕ} (ht : 1 ≤ t) {w : V} (hw : w ∈ G.containerSet I t)
    [Fintype ((G.induce (G.containerSet I t : Set V)).neighborSet ⟨w, hw⟩)] :
    (G.induce (G.containerSet I t : Set V)).degree ⟨w, hw⟩ ≤ Fintype.card V / t := by
  rw [← inducedDeg_eq_degree_induce G (G.containerSet I t) hw]
  exact inducedDeg_containerSet_le_div G hI ht hw

/-- **Container degree bound (multiplicative `ℝ` form via `SimpleGraph.degree`):** for every
independent set `I` in `G`, every `t : ℕ`, and every `w ∈ C_t(I)`,
`(t : ℝ) * ((G.induce C_t(I)).degree ⟨w, hw⟩ : ℝ) ≤ |V|`. -/
theorem mul_degree_induce_containerSet_le_card_real {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (t : ℕ) {w : V} (hw : w ∈ G.containerSet I t)
    [Fintype ((G.induce (G.containerSet I t : Set V)).neighborSet ⟨w, hw⟩)] :
    (t : ℝ) * ((G.induce (G.containerSet I t : Set V)).degree ⟨w, hw⟩ : ℝ) ≤
      (Fintype.card V : ℝ) := by
  exact_mod_cast mul_degree_induce_containerSet_le_card G hI t hw

/-- **Container degree bound (division `ℝ` form via `SimpleGraph.degree`):** for every
independent set `I` in `G`, every `t ≥ 1`, and every `w ∈ C_t(I)`,
`((G.induce C_t(I)).degree ⟨w, hw⟩ : ℝ) ≤ |V| / t`. -/
theorem degree_induce_containerSet_le_div_real {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {t : ℕ} (ht : 1 ≤ t) {w : V} (hw : w ∈ G.containerSet I t)
    [Fintype ((G.induce (G.containerSet I t : Set V)).neighborSet ⟨w, hw⟩)] :
    ((G.induce (G.containerSet I t : Set V)).degree ⟨w, hw⟩ : ℝ) ≤
      (Fintype.card V : ℝ) / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  refine (le_div_iff₀ ht_pos).mpr ?_
  rw [mul_comm]
  exact mul_degree_induce_containerSet_le_card_real G hI t hw

end ContainerTheorems

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

/-- Active `[Nontrivial]` witness on the 4-vertex path `0 - 1 - 2 - 3` (`SimpleGraph (Fin 4)`):
for the independent set `I = {0, 2}`, step `1` selects `v_1 = 2`, giving `F_1(I) = {2}`,
`C_1(I) = {0, 2}`, and `C_1(F_1(I)) = C_1(I)`. -/
theorem container_witness_pathFour :
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun a b ↦ a.val + 1 = b.val)
    let I : Finset (Fin 4) := {0, 2}
    G.IsIndepSet (I : Set (Fin 4)) ∧
      G.containerFingerprint I 1 = {2} ∧
      G.containerSet I 1 = {0, 2} ∧
      G.containerSet (G.containerFingerprint I 1) 1 = G.containerSet I 1 := by
  classical
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun a b ↦ a.val + 1 = b.val)
  let I : Finset (Fin 4) := {0, 2}
  have hI : G.IsIndepSet (I : Set (Fin 4)) := by
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;> simp [I, G] at ha hb hab ⊢
  have hdeg0 : G.inducedDeg Finset.univ 0 = 1 := by
    rw [inducedDeg_def,
      show {w | w ∈ ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) ∧ G.Adj 0 w} = {1} from
        Set.ext fun w ↦ by fin_cases w <;> simp [G],
      Set.ncard_singleton]
  have hdeg2 : G.inducedDeg Finset.univ 2 = 2 := by
    rw [inducedDeg_def,
      show {w | w ∈ ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) ∧ G.Adj 2 w} = {1, 3} from
        Set.ext fun w ↦ by fin_cases w <;> simp [G],
      Set.ncard_pair (by decide : (1 : Fin 4) ≠ 3)]
  have hlt : (0 : ℕ) < I.card := by decide
  have hv1 : G.containerVertex I 1 (Nat.succ_pos 0) hlt = 2 := by
    have hmem := containerVertex_mem G I (Nat.succ_pos 0) hlt
    have hmax := inducedDeg_le_containerVertex G I (Nat.succ_pos 0) hlt
      (by simp [I] : (2 : Fin 4) ∈ I) (by simp)
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h2
    · exfalso
      rw [h0, containerSet_zero, hdeg0, hdeg2] at hmax
      omega
    · exact h2
  have hF1 : G.containerFingerprint I 1 = {2} := by
    ext w
    rw [mem_containerFingerprint_succ_iff G I hlt, hv1]
    simp
  have hC1 : G.containerSet I 1 = {0, 2} := by
    ext w
    rw [mem_containerSet_succ_iff G I hlt, hv1, containerSet_zero]
    have h2 : G.inducedDeg Finset.univ 2 = 2 := hdeg2
    have h0 : G.inducedDeg Finset.univ 0 = 1 := hdeg0
    fin_cases w <;> simp [G, h0, h2]
  exact ⟨hI, hF1, hC1, containerSet_containerFingerprint_eq G I 1⟩

/-- Active `[Nontrivial]` witness on `Fin 4` with two disjoint edges `{0, 1}` and `{2, 3}`:
for `I = {0}`, `C_1(I) = {0, 2, 3}` retains a genuine edge `{2, 3}` of positive degree `1 ≤ 4 / 1`,
and illustrates why `1 ≤ t` is sharp in the division bound (at `t = 0`,
`deg_{G[C_0]}(0) = 1 > 4 / 0`). -/
theorem container_witness_twoEdges_and_zero_div_sharpness :
    let G : SimpleGraph (Fin 4) :=
      SimpleGraph.fromRel (fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3))
    let I : Finset (Fin 4) := {0}
    G.IsIndepSet (I : Set (Fin 4)) ∧
      G.containerFingerprint I 1 = {0} ∧
      G.containerSet I 1 = {0, 2, 3} ∧
      G.inducedDeg (G.containerSet I 1) 2 = 1 ∧
      G.inducedDeg (G.containerSet I 1) 2 ≤ Fintype.card (Fin 4) / 1 ∧
      ¬ (G.inducedDeg (G.containerSet I 0) 0 ≤ Fintype.card (Fin 4) / 0) := by
  classical
  let G : SimpleGraph (Fin 4) :=
    SimpleGraph.fromRel (fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3))
  let I : Finset (Fin 4) := {0}
  have hI : G.IsIndepSet (I : Set (Fin 4)) := by simp [I, IsIndepSet]
  have hlt : (0 : ℕ) < I.card := by decide
  have hv1 : G.containerVertex I 1 (Nat.succ_pos 0) hlt = 0 := by
    simpa [I] using containerVertex_mem G I (Nat.succ_pos 0) hlt
  have hF1 : G.containerFingerprint I 1 = {0} := by
    ext w
    rw [mem_containerFingerprint_succ_iff G I hlt, hv1]
    simp
  have hdeg_all : ∀ w : Fin 4, G.inducedDeg Finset.univ w = 1 := fun w ↦ by
    rw [inducedDeg_def]
    have hw : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by fin_cases w <;> simp
    rcases hw with rfl | rfl | rfl | rfl
    · rw [show {u | u ∈ ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) ∧ G.Adj 0 u} = {1} from
          Set.ext fun u ↦ by fin_cases u <;> simp [G], Set.ncard_singleton]
    · rw [show {u | u ∈ ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) ∧ G.Adj 1 u} = {0} from
          Set.ext fun u ↦ by fin_cases u <;> simp [G], Set.ncard_singleton]
    · rw [show {u | u ∈ ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) ∧ G.Adj 2 u} = {3} from
          Set.ext fun u ↦ by fin_cases u <;> simp [G], Set.ncard_singleton]
    · rw [show {u | u ∈ ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) ∧ G.Adj 3 u} = {2} from
          Set.ext fun u ↦ by fin_cases u <;> simp [G], Set.ncard_singleton]
  have hC1 : G.containerSet I 1 = {0, 2, 3} := by
    ext w
    rw [mem_containerSet_succ_iff G I hlt, hv1, containerSet_zero, hdeg_all w, hdeg_all 0]
    fin_cases w <;> simp [G]
  have hdeg2_C1 : G.inducedDeg (G.containerSet I 1) 2 = 1 := by
    rw [hC1, inducedDeg_def]
    have hs : {w | w ∈ (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) ∧ G.Adj 2 w} = {3} := by
      ext w; fin_cases w <;> simp [G]
    rw [hs, Set.ncard_singleton]
  refine ⟨hI, hF1, hC1, hdeg2_C1, ?_, ?_⟩
  · exact inducedDeg_containerSet_le_div G hI le_rfl (by rw [hC1]; simp)
  · rw [containerSet_zero, hdeg_all 0]; decide

/-- Negative sharpness witness for the independence assumption in
`subset_containerSet_of_isIndepSet`: on `⊤ : SimpleGraph (Fin 4)`, `I = Finset.univ` is not
independent and fails `I ⊆ C_1(I)`. -/
theorem not_subset_containerSet_top_fin_four :
    let G : SimpleGraph (Fin 4) := ⊤
    let I : Finset (Fin 4) := Finset.univ
    ¬ G.IsIndepSet (I : Set (Fin 4)) ∧ ¬ (I ⊆ G.containerSet I 1) := by
  let G : SimpleGraph (Fin 4) := ⊤
  let I : Finset (Fin 4) := Finset.univ
  refine ⟨?_, ?_⟩
  · intro hI
    exact hI (Finset.mem_coe.mpr (Finset.mem_univ (0 : Fin 4)))
      (Finset.mem_coe.mpr (Finset.mem_univ (1 : Fin 4))) (by decide) (by decide)
  · intro hsub
    have hlt : (0 : ℕ) < I.card := by decide
    set v := G.containerVertex I 1 (Nat.succ_pos 0) hlt
    have hv_ne : ∃ w : Fin 4, w ≠ v := by
      by_cases hv0 : v = 0
      · exact ⟨1, by simp [hv0]⟩
      · exact ⟨0, Ne.symm hv0⟩
    obtain ⟨w, hwv⟩ := hv_ne
    have hwC1 : w ∈ G.containerSet I 1 := hsub (Finset.mem_univ w)
    exact ((mem_containerSet_succ_iff G I hlt).mp hwC1).2.1 hwv.symm

end Witnesses

end SimpleGraph
