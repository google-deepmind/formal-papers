module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Matchings and Degree-Conditioned Uniform Random Hypergraphs

Theory (under standard Lean axioms) of matchings, perfect-matching enumeration, and vertex-wise
degree-conditioned
uniform `m`-edge `r`-uniform random hypergraphs on `TauCeti.UniformHypergraph`.

## Main declarations

- `TauCeti.UniformHypergraph.IsMatching`, `IsPerfectMatching`, `perfectMatchings`,
  `perfectMatchingCount`, `isMatching_map_mapEquiv_iff`, `isPerfectMatching_map_mapEquiv_iff`,
  `perfectMatchingCount_mapEquiv`, `complete_perfectMatchingCount_mul_eq_factorial`
- `TauCeti.UniformHypergraph.mEdgeFinset`, `uniformProb`, `uniformCondProb`,
  `uniformCondProb_false`, `uniformCondProb_true_of_pos`, `MinDegreeAtLeast`,
  `minDegreeAtLeast_mapEquiv_iff`, `shamirTargetBound`
- `TauCeti.UniformHypergraph.exists_mem_mEdgeFinset_forall_div_le_degree`,
  `uniformProb_minDegreeAtLeast_pos`, `uniformProb_minDegreeAtLeast_eq_zero_of_sum_gt`,
  `uniformCondProb_one_card_perfectMatchingCount_eq_one`,
  `exists_circulant_two_mem_mEdgeFinset`, `not_conditioned_shamir_bound_without_dvd`
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Matchings, perfect matchings, and relabelling invariants -/

section Matchings

variable {r : ℕ} {U V : Type*}

/-- A finite edge subset `M ⊆ H.edges` is a **matching** of `H` if its hyperedges are pairwise
disjoint. -/
def IsMatching (H : UniformHypergraph r V) (M : Finset (Finset V)) : Prop :=
  M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id

/-- Definitional unfolding of `H.IsMatching M`. -/
lemma isMatching_def (H : UniformHypergraph r V) (M : Finset (Finset V)) :
    H.IsMatching M = (M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id) := by rfl

/-- Characterization of `H.IsMatching M` as edge containment and pairwise disjointness. -/
@[grind =] lemma isMatching_iff {H : UniformHypergraph r V} {M : Finset (Finset V)} :
    H.IsMatching M ↔ M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id := Iff.rfl

/-- The empty edge set is a matching of every `r`-uniform hypergraph. -/
lemma isMatching_empty (H : UniformHypergraph r V) : H.IsMatching ∅ :=
  ⟨empty_subset _, by simp⟩

/-- Every subset of a matching of `H` is a matching of `H`. -/
lemma IsMatching.subset {H : UniformHypergraph r V} {M M' : Finset (Finset V)}
    (hM : H.IsMatching M) (hsub : M' ⊆ M) : H.IsMatching M' := ⟨hsub.trans hM.1, hM.2.subset hsub⟩

/-- A matching of `H₁` remains a matching of any superhypergraph `H₂` with `H₁.edges ⊆ H₂.edges`. -/
lemma IsMatching.mono {H₁ H₂ : UniformHypergraph r V} {M : Finset (Finset V)}
    (hH : H₁.edges ⊆ H₂.edges) (hM : H₁.IsMatching M) : H₂.IsMatching M := ⟨hM.1.trans hH, hM.2⟩

/-- The union of all hyperedges in a matching `M` of an `r`-uniform hypergraph has size `#M * r`. -/
lemma IsMatching.card_biUnion [DecidableEq V] {H : UniformHypergraph r V} {M : Finset (Finset V)}
    (hM : H.IsMatching M) : #(M.biUnion id) = #M * r := by
  rw [Finset.card_biUnion hM.2]; dsimp only [id]
  rw [sum_congr rfl (fun e he ↦ H.edge_card e (hM.1 he)), sum_const, smul_eq_mul]

/-- In any matching `M` on a finite vertex type `V`, `#M * r ≤ Fintype.card V`. -/
theorem IsMatching.card_mul_le [Fintype V] {H : UniformHypergraph r V} {M : Finset (Finset V)}
    (hM : H.IsMatching M) : #M * r ≤ Fintype.card V := by
  classical rw [← hM.card_biUnion, ← card_univ]; exact card_le_card (subset_univ _)

/-- A finite edge subset `M` is a **perfect matching** of `H` if `M` is a matching of `H` and every
vertex `v : V` belongs to some hyperedge in `M`. -/
def IsPerfectMatching (H : UniformHypergraph r V) (M : Finset (Finset V)) : Prop :=
  H.IsMatching M ∧ ∀ v : V, ∃ e ∈ M, v ∈ e

/-- Definitional unfolding of `H.IsPerfectMatching M`. -/
lemma isPerfectMatching_def (H : UniformHypergraph r V) (M : Finset (Finset V)) :
    H.IsPerfectMatching M = (H.IsMatching M ∧ ∀ v : V, ∃ e ∈ M, v ∈ e) := by rfl

/-- Characterization of `H.IsPerfectMatching M`. -/
@[grind =] lemma isPerfectMatching_iff {H : UniformHypergraph r V} {M : Finset (Finset V)} :
    H.IsPerfectMatching M ↔ H.IsMatching M ∧ ∀ v : V, ∃ e ∈ M, v ∈ e := Iff.rfl

/-- On a finite vertex type with decidable equality, `M` is a perfect matching of `H` iff `M` is a
matching of `H` whose disjoint union equals `Finset.univ`. -/
theorem isPerfectMatching_iff_biUnion_eq_univ [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {M : Finset (Finset V)} :
    H.IsPerfectMatching M ↔ H.IsMatching M ∧ M.biUnion id = univ := by
  rw [isPerfectMatching_iff, eq_univ_iff_forall]; simp [mem_biUnion]

/-- Every perfect matching `M` on a finite vertex type `V` satisfies `#M * r = Fintype.card V`. -/
theorem IsPerfectMatching.card_mul_eq [Fintype V] {H : UniformHypergraph r V}
    {M : Finset (Finset V)} (hM : H.IsPerfectMatching M) : #M * r = Fintype.card V := by
  classical rw [← hM.1.card_biUnion, (isPerfectMatching_iff_biUnion_eq_univ.mp hM).2, card_univ]

/-- On a finite vertex type `V`, `M` is a perfect matching of `H` iff `M` is a matching of `H` and
`#M * r = Fintype.card V`. -/
theorem isPerfectMatching_iff_card_mul_eq [Fintype V] {H : UniformHypergraph r V}
    {M : Finset (Finset V)} :
    H.IsPerfectMatching M ↔ H.IsMatching M ∧ #M * r = Fintype.card V := by
  classical
  refine ⟨fun hM ↦ ⟨hM.1, hM.card_mul_eq⟩, fun ⟨hM, hcard⟩ ↦ ?_⟩
  exact isPerfectMatching_iff_biUnion_eq_univ.mpr
    ⟨hM, eq_of_subset_of_card_le (subset_univ _) (by rw [hM.card_biUnion, hcard, card_univ])⟩

/-- For `1 ≤ r`, any perfect matching `M` on a finite vertex type `V` has `#M = Fintype.card V / r`.
-/
theorem IsPerfectMatching.card_eq_div [Fintype V] {H : UniformHypergraph r V}
    {M : Finset (Finset V)} (hM : H.IsPerfectMatching M) (hr : 1 ≤ r) :
    #M = Fintype.card V / r := by rw [← hM.card_mul_eq, Nat.mul_div_cancel _ hr]

/-- If `H` admits a perfect matching `M` on a finite vertex type `V`, then `r ∣ Fintype.card V`. -/
theorem IsPerfectMatching.dvd_card [Fintype V] {H : UniformHypergraph r V}
    {M : Finset (Finset V)} (hM : H.IsPerfectMatching M) : r ∣ Fintype.card V :=
  ⟨#M, by rw [← hM.card_mul_eq, mul_comm]⟩

/-- The finite set of all perfect matchings of an `r`-uniform hypergraph `H`. -/
noncomputable def perfectMatchings (H : UniformHypergraph r V) : Finset (Finset (Finset V)) := by
  classical exact H.edges.powerset.filter H.IsPerfectMatching

/-- Definitional unfolding of `H.perfectMatchings`. -/
lemma perfectMatchings_def (H : UniformHypergraph r V) :
    H.perfectMatchings =
      @Finset.filter _ H.IsPerfectMatching (Classical.decPred _) H.edges.powerset := by rfl

/-- Membership characterization of `H.perfectMatchings`. -/
@[simp, grind =] lemma mem_perfectMatchings_iff {H : UniformHypergraph r V}
    {M : Finset (Finset V)} : M ∈ H.perfectMatchings ↔ H.IsPerfectMatching M := by
  rw [perfectMatchings_def, @Finset.mem_filter _ _ (Classical.decPred _), mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩

/-- The number `Φ(H)` of perfect matchings of an `r`-uniform hypergraph `H`. -/
noncomputable def perfectMatchingCount (H : UniformHypergraph r V) : ℕ := #H.perfectMatchings

/-- Definitional unfolding of `H.perfectMatchingCount`. -/
lemma perfectMatchingCount_def (H : UniformHypergraph r V) :
    H.perfectMatchingCount = #H.perfectMatchings := by rfl

/-- `H.perfectMatchingCount` is strictly positive if and only if `H` admits a perfect matching. -/
theorem perfectMatchingCount_pos_iff {H : UniformHypergraph r V} :
    0 < H.perfectMatchingCount ↔ ∃ M, H.IsPerfectMatching M := by
  simp only [perfectMatchingCount_def, card_pos, Finset.Nonempty, mem_perfectMatchings_iff]

/-- If `r` does not divide `Fintype.card V`, then `H.perfectMatchingCount = 0`. -/
theorem perfectMatchingCount_eq_zero_of_not_dvd [Fintype V] (H : UniformHypergraph r V)
    (hdvd : ¬ r ∣ Fintype.card V) : H.perfectMatchingCount = 0 := by
  rw [perfectMatchingCount_def, card_eq_zero, eq_empty_iff_forall_notMem]
  exact fun _ hM ↦ hdvd (mem_perfectMatchings_iff.mp hM).dvd_card

/-- On any nonempty vertex type `V`, every `0`-uniform hypergraph has `0` perfect matchings. -/
@[simp] theorem perfectMatchingCount_zero_of_nonempty [Nonempty V] (H : UniformHypergraph 0 V) :
    H.perfectMatchingCount = 0 := by
  let ⟨v⟩ := ‹Nonempty V›
  rw [perfectMatchingCount_def, card_eq_zero, eq_empty_iff_forall_notMem]; intro M hM
  rcases (mem_perfectMatchings_iff.mp hM) with ⟨hmatch, hcov⟩; rcases hcov v with ⟨e, heM, hve⟩
  exact notMem_empty v (card_eq_zero.mp (H.edge_card e (hmatch.1 heM)) ▸ hve)

/-- On an empty vertex type `V` with `1 ≤ r`, every `r`-uniform hypergraph has unique perfect
matching `∅` and `perfectMatchingCount = 1`. -/
theorem perfectMatchingCount_of_isEmpty [IsEmpty V] (H : UniformHypergraph r V) (hr : 1 ≤ r) :
    H.perfectMatchingCount = 1 := by
  have hpm : H.perfectMatchings = {∅} := by
    ext M; rw [mem_perfectMatchings_iff, mem_singleton]
    refine ⟨fun hM ↦ eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_,
      fun h ↦ h ▸ ⟨isMatching_empty H, fun v ↦ isEmptyElim v⟩⟩
    obtain ⟨v, _⟩ := card_pos.mp (H.edge_card e (hM.1.1 he) ▸ hr); exact isEmptyElim v
  rw [perfectMatchingCount_def, hpm, card_singleton]

/-- Edge-inclusion monotonicity: `H₁.edges ⊆ H₂.edges → H₁.perfectMatchingCount ≤
H₂.perfectMatchingCount`. -/
theorem perfectMatchingCount_mono {H₁ H₂ : UniformHypergraph r V} (h : H₁.edges ⊆ H₂.edges) :
    H₁.perfectMatchingCount ≤ H₂.perfectMatchingCount :=
  card_le_card fun _ hM ↦ mem_perfectMatchings_iff.mpr
    ⟨(mem_perfectMatchings_iff.mp hM).1.mono h, (mem_perfectMatchings_iff.mp hM).2⟩

/-- Pushing forward `M` along `φ : U ≃ V` yields a matching of `F.mapEquiv φ` if and only if `M` is
a matching of `F`. -/
@[simp, grind =] theorem isMatching_map_mapEquiv_iff (φ : U ≃ V) (F : UniformHypergraph r U)
    (M : Finset (Finset U)) :
    (F.mapEquiv φ).IsMatching (M.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding) ↔
      F.IsMatching M := by
  let emb : Finset U ↪ Finset V := (Finset.mapEmbedding φ.toEmbedding).toEmbedding
  have hsub : M.map emb ⊆ (F.mapEquiv φ).edges ↔ M ⊆ F.edges :=
    ⟨fun h e he ↦ map_mem_mapEquiv_edges_iff.mp (h (mem_map_of_mem emb he)), fun h _ he' ↦ by
      rcases mem_map.mp he' with ⟨e, he, rfl⟩; exact map_mem_mapEquiv_edges_iff.mpr (h he)⟩
  have hdisj : ((M.map emb : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id ↔
      (M : Set (Finset U)).PairwiseDisjoint id := by
    refine ⟨fun hd e₁ he₁ e₂ he₂ hne ↦ ?_, fun hd e₁' he₁' e₂' he₂' hne ↦ ?_⟩
    · have h := hd (mem_map_of_mem emb he₁) (mem_map_of_mem emb he₂) (fun h ↦ hne (emb.injective h))
      exact disjoint_left.mpr fun u hu₁ hu₂ ↦ disjoint_left.mp h
        (mem_map.mpr ⟨u, hu₁, rfl⟩) (mem_map.mpr ⟨u, hu₂, rfl⟩)
    · rcases mem_map.mp he₁' with ⟨e₁, he₁, rfl⟩; rcases mem_map.mp he₂' with ⟨e₂, he₂, rfl⟩
      have h := hd he₁ he₂ (fun h ↦ hne (congrArg emb h))
      refine disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      rcases mem_map.mp hv₁ with ⟨u₁, hu₁, rfl⟩; rcases mem_map.mp hv₂ with ⟨u₂, hu₂, hEq⟩
      exact disjoint_left.mp h hu₁ (φ.injective hEq.symm ▸ hu₂)
  change (F.mapEquiv φ).IsMatching (M.map emb) ↔ F.IsMatching M
  rw [isMatching_iff, isMatching_iff, hsub, hdisj]

/-- Pushing forward `M` along `φ : U ≃ V` yields a perfect matching of `F.mapEquiv φ` if and only
if `M` is a perfect matching of `F`. -/
@[simp, grind =] theorem isPerfectMatching_map_mapEquiv_iff (φ : U ≃ V) (F : UniformHypergraph r U)
    (M : Finset (Finset U)) :
    (F.mapEquiv φ).IsPerfectMatching (M.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding) ↔
      F.IsPerfectMatching M := by
  let emb : Finset U ↪ Finset V := (Finset.mapEmbedding φ.toEmbedding).toEmbedding
  have hcov : (∀ v : V, ∃ e' ∈ M.map emb, v ∈ e') ↔ ∀ u : U, ∃ e ∈ M, u ∈ e := by
    refine ⟨fun hc u ↦ ?_, fun hc v ↦ ?_⟩
    · rcases hc (φ u) with ⟨_, he', hu'⟩; rcases mem_map.mp he' with ⟨e, he, rfl⟩
      rcases mem_map.mp hu' with ⟨u₀, hu₀, hEq⟩; exact ⟨e, he, φ.injective hEq ▸ hu₀⟩
    · rcases hc (φ.symm v) with ⟨e, he, hu⟩
      exact ⟨emb e, mem_map_of_mem emb he, mem_map.mpr ⟨φ.symm v, hu, φ.apply_symm_apply v⟩⟩
  rw [isPerfectMatching_iff, isPerfectMatching_iff, isMatching_map_mapEquiv_iff]
  exact and_congr_right' hcov

/-- Pushing forward an `r`-uniform hypergraph along `φ : U ≃ V` preserves `perfectMatchingCount`. -/
@[simp, grind =] theorem perfectMatchingCount_mapEquiv (φ : U ≃ V) (F : UniformHypergraph r U) :
    (F.mapEquiv φ).perfectMatchingCount = F.perfectMatchingCount := by
  rw [perfectMatchingCount_def, perfectMatchingCount_def]; symm
  let emb : Finset U ↪ Finset V := (Finset.mapEmbedding φ.toEmbedding).toEmbedding
  refine card_bij (fun M _ ↦ M.map emb)
    (fun M hM ↦ mem_perfectMatchings_iff.mpr
      ((isPerfectMatching_map_mapEquiv_iff φ F M).mpr (mem_perfectMatchings_iff.mp hM)))
    (fun _ _ _ _ h ↦ map_injective emb h) fun M' hM' ↦ ?_
  let embInv : Finset V ↪ Finset U := (Finset.mapEmbedding φ.symm.toEmbedding).toEmbedding
  have hinv : (M'.map embInv).map emb = M' := by
    ext e'; simp only [mem_map]
    refine ⟨?_, fun he' ↦ ⟨embInv e', ⟨e', he', rfl⟩, by ext v; simp [emb, embInv]⟩⟩
    rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
    have hEq : emb (embInv e₀) = e₀ := by ext v; simp [emb, embInv]
    rwa [hEq]
  exact ⟨M'.map embInv, mem_perfectMatchings_iff.mpr
    ((isPerfectMatching_map_mapEquiv_iff φ F (M'.map embInv)).mp
      (hinv.symm ▸ mem_perfectMatchings_iff.mp hM')), hinv⟩

/-- Isomorphic `r`-uniform hypergraphs have equal perfect-matching counts. -/
theorem Iso.perfectMatchingCount_eq {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (φ : F.Iso H) : F.perfectMatchingCount = H.perfectMatchingCount := by
  rw [← φ.mapEquiv_eq, perfectMatchingCount_mapEquiv]

/-- Partitioning `H.perfectMatchings` by the unique hyperedge incident to `x : V` expresses
`H.perfectMatchingCount` as a sum over `H.incEdges x`. -/
theorem perfectMatchingCount_eq_sum_incEdges [DecidableEq V] (H : UniformHypergraph r V) (x : V) :
    H.perfectMatchingCount = ∑ A ∈ H.incEdges x, #(H.perfectMatchings.filter (A ∈ ·)) := by
  have hpart : H.perfectMatchings =
      (H.incEdges x).biUnion (fun A ↦ H.perfectMatchings.filter (A ∈ ·)) := by
    ext M; simp only [mem_biUnion, mem_filter, mem_incEdges_iff, mem_perfectMatchings_iff]
    exact ⟨fun hM ↦ let ⟨A, hAM, hxA⟩ := hM.2 x; ⟨A, ⟨hM.1.1 hAM, hxA⟩, hM, hAM⟩,
      fun ⟨_, _, hM, _⟩ ↦ hM⟩
  have hdisj : ((H.incEdges x : Set (Finset V))).PairwiseDisjoint
      (fun A ↦ H.perfectMatchings.filter (A ∈ ·)) := fun A₁ hA₁ A₂ hA₂ hne ↦ by
    rw [Function.onFun, disjoint_left]; intro M hM₁ hM₂
    simp only [mem_filter, mem_perfectMatchings_iff] at hM₁ hM₂
    simp only [mem_coe, mem_incEdges_iff] at hA₁ hA₂
    exact disjoint_left.mp (hM₁.1.1.2 hM₁.2 hM₂.2 hne) hA₁.2 hA₂.2
  rw [perfectMatchingCount_def]; nth_rw 1 [hpart]; exact Finset.card_biUnion hdisj

end Matchings

/-! ### 2. Exact perfect-matching count of complete uniform hypergraphs -/

section CompleteMatchingCount

variable {r : ℕ} {V : Type*}

/-- For `1 ≤ r`, every vertex of `complete r V` has degree `(Fintype.card V - 1).choose (r - 1)`. -/
theorem degree_complete [Fintype V] [DecidableEq V] (hr : 1 ≤ r) (x : V) :
    (complete r V).degree x = (Fintype.card V - 1).choose (r - 1) := by
  rw [degree_def, ← card_univ, ← card_erase_of_mem (mem_univ x),
    ← card_powersetCard (r - 1) (univ.erase x)]
  refine card_bij (fun A _ ↦ A.erase x) (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_) (fun S hS ↦ ?_)
  · rcases mem_incEdges_iff.mp hA with ⟨hAc, hxA⟩
    exact mem_powersetCard.mpr ⟨erase_subset_erase x (subset_univ A),
      by rw [card_erase_of_mem hxA, mem_edges_complete.mp hAc]⟩
  · rw [← insert_erase (mem_incEdges_iff.mp hA₁).2, ← insert_erase (mem_incEdges_iff.mp hA₂).2, hEq]
  · rcases mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
    have hxS : x ∉ S := fun hxS ↦ notMem_erase x univ (hSsub hxS)
    refine ⟨insert x S, mem_incEdges_iff.mpr ⟨mem_edges_complete.mpr ?_, mem_insert_self x S⟩,
      erase_insert hxS⟩
    rw [card_insert_of_notMem hxS, hScard, Nat.sub_add_cancel hr]

private lemma card_perfectMatchings_complete_filter_mem [Fintype V] [DecidableEq V] {x : V}
    {A : Finset V} (hA : A ∈ (complete r V).incEdges x) :
    #((complete r V).perfectMatchings.filter (A ∈ ·)) =
      (complete r {v : V // v ∉ A}).perfectMatchingCount := by
  rcases mem_incEdges_iff.mp hA with ⟨hAe, hxA⟩
  let W := {v : V // v ∉ A}; let ι : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let emb : Finset W ↪ Finset V := (Finset.mapEmbedding ι).toEmbedding
  rw [perfectMatchingCount_def]; symm
  refine card_bij (fun M' _ ↦ insert A (M'.map emb)) ?_ ?_ ?_
  · intro M' hM'; have hPM' := mem_perfectMatchings_iff.mp hM'
    have hdisjA : ∀ B' ∈ M', Disjoint A (emb B') := fun _ _ ↦
      disjoint_right.mpr fun _ hv hvA ↦ by
        rcases mem_map.mp hv with ⟨u, _, rfl⟩
        exact u.property hvA
    refine mem_filter.mpr ⟨mem_perfectMatchings_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩, mem_insert_self _ _⟩
    · refine insert_subset_iff.mpr ⟨hAe, fun B hB ↦ ?_⟩
      rcases mem_map.mp hB with ⟨B', hB', rfl⟩
      exact mem_edges_complete.mpr (by simpa [emb] using mem_edges_complete.mp (hPM'.1.1 hB'))
    · rw [coe_insert]; refine Set.pairwiseDisjoint_insert.mpr ⟨?_, fun B hB _ ↦ ?_⟩
      · intro B₁ hB₁ B₂ hB₂ hne
        rcases mem_map.mp hB₁ with ⟨B₁', hB₁', rfl⟩; rcases mem_map.mp hB₂ with ⟨B₂', hB₂', rfl⟩
        have h := hPM'.1.2 hB₁' hB₂' (fun hEq ↦ hne (congrArg emb hEq))
        refine disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
        rcases mem_map.mp hv₁ with ⟨u₁, hu₁, rfl⟩; rcases mem_map.mp hv₂ with ⟨u₂, hu₂, hEq⟩
        exact disjoint_left.mp h hu₁ (Subtype.ext hEq.symm ▸ hu₂)
      · rcases mem_map.mp hB with ⟨B', hB', rfl⟩; exact hdisjA B' hB'
    · intro v; by_cases hvA : v ∈ A
      · exact ⟨A, mem_insert_self _ _, hvA⟩
      · rcases hPM'.2 ⟨v, hvA⟩ with ⟨B', hB', hvB'⟩
        exact ⟨emb B', mem_insert_of_mem (mem_map_of_mem emb hB'),
          mem_map.mpr ⟨⟨v, hvA⟩, hvB', rfl⟩⟩
  · intro M₁' _ M₂' _ hEq
    have hnotMem : ∀ M' : Finset (Finset W), A ∉ M'.map emb := fun M' hmem ↦ by
      rcases mem_map.mp hmem with ⟨_, _, hBA⟩
      rcases mem_map.mp (hBA ▸ hxA : x ∈ emb _) with ⟨u, _, rfl⟩; exact u.property hxA
    exact map_injective emb (by rw [← erase_insert (hnotMem M₁'), hEq, erase_insert (hnotMem M₂')])
  · intro M hM; rcases mem_filter.mp hM with ⟨hMPM, hAM⟩
    have hPM := mem_perfectMatchings_iff.mp hMPM
    let pull (B : Finset V) : Finset W := univ.filter (fun u : W ↦ u.val ∈ B)
    have hpull_map : ∀ B ∈ M.erase A, emb (pull B) = B := fun B hB ↦ by
      rcases mem_erase.mp hB with ⟨hBA, hBM⟩; have hdisj : Disjoint B A := hPM.1.2 hBM hAM hBA
      ext v; change v ∈ (univ.filter (fun u : W ↦ u.val ∈ B)).map ι ↔ v ∈ B
      simp only [mem_map, mem_filter, mem_univ, true_and, ι, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ hu, fun hvB ↦ ⟨⟨v, disjoint_left.mp hdisj hvB⟩, hvB, rfl⟩⟩
    let M' : Finset (Finset W) := (M.erase A).image pull
    have hmap_eq : M'.map emb = M.erase A := by
      ext B; simp only [M', mem_map, mem_image]
      refine ⟨?_, fun hB ↦ ⟨pull B, ⟨B, hB, rfl⟩, hpull_map B hB⟩⟩
      rintro ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩; rwa [hpull_map B₀ hB₀]
    refine ⟨M', mem_perfectMatchings_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩, by rw [hmap_eq, insert_erase hAM]⟩
    · intro B' hB'; rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
      have hc : #(emb (pull B)) = r := by
        rw [hpull_map B hB]; exact mem_edges_complete.mp (hPM.1.1 (mem_of_mem_erase hB))
      exact mem_edges_complete.mpr (by simpa [emb] using hc)
    · intro B₁' hB₁' B₂' hB₂' hne
      have hd := hPM.1.2 (mem_of_mem_erase (hmap_eq ▸ mem_map_of_mem emb hB₁'))
        (mem_of_mem_erase (hmap_eq ▸ mem_map_of_mem emb hB₂')) (fun hEq ↦ hne (emb.injective hEq))
      exact disjoint_left.mpr fun u hu₁ hu₂ ↦ disjoint_left.mp hd
        (mem_map_of_mem ι hu₁) (mem_map_of_mem ι hu₂)
    · intro u; rcases hPM.2 u.val with ⟨B, hBM, huB⟩
      exact ⟨pull B, mem_image_of_mem pull (mem_erase.mpr ⟨fun hEq ↦ u.property (hEq ▸ huB), hBM⟩),
        mem_filter.mpr ⟨mem_univ u, huB⟩⟩

private lemma choose_mul_factorial_step (k : ℕ) (hr : 1 ≤ r) :
    ((k + 1) * r - 1).choose (r - 1) * ((k * r).factorial * (k + 1) * r.factorial) =
      ((k + 1) * r).factorial := by
  have hchoose := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ (k + 1) * r - 1 by
    rw [Nat.add_one_mul]; exact Nat.sub_le_sub_right (Nat.le_add_left r (k * r)) 1)
  rw [show (k + 1) * r - 1 - (r - 1) = k * r by rw [Nat.add_one_mul]; omega] at hchoose
  calc ((k + 1) * r - 1).choose (r - 1) * ((k * r).factorial * (k + 1) * r.factorial)
      = ((k + 1) * r) *
          (((k + 1) * r - 1).choose (r - 1) * (r - 1).factorial * (k * r).factorial) := by
        rw [(Nat.mul_factorial_pred (by omega : r ≠ 0)).symm]; ring
    _ = ((k + 1) * r).factorial := by
        rw [hchoose, Nat.mul_factorial_pred (Nat.mul_pos (Nat.succ_pos k) hr).ne']

private lemma complete_perfectMatchingCount_mul_aux {r : ℕ} (hr : 1 ≤ r) :
    ∀ (k : ℕ) {W : Type*} [Fintype W], Fintype.card W = k * r →
      (complete r W).perfectMatchingCount * (k.factorial * r.factorial ^ k) = (k * r).factorial
  | 0, W, _, hcard => by
    rw [Nat.zero_mul] at hcard; have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    rw [(complete r W).perfectMatchingCount_of_isEmpty hr]; simp
  | k + 1, W, _, hcard => by
    classical
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (hcard ▸ Nat.mul_pos (Nat.succ_pos k) hr)
    rw [(complete r W).perfectMatchingCount_eq_sum_incEdges x]
    have hterm : ∀ A ∈ (complete r W).incEdges x,
        #((complete r W).perfectMatchings.filter (A ∈ ·)) * (k.factorial * r.factorial ^ k) =
          (k * r).factorial := fun A hA ↦ by
      rw [card_perfectMatchings_complete_filter_mem hA]
      refine complete_perfectMatchingCount_mul_aux hr k ?_
      have hAcard : #A = r := mem_edges_complete.mp (mem_incEdges_iff.mp hA).1
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard, hAcard, Nat.add_one_mul,
        Nat.add_sub_cancel]
    have hsum : (∑ A ∈ (complete r W).incEdges x,
          #((complete r W).perfectMatchings.filter (A ∈ ·))) * (k.factorial * r.factorial ^ k) =
        (complete r W).degree x * (k * r).factorial := by
      rw [sum_mul, sum_congr rfl hterm, sum_const, smul_eq_mul, degree_def]
    rw [Nat.factorial_succ, pow_succ, show (∑ A ∈ (complete r W).incEdges x,
        #((complete r W).perfectMatchings.filter (A ∈ ·))) *
        ((k + 1) * k.factorial * (r.factorial ^ k * r.factorial)) =
      ((∑ A ∈ (complete r W).incEdges x, #((complete r W).perfectMatchings.filter (A ∈ ·))) *
        (k.factorial * r.factorial ^ k)) * ((k + 1) * r.factorial) by ring,
      hsum, degree_complete hr x, hcard,
      show ((k + 1) * r - 1).choose (r - 1) * (k * r).factorial * ((k + 1) * r.factorial) =
        ((k + 1) * r - 1).choose (r - 1) * ((k * r).factorial * (k + 1) * r.factorial) by ring]
    exact choose_mul_factorial_step k hr

/-- **Exact factorial formula for complete uniform hypergraphs**: for `1 ≤ r` and
`r ∣ Fintype.card V`,
`(complete r V).perfectMatchingCount * ((|V| / r)! * (r!)^(|V| / r)) = |V|!`. -/
theorem complete_perfectMatchingCount_mul_eq_factorial [Fintype V] (hr : 1 ≤ r)
    (hdvd : r ∣ Fintype.card V) :
    (complete r V).perfectMatchingCount *
      ((Fintype.card V / r).factorial * r.factorial ^ (Fintype.card V / r)) =
      (Fintype.card V).factorial := by
  have h := complete_perfectMatchingCount_mul_aux hr (Fintype.card V / r) (W := V)
    (Nat.div_mul_cancel hdvd).symm
  rwa [Nat.div_mul_cancel hdvd] at h

/-- Whenever `1 ≤ r` and `r ∣ n`, `(n / r)! * (r!)^(n / r)` divides `n!`. -/
theorem dvd_factorial_complete_perfectMatching_denom {r n : ℕ} (hr : 1 ≤ r) (hdvd : r ∣ n) :
    (n / r).factorial * r.factorial ^ (n / r) ∣ n.factorial := by
  have h := complete_perfectMatchingCount_mul_eq_factorial (V := Fin n) hr (by simpa using hdvd)
  simp only [Fintype.card_fin] at h
  exact ⟨(complete r (Fin n)).perfectMatchingCount, by rw [← h, mul_comm]⟩

/-- For `1 ≤ r` and `r ∣ Fintype.card V`, `0 < (complete r V).perfectMatchingCount`. -/
theorem complete_perfectMatchingCount_pos [Fintype V] (hr : 1 ≤ r)
    (hdvd : r ∣ Fintype.card V) : 0 < (complete r V).perfectMatchingCount :=
  Nat.pos_of_mul_pos_right
    (complete_perfectMatchingCount_mul_eq_factorial hr hdvd ▸ Nat.factorial_pos (Fintype.card V))

/-- The complete `1`-uniform hypergraph on any finite vertex type has a unique perfect matching. -/
@[simp] theorem complete_one_perfectMatchingCount [Fintype V] :
    (complete 1 V).perfectMatchingCount = 1 := by
  have h := complete_perfectMatchingCount_mul_eq_factorial (V := V) (r := 1) le_rfl (one_dvd _)
  simp only [Nat.div_one, Nat.factorial_one, one_pow, mul_one] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) (h.trans (one_mul _).symm)

end CompleteMatchingCount

/-! ### 3. Degree-conditioned uniform `m`-edge ensembles and Shamir target -/

section UniformEnsemble

/-- The finite ensemble `ℋ^r(V, m)` of all `r`-uniform hypergraphs on `V` having `m` hyperedges. -/
def mEdgeFinset (r : ℕ) (V : Type*) [Fintype V] (m : ℕ) : Finset (UniformHypergraph r V) :=
  (((univ : Finset V).powersetCard r).powersetCard m).attach.map
    ⟨fun E ↦ ⟨E.val, fun _ he ↦ (mem_powersetCard.mp ((mem_powersetCard.mp E.property).1 he)).2⟩,
     fun _ _ h ↦ Subtype.ext (congrArg edges h)⟩

/-- Definitional unfolding of `mEdgeFinset r V m`. -/
lemma mEdgeFinset_def (r : ℕ) (V : Type*) [Fintype V] (m : ℕ) :
    mEdgeFinset r V m =
      (((univ : Finset V).powersetCard r).powersetCard m).attach.map
        ⟨fun E ↦ ⟨E.val, fun _ he ↦ (mem_powersetCard.mp
            ((mem_powersetCard.mp E.property).1 he)).2⟩,
         fun _ _ h ↦ Subtype.ext (congrArg edges h)⟩ := by rfl

/-- An `r`-uniform hypergraph `H` belongs to `mEdgeFinset r V m` if and only if `#H.edges = m`. -/
@[simp, grind =] lemma mem_mEdgeFinset_iff {r : ℕ} {V : Type*} [Fintype V] {m : ℕ}
    {H : UniformHypergraph r V} : H ∈ mEdgeFinset r V m ↔ #H.edges = m := by
  rw [mEdgeFinset_def, mem_map]
  refine ⟨fun ⟨⟨_, hE⟩, _, hEq⟩ ↦ hEq ▸ (mem_powersetCard.mp hE).2, fun hm ↦ ?_⟩
  exact ⟨⟨H.edges, mem_powersetCard.mpr ⟨H.edges_subset_powersetCard, hm⟩⟩, mem_attach _ _,
    UniformHypergraph.ext rfl⟩

/-- The cardinality of `mEdgeFinset r V m` is `((Fintype.card V).choose r).choose m`. -/
@[simp] lemma card_mEdgeFinset (r : ℕ) (V : Type*) [Fintype V] (m : ℕ) :
    #(mEdgeFinset r V m) = ((Fintype.card V).choose r).choose m := by
  rw [mEdgeFinset_def, card_map, card_attach, card_powersetCard, card_powersetCard, card_univ]

/-- `mEdgeFinset r V m` is nonempty if and only if `m ≤ (Fintype.card V).choose r`. -/
@[simp] lemma mEdgeFinset_nonempty_iff {r : ℕ} {V : Type*} [Fintype V] {m : ℕ} :
    (mEdgeFinset r V m).Nonempty ↔ m ≤ (Fintype.card V).choose r := by
  rw [← card_pos, card_mEdgeFinset]
  exact ⟨fun h ↦ le_of_not_gt fun hgt ↦ (Nat.choose_eq_zero_of_lt hgt ▸ h).false, Nat.choose_pos⟩

/-- `mEdgeFinset r V m` is empty if and only if `(Fintype.card V).choose r < m`. -/
@[simp] lemma mEdgeFinset_eq_empty_iff {r : ℕ} {V : Type*} [Fintype V] {m : ℕ} :
    mEdgeFinset r V m = ∅ ↔ (Fintype.card V).choose r < m := by
  rw [← not_nonempty_iff_eq_empty, mEdgeFinset_nonempty_iff, not_le]

/-- Uniform probability `Pr_{V, m}^r(P)` of a property `P` in `mEdgeFinset r V m`, equal to `0`
when `(Fintype.card V).choose r < m`. -/
noncomputable def uniformProb (r : ℕ) (V : Type*) [Fintype V] (m : ℕ)
    (P : UniformHypergraph r V → Prop) : ℝ := by
  classical exact (#((mEdgeFinset r V m).filter P) : ℝ) / (#(mEdgeFinset r V m) : ℝ)

/-- Definitional unfolding of `uniformProb r V m P`. -/
lemma uniformProb_def (r : ℕ) (V : Type*) [Fintype V] (m : ℕ) (P : UniformHypergraph r V → Prop) :
    uniformProb r V m P = (#(@Finset.filter _ P (Classical.decPred P) (mEdgeFinset r V m)) : ℝ) /
      (#(mEdgeFinset r V m) : ℝ) := by rfl

/-- Evaluation of `uniformProb r V m P` using any `[DecidablePred P]` instance. -/
lemma uniformProb_eq_div (r : ℕ) (V : Type*) [Fintype V] (m : ℕ)
    (P : UniformHypergraph r V → Prop) [DecidablePred P] :
    uniformProb r V m P = (#((mEdgeFinset r V m).filter P) : ℝ) / (#(mEdgeFinset r V m) : ℝ) := by
  rw [uniformProb_def]; congr 3
  exact @filter_congr_decidable _ (mEdgeFinset r V m) P (Classical.decPred P) _

/-- Uniform probabilities are nonnegative. -/
theorem uniformProb_nonneg (r : ℕ) (V : Type*) [Fintype V] (m : ℕ)
    (P : UniformHypergraph r V → Prop) : 0 ≤ uniformProb r V m P := by
  rw [uniformProb_def]; positivity

/-- Uniform probabilities are bounded above by `1`. -/
theorem uniformProb_le_one (r : ℕ) (V : Type*) [Fintype V] (m : ℕ)
    (P : UniformHypergraph r V → Prop) : uniformProb r V m P ≤ 1 := by
  classical
  rw [uniformProb_eq_div]
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (by positivity)

/-- Uniform probability of `False` is `0`. -/
@[simp] theorem uniformProb_false (r : ℕ) (V : Type*) [Fintype V] (m : ℕ) :
    uniformProb r V m (fun _ ↦ False) = 0 := by classical simp [uniformProb_eq_div]

/-- When `m ≤ (Fintype.card V).choose r`, the uniform probability of `True` is `1`. -/
theorem uniformProb_true {r m : ℕ} {V : Type*} [Fintype V] (hm : m ≤ (Fintype.card V).choose r) :
    uniformProb r V m (fun _ ↦ True) = 1 := by
  classical
  have hpos : 0 < #(mEdgeFinset r V m) := card_pos.mpr (mEdgeFinset_nonempty_iff.mpr hm)
  rw [uniformProb_eq_div, filter_true, div_self (Nat.cast_ne_zero.mpr hpos.ne')]

/-- Monotonicity of `uniformProb` under pointwise implication on `mEdgeFinset r V m`. -/
theorem uniformProb_mono {r m : ℕ} {V : Type*} [Fintype V] {P Q : UniformHypergraph r V → Prop}
    (h : ∀ H ∈ mEdgeFinset r V m, P H → Q H) : uniformProb r V m P ≤ uniformProb r V m Q := by
  classical
  rw [uniformProb_eq_div, uniformProb_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun H hH ↦
    mem_filter.mpr ⟨(mem_filter.mp hH).1, h H (mem_filter.mp hH).1 (mem_filter.mp hH).2⟩

/-- Congruence of `uniformProb` for properties agreeing on `mEdgeFinset r V m`. -/
theorem uniformProb_congr {r m : ℕ} {V : Type*} [Fintype V] {P Q : UniformHypergraph r V → Prop}
    (h : ∀ H ∈ mEdgeFinset r V m, P H ↔ Q H) : uniformProb r V m P = uniformProb r V m Q :=
  le_antisymm (uniformProb_mono fun H hH ↦ (h H hH).mp) (uniformProb_mono fun H hH ↦ (h H hH).mpr)

/-- Additive partition of `uniformProb` of `Q` into `P ∧ Q` and `¬ P ∧ Q`. -/
theorem uniformProb_and_add_not_and (r : ℕ) (V : Type*) [Fintype V] (m : ℕ)
    (P Q : UniformHypergraph r V → Prop) :
    uniformProb r V m (fun H ↦ P H ∧ Q H) + uniformProb r V m (fun H ↦ ¬ P H ∧ Q H) =
      uniformProb r V m Q := by
  classical
  rw [uniformProb_eq_div, uniformProb_eq_div, uniformProb_eq_div, ← add_div]; congr 1
  have h1 : (mEdgeFinset r V m).filter (fun H ↦ P H ∧ Q H) =
      ((mEdgeFinset r V m).filter Q).filter P := by ext H; simp only [mem_filter]; tauto
  have h2 : (mEdgeFinset r V m).filter (fun H ↦ ¬ P H ∧ Q H) =
      ((mEdgeFinset r V m).filter Q).filter (fun H ↦ ¬ P H) := by
    ext H; simp only [mem_filter]; tauto
  rw [h1, h2]; exact_mod_cast card_filter_add_card_filter_not P

/-- Complement identity for `uniformProb` when `m ≤ (Fintype.card V).choose r`. -/
theorem uniformProb_compl {r m : ℕ} {V : Type*} [Fintype V] (hm : m ≤ (Fintype.card V).choose r)
    (P : UniformHypergraph r V → Prop) :
    uniformProb r V m (fun H ↦ ¬ P H) = 1 - uniformProb r V m P := by
  have h := uniformProb_and_add_not_and r V m P (fun _ ↦ True)
  simp only [and_true, uniformProb_true hm] at h; linarith

/-- Relabelling invariance of `uniformProb` along a vertex bijection `φ : U ≃ V`. -/
theorem uniformProb_congr_equiv {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] (φ : U ≃ V) (m : ℕ)
    {P : UniformHypergraph r U → Prop} {Q : UniformHypergraph r V → Prop}
    (h : ∀ F ∈ mEdgeFinset r U m, P F ↔ Q (F.mapEquiv φ)) :
    uniformProb r U m P = uniformProb r V m Q := by
  classical
  rw [uniformProb_eq_div, uniformProb_eq_div, card_mEdgeFinset, card_mEdgeFinset,
    Fintype.card_congr φ]
  congr 2; refine card_bij (fun F _ ↦ F.mapEquiv φ) ?_ ?_ ?_
  · intro F hF; rcases mem_filter.mp hF with ⟨hFm, hPF⟩
    exact mem_filter.mpr ⟨mem_mEdgeFinset_iff.mpr
      (by rw [card_edges_mapEquiv, mem_mEdgeFinset_iff.mp hFm]), (h F hFm).mp hPF⟩
  · intro F₁ _ F₂ _ hEq; simpa [mapEquiv_trans] using congrArg (mapEquiv φ.symm) hEq
  · intro H hH; rcases mem_filter.mp hH with ⟨hHm, hQH⟩
    have hFm : H.mapEquiv φ.symm ∈ mEdgeFinset r U m :=
      mem_mEdgeFinset_iff.mpr (by rw [card_edges_mapEquiv, mem_mEdgeFinset_iff.mp hHm])
    have hmap : (H.mapEquiv φ.symm).mapEquiv φ = H := by simp [mapEquiv_trans]
    exact ⟨H.mapEquiv φ.symm, mem_filter.mpr ⟨hFm, (h _ hFm).mpr (hmap.symm ▸ hQH)⟩, hmap⟩

/-- Conditional probability `Pr_{V, m}^r(P | Q) = Pr_{V, m}^r(P ∧ Q) / Pr_{V, m}^r(Q)` in the
uniform `m`-edge `r`-uniform hypergraph ensemble, equal to `0` when `Pr_{V, m}^r(Q) = 0`. -/
noncomputable def uniformCondProb (r : ℕ) (V : Type*) [Fintype V] (m : ℕ)
    (P Q : UniformHypergraph r V → Prop) : ℝ :=
  uniformProb r V m (fun H ↦ P H ∧ Q H) / uniformProb r V m Q

/-- Definitional unfolding of `uniformCondProb r V m P Q`. -/
lemma uniformCondProb_def (r : ℕ) (V : Type*) [Fintype V] (m : ℕ)
    (P Q : UniformHypergraph r V → Prop) : uniformCondProb r V m P Q =
      uniformProb r V m (fun H ↦ P H ∧ Q H) / uniformProb r V m Q := by rfl

/-- Conditional uniform probabilities are nonnegative. -/
theorem uniformCondProb_nonneg (r : ℕ) (V : Type*) [Fintype V] (m : ℕ)
    (P Q : UniformHypergraph r V → Prop) : 0 ≤ uniformCondProb r V m P Q :=
  div_nonneg (uniformProb_nonneg ..) (uniformProb_nonneg ..)

/-- Conditional uniform probabilities are bounded above by `1`. -/
theorem uniformCondProb_le_one (r : ℕ) (V : Type*) [Fintype V] (m : ℕ)
    (P Q : UniformHypergraph r V → Prop) : uniformCondProb r V m P Q ≤ 1 := by
  rcases (uniformProb_nonneg r V m Q).eq_or_lt with h0 | hpos
  · rw [uniformCondProb_def, ← h0, div_zero]; norm_num
  · exact (div_le_one hpos).mpr (uniformProb_mono fun _ _ h ↦ h.2)

/-- Conditional uniform probability of `False` given any event `Q` is `0`. -/
@[simp] theorem uniformCondProb_false (r : ℕ) (V : Type*) [Fintype V] (m : ℕ)
    (Q : UniformHypergraph r V → Prop) : uniformCondProb r V m (fun _ ↦ False) Q = 0 := by
  simp [uniformCondProb_def]

/-- When `0 < uniformProb r V m Q`, the conditional uniform probability of `True` given `Q` is
`1`. -/
theorem uniformCondProb_true_of_pos {r m : ℕ} {V : Type*} [Fintype V]
    {Q : UniformHypergraph r V → Prop} (hQ : 0 < uniformProb r V m Q) :
    uniformCondProb r V m (fun _ ↦ True) Q = 1 := by
  simp only [uniformCondProb_def, true_and]; exact div_self hQ.ne'

/-- Monotonicity of `uniformCondProb` in the target event `P`. -/
theorem uniformCondProb_mono_left {r m : ℕ} {V : Type*} [Fintype V]
    {P₁ P₂ Q : UniformHypergraph r V → Prop} (h : ∀ H ∈ mEdgeFinset r V m, P₁ H → P₂ H) :
    uniformCondProb r V m P₁ Q ≤ uniformCondProb r V m P₂ Q :=
  div_le_div_of_nonneg_right (uniformProb_mono fun H hH hPQ ↦ ⟨h H hH hPQ.1, hPQ.2⟩)
    (uniformProb_nonneg ..)

/-- Congruence of `uniformCondProb` on `mEdgeFinset r V m`. -/
theorem uniformCondProb_congr {r m : ℕ} {V : Type*} [Fintype V]
    {P₁ P₂ Q₁ Q₂ : UniformHypergraph r V → Prop}
    (hP : ∀ H ∈ mEdgeFinset r V m, P₁ H ↔ P₂ H) (hQ : ∀ H ∈ mEdgeFinset r V m, Q₁ H ↔ Q₂ H) :
    uniformCondProb r V m P₁ Q₁ = uniformCondProb r V m P₂ Q₂ := by
  rw [uniformCondProb_def, uniformCondProb_def,
    uniformProb_congr (fun H hH ↦ and_congr (hP H hH) (hQ H hH)), uniformProb_congr hQ]

/-- Relabelling invariance of `uniformCondProb` along a vertex bijection `φ : U ≃ V`. -/
theorem uniformCondProb_congr_equiv {r : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    (φ : U ≃ V) (m : ℕ) {P₁ Q₁ : UniformHypergraph r U → Prop}
    {P₂ Q₂ : UniformHypergraph r V → Prop}
    (hP : ∀ F ∈ mEdgeFinset r U m, P₁ F ↔ P₂ (F.mapEquiv φ))
    (hQ : ∀ F ∈ mEdgeFinset r U m, Q₁ F ↔ Q₂ (F.mapEquiv φ)) :
    uniformCondProb r U m P₁ Q₁ = uniformCondProb r V m P₂ Q₂ := by
  rw [uniformCondProb_def, uniformCondProb_def,
    uniformProb_congr_equiv φ m (Q := fun H ↦ P₂ H ∧ Q₂ H)
      (fun F hF ↦ and_congr (hP F hF) (hQ F hF)), uniformProb_congr_equiv φ m hQ]

/-- Conditional complement identity: when `0 < uniformProb r V m Q`,
`uniformCondProb r V m (fun H ↦ ¬ P H) Q = 1 - uniformCondProb r V m P Q`. -/
theorem uniformCondProb_compl_of_pos {r m : ℕ} {V : Type*} [Fintype V]
    (P : UniformHypergraph r V → Prop) {Q : UniformHypergraph r V → Prop}
    (hQ : 0 < uniformProb r V m Q) :
    uniformCondProb r V m (fun H ↦ ¬ P H) Q = 1 - uniformCondProb r V m P Q := by
  have hsum := uniformProb_and_add_not_and r V m P Q
  rw [uniformCondProb_def, uniformCondProb_def, eq_sub_iff_add_eq, add_comm, ← add_div, hsum,
    div_self hQ.ne']

/-- The vertex-wise minimum-degree event `𝔏_δ = {∀ v : V, δ v ≤ H.degree v}`. -/
def MinDegreeAtLeast {r : ℕ} {V : Type*} [DecidableEq V] (δ : V → ℕ)
    (H : UniformHypergraph r V) : Prop := ∀ v : V, δ v ≤ H.degree v

/-- Definitional unfolding of `MinDegreeAtLeast δ H`. -/
lemma minDegreeAtLeast_def {r : ℕ} {V : Type*} [DecidableEq V] (δ : V → ℕ)
    (H : UniformHypergraph r V) : MinDegreeAtLeast δ H = ∀ v : V, δ v ≤ H.degree v := by rfl

/-- Characterization of `MinDegreeAtLeast δ H`. -/
@[grind =] lemma minDegreeAtLeast_iff {r : ℕ} {V : Type*} [DecidableEq V] {δ : V → ℕ}
    {H : UniformHypergraph r V} : MinDegreeAtLeast δ H ↔ ∀ v : V, δ v ≤ H.degree v := Iff.rfl

/-- Pushing forward along a bijection `φ : U ≃ V` preserves vertex degrees. -/
@[simp, grind =] lemma degree_mapEquiv {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    (φ : U ≃ V) (F : UniformHypergraph r U) (u : U) :
    (F.mapEquiv φ).degree (φ u) = F.degree u := by simpa using (F.isoMapEquiv φ).degree_eq u

/-- Relabelling characterization of `MinDegreeAtLeast` under `mapEquiv φ`:
`MinDegreeAtLeast δ (F.mapEquiv φ) ↔ MinDegreeAtLeast (δ ∘ φ) F`. -/
@[simp, grind =] theorem minDegreeAtLeast_mapEquiv_iff {r : ℕ} {U V : Type*} [DecidableEq U]
    [DecidableEq V] (φ : U ≃ V) (δ : V → ℕ) (F : UniformHypergraph r U) :
    MinDegreeAtLeast δ (F.mapEquiv φ) ↔ MinDegreeAtLeast (δ ∘ φ) F := by
  simp only [minDegreeAtLeast_iff, Function.comp_apply]
  refine ⟨fun h u ↦ degree_mapEquiv φ F u ▸ h (φ u), fun h v ↦ ?_⟩
  have h2 := h (φ.symm v)
  rw [← degree_mapEquiv φ F (φ.symm v), φ.apply_symm_apply] at h2; exact h2

/-- The Shamir perfect-matching counting target
`B_Sh(r, n, ϱ) = [exp(-(r - 1)) * log n]^(n / r) * exp(-ϱ * n)`. -/
noncomputable def shamirTargetBound (r n : ℕ) (ϱ : ℝ) : ℝ :=
  (Real.exp (-((r : ℝ) - 1)) * Real.log (n : ℝ)) ^ ((n : ℝ) / (r : ℝ)) * Real.exp (-ϱ * (n : ℝ))

/-- Definitional unfolding of `shamirTargetBound r n ϱ`. -/
lemma shamirTargetBound_def (r n : ℕ) (ϱ : ℝ) :
    shamirTargetBound r n ϱ =
      (Real.exp (-((r : ℝ) - 1)) * Real.log (n : ℝ)) ^ ((n : ℝ) / (r : ℝ)) *
        Real.exp (-ϱ * (n : ℝ)) := by rfl

/-- `shamirTargetBound r n ϱ` is nonnegative for all `r, n : ℕ` and `ϱ : ℝ`. -/
theorem shamirTargetBound_nonneg (r n : ℕ) (ϱ : ℝ) : 0 ≤ shamirTargetBound r n ϱ := by
  rw [shamirTargetBound_def]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.log_nonneg (by exact_mod_cast hn))) _) (Real.exp_pos _).le

/-- For `1 < n`, `shamirTargetBound r n ϱ` is strictly positive. -/
theorem shamirTargetBound_pos {r n : ℕ} {ϱ : ℝ} (hn : 1 < n) : 0 < shamirTargetBound r n ϱ :=
  mul_pos (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) (Real.log_pos (by exact_mod_cast hn))) _)
    (Real.exp_pos _)

/-- For `1 < n`, `shamirTargetBound r n ϱ` is antitone in `ϱ`. -/
theorem shamirTargetBound_anti_rho {r n : ℕ} {ϱ₁ ϱ₂ : ℝ} (hn : 1 < n) (h : ϱ₁ ≤ ϱ₂) :
    shamirTargetBound r n ϱ₂ ≤ shamirTargetBound r n ϱ₁ :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
    (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) (Real.log_pos (by exact_mod_cast hn))) _).le

end UniformEnsemble

/-! ### 4. Nearly regular `m`-edge hypergraphs, handshaking obstruction, and rank-one base case -/

section BalancedAndObstructions

/-- **Existence of a nearly regular `m`-edge `r`-uniform hypergraph**: for `1 ≤ r`, a nonempty
finite vertex type `V`, and `m ≤ (Fintype.card V).choose r`, minimizing `∑ v : V, H.degree v ^ 2`
over `mEdgeFinset r V m` yields `H ∈ mEdgeFinset r V m` with
`r * m / Fintype.card V ≤ H.minDegree` (so `r * m / Fintype.card V ≤ H.degree v` for all `v : V`).
-/
theorem exists_mem_mEdgeFinset_forall_div_le_degree {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {m : ℕ} (hr : 1 ≤ r) (hm : m ≤ (Fintype.card V).choose r) :
    ∃ H ∈ mEdgeFinset r V m, r * m / Fintype.card V ≤ H.minDegree := by
  let energy : UniformHypergraph r V → ℕ := fun H ↦ ∑ v : V, H.degree v ^ 2
  obtain ⟨H, hHmem, hHmin⟩ := exists_min_image (mEdgeFinset r V m) energy
    (mEdgeFinset_nonempty_iff.mpr hm)
  have hdeg_sum : ∀ (K : UniformHypergraph r V) (v : V),
      K.degree v = ∑ e ∈ K.edges, if v ∈ e then 1 else 0 := fun K v ↦ by
    have hinc : K.incEdges v = K.edges.filter (v ∈ ·) := by ext e; simp [mem_incEdges_iff]
    rw [degree_def, hinc, card_filter]
  have hbal : ∀ u w : V, H.degree w ≤ H.degree u + 1 := by
    intro u w; by_contra! hgt; have huw : H.degree u + 2 ≤ H.degree w := hgt
    have hne_uw : u ≠ w := fun hEq ↦ by subst hEq; omega
    let Aw := H.incEdges w \ H.incEdges u; let Au := H.incEdges u \ H.incEdges w
    have hlt_card : #Au < #Aw := by
      have hw := card_sdiff_add_card_inter (H.incEdges w) (H.incEdges u)
      have hu := card_sdiff_add_card_inter (H.incEdges u) (H.incEdges w)
      rw [inter_comm] at hw; rw [degree_def, degree_def] at huw; dsimp only [Aw, Au]; omega
    let swap : Finset V → Finset V := fun e ↦ insert u (e.erase w)
    have hinj : Set.InjOn swap Aw := fun e₁ he₁ e₂ he₂ hEq ↦ by
      rcases mem_sdiff.mp he₁ with ⟨h₁, h₁'⟩; rcases mem_sdiff.mp he₂ with ⟨h₂, h₂'⟩
      have hu₁ : u ∉ e₁.erase w := fun h ↦
        h₁' (mem_incEdges_iff.mpr ⟨(mem_incEdges_iff.mp h₁).1, mem_of_mem_erase h⟩)
      have hu₂ : u ∉ e₂.erase w := fun h ↦
        h₂' (mem_incEdges_iff.mpr ⟨(mem_incEdges_iff.mp h₂).1, mem_of_mem_erase h⟩)
      dsimp only [swap] at hEq
      have herase : e₁.erase w = e₂.erase w := by rw [← erase_insert hu₁, hEq, erase_insert hu₂]
      rw [← insert_erase (mem_incEdges_iff.mp h₁).2, ← insert_erase (mem_incEdges_iff.mp h₂).2,
        herase]
    obtain ⟨_, he₀'img, he₀'Au⟩ := not_subset.mp fun hsub ↦
      not_le_of_gt hlt_card ((card_image_of_injOn hinj).symm ▸ card_le_card hsub)
    obtain ⟨e₀, he₀Aw, rfl⟩ := mem_image.mp he₀'img
    rcases mem_sdiff.mp he₀Aw with ⟨he₀w, he₀u⟩; rcases mem_incEdges_iff.mp he₀w with ⟨he₀H, hw₀⟩
    have hu₀ : u ∉ e₀ := fun h ↦ he₀u (mem_incEdges_iff.mpr ⟨he₀H, h⟩)
    have hw_not : w ∉ swap e₀ := by simp [swap, hne_uw.symm]
    have hu_in : u ∈ swap e₀ := mem_insert_self u _
    have he₀'_notH : swap e₀ ∉ H.edges := fun hmem ↦ he₀'Au (mem_sdiff.mpr
      ⟨mem_incEdges_iff.mpr ⟨hmem, hu_in⟩, fun hw' ↦ hw_not (mem_incEdges_iff.mp hw').2⟩)
    have hnot_er : swap e₀ ∉ H.edges.erase e₀ := fun h ↦ he₀'_notH (mem_of_mem_erase h)
    let H' : UniformHypergraph r V := ⟨insert (swap e₀) (H.edges.erase e₀), fun e he ↦ by
      rcases mem_insert.mp he with rfl | he'
      · rw [card_insert_of_notMem (fun h ↦ hu₀ (mem_of_mem_erase h)), card_erase_of_mem hw₀,
          H.edge_card e₀ he₀H, Nat.sub_add_cancel hr]
      · exact H.edge_card e (mem_of_mem_erase he')⟩
    have hH'mem : H' ∈ mEdgeFinset r V m := by
      rw [mem_mEdgeFinset_iff]; change #(insert (swap e₀) (H.edges.erase e₀)) = m
      rw [card_insert_of_notMem hnot_er, card_erase_of_mem he₀H,
        Nat.sub_add_cancel (card_pos.mpr ⟨e₀, he₀H⟩), mem_mEdgeFinset_iff.mp hHmem]
    have hdeg_rel : ∀ v : V,
        H'.degree v + (if v ∈ e₀ then 1 else 0) = (if v ∈ swap e₀ then 1 else 0) + H.degree v := by
      intro v; rw [hdeg_sum H' v, hdeg_sum H v]
      change (∑ e ∈ insert (swap e₀) (H.edges.erase e₀), if v ∈ e then 1 else 0) + _ = _
      rw [sum_insert hnot_er, add_assoc, sum_erase_add _ _ he₀H]
    have hdeg_H'_u : H'.degree u = H.degree u + 1 := by
      have h := hdeg_rel u; simp only [hu₀, hu_in, ite_false, ite_true] at h; omega
    have hdeg_H'_w : H'.degree w = H.degree w - 1 := by
      have h := hdeg_rel w; simp only [hw₀, hw_not, ite_true, ite_false] at h; omega
    have hdeg_H'_other : ∀ v : V, v ≠ u → v ≠ w → H'.degree v = H.degree v := by
      intro v hvu hvw; have h := hdeg_rel v; simp only [show v ∈ swap e₀ ↔ v ∈ e₀ by
        simp [swap, hvu, hvw]] at h; omega
    have hlt_energy : energy H' < energy H := by
      have hu_mem : u ∈ (univ : Finset V).erase w := mem_erase.mpr ⟨hne_uw, mem_univ u⟩
      have hsplit : ∀ f : V → ℕ, (∑ v : V, f v) =
          (∑ v ∈ (univ.erase w).erase u, f v) + f u + f w := fun f ↦ by
        rw [← sum_erase_add univ f (mem_univ w), ← sum_erase_add (univ.erase w) f hu_mem, add_assoc]
      dsimp only [energy]; rw [hsplit (fun v ↦ H'.degree v ^ 2), hsplit (fun v ↦ H.degree v ^ 2)]
      have hrest : ∑ v ∈ (univ.erase w).erase u, H'.degree v ^ 2 =
          ∑ v ∈ (univ.erase w).erase u, H.degree v ^ 2 := sum_congr rfl fun v hv ↦
        hdeg_H'_other v (mem_erase.mp hv).1 (mem_erase.mp (mem_erase.mp hv).2).1 ▸ rfl
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le huw
      rw [hrest, hdeg_H'_u, hdeg_H'_w, hk,
        show H.degree u + 2 + k - 1 = H.degree u + 1 + k by omega]; nlinarith
    exact not_le_of_gt hlt_energy (hHmin H' hH'mem)
  refine ⟨H, hHmem, le_minDegree_of_forall_le_degree fun u ↦ ?_⟩; by_contra! hlt
  have hsum_lt : ∑ v : V, H.degree v < ∑ _v : V, (r * m / Fintype.card V) :=
    sum_lt_sum (fun v _ ↦ (hbal u v).trans hlt) ⟨u, mem_univ u, hlt⟩
  rw [H.sum_degree_eq_mul_card_edges, mem_mEdgeFinset_iff.mp hHmem, sum_const, card_univ,
    smul_eq_mul] at hsum_lt
  exact absurd (hsum_lt.trans_le (Nat.mul_div_le (r * m) (Fintype.card V))) (lt_irrefl _)

/-- **Strict positivity of minimum-degree conditioning**: when `1 ≤ r`, `V` is nonempty and finite,
`m ≤ (Fintype.card V).choose r`, and `δ v ≤ r * m / Fintype.card V` for every `v : V`,
`0 < uniformProb r V m (MinDegreeAtLeast δ)`. -/
theorem uniformProb_minDegreeAtLeast_pos {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {m : ℕ} {δ : V → ℕ} (hr : 1 ≤ r) (hm : m ≤ (Fintype.card V).choose r)
    (hδ : ∀ v : V, δ v ≤ r * m / Fintype.card V) :
    0 < uniformProb r V m (MinDegreeAtLeast δ) := by
  classical
  obtain ⟨H, hHm, hHdeg⟩ := exists_mem_mEdgeFinset_forall_div_le_degree hr hm
  rw [uniformProb_eq_div]
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨H, mem_filter.mpr ⟨hHm,
    minDegreeAtLeast_iff.mpr fun v ↦ (hδ v).trans (hHdeg.trans (H.minDegree_le_degree v))⟩⟩))
    (Nat.cast_pos.mpr (card_pos.mpr ⟨H, hHm⟩))

/-- **Handshaking vanishing obstruction**: if `r * m < ∑ v : V, δ v`, then no `m`-edge `r`-uniform
hypergraph on `V` satisfies `MinDegreeAtLeast δ`, so `uniformProb r V m (MinDegreeAtLeast δ) = 0`.
-/
theorem uniformProb_minDegreeAtLeast_eq_zero_of_sum_gt {r : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {m : ℕ} {δ : V → ℕ} (hgt : r * m < ∑ v : V, δ v) :
    uniformProb r V m (MinDegreeAtLeast δ) = 0 := by
  classical
  rw [uniformProb_eq_div, div_eq_zero_iff]; left
  rw [Nat.cast_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
  intro H hH; rcases mem_filter.mp hH with ⟨hHm, hHδ⟩
  have hsum : ∑ v : V, δ v ≤ ∑ v : V, H.degree v :=
    sum_le_sum fun v _ ↦ minDegreeAtLeast_iff.mp hHδ v
  rw [H.sum_degree_eq_mul_card_edges, mem_mEdgeFinset_iff.mp hHm] at hsum; omega

/-- At `r = 1` and `m = Fintype.card V`, `mEdgeFinset 1 V (Fintype.card V) = {complete 1 V}`. -/
theorem mEdgeFinset_one_card_eq_singleton_complete (V : Type*) [Fintype V] :
    mEdgeFinset 1 V (Fintype.card V) = {complete 1 V} := by
  have hmem : complete 1 V ∈ mEdgeFinset 1 V (Fintype.card V) := by
    rw [mem_mEdgeFinset_iff, card_edges_complete, Nat.choose_one_right]
  obtain ⟨H₀, hH₀⟩ := card_eq_one.mp (by
    rw [card_mEdgeFinset, Nat.choose_one_right, Nat.choose_self] :
      #(mEdgeFinset 1 V (Fintype.card V)) = 1)
  exact mem_singleton.mp (hH₀ ▸ hmem) ▸ hH₀

/-- Every vertex in `complete 1 V` has degree `1`. -/
@[simp] theorem degree_complete_one {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    (complete 1 V).degree v = 1 := by
  rw [degree_complete le_rfl v, Nat.sub_self, Nat.choose_zero_right]

/-- Unconditional rank-one base case for `uniformProb`: when `∀ v : V, δ v ≤ 1`,
`uniformProb 1 V (Fintype.card V) (MinDegreeAtLeast δ) = 1`. -/
theorem uniformProb_one_card_minDegreeAtLeast_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {δ : V → ℕ} (hδ : ∀ v : V, δ v ≤ 1) :
    uniformProb 1 V (Fintype.card V) (MinDegreeAtLeast δ) = 1 := by
  classical
  simp [uniformProb_eq_div, mEdgeFinset_one_card_eq_singleton_complete, filter_singleton,
    minDegreeAtLeast_iff, hδ]

/-- Unconditional rank-one base case for `uniformCondProb`: when `∀ v : V, δ v ≤ 1`, conditioning
`mEdgeFinset 1 V (Fintype.card V)` on `MinDegreeAtLeast δ` yields perfect-matching count `1` with
conditional probability `1`. -/
theorem uniformCondProb_one_card_perfectMatchingCount_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] {δ : V → ℕ} (hδ : ∀ v : V, δ v ≤ 1) :
    uniformCondProb 1 V (Fintype.card V) (fun H ↦ H.perfectMatchingCount = 1)
      (MinDegreeAtLeast δ) = 1 := by
  classical
  have hnum : uniformProb 1 V (Fintype.card V)
      (fun H ↦ H.perfectMatchingCount = 1 ∧ MinDegreeAtLeast δ H) = 1 := by
    simp [uniformProb_eq_div, mEdgeFinset_one_card_eq_singleton_complete, filter_singleton,
      minDegreeAtLeast_iff, hδ]
  rw [uniformCondProb_def, hnum, uniformProb_one_card_minDegreeAtLeast_eq_one hδ, div_one]

end BalancedAndObstructions

/-! ### 5. Circulant `2`-graphs and sharpness of divisibility `r ∣ n` -/

section DivisibilitySharpness

/-- **Circulant `2`-uniform hypergraph construction**: for `2 * k < n`, there exists `H ∈
mEdgeFinset 2 (Fin n) (n * k)` in which every vertex `v : Fin n` has degree at least `k`. -/
theorem exists_circulant_two_mem_mEdgeFinset {n k : ℕ} (hk : 2 * k < n) :
    ∃ H ∈ mEdgeFinset 2 (Fin n) (n * k), ∀ v : Fin n, k ≤ H.degree v := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact ⟨empty 2 (Fin n), by simp, fun _ ↦ Nat.zero_le _⟩
  have hn_pos : 0 < n := by omega
  let P : Finset (Fin n × ℕ) := univ ×ˢ Finset.Icc 1 k
  let shift : Fin n × ℕ → Fin n := fun p ↦ ⟨(p.1.val + p.2) % n, Nat.mod_lt _ hn_pos⟩
  let step : Fin n × ℕ → Finset (Fin n) := fun p ↦ {p.1, shift p}
  have hmod_eq : ∀ (a : Fin n) (b : ℕ), b < n →
      (a.val + b) % n = if a.val + b < n then a.val + b else a.val + b - n := fun a b hb ↦ by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have := a.isLt; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hne : ∀ (i : Fin n) (j : ℕ), 1 ≤ j → j ≤ k → i ≠ shift (i, j) := fun i j hj1 hjk hEq ↦ by
    have hval := congrArg Fin.val hEq; dsimp only [shift] at hval
    rw [hmod_eq i j (by omega)] at hval; have := i.isLt; split_ifs at hval <;> omega
  have hinj : Set.InjOn step P := fun p₁ hp₁ p₂ hp₂ hEq ↦ by
    rw [mem_coe, mem_product, mem_Icc] at hp₁ hp₂
    have hmem1 : p₁.1 ∈ step p₂ := hEq ▸ mem_insert_self _ _
    have hmem2 : shift p₁ ∈ step p₂ := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [step, mem_insert, mem_singleton] at hmem1 hmem2; rcases hmem1 with h1 | h1
    · have h2 := hmem2.resolve_left fun h ↦ hne p₁.1 p₁.2 hp₁.2.1 hp₁.2.2 (h1.trans h.symm)
      have hval := congrArg Fin.val h2; dsimp only [shift] at hval
      rw [h1, hmod_eq p₂.1 p₁.2 (by omega), hmod_eq p₂.1 p₂.2 (by omega)] at hval
      have := p₂.1.isLt; split_ifs at hval <;> exact Prod.ext h1 (by omega)
    · have h2 := hmem2.resolve_right fun h ↦ hne p₁.1 p₁.2 hp₁.2.1 hp₁.2.2 (h1.trans h.symm)
      have hsum : (p₂.1.val + (p₂.2 + p₁.2)) % n = p₂.1.val := by
        have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
        dsimp only [shift] at h1' h2'; rw [← Nat.add_assoc, ← Nat.mod_add_mod, ← h1', h2']
      rw [hmod_eq p₂.1 (p₂.2 + p₁.2) (by omega)] at hsum; have := p₂.1.isLt
      split_ifs at hsum <;> omega
  let H : UniformHypergraph 2 (Fin n) := ⟨P.image step, fun e he ↦ by
    rcases mem_image.mp he with ⟨p, hp, rfl⟩
    rcases mem_Icc.mp (mem_product.mp hp).2 with ⟨hj1, hjk⟩; exact card_pair (hne p.1 p.2 hj1 hjk)⟩
  refine ⟨H, mem_mEdgeFinset_iff.mpr ?_, fun v ↦ ?_⟩
  · change #(P.image step) = n * k
    rw [card_image_of_injOn hinj, card_product, card_univ, Fintype.card_fin, Nat.card_Icc,
      Nat.add_sub_cancel]
  · have hle : #((Finset.Icc 1 k).image (fun j ↦ step (v, j))) ≤ H.degree v := by
      rw [degree_def]; refine card_le_card fun e he ↦ ?_; rcases mem_image.mp he with ⟨j, hj, rfl⟩
      exact mem_incEdges_iff.mpr
        ⟨mem_image.mpr ⟨(v, j), mem_product.mpr ⟨mem_univ v, hj⟩, rfl⟩, mem_insert_self _ _⟩
    have hinjv : Set.InjOn (fun j ↦ step (v, j)) (Finset.Icc 1 k : Finset ℕ) :=
      fun j₁ hj₁ j₂ hj₂ hEq ↦ congrArg Prod.snd
        (hinj (mem_coe.mpr (mem_product.mpr ⟨mem_univ v, mem_coe.mp hj₁⟩))
          (mem_coe.mpr (mem_product.mpr ⟨mem_univ v, mem_coe.mp hj₂⟩)) hEq)
    rw [card_image_of_injOn hinjv, Nat.card_Icc] at hle; omega

private lemma choose_two_le_choose {r n : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    n.choose 2 ≤ n.choose r := by
  induction r, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hmul : n.choose k * (k + 1) ≤ n.choose (k + 1) * (k + 1) := by
      rw [Nat.choose_succ_right_eq n k]; exact Nat.mul_le_mul_left _ (by omega)
    exact (ih (by omega)).trans (Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k))

/-- **Sharpness of divisibility `r ∣ n`**: for every uniformity `2 ≤ r`, omitting the divisibility
hypothesis `r ∣ n` makes the conditioned Shamir counting bound false even when restricting to
instances `(n, m, δ)` with `0 < uniformProb r (Fin n) m (MinDegreeAtLeast δ)`. -/
theorem not_conditioned_shamir_bound_without_dvd {r : ℕ} (hr : 2 ≤ r) :
    ¬ ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ ϱ > 0, ∃ ς > 0, ∃ N₀ : ℕ,
      ∀ (n m : ℕ) (δ : Fin n → ℕ), N₀ ≤ n →
        (1 - ς) * ((n : ℝ) / (r : ℝ)) * Real.log (n : ℝ) ≤ (m : ℝ) →
        (m : ℝ) ≤ (1 + ς) * ((n : ℝ) / (r : ℝ)) * Real.log (n : ℝ) →
        (∀ x : Fin n, (1 - ς) * ε * Real.log (n : ℝ) ≤ (δ x : ℝ) ∧
          (δ x : ℝ) ≤ (1 + ς) * ε * Real.log (n : ℝ)) →
        0 < uniformProb r (Fin n) m (MinDegreeAtLeast δ) →
        uniformCondProb r (Fin n) m
          (fun H ↦ (H.perfectMatchingCount : ℝ) ≤ shamirTargetBound r n ϱ)
          (MinDegreeAtLeast δ) < ϱ := by
  rintro ⟨ε₀, hε₀, hspec⟩; let ε : ℝ := min (ε₀ / 2) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_le : ε ≤ 1 / 4 := min_le_right _ _
  obtain ⟨ς, hς, N₀, hN₀⟩ := hspec ε ⟨hε_pos, (min_le_left _ _).trans_lt (by linarith)⟩
    (1 / 2) (by norm_num)
  let ς' : ℝ := min ς (1 / 4); have hς'_pos : 0 < ς' := lt_min hς (by norm_num)
  have hς'_le : ς' ≤ 1 / 4 := min_le_right _ _; have hς'_ς : ς' ≤ ς := min_le_left _ _
  have hprog_top : Filter.Tendsto (fun t : ℕ ↦ r * t + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun t ↦ by dsimp only [id]; nlinarith) Filter.tendsto_id
  have hlog_top := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hprog_top)
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp
    ((hprog_top.eventually (Filter.eventually_ge_atTop (max N₀ (2 * r)))).and
      (hlog_top.eventually (Filter.eventually_ge_atTop (max (2 * (r : ℝ) / ς') (2 / (ς' * ε))))))
  obtain ⟨htN, hLbig⟩ := ht t le_rfl; set n := r * t + 1
  have hnN : N₀ ≤ n := (le_max_left _ _).trans htN
  have hn2r : 2 * r ≤ n := (le_max_right _ _).trans htN
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2r_ς' : 2 * (r : ℝ) ≤ Real.log (n : ℝ) * ς' :=
    (div_le_iff₀ hς'_pos).mp ((le_max_left _ _).trans hLbig)
  have h2_ς'ε : 2 ≤ Real.log (n : ℝ) * (ς' * ε) :=
    (div_le_iff₀ (mul_pos hς'_pos hε_pos)).mp ((le_max_right _ _).trans hLbig)
  have hL_ge16 : 16 ≤ Real.log (n : ℝ) := by nlinarith
  let M_real : ℝ := ((n : ℝ) / (r : ℝ)) * Real.log (n : ℝ)
  let m : ℕ := Nat.floor M_real; let d : ℕ := Nat.floor (ε * Real.log (n : ℝ))
  have hM_nonneg : 0 ≤ M_real := by positivity
  have hm_le : (m : ℝ) ≤ M_real := Nat.floor_le hM_nonneg
  have hm_gt : M_real - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one M_real]
  have hd_le : (d : ℝ) ≤ ε * Real.log (n : ℝ) := Nat.floor_le (by positivity)
  have hd_gt : ε * Real.log (n : ℝ) - 1 < (d : ℝ) := by
    linarith [Nat.lt_floor_add_one (ε * Real.log (n : ℝ))]
  have hm_lo : (1 - ς) * ((n : ℝ) / (r : ℝ)) * Real.log (n : ℝ) ≤ (m : ℝ) := by
    have hdiv : 2 ≤ (Real.log (n : ℝ) / (r : ℝ)) * ς := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiv hn_pos.le
    have hring : (n : ℝ) * (Real.log (n : ℝ) / (r : ℝ) * ς) = ς * M_real := by dsimp [M_real]; ring
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    dsimp only [M_real] at hm_gt ⊢; linarith
  have hm_hi : (m : ℝ) ≤ (1 + ς) * ((n : ℝ) / (r : ℝ)) * Real.log (n : ℝ) := by
    have := mul_nonneg hς.le hM_nonneg; dsimp only [M_real] at hm_le this; linarith
  have hd_win : ∀ x : Fin n, (1 - ς) * ε * Real.log (n : ℝ) ≤ (d : ℝ) ∧
      (d : ℝ) ≤ (1 + ς) * ε * Real.log (n : ℝ) := fun _ ↦ ⟨by nlinarith, by nlinarith⟩
  have hm_choose : m ≤ n.choose r := by
    have hm2 : m * 2 ≤ n * (n - 1) := by
      refine Nat.cast_le (α := ℝ).mp ?_
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_two, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hM_le : M_real ≤ ((n : ℝ) / 2) * ((n : ℝ) - 1) :=
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hn_pos.le (by norm_num) hr2)
          (by linarith)).trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn_pos)
            (by positivity))
      linarith
    have hch2 : m ≤ n.choose 2 := by
      rw [Nat.choose_two_right]; exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hm2
    exact hch2.trans (choose_two_le_choose hr hn2r)
  have hd_div : d ≤ r * m / n := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr (Nat.cast_le (α := ℝ).mp ?_)
    rw [Nat.cast_mul, Nat.cast_mul]
    have hrM : (r : ℝ) * M_real = (n : ℝ) * Real.log (n : ℝ) := by
      dsimp only [M_real]; rw [← mul_assoc, mul_div_cancel₀ _ hr_pos.ne']
    have hrm_gt : (n : ℝ) * Real.log (n : ℝ) - (r : ℝ) < (r : ℝ) * (m : ℝ) := by
      have := mul_lt_mul_of_pos_left hm_gt hr_pos; linarith
    have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show r ≤ n by omega)
    have hdn : (d : ℝ) * (n : ℝ) ≤ (1 / 4) * Real.log (n : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right
        (hd_le.trans (mul_le_mul_of_nonneg_right hε_le (by linarith))) hn_pos.le
    have hnL : (1 / 4) * Real.log (n : ℝ) * (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) := by
      nlinarith
    linarith
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hprob_pos : 0 < uniformProb r (Fin n) m (MinDegreeAtLeast (fun _ ↦ d)) :=
    uniformProb_minDegreeAtLeast_pos (by omega : 1 ≤ r)
      (by simpa [Fintype.card_fin] using hm_choose)
      (fun _ ↦ by simpa [Fintype.card_fin] using hd_div)
  have hlt := hN₀ n m (fun _ ↦ d) hnN hm_lo hm_hi hd_win hprob_pos
  have hnot_dvd : ¬ r ∣ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; rintro ⟨q, hq⟩
    have hmod : (r * t + 1) % r = (r * q) % r := congrArg (· % r) hq
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_mod_right] at hmod; omega
  have hcond1 : uniformCondProb r (Fin n) m
      (fun H ↦ (H.perfectMatchingCount : ℝ) ≤ shamirTargetBound r n (1 / 2))
      (MinDegreeAtLeast (fun _ ↦ d)) = 1 := by
    rw [uniformCondProb_def, uniformProb_congr (Q := MinDegreeAtLeast (fun _ ↦ d)) (fun H _ ↦ by
      rw [perfectMatchingCount_eq_zero_of_not_dvd H hnot_dvd, Nat.cast_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨shamirTargetBound_nonneg r n (1 / 2), h⟩⟩),
      div_self hprob_pos.ne']
  linarith

end DivisibilitySharpness

end TauCeti.UniformHypergraph
