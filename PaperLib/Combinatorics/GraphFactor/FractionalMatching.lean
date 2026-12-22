module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fractional Perfect Matchings and the Isolated-Vertex Criterion

This module develops fractional perfect matchings on finite simple graphs
(`SimpleGraph.IsFractionalPerfectMatching` and `SimpleGraph.HasFractionalPerfectMatching`),
isolated-vertex counts (`SimpleGraph.isolatedVerts` and `SimpleGraph.isolatedVertsCard`), bridges
from integral perfect matchings, spanning-subgraph monotonicity, graph-isomorphism invariance, the
Scheinerman–Ullman isolated-vertex characterization via Hall's marriage theorem on the bipartite
double cover, and concrete `[Nontrivial]` witnesses on `Fin 3` and `Fin 4`.

## Main declarations

- `SimpleGraph.IsFractionalPerfectMatching`, `SimpleGraph.isFractionalPerfectMatching_def`,
  `SimpleGraph.isFractionalPerfectMatching_iff`,
  `SimpleGraph.IsFractionalPerfectMatching.nonneg`,
  `SimpleGraph.IsFractionalPerfectMatching.le_one`,
  `SimpleGraph.IsFractionalPerfectMatching.sum_incident_eq_one`:
  edge weightings $h : E(G) \to [0, 1]$ summing to $1$ on the edges incident to every vertex.
- `SimpleGraph.HasFractionalPerfectMatching`, `SimpleGraph.hasFractionalPerfectMatching_def`,
  `SimpleGraph.hasFractionalPerfectMatching_iff`:
  existence of a fractional perfect matching on a finite simple graph.
- `SimpleGraph.isolatedVerts`, `SimpleGraph.isolatedVerts_def`, `SimpleGraph.mem_isolatedVerts_iff`,
  `SimpleGraph.isolatedVertsCard`, `SimpleGraph.isolatedVertsCard_def`,
  `SimpleGraph.isolatedVertsCard_eq_card_filter_degree_eq_zero`,
  `SimpleGraph.isolatedVertsCard_induce_empty_compl`,
  `SimpleGraph.isolatedVertsCard_induce_compl_eq_card_toFinset`,
  `SimpleGraph.isolatedVertsCard_induce_compl_eq_card_filter`,
  `SimpleGraph.Iso.isolatedVertsCard_preimage`:
  isolated vertices and their cardinality, including deleted-vertex characterizations and
  invariance under graph isomorphism.
- `SimpleGraph.HasFractionalPerfectMatching.of_isPerfectMatching`,
  `SimpleGraph.HasFractionalPerfectMatching.mono`,
  `SimpleGraph.Iso.hasFractionalPerfectMatching_iff`:
  integral-to-fractional bridge, spanning-subgraph monotonicity, and isomorphism invariance.
- `SimpleGraph.HasFractionalPerfectMatching.isolatedVertsCard_le`,
  `SimpleGraph.hasFractionalPerfectMatching_iff_forall_isolatedVertsCard_le`:
  Scheinerman–Ullman isolated-vertex criterion $G \text{ has a fractional perfect matching} \iff
  \forall S \subseteq V,\ i(G - S) \le |S|$.
- Concrete `[Nontrivial]` witnesses on `Fin 3` ($K_3$ admits a half-integral fractional perfect
  matching without an integral perfect matching) and `Fin 4` ($K_{1,3}$ fails the criterion).

## References

* Jiaxu Zhong, Yong Lu, *Sufficient conditions for fractional $k$-factor-critical graphs with
  minimum degree to be $k$-factor-critical*, arXiv:2605.27173 (2026) (source licensed under CC0
  1.0).
-/

public section

namespace SimpleGraph

section Definitions

variable {V : Type*}

/-- A weighting `h : G.edgeSet → ℝ` of the edges of a finite simple graph `G` is a **fractional
perfect matching** if `0 ≤ h e ≤ 1` for every edge `e` and the weights of the edges incident to
each vertex `v` sum to `1`. -/
@[expose] def IsFractionalPerfectMatching (G : SimpleGraph V) [Fintype G.edgeSet]
    (h : G.edgeSet → ℝ) : Prop :=
  (∀ e : G.edgeSet, 0 ≤ h e ∧ h e ≤ 1) ∧
  ∀ v : V,
    (∑ e : G.edgeSet, @ite ℝ (v ∈ (e : Sym2 V)) (Classical.propDecidable _) (h e) 0) = 1

/-- Definitional unfolding of `SimpleGraph.IsFractionalPerfectMatching`. -/
theorem isFractionalPerfectMatching_def (G : SimpleGraph V) [Fintype G.edgeSet]
    (h : G.edgeSet → ℝ) :
    G.IsFractionalPerfectMatching h =
      ((∀ e : G.edgeSet, 0 ≤ h e ∧ h e ≤ 1) ∧
      ∀ v : V,
        (∑ e : G.edgeSet, @ite ℝ (v ∈ (e : Sym2 V)) (Classical.propDecidable _) (h e) 0) = 1) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsFractionalPerfectMatching`. -/
@[simp, grind =]
theorem isFractionalPerfectMatching_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    {h : G.edgeSet → ℝ} :
    G.IsFractionalPerfectMatching h ↔
      (∀ e : G.edgeSet, 0 ≤ h e ∧ h e ≤ 1) ∧
      ∀ v : V,
        (∑ e : G.edgeSet, @ite ℝ (v ∈ (e : Sym2 V)) (Classical.propDecidable _) (h e) 0) = 1 :=
  Iff.rfl

theorem IsFractionalPerfectMatching.nonneg {G : SimpleGraph V} [Fintype G.edgeSet]
    {h : G.edgeSet → ℝ} (hh : G.IsFractionalPerfectMatching h) (e : G.edgeSet) :
    0 ≤ h e := (hh.1 e).1

theorem IsFractionalPerfectMatching.le_one {G : SimpleGraph V} [Fintype G.edgeSet]
    {h : G.edgeSet → ℝ} (hh : G.IsFractionalPerfectMatching h) (e : G.edgeSet) :
    h e ≤ 1 := (hh.1 e).2

theorem IsFractionalPerfectMatching.sum_incident_eq_one {G : SimpleGraph V} [Fintype G.edgeSet]
    {h : G.edgeSet → ℝ} (hh : G.IsFractionalPerfectMatching h) (v : V) :
    (∑ e : G.edgeSet, @ite ℝ (v ∈ (e : Sym2 V)) (Classical.propDecidable _) (h e) 0) = 1 :=
  hh.2 v

/-- A finite simple graph `G` **has a fractional perfect matching** if there exists a weighting
`h : G.edgeSet → ℝ` satisfying `SimpleGraph.IsFractionalPerfectMatching`. -/
@[expose] def HasFractionalPerfectMatching [Fintype V] (G : SimpleGraph V) : Prop :=
  by classical exact ∃ h : G.edgeSet → ℝ, G.IsFractionalPerfectMatching h

/-- Definitional unfolding of `SimpleGraph.HasFractionalPerfectMatching`. -/
theorem hasFractionalPerfectMatching_def [Fintype V] (G : SimpleGraph V) :
    G.HasFractionalPerfectMatching =
      (by classical exact ∃ h : G.edgeSet → ℝ, G.IsFractionalPerfectMatching h) :=
  rfl

/-- Logical characterization of `SimpleGraph.HasFractionalPerfectMatching`. -/
@[simp, grind =]
theorem hasFractionalPerfectMatching_iff [Fintype V] {G : SimpleGraph V} :
    G.HasFractionalPerfectMatching ↔
      by classical exact ∃ h : G.edgeSet → ℝ, G.IsFractionalPerfectMatching h :=
  Iff.rfl

/-- The set of isolated vertices of `G`, i.e., vertices with empty neighborhood. -/
@[expose] def isolatedVerts (G : SimpleGraph V) : Set V :=
  {v : V | G.neighborSet v = ∅}

/-- Definitional unfolding of `SimpleGraph.isolatedVerts`. -/
theorem isolatedVerts_def (G : SimpleGraph V) :
    G.isolatedVerts = {v : V | G.neighborSet v = ∅} := rfl

/-- A vertex belongs to `G.isolatedVerts` if and only if it is adjacent to no vertex of `G`. -/
@[simp, grind =]
theorem mem_isolatedVerts_iff {G : SimpleGraph V} {v : V} :
    v ∈ G.isolatedVerts ↔ ∀ w : V, ¬ G.Adj v w := by
  simp [isolatedVerts, Set.ext_iff]

/-- The number `i(G)` of isolated vertices of a simple graph `G` (measured via `Set.ncard`). -/
@[expose] noncomputable def isolatedVertsCard (G : SimpleGraph V) : ℕ :=
  G.isolatedVerts.ncard

/-- Definitional unfolding of `SimpleGraph.isolatedVertsCard`. -/
theorem isolatedVertsCard_def (G : SimpleGraph V) :
    G.isolatedVertsCard = G.isolatedVerts.ncard := rfl

/-- On a finite vertex type with decidable adjacency, `G.isolatedVertsCard` equals the number of
vertices of degree `0`. -/
theorem isolatedVertsCard_eq_card_filter_degree_eq_zero [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.isolatedVertsCard = (Finset.univ.filter fun v : V ↦ G.degree v = 0).card := by
  rw [isolatedVertsCard_def, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [mem_isolatedVerts_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    ← G.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.ext_iff, mem_neighborFinset,
    Finset.notMem_empty, iff_false]

/-- Deleting no vertices preserves `SimpleGraph.isolatedVertsCard`. -/
@[simp]
theorem isolatedVertsCard_induce_empty_compl (G : SimpleGraph V) :
    (G.induce ((∅ : Set V)ᶜ)).isolatedVertsCard = G.isolatedVertsCard := by
  rw [isolatedVertsCard_def, isolatedVertsCard_def,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext v
  simp [mem_isolatedVerts_iff]

/-- Explicit cardinality representation for the number of isolated vertices of `G - S`
(`G.induce ((S : Set V)ᶜ)`): vertices outside `S` having all `G`-neighbors inside `S`. -/
theorem isolatedVertsCard_induce_compl_eq_card_toFinset [Finite V]
    (G : SimpleGraph V) (S : Finset V) :
    (G.induce ((S : Set V)ᶜ)).isolatedVertsCard =
      (Set.toFinite {v : V | v ∉ S ∧ ∀ w, w ∉ S → ¬ G.Adj v w}).toFinset.card := by
  classical
  rw [isolatedVertsCard_def, ← Set.ncard_coe_finset
    (Set.toFinite {v : V | v ∉ S ∧ ∀ w, w ∉ S → ¬ G.Adj v w}).toFinset]
  have himg : Subtype.val '' (G.induce ((S : Set V)ᶜ)).isolatedVerts =
      ((Set.toFinite {v : V | v ∉ S ∧ ∀ w, w ∉ S → ¬ G.Adj v w}).toFinset : Set V) := by
    ext v
    simp only [Set.mem_image, mem_isolatedVerts_iff, comap_adj, Function.Embedding.coe_subtype,
      Subtype.exists, Subtype.forall, Set.mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, hiso, hxv⟩ ↦ hxv ▸ ⟨hx, fun w hw hadj ↦ hiso w hw hadj⟩,
      fun ⟨hv, h⟩ ↦ ⟨v, hv, fun w hw hadj ↦ h w hw hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- On a finite decidable graph, `i(G - S)` equals the number of vertices outside `S` whose
`G`-neighborhood is contained in `S`. -/
theorem isolatedVertsCard_induce_compl_eq_card_filter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (Sᶜ : Set V)).isolatedVertsCard =
      (Finset.univ.filter fun v ↦ v ∉ S ∧ G.neighborFinset v \ S = ∅).card := by
  rw [isolatedVertsCard_induce_compl_eq_card_toFinset]
  congr 1
  ext v
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.sdiff_eq_empty_iff_subset, Finset.subset_iff, mem_neighborFinset]
  exact and_congr_right fun _ ↦
    ⟨fun h _ ha ↦ by_contra fun hn ↦ h _ hn ha, fun h _ hn ha ↦ hn (h ha)⟩

end Definitions

/-! ### Basic Properties: Perfect Matchings, Monotonicity, and Isomorphism Invariance -/

section BasicProperties

variable {V W : Type*}

private noncomputable def edgeVal {G : SimpleGraph V} (h : G.edgeSet → ℝ) (u v : V) : ℝ :=
  by classical exact if hadj : G.Adj u v then h ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ else 0

private lemma edgeVal_symm {G : SimpleGraph V} (h : G.edgeSet → ℝ) (u v : V) :
    edgeVal h u v = edgeVal h v u := by
  classical
  dsimp only [edgeVal]
  by_cases hadj : G.Adj u v
  · have hadj' : G.Adj v u := hadj.symm
    simp only [hadj, hadj', ↓reduceDIte]
    congr 1
    exact Subtype.ext Sym2.eq_swap
  · have hadj' : ¬ G.Adj v u := fun h' ↦ hadj h'.symm
    simp [hadj, hadj']

private lemma edgeVal_nonneg {G : SimpleGraph V} {h : G.edgeSet → ℝ}
    (hh : ∀ e : G.edgeSet, 0 ≤ h e ∧ h e ≤ 1) (u v : V) :
    0 ≤ edgeVal h u v := by
  classical
  dsimp only [edgeVal]
  split_ifs with hadj
  · exact (hh _).1
  · exact le_rfl

private lemma sum_incident_eq_sum_univ_edgeVal [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (h : G.edgeSet → ℝ) (v : V) :
    (∑ e : G.edgeSet, @ite ℝ (v ∈ (e : Sym2 V)) (Classical.propDecidable _) (h e) 0) =
      ∑ w : V, edgeVal h v w := by
  let _ := Classical.propDecidable
  rw [← Finset.sum_filter]
  refine Finset.sum_bij_ne_zero
    (fun e he _ ↦ Sym2.Mem.other (Finset.mem_filter.mp he).2)
    (fun _ _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro e₁ he₁ _ e₂ he₂ _ hoth
    have hv₁ : v ∈ (e₁ : Sym2 V) := (Finset.mem_filter.mp he₁).2
    have hv₂ : v ∈ (e₂ : Sym2 V) := (Finset.mem_filter.mp he₂).2
    apply Subtype.ext
    rw [← Sym2.other_spec hv₁, ← Sym2.other_spec hv₂, hoth]
  · intro w _ hne
    have hadj : G.Adj v w := by
      by_contra hnadj
      simp [edgeVal, hnadj] at hne
    let e : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr hadj⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Sym2.mem_mk_left v w⟩, ?_, ?_⟩
    · intro hzero
      simp [edgeVal, hadj, e, hzero] at hne
    · have hspec := Sym2.other_spec (Sym2.mem_mk_left v w)
      rcases Sym2.eq_iff.mp hspec with h1 | h2
      · exact h1.2
      · exact absurd h2.1 (G.ne_of_adj hadj)
  · intro e he _
    have hv : v ∈ (e : Sym2 V) := (Finset.mem_filter.mp he).2
    have hother : s(v, Sym2.Mem.other hv) = (e : Sym2 V) := Sym2.other_spec hv
    have hadj : G.Adj v (Sym2.Mem.other hv) := by
      rw [← G.mem_edgeSet, hother]
      exact e.property
    simp only [edgeVal, hadj, ↓reduceDIte]
    congr 1
    exact Subtype.ext hother.symm

/-- Every perfect matching of a finite simple graph `G` induces a `{0, 1}`-valued fractional
perfect matching. -/
theorem HasFractionalPerfectMatching.of_isPerfectMatching [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    G.HasFractionalPerfectMatching := by
  classical
  refine ⟨fun e ↦ if (e : Sym2 V) ∈ M.edgeSet then 1 else 0, fun e ↦ ?_, fun v ↦ ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [sum_incident_eq_sum_univ_edgeVal]
    obtain ⟨w, hMw, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM v
    rw [Finset.sum_eq_single w]
    · simp [edgeVal, hMw.adj_sub, Subgraph.mem_edgeSet, hMw]
    · intro u _ huw
      by_cases hadj : G.Adj v u
      · have hnM : ¬ M.Adj v u := fun hMu ↦ huw (huniq u hMu)
        simp [edgeVal, hadj, Subgraph.mem_edgeSet, hnM]
      · simp [edgeVal, hadj]
    · intro hw
      exact (hw (Finset.mem_univ w)).elim

/-- Spanning-subgraph monotonicity: if `G' ≤ G` on a finite vertex type `V` and `G'` has a
fractional perfect matching, then `G` also has a fractional perfect matching. -/
theorem HasFractionalPerfectMatching.mono [Fintype V] {G' G : SimpleGraph V} (hle : G' ≤ G)
    (h : G'.HasFractionalPerfectMatching) :
    G.HasFractionalPerfectMatching := by
  classical
  obtain ⟨h', hh'1, hh'2⟩ := h
  let h : G.edgeSet → ℝ := fun e ↦
    if he : (e : Sym2 V) ∈ G'.edgeSet then h' ⟨e.val, he⟩ else 0
  refine ⟨h, fun e ↦ ?_, fun v ↦ ?_⟩
  · dsimp only [h]
    split_ifs with he
    · exact hh'1 ⟨e.val, he⟩
    · norm_num
  · rw [sum_incident_eq_sum_univ_edgeVal, ← hh'2 v, sum_incident_eq_sum_univ_edgeVal]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [edgeVal, h]
    by_cases hadj' : G'.Adj v w
    · have hadj : G.Adj v w := hle hadj'
      simp [hadj', hadj]
    · by_cases hadj : G.Adj v w <;> simp [hadj', hadj]

private def edgeSetEquivOfIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeSet ≃ H.edgeSet where
  toFun x := ⟨Sym2.map e x.val, by
    rcases x with ⟨u, hu⟩
    induction u using Sym2.ind with
    | _ a b =>
      simpa using e.map_adj_iff.mpr hu⟩
  invFun y := ⟨Sym2.map e.symm y.val, by
    rcases y with ⟨u, hu⟩
    induction u using Sym2.ind with
    | _ a b =>
      simpa using e.symm.map_adj_iff.mpr hu⟩
  left_inv x := Subtype.ext (by simp [Sym2.map_map])
  right_inv y := Subtype.ext (by simp [Sym2.map_map])

/-- Graph isomorphisms preserve the existence of a fractional perfect matching. -/
theorem Iso.hasFractionalPerfectMatching_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasFractionalPerfectMatching ↔ H.HasFractionalPerfectMatching := by
  classical
  let φ := edgeSetEquivOfIso e
  constructor
  · rintro ⟨h, hh1, hh2⟩
    refine ⟨fun y ↦ h (φ.symm y), fun y ↦ hh1 (φ.symm y), fun w ↦ ?_⟩
    rw [← hh2 (e.symm w)]
    refine (Finset.sum_bij (fun (y : H.edgeSet) _ ↦ φ.symm y)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h' ↦ φ.symm.injective h')
      (fun x _ ↦ ⟨φ x, Finset.mem_univ _, φ.symm_apply_apply x⟩) fun y _ ↦ ?_)
    have hmem : w ∈ (y : Sym2 W) ↔ e.symm w ∈ (φ.symm y : Sym2 V) := by
      rcases y with ⟨u, _⟩
      induction u using Sym2.ind with
      | _ a b =>
        simp [φ, edgeSetEquivOfIso, e.symm_apply_eq]
    simp [hmem]
  · rintro ⟨h, hh1, hh2⟩
    refine ⟨fun x ↦ h (φ x), fun x ↦ hh1 (φ x), fun v ↦ ?_⟩
    rw [← hh2 (e v)]
    refine (Finset.sum_bij (fun (x : G.edgeSet) _ ↦ φ x)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h' ↦ φ.injective h')
      (fun y _ ↦ ⟨φ.symm y, Finset.mem_univ _, φ.apply_symm_apply y⟩) fun x _ ↦ ?_)
    have hmem : v ∈ (x : Sym2 V) ↔ e v ∈ (φ x : Sym2 W) := by
      rcases x with ⟨u, _⟩
      induction u using Sym2.ind with
      | _ a b =>
        simp [φ, edgeSetEquivOfIso]
    simp [hmem]

/-- Graph isomorphisms preserve isolated-vertex counts after deleting a vertex subset `S`. -/
theorem Iso.isolatedVertsCard_preimage
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set W) :
    (G.induce (e ⁻¹' S)ᶜ).isolatedVertsCard = (H.induce Sᶜ).isolatedVertsCard := by
  let e' : G.induce (e ⁻¹' S)ᶜ ≃g H.induce Sᶜ :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨e x.val, x.property⟩
          invFun := fun y ↦ ⟨e.symm y.val, fun h ↦ y.property (by simpa using h)⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
      map_rel_iff' := e.map_rel_iff }
  rw [isolatedVertsCard_def, isolatedVertsCard_def]
  have himg : e' '' (G.induce (e ⁻¹' S)ᶜ).isolatedVerts = (H.induce Sᶜ).isolatedVerts := by
    ext ⟨w, hw⟩
    simp only [Set.mem_image, mem_isolatedVerts_iff, comap_adj, Function.Embedding.coe_subtype,
      Subtype.forall, e']
    constructor
    · rintro ⟨⟨v, hv⟩, hiso, hvw⟩ u hu hadj
      have hvw' : e v = w := congrArg Subtype.val hvw
      subst hvw'
      exact hiso (e.symm u) (by simpa using hu) (by simpa using e.symm.map_adj_iff.mpr hadj)
    · intro hiso
      refine ⟨⟨e.symm w, fun h ↦ hw (by simpa using h)⟩, fun u hu hadj ↦ ?_,
        Subtype.ext (e.apply_symm_apply w)⟩
      exact hiso (e u) hu (by simpa using e.map_adj_iff.mpr hadj)
  rw [← himg, Set.ncard_image_of_injective _ e'.injective]

end BasicProperties

/-! ### Scheinerman–Ullman Isolated-Vertex Criterion -/

section IsolatedVertexCriterion

variable {V : Type*}

/-- **Necessity of the isolated-vertex condition**: if a finite simple graph `G` admits a
fractional perfect matching, then `i(G - S) ≤ |S|` for every `S : Finset V`. -/
theorem HasFractionalPerfectMatching.isolatedVertsCard_le [Fintype V]
    {G : SimpleGraph V} (hG : G.HasFractionalPerfectMatching) (S : Finset V) :
    (G.induce (Sᶜ : Set V)).isolatedVertsCard ≤ S.card := by
  classical
  obtain ⟨h, hh_bounds, hh_sum⟩ := hG
  let I : Finset V :=
    (Set.toFinite {v : V | v ∉ S ∧ ∀ w : V, w ∉ S → ¬ G.Adj v w}).toFinset
  have hI_card : (G.induce (Sᶜ : Set V)).isolatedVertsCard = I.card :=
    G.isolatedVertsCard_induce_compl_eq_card_toFinset S
  have hI_edgeVal_zero : ∀ v ∈ I, ∀ w ∉ S, edgeVal h v w = 0 := by
    intro v hvI w hwS
    have hnadj : ¬ G.Adj v w := ((Set.Finite.mem_toFinset _).mp hvI).2 w hwS
    simp [edgeVal, hnadj]
  have hsum_I : (I.card : ℝ) = ∑ v ∈ I, ∑ u ∈ S, edgeVal h v u := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hvI ↦ ?_
    rw [Nat.cast_one, ← hh_sum v, sum_incident_eq_sum_univ_edgeVal]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun w _ hwS ↦ hI_edgeVal_zero v hvI w hwS
  have hsum_S : (S.card : ℝ) = ∑ u ∈ S, ∑ v : V, edgeVal h u v := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Nat.cast_one, ← hh_sum u, sum_incident_eq_sum_univ_edgeVal]
  have hle_real : (I.card : ℝ) ≤ (S.card : ℝ) := by
    rw [hsum_I, hsum_S, Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hsymm : ∑ v ∈ I, edgeVal h v u = ∑ v ∈ I, edgeVal h u v :=
      Finset.sum_congr rfl fun v _ ↦ edgeVal_symm h v u
    rw [hsymm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      fun v _ _ ↦ edgeVal_nonneg hh_bounds u v
  rw [hI_card]
  exact Nat.cast_le.mp hle_real

private lemma hall_condition_of_forall_isolatedVertsCard_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hiso : ∀ S : Finset V, (G.induce (Sᶜ : Set V)).isolatedVertsCard ≤ S.card)
    (A : Finset V) :
    A.card ≤ (A.biUnion fun v ↦ G.neighborFinset v).card := by
  let U : Finset V := A.biUnion fun v ↦ G.neighborFinset v
  let I₀ : Finset V := A \ U
  let U' : Finset V := I₀.biUnion fun v ↦ G.neighborFinset v
  have hU'_sub : U' ⊆ U \ A := by
    intro w hw
    obtain ⟨v, hvI₀, hvw⟩ := Finset.mem_biUnion.mp hw
    have hvA : v ∈ A := (Finset.mem_sdiff.mp hvI₀).1
    have hvU : v ∉ U := (Finset.mem_sdiff.mp hvI₀).2
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hvw
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hvA, hvw⟩, fun hwA ↦ hvU ?_⟩
    exact Finset.mem_biUnion.mpr ⟨w, hwA, (G.mem_neighborFinset w v).mpr hadj.symm⟩
  have hI₀_iso : ∀ v ∈ I₀, v ∉ U' ∧ ∀ w ∉ U', ¬ G.Adj v w := by
    intro v hvI₀
    have hvA : v ∈ A := (Finset.mem_sdiff.mp hvI₀).1
    refine ⟨fun hvU' ↦ (Finset.mem_sdiff.mp (hU'_sub hvU')).2 hvA, fun w hwU' hadj ↦ hwU' ?_⟩
    exact Finset.mem_biUnion.mpr ⟨v, hvI₀, (G.mem_neighborFinset v w).mpr hadj⟩
  have hI₀_le : I₀.card ≤ (G.induce (U'ᶜ : Set V)).isolatedVertsCard := by
    rw [isolatedVertsCard_def, ← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective (G.induce (U'ᶜ : Set V)).isolatedVerts Subtype.val_injective]
    refine Set.ncard_le_ncard (fun v hv ↦ ?_) (Set.toFinite _)
    have hvFin : v ∈ I₀ := Finset.mem_coe.mp hv
    simp only [Set.mem_image, mem_isolatedVerts_iff, comap_adj, Function.Embedding.coe_subtype,
      Subtype.forall, Set.mem_compl_iff, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨(hI₀_iso v hvFin).1, fun w hw ↦ (hI₀_iso v hvFin).2 w hw⟩
  have hI₀_le_U_sdiff : I₀.card ≤ (U \ A).card :=
    hI₀_le.trans ((hiso U').trans (Finset.card_le_card hU'_sub))
  have hA_split : A.card = I₀.card + (A ∩ U).card :=
    (Finset.card_sdiff_add_card_inter A U).symm
  have hU_split : U.card = (U \ A).card + (A ∩ U).card := by
    rw [Finset.inter_comm]
    exact (Finset.card_sdiff_add_card_inter U A).symm
  change A.card ≤ U.card
  omega

/-- **Scheinerman–Ullman isolated-vertex criterion**: a finite simple graph `G` admits a
fractional perfect matching if and only if `i(G - S) ≤ |S|` for every vertex subset `S : Finset V`.
-/
theorem hasFractionalPerfectMatching_iff_forall_isolatedVertsCard_le [Fintype V]
    (G : SimpleGraph V) :
    G.HasFractionalPerfectMatching ↔
      ∀ S : Finset V, (G.induce (Sᶜ : Set V)).isolatedVertsCard ≤ S.card := by
  refine ⟨fun hG S ↦ hG.isolatedVertsCard_le S, fun hiso ↦ ?_⟩
  classical
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun v : V ↦ G.neighborFinset v)).mp (hall_condition_of_forall_isolatedVertsCard_le G hiso)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let ePerm : Equiv.Perm V := Equiv.ofBijective f hf_bij
  have hePerm_adj : ∀ v : V, G.Adj v (ePerm v) := fun v ↦
    (G.mem_neighborFinset v (f v)).mp (hf_mem v)
  let h : G.edgeSet → ℝ := fun e ↦
    Sym2.lift ⟨fun u v ↦
      ((if ePerm u = v then (1 : ℝ) else 0) + (if ePerm v = u then (1 : ℝ) else 0)) / 2,
      fun u v ↦ by simp only [add_comm]⟩ e.val
  refine ⟨h, fun e ↦ ?_, fun v ↦ ?_⟩
  · rcases e with ⟨u, _⟩
    induction u using Sym2.ind with
    | _ a b =>
      dsimp only [h, Sym2.lift_mk]
      split_ifs <;> norm_num
  · rw [sum_incident_eq_sum_univ_edgeVal]
    have hterm : ∀ w : V,
        edgeVal h v w =
          (if ePerm v = w then (1 : ℝ) else 0) / 2 +
            (if ePerm.symm v = w then (1 : ℝ) else 0) / 2 := by
      intro w
      by_cases hadj : G.Adj v w
      · simp only [edgeVal, hadj, ↓reduceDIte, h, Sym2.lift_mk]
        have hsymm : (ePerm w = v) ↔ (ePerm.symm v = w) :=
          ⟨fun h' ↦ by rw [← h', Equiv.symm_apply_apply],
            fun h' ↦ by rw [← h', Equiv.apply_symm_apply]⟩
        simp only [hsymm]
        ring
      · have hne1 : ePerm v ≠ w := fun h' ↦ hadj (h' ▸ hePerm_adj v)
        have hne2 : ePerm.symm v ≠ w := by
          intro h'
          have hadj' := hePerm_adj (ePerm.symm v)
          rw [Equiv.apply_symm_apply, h'] at hadj'
          exact hadj hadj'.symm
        simp [edgeVal, hadj, hne1, hne2]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib,
      Finset.sum_eq_single (ePerm v) (fun w _ hw ↦ by simp [hw.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single (ePerm.symm v) (fun w _ hw ↦ by simp [hw.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    norm_num

end IsolatedVertexCriterion

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness: the triangle $K_3$ (`⊤ : SimpleGraph (Fin 3)`) admits
a fractional perfect matching. -/
theorem hasFractionalPerfectMatching_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).HasFractionalPerfectMatching := by
  rw [hasFractionalPerfectMatching_iff_forall_isolatedVertsCard_le]
  intro S
  classical
  rw [isolatedVertsCard_eq_card_filter_degree_eq_zero]
  revert S
  decide

/-- Concrete `[Nontrivial]` separation witness: the triangle $K_3$ admits no integral perfect
matching, separating fractional perfect matchings from integral perfect matchings. -/
theorem not_exists_isPerfectMatching_top_fin_three :
    ¬ ∃ M : (⊤ : SimpleGraph (Fin 3)).Subgraph, M.IsPerfectMatching := by
  rintro ⟨M, hM⟩
  have heven : Even (Fintype.card (Fin 3)) := hM.even_card
  simp only [Fintype.card_fin] at heven
  exact absurd heven (by decide)

/-- Concrete `[Nontrivial]` negative witness: the star graph $K_{1,3}$ on `Fin 4` (center `0`
adjacent to leaves `1, 2, 3`) admits no fractional perfect matching, as deleting `{0}` leaves `3`
isolated vertices. -/
theorem not_hasFractionalPerfectMatching_star_fin_four :
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun u v ↦ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
        symm.symm _ _ h := h.elim Or.inr Or.inl
        loopless.irrefl u h := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1 }
    ¬ G.HasFractionalPerfectMatching := by
  intro G hG
  have hle := hG.isolatedVertsCard_le ({0} : Finset (Fin 4))
  have hiso : (G.induce (({0} : Finset (Fin 4))ᶜ : Set (Fin 4))).isolatedVertsCard = 3 := by
    classical
    rw [isolatedVertsCard_eq_card_filter_degree_eq_zero]
    decide
  rw [hiso, Finset.card_singleton] at hle
  omega

end Witnesses

end SimpleGraph
