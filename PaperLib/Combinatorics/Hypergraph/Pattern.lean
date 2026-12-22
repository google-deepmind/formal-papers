module

public import PaperLib.Combinatorics.Hypergraph.TuranDensity

/-!
# Uniform Hypergraph Patterns, Blowups, Lagrangians, Turán Pairs, and Stability

This module develops Pikhurko's uniform hypergraph patterns, blowups, pattern Lagrangians,
and Turán-pair / stability interfaces over `TauCeti.UniformHypergraph`:

1. **Uniform patterns, profiles, and blowups**: `UniformPattern`, `empty`, `ofHypergraph`,
   `completePattern`, `profile`, `blowup`, exact edge-count and vertex-degree formulas
   (`card_edges_blowup`, `degree_blowup`), `IsConstruction`, `IsSubconstruction`, isomorphism and
   induced-subhypergraph closure, and the vertex duplication inequality
   (`exists_isConstruction_card_edges_add_degree_le`).
2. **Maximum pattern edge count and Lagrangian**: `maxEdges` (`Λ(P, n)`), Katona–Nemetz–Simonovits
   step monotonicity (`maxEdges_div_choose_antitone_step`), `lagrangian` (`λ(P)`), convergence
   (`tendsto_maxEdges_div_choose`, `tendsto_factorial_mul_maxEdges_div_pow`), part deletion
   (`deletePart`), and minimality (`IsMinimal`).
3. **Turán pairs and stability predicates**: `IsTuranPair`, `IsEventuallyTuranPair`, asymptotic
   edge-count and Turán-density identification
   (`singleTuranNumber_eq_maxEdges_of_isEventuallyTuranPair`,
   `singleTuranDensity_eq_lagrangian_of_isEventuallyTuranPair`), `IsEdgeStable`,
   `IsVertexExtendable`, `IsWeaklyVertexExtendable`, `IsDegreeStable`, and
   `IsDegreeStable.isVertexExtendable`.
4. **Non-vacuity and separation witnesses**: construction and subconstruction separation on `Fin 3`.

The Lagrangian polynomial, KKT optimality, Liu–Pikhurko Lemma 21, and the implication
`IsVertexExtendable.isWeaklyVertexExtendable` are developed in
`PaperLib.Combinatorics.Hypergraph.PatternLagrangian`.

## Main declarations

- `TauCeti.UniformPattern`, `UniformPattern.empty`, `UniformPattern.ofHypergraph`,
  `UniformPattern.completePattern`, `UniformPattern.profile`, `UniformPattern.blowup`,
  `UniformPattern.card_edges_blowup`, `UniformPattern.degree_blowup`,
  `UniformPattern.IsConstruction`, `UniformPattern.IsSubconstruction`,
  `UniformPattern.exists_isConstruction_card_edges_add_degree_le`
- `TauCeti.UniformPattern.maxEdges`, `UniformPattern.maxEdges_div_choose_antitone_step`,
  `UniformPattern.lagrangian`, `UniformPattern.tendsto_maxEdges_div_choose`,
  `UniformPattern.tendsto_factorial_mul_maxEdges_div_pow`, `UniformPattern.deletePart`,
  `UniformPattern.IsMinimal`
- `TauCeti.UniformHypergraph.IsTuranPair`, `UniformHypergraph.IsEventuallyTuranPair`,
  `UniformHypergraph.singleTuranNumber_eq_maxEdges_of_isEventuallyTuranPair`,
  `UniformHypergraph.singleTuranDensity_eq_lagrangian_of_isEventuallyTuranPair`,
  `UniformHypergraph.IsEdgeStable`, `UniformHypergraph.IsVertexExtendable`,
  `UniformHypergraph.IsWeaklyVertexExtendable`, `UniformHypergraph.IsDegreeStable`,
  `UniformHypergraph.IsDegreeStable.isVertexExtendable`

## References

* Jianfeng Hou, Heng Li, Xizhi Liu, Long-Tu Yuan, Yixiao Zhang, *A step towards a general
  density Corr\'{a}di--Hajnal Theorem*, arXiv:2302.09849 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Finset Filter

namespace TauCeti

/-! ### Uniform patterns, profiles, and blowups -/

/-- An **`r`-uniform pattern** on `k` parts: a finite set of `r`-element multisets on `Fin k`. -/
@[ext] structure UniformPattern (r k : ℕ) where
  /-- The multiset hyperedges of the pattern. -/
  edges : Finset (Multiset (Fin k))
  /-- Every multiset edge has cardinality `r`. -/
  edge_card : ∀ Y ∈ edges, Y.card = r

namespace UniformPattern

section BasicAndProfile

variable {r k : ℕ} {U V : Type*}

/-- The **empty** `r`-uniform pattern on `k` parts, containing no multiset edges. -/
def empty (r k : ℕ) : UniformPattern r k :=
  ⟨∅, fun _ hY ↦ absurd hY (Finset.notMem_empty _)⟩

lemma empty_def (r k : ℕ) :
    empty r k = ⟨∅, fun _ hY ↦ absurd hY (Finset.notMem_empty _)⟩ := by rfl

@[simp, grind =] lemma edges_empty (r k : ℕ) : (empty r k).edges = ∅ := by rfl

/-- Coerce an `r`-uniform hypergraph `H` on `Fin k` to a simple `r`-uniform pattern on `k` parts by
sending each `r`-element finset edge `e` to its underlying multiset `e.val`. -/
def ofHypergraph (H : UniformHypergraph r (Fin k)) : UniformPattern r k where
  edges := H.edges.image Finset.val
  edge_card Y hY := by rcases mem_image.mp hY with ⟨e, he, rfl⟩; exact H.edge_card e he

lemma ofHypergraph_def (H : UniformHypergraph r (Fin k)) :
    ofHypergraph H = ⟨H.edges.image Finset.val, fun Y hY ↦ by
      rcases mem_image.mp hY with ⟨e, he, rfl⟩; exact H.edge_card e he⟩ := by rfl

@[simp, grind =] lemma mem_edges_ofHypergraph_iff {H : UniformHypergraph r (Fin k)}
    {Y : Multiset (Fin k)} : Y ∈ (ofHypergraph H).edges ↔ ∃ e ∈ H.edges, e.val = Y := by
  rw [ofHypergraph_def]; simp

@[grind =] lemma val_mem_edges_ofHypergraph_iff {H : UniformHypergraph r (Fin k)}
    {e : Finset (Fin k)} : e.val ∈ (ofHypergraph H).edges ↔ e ∈ H.edges := by
  rw [mem_edges_ofHypergraph_iff]
  exact ⟨fun ⟨f, hf, hEq⟩ ↦ Finset.val_injective hEq ▸ hf, fun he ↦ ⟨e, he, rfl⟩⟩

/-- The **complete `r`-uniform simple pattern** on `k` parts, consisting of all `r`-element
multisets on `Fin k` without repeated parts. -/
def completePattern (r k : ℕ) : UniformPattern r k :=
  ofHypergraph (UniformHypergraph.complete r (Fin k))

lemma completePattern_def (r k : ℕ) :
    completePattern r k = ofHypergraph (UniformHypergraph.complete r (Fin k)) := by rfl

@[simp, grind =] lemma mem_edges_completePattern_iff {Y : Multiset (Fin k)} :
    Y ∈ (completePattern r k).edges ↔ Y.card = r ∧ Y.Nodup := by
  rw [completePattern_def, mem_edges_ofHypergraph_iff]
  refine ⟨?_, fun ⟨hcard, hnodup⟩ ↦ ⟨⟨Y, hnodup⟩, by simpa using hcard, rfl⟩⟩
  rintro ⟨e, he, rfl⟩; exact ⟨UniformHypergraph.mem_edges_complete.mp he, e.nodup⟩

/-- The **profile** of a finite vertex subset `e : Finset V` under a `k`-coloring `c : V → Fin k`:
the multiset `e.val.map c` recording how many vertices of `e` lie in each part `i : Fin k`. -/
def profile (c : V → Fin k) (e : Finset V) : Multiset (Fin k) := e.val.map c

lemma profile_def (c : V → Fin k) (e : Finset V) : profile c e = e.val.map c := by rfl

@[simp, grind =] lemma card_profile (c : V → Fin k) (e : Finset V) :
    (profile c e).card = #e := by rw [profile_def, Multiset.card_map]; rfl

/-- The multiplicity of part `i` in `profile c e` equals `#(e.filter (c · = i))`. -/
lemma count_profile_eq_card_filter (c : V → Fin k) (e : Finset V) (i : Fin k) :
    (profile c e).count i = #(e.filter (c · = i)) := by
  rw [profile_def, Multiset.count_eq_card_filter_eq, Multiset.filter_map]
  simp [Finset.filter, eq_comm]

@[simp, grind =] lemma profile_empty (c : V → Fin k) : profile c (∅ : Finset V) = 0 := by
  rw [profile_def]; simp

lemma profile_insert [DecidableEq V] {c : V → Fin k} {v : V} {e : Finset V} (hv : v ∉ e) :
    profile c (insert v e) = c v ::ₘ profile c e := by
  rw [profile_def, profile_def, insert_val_of_notMem hv, Multiset.map_cons]

lemma profile_erase [DecidableEq V] {c : V → Fin k} {v : V} {e : Finset V} (hv : v ∈ e) :
    profile c (e.erase v) = (profile c e).erase (c v) := by
  have h1 := profile_insert (c := c) (notMem_erase v e)
  rw [insert_erase hv] at h1; rw [h1, Multiset.erase_cons_head]

@[simp, grind =] lemma profile_map (f : U ↪ V) (c : V → Fin k) (e : Finset U) :
    profile c (e.map f) = profile (c ∘ f) e := by
  rw [profile_def, profile_def, map_val, Multiset.map_map]

lemma profile_image [DecidableEq V] {f : U → V} (hf : Function.Injective f) (c : V → Fin k)
    (e : Finset U) : profile c (e.image f) = profile (c ∘ f) e := by
  have h : e.image f = e.map ⟨f, hf⟩ := (map_eq_image ⟨f, hf⟩ e).symm
  rw [h, profile_map]; rfl

end BasicAndProfile

/-! ### Blowups, exact edge count, and vertex degrees -/

section Blowup

variable {r k : ℕ} {U V : Type*}

/-- The **blowup** `P.blowup c` of an `r`-uniform pattern `P` along a part assignment
`c : V → Fin k`: all `r`-element subsets `e ⊆ V` with `profile c e ∈ P.edges`. -/
def blowup [Fintype V] (P : UniformPattern r k) (c : V → Fin k) : UniformHypergraph r V where
  edges := (univ : Finset V).powersetCard r |>.filter (fun e ↦ profile c e ∈ P.edges)
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

lemma blowup_def [Fintype V] (P : UniformPattern r k) (c : V → Fin k) :
    P.blowup c = ⟨(univ : Finset V).powersetCard r |>.filter (fun e ↦ profile c e ∈ P.edges),
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for edges of `P.blowup c`. -/
@[simp, grind =] lemma mem_edges_blowup_iff [Fintype V] {P : UniformPattern r k} {c : V → Fin k}
    {e : Finset V} : e ∈ (P.blowup c).edges ↔ profile c e ∈ P.edges := by
  rw [blowup_def, mem_filter, mem_powersetCard]
  refine ⟨And.right, fun hmem ↦ ⟨⟨subset_univ e, ?_⟩, hmem⟩⟩
  rw [← card_profile c e]; exact P.edge_card _ hmem

@[simp, grind =] lemma blowup_mapEquiv [Fintype U] [Fintype V] (P : UniformPattern r k)
    (c : U → Fin k) (φ : U ≃ V) :
    (P.blowup c).mapEquiv φ = P.blowup (c ∘ φ.symm) := by
  ext e
  rw [UniformHypergraph.mem_mapEquiv_edges_iff, mem_edges_blowup_iff, mem_edges_blowup_iff,
    profile_map]
  rfl

private lemma card_powersetCard_profile_eq (S : Finset V) (c : V → Fin k)
    (Y : Multiset (Fin k)) :
    #((S.powersetCard Y.card).filter (fun e ↦ profile c e = Y)) =
      ∏ i : Fin k, (#(S.filter (c · = i))).choose (Y.count i) := by
  classical
  let F : Fin k → Finset (Finset V) := fun i ↦ (S.filter (c · = i)).powersetCard (Y.count i)
  have hcard_pi :
      #(Fintype.piFinset F) = ∏ i : Fin k, (#(S.filter (c · = i))).choose (Y.count i) := by
    rw [Fintype.card_piFinset]; exact prod_congr rfl fun i _ ↦ card_powersetCard _ _
  rw [← hcard_pi]
  refine card_bij (fun e _ i ↦ e.filter (c · = i)) ?_ ?_ ?_
  · intro e he
    rcases mem_filter.mp he with ⟨heS, hprof⟩
    rw [Fintype.mem_piFinset]; intro i; rw [mem_powersetCard]
    refine ⟨filter_subset_filter _ (mem_powersetCard.mp heS).1, ?_⟩
    rw [← count_profile_eq_card_filter, hprof]
  · intro e₁ _ e₂ _ hEq
    ext v; simpa [mem_filter] using Finset.ext_iff.mp (congrFun hEq (c v)) v
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    let e : Finset V := univ.biUnion f
    have hfilt : ∀ i : Fin k, e.filter (c · = i) = f i := fun i ↦ by
      ext v; simp only [e, mem_filter, mem_biUnion, mem_univ, true_and]
      refine ⟨?_, fun hvi ↦ ⟨⟨i, hvi⟩, (mem_filter.mp ((mem_powersetCard.mp (hf i)).1 hvi)).2⟩⟩
      rintro ⟨⟨j, hvj⟩, hci⟩
      have hcj : c v = j := (mem_filter.mp ((mem_powersetCard.mp (hf j)).1 hvj)).2
      rwa [hcj.symm.trans hci] at hvj
    have heS : e ⊆ S := fun v hv ↦ by
      rcases mem_biUnion.mp hv with ⟨i, _, hvi⟩
      exact (mem_filter.mp ((mem_powersetCard.mp (hf i)).1 hvi)).1
    have hprof : profile c e = Y := by
      ext i; rw [count_profile_eq_card_filter, hfilt i, (mem_powersetCard.mp (hf i)).2]
    exact ⟨e, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨heS, by rw [← card_profile c e, hprof]⟩,
      hprof⟩, funext hfilt⟩

/-- **Exact blowup edge count**: `#(P.blowup c).edges` equals the sum over `Y ∈ P.edges` of
`∏ i : Fin k, (#(univ.filter (c · = i))).choose (Y.count i)`. -/
theorem card_edges_blowup [Fintype V] (P : UniformPattern r k) (c : V → Fin k) :
    #(P.blowup c).edges =
      ∑ Y ∈ P.edges, ∏ i : Fin k, (#(univ.filter (c · = i))).choose (Y.count i) := by
  classical
  have hpart : (P.blowup c).edges =
      P.edges.biUnion fun Y ↦ ((univ : Finset V).powersetCard Y.card).filter (profile c · = Y) := by
    ext e
    simp only [mem_edges_blowup_iff, mem_biUnion, mem_filter, mem_powersetCard, subset_univ,
      true_and]
    exact ⟨fun h ↦ ⟨profile c e, h, (card_profile c e).symm, rfl⟩, fun ⟨_, hY, _, hEq⟩ ↦ hEq ▸ hY⟩
  have hdisj : Set.PairwiseDisjoint (P.edges : Set (Multiset (Fin k)))
      fun Y ↦ ((univ : Finset V).powersetCard Y.card).filter (profile c · = Y) := by
    intro _ _ _ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro _ he₁ he₂; exact hne ((mem_filter.mp he₁).2.symm.trans (mem_filter.mp he₂).2)
  rw [hpart, card_biUnion hdisj]
  exact sum_congr rfl fun Y _ ↦ card_powersetCard_profile_eq univ c Y

/-- **Exact blowup vertex degree**: `(P.blowup c).degree v` equals the sum over `Y ∈ P.edges` with
`c v ∈ Y` of `∏ i : Fin k, (#((univ.erase v).filter (c · = i))).choose ((Y.erase (c v)).count i)`.
-/
theorem degree_blowup [Fintype V] [DecidableEq V] (P : UniformPattern r k) (c : V → Fin k)
    (v : V) :
    (P.blowup c).degree v =
      ∑ Y ∈ P.edges.filter (c v ∈ ·),
        ∏ i : Fin k, (#((univ.erase v).filter (c · = i))).choose ((Y.erase (c v)).count i) := by
  rw [UniformHypergraph.degree_def]
  let S : Finset V := univ.erase v
  let B : Multiset (Fin k) → Finset (Finset V) :=
    fun Y ↦ (S.powersetCard (Y.erase (c v)).card).filter (profile c · = Y.erase (c v))
  have hbij : #((P.blowup c).incEdges v) = #((P.edges.filter (c v ∈ ·)).biUnion B) := by
    refine card_bij (fun e _ ↦ e.erase v) ?_ ?_ ?_
    · intro e he
      rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heB, hve⟩
      have hprof : profile c e ∈ P.edges := mem_edges_blowup_iff.mp heB
      have hcv : c v ∈ profile c e := by rw [profile_def]; exact Multiset.mem_map_of_mem c hve
      refine mem_biUnion.mpr ⟨profile c e, mem_filter.mpr ⟨hprof, hcv⟩,
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun x hx ↦ mem_erase.mpr
          ⟨(mem_erase.mp hx).1, mem_univ x⟩, ?_⟩, profile_erase hve⟩⟩
      rw [← card_profile c (e.erase v), profile_erase hve]
    · intro e₁ he₁ e₂ he₂ hEq
      rw [← insert_erase (UniformHypergraph.mem_incEdges_iff.mp he₁).2,
        ← insert_erase (UniformHypergraph.mem_incEdges_iff.mp he₂).2, hEq]
    · intro f hf
      rcases mem_biUnion.mp hf with ⟨Y, hY, hfY⟩
      rcases mem_filter.mp hY with ⟨hYP, hcvY⟩
      rcases mem_filter.mp hfY with ⟨hfS, hfprof⟩
      have hvf : v ∉ f := fun hv ↦ (mem_erase.mp ((mem_powersetCard.mp hfS).1 hv)).1 rfl
      refine ⟨insert v f, UniformHypergraph.mem_incEdges_iff.mpr ⟨mem_edges_blowup_iff.mpr ?_,
        mem_insert_self v f⟩, erase_insert hvf⟩
      rw [profile_insert hvf, hfprof, Multiset.cons_erase hcvY]; exact hYP
  have hdisj : Set.PairwiseDisjoint ((P.edges.filter (c v ∈ ·)) : Set (Multiset (Fin k))) B := by
    intro Y₁ hY₁ Y₂ hY₂ hne; change Disjoint (B Y₁) (B Y₂); rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    have heq : Y₁.erase (c v) = Y₂.erase (c v) :=
      (mem_filter.mp hf₁).2.symm.trans (mem_filter.mp hf₂).2
    exact hne (by
      rw [← Multiset.cons_erase (mem_filter.mp hY₁).2,
        ← Multiset.cons_erase (mem_filter.mp hY₂).2, heq])
  rw [hbij, card_biUnion hdisj]
  exact sum_congr rfl fun Y _ ↦ card_powersetCard_profile_eq S c (Y.erase (c v))

end Blowup

/-! ### Constructions, subconstructions, and vertex duplication -/

section Constructions

variable {r k : ℕ} {U V : Type*}

/-- An `r`-uniform hypergraph `H` on a finite vertex type `V` is a **`P`-construction** if
`H = P.blowup c` for some part assignment `c : V → Fin k`. -/
def IsConstruction [Fintype V] (P : UniformPattern r k) (H : UniformHypergraph r V) : Prop :=
  ∃ c : V → Fin k, H = P.blowup c

lemma isConstruction_def [Fintype V] (P : UniformPattern r k) (H : UniformHypergraph r V) :
    P.IsConstruction H = ∃ c : V → Fin k, H = P.blowup c := by rfl

@[simp, grind =] lemma isConstruction_iff [Fintype V] {P : UniformPattern r k}
    {H : UniformHypergraph r V} : P.IsConstruction H ↔ ∃ c : V → Fin k, H = P.blowup c := Iff.rfl

/-- An `r`-uniform hypergraph `H` on a finite vertex type `V` is a **`P`-subconstruction** if
`H.edges ⊆ (P.blowup c).edges` for some part assignment `c : V → Fin k`. -/
def IsSubconstruction [Fintype V] (P : UniformPattern r k) (H : UniformHypergraph r V) : Prop :=
  ∃ c : V → Fin k, H.edges ⊆ (P.blowup c).edges

lemma isSubconstruction_def [Fintype V] (P : UniformPattern r k) (H : UniformHypergraph r V) :
    P.IsSubconstruction H = ∃ c : V → Fin k, H.edges ⊆ (P.blowup c).edges := by rfl

@[simp, grind =] lemma isSubconstruction_iff [Fintype V] {P : UniformPattern r k}
    {H : UniformHypergraph r V} :
    P.IsSubconstruction H ↔ ∃ c : V → Fin k, H.edges ⊆ (P.blowup c).edges := Iff.rfl

lemma isSubconstruction_of_isConstruction [Fintype V] {P : UniformPattern r k}
    {H : UniformHypergraph r V} (h : P.IsConstruction H) : P.IsSubconstruction H := by
  rcases h with ⟨c, rfl⟩; exact ⟨c, Subset.rfl⟩

lemma IsSubconstruction.mono_edges [Fintype V] {P : UniformPattern r k}
    {H₁ H₂ : UniformHypergraph r V} (h : P.IsSubconstruction H₂) (hsub : H₁.edges ⊆ H₂.edges) :
    P.IsSubconstruction H₁ := by rcases h with ⟨c, hc⟩; exact ⟨c, hsub.trans hc⟩

lemma IsSubconstruction.induce [Fintype V] [DecidableEq V] {P : UniformPattern r k}
    {H : UniformHypergraph r V} (h : P.IsSubconstruction H) (S : Finset V) :
    P.IsSubconstruction (H.induce S) :=
  h.mono_edges fun _ he ↦ (UniformHypergraph.mem_induce_edges_iff.mp he).1

lemma IsConstruction.mapEquiv [Fintype U] [Fintype V] {P : UniformPattern r k}
    {H : UniformHypergraph r U} (h : P.IsConstruction H) (φ : U ≃ V) :
    P.IsConstruction (H.mapEquiv φ) := by
  rcases h with ⟨c, rfl⟩; exact ⟨c ∘ φ.symm, blowup_mapEquiv P c φ⟩

lemma IsSubconstruction.mapEquiv [Fintype U] [Fintype V] {P : UniformPattern r k}
    {H : UniformHypergraph r U} (h : P.IsSubconstruction H) (φ : U ≃ V) :
    P.IsSubconstruction (H.mapEquiv φ) := by
  rcases h with ⟨c, hc⟩
  refine ⟨c ∘ φ.symm, fun e he ↦ ?_⟩
  rw [← blowup_mapEquiv, UniformHypergraph.mem_mapEquiv_edges_iff]
  exact hc (UniformHypergraph.mem_mapEquiv_edges_iff.mp he)

lemma IsConstruction.of_isIso [Fintype U] [Fintype V] {P : UniformPattern r k}
    {H₁ : UniformHypergraph r U} {H₂ : UniformHypergraph r V}
    (h : P.IsConstruction H₁) (hiso : H₁.IsIso H₂) : P.IsConstruction H₂ := by
  rcases UniformHypergraph.isIso_iff.mp hiso with ⟨φ⟩
  rw [← φ.mapEquiv_eq]; exact h.mapEquiv φ.toEquiv

lemma IsSubconstruction.of_isIso [Fintype U] [Fintype V] {P : UniformPattern r k}
    {H₁ : UniformHypergraph r U} {H₂ : UniformHypergraph r V}
    (h : P.IsSubconstruction H₁) (hiso : H₁.IsIso H₂) : P.IsSubconstruction H₂ := by
  rcases UniformHypergraph.isIso_iff.mp hiso with ⟨φ⟩
  rw [← φ.mapEquiv_eq]; exact h.mapEquiv φ.toEquiv

/-- **Vertex duplication for pattern constructions**: given a `P`-construction `H` on `Fin n` and a
vertex `v : Fin n`, duplicating `v` in its part yields a `P`-construction `H'` on `Fin (n + 1)`
with `#H.edges + H.degree v ≤ #H'.edges`. -/
theorem exists_isConstruction_card_edges_add_degree_le {n : ℕ} {P : UniformPattern r k}
    {H : UniformHypergraph r (Fin n)} (hH : P.IsConstruction H) (v : Fin n) :
    ∃ H' : UniformHypergraph r (Fin (n + 1)), P.IsConstruction H' ∧
      #H.edges + H.degree v ≤ #H'.edges := by
  rcases hH with ⟨c, rfl⟩
  let c' : Fin (n + 1) → Fin k := Fin.snoc (α := fun _ ↦ Fin k) c (c v)
  have hcomp : c' ∘ Fin.castSuccEmb = c := funext fun u ↦ by
    change Fin.snoc (α := fun _ ↦ Fin k) c (c v) u.castSucc = c u
    simp
  have hlast_eq : c' (Fin.last n) = c v := by simp [c']
  have hlast_not : ∀ e : Finset (Fin n), Fin.last n ∉ e.map Fin.castSuccEmb := fun e h ↦ by
    rcases Finset.mem_map.mp h with ⟨u, _, hu⟩; exact Fin.castSucc_ne_last u hu
  refine ⟨P.blowup c', ⟨c', rfl⟩, ?_⟩
  let E₁ : Finset (Finset (Fin (n + 1))) :=
    (P.blowup c).edges.image (Finset.map Fin.castSuccEmb)
  let E₂ : Finset (Finset (Fin (n + 1))) :=
    ((P.blowup c).incEdges v).image fun e ↦ insert (Fin.last n) ((e.erase v).map Fin.castSuccEmb)
  have hE₁ : E₁ ⊆ (P.blowup c').edges := by
    intro e' he'; rcases mem_image.mp he' with ⟨e, he, rfl⟩
    rw [mem_edges_blowup_iff, profile_map, hcomp]; exact mem_edges_blowup_iff.mp he
  have hE₂ : E₂ ⊆ (P.blowup c').edges := by
    intro e' he'; rcases mem_image.mp he' with ⟨e, he, rfl⟩
    rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heB, hve⟩
    rw [mem_edges_blowup_iff, profile_insert (hlast_not _), profile_map, hcomp, hlast_eq,
      ← profile_insert (notMem_erase v e), insert_erase hve]
    exact mem_edges_blowup_iff.mp heB
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]; intro _ he₁ he₂
    rcases mem_image.mp he₁ with ⟨e₁, _, rfl⟩
    rcases mem_image.mp he₂ with ⟨_, _, hEq⟩
    exact hlast_not e₁ (hEq ▸ mem_insert_self _ _)
  have hcard₁ : #E₁ = #(P.blowup c).edges :=
    card_image_of_injective _ (Finset.mapEmbedding Fin.castSuccEmb).injective
  have hcard₂ : #E₂ = (P.blowup c).degree v := by
    rw [UniformHypergraph.degree_def]
    refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
    have herase := congrArg (Finset.erase · (Fin.last n)) hEq
    rw [erase_insert (hlast_not _), erase_insert (hlast_not _)] at herase
    rw [← insert_erase (UniformHypergraph.mem_incEdges_iff.mp he₁).2,
      ← insert_erase (UniformHypergraph.mem_incEdges_iff.mp he₂).2,
      (Finset.mapEmbedding Fin.castSuccEmb).injective herase]
  calc #(P.blowup c).edges + (P.blowup c).degree v
      = #E₁ + #E₂ := by rw [hcard₁, hcard₂]
    _ = #(E₁ ∪ E₂) := (card_union_of_disjoint hdisj).symm
    _ ≤ #(P.blowup c').edges := card_le_card (union_subset hE₁ hE₂)

end Constructions

/-! ### Maximum pattern edge count `Λ(P, n)`, KNS limit, and Lagrangian `λ(P)` -/

section MaxEdgesAndLagrangian

variable {r k : ℕ} {V : Type*}

/-- The **maximum edge count** `Λ(P, n)` of a `P`-construction on `Fin n`. -/
noncomputable def maxEdges (P : UniformPattern r k) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ c : Fin n → Fin k, #(P.blowup c).edges = m}

lemma maxEdges_def (P : UniformPattern r k) (n : ℕ) :
    P.maxEdges n = sSup {m : ℕ | ∃ c : Fin n → Fin k, #(P.blowup c).edges = m} := by rfl

private lemma bddAbove_blowup_edges (P : UniformPattern r k) (n : ℕ) :
    BddAbove {m : ℕ | ∃ c : Fin n → Fin k, #(P.blowup c).edges = m} :=
  ⟨n.choose r, by rintro _ ⟨c, rfl⟩; simpa using (P.blowup c).card_edges_le⟩

/-- Every blowup of `P` on `Fin n` has at most `P.maxEdges n` hyperedges. -/
theorem card_edges_blowup_le_maxEdges (P : UniformPattern r k) {n : ℕ} (c : Fin n → Fin k) :
    #(P.blowup c).edges ≤ P.maxEdges n :=
  le_csSup (bddAbove_blowup_edges P n) ⟨c, rfl⟩

/-- Every blowup of `P` on any finite vertex type `V` has at most `P.maxEdges (Fintype.card V)`
hyperedges. -/
theorem card_edges_blowup_le_maxEdges_of_fintype [Fintype V] (P : UniformPattern r k)
    (c : V → Fin k) : #(P.blowup c).edges ≤ P.maxEdges (Fintype.card V) := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [← UniformHypergraph.card_edges_mapEquiv φ (P.blowup c), blowup_mapEquiv]
  exact P.card_edges_blowup_le_maxEdges (c ∘ φ.symm)

/-- When `0 < k`, some `k`-coloring on `Fin n` attains `P.maxEdges n`. -/
theorem exists_card_edges_blowup_eq_maxEdges (P : UniformPattern r k) (hk : 0 < k) (n : ℕ) :
    ∃ c : Fin n → Fin k, #(P.blowup c).edges = P.maxEdges n := by
  have hne : {m : ℕ | ∃ c : Fin n → Fin k, #(P.blowup c).edges = m}.Nonempty :=
    ⟨#(P.blowup (fun _ : Fin n ↦ ⟨0, hk⟩)).edges, ⟨fun _ ↦ ⟨0, hk⟩, rfl⟩⟩
  exact Nat.sSup_mem hne (bddAbove_blowup_edges P n)

/-- The maximum edge count `P.maxEdges n` never exceeds `n.choose r`. -/
theorem maxEdges_le_choose (P : UniformPattern r k) (n : ℕ) : P.maxEdges n ≤ n.choose r := by
  rw [maxEdges_def]; refine csSup_le' ?_; rintro _ ⟨c, rfl⟩
  simpa using (P.blowup c).card_edges_le

private lemma maxEdges_eq_zero_of_k_zero {n : ℕ} (P : UniformPattern r 0) (hn : 0 < n) :
    P.maxEdges n = 0 := by
  have hemp : {m : ℕ | ∃ c : Fin n → Fin 0, #(P.blowup c).edges = m} = ∅ := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro c; exact Fin.elim0 (c ⟨0, hn⟩)
  rw [maxEdges_def, hemp]; exact sSup_empty

private lemma succ_mul_choose_eq_choose_mul_sub {n m : ℕ} (h : m ≤ n) :
    (n + 1) * n.choose m = (n + 1).choose m * (n + 1 - m) := by
  refine Nat.eq_of_mul_eq_mul_right (show 0 < m.factorial * (n - m).factorial by positivity) ?_
  calc (n + 1) * n.choose m * (m.factorial * (n - m).factorial)
      = (n + 1) * (n.choose m * m.factorial * (n - m).factorial) := by ring
    _ = (n + 1).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial h, Nat.factorial_succ]
    _ = (n + 1).choose m * m.factorial * (n + 1 - m).factorial :=
          (Nat.choose_mul_factorial_mul_factorial (show m ≤ n + 1 by omega)).symm
    _ = (n + 1).choose m * (n + 1 - m) * (m.factorial * (n - m).factorial) := by
          rw [show n + 1 - m = (n - m) + 1 by omega, Nat.factorial_succ]; ring

/-- **Katona–Nemetz–Simonovits step monotonicity for patterns**: for every `r ≤ n`,
`(P.maxEdges (n + 1) : ℝ) / ((n + 1).choose r : ℝ) ≤ (P.maxEdges n : ℝ) / (n.choose r : ℝ)`. -/
theorem maxEdges_div_choose_antitone_step (P : UniformPattern r k) {n : ℕ} (hrn : r ≤ n) :
    (P.maxEdges (n + 1) : ℝ) / ((n + 1).choose r : ℝ) ≤
      (P.maxEdges n : ℝ) / (n.choose r : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [maxEdges_eq_zero_of_k_zero P (Nat.succ_pos n), Nat.cast_zero, zero_div]; positivity
  · rcases P.exists_card_edges_blowup_eq_maxEdges hk (n + 1) with ⟨c, hc⟩
    let H := P.blowup c
    have havg := H.sum_card_edges_induce_powersetCard (univ : Finset (Fin (n + 1))) (m := n)
      hrn (by simp)
    have hsum_le : ∑ U ∈ (univ : Finset (Fin (n + 1))).powersetCard n, #(H.induce U).edges ≤
        (n + 1) * P.maxEdges n := by
      calc ∑ U ∈ (univ : Finset (Fin (n + 1))).powersetCard n, #(H.induce U).edges
          ≤ ∑ _U ∈ (univ : Finset (Fin (n + 1))).powersetCard n, P.maxEdges n :=
            sum_le_sum fun U hU ↦ by
              let emb : ↥U ↪ Fin (n + 1) := ⟨Subtype.val, Subtype.val_injective⟩
              have hcard_eq : #(H.induce U).edges = #(P.blowup (c ∘ emb)).edges := by
                refine card_bij (fun e _ ↦ e.subtype (· ∈ U)) ?_ ?_ ?_
                · intro e he
                  rcases UniformHypergraph.mem_induce_edges_iff.mp he with ⟨heH, heU⟩
                  rw [mem_edges_blowup_iff] at heH ⊢
                  have hmap : (e.subtype (· ∈ U)).map emb = e := by
                    ext x; simp only [Finset.mem_map, mem_subtype, emb, Function.Embedding.coeFn_mk,
                      Subtype.exists, exists_and_right, exists_eq_right]
                    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨heU hx, hx⟩⟩
                  rwa [← profile_map emb c, hmap]
                · intro e₁ he₁ e₂ he₂ hEq
                  have hsub₁ := (UniformHypergraph.mem_induce_edges_iff.mp he₁).2
                  have hsub₂ := (UniformHypergraph.mem_induce_edges_iff.mp he₂).2
                  ext x
                  by_cases hxU : x ∈ U
                  · simpa [mem_subtype] using Finset.ext_iff.mp hEq ⟨x, hxU⟩
                  · exact iff_of_false (fun hx ↦ hxU (hsub₁ hx)) (fun hx ↦ hxU (hsub₂ hx))
                · intro f hf
                  rw [mem_edges_blowup_iff] at hf
                  refine ⟨f.map emb,
                    UniformHypergraph.mem_induce_edges_iff.mpr
                      ⟨mem_edges_blowup_iff.mpr ?_, ?_⟩, ?_⟩
                  · rw [profile_map]; exact hf
                  · intro x hx; rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.property
                  · ext ⟨x, hx⟩
                    simp only [mem_subtype, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
                    refine ⟨?_, fun hxf ↦ ⟨⟨x, hx⟩, hxf, rfl⟩⟩
                    rintro ⟨⟨y, hy⟩, hyf, hEq⟩; dsimp only at hEq; subst hEq; exact hyf
              rw [hcard_eq]
              calc #(P.blowup (c ∘ emb)).edges
                  ≤ P.maxEdges (Fintype.card ↥U) := P.card_edges_blowup_le_maxEdges_of_fintype _
                _ = P.maxEdges n := by rw [Fintype.card_coe, (mem_powersetCard.mp hU).2]
        _ = (n + 1) * P.maxEdges n := by
            rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin,
              Nat.choose_succ_self_right, smul_eq_mul]
    have hnat_step : P.maxEdges (n + 1) * (n + 1 - r) ≤ (n + 1) * P.maxEdges n := by
      rw [← hc, ← UniformHypergraph.induce_univ (P.blowup c),
        ← show (n + 1 - r).choose (n - r) = n + 1 - r by
          rw [show n + 1 - r = (n - r) + 1 by omega, Nat.choose_succ_self_right]]
      simpa [card_univ, Fintype.card_fin] using havg.symm.trans_le hsum_le
    have hnat_mul : P.maxEdges (n + 1) * n.choose r ≤ P.maxEdges n * (n + 1).choose r :=
      Nat.le_of_mul_le_mul_right (by
        calc P.maxEdges (n + 1) * n.choose r * (n + 1 - r)
            = P.maxEdges (n + 1) * (n + 1 - r) * n.choose r := by ring
          _ ≤ (n + 1) * P.maxEdges n * n.choose r := Nat.mul_le_mul_right _ hnat_step
          _ = P.maxEdges n * ((n + 1) * n.choose r) := by ring
          _ = P.maxEdges n * (n + 1).choose r * (n + 1 - r) := by
              rw [succ_mul_choose_eq_choose_mul_sub hrn]; ring) (by omega)
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))
      (by exact_mod_cast Nat.choose_pos hrn)]
    exact_mod_cast hnat_mul

/-- The normalized maximum edge density `n ↦ (P.maxEdges n : ℝ) / (n.choose r : ℝ)` is antitone on
`Set.Ici r`. -/
theorem antitoneOn_maxEdges_div_choose (P : UniformPattern r k) :
    AntitoneOn (fun n : ℕ ↦ (P.maxEdges n : ℝ) / (n.choose r : ℝ)) (Set.Ici r) := by
  intro a ha b _ hab
  induction hab with
  | refl => exact le_rfl
  | @step m ham ih =>
      exact (P.maxEdges_div_choose_antitone_step (ha.trans ham)).trans
        (ih (Set.mem_Ici.mpr (ha.trans ham)))

/-- The **Lagrangian** `λ(P) = lim_{n → ∞} Λ(P, n) / n.choose r` of an `r`-uniform pattern `P`. -/
noncomputable def lagrangian (P : UniformPattern r k) : ℝ :=
  limUnder atTop fun n : ℕ ↦ (P.maxEdges n : ℝ) / (n.choose r : ℝ)

lemma lagrangian_def (P : UniformPattern r k) :
    P.lagrangian = limUnder atTop fun n : ℕ ↦ (P.maxEdges n : ℝ) / (n.choose r : ℝ) := by rfl

/-- The normalized maximum edge counts `(P.maxEdges n : ℝ) / (n.choose r : ℝ)` converge to
`P.lagrangian` as `n → ∞`. -/
theorem tendsto_maxEdges_div_choose (P : UniformPattern r k) :
    Tendsto (fun n : ℕ ↦ (P.maxEdges n : ℝ) / (n.choose r : ℝ)) atTop (nhds P.lagrangian) := by
  let f : ℕ → ℝ := fun n ↦ (P.maxEdges n : ℝ) / (n.choose r : ℝ)
  let L : ℝ := sInf (f '' Set.Ici r)
  have hne : (f '' Set.Ici r).Nonempty := ⟨f r, Set.mem_image_of_mem f (Set.mem_Ici.mpr le_rfl)⟩
  have hbdd : BddBelow (f '' Set.Ici r) := ⟨0, by rintro _ ⟨n, _, rfl⟩; positivity⟩
  have hlim : Tendsto f atTop (nhds L) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    rcases exists_lt_of_csInf_lt hne (show L < L + ε by linarith) with ⟨_, ⟨N, hN, rfl⟩, hNlt⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlo : L ≤ f n := csInf_le hbdd (Set.mem_image_of_mem f (hN.trans hn))
    have hhi : f n ≤ f N := P.antitoneOn_maxEdges_div_choose hN (hN.trans hn) hn
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
  have hEq : P.lagrangian = L := by rw [lagrangian_def]; exact hlim.limUnder_eq
  rwa [hEq]

/-- Power-normalized convergence: `(r.factorial : ℝ) * (P.maxEdges n : ℝ) / (n : ℝ) ^ r` converges
to `P.lagrangian` as `n → ∞`. -/
theorem tendsto_factorial_mul_maxEdges_div_pow (P : UniformPattern r k) :
    Tendsto (fun n : ℕ ↦ (r.factorial : ℝ) * (P.maxEdges n : ℝ) / (n : ℝ) ^ r)
      atTop (nhds P.lagrangian) := by
  have hmul := P.tendsto_maxEdges_div_choose.mul
    (UniformHypergraph.tendsto_factorial_mul_choose_div_pow r)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  have hc0 : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  field_simp [hc0]

/-- The Lagrangian `P.lagrangian` is nonnegative. -/
theorem lagrangian_nonneg (P : UniformPattern r k) : 0 ≤ P.lagrangian :=
  ge_of_tendsto' P.tendsto_maxEdges_div_choose fun _ ↦ by positivity

/-- The Lagrangian `P.lagrangian` is at most `1`. -/
theorem lagrangian_le_one (P : UniformPattern r k) : P.lagrangian ≤ 1 :=
  le_of_tendsto' P.tendsto_maxEdges_div_choose fun n ↦
    div_le_one_of_le₀ (by exact_mod_cast P.maxEdges_le_choose n) (by positivity)

/-- For every `n ≥ r`, `P.lagrangian ≤ (P.maxEdges n : ℝ) / (n.choose r : ℝ)`. -/
theorem lagrangian_le_maxEdges_div_choose (P : UniformPattern r k) {n : ℕ} (hrn : r ≤ n) :
    P.lagrangian ≤ (P.maxEdges n : ℝ) / (n.choose r : ℝ) :=
  le_of_tendsto P.tendsto_maxEdges_div_choose <| by
    filter_upwards [eventually_ge_atTop n] with m hm
    exact P.antitoneOn_maxEdges_div_choose hrn (hrn.trans hm) hm

/-- Deleting part `i : Fin k` from `P`: keeps all multiset edges `Y ∈ P.edges` with `i ∉ Y`. -/
def deletePart (P : UniformPattern r k) (i : Fin k) : UniformPattern r k where
  edges := P.edges.filter (i ∉ ·)
  edge_card Y hY := P.edge_card Y (mem_filter.mp hY).1

lemma deletePart_def (P : UniformPattern r k) (i : Fin k) :
    P.deletePart i = ⟨P.edges.filter (i ∉ ·), fun Y hY ↦ P.edge_card Y (mem_filter.mp hY).1⟩ := by
  rfl

@[simp, grind =] lemma mem_edges_deletePart_iff {P : UniformPattern r k} {i : Fin k}
    {Y : Multiset (Fin k)} : Y ∈ (P.deletePart i).edges ↔ Y ∈ P.edges ∧ i ∉ Y := by
  rw [deletePart_def, mem_filter]

/-- Deleting a part does not increase the pattern Lagrangian. -/
theorem deletePart_lagrangian_le (P : UniformPattern r k) (i : Fin k) :
    (P.deletePart i).lagrangian ≤ P.lagrangian := by
  refine le_of_tendsto_of_tendsto (P.deletePart i).tendsto_maxEdges_div_choose
    P.tendsto_maxEdges_div_choose (Eventually.of_forall fun n ↦ ?_)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hle : (P.deletePart i).maxEdges n ≤ P.maxEdges n := by
    rw [maxEdges_def]; refine csSup_le' ?_; rintro _ ⟨c, rfl⟩
    refine (card_le_card fun e he ↦ ?_).trans (P.card_edges_blowup_le_maxEdges c)
    rw [mem_edges_blowup_iff] at he ⊢; exact (mem_edges_deletePart_iff.mp he).1
  exact_mod_cast hle

/-- A pattern `P` on `k` parts is **minimal** if `0 < k` and deleting any part `i : Fin k` strictly
decreases its Lagrangian: `(P.deletePart i).lagrangian < P.lagrangian`. -/
def IsMinimal (P : UniformPattern r k) : Prop :=
  0 < k ∧ ∀ i : Fin k, (P.deletePart i).lagrangian < P.lagrangian

lemma isMinimal_def (P : UniformPattern r k) :
    P.IsMinimal = (0 < k ∧ ∀ i : Fin k, (P.deletePart i).lagrangian < P.lagrangian) := by rfl

@[simp, grind =] lemma isMinimal_iff {P : UniformPattern r k} :
    P.IsMinimal ↔ 0 < k ∧ ∀ i : Fin k, (P.deletePart i).lagrangian < P.lagrangian := Iff.rfl

end MaxEdgesAndLagrangian

end UniformPattern

/-! ### Turán pairs and stability predicates -/

namespace UniformHypergraph

section TuranPairsAndStability

variable {r k : ℕ} {W : Type*} [Fintype W]

/-- `(F, P)` is a **Turán pair** if every blowup of `P` is `F`-free and every maximum `F`-free
`r`-uniform hypergraph on `Fin n` is a `P`-construction. -/
def IsTuranPair (F : UniformHypergraph r W) (P : UniformPattern r k) : Prop :=
  (∀ (n : ℕ) (c : Fin n → Fin k), ¬ F.Embeds (P.blowup c)) ∧
    (∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
      ¬ F.Embeds H → #H.edges = singleTuranNumber F n → P.IsConstruction H)

lemma isTuranPair_def (F : UniformHypergraph r W) (P : UniformPattern r k) :
    F.IsTuranPair P =
      ((∀ (n : ℕ) (c : Fin n → Fin k), ¬ F.Embeds (P.blowup c)) ∧
        (∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
          ¬ F.Embeds H → #H.edges = singleTuranNumber F n → P.IsConstruction H)) := by rfl

@[simp, grind =] lemma isTuranPair_iff {F : UniformHypergraph r W} {P : UniformPattern r k} :
    F.IsTuranPair P ↔
      (∀ (n : ℕ) (c : Fin n → Fin k), ¬ F.Embeds (P.blowup c)) ∧
        (∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
          ¬ F.Embeds H → #H.edges = singleTuranNumber F n → P.IsConstruction H) := Iff.rfl

/-- `(F, P)` is an **eventually Turán pair** if every blowup of `P` is `F`-free and for all
sufficiently large `n`, every maximum `F`-free `r`-uniform hypergraph on `Fin n` is a
`P`-construction. -/
def IsEventuallyTuranPair (F : UniformHypergraph r W) (P : UniformPattern r k) : Prop :=
  (∀ (n : ℕ) (c : Fin n → Fin k), ¬ F.Embeds (P.blowup c)) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ H : UniformHypergraph r (Fin n),
      ¬ F.Embeds H → #H.edges = singleTuranNumber F n → P.IsConstruction H)

lemma isEventuallyTuranPair_def (F : UniformHypergraph r W) (P : UniformPattern r k) :
    F.IsEventuallyTuranPair P =
      ((∀ (n : ℕ) (c : Fin n → Fin k), ¬ F.Embeds (P.blowup c)) ∧
        (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ H : UniformHypergraph r (Fin n),
          ¬ F.Embeds H → #H.edges = singleTuranNumber F n → P.IsConstruction H)) := by rfl

@[simp, grind =] lemma isEventuallyTuranPair_iff {F : UniformHypergraph r W}
    {P : UniformPattern r k} :
    F.IsEventuallyTuranPair P ↔
      (∀ (n : ℕ) (c : Fin n → Fin k), ¬ F.Embeds (P.blowup c)) ∧
        (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ H : UniformHypergraph r (Fin n),
          ¬ F.Embeds H → #H.edges = singleTuranNumber F n → P.IsConstruction H) := Iff.rfl

/-- Every Turán pair is an eventually Turán pair. -/
lemma IsTuranPair.isEventuallyTuranPair {F : UniformHypergraph r W} {P : UniformPattern r k}
    (h : F.IsTuranPair P) : F.IsEventuallyTuranPair P :=
  ⟨h.1, 0, fun n _ ↦ h.2 n⟩

/-- If `(F, P)` is an eventually Turán pair, then `singleTuranNumber F n = P.maxEdges n` for all
sufficiently large `n`. -/
theorem singleTuranNumber_eq_maxEdges_of_isEventuallyTuranPair {F : UniformHypergraph r W}
    {P : UniformPattern r k} (h : F.IsEventuallyTuranPair P) :
    ∀ᶠ n : ℕ in atTop, singleTuranNumber F n = P.maxEdges n := by
  rcases h with ⟨hfree, N₀, hN₀⟩
  filter_upwards [eventually_ge_atTop N₀] with n hn
  refine le_antisymm ?_ ?_
  · by_cases hempty : ¬ F.Embeds (empty r (Fin n))
    · rcases exists_not_embeds_card_edges_eq_singleTuranNumber hempty with ⟨H, hHfree, hHcard⟩
      rcases hN₀ n hn H hHfree hHcard with ⟨c, rfl⟩
      rw [← hHcard]; exact P.card_edges_blowup_le_maxEdges c
    · push Not at hempty
      have hzero : singleTuranNumber F n = 0 := by
        rw [singleTuranNumber_def, turanNumber_def]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun G hG ↦ ?_)
        have hGfree := isFree_singletonFamily_iff.mp (mem_freeHypergraphs_iff.mp hG)
        rcases embeds_iff.mp hempty with ⟨f, hf⟩
        exact absurd (embeds_iff.mpr ⟨f, isEmbed_iff.mpr
          ⟨(isEmbed_iff.mp hf).1, (isEmbed_iff.mp hf).2.mono_right (by simp)⟩⟩) hGfree
      omega
  · rw [UniformPattern.maxEdges_def]
    refine csSup_le' ?_
    rintro _ ⟨c, rfl⟩
    exact card_edges_le_singleTuranNumber (hfree n c)

/-- **Turán density equals pattern Lagrangian** for any eventually Turán pair `(F, P)`:
`singleTuranDensity F = P.lagrangian`. -/
theorem singleTuranDensity_eq_lagrangian_of_isEventuallyTuranPair {F : UniformHypergraph r W}
    {P : UniformPattern r k} (h : F.IsEventuallyTuranPair P) :
    singleTuranDensity F = P.lagrangian := by
  have h1 : Tendsto (fun n : ℕ ↦ (P.maxEdges n : ℝ) / (n.choose r : ℝ))
      atTop (nhds (singleTuranDensity F)) := by
    refine (tendsto_singleTuranNumber_div_choose F).congr' ?_
    filter_upwards [singleTuranNumber_eq_maxEdges_of_isEventuallyTuranPair h] with n hn
    rw [hn]
  exact tendsto_nhds_unique h1 P.tendsto_maxEdges_div_choose

/-- `F` is **edge-stable** with respect to `P` if every sufficiently large `F`-free hypergraph
with at least `(π(F) - ζ) * n.choose r` edges contains a `P`-subconstruction with at least
`(π(F) - δ) * n.choose r` edges. -/
def IsEdgeStable (F : UniformHypergraph r W) (P : UniformPattern r k) : Prop :=
  ∀ δ > 0, ∃ N₀ : ℕ, ∃ ζ > 0, ∀ n : ℕ, N₀ ≤ n →
    ∀ H : UniformHypergraph r (Fin n), ¬ F.Embeds H →
      (singleTuranDensity F - ζ) * (n.choose r : ℝ) ≤ (#H.edges : ℝ) →
      ∃ H' : UniformHypergraph r (Fin n), H'.edges ⊆ H.edges ∧
        (singleTuranDensity F - δ) * (n.choose r : ℝ) ≤ (#H'.edges : ℝ) ∧
        P.IsSubconstruction H'

lemma isEdgeStable_def (F : UniformHypergraph r W) (P : UniformPattern r k) :
    F.IsEdgeStable P =
      (∀ δ > 0, ∃ N₀ : ℕ, ∃ ζ > 0, ∀ n : ℕ, N₀ ≤ n →
        ∀ H : UniformHypergraph r (Fin n), ¬ F.Embeds H →
          (singleTuranDensity F - ζ) * (n.choose r : ℝ) ≤ (#H.edges : ℝ) →
          ∃ H' : UniformHypergraph r (Fin n), H'.edges ⊆ H.edges ∧
            (singleTuranDensity F - δ) * (n.choose r : ℝ) ≤ (#H'.edges : ℝ) ∧
            P.IsSubconstruction H') := by rfl

@[simp, grind =] lemma isEdgeStable_iff {F : UniformHypergraph r W} {P : UniformPattern r k} :
    F.IsEdgeStable P ↔
      ∀ δ > 0, ∃ N₀ : ℕ, ∃ ζ > 0, ∀ n : ℕ, N₀ ≤ n →
        ∀ H : UniformHypergraph r (Fin n), ¬ F.Embeds H →
          (singleTuranDensity F - ζ) * (n.choose r : ℝ) ≤ (#H.edges : ℝ) →
          ∃ H' : UniformHypergraph r (Fin n), H'.edges ⊆ H.edges ∧
            (singleTuranDensity F - δ) * (n.choose r : ℝ) ≤ (#H'.edges : ℝ) ∧
            P.IsSubconstruction H' := Iff.rfl

/-- `F` is **vertex-extendable** with respect to `P` if for large `n`, every `F`-free `H` on
`Fin n` with `δ(H) ≥ (π(F) - ζ) * (n - 1).choose (r - 1)` for which `H - v` is a
`P`-subconstruction is itself a `P`-subconstruction. -/
def IsVertexExtendable (F : UniformHypergraph r W) (P : UniformPattern r k) : Prop :=
  ∃ N₀ : ℕ, ∃ ζ > 0, ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
    ∀ H : UniformHypergraph r (Fin n), ¬ F.Embeds H →
      (singleTuranDensity F - ζ) * ((n - 1).choose (r - 1) : ℝ) ≤ (H.minDegree : ℝ) →
      ∀ v : Fin n, P.IsSubconstruction (H.induce (univ.erase v)) → P.IsSubconstruction H

lemma isVertexExtendable_def (F : UniformHypergraph r W) (P : UniformPattern r k) :
    F.IsVertexExtendable P =
      (∃ N₀ : ℕ, ∃ ζ > 0, ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
        ∀ H : UniformHypergraph r (Fin n), ¬ F.Embeds H →
          (singleTuranDensity F - ζ) * ((n - 1).choose (r - 1) : ℝ) ≤ (H.minDegree : ℝ) →
          ∀ v : Fin n, P.IsSubconstruction (H.induce (univ.erase v)) →
            P.IsSubconstruction H) := by rfl

@[simp, grind =] lemma isVertexExtendable_iff {F : UniformHypergraph r W}
    {P : UniformPattern r k} :
    F.IsVertexExtendable P ↔
      ∃ N₀ : ℕ, ∃ ζ > 0, ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
        ∀ H : UniformHypergraph r (Fin n), ¬ F.Embeds H →
          (singleTuranDensity F - ζ) * ((n - 1).choose (r - 1) : ℝ) ≤ (H.minDegree : ℝ) →
          ∀ v : Fin n, P.IsSubconstruction (H.induce (univ.erase v)) →
            P.IsSubconstruction H := Iff.rfl

/-- `F` is **weakly vertex-extendable** with respect to `P` if for every `δ > 0`, for large `n`
and small `ζ > 0`, every `F`-free `H` on `Fin n` with `δ(H) ≥ (π(F) - ζ) * (n - 1).choose (r - 1)`
and a vertex `v` with `H - v` a `P`-subconstruction satisfies
`H.degree v ≤ (π(F) + δ) * (n - 1).choose (r - 1)`. -/
def IsWeaklyVertexExtendable (F : UniformHypergraph r W) (P : UniformPattern r k) : Prop :=
  ∀ δ > 0, ∃ N₀ : ℕ, ∃ ζ > 0, ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
    ∀ H : UniformHypergraph r (Fin n), ¬ F.Embeds H →
      (singleTuranDensity F - ζ) * ((n - 1).choose (r - 1) : ℝ) ≤ (H.minDegree : ℝ) →
      ∀ v : Fin n, P.IsSubconstruction (H.induce (univ.erase v)) →
        (H.degree v : ℝ) ≤ (singleTuranDensity F + δ) * ((n - 1).choose (r - 1) : ℝ)

lemma isWeaklyVertexExtendable_def (F : UniformHypergraph r W) (P : UniformPattern r k) :
    F.IsWeaklyVertexExtendable P =
      (∀ δ > 0, ∃ N₀ : ℕ, ∃ ζ > 0, ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
        ∀ H : UniformHypergraph r (Fin n), ¬ F.Embeds H →
          (singleTuranDensity F - ζ) * ((n - 1).choose (r - 1) : ℝ) ≤ (H.minDegree : ℝ) →
          ∀ v : Fin n, P.IsSubconstruction (H.induce (univ.erase v)) →
            (H.degree v : ℝ) ≤ (singleTuranDensity F + δ) * ((n - 1).choose (r - 1) : ℝ)) := by rfl

@[simp, grind =] lemma isWeaklyVertexExtendable_iff {F : UniformHypergraph r W}
    {P : UniformPattern r k} :
    F.IsWeaklyVertexExtendable P ↔
      ∀ δ > 0, ∃ N₀ : ℕ, ∃ ζ > 0, ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
        ∀ H : UniformHypergraph r (Fin n), ¬ F.Embeds H →
          (singleTuranDensity F - ζ) * ((n - 1).choose (r - 1) : ℝ) ≤ (H.minDegree : ℝ) →
          ∀ v : Fin n, P.IsSubconstruction (H.induce (univ.erase v)) →
            (H.degree v : ℝ) ≤ (singleTuranDensity F + δ) * ((n - 1).choose (r - 1) : ℝ) := Iff.rfl

/-- `F` is **degree-stable** with respect to `P` if for large `n` and some `ζ > 0`, every `F`-free
`H` on `Fin n` with `δ(H) ≥ (π(F) - ζ) * (n - 1).choose (r - 1)` is a `P`-subconstruction. -/
def IsDegreeStable (F : UniformHypergraph r W) (P : UniformPattern r k) : Prop :=
  ∃ N₀ : ℕ, ∃ ζ > 0, ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
    ∀ H : UniformHypergraph r (Fin n), ¬ F.Embeds H →
      (singleTuranDensity F - ζ) * ((n - 1).choose (r - 1) : ℝ) ≤ (H.minDegree : ℝ) →
      P.IsSubconstruction H

lemma isDegreeStable_def (F : UniformHypergraph r W) (P : UniformPattern r k) :
    F.IsDegreeStable P =
      (∃ N₀ : ℕ, ∃ ζ > 0, ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
        ∀ H : UniformHypergraph r (Fin n), ¬ F.Embeds H →
          (singleTuranDensity F - ζ) * ((n - 1).choose (r - 1) : ℝ) ≤ (H.minDegree : ℝ) →
          P.IsSubconstruction H) := by rfl

@[simp, grind =] lemma isDegreeStable_iff {F : UniformHypergraph r W} {P : UniformPattern r k} :
    F.IsDegreeStable P ↔
      ∃ N₀ : ℕ, ∃ ζ > 0, ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
        ∀ H : UniformHypergraph r (Fin n), ¬ F.Embeds H →
          (singleTuranDensity F - ζ) * ((n - 1).choose (r - 1) : ℝ) ≤ (H.minDegree : ℝ) →
          P.IsSubconstruction H := Iff.rfl

/-- Degree stability immediately implies vertex-extendability. -/
theorem IsDegreeStable.isVertexExtendable {F : UniformHypergraph r W} {P : UniformPattern r k}
    (h : F.IsDegreeStable P) : F.IsVertexExtendable P := by
  rcases h with ⟨N₀, ζ, hζ, hdeg⟩
  exact ⟨N₀, ζ, hζ, fun n _ hn H hfree hmin _ _ ↦ hdeg n hn H hfree hmin⟩

end TuranPairsAndStability

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private lemma profile_pair {k : ℕ} {V : Type*} [DecidableEq V] (c : V → Fin k) {u v : V}
    (huv : u ≠ v) : UniformPattern.profile c ({u, v} : Finset V) = c u ::ₘ {c v} := by
  rw [UniformPattern.profile_insert (by simpa using huv),
    show ({v} : Finset V) = insert v ∅ from rfl,
    UniformPattern.profile_insert (notMem_empty v), UniformPattern.profile_empty]; rfl

/-- Nontrivial separation witnesses on `Fin 3` for `IsConstruction` and `IsSubconstruction`. -/
theorem exists_nontrivial_construction_subconstruction_witnesses :
    (UniformPattern.completePattern 2 2).IsConstruction
        ((UniformPattern.completePattern 2 2).blowup (![0, 1, 1] : Fin 3 → Fin 2)) ∧
      (UniformPattern.completePattern 2 2).IsSubconstruction singleEdgeFin3 ∧
      ¬ (UniformPattern.completePattern 2 2).IsConstruction singleEdgeFin3 ∧
      ¬ (UniformPattern.completePattern 2 2).IsSubconstruction (complete 2 (Fin 3)) := by
  refine ⟨⟨![0, 1, 1], rfl⟩, ⟨![0, 1, 1], fun e he ↦ ?_⟩, ?_, ?_⟩
  · rw [edges_singleEdgeFin3, mem_singleton] at he; subst he
    rw [UniformPattern.mem_edges_blowup_iff, UniformPattern.mem_edges_completePattern_iff]; decide
  · rintro ⟨c, hEq⟩
    have h01 : ({0, 1} : Finset (Fin 3)) ∈
        ((UniformPattern.completePattern 2 2).blowup c).edges := by
      rw [← hEq, edges_singleEdgeFin3]; exact mem_singleton_self _
    have hc01 : c 0 ≠ c 1 := by
      rw [UniformPattern.mem_edges_blowup_iff, UniformPattern.mem_edges_completePattern_iff] at h01
      intro hsame
      have hnd := h01.2
      rw [profile_pair c (by decide : (0 : Fin 3) ≠ 1), hsame] at hnd
      exact (Multiset.nodup_cons.mp hnd).1 (Multiset.mem_singleton_self _)
    have h2 : c 2 = c 0 ∨ c 2 = c 1 := by
      have hne : (c 0).val ≠ (c 1).val := fun h ↦ hc01 (Fin.ext h)
      have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2' := (c 2).isLt
      rcases (by omega : (c 2).val = (c 0).val ∨ (c 2).val = (c 1).val) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases h2 with h20 | h21
    · have hmem : ({1, 2} : Finset (Fin 3)) ∈
          ((UniformPattern.completePattern 2 2).blowup c).edges := by
        rw [UniformPattern.mem_edges_blowup_iff, UniformPattern.mem_edges_completePattern_iff]
        refine ⟨by simp, ?_⟩
        rw [profile_pair c (by decide : (1 : Fin 3) ≠ 2), h20]
        exact Multiset.nodup_cons.mpr ⟨fun h ↦ hc01 (Multiset.mem_singleton.mp h).symm,
          Multiset.nodup_singleton _⟩
      rw [← hEq, edges_singleEdgeFin3, mem_singleton] at hmem
      exact (by decide : ({1, 2} : Finset (Fin 3)) ≠ {0, 1}) hmem
    · have hmem : ({0, 2} : Finset (Fin 3)) ∈
          ((UniformPattern.completePattern 2 2).blowup c).edges := by
        rw [UniformPattern.mem_edges_blowup_iff, UniformPattern.mem_edges_completePattern_iff]
        refine ⟨by simp, ?_⟩
        rw [profile_pair c (by decide : (0 : Fin 3) ≠ 2), h21]
        exact Multiset.nodup_cons.mpr ⟨fun h ↦ hc01 (Multiset.mem_singleton.mp h),
          Multiset.nodup_singleton _⟩
      rw [← hEq, edges_singleEdgeFin3, mem_singleton] at hmem
      exact (by decide : ({0, 2} : Finset (Fin 3)) ≠ {0, 1}) hmem
  · rintro ⟨c, hc⟩
    have hex : ∃ x y : Fin 3, x ≠ y ∧ c x = c y := by
      by_contra h; push Not at h
      have hcard : Fintype.card (Fin 3) ≤ Fintype.card (Fin 2) :=
        Fintype.card_le_of_injective c fun x y hxy ↦ by_contra fun hne ↦ h x y hne hxy
      simp at hcard
    rcases hex with ⟨x, y, hxy, hceq⟩
    have hmem : ({x, y} : Finset (Fin 3)) ∈ ((UniformPattern.completePattern 2 2).blowup c).edges :=
      hc (mem_edges_complete.mpr (card_pair hxy))
    rw [UniformPattern.mem_edges_blowup_iff, UniformPattern.mem_edges_completePattern_iff] at hmem
    have hnd := hmem.2
    rw [profile_pair c hxy, hceq] at hnd
    exact (Multiset.nodup_cons.mp hnd).1 (Multiset.mem_singleton_self _)

end Witnesses

end UniformHypergraph

end TauCeti
