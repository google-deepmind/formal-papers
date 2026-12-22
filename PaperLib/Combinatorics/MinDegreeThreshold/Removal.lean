module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Minimum-Degree Removal Lemma Thresholds

This module develops the general theory of critical edges, extended odd girth, edge-disjoint copy
packing, supersaturation removal functions $\delta(\varepsilon, H; \gamma)$, and minimum-degree
linear-removal, polynomial-removal, and popular-edge thresholds on canonical `SimpleGraph` carriers.

## Main declarations

* `SimpleGraph.IsCriticalEdge`: an edge of `G` whose deletion strictly lowers the chromatic number.
* `SimpleGraph.oddEGirth`: the extended odd girth of `G` in `ℕ∞` (`⊤` when `G` has no odd cycle).
* `SimpleGraph.copyEdgeSet`, `SimpleGraph.HasEdgeDisjointCopies`: edge set of a `SimpleGraph.Copy`
  and existence of `k` pairwise edge-disjoint copies of `H` in `G`.
* `SimpleGraph.IsRemovalDelta`, `SimpleGraph.removalDelta`: supersaturation parameter
  $\delta(\varepsilon, H; \gamma) \in [0, 1]$, attaining its maximum via
  `SimpleGraph.isGreatest_isRemovalDelta`.
* `SimpleGraph.IsLinRemovalAdmissible`, `SimpleGraph.linRemovalThreshold`: linear removal threshold
  $\delta_{\mathrm{lin\text{-}rem}}(H)$.
* `SimpleGraph.IsPolyRemovalAdmissible`, `SimpleGraph.polyRemovalThreshold`: polynomial removal
  threshold $\delta_{\mathrm{poly\text{-}rem}}(H)$.
* `SimpleGraph.copyCountContainingEdge`, `SimpleGraph.IsPopularEdgeAdmissible`,
  `SimpleGraph.popularEdgeThreshold`: popular-edge threshold
  $\delta_{\mathrm{pop\text{-}edge}}(H)$.
* `SimpleGraph.polyRemovalThreshold_le_linRemovalThreshold`,
  `SimpleGraph.linRemovalThreshold_le_popularEdgeThreshold`: universal comparison inequalities
  $\delta_{\mathrm{poly\text{-}rem}}(H) \le \delta_{\mathrm{lin\text{-}rem}}(H) \le
  \delta_{\mathrm{pop\text{-}edge}}(H)$.

## References

* Lior Gishboliner, Asaf Shapira, Yuval Wigderson, *An efficient asymmetric removal lemma and
  its limitations*, arXiv:2301.07693 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Critical Edges -/

section CriticalEdge

variable {V : Type*} {G : SimpleGraph V} {e : Sym2 V}

/-- An edge `e` of `G` is a *critical edge* if `e ∈ G.edgeSet` and deleting `e` strictly decreases
the chromatic number of `G`. -/
def IsCriticalEdge (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber

lemma isCriticalEdge_def (G : SimpleGraph V) (e : Sym2 V) :
    G.IsCriticalEdge e =
      (e ∈ G.edgeSet ∧ (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber) :=
  rfl

@[simp, grind =]
lemma isCriticalEdge_iff :
    G.IsCriticalEdge e ↔
      e ∈ G.edgeSet ∧ (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber :=
  Iff.rfl

/-- A critical edge belongs to the edge set of `G`. -/
lemma IsCriticalEdge.mem_edgeSet (h : G.IsCriticalEdge e) : e ∈ G.edgeSet :=
  h.1

/-- Deleting a critical edge strictly decreases the chromatic number. -/
lemma IsCriticalEdge.chromaticNumber_deleteEdges_lt (h : G.IsCriticalEdge e) :
    (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber :=
  h.2

private lemma colorable_succ_of_colorable_deleteEdges_singleton {k : ℕ}
    (e : Sym2 V) (hc : (G.deleteEdges {e}).Colorable k) :
    G.Colorable (k + 1) := by
  classical
  obtain ⟨C⟩ := hc
  induction e using Sym2.ind with | _ a b
  refine ⟨Coloring.mk (fun v ↦ if v = a then Fin.last k else (C v).castSucc) ?_⟩
  intro u w hadj
  by_cases hua : u = a
  · subst hua
    have hwu : w ≠ u := (G.ne_of_adj hadj).symm
    simp only [↓reduceIte, hwu, ne_eq]
    exact (Fin.castSucc_lt_last (C w)).ne'
  · by_cases hwa : w = a
    · subst hwa
      simp only [hua, ↓reduceIte, ne_eq]
      exact (Fin.castSucc_lt_last (C u)).ne
    · simp only [hua, hwa, ↓reduceIte, ne_eq, Fin.castSucc_inj]
      have hne_edge : s(u, w) ≠ s(a, b) := by
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> [exact hua rfl; exact hwa rfl]
      exact C.valid (deleteEdges_adj.mpr ⟨hadj, Set.mem_singleton_iff.not.mpr hne_edge⟩)

/-- Deleting a single edge reduces the chromatic number by at most `1`. -/
theorem chromaticNumber_le_deleteEdges_singleton_add_one (G : SimpleGraph V) (e : Sym2 V) :
    G.chromaticNumber ≤ (G.deleteEdges {e}).chromaticNumber + 1 := by
  rcases eq_or_ne (G.deleteEdges {e}).chromaticNumber ⊤ with htop | hne
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hk]
    have hc : (G.deleteEdges {e}).Colorable k :=
      chromaticNumber_le_iff_colorable.mp (hk.symm ▸ le_rfl)
    exact_mod_cast (colorable_succ_of_colorable_deleteEdges_singleton e hc).chromaticNumber_le

/-- If `G` has finite chromatic number `r` and `e` is a critical edge of `G`, then deleting `e`
yields chromatic number exactly `r - 1`. -/
theorem IsCriticalEdge.chromaticNumber_deleteEdges_eq_sub_one {r : ℕ}
    (h : G.IsCriticalEdge e) (hr : G.chromaticNumber = (r : ℕ∞)) :
    (G.deleteEdges {e}).chromaticNumber = ((r - 1 : ℕ) : ℕ∞) := by
  have hlt : (G.deleteEdges {e}).chromaticNumber < (r : ℕ∞) := hr ▸ h.2
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
  rw [← hk] at hlt ⊢
  have hk_lt : k < r := Nat.cast_lt.mp hlt
  have hle := chromaticNumber_le_deleteEdges_singleton_add_one G e
  rw [hr, ← hk] at hle
  have hr_le : r ≤ k + 1 := by exact_mod_cast hle
  congr 1
  omega

/-- Every edge of `K_3` (`⊤ : SimpleGraph (Fin 3)`) is a critical edge. -/
theorem isCriticalEdge_top_fin_three {e : Sym2 (Fin 3)}
    (he : e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    (⊤ : SimpleGraph (Fin 3)).IsCriticalEdge e := by
  refine ⟨he, ?_⟩
  rw [chromaticNumber_top, Fintype.card_fin]
  have hne_top : (⊤ : SimpleGraph (Fin 3)).deleteEdges {e} ≠ ⊤ := fun htop ↦ by
    have hmem : e ∈ ((⊤ : SimpleGraph (Fin 3)).deleteEdges {e}).edgeSet := htop.symm ▸ he
    exact (edgeSet_deleteEdges {e} ▸ hmem).2 (Set.mem_singleton e)
  have hle : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {e}).chromaticNumber ≤ 3 := by
    simpa using chromaticNumber_le_card (G := (⊤ : SimpleGraph (Fin 3)).deleteEdges {e})
  exact lt_of_le_of_ne hle fun heq ↦ hne_top <|
    (chromaticNumber_eq_card_iff (G := (⊤ : SimpleGraph (Fin 3)).deleteEdges {e})).mp
      (by simpa using heq)

/-- The complete graph `K_3` (`⊤ : SimpleGraph (Fin 3)`) possesses a critical edge. -/
theorem exists_isCriticalEdge_top_fin_three :
    ∃ e, (⊤ : SimpleGraph (Fin 3)).IsCriticalEdge e :=
  ⟨s(0, 1), isCriticalEdge_top_fin_three (by simp)⟩

/-- The disjoint union `K_3 ⊕g K_3` on `Fin 3 ⊕ Fin 3` has chromatic number `3` and no critical
edge. -/
theorem not_exists_isCriticalEdge_top_sum_top :
    ¬ ∃ e, ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsCriticalEdge e := by
  rintro ⟨e, he_mem, hlt⟩
  let G₀ : SimpleGraph (Fin 3 ⊕ Fin 3) := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))
  change (G₀.deleteEdges {e}).chromaticNumber < G₀.chromaticNumber at hlt
  rw [show G₀.chromaticNumber = 3 by simp [G₀]] at hlt
  induction e using Sym2.ind with | _ x y
  rcases x with a | a <;> rcases y with b | b
  · have emb : (⊤ : SimpleGraph (Fin 3)) →g G₀.deleteEdges {s(Sum.inl a, Sum.inl b)} :=
      ⟨Sum.inr, fun huv ↦ deleteEdges_adj.mpr ⟨by simpa [G₀] using huv, by simp⟩⟩
    exact not_lt_of_ge (by simpa using chromaticNumber_mono_of_hom emb) hlt
  · simp at he_mem
  · simp at he_mem
  · have emb : (⊤ : SimpleGraph (Fin 3)) →g G₀.deleteEdges {s(Sum.inr a, Sum.inr b)} :=
      ⟨Sum.inl, fun huv ↦ deleteEdges_adj.mpr ⟨by simpa [G₀] using huv, by simp⟩⟩
    exact not_lt_of_ge (by simpa using chromaticNumber_mono_of_hom emb) hlt

end CriticalEdge

/-! ### Odd Extended Girth -/

section OddEGirth

variable {V W : Type*} {G G' : SimpleGraph V} {H : SimpleGraph W}

/-- The extended odd girth of a simple graph `G` is the minimum length of an odd cycle in `G`, or
`⊤` if `G` contains no odd cycle. -/
noncomputable def oddEGirth (G : SimpleGraph V) : ℕ∞ :=
  ⨅ a : V, ⨅ w : G.Walk a a, ⨅ _ : w.IsCycle, ⨅ _ : Odd w.length, (w.length : ℕ∞)

lemma oddEGirth_def (G : SimpleGraph V) :
    G.oddEGirth =
      ⨅ a : V, ⨅ w : G.Walk a a, ⨅ _ : w.IsCycle, ⨅ _ : Odd w.length, (w.length : ℕ∞) :=
  rfl

@[simp]
lemma le_oddEGirth {n : ℕ∞} :
    n ≤ G.oddEGirth ↔
      ∀ (a : V) (w : G.Walk a a), w.IsCycle → Odd w.length → n ≤ (w.length : ℕ∞) := by
  simp [oddEGirth]

/-- Every odd cycle in `G` has length at least `G.oddEGirth`. -/
lemma Walk.IsCycle.oddEGirth_le_length {a : V} {w : G.Walk a a}
    (hw : w.IsCycle) (hodd : Odd w.length) :
    G.oddEGirth ≤ (w.length : ℕ∞) :=
  le_oddEGirth.mp le_rfl a w hw hodd

/-- The extended odd girth of any simple graph is at least `3`. -/
theorem three_le_oddEGirth : (3 : ℕ∞) ≤ G.oddEGirth :=
  le_oddEGirth.mpr fun _ _ hw _ ↦ Nat.cast_le.mpr hw.three_le_length

/-- The extended girth of `G` is at most its extended odd girth. -/
theorem egirth_le_oddEGirth : G.egirth ≤ G.oddEGirth :=
  le_oddEGirth.mpr fun _ _ hw _ ↦ hw.egirth_le_length

/-- Extended odd girth is antitone with respect to subgraph inclusion on the same vertex set. -/
theorem oddEGirth_anti : Antitone (oddEGirth : SimpleGraph V → ℕ∞) :=
  fun _ _ hle ↦ le_oddEGirth.mpr fun _ w hw hodd ↦ by
    simpa using (hw.mapLe hle).oddEGirth_le_length (by simpa using hodd)

/-- If `H` is contained in `G`, then `G.oddEGirth ≤ H.oddEGirth`. -/
@[gcongr only]
theorem IsContained.oddEGirth_le (h : H ⊑ G) : G.oddEGirth ≤ H.oddEGirth := by
  obtain ⟨f⟩ := h
  refine le_oddEGirth.mpr fun a w hw hodd ↦ ?_
  have hw' : (w.map f.toHom).IsCycle := hw.map f.injective
  have hodd' : Odd (w.map f.toHom).length := by simpa using hodd
  simpa using hw'.oddEGirth_le_length hodd'

/-- Isomorphic simple graphs have equal extended odd girth. -/
@[gcongr only]
theorem Iso.oddEGirth_eq (f : H ≃g G) : H.oddEGirth = G.oddEGirth :=
  le_antisymm f.isContained'.oddEGirth_le f.isContained.oddEGirth_le

@[simp]
theorem oddEGirth_bot : (⊥ : SimpleGraph V).oddEGirth = ⊤ :=
  eq_top_iff.mpr <| (egirth_bot (α := V)) ▸ egirth_le_oddEGirth

/-- The complete graph `K_3` (`⊤ : SimpleGraph (Fin 3)`) has extended odd girth `3`. -/
@[simp]
theorem oddEGirth_top_fin_three : (⊤ : SimpleGraph (Fin 3)).oddEGirth = 3 := by
  refine le_antisymm ?_ three_le_oddEGirth
  rw [← cycleGraph_three_eq_top]
  have hcyc : (cycleGraph.cycle 0).IsCycle := cycleGraph.isCycle_cycle
  have hodd : Odd (cycleGraph.cycle 0).length := ⟨1, by simp⟩
  simpa using hcyc.oddEGirth_le_length hodd

/-- The `5`-cycle `cycleGraph 5` has extended odd girth `5`. -/
@[simp]
theorem oddEGirth_cycleGraph_five : (cycleGraph 5).oddEGirth = 5 := by
  refine le_antisymm ?_ ?_
  · have hcyc : (cycleGraph.cycle 2).IsCycle := cycleGraph.isCycle_cycle
    have hodd : Odd (cycleGraph.cycle 2).length := ⟨2, by simp⟩
    simpa using hcyc.oddEGirth_le_length hodd
  · refine le_oddEGirth.mpr fun a w hw ⟨m, hm⟩ ↦ ?_
    have h3 : 3 ≤ w.length := hw.three_le_length
    have hle5 : w.length ≤ 5 := by
      have hsup := hw.support_nodup.length_le_card
      rw [List.length_tail, Walk.length_support, Fintype.card_fin] at hsup
      omega
    have hne3 : w.length ≠ 3 := by
      intro hlen3
      have hc3 : cycleGraph 3 ⊑ cycleGraph 5 :=
        (cycleGraph_isContained_iff (by decide)).mpr ⟨a, w, hw, hlen3⟩
      rw [cycleGraph_three_eq_top] at hc3
      obtain ⟨φ⟩ := hc3
      have h01 : (cycleGraph 5).Adj (φ 0) (φ 1) := φ.toHom.map_adj (by decide)
      have h12 : (cycleGraph 5).Adj (φ 1) (φ 2) := φ.toHom.map_adj (by decide)
      have h02 : (cycleGraph 5).Adj (φ 0) (φ 2) := φ.toHom.map_adj (by decide)
      revert h01 h12 h02
      generalize φ 0 = x, φ 1 = y, φ 2 = z
      fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
    have h5 : 5 ≤ w.length := by omega
    exact_mod_cast h5

/-- A simple graph has extended odd girth at least `5` if and only if it is triangle-free,
expressed as `(⊤ : SimpleGraph (Fin 3)).Free G`. -/
theorem five_le_oddEGirth_iff_cliqueFree_three :
    5 ≤ G.oddEGirth ↔ (⊤ : SimpleGraph (Fin 3)).Free G := by
  constructor
  · intro h5 hcont
    have hle : G.oddEGirth ≤ (⊤ : SimpleGraph (Fin 3)).oddEGirth := hcont.oddEGirth_le
    rw [oddEGirth_top_fin_three] at hle
    have hbad : (5 : ℕ∞) ≤ 3 := h5.trans hle
    norm_num at hbad
  · intro hfree
    refine le_oddEGirth.mpr fun a w hw ⟨m, hm⟩ ↦ ?_
    have h3 : 3 ≤ w.length := hw.three_le_length
    have hne3 : w.length ≠ 3 := by
      intro hlen3
      apply hfree
      rw [← cycleGraph_three_eq_top]
      exact (cycleGraph_isContained_iff (by decide)).mpr ⟨a, w, hw, hlen3⟩
    have h5 : 5 ≤ w.length := by omega
    exact_mod_cast h5

end OddEGirth

/-! ### Edge-Disjoint Copy Packing and Supersaturation -/

section RemovalDelta

/-- The set of edges in the host graph `G` belonging to a copy `φ : H.Copy G`. -/
def copyEdgeSet {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} (φ : H.Copy G) :
    Set (Sym2 V) :=
  Sym2.map φ '' H.edgeSet

lemma copyEdgeSet_def {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} (φ : H.Copy G) :
    copyEdgeSet φ = Sym2.map φ '' H.edgeSet :=
  rfl

@[simp, grind =]
lemma mem_copyEdgeSet {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {φ : H.Copy G} {e : Sym2 V} :
    e ∈ copyEdgeSet φ ↔ ∃ e' ∈ H.edgeSet, Sym2.map φ e' = e :=
  Iff.rfl

/-- Every edge of `copyEdgeSet φ` is an edge of the host graph `G`. -/
theorem copyEdgeSet_subset_edgeSet {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (φ : H.Copy G) :
    copyEdgeSet φ ⊆ G.edgeSet :=
  φ.toHom.image_edgeSet_subset

@[simp]
theorem copyEdgeSet_nonempty_iff {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (φ : H.Copy G) :
    (copyEdgeSet φ).Nonempty ↔ H.edgeSet.Nonempty :=
  Set.image_nonempty

/-- The edge set of `φ.toSubgraph` equals `copyEdgeSet φ`. -/
theorem edgeSet_toSubgraph_eq_copyEdgeSet {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (φ : H.Copy G) :
    φ.toSubgraph.edgeSet = copyEdgeSet φ := by
  simp [Copy.toSubgraph, copyEdgeSet]

/-- A simple graph `G` contains `k` pairwise edge-disjoint copies of `H`. -/
def HasEdgeDisjointCopies {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : Fin k → H.Copy G, Pairwise fun i j ↦ Disjoint (copyEdgeSet (f i)) (copyEdgeSet (f j))

lemma hasEdgeDisjointCopies_def {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (k : ℕ) :
    H.HasEdgeDisjointCopies G k =
      ∃ f : Fin k → H.Copy G,
        Pairwise fun i j ↦ Disjoint (copyEdgeSet (f i)) (copyEdgeSet (f j)) :=
  rfl

@[simp, grind =]
lemma hasEdgeDisjointCopies_iff {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ} :
    H.HasEdgeDisjointCopies G k ↔
      ∃ f : Fin k → H.Copy G,
        Pairwise fun i j ↦ Disjoint (copyEdgeSet (f i)) (copyEdgeSet (f j)) :=
  Iff.rfl

/-- Every simple graph contains `0` pairwise edge-disjoint copies of `H`. -/
theorem hasEdgeDisjointCopies_zero {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    H.HasEdgeDisjointCopies G 0 :=
  ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩

/-- Edge-disjoint copy packing is downward closed in the number of copies `k`. -/
theorem hasEdgeDisjointCopies_mono {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {k l : ℕ} (hkl : k ≤ l) (h : H.HasEdgeDisjointCopies G l) :
    H.HasEdgeDisjointCopies G k := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i ↦ f (Fin.castLE hkl i), fun i j hij ↦ hf ?_⟩
  exact fun heq ↦ hij (Fin.castLE_injective hkl heq)

/-- If `G` contains `k` pairwise edge-disjoint copies of `H`, then `k * H.edgeFinset.card ≤
G.edgeFinset.card`. -/
theorem HasEdgeDisjointCopies.mul_card_edgeFinset_le {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    {k : ℕ} (h : H.HasEdgeDisjointCopies G k) :
    k * H.edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  obtain ⟨f, hf⟩ := h
  let E : Fin k → Finset (Sym2 V) := fun i ↦ H.edgeFinset.image (Sym2.map (f i))
  have hE_coe : ∀ i, (E i : Set (Sym2 V)) = copyEdgeSet (f i) := by
    intro i
    simp [E, copyEdgeSet]
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint E := by
    intro i _ j _ hij
    change Disjoint (E i) (E j)
    rw [← Finset.disjoint_coe, hE_coe, hE_coe]
    exact hf hij
  have hsub : Finset.biUnion Finset.univ E ⊆ G.edgeFinset := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨i, _, hei⟩ := he
    have he_set : e ∈ copyEdgeSet (f i) := by rwa [← hE_coe]
    exact mem_edgeFinset.mpr (copyEdgeSet_subset_edgeSet (f i) he_set)
  have hcard_i : ∀ i, (E i).card = H.edgeFinset.card := fun i ↦
    Finset.card_image_of_injective _ (Sym2.map.injective (f i).injective)
  calc
    k * H.edgeFinset.card = ∑ i : Fin k, (E i).card := by simp [hcard_i]
    _ = (Finset.biUnion Finset.univ E).card := (Finset.card_biUnion hdisj).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hsub

/-- If `H` has at least one edge and `G` contains `k` pairwise edge-disjoint copies of `H`, then `G`
contains at least `k` unlabelled copies of `H`. -/
theorem HasEdgeDisjointCopies.le_copyCount {W V : Type*} [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (hH : H.edgeSet.Nonempty)
    {k : ℕ} (h : H.HasEdgeDisjointCopies G k) :
    k ≤ G.copyCount H := by
  classical
  obtain ⟨f, hf⟩ := h
  let g : Fin k → {G' : G.Subgraph // Nonempty (H ≃g G'.coe)} :=
    fun i ↦ ⟨(f i).toSubgraph, ⟨(f i).isoToSubgraph⟩⟩
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hsub_eq : (f i).toSubgraph = (f j).toSubgraph := congrArg Subtype.val hij
    have hedge_eq : copyEdgeSet (f i) = copyEdgeSet (f j) := by
      rw [← edgeSet_toSubgraph_eq_copyEdgeSet, ← edgeSet_toSubgraph_eq_copyEdgeSet, hsub_eq]
    obtain ⟨e, he⟩ := (copyEdgeSet_nonempty_iff (f i)).mpr hH
    exact Set.disjoint_left.mp (hf hne) he (hedge_eq ▸ he)
  have hcard : k ≤ Fintype.card {G' : G.Subgraph // Nonempty (H ≃g G'.coe)} := by
    simpa using Fintype.card_le_of_injective g hg_inj
  refine hcard.trans_eq ?_
  rw [copyCount, Fintype.card_subtype]

/-- Supersaturation removal predicate: `δ ∈ [0, 1]` is valid for `(ε, H; γ)` if every `n`-vertex
simple graph `G` on `Fin n` with `minDegree ≥ γ n` and at least `ε n^2` pairwise edge-disjoint
copies of `H` contains at least `δ n^{|W|}` unlabelled copies of `H`. -/
def IsRemovalDelta {W : Type*} [Fintype W] (H : SimpleGraph W) (ε γ δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      γ * (n : ℝ) ≤ (G.minDegree : ℝ) →
      (∃ k : ℕ, ε * (n : ℝ) ^ 2 ≤ (k : ℝ) ∧ H.HasEdgeDisjointCopies G k) →
      δ * (n : ℝ) ^ Fintype.card W ≤ (G.copyCount H : ℝ)

lemma isRemovalDelta_def {W : Type*} [Fintype W] (H : SimpleGraph W) (ε γ δ : ℝ) :
    H.IsRemovalDelta ε γ δ =
      (0 ≤ δ ∧ δ ≤ 1 ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          γ * (n : ℝ) ≤ (G.minDegree : ℝ) →
          (∃ k : ℕ, ε * (n : ℝ) ^ 2 ≤ (k : ℝ) ∧ H.HasEdgeDisjointCopies G k) →
          δ * (n : ℝ) ^ Fintype.card W ≤ (G.copyCount H : ℝ)) :=
  rfl

@[simp, grind =]
lemma isRemovalDelta_iff {W : Type*} [Fintype W] {H : SimpleGraph W} {ε γ δ : ℝ} :
    H.IsRemovalDelta ε γ δ ↔
      0 ≤ δ ∧ δ ≤ 1 ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          γ * (n : ℝ) ≤ (G.minDegree : ℝ) →
          (∃ k : ℕ, ε * (n : ℝ) ^ 2 ≤ (k : ℝ) ∧ H.HasEdgeDisjointCopies G k) →
          δ * (n : ℝ) ^ Fintype.card W ≤ (G.copyCount H : ℝ) :=
  Iff.rfl

/-- `0` is always a valid removal supersaturation parameter. -/
theorem isRemovalDelta_zero {W : Type*} [Fintype W] (H : SimpleGraph W) (ε γ : ℝ) :
    H.IsRemovalDelta ε γ 0 := by
  refine ⟨le_rfl, zero_le_one, fun n G _ _ _ ↦ ?_⟩
  rw [zero_mul]
  exact Nat.cast_nonneg _

/-- The set of valid removal supersaturation parameters is bounded above by `1`. -/
theorem bddAbove_isRemovalDelta {W : Type*} [Fintype W] (H : SimpleGraph W) (ε γ : ℝ) :
    BddAbove {δ : ℝ | H.IsRemovalDelta ε γ δ} :=
  ⟨1, fun _ h ↦ h.2.1⟩

/-- The Fox–Wigderson supersaturation parameter $\delta(\varepsilon, H; \gamma)$, defined as the
supremum (in fact maximum; see `isGreatest_isRemovalDelta`) of all `δ ∈ [0, 1]` satisfying
`H.IsRemovalDelta ε γ δ`. -/
noncomputable def removalDelta {W : Type*} [Fintype W] (H : SimpleGraph W) (ε γ : ℝ) : ℝ :=
  sSup {δ : ℝ | H.IsRemovalDelta ε γ δ}

lemma removalDelta_def {W : Type*} [Fintype W] (H : SimpleGraph W) (ε γ : ℝ) :
    H.removalDelta ε γ = sSup {δ : ℝ | H.IsRemovalDelta ε γ δ} :=
  rfl

/-- The set `{δ : ℝ | H.IsRemovalDelta ε γ δ}` attains its maximum at `H.removalDelta ε γ`. -/
theorem isGreatest_isRemovalDelta {W : Type*} [Fintype W] (H : SimpleGraph W) (ε γ : ℝ) :
    IsGreatest {δ : ℝ | H.IsRemovalDelta ε γ δ} (H.removalDelta ε γ) := by
  have hne : {δ : ℝ | H.IsRemovalDelta ε γ δ}.Nonempty := ⟨0, H.isRemovalDelta_zero ε γ⟩
  have hbdd : BddAbove {δ : ℝ | H.IsRemovalDelta ε γ δ} := H.bddAbove_isRemovalDelta ε γ
  refine ⟨?_, fun δ hδ ↦ le_csSup hbdd hδ⟩
  refine ⟨le_csSup hbdd (H.isRemovalDelta_zero ε γ), csSup_le hne fun δ hδ ↦ hδ.2.1, ?_⟩
  intro n G _ hdeg hpack
  have hpow : 0 ≤ (n : ℝ) ^ Fintype.card W := by positivity
  rcases eq_or_lt_of_le hpow with hpow0 | hpow_pos
  · rw [← hpow0, mul_zero]
    exact Nat.cast_nonneg _
  · rw [← le_div_iff₀ hpow_pos]
    refine csSup_le hne fun δ hδ ↦ ?_
    rw [le_div_iff₀ hpow_pos]
    exact hδ.2.2 n G hdeg hpack

/-- `H.removalDelta ε γ` satisfies `H.IsRemovalDelta ε γ`. -/
theorem isRemovalDelta_removalDelta {W : Type*} [Fintype W] (H : SimpleGraph W) (ε γ : ℝ) :
    H.IsRemovalDelta ε γ (H.removalDelta ε γ) :=
  (H.isGreatest_isRemovalDelta ε γ).1

/-- Any valid supersaturation parameter `δ` satisfies `δ ≤ H.removalDelta ε γ`. -/
theorem IsRemovalDelta.le_removalDelta {W : Type*} [Fintype W] {H : SimpleGraph W}
    {ε γ δ : ℝ} (hδ : H.IsRemovalDelta ε γ δ) :
    δ ≤ H.removalDelta ε γ :=
  (H.isGreatest_isRemovalDelta ε γ).2 hδ

/-- `0 ≤ H.removalDelta ε γ` for all `ε, γ`. -/
theorem zero_le_removalDelta {W : Type*} [Fintype W] (H : SimpleGraph W) (ε γ : ℝ) :
    0 ≤ H.removalDelta ε γ :=
  (H.isRemovalDelta_removalDelta ε γ).1

/-- `H.removalDelta ε γ ≤ 1` for all `ε, γ`. -/
theorem removalDelta_le_one {W : Type*} [Fintype W] (H : SimpleGraph W) (ε γ : ℝ) :
    H.removalDelta ε γ ≤ 1 :=
  (H.isRemovalDelta_removalDelta ε γ).2.1

/-- Increasing the minimum-degree proportion `γ` can only increase `H.removalDelta ε γ`. -/
theorem removalDelta_mono_gamma {W : Type*} [Fintype W] (H : SimpleGraph W) (ε : ℝ)
    {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    H.removalDelta ε γ₁ ≤ H.removalDelta ε γ₂ := by
  refine (H.isGreatest_isRemovalDelta ε γ₂).2 ?_
  have h₁ := H.isRemovalDelta_removalDelta ε γ₁
  refine ⟨h₁.1, h₁.2.1, fun n G _ hdeg hpack ↦ h₁.2.2 n G ?_ hpack⟩
  exact (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg n)).trans hdeg

/-- Increasing the packing density `ε` can only increase `H.removalDelta ε γ`. -/
theorem removalDelta_mono_eps {W : Type*} [Fintype W] (H : SimpleGraph W) (γ : ℝ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    H.removalDelta ε₁ γ ≤ H.removalDelta ε₂ γ := by
  refine (H.isGreatest_isRemovalDelta ε₂ γ).2 ?_
  have h₁ := H.isRemovalDelta_removalDelta ε₁ γ
  refine ⟨h₁.1, h₁.2.1, fun n G _ hdeg ⟨k, hk, hcopies⟩ ↦ h₁.2.2 n G hdeg ⟨k, ?_, hcopies⟩⟩
  exact (mul_le_mul_of_nonneg_right hε (sq_nonneg (n : ℝ))).trans hk

/-- When `1 ≤ γ` and `1 ≤ Fintype.card W`, no nonempty `n`-vertex simple graph can have minimum
degree at least `γ n`, while `n = 0` has `n^{|W|} = 0`, so `H.removalDelta ε γ = 1`. -/
theorem removalDelta_of_one_le_gamma {W : Type*} [Fintype W] (H : SimpleGraph W) (ε : ℝ)
    {γ : ℝ} (hγ : 1 ≤ γ) (hW : 1 ≤ Fintype.card W) :
    H.removalDelta ε γ = 1 := by
  refine le_antisymm (H.removalDelta_le_one ε γ) ((H.isGreatest_isRemovalDelta ε γ).2 ?_)
  refine ⟨zero_le_one, le_rfl, fun n G _ hdeg _ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hW0 : Fintype.card W ≠ 0 := by omega
    simp [zero_pow hW0]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hlt : G.minDegree < n := by simpa using G.minDegree_lt_card
    have hdeg_lt : (G.minDegree : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hlt
    have hn_le : (n : ℝ) ≤ γ * (n : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg n) hγ
    linarith

end RemovalDelta

/-! ### Linear Removal, Polynomial Removal, and Popular-Edge Thresholds -/

section RemovalThresholds

/-- No positive constant `μ > 0` can satisfy `μ * ε ≤ H.removalDelta ε γ` for all `ε > 0`,
justifying the restriction `ε ∈ (0, 1]` in `IsLinRemovalAdmissible`. -/
theorem not_forall_pos_mul_le_removalDelta {W : Type*} [Fintype W] (H : SimpleGraph W) (γ : ℝ) :
    ¬ ∃ μ : ℝ, 0 < μ ∧ ∀ ε : ℝ, 0 < ε → μ * ε ≤ H.removalDelta ε γ := by
  rintro ⟨μ, hμ, hbound⟩
  have hε_pos : 0 < 2 / μ := div_pos zero_lt_two hμ
  have hle : μ * (2 / μ) ≤ H.removalDelta (2 / μ) γ := hbound (2 / μ) hε_pos
  have hmul : μ * (2 / μ) = 2 := mul_div_cancel₀ 2 hμ.ne'
  have h1 : H.removalDelta (2 / μ) γ ≤ 1 := H.removalDelta_le_one (2 / μ) γ
  linarith

/-- No positive constant `μ > 0` can satisfy `μ * ε ^ (1 / μ) ≤ H.removalDelta ε γ` for all
`ε > 0`, justifying the restriction `ε ∈ (0, 1]` in `IsPolyRemovalAdmissible`. -/
theorem not_forall_pos_mul_rpow_le_removalDelta {W : Type*} [Fintype W]
    (H : SimpleGraph W) (γ : ℝ) :
    ¬ ∃ μ : ℝ, 0 < μ ∧ ∀ ε : ℝ, 0 < ε → μ * ε ^ (1 / μ) ≤ H.removalDelta ε γ := by
  rintro ⟨μ, hμ, hbound⟩
  let ε : ℝ := (2 / μ) ^ μ
  have hbase_pos : 0 < 2 / μ := div_pos zero_lt_two hμ
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hbase_pos μ
  have hle : μ * ε ^ (1 / μ) ≤ H.removalDelta ε γ := hbound ε hε_pos
  have hrpow : ε ^ (1 / μ) = 2 / μ := by
    dsimp [ε]
    rw [← Real.rpow_mul hbase_pos.le, mul_one_div_cancel hμ.ne', Real.rpow_one]
  have hmul : μ * ε ^ (1 / μ) = 2 := by
    rw [hrpow, mul_div_cancel₀ 2 hμ.ne']
  have h1 : H.removalDelta ε γ ≤ 1 := H.removalDelta_le_one ε γ
  linarith

/-- Minimum-degree proportion `γ ≥ 0` is *linear-removal admissible* for `H` if there exists
`μ > 0` such that `μ * ε ≤ H.removalDelta ε γ` for all `ε ∈ (0, 1]`. -/
def IsLinRemovalAdmissible {W : Type*} [Fintype W] (H : SimpleGraph W) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → μ * ε ≤ H.removalDelta ε γ

lemma isLinRemovalAdmissible_def {W : Type*} [Fintype W] (H : SimpleGraph W) (γ : ℝ) :
    H.IsLinRemovalAdmissible γ =
      (0 ≤ γ ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → μ * ε ≤ H.removalDelta ε γ) :=
  rfl

@[simp, grind =]
lemma isLinRemovalAdmissible_iff {W : Type*} [Fintype W] {H : SimpleGraph W} {γ : ℝ} :
    H.IsLinRemovalAdmissible γ ↔
      0 ≤ γ ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → μ * ε ≤ H.removalDelta ε γ :=
  Iff.rfl

/-- Upward closure of `IsLinRemovalAdmissible` in `γ`. -/
theorem IsLinRemovalAdmissible.mono {W : Type*} [Fintype W] {H : SimpleGraph W}
    {γ₁ γ₂ : ℝ} (h₁ : H.IsLinRemovalAdmissible γ₁) (hγ : γ₁ ≤ γ₂) :
    H.IsLinRemovalAdmissible γ₂ := by
  obtain ⟨hγ₁, μ, hμ, hbound⟩ := h₁
  exact ⟨hγ₁.trans hγ, μ, hμ, fun ε hε0 hε1 ↦
    (hbound ε hε0 hε1).trans (H.removalDelta_mono_gamma ε hγ)⟩

/-- For any nonempty vertex set `W`, `γ = 1` is linear-removal admissible for `H`. -/
theorem isLinRemovalAdmissible_one {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W) :
    H.IsLinRemovalAdmissible 1 := by
  refine ⟨zero_le_one, 1, zero_lt_one, fun ε _ hε1 ↦ ?_⟩
  rw [one_mul, H.removalDelta_of_one_le_gamma ε le_rfl Fintype.card_pos]
  exact hε1

/-- The set of linear-removal admissible proportions is bounded below by `0`. -/
theorem bddBelow_isLinRemovalAdmissible {W : Type*} [Fintype W] (H : SimpleGraph W) :
    BddBelow {γ : ℝ | H.IsLinRemovalAdmissible γ} :=
  ⟨0, fun _ h ↦ h.1⟩

/-- The *linear removal threshold* $\delta_{\mathrm{lin\text{-}rem}}(H)$ of `H`. -/
noncomputable def linRemovalThreshold {W : Type*} [Fintype W] (H : SimpleGraph W) : ℝ :=
  sInf {γ : ℝ | H.IsLinRemovalAdmissible γ}

lemma linRemovalThreshold_def {W : Type*} [Fintype W] (H : SimpleGraph W) :
    H.linRemovalThreshold = sInf {γ : ℝ | H.IsLinRemovalAdmissible γ} :=
  rfl

/-- `0 ≤ H.linRemovalThreshold` for any finite graph `H`. -/
theorem linRemovalThreshold_nonneg {W : Type*} [Fintype W] (H : SimpleGraph W) :
    0 ≤ H.linRemovalThreshold := by
  rw [linRemovalThreshold]
  rcases Set.eq_empty_or_nonempty {γ : ℝ | H.IsLinRemovalAdmissible γ} with hemp | hne
  · rw [hemp, Real.sInf_empty]
  · exact le_csInf hne fun _ h ↦ h.1

/-- `H.linRemovalThreshold ≤ 1` when `W` is nonempty. -/
theorem linRemovalThreshold_le_one {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W) :
    H.linRemovalThreshold ≤ 1 :=
  csInf_le H.bddBelow_isLinRemovalAdmissible H.isLinRemovalAdmissible_one

/-- Minimum-degree proportion `γ ≥ 0` is *polynomial-removal admissible* for `H` if there exists
`μ > 0` such that `μ * ε ^ (1 / μ) ≤ H.removalDelta ε γ` for all `ε ∈ (0, 1]`. -/
def IsPolyRemovalAdmissible {W : Type*} [Fintype W] (H : SimpleGraph W) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → μ * ε ^ (1 / μ) ≤ H.removalDelta ε γ

lemma isPolyRemovalAdmissible_def {W : Type*} [Fintype W] (H : SimpleGraph W) (γ : ℝ) :
    H.IsPolyRemovalAdmissible γ =
      (0 ≤ γ ∧
        ∃ μ : ℝ, 0 < μ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → μ * ε ^ (1 / μ) ≤ H.removalDelta ε γ) :=
  rfl

@[simp, grind =]
lemma isPolyRemovalAdmissible_iff {W : Type*} [Fintype W] {H : SimpleGraph W} {γ : ℝ} :
    H.IsPolyRemovalAdmissible γ ↔
      0 ≤ γ ∧
        ∃ μ : ℝ, 0 < μ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → μ * ε ^ (1 / μ) ≤ H.removalDelta ε γ :=
  Iff.rfl

/-- Upward closure of `IsPolyRemovalAdmissible` in `γ`. -/
theorem IsPolyRemovalAdmissible.mono {W : Type*} [Fintype W] {H : SimpleGraph W}
    {γ₁ γ₂ : ℝ} (h₁ : H.IsPolyRemovalAdmissible γ₁) (hγ : γ₁ ≤ γ₂) :
    H.IsPolyRemovalAdmissible γ₂ := by
  obtain ⟨hγ₁, μ, hμ, hbound⟩ := h₁
  exact ⟨hγ₁.trans hγ, μ, hμ, fun ε hε0 hε1 ↦
    (hbound ε hε0 hε1).trans (H.removalDelta_mono_gamma ε hγ)⟩

/-- Linear-removal admissibility implies polynomial-removal admissibility. -/
theorem IsLinRemovalAdmissible.isPolyRemovalAdmissible {W : Type*} [Fintype W]
    {H : SimpleGraph W} {γ : ℝ} (h : H.IsLinRemovalAdmissible γ) :
    H.IsPolyRemovalAdmissible γ := by
  obtain ⟨hγ, μ, hμ, hbound⟩ := h
  let μ' : ℝ := min μ 1
  have hμ'_pos : 0 < μ' := lt_min hμ zero_lt_one
  refine ⟨hγ, μ', hμ'_pos, fun ε hε0 hε1 ↦ ?_⟩
  have hrpow : ε ^ (1 / μ') ≤ ε := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (one_le_one_div hμ'_pos (min_le_right μ 1))
  exact (mul_le_mul (min_le_left μ 1) hrpow (Real.rpow_nonneg hε0.le _) hμ.le).trans
    (hbound ε hε0 hε1)

/-- For any nonempty vertex set `W`, `γ = 1` is polynomial-removal admissible for `H`. -/
theorem isPolyRemovalAdmissible_one {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W) :
    H.IsPolyRemovalAdmissible 1 :=
  H.isLinRemovalAdmissible_one.isPolyRemovalAdmissible

/-- The set of polynomial-removal admissible proportions is bounded below by `0`. -/
theorem bddBelow_isPolyRemovalAdmissible {W : Type*} [Fintype W] (H : SimpleGraph W) :
    BddBelow {γ : ℝ | H.IsPolyRemovalAdmissible γ} :=
  ⟨0, fun _ h ↦ h.1⟩

/-- The *polynomial removal threshold* $\delta_{\mathrm{poly\text{-}rem}}(H)$ of `H`. -/
noncomputable def polyRemovalThreshold {W : Type*} [Fintype W] (H : SimpleGraph W) : ℝ :=
  sInf {γ : ℝ | H.IsPolyRemovalAdmissible γ}

lemma polyRemovalThreshold_def {W : Type*} [Fintype W] (H : SimpleGraph W) :
    H.polyRemovalThreshold = sInf {γ : ℝ | H.IsPolyRemovalAdmissible γ} :=
  rfl

/-- `0 ≤ H.polyRemovalThreshold` for any finite graph `H`. -/
theorem polyRemovalThreshold_nonneg {W : Type*} [Fintype W] (H : SimpleGraph W) :
    0 ≤ H.polyRemovalThreshold := by
  rw [polyRemovalThreshold]
  rcases Set.eq_empty_or_nonempty {γ : ℝ | H.IsPolyRemovalAdmissible γ} with hemp | hne
  · rw [hemp, Real.sInf_empty]
  · exact le_csInf hne fun _ h ↦ h.1

/-- `H.polyRemovalThreshold ≤ 1` when `W` is nonempty. -/
theorem polyRemovalThreshold_le_one {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W) :
    H.polyRemovalThreshold ≤ 1 :=
  csInf_le H.bddBelow_isPolyRemovalAdmissible H.isPolyRemovalAdmissible_one

/-- Universal inequality $\delta_{\mathrm{poly\text{-}rem}}(H) \le
\delta_{\mathrm{lin\text{-}rem}}(H)$ for every finite graph `H` on a nonempty vertex set. -/
theorem polyRemovalThreshold_le_linRemovalThreshold {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) :
    H.polyRemovalThreshold ≤ H.linRemovalThreshold :=
  csInf_le_csInf H.bddBelow_isPolyRemovalAdmissible ⟨1, H.isLinRemovalAdmissible_one⟩
    fun _ h ↦ h.isPolyRemovalAdmissible

/-- Number of unlabelled copies of `H` in `G` (as subgraphs `S : G.Subgraph` isomorphic to `H`)
whose edge set contains `e`. Note `Nonempty (S.coe ≃g H)` is equivalent to `Nonempty (H ≃g S.coe)`
from `SimpleGraph.copyCount` via `Iso.symm`. -/
noncomputable def copyCountContainingEdge {W V : Type*}
    (H : SimpleGraph W) (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  Nat.card {S : G.Subgraph // Nonempty (S.coe ≃g H) ∧ e ∈ S.edgeSet}

lemma copyCountContainingEdge_def {W V : Type*}
    (H : SimpleGraph W) (G : SimpleGraph V) (e : Sym2 V) :
    copyCountContainingEdge H G e =
      Nat.card {S : G.Subgraph // Nonempty (S.coe ≃g H) ∧ e ∈ S.edgeSet} :=
  rfl

/-- Every subgraph copy containing `e` is a subgraph copy of `H` in `G`. -/
theorem copyCountContainingEdge_le_copyCount {W V : Type*} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (e : Sym2 V) :
    copyCountContainingEdge H G e ≤ G.copyCount H := by
  classical
  have hcard :
      copyCountContainingEdge H G e =
        @Fintype.card {S : G.Subgraph // Nonempty (S.coe ≃g H) ∧ e ∈ S.edgeSet} inferInstance :=
    Nat.card_eq_fintype_card
  rw [hcard, copyCount]
  let φ : {S : G.Subgraph // Nonempty (S.coe ≃g H) ∧ e ∈ S.edgeSet} →
      {S : G.Subgraph // Nonempty (H ≃g S.coe)} :=
    fun S ↦ ⟨S.val, ⟨S.property.1.some.symm⟩⟩
  refine Fintype.card_le_of_injective φ fun S₁ S₂ h ↦ ?_
  have hval : (φ S₁).val = (φ S₂).val := congrArg Subtype.val h
  exact Subtype.ext hval

private lemma copyCount_eq_natCard {W V : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H = Nat.card {S : G.Subgraph // Nonempty (H ≃g S.coe)} := by
  classical
  rw [copyCount, Nat.card_eq_fintype_card]

/-- Double-counting identity: summing `copyCountContainingEdge H G e` over all edges `e` of a
finite host graph `G` yields `H.edgeFinset.card * G.copyCount H`. -/
theorem sum_copyCountContainingEdge_eq {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, copyCountContainingEdge H G e = H.edgeFinset.card * G.copyCount H := by
  classical
  let copies : Type _ := {S : G.Subgraph // Nonempty (H ≃g S.coe)}
  have hterm : ∀ e ∈ G.edgeFinset,
      copyCountContainingEdge H G e =
        ∑ S : copies, if e ∈ S.val.edgeSet then 1 else 0 := by
    intro e _
    have hcard :
        copyCountContainingEdge H G e =
          @Fintype.card {S : G.Subgraph // Nonempty (S.coe ≃g H) ∧ e ∈ S.edgeSet} inferInstance :=
      Nat.card_eq_fintype_card
    rw [hcard, Finset.sum_boole, Nat.cast_id]
    let eqv : {S : G.Subgraph // Nonempty (S.coe ≃g H) ∧ e ∈ S.edgeSet} ≃
        {S : copies // S ∈ (Finset.univ : Finset copies).filter fun S ↦ e ∈ S.val.edgeSet} :=
      { toFun := fun S ↦
          ⟨⟨S.val, ⟨S.property.1.some.symm⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            S.property.2⟩⟩
        invFun := fun S ↦ ⟨S.val.val, ⟨S.val.property.some.symm⟩,
          (Finset.mem_filter.mp S.property).2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    exact (Fintype.card_congr eqv).trans (Fintype.card_coe _)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hcard_S : ∀ S : copies,
      (∑ e ∈ G.edgeFinset, if e ∈ S.val.edgeSet then 1 else 0) = H.edgeFinset.card := by
    intro S
    rw [Finset.sum_boole, Nat.cast_id]
    obtain ⟨f⟩ := S.property
    rw [f.card_edgeFinset_eq]
    symm
    refine Finset.card_bij (fun e' _ ↦ Sym2.map Subtype.val e') ?_ ?_ ?_
    · intro e' he'
      have heS : Sym2.map Subtype.val e' ∈ S.val.edgeSet := by
        rw [← Subgraph.image_coe_edgeSet_coe]
        exact ⟨e', mem_edgeFinset.mp he', rfl⟩
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (S.val.edgeSet_subset heS), heS⟩
    · exact fun _ _ _ _ heq ↦ Sym2.map.injective Subtype.val_injective heq
    · intro e he
      have heS : e ∈ S.val.edgeSet := (Finset.mem_filter.mp he).2
      rw [← Subgraph.image_coe_edgeSet_coe] at heS
      obtain ⟨e', he'_set, rfl⟩ := heS
      exact ⟨e', mem_edgeFinset.mpr he'_set, rfl⟩
  simp only [hcard_S, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [mul_comm, copyCount_eq_natCard, Nat.card_eq_fintype_card]

/-- Minimum-degree proportion `γ ≥ 0` is *popular-edge admissible* for `H` if there exists
`β > 0` such that in every `n`-vertex simple graph `G` on `Fin n` with `minDegree ≥ γ n`, every
copy `φ : H.Copy G` contains an edge lying in at least `β n^{|W| - 2}` unlabelled copies of `H`. -/
def IsPopularEdgeAdmissible {W : Type*} [Fintype W] (H : SimpleGraph W) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ ∃ β : ℝ, 0 < β ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      γ * (n : ℝ) ≤ (G.minDegree : ℝ) →
      ∀ φ : H.Copy G, ∃ e ∈ copyEdgeSet φ,
        β * (n : ℝ) ^ (Fintype.card W - 2) ≤ (copyCountContainingEdge H G e : ℝ)

lemma isPopularEdgeAdmissible_def {W : Type*} [Fintype W] (H : SimpleGraph W) (γ : ℝ) :
    H.IsPopularEdgeAdmissible γ =
      (0 ≤ γ ∧ ∃ β : ℝ, 0 < β ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          γ * (n : ℝ) ≤ (G.minDegree : ℝ) →
          ∀ φ : H.Copy G, ∃ e ∈ copyEdgeSet φ,
            β * (n : ℝ) ^ (Fintype.card W - 2) ≤ (copyCountContainingEdge H G e : ℝ)) :=
  rfl

@[simp, grind =]
lemma isPopularEdgeAdmissible_iff {W : Type*} [Fintype W] {H : SimpleGraph W} {γ : ℝ} :
    H.IsPopularEdgeAdmissible γ ↔
      0 ≤ γ ∧ ∃ β : ℝ, 0 < β ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          γ * (n : ℝ) ≤ (G.minDegree : ℝ) →
          ∀ φ : H.Copy G, ∃ e ∈ copyEdgeSet φ,
            β * (n : ℝ) ^ (Fintype.card W - 2) ≤ (copyCountContainingEdge H G e : ℝ) :=
  Iff.rfl

/-- Upward closure of `IsPopularEdgeAdmissible` in `γ`. -/
theorem IsPopularEdgeAdmissible.mono {W : Type*} [Fintype W] {H : SimpleGraph W}
    {γ₁ γ₂ : ℝ} (h₁ : H.IsPopularEdgeAdmissible γ₁) (hγ : γ₁ ≤ γ₂) :
    H.IsPopularEdgeAdmissible γ₂ := by
  obtain ⟨hγ₁, β, hβ, hpop⟩ := h₁
  refine ⟨hγ₁.trans hγ, β, hβ, fun n G _ hdeg φ ↦ hpop n G ?_ φ⟩
  exact (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg n)).trans hdeg

/-- When `W` is nonempty, `γ = 1` is vacuously popular-edge admissible for `H` because for `n > 0`
no simple graph on `Fin n` has minimum degree at least `n`, while for `n = 0` no `φ : H.Copy G`
exists. -/
theorem isPopularEdgeAdmissible_one {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W) :
    H.IsPopularEdgeAdmissible 1 := by
  refine ⟨zero_le_one, 1, zero_lt_one, fun n G _ hdeg φ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 (φ (Classical.arbitrary W))
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hdeg_lt : (G.minDegree : ℝ) < (n : ℝ) :=
      Nat.cast_lt.mpr (by simpa using G.minDegree_lt_card)
    linarith

/-- The set of popular-edge admissible proportions is bounded below by `0`. -/
theorem bddBelow_isPopularEdgeAdmissible {W : Type*} [Fintype W] (H : SimpleGraph W) :
    BddBelow {γ : ℝ | H.IsPopularEdgeAdmissible γ} :=
  ⟨0, fun _ h ↦ h.1⟩

/-- The *popular-edge threshold* $\delta_{\mathrm{pop\text{-}edge}}(H)$ of `H`. -/
noncomputable def popularEdgeThreshold {W : Type*} [Fintype W] (H : SimpleGraph W) : ℝ :=
  sInf {γ : ℝ | H.IsPopularEdgeAdmissible γ}

lemma popularEdgeThreshold_def {W : Type*} [Fintype W] (H : SimpleGraph W) :
    H.popularEdgeThreshold = sInf {γ : ℝ | H.IsPopularEdgeAdmissible γ} :=
  rfl

/-- `0 ≤ H.popularEdgeThreshold` for any finite graph `H`. -/
theorem popularEdgeThreshold_nonneg {W : Type*} [Fintype W] (H : SimpleGraph W) :
    0 ≤ H.popularEdgeThreshold := by
  rw [popularEdgeThreshold]
  rcases Set.eq_empty_or_nonempty {γ : ℝ | H.IsPopularEdgeAdmissible γ} with hemp | hne
  · rw [hemp, Real.sInf_empty]
  · exact le_csInf hne fun _ h ↦ h.1

/-- `H.popularEdgeThreshold ≤ 1` when `W` is nonempty. -/
theorem popularEdgeThreshold_le_one {W : Type*} [Fintype W] [Nonempty W] (H : SimpleGraph W) :
    H.popularEdgeThreshold ≤ 1 :=
  csInf_le H.bddBelow_isPopularEdgeAdmissible H.isPopularEdgeAdmissible_one

/-- Double-counting implication: if `H` has at least one edge, every popular-edge admissible
proportion `γ` is also linear-removal admissible for `H`. -/
theorem IsPopularEdgeAdmissible.isLinRemovalAdmissible {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : H.edgeSet.Nonempty) {γ : ℝ} (hpop : H.IsPopularEdgeAdmissible γ) :
    H.IsLinRemovalAdmissible γ := by
  classical
  obtain ⟨hγ, β, hβ, hcert⟩ := hpop
  have hcard_edge_pos : (0 : ℝ) < (H.edgeFinset.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (by simpa using hH))
  have hcard_W : 2 ≤ Fintype.card W := by
    obtain ⟨e, he⟩ := hH
    induction e using Sym2.ind with | _ u v
    exact Fintype.one_lt_card_iff.mpr ⟨u, v, H.ne_of_adj he⟩
  let μ : ℝ := min (β / (H.edgeFinset.card : ℝ)) 1
  have hμ_pos : 0 < μ := lt_min (div_pos hβ hcard_edge_pos) zero_lt_one
  refine ⟨hγ, μ, hμ_pos, fun ε hε0 hε1 ↦ (H.isGreatest_isRemovalDelta ε γ).2 ?_⟩
  have hμε_le_one : μ * ε ≤ 1 := by
    have hμ1 : μ ≤ 1 := min_le_right _ _
    nlinarith
  refine ⟨mul_nonneg hμ_pos.le hε0.le, hμε_le_one, fun n G _ hdeg ⟨k, hk, f, hf⟩ ↦ ?_⟩
  choose e_of he_mem he_pop using fun i : Fin k ↦ hcert n G hdeg (f i)
  have he_inj : Function.Injective e_of := fun i j hij ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hf hne) (he_mem i) (hij ▸ he_mem j)
  have himg_sub : (Finset.univ : Finset (Fin k)).image e_of ⊆ G.edgeFinset := fun e he ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact mem_edgeFinset.mpr (copyEdgeSet_subset_edgeSet (f i) (he_mem i))
  let g : Sym2 (Fin n) → ℝ := fun e ↦ (copyCountContainingEdge H G e : ℝ)
  have hsum_le : ∑ i : Fin k, g (e_of i) ≤ (H.edgeFinset.card : ℝ) * (G.copyCount H : ℝ) := by
    have htot : ∑ e ∈ G.edgeFinset, g e = (H.edgeFinset.card : ℝ) * (G.copyCount H : ℝ) := by
      have hnat := congrArg (Nat.cast (R := ℝ)) (sum_copyCountContainingEdge_eq H G)
      simpa [g, Nat.cast_sum, Nat.cast_mul] using hnat
    rw [← htot]
    have himg : ∑ e ∈ (Finset.univ : Finset (Fin k)).image e_of, g e = ∑ i : Fin k, g (e_of i) :=
      Finset.sum_image fun _ _ _ _ hij ↦ he_inj hij
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ Nat.cast_nonneg _
  have hsum_ge : (k : ℝ) * (β * (n : ℝ) ^ (Fintype.card W - 2)) ≤ ∑ i : Fin k, g (e_of i) := by
    simpa [g] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ he_pop i
  have hpow_eq : (n : ℝ) ^ 2 * (n : ℝ) ^ (Fintype.card W - 2) = (n : ℝ) ^ Fintype.card W := by
    rw [← pow_add, Nat.add_sub_of_le hcard_W]
  have hk_bound :
      ε * β * (n : ℝ) ^ Fintype.card W ≤ (H.edgeFinset.card : ℝ) * (G.copyCount H : ℝ) := by
    have h1 : ε * (n : ℝ) ^ 2 * (β * (n : ℝ) ^ (Fintype.card W - 2)) ≤
        (k : ℝ) * (β * (n : ℝ) ^ (Fintype.card W - 2)) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    have h2 : ε * (n : ℝ) ^ 2 * (β * (n : ℝ) ^ (Fintype.card W - 2)) =
        ε * β * (n : ℝ) ^ Fintype.card W := by
      rw [show ε * (n : ℝ) ^ 2 * (β * (n : ℝ) ^ (Fintype.card W - 2)) =
        ε * β * ((n : ℝ) ^ 2 * (n : ℝ) ^ (Fintype.card W - 2)) by ring, hpow_eq]
    exact (h2 ▸ h1).trans (hsum_ge.trans hsum_le)
  have hdiv_bound :
      (β / (H.edgeFinset.card : ℝ)) * ε * (n : ℝ) ^ Fintype.card W ≤ (G.copyCount H : ℝ) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hcard_edge_pos]
    linarith
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hε0.le)
    (by positivity)).trans hdiv_bound

/-- Universal inequality $\delta_{\mathrm{lin\text{-}rem}}(H) \le
\delta_{\mathrm{pop\text{-}edge}}(H)$ for every finite graph `H` with at least one edge. -/
theorem linRemovalThreshold_le_popularEdgeThreshold {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : H.edgeSet.Nonempty) :
    H.linRemovalThreshold ≤ H.popularEdgeThreshold := by
  obtain ⟨e, he⟩ := hH
  induction e using Sym2.ind with | _ u _
  have : Nonempty W := ⟨u⟩
  exact csInf_le_csInf H.bddBelow_isLinRemovalAdmissible ⟨1, H.isPopularEdgeAdmissible_one⟩
    fun _ h ↦ h.isLinRemovalAdmissible ⟨_, he⟩

/-! ### Concrete Witnesses on `K_2` -/

/-- In any finite simple graph `G`, every copy `φ` of `K_2` (`⊤ : SimpleGraph (Fin 2)`) witnesses
at least one unlabelled subgraph copy of `K_2` containing the image edge `s(φ 0, φ 1)`. -/
theorem one_le_copyCountContainingEdge_top_fin_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (φ : (⊤ : SimpleGraph (Fin 2)).Copy G) :
    1 ≤ copyCountContainingEdge (⊤ : SimpleGraph (Fin 2)) G s(φ 0, φ 1) := by
  have : Nonempty {S : G.Subgraph // Nonempty (S.coe ≃g (⊤ : SimpleGraph (Fin 2))) ∧
      s(φ 0, φ 1) ∈ S.edgeSet} := by
    refine ⟨⟨φ.toSubgraph, ⟨φ.isoToSubgraph.symm⟩, ?_⟩⟩
    rw [edgeSet_toSubgraph_eq_copyEdgeSet]
    exact ⟨s(0, 1), by simp, rfl⟩
  exact Nat.card_pos

/-- `0` is popular-edge admissible for `K_2` (`⊤ : SimpleGraph (Fin 2)`). -/
theorem isPopularEdgeAdmissible_zero_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsPopularEdgeAdmissible 0 := by
  refine ⟨le_rfl, 1, zero_lt_one, fun n G _ _ φ ↦ ?_⟩
  refine ⟨s(φ 0, φ 1), ⟨s(0, 1), by simp, rfl⟩, ?_⟩
  simp only [Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
  exact_mod_cast one_le_copyCountContainingEdge_top_fin_two φ

/-- The complete graph `K_2` (`⊤ : SimpleGraph (Fin 2)`) has popular-edge threshold `0`. -/
@[simp]
theorem popularEdgeThreshold_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).popularEdgeThreshold = 0 :=
  le_antisymm (csInf_le (⊤ : SimpleGraph (Fin 2)).bddBelow_isPopularEdgeAdmissible
    isPopularEdgeAdmissible_zero_top_fin_two) (⊤ : SimpleGraph (Fin 2)).popularEdgeThreshold_nonneg

/-- The complete graph `K_2` (`⊤ : SimpleGraph (Fin 2)`) has linear removal threshold `0`. -/
@[simp]
theorem linRemovalThreshold_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).linRemovalThreshold = 0 := by
  refine le_antisymm ?_ (⊤ : SimpleGraph (Fin 2)).linRemovalThreshold_nonneg
  have hH : (⊤ : SimpleGraph (Fin 2)).edgeSet.Nonempty := ⟨s(0, 1), by simp⟩
  exact (linRemovalThreshold_le_popularEdgeThreshold hH).trans_eq popularEdgeThreshold_top_fin_two

/-- The complete graph `K_2` (`⊤ : SimpleGraph (Fin 2)`) has polynomial removal threshold `0`. -/
@[simp]
theorem polyRemovalThreshold_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).polyRemovalThreshold = 0 :=
  le_antisymm ((polyRemovalThreshold_le_linRemovalThreshold (⊤ : SimpleGraph (Fin 2))).trans_eq
    linRemovalThreshold_top_fin_two) (⊤ : SimpleGraph (Fin 2)).polyRemovalThreshold_nonneg

end RemovalThresholds

end SimpleGraph
