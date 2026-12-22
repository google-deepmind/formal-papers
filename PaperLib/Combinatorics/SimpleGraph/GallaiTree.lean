module

public import PaperLib.Combinatorics.CactusGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Brooks
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Logic.Equiv.Fintype

/-!
# Vertex-Critical Structure, Degree-Choosability, and Gallai's Tree Theorem

This module develops elementary structural properties of `k`-vertex-critical simple graphs,
characterizes finite connected `2`-regular graphs as cycle graphs `cycleGraph n`, introduces
odd-cycle graphs (`SimpleGraph.IsOddCycle`) and Gallai blocks, forests, and trees
(`SimpleGraph.IsGallaiBlock`, `SimpleGraph.IsGallaiForest`, `SimpleGraph.IsGallaiTree`), proves
Erdős–Rubin–Taylor / Borodin degree-choosability for finite `2`-connected graphs, and proves
Gallai's classical theorem (1963) that the subgraph induced by the vertices of minimum degree
`k - 1` in a finite `k`-vertex-critical graph is a Gallai forest.

Note on naming: `SimpleGraph.IsOddCycleGraph` is already defined in
`PaperLib.Combinatorics.SkewSpectrum.SkewAdjacency` to mean "every cycle has odd length", and
`SimpleGraph.IsListColorable` is already defined in
`PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring` for `ℕ`-valued lists. To avoid
duplicate declarations while supporting arbitrary color types `α`, this module uses
`SimpleGraph.IsOddCycle` for graphs isomorphic to an odd cycle `cycleGraph n` (`3 ≤ n`, `Odd n`)
and `SimpleGraph.HasListColoring` for polymorphic `L : V → Finset α` list colorings.

## Main declarations

- **Elementary properties of vertex-critical graphs**:
  `SimpleGraph.exists_induce_isVertexCritical`, `SimpleGraph.IsVertexCritical.connected`,
  `SimpleGraph.IsVertexCritical.sub_one_le_degree`,
  `SimpleGraph.IsVertexCritical.sub_one_le_minDegree`,
  `SimpleGraph.IsVertexCritical.cliqueFree_of_ne_top`,
  `SimpleGraph.IsVertexCritical.cliqueNum_lt_of_ne_top`,
  `SimpleGraph.IsVertexCritical.connected_induce_compl_of_isClique`.
- **Connected `2`-regular graphs, odd cycles, and Gallai forests/trees**:
  `SimpleGraph.nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two`,
  `SimpleGraph.connected_and_isRegularOfDegree_two_iff_nonempty_iso_cycleGraph`,
  `SimpleGraph.IsOddCycle`, `SimpleGraph.isOddCycle_def`, `SimpleGraph.isOddCycle_iff`,
  `SimpleGraph.Iso.isOddCycle_iff`, `SimpleGraph.isOddCycle_cycleGraph`,
  `SimpleGraph.IsOddCycle.card_odd_and_three_le`,
  `SimpleGraph.IsGallaiBlock`, `SimpleGraph.isGallaiBlock_def`, `SimpleGraph.isGallaiBlock_iff`,
  `SimpleGraph.Iso.isGallaiBlock_image_iff`,
  `SimpleGraph.IsGallaiForest`, `SimpleGraph.isGallaiForest_def`, `SimpleGraph.isGallaiForest_iff`,
  `SimpleGraph.isGallaiForest_iff_forall_isGallaiBlock`, `SimpleGraph.Iso.isGallaiForest_iff`,
  `SimpleGraph.IsGallaiTree`, `SimpleGraph.isGallaiTree_def`, `SimpleGraph.isGallaiTree_iff`,
  `SimpleGraph.Iso.isGallaiTree_iff`,
  `PaperLib.SimpleGraph.isGallaiForest_induce_of_connectedComponent`.
- **Degree-choosability and Gallai's theorem (1963)**:
  `SimpleGraph.HasListColoring`, `SimpleGraph.hasListColoring_def`,
  `SimpleGraph.hasListColoring_iff`,
  `SimpleGraph.hasListColoring_of_connected_of_exists_degree_lt`,
  `SimpleGraph.hasListColoring_of_connected_of_not_isCutVertex`,
  `SimpleGraph.IsVertexCritical.isGallaiForest_induce_degree_eq_sub_one`.
- **Concrete `[Nontrivial]` witnesses**:
  `SimpleGraph.isGallaiTree_top`, `SimpleGraph.isOddCycle_cycleGraph_five`,
  `SimpleGraph.not_isOddCycle_cycleGraph_four`, `SimpleGraph.isGallaiTree_cycleGraph_five`,
  `SimpleGraph.not_isGallaiForest_cycleGraph_four`, `SimpleGraph.not_isGallaiForest_diamondGraph`,
  `SimpleGraph.hasListColoring_top_fin_two`, `SimpleGraph.not_hasListColoring_top_fin_two`.

## References

* Noga Alon, *Connectivity Graph-Codes*, arXiv:2308.07653 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Elementary Properties of Vertex-Critical Graphs -/

section VertexCriticalElementary

variable {V : Type*}

private def isoInduceEraseOfComplSingleton [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).induce ({v}ᶜ : Set (S : Set V)) ≃g
      G.induce ((S.erase v.val : Finset V) : Set V) where
  toFun x := ⟨x.val.val, Finset.mem_erase.mpr ⟨fun h ↦ x.property (Subtype.ext h), x.val.property⟩⟩
  invFun y := ⟨⟨y.val, Finset.mem_of_mem_erase y.property⟩, fun h ↦
    (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Every finite simple graph `G` of chromatic number `k` contains a `k`-vertex-critical induced
subgraph. -/
theorem exists_induce_isVertexCritical [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hchi : G.chromaticNumber = k) :
    ∃ S : Set V, (G.induce S).IsVertexCritical k := by
  classical
  have := Fintype.ofFinite V
  have hP : ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧
      (G.induce (S : Set V)).chromaticNumber = k :=
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by
      rw [Finset.coe_univ, chromaticNumber_congr (induceUnivIso G), hchi]⟩
  obtain ⟨S, hScard, hSch⟩ := Nat.find_spec hP
  refine ⟨(S : Set V), hSch, fun v ↦ ?_⟩
  rw [chromaticNumber_congr (isoInduceEraseOfComplSingleton S v)]
  have hle : (G.induce ((S.erase v.val : Finset V) : Set V)).chromaticNumber ≤ k :=
    hchi ▸ chromaticNumber_mono_of_hom (Embedding.induce _).toHom
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hlt : (S.erase v.val).card < Nat.find hP := by
    rw [Finset.card_erase_of_mem v.property, hScard]
    have := Finset.card_pos.mpr ⟨v.val, v.property⟩
    omega
  exact Nat.find_min hP hlt ⟨S.erase v.val, rfl, heq⟩

/-- Any proper induced subgraph of a `(k + 1)`-vertex-critical graph is `k`-colorable. -/
private lemma IsVertexCritical.colorable_induce_of_ne_univ {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexCritical (k + 1)) {S : Set V} (hSne : S ≠ Set.univ) :
    (G.induce S).Colorable k := by
  have ⟨v, hv⟩ : ∃ v : V, v ∉ S := by
    by_contra h
    push Not at h
    exact hSne (Set.eq_univ_of_forall h)
  have hsub : S ⊆ ({v}ᶜ : Set V) := fun x hx hxv ↦ hv (hxv ▸ hx)
  let f : G.induce S →g G.induce ({v}ᶜ : Set V) :=
    { toFun := fun x ↦ ⟨x.val, hsub x.property⟩, map_rel' := id }
  exact ((isVertexCritical_succ_iff_colorable.mp hG).2 v).of_hom f

/-- Every `k`-vertex-critical graph with `1 ≤ k` is connected. -/
theorem IsVertexCritical.connected {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexCritical k) (hk : 1 ≤ k) : G.Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hnc, _⟩ := isVertexCritical_succ_iff_colorable.mp hG
  have hne : Nonempty V := not_isEmpty_iff.mp fun _ ↦ hnc (Colorable.of_isEmpty m)
  by_contra hdisc
  apply hnc
  rw [colorable_iff_forall_connectedComponent]
  intro C
  change (G.induce C.supp).Colorable m
  refine hG.colorable_induce_of_ne_univ fun huniv ↦ hdisc (Connected.mk fun a b ↦ ?_)
  have ha : a ∈ C.supp := huniv ▸ Set.mem_univ a
  have hb : b ∈ C.supp := huniv ▸ Set.mem_univ b
  exact ConnectedComponent.eq.mp (ha.trans hb.symm)

/-- Every vertex of a finite `k`-vertex-critical graph has degree at least `k - 1`. -/
theorem IsVertexCritical.sub_one_le_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hG : G.IsVertexCritical k) (v : V) : k - 1 ≤ G.degree v := by
  classical
  cases k with
  | zero => exact Nat.zero_le _
  | succ m =>
    simp only [Nat.add_sub_cancel]
    by_contra hlt
    push Not at hlt
    obtain ⟨hnc, hc⟩ := isVertexCritical_succ_iff_colorable.mp hG
    obtain ⟨C⟩ := hc v
    let used : Finset (Fin m) :=
      (G.neighborFinset v).attach.image fun w ↦
        C ⟨w.val, ((mem_neighborFinset G v w.val).mp w.property).ne'⟩
    have hcard_lt : used.card < (Finset.univ : Finset (Fin m)).card := by
      calc used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
        _ = (G.neighborFinset v).card := Finset.card_attach
        _ = G.degree v := card_neighborFinset_eq_degree G v
        _ < m := hlt
        _ = (Finset.univ : Finset (Fin m)).card := by simp
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    apply hnc
    refine ⟨Coloring.mk (fun x ↦ if hx : x = v then c₀ else C ⟨x, hx⟩) ?_⟩
    intro x y hxy
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact absurd (hx.trans hy.symm) hxy.ne
    · simp only [hx, hy, ↓reduceDIte]
      intro heq
      apply hc₀
      exact Finset.mem_image.mpr
        ⟨⟨y, (mem_neighborFinset G v y).mpr (hx ▸ hxy)⟩, Finset.mem_attach _ _, heq.symm⟩
    · simp only [hx, hy, ↓reduceDIte]
      intro heq
      apply hc₀
      exact Finset.mem_image.mpr
        ⟨⟨x, (mem_neighborFinset G v x).mpr (hy ▸ hxy.symm)⟩, Finset.mem_attach _ _, heq⟩
    · simp only [hx, hy, ↓reduceDIte]
      exact C.valid hxy

/-- Every finite `k`-vertex-critical graph with `1 ≤ k` has minimum degree at least `k - 1`. -/
theorem IsVertexCritical.sub_one_le_minDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hG : G.IsVertexCritical k) (hk : 1 ≤ k) : k - 1 ≤ G.minDegree := by
  have : Nonempty V := (hG.connected hk).nonempty
  exact G.le_minDegree_of_forall_le_degree (k - 1) hG.sub_one_le_degree

/-- Every non-complete finite `k`-vertex-critical graph is `k`-clique-free. -/
theorem IsVertexCritical.cliqueFree_of_ne_top [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexCritical k) (hne : G ≠ ⊤) : G.CliqueFree k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro s hs
  by_cases hfull : s = Finset.univ
  · apply hne
    rw [eq_top_iff]
    intro u v huv
    exact hs.isClique (hfull ▸ Finset.mem_univ u) (hfull ▸ Finset.mem_univ v) huv
  · obtain ⟨v, hv⟩ : ∃ v : V, v ∉ s := by
      by_contra h
      push Not at h
      exact hfull (Finset.eq_univ_iff_forall.mpr h)
    let eqv := (s.equivFinOfCardEq hs.card_eq).symm
    let e : (⊤ : SimpleGraph (Fin k)) →g G.induce ({v}ᶜ : Set V) :=
      { toFun := fun i ↦ ⟨(eqv i).val, fun hw ↦ hv (hw ▸ (eqv i).property)⟩
        map_rel' := fun {i j} hij ↦
          hs.isClique (eqv i).property (eqv j).property (Subtype.val_injective.ne
              (eqv.injective.ne hij)) }
    have hle : (k : ℕ∞) ≤ (G.induce ({v}ᶜ : Set V)).chromaticNumber := by
      simpa [chromaticNumber_top] using chromaticNumber_mono_of_hom e
    exact (hG.2 v).not_ge hle

/-- Every non-complete finite `k`-vertex-critical graph has clique number strictly less than `k`. -/
theorem IsVertexCritical.cliqueNum_lt_of_ne_top [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexCritical k) (hne : G ≠ ⊤) : G.cliqueNum < k := by
  by_contra hge
  push Not at hge
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  exact (hG.cliqueFree_of_ne_top hne).mono hge s hs

/-- **No clique cutsets in vertex-critical graphs**: if `G` is `k`-vertex-critical and `S` is a
proper clique of `G`, then `G.induce Sᶜ` is connected. -/
theorem IsVertexCritical.connected_induce_compl_of_isClique {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexCritical k) {S : Set V} (hS : G.IsClique S) (hSne : S ≠ Set.univ) :
    (G.induce Sᶜ).Connected := by
  classical
  have : Nonempty (Sᶜ : Set V) := by
    by_contra h
    rw [not_nonempty_iff, isEmpty_subtype] at h
    exact hSne (Set.eq_univ_of_forall fun x ↦ by_contra fun hx ↦ h x hx)
  cases k with
  | zero =>
    have : IsEmpty V := isVertexCritical_zero_iff.mp hG
    exact (Nonempty.elim inferInstance fun x : (Sᶜ : Set V) ↦ isEmptyElim x.val)
  | succ m =>
    obtain ⟨hnc, _⟩ := isVertexCritical_succ_iff_colorable.mp hG
    by_contra hdisc
    obtain ⟨a₀⟩ := ‹Nonempty (Sᶜ : Set V)›
    let comp := (G.induce Sᶜ).connectedComponentMk a₀
    let A : Set V := {x : V | ∃ hx : x ∈ Sᶜ, (⟨x, hx⟩ : (Sᶜ : Set V)) ∈ comp}
    let B : Set V := Sᶜ \ A
    have hA_sub : A ⊆ Sᶜ := fun _ ⟨hx, _⟩ ↦ hx
    have hA_ne : A.Nonempty := ⟨a₀.val, a₀.property, rfl⟩
    have hB_ne : B.Nonempty := by
      by_contra hBe
      rw [Set.not_nonempty_iff_eq_empty] at hBe
      apply hdisc
      refine Connected.mk fun x y ↦ ?_
      have hxA : x.val ∈ A :=
        by_contra fun hx ↦ Set.notMem_empty x.val (hBe ▸ (⟨x.property, hx⟩ : x.val ∈ B))
      have hyA : y.val ∈ A :=
        by_contra fun hy ↦ Set.notMem_empty y.val (hBe ▸ (⟨y.property, hy⟩ : y.val ∈ B))
      exact ConnectedComponent.eq.mp (hxA.choose_spec.trans hyA.choose_spec.symm)
    have hAS_ne : A ∪ S ≠ Set.univ := fun huniv ↦
      let ⟨b, hbSc, hbA⟩ := hB_ne; (huniv ▸ Set.mem_univ b : b ∈ A ∪ S).elim hbA hbSc
    have hBS_ne : B ∪ S ≠ Set.univ := fun huniv ↦
      let ⟨a, haA⟩ := hA_ne
      (huniv ▸ Set.mem_univ a : a ∈ B ∪ S).elim (fun h ↦ h.2 haA) (hA_sub haA)
    obtain ⟨C₁⟩ := hG.colorable_induce_of_ne_univ hAS_ne
    obtain ⟨C₂⟩ := hG.colorable_induce_of_ne_univ hBS_ne
    let f₁ : S → Fin m := fun x ↦ C₁ ⟨x.val, Or.inr x.property⟩
    let f₂ : S → Fin m := fun x ↦ C₂ ⟨x.val, Or.inr x.property⟩
    have hf₁_inj : Function.Injective f₁ := fun x y hxy ↦ by_contra fun hne ↦
      C₁.valid (v := ⟨x.val, Or.inr x.property⟩) (w := ⟨y.val, Or.inr y.property⟩)
        (hS x.property y.property (Subtype.val_injective.ne hne)) hxy
    have hf₂_inj : Function.Injective f₂ := fun x y hxy ↦ by_contra fun hne ↦
      C₂.valid (v := ⟨x.val, Or.inr x.property⟩) (w := ⟨y.val, Or.inr y.property⟩)
        (hS x.property y.property (Subtype.val_injective.ne hne)) hxy
    have : Finite S := Finite.of_injective _ hf₁_inj
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f₂ f₁ hf₂_inj hf₁_inj
    have hcov : ∀ v : V, v ∈ A ∪ S ∨ v ∈ B ∪ S := fun v ↦
      if hvS : v ∈ S then Or.inl (Or.inr hvS)
      else if hvA : v ∈ A then Or.inl (Or.inl hvA) else Or.inr (Or.inl ⟨hvS, hvA⟩)
    have hno_cross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
      rintro u ⟨huSc, huC⟩ v ⟨hvSc, hvA⟩ huv
      have hadj : (G.induce Sᶜ).Adj ⟨u, huSc⟩ ⟨v, hvSc⟩ := huv
      exact hvA ⟨hvSc, (comp.mem_supp_congr_adj hadj).mp huC⟩
    let C₂' : (G.induce (B ∪ S)).Coloring (Fin m) :=
      Coloring.mk (fun x ↦ σ (C₂ x)) fun h ↦ σ.injective.ne (C₂.valid h)
    have hagree : ∀ (w : V) (hwA : w ∈ A ∪ S) (hwB : w ∈ B ∪ S), w ∈ S →
        C₁ ⟨w, hwA⟩ = C₂' ⟨w, hwB⟩ := fun w _ _ hwS ↦ (hσ ⟨w, hwS⟩).symm
    apply hnc
    refine ⟨Coloring.mk (fun v ↦ if hv : v ∈ A ∪ S then C₁ ⟨v, hv⟩ else
      C₂' ⟨v, (hcov v).resolve_left hv⟩) ?_⟩
    intro u v huv
    by_cases hu : u ∈ A ∪ S <;> by_cases hv : v ∈ A ∪ S
    · simp only [hu, hv, ↓reduceDIte]; exact C₁.valid huv
    · simp only [hu, hv, ↓reduceDIte]
      have hvB : v ∈ B := ((hcov v).resolve_left hv).resolve_right fun h ↦ hv (Or.inr h)
      have huS : u ∈ S := hu.resolve_left fun huA ↦ hno_cross u huA v hvB huv
      rw [hagree u hu (Or.inr huS) huS]; exact C₂'.valid huv
    · simp only [hu, hv, ↓reduceDIte]
      have huB : u ∈ B := ((hcov u).resolve_left hu).resolve_right fun h ↦ hu (Or.inr h)
      have hvS : v ∈ S := hv.resolve_left fun hvA ↦ hno_cross v hvA u huB huv.symm
      rw [hagree v hv (Or.inr hvS) hvS]; exact C₂'.valid huv
    · simp only [hu, hv, ↓reduceDIte]; exact C₂'.valid huv

end VertexCriticalElementary

/-! ### 2. Connected `2`-Regular Graphs, Odd Cycles, and Gallai Forests/Trees -/

section CycleAndGallai

variable {V W : Type*}

private lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

/-- Every finite connected `2`-regular simple graph has at least `3` vertices and is isomorphic to
the cycle graph `cycleGraph (Fintype.card V)`. -/
theorem nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2) :
    3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  classical
  have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦ by
    obtain ⟨v, _, hcard⟩ :=
      hacyc.isSubgraphDegenerate_one Set.univ Set.finite_univ ⟨hconn.nonempty.some, trivial⟩
    have hle : G.degree v ≤ 1 := by rw [← ncard_neighborSet]; simpa [neighborSet] using hcard
    have := hreg v; omega
  rw [isAcyclic_iff_forall_not_isCycle] at hnot_acyc; push Not at hnot_acyc
  obtain ⟨v₀, c, hc⟩ := hnot_acyc
  set m := c.length
  have hm3 : 3 ≤ m := hc.three_le_length
  have : NeZero m := ⟨by omega⟩
  let f : Fin m → V := fun i ↦ c.getVert (i.val + 1)
  have hf_inj : Function.Injective f := fun i j heq ↦ by
    have hlt : ∀ k : Fin m, k.val < c.support.tail.length := fun k ↦ by
      rw [List.length_tail, Walk.length_support]; omega
    have hget : ∀ k : Fin m, c.support.tail[k.val]'(hlt k) = f k := fun k ↦ by
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hc.support_nodup).mp
      ((hget i).trans (heq.trans (hget j).symm)))
  have hval_add : ∀ i : Fin m,
      (i + 1).val = if i.val + 1 = m then 0 else i.val + 1 := fun i ↦ by
    rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hf_adj : ∀ i : Fin m, G.Adj (f i) (f (i + 1)) := fun i ↦ by
    by_cases hlast : i.val + 1 = m
    · have h0 : f i = c.getVert 0 := by
        simp only [f, hlast, m, Walk.getVert_length, Walk.getVert_zero]
      have h1 : f (i + 1) = c.getVert 1 := by
        simp only [f, hval_add i, hlast, ↓reduceIte, zero_add]
      rw [h0, h1]; exact c.adj_getVert_succ (by omega)
    · have h1 : (i + 1).val = i.val + 1 := by simp [hval_add i, hlast]
      simpa only [f, h1] using c.adj_getVert_succ (show i.val + 1 < c.length by omega)
  have hf_adj_prev : ∀ i : Fin m, G.Adj (f i) (f (i - 1)) := fun i ↦ by
    simpa only [sub_add_cancel] using (hf_adj (i - 1)).symm
  have hnbr : ∀ (i : Fin m) (w : V), G.Adj (f i) w → w = f (i + 1) ∨ w = f (i - 1) := by
    intro i w hadj
    have hab : f (i + 1) ≠ f (i - 1) := fun h ↦ by
      have hv := congrArg Fin.val (show i + 1 + 1 = i by rw [hf_inj h, sub_add_cancel])
      rw [hval_add (i + 1), hval_add i] at hv; split_ifs at hv <;> omega
    have hsub : ({f (i + 1), f (i - 1)} : Finset V) ⊆ G.neighborFinset (f i) := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_neighborFinset G _ _).mpr (hf_adj i)
      · rw [Finset.mem_singleton.mp hx']; exact (mem_neighborFinset G _ _).mpr (hf_adj_prev i)
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hreg (f i), Finset.card_pair hab])
    have hw : w ∈ ({f (i + 1), f (i - 1)} : Finset V) :=
      heq.symm ▸ (mem_neighborFinset G _ _).mpr hadj
    exact (Finset.mem_insert.mp hw).imp id Finset.mem_singleton.mp
  have hf_surj : Function.Surjective f := fun u ↦ by
    by_contra hu
    obtain ⟨p⟩ := hconn (f 0) u
    obtain ⟨_, ⟨i, rfl⟩, y, hy, hxy⟩ :=
      exists_adj_mem_notMem_of_walk (S := Set.range f) p ⟨0, rfl⟩ hu
    exact (hnbr i y hxy).elim (fun h ↦ hy ⟨i + 1, h.symm⟩) (fun h ↦ hy ⟨i - 1, h.symm⟩)
  let e : Fin m ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hm_card : m = Fintype.card V := by simpa [Fintype.card_fin] using Fintype.card_congr e
  have hcyc_iff : ∀ i j : Fin m, (cycleGraph m).Adj i j ↔ j = i + 1 ∨ j = i - 1 := by
    have haux : ∀ (r : ℕ) (i j : Fin (r + 2)),
        (cycleGraph (r + 2)).Adj i j ↔ j = i + 1 ∨ j = i - 1 := fun r i j ↦ by
      rw [cycleGraph_adj]
      exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp h).symm))
        (fun h ↦ Or.inl (sub_eq_iff_eq_add'.mp h)),
        fun h ↦ h.elim (fun h ↦ h ▸ Or.inr (add_sub_cancel_left i 1))
          (fun h ↦ h ▸ Or.inl (sub_sub_cancel i 1))⟩
    have htransfer : ∀ {a b : ℕ} (hab : a = b) [NeZero a] [NeZero b] (i j : Fin a),
        ((cycleGraph a).Adj i j ↔ j = i + 1 ∨ j = i - 1) ↔
        ((cycleGraph b).Adj (finCongr hab i) (finCongr hab j) ↔
          finCongr hab j = finCongr hab i + 1 ∨ finCongr hab j = finCongr hab i - 1) := by
      rintro a _ rfl _ _ i j; rfl
    obtain ⟨r, hr⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    exact fun i j ↦ (htransfer hr i j).mpr (haux r _ _)
  let iso : cycleGraph m ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {i j} ↦ by
        rw [hcyc_iff i j]
        change G.Adj (f i) (f j) ↔ j = i + 1 ∨ j = i - 1
        exact ⟨fun h ↦ (hnbr i (f j) h).imp (fun h ↦ hf_inj h) (fun h ↦ hf_inj h),
          fun h ↦ h.elim (fun h ↦ h ▸ hf_adj i) (fun h ↦ h ▸ hf_adj_prev i)⟩ }
  have hiso_card : ∀ {a b : ℕ}, a = b → cycleGraph a ≃g cycleGraph b := by
    rintro a _ rfl; exact Iso.refl
  exact ⟨hm_card ▸ hm3, ⟨iso.symm.trans (hiso_card hm_card)⟩⟩

/-- A finite simple graph `G` is connected and `2`-regular if and only if it is isomorphic to
`cycleGraph n` for some `n ≥ 3`. -/
theorem connected_and_isRegularOfDegree_two_iff_nonempty_iso_cycleGraph [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.Connected ∧ G.IsRegularOfDegree 2 ↔
      ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃g cycleGraph n) := by
  constructor
  · rintro ⟨hconn, hreg⟩
    obtain ⟨h3, hiso⟩ :=
      nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn hreg
    exact ⟨Fintype.card V, h3, hiso⟩
  · rintro ⟨n, hn, ⟨e⟩⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    refine ⟨e.symm.connected_iff.mp connected_cycleGraph_add_one, fun v ↦ ?_⟩
    rw [← e.degree_eq v]
    exact cycleGraph_degree_three_le (n := m) (v := e v)

/-- A simple graph `H` is an **odd cycle** (`IsOddCycle H`) if it is isomorphic to `cycleGraph n`
for some odd integer `n ≥ 3`. -/
def IsOddCycle (H : SimpleGraph W) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ Nonempty (H ≃g cycleGraph n)

/-- Definitional expansion of `SimpleGraph.IsOddCycle`. -/
lemma isOddCycle_def (H : SimpleGraph W) :
    H.IsOddCycle = ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ Nonempty (H ≃g cycleGraph n) := rfl

/-- Logical characterization of `SimpleGraph.IsOddCycle`. -/
@[grind =]
theorem isOddCycle_iff {H : SimpleGraph W} :
    H.IsOddCycle ↔ ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ Nonempty (H ≃g cycleGraph n) := Iff.rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsOddCycle`. -/
theorem Iso.isOddCycle_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsOddCycle ↔ H.IsOddCycle :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨φ⟩ ↦ ⟨e.symm.trans φ⟩, fun ⟨φ⟩ ↦ ⟨e.trans φ⟩⟩

/-- Every odd cycle graph `cycleGraph n` with `3 ≤ n` and `Odd n` satisfies `IsOddCycle`. -/
theorem isOddCycle_cycleGraph {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).IsOddCycle :=
  ⟨n, hn, hodd, ⟨Iso.refl⟩⟩

/-- Every finite odd cycle has odd vertex cardinality at least `3`. -/
theorem IsOddCycle.card_odd_and_three_le [Fintype W] {H : SimpleGraph W} (hH : H.IsOddCycle) :
    3 ≤ Fintype.card W ∧ Odd (Fintype.card W) := by
  obtain ⟨n, hn, hodd, ⟨e⟩⟩ := hH
  have hc : Fintype.card W = n := by simpa [Fintype.card_fin] using Fintype.card_congr e.toEquiv
  exact hc ▸ ⟨hn, hodd⟩

/-- A vertex subset `B` is a **Gallai block** of `G` if `B` is a block of `G` that is either a
clique in `G` or induces an odd cycle. -/
def IsGallaiBlock (G : SimpleGraph V) (B : Set V) : Prop :=
  G.IsBlock B ∧ (G.IsClique B ∨ (G.induce B).IsOddCycle)

/-- Definitional expansion of `SimpleGraph.IsGallaiBlock`. -/
lemma isGallaiBlock_def (G : SimpleGraph V) (B : Set V) :
    G.IsGallaiBlock B = (G.IsBlock B ∧ (G.IsClique B ∨ (G.induce B).IsOddCycle)) := rfl

/-- Logical characterization of `SimpleGraph.IsGallaiBlock`. -/
@[grind =]
theorem isGallaiBlock_iff {G : SimpleGraph V} {B : Set V} :
    G.IsGallaiBlock B ↔ G.IsBlock B ∧ (G.IsClique B ∨ (G.induce B).IsOddCycle) := Iff.rfl

/-- Graph isomorphisms preserve and reflect Gallai blocks via vertex-set image. -/
@[simp]
theorem Iso.isGallaiBlock_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (B : Set V) : H.IsGallaiBlock (e '' B) ↔ G.IsGallaiBlock B := by
  rw [isGallaiBlock_iff, isGallaiBlock_iff, e.isBlock_image_iff]
  refine and_congr_right fun _ ↦ or_congr ?_ ?_
  · refine ⟨fun hcl x hx y hy hxy ↦ e.map_rel_iff.mp
      (hcl (Set.mem_image_of_mem e hx) (Set.mem_image_of_mem e hy) (e.injective.ne hxy)), ?_⟩
    rintro hcl _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hab
    exact e.map_rel_iff.mpr (hcl hx hy fun h ↦ hab (congrArg e h))
  · exact (e.induce e.injective.injOn.bijOn_image).isOddCycle_iff.symm

/-- A simple graph `G` is a **Gallai forest** if every block of `G` is a clique or an odd cycle. -/
def IsGallaiForest (G : SimpleGraph V) : Prop :=
  ∀ B : Set V, G.IsBlock B → G.IsClique B ∨ (G.induce B).IsOddCycle

/-- Definitional expansion of `SimpleGraph.IsGallaiForest`. -/
lemma isGallaiForest_def (G : SimpleGraph V) :
    G.IsGallaiForest =
      ∀ B : Set V, G.IsBlock B → G.IsClique B ∨ (G.induce B).IsOddCycle := rfl

/-- Logical characterization of `SimpleGraph.IsGallaiForest`. -/
@[grind =]
theorem isGallaiForest_iff {G : SimpleGraph V} :
    G.IsGallaiForest ↔
      ∀ B : Set V, G.IsBlock B → G.IsClique B ∨ (G.induce B).IsOddCycle := Iff.rfl

/-- A graph `G` is a Gallai forest if and only if every block of `G` is a Gallai block. -/
theorem isGallaiForest_iff_forall_isGallaiBlock {G : SimpleGraph V} :
    G.IsGallaiForest ↔ ∀ B : Set V, G.IsBlock B → G.IsGallaiBlock B :=
  ⟨fun h B hB ↦ ⟨hB, h B hB⟩, fun h B hB ↦ (h B hB).2⟩

private lemma isGallaiForest_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.IsGallaiForest) : H.IsGallaiForest := fun C hC ↦ by
  have hB : G.IsBlock (e.symm '' C) := (e.symm.isBlock_image_iff (B := C)).mpr hC
  have himg : e '' (e.symm '' C) = C := by ext w; simp [RelIso.apply_symm_apply]
  exact (himg ▸ (e.isGallaiBlock_image_iff (e.symm '' C)).mpr ⟨hB, hG _ hB⟩).2

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsGallaiForest`. -/
theorem Iso.isGallaiForest_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsGallaiForest ↔ H.IsGallaiForest :=
  ⟨isGallaiForest_of_iso e, isGallaiForest_of_iso e.symm⟩

/-- A simple graph `G` is a **Gallai tree** if it is connected and a Gallai forest (every block is
a clique or an odd cycle). -/
def IsGallaiTree (G : SimpleGraph V) : Prop :=
  G.Connected ∧ G.IsGallaiForest

/-- Definitional expansion of `SimpleGraph.IsGallaiTree`. -/
lemma isGallaiTree_def (G : SimpleGraph V) :
    G.IsGallaiTree = (G.Connected ∧ G.IsGallaiForest) := rfl

/-- Logical characterization of `SimpleGraph.IsGallaiTree`. -/
@[grind =]
theorem isGallaiTree_iff {G : SimpleGraph V} :
    G.IsGallaiTree ↔ G.Connected ∧ G.IsGallaiForest := Iff.rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsGallaiTree`. -/
theorem Iso.isGallaiTree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsGallaiTree ↔ H.IsGallaiTree :=
  and_congr e.connected_iff e.isGallaiForest_iff

end CycleAndGallai

/-! ### 3. Degree-Choosability for 2-Connected Graphs -/

section DegreeChoosability

variable {V α : Type*}

/-- A simple graph `G` admits an `L`-list coloring (`HasListColoring G L`) for a polymorphic color
type `α` if there is a proper coloring `c : G.Coloring α` with `c v ∈ L v` for all `v : V`. -/
def HasListColoring (G : SimpleGraph V) (L : V → Finset α) : Prop :=
  ∃ c : G.Coloring α, ∀ v : V, c v ∈ L v

/-- Definitional expansion of `SimpleGraph.HasListColoring`. -/
lemma hasListColoring_def (G : SimpleGraph V) (L : V → Finset α) :
    G.HasListColoring L = ∃ c : G.Coloring α, ∀ v : V, c v ∈ L v := rfl

/-- Logical characterization of `SimpleGraph.HasListColoring`. -/
@[simp, grind =]
theorem hasListColoring_iff {G : SimpleGraph V} {L : V → Finset α} :
    G.HasListColoring L ↔ ∃ c : G.Coloring α, ∀ v : V, c v ∈ L v := Iff.rfl

private lemma degree_induce_compl_singleton [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u : V) (x : ({u}ᶜ : Set V)) :
    (G.induce ({u}ᶜ : Set V)).degree x =
      if G.Adj u x.val then G.degree x.val - 1 else G.degree x.val := by
  let emb : ({u}ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ((G.induce ({u}ᶜ : Set V)).neighborFinset x).map emb =
      (G.neighborFinset x.val).erase u := by
    ext y
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, mem_neighborFinset,
      Finset.mem_erase, Subtype.exists]
    exact ⟨fun ⟨_, ha, hxa, h⟩ ↦ h ▸ ⟨ha, hxa⟩,
      fun ⟨hyu, hxy⟩ ↦ ⟨y, hyu, hxy, rfl⟩⟩
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map emb, hmap]
  by_cases hux : G.Adj u x.val
  · simp only [hux, ↓reduceIte]
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G x.val u).mpr hux.symm),
      card_neighborFinset_eq_degree]
  · simp only [hux, ↓reduceIte]
    rw [Finset.erase_eq_of_notMem (fun h ↦ hux ((mem_neighborFinset G x.val u).mp h).symm),
      card_neighborFinset_eq_degree]

private lemma degree_le_card_erase_list [Fintype V] [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset α}
    (hdeg : ∀ v, G.degree v ≤ (L v).card) (u : V) (c₀ : α) (x : ({u}ᶜ : Set V)) :
    (G.induce ({u}ᶜ : Set V)).degree x ≤
      (if G.Adj u x.val then (L x.val).erase c₀ else L x.val).card := by
  rw [degree_induce_compl_singleton u x]
  by_cases hux : G.Adj u x.val
  · simp only [hux, ↓reduceIte]
    have h1 := Finset.pred_card_le_card_erase (s := L x.val) (a := c₀)
    have h2 := hdeg x.val; omega
  · simp only [hux, ↓reduceIte]; exact hdeg x.val

private lemma hasListColoring_of_erase_singleton [DecidableEq α] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {u : V} {c₀ : α} (hc₀ : c₀ ∈ L u)
    (hsub : (G.induce ({u}ᶜ : Set V)).HasListColoring
      (fun x ↦ if G.Adj u x.val then (L x.val).erase c₀ else L x.val)) :
    G.HasListColoring L := by
  classical
  obtain ⟨C, hC⟩ := hsub
  refine ⟨Coloring.mk (fun x ↦ if hx : x = u then c₀ else C ⟨x, hx⟩) ?_, fun v ↦ ?_⟩
  · intro x y hxy
    by_cases hx : x = u <;> by_cases hy : y = u
    · exact absurd (hx.trans hy.symm) hxy.ne
    · simp only [hx, hy, ↓reduceDIte]
      have hCy := hC ⟨y, hy⟩
      simp only [show G.Adj u y from hx ▸ hxy, ↓reduceIte, Finset.mem_erase] at hCy
      exact hCy.1.symm
    · simp only [hx, hy, ↓reduceDIte]
      have hCx := hC ⟨x, hx⟩
      simp only [show G.Adj u x from hy ▸ hxy.symm, ↓reduceIte, Finset.mem_erase] at hCx
      exact hCx.1
    · simp only [hx, hy, ↓reduceDIte]; exact C.valid hxy
  · by_cases hv : v = u
    · change (if hx : v = u then c₀ else C ⟨v, hx⟩) ∈ L v
      simp only [hv, ↓reduceDIte]; exact hc₀
    · change (if hx : v = u then c₀ else C ⟨v, hx⟩) ∈ L v
      simp only [hv, ↓reduceDIte]
      have hCv := hC ⟨v, hv⟩
      by_cases huv : G.Adj u v
      · simp only [huv, ↓reduceIte] at hCv; exact Finset.mem_of_mem_erase hCv
      · simp only [huv, ↓reduceIte] at hCv; exact hCv

/-- Deleting a vertex `u ≠ r` that maximizes graph distance from `r` in a connected graph
leaves a connected induced subgraph. -/
private lemma connected_induce_compl_of_max_dist {G : SimpleGraph V}
    (hconn : G.Connected) {r u : V} (hur : u ≠ r) (hmax : ∀ w : V, G.dist r w ≤ G.dist r u) :
    (G.induce ({u}ᶜ : Set V)).Connected := by
  classical
  have : Nonempty ({u}ᶜ : Set V) := ⟨⟨r, hur.symm⟩⟩
  have hreach_r : ∀ w : ({u}ᶜ : Set V),
      (G.induce ({u}ᶜ : Set V)).Reachable ⟨r, hur.symm⟩ w := fun w ↦ by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r w.val
    have hu_notMem : u ∉ p.support := fun hu_mem ↦ by
      have hlen : (p.takeUntil u hu_mem).length + (p.dropUntil u hu_mem).length = p.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have hru : G.dist r u ≤ (p.takeUntil u hu_mem).length := dist_le _
      have hdrop_pos : 0 < (p.dropUntil u hu_mem).length := by
        by_contra h0
        have hlen0 : (p.dropUntil u hu_mem).length = 0 := by omega
        exact w.property (Walk.Nil.eq (Walk.length_eq_zero_iff.mp hlen0)).symm
      have hle := hmax w.val; omega
    exact ⟨p.induce ({u}ᶜ : Set V) fun x hx hxu ↦ hu_notMem (hxu ▸ hx)⟩
  exact Connected.mk fun a b ↦ (hreach_r a).symm.trans (hreach_r b)

private lemma hasListColoring_greedy_ind :
    ∀ (n : ℕ) {V α : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (L : V → Finset α),
      Fintype.card V = n → G.Connected → (∀ v, G.degree v ≤ (L v).card) →
      (∃ r, G.degree r < (L r).card) → G.HasListColoring L := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V α _ G _ L hn hconn hdeg ⟨r, hr⟩
    classical
    by_cases hsub : ∀ w : V, w = r
    · obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)
      exact ⟨Coloring.mk (fun _ ↦ c₀) fun {x y} hxy ↦
        absurd ((hsub x).trans (hsub y).symm) hxy.ne, fun v ↦ (hsub v).symm ▸ hc₀⟩
    · push Not at hsub
      obtain ⟨u, hu_mem, hmax_ne⟩ := Finset.exists_max_image (Finset.univ.erase r) (G.dist r)
        (let ⟨w, hw⟩ := hsub; ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩)
      have hur : u ≠ r := (Finset.mem_erase.mp hu_mem).1
      have hmax : ∀ w : V, G.dist r w ≤ G.dist r u := fun w ↦
        if hwr : w = r then by subst hwr; simp
        else hmax_ne w (Finset.mem_erase.mpr ⟨hwr, Finset.mem_univ w⟩)
      have hu_deg_pos : 0 < G.degree u := by
        obtain ⟨p⟩ := hconn u r
        exact Finset.card_pos.mpr
          ⟨p.snd, (mem_neighborFinset G u p.snd).mpr (Walk.adj_snd (Walk.not_nil_of_ne hur))⟩
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le hu_deg_pos (hdeg u))
      let L' : ({u}ᶜ : Set V) → Finset α :=
        fun x ↦ if G.Adj u x.val then (L x.val).erase c₀ else L x.val
      have hr'_lt :
          (G.induce ({u}ᶜ : Set V)).degree ⟨r, hur.symm⟩ < (L' ⟨r, hur.symm⟩).card := by
        rw [degree_induce_compl_singleton u ⟨r, hur.symm⟩]
        by_cases hur_adj : G.Adj u r
        · simp only [L', hur_adj, ↓reduceIte]
          have h1 := Finset.pred_card_le_card_erase (s := L r) (a := c₀)
          have h2 : 1 ≤ G.degree r :=
            Finset.card_pos.mpr ⟨u, (mem_neighborFinset G r u).mpr hur_adj.symm⟩
          omega
        · simp only [L', hur_adj, ↓reduceIte]; exact hr
      have hcard_lt : Fintype.card ({u}ᶜ : Set V) < n := by
        have h1 : Fintype.card ({u}ᶜ : Set V) = Fintype.card V - 1 := by
          rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton, Finset.card_compl,
            Finset.card_singleton]
        have h2 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩; omega
      exact hasListColoring_of_erase_singleton hc₀
        (ih _ hcard_lt (G.induce ({u}ᶜ : Set V)) L' rfl
          (connected_induce_compl_of_max_dist hconn hur hmax)
          (degree_le_card_erase_list hdeg u c₀) ⟨⟨r, hur.symm⟩, hr'_lt⟩)

/-- **Greedy list-coloring lemma**: a finite connected graph with `G.degree v ≤ (L v).card` for
all `v` and at least one vertex `r` with `G.degree r < (L r).card` admits an `L`-list coloring. -/
theorem hasListColoring_of_connected_of_exists_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ (L v).card) (hlt : ∃ r, G.degree r < (L r).card) :
    G.HasListColoring L :=
  hasListColoring_greedy_ind (Fintype.card V) G L rfl hconn hdeg hlt

/-- Convert a `d`-coloring into a constant-list coloring for any list `L₀` of size `d`. -/
private lemma hasListColoring_of_colorable_of_const_list {G : SimpleGraph V} {L₀ : Finset α}
    (hcol : G.Colorable L₀.card) : G.HasListColoring (fun _ ↦ L₀) := by
  obtain ⟨C⟩ := hcol
  let e : Fin L₀.card ≃ L₀ := L₀.equivFin.symm
  exact ⟨Coloring.mk (fun v ↦ (e (C v)).val) fun h ↦ Subtype.val_injective.ne
    (e.injective.ne (C.valid h)), fun v ↦ (e (C v)).property⟩

/-- **Degree-Choosability for 2-connected graphs** (Erdős–Rubin–Taylor / Borodin): every finite
connected graph without cut vertices that is neither complete nor an odd cycle admits an `L`-list
coloring whenever `G.degree v ≤ (L v).card` for every vertex `v`. -/
theorem hasListColoring_of_connected_of_not_isCutVertex [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hconn : G.Connected)
    (hcut : ∀ v, ¬ G.IsCutVertex v) (hntop : G ≠ ⊤) (hnodd : ¬ G.IsOddCycle)
    (hdeg : ∀ v, G.degree v ≤ (L v).card) : G.HasListColoring L := by
  classical
  by_cases hlt : ∃ r : V, G.degree r < (L r).card
  · exact hasListColoring_of_connected_of_exists_degree_lt hconn hdeg hlt
  push Not at hlt
  have hdeg_eq : ∀ v : V, G.degree v = (L v).card := fun v ↦ le_antisymm (hdeg v) (hlt v)
  by_cases hdiff : ∃ u v : V, G.Adj u v ∧ L u ≠ L v
  · obtain ⟨u, v, huv, hLne⟩ := hdiff
    have hex_pair : ∃ a b : V, G.Adj a b ∧ ∃ c₀, c₀ ∈ L a ∧ c₀ ∉ L b := by
      by_cases hsub : L u ⊆ L v
      · obtain ⟨c₀, hc₀v, hc₀u⟩ := Finset.not_subset.mp fun hvsub ↦
          hLne (Finset.Subset.antisymm hsub hvsub)
        exact ⟨v, u, huv.symm, c₀, hc₀v, hc₀u⟩
      · obtain ⟨c₀, hc₀u, hc₀v⟩ := Finset.not_subset.mp hsub
        exact ⟨u, v, huv, c₀, hc₀u, hc₀v⟩
    obtain ⟨a, b, hab, c₀, hc₀a, hc₀b⟩ := hex_pair
    have hconn' : (G.induce ({a}ᶜ : Set V)).Connected := by
      have : Nonempty ({a}ᶜ : Set V) := ⟨⟨b, hab.ne'⟩⟩
      refine Connected.mk fun x y ↦ ?_
      obtain ⟨p, hp⟩ := (hconn x.val y.val).exists_walk_notMem_support_of_not_isCutVertex
        (hcut a) x.property y.property
      exact ⟨p.induce ({a}ᶜ : Set V) fun z hz hza ↦ hp (hza ▸ hz)⟩
    let L' : ({a}ᶜ : Set V) → Finset α :=
      fun x ↦ if G.Adj a x.val then (L x.val).erase c₀ else L x.val
    have hb_lt :
        (G.induce ({a}ᶜ : Set V)).degree ⟨b, hab.ne'⟩ < (L' ⟨b, hab.ne'⟩).card := by
      rw [degree_induce_compl_singleton a ⟨b, hab.ne'⟩]
      simp only [L', hab, ↓reduceIte, Finset.erase_eq_of_notMem hc₀b]
      have hb_pos : 1 ≤ G.degree b :=
        Finset.card_pos.mpr ⟨a, (mem_neighborFinset G b a).mpr hab.symm⟩
      have := hdeg b; omega
    exact hasListColoring_of_erase_singleton hc₀a
      (hasListColoring_of_connected_of_exists_degree_lt hconn'
        (degree_le_card_erase_list hdeg a c₀) ⟨⟨b, hab.ne'⟩, hb_lt⟩)
  · push Not at hdiff
    obtain ⟨v₀⟩ := hconn.nonempty
    have hL_const : ∀ v : V, L v = L v₀ := fun v ↦ by
      obtain ⟨p⟩ := hconn v v₀
      induction p with
      | nil => rfl
      | @cons x y z hxy q ih => exact (hdiff x y hxy).trans ih
    set d := (L v₀).card
    have hreg : G.IsRegularOfDegree d := fun v ↦ by rw [hdeg_eq v, hL_const v]
    rw [show L = fun _ ↦ L v₀ from funext hL_const]
    refine hasListColoring_of_colorable_of_const_list ?_
    change G.Colorable d
    rcases lt_trichotomy d 2 with hdlt | hd2 | hdgt
    · exfalso; apply hntop; rw [eq_top_iff]; intro u v huv
      obtain ⟨q, hq_len⟩ := hconn.exists_walk_length_eq_dist u v
      cases q with
      | nil => exact (huv rfl).elim
      | @cons _ b _ hab r =>
        cases r with
        | nil => exact hab
        | @cons _ c _ hbc r' =>
          exfalso
          have huc : u ≠ c := fun h ↦ by
            have hle : G.dist u v ≤ r'.length := h ▸ dist_le r'
            simp only [Walk.length_cons] at hq_len; omega
          have hsub : ({u, c} : Finset V) ⊆ G.neighborFinset b := fun z hz ↦
            (Finset.mem_insert.mp hz).elim
              (fun hzu ↦ (mem_neighborFinset G b z).mpr (hzu ▸ hab.symm))
              (fun hz' ↦ (mem_neighborFinset G b z).mpr (Finset.mem_singleton.mp hz' ▸ hbc))
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair huc, card_neighborFinset_eq_degree, hreg b] at hle; omega
    · rw [hd2] at hreg ⊢
      obtain ⟨h3, ⟨e⟩⟩ :=
        nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn hreg
      have heven : Even (Fintype.card V) := Nat.not_odd_iff_even.mp fun hodd ↦
        hnodd ⟨Fintype.card V, h3, hodd, ⟨e⟩⟩
      refine colorable_two_of_forall_degree_le_two_of_even_twoRegular (fun v ↦ (hreg v).le)
        fun C _ ↦ ?_
      have hsupp : C.supp = Set.univ := Set.eq_univ_of_forall fun x ↦
        let ⟨y, hy⟩ := C.nonempty_supp; (ConnectedComponent.eq.mpr (hconn x y)).trans hy
      simpa [hsupp] using heven
    · have hcf : G.CliqueFree (d + 1) := fun s hs ↦ hntop <| by
        have hs_univ : s = Finset.univ := by
          by_contra hne
          obtain ⟨w, hw⟩ : ∃ w : V, w ∉ s := by
            by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hs.card_eq]; omega : 0 < s.card)
          obtain ⟨p⟩ := hconn u w
          obtain ⟨x, hxS, y, hyS, hxy⟩ :=
            exists_adj_mem_notMem_of_walk (S := (s : Set V)) p hu hw
          have hsub : insert y (s.erase x) ⊆ G.neighborFinset x := fun z hz ↦
            (Finset.mem_insert.mp hz).elim
              (fun hzy ↦ (mem_neighborFinset G x z).mpr (hzy ▸ hxy))
              (fun hz' ↦ (mem_neighborFinset G x z).mpr
                (hs.isClique hxS (Finset.mem_of_mem_erase hz') (Finset.mem_erase.mp hz').1.symm))
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (fun h ↦ hyS (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hxS, hs.card_eq, card_neighborFinset_eq_degree, hreg x] at hle
          omega
        exact eq_top_iff.mpr fun u v huv ↦
          hs.isClique (hs_univ ▸ Finset.mem_univ u) (hs_univ ▸ Finset.mem_univ v) huv
      exact colorable_of_forall_degree_le_of_cliqueFree (by omega) (fun v ↦ (hreg v).le) hcf

end DegreeChoosability

/-! ### 4. Gallai's Theorem on the Low-Degree Subgraph of a Vertex-Critical Graph -/

section GallaiTheorem

variable {V : Type*}

/-- **Gallai's Theorem (1963)**: in a finite `k`-vertex-critical graph `G`, the subgraph induced by
the vertices of degree `k - 1` is a Gallai forest (every block is either a clique or an odd
cycle). -/
theorem IsVertexCritical.isGallaiForest_induce_degree_eq_sub_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsVertexCritical k) :
    (G.induce {v : V | G.degree v = k - 1}).IsGallaiForest := by
  classical
  cases k with
  | zero =>
    have : IsEmpty V := isVertexCritical_zero_iff.mp hG
    exact fun _ hB ↦ isEmptyElim hB.nonempty.choose.val
  | succ m =>
    set S : Set V := {v : V | G.degree v = m}
    set H : SimpleGraph S := G.induce S
    change H.IsGallaiForest
    intro B hB
    by_contra hnot
    push Not at hnot
    obtain ⟨hncl, hnodd⟩ := hnot
    let B' : Set V := Subtype.val '' B
    have hB'c_ne : B'ᶜ ≠ Set.univ := fun huniv ↦
      let ⟨v, hv⟩ := hB.nonempty.image Subtype.val; (huniv ▸ Set.mem_univ v : v ∈ B'ᶜ) hv
    obtain ⟨C⟩ := hG.colorable_induce_of_ne_univ hB'c_ne
    let L : B → Finset (Fin m) := fun x ↦
      Finset.univ \ (((G.neighborFinset x.val.val).filter (· ∉ B')).attach.image fun y ↦
        C ⟨y.val, (Finset.mem_filter.mp y.property).2⟩)
    have hdeg_le : ∀ x : B, (H.induce B).degree x ≤ (L x).card := fun x ↦ by
      let N_out : Finset V := (G.neighborFinset x.val.val).filter (· ∉ B')
      let N_in : Finset V := (G.neighborFinset x.val.val).filter (· ∈ B')
      have hcard_split : N_in.card + N_out.card = m := by
        have := Finset.card_filter_add_card_filter_not (s := G.neighborFinset x.val.val) (· ∈ B')
        rw [card_neighborFinset_eq_degree, x.val.property] at this; exact this
      have hcard_in : (H.induce B).degree x = N_in.card := by
        let emb : B ↪ V :=
          ⟨fun y : B ↦ y.val.val, Subtype.val_injective.comp Subtype.val_injective⟩
        have hmap : ((H.induce B).neighborFinset x).map emb = N_in := by
          ext w
          simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, mem_neighborFinset, N_in,
            Finset.mem_filter, Subtype.exists]
          constructor
          · rintro ⟨a, haS, haB, hxa, rfl⟩
            exact ⟨hxa, ⟨⟨a, haS⟩, haB, rfl⟩⟩
          · rintro ⟨hxw, ⟨⟨a, haS⟩, haB, rfl⟩⟩
            exact ⟨a, haS, haB, hxw, rfl⟩
        rw [← card_neighborFinset_eq_degree, ← Finset.card_map emb, hmap]
      have hused_le : (N_out.attach.image
            fun y ↦ C ⟨y.val, (Finset.mem_filter.mp y.property).2⟩).card ≤ N_out.card :=
        (Finset.card_image_le).trans (by rw [Finset.card_attach])
      have hcard_L : (L x).card =
          m - (N_out.attach.image fun y ↦ C ⟨y.val, (Finset.mem_filter.mp y.property).2⟩).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hntop : H.induce B ≠ ⊤ := fun htop ↦ hncl fun x hx y hy hxy ↦
      show (H.induce B).Adj ⟨x, hx⟩ ⟨y, hy⟩ by
        rw [htop]; exact fun h ↦ hxy (congrArg Subtype.val h)
    obtain ⟨C_B, hCB⟩ := hasListColoring_of_connected_of_not_isCutVertex
      hB.connected hB.not_isCutVertex hntop hnodd hdeg_le
    have hB'_sub_S : ∀ v ∈ B', v ∈ S := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hmem_B : ∀ (v : V) (hv : v ∈ B'), (⟨v, hB'_sub_S v hv⟩ : S) ∈ B := by
      rintro _ ⟨⟨_, _⟩, hwB, rfl⟩; exact hwB
    apply (isVertexCritical_succ_iff_colorable.mp hG).1
    refine ⟨Coloring.mk (fun v ↦ if hv : v ∈ B' then
        C_B ⟨⟨v, hB'_sub_S v hv⟩, hmem_B v hv⟩ else C ⟨v, hv⟩) ?_⟩
    intro u v huv
    by_cases hu : u ∈ B' <;> by_cases hv : v ∈ B'
    · simp only [hu, hv, ↓reduceDIte]; exact C_B.valid huv
    · simp only [hu, hv, ↓reduceDIte]
      have hCu := hCB ⟨⟨u, hB'_sub_S u hu⟩, hmem_B u hu⟩
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_filter, mem_neighborFinset,
        not_exists] at hCu
      exact fun heq ↦ hCu v ⟨huv, hv⟩ heq.symm
    · simp only [hu, hv, ↓reduceDIte]
      have hCv := hCB ⟨⟨v, hB'_sub_S v hv⟩, hmem_B v hv⟩
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_filter, mem_neighborFinset,
        not_exists] at hCv
      exact fun heq ↦ hCv u ⟨huv.symm, hu⟩ heq
    · simp only [hu, hv, ↓reduceDIte]; exact C.valid huv

end GallaiTheorem

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Every nonempty complete graph `⊤` is a Gallai tree. -/
theorem isGallaiTree_top {V : Type*} [Nonempty V] : (⊤ : SimpleGraph V).IsGallaiTree :=
  ⟨connected_top, fun _ _ ↦ Or.inl fun _ _ _ _ huv ↦ huv⟩

/-- Positive witness: `cycleGraph 5` is an odd cycle. -/
theorem isOddCycle_cycleGraph_five : (cycleGraph 5).IsOddCycle :=
  isOddCycle_cycleGraph (by decide) ⟨2, rfl⟩

/-- Negative witness: `cycleGraph 4` is not an odd cycle. -/
theorem not_isOddCycle_cycleGraph_four : ¬ (cycleGraph 4).IsOddCycle := fun h ↦ by
  obtain ⟨_, r, hr⟩ := h.card_odd_and_three_le
  simp only [Fintype.card_fin] at hr; omega

/-- Positive witness: `cycleGraph 5` is a Gallai tree. -/
theorem isGallaiTree_cycleGraph_five : (cycleGraph 5).IsGallaiTree := by
  refine ⟨connected_cycleGraph_add_one, fun B hB ↦ Or.inr ?_⟩
  rw [(isBlock_cycleGraph_iff (by decide)).mp hB]
  exact ((cycleGraph 5).induceUnivIso.isOddCycle_iff).mpr isOddCycle_cycleGraph_five

/-- Negative witness: `cycleGraph 4` is not a Gallai forest (its unique block `Set.univ` is
neither a clique nor an odd cycle). -/
theorem not_isGallaiForest_cycleGraph_four : ¬ (cycleGraph 4).IsGallaiForest := fun h ↦ by
  have hB : (cycleGraph 4).IsBlock Set.univ := (isBlock_cycleGraph_iff (by decide)).mpr rfl
  rcases h Set.univ hB with hcl | hodd
  · exact (by decide : ¬ (cycleGraph 4).Adj 0 2)
      (hcl (Set.mem_univ (0 : Fin 4)) (Set.mem_univ (2 : Fin 4)) (by decide))
  · exact not_isOddCycle_cycleGraph_four (((cycleGraph 4).induceUnivIso.isOddCycle_iff).mp hodd)

/-- Negative witness: `diamondGraph` is not a Gallai forest (it has no cut vertex, so `Set.univ`
is its unique block, which is neither a clique nor an odd cycle). -/
theorem not_isGallaiForest_diamondGraph : ¬ diamondGraph.IsGallaiForest := fun h ↦ by
  have hconn : diamondGraph.Connected := Connected.mk fun x y ↦ by
    have h1 : ∀ z : Fin 4, diamondGraph.Reachable 1 z := fun z ↦ by
      fin_cases z <;> first | exact Reachable.refl 1 | exact Adj.reachable (by decide)
    exact (h1 x).symm.trans (h1 y)
  have hcut : ∀ v : Fin 4, ¬ diamondGraph.IsCutVertex v := fun v ↦ by
    apply not_isCutVertex_of_preconnected_induce_compl
    intro a b
    have hmid : ∀ (w : Fin 4), ∃ c : ({w}ᶜ : Set (Fin 4)),
        ∀ x : ({w}ᶜ : Set (Fin 4)),
          (diamondGraph.induce ({w}ᶜ : Set (Fin 4))).Reachable c x := fun w ↦ by
      fin_cases w
      · exact ⟨⟨1, by decide⟩, fun x ↦ by
          fin_cases x <;> first | exact Reachable.refl _ | exact Adj.reachable (by decide)⟩
      · exact ⟨⟨2, by decide⟩, fun x ↦ by
          fin_cases x <;> first | exact Reachable.refl _ | exact Adj.reachable (by decide)⟩
      · exact ⟨⟨1, by decide⟩, fun x ↦ by
          fin_cases x <;> first | exact Reachable.refl _ | exact Adj.reachable (by decide)⟩
      · exact ⟨⟨1, by decide⟩, fun x ↦ by
          fin_cases x <;> first | exact Reachable.refl _ | exact Adj.reachable (by decide)⟩
    obtain ⟨c, hc⟩ := hmid v
    exact (hc a).symm.trans (hc b)
  have hB : diamondGraph.IsBlock Set.univ := isBlock_univ_of_forall_not_isCutVertex hconn hcut
  rcases h Set.univ hB with hcl | hodd
  · exact not_adj_diamondGraph_zero_three
      (hcl (Set.mem_univ (0 : Fin 4)) (Set.mem_univ (3 : Fin 4)) (by decide))
  · have hodd' := (diamondGraph.induceUnivIso.isOddCycle_iff).mp hodd
    obtain ⟨_, r, hr⟩ := hodd'.card_odd_and_three_le
    simp only [Fintype.card_fin] at hr; omega

/-- Positive witness for `SimpleGraph.HasListColoring` on `⊤ : SimpleGraph (Fin 2)`. -/
theorem hasListColoring_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).HasListColoring (fun i : Fin 2 ↦ ({i.val} : Finset ℕ)) :=
  ⟨Coloring.mk (fun i ↦ i.val) fun h ↦ Fin.val_injective.ne h,
    fun _ ↦ Finset.mem_singleton_self _⟩

/-- Negative witness for `SimpleGraph.HasListColoring` on `⊤ : SimpleGraph (Fin 2)`. -/
theorem not_hasListColoring_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).HasListColoring (fun _ : Fin 2 ↦ ({0} : Finset ℕ)) := by
  rintro ⟨c, hc⟩
  exact c.valid (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
    ((Finset.mem_singleton.mp (hc 0)).trans (Finset.mem_singleton.mp (hc 1)).symm)

end Witnesses

end SimpleGraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section Component

variable {V : Type*}

/-- Connected components of a Gallai forest are Gallai forests. -/
theorem isGallaiForest_induce_of_connectedComponent {G : SimpleGraph V}
    (hgal : G.IsGallaiForest) (C : G.ConnectedComponent) :
    (G.induce C.supp).IsGallaiForest := by
  classical
  intro B hB
  let B' : Set V := Subtype.val '' B
  have hB'_sub : B' ⊆ C.supp := fun x ⟨y, _, hyx⟩ ↦ hyx ▸ y.property
  let e₀ : G.induce B' ≃g (G.induce C.supp).induce B :=
    { toFun := fun x ↦ ⟨⟨x.val, hB'_sub x.property⟩, by
        rcases x.property with ⟨y, hy, hyx⟩
        convert hy using 1
        exact Subtype.ext hyx.symm⟩
      invFun := fun y ↦ ⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hconn' : (G.induce B').Connected := e₀.connected_iff.mpr hB.connected
  have hcut' : ∀ v, ¬ (G.induce B').IsCutVertex v := fun v hv ↦
    hB.not_isCutVertex (e₀ v) ((e₀.isCutVertex_iff (v := v)).mpr hv)
  obtain ⟨B'', hB'', hB'B''⟩ := exists_isBlock_superset hconn' hcut'
  obtain ⟨b₀, hb₀⟩ := hB.nonempty
  have hB''_sub : B'' ⊆ C.supp := fun x hx ↦ by
    obtain ⟨p⟩ := hB''.connected ⟨x, hx⟩ ⟨b₀.val, hB'B'' ⟨b₀, hb₀, rfl⟩⟩
    exact (ConnectedComponent.eq.mpr ⟨p.map (Embedding.induce B'').toHom⟩).trans b₀.property
  let B₁ : Set C.supp := {y : C.supp | y.val ∈ B''}
  let e₁ : (G.induce C.supp).induce B₁ ≃g G.induce B'' :=
    { toFun := fun y ↦ ⟨y.val.val, y.property⟩
      invFun := fun x ↦ ⟨⟨x.val, hB''_sub x.property⟩, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hB_eq : B = B₁ := hB.eq_of_subset (e₁.connected_iff.mpr hB''.connected)
    (fun v hv ↦ hB''.not_isCutVertex (e₁ v) ((e₁.isCutVertex_iff (v := v)).mpr hv))
    (fun y hy ↦ hB'B'' ⟨y, hy, rfl⟩)
  let e₂ : (G.induce C.supp).induce B ≃g G.induce B'' :=
    { toFun := fun y ↦ ⟨y.val.val, hB'B'' ⟨y, y.property, rfl⟩⟩
      invFun := fun x ↦ ⟨⟨x.val, hB''_sub x.property⟩, hB_eq ▸ x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rcases hgal B'' hB'' with hcl | hodd
  · exact Or.inl fun x hx y hy hxy ↦
      hcl (hB'B'' ⟨x, hx, rfl⟩) (hB'B'' ⟨y, hy, rfl⟩) (Subtype.val_injective.ne hxy)
  · exact Or.inr (e₂.isOddCycle_iff.mpr hodd)

end Component

end PaperLib.SimpleGraph
