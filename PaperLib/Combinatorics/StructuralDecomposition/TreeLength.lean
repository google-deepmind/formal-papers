module

public import PaperLib.Combinatorics.StructuralDecomposition.TreeMedian
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Outer and Inner Diameter-Width (Tree-Length) of Tree Decompositions

This module develops bounded-diameter tree decompositions (known as *tree-length* in algorithmic
graph theory and *outer/inner diameter-width* in Berger–Seymour) over arbitrary, possibly infinite
simple graphs `G : SimpleGraph V` (`V : Type u`), building on `TreeMedian`:

1. **Outer and inner diameter of tree decompositions and diameter-widths (`odw`, `idw`)**:
   - `SimpleGraph.outerDiameter` and `SimpleGraph.innerDiameter` in `ℕ∞`.
   - `SimpleGraph.HasOuterDiameterWidthLe`, `SimpleGraph.HasInnerDiameterWidthLe` (canonical
     `Type u` index trees, equivalent to arbitrary-universe existence via
     `HasOuterDiameterWidthLe.of_any_universe` / `HasInnerDiameterWidthLe.of_any_universe`), and
     `ℕ∞`-valued `SimpleGraph.odw` and `SimpleGraph.idw`.
2. **Comparison, invariance, connected components, and disjoint sums**:
   - `SimpleGraph.outerDiameter_le_innerDiameter`, `SimpleGraph.odw_le_idw`,
     `SimpleGraph.idw_le_ediam`, `SimpleGraph.odw_le_ediam`, graph isomorphism invariance
     (`SimpleGraph.Iso.odw_eq`, `SimpleGraph.Iso.idw_eq`), and isometric pullback
     (`SimpleGraph.HasOuterDiameterWidthLe.of_isometric_embedding`).
   - Exact reduction to connected components via central-hub tree gluing
     (`SimpleGraph.hasOuterDiameterWidthLe_iff_forall_connectedComponent`,
     `SimpleGraph.odw_eq_iSup_connectedComponent`,
     `SimpleGraph.hasInnerDiameterWidthLe_iff_forall_connectedComponent`,
     `SimpleGraph.idw_eq_iSup_connectedComponent`) and disjoint-sum laws (`SimpleGraph.odw_sum`,
     `SimpleGraph.idw_sum`).
3. **Exact characterizations and concrete separation witnesses**:
   - Exact characterizations on edgeless graphs `⊥` (`0`), nontrivial complete graphs `⊤` (`1`),
     trees (`≤ 1`, and `= 1` when nontrivial), and finite chordal graphs (`≤ 1`, `iff IsChordal`).
   - Concrete separation witnesses on `cycleGraph 4` (`odw = 2`) and `cycleGraph 6`
     (`odw = 2 < 3 = idw`).

## Main declarations

* `SimpleGraph.outerDiameter`, `SimpleGraph.innerDiameter`,
  `SimpleGraph.HasOuterDiameterWidthLe`, `SimpleGraph.HasInnerDiameterWidthLe`,
  `SimpleGraph.odw`, `SimpleGraph.idw`
* `SimpleGraph.odw_le_idw`, `SimpleGraph.odw_eq_zero_iff`, `SimpleGraph.idw_eq_zero_iff`,
  `SimpleGraph.odw_top`, `SimpleGraph.idw_top`,
  `SimpleGraph.IsTree.odw_le_one`, `SimpleGraph.IsTree.idw_le_one`,
  `SimpleGraph.IsChordal.idw_le_one`, `SimpleGraph.odw_le_one_iff_isChordal`,
  `SimpleGraph.idw_le_one_iff_isChordal`
* `SimpleGraph.odw_eq_iSup_connectedComponent`, `SimpleGraph.idw_eq_iSup_connectedComponent`,
  `SimpleGraph.odw_sum`, `SimpleGraph.idw_sum`
* `SimpleGraph.odw_cycleGraph_four`, `SimpleGraph.odw_cycleGraph_six`,
  `SimpleGraph.idw_cycleGraph_six`, `SimpleGraph.three_le_idw_cycleGraph_six`,
  `SimpleGraph.exists_nontrivial_hasOuterDiameterWidthLe_and_not`,
  `SimpleGraph.exists_nontrivial_hasInnerDiameterWidthLe_and_not`

## References

* Eli Berger, Paul Seymour, *Bounded diameter tree-decompositions*, arXiv:2306.13282 (2023)
  (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace SimpleGraph

/-! ### 1. Outer and Inner Diameter-Width (`odw`, `idw`) and Basic API -/

section DiameterWidth

variable {V : Type u} {W : Type v}

/-- The *outer diameter* of a bag family `X : I → Set V` in a simple graph `G`, measuring the
supremum of extended graph distances `G.edist u v` across all `t : I` and `u, v ∈ X t`. -/
@[expose]
noncomputable def outerDiameter {I : Type*} (G : SimpleGraph V) (X : I → Set V) : ℕ∞ :=
  ⨆ (t : I) (u : X t) (v : X t), G.edist u.val v.val

/-- Definitional unfolding of `SimpleGraph.outerDiameter`. -/
theorem outerDiameter_def {I : Type*} (G : SimpleGraph V) (X : I → Set V) :
    G.outerDiameter X = ⨆ (t : I) (u : X t) (v : X t), G.edist u.val v.val := rfl

/-- `G.outerDiameter X ≤ d` if and only if `G.edist u v ≤ d` for every bag `X t` and
`u, v ∈ X t`. -/
theorem outerDiameter_le_iff {I : Type*} {G : SimpleGraph V} {X : I → Set V} {d : ℕ∞} :
    G.outerDiameter X ≤ d ↔ ∀ (t : I), ∀ u ∈ X t, ∀ v ∈ X t, G.edist u v ≤ d := by
  simp [outerDiameter, iSup_le_iff]

/-- The *inner diameter* of a bag family `X : I → Set V` in a simple graph `G`, measuring the
supremum of the extended diameters `(G.induce (X t)).ediam` of the induced bag subgraphs. -/
@[expose]
noncomputable def innerDiameter {I : Type*} (G : SimpleGraph V) (X : I → Set V) : ℕ∞ :=
  ⨆ t : I, (G.induce (X t)).ediam

/-- Definitional unfolding of `SimpleGraph.innerDiameter`. -/
theorem innerDiameter_def {I : Type*} (G : SimpleGraph V) (X : I → Set V) :
    G.innerDiameter X = ⨆ t : I, (G.induce (X t)).ediam := rfl

/-- `G.innerDiameter X ≤ d` if and only if `(G.induce (X t)).ediam ≤ d` for every bag `X t`. -/
theorem innerDiameter_le_iff {I : Type*} {G : SimpleGraph V} {X : I → Set V} {d : ℕ∞} :
    G.innerDiameter X ≤ d ↔ ∀ t : I, (G.induce (X t)).ediam ≤ d :=
  iSup_le_iff

/-- Every bag's distances in `G` are bounded by its induced distances in `G.induce (X t)`, so
`G.outerDiameter X ≤ G.innerDiameter X`. -/
theorem outerDiameter_le_innerDiameter {I : Type*} (G : SimpleGraph V) (X : I → Set V) :
    G.outerDiameter X ≤ G.innerDiameter X := by
  rw [outerDiameter_le_iff]
  intro t u hu v hv
  let ι : G.induce (X t) →g G := { toFun := Subtype.val, map_rel' := id }
  calc G.edist u v = G.edist (ι ⟨u, hu⟩) (ι ⟨v, hv⟩) := rfl
    _ ≤ (G.induce (X t)).edist ⟨u, hu⟩ ⟨v, hv⟩ := ι.edist_le ⟨u, hu⟩ ⟨v, hv⟩
    _ ≤ (G.induce (X t)).ediam := edist_le_ediam
    _ ≤ G.innerDiameter X := le_iSup (fun s : I ↦ (G.induce (X s)).ediam) t

/-- Precomposing a bag family `X : I → Set V` with any map `f : J → I` can only decrease its outer
diameter. -/
theorem outerDiameter_comp_le {I J : Type*} (G : SimpleGraph V) (X : I → Set V) (f : J → I) :
    G.outerDiameter (X ∘ f) ≤ G.outerDiameter X := by
  rw [outerDiameter_le_iff]
  exact fun j u hu v hv ↦ le_iSup_of_le (f j) (le_iSup_of_le ⟨u, hu⟩ (le_iSup_of_le ⟨v, hv⟩ le_rfl))

/-- Precomposing a bag family `X : I → Set V` with any map `f : J → I` can only decrease its inner
diameter. -/
theorem innerDiameter_comp_le {I J : Type*} (G : SimpleGraph V) (X : I → Set V) (f : J → I) :
    G.innerDiameter (X ∘ f) ≤ G.innerDiameter X := by
  rw [innerDiameter_le_iff]
  exact fun j ↦ le_iSup (fun t : I ↦ (G.induce (X t)).ediam) (f j)

/-- `G.HasOuterDiameterWidthLe d` asserts that `G : SimpleGraph V` (`V : Type u`) admits a tree
decomposition `(T, X)` over a `Type u` index tree `T : SimpleGraph I` with
`G.outerDiameter X ≤ d`. -/
@[expose]
def HasOuterDiameterWidthLe (G : SimpleGraph V) (d : ℕ∞) : Prop :=
  ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
    G.IsTreeDecomposition T X ∧ G.outerDiameter X ≤ d

/-- Definitional unfolding of `SimpleGraph.HasOuterDiameterWidthLe`. -/
theorem hasOuterDiameterWidthLe_def (G : SimpleGraph V) (d : ℕ∞) :
    G.HasOuterDiameterWidthLe d =
      ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
        G.IsTreeDecomposition T X ∧ G.outerDiameter X ≤ d := rfl

/-- Characterization of `SimpleGraph.HasOuterDiameterWidthLe`. -/
theorem hasOuterDiameterWidthLe_iff {G : SimpleGraph V} {d : ℕ∞} :
    G.HasOuterDiameterWidthLe d ↔
      ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
        G.IsTreeDecomposition T X ∧ G.outerDiameter X ≤ d := Iff.rfl

/-- Any tree decomposition `(T, X)` over an arbitrary universe `I : Type v` with
`G.outerDiameter X ≤ d` witnesses `G.HasOuterDiameterWidthLe d` via `exists_small_index`. -/
theorem HasOuterDiameterWidthLe.of_any_universe {I : Type v} {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {d : ℕ∞} (hTD : G.IsTreeDecomposition T X)
    (hd : G.outerDiameter X ≤ d) : G.HasOuterDiameterWidthLe d := by
  obtain ⟨J, T', f, hTD'⟩ := hTD.exists_small_index
  exact ⟨J, T', X ∘ f, hTD', (G.outerDiameter_comp_le X f).trans hd⟩

/-- Monotonicity of `HasOuterDiameterWidthLe` in the bound `d`. -/
theorem HasOuterDiameterWidthLe.mono {G : SimpleGraph V} {d₁ d₂ : ℕ∞}
    (h : G.HasOuterDiameterWidthLe d₁) (hle : d₁ ≤ d₂) : G.HasOuterDiameterWidthLe d₂ :=
  let ⟨I, T, X, hTD, hd⟩ := h; ⟨I, T, X, hTD, hd.trans hle⟩

/-- Every graph trivially satisfies `G.HasOuterDiameterWidthLe ⊤` via the single-bag
decomposition. -/
theorem hasOuterDiameterWidthLe_top (G : SimpleGraph V) : G.HasOuterDiameterWidthLe ⊤ :=
  HasOuterDiameterWidthLe.of_any_universe G.isTreeDecomposition_trivial le_top

/-- `G.HasInnerDiameterWidthLe d` asserts that `G : SimpleGraph V` (`V : Type u`) admits a tree
decomposition `(T, X)` over a `Type u` index tree `T : SimpleGraph I` with
`G.innerDiameter X ≤ d`. -/
@[expose]
def HasInnerDiameterWidthLe (G : SimpleGraph V) (d : ℕ∞) : Prop :=
  ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
    G.IsTreeDecomposition T X ∧ G.innerDiameter X ≤ d

/-- Definitional unfolding of `SimpleGraph.HasInnerDiameterWidthLe`. -/
theorem hasInnerDiameterWidthLe_def (G : SimpleGraph V) (d : ℕ∞) :
    G.HasInnerDiameterWidthLe d =
      ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
        G.IsTreeDecomposition T X ∧ G.innerDiameter X ≤ d := rfl

/-- Characterization of `SimpleGraph.HasInnerDiameterWidthLe`. -/
theorem hasInnerDiameterWidthLe_iff {G : SimpleGraph V} {d : ℕ∞} :
    G.HasInnerDiameterWidthLe d ↔
      ∃ (I : Type u) (T : SimpleGraph I) (X : I → Set V),
        G.IsTreeDecomposition T X ∧ G.innerDiameter X ≤ d := Iff.rfl

/-- Any tree decomposition `(T, X)` over an arbitrary universe `I : Type v` with
`G.innerDiameter X ≤ d` witnesses `G.HasInnerDiameterWidthLe d` via `exists_small_index`. -/
theorem HasInnerDiameterWidthLe.of_any_universe {I : Type v} {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {d : ℕ∞} (hTD : G.IsTreeDecomposition T X)
    (hd : G.innerDiameter X ≤ d) : G.HasInnerDiameterWidthLe d := by
  obtain ⟨J, T', f, hTD'⟩ := hTD.exists_small_index
  exact ⟨J, T', X ∘ f, hTD', (G.innerDiameter_comp_le X f).trans hd⟩

/-- Monotonicity of `HasInnerDiameterWidthLe` in the bound `d`. -/
theorem HasInnerDiameterWidthLe.mono {G : SimpleGraph V} {d₁ d₂ : ℕ∞}
    (h : G.HasInnerDiameterWidthLe d₁) (hle : d₁ ≤ d₂) : G.HasInnerDiameterWidthLe d₂ :=
  let ⟨I, T, X, hTD, hd⟩ := h; ⟨I, T, X, hTD, hd.trans hle⟩

/-- Every graph trivially satisfies `G.HasInnerDiameterWidthLe ⊤` via the single-bag
decomposition. -/
theorem hasInnerDiameterWidthLe_top (G : SimpleGraph V) : G.HasInnerDiameterWidthLe ⊤ :=
  HasInnerDiameterWidthLe.of_any_universe G.isTreeDecomposition_trivial le_top

/-- Inner diameter-width at most `d` implies outer diameter-width at most `d`. -/
theorem HasInnerDiameterWidthLe.hasOuterDiameterWidthLe {G : SimpleGraph V} {d : ℕ∞}
    (h : G.HasInnerDiameterWidthLe d) : G.HasOuterDiameterWidthLe d :=
  let ⟨I, T, X, hTD, hd⟩ := h; ⟨I, T, X, hTD, (G.outerDiameter_le_innerDiameter X).trans hd⟩

private lemma Iso.isTreeDecomposition_image {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {I : Type*} (f : G₁ ≃g G₂) {T : SimpleGraph I} {X : I → Set V}
    (hTD : G₁.IsTreeDecomposition T X) : G₂.IsTreeDecomposition T (fun t ↦ f '' X t) := by
  refine ⟨hTD.isTree, ?_, ?_, ?_⟩
  · ext w; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex (f.symm w)
    exact ⟨t, f.symm w, ht, f.apply_symm_apply w⟩
  · intro u v hadj
    obtain ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj (f.symm.map_adj_iff.mpr hadj)
    exact ⟨t, ⟨f.symm u, hu, f.apply_symm_apply u⟩, ⟨f.symm v, hv, f.apply_symm_apply v⟩⟩
  · intro w
    have hset : {t : I | w ∈ f '' X t} = {t : I | f.symm w ∈ X t} := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun ⟨x, hx, hfx⟩ ↦ ?_, fun h ↦ ⟨f.symm w, h, f.apply_symm_apply w⟩⟩
      rw [← hfx, f.symm_apply_apply]; exact hx
    change (T.induce {t : I | w ∈ f '' X t}).Preconnected
    rw [hset]; exact hTD.preconnected_fiber (f.symm w)

private lemma Iso.hasOuterDiameterWidthLe_imp {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : G₁ ≃g G₂) {d : ℕ∞} (h : G₁.HasOuterDiameterWidthLe d) : G₂.HasOuterDiameterWidthLe d := by
  obtain ⟨I, T, X, hTD, hd⟩ := h
  refine HasOuterDiameterWidthLe.of_any_universe (Iso.isTreeDecomposition_image f hTD) ?_
  rw [outerDiameter_le_iff]
  rintro t _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  rw [f.edist_eq]; exact (outerDiameter_le_iff.mp hd) t u hu v hv

/-- Graph isomorphism invariance of `HasOuterDiameterWidthLe`. -/
theorem Iso.hasOuterDiameterWidthLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {d : ℕ∞} : G.HasOuterDiameterWidthLe d ↔ H.HasOuterDiameterWidthLe d :=
  ⟨Iso.hasOuterDiameterWidthLe_imp e, Iso.hasOuterDiameterWidthLe_imp e.symm⟩

private lemma Iso.hasInnerDiameterWidthLe_imp {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : G₁ ≃g G₂) {d : ℕ∞} (h : G₁.HasInnerDiameterWidthLe d) : G₂.HasInnerDiameterWidthLe d := by
  obtain ⟨I, T, X, hTD, hd⟩ := h
  refine HasInnerDiameterWidthLe.of_any_universe (Iso.isTreeDecomposition_image f hTD) ?_
  rw [innerDiameter_le_iff]; intro t
  let isoSub : G₁.induce (X t) ≃g G₂.induce (f '' X t) :=
    { toEquiv := Equiv.Set.image f.toEquiv (X t) f.injective
      map_rel_iff' := fun {a b} ↦ f.map_rel_iff }
  rw [ediam_le_iff]; intro u v
  have hed : (G₂.induce (f '' X t)).edist u v =
      (G₁.induce (X t)).edist (isoSub.symm u) (isoSub.symm v) := by
    rw [← isoSub.edist_eq (isoSub.symm u) (isoSub.symm v), isoSub.apply_symm_apply,
      isoSub.apply_symm_apply]
  change (G₂.induce (f '' X t)).edist u v ≤ d
  rw [hed]; exact edist_le_ediam.trans ((innerDiameter_le_iff.mp hd) t)

/-- Graph isomorphism invariance of `HasInnerDiameterWidthLe`. -/
theorem Iso.hasInnerDiameterWidthLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {d : ℕ∞} : G.HasInnerDiameterWidthLe d ↔ H.HasInnerDiameterWidthLe d :=
  ⟨Iso.hasInnerDiameterWidthLe_imp e, Iso.hasInnerDiameterWidthLe_imp e.symm⟩

/-- Isometric graph embeddings pull back `HasOuterDiameterWidthLe`. -/
theorem HasOuterDiameterWidthLe.of_isometric_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) (hiso : ∀ u v : W, H.edist u v = G.edist (f u) (f v)) {d : ℕ∞}
    (h : G.HasOuterDiameterWidthLe d) : H.HasOuterDiameterWidthLe d := by
  obtain ⟨I, T, X, hTD, hd⟩ := h
  refine HasOuterDiameterWidthLe.of_any_universe (hTD.comap_embedding f) ?_
  rw [outerDiameter_le_iff]; intro t u hu v hv
  rw [hiso u v]; exact (outerDiameter_le_iff.mp hd) t (f u) hu (f v) hv

/-- The *outer diameter-width* (or *tree-length*) `G.odw : ℕ∞` of `G`, defined as the infimum of
`d : ℕ∞` such that `G.HasOuterDiameterWidthLe d`. -/
@[expose]
noncomputable def odw (G : SimpleGraph V) : ℕ∞ :=
  sInf {d : ℕ∞ | G.HasOuterDiameterWidthLe d}

/-- Definitional unfolding of `SimpleGraph.odw`. -/
theorem odw_def (G : SimpleGraph V) : G.odw = sInf {d : ℕ∞ | G.HasOuterDiameterWidthLe d} := rfl

/-- Every simple graph `G` achieves its outer diameter-width `G.odw`. -/
theorem hasOuterDiameterWidthLe_odw (G : SimpleGraph V) : G.HasOuterDiameterWidthLe G.odw :=
  csInf_mem (s := {d : ℕ∞ | G.HasOuterDiameterWidthLe d}) ⟨⊤, G.hasOuterDiameterWidthLe_top⟩

/-- `G.odw ≤ d` if and only if `G.HasOuterDiameterWidthLe d`. -/
@[simp, grind =]
theorem odw_le_iff {G : SimpleGraph V} {d : ℕ∞} :
    G.odw ≤ d ↔ G.HasOuterDiameterWidthLe d :=
  ⟨G.hasOuterDiameterWidthLe_odw.mono, fun hd ↦ sInf_le hd⟩

/-- The *inner diameter-width* `G.idw : ℕ∞` of `G`, defined as the infimum of `d : ℕ∞` such that
`G.HasInnerDiameterWidthLe d`. -/
@[expose]
noncomputable def idw (G : SimpleGraph V) : ℕ∞ :=
  sInf {d : ℕ∞ | G.HasInnerDiameterWidthLe d}

/-- Definitional unfolding of `SimpleGraph.idw`. -/
theorem idw_def (G : SimpleGraph V) : G.idw = sInf {d : ℕ∞ | G.HasInnerDiameterWidthLe d} := rfl

/-- Every simple graph `G` achieves its inner diameter-width `G.idw`. -/
theorem hasInnerDiameterWidthLe_idw (G : SimpleGraph V) : G.HasInnerDiameterWidthLe G.idw :=
  csInf_mem (s := {d : ℕ∞ | G.HasInnerDiameterWidthLe d}) ⟨⊤, G.hasInnerDiameterWidthLe_top⟩

/-- `G.idw ≤ d` if and only if `G.HasInnerDiameterWidthLe d`. -/
@[simp, grind =]
theorem idw_le_iff {G : SimpleGraph V} {d : ℕ∞} :
    G.idw ≤ d ↔ G.HasInnerDiameterWidthLe d :=
  ⟨G.hasInnerDiameterWidthLe_idw.mono, fun hd ↦ sInf_le hd⟩

/-- Outer diameter-width never exceeds inner diameter-width: `G.odw ≤ G.idw`. -/
theorem odw_le_idw (G : SimpleGraph V) : G.odw ≤ G.idw :=
  odw_le_iff.mpr G.hasInnerDiameterWidthLe_idw.hasOuterDiameterWidthLe

/-- Graph isomorphism invariance of `SimpleGraph.odw`. -/
theorem Iso.odw_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.odw = H.odw :=
  le_antisymm
    (odw_le_iff.mpr ((Iso.hasOuterDiameterWidthLe_iff e).mpr H.hasOuterDiameterWidthLe_odw))
    (odw_le_iff.mpr ((Iso.hasOuterDiameterWidthLe_iff e).mp G.hasOuterDiameterWidthLe_odw))

/-- Graph isomorphism invariance of `SimpleGraph.idw`. -/
theorem Iso.idw_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : G.idw = H.idw :=
  le_antisymm
    (idw_le_iff.mpr ((Iso.hasInnerDiameterWidthLe_iff e).mpr H.hasInnerDiameterWidthLe_idw))
    (idw_le_iff.mpr ((Iso.hasInnerDiameterWidthLe_iff e).mp G.hasInnerDiameterWidthLe_idw))

/-- Single-bag bound: `G.idw ≤ G.ediam` for every graph `G`. -/
theorem idw_le_ediam (G : SimpleGraph V) : G.idw ≤ G.ediam := by
  rw [idw_le_iff]
  refine HasInnerDiameterWidthLe.of_any_universe G.isTreeDecomposition_trivial ?_
  rw [innerDiameter_le_iff]; intro _
  let isoUniv : G.induce (Set.univ : Set V) ≃g G :=
    { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
  rw [ediam_le_iff]; intro u v; rw [← isoUniv.edist_eq u v]; exact edist_le_ediam

/-- Single-bag bound: `G.odw ≤ G.ediam` for every graph `G`. -/
theorem odw_le_ediam (G : SimpleGraph V) : G.odw ≤ G.ediam :=
  G.odw_le_idw.trans G.idw_le_ediam

end DiameterWidth

/-! ### 2. Connected Components, Disjoint Sums, and Exact Width Characterizations -/

section ComponentsAndSums

variable {V : Type u} {W : Type v}

private def starGlueGraph {κ : Type*} {I : κ → Type*} (T : ∀ c, SimpleGraph (I c))
    (r : ∀ c, I c) : SimpleGraph (Option (Σ c : κ, I c)) where
  Adj
    | some ⟨c₁, t₁⟩, some ⟨c₂, t₂⟩ => ∃ hc : c₁ = c₂, (T c₂).Adj (hc ▸ t₁) t₂
    | some ⟨c, t⟩, none => t = r c
    | none, some ⟨c, t⟩ => t = r c
    | none, none => False
  symm := ⟨fun a b ↦ by
    rcases a with _ | ⟨c₁, t₁⟩ <;> rcases b with _ | ⟨c₂, t₂⟩
    · exact False.elim
    · exact id
    · exact id
    · rintro ⟨rfl, hadj⟩; exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨fun a ↦ by rcases a with _ | ⟨c, t⟩ <;> simp⟩

private lemma starGlueGraph_no_cross {κ : Type*} {I : κ → Type*} {T : ∀ c, SimpleGraph (I c)}
    {r : ∀ c, I c} {a b : Option (Σ c, I c)} (w : (starGlueGraph T r).Walk a b)
    (hnw : none ∉ w.support) {x y : Σ c, I c} (ha : a = some x) (hb : b = some y) :
    x.1 = y.1 := by
  induction w generalizing x with
  | nil => exact congrArg Sigma.fst (Option.some.inj (ha.symm.trans hb))
  | @cons u v z hadj w' ih =>
    subst ha
    rcases v with _ | v'
    · exact (hnw (List.mem_cons_of_mem _ w'.start_mem_support)).elim
    · obtain ⟨hc, _⟩ := hadj
      exact hc.trans (ih (fun hm ↦ hnw (List.mem_cons_of_mem _ hm)) rfl hb)

private lemma starGlueGraph_cyc_from_none {κ : Type*} {I : κ → Type*}
    {T : ∀ c, SimpleGraph (I c)} {r : ∀ c, I c} :
    ∀ (c' : (starGlueGraph T r).Walk none none), c'.IsCycle → False
  | .nil, hc' => False.elim (hc'.not_nil .nil)
  | .cons (v := b1) hadj p1, hc' => by
    classical
    rcases b1 with _ | ⟨c₁, t₁⟩
    · exact False.elim hadj
    · have ht1 : t₁ = r c₁ := hadj
      subst ht1
      have hp_path : p1.IsPath := by
        have h := hc'.isPath_tail
        simpa using h
      have hpen_adj := (Walk.cons hadj p1).adj_penultimate hc'.not_nil
      have hne_pen : (Walk.cons hadj p1).snd ≠ (Walk.cons hadj p1).penultimate :=
        hc'.snd_ne_penultimate
      have hsnd : (Walk.cons hadj p1).snd = some ⟨c₁, r c₁⟩ := by
        simp [Walk.snd]
      rw [hsnd] at hne_pen
      let pen := (Walk.cons hadj p1).penultimate
      change (starGlueGraph T r).Adj pen none at hpen_adj
      have hpen_mem_full : pen ∈ (Walk.cons hadj p1).support :=
        (Walk.cons hadj p1).getVert_mem_support _
      have hpen_mem : pen ∈ p1.support := by
        rw [Walk.support_cons] at hpen_mem_full
        rcases List.mem_cons.mp hpen_mem_full with hno | hmem
        · rw [hno] at hpen_adj; exact False.elim hpen_adj
        · exact hmem
      rcases hpen : pen with _ | ⟨c₂, t₂⟩
      · rw [hpen] at hpen_adj; exact False.elim hpen_adj
      · rw [hpen] at hpen_adj
        have ht2 : t₂ = r c₂ := hpen_adj
        subst ht2
        let w_mid := p1.takeUntil (some ⟨c₂, r c₂⟩) (hpen ▸ hpen_mem)
        have hnw_mid : none ∉ w_mid.support :=
          Walk.endpoint_notMem_support_takeUntil hp_path (hpen ▸ hpen_mem) (by simp)
        have hc12 : c₁ = c₂ := starGlueGraph_no_cross w_mid hnw_mid rfl rfl
        subst hc12
        exact hne_pen hpen.symm

private lemma isTree_starGlueGraph {κ : Type*} {I : κ → Type*} {T : ∀ c, SimpleGraph (I c)}
    (hT : ∀ c, (T c).IsTree) (r : ∀ c, I c) :
    (starGlueGraph T r).IsTree := by
  classical
  let G_star := starGlueGraph T r
  refine ⟨?_, ?_⟩
  · have to_none : ∀ a : Option (Σ c, I c), G_star.Reachable none a
      | none => .refl _
      | some ⟨c, t⟩ =>
        let liftC : T c →g G_star := { toFun := fun s ↦ some ⟨c, s⟩, map_rel' := fun h ↦ ⟨rfl, h⟩ }
        (Adj.reachable (rfl : G_star.Adj none (some ⟨c, r c⟩))).trans
          (((hT c).connected (r c) t).map liftC)
    exact (connected_iff _).mpr ⟨fun a b ↦ (to_none a).symm.trans (to_none b), ⟨none⟩⟩
  · intro a c hc
    by_cases hnone : none ∈ c.support
    · exact starGlueGraph_cyc_from_none (c.rotate none hnone) (hc.rotate hnone)
    · rcases a with _ | ⟨c₀, t₀⟩
      · exact hnone c.start_mem_support
      · let S₀ : Set (Option (Σ c, I c)) := {z | ∃ t : I c₀, z = some ⟨c₀, t⟩}
        have hall : ∀ z ∈ c.support, z ∈ S₀ := fun z hz ↦ by
          let w := c.takeUntil z hz
          have hnw : none ∉ w.support := fun hm ↦
            hnone (c.support_takeUntil_subset_support hz hm)
          rcases z with _ | ⟨c₁, t₁⟩
          · exact (hnw w.end_mem_support).elim
          · have hc01 : c₀ = c₁ := starGlueGraph_no_cross w hnw rfl rfl
            subst hc01; exact ⟨t₁, rfl⟩
        let cS := c.induce S₀ hall
        have hcS : cS.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hall).symm ▸ hc)
        let proj : G_star.induce S₀ →g T c₀ :=
          { toFun := fun z ↦ z.property.choose
            map_rel' := fun {z₁ z₂} hadj ↦ by
              change G_star.Adj z₁.val z₂.val at hadj
              rw [z₁.property.choose_spec, z₂.property.choose_spec] at hadj
              obtain ⟨hc_eq, hadjT⟩ := hadj
              cases hc_eq; exact hadjT }
        have hproj_inj : Function.Injective proj := fun z₁ z₂ heq ↦ by
          apply Subtype.ext; rw [z₁.property.choose_spec, z₂.property.choose_spec]
          change z₁.property.choose = z₂.property.choose at heq; rw [heq]
        exact (hT c₀).isAcyclic (cS.map proj) (hcS.map hproj_inj)

private lemma subst_bag_mem {G : SimpleGraph V} {I : G.ConnectedComponent → Type*}
    {X : ∀ C, I C → Set C} {C C' : G.ConnectedComponent} (hC : C' = C)
    {t' : I C'} {v : V} {hvC : v ∈ C} {hvC' : v ∈ C'}
    (hvt : ⟨v, hvC'⟩ ∈ X C' t') :
    ∃ t : I C, (⟨C', t'⟩ : Σ D, I D) = ⟨C, t⟩ ∧ ⟨v, hvC⟩ ∈ X C t := by
  subst hC; exact ⟨t', rfl, hvt⟩

private lemma isTreeDecomposition_starGlue {G : SimpleGraph V}
    {I : G.ConnectedComponent → Type*} {T : ∀ C, SimpleGraph (I C)}
    {X : ∀ C, I C → Set C}
    (hTD : ∀ C : G.ConnectedComponent, C.toSimpleGraph.IsTreeDecomposition (T C) (X C)) :
    let r : ∀ C : G.ConnectedComponent, I C := fun C ↦ (hTD C).isTree.connected.nonempty.some
    G.IsTreeDecomposition (starGlueGraph T r)
      (fun | none => ∅ | some ⟨C, t⟩ => Subtype.val '' X C t) := by
  intro r
  let X_star : Option (Σ C : G.ConnectedComponent, I C) → Set V := fun
    | none => ∅ | some ⟨C, t⟩ => Subtype.val '' X C t
  refine ⟨isTree_starGlueGraph (fun C ↦ (hTD C).isTree) r, ?_, ?_, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let C := G.connectedComponentMk v
    have hvC : v ∈ C := ConnectedComponent.connectedComponentMk_mem
    obtain ⟨t, ht⟩ := (hTD C).exists_mem_of_vertex ⟨v, hvC⟩
    exact ⟨some ⟨C, t⟩, ⟨v, hvC⟩, ht, rfl⟩
  · intro u v hadj
    let C := G.connectedComponentMk u
    have huC : u ∈ C := ConnectedComponent.connectedComponentMk_mem
    have hvC : v ∈ C := C.mem_supp_of_adj_mem_supp huC hadj
    have hadjC : C.toSimpleGraph.Adj ⟨u, huC⟩ ⟨v, hvC⟩ := hadj
    obtain ⟨t, htu, htv⟩ := (hTD C).exists_bag_of_adj hadjC
    exact ⟨some ⟨C, t⟩, ⟨⟨u, huC⟩, htu, rfl⟩, ⟨⟨v, hvC⟩, htv, rfl⟩⟩
  · intro v
    let C := G.connectedComponentMk v
    have hvC : v ∈ C := ConnectedComponent.connectedComponentMk_mem
    have hmem_iff (o : Option (Σ D : G.ConnectedComponent, I D)) :
        v ∈ X_star o ↔ ∃ t : I C, o = some ⟨C, t⟩ ∧ ⟨v, hvC⟩ ∈ X C t := by
      rcases o with _ | ⟨C', t'⟩
      · simp [X_star]
      · simp only [X_star, Set.mem_image, Option.some.injEq]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨w, hwC'⟩, hwt', rfl⟩
          have hC_eq : C' = C := ((ConnectedComponent.mem_supp_iff C' w).mp hwC').symm
          obtain ⟨t, hpair, hvt⟩ := subst_bag_mem hC_eq (hvC := hvC) hwt'
          exact ⟨t, hpair, hvt⟩
        · rintro ⟨t, hpair, hvt⟩
          have hC_eq : C' = C := (congrArg Sigma.fst hpair)
          subst hC_eq
          obtain rfl : t' = t := eq_of_heq (Sigma.mk.inj_iff.mp hpair).2
          exact ⟨⟨v, hvC⟩, hvt, rfl⟩
    intro ⟨o₁, ho₁⟩ ⟨o₂, ho₂⟩
    obtain ⟨t₁, rfl, ht₁⟩ := (hmem_iff o₁).mp ho₁
    obtain ⟨t₂, rfl, ht₂⟩ := (hmem_iff o₂).mp ho₂
    obtain ⟨p⟩ := (hTD C).preconnected_fiber ⟨v, hvC⟩ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    let φ : (T C).induce {t | ⟨v, hvC⟩ ∈ X C t} →g
        (starGlueGraph T r).induce {o | v ∈ X_star o} :=
      { toFun := fun z ↦ ⟨some ⟨C, z.val⟩, (hmem_iff _).mpr ⟨z.val, rfl, z.property⟩⟩
        map_rel' := fun h ↦ ⟨rfl, h⟩ }
    exact ⟨p.map φ⟩

/-- In any connected component `C` of `G`, the extended distance in `C.toSimpleGraph` agrees with
the extended distance in `G`. -/
theorem ConnectedComponent.edist_toSimpleGraph {G : SimpleGraph V} (C : G.ConnectedComponent)
    (u v : C) : C.toSimpleGraph.edist u v = G.edist u.val v.val := by
  apply le_antisymm
  · obtain ⟨q, hq⟩ := (C.reachable_of_mem_supp u.property v.property).exists_walk_length_eq_edist
    have lift_walk : ∀ {a b : V} (ha : a ∈ C) (hb : b ∈ C) (w : G.Walk a b),
        ∃ w' : C.toSimpleGraph.Walk ⟨a, ha⟩ ⟨b, hb⟩, w'.length = w.length := by
      intro a b ha hb w
      induction w with
      | nil => exact ⟨.nil, rfl⟩
      | @cons x y _ hadj _ ih =>
        have hy : y ∈ C := C.mem_supp_of_adj_mem_supp ha hadj
        obtain ⟨w'', hw''⟩ := ih hy hb
        have hadj' : C.toSimpleGraph.Adj ⟨x, ha⟩ ⟨y, hy⟩ := hadj
        exact ⟨.cons hadj' w'', congrArg (· + 1) hw''⟩
    obtain ⟨q', hq'⟩ := lift_walk u.property v.property q
    exact (edist_le q').trans (le_of_eq ((congrArg Nat.cast hq').trans hq))
  · exact C.toSimpleGraph_hom.edist_le u v

/-- A graph `G` has outer diameter-width at most `d` if and only if each of its connected
components `C.toSimpleGraph` has outer diameter-width at most `d`. -/
theorem hasOuterDiameterWidthLe_iff_forall_connectedComponent {G : SimpleGraph V} {d : ℕ∞} :
    G.HasOuterDiameterWidthLe d ↔
      ∀ C : G.ConnectedComponent, C.toSimpleGraph.HasOuterDiameterWidthLe d := by
  refine ⟨fun h C ↦ HasOuterDiameterWidthLe.of_isometric_embedding
    (Embedding.induce C.supp) C.edist_toSimpleGraph h, fun hall ↦ ?_⟩
  classical
  choose I T X hTD hd using hall
  refine HasOuterDiameterWidthLe.of_any_universe (isTreeDecomposition_starGlue hTD) ?_
  rw [outerDiameter_le_iff]
  rintro (_ | ⟨C, t⟩) u hu w hw
  · exact False.elim hu
  · obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨w', hw', rfl⟩ := hw
    rw [← C.edist_toSimpleGraph u' w']
    exact (outerDiameter_le_iff.mp (hd C)) t u' hu' w' hw'

/-- The outer diameter-width of any graph `G` equals the supremum of the outer diameter-widths of
its connected components. -/
theorem odw_eq_iSup_connectedComponent (G : SimpleGraph V) :
    G.odw = ⨆ C : G.ConnectedComponent, C.toSimpleGraph.odw := by
  apply le_antisymm
  · rw [odw_le_iff, hasOuterDiameterWidthLe_iff_forall_connectedComponent]
    exact fun C ↦ odw_le_iff.mp (le_iSup (fun D : G.ConnectedComponent ↦ D.toSimpleGraph.odw) C)
  · exact iSup_le fun C ↦ odw_le_iff.mpr
      ((hasOuterDiameterWidthLe_iff_forall_connectedComponent.mp G.hasOuterDiameterWidthLe_odw) C)

/-- A graph `G` has inner diameter-width at most `d` if and only if each of its connected
components `C.toSimpleGraph` has inner diameter-width at most `d`. -/
theorem hasInnerDiameterWidthLe_iff_forall_connectedComponent {G : SimpleGraph V} {d : ℕ∞} :
    G.HasInnerDiameterWidthLe d ↔
      ∀ C : G.ConnectedComponent, C.toSimpleGraph.HasInnerDiameterWidthLe d := by
  refine ⟨fun h C ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨I, T, X, hTD, hd⟩ := h
    by_cases hd_top : d = ⊤
    · subst hd_top; exact C.toSimpleGraph.hasInnerDiameterWidthLe_top
    · let emb : C.toSimpleGraph ↪g G := Embedding.induce C.supp
      refine HasInnerDiameterWidthLe.of_any_universe (hTD.comap_embedding emb) ?_
      rw [innerDiameter_le_iff]; intro t
      have hdt : (G.induce (X t)).ediam ≤ d := (innerDiameter_le_iff.mp hd) t
      have hpre : (G.induce (X t)).Preconnected :=
        preconnected_of_ediam_ne_top fun heq ↦ hd_top (top_unique (heq ▸ hdt))
      rw [ediam_le_iff]
      intro ⟨⟨u, huC⟩, huX⟩ ⟨⟨w, hwC⟩, hwX⟩
      change u ∈ X t at huX; change w ∈ X t at hwX
      have hsub_C : ∀ z ∈ X t, z ∈ C := fun z hzX ↦ by
        obtain ⟨p⟩ := hpre ⟨u, huX⟩ ⟨z, hzX⟩
        let ι : G.induce (X t) →g G := { toFun := Subtype.val, map_rel' := id }
        have hcomp : G.connectedComponentMk u = G.connectedComponentMk z :=
          ConnectedComponent.sound (⟨p.map ι⟩ : G.Reachable u z)
        have hCu : G.connectedComponentMk u = C := (ConnectedComponent.mem_supp_iff C u).mp huC
        exact (ConnectedComponent.mem_supp_iff C z).mpr (hcomp.symm.trans hCu)
      let isoBag : C.toSimpleGraph.induce (emb ⁻¹' X t) ≃g G.induce (X t) :=
        { toEquiv :=
            { toFun := fun x ↦ ⟨x.val.val, x.property⟩
              invFun := fun y ↦ ⟨⟨y.val, hsub_C y.val y.property⟩, y.property⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := Iff.rfl }
      rw [← isoBag.edist_eq ⟨⟨u, huC⟩, huX⟩ ⟨⟨w, hwC⟩, hwX⟩]
      exact edist_le_ediam.trans hdt
  · classical
    choose I T X hTD hd using hall
    refine HasInnerDiameterWidthLe.of_any_universe (isTreeDecomposition_starGlue hTD) ?_
    rw [innerDiameter_le_iff]
    rintro (_ | ⟨C, t⟩)
    · rw [ediam_le_iff]; rintro ⟨_, hx⟩; exact False.elim hx
    · let isoSub : C.toSimpleGraph.induce (X C t) ≃g G.induce (Subtype.val '' X C t) :=
        { toEquiv := Equiv.Set.image (Subtype.val : C → V) (X C t) Subtype.coe_injective
          map_rel_iff' := Iff.rfl }
      rw [ediam_le_iff]; intro u w
      have hed : (G.induce (Subtype.val '' X C t)).edist u w =
          (C.toSimpleGraph.induce (X C t)).edist (isoSub.symm u) (isoSub.symm w) := by
        rw [← isoSub.edist_eq (isoSub.symm u) (isoSub.symm w), isoSub.apply_symm_apply,
          isoSub.apply_symm_apply]
      change (G.induce (Subtype.val '' X C t)).edist u w ≤ d
      rw [hed]
      exact edist_le_ediam.trans ((innerDiameter_le_iff.mp (hd C)) t)

/-- The inner diameter-width of any graph `G` equals the supremum of the inner diameter-widths of
its connected components. -/
theorem idw_eq_iSup_connectedComponent (G : SimpleGraph V) :
    G.idw = ⨆ C : G.ConnectedComponent, C.toSimpleGraph.idw := by
  apply le_antisymm
  · rw [idw_le_iff, hasInnerDiameterWidthLe_iff_forall_connectedComponent]
    exact fun C ↦ idw_le_iff.mp (le_iSup (fun D : G.ConnectedComponent ↦ D.toSimpleGraph.idw) C)
  · exact iSup_le fun C ↦ idw_le_iff.mpr
      ((hasInnerDiameterWidthLe_iff_forall_connectedComponent.mp G.hasInnerDiameterWidthLe_idw) C)

/-- `G.idw = 0` if and only if `G = ⊥` (edgeless). -/
@[simp]
theorem idw_eq_zero_iff {G : SimpleGraph V} : G.idw = 0 ↔ G = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun hbot ↦ ?_⟩
  · ext u v; simp only [bot_adj, iff_false]; intro hadj
    obtain ⟨I, T, X, hTD, hd⟩ := idw_le_iff.mp (G.idw_def ▸ h0.le)
    obtain ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj hadj
    have hed : G.edist u v ≤ 0 :=
      (outerDiameter_le_iff.mp ((G.outerDiameter_le_innerDiameter X).trans hd)) t u hu v hv
    exact hadj.ne (edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hed))
  · subst hbot
    rw [← nonpos_iff_eq_zero, idw_le_iff, hasInnerDiameterWidthLe_iff_forall_connectedComponent]
    intro C
    have hsub : Subsingleton C := ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext <| by
      obtain ⟨p⟩ := C.reachable_of_mem_supp hu hv
      cases p with | nil => rfl | cons hadj _ => exact False.elim hadj⟩
    refine HasInnerDiameterWidthLe.of_any_universe C.toSimpleGraph.isTreeDecomposition_trivial ?_
    rw [innerDiameter_le_iff]; intro _
    let isoUniv : C.toSimpleGraph.induce (Set.univ : Set C) ≃g C.toSimpleGraph :=
      { toEquiv := Equiv.Set.univ C, map_rel_iff' := Iff.rfl }
    rw [ediam_le_iff]; intro u v; rw [← isoUniv.edist_eq u v, Subsingleton.elim u v]; simp

/-- `G.odw = 0` if and only if `G = ⊥` (edgeless). -/
@[simp]
theorem odw_eq_zero_iff {G : SimpleGraph V} : G.odw = 0 ↔ G = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun hbot ↦
    nonpos_iff_eq_zero.mp (G.odw_le_idw.trans (idw_eq_zero_iff.mpr hbot).le)⟩
  ext u v; simp only [bot_adj, iff_false]; intro hadj
  obtain ⟨I, T, X, hTD, hd⟩ := odw_le_iff.mp h0.le
  obtain ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj hadj
  have hed : G.edist u v ≤ 0 := (outerDiameter_le_iff.mp hd) t u hu v hv
  exact hadj.ne (edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hed))

/-- Complete graph outer diameter-width: `(⊤ : SimpleGraph V).odw = 1` when `Nontrivial V`. -/
@[simp]
theorem odw_top [Nontrivial V] : (⊤ : SimpleGraph V).odw = 1 := by
  apply le_antisymm ((⊤ : SimpleGraph V).odw_le_ediam.trans ediam_top.le)
  rw [Order.one_le_iff_pos, pos_iff_ne_zero, ne_eq, odw_eq_zero_iff]
  obtain ⟨u, v, hne⟩ := exists_pair_ne V
  intro hbot; have hadj : (⊤ : SimpleGraph V).Adj u v := hne; rw [hbot] at hadj; exact hadj

/-- Complete graph inner diameter-width: `(⊤ : SimpleGraph V).idw = 1` when `Nontrivial V`. -/
@[simp]
theorem idw_top [Nontrivial V] : (⊤ : SimpleGraph V).idw = 1 :=
  le_antisymm ((⊤ : SimpleGraph V).idw_le_ediam.trans ediam_top.le)
    (odw_top (V := V) ▸ (⊤ : SimpleGraph V).odw_le_idw)

/-- Every tree `G` has inner diameter-width at most `1`, realized on `G` itself by rooting `G` at
any vertex `o` and setting `X o = {o}` and `X v = {v, hG.treeParent o v}` for `v ≠ o`. -/
theorem IsTree.idw_le_one {G : SimpleGraph V} (hG : G.IsTree) : G.idw ≤ 1 := by
  classical
  obtain ⟨o⟩ := hG.connected.nonempty
  let X : V → Set V := fun t ↦ if t = o then {o} else {t, hG.treeParent o t}
  have hTD : G.IsTreeDecomposition G X := by
    refine ⟨hG, ?_, ?_, ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hvo : v = o <;> [exact ⟨v, by simp [X, hvo]⟩; exact ⟨v, by simp [X, hvo]⟩]
    · intro u v hadj
      rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hch | hch
      · have hvo : v ≠ o := hch.ne_root
        exact ⟨v, by simp [X, hvo, (hG.treeParent_eq_iff hvo).mpr hch], by simp [X, hvo]⟩
      · have huo : u ≠ o := hch.ne_root
        exact ⟨u, by simp [X, huo], by simp [X, huo, (hG.treeParent_eq_iff huo).mpr hch]⟩
    · intro v; rw [hG.preconnected_induce_iff_forall_isPath_subset]
      intro r t hr ht p hp s hs
      have hmem_iff (z : V) : v ∈ X z ↔ z = v ∨ hG.IsChild o v z := by
        by_cases hzo : z = o
        · subst hzo; simp only [X, ↓reduceIte, Set.mem_singleton_iff, eq_comm]
          exact ⟨Or.inl, fun h ↦ h.elim id (fun hch ↦ (hch.ne_root rfl).elim)⟩
        · simp only [X, hzo, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.elim (Or.inl ∘ Eq.symm)
            (fun hvp ↦ Or.inr ((hG.treeParent_eq_iff hzo).mp hvp.symm)),
            fun h ↦ h.elim (Or.inl ∘ Eq.symm)
              (fun hch ↦ Or.inr ((hG.treeParent_eq_iff hzo).mpr hch).symm)⟩
      change v ∈ X r at hr; change v ∈ X t at ht; change v ∈ X s
      rw [hG.uniquePath_eq_of_isPath hp] at hs
      rw [hmem_iff]
      rcases (hmem_iff r).mp hr with rfl | hchr <;> rcases (hmem_iff t).mp ht with rfl | hcht
      · rw [hG.uniquePath_self] at hs; simp only [Walk.support_nil, List.mem_singleton] at hs
        exact Or.inl hs
      · rw [(hG.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hcht.adj)).symm] at hs
        simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hs
        exact hs.elim Or.inl (fun hst ↦ Or.inr (hst ▸ hcht))
      · rw [(hG.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hchr.adj.symm)).symm] at hs
        simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hs
        exact hs.elim (fun hsr ↦ Or.inr (hsr ▸ hchr)) Or.inl
      · by_cases hrt : r = t
        · subst hrt; rw [hG.uniquePath_self] at hs
          simp only [Walk.support_nil, List.mem_singleton] at hs; exact Or.inr (hs ▸ hchr)
        · let w : G.Walk r t := Walk.cons hchr.adj.symm (Walk.cons hcht.adj .nil)
          have hw_path : w.IsPath := by
            rw [Walk.cons_isPath_iff]
            refine ⟨Walk.IsPath.of_adj hcht.adj, ?_⟩
            simp [hchr.adj.ne.symm, hrt]
          rw [(hG.uniquePath_eq_of_isPath hw_path).symm] at hs
          simp only [w, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hs
          rcases hs with rfl | rfl | rfl
          exacts [Or.inr hchr, Or.inl rfl, Or.inr hcht]
  rw [idw_le_iff]
  refine HasInnerDiameterWidthLe.of_any_universe hTD ?_
  rw [innerDiameter_le_iff]; intro t; rw [ediam_le_iff]; intro ⟨u, hu⟩ ⟨v, hv⟩
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hto : t = o
    · subst hto; simp only [X, ↓reduceIte, Set.mem_singleton_iff] at hu hv
      exact (huv (hu.trans hv.symm)).elim
    · simp only [X, hto, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      have hadj_tp : G.Adj (hG.treeParent o t) t := ((hG.treeParent_eq_iff hto).mp rfl).adj
      have hadj_uv :
          (G.induce (X t)).Adj ⟨u, by simp [X, hto, hu]⟩ ⟨v, by simp [X, hto, hv]⟩ := by
        change G.Adj u v; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        exacts [(huv rfl).elim, hadj_tp.symm, hadj_tp, (huv rfl).elim]
      exact (edist_eq_one_iff_adj.mpr hadj_uv).le

/-- Every tree `G` has outer diameter-width at most `1`. -/
theorem IsTree.odw_le_one {G : SimpleGraph V} (hG : G.IsTree) : G.odw ≤ 1 :=
  G.odw_le_idw.trans hG.idw_le_one

/-- Every nontrivial tree `G` has exact inner diameter-width `1`. -/
theorem IsTree.idw_eq_one [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree) : G.idw = 1 := by
  apply le_antisymm hG.idw_le_one
  rw [Order.one_le_iff_pos, pos_iff_ne_zero, ne_eq, idw_eq_zero_iff]
  obtain ⟨u, v, hne⟩ := exists_pair_ne V
  intro hbot; obtain ⟨p⟩ := hG.connected u v
  cases p with | nil => exact hne rfl | cons hadj _ => rw [hbot] at hadj; exact hadj

/-- Every nontrivial tree `G` has exact outer diameter-width `1`. -/
theorem IsTree.odw_eq_one [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree) : G.odw = 1 := by
  apply le_antisymm hG.odw_le_one
  rw [Order.one_le_iff_pos, pos_iff_ne_zero, ne_eq, odw_eq_zero_iff]
  obtain ⟨u, v, hne⟩ := exists_pair_ne V
  intro hbot; obtain ⟨p⟩ := hG.connected u v
  cases p with | nil => exact hne rfl | cons hadj _ => rw [hbot] at hadj; exact hadj

/-- Every finite chordal graph `G` admits a junction tree (every bag is a clique), and therefore
satisfies `G.idw ≤ 1`. -/
theorem IsChordal.idw_le_one [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) : G.idw ≤ 1 := by
  obtain ⟨m, T, bag, hJT⟩ := hG.exists_isJunctionTree
  rw [idw_le_iff]
  refine HasInnerDiameterWidthLe.of_any_universe hJT.isTreeDecomposition ?_
  rw [innerDiameter_le_iff]; intro i; rw [ediam_le_iff]; intro ⟨u, hu⟩ ⟨v, hv⟩
  by_cases huv : u = v
  · subst huv; simp
  · have hadj : (G.induce (bag i)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hJT.bag_isClique i hu hv huv
    exact (edist_eq_one_iff_adj.mpr hadj).le

/-- Every finite chordal graph `G` satisfies `G.odw ≤ 1`. -/
theorem IsChordal.odw_le_one [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) : G.odw ≤ 1 :=
  G.odw_le_idw.trans hG.idw_le_one

/-- Any graph `G` satisfying `G.HasOuterDiameterWidthLe 1` has clique bags and is chordal. -/
theorem isChordal_of_hasOuterDiameterWidthLe_one {U : Type*} {G : SimpleGraph U}
    (h : G.HasOuterDiameterWidthLe 1) : G.IsChordal := by
  obtain ⟨I, T, X, hTD, hd⟩ := h
  refine hTD.isChordal_of_forall_isClique fun t u hu v hv hne ↦ ?_
  exact (edist_le_one_iff_adj_or_eq.mp ((outerDiameter_le_iff.mp hd) t u hu v hv)).resolve_right hne

/-- On a finite vertex type `V`, `G.odw ≤ 1` if and only if `G` is chordal (`G.IsChordal`). -/
theorem odw_le_one_iff_isChordal [Finite V] {G : SimpleGraph V} :
    G.odw ≤ 1 ↔ G.IsChordal :=
  ⟨fun h ↦ isChordal_of_hasOuterDiameterWidthLe_one (odw_le_iff.mp h), fun h ↦ h.odw_le_one⟩

/-- On a finite vertex type `V`, `G.idw ≤ 1` if and only if `G` is chordal (`G.IsChordal`). -/
theorem idw_le_one_iff_isChordal [Finite V] {G : SimpleGraph V} :
    G.idw ≤ 1 ↔ G.IsChordal :=
  ⟨fun h ↦ odw_le_one_iff_isChordal.mp (G.odw_le_idw.trans h), fun h ↦ h.idw_le_one⟩

private lemma edist_sum_inl_eq (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (u v : V) :
    G₁.edist u v = (G₁ ⊕g G₂).edist (.inl u) (.inl v) := by
  apply le_antisymm
  · by_cases hr : (G₁ ⊕g G₂).Reachable (.inl u) (.inl v)
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
      have lift_inl : ∀ {a b : V ⊕ W} (p' : (G₁ ⊕g G₂).Walk a b) (u' v' : V),
          a = .inl u' → b = .inl v' → ∃ q : G₁.Walk u' v', q.length = p'.length := by
        intro a b p'
        induction p' with
        | nil =>
          intro u' v' ha hb; cases Sum.inl.inj (ha.symm.trans hb); exact ⟨.nil, rfl⟩
        | @cons x y z hadj w ih =>
          intro u' v' hx hz; subst hx
          rcases y with y' | y'
          · obtain ⟨q', hq'⟩ := ih y' v' rfl hz
            exact ⟨.cons (sum_adj_inl.mp hadj) q', congrArg (· + 1) hq'⟩
          · simp at hadj
      obtain ⟨q, hq⟩ := lift_inl p u v rfl rfl
      exact (edist_le q).trans (le_of_eq ((congrArg Nat.cast hq).trans hp))
    · rw [edist_eq_top_of_not_reachable hr]; exact le_top
  · exact Embedding.sumInl.toHom.edist_le u v

private lemma edist_sum_inr_eq (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (u v : W) :
    G₂.edist u v = (G₁ ⊕g G₂).edist (.inr u) (.inr v) := by
  rw [edist_sum_inl_eq G₂ G₁ u v]
  exact ((Iso.sumComm (G := G₂) (H := G₁)).edist_eq (.inl u) (.inl v)).symm

private lemma Iso.connectedComponent_toSimpleGraph {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : G₁ ≃g G₂) (x : V) :
    Nonempty ((G₁.connectedComponentMk x).toSimpleGraph ≃g
      (G₂.connectedComponentMk (f x)).toSimpleGraph) := by
  have hmem (z : V) : f z ∈ G₂.connectedComponentMk (f x) ↔ z ∈ G₁.connectedComponentMk x := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : G₂.Reachable (f z) (f x) := ConnectedComponent.eq.mp h
      have h2 : G₁.Reachable (f.symm (f z)) (f.symm (f x)) := h1.map f.symm.toHom
      rw [f.symm_apply_apply, f.symm_apply_apply] at h2
      exact ConnectedComponent.eq.mpr h2
    · have h1 : (G₁.connectedComponentMk z = G₁.connectedComponentMk x) := h
      rw [ConnectedComponent.eq] at h1
      exact ConnectedComponent.eq.mpr (h1.map f.toHom)
  have hmem_sym (w : W) :
      f.symm w ∈ G₁.connectedComponentMk x ↔ w ∈ G₂.connectedComponentMk (f x) := by
    rw [← hmem (f.symm w), f.apply_symm_apply]
  exact ⟨{
    toEquiv :=
      { toFun := fun a ↦ ⟨f a.val, (hmem a.val).mpr a.property⟩
        invFun := fun b ↦ ⟨f.symm b.val, (hmem_sym b.val).mpr b.property⟩
        left_inv := fun a ↦ Subtype.ext (f.symm_apply_apply a.val)
        right_inv := fun b ↦ Subtype.ext (f.apply_symm_apply b.val) }
    map_rel_iff' := fun {a b} ↦ f.map_rel_iff }⟩

private lemma connectedComponent_sum_inl_iso (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (v : V) :
    Nonempty ((G₁.connectedComponentMk v).toSimpleGraph ≃g
      ((G₁ ⊕g G₂).connectedComponentMk (.inl v)).toSimpleGraph) := by
  let Cv := G₁.connectedComponentMk v
  let Csum := (G₁ ⊕g G₂).connectedComponentMk (.inl v)
  have hmem_iff (x : V) : Sum.inl x ∈ Csum ↔ x ∈ Cv := by
    change (G₁ ⊕g G₂).connectedComponentMk (.inl x) = (G₁ ⊕g G₂).connectedComponentMk (.inl v) ↔
      G₁.connectedComponentMk x = G₁.connectedComponentMk v
    rw [ConnectedComponent.eq, ConnectedComponent.eq, ← edist_ne_top_iff_reachable,
      ← edist_sum_inl_eq G₁ G₂, edist_ne_top_iff_reachable]
  have hnot_inr (y : W) : Sum.inr y ∉ Csum := fun hy ↦ by
    change (G₁ ⊕g G₂).connectedComponentMk (.inr y) = (G₁ ⊕g G₂).connectedComponentMk (.inl v) at hy
    rw [ConnectedComponent.eq] at hy
    exact not_reachable_sum_inl_inr v y hy.symm
  exact ⟨{
    toEquiv :=
      { toFun := fun x ↦ ⟨.inl x.val, (hmem_iff x.val).mpr x.property⟩
        invFun := fun y ↦ by
          rcases hy : y.val with x₁ | x₂
          · exact ⟨x₁, (hmem_iff x₁).mp (hy ▸ y.property)⟩
          · exact False.elim (hnot_inr x₂ (hy ▸ y.property))
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
          rcases y with x₁ | x₂
          · rfl
          · exact False.elim (hnot_inr x₂ hy) }
    map_rel_iff' := fun {a b} ↦ sum_adj_inl (G := G₁) (H := G₂) }⟩

private lemma connectedComponent_sum_inr_iso (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (w : W) :
    Nonempty ((G₂.connectedComponentMk w).toSimpleGraph ≃g
      ((G₁ ⊕g G₂).connectedComponentMk (.inr w)).toSimpleGraph) := by
  obtain ⟨i₁⟩ := connectedComponent_sum_inl_iso G₂ G₁ w
  obtain ⟨i₂⟩ := Iso.connectedComponent_toSimpleGraph (Iso.sumComm (G := G₂) (H := G₁)) (.inl w)
  exact ⟨i₁.trans i₂⟩

/-- Disjoint-sum law for outer diameter-width: `(G ⊕g H).odw = max G.odw H.odw`. -/
@[simp]
theorem odw_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).odw = max G.odw H.odw := by
  apply le_antisymm
  · rw [(G ⊕g H).odw_eq_iSup_connectedComponent, iSup_le_iff]
    intro C
    rcases hc : C.out with v | w
    · have hCeq : C = (G ⊕g H).connectedComponentMk (.inl v) := hc ▸ C.out_eq.symm
      subst hCeq
      obtain ⟨iso⟩ := connectedComponent_sum_inl_iso G H v
      rw [← iso.odw_eq]
      exact (le_iSup (fun D : G.ConnectedComponent ↦ D.toSimpleGraph.odw) _).trans
        (G.odw_eq_iSup_connectedComponent.symm ▸ le_max_left _ _)
    · have hCeq : C = (G ⊕g H).connectedComponentMk (.inr w) := hc ▸ C.out_eq.symm
      subst hCeq
      obtain ⟨iso⟩ := connectedComponent_sum_inr_iso G H w
      rw [← iso.odw_eq]
      exact (le_iSup (fun D : H.ConnectedComponent ↦ D.toSimpleGraph.odw) _).trans
        (H.odw_eq_iSup_connectedComponent.symm ▸ le_max_right _ _)
  · refine max_le (odw_le_iff.mpr <| HasOuterDiameterWidthLe.of_isometric_embedding
      Embedding.sumInl (edist_sum_inl_eq G H) (G ⊕g H).hasOuterDiameterWidthLe_odw) ?_
    exact odw_le_iff.mpr <| HasOuterDiameterWidthLe.of_isometric_embedding
      Embedding.sumInr (edist_sum_inr_eq G H) (G ⊕g H).hasOuterDiameterWidthLe_odw

/-- Disjoint-sum law for inner diameter-width: `(G ⊕g H).idw = max G.idw H.idw`. -/
@[simp]
theorem idw_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).idw = max G.idw H.idw := by
  apply le_antisymm
  · rw [(G ⊕g H).idw_eq_iSup_connectedComponent, iSup_le_iff]
    intro C
    rcases hc : C.out with v | w
    · have hCeq : C = (G ⊕g H).connectedComponentMk (.inl v) := hc ▸ C.out_eq.symm
      subst hCeq
      obtain ⟨iso⟩ := connectedComponent_sum_inl_iso G H v
      rw [← iso.idw_eq]
      exact (le_iSup (fun D : G.ConnectedComponent ↦ D.toSimpleGraph.idw) _).trans
        (G.idw_eq_iSup_connectedComponent.symm ▸ le_max_left _ _)
    · have hCeq : C = (G ⊕g H).connectedComponentMk (.inr w) := hc ▸ C.out_eq.symm
      subst hCeq
      obtain ⟨iso⟩ := connectedComponent_sum_inr_iso G H w
      rw [← iso.idw_eq]
      exact (le_iSup (fun D : H.ConnectedComponent ↦ D.toSimpleGraph.idw) _).trans
        (H.idw_eq_iSup_connectedComponent.symm ▸ le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [G.idw_eq_iSup_connectedComponent, iSup_le_iff]; intro C
      have hCeq : C = G.connectedComponentMk C.out := C.out_eq.symm
      obtain ⟨iso⟩ := connectedComponent_sum_inl_iso G H C.out
      calc C.toSimpleGraph.idw = (G.connectedComponentMk C.out).toSimpleGraph.idw := by rw [← hCeq]
        _ = ((G ⊕g H).connectedComponentMk (.inl C.out)).toSimpleGraph.idw := iso.idw_eq
        _ ≤ (G ⊕g H).idw := by
          rw [(G ⊕g H).idw_eq_iSup_connectedComponent]
          exact le_iSup (fun D : (G ⊕g H).ConnectedComponent ↦ D.toSimpleGraph.idw) _
    · rw [H.idw_eq_iSup_connectedComponent, iSup_le_iff]; intro C
      have hCeq : C = H.connectedComponentMk C.out := C.out_eq.symm
      obtain ⟨iso⟩ := connectedComponent_sum_inr_iso G H C.out
      calc C.toSimpleGraph.idw = (H.connectedComponentMk C.out).toSimpleGraph.idw := by rw [← hCeq]
        _ = ((G ⊕g H).connectedComponentMk (.inr C.out)).toSimpleGraph.idw := iso.idw_eq
        _ ≤ (G ⊕g H).idw := by
          rw [(G ⊕g H).idw_eq_iSup_connectedComponent]
          exact le_iSup (fun D : (G ⊕g H).ConnectedComponent ↦ D.toSimpleGraph.idw) _

end ComponentsAndSums

/-! ### 3. Concrete Separation Witnesses on `cycleGraph 4` and `cycleGraph 6` -/

section CycleWitnesses

private lemma edist_le_two_of_adj_or_two_step {U : Type*} {G : SimpleGraph U} {u v : U}
    (h : u = v ∨ G.Adj u v ∨ ∃ w : U, G.Adj u w ∧ G.Adj w v) : G.edist u v ≤ 2 := by
  rcases h with rfl | hadj | ⟨w, h1, h2⟩
  · simp
  · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
  · exact edist_le (Walk.cons h1 (Walk.cons h2 .nil))

private lemma enat_le_one_of_lt_two {a : ℕ∞} (h : a < 2) : a ≤ 1 := by
  cases a with
  | top => exact absurd h (by simp)
  | coe n => exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp h))

private lemma enat_le_two_of_lt_three {a : ℕ∞} (h : a < 3) : a ≤ 2 := by
  cases a with
  | top => exact absurd h (by simp)
  | coe n => exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp h))

/-- Exact outer diameter-width of the `4`-cycle: `(cycleGraph 4).odw = 2`. -/
theorem odw_cycleGraph_four : (cycleGraph 4).odw = 2 := by
  apply le_antisymm
  · refine (cycleGraph 4).odw_le_ediam.trans (ediam_le_iff.mpr fun u v ↦ ?_)
    apply edist_le_two_of_adj_or_two_step
    fin_cases u <;> fin_cases v <;> decide
  · by_contra! hlt
    exact not_isChordal_cycleGraph_four (odw_le_one_iff_isChordal.mp (enat_le_one_of_lt_two hlt))

private def cycleSixBags : Fin 4 → Finset (Fin 6)
  | 0 => {0, 2, 4}
  | 1 => {0, 1, 2}
  | 2 => {2, 3, 4}
  | 3 => {4, 5, 0}

private lemma cycleSixBags_cover : ∀ v : Fin 6, ∃ t : Fin 4, v ∈ cycleSixBags t := by
  decide

private lemma cycleSixBags_edges : ∀ u v : Fin 6,
    (cycleGraph 6).Adj u v → ∃ t : Fin 4, u ∈ cycleSixBags t ∧ v ∈ cycleSixBags t := by
  decide

private lemma cycleSixBags_fiber_preconnected :
    ∀ (v : Fin 6) (t₁ t₂ : Fin 4), v ∈ cycleSixBags t₁ → v ∈ cycleSixBags t₂ →
      (t₁ = t₂ ∨ ((starGraph (0 : Fin 4)).Adj t₁ t₂) ∨
        ((starGraph (0 : Fin 4)).Adj t₁ 0 ∧ v ∈ cycleSixBags 0 ∧
          (starGraph (0 : Fin 4)).Adj 0 t₂)) := by
  decide

private lemma cycleSixBags_two_step :
    ∀ (t : Fin 4) (u v : Fin 6), u ∈ cycleSixBags t → v ∈ cycleSixBags t →
      u = v ∨ (cycleGraph 6).Adj u v ∨
        ∃ w : Fin 6, (cycleGraph 6).Adj u w ∧ (cycleGraph 6).Adj w v := by
  decide

/-- Exact outer diameter-width of the `6`-cycle: `(cycleGraph 6).odw = 2`, witnessed by the
`4`-vertex star decomposition centered at `{0, 2, 4}` with leaves `{0, 1, 2}`, `{2, 3, 4}`, and
`{4, 5, 0}` on `starGraph (0 : Fin 4)`. -/
theorem odw_cycleGraph_six : (cycleGraph 6).odw = 2 := by
  apply le_antisymm
  · rw [odw_le_iff]
    let X : Fin 4 → Set (Fin 6) := fun i ↦ (cycleSixBags i : Set (Fin 6))
    have hTD : (cycleGraph 6).IsTreeDecomposition (starGraph (0 : Fin 4)) X := by
      refine ⟨isTree_starGraph 0, ?_, ?_, ?_⟩
      · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X, Finset.mem_coe]
        exact cycleSixBags_cover v
      · intro u v hadj; exact cycleSixBags_edges u v hadj
      · intro v ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        rcases cycleSixBags_fiber_preconnected v t₁ t₂ ht₁ ht₂ with rfl | h12 | ⟨h10, h0, h02⟩
        · exact .refl _
        · exact ⟨Walk.cons (v := (⟨t₂, ht₂⟩ : {t : Fin 4 | v ∈ X t}))
            (show ((starGraph (0 : Fin 4)).induce {t | v ∈ X t}).Adj ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ from h12)
            .nil⟩
        · exact ⟨Walk.cons (v := (⟨0, h0⟩ : {t : Fin 4 | v ∈ X t}))
            (show ((starGraph (0 : Fin 4)).induce {t | v ∈ X t}).Adj ⟨t₁, ht₁⟩ ⟨0, h0⟩ from h10)
            (Walk.cons (v := (⟨t₂, ht₂⟩ : {t : Fin 4 | v ∈ X t}))
              (show ((starGraph (0 : Fin 4)).induce {t | v ∈ X t}).Adj ⟨0, h0⟩ ⟨t₂, ht₂⟩ from h02)
              .nil)⟩
    refine HasOuterDiameterWidthLe.of_any_universe hTD ?_
    rw [outerDiameter_le_iff]
    exact fun t u hu v hv ↦ edist_le_two_of_adj_or_two_step (cycleSixBags_two_step t u v hu hv)
  · by_contra! hlt
    have hch : (cycleGraph 6).IsChordal := odw_le_one_iff_isChordal.mp (enat_le_one_of_lt_two hlt)
    exact ((isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch) 6 (by omega)).false
      Embedding.refl

private lemma cycleGraph_six_three_step :
    ∀ u v : Fin 6, u = v ∨ (cycleGraph 6).Adj u v ∨
      (∃ w : Fin 6, (cycleGraph 6).Adj u w ∧ (cycleGraph 6).Adj w v) ∨
      (∃ w₁ w₂ : Fin 6, (cycleGraph 6).Adj u w₁ ∧ (cycleGraph 6).Adj w₁ w₂ ∧
        (cycleGraph 6).Adj w₂ v) := by
  decide

private lemma cycleGraph_six_antipodal_far :
    ∀ u : Fin 6, u ≠ u + 3 ∧ ¬ (cycleGraph 6).Adj u (u + 3) ∧
      ∀ w : Fin 6, ¬ ((cycleGraph 6).Adj u w ∧ (cycleGraph 6).Adj (u + 3) w) := by
  decide

private lemma cycleGraph_six_tri_common :
    ∀ u w : Fin 6, (cycleGraph 6).Adj (u + 2) w → (cycleGraph 6).Adj (u + 4) w → w = u + 3 := by
  decide

private lemma cycleGraph_six_nonadj_cases :
    ∀ a b : Fin 6, a ≠ b → ¬ (cycleGraph 6).Adj a b → b = a + 3 ∨ b = a + 2 ∨ a = b + 2 := by
  decide

private lemma cycleGraph_six_ediam_le_three : (cycleGraph 6).ediam ≤ 3 := by
  rw [ediam_le_iff]; intro u v
  rcases cycleGraph_six_three_step u v with rfl | hadj | ⟨w, h1, h2⟩ | ⟨w₁, w₂, h1, h2, h3⟩
  · simp
  · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
  · exact (edist_le (Walk.cons h1 (Walk.cons h2 .nil))).trans
      (Nat.cast_le.mpr (by rw [Walk.length_cons, Walk.length_cons, Walk.length_nil]; decide))
  · exact edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil)))

private lemma cycleGraph_six_not_chordal_supergraph {H : SimpleGraph (Fin 6)}
    (hH_ch : H.IsChordal) (hC6_le : cycleGraph 6 ≤ H)
    (not_antipodal : ∀ u : Fin 6, ¬ H.Adj u (u + 3))
    (not_tri : ∀ u : Fin 6, ¬ (H.Adj u (u + 2) ∧ H.Adj (u + 2) (u + 4) ∧ H.Adj (u + 4) u)) :
    False := by
  have not_ind_4 : ∀ a b c d : Fin 6,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → H.Adj a c ∨ H.Adj b d := by
    intro a b c d hab hac had hbc hbd hcd eab ebc ecd eda
    by_contra! hno; obtain ⟨hnac, hnbd⟩ := hno
    have hnca : ¬ H.Adj c a := fun h ↦ hnac h.symm
    have hndb : ¬ H.Adj d b := fun h ↦ hnbd h.symm
    let f4 : Fin 4 → Fin 6 := fun | 0 => a | 1 => b | 2 => c | 3 => d
    have hinj4 : Function.Injective f4 := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f4]
    have h4_adj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j ↔
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
        (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by decide
    let emb4 : cycleGraph 4 ↪g H :=
      { toFun := f4, inj' := hinj4
        map_rel_iff' := fun {i j} ↦ by
          rw [h4_adj]
          fin_cases i <;> fin_cases j <;>
            simp [f4, eab, eab.symm, ebc, ebc.symm, ecd, ecd.symm, eda, eda.symm,
              hnac, hnca, hnbd, hndb] }
    exact not_isChordal_cycleGraph_four (emb4.isChordal hH_ch)
  have hC6_shift_23 : ∀ u : Fin 6, (cycleGraph 6).Adj (u + 2) (u + 3) := by decide
  have hC6_shift_34 : ∀ u : Fin 6, (cycleGraph 6).Adj (u + 3) (u + 4) := by decide
  have hC6_shift_45 : ∀ u : Fin 6, (cycleGraph 6).Adj (u + 4) (u + 5) := by decide
  have hC6_shift_50 : ∀ u : Fin 6, (cycleGraph 6).Adj (u + 5) u := by decide
  have hfin6_23_eq : ∀ u : Fin 6, u + 2 + 3 = u + 5 := by decide
  have hfin6_ne : ∀ u : Fin 6,
      (u ≠ u + 2 ∧ u ≠ u + 3 ∧ u ≠ u + 4 ∧ u ≠ u + 5) ∧
      (u + 2 ≠ u + 3 ∧ u + 2 ≠ u + 4 ∧ u + 2 ≠ u + 5) ∧
      (u + 3 ≠ u + 4 ∧ u + 3 ≠ u + 5 ∧ u + 4 ≠ u + 5) := by decide
  have hfin6_inj5 : ∀ u : Fin 6, Function.Injective (fun
      | (0 : Fin 5) => u | 1 => u + 2 | 2 => u + 3 | 3 => u + 4 | 4 => u + 5) := by
    decide
  have h5_adj : ∀ a b : Fin 5, (cycleGraph 5).Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
      (a = 4 ∧ b = 0) ∨ (a = 0 ∧ b = 4) := by decide
  have not_short : ∀ u : Fin 6, ¬ H.Adj u (u + 2) := by
    intro u hu02
    have hc23 : H.Adj (u + 2) (u + 3) := hC6_le (hC6_shift_23 u)
    have hc34 : H.Adj (u + 3) (u + 4) := hC6_le (hC6_shift_34 u)
    have hc45 : H.Adj (u + 4) (u + 5) := hC6_le (hC6_shift_45 u)
    have hc50 : H.Adj (u + 5) u := hC6_le (hC6_shift_50 u)
    have hn03 : ¬ H.Adj u (u + 3) := not_antipodal u
    have hn25 : ¬ H.Adj (u + 2) (u + 5) := by
      have h := not_antipodal (u + 2); rwa [hfin6_23_eq u] at h
    have ⟨⟨hne02, hne03, hne04, hne05⟩, ⟨hne23, hne24, hne25⟩,
        ⟨hne34, hne35, hne45⟩⟩ := hfin6_ne u
    by_cases h35 : H.Adj (u + 3) (u + 5)
    · rcases not_ind_4 u (u + 2) (u + 3) (u + 5)
          hne02 hne03 hne05 hne23 hne25 hne35 hu02 hc23 h35 hc50 with h03 | h25
      exacts [hn03 h03, hn25 h25]
    · by_cases h04 : H.Adj u (u + 4)
      · rcases not_ind_4 u (u + 2) (u + 3) (u + 4)
            hne02 hne03 hne04 hne23 hne24 hne34 hu02 hc23 hc34 h04.symm with h03 | h24
        exacts [hn03 h03, not_tri u ⟨hu02, h24, h04.symm⟩]
      · by_cases h24 : H.Adj (u + 2) (u + 4)
        · rcases not_ind_4 u (u + 2) (u + 4) (u + 5)
              hne02 hne04 hne05 hne24 hne25 hne45 hu02 h24 hc45 hc50 with h04' | h25
          exacts [h04 h04', hn25 h25]
        · have hn30 : ¬ H.Adj (u + 3) u := fun h ↦ hn03 h.symm
          have hn52 : ¬ H.Adj (u + 5) (u + 2) := fun h ↦ hn25 h.symm
          have hn40 : ¬ H.Adj (u + 4) u := fun h ↦ h04 h.symm
          have hn42 : ¬ H.Adj (u + 4) (u + 2) := fun h ↦ h24 h.symm
          have hn53 : ¬ H.Adj (u + 5) (u + 3) := fun h ↦ h35 h.symm
          let f5 : Fin 5 → Fin 6 := fun
            | 0 => u | 1 => u + 2 | 2 => u + 3 | 3 => u + 4 | 4 => u + 5
          let emb5 : cycleGraph 5 ↪g H :=
            { toFun := f5, inj' := hfin6_inj5 u
              map_rel_iff' := fun {i j} ↦ by
                change H.Adj (f5 i) (f5 j) ↔ (cycleGraph 5).Adj i j
                rw [h5_adj]
                fin_cases i <;> fin_cases j <;>
                  dsimp only [f5] <;>
                  first
                  | exact iff_of_false (H.loopless.irrefl _) (by decide)
                  | exact iff_of_true hu02 (by decide)
                  | exact iff_of_true hu02.symm (by decide)
                  | exact iff_of_true hc23 (by decide)
                  | exact iff_of_true hc23.symm (by decide)
                  | exact iff_of_true hc34 (by decide)
                  | exact iff_of_true hc34.symm (by decide)
                  | exact iff_of_true hc45 (by decide)
                  | exact iff_of_true hc45.symm (by decide)
                  | exact iff_of_true hc50 (by decide)
                  | exact iff_of_true hc50.symm (by decide)
                  | exact iff_of_false hn03 (by decide)
                  | exact iff_of_false hn30 (by decide)
                  | exact iff_of_false hn25 (by decide)
                  | exact iff_of_false hn52 (by decide)
                  | exact iff_of_false h04 (by decide)
                  | exact iff_of_false hn40 (by decide)
                  | exact iff_of_false h24 (by decide)
                  | exact iff_of_false hn42 (by decide)
                  | exact iff_of_false h35 (by decide)
                  | exact iff_of_false hn53 (by decide) }
          exact not_isChordal_cycleGraph_five (emb5.isChordal hH_ch)
  have hH_eq : H = cycleGraph 6 := by
    apply le_antisymm _ hC6_le
    intro a b hab; by_contra hnc
    rcases cycleGraph_six_nonadj_cases a b (H.ne_of_adj hab) hnc with rfl | rfl | rfl
    exacts [not_antipodal a hab, not_short a hab, not_short b hab.symm]
  rw [hH_eq] at hH_ch
  exact ((isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hH_ch) 6 (by omega)).false
    Embedding.refl

/-- Exact inner diameter-width of the `6`-cycle: `(cycleGraph 6).idw = 3`, strictly exceeding
`(cycleGraph 6).odw = 2`. -/
theorem idw_cycleGraph_six : (cycleGraph 6).idw = 3 := by
  apply le_antisymm ((cycleGraph 6).idw_le_ediam.trans cycleGraph_six_ediam_le_three)
  by_contra! hlt
  obtain ⟨I, T, X, hTD, hd⟩ := idw_le_iff.mp (enat_le_two_of_lt_three hlt)
  let H : SimpleGraph (Fin 6) :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ t : I, u ∈ X t ∧ v ∈ X t
      symm := ⟨fun _ _ ⟨hne, t, hu, hv⟩ ↦ ⟨hne.symm, t, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hC6_le : cycleGraph 6 ≤ H := fun _ _ hadj ↦ ⟨hadj.ne, hTD.exists_bag_of_adj hadj⟩
  have hTD_H : H.IsTreeDecomposition T X :=
    ⟨hTD.isTree, hTD.iUnion_eq_univ, fun _ _ hadj ↦ hadj.2, hTD.preconnected_fiber⟩
  have hH_ch : H.IsChordal :=
    hTD_H.isChordal_of_forall_isClique fun t u hu v hv hne ↦ ⟨hne, t, hu, hv⟩
  have hC6_nadj_02 : ∀ u : Fin 6, ¬ (cycleGraph 6).Adj (u + 2) (u + 4) := by decide
  have not_antipodal : ∀ u : Fin 6, ¬ H.Adj u (u + 3) := by
    intro u ⟨_, t, hu, hv⟩
    let ι : (cycleGraph 6).induce (X t) →g cycleGraph 6 := { toFun := Subtype.val, map_rel' := id }
    have hed : (cycleGraph 6).edist u (u + 3) ≤ 2 :=
      (ι.edist_le ⟨u, hu⟩ ⟨u + 3, hv⟩).trans (edist_le_ediam.trans ((innerDiameter_le_iff.mp hd) t))
    have hgt : 2 < (cycleGraph 6).edist u (u + 3) := by
      obtain ⟨hne, hnadj, hno⟩ := cycleGraph_six_antipodal_far u
      rw [two_lt_edist_iff]
      refine ⟨hne, hnadj, ?_⟩
      ext w; simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
      exact hno w
    exact not_lt_of_ge hed hgt
  have not_tri : ∀ u : Fin 6, ¬ (H.Adj u (u + 2) ∧ H.Adj (u + 2) (u + 4) ∧ H.Adj (u + 4) u) := by
    rintro u ⟨h02, h24, h40⟩
    have hcl : H.IsClique ({u, u + 2, u + 4} : Set (Fin 6)) := by
      intro a ha b hb hne; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      exacts [(hne rfl).elim, h02, h40.symm, h02.symm, (hne rfl).elim, h24,
        h40, h24.symm, (hne rfl).elim]
    obtain ⟨t, ht⟩ := hTD_H.exists_subset_bag_of_isClique (Set.toFinite _) hcl
    have hu0 : u ∈ X t := ht (by simp)
    have hu2 : u + 2 ∈ X t := ht (by simp)
    have hu4 : u + 4 ∈ X t := ht (by simp)
    have hed24 : ((cycleGraph 6).induce (X t)).edist ⟨u + 2, hu2⟩ ⟨u + 4, hu4⟩ ≤ 2 :=
      edist_le_ediam.trans ((innerDiameter_le_iff.mp hd) t)
    have hne24 : (⟨u + 2, hu2⟩ : X t) ≠ ⟨u + 4, hu4⟩ := fun heq ↦
      (cycleGraph_six_antipodal_far u).1 <| by
        have hval : u + 2 = u + 4 := congrArg Subtype.val heq
        have hstep : ∀ x : Fin 6, x + 2 = x + 4 → x = x + 3 := by decide
        exact hstep u hval
    have hnadj24 : ¬ ((cycleGraph 6).induce (X t)).Adj ⟨u + 2, hu2⟩ ⟨u + 4, hu4⟩ :=
      hC6_nadj_02 u
    have heq2 : ((cycleGraph 6).induce (X t)).edist ⟨u + 2, hu2⟩ ⟨u + 4, hu4⟩ = 2 := by
      apply le_antisymm hed24; by_contra! hlt2
      exact (edist_le_one_iff_adj_or_eq.mp (enat_le_one_of_lt_two hlt2)).elim hnadj24 hne24
    obtain ⟨⟨w, hwX⟩, hw_comm⟩ := (edist_eq_two_iff.mp heq2).2.2
    rw [mem_commonNeighbors] at hw_comm
    have hw_eq : w = u + 3 := cycleGraph_six_tri_common u w hw_comm.1 hw_comm.2
    rw [hw_eq] at hwX
    exact not_antipodal u ⟨(cycleGraph_six_antipodal_far u).1, t, hu0, hwX⟩
  exact cycleGraph_six_not_chordal_supergraph hH_ch hC6_le not_antipodal not_tri

/-- Corollary of `idw_cycleGraph_six`: `3 ≤ (cycleGraph 6).idw`. -/
theorem three_le_idw_cycleGraph_six : 3 ≤ (cycleGraph 6).idw :=
  idw_cycleGraph_six.ge

/-- `[Nontrivial]` separation witness for `HasOuterDiameterWidthLe`: `cycleGraph 4` has outer
diameter-width at most `2` (`HasOuterDiameterWidthLe 2`), whereas it does not have outer
diameter-width at most `1`. -/
theorem exists_nontrivial_hasOuterDiameterWidthLe_and_not :
    (cycleGraph 4).HasOuterDiameterWidthLe 2 ∧ ¬ (cycleGraph 4).HasOuterDiameterWidthLe 1 := by
  simp only [← odw_le_iff, odw_cycleGraph_four]
  decide

/-- `[Nontrivial]` separation witness for `HasInnerDiameterWidthLe`: `cycleGraph 6` has outer
diameter-width `2` and inner diameter-width `3`, so `(cycleGraph 6).HasOuterDiameterWidthLe 2` and
`(cycleGraph 6).HasInnerDiameterWidthLe 3` hold while `¬ (cycleGraph 6).HasInnerDiameterWidthLe 2`.
-/
theorem exists_nontrivial_hasInnerDiameterWidthLe_and_not :
    (cycleGraph 6).HasOuterDiameterWidthLe 2 ∧ (cycleGraph 6).HasInnerDiameterWidthLe 3 ∧
      ¬ (cycleGraph 6).HasInnerDiameterWidthLe 2 := by
  simp only [← odw_le_iff, ← idw_le_iff, odw_cycleGraph_six, idw_cycleGraph_six]
  decide

end CycleWitnesses

end SimpleGraph
